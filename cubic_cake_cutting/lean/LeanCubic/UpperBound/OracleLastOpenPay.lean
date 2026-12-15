import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The last scale: open-edge payments, open-edge layouts and two layout helpers

At the last scale a holding layout is read only on the open edges of the graph `G`: buyer `a`
reads title `t`'s holdings only when `(a, t) ∈ G.edges`. This keeps the cost of reading a layout at
`O(|G|)` instead of `k²`. This module states the payments of `OracleLastStep2c` for such layouts.

## Main definitions and results

* `HoldLayoutOpen.Valid`: a holding layout whose table is the true value of the holdings on every
  open edge. Its ghost `HoldLayout.ghost` (the same holdings with the true table everywhere) is a
  `HoldLayout.Valid` layout that agrees with it on `G` (`HoldLayoutOpen.Valid.ghost_valid`,
  `HoldLayoutOpen.Valid.tbl_eq_ghost`). Outcomes that differ only in scores off the graph they
  check are equally valid (`ScoresAgree`, `valid_of_scoresAgree`).
* `compactExit_open_valid`, `payOpen_open_spec`, `payMarksOpen_open_spec`: the compact measured exit,
  the open-edge payment and the payment for the fine-stock marks, with open-edge layouts. The
  outcomes record at most `2 |pool| + 5` slots (`readLen`).
* `FundedInputOpen.Valid` and `fundedExchangeOpen_open_spec`: the funded signed exchange of
  Lemma C.5, whose installed layouts are read on open edges and whose installation error is bounded
  on open edges only.
* `exchangeHosts_install_open`: the installation of Section C.3 for open-edge layouts. The backups
  need to be read only by the readers of their own title and of the depot, and every installed
  layout is within `e_h` of the signed exchange on every open edge.
* `refundedExit_open_valid`: the measured division with constant refunds (Lemma A.2) on an
  open-edge layout. With the unspent bank `[C, R, Q]` it records `3` slots, and `2` without `C`.
* `slotComplement` and `slotComplement_spec`: the complement of disjoint subslots in a slot, as at
  most `|active| + 1` slots (`0` queries).
* `readOpenHoldings` and `readOpenHoldings_spec`: read every holding on every open edge. With
  per-title holdings of at most `c₁` slots and a depot of minimum degree holding at most
  `c₂ k + c₃ m + c₄` slots, this takes `O(c₁ |G| + c₂ |G| + c₃ k m + c₄ k)` queries
  (`readOpenHoldings_cost_le`).
* `checkFgFTest` and `checkFgFTest_spec`: the `F`-test of the foreground arms on their recorded
  readings (`0` queries). A failing arm gives a measured division on the unit slot (`3 k` queries,
  `3` slots read), and otherwise every arm passes the test.
-/

namespace LeanCubic.UpperBound.OracleLastOpenPay

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Holding layouts recorded on open edges -/

/-- Validity of a holding layout covering `outside` whose table is recorded only on the open edges
of `G`. -/
def HoldLayoutOpen.Valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (outside : Set ℝ) (L : HoldLayout k) : Prop :=
  (∀ t, SlotsDisjoint (L.hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (L.hold t₁)) (slotListSet (L.hold t₂))) ∧
  (⋃ t : Fin k, slotListSet (L.hold t)) = outside ∧
  (∀ a t, (a, t) ∈ G.edges → L.tbl a t = (V (rd a)).val (slotListSet (L.hold t)))

/-- The ghost of a layout: the same holdings, with the true value of the holdings as table on every
pair. It is used only in proofs. -/
noncomputable def _root_.LeanCubic.UpperBound.OracleLastStep2.HoldLayout.ghost {n k : ℕ}
    (V : Fin n → CakeValuation) (rd : Fin k → Fin n) (L : HoldLayout k) : HoldLayout k :=
  ⟨L.hold, fun a t => (V (rd a)).val (slotListSet (L.hold t))⟩

lemma _root_.LeanCubic.UpperBound.OracleLastStep2.HoldLayout.Valid.toOpen {n k : ℕ}
    {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {outside : Set ℝ} {L : HoldLayout k}
    (hL : L.Valid V rd outside) (G : BipOpenGraph (Fin k) (Fin k)) :
    HoldLayoutOpen.Valid V rd G outside L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun a t _ => hL.2.2.2 a t⟩

namespace HoldLayoutOpen

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
  {G : BipOpenGraph (Fin k) (Fin k)} {outside : Set ℝ} {L : HoldLayout k}

lemma Valid.hold_subset (hL : HoldLayoutOpen.Valid V rd G outside L) (t : Fin k) :
    slotListSet (L.hold t) ⊆ outside := by
  rw [← hL.2.2.1]; exact Set.subset_iUnion (fun t' => slotListSet (L.hold t')) t

/-- The ghost of an open-edge layout is a valid layout. -/
lemma Valid.ghost_valid (hL : HoldLayoutOpen.Valid V rd G outside L) :
    (L.ghost V rd).Valid V rd outside :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun _ _ => rfl⟩

/-- An open-edge layout agrees with its ghost on every open edge. -/
lemma Valid.tbl_eq_ghost (hL : HoldLayoutOpen.Valid V rd G outside L) {a t : Fin k}
    (hat : (a, t) ∈ G.edges) : L.tbl a t = (L.ghost V rd).tbl a t :=
  hL.2.2.2 a t hat

lemma Valid.mono (hL : HoldLayoutOpen.Valid V rd G outside L)
    {G' : BipOpenGraph (Fin k) (Fin k)} (hG' : G'.edges ⊆ G.edges) :
    HoldLayoutOpen.Valid V rd G' outside L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun a t h => hL.2.2.2 a t (hG' h)⟩

end HoldLayoutOpen

lemma ghost_hold {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n) (L : HoldLayout k) :
    (L.ghost V rd).hold = L.hold := rfl

/-- The shortfall of a row depends only on the open entries of the table, as long as the matched
title of the row is open. -/
lemma rowShortfall_congr_open {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {A A' : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {a : Fin k} (haM : (a, M a) ∈ G.edges)
    (h : ∀ t, (a, t) ∈ G.edges → A a t = A' a t) :
    G.rowShortfall A M a = G.rowShortfall A' M a := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun l hl => ?_
    rw [h l (G.mem_neighbors.mp hl), h (M a) haM]
  · rfl

/-- Two outcomes that differ at most in the recorded scores off the graph that the outcome itself
checks: off `G'` for a continuation, and off `G_div` for a division. -/
def ScoresAgree {k : ℕ} : UnitLastOutcome k → UnitLastOutcome k → Prop
  | .completion g M, u' => u' = .completion g M
  | .continuation g t tv G' ns M', u' => ∃ ns', u' = .continuation g t tv G' ns' M' ∧
      ∀ a b, (a, b) ∈ G'.edges → ns a b = ns' a b
  | .division pg rem rv ps Gd M rf w ev, u' => ∃ ps', u' = .division pg rem rv ps' Gd M rf w ev ∧
      ∀ a b, (a, b) ∈ Gd.edges → ps a b = ps' a b

/-- **Validity ignores the scores off the checked graph.** So an outcome built from an open-edge
layout is valid whenever the same outcome built from its ghost is. -/
theorem valid_of_scoresAgree {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {bankSet : Set ℝ} {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {u u' : UnitLastOutcome k} (hu : u.Valid V rd bankSet G scores) (h : ScoresAgree u u') :
    u'.Valid V rd bankSet G scores := by
  cases u with
  | completion g M =>
      have h' : u' = .completion g M := h
      rw [h']; exact hu
  | continuation g t tv G' ns M' =>
      obtain ⟨ns', rfl, hns⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hu
      refine ⟨h1, h2, h3, h4, h5, h6, fun a b hab => (hns a b hab).symm.trans (h7 a b hab), h8,
        h9, h10, fun a => ?_, h12⟩
      rw [← rowShortfall_congr_open (h10 a) fun b hb => hns a b hb]
      exact h11 a
  | division pg rem rv ps Gd M rf w ev =>
      obtain ⟨ps', rfl, hps⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hu
      refine ⟨h1, h2, h3, h4, h5, h6, fun a b hab => (hps a b hab).symm.trans (h7 a b hab), h8,
        h9, h10, h11, h12, h13, h14, fun a => ?_, h16, h17⟩
      have hcongr := rowShortfall_congr_open (G := Gd) (M := M) (a := a)
        (A := fun a' b' => ps a' b' + slotStepIntegral rem (rf b') (V (rd a')))
        (A' := fun a' b' => ps' a' b' + slotStepIntegral rem (rf b') (V (rd a'))) (h14 a)
        fun b hb => by simp only [hps a b hb]
      rw [← hcongr]
      exact h15 a

/-- Agreeing outcomes record the same slots, and carry the same graph charges. -/
lemma scoresAgree_facts {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {u u' : UnitLastOutcome k} (h : ScoresAgree u u') :
    readLen u' = readLen u ∧ (HalvesDegree G u → HalvesDegree G u') ∧
    (OracleLastStep2b.LastCharge m G u → OracleLastStep2b.LastCharge m G u') ∧
    (∀ D, (PayGoal.delete D).Extra G u → (PayGoal.delete D).Extra G u') := by
  cases u with
  | completion g M =>
      have h' : u' = .completion g M := h
      subst h'
      exact ⟨rfl, id, id, fun _ => id⟩
  | continuation g t tv G' ns M' =>
      obtain ⟨ns', rfl, -⟩ := h
      exact ⟨rfl, id, id, fun _ => id⟩
  | division pg rem rv ps Gd M rf w ev =>
      obtain ⟨ps', rfl, -⟩ := h
      exact ⟨rfl, id, id, fun _ => id⟩

/-! ## Part 2: Open-edge payments on open-edge layouts -/

/-- `compactExit_valid` for an open-edge layout: the saved holdings enter the division only through
the open edges of `G`. The unspent bank has `1 + 2 |pool|` slots. -/
theorem compactExit_open_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (pool : List CakeSlot) (hpool : SlotsDisjoint pool)
    (poolVal : Fin k → ℝ) (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet pool))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : HoldLayoutOpen.Valid V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (piece : List CakeSlot) (hpiece : SlotsDisjoint piece)
    (hpiece_sub : slotListSet piece ⊆ slotListSet pool)
    (i₁ i₂ : Fin k) {e r_range : ℝ} (he : 0 < e)
    (hgap : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
      (V (rd i₁)).val (slotListSet piece) / poolVal i₁|)
    (hr_le : r_range * piece.length ≤ e)
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hlen : 1 + 2 * pool.length ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ IsUnitDivision out ∧
        readLen out = 1 + 2 * pool.length)
      (2 * piece.length + (1 + 2 * pool.length) * k)
      (compactExit rd pool poolVal L₀ scores G M₀ piece i₁ i₂ r_range) := by
  have hnar := singleSlotOfDiscrepantPiece_spec V (rd i₁) (rd i₂) (poolVal i₁) (poolVal i₂) piece
    hpiece he hgap
  unfold compactExit
  refine hnar.bind fun best hb => ?_
  obtain ⟨hmem, hsub, -, -, hbgap⟩ := hb
  set S := best.1
  set rest := poolMinus pool S
  have hSpool : S.toSet ⊆ slotListSet pool := hsub.trans hpiece_sub
  have hrem_set : slotListSet (S :: rest) = slotListSet pool := by
    rw [slotListSet_cons, slotListSet_poolMinus, Set.union_sdiff_cancel hSpool]
  have hrem_disj : SlotsDisjoint (S :: rest) := by
    refine List.pairwise_cons.mpr ⟨fun U hU => ?_, slotsDisjoint_poolMinus hpool S⟩
    have hUsub : U.toSet ⊆ slotListSet pool \ S.toSet := by
      rw [← slotListSet_poolMinus]
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨U, hU, hx⟩
    exact Set.disjoint_left.mpr fun x hxS hxU => (hUsub hxU).2 hxS
  have hrem_len : (S :: rest).length = 1 + 2 * pool.length := by
    simp only [List.length_cons, rest, poolMinus_length]; ring
  have hread := evalValuedSlotList_spec V ((Finset.univ : Finset (Fin k)).image rd) (S :: rest)
  have hbud : (S :: rest).length * ((Finset.univ : Finset (Fin k)).image rd).card ≤
      (1 + 2 * pool.length) * k := by
    rw [hrem_len]; exact Nat.mul_le_mul_left _ (card_image_rd_le rd)
  refine (hread.mono_budget hbud).map fun vs ⟨hmap, hvs⟩ => ?_
  have hrv : ∀ a, (V (rd a)).val (slotListSet (S :: rest)) = poolVal a := by
    intro a; rw [hrem_set, hpoolVal]
  have hS_sum : ∀ a, ∑ r ∈ (Finset.univ.filter fun r : Fin (S :: rest).length => r.val < 1),
      (V (rd a)).val ((S :: rest).get r).toSet = (V (rd a)).val S.toSet := by
    intro a
    rw [Finset.sum_filter]
    have h := sum_ite_lt_get_append (fun s => (V (rd a)).val s.toSet) [S] rest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton] at h
    exact h
  refine ⟨?_, trivial, hrem_len⟩
  refine measuredExit_valid V rd hk bankSet G scores L₀.hold (S :: rest) _ _ M₀ _ r_range i₂ i₁
    hL₀.1 hrem_disj hL₀.2.1 ?_ ?_ ?_ ?_ hM₀ ?_ ?_ hr_lo ?_ (hrem_len ▸ hlen)
  · intro b
    rw [hrem_set]
    exact hout_disj.mono_left (hL₀.hold_subset b)
  · rw [hrem_set, hL₀.2.2.1]; exact hout_cover
  · intro a
    rw [← hmap, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact hvs x hx (rd a) (Finset.mem_image_of_mem rd (Finset.mem_univ a))
  · intro a b hab
    rw [hL₀.2.2.2 a b hab]
  · intro a; rw [hrv]; exact hshort a
  · intro a; rw [hrv]; exact hpool_pos a
  · rw [hS_sum, hS_sum, hrv, hrv]
    have hpos_len : (0 : ℝ) < piece.length := by
      have : piece ≠ [] := List.ne_nil_of_mem hmem
      exact_mod_cast List.length_pos_iff.mpr this
    calc r_range ≤ e / piece.length := by rw [le_div_iff₀ hpos_len]; exact hr_le
      _ ≤ _ := hbgap

section JoinRawOpen

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {G : BipOpenGraph (Fin k) (Fin k)} {pool : List CakeSlot} {L : HoldLayout k}
  {grants : Fin k → List CakeSlot} {tail : CakeSlot}

/-- `joinRaw_facts` for an open-edge layout: the joined grants are read correctly on open edges. -/
lemma joinRaw_open_facts
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (hL : HoldLayoutOpen.Valid V rd G outside L)
    (hgd : ∀ l, SlotsDisjoint (grants l)) (htsub : tail.toSet ⊆ slotListSet pool)
    (hgc : Pairwise fun l₁ l₂ : Fin k =>
      Disjoint (slotListSet (grants l₁)) (slotListSet (grants l₂)))
    (hgt : ∀ l, Disjoint (slotListSet (grants l)) tail.toSet)
    (hunion : (⋃ l : Fin k, slotListSet (grants l)) ∪ tail.toSet = slotListSet pool) :
    (∀ t, SlotsDisjoint (L.hold t ++ grants t)) ∧
    (Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (L.hold t₁ ++ grants t₁)) (slotListSet (L.hold t₂ ++ grants t₂))) ∧
    (∀ t, Disjoint (slotListSet (L.hold t ++ grants t)) tail.toSet) ∧
    (⋃ t : Fin k, slotListSet (L.hold t ++ grants t)) ∪ tail.toSet = bankSet ∧
    (∀ a t, (a, t) ∈ G.edges → (V (rd a)).val (slotListSet (L.hold t ++ grants t)) =
      L.tbl a t + (V (rd a)).val (slotListSet (grants t))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := joinRaw_facts (V := V) (rd := rd) hout_disj hout_cover
    hL.ghost_valid hgd htsub hgc hgt hunion
  refine ⟨h1, h2, h3, h4, fun a t hat => ?_⟩
  rw [hL.tbl_eq_ghost hat]
  exact h5 a t

end JoinRawOpen

/-- **An open-edge payment on an open-edge layout.** `payOpen_spec` where the saved layout `L₀`
and the paid layout `L` are read only on the open edges of `G`. The outcome records at most
`2 |otherSlots| + 5` slots. -/
theorem payOpen_open_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (rd : Fin k → Fin n) (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot)
    (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet)
    (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : HoldLayoutOpen.Valid V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (L : HoldLayout k) (hL : HoldLayoutOpen.Valid V rd G outside L) (M : Fin k ≃ Fin k)
    (hM : G.IsPerfectMatching M)
    (p : Fin k → ℝ)
    (hp_supp : G.IsSupportingSubsidy (fun i l => (scores i l + L.tbl i l) / poolVal i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (h : ℝ) (hh : 0 < h) (goal : PayGoal k) (hgoal : goal.Ok G M)
    (hslack : ∀ i l, (i, l) ∈ goal.desig G →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => (scores i' l' + L.tbl i' l') / poolVal i') M p
        i l)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out ∧
        readLen out ≤ 2 * otherSlots.length + 5)
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L M p h goal) := by
  classical
  have hk1 : 1 ≤ k := hk
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hdesig_sub : goal.desig G ⊆ G.edges := by
    cases goal with
    | delete D => exact hgoal.1
    | split Gs => exact Finset.sdiff_subset
  obtain ⟨-, he_pos, hpay⟩ := payClosedComparisonsSlot_spec_len V hk (Fintype.card_fin k) rd r₀
    runSlot otherSlots hpool poolVal runRefVal hpoolVal hpool_pos hrunRef hrun_pos G
    (fun i l => scores i l + L.tbl i l) M p (goal.desig G) (Equiv.refl _) hM hp_supp hp_sum
    hdesig_sub hslack hh hτpos
  have hsum_le : (∑ l : Fin k, ((G.readers l).image rd).card) ≤ G.numEdges := by
    rw [← G.sum_titleDeg]
    exact Finset.sum_le_sum fun j _ => Finset.card_image_le
  unfold payOpen payOpenBound
  refine (hpay.bind (q₂ := 2 * (otherSlots.length + 1 + 1) + (1 + 2 * (otherSlots.length + 1)) * k)
    fun out hout => ?_).mono_budget (by
      have := hsum_le
      simp only [Nat.add_le_add_iff_right] at this ⊢
      omega)
  rcases out with ⟨grants, tail, ogv, tv⟩ | ⟨piece, pv, i₁, i₂⟩
  · obtain ⟨hgd, htsub, hgp, hgt, hcov, htv, hogv, htpos, hsh, hld⟩ := hout
    have htsub' : tail.toSet ⊆ slotListSet (runSlot :: otherSlots) := by
      rw [slotListSet_cons]; exact htsub.trans Set.subset_union_left
    obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinRaw_open_facts hout_disj hout_cover hL hgd htsub'
      hgp hgt hcov
    refine .pure ?_
    cases goal with
    | delete D =>
        obtain ⟨hD, hDne, hMD⟩ := hgoal
        refine ⟨⟨hjd, hjc, hjt, hjcov, htpos, htv, ?_, Finset.sdiff_subset,
          Finset.card_lt_card (Finset.sdiff_ssubset hD hDne),
          fun i => Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩, fun a => ?_, fun a b hab hnot => ?_⟩, rfl,
          by simp only [payVerified, readLen]; omega⟩
        · intro a t hat
          have hatG := (Finset.mem_sdiff.mp hat).1
          rw [hjval a t hatG]; dsimp only; rw [hogv a t hatG]; ring
        · refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := (Finset.mem_sdiff.mp hl).1
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · have hbD : (a, b) ∈ D := by
            by_contra hnD
            exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
          have h30 := hld a b hbD
          have hpos := htpos a
          rw [hjval a (M a) (hM a), hjval a b hab]
          linarith
    | split Gs =>
        obtain ⟨hGs, hnelem, hMs⟩ := hgoal
        have hrem1 : SlotsDisjoint [tail] := List.pairwise_singleton _ _
        have hres : ∀ a, slotStepIntegral [tail]
            (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b r)
            (V (rd a)) = (V (rd a)).val tail.toSet := by
          intro a
          rw [slotStepIntegral_zero_refund_residual (V (rd a)) hrem1, slotListSet_singleton]
        refine ⟨⟨hjd, hrem1, hjc, fun t => ?_, ?_, fun a => ?_, ?_, hGs, ?_, fun _ _ => le_rfl,
          inv_pow_84_le_one hk1, fun _ => by simp, by simp, hMs, fun a => ?_, ?_, ?_⟩, trivial,
          by simp only [payVerified, readLen, List.length_singleton]; omega⟩
        · rw [slotListSet_singleton]; exact hjt t
        · rw [slotListSet_singleton]; exact hjcov
        · simp [htv a]
        · intro a t hat
          rw [hjval a t (hGs hat)]; dsimp only; rw [hogv a t (hGs hat)]; ring
        · intro a b hab hnot
          refine ⟨M a, hMs a, ?_⟩
          have h30 := hld a b (Finset.mem_sdiff.mpr ⟨hab, hnot⟩)
          have hpos := htpos a
          rw [slotListSet_singleton, hjval a (M a) (hM a), hjval a b hab]
          linarith
        · have hfun : (fun a' b' => (fun a t => scores a t + L.tbl a t + ogv a t) a' b' +
              slotStepIntegral [tail] ((fun (_ : Fin k) (_ : Fin [tail].length) => (0 : ℝ)) b')
                (V (rd a'))) = (fun a t => scores a t + L.tbl a t + ogv a t) := by
            funext a' b'
            rw [slotStepIntegral_zero, add_zero]
          rw [hfun, hres a]
          refine OracleLastStep2.rowShortfall_le_of_forall _ M a
            (mul_nonneg hτpos.le ((V (rd a)).val_nonneg _)) fun l hl => ?_
          have hl' := hGs hl
          have h1 := hsh a l hl'
          rw [hogv a l hl', hogv a (M a) (hM a)]
          linarith
        · exact ⟨fun a => (hres a).symm ▸ htpos a, hnelem⟩
        · simp only [List.length_singleton]
          exact Nat.one_le_pow _ _ (by omega)
  · obtain ⟨hpd, hpsub, hpv, hgap, hplen⟩ := hout
    set e := paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀))
    have hr_nn : 0 ≤ e / (otherSlots.length + 2 : ℝ) := by positivity
    have hr_le : e / (otherSlots.length + 2 : ℝ) * piece.length ≤ e := by
      have h1 : (piece.length : ℝ) ≤ otherSlots.length + 2 := by exact_mod_cast hplen
      have h2 : (0 : ℝ) < otherSlots.length + 2 := by positivity
      calc e / (otherSlots.length + 2 : ℝ) * piece.length
          ≤ e / (otherSlots.length + 2 : ℝ) * (otherSlots.length + 2) :=
            mul_le_mul_of_nonneg_left h1 hr_nn
        _ = e := div_mul_cancel₀ e h2.ne'
    have hgap' : e ≤ |(V (rd i₂)).val (slotListSet piece) / poolVal i₂ -
        (V (rd i₁)).val (slotListSet piece) / poolVal i₁| := by
      rw [← hpv i₁, ← hpv i₂]; exact hgap
    have hc := compactExit_open_valid V rd hk1 bankSet outside (runSlot :: otherSlots) hpool
      poolVal hpoolVal hpool_pos hout_disj hout_cover G scores L₀ hL₀ M₀ hM₀ hshort₀ piece hpd
      hpsub i₁ i₂ he_pos hgap' hr_le hfloor (by simpa using hlen)
    refine (hc.mono_budget ?_).mono_post fun out ⟨hv, hdiv, hrl⟩ => ⟨hv, ?_, ?_⟩
    · simp only [List.length_cons]
      have := Nat.mul_le_mul_left 2 hplen
      omega
    · cases goal <;> cases out <;> simp_all [PayGoal.Extra, IsUnitDivision]
    · rw [hrl]; simp only [List.length_cons]; omega

/-! ## Part 3: The fine-stock marks and the funded exchange on open-edge layouts -/

/-- **Paying for the fine-stock marks on an open-edge layout.** `payMarksOpen_spec` where the saved
layout is read, and is close to the model, only on the open edges of `G`. -/
theorem payMarksOpen_open_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (rd : Fin k → Fin n) (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot)
    (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet)
    (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : HoldLayoutOpen.Valid V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (Amodel : Fin k → Fin k → ℝ)
    (hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M₀ i))
    (D : Finset (Fin k × Fin k)) (hD : D ⊆ G.edges) (hDne : D.Nonempty) {h ε : ℝ} (hh : 0 < h)
    (hgap : ∀ i l, (i, l) ∈ D → h ≤ Amodel i (M₀ i) - Amodel i l)
    (herr : ∀ i l, (i, l) ∈ G.edges → |(scores i l + L₀.tbl i l) / poolVal i - Amodel i l| ≤ ε)
    (hεh : ε ≤ h / (8 * (k : ℝ))) (hετ : 2 * ε ≤ tauParam k) (hh4 : 3 * (k : ℝ) * h ≤ 1)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac (h / (2 * k)) runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ (PayGoal.delete D).Extra G out ∧
        readLen out ≤ 2 * otherSlots.length + 5)
      (payOpenBound k G.numEdges (otherSlots.length + 1))
      (payMarksOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ D h) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : M₀ ∈ G.perfectMatchings := G.mem_perfectMatchings.mpr hM₀
  have hMne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀mem⟩
  set A : Fin k → Fin k → ℝ := fun i l => (scores i l + L₀.tbl i l) / poolVal i with hA
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr ⟨0, hk⟩ (M₀ ⟨0, hk⟩) (hM₀ _))
  -- off the open edges, the model is replaced by the recorded table itself
  set Am : Fin k → Fin k → ℝ := fun i l => if (i, l) ∈ G.edges then Amodel i l else A i l
    with hAm
  have hAm_e : ∀ i l, (i, l) ∈ G.edges → Am i l = Amodel i l := fun i l hil => by
    simp only [hAm]; exact ite_eq_left hil
  have herr' : ∀ i l, |A i l - Am i l| ≤ ε := by
    intro i l
    by_cases hil : (i, l) ∈ G.edges
    · rw [hAm_e i l hil]; exact herr i l hil
    · have hoff : Am i l = A i l := by simp only [hAm]; exact ite_eq_right hil
      rw [hoff, sub_self, abs_zero]; exact hε0
  have hfav' : ∀ i l, (i, l) ∈ G.edges → Am i l ≤ Am i (M₀ i) := by
    intro i l hil; rw [hAm_e i l hil, hAm_e i (M₀ i) (hM₀ i)]; exact hfav i l hil
  have hgap' : ∀ i l, (i, l) ∈ D → h ≤ Am i (M₀ i) - Am i l := by
    intro i l hil; rw [hAm_e i l (hD hil), hAm_e i (M₀ i) (hM₀ i)]; exact hgap i l hil
  obtain ⟨-, -, hrow, -, hloss, -⟩ := LastScale.fine_stock_marks_payable G hMne hcard Am A
    hM₀mem hfav' hD hh hgap' herr' hεh
  set M := Classical.choose (G.exists_max_matching hMne A)
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (G.exists_max_matching hMne A)
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := G.raisedTable_minSubsidy_properties hMne A hM₀mem
    hMmem hMopt (by linarith) hrow (by positivity : 0 < h / 2) hD hloss
  rw [hcard] at hslack hsum
  have hp_sum : ∑ l : Fin k, G.minSubsidy (raisedTable A D (h / 2)) M l ≤ 1 / 4 := by
    refine hsum.trans ?_
    have h1 : (k : ℝ) ^ 2 * (2 * ε + h / 2 / k) ≤ (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 2 * ε ≤ h / (4 * k) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hεh
        linarith
      rw [div_div]
      linarith
    have h2 : (k : ℝ) ^ 2 * (h / (4 * k) + h / (2 * k)) = 3 * k * h / 4 := by
      field_simp; ring
    linarith
  have hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a := by
    intro a
    have h1 := rowShortfall_le_mul_of_div (fun a' t => scores a' t + L₀.tbl a' t) poolVal M₀ hM₀
      a (hpool_pos a) ((hrow a).trans hετ)
    linarith [mul_comm (tauParam k) (poolVal a)]
  unfold payMarksOpen
  rw [dite_eq_left hMne]
  exact payOpen_open_spec V hk rd r₀ bankSet outside runSlot otherSlots hpool poolVal hpoolVal
    hpool_pos runRefVal hrunRef hrun_pos hout_disj hout_cover G scores L₀ hL₀ M₀ hM₀ hshort₀ L₀ hL₀
    M (G.mem_perfectMatchings.mp hMmem) _ hsupp hp_sum (h / (2 * k)) (by positivity) (.delete D)
    ⟨hD, hDne, hMD⟩ (fun i l hil => by rw [← div_div]; exact hslack i l hil) hfloor hlen

/-- The contract of a funded signed exchange on open-edge layouts: as `FundedInput.Valid`, but the
saved and the installed layouts are read only on the open edges of `G`, and the installation error
is bounded only there. The reading floor and the slot count are those of the open-edge payment. -/
structure FundedInputOpen.Valid {n k : ℕ} (V : Fin n → CakeValuation) (bankSet outside : Set ℝ)
    (t₀ ymax e_h : ℝ) (I : FundedInput n k) : Prop where
  pool_disj : SlotsDisjoint (I.runSlot :: I.otherSlots)
  poolVal_eq : ∀ a, I.poolVal a = (V (I.rd a)).val (slotListSet (I.runSlot :: I.otherSlots))
  pool_pos : ∀ a, 0 < I.poolVal a
  runRef_eq : I.runRefVal = (V (I.rd I.r₀)).val I.runSlot.toSet
  runRef_pos : 0 < I.runRefVal
  out_disj : Disjoint outside (slotListSet (I.runSlot :: I.otherSlots))
  out_cover : outside ∪ slotListSet (I.runSlot :: I.otherSlots) = bankSet
  L₀_valid : HoldLayoutOpen.Valid V I.rd I.G outside I.L₀
  M₀_perfect : I.G.IsPerfectMatching I.M₀
  t₀_nonneg : 0 ≤ t₀
  t₀_le : t₀ ≤ tauParam k
  M₀_short : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
    t₀ * I.poolVal a
  g_pos : 0 < I.g
  range : ∃ i₁ i₂, I.g ≤ I.y i₂ - I.y i₁
  y_le : ∀ a, |I.y a| ≤ ymax
  install_valid : ∀ j l, j ≠ l → HoldLayoutOpen.Valid V I.rd I.G outside (I.install j l)
  install_err : ∀ j l, j ≠ l → ∀ a t, (a, t) ∈ I.G.edges →
    |((I.install j l).tbl a t - I.L₀.tbl a t) / I.poolVal a -
      ((if t = j then I.y a else 0) - (if t = l then I.y a else 0))| ≤ e_h
  e_h_nonneg : 0 ≤ e_h
  e_h_small : 16 * (k : ℝ) ^ 2 * e_h ≤ I.g
  afford : (k : ℝ) ^ 2 * (t₀ + 2 * ymax + 2 * e_h + I.g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4
  gap_floor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k) / (I.otherSlots.length + 2)
  len : 1 + 2 * (I.otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10

/-- A funded input valid on all pairs is valid on open edges. -/
lemma _root_.LeanCubic.UpperBound.OracleLastStep2.FundedInput.Valid.toOpen {n k : ℕ}
    {V : Fin n → CakeValuation} {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    {I : FundedInput n k} (hI : I.Valid V bankSet outside t₀ ymax e_h)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      I.readTol (I.ζ / k) / (I.otherSlots.length + 2))
    (hlen : 1 + 2 * (I.otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    FundedInputOpen.Valid V bankSet outside t₀ ymax e_h I where
  pool_disj := hI.pool_disj
  poolVal_eq := hI.poolVal_eq
  pool_pos := hI.pool_pos
  runRef_eq := hI.runRef_eq
  runRef_pos := hI.runRef_pos
  out_disj := hI.out_disj
  out_cover := hI.out_cover
  L₀_valid := hI.L₀_valid.toOpen I.G
  M₀_perfect := hI.M₀_perfect
  t₀_nonneg := hI.t₀_nonneg
  t₀_le := hI.t₀_le
  M₀_short := hI.M₀_short
  g_pos := hI.g_pos
  range := hI.range
  y_le := hI.y_le
  install_valid := fun j l hjl => (hI.install_valid j l hjl).toOpen I.G
  install_err := fun j l hjl a t _ => hI.install_err j l hjl a t
  e_h_nonneg := hI.e_h_nonneg
  e_h_small := hI.e_h_small
  afford := hI.afford
  gap_floor := hfloor
  len := hlen

lemma abs_matchingScore_le_open {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (E : Fin k → Fin k → ℝ) {e : ℝ} (hE : ∀ a t, (a, t) ∈ G.edges → |E a t| ≤ e)
    {M : Fin k ≃ Fin k} (hM : G.IsPerfectMatching M) :
    |BipOpenGraph.matchingScore E M| ≤ k * e := by
  unfold BipOpenGraph.matchingScore
  calc |∑ i : Fin k, E i (M i)| ≤ ∑ i : Fin k, |E i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, e := Finset.sum_le_sum fun i _ => hE i (M i) (hM i)
    _ = k * e := by simp

/-- Degree halving of a continuation is one of the two charges of `LastCharge`. -/
lemma lastCharge_of_halvesDegree {k : ℕ} (m : ℕ) {G : BipOpenGraph (Fin k) (Fin k)}
    {out : UnitLastOutcome k} (h : HalvesDegree G out) : OracleLastStep2b.LastCharge m G out := by
  cases out with
  | continuation => exact Or.inr h
  | completion => trivial
  | division => trivial

/-- **The funded signed exchange on open-edge layouts.** `fundedExchangeOpen_spec` where the saved
and installed layouts are read only on the open edges of `G` and the installation error is bounded
only there. Since every perfect matching of `G` uses open edges only, the error of the installed
table on matchings stays within `2 k e_h`. The outcome records at most `2 |otherSlots| + 5`
slots. -/
theorem fundedExchangeOpen_open_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (I : FundedInput n k) {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    (hI : FundedInputOpen.Valid V bankSet outside t₀ ymax e_h I) :
    RWTree.Spec V
      (fun out => out.Valid V I.rd bankSet I.G I.scores ∧ HalvesDegree I.G out ∧
        readLen out ≤ 2 * I.otherSlots.length + 5)
      (payOpenBound k I.G.numEdges (I.otherSlots.length + 1))
      (fundedExchangeOpen hk I) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk1 : 1 ≤ k := hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : I.M₀ ∈ I.G.perfectMatchings := I.G.mem_perfectMatchings.mpr hI.M₀_perfect
  have hMne : I.G.perfectMatchings.Nonempty := ⟨I.M₀, hM₀mem⟩
  have hbase_short : ∀ a, I.G.rowShortfall I.baseTable I.M₀ a ≤ t₀ := fun a =>
    rowShortfall_div_le _ I.poolVal I.M₀ hI.t₀_nonneg a (hI.pool_pos a) (hI.M₀_short a)
  have hsaved : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
      tauParam k * I.poolVal a :=
    fun a => (hI.M₀_short a).trans (mul_le_mul_of_nonneg_right hI.t₀_le (hI.pool_pos a).le)
  have hgpos := hI.g_pos
  have hζpos : 0 < I.ζ := by unfold FundedInput.ζ; positivity
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hymax : 0 ≤ ymax := (abs_nonneg _).trans (hI.y_le ⟨0, hk⟩)
  have h10 : (10 : ℝ) * k ≤ 100 * (k : ℝ) ^ 2 := ten_le_hundred_sq hk1R
  have hζk_le_hEx : I.ζ / k ≤ I.hEx / k := by
    unfold FundedInput.ζ FundedInput.hEx
    apply div_le_div_of_nonneg_right _ hkR.le
    exact div_le_div_of_nonneg_left hgpos.le (by positivity) h10
  have hfloor_hEx : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      I.readTol (I.hEx / k) / (I.otherSlots.length + 2) :=
    hI.gap_floor.trans (div_le_div_of_nonneg_right (paymentReadTol_mono
      (paymentRefTailFrac_mono hζk_le_hEx) (le_min hτpos.le zero_le_one)) (by positivity))
  unfold fundedExchangeOpen
  dsimp only
  split_ifs with hconn hex
  · -- Connected surviving graph: the signed exchange
    obtain ⟨hy', hlj, hSne, hSsub, hdeg, hforce⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set jl := Classical.choose hex
    set y' := Classical.choose (Classical.choose_spec hex)
    set S := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set L := I.installFor jl.1 jl.2 y'
    set A' := I.layoutTable L
    set D := S.image fun u => (u, jl.1)
    set M := Classical.choose (I.G.exists_max_matching hMne A')
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne A')
    set p := I.G.minSubsidy (raisedTable A' D I.hEx) M
    have hjl_ne : jl.1 ≠ jl.2 := fun h => hlj h.symm
    have hLvalid : HoldLayoutOpen.Valid V I.rd I.G outside L := by
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL]; exact hI.install_valid _ _ hjl_ne
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        rw [hL]; exact hI.install_valid _ _ hlj
    have hLerr : ∀ a t, (a, t) ∈ I.G.edges → |(L.tbl a t - I.L₀.tbl a t) / I.poolVal a -
        ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))| ≤ e_h := by
      intro a t hat
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL, hyy]; exact hI.install_err _ _ hjl_ne a t hat
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        have hyneg : y' = -I.y := hy'.resolve_left hyy
        have h := hI.install_err _ _ hlj a t hat
        rw [hL, hyneg]
        have hrw : ((if t = jl.1 then (-I.y) a else 0) - (if t = jl.2 then (-I.y) a else 0)) =
            ((if t = jl.2 then I.y a else 0) - (if t = jl.1 then I.y a else 0)) := by
          split_ifs <;> simp only [Pi.neg_apply] <;> ring
        rw [hrw]; exact h
    set E : Fin k → Fin k → ℝ := fun a t => A' a t - I.baseTable a t -
      1 * ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))
    have hE : ∀ a t, (a, t) ∈ I.G.edges → |E a t| ≤ e_h := by
      intro a t hat
      have hdiff : A' a t - I.baseTable a t = (L.tbl a t - I.L₀.tbl a t) / I.poolVal a := by
        unfold A' FundedInput.layoutTable FundedInput.baseTable
        field_simp [(hI.pool_pos a).ne']
        ring
      have h := hLerr a t hat
      unfold E
      rw [hdiff, one_mul]
      exact h
    have hexch : LastScale.exchTable I.baseTable y' 1 jl.1 jl.2 E = A' := by
      funext a t
      unfold LastScale.exchTable E
      ring
    have herrM : ∀ M ∈ I.G.perfectMatchings, ∀ M' ∈ I.G.perfectMatchings,
        |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'| ≤
          2 * (k : ℝ) * e_h := by
      intro M hM M' hM'
      have h1 := abs_matchingScore_le_open E hE (I.G.mem_perfectMatchings.mp hM)
      have h2 := abs_matchingScore_le_open E hE (I.G.mem_perfectMatchings.mp hM')
      calc |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'|
          ≤ |BipOpenGraph.matchingScore E M| + |BipOpenGraph.matchingScore E M'| :=
            abs_sub _ _
        _ ≤ k * e_h + k * e_h := add_le_add h1 h2
        _ = 2 * (k : ℝ) * e_h := by ring
    have hε : 2 * (k : ℝ) * e_h ≤ I.g / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h16 : 2 * (k : ℝ) * e_h * (8 * k) = 16 * (k : ℝ) ^ 2 * e_h := by ring
      linarith [hI.e_h_small]
    have hloss : ∀ u ∈ S, I.G.HasForcingLossAtLeast hMne A' I.hEx u jl.1 := by
      intro u hu
      have := hforce 1 (2 * (k : ℝ) * e_h) E (by norm_num) hε herrM u hu
      rwa [hexch] at this
    have hD : D ⊆ I.G.edges := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact I.G.mem_readers.mp (hSsub hu)
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne A' I.hEx i l := by
      intro i l hil
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact hloss u hu
    have hDne : D.Nonempty := hSne.image _
    have hshort' : ∀ a, I.G.rowShortfall A' I.M₀ a ≤ t₀ + 2 * ymax + 2 * e_h := by
      intro a
      refine OracleLastStep2.rowShortfall_le_of_forall _ I.M₀ a
        (by linarith [hI.t₀_nonneg, hI.e_h_nonneg]) fun l' hl' => ?_
      have hb := (I.G.sub_le_rowShortfall I.baseTable I.M₀ hl').trans (hbase_short a)
      have hA' : ∀ t, A' a t = I.baseTable a t +
          ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0)) + E a t := by
        intro t; unfold E; ring
      have hy1 := ite_sub_ite_abs_le (y' a) hlj l'
      have hy2 := ite_sub_ite_abs_le (y' a) hlj (I.M₀ a)
      have hya : |y' a| ≤ ymax := by
        rcases hy' with h | h <;> rw [h]
        · exact hI.y_le a
        · simp only [Pi.neg_apply, abs_neg]; exact hI.y_le a
      have he1 := hE a l' hl'
      have he2 := hE a (I.M₀ a) (hI.M₀_perfect a)
      rw [hA', hA']
      have := abs_le.mp hy1
      have := abs_le.mp hy2
      have := abs_le.mp he1
      have := abs_le.mp he2
      linarith
    obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne A'
      hM₀mem hMmem hMopt (by linarith [hI.t₀_nonneg, hI.e_h_nonneg]) hshort'
      (by unfold FundedInput.hEx; positivity) hD hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have : I.hEx / (k : ℝ) = I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.hEx; field_simp
      rw [this]
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    have hpay := payOpen_open_spec V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots
      hI.pool_disj I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos
      hI.out_disj hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved L hLvalid M
      hMperf p hsupp hp_sum (I.hEx / k) (by unfold FundedInput.hEx; positivity) (.delete D)
      ⟨hD, hDne, hMD⟩ (fun i l hil => hslack i l hil) hfloor_hEx hI.len
    refine hpay.mono_post fun out ⟨hv, hext, hrl⟩ => ⟨hv, ?_, hrl⟩
    cases out with
    | continuation grants tail tailVal G' newScores M' =>
        have hG' : G' = ⟨I.G.edges \ D⟩ := hext
        subst hG'
        have hj1 : 1 ≤ I.G.titleDeg jl.1 := by
          obtain ⟨u, hu⟩ := hSne
          exact Finset.card_pos.mpr ⟨u, hSsub hu⟩
        refine ⟨jl.1, hj1, le_trans ?_ hdeg⟩
        refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_)
        rw [BipOpenGraph.mem_readers] at hi ⊢
        obtain ⟨hiG, hiD⟩ := Finset.mem_sdiff.mp hi
        simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
        refine ⟨hiG, fun ⟨_, hiS⟩ => hiD (Finset.mem_image.mpr ⟨i, hiS, rfl⟩)⟩
    | completion => trivial
    | division => trivial
  · -- Connected but no degree-halving choice: impossible
    exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving I.G hMne
      (k := k) (le_of_eq hcard) I.baseTable I.y hgpos hI.range (ζ := I.ζ) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ I.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · -- Disconnected surviving graph: pay for the pruned edges and divide
    set D := I.G.edges.filter fun e => I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ e.1 e.2
    set M := Classical.choose (I.G.exists_max_matching hMne I.baseTable)
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne I.baseTable)
    set p := I.G.minSubsidy (raisedTable I.baseTable D I.ζ) M
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ i l :=
      fun i l h => (Finset.mem_filter.mp h).2
    obtain ⟨-, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne
      I.baseTable hM₀mem hMmem hMopt hI.t₀_nonneg hbase_short hζpos (Finset.filter_subset _ _)
      hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have h0 : 10 * (k : ℝ) ^ 2 ≤ 100 * (k : ℝ) ^ 2 * k := by
        have := mul_le_mul_of_nonneg_left hk1R (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ) ^ 2)
        linarith
      have h1 : I.ζ / (k : ℝ) ≤ I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.ζ
        rw [div_div]
        exact div_le_div_of_nonneg_left hgpos.le (by positivity) h0
      have h2 : 0 ≤ 2 * ymax + 2 * e_h := by linarith [hI.e_h_nonneg]
      exact mul_le_mul_of_nonneg_left (by linarith) hk2pos.le
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    have hMs : (LastScale.survivingGraph I.G hMne I.baseTable I.ζ).IsPerfectMatching M :=
      BipOpenGraph.mem_perfectMatchings.mp
        (LastScale.max_matching_mem_surviving I.G hMne I.baseTable hMmem hMopt hζpos)
    have hpay := payOpen_open_spec V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots
      hI.pool_disj I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos
      hI.out_disj hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved I.L₀
      hI.L₀_valid M hMperf p hsupp hp_sum (I.ζ / k) (by positivity)
      (.split (LastScale.survivingGraph I.G hMne I.baseTable I.ζ))
      ⟨fun e he => (LastScale.mem_survivingGraph_edges.mp he).1, fun h => hconn h.1, hMs⟩
      (fun i l hil => by
        obtain ⟨hilG, hilS⟩ := Finset.mem_sdiff.mp hil
        refine hslack i l (Finset.mem_filter.mpr ⟨hilG, ?_⟩)
        by_contra hnl
        exact hilS (LastScale.mem_survivingGraph_edges.mpr ⟨hilG, hnl⟩))
      hI.gap_floor hI.len
    refine hpay.mono_post fun out ⟨hv, hext, hrl⟩ => ⟨hv, ?_, hrl⟩
    cases out with
    | continuation => exact hext.elim
    | completion => trivial
    | division => trivial

/-! ## Part 4: Installing the exchange on open-edge layouts (Section C.3) -/

/-- `ownedLayout_valid` on open edges: a piece needs to be read only by the readers of its owner,
and a base only by the readers of its title. -/
lemma ownedLayout_openValid {n k : ℕ} {ι : Type} [Fintype ι] (V : Fin n → CakeValuation)
    (rd : Fin k → Fin n) (G : BipOpenGraph (Fin k) (Fin k)) {outside : Set ℝ}
    {base : Fin k → List CakeSlot} {piece : ι → List CakeSlot}
    (hv : PiecesValid outside base piece) (own : ι → Fin k)
    {baseVal : Fin k → Fin k → ℝ} {pieceVal : Fin k → ι → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (V (rd a)).val (slotListSet (base t)))
    (hpv : ∀ a i, (a, own i) ∈ G.edges → pieceVal a i = (V (rd a)).val (slotListSet (piece i))) :
    HoldLayoutOpen.Valid V rd G outside (ownedLayout base piece own baseVal pieceVal) := by
  refine ⟨ownedHold_disj hv own, ownedHold_cross hv own, ownedHold_cover hv own,
    fun a t hat => ?_⟩
  change baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own i = t), pieceVal a i =
    (V (rd a)).val (slotListSet (ownedHold base piece own t))
  rw [val_ownedHold hv own (V (rd a)) t, hbv a t hat]
  congr 1
  refine Finset.sum_congr rfl fun i hi => hpv a i ?_
  rw [(Finset.mem_filter.mp hi).2]; exact hat

/-- `exchangeHosts_err` on open edges. At an open edge `(a, t)` the error involves the hosts against
the backups of `j` and `l` in row `a` only when `t ∈ {j, l, d}`, so it suffices that every host is
close to every backup in the rows that read the backup's title or the depot. -/
theorem exchangeHosts_err_open {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (Hs : ExchangeHosts k)
    (baseVal : Fin k → Fin k → ℝ) (bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (pool : Fin k → ℝ) (hpool : ∀ a, 0 < pool a) {e_h : ℝ}
    (hint₁ : ∀ a t, a ∈ G.readers t ∪ G.readers Hs.d →
      |r₁ a + x a - bkVal a t| ≤ e_h / 4 * pool a)
    (hint₂ : ∀ a t, a ∈ G.readers t ∪ G.readers Hs.d →
      |r₂ a + y a - bkVal a t| ≤ e_h / 4 * pool a)
    {j l : Fin k} (hjl : j ≠ l) (a t : Fin k) (hat : (a, t) ∈ G.edges) :
    |((ownedLayout Hs.base Hs.piece (Hs.own₁ j l) baseVal (exchPieceVal bkVal r₁ x r₂ y)).tbl a t -
        (ownedLayout Hs.base Hs.piece Hs.own₀ baseVal (exchPieceVal bkVal r₁ x r₂ y)).tbl a t) /
        pool a -
      ((if t = j then (y a - x a) / pool a else 0) - (if t = l then (y a - x a) / pool a else 0))| ≤
      e_h := by
  have hreadT : ∀ c, (a, c) ∈ G.edges → a ∈ G.readers c ∪ G.readers Hs.d := fun c hc =>
    Finset.mem_union_left _ (G.mem_readers.mpr hc)
  have hreadD : (a, Hs.d) ∈ G.edges → ∀ c, a ∈ G.readers c ∪ G.readers Hs.d := fun hd c =>
    Finset.mem_union_right _ (G.mem_readers.mpr hd)
  have he_h : 0 ≤ e_h := by
    have h1 := (abs_nonneg _).trans (hint₁ a t (hreadT t hat))
    have h2 := hpool a
    by_contra hneg
    push Not at hneg
    have : e_h / 4 * pool a < 0 := mul_neg_of_neg_of_pos (by linarith) h2
    linarith
  rw [ownedLayout_tbl_sub, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hown : ∀ c, Hs.own₁ j l (Sum.inl c) = if c = j ∨ c = l then Hs.d else c := fun _ => rfl
  have hinl : (∑ t' : Fin k, exchPieceVal bkVal r₁ x r₂ y a (Sum.inl t') *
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
      (Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)) / pool a := by
    field_simp
    ring
  rw [hJ, hL, hkey, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hep : 0 ≤ e_h * pool a := mul_nonneg he_h hp.le
  by_cases hdt : Hs.d = t
  · -- the depot: both hosts against both backups, in a reader of the depot
    have hd' : (a, Hs.d) ∈ G.edges := hdt ▸ hat
    have hA₁ := hint₁ a j (hreadD hd' j)
    have hA₂ := hint₂ a l (hreadD hd' l)
    obtain ⟨hJ0, hJ1⟩ := indicator_bounds (j = t)
    obtain ⟨hL0, hL1⟩ := indicator_bounds (l = t)
    obtain ⟨hD0, hD1⟩ := indicator_bounds (Hs.d = t)
    have e1 : |Jt * A₁| ≤ |A₁| := by
      rw [abs_mul, abs_of_nonneg hJ0]; exact mul_le_of_le_one_left (abs_nonneg _) hJ1
    have e2 : |Lt * A₂| ≤ |A₂| := by
      rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_of_le_one_left (abs_nonneg _) hL1
    have e3 : |Dt * (A₁ + A₂)| ≤ |A₁| + |A₂| := by
      rw [abs_mul, abs_of_nonneg hD0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hD1).trans (abs_add_le _ _)
    calc |Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)|
        ≤ |Jt * A₁| + |Lt * A₂| + |Dt * (A₁ + A₂)| := by
          calc _ ≤ |Jt * A₁ + Lt * A₂| + |Dt * (A₁ + A₂)| := abs_sub _ _
            _ ≤ _ := by linarith [abs_add_le (Jt * A₁) (Lt * A₂)]
      _ ≤ 2 * |A₁| + 2 * |A₂| := by linarith
      _ ≤ e_h * pool a := by linarith
  · have hD0 : Dt = 0 := ite_eq_right hdt
    by_cases hjt : j = t
    · -- title `j`: host one against the backup of `j`, in a reader of `j`
      have hJ1 : Jt = 1 := ite_eq_left hjt
      have hL0 : Lt = 0 := ite_eq_right fun h => hjl (hjt.trans h.symm)
      have hA₁ := hint₁ a j (hreadT j (hjt ▸ hat))
      rw [hJ1, hL0, hD0, one_mul, zero_mul, zero_mul, add_zero, sub_zero]
      linarith
    · have hJ0 : Jt = 0 := ite_eq_right hjt
      by_cases hlt : l = t
      · -- title `l`: host two against the backup of `l`, in a reader of `l`
        have hL1 : Lt = 1 := ite_eq_left hlt
        have hA₂ := hint₂ a l (hreadT l (hlt ▸ hat))
        rw [hJ0, hL1, hD0, one_mul, zero_mul, zero_mul, zero_add, sub_zero]
        linarith
      · -- any other title is untouched
        have hL0 : Lt = 0 := ite_eq_right hlt
        rw [hJ0, hL0, hD0]
        simpa using hep

/-- **Installing a signed exchange on open-edge layouts (Section C.3).** As
`exchangeHosts_install`, but every base is read only by the readers of its title, every backup only
by the readers of its title and of the depot, and every host must be within `e_h / 4` of a backup
only in those rows (`PreparedStockValid.hHomeFTest` and `hHomeBackupBound` give exactly these rows).
Then every layout of the exchange is valid on open edges, and its table differs from the saved one
by the signed exchange up to `e_h` on every open edge. -/
theorem exchangeHosts_install_open {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (outside : Set ℝ) (Hs : ExchangeHosts k)
    (hv : PiecesValid outside Hs.base Hs.piece)
    (baseVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (hbase : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (V (rd a)).val (slotListSet (Hs.base t)))
    (hbk : ∀ a t, a ∈ G.readers t ∪ G.readers Hs.d → bkVal a t = (V (rd a)).val (Hs.bk t).toSet)
    (hr₁ : ∀ a, r₁ a = (V (rd a)).val (slotListSet Hs.rest₁))
    (hx : ∀ a, x a = (V (rd a)).val Hs.X.toSet)
    (hr₂ : ∀ a, r₂ a = (V (rd a)).val (slotListSet Hs.rest₂))
    (hy : ∀ a, y a = (V (rd a)).val Hs.Y.toSet)
    (pool : Fin k → ℝ) (hpool : ∀ a, 0 < pool a) {e_h : ℝ}
    (hint₁ : ∀ a t, a ∈ G.readers t ∪ G.readers Hs.d →
      |r₁ a + x a - bkVal a t| ≤ e_h / 4 * pool a)
    (hint₂ : ∀ a t, a ∈ G.readers t ∪ G.readers Hs.d →
      |r₂ a + y a - bkVal a t| ≤ e_h / 4 * pool a) :
    HoldLayoutOpen.Valid V rd G outside (Hs.layout Hs.own₀ baseVal bkVal r₁ x r₂ y) ∧
    (∀ j l, j ≠ l →
      HoldLayoutOpen.Valid V rd G outside (Hs.layout (Hs.own₁ j l) baseVal bkVal r₁ x r₂ y)) ∧
    (∀ j l, j ≠ l → ∀ a t, (a, t) ∈ G.edges →
      |((Hs.layout (Hs.own₁ j l) baseVal bkVal r₁ x r₂ y).tbl a t -
          (Hs.layout Hs.own₀ baseVal bkVal r₁ x r₂ y).tbl a t) / pool a -
        ((if t = j then (y a - x a) / pool a else 0) -
          (if t = l then (y a - x a) / pool a else 0))| ≤ e_h) := by
  have hhost : ∀ a (i : Fin 4), exchPieceVal bkVal r₁ x r₂ y a (Sum.inr i) =
      (V (rd a)).val (slotListSet (Hs.piece (Sum.inr i))) := by
    intro a i
    fin_cases i
    · exact hr₁ a
    · change x a = (V (rd a)).val (slotListSet [Hs.X])
      rw [slotListSet_singleton, hx]
    · exact hr₂ a
    · change y a = (V (rd a)).val (slotListSet [Hs.Y])
      rw [slotListSet_singleton, hy]
  have hbkv : ∀ a c, a ∈ G.readers c ∪ G.readers Hs.d →
      exchPieceVal bkVal r₁ x r₂ y a (Sum.inl c) =
        (V (rd a)).val (slotListSet (Hs.piece (Sum.inl c))) := by
    intro a c hac
    change bkVal a c = (V (rd a)).val (slotListSet [Hs.bk c])
    rw [slotListSet_singleton, hbk a c hac]
  refine ⟨ownedLayout_openValid V rd G hv _ hbase fun a i hai => ?_,
    fun j l _ => ownedLayout_openValid V rd G hv _ hbase fun a i hai => ?_,
    fun j l hjl a t hat => exchangeHosts_err_open G Hs baseVal bkVal r₁ x r₂ y pool hpool hint₁
      hint₂ hjl a t hat⟩
  · rcases i with c | i
    · exact hbkv a c (Finset.mem_union_left _ (G.mem_readers.mpr hai))
    · exact hhost a i
  · rcases i with c | i
    · refine hbkv a c ?_
      have hown : Hs.own₁ j l (Sum.inl c) = if c = j ∨ c = l then Hs.d else c := rfl
      rw [hown] at hai
      by_cases hc : c = j ∨ c = l
      · rw [ite_eq_left hc] at hai
        exact Finset.mem_union_right _ (G.mem_readers.mpr hai)
      · rw [ite_eq_right hc] at hai
        exact Finset.mem_union_left _ (G.mem_readers.mpr hai)
    · exact hhost a i

/-! ## Part 5: Measured exits with constant refunds on open-edge layouts (Lemma A.2) -/

/-- The number of slots a refunded exit records is the length of its unspent bank. -/
lemma readLen_refundedExit {k : ℕ} (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot)
    (remVals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ) (S : Finset (Fin rem.length))
    (r_range : ℝ) (i₁ i₂ : Fin k) :
    readLen (refundedExit preGrants rem remVals preScores G M ρ w_star S r_range i₁ i₂) =
      rem.length := rfl

/-- A two-crop exit on the unspent bank `[C, R, Q]` records `3` slots. -/
lemma readLen_refundedExit_three {k : ℕ} (preGrants : Fin k → List CakeSlot) (C R Q : CakeSlot)
    (remVals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ) (S : Finset (Fin [C, R, Q].length))
    (r_range : ℝ) (i₁ i₂ : Fin k) :
    readLen (refundedExit preGrants [C, R, Q] remVals preScores G M ρ w_star S r_range i₁ i₂) =
      3 := rfl

/-- A two-crop exit on the unspent bank `[R, Q]` records `2` slots. -/
lemma readLen_refundedExit_two {k : ℕ} (preGrants : Fin k → List CakeSlot) (R Q : CakeSlot)
    (remVals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ) (S : Finset (Fin [R, Q].length))
    (r_range : ℝ) (i₁ i₂ : Fin k) :
    readLen (refundedExit preGrants [R, Q] remVals preScores G M ρ w_star S r_range i₁ i₂) =
      2 := rfl

/-- A short unspent bank satisfies the slot bound of a division. -/
lemma len_le_atomBound_of_le_three {k : ℕ} {rem : List CakeSlot} (h : rem.length ≤ 3) :
    rem.length ≤ (1000 * (k + 2)) ^ 10 :=
  h.trans ((by omega : 3 ≤ 1000 * (k + 2)).trans (Nat.le_self_pow (by norm_num) _))

/-- **A refunded exit on an open-edge layout.** The holdings of `L` stay as pre-grants with the
scores `scores + L.tbl`, which are correct on the open edges of `G`, and the unspent bank `rem`
covers the rest of the window with constant refund rates `ρ`. The outcome records `rem.length`
slots. -/
theorem refundedExit_open_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) (L : HoldLayout k) (hL : HoldLayoutOpen.Valid V rd G outside L)
    (rem : List CakeSlot) (hrem : SlotsDisjoint rem)
    (hout_disj : Disjoint outside (slotListSet rem))
    (hout_cover : outside ∪ slotListSet rem = bankSet)
    (remVals : Fin k → List ℝ) (hremVals : ∀ a, remVals a = rem.map (fun s => (V (rd a)).val s.toSet))
    (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ) (S : Finset (Fin rem.length))
    (r_range : ℝ) (i₁ i₂ : Fin k)
    (hρ : ∀ b, 0 ≤ ρ b)
    (hw_lo : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star) (hw : w_star ≤ 1 - ∑ b : Fin k, ρ b)
    (hcard : (Finset.univ.filter fun b : Fin k => ρ b ≠ 0).card ≤ 2 * H_levels k + 4)
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall
        (fun a' b' => (scores a' b' + L.tbl a' b') + ρ b' * (V (rd a')).val (slotListSet rem)) M a ≤
      tauParam k * ((1 - ∑ b : Fin k, ρ b) * (V (rd a)).val (slotListSet rem)))
    (hpos : ∀ a, 0 < (V (rd a)).val (slotListSet rem))
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hr_gap : r_range ≤
      |(∑ r ∈ S, (V (rd i₁)).val (rem.get r).toSet) / (V (rd i₁)).val (slotListSet rem) -
        (∑ r ∈ S, (V (rd i₂)).val (rem.get r).toSet) / (V (rd i₂)).val (slotListSet rem)|)
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid V rd bankSet G scores
      (refundedExit L.hold rem remVals (fun a t => scores a t + L.tbl a t) G M ρ w_star S r_range
        i₁ i₂) ∧
    readLen (refundedExit L.hold rem remVals (fun a t => scores a t + L.tbl a t) G M ρ w_star S
      r_range i₁ i₂) = rem.length :=
  ⟨refundedExit_valid V rd hk bankSet G scores L.hold rem remVals _ M ρ w_star S r_range i₁ i₂
    hL.1 hrem hL.2.1 (fun b => hout_disj.mono_left (hL.hold_subset b))
    (by rw [hL.2.2.1]; exact hout_cover) hremVals
    (fun a b hab => by simp only [hL.2.2.2 a b hab]) hρ hw_lo hw hcard hM hshort hpos hr_lo
    hr_gap hlen, rfl⟩

/-! ## Part 6: The complement of disjoint subslots in a slot -/

/-- The subslot `(max B.leftEnd (min a B.rightEnd), max a' (min b B.rightEnd)] ⊆ B`. -/
def mkClampedSlot (B : CakeSlot) (a b : ℝ) : CakeSlot :=
  let a' := B.clamp a
  let b' := max a' (B.clamp b)
  { leftEnd := a'
    rightEnd := b'
    hLeft := B.hLeft.trans (B.leftEnd_le_clamp a)
    hLe := le_max_left _ _
    hRight := (max_le (B.clamp_le_rightEnd a) (B.clamp_le_rightEnd b)).trans B.hRight }

lemma mkClampedSlot_toSet_of_bounds (B : CakeSlot) {a b : ℝ}
    (haL : B.leftEnd ≤ a) (hab : a ≤ b) (hbR : b ≤ B.rightEnd) :
    (mkClampedSlot B a b).toSet = Set.Ioc a b := by
  dsimp [mkClampedSlot, CakeSlot.toSet]
  have h1 : B.clamp a = a := B.clamp_eq_of_mem haL (hab.trans hbR)
  have h2 : B.clamp b = b := B.clamp_eq_of_mem (haL.trans hab) hbR
  rw [h1, h2, max_eq_right hab]

/-- The gaps of `B` from the cursor `cur` across a sorted list of disjoint slots. -/
noncomputable def slotGapsAux (B : CakeSlot) : ℝ → List CakeSlot → List CakeSlot
  | cur, [] => [mkClampedSlot B cur B.rightEnd]
  | cur, S :: rest => mkClampedSlot B cur S.leftEnd :: slotGapsAux B S.rightEnd rest

/-- The complement `B.toSet \ slotListSet active` as at most `active.length + 1` disjoint slots
(`0` queries): sort the nonempty active slots and take the gaps between them. -/
noncomputable def slotComplement (B : CakeSlot) (active : List CakeSlot) : List CakeSlot :=
  let posActive := sortSlots (active.filter fun S => decide (S.leftEnd < S.rightEnd))
  slotGapsAux B B.leftEnd posActive

private lemma slotGapsAux_spec (B : CakeSlot) :
    ∀ (xs : List CakeSlot) (cur : ℝ),
      B.leftEnd ≤ cur →
      cur ≤ B.rightEnd →
      (∀ S ∈ xs, S.leftEnd < S.rightEnd ∧ S.rightEnd ≤ B.rightEnd) →
      (∀ S ∈ xs, cur ≤ S.leftEnd) →
      xs.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) →
      (slotGapsAux B cur xs).length = xs.length + 1 ∧
      (∀ G ∈ slotGapsAux B cur xs, G.toSet ⊆ Set.Ioc cur B.rightEnd) ∧
      SlotsDisjoint (slotGapsAux B cur xs) ∧
      Disjoint (slotListSet (slotGapsAux B cur xs)) (slotListSet xs) ∧
      slotListSet (slotGapsAux B cur xs) ∪ slotListSet xs = Set.Ioc cur B.rightEnd
  | [], cur, hL, hR, _, _, _ => by
      dsimp [slotGapsAux]
      rw [slotListSet_singleton, slotListSet_nil, Set.union_empty,
        mkClampedSlot_toSet_of_bounds B hL hR le_rfl]
      exact ⟨rfl, fun G hG => by
          simp only [List.mem_singleton] at hG; subst hG
          rw [mkClampedSlot_toSet_of_bounds B hL hR le_rfl],
        List.pairwise_singleton _ _, disjoint_bot_right, rfl⟩
  | S :: rest, cur, hL, _, hbounds, hcur_le, hpw => by
      dsimp [slotGapsAux]
      obtain ⟨hS_lt, hS_R⟩ := hbounds S List.mem_cons_self
      have hcur_S : cur ≤ S.leftEnd := hcur_le S List.mem_cons_self
      obtain ⟨hS_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hhead_set : (mkClampedSlot B cur S.leftEnd).toSet = Set.Ioc cur S.leftEnd :=
        mkClampedSlot_toSet_of_bounds B hL hcur_S (hS_lt.le.trans hS_R)
      obtain ⟨hlen_tl, hsub_tl, hpw_tl, hdisj_tl, hunion_tl⟩ :=
        slotGapsAux_spec B rest S.rightEnd
          (hL.trans (hcur_S.trans hS_lt.le)) hS_R
          (fun T hT => hbounds T (List.mem_cons_of_mem S hT))
          hS_rest hpw_rest
      have hhead_disj_right : Disjoint (Set.Ioc cur S.leftEnd) (Set.Ioc S.leftEnd B.rightEnd) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hS_sub_right : S.toSet ⊆ Set.Ioc S.leftEnd B.rightEnd :=
        Set.Ioc_subset_Ioc_right hS_R
      have htl_sub_right : ∀ T ∈ slotGapsAux B S.rightEnd rest,
          T.toSet ⊆ Set.Ioc S.leftEnd B.rightEnd :=
        fun T hT => (hsub_tl T hT).trans (Set.Ioc_subset_Ioc_left hS_lt.le)
      have hrest_sub_right : slotListSet rest ⊆ Set.Ioc S.rightEnd B.rightEnd := by
        rw [← hunion_tl]; exact Set.subset_union_right
      have hS_disj_tl : Disjoint S.toSet (slotListSet (slotGapsAux B S.rightEnd rest)) := by
        have h0 : Disjoint (Set.Ioc S.leftEnd S.rightEnd) (Set.Ioc S.rightEnd B.rightEnd) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        refine h0.mono_right ?_
        rw [← hunion_tl]; exact Set.subset_union_left
      have hS_disj_rest : Disjoint S.toSet (slotListSet rest) :=
        (Set.Ioc_disjoint_Ioc_of_le le_rfl).mono_right hrest_sub_right
      refine ⟨by simp [hlen_tl], ?_, ?_, ?_, ?_⟩
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hmem
        · rw [hhead_set]; exact Set.Ioc_subset_Ioc_right (hS_lt.le.trans hS_R)
        · exact (htl_sub_right G hmem).trans (Set.Ioc_subset_Ioc_left hcur_S)
      · refine List.pairwise_cons.mpr ⟨fun T hT => ?_, hpw_tl⟩
        rw [hhead_set]
        exact hhead_disj_right.mono_right (htl_sub_right T hT)
      · rw [slotListSet_cons, slotListSet_cons]
        refine Disjoint.union_left ?_ ?_
        · rw [hhead_set]
          exact Disjoint.union_right
            (hhead_disj_right.mono_right hS_sub_right)
            (hhead_disj_right.mono_right
              (hrest_sub_right.trans (Set.Ioc_subset_Ioc_left hS_lt.le)))
        · exact Disjoint.union_right hS_disj_tl.symm hdisj_tl
      · rw [slotListSet_cons, slotListSet_cons, hhead_set]
        calc (Set.Ioc cur S.leftEnd ∪ slotListSet (slotGapsAux B S.rightEnd rest)) ∪
              (S.toSet ∪ slotListSet rest)
            = Set.Ioc cur S.leftEnd ∪ (S.toSet ∪
                (slotListSet (slotGapsAux B S.rightEnd rest) ∪ slotListSet rest)) := by
              ext x; simp only [Set.mem_union]; tauto
          _ = Set.Ioc cur S.leftEnd ∪
                (Set.Ioc S.leftEnd S.rightEnd ∪ Set.Ioc S.rightEnd B.rightEnd) := by
              rw [hunion_tl]; rfl
          _ = Set.Ioc cur S.leftEnd ∪ Set.Ioc S.leftEnd B.rightEnd := by
              rw [Set.Ioc_union_Ioc_eq_Ioc S.hLe hS_R]
          _ = Set.Ioc cur B.rightEnd :=
              Set.Ioc_union_Ioc_eq_Ioc hcur_S (hS_lt.le.trans hS_R)

/-- Empty slots do not change the union of a slot list. -/
lemma slotListSet_filter_pos (L : List CakeSlot) :
    slotListSet (L.filter fun S => decide (S.leftEnd < S.rightEnd)) = slotListSet L := by
  induction L with
  | nil => rfl
  | cons S rest ih =>
      by_cases hlt : S.leftEnd < S.rightEnd
      · rw [List.filter_cons_of_pos (by simpa using hlt), slotListSet_cons, slotListSet_cons, ih]
      · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
        have hemp : S.toSet = ∅ := by simp [CakeSlot.toSet, heq]
        rw [List.filter_cons_of_neg (by simpa using hlt), slotListSet_cons, hemp,
          Set.empty_union, ih]

/-- **The complement of disjoint subslots.** For disjoint slots `active` inside `B`, the slots of
`slotComplement B active` are disjoint, lie in `B`, are disjoint from `active`, number at most
`active.length + 1`, and together with `active` cover `B`. -/
theorem slotComplement_spec (B : CakeSlot) (active : List CakeSlot) (hpw : SlotsDisjoint active)
    (hsub : ∀ S ∈ active, S.toSet ⊆ B.toSet) :
    (slotComplement B active).length ≤ active.length + 1 ∧
    SlotsDisjoint (slotComplement B active) ∧
    (∀ G ∈ slotComplement B active, G.toSet ⊆ B.toSet) ∧
    Disjoint (slotListSet (slotComplement B active)) (slotListSet active) ∧
    slotListSet (slotComplement B active) ∪ slotListSet active = B.toSet := by
  dsimp only [slotComplement]
  set flt := active.filter fun S => decide (S.leftEnd < S.rightEnd)
  set posActive := sortSlots flt
  have hflt_set : slotListSet flt = slotListSet active := slotListSet_filter_pos active
  have hpos_set : slotListSet posActive = slotListSet active := by
    rw [← hflt_set]
    ext x
    simp only [slotListSet, Set.mem_iUnion]
    exact ⟨fun ⟨S, hS, hx⟩ => ⟨S, (perm_sortSlots flt).mem_iff.mp hS, hx⟩,
      fun ⟨S, hS, hx⟩ => ⟨S, (perm_sortSlots flt).mem_iff.mpr hS, hx⟩⟩
  have hpw' : active.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) := hpw
  have hpw_disj : posActive.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    (hpw'.sublist List.filter_sublist).perm (perm_sortSlots flt).symm (by
      intro x y h; exact h.symm)
  have hpw_le : posActive.Pairwise (fun S₁ S₂ => S₁.leftEnd ≤ S₂.leftEnd) :=
    pairwise_le_sortSlots flt
  have hpos_all : ∀ S ∈ posActive,
      B.leftEnd ≤ S.leftEnd ∧ S.leftEnd < S.rightEnd ∧ S.rightEnd ≤ B.rightEnd := by
    intro S hS
    have hm : S ∈ flt := (perm_sortSlots flt).mem_iff.mp hS
    have hlt : S.leftEnd < S.rightEnd := of_decide_eq_true (List.mem_filter.mp hm).2
    have hSB : S.toSet ⊆ B.toSet := hsub S (List.mem_of_mem_filter hm)
    have hR : S.rightEnd ≤ B.rightEnd := (hSB ⟨hlt, le_rfl⟩).2
    have hL : B.leftEnd ≤ S.leftEnd := by
      by_contra hgt
      have hlt_BS : S.leftEnd < B.leftEnd := lt_of_not_ge hgt
      let z := min S.rightEnd B.leftEnd
      have hzB : z ∈ B.toSet := hSB ⟨lt_min hlt hlt_BS, min_le_left _ _⟩
      exact lt_irrefl B.leftEnd (lt_of_lt_of_le hzB.1 (min_le_right _ _))
    exact ⟨hL, hlt, hR⟩
  have hpw_ord : posActive.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) := by
    suffices hgen : ∀ (xs : List CakeSlot),
        xs.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
        xs.Pairwise (fun S₁ S₂ => S₁.leftEnd ≤ S₂.leftEnd) →
        (∀ S ∈ xs, S.leftEnd < S.rightEnd) →
        xs.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) from
      hgen posActive hpw_disj hpw_le (fun S hS => (hpos_all S hS).2.1)
    intro xs
    induction xs with
    | nil => intros; exact List.Pairwise.nil
    | cons S rest ih =>
        intro hd hl hp
        obtain ⟨hd_h, hd_t⟩ := List.pairwise_cons.mp hd
        obtain ⟨hl_h, hl_t⟩ := List.pairwise_cons.mp hl
        refine List.pairwise_cons.mpr ⟨fun T hT => ?_,
          ih hd_t hl_t (fun U hU => hp U (List.mem_cons_of_mem S hU))⟩
        by_contra hnot
        have hlt_TS : T.leftEnd < S.rightEnd := lt_of_not_ge hnot
        let z := min S.rightEnd T.rightEnd
        have hzS : z ∈ S.toSet :=
          ⟨lt_of_le_of_lt (hl_h T hT) (lt_min hlt_TS (hp T (List.mem_cons_of_mem S hT))),
           min_le_left _ _⟩
        have hzT : z ∈ T.toSet :=
          ⟨lt_min hlt_TS (hp T (List.mem_cons_of_mem S hT)), min_le_right _ _⟩
        exact Set.disjoint_left.mp (hd_h T hT) hzS hzT
  obtain ⟨hlen_g, hsub_g, hpw_g, hdisj_g, hunion_g⟩ :=
    slotGapsAux_spec B posActive B.leftEnd le_rfl B.hLe
      (fun S hS => ⟨(hpos_all S hS).2.1, (hpos_all S hS).2.2⟩)
      (fun S hS => (hpos_all S hS).1) hpw_ord
  have hlen_le : posActive.length ≤ active.length := by
    rw [(perm_sortSlots flt).length_eq]
    exact List.length_filter_le _ active
  rw [hpos_set] at hdisj_g hunion_g
  exact ⟨by omega, hpw_g, hsub_g, hdisj_g, hunion_g⟩

/-! ## Part 7: Reading holdings on open edges -/

/-- Read buyer `a`'s value of the holdings `hold t` on every open edge `(a, t)`, slot by slot. The
table is `0` off the open edges. -/
noncomputable def readOpenHoldings {n k : ℕ} (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (hold : Fin k → List CakeSlot) : RWTree n (HoldLayout k) :=
  (runFin k fun t => runFin k fun a =>
      if (a, t) ∈ G.edges then (OracleLastStep2b.readList (rd a) (hold t)).map List.sum
      else .pure 0).map fun T => ⟨hold, fun a t => T t a⟩

/-- `readOpenHoldings` reads the holdings of title `t` once in every reader of `t`. -/
theorem readOpenHoldings_spec_raw {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (hold : Fin k → List CakeSlot) :
    RWTree.Spec V (fun L => L.hold = hold ∧ ∀ a t, (a, t) ∈ G.edges →
        L.tbl a t = ((hold t).map fun S => (V (rd a)).val S.toSet).sum)
      (∑ t, G.titleDeg t * (hold t).length) (readOpenHoldings rd G hold) := by
  have hcol : ∀ t, RWTree.Spec V
      (fun col : Fin k → ℝ => ∀ a, (a, t) ∈ G.edges →
        col a = ((hold t).map fun S => (V (rd a)).val S.toSet).sum)
      (∑ a, if (a, t) ∈ G.edges then (hold t).length else 0)
      (runFin k fun a =>
        if (a, t) ∈ G.edges then (OracleLastStep2b.readList (rd a) (hold t)).map List.sum
        else .pure 0) := by
    intro t
    refine spec_runFin k (fun a v => (a, t) ∈ G.edges →
        v = ((hold t).map fun S => (V (rd a)).val S.toSet).sum)
      (fun a => if (a, t) ∈ G.edges then (hold t).length else 0) _ fun a => ?_
    by_cases hat : (a, t) ∈ G.edges
    · rw [ite_eq_left hat, ite_eq_left hat]
      exact (OracleLastStep2b.readList_spec V (rd a) (hold t)).map fun vs hvs _ => by rw [hvs]
    · rw [ite_eq_right hat, ite_eq_right hat]
      exact .pure fun h => absurd h hat
  have hcost : (∑ t, ∑ a, if (a, t) ∈ G.edges then (hold t).length else 0) =
      ∑ t, G.titleDeg t * (hold t).length := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rfl
  have h := spec_runFin k (fun t (col : Fin k → ℝ) => ∀ a, (a, t) ∈ G.edges →
      col a = ((hold t).map fun S => (V (rd a)).val S.toSet).sum) _ _ hcol
  rw [hcost] at h
  unfold readOpenHoldings
  exact h.map fun T hT => ⟨rfl, fun a t hat => hT t a hat⟩

/-- **Reading a layout on open edges.** For disjoint holdings covering `outside`, the layout read by
`readOpenHoldings` is valid on open edges, within `∑_t deg(t) |hold t|` queries. -/
theorem readOpenHoldings_spec {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (hold : Fin k → List CakeSlot) (outside : Set ℝ)
    (hdisj : ∀ t, SlotsDisjoint (hold t))
    (hcross : Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (hold t₁)) (slotListSet (hold t₂)))
    (hcover : (⋃ t : Fin k, slotListSet (hold t)) = outside) :
    RWTree.Spec V (fun L => L.hold = hold ∧ HoldLayoutOpen.Valid V rd G outside L)
      (∑ t, G.titleDeg t * (hold t).length) (readOpenHoldings rd G hold) := by
  refine (readOpenHoldings_spec_raw V rd G hold).mono_post fun L ⟨hL, htbl⟩ => ⟨hL, ?_⟩
  unfold HoldLayoutOpen.Valid
  rw [hL]
  refine ⟨hdisj, hcross, hcover, fun a t hat => ?_⟩
  rw [htbl a t hat, val_slotListSet_eq_sum _ _ (hdisj t)]

/-- **The cost of reading a layout on open edges.** If every title other than a depot `d` of
minimum degree holds at most `c₁` slots, and the depot holds at most `c₂ k + c₃ m + c₄` slots, the
reading takes at most `c₁ |G| + c₂ |G| + c₃ k m + c₄ k` queries (`k deg(d) ≤ |G|`). -/
lemma readOpenHoldings_cost_le {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (hold : Fin k → List CakeSlot) (d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    {c₁ c₂ c₃ c₄ m : ℕ} (hper : ∀ t, t ≠ d → (hold t).length ≤ c₁)
    (hdep : (hold d).length ≤ c₂ * k + c₃ * m + c₄) :
    ∑ t, G.titleDeg t * (hold t).length ≤
      c₁ * G.numEdges + c₂ * G.numEdges + c₃ * k * m + c₄ * k := by
  have hkX : k * G.titleDeg d ≤ G.numEdges := by
    rw [← G.sum_titleDeg]
    calc k * G.titleDeg d = ∑ _l : Fin k, G.titleDeg d := by simp
      _ ≤ ∑ l : Fin k, G.titleDeg l := Finset.sum_le_sum fun l _ => hd l
  have hXk : G.titleDeg d ≤ k := by
    have h := Finset.card_le_univ (G.readers d)
    simpa [BipOpenGraph.titleDeg] using h
  have hrest : ∑ t ∈ Finset.univ.erase d, G.titleDeg t * (hold t).length ≤ c₁ * G.numEdges := by
    calc ∑ t ∈ Finset.univ.erase d, G.titleDeg t * (hold t).length
        ≤ ∑ t ∈ Finset.univ.erase d, G.titleDeg t * c₁ :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hper t (Finset.ne_of_mem_erase ht))
      _ ≤ ∑ t, G.titleDeg t * c₁ :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset d Finset.univ)
      _ = c₁ * G.numEdges := by rw [← Finset.sum_mul, G.sum_titleDeg, mul_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
  calc G.titleDeg d * (hold d).length +
        ∑ t ∈ Finset.univ.erase d, G.titleDeg t * (hold t).length
      ≤ G.titleDeg d * (c₂ * k + c₃ * m + c₄) + c₁ * G.numEdges :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hdep) hrest
    _ = c₂ * (k * G.titleDeg d) + c₃ * m * G.titleDeg d + c₄ * G.titleDeg d +
          c₁ * G.numEdges := by ring
    _ ≤ c₂ * G.numEdges + c₃ * m * k + c₄ * k + c₁ * G.numEdges := by gcongr
    _ = c₁ * G.numEdges + c₂ * G.numEdges + c₃ * k * m + c₄ * k := by ring

/-! ## Part 8: The `F`-test of the foreground arms -/

open Classical in
/-- The `F`-test of the foreground arms on their recorded readings (`0` queries): an arm and a buyer
whose reading is farther than `δ_raw` from `F`, if any (left arms first). -/
noncomputable def checkFgFTest {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) : Option (CakeSlot × Fin k) :=
  if hL : ∃ s i, P.δ_raw < |fgL s i - P.F| then
    some (S.fgLeft (Classical.choose hL), Classical.choose (Classical.choose_spec hL))
  else if hR : ∃ s i, P.δ_raw < |fgR s i - P.F| then
    some (S.fgRight (Classical.choose hR), Classical.choose (Classical.choose_spec hR))
  else none

/-- The measured exit of a failing arm: its indicator separates the failing buyer from the
reference buyer on the unit slot (`3 k` queries). -/
noncomputable def fgFailExit {k : ℕ} (P : StockParams (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (x : CakeSlot × Fin k) :
    RWTree k (UnitLastOutcome k) :=
  OracleLastStep2b.unitMeasured table P.G M x.1 x.2 P.r_ref

/-- When the check passes, every foreground arm passes the `F`-test in every buyer. -/
lemma checkFgFTest_none {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR)
    (h : checkFgFTest S fgL fgR = none) (s : Fin S.numForeground) (i : Fin k) :
    |B.normVal W i (S.fgLeft s).toSet - P.F| ≤ P.δ_raw ∧
      |B.normVal W i (S.fgRight s).toSet - P.F| ≤ P.δ_raw := by
  classical
  unfold checkFgFTest at h
  by_cases hL : ∃ s i, P.δ_raw < |fgL s i - P.F|
  · rw [dite_eq_left hL] at h; exact absurd h (by simp)
  · rw [dite_eq_right hL] at h
    by_cases hR : ∃ s i, P.δ_raw < |fgR s i - P.F|
    · rw [dite_eq_left hR] at h; exact absurd h (by simp)
    · push Not at hL hR
      rw [← (hfg s i).1, ← (hfg s i).2]
      exact ⟨hL s i, hR s i⟩

/-- A failing arm lies in the entrance bank and separates the failing buyer from the reference
buyer by more than `δ_raw`. -/
lemma checkFgFTest_some {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR)
    {x : CakeSlot × Fin k} (h : checkFgFTest S fgL fgR = some x) :
    x.1.toSet ⊆ B.bank.toSet ∧
      P.δ_raw < |B.normVal W x.2 x.1.toSet - B.normVal W P.r_ref x.1.toSet| := by
  classical
  unfold checkFgFTest at h
  by_cases hL : ∃ s i, P.δ_raw < |fgL s i - P.F|
  · rw [dite_eq_left hL] at h
    have hx := (Option.some.inj h).symm
    subst hx
    have hspec := Classical.choose_spec (Classical.choose_spec hL)
    dsimp only
    refine ⟨(hS.hFgSub _).1, ?_⟩
    rw [(hS.hFgRef _).1, ← (hfg _ _).1]
    exact hspec
  · rw [dite_eq_right hL] at h
    by_cases hR : ∃ s i, P.δ_raw < |fgR s i - P.F|
    · rw [dite_eq_left hR] at h
      have hx := (Option.some.inj h).symm
      subst hx
      have hspec := Classical.choose_spec (Classical.choose_spec hR)
      dsimp only
      refine ⟨(hS.hFgSub _).2, ?_⟩
      rw [(hS.hFgRef _).2, ← (hfg _ _).2]
      exact hspec
    · rw [dite_eq_right hR] at h; exact absurd h (by simp)

/-- **The measured exit of a failing arm.** On the unit slot, a failing arm gives a valid measured
division in `3 k` queries that records `3` slots. -/
theorem fgFailExit_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : OracleLastStep2b.InnerCtx W B P.G table M) (hδ : OracleLastStep2b.gapThr k ≤ P.δ_raw)
    {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR)
    {x : CakeSlot × Fin k} (h : checkFgFTest S fgL fgR = some x) :
    RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧
        OracleLastStep2b.LastCharge P.m P.G out ∧ readLen out = 3)
      (k * 3) (fgFailExit P table M x) := by
  obtain ⟨hsub, hgap⟩ := checkFgFTest_some hS hfg h
  rw [C.hbank] at hsub
  have hv := OracleLastStep2b.unitMeasured_spec C P.m x.1 hsub x.2 P.r_ref (hδ.trans hgap.le)
  have hl : RWTree.Spec W (fun out : UnitLastOutcome k => readLen out = 3) (k * 3)
      (fgFailExit P table M x) :=
    (OracleLastStep2b.readSlots_spec W (OracleLastStep2b.splitAround unitSlot x.1)).map
      fun _ _ => rfl
  exact (OracleLastStep2b.spec_and hv hl).mono_post fun out ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩

/-- **The `F`-test of the foreground arms.** Either some arm fails and its measured exit is valid
(`3 k` queries, `3` slots read), or every arm passes the test in every buyer. -/
theorem checkFgFTest_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : OracleLastStep2b.InnerCtx W B P.G table M) (hδ : OracleLastStep2b.gapThr k ≤ P.δ_raw)
    {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR) :
    (checkFgFTest S fgL fgR = none ∧
      ∀ s i, |B.normVal W i (S.fgLeft s).toSet - P.F| ≤ P.δ_raw ∧
        |B.normVal W i (S.fgRight s).toSet - P.F| ≤ P.δ_raw) ∨
    ∃ x, checkFgFTest S fgL fgR = some x ∧
      RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧
          OracleLastStep2b.LastCharge P.m P.G out ∧ readLen out = 3)
        (k * 3) (fgFailExit P table M x) := by
  cases h : checkFgFTest S fgL fgR with
  | none => exact Or.inl ⟨rfl, checkFgFTest_none hfg h⟩
  | some x => exact Or.inr ⟨x, rfl, fgFailExit_spec C hδ hS hfg h⟩

end LeanCubic.UpperBound.OracleLastOpenPay
