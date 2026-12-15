import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The completion step of the last scale

We build a concrete `OracleLastStep2b.CalibratedFiller` for the default stock parameters
`lastStockParams k m hm1 hmk G r d`, when `2 ≤ k` and the depot `d` has least degree, so that
`k * deg d ≤ |G|`. The completion step `fillComplement` also allows the excluded slots and the
reserve to contain a part of the calibration host (`FillPreExt`).

The step runs within `O(|G| + k m + k)` queries, as follows.

* **Reference cuts.** The reference buyer cuts the base remainder so that every title holds the
  same reference total in both layouts, and cuts both shell slots into equal grants.
* **Base test.** Every buyer's fixed holdings must agree with the reference buyer up to
  `(1000 k)^{-40}` of her bank. Otherwise a discrepant slot gives a measured exit.
* **Working slots.** Each of the two layouts is completed with its working slot, cut by the
  reference buyer along an optimal matching of the deficit model with its least subsidy. A layout
  whose shortfall is within `fillTol k` of the reserve is granted.
* **Anchor.** When both layouts fail, every buyer marks on the anchor host her shortfall scaled by
  `K_tax = (1000 k)^{100}`, and a signed pair of equal reference value is read on the source
  layout's working slot and spare. The anchor ends at the latest mark.
* **Rebalancing (Lemma C.4).** The anchor is withdrawn by shifting the shell boundaries of the
  retained layout. If the shift passes, the retained account pays a null division, a measured
  division on the anchor share, or a funded exchange (`fundedExchangeOpen`, with tables recorded on
  the open edges only). If it fails, Lemma A.2 returns to the source layout, crops the anchor host
  and the shell slot, moves the cropped hosts to the titles matched with the minimizers of the two
  crop shares, and pays a division with constant refunds.

The exports are `fillComplement_spec`, `calibratedFiller` and `runNonFineWithFiller_spec`.
-/

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part A: The funded exchange with tables recorded on open edges only

A holding layout read only at the open incidences of `G` cannot record its whole table. The
contract `FundedInput.ValidE` asks for the table only on open edges, and every statement of the
funded exchange holds unchanged, since both its choices and its outcomes look only at open edges. -/

/-- A holding layout whose table is recorded at the open edges of `G`. -/
def HoldValidOn {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (outside : Set ℝ) (L : HoldLayout k) : Prop :=
  (∀ t, SlotsDisjoint (L.hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (L.hold t₁)) (slotListSet (L.hold t₂))) ∧
  (⋃ t : Fin k, slotListSet (L.hold t)) = outside ∧
  (∀ a t, (a, t) ∈ G.edges → L.tbl a t = (V (rd a)).val (slotListSet (L.hold t)))

lemma HoldValidOn.hold_subset {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {outside : Set ℝ} {L : HoldLayout k}
    (hL : HoldValidOn V rd G outside L) (t : Fin k) :
    slotListSet (L.hold t) ⊆ outside := by
  rw [← hL.2.2.1]; exact Set.subset_iUnion (fun t' => slotListSet (L.hold t')) t

/-- The contract of a funded signed exchange with tables recorded on open edges. -/
structure FundedValidE {n k : ℕ} (V : Fin n → CakeValuation) (bankSet outside : Set ℝ)
    (t₀ ymax e_h : ℝ) (I : FundedInput n k) : Prop where
  hk2 : 2 ≤ k
  pool_disj : SlotsDisjoint (I.runSlot :: I.otherSlots)
  poolVal_eq : ∀ a, I.poolVal a = (V (I.rd a)).val (slotListSet (I.runSlot :: I.otherSlots))
  pool_pos : ∀ a, 0 < I.poolVal a
  runRef_eq : I.runRefVal = (V (I.rd I.r₀)).val I.runSlot.toSet
  runRef_pos : 0 < I.runRefVal
  out_disj : Disjoint outside (slotListSet (I.runSlot :: I.otherSlots))
  out_cover : outside ∪ slotListSet (I.runSlot :: I.otherSlots) = bankSet
  L₀_valid : HoldValidOn V I.rd I.G outside I.L₀
  M₀_perfect : I.G.IsPerfectMatching I.M₀
  t₀_nonneg : 0 ≤ t₀
  t₀_le : t₀ ≤ tauParam k
  M₀_short : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
    t₀ * I.poolVal a
  g_pos : 0 < I.g
  range : ∃ i₁ i₂, I.g ≤ I.y i₂ - I.y i₁
  y_le : ∀ a, |I.y a| ≤ ymax
  install_valid : ∀ j l, j ≠ l → HoldValidOn V I.rd I.G outside (I.install j l)
  install_err : ∀ j l, j ≠ l → ∀ a t, (a, t) ∈ I.G.edges →
    |((I.install j l).tbl a t - I.L₀.tbl a t) / I.poolVal a -
      ((if t = j then I.y a else 0) - (if t = l then I.y a else 0))| ≤ e_h
  e_h_nonneg : 0 ≤ e_h
  e_h_small : 16 * (k : ℝ) ^ 2 * e_h ≤ I.g
  afford : (k : ℝ) ^ 2 * (t₀ + 2 * ymax + 2 * e_h + I.g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4
  gap_floor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k)
  len : 1 + (I.otherSlots.length + 1 + k) ≤ (1000 * (k + 2)) ^ 10

theorem compactExit_validE {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (pool : List CakeSlot) (hpool : SlotsDisjoint pool)
    (poolVal : Fin k → ℝ) (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet pool))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k))
    (L₀ : HoldLayout k) (hL₀ : HoldValidOn V rd G outside L₀)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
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
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ IsUnitDivision out)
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
  refine ⟨?_, trivial⟩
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

section JoinRawE

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {pool : List CakeSlot} {L : HoldLayout k} {grants : Fin k → List CakeSlot} {tail : CakeSlot}
  {G : BipOpenGraph (Fin k) (Fin k)}

lemma joinRaw_factsE
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (hL : HoldValidOn V rd G outside L)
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
  have hpool_sub : ∀ t, slotListSet (grants t) ⊆ slotListSet pool := by
    intro t; rw [← hunion]
    exact Set.subset_union_of_subset_left
      (Set.subset_iUnion (fun t' => slotListSet (grants t')) t) _
  have hhp : ∀ t t', Disjoint (slotListSet (L.hold t)) (slotListSet (grants t')) :=
    fun t t' => (hout_disj.mono_left (hL.hold_subset t)).mono_right (hpool_sub t')
  refine ⟨fun t => slotsDisjoint_append (hL.1 t) (hgd t) (hhp t t), ?_, fun t => ?_, ?_,
    fun a t hat => ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (hL.2.1 hne) (hhp t₁ t₂))
      (Disjoint.union_right (hhp t₂ t₁).symm (hgc hne))
  · rw [slotListSet_append]
    exact Disjoint.union_left ((hout_disj.mono_left (hL.hold_subset t)).mono_right htsub)
      (hgt t)
  · simp only [slotListSet_append, Set.iUnion_union_distrib]
    rw [hL.2.2.1, Set.union_assoc, hunion]; exact hout_cover
  · rw [slotListSet_append, (V (rd a)).val_union_disjoint (hhp t t) (measurableSet_slotListSet _),
      hL.2.2.2 a t hat]

end JoinRawE

theorem payOpen_specE {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : HoldValidOn V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (L : HoldLayout k) (hL : HoldValidOn V rd G outside L) (M : Fin k ≃ Fin k)
    (hM : G.IsPerfectMatching M)
    (p : Fin k → ℝ)
    (hp_supp : G.IsSupportingSubsidy (fun i l => (scores i l + L.tbl i l) / poolVal i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (h : ℝ) (hh : 0 < h) (goal : PayGoal k) (hgoal : goal.Ok G M)
    (hslack : ∀ i l, (i, l) ∈ goal.desig G →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => (scores i' l' + L.tbl i' l') / poolVal i') M p i l)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out)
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
    obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinRaw_factsE hout_disj hout_cover hL hgd htsub' hgp
      hgt hcov
    refine .pure ?_
    cases goal with
    | delete D =>
        obtain ⟨hD, hDne, hMD⟩ := hgoal
        refine ⟨⟨hjd, hjc, hjt, hjcov, htpos, htv, ?_, Finset.sdiff_subset,
          Finset.card_lt_card (Finset.sdiff_ssubset hD hDne),
          fun i => Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩,
          fun a => ?_, fun a b hab hnot => ?_⟩, rfl⟩
        · intro a t hat
          have hat' := (Finset.mem_sdiff.mp hat).1
          rw [hjval a t hat']; dsimp only; rw [hogv a t hat']; ring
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
          inv_pow_84_le_one hk1, fun _ => by simp, by simp, hMs, fun a => ?_, ?_, ?_⟩, trivial⟩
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
    have hc := compactExit_validE V rd hk1 bankSet outside (runSlot :: otherSlots) hpool poolVal
      hpoolVal hpool_pos hout_disj hout_cover G L₀ hL₀ scores M₀ hM₀ hshort₀ piece hpd hpsub i₁ i₂
      he_pos hgap' hr_le hfloor (by simpa using hlen)
    refine (hc.mono_budget ?_).mono_post fun out ⟨hv, hdiv⟩ => ⟨hv, ?_⟩
    · simp only [List.length_cons]
      have := Nat.mul_le_mul_left 2 hplen
      omega
    · cases goal <;> cases out <;> simp_all [PayGoal.Extra, IsUnitDivision]

/-- The score of a perfect matching of `G` on a table bounded on the edges of `G`. -/
lemma abs_matchingScore_le_onEdges {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (E : Fin k → Fin k → ℝ) {e : ℝ} (hE : ∀ a t, (a, t) ∈ G.edges → |E a t| ≤ e)
    {M : Fin k ≃ Fin k} (hM : M ∈ G.perfectMatchings) :
    |BipOpenGraph.matchingScore E M| ≤ k * e := by
  have hMp := G.mem_perfectMatchings.mp hM
  unfold BipOpenGraph.matchingScore
  calc |∑ i : Fin k, E i (M i)| ≤ ∑ i : Fin k, |E i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, e := Finset.sum_le_sum fun i _ => hE i (M i) (hMp i)
    _ = k * e := by simp

theorem fundedExchangeOpen_specE {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (I : FundedInput n k) {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    (hI : FundedValidE V bankSet outside t₀ ymax e_h I)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k) / (I.otherSlots.length + 2))
    (hlen : 1 + 2 * (I.otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V
      (fun out => out.Valid V I.rd bankSet I.G I.scores ∧ HalvesDegree I.G out)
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
    hfloor.trans (div_le_div_of_nonneg_right (paymentReadTol_mono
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
    have hLvalid : HoldValidOn V I.rd I.G outside L := by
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
      have h1 := abs_matchingScore_le_onEdges I.G E hE hM
      have h2 := abs_matchingScore_le_onEdges I.G E hE hM'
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
    have hpay := payOpen_specE V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
      I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos hI.out_disj
      hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved L hLvalid M hMperf p
      hsupp hp_sum (I.hEx / k) (by unfold FundedInput.hEx; positivity) (.delete D)
      ⟨hD, hDne, hMD⟩ (fun i l hil => hslack i l hil) hfloor_hEx hlen
    refine hpay.mono_post fun out ⟨hv, hext⟩ => ⟨hv, ?_⟩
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
    have hpay := payOpen_specE V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
      I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos hI.out_disj
      hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved I.L₀ hI.L₀_valid M
      hMperf p hsupp hp_sum (I.ζ / k) (by positivity)
      (.split (LastScale.survivingGraph I.G hMne I.baseTable I.ζ))
      ⟨fun e he => (LastScale.mem_survivingGraph_edges.mp he).1, fun h => hconn h.1, hMs⟩
      (fun i l hil => by
        obtain ⟨hilG, hilS⟩ := Finset.mem_sdiff.mp hil
        refine hslack i l (Finset.mem_filter.mpr ⟨hilG, ?_⟩)
        by_contra hnl
        exact hilS (LastScale.mem_survivingGraph_edges.mpr ⟨hilG, hnl⟩))
      hfloor hlen
    refine hpay.mono_post fun out ⟨hv, hext⟩ => ⟨hv, ?_⟩
    cases out with
    | continuation => exact hext.elim
    | completion => trivial
    | division => trivial

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Part B: Slot tools

The complement of a list of slots inside a host, and the extraction of an equal-reference pair on
two hosts from a failed list comparison (Lemma A.4 with spare-host separation). -/

/-- Directly evaluate each segment of `segs : List ChartSeg` in buyer `a : Fin k` (`segs.length`
queries), giving `W.segs.map (fun s => (u a).val (Set.Icc s.a s.b))` definitionally. -/
noncomputable def evalChartSegList {k : ℕ} (a : Fin k) :
    List ChartSeg → RWTree k (List ℝ)
  | [] => .pure []
  | s :: ss =>
      if 0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1 then
        RWTree.eval a s.a s.b fun v =>
          (evalChartSegList a ss).map fun rest => v :: rest
      else
        .pure []

lemma evalChartSegList_spec {k : ℕ} (u : Fin k → CakeValuation) (a : Fin k) :
    ∀ {segs : List ChartSeg},
      (∀ s ∈ segs, s.Valid) →
      RWTree.Spec u
        (fun out => out = segs.map (fun s => (u a).val (Set.Icc s.a s.b)))
        segs.length
        (evalChartSegList a segs)
  | [], _ => .pure rfl
  | s :: ss, hval => by
      have hs : s.Valid := hval s List.mem_cons_self
      have hcond : 0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1 := ⟨hs.1, hs.2.1, hs.2.2⟩
      dsimp [evalChartSegList]
      rw [ite_eq_left hcond]
      refine .eval hs.1 hs.2.1 hs.2.2 ?_
      refine (evalChartSegList_spec u a (fun t ht => hval t (List.mem_cons_of_mem s ht))).map ?_
      intro rest hrest
      rw [hrest]
      rfl

/-- Convert a `CakeSlot` `S` into its half-open valid `ChartSeg` `⟨S.leftEnd, S.rightEnd, false⟩`. -/
def slotToBox (S : CakeSlot) : ChartSeg :=
  ⟨S.leftEnd, S.rightEnd, false⟩

lemma slotToBox_valid (S : CakeSlot) : (slotToBox S).Valid :=
  ⟨S.hLeft, S.hLe, S.hRight⟩

lemma slotToBox_toSet (S : CakeSlot) : (slotToBox S).toSet = Set.Ico S.leftEnd S.rightEnd := by
  simp [slotToBox, ChartSeg.toSet]

lemma val_slotsToValidChart_restrict_slotToBox (v : CakeValuation)
    {hosts : List CakeSlot} {S H : CakeSlot}
    (hH_mem : H ∈ hosts) (hS_sub : S.toSet ⊆ H.toSet) :
    v.val ((slotsToValidChart hosts).restrict (slotToBox S)).toSet = v.val S.toSet := by
  rw [Chart.restrict_toSet, slotToBox_toSet]
  by_cases hlt : S.leftEnd < S.rightEnd
  · have hH_bounds : H.leftEnd ≤ S.leftEnd ∧ S.rightEnd ≤ H.rightEnd := by
      have hm : S.rightEnd ∈ S.toSet := ⟨hlt, le_rfl⟩
      have hmH : S.rightEnd ∈ H.toSet := hS_sub hm
      refine ⟨?_, hmH.2⟩
      by_contra hgt
      have hlt_HS : S.leftEnd < H.leftEnd := lt_of_not_ge hgt
      let z := min S.rightEnd H.leftEnd
      have hzS : z ∈ S.toSet := ⟨lt_min hlt hlt_HS, min_le_left _ _⟩
      have hzH : z ∈ H.toSet := hS_sub hzS
      exact lt_irrefl H.leftEnd (lt_of_lt_of_le hzH.1 (min_le_right _ _))
    have hico_sub : Set.Ico S.leftEnd S.rightEnd ⊆ (slotsToValidChart hosts).toSet := by
      rw [slotsToValidChart_toSet]
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨H, hH_mem, ?_⟩
      rw [slotToChart_toSet]
      exact ⟨hH_bounds.1.trans hx.1, hx.2.trans_le hH_bounds.2⟩
    rw [Set.inter_eq_right.mpr hico_sub, ← slotToChart_toSet, slotToChart_val]
  · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
    simp [CakeSlot.toSet, heq]

lemma slotsToValidChart_length_le (L : List CakeSlot) :
    (slotsToValidChart L).segs.length ≤ L.length := by
  unfold slotsToValidChart
  rw [List.length_map, (perm_sortSlots _).length_eq]
  exact List.length_filter_le _ L

lemma slotToBox_subset_of_subset {S H : CakeSlot} (hsub : S.toSet ⊆ H.toSet) :
    (slotToBox S).toSet ⊆ (slotToBox H).toSet := by
  rw [slotToBox_toSet, slotToBox_toSet]
  by_cases hlt : S.leftEnd < S.rightEnd
  · have hm : S.rightEnd ∈ H.toSet := hsub ⟨hlt, le_rfl⟩
    have hL : H.leftEnd ≤ S.leftEnd := by
      by_contra hgt
      have hlt_HS : S.leftEnd < H.leftEnd := lt_of_not_ge hgt
      let z := min S.rightEnd H.leftEnd
      have hzH : z ∈ H.toSet := hsub ⟨lt_min hlt hlt_HS, min_le_left _ _⟩
      exact lt_irrefl H.leftEnd (lt_of_lt_of_le hzH.1 (min_le_right _ _))
    exact fun x hx => ⟨hL.trans hx.1, hx.2.trans_le hm.2⟩
  · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
    simp [heq]

lemma chartBoxToSlot_val_of_subset_slotToBox (v : CakeValuation)
    {hosts : List CakeSlot} {H : CakeSlot} {box : ChartSeg}
    (hH_mem : H ∈ hosts) (hbox_val : box.Valid)
    (hsub : box.toSet ⊆ (slotToBox H).toSet) :
    v.val (chartBoxToSlot H box).toSet =
      v.val ((slotsToValidChart hosts).restrict box).toSet := by
  have hbox_H : box.toSet ⊆ (slotToChart H).toSet := by
    rwa [slotToChart_toSet, ← slotToBox_toSet]
  have hH_W : (slotToChart H).toSet ⊆ (slotsToValidChart hosts).toSet := by
    rw [slotsToValidChart_toSet]
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨H, hH_mem, hx⟩
  rw [chartBoxToSlot_val v H hbox_val, Chart.restrict_toSet, Chart.restrict_toSet,
    Set.inter_eq_right.mpr hbox_H, Set.inter_eq_right.mpr (hbox_H.trans hH_W)]

/-- Extract two separated equal-`r_ref` subslots `(X ⊆ W_slot, Y ⊆ spareSlot)` from a working-slot
list inequality `μ(L_slots) ≥ μ(R_slots)` and `v_i(R_slots) - v_i(L_slots) ≥ gap > 0`
(`L_slots.length + R_slots.length ≤ 14`) using `intervalListTest` + `separateSameHostPair`! -/
noncomputable def extractSlotShortfallPair {k : ℕ}
    (EB : EntranceBank k (Fin k))
    (r_ref i_v : Fin k)
    (W_slot spareSlot : CakeSlot)
    (L_slots R_slots : List CakeSlot) :
    RWTree k (CakeSlot × CakeSlot × ℝ) :=
  let W_chart := slotsToValidChart [W_slot, spareSlot]
  let i_μ_idx := EB.buyerIdx r_ref
  let i_v_idx := EB.buyerIdx i_v
  (evalChartSegList i_μ_idx W_chart.segs).bind fun wvals_μ =>
    (evalChartSegList i_v_idx W_chart.segs).bind fun wvals_v =>
      (intervalListTest W_chart i_μ_idx i_v_idx wvals_μ wvals_v
        (L_slots.map slotToBox) (R_slots.map slotToBox)).bind fun LR0 =>
        (separateSameHostPair W_chart i_μ_idx i_v_idx wvals_μ wvals_v
          LR0.1 LR0.2 (slotToBox spareSlot)).bind fun LR =>
          let X := chartBoxToSlot W_slot LR.1
          let Y := chartBoxToSlot spareSlot LR.2
          (EB.evalNormSlot i_v X).bind fun vx =>
            (EB.evalNormSlot i_v Y).map fun vy =>
              (X, Y, vx - vy)

theorem extractSlotShortfallPair_spec {k : ℕ}
    (u : Fin k → CakeValuation)
    (EB : EntranceBank k (Fin k))
    (r_ref i_v : Fin k)
    (W_slot spareSlot : CakeSlot)
    (L_slots R_slots : List CakeSlot)
    {F gap : ℝ}
    (hDisjWS : Disjoint W_slot.toSet spareSlot.toSet)
    (hW_ref : EB.normVal u r_ref W_slot.toSet = F)
    (hSp_ref : EB.normVal u r_ref spareSlot.toSet = F)
    (hL_sub : ∀ S ∈ L_slots, S.toSet ⊆ W_slot.toSet)
    (hR_sub : ∀ S ∈ R_slots, S.toSet ⊆ W_slot.toSet)
    (hlen : L_slots.length + R_slots.length ≤ 14)
    (hμ_ge : (R_slots.map fun S => EB.normVal u r_ref S.toSet).sum ≤
             (L_slots.map fun S => EB.normVal u r_ref S.toSet).sum)
    (hgap_pos : 0 < gap)
    (hv_gap : gap ≤
              (R_slots.map fun S => EB.normVal u i_v S.toSet).sum -
              (L_slots.map fun S => EB.normVal u i_v S.toSet).sum) :
    RWTree.Spec u
      (fun res =>
        res.1.toSet ⊆ W_slot.toSet ∧
        res.2.1.toSet ⊆ spareSlot.toSet ∧
        Disjoint res.1.toSet res.2.1.toSet ∧
        EB.normVal u r_ref res.1.toSet = EB.normVal u r_ref res.2.1.toSet ∧
        res.2.2 = EB.normVal u i_v res.1.toSet - EB.normVal u i_v res.2.1.toSet ∧
        gap / 200 ≤ |res.2.2|)
      155
      (extractSlotShortfallPair EB r_ref i_v W_slot spareSlot L_slots R_slots) := by
  unfold extractSlotShortfallPair
  set W_chart := slotsToValidChart [W_slot, spareSlot]
  set i_μ_idx := EB.buyerIdx r_ref
  set i_v_idx := EB.buyerIdx i_v
  have hpw_WS : ([W_slot, spareSlot] : List CakeSlot).Pairwise
      (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    List.pairwise_cons.mpr ⟨fun T hT => by
      simp only [List.mem_singleton] at hT; subst hT; exact hDisjWS,
      List.pairwise_singleton _ _⟩
  have hW_valid : W_chart.Valid := slotsToValidChart_valid hpw_WS
  have hW_len : W_chart.segs.length ≤ 2 :=
    (slotsToValidChart_length_le [W_slot, spareSlot]).trans (by simp)
  have href_raw_pos : 0 < EB.rawBankVal r_ref := EB.hRawPos r_ref
  have hv_raw_pos : 0 < EB.rawBankVal i_v := EB.hRawPos i_v
  have hidx_ref := evalChartSegList_spec u i_μ_idx (fun s hs => hW_valid.1 s hs)
  have hidx_v := evalChartSegList_spec u i_v_idx (fun s hs => hW_valid.1 s hs)
  have hbud_all :
      W_chart.segs.length + (W_chart.segs.length +
        ((9 * ((L_slots.map slotToBox).length + (R_slots.map slotToBox).length) + 9) +
          (11 + (1 + 1)))) ≤ 155 := by
    simp only [List.length_map]
    omega
  refine (hidx_ref.bind fun wvals_μ hw_μ => ?_).mono_budget hbud_all
  refine hidx_v.bind fun wvals_v hw_v => ?_
  have hlist_sum_eq : ∀ (a : Fin k) (xs : List CakeSlot),
      (∀ S ∈ xs, S.toSet ⊆ W_slot.toSet) →
      ((xs.map slotToBox).map (fun b => (u (EB.buyerIdx a)).val (W_chart.restrict b).toSet)).sum =
        (xs.map fun S => EB.normVal u a S.toSet).sum * EB.rawBankVal a := by
    intro a xs hsub
    induction xs with
    | nil => simp
    | cons S rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [val_slotsToValidChart_restrict_slotToBox (u (EB.buyerIdx a))
              List.mem_cons_self (hsub S List.mem_cons_self),
            ih (fun T hT => hsub T (List.mem_cons_of_mem S hT))]
        unfold EntranceBank.normVal
        rw [add_mul, div_mul_cancel₀ _ (EB.hRawPos a).ne']
  have hL_valid : ∀ b ∈ L_slots.map slotToBox, b.Valid := by
    intro b hb; rcases List.mem_map.mp hb with ⟨S, _, rfl⟩; exact slotToBox_valid S
  have hR_valid : ∀ b ∈ R_slots.map slotToBox, b.Valid := by
    intro b hb; rcases List.mem_map.mp hb with ⟨S, _, rfl⟩; exact slotToBox_valid S
  have hμ_raw_ge :
      (((R_slots.map slotToBox).map fun b => (u i_μ_idx).val (W_chart.restrict b).toSet)).sum ≤
        (((L_slots.map slotToBox).map fun b => (u i_μ_idx).val (W_chart.restrict b).toSet)).sum := by
    rw [hlist_sum_eq r_ref R_slots hR_sub, hlist_sum_eq r_ref L_slots hL_sub]
    exact mul_le_mul_of_nonneg_right hμ_ge href_raw_pos.le
  have hv_raw_gap :
      gap * EB.rawBankVal i_v ≤
        (((R_slots.map slotToBox).map fun b => (u i_v_idx).val (W_chart.restrict b).toSet)).sum -
        (((L_slots.map slotToBox).map fun b => (u i_v_idx).val (W_chart.restrict b).toSet)).sum := by
    rw [hlist_sum_eq i_v R_slots hR_sub, hlist_sum_eq i_v L_slots hL_sub, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hv_gap hv_raw_pos.le
  have hv_raw_gt :
      (((L_slots.map slotToBox).map fun b => (u i_v_idx).val (W_chart.restrict b).toSet)).sum <
        (((R_slots.map slotToBox).map fun b => (u i_v_idx).val (W_chart.restrict b).toSet)).sum := by
    have : 0 < gap * EB.rawBankVal i_v := mul_pos hgap_pos hv_raw_pos
    linarith
  refine (lemma_A4_part1_list_alignment u W_chart hW_valid i_μ_idx i_v_idx wvals_μ wvals_v
    (L_slots.map slotToBox) (R_slots.map slotToBox) hw_μ hw_v hL_valid hR_valid
    hμ_raw_ge hv_raw_gt).bind ?_
  rintro LR0 ⟨hv0_1, hv0_2, _, _, hsub0_1, hsub0_2, _, hdisj0, hμ0_eq, hgap0⟩
  have hsub_W : ∀ {b : ChartSeg},
      (∃ b₀ ∈ ChartSeg.empty :: (L_slots.map slotToBox ++ R_slots.map slotToBox),
        b.toSet ⊆ b₀.toSet) →
      b.toSet ⊆ (slotToBox W_slot).toSet := by
    rintro b ⟨b₀, hb₀, hsub⟩
    rcases List.mem_cons.mp hb₀ with rfl | hmem
    · simp at hsub; rw [hsub]; exact Set.empty_subset _
    · rcases List.mem_append.mp hmem with hL | hR
      · rcases List.mem_map.mp hL with ⟨S, hSL, rfl⟩
        exact hsub.trans (slotToBox_subset_of_subset (hL_sub S hSL))
      · rcases List.mem_map.mp hR with ⟨S, hSR, rfl⟩
        exact hsub.trans (slotToBox_subset_of_subset (hR_sub S hSR))
  have hdisj_hosts : Disjoint (W_chart.restrict (slotToBox W_slot)).toSet
      (W_chart.restrict (slotToBox spareSlot)).toSet := by
    rw [Chart.restrict_toSet, Chart.restrict_toSet, slotToBox_toSet, slotToBox_toSet,
      ← slotToChart_toSet, ← slotToChart_toSet]
    exact (slotToChart_disjoint hDisjWS).mono Set.inter_subset_right Set.inter_subset_right
  have hspare_fit :
      (u i_μ_idx).val (W_chart.restrict (slotToBox W_slot)).toSet / 2 ≤
        (u i_μ_idx).val (W_chart.restrict (slotToBox spareSlot)).toSet := by
    rw [val_slotsToValidChart_restrict_slotToBox (u i_μ_idx) List.mem_cons_self Set.Subset.rfl,
        val_slotsToValidChart_restrict_slotToBox (u i_μ_idx)
          (List.mem_cons_of_mem W_slot (List.mem_singleton_self spareSlot)) Set.Subset.rfl]
    have h1 : (u i_μ_idx).val W_slot.toSet = F * EB.rawBankVal r_ref := by
      rw [← hW_ref]; unfold EntranceBank.normVal
      exact (div_mul_cancel₀ _ href_raw_pos.ne').symm
    have h2 : (u i_μ_idx).val spareSlot.toSet = F * EB.rawBankVal r_ref := by
      rw [← hSp_ref]; unfold EntranceBank.normVal
      exact (div_mul_cancel₀ _ href_raw_pos.ne').symm
    rw [h1, h2]
    have hF_nn : 0 ≤ F * EB.rawBankVal r_ref := by rw [← h1]; exact (u i_μ_idx).val_nonneg _
    linarith
  refine (lemma_A4_spare_host_separation u W_chart hW_valid i_μ_idx i_v_idx wvals_μ wvals_v
    LR0.1 LR0.2 (slotToBox W_slot) (slotToBox spareSlot) hw_μ hw_v
    hv0_1 hv0_2 (slotToBox_valid spareSlot) (hsub_W hsub0_1) (hsub_W hsub0_2)
    hdisj0 hdisj_hosts hμ0_eq hspare_fit).bind ?_
  rintro LR ⟨hv1, hv2, hsub1, hsub2, _, hμ_eq, hgap_sep⟩
  set X := chartBoxToSlot W_slot LR.1
  set Y := chartBoxToSlot spareSlot LR.2
  refine (EB.spec_evalNormSlot u i_v X).bind fun vx hvx => ?_
  refine (EB.spec_evalNormSlot u i_v Y).map fun vy hvy => ?_
  have hX_sub : X.toSet ⊆ W_slot.toSet := chartBoxToSlot_subset W_slot LR.1
  have hY_sub : Y.toSet ⊆ spareSlot.toSet := chartBoxToSlot_subset spareSlot LR.2
  have hX_val : ∀ a : Fin k, (u (EB.buyerIdx a)).val X.toSet =
      (u (EB.buyerIdx a)).val (W_chart.restrict LR.1).toSet :=
    fun a => chartBoxToSlot_val_of_subset_slotToBox (u (EB.buyerIdx a))
      List.mem_cons_self hv1 hsub1
  have hY_val : ∀ a : Fin k, (u (EB.buyerIdx a)).val Y.toSet =
      (u (EB.buyerIdx a)).val (W_chart.restrict LR.2).toSet :=
    fun a => chartBoxToSlot_val_of_subset_slotToBox (u (EB.buyerIdx a))
      (List.mem_cons_of_mem W_slot (List.mem_singleton_self spareSlot)) hv2 hsub2
  refine ⟨hX_sub, hY_sub, hDisjWS.mono hX_sub hY_sub, ?_, by rw [hvx, hvy], ?_⟩
  · unfold EntranceBank.normVal
    rw [hX_val r_ref, hY_val r_ref, hμ_eq]
  · rw [hvx, hvy]
    unfold EntranceBank.normVal
    rw [hX_val i_v, hY_val i_v, ← sub_div, abs_div, abs_of_pos hv_raw_pos]
    set t := (L_slots.map slotToBox).length + (R_slots.map slotToBox).length
    have ht_le : (t : ℝ) ≤ 14 := by
      dsimp [t]; simp only [List.length_map] at hlen ⊢; exact_mod_cast hlen
    have hden_le : 2 * (6 * (t : ℝ) + 4) ≤ 200 := by linarith
    have hden_pos : (0 : ℝ) < 6 * (t : ℝ) + 4 := by positivity
    have hraw_sep :
        (gap * EB.rawBankVal i_v) / 200 ≤
          |(u i_v_idx).val (W_chart.restrict LR.1).toSet -
            (u i_v_idx).val (W_chart.restrict LR.2).toSet| := by
      have h1 : (gap * EB.rawBankVal i_v) / 200 ≤
          ((gap * EB.rawBankVal i_v) / (6 * (t : ℝ) + 4)) / 2 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (mul_pos hgap_pos hv_raw_pos).le
          (mul_pos hden_pos zero_lt_two) (by linarith)
      have h2 : ((gap * EB.rawBankVal i_v) / (6 * (t : ℝ) + 4)) / 2 ≤
          |(u i_v_idx).val (W_chart.restrict LR0.1).toSet -
            (u i_v_idx).val (W_chart.restrict LR0.2).toSet| / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (div_le_div_of_nonneg_right hv_raw_gap hden_pos.le).trans hgap0
      exact (h1.trans h2).trans hgap_sep
    have hdiv := div_le_div_of_nonneg_right hraw_sep hv_raw_pos.le
    have hcancel : (gap * EB.rawBankVal i_v) / 200 / EB.rawBankVal i_v = gap / 200 := by
      field_simp [hv_raw_pos.ne']
    rwa [hcancel] at hdiv

/-- Build a subslot `(max B.leftEnd (min a B.rightEnd), max a' (min b B.rightEnd)] ⊆ B`. -/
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

/-- Recursive gap collector from cursor `cur` across a sorted pairwise-disjoint slot list. -/
noncomputable def slotGapsAux (B : CakeSlot) : ℝ → List CakeSlot → List CakeSlot
  | cur, [] => [mkClampedSlot B cur B.rightEnd]
  | cur, S :: rest => mkClampedSlot B cur S.leftEnd :: slotGapsAux B S.rightEnd rest

/-- Exact physical complement `B.toSet \ slotListSet active` as `≤ active.length + 1` pairwise
disjoint `CakeSlot`s (`0` queries). -/
noncomputable def slotComplement (B : CakeSlot) (active : List CakeSlot) : List CakeSlot :=
  let posActive := sortSlots (active.filter fun S => decide (S.leftEnd < S.rightEnd))
  slotGapsAux B B.leftEnd posActive

lemma slotGapsAux_spec (B : CakeSlot) :
    ∀ (xs : List CakeSlot) (cur : ℝ),
      B.leftEnd ≤ cur →
      cur ≤ B.rightEnd →
      (∀ S ∈ xs, S.leftEnd < S.rightEnd ∧ S.rightEnd ≤ B.rightEnd) →
      (∀ S ∈ xs, cur ≤ S.leftEnd) →
      xs.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) →
      (slotGapsAux B cur xs).length = xs.length + 1 ∧
      (∀ G ∈ slotGapsAux B cur xs, G.toSet ⊆ Set.Ioc cur B.rightEnd) ∧
      (slotGapsAux B cur xs).Pairwise (fun G₁ G₂ => Disjoint G₁.toSet G₂.toSet) ∧
      Disjoint (slotListSet (slotGapsAux B cur xs)) (slotListSet xs) ∧
      slotListSet (slotGapsAux B cur xs) ∪ slotListSet xs = Set.Ioc cur B.rightEnd
  | [], cur, hL, hR, _, _, _ => by
      dsimp [slotGapsAux]
      rw [slotListSet_singleton, slotListSet_nil, Set.union_empty,
        mkClampedSlot_toSet_of_bounds B hL hR le_rfl]
      refine ⟨rfl, ?_, List.pairwise_singleton _ _, disjoint_bot_right, rfl⟩
      intro G hG
      simp only [List.mem_singleton] at hG
      subst hG
      rw [mkClampedSlot_toSet_of_bounds B hL hR le_rfl]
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
        refine (Set.Ioc_disjoint_Ioc_of_le (d := B.rightEnd) le_rfl).mono_right ?_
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
            (hhead_disj_right.mono_right (hrest_sub_right.trans (Set.Ioc_subset_Ioc_left hS_lt.le)))
        · exact Disjoint.union_right hS_disj_tl.symm hdisj_tl
      · rw [slotListSet_cons, slotListSet_cons, hhead_set]
        calc (Set.Ioc cur S.leftEnd ∪ slotListSet (slotGapsAux B S.rightEnd rest)) ∪
              (S.toSet ∪ slotListSet rest)
            = Set.Ioc cur S.leftEnd ∪ (S.toSet ∪
                (slotListSet (slotGapsAux B S.rightEnd rest) ∪ slotListSet rest)) := by
              ext x; simp only [Set.mem_union]; tauto
          _ = Set.Ioc cur S.leftEnd ∪ (Set.Ioc S.leftEnd S.rightEnd ∪ Set.Ioc S.rightEnd B.rightEnd) := by
              rw [hunion_tl]; rfl
          _ = Set.Ioc cur S.leftEnd ∪ Set.Ioc S.leftEnd B.rightEnd := by
              rw [Set.Ioc_union_Ioc_eq_Ioc S.hLe hS_R]
          _ = Set.Ioc cur B.rightEnd :=
              Set.Ioc_union_Ioc_eq_Ioc hcur_S (hS_lt.le.trans hS_R)

lemma slotListSet_filter_pos :
    ∀ (L : List CakeSlot),
      slotListSet (L.filter fun S => decide (S.leftEnd < S.rightEnd)) = slotListSet L
  | [] => rfl
  | S :: rest => by
      rw [List.filter_cons, slotListSet_cons]
      by_cases hlt : S.leftEnd < S.rightEnd
      · rw [ite_eq_left (decide_eq_true hlt), slotListSet_cons, slotListSet_filter_pos rest]
      · have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
        have hemp : S.toSet = ∅ := by simp [CakeSlot.toSet, heq]
        rw [ite_eq_right (by simpa using hlt), hemp, Set.empty_union, slotListSet_filter_pos rest]

theorem slotComplement_spec (B : CakeSlot) (active : List CakeSlot)
    (hpw : active.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hsub : ∀ S ∈ active, S.toSet ⊆ B.toSet) :
    let comp := slotComplement B active
    comp.length ≤ active.length + 1 ∧
    (∀ G ∈ comp, G.toSet ⊆ B.toSet) ∧
    comp.Pairwise (fun G₁ G₂ => Disjoint G₁.toSet G₂.toSet) ∧
    Disjoint (slotListSet comp) (slotListSet active) ∧
    slotListSet comp ∪ slotListSet active = B.toSet := by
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
  have hpw_flt : flt.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    hpw.sublist List.filter_sublist
  have hpw_disj : posActive.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    hpw_flt.perm (perm_sortSlots flt).symm (by intro a b h; exact Disjoint.symm h)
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
  exact ⟨by omega, hsub_g, hpw_g, hdisj_g, hunion_g⟩


end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part C: Layouts as owned slots, and reading them on open edges -/

/-- A slot held by a title. -/
structure Ent (k : ℕ) where
  slot : CakeSlot
  own : Fin k

/-- The slots of an owned list. -/
def slotsOf {k : ℕ} (es : List (Ent k)) : List CakeSlot := es.map Ent.slot

/-- The slots held by title `t`. -/
def holdOf {k : ℕ} (es : List (Ent k)) (t : Fin k) : List CakeSlot :=
  (es.filter fun e => decide (e.own = t)).map Ent.slot

section EntLemmas

variable {k : ℕ}

@[simp] lemma holdOf_nil (t : Fin k) : holdOf ([] : List (Ent k)) t = [] := rfl

lemma holdOf_append (es₁ es₂ : List (Ent k)) (t : Fin k) :
    holdOf (es₁ ++ es₂) t = holdOf es₁ t ++ holdOf es₂ t := by
  unfold holdOf; rw [List.filter_append, List.map_append]

lemma holdOf_cons (e : Ent k) (es : List (Ent k)) (t : Fin k) :
    holdOf (e :: es) t = (if e.own = t then [e.slot] else []) ++ holdOf es t := by
  unfold holdOf
  by_cases h : e.own = t
  · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h]; rfl
  · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h]; rfl

lemma slotsOf_append (es₁ es₂ : List (Ent k)) :
    slotsOf (es₁ ++ es₂) = slotsOf es₁ ++ slotsOf es₂ := List.map_append

lemma holdOf_sublist (es : List (Ent k)) (t : Fin k) : (holdOf es t).Sublist (slotsOf es) :=
  (List.filter_sublist).map _

lemma slotsDisjoint_holdOf {es : List (Ent k)} (h : SlotsDisjoint (slotsOf es)) (t : Fin k) :
    SlotsDisjoint (holdOf es t) :=
  h.sublist (holdOf_sublist es t)

lemma mem_holdOf {es : List (Ent k)} {t : Fin k} {S : CakeSlot} :
    S ∈ holdOf es t ↔ ∃ e ∈ es, e.own = t ∧ e.slot = S := by
  unfold holdOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hown⟩, rfl⟩; exact ⟨e, he, hown, rfl⟩
  · rintro ⟨e, he, hown, rfl⟩; exact ⟨e, ⟨he, hown⟩, rfl⟩

lemma pairwise_mem_ne {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, hpw, a, b, ha, hb, hne => by
      obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hne
        · exact hx b hb'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact hsym _ _ (hx a ha')
        · exact pairwise_mem_ne hsym hl ha' hb' hne

lemma holdOf_cross {es : List (Ent k)} (h : SlotsDisjoint (slotsOf es)) :
    Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (holdOf es t₁)) (slotListSet (holdOf es t₂)) := by
  intro t₁ t₂ hne
  have hpw : es.Pairwise fun e₁ e₂ => Disjoint e₁.slot.toSet e₂.slot.toSet :=
    (List.pairwise_map (R := fun S₁ S₂ : CakeSlot => Disjoint S₁.toSet S₂.toSet)
      (f := Ent.slot)).mp h
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [slotListSet, Set.mem_iUnion] at hx₁ hx₂
  obtain ⟨S₁, hS₁, hxS₁⟩ := hx₁
  obtain ⟨S₂, hS₂, hxS₂⟩ := hx₂
  obtain ⟨e₁, he₁, ho₁, rfl⟩ := mem_holdOf.mp hS₁
  obtain ⟨e₂, he₂, ho₂, rfl⟩ := mem_holdOf.mp hS₂
  have hne' : e₁ ≠ e₂ := fun heq => hne (by rw [← ho₁, ← ho₂, heq])
  have hd := pairwise_mem_ne (fun a b hab => Disjoint.symm hab) hpw he₁ he₂ hne'
  exact Set.disjoint_left.mp hd hxS₁ hxS₂

lemma iUnion_holdOf (es : List (Ent k)) :
    (⋃ t : Fin k, slotListSet (holdOf es t)) = slotListSet (slotsOf es) := by
  ext x
  simp only [Set.mem_iUnion, slotListSet]
  constructor
  · rintro ⟨t, S, hS, hx⟩
    obtain ⟨e, he, -, rfl⟩ := mem_holdOf.mp hS
    exact ⟨e.slot, List.mem_map.mpr ⟨e, he, rfl⟩, hx⟩
  · rintro ⟨S, hS, hx⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
    exact ⟨e.own, e.slot, mem_holdOf.mpr ⟨e, he, rfl, rfl⟩, hx⟩

lemma holdOf_subset (es : List (Ent k)) (t : Fin k) :
    slotListSet (holdOf es t) ⊆ slotListSet (slotsOf es) := by
  rw [← iUnion_holdOf]; exact Set.subset_iUnion (fun t' => slotListSet (holdOf es t')) t

/-- A valid owned layout of `outside`. -/
structure EntsValid (es : List (Ent k)) (outside : Set ℝ) : Prop where
  disj : SlotsDisjoint (slotsOf es)
  cover : slotListSet (slotsOf es) = outside

lemma EntsValid.hold_disj {es : List (Ent k)} {outside : Set ℝ} (h : EntsValid es outside)
    (t : Fin k) : SlotsDisjoint (holdOf es t) := slotsDisjoint_holdOf h.disj t

lemma EntsValid.cross {es : List (Ent k)} {outside : Set ℝ} (h : EntsValid es outside) :
    Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (holdOf es t₁)) (slotListSet (holdOf es t₂)) := holdOf_cross h.disj

lemma EntsValid.iUnion {es : List (Ent k)} {outside : Set ℝ} (h : EntsValid es outside) :
    (⋃ t : Fin k, slotListSet (holdOf es t)) = outside := by
  rw [iUnion_holdOf, h.cover]

lemma EntsValid.hold_sub {es : List (Ent k)} {outside : Set ℝ} (h : EntsValid es outside)
    (t : Fin k) : slotListSet (holdOf es t) ⊆ outside := by
  rw [← h.cover]; exact holdOf_subset es t

/-- Changing owners keeps the slots. -/
def relabel (f : Ent k → Fin k) (es : List (Ent k)) : List (Ent k) :=
  es.map fun e => ⟨e.slot, f e⟩

lemma slotsOf_relabel (f : Ent k → Fin k) (es : List (Ent k)) :
    slotsOf (relabel f es) = slotsOf es := by
  unfold slotsOf relabel; rw [List.map_map]; rfl

/-- Owned singletons. -/
def entsAt (o : Fin k) (L : List CakeSlot) : List (Ent k) := L.map fun S => ⟨S, o⟩

lemma slotsOf_entsAt (o : Fin k) (L : List CakeSlot) : slotsOf (entsAt o L) = L := by
  unfold slotsOf entsAt; rw [List.map_map]; exact List.map_id L

lemma holdOf_entsAt (o : Fin k) (L : List CakeSlot) (t : Fin k) :
    holdOf (entsAt o L) t = if o = t then L else [] := by
  induction L with
  | nil => simp [entsAt]
  | cons S L ih =>
      change holdOf (⟨S, o⟩ :: entsAt o L) t = _
      rw [holdOf_cons, ih]
      by_cases h : o = t
      · simp only [ite_eq_left h]; rfl
      · simp only [ite_eq_right h]; rfl

end EntLemmas

/-! ### Reading holdings at the open edges -/

/-- The sum of `readList`. -/
lemma readList_sum_spec {k : ℕ} (W : Fin k → CakeValuation) (a : Fin k) (L : List CakeSlot)
    (hL : SlotsDisjoint L) :
    RWTree.Spec W (fun v => v = (W a).val (slotListSet L)) L.length
      ((readList a L).map List.sum) := by
  refine (readList_spec W a L).map fun vs hvs => ?_
  rw [hvs, val_slotListSet_eq_sum (W a) L hL]

/-- Every buyer reads the holdings of each title she reads. -/
noncomputable def readEdges {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (H : Fin k → List CakeSlot) : RWTree k (Fin k → Fin k → ℝ) :=
  runFin k fun a => runFin k fun t =>
    if (a, t) ∈ G.edges then (readList a (H t)).map List.sum else .pure 0

/-- The reading cost of `readEdges`. -/
def edgeCost {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (H : Fin k → List CakeSlot) : ℕ :=
  ∑ t : Fin k, G.titleDeg t * (H t).length

theorem readEdges_spec {k : ℕ} (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k))
    (H : Fin k → List CakeSlot) (hH : ∀ t, SlotsDisjoint (H t)) :
    RWTree.Spec W (fun obs => ∀ a t, (a, t) ∈ G.edges → obs a t = (W a).val (slotListSet (H t)))
      (edgeCost G H) (readEdges G H) := by
  classical
  have hinner : ∀ a : Fin k, RWTree.Spec W
      (fun row : Fin k → ℝ => ∀ t, (a, t) ∈ G.edges → row t = (W a).val (slotListSet (H t)))
      (∑ t : Fin k, if (a, t) ∈ G.edges then (H t).length else 0)
      (runFin k fun t => if (a, t) ∈ G.edges then (readList a (H t)).map List.sum
        else .pure 0) := by
    intro a
    refine spec_runFin (V := W) k
      (fun t v => (a, t) ∈ G.edges → v = (W a).val (slotListSet (H t)))
      (fun t => if (a, t) ∈ G.edges then (H t).length else 0) _ fun t => ?_
    by_cases hat : (a, t) ∈ G.edges
    · simp only [hat, ite_true]
      exact (readList_sum_spec W a (H t) (hH t)).mono_post fun v hv _ => hv
    · rw [ite_eq_right hat, ite_eq_right hat]
      exact .pure fun h => absurd h hat
  have h := spec_runFin (V := W) k _ _ _ hinner
  refine h.mono_budget (le_of_eq ?_)
  unfold edgeCost BipOpenGraph.titleDeg BipOpenGraph.readers
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The reading cost when every title other than `d` holds at most `λ` slots. -/
lemma edgeCost_le {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (H : Fin k → List CakeSlot)
    (d : Fin k) {lam Lam : ℕ} (hlam : ∀ t, t ≠ d → (H t).length ≤ lam)
    (hLam : (H d).length ≤ Lam) :
    edgeCost G H ≤ lam * G.numEdges + Lam * G.titleDeg d := by
  classical
  unfold edgeCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
  have h1 : ∑ t ∈ Finset.univ.erase d, G.titleDeg t * (H t).length ≤
      ∑ t : Fin k, G.titleDeg t * lam := by
    refine (Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _
      (hlam t (Finset.ne_of_mem_erase ht))).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 : ∑ t : Fin k, G.titleDeg t * lam = lam * G.numEdges := by
    rw [← Finset.sum_mul, G.sum_titleDeg, mul_comm]
  have h3 : G.titleDeg d * (H d).length ≤ Lam * G.titleDeg d := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hLam
  omega

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part D: The extended precondition and the stock hosts -/

/-- Inputs of the completion step, as in `OracleLastStep2b.FillPre`, except that the excluded slots
`X` and the reserve `R` may also contain a part of the calibration host, `R` has at most two slots
and contains the cutoff reserve `C₀` unless the stock is equal. -/
structure FillPreExt {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot)
    (A0 : Fin k → Fin k → ℝ) : Prop where
  ctx : InnerCtx W B P.G table M
  hS : PreparedStockValid B W P S
  hX : SlotsDisjoint X
  hXsub : slotListSet X ⊆ Set.Ioc 0 1
  hRdisj : SlotsDisjoint R
  hC0 : S.kind = .equal ∨ S.C0 ∈ R
  hRlen : R.length ≤ 2
  hXarms : slotListSet X ⊆ S.C0.toSet ∪ (⋃ s, ((S.fgLeft s).toSet ∪ (S.fgRight s).toSet)) ∪
    S.specialSlots.calHostZ.toSet
  hXlen : X.length ≤ 2 * P.m + 2
  held_arms : ∀ t, (held t).length ≤ 2 * P.m ∧
    ∀ H ∈ held t, ∃ s, H = S.fgLeft s ∨ H = S.fgRight s
  held_disj : ∀ t, SlotsDisjoint (held t)
  held_cross : Pairwise fun t₁ t₂ : Fin k =>
    Disjoint (slotListSet (held t₁)) (slotListSet (held t₂))
  held_R : ∀ t, Disjoint (slotListSet (held t)) (slotListSet R)
  cover : (⋃ t, slotListSet (held t)) ∪ slotListSet R = slotListSet X
  hA0 : ∀ a t, (a, t) ∈ P.G.edges → A0 a t = table a t + (W a).val (slotListSet (held t))

lemma FillPre.toExt {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    {S : PreparedStock P} {X R : List CakeSlot} {held : Fin k → List CakeSlot}
    {A0 : Fin k → Fin k → ℝ} (h : FillPre W B P table M S X R held A0) :
    FillPreExt W B P table M S X R held A0 where
  ctx := h.ctx
  hS := h.hS
  hX := h.hX
  hXsub := h.hXsub
  hRdisj := by
    rcases h.hR with ⟨rfl, -, -⟩ | ⟨rfl, -⟩
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  hC0 := by
    rcases h.hR with ⟨-, -, he⟩ | ⟨rfl, -⟩
    · exact Or.inl he
    · exact Or.inr List.mem_cons_self
  hRlen := by rcases h.hR with ⟨rfl, -, -⟩ | ⟨rfl, -⟩ <;> simp
  hXarms := h.hXarms.trans Set.subset_union_left
  hXlen := h.hXlen.trans (by omega)
  held_arms := h.held_arms
  held_disj := h.held_disj
  held_cross := h.held_cross
  held_R := h.held_R
  cover := h.cover
  hA0 := h.hA0

section Hosts

variable {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
  {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}

lemma spec_eq (hS : PreparedStockValid B W P S) (a : Fin 8) :
    ∃ h : a.val < S.publicStockCount, S.specialSlots.slotAt a = S.publicStock ⟨a.val, h⟩ := by
  obtain ⟨h8, hsp⟩ := hS.hSpecialFromPublic
  exact ⟨Nat.lt_of_lt_of_le a.isLt h8, hsp a⟩

lemma spec_disj (hS : PreparedStockValid B W P S) {a b : Fin 8} (hab : a ≠ b) :
    Disjoint (S.specialSlots.slotAt a).toSet (S.specialSlots.slotAt b).toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  obtain ⟨hb, heb⟩ := spec_eq hS b
  rw [hea, heb]
  exact hS.hDisjPub fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))

lemma spec_home (hS : PreparedStockValid B W P S) (a : Fin 8) (jb : Fin k × Fin 2) :
    Disjoint (S.specialSlots.slotAt a).toSet (S.homeBackup jb).toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact hS.hDisjPubHome _ jb

lemma spec_base (hS : PreparedStockValid B W P S) (a : Fin 8) :
    Disjoint (S.specialSlots.slotAt a).toSet S.baseRemainder.toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact (hS.hDisjBaseAll.1 _).symm

lemma spec_Wc (hS : PreparedStockValid B W P S) (a : Fin 8) :
    Disjoint (S.specialSlots.slotAt a).toSet S.Wc.toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact (hS.hDisjWcAll.2.1 _).symm

lemma spec_fg (hS : PreparedStockValid B W P S) (a : Fin 8) (s : Fin S.numForeground) :
    Disjoint (S.specialSlots.slotAt a).toSet (S.fgLeft s).toSet ∧
      Disjoint (S.specialSlots.slotAt a).toSet (S.fgRight s).toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact hS.hDisjPubFg _ s

lemma spec_bank (hS : PreparedStockValid B W P S) (a : Fin 8) :
    (S.specialSlots.slotAt a).toSet ⊆ B.bank.toSet := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact hS.hPubSub _

lemma spec_ref (hS : PreparedStockValid B W P S) (a : Fin 8) :
    B.normVal W P.r_ref (S.specialSlots.slotAt a).toSet = P.F := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact hS.hPubRef _

lemma spec_ftest (hS : PreparedStockValid B W P S) (a : Fin 8) (i : Fin k) :
    |B.normVal W i (S.specialSlots.slotAt a).toSet - P.F| ≤ P.δ_raw := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact hS.hPubFTest _ i

lemma home_spec_close (hS : PreparedStockValid B W P S) (jb : Fin k × Fin 2) (i : Fin k)
    (hi : i ∈ P.G.readers jb.1 ∪ P.G.readers P.d_dep) (a : Fin 8) :
    |B.normVal W i (S.homeBackup jb).toSet - B.normVal W i (S.specialSlots.slotAt a).toSet| ≤
      5 * P.e0 S.kind * S.bVal i := by
  obtain ⟨ha, hea⟩ := spec_eq hS a
  rw [hea]; exact (hS.hHomeBackupBound jb i hi).2 _

lemma Wc_home (hS : PreparedStockValid B W P S) (jb : Fin k × Fin 2) :
    Disjoint S.Wc.toSet (S.homeBackup jb).toSet := hS.hDisjWcAll.2.2.1 jb

lemma base_home (hS : PreparedStockValid B W P S) (jb : Fin k × Fin 2) :
    Disjoint S.baseRemainder.toSet (S.homeBackup jb).toSet := hS.hDisjBaseAll.2.1 jb

lemma Wc_base (hS : PreparedStockValid B W P S) :
    Disjoint S.Wc.toSet S.baseRemainder.toSet := hS.hDisjWcAll.1

lemma C0_sub_Wc (hS : PreparedStockValid B W P S) : S.C0.toSet ⊆ S.Wc.toSet := by
  rw [hS.hC0Def]; exact S.Wc.prefixAt_subset _

end Hosts

/-! ### The named hosts of the two layouts -/

section Named

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)

/-- The special slot with index `i`. -/
def spAt (i : Fin 8) : CakeSlot := S.specialSlots.slotAt i

/-- Index of the working slot of layout `a` (`true`: layout one). -/
def iW (a : Bool) : Fin 8 := if a then 0 else 1
/-- Index of the comparison spare of layout `a`. -/
def iSp (a : Bool) : Fin 8 := if a then 2 else 3
/-- Index of the payment shell of layout `a`. -/
def iT (a : Bool) : Fin 8 := if a then 4 else 5
/-- Index of the anchor host. -/
def iH : Fin 8 := 6

/-- The two home backups of every title. -/
def bkList {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) : List CakeSlot :=
  (List.finRange k).flatMap fun t => [S.homeBackup (t, 0), S.homeBackup (t, 1)]

/-- The whole hosts of the layouts: seven special slots, the base remainder, and the backups. -/
def usedList : List CakeSlot :=
  (List.finRange 7).map (fun i => spAt S (Fin.castSucc i)) ++ [S.baseRemainder] ++ bkList S

/-- Everything else outside the excluded slots: the depot's remainder. -/
noncomputable def restList (X : List CakeSlot) : List CakeSlot :=
  slotComplement unitSlot (X ++ usedList S)

end Named

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part E: Keyed layouts

Every slot of a layout lies in one host: a special slot, the base remainder, the union of the
backups, or the depot's remainder. Slots with different keys are disjoint because the hosts are, and
slots with the same key are disjoint by construction. -/

/-- The host of a slot of a layout. -/
inductive HKey
  | pub (i : Fin 7)
  | base
  | bk
  | rest
  deriving DecidableEq

/-- A block of owned slots, all with key `h`. -/
def blk {k : ℕ} (h : HKey) (es : List (Ent k)) : List (Ent k × HKey) := es.map fun e => (e, h)

lemma blk_fst {k : ℕ} (h : HKey) (es : List (Ent k)) : (blk h es).map Prod.fst = es := by
  unfold blk; rw [List.map_map]; exact List.map_id es

lemma filter_blk {k : ℕ} (h h' : HKey) (es : List (Ent k)) :
    (blk h es).filter (fun p => decide (p.2 = h')) = if h = h' then blk h es else [] := by
  unfold blk
  by_cases hh : h = h'
  · rw [ite_eq_left hh, List.filter_map]
    congr 1
    exact List.filter_eq_self.mpr fun e _ => by simpa using hh
  · rw [ite_eq_right hh, List.filter_map]
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Function.comp_apply,
      decide_eq_true_eq]
    exact fun _ _ => hh

lemma slotsDisjoint_keyed {k : ℕ} (hostSet : HKey → Set ℝ)
    (hhost : Pairwise fun a b => Disjoint (hostSet a) (hostSet b)) :
    ∀ (L : List (Ent k × HKey)), (∀ p ∈ L, p.1.slot.toSet ⊆ hostSet p.2) →
      (∀ h, SlotsDisjoint (slotsOf ((L.filter fun p => decide (p.2 = h)).map Prod.fst))) →
      SlotsDisjoint (slotsOf (L.map Prod.fst))
  | [], _, _ => List.Pairwise.nil
  | p :: L, hsub, hwithin => by
      have hrest : SlotsDisjoint (slotsOf (L.map Prod.fst)) := by
        refine slotsDisjoint_keyed hostSet hhost L (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          fun h => ?_
        have hw := hwithin h
        rw [List.filter_cons] at hw
        split_ifs at hw with hph
        · exact (List.pairwise_cons.mp hw).2
        · exact hw
      refine List.pairwise_cons.mpr ⟨fun S' hS' => ?_, hrest⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hS'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
      by_cases hk : q.2 = p.2
      · have hw := hwithin p.2
        rw [List.filter_cons_of_pos (by simp)] at hw
        refine (List.pairwise_cons.mp hw).1 q.1.slot ?_
        refine List.mem_map.mpr ⟨q.1, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩, rfl⟩
        simpa using hk
      · exact (hhost (Ne.symm hk)).mono (hsub p List.mem_cons_self)
          (hsub q (List.mem_cons_of_mem p hq))

lemma slotListSet_slotsOf_append {k : ℕ} (es₁ es₂ : List (Ent k)) :
    slotListSet (slotsOf (es₁ ++ es₂)) = slotListSet (slotsOf es₁) ∪ slotListSet (slotsOf es₂) := by
  rw [slotsOf_append, slotListSet_append]

/-! ### The hosts and their disjointness -/

section HostFacts

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}

/-- The set of a host key. -/
noncomputable def hostSet (S : PreparedStock P) (X : List CakeSlot) : HKey → Set ℝ
  | .pub i => (spAt S (Fin.castSucc i)).toSet
  | .base => S.baseRemainder.toSet
  | .bk => slotListSet (bkList S)
  | .rest => slotListSet (restList S X)

lemma mem_bkList {T : CakeSlot} : T ∈ bkList S ↔ ∃ t b, T = S.homeBackup (t, b) := by
  unfold bkList
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_nil_iff,
    or_false]
  constructor
  · rintro ⟨t, h | h⟩
    · exact ⟨t, 0, h⟩
    · exact ⟨t, 1, h⟩
  · rintro ⟨t, b, rfl⟩
    refine ⟨t, ?_⟩
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma bkList_disj (hS : PreparedStockValid B W P S) : SlotsDisjoint (bkList S) := by
  unfold bkList
  refine pairwise_flatMap' (fun t _ => ?_) ?_
  · refine List.pairwise_pair.mpr (hS.hDisjHome ?_)
    simp
  · refine (List.nodup_finRange k).imp fun {t₁ t₂} hne => ?_
    intro y₁ hy₁ y₂ hy₂
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy₁ hy₂
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      exact hS.hDisjHome fun h => hne (congrArg Prod.fst h)

lemma bkList_length : (bkList S).length = 2 * k := by
  unfold bkList
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]

lemma spec_bkList (hS : PreparedStockValid B W P S) (a : Fin 8) :
    Disjoint (spAt S a).toSet (slotListSet (bkList S)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx, hx'⟩
  simp only [slotListSet, Set.mem_iUnion] at hx'
  obtain ⟨T, hT, hxT⟩ := hx'
  obtain ⟨t, b, rfl⟩ := mem_bkList.mp hT
  exact Set.disjoint_left.mp (spec_home hS a (t, b)) hx hxT

lemma base_bkList (hS : PreparedStockValid B W P S) :
    Disjoint S.baseRemainder.toSet (slotListSet (bkList S)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx, hx'⟩
  simp only [slotListSet, Set.mem_iUnion] at hx'
  obtain ⟨T, hT, hxT⟩ := hx'
  obtain ⟨t, b, rfl⟩ := mem_bkList.mp hT
  exact Set.disjoint_left.mp (base_home hS (t, b)) hx hxT

lemma mem_usedList {T : CakeSlot} :
    T ∈ usedList S ↔ (∃ i : Fin 7, T = spAt S (Fin.castSucc i)) ∨ T = S.baseRemainder ∨
      T ∈ bkList S := by
  unfold usedList
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
  constructor
  · rintro ((⟨i, rfl⟩ | rfl) | h)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · rintro (⟨i, rfl⟩ | rfl | h)
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h

lemma usedList_disj (hS : PreparedStockValid B W P S) : SlotsDisjoint (usedList S) := by
  unfold usedList
  refine slotsDisjoint_append (slotsDisjoint_append ?_ (List.pairwise_singleton _ _) ?_)
    (bkList_disj hS) ?_
  · exact List.pairwise_map.mpr ((List.nodup_finRange 7).imp fun {i j} hne =>
      spec_disj hS fun h => hne (Fin.castSucc_injective _ h))
  · rw [slotListSet_singleton, Set.disjoint_iff]
    rintro x ⟨hx, hx'⟩
    simp only [slotListSet, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨T, ⟨i, rfl⟩, hxT⟩ := hx
    exact Set.disjoint_left.mp (spec_base hS _) hxT hx'
  · rw [slotListSet_append, slotListSet_singleton]
    refine Disjoint.union_left ?_ (base_bkList hS)
    rw [Set.disjoint_iff]
    rintro x ⟨hx, hx'⟩
    simp only [slotListSet, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨T, ⟨i, rfl⟩, hxT⟩ := hx
    exact Set.disjoint_left.mp (spec_bkList hS _) hxT hx'

lemma usedList_length : (usedList S).length = 8 + 2 * k := by
  unfold usedList; simp [bkList_length]; omega

lemma usedList_sub (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    ∀ T ∈ usedList S, T.toSet ⊆ Set.Ioc 0 1 := by
  intro T hT
  rcases mem_usedList.mp hT with ⟨i, rfl⟩ | rfl | hbk
  · have := spec_bank hS (Fin.castSucc i); rw [hbank] at this; exact this
  · have := hS.hBaseRemSub; rw [hbank] at this; exact this
  · obtain ⟨t, b, rfl⟩ := mem_bkList.mp hbk
    have := hS.hHomeSub (t, b); rw [hbank] at this; exact this

/-- The excluded slots avoid every host. -/
lemma X_used_disj (hS : PreparedStockValid B W P S) {X : List CakeSlot}
    (hXarms : slotListSet X ⊆ S.C0.toSet ∪ (⋃ s, ((S.fgLeft s).toSet ∪ (S.fgRight s).toSet)) ∪
      S.specialSlots.calHostZ.toSet) :
    Disjoint (slotListSet X) (slotListSet (usedList S)) := by
  refine Disjoint.mono_left hXarms ?_
  rw [Set.disjoint_iff]
  rintro x ⟨hx, hx'⟩
  simp only [slotListSet, Set.mem_iUnion] at hx'
  obtain ⟨T, hT, hxT⟩ := hx'
  have hC0 : ∀ U : CakeSlot, Disjoint S.Wc.toSet U.toSet → x ∈ U.toSet → x ∉ S.C0.toSet :=
    fun U hU hxU hxC => Set.disjoint_left.mp hU (C0_sub_Wc hS hxC) hxU
  have hZ : S.specialSlots.calHostZ = spAt S 7 := rfl
  rcases mem_usedList.mp hT with ⟨i, rfl⟩ | rfl | hbk
  · rcases hx with (hxC | hxa) | hxZ
    · exact hC0 _ (spec_Wc hS _).symm hxT hxC
    · simp only [Set.mem_iUnion, Set.mem_union] at hxa
      obtain ⟨s, hs | hs⟩ := hxa
      · exact Set.disjoint_left.mp (spec_fg hS _ s).1 hxT hs
      · exact Set.disjoint_left.mp (spec_fg hS _ s).2 hxT hs
    · rw [hZ] at hxZ
      refine Set.disjoint_left.mp (spec_disj hS ?_) hxT hxZ
      intro h; have := congrArg Fin.val h; simp at this; omega
  · rcases hx with (hxC | hxa) | hxZ
    · exact hC0 _ (Wc_base hS) hxT hxC
    · simp only [Set.mem_iUnion, Set.mem_union] at hxa
      obtain ⟨s, hs | hs⟩ := hxa
      · exact Set.disjoint_left.mp (hS.hDisjBaseAll.2.2 s).1 hxT hs
      · exact Set.disjoint_left.mp (hS.hDisjBaseAll.2.2 s).2 hxT hs
    · exact Set.disjoint_left.mp (spec_base hS 7) hxZ hxT
  · obtain ⟨t, b, rfl⟩ := mem_bkList.mp hbk
    rcases hx with (hxC | hxa) | hxZ
    · exact hC0 _ (Wc_home hS (t, b)) hxT hxC
    · simp only [Set.mem_iUnion, Set.mem_union] at hxa
      obtain ⟨s, hs | hs⟩ := hxa
      · exact Set.disjoint_left.mp (hS.hDisjHomeFg (t, b) s).1 hxT hs
      · exact Set.disjoint_left.mp (hS.hDisjHomeFg (t, b) s).2 hxT hs
    · exact Set.disjoint_left.mp (spec_home hS 7 (t, b)) hxZ hxT

/-- The facts about the depot's remainder. -/
structure RestFacts (S : PreparedStock P) (X : List CakeSlot) : Prop where
  disj : SlotsDisjoint (restList S X)
  len : (restList S X).length ≤ X.length + 9 + 2 * k
  sub : slotListSet (restList S X) ⊆ Set.Ioc 0 1
  disjX : Disjoint (slotListSet (restList S X)) (slotListSet X)
  disjU : Disjoint (slotListSet (restList S X)) (slotListSet (usedList S))
  cover : slotListSet (restList S X) ∪ (slotListSet X ∪ slotListSet (usedList S)) = Set.Ioc 0 1

lemma restFacts (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot)
    {X : List CakeSlot} (hX : SlotsDisjoint X) (hXsub : slotListSet X ⊆ Set.Ioc 0 1)
    (hXarms : slotListSet X ⊆ S.C0.toSet ∪ (⋃ s, ((S.fgLeft s).toSet ∪ (S.fgRight s).toSet)) ∪
      S.specialSlots.calHostZ.toSet) :
    RestFacts S X := by
  have hact : SlotsDisjoint (X ++ usedList S) :=
    slotsDisjoint_append hX (usedList_disj hS) (X_used_disj hS hXarms)
  have hsub : ∀ T ∈ X ++ usedList S, T.toSet ⊆ unitSlot.toSet := by
    intro T hT
    rcases List.mem_append.mp hT with h | h
    · exact (fun x hx => hXsub (Set.mem_iUnion₂.mpr ⟨T, h, hx⟩))
    · exact usedList_sub hS hbank T h
  obtain ⟨hlen, hsubc, hpw, hdisj, hcov⟩ := slotComplement_spec unitSlot (X ++ usedList S) hact hsub
  rw [slotListSet_append] at hdisj hcov
  refine ⟨hpw, ?_, fun x hx => ?_, hdisj.mono_right Set.subset_union_left,
    hdisj.mono_right Set.subset_union_right, hcov⟩
  · have := usedList_length (S := S)
    change (slotComplement unitSlot (X ++ usedList S)).length ≤ _
    simp only [List.length_append] at hlen
    omega
  · simp only [slotListSet, Set.mem_iUnion] at hx
    obtain ⟨T, hT, hxT⟩ := hx
    exact hsubc T hT hxT

lemma hostSet_pairwise (hS : PreparedStockValid B W P S) {X : List CakeSlot}
    (hR : RestFacts S X) :
    Pairwise fun a b => Disjoint (hostSet S X a) (hostSet S X b) := by
  have hrestU : ∀ T ∈ usedList S, Disjoint (slotListSet (restList S X)) T.toSet :=
    fun T hT => hR.disjU.mono_right (fun x hx => Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩)
  have hpubU : ∀ i : Fin 7, spAt S (Fin.castSucc i) ∈ usedList S :=
    fun i => mem_usedList.mpr (Or.inl ⟨i, rfl⟩)
  have hbaseU : S.baseRemainder ∈ usedList S := mem_usedList.mpr (Or.inr (Or.inl rfl))
  have hbkU : Disjoint (slotListSet (restList S X)) (slotListSet (bkList S)) := by
    refine hR.disjU.mono_right fun x hx => ?_
    unfold usedList; rw [slotListSet_append]; exact Or.inr hx
  intro a b hab
  cases a with
  | pub i =>
      cases b with
      | pub j =>
          exact spec_disj hS fun h => hab (by
            congr 1; ext; have := congrArg Fin.val h; simpa using this)
      | base => exact spec_base hS _
      | bk => exact spec_bkList hS _
      | rest => exact (hrestU _ (hpubU i)).symm
  | base =>
      cases b with
      | pub j => exact (spec_base hS _).symm
      | base => exact absurd rfl hab
      | bk => exact base_bkList hS
      | rest => exact (hrestU _ hbaseU).symm
  | bk =>
      cases b with
      | pub j => exact (spec_bkList hS _).symm
      | base => exact (base_bkList hS).symm
      | bk => exact absurd rfl hab
      | rest => exact hbkU.symm
  | rest =>
      cases b with
      | pub j => exact hrestU _ (hpubU j)
      | base => exact hrestU _ hbaseU
      | bk => exact hbkU
      | rest => exact absurd rfl hab

/-- The hosts and the depot's remainder fill the complement of the excluded slots. -/
lemma hosts_cover {X : List CakeSlot} (hR : RestFacts S X)
    (hXused : Disjoint (slotListSet X) (slotListSet (usedList S))) :
    (⋃ i : Fin 7, (spAt S (Fin.castSucc i)).toSet) ∪ S.baseRemainder.toSet ∪
      slotListSet (bkList S) ∪ slotListSet (restList S X) = Set.Ioc 0 1 \ slotListSet X := by
  have hU : slotListSet (usedList S) = (⋃ i : Fin 7, (spAt S (Fin.castSucc i)).toSet) ∪
      S.baseRemainder.toSet ∪ slotListSet (bkList S) := by
    unfold usedList
    rw [slotListSet_append, slotListSet_append, slotListSet_singleton]
    congr 2
    ext x; simp [slotListSet]
  rw [← hU, ← hR.cover]
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (hx | hx)
    · exact ⟨Or.inr (Or.inr hx), fun hX => Set.disjoint_left.mp hXused hX hx⟩
    · exact ⟨Or.inl hx, fun hX => Set.disjoint_left.mp hR.disjX hx hX⟩
  · rintro ⟨hx | hx | hx, hnX⟩
    · exact Or.inr hx
    · exact absurd hx hnX
    · exact Or.inl hx

end HostFacts

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part F: Layouts as lists of keyed blocks -/

section Blocks

variable {k : ℕ}

/-- The owned slots of a list of keyed blocks. -/
def ents (bs : List (HKey × List (Ent k))) : List (Ent k) := bs.flatMap Prod.snd

lemma ents_append (bs₁ bs₂ : List (HKey × List (Ent k))) :
    ents (bs₁ ++ bs₂) = ents bs₁ ++ ents bs₂ := List.flatMap_append

lemma ents_cons (b : HKey × List (Ent k)) (bs : List (HKey × List (Ent k))) :
    ents (b :: bs) = b.2 ++ ents bs := List.flatMap_cons

@[simp] lemma ents_nil : ents ([] : List (HKey × List (Ent k))) = [] := rfl

lemma holdOf_ents_cons (b : HKey × List (Ent k)) (bs : List (HKey × List (Ent k))) (t : Fin k) :
    holdOf (ents (b :: bs)) t = holdOf b.2 t ++ holdOf (ents bs) t := by
  rw [ents_cons, holdOf_append]

lemma slotListSet_ents_cons (b : HKey × List (Ent k)) (bs : List (HKey × List (Ent k))) :
    slotListSet (slotsOf (ents (b :: bs))) =
      slotListSet (slotsOf b.2) ∪ slotListSet (slotsOf (ents bs)) := by
  rw [ents_cons, slotListSet_slotsOf_append]

/-- Blocks with distinct keys, disjoint inside and lying in their hosts, give a disjoint list. -/
lemma slotsDisjoint_blocks (hostSet : HKey → Set ℝ)
    (hhost : Pairwise fun a b => Disjoint (hostSet a) (hostSet b)) :
    ∀ (bs : List (HKey × List (Ent k))), (bs.map Prod.fst).Nodup →
      (∀ b ∈ bs, SlotsDisjoint (slotsOf b.2)) →
      (∀ b ∈ bs, ∀ e ∈ b.2, e.slot.toSet ⊆ hostSet b.1) →
      SlotsDisjoint (slotsOf (ents bs))
  | [], _, _, _ => List.Pairwise.nil
  | b :: bs, hnd, hdisj, hsub => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [ents_cons, slotsOf_append]
      refine slotsDisjoint_append (hdisj b List.mem_cons_self)
        (slotsDisjoint_blocks hostSet hhost bs hnd.2 (fun c hc => hdisj c (List.mem_cons_of_mem b hc))
          (fun c hc => hsub c (List.mem_cons_of_mem b hc))) ?_
      rw [Set.disjoint_iff]
      rintro x ⟨hx₁, hx₂⟩
      simp only [slotListSet, slotsOf, ents, Set.mem_iUnion, List.mem_map, List.mem_flatMap] at hx₁ hx₂
      obtain ⟨_, ⟨e₁, he₁, rfl⟩, hx₁⟩ := hx₁
      obtain ⟨_, ⟨e₂, ⟨c, hc, he₂⟩, rfl⟩, hx₂⟩ := hx₂
      have hkey : b.1 ≠ c.1 := fun h => hnd.1 (List.mem_map.mpr ⟨c, hc, h.symm⟩)
      exact Set.disjoint_left.mp (hhost hkey)
        (hsub b List.mem_cons_self e₁ he₁ hx₁) (hsub c (List.mem_cons_of_mem b hc) e₂ he₂ hx₂)

lemma slotListSet_ents (bs : List (HKey × List (Ent k))) :
    slotListSet (slotsOf (ents bs)) = ⋃ b ∈ bs, slotListSet (slotsOf b.2) := by
  induction bs with
  | nil => simp [ents, slotsOf]
  | cons b bs ih =>
      rw [slotListSet_ents_cons, ih]
      ext x; simp

/-- A grid of slots indexed by `Fin k`, owned through `σ`. -/
def gridEnts (σ : Fin k → Fin k) (g : Fin k → CakeSlot) : List (Ent k) :=
  (List.finRange k).map fun j => ⟨g j, σ j⟩

lemma slotsOf_gridEnts (σ : Fin k → Fin k) (g : Fin k → CakeSlot) :
    slotsOf (gridEnts σ g) = (List.finRange k).map g := by
  unfold slotsOf gridEnts; rw [List.map_map]; rfl

lemma slotsDisjoint_gridEnts (σ : Fin k → Fin k) {g : Fin k → CakeSlot}
    (hg : Pairwise fun j₁ j₂ : Fin k => Disjoint (g j₁).toSet (g j₂).toSet) :
    SlotsDisjoint (slotsOf (gridEnts σ g)) := by
  rw [slotsOf_gridEnts]
  exact List.pairwise_map.mpr ((List.nodup_finRange k).imp fun {_ _} hne => hg hne)

lemma slotListSet_gridEnts (σ : Fin k → Fin k) (g : Fin k → CakeSlot) :
    slotListSet (slotsOf (gridEnts σ g)) = ⋃ j, (g j).toSet := by
  rw [slotsOf_gridEnts]; ext x; simp [slotListSet]

lemma mem_gridEnts {σ : Fin k → Fin k} {g : Fin k → CakeSlot} {e : Ent k} :
    e ∈ gridEnts σ g ↔ ∃ j, e = ⟨g j, σ j⟩ := by
  unfold gridEnts; simp [eq_comm]

lemma filter_finRange_eq_single (x : Fin k) (p : Fin k → Prop) [DecidablePred p]
    (hx : p x) (huniq : ∀ y, p y → y = x) :
    (List.finRange k).filter (fun y => decide (p y)) = [x] := by
  have hnd : ((List.finRange k).filter (fun y => decide (p y))).Nodup :=
    (List.nodup_finRange k).filter _
  have hmem : ∀ y, y ∈ (List.finRange k).filter (fun y => decide (p y)) ↔ y = x := by
    intro y
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨huniq y, fun h => h ▸ hx⟩
  generalize (List.finRange k).filter (fun y => decide (p y)) = F at hnd hmem ⊢
  cases F with
  | nil => exact absurd ((hmem x).mpr rfl) List.not_mem_nil
  | cons a F' =>
      have ha : a = x := (hmem a).mp List.mem_cons_self
      subst ha
      cases F' with
      | nil => rfl
      | cons b F'' =>
          have hb : b = a := (hmem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
          exact absurd (hb ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1

lemma holdOf_gridEnts (σ : Fin k ≃ Fin k) (g : Fin k → CakeSlot) (t : Fin k) :
    holdOf (gridEnts σ g) t = [g (σ.symm t)] := by
  unfold holdOf gridEnts
  rw [List.filter_map, List.map_map]
  have hf : (List.finRange k).filter ((fun e : Ent k => decide (e.own = t)) ∘
      fun j => (⟨g j, σ j⟩ : Ent k)) = [σ.symm t] := by
    have := filter_finRange_eq_single (σ.symm t) (fun j => σ j = t) (by simp)
      (fun y hy => by rw [← hy]; simp)
    exact this
  rw [hf]; rfl

/-- The backups of every title, held at home. -/
def bkEnts {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (own : Fin k → Fin 2 → Fin k) :
    List (Ent k) :=
  (List.finRange k).flatMap fun t => [⟨S.homeBackup (t, 0), own t 0⟩, ⟨S.homeBackup (t, 1), own t 1⟩]

lemma slotsOf_bkEnts {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (own : Fin k → Fin 2 → Fin k) : slotsOf (bkEnts S own) = bkList S := by
  unfold slotsOf bkEnts bkList
  rw [List.map_flatMap]; rfl

lemma holdOf_bkEnts_home {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (t : Fin k) :
    holdOf (bkEnts S fun t _ => t) t = [S.homeBackup (t, 0), S.homeBackup (t, 1)] := by
  unfold bkEnts
  have h : ∀ L : List (Fin k), L.Nodup →
      holdOf (L.flatMap fun t' : Fin k => [(⟨S.homeBackup (t', 0), t'⟩ : Ent k),
        ⟨S.homeBackup (t', 1), t'⟩]) t =
        if t ∈ L then [S.homeBackup (t, 0), S.homeBackup (t, 1)] else [] := by
    intro L hL
    induction L with
    | nil => simp
    | cons t' L ih =>
        rw [List.flatMap_cons, holdOf_append, ih (List.nodup_cons.mp hL).2]
        rw [holdOf_cons, holdOf_cons]
        simp only [holdOf_nil, List.append_nil]
        by_cases h : t' = t
        · subst h
          simp [(List.nodup_cons.mp hL).1]
        · have h' : t ≠ t' := fun h'' => h h''.symm
          simp [h, h']
  rw [h _ (List.nodup_finRange k)]
  simp

lemma holdOf_bkEnts_length_le {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (own : Fin k → Fin 2 → Fin k) (d t : Fin k) (hown : ∀ t' b, own t' b ≠ t' → own t' b = d)
    (ht : t ≠ d) : (holdOf (bkEnts S own) t).length ≤ 2 := by
  unfold bkEnts
  have h : ∀ L : List (Fin k), L.Nodup →
      (holdOf (L.flatMap fun t' : Fin k => [(⟨S.homeBackup (t', 0), own t' 0⟩ : Ent k),
        ⟨S.homeBackup (t', 1), own t' 1⟩]) t).length ≤ if t ∈ L then 2 else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons t' L ih =>
        rw [List.flatMap_cons, holdOf_append, List.length_append]
        have ih' := ih (List.nodup_cons.mp hL).2
        rw [holdOf_cons, holdOf_cons]
        simp only [holdOf_nil, List.append_nil, List.length_append]
        have hz : ∀ b, own t' b = t → t' = t := by
          intro b hb
          by_contra hne
          have h1 : own t' b ≠ t' := by rw [hb]; exact fun h => hne h.symm
          exact ht (by rw [← hb]; exact hown t' b h1)
        by_cases h : t' = t
        · subst h
          have hnot : t' ∉ L := (List.nodup_cons.mp hL).1
          simp only [hnot, ite_false] at ih'
          simp only [List.mem_cons, true_or, ite_true]
          have hA : ∀ (c : Prop) [Decidable c] (x : CakeSlot),
              (if c then [x] else ([] : List CakeSlot)).length ≤ 1 := by
            intro c _ x; split_ifs <;> simp
          have h0 := hA (own t' 0 = t') (S.homeBackup (t', 0))
          have h1 := hA (own t' 1 = t') (S.homeBackup (t', 1))
          omega
        · have h0 : own t' 0 ≠ t := fun hb => h (hz 0 hb)
          have h1 : own t' 1 ≠ t := fun hb => h (hz 1 hb)
          simp only [h0, h1, ite_false, List.length_nil, zero_add]
          have : (t ∈ t' :: L) ↔ t ∈ L := by
            simp only [List.mem_cons]; exact ⟨fun h' => h'.resolve_left (Ne.symm h), Or.inr⟩
          by_cases htL : t ∈ L
          · simp only [htL, ite_true] at ih'; simp only [this, htL, ite_true]; exact ih'
          · simp only [htL, ite_false] at ih'; simp only [this, htL, ite_false]; exact ih'
  exact (h _ (List.nodup_finRange k)).trans (by split_ifs <;> omega)

lemma holdOf_length_le_of_own {es : List (Ent k)} {t : Fin k} (h : ∀ e ∈ es, e.own ≠ t) :
    holdOf es t = [] := by
  unfold holdOf
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he; simpa using h e he

lemma holdOf_length_le (es : List (Ent k)) (t : Fin k) : (holdOf es t).length ≤ es.length := by
  unfold holdOf; rw [List.length_map]; exact List.length_filter_le _ _

end Blocks

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part G: Constants and the reference cuts of the two layouts -/

/-- The shift tolerance of the rebalancing, `θ = x = (1000 k)^{-83}`. -/
noncomputable def thθ (k : ℕ) : ℝ := ypow k 83
/-- The base test tolerance `(1000 k)^{-40}`. -/
noncomputable def τb (k : ℕ) : ℝ := ypow k 40
/-- The bound `(1000 k)^{-30}` on the reference value of a matched deficit. -/
noncomputable def τw (k : ℕ) : ℝ := ypow k 30
/-- The bound `(1000 k)^{-20}` on a row's value of its final matched deficit. -/
noncomputable def τm (k : ℕ) : ℝ := ypow k 20
/-- The inverse anchor multiplier `1 / K_tax = (1000 k)^{-100}`. -/
noncomputable def κA (k : ℕ) : ℝ := ypow k 100
/-- The excessive-shortfall threshold `(1000 k)^{-106}` in bank units. -/
noncomputable def σx (k : ℕ) : ℝ := ypow k 106

/-- The special slots as `Fin 7` indices: working slots, spares, shells, anchor host. -/
def jW (a : Bool) : Fin 7 := if a then 0 else 1
def jT (a : Bool) : Fin 7 := if a then 4 else 5
def jH : Fin 7 := 6

/-- The special slot with `Fin 7` index `i`. -/
def sp7 {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (i : Fin 7) : CakeSlot :=
  spAt S (Fin.castSucc i)

/-- The title order of the shells: the depot first. -/
def tOrd {k : ℕ} (hk : 1 ≤ k) (d : Fin k) : Fin k ≃ Fin k := Equiv.swap ⟨0, hk⟩ d

lemma tOrd_zero {k : ℕ} (hk : 1 ≤ k) (d : Fin k) : tOrd hk d ⟨0, hk⟩ = d := by
  unfold tOrd; simp

/-- The data of the reference cuts. -/
structure Setup (k : ℕ) where
  ρ : ℝ
  baseG : Fin k → CakeSlot
  sh1 : Fin k → CakeSlot
  sh2 : Fin k → CakeSlot
  cv : Fin k → ℝ

def Setup.sh {k : ℕ} (su : Setup k) (a : Bool) : Fin k → CakeSlot := if a then su.sh1 else su.sh2

section SetupDefs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The reference model's value of the fixed holdings of title `t` other than the base grant. -/
noncomputable def kap (B : EntranceBank k (Fin k)) (r d : Fin k) (held : Fin k → List CakeSlot)
    (ρ : ℝ) (t : Fin k) : ℝ :=
  ((held t).length + 2) * stockSlotValF k * B.rawBankVal r +
    stockSlotValF k * B.rawBankVal r / k + (if d = t then 5 * stockSlotValF k * B.rawBankVal r + ρ
      else 0)

/-- The reference value of the base remainder. -/
noncomputable def baseRef (B : EntranceBank k (Fin k)) (P : StockParams (Fin k) (Fin k))
    (r : Fin k) : ℝ :=
  (1 - (P.totalCutCount : ℝ) * stockSlotValF k) * B.rawBankVal r

/-- The common reference total of every title. -/
noncomputable def capC (B : EntranceBank k (Fin k)) (P : StockParams (Fin k) (Fin k))
    (r d : Fin k) (held : Fin k → List CakeSlot) (ρ : ℝ) : ℝ :=
  (baseRef B P r + ∑ t, kap B r d held ρ t) / k

/-- The base target of title `t`. -/
noncomputable def baseTgt (B : EntranceBank k (Fin k)) (P : StockParams (Fin k) (Fin k))
    (r d : Fin k) (held : Fin k → List CakeSlot) (ρ : ℝ) (t : Fin k) : ℝ :=
  capC B P r d held ρ - kap B r d held ρ t

/-- **The reference cuts.** The reference buyer reads the depot's remainder, cuts the base
remainder so that every title holds the same reference total `capC`, and cuts both shells into
grants of reference value `F / k`, the depot's first; every buyer reads the reserve. -/
noncomputable def setupTree (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (X R : List CakeSlot) (held : Fin k → List CakeSlot) (r d : Fin k) : RWTree k (Setup k) :=
  (readList r (restList S X)).bind fun restR =>
    (cutConsecutiveSubslots r k hk S.baseRemainder
        (baseTgt B P r d held restR.sum)).bind fun baseG =>
      (cutConsecutiveSubslots r k hk (sp7 S (jT true))
          (fun _ => stockSlotValF k * B.rawBankVal r / k)).bind fun sh1 =>
        (cutConsecutiveSubslots r k hk (sp7 S (jT false))
            (fun _ => stockSlotValF k * B.rawBankVal r / k)).bind fun sh2 =>
          (readSlots R).map fun vals => ⟨restR.sum, baseG, sh1, sh2, fun a => (vals a).sum⟩

/-- Validity of the reference cuts. -/
structure SetupValid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot) (hk : 1 ≤ k)
    (r d : Fin k) (su : Setup k) : Prop where
  ρ_eq : su.ρ = (W r).val (slotListSet (restList S X))
  base_part : IsConsecutiveShellPartition hk S.baseRemainder su.baseG
  base_cov : (⋃ t, (su.baseG t).toSet) = S.baseRemainder.toSet
  base_val : ∀ t, (W r).val (su.baseG t).toSet = baseTgt B P r d held su.ρ t
  sh_part : ∀ a, IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a)
  sh_cov : ∀ a, (⋃ t, (su.sh a t).toSet) = (sp7 S (jT a)).toSet
  sh_val : ∀ a t, (W r).val (su.sh a t).toSet = stockSlotValF k * B.rawBankVal r / k
  cv_eq : ∀ i, su.cv i = (W i).val (slotListSet R)

end SetupDefs

/-! ### Numeric facts -/

lemma F_eq (k : ℕ) : stockSlotValF k = ypow k 3 := F_eq_ypow k

section Numeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma kR_pos : (0 : ℝ) < k := by exact_mod_cast hk

lemma oneR_le_k : (1 : ℝ) ≤ k := by exact_mod_cast hk

lemma ypow_le_one (a : ℕ) : ypow k a ≤ 1 := by
  have := ypow_anti hk (Nat.zero_le a)
  have h0 : ypow k 0 = 1 := by rw [ypow_def, pow_zero]
  linarith

/-- `k (1000 k)^{-a-1} ≤ (1000 k)^{-a} / 1000`. -/
lemma k_mul_ypow_succ (a : ℕ) : (k : ℝ) * ypow k (a + 1) = ypow k a / 1000 := by
  have h := k_mul_yB hk
  calc (k : ℝ) * ypow k (a + 1) = ypow k a * ((k : ℝ) * ypow k 1) := by rw [ypow_add]; ring
    _ = ypow k a / 1000 := by rw [h]; ring

lemma k_mul_ypow_le (a : ℕ) : (k : ℝ) * ypow k (a + 1) ≤ ypow k a := by
  rw [k_mul_ypow_succ hk]
  have := ypow_pos hk a
  linarith

lemma ypow_succ_le (a : ℕ) : ypow k (a + 1) ≤ ypow k a / 1000 := by
  have h1 := k_mul_ypow_succ hk a
  have h2 := ypow_pos hk (a + 1)
  have hk1 := oneR_le_k hk
  nlinarith

lemma totalCut_F_le (m : ℕ) (hmk : m ≤ k) :
    ((1000 * m + 101 + 2 * k : ℕ) : ℝ) * stockSlotValF k ≤ ypow k 1 := by
  rw [F_eq]
  have hk1 := oneR_le_k hk
  have hm : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hcast : ((1000 * m + 101 + 2 * k : ℕ) : ℝ) = 1000 * m + 101 + 2 * k := by push_cast; ring
  rw [hcast]
  have e1 : (k : ℝ) * ypow k 3 = ypow k 2 / 1000 := k_mul_ypow_succ hk 2
  have e2 : ypow k 2 ≤ ypow k 1 / 1000 := ypow_succ_le hk 1
  have h3 := ypow_pos hk 3
  have h1 := ypow_pos hk 1
  have h4 : (1000 * (m : ℝ) + 101 + 2 * k) * ypow k 3 ≤ 1103 * ((k : ℝ) * ypow k 3) := by
    nlinarith
  linarith

end Numeric

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part H: The reference cuts are well posed -/

section SetupSpec

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

lemma val_of_normVal (C : InnerCtx W B G table M) (a : Fin k) (T : Set ℝ) {c : ℝ}
    (h : B.normVal W a T = c) : (W a).val T = c * B.rawBankVal a := by
  rw [← C.raw_mul_normVal a T, h]

lemma val_le_rb (C : InnerCtx W B G table M) (a : Fin k) {T : Set ℝ} (hT : T ⊆ Set.Ioc 0 1) :
    (W a).val T ≤ B.rawBankVal a := by
  rw [C.rawBankVal_eq]; exact (W a).val_mono hT

lemma slotListSet_sub_of {L : List CakeSlot} {U : Set ℝ} (h : ∀ T ∈ L, T.toSet ⊆ U) :
    slotListSet L ⊆ U := by
  intro x hx
  simp only [slotListSet, Set.mem_iUnion] at hx
  obtain ⟨T, hT, hxT⟩ := hx
  exact h T hT hxT

variable {m : ℕ} {r d : Fin k}

/-- The base targets are nonnegative and exhaust the base remainder. -/
lemma baseTgt_facts (hm1 : 1 ≤ m) (hmk : m ≤ k) {P : StockParams (Fin k) (Fin k)} (hPk : P.k = k) (hPm : P.m = m)
    (hPF : P.F = stockSlotValF k) (hPr : P.r_ref = r)
    (C : InnerCtx W B G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {X : List CakeSlot} (hRest : RestFacts S X) (held : Fin k → List CakeSlot)
    (hheld : ∀ t, (held t).length ≤ 2 * m) :
    (∀ t, 0 ≤ baseTgt B P r d held ((W r).val (slotListSet (restList S X))) t) ∧
    ∑ t, baseTgt B P r d held ((W r).val (slotListSet (restList S X))) t =
      (W r).val S.baseRemainder.toSet := by
  have hk : 1 ≤ k := hm1.trans hmk
  have hkR := kR_pos hk
  have hk1 := oneR_le_k hk
  set ρ := (W r).val (slotListSet (restList S X))
  set rb := B.rawBankVal r
  have hrb := B.hRawPos r
  have hF := F_eq k
  have hbase : (W r).val S.baseRemainder.toSet = baseRef B P r := by
    have h := hS.hBaseRemRef
    rw [hPr] at h
    rw [val_of_normVal C r _ h, hPF]; rfl
  have hsum : ∑ t, baseTgt B P r d held ρ t = baseRef B P r := by
    unfold baseTgt capC
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  refine ⟨fun t => ?_, by rw [hsum, hbase]⟩
  -- the remainder is small
  have hρ : ρ ≤ rb - baseRef B P r := by
    have hd : Disjoint (slotListSet (restList S X)) S.baseRemainder.toSet := by
      refine hRest.disjU.mono_right fun x hx => ?_
      unfold usedList; rw [slotListSet_append, slotListSet_append, slotListSet_singleton]
      exact Or.inl (Or.inr hx)
    have hsub : slotListSet (restList S X) ∪ S.baseRemainder.toSet ⊆ Set.Ioc 0 1 := by
      refine Set.union_subset hRest.sub ?_
      have := hS.hBaseRemSub; rw [C.hbank] at this; exact this
    have h1 := val_le_rb C r hsub
    rw [(W r).val_union_disjoint hd S.baseRemainder.measurableSet, hbase] at h1
    linarith
  have htot := totalCut_F_le hk m hmk
  have hTC : (P.totalCutCount : ℝ) * stockSlotValF k ≤ ypow k 1 := by
    rw [P.totalCutCount_eq, hPm, hPk] at *
    exact htot
  have hbr : baseRef B P r ≥ rb / 2 := by
    unfold baseRef
    have := yB_le hk
    nlinarith
  have hy1 := yB_le hk
  have hy3 : (k : ℝ) * ypow k 3 ≤ ypow k 1 / 1000 := by
    have h2 : ypow k 2 ≤ ypow k 1 / 1000 := ypow_succ_le hk 1
    have := ypow_pos hk 1
    rw [k_mul_ypow_succ hk 2]; linarith
  have hy1k : (k : ℝ) * ypow k 1 = 1 / 1000 := k_mul_yB hk
  have hkap : ∀ t, 0 ≤ kap B r d held ρ t := by
    intro t
    unfold kap
    have hρ0 : 0 ≤ ρ := (W r).val_nonneg _
    have hF0 : 0 ≤ stockSlotValF k := (stockSlotValF_pos hk).le
    split_ifs <;> positivity
  have hkap_le : kap B r d held ρ t ≤ rb / (4 * k) := by
    unfold kap
    have hlen : ((held t).length : ℝ) ≤ 2 * k := by
      have := hheld t; have : ((held t).length : ℝ) ≤ 2 * m := by exact_mod_cast this
      have hm : (m : ℝ) ≤ k := by exact_mod_cast hmk
      linarith
    rw [hF]
    have hy3p := ypow_pos hk 3
    have hyr : 0 ≤ ypow k 3 * rb := by positivity
    have hA : (((held t).length : ℝ) + 2) * ypow k 3 * rb ≤ 4 * (k * ypow k 3) * rb := by
      have h4 : ((held t).length : ℝ) + 2 ≤ 4 * k := by linarith
      have := mul_le_mul_of_nonneg_right h4 hyr
      calc (((held t).length : ℝ) + 2) * ypow k 3 * rb
          = (((held t).length : ℝ) + 2) * (ypow k 3 * rb) := by ring
        _ ≤ 4 * k * (ypow k 3 * rb) := this
        _ = 4 * (k * ypow k 3) * rb := by ring
    have hB : ypow k 3 * rb / k ≤ (k * ypow k 3) * rb := by
      rw [div_le_iff₀ hkR]
      have hkk : (1 : ℝ) ≤ k * k := by nlinarith
      have := mul_le_mul_of_nonneg_left hkk hyr
      calc ypow k 3 * rb = ypow k 3 * rb * 1 := by ring
        _ ≤ ypow k 3 * rb * (k * k) := this
        _ = k * ypow k 3 * rb * k := by ring
    have hC : (if d = t then 5 * ypow k 3 * rb + ρ else 0) ≤ 5 * (k * ypow k 3) * rb + ypow k 1 * rb := by
      split_ifs
      · have hρ' : ρ ≤ ypow k 1 * rb := by
          unfold baseRef at hρ
          have h1 : ((P.totalCutCount : ℝ) * stockSlotValF k) * rb ≤ ypow k 1 * rb :=
            mul_le_mul_of_nonneg_right hTC hrb.le
          linarith
        nlinarith
      · have := ypow_pos hk 1; positivity
    have hyk : ypow k 1 = 1 / (1000 * k) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hgoal : rb / (4 * k) = (ypow k 1 * rb) * (250 : ℝ) := by
      rw [hyk]; field_simp; ring
    rw [hgoal]
    nlinarith [ypow_pos hk 1]
  unfold baseTgt capC
  have hsumk : 0 ≤ ∑ t, kap B r d held ρ t := Finset.sum_nonneg fun t _ => hkap t
  rw [sub_nonneg, le_div_iff₀ hkR]
  have : rb / (4 * k) * k = rb / 4 := by field_simp
  nlinarith [hkap_le, this]

end SetupSpec

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part I: The reference cuts, the fixed layouts, and the exit at a discrepant slot -/

section SetupRun

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k}

lemma sp7_ref {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid B W P S) (C : InnerCtx W B P.G table M) (i : Fin 7) :
    (W P.r_ref).val (sp7 S i).toSet = P.F * B.rawBankVal P.r_ref :=
  val_of_normVal C _ _ (spec_ref hS _)

theorem setupTree_spec (hk : 1 ≤ k) {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
    {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ}
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0) :
    RWTree.Spec W (SetupValid W B S X R held hk r d)
      ((restList S X).length + ((k - 1) + ((k - 1) + ((k - 1) + k * R.length))))
      (setupTree hk B S X R held r d) := by
  have C := hpre.ctx
  have hS := hpre.hS
  have hRest := restFacts hS C.hbank hpre.hX hpre.hXsub hpre.hXarms
  obtain ⟨hnn, hsum⟩ := baseTgt_facts hm1 hmk (P := lastStockParams k m hm1 hmk G r d) rfl rfl
    rfl rfl C hS hRest held (fun t => (hpre.held_arms t).1)
  unfold setupTree
  refine (readList_spec W r (restList S X)).bind fun restR hrestR => ?_
  have hρ : restR.sum = (W r).val (slotListSet (restList S X)) := by
    rw [hrestR, val_slotListSet_eq_sum (W r) _ hRest.disj]
  rw [hρ]
  refine (cutConsecutiveSubslots_spec W r k hk S.baseRemainder _ hnn hsum).bind
    fun baseG ⟨hbp, hbc, hbv⟩ => ?_
  have hF := stockSlotValF_pos hk
  have hrb := B.hRawPos r
  have hkR := kR_pos hk
  have hshT : ∀ a : Bool, ∑ _t : Fin k, stockSlotValF k * B.rawBankVal r / k =
      (W r).val (sp7 S (jT a)).toSet := by
    intro a
    rw [show (W r).val (sp7 S (jT a)).toSet = stockSlotValF k * B.rawBankVal r from
      sp7_ref hS C (jT a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine (cutConsecutiveSubslots_spec W r k hk (sp7 S (jT true)) _ (fun _ => by positivity)
    (hshT true)).bind fun sh1 ⟨h1p, h1c, h1v⟩ => ?_
  refine (cutConsecutiveSubslots_spec W r k hk (sp7 S (jT false)) _ (fun _ => by positivity)
    (hshT false)).bind fun sh2 ⟨h2p, h2c, h2v⟩ => ?_
  refine (readSlots_spec W R).map fun vals hvals => ?_
  refine ⟨rfl, hbp, hbc, hbv, fun a => ?_, fun a => ?_, fun a => ?_, fun i => ?_⟩
  · cases a
    · exact h2p
    · exact h1p
  · cases a
    · exact h2c
    · exact h1c
  · cases a
    · exact h2v
    · exact h1v
  · change (vals i).sum = _
    rw [hvals i, val_slotListSet_eq_sum (W i) R hpre.hRdisj]

end SetupRun

/-! ### The fixed layouts -/

section Fixed

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The parked whole special slots of layout `a`, all at the depot. -/
def parkedOf (S : PreparedStock P) (a : Bool) : List CakeSlot :=
  [sp7 S (jW !a), sp7 S 2, sp7 S 3, sp7 S (jT !a), sp7 S jH]

/-- The fixed blocks of layout `a`: backups at home, shell and base grants, the parked special
slots and the depot's remainder. -/
noncomputable def fixBlocks (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) : List (HKey × List (Ent k)) :=
  [(.bk, bkEnts S fun t _ => t),
   (.pub (jT a), gridEnts (tOrd hk d) (su.sh a)),
   (.base, gridEnts (Equiv.refl (Fin k)) su.baseG),
   (.pub (jW !a), entsAt d [sp7 S (jW !a)]),
   (.pub 2, entsAt d [sp7 S 2]),
   (.pub 3, entsAt d [sp7 S 3]),
   (.pub (jT !a), entsAt d [sp7 S (jT !a)]),
   (.pub jH, entsAt d [sp7 S jH]),
   (.rest, entsAt d (restList S X))]

/-- The fixed holdings of title `t` in layout `a`. -/
noncomputable def fixHold (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (t : Fin k) : List CakeSlot :=
  holdOf (ents (fixBlocks S X hk d su a)) t

lemma fixHold_eq (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (t : Fin k) :
    fixHold S X hk d su a t =
      [S.homeBackup (t, 0), S.homeBackup (t, 1), su.sh a ((tOrd hk d).symm t), su.baseG t] ++
        (if d = t then parkedOf S a ++ restList S X else []) := by
  unfold fixHold fixBlocks
  simp only [holdOf_ents_cons, ents_nil, holdOf_nil, holdOf_bkEnts_home, holdOf_gridEnts,
    holdOf_entsAt, List.append_nil, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : d = t
  · simp only [h, ite_true, parkedOf]; simp
  · simp only [h, ite_false]; simp

lemma fixHold_length_le (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (t : Fin k) (ht : t ≠ d) : (fixHold S X hk d su a t).length ≤ 4 := by
  rw [fixHold_eq, ite_eq_right (fun h => ht h.symm)]; simp

lemma fixHold_length_d (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) :
    (fixHold S X hk d su a d).length = 9 + (restList S X).length := by
  rw [fixHold_eq, ite_eq_left rfl]; simp [parkedOf]; omega

end Fixed

/-! ### The exit at a discrepant slot -/

lemma exists_abs_ge_avg : ∀ (L : List ℝ), L ≠ [] → ∃ x ∈ L, (L.map abs).sum / L.length ≤ |x|
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, by simp⟩
  | x :: y :: L, _ => by
      obtain ⟨z, hz, hzge⟩ := exists_abs_ge_avg (y :: L) (List.cons_ne_nil y L)
      by_cases hxz : |z| ≤ |x|
      · refine ⟨x, List.mem_cons_self, ?_⟩
        have hlen : ((y :: L).length : ℝ) > 0 := by simp; positivity
        rw [div_le_iff₀ hlen] at hzge
        rw [div_le_iff₀ (by simp; positivity)]
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hzge ⊢
        push_cast at hzge ⊢
        nlinarith [abs_nonneg x]
      · refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
        have hlen : ((y :: L).length : ℝ) > 0 := by simp; positivity
        rw [div_le_iff₀ hlen] at hzge
        rw [div_le_iff₀ (by simp; positivity)]
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hzge ⊢
        push_cast at hzge ⊢
        push Not at hxz
        nlinarith [abs_nonneg x]

/-- A slot of a list maximizing a score. -/
noncomputable def bestSlot (L : List (CakeSlot × ℝ)) : CakeSlot :=
  if h : ∃ p ∈ L, ∀ q ∈ L, |q.2| ≤ |p.2| then (Classical.choose h).1 else unitSlot

lemma bestSlot_spec (L : List (CakeSlot × ℝ)) (hne : L ≠ []) :
    ∃ p ∈ L, bestSlot L = p.1 ∧ ∀ q ∈ L, |q.2| ≤ |p.2| := by
  classical
  have h : ∃ p ∈ L, ∀ q ∈ L, |q.2| ≤ |p.2| := by
    have hne' : L.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    obtain ⟨p, hp, hmax⟩ := L.toFinset.exists_max_image (fun p => |p.2|) hne'
    exact ⟨p, List.mem_toFinset.mp hp, fun q hq => hmax q (List.mem_toFinset.mpr hq)⟩
  obtain ⟨hp, hmax⟩ := Classical.choose_spec h
  exact ⟨Classical.choose h, hp, by unfold bestSlot; rw [dite_eq_left h], hmax⟩

/-- Read a list of slots in rows `i` and `r`, pick the slot whose normalized readings differ the
most, and divide on the whole unit slot with its indicator. -/
noncomputable def discExit {k : ℕ} (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r i : Fin k) (L : List CakeSlot) :
    RWTree k (UnitLastOutcome k) :=
  (readList i L).bind fun vi => (readList r L).bind fun vr =>
    unitMeasured table G M
      (bestSlot (L.zipWith (fun S (p : ℝ × ℝ) =>
        (S, p.1 / B.rawBankVal i - p.2 / B.rawBankVal r)) (vi.zip vr))) i r

lemma zipWith_zip_map {α β γ δ : Type*} (L : List α) (f : α → β) (g : α → γ)
    (h : α → β × γ → δ) :
    L.zipWith h ((L.map f).zip (L.map g)) = L.map fun x => h x (f x, g x) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

theorem discExit_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (mm : ℕ) (r i : Fin k) (L : List CakeSlot)
    (hL : ∀ S ∈ L, S.toSet ⊆ Set.Ioc 0 1) {c : ℝ}
    (hc : gapThr k * L.length ≤ c)
    (hsum : c < (L.map fun S => |B.normVal W i S.toSet - B.normVal W r S.toSet|).sum) :
    RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧
        LastCharge mm G out)
      (L.length + (L.length + k * 3)) (discExit B table G M r i L) := by
  unfold discExit
  refine (readList_spec W i L).bind fun vi hvi => (readList_spec W r L).bind fun vr hvr => ?_
  have hne : L ≠ [] := by
    rintro rfl
    simp at hsum
    have := gapThr_pos C.hk
    simp at hc
    linarith
  set pairs := L.zipWith (fun S (p : ℝ × ℝ) =>
    (S, p.1 / B.rawBankVal i - p.2 / B.rawBankVal r)) (vi.zip vr)
  have hpairs : pairs = L.map fun S =>
      (S, B.normVal W i S.toSet - B.normVal W r S.toSet) := by
    simp only [pairs, hvi, hvr]
    rw [zipWith_zip_map]
    refine List.map_congr_left fun S _ => ?_
    simp only [EntranceBank.normVal, C.hidx]
  have hpne : pairs ≠ [] := by rw [hpairs]; simpa using hne
  obtain ⟨p, hp, hbest, hmax⟩ := bestSlot_spec pairs hpne
  rw [hpairs] at hp hmax
  obtain ⟨S₀, hS₀, rfl⟩ := List.mem_map.mp hp
  rw [hbest]
  refine unitMeasured_spec C mm S₀ (hL S₀ hS₀) i r ?_
  -- the largest term is at least the average
  obtain ⟨x, hx, hxge⟩ := exists_abs_ge_avg
    (L.map fun S => B.normVal W i S.toSet - B.normVal W r S.toSet) (by simpa using hne)
  obtain ⟨S₁, hS₁, rfl⟩ := List.mem_map.mp hx
  have hmS : |B.normVal W i S₁.toSet - B.normVal W r S₁.toSet| ≤
      |B.normVal W i S₀.toSet - B.normVal W r S₀.toSet| :=
    hmax _ (List.mem_map.mpr ⟨S₁, hS₁, rfl⟩)
  rw [List.map_map, List.length_map] at hxge
  have hlen : (0 : ℝ) < L.length := by
    have : 0 < L.length := List.length_pos_iff.mpr hne
    exact_mod_cast this
  have hsum' : c / L.length < (L.map fun S =>
      |B.normVal W i S.toSet - B.normVal W r S.toSet|).sum / L.length :=
    div_lt_div_of_pos_right hsum hlen
  have hgap : gapThr k ≤ c / L.length := by rw [le_div_iff₀ hlen]; exact hc
  have : (L.map ((fun x => |x|) ∘ fun S => B.normVal W i S.toSet - B.normVal W r S.toSet)) =
      L.map fun S => |B.normVal W i S.toSet - B.normVal W r S.toSet| := rfl
  rw [this] at hxge
  linarith

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part J: Validity of the layouts and the reference identity -/

section LayoutValid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}

/-- The blocks of layout `a` with the working-slot grants `wG`. -/
noncomputable def layBlocks (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (wG : Fin k → CakeSlot) : List (HKey × List (Ent k)) :=
  fixBlocks S X hk d su a ++ [(.pub (jW a), gridEnts (Equiv.refl (Fin k)) wG)]

/-- The holdings of title `t` in layout `a`. -/
noncomputable def layHold (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (wG : Fin k → CakeSlot) (t : Fin k) : List CakeSlot :=
  holdOf (ents (layBlocks S X hk d su a wG)) t

lemma layHold_eq (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k)
    (su : Setup k) (a : Bool) (wG : Fin k → CakeSlot) (t : Fin k) :
    layHold S X hk d su a wG t = fixHold S X hk d su a t ++ [wG t] := by
  unfold layHold layBlocks fixHold
  rw [ents_append, holdOf_append, ents_cons, ents_nil, List.append_nil, holdOf_gridEnts]
  rfl

lemma union_seven (S : PreparedStock P) (a : Bool) :
    (sp7 S (jT a)).toSet ∪ (sp7 S (jW !a)).toSet ∪ (sp7 S 2).toSet ∪ (sp7 S 3).toSet ∪
      (sp7 S (jT !a)).toSet ∪ (sp7 S jH).toSet ∪ (sp7 S (jW a)).toSet =
      ⋃ i : Fin 7, (spAt S (Fin.castSucc i)).toSet := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · intro h
    cases a <;>
    · simp only [jT, jW, jH, Bool.not_true, Bool.not_false, ite_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨i, hi⟩
    cases a <;> fin_cases i <;> simp only [jT, jW, jH, Bool.not_true, Bool.not_false,
      ite_true] <;> simp_all [sp7]

lemma entsAt_single_disj (o : Fin k) (T : CakeSlot) : SlotsDisjoint (slotsOf (entsAt o [T])) := by
  rw [slotsOf_entsAt]; exact List.pairwise_singleton _ _

lemma entsAt_single_sub (o : Fin k) (T : CakeSlot) :
    ∀ e ∈ entsAt o [T], e.slot.toSet ⊆ T.toSet := by
  intro e he; simp [entsAt] at he; rw [he]

variable (hS : PreparedStockValid B W P S) {X : List CakeSlot} (hRest : RestFacts S X)
  (hXU : Disjoint (slotListSet X) (slotListSet (usedList S)))
include hS hRest hXU

/-- **The layouts are partitions of the complement of the excluded slots.** -/
theorem layValid (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool)
    (hsh : IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a))
    (hshc : (⋃ t, (su.sh a t).toSet) = (sp7 S (jT a)).toSet)
    (hbp : IsConsecutiveShellPartition hk S.baseRemainder su.baseG)
    (hbc : (⋃ t, (su.baseG t).toSet) = S.baseRemainder.toSet)
    (wG : Fin k → CakeSlot) (hwp : IsConsecutiveShellPartition hk (sp7 S (jW a)) wG)
    (hwc : (⋃ t, (wG t).toSet) = (sp7 S (jW a)).toSet) :
    EntsValid (ents (layBlocks S X hk d su a wG)) (Set.Ioc 0 1 \ slotListSet X) := by
  have hhost := hostSet_pairwise hS hRest
  refine ⟨slotsDisjoint_blocks (hostSet S X) hhost _ ?_ ?_ ?_, ?_⟩
  · unfold layBlocks fixBlocks
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    cases a <;> decide
  · intro b hb
    unfold layBlocks fixBlocks at hb
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · rw [slotsOf_bkEnts]; exact bkList_disj hS
    · exact slotsDisjoint_gridEnts _ hsh.pairwise_disjoint
    · exact slotsDisjoint_gridEnts _ hbp.pairwise_disjoint
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · rw [slotsOf_entsAt]; exact hRest.disj
    · exact slotsDisjoint_gridEnts _ hwp.pairwise_disjoint
    · simp at h
  · intro b hb e he
    unfold layBlocks fixBlocks at hb
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · change e.slot.toSet ⊆ slotListSet (bkList S)
      have hm : e.slot ∈ slotsOf (bkEnts S fun t _ => t) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_bkEnts] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hsh.subset_shell j
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hbp.subset_shell j
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · change e.slot.toSet ⊆ slotListSet (restList S X)
      have hm : e.slot ∈ slotsOf (entsAt d (restList S X)) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_entsAt] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hwp.subset_shell j
    · simp at h
  · rw [slotListSet_ents, ← hosts_cover hRest hXU, ← union_seven S a]
    unfold layBlocks fixBlocks
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      Set.iUnion_iUnion_eq_or_left, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_left,
      slotsOf_bkEnts, slotsOf_entsAt, slotListSet_gridEnts, slotListSet_singleton]
    rw [hshc, hbc, hwc]
    ext x; simp only [Set.mem_union]; tauto

omit hXU in
/-- The fixed blocks alone are disjoint. -/
theorem fixDisj (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool)
    (hsh : IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a))
    (hbp : IsConsecutiveShellPartition hk S.baseRemainder su.baseG) :
    SlotsDisjoint (slotsOf (ents (fixBlocks S X hk d su a))) := by
  have hhost := hostSet_pairwise hS hRest
  refine slotsDisjoint_blocks (hostSet S X) hhost _ ?_ ?_ ?_
  · unfold fixBlocks
    simp only [List.map_cons, List.map_nil]
    cases a <;> decide
  · intro b hb
    unfold fixBlocks at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · rw [slotsOf_bkEnts]; exact bkList_disj hS
    · exact slotsDisjoint_gridEnts _ hsh.pairwise_disjoint
    · exact slotsDisjoint_gridEnts _ hbp.pairwise_disjoint
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · rw [slotsOf_entsAt]; exact hRest.disj
    · simp at h
  · intro b hb e he
    unfold fixBlocks at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · change e.slot.toSet ⊆ slotListSet (bkList S)
      have hm : e.slot ∈ slotsOf (bkEnts S fun t _ => t) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_bkEnts] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hsh.subset_shell j
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hbp.subset_shell j
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · change e.slot.toSet ⊆ slotListSet (restList S X)
      have hm : e.slot ∈ slotsOf (entsAt d (restList S X)) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_entsAt] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · simp at h

end LayoutValid

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part K: The reference identity, the fixed readings and the base test -/

section Ref

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k}

lemma val_list_sum_eq (v : CakeValuation) (L : List CakeSlot) (hL : SlotsDisjoint L) (c : ℝ)
    (hc : ∀ T ∈ L, v.val T.toSet = c) : v.val (slotListSet L) = L.length * c := by
  rw [val_slotListSet_eq_sum v L hL, List.map_congr_left hc, List.map_const', List.sum_replicate,
    nsmul_eq_mul]

lemma fixHold_disj {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid B W P S) {X : List CakeSlot} (hRest : RestFacts S X)
    (hk : 1 ≤ k) (su : Setup k) (a : Bool)
    (hsh : IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a))
    (hbp : IsConsecutiveShellPartition hk S.baseRemainder su.baseG) (t : Fin k) :
    SlotsDisjoint (fixHold S X hk d su a t) :=
  slotsDisjoint_holdOf (fixDisj hS hRest hk d su a hsh hbp) t

theorem ref_identity (hk : 1 ≤ k) {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
    {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ}
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0)
    {su : Setup k} (hsu : SetupValid W B S X R held hk r d su) (a : Bool) (t : Fin k) :
    (W r).val (slotListSet (held t)) + (W r).val (slotListSet (fixHold S X hk d su a t)) =
      capC B (lastStockParams k m hm1 hmk G r d) r d held su.ρ := by
  have C := hpre.ctx
  have hS := hpre.hS
  have hRest := restFacts hS C.hbank hpre.hX hpre.hXsub hpre.hXarms
  set rb := B.rawBankVal r
  set F := stockSlotValF k
  have harm : (W r).val (slotListSet (held t)) = (held t).length * (F * rb) := by
    refine val_list_sum_eq (W r) _ (hpre.held_disj t) _ fun T hT => ?_
    obtain ⟨s, hs | hs⟩ := (hpre.held_arms t).2 T hT <;> rw [hs]
    · exact val_of_normVal C r _ (hS.hFgRef s).1
    · exact val_of_normVal C r _ (hS.hFgRef s).2
  have hdisj := fixHold_disj (d := d) hS hRest hk su a (hsu.sh_part a) hsu.base_part t
  rw [val_slotListSet_eq_sum (W r) _ hdisj, fixHold_eq] at *
  have hbk : ∀ b : Fin 2, (W r).val (S.homeBackup (t, b)).toSet = F * rb :=
    fun b => val_of_normVal C r _ (hS.hHomeRef (t, b))
  have hsp : ∀ i : Fin 7, (W r).val (sp7 S i).toSet = F * rb := fun i => sp7_ref hS C i
  have hrest : ((restList S X).map fun T => (W r).val T.toSet).sum = su.ρ := by
    rw [hsu.ρ_eq, val_slotListSet_eq_sum (W r) _ hRest.disj]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hbk, hsu.sh_val, hsu.base_val]
  unfold baseTgt kap
  by_cases hdt : d = t
  · simp only [hdt, ite_true, List.map_append, List.sum_append, parkedOf, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, hsp, hrest]
    rw [harm]; ring
  · simp only [hdt, ite_false, List.map_nil, List.sum_nil]
    rw [harm]; ring

end Ref

/-! ### The fixed readings -/

/-- Every buyer reads the fixed holdings of both layouts at her open titles. -/
noncomputable def fixedTree {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k) (su : Setup k)
    (G : BipOpenGraph (Fin k) (Fin k)) : RWTree k (Bool → Fin k → Fin k → ℝ) :=
  (readEdges G (fixHold S X hk d su true)).bind fun o₁ =>
    (readEdges G (fixHold S X hk d su false)).map fun o₂ a => if a then o₁ else o₂

theorem fixedTree_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {X : List CakeSlot} (hRest : RestFacts S X) (hk : 1 ≤ k) (d : Fin k) (su : Setup k)
    (hsh : ∀ a, IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a))
    (hbp : IsConsecutiveShellPartition hk S.baseRemainder su.baseG)
    (G : BipOpenGraph (Fin k) (Fin k)) :
    RWTree.Spec W (fun obs => ∀ a i t, (i, t) ∈ G.edges →
        obs a i t = (W i).val (slotListSet (fixHold S X hk d su a t)))
      (edgeCost G (fixHold S X hk d su true) + edgeCost G (fixHold S X hk d su false))
      (fixedTree S X hk d su G) := by
  unfold fixedTree
  refine (readEdges_spec W G _ (fixHold_disj hS hRest hk su true (hsh true) hbp)).bind
    fun o₁ h₁ => (readEdges_spec W G _ (fixHold_disj hS hRest hk su false (hsh false) hbp)).map
      fun o₂ h₂ => ?_
  intro a i t hit
  cases a
  · exact h₂ i t hit
  · exact h₁ i t hit

/-! ### The base test -/

section BaseTest

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

lemma list_abs_sum_le : ∀ (L : List ℝ), |L.sum| ≤ (L.map abs).sum
  | [] => by simp
  | x :: L => by
      simp only [List.sum_cons, List.map_cons]
      exact (abs_add_le _ _).trans (by linarith [list_abs_sum_le L])

lemma sum_normVal_eq (C : InnerCtx W B G table M) (i : Fin k) (L : List CakeSlot)
    (hL : SlotsDisjoint L) :
    (L.map fun T => B.normVal W i T.toSet).sum = (W i).val (slotListSet L) / B.rawBankVal i := by
  rw [val_slotListSet_eq_sum (W i) L hL]
  induction L with
  | nil => simp
  | cons T L ih =>
      simp only [List.map_cons, List.sum_cons, ih (List.pairwise_cons.mp hL).2, add_div]
      simp only [EntranceBank.normVal, C.hidx]

lemma sum_sub_map {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]; ring

/-- A failed comparison of a whole list of slots with its reference value gives a discrepant
slot. -/
lemma disc_of_list (C : InnerCtx W B G table M) (r i : Fin k) (L : List CakeSlot)
    (hL : SlotsDisjoint L) {c vi vr : ℝ}
    (hvi : (W i).val (slotListSet L) = vi) (hvr : (W r).val (slotListSet L) = vr)
    (hc : c < |vi / B.rawBankVal i - vr / B.rawBankVal r|) :
    c < (L.map fun T => |B.normVal W i T.toSet - B.normVal W r T.toSet|).sum := by
  have h1 := list_abs_sum_le (L.map fun T => B.normVal W i T.toSet - B.normVal W r T.toSet)
  rw [List.map_map] at h1
  rw [sum_sub_map, sum_normVal_eq C i L hL, sum_normVal_eq C r L hL, hvi, hvr] at h1
  exact hc.trans_le h1

end BaseTest

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part L: The working slot of one layout

Every buyer marks on the working slot a prefix of her own value equal to her deficit at each open
title (clipped at half the slot), the reference buyer reads these prefixes, and cuts the slot so that
the optimal matching of the reference model, with supporting subsidies and an equal surplus, is an
exact favorite in the model. Two tests guard the model: a matched deficit read high by the reference
buyer, or a final matched deficit read high by its own row, is a discrepant slot. -/

/-- The results of the working-slot step. -/
structure WRes (k : ℕ) where
  wv : Fin k → ℝ
  xs : Fin k → Fin k → ℝ
  ρ : Fin k → Fin k → ℝ
  M2 : Fin k ≃ Fin k
  q : Fin k → ℝ
  wG : Fin k → CakeSlot
  ow : Fin k → Fin k → ℝ

section WDefs

variable {k : ℕ}

/-- The clipped deficit of row `i` at title `t`. -/
noncomputable def ddOf (G : BipOpenGraph (Fin k) (Fin k)) (Apre : Fin k → Fin k → ℝ)
    (wv : Fin k → ℝ) (i t : Fin k) : ℝ :=
  if (i, t) ∈ G.edges then min (wv i / 2) (G.rowMax Apre i - Apre i t) else 0

/-- The model table: minus the reference value of the deficit prefixes, in bank units. -/
noncomputable def Amod (B : EntranceBank k (Fin k)) (r : Fin k) (ρ : Fin k → Fin k → ℝ) :
    Fin k → Fin k → ℝ := fun i t => -ρ i t / B.rawBankVal r

open Classical in
/-- An optimal matching of the model (the given matching if there is none). -/
noncomputable def optM (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (A : Fin k → Fin k → ℝ) : Fin k ≃ Fin k :=
  if h : G.perfectMatchings.Nonempty then Classical.choose (G.exists_max_matching h A) else M

/-- The reference values of the working-slot grants. -/
noncomputable def wTgt (B : EntranceBank k (Fin k)) (r : Fin k) (q : Fin k → ℝ) (t : Fin k) : ℝ :=
  (q t + (stockSlotValF k - ∑ l, q l) / k) * B.rawBankVal r

open Classical in
/-- **The working-slot step of one layout.** -/
noncomputable def wTree (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r : Fin k) (Wa : CakeSlot)
    (Apre : Fin k → Fin k → ℝ) : RWTree k (UnitLastOutcome k ⊕ WRes k) :=
  (runFin k fun i => (readList i [Wa]).map List.sum).bind fun wv =>
  (runFin k fun i => runFin k fun t =>
      if (i, t) ∈ G.edges then
        B.markNormTarget i Wa (wv i / B.rawBankVal i) (ddOf G Apre wv i t / B.rawBankVal i)
      else .pure Wa.leftEnd).bind fun xs =>
  (runFin k fun i => runFin k fun t =>
      if (i, t) ∈ G.edges then (readList r [Wa.prefixAt (xs i t)]).map List.sum
      else .pure 0).bind fun ρ =>
  if ha : ∃ i, τw k * B.rawBankVal r < ρ i (M i) then
    (discExit B table G M r (Classical.choose ha)
      [Wa.prefixAt (xs (Classical.choose ha) (M (Classical.choose ha)))]).map Sum.inl
  else
    let M2 := optM G M (Amod B r ρ)
    let q := G.minSubsidy (Amod B r ρ) M2
    if hb : ∃ i, τm k * B.rawBankVal i < ddOf G Apre wv i (M2 i) then
      (discExit B table G M r (Classical.choose hb)
        [Wa.prefixAt (xs (Classical.choose hb) (M2 (Classical.choose hb)))]).map Sum.inl
    else
      (cutConsecutiveSubslots r k hk Wa (wTgt B r q)).bind fun wG =>
        (readEdges G fun t => [wG t]).map fun ow => Sum.inr ⟨wv, xs, ρ, M2, q, wG, ow⟩

/-- Validity of the results of the working-slot step. -/
structure WResValid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r : Fin k) (hk : 1 ≤ k)
    (Wa : CakeSlot) (Apre : Fin k → Fin k → ℝ) (w : WRes k) : Prop where
  wv_eq : ∀ i, w.wv i = (W i).val Wa.toSet
  pref_val : ∀ i t, (i, t) ∈ G.edges → (W i).val (Wa.prefixAt (w.xs i t)).toSet =
    ddOf G Apre w.wv i t
  ρ_eq : ∀ i t, (i, t) ∈ G.edges → w.ρ i t = (W r).val (Wa.prefixAt (w.xs i t)).toSet
  ρ_le : ∀ i, w.ρ i (M i) ≤ τw k * B.rawBankVal r
  M2_perf : G.IsPerfectMatching w.M2
  q_supp : G.IsSupportingSubsidy (Amod B r w.ρ) w.M2 w.q
  q_sum : ∑ l, w.q l ≤ (k : ℝ) ^ 2 * τw k
  dd_le : ∀ i, ddOf G Apre w.wv i (w.M2 i) ≤ τm k * B.rawBankVal i
  wG_part : IsConsecutiveShellPartition hk Wa w.wG
  wG_cov : (⋃ t, (w.wG t).toSet) = Wa.toSet
  wG_val : ∀ t, (W r).val (w.wG t).toSet = wTgt B r w.q t
  ow_eq : ∀ i t, (i, t) ∈ G.edges → w.ow i t = (W i).val (w.wG t).toSet

end WDefs

section WSpec

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

lemma sum_edges_one (G : BipOpenGraph (Fin k) (Fin k)) :
    (∑ i : Fin k, ∑ t : Fin k, if (i, t) ∈ G.edges then 1 else 0) = G.numEdges := by
  classical
  rw [← G.sum_buyerDeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold BipOpenGraph.buyerDeg BipOpenGraph.neighbors
  rw [Finset.card_filter]

lemma runFin_edges_spec {α : Type} (G : BipOpenGraph (Fin k) (Fin k))
    (step : Fin k → Fin k → RWTree k α) (dflt : α) (post : Fin k → Fin k → α → Prop)
    (hstep : ∀ i t, (i, t) ∈ G.edges → RWTree.Spec W (post i t) 1 (step i t)) :
    RWTree.Spec W (fun f => ∀ i t, (i, t) ∈ G.edges → post i t (f i t)) G.numEdges
      (runFin k fun i => runFin k fun t =>
        if (i, t) ∈ G.edges then step i t else .pure dflt) := by
  classical
  have hinner : ∀ i : Fin k, RWTree.Spec W
      (fun row : Fin k → α => ∀ t, (i, t) ∈ G.edges → post i t (row t))
      (∑ t : Fin k, if (i, t) ∈ G.edges then 1 else 0)
      (runFin k fun t => if (i, t) ∈ G.edges then step i t else .pure dflt) := by
    intro i
    refine spec_runFin (V := W) k (fun t v => (i, t) ∈ G.edges → post i t v)
      (fun t => if (i, t) ∈ G.edges then 1 else 0) _ fun t => ?_
    by_cases hit : (i, t) ∈ G.edges
    · rw [ite_eq_left hit, ite_eq_left hit]
      exact (hstep i t hit).mono_post fun v hv _ => hv
    · rw [ite_eq_right hit, ite_eq_right hit]
      exact .pure fun h => absurd h hit
  have h := spec_runFin (V := W) k _ _ _ hinner
  rw [sum_edges_one] at h
  exact h

lemma ddOf_nonneg (G : BipOpenGraph (Fin k) (Fin k)) (Apre : Fin k → Fin k → ℝ)
    {wv : Fin k → ℝ} (hwv : ∀ i, 0 ≤ wv i) (i t : Fin k) : 0 ≤ ddOf G Apre wv i t := by
  unfold ddOf
  split_ifs with hit
  · exact le_min (by linarith [hwv i]) (sub_nonneg.mpr (G.le_rowMax Apre hit))
  · exact le_rfl

lemma ddOf_le_half (G : BipOpenGraph (Fin k) (Fin k)) (Apre : Fin k → Fin k → ℝ)
    {wv : Fin k → ℝ} (hwv : ∀ i, 0 ≤ wv i) (i t : Fin k) : ddOf G Apre wv i t ≤ wv i / 2 := by
  unfold ddOf
  split_ifs
  · exact min_le_left _ _
  · linarith [hwv i]

lemma ddOf_le_def (G : BipOpenGraph (Fin k) (Fin k)) (Apre : Fin k → Fin k → ℝ)
    (wv : Fin k → ℝ) {i t : Fin k} (hit : (i, t) ∈ G.edges) :
    ddOf G Apre wv i t ≤ G.rowMax Apre i - Apre i t := by
  unfold ddOf; rw [ite_eq_left hit]; exact min_le_right _ _

lemma ddOf_eq_of_lt (G : BipOpenGraph (Fin k) (Fin k)) (Apre : Fin k → Fin k → ℝ)
    (wv : Fin k → ℝ) {i t : Fin k} (hit : (i, t) ∈ G.edges)
    (hlt : ddOf G Apre wv i t < wv i / 2) :
    ddOf G Apre wv i t = G.rowMax Apre i - Apre i t := by
  unfold ddOf at hlt ⊢
  rw [ite_eq_left hit] at hlt ⊢
  rcases min_cases (wv i / 2) (G.rowMax Apre i - Apre i t) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at hlt; exact absurd hlt (lt_irrefl _)
  · exact h1

end WSpec

section WSpecMain

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

/-- The exit postcondition of the completion step. -/
def ExitPost (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (mm : ℕ) (out : UnitLastOutcome k) : Prop :=
  UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧ LastCharge mm G out

/-- The numeric facts used by the working-slot step. -/
structure WNum (k : ℕ) (F δ ε0 : ℝ) : Prop where
  gap_a : gapThr k ≤ τw k - ε0
  gap_b : gapThr k ≤ τm k - (k + 1) * τw k
  qfit : (k : ℝ) ^ 2 * τw k ≤ F
  clip : τm k < (F - δ) / 2
  τw_pos : 0 < τw k

theorem wTree_spec (C : InnerCtx W B G table M) (mm : ℕ) (r : Fin k) (Wa : CakeSlot)
    (hWa : Wa.toSet ⊆ Set.Ioc 0 1) {F δ ε0 : ℝ} (hFdef : F = stockSlotValF k)
    (hN : WNum k F δ ε0)
    (hWr : (W r).val Wa.toSet = F * B.rawBankVal r)
    (hWi : ∀ i, (F - δ) * B.rawBankVal i ≤ (W i).val Wa.toSet)
    (Apre : Fin k → Fin k → ℝ) (hApre : ∀ i, G.rowShortfall Apre M i ≤ ε0 * B.rawBankVal i) :
    RWTree.Spec W (fun res => match res with
        | .inl out => ExitPost W G table mm out
        | .inr w => WResValid W B G M r C.hk Wa Apre w)
      (k + (G.numEdges + (G.numEdges + (3 * k + 2 + (k + G.numEdges)))))
      (wTree C.hk B table G M r Wa Apre) := by
  classical
  subst hFdef
  have hk := C.hk
  have hrb : ∀ i, 0 < B.rawBankVal i := B.hRawPos
  have hFδ : 0 < stockSlotValF k - δ := by have := hN.clip; have : 0 < τm k := ypow_pos hk 20; linarith
  unfold wTree
  -- the slot values
  have hwv := spec_runFin (V := W) k (fun i v => v = (W i).val Wa.toSet) (fun _ => 1)
    (fun i => (readList i [Wa]).map List.sum) fun i => by
      have := readList_sum_spec W i [Wa] (List.pairwise_singleton _ _)
      simpa using this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hwv
  refine hwv.bind fun wv hwv => ?_
  have hwv0 : ∀ i, 0 ≤ wv i := fun i => by rw [hwv i]; exact (W i).val_nonneg _
  -- the marks
  have hmark := runFin_edges_spec (W := W) G
    (fun i t => B.markNormTarget i Wa (wv i / B.rawBankVal i)
      (ddOf G Apre wv i t / B.rawBankVal i)) Wa.leftEnd
    (fun i t x => B.MarkPost W i Wa (ddOf G Apre wv i t / B.rawBankVal i) x) fun i t _ => by
      refine B.spec_markNormTarget W i Wa ?_ ?_ ?_
      · rw [hwv i]; unfold EntranceBank.normVal; rw [C.hidx]
      · exact div_nonneg (ddOf_nonneg G Apre hwv0 i t) (hrb i).le
      · refine div_le_div_of_nonneg_right ?_ (hrb i).le
        have := ddOf_le_half G Apre hwv0 i t; linarith [hwv0 i]
  refine hmark.bind fun xs hxs => ?_
  have hpref : ∀ i t, (i, t) ∈ G.edges →
      (W i).val (Wa.prefixAt (xs i t)).toSet = ddOf G Apre wv i t := by
    intro i t hit
    have h := (hxs i t hit).2.2.1
    rw [val_of_normVal C i _ h]; exact div_mul_cancel₀ _ (hrb i).ne'
  -- the reference readings
  have hread := runFin_edges_spec (W := W) G
    (fun i t => (readList r [Wa.prefixAt (xs i t)]).map List.sum) 0
    (fun i t v => v = (W r).val (Wa.prefixAt (xs i t)).toSet) fun i t _ => by
      have := readList_sum_spec W r [Wa.prefixAt (xs i t)] (List.pairwise_singleton _ _)
      simpa using this
  refine hread.bind fun ρ hρ => ?_
  have hρ0 : ∀ i t, (i, t) ∈ G.edges → 0 ≤ ρ i t := fun i t hit => by
    rw [hρ i t hit]; exact (W r).val_nonneg _
  have hdd_le : ∀ i, ddOf G Apre wv i (M i) ≤ ε0 * B.rawBankVal i := by
    intro i
    have h1 := ddOf_le_def G Apre wv (C.hM i)
    have h2 := BipOpenGraph.rowShortfall_eq_rowMax_sub Apre
      (G.mem_perfectMatchings.mpr C.hM) i
    rw [← h2] at h1
    exact h1.trans (hApre i)
  have hgap0 := gapThr_pos hk
  by_cases ha : ∃ i, τw k * B.rawBankVal r < ρ i (M i)
  · -- test (a) fails: the reference buyer reads a matched deficit high
    rw [dite_eq_left ha]
    set i := Classical.choose ha
    have hi := Classical.choose_spec ha
    refine ((discExit_spec C mm r i [Wa.prefixAt (xs i (M i))]
      (fun S hS => by simp at hS; rw [hS]; exact (Wa.prefixAt_subset _).trans hWa)
      (c := τw k - ε0) (by simpa using hN.gap_a) ?_).map fun out hout => hout).mono_budget
      (by simp only [List.length_singleton]; omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hni : B.normVal W i (Wa.prefixAt (xs i (M i))).toSet ≤ ε0 := by
      unfold EntranceBank.normVal; rw [C.hidx, hpref i (M i) (C.hM i), div_le_iff₀ (hrb i)]
      exact hdd_le i
    have hnr : τw k < B.normVal W r (Wa.prefixAt (xs i (M i))).toSet := by
      unfold EntranceBank.normVal; rw [C.hidx, ← hρ i (M i) (C.hM i), lt_div_iff₀ (hrb r)]
      exact hi
    have := hN.gap_a
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  rw [dite_eq_right ha]
  dsimp only
  set M2 := optM G M (Amod B r ρ)
  set q := G.minSubsidy (Amod B r ρ) M2
  have hMne : G.perfectMatchings.Nonempty := ⟨M, G.mem_perfectMatchings.mpr C.hM⟩
  have hM2 : M2 ∈ G.perfectMatchings ∧
      BipOpenGraph.matchingScore (Amod B r ρ) M2 = G.maxMatchingScore hMne (Amod B r ρ) := by
    have := Classical.choose_spec (G.exists_max_matching hMne (Amod B r ρ))
    simp only [M2, optM, dite_eq_left hMne]; exact this
  have hshortM : ∀ u, G.rowShortfall (Amod B r ρ) M u ≤ τw k := by
    intro u
    refine OracleLastStep2.rowShortfall_le_of_forall _ M u hN.τw_pos.le fun l hl => ?_
    unfold Amod
    have h1 := hρ0 u l hl
    have h2 : ρ u (M u) ≤ τw k * B.rawBankVal r := le_of_not_gt fun h => ha ⟨u, h⟩
    rw [div_sub_div_same, div_le_iff₀ (hrb r)]
    linarith
  by_cases hb : ∃ i, τm k * B.rawBankVal i < ddOf G Apre wv i (M2 i)
  · -- test (b) fails: a final matched deficit is clipped or read high by its row
    rw [dite_eq_left hb]
    set i := Classical.choose hb
    have hi := Classical.choose_spec hb
    have hremat := BipOpenGraph.rematch_loss_le_sum_rowShortfall hMne (Amod B r ρ)
      (G.mem_perfectMatchings.mpr C.hM) hM2.1 hM2.2 i
    have hsum : ∑ u : Fin k, G.rowShortfall (Amod B r ρ) M u ≤ k * τw k := by
      calc ∑ u : Fin k, G.rowShortfall (Amod B r ρ) M u ≤ ∑ _u : Fin k, τw k :=
            Finset.sum_le_sum fun u _ => hshortM u
        _ = k * τw k := by simp
    have hM2e : (i, M2 i) ∈ G.edges := (G.mem_perfectMatchings.mp hM2.1) i
    refine ((discExit_spec C mm r i [Wa.prefixAt (xs i (M2 i))]
      (fun S hS => by simp at hS; rw [hS]; exact (Wa.prefixAt_subset _).trans hWa)
      (c := τm k - (k + 1) * τw k) (by simpa using hN.gap_b) ?_).map
        fun out hout => hout).mono_budget (by simp only [List.length_singleton]; omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hni : τm k < B.normVal W i (Wa.prefixAt (xs i (M2 i))).toSet := by
      unfold EntranceBank.normVal; rw [C.hidx, hpref i (M2 i) hM2e, lt_div_iff₀ (hrb i)]
      exact hi
    have hnr : B.normVal W r (Wa.prefixAt (xs i (M2 i))).toSet ≤ (k + 1) * τw k := by
      unfold EntranceBank.normVal; rw [C.hidx, ← hρ i (M2 i) hM2e]
      have h2 : ρ i (M i) ≤ τw k * B.rawBankVal r := le_of_not_gt fun h => ha ⟨i, h⟩
      unfold Amod at hremat
      have h3 : ρ i (M i) / B.rawBankVal r ≤ τw k := by rw [div_le_iff₀ (hrb r)]; exact h2
      have h4 : -ρ i (M i) / B.rawBankVal r - -ρ i (M2 i) / B.rawBankVal r =
          ρ i (M2 i) / B.rawBankVal r - ρ i (M i) / B.rawBankVal r := by ring
      have h5 : -ρ i (M i) / B.rawBankVal r - -ρ i (M2 i) / B.rawBankVal r ≤ k * τw k :=
        hremat.trans hsum
      linarith
    have := hN.gap_b
    rw [abs_of_pos (by linarith)]
    linarith
  · -- the cut and the readings
    rw [dite_eq_right hb]
    have hqsupp := BipOpenGraph.isSupportingSubsidy_minSubsidy hMne (Amod B r ρ) hM2.1 hM2.2
    have hqsum := BipOpenGraph.sum_minSubsidy_le_sq_mul hMne (Amod B r ρ)
      (G.mem_perfectMatchings.mpr C.hM) hM2.1 hM2.2 hshortM
    rw [Fintype.card_fin] at hqsum
    have hq0 : ∀ l, 0 ≤ q l := hqsupp.1
    have hqF : ∑ l, q l ≤ stockSlotValF k := hqsum.trans hN.qfit
    have hkR := kR_pos hk
    have htgt0 : ∀ t, 0 ≤ wTgt B r q t := by
      intro t; unfold wTgt
      have : 0 ≤ (stockSlotValF k - ∑ l, q l) / k := div_nonneg (by linarith) hkR.le
      exact mul_nonneg (add_nonneg (hq0 t) this) (hrb r).le
    have htgtsum : ∑ t, wTgt B r q t = (W r).val Wa.toSet := by
      unfold wTgt
      rw [hWr, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    refine ((cutConsecutiveSubslots_spec W r k hk Wa (wTgt B r q) htgt0 htgtsum).bind
      (q₂ := G.numEdges) fun wG ⟨hwp, hwc, hwvals⟩ => ?_).mono_budget (by omega)
    have hedge : edgeCost G (fun t => [wG t]) = G.numEdges := by
      unfold edgeCost; simp [G.sum_titleDeg]
    refine ((readEdges_spec W G (fun t => [wG t])
      (fun t => List.pairwise_singleton _ _)).map fun ow how => ?_).mono_budget
      (le_of_eq hedge)
    refine ⟨hwv, hpref, hρ, fun i => le_of_not_gt fun h => ha ⟨i, h⟩, hM2.1 |> G.mem_perfectMatchings.mp,
      hqsupp, hqsum, fun i => le_of_not_gt fun h => hb ⟨i, h⟩, hwp, hwc, hwvals, fun i t hit => ?_⟩
    change ow i t = (W i).val (wG t).toSet
    rw [how i t hit, slotListSet_singleton]

end WSpecMain

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part M: The four pieces of a shortfall, and the completed layouts -/

section WMath

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

/-- The completed table of a layout: the fixed holdings and the working-slot grant. -/
def Afull (Apre : Fin k → Fin k → ℝ) (w : WRes k) : Fin k → Fin k → ℝ :=
  fun i t => Apre i t + w.ow i t

/-- The deficit prefix of row `i` at title `t`. -/
def pref (Wa : CakeSlot) (w : WRes k) (i t : Fin k) : CakeSlot := Wa.prefixAt (w.xs i t)

variable {r : Fin k} {hk : 1 ≤ k} {Wa : CakeSlot} {Apre : Fin k → Fin k → ℝ} {w : WRes k}

lemma ddM2_eq (hw : WResValid W B G M r hk Wa Apre w) {F δ ε0 : ℝ} (hN : WNum k F δ ε0)
    (hWi : ∀ i, (F - δ) * B.rawBankVal i ≤ (W i).val Wa.toSet) (i : Fin k) :
    ddOf G Apre w.wv i (w.M2 i) = G.rowMax Apre i - Apre i (w.M2 i) := by
  refine ddOf_eq_of_lt G Apre w.wv (hw.M2_perf i) ?_
  have h1 := hw.dd_le i
  have h2 := hWi i
  have h3 := hN.clip
  have hrb := B.hRawPos i
  rw [hw.wv_eq i]
  have : τm k * B.rawBankVal i < (F - δ) * B.rawBankVal i / 2 := by
    have := mul_lt_mul_of_pos_right h3 hrb
    linarith
  linarith

/-- A row's comparison is bounded by its readings of four pieces of the working slot. -/
lemma four_row (hw : WResValid W B G M r hk Wa Apre w) {F δ ε0 : ℝ} (hN : WNum k F δ ε0)
    (hWi : ∀ i, (F - δ) * B.rawBankVal i ≤ (W i).val Wa.toSet) {i t : Fin k}
    (hit : (i, t) ∈ G.edges) :
    Afull Apre w i t - Afull Apre w i (w.M2 i) ≤
      ((W i).val (w.wG t).toSet - (W i).val (pref Wa w i t).toSet) -
        ((W i).val (w.wG (w.M2 i)).toSet - (W i).val (pref Wa w i (w.M2 i)).toSet) := by
  unfold Afull pref
  have hM2 := hw.M2_perf i
  rw [hw.ow_eq i t hit, hw.ow_eq i _ hM2, hw.pref_val i t hit, hw.pref_val i _ hM2,
    ddM2_eq hw hN hWi i]
  have := ddOf_le_def G Apre w.wv hit
  linarith

/-- The reference model makes the final matching an exact favorite on the same four pieces. -/
lemma four_ref (hw : WResValid W B G M r hk Wa Apre w) {i t : Fin k} (hit : (i, t) ∈ G.edges) :
    ((W r).val (w.wG t).toSet - (W r).val (pref Wa w i t).toSet) -
      ((W r).val (w.wG (w.M2 i)).toSet - (W r).val (pref Wa w i (w.M2 i)).toSet) ≤ 0 := by
  unfold pref
  have hM2 := hw.M2_perf i
  rw [hw.wG_val, hw.wG_val, ← hw.ρ_eq i t hit, ← hw.ρ_eq i _ hM2]
  have hs := hw.q_supp.2 i t hit
  unfold Amod at hs
  unfold wTgt
  have hrb := B.hRawPos r
  have h1 : (-w.ρ i t / B.rawBankVal r + w.q t) * B.rawBankVal r ≤
      (-w.ρ i (w.M2 i) / B.rawBankVal r + w.q (w.M2 i)) * B.rawBankVal r :=
    mul_le_mul_of_nonneg_right hs hrb.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hrb.ne', div_mul_cancel₀ _ hrb.ne'] at h1
  nlinarith

lemma exists_worst (A : Fin k → Fin k → ℝ) {M' : Fin k ≃ Fin k} (hM' : G.IsPerfectMatching M')
    (u : Fin k) : ∃ t, (u, t) ∈ G.edges ∧ G.rowShortfall A M' u = A u t - A u (M' u) := by
  have hne : (G.neighbors u).Nonempty := ⟨M' u, G.mem_neighbors.mpr (hM' u)⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup' hne (fun l => A u l - A u (M' u))
  refine ⟨t, G.mem_neighbors.mp ht, ?_⟩
  simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
  exact heq

end WMath

/-! ### The completed layouts -/

section Filled

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k}

/-- The completed layout `a` as a result of the completion step. -/
noncomputable def filledOut {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool) (w : WRes k)
    (obsF : Fin k → Fin k → ℝ) : FillResult k :=
  .filled (layHold S X hk d su a w.wG) (fun i t => obsF i t + w.ow i t) w.M2

theorem filledOut_post (hk : 1 ≤ k) {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
    {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ}
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0)
    {su : Setup k} (hsu : SetupValid W B S X R held hk r d su) (a : Bool)
    {Apre : Fin k → Fin k → ℝ} {w : WRes k}
    (hw : WResValid W B G M r hk (sp7 S (jW a)) Apre w) (obsF : Fin k → Fin k → ℝ)
    (hobs : ∀ i t, (i, t) ∈ G.edges → obsF i t = (W i).val (slotListSet (fixHold S X hk d su a t)))
    (hcheck : ∀ i, G.rowShortfall (fun i t => A0 i t + (obsF i t + w.ow i t)) w.M2 i ≤
      fillTol k * (W i).val (slotListSet R)) :
    FillPost W (lastStockParams k m hm1 hmk G r d) table X R A0
      (filledOut S X hk d su a w obsF) := by
  have C := hpre.ctx
  have hS := hpre.hS
  have hRest := restFacts hS C.hbank hpre.hX hpre.hXsub hpre.hXarms
  have hXU := X_used_disj hS hpre.hXarms
  have hv := layValid hS hRest hXU hk d su a (hsu.sh_part a) (hsu.sh_cov a) hsu.base_part
    hsu.base_cov w.wG hw.wG_part hw.wG_cov
  refine ⟨hv.hold_disj, hv.cross, hv.iUnion, fun i t hit => ?_, hw.M2_perf, hcheck⟩
  have hd := hv.hold_disj t
  change SlotsDisjoint (layHold S X hk d su a w.wG t) at hd
  change obsF i t + w.ow i t = (W i).val (slotListSet (layHold S X hk d su a w.wG t))
  rw [layHold_eq] at hd ⊢
  have hdisj : Disjoint (slotListSet (fixHold S X hk d su a t)) (slotListSet [w.wG t]) := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    simp only [slotListSet, Set.mem_iUnion] at hx₁ hx₂
    obtain ⟨T₁, hT₁, hxT₁⟩ := hx₁
    obtain ⟨T₂, hT₂, hxT₂⟩ := hx₂
    have := (List.pairwise_append.mp hd).2.2 T₁ hT₁ T₂ hT₂
    exact Set.disjoint_left.mp this hxT₁ hxT₂
  rw [slotListSet_append, (W i).val_union_disjoint hdisj (measurableSet_slotListSet _),
    hobs i t hit, hw.ow_eq i t hit, slotListSet_singleton]

end Filled

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part N: Values of block layouts title by title -/

section BlockVal

variable {k : ℕ}

lemma disjoint_of_append_disj {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) :
    Disjoint (slotListSet L₁) (slotListSet L₂) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  simp only [slotListSet, Set.mem_iUnion] at hx₁ hx₂
  obtain ⟨T₁, hT₁, hxT₁⟩ := hx₁
  obtain ⟨T₂, hT₂, hxT₂⟩ := hx₂
  exact Set.disjoint_left.mp ((List.pairwise_append.mp h).2.2 T₁ hT₁ T₂ hT₂) hxT₁ hxT₂

lemma val_append_disj (v : CakeValuation) {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) :
    v.val (slotListSet (L₁ ++ L₂)) = v.val (slotListSet L₁) + v.val (slotListSet L₂) := by
  rw [slotListSet_append, v.val_union_disjoint (disjoint_of_append_disj h)
    (measurableSet_slotListSet _)]

lemma holdOf_ents_append_disj {es₁ es₂ : List (Ent k)} (h : SlotsDisjoint (slotsOf (es₁ ++ es₂)))
    (t : Fin k) : SlotsDisjoint (holdOf es₁ t ++ holdOf es₂ t) := by
  rw [← holdOf_append]; exact slotsDisjoint_holdOf h t

lemma val_holdOf_append (v : CakeValuation) {es₁ es₂ : List (Ent k)}
    (h : SlotsDisjoint (slotsOf (es₁ ++ es₂))) (t : Fin k) :
    v.val (slotListSet (holdOf (es₁ ++ es₂) t)) =
      v.val (slotListSet (holdOf es₁ t)) + v.val (slotListSet (holdOf es₂ t)) := by
  rw [holdOf_append, val_append_disj v (holdOf_ents_append_disj h t)]

lemma val_holdOf_entsAt (v : CakeValuation) (o : Fin k) (L : List CakeSlot) (t : Fin k) :
    v.val (slotListSet (holdOf (entsAt o L) t)) = if o = t then v.val (slotListSet L) else 0 := by
  rw [holdOf_entsAt]; split_ifs <;> simp

lemma val_holdOf_grid (v : CakeValuation) (σ : Fin k ≃ Fin k) (g : Fin k → CakeSlot) (t : Fin k) :
    v.val (slotListSet (holdOf (gridEnts σ g) t)) = v.val (g (σ.symm t)).toSet := by
  rw [holdOf_gridEnts, slotListSet_singleton]

lemma sum_map_filter_ite {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ∀ L : List α, ((L.filter fun x => decide (p x)).map f).sum =
      (L.map fun x => if p x then f x else 0).sum
  | [] => rfl
  | x :: L => by
      rw [List.filter_cons]
      by_cases hx : p x
      · simp [hx, sum_map_filter_ite p f L]
      · simp [hx, sum_map_filter_ite p f L]

/-- The value of a title's holding as a sum over the owned slots. -/
lemma val_holdOf_sum (v : CakeValuation) {es : List (Ent k)} (h : SlotsDisjoint (slotsOf es))
    (t : Fin k) :
    v.val (slotListSet (holdOf es t)) =
      (es.map fun e => if e.own = t then v.val e.slot.toSet else 0).sum := by
  rw [val_slotListSet_eq_sum v _ (slotsDisjoint_holdOf h t)]
  unfold holdOf
  rw [List.map_map]
  exact sum_map_filter_ite (fun e : Ent k => e.own = t) _ es

lemma sum_map_flatMap' {α β : Type*} (f : α → List β) (g : β → ℝ) :
    ∀ (L : List α), ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum
  | [] => by simp
  | x :: L => by
      rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap' f g L]
      simp

lemma val_holdOf_bkEnts {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (v : CakeValuation) (hbk : SlotsDisjoint (bkList S)) (own : Fin k → Fin 2 → Fin k)
    (t : Fin k) :
    v.val (slotListSet (holdOf (bkEnts S own) t)) =
      ∑ t' : Fin k, ((if own t' 0 = t then v.val (S.homeBackup (t', 0)).toSet else 0) +
        (if own t' 1 = t then v.val (S.homeBackup (t', 1)).toSet else 0)) := by
  have h : SlotsDisjoint (slotsOf (bkEnts S own)) := by rw [slotsOf_bkEnts]; exact hbk
  rw [val_holdOf_sum v h t]
  unfold bkEnts
  rw [sum_map_flatMap', Fin.sum_univ_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The values of a list of blocks add up title by title. -/
lemma val_holdOf_ents_cons (v : CakeValuation) (b : HKey × List (Ent k))
    (bs : List (HKey × List (Ent k))) (h : SlotsDisjoint (slotsOf (ents (b :: bs)))) (t : Fin k) :
    v.val (slotListSet (holdOf (ents (b :: bs)) t)) =
      v.val (slotListSet (holdOf b.2 t)) + v.val (slotListSet (holdOf (ents bs) t)) := by
  rw [ents_cons] at h ⊢
  exact val_holdOf_append v h t

lemma slotsDisjoint_ents_tail {b : HKey × List (Ent k)} {bs : List (HKey × List (Ent k))}
    (h : SlotsDisjoint (slotsOf (ents (b :: bs)))) : SlotsDisjoint (slotsOf (ents bs)) := by
  rw [ents_cons, slotsOf_append] at h
  exact (List.pairwise_append.mp h).2.1

end BlockVal

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part O: Numeric facts of the anchor stage -/

lemma δ_le (k : ℕ) : lastDelta k = ypow k 8300 := lastDelta_eq_ypow k

section ANum

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma ypow_mul_le_of_le' {a b : ℕ} (hab : a ≤ b) : ypow k b ≤ ypow k a := ypow_anti hk hab

lemma gap_le_small (n a : ℕ) (hn : (n : ℝ) ≤ 1000 * k) (ha : a + 1 ≤ 19000) :
    gapThr k * n ≤ ypow k a := by
  rw [gapThr_eq]
  have h1 : ypow k 19000 ≤ ypow k (a + 1) := ypow_anti hk ha
  have h2 : (k : ℝ) * ypow k (a + 1) = ypow k a / 1000 := k_mul_ypow_succ hk a
  have h3 := ypow_pos hk 19000
  have h4 := ypow_pos hk (a + 1)
  have hk0 := kR_pos hk
  calc ypow k 19000 * n ≤ ypow k (a + 1) * (1000 * k) := by
        apply mul_le_mul h1 hn (by positivity) h4.le
    _ = 1000 * (k * ypow k (a + 1)) := by ring
    _ = ypow k a := by rw [h2]; ring

lemma Fδ_ge : ypow k 3 / 2 ≤ ypow k 3 - lastDelta k := by
  rw [δ_le]
  have := ypow_anti hk (show 4 ≤ 8300 by norm_num)
  have h4 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
  have := ypow_pos hk 3
  linarith

lemma κA_pos : 0 < κA k := ypow_pos hk 100

lemma κA_inv_σx : (κA k)⁻¹ * σx k = ypow k 6 := by
  unfold κA σx
  have h : ypow k 106 = ypow k 100 * ypow k 6 := by rw [← ypow_add]
  rw [h, ← mul_assoc, inv_mul_cancel₀ (ypow_pos hk 100).ne', one_mul]

lemma ypow6_le_F100 : ypow k 6 ≤ ypow k 3 / (100 * k) := by
  have hk0 := kR_pos hk
  rw [le_div_iff₀ (by positivity)]
  have h1 : (k : ℝ) * ypow k 4 = ypow k 3 / 1000 := k_mul_ypow_succ hk 3
  have h2 : ypow k 6 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have := ypow_pos hk 6
  nlinarith

end ANum

/-! ## Part P: The anchor stage -/

section AnchorDefs

variable {k : ℕ}

/-- Every buyer reads one slot. -/
noncomputable def readAll1 (S : CakeSlot) : RWTree k (Fin k → ℝ) :=
  runFin k fun i => (readList i [S]).map List.sum

lemma readAll1_spec (W : Fin k → CakeValuation) (S : CakeSlot) :
    RWTree.Spec W (fun v => ∀ i, v i = (W i).val S.toSet) k (readAll1 S) := by
  have h := spec_runFin (V := W) k (fun i v => v = (W i).val S.toSet) (fun _ => 1)
    (fun i => (readList i [S]).map List.sum) fun i => by
      have := readList_sum_spec W i [S] (List.pairwise_singleton _ _)
      simpa using this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-- A maximizer of a function on `Fin k`. -/
noncomputable def argmaxF (hk : 1 ≤ k) (f : Fin k → ℝ) : Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ f ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

lemma argmaxF_spec (hk : 1 ≤ k) (f : Fin k → ℝ) (j : Fin k) : f j ≤ f (argmaxF hk f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ _)

/-- A minimizer of a function on `Fin k`. -/
noncomputable def argminF (hk : 1 ≤ k) (f : Fin k → ℝ) : Fin k :=
  Classical.choose (Finset.exists_min_image Finset.univ f ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

lemma argminF_spec (hk : 1 ≤ k) (f : Fin k → ℝ) (j : Fin k) : f (argminF hk f) ≤ f j :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ f
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ _)

open Classical in
/-- A worst rival of row `u`. -/
noncomputable def worstT (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ)
    (M' : Fin k ≃ Fin k) (u : Fin k) : Fin k :=
  if h : ∃ t, (u, t) ∈ G.edges ∧ G.rowShortfall A M' u = A u t - A u (M' u) then
    Classical.choose h else u

lemma worstT_spec (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ)
    {M' : Fin k ≃ Fin k} (hM' : G.IsPerfectMatching M') (u : Fin k) :
    (u, worstT G A M' u) ∈ G.edges ∧
      G.rowShortfall A M' u = A u (worstT G A M' u) - A u (M' u) := by
  classical
  have h := exists_worst A hM' u
  unfold worstT; rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The table before the working slot in layout `a`. -/
def ApreOf (A0 : Fin k → Fin k → ℝ) (obsF : Bool → Fin k → Fin k → ℝ) (a : Bool) :
    Fin k → Fin k → ℝ := fun i t => A0 i t + obsF a i t

/-- The shortfall of row `i` in the completed layout `a`. -/
noncomputable def svOf (G : BipOpenGraph (Fin k) (Fin k)) (A0 : Fin k → Fin k → ℝ)
    (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k) (a : Bool) (i : Fin k) : ℝ :=
  G.rowShortfall (Afull (ApreOf A0 obsF a) (w a)) (w a).M2 i

/-- Index of the comparison spare of layout `a`. -/
def jSp (a : Bool) : Fin 7 := if a then 2 else 3

/-- The four pieces of a row's comparison with its worst rival in layout `a`. -/
noncomputable def fourPieces {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (G : BipOpenGraph (Fin k) (Fin k)) (A0 : Fin k → Fin k → ℝ) (obsF : Bool → Fin k → Fin k → ℝ)
    (w : Bool → WRes k) (a : Bool) (i : Fin k) : List CakeSlot :=
  let t := worstT G (Afull (ApreOf A0 obsF a) (w a)) (w a).M2 i
  [(w a).wG t, pref (sp7 S (jW a)) (w a) i t, (w a).wG ((w a).M2 i),
    pref (sp7 S (jW a)) (w a) i ((w a).M2 i)]

open Classical in
/-- **The anchor stage.** An excessive shortfall or signal is a discrepant slot. Otherwise every
buyer marks on the anchor host her shortfall scaled by `K_tax`, the latest mark's buyer supplies a
signed pair of equal reference value on two intact hosts, every buyer reads the pair and marks her
scaled signal, and the anchor ends at the latest of all marks. The continuation receives the source
layout, the attaining buyer, the pair and its readings, and the anchor with its readings. -/
noncomputable def anchorTree (hk : 1 ≤ k) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (r : Fin k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (A0 : Fin k → Fin k → ℝ) (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k)
    (cont : Bool → Fin k → CakeSlot → CakeSlot → (Fin k → ℝ) → (Fin k → ℝ) → ℝ →
      (Fin k → ℝ) → RWTree k (UnitLastOutcome k)) : RWTree k (UnitLastOutcome k) :=
  let sv := svOf G A0 obsF w
  let H := sp7 S jH
  if hx : ∃ ai : Bool × Fin k, σx k * B.rawBankVal ai.2 < sv ai.1 ai.2 then
    discExit B table G M r (Classical.choose hx).2
      (fourPieces S G A0 obsF w (Classical.choose hx).1 (Classical.choose hx).2)
  else
    (readAll1 H).bind fun hv =>
    (runFin k fun i => B.markNormTarget i H (hv i / B.rawBankVal i)
      ((κA k)⁻¹ * max (sv true i) (sv false i) / B.rawBankVal i)).bind fun p =>
    let u := argmaxF hk p
    let as := decide (sv false u ≤ sv true u)
    let t := worstT G (Afull (ApreOf A0 obsF as) (w as)) (w as).M2 u
    let Wa := sp7 S (jW as)
    (extractSlotShortfallPair B r u Wa (sp7 S (jSp as))
      [(w as).wG ((w as).M2 u), pref Wa (w as) u t]
      [(w as).wG t, pref Wa (w as) u ((w as).M2 u)]).bind fun res =>
    (readAll1 res.1).bind fun zx => (readAll1 res.2.1).bind fun zy =>
    if hz : ∃ i, σx k * B.rawBankVal i < |zx i - zy i| then
      discExit B table G M r (Classical.choose hz) [res.1, res.2.1]
    else
      (runFin k fun i => B.markNormTarget i H (hv i / B.rawBankVal i)
        ((κA k)⁻¹ * |zx i - zy i| / B.rawBankVal i)).bind fun p' =>
      let i' := argmaxF hk p'
      let v := if p u < p' i' then i' else u
      let pm := max (p u) (p' i')
      (readAll1 (H.prefixAt pm)).bind fun Rv =>
      cont as v res.1 res.2.1 zx zy pm Rv

end AnchorDefs

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part Q: The anchor stage is valid -/

lemma wnum (k : ℕ) (hk : 1 ≤ k) : WNum k (stockSlotValF k) (lastDelta k) (ypow k 34) := by
  have hy := fun a => ypow_pos hk a
  rw [F_eq]
  have g20 : gapThr k ≤ ypow k 20 / 1000 := by
    rw [gapThr_eq]
    have := ypow_anti hk (show 21 ≤ 19000 by norm_num)
    have := ypow_succ_le hk 20
    linarith
  have h20 := hy 20
  have h30 := hy 30
  have h28 := hy 28
  refine ⟨?_, ?_, ?_, ?_, h30⟩
  · unfold τw
    have h1 : ypow k 34 ≤ ypow k 31 := ypow_anti hk (by norm_num)
    have h2 : ypow k 31 ≤ ypow k 30 / 1000 := ypow_succ_le hk 30
    have h3 : gapThr k ≤ ypow k 30 / 1000 := by
      rw [gapThr_eq]
      have := ypow_anti hk (show 31 ≤ 19000 by norm_num)
      linarith
    linarith
  · unfold τm τw
    have h1 : (k : ℝ) * ypow k 30 ≤ ypow k 29 / 1000 := (k_mul_ypow_succ hk 29).le
    have h2 : ypow k 30 ≤ ypow k 29 / 1000 := ypow_succ_le hk 29
    have h3 : ypow k 29 ≤ ypow k 21 := ypow_anti hk (by norm_num)
    have h4 : ypow k 21 ≤ ypow k 20 / 1000 := ypow_succ_le hk 20
    have h5 : ((k : ℝ) + 1) * ypow k 30 = k * ypow k 30 + ypow k 30 := by ring
    rw [h5]
    linarith
  · unfold τw
    have h1 : (k : ℝ) * ypow k 30 ≤ ypow k 29 / 1000 := (k_mul_ypow_succ hk 29).le
    have h2 : (k : ℝ) * ypow k 29 ≤ ypow k 28 / 1000 := (k_mul_ypow_succ hk 28).le
    have h3 : ypow k 28 ≤ ypow k 3 := ypow_anti hk (by norm_num)
    have hk0 := kR_pos hk
    have h4 : (k : ℝ) * (k * ypow k 30) ≤ k * (ypow k 29 / 1000) :=
      mul_le_mul_of_nonneg_left h1 hk0.le
    have h5 : (k : ℝ) * (ypow k 29 / 1000) = (k * ypow k 29) / 1000 := by ring
    have h6 : (k : ℝ) ^ 2 * ypow k 30 = k * (k * ypow k 30) := by ring
    rw [h6]
    linarith
  · unfold τm
    have := Fδ_ge hk
    have h1 : ypow k 20 ≤ ypow k 4 := ypow_anti hk (by norm_num)
    have h2 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
    have := hy 4
    linarith

/-- What the stages before the anchor establish. -/
structure StageCtx {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (G : BipOpenGraph (Fin k) (Fin k))
    (r d : Fin k) (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (hk : 1 ≤ k)
    (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k) : Prop where
  pre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0
  hsu : SetupValid W B S X R held hk r d su
  hobs : ∀ a i t, (i, t) ∈ G.edges → obsF a i t = (W i).val (slotListSet (fixHold S X hk d su a t))
  hw : ∀ a, WResValid W B G M r hk (sp7 S (jW a)) (ApreOf A0 obsF a) (w a)
  hfail : ∀ a, ∃ i, fillTol k * su.cv i < svOf G A0 obsF w a i

/-- What the anchor stage establishes for the rebalancing. -/
structure AnchorFacts {k : ℕ} {P : StockParams (Fin k) (Fin k)} (W : Fin k → CakeValuation)
    (B : EntranceBank k (Fin k)) (G : BipOpenGraph (Fin k) (Fin k)) (r : Fin k)
    (S : PreparedStock P) (A0 : Fin k → Fin k → ℝ) (obsF : Bool → Fin k → Fin k → ℝ)
    (w : Bool → WRes k) (as : Bool) (v : Fin k) (X Y : CakeSlot) (zx zy : Fin k → ℝ) (pm : ℝ)
    (Rv : Fin k → ℝ) : Prop where
  hX : X.toSet ⊆ (sp7 S (jW as)).toSet
  hY : Y.toSet ⊆ (sp7 S (jSp as)).toSet
  hXY : Disjoint X.toSet Y.toSet
  hXYr : B.normVal W r X.toSet = B.normVal W r Y.toSet
  hzx : ∀ i, zx i = (W i).val X.toSet
  hzy : ∀ i, zy i = (W i).val Y.toSet
  hRv : ∀ i, Rv i = (W i).val ((sp7 S jH).prefixAt pm).toSet
  hsv : ∀ a i, svOf G A0 obsF w a i ≤ κA k * Rv i
  hz : ∀ i, |zx i - zy i| ≤ κA k * Rv i
  hvpos : 0 < Rv v
  hv200 : Rv v ≤ 200 * (κA k)⁻¹ * |zx v - zy v|
  hvle : Rv v ≤ ypow k 6 * B.rawBankVal v
  hsvσ : ∀ a i, svOf G A0 obsF w a i ≤ σx k * B.rawBankVal i
  hzσ : ∀ i, |zx i - zy i| ≤ σx k * B.rawBankVal i

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

section AnchorSpec

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma sp7_sub {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid B W P S) (C : InnerCtx W B P.G table M) (i : Fin 7) :
    (sp7 S i).toSet ⊆ Set.Ioc 0 1 := by
  have := spec_bank hS (Fin.castSucc i); rw [C.hbank] at this; exact this

lemma sp7_lower {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid B W P S) (C : InnerCtx W B P.G table M) (i : Fin 7) (j : Fin k) :
    (P.F - P.δ_raw) * B.rawBankVal j ≤ (W j).val (sp7 S i).toSet := by
  have h : |B.normVal W j (sp7 S i).toSet - P.F| ≤ P.δ_raw := spec_ftest hS (Fin.castSucc i) j
  have h1 := (abs_le.mp h).1
  rw [← C.raw_mul_normVal j]
  exact mul_le_mul_of_nonneg_right (by linarith) (B.hRawPos j).le

lemma normVal_eq' (C : InnerCtx W B G table M) (i : Fin k) (T : Set ℝ) :
    B.normVal W i T = (W i).val T / B.rawBankVal i := by
  unfold EntranceBank.normVal; rw [C.hidx]

/-- The shortfall of a row is bounded by the discrepancies of its four pieces. -/
lemma four_norm (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (a : Bool) (i : Fin k) :
    svOf G A0 obsF w a i / B.rawBankVal i ≤
      ((fourPieces S G A0 obsF w a i).map fun T =>
        |B.normVal W i T.toSet - B.normVal W r T.toSet|).sum := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hw := hc.hw a
  obtain ⟨hte, hteq⟩ := worstT_spec G (Afull (ApreOf A0 obsF a) (w a)) hw.M2_perf i
  set t := worstT G (Afull (ApreOf A0 obsF a) (w a)) (w a).M2 i
  have hrow := four_row hw (wnum k hk) (fun j => sp7_lower hS C (jW a) j) hte
  have href := four_ref hw hte
  unfold fourPieces
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold svOf
  rw [hteq]
  simp only [normVal_eq' C]
  have hri := B.hRawPos i
  have hrr := B.hRawPos r
  set Wi := fun T : CakeSlot => (W i).val T.toSet
  set Wr := fun T : CakeSlot => (W r).val T.toSet
  set p1 := (w a).wG t
  set p2 := pref (sp7 S (jW a)) (w a) i t
  set p3 := (w a).wG ((w a).M2 i)
  set p4 := pref (sp7 S (jW a)) (w a) i ((w a).M2 i)
  have e : ∀ T : CakeSlot, |(W i).val T.toSet / B.rawBankVal i - (W r).val T.toSet / B.rawBankVal r| ≥
      (W i).val T.toSet / B.rawBankVal i - (W r).val T.toSet / B.rawBankVal r ∧
      |(W i).val T.toSet / B.rawBankVal i - (W r).val T.toSet / B.rawBankVal r| ≥
      -((W i).val T.toSet / B.rawBankVal i - (W r).val T.toSet / B.rawBankVal r) :=
    fun T => ⟨le_abs_self _, neg_le_abs _⟩
  have hdiv : (Afull (ApreOf A0 obsF a) (w a) i t -
      Afull (ApreOf A0 obsF a) (w a) i ((w a).M2 i)) / B.rawBankVal i ≤
      ((W i).val p1.toSet - (W i).val p2.toSet - ((W i).val p3.toSet - (W i).val p4.toSet)) /
        B.rawBankVal i := div_le_div_of_nonneg_right hrow hri.le
  have hdivr : ((W r).val p1.toSet - (W r).val p2.toSet - ((W r).val p3.toSet -
      (W r).val p4.toSet)) / B.rawBankVal r ≤ 0 := div_nonpos_of_nonpos_of_nonneg href hrr.le
  have hexp : ((W i).val p1.toSet - (W i).val p2.toSet - ((W i).val p3.toSet -
      (W i).val p4.toSet)) / B.rawBankVal i =
      (W i).val p1.toSet / B.rawBankVal i - (W i).val p2.toSet / B.rawBankVal i -
        (W i).val p3.toSet / B.rawBankVal i + (W i).val p4.toSet / B.rawBankVal i := by ring
  have hexpr : ((W r).val p1.toSet - (W r).val p2.toSet - ((W r).val p3.toSet -
      (W r).val p4.toSet)) / B.rawBankVal r =
      (W r).val p1.toSet / B.rawBankVal r - (W r).val p2.toSet / B.rawBankVal r -
        (W r).val p3.toSet / B.rawBankVal r + (W r).val p4.toSet / B.rawBankVal r := by ring
  have e1 := (e p1).1
  have e2 := (e p2).2
  have e3 := (e p3).2
  have e4 := (e p4).1
  linarith

lemma pieces_sub (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (a : Bool) (i : Fin k) : ∀ T ∈ fourPieces S G A0 obsF w a i, T.toSet ⊆ Set.Ioc 0 1 := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hw := hc.hw a
  have hWa := sp7_sub hS C (jW a)
  intro T hT
  unfold fourPieces at hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact (hw.wG_part.subset_shell _).trans hWa
  · exact ((sp7 S (jW a)).prefixAt_subset _).trans hWa
  · exact (hw.wG_part.subset_shell _).trans hWa
  · exact ((sp7 S (jW a)).prefixAt_subset _).trans hWa

end AnchorSpec

section AnchorSpec2

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma svOf_nonneg (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (a : Bool) (i : Fin k) : 0 ≤ svOf G A0 obsF w a i :=
  BipOpenGraph.rowShortfall_nonneg_of_mem _ ((hc.hw a).M2_perf i)

/-- The query budget of the anchor stage. -/
def anchorBudget (k Bc : ℕ) : ℕ := 13 * k + 170 + Bc

lemma mark_fits (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (i : Fin k) {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ σx k * B.rawBankVal i) :
    (κA k)⁻¹ * x / B.rawBankVal i ≤ B.normVal W i (sp7 S jH).toSet := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hri := B.hRawPos i
  have h1 : (κA k)⁻¹ * x / B.rawBankVal i ≤ ypow k 6 := by
    rw [div_le_iff₀ hri, ← κA_inv_σx hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (κA_pos hk).le)
  have h2 : |B.normVal W i (sp7 S jH).toSet - stockSlotValF k| ≤ lastDelta k :=
    spec_ftest hS (Fin.castSucc jH) i
  have h3 := (abs_le.mp h2).1
  have h4 := Fδ_ge hk
  have h5 : ypow k 6 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have h6 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
  rw [F_eq] at h3
  have := ypow_pos hk 3
  linarith

theorem anchorTree_spec (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (mm Bc : ℕ)
    (cont : Bool → Fin k → CakeSlot → CakeSlot → (Fin k → ℝ) → (Fin k → ℝ) → ℝ →
      (Fin k → ℝ) → RWTree k (UnitLastOutcome k))
    (hcont : ∀ as v X' Y zx zy pm Rv,
      AnchorFacts W B G r S A0 obsF w as v X' Y zx zy pm Rv →
        RWTree.Spec W (ExitPost W G table mm) Bc (cont as v X' Y zx zy pm Rv)) :
    RWTree.Spec W (ExitPost W G table mm) (anchorBudget k Bc)
      (anchorTree hk B table G M r S A0 obsF w cont) := by
  classical
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hrb := B.hRawPos
  have hgap0 := gapThr_pos hk
  have hσ4 : gapThr k * 4 ≤ σx k := by
    have h := gap_le_small hk 4 106 (by have := oneR_le_k hk; push_cast; linarith) (by norm_num)
    unfold σx; push_cast at h; exact h
  have hσ2 : gapThr k * 2 ≤ σx k := by linarith
  unfold anchorTree
  dsimp only
  by_cases hx : ∃ ai : Bool × Fin k, σx k * B.rawBankVal ai.2 < svOf G A0 obsF w ai.1 ai.2
  · rw [dite_eq_left hx]
    have hai := Classical.choose_spec hx
    set a := (Classical.choose hx).1
    set i := (Classical.choose hx).2
    have hlen : (fourPieces S G A0 obsF w a i).length = 4 := by simp [fourPieces]
    have hc4 : gapThr k * ((fourPieces S G A0 obsF w a i).length : ℝ) ≤ σx k := by
      rw [hlen]; push_cast; exact hσ4
    refine (discExit_spec C mm r i _ (pieces_sub hc a i) hc4 ?_).mono_budget
      (by rw [hlen]; unfold anchorBudget; omega)
    have h1 := four_norm hc a i
    have h2 : σx k < svOf G A0 obsF w a i / B.rawBankVal i := by
      rw [lt_div_iff₀ (hrb i)]; exact hai
    exact h2.trans_le h1
  rw [dite_eq_right hx]
  have hsvσ : ∀ a i, svOf G A0 obsF w a i ≤ σx k * B.rawBankVal i :=
    fun a i => le_of_not_gt fun h => hx ⟨(a, i), h⟩
  have hsv0 := svOf_nonneg hc
  have hHsub := sp7_sub hS C jH
  have hκ0 := κA_pos hk
  have hκi : 0 ≤ (κA k)⁻¹ := inv_nonneg.mpr hκ0.le
  refine ((readAll1_spec W (sp7 S jH)).bind (q₂ := 12 * k + 170 + Bc) fun hv hhv => ?_).mono_budget
    (by unfold anchorBudget; omega)
  -- the shortfall marks
  have hmarks := spec_runFin (V := W) k
    (fun i x => B.MarkPost W i (sp7 S jH)
      ((κA k)⁻¹ * max (svOf G A0 obsF w true i) (svOf G A0 obsF w false i) / B.rawBankVal i) x)
    (fun _ => 1) (fun i => B.markNormTarget i (sp7 S jH) (hv i / B.rawBankVal i)
      ((κA k)⁻¹ * max (svOf G A0 obsF w true i) (svOf G A0 obsF w false i) / B.rawBankVal i))
    fun i => by
      refine B.spec_markNormTarget W i (sp7 S jH) (valS := hv i / B.rawBankVal i) ?_ ?_ ?_
      · rw [hhv i, normVal_eq' C]
      · exact div_nonneg (mul_nonneg hκi (le_max_of_le_left (hsv0 true i))) (hrb i).le
      · rw [hhv i, ← normVal_eq' C]
        exact mark_fits hc i (le_max_of_le_left (hsv0 true i)) (max_le (hsvσ true i) (hsvσ false i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hmarks
  refine (hmarks.bind (q₂ := 11 * k + 170 + Bc) fun p hp => ?_).mono_budget (by omega)
  set u := argmaxF hk p
  have hpu : ∀ j, p j ≤ p u := fun j => argmaxF_spec hk p j
  set as := decide (svOf G A0 obsF w false u ≤ svOf G A0 obsF w true u)
  have hsvas : svOf G A0 obsF w as u =
      max (svOf G A0 obsF w true u) (svOf G A0 obsF w false u) := by
    by_cases h : svOf G A0 obsF w false u ≤ svOf G A0 obsF w true u
    · have : as = true := decide_eq_true h
      rw [this, max_eq_left h]
    · have : as = false := decide_eq_false h
      rw [this, max_eq_right (le_of_not_ge h)]
  -- the latest mark is positive
  have hpos_u : 0 < svOf G A0 obsF w as u := by
    obtain ⟨i₁, hi₁⟩ := hc.hfail true
    have hcv : 0 ≤ su.cv i₁ := by rw [hc.hsu.cv_eq]; exact (W i₁).val_nonneg _
    have hft := fillTol_pos hk
    have hs1 : 0 < svOf G A0 obsF w true i₁ := lt_of_le_of_lt (by positivity) hi₁
    have ht1 : 0 < (κA k)⁻¹ * max (svOf G A0 obsF w true i₁) (svOf G A0 obsF w false i₁) /
        B.rawBankVal i₁ := by
      have : 0 < max (svOf G A0 obsF w true i₁) (svOf G A0 obsF w false i₁) :=
        lt_of_lt_of_le hs1 (le_max_left _ _)
      have := hrb i₁
      positivity
    have hlt1 := (hp i₁).2.2.2.2 ht1
    by_contra hneg
    have hzero : (κA k)⁻¹ * max (svOf G A0 obsF w true u) (svOf G A0 obsF w false u) /
        B.rawBankVal u = 0 := by
      rw [← hsvas, le_antisymm (le_of_not_gt hneg) (hsv0 as u)]; simp
    have hpu0 := (hp u).2.2.2.1 hzero
    have := hpu i₁
    linarith
  set t := worstT G (Afull (ApreOf A0 obsF as) (w as)) (w as).M2 u
  obtain ⟨hte, hteq⟩ := worstT_spec G (Afull (ApreOf A0 obsF as) (w as)) (hc.hw as).M2_perf u
  have hrow := four_row (hc.hw as) (wnum k hk) (fun j => sp7_lower hS C (jW as) j) hte
  have href := four_ref (hc.hw as) hte
  set Wa := sp7 S (jW as)
  have hWa := sp7_sub hS C (jW as)
  have hw := hc.hw as
  -- the signed pair
  have hdisjWS : Disjoint Wa.toSet (sp7 S (jSp as)).toSet := by
    refine spec_disj hS ?_
    cases as <;> decide
  have hsubL : ∀ T ∈ [(w as).wG ((w as).M2 u), pref Wa (w as) u t], T.toSet ⊆ Wa.toSet := by
    intro T hT
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
    rcases hT with rfl | rfl
    · exact hw.wG_part.subset_shell _
    · exact Wa.prefixAt_subset _
  have hsubR : ∀ T ∈ [(w as).wG t, pref Wa (w as) u ((w as).M2 u)], T.toSet ⊆ Wa.toSet := by
    intro T hT
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
    rcases hT with rfl | rfl
    · exact hw.wG_part.subset_shell _
    · exact Wa.prefixAt_subset _
  have hμ : ([(w as).wG t, pref Wa (w as) u ((w as).M2 u)].map fun T =>
      B.normVal W r T.toSet).sum ≤ ([(w as).wG ((w as).M2 u), pref Wa (w as) u t].map fun T =>
      B.normVal W r T.toSet).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, normVal_eq' C]
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right (hrb r)]
    linarith
  have hgap : svOf G A0 obsF w as u / B.rawBankVal u ≤
      ([(w as).wG t, pref Wa (w as) u ((w as).M2 u)].map fun T => B.normVal W u T.toSet).sum -
      ([(w as).wG ((w as).M2 u), pref Wa (w as) u t].map fun T => B.normVal W u T.toSet).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, normVal_eq' C]
    rw [← add_div, ← add_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (hrb u).le
    unfold svOf; rw [hteq]
    linarith
  have hext := extractSlotShortfallPair_spec W B r u Wa (sp7 S (jSp as))
    [(w as).wG ((w as).M2 u), pref Wa (w as) u t] [(w as).wG t, pref Wa (w as) u ((w as).M2 u)]
    hdisjWS (spec_ref hS _) (spec_ref hS _) hsubL hsubR (by simp) hμ
    (div_pos hpos_u (hrb u)) hgap
  refine (hext.bind (q₂ := 11 * k + 15 + Bc) fun res hres => ?_).mono_budget (by omega)
  obtain ⟨hX, hY, hXY, hXYr, hzu, hzgap⟩ := hres
  refine ((readAll1_spec W res.1).bind (q₂ := 10 * k + 15 + Bc) fun zx hzx => ?_).mono_budget
    (by omega)
  refine ((readAll1_spec W res.2.1).bind (q₂ := 9 * k + 15 + Bc) fun zy hzy => ?_).mono_budget
    (by omega)
  have hXsub : res.1.toSet ⊆ Set.Ioc 0 1 := hX.trans hWa
  have hYsub : res.2.1.toSet ⊆ Set.Ioc 0 1 := hY.trans (sp7_sub hS C (jSp as))
  by_cases hz : ∃ i, σx k * B.rawBankVal i < |zx i - zy i|
  · rw [dite_eq_left hz]
    have hzi := Classical.choose_spec hz
    set i := Classical.choose hz
    refine (discExit_spec C mm r i [res.1, res.2.1] (fun T hT => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
        rcases hT with rfl | rfl
        · exact hXsub
        · exact hYsub) (c := σx k) (by simpa using hσ2) ?_).mono_budget
      (by simp only [List.length_cons, List.length_nil]; omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : σx k < |zx i - zy i| / B.rawBankVal i := by rw [lt_div_iff₀ (hrb i)]; exact hzi
    have h2 : |zx i - zy i| / B.rawBankVal i =
        |(B.normVal W i res.1.toSet - B.normVal W r res.1.toSet) -
          (B.normVal W i res.2.1.toSet - B.normVal W r res.2.1.toSet)| := by
      have e : (B.normVal W i res.1.toSet - B.normVal W r res.1.toSet) -
          (B.normVal W i res.2.1.toSet - B.normVal W r res.2.1.toSet) =
          (zx i - zy i) / B.rawBankVal i := by
        rw [hXYr, hzx i, hzy i, normVal_eq' C i, normVal_eq' C i]; ring
      rw [e, abs_div, abs_of_pos (hrb i)]
    rw [h2] at h1
    exact h1.trans_le (abs_sub _ _)
  rw [dite_eq_right hz]
  have hzσ : ∀ i, |zx i - zy i| ≤ σx k * B.rawBankVal i := fun i => le_of_not_gt fun h => hz ⟨i, h⟩
  have hmarks' := spec_runFin (V := W) k
    (fun i x => B.MarkPost W i (sp7 S jH) ((κA k)⁻¹ * |zx i - zy i| / B.rawBankVal i) x)
    (fun _ => 1) (fun i => B.markNormTarget i (sp7 S jH) (hv i / B.rawBankVal i)
      ((κA k)⁻¹ * |zx i - zy i| / B.rawBankVal i))
    fun i => by
      refine B.spec_markNormTarget W i (sp7 S jH) (valS := hv i / B.rawBankVal i) ?_ ?_ ?_
      · rw [hhv i, normVal_eq' C]
      · exact div_nonneg (mul_nonneg hκi (abs_nonneg _)) (hrb i).le
      · rw [hhv i, ← normVal_eq' C]
        exact mark_fits hc i (abs_nonneg _) (hzσ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    at hmarks'
  refine (hmarks'.bind (q₂ := k + Bc) fun p' hp' => ?_).mono_budget (by omega)
  set i' := argmaxF hk p'
  have hpi' : ∀ j, p' j ≤ p' i' := fun j => argmaxF_spec hk p' j
  refine ((readAll1_spec W ((sp7 S jH).prefixAt (max (p u) (p' i')))).bind (q₂ := Bc)
    fun Rv hRv => ?_).mono_budget le_rfl
  set pm := max (p u) (p' i')
  -- every mark lies below the anchor's end
  have hRge : ∀ i {x : ℝ}, x ≤ pm → (W i).val ((sp7 S jH).prefixAt x).toSet ≤ Rv i := by
    intro i x hx
    rw [hRv i]; exact (W i).val_mono ((sp7 S jH).prefixAt_mono hx)
  have hval : ∀ i {x t : ℝ}, B.MarkPost W i (sp7 S jH) t x →
      (W i).val ((sp7 S jH).prefixAt x).toSet = t * B.rawBankVal i :=
    fun i x t h => val_of_normVal C i _ h.2.2.1
  have hsvR : ∀ i, max (svOf G A0 obsF w true i) (svOf G A0 obsF w false i) ≤ κA k * Rv i := by
    intro i
    have h1 := hRge i ((hpu i).trans (le_max_left _ _))
    rw [hval i (hp i), div_mul_cancel₀ _ (hrb i).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at h2
  have hzR : ∀ i, |zx i - zy i| ≤ κA k * Rv i := by
    intro i
    have h1 := hRge i ((hpi' i).trans (le_max_right _ _))
    rw [hval i (hp' i), div_mul_cancel₀ _ (hrb i).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at h2
  have h6 : ∀ i, (κA k)⁻¹ * (σx k * B.rawBankVal i) = ypow k 6 * B.rawBankVal i := by
    intro i; rw [← mul_assoc, κA_inv_σx hk]
  have hsvAll : ∀ a i, svOf G A0 obsF w a i ≤ κA k * Rv i := by
    intro a i
    refine le_trans ?_ (hsvR i)
    cases a
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine hcont as (if p u < p' i' then i' else u) res.1 res.2.1 zx zy pm Rv
    ⟨hX, hY, hXY, hXYr, hzx, hzy, hRv, hsvAll, hzR, ?_, ?_, ?_, hsvσ, hzσ⟩
  all_goals by_cases hlt : p u < p' i'
  · -- the extending mark attains the anchor
    rw [ite_eq_left hlt]
    have hpm : pm = p' i' := max_eq_right hlt.le
    have hge : (sp7 S jH).leftEnd < p' i' := lt_of_le_of_lt (hp u).1 hlt
    rw [hRv i', show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p' i') by rw [hpm], hval i' (hp' i'),
      div_mul_cancel₀ _ (hrb i').ne']
    by_contra hneg
    have hz0 : (κA k)⁻¹ * |zx i' - zy i'| / B.rawBankVal i' = 0 := by
      have : (κA k)⁻¹ * |zx i' - zy i'| ≤ 0 := le_of_not_gt hneg
      have h0 : 0 ≤ (κA k)⁻¹ * |zx i' - zy i'| := mul_nonneg hκi (abs_nonneg _)
      rw [le_antisymm this h0, zero_div]
    have := (hp' i').2.2.2.1 hz0
    linarith
  · rw [ite_eq_right hlt]
    have hpm : pm = p u := max_eq_left (le_of_not_gt hlt)
    rw [hRv u, show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p u) by rw [hpm], hval u (hp u),
      div_mul_cancel₀ _ (hrb u).ne', ← hsvas]
    exact mul_pos (inv_pos.mpr hκ0) hpos_u
  · rw [ite_eq_left hlt]
    have hpm : pm = p' i' := max_eq_right hlt.le
    rw [hRv i', show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p' i') by rw [hpm],
      hval i' (hp' i'), div_mul_cancel₀ _ (hrb i').ne']
    have := abs_nonneg (zx i' - zy i')
    nlinarith
  · rw [ite_eq_right hlt]
    have hpm : pm = p u := max_eq_left (le_of_not_gt hlt)
    rw [hRv u, show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p u) by rw [hpm], hval u (hp u),
      div_mul_cancel₀ _ (hrb u).ne', ← hsvas]
    have h1 : svOf G A0 obsF w as u ≤ 200 * |zx u - zy u| := by
      have h3 : |res.2.2| = |zx u - zy u| / B.rawBankVal u := by
        rw [hzu, normVal_eq' C, normVal_eq' C, ← sub_div, abs_div, abs_of_pos (hrb u), hzx u,
          hzy u]
      have h2 := hzgap
      rw [h3, div_div, div_le_div_iff₀ (by have := hrb u; positivity) (hrb u)] at h2
      have := hrb u
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 hκi
    linarith
  · rw [ite_eq_left hlt]
    have hpm : pm = p' i' := max_eq_right hlt.le
    rw [hRv i', show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p' i') by rw [hpm],
      hval i' (hp' i'), div_mul_cancel₀ _ (hrb i').ne', ← h6 i']
    exact mul_le_mul_of_nonneg_left (hzσ i') hκi
  · rw [ite_eq_right hlt]
    have hpm : pm = p u := max_eq_left (le_of_not_gt hlt)
    rw [hRv u, show (sp7 S jH).prefixAt pm = (sp7 S jH).prefixAt (p u) by rw [hpm], hval u (hp u),
      div_mul_cancel₀ _ (hrb u).ne', ← h6 u]
    exact mul_le_mul_of_nonneg_left (max_le (hsvσ true u) (hsvσ false u)) hκi

end AnchorSpec2

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part R: The rebalancing (Lemma C.4) -/

section C4

variable {k : ℕ}

open Classical in
/-- **The rebalancing.** The attaining buyer reads the grants of the retained shell; an
insufficient grant is a discrepant slot. Otherwise the anchor is withdrawn by shifting the shell
boundaries, and the outcome goes to the pass or fail handler. -/
noncomputable def c4Tree (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r d : Fin k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (su : Setup k) (as : Bool) (v : Fin k)
    (Rv : Fin k → ℝ)
    (onPass : (Fin k → CakeSlot) → RWTree k (UnitLastOutcome k))
    (onFail : Fin k → CakeSlot → ℝ → Fin k → RWTree k (UnitLastOutcome k)) :
    RWTree k (UnitLastOutcome k) :=
  (runFin k fun j => (readList v [su.sh (!as) j]).map List.sum).bind fun shv =>
  if hsh : ∃ j : Fin k, 0 < j.val ∧ shv j < stockSlotValF k * B.rawBankVal v / (4 * k) then
    discExit B table G M r v [su.sh (!as) (Classical.choose hsh)]
  else if hP : IsConsecutiveShellPartition hk (sp7 S (jT (!as))) (su.sh (!as)) then
    (withdrawAnchorShiftShellTree hk B G (tOrd hk d) (sp7 S (jT (!as))) (su.sh (!as)) hP v
      (fun i => Rv i / B.rawBankVal i) (fun i => su.cv i / B.rawBankVal i) (thθ k)).bind
      fun out => match out with
        | .passed G' => onPass G'
        | .failed t Q wgt i => onFail t Q wgt i
  else .pure (graphExitUnit B table G M)

/-- What a passed rebalancing establishes. -/
def PassFacts (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (hk : 1 ≤ k) (d : Fin k) (T : CakeSlot)
    (shG : Fin k → CakeSlot) (Ra : Set ℝ) (c0 : Fin k → ℝ) (G' : Fin k → CakeSlot) : Prop :=
  IsConsecutiveShellPartition hk T G' ∧
  ∀ (A : Fin k → Fin k → ℝ) (i l₁ l₂ : Fin k), (i, l₁) ∈ G.edges → (i, l₂) ∈ G.edges →
    |((A i l₁ - anchorShiftNetLoss B W (tOrd hk d) hk Ra shG G' i l₁) -
        (A i l₂ - anchorShiftNetLoss B W (tOrd hk d) hk Ra shG G' i l₂)) - (A i l₁ - A i l₂)| ≤
      12 * thθ k * (c0 i + B.normVal W i Ra)

/-- What a failed rebalancing establishes. -/
def FailFacts (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (shG : Fin k → CakeSlot)
    (Ra : Set ℝ) (c0 : Fin k → ℝ) (u : Fin k) (t : Fin k) (Q : CakeSlot) (wgt : ℝ) (i : Fin k) :
    Prop :=
  1 ≤ t.val ∧ Q.toSet ⊆ (shG t).toSet ∧ Disjoint Ra Q.toSet ∧ 0 < wgt ∧ wgt ≤ 1 ∧
  B.normVal W u Q.toSet = wgt * B.normVal W u Ra ∧ 0 < B.normVal W u Q.toSet ∧
  thθ k * (c0 i + B.normVal W i Ra + B.normVal W i Q.toSet) <
    |B.normVal W i Q.toSet - wgt * B.normVal W i Ra|

end C4

section C4Spec

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma thθ_pos (hk : 1 ≤ k) : 0 < thθ k := ypow_pos hk 83

lemma thθ_le (hk : 1 ≤ k) : thθ k ≤ 1 / 3 := by
  unfold thθ
  have := ypow_anti hk (show 1 ≤ 83 by norm_num)
  have := yB_le hk
  linarith

theorem c4Tree_spec (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (mm : ℕ) {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ}
    {Rv : Fin k → ℝ} (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv)
    (Bp : ℕ) (onPass : (Fin k → CakeSlot) → RWTree k (UnitLastOutcome k))
    (hpass : ∀ G', PassFacts W B G hk d (sp7 S (jT (!as))) (su.sh (!as))
        ((sp7 S jH).prefixAt pm).toSet (fun i => su.cv i / B.rawBankVal i) G' →
      RWTree.Spec W (ExitPost W G table mm) Bp (onPass G'))
    (onFail : Fin k → CakeSlot → ℝ → Fin k → RWTree k (UnitLastOutcome k))
    (hfail : ∀ t Q wgt i, FailFacts W B (su.sh (!as)) ((sp7 S jH).prefixAt pm).toSet
        (fun i => su.cv i / B.rawBankVal i) v t Q wgt i →
      RWTree.Spec W (ExitPost W G table mm) Bp (onFail t Q wgt i)) :
    RWTree.Spec W (ExitPost W G table mm) (k + (3 * k + 2 + (2 * G.numEdges + 2 * k) + Bp))
      (c4Tree hk B table G M r d S su as v Rv onPass onFail) := by
  classical
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hrb := B.hRawPos
  have hkR := kR_pos hk
  have hF := stockSlotValF_pos hk
  unfold c4Tree
  have hshv := spec_runFin (V := W) k (fun j x => x = (W v).val (su.sh (!as) j).toSet)
    (fun _ => 1) (fun j => (readList v [su.sh (!as) j]).map List.sum) fun j => by
      have := readList_sum_spec W v [su.sh (!as) j] (List.pairwise_singleton _ _)
      simpa using this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hshv
  refine hshv.bind fun shv hshv => ?_
  have hpart := hc.hsu.sh_part (!as)
  have hTsub := sp7_sub hS C (jT (!as))
  by_cases hsh : ∃ j : Fin k, 0 < j.val ∧ shv j < stockSlotValF k * B.rawBankVal v / (4 * k)
  · rw [dite_eq_left hsh]
    obtain ⟨-, hj⟩ := Classical.choose_spec hsh
    set j := Classical.choose hsh
    have hgap : gapThr k * (([su.sh (!as) j] : List CakeSlot).length : ℝ) ≤
        stockSlotValF k / k - stockSlotValF k / (4 * k) := by
      simp only [List.length_singleton, Nat.cast_one, mul_one]
      have : stockSlotValF k / k - stockSlotValF k / (4 * k) = 3 * ypow k 3 / (4 * k) := by
        rw [F_eq]; field_simp; ring
      rw [this, le_div_iff₀ (by positivity)]
      have h1 : gapThr k ≤ ypow k 4 := by rw [gapThr_eq]; exact ypow_anti hk (by norm_num)
      have h2 : (k : ℝ) * ypow k 4 = ypow k 3 / 1000 := k_mul_ypow_succ hk 3
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * k)
      have h4 := ypow_pos hk 3
      nlinarith
    refine (discExit_spec C mm r v [su.sh (!as) j]
      (fun T hT => by
        rw [List.mem_singleton] at hT; rw [hT]; exact (hpart.subset_shell j).trans hTsub)
      hgap ?_).mono_budget
      (by simp only [List.length_singleton]; omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hr : B.normVal W r (su.sh (!as) j).toSet = stockSlotValF k / k := by
      rw [normVal_eq' C, hc.hsu.sh_val]; field_simp; exact div_self (hrb r).ne'
    have hv : B.normVal W v (su.sh (!as) j).toSet < stockSlotValF k / (4 * k) := by
      rw [normVal_eq' C, ← hshv j, div_lt_iff₀ (hrb v)]
      calc shv j < stockSlotValF k * B.rawBankVal v / (4 * k) := hj
        _ = stockSlotValF k / (4 * k) * B.rawBankVal v := by ring
    rw [hr, abs_sub_comm, abs_of_pos (by
      have : stockSlotValF k / (4 * k) ≤ stockSlotValF k / k := by
        apply div_le_div_of_nonneg_left hF.le hkR (by linarith)
      linarith)]
    linarith
  rw [dite_eq_right hsh]
  rw [dite_eq_left hpart]
  -- Lemma C.4
  have hRsub : ((sp7 S jH).prefixAt pm).toSet ⊆ (sp7 S jH).toSet := (sp7 S jH).prefixAt_subset _
  have hdisjRT : Disjoint ((sp7 S jH).prefixAt pm).toSet (sp7 S (jT (!as))).toSet :=
    (spec_disj hS (by cases as <;> decide)).mono_left hRsub
  have hvalR : ∀ i, Rv i / B.rawBankVal i = B.normVal W i ((sp7 S jH).prefixAt pm).toSet := by
    intro i; rw [normVal_eq' C, haf.hRv i]
  have hRpos : 0 < B.normVal W v ((sp7 S jH).prefixAt pm).toSet := by
    rw [← hvalR]; exact div_pos haf.hvpos (hrb v)
  have hRle : B.normVal W v ((sp7 S jH).prefixAt pm).toSet ≤ stockSlotValF k / (100 * k) := by
    rw [← hvalR, div_le_iff₀ (hrb v), F_eq]
    have h1 := haf.hvle
    have h2 := ypow6_le_F100 hk
    have := hrb v
    nlinarith
  have hshge : ∀ t : Fin k, 0 < t.val →
      stockSlotValF k / (4 * k) ≤ B.normVal W v (su.sh (!as) t).toSet := by
    intro t ht
    have h := le_of_not_gt fun h => hsh ⟨t, ht, h⟩
    rw [normVal_eq' C, ← hshv t, le_div_iff₀ (hrb v)]
    calc stockSlotValF k / (4 * k) * B.rawBankVal v =
        stockSlotValF k * B.rawBankVal v / (4 * k) := by ring
      _ ≤ shv t := h
  have hc0 : ∀ i, 0 ≤ su.cv i / B.rawBankVal i := fun i => by
    rw [hc.hsu.cv_eq]; exact div_nonneg ((W i).val_nonneg _) (hrb i).le
  have hC4 := lemma_C4_withdraw_anchor_shift_shell hk B W G (tOrd hk d) (sp7 S (jT (!as)))
    (su.sh (!as)) hpart hdisjRT (F := stockSlotValF k) (θ := thθ k) hF hvalR hRpos hRle hshge hc0
    (thθ_pos hk) (thθ_le hk)
  refine (hC4.bind (q₂ := Bp) fun out hout => ?_).mono_budget (by omega)
  cases out with
  | passed G' =>
      obtain ⟨hP', -, hcmp⟩ := hout
      exact hpass G' ⟨hP', hcmp⟩
  | failed t Q wgt i =>
      obtain ⟨ht1, hQ, hRQ, -, hw0, hw1, -, hQu, hQpos, hsep, -⟩ := hout
      exact hfail t Q wgt i ⟨ht1, hQ, hRQ, hw0, hw1, hQu, hQpos, hsep⟩

end C4Spec

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part S: Layouts with movable whole pieces, read on open edges -/

section Owned

variable {k : ℕ}

lemma val_holdOf_ents_sum (v : CakeValuation) :
    ∀ (bs : List (HKey × List (Ent k))), SlotsDisjoint (slotsOf (ents bs)) → ∀ t : Fin k,
      v.val (slotListSet (holdOf (ents bs) t)) =
        (bs.map fun b => v.val (slotListSet (holdOf b.2 t))).sum
  | [], _, t => by simp
  | b :: bs, h, t => by
      rw [val_holdOf_ents_cons v b bs h t, List.map_cons, List.sum_cons,
        val_holdOf_ents_sum v bs (slotsDisjoint_ents_tail h) t]

variable {ι : Type} [Fintype ι]

/-- An owned layout whose table is read only at the open edges. -/
lemma ownedLayout_validOn {n : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (own : ι → Fin k)
    {baseVal : Fin k → Fin k → ℝ} {pieceVal : Fin k → ι → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (V (rd a)).val (slotListSet (base t)))
    (hpv : ∀ a t i, (a, t) ∈ G.edges → own i = t →
      pieceVal a i = (V (rd a)).val (slotListSet (piece i))) :
    HoldValidOn V rd G outside (ownedLayout base piece own baseVal pieceVal) := by
  refine ⟨ownedHold_disj hv own, ownedHold_cross hv own, ownedHold_cover hv own,
    fun a t hat => ?_⟩
  change baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own i = t), pieceVal a i =
    (V (rd a)).val (slotListSet (ownedHold base piece own t))
  rw [val_ownedHold hv own (V (rd a)) t, hbv a t hat]
  congr 1
  refine Finset.sum_congr rfl fun i hi => hpv a t i hat ?_
  exact (Finset.mem_filter.mp hi).2

end Owned

/-! ### The exchange pieces: the backups and the two hosts split at their arms -/

section Exchange

variable {k : ℕ}

/-- Index type of the movable pieces: the backups, and four host parts. -/
abbrev XI (k : ℕ) := (Fin k × Fin 2) ⊕ Fin 4

/-- The movable pieces of the exchange. -/
def xPiece {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (rest₁ : List CakeSlot)
    (X : CakeSlot) (rest₂ : List CakeSlot) (Y : CakeSlot) : XI k → List CakeSlot
  | .inl jb => [S.homeBackup jb]
  | .inr i => ![rest₁, [X], rest₂, [Y]] i

/-- Owners before the exchange: the backups at home, the hosts at the depot. -/
def xOwn0 (d : Fin k) : XI k → Fin k
  | .inl jb => jb.1
  | .inr _ => d

/-- Owners after the exchange at `j, l`: host one with arm `Y` at `j`, host two with arm `X` at
`l`, the first backups of `j` and `l` at the depot. -/
def xOwn1 (d j l : Fin k) : XI k → Fin k
  | .inl jb => if jb.2 = 0 ∧ (jb.1 = j ∨ jb.1 = l) then d else jb.1
  | .inr i => ![j, l, l, j] i

/-- Recorded values of the pieces. -/
def xPV (bv : Fin k → Fin k × Fin 2 → ℝ) (r₁ x r₂ y : Fin k → ℝ) : Fin k → XI k → ℝ
  | a, .inl jb => bv a jb
  | a, .inr i => ![r₁ a, x a, r₂ a, y a] i

lemma ind_bounds (p : Prop) [Decidable p] :
    0 ≤ (if p then (1 : ℝ) else 0) ∧ (if p then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma xbk_term (bv : Fin k × Fin 2 → ℝ) (d t : Fin k) {j l : Fin k} (hjl : j ≠ l) (t' : Fin k)
    (b : Fin 2) :
    bv (t', b) * ((if xOwn1 d j l (.inl (t', b)) = t then (1 : ℝ) else 0) -
        (if xOwn0 d (.inl (t', b)) = t then 1 else 0)) =
      (if (t', b) = (j, 0) then bv (j, 0) * ((if d = t then 1 else 0) - (if j = t then 1 else 0))
        else 0) +
      (if (t', b) = (l, 0) then bv (l, 0) * ((if d = t then 1 else 0) - (if l = t then 1 else 0))
        else 0) := by
  simp only [xOwn1, xOwn0]
  by_cases hj : (t', b) = (j, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    have hl : (t', (0 : Fin 2)) ≠ (l, 0) := fun h => hjl (Prod.mk.inj h).1
    simp only [hl, ite_true, ite_false, true_or, and_self, add_zero]
    by_cases h1 : t' = t <;> by_cases h2 : d = t <;> simp [h1, h2]
  · by_cases hl : (t', b) = (l, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      simp only [hj, ite_true, ite_false, or_true, and_self, zero_add]
      by_cases h1 : t' = t <;> by_cases h2 : d = t <;> simp [h1, h2]
    · have hc : ¬(b = 0 ∧ (t' = j ∨ t' = l)) := by
        rintro ⟨rfl, rfl | rfl⟩
        · exact hj rfl
        · exact hl rfl
      simp only [hj, hl, hc, ite_false, add_zero]
      by_cases h1 : t' = t <;> simp [h1]

/-- The table change of the exchange, with host-backup differences needed only where they enter. -/
theorem xErr (base : Fin k → List CakeSlot) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (rest₁ : List CakeSlot) (X : CakeSlot) (rest₂ : List CakeSlot) (Y : CakeSlot)
    (baseVal : Fin k → Fin k → ℝ) (bv : Fin k → Fin k × Fin 2 → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (pool : Fin k → ℝ) {e_h : ℝ} (d : Fin k) {j l : Fin k} (hjl : j ≠ l) (a t : Fin k)
    (hpool : 0 < pool a)
    (hA₁ : t = j ∨ t = d → |r₁ a + x a - bv a (j, 0)| ≤ e_h / 4 * pool a)
    (hA₂ : t = l ∨ t = d → |r₂ a + y a - bv a (l, 0)| ≤ e_h / 4 * pool a)
    (he : 0 ≤ e_h) :
    |((ownedLayout base (xPiece S rest₁ X rest₂ Y) (xOwn1 d j l) baseVal
          (xPV bv r₁ x r₂ y)).tbl a t -
        (ownedLayout base (xPiece S rest₁ X rest₂ Y) (xOwn0 d) baseVal
          (xPV bv r₁ x r₂ y)).tbl a t) / pool a -
      ((if t = j then (y a - x a) / pool a else 0) - (if t = l then (y a - x a) / pool a else 0))| ≤
      e_h := by
  rw [ownedLayout_tbl_sub, Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_prod_type]
  have hbk : ∀ (t' : Fin k) (b : Fin 2),
      xPV bv r₁ x r₂ y a (.inl (t', b)) *
        ((if xOwn1 d j l (.inl (t', b)) = t then 1 else 0) -
          (if xOwn0 d (.inl (t', b)) = t then 1 else 0)) =
      (if (t', b) = (j, 0) then bv a (j, 0) * ((if d = t then 1 else 0) - (if j = t then 1 else 0))
        else 0) +
      (if (t', b) = (l, 0) then bv a (l, 0) * ((if d = t then 1 else 0) - (if l = t then 1 else 0))
        else 0) := fun t' b => xbk_term (bv a) d t hjl t' b
  simp only [hbk, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (0 : Fin 2) (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (0 : Fin 2) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  change |(bv a (j, 0) * ((if d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bv a (l, 0) * ((if d = t then 1 else 0) - (if l = t then 1 else 0)) +
      (r₁ a * ((if j = t then 1 else 0) - (if d = t then 1 else 0)) +
        x a * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
        r₂ a * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
        y a * ((if j = t then 1 else 0) - (if d = t then 1 else 0)))) / pool a -
      ((if t = j then (y a - x a) / pool a else 0) -
        (if t = l then (y a - x a) / pool a else 0))| ≤ e_h
  set Jt : ℝ := if j = t then 1 else 0 with hJt
  set Lt : ℝ := if l = t then 1 else 0 with hLt
  set Dt : ℝ := if d = t then 1 else 0 with hDt
  have hp := hpool
  have hJ : (if t = j then (y a - x a) / pool a else 0) = Jt * ((y a - x a) / pool a) := by
    by_cases h : j = t
    · rw [hJt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hJt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  have hL : (if t = l then (y a - x a) / pool a else 0) = Lt * ((y a - x a) / pool a) := by
    by_cases h : l = t
    · rw [hLt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hLt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  set A₁ := r₁ a + x a - bv a (j, 0)
  set A₂ := r₂ a + y a - bv a (l, 0)
  have hkey : (bv a (j, 0) * (Dt - Jt) + bv a (l, 0) * (Dt - Lt) +
      (r₁ a * (Jt - Dt) + x a * (Lt - Dt) + r₂ a * (Lt - Dt) + y a * (Jt - Dt))) / pool a -
      (Jt * ((y a - x a) / pool a) - Lt * ((y a - x a) / pool a)) =
      (Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)) / pool a := by
    field_simp
    ring
  rw [hJ, hL, hkey, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hq : 0 ≤ e_h / 4 * pool a := by positivity
  have e1 : |Jt * A₁| ≤ e_h / 4 * pool a := by
    by_cases h : j = t
    · rw [hJt, ite_eq_left h, one_mul]; exact hA₁ (Or.inl h.symm)
    · rw [hJt, ite_eq_right h, zero_mul, abs_zero]; exact hq
  have e2 : |Lt * A₂| ≤ e_h / 4 * pool a := by
    by_cases h : l = t
    · rw [hLt, ite_eq_left h, one_mul]; exact hA₂ (Or.inl h.symm)
    · rw [hLt, ite_eq_right h, zero_mul, abs_zero]; exact hq
  have e3 : |Dt * (A₁ + A₂)| ≤ e_h / 2 * pool a := by
    by_cases h : d = t
    · rw [hDt, ite_eq_left h, one_mul]
      have h1 := hA₁ (Or.inr h.symm)
      have h2 := hA₂ (Or.inr h.symm)
      calc |A₁ + A₂| ≤ |A₁| + |A₂| := abs_add_le _ _
        _ ≤ e_h / 2 * pool a := by linarith
    · rw [hDt, ite_eq_right h, zero_mul, abs_zero]; positivity
  calc |Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)|
      ≤ |Jt * A₁| + |Lt * A₂| + |Dt * (A₁ + A₂)| := by
        calc _ ≤ |Jt * A₁ + Lt * A₂| + |Dt * (A₁ + A₂)| := abs_sub _ _
          _ ≤ _ := by linarith [abs_add_le (Jt * A₁) (Lt * A₂)]
    _ ≤ e_h * pool a := by linarith

end Exchange

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part T: The retained layout after a passed rebalancing -/

section PassDefs

variable {k : ℕ}

/-- The blocks of the retained layout that stay put under the exchange: everything except the
backups, the source working slot and the source spare. -/
noncomputable def xBase {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (X : List CakeSlot)
    (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool) (G' : Fin k → CakeSlot) (Hs : CakeSlot)
    (wG : Fin k → CakeSlot) : List (HKey × List (Ent k)) :=
  [(.pub (jT a), gridEnts (tOrd hk d) G'),
   (.base, gridEnts (Equiv.refl (Fin k)) su.baseG),
   (.pub (jSp a), entsAt d [sp7 S (jSp a)]),
   (.pub (jT !a), entsAt d [sp7 S (jT !a)]),
   (.pub jH, entsAt d [Hs]),
   (.rest, entsAt d (restList S X)),
   (.pub (jW a), gridEnts (Equiv.refl (Fin k)) wG)]

/-- Every buyer reads both backups of each title she reads, and of every title if she reads the
depot. -/
noncomputable def readBk {P : StockParams (Fin k) (Fin k)} (G : BipOpenGraph (Fin k) (Fin k))
    (d : Fin k) (S : PreparedStock P) : RWTree k (Fin k → Fin k × Fin 2 → ℝ) :=
  (runFin k fun a => runFin k fun t =>
    if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then
      (readList a [S.homeBackup (t, 0), S.homeBackup (t, 1)])
    else .pure [0, 0]).map fun vs a jb => (vs a jb.1).getD jb.2.val 0

/-- The reading cost of `readBk`. -/
def bkCost {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) : ℕ :=
  2 * (G.numEdges + k * G.titleDeg d)

open Classical in
/-- **The retained layout.** Read the retained layout and the exchange pieces. A buyer null on the
paying bank `R ⊔ R_anc` gives a null division. A row whose anchor share is small next to a failing
row gives a measured division. Otherwise the signal is funded and the exchange runs. -/
noncomputable def passTree (hk : 1 ≤ k) (hk0 : 0 < k)
    (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k) (as : Bool) (v : Fin k)
    (Xa Ya : CakeSlot) (zx zy : Fin k → ℝ) (pm : ℝ) (Rv : Fin k → ℝ) (G' : Fin k → CakeSlot) :
    RWTree k (UnitLastOutcome k) :=
  let Ra := (sp7 S jH).prefixAt pm
  let xb := xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm) (w (!as)).wG
  let rest₁ := slotMinus (sp7 S (jW as)) Xa
  let rest₂ := slotMinus (sp7 S (jSp as)) Ya
  let base : Fin k → List CakeSlot := fun t => held t ++ holdOf (ents xb) t
  let pc := xPiece S rest₁ Xa rest₂ Ya
  (readEdges G (holdOf (ents xb))).bind fun ob =>
  (readBk G d S).bind fun bv =>
  (readSlots rest₁).bind fun r1s => (readSlots rest₂).bind fun r2s =>
  (readSlots R).bind fun Rs =>
  let baseVal : Fin k → Fin k → ℝ := fun a t => (A0 a t - table a t) + ob a t
  let pv := xPV bv (fun a => (r1s a).sum) zx (fun a => (r2s a).sum) zy
  let L0 := ownedLayout base pc (xOwn0 d) baseVal pv
  let Pv : Fin k → ℝ := fun a => su.cv a + Rv a
  let rem := Ra :: R
  let remVals : Fin k → List ℝ := fun a => Rv a :: Rs a
  let M2 := (w (!as)).M2
  let preS : Fin k → Fin k → ℝ := fun a t => table a t + L0.tbl a t
  if ∃ a, Pv a = 0 then
    .pure (.division L0.hold rem remVals preS G M2 (fun _ _ => 0) 1 .null)
  else
    let i0 := if h : ∃ i, fillTol k * su.cv i < svOf G A0 obsF w (!as) i then
      Classical.choose h else v
    if Rv v ≤ Pv v / 4 then
      .pure (measuredExit L0.hold rem remVals preS G M2
        (Finset.univ.filter fun j => j.val < 1) (1 / 4) i0 v)
    else
      let runSlot := bestSlot (rem.zip (Rv r :: Rs r))
      (readList r [runSlot]).bind fun rr =>
        fundedExchangeOpen hk0
          { rd := id, r₀ := r, runSlot := runSlot, otherSlots := rem.erase runSlot, poolVal := Pv,
            runRefVal := rr.sum, G := G, scores := table, L₀ := L0, M₀ := M2,
            y := fun a => (zy a - zx a) / Pv a, g := |zx v - zy v| / Pv v,
            install := fun j l => ownedLayout base pc (xOwn1 d j l) baseVal pv }

end PassDefs

section ReadBk

variable {k : ℕ}

theorem readBk_spec {P : StockParams (Fin k) (Fin k)} (W : Fin k → CakeValuation)
    (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (S : PreparedStock P) :
    RWTree.Spec W (fun bv => ∀ a jb, ((a, jb.1) ∈ G.edges ∨ (a, d) ∈ G.edges) →
        bv a jb = (W a).val (S.homeBackup jb).toSet)
      (bkCost G d) (readBk G d S) := by
  classical
  unfold readBk
  have hinner : ∀ a : Fin k, RWTree.Spec W
      (fun row : Fin k → List ℝ => ∀ t, ((a, t) ∈ G.edges ∨ (a, d) ∈ G.edges) →
        row t = [(W a).val (S.homeBackup (t, 0)).toSet, (W a).val (S.homeBackup (t, 1)).toSet])
      (∑ t : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0)
      (runFin k fun t => if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then
        readList a [S.homeBackup (t, 0), S.homeBackup (t, 1)] else .pure [0, 0]) := by
    intro a
    refine spec_runFin (V := W) k
      (fun t vs => ((a, t) ∈ G.edges ∨ (a, d) ∈ G.edges) →
        vs = [(W a).val (S.homeBackup (t, 0)).toSet, (W a).val (S.homeBackup (t, 1)).toSet])
      (fun t => if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0) _ fun t => ?_
    by_cases h : (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges
    · rw [ite_eq_left h, ite_eq_left h]
      refine (readList_spec W a [S.homeBackup (t, 0), S.homeBackup (t, 1)]).mono_post
        fun vs hvs _ => ?_
      rw [hvs]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      exact .pure fun h' => absurd h' h
  have h := spec_runFin (V := W) k _ _ _ hinner
  refine (h.map fun vs hvs a jb hab => ?_).mono_budget ?_
  · change (vs a jb.1).getD jb.2.val 0 = _
    rw [hvs a jb.1 hab]
    obtain ⟨t, b⟩ := jb
    fin_cases b <;> rfl
  · -- the cost
    have hrow : ∀ a : Fin k, (∑ t : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0) ≤
        2 * G.buyerDeg a + (if (a, d) ∈ G.edges then 2 * k else 0) := by
      intro a
      by_cases had : (a, d) ∈ G.edges
      · rw [ite_eq_left had]
        calc (∑ t : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0)
            ≤ ∑ _t : Fin k, 2 := Finset.sum_le_sum fun t _ => by split_ifs <;> omega
          _ = 2 * k := by simp [mul_comm]
          _ ≤ _ := by omega
      · rw [ite_eq_right had]
        have : (∑ t : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0) =
            ∑ t : Fin k, if (a, t) ∈ G.edges then 2 else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp [had]
        rw [this]
        unfold BipOpenGraph.buyerDeg BipOpenGraph.neighbors
        rw [Finset.card_filter, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun t _ => by split_ifs <;> simp)
    calc (∑ a : Fin k, ∑ t : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 2 else 0)
        ≤ ∑ a : Fin k, (2 * G.buyerDeg a + (if (a, d) ∈ G.edges then 2 * k else 0)) :=
          Finset.sum_le_sum fun a _ => hrow a
      _ = 2 * G.numEdges + 2 * k * G.titleDeg d := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_buyerDeg]
          congr 1
          unfold BipOpenGraph.titleDeg BipOpenGraph.readers
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
      _ = bkCost G d := by unfold bkCost; ring

end ReadBk

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part U: Geometry of the retained layout -/

section Geo

variable {k : ℕ}

lemma consecutive_iUnion {hk : 1 ≤ k} {T : CakeSlot} {g : Fin k → CakeSlot}
    (h : IsConsecutiveShellPartition hk T g) : (⋃ j, (g j).toSet) = T.toSet := by
  apply Set.Subset.antisymm (Set.iUnion_subset fun j => h.subset_shell j)
  intro x hx
  -- the last grant whose left end is below `x`
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have key : ∀ n (hn : n < k), (g ⟨n, hn⟩).rightEnd < x := by
    intro n
    induction n with
    | zero =>
        intro hn
        by_contra hge
        refine hnot ⟨0, hn⟩ ⟨?_, le_of_not_gt hge⟩
        rw [show (⟨0, hn⟩ : Fin k) = ⟨0, hk⟩ from rfl, h.hFirstLeft]; exact hx.1
    | succ n ih =>
        intro hn
        have h1 := ih (Nat.lt_of_succ_lt hn)
        by_contra hge
        refine hnot ⟨n + 1, hn⟩ ⟨?_, le_of_not_gt hge⟩
        rw [← h.hAdj n hn]; exact h1
  have hlast := key (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
  rw [h.hLastRight] at hlast
  exact absurd hx.2 (not_le.mpr hlast)

lemma held_union_eq {X R : List CakeSlot} {held : Fin k → List CakeSlot}
    (hcov : (⋃ t, slotListSet (held t)) ∪ slotListSet R = slotListSet X)
    (hR : ∀ t, Disjoint (slotListSet (held t)) (slotListSet R)) :
    (⋃ t, slotListSet (held t)) = slotListSet X \ slotListSet R := by
  ext x
  constructor
  · intro hx
    refine ⟨hcov ▸ Or.inl hx, fun hxR => ?_⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hR t) ht hxR
  · rintro ⟨hxX, hxR⟩
    rw [← hcov] at hxX
    rcases hxX with h | h
    · exact h
    · exact absurd h hxR

lemma slotListSet_ents_sub {bs : List (HKey × List (Ent k))} {U : HKey → Set ℝ}
    (hsub : ∀ b ∈ bs, ∀ e ∈ b.2, e.slot.toSet ⊆ U b.1) :
    slotListSet (slotsOf (ents bs)) ⊆ ⋃ b ∈ bs, U b.1 := by
  rw [slotListSet_ents]
  refine Set.iUnion₂_subset fun b hb x hx => ?_
  simp only [slotListSet, slotsOf, Set.mem_iUnion, List.mem_map] at hx
  obtain ⟨_, ⟨e, he, rfl⟩, hxe⟩ := hx
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hsub b hb e he hxe⟩

/-- Slots of keyed blocks avoid the host of any key not among the blocks. -/
lemma ents_disj_host {X : List CakeSlot} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {B : EntranceBank k (Fin k)} {W : Fin k → CakeValuation} (hS : PreparedStockValid B W P S)
    (hRest : RestFacts S X) {bs : List (HKey × List (Ent k))}
    (hsub : ∀ b ∈ bs, ∀ e ∈ b.2, e.slot.toSet ⊆ hostSet S X b.1) {h : HKey}
    (hh : h ∉ bs.map Prod.fst) :
    Disjoint (slotListSet (slotsOf (ents bs))) (hostSet S X h) := by
  refine Disjoint.mono_left (slotListSet_ents_sub hsub) ?_
  rw [Set.disjoint_iUnion₂_left]
  intro b hb
  refine hostSet_pairwise hS hRest fun heq => hh ?_
  rw [← heq]; exact List.mem_map.mpr ⟨b, hb, rfl⟩

end Geo

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part V: The retained exchange layout is a partition -/

section PassGeo

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma union_seven' (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (as : Bool) :
    (⋃ i : Fin 7, (spAt S (Fin.castSucc i)).toSet) =
      (sp7 S (jT (!as))).toSet ∪ (sp7 S (jSp (!as))).toSet ∪ (sp7 S (jT as)).toSet ∪
        (sp7 S jH).toSet ∪ (sp7 S (jW (!as))).toSet ∪ (sp7 S (jW as)).toSet ∪
          (sp7 S (jSp as)).toSet := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    cases as <;> fin_cases i <;> simp only [jT, jW, jH, jSp, Bool.not_true, Bool.not_false,
      ite_true, Bool.false_eq_true, ite_false] <;> simp_all [sp7]
  · intro h
    cases as <;>
    · simp only [jT, jW, jH, jSp, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h <;> exact ⟨_, h⟩

theorem passPieces (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ} {Rv : Fin k → ℝ}
    (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition hk (sp7 S (jT (!as))) G') :
    PiecesValid (Set.Ioc 0 1 \ (slotListSet R ∪ ((sp7 S jH).prefixAt pm).toSet))
      (fun t => held t ++ holdOf (ents (xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm)
        (w (!as)).wG)) t)
      (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya) := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hRest := restFacts hS C.hbank hc.pre.hX hc.pre.hXsub hc.pre.hXarms
  have hXU := X_used_disj hS hc.pre.hXarms
  have hhost := hostSet_pairwise hS hRest
  set H := sp7 S jH
  set Ra := H.prefixAt pm
  set Hs := H.suffixAt pm
  set xb := xBase S X hk d su (!as) G' Hs (w (!as)).wG
  have hsub : ∀ b ∈ xb, ∀ e ∈ b.2, e.slot.toSet ⊆ hostSet S X b.1 := by
    intro b hb e he
    simp only [xb, xBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hG'.subset_shell j
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hc.hsu.base_part.subset_shell j
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact (entsAt_single_sub _ _ e he).trans (H.suffixAt_subset pm)
    · change e.slot.toSet ⊆ slotListSet (restList S X)
      have hm : e.slot ∈ slotsOf (entsAt d (restList S X)) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_entsAt] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact (hc.hw (!as)).wG_part.subset_shell j
  have hkeys : (xb.map Prod.fst).Nodup := by
    simp only [xb, xBase, List.map_cons, List.map_nil]
    cases as <;> decide
  have hxbd : SlotsDisjoint (slotsOf (ents xb)) := by
    refine slotsDisjoint_blocks (hostSet S X) hhost xb hkeys (fun b hb => ?_) hsub
    simp only [xb, xBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slotsDisjoint_gridEnts _ hG'.pairwise_disjoint
    · exact slotsDisjoint_gridEnts _ hc.hsu.base_part.pairwise_disjoint
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · rw [slotsOf_entsAt]; exact hRest.disj
    · exact slotsDisjoint_gridEnts _ (hc.hw (!as)).wG_part.pairwise_disjoint
  -- the held arms lie in the excluded slots, the layout in the hosts
  have hheldX : ∀ t, slotListSet (held t) ⊆ slotListSet X := fun t =>
    (Set.subset_iUnion (fun t' => slotListSet (held t')) t).trans
      (hc.pre.cover ▸ Set.subset_union_left)
  have hxbU : slotListSet (slotsOf (ents xb)) ⊆ slotListSet (usedList S) ∪
      slotListSet (restList S X) := by
    refine (slotListSet_ents_sub hsub).trans (Set.iUnion₂_subset fun b hb => ?_)
    simp only [xb, xBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    have hpubU : ∀ i : Fin 7, (sp7 S i).toSet ⊆ slotListSet (usedList S) := fun i x hx =>
      Set.mem_iUnion₂.mpr ⟨sp7 S i, mem_usedList.mpr (Or.inl ⟨i, rfl⟩), hx⟩
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hpubU _).trans Set.subset_union_left
    · have hb : S.baseRemainder.toSet ⊆ slotListSet (usedList S) := fun x hx =>
        Set.mem_iUnion₂.mpr ⟨S.baseRemainder, mem_usedList.mpr (Or.inr (Or.inl rfl)), hx⟩
      exact hb.trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact Set.subset_union_right
    · exact (hpubU _).trans Set.subset_union_left
  have hXxb : Disjoint (slotListSet X) (slotListSet (slotsOf (ents xb))) := by
    refine Disjoint.mono_right hxbU (Disjoint.union_right hXU hRest.disjX.symm)
  have hheld_hold : ∀ t t', Disjoint (slotListSet (held t)) (slotListSet (holdOf (ents xb) t')) :=
    fun t t' => (hXxb.mono_left (hheldX t)).mono_right (holdOf_subset _ t')
  -- the pieces lie in the backups and the two source hosts
  have hpcU : ∀ i, slotListSet (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa
      (slotMinus (sp7 S (jSp as)) Ya) Ya i) ⊆
      hostSet S X .bk ∪ hostSet S X (.pub (jW as)) ∪ hostSet S X (.pub (jSp as)) := by
    intro i
    rcases i with jb | i
    · rw [show xPiece S _ Xa _ Ya (.inl jb) = [S.homeBackup jb] from rfl, slotListSet_singleton]
      intro x hx
      exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨S.homeBackup jb, mem_bkList.mpr
        ⟨jb.1, jb.2, rfl⟩, hx⟩))
    · fin_cases i
      · intro x hx
        change x ∈ slotListSet (slotMinus (sp7 S (jW as)) Xa) at hx
        rw [slotListSet_slotMinus] at hx
        exact Or.inl (Or.inr hx.1)
      · intro x hx
        change x ∈ slotListSet [Xa] at hx
        rw [slotListSet_singleton] at hx
        exact Or.inl (Or.inr (haf.hX hx))
      · intro x hx
        change x ∈ slotListSet (slotMinus (sp7 S (jSp as)) Ya) at hx
        rw [slotListSet_slotMinus] at hx
        exact Or.inr hx.1
      · intro x hx
        change x ∈ slotListSet [Ya] at hx
        rw [slotListSet_singleton] at hx
        exact Or.inr (haf.hY hx)
  have hxb_pc : ∀ i, Disjoint (slotListSet (slotsOf (ents xb)))
      (slotListSet (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa
        (slotMinus (sp7 S (jSp as)) Ya) Ya i)) := by
    intro i
    refine Disjoint.mono_right (hpcU i) (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    all_goals refine ents_disj_host hS hRest hsub ?_
    all_goals simp only [xb, xBase, List.map_cons, List.map_nil]
    all_goals cases as <;> decide
  have hX_pc : ∀ i, Disjoint (slotListSet X)
      (slotListSet (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa
        (slotMinus (sp7 S (jSp as)) Ya) Ya i)) := by
    intro i
    refine Disjoint.mono_right (hpcU i) (Disjoint.mono_right ?_ hXU)
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · intro x hx
      unfold usedList; rw [slotListSet_append]; exact Or.inr hx
    · intro x hx
      exact Set.mem_iUnion₂.mpr ⟨sp7 S (jW as), mem_usedList.mpr (Or.inl ⟨_, rfl⟩), hx⟩
    · intro x hx
      exact Set.mem_iUnion₂.mpr ⟨sp7 S (jSp as), mem_usedList.mpr (Or.inl ⟨_, rfl⟩), hx⟩
  set Wx := sp7 S (jW as)
  set Sx := sp7 S (jSp as)
  have hWS : Disjoint Wx.toSet Sx.toSet := hhost (by cases as <;> decide : HKey.pub (jW as) ≠ .pub (jSp as))
  have hWbk : Disjoint (slotListSet (bkList S)) Wx.toSet := hhost (by simp : HKey.bk ≠ .pub (jW as))
  have hSbk : Disjoint (slotListSet (bkList S)) Sx.toSet := hhost (by simp : HKey.bk ≠ .pub (jSp as))
  have hbk1 : ∀ jb, (S.homeBackup jb).toSet ⊆ slotListSet (bkList S) := fun jb x hx =>
    Set.mem_iUnion₂.mpr ⟨S.homeBackup jb, mem_bkList.mpr ⟨jb.1, jb.2, rfl⟩, hx⟩
  have hp0 : slotListSet (slotMinus Wx Xa) = Wx.toSet \ Xa.toSet := slotListSet_slotMinus _ _
  have hp2 : slotListSet (slotMinus Sx Ya) = Sx.toSet \ Ya.toSet := slotListSet_slotMinus _ _
  have hpieceW : ∀ i : Fin 4, i.val < 2 → slotListSet (xPiece S (slotMinus Wx Xa) Xa
      (slotMinus Sx Ya) Ya (.inr i)) ⊆ Wx.toSet := by
    intro i hi
    fin_cases i
    · change slotListSet (slotMinus Wx Xa) ⊆ _; rw [hp0]; exact Set.sdiff_subset
    · change slotListSet [Xa] ⊆ _; rw [slotListSet_singleton]; exact haf.hX
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hpieceS : ∀ i : Fin 4, 2 ≤ i.val → slotListSet (xPiece S (slotMinus Wx Xa) Xa
      (slotMinus Sx Ya) Ya (.inr i)) ⊆ Sx.toSet := by
    intro i hi
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · change slotListSet (slotMinus Sx Ya) ⊆ _; rw [hp2]; exact Set.sdiff_subset
    · change slotListSet [Ya] ⊆ _; rw [slotListSet_singleton]; exact haf.hY
  refine ⟨fun t => slotsDisjoint_append (hc.pre.held_disj t) (slotsDisjoint_holdOf hxbd t)
      (hheld_hold t t), ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    exact Disjoint.union_left (Disjoint.union_right (hc.pre.held_cross hne) (hheld_hold t₁ t₂))
      (Disjoint.union_right (hheld_hold t₂ t₁).symm (holdOf_cross hxbd hne))
  · intro i
    rcases i with jb | i
    · exact List.pairwise_singleton _ _
    · fin_cases i
      · exact slotsDisjoint_slotMinus _ _
      · exact List.pairwise_singleton _ _
      · exact slotsDisjoint_slotMinus _ _
      · exact List.pairwise_singleton _ _
  · intro i₁ i₂ hne
    rcases i₁ with jb | i <;> rcases i₂ with jb' | i'
    · have hjb : jb ≠ jb' := fun h => hne (by rw [h])
      change Disjoint (slotListSet [S.homeBackup jb]) (slotListSet [S.homeBackup jb'])
      rw [slotListSet_singleton, slotListSet_singleton]
      exact hS.hDisjHome hjb
    · change Disjoint (slotListSet [S.homeBackup jb]) _
      rw [slotListSet_singleton]
      by_cases hi : i'.val < 2
      · exact (hWbk.mono_left (hbk1 jb)).mono_right (hpieceW i' hi)
      · exact (hSbk.mono_left (hbk1 jb)).mono_right (hpieceS i' (by omega))
    · change Disjoint _ (slotListSet [S.homeBackup jb'])
      rw [slotListSet_singleton]
      by_cases hi : i.val < 2
      · exact ((hWbk.mono_left (hbk1 jb')).mono_right (hpieceW i hi)).symm
      · exact ((hSbk.mono_left (hbk1 jb')).mono_right (hpieceS i (by omega))).symm
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      by_cases hi : i.val < 2 <;> by_cases hi' : i'.val < 2
      · -- both in the working-slot host
        have hcases : (i.val = 0 ∧ i'.val = 1) ∨ (i.val = 1 ∧ i'.val = 0) := by
          have : i.val ≠ i'.val := fun h => hii (Fin.ext h)
          omega
        have h01 : Disjoint (slotListSet (slotMinus Wx Xa)) (slotListSet [Xa]) := by
          rw [hp0, slotListSet_singleton]; exact Set.disjoint_sdiff_left
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show i = 0 from Fin.ext h1, show i' = 1 from Fin.ext h2]; exact h01
        · rw [show i = 1 from Fin.ext h1, show i' = 0 from Fin.ext h2]; exact h01.symm
      · exact hWS.mono (hpieceW i hi) (hpieceS i' (by omega))
      · exact hWS.symm.mono (hpieceS i (by omega)) (hpieceW i' hi')
      · have hcases : (i.val = 2 ∧ i'.val = 3) ∨ (i.val = 3 ∧ i'.val = 2) := by
          have : i.val ≠ i'.val := fun h => hii (Fin.ext h)
          have := i.isLt; have := i'.isLt
          omega
        have h23 : Disjoint (slotListSet (slotMinus Sx Ya)) (slotListSet [Ya]) := by
          rw [hp2, slotListSet_singleton]; exact Set.disjoint_sdiff_left
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show i = 2 from Fin.ext h1, show i' = 3 from Fin.ext h2]; exact h23
        · rw [show i = 3 from Fin.ext h1, show i' = 2 from Fin.ext h2]; exact h23.symm
  · intro t i
    rw [slotListSet_append]
    exact Disjoint.union_left ((hX_pc i).mono_left (hheldX t))
      ((hxb_pc i).mono_left (holdOf_subset _ t))
  · -- the cover
    have hheldU := held_union_eq hc.pre.cover hc.pre.held_R
    have hhosts := hosts_cover hRest hXU
    rw [union_seven' S as] at hhosts
    have hRX : slotListSet R ⊆ slotListSet X := hc.pre.cover ▸ Set.subset_union_right
    have hHRa : H.toSet = Ra.toSet ∪ Hs.toSet := (H.prefixAt_union_suffixAt pm).symm
    have hRaHs : Disjoint Ra.toSet Hs.toSet := H.disjoint_prefixAt_suffixAt pm
    have hxbset : slotListSet (slotsOf (ents xb)) = (sp7 S (jT (!as))).toSet ∪
        S.baseRemainder.toSet ∪ (sp7 S (jSp (!as))).toSet ∪ (sp7 S (jT as)).toSet ∪ Hs.toSet ∪
        slotListSet (restList S X) ∪ (sp7 S (jW (!as))).toSet := by
      rw [slotListSet_ents]
      simp only [xb, xBase, List.mem_cons, List.mem_nil_iff, or_false,
        Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, slotsOf_entsAt,
        slotListSet_gridEnts, slotListSet_singleton, Bool.not_not]
      rw [consecutive_iUnion hG', hc.hsu.base_cov, (hc.hw (!as)).wG_cov]
      ext x; simp only [Set.mem_union]; tauto
    have hpcset : (⋃ i, slotListSet (xPiece S (slotMinus Wx Xa) Xa (slotMinus Sx Ya) Ya i)) =
        slotListSet (bkList S) ∪ Wx.toSet ∪ Sx.toSet := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        rcases i with jb | i
        · change slotListSet [S.homeBackup jb] ⊆ _
          rw [slotListSet_singleton]
          exact (hbk1 jb).trans (Set.subset_union_left.trans Set.subset_union_left)
        · by_cases hi : i.val < 2
          · exact (hpieceW i hi).trans (Set.subset_union_right.trans Set.subset_union_left)
          · exact (hpieceS i (by omega)).trans Set.subset_union_right
      · intro x hx
        rcases hx with (hx | hx) | hx
        · simp only [slotListSet, Set.mem_iUnion] at hx
          obtain ⟨T, hT, hxT⟩ := hx
          obtain ⟨t, b, rfl⟩ := mem_bkList.mp hT
          refine Set.mem_iUnion.mpr ⟨.inl (t, b), ?_⟩
          change x ∈ slotListSet [S.homeBackup (t, b)]
          rw [slotListSet_singleton]; exact hxT
        · by_cases hxX : x ∈ Xa.toSet
          · refine Set.mem_iUnion.mpr ⟨.inr 1, ?_⟩
            change x ∈ slotListSet [Xa]; rw [slotListSet_singleton]; exact hxX
          · refine Set.mem_iUnion.mpr ⟨.inr 0, ?_⟩
            change x ∈ slotListSet (slotMinus Wx Xa); rw [hp0]; exact ⟨hx, hxX⟩
        · by_cases hxY : x ∈ Ya.toSet
          · refine Set.mem_iUnion.mpr ⟨.inr 3, ?_⟩
            change x ∈ slotListSet [Ya]; rw [slotListSet_singleton]; exact hxY
          · refine Set.mem_iUnion.mpr ⟨.inr 2, ?_⟩
            change x ∈ slotListSet (slotMinus Sx Ya); rw [hp2]; exact ⟨hx, hxY⟩
    have hbaseset : (⋃ t, slotListSet (held t ++ holdOf (ents xb) t)) =
        (slotListSet X \ slotListSet R) ∪ slotListSet (slotsOf (ents xb)) := by
      simp only [slotListSet_append, Set.iUnion_union_distrib]
      rw [hheldU, iUnion_holdOf]
    rw [hbaseset, hpcset, hxbset]
    have hXsub := hc.pre.hXsub
    have hRa_sub : Ra.toSet ⊆ H.toSet := H.prefixAt_subset pm
    have hUsub : slotListSet (usedList S) ⊆ Set.Ioc 0 1 := slotListSet_sub_of (usedList_sub hS C.hbank)
    have hpub : ∀ i : Fin 7, (sp7 S i).toSet ⊆ slotListSet (usedList S) := fun i x hx =>
      Set.mem_iUnion₂.mpr ⟨sp7 S i, mem_usedList.mpr (Or.inl ⟨i, rfl⟩), hx⟩
    have hbaseU : S.baseRemainder.toSet ⊆ slotListSet (usedList S) := fun x hx =>
      Set.mem_iUnion₂.mpr ⟨S.baseRemainder, mem_usedList.mpr (Or.inr (Or.inl rfl)), hx⟩
    have hbkU : slotListSet (bkList S) ⊆ slotListSet (usedList S) := by
      intro x hx; unfold usedList; rw [slotListSet_append]; exact Or.inr hx
    -- a part of the complement that avoids the anchor
    have hgood : ∀ C : Set ℝ, C ⊆ Set.Ioc 0 1 → Disjoint C (slotListSet X) →
        Disjoint C Ra.toSet → C ⊆ Set.Ioc 0 1 \ (slotListSet R ∪ Ra.toSet) := by
      intro C hC hCX hCR x hx
      refine ⟨hC hx, fun h => h.elim (fun hR => Set.disjoint_left.mp hCX hx (hRX hR))
        (fun hRa => Set.disjoint_left.mp hCR hx hRa)⟩
    have hU_X : Disjoint (slotListSet (usedList S)) (slotListSet X) := hXU.symm
    have hpubgood : ∀ i : Fin 7, i ≠ jH → (sp7 S i).toSet ⊆
        Set.Ioc 0 1 \ (slotListSet R ∪ Ra.toSet) := by
      intro i hi
      refine hgood _ ((hpub i).trans hUsub) (hU_X.mono_left (hpub i)) ?_
      exact (hhost (fun h => hi (HKey.pub.inj h)) : Disjoint (hostSet S X (.pub i))
        (hostSet S X (.pub jH))).mono_right hRa_sub
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · rintro x ⟨hxX, hxR⟩
        refine ⟨hXsub hxX, fun h => h.elim hxR fun hRa => ?_⟩
        exact Set.disjoint_left.mp hU_X ((hpub jH) (hRa_sub hRa)) hxX
      · refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
          (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_
        · exact hpubgood _ (by cases as <;> decide)
        · exact hgood _ (hbaseU.trans hUsub) (hU_X.mono_left hbaseU)
            ((hhost (by simp : HKey.base ≠ .pub jH) : Disjoint (hostSet S X .base)
              (hostSet S X (.pub jH))).mono_right hRa_sub)
        · exact hpubgood _ (by cases as <;> decide)
        · exact hpubgood _ (by cases as <;> decide)
        · exact hgood _ ((H.suffixAt_subset pm).trans ((hpub jH).trans hUsub))
            (hU_X.mono_left ((H.suffixAt_subset pm).trans (hpub jH))) hRaHs.symm
        · exact hgood _ hRest.sub hRest.disjX
            ((hhost (by simp : HKey.rest ≠ .pub jH) : Disjoint (hostSet S X .rest)
              (hostSet S X (.pub jH))).mono_right hRa_sub)
        · exact hpubgood _ (by cases as <;> decide)
      · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
        · exact hgood _ (hbkU.trans hUsub) (hU_X.mono_left hbkU)
            ((hhost (by simp : HKey.bk ≠ .pub jH) : Disjoint (hostSet S X .bk)
              (hostSet S X (.pub jH))).mono_right hRa_sub)
        · exact hpubgood _ (by cases as <;> decide)
        · exact hpubgood _ (by cases as <;> decide)
    · rintro x ⟨hxI, hxRRa⟩
      have hxR : x ∉ slotListSet R := fun h => hxRRa (Or.inl h)
      have hxRa : x ∉ Ra.toSet := fun h => hxRRa (Or.inr h)
      by_cases hxX : x ∈ slotListSet X
      · exact Or.inl (Or.inl ⟨hxX, hxR⟩)
      have hc' : x ∈ Set.Ioc 0 1 \ slotListSet X := ⟨hxI, hxX⟩
      rw [← hhosts] at hc'
      simp only [Set.mem_union] at hc'
      simp only [Set.mem_union]
      rcases hc' with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · have : x ∈ Hs.toSet := by
          rw [hHRa] at h; exact h.resolve_left hxRa
        simp only [this, true_or, or_true]
      · simp only [h, true_or, or_true]
      · have h' : x ∈ Wx.toSet := h
        simp only [h', true_or, or_true]
      · have h' : x ∈ Sx.toSet := h
        simp only [h', or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]

end PassGeo

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part W: Values of the retained layout -/

section RetVal

variable {k : ℕ}

lemma sum_own0 (d t : Fin k) (f : XI k → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => xOwn0 d i = t), f i =
      f (.inl (t, 0)) + f (.inl (t, 1)) +
        (if d = t then f (.inr 0) + f (.inr 1) + f (.inr 2) + f (.inr 3) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hL : ∑ jb : Fin k × Fin 2, (if xOwn0 d (.inl jb) = t then f (.inl jb) else 0) =
      f (.inl (t, 0)) + f (.inl (t, 1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp [Fin.sum_univ_two, xOwn0]
    · intro b _ hb; simp [xOwn0, hb]
    · simp
  have hR : ∑ i : Fin 4, (if xOwn0 d (.inr i) = t then f (.inr i) else 0) =
      (if d = t then f (.inr 0) + f (.inr 1) + f (.inr 2) + f (.inr 3) else 0) := by
    by_cases h : d = t
    · simp [xOwn0, h, Fin.sum_univ_four]
    · simp [xOwn0, h]
  rw [hL, hR]

lemma val_slotMinus_add (v : CakeValuation) {S T : CakeSlot} (h : T.toSet ⊆ S.toSet) :
    v.val (slotListSet (slotMinus S T)) + v.val T.toSet = v.val S.toSet := by
  rw [slotListSet_slotMinus, ← v.val_union_disjoint Set.disjoint_sdiff_left T.measurableSet,
    Set.sdiff_union_of_subset h]

lemma val_list_explicit (v : CakeValuation) (L : List CakeSlot) (hL : SlotsDisjoint L) :
    v.val (slotListSet L) = (L.map fun S => v.val S.toSet).sum := val_slotListSet_eq_sum v L hL

/-- The holdings of the retained exchange base, title by title. -/
lemma holdOf_xBase {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (X : List CakeSlot)
    (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool) (G' : Fin k → CakeSlot) (Hs : CakeSlot)
    (wG : Fin k → CakeSlot) (t : Fin k) :
    holdOf (ents (xBase S X hk d su a G' Hs wG)) t =
      [G' ((tOrd hk d).symm t), su.baseG t] ++
        (if d = t then [sp7 S (jSp a), sp7 S (jT !a), Hs] ++ restList S X else []) ++ [wG t] := by
  unfold xBase
  simp only [holdOf_ents_cons, ents_nil, holdOf_nil, holdOf_gridEnts, holdOf_entsAt,
    List.append_nil, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : d = t
  · simp only [h, ite_true]; simp
  · simp only [h, ite_false]; simp

end RetVal

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part X: The retained account -/

section RetAcct

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

/-- Piece values recorded by the pass handler are correct wherever they can be held. -/
structure PVOk (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k)
    (pc : XI k → List CakeSlot) (pv : Fin k → XI k → ℝ) : Prop where
  bk : ∀ a jb, ((a, jb.1) ∈ G.edges ∨ (a, d) ∈ G.edges) →
    pv a (.inl jb) = (W a).val (slotListSet (pc (.inl jb)))
  host : ∀ a i, pv a (.inr i) = (W a).val (slotListSet (pc (.inr i)))

lemma validOn_own0 {outside : Set ℝ} {base : Fin k → List CakeSlot} {pc : XI k → List CakeSlot}
    (hv : PiecesValid outside base pc) {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → XI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet (base t)))
    (hpv : PVOk W G d pc pv) :
    HoldValidOn W id G outside (ownedLayout base pc (xOwn0 d) baseVal pv) := by
  refine ownedLayout_validOn W id G hv (xOwn0 d) hbv fun a t i hat hown => ?_
  rcases i with jb | i
  · exact hpv.bk a jb (Or.inl (by rw [show jb.1 = t from hown]; exact hat))
  · exact hpv.host a i

lemma validOn_own1 {outside : Set ℝ} {base : Fin k → List CakeSlot} {pc : XI k → List CakeSlot}
    (hv : PiecesValid outside base pc) {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → XI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet (base t)))
    (hpv : PVOk W G d pc pv) (j l : Fin k) :
    HoldValidOn W id G outside (ownedLayout base pc (xOwn1 d j l) baseVal pv) := by
  refine ownedLayout_validOn W id G hv (xOwn1 d j l) hbv fun a t i hat hown => ?_
  rcases i with jb | i
  · refine hpv.bk a jb ?_
    simp only [xOwn1] at hown
    split_ifs at hown
    · exact Or.inr (hown ▸ hat)
    · exact Or.inl (hown ▸ hat)
  · exact hpv.host a i

end RetAcct

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part Y: The value of the retained account -/

section RetValue

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma sublist_append_right_disj {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) :
    SlotsDisjoint L₂ := (List.pairwise_append.mp h).2.1

theorem ret_value (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ} {Rv : Fin k → ℝ}
    (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition hk (sp7 S (jT (!as))) G')
    {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → XI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet
      (held t ++ holdOf (ents (xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm)
        (w (!as)).wG)) t)))
    (hpv : PVOk W G d (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa
      (slotMinus (sp7 S (jSp as)) Ya) Ya) pv)
    (a t : Fin k) (hat : (a, t) ∈ G.edges) :
    table a t + (ownedLayout (fun t => held t ++ holdOf (ents (xBase S X hk d su (!as) G'
        ((sp7 S jH).suffixAt pm) (w (!as)).wG)) t)
      (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya)
      (xOwn0 d) baseVal pv).tbl a t =
    Afull (ApreOf A0 obsF (!as)) (w (!as)) a t -
      ((W a).val (su.sh (!as) ((tOrd hk d).symm t)).toSet -
        (W a).val (G' ((tOrd hk d).symm t)).toSet +
        (if d = t then (W a).val ((sp7 S jH).prefixAt pm).toSet else 0)) := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hRest := restFacts hS C.hbank hc.pre.hX hc.pre.hXsub hc.pre.hXarms
  have hv := passPieces hc haf hG'
  set H := sp7 S jH
  set Hs := H.suffixAt pm
  set Ra := H.prefixAt pm
  set xb := xBase S X hk d su (!as) G' Hs (w (!as)).wG
  set pc := xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya
  have hL0 := validOn_own0 (d := d) hv hbv hpv
  rw [hL0.2.2.2 a t hat]
  change table a t + (W a).val (slotListSet (ownedHold (fun t => held t ++ holdOf (ents xb) t) pc
    (xOwn0 d) t)) = _
  rw [val_ownedHold hv (xOwn0 d) (W a) t, sum_own0]
  -- the base part
  have hbd := hv.base_disj t
  rw [val_append_disj (W a) hbd]
  have hxbd : SlotsDisjoint (holdOf (ents xb) t) := sublist_append_right_disj hbd
  rw [val_slotListSet_eq_sum (W a) _ hxbd]
  rw [holdOf_xBase] at hxbd ⊢
  -- the completed layout
  have hfd := fixHold_disj (d := d) hS hRest hk su (!as) (hc.hsu.sh_part (!as))
    hc.hsu.base_part t
  unfold Afull ApreOf
  rw [hc.hobs (!as) a t hat, (hc.hw (!as)).ow_eq a t hat, hc.pre.hA0 a t hat,
    val_slotListSet_eq_sum (W a) _ hfd, fixHold_eq]
  -- the pieces
  have hX := val_slotMinus_add (W a) haf.hX
  have hY := val_slotMinus_add (W a) haf.hY
  have hHv : (W a).val Ra.toSet + (W a).val Hs.toSet = (W a).val H.toSet := by
    rw [← (W a).val_union_disjoint (H.disjoint_prefixAt_suffixAt pm) Hs.measurableSet,
      H.prefixAt_union_suffixAt]
  have hrest : ((restList S X).map fun T => (W a).val T.toSet).sum =
      (W a).val (slotListSet (restList S X)) := (val_slotListSet_eq_sum (W a) _ hRest.disj).symm
  simp only [pc, xPiece, slotListSet_singleton, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, parkedOf]
  by_cases hdt : d = t
  · simp only [hdt, ite_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hrest]
    cases as
    · simp only [jW, jSp, jT, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
        ite_false] at hX hY ⊢
      linarith
    · simp only [jW, jSp, jT, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
        ite_false] at hX hY ⊢
      linarith
  · simp only [hdt, ite_false, List.map_nil, List.sum_nil, add_zero]
    ring

theorem ret_short (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ} {Rv : Fin k → ℝ}
    (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv) {G' : Fin k → CakeSlot}
    (hpf : PassFacts W B G hk d (sp7 S (jT (!as))) (su.sh (!as)) ((sp7 S jH).prefixAt pm).toSet
      (fun i => su.cv i / B.rawBankVal i) G')
    {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → XI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet
      (held t ++ holdOf (ents (xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm)
        (w (!as)).wG)) t)))
    (hpv : PVOk W G d (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa
      (slotMinus (sp7 S (jSp as)) Ya) Ya) pv) (a : Fin k) :
    G.rowShortfall (fun a t => table a t + (ownedLayout (fun t => held t ++ holdOf (ents
        (xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm) (w (!as)).wG)) t)
        (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya)
        (xOwn0 d) baseVal pv).tbl a t) (w (!as)).M2 a ≤
      (κA k + 12 * thθ k) * (su.cv a + Rv a) := by
  have C := hc.pre.ctx
  have hrb := B.hRawPos a
  have hcv : 0 ≤ su.cv a := by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
  have hRv0 : 0 ≤ Rv a := by rw [haf.hRv]; exact (W a).val_nonneg _
  have hθ := thθ_pos hk
  have hκ := κA_pos hk
  refine OracleLastStep2.rowShortfall_le_of_forall _ _ a (by positivity) fun l hl => ?_
  have hM2 := (hc.hw (!as)).M2_perf a
  set Af := Afull (ApreOf A0 obsF (!as)) (w (!as))
  set nl := anchorShiftNetLoss B W (tOrd hk d) hk ((sp7 S jH).prefixAt pm).toSet (su.sh (!as)) G'
  have hrel : ∀ t, (a, t) ∈ G.edges → table a t + (ownedLayout (fun t => held t ++ holdOf (ents
      (xBase S X hk d su (!as) G' ((sp7 S jH).suffixAt pm) (w (!as)).wG)) t)
      (xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya)
      (xOwn0 d) baseVal pv).tbl a t = B.rawBankVal a * (Af a t / B.rawBankVal a - nl a t) := by
    intro t hat
    rw [ret_value hc haf hpf.1 hbv hpv a t hat]
    unfold nl anchorShiftNetLoss
    rw [tOrd_zero, normVal_eq' C, normVal_eq' C, normVal_eq' C]
    have hdt : (if t = d then (W a).val ((sp7 S jH).prefixAt pm).toSet / B.rawBankVal a else 0) =
        (if d = t then (W a).val ((sp7 S jH).prefixAt pm).toSet else 0) / B.rawBankVal a := by
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [hdt]
    field_simp
    ring
  have hcmp := hpf.2 (fun i t => Af i t / B.rawBankVal i) a l ((w (!as)).M2 a) hl hM2
  dsimp only at hcmp
  rw [hrel l hl, hrel _ hM2]
  have hsv := G.sub_le_rowShortfall Af (w (!as)).M2 hl
  have hsvR := haf.hsv (!as) a
  unfold svOf at hsvR
  have hb := (abs_le.mp hcmp).2
  have hnR : B.normVal W a ((sp7 S jH).prefixAt pm).toSet = Rv a / B.rawBankVal a := by
    rw [normVal_eq' C, haf.hRv a]
  rw [hnR] at hb
  have key : B.rawBankVal a * (Af a l / B.rawBankVal a - nl a l) -
      B.rawBankVal a * (Af a ((w (!as)).M2 a) / B.rawBankVal a - nl a ((w (!as)).M2 a)) =
      B.rawBankVal a * (((Af a l / B.rawBankVal a - nl a l) -
        (Af a ((w (!as)).M2 a) / B.rawBankVal a - nl a ((w (!as)).M2 a))) -
        (Af a l / B.rawBankVal a - Af a ((w (!as)).M2 a) / B.rawBankVal a)) +
      (Af a l - Af a ((w (!as)).M2 a)) := by
    field_simp; ring
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left hb hrb.le
  have h2 : B.rawBankVal a * (12 * thθ k * (su.cv a / B.rawBankVal a + Rv a / B.rawBankVal a)) =
      12 * thθ k * (su.cv a + Rv a) := by field_simp
  nlinarith

end RetValue

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part Z: Numeric facts of the funded exchange -/

section FNum

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma t0_le_tau : κA k + 12 * thθ k ≤ tauParam k := by
  unfold κA thθ
  rw [tauParam_eq_ypow]
  have h1 : ypow k 100 ≤ ypow k 13 := ypow_anti hk (by norm_num)
  have h2 : ypow k 83 ≤ ypow k 13 := ypow_anti hk (by norm_num)
  have h3 : ypow k 13 ≤ ypow k 12 / 1000 := ypow_succ_le hk 12
  have := ypow_pos hk 12
  linarith

lemma kk_ypow (a : ℕ) : (k : ℝ) ^ 2 * ypow k (a + 2) = ypow k a / 1000000 := by
  have h1 : (k : ℝ) * ypow k (a + 2) = ypow k (a + 1) / 1000 := k_mul_ypow_succ hk (a + 1)
  have h2 : (k : ℝ) * ypow k (a + 1) = ypow k a / 1000 := k_mul_ypow_succ hk a
  calc (k : ℝ) ^ 2 * ypow k (a + 2) = k * (k * ypow k (a + 2)) := by ring
    _ = k * (ypow k (a + 1) / 1000) := by rw [h1]
    _ = (k * ypow k (a + 1)) / 1000 := by ring
    _ = ypow k a / 1000000 := by rw [h2]; ring

lemma eh_small : 16 * (k : ℝ) ^ 2 * (20 * ypow k 498) ≤ κA k / 800 := by
  unfold κA
  have h := kk_ypow hk 496
  have h2 : ypow k 496 ≤ ypow k 100 := ypow_anti hk (by norm_num)
  have h3 := ypow_pos hk 496
  nlinarith

lemma afford_num {g : ℝ} (hg : g ≤ κA k) :
    (k : ℝ) ^ 2 * ((κA k + 12 * thθ k) + 2 * κA k + 2 * (20 * ypow k 498) +
      g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4 := by
  unfold κA thθ at *
  have hk0 := kR_pos hk
  have e1 := kk_ypow hk 98
  have e2 := kk_ypow hk 81
  have e3 := kk_ypow hk 496
  have h1 : ypow k 98 ≤ 1 := ypow_le_one hk 98
  have h2 : ypow k 81 ≤ 1 := ypow_le_one hk 81
  have h3 : ypow k 496 ≤ 1 := ypow_le_one hk 496
  have h4 : ypow k 100 ≤ 1 := ypow_le_one hk 100
  have hgk : (k : ℝ) ^ 2 * (g / (10 * (k : ℝ) ^ 2)) = g / 10 := by field_simp
  have : (k : ℝ) ^ 2 * ((ypow k 100 + 12 * ypow k 83) + 2 * ypow k 100 + 2 * (20 * ypow k 498) +
      g / (10 * (k : ℝ) ^ 2)) = 3 * ((k : ℝ) ^ 2 * ypow k (98 + 2)) +
        12 * ((k : ℝ) ^ 2 * ypow k (81 + 2)) + 40 * ((k : ℝ) ^ 2 * ypow k (496 + 2)) + g / 10 := by
    rw [← hgk]; ring
  rw [this, e1, e2, e3]
  have := ypow_pos hk 100
  linarith

lemma readTol_floor {g runRef poolR : ℝ} (hg : κA k / 800 ≤ g) (hr : poolR / 3 ≤ runRef)
    (hp : 0 < poolR) :
    ypow k 116 ≤ paymentReadTol (tauParam k) (paymentRefTailFrac
      (g / (100 * (k : ℝ) ^ 2) / k) runRef poolR) := by
  unfold paymentReadTol paymentRefTailFrac
  have hk0 := kR_pos hk
  have hτ : min (tauParam k) 1 = ypow k 12 := by
    rw [tauParam_eq_ypow]; exact min_eq_left (ypow_le_one hk 12)
  rw [hτ]
  have hb : ypow k 103 * 10 ≤ min (min (g / (100 * (k : ℝ) ^ 2) / k / 40) (1 / 40))
      (runRef / poolR / 2) := by
    have hy103 : ypow k 103 * 10 ≤ 1 / 40 := by
      have := ypow_le_one hk 103
      have h2 : ypow k 103 ≤ ypow k 2 := ypow_anti hk (by norm_num)
      have h3 : ypow k 2 ≤ ypow k 1 / 1000 := ypow_succ_le hk 1
      have h4 := yB_le hk
      linarith
    refine le_min (le_min ?_ hy103) ?_
    · -- g / (100 k³) / 40 ≥ 10 (1000k)^{-103}
      have e : (k : ℝ) ^ 3 * ypow k 103 = ypow k 100 / 1000000000 := by
        have h1 : (k : ℝ) * ypow k 103 = ypow k 102 / 1000 := k_mul_ypow_succ hk 102
        have h2 : (k : ℝ) * ypow k 102 = ypow k 101 / 1000 := k_mul_ypow_succ hk 101
        have h3 : (k : ℝ) * ypow k 101 = ypow k 100 / 1000 := k_mul_ypow_succ hk 100
        calc (k : ℝ) ^ 3 * ypow k 103 = k * (k * (k * ypow k 103)) := by ring
          _ = k * (k * ypow k 102) / 1000 := by rw [h1]; ring
          _ = k * ypow k 101 / 1000000 := by rw [h2]; ring
          _ = ypow k 100 / 1000000000 := by rw [h3]; ring
      rw [div_div, div_div, le_div_iff₀ (by positivity)]
      unfold κA at hg
      have hrw : ypow k 103 * 10 * (100 * (k : ℝ) ^ 2 * (k * 40)) =
          40000 * ((k : ℝ) ^ 3 * ypow k 103) := by ring
      rw [hrw, e]
      have := ypow_pos hk 100
      linarith
    · rw [div_div, le_div_iff₀ (by positivity)]
      have : ypow k 103 ≤ 1 / 1000 := by
        have h2 : ypow k 103 ≤ ypow k 1 := ypow_anti hk (by norm_num)
        linarith [yB_le hk]
      have h20 : ypow k 103 * 10 * 2 ≤ 1 / 3 := by linarith
      have := mul_le_mul_of_nonneg_right h20 hp.le
      nlinarith
  have e12 : ypow k 116 = ypow k 12 * ypow k 104 := by rw [← ypow_add]
  have e104 : ypow k 104 ≤ ypow k 103 / 1000 := ypow_succ_le hk 103
  rw [e12, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  have h12 := ypow_pos hk 12
  nlinarith [ypow_pos hk 104]

end FNum

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AA: The pass handler is valid -/

section PassSpec

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma payOpenBound_mono (k e : ℕ) {P Q : ℕ} (h : P ≤ Q) : payOpenBound k e P ≤ payOpenBound k e Q := by
  unfold payOpenBound
  have := Nat.mul_le_mul_left (2 * k) h
  have := Nat.mul_le_mul_right k (show 1 + 2 * P ≤ 1 + 2 * Q by omega)
  omega

/-- The query budget of the pass handler. -/
def passBudget (k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (ec Rlen : ℕ) : ℕ :=
  ec + (bkCost G d + (k * 2 + (k * 2 + (k * Rlen + (1 + payOpenBound k G.numEdges 3)))))

lemma host_bk_close (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (i : Fin 7) (jb : Fin k × Fin 2) (a : Fin k)
    (ha : (a, jb.1) ∈ G.edges ∨ (a, d) ∈ G.edges) :
    |(W a).val (sp7 S i).toSet - (W a).val (S.homeBackup jb).toSet| ≤
      5 * lastQ k * su.cv a := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hmem : a ∈ G.readers jb.1 ∪ G.readers d := by
    rcases ha with h | h
    · exact Finset.mem_union_left _ (G.mem_readers.mpr h)
    · exact Finset.mem_union_right _ (G.mem_readers.mpr h)
  have h1 : |B.normVal W a (S.homeBackup jb).toSet - B.normVal W a (sp7 S i).toSet| ≤
      5 * (lastStockParams k m hm1 hmk G r d).e0 S.kind * S.bVal a :=
    home_spec_close hS jb a hmem (Fin.castSucc i)
  have hrb := B.hRawPos a
  have hq0 : 0 < lastQ k := by rw [lastQ_eq_ypow]; exact ypow_pos hk 498
  rw [show (W a).val (sp7 S i).toSet - (W a).val (S.homeBackup jb).toSet =
      -((B.normVal W a (S.homeBackup jb).toSet - B.normVal W a (sp7 S i).toSet) *
        B.rawBankVal a) by
    rw [sub_mul, C.raw_mul_normVal, C.raw_mul_normVal]; ring, abs_neg, abs_mul, abs_of_pos hrb]
  have he0 : (lastStockParams k m hm1 hmk G r d).e0 S.kind ≤ lastQ k := by
    cases S.kind
    · exact hq0.le
    · exact le_rfl
    · exact lastEta_le_lastQ hk
  have hb0 : 0 ≤ S.bVal a := by rw [hS.hbVal]; exact B.normVal_nonneg W a _
  have hcv : S.bVal a * B.rawBankVal a ≤ su.cv a ∨
      (lastStockParams k m hm1 hmk G r d).e0 S.kind = 0 := by
    rcases hc.pre.hC0 with heq | hmemC
    · right; rw [heq]; rfl
    · left
      rw [hS.hbVal, C.raw_mul_normVal, hc.hsu.cv_eq]
      exact (W a).val_mono fun x hx => Set.mem_iUnion₂.mpr ⟨S.C0, hmemC, hx⟩
  have hcv0 : 0 ≤ su.cv a := by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
  rcases hcv with hcv | hcv
  · calc _ ≤ 5 * (lastStockParams k m hm1 hmk G r d).e0 S.kind * S.bVal a * B.rawBankVal a :=
          mul_le_mul_of_nonneg_right h1 hrb.le
      _ = 5 * (lastStockParams k m hm1 hmk G r d).e0 S.kind * (S.bVal a * B.rawBankVal a) := by
          ring
      _ ≤ 5 * lastQ k * su.cv a := by
          have he00 := (lastStockParams k m hm1 hmk G r d).e0_nonneg S.kind
          apply mul_le_mul (by linarith) hcv (by positivity) (by linarith)
  · rw [hcv, mul_zero, zero_mul] at h1
    have : |B.normVal W a (S.homeBackup jb).toSet - B.normVal W a (sp7 S i).toSet| = 0 :=
      le_antisymm h1 (abs_nonneg _)
    rw [this, zero_mul]
    positivity

lemma zip_map_self {α β : Type*} (L : List α) (f : α → β) :
    L.zip (L.map f) = L.map fun x => (x, f x) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

lemma slotListSet_perm {L L' : List CakeSlot} (h : L.Perm L') : slotListSet L = slotListSet L' := by
  ext x; simp only [slotListSet, Set.mem_iUnion]
  exact ⟨fun ⟨S, hS, hx⟩ => ⟨S, h.mem_iff.mp hS, hx⟩, fun ⟨S, hS, hx⟩ => ⟨S, h.mem_iff.mpr hS, hx⟩⟩

theorem passTree_spec (hk2 : 2 ≤ k) (hk0 : 0 < k)
    (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w) (mm : ℕ)
    {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ} {Rv : Fin k → ℝ}
    (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv) {G' : Fin k → CakeSlot}
    (hpf : PassFacts W B G hk d (sp7 S (jT (!as))) (su.sh (!as)) ((sp7 S jH).prefixAt pm).toSet
      (fun i => su.cv i / B.rawBankVal i) G') :
    RWTree.Spec W (ExitPost W G table mm)
      (passBudget k G d (edgeCost G (holdOf (ents (xBase S X hk d su (!as) G'
        ((sp7 S jH).suffixAt pm) (w (!as)).wG)))) R.length)
      (passTree hk hk0 table G r d S X R held A0 su obsF w as v Xa Ya zx zy pm Rv G') := by
  classical
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hRest := restFacts hS C.hbank hc.pre.hX hc.pre.hXsub hc.pre.hXarms
  have hXU := X_used_disj hS hc.pre.hXarms
  have hv := passPieces hc haf hpf.1
  have hrb := B.hRawPos
  unfold passTree passBudget
  dsimp only
  set H := sp7 S jH
  set Ra := H.prefixAt pm
  set Hs := H.suffixAt pm
  set xb := xBase S X hk d su (!as) G' Hs (w (!as)).wG
  set pc := xPiece S (slotMinus (sp7 S (jW as)) Xa) Xa (slotMinus (sp7 S (jSp as)) Ya) Ya
  have hxbd : ∀ t, SlotsDisjoint (holdOf (ents xb) t) := fun t =>
    sublist_append_right_disj (hv.base_disj t)
  refine (readEdges_spec W G _ hxbd).bind fun ob hob => ?_
  refine (readBk_spec W G d S).bind fun bv hbv => ?_
  have hsm1 := readSlots_spec W (slotMinus (sp7 S (jW as)) Xa)
  have hsm2 := readSlots_spec W (slotMinus (sp7 S (jSp as)) Ya)
  rw [show (slotMinus (sp7 S (jW as)) Xa).length = 2 from rfl] at hsm1
  rw [show (slotMinus (sp7 S (jSp as)) Ya).length = 2 from rfl] at hsm2
  refine hsm1.bind fun r1s hr1 => ?_
  refine hsm2.bind fun r2s hr2 => ?_
  refine (readSlots_spec W R).bind fun Rs hRs => ?_
  set baseVal : Fin k → Fin k → ℝ := fun a t => (A0 a t - table a t) + ob a t
  have hbase : ∀ a t, (a, t) ∈ G.edges → baseVal a t =
      (W a).val (slotListSet (held t ++ holdOf (ents xb) t)) := by
    intro a t hat
    simp only [baseVal]
    rw [hc.pre.hA0 a t hat, hob a t hat, val_append_disj (W a) (hv.base_disj t)]
    ring
  set pv := xPV bv (fun a => (r1s a).sum) zx (fun a => (r2s a).sum) zy
  have hpv : PVOk W G d pc pv := by
    refine ⟨fun a jb hab => ?_, fun a i => ?_⟩
    · change bv a jb = (W a).val (slotListSet [S.homeBackup jb])
      rw [slotListSet_singleton]; exact hbv a jb hab
    · fin_cases i
      · change (r1s a).sum = (W a).val (slotListSet (slotMinus (sp7 S (jW as)) Xa))
        rw [hr1 a, val_slotListSet_eq_sum (W a) _ (slotsDisjoint_slotMinus _ _)]
      · change zx a = (W a).val (slotListSet [Xa])
        rw [slotListSet_singleton]; exact haf.hzx a
      · change (r2s a).sum = (W a).val (slotListSet (slotMinus (sp7 S (jSp as)) Ya))
        rw [hr2 a, val_slotListSet_eq_sum (W a) _ (slotsDisjoint_slotMinus _ _)]
      · change zy a = (W a).val (slotListSet [Ya])
        rw [slotListSet_singleton]; exact haf.hzy a
  have hL0 := validOn_own0 (d := d) hv hbase hpv
  have hshort := ret_short hc haf hpf hbase hpv
  -- the paying bank
  have hRaH : Ra.toSet ⊆ H.toSet := H.prefixAt_subset pm
  have hHU : H.toSet ⊆ slotListSet (usedList S) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨H, mem_usedList.mpr (Or.inl ⟨jH, rfl⟩), hx⟩
  have hRX : slotListSet R ⊆ slotListSet X := hc.pre.cover ▸ Set.subset_union_right
  have hRaR : Disjoint Ra.toSet (slotListSet R) :=
    ((hXU.mono_left hRX).mono_right (hRaH.trans hHU)).symm
  have hremd : SlotsDisjoint (Ra :: R) := by
    refine List.pairwise_cons.mpr ⟨fun T hT => hRaR.mono_right fun x hx =>
      Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩, hc.pre.hRdisj⟩
  have hremset : slotListSet (Ra :: R) = Ra.toSet ∪ slotListSet R := slotListSet_cons _ _
  have hremval : ∀ a, (W a).val (slotListSet (Ra :: R)) = su.cv a + Rv a := by
    intro a
    rw [hremset, (W a).val_union_disjoint hRaR (measurableSet_slotListSet _), ← haf.hRv a,
      hc.hsu.cv_eq a]; ring
  have hout : (⋃ t, slotListSet ((ownedLayout (fun t => held t ++ holdOf (ents xb) t) pc
      (xOwn0 d) baseVal pv).hold t)) = Set.Ioc 0 1 \ (slotListSet R ∪ Ra.toSet) := hL0.2.2.1
  have hHsub : H.toSet ⊆ Set.Ioc 0 1 := sp7_sub hS C jH
  have hRsub : slotListSet R ⊆ Set.Ioc 0 1 := hRX.trans hc.pre.hXsub
  have hcover : (⋃ t, slotListSet ((ownedLayout (fun t => held t ++ holdOf (ents xb) t) pc
      (xOwn0 d) baseVal pv).hold t)) ∪ slotListSet (Ra :: R) = Set.Ioc 0 1 := by
    rw [hout, hremset]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact h
      · exact hHsub (hRaH h)
      · exact hRsub h
    · intro hx
      by_cases h1 : x ∈ slotListSet R
      · exact Or.inr (Or.inr h1)
      · by_cases h2 : x ∈ Ra.toSet
        · exact Or.inr (Or.inl h2)
        · exact Or.inl ⟨hx, fun h => h.elim h1 h2⟩
  have hdisj : ∀ t, Disjoint (slotListSet ((ownedLayout (fun t => held t ++ holdOf (ents xb) t) pc
      (xOwn0 d) baseVal pv).hold t)) (slotListSet (Ra :: R)) := by
    intro t
    refine Disjoint.mono_left (hL0.hold_subset t) ?_
    rw [hremset, Set.disjoint_iff]
    rintro x ⟨⟨-, hx⟩, hx'⟩
    exact hx (hx'.elim Or.inr Or.inl)
  have hremVals : ∀ a, Rv a :: Rs a = (Ra :: R).map fun s => (W a).val s.toSet := by
    intro a; rw [List.map_cons, hRs a, ← haf.hRv a]
  have hlen : (Ra :: R).length ≤ (1000 * (k + 2)) ^ 10 := by
    have := hc.pre.hRlen
    simp only [List.length_cons]
    calc R.length + 1 ≤ 3 := by omega
      _ ≤ 1000 * (k + 2) := by omega
      _ ≤ (1000 * (k + 2)) ^ 10 := Nat.le_self_pow (by norm_num) _
  have hM2 := (hc.hw (!as)).M2_perf
  have hshortτ : ∀ a, G.rowShortfall (fun a t => table a t + (ownedLayout
      (fun t => held t ++ holdOf (ents xb) t) pc (xOwn0 d) baseVal pv).tbl a t)
      (w (!as)).M2 a ≤ tauParam k * (W a).val (slotListSet (Ra :: R)) := by
    intro a
    rw [hremval a]
    refine (hshort a).trans (mul_le_mul_of_nonneg_right (t0_le_tau hk) ?_)
    have h1 : 0 ≤ su.cv a := by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
    have h2 : 0 ≤ Rv a := by rw [haf.hRv]; exact (W a).val_nonneg _
    linarith
  have hpreS : ∀ a b, (a, b) ∈ G.edges → table a b + (ownedLayout
      (fun t => held t ++ holdOf (ents xb) t) pc (xOwn0 d) baseVal pv).tbl a b =
      table a b + (W a).val (slotListSet ((ownedLayout
        (fun t => held t ++ holdOf (ents xb) t) pc (xOwn0 d) baseVal pv).hold b)) := by
    intro a b hab; rw [hL0.2.2.2 a b hab]; rfl
  by_cases hnull : ∃ a, su.cv a + Rv a = 0
  · rw [ite_eq_left hnull]
    obtain ⟨a₀, ha₀⟩ := hnull
    refine .pure ⟨?_, trivial⟩
    refine zeroRefund_valid W C.hk (Set.Ioc 0 1) G table _ (Ra :: R) _ _ G _ .null hL0.1 hremd
      hL0.2.1 hdisj hcover hremVals hpreS subset_rfl (fun a b hab hn => absurd hab hn) hM2
      hshortτ ?_ hlen
    refine nullEv_valid W G hremd (i₀ := a₀) (i₁ := v) ?_ ?_
    · rw [hremval, ha₀]
    · rw [hremval]
      have h1 : 0 ≤ su.cv v := by rw [hc.hsu.cv_eq]; exact (W v).val_nonneg _
      linarith [haf.hvpos]
  rw [ite_eq_right hnull]
  have hPpos : ∀ a, 0 < su.cv a + Rv a := by
    intro a
    have h1 : 0 ≤ su.cv a := by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
    have h2 : 0 ≤ Rv a := by rw [haf.hRv]; exact (W a).val_nonneg _
    rcases (add_nonneg h1 h2).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨a, h.symm⟩ hnull
  by_cases hm : Rv v ≤ (su.cv v + Rv v) / 4
  · rw [ite_eq_left hm]
    refine .pure ⟨?_, trivial⟩
    have hex : ∃ i, fillTol k * su.cv i < svOf G A0 obsF w (!as) i := hc.hfail (!as)
    rw [dite_eq_left hex]
    set i₀ := Classical.choose hex
    have hi₀ := Classical.choose_spec hex
    have hsum : ∀ a, ∑ j ∈ (Finset.univ.filter fun j : Fin (Ra :: R).length => j.val < 1),
        (W a).val ((Ra :: R).get j).toSet = Rv a := by
      intro a
      rw [Finset.sum_filter]
      have h := sum_ite_lt_get_append (fun s => (W a).val s.toSet) [Ra] R
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton] at h
      rw [haf.hRv a]; exact h
    refine measuredExit_valid W id C.hk (Set.Ioc 0 1) G table _ (Ra :: R) _ _ _ _ (1 / 4) i₀ v
      hL0.1 hremd hL0.2.1 hdisj hcover hremVals hpreS hM2 hshortτ
      (fun a => by rw [hremval]; exact hPpos a) ?_ ?_ hlen
    · have h1 : ypow k 19000 ≤ ypow k 1 := ypow_anti hk (by norm_num)
      have h2 := yB_le hk
      have h3 : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = ypow k 19000 := by
        rw [← gapThr_eq]; unfold gapThr; rfl
      rw [h3]; linarith
    · rw [hsum, hsum, hremval, hremval]
      have hcv : 0 ≤ su.cv i₀ := by rw [hc.hsu.cv_eq]; exact (W i₀).val_nonneg _
      have hsv := haf.hsv (!as) i₀
      have hft : κA k ≤ fillTol k := by
        rw [fillTol_eq]; unfold κA; exact ypow_anti hk (by norm_num)
      have hκ := κA_pos hk
      have hlt : su.cv i₀ < Rv i₀ := by
        by_contra hge
        push Not at hge
        have h1 : κA k * Rv i₀ ≤ fillTol k * su.cv i₀ := by
          calc κA k * Rv i₀ ≤ κA k * su.cv i₀ := mul_le_mul_of_nonneg_left hge hκ.le
            _ ≤ fillTol k * su.cv i₀ := mul_le_mul_of_nonneg_right hft hcv
        linarith
      have hP0 := hPpos i₀
      have hPv := hPpos v
      have hs1 : 1 / 2 < Rv i₀ / (su.cv i₀ + Rv i₀) := by
        rw [lt_div_iff₀ hP0]; linarith
      have hs2 : Rv v / (su.cv v + Rv v) ≤ 1 / 4 := by
        rw [div_le_iff₀ hPv]; linarith
      simp only [id]
      rw [abs_of_pos (by linarith)]
      linarith
  rw [ite_eq_right hm]
  -- the funded exchange
  have hzip : (Ra :: R).zip (Rv r :: Rs r) = (Ra :: R).map fun s => (s, (W r).val s.toSet) := by
    rw [hremVals r, zip_map_self]
  set runSlot := bestSlot ((Ra :: R).zip (Rv r :: Rs r))
  obtain ⟨p, hp, hbest, hmax⟩ := bestSlot_spec ((Ra :: R).zip (Rv r :: Rs r))
    (by rw [hzip]; simp)
  rw [hzip] at hp hmax
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hp
  have hrun : runSlot = s₀ := hbest
  have hmem : runSlot ∈ Ra :: R := hrun ▸ hs₀
  have hperm : (Ra :: R).Perm (runSlot :: (Ra :: R).erase runSlot) := List.perm_cons_erase hmem
  have hpd : SlotsDisjoint (runSlot :: (Ra :: R).erase runSlot) :=
    hremd.perm hperm fun h => Disjoint.symm h
  have hpset : slotListSet (runSlot :: (Ra :: R).erase runSlot) = slotListSet (Ra :: R) :=
    (slotListSet_perm hperm).symm
  have hmaxv : ∀ q ∈ Ra :: R, (W r).val q.toSet ≤ (W r).val runSlot.toSet := by
    intro q hq
    have := hmax (q, (W r).val q.toSet) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [hrun]
    simpa [abs_of_nonneg ((W r).val_nonneg _)] using this
  have hrunge : (su.cv r + Rv r) / 3 ≤ (W r).val runSlot.toSet := by
    rw [← hremval r, val_slotListSet_eq_sum (W r) _ hremd]
    have hlen3 : (Ra :: R).length ≤ 3 := by have := hc.pre.hRlen; simp; omega
    have hle := List.sum_le_length_nsmul ((Ra :: R).map fun s => (W r).val s.toSet)
      ((W r).val runSlot.toSet) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hmaxv q hq)
    rw [List.length_map, nsmul_eq_mul] at hle
    have h0 := (W r).val_nonneg runSlot.toSet
    have : ((Ra :: R).length : ℝ) ≤ 3 := by exact_mod_cast hlen3
    nlinarith
  refine (readList_spec W r [runSlot]).bind fun rr hrr => ?_
  have hrr' : rr.sum = (W r).val runSlot.toSet := by rw [hrr]; simp
  -- the funded input
  have hcvv : ∀ a, 0 ≤ su.cv a := fun a => by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
  have hRv0 : ∀ a, 0 ≤ Rv a := fun a => by rw [haf.hRv]; exact (W a).val_nonneg _
  have hκ := κA_pos hk
  have hzv : 0 < |zx v - zy v| := by
    by_contra hneg
    push Not at hneg
    have h0 : |zx v - zy v| = 0 := le_antisymm hneg (abs_nonneg _)
    have h1 := haf.hv200
    rw [h0, mul_zero] at h1
    linarith [haf.hvpos]
  have hgge : κA k / 800 ≤ |zx v - zy v| / (su.cv v + Rv v) := by
    rw [le_div_iff₀ (hPpos v)]
    have h1 := haf.hv200
    have h2 : (su.cv v + Rv v) < 4 * Rv v := by
      have := le_of_not_ge hm; linarith
    have h3 : κA k * Rv v ≤ 200 * |zx v - zy v| := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      rwa [← mul_assoc, ← mul_assoc, mul_comm (κA k) 200, mul_assoc 200, mul_inv_cancel₀ hκ.ne',
        mul_one] at this
    nlinarith
  have hgle : |zx v - zy v| / (su.cv v + Rv v) ≤ κA k := by
    rw [div_le_iff₀ (hPpos v)]
    have := haf.hz v
    nlinarith [hcvv v]
  have hylr : zx r = zy r := by
    rw [haf.hzx, haf.hzy]
    have := haf.hXYr
    rw [normVal_eq' C, normVal_eq' C, div_eq_div_iff (hrb r).ne' (hrb r).ne'] at this
    exact mul_right_cancel₀ (hrb r).ne' this
  have hq0 : 0 < lastQ k := by rw [lastQ_eq_ypow]; exact ypow_pos hk 498
  have hothers : ((Ra :: R).erase runSlot).length = R.length := by
    rw [List.length_erase_of_mem hmem]; simp
  have hR2 := hc.pre.hRlen
  have hbig : ∀ n : ℕ, n ≤ 1000 * (k + 2) → n ≤ (1000 * (k + 2)) ^ 10 := fun n hn =>
    hn.trans (Nat.le_self_pow (by norm_num) _)
  have hrunge' : (su.cv r + Rv r) / 3 ≤ rr.sum := hrr' ▸ hrunge
  have hrt := readTol_floor hk hgge hrunge' (hPpos r)
  have hy116 : ypow k 19000 * 4 ≤ ypow k 116 := by
    have h1 : ypow k 19000 ≤ ypow k 117 := ypow_anti hk (by norm_num)
    have h2 : ypow k 117 ≤ ypow k 116 / 1000 := ypow_succ_le hk 116
    have := ypow_pos hk 116
    linarith
  refine ((fundedExchangeOpen_specE W hk0 _ (bankSet := Set.Ioc 0 1)
    (outside := Set.Ioc 0 1 \ (slotListSet R ∪ Ra.toSet)) (t₀ := κA k + 12 * thθ k)
    (ymax := κA k) (e_h := 20 * lastQ k) ?_ ?_ ?_).mono_post fun out hout => ?_).mono_budget ?_
  · refine
      { hk2 := hk2
        pool_disj := hpd
        poolVal_eq := fun a => by
          show su.cv a + Rv a = (W a).val (slotListSet (runSlot :: (Ra :: R).erase runSlot))
          rw [hpset, hremval]
        pool_pos := hPpos
        runRef_eq := by show rr.sum = (W r).val runSlot.toSet; exact hrr'
        runRef_pos := by
          show 0 < rr.sum; rw [hrr']
          have := hPpos r
          linarith
        out_disj := by
          show Disjoint _ (slotListSet (runSlot :: (Ra :: R).erase runSlot))
          rw [hpset, hremset, Set.disjoint_iff]
          rintro x ⟨⟨-, hx⟩, hx'⟩
          exact hx (hx'.elim Or.inr Or.inl)
        out_cover := by
          show _ ∪ slotListSet (runSlot :: (Ra :: R).erase runSlot) = _
          rw [hpset, ← hout]; exact hcover
        L₀_valid := hL0
        M₀_perfect := hM2
        t₀_nonneg := by have := thθ_pos hk; positivity
        t₀_le := t0_le_tau hk
        M₀_short := fun a => hshort a
        g_pos := by show 0 < |zx v - zy v| / (su.cv v + Rv v); exact div_pos hzv (hPpos v)
        range := by
          show ∃ i₁ i₂, |zx v - zy v| / (su.cv v + Rv v) ≤
            (zy i₂ - zx i₂) / (su.cv i₂ + Rv i₂) - (zy i₁ - zx i₁) / (su.cv i₁ + Rv i₁)
          by_cases hs : 0 ≤ zy v - zx v
          · refine ⟨r, v, ?_⟩
            rw [hylr, sub_self, zero_div, sub_zero, abs_sub_comm, abs_of_nonneg hs]
          · refine ⟨v, r, ?_⟩
            have hs' : 0 < zx v - zy v := by push Not at hs; linarith
            rw [hylr, sub_self, zero_div, zero_sub, abs_of_pos hs']
            apply le_of_eq; ring
        y_le := fun a => by
          show |(zy a - zx a) / (su.cv a + Rv a)| ≤ κA k
          rw [abs_div, abs_of_pos (hPpos a), div_le_iff₀ (hPpos a), abs_sub_comm]
          have := haf.hz a
          nlinarith [hcvv a]
        install_valid := fun j l _ => validOn_own1 hv hbase hpv j l
        install_err := fun j l hjl a t hat => by
          refine xErr _ S _ Xa _ Ya baseVal bv (fun a => (r1s a).sum) zx (fun a => (r2s a).sum)
            zy (fun a => su.cv a + Rv a) d hjl a t (hPpos a) ?_ ?_ (by positivity)
          · intro htj
            have hab : (a, j) ∈ G.edges ∨ (a, d) ∈ G.edges := by
              rcases htj with rfl | rfl
              · exact Or.inl hat
              · exact Or.inr hat
            have h1 := host_bk_close hc (jW as) (j, 0) a hab
            rw [hr1 a, ← val_slotListSet_eq_sum (W a) _ (slotsDisjoint_slotMinus _ _), haf.hzx a,
              val_slotMinus_add (W a) haf.hX, hbv a (j, 0) hab]
            calc _ ≤ 5 * lastQ k * su.cv a := h1
              _ ≤ 20 * lastQ k / 4 * (su.cv a + Rv a) := by nlinarith [hRv0 a]
          · intro htl
            have hab : (a, l) ∈ G.edges ∨ (a, d) ∈ G.edges := by
              rcases htl with rfl | rfl
              · exact Or.inl hat
              · exact Or.inr hat
            have h1 := host_bk_close hc (jSp as) (l, 0) a hab
            rw [hr2 a, ← val_slotListSet_eq_sum (W a) _ (slotsDisjoint_slotMinus _ _), haf.hzy a,
              val_slotMinus_add (W a) haf.hY, hbv a (l, 0) hab]
            calc _ ≤ 5 * lastQ k * su.cv a := h1
              _ ≤ 20 * lastQ k / 4 * (su.cv a + Rv a) := by nlinarith [hRv0 a]
        e_h_nonneg := by positivity
        e_h_small := by
          show 16 * (k : ℝ) ^ 2 * (20 * lastQ k) ≤ |zx v - zy v| / (su.cv v + Rv v)
          rw [lastQ_eq_ypow]; exact (eh_small hk).trans hgge
        afford := by
          show (k : ℝ) ^ 2 * ((κA k + 12 * thθ k) + 2 * κA k + 2 * (20 * lastQ k) +
            |zx v - zy v| / (su.cv v + Rv v) / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4
          rw [lastQ_eq_ypow]; exact afford_num hk hgle
        gap_floor := by
          have hgz : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = ypow k 19000 := by
            rw [← gapThr_eq]; unfold gapThr; rfl
          rw [hgz]
          refine le_trans ?_ hrt
          have := ypow_pos hk 19000; linarith
        len := by
          show 1 + (((Ra :: R).erase runSlot).length + 1 + k) ≤ _
          rw [hothers]; exact hbig _ (by omega) }
  · have hgz : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = ypow k 19000 := by
      rw [← gapThr_eq]; unfold gapThr; rfl
    show _ ≤ _ / ((((Ra :: R).erase runSlot).length : ℝ) + 2)
    rw [hgz, hothers, le_div_iff₀ (by positivity)]
    have h4 : (R.length : ℝ) + 2 ≤ 4 := by
      have : (R.length : ℝ) ≤ 2 := by exact_mod_cast hR2
      linarith
    have h5 := ypow_pos hk 19000
    clear hgz
    have h6 : ypow k 19000 * ((R.length : ℝ) + 2) ≤ ypow k 19000 * 4 :=
      mul_le_mul_of_nonneg_left h4 h5.le
    exact h6.trans (hy116.trans hrt)
  · show 1 + 2 * (((Ra :: R).erase runSlot).length + 1) ≤ _
    rw [hothers]; exact hbig _ (by omega)
  · refine ⟨hout.1, ?_⟩
    cases out with
    | continuation g tl tv G'' ns M' => exact Or.inr hout.2
    | completion => trivial
    | division => trivial
  · show payOpenBound k G.numEdges (((Ra :: R).erase runSlot).length + 1) ≤ _
    rw [hothers]; exact payOpenBound_mono k _ (by omega)

end PassSpec

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AB: Lemma A.2 after a failed rebalancing -/

section ConstRefund

variable {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}

/-- A division with constant refund rates per title, with any valid evidence. -/
theorem constRefund_valid (W : Fin k → CakeValuation) (bankSet : Set ℝ)
    (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ)
    (ev : UnitEvidence k rem.length)
    (hpre : ∀ b, SlotsDisjoint (preGrants b)) (hrem : SlotsDisjoint rem)
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem))
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet)
    (hremVals : ∀ a, remVals a = rem.map (fun s => (W a).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G.edges →
      preScores a b = scores a b + (W a).val (slotListSet (preGrants b)))
    (hρ : ∀ b, 0 ≤ ρ b)
    (hw_lo : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star) (hw : w_star ≤ 1 - ∑ b : Fin k, ρ b)
    (hcard : (Finset.univ.filter fun b : Fin k => ρ b ≠ 0).card ≤ 2 * H_levels k + 4)
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall
        (fun a' b' => preScores a' b' + ρ b' * (W a').val (slotListSet rem)) M a ≤
      tauParam k * ((1 - ∑ b : Fin k, ρ b) * (W a).val (slotListSet rem)))
    (hev : UnitEvidence.Valid W id G rem (fun b _ => ρ b) ev)
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid W id bankSet G scores
      (.division preGrants rem remVals preScores G M (fun b _ => ρ b) w_star ev) := by
  have hres : ∀ a, slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W a) =
      (1 - ∑ b : Fin k, ρ b) * (W a).val (slotListSet rem) :=
    fun a => slotStepIntegral_const hrem _ _
  refine ⟨hpre, hrem, hpw, hdisj, hcover, hremVals, hpreScores, subset_rfl, ?_, fun b _ => hρ b,
    hw_lo, fun _ => hw, ?_, hM, fun a => ?_, hev, hlen⟩
  · intro a b hab hnot; exact absurd hab hnot
  · refine le_trans (Finset.card_le_card fun b hb => ?_) hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨_, hr⟩ := hb
    exact hr
  · have hfun : (fun a' b' => preScores a' b' + slotStepIntegral rem (fun _ => ρ b') (W (id a'))) =
        (fun a' b' => preScores a' b' + ρ b' * (W a').val (slotListSet rem)) := by
      funext a' b'; rw [slotStepIntegral_const hrem]; rfl
    change G.rowShortfall (fun a' b' => preScores a' b' +
      slotStepIntegral rem (fun _ => ρ b') (W (id a'))) M a ≤
      tauParam k * slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W (id a))
    rw [hfun, hres]; exact hshort a

/-- Evidence of a measured division with constant refunds, by the share of one unspent slot. -/
lemma constRefund_measured (W : Fin k → CakeValuation) {rem : List CakeSlot} (hrem : SlotsDisjoint rem)
    (ρ : Fin k → ℝ) (hΔ : 0 < 1 - ∑ b : Fin k, ρ b) (hpos : ∀ a, 0 < (W a).val (slotListSet rem))
    (S : Finset (Fin rem.length)) {r_range : ℝ} (i₁ i₂ : Fin k)
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hr_gap : r_range ≤
      |(∑ r ∈ S, (W i₁).val (rem.get r).toSet) / (W i₁).val (slotListSet rem) -
        (∑ r ∈ S, (W i₂).val (rem.get r).toSet) / (W i₂).val (slotListSet rem)|) :
    UnitEvidence.Valid W id G rem (fun b _ => ρ b)
      (.measured (indicatorStep rem S) r_range i₁ i₂) := by
  have hres : ∀ a, slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W a) =
      (1 - ∑ b : Fin k, ρ b) * (W a).val (slotListSet rem) :=
    fun a => slotStepIntegral_const hrem _ _
  have hmeas : ∀ a, slotStepIntegral rem
      (fun r => (1 - ∑ b : Fin k, ρ b) * indicatorStep rem S r) (W a) =
      (1 - ∑ b : Fin k, ρ b) * ∑ r ∈ S, (W a).val (rem.get r).toSet :=
    fun a => slotStepIntegral_const_mul_indicator _ _ _
  refine ⟨fun a => ?_, fun r => ?_, hr_lo, ?_⟩
  · change 0 < slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W a)
    rw [hres]; exact mul_pos hΔ (hpos a)
  · unfold indicatorStep; split_ifs <;> norm_num
  · change r_range ≤ |slotStepIntegral rem (fun r => (1 - ∑ b : Fin k, ρ b) *
        indicatorStep rem S r) (W i₁) / slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W i₁) -
      slotStepIntegral rem (fun r => (1 - ∑ b : Fin k, ρ b) * indicatorStep rem S r) (W i₂) /
        slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W i₂)|
    rw [hmeas, hmeas, hres, hres, mul_div_mul_left _ _ hΔ.ne', mul_div_mul_left _ _ hΔ.ne']
    exact hr_gap

/-- Null evidence with constant refunds. -/
lemma constRefund_null (W : Fin k → CakeValuation) {rem : List CakeSlot} (hrem : SlotsDisjoint rem)
    (ρ : Fin k → ℝ) (hΔ : 0 < 1 - ∑ b : Fin k, ρ b) {i₀ i₁ : Fin k}
    (h0 : (W i₀).val (slotListSet rem) = 0) (h1 : 0 < (W i₁).val (slotListSet rem)) :
    UnitEvidence.Valid W id G rem (fun b _ => ρ b) .null := by
  have hres : ∀ a, slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W a) =
      (1 - ∑ b : Fin k, ρ b) * (W a).val (slotListSet rem) :=
    fun a => slotStepIntegral_const hrem _ _
  refine ⟨⟨i₀, ?_⟩, ⟨i₁, ?_⟩⟩
  · change slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W i₀) = 0
    rw [hres, h0, mul_zero]
  · change 0 < slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (W i₁)
    rw [hres]; exact mul_pos hΔ h1

end ConstRefund

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AC: The source layout after a failed rebalancing

After a failed rebalancing we return to the source layout `as`, where the depot holds both the
anchor host and the other shell slot whole. We remove the anchor `Ra` from the anchor host and the
crop `Q` from the other shell slot, and move the two cropped hosts to the titles matched with the
two minimizers of the crop shares, sending their first and second backups to the depot. -/

section FailDefs

variable {k : ℕ}

/-- Index type of the movable pieces after a failed rebalancing: the backups and two hosts. -/
abbrev FI (k : ℕ) := (Fin k × Fin 2) ⊕ Fin 2

/-- The movable pieces: the backups, the cropped anchor host and the cropped shell slot. -/
def fPiece {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (h₀ h₁ : List CakeSlot) :
    FI k → List CakeSlot
  | .inl jb => [S.homeBackup jb]
  | .inr i => ![h₀, h₁] i

/-- Owners of the pieces: the first backup of `tx` and the second backup of `ty` at the depot, the
anchor host at `tx` and the shell slot at `ty`. -/
def fOwn (d tx ty : Fin k) : FI k → Fin k
  | .inl jb => if (jb.2 = 0 ∧ jb.1 = tx) ∨ (jb.2 = 1 ∧ jb.1 = ty) then d else jb.1
  | .inr i => ![tx, ty] i

/-- Recorded values of the pieces. -/
def fPV (bv : Fin k → Fin k × Fin 2 → ℝ) (h₀ h₁ : Fin k → ℝ) : Fin k → FI k → ℝ
  | a, .inl jb => bv a jb
  | a, .inr i => ![h₀ a, h₁ a] i

/-- The blocks of the source layout `a` that stay put: everything except the backups, the other
shell slot and the anchor host. -/
noncomputable def fBase {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (X : List CakeSlot)
    (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool) (wG : Fin k → CakeSlot) :
    List (HKey × List (Ent k)) :=
  [(.pub (jT a), gridEnts (tOrd hk d) (su.sh a)),
   (.base, gridEnts (Equiv.refl (Fin k)) su.baseG),
   (.pub (jSp !a), entsAt d [sp7 S (jSp !a)]),
   (.pub (jSp a), entsAt d [sp7 S (jSp a)]),
   (.pub (jW !a), entsAt d [sp7 S (jW !a)]),
   (.rest, entsAt d (restList S X)),
   (.pub (jW a), gridEnts (Equiv.refl (Fin k)) wG)]

lemma holdOf_fBase {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (X : List CakeSlot)
    (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool) (wG : Fin k → CakeSlot) (t : Fin k) :
    holdOf (ents (fBase S X hk d su a wG)) t =
      [su.sh a ((tOrd hk d).symm t), su.baseG t] ++
        (if d = t then [sp7 S (jSp !a), sp7 S (jSp a), sp7 S (jW !a)] ++ restList S X
          else []) ++ [wG t] := by
  unfold fBase
  simp only [holdOf_ents_cons, ents_nil, holdOf_nil, holdOf_gridEnts, holdOf_entsAt,
    List.append_nil, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : d = t
  · simp only [h, ite_true]; simp
  · simp only [h, ite_false]; simp

end FailDefs

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

section FailGeo

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

theorem failPieces (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (as : Bool) (pm : ℝ) {Q : CakeSlot} (hQ : Q.toSet ⊆ (sp7 S (jT (!as))).toSet) :
    PiecesValid (Set.Ioc 0 1 \ slotListSet ((sp7 S jH).prefixAt pm :: Q :: R))
      (fun t => held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t)
      (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q)) := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hRest := restFacts hS C.hbank hc.pre.hX hc.pre.hXsub hc.pre.hXarms
  have hXU := X_used_disj hS hc.pre.hXarms
  have hhost := hostSet_pairwise hS hRest
  set H := sp7 S jH
  set Ra := H.prefixAt pm
  set Hs := H.suffixAt pm
  set T := sp7 S (jT (!as))
  set fb := fBase S X hk d su as (w as).wG
  have hsub : ∀ b ∈ fb, ∀ e ∈ b.2, e.slot.toSet ⊆ hostSet S X b.1 := by
    intro b hb e he
    simp only [fb, fBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact (hc.hsu.sh_part as).subset_shell j
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact hc.hsu.base_part.subset_shell j
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · exact entsAt_single_sub _ _ e he
    · change e.slot.toSet ⊆ slotListSet (restList S X)
      have hm : e.slot ∈ slotsOf (entsAt d (restList S X)) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [slotsOf_entsAt] at hm
      exact fun x hx => Set.mem_iUnion₂.mpr ⟨e.slot, hm, hx⟩
    · obtain ⟨j, rfl⟩ := mem_gridEnts.mp he; exact (hc.hw as).wG_part.subset_shell j
  have hkeys : (fb.map Prod.fst).Nodup := by
    simp only [fb, fBase, List.map_cons, List.map_nil]
    cases as <;> decide
  have hfbd : SlotsDisjoint (slotsOf (ents fb)) := by
    refine slotsDisjoint_blocks (hostSet S X) hhost fb hkeys (fun b hb => ?_) hsub
    simp only [fb, fBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slotsDisjoint_gridEnts _ (hc.hsu.sh_part as).pairwise_disjoint
    · exact slotsDisjoint_gridEnts _ hc.hsu.base_part.pairwise_disjoint
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · exact entsAt_single_disj _ _
    · rw [slotsOf_entsAt]; exact hRest.disj
    · exact slotsDisjoint_gridEnts _ (hc.hw as).wG_part.pairwise_disjoint
  have hheldX : ∀ t, slotListSet (held t) ⊆ slotListSet X := fun t =>
    (Set.subset_iUnion (fun t' => slotListSet (held t')) t).trans
      (hc.pre.cover ▸ Set.subset_union_left)
  have hpubU : ∀ i : Fin 7, (sp7 S i).toSet ⊆ slotListSet (usedList S) := fun i x hx =>
    Set.mem_iUnion₂.mpr ⟨sp7 S i, mem_usedList.mpr (Or.inl ⟨i, rfl⟩), hx⟩
  have hfbU : slotListSet (slotsOf (ents fb)) ⊆ slotListSet (usedList S) ∪
      slotListSet (restList S X) := by
    refine (slotListSet_ents_sub hsub).trans (Set.iUnion₂_subset fun b hb => ?_)
    simp only [fb, fBase, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hpubU _).trans Set.subset_union_left
    · have hb : S.baseRemainder.toSet ⊆ slotListSet (usedList S) := fun x hx =>
        Set.mem_iUnion₂.mpr ⟨S.baseRemainder, mem_usedList.mpr (Or.inr (Or.inl rfl)), hx⟩
      exact hb.trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact (hpubU _).trans Set.subset_union_left
    · exact Set.subset_union_right
    · exact (hpubU _).trans Set.subset_union_left
  have hXfb : Disjoint (slotListSet X) (slotListSet (slotsOf (ents fb))) :=
    Disjoint.mono_right hfbU (Disjoint.union_right hXU hRest.disjX.symm)
  have hheld_hold : ∀ t t', Disjoint (slotListSet (held t)) (slotListSet (holdOf (ents fb) t')) :=
    fun t t' => (hXfb.mono_left (hheldX t)).mono_right (holdOf_subset _ t')
  -- the pieces lie in the backups, the anchor host and the other shell slot
  have hbk1 : ∀ jb, (S.homeBackup jb).toSet ⊆ slotListSet (bkList S) := fun jb x hx =>
    Set.mem_iUnion₂.mpr ⟨S.homeBackup jb, mem_bkList.mpr ⟨jb.1, jb.2, rfl⟩, hx⟩
  have hp1 : slotListSet (slotMinus T Q) = T.toSet \ Q.toSet := slotListSet_slotMinus _ _
  have hHsH : Hs.toSet ⊆ H.toSet := H.suffixAt_subset pm
  have hpcU : ∀ i, slotListSet (fPiece S [Hs] (slotMinus T Q) i) ⊆
      hostSet S X .bk ∪ hostSet S X (.pub jH) ∪ hostSet S X (.pub (jT (!as))) := by
    intro i
    rcases i with jb | i
    · rw [show fPiece S [Hs] (slotMinus T Q) (.inl jb) = [S.homeBackup jb] from rfl,
        slotListSet_singleton]
      exact (hbk1 jb).trans (Set.subset_union_left.trans Set.subset_union_left)
    · fin_cases i
      · intro x hx
        change x ∈ slotListSet [Hs] at hx
        rw [slotListSet_singleton] at hx
        exact Or.inl (Or.inr (hHsH hx))
      · intro x hx
        change x ∈ slotListSet (slotMinus T Q) at hx
        rw [hp1] at hx
        exact Or.inr hx.1
  have hfb_pc : ∀ i, Disjoint (slotListSet (slotsOf (ents fb)))
      (slotListSet (fPiece S [Hs] (slotMinus T Q) i)) := by
    intro i
    refine Disjoint.mono_right (hpcU i) (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    all_goals refine ents_disj_host hS hRest hsub ?_
    all_goals simp only [fb, fBase, List.map_cons, List.map_nil]
    all_goals cases as <;> decide
  have hX_pc : ∀ i, Disjoint (slotListSet X) (slotListSet (fPiece S [Hs] (slotMinus T Q) i)) := by
    intro i
    refine Disjoint.mono_right (hpcU i) (Disjoint.mono_right ?_ hXU)
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · intro x hx
      unfold usedList; rw [slotListSet_append]; exact Or.inr hx
    · exact hpubU jH
    · exact hpubU (jT (!as))
  have hHT : Disjoint H.toSet T.toSet :=
    hhost (by cases as <;> decide : HKey.pub jH ≠ .pub (jT (!as)))
  have hHbk : Disjoint (slotListSet (bkList S)) H.toSet := hhost (by simp : HKey.bk ≠ .pub jH)
  have hTbk : Disjoint (slotListSet (bkList S)) T.toSet :=
    hhost (by simp : HKey.bk ≠ .pub (jT (!as)))
  have hpiece0 : slotListSet (fPiece S [Hs] (slotMinus T Q) (.inr 0)) = Hs.toSet := by
    change slotListSet [Hs] = _; rw [slotListSet_singleton]
  have hpiece1 : slotListSet (fPiece S [Hs] (slotMinus T Q) (.inr 1)) = T.toSet \ Q.toSet := by
    change slotListSet (slotMinus T Q) = _; rw [hp1]
  have hpieceH : ∀ i : Fin 2, slotListSet (fPiece S [Hs] (slotMinus T Q) (.inr i)) ⊆
      H.toSet ∪ T.toSet := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · rw [hpiece0]; exact hHsH.trans Set.subset_union_left
    · rw [hpiece1]; exact Set.sdiff_subset.trans Set.subset_union_right
  refine ⟨fun t => slotsDisjoint_append (hc.pre.held_disj t) (slotsDisjoint_holdOf hfbd t)
      (hheld_hold t t), ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    exact Disjoint.union_left (Disjoint.union_right (hc.pre.held_cross hne) (hheld_hold t₁ t₂))
      (Disjoint.union_right (hheld_hold t₂ t₁).symm (holdOf_cross hfbd hne))
  · intro i
    rcases i with jb | i
    · exact List.pairwise_singleton _ _
    · fin_cases i
      · exact List.pairwise_singleton _ _
      · exact slotsDisjoint_slotMinus _ _
  · intro i₁ i₂ hne
    rcases i₁ with jb | i <;> rcases i₂ with jb' | i'
    · have hjb : jb ≠ jb' := fun h => hne (by rw [h])
      change Disjoint (slotListSet [S.homeBackup jb]) (slotListSet [S.homeBackup jb'])
      rw [slotListSet_singleton, slotListSet_singleton]
      exact hS.hDisjHome hjb
    · change Disjoint (slotListSet [S.homeBackup jb]) _
      rw [slotListSet_singleton]
      exact (Disjoint.union_right hHbk hTbk).mono (hbk1 jb) (hpieceH i')
    · change Disjoint _ (slotListSet [S.homeBackup jb'])
      rw [slotListSet_singleton]
      exact ((Disjoint.union_right hHbk hTbk).mono (hbk1 jb') (hpieceH i)).symm
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      have h01 : Disjoint (slotListSet (fPiece S [Hs] (slotMinus T Q) (.inr 0)))
          (slotListSet (fPiece S [Hs] (slotMinus T Q) (.inr 1))) := by
        rw [hpiece0, hpiece1]; exact hHT.mono hHsH Set.sdiff_subset
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl
      · exact absurd rfl hii
      · exact h01
      · exact h01.symm
      · exact absurd rfl hii
  · intro t i
    rw [slotListSet_append]
    exact Disjoint.union_left ((hX_pc i).mono_left (hheldX t))
      ((hfb_pc i).mono_left (holdOf_subset _ t))
  · -- the cover
    have hheldU := held_union_eq hc.pre.cover hc.pre.held_R
    have hhosts := hosts_cover hRest hXU
    rw [union_seven' S as] at hhosts
    have hRX : slotListSet R ⊆ slotListSet X := hc.pre.cover ▸ Set.subset_union_right
    have hHRa : H.toSet = Ra.toSet ∪ Hs.toSet := (H.prefixAt_union_suffixAt pm).symm
    have hRaHs : Disjoint Ra.toSet Hs.toSet := H.disjoint_prefixAt_suffixAt pm
    have hRaH : Ra.toSet ⊆ H.toSet := H.prefixAt_subset pm
    have hfbset : slotListSet (slotsOf (ents fb)) = (sp7 S (jT as)).toSet ∪
        S.baseRemainder.toSet ∪ (sp7 S (jSp (!as))).toSet ∪ (sp7 S (jSp as)).toSet ∪
        (sp7 S (jW (!as))).toSet ∪ slotListSet (restList S X) ∪ (sp7 S (jW as)).toSet := by
      rw [slotListSet_ents]
      simp only [fb, fBase, List.mem_cons, List.mem_nil_iff, or_false,
        Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, slotsOf_entsAt,
        slotListSet_gridEnts, slotListSet_singleton]
      rw [hc.hsu.sh_cov as, hc.hsu.base_cov, (hc.hw as).wG_cov]
      ext x; simp only [Set.mem_union]; tauto
    have hpcset : (⋃ i, slotListSet (fPiece S [Hs] (slotMinus T Q) i)) =
        slotListSet (bkList S) ∪ Hs.toSet ∪ (T.toSet \ Q.toSet) := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        rcases i with jb | i
        · change slotListSet [S.homeBackup jb] ⊆ _
          rw [slotListSet_singleton]
          exact (hbk1 jb).trans (Set.subset_union_left.trans Set.subset_union_left)
        · rcases fin2_cases i with rfl | rfl
          · rw [hpiece0]; exact Set.subset_union_right.trans Set.subset_union_left
          · rw [hpiece1]; exact Set.subset_union_right
      · intro x hx
        rcases hx with (hx | hx) | hx
        · simp only [slotListSet, Set.mem_iUnion] at hx
          obtain ⟨T', hT', hxT⟩ := hx
          obtain ⟨t, b, rfl⟩ := mem_bkList.mp hT'
          refine Set.mem_iUnion.mpr ⟨.inl (t, b), ?_⟩
          change x ∈ slotListSet [S.homeBackup (t, b)]
          rw [slotListSet_singleton]; exact hxT
        · exact Set.mem_iUnion.mpr ⟨.inr 0, by rw [hpiece0]; exact hx⟩
        · exact Set.mem_iUnion.mpr ⟨.inr 1, by rw [hpiece1]; exact hx⟩
    have hbaseset : (⋃ t, slotListSet (held t ++ holdOf (ents fb) t)) =
        (slotListSet X \ slotListSet R) ∪ slotListSet (slotsOf (ents fb)) := by
      simp only [slotListSet_append, Set.iUnion_union_distrib]
      rw [hheldU, iUnion_holdOf]
    have hremset : slotListSet (Ra :: Q :: R) = Ra.toSet ∪ (Q.toSet ∪ slotListSet R) := by
      rw [slotListSet_cons, slotListSet_cons]
    rw [hbaseset, hpcset, hfbset, hremset]
    have hXsub := hc.pre.hXsub
    have hUsub : slotListSet (usedList S) ⊆ Set.Ioc 0 1 :=
      slotListSet_sub_of (usedList_sub hS C.hbank)
    have hbaseU : S.baseRemainder.toSet ⊆ slotListSet (usedList S) := fun x hx =>
      Set.mem_iUnion₂.mpr ⟨S.baseRemainder, mem_usedList.mpr (Or.inr (Or.inl rfl)), hx⟩
    have hbkU : slotListSet (bkList S) ⊆ slotListSet (usedList S) := by
      intro x hx; unfold usedList; rw [slotListSet_append]; exact Or.inr hx
    have hU_X : Disjoint (slotListSet (usedList S)) (slotListSet X) := hXU.symm
    -- a part of the complement that avoids the anchor and the crop
    have hgood : ∀ C : Set ℝ, C ⊆ Set.Ioc 0 1 → Disjoint C (slotListSet X) →
        Disjoint C Ra.toSet → Disjoint C Q.toSet →
        C ⊆ Set.Ioc 0 1 \ (Ra.toSet ∪ (Q.toSet ∪ slotListSet R)) := by
      intro C hC hCX hCR hCQ x hx
      refine ⟨hC hx, fun h => ?_⟩
      rcases h with hRa | hQ' | hR
      · exact Set.disjoint_left.mp hCR hx hRa
      · exact Set.disjoint_left.mp hCQ hx hQ'
      · exact Set.disjoint_left.mp hCX hx (hRX hR)
    have hkeyGood : ∀ h : HKey, h ≠ .pub jH → h ≠ .pub (jT (!as)) →
        hostSet S X h ⊆ Set.Ioc 0 1 → Disjoint (hostSet S X h) (slotListSet X) →
        hostSet S X h ⊆ Set.Ioc 0 1 \ (Ra.toSet ∪ (Q.toSet ∪ slotListSet R)) := by
      intro h h1 h2 hI hX'
      refine hgood _ hI hX' ((hhost h1 : Disjoint (hostSet S X h) (hostSet S X (.pub jH))).mono_right
        hRaH) ((hhost h2 : Disjoint (hostSet S X h) (hostSet S X (.pub (jT (!as))))).mono_right hQ)
    have hpubgood : ∀ i : Fin 7, i ≠ jH → i ≠ jT (!as) →
        (sp7 S i).toSet ⊆ Set.Ioc 0 1 \ (Ra.toSet ∪ (Q.toSet ∪ slotListSet R)) := by
      intro i hi1 hi2
      exact hkeyGood (.pub i) (fun h => hi1 (HKey.pub.inj h)) (fun h => hi2 (HKey.pub.inj h))
        ((hpubU i).trans hUsub) (hU_X.mono_left (hpubU i))
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · rintro x ⟨hxX, hxR⟩
        refine ⟨hXsub hxX, fun h => ?_⟩
        rcases h with hRa | hQ' | hR
        · exact Set.disjoint_left.mp hU_X ((hpubU jH) (hRaH hRa)) hxX
        · exact Set.disjoint_left.mp hU_X ((hpubU _) (hQ hQ')) hxX
        · exact hxR hR
      · refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
          (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_
        · exact hpubgood _ (by cases as <;> decide) (by cases as <;> decide)
        · exact hkeyGood .base (by simp) (by simp) (hbaseU.trans hUsub) (hU_X.mono_left hbaseU)
        · exact hpubgood _ (by cases as <;> decide) (by cases as <;> decide)
        · exact hpubgood _ (by cases as <;> decide) (by cases as <;> decide)
        · exact hpubgood _ (by cases as <;> decide) (by cases as <;> decide)
        · exact hkeyGood .rest (by simp) (by simp) hRest.sub hRest.disjX
        · exact hpubgood _ (by cases as <;> decide) (by cases as <;> decide)
      · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
        · exact hkeyGood .bk (by simp) (by simp) (hbkU.trans hUsub) (hU_X.mono_left hbkU)
        · exact hgood _ (hHsH.trans ((hpubU jH).trans hUsub))
            (hU_X.mono_left (hHsH.trans (hpubU jH))) hRaHs.symm (hHT.mono hHsH hQ)
        · exact hgood _ (Set.sdiff_subset.trans ((hpubU _).trans hUsub))
            (hU_X.mono_left (Set.sdiff_subset.trans (hpubU _)))
            (hHT.symm.mono Set.sdiff_subset hRaH) Set.disjoint_sdiff_left
    · rintro x ⟨hxI, hxRRa⟩
      have hxR : x ∉ slotListSet R := fun h => hxRRa (Or.inr (Or.inr h))
      have hxRa : x ∉ Ra.toSet := fun h => hxRRa (Or.inl h)
      have hxQ : x ∉ Q.toSet := fun h => hxRRa (Or.inr (Or.inl h))
      by_cases hxX : x ∈ slotListSet X
      · exact Or.inl (Or.inl ⟨hxX, hxR⟩)
      have hc' : x ∈ Set.Ioc 0 1 \ slotListSet X := ⟨hxI, hxX⟩
      rw [← hhosts] at hc'
      simp only [Set.mem_union] at hc'
      simp only [Set.mem_union]
      rcases hc' with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · have h' : x ∈ T.toSet \ Q.toSet := ⟨h, hxQ⟩
        simp only [h', or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · have : x ∈ Hs.toSet := by
          rw [hHRa] at h; exact h.resolve_left hxRa
        simp only [this, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]

end FailGeo

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AD: The table of the source layout after the host moves -/

section FailAlg

variable {k : ℕ}

/-- Owners before the host moves: the backups at home, the hosts at the depot. -/
def fOwn0 (d : Fin k) : FI k → Fin k
  | .inl jb => jb.1
  | .inr _ => d

lemma sum_fOwn0 (d t : Fin k) (f : FI k → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => fOwn0 d i = t), f i =
      f (.inl (t, 0)) + f (.inl (t, 1)) + (if d = t then f (.inr 0) + f (.inr 1) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hL : ∑ jb : Fin k × Fin 2, (if fOwn0 d (.inl jb) = t then f (.inl jb) else 0) =
      f (.inl (t, 0)) + f (.inl (t, 1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp [Fin.sum_univ_two, fOwn0]
    · intro b _ hb; simp [fOwn0, hb]
    · simp
  have hR : ∑ i : Fin 2, (if fOwn0 d (.inr i) = t then f (.inr i) else 0) =
      (if d = t then f (.inr 0) + f (.inr 1) else 0) := by
    by_cases h : d = t
    · simp [fOwn0, h, Fin.sum_univ_two]
    · simp [fOwn0, h]
  rw [hL, hR]

lemma fbk_term (bv : Fin k × Fin 2 → ℝ) (d t tx ty t' : Fin k) (b : Fin 2) :
    bv (t', b) * ((if fOwn d tx ty (.inl (t', b)) = t then (1 : ℝ) else 0) -
        (if fOwn0 d (.inl (t', b)) = t then 1 else 0)) =
      (if (t', b) = (tx, 0) then bv (tx, 0) * ((if d = t then 1 else 0) - (if tx = t then 1 else 0))
        else 0) +
      (if (t', b) = (ty, 1) then bv (ty, 1) * ((if d = t then 1 else 0) - (if ty = t then 1 else 0))
        else 0) := by
  simp only [fOwn, fOwn0]
  by_cases hx : (t', b) = (tx, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    have hy : (t', (0 : Fin 2)) ≠ (ty, 1) := fun h => absurd (Prod.mk.inj h).2 (by decide)
    simp only [hy, ite_true, ite_false, true_and, true_or, add_zero]
    by_cases h1 : t' = t <;> by_cases h2 : d = t <;> simp [h1, h2]
  · by_cases hy : (t', b) = (ty, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      have h10 : ¬((1 : Fin 2) = 0 ∧ t' = tx) := fun h => absurd h.1 (by decide)
      simp only [hx, h10, ite_true, ite_false, true_and, false_or, zero_add]
      by_cases h1 : t' = t <;> by_cases h2 : d = t <;> simp [h1, h2]
    · have hc : ¬((b = 0 ∧ t' = tx) ∨ (b = 1 ∧ t' = ty)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hx rfl
        · exact hy rfl
      simp only [hx, hy, hc, ite_false, add_zero]
      by_cases h1 : t' = t <;> simp [h1]

/-- The table change of the host moves. -/
theorem fErr (base : Fin k → List CakeSlot) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (h₀ h₁ : List CakeSlot) (baseVal : Fin k → Fin k → ℝ) (bv : Fin k → Fin k × Fin 2 → ℝ)
    (p₀ p₁ c₀ c₁ : Fin k → ℝ) {e : ℝ} (d tx ty a t : Fin k)
    (hA₁ : tx = t ∨ d = t → |p₀ a + c₀ a - bv a (tx, 0)| ≤ e / 4)
    (hA₂ : ty = t ∨ d = t → |p₁ a + c₁ a - bv a (ty, 1)| ≤ e / 4) (he : 0 ≤ e) :
    |((ownedLayout base (fPiece S h₀ h₁) (fOwn d tx ty) baseVal (fPV bv p₀ p₁)).tbl a t -
        (ownedLayout base (fPiece S h₀ h₁) (fOwn0 d) baseVal (fPV bv p₀ p₁)).tbl a t) -
      (-(if t = tx then c₀ a else 0) - (if t = ty then c₁ a else 0) +
        (if d = t then c₀ a + c₁ a else 0))| ≤ e := by
  rw [ownedLayout_tbl_sub, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
  have hbk : ∀ (t' : Fin k) (b : Fin 2),
      fPV bv p₀ p₁ a (.inl (t', b)) *
        ((if fOwn d tx ty (.inl (t', b)) = t then 1 else 0) -
          (if fOwn0 d (.inl (t', b)) = t then 1 else 0)) =
      (if (t', b) = (tx, 0) then bv a (tx, 0) *
          ((if d = t then 1 else 0) - (if tx = t then 1 else 0)) else 0) +
      (if (t', b) = (ty, 1) then bv a (ty, 1) *
          ((if d = t then 1 else 0) - (if ty = t then 1 else 0)) else 0) :=
    fun t' b => fbk_term (bv a) d t tx ty t' b
  simp only [hbk, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single tx (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (0 : Fin 2) (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single ty (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single (1 : Fin 2) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  change |(bv a (tx, 0) * ((if d = t then 1 else 0) - (if tx = t then 1 else 0)) +
      bv a (ty, 1) * ((if d = t then 1 else 0) - (if ty = t then 1 else 0)) +
      (p₀ a * ((if tx = t then 1 else 0) - (if d = t then 1 else 0)) +
        p₁ a * ((if ty = t then 1 else 0) - (if d = t then 1 else 0)))) -
      (-(if t = tx then c₀ a else 0) - (if t = ty then c₁ a else 0) +
        (if d = t then c₀ a + c₁ a else 0))| ≤ e
  set Jt : ℝ := if tx = t then 1 else 0 with hJt
  set Yt : ℝ := if ty = t then 1 else 0 with hYt
  set Dt : ℝ := if d = t then 1 else 0 with hDt
  have hJ : (if t = tx then c₀ a else 0) = Jt * c₀ a := by
    by_cases h : tx = t
    · rw [hJt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hJt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  have hY : (if t = ty then c₁ a else 0) = Yt * c₁ a := by
    by_cases h : ty = t
    · rw [hYt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hYt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  have hD : (if d = t then c₀ a + c₁ a else 0) = Dt * (c₀ a + c₁ a) := by
    by_cases h : d = t
    · rw [hDt, ite_eq_left h, ite_eq_left h, one_mul]
    · rw [hDt, ite_eq_right h, ite_eq_right h, zero_mul]
  set A₁ := p₀ a + c₀ a - bv a (tx, 0)
  set A₂ := p₁ a + c₁ a - bv a (ty, 1)
  have hkey : (bv a (tx, 0) * (Dt - Jt) + bv a (ty, 1) * (Dt - Yt) +
      (p₀ a * (Jt - Dt) + p₁ a * (Yt - Dt))) - (-(Jt * c₀ a) - Yt * c₁ a + Dt * (c₀ a + c₁ a)) =
      Jt * A₁ + Yt * A₂ - Dt * (A₁ + A₂) := by
    simp only [A₁, A₂]; ring
  rw [hJ, hY, hD, hkey]
  have hq : 0 ≤ e / 4 := by positivity
  have e1 : |Jt * A₁| ≤ e / 4 := by
    by_cases h : tx = t
    · rw [hJt, ite_eq_left h, one_mul]; exact hA₁ (Or.inl h)
    · rw [hJt, ite_eq_right h, zero_mul, abs_zero]; exact hq
  have e2 : |Yt * A₂| ≤ e / 4 := by
    by_cases h : ty = t
    · rw [hYt, ite_eq_left h, one_mul]; exact hA₂ (Or.inl h)
    · rw [hYt, ite_eq_right h, zero_mul, abs_zero]; exact hq
  have e3 : |Dt * (A₁ + A₂)| ≤ e / 2 := by
    by_cases h : d = t
    · rw [hDt, ite_eq_left h, one_mul]
      have h1 := hA₁ (Or.inr h)
      have h2 := hA₂ (Or.inr h)
      calc |A₁ + A₂| ≤ |A₁| + |A₂| := abs_add_le _ _
        _ ≤ e / 2 := by linarith
    · rw [hDt, ite_eq_right h, zero_mul, abs_zero]; positivity
  calc |Jt * A₁ + Yt * A₂ - Dt * (A₁ + A₂)|
      ≤ |Jt * A₁| + |Yt * A₂| + |Dt * (A₁ + A₂)| := by
        calc _ ≤ |Jt * A₁ + Yt * A₂| + |Dt * (A₁ + A₂)| := abs_sub _ _
          _ ≤ _ := by linarith [abs_add_le (Jt * A₁) (Yt * A₂)]
    _ ≤ e := by linarith

end FailAlg

section FailVal

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

/-- Piece values recorded by the fail handler are correct wherever they can be held. -/
structure FVOk (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k)
    (pc : FI k → List CakeSlot) (pv : Fin k → FI k → ℝ) : Prop where
  bk : ∀ a jb, ((a, jb.1) ∈ G.edges ∨ (a, d) ∈ G.edges) →
    pv a (.inl jb) = (W a).val (slotListSet (pc (.inl jb)))
  host : ∀ a i, pv a (.inr i) = (W a).val (slotListSet (pc (.inr i)))

lemma validOn_fOwn {outside : Set ℝ} {base : Fin k → List CakeSlot} {pc : FI k → List CakeSlot}
    (hv : PiecesValid outside base pc) {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → FI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet (base t)))
    (hpv : FVOk W G d pc pv) (tx ty : Fin k) :
    HoldValidOn W id G outside (ownedLayout base pc (fOwn d tx ty) baseVal pv) := by
  refine ownedLayout_validOn W id G hv (fOwn d tx ty) hbv fun a t i hat hown => ?_
  rcases i with jb | i
  · refine hpv.bk a jb ?_
    simp only [fOwn] at hown
    split_ifs at hown
    · exact Or.inr (hown ▸ hat)
    · exact Or.inl (hown ▸ hat)
  · exact hpv.host a i

/-- The table of the source layout with both hosts cropped at the depot. -/
theorem fail_value0 (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (as : Bool) (pm : ℝ) {Q : CakeSlot} (hQ : Q.toSet ⊆ (sp7 S (jT (!as))).toSet)
    {baseVal : Fin k → Fin k → ℝ} {pv : Fin k → FI k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet
      (held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t)))
    (hpv : FVOk W G d (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q)) pv)
    (a t : Fin k) (hat : (a, t) ∈ G.edges) :
    table a t + (ownedLayout (fun t => held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t)
      (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q))
      (fOwn0 d) baseVal pv).tbl a t =
    Afull (ApreOf A0 obsF as) (w as) a t -
      (if d = t then (W a).val ((sp7 S jH).prefixAt pm).toSet + (W a).val Q.toSet else 0) := by
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hRest := restFacts hS C.hbank hc.pre.hX hc.pre.hXsub hc.pre.hXarms
  have hv := failPieces hc as pm hQ
  set fb := fBase S X hk d su as (w as).wG
  set pc := fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q)
  change table a t + (baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => fOwn0 d i = t),
    pv a i) = _
  rw [sum_fOwn0, hbv a t hat, hpv.bk a (t, 0) (Or.inl hat), hpv.bk a (t, 1) (Or.inl hat),
    hpv.host a 0, hpv.host a 1]
  -- the base part
  have hbd := hv.base_disj t
  rw [val_append_disj (W a) hbd]
  have hfbd : SlotsDisjoint (holdOf (ents fb) t) := sublist_append_right_disj hbd
  rw [val_slotListSet_eq_sum (W a) _ hfbd]
  rw [holdOf_fBase] at hfbd ⊢
  -- the completed layout
  have hfd := fixHold_disj (d := d) hS hRest hk su as (hc.hsu.sh_part as) hc.hsu.base_part t
  unfold Afull ApreOf
  rw [hc.hobs as a t hat, (hc.hw as).ow_eq a t hat, hc.pre.hA0 a t hat,
    val_slotListSet_eq_sum (W a) _ hfd, fixHold_eq]
  -- the pieces
  have hT := val_slotMinus_add (W a) hQ
  have hHv : (W a).val ((sp7 S jH).prefixAt pm).toSet + (W a).val ((sp7 S jH).suffixAt pm).toSet =
      (W a).val (sp7 S jH).toSet := by
    rw [← (W a).val_union_disjoint ((sp7 S jH).disjoint_prefixAt_suffixAt pm)
      ((sp7 S jH).suffixAt pm).measurableSet, (sp7 S jH).prefixAt_union_suffixAt]
  have hrest : ((restList S X).map fun T => (W a).val T.toSet).sum =
      (W a).val (slotListSet (restList S X)) := (val_slotListSet_eq_sum (W a) _ hRest.disj).symm
  simp only [pc, fPiece, slotListSet_singleton, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, parkedOf]
  by_cases hdt : d = t
  · simp only [hdt, ite_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hrest]
    cases as
    · simp only [jW, jSp, jT, Bool.not_false, ite_true, Bool.false_eq_true,
        ite_false] at hT ⊢
      linarith
    · simp only [jW, jSp, jT, Bool.not_true, ite_true, Bool.false_eq_true,
        ite_false] at hT ⊢
      linarith
  · simp only [hdt, ite_false, List.map_nil, List.sum_nil, add_zero, sub_zero]
    ring

/-- **The table after the host moves.** Up to the host-backup differences, the two crops are
taken from the titles `tx` and `ty`. -/
theorem fail_value (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (as : Bool) (pm : ℝ) {Q : CakeSlot} (hQ : Q.toSet ⊆ (sp7 S (jT (!as))).toSet)
    {baseVal : Fin k → Fin k → ℝ} {bv : Fin k → Fin k × Fin 2 → ℝ} {p₀ p₁ : Fin k → ℝ}
    (hbv : ∀ a t, (a, t) ∈ G.edges → baseVal a t = (W a).val (slotListSet
      (held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t)))
    (hpv : FVOk W G d (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q))
      (fPV bv p₀ p₁))
    (tx ty a t : Fin k) (hat : (a, t) ∈ G.edges) :
    |(table a t + (ownedLayout (fun t => held t ++
        holdOf (ents (fBase S X hk d su as (w as).wG)) t)
      (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q))
      (fOwn d tx ty) baseVal (fPV bv p₀ p₁)).tbl a t) -
      (Afull (ApreOf A0 obsF as) (w as) a t -
        (if t = tx then (W a).val ((sp7 S jH).prefixAt pm).toSet else 0) -
        (if t = ty then (W a).val Q.toSet else 0))| ≤ 20 * lastQ k * su.cv a := by
  have h0 := fail_value0 hc as pm hQ hbv hpv a t hat
  have hq0 : 0 < lastQ k := by rw [lastQ_eq_ypow]; exact ypow_pos hk 498
  have hcv0 : 0 ≤ su.cv a := by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
  set H := sp7 S jH
  set T := sp7 S (jT (!as))
  have he := fErr (fun t => held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t) S
    [H.suffixAt pm] (slotMinus T Q) baseVal bv p₀ p₁
    (fun a => (W a).val (H.prefixAt pm).toSet) (fun a => (W a).val Q.toSet)
    (e := 20 * lastQ k * su.cv a) d tx ty a t ?_ ?_ (by positivity)
  · rw [abs_le] at he ⊢
    constructor <;> linarith [he.1, he.2]
  · intro htx
    have hab : (a, tx) ∈ G.edges ∨ (a, d) ∈ G.edges := by
      rcases htx with h | h
      · exact Or.inl (h ▸ hat)
      · exact Or.inr (h ▸ hat)
    have h1 := host_bk_close hc jH (tx, 0) a hab
    have hp : p₀ a = (W a).val (H.suffixAt pm).toSet := by
      have := hpv.host a 0
      simpa [fPV, fPiece, slotListSet_singleton] using this
    have hb : bv a (tx, 0) = (W a).val (S.homeBackup (tx, 0)).toSet := by
      have := hpv.bk a (tx, 0) hab
      simpa [fPV, fPiece, slotListSet_singleton] using this
    have hHv : (W a).val (H.prefixAt pm).toSet + (W a).val (H.suffixAt pm).toSet =
        (W a).val H.toSet := by
      rw [← (W a).val_union_disjoint (H.disjoint_prefixAt_suffixAt pm)
        (H.suffixAt pm).measurableSet, H.prefixAt_union_suffixAt]
    rw [hp, hb, show (W a).val (H.suffixAt pm).toSet + (W a).val (H.prefixAt pm).toSet -
      (W a).val (S.homeBackup (tx, 0)).toSet = (W a).val H.toSet -
        (W a).val (S.homeBackup (tx, 0)).toSet by linarith]
    linarith
  · intro hty
    have hab : (a, ty) ∈ G.edges ∨ (a, d) ∈ G.edges := by
      rcases hty with h | h
      · exact Or.inl (h ▸ hat)
      · exact Or.inr (h ▸ hat)
    have h1 := host_bk_close hc (jT (!as)) (ty, 1) a hab
    have hp : p₁ a = (W a).val (slotListSet (slotMinus T Q)) := by
      have := hpv.host a 1
      simpa [fPV, fPiece] using this
    have hb : bv a (ty, 1) = (W a).val (S.homeBackup (ty, 1)).toSet := by
      have := hpv.bk a (ty, 1) hab
      simpa [fPV, fPiece, slotListSet_singleton] using this
    have hT := val_slotMinus_add (W a) hQ
    rw [hp, hb, show (W a).val (slotListSet (slotMinus T Q)) + (W a).val Q.toSet -
      (W a).val (S.homeBackup (ty, 1)).toSet = (W a).val T.toSet -
        (W a).val (S.homeBackup (ty, 1)).toSet by linarith]
    linarith

end FailVal

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AE: The fail handler -/

section A2Num

/-- **The two crop shares leave room.** If row `i` separates the two crops by more than `θ`, while
row `v` holds them in the ratio `w`, then the least shares of the two crops leave a residual of at
least `θ / 2`. -/
lemma a2_shares {θ w p q P x y : ℝ} (hθ : 0 < θ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hpq : p + q ≤ 1) (hPw : P + w * P ≤ 1) (hsep : θ < |q - w * p|)
    (hx1 : x ≤ p) (hx2 : x ≤ P) (hy1 : y ≤ q) (hy2 : y ≤ w * P) : x + y ≤ 1 - θ / 2 := by
  have h3 : w * θ ≤ θ := mul_le_of_le_one_left hθ.le hw1
  have hw1' : 0 < 1 + w := by linarith
  rcases lt_abs.mp hsep with h | h
  · -- the crop `Q` is relatively larger at `i`
    have h1 : p + w * p + θ < 1 := by linarith
    have h2 : w * P + w * (w * P) ≤ w := by
      have := mul_le_mul_of_nonneg_left hPw hw0
      linarith
    suffices hs : p + w * P ≤ 1 - θ / 2 by linarith
    by_contra hne
    push Not at hne
    have := mul_lt_mul_of_pos_left hne hw1'
    nlinarith
  · -- the crop `Q` is relatively smaller at `i`
    have h1 : q + w * q + θ < w := by
      have : w * p ≤ w * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) hw0
      nlinarith
    suffices hs : P + q ≤ 1 - θ / 2 by linarith
    by_contra hne
    push Not at hne
    have := mul_lt_mul_of_pos_left hne hw1'
    nlinarith

/-- One of the two crops separates the rows `i` and `v` by `θ / 4`. -/
lemma a2_gap {θ w p q P : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hθ : 0 < θ)
    (hsep : θ < |q - w * p|) : θ / 4 ≤ |p - P| ∨ θ / 4 ≤ |q - w * P| := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have h3 : |q - w * p| ≤ |q - w * P| + w * |P - p| := by
    calc |q - w * p| = |(q - w * P) + w * (P - p)| := by ring_nf
      _ ≤ |q - w * P| + |w * (P - p)| := abs_add_le _ _
      _ = |q - w * P| + w * |P - p| := by rw [abs_mul, abs_of_nonneg hw0]
  have h4 : w * |P - p| ≤ θ / 4 := by
    rw [abs_sub_comm] at h1
    calc w * |P - p| ≤ 1 * |P - p| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ ≤ θ / 4 := by rw [one_mul]; exact h1.le
  linarith

end A2Num

section FailTree

variable {k : ℕ}

lemma sum_filter_val_get (L : List CakeSlot) (g : CakeSlot → ℝ) (c : ℕ) (hc : c < L.length) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin L.length => j.val = c), g (L.get j) =
      g (L.get ⟨c, hc⟩) := by
  rw [Finset.sum_filter, Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ c := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- The share of the reading `N` in the bank `cv + Rv + Qv` of a row. -/
noncomputable def fShare (cv Rv Qv N : Fin k → ℝ) (a : Fin k) : ℝ := N a / (cv a + Rv a + Qv a)

/-- The constant refunds of the fail handler: `x` to title `tx` and `y` to title `ty`. -/
def fRef (tx ty : Fin k) (x y : ℝ) (b : Fin k) : ℝ :=
  (if b = tx then x else 0) + (if b = ty then y else 0)

open Classical in
/-- The evidence of the fail handler: null if a buyer is null on the bank, and otherwise the
share of the crop that separates the rows `i` and `v`. -/
noncomputable def fEv (rem : List CakeSlot) (D xr : Fin k → ℝ) (θ : ℝ) (i v : Fin k) :
    UnitEvidence k rem.length :=
  if ∃ a, D a = 0 then .null
  else .measured (indicatorStep rem (Finset.univ.filter fun j =>
    j.val = if θ / 4 ≤ |xr i - xr v| then 0 else 1)) (θ / 4) i v

/-- **The fail handler (Lemma A.2).** Return to the source layout, crop the anchor host and the
other shell slot, and move the cropped hosts to the titles matched with the minimizers of the two
crop shares. These titles receive constant refunds at the least crop shares. A buyer null on the
bank gives a null division, and otherwise the crop that separates the failing row from the
attaining buyer gives a measured division. -/
noncomputable def failTree (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot)
    (A0 : Fin k → Fin k → ℝ) (su : Setup k) (w : Bool → WRes k) (as : Bool) (v : Fin k)
    (pm : ℝ) (Rv : Fin k → ℝ) (Q : CakeSlot) (i : Fin k) : RWTree k (UnitLastOutcome k) :=
  let Ra := (sp7 S jH).prefixAt pm
  let fb := fBase S X hk d su as (w as).wG
  (readEdges G (holdOf (ents fb))).bind fun ob =>
  (readBk G d S).bind fun bv =>
  (readSlots [(sp7 S jH).suffixAt pm]).bind fun hs =>
  (readSlots (slotMinus (sp7 S (jT (!as))) Q)).bind fun tq =>
  (readSlots [Q]).bind fun qs =>
  (readSlots R).map fun Rs =>
  let Qv : Fin k → ℝ := fun a => (qs a).sum
  let xr := fShare su.cv Rv Qv Rv
  let yr := fShare su.cv Rv Qv Qv
  let tx := (w as).M2 (argminF hk xr)
  let ty := (w as).M2 (argminF hk yr)
  let L := ownedLayout (fun t => held t ++ holdOf (ents fb) t)
    (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q)) (fOwn d tx ty)
    (fun a t => (A0 a t - table a t) + ob a t)
    (fPV bv (fun a => (hs a).sum) (fun a => (tq a).sum))
  .division L.hold (Ra :: Q :: R) (fun a => Rv a :: Qv a :: Rs a)
    (fun a t => table a t + L.tbl a t) G (w as).M2
    (fun b _ => fRef tx ty (xr (argminF hk xr)) (yr (argminF hk yr)) b) (thθ k / 2)
    (fEv (Ra :: Q :: R) (fun a => su.cv a + Rv a + Qv a) xr (thθ k) i v)

/-- The query budget of the fail handler. -/
def failBudget (k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (ec Rlen : ℕ) : ℕ :=
  ec + (bkCost G d + (k * 1 + (k * 2 + (k * 1 + k * Rlen))))

end FailTree

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AF: The division of the fail handler is valid -/

section FailNum

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma zpow84_le : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ thθ k / 2 := by
  have h : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) = ypow k 84 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, ← ypow_def]
  rw [h]
  unfold thθ
  have h1 := ypow_succ_le hk 83
  have := ypow_pos hk 83
  linarith

lemma zpow19000_le : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ thθ k / 4 := by
  have h : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = ypow k 19000 := by
    rw [← gapThr_eq]; unfold gapThr; rfl
  rw [h]
  unfold thθ
  have h1 : ypow k 19000 ≤ ypow k 84 := ypow_anti hk (by norm_num)
  have h2 := ypow_succ_le hk 83
  have := ypow_pos hk 83
  linarith

lemma fail_tax : κA k ≤ tauParam k * (thθ k / 2) ∧ 40 * lastQ k ≤ tauParam k * (thθ k / 2) := by
  rw [tauParam_eq_ypow, lastQ_eq_ypow]
  unfold κA thθ
  have e : ypow k 12 * ypow k 83 = ypow k 95 := by rw [← ypow_add]
  have h1 : ypow k 96 ≤ ypow k 95 / 1000 := ypow_succ_le hk 95
  have h2 : ypow k 100 ≤ ypow k 96 := ypow_anti hk (by norm_num)
  have h3 : ypow k 498 ≤ ypow k 96 := ypow_anti hk (by norm_num)
  have := ypow_pos hk 95
  constructor <;> nlinarith

end FailNum

section FailDiv

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

lemma fRef_sum (tx ty : Fin k) (x y : ℝ) : ∑ b, fRef tx ty x y b = x + y := by
  unfold fRef
  rw [Finset.sum_add_distrib]
  simp

lemma fRef_card (tx ty : Fin k) (x y : ℝ) :
    (Finset.univ.filter fun b => fRef tx ty x y b ≠ 0).card ≤ 2 * H_levels k + 4 := by
  classical
  have hsub : (Finset.univ.filter fun b => fRef tx ty x y b ≠ 0) ⊆ {tx, ty} := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    apply hb
    unfold fRef
    rw [ite_eq_right hne.1, ite_eq_right hne.2, add_zero]
  have h2 : ({tx, ty} : Finset (Fin k)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have := Finset.card_le_card hsub
  omega

/-- **The division of the fail handler is valid.** -/
theorem failDiv_valid (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (mm : ℕ) {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ}
    {Rv : Fin k → ℝ} (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv)
    {t : Fin k} {Q : CakeSlot} {wgt : ℝ} {i : Fin k}
    (hff : FailFacts W B (su.sh (!as)) ((sp7 S jH).prefixAt pm).toSet
      (fun i => su.cv i / B.rawBankVal i) v t Q wgt i)
    {Qv : Fin k → ℝ} (hQv : ∀ a, Qv a = (W a).val Q.toSet)
    {Rs : Fin k → List ℝ} (hRs : ∀ a, Rs a = R.map fun s => (W a).val s.toSet)
    (L : HoldLayout k)
    (hL : HoldValidOn W id G (Set.Ioc 0 1 \ slotListSet ((sp7 S jH).prefixAt pm :: Q :: R)) L)
    (hval : ∀ a t, (a, t) ∈ G.edges → |(table a t + L.tbl a t) -
      (Afull (ApreOf A0 obsF as) (w as) a t -
        (if t = (w as).M2 (argminF hk (fShare su.cv Rv Qv Rv)) then Rv a else 0) -
        (if t = (w as).M2 (argminF hk (fShare su.cv Rv Qv Qv)) then Qv a else 0))| ≤
      20 * lastQ k * su.cv a) :
    ExitPost W G table mm (.division L.hold ((sp7 S jH).prefixAt pm :: Q :: R)
      (fun a => Rv a :: Qv a :: Rs a) (fun a t => table a t + L.tbl a t) G (w as).M2
      (fun b _ => fRef ((w as).M2 (argminF hk (fShare su.cv Rv Qv Rv)))
        ((w as).M2 (argminF hk (fShare su.cv Rv Qv Qv)))
        (fShare su.cv Rv Qv Rv (argminF hk (fShare su.cv Rv Qv Rv)))
        (fShare su.cv Rv Qv Qv (argminF hk (fShare su.cv Rv Qv Qv))) b) (thθ k / 2)
      (fEv ((sp7 S jH).prefixAt pm :: Q :: R) (fun a => su.cv a + Rv a + Qv a)
        (fShare su.cv Rv Qv Rv) (thθ k) i v)) := by
  classical
  have C := hc.pre.ctx
  have hS := hc.pre.hS
  have hrb := B.hRawPos
  have hXU := X_used_disj hS hc.pre.hXarms
  obtain ⟨-, hQsh, hRaQ, hw0, hw1, hQu, -, hsep⟩ := hff
  have hQ : Q.toSet ⊆ (sp7 S (jT (!as))).toSet :=
    hQsh.trans ((hc.hsu.sh_part (!as)).subset_shell t)
  set H := sp7 S jH
  set Ra := H.prefixAt pm
  set xr := fShare su.cv Rv Qv Rv with hxr
  set yr := fShare su.cv Rv Qv Qv with hyr
  set ix := argminF hk xr
  set iy := argminF hk yr
  set tx := (w as).M2 ix
  set ty := (w as).M2 iy
  set x := xr ix
  set y := yr iy
  set Dv : Fin k → ℝ := fun a => su.cv a + Rv a + Qv a with hDv
  have hxD' : ∀ a, xr a = Rv a / Dv a := fun a => rfl
  have hyD' : ∀ a, yr a = Qv a / Dv a := fun a => rfl
  -- basic facts
  have hcv0 : ∀ a, 0 ≤ su.cv a := fun a => by rw [hc.hsu.cv_eq]; exact (W a).val_nonneg _
  have hRv0 : ∀ a, 0 ≤ Rv a := fun a => by rw [haf.hRv]; exact (W a).val_nonneg _
  have hQv0 : ∀ a, 0 ≤ Qv a := fun a => by rw [hQv]; exact (W a).val_nonneg _
  have hD0 : ∀ a, 0 ≤ Dv a := fun a => by
    show 0 ≤ su.cv a + Rv a + Qv a
    linarith [hcv0 a, hRv0 a, hQv0 a]
  have hxr0 : ∀ a, 0 ≤ xr a := fun a => by rw [hxD']; exact div_nonneg (hRv0 a) (hD0 a)
  have hyr0 : ∀ a, 0 ≤ yr a := fun a => by rw [hyD']; exact div_nonneg (hQv0 a) (hD0 a)
  have hxle : ∀ a, x ≤ xr a := argminF_spec hk xr
  have hyle : ∀ a, y ≤ yr a := argminF_spec hk yr
  have hxD : ∀ a, x * Dv a ≤ Rv a := by
    intro a
    rcases (hD0 a).lt_or_eq with hpos | hzero
    · exact (le_div_iff₀ hpos).mp (hxD' a ▸ hxle a)
    · rw [← hzero, mul_zero]; exact hRv0 a
  have hyD : ∀ a, y * Dv a ≤ Qv a := by
    intro a
    rcases (hD0 a).lt_or_eq with hpos | hzero
    · exact (le_div_iff₀ hpos).mp (hyD' a ▸ hyle a)
    · rw [← hzero, mul_zero]; exact hQv0 a
  have hxeq : x * Dv ix = Rv ix := by
    rcases (hD0 ix).lt_or_eq with hpos | hzero
    · show xr ix * Dv ix = Rv ix
      rw [hxD']; exact div_mul_cancel₀ _ hpos.ne'
    · have h1 : su.cv ix + Rv ix + Qv ix = 0 := hzero.symm
      have : Rv ix = 0 := by linarith [hcv0 ix, hRv0 ix, hQv0 ix]
      rw [← hzero, mul_zero, this]
  have hyeq : y * Dv iy = Qv iy := by
    rcases (hD0 iy).lt_or_eq with hpos | hzero
    · show yr iy * Dv iy = Qv iy
      rw [hyD']; exact div_mul_cancel₀ _ hpos.ne'
    · have h1 : su.cv iy + Rv iy + Qv iy = 0 := hzero.symm
      have : Qv iy = 0 := by linarith [hcv0 iy, hRv0 iy, hQv0 iy]
      rw [← hzero, mul_zero, this]
  -- the separation of the failing row in shares
  have hQvv : Qv v = wgt * Rv v := by
    have h := hQu
    rw [normVal_eq' C, normVal_eq' C, ← hQv, ← haf.hRv] at h
    rw [← mul_div_assoc, div_left_inj₀ (hrb v).ne'] at h
    exact h
  have hsepD : thθ k * Dv i < |Qv i - wgt * Rv i| := by
    have h := hsep
    rw [normVal_eq' C, normVal_eq' C, ← hQv, ← haf.hRv] at h
    have e1 : su.cv i / B.rawBankVal i + Rv i / B.rawBankVal i + Qv i / B.rawBankVal i =
        Dv i / B.rawBankVal i := by
      show _ = (su.cv i + Rv i + Qv i) / B.rawBankVal i
      ring
    have e2 : Qv i / B.rawBankVal i - wgt * (Rv i / B.rawBankVal i) =
        (Qv i - wgt * Rv i) / B.rawBankVal i := by ring
    rw [e1, e2, abs_div, abs_of_pos (hrb i), ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (hrb i)] at h
    exact h
  have hθ := thθ_pos hk
  have hθ3 := thθ_le hk
  -- the room left by the refunds
  have hroom : thθ k / 2 ≤ 1 - (x + y) := by
    by_cases hnull : ∃ a, Dv a = 0
    · obtain ⟨a₀, ha₀⟩ := hnull
      have h1 : x ≤ 0 := by have := hxle a₀; rwa [hxD', ha₀, div_zero] at this
      have h2 : y ≤ 0 := by have := hyle a₀; rwa [hyD', ha₀, div_zero] at this
      linarith
    · push Not at hnull
      have hDpos : ∀ a, 0 < Dv a := fun a => (hD0 a).lt_of_ne (hnull a).symm
      have hpq : xr i + yr i ≤ 1 := by
        rw [hxD', hyD', ← add_div, div_le_one (hDpos i)]
        show Rv i + Qv i ≤ su.cv i + Rv i + Qv i
        linarith [hcv0 i]
      have hyv : yr v = wgt * xr v := by rw [hyD', hxD', hQvv, mul_div_assoc]
      have hPw : xr v + wgt * xr v ≤ 1 := by
        rw [← hyv, hxD', hyD', ← add_div, div_le_one (hDpos v)]
        show Rv v + Qv v ≤ su.cv v + Rv v + Qv v
        linarith [hcv0 v]
      have hsep' : thθ k < |yr i - wgt * xr i| := by
        rw [hyD', hxD', ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (hDpos i),
          lt_div_iff₀ (hDpos i)]
        exact hsepD
      have := a2_shares hθ hw0.le hw1 hpq hPw hsep' (hxle i) (hxle v) (hyle i) (hyv ▸ hyle v)
      linarith
  -- the bank of the division
  have hHU : H.toSet ⊆ slotListSet (usedList S) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨H, mem_usedList.mpr (Or.inl ⟨jH, rfl⟩), hx⟩
  have hTU : (sp7 S (jT (!as))).toSet ⊆ slotListSet (usedList S) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨_, mem_usedList.mpr (Or.inl ⟨jT (!as), rfl⟩), hx⟩
  have hRaH : Ra.toSet ⊆ H.toSet := H.prefixAt_subset pm
  have hRX : slotListSet R ⊆ slotListSet X := hc.pre.cover ▸ Set.subset_union_right
  have hRaR : Disjoint Ra.toSet (slotListSet R) :=
    ((hXU.mono_left hRX).mono_right (hRaH.trans hHU)).symm
  have hQR : Disjoint Q.toSet (slotListSet R) :=
    ((hXU.mono_left hRX).mono_right (hQ.trans hTU)).symm
  have hrem : SlotsDisjoint (Ra :: Q :: R) := by
    refine List.pairwise_cons.mpr ⟨fun T hT => ?_, List.pairwise_cons.mpr ⟨fun T hT =>
      hQR.mono_right fun x hx => Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩, hc.pre.hRdisj⟩⟩
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hRaQ
    · exact hRaR.mono_right fun x hx => Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩
  have hremset : slotListSet (Ra :: Q :: R) = Ra.toSet ∪ (Q.toSet ∪ slotListSet R) := by
    rw [slotListSet_cons, slotListSet_cons]
  have hremval : ∀ a, (W a).val (slotListSet (Ra :: Q :: R)) = Dv a := by
    intro a
    rw [hremset, (W a).val_union_disjoint (Disjoint.union_right hRaQ hRaR)
      (Q.measurableSet.union (measurableSet_slotListSet _)),
      (W a).val_union_disjoint hQR (measurableSet_slotListSet _), ← haf.hRv a, ← hQv a,
      ← hc.hsu.cv_eq a]
    show _ = su.cv a + Rv a + Qv a
    ring
  have hremsub : slotListSet (Ra :: Q :: R) ⊆ Set.Ioc 0 1 := by
    rw [hremset]
    refine Set.union_subset (hRaH.trans (sp7_sub hS C jH))
      (Set.union_subset (hQ.trans (sp7_sub hS C _)) (hRX.trans hc.pre.hXsub))
  have hcover : (⋃ b, slotListSet (L.hold b)) ∪ slotListSet (Ra :: Q :: R) = Set.Ioc 0 1 := by
    rw [hL.2.2.1, Set.sdiff_union_of_subset hremsub]
  have hdisj : ∀ b, Disjoint (slotListSet (L.hold b)) (slotListSet (Ra :: Q :: R)) := fun b =>
    Set.disjoint_sdiff_left.mono_left (hL.hold_subset b)
  have hremVals : ∀ a, Rv a :: Qv a :: Rs a = (Ra :: Q :: R).map fun s => (W a).val s.toSet := by
    intro a; rw [List.map_cons, List.map_cons, hRs a, haf.hRv a, hQv a]
  have hlen : (Ra :: Q :: R).length ≤ (1000 * (k + 2)) ^ 10 := by
    have := hc.pre.hRlen
    simp only [List.length_cons]
    calc R.length + 1 + 1 ≤ 4 := by omega
      _ ≤ 1000 * (k + 2) := by omega
      _ ≤ (1000 * (k + 2)) ^ 10 := Nat.le_self_pow (by norm_num) _
  have hρ0 : ∀ b, 0 ≤ fRef tx ty x y b := by
    intro b; unfold fRef
    have := hxr0 ix; have := hyr0 iy
    split_ifs <;> linarith
  have hSum := fRef_sum tx ty x y
  have hΔ : 0 < 1 - ∑ b : Fin k, fRef tx ty x y b := by rw [hSum]; linarith
  -- the shortfall of the division
  have hM2 := (hc.hw as).M2_perf
  have hq0 : 0 < lastQ k := by rw [lastQ_eq_ypow]; exact ypow_pos hk 498
  have hκ := κA_pos hk
  have hshort0 : ∀ a, G.rowShortfall (fun a' b' => (table a' b' + L.tbl a' b') +
      fRef tx ty x y b' * (W a').val (slotListSet (Ra :: Q :: R))) (w as).M2 a ≤
      κA k * Rv a + 40 * lastQ k * su.cv a := by
    intro a
    have hc0 : 0 ≤ κA k * Rv a + 40 * lastQ k * su.cv a := by
      have := hRv0 a; have := hcv0 a; positivity
    refine OracleLastStep2.rowShortfall_le_of_forall _ _ a hc0 fun l hl => ?_
    simp only [hremval a]
    have hMa := hM2 a
    have e1 := abs_le.mp (hval a l hl)
    have e2 := abs_le.mp (hval a ((w as).M2 a) hMa)
    have hsv : Afull (ApreOf A0 obsF as) (w as) a l -
        Afull (ApreOf A0 obsF as) (w as) a ((w as).M2 a) ≤ κA k * Rv a :=
      le_trans (G.sub_le_rowShortfall _ _ hl) (haf.hsv as a)
    have t1 : (if l = tx then x else 0) * Dv a - (if l = tx then Rv a else 0) ≤ 0 := by
      split_ifs
      · linarith [hxD a]
      · simp
    have t2 : (if l = ty then y else 0) * Dv a - (if l = ty then Qv a else 0) ≤ 0 := by
      split_ifs
      · linarith [hyD a]
      · simp
    have t3 : (if (w as).M2 a = tx then Rv a else 0) -
        (if (w as).M2 a = tx then x else 0) * Dv a = 0 := by
      split_ifs with h
      · have hai : a = ix := (w as).M2.injective h
        rw [hai, hxeq]; ring
      · ring
    have t4 : (if (w as).M2 a = ty then Qv a else 0) -
        (if (w as).M2 a = ty then y else 0) * Dv a = 0 := by
      split_ifs with h
      · have hai : a = iy := (w as).M2.injective h
        rw [hai, hyeq]; ring
      · ring
    have f1 : fRef tx ty x y l * Dv a =
        (if l = tx then x else 0) * Dv a + (if l = ty then y else 0) * Dv a := by
      unfold fRef; ring
    have f2 : fRef tx ty x y ((w as).M2 a) * Dv a =
        (if (w as).M2 a = tx then x else 0) * Dv a +
          (if (w as).M2 a = ty then y else 0) * Dv a := by
      unfold fRef; ring
    rw [f1, f2]
    linarith [e1.1, e1.2, e2.1, e2.2]
  obtain ⟨hκτ, hqτ⟩ := fail_tax hk (k := k)
  have hshort : ∀ a, G.rowShortfall (fun a' b' => (table a' b' + L.tbl a' b') +
      fRef tx ty x y b' * (W a').val (slotListSet (Ra :: Q :: R))) (w as).M2 a ≤
      tauParam k * ((1 - ∑ b : Fin k, fRef tx ty x y b) *
        (W a).val (slotListSet (Ra :: Q :: R))) := by
    intro a
    refine (hshort0 a).trans ?_
    rw [hremval a, hSum]
    have hτ : 0 ≤ tauParam k := by rw [tauParam_eq_ypow]; exact (ypow_pos hk 12).le
    have h1 : κA k * Rv a ≤ tauParam k * (thθ k / 2) * Rv a :=
      mul_le_mul_of_nonneg_right hκτ (hRv0 a)
    have h2 : 40 * lastQ k * su.cv a ≤ tauParam k * (thθ k / 2) * su.cv a :=
      mul_le_mul_of_nonneg_right hqτ (hcv0 a)
    have h3 : tauParam k * (thθ k / 2) * (Rv a + su.cv a) ≤
        tauParam k * ((1 - (x + y)) * Dv a) := by
      have h4 : (thθ k / 2) * (Rv a + su.cv a) ≤ (1 - (x + y)) * Dv a := by
        have h5 : Rv a + su.cv a ≤ Dv a := by
          show _ ≤ su.cv a + Rv a + Qv a
          linarith [hQv0 a]
        have h6 : 0 ≤ Rv a + su.cv a := by linarith [hRv0 a, hcv0 a]
        calc thθ k / 2 * (Rv a + su.cv a) ≤ (1 - (x + y)) * (Rv a + su.cv a) :=
              mul_le_mul_of_nonneg_right hroom h6
          _ ≤ (1 - (x + y)) * Dv a := mul_le_mul_of_nonneg_left h5 (by linarith)
      have := mul_le_mul_of_nonneg_left h4 hτ
      linarith
    linarith
  -- the evidence
  have hev : UnitEvidence.Valid W id G (Ra :: Q :: R) (fun b _ => fRef tx ty x y b)
      (fEv (Ra :: Q :: R) Dv xr (thθ k) i v) := by
    unfold fEv
    by_cases hnull : ∃ a, Dv a = 0
    · rw [ite_eq_left hnull]
      obtain ⟨a₀, ha₀⟩ := hnull
      refine constRefund_null W hrem _ hΔ (i₀ := a₀) (i₁ := v) ?_ ?_
      · rw [hremval, ha₀]
      · rw [hremval]
        show 0 < su.cv v + Rv v + Qv v
        linarith [hcv0 v, hQv0 v, haf.hvpos]
    · rw [ite_eq_right hnull]
      push Not at hnull
      have hDpos : ∀ a, 0 < Dv a := fun a => (hD0 a).lt_of_ne (hnull a).symm
      refine constRefund_measured W hrem _ hΔ (fun a => by rw [hremval]; exact hDpos a) _ i v
        (zpow19000_le hk) ?_
      have hsum : ∀ (c : ℕ) (hc : c < (Ra :: Q :: R).length) (a : Fin k),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Ra :: Q :: R).length => j.val = c),
            (W a).val ((Ra :: Q :: R).get j).toSet = (W a).val ((Ra :: Q :: R).get ⟨c, hc⟩).toSet :=
        fun c hc a => sum_filter_val_get (Ra :: Q :: R) (fun s => (W a).val s.toSet) c hc
      by_cases hgap : thθ k / 4 ≤ |xr i - xr v|
      · simp only [hgap, ite_true]
        rw [hsum 0 (by simp) i, hsum 0 (by simp) v, hremval, hremval]
        simp only [List.get_eq_getElem, List.getElem_cons_zero]
        rw [← haf.hRv, ← haf.hRv]
        exact hgap
      · simp only [hgap, ite_false]
        rw [hsum 1 (by simp) i, hsum 1 (by simp) v, hremval, hremval]
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← hQv, ← hQv]
        have hyv : yr v = wgt * xr v := by rw [hyD', hxD', hQvv, mul_div_assoc]
        have hsep' : thθ k < |yr i - wgt * xr i| := by
          rw [hyD', hxD', ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (hDpos i),
            lt_div_iff₀ (hDpos i)]
          exact hsepD
        rcases a2_gap hw0.le hw1 hθ hsep' (P := xr v) with h | h
        · exact absurd h hgap
        · rw [← hyv] at h
          exact h
  refine ⟨constRefund_valid W (Set.Ioc 0 1) table L.hold (Ra :: Q :: R) _ _ (w as).M2 _
    (thθ k / 2) _ hL.1 hrem hL.2.1 hdisj hcover hremVals ?_ hρ0 (zpow84_le hk)
    (by rw [hSum]; exact hroom) (fRef_card tx ty x y) hM2 hshort hev ?_, trivial⟩
  · intro a b hab
    rw [hL.2.2.2 a b hab]; rfl
  · exact hlen

end FailDiv

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AG: The fail handler is valid -/

section FailSpec

variable {k m : ℕ} {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {hk : 1 ≤ k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ} {su : Setup k}
  {obsF : Bool → Fin k → Fin k → ℝ} {w : Bool → WRes k}

theorem failTree_spec (hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF w)
    (mm : ℕ) {as : Bool} {v : Fin k} {Xa Ya : CakeSlot} {zx zy : Fin k → ℝ} {pm : ℝ}
    {Rv : Fin k → ℝ} (haf : AnchorFacts W B G r S A0 obsF w as v Xa Ya zx zy pm Rv)
    {t : Fin k} {Q : CakeSlot} {wgt : ℝ} {i : Fin k}
    (hff : FailFacts W B (su.sh (!as)) ((sp7 S jH).prefixAt pm).toSet
      (fun i => su.cv i / B.rawBankVal i) v t Q wgt i) :
    RWTree.Spec W (ExitPost W G table mm)
      (failBudget k G d (edgeCost G (holdOf (ents (fBase S X hk d su as (w as).wG)))) R.length)
      (failTree hk table G d S X R held A0 su w as v pm Rv Q i) := by
  classical
  have hQ : Q.toSet ⊆ (sp7 S (jT (!as))).toSet :=
    hff.2.1.trans ((hc.hsu.sh_part (!as)).subset_shell t)
  have hv := failPieces hc as pm hQ
  unfold failTree failBudget
  dsimp only
  have hfbd : ∀ t, SlotsDisjoint (holdOf (ents (fBase S X hk d su as (w as).wG)) t) := fun t =>
    sublist_append_right_disj (hv.base_disj t)
  refine (readEdges_spec W G _ hfbd).bind fun ob hob => ?_
  refine (readBk_spec W G d S).bind fun bv hbv => ?_
  have hhs := readSlots_spec W [(sp7 S jH).suffixAt pm]
  have htq := readSlots_spec W (slotMinus (sp7 S (jT (!as))) Q)
  have hqs := readSlots_spec W [Q]
  rw [show ([(sp7 S jH).suffixAt pm] : List CakeSlot).length = 1 from rfl] at hhs
  rw [show (slotMinus (sp7 S (jT (!as))) Q).length = 2 from rfl] at htq
  rw [show ([Q] : List CakeSlot).length = 1 from rfl] at hqs
  refine hhs.bind fun hs hhs' => ?_
  refine htq.bind fun tq htq' => ?_
  refine hqs.bind fun qs hqs' => ?_
  refine (readSlots_spec W R).map fun Rs hRs => ?_
  have hbase : ∀ a t, (a, t) ∈ G.edges → (A0 a t - table a t) + ob a t =
      (W a).val (slotListSet (held t ++ holdOf (ents (fBase S X hk d su as (w as).wG)) t)) := by
    intro a t hat
    rw [hc.pre.hA0 a t hat, hob a t hat, val_append_disj (W a) (hv.base_disj t)]
    ring
  have hpv : FVOk W G d (fPiece S [(sp7 S jH).suffixAt pm] (slotMinus (sp7 S (jT (!as))) Q))
      (fPV bv (fun a => (hs a).sum) (fun a => (tq a).sum)) := by
    refine ⟨fun a jb hab => ?_, fun a i => ?_⟩
    · change bv a jb = (W a).val (slotListSet [S.homeBackup jb])
      rw [slotListSet_singleton]; exact hbv a jb hab
    · rcases fin2_cases i with rfl | rfl
      · change (hs a).sum = (W a).val (slotListSet [(sp7 S jH).suffixAt pm])
        rw [hhs' a, slotListSet_singleton]; simp
      · change (tq a).sum = (W a).val (slotListSet (slotMinus (sp7 S (jT (!as))) Q))
        rw [htq' a, val_slotListSet_eq_sum (W a) _ (slotsDisjoint_slotMinus _ _)]
  have hQv : ∀ a, (fun a => (qs a).sum) a = (W a).val Q.toSet := by
    intro a; show (qs a).sum = _; rw [hqs' a]; simp
  refine failDiv_valid hc mm haf hff hQv hRs _ (validOn_fOwn hv hbase hpv _ _) fun a t hat => ?_
  have h := fail_value hc as pm hQ (A0 := A0) (obsF := obsF) hbase hpv
    ((w as).M2 (argminF hk (fShare su.cv Rv (fun a => (qs a).sum) Rv)))
    ((w as).M2 (argminF hk (fShare su.cv Rv (fun a => (qs a).sum) (fun a => (qs a).sum)))) a t hat
  rw [← haf.hRv a, ← hQv a] at h
  exact h

end FailSpec

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AH: The completion step -/

section Costs

variable {k : ℕ}

/-- A title of least degree is read by at most `|G| / k` buyers. -/
lemma k_mul_titleDeg_le (G : BipOpenGraph (Fin k) (Fin k)) {d : Fin k}
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l) : k * G.titleDeg d ≤ G.numEdges := by
  rw [← G.sum_titleDeg]
  calc k * G.titleDeg d = ∑ _l : Fin k, G.titleDeg d := by simp
    _ ≤ ∑ l : Fin k, G.titleDeg l := Finset.sum_le_sum fun l _ => hd l

lemma edgeCost_xBase (G : BipOpenGraph (Fin k) (Fin k)) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool)
    (G' : Fin k → CakeSlot) (Hs : CakeSlot) (wG : Fin k → CakeSlot) :
    edgeCost G (holdOf (ents (xBase S X hk d su a G' Hs wG))) ≤
      3 * G.numEdges + (6 + (restList S X).length) * G.titleDeg d := by
  refine edgeCost_le G _ d (fun t ht => ?_) ?_
  · rw [holdOf_xBase, ite_eq_right (fun h => ht h.symm)]; simp
  · rw [holdOf_xBase, ite_eq_left rfl]; simp; omega

lemma edgeCost_fBase (G : BipOpenGraph (Fin k) (Fin k)) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k) (su : Setup k) (a : Bool)
    (wG : Fin k → CakeSlot) :
    edgeCost G (holdOf (ents (fBase S X hk d su a wG))) ≤
      3 * G.numEdges + (6 + (restList S X).length) * G.titleDeg d := by
  refine edgeCost_le G _ d (fun t ht => ?_) ?_
  · rw [holdOf_fBase, ite_eq_right (fun h => ht h.symm)]; simp
  · rw [holdOf_fBase, ite_eq_left rfl]; simp; omega

lemma edgeCost_fixHold (G : BipOpenGraph (Fin k) (Fin k)) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X : List CakeSlot) (hk : 1 ≤ k) (d : Fin k) (su : Setup k)
    (a : Bool) :
    edgeCost G (fixHold S X hk d su a) ≤
      4 * G.numEdges + (9 + (restList S X).length) * G.titleDeg d :=
  edgeCost_le G _ d (fun t ht => fixHold_length_le S X hk d su a t ht)
    (fixHold_length_d S X hk d su a).le

/-- The uniform budget of the pass and fail handlers. -/
def handlerBudget (k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (n Rlen : ℕ) : ℕ :=
  (3 * G.numEdges + (6 + n) * G.titleDeg d) +
    (bkCost G d + (k * 2 + (k * 2 + (k * Rlen + (1 + payOpenBound k G.numEdges 3)))))

lemma passBudget_le (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) {ec n : ℕ} (Rlen : ℕ)
    (hec : ec ≤ 3 * G.numEdges + (6 + n) * G.titleDeg d) :
    passBudget k G d ec Rlen ≤ handlerBudget k G d n Rlen := by
  unfold passBudget handlerBudget; omega

lemma failBudget_le (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) {ec n : ℕ} (Rlen : ℕ)
    (hec : ec ≤ 3 * G.numEdges + (6 + n) * G.titleDeg d) :
    failBudget k G d ec Rlen ≤ handlerBudget k G d n Rlen := by
  unfold failBudget handlerBudget; omega

end Costs

section FixHoldGeo

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}

lemma fixHold_sub (hk : 1 ≤ k) {X : List CakeSlot} (d : Fin k) (su : Setup k) (a : Bool)
    (hsh : IsConsecutiveShellPartition hk (sp7 S (jT a)) (su.sh a))
    (hbp : IsConsecutiveShellPartition hk S.baseRemainder su.baseG) (t : Fin k) :
    ∀ T ∈ fixHold S X hk d su a t,
      T.toSet ⊆ slotListSet (usedList S) ∪ slotListSet (restList S X) := by
  have hU : ∀ T ∈ usedList S, T.toSet ⊆ slotListSet (usedList S) ∪ slotListSet (restList S X) :=
    fun T hT x hx => Or.inl (Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩)
  have hpub : ∀ i : Fin 7, sp7 S i ∈ usedList S := fun i => mem_usedList.mpr (Or.inl ⟨i, rfl⟩)
  intro T hT
  rw [fixHold_eq] at hT
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with (rfl | rfl | rfl | rfl) | hT
  · exact hU _ (mem_usedList.mpr (Or.inr (Or.inr (mem_bkList.mpr ⟨t, 0, rfl⟩))))
  · exact hU _ (mem_usedList.mpr (Or.inr (Or.inr (mem_bkList.mpr ⟨t, 1, rfl⟩))))
  · exact (hsh.subset_shell _).trans (hU _ (hpub _))
  · exact (hbp.subset_shell _).trans (hU _ (mem_usedList.mpr (Or.inr (Or.inl rfl))))
  · by_cases hdt : d = t
    · rw [ite_eq_left hdt] at hT
      simp only [List.mem_append, parkedOf, List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | hT
      · exact hU _ (hpub _)
      · exact hU _ (hpub _)
      · exact hU _ (hpub _)
      · exact hU _ (hpub _)
      · exact hU _ (hpub _)
      · exact fun x hx => Or.inr (Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩)
    · rw [ite_eq_right hdt] at hT; simp at hT

end FixHoldGeo

section FillDef

variable {k : ℕ}

/-- The constant of the query bound of the completion step. -/
def C_fill_const : ℕ := 1000

open Classical in
/-- The completed layouts: a layout whose shortfall is within the reserve's tolerance is granted.
Otherwise both layouts fail, and the anchor stage, the rebalancing and the pass or fail handler
return an exit. -/
noncomputable def fillTail {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) (w₁ w₂ : WRes k) : RWTree k (FillResult k) :=
  if ∀ i, G.rowShortfall (fun i t => A0 i t + (obsF true i t + w₁.ow i t)) w₁.M2 i ≤
      fillTol k * su.cv i then
    .pure (filledOut S X (hm1.trans hmk) d su true w₁ (obsF true))
  else if ∀ i, G.rowShortfall (fun i t => A0 i t + (obsF false i t + w₂.ow i t)) w₂.M2 i ≤
      fillTol k * su.cv i then
    .pure (filledOut S X (hm1.trans hmk) d su false w₂ (obsF false))
  else
    (anchorTree (hm1.trans hmk) B table G M r S A0 obsF (fun a => cond a w₁ w₂)
      fun as v Xa Ya zx zy pm Rv =>
        c4Tree (hm1.trans hmk) B table G M r d S su as v Rv
          (fun G' => passTree (hm1.trans hmk) (hm1.trans hmk) table G r d S X R held A0 su obsF
            (fun a => cond a w₁ w₂) as v Xa Ya zx zy pm Rv G')
          (fun _ Q _ i => failTree (hm1.trans hmk) table G d S X R held A0 su
            (fun a => cond a w₁ w₂) as v pm Rv Q i)).map FillResult.exit

/-- The working-slot steps of the two layouts. -/
noncomputable def fillW {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) : RWTree k (FillResult k) :=
  (wTree (hm1.trans hmk) B table G M r (sp7 S (jW true)) (ApreOf A0 obsF true)).bind fun res₁ =>
  match res₁ with
  | .inl out => .pure (.exit out)
  | .inr w₁ =>
  (wTree (hm1.trans hmk) B table G M r (sp7 S (jW false)) (ApreOf A0 obsF false)).bind
    fun res₂ =>
  match res₂ with
  | .inl out => .pure (.exit out)
  | .inr w₂ => fillTail hm1 hmk G r d B table M S X R held A0 su obsF w₁ w₂

open Classical in
/-- The base test: every fixed holding must agree with the reference buyer, and a failed test is
a discrepant slot. -/
noncomputable def fillAfter {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) : RWTree k (FillResult k) :=
  if hb : ∃ x : Bool × Fin k × Fin k, (x.2.1, x.2.2) ∈ G.edges ∧
      τb k < |(A0 x.2.1 x.2.2 - table x.2.1 x.2.2 + obsF x.1 x.2.1 x.2.2) /
          B.rawBankVal x.2.1 -
        capC B (lastStockParams k m hm1 hmk G r d) r d held su.ρ / B.rawBankVal r| then
    (discExit B table G M r (Classical.choose hb).2.1
      (held (Classical.choose hb).2.2 ++
        fixHold S X (hm1.trans hmk) d su (Classical.choose hb).1 (Classical.choose hb).2.2)).map
      FillResult.exit
  else fillW hm1 hmk G r d B table M S X R held A0 su obsF

/-- **The completion step.** Cut the reference grants, read the fixed holdings of the two
layouts, run the base test, and complete both layouts with their working slots. -/
noncomputable def fillComplement {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) : RWTree k (FillResult k) :=
  (setupTree (hm1.trans hmk) B S X R held r d).bind fun su =>
  (fixedTree S X (hm1.trans hmk) d su G).bind fun obsF =>
  fillAfter hm1 hmk G r d B table M S X R held A0 su obsF

end FillDef

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AI: The completion step is valid -/

section FillSpec

variable {k m : ℕ}

lemma tau_base (hk : 1 ≤ k) : tau_0_tol 35 k + 2 * τb k ≤ ypow k 34 := by
  rw [tau0_eq_ypow]; unfold τb
  have h1 := ypow_succ_le hk 34
  have h2 : ypow k 40 ≤ ypow k 35 := ypow_anti hk (by norm_num)
  have := ypow_pos hk 34
  linarith

/-- The budget of the anchor stage with its handlers. -/
def tailBudget (k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (n Rlen : ℕ) : ℕ :=
  anchorBudget k (k + (3 * k + 2 + (2 * G.numEdges + 2 * k) + handlerBudget k G d n Rlen))

/-- The budget of the working-slot step. -/
def wBudget (k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) : ℕ :=
  k + (G.numEdges + (G.numEdges + (3 * k + 2 + (k + G.numEdges))))

/-- The budget after the fixed readings. -/
def postFixBudget (k m : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) (n Rlen : ℕ) : ℕ :=
  (2 * (2 * m + (9 + n)) + 3 * k) + (wBudget k G + (wBudget k G + tailBudget k G d n Rlen))

variable {hm1 : 1 ≤ m} {hmk : m ≤ k} {G : BipOpenGraph (Fin k) (Fin k)} {r d : Fin k}
  {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock (lastStockParams k m hm1 hmk G r d)}
  {X R : List CakeSlot} {held : Fin k → List CakeSlot} {A0 : Fin k → Fin k → ℝ}

theorem fillTail_spec (hk2 : 2 ≤ k)
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0)
    {su : Setup k} (hsu : SetupValid W B S X R held (hm1.trans hmk) r d su)
    {obsF : Bool → Fin k → Fin k → ℝ}
    (hobs : ∀ a i t, (i, t) ∈ G.edges →
      obsF a i t = (W i).val (slotListSet (fixHold S X (hm1.trans hmk) d su a t)))
    {w₁ w₂ : WRes k}
    (hw₁ : WResValid W B G M r (hm1.trans hmk) (sp7 S (jW true)) (ApreOf A0 obsF true) w₁)
    (hw₂ : WResValid W B G M r (hm1.trans hmk) (sp7 S (jW false)) (ApreOf A0 obsF false) w₂) :
    RWTree.Spec W (FillPost W (lastStockParams k m hm1 hmk G r d) table X R A0)
      (tailBudget k G d (restList S X).length R.length)
      (fillTail hm1 hmk G r d B table M S X R held A0 su obsF w₁ w₂) := by
  classical
  have hk : 1 ≤ k := hm1.trans hmk
  unfold fillTail
  by_cases h1 : ∀ i, G.rowShortfall (fun i t => A0 i t + (obsF true i t + w₁.ow i t))
      w₁.M2 i ≤ fillTol k * su.cv i
  · rw [ite_eq_left h1]
    exact .pure (filledOut_post hk hpre hsu true hw₁ (obsF true) (hobs true)
      fun i => by rw [← hsu.cv_eq i]; exact h1 i)
  rw [ite_eq_right h1]
  by_cases h2 : ∀ i, G.rowShortfall (fun i t => A0 i t + (obsF false i t + w₂.ow i t))
      w₂.M2 i ≤ fillTol k * su.cv i
  · rw [ite_eq_left h2]
    exact .pure (filledOut_post hk hpre hsu false hw₂ (obsF false) (hobs false)
      fun i => by rw [← hsu.cv_eq i]; exact h2 i)
  rw [ite_eq_right h2]
  -- both layouts fail
  have hAf : ∀ (a : Bool) (w' : WRes k), Afull (ApreOf A0 obsF a) w' =
      fun i t => A0 i t + (obsF a i t + w'.ow i t) := by
    intro a w'; funext i t; unfold Afull ApreOf; ring
  have hc : StageCtx hm1 hmk G r d W B table M hk S X R held A0 su obsF
      (fun a => cond a w₁ w₂) := by
    refine ⟨hpre, hsu, hobs, fun a => ?_, fun a => ?_⟩
    · cases a
      · exact hw₂
      · exact hw₁
    · cases a
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        refine ⟨i, ?_⟩
        unfold svOf
        change fillTol k * su.cv i < G.rowShortfall (Afull (ApreOf A0 obsF false) w₂) w₂.M2 i
        rw [hAf]; exact hi
      · push Not at h1
        obtain ⟨i, hi⟩ := h1
        refine ⟨i, ?_⟩
        unfold svOf
        change fillTol k * su.cv i < G.rowShortfall (Afull (ApreOf A0 obsF true) w₁) w₁.M2 i
        rw [hAf]; exact hi
  refine (anchorTree_spec hc m _ _ fun as v X' Y zx zy pm Rv haf => ?_).map fun out hout => hout
  refine c4Tree_spec hc m haf (handlerBudget k G d (restList S X).length R.length) _
    (fun G' hpf => ?_) _ (fun t Q wgt i hff => ?_)
  · exact (passTree_spec hk2 hk hc m haf hpf).mono_budget
      (passBudget_le G d _ (edgeCost_xBase G S X hk d su _ _ _ _))
  · exact (failTree_spec hc m haf hff).mono_budget
      (failBudget_le G d _ (edgeCost_fBase G S X hk d su _ _))

theorem fillW_spec (hk2 : 2 ≤ k)
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0)
    {su : Setup k} (hsu : SetupValid W B S X R held (hm1.trans hmk) r d su)
    {obsF : Bool → Fin k → Fin k → ℝ}
    (hobs : ∀ a i t, (i, t) ∈ G.edges →
      obsF a i t = (W i).val (slotListSet (fixHold S X (hm1.trans hmk) d su a t)))
    (hApre : ∀ a i, G.rowShortfall (ApreOf A0 obsF a) M i ≤ ypow k 34 * B.rawBankVal i) :
    RWTree.Spec W (FillPost W (lastStockParams k m hm1 hmk G r d) table X R A0)
      (wBudget k G + (wBudget k G + tailBudget k G d (restList S X).length R.length))
      (fillW hm1 hmk G r d B table M S X R held A0 su obsF) := by
  have hk : 1 ≤ k := hm1.trans hmk
  have C : InnerCtx W B G table M := hpre.ctx
  have hS := hpre.hS
  unfold fillW
  refine (wTree_spec C m r (sp7 S (jW true)) (sp7_sub hS C _) rfl (wnum k hk)
    (sp7_ref hS C _) (fun i => sp7_lower hS C _ i) (ApreOf A0 obsF true) (hApre true)).bind
    fun res₁ hres₁ => ?_
  cases res₁ with
  | inl out => exact .pure hres₁
  | inr w₁ =>
  refine (wTree_spec C m r (sp7 S (jW false)) (sp7_sub hS C _) rfl (wnum k hk)
    (sp7_ref hS C _) (fun i => sp7_lower hS C _ i) (ApreOf A0 obsF false) (hApre false)).bind
    fun res₂ hres₂ => ?_
  cases res₂ with
  | inl out => exact .pure hres₂
  | inr w₂ => exact fillTail_spec hk2 hpre hsu hobs hres₁ hres₂

theorem fillAfter_spec (hk2 : 2 ≤ k)
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0)
    {su : Setup k} (hsu : SetupValid W B S X R held (hm1.trans hmk) r d su)
    {obsF : Bool → Fin k → Fin k → ℝ}
    (hobs : ∀ a i t, (i, t) ∈ G.edges →
      obsF a i t = (W i).val (slotListSet (fixHold S X (hm1.trans hmk) d su a t))) :
    RWTree.Spec W (FillPost W (lastStockParams k m hm1 hmk G r d) table X R A0)
      (postFixBudget k m G d (restList S X).length R.length)
      (fillAfter hm1 hmk G r d B table M S X R held A0 su obsF) := by
  classical
  have hk : 1 ≤ k := hm1.trans hmk
  have C : InnerCtx W B G table M := hpre.ctx
  have hS := hpre.hS
  have hRest := restFacts hS C.hbank hpre.hX hpre.hXsub hpre.hXarms
  have hXU := X_used_disj hS hpre.hXarms
  have hrb := B.hRawPos
  have hXlen : X.length ≤ 2 * m + 2 := hpre.hXlen
  have hnlen := hRest.len
  unfold fillAfter
  by_cases hb : ∃ x : Bool × Fin k × Fin k, (x.2.1, x.2.2) ∈ G.edges ∧
      τb k < |(A0 x.2.1 x.2.2 - table x.2.1 x.2.2 + obsF x.1 x.2.1 x.2.2) /
          B.rawBankVal x.2.1 -
        capC B (lastStockParams k m hm1 hmk G r d) r d held su.ρ / B.rawBankVal r|
  · -- the base test fails: a discrepant slot
    rw [dite_eq_left hb]
    obtain ⟨hit, hgt⟩ := Classical.choose_spec hb
    generalize Classical.choose hb = x at hit hgt ⊢
    obtain ⟨a, i, t⟩ := x
    have hfsub := fixHold_sub hk (X := X) d su a (hsu.sh_part a) hsu.base_part t
    have hfset : slotListSet (fixHold S X hk d su a t) ⊆
        slotListSet (usedList S) ∪ slotListSet (restList S X) := slotListSet_sub_of hfsub
    have hheldX : slotListSet (held t) ⊆ slotListSet X :=
      (Set.subset_iUnion (fun t' => slotListSet (held t')) t).trans
        (hpre.cover ▸ Set.subset_union_left)
    have hLd : SlotsDisjoint (held t ++ fixHold S X hk d su a t) :=
      slotsDisjoint_append (hpre.held_disj t)
        (fixHold_disj hS hRest hk su a (hsu.sh_part a) hsu.base_part t)
        ((Disjoint.union_right hXU hRest.disjX.symm).mono hheldX hfset)
    have hUsub : slotListSet (usedList S) ⊆ Set.Ioc 0 1 :=
      slotListSet_sub_of (usedList_sub hS C.hbank)
    have hL : ∀ T ∈ held t ++ fixHold S X hk d su a t, T.toSet ⊆ Set.Ioc 0 1 := by
      intro T hT
      rcases List.mem_append.mp hT with h | h
      · have hT : T.toSet ⊆ slotListSet X := fun x hx => hheldX (Set.mem_iUnion₂.mpr ⟨T, h, hx⟩)
        exact hT.trans hpre.hXsub
      · exact (hfsub T h).trans (Set.union_subset hUsub hRest.sub)
    have hlen : (held t ++ fixHold S X hk d su a t).length ≤
        2 * m + (9 + (restList S X).length) := by
      rw [List.length_append]
      have h1 : (held t).length ≤ 2 * m := (hpre.held_arms t).1
      have h2 : (fixHold S X hk d su a t).length ≤ 9 + (restList S X).length := by
        by_cases htd : t = d
        · rw [htd, fixHold_length_d]
        · have := fixHold_length_le S X hk d su a t htd; omega
      omega
    have hc : gapThr k * ((held t ++ fixHold S X hk d su a t).length : ℝ) ≤ τb k := by
      have h := gap_le_small hk (held t ++ fixHold S X hk d su a t).length 40 ?_ (by norm_num)
      · unfold τb
        exact h
      · have h1 : (held t ++ fixHold S X hk d su a t).length ≤ 1000 * k := by omega
        have h2 : (((held t ++ fixHold S X hk d su a t).length : ℕ) : ℝ) ≤ ((1000 * k : ℕ) : ℝ) :=
          by exact_mod_cast h1
        push_cast at h2; exact h2
    have hvi : (W i).val (slotListSet (held t ++ fixHold S X hk d su a t)) =
        A0 i t - table i t + obsF a i t := by
      rw [val_append_disj (W i) hLd, hpre.hA0 i t hit, hobs a i t hit]; ring
    have hvr : (W r).val (slotListSet (held t ++ fixHold S X hk d su a t)) =
        capC B (lastStockParams k m hm1 hmk G r d) r d held su.ρ := by
      rw [val_append_disj (W r) hLd]; exact ref_identity hk hpre hsu a t
    have hsum := disc_of_list C r i _ hLd hvi hvr hgt
    refine ((discExit_spec C m r i _ hL hc hsum).map fun out hout => hout).mono_budget ?_
    unfold postFixBudget
    omega
  · rw [dite_eq_right hb]
    push Not at hb
    -- the base test passes: the fixed layouts are within tolerance of the entrance table
    have hApre : ∀ a i, G.rowShortfall (ApreOf A0 obsF a) M i ≤ ypow k 34 * B.rawBankVal i := by
      intro a i
      have hτ := tau_base hk
      have h0 : 0 ≤ ypow k 34 * B.rawBankVal i := by
        have := ypow_pos hk 34; have := hrb i; positivity
      refine OracleLastStep2.rowShortfall_le_of_forall _ _ i h0 fun l hl => ?_
      have hMi := C.hM i
      have h1 := (abs_le.mp (hb ⟨a, i, l⟩ hl)).2
      have h2 := (abs_le.mp (hb ⟨a, i, M i⟩ hMi)).1
      have h3 : table i l - table i (M i) ≤ tau_0_tol 35 k * B.rawBankVal i := by
        refine (G.sub_le_rowShortfall table M hl).trans ?_
        rw [C.rawBankVal_eq]; exact C.hshort i
      set c := capC B (lastStockParams k m hm1 hmk G r d) r d held su.ρ / B.rawBankVal r
      have e1 : A0 i l - table i l + obsF a i l ≤ (c + τb k) * B.rawBankVal i := by
        rw [sub_le_iff_le_add, div_le_iff₀ (hrb i)] at h1; linarith
      have e2 : (c - τb k) * B.rawBankVal i ≤ A0 i (M i) - table i (M i) + obsF a i (M i) := by
        rw [le_sub_iff_add_le, le_div_iff₀ (hrb i)] at h2; linarith
      unfold ApreOf
      nlinarith [hrb i]
    refine (fillW_spec hk2 hpre hsu hobs hApre).mono_budget ?_
    unfold postFixBudget
    omega

theorem fillComplement_spec (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock (lastStockParams k m hm1 hmk G r d))
    (X R : List CakeSlot) (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ)
    (hpre : FillPreExt W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0) :
    RWTree.Spec W (FillPost W (lastStockParams k m hm1 hmk G r d) table X R A0)
      (C_fill_const * ((lastStockParams k m hm1 hmk G r d).G.numEdges +
        k * (lastStockParams k m hm1 hmk G r d).m + k))
      (fillComplement hm1 hmk G r d B table M S X R held A0) := by
  have hk : 1 ≤ k := hm1.trans hmk
  have C : InnerCtx W B G table M := hpre.ctx
  have hS := hpre.hS
  have hRest := restFacts hS C.hbank hpre.hX hpre.hXsub hpre.hXarms
  have hXlen : X.length ≤ 2 * m + 2 := hpre.hXlen
  have hRlen := hpre.hRlen
  have hnlen := hRest.len
  unfold fillComplement
  refine ((setupTree_spec hk hpre).bind
    (q₂ := 2 * (4 * G.numEdges + (9 + (restList S X).length) * G.titleDeg d) +
      postFixBudget k m G d (restList S X).length R.length) fun su hsu => ?_).mono_budget ?_
  · refine ((fixedTree_spec hS hRest hk d su hsu.sh_part hsu.base_part G).bind
      (q₂ := postFixBudget k m G d (restList S X).length R.length) fun obsF hobs =>
        fillAfter_spec hk2 hpre hsu hobs).mono_budget ?_
    have h1 := edgeCost_fixHold G S X hk d su true
    have h2 := edgeCost_fixHold G S X hk d su false
    omega
  · -- the total
    show _ ≤ 1000 * (G.numEdges + k * m + k)
    have hkD := k_mul_titleDeg_le G hd
    have hnD : (9 + (restList S X).length) * G.titleDeg d ≤ 15 * G.numEdges := by
      have h1 : 9 + (restList S X).length ≤ 15 * k := by omega
      calc (9 + (restList S X).length) * G.titleDeg d ≤ (15 * k) * G.titleDeg d :=
            Nat.mul_le_mul_right _ h1
        _ = 15 * (k * G.titleDeg d) := by ring
        _ ≤ 15 * G.numEdges := Nat.mul_le_mul_left _ hkD
    have h6D : (6 + (restList S X).length) * G.titleDeg d ≤
        (9 + (restList S X).length) * G.titleDeg d := Nat.mul_le_mul_right _ (by omega)
    have hkR : k * R.length ≤ 2 * k := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hRlen
    unfold postFixBudget tailBudget wBudget handlerBudget anchorBudget bkCost payOpenBound
    clear * - hk2 hm1 hmk hXlen hRlen hnlen hkD hnD h6D hkR
    generalize (restList S X).length = n at *
    generalize G.titleDeg d = D at *
    generalize G.numEdges = E at *
    have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    generalize k - 1 = km1 at *
    generalize (9 + n) * D = P9 at *
    generalize (6 + n) * D = P6 at *
    generalize k * D = PkD at *
    generalize k * R.length = PkR at *
    generalize k * m = Pkm at *
    linarith

end FillSpec

end LeanCubic.UpperBound.OracleLastFiller

namespace LeanCubic.UpperBound.OracleLastFiller

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part AJ: The calibrated filler and the non-fine branches -/

/-- **The completion step as a `CalibratedFiller`**, for a depot of least degree. -/
noncomputable def calibratedFiller {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l) :
    OracleLastStep2b.CalibratedFiller k (OracleLastStep1.lastStockParams k m hm1 hmk G r d) where
  run B table M S X R held A0 := fillComplement hm1 hmk G r d B table M S X R held A0
  C_fill := C_fill_const
  spec W B table M S X R held A0 hpre :=
    fillComplement_spec hk2 hm1 hmk G r d hd W B table M S X R held A0 (FillPre.toExt hpre)

/-- The non-fine branches of the last scale, run with the calibrated filler. -/
noncomputable def runNonFineWithFiller {n k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (buyers : Fin k ↪ Fin n) (st : TightState k)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d)) :
    RWTree n (UnitLastOutcome k) :=
  runNonFineCalibrated buyers st (calibratedFiller hk2 hm1 hmk G r d hd) cs

/-- **The non-fine branches with the calibrated filler** return a valid outcome on `(0, 1]`, whose
continuations either delete at least `min(m, max deg) / 32` incidences or halve the degree of a
title, within `(3 C_fill + 60) (|G| + k m + k)` queries. -/
theorem runNonFineWithFiller_spec {n k m : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) (r d : Fin k)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (st : TightState k) (hst : st.Valid V buyers G bank scores)
    (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (lastStockParams k m hm1 hmk G r d) cs)
    (hnf : ¬ IsFineState cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out)
      ((3 * C_fill_const + 60) * (G.numEdges + k * m + k))
      (runNonFineWithFiller hk2 hm1 hmk G r d hd buyers st cs) :=
  runNonFineCalibrated_spec V buyers G bank scores hm1 hmk r d
    (calibratedFiller hk2 hm1 hmk G r d hd) st hst hpos cs hcs hnf

end LeanCubic.UpperBound.OracleLastFiller
