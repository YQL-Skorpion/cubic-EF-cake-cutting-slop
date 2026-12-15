import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The last scale: the Section F.5 decision table at `E = ∅` on the unit slot

This module runs the decision table of Section F.5, specialized to an empty held chart, on a pair
of stopped layouts of the unit slot `(0, 1]` minus the reserve `C`. It serves the fine branch and
the fixed placements (equal stock, a null reserve, comparable stock) of Lemma C.5 at the last
scale. Every run returns a valid `UnitLastOutcome` with its charge, or reaches the calibrated exit,
which leaves layout `0` and the reserve `[C0]` intact for the caller's payment.

## The input (`StoppedTwoLayouts`, `StoppedTwoLayouts.Valid`)

Each layout `a` partitions `(0, 1] \ C` into a core, the consecutive grants of its own payment
shell, two home backups at every title, and five whole slots at the depot. These are the anchor
host, the calibration host, the other layout's shell, and two exchange hosts that carry the signed
pairs found in the other layout. The recorded tables are exact on the open edges only. Both
shortfalls are at most `P_list D̂_i` with `P_list = (1000 k)^4` and `D̂_i = max(D_i, p_i)`, where
`p_i = |v_i(Z) - c_i|` after a failed calibration and `p_i = 0` otherwise. Every detected
discrepancy `D_i` comes with a signed pair of equal reference value that row `i` values at least
`D_i / 2` apart.

## The decision table (`runUnitF5Audit`)

1. A discrepancy above `F / (100 k K_tax)` separates its row from the reference buyer, or from the
   calibration attainer, on `(0, 1]` (`pickMeasured`).
2. Otherwise every row marks `K_tax D̂_i` on the anchor host, and the anchor `R` ends at the latest
   mark. With no demand at all, layout `0` is exact on the reserve and only the pool exits remain.
3. A signed attainer reads its pair in every row and extends the anchor to cover `K_tax |z_i|`,
   which gives (F.2). We retain the layout that did not supply the pair.
4. The attaining row reads the shell grants of the retained layout, and Lemma C.4 withdraws the
   anchor by shifting their boundaries (`TK.withdrawAnchorMemo` at `θ = x`).
5. A failed shift returns the division of Lemma A.2 on `C ⊔ R ⊔ Q` in the source layout. The anchor
   host and the retained shell move to the titles of the rows of least crop share, swapping with
   home backups, and both crops are refunded at those least shares (`a2Leaf_valid`).
6. After a passed shift, the retained layout is an account on `C ⊔ R` of tolerance
   `P_list K_tax⁻¹ + 12 θ` (`post_retained`). Null rows give a completion or a null division, and
   reserve shares that differ by more than `ω` give a measured division (`poolExit_valid`).
7. An auxiliary attainer withdraws `Z` from its host, and Lemma C.3 measures the statistic
   `(1 + 1_Z - 1_C) / 2` on `C ⊔ R ⊔ Z` (`lemma_C3_audit_withdrawal_separation`, `c3Outcome_valid`).
8. A funded signed attainer installs its arms by Section C.3 and pays the degree-halving exchange
   (`fundInput_on`, `fundedExchangeOpen_specOn`). An unfunded one reaches the calibrated exit, where
   (F.4) gives `D̂_i ≤ 5 t c_i` with every `c_i > 0` and a passed calibration
   (`calibrated_of_unfunded`).

## Precision (Appendix G.4)

With `x = xBase k = (1000 k)^{-83}`, both modes use `θ = x` and `ω = x^44`. Comparable or fixed
placements use `K_tax⁻¹ = x^4`, `t = x^5` and `e₀ = q = x^6`. Fine trials use `K_tax⁻¹ = x^15`,
`t = x^16` and `e₀ = η = x^17`. The residual density `θ / 2` of Lemma A.2 is at least
`(1000 k)^{-84}`, and `e₀ / t = x` pays for the installation errors.

## Main results

* `runUnitF5Audit_spec`: every run satisfies `F5UnitResult.Sem` within
  `C_f5_unit (|G| + k m + k)` queries, where `C_f5_unit = 100`.
* `LayOn`, `compactExit_validOn`, `payOpen_specOn`, `FundedOn`, `fundedExchangeOpen_specOn`: the
  open-edge payments of `OracleLastStep2c`, restated for tables that are exact on open edges only.
  The protocols are unchanged; their outcomes read the tables only there.
* `poolExit_valid`, `a2Leaf_valid`, `c3Outcome_valid`, `fundInput_on`, `calibrated_of_unfunded`:
  the exits.

## Choices

* The signed pairs of a layout lie in its two dedicated exchange hosts. A pair found on the
  calibration host must first be moved there by the prefix comparison of Section F.5.
* Lemma A.2 needs both crop hosts at the titles of its minimizing rows, so every title keeps two
  home backups, interchangeable with the anchor host and the shells up to `5 e₀ c_i` in the rows
  that read them. The refund rates are least shares over the positive rows (`twoCropPos`), so the
  division is null exactly when some row is null on `C ⊔ R ⊔ Q`.
* The auxiliary attainer always returns Lemma C.3's division. That lemma derives the funding from the
  failed calibration and the passed share test.
-/

namespace LeanCubic.UpperBound.OracleLastF5Audit

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory
open scoped BigOperators

/-! ## Part A: Holding layouts read on open edges, and open-edge versions of the payments

The payments of `OracleLastStep2c` ask for the whole table `L.tbl a t` of a holding layout, for every
pair `(a, t)`. Their protocols and outcomes use only the entries on open edges `(a, t) ∈ G.edges`
(matchings, shortfalls, subsidies, forcing losses and the outcome validity all look only there). We
restate the specs with tables that are exact on open edges only. -/

/-- A holding layout whose table is exact on the open edges of `G`. -/
def LayOn {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (outside : Set ℝ) (L : HoldLayout k) : Prop :=
  (∀ t, SlotsDisjoint (L.hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (L.hold t₁)) (slotListSet (L.hold t₂))) ∧
  (⋃ t : Fin k, slotListSet (L.hold t)) = outside ∧
  (∀ a t, (a, t) ∈ G.edges → L.tbl a t = (V (rd a)).val (slotListSet (L.hold t)))

lemma LayOn.hold_subset {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {outside : Set ℝ} {L : HoldLayout k}
    (hL : LayOn V rd G outside L) (t : Fin k) :
    slotListSet (L.hold t) ⊆ outside := by
  rw [← hL.2.2.1]; exact Set.subset_iUnion (fun t' => slotListSet (L.hold t')) t

lemma LayOn.of_valid {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {outside : Set ℝ} {L : HoldLayout k}
    (hL : L.Valid V rd outside) : LayOn V rd G outside L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun a t _ => hL.2.2.2 a t⟩

theorem compactExit_validOn {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (pool : List CakeSlot) (hpool : SlotsDisjoint pool)
    (poolVal : Fin k → ℝ) (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet pool))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (L₀ : HoldLayout k) (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (hL₀ : LayOn V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (piece : List CakeSlot) (hpiece : SlotsDisjoint piece) (hpiece_sub : slotListSet piece ⊆ slotListSet pool)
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

section JoinRawOn

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {pool : List CakeSlot} {L : HoldLayout k} {grants : Fin k → List CakeSlot} {tail : CakeSlot}
  {G : BipOpenGraph (Fin k) (Fin k)}

lemma joinRawOn_facts
    (hout_disj : Disjoint outside (slotListSet pool))
    (hout_cover : outside ∪ slotListSet pool = bankSet)
    (hL : LayOn V rd G outside L)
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

end JoinRawOn

theorem payOpen_specOn {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (runRefVal : ℝ) (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (L₀ : HoldLayout k) (hL₀ : LayOn V rd G outside L₀) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (L : HoldLayout k) (hL : LayOn V rd G outside L) (M : Fin k ≃ Fin k) (hM : G.IsPerfectMatching M)
    (p : Fin k → ℝ)
    (hp_supp : G.IsSupportingSubsidy (fun i l => (scores i l + L.tbl i l) / poolVal i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4) (h : ℝ) (hh : 0 < h) (goal : PayGoal k) (hgoal : goal.Ok G M)
    (hslack : ∀ i l, (i, l) ∈ goal.desig G →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => (scores i' l' + L.tbl i' l') / poolVal i') M p i l)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h runRefVal (poolVal r₀)) /
        (otherSlots.length + 2))
    (hlen : 1 + 2 * (otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V (fun out => out.Valid V rd bankSet G scores ∧ goal.Extra G out ∧
        readLen out ≤ 1 + 2 * (otherSlots.length + 1))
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
    obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinRawOn_facts hout_disj hout_cover hL hgd htsub' hgp
      hgt hcov
    refine .pure ?_
    cases goal with
    | delete D =>
        obtain ⟨hD, hDne, hMD⟩ := hgoal
        refine ⟨⟨hjd, hjc, hjt, hjcov, htpos, htv, ?_, Finset.sdiff_subset,
          Finset.card_lt_card (Finset.sdiff_ssubset hD hDne), fun i => Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩,
          fun a => ?_, fun a b hab hnot => ?_⟩, rfl, by simp [payVerified, readLen]⟩
        · intro a t hat
          rw [hjval a t (Finset.mem_sdiff.mp hat).1]; dsimp only
          rw [hogv a t (Finset.mem_sdiff.mp hat).1]; ring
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
          rw [hjval a b hab, hjval a (M a) (hM a)]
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
          inv_pow_84_le_one hk1, fun _ => by simp, by simp, hMs, fun a => ?_, ?_, ?_⟩, trivial, by simp [payVerified, readLen]⟩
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
    have hc := compactExit_validOn V rd hk1 bankSet outside (runSlot :: otherSlots) hpool poolVal
      hpoolVal hpool_pos hout_disj hout_cover L₀ scores G hL₀ M₀ hM₀ hshort₀ piece hpd hpsub i₁ i₂
      he_pos hgap' hr_le hfloor (by simpa using hlen)
    refine (hc.mono_budget ?_).mono_post fun out ⟨hv, hdiv, hrl⟩ => ⟨hv, ?_, hrl.le⟩
    · simp only [List.length_cons]
      have := Nat.mul_le_mul_left 2 hplen
      omega
    · cases goal <;> cases out <;> simp_all [PayGoal.Extra, IsUnitDivision]



/-- The contract of a funded signed exchange whose saved and installed tables are exact on the open
edges only (`FundedInput.Valid` with `LayOn` in place of `HoldLayout.Valid`). -/
structure FundedOn {n k : ℕ} (V : Fin n → CakeValuation) (bankSet outside : Set ℝ)
    (t₀ ymax e_h : ℝ) (I : FundedInput n k) : Prop where
  hk2 : 2 ≤ k
  pool_disj : SlotsDisjoint (I.runSlot :: I.otherSlots)
  poolVal_eq : ∀ a, I.poolVal a = (V (I.rd a)).val (slotListSet (I.runSlot :: I.otherSlots))
  pool_pos : ∀ a, 0 < I.poolVal a
  runRef_eq : I.runRefVal = (V (I.rd I.r₀)).val I.runSlot.toSet
  runRef_pos : 0 < I.runRefVal
  out_disj : Disjoint outside (slotListSet (I.runSlot :: I.otherSlots))
  out_cover : outside ∪ slotListSet (I.runSlot :: I.otherSlots) = bankSet
  L₀_valid : LayOn V I.rd I.G outside I.L₀
  M₀_perfect : I.G.IsPerfectMatching I.M₀
  t₀_nonneg : 0 ≤ t₀
  t₀_le : t₀ ≤ tauParam k
  M₀_short : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
    t₀ * I.poolVal a
  g_pos : 0 < I.g
  range : ∃ i₁ i₂, I.g ≤ I.y i₂ - I.y i₁
  y_le : ∀ a, |I.y a| ≤ ymax
  install_valid : ∀ j l, j ≠ l → LayOn V I.rd I.G outside (I.install j l)
  install_err : ∀ j l, j ≠ l → ∀ a t, (a, t) ∈ I.G.edges →
    |((I.install j l).tbl a t - I.L₀.tbl a t) / I.poolVal a -
      ((if t = j then I.y a else 0) - (if t = l then I.y a else 0))| ≤ e_h
  e_h_nonneg : 0 ≤ e_h
  e_h_small : 16 * (k : ℝ) ^ 2 * e_h ≤ I.g
  afford : (k : ℝ) ^ 2 * (t₀ + 2 * ymax + 2 * e_h + I.g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4

lemma abs_matchingScore_le_on {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (E : Fin k → Fin k → ℝ)
    {e : ℝ} (hE : ∀ a t, (a, t) ∈ G.edges → |E a t| ≤ e) {M : Fin k ≃ Fin k}
    (hM : G.IsPerfectMatching M) :
    |BipOpenGraph.matchingScore E M| ≤ k * e := by
  unfold BipOpenGraph.matchingScore
  calc |∑ i : Fin k, E i (M i)| ≤ ∑ i : Fin k, |E i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, e := Finset.sum_le_sum fun i _ => hE i (M i) (hM i)
    _ = k * e := by simp

theorem fundedExchangeOpen_specOn {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (I : FundedInput n k) {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    (hI : FundedOn V bankSet outside t₀ ymax e_h I)
    (hfloor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k) / (I.otherSlots.length + 2))
    (hlen : 1 + 2 * (I.otherSlots.length + 1) ≤ (1000 * (k + 2)) ^ 10) :
    RWTree.Spec V
      (fun out => out.Valid V I.rd bankSet I.G I.scores ∧ HalvesDegree I.G out ∧
        readLen out ≤ 1 + 2 * (I.otherSlots.length + 1))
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
    have hLvalid : LayOn V I.rd I.G outside L := by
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
      have h1 := abs_matchingScore_le_on E hE (I.G.mem_perfectMatchings.mp hM)
      have h2 := abs_matchingScore_le_on E hE (I.G.mem_perfectMatchings.mp hM')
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
    have hpay := payOpen_specOn V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
      I.poolVal hI.poolVal_eq hI.pool_pos I.runRefVal hI.runRef_eq hI.runRef_pos hI.out_disj
      hI.out_cover I.G I.scores I.L₀ hI.L₀_valid I.M₀ hI.M₀_perfect hsaved L hLvalid M hMperf p
      hsupp hp_sum (I.hEx / k) (by unfold FundedInput.hEx; positivity) (.delete D)
      ⟨hD, hDne, hMD⟩ (fun i l hil => hslack i l hil) hfloor_hEx hlen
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
    have hpay := payOpen_specOn V hk I.rd I.r₀ bankSet outside I.runSlot I.otherSlots hI.pool_disj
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
    refine hpay.mono_post fun out ⟨hv, hext, hrl⟩ => ⟨hv, ?_, hrl⟩
    cases out with
    | continuation => exact hext.elim
    | completion => trivial
    | division => trivial



/-! ## Part D: The precision modes of Appendix G.4

All quantities are powers of `y = (1000 k)⁻¹` (`OracleLastStep2b.ypow`). With `x = xBase k = y^83`,
the table of Appendix G.4 gives `θ = x`, `ω = x^44`, and for comparable or fixed placements
`K_tax⁻¹ = x^4`, `t = x^5`, `e₀ = q = x^6`, and for fine trials `K_tax⁻¹ = x^15`, `t = x^16`,
`e₀ = η = x^17`. -/

/-- The two precision modes of Appendix G.4. -/
inductive AuditMode
  | compOrFixed
  | fineMode
  deriving DecidableEq

namespace AuditMode

/-- The exponent of `K_tax⁻¹` in powers of `y = (1000k)⁻¹`: `x^4 = y^332` or `x^15 = y^1245`. -/
def kExp : AuditMode → ℕ
  | compOrFixed => 332
  | fineMode => 1245

lemma kExp_ge (mo : AuditMode) : 332 ≤ mo.kExp := by cases mo <;> simp [kExp]

lemma kExp_le (mo : AuditMode) : mo.kExp ≤ 1245 := by cases mo <;> simp [kExp]

/-- The shift tolerance `θ = x`. -/
noncomputable def θ (_mo : AuditMode) (k : ℕ) : ℝ := ypow k 83

/-- `K_tax⁻¹`. -/
noncomputable def Kinv (mo : AuditMode) (k : ℕ) : ℝ := ypow k mo.kExp

/-- The funding trigger `t = x K_tax⁻¹`. -/
noncomputable def t_trig (mo : AuditMode) (k : ℕ) : ℝ := ypow k (mo.kExp + 83)

/-- The interchangeability tolerance `e₀ = x t` of whole stock slots, in reserve units. -/
noncomputable def e0 (mo : AuditMode) (k : ℕ) : ℝ := ypow k (mo.kExp + 166)

/-- The share-range threshold `ω = x^44`. -/
noncomputable def ω (_mo : AuditMode) (k : ℕ) : ℝ := ypow k 3652

lemma θ_eq (mo : AuditMode) (k : ℕ) : mo.θ k = xBase k := by
  unfold θ; rw [ypow_def]; unfold xBase; rfl

lemma ω_eq (mo : AuditMode) (k : ℕ) : mo.ω k = xBase k ^ 44 := by
  unfold ω; rw [ypow_def]; unfold xBase; rw [← pow_mul]

lemma compOrFixed_exps (k : ℕ) :
    compOrFixed.Kinv k = xBase k ^ 4 ∧ compOrFixed.t_trig k = xBase k ^ 5 ∧
      compOrFixed.e0 k = lastQ k := by
  unfold Kinv t_trig e0 lastQ kExp
  simp only [ypow_def]; unfold xBase
  refine ⟨?_, ?_, ?_⟩ <;> rw [← pow_mul]

lemma fineMode_exps (k : ℕ) :
    fineMode.Kinv k = xBase k ^ 15 ∧ fineMode.t_trig k = xBase k ^ 16 ∧
      fineMode.e0 k = lastEta k := by
  unfold Kinv t_trig e0 lastEta kExp
  simp only [ypow_def]; unfold xBase
  refine ⟨?_, ?_, ?_⟩ <;> rw [← pow_mul]

end AuditMode

/-- The reference value `F = (1000 k)^{-3}` of a stock slot. -/
noncomputable def Fv (k : ℕ) : ℝ := ypow k 3

/-- The constant of the calibrated exit: `D̂_i ≤ C_cal t c_i`. -/
def C_cal : ℝ := 100

section Numerics

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma ypow_succ_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1000) (a : ℕ) :
    c * ypow k (a + 1) ≤ ypow k a := by
  rw [ypow_add]
  have h1 := yB_le hk
  have h2 := (ypow_pos hk a).le
  have h3 := (yB_pos hk).le
  have : c * ypow k 1 ≤ 1 := by nlinarith
  nlinarith

lemma k_ypow_succ (a : ℕ) : (k : ℝ) * ypow k (a + 1) = ypow k a / 1000 := by
  rw [ypow_add]
  have h := k_mul_yB hk
  calc (k : ℝ) * (ypow k a * ypow k 1) = ypow k a * ((k : ℝ) * ypow k 1) := by ring
    _ = ypow k a / 1000 := by rw [h]; ring

lemma ypow_le_one (a : ℕ) : ypow k a ≤ 1 := by
  have := ypow_anti hk (Nat.zero_le a)
  have h0 : ypow k 0 = 1 := by rw [ypow_def, pow_zero]
  linarith

lemma gapThr_le_ypow {a : ℕ} (ha : a ≤ 19000) : gapThr k ≤ ypow k a := by
  rw [gapThr_eq]; exact ypow_anti hk ha

end Numerics

lemma zpow84_eq (k : ℕ) : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) = ypow k 84 := by
  rw [zpow_neg, ypow_def, inv_pow]
  congr 1

lemma zpow19000_eq (k : ℕ) : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = gapThr k := by
  unfold gapThr; rfl

/-! ## Part E: Layouts with movable pieces -/

section Pieces

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each slot of a pairwise disjoint list lies in the union. -/
lemma subset_slotListSet_of_mem' {L : List CakeSlot} {S : CakeSlot} (h : S ∈ L) :
    S.toSet ⊆ slotListSet L := by
  intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S, h, hx⟩

/-- The value of a slot with another slot cut out. -/
lemma val_slotMinus (v : CakeValuation) {S T : CakeSlot} (hTS : T.toSet ⊆ S.toSet) :
    v.val (slotListSet (slotMinus S T)) = v.val S.toSet - v.val T.toSet := by
  rw [slotListSet_slotMinus]
  have hd : Disjoint (S.toSet \ T.toSet) T.toSet := Set.disjoint_sdiff_left
  have hu : S.toSet \ T.toSet ∪ T.toSet = S.toSet := Set.sdiff_union_of_subset hTS
  have := v.val_union_disjoint hd T.measurableSet
  rw [hu] at this
  linarith

omit [DecidableEq ι] in
lemma val_ownedHold_eq {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (own : ι → Fin k)
    (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (ownedHold base piece own t)) =
      v.val (slotListSet (base t)) +
        ∑ i, if own i = t then v.val (slotListSet (piece i)) else 0 := by
  rw [val_ownedHold hv own v t, Finset.sum_filter]

omit [Fintype ι] [DecidableEq ι] in
lemma pv_piece_sub {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (i : ι) :
    slotListSet (piece i) ⊆ outside := by
  rw [← hv.cover]
  exact Set.subset_union_of_subset_right (Set.subset_iUnion (fun i => slotListSet (piece i)) i) _

omit [Fintype ι] [DecidableEq ι] in
lemma pv_base_sub {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (t : Fin k) :
    slotListSet (base t) ⊆ outside := by
  rw [← hv.cover]
  exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun t => slotListSet (base t)) t) _

omit [Fintype ι] in
/-- Cutting a set `S` out of one piece. -/
lemma pv_cut {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (i₀ : ι)
    (P : List CakeSlot) (S : Set ℝ) (hP : SlotsDisjoint P)
    (hPset : slotListSet P = slotListSet (piece i₀) \ S) (hS : S ⊆ slotListSet (piece i₀)) :
    PiecesValid (outside \ S) base (Function.update piece i₀ P) := by
  have hsub : ∀ i, slotListSet (Function.update piece i₀ P i) ⊆ slotListSet (piece i) := by
    intro i
    by_cases h : i = i₀
    · subst h; rw [Function.update_self, hPset]; exact Set.sdiff_subset
    · rw [Function.update_of_ne h]
  refine ⟨hv.base_disj, hv.base_cross, fun i => ?_, fun i j hij => ?_, fun t i => ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h; rw [Function.update_self]; exact hP
    · rw [Function.update_of_ne h]; exact hv.piece_disj i
  · exact (hv.piece_cross hij).mono (hsub i) (hsub j)
  · exact (hv.base_piece t i).mono_right (hsub i)
  · rw [← hv.cover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro (⟨t, hx⟩ | ⟨i, hx⟩)
      · refine ⟨Or.inl ⟨t, hx⟩, fun hxS => ?_⟩
        exact Set.disjoint_left.mp (hv.base_piece t i₀) hx (hS hxS)
      · refine ⟨Or.inr ⟨i, hsub i hx⟩, fun hxS => ?_⟩
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, hPset] at hx; exact hx.2 hxS
        · rw [Function.update_of_ne h] at hx
          exact Set.disjoint_left.mp (hv.piece_cross h) hx (hS hxS)
    · rintro ⟨(⟨t, hx⟩ | ⟨i, hx⟩), hxS⟩
      · exact Or.inl ⟨t, hx⟩
      · right
        refine ⟨i, ?_⟩
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, hPset]; exact ⟨hx, hxS⟩
        · rw [Function.update_of_ne h]; exact hx

omit [Fintype ι] in
/-- Splitting one piece into two, the second index carrying the empty list before. -/
lemma pv_split {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (i₀ i₁ : ι)
    (h01 : i₀ ≠ i₁) (hempty : piece i₁ = []) (P₁ P₂ : List CakeSlot)
    (hP₁ : SlotsDisjoint P₁) (hP₂ : SlotsDisjoint P₂)
    (hd : Disjoint (slotListSet P₁) (slotListSet P₂))
    (hU : slotListSet P₁ ∪ slotListSet P₂ = slotListSet (piece i₀)) :
    PiecesValid outside base (Function.update (Function.update piece i₀ P₁) i₁ P₂) := by
  set piece' := Function.update (Function.update piece i₀ P₁) i₁ P₂
  have h₀ : piece' i₀ = P₁ := by
    simp only [piece']; rw [Function.update_of_ne h01, Function.update_self]
  have h₁ : piece' i₁ = P₂ := by simp only [piece']; rw [Function.update_self]
  have hothers : ∀ i, i ≠ i₀ → i ≠ i₁ → piece' i = piece i := by
    intro i hi0 hi1
    simp only [piece']; rw [Function.update_of_ne hi1, Function.update_of_ne hi0]
  have hP₁sub : slotListSet P₁ ⊆ slotListSet (piece i₀) := hU ▸ Set.subset_union_left
  have hP₂sub : slotListSet P₂ ⊆ slotListSet (piece i₀) := hU ▸ Set.subset_union_right
  -- every new piece sits inside an old piece, with `i₁` sent to `i₀`
  let φ : ι → ι := fun i => if i = i₁ then i₀ else i
  have hsub : ∀ i, slotListSet (piece' i) ⊆ slotListSet (piece (φ i)) := by
    intro i
    by_cases h1 : i = i₁
    · subst h1; rw [h₁]; simp only [φ, ite_true]; exact hP₂sub
    · by_cases h0 : i = i₀
      · subst h0; rw [h₀]; simp only [φ, h1, ite_false]; exact hP₁sub
      · rw [hothers i h0 h1]; simp only [φ, h1, ite_false]; exact le_rfl
  refine ⟨hv.base_disj, hv.base_cross, fun i => ?_, fun i j hij => ?_, fun t i => ?_, ?_⟩
  · by_cases h1 : i = i₁
    · subst h1; rw [h₁]; exact hP₂
    · by_cases h0 : i = i₀
      · subst h0; rw [h₀]; exact hP₁
      · rw [hothers i h0 h1]; exact hv.piece_disj i
  · by_cases hφ : φ i = φ j
    · -- the pair is `{i₀, i₁}`
      have hpair : (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) := by
        simp only [φ] at hφ
        by_cases hi : i = i₁ <;> by_cases hj : j = i₁ <;> simp only [hi, hj, ite_true, ite_false] at hφ
        · exact absurd (hi.trans hj.symm) hij
        · exact Or.inr ⟨hi, hφ.symm⟩
        · exact Or.inl ⟨hφ, hj⟩
        · exact absurd hφ hij
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show Disjoint (slotListSet (piece' i)) (slotListSet (piece' j))
        rw [h₀, h₁]; exact hd
      · show Disjoint (slotListSet (piece' i)) (slotListSet (piece' j))
        rw [h₀, h₁]; exact hd.symm
    · exact (hv.piece_cross hφ).mono (hsub i) (hsub j)
  · exact (hv.base_piece t (φ i)).mono_right (hsub i)
  · rw [← hv.cover]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩; exact ⟨φ i, hsub i hx⟩
    · rintro ⟨i, hx⟩
      by_cases h1 : i = i₁
      · subst h1; rw [hempty, slotListSet_nil] at hx; exact hx.elim
      · by_cases h0 : i = i₀
        · subst h0
          rw [← hU] at hx
          rcases hx with hx | hx
          · exact ⟨i, by rw [h₀]; exact hx⟩
          · exact ⟨i₁, by rw [h₁]; exact hx⟩
        · exact ⟨i, by rw [hothers i h0 h1]; exact hx⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Replacing the bases by others with the same union. -/
lemma pv_rebase {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece)
    (base' : Fin k → List CakeSlot) (hd : ∀ t, SlotsDisjoint (base' t))
    (hc : Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (base' t₁)) (slotListSet (base' t₂)))
    (hU : (⋃ t, slotListSet (base' t)) = ⋃ t, slotListSet (base t)) :
    PiecesValid outside base' piece := by
  have hsub : ∀ t, slotListSet (base' t) ⊆ ⋃ t, slotListSet (base t) := by
    intro t; rw [← hU]; exact Set.subset_iUnion (fun t => slotListSet (base' t)) t
  refine ⟨hd, hc, hv.piece_disj, hv.piece_cross, fun t i => ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hxi => ?_
    obtain ⟨t', ht'⟩ := Set.mem_iUnion.mp (hsub t hx)
    exact Set.disjoint_left.mp (hv.base_piece t' i) ht' hxi
  · rw [hU]; exact hv.cover

end Pieces

/-! ## Part F: Readings, marks and choices -/

section Readings

variable {k : ℕ}

/-- Every buyer reads the slot `S` (`k` queries). -/
noncomputable def readAll (S : CakeSlot) : RWTree k (Fin k → ℝ) :=
  runFin k fun a => RWTree.askEval a S.leftEnd S.rightEnd

lemma askEval_slot_spec (W : Fin k → CakeValuation) (a : Fin k) (S : CakeSlot) :
    RWTree.Spec W (fun r => r = (W a).val S.toSet) 1 (RWTree.askEval a S.leftEnd S.rightEnd) :=
  (RWTree.Spec.askEval a S.hLeft S.hLe S.hRight).mono_post fun r hr => by
    rw [hr, CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc _ S.hLe]

lemma readAll_spec (W : Fin k → CakeValuation) (S : CakeSlot) :
    RWTree.Spec W (fun v => ∀ a, v a = (W a).val S.toSet) k (readAll S) := by
  have h := spec_runFin (V := W) k (fun a r => r = (W a).val S.toSet) (fun _ => 1)
    (fun a => RWTree.askEval a S.leftEnd S.rightEnd) (fun a => askEval_slot_spec W a S)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-- Buyer `a` reads the slots `S s` for every `s` (`k` queries). -/
noncomputable def readBy (a : Fin k) (S : Fin k → CakeSlot) : RWTree k (Fin k → ℝ) :=
  runFin k fun s => RWTree.askEval a (S s).leftEnd (S s).rightEnd

lemma readBy_spec (W : Fin k → CakeValuation) (a : Fin k) (S : Fin k → CakeSlot) :
    RWTree.Spec W (fun v => ∀ s, v s = (W a).val (S s).toSet) k (readBy a S) := by
  have h := spec_runFin (V := W) k (fun s r => r = (W a).val (S s).toSet) (fun _ => 1)
    (fun s => RWTree.askEval a (S s).leftEnd (S s).rightEnd) (fun s => askEval_slot_spec W a (S s))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-- Read the slot `S t` in buyer `a`'s measure whenever `c a t` holds. -/
noncomputable def readWhere (c : Fin k → Fin k → Prop) [DecidableRel c] (S : Fin k → CakeSlot) :
    RWTree k (Fin k → Fin k → ℝ) :=
  (runFin k fun t => runFin k fun a =>
    if c a t then RWTree.askEval a (S t).leftEnd (S t).rightEnd else .pure 0).map
    fun r a t => r t a

lemma readWhere_spec (W : Fin k → CakeValuation) (c : Fin k → Fin k → Prop) [DecidableRel c]
    (S : Fin k → CakeSlot) :
    RWTree.Spec W (fun v => ∀ a t, c a t → v a t = (W a).val (S t).toSet)
      (∑ t : Fin k, ∑ a : Fin k, if c a t then 1 else 0) (readWhere c S) := by
  have hinner : ∀ t, RWTree.Spec W (fun r => ∀ a, c a t → r a = (W a).val (S t).toSet)
      (∑ a : Fin k, if c a t then 1 else 0)
      (runFin k fun a => if c a t then RWTree.askEval a (S t).leftEnd (S t).rightEnd
        else .pure 0) := by
    intro t
    refine spec_runFin k (fun a r => c a t → r = (W a).val (S t).toSet)
      (fun a => if c a t then 1 else 0) _ fun a => ?_
    by_cases h : c a t
    · simp only [h, ite_true]
      exact (askEval_slot_spec W a (S t)).mono_post fun r hr _ => hr
    · have h1 : (if c a t then (1 : ℕ) else 0) = 0 := by simp [h]
      have h2 : (if c a t then RWTree.askEval a (S t).leftEnd (S t).rightEnd else .pure 0) =
          (.pure 0 : RWTree k ℝ) := by simp [h]
      rw [h1, h2]
      exact .pure fun hc => absurd hc h
  exact (spec_runFin k _ _ _ hinner).map fun r hr a t hc => hr t a hc

/-- The number of readers of the titles. -/
lemma sum_readers_eq (G : BipOpenGraph (Fin k) (Fin k)) :
    (∑ t : Fin k, ∑ a : Fin k, if (a, t) ∈ G.edges then 1 else 0) = G.numEdges := by
  rw [← G.sum_titleDeg]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_boole]
  simp [BipOpenGraph.titleDeg, BipOpenGraph.readers]

/-- Readings at the readers of each title and of the depot `d`. -/
lemma sum_readers_depot_le (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l) :
    (∑ t : Fin k, ∑ a : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 1 else 0) ≤
      2 * G.numEdges := by
  have h1 : ∀ t, (∑ a : Fin k, if (a, t) ∈ G.edges ∨ (a, d) ∈ G.edges then 1 else 0) ≤
      (∑ a : Fin k, if (a, t) ∈ G.edges then 1 else 0) + G.titleDeg d := by
    intro t
    have hd' : G.titleDeg d = ∑ a : Fin k, if (a, d) ∈ G.edges then 1 else 0 := by
      rw [Finset.sum_boole]; simp [BipOpenGraph.titleDeg, BipOpenGraph.readers]
    rw [hd', ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h₁ : (a, t) ∈ G.edges <;> by_cases h₂ : (a, d) ∈ G.edges <;> simp [h₁, h₂]
  have h2 : k * G.titleDeg d ≤ G.numEdges := by
    rw [← G.sum_titleDeg]
    calc k * G.titleDeg d = ∑ _l : Fin k, G.titleDeg d := by simp
      _ ≤ ∑ l : Fin k, G.titleDeg l := Finset.sum_le_sum fun l _ => hd l
  calc _ ≤ ∑ t : Fin k, ((∑ a : Fin k, if (a, t) ∈ G.edges then 1 else 0) + G.titleDeg d) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = G.numEdges + k * G.titleDeg d := by
        rw [Finset.sum_add_distrib, sum_readers_eq]; simp
    _ ≤ 2 * G.numEdges := by omega

/-- Every buyer cuts from `start` to her own target (`k` queries). -/
noncomputable def cutAll (start : ℝ) (tgt : Fin k → ℝ) : RWTree k (Fin k → ℝ) :=
  runFin k fun a => RWTree.askCut a start (tgt a)

lemma cutAll_spec (W : Fin k → CakeValuation) {start : ℝ} (h0 : 0 ≤ start) (h1 : start ≤ 1)
    (tgt : Fin k → ℝ) (ht : ∀ a, 0 ≤ tgt a ∧ tgt a ≤ (W a).val (Set.Icc start 1)) :
    RWTree.Spec W (fun b => ∀ a, start ≤ b a ∧ b a ≤ 1 ∧ (W a).val (Set.Icc start (b a)) = tgt a)
      k (cutAll start tgt) := by
  have h := spec_runFin (V := W) k
    (fun a b => start ≤ b ∧ b ≤ 1 ∧ (W a).val (Set.Icc start b) = tgt a) (fun _ => 1)
    (fun a => RWTree.askCut a start (tgt a))
    (fun a => RWTree.Spec.askCut a h0 h1 (ht a).1 (ht a).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-- Every buyer marks her target from `start`, using `start` itself for a zero target
(at most `k` queries). -/
noncomputable def markAll (start : ℝ) (tgt : Fin k → ℝ) : RWTree k (Fin k → ℝ) :=
  runFin k fun a => if tgt a = 0 then .pure start else RWTree.askCut a start (tgt a)

lemma markAll_spec (W : Fin k → CakeValuation) {start : ℝ} (h0 : 0 ≤ start) (h1 : start ≤ 1)
    (tgt : Fin k → ℝ) (ht : ∀ a, 0 ≤ tgt a ∧ tgt a ≤ (W a).val (Set.Icc start 1)) :
    RWTree.Spec W (fun b => ∀ a, start ≤ b a ∧ b a ≤ 1 ∧
        (W a).val (Set.Icc start (b a)) = tgt a ∧ (tgt a = 0 → b a = start))
      k (markAll start tgt) := by
  have h := spec_runFin (V := W) k
    (fun a b => start ≤ b ∧ b ≤ 1 ∧ (W a).val (Set.Icc start b) = tgt a ∧ (tgt a = 0 → b = start))
    (fun _ => 1) (fun a => if tgt a = 0 then .pure start else RWTree.askCut a start (tgt a))
    (fun a => by
      by_cases hz : tgt a = 0
      · have e : (if tgt a = 0 then (.pure start : RWTree k ℝ) else RWTree.askCut a start (tgt a))
            = .pure start := by simp [hz]
        rw [e]
        refine .pure ⟨le_rfl, h1, ?_, fun _ => rfl⟩
        rw [Set.Icc_self, (W a).val_singleton, hz]
      · have e : (if tgt a = 0 then (.pure start : RWTree k ℝ) else RWTree.askCut a start (tgt a))
            = RWTree.askCut a start (tgt a) := by simp [hz]
        rw [e]
        exact (RWTree.Spec.askCut a h0 h1 (ht a).1 (ht a).2).mono_post
          fun b ⟨hb1, hb2, hb3⟩ => ⟨hb1, hb2, hb3, fun hc => absurd hc hz⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-- The prefix of a host ending at a cut point has exactly the target value. -/
lemma val_prefixAt_of_cut (v : CakeValuation) (H : CakeSlot) {b tgt : ℝ} (hb : H.leftEnd ≤ b)
    (hval : v.val (Set.Icc H.leftEnd b) = tgt) (htgt : tgt ≤ v.val H.toSet) :
    v.val (H.prefixAt b).toSet = tgt := by
  have hcl : H.clamp b = min b H.rightEnd := by
    unfold CakeSlot.clamp; exact max_eq_right (le_min hb H.hLe)
  change v.val (Set.Ioc H.leftEnd (H.clamp b)) = tgt
  rw [hcl]
  rcases le_total b H.rightEnd with hbr | hbr
  · rw [min_eq_left hbr, LastScale.val_Ioc_eq_val_Icc _ hb, hval]
  · rw [min_eq_right hbr]
    refine le_antisymm ?_ htgt
    rw [← hval]
    exact v.val_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hbr))

lemma le_val_prefixAt_of_cut (v : CakeValuation) (H : CakeSlot) {b b' tgt : ℝ}
    (hb : H.leftEnd ≤ b) (hbb : b ≤ b')
    (hval : v.val (Set.Icc H.leftEnd b) = tgt) (htgt : tgt ≤ v.val H.toSet) :
    tgt ≤ v.val (H.prefixAt b').toSet := by
  rw [← val_prefixAt_of_cut v H hb hval htgt]
  exact v.val_mono (H.prefixAt_mono hbb)

lemma val_Icc_le_of_sub (v : CakeValuation) (H : CakeSlot) :
    v.val H.toSet ≤ v.val (Set.Icc H.leftEnd 1) :=
  v.val_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl H.hRight))

end Readings

section Choices

variable {k : ℕ}

/-- A maximizer of `f`. -/
noncomputable def argmaxF (hk : 1 ≤ k) (f : Fin k → ℝ) : Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ f ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

lemma le_argmaxF (hk : 1 ≤ k) (f : Fin k → ℝ) (i : Fin k) : f i ≤ f (argmaxF hk f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

/-- A minimizer of `f` on `P`, or `dflt` when `P` is empty. -/
noncomputable def argminOn (P : Finset (Fin k)) (f : Fin k → ℝ) (dflt : Fin k) : Fin k :=
  if h : P.Nonempty then Classical.choose (Finset.exists_min_image P f h) else dflt

lemma argminOn_spec {P : Finset (Fin k)} (f : Fin k → ℝ) (dflt : Fin k) (h : P.Nonempty) :
    argminOn P f dflt ∈ P ∧ ∀ j ∈ P, f (argminOn P f dflt) ≤ f j := by
  unfold argminOn
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (Finset.exists_min_image P f h)

end Choices

/-- A table perturbed by at most `e` in every comparison of a row keeps its shortfall within `e`. -/
lemma rowShortfall_le_add {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {A A' : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} (hM : G.IsPerfectMatching M) (a : Fin k) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ l, (a, l) ∈ G.edges → A' a l - A' a (M a) ≤ A a l - A a (M a) + e) :
    G.rowShortfall A' M a ≤ G.rowShortfall A M a + e := by
  have h0 := G.rowShortfall_nonneg_of_mem A (hM a)
  refine OracleLastStep2.rowShortfall_le_of_forall _ M a (by linarith) fun l hl => ?_
  have := G.sub_le_rowShortfall A M hl
  linarith [h l hl]

/-! ## Part G: The stopped two-layout pair -/

/-- Indices of the movable pieces of a stopped layout. `inl (t, b)` is home backup `b` of title
`t`. Among `inr j`: `0` is the anchor host, `1` the calibration host, `2` the other layout's payment
shell, `3` and `4` the first exchange host and its arm, `5` and `6` the second exchange host and its
arm. The arms are empty until the exchange splits them off. -/
abbrev Px (k : ℕ) := (Fin k × Fin 2) ⊕ Fin 7

/-- The other layout. -/
def oth (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

lemma oth_ne (a : Fin 2) : oth a ≠ a := by fin_cases a <;> simp [oth]

lemma oth_oth (a : Fin 2) : oth (oth a) = a := by fin_cases a <;> simp [oth]

/-- The input of the decision table: two stopped layouts of the complement of the reserve, the
special slots, the recorded open-edge tables, and the signed discrepancies detected in the two
layouts. -/
structure StoppedTwoLayouts (k : ℕ) where
  mode : AuditMode
  hk1 : 1 ≤ k
  /-- The reference buyer: every signed pair has equal reference value. -/
  rRef : Fin k
  /-- The depot, a title of minimum degree. -/
  d : Fin k
  /-- The order of the shell grants, depot first. -/
  ord : Fin k ≃ Fin k
  C0 : CakeSlot
  /-- The reserve `C`: `[C0]` or empty. -/
  R_res : List CakeSlot
  calPassed : Bool
  /-- The calibration prefix of Lemma C.3, at its host. -/
  Z : CakeSlot
  calAtt : Fin k
  calFail : Fin k
  anchorHost : CakeSlot
  calHost : CakeSlot
  /-- The payment shell of each layout, and its consecutive grants. -/
  shell : Fin 2 → CakeSlot
  sh : Fin 2 → Fin k → CakeSlot
  hPart : ∀ a, IsConsecutiveShellPartition hk1 (shell a) (sh a)
  /-- The two exchange hosts kept whole at the depot of each layout. -/
  ex1 : Fin 2 → CakeSlot
  ex2 : Fin 2 → CakeSlot
  bk : Fin k × Fin 2 → CakeSlot
  core : Fin 2 → Fin k → List CakeSlot
  M : Fin 2 → (Fin k ≃ Fin k)
  /-- Recorded values of the holdings, exact on open edges. -/
  tbl : Fin 2 → Fin k → Fin k → ℝ
  /-- The discrepancies detected in the two layouts, in entrance units. -/
  D : Fin k → ℝ
  /-- The layout whose transfer list supplied row `i`'s signed pair `(X i, Y i)`. -/
  src : Fin k → Fin 2
  X : Fin k → CakeSlot
  Y : Fin k → CakeSlot

namespace StoppedTwoLayouts

variable {k : ℕ} (inp : StoppedTwoLayouts k)

/-- Fixed holdings of layout `a`: the core and the grant of its own shell. -/
def base (a : Fin 2) (t : Fin k) : List CakeSlot := inp.core a t ++ [inp.sh a (inp.ord.symm t)]

/-- The movable pieces of layout `a`. -/
def piece (a : Fin 2) : Px k → List CakeSlot
  | .inl tb => [inp.bk tb]
  | .inr j => ![[inp.anchorHost], [inp.calHost], [inp.shell (oth a)], [inp.ex1 a], [],
      [inp.ex2 a], []] j

/-- Owners of the pieces in a stopped layout: backups at home, the rest at the depot. -/
def own0 : Px k → Fin k
  | .inl tb => tb.1
  | .inr _ => inp.d

/-- The holdings of layout `a`. -/
noncomputable def hold (a : Fin 2) (t : Fin k) : List CakeSlot :=
  ownedHold (inp.base a) (inp.piece a) inp.own0 t

/-- The complement of the reserve in the unit slot. -/
def outside : Set ℝ := Set.Ioc 0 1 \ slotListSet inp.R_res

/-- The whole slots interchangeable with the home backups. -/
def wholeSlots : List CakeSlot :=
  [inp.anchorHost, inp.shell 0, inp.shell 1, inp.ex1 0, inp.ex1 1, inp.ex2 0, inp.ex2 1]

end StoppedTwoLayouts

section Semantic

variable {k : ℕ}

/-- The auxiliary Lemma C.3 demand `p_i = |v_i(Z) - c_i|` (zero after a passed calibration), in
entrance units. -/
noncomputable def pTrue (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (inp : StoppedTwoLayouts k) (i : Fin k) : ℝ :=
  if inp.calPassed then 0
  else |(W i).val inp.Z.toSet - (W i).val (slotListSet inp.R_res)| / B.rawBankVal i

/-- The audited discrepancy `D̂_i = max(D_i, p_i)`, in entrance units. -/
noncomputable def DhTrue (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (inp : StoppedTwoLayouts k) (i : Fin k) : ℝ :=
  max (inp.D i) (pTrue W B inp i)

end Semantic

/-- **Validity of a stopped two-layout pair.** Both layouts partition the complement of the
reserve, with the anchor host, the calibration host, the other layout's shell and two exchange
hosts whole at the depot and two home backups at every title. Their tables are exact on open
edges, and their shortfalls are bounded by `P_list D̂_i` with `P_list = (1000 k)^4`. Every
detected discrepancy comes with a signed pair of equal reference value on the exchange hosts of
the other layout, worth at least half of it. Whole slots are interchangeable with the backups up
to `5 e₀ c_i` in the rows that read them. A failed calibration comes with its attainer and its
failing row. -/
structure StoppedTwoLayouts.Valid {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ)
    (inp : StoppedTwoLayouts k) : Prop where
  hk2 : 2 ≤ k
  hd : ∀ l, G.titleDeg inp.d ≤ G.titleDeg l
  hord : inp.ord ⟨0, inp.hk1⟩ = inp.d
  hres : inp.R_res = [inp.C0] ∨ inp.R_res = []
  phys : ∀ a, PiecesValid inp.outside (inp.base a) (inp.piece a)
  tbl_eq : ∀ a i t, (i, t) ∈ G.edges → inp.tbl a i t = (W i).val (slotListSet (inp.hold a t))
  M_perf : ∀ a, G.IsPerfectMatching (inp.M a)
  short : ∀ a i, ypow k 4 * G.rowShortfall
      (fun i t => table i t + (W i).val (slotListSet (inp.hold a t))) (inp.M a) i ≤
    DhTrue W B inp i * B.rawBankVal i
  D_nn : ∀ i, 0 ≤ inp.D i
  pairX : ∀ i, (inp.X i).toSet ⊆ (inp.ex1 (oth (inp.src i))).toSet
  pairY : ∀ i, (inp.Y i).toSet ⊆ (inp.ex2 (oth (inp.src i))).toSet
  pairRef : ∀ i, (W inp.rRef).val (inp.X i).toSet = (W inp.rRef).val (inp.Y i).toSet
  pairD : ∀ i, inp.D i * B.rawBankVal i ≤
    2 * |(W i).val (inp.Y i).toSet - (W i).val (inp.X i).toSet|
  anchorF : ∀ i, Fv k / 2 * B.rawBankVal i ≤ (W i).val inp.anchorHost.toSet
  shellRef : ∀ a s, (W inp.rRef).val (inp.sh a s).toSet = Fv k / k * B.rawBankVal inp.rRef
  inter : ∀ t b i, ((i, t) ∈ G.edges ∨ (i, inp.d) ∈ G.edges) → ∀ S ∈ inp.wholeSlots,
    |(W i).val (inp.bk (t, b)).toSet - (W i).val S.toSet| ≤
      5 * inp.mode.e0 k * (W i).val (slotListSet inp.R_res)
  cal : inp.calPassed = false → inp.R_res = [inp.C0] ∧ inp.Z.toSet ⊆ inp.calHost.toSet ∧
    0 < (W inp.calAtt).val inp.C0.toSet ∧
    (W inp.calAtt).val inp.Z.toSet = (W inp.calAtt).val inp.C0.toSet ∧
    0 < (W inp.calFail).val inp.C0.toSet ∧
    2 * (W inp.calFail).val inp.C0.toSet < (W inp.calFail).val inp.Z.toSet

/-! ## Part H: The decision table -/

/-- The result of the decision table: a returned outcome, or the calibrated exit, which leaves the
intact layout `0` and the intact reserve `[C0]` for the caller's payment. -/
inductive F5UnitResult (k : ℕ)
  | exit (out : UnitLastOutcome k)
  | calibrated

/-- Named piece indices. -/
def iAnc {k : ℕ} : Px k := .inr 0
/-- The calibration host. -/
def iCal {k : ℕ} : Px k := .inr 1
/-- The other layout's payment shell. -/
def iOth {k : ℕ} : Px k := .inr 2
/-- The first exchange host. -/
def iH1 {k : ℕ} : Px k := .inr 3
/-- The arm of the first exchange host. -/
def iX {k : ℕ} : Px k := .inr 4
/-- The second exchange host. -/
def iH2 {k : ℕ} : Px k := .inr 5
/-- The arm of the second exchange host. -/
def iY {k : ℕ} : Px k := .inr 6

namespace StoppedTwoLayouts

variable {k : ℕ} (inp : StoppedTwoLayouts k)

/-- The excessive-discrepancy threshold `F / (100 k K_tax)`. -/
noncomputable def exThr : ℝ := Fv k * inp.mode.Kinv k / (100 * k)

/-! ### The layouts of the exits -/

/-- Lemma A.2: the source layout `s` with the crop `R` cut from the anchor host and `Q` from the
other shell. -/
def a2Piece (s : Fin 2) (R Q : CakeSlot) : Px k → List CakeSlot :=
  Function.update (Function.update (inp.piece s) iAnc (slotMinus inp.anchorHost R)) iOth
    (slotMinus (inp.shell (oth s)) Q)

/-- Lemma A.2: the anchor host moves to `tR` and the other shell to `tQ`, swapping with the home
backups `(tR, 0)` and `(tQ, 1)`, which go to the depot. -/
def a2Own (tR tQ : Fin k) : Px k → Fin k
  | .inl tb => if (tb.2 = 0 ∧ tb.1 = tR) ∨ (tb.2 = 1 ∧ tb.1 = tQ) then inp.d else tb.1
  | .inr j => if j = 0 then tR else if j = 2 then tQ else inp.d

/-- The holdings of the Lemma A.2 account. -/
noncomputable def a2Hold (s : Fin 2) (R Q : CakeSlot) (tR tQ : Fin k) (t : Fin k) :
    List CakeSlot :=
  ownedHold (inp.base s) (inp.a2Piece s R Q) (inp.a2Own tR tQ) t

/-- The bases after the shell boundary shifts. -/
def postBase (a : Fin 2) (G' : Fin k → CakeSlot) (t : Fin k) : List CakeSlot :=
  inp.core a t ++ [G' (inp.ord.symm t)]

/-- The pieces after the anchor withdrawal. -/
def postPiece (a : Fin 2) (R : CakeSlot) : Px k → List CakeSlot :=
  Function.update (inp.piece a) iAnc (slotMinus inp.anchorHost R)

/-- The retained layout after the anchor withdrawal and the boundary shifts. -/
noncomputable def postHold (a : Fin 2) (R : CakeSlot) (G' : Fin k → CakeSlot) (t : Fin k) :
    List CakeSlot :=
  ownedHold (inp.postBase a G') (inp.postPiece a R) inp.own0 t

/-- Lemma C.3: the calibration prefix withdrawn from its host. -/
def c3Piece (a : Fin 2) (R : CakeSlot) : Px k → List CakeSlot :=
  Function.update (inp.postPiece a R) iCal (slotMinus inp.calHost inp.Z)

/-- The holdings of the Lemma C.3 account. -/
noncomputable def c3Hold (a : Fin 2) (R : CakeSlot) (G' : Fin k → CakeSlot) (t : Fin k) :
    List CakeSlot :=
  ownedHold (inp.postBase a G') (inp.c3Piece a R) inp.own0 t

/-- Section C.3: the arms `Xs, Ys` split off the two exchange hosts. -/
def exPiece (a : Fin 2) (R Xs Ys : CakeSlot) : Px k → List CakeSlot :=
  Function.update (Function.update (Function.update (Function.update (inp.postPiece a R)
    iH1 (slotMinus (inp.ex1 a) Xs)) iX [Xs]) iH2 (slotMinus (inp.ex2 a) Ys)) iY [Ys]

/-- Section C.3: the first host with the arm `Ys` goes to `j`, the second host with the arm `Xs`
goes to `l`, and the first home backups of `j` and `l` go to the depot. -/
def exOwn (j l : Fin k) : Px k → Fin k
  | .inl tb => if tb.2 = 0 ∧ (tb.1 = j ∨ tb.1 = l) then inp.d else tb.1
  | .inr i => if i = 3 ∨ i = 6 then j else if i = 4 ∨ i = 5 then l else inp.d

/-- The pool of the funded exchange, its slot of larger reference value first. -/
noncomputable def poolOrd (R : CakeSlot) (cr rr : ℝ) : List CakeSlot :=
  if cr < rr then R :: inp.R_res else inp.R_res ++ [R]

/-- The holdings of an exchange layout. -/
noncomputable def exHold (a : Fin 2) (R : CakeSlot) (G' : Fin k → CakeSlot) (Xs Ys : CakeSlot) (own : Px k → Fin k)
    (t : Fin k) : List CakeSlot :=
  ownedHold (inp.postBase a G') (inp.exPiece a R Xs Ys) own t

end StoppedTwoLayouts

/-! ### Recorded tables of the exit layouts -/

/-- The change of the table under the Lemma A.2 moves, from readings of the moved pieces. -/
noncomputable def a2Delta {k : ℕ} (d tR tQ : Fin k) (av Tv bRv bQv rv qv : Fin k → ℝ) (i t : Fin k) :
    ℝ :=
  (if t = tR then av i - bRv i - rv i else 0) + (if t = tQ then Tv i - bQv i - qv i else 0) +
    (if t = d then bRv i - av i + bQv i - Tv i else 0)

/-- The change of the table under the exchange moves, from readings of the moved pieces. -/
noncomputable def exDelta {k : ℕ} (d j l : Fin k) (h1v xv h2v yv : Fin k → ℝ)
    (bkv : Fin k → Fin k → ℝ) (i t : Fin k) : ℝ :=
  (if t = j then h1v i + yv i - bkv i j else 0) + (if t = l then h2v i + xv i - bkv i l else 0) +
    (if t = d then bkv i j + bkv i l - h1v i - xv i - h2v i - yv i else 0)

/-- The statistic `(1 + 1_Z - 1_C) / 2` of Lemma C.3 on `C ++ [R, Z]`. -/
noncomputable def c3Stat (n L : ℕ) : Fin L → ℝ :=
  fun r => if r.val < n then 0 else if r.val = n then 1 / 2 else 1

section Protocol

variable {k : ℕ} (B : EntranceBank k (Fin k)) (G : BipOpenGraph (Fin k) (Fin k))
  (table : Fin k → Fin k → ℝ) (Mc : Fin k ≃ Fin k) (inp : StoppedTwoLayouts k)

/-- A measured exit on the unit slot separating `i` from `j` by whichever of two slots separates
them more (`5 k` queries). -/
noncomputable def pickMeasured (S₁ S₂ : CakeSlot) (i j : Fin k) : RWTree k (F5UnitResult k) :=
  (readAll S₁).bind fun v₁ => (readAll S₂).bind fun v₂ =>
    (unitMeasured table G Mc
      (if |v₂ i / B.rawBankVal i - v₂ j / B.rawBankVal j| ≤
          |v₁ i / B.rawBankVal i - v₁ j / B.rawBankVal j| then S₁ else S₂) i j).map .exit

open Classical in
/-- The exits on a retained layout with pool `pool` of recorded values `Bv` and reserve values
`cv`: a completion when every row is null on the pool, a null division when some row is, and a
measured division by the reserve share when the shares differ by more than `ω`. -/
noncomputable def poolExit (hold : Fin k → List CakeSlot) (tblr : Fin k → Fin k → ℝ)
    (Mr : Fin k ≃ Fin k) (pool : List CakeSlot) (poolVals : Fin k → List ℝ) (Bv cv : Fin k → ℝ) :
    Option (UnitLastOutcome k) :=
  if ∀ i, Bv i = 0 then some (.completion (fun t => hold t ++ if t = inp.d then pool else []) Mr)
  else if ∃ i, Bv i = 0 then
    some (.division hold pool poolVals (fun i t => table i t + tblr i t) G Mr (fun _ _ => 0) 1 .null)
  else if h : ∃ ij : Fin k × Fin k, inp.mode.ω k < |cv ij.1 / Bv ij.1 - cv ij.2 / Bv ij.2| then
    some (measuredExit hold pool poolVals (fun i t => table i t + tblr i t) G Mr
      (Finset.univ.filter fun r => r.val < inp.R_res.length) (inp.mode.ω k)
      (Classical.choose h).1 (Classical.choose h).2)
  else none

/-- Lemma C.3's measured division on `C ⊔ R ⊔ Z`. -/
noncomputable def c3Outcome (R : CakeSlot) (G' : Fin k → CakeSlot) (cvl : Fin k → List ℝ)
    (rv zv : Fin k → ℝ) (ptbl : Fin k → Fin k → ℝ) (w : Fin k) : UnitLastOutcome k :=
  .division (inp.c3Hold 0 R G') (inp.R_res ++ [R, inp.Z]) (fun i => cvl i ++ [rv i, zv i])
    (fun i t => table i t + ptbl i t - (if t = inp.d then zv i else 0)) G (inp.M 0)
    (fun _ _ => 0) 1
    (.measured (c3Stat inp.R_res.length _) (inp.mode.Kinv k / 5) w inp.calAtt)

/-- The funded signed exchange on the pool `C ⊔ R`, the arms of row `u`'s pair installed by
Section C.3 at any two titles. -/
noncomputable def fundInput (ret : Fin 2) (R : CakeSlot) (G' : Fin k → CakeSlot) (u w : Fin k)
    (cv rv xv yv e1v e2v : Fin k → ℝ) (bkv : Fin k → Fin k → ℝ) (ptbl : Fin k → Fin k → ℝ) :
    FundedInput k k :=
  let r := inp.rRef
  let poolOrd := inp.poolOrd R (cv r) (rv r)
  let Bv := fun i => cv i + rv i
  let y := fun i => (yv i - xv i) / Bv i
  { rd := id
    r₀ := r
    runSlot := poolOrd.headD R
    otherSlots := poolOrd.tail
    poolVal := Bv
    runRefVal := max (cv r) (rv r)
    G := G
    scores := table
    L₀ := ⟨inp.exHold ret R G' (inp.X u) (inp.Y u) inp.own0, ptbl⟩
    M₀ := inp.M ret
    y := y
    g := |y w|
    install := fun j l => ⟨inp.exHold ret R G' (inp.X u) (inp.Y u) (inp.exOwn j l),
      fun i t => ptbl i t +
        exDelta inp.d j l (fun i => e1v i - xv i) xv (fun i => e2v i - yv i) yv bkv i t⟩ }

open Classical in
/-- The signal stage after a passed rebalancing with no null row and no separating share: the
auxiliary attainer returns Lemma C.3's division; a funded signed attainer pays the exchange; an
unfunded one reaches the calibrated exit. -/
noncomputable def signalStage (ret : Fin 2) (R : CakeSlot) (G' : Fin k → CakeSlot) (w : Fin k)
    (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ))) (cvl : Fin k → List ℝ)
    (cv zv rv : Fin k → ℝ) (ptbl : Fin k → Fin k → ℝ) : RWTree k (F5UnitResult k) :=
  match sig with
  | none => .pure (.exit (c3Outcome G table inp R G' cvl rv zv ptbl w))
  | some (u, xv, yv) =>
      if inp.mode.t_trig k * cv w ≤ |yv w - xv w| then
        (readAll (inp.ex1 ret)).bind fun e1v => (readAll (inp.ex2 ret)).bind fun e2v =>
        (readWhere (fun i t => (i, t) ∈ G.edges ∨ (i, inp.d) ∈ G.edges)
          (fun t => inp.bk (t, 0))).bind fun bkv =>
        (fundedExchangeOpen (Nat.lt_of_lt_of_le Nat.zero_lt_one inp.hk1)
          (fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl)).map .exit
      else .pure .calibrated

/-- After a passed rebalancing: read the shifted shell grants on open edges, then the pool
exits and the signal stage. -/
noncomputable def postStage (ret : Fin 2) (R : CakeSlot) (w : Fin k)
    (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ))) (cvl : Fin k → List ℝ)
    (cv zv rv : Fin k → ℝ) (G' : Fin k → CakeSlot) : RWTree k (F5UnitResult k) :=
  (readWhere (fun i t => (i, t) ∈ G.edges) (fun t => inp.sh ret (inp.ord.symm t))).bind fun oldv =>
  (readWhere (fun i t => (i, t) ∈ G.edges) (fun t => G' (inp.ord.symm t))).bind fun newv =>
  let ptbl := fun i t => inp.tbl ret i t - oldv i t + newv i t - (if t = inp.d then rv i else 0)
  match poolExit G table inp (inp.postHold ret R G') ptbl (inp.M ret) (inp.R_res ++ [R])
      (fun i => cvl i ++ [rv i]) (fun i => cv i + rv i) cv with
  | some o => .pure (.exit o)
  | none => signalStage G table inp ret R G' w sig cvl cv zv rv ptbl

/-- The rows positive on `C ⊔ R ⊔ Q`. -/
noncomputable def a2Pos (cv rv qv : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < cv i + rv i + qv i

/-- A row of least share of `R`. -/
noncomputable def a2ix (cv rv qv : Fin k → ℝ) (w : Fin k) : Fin k :=
  argminOn (a2Pos cv rv qv) (fun i => rv i / (cv i + rv i + qv i)) w

/-- A row of least share of `Q`. -/
noncomputable def a2iy (cv rv qv : Fin k → ℝ) (w : Fin k) : Fin k :=
  argminOn (a2Pos cv rv qv) (fun i => qv i / (cv i + rv i + qv i)) w

open Classical in
/-- Lemma A.2's two-crop division on `C ⊔ R ⊔ Q` in the source layout, with both hosts moved to the
titles of the minimizing rows and the crops refunded at the least shares. -/
noncomputable def a2Leaf (ret : Fin 2) (R Q : CakeSlot) (w i' : Fin k) (cvl : Fin k → List ℝ)
    (cv rv qv av Tv bRv bQv : Fin k → ℝ) : UnitLastOutcome k :=
  let s := oth ret
  let Dd := fun i => cv i + rv i + qv i
  let ix := a2ix cv rv qv w
  let iy := a2iy cv rv qv w
  let x := rv ix / Dd ix
  let y := qv iy / Dd iy
  let tR := inp.M s ix
  let tQ := inp.M s iy
  .division (inp.a2Hold s R Q tR tQ) (inp.R_res ++ [R, Q])
    (fun i => cvl i ++ [rv i, qv i])
    (fun i t => table i t + inp.tbl s i t + a2Delta inp.d tR tQ av Tv bRv bQv rv qv i t) G (inp.M s)
    (fun b _ => (if b = tR then x else 0) + (if b = tQ then y else 0)) (inp.mode.θ k / 2)
    (if ∃ i, Dd i = 0 then .null
     else .measured (indicatorStep (inp.R_res ++ [R, Q])
       (if inp.mode.θ k / 2 ≤ |rv i' / Dd i' - rv w / Dd w|
        then Finset.univ.filter fun r => r.val = inp.R_res.length
        else Finset.univ.filter fun r => r.val = inp.R_res.length + 1))
       (inp.mode.θ k / 2) i' w)

/-- After a failed rebalancing: read the crop `Q`, the two hosts and the two backups, and return
Lemma A.2's division. -/
noncomputable def a2Stage (ret : Fin 2) (R : CakeSlot) (w : Fin k) (cvl : Fin k → List ℝ)
    (cv rv : Fin k → ℝ) (Q : CakeSlot) (i' : Fin k) : RWTree k (F5UnitResult k) :=
  (readAll Q).bind fun qv =>
  (readAll inp.anchorHost).bind fun av =>
  (readAll (inp.shell ret)).bind fun Tv =>
  (readAll (inp.bk (inp.M (oth ret) (a2ix cv rv qv w), 0))).bind fun bRv =>
  (readAll (inp.bk (inp.M (oth ret) (a2iy cv rv qv w), 1))).bind fun bQv =>
  .pure (.exit (a2Leaf G table inp ret R Q w i' cvl cv rv qv av Tv bRv bQv))

open Classical in
/-- The anchor `R` ends at the mark of row `w`: read it, check the shell grants in row `w`, and
withdraw it by Lemma C.4 in the retained layout `ret`. -/
noncomputable def anchorStage (ret : Fin 2) (w : Fin k) (bmax : ℝ)
    (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ))) (cvl : Fin k → List ℝ)
    (cv zv : Fin k → ℝ) : RWTree k (F5UnitResult k) :=
  let R := inp.anchorHost.prefixAt bmax
  (readAll R).bind fun rv =>
  (readBy w (inp.sh ret)).bind fun sv =>
  if hs : ∃ s : Fin k, 0 < s.val ∧ sv s / B.rawBankVal w < Fv k / (4 * k) then
    (unitMeasured table G Mc (inp.sh ret (Classical.choose hs)) w inp.rRef).map .exit
  else
    (withdrawAnchorMemo inp.hk1 B G inp.ord (inp.shell ret) (inp.sh ret) (inp.hPart ret) w
      (fun i => rv i / B.rawBankVal i) (fun i => cv i / B.rawBankVal i) (inp.mode.θ k)).bind
      fun out =>
        match out with
        | .failed _ Q _ i' => a2Stage G table inp ret R w cvl cv rv Q i'
        | .passed G' => postStage G table inp ret R w sig cvl cv zv rv G'

open Classical in
/-- The anchor marks: every row marks `K_tax D̂_i` on the anchor host. A signed attainer reads its
pair in every row and extends the anchor to cover `K_tax |z_i|`. -/
noncomputable def markStage (cvl : Fin k → List ℝ) (cv zv Dh p : Fin k → ℝ) :
    RWTree k (F5UnitResult k) :=
  (markAll inp.anchorHost.leftEnd
    (fun i => Dh i * B.rawBankVal i / inp.mode.Kinv k)).bind fun b =>
  let u := argmaxF inp.hk1 b
  if p u ≤ inp.D u then
    (readAll (inp.X u)).bind fun xv => (readAll (inp.Y u)).bind fun yv =>
    let z := fun i => (yv i - xv i) / B.rawBankVal i
    if hz : ∃ i, inp.exThr < |z i| then
      pickMeasured B G table Mc (inp.X u) (inp.Y u) (Classical.choose hz) inp.rRef
    else
      (markAll inp.anchorHost.leftEnd
        (fun i => |z i| * B.rawBankVal i / inp.mode.Kinv k)).bind fun b' =>
      let u' := argmaxF inp.hk1 b'
      anchorStage B G table Mc inp (oth (inp.src u)) (if b u < b' u' then u' else u)
        (max (b u) (b' u')) (some (u, xv, yv)) cvl cv zv
  else
    anchorStage B G table Mc inp 0 u (b u) none cvl cv zv

/-- The auxiliary Lemma C.3 demand from the readings, in entrance units. -/
noncomputable def pDem (cp : Bool) (zv cv E : Fin k → ℝ) (i : Fin k) : ℝ :=
  if cp then 0 else |zv i - cv i| / E i

open Classical in
/-- **The Section F.5 decision table at `E = ∅` on the unit slot.** -/
noncomputable def runUnitF5Audit : RWTree k (F5UnitResult k) :=
  (readSlots inp.R_res).bind fun cvl =>
  (readAll inp.Z).bind fun zv =>
  let cv := fun i => (cvl i).sum
  let p := pDem inp.calPassed zv cv B.rawBankVal
  let Dh := fun i => max (inp.D i) (p i)
  if hx : ∃ i, inp.exThr < Dh i then
    if p (Classical.choose hx) ≤ inp.D (Classical.choose hx) then
      pickMeasured B G table Mc (inp.X (Classical.choose hx)) (inp.Y (Classical.choose hx))
        (Classical.choose hx) inp.rRef
    else pickMeasured B G table Mc inp.Z inp.C0 (Classical.choose hx) inp.calAtt
  else if ∀ i, Dh i = 0 then
    match poolExit G table inp (inp.hold 0) (inp.tbl 0) (inp.M 0) inp.R_res cvl cv cv with
    | some o => .pure (.exit o)
    | none => .pure .calibrated
  else markStage B G table Mc inp cvl cv zv Dh p

end Protocol

/-! ## Part I: Physical facts of a valid input -/

namespace ShellUnion

/-- A consecutive shell partition covers the shell. -/
lemma iUnion_eq {k : ℕ} {hk : 1 ≤ k} {shell : CakeSlot} {G : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk shell G) :
    (⋃ s, (G s).toSet) = shell.toSet := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun s => hP.subset_shell s
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    classical
    let P : Finset (Fin k) := Finset.univ.filter fun s => (G s).leftEnd < x
    have hPne : P.Nonempty := ⟨⟨0, hk⟩, by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hP.hFirstLeft]; exact hx1⟩
    obtain ⟨s, hsP, hsmax⟩ := P.exists_max_image (fun s => s.val) hPne
    have hsl : (G s).leftEnd < x := (Finset.mem_filter.mp hsP).2
    refine Set.mem_iUnion.mpr ⟨s, hsl, ?_⟩
    by_cases hlast : s.val + 1 < k
    · have hadj := hP.hAdj s.val hlast
      have hs' : (⟨s.val, Nat.lt_of_succ_lt hlast⟩ : Fin k) = s := Fin.ext rfl
      rw [hs'] at hadj
      rw [hadj]
      by_contra hlt
      push Not at hlt
      have hmem : (⟨s.val + 1, hlast⟩ : Fin k) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
      have := hsmax _ hmem
      simp at this
    · have hs' : s = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        apply Fin.ext; simp only; have := s.isLt; omega
      rw [hs', hP.hLastRight]; exact hx2

end ShellUnion

namespace StoppedTwoLayouts

variable {k : ℕ} (inp : StoppedTwoLayouts k)

lemma piece_anc (a : Fin 2) : inp.piece a iAnc = [inp.anchorHost] := rfl
lemma piece_cal (a : Fin 2) : inp.piece a iCal = [inp.calHost] := rfl
lemma piece_oth (a : Fin 2) : inp.piece a iOth = [inp.shell (oth a)] := rfl
lemma piece_h1 (a : Fin 2) : inp.piece a iH1 = [inp.ex1 a] := rfl
lemma piece_x (a : Fin 2) : inp.piece a iX = [] := rfl
lemma piece_h2 (a : Fin 2) : inp.piece a iH2 = [inp.ex2 a] := rfl
lemma piece_y (a : Fin 2) : inp.piece a iY = [] := rfl
lemma piece_bk (a : Fin 2) (tb : Fin k × Fin 2) : inp.piece a (.inl tb) = [inp.bk tb] := rfl

lemma res_sub : slotListSet inp.R_res ⊆ Set.Ioc 0 1 := slotListSet_subset_Ioc _

lemma outside_union : inp.outside ∪ slotListSet inp.R_res = Set.Ioc 0 1 :=
  Set.sdiff_union_of_subset inp.res_sub

lemma outside_disj : Disjoint inp.outside (slotListSet inp.R_res) := Set.disjoint_sdiff_left

lemma sh_mem_base (a : Fin 2) (s : Fin k) : inp.sh a s ∈ inp.base a (inp.ord s) := by
  unfold base; simp

lemma base_eq (a : Fin 2) (t : Fin k) : inp.base a t = inp.core a t ++ [inp.sh a (inp.ord.symm t)] :=
  rfl

end StoppedTwoLayouts

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma res_disj (hv : inp.Valid W B G table) : SlotsDisjoint inp.R_res := by
  rcases hv.hres with h | h <;> rw [h]
  · exact slotsDisjoint_singleton _
  · exact slotsDisjoint_nil

lemma res_val (hv : inp.Valid W B G table) (i : Fin k) :
    (inp.R_res.map fun S => (W i).val S.toSet).sum = (W i).val (slotListSet inp.R_res) :=
  (val_slotListSet_eq_sum (W i) _ hv.res_disj).symm

lemma res_val_C0 (h : inp.R_res = [inp.C0]) (i : Fin k) :
    (W i).val (slotListSet inp.R_res) = (W i).val inp.C0.toSet := by
  rw [h, slotListSet_singleton]

lemma hold_disj (hv : inp.Valid W B G table) (a : Fin 2) (t : Fin k) :
    SlotsDisjoint (inp.hold a t) := ownedHold_disj (hv.phys a) _ t

lemma hold_cross (hv : inp.Valid W B G table) (a : Fin 2) :
    Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (inp.hold a t₁)) (slotListSet (inp.hold a t₂)) :=
  ownedHold_cross (hv.phys a) _

lemma hold_cover (hv : inp.Valid W B G table) (a : Fin 2) :
    (⋃ t, slotListSet (inp.hold a t)) = inp.outside := ownedHold_cover (hv.phys a) _

lemma piece_disj_of_ne (hv : inp.Valid W B G table) (a : Fin 2) {i j : Px k} (h : i ≠ j) :
    Disjoint (slotListSet (inp.piece a i)) (slotListSet (inp.piece a j)) :=
  (hv.phys a).piece_cross h

lemma anchor_sub (hv : inp.Valid W B G table) : inp.anchorHost.toSet ⊆ inp.outside := by
  have := pv_piece_sub (hv.phys 0) iAnc
  rwa [inp.piece_anc, slotListSet_singleton] at this

lemma shell_eq (inp : StoppedTwoLayouts k) (a : Fin 2) :
    (⋃ s, (inp.sh a s).toSet) = (inp.shell a).toSet :=
  ShellUnion.iUnion_eq (inp.hPart a)

/-- A piece of layout `a` is disjoint from its own shell. -/
lemma piece_disj_shell (hv : inp.Valid W B G table) (a : Fin 2) (i : Px k) :
    Disjoint (slotListSet (inp.piece a i)) (inp.shell a).toSet := by
  rw [← shell_eq inp a, Set.disjoint_iUnion_right]
  intro s
  have h := ((hv.phys a).base_piece (inp.ord s) i).symm
  exact h.mono_right (subset_slotListSet_of_mem' (inp.sh_mem_base a s))

lemma anchor_disj_shell (hv : inp.Valid W B G table) (a : Fin 2) :
    Disjoint inp.anchorHost.toSet (inp.shell a).toSet := by
  have := hv.piece_disj_shell a iAnc
  rwa [inp.piece_anc, slotListSet_singleton] at this

lemma shell_sub (hv : inp.Valid W B G table) (a : Fin 2) : (inp.shell a).toSet ⊆ inp.outside := by
  have := pv_piece_sub (hv.phys (oth a)) iOth
  rwa [inp.piece_oth, oth_oth, slotListSet_singleton] at this

lemma anchor_disj_res (hv : inp.Valid W B G table) :
    Disjoint inp.anchorHost.toSet (slotListSet inp.R_res) :=
  inp.outside_disj.mono_left hv.anchor_sub

end StoppedTwoLayouts.Valid

/-! ## Part J: The pool exits -/

lemma rowShortfall_congr_edges {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {A A' : Fin k → Fin k → ℝ} (M : Fin k ≃ Fin k) (a : Fin k)
    (h : ∀ l, (a, l) ∈ G.edges → A a l = A' a l) (hM : (a, M a) ∈ G.edges) :
    G.rowShortfall A M a = G.rowShortfall A' M a := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun l hl => ?_
    rw [h l (BipOpenGraph.mem_neighbors.mp hl), h (M a) hM]
  · rfl

/-- A retained layout `hold` of the complement of the pool, with its table exact on open edges
and its shortfall at most `t₀` times the pool. -/
structure Retained {k : ℕ} (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (hold : Fin k → List CakeSlot) (tblr : Fin k → Fin k → ℝ)
    (Mr : Fin k ≃ Fin k) (pool : List CakeSlot) (t₀ : ℝ) : Prop where
  hd : ∀ t, SlotsDisjoint (hold t)
  hc : Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (hold t₁)) (slotListSet (hold t₂))
  hpool : SlotsDisjoint pool
  hdp : ∀ t, Disjoint (slotListSet (hold t)) (slotListSet pool)
  hcov : (⋃ t, slotListSet (hold t)) ∪ slotListSet pool = Set.Ioc 0 1
  htbl : ∀ i t, (i, t) ∈ G.edges → tblr i t = (W i).val (slotListSet (hold t))
  hM : G.IsPerfectMatching Mr
  hshort : ∀ i, G.rowShortfall (fun i t => table i t + (W i).val (slotListSet (hold t))) Mr i ≤
    t₀ * (W i).val (slotListSet pool)
  ht₀ : 0 ≤ t₀
  ht₀τ : t₀ ≤ tauParam k
  hlen : pool.length ≤ 10

lemma Retained.short_rec {k : ℕ} {W : Fin k → CakeValuation} {G : BipOpenGraph (Fin k) (Fin k)}
    {table : Fin k → Fin k → ℝ} {hold : Fin k → List CakeSlot} {tblr : Fin k → Fin k → ℝ}
    {Mr : Fin k ≃ Fin k} {pool : List CakeSlot} {t₀ : ℝ}
    (hR : Retained W G table hold tblr Mr pool t₀) (i : Fin k) :
    G.rowShortfall (fun i t => table i t + tblr i t) Mr i ≤ tauParam k * (W i).val (slotListSet pool) := by
  rw [rowShortfall_congr_edges Mr i (A' := fun i t => table i t + (W i).val (slotListSet (hold t)))
    (fun l hl => by rw [hR.htbl i l hl]) (hR.hM i)]
  exact (hR.hshort i).trans (mul_le_mul_of_nonneg_right hR.ht₀τ ((W i).val_nonneg _))

lemma len_le_big {k n : ℕ} (h : n ≤ 10) : n ≤ (1000 * (k + 2)) ^ 10 := by
  have h1 : 10 ≤ 1000 * (k + 2) := by omega
  exact h.trans (h1.trans (Nat.le_self_pow (by norm_num) _))

theorem poolExit_valid {k : ℕ} {W : Fin k → CakeValuation} {G : BipOpenGraph (Fin k) (Fin k)}
    {table : Fin k → Fin k → ℝ} (hk : 1 ≤ k) (m : ℕ) (inp : StoppedTwoLayouts k)
    {hold : Fin k → List CakeSlot} {tblr : Fin k → Fin k → ℝ} {Mr : Fin k ≃ Fin k}
    {pool : List CakeSlot} {t₀ : ℝ} (hR : Retained W G table hold tblr Mr pool t₀)
    {poolVals : Fin k → List ℝ} {Bv cv : Fin k → ℝ}
    (hpv : ∀ i, poolVals i = pool.map fun S => (W i).val S.toSet)
    (hBv : ∀ i, Bv i = (W i).val (slotListSet pool))
    (hcv : ∀ i, ∑ r ∈ Finset.univ.filter (fun r : Fin pool.length => r.val < inp.R_res.length),
      (W i).val (pool.get r).toSet = cv i)
    (hω : gapThr k ≤ inp.mode.ω k)
    {o : UnitLastOutcome k} (ho : poolExit G table inp hold tblr Mr pool poolVals Bv cv = some o) :
    o.Valid W id (Set.Ioc 0 1) G table ∧ LastCharge m G o ∧ readLen o ≤ 10 := by
  classical
  unfold poolExit at ho
  split_ifs at ho with h1 h2 h3
  · -- every row is null on the pool: a completion
    obtain rfl := (Option.some.inj ho).symm
    refine ⟨?_, trivial, by simp [readLen]⟩
    have hval : ∀ i t, (W i).val (slotListSet (hold t ++ if t = inp.d then pool else [])) =
        (W i).val (slotListSet (hold t)) := by
      intro i t
      split_ifs with ht
      · rw [slotListSet_append, (W i).val_union_disjoint (hR.hdp t) (measurableSet_slotListSet _),
          ← hBv, h1 i, add_zero]
      · rw [List.append_nil]
    refine ⟨fun t => ?_, fun t₁ t₂ hne => ?_, ?_, hR.hM, fun a b hab => ?_⟩
    · dsimp only
      split_ifs
      · exact slotsDisjoint_append (hR.hd t) hR.hpool (hR.hdp t)
      · rw [List.append_nil]; exact hR.hd t
    · dsimp only
      simp only [slotListSet_append]
      refine Disjoint.union_left (Disjoint.union_right (hR.hc hne) ?_) (Disjoint.union_right ?_ ?_)
      · split_ifs; exacts [(hR.hdp t₁), by simp]
      · split_ifs; exacts [(hR.hdp t₂).symm, by simp]
      · split_ifs with ha hb
        · exact absurd (ha.trans hb.symm) hne
        · simp
        · simp
        · simp
    · rw [← hR.hcov]
      ext x
      simp only [Set.mem_iUnion, slotListSet_append, Set.mem_union]
      constructor
      · rintro ⟨t, hx | hx⟩
        · exact Or.inl ⟨t, hx⟩
        · split_ifs at hx
          · exact Or.inr hx
          · simp at hx
      · rintro (⟨t, hx⟩ | hx)
        · exact ⟨t, Or.inl hx⟩
        · exact ⟨inp.d, Or.inr (by simp [hx])⟩
    · have hs := (G.sub_le_rowShortfall (fun i t => table i t + (W i).val (slotListSet (hold t)))
        Mr hab).trans (hR.hshort a)
      rw [← hBv, h1 a, mul_zero] at hs
      change table a b + (W a).val _ ≤ table a (Mr a) + (W a).val _
      rw [hval, hval]
      linarith
  · -- a mixed null row: a null division
    obtain rfl := (Option.some.inj ho).symm
    obtain ⟨i₀, hi₀⟩ := h2
    push Not at h1
    obtain ⟨i₁, hi₁⟩ := h1
    refine ⟨?_, trivial, by simpa [readLen] using hR.hlen⟩
    refine zeroRefund_valid W hk (Set.Ioc 0 1) G table hold pool poolVals _ G Mr .null hR.hd
      hR.hpool hR.hc hR.hdp hR.hcov hpv (fun a b hab => by rw [hR.htbl a b hab]) subset_rfl
      (fun a b hab hn => absurd hab hn) hR.hM (fun a => hR.short_rec a) ?_ (len_le_big hR.hlen)
    refine nullEv_valid W G hR.hpool (i₀ := i₀) (i₁ := i₁) ?_ ?_
    · rw [← hBv]; exact hi₀
    · rw [← hBv]; exact lt_of_le_of_ne (by rw [hBv]; exact (W i₁).val_nonneg _) (Ne.symm hi₁)
  · -- a separating reserve share: a measured division
    obtain rfl := (Option.some.inj ho).symm
    push Not at h2
    have hpos : ∀ a, 0 < (W a).val (slotListSet pool) := fun a => by
      rw [← hBv]; exact lt_of_le_of_ne (by rw [hBv]; exact (W a).val_nonneg _) (Ne.symm (h2 a))
    obtain hgap := Classical.choose_spec h3
    refine ⟨?_, trivial, by simpa [readLen, OracleLastStep2.measuredExit] using hR.hlen⟩
    refine measuredExit_valid W id hk (Set.Ioc 0 1) G table hold pool poolVals _ Mr _ _ _ _
      hR.hd hR.hpool hR.hc hR.hdp hR.hcov hpv (fun a b hab => by rw [hR.htbl a b hab]; rfl) hR.hM
      (fun a => hR.short_rec a) hpos (by rw [zpow19000_eq]; exact hω) ?_ (len_le_big hR.hlen)
    simp only [id]
    rw [hcv, hcv, ← hBv, ← hBv]
    exact hgap.le

/-! ## Part K: The retained layout after the anchor withdrawal -/

lemma sd_left {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) : SlotsDisjoint L₁ :=
  h.sublist (List.sublist_append_left _ _)

lemma sd_right {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) : SlotsDisjoint L₂ :=
  h.sublist (List.sublist_append_right _ _)

lemma sd_cross {L₁ L₂ : List CakeSlot} (h : SlotsDisjoint (L₁ ++ L₂)) :
    Disjoint (slotListSet L₁) (slotListSet L₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [slotListSet, Set.mem_iUnion] at hx₁ hx₂
  obtain ⟨S, hS, hxS⟩ := hx₁
  obtain ⟨T, hT, hxT⟩ := hx₂
  exact Set.disjoint_left.mp ((List.pairwise_append.mp h).2.2 S hS T hT) hxS hxT

lemma sum_update_piece {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (v : CakeValuation)
    (piece : ι → List CakeSlot) (own : ι → Fin k) (t : Fin k) (i₀ : ι) (P : List CakeSlot) :
    ∑ i, (if own i = t then v.val (slotListSet (Function.update piece i₀ P i)) else 0) =
      ∑ i, (if own i = t then v.val (slotListSet (piece i)) else 0) +
        (if own i₀ = t then v.val (slotListSet P) - v.val (slotListSet (piece i₀)) else 0) := by
  have h : ∀ i, (if own i = t then v.val (slotListSet (Function.update piece i₀ P i)) else 0) =
      (if own i = t then v.val (slotListSet (piece i)) else 0) +
        (if i = i₀ then (if own i₀ = t then v.val (slotListSet P) -
          v.val (slotListSet (piece i₀)) else 0) else 0) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]; by_cases ho : own i = t <;> simp [ho]
    · rw [Function.update_of_ne hi]; simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma core_disj_shell (hv : inp.Valid W B G table) (a : Fin 2) (t : Fin k) :
    Disjoint (slotListSet (inp.core a t)) (inp.shell a).toSet := by
  rw [← shell_eq inp a, Set.disjoint_iUnion_right]
  intro s
  by_cases hts : inp.ord s = t
  · subst hts
    have h := sd_cross ((hv.phys a).base_disj (inp.ord s))
    simpa only [Equiv.symm_apply_apply, slotListSet_singleton] using h
  · have h := (hv.phys a).base_cross (Ne.symm hts)
    refine h.mono ?_ (subset_slotListSet_of_mem' (inp.sh_mem_base a s))
    rw [inp.base_eq, slotListSet_append]; exact Set.subset_union_left

/-- The layout after the anchor withdrawal and the boundary shifts is physically valid. -/
lemma post_pv (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') :
    PiecesValid (inp.outside \ R.toSet) (inp.postBase ret G') (inp.postPiece ret R) := by
  have hcore : ∀ t, SlotsDisjoint (inp.core ret t) := fun t =>
    sd_left ((hv.phys ret).base_disj t)
  have hG'sub : ∀ s, (G' s).toSet ⊆ (inp.shell ret).toSet := fun s => hG'.subset_shell s
  have hreb : PiecesValid inp.outside (inp.postBase ret G') (inp.piece ret) := by
    refine pv_rebase (hv.phys ret) _ (fun t => ?_) (fun t₁ t₂ hne => ?_) ?_
    · unfold StoppedTwoLayouts.postBase
      refine slotsDisjoint_append (hcore t) (slotsDisjoint_singleton _) ?_
      simp only [slotListSet_singleton]
      exact (hv.core_disj_shell ret t).mono_right (hG'sub _)
    · dsimp only
      unfold StoppedTwoLayouts.postBase
      simp only [slotListSet_append, slotListSet_singleton]
      have hcc : Disjoint (slotListSet (inp.core ret t₁)) (slotListSet (inp.core ret t₂)) := by
        have h := (hv.phys ret).base_cross hne
        simp only [inp.base_eq, slotListSet_append] at h
        exact h.mono Set.subset_union_left Set.subset_union_left
      have hGG : Disjoint (G' (inp.ord.symm t₁)).toSet (G' (inp.ord.symm t₂)).toSet :=
        hG'.pairwise_disjoint (fun h => hne (inp.ord.symm.injective h))
      refine Disjoint.union_left (Disjoint.union_right hcc ?_) (Disjoint.union_right ?_ hGG)
      · exact (hv.core_disj_shell ret t₁).mono_right (hG'sub _)
      · exact ((hv.core_disj_shell ret t₂).mono_right (hG'sub _)).symm
    · have e1 : (⋃ t, slotListSet (inp.postBase ret G' t)) =
          (⋃ t, slotListSet (inp.core ret t)) ∪ ⋃ s, (G' s).toSet := by
        unfold StoppedTwoLayouts.postBase
        simp only [slotListSet_append, slotListSet_singleton, Set.iUnion_union_distrib]
        congr 1
        exact (Equiv.iSup_comp (g := fun s => (G' s).toSet) inp.ord.symm)
      have e2 : (⋃ t, slotListSet (inp.base ret t)) =
          (⋃ t, slotListSet (inp.core ret t)) ∪ ⋃ s, (inp.sh ret s).toSet := by
        simp only [inp.base_eq, slotListSet_append, slotListSet_singleton,
          Set.iUnion_union_distrib]
        congr 1
        exact (Equiv.iSup_comp (g := fun s => (inp.sh ret s).toSet) inp.ord.symm)
      rw [e1, e2, ShellUnion.iUnion_eq hG', shell_eq]
  refine pv_cut hreb iAnc _ R.toSet (slotsDisjoint_slotMinus _ _) ?_ ?_
  · rw [slotListSet_slotMinus, inp.piece_anc, slotListSet_singleton]
  · rw [inp.piece_anc, slotListSet_singleton]; exact hR

/-- The value of a retained holding after the withdrawal. -/
lemma val_postHold (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') (v : CakeValuation)
    (t : Fin k) :
    v.val (slotListSet (inp.postHold ret R G' t)) =
      v.val (slotListSet (inp.hold ret t)) - v.val (inp.sh ret (inp.ord.symm t)).toSet +
        v.val (G' (inp.ord.symm t)).toSet - (if t = inp.d then v.val R.toSet else 0) := by
  have hpv := hv.post_pv ret hR hG'
  unfold StoppedTwoLayouts.postHold StoppedTwoLayouts.hold
  rw [val_ownedHold_eq hpv, val_ownedHold_eq (hv.phys ret)]
  unfold StoppedTwoLayouts.postPiece
  rw [sum_update_piece]
  have hb1 : v.val (slotListSet (inp.postBase ret G' t)) =
      v.val (slotListSet (inp.core ret t)) + v.val (G' (inp.ord.symm t)).toSet := by
    have h := hpv.base_disj t
    unfold StoppedTwoLayouts.postBase at h ⊢
    rw [slotListSet_append, v.val_union_disjoint (sd_cross h) (measurableSet_slotListSet _),
      slotListSet_singleton]
  have hb0 : v.val (slotListSet (inp.base ret t)) =
      v.val (slotListSet (inp.core ret t)) + v.val (inp.sh ret (inp.ord.symm t)).toSet := by
    have h := (hv.phys ret).base_disj t
    rw [inp.base_eq] at h ⊢
    rw [slotListSet_append, v.val_union_disjoint (sd_cross h) (measurableSet_slotListSet _),
      slotListSet_singleton]
  rw [hb1, hb0, val_slotMinus v hR, inp.piece_anc, slotListSet_singleton]
  have hown : inp.own0 iAnc = inp.d := rfl
  rw [hown]
  by_cases htd : t = inp.d
  · subst htd; simp only [ite_true]; ring
  · simp only [Ne.symm htd, ite_false, htd]; ring

end StoppedTwoLayouts.Valid

/-! ## Part L: The retained layout is an account on `C ⊔ R` -/

lemma nv_eq {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {Mc : Fin k ≃ Fin k}
    (C : InnerCtx W B G table Mc) (i : Fin k) (S : Set ℝ) :
    B.normVal W i S = (W i).val S / B.rawBankVal i := by
  unfold EntranceBank.normVal; rw [C.hidx]

lemma raw_pos {k : ℕ} (B : EntranceBank k (Fin k)) (i : Fin k) : 0 < B.rawBankVal i :=
  B.hRawPos i

/-- The post-withdrawal tolerance `P_list K_tax⁻¹ + 12 θ`. -/
noncomputable def t0post (mo : AuditMode) (k : ℕ) : ℝ := ypow k (mo.kExp - 4) + 12 * mo.θ k

lemma t0post_nonneg {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) : 0 ≤ t0post mo k := by
  unfold t0post AuditMode.θ; have := ypow_pos hk (mo.kExp - 4); have := ypow_pos hk 83; positivity

lemma t0post_le {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) : t0post mo k ≤ tauParam k := by
  unfold t0post AuditMode.θ
  rw [tauParam_eq_ypow]
  have h1 : ypow k (mo.kExp - 4) ≤ ypow k 13 := ypow_anti hk (by have := mo.kExp_ge; omega)
  have h2 : 12 * ypow k 83 ≤ ypow k 82 := by
    have := ypow_succ_le hk (c := 12) (by norm_num) (by norm_num) 82; simpa using this
  have h3 : ypow k 82 ≤ ypow k 13 := ypow_anti hk (by norm_num)
  have h4 : 2 * ypow k 13 ≤ ypow k 12 := by
    have := ypow_succ_le hk (c := 2) (by norm_num) (by norm_num) 12; simpa using this
  linarith

lemma kinv_split {k : ℕ} (mo : AuditMode) : mo.Kinv k = ypow k (mo.kExp - 4) * ypow k 4 := by
  unfold AuditMode.Kinv; rw [← ypow_add]; congr 1; have := mo.kExp_ge; omega

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

/-- A layout's shortfall is at most `K_tax⁻¹ P_list` times any anchor covering `K_tax D̂`. -/
lemma short_le_anchor (hv : inp.Valid W B G table) (hk : 1 ≤ k) (a : Fin 2) {Rv : Fin k → ℝ}
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * Rv i) (i : Fin k) :
    G.rowShortfall (fun i t => table i t + (W i).val (slotListSet (inp.hold a t))) (inp.M a) i ≤
      ypow k (inp.mode.kExp - 4) * Rv i := by
  have h := (hv.short a i).trans (hcover i)
  rw [kinv_split] at h
  have hy := ypow_pos hk 4
  nlinarith

/-- The shortfall after the boundary shifts (Lemma C.4). -/
lemma post_short {Mc : Fin k ≃ Fin k} (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table)
    (ret : Fin 2) {R : CakeSlot} (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {c0 : Fin k → ℝ}
    (hc0 : ∀ i, c0 i = (W i).val (slotListSet inp.R_res) / B.rawBankVal i)
    (hloss : ∀ i l, (i, l) ∈ G.edges →
      |anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i l -
          1 / (k : ℝ) * B.normVal W i R.toSet| ≤
        6 * inp.mode.θ k * (c0 i + B.normVal W i R.toSet))
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    (i : Fin k) :
    G.rowShortfall (fun i t => table i t + (W i).val (slotListSet (inp.postHold ret R G' t)))
        (inp.M ret) i ≤
      t0post inp.mode k * ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) := by
  have hk := inp.hk1
  have hE := raw_pos B i
  have hc_nn : 0 ≤ (W i).val (slotListSet inp.R_res) := (W i).val_nonneg _
  have hR_nn : 0 ≤ (W i).val R.toSet := (W i).val_nonneg _
  have hθ : 0 ≤ inp.mode.θ k := (ypow_pos hk 83).le
  -- the post table is the old table minus `E` times the net loss
  have hpost : ∀ l, table i l + (W i).val (slotListSet (inp.postHold ret R G' l)) =
      table i l + (W i).val (slotListSet (inp.hold ret l)) -
        B.rawBankVal i * anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i l := by
    intro l
    rw [hv.val_postHold ret hR hG' (W i) l]
    unfold anchorShiftNetLoss
    rw [hv.hord, nv_eq C, nv_eq C, nv_eq C]
    by_cases hl : l = inp.d
    · simp only [hl, ite_true]; field_simp; ring
    · simp only [hl, ite_false]; field_simp; ring
  have hstep : ∀ l, (i, l) ∈ G.edges →
      (table i l + (W i).val (slotListSet (inp.postHold ret R G' l))) -
          (table i (inp.M ret i) + (W i).val (slotListSet (inp.postHold ret R G' (inp.M ret i)))) ≤
        (table i l + (W i).val (slotListSet (inp.hold ret l))) -
          (table i (inp.M ret i) + (W i).val (slotListSet (inp.hold ret (inp.M ret i)))) +
          12 * inp.mode.θ k * ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) := by
    intro l hl
    have h1 := abs_le.mp (hloss i l hl)
    have h2 := abs_le.mp (hloss i (inp.M ret i) (hv.M_perf ret i))
    rw [hpost, hpost]
    rw [hc0, nv_eq C] at h1 h2
    have hkey : B.rawBankVal i * (6 * inp.mode.θ k * ((W i).val (slotListSet inp.R_res) /
        B.rawBankVal i + (W i).val R.toSet / B.rawBankVal i)) =
        6 * inp.mode.θ k * ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) := by
      field_simp
    set n₁ := anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i l
    set n₂ := anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i (inp.M ret i)
    set e := 6 * inp.mode.θ k * ((W i).val (slotListSet inp.R_res) /
        B.rawBankVal i + (W i).val R.toSet / B.rawBankVal i)
    have h3 : B.rawBankVal i * (n₂ - n₁) ≤ B.rawBankVal i * (2 * e) :=
      mul_le_mul_of_nonneg_left (by linarith [h1.1, h1.2, h2.1, h2.2]) hE.le
    nlinarith
  have hsf := rowShortfall_le_add
    (A := fun i t => table i t + (W i).val (slotListSet (inp.hold ret t)))
    (A' := fun i t => table i t + (W i).val (slotListSet (inp.postHold ret R G' t)))
    (e := 12 * inp.mode.θ k * ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet))
    (hv.M_perf ret) i (by positivity) hstep
  have hold := hv.short_le_anchor hk ret hcover i
  unfold t0post
  have hy := (ypow_pos hk (inp.mode.kExp - 4)).le
  nlinarith

end StoppedTwoLayouts.Valid

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma anchor_part_disj_res (hv : inp.Valid W B G table) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) : Disjoint (slotListSet inp.R_res) R.toSet :=
  (hv.anchor_disj_res.mono_left hR).symm

lemma pool_disj (hv : inp.Valid W B G table) {R : CakeSlot} (hR : R.toSet ⊆ inp.anchorHost.toSet) :
    SlotsDisjoint (inp.R_res ++ [R]) :=
  slotsDisjoint_append hv.res_disj (slotsDisjoint_singleton _)
    (by rw [slotListSet_singleton]; exact hv.anchor_part_disj_res hR)

lemma val_pool (hv : inp.Valid W B G table) {R : CakeSlot} (hR : R.toSet ⊆ inp.anchorHost.toSet)
    (v : CakeValuation) :
    v.val (slotListSet (inp.R_res ++ [R])) = v.val (slotListSet inp.R_res) + v.val R.toSet := by
  rw [slotListSet_append, slotListSet_singleton,
    v.val_union_disjoint (hv.anchor_part_disj_res hR) R.measurableSet]

lemma ptbl_eq (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G')
    {oldv newv : Fin k → Fin k → ℝ} {rv : Fin k → ℝ}
    (hold : ∀ i t, (i, t) ∈ G.edges → oldv i t = (W i).val (inp.sh ret (inp.ord.symm t)).toSet)
    (hnew : ∀ i t, (i, t) ∈ G.edges → newv i t = (W i).val (G' (inp.ord.symm t)).toSet)
    (hrv : ∀ i, rv i = (W i).val R.toSet) (i t : Fin k) (hit : (i, t) ∈ G.edges) :
    inp.tbl ret i t - oldv i t + newv i t - (if t = inp.d then rv i else 0) =
      (W i).val (slotListSet (inp.postHold ret R G' t)) := by
  rw [hv.val_postHold ret hR hG', hv.tbl_eq ret i t hit, hold i t hit, hnew i t hit, hrv]

/-- After a passed rebalancing, the retained layout is an account on `C ⊔ R` with tolerance
`t0post`. -/
lemma post_retained {Mc : Fin k ≃ Fin k} (C : InnerCtx W B G table Mc)
    (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {c0 : Fin k → ℝ}
    (hc0 : ∀ i, c0 i = (W i).val (slotListSet inp.R_res) / B.rawBankVal i)
    (hloss : ∀ i l, (i, l) ∈ G.edges →
      |anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i l -
          1 / (k : ℝ) * B.normVal W i R.toSet| ≤
        6 * inp.mode.θ k * (c0 i + B.normVal W i R.toSet))
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    {ptbl : Fin k → Fin k → ℝ}
    (hptbl : ∀ i t, (i, t) ∈ G.edges → ptbl i t = (W i).val (slotListSet (inp.postHold ret R G' t))) :
    Retained W G table (inp.postHold ret R G') ptbl (inp.M ret) (inp.R_res ++ [R])
      (t0post inp.mode k) := by
  have hpv := hv.post_pv ret hR hG'
  have hcov := ownedHold_cover hpv inp.own0
  have hsub : ∀ t, slotListSet (inp.postHold ret R G' t) ⊆ inp.outside \ R.toSet := by
    intro t; rw [← hcov]
    exact Set.subset_iUnion (fun t => slotListSet (inp.postHold ret R G' t)) t
  have hRout : R.toSet ⊆ inp.outside := hR.trans hv.anchor_sub
  refine ⟨fun t => ownedHold_disj hpv _ t, ownedHold_cross hpv _, hv.pool_disj hR, fun t => ?_, ?_,
    hptbl, hv.M_perf ret, fun i => ?_, t0post_nonneg inp.hk1 _, t0post_le inp.hk1 _, ?_⟩
  · rw [slotListSet_append, slotListSet_singleton]
    refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact (inp.outside_disj.mono_left Set.sdiff_subset).mono_left (hsub t)
    · exact Set.disjoint_sdiff_left.mono_left (hsub t)
  · unfold StoppedTwoLayouts.postHold
    rw [hcov, slotListSet_append, slotListSet_singleton, ← inp.outside_union]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨hx, -⟩ | hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx
      · exact Or.inl (hRout hx)
    · rintro (hx | hx)
      · by_cases hxR : x ∈ R.toSet
        · exact Or.inr (Or.inr hxR)
        · exact Or.inl ⟨hx, hxR⟩
      · exact Or.inr (Or.inl hx)
  · rw [hv.val_pool hR]
    exact hv.post_short C ret hR hG' hc0 hloss hcover i
  · simp only [List.length_append, List.length_singleton]
    rcases hv.hres with h | h <;> rw [h] <;> simp

/-- With an empty anchor, layout `0` is an exact account on the reserve. -/
lemma empty_retained (hv : inp.Valid W B G table) (hzero : ∀ i, DhTrue W B inp i = 0) :
    Retained W G table (inp.hold 0) (inp.tbl 0) (inp.M 0) inp.R_res 0 := by
  have hcov := hv.hold_cover 0
  have hsub : ∀ t, slotListSet (inp.hold 0 t) ⊆ inp.outside := by
    intro t; rw [← hcov]; exact Set.subset_iUnion (fun t => slotListSet (inp.hold 0 t)) t
  refine ⟨hv.hold_disj 0, hv.hold_cross 0, hv.res_disj,
    fun t => inp.outside_disj.mono_left (hsub t), by rw [hcov]; exact inp.outside_union,
    fun i t hit => hv.tbl_eq 0 i t hit, hv.M_perf 0, fun i => ?_, le_rfl,
    (tauParam_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one inp.hk1)).le, ?_⟩
  · have h := hv.short 0 i
    rw [hzero i, zero_mul] at h
    have hy := ypow_pos inp.hk1 4
    rw [zero_mul]
    nlinarith
  · rcases hv.hres with h | h <;> rw [h] <;> simp

end StoppedTwoLayouts.Valid

/-! ## Part M: Lemma C.3's exit after a failed calibration -/

section NumericsM

variable {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode)
include hk

lemma kinv_pos : 0 < mo.Kinv k := ypow_pos hk _

lemma kinv_le : mo.Kinv k ≤ ypow k 332 := ypow_anti hk mo.kExp_ge

lemma omega_pos : 0 < mo.ω k := ypow_pos hk _

lemma theta_pos : 0 < mo.θ k := ypow_pos hk _

lemma small_y82 {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 100) : c * ypow k 82 ≤ ypow k 12 / 1000 := by
  have h1 : c * ypow k 82 ≤ ypow k 81 := by
    have := ypow_succ_le hk hc0 (by linarith) 81; simpa using this
  have h2 : ypow k 81 ≤ ypow k 13 := ypow_anti hk (by norm_num)
  have h3 : 1000 * ypow k 13 ≤ ypow k 12 := ypow_succ_le hk (by norm_num) le_rfl 12
  linarith

lemma kinv_le_y82 : mo.Kinv k ≤ ypow k 82 := (kinv_le hk mo).trans (ypow_anti hk (by norm_num))

lemma omega_le_y82 : mo.ω k ≤ ypow k 82 := by unfold AuditMode.ω; exact ypow_anti hk (by norm_num)

lemma theta_le_y82 : mo.θ k ≤ ypow k 82 := by unfold AuditMode.θ; exact ypow_anti hk (by norm_num)

lemma t0post_le_y82 : t0post mo k ≤ 13 * ypow k 82 := by
  unfold t0post
  have h1 : ypow k (mo.kExp - 4) ≤ ypow k 82 := ypow_anti hk (by have := mo.kExp_ge; omega)
  have h2 := theta_le_y82 hk mo
  linarith

lemma c3_tol : t0post mo k + 2 * mo.Kinv k + mo.ω k ≤ tauParam k := by
  rw [tauParam_eq_ypow]
  have h1 := t0post_le_y82 hk mo
  have h2 := kinv_le_y82 hk mo
  have h3 := omega_le_y82 hk mo
  have h4 := small_y82 hk (c := 16) (by norm_num) (by norm_num)
  have h5 := (ypow_pos hk 12).le
  linarith

lemma c3_half : 2 * 0 + ((mo.Kinv k)⁻¹)⁻¹ + mo.ω k ≤ 1 / 2 := by
  rw [inv_inv]
  have h2 := kinv_le_y82 hk mo
  have h3 := omega_le_y82 hk mo
  have h4 := small_y82 hk (c := 2) (by norm_num) (by norm_num)
  have h5 := ypow_le_one hk 12
  linarith

lemma c3_quarter : 2 / (mo.Kinv k)⁻¹ + mo.ω k ≤ 1 / 4 := by
  rw [div_inv_eq_mul]
  have h2 := kinv_le_y82 hk mo
  have h3 := omega_le_y82 hk mo
  have h4 := small_y82 hk (c := 3) (by norm_num) (by norm_num)
  have h5 := ypow_le_one hk 12
  linarith

lemma c3_gap : gapThr k ≤ 1 / (5 * (mo.Kinv k)⁻¹) := by
  rw [one_div, mul_inv, inv_inv]
  have h1 : 5 * ypow k 19000 ≤ ypow k 18999 := by
    have := ypow_succ_le hk (c := 5) (by norm_num) (by norm_num) 18999; simpa using this
  have h2 : ypow k 18999 ≤ mo.Kinv k := ypow_anti hk (by have := mo.kExp_le; omega)
  rw [gapThr_eq]
  linarith

end NumericsM

lemma c3Stat_sum {k : ℕ} (v : CakeValuation) (L : List CakeSlot) (hL : L = [] ∨ ∃ S, L = [S])
    (R Z : CakeSlot) :
    slotStepIntegral (L ++ [R, Z])
        (fun r => (1 - ∑ _b : Fin k, (fun (_ : Fin k) (_ : Fin (L ++ [R, Z]).length) => (0 : ℝ)) _b r) *
          c3Stat L.length (L ++ [R, Z]).length r) v =
      v.val R.toSet / 2 + v.val Z.toSet := by
  unfold slotStepIntegral c3Stat
  simp only [Finset.sum_const_zero, sub_zero, one_mul]
  rcases hL with rfl | ⟨S, rfl⟩
  · simp [Fin.sum_univ_succ]
    ring
  · simp [Fin.sum_univ_succ]
    ring

lemma inr_ne {k : ℕ} {a b : Fin 7} (h : a ≠ b) : (Sum.inr a : Px k) ≠ Sum.inr b :=
  fun e => h (Sum.inr_injective e)

lemma iCal_ne_iAnc {k : ℕ} : (iCal : Px k) ≠ iAnc := inr_ne (a := 1) (b := 0) (by decide)
lemma iOth_ne_iAnc {k : ℕ} : (iOth : Px k) ≠ iAnc := inr_ne (a := 2) (b := 0) (by decide)
lemma iH1_ne_iAnc {k : ℕ} : (iH1 : Px k) ≠ iAnc := inr_ne (a := 3) (b := 0) (by decide)
lemma iX_ne_iAnc {k : ℕ} : (iX : Px k) ≠ iAnc := inr_ne (a := 4) (b := 0) (by decide)
lemma iH2_ne_iAnc {k : ℕ} : (iH2 : Px k) ≠ iAnc := inr_ne (a := 5) (b := 0) (by decide)
lemma iY_ne_iAnc {k : ℕ} : (iY : Px k) ≠ iAnc := inr_ne (a := 6) (b := 0) (by decide)
lemma iH1_ne_iX {k : ℕ} : (iH1 : Px k) ≠ iX := inr_ne (a := 3) (b := 4) (by decide)
lemma iH2_ne_iY {k : ℕ} : (iH2 : Px k) ≠ iY := inr_ne (a := 5) (b := 6) (by decide)
lemma iH2_ne_iX {k : ℕ} : (iH2 : Px k) ≠ iX := inr_ne (a := 5) (b := 4) (by decide)
lemma iH2_ne_iH1 {k : ℕ} : (iH2 : Px k) ≠ iH1 := inr_ne (a := 5) (b := 3) (by decide)
lemma iY_ne_iX {k : ℕ} : (iY : Px k) ≠ iX := inr_ne (a := 6) (b := 4) (by decide)
lemma iY_ne_iH1 {k : ℕ} : (iY : Px k) ≠ iH1 := inr_ne (a := 6) (b := 3) (by decide)
lemma iCal_ne_iOth {k : ℕ} : (iCal : Px k) ≠ iOth := inr_ne (a := 1) (b := 2) (by decide)

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma res_shape (hv : inp.Valid W B G table) : inp.R_res = [] ∨ ∃ S, inp.R_res = [S] := by
  rcases hv.hres with h | h
  · exact Or.inr ⟨_, h⟩
  · exact Or.inl h

lemma cal_sub (hv : inp.Valid W B G table) : inp.calHost.toSet ⊆ inp.outside := by
  have := pv_piece_sub (hv.phys 0) iCal
  rwa [inp.piece_cal, slotListSet_singleton] at this

lemma cal_disj_anchor (hv : inp.Valid W B G table) :
    Disjoint inp.calHost.toSet inp.anchorHost.toSet := by
  have := hv.piece_disj_of_ne 0 (i := iCal) (j := iAnc) iCal_ne_iAnc
  rwa [inp.piece_cal, inp.piece_anc, slotListSet_singleton, slotListSet_singleton] at this

lemma c3_pv (hv : inp.Valid W B G table) (hZ : inp.Z.toSet ⊆ inp.calHost.toSet) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell 0) G') :
    PiecesValid ((inp.outside \ R.toSet) \ inp.Z.toSet) (inp.postBase 0 G') (inp.c3Piece 0 R) := by
  have hpc : inp.postPiece 0 R iCal = [inp.calHost] := by
    unfold StoppedTwoLayouts.postPiece; rw [Function.update_of_ne iCal_ne_iAnc]; rfl
  refine pv_cut (hv.post_pv 0 hR hG') iCal _ inp.Z.toSet (slotsDisjoint_slotMinus _ _) ?_ ?_
  · rw [slotListSet_slotMinus, hpc, slotListSet_singleton]
  · rw [hpc, slotListSet_singleton]; exact hZ

lemma val_c3Hold (hv : inp.Valid W B G table) (hZ : inp.Z.toSet ⊆ inp.calHost.toSet) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell 0) G') (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (inp.c3Hold 0 R G' t)) =
      v.val (slotListSet (inp.postHold 0 R G' t)) - (if t = inp.d then v.val inp.Z.toSet else 0) := by
  have hpc : inp.postPiece 0 R iCal = [inp.calHost] := by
    unfold StoppedTwoLayouts.postPiece; rw [Function.update_of_ne iCal_ne_iAnc]; rfl
  unfold StoppedTwoLayouts.c3Hold StoppedTwoLayouts.postHold
  rw [val_ownedHold_eq (hv.c3_pv hZ hR hG'), val_ownedHold_eq (hv.post_pv 0 hR hG')]
  unfold StoppedTwoLayouts.c3Piece
  rw [sum_update_piece, hpc, slotListSet_singleton, val_slotMinus v hZ]
  have hown : inp.own0 iCal = inp.d := rfl
  rw [hown]
  by_cases htd : t = inp.d
  · subst htd; simp only [ite_true]; ring
  · simp only [Ne.symm htd, ite_false, htd]; ring

end StoppedTwoLayouts.Valid

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

/-- The account of Lemma C.3's exit is a valid measured division. -/
theorem c3Outcome_valid {Mc : Fin k ≃ Fin k} (C : InnerCtx W B G table Mc)
    (hv : inp.Valid W B G table) (hcal : inp.calPassed = false) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell 0) G') {ptbl : Fin k → Fin k → ℝ}
    (hret : Retained W G table (inp.postHold 0 R G') ptbl (inp.M 0) (inp.R_res ++ [R])
      (t0post inp.mode k))
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {rv zv : Fin k → ℝ} (hrv : ∀ i, rv i = (W i).val R.toSet)
    (hzv : ∀ i, zv i = (W i).val inp.Z.toSet)
    (hpos : ∀ i, 0 < (W i).val (slotListSet inp.R_res) + (W i).val R.toSet)
    (hshare : ∀ i j, |(W i).val (slotListSet inp.R_res) /
        ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) -
      (W j).val (slotListSet inp.R_res) /
        ((W j).val (slotListSet inp.R_res) + (W j).val R.toSet)| ≤ inp.mode.ω k)
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    {w : Fin k}
    (hatt : inp.mode.Kinv k * (W w).val R.toSet =
      |(W w).val inp.Z.toSet - (W w).val (slotListSet inp.R_res)|) :
    (c3Outcome G table inp R G' cvl rv zv ptbl w).Valid W id (Set.Ioc 0 1) G table ∧
      readLen (c3Outcome G table inp R G' cvl rv zv ptbl w) ≤ 10 := by
  have hk := inp.hk1
  obtain ⟨hres, hZ, hca, haZ, hcw, hwZ⟩ := hv.cal hcal
  have hcS : slotListSet inp.R_res = inp.C0.toSet := by rw [hres, slotListSet_singleton]
  have hZout : inp.Z.toSet ⊆ inp.outside := hZ.trans hv.cal_sub
  have hRout : R.toSet ⊆ inp.outside := hR.trans hv.anchor_sub
  have hRZ : Disjoint R.toSet inp.Z.toSet := (hv.cal_disj_anchor.mono hZ hR).symm
  have hcR : Disjoint (slotListSet inp.R_res) R.toSet := hv.anchor_part_disj_res hR
  have hcZ : Disjoint (slotListSet inp.R_res) inp.Z.toSet :=
    (inp.outside_disj.mono_left hZout).symm
  have hpv3 := hv.c3_pv hZ hR hG'
  have hcov3 := ownedHold_cover hpv3 inp.own0
  have hsub3 : ∀ t, slotListSet (inp.c3Hold 0 R G' t) ⊆ (inp.outside \ R.toSet) \ inp.Z.toSet := by
    intro t; rw [← hcov3]; exact Set.subset_iUnion (fun t => slotListSet (inp.c3Hold 0 R G' t)) t
  set rem := inp.R_res ++ [R, inp.Z] with hrem
  have hremset : slotListSet rem = slotListSet inp.R_res ∪ (R.toSet ∪ inp.Z.toSet) := by
    rw [hrem, slotListSet_append, slotListSet_cons, slotListSet_singleton]
  have hrem_disj : SlotsDisjoint rem :=
    slotsDisjoint_append hv.res_disj
      (slotsDisjoint_cons (slotsDisjoint_singleton _) (by rw [slotListSet_singleton]; exact hRZ))
      (by rw [slotListSet_cons, slotListSet_singleton]; exact Disjoint.union_right hcR hcZ)
  have hremset2 : slotListSet inp.R_res ∪ R.toSet ∪ inp.Z.toSet = slotListSet rem := by
    rw [hremset, Set.union_assoc]
  have hremval : ∀ i, (W i).val (slotListSet rem) =
      (W i).val (slotListSet inp.R_res) + (W i).val R.toSet + (W i).val inp.Z.toSet := by
    intro i
    rw [hremset, (W i).val_union_disjoint (Disjoint.union_right hcR hcZ)
      (R.measurableSet.union inp.Z.measurableSet), (W i).val_union_disjoint hRZ inp.Z.measurableSet]
    ring
  -- Lemma C.3 on the normalized values
  have hE : ∀ i, 0 < B.rawBankVal i := fun i => raw_pos B i
  have hKpos : 0 < (inp.mode.Kinv k)⁻¹ := inv_pos.mpr (kinv_pos hk _)
  have hnorm_union : ∀ i, B.normVal W i (slotListSet inp.R_res ∪ R.toSet) =
      0 + B.normVal W i (slotListSet inp.R_res) + B.normVal W i R.toSet := by
    intro i; rw [zero_add]; exact B.normVal_union_disjoint W i hcR R.measurableSet
  have hDisjB'Z : Disjoint (slotListSet inp.R_res ∪ R.toSet) inp.Z.toSet :=
    Disjoint.union_left hcZ hRZ
  have hpTrue : ∀ i, pTrue W B inp i =
      |(W i).val inp.Z.toSet - (W i).val (slotListSet inp.R_res)| / B.rawBankVal i := by
    intro i; unfold pTrue; rw [hcal]; rfl
  have hC3 := lemma_C3_audit_withdrawal_separation B W G inp.d (Z := inp.Z)
    (B'_set := slotListSet inp.R_res ∪ R.toSet) (C_set := slotListSet inp.R_res)
    (B' := fun i => B.normVal W i (slotListSet inp.R_res ∪ R.toSet)) (E := fun _ => 0)
    (c := fun i => B.normVal W i (slotListSet inp.R_res)) (R := fun i => B.normVal W i R.toSet)
    (K_tax := (inp.mode.Kinv k)⁻¹) (e_star := 0) (ω := inp.mode.ω k) (a := inp.calAtt)
    (w := inp.calFail) (u := w)
    ((measurableSet_slotListSet _).union R.measurableSet) (measurableSet_slotListSet _)
    Set.subset_union_left hDisjB'Z (fun _ => rfl) (fun _ => rfl) hnorm_union (fun _ => le_rfl)
    (fun i => B.normVal_nonneg W i _)
    (by rw [nv_eq C, hcS]; exact div_pos hca (hE _))
    (by rw [nv_eq C, hcS]; exact div_pos hcw (hE _))
    (by rw [nv_eq C, nv_eq C, hcS, haZ])
    (by rw [nv_eq C, nv_eq C, hcS]
        have := hE inp.calFail
        rw [mul_div_assoc', div_lt_div_iff_of_pos_right this]; exact hwZ)
    hKpos
    (fun i => by
      rw [nv_eq C, nv_eq C, nv_eq C, ← sub_div, abs_div, abs_of_pos (hE i), ← mul_div_assoc,
        div_le_div_iff_of_pos_right (hE i)]
      have h1 : pTrue W B inp i ≤ DhTrue W B inp i := le_max_right _ _
      rw [hpTrue i] at h1
      have h2 := (mul_le_mul_of_nonneg_right h1 (hE i).le).trans (hcover i)
      rw [div_mul_cancel₀ _ (hE i).ne'] at h2
      have h3 := kinv_pos hk inp.mode
      rw [inv_mul_le_iff₀ h3]; linarith)
    (fun i _ => by simp)
    (fun i j hi hj => by
      rw [nv_eq C, nv_eq C, nv_eq C, nv_eq C]
      rw [nv_eq C] at hi hj
      have hu : ∀ a, (W a).val (slotListSet inp.R_res ∪ R.toSet) =
          (W a).val (slotListSet inp.R_res) + (W a).val R.toSet := fun a =>
        (W a).val_union_disjoint hcR R.measurableSet
      rw [hu, hu, div_div_div_cancel_right₀ (hE i).ne', div_div_div_cancel_right₀ (hE j).ne']
      exact hshare i j)
    (c3_half hk _) (c3_quarter hk _)
    (by rw [nv_eq C]; rw [(W w).val_union_disjoint hcR R.measurableSet]; exact div_pos (hpos w) (hE w))
    (by rw [nv_eq C, nv_eq C, nv_eq C, ← sub_div, abs_div, abs_of_pos (hE w), ← hatt]
        have h3 := (kinv_pos hk inp.mode).ne'
        field_simp)
  obtain ⟨-, hZsh, -, -, -, hmean_a, hsep⟩ := hC3
  -- the statistic of the division
  have hstat : ∀ i, slotStepIntegral rem (fun r => (1 - ∑ _b : Fin k,
      (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) _b r) *
        c3Stat inp.R_res.length rem.length r) (W i) =
      (W i).val R.toSet / 2 + (W i).val inp.Z.toSet := fun i =>
    c3Stat_sum (W i) inp.R_res hv.res_shape R inp.Z
  have hres_int : ∀ i, slotStepIntegral rem (fun r => 1 - ∑ b : Fin k,
      (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b r) (W i) =
      (W i).val (slotListSet rem) := fun i => residual_zero_refund (W i) hrem_disj
  have hmean : ∀ i, statisticMean (W i) (calPrefixStatistic inp.Z.toSet (slotListSet inp.R_res))
      (slotListSet inp.R_res ∪ R.toSet ∪ inp.Z.toSet) =
      ((W i).val R.toSet / 2 + (W i).val inp.Z.toSet) / (W i).val (slotListSet rem) := by
    intro i
    have hpos' : 0 < B.normVal W i (slotListSet inp.R_res ∪ R.toSet ∪ inp.Z.toSet) := by
      rw [nv_eq C, hremset2, hremval]
      have := hpos i
      have := (W i).val_nonneg inp.Z.toSet
      exact div_pos (by linarith) (hE i)
    have hm := statisticMean_calPrefixStatistic B W i inp.Z.measurableSet
      (measurableSet_slotListSet inp.R_res)
      (((measurableSet_slotListSet _).union R.measurableSet).union inp.Z.measurableSet)
      Set.subset_union_right (Set.subset_union_left.trans Set.subset_union_left) hpos'
    simp only [C.hidx] at hm
    rw [hm, nv_eq C, nv_eq C, nv_eq C, hremset2, hremval]
    have := hpos i
    have := (W i).val_nonneg inp.Z.toSet
    have hd : 0 < (W i).val (slotListSet inp.R_res) + (W i).val R.toSet + (W i).val inp.Z.toSet :=
      by linarith
    have he := hE i
    field_simp
    ring
  have hmw := hmean w
  have hma := hmean inp.calAtt
  simp only [C.hidx] at hsep
  rw [hmw, hma] at hsep
  refine ⟨⟨fun t => ownedHold_disj hpv3 _ t, hrem_disj, ownedHold_cross hpv3 _, fun t => ?_, ?_,
    fun i => ?_, fun a b hab => ?_, subset_rfl, fun a b hab hn => absurd hab hn, fun _ _ => le_rfl,
    inv_pow_84_le_one hk, fun r => by simp, by simp, hv.M_perf 0, fun a => ?_, ⟨fun a => ?_,
    fun r => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- the holdings avoid the pool
    rw [hremset]
    refine Set.disjoint_union_right.mpr ⟨?_, Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact (inp.outside_disj.mono_left (Set.sdiff_subset.trans Set.sdiff_subset)).mono_left
        (hsub3 t)
    · exact (Set.disjoint_sdiff_left.mono_left Set.sdiff_subset).mono_left (hsub3 t)
    · exact Set.disjoint_sdiff_left.mono_left (hsub3 t)
  · -- cover
    unfold StoppedTwoLayouts.c3Hold at hcov3 ⊢
    rw [hcov3, hremset, ← inp.outside_union]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨hx, -⟩, -⟩ | hx | hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx
      · exact Or.inl (hRout hx)
      · exact Or.inl (hZout hx)
    · rintro (hx | hx)
      · by_cases hxR : x ∈ R.toSet
        · exact Or.inr (Or.inr (Or.inl hxR))
        · by_cases hxZ : x ∈ inp.Z.toSet
          · exact Or.inr (Or.inr (Or.inr hxZ))
          · exact Or.inl ⟨⟨hx, hxR⟩, hxZ⟩
      · exact Or.inr (Or.inl hx)
  · -- recorded values of the pool
    simp only [id, List.map_append, List.map_cons, List.map_nil, hcvl, hrv, hzv]
  · -- scores on open edges
    simp only [id]
    rw [hret.htbl a b hab, hv.val_c3Hold hZ hR hG', hzv]
    ring
  · -- the shortfall
    simp only [id]
    have hfun : (fun a' b' => (fun i t => table i t + ptbl i t - (if t = inp.d then zv i else 0))
        a' b' + slotStepIntegral rem ((fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b')
          (W a')) = fun i t => table i t + ptbl i t - (if t = inp.d then zv i else 0) := by
      funext a' b'; rw [slotStepIntegral_zero, add_zero]
    rw [hfun, hres_int a]
    rw [rowShortfall_congr_edges (inp.M 0) a
      (A' := fun i t => table i t + (W i).val (slotListSet (inp.postHold 0 R G' t)) -
        (if t = inp.d then (W i).val inp.Z.toSet else 0))
      (fun l hl => by rw [hret.htbl a l hl, hzv]) (hv.M_perf 0 a)]
    have hZa : (W a).val inp.Z.toSet ≤
        (2 * inp.mode.Kinv k + inp.mode.ω k) *
          ((W a).val (slotListSet inp.R_res) + (W a).val R.toSet) := by
      have h := hZsh a (by
        show 0 < B.normVal W a (slotListSet inp.R_res ∪ R.toSet)
        rw [nv_eq C, (W a).val_union_disjoint hcR R.measurableSet]; exact div_pos (hpos a) (hE a))
      rw [nv_eq C, nv_eq C, (W a).val_union_disjoint hcR R.measurableSet,
        div_div_div_cancel_right₀ (hE a).ne', div_inv_eq_mul, div_le_iff₀ (hpos a)] at h
      exact h
    have hstep := rowShortfall_le_add
      (A := fun i t => table i t + (W i).val (slotListSet (inp.postHold 0 R G' t)))
      (A' := fun i t => table i t + (W i).val (slotListSet (inp.postHold 0 R G' t)) -
        (if t = inp.d then (W i).val inp.Z.toSet else 0))
      (e := (W a).val inp.Z.toSet) (hv.M_perf 0) a ((W a).val_nonneg _) (fun l _ => by
        have hz := (W a).val_nonneg inp.Z.toSet
        split_ifs <;> linarith)
    have hpost := hret.hshort a
    rw [hv.val_pool hR] at hpost
    have htol := c3_tol hk inp.mode
    have hτ := (tauParam_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).le
    rw [hremval]
    have hz := (W a).val_nonneg inp.Z.toSet
    have hp := hpos a
    nlinarith
  · simp only [id]
    rw [hres_int, hremval]
    have := hpos a; have := (W a).val_nonneg inp.Z.toSet; linarith
  · unfold c3Stat; split_ifs <;> norm_num
  · rw [zpow19000_eq]
    have := c3_gap hk inp.mode
    rwa [one_div, mul_inv, inv_inv, ← div_eq_inv_mul] at this
  · simp only [id]
    rw [hstat, hstat, hres_int, hres_int]
    have h5 : (1 : ℝ) / (5 * (inp.mode.Kinv k)⁻¹) = inp.mode.Kinv k / 5 := by
      rw [one_div, mul_inv, inv_inv, div_eq_inv_mul]
    rw [← h5]
    exact hsep
  · simp only [List.length_append, List.length_cons, List.length_nil]
    exact len_le_big (by rcases hv.hres with h | h <;> rw [h] <;> simp)
  · show (inp.R_res ++ [R, inp.Z]).length ≤ 10
    rcases hv.hres with h | h <;> rw [h] <;> simp

end StoppedTwoLayouts.Valid

/-! ## Part N₀: The value changes of the moves -/

lemma val_ownedHold_change {k : ℕ} {ι : Type} [Fintype ι] {outside outside' : Set ℝ}
    {base : Fin k → List CakeSlot} {piece piece' : ι → List CakeSlot}
    (hv : PiecesValid outside base piece) (hv' : PiecesValid outside' base piece')
    (own own' : ι → Fin k) (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (ownedHold base piece' own' t)) =
      v.val (slotListSet (ownedHold base piece own t)) +
        ∑ i, ((if own' i = t then v.val (slotListSet (piece' i)) else 0) -
          (if own i = t then v.val (slotListSet (piece i)) else 0)) := by
  rw [val_ownedHold_eq hv', val_ownedHold_eq hv, Finset.sum_sub_distrib]; ring

/-- The sum over the pieces of the exchange moves. -/
lemma exOwn_sum {k : ℕ} (d j l : Fin k) (hjl : j ≠ l) (pv : Px k → ℝ) (t : Fin k)
    (own0 : Px k → Fin k) (h0 : ∀ tb, own0 (.inl tb) = tb.1) (h0' : ∀ i, own0 (.inr i) = d)
    (own1 : Px k → Fin k)
    (h1 : ∀ tb, own1 (.inl tb) = if tb.2 = 0 ∧ (tb.1 = j ∨ tb.1 = l) then d else tb.1)
    (h1' : ∀ i, own1 (.inr i) = if i = 3 ∨ i = 6 then j else if i = 4 ∨ i = 5 then l else d) :
    ∑ i, ((if own1 i = t then pv i else 0) - (if own0 i = t then pv i else 0)) =
      pv (.inl (j, 0)) * ((if d = t then 1 else 0) - (if j = t then 1 else 0)) +
      pv (.inl (l, 0)) * ((if d = t then 1 else 0) - (if l = t then 1 else 0)) +
      pv iH1 * ((if j = t then 1 else 0) - (if d = t then 1 else 0)) +
      pv iX * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
      pv iH2 * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
      pv iY * ((if j = t then 1 else 0) - (if d = t then 1 else 0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_seven]
  have hinl : ∀ t' : Fin k, ∑ b : Fin 2, ((if own1 (.inl (t', b)) = t then pv (.inl (t', b)) else 0) -
      (if own0 (.inl (t', b)) = t then pv (.inl (t', b)) else 0)) =
      if t' = j ∨ t' = l then pv (.inl (t', 0)) *
        ((if d = t then 1 else 0) - (if t' = t then 1 else 0)) else 0 := by
    intro t'
    rw [Fin.sum_univ_two, h1, h1, h0, h0]
    by_cases ht' : t' = j ∨ t' = l
    · simp only [ht', and_true, ite_true, Fin.isValue, (by decide : (1 : Fin 2) ≠ 0),
        ite_false, sub_self, add_zero]
      split_ifs <;> ring
    · simp only [ht', and_false, ite_false, sub_self, add_zero]
  rw [Finset.sum_congr rfl fun t' _ => hinl t', Finset.sum_eq_add j l hjl]
  · simp only [true_or, or_true, ite_true]
    simp only [h1', h0', iH1, iX, iH2, iY]
    simp only [Fin.isValue, (by decide : (0 : Fin 7) = 3 ↔ False), (by decide : (0 : Fin 7) = 6 ↔ False),
      (by decide : (0 : Fin 7) = 4 ↔ False), (by decide : (0 : Fin 7) = 5 ↔ False),
      (by decide : (1 : Fin 7) = 3 ↔ False), (by decide : (1 : Fin 7) = 6 ↔ False),
      (by decide : (1 : Fin 7) = 4 ↔ False), (by decide : (1 : Fin 7) = 5 ↔ False),
      (by decide : (2 : Fin 7) = 3 ↔ False), (by decide : (2 : Fin 7) = 6 ↔ False),
      (by decide : (2 : Fin 7) = 4 ↔ False), (by decide : (2 : Fin 7) = 5 ↔ False),
      (by decide : (3 : Fin 7) = 6 ↔ False), (by decide : (4 : Fin 7) = 3 ↔ False),
      (by decide : (4 : Fin 7) = 6 ↔ False), (by decide : (5 : Fin 7) = 3 ↔ False),
      (by decide : (5 : Fin 7) = 6 ↔ False), (by decide : (6 : Fin 7) = 3 ↔ False),
      (by decide : (5 : Fin 7) = 4 ↔ False), (by decide : (4 : Fin 7) = 5 ↔ False),
      or_false, ite_false, ite_true, or_true, sub_self]
    split_ifs <;> ring
  · intro c _ hc
    have : ¬ (c = j ∨ c = l) := by tauto
    simp [this]
  · simp
  · simp

/-- The sum over the pieces of the Lemma A.2 moves. -/
lemma a2Own_sum {k : ℕ} (d tR tQ : Fin k) (pv pv' : Px k → ℝ) (t : Fin k)
    (hpv : ∀ i, i ≠ iAnc → i ≠ iOth → pv' i = pv i)
    (own0 : Px k → Fin k) (h0 : ∀ tb, own0 (.inl tb) = tb.1) (h0' : ∀ i, own0 (.inr i) = d)
    (own1 : Px k → Fin k)
    (h1 : ∀ tb, own1 (.inl tb) =
      if (tb.2 = 0 ∧ tb.1 = tR) ∨ (tb.2 = 1 ∧ tb.1 = tQ) then d else tb.1)
    (h1' : ∀ i, own1 (.inr i) = if i = 0 then tR else if i = 2 then tQ else d) :
    ∑ i, ((if own1 i = t then pv' i else 0) - (if own0 i = t then pv i else 0)) =
      (if tR = t then pv' iAnc else 0) - (if d = t then pv iAnc else 0) +
      ((if tQ = t then pv' iOth else 0) - (if d = t then pv iOth else 0)) +
      pv (.inl (tR, 0)) * ((if d = t then 1 else 0) - (if tR = t then 1 else 0)) +
      pv (.inl (tQ, 1)) * ((if d = t then 1 else 0) - (if tQ = t then 1 else 0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_seven]
  have hpvl : ∀ tb, pv' (.inl tb) = pv (.inl tb) := fun tb =>
    hpv _ (by simp [iAnc]) (by simp [iOth])
  have hinl : ∀ t' : Fin k, ∑ b : Fin 2, ((if own1 (.inl (t', b)) = t then pv' (.inl (t', b)) else 0) -
      (if own0 (.inl (t', b)) = t then pv (.inl (t', b)) else 0)) =
      (if t' = tR then pv (.inl (t', 0)) * ((if d = t then 1 else 0) - (if t' = t then 1 else 0))
        else 0) +
      (if t' = tQ then pv (.inl (t', 1)) * ((if d = t then 1 else 0) - (if t' = t then 1 else 0))
        else 0) := by
    intro t'
    rw [Fin.sum_univ_two, h1, h1, h0, h0, hpvl, hpvl]
    simp only [Fin.isValue, (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1),
      true_and, false_and, or_false, false_or]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun t' _ => hinl t', Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have e3 : pv' (.inr 3) = pv (.inr 3) := hpv _ (by simp [iAnc]) (by simp [iOth])
  have e4 : pv' (.inr 4) = pv (.inr 4) := hpv _ (by simp [iAnc]) (by simp [iOth])
  have e5 : pv' (.inr 5) = pv (.inr 5) := hpv _ (by simp [iAnc]) (by simp [iOth])
  have e6 : pv' (.inr 6) = pv (.inr 6) := hpv _ (by simp [iAnc]) (by simp [iOth])
  have e1 : pv' (.inr 1) = pv (.inr 1) := hpv _ (by simp [iAnc]) (by simp [iOth])
  rw [e1, e3, e4, e5, e6]
  simp only [h1', h0', iAnc, iOth, Fin.isValue]
  simp only [(by decide : (1 : Fin 7) = 0 ↔ False), (by decide : (1 : Fin 7) = 2 ↔ False),
    (by decide : (3 : Fin 7) = 0 ↔ False), (by decide : (3 : Fin 7) = 2 ↔ False),
    (by decide : (4 : Fin 7) = 0 ↔ False), (by decide : (4 : Fin 7) = 2 ↔ False),
    (by decide : (5 : Fin 7) = 0 ↔ False), (by decide : (5 : Fin 7) = 2 ↔ False),
    (by decide : (6 : Fin 7) = 0 ↔ False), (by decide : (6 : Fin 7) = 2 ↔ False),
    (by decide : (2 : Fin 7) = 0 ↔ False), ite_true, ite_false, sub_self]
  split_ifs <;> ring

/-! ## Part N: The funded signed exchange -/

section NumericsN

variable {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode)
include hk

lemma k_sq_y2 : (k : ℝ) ^ 2 * ypow k 2 = 1 / 1000000 := by
  have h := k_mul_yB hk
  rw [show (2 : ℕ) = 1 + 1 from rfl, ypow_add]
  calc (k : ℝ) ^ 2 * (ypow k 1 * ypow k 1) = ((k : ℝ) * ypow k 1) * ((k : ℝ) * ypow k 1) := by ring
    _ = 1 / 1000000 := by rw [h]; norm_num

lemma k_cube_y3 : (k : ℝ) ^ 3 * ypow k 3 = 1 / 1000000000 := by
  have h := k_mul_yB hk
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, ypow_add, ypow_add]
  calc (k : ℝ) ^ 3 * (ypow k 1 * ypow k 1 * ypow k 1) =
      ((k : ℝ) * ypow k 1) * ((k : ℝ) * ypow k 1) * ((k : ℝ) * ypow k 1) := by ring
    _ = 1 / 1000000000 := by rw [h]; norm_num

omit hk in
lemma e0_eq : mo.e0 k = mo.t_trig k * ypow k 83 := by
  unfold AuditMode.e0 AuditMode.t_trig; rw [← ypow_add]

lemma t_le_kinv : mo.t_trig k ≤ mo.Kinv k := by
  unfold AuditMode.t_trig AuditMode.Kinv; exact ypow_anti hk (by omega)

lemma t_pos : 0 < mo.t_trig k := ypow_pos hk _

lemma e0_pos : 0 < mo.e0 k := ypow_pos hk _

lemma fund_eh : 16 * (k : ℝ) ^ 2 * (20 * mo.e0 k) ≤ mo.t_trig k / 3 := by
  rw [e0_eq]
  have ht := (t_pos hk mo).le
  have h83 : ypow k 83 = ypow k 2 * ypow k 81 := by rw [← ypow_add]
  have h81 := ypow_le_one hk 81
  have h81p := (ypow_pos hk 81).le
  have hk2 := k_sq_y2 hk
  have : 16 * (k : ℝ) ^ 2 * (20 * (mo.t_trig k * ypow k 83)) =
      320 * ((k : ℝ) ^ 2 * ypow k 2) * ypow k 81 * mo.t_trig k := by rw [h83]; ring
  rw [this, hk2]
  nlinarith

lemma fund_afford {g : ℝ} (hg : g ≤ mo.Kinv k) :
    (k : ℝ) ^ 2 * (t0post mo k + 2 * mo.Kinv k + 2 * (20 * mo.e0 k) +
      g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := t0post_le_y82 hk mo
  have h2 := kinv_le_y82 hk mo
  have h3 : mo.e0 k ≤ ypow k 82 := by
    unfold AuditMode.e0; exact ypow_anti hk (by omega)
  have h82 : ypow k 82 = ypow k 2 * ypow k 80 := by rw [← ypow_add]
  have h80 := ypow_le_one hk 80
  have h80p := (ypow_pos hk 80).le
  have hk2 := k_sq_y2 hk
  have hsplit : (k : ℝ) ^ 2 * (t0post mo k + 2 * mo.Kinv k + 2 * (20 * mo.e0 k) +
      g / (10 * (k : ℝ) ^ 2)) =
      (k : ℝ) ^ 2 * (t0post mo k + 2 * mo.Kinv k + 40 * mo.e0 k) + g / 10 := by
    field_simp; ring
  rw [hsplit]
  have hA : t0post mo k + 2 * mo.Kinv k + 40 * mo.e0 k ≤ 55 * ypow k 82 := by linarith
  have hB : (k : ℝ) ^ 2 * (55 * ypow k 82) = 55 * ((k : ℝ) ^ 2 * ypow k 2) * ypow k 80 := by
    rw [h82]; ring
  have hC := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
  rw [hB, hk2] at hC
  have hy82 := ypow_le_one hk 82
  nlinarith

lemma fund_floor {g runRef poolRef : ℝ} (hg : mo.t_trig k / 3 ≤ g) (hpool : 0 < poolRef)
    (hρ : poolRef ≤ 2 * runRef) {n : ℕ} (hn : n ≤ 1) :
    (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k)
        (paymentRefTailFrac (g / (100 * (k : ℝ) ^ 2) / k) runRef poolRef) / (n + 2) := by
  rw [zpow19000_eq, gapThr_eq]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := t_pos hk mo
  have htau := tauParam_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have htau1 : tauParam k ≤ 1 := by rw [tauParam_eq_ypow]; exact ypow_le_one hk 12
  -- the tail fraction is at least `t / (12000 k^3)`
  have hs : mo.t_trig k / (12000 * (k : ℝ) ^ 3) ≤
      paymentRefTailFrac (g / (100 * (k : ℝ) ^ 2) / k) runRef poolRef := by
    unfold paymentRefTailFrac
    have hs1 : mo.t_trig k / (12000 * (k : ℝ) ^ 3) ≤ g / (100 * (k : ℝ) ^ 2) / k / 40 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : mo.t_trig k * (100 * (k : ℝ) ^ 2 * (k * 40)) =
          (mo.t_trig k / 3) * (12000 * (k : ℝ) ^ 3) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    have ht1 : mo.t_trig k ≤ 1 := ypow_le_one hk _
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
    have hs2 : mo.t_trig k / (12000 * (k : ℝ) ^ 3) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hs3 : mo.t_trig k / (12000 * (k : ℝ) ^ 3) ≤ runRef / poolRef / 2 := by
      have : (1 : ℝ) / 4 ≤ runRef / poolRef / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    exact le_min (le_min hs1 hs2) hs3
  have hread : tauParam k * (mo.t_trig k / (12000 * (k : ℝ) ^ 3)) / 10 ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac (g / (100 * (k : ℝ) ^ 2) / k) runRef poolRef) := by
    unfold paymentReadTol
    rw [min_eq_left htau1]
    have := mul_le_mul_of_nonneg_left hs htau.le
    linarith
  have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  have hn2 : (n : ℝ) + 2 ≤ 3 := by linarith
  have hlow : tauParam k * (mo.t_trig k / (12000 * (k : ℝ) ^ 3)) / 10 / 3 ≤
      paymentReadTol (tauParam k)
        (paymentRefTailFrac (g / (100 * (k : ℝ) ^ 2) / k) runRef poolRef) / (n + 2) := by
    calc tauParam k * (mo.t_trig k / (12000 * (k : ℝ) ^ 3)) / 10 / 3
        ≤ tauParam k * (mo.t_trig k / (12000 * (k : ℝ) ^ 3)) / 10 / (n + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hn2
      _ ≤ _ := div_le_div_of_nonneg_right hread (by positivity)
  refine le_trans ?_ hlow
  -- `y^19000 ≤ y^12 t / (360000 k^3)`
  rw [tauParam_eq_ypow]
  have hkc := k_cube_y3 hk
  have htt : mo.t_trig k = ypow k (mo.kExp + 83) := rfl
  have hbig : ypow k 19000 = ypow k 12 * ypow k (mo.kExp + 83) * ypow k 3 *
      ypow k (19000 - 12 - (mo.kExp + 83) - 3) := by
    rw [← ypow_add, ← ypow_add, ← ypow_add]; congr 1; have := mo.kExp_le; omega
  rw [hbig, ← htt]
  have hy1 := ypow_le_one hk (19000 - 12 - (mo.kExp + 83) - 3)
  have hyp := (ypow_pos hk (19000 - 12 - (mo.kExp + 83) - 3)).le
  have h12 := (ypow_pos hk 12).le
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have e : ypow k 12 * (mo.t_trig k / (12000 * (k : ℝ) ^ 3)) / 10 / 3 =
      ypow k 12 * mo.t_trig k / (360000 * (k : ℝ) ^ 3) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have e2 : ypow k 12 * mo.t_trig k * ypow k 3 * ypow k (19000 - 12 - (mo.kExp + 83) - 3) *
      (360000 * (k : ℝ) ^ 3) = ypow k 12 * mo.t_trig k *
        (360000 * ((k : ℝ) ^ 3 * ypow k 3)) * ypow k (19000 - 12 - (mo.kExp + 83) - 3) := by ring
  rw [e2, hkc]
  have hp : 0 ≤ ypow k 12 * mo.t_trig k := by positivity
  nlinarith

end NumericsN

namespace StoppedTwoLayouts

variable {k : ℕ} (inp : StoppedTwoLayouts k)

lemma postPiece_ne (a : Fin 2) (R : CakeSlot) {i : Px k} (h : i ≠ iAnc) :
    inp.postPiece a R i = inp.piece a i := by
  unfold postPiece; rw [Function.update_of_ne h]

lemma postPiece_anc (a : Fin 2) (R : CakeSlot) :
    inp.postPiece a R iAnc = slotMinus inp.anchorHost R := by
  unfold postPiece; rw [Function.update_self]

lemma exPiece_inl (a : Fin 2) (R Xs Ys : CakeSlot) (tb : Fin k × Fin 2) :
    inp.exPiece a R Xs Ys (.inl tb) = [inp.bk tb] := by
  unfold exPiece
  rw [Function.update_of_ne (by simp [iY]), Function.update_of_ne (by simp [iH2]),
    Function.update_of_ne (by simp [iX]), Function.update_of_ne (by simp [iH1]),
    inp.postPiece_ne a R (by simp [iAnc])]
  rfl

lemma exPiece_h1 (a : Fin 2) (R Xs Ys : CakeSlot) :
    inp.exPiece a R Xs Ys iH1 = slotMinus (inp.ex1 a) Xs := by
  unfold exPiece
  rw [Function.update_of_ne (Ne.symm iY_ne_iH1), Function.update_of_ne iH2_ne_iH1.symm,
    Function.update_of_ne iH1_ne_iX, Function.update_self]

lemma exPiece_x (a : Fin 2) (R Xs Ys : CakeSlot) : inp.exPiece a R Xs Ys iX = [Xs] := by
  unfold exPiece
  rw [Function.update_of_ne iY_ne_iX.symm, Function.update_of_ne iH2_ne_iX.symm,
    Function.update_self]

lemma exPiece_h2 (a : Fin 2) (R Xs Ys : CakeSlot) :
    inp.exPiece a R Xs Ys iH2 = slotMinus (inp.ex2 a) Ys := by
  unfold exPiece
  rw [Function.update_of_ne iH2_ne_iY, Function.update_self]

lemma exPiece_y (a : Fin 2) (R Xs Ys : CakeSlot) : inp.exPiece a R Xs Ys iY = [Ys] := by
  unfold exPiece; rw [Function.update_self]

lemma exPiece_low (a : Fin 2) (R Xs Ys : CakeSlot) (j : Fin 7) (hj : j.val < 3) :
    inp.exPiece a R Xs Ys (.inr j) = inp.postPiece a R (.inr j) := by
  have h3 : (Sum.inr j : Px k) ≠ iH1 := inr_ne (fun h => by rw [h] at hj; simp at hj)
  have h4 : (Sum.inr j : Px k) ≠ iX := inr_ne (fun h => by rw [h] at hj; simp at hj)
  have h5 : (Sum.inr j : Px k) ≠ iH2 := inr_ne (fun h => by rw [h] at hj; simp at hj)
  have h6 : (Sum.inr j : Px k) ≠ iY := inr_ne (fun h => by rw [h] at hj; simp at hj)
  unfold exPiece
  rw [Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4,
    Function.update_of_ne h3]

lemma whole_ex1 (a : Fin 2) : inp.ex1 a ∈ inp.wholeSlots := by
  fin_cases a <;> simp [wholeSlots]

lemma whole_ex2 (a : Fin 2) : inp.ex2 a ∈ inp.wholeSlots := by
  fin_cases a <;> simp [wholeSlots]

lemma whole_anchor : inp.anchorHost ∈ inp.wholeSlots := by simp [wholeSlots]

lemma whole_shell (a : Fin 2) : inp.shell a ∈ inp.wholeSlots := by
  fin_cases a <;> simp [wholeSlots]

end StoppedTwoLayouts

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma ex_pv (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {Xs Ys : CakeSlot}
    (hX : Xs.toSet ⊆ (inp.ex1 ret).toSet) (hY : Ys.toSet ⊆ (inp.ex2 ret).toSet) :
    PiecesValid (inp.outside \ R.toSet) (inp.postBase ret G') (inp.exPiece ret R Xs Ys) := by
  have h0 := hv.post_pv ret hR hG'
  have hx0 : inp.postPiece ret R iX = [] := inp.postPiece_ne ret R iX_ne_iAnc
  have hh1 : inp.postPiece ret R iH1 = [inp.ex1 ret] := inp.postPiece_ne ret R iH1_ne_iAnc
  have h1 := pv_split h0 iH1 iX iH1_ne_iX hx0 (slotMinus (inp.ex1 ret) Xs) [Xs]
    (slotsDisjoint_slotMinus _ _) (slotsDisjoint_singleton _)
    (by rw [slotListSet_slotMinus, slotListSet_singleton]; exact Set.disjoint_sdiff_left)
    (by rw [slotListSet_slotMinus, slotListSet_singleton, hh1, slotListSet_singleton,
          Set.sdiff_union_of_subset hX])
  have hy0 : Function.update (Function.update (inp.postPiece ret R) iH1
      (slotMinus (inp.ex1 ret) Xs)) iX [Xs] iY = [] := by
    rw [Function.update_of_ne iY_ne_iX, Function.update_of_ne iY_ne_iH1]
    exact inp.postPiece_ne ret R iY_ne_iAnc
  have hh2 : Function.update (Function.update (inp.postPiece ret R) iH1
      (slotMinus (inp.ex1 ret) Xs)) iX [Xs] iH2 = [inp.ex2 ret] := by
    rw [Function.update_of_ne iH2_ne_iX, Function.update_of_ne iH2_ne_iH1]
    exact inp.postPiece_ne ret R iH2_ne_iAnc
  exact pv_split h1 iH2 iY iH2_ne_iY hy0 (slotMinus (inp.ex2 ret) Ys) [Ys]
    (slotsDisjoint_slotMinus _ _) (slotsDisjoint_singleton _)
    (by rw [slotListSet_slotMinus, slotListSet_singleton]; exact Set.disjoint_sdiff_left)
    (by rw [slotListSet_slotMinus, slotListSet_singleton, hh2, slotListSet_singleton,
          Set.sdiff_union_of_subset hY])

lemma val_exHold_own0 (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {Xs Ys : CakeSlot}
    (hX : Xs.toSet ⊆ (inp.ex1 ret).toSet) (hY : Ys.toSet ⊆ (inp.ex2 ret).toSet)
    (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (inp.exHold ret R G' Xs Ys inp.own0 t)) =
      v.val (slotListSet (inp.postHold ret R G' t)) := by
  unfold StoppedTwoLayouts.exHold StoppedTwoLayouts.postHold
  rw [val_ownedHold_change (hv.post_pv ret hR hG') (hv.ex_pv ret hR hG' hX hY) inp.own0 inp.own0 v t]
  have hz : ∑ i, ((if inp.own0 i = t then v.val (slotListSet (inp.exPiece ret R Xs Ys i)) else 0) -
      (if inp.own0 i = t then v.val (slotListSet (inp.postPiece ret R i)) else 0)) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_seven]
    have hinl : ∀ tb, inp.exPiece ret R Xs Ys (.inl tb) = inp.postPiece ret R (.inl tb) := by
      intro tb; rw [inp.exPiece_inl, inp.postPiece_ne ret R (by simp [iAnc])]; rfl
    simp only [hinl, sub_self, Finset.sum_const_zero, zero_add]
    rw [inp.exPiece_low ret R Xs Ys 0 (by decide), inp.exPiece_low ret R Xs Ys 1 (by decide),
      inp.exPiece_low ret R Xs Ys 2 (by decide)]
    have e3 := inp.exPiece_h1 ret R Xs Ys
    have e4 := inp.exPiece_x ret R Xs Ys
    have e5 := inp.exPiece_h2 ret R Xs Ys
    have e6 := inp.exPiece_y ret R Xs Ys
    have p3 := inp.postPiece_ne ret R (i := iH1) iH1_ne_iAnc
    have p4 := inp.postPiece_ne ret R (i := iX) iX_ne_iAnc
    have p5 := inp.postPiece_ne ret R (i := iH2) iH2_ne_iAnc
    have p6 := inp.postPiece_ne ret R (i := iY) iY_ne_iAnc
    simp only [iH1, iX, iH2, iY] at e3 e4 e5 e6 p3 p4 p5 p6
    rw [e3, e4, e5, e6, p3, p4, p5, p6]
    have q3 : inp.piece ret (Sum.inr 3) = [inp.ex1 ret] := rfl
    have q4 : inp.piece ret (Sum.inr 4) = [] := rfl
    have q5 : inp.piece ret (Sum.inr 5) = [inp.ex2 ret] := rfl
    have q6 : inp.piece ret (Sum.inr 6) = [] := rfl
    rw [q3, q4, q5, q6]
    have o : ∀ j : Fin 7, inp.own0 (.inr j) = inp.d := fun _ => rfl
    simp only [o, sub_self, slotListSet_singleton, slotListSet_nil, v.val_empty]
    rw [val_slotMinus v hX, val_slotMinus v hY]
    split_ifs <;> ring
  rw [hz, add_zero]

end StoppedTwoLayouts.Valid

lemma ind_eq_mul {k : ℕ} {a b : ℝ} {d j t : Fin k} (h : (t = d ∨ t = j) → a = b) :
    a * ((if d = t then 1 else 0) - (if j = t then 1 else 0)) =
      b * ((if d = t then 1 else 0) - (if j = t then 1 else 0)) := by
  by_cases h1 : t = d
  · rw [h (Or.inl h1)]
  · by_cases h2 : t = j
    · rw [h (Or.inr h2)]
    · simp [Ne.symm h1, Ne.symm h2]

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma val_exHold_exOwn (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {Xs Ys : CakeSlot}
    (hX : Xs.toSet ⊆ (inp.ex1 ret).toSet) (hY : Ys.toSet ⊆ (inp.ex2 ret).toSet)
    {j l : Fin k} (hjl : j ≠ l) (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (inp.exHold ret R G' Xs Ys (inp.exOwn j l) t)) =
      v.val (slotListSet (inp.exHold ret R G' Xs Ys inp.own0 t)) +
      (v.val (inp.bk (j, 0)).toSet * ((if inp.d = t then 1 else 0) - (if j = t then 1 else 0)) +
      v.val (inp.bk (l, 0)).toSet * ((if inp.d = t then 1 else 0) - (if l = t then 1 else 0)) +
      (v.val (inp.ex1 ret).toSet - v.val Xs.toSet) *
        ((if j = t then 1 else 0) - (if inp.d = t then 1 else 0)) +
      v.val Xs.toSet * ((if l = t then 1 else 0) - (if inp.d = t then 1 else 0)) +
      (v.val (inp.ex2 ret).toSet - v.val Ys.toSet) *
        ((if l = t then 1 else 0) - (if inp.d = t then 1 else 0)) +
      v.val Ys.toSet * ((if j = t then 1 else 0) - (if inp.d = t then 1 else 0))) := by
  have hpv := hv.ex_pv ret hR hG' hX hY
  unfold StoppedTwoLayouts.exHold
  rw [val_ownedHold_change hpv hpv inp.own0 (inp.exOwn j l) v t]
  have h := exOwn_sum inp.d j l hjl (fun i => v.val (slotListSet (inp.exPiece ret R Xs Ys i))) t
    inp.own0 (fun _ => rfl) (fun _ => rfl) (inp.exOwn j l) (fun _ => rfl) (fun _ => rfl)
  beta_reduce at h
  rw [h, inp.exPiece_inl, inp.exPiece_inl, inp.exPiece_h1, inp.exPiece_x, inp.exPiece_h2,
    inp.exPiece_y, val_slotMinus v hX, val_slotMinus v hY]
  simp only [slotListSet_singleton]

lemma poolOrd_cons (inp : StoppedTwoLayouts k) (R : CakeSlot) (cr rr : ℝ) :
    (inp.poolOrd R cr rr).headD R :: (inp.poolOrd R cr rr).tail = inp.poolOrd R cr rr := by
  unfold StoppedTwoLayouts.poolOrd
  split_ifs
  · rfl
  · cases h : inp.R_res with
    | nil => rfl
    | cons S L => rfl

lemma poolOrd_set (inp : StoppedTwoLayouts k) (R : CakeSlot) (cr rr : ℝ) :
    slotListSet (inp.poolOrd R cr rr) = slotListSet (inp.R_res ++ [R]) := by
  unfold StoppedTwoLayouts.poolOrd
  split_ifs
  · rw [slotListSet_cons, slotListSet_append, slotListSet_singleton, Set.union_comm]
  · rfl

lemma poolOrd_disj (hv : inp.Valid W B G table) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) (cr rr : ℝ) : SlotsDisjoint (inp.poolOrd R cr rr) := by
  unfold StoppedTwoLayouts.poolOrd
  split_ifs
  · exact slotsDisjoint_cons hv.res_disj (hv.anchor_part_disj_res hR).symm
  · exact hv.pool_disj hR

lemma poolOrd_tail_len (hv : inp.Valid W B G table) (R : CakeSlot) (cr rr : ℝ) :
    (inp.poolOrd R cr rr).tail.length ≤ 1 := by
  unfold StoppedTwoLayouts.poolOrd
  rcases hv.hres with h | h <;> split_ifs <;> simp [h]

lemma poolOrd_ref (hv : inp.Valid W B G table) (R : CakeSlot) (v : CakeValuation)
    (hrr : 0 ≤ v.val R.toSet) :
    v.val ((inp.poolOrd R (v.val (slotListSet inp.R_res)) (v.val R.toSet)).headD R).toSet =
      max (v.val (slotListSet inp.R_res)) (v.val R.toSet) := by
  unfold StoppedTwoLayouts.poolOrd
  split_ifs with h
  · simp only [List.headD_cons]; exact (max_eq_right h.le).symm
  · push Not at h
    rcases hv.hres with hr | hr
    · rw [hr] at h ⊢
      simp only [List.cons_append, List.nil_append, List.headD_cons]
      rw [slotListSet_singleton] at h ⊢
      exact (max_eq_left h).symm
    · rw [hr] at h ⊢
      simp only [List.nil_append, List.headD_cons]
      rw [slotListSet_nil, v.val_empty] at h
      rw [slotListSet_nil, v.val_empty]
      have : v.val R.toSet = 0 := le_antisymm h hrr
      rw [this, max_self]

end StoppedTwoLayouts.Valid

lemma exDelta_eq {k : ℕ} (d j l t : Fin k) (hjl : j ≠ l) (h1 x h2 y bj bl : ℝ) :
    (if t = j then h1 + y - bj else 0) + (if t = l then h2 + x - bl else 0) +
        (if t = d then bj + bl - h1 - x - h2 - y else 0) =
      bj * ((if d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bl * ((if d = t then 1 else 0) - (if l = t then 1 else 0)) +
      h1 * ((if j = t then 1 else 0) - (if d = t then 1 else 0)) +
      x * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
      h2 * ((if l = t then 1 else 0) - (if d = t then 1 else 0)) +
      y * ((if j = t then 1 else 0) - (if d = t then 1 else 0)) := by
  rcases eq_or_ne t j with rfl | htj
  · have htl : t ≠ l := hjl
    rcases eq_or_ne t d with rfl | htd
    · simp only [htl, Ne.symm htl, ite_true, ite_false]; ring
    · simp only [htl, Ne.symm htl, htd, Ne.symm htd, ite_true, ite_false]; ring
  · rcases eq_or_ne t l with rfl | htl
    · rcases eq_or_ne t d with rfl | htd
      · simp only [htj, Ne.symm htj, ite_true, ite_false]; ring
      · simp only [htj, Ne.symm htj, htd, Ne.symm htd, ite_true, ite_false]; ring
    · rcases eq_or_ne t d with rfl | htd
      · simp only [htj, Ne.symm htj, htl, Ne.symm htl, ite_true, ite_false]; ring
      · simp only [htj, Ne.symm htj, htl, Ne.symm htl, htd, Ne.symm htd, ite_false]; ring

lemma exErr_bound {k : ℕ} (d j l t : Fin k) (hjl : j ≠ l) (x y bj bl e1 e2 Bv c : ℝ)
    (hB : 0 < Bv) (hA1 : (t = j ∨ t = d) → |e1 - bj| ≤ c)
    (hA2 : (t = l ∨ t = d) → |e2 - bl| ≤ c) (hc : 0 ≤ c) :
    |((if t = j then (e1 - x) + y - bj else 0) + (if t = l then (e2 - y) + x - bl else 0) +
        (if t = d then bj + bl - (e1 - x) - x - (e2 - y) - y else 0)) / Bv -
      ((if t = j then (y - x) / Bv else 0) - (if t = l then (y - x) / Bv else 0))| ≤
      4 * c / Bv := by
  have key : ∀ z : ℝ, |z| ≤ 4 * c → |z / Bv| ≤ 4 * c / Bv := by
    intro z hz; rw [abs_div, abs_of_pos hB]; exact div_le_div_of_nonneg_right hz hB.le
  rcases eq_or_ne t j with rfl | htj
  · have htl : t ≠ l := hjl
    have h1 := hA1 (Or.inl rfl)
    rcases eq_or_ne t d with rfl | htd
    · have h2 := hA2 (Or.inr rfl)
      simp only [htl, ite_true, ite_false]
      have e : ((e1 - x) + y - bj + 0 + (bj + bl - (e1 - x) - x - (e2 - y) - y)) / Bv -
          ((y - x) / Bv - 0) = (-(e2 - bl)) / Bv := by field_simp; ring
      rw [e]; refine key _ ?_; rw [abs_neg]; linarith
    · simp only [htl, htd, ite_true, ite_false]
      have e : ((e1 - x) + y - bj + 0 + 0) / Bv - ((y - x) / Bv - 0) = (e1 - bj) / Bv := by
        field_simp; ring
      rw [e]; exact key _ (by linarith)
  · rcases eq_or_ne t l with rfl | htl
    · have h2 := hA2 (Or.inl rfl)
      rcases eq_or_ne t d with rfl | htd
      · have h1 := hA1 (Or.inr rfl)
        simp only [htj, ite_true, ite_false]
        have e : (0 + ((e2 - y) + x - bl) + (bj + bl - (e1 - x) - x - (e2 - y) - y)) / Bv -
            (0 - (y - x) / Bv) = (-(e1 - bj)) / Bv := by field_simp; ring
        rw [e]; refine key _ ?_; rw [abs_neg]; linarith
      · simp only [htj, htd, ite_true, ite_false]
        have e : (0 + ((e2 - y) + x - bl) + 0) / Bv - (0 - (y - x) / Bv) = (e2 - bl) / Bv := by
          field_simp; ring
        rw [e]; exact key _ (by linarith)
    · rcases eq_or_ne t d with rfl | htd
      · have h1 := hA1 (Or.inr rfl)
        have h2 := hA2 (Or.inr rfl)
        simp only [htj, htl, ite_true, ite_false]
        have e : (0 + 0 + (bj + bl - (e1 - x) - x - (e2 - y) - y)) / Bv - (0 - 0) =
            (-((e1 - bj) + (e2 - bl))) / Bv := by field_simp; ring
        rw [e]; refine key _ ?_; rw [abs_neg]
        exact (abs_add_le _ _).trans (by linarith)
      · simp only [htj, htl, htd, ite_false]
        simp only [add_zero, zero_div, sub_self, abs_zero]; positivity

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma cover_sdiff (hv : inp.Valid W B G table) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) :
    (inp.outside \ R.toSet) ∪ slotListSet (inp.R_res ++ [R]) = Set.Ioc 0 1 := by
  have hRout : R.toSet ⊆ inp.outside := hR.trans hv.anchor_sub
  rw [slotListSet_append, slotListSet_singleton, ← inp.outside_union]
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (⟨hx, -⟩ | hx | hx)
    · exact Or.inl hx
    · exact Or.inr hx
    · exact Or.inl (hRout hx)
  · rintro (hx | hx)
    · by_cases hxR : x ∈ R.toSet
      · exact Or.inr (Or.inr hxR)
      · exact Or.inl ⟨hx, hxR⟩
    · exact Or.inr (Or.inl hx)

lemma disj_sdiff (inp : StoppedTwoLayouts k) (R : CakeSlot) :
    Disjoint (inp.outside \ R.toSet) (slotListSet (inp.R_res ++ [R])) := by
  rw [slotListSet_append, slotListSet_singleton]
  refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
  · exact inp.outside_disj.mono_left Set.sdiff_subset
  · exact Set.disjoint_sdiff_left

/-- **The funded exchange satisfies its contract.** The pool `C ⊔ R` has the signal of the
attainer's pair, whose range is at least `t / 3` by (F.2) and the funding test, and the Section C.3
installation errs by at most `20 e₀` in pool units. -/
theorem fundInput_on (hv : inp.Valid W B G table) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {ptbl : Fin k → Fin k → ℝ}
    (hret : Retained W G table (inp.postHold ret R G') ptbl (inp.M ret) (inp.R_res ++ [R])
      (t0post inp.mode k))
    {u w : Fin k} (hsrc : ret = oth (inp.src u))
    {cv rv xv yv e1v e2v : Fin k → ℝ} {bkv : Fin k → Fin k → ℝ}
    (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res)) (hrv : ∀ i, rv i = (W i).val R.toSet)
    (hxv : ∀ i, xv i = (W i).val (inp.X u).toSet) (hyv : ∀ i, yv i = (W i).val (inp.Y u).toSet)
    (he1v : ∀ i, e1v i = (W i).val (inp.ex1 ret).toSet)
    (he2v : ∀ i, e2v i = (W i).val (inp.ex2 ret).toSet)
    (hbkv : ∀ i t, ((i, t) ∈ G.edges ∨ (i, inp.d) ∈ G.edges) →
      bkv i t = (W i).val (inp.bk (t, 0)).toSet)
    (hpos : ∀ i, 0 < cv i + rv i) (hrw : 0 < rv w)
    (hext : ∀ i, |yv i - xv i| ≤ inp.mode.Kinv k * rv i)
    (hatt : inp.mode.Kinv k * rv w ≤ 2 * |yv w - xv w|)
    (hfund : inp.mode.t_trig k * cv w ≤ |yv w - xv w|) :
    FundedOn W (Set.Ioc 0 1) (inp.outside \ R.toSet) (t0post inp.mode k) (inp.mode.Kinv k)
        (20 * inp.mode.e0 k) (fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl) ∧
      (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
        (fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl).readTol
          ((fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl).ζ / k) /
          ((fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl).otherSlots.length + 2) ∧
      1 + 2 * ((fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl).otherSlots.length
        + 1) ≤ (1000 * (k + 2)) ^ 10 := by
  have hk := inp.hk1
  have hX : (inp.X u).toSet ⊆ (inp.ex1 ret).toSet := by rw [hsrc]; exact hv.pairX u
  have hY : (inp.Y u).toSet ⊆ (inp.ex2 ret).toSet := by rw [hsrc]; exact hv.pairY u
  have hpv := hv.ex_pv ret hR hG' hX hY
  have hcv0 : ∀ i, 0 ≤ cv i := fun i => by rw [hcv]; exact (W i).val_nonneg _
  have hrv0 : ∀ i, 0 ≤ rv i := fun i => by rw [hrv]; exact (W i).val_nonneg _
  set r := inp.rRef
  set P := inp.poolOrd R (cv r) (rv r) with hP
  have hPcons : P.headD R :: P.tail = P := poolOrd_cons inp R _ _
  have hPset : slotListSet P = slotListSet (inp.R_res ++ [R]) := poolOrd_set inp R _ _
  have hPlen : P.tail.length ≤ 1 := poolOrd_tail_len hv R _ _
  have hyr : yv r - xv r = 0 := by rw [hxv, hyv, hv.pairRef u]; ring
  set Δ := fun i => yv i - xv i with hΔ
  have hKpos := kinv_pos hk inp.mode
  have htpos := t_pos hk inp.mode
  have hΔw : 0 < |yv w - xv w| := by
    have := mul_pos hKpos hrw; linarith
  -- the signal is at least `t / 3` in pool units
  have hg : inp.mode.t_trig k / 3 ≤ |(yv w - xv w) / (cv w + rv w)| := by
    rw [abs_div, abs_of_pos (hpos w), le_div_iff₀ (hpos w)]
    have htk := t_le_kinv hk inp.mode
    have h1 : inp.mode.t_trig k * rv w ≤ inp.mode.Kinv k * rv w :=
      mul_le_mul_of_nonneg_right htk (hrv0 w)
    nlinarith
  have hyle : ∀ a, |(yv a - xv a) / (cv a + rv a)| ≤ inp.mode.Kinv k := by
    intro a
    rw [abs_div, abs_of_pos (hpos a), div_le_iff₀ (hpos a)]
    have := hext a
    have := hcv0 a
    nlinarith
  refine ⟨⟨hv.hk2, ?_, ?_, hpos, ?_, ?_, ?_, ?_, ?_, hv.M_perf ret, t0post_nonneg hk _,
    t0post_le hk _, ?_, ?_, ?_, fun a => hyle a, ?_, ?_, by have := e0_pos hk inp.mode; positivity,
    ?_, ?_⟩, ?_, ?_⟩
  · -- the pool is pairwise disjoint
    show SlotsDisjoint (P.headD R :: P.tail)
    rw [hPcons]; exact poolOrd_disj hv hR _ _
  · intro a
    show cv a + rv a = (W a).val (slotListSet (P.headD R :: P.tail))
    rw [hPcons, hPset, hv.val_pool hR, hcv, hrv]
  · show max (cv r) (rv r) = (W r).val (P.headD R).toSet
    rw [hP, hcv, hrv]
    exact (poolOrd_ref hv R (W r) ((W r).val_nonneg _)).symm
  · show 0 < max (cv r) (rv r)
    have := hpos r
    have := le_max_left (cv r) (rv r)
    have := le_max_right (cv r) (rv r)
    linarith
  · show Disjoint (inp.outside \ R.toSet) (slotListSet (P.headD R :: P.tail))
    rw [hPcons, hPset]; exact disj_sdiff inp R
  · show (inp.outside \ R.toSet) ∪ slotListSet (P.headD R :: P.tail) = Set.Ioc 0 1
    rw [hPcons, hPset]; exact hv.cover_sdiff hR
  · -- the saved layout
    refine ⟨fun t => ownedHold_disj hpv _ t, ownedHold_cross hpv _, ownedHold_cover hpv _,
      fun a t hat => ?_⟩
    show ptbl a t = (W (id a)).val (slotListSet (inp.exHold ret R G' (inp.X u) (inp.Y u) inp.own0 t))
    rw [hret.htbl a t hat, hv.val_exHold_own0 ret hR hG' hX hY]; rfl
  · -- its shortfall
    intro a
    show G.rowShortfall (fun a' t => table a' t + ptbl a' t) (inp.M ret) a ≤
      t0post inp.mode k * (cv a + rv a)
    rw [rowShortfall_congr_edges (inp.M ret) a
      (A' := fun i t => table i t + (W i).val (slotListSet (inp.postHold ret R G' t)))
      (fun l hl => by rw [hret.htbl a l hl]) (hv.M_perf ret a)]
    have := hret.hshort a
    rwa [hv.val_pool hR, ← hcv, ← hrv] at this
  · show 0 < |(yv w - xv w) / (cv w + rv w)|
    linarith [hg]
  · -- the range of the signal
    show ∃ i₁ i₂, |(yv w - xv w) / (cv w + rv w)| ≤
      (yv i₂ - xv i₂) / (cv i₂ + rv i₂) - (yv i₁ - xv i₁) / (cv i₁ + rv i₁)
    rcases le_or_gt 0 ((yv w - xv w) / (cv w + rv w)) with h | h
    · exact ⟨r, w, by rw [abs_of_nonneg h, hyr, zero_div, sub_zero]⟩
    · exact ⟨w, r, by rw [abs_of_neg h, hyr, zero_div, zero_sub]⟩
  · -- the installed layouts
    intro j l hjl
    refine ⟨fun t => ownedHold_disj hpv _ t, ownedHold_cross hpv _, ownedHold_cover hpv _,
      fun a t hat => ?_⟩
    show ptbl a t + exDelta inp.d j l (fun i => e1v i - xv i) xv (fun i => e2v i - yv i) yv bkv a t =
      (W (id a)).val (slotListSet (inp.exHold ret R G' (inp.X u) (inp.Y u) (inp.exOwn j l) t))
    simp only [id]
    rw [hv.val_exHold_exOwn ret hR hG' hX hY hjl, hv.val_exHold_own0 ret hR hG' hX hY,
      ← hret.htbl a t hat]
    have hbj : bkv a j * ((if inp.d = t then 1 else 0) - (if j = t then 1 else 0)) =
        (W a).val (inp.bk (j, 0)).toSet * ((if inp.d = t then 1 else 0) - (if j = t then 1 else 0)) :=
      ind_eq_mul fun h => hbkv a j (by rcases h with rfl | rfl; exacts [Or.inr hat, Or.inl hat])
    have hbl : bkv a l * ((if inp.d = t then 1 else 0) - (if l = t then 1 else 0)) =
        (W a).val (inp.bk (l, 0)).toSet * ((if inp.d = t then 1 else 0) - (if l = t then 1 else 0)) :=
      ind_eq_mul fun h => hbkv a l (by rcases h with rfl | rfl; exacts [Or.inr hat, Or.inl hat])
    rw [← hbj, ← hbl, ← he1v, ← he2v, ← hxv, ← hyv]
    unfold exDelta
    beta_reduce
    congr 1
    exact exDelta_eq inp.d j l t hjl _ _ _ _ _ _
  · -- the installation error
    intro j l hjl a t hat
    show |((ptbl a t + exDelta inp.d j l (fun i => e1v i - xv i) xv (fun i => e2v i - yv i) yv bkv a t)
        - ptbl a t) / (cv a + rv a) -
      ((if t = j then (yv a - xv a) / (cv a + rv a) else 0) -
        (if t = l then (yv a - xv a) / (cv a + rv a) else 0))| ≤ 20 * inp.mode.e0 k
    have hc := hcv0 a
    have hBa := hpos a
    have hint : ∀ t', ((a, t') ∈ G.edges ∨ (a, inp.d) ∈ G.edges) → ∀ S ∈ inp.wholeSlots,
        |bkv a t' - (W a).val S.toSet| ≤ 5 * inp.mode.e0 k * cv a := by
      intro t' ht' S hS
      rw [hbkv a t' ht', hcv]; exact hv.inter t' 0 a ht' S hS
    have hA1j : (t = j ∨ t = inp.d) → |e1v a - bkv a j| ≤ 5 * inp.mode.e0 k * cv a := by
      intro h
      rw [abs_sub_comm, he1v]
      refine hint j ?_ _ (inp.whole_ex1 ret)
      rcases h with rfl | rfl; exacts [Or.inl hat, Or.inr hat]
    have hA2l : (t = l ∨ t = inp.d) → |e2v a - bkv a l| ≤ 5 * inp.mode.e0 k * cv a := by
      intro h
      rw [abs_sub_comm, he2v]
      refine hint l ?_ _ (inp.whole_ex2 ret)
      rcases h with rfl | rfl; exacts [Or.inl hat, Or.inr hat]
    have he0 := (e0_pos hk inp.mode).le
    rw [add_sub_cancel_left]
    unfold exDelta
    beta_reduce
    refine (exErr_bound inp.d j l t hjl (xv a) (yv a) (bkv a j) (bkv a l) (e1v a) (e2v a)
      (cv a + rv a) (5 * inp.mode.e0 k * cv a) hBa hA1j hA2l (by positivity)).trans ?_
    rw [div_le_iff₀ hBa]
    have := hrv0 a
    nlinarith
  · -- the signal pays for the installation
    have h1 := fund_eh hk inp.mode
    show 16 * (k : ℝ) ^ 2 * (20 * inp.mode.e0 k) ≤ |(yv w - xv w) / (cv w + rv w)|
    linarith
  · exact fund_afford hk inp.mode (hyle w)
  · show (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac
        (|(yv w - xv w) / (cv w + rv w)| / (100 * (k : ℝ) ^ 2) / k) (max (cv r) (rv r))
        (cv r + rv r)) / (P.tail.length + 2)
    refine fund_floor hk inp.mode hg (hpos r) ?_ hPlen
    have := le_max_left (cv r) (rv r)
    have := le_max_right (cv r) (rv r)
    linarith
  · show 1 + 2 * (P.tail.length + 1) ≤ (1000 * (k + 2)) ^ 10
    exact len_le_big (by omega)

end StoppedTwoLayouts.Valid

/-! ## Part O: Lemma A.2 after a failed rebalancing -/

/-- **The algebra of Lemma A.2 with null rows.** The refund rates are the least crop shares over
the positive rows. -/
theorem twoCropPos {k : ℕ} (Rv Qv cv : Fin k → ℝ) (hR : ∀ i, 0 ≤ Rv i) (hQ : ∀ i, 0 ≤ Qv i)
    (hc : ∀ i, 0 ≤ cv i) {wt θ : ℝ} (hwt : 0 < wt) (hwt1 : wt ≤ 1) {u v : Fin k}
    (hu : Qv u = wt * Rv u) (hupos : 0 < Rv u)
    (hv : θ * (cv v + Rv v + Qv v) < |Qv v - wt * Rv v|) (dflt : Fin k) :
    let Dd := fun i => cv i + Rv i + Qv i
    let P := Finset.univ.filter fun i => 0 < Dd i
    let ix := argminOn P (fun i => Rv i / Dd i) dflt
    let iy := argminOn P (fun i => Qv i / Dd i) dflt
    let x := Rv ix / Dd ix
    let y := Qv iy / Dd iy
    (∀ i, x * Dd i ≤ Rv i) ∧ (∀ i, y * Dd i ≤ Qv i) ∧ 0 ≤ x ∧ 0 ≤ y ∧
      θ / 2 ≤ 1 - x - y ∧
      ((θ / 2 ≤ |Rv v / Dd v - Rv u / Dd u|) ∨ (θ / 2 ≤ |Qv v / Dd v - Qv u / Dd u|)) ∧
      0 < Dd ix ∧ 0 < Dd iy ∧ 0 < Dd u ∧ 0 < Dd v := by
  intro Dd P ix iy x y
  have hD : ∀ i, 0 ≤ Dd i := fun i => by simp only [Dd]; linarith [hR i, hQ i, hc i]
  have hDu : 0 < Dd u := by simp only [Dd]; linarith [hc u, hQ u]
  have hDv : 0 < Dd v := by
    rcases (hD v).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : cv v = 0 ∧ Rv v = 0 ∧ Qv v = 0 := by
        simp only [Dd] at h; refine ⟨?_, ?_, ?_⟩ <;> linarith [hR v, hQ v, hc v]
      rw [h0.1, h0.2.1, h0.2.2] at hv; simp at hv
  have hPne : P.Nonempty := ⟨u, by simp [P, hDu]⟩
  obtain ⟨hixP, hixmin⟩ := argminOn_spec (fun i => Rv i / Dd i) dflt hPne
  obtain ⟨hiyP, hiymin⟩ := argminOn_spec (fun i => Qv i / Dd i) dflt hPne
  have hix : 0 < Dd ix := (Finset.mem_filter.mp hixP).2
  have hiy : 0 < Dd iy := (Finset.mem_filter.mp hiyP).2
  have hmemP : ∀ i, 0 < Dd i → i ∈ P := fun i h => by simp [P, h]
  have hxle : ∀ i, 0 < Dd i → x ≤ Rv i / Dd i := fun i h => hixmin i (hmemP i h)
  have hyle : ∀ i, 0 < Dd i → y ≤ Qv i / Dd i := fun i h => hiymin i (hmemP i h)
  have hx0 : 0 ≤ x := div_nonneg (hR ix) hix.le
  have hy0 : 0 ≤ y := div_nonneg (hQ iy) hiy.le
  have hxD : ∀ i, x * Dd i ≤ Rv i := by
    intro i
    rcases (hD i).lt_or_eq with h | h
    · have := hxle i h; rwa [le_div_iff₀ h] at this
    · rw [← h, mul_zero]; exact hR i
  have hyD : ∀ i, y * Dd i ≤ Qv i := by
    intro i
    rcases (hD i).lt_or_eq with h | h
    · have := hyle i h; rwa [le_div_iff₀ h] at this
    · rw [← h, mul_zero]; exact hQ i
  -- shares at `u` and `v`
  set xu := Rv u / Dd u
  set xv := Rv v / Dd v
  set yu := Qv u / Dd u
  set yv := Qv v / Dd v
  have hyu : yu = wt * xu := by simp only [yu, xu]; rw [hu]; ring
  have hsep : θ < |yv - wt * xv| := by
    have : yv - wt * xv = (Qv v - wt * Rv v) / Dd v := by simp only [yv, xv]; field_simp
    rw [this, abs_div, abs_of_pos hDv, lt_div_iff₀ hDv]
    exact hv
  have hrange : θ / 2 ≤ |xv - xu| ∨ θ / 2 ≤ |yv - yu| := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have : |yv - wt * xv| ≤ |yv - yu| + wt * |xv - xu| := by
      have e : yv - wt * xv = (yv - yu) - wt * (xv - xu) := by rw [hyu]; ring
      rw [e]
      calc |(yv - yu) - wt * (xv - xu)| ≤ |yv - yu| + |wt * (xv - xu)| := abs_sub _ _
        _ = |yv - yu| + wt * |xv - xu| := by rw [abs_mul, abs_of_pos hwt]
    have : wt * |xv - xu| ≤ |xv - xu| := by
      have := abs_nonneg (xv - xu)
      nlinarith
    linarith
  have hsum_le : ∀ i, 0 < Dd i → Rv i / Dd i + Qv i / Dd i ≤ 1 := fun i h => by
    rw [← add_div, div_le_one h]; simp only [Dd]; linarith [hc i]
  have hΔx : ∀ i j, 0 < Dd i → 0 < Dd j → Rv i / Dd i - Rv j / Dd j ≤ 1 - x - y := by
    intro i j hi hj
    have h1 := hxle j hj
    have h2 := hyle i hi
    have h3 := hsum_le i hi
    linarith
  have hΔy : ∀ i j, 0 < Dd i → 0 < Dd j → Qv i / Dd i - Qv j / Dd j ≤ 1 - x - y := by
    intro i j hi hj
    have h1 := hyle j hj
    have h2 := hxle i hi
    have h3 := hsum_le i hi
    linarith
  refine ⟨hxD, hyD, hx0, hy0, ?_, hrange, hix, hiy, hDu, hDv⟩
  rcases hrange with h | h
  · rcases le_abs'.mp h with h' | h'
    · linarith [hΔx u v hDu hDv]
    · linarith [hΔx v u hDv hDu]
  · rcases le_abs'.mp h with h' | h'
    · linarith [hΔy u v hDu hDv]
    · linarith [hΔy v u hDv hDu]

/-- A null division on an account with constant refund rates. -/
theorem refundedNull_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (ρ : Fin k → ℝ) (w_star : ℝ)
    (hpre : ∀ b, SlotsDisjoint (preGrants b)) (hrem : SlotsDisjoint rem)
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem))
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet)
    (hremVals : ∀ a, remVals a = rem.map (fun s => (V (rd a)).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G.edges →
      preScores a b = scores a b + (V (rd a)).val (slotListSet (preGrants b)))
    (hρ : ∀ b, 0 ≤ ρ b)
    (hw_lo : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star) (hw : w_star ≤ 1 - ∑ b : Fin k, ρ b)
    (hcard : (Finset.univ.filter fun b : Fin k => ρ b ≠ 0).card ≤ 2 * H_levels k + 4)
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall
        (fun a' b' => preScores a' b' + ρ b' * (V (rd a')).val (slotListSet rem)) M a ≤
      tauParam k * ((1 - ∑ b : Fin k, ρ b) * (V (rd a)).val (slotListSet rem)))
    {i₀ i₁ : Fin k} (h0 : (V (rd i₀)).val (slotListSet rem) = 0)
    (h1 : 0 < (V (rd i₁)).val (slotListSet rem))
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid V rd bankSet G scores
      (.division preGrants rem remVals preScores G M (fun b _ => ρ b) w_star .null) := by
  have h1000 : (0 : ℝ) < 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hΔpos : 0 < 1 - ∑ b : Fin k, ρ b :=
    lt_of_lt_of_le (lt_of_lt_of_le (zpow_pos h1000 _) hw_lo) hw
  have hres : ∀ a, slotStepIntegral rem (fun _ => 1 - ∑ b : Fin k, ρ b) (V (rd a)) =
      (1 - ∑ b : Fin k, ρ b) * (V (rd a)).val (slotListSet rem) :=
    fun a => slotStepIntegral_const hrem _ _
  refine ⟨hpre, hrem, hpw, hdisj, hcover, hremVals, hpreScores, subset_rfl, ?_, fun b _ => hρ b,
    hw_lo, fun _ => hw, ?_, hM, fun a => ?_, ⟨⟨i₀, ?_⟩, ⟨i₁, ?_⟩⟩, hlen⟩
  · intro a b hab hnot; exact absurd hab hnot
  · refine le_trans (Finset.card_le_card fun b hb => ?_) hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨_, hr⟩ := hb
    exact hr
  · have hfun : (fun a' b' => preScores a' b' + slotStepIntegral rem (fun _ => ρ b') (V (rd a'))) =
        (fun a' b' => preScores a' b' + ρ b' * (V (rd a')).val (slotListSet rem)) := by
      funext a' b'; rw [slotStepIntegral_const hrem]
    rw [hfun, hres]; exact hshort a
  · rw [hres, h0, mul_zero]
  · rw [hres]; exact mul_pos hΔpos h1

lemma a2Delta_eq {k : ℕ} (d tR tQ t : Fin k) (an R T Q bR bQ : ℝ) :
    (if t = tR then an - bR - R else 0) + (if t = tQ then T - bQ - Q else 0) +
        (if t = d then bR - an + bQ - T else 0) =
      (if tR = t then an - R else 0) - (if d = t then an else 0) +
        ((if tQ = t then T - Q else 0) - (if d = t then T else 0)) +
        bR * ((if d = t then 1 else 0) - (if tR = t then 1 else 0)) +
        bQ * ((if d = t then 1 else 0) - (if tQ = t then 1 else 0)) := by
  rcases eq_or_ne t tR with rfl | h1
  · rcases eq_or_ne t tQ with rfl | h2
    · rcases eq_or_ne t d with rfl | h3
      · simp only [ite_true]; ring
      · simp only [h3, Ne.symm h3, ite_true, ite_false]; ring
    · rcases eq_or_ne t d with rfl | h3
      · simp only [h2, Ne.symm h2, ite_true, ite_false]; ring
      · simp only [h2, Ne.symm h2, h3, Ne.symm h3, ite_true, ite_false]; ring
  · rcases eq_or_ne t tQ with rfl | h2
    · rcases eq_or_ne t d with rfl | h3
      · simp only [h1, Ne.symm h1, ite_true, ite_false]; ring
      · simp only [h1, Ne.symm h1, h3, Ne.symm h3, ite_true, ite_false]; ring
    · rcases eq_or_ne t d with rfl | h3
      · simp only [h1, Ne.symm h1, h2, Ne.symm h2, ite_true, ite_false]; ring
      · simp only [h1, Ne.symm h1, h2, Ne.symm h2, h3, Ne.symm h3, ite_false]; ring

lemma sum_idx_R (v : CakeValuation) (L : List CakeSlot) (hL : L = [] ∨ ∃ S, L = [S])
    (R Q : CakeSlot) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (L ++ [R, Q]).length => r.val = L.length),
      v.val ((L ++ [R, Q]).get r).toSet = v.val R.toSet := by
  rw [Finset.sum_filter]
  rcases hL with rfl | ⟨S, rfl⟩ <;> simp [Fin.sum_univ_succ]

lemma sum_idx_Q (v : CakeValuation) (L : List CakeSlot) (hL : L = [] ∨ ∃ S, L = [S])
    (R Q : CakeSlot) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (L ++ [R, Q]).length => r.val = L.length + 1),
      v.val ((L ++ [R, Q]).get r).toSet = v.val Q.toSet := by
  rw [Finset.sum_filter]
  rcases hL with rfl | ⟨S, rfl⟩ <;> simp [Fin.sum_univ_succ]

lemma a2_tol {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) :
    ypow k (mo.kExp - 4) + 40 * mo.e0 k ≤ tauParam k * (mo.θ k / 2) := by
  rw [tauParam_eq_ypow]
  unfold AuditMode.θ AuditMode.e0
  have h1 : ypow k (mo.kExp - 4) ≤ ypow k 97 := ypow_anti hk (by have := mo.kExp_ge; omega)
  have h2 : ypow k (mo.kExp + 166) ≤ ypow k 97 := ypow_anti hk (by omega)
  have h3 : 100 * ypow k 97 ≤ ypow k 96 := by
    have := ypow_succ_le hk (c := 100) (by norm_num) (by norm_num) 96; simpa using this
  have h4 : ypow k 96 ≤ ypow k 95 := ypow_anti hk (by norm_num)
  have h5 : ypow k 12 * (ypow k 83 / 2) = ypow k 95 / 2 := by rw [mul_div_assoc', ← ypow_add]
  rw [h5]
  have := (ypow_pos hk 97).le
  linarith

lemma theta_half_ge {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) :
    (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ mo.θ k / 2 := by
  rw [zpow84_eq]
  unfold AuditMode.θ
  have := ypow_succ_le hk (c := 2) (by norm_num) (by norm_num) 83
  linarith

lemma theta_half_gap {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) :
    (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ mo.θ k / 2 := by
  rw [zpow19000_eq, gapThr_eq]
  unfold AuditMode.θ
  have h1 := ypow_succ_le hk (c := 2) (by norm_num) (by norm_num) 83
  have h2 : ypow k 19000 ≤ ypow k 84 := ypow_anti hk (by norm_num)
  linarith

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

lemma a2_pv (hv : inp.Valid W B G table) (ret : Fin 2) {R Q : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) (hQ : Q.toSet ⊆ (inp.shell ret).toSet) :
    PiecesValid ((inp.outside \ R.toSet) \ Q.toSet) (inp.base (oth ret))
      (inp.a2Piece (oth ret) R Q) := by
  have h1 := pv_cut (hv.phys (oth ret)) iAnc (slotMinus inp.anchorHost R) R.toSet
    (slotsDisjoint_slotMinus _ _)
    (by rw [slotListSet_slotMinus, inp.piece_anc, slotListSet_singleton])
    (by rw [inp.piece_anc, slotListSet_singleton]; exact hR)
  have hoth : Function.update (inp.piece (oth ret)) iAnc (slotMinus inp.anchorHost R) iOth =
      [inp.shell ret] := by
    rw [Function.update_of_ne iOth_ne_iAnc, inp.piece_oth, oth_oth]
  refine pv_cut h1 iOth (slotMinus (inp.shell (oth (oth ret))) Q) Q.toSet
    (slotsDisjoint_slotMinus _ _) ?_ ?_
  · rw [slotListSet_slotMinus, hoth, slotListSet_singleton, oth_oth]
  · rw [hoth, slotListSet_singleton]; exact hQ

lemma val_a2Hold (hv : inp.Valid W B G table) (ret : Fin 2) {R Q : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) (hQ : Q.toSet ⊆ (inp.shell ret).toSet)
    (tR tQ : Fin k) (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (inp.a2Hold (oth ret) R Q tR tQ t)) =
      v.val (slotListSet (inp.hold (oth ret) t)) +
        ((if t = tR then v.val inp.anchorHost.toSet - v.val (inp.bk (tR, 0)).toSet - v.val R.toSet
            else 0) +
          (if t = tQ then v.val (inp.shell ret).toSet - v.val (inp.bk (tQ, 1)).toSet - v.val Q.toSet
            else 0) +
          (if t = inp.d then v.val (inp.bk (tR, 0)).toSet - v.val inp.anchorHost.toSet +
            v.val (inp.bk (tQ, 1)).toSet - v.val (inp.shell ret).toSet else 0)) := by
  have hpv := hv.a2_pv ret hR hQ
  unfold StoppedTwoLayouts.a2Hold StoppedTwoLayouts.hold
  rw [val_ownedHold_change (hv.phys (oth ret)) hpv inp.own0 (inp.a2Own tR tQ) v t]
  have hne : ∀ i, i ≠ iAnc → i ≠ iOth →
      v.val (slotListSet (inp.a2Piece (oth ret) R Q i)) =
        v.val (slotListSet (inp.piece (oth ret) i)) := by
    intro i h1 h2
    unfold StoppedTwoLayouts.a2Piece
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have h := a2Own_sum inp.d tR tQ (fun i => v.val (slotListSet (inp.piece (oth ret) i)))
    (fun i => v.val (slotListSet (inp.a2Piece (oth ret) R Q i))) t hne inp.own0 (fun _ => rfl)
    (fun _ => rfl) (inp.a2Own tR tQ) (fun _ => rfl) (fun _ => rfl)
  beta_reduce at h
  rw [h]
  have hanc : inp.a2Piece (oth ret) R Q iAnc = slotMinus inp.anchorHost R := by
    unfold StoppedTwoLayouts.a2Piece
    rw [Function.update_of_ne iOth_ne_iAnc.symm, Function.update_self]
  have hothp : inp.a2Piece (oth ret) R Q iOth = slotMinus (inp.shell ret) Q := by
    unfold StoppedTwoLayouts.a2Piece; rw [Function.update_self, oth_oth]
  rw [hanc, hothp, inp.piece_anc, inp.piece_oth, oth_oth, inp.piece_bk, inp.piece_bk,
    val_slotMinus v hR, val_slotMinus v hQ]
  simp only [slotListSet_singleton]
  rw [a2Delta_eq]

end StoppedTwoLayouts.Valid

lemma a2_err {k : ℕ} (d tR tQ b : Fin k) (an bR T bQ c : ℝ)
    (h1 : (b = tR ∨ b = d) → |an - bR| ≤ c) (h2 : (b = tQ ∨ b = d) → |T - bQ| ≤ c) (hc : 0 ≤ c) :
    |(if b = tR then an - bR else 0) + (if b = tQ then T - bQ else 0) +
      (if b = d then bR - an + bQ - T else 0)| ≤ 4 * c := by
  have hn1 : ∀ x y : ℝ, |x - y| ≤ c → |y - x| ≤ c := fun x y h => by rwa [abs_sub_comm]
  rcases eq_or_ne b tR with rfl | e1
  · have a1 := h1 (Or.inl rfl)
    rcases eq_or_ne b tQ with rfl | e2
    · have a2 := h2 (Or.inl rfl)
      rcases eq_or_ne b d with rfl | e3
      · simp only [ite_true]
        have : an - bR + (T - bQ) + (bR - an + bQ - T) = 0 := by ring
        rw [this, abs_zero]; positivity
      · simp only [e3, ite_true, ite_false, add_zero]
        exact (abs_add_le _ _).trans (by linarith)
    · rcases eq_or_ne b d with rfl | e3
      · have a2 := h2 (Or.inr rfl)
        simp only [e2, ite_true, ite_false, add_zero]
        have : an - bR + (bR - an + bQ - T) = -(T - bQ) := by ring
        rw [this, abs_neg]; linarith
      · simp only [e2, e3, ite_true, ite_false, add_zero]; linarith
  · rcases eq_or_ne b tQ with rfl | e2
    · have a2 := h2 (Or.inl rfl)
      rcases eq_or_ne b d with rfl | e3
      · have a1 := h1 (Or.inr rfl)
        simp only [e1, ite_true, ite_false, zero_add]
        have : T - bQ + (bR - an + bQ - T) = -(an - bR) := by ring
        rw [this, abs_neg]; linarith
      · simp only [e1, e3, ite_true, ite_false, zero_add, add_zero]; linarith
    · rcases eq_or_ne b d with rfl | e3
      · have a1 := h1 (Or.inr rfl)
        have a2 := h2 (Or.inr rfl)
        simp only [e1, e2, ite_true, ite_false, zero_add]
        have : bR - an + bQ - T = -((an - bR) + (T - bQ)) := by ring
        rw [this, abs_neg]
        exact (abs_add_le _ _).trans (by linarith)
      · simp only [e1, e2, e3, ite_false, add_zero, abs_zero]; positivity

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

/-- **Lemma A.2's exit is valid.** -/
theorem a2Leaf_valid (hv : inp.Valid W B G table) (ret : Fin 2) {R Q : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) (hQ : Q.toSet ⊆ (inp.shell ret).toSet)
    (hRQ : Disjoint R.toSet Q.toSet)
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    {w i' : Fin k} {wt : ℝ} (hwt : 0 < wt) (hwt1 : wt ≤ 1)
    (hwQ : (W w).val Q.toSet = wt * (W w).val R.toSet) (hwR : 0 < (W w).val R.toSet)
    (hfail : inp.mode.θ k * ((W i').val (slotListSet inp.R_res) + (W i').val R.toSet +
      (W i').val Q.toSet) < |(W i').val Q.toSet - wt * (W i').val R.toSet|)
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv rv qv av Tv bRv bQv : Fin k → ℝ}
    (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res)) (hrv : ∀ i, rv i = (W i).val R.toSet)
    (hqv : ∀ i, qv i = (W i).val Q.toSet) (hav : ∀ i, av i = (W i).val inp.anchorHost.toSet)
    (hTv : ∀ i, Tv i = (W i).val (inp.shell ret).toSet)
    (hbR : ∀ i, bRv i = (W i).val (inp.bk (inp.M (oth ret) (a2ix cv rv qv w), 0)).toSet)
    (hbQ : ∀ i, bQv i = (W i).val (inp.bk (inp.M (oth ret) (a2iy cv rv qv w), 1)).toSet) :
    (a2Leaf G table inp ret R Q w i' cvl cv rv qv av Tv bRv bQv).Valid W id (Set.Ioc 0 1) G
        table ∧
      readLen (a2Leaf G table inp ret R Q w i' cvl cv rv qv av Tv bRv bQv) ≤ 10 := by
  have hk := inp.hk1
  set s := oth ret with hs
  have hcv0 : ∀ i, 0 ≤ cv i := fun i => by rw [hcv]; exact (W i).val_nonneg _
  have hrv0 : ∀ i, 0 ≤ rv i := fun i => by rw [hrv]; exact (W i).val_nonneg _
  have hqv0 : ∀ i, 0 ≤ qv i := fun i => by rw [hqv]; exact (W i).val_nonneg _
  -- the rates of Lemma A.2
  have hTC := twoCropPos rv qv cv hrv0 hqv0 hcv0 hwt hwt1 (u := w) (v := i')
    (by rw [hqv, hrv, hwQ]) (by rw [hrv]; exact hwR)
    (by rw [hcv, hrv, hqv]; exact hfail) w
  set Dd := fun i => cv i + rv i + qv i with hDd
  set ix := a2ix cv rv qv w with hix
  set iy := a2iy cv rv qv w with hiy
  set x := rv ix / Dd ix with hx
  set y := qv iy / Dd iy with hy
  have hxD : ∀ i, x * Dd i ≤ rv i := hTC.1
  have hyD : ∀ i, y * Dd i ≤ qv i := hTC.2.1
  have hx0 : 0 ≤ x := hTC.2.2.1
  have hy0 : 0 ≤ y := hTC.2.2.2.1
  have hΔ : inp.mode.θ k / 2 ≤ 1 - x - y := hTC.2.2.2.2.1
  have hrange : (inp.mode.θ k / 2 ≤ |rv i' / Dd i' - rv w / Dd w|) ∨
      (inp.mode.θ k / 2 ≤ |qv i' / Dd i' - qv w / Dd w|) := hTC.2.2.2.2.2.1
  have hixpos : 0 < Dd ix := hTC.2.2.2.2.2.2.1
  have hiypos : 0 < Dd iy := hTC.2.2.2.2.2.2.2.1
  have hwpos : 0 < Dd w := hTC.2.2.2.2.2.2.2.2.1
  have hi'pos : 0 < Dd i' := hTC.2.2.2.2.2.2.2.2.2
  clear hTC
  set tR := inp.M s ix with htR
  set tQ := inp.M s iy with htQ
  -- physical facts
  have hpv := hv.a2_pv ret hR hQ
  have hcov := ownedHold_cover hpv (inp.a2Own tR tQ)
  have hsub : ∀ t, slotListSet (inp.a2Hold s R Q tR tQ t) ⊆ (inp.outside \ R.toSet) \ Q.toSet := by
    intro t; rw [← hcov]; exact Set.subset_iUnion (fun t => slotListSet (inp.a2Hold s R Q tR tQ t)) t
  have hRout : R.toSet ⊆ inp.outside := hR.trans hv.anchor_sub
  have hQout : Q.toSet ⊆ inp.outside := hQ.trans (hv.shell_sub ret)
  have hcR : Disjoint (slotListSet inp.R_res) R.toSet := hv.anchor_part_disj_res hR
  have hcQ : Disjoint (slotListSet inp.R_res) Q.toSet := (inp.outside_disj.mono_left hQout).symm
  set rem := inp.R_res ++ [R, Q] with hrem
  have hremset : slotListSet rem = slotListSet inp.R_res ∪ (R.toSet ∪ Q.toSet) := by
    rw [hrem, slotListSet_append, slotListSet_cons, slotListSet_singleton]
  have hrem_disj : SlotsDisjoint rem :=
    slotsDisjoint_append hv.res_disj
      (slotsDisjoint_cons (slotsDisjoint_singleton _) (by rw [slotListSet_singleton]; exact hRQ))
      (by rw [slotListSet_cons, slotListSet_singleton]; exact Disjoint.union_right hcR hcQ)
  have hremval : ∀ i, (W i).val (slotListSet rem) = Dd i := by
    intro i
    show (W i).val (slotListSet rem) = cv i + rv i + qv i
    rw [hremset, (W i).val_union_disjoint (Disjoint.union_right hcR hcQ)
      (R.measurableSet.union Q.measurableSet), (W i).val_union_disjoint hRQ Q.measurableSet,
      hcv, hrv, hqv]
    ring
  have hsumρ : ∑ b : Fin k, ((if b = tR then x else 0) + (if b = tQ then y else 0)) = x + y := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  have hcard : (Finset.univ.filter fun b : Fin k =>
      ((if b = tR then x else 0) + (if b = tQ then y else 0)) ≠ 0).card ≤ 2 * H_levels k + 4 := by
    refine (Finset.card_le_card (t := {tR, tQ}) fun b hb => ?_).trans
      ((Finset.card_le_two).trans (by omega))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    exact hb (by simp [h.1, h.2])
  -- the recorded scores
  have hscore : ∀ a b, (a, b) ∈ G.edges →
      table a b + inp.tbl s a b + a2Delta inp.d tR tQ av Tv bRv bQv rv qv a b =
        table a b + (W a).val (slotListSet (inp.a2Hold s R Q tR tQ b)) := by
    intro a b hab
    rw [hv.tbl_eq s a b hab, hv.val_a2Hold ret hR hQ tR tQ (W a) b]
    unfold a2Delta
    rw [hav, hTv, hbR, hbQ, hrv, hqv]
    ring
  -- the shortfall
  have hθpos := theta_pos hk inp.mode
  have hshort : ∀ a, G.rowShortfall (fun a' b' => (table a' b' + inp.tbl s a' b' +
      a2Delta inp.d tR tQ av Tv bRv bQv rv qv a' b') +
        ((if b' = tR then x else 0) + (if b' = tQ then y else 0)) * (W a').val (slotListSet rem))
        (inp.M s) a ≤
      tauParam k * ((1 - ∑ b : Fin k, ((if b = tR then x else 0) + (if b = tQ then y else 0))) *
        (W a).val (slotListSet rem)) := by
    intro a
    rw [hsumρ, hremval]
    set A := fun i t => table i t + (W i).val (slotListSet (inp.hold s t))
    set e : Fin k → ℝ := fun b => (if b = tR then (W a).val inp.anchorHost.toSet -
        (W a).val (inp.bk (tR, 0)).toSet else 0) +
      (if b = tQ then (W a).val (inp.shell ret).toSet - (W a).val (inp.bk (tQ, 1)).toSet else 0) +
      (if b = inp.d then (W a).val (inp.bk (tR, 0)).toSet - (W a).val inp.anchorHost.toSet +
        (W a).val (inp.bk (tQ, 1)).toSet - (W a).val (inp.shell ret).toSet else 0)
    set L : Fin k → ℝ := fun b => (if b = tR then rv a - x * Dd a else 0) +
      (if b = tQ then qv a - y * Dd a else 0)
    have hF : ∀ b, (a, b) ∈ G.edges →
        (table a b + inp.tbl s a b + a2Delta inp.d tR tQ av Tv bRv bQv rv qv a b) +
          ((if b = tR then x else 0) + (if b = tQ then y else 0)) * Dd a = A a b + e b - L b := by
      intro b hb
      rw [hscore a b hb, hv.val_a2Hold ret hR hQ tR tQ (W a) b]
      simp only [A, e, L, ← hrv, ← hqv]
      split_ifs <;> ring
    have hL0 : ∀ b, 0 ≤ L b := fun b => by
      simp only [L]
      have := hxD a; have := hyD a
      split_ifs <;> linarith
    have hLM : L (inp.M s a) = 0 := by
      simp only [L]
      have h1 : inp.M s a = tR → rv a - x * Dd a = 0 := by
        intro h
        have : a = ix := (inp.M s).injective h
        rw [this, hx, div_mul_cancel₀ _ hixpos.ne']; ring
      have h2 : inp.M s a = tQ → qv a - y * Dd a = 0 := by
        intro h
        have : a = iy := (inp.M s).injective h
        rw [this, hy, div_mul_cancel₀ _ hiypos.ne']; ring
      have e1 : (if inp.M s a = tR then rv a - x * Dd a else 0) = 0 := by
        split_ifs with h
        · exact h1 h
        · rfl
      have e2 : (if inp.M s a = tQ then qv a - y * Dd a else 0) = 0 := by
        split_ifs with h
        · exact h2 h
        · rfl
      rw [e1, e2, add_zero]
    have hce := (e0_pos hk inp.mode).le
    have hc0 := hcv0 a
    have he : ∀ b, (a, b) ∈ G.edges → |e b| ≤ 4 * (5 * inp.mode.e0 k * cv a) := by
      intro b hb
      refine a2_err inp.d tR tQ b _ _ _ _ _ (fun h => ?_) (fun h => ?_) (by positivity)
      · rw [abs_sub_comm, hcv]
        refine hv.inter tR 0 a ?_ _ inp.whole_anchor
        rcases h with rfl | rfl; exacts [Or.inl hb, Or.inr hb]
      · rw [abs_sub_comm, hcv]
        refine hv.inter tQ 1 a ?_ _ (inp.whole_shell ret)
        rcases h with rfl | rfl; exacts [Or.inl hb, Or.inr hb]
    rw [rowShortfall_congr_edges (inp.M s) a (A' := fun i b => if i = a then A a b + e b - L b
      else 0) (fun l hl => by simp only [ite_true]; rw [hremval, hF l hl]) (hv.M_perf s a)]
    have hstep := rowShortfall_le_add (A := A) (A' := fun i b => if i = a then A a b + e b - L b
      else 0) (e := 40 * inp.mode.e0 k * cv a) (hv.M_perf s) a (by positivity) (fun l hl => by
        simp only [ite_true]
        have h1 := abs_le.mp (he l hl)
        have h2 := abs_le.mp (he (inp.M s a) (hv.M_perf s a))
        have h3 := hL0 l
        rw [hLM]
        linarith [h1.1, h1.2, h2.1, h2.2])
    have hA := hv.short_le_anchor hk s hcover a
    have htol := a2_tol hk inp.mode
    have hτ := (tauParam_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).le
    rw [← hrv] at hA
    have hDa : rv a ≤ Dd a := by simp only [Dd]; linarith [hcv0 a, hqv0 a]
    have hDc : cv a ≤ Dd a := by simp only [Dd]; linarith [hrv0 a, hqv0 a]
    have hDa0 : 0 ≤ Dd a := by simp only [Dd]; linarith [hcv0 a, hqv0 a, hrv0 a]
    have hyk := (ypow_pos hk (inp.mode.kExp - 4)).le
    have h1 : ypow k (inp.mode.kExp - 4) * rv a + 40 * inp.mode.e0 k * cv a ≤
        (ypow k (inp.mode.kExp - 4) + 40 * inp.mode.e0 k) * Dd a := by nlinarith
    have h2 : (ypow k (inp.mode.kExp - 4) + 40 * inp.mode.e0 k) * Dd a ≤
        tauParam k * (inp.mode.θ k / 2) * Dd a := mul_le_mul_of_nonneg_right htol hDa0
    have h3 : tauParam k * (inp.mode.θ k / 2) * Dd a ≤ tauParam k * ((1 - (x + y)) * Dd a) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hτ) hDa0
    linarith
  -- assembling the division
  have hdisj : ∀ t, Disjoint (slotListSet (inp.a2Hold s R Q tR tQ t)) (slotListSet rem) := by
    intro t
    rw [hremset]
    refine Set.disjoint_union_right.mpr ⟨?_, Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact (inp.outside_disj.mono_left (Set.sdiff_subset.trans Set.sdiff_subset)).mono_left
        (hsub t)
    · exact (Set.disjoint_sdiff_left.mono_left Set.sdiff_subset).mono_left (hsub t)
    · exact Set.disjoint_sdiff_left.mono_left (hsub t)
  have hcover' : (⋃ t, slotListSet (inp.a2Hold s R Q tR tQ t)) ∪ slotListSet rem =
      Set.Ioc 0 1 := by
    unfold StoppedTwoLayouts.a2Hold at hcov ⊢
    rw [hcov, hremset, ← inp.outside_union]
    ext z
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨hz, -⟩, -⟩ | hz | hz | hz)
      · exact Or.inl hz
      · exact Or.inr hz
      · exact Or.inl (hRout hz)
      · exact Or.inl (hQout hz)
    · rintro (hz | hz)
      · by_cases hzR : z ∈ R.toSet
        · exact Or.inr (Or.inr (Or.inl hzR))
        · by_cases hzQ : z ∈ Q.toSet
          · exact Or.inr (Or.inr (Or.inr hzQ))
          · exact Or.inl ⟨⟨hz, hzR⟩, hzQ⟩
      · exact Or.inr (Or.inl hz)
  have hremVals : ∀ a, (fun i => cvl i ++ [rv i, qv i]) a =
      rem.map (fun S => (W (id a)).val S.toSet) := by
    intro a
    simp only [id, hrem, List.map_append, List.map_cons, List.map_nil, hcvl, hrv, hqv]
  have hpre : ∀ a b, (a, b) ∈ G.edges →
      (fun i t => table i t + inp.tbl s i t + a2Delta inp.d tR tQ av Tv bRv bQv rv qv i t) a b =
        table a b + (W (id a)).val (slotListSet (inp.a2Hold s R Q tR tQ b)) :=
    fun a b hab => hscore a b hab
  have hρ0 : ∀ b, 0 ≤ (if b = tR then x else 0) + (if b = tQ then y else 0) := fun b => by
    split_ifs <;> linarith
  have hw : inp.mode.θ k / 2 ≤ 1 - ∑ b : Fin k, ((if b = tR then x else 0) +
      (if b = tQ then y else 0)) := by rw [hsumρ]; linarith
  have hlen : rem.length ≤ (1000 * (k + 2)) ^ 10 := by
    simp only [hrem, List.length_append, List.length_cons, List.length_nil]
    exact len_le_big (by rcases hv.hres with h | h <;> rw [h] <;> simp)
  have hlen' : rem.length ≤ 10 := by
    simp only [hrem, List.length_append, List.length_cons, List.length_nil]
    rcases hv.hres with h | h <;> rw [h] <;> simp
  have hsR : ∀ v : CakeValuation, ∑ r ∈ Finset.univ.filter (fun r : Fin rem.length =>
      r.val = inp.R_res.length), v.val (rem.get r).toSet = v.val R.toSet := fun v =>
    sum_idx_R v inp.R_res hv.res_shape R Q
  have hsQ : ∀ v : CakeValuation, ∑ r ∈ Finset.univ.filter (fun r : Fin rem.length =>
      r.val = inp.R_res.length + 1), v.val (rem.get r).toSet = v.val Q.toSet := fun v =>
    sum_idx_Q v inp.R_res hv.res_shape R Q
  unfold a2Leaf
  dsimp only
  split_ifs with hnull hS
  · -- a null row: a null division
    obtain ⟨i₀, hi₀⟩ := hnull
    refine ⟨refundedNull_valid W id hk (Set.Ioc 0 1) G table _ rem _ _ (inp.M s) _ _
      (fun t => ownedHold_disj hpv _ t) hrem_disj (ownedHold_cross hpv _) hdisj hcover' hremVals
      hpre hρ0 (theta_half_ge hk _) hw hcard (hv.M_perf s) (fun a => hshort a) (i₀ := i₀)
      (i₁ := w) ?_ ?_ hlen, hlen'⟩
    · simp only [id]; rw [hremval]; exact hi₀
    · simp only [id]; rw [hremval]; exact hwpos
  · -- the share of `R` separates
    refine ⟨refundedExit_valid W id hk (Set.Ioc 0 1) G table _ rem _ _ (inp.M s) _ _ _ _ _ _
      (fun t => ownedHold_disj hpv _ t) hrem_disj (ownedHold_cross hpv _) hdisj hcover' hremVals
      hpre hρ0 (theta_half_ge hk _) hw hcard (hv.M_perf s) (fun a => hshort a) ?_
      (theta_half_gap hk _) ?_ hlen, hlen'⟩
    · intro a; simp only [id]; rw [hremval]
      push Not at hnull
      exact lt_of_le_of_ne (by simp only [Dd]; linarith [hcv0 a, hrv0 a, hqv0 a]) (Ne.symm (hnull a))
    · simp only [id]
      rw [hsR, hsR, hremval, hremval, ← hrv, ← hrv]
      exact hS
  · -- the share of `Q` separates
    have hQS : inp.mode.θ k / 2 ≤ |qv i' / Dd i' - qv w / Dd w| := hrange.resolve_left hS
    refine ⟨refundedExit_valid W id hk (Set.Ioc 0 1) G table _ rem _ _ (inp.M s) _ _ _ _ _ _
      (fun t => ownedHold_disj hpv _ t) hrem_disj (ownedHold_cross hpv _) hdisj hcover' hremVals
      hpre hρ0 (theta_half_ge hk _) hw hcard (hv.M_perf s) (fun a => hshort a) ?_
      (theta_half_gap hk _) ?_ hlen, hlen'⟩
    · intro a; simp only [id]; rw [hremval]
      push Not at hnull
      exact lt_of_le_of_ne (by simp only [Dd]; linarith [hcv0 a, hrv0 a, hqv0 a]) (Ne.symm (hnull a))
    · simp only [id]
      rw [hsQ, hsQ, hremval, hremval, ← hqv, ← hqv]
      exact hQS

end StoppedTwoLayouts.Valid

/-! ## Part P: The semantics of the result, and the calibrated exit -/

/-- What the decision table guarantees. An exit is a valid unit outcome with its charge and at most
`10` recorded slots. The calibrated exit happens only with the reserve `[C0]` positive in every row, a
passed calibration, and every audited discrepancy at most `C_cal t c_i`. -/
def F5UnitResult.Sem {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (m : ℕ)
    (inp : StoppedTwoLayouts k) : F5UnitResult k → Prop
  | .exit out => out.Valid W id (Set.Ioc 0 1) G table ∧ LastCharge m G out ∧ readLen out ≤ 10
  | .calibrated => inp.R_res = [inp.C0] ∧ (∀ i, 0 < (W i).val inp.C0.toSet) ∧
      inp.calPassed = true ∧
      ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ C_cal * inp.mode.t_trig k * (W i).val inp.C0.toSet

section NumericsP

variable {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode)
include hk

omit hk in
lemma t_eq_kinv_x : mo.t_trig k = mo.Kinv k * ypow k 83 := by
  unfold AuditMode.t_trig AuditMode.Kinv; rw [ypow_add]

lemma cal_num1 : 1 / 2 ≤ 1 / (1 + 2 * ypow k 83) - mo.ω k := by
  have h1 := ypow_le_one hk 83
  have h2 : ypow k 83 ≤ 1 / 1000 := by
    have := ypow_succ_le hk (c := 1000) (by norm_num) le_rfl 82
    have h82 := ypow_le_one hk 82
    linarith
  have h3 := omega_le_y82 hk mo
  have h4 : ypow k 82 ≤ 1 / 1000 := by
    have := ypow_succ_le hk (c := 1000) (by norm_num) le_rfl 81
    have h81 := ypow_le_one hk 81
    linarith
  have hy := (ypow_pos hk 83).le
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

lemma cal_num2 : 2 * mo.Kinv k * (2 * ypow k 83 + mo.ω k) ≤ 5 * mo.t_trig k := by
  rw [t_eq_kinv_x]
  have hK := (kinv_pos hk mo).le
  have h1 : mo.ω k ≤ ypow k 84 := by unfold AuditMode.ω; exact ypow_anti hk (by norm_num)
  have h2 := ypow_succ_le hk (c := 2) (by norm_num) (by norm_num) 83
  have h3 : 2 * mo.ω k ≤ ypow k 83 := by linarith
  nlinarith

lemma cal_num3 : 5 * mo.t_trig k < 1 := by
  have := ypow_succ_le hk (c := 5) (by norm_num) (by norm_num) (mo.kExp + 82)
  have h2 := ypow_le_one hk (mo.kExp + 82)
  unfold AuditMode.t_trig
  rw [show mo.kExp + 83 = mo.kExp + 82 + 1 by ring]
  have h3 : ypow k (mo.kExp + 82) ≤ ypow k 1 := ypow_anti hk (by omega)
  have h4 := yB_le hk
  linarith

end NumericsP

namespace StoppedTwoLayouts.Valid

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {inp : StoppedTwoLayouts k}

/-- **The calibrated exit (F.4).** An unfunded signed attainer leaves the reserve dominant in every
row, so every discrepancy is `O(t)` in reserve units, and a failed calibration is impossible. -/
theorem calibrated_of_unfunded (hv : inp.Valid W B G table) {R : CakeSlot}
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    (hpos : ∀ i, 0 < (W i).val (slotListSet inp.R_res) + (W i).val R.toSet)
    (hshare : ∀ i j, |(W i).val (slotListSet inp.R_res) /
        ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) -
      (W j).val (slotListSet inp.R_res) /
        ((W j).val (slotListSet inp.R_res) + (W j).val R.toSet)| ≤ inp.mode.ω k)
    {w : Fin k} {Δ : ℝ} (hwR : 0 < (W w).val R.toSet)
    (hatt : inp.mode.Kinv k * (W w).val R.toSet ≤ 2 * |Δ|)
    (hunf : ¬ inp.mode.t_trig k * (W w).val (slotListSet inp.R_res) ≤ |Δ|) :
    inp.R_res = [inp.C0] ∧ (∀ i, 0 < (W i).val inp.C0.toSet) ∧ inp.calPassed = true ∧
      ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ C_cal * inp.mode.t_trig k * (W i).val inp.C0.toSet := by
  have hk := inp.hk1
  push Not at hunf
  set c := fun i => (W i).val (slotListSet inp.R_res) with hc
  set Rv := fun i => (W i).val R.toSet with hRv
  have hc0 : ∀ i, 0 ≤ c i := fun i => (W i).val_nonneg _
  have hR0 : ∀ i, 0 ≤ Rv i := fun i => (W i).val_nonneg _
  have hK := kinv_pos hk inp.mode
  have ht := t_eq_kinv_x (k := k) inp.mode
  have hy := ypow_pos hk 83
  -- the attainer's reserve dominates
  have hRw : Rv w < 2 * ypow k 83 * c w := by
    have h1 : inp.mode.Kinv k * Rv w < 2 * (inp.mode.t_trig k * c w) := by
      simp only [Rv, c]; linarith
    rw [ht] at h1
    have : inp.mode.Kinv k * Rv w < inp.mode.Kinv k * (2 * ypow k 83 * c w) := by linarith
    exact lt_of_mul_lt_mul_left this hK.le
  have hcw : 0 < c w := by
    have : 0 < 2 * ypow k 83 * c w := lt_of_le_of_lt (hR0 w) hRw
    nlinarith
  have hsharew : 1 / (1 + 2 * ypow k 83) ≤ c w / (c w + Rv w) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith [hR0 w])]
    nlinarith
  have hshare_i : ∀ i, 1 / 2 ≤ c i / (c i + Rv i) := by
    intro i
    have h1 := abs_le.mp (hshare i w)
    have h2 := cal_num1 hk inp.mode
    simp only [c, Rv] at h1 hsharew ⊢
    linarith [h1.1]
  have hci : ∀ i, 0 < c i := by
    intro i
    have h := hshare_i i
    have hp := hpos i
    rw [le_div_iff₀ hp] at h
    simp only [c] at h ⊢
    linarith
  have hRi : ∀ i, Rv i ≤ 2 * (2 * ypow k 83 + inp.mode.ω k) * c i := by
    intro i
    have hp := hpos i
    have h1 := abs_le.mp (hshare i w)
    have hlow : 1 / (1 + 2 * ypow k 83) - inp.mode.ω k ≤ c i / (c i + Rv i) := by
      simp only [c, Rv] at h1 hsharew ⊢; linarith [h1.1]
    have hfrac : 1 - 2 * ypow k 83 ≤ 1 / (1 + 2 * ypow k 83) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hlow2 : 1 - 2 * ypow k 83 - inp.mode.ω k ≤ c i / (c i + Rv i) := by linarith
    rw [le_div_iff₀ hp] at hlow2
    have hhalf := hshare_i i
    rw [le_div_iff₀ hp] at hhalf
    simp only [c, Rv] at hlow2 hhalf ⊢
    have hω := (omega_pos hk inp.mode).le
    nlinarith
  have hDh : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ 5 * inp.mode.t_trig k * c i := by
    intro i
    have h1 := hcover i
    have h2 := mul_le_mul_of_nonneg_left (hRi i) hK.le
    have h3 := cal_num2 hk inp.mode
    have h4 := mul_le_mul_of_nonneg_right h3 (hc0 i)
    simp only [Rv, c] at h1 h2 h4 ⊢
    nlinarith
  have hres : inp.R_res = [inp.C0] := by
    rcases hv.hres with h | h
    · exact h
    · exfalso; have := hcw; simp only [c, h, slotListSet_nil, (W w).val_empty] at this
      exact lt_irrefl _ this
  have hcC : ∀ i, c i = (W i).val inp.C0.toSet := fun i => by
    simp only [c]; rw [hres, slotListSet_singleton]
  refine ⟨hres, fun i => (hcC i) ▸ hci i, ?_, fun i => ?_⟩
  · by_contra hcal
    have hcal' : inp.calPassed = false := by simpa using hcal
    obtain ⟨-, -, -, -, hcf, hzf⟩ := hv.cal hcal'
    set f := inp.calFail
    have hp : pTrue W B inp f * B.rawBankVal f = |(W f).val inp.Z.toSet - c f| := by
      unfold pTrue; rw [hcal']; simp only [Bool.false_eq_true, ite_false]
      rw [div_mul_cancel₀ _ (B.hRawPos f).ne']
    have hD := hDh f
    have hDp : pTrue W B inp f * B.rawBankVal f ≤ DhTrue W B inp f * B.rawBankVal f :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (B.hRawPos f).le
    rw [hp] at hDp
    rw [hcC] at hD hDp
    have h5 := cal_num3 hk inp.mode
    have habs : (W f).val inp.C0.toSet < |(W f).val inp.Z.toSet - (W f).val inp.C0.toSet| := by
      rw [abs_of_pos (by linarith)]; linarith
    have ht0 := (t_pos hk inp.mode).le
    nlinarith
  · have := hDh i
    rw [hcC] at this
    have hC := hci i
    rw [hcC] at hC
    have ht0 := (t_pos hk inp.mode).le
    unfold C_cal
    nlinarith

/-- The calibrated exit with an empty anchor. -/
theorem calibrated_of_empty (hv : inp.Valid W B G table) (hzero : ∀ i, DhTrue W B inp i = 0)
    (hpos : ∀ i, 0 < (W i).val (slotListSet inp.R_res)) :
    inp.R_res = [inp.C0] ∧ (∀ i, 0 < (W i).val inp.C0.toSet) ∧ inp.calPassed = true ∧
      ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ C_cal * inp.mode.t_trig k * (W i).val inp.C0.toSet := by
  have hk := inp.hk1
  have hres : inp.R_res = [inp.C0] := by
    rcases hv.hres with h | h
    · exact h
    · exfalso; have := hpos ⟨0, hk⟩; rw [h, slotListSet_nil, (W _).val_empty] at this
      exact lt_irrefl _ this
  have hcC : ∀ i, (W i).val (slotListSet inp.R_res) = (W i).val inp.C0.toSet := fun i => by
    rw [hres, slotListSet_singleton]
  refine ⟨hres, fun i => (hcC i) ▸ hpos i, ?_, fun i => ?_⟩
  · by_contra hcal
    have hcal' : inp.calPassed = false := by simpa using hcal
    obtain ⟨-, -, -, -, hcf, hzf⟩ := hv.cal hcal'
    have h0 := hzero inp.calFail
    have hp : 0 < pTrue W B inp inp.calFail := by
      unfold pTrue; rw [hcal']; simp only [Bool.false_eq_true, ite_false]
      rw [hcC]
      exact div_pos (abs_pos.mpr (by linarith)) (B.hRawPos _)
    have : pTrue W B inp inp.calFail ≤ DhTrue W B inp inp.calFail := le_max_right _ _
    linarith
  · rw [hzero i, zero_mul]
    have := (hcC i) ▸ hpos i
    have ht := (t_pos hk inp.mode).le
    unfold C_cal; positivity

end StoppedTwoLayouts.Valid

/-! ## Part Q: The stages of the decision table -/

/-- The query budget of the funded exchange. -/
def fundBud (k E : ℕ) : ℕ := 2 * k + 2 * E + payOpenBound k E 2

lemma payOpenBound_mono (k E : ℕ) {P P' : ℕ} (h : P ≤ P') : payOpenBound k E P ≤ payOpenBound k E P' := by
  unfold payOpenBound
  have h1 := Nat.mul_le_mul_left (2 * k) h
  have h2 : (1 + 2 * P) * k ≤ (1 + 2 * P') * k := Nat.mul_le_mul_right _ (by omega)
  omega

section Stages

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {Mc : Fin k ≃ Fin k}
  {inp : StoppedTwoLayouts k}

lemma slot_sub_unit (S : CakeSlot) : S.toSet ⊆ Set.Ioc 0 1 := by
  have := slotListSet_subset_Ioc [S]; rwa [slotListSet_singleton] at this

theorem unitMeasured_spec' (C : InnerCtx W B G table Mc) (m : ℕ) (S : CakeSlot) (i₁ i₂ : Fin k)
    (hgap : gapThr k ≤ |B.normVal W i₁ S.toSet - B.normVal W i₂ S.toSet|) :
    RWTree.Spec W (fun out => out.Valid W id (Set.Ioc 0 1) G table ∧ LastCharge m G out ∧
        readLen out ≤ 10) (k * 3) (unitMeasured table G Mc S i₁ i₂) := by
  have h1 := unitMeasured_spec C m S (slot_sub_unit S) i₁ i₂ hgap
  have h2 : RWTree.Spec W (fun out => readLen out ≤ 10) (k * 3) (unitMeasured table G Mc S i₁ i₂) :=
    (readSlots_spec W (splitAround unitSlot S)).map fun _ _ => by
      simp [readLen, OracleLastStep2.measuredExit, splitAround]
  exact (spec_and h1 h2).mono_post fun out ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩

theorem pickMeasured_spec (C : InnerCtx W B G table Mc) (m : ℕ) (S₁ S₂ : CakeSlot) (i j : Fin k)
    (hgap : gapThr k ≤ |(W i).val S₁.toSet / B.rawBankVal i - (W j).val S₁.toSet / B.rawBankVal j| ∨
      gapThr k ≤ |(W i).val S₂.toSet / B.rawBankVal i - (W j).val S₂.toSet / B.rawBankVal j|) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (5 * k)
      (pickMeasured B G table Mc S₁ S₂ i j) := by
  unfold pickMeasured
  refine ((readAll_spec W S₁).bind fun v₁ hv₁ => (readAll_spec W S₂).bind fun v₂ hv₂ =>
    ((unitMeasured_spec' C m _ i j ?_).map fun out h => h)).mono_budget (by omega)
  rw [nv_eq C, nv_eq C]
  rw [hv₁, hv₁, hv₂, hv₂]
  split_ifs with h
  · rcases hgap with h' | h'
    · exact h'
    · exact h'.trans h
  · rcases hgap with h' | h'
    · exact h'.trans (le_of_lt (not_le.mp h))
    · exact h'

lemma poolExit_none {hold : Fin k → List CakeSlot} {tblr : Fin k → Fin k → ℝ} {Mr : Fin k ≃ Fin k}
    {pool : List CakeSlot} {poolVals : Fin k → List ℝ} {Bv cv : Fin k → ℝ}
    (h : poolExit G table inp hold tblr Mr pool poolVals Bv cv = none) :
    (∀ i, Bv i ≠ 0) ∧ ∀ i j, |cv i / Bv i - cv j / Bv j| ≤ inp.mode.ω k := by
  classical
  unfold poolExit at h
  split_ifs at h with h1 h2 h3
  push Not at h2 h3
  exact ⟨h2, fun i j => h3 (i, j)⟩

/-- What the signal stage knows about the attainer's signal. -/
def SigOK (W : Fin k → CakeValuation) (inp : StoppedTwoLayouts k) (ret : Fin 2) (R : CakeSlot)
    (w : Fin k) : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ)) → Prop
  | none => ret = 0 ∧ inp.calPassed = false ∧
      inp.mode.Kinv k * (W w).val R.toSet =
        |(W w).val inp.Z.toSet - (W w).val (slotListSet inp.R_res)|
  | some (u, xv, yv) => ret = oth (inp.src u) ∧ (∀ i, xv i = (W i).val (inp.X u).toSet) ∧
      (∀ i, yv i = (W i).val (inp.Y u).toSet) ∧
      (∀ i, |yv i - xv i| ≤ inp.mode.Kinv k * (W i).val R.toSet) ∧
      inp.mode.Kinv k * (W w).val R.toSet ≤ 2 * |yv w - xv w|

lemma lastCharge_of_halves {m : ℕ} {out : UnitLastOutcome k} (h : HalvesDegree G out) :
    LastCharge m G out := by
  cases out with
  | continuation g t tv G' ns M' => exact Or.inr h
  | completion => trivial
  | division => trivial

theorem signalStage_spec (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table) (m : ℕ)
    (ret : Fin 2) {R : CakeSlot} (hR : R.toSet ⊆ inp.anchorHost.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G') {w : Fin k}
    (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ))) (hsig : SigOK W inp ret R w sig)
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv zv rv : Fin k → ℝ} (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res))
    (hzv : ∀ i, zv i = (W i).val inp.Z.toSet) (hrv : ∀ i, rv i = (W i).val R.toSet)
    {ptbl : Fin k → Fin k → ℝ}
    (hret : Retained W G table (inp.postHold ret R G') ptbl (inp.M ret) (inp.R_res ++ [R])
      (t0post inp.mode k))
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    (hwR : 0 < (W w).val R.toSet) (hpos : ∀ i, 0 < cv i + rv i)
    (hshare : ∀ i j, |cv i / (cv i + rv i) - cv j / (cv j + rv j)| ≤ inp.mode.ω k) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (fundBud k G.numEdges)
      (signalStage G table inp ret R G' w sig cvl cv zv rv ptbl) := by
  have hk := inp.hk1
  have hpos' : ∀ i, 0 < (W i).val (slotListSet inp.R_res) + (W i).val R.toSet := fun i => by
    rw [← hcv, ← hrv]; exact hpos i
  have hshare' : ∀ i j, |(W i).val (slotListSet inp.R_res) /
      ((W i).val (slotListSet inp.R_res) + (W i).val R.toSet) -
      (W j).val (slotListSet inp.R_res) /
        ((W j).val (slotListSet inp.R_res) + (W j).val R.toSet)| ≤ inp.mode.ω k := fun i j => by
    rw [← hcv, ← hrv, ← hcv, ← hrv]; exact hshare i j
  cases sig with
  | none =>
      obtain ⟨rfl, hcal, hatt⟩ := hsig
      refine .pure ?_
      obtain ⟨hval, hlen⟩ := hv.c3Outcome_valid C hcal hR hG' hret hcvl hrv hzv hpos' hshare'
        hcover hatt
      exact ⟨hval, trivial, hlen⟩
  | some val =>
      obtain ⟨u, xv, yv⟩ := val
      obtain ⟨hret_eq, hxv, hyv, hext, hatt⟩ := hsig
      unfold signalStage
      dsimp only
      split_ifs with hfund
      · have key : ∀ e1v : Fin k → ℝ, (∀ a, e1v a = (W a).val (inp.ex1 ret).toSet) →
            ∀ e2v : Fin k → ℝ, (∀ a, e2v a = (W a).val (inp.ex2 ret).toSet) →
            ∀ bkv : Fin k → Fin k → ℝ, (∀ a t, ((a, t) ∈ G.edges ∨ (a, inp.d) ∈ G.edges) →
              bkv a t = (W a).val (inp.bk (t, 0)).toSet) →
            RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (payOpenBound k G.numEdges 2)
              ((fundedExchangeOpen (Nat.lt_of_lt_of_le Nat.zero_lt_one inp.hk1)
                (fundInput G table inp ret R G' u w cv rv xv yv e1v e2v bkv ptbl)).map
                  .exit) := by
          intro e1v he1v e2v he2v bkv hbkv
          have hext' : ∀ i, |yv i - xv i| ≤ inp.mode.Kinv k * rv i := fun i => by
            rw [hrv]; exact hext i
          have hatt' : inp.mode.Kinv k * rv w ≤ 2 * |yv w - xv w| := by rw [hrv]; exact hatt
          have hfund' : inp.mode.t_trig k * cv w ≤ |yv w - xv w| := hfund
          obtain ⟨hI, hfloor, hlen⟩ := hv.fundInput_on ret hR hG' hret hret_eq hcv hrv hxv hyv
            he1v he2v hbkv hpos (by rw [hrv]; exact hwR) hext' hatt' hfund'
          have hspec := fundedExchangeOpen_specOn W (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) _ hI
            hfloor hlen
          have htl := StoppedTwoLayouts.Valid.poolOrd_tail_len hv R (cv inp.rRef) (rv inp.rRef)
          refine (hspec.map fun out ⟨hval, hhalf, hrl⟩ => ?_).mono_budget ?_
          · exact payOpenBound_mono k _ (by
              change (inp.poolOrd R (cv inp.rRef) (rv inp.rRef)).tail.length + 1 ≤ 2
              omega)
          · refine ⟨hval, lastCharge_of_halves hhalf, hrl.trans ?_⟩
            change 1 + 2 * ((inp.poolOrd R (cv inp.rRef) (rv inp.rRef)).tail.length + 1) ≤ 10
            omega
        refine ((readAll_spec W (inp.ex1 ret)).bind fun e1v he1v =>
          (readAll_spec W (inp.ex2 ret)).bind fun e2v he2v =>
          ((readWhere_spec W (fun i t => (i, t) ∈ G.edges ∨ (i, inp.d) ∈ G.edges)
            (fun t => inp.bk (t, 0))).mono_budget (sum_readers_depot_le G inp.d hv.hd)).bind
            fun bkv hbkv => key e1v he1v e2v he2v bkv hbkv).mono_budget ?_
        unfold fundBud; omega
      · refine .pure ?_
        exact hv.calibrated_of_unfunded hcover hpos' hshare' hwR hatt (by rw [← hcv]; exact hfund)

end Stages

/-- The query budget from the anchor withdrawal on. -/
def anchorBud (k E : ℕ) : ℕ := 13 * k + 4 * E + fundBud k E

section Stages2

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {Mc : Fin k ≃ Fin k}
  {inp : StoppedTwoLayouts k}

lemma omega_ge_gap {k : ℕ} (hk : 1 ≤ k) (mo : AuditMode) : gapThr k ≤ mo.ω k := by
  rw [gapThr_eq]; unfold AuditMode.ω; exact ypow_anti hk (by norm_num)

theorem postStage_spec (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table) (m : ℕ)
    (ret : Fin 2) {R : CakeSlot} (hR : R.toSet ⊆ inp.anchorHost.toSet) {w : Fin k}
    (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ))) (hsig : SigOK W inp ret R w sig)
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv zv rv : Fin k → ℝ} (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res))
    (hzv : ∀ i, zv i = (W i).val inp.Z.toSet) (hrv : ∀ i, rv i = (W i).val R.toSet)
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    (hwR : 0 < (W w).val R.toSet) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition inp.hk1 (inp.shell ret) G')
    (hloss : ∀ i l, (i, l) ∈ G.edges →
      |anchorShiftNetLoss B W inp.ord inp.hk1 R.toSet (inp.sh ret) G' i l -
          1 / (k : ℝ) * B.normVal W i R.toSet| ≤
        6 * inp.mode.θ k * (cv i / B.rawBankVal i + B.normVal W i R.toSet)) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (2 * G.numEdges + fundBud k G.numEdges)
      (postStage G table inp ret R w sig cvl cv zv rv G') := by
  have hk := inp.hk1
  unfold postStage
  refine RWTree.Spec.bind (q₂ := G.numEdges + fundBud k G.numEdges)
    ((readWhere_spec W (fun i t => (i, t) ∈ G.edges) _).mono_budget (le_of_eq (sum_readers_eq G)))
    (fun oldv hold => ?_) |>.mono_budget (by omega)
  refine RWTree.Spec.bind (q₂ := fundBud k G.numEdges)
    ((readWhere_spec W (fun i t => (i, t) ∈ G.edges) _).mono_budget (le_of_eq (sum_readers_eq G)))
    (fun newv hnew => ?_)
  dsimp only
  have hptbl : ∀ i t, (i, t) ∈ G.edges →
      inp.tbl ret i t - oldv i t + newv i t - (if t = inp.d then rv i else 0) =
        (W i).val (slotListSet (inp.postHold ret R G' t)) :=
    fun i t hit => hv.ptbl_eq ret hR hG' (fun i t h => hold i t h) (fun i t h => hnew i t h) hrv i t hit
  have hRet := hv.post_retained C ret hR hG' (c0 := fun i => cv i / B.rawBankVal i)
    (fun i => by rw [hcv]) hloss hcover hptbl
  split
  · rename_i o heq
    refine .pure ?_
    refine poolExit_valid hk m inp hRet (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (omega_ge_gap hk _) heq
    · simp only [List.map_append, List.map_cons, List.map_nil, hcvl, hrv]
    · rw [hv.val_pool hR, hcv, hrv]
    · rw [Finset.sum_filter, sum_ite_lt_get_append (fun S : CakeSlot => (W i).val S.toSet) inp.R_res [R],
        hv.res_val, hcv]
  · rename_i heq
    obtain ⟨hne, hsh⟩ := poolExit_none heq
    have hpos : ∀ i, 0 < cv i + rv i := fun i => by
      have h0 : 0 ≤ cv i + rv i := by
        rw [hcv, hrv]; exact add_nonneg ((W i).val_nonneg _) ((W i).val_nonneg _)
      exact lt_of_le_of_ne h0 (Ne.symm (hne i))
    exact signalStage_spec C hv m ret hR hG' sig hsig hcvl hcv hzv hrv hRet hcover hwR hpos hsh

theorem a2Stage_spec (hv : inp.Valid W B G table) (m : ℕ) (ret : Fin 2) {R : CakeSlot}
    (hR : R.toSet ⊆ inp.anchorHost.toSet) {w : Fin k}
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv rv : Fin k → ℝ} (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res))
    (hrv : ∀ i, rv i = (W i).val R.toSet)
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val R.toSet)
    (hwR : 0 < (W w).val R.toSet) {Q : CakeSlot} (hQ : Q.toSet ⊆ (inp.shell ret).toSet)
    (hRQ : Disjoint R.toSet Q.toSet) {wt : ℝ} (hwt : 0 < wt) (hwt1 : wt ≤ 1)
    (hwQ : (W w).val Q.toSet = wt * (W w).val R.toSet) {i' : Fin k}
    (hfail : inp.mode.θ k * ((W i').val (slotListSet inp.R_res) + (W i').val R.toSet +
      (W i').val Q.toSet) < |(W i').val Q.toSet - wt * (W i').val R.toSet|) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (5 * k)
      (a2Stage G table inp ret R w cvl cv rv Q i') := by
  unfold a2Stage
  refine ((readAll_spec W Q).bind fun qv hqv => (readAll_spec W _).bind fun av hav =>
    (readAll_spec W _).bind fun Tv hTv => (readAll_spec W _).bind fun bRv hbR =>
    (readAll_spec W _).bind (q₂ := 0) fun bQv hbQ => .pure ?_).mono_budget (by omega)
  obtain ⟨hval, hlen⟩ := hv.a2Leaf_valid ret hR hQ hRQ hcover hwt hwt1 hwQ hwR hfail hcvl hcv hrv
    hqv hav hTv hbR hbQ
  exact ⟨hval, trivial, hlen⟩

theorem anchorStage_spec (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table) (m : ℕ)
    (ret : Fin 2) (w : Fin k) (bmax : ℝ) (sig : Option (Fin k × (Fin k → ℝ) × (Fin k → ℝ)))
    (hsig : SigOK W inp ret (inp.anchorHost.prefixAt bmax) w sig)
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv zv : Fin k → ℝ} (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res))
    (hzv : ∀ i, zv i = (W i).val inp.Z.toSet)
    (hcover : ∀ i, DhTrue W B inp i * B.rawBankVal i ≤
      inp.mode.Kinv k * (W i).val (inp.anchorHost.prefixAt bmax).toSet)
    (hwR : 0 < (W w).val (inp.anchorHost.prefixAt bmax).toSet)
    (hfit : (W w).val (inp.anchorHost.prefixAt bmax).toSet ≤ Fv k / (100 * k) * B.rawBankVal w) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (anchorBud k G.numEdges)
      (anchorStage B G table Mc inp ret w bmax sig cvl cv zv) := by
  classical
  have hk := inp.hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set R := inp.anchorHost.prefixAt bmax with hRdef
  have hR : R.toSet ⊆ inp.anchorHost.toSet := inp.anchorHost.prefixAt_subset bmax
  have hE : ∀ i, 0 < B.rawBankVal i := fun i => B.hRawPos i
  have hF : 0 < Fv k := ypow_pos hk 3
  unfold anchorStage
  dsimp only
  refine RWTree.Spec.bind (q₂ := k + (11 * k + 4 * G.numEdges + fundBud k G.numEdges))
    (readAll_spec W R) (fun rv hrv => ?_) |>.mono_budget (by unfold anchorBud; omega)
  refine RWTree.Spec.bind (q₂ := 11 * k + 4 * G.numEdges + fundBud k G.numEdges)
    (readBy_spec W w (inp.sh ret)) (fun sv hsv => ?_)
  split_ifs with hs
  · -- a short shell grant separates the attainer from the reference buyer
    set s := Classical.choose hs
    obtain ⟨-, hlt⟩ := Classical.choose_spec hs
    refine ((unitMeasured_spec' C m (inp.sh ret s) w inp.rRef ?_).map fun out h => h).mono_budget
      (by omega)
    rw [nv_eq C, nv_eq C, hv.shellRef ret s, mul_div_cancel_right₀ _ (hE _).ne']
    rw [hsv s] at hlt
    have h3 : gapThr k ≤ 3 * Fv k / (4 * k) := by
      rw [gapThr_eq]
      unfold Fv
      have h1 : (k : ℝ) * ypow k 4 = ypow k 3 / 1000 := k_ypow_succ hk 3
      rw [le_div_iff₀ (by positivity)]
      have h2 : ypow k 19000 ≤ ypow k 4 := ypow_anti hk (by norm_num)
      have hy := (ypow_pos hk 19000).le
      nlinarith
    have hnn : 0 ≤ (W w).val (inp.sh ret s).toSet / B.rawBankVal w :=
      div_nonneg ((W w).val_nonneg _) (hE w).le
    rw [abs_sub_comm, abs_of_pos (by
      have : Fv k / (4 * k) < Fv k / k := div_lt_div_of_pos_left hF hk0 (by linarith)
      linarith)]
    have : 3 * Fv k / (4 * k) = Fv k / k - Fv k / (4 * k) := by field_simp; ring
    linarith
  · -- Lemma C.4
    push Not at hs
    have hShell : ∀ t : Fin k, 0 < t.val → Fv k / (4 * k) ≤ B.normVal W w (inp.sh ret t).toSet := by
      intro t ht
      rw [nv_eq C, ← hsv t]; exact hs t ht
    have hDisj : Disjoint R.toSet (inp.shell ret).toSet := (hv.anchor_disj_shell ret).mono_left hR
    have hRu : 0 < B.normVal W w R.toSet := by rw [nv_eq C]; exact div_pos hwR (hE w)
    have hRle : B.normVal W w R.toSet ≤ Fv k / (100 * k) := by
      rw [nv_eq C, div_le_iff₀ (hE w)]; exact hfit
    have hθ := theta_pos hk inp.mode
    have hθ3 : inp.mode.θ k ≤ 1 / 3 := by
      have := theta_le_y82 hk inp.mode
      have := ypow_le_one hk 82
      have := ypow_succ_le hk (c := 1000) (by norm_num) le_rfl 81
      have := ypow_le_one hk 81
      linarith
    have hc4 := withdrawAnchorMemo_spec inp.hk1 B W G inp.ord (inp.shell ret) (inp.sh ret)
      (inp.hPart ret) hDisj (u := w) (F := Fv k) (θ := inp.mode.θ k)
      (valR := fun i => rv i / B.rawBankVal i) (c0 := fun i => cv i / B.rawBankVal i) hF
      (fun i => by rw [nv_eq C, hrv]) hRu hRle hShell
      (fun i => div_nonneg (by rw [hcv]; exact (W i).val_nonneg _) (hE i).le) hθ hθ3
    have hc4b : 2 * (∑ l : Fin k, ((G.readers l).image B.buyerIdx).card) + 2 * k ≤
        2 * G.numEdges + 2 * k := by
      have : (∑ l : Fin k, ((G.readers l).image B.buyerIdx).card) ≤ G.numEdges := by
        rw [← G.sum_titleDeg]; exact Finset.sum_le_sum fun l _ => Finset.card_image_le
      omega
    refine (RWTree.Spec.bind (q₂ := 5 * k + 2 * G.numEdges + fundBud k G.numEdges)
      (hc4.mono_budget hc4b) fun out hout => ?_).mono_budget (by omega)
    cases out with
    | passed G' =>
        obtain ⟨hG', hloss, -⟩ := hout
        exact (postStage_spec C hv m ret hR sig hsig hcvl hcv hzv hrv hcover hwR hG' hloss).mono_budget
          (by omega)
    | failed t Q wt i' =>
        obtain ⟨-, hQt, hRQ, -, hwt, hwt1, -, hwQ, -, hfail, -⟩ := hout
        have hQ : Q.toSet ⊆ (inp.shell ret).toSet := hQt.trans ((inp.hPart ret).subset_shell t)
        have hwQ' : (W w).val Q.toSet = wt * (W w).val R.toSet := by
          rw [nv_eq C, nv_eq C, ← mul_div_assoc, div_left_inj₀ (hE w).ne'] at hwQ
          exact hwQ
        have hfail' : inp.mode.θ k * ((W i').val (slotListSet inp.R_res) + (W i').val R.toSet +
            (W i').val Q.toSet) < |(W i').val Q.toSet - wt * (W i').val R.toSet| := by
          rw [nv_eq C, nv_eq C, hcv] at hfail
          have he := hE i'
          have e1 : (W i').val (slotListSet inp.R_res) / B.rawBankVal i' +
              (W i').val R.toSet / B.rawBankVal i' + (W i').val Q.toSet / B.rawBankVal i' =
              ((W i').val (slotListSet inp.R_res) + (W i').val R.toSet + (W i').val Q.toSet) /
                B.rawBankVal i' := by field_simp
          have e2 : (W i').val Q.toSet / B.rawBankVal i' - wt * ((W i').val R.toSet / B.rawBankVal i') =
              ((W i').val Q.toSet - wt * (W i').val R.toSet) / B.rawBankVal i' := by field_simp
          rw [e1, e2, abs_div, abs_of_pos he, mul_div_assoc', div_lt_div_iff_of_pos_right he] at hfail
          exact hfail
        exact (a2Stage_spec hv m ret hR hcvl hcv hrv hcover hwR hQ hRQ hwt hwt1 hwQ' hfail').mono_budget
          (by omega)

end Stages2

/-- The query budget of the anchor marks onwards. -/
def markBud (k E : ℕ) : ℕ := 9 * k + anchorBud k E

/-- The constant of the query bound. -/
def C_f5_unit : ℕ := 100

section NumericsQ

variable {k : ℕ} (hk : 1 ≤ k) (inp : StoppedTwoLayouts k)
include hk

lemma exThr_pos : 0 < inp.exThr := by
  unfold StoppedTwoLayouts.exThr Fv
  have := ypow_pos hk 3; have := kinv_pos hk inp.mode
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma exThr_gap : gapThr k ≤ inp.exThr / 4 := by
  unfold StoppedTwoLayouts.exThr Fv AuditMode.Kinv
  rw [gapThr_eq, ← ypow_add]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) * ypow k 19000 = ypow k 18999 / 1000 := k_ypow_succ hk 18999
  have h2 : ypow k 18999 ≤ ypow k (3 + inp.mode.kExp) := ypow_anti hk (by have := inp.mode.kExp_le; omega)
  have h3 := (ypow_pos hk 18999).le
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma exThr_fit {Dh E : ℝ} (hE : 0 < E) (hD : Dh ≤ inp.exThr) :
    Dh * E / inp.mode.Kinv k ≤ Fv k / (100 * k) * E := by
  have hK := kinv_pos hk inp.mode
  rw [div_le_iff₀ hK]
  unfold StoppedTwoLayouts.exThr at hD
  have : Fv k / (100 * k) * E * inp.mode.Kinv k = (Fv k * inp.mode.Kinv k / (100 * k)) * E := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hD hE.le

lemma F100_le (E : ℝ) (hE : 0 ≤ E) : Fv k / (100 * k) * E ≤ Fv k / 2 * E := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hF := (ypow_pos hk 3).le
  refine mul_le_mul_of_nonneg_right ?_ hE
  unfold Fv
  exact div_le_div_of_nonneg_left hF (by norm_num) (by linarith)

end NumericsQ

section Stages3

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {Mc : Fin k ≃ Fin k}
  {inp : StoppedTwoLayouts k}

/-- A signed pair of equal reference value separates row `i` from the reference buyer by half its
signal. -/
lemma pair_gap {X Y : CakeSlot} {i r : Fin k}
    (href : (W r).val X.toSet = (W r).val Y.toSet) {g : ℝ}
    (hg : g < |((W i).val Y.toSet - (W i).val X.toSet) / B.rawBankVal i|) :
    g / 2 ≤ |(W i).val X.toSet / B.rawBankVal i - (W r).val X.toSet / B.rawBankVal r| ∨
      g / 2 ≤ |(W i).val Y.toSet / B.rawBankVal i - (W r).val Y.toSet / B.rawBankVal r| := by
  by_contra h
  push Not at h
  have e : ((W i).val Y.toSet - (W i).val X.toSet) / B.rawBankVal i =
      ((W i).val Y.toSet / B.rawBankVal i - (W r).val Y.toSet / B.rawBankVal r) -
        ((W i).val X.toSet / B.rawBankVal i - (W r).val X.toSet / B.rawBankVal r) := by
    rw [href, sub_div]; ring
  rw [e] at hg
  have := abs_sub _ _ |>.trans_lt' hg
  linarith [h.1, h.2, abs_sub ((W i).val Y.toSet / B.rawBankVal i - (W r).val Y.toSet / B.rawBankVal r)
    ((W i).val X.toSet / B.rawBankVal i - (W r).val X.toSet / B.rawBankVal r)]

end Stages3

section Stages4

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {Mc : Fin k ≃ Fin k}
  {inp : StoppedTwoLayouts k}

theorem markStage_spec (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table) (m : ℕ)
    {cvl : Fin k → List ℝ} (hcvl : ∀ i, cvl i = inp.R_res.map fun S => (W i).val S.toSet)
    {cv zv : Fin k → ℝ} (hcv : ∀ i, cv i = (W i).val (slotListSet inp.R_res))
    (hzv : ∀ i, zv i = (W i).val inp.Z.toSet) {Dh p : Fin k → ℝ}
    (hp : ∀ i, p i = pTrue W B inp i) (hDh : ∀ i, Dh i = max (inp.D i) (p i))
    (hnx : ∀ i, Dh i ≤ inp.exThr) (hne : ∃ i, Dh i ≠ 0) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (markBud k G.numEdges)
      (markStage B G table Mc inp cvl cv zv Dh p) := by
  classical
  have hk := inp.hk1
  have hE : ∀ i, 0 < B.rawBankVal i := fun i => B.hRawPos i
  have hK := kinv_pos hk inp.mode
  set H := inp.anchorHost
  set l := H.leftEnd
  have hDhT : ∀ i, Dh i = DhTrue W B inp i := fun i => by rw [hDh, hp]; rfl
  have hDh0 : ∀ i, 0 ≤ Dh i := fun i => by rw [hDh]; exact le_max_of_le_left (hv.D_nn i)
  -- the marks fit the anchor host
  have hfitH : ∀ i {g : ℝ}, 0 ≤ g → g ≤ inp.exThr → g * B.rawBankVal i / inp.mode.Kinv k ≤
      (W i).val H.toSet := by
    intro i g _ hg
    exact (exThr_fit hk inp (hE i) hg).trans ((F100_le hk _ (hE i).le).trans (hv.anchorF i))
  have htgt : ∀ (g : Fin k → ℝ), (∀ i, 0 ≤ g i) → (∀ i, g i ≤ inp.exThr) → ∀ i,
      0 ≤ g i * B.rawBankVal i / inp.mode.Kinv k ∧
        g i * B.rawBankVal i / inp.mode.Kinv k ≤ (W i).val (Set.Icc l 1) := by
    intro g h0 h1 i
    exact ⟨by have := h0 i; have := hE i; positivity,
      (hfitH i (h0 i) (h1 i)).trans (val_Icc_le_of_sub (W i) H)⟩
  unfold markStage
  refine RWTree.Spec.bind (q₂ := 8 * k + anchorBud k G.numEdges)
    (markAll_spec W H.hLeft (H.hLe.trans H.hRight) _ (htgt Dh hDh0 hnx)) (fun b hb => ?_)
    |>.mono_budget (by unfold markBud; omega)
  set u := argmaxF hk b with hu
  have hbu : ∀ i, b i ≤ b u := fun i => le_argmaxF hk b i
  have htgt_le : ∀ i, Dh i * B.rawBankVal i / inp.mode.Kinv k ≤ (W i).val H.toSet :=
    fun i => hfitH i (hDh0 i) (hnx i)
  -- every row is covered by the prefix at any point past its mark
  have hcov : ∀ bmax, b u ≤ bmax → ∀ i,
      DhTrue W B inp i * B.rawBankVal i ≤ inp.mode.Kinv k * (W i).val (H.prefixAt bmax).toSet := by
    intro bmax hb' i
    have h := le_val_prefixAt_of_cut (W i) H (hb i).1 ((hbu i).trans hb') (hb i).2.2.1 (htgt_le i)
    rw [← hDhT, ← div_le_iff₀' hK]; exact h
  -- the attainer's mark is positive
  have hupos : 0 < Dh u * B.rawBankVal u / inp.mode.Kinv k := by
    obtain ⟨i, hi⟩ := hne
    have hti : 0 < Dh i * B.rawBankVal i / inp.mode.Kinv k := by
      have := lt_of_le_of_ne (hDh0 i) (Ne.symm hi); have := hE i; positivity
    have hbi : l < b i := by
      rcases (hb i).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have := (hb i).2.2.1
        rw [← h, Set.Icc_self, (W i).val_singleton] at this
        linarith
    have hbu' : l < b u := hbi.trans_le (hbu i)
    rcases (show 0 ≤ Dh u * B.rawBankVal u / inp.mode.Kinv k by
      have := hDh0 u; have := hE u; positivity).lt_or_eq with h | h
    · exact h
    · exfalso; have := (hb u).2.2.2 h.symm; linarith
  have hRu : (W u).val (H.prefixAt (b u)).toSet = Dh u * B.rawBankVal u / inp.mode.Kinv k :=
    val_prefixAt_of_cut (W u) H (hb u).1 (hb u).2.2.1 (htgt_le u)
  simp only []
  split_ifs with hsg
  · -- a signed attainer
    have hDu : Dh u = inp.D u := by rw [hDh]; exact max_eq_left hsg
    refine RWTree.Spec.bind (q₂ := 7 * k + anchorBud k G.numEdges)
      (readAll_spec W (inp.X u)) (fun xv hxv => ?_) |>.mono_budget (by omega)
    refine RWTree.Spec.bind (q₂ := 6 * k + anchorBud k G.numEdges)
      (readAll_spec W (inp.Y u)) (fun yv hyv => ?_) |>.mono_budget (by omega)
    split_ifs with hz
    · -- an excessive signed discrepancy
      obtain hzi := Classical.choose_spec hz
      refine (pickMeasured_spec C m _ _ _ _ ?_).mono_budget (by omega)
      rw [hxv, hyv] at hzi
      have hg := pair_gap (hv.pairRef u) hzi
      have hgap := exThr_gap hk inp
      have hxp := exThr_pos hk inp
      rcases hg with h | h
      · exact Or.inl ((by linarith : gapThr k ≤ inp.exThr / 2).trans h)
      · exact Or.inr ((by linarith : gapThr k ≤ inp.exThr / 2).trans h)
    · push Not at hz
      have hz0 : ∀ i, 0 ≤ |(yv i - xv i) / B.rawBankVal i| := fun i => abs_nonneg _
      refine RWTree.Spec.bind (q₂ := anchorBud k G.numEdges)
        (markAll_spec W H.hLeft (H.hLe.trans H.hRight) _ (htgt _ hz0 hz)) (fun b' hb' => ?_)
        |>.mono_budget (by omega)
      set u' := argmaxF hk b'
      have hbu' : ∀ i, b' i ≤ b' u' := fun i => le_argmaxF hk b' i
      have htgt'_le : ∀ i, |(yv i - xv i) / B.rawBankVal i| * B.rawBankVal i / inp.mode.Kinv k ≤
          (W i).val H.toSet := fun i => hfitH i (hz0 i) (hz i)
      have habs : ∀ i, |(yv i - xv i) / B.rawBankVal i| * B.rawBankVal i = |yv i - xv i| := by
        intro i; rw [abs_div, abs_of_pos (hE i), div_mul_cancel₀ _ (hE i).ne']
      set bmax := max (b u) (b' u')
      have hext : ∀ i, |yv i - xv i| ≤ inp.mode.Kinv k * (W i).val (H.prefixAt bmax).toSet := by
        intro i
        have h := le_val_prefixAt_of_cut (W i) H (b' := bmax) (hb' i).1
          ((hbu' i).trans (le_max_right (b u) (b' u'))) (hb' i).2.2.1 (htgt'_le i)
        rw [habs, div_le_iff₀' hK] at h; exact h
      by_cases hlt : b u < b' u'
      · -- the extension's mark ends the anchor
        have hbm : bmax = b' u' := max_eq_right hlt.le
        have hR' : (W u').val (H.prefixAt bmax).toSet =
            |(yv u' - xv u') / B.rawBankVal u'| * B.rawBankVal u' / inp.mode.Kinv k := by
          rw [hbm]; exact val_prefixAt_of_cut (W u') H (hb' u').1 (hb' u').2.2.1 (htgt'_le u')
        have hpos' : 0 < (W u').val (H.prefixAt bmax).toSet := by
          rw [hR']
          rcases (show 0 ≤ |(yv u' - xv u') / B.rawBankVal u'| * B.rawBankVal u' /
              inp.mode.Kinv k by have := hE u'; positivity).lt_or_eq with h | h
          · exact h
          · exfalso
            have := (hb' u').2.2.2 h.symm
            have := (hb u).1
            linarith
        have hw : (if b u < b' u' then u' else u) = u' := by simp [hlt]
        rw [hw]
        refine anchorStage_spec C hv m _ u' bmax (some (u, xv, yv))
          ⟨rfl, hxv, hyv, hext, ?_⟩ hcvl hcv hzv (hcov bmax (le_max_left _ _)) hpos' ?_
        · rw [hR', habs, mul_div_cancel₀ _ hK.ne']
          have := abs_nonneg (yv u' - xv u'); linarith
        · rw [hR']; exact exThr_fit hk inp (hE u') (hz u')
      · -- the original mark ends the anchor
        push Not at hlt
        have hbm : bmax = b u := max_eq_left hlt
        have hw : (if b u < b' u' then u' else u) = u := by simp [not_lt.mpr hlt]
        rw [hw]
        have hR' : (W u).val (H.prefixAt bmax).toSet = Dh u * B.rawBankVal u / inp.mode.Kinv k := by
          rw [hbm]; exact hRu
        refine anchorStage_spec C hv m _ u bmax (some (u, xv, yv))
          ⟨rfl, hxv, hyv, hext, ?_⟩ hcvl hcv hzv (hcov bmax (le_max_left _ _)) (hR' ▸ hupos) ?_
        · rw [hR', mul_div_cancel₀ _ hK.ne', hDu, hxv, hyv]
          exact hv.pairD u
        · rw [hR']; exact exThr_fit hk inp (hE u) (hnx u)
  · -- the auxiliary attainer
    push Not at hsg
    have hDu : Dh u = p u := by rw [hDh]; exact max_eq_right hsg.le
    have hcal : inp.calPassed = false := by
      by_contra h
      have h' : inp.calPassed = true := by simpa using h
      have : p u = 0 := by rw [hp]; unfold pTrue; rw [h']; rfl
      have := hv.D_nn u
      linarith
    refine (anchorStage_spec C hv m 0 u (b u) none ⟨rfl, hcal, ?_⟩ hcvl hcv hzv
      (hcov (b u) le_rfl) (hRu ▸ hupos) ?_).mono_budget (by omega)
    · rw [hRu, mul_div_cancel₀ _ hK.ne', hDu, hp]
      unfold pTrue; rw [hcal]
      simp only [Bool.false_eq_true, ite_false]
      rw [div_mul_cancel₀ _ (hE u).ne']
    · rw [hRu]; exact exThr_fit hk inp (hE u) (hnx u)

/-- **The decision table on the unit slot.** Every run returns a valid outcome with its charge and at
most `10` recorded slots, or reaches the calibrated exit, within
`C_f5_unit (|G| + k m + k)` queries. -/
theorem runUnitF5Audit_spec (C : InnerCtx W B G table Mc) (hv : inp.Valid W B G table) (m : ℕ) :
    RWTree.Spec W (F5UnitResult.Sem W B G table m inp) (C_f5_unit * (G.numEdges + k * m + k))
      (runUnitF5Audit B G table Mc inp) := by
  classical
  have hk := inp.hk1
  have hE : ∀ i, 0 < B.rawBankVal i := fun i => B.hRawPos i
  have hlenR : k * inp.R_res.length ≤ k := by
    rcases hv.hres with h | h <;> rw [h] <;> simp
  unfold runUnitF5Audit
  refine RWTree.Spec.bind (q₂ := k + markBud k G.numEdges)
    ((readSlots_spec W inp.R_res).mono_budget hlenR) (fun cvl hcvl => ?_) |>.mono_budget (by
      unfold markBud anchorBud fundBud payOpenBound C_f5_unit
      have : 0 ≤ k * m := Nat.zero_le _
      nlinarith)
  refine RWTree.Spec.bind (q₂ := markBud k G.numEdges) (readAll_spec W inp.Z) (fun zv hzv => ?_)
  dsimp only
  have hcv : ∀ i, (cvl i).sum = (W i).val (slotListSet inp.R_res) := fun i => by
    rw [hcvl, hv.res_val]
  have hp : ∀ i, pDem inp.calPassed zv (fun i => (cvl i).sum) B.rawBankVal i =
      pTrue W B inp i := fun i => by unfold pDem pTrue; simp only [hcv, hzv]
  split_ifs with hx hpD hall
  · -- an excessive signed discrepancy
    set i := Classical.choose hx
    have hi := Classical.choose_spec hx
    refine (pickMeasured_spec C m _ _ _ _ ?_).mono_budget (by unfold markBud; omega)
    have hDi : inp.exThr < inp.D i := by
      have : max (inp.D i) (pDem inp.calPassed zv (fun i => (cvl i).sum) B.rawBankVal i) =
          inp.D i := max_eq_left hpD
      rw [this] at hi; exact hi
    have hzi : inp.exThr / 2 < |((W i).val (inp.Y i).toSet - (W i).val (inp.X i).toSet) /
        B.rawBankVal i| := by
      have h1 := hv.pairD i
      rw [abs_div, abs_of_pos (hE i), lt_div_iff₀ (hE i)]
      have := hE i
      nlinarith
    have hg := pair_gap (hv.pairRef i) hzi
    have hgap := exThr_gap hk inp
    have hxp := exThr_pos hk inp
    rcases hg with h | h
    · exact Or.inl ((by linarith : gapThr k ≤ inp.exThr / 2 / 2).trans h)
    · exact Or.inr ((by linarith : gapThr k ≤ inp.exThr / 2 / 2).trans h)
  · -- an excessive calibration demand
    set i := Classical.choose hx
    have hi := Classical.choose_spec hx
    push Not at hpD
    refine (pickMeasured_spec C m _ _ _ _ ?_).mono_budget (by unfold markBud; omega)
    have hcal : inp.calPassed = false := by
      by_contra h
      have h' : inp.calPassed = true := by simpa using h
      unfold pDem at hpD
      rw [h'] at hpD; simp only [ite_true] at hpD
      linarith [hv.D_nn i]
    obtain ⟨hres, -, -, haZ, -, -⟩ := hv.cal hcal
    have hpi : inp.exThr < |zv i - (cvl i).sum| / B.rawBankVal i := by
      have : max (inp.D i) (pDem inp.calPassed zv (fun i => (cvl i).sum) B.rawBankVal i) =
          |zv i - (cvl i).sum| / B.rawBankVal i := by
        rw [max_eq_right hpD.le]; unfold pDem; rw [hcal]; rfl
      rw [this] at hi; exact hi
    rw [hzv, hcv, hres, slotListSet_singleton] at hpi
    have hcC : (W inp.calAtt).val inp.C0.toSet = (W inp.calAtt).val inp.Z.toSet := haZ.symm
    by_contra hcon
    push Not at hcon
    have hgap := exThr_gap hk inp
    have e : ((W i).val inp.Z.toSet - (W i).val inp.C0.toSet) / B.rawBankVal i =
        ((W i).val inp.Z.toSet / B.rawBankVal i -
          (W inp.calAtt).val inp.Z.toSet / B.rawBankVal inp.calAtt) -
        ((W i).val inp.C0.toSet / B.rawBankVal i -
          (W inp.calAtt).val inp.C0.toSet / B.rawBankVal inp.calAtt) := by
      rw [hcC, sub_div]; ring
    have h3 : |((W i).val inp.Z.toSet - (W i).val inp.C0.toSet) / B.rawBankVal i| ≤
        |(W i).val inp.Z.toSet / B.rawBankVal i -
          (W inp.calAtt).val inp.Z.toSet / B.rawBankVal inp.calAtt| +
        |(W i).val inp.C0.toSet / B.rawBankVal i -
          (W inp.calAtt).val inp.C0.toSet / B.rawBankVal inp.calAtt| := by
      rw [e]; exact abs_sub _ _
    rw [abs_div, abs_of_pos (hE i)] at h3
    have := exThr_pos hk inp
    linarith [hcon.1, hcon.2]
  · -- an empty anchor
    have hzero : ∀ i, DhTrue W B inp i = 0 := fun i => by
      have := hall i; unfold DhTrue; rw [← hp i]; exact this
    have hret := hv.empty_retained hzero
    split
    · rename_i o heq
      refine .pure (poolExit_valid hk m inp hret (fun i => hcvl i) (fun i => (hcv i)) (fun i => ?_)
        (omega_ge_gap hk _) heq)
      rw [Finset.filter_true_of_mem (fun r _ => r.isLt),
        sum_fin_get_eq_map_sum inp.R_res (fun S => (W i).val S.toSet), hv.res_val, hcv]
    · rename_i heq
      obtain ⟨hne, -⟩ := poolExit_none heq
      refine .pure (hv.calibrated_of_empty hzero fun i => ?_)
      rw [← hcv]
      have h0 : 0 ≤ (cvl i).sum := by rw [hcv]; exact (W i).val_nonneg _
      exact lt_of_le_of_ne h0 (Ne.symm (hne i))
  · -- the anchor marks
    push Not at hx hall
    exact markStage_spec C hv m hcvl hcv hzv hp (fun _ => rfl) hx hall

end Stages4


end LeanCubic.UpperBound.OracleLastF5Audit
