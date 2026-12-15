import LeanCubic.UpperBound.OracleBridge
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2

/-!
# The last scale, step 2b: the non-fine branches of the Section F.4 state

This module handles every constructor of `OracleLastStep1.CalibratedLastState` except `.fine`, which
`OracleLastStep2c` handles, for the direct last-scale trial (Lemma C.5 at `j₀ = H + 1`). The branches
run on the unit slot `(0, 1]` under the restricted profile of the remaining chart, return a
`UnitLastOutcome`, and read only open grants.

## Main results

* `runDiscrepant_spec`: a failed stock test gives a measured division on `(0, 1]`, split into three
  slots around the failing slot (`3 k` queries).
* `runExcess_spec`: when a buyer reads the calibration host below the reserve, the reserve separates
  this buyer from a cutoff attainer by `F - δ_raw - 2 δ_raw / q ≥ (1000 k)^{-19000}`, which gives a
  measured division (`3 k` queries).
* `graphExitUnit_valid`: a non-elementary graph divides at once.
* `runNullReserve_spec` and `runEqual_spec`: after the completion step, a null division on the
  reserve, or an exact completion for equal stock.
* `runComparable_spec`: the completion step holds the arms of the foreground pairs at their
  Lemma C.2 sites. `SitesProp` gives the orientation and a matching supported by minimum subsidies,
  and the reserve pays for the designated edges through `payClosedComparisonsSlot` (Lemma A.3 with
  open readings only). A verified payment gives a continuation that deletes at least
  `min(m, max deg) / 32` incidences, or a graph division. A failed payment gives a measured division
  on the reserve: the failing piece has at most two slots (`payClosed_shape`), and
  `bestDiscrepantSlot` narrows it to one.
* `runNonFineCalibrated` and `runNonFineCalibrated_spec`: the dispatcher, lifted to the remaining
  chart. It returns an outcome satisfying `UnitLastOutcome.Valid` on `(0, 1]` under
  `remProfile V buyers st.rem`, with the charge `LastCharge` on continuations, within
  `C_2b F (|G| + k m + k)` queries.

## The completion step is an interface

The `.nullReserve`, `.equal` and `.comparable` branches first complete the complement of the reserve
and of the placed arms, to precision `(1000 k)^{-16}` of each row's reserve value. This is the
fixed-placement layout of Section F.4 followed by the Section F.5 audit up to its calibrated exit,
with the anchor, the rebalancing, the window tests and the funded exchange. None of these exist yet
as verified query trees, so the step enters as the structure `CalibratedFiller`, whose `spec` field
states what the audit provides. Its exits may include funded-exchange continuations, which is why
`LastCharge` also allows a title whose degree halves.
-/

namespace LeanCubic.UpperBound.OracleLastStep2b

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part A: Constants -/

/-- The measured-gap threshold `(1000 k)^{-19000}` of `UnitEvidence.Valid`. -/
noncomputable def gapThr (k : ℕ) : ℝ := (1000 * (k : ℝ)) ^ (-(19000 : ℤ))

/-- The precision of the completion step: `(1000 k)^{-16}` of the reserve. -/
noncomputable def fillTol (k : ℕ) : ℝ := ((1000 * (k : ℝ)) ^ 16)⁻¹

/-- The power `(1000 k)^{-a}`, with the exponent kept as an argument. -/
noncomputable def ypow (k a : ℕ) : ℝ := ((1000 * (k : ℝ))⁻¹) ^ a

lemma ypow_add (k a b : ℕ) : ypow k (a + b) = ypow k a * ypow k b := by
  unfold ypow; rw [pow_add]

lemma ypow_one (k : ℕ) : ypow k 1 = (1000 * (k : ℝ))⁻¹ := by
  unfold ypow; rw [pow_one]

lemma gapThr_eq (k : ℕ) : gapThr k = ypow k 19000 := by
  unfold gapThr ypow; rw [zpow_neg, zpow_ofNat, inv_pow]

lemma fillTol_eq (k : ℕ) : fillTol k = ypow k 16 := by
  unfold fillTol ypow; rw [inv_pow]

lemma tauParam_eq_ypow (k : ℕ) : tauParam k = ypow k 12 := by
  rw [tauParam_eq, ypow, inv_pow]

lemma tau0_eq_ypow (k : ℕ) : tau_0_tol 35 k = ypow k 35 := by
  unfold tau_0_tol; rw [N_prec_eq]; rfl

lemma F_eq_ypow (k : ℕ) : stockSlotValF k = ypow k 3 := by
  rw [stockSlotValF_eq_inv_cube, ypow, inv_pow]

lemma lastDelta_eq_ypow (k : ℕ) : lastDelta k = ypow k 8300 := by
  unfold lastDelta xBase ypow; rw [← pow_mul]

lemma lastEta_eq_ypow (k : ℕ) : lastEta k = ypow k 1411 := by
  unfold lastEta xBase ypow; rw [← pow_mul]

lemma lastQ_eq_ypow (k : ℕ) : lastQ k = ypow k 498 := by
  unfold lastQ xBase ypow; rw [← pow_mul]

lemma ypow_def (k a : ℕ) : ypow k a = ((1000 * (k : ℝ))⁻¹) ^ a := rfl

lemma inv_pow_eq_ypow (k a : ℕ) : 1 / (1000 * (k : ℝ)) ^ a = ypow k a := by
  rw [ypow_def, one_div, inv_pow]

attribute [irreducible] ypow gapThr fillTol

section Numeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma yB_pos : 0 < ypow k 1 := by
  rw [ypow_one]; have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma yB_le : ypow k 1 ≤ 1 / 1000 := by
  rw [ypow_one]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith

lemma k_mul_yB : (k : ℝ) * ypow k 1 = 1 / 1000 := by
  rw [ypow_one]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

lemma ypow_pos (a : ℕ) : 0 < ypow k a := by
  have h := yB_pos hk
  rw [ypow_one] at h
  unfold ypow; positivity

lemma ypow_anti {a b : ℕ} (hab : a ≤ b) : ypow k b ≤ ypow k a := by
  have h0 := (yB_pos hk).le
  have h1 := (yB_le hk).trans (by norm_num : (1 : ℝ) / 1000 ≤ 1)
  rw [ypow_one] at h0 h1
  unfold ypow
  exact pow_le_pow_of_le_one h0 h1 hab

lemma gapThr_pos : 0 < gapThr k := by rw [gapThr_eq]; exact ypow_pos hk _

lemma fillTol_pos : 0 < fillTol k := by rw [fillTol_eq]; exact ypow_pos hk _

lemma fillTol_le_tauParam : fillTol k ≤ tauParam k := by
  rw [fillTol_eq, tauParam_eq_ypow]; exact ypow_anti hk (by norm_num)

lemma tau0_le_tauParam : tau_0_tol 35 k ≤ tauParam k := by
  rw [tau0_eq_ypow, tauParam_eq_ypow]; exact ypow_anti hk (by norm_num)

lemma gapThr_le_lastDelta : gapThr k ≤ lastDelta k := by
  rw [gapThr_eq, lastDelta_eq_ypow]; exact ypow_anti hk (by norm_num)

/-- The gap of an excess reserve: `F - δ_raw - 2 δ_raw / q ≥ (1000 k)^{-19000}`. -/
lemma gapThr_le_excess :
    gapThr k ≤ stockSlotValF k - lastDelta k - 2 * lastDelta k / lastQ k := by
  rw [gapThr_eq, F_eq_ypow, lastDelta_eq_ypow, lastQ_eq_ypow]
  have h1 : 2 * ypow k 8300 / ypow k 498 = 2 * ypow k 7802 := by
    rw [mul_div_assoc, show (8300 : ℕ) = 7802 + 498 by norm_num, ypow_add,
      mul_div_cancel_right₀ _ (ypow_pos hk 498).ne']
  rw [h1]
  have h2 : ypow k 8300 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have h3 : ypow k 7802 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have h4 : ypow k 19000 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have h5 : ypow k 4 = ypow k 1 * ypow k 3 := by rw [← ypow_add]
  have h6 := ypow_pos hk 3
  have hy := yB_le hk
  have h7 : ypow k 1 * ypow k 3 ≤ ypow k 3 / 1000 := by
    clear h2 h3 h4 h5 h1; nlinarith
  linarith

end Numeric


/-! ## Part B: The inner setting, readings and the measured exit around a slot -/

/-- The setting of a non-fine branch in restricted coordinates: the profile `W` on the unit slot
`(0, 1]`, its entrance bank `B`, the graph, the entrance table and its matching. -/
structure InnerCtx {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) :
    Prop where
  hk : 1 ≤ k
  hB : B.ValidFor W
  hbank : B.bank = unitSlot
  hidx : ∀ a, B.buyerIdx a = a
  hM : G.IsPerfectMatching M
  hpos : ∀ a, 0 < (W a).val (Set.Ioc 0 1)
  hshort : ∀ a, G.rowShortfall table M a ≤ tau_0_tol 35 k * (W a).val (Set.Ioc 0 1)

namespace InnerCtx

variable {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
  {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}

lemma unitSlot_toSet : unitSlot.toSet = Set.Ioc 0 1 := rfl

lemma rawBankVal_eq (C : InnerCtx W B G table M) (a : Fin k) :
    B.rawBankVal a = (W a).val (Set.Ioc 0 1) := by
  rw [C.hB a, C.hidx, C.hbank]; rfl

lemma normVal_eq (C : InnerCtx W B G table M) (a : Fin k) (S : Set ℝ) :
    B.normVal W a S = (W a).val S / (W a).val (Set.Ioc 0 1) := by
  unfold EntranceBank.normVal; rw [C.hidx, C.rawBankVal_eq]

lemma raw_mul_normVal (C : InnerCtx W B G table M) (a : Fin k) (S : Set ℝ) :
    B.normVal W a S * B.rawBankVal a = (W a).val S := by
  rw [C.normVal_eq, C.rawBankVal_eq]
  exact div_mul_cancel₀ _ (C.hpos a).ne'

lemma shortTau (C : InnerCtx W B G table M) (a : Fin k) :
    G.rowShortfall table M a ≤ tauParam k * (W a).val (Set.Ioc 0 1) :=
  (C.hshort a).trans (mul_le_mul_of_nonneg_right (tau0_le_tauParam C.hk) ((W a).val_nonneg _))

end InnerCtx

/-- Read the slots of `L` in buyer `a`'s measure. -/
noncomputable def readList {k : ℕ} (a : Fin k) : List CakeSlot → RWTree k (List ℝ)
  | [] => .pure []
  | S :: L => (RWTree.askEval a S.leftEnd S.rightEnd).bind fun v => (readList a L).map (v :: ·)

lemma readList_spec {k : ℕ} (W : Fin k → CakeValuation) (a : Fin k) :
    ∀ L : List CakeSlot, RWTree.Spec W (fun vs => vs = L.map (fun S => (W a).val S.toSet))
      L.length (readList a L)
  | [] => .pure rfl
  | S :: L => by
      simp only [readList, List.length_cons, Nat.add_comm L.length 1]
      refine (RWTree.Spec.askEval a S.hLeft S.hLe S.hRight).bind fun v hv => ?_
      refine (readList_spec W a L).map fun vs hvs => ?_
      rw [hv, hvs, List.map_cons, CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc _ S.hLe]

/-- Read the slots of `L` in every buyer's measure (`k |L|` queries). -/
noncomputable def readSlots {k : ℕ} (L : List CakeSlot) : RWTree k (Fin k → List ℝ) :=
  runFin k fun a => readList a L

lemma readSlots_spec {k : ℕ} (W : Fin k → CakeValuation) (L : List CakeSlot) :
    RWTree.Spec W (fun vals => ∀ a, vals a = L.map (fun S => (W a).val S.toSet))
      (k * L.length) (readSlots L) := by
  have h := spec_runFin (V := W) k (fun a vs => vs = L.map (fun S => (W a).val S.toSet))
    (fun _ => L.length) (fun a => readList a L) (fun a => readList_spec W a L)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- The host `H` split around a slot `S`: the part before `S`, `S`, and the part after `S`. -/
def splitAround (H S : CakeSlot) : List CakeSlot :=
  [H.prefixAt S.leftEnd, S, H.suffixAt S.rightEnd]

lemma splitAround_length (H S : CakeSlot) : (splitAround H S).length = 3 := rfl

lemma prefix_disj_slot (H S : CakeSlot) : Disjoint (H.prefixAt S.leftEnd).toSet S.toSet := by
  rw [Set.disjoint_left]
  intro x hx hxS
  simp only [CakeSlot.prefixAt, CakeSlot.toSet, CakeSlot.clamp, Set.mem_Ioc] at hx hxS
  rcases le_max_iff.mp hx.2 with h | h
  · linarith [hx.1]
  · linarith [(le_min_iff.mp h).1, hxS.1]

lemma slot_disj_suffix (H S : CakeSlot) : Disjoint S.toSet (H.suffixAt S.rightEnd).toSet := by
  rw [Set.disjoint_left]
  intro x hxS hx
  simp only [CakeSlot.suffixAt, CakeSlot.toSet, CakeSlot.clamp, Set.mem_Ioc] at hx hxS
  have h1 : min S.rightEnd H.rightEnd < x := lt_of_le_of_lt (le_max_right _ _) hx.1
  rcases min_lt_iff.mp h1 with h | h
  · linarith [hxS.2]
  · linarith [hx.2]

lemma prefix_disj_suffix (H S : CakeSlot) :
    Disjoint (H.prefixAt S.leftEnd).toSet (H.suffixAt S.rightEnd).toSet := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.toSet, Set.mem_Ioc] at hx hx'
  have hmono : H.clamp S.leftEnd ≤ H.clamp S.rightEnd := by
    unfold CakeSlot.clamp
    exact max_le_max_left _ (min_le_min_right _ S.hLe)
  linarith [hx.2, hx'.1]

lemma splitAround_disj (H S : CakeSlot) : SlotsDisjoint (splitAround H S) := by
  unfold splitAround SlotsDisjoint
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    List.Pairwise.nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨prefix_disj_slot H S, prefix_disj_suffix H S⟩, slot_disj_suffix H S⟩

lemma splitAround_cover (H S : CakeSlot) (hS : S.toSet ⊆ H.toSet) :
    slotListSet (splitAround H S) = H.toSet := by
  unfold splitAround
  simp only [slotListSet_cons, slotListSet_nil, Set.union_empty]
  apply Set.Subset.antisymm
  · exact Set.union_subset (H.prefixAt_subset _) (Set.union_subset hS (H.suffixAt_subset _))
  · intro x hx
    simp only [CakeSlot.toSet, Set.mem_Ioc] at hx
    by_cases h1 : x ≤ H.clamp S.leftEnd
    · left; exact ⟨hx.1, h1⟩
    · right
      have hxl : S.leftEnd < x := by
        have h1' : max H.leftEnd (min S.leftEnd H.rightEnd) < x := lt_of_not_ge h1
        rcases min_lt_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1') with h | h
        · exact h
        · linarith [hx.2]
      by_cases h2 : x ≤ S.rightEnd
      · left; exact ⟨hxl, h2⟩
      · right
        refine ⟨?_, hx.2⟩
        change H.clamp S.rightEnd < x
        unfold CakeSlot.clamp
        exact max_lt hx.1 (lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge h2))

/-- The middle slot of `splitAround`. -/
def midIdx (H S : CakeSlot) : Finset (Fin (splitAround H S).length) :=
  {⟨1, by rw [splitAround_length]; norm_num⟩}

lemma sum_midIdx (v : CakeValuation) (H S : CakeSlot) :
    ∑ r ∈ midIdx H S, v.val ((splitAround H S).get r).toSet = v.val S.toSet := by
  rw [midIdx, Finset.sum_singleton]; rfl

/-- **The measured exit around a slot.** Holdings `preGrants` cover the complement of a host `H` in
`bankSet`; the host is split around `S ⊆ H`, and the indicator of `S` separates `i₁` from `i₂` in
units of the host. -/
theorem hostMeasured_valid {k : ℕ} (W : Fin k → CakeValuation) (hk : 1 ≤ k) (bankSet : Set ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (H S : CakeSlot) (hSH : S.toSet ⊆ H.toSet)
    (vals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (θ : ℝ) (i₁ i₂ : Fin k)
    (hpre : ∀ b, SlotsDisjoint (preGrants b))
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) H.toSet)
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ H.toSet = bankSet)
    (hvals : ∀ a, vals a = (splitAround H S).map (fun s => (W a).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G.edges →
      preScores a b = scores a b + (W a).val (slotListSet (preGrants b)))
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall preScores M a ≤ tauParam k * (W a).val H.toSet)
    (hpos : ∀ a, 0 < (W a).val H.toSet)
    (hθ : gapThr k ≤ θ)
    (hgap : θ ≤ |(W i₁).val S.toSet / (W i₁).val H.toSet -
      (W i₂).val S.toSet / (W i₂).val H.toSet|) :
    UnitLastOutcome.Valid W id bankSet G scores
      (measuredExit preGrants (splitAround H S) vals preScores G M (midIdx H S) θ i₁ i₂) := by
  have hcov := splitAround_cover H S hSH
  refine measuredExit_valid W id hk bankSet G scores preGrants (splitAround H S) vals preScores M
    (midIdx H S) θ i₁ i₂ hpre (splitAround_disj H S) hpw ?_ ?_ hvals hpreScores hM ?_ ?_ ?_ ?_ ?_
  · intro b; rw [hcov]; exact hdisj b
  · rw [hcov]; exact hcover
  · intro a; rw [hcov]; exact hshort a
  · intro a; rw [hcov]; exact hpos a
  · have h := hθ; unfold gapThr at h; exact h
  · rw [sum_midIdx, sum_midIdx, hcov]; exact hgap
  · rw [splitAround_length]
    have h1 : 3 ≤ 1000 * (k + 2) := by omega
    exact h1.trans (Nat.le_self_pow (by norm_num) _)

/-! ## Part C: Zero-refund divisions and the exits on the unit slot -/

/-- The charge information of a last-scale outcome: a continuation either deletes at least
`min(m, max_i deg(i)) / 32` incidences (an ordinary placement, `PhaseLeafEvent.sparseLargeBatch` or
`sparseSmallBatch`) or halves the degree of a title (a funded exchange,
`PhaseLeafEvent.degreeHalving`). -/
def LastCharge {k : ℕ} (m : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) : UnitLastOutcome k → Prop
  | .continuation _ _ _ G' _ _ =>
      (min (m : ℝ) ((Finset.univ.sup G.buyerDeg : ℕ) : ℝ)) / 32 ≤
          (G.numEdges : ℝ) - (G'.numEdges : ℝ) ∨
        ∃ l : Fin k, 1 ≤ G.titleDeg l ∧ 2 * G'.titleDeg l ≤ G.titleDeg l
  | _ => True

lemma lastCharge_division {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (G_div : BipOpenGraph (Fin k) (Fin k)) (M_acct : Fin k ≃ Fin k)
    (refund : Fin k → Fin rem.length → ℝ) (w_star : ℝ) (ev : UnitEvidence k rem.length) :
    LastCharge m G (.division preGrants rem remVals preScores G_div M_acct refund w_star ev) :=
  trivial

lemma lastCharge_completion {k m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (grants : Fin k → List CakeSlot) (M : Fin k ≃ Fin k) :
    LastCharge m G (.completion grants M) :=
  trivial

lemma residual_zero_refund {k : ℕ} (v : CakeValuation) {rem : List CakeSlot}
    (hrem : SlotsDisjoint rem) :
    slotStepIntegral rem (fun r => 1 - ∑ b : Fin k,
      (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b r) v = v.val (slotListSet rem) :=
  slotStepIntegral_zero_refund_residual v hrem

/-- A division on an unspent account with no refunds. -/
theorem zeroRefund_valid {k : ℕ} (W : Fin k → CakeValuation) (hk : 1 ≤ k) (bankSet : Set ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (M_acct : Fin k ≃ Fin k) (ev : UnitEvidence k rem.length)
    (hpre : ∀ b, SlotsDisjoint (preGrants b)) (hrem : SlotsDisjoint rem)
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem))
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet)
    (hremVals : ∀ a, remVals a = rem.map (fun s => (W a).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G_div.edges →
      preScores a b = scores a b + (W a).val (slotListSet (preGrants b)))
    (hsub : G_div.edges ⊆ G.edges)
    (hlead : ∀ a b, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
      ∃ w, (a, w) ∈ G_div.edges ∧
        (W a).val (slotListSet rem) ≤
          (scores a w + (W a).val (slotListSet (preGrants w))) -
            (scores a b + (W a).val (slotListSet (preGrants b))))
    (hM : G_div.IsPerfectMatching M_acct)
    (hshort : ∀ a, G_div.rowShortfall preScores M_acct a ≤
      tauParam k * (W a).val (slotListSet rem))
    (hev : UnitEvidence.Valid W id G_div rem (fun _ _ => 0) ev)
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid W id bankSet G scores
      (.division preGrants rem remVals preScores G_div M_acct (fun _ _ => 0) 1 ev) := by
  have hres : ∀ a, slotStepIntegral rem
      (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b r)
      (W a) = (W a).val (slotListSet rem) := fun a => residual_zero_refund (W a) hrem
  refine ⟨hpre, hrem, hpw, hdisj, hcover, hremVals, hpreScores, hsub, hlead,
    fun _ _ => le_rfl, inv_pow_84_le_one hk, fun r => by simp, by simp, hM, fun a => ?_, hev, hlen⟩
  have hfun : (fun a' b' => preScores a' b' +
      slotStepIntegral rem ((fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b') (W a')) =
      preScores := by
    funext a' b'
    rw [slotStepIntegral_zero, add_zero]
  change G_div.rowShortfall (fun a' b' => preScores a' b' +
      slotStepIntegral rem ((fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b') (W a')) M_acct a ≤
    tauParam k * slotStepIntegral rem
      (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b r) (W a)
  rw [hfun, hres a]
  exact hshort a

lemma graphEv_valid {k : ℕ} (W : Fin k → CakeValuation) (G_div : BipOpenGraph (Fin k) (Fin k))
    {rem : List CakeSlot} (hrem : SlotsDisjoint rem)
    (hpos : ∀ a, 0 < (W a).val (slotListSet rem)) (hnelem : ¬ G_div.IsElementary) :
    UnitEvidence.Valid W id G_div rem (fun _ _ => 0) .graph :=
  ⟨fun a => (residual_zero_refund (W a) hrem).symm ▸ hpos a, hnelem⟩

lemma nullEv_valid {k : ℕ} (W : Fin k → CakeValuation) (G_div : BipOpenGraph (Fin k) (Fin k))
    {rem : List CakeSlot} (hrem : SlotsDisjoint rem) {i₀ i₁ : Fin k}
    (h0 : (W i₀).val (slotListSet rem) = 0) (h1 : 0 < (W i₁).val (slotListSet rem)) :
    UnitEvidence.Valid W id G_div rem (fun _ _ => 0) .null :=
  ⟨⟨i₀, (residual_zero_refund (W i₀) hrem).trans h0⟩,
    ⟨i₁, (residual_zero_refund (W i₁) hrem).symm ▸ h1⟩⟩

lemma slotsDisjoint_nil : SlotsDisjoint [] := List.Pairwise.nil

lemma slotsDisjoint_singleton (S : CakeSlot) : SlotsDisjoint [S] := List.pairwise_singleton _ _

/-- The measured exit on the whole unit slot, separating `i₁` from `i₂` by the indicator of `S`. -/
noncomputable def unitMeasured {k : ℕ} (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (S : CakeSlot) (i₁ i₂ : Fin k) :
    RWTree k (UnitLastOutcome k) :=
  (readSlots (splitAround unitSlot S)).map fun vals =>
    measuredExit (fun _ => []) (splitAround unitSlot S) vals table G M (midIdx unitSlot S)
      (gapThr k) i₁ i₂

theorem unitMeasured_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (m : ℕ) (S : CakeSlot) (hS : S.toSet ⊆ Set.Ioc 0 1)
    (i₁ i₂ : Fin k) (hgap : gapThr k ≤ |B.normVal W i₁ S.toSet - B.normVal W i₂ S.toSet|) :
    RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧
        LastCharge m G out)
      (k * 3) (unitMeasured table G M S i₁ i₂) := by
  refine (readSlots_spec W (splitAround unitSlot S)).map fun vals hvals => ⟨?_, trivial⟩
  rw [C.normVal_eq, C.normVal_eq] at hgap
  refine hostMeasured_valid W C.hk (Set.Ioc 0 1) G table (fun _ => []) unitSlot S hS vals table M
    (gapThr k) i₁ i₂ (fun _ => slotsDisjoint_nil) (fun _ _ _ => by simp) (fun _ => by simp)
    (by simp; rfl) hvals (fun a b _ => by simp) C.hM (fun a => C.shortTau a) (fun a => C.hpos a)
    le_rfl hgap

/-! ### `.discrepant`: a stock slot failed the stock test -/

/-- A failed stock test: the indicator of the failing slot separates the discrepant buyer from the
reference buyer on the whole unit slot. -/
noncomputable def runDiscrepant {k : ℕ} (P : StockParams (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (Wt : DiscrepantSlotWitness (Fin k)) :
    RWTree k (UnitLastOutcome k) :=
  unitMeasured table P.G M Wt.slot Wt.discrepantBuyer P.r_ref

theorem runDiscrepant_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (hδ : gapThr k ≤ P.δ_raw)
    (Wt : DiscrepantSlotWitness (Fin k)) (hWt : DiscrepantSlotValid B W P Wt) :
    RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧
        LastCharge P.m P.G out)
      (k * 3) (runDiscrepant P table M Wt) := by
  obtain ⟨hsub, -, -, -, hgap⟩ := hWt
  refine unitMeasured_spec C P.m Wt.slot ?_ _ _ (hδ.trans hgap.le)
  rw [C.hbank] at hsub; exact hsub

/-! ### `.excessReserve`: fine stock whose calibration host is worth less than the reserve -/

open scoped Classical in
/-- A buyer valuing the cutoff reserve at most `2 δ_raw / q` (a cutoff attainer), read off the
recorded reserve values. -/
noncomputable def lowReserveBuyer {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : Fin k :=
  if h : ∃ i, S.bVal i ≤ 2 * P.δ_raw / P.q then Classical.choose h else P.r_ref

lemma lowReserveBuyer_spec {k : ℕ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (h : ∃ i, S.bVal i ≤ 2 * P.δ_raw / P.q) :
    S.bVal (lowReserveBuyer S) ≤ 2 * P.δ_raw / P.q := by
  classical
  unfold lowReserveBuyer
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The calibration host is a public stock slot, so it passes the stock test. -/
lemma calHost_ftest {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    (i : Fin k) : |B.normVal W i S.specialSlots.calHostZ.toSet - P.F| ≤ P.δ_raw := by
  obtain ⟨h8, hsp⟩ := hS.hSpecialFromPublic
  have h7 := hsp ⟨7, by norm_num⟩
  have hc : S.specialSlots.slotAt ⟨7, by norm_num⟩ = S.specialSlots.calHostZ := rfl
  rw [hc] at h7
  rw [h7]
  exact hS.hPubFTest _ i

lemma C0_subset_bank {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    S.C0.toSet ⊆ B.bank.toSet := by
  rw [hS.hC0Def]; exact (S.Wc.prefixAt_subset _).trans hS.hWcSub

/-- An excess reserve: the reserve separates the buyer reading the calibration host below the
reserve from a cutoff attainer. -/
noncomputable def runExcess {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (S : PreparedStock P) (i₀ : Fin k) :
    RWTree k (UnitLastOutcome k) :=
  unitMeasured table P.G M S.C0 i₀ (lowReserveBuyer S)

theorem runExcess_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M)
    (hexc : gapThr k ≤ P.F - P.δ_raw - 2 * P.δ_raw / P.q)
    (S : PreparedStock P) (hS : PreparedStockValid B W P S) (hfine : S.kind = .fine)
    (zHost : Fin k → ℝ) (i₀ : Fin k)
    (hz : ∀ i, zHost i = B.normVal W i S.specialSlots.calHostZ.toSet)
    (hlow : zHost i₀ < S.bVal i₀) :
    RWTree.Spec W (fun out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧
        LastCharge P.m P.G out)
      (k * 3) (runExcess table M S i₀) := by
  have hne : S.kind ≠ .equal := by rw [hfine]; decide
  obtain ⟨-, -, -, i_att, -, hatt⟩ := hS.hNonemptyCutoff hne
  have hlowB := lowReserveBuyer_spec S ⟨i_att, hatt⟩
  have hsub := C0_subset_bank hS
  rw [C.hbank] at hsub
  refine unitMeasured_spec C P.m S.C0 hsub _ _ ?_
  have hft := calHost_ftest hS i₀
  rw [← hz i₀] at hft
  have h1 := (abs_le.mp hft).1
  rw [← hS.hbVal, ← hS.hbVal]
  have h2 : P.F - P.δ_raw - 2 * P.δ_raw / P.q ≤ S.bVal i₀ - S.bVal (lowReserveBuyer S) := by
    linarith
  exact hexc.trans (h2.trans (le_abs_self _))

/-! ## Part D: The completion step, null reserves, equal stock and non-elementary graphs

The branches with a reserve `C` (or with equal stock, where `C = ∅`) first complete the complement
of the reserve, together with any whole stock arms already placed. This is the fixed-placement layout
of Section F.4 followed by the Section F.5 audit up to its calibrated exit: either the audit returns
(a graph, null, measured or complete exit, or a funded exchange), or it leaves an exact modeled
completion whose shortfall in each row is at most `fillTol k = (1000 k)^{-16}` of that row's reserve.
In particular the completion is exact in rows that are null on the reserve, and exact everywhere when
there is no reserve. We take this step as an interface, `CalibratedFiller`. -/

/-- Result of the completion step. -/
inductive FillResult (k : ℕ)
  /-- The audit returned a verified outcome. -/
  | exit (out : UnitLastOutcome k)
  /-- The complement of the excluded slots is granted, with open readings `obs` and matching `M`. -/
  | filled (grants : Fin k → List CakeSlot) (obs : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)

/-- Inputs of the completion step: the inner setting, the prepared stock, the excluded slots `X`,
the reserve `R` inside `X`, the holdings `held` of the rest of `X`, and their table `A0`. -/
structure FillPre {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot)
    (A0 : Fin k → Fin k → ℝ) : Prop where
  ctx : InnerCtx W B P.G table M
  hS : PreparedStockValid B W P S
  hX : SlotsDisjoint X
  hXsub : slotListSet X ⊆ Set.Ioc 0 1
  /-- The reserve is empty only for equal stock (with nothing excluded), and is the cutoff reserve
  otherwise. -/
  hR : (R = [] ∧ X = [] ∧ S.kind = .equal) ∨ (R = [S.C0] ∧ S.kind ≠ .equal)
  /-- Only the reserve and foreground arms are excluded. -/
  hXarms : slotListSet X ⊆ S.C0.toSet ∪ ⋃ s, ((S.fgLeft s).toSet ∪ (S.fgRight s).toSet)
  hXlen : X.length ≤ 2 * P.m + 1
  held_arms : ∀ t, (held t).length ≤ 2 * P.m ∧
    ∀ H ∈ held t, ∃ s, H = S.fgLeft s ∨ H = S.fgRight s
  held_disj : ∀ t, SlotsDisjoint (held t)
  held_cross : Pairwise fun t₁ t₂ : Fin k =>
    Disjoint (slotListSet (held t₁)) (slotListSet (held t₂))
  held_R : ∀ t, Disjoint (slotListSet (held t)) (slotListSet R)
  cover : (⋃ t, slotListSet (held t)) ∪ slotListSet R = slotListSet X
  hA0 : ∀ a t, (a, t) ∈ P.G.edges → A0 a t = table a t + (W a).val (slotListSet (held t))

/-- Output guarantees of the completion step. -/
def FillPost {k : ℕ} (W : Fin k → CakeValuation) (P : StockParams (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (X R : List CakeSlot) (A0 : Fin k → Fin k → ℝ) :
    FillResult k → Prop
  | .exit out => UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧ LastCharge P.m P.G out
  | .filled g obs M' =>
      (∀ t, SlotsDisjoint (g t)) ∧
      (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (g t₁)) (slotListSet (g t₂))) ∧
      (⋃ t, slotListSet (g t)) = Set.Ioc 0 1 \ slotListSet X ∧
      (∀ a t, (a, t) ∈ P.G.edges → obs a t = (W a).val (slotListSet (g t))) ∧
      P.G.IsPerfectMatching M' ∧
      ∀ a, P.G.rowShortfall (fun a' t => A0 a' t + obs a' t) M' a ≤
        fillTol k * (W a).val (slotListSet R)

/-- **Interface: the completion step** (Section F.4 fixed placements and the Section F.5 audit up to
its calibrated exit), with query cost `O(|G| + k m + k)`. -/
structure CalibratedFiller (k : ℕ) (P : StockParams (Fin k) (Fin k)) where
  run : EntranceBank k (Fin k) → (Fin k → Fin k → ℝ) → (Fin k ≃ Fin k) → PreparedStock P →
    List CakeSlot → List CakeSlot → (Fin k → List CakeSlot) → (Fin k → Fin k → ℝ) →
    RWTree k (FillResult k)
  C_fill : ℕ
  spec : ∀ (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot)
    (A0 : Fin k → Fin k → ℝ), FillPre W B P table M S X R held A0 →
    RWTree.Spec W (FillPost W P table X R A0) (C_fill * (P.G.numEdges + k * P.m + k))
      (run B table M S X R held A0)

/-- Postcondition of a non-fine branch. -/
def BranchPost {k : ℕ} (W : Fin k → CakeValuation) (P : StockParams (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (out : UnitLastOutcome k) : Prop :=
  UnitLastOutcome.Valid W id (Set.Ioc 0 1) P.G table out ∧ LastCharge P.m P.G out

lemma iUnion_nil_eq {k : ℕ} : (⋃ _t : Fin k, slotListSet []) = ∅ := by simp

/-! ### Non-elementary graphs -/

/-- A graph division on the whole unit slot. -/
noncomputable def graphExitUnit {k : ℕ} (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) :
    UnitLastOutcome k :=
  .division (fun _ => []) [unitSlot] (fun a => [B.rawBankVal a]) table G M (fun _ _ => 0) 1 .graph

theorem graphExitUnit_valid {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (hnelem : ¬ G.IsElementary) :
    UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table (graphExitUnit B table G M) := by
  have hu : slotListSet [unitSlot] = Set.Ioc 0 1 := by rw [slotListSet_singleton]; rfl
  refine zeroRefund_valid W C.hk _ G table _ _ _ _ G M _ (fun _ => slotsDisjoint_nil)
    (slotsDisjoint_singleton _) (fun _ _ _ => by simp) (fun _ => by simp) ?_ ?_ ?_ subset_rfl
    (fun a b hab hn => absurd hab hn) C.hM ?_ ?_ ?_
  · rw [hu]; simp
  · intro a; simp only [List.map_cons, List.map_nil]; rw [C.rawBankVal_eq]; rfl
  · intro a b _; simp
  · intro a; rw [hu]; exact C.shortTau a
  · exact graphEv_valid W G (slotsDisjoint_singleton _) (fun a => by rw [hu]; exact C.hpos a)
      hnelem
  · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)

/-! ### `.nullReserve`: some buyer is null on the reserve -/

/-- Complete the complement of the reserve `C`, then divide on `C`, on which one buyer is null and
another is positive. -/
noncomputable def runNullReserve {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (F : CalibratedFiller k P) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock P) : RWTree k (UnitLastOutcome k) :=
  (F.run B table M S [S.C0] [S.C0] (fun _ => []) table).map fun res =>
    match res with
    | .exit out => out
    | .filled g obs M' =>
        .division g [S.C0] (fun a => [S.bVal a * B.rawBankVal a]) (fun a t => table a t + obs a t)
          P.G M' (fun _ _ => 0) 1 .null

lemma fillPre_reserveOnly {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    (R : List CakeSlot) (hRd : SlotsDisjoint R) (hRsub : slotListSet R ⊆ Set.Ioc 0 1)
    (hR : (R = [] ∧ R = [] ∧ S.kind = .equal) ∨ (R = [S.C0] ∧ S.kind ≠ .equal))
    (hRC : slotListSet R ⊆ S.C0.toSet) :
    FillPre W B P table M S R R (fun _ => []) table where
  ctx := C
  hS := hS
  hX := hRd
  hXsub := hRsub
  hR := hR
  hXarms := hRC.trans Set.subset_union_left
  hXlen := by rcases hR with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;> simp
  held_arms := fun _ => ⟨by simp, fun _ h => False.elim (by simpa using h)⟩
  held_disj := fun _ => slotsDisjoint_nil
  held_cross := fun _ _ _ => by simp
  held_R := fun _ => by simp
  cover := by simp
  hA0 := fun _ _ _ => by simp

lemma C0_subset_unit {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    S.C0.toSet ⊆ Set.Ioc 0 1 := by
  have h := C0_subset_bank hS; rw [C.hbank] at h; exact h

lemma reserveVal_eq {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    (a : Fin k) : S.bVal a * B.rawBankVal a = (W a).val S.C0.toSet := by
  rw [hS.hbVal, C.raw_mul_normVal]

lemma reserveVal_pos_iff {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    (a : Fin k) : 0 < (W a).val S.C0.toSet ↔ 0 < S.bVal a := by
  rw [← reserveVal_eq C hS a, C.rawBankVal_eq]
  exact mul_pos_iff_of_pos_right (C.hpos a)

theorem runNullReserve_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (F : CalibratedFiller k P)
    (S : PreparedStock P) (hS : PreparedStockValid B W P S) (hne : S.kind ≠ .equal)
    (i₀ : Fin k) (hi₀ : S.bVal i₀ = 0) :
    RWTree.Spec W (BranchPost W P table) (F.C_fill * (P.G.numEdges + k * P.m + k))
      (runNullReserve F B table M S) := by
  have hC0 := C0_subset_unit C hS
  have hpre := fillPre_reserveOnly C hS [S.C0] (slotsDisjoint_singleton _)
    (by rw [slotListSet_singleton]; exact hC0) (Or.inr ⟨rfl, hne⟩)
    (by rw [slotListSet_singleton])
  refine (F.spec W B table M S _ _ _ _ hpre).map fun res hres => ?_
  rcases res with out | ⟨g, obs, M'⟩
  · exact hres
  · obtain ⟨hgd, hgc, hgcov, hobs, hM', hshort⟩ := hres
    simp only [slotListSet_singleton] at hgcov hshort
    obtain ⟨-, -, -, i_att, hatt, -⟩ := hS.hNonemptyCutoff hne
    refine ⟨?_, trivial⟩
    have hgsub : ∀ t, slotListSet (g t) ⊆ Set.Ioc 0 1 \ S.C0.toSet := fun t => by
      rw [← hgcov]; exact Set.subset_iUnion (fun t' => slotListSet (g t')) t
    refine zeroRefund_valid W C.hk _ P.G table g [S.C0] _ _ P.G M' .null hgd
      (slotsDisjoint_singleton _) hgc (fun t => ?_) ?_ (fun a => ?_) (fun a t hat => ?_)
      subset_rfl (fun a b hab hn => absurd hab hn) hM' (fun a => ?_) ?_ ?_
    · rw [slotListSet_singleton]
      exact Set.disjoint_of_subset_left (hgsub t) Set.disjoint_sdiff_left
    · rw [slotListSet_singleton, hgcov, Set.sdiff_union_self, Set.union_eq_left.mpr hC0]
    · simp only [List.map_cons, List.map_nil]; rw [reserveVal_eq C hS]
    · rw [hobs a t hat]
    · rw [slotListSet_singleton]
      exact (hshort a).trans (mul_le_mul_of_nonneg_right (fillTol_le_tauParam C.hk)
        ((W a).val_nonneg _))
    · refine nullEv_valid W P.G (slotsDisjoint_singleton _) (i₀ := i₀) (i₁ := i_att) ?_ ?_
      · rw [slotListSet_singleton, ← reserveVal_eq C hS, hi₀, zero_mul]
      · rw [slotListSet_singleton, reserveVal_pos_iff C hS]; exact hatt
    · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)

/-! ### `.equal`: equal stock, no reserve -/

/-- Equal stock has no reserve, so the completion step completes exactly or returns. -/
noncomputable def runEqual {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (F : CalibratedFiller k P) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock P) : RWTree k (UnitLastOutcome k) :=
  (F.run B table M S [] [] (fun _ => []) table).map fun res =>
    match res with
    | .exit out => out
    | .filled g _ M' => .completion g M'

theorem runEqual_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (F : CalibratedFiller k P)
    (S : PreparedStock P) (hS : PreparedStockValid B W P S) (heq : S.kind = .equal) :
    RWTree.Spec W (BranchPost W P table) (F.C_fill * (P.G.numEdges + k * P.m + k))
      (runEqual F B table M S) := by
  have hpre := fillPre_reserveOnly C hS [] slotsDisjoint_nil (by simp) (Or.inl ⟨rfl, rfl, heq⟩)
    (by simp)
  refine (F.spec W B table M S _ _ _ _ hpre).map fun res hres => ?_
  rcases res with out | ⟨g, obs, M'⟩
  · exact hres
  · obtain ⟨hgd, hgc, hgcov, hobs, hM', hshort⟩ := hres
    simp only [slotListSet_nil, CakeValuation.val_empty, mul_zero, Set.sdiff_empty] at hgcov hshort
    refine ⟨⟨hgd, hgc, hgcov, hM', fun a b hab => ?_⟩, trivial⟩
    have h1 := BipOpenGraph.sub_le_rowShortfall (G := P.G) (fun a' t => table a' t + obs a' t) M' hab
    have h2 := hshort a
    rw [hobs a b hab, hobs a (M' a) (hM' a)] at h1
    change table a b + (W a).val (slotListSet (g b)) ≤
      table a (M' a) + (W a).val (slotListSet (g (M' a)))
    linarith

/-! ## Part E: Comparable stock

### E.1: The shape of a failed payment on the reserve -/

/-- Two specifications of the same tree combine (with the budget of the first). -/
theorem spec_and {n : ℕ} {V : Fin n → CakeValuation} {α : Type} {p₁ p₂ : α → Prop}
    {q₁ q₂ : ℕ} {t : RWTree n α} (h₁ : RWTree.Spec V p₁ q₁ t) (h₂ : RWTree.Spec V p₂ q₂ t) :
    RWTree.Spec V (fun x => p₁ x ∧ p₂ x) q₁ t := by
  induction h₁ generalizing q₂ with
  | pure hp =>
      cases h₂ with
      | pure hp₂ => exact .pure ⟨hp, hp₂⟩
  | eval ha0 hab hb1 _ ih =>
      cases h₂ with
      | eval _ _ _ h₂' => exact .eval ha0 hab hb1 (ih h₂')
  | cut ha0 ha1 ht0 ht1 _ ih =>
      cases h₂ with
      | cut _ _ _ _ h₂' =>
          exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (h₂' b h1 h2 h3)

/-- A failed payment on a single paying slot names a piece of at most two slots. -/
def PayShape {k : ℕ} : SlotPaymentOutcome (Fin k) (Fin k) → Prop
  | .verified .. => True
  | .discrepant piece _ _ _ => piece.length ≤ 2

theorem payClosed_shape {k : ℕ} (W : Fin k → CakeValuation) (hk : 0 < k) (i_ref : Fin k)
    (runSlot : CakeSlot) (bankVal : Fin k → ℝ) (runRefVal : ℝ)
    (hbankVal : ∀ i, bankVal i = (W i).val (slotListSet [runSlot]))
    (hbank_pos : ∀ i, 0 < bankVal i)
    (hrunRef : runRefVal = (W i_ref).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (G : BipOpenGraph (Fin k) (Fin k)) (p : Fin k → ℝ) (hp0 : ∀ l, 0 ≤ p l)
    (hp_sum : ∑ l, p l ≤ 1 / 4) {h τ' : ℝ} (hh_pos : 0 < h) :
    ∃ q, RWTree.Spec W PayShape q
      (payClosedComparisonsSlot hk id runSlot [] bankVal runRefVal G p i_ref (Equiv.refl _) h
        τ') := by
  classical
  set refBank := bankVal i_ref
  set b := paymentRefTailFrac h runRefVal refBank
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrefBank_pos : 0 < refBank := hbank_pos i_ref
  have hb_pos : 0 < b := by
    dsimp [b, paymentRefTailFrac]
    exact lt_min (lt_min (div_pos hh_pos (by norm_num)) (by norm_num))
      (div_pos (div_pos hrun_pos hrefBank_pos) zero_lt_two)
  have hb_le_40 : b ≤ 1 / 40 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hrun_eq : runRefVal = refBank := by
    rw [hrunRef]; change _ = bankVal i_ref; rw [hbankVal i_ref, slotListSet_singleton]
  have hb_mul_le_run : b * refBank ≤ runRefVal := by
    have h1 : b ≤ (runRefVal / refBank) / 2 := min_le_right _ _
    have h2 : b * refBank ≤ ((runRefVal / refBank) / 2) * refBank :=
      mul_le_mul_of_nonneg_right h1 hrefBank_pos.le
    have h3 : ((runRefVal / refBank) / 2) * refBank = runRefVal / 2 := by
      field_simp [hrefBank_pos.ne']
    linarith
  have hcardR : ((Finset.univ : Finset (Fin k)).image id).card ≤ k := by
    rw [Finset.image_id, Finset.card_univ, Fintype.card_fin]
  have hcardG : ∀ l, ((G.readers l).image id).card ≤ k := fun l =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  refine ⟨1 + ((1 + k) + (k + (2 * k * k + 2 * k))), ?_⟩
  unfold payClosedComparisonsSlot
  set refFrac : Fin k → ℝ := fun l => p l + (1 - b - ∑ l' : Fin k, p l') / (k : ℝ)
  set quota : Fin k → ℝ := fun t => refFrac ((Equiv.refl (Fin k)) t) * refBank
  have hrefFrac_nn : ∀ l, 0 ≤ refFrac l := by
    intro l
    have hsurp : 0 < 1 - b - ∑ l' : Fin k, p l' := by linarith
    exact add_nonneg (hp0 l) (div_nonneg hsurp.le hk_pos.le)
  have hrefFrac_sum : ∑ l, refFrac l = 1 - b := by
    dsimp [refFrac]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hquota_nn : ∀ t, 0 ≤ quota t := fun t => mul_nonneg (hrefFrac_nn t) hrefBank_pos.le
  have hrun_le_Icc : runRefVal ≤ (W (id i_ref)).val (Set.Icc runSlot.leftEnd 1) := by
    rw [hrunRef]
    exact (W i_ref).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans runSlot.hRight⟩)
  have hcut_spec : RWTree.Spec W
      (fun x_tail => runSlot.leftEnd ≤ x_tail ∧
        (W i_ref).val (runSlot.prefixAt x_tail).toSet = b * refBank) 1
      (RWTree.cut (id i_ref) runSlot.leftEnd (b * refBank) RWTree.pure) := by
    refine .cut runSlot.hLeft (runSlot.hLe.trans runSlot.hRight)
      (mul_pos hb_pos hrefBank_pos).le (hb_mul_le_run.trans hrun_le_Icc)
      fun x hLx _ hval => .pure ⟨hLx, ?_⟩
    have hclamp : runSlot.clamp x = min x runSlot.rightEnd := by
      unfold CakeSlot.clamp; exact max_eq_right (le_min hLx runSlot.hLe)
    by_cases hxR : x ≤ runSlot.rightEnd
    · have hc : runSlot.clamp x = x := by rw [hclamp, min_eq_left hxR]
      change (W i_ref).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc, LastScale.val_Ioc_eq_val_Icc (W i_ref) hLx]; exact hval
    · have hRx : runSlot.rightEnd ≤ x := le_of_not_ge hxR
      have hc : runSlot.clamp x = runSlot.rightEnd := by rw [hclamp, min_eq_right hRx]
      change (W i_ref).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc]
      have hval' : (W i_ref).val (Set.Icc runSlot.leftEnd x) = b * refBank := hval
      apply le_antisymm _ (hrunRef ▸ hb_mul_le_run)
      rw [← hval', ← LastScale.val_Ioc_eq_val_Icc (W i_ref) hLx]
      exact (W i_ref).val_mono (Set.Ioc_subset_Ioc le_rfl hRx)
  refine hcut_spec.bind fun x_tail ⟨_, htail_ref⟩ => ?_
  have hPR_disj := cakeSlot_prefix_suffix_disjoint runSlot x_tail
  have hPR_union := cakeSlot_prefix_suffix_union runSlot x_tail
  have hsuf_ref : (W i_ref).val (slotListSet [runSlot.suffixAt x_tail]) = (1 - b) * refBank := by
    rw [slotListSet_singleton]
    have hu := (W i_ref).val_union_disjoint hPR_disj (runSlot.suffixAt x_tail).measurableSet
    rw [hPR_union] at hu
    have hr : (W i_ref).val runSlot.toSet = refBank := by rw [← hrunRef, hrun_eq]
    linarith
  have hquota_sum : ∑ t, quota t = (W (id i_ref)).val (slotListSet [runSlot.suffixAt x_tail]) := by
    dsimp [quota]
    rw [← Finset.sum_mul, hrefFrac_sum]; exact hsuf_ref.symm
  have hrecut := recutSlotPool_spec W (id i_ref) [runSlot.suffixAt x_tail]
    (List.pairwise_singleton _ _) hk quota hquota_nn hquota_sum
  refine hrecut.bind fun outSlots ⟨_, _, _, _, hlen_out⟩ => ?_
  have hlen2 : ∀ t, (outSlots t).length ≤ 2 := by
    intro t
    have h1 : (outSlots t).length - 1 ≤ ∑ t', ((outSlots t').length - 1) :=
      Finset.single_le_sum (f := fun t' => (outSlots t').length - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t)
    simp only [List.length_singleton] at hlen_out
    omega
  refine ((((evalSlotListOnFinset_spec W [runSlot.prefixAt x_tail]
    ((Finset.univ : Finset (Fin k)).image id)).mono_post (post₂ := fun _ => True)
      fun _ _ => trivial)).mono_budget (by simp only [List.length_singleton, one_mul]; exact hcardR)).bind
        (q₂ := 2 * k * k + 2 * k) fun tailFn _ => ?_
  have hrun := (spec_runFin (V := W) k (fun _ _ => True)
    (fun t => (outSlots t).length * ((G.readers ((Equiv.refl (Fin k)) t)).image id).card)
    (fun t => evalSlotListOnFinset (outSlots t) ((G.readers ((Equiv.refl (Fin k)) t)).image id))
    (fun t => (evalSlotListOnFinset_spec W (outSlots t) _).mono_post
      fun _ _ => trivial))
  have hrun_bud : (∑ t : Fin k, (outSlots t).length *
      ((G.readers ((Equiv.refl (Fin k)) t)).image id).card) ≤ 2 * k * k := by
    calc (∑ t : Fin k, (outSlots t).length *
          ((G.readers ((Equiv.refl (Fin k)) t)).image id).card)
        ≤ ∑ _t : Fin k, 2 * k := Finset.sum_le_sum fun t _ =>
          Nat.mul_le_mul (hlen2 t) (hcardG _)
      _ = 2 * k * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  refine (hrun.mono_budget hrun_bud).bind (q₂ := 2 * k) fun obs _ => ?_
  split_ifs with hT
  · exact .pure (by simp [PayShape])
  · dsimp only
    split_ifs with hE
    · refine ((evalSlotListOnFinset_spec W _ _).mono_budget ?_).map fun _ _ => ?_
      · exact Nat.mul_le_mul (hlen2 _) hcardR
      · exact hlen2 _
    · exact .pure trivial

/-! ### E.2: The comparable protocol

The `m` foreground pairs are whole arms (`true` is the left arm `P_s`, `false` the right arm `Q_s`).
The completion step grants the complement of the reserve `C` and of the arms, with the arms held at
their Lemma C.2 sites in the default orientation. In units of `C`, the resulting table is
`physPairTable base valP valQ site₁ site₂ e` for the orientation `e`. Lemma C.2 (`SitesProp`) gives an
orientation `e` and a matching `M` supported by the minimum subsidies of the table raised on the
designated edges. The arms are moved to orientation `e`, and the reserve pays the designated edges
(Lemma A.3, `payClosedComparisonsSlot`, reading only open grants). A verified payment gives a
continuation deleting the designated edges, or a graph division when the survivors are not
elementary; a failed payment gives a measured division on the reserve. -/

section Comparable

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- An arm of a foreground pair: `true` is the left arm, `false` the right arm. -/
def armSlot (S : PreparedStock P) (x : Fin S.numForeground × Bool) : CakeSlot :=
  if x.2 then S.fgLeft x.1 else S.fgRight x.1

/-- An arm as a movable piece. -/
def armPiece (S : PreparedStock P) (x : Fin S.numForeground × Bool) : List CakeSlot :=
  [armSlot S x]

/-- All arms. -/
noncomputable def armList (S : PreparedStock P) : List CakeSlot :=
  (Finset.univ : Finset (Fin S.numForeground × Bool)).toList.flatMap (armPiece S)

/-- The raw value of an arm, from the foreground readings. -/
noncomputable def armVal (B : EntranceBank k (Fin k)) {m : ℕ} (fgL fgR : Fin m → Fin k → ℝ)
    (a : Fin k) (x : Fin m × Bool) : ℝ :=
  (if x.2 then fgL x.1 a else fgR x.1 a) * B.rawBankVal a

/-- The title holding an arm in orientation `e`: the left arm sits at `site₁` iff `e s`. -/
def armOwner {m : ℕ} (site₁ site₂ : Fin m → Fin k) (e : Fin m → Bool) (x : Fin m × Bool) :
    Fin k :=
  if x.2 = e x.1 then site₁ x.1 else site₂ x.1

/-- The entrance table plus the arms held in orientation `e`. -/
noncomputable def armTable (B : EntranceBank k (Fin k)) {m : ℕ} (fgL fgR : Fin m → Fin k → ℝ)
    (site₁ site₂ : Fin m → Fin k) (table : Fin k → Fin k → ℝ) (e : Fin m → Bool) (a t : Fin k) :
    ℝ :=
  table a t + ∑ x ∈ Finset.univ.filter (fun x => armOwner site₁ site₂ e x = t), armVal B fgL fgR a x

/-- The reserve value in raw units. -/
noncomputable def resVal (B : EntranceBank k (Fin k)) (S : PreparedStock P) (a : Fin k) : ℝ :=
  S.bVal a * B.rawBankVal a

/-- The completed table without the arms, in reserve units. -/
noncomputable def cBase (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (table obs : Fin k → Fin k → ℝ) (a t : Fin k) : ℝ :=
  (table a t + obs a t) / resVal B S a

/-- Arm values in reserve units. -/
noncomputable def armC (S : PreparedStock P) (fg : Fin S.numForeground → Fin k → ℝ)
    (s : Fin S.numForeground) (a : Fin k) : ℝ :=
  fg s a / S.bVal a

/-- The completed table in reserve units, with the arms in orientation `e`. -/
noncomputable def cTable (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (site₁ site₂ : Fin S.numForeground → Fin k)
    (table obs : Fin k → Fin k → ℝ) (e : Fin S.numForeground → Bool) : Fin k → Fin k → ℝ :=
  physPairTable (cBase B S table obs) (armC S fgL) (armC S fgR) site₁ site₂ e

open scoped Classical in
/-- The designated edges of a table: forcing loss at least `h`. -/
noncomputable def desig (G : BipOpenGraph (Fin k) (Fin k)) (hM : G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (h : ℝ) : Finset (Fin k × Fin k) :=
  G.edges.filter (fun p : Fin k × Fin k => G.HasForcingLossAtLeast hM T h p.1 p.2)

/-- A matching supported by the minimum subsidies of the table raised on the designated edges, with
slack on the designated edges and a small total subsidy (the last clause of `SitesProp`). -/
def MatchGood (G : BipOpenGraph (Fin k) (Fin k)) (hM : G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (h S : ℝ) (M : Fin k ≃ Fin k) : Prop :=
  M ∈ G.perfectMatchings ∧
  G.IsSupportingSubsidy T M (G.minSubsidy (raisedTable T (desig G hM T h) h) M) ∧
  (∀ i l, (i, l) ∈ desig G hM T h →
    h / (k : ℝ) ≤ BipOpenGraph.supportSlack T M (G.minSubsidy (raisedTable T (desig G hM T h) h) M)
      i l) ∧
  ∑ l : Fin k, G.minSubsidy (raisedTable T (desig G hM T h) h) M l ≤ (k : ℝ) * (S + h) ∧
  (S ≤ 1 / (1000 * (k : ℝ)) ^ 14 → (k : ℝ) * (S + h) < 1 / 4)

open scoped Classical in
/-- An orientation with the guarantees of Lemma C.2 (the body of `SitesProp`). -/
def OrientGood {m : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (η q : ℝ)
    (T : (Fin m → Bool) → Fin k → Fin k → ℝ) (e : Fin m → Bool) : Prop :=
  ∃ hM : G.perfectMatchings.Nonempty,
    (min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (desig G hM (T e) (η / (1000 * (k : ℝ) ^ 2))).card ∨
      (G.filterEdges (fun p : Fin k × Fin k => ¬ G.HasForcingLossAtLeast hM (T e)
        (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).HasDivision) ∧
    (∀ i l, |T e i l - T (fun _ => false) i l| ≤ (m : ℝ) * q) ∧
    (∀ M₀ : Fin k ≃ Fin k,
      ∑ i : Fin k, G.rowShortfall (T e) M₀ i ≤
        ∑ i : Fin k, G.rowShortfall (T (fun _ => false)) M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q)) ∧
    (∀ M₀ ∈ G.perfectMatchings, ∀ S : ℝ, ∑ i : Fin k, G.rowShortfall (T e) M₀ i ≤ S →
      ∃ M, MatchGood G hM (T e) (η / (1000 * (k : ℝ) ^ 2)) S M)

lemma orientGood_of_sitesProp {m : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {z : Fin m → Fin k → ℝ} {η q : ℝ} {site₁ site₂ : Fin m → Fin k}
    (h : SitesProp G z η q site₁ site₂) (base : Fin k → Fin k → ℝ) (valP valQ : Fin m → Fin k → ℝ)
    (hz : ∀ s i, valP s i - valQ s i = z s i) :
    ∃ e, OrientGood G η q (fun e => physPairTable base valP valQ site₁ site₂ e) e := by
  obtain ⟨e, hM, h1, h2, h3, h4⟩ := h base valP valQ hz
  exact ⟨e, hM, h1, h2, h3, fun M₀ hM₀ S hS => by
    obtain ⟨M, hMm, hrest⟩ := h4 M₀ hM₀ S hS
    exact ⟨M, hMm, hrest⟩⟩

/-- The reserve payment after the completion step. -/
noncomputable def compAfterFill (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (site₁ site₂ : Fin S.numForeground → Fin k)
    (table : Fin k → Fin k → ℝ) (dflt : UnitLastOutcome k)
    (g : Fin k → List CakeSlot) (obs : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree k (UnitLastOutcome k) := by
  classical
  exact
  if hk0 : 0 < k then
  if he : ∃ e, OrientGood P.G P.η (2 * P.q) (cTable B S fgL fgR site₁ site₂ table obs) e then
    let e := Classical.choose he
    let T := cTable B S fgL fgR site₁ site₂ table obs e
    let hl := P.η / (1000 * (k : ℝ) ^ 2)
    if hMne : P.G.perfectMatchings.Nonempty then
    if hM : ∃ M, MatchGood P.G hMne T hl (∑ i : Fin k, P.G.rowShortfall T M₀ i) M then
      let M := Classical.choose hM
      let D := desig P.G hMne T hl
      let p := P.G.minSubsidy (raisedTable T D hl) M
      let c := resVal B S
      let A : Fin k → Fin k → ℝ := fun i l => c i * T i l
      let hold := ownedHold g (armPiece S) (armOwner site₁ site₂ e)
      (payClosedComparisonsSlot hk0 id S.C0 [] c (c P.r_ref) P.G p P.r_ref (Equiv.refl _)
        (hl / k) (tauParam k)).bind fun out =>
        match out with
        | .verified grants tail openVal tailVal =>
            let G' : BipOpenGraph (Fin k) (Fin k) := ⟨P.G.edges \ D⟩
            if G'.IsElementary then
              .pure (.continuation (fun t => hold t ++ grants t) tail tailVal G'
                (fun a t => A a t + openVal a t) M)
            else
              .pure (.division (fun t => hold t ++ grants t) [tail] (fun a => [tailVal a])
                (fun a t => A a t + openVal a t) G' M (fun _ _ => 0) 1 .graph)
        | .discrepant piece _ i₁ i₂ =>
            if piece.length ≤ 2 then
              (bestDiscrepantSlot i₁ i₂ (c i₁) (c i₂) piece).bind fun best =>
                (readSlots (splitAround S.C0 best.1)).map fun vals =>
                  measuredExit hold (splitAround S.C0 best.1) vals A P.G M
                    (midIdx S.C0 best.1) (gapThr k) i₂ i₁
            else .pure dflt
    else .pure dflt
    else .pure dflt
  else .pure dflt
  else .pure dflt

/-- **The comparable branch.** A non-elementary graph divides at once. Otherwise complete the
complement of the reserve and the arms (held at their sites in the default orientation), and pay on
the reserve. -/
noncomputable def runComparable (F : CalibratedFiller k P) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (site₁ site₂ : Fin S.numForeground → Fin k) :
    RWTree k (UnitLastOutcome k) := by
  classical
  exact
  if P.G.IsElementary then
    (F.run B table M S (S.C0 :: armList S) [S.C0]
      (ownedHold (fun _ => []) (armPiece S) (armOwner site₁ site₂ (fun _ => false)))
      (armTable B fgL fgR site₁ site₂ table (fun _ => false))).bind fun res =>
      match res with
      | .exit out => .pure out
      | .filled g obs M₀ =>
          compAfterFill B S fgL fgR site₁ site₂ table (graphExitUnit B table P.G M) g obs M₀
  else .pure (graphExitUnit B table P.G M)

end Comparable

/-! ### E.3: Arms, tables and exits after a payment -/

section ComparableFacts

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

lemma sum_armOwner {m : ℕ} (site₁ site₂ : Fin m → Fin k) (e : Fin m → Bool)
    (f : Fin m × Bool → ℝ) (t : Fin k) :
    ∑ x ∈ Finset.univ.filter (fun x => armOwner site₁ site₂ e x = t), f x =
      ∑ s : Fin m, ((if t = site₁ s then (if e s then f (s, true) else f (s, false)) else 0) +
        (if t = site₂ s then (if e s then f (s, false) else f (s, true)) else 0)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  simp only [armOwner, @eq_comm (Fin k) t]
  rcases Bool.eq_false_or_eq_true (e s) with h | h <;>
    simp only [h, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

lemma resVal_pos {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} (hpos : ∀ i, 0 < S.bVal i) (a : Fin k) : 0 < resVal B S a := by
  unfold resVal; rw [C.rawBankVal_eq]; exact mul_pos (hpos a) (C.hpos a)

/-- The completed table in reserve units, times the reserve, is the raw table with the arms. -/
lemma resVal_mul_cTable (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (site₁ site₂ : Fin S.numForeground → Fin k)
    (table obs : Fin k → Fin k → ℝ) (e : Fin S.numForeground → Bool) (a t : Fin k)
    (hb : S.bVal a ≠ 0) (hr : B.rawBankVal a ≠ 0) :
    resVal B S a * cTable B S fgL fgR site₁ site₂ table obs e a t =
      table a t + obs a t +
        ∑ x ∈ Finset.univ.filter (fun x => armOwner site₁ site₂ e x = t), armVal B fgL fgR a x := by
  rw [sum_armOwner]
  unfold cTable physPairTable cBase armC
  rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ (by unfold resVal; exact mul_ne_zero hb hr)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold resVal armVal
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [mul_add]
  congr 1 <;> split_ifs <;> first | rw [mul_zero] | field_simp

lemma slotListSet_armList (S : PreparedStock P) :
    slotListSet (armList S) = ⋃ x, (armSlot S x).toSet := by
  unfold armList
  rw [slotListSet_flatMap]
  ext y
  simp [armPiece]

lemma armSlot_sub {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (x : Fin S.numForeground × Bool) :
    (armSlot S x).toSet ⊆ B.bank.toSet := by
  unfold armSlot; split_ifs
  · exact (hS.hFgSub x.1).1
  · exact (hS.hFgSub x.1).2

lemma armSlot_disj_C0 {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (x : Fin S.numForeground × Bool) :
    Disjoint (armSlot S x).toSet S.C0.toSet := by
  have hC : S.C0.toSet ⊆ S.Wc.toSet := by rw [hS.hC0Def]; exact S.Wc.prefixAt_subset _
  have h := hS.hDisjWcAll.2.2.2 x.1
  unfold armSlot; split_ifs
  · exact (h.1.mono_left hC).symm
  · exact (h.2.mono_left hC).symm

lemma armSlot_cross {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    Pairwise fun x y : Fin S.numForeground × Bool => Disjoint (armSlot S x).toSet (armSlot S y).toSet := by
  rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ hne
  unfold armSlot
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hS.hDisjFgR (fun h => hne (by rw [h]))
  · exact (hS.hDisjFgLR s₂ s₁).symm
  · exact hS.hDisjFgLR s₁ s₂
  · exact hS.hDisjFgL (fun h => hne (by rw [h]))

lemma armList_disj {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) : SlotsDisjoint (armList S) :=
  slotsDisjoint_flatMap (armPiece S) (fun _ => slotsDisjoint_singleton _) _
    (Finset.nodup_toList _) fun x _ y _ hxy => by
      simp only [armPiece, slotListSet_singleton]; exact armSlot_cross hS hxy

/-- The arms as movable pieces on top of fixed bases covering the rest of `outside`. -/
lemma arms_piecesValid {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (outside : Set ℝ)
    (base : Fin k → List CakeSlot) (hbd : ∀ t, SlotsDisjoint (base t))
    (hbc : Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (base t₁)) (slotListSet (base t₂)))
    (hbA : ∀ t, Disjoint (slotListSet (base t)) (slotListSet (armList S)))
    (hcov : (⋃ t, slotListSet (base t)) ∪ slotListSet (armList S) = outside) :
    PiecesValid outside base (armPiece S) where
  base_disj := hbd
  base_cross := hbc
  piece_disj := fun _ => slotsDisjoint_singleton _
  piece_cross := fun x y hxy => by
    simp only [armPiece, slotListSet_singleton]; exact armSlot_cross hS hxy
  base_piece := fun t x => by
    refine (hbA t).mono_right ?_
    rw [slotListSet_armList, armPiece, slotListSet_singleton]
    exact Set.subset_iUnion (fun y => (armSlot S y).toSet) x
  cover := by
    rw [← hcov, slotListSet_armList]
    simp [armPiece]

/-- Arm values from the foreground readings. -/
lemma armVal_eq {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
    (hfg : FgRead B W S fgL fgR) (a : Fin k) (x : Fin S.numForeground × Bool) :
    armVal B fgL fgR a x = (W a).val (slotListSet (armPiece S x)) := by
  unfold armVal armPiece armSlot
  rw [slotListSet_singleton]
  split_ifs
  · rw [(hfg x.1 a).1, C.raw_mul_normVal]
  · rw [(hfg x.1 a).2, C.raw_mul_normVal]

/-- Holdings of the arms on top of bases: values. -/
lemma val_armHold {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
    (hfg : FgRead B W S fgL fgR) {outside : Set ℝ} {base : Fin k → List CakeSlot}
    (hv : PiecesValid outside base (armPiece S)) (site₁ site₂ : Fin S.numForeground → Fin k)
    (e : Fin S.numForeground → Bool) (a t : Fin k) :
    (W a).val (slotListSet (ownedHold base (armPiece S) (armOwner site₁ site₂ e) t)) =
      (W a).val (slotListSet (base t)) +
        ∑ x ∈ Finset.univ.filter (fun x => armOwner site₁ site₂ e x = t), armVal B fgL fgR a x := by
  rw [val_ownedHold hv]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (armVal_eq C hfg a x).symm

end ComparableFacts

/-! ### Exits after a verified payment on the reserve -/

section PayExits

variable {k : ℕ} {W : Fin k → CakeValuation} {bankSet outside H : Set ℝ}
  {hold grants : Fin k → List CakeSlot} {tail : CakeSlot}

/-- Holdings outside the paying slot, plus the payment grants inside it. -/
structure JoinHyp (W : Fin k → CakeValuation) (bankSet outside H : Set ℝ)
    (hold grants : Fin k → List CakeSlot) (tail : CakeSlot) : Prop where
  hd : ∀ t, SlotsDisjoint (hold t)
  hc : Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (hold t₁)) (slotListSet (hold t₂))
  hcov : (⋃ t, slotListSet (hold t)) = outside
  out_disj : Disjoint outside H
  out_cover : outside ∪ H = bankSet
  gd : ∀ t, SlotsDisjoint (grants t)
  gc : Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (grants t₁)) (slotListSet (grants t₂))
  gt : ∀ t, Disjoint (slotListSet (grants t)) tail.toSet
  gcov : (⋃ t, slotListSet (grants t)) ∪ tail.toSet = H

lemma JoinHyp.facts (J : JoinHyp W bankSet outside H hold grants tail) :
    (∀ t, SlotsDisjoint (hold t ++ grants t)) ∧
    (Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (hold t₁ ++ grants t₁)) (slotListSet (hold t₂ ++ grants t₂))) ∧
    (∀ t, Disjoint (slotListSet (hold t ++ grants t)) tail.toSet) ∧
    (⋃ t, slotListSet (hold t ++ grants t)) ∪ tail.toSet = bankSet ∧
    (∀ a t, (W a).val (slotListSet (hold t ++ grants t)) =
      (W a).val (slotListSet (hold t)) + (W a).val (slotListSet (grants t))) := by
  have hhold_sub : ∀ t, slotListSet (hold t) ⊆ outside := fun t => by
    rw [← J.hcov]; exact Set.subset_iUnion (fun t' => slotListSet (hold t')) t
  have hg_sub : ∀ t, slotListSet (grants t) ⊆ H := fun t => by
    rw [← J.gcov]
    exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun t' => slotListSet (grants t')) t) _
  have htail_sub : tail.toSet ⊆ H := by rw [← J.gcov]; exact Set.subset_union_right
  have hhg : ∀ t t', Disjoint (slotListSet (hold t)) (slotListSet (grants t')) :=
    fun t t' => (J.out_disj.mono_left (hhold_sub t)).mono_right (hg_sub t')
  refine ⟨fun t => slotsDisjoint_append (J.hd t) (J.gd t) (hhg t t), ?_, fun t => ?_, ?_,
    fun a t => ?_⟩
  · intro t₁ t₂ hne
    rw [slotListSet_append, slotListSet_append]
    exact Disjoint.union_left (Disjoint.union_right (J.hc hne) (hhg t₁ t₂))
      (Disjoint.union_right (hhg t₂ t₁).symm (J.gc hne))
  · rw [slotListSet_append]
    exact Disjoint.union_left ((J.out_disj.mono_left (hhold_sub t)).mono_right htail_sub) (J.gt t)
  · simp only [slotListSet_append, Set.iUnion_union_distrib]
    rw [J.hcov, Set.union_assoc, J.gcov]; exact J.out_cover
  · rw [slotListSet_append, (W a).val_union_disjoint (hhg t t) (measurableSet_slotListSet _)]

/-- The continuation after a verified payment that closed the designated edges `D`. -/
theorem joinCont_valid (J : JoinHyp W bankSet outside H hold grants tail)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores A openVal : Fin k → Fin k → ℝ)
    (tailVal : Fin k → ℝ) (D : Finset (Fin k × Fin k)) (M : Fin k ≃ Fin k)
    (hA : ∀ a t, (a, t) ∈ G.edges → A a t = scores a t + (W a).val (slotListSet (hold t)))
    (hopen : ∀ a t, (a, t) ∈ G.edges → openVal a t = (W a).val (slotListSet (grants t)))
    (htailVal : ∀ a, tailVal a = (W a).val tail.toSet)
    (htail_pos : ∀ a, 0 < (W a).val tail.toSet)
    (hD : D ⊆ G.edges) (hDne : D.Nonempty) (hM : G.IsPerfectMatching M)
    (hMD : ∀ i, (i, M i) ∉ D)
    (hshort : ∀ i l, (i, l) ∈ G.edges →
      (A i l + (W i).val (slotListSet (grants l))) -
        (A i (M i) + (W i).val (slotListSet (grants (M i)))) ≤ tauParam k * (W i).val tail.toSet)
    (hlead : ∀ i l, (i, l) ∈ D →
      30 * (W i).val tail.toSet <
        (A i (M i) + (W i).val (slotListSet (grants (M i)))) -
          (A i l + (W i).val (slotListSet (grants l)))) :
    UnitLastOutcome.Valid W id bankSet G scores
      (.continuation (fun t => hold t ++ grants t) tail tailVal ⟨G.edges \ D⟩
        (fun a t => A a t + openVal a t) M) := by
  obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := J.facts
  have hMe : ∀ i, (i, M i) ∈ G.edges := hM
  refine ⟨hjd, hjc, hjt, hjcov, htail_pos, htailVal, ?_, Finset.sdiff_subset,
    Finset.card_lt_card (Finset.sdiff_ssubset hD hDne), fun i => Finset.mem_sdiff.mpr ⟨hMe i, hMD i⟩,
    fun a => ?_, ?_⟩
  · intro a t hat
    have hat' := (Finset.mem_sdiff.mp hat).1
    change A a t + openVal a t = scores a t + (W a).val (slotListSet (hold t ++ grants t))
    rw [hjval, hA a t hat', hopen a t hat']; ring
  · refine rowShortfall_le_of_forall _ M a
      (mul_nonneg (tauParam_nonneg k) ((W a).val_nonneg _)) fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    have h := hshort a l hl'
    rw [hopen a l hl', hopen a (M a) (hMe a)]
    exact h
  · intro a b hab hnot
    have hbD : (a, b) ∈ D := by
      by_contra hnD
      exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
    have h30 := hlead a b hbD
    have hpos := htail_pos a
    change 12 * (W a).val tail.toSet <
      (scores a (M a) + (W a).val (slotListSet (hold (M a) ++ grants (M a)))) -
        (scores a b + (W a).val (slotListSet (hold b ++ grants b)))
    rw [hjval, hjval]
    have h1 := hA a b hab
    have h2 := hA a (M a) (hMe a)
    linarith

/-- The graph division after a verified payment, when the survivors are not elementary. -/
theorem joinGraph_valid (hk : 1 ≤ k) (J : JoinHyp W bankSet outside H hold grants tail)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores A openVal : Fin k → Fin k → ℝ)
    (tailVal : Fin k → ℝ) (D : Finset (Fin k × Fin k)) (M : Fin k ≃ Fin k)
    (hA : ∀ a t, (a, t) ∈ G.edges → A a t = scores a t + (W a).val (slotListSet (hold t)))
    (hopen : ∀ a t, (a, t) ∈ G.edges → openVal a t = (W a).val (slotListSet (grants t)))
    (htailVal : ∀ a, tailVal a = (W a).val tail.toSet)
    (htail_pos : ∀ a, 0 < (W a).val tail.toSet)
    (hnelem : ¬ (⟨G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)).IsElementary)
    (hM : G.IsPerfectMatching M) (hMD : ∀ i, (i, M i) ∉ D)
    (hshort : ∀ i l, (i, l) ∈ G.edges →
      (A i l + (W i).val (slotListSet (grants l))) -
        (A i (M i) + (W i).val (slotListSet (grants (M i)))) ≤ tauParam k * (W i).val tail.toSet)
    (hlead : ∀ i l, (i, l) ∈ D →
      30 * (W i).val tail.toSet <
        (A i (M i) + (W i).val (slotListSet (grants (M i)))) -
          (A i l + (W i).val (slotListSet (grants l)))) :
    UnitLastOutcome.Valid W id bankSet G scores
      (.division (fun t => hold t ++ grants t) [tail] (fun a => [tailVal a])
        (fun a t => A a t + openVal a t) ⟨G.edges \ D⟩ M (fun _ _ => 0) 1 .graph) := by
  obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := J.facts
  have hMe : ∀ i, (i, M i) ∈ G.edges := hM
  have hMs : ∀ i, (i, M i) ∈ G.edges \ D := fun i => Finset.mem_sdiff.mpr ⟨hMe i, hMD i⟩
  refine zeroRefund_valid W hk bankSet G scores _ [tail] _ _ _ M .graph hjd
    (slotsDisjoint_singleton _) hjc (fun t => by rw [slotListSet_singleton]; exact hjt t)
    (by rw [slotListSet_singleton]; exact hjcov) (fun a => by simp [htailVal a])
    (fun a t hat => ?_) Finset.sdiff_subset (fun a b hab hnot => ?_) hMs (fun a => ?_) ?_ ?_
  · have hat' := (Finset.mem_sdiff.mp hat).1
    change A a t + openVal a t = scores a t + (W a).val (slotListSet (hold t ++ grants t))
    rw [hjval, hA a t hat', hopen a t hat']; ring
  · refine ⟨M a, hMs a, ?_⟩
    have hbD : (a, b) ∈ D := by
      by_contra hnD
      exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
    have h30 := hlead a b hbD
    have hpos := htail_pos a
    rw [slotListSet_singleton, hjval, hjval]
    have h1 := hA a b hab
    have h2 := hA a (M a) (hMe a)
    linarith
  · rw [slotListSet_singleton]
    refine rowShortfall_le_of_forall _ M a
      (mul_nonneg (tauParam_nonneg k) ((W a).val_nonneg _)) fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    have h := hshort a l hl'
    change (A a l + openVal a l) - (A a (M a) + openVal a (M a)) ≤ _
    rw [hopen a l hl', hopen a (M a) (hMe a)]
    exact h
  · exact graphEv_valid W _ (slotsDisjoint_singleton _)
      (fun a => by rw [slotListSet_singleton]; exact htail_pos a) hnelem
  · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)

end PayExits

/-! ### E.4: Specification of the comparable branch -/

/-- Numerical requirements of the comparable branch (they hold for `lastStockParams`). -/
structure CompNumeric (k : ℕ) (P : StockParams (Fin k) (Fin k)) : Prop where
  hη1 : P.η ≤ 1
  hS : (k : ℝ) * fillTol k + 2 * (k : ℝ) * ((P.m : ℝ) * (2 * P.q)) ≤ 1 / (1000 * (k : ℝ)) ^ 14
  hτ : (k : ℝ) * (((k : ℝ) * fillTol k + 2 * (k : ℝ) * ((P.m : ℝ) * (2 * P.q))) +
    P.η / (1000 * (k : ℝ) ^ 2)) ≤ tauParam k
  hgap : ∀ c : ℝ, 0 < c → gapThr k ≤
    paymentReadTol (tauParam k) (paymentRefTailFrac (P.η / (1000 * (k : ℝ) ^ 2) / k) c c) / 2

lemma diff_union_cancel {U Cs A : Set ℝ} (hA : A ⊆ U) (hAC : Disjoint A Cs) :
    (U \ (Cs ∪ A)) ∪ A = U \ Cs := by
  ext x; constructor
  · rintro (⟨hxU, hxCA⟩ | hxA)
    · exact ⟨hxU, fun hC => hxCA (Or.inl hC)⟩
    · exact ⟨hA hxA, fun hC => Set.disjoint_left.mp hAC hxA hC⟩
  · rintro ⟨hxU, hxC⟩
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · exact Or.inl ⟨hxU, fun h => h.elim hxC hxA⟩

lemma rowShortfall_scale {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {X Y : Fin k → Fin k → ℝ}
    {c : Fin k → ℝ} {M : Fin k ≃ Fin k} {a : Fin k} (hc : 0 < c a) (hM : (a, M a) ∈ G.edges)
    (hXY : ∀ t, X a t = c a * Y a t) :
    G.rowShortfall Y M a ≤ G.rowShortfall X M a / c a := by
  refine rowShortfall_le_of_forall _ M a
    (div_nonneg (BipOpenGraph.rowShortfall_nonneg_of_mem X hM) hc.le) fun l hl => ?_
  rw [le_div_iff₀ hc]
  have h := BipOpenGraph.sub_le_rowShortfall (G := G) X M hl
  rw [hXY, hXY] at h
  linarith

lemma armList_sub_unit {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    slotListSet (armList S) ⊆ Set.Ioc 0 1 := by
  rw [slotListSet_armList]
  refine Set.iUnion_subset fun x => ?_
  have h := armSlot_sub hS x; rw [C.hbank] at h; exact h

lemma armList_disj_C0 {n k : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    Disjoint (slotListSet (armList S)) S.C0.toSet := by
  rw [slotListSet_armList, Set.disjoint_iUnion_left]
  exact fun x => armSlot_disj_C0 hS x

theorem compAfterFill_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (hN : CompNumeric k P)
    (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (site₁ site₂ : Fin S.numForeground → Fin k)
    (hS : PreparedStockValid B W P S) (hcomp : S.kind = .comparable)
    (hfg : FgRead B W S fgL fgR) (hpos : ∀ i, 0 < S.bVal i)
    (hsites : SitesProp P.G (zScore fgL fgR S.bVal) P.η (2 * P.q) site₁ site₂)
    (dflt : UnitLastOutcome k)
    (g : Fin k → List CakeSlot) (obs : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (hfill : FillPost W P table (S.C0 :: armList S) [S.C0]
      (armTable B fgL fgR site₁ site₂ table (fun _ => false)) (.filled g obs M₀)) :
    RWTree.Spec W (BranchPost W P table) (P.G.numEdges + 8 * k + 6)
      (compAfterFill B S fgL fgR site₁ site₂ table dflt g obs M₀) := by
  classical
  obtain ⟨hgd, hgc, hgcov, hobs, hM₀, hshort0⟩ := hfill
  have hk0 : 0 < k := C.hk
  have hm : S.numForeground = P.m := (hS.hNonemptyCutoff (by rw [hcomp]; decide)).2.2.1
  have hz : ∀ s i, armC S fgL s i - armC S fgR s i = zScore fgL fgR S.bVal s i := by
    intro s i; unfold armC zScore; rw [sub_div]
  have he : ∃ e, OrientGood P.G P.η (2 * P.q) (cTable B S fgL fgR site₁ site₂ table obs) e :=
    orientGood_of_sitesProp hsites (cBase B S table obs) (armC S fgL) (armC S fgR) hz
  unfold compAfterFill
  rw [dite_eq_left hk0, dite_eq_left he]
  dsimp only
  obtain ⟨hMne, hc1, hc2, hc3, hc4⟩ := Classical.choose_spec he
  set e := Classical.choose he with he_def
  set T := cTable B S fgL fgR site₁ site₂ table obs e with hT_def
  set hl := P.η / (1000 * (k : ℝ) ^ 2) with hl_def
  rw [dite_eq_left hMne]
  have hM₀m : M₀ ∈ P.G.perfectMatchings := P.G.mem_perfectMatchings.mpr hM₀
  have hMex : ∃ Mx, MatchGood P.G hMne T hl (∑ i : Fin k, P.G.rowShortfall T M₀ i) Mx :=
    hc4 M₀ hM₀m _ le_rfl
  rw [dite_eq_left hMex]
  obtain ⟨hMxm, hsupp, hslack, hsum, hsmall⟩ := Classical.choose_spec hMex
  set Mx := Classical.choose hMex with hMx_def
  set D := desig P.G hMne T hl with hD_def
  set p := P.G.minSubsidy (raisedTable T D hl) Mx with hp_def
  set c := resVal B S with hc_def
  have hcpos : ∀ i, 0 < c i := resVal_pos C hpos
  have hbne : ∀ i, S.bVal i ≠ 0 := fun i => (hpos i).ne'
  have hrne : ∀ i, B.rawBankVal i ≠ 0 := fun i => by rw [C.rawBankVal_eq]; exact (C.hpos i).ne'
  have hcval : ∀ i, c i = (W i).val S.C0.toSet := fun i => reserveVal_eq C hS i
  have hMx : P.G.IsPerfectMatching Mx := P.G.mem_perfectMatchings.mp hMxm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast C.hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hl_pos : 0 < hl := by rw [hl_def]; have := P.hη_pos; positivity
  have hC0 := C0_subset_unit C hS
  -- the completed table at the default orientation has shortfall at most `fillTol` in `C` units
  have hT0 : ∀ i, P.G.rowShortfall (cTable B S fgL fgR site₁ site₂ table obs (fun _ => false))
      M₀ i ≤ fillTol k := by
    intro i
    have h1 := rowShortfall_scale (G := P.G)
      (X := fun a' t => armTable B fgL fgR site₁ site₂ table (fun _ => false) a' t + obs a' t)
      (Y := cTable B S fgL fgR site₁ site₂ table obs (fun _ => false)) (c := c) (M := M₀)
      (hcpos i) (hM₀ i) (fun t => by
        rw [hc_def, resVal_mul_cTable B S fgL fgR site₁ site₂ table obs _ i t (hbne i) (hrne i)]
        unfold armTable; ring)
    have h2 := hshort0 i
    rw [slotListSet_singleton, ← hcval] at h2
    calc _ ≤ _ := h1
      _ ≤ fillTol k * c i / c i := div_le_div_of_nonneg_right h2 (hcpos i).le
      _ = fillTol k := mul_div_cancel_right₀ _ (hcpos i).ne'
  have hS0 : ∑ i, P.G.rowShortfall T M₀ i ≤
      (k : ℝ) * fillTol k + 2 * (k : ℝ) * ((P.m : ℝ) * (2 * P.q)) := by
    have h3 := hc3 M₀
    have h4 : ∑ i, P.G.rowShortfall (cTable B S fgL fgR site₁ site₂ table obs (fun _ => false))
        M₀ i ≤ (k : ℝ) * fillTol k := by
      calc _ ≤ ∑ _i : Fin k, fillTol k := Finset.sum_le_sum fun i _ => hT0 i
        _ = (k : ℝ) * fillTol k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmR : (S.numForeground : ℝ) = (P.m : ℝ) := by exact_mod_cast hm
    rw [hmR] at h3
    linarith
  have hS0' := hS0.trans hN.hS
  have hp0 : ∀ l, 0 ≤ p l := hsupp.1
  have hpsum4 : ∑ l, p l ≤ 1 / 4 := (hsum.trans (hsmall hS0').le)
  have hpsum : ∑ l, p l ≤ tauParam k :=
    calc ∑ l, p l ≤ (k : ℝ) * (∑ i, P.G.rowShortfall T M₀ i + hl) := hsum
      _ ≤ (k : ℝ) * (((k : ℝ) * fillTol k + 2 * (k : ℝ) * ((P.m : ℝ) * (2 * P.q))) + hl) :=
        mul_le_mul_of_nonneg_left (by linarith) hkpos.le
      _ ≤ tauParam k := hN.hτ
  have hAT : (fun i l => c i * T i l / c i) = T := by
    funext i l; exact mul_div_cancel_left₀ _ (hcpos i).ne'
  have hsupp' : P.G.IsSupportingSubsidy (fun i l => c i * T i l / c i) Mx p := by
    rw [hAT]; exact hsupp
  have hslack' : ∀ i l, (i, l) ∈ D →
      hl / k ≤ BipOpenGraph.supportSlack (fun i l => c i * T i l / c i) Mx p i l := by
    rw [hAT]; exact hslack
  have hMD : ∀ i, (i, Mx i) ∉ D := by
    intro i hi
    have h1 := hslack i (Mx i) hi
    unfold BipOpenGraph.supportSlack at h1
    rw [sub_self] at h1
    have : 0 < hl / k := div_pos hl_pos hkpos
    linarith
  have hDsub : D ⊆ P.G.edges := Finset.filter_subset _ _
  have hcvalL : ∀ i, c i = (W (id i)).val (slotListSet [S.C0]) := fun i => by
    rw [slotListSet_singleton]; exact hcval i
  obtain ⟨-, he_pos, hpay⟩ := payClosedComparisonsSlot_spec W hk0 (Fintype.card_fin k) id
    P.r_ref S.C0 [] (List.pairwise_singleton _ _) c (c P.r_ref) hcvalL hcpos (hcval P.r_ref)
    (hcpos P.r_ref) P.G (fun i l => c i * T i l) Mx p D (Equiv.refl _) hMx hsupp' hpsum4 hDsub
    hslack' (div_pos hl_pos hkpos) (tauParam_pos' C.hk)
  obtain ⟨qs, hshape⟩ := payClosed_shape W hk0 P.r_ref S.C0 c (c P.r_ref) hcvalL hcpos
    (hcval P.r_ref) (hcpos P.r_ref) P.G p hp0 hpsum4 (div_pos hl_pos hkpos) (τ' := tauParam k)
  -- the holdings outside the reserve
  have hA_sub := armList_sub_unit C hS
  have hA_disj := armList_disj_C0 hS
  have hgsub : ∀ t, slotListSet (g t) ⊆ Set.Ioc 0 1 \ (S.C0.toSet ∪ slotListSet (armList S)) :=
    fun t => by
      rw [← slotListSet_cons, ← hgcov]; exact Set.subset_iUnion (fun t' => slotListSet (g t')) t
  have hv : PiecesValid (Set.Ioc 0 1 \ S.C0.toSet) g (armPiece S) := by
    refine arms_piecesValid hS _ g hgd hgc (fun t => ?_) ?_
    · exact Set.disjoint_of_subset_left (hgsub t)
        (Set.disjoint_sdiff_left.mono_right Set.subset_union_right)
    · rw [hgcov, slotListSet_cons]; exact diff_union_cancel hA_sub hA_disj
  set hold := ownedHold g (armPiece S) (armOwner site₁ site₂ e) with hhold_def
  have hhold_sub : ∀ t, slotListSet (hold t) ⊆ Set.Ioc 0 1 \ S.C0.toSet := fun t => by
    rw [← ownedHold_cover hv (armOwner site₁ site₂ e)]
    exact Set.subset_iUnion (fun t' => slotListSet (hold t')) t
  have hA : ∀ a t, (a, t) ∈ P.G.edges →
      c a * T a t = table a t + (W a).val (slotListSet (hold t)) := by
    intro a t hat
    rw [hc_def, hT_def, resVal_mul_cTable B S fgL fgR site₁ site₂ table obs e a t (hbne a) (hrne a),
      hhold_def, val_armHold C hfg hv site₁ site₂ e a t, hobs a t hat]
    ring
  have hcover_out : (Set.Ioc 0 1 \ S.C0.toSet) ∪ S.C0.toSet = Set.Ioc 0 1 := by
    rw [Set.sdiff_union_self, Set.union_eq_left.mpr hC0]
  have hbud : (1 + ([] : List CakeSlot).length + 1 + 3 * k + 2 * k * (([] : List CakeSlot).length + 1) +
      ∑ l : Fin k, ((P.G.readers l).image id).card) + (4 + 3 * k) ≤ P.G.numEdges + 8 * k + 6 := by
    have hsum_r : ∑ l : Fin k, ((P.G.readers l).image id).card = P.G.numEdges := by
      simp only [Finset.image_id]; exact P.G.sum_titleDeg
    rw [hsum_r]; simp only [List.length_nil]; omega
  refine ((spec_and hpay hshape).bind (q₂ := 4 + 3 * k) fun out hout => ?_).mono_budget hbud
  obtain ⟨hout, hshp⟩ := hout
  rcases out with ⟨grants, tail, openVal, tailVal⟩ | ⟨piece, pieceVal, i₁, i₂⟩
  · -- a verified payment: continuation or graph division
    obtain ⟨hgd', htail_sub, hgc', hgt', hgcov', htailVal, hopen, htail_pos, hshortP, hleadP⟩ :=
      hout
    have J : JoinHyp W (Set.Ioc 0 1) (Set.Ioc 0 1 \ S.C0.toSet) S.C0.toSet hold grants tail :=
      { hd := ownedHold_disj hv _
        hc := ownedHold_cross hv _
        hcov := ownedHold_cover hv _
        out_disj := Set.disjoint_sdiff_left
        out_cover := hcover_out
        gd := hgd'
        gc := hgc'
        gt := hgt'
        gcov := by rw [hgcov', slotListSet_singleton] }
    dsimp only
    split_ifs with hG'
    · -- the survivors are elementary: Lemma C.2 deleted a large batch
      have hdivEq : P.G.filterEdges (fun p : Fin k × Fin k =>
          ¬ P.G.HasForcingLossAtLeast hMne T hl p.1 p.2) = ⟨P.G.edges \ D⟩ := by
        unfold BipOpenGraph.filterEdges
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, hD_def, desig]
        tauto
      have hcard : min S.numForeground (Finset.univ.sup P.G.buyerDeg) ≤ 32 * D.card := by
        rcases hc1 with h | h
        · exact h
        · exfalso; rw [hdivEq] at h; exact h.not_connected hG'.1
      have hdeg : 1 ≤ Finset.univ.sup P.G.buyerDeg := by
        have h0 : P.G.buyerDeg ⟨0, hk0⟩ ≤ Finset.univ.sup P.G.buyerDeg :=
          Finset.le_sup (Finset.mem_univ _)
        have h1 : 0 < P.G.buyerDeg ⟨0, hk0⟩ :=
          Finset.card_pos.mpr ⟨_, P.G.mem_neighbors.mpr (hM₀ ⟨0, hk0⟩)⟩
        omega
      have hm1 : 1 ≤ S.numForeground := hm ▸ P.hm1
      have hDcard : 1 ≤ D.card := by
        have : 1 ≤ min S.numForeground (Finset.univ.sup P.G.buyerDeg) := le_min hm1 hdeg
        omega
      have hDne : D.Nonempty := Finset.card_pos.mp hDcard
      refine .pure ⟨joinCont_valid J P.G table (fun i l => c i * T i l) openVal tailVal D Mx
        hA hopen htailVal htail_pos hDsub hDne hMx hMD hshortP hleadP, Or.inl ?_⟩
      have hsd := Finset.card_sdiff_add_card_eq_card hDsub
      have hcard' : ((min S.numForeground (Finset.univ.sup P.G.buyerDeg) : ℕ) : ℝ) ≤
          32 * (D.card : ℝ) := by exact_mod_cast hcard
      rw [hm, Nat.cast_min] at hcard'
      change min (P.m : ℝ) _ / 32 ≤ (P.G.edges.card : ℝ) - ((P.G.edges \ D).card : ℝ)
      rw [← hsd]; push_cast
      linarith
    · exact .pure ⟨joinGraph_valid C.hk J P.G table (fun i l => c i * T i l) openVal tailVal D Mx
        hA hopen htailVal htail_pos hG' hMx hMD hshortP hleadP, trivial⟩
  · -- a failed payment: a measured division on the reserve
    obtain ⟨hpw, hsub, hpv, hgap⟩ := hout
    have hlen : piece.length ≤ 2 := hshp
    dsimp only
    rw [ite_eq_left hlen]
    have hgap' : paymentReadTol (tauParam k) (paymentRefTailFrac (hl / k) (c P.r_ref) (c P.r_ref)) ≤
        |(W i₂).val (slotListSet piece) / c i₂ - (W i₁).val (slotListSet piece) / c i₁| := by
      rw [show (W i₂).val (slotListSet piece) = pieceVal i₂ from (hpv i₂).symm,
        show (W i₁).val (slotListSet piece) = pieceVal i₁ from (hpv i₁).symm]
      exact hgap
    refine ((singleSlotOfDiscrepantPiece_spec W i₁ i₂ (c i₁) (c i₂) piece hpw he_pos
      hgap').mono_budget (show 2 * piece.length ≤ 4 by omega)).bind (q₂ := 3 * k)
        fun best hbest => ?_
    obtain ⟨hmem, hbsub, -, -, hbgap⟩ := hbest
    have hbC0 : best.1.toSet ⊆ S.C0.toSet := by
      have h := hbsub.trans hsub; rw [slotListSet_singleton] at h; exact h
    refine ((readSlots_spec W (splitAround S.C0 best.1)).mono_budget
      (by rw [splitAround_length, mul_comm])).map fun vals hvals => ?_
    refine ⟨hostMeasured_valid W C.hk (Set.Ioc 0 1) P.G table hold S.C0 best.1 hbC0 vals
      (fun i l => c i * T i l) Mx (gapThr k) i₂ i₁ (ownedHold_disj hv _) (ownedHold_cross hv _)
      (fun t => Set.disjoint_of_subset_left (hhold_sub t) Set.disjoint_sdiff_left)
      (by rw [ownedHold_cover hv]; exact hcover_out) hvals hA hMx (fun a => ?_)
      (fun a => (hcval a) ▸ hcpos a) le_rfl ?_, trivial⟩
    · refine rowShortfall_le_of_forall _ Mx a
        (mul_nonneg (tauParam_nonneg k) ((W a).val_nonneg _)) fun l hl' => ?_
      have h1 := hsupp.2 a l hl'
      have h2 : p (Mx a) ≤ ∑ l, p l :=
        Finset.single_le_sum (f := p) (fun l _ => hp0 l) (Finset.mem_univ _)
      have h3 := hp0 l
      have h4 : T a l - T a (Mx a) ≤ tauParam k := by linarith
      rw [← hcval a]
      calc c a * T a l - c a * T a (Mx a) = c a * (T a l - T a (Mx a)) := by ring
        _ ≤ c a * tauParam k := mul_le_mul_of_nonneg_left h4 (hcpos a).le
        _ = tauParam k * c a := mul_comm _ _
    · have hlen_pos : (0 : ℝ) < piece.length :=
        Nat.cast_pos.mpr (List.length_pos_of_mem hmem)
      have hlen2 : (piece.length : ℝ) ≤ 2 := by exact_mod_cast hlen
      have he2 : paymentReadTol (tauParam k) (paymentRefTailFrac (hl / k) (c P.r_ref) (c P.r_ref)) / 2 ≤
          paymentReadTol (tauParam k) (paymentRefTailFrac (hl / k) (c P.r_ref) (c P.r_ref)) /
            (piece.length : ℝ) :=
        div_le_div_of_nonneg_left he_pos.le hlen_pos hlen2
      rw [← hcval i₂, ← hcval i₁]
      exact ((hN.hgap _ (hcpos P.r_ref)).trans he2).trans hbgap


/-- **Specification of the comparable branch.** -/
theorem runComparable_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (hN : CompNumeric k P) (F : CalibratedFiller k P)
    (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (site₁ site₂ : Fin S.numForeground → Fin k)
    (hcs : CalibratedPost B W P (.comparable S fgL fgR site₁ site₂)) :
    RWTree.Spec W (BranchPost W P table) ((F.C_fill + 20) * (P.G.numEdges + k * P.m + k))
      (runComparable F B table M S fgL fgR site₁ site₂) := by
  classical
  obtain ⟨hS, hcomp, hfg, hpos, hsites⟩ := hcs
  unfold runComparable
  by_cases hElem : P.G.IsElementary
  · rw [ite_eq_left hElem]
    have hA_sub := armList_sub_unit C hS
    have hA_disj := armList_disj_C0 hS
    have hv0 : PiecesValid (slotListSet (armList S)) (fun _ => []) (armPiece S) :=
      arms_piecesValid hS _ (fun _ => []) (fun _ => slotsDisjoint_nil) (fun _ _ _ => by simp)
        (fun _ => by simp) (by simp)
    have hheld_sub : ∀ t, slotListSet (ownedHold (fun _ => []) (armPiece S)
        (armOwner site₁ site₂ (fun _ => false)) t) ⊆ slotListSet (armList S) := fun t => by
      rw [← ownedHold_cover hv0 (armOwner site₁ site₂ (fun _ => false))]
      exact Set.subset_iUnion (fun t' => slotListSet (ownedHold (fun _ => []) (armPiece S)
        (armOwner site₁ site₂ (fun _ => false)) t')) t
    have hpre : FillPre W B P table M S (S.C0 :: armList S) [S.C0]
        (ownedHold (fun _ => []) (armPiece S) (armOwner site₁ site₂ (fun _ => false)))
        (armTable B fgL fgR site₁ site₂ table (fun _ => false)) :=
      { ctx := C
        hS := hS
        hX := slotsDisjoint_cons (armList_disj hS) hA_disj.symm
        hXsub := by
          rw [slotListSet_cons]; exact Set.union_subset (C0_subset_unit C hS) hA_sub
        hR := Or.inr ⟨rfl, by rw [hcomp]; decide⟩
        hXarms := by
          rw [slotListSet_cons, slotListSet_armList]
          refine Set.union_subset_union le_rfl (Set.iUnion_subset fun x => ?_)
          refine Set.subset_iUnion_of_subset x.1 ?_
          unfold armSlot; split_ifs
          · exact Set.subset_union_left
          · exact Set.subset_union_right
        hXlen := by
          have hnf_eq : S.numForeground = P.m := (hS.hNonemptyCutoff (by rw [hcomp]; decide)).2.2.1
          have hal : (armList S).length = 2 * S.numForeground := by
            unfold armList armPiece
            have h1 : ∀ l : List (Fin S.numForeground × Bool),
                (l.flatMap fun x => [armSlot S x]).length = l.length := by
              intro l; induction l with
              | nil => rfl
              | cons _ tl ih => simp [ih]
            rw [h1, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, Nat.mul_comm]
          simp only [List.length_cons, hal, hnf_eq]; omega
        held_arms := fun t => by
          have hnf_eq : S.numForeground = P.m := (hS.hNonemptyCutoff (by rw [hcomp]; decide)).2.2.1
          constructor
          · unfold ownedHold armPiece
            simp only [List.nil_append]
            have h1 : ∀ l : List (Fin S.numForeground × Bool),
                (l.flatMap fun x => [armSlot S x]).length = l.length := by
              intro l; induction l with
              | nil => rfl
              | cons _ tl ih => simp [ih]
            rw [h1, Finset.length_toList]
            calc (Finset.univ.filter fun i => armOwner site₁ site₂ (fun _ => false) i = t).card
                ≤ (Finset.univ : Finset (Fin S.numForeground × Bool)).card := Finset.card_le_univ _
              _ = 2 * P.m := by
                  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
                    hnf_eq, Nat.mul_comm]
          · intro H hH
            unfold ownedHold armPiece at hH
            simp only [List.nil_append, List.mem_flatMap, List.mem_singleton] at hH
            obtain ⟨x, _, rfl⟩ := hH
            refine ⟨x.1, ?_⟩
            unfold armSlot; split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
        held_disj := ownedHold_disj hv0 _
        held_cross := ownedHold_cross hv0 _
        held_R := fun t => by
          rw [slotListSet_singleton]; exact hA_disj.mono_left (hheld_sub t)
        cover := by
          rw [ownedHold_cover hv0, slotListSet_singleton, slotListSet_cons, Set.union_comm]
        hA0 := fun a t _ => by
          rw [val_armHold C hfg hv0 site₁ site₂ (fun _ => false) a t]
          unfold armTable
          simp }
    have hN1 : 1 ≤ P.G.numEdges + k * P.m + k := by have := C.hk; omega
    have hbud : F.C_fill * (P.G.numEdges + k * P.m + k) + (P.G.numEdges + 8 * k + 6) ≤
        (F.C_fill + 20) * (P.G.numEdges + k * P.m + k) := by
      rw [add_mul]; nlinarith
    refine ((F.spec W B table M S _ _ _ _ hpre).bind (q₂ := P.G.numEdges + 8 * k + 6)
      fun res hres => ?_).mono_budget hbud
    rcases res with out | ⟨g, obs, M₀⟩
    · exact .pure hres
    · exact compAfterFill_spec C hN S fgL fgR site₁ site₂ hS hcomp hfg hpos
        (hsites hElem hN.hη1) _ g obs M₀ hres
  · rw [ite_eq_right hElem]
    exact .pure ⟨graphExitUnit_valid C hElem, trivial⟩

/-! ## Part F: The default parameters and the dispatcher

### F.1: Numerics of `lastStockParams` -/

section LastNumeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma comp_S_bound {m : ℕ} (hmk : m ≤ k) :
    (k : ℝ) * fillTol k + 2 * (k : ℝ) * ((m : ℝ) * (2 * lastQ k)) ≤
      ypow k 15 / 1000 + 4 * ypow k 496 / 1000000 := by
  rw [fillTol_eq, lastQ_eq_ypow]
  have hky := k_mul_yB hk
  have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e16 : ypow k 16 = ypow k 1 * ypow k 15 := by rw [← ypow_add]
  have e498 : ypow k 498 = ypow k 1 * (ypow k 1 * ypow k 496) := by rw [← ypow_add, ← ypow_add]
  rw [e16, e498]
  have h496 := (ypow_pos hk 496).le
  have hy1 := (yB_pos hk).le
  generalize ypow k 15 = a at *
  generalize ypow k 496 = b at *
  generalize ypow k 1 = y at *
  have h1 : (k : ℝ) * (y * a) = a / 1000 := by rw [← mul_assoc, hky]; ring
  have h2 : (m : ℝ) * (y * (y * b)) ≤ (k : ℝ) * (y * (y * b)) :=
    mul_le_mul_of_nonneg_right hmk' (by positivity)
  have h3 : (k : ℝ) * ((k : ℝ) * (y * (y * b))) = b / 1000000 := by
    have : (k : ℝ) * ((k : ℝ) * (y * (y * b))) = ((k : ℝ) * y) * (((k : ℝ) * y) * b) := by ring
    rw [this, hky]; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma comp_hS {m : ℕ} (hmk : m ≤ k) :
    (k : ℝ) * fillTol k + 2 * (k : ℝ) * ((m : ℝ) * (2 * lastQ k)) ≤ 1 / (1000 * (k : ℝ)) ^ 14 := by
  refine (comp_S_bound hk hmk).trans ?_
  rw [inv_pow_eq_ypow]
  have h1 : ypow k 15 ≤ ypow k 14 := ypow_anti hk (by norm_num)
  have h2 : ypow k 496 ≤ ypow k 14 := ypow_anti hk (by norm_num)
  have h3 := ypow_pos hk 14
  linarith

lemma comp_hτ {m : ℕ} (hmk : m ≤ k) :
    (k : ℝ) * (((k : ℝ) * fillTol k + 2 * (k : ℝ) * ((m : ℝ) * (2 * lastQ k))) +
      lastEta k / (1000 * (k : ℝ) ^ 2)) ≤ tauParam k := by
  have hS := comp_S_bound hk hmk
  have hky := k_mul_yB hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hη : (k : ℝ) * (lastEta k / (1000 * (k : ℝ) ^ 2)) = ypow k 1412 := by
    rw [lastEta_eq_ypow, show (1412 : ℕ) = 1411 + 1 by norm_num, ypow_add, ypow_one]
    field_simp
  have e15 : ypow k 15 = ypow k 1 * ypow k 14 := by rw [← ypow_add]
  have e496 : ypow k 496 = ypow k 1 * ypow k 495 := by rw [← ypow_add]
  have hkS : (k : ℝ) * ((k : ℝ) * fillTol k + 2 * (k : ℝ) * ((m : ℝ) * (2 * lastQ k))) ≤
      ypow k 14 / 1000000 + 4 * ypow k 495 / 1000000000 := by
    have := mul_le_mul_of_nonneg_left hS hk0.le
    rw [e15, e496] at this
    have h1 : (k : ℝ) * (ypow k 1 * ypow k 14 / 1000 + 4 * (ypow k 1 * ypow k 495) / 1000000) =
        ypow k 14 / 1000000 + 4 * ypow k 495 / 1000000000 := by
      have : (k : ℝ) * (ypow k 1 * ypow k 14 / 1000 + 4 * (ypow k 1 * ypow k 495) / 1000000) =
          ((k : ℝ) * ypow k 1) * (ypow k 14 / 1000 + 4 * ypow k 495 / 1000000) := by ring
      rw [this, hky]; ring
    linarith
  rw [mul_add, hη, tauParam_eq_ypow]
  have h1 : ypow k 14 ≤ ypow k 12 := ypow_anti hk (by norm_num)
  have h2 : ypow k 495 ≤ ypow k 12 := ypow_anti hk (by norm_num)
  have h3 : ypow k 1412 ≤ ypow k 12 / 2 := by
    have h4 : ypow k 1412 = ypow k 1 * ypow k 1411 := by rw [← ypow_add]
    have h5 : ypow k 1411 ≤ ypow k 12 := ypow_anti hk (by norm_num)
    have h6 := yB_le hk
    have h7 := (ypow_pos hk 1411).le
    rw [h4]; nlinarith
  have := ypow_pos hk 12
  linarith

lemma comp_hgap (c : ℝ) (hc : 0 < c) :
    gapThr k ≤ paymentReadTol (tauParam k)
      (paymentRefTailFrac (lastEta k / (1000 * (k : ℝ) ^ 2) / k) c c) / 2 := by
  have hky := k_mul_yB hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set h := lastEta k / (1000 * (k : ℝ) ^ 2) / k with h_def
  -- `h ≥ (1000 k)^{-1414}`
  have hh : ypow k 1414 ≤ h := by
    rw [h_def, lastEta_eq_ypow, show (1414 : ℕ) = 1411 + 3 by norm_num, ypow_add, div_div,
      le_div_iff₀ (by positivity)]
    have e3 : ypow k 3 = ypow k 1 * (ypow k 1 * ypow k 1) := by rw [← ypow_add, ← ypow_add]
    have hX : ypow k 3 * (1000 * (k : ℝ) ^ 2 * k) ≤ 1 := by
      rw [e3]
      have : ypow k 1 * (ypow k 1 * ypow k 1) * (1000 * (k : ℝ) ^ 2 * k) =
          1000 * (((k : ℝ) * ypow k 1) * (((k : ℝ) * ypow k 1) * ((k : ℝ) * ypow k 1))) := by ring
      rw [this, hky]; norm_num
    have hp := (ypow_pos hk 1411).le
    calc ypow k 1411 * ypow k 3 * (1000 * (k : ℝ) ^ 2 * k)
        = ypow k 1411 * (ypow k 3 * (1000 * (k : ℝ) ^ 2 * k)) := by ring
      _ ≤ ypow k 1411 * 1 := mul_le_mul_of_nonneg_left hX hp
      _ = ypow k 1411 := mul_one _
  have hh1 : h ≤ 1 := by
    rw [h_def]
    have hη := lastEta_le_one hk
    have hη0 := (lastEta_pos hk).le
    have hd : (1 : ℝ) ≤ 1000 * (k : ℝ) ^ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    rw [div_div, div_le_one (by positivity)]
    linarith
  have hb : h / 40 ≤ paymentRefTailFrac h c c := by
    unfold paymentRefTailFrac
    rw [div_self hc.ne']
    exact le_min (le_min le_rfl (by linarith)) (by linarith)
  have hτ1 : tauParam k ≤ 1 := tauParam_le_one hk
  have hτ0 : 0 < tauParam k := tauParam_pos' hk
  have hbpos : 0 < h / 40 := by have := ypow_pos hk 1414; linarith
  have hread : tauParam k * (h / 40) / 10 ≤
      paymentReadTol (tauParam k) (paymentRefTailFrac h c c) := by
    unfold paymentReadTol
    rw [min_eq_left hτ1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hτ0.le) (by norm_num)
  have hlow : gapThr k ≤ tauParam k * (h / 40) / 10 / 2 := by
    rw [gapThr_eq, tauParam_eq_ypow]
    have e : ypow k 19000 ≤ ypow k 1 * ypow k 1426 := by
      rw [← ypow_add]; exact ypow_anti hk (by norm_num)
    have e2 : ypow k 1426 = ypow k 12 * ypow k 1414 := by rw [← ypow_add]
    have hy := yB_le hk
    have hp12 := (ypow_pos hk 12).le
    have hp := (ypow_pos hk 1426).le
    have h3 : ypow k 12 * ypow k 1414 ≤ ypow k 12 * h := mul_le_mul_of_nonneg_left hh hp12
    rw [e2] at e hp
    generalize ypow k 12 * ypow k 1414 = u at *
    generalize ypow k 19000 = v at *
    nlinarith
  linarith

end LastNumeric

/-- The comparable numerics at the default parameters. -/
lemma lastStockParams_compNumeric {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) :
    CompNumeric k (lastStockParams k m hm1 hmk G r d) where
  hη1 := lastEta_le_one (hm1.trans hmk)
  hS := comp_hS (hm1.trans hmk) hmk
  hτ := comp_hτ (hm1.trans hmk) hmk
  hgap := comp_hgap (hm1.trans hmk)

lemma lastStockParams_gapδ {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) :
    gapThr k ≤ (lastStockParams k m hm1 hmk G r d).δ_raw :=
  gapThr_le_lastDelta (hm1.trans hmk)

lemma lastStockParams_excess {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) :
    gapThr k ≤ (lastStockParams k m hm1 hmk G r d).F - (lastStockParams k m hm1 hmk G r d).δ_raw -
      2 * (lastStockParams k m hm1 hmk G r d).δ_raw / (lastStockParams k m hm1 hmk G r d).q :=
  gapThr_le_excess (hm1.trans hmk)

/-! ### F.2: The dispatcher -/

/-- The `.fine` constructor, which `OracleLastStep2c` handles. -/
def IsFineState {k : ℕ} {P : StockParams (Fin k) (Fin k)} : CalibratedLastState P → Prop
  | .fine .. => True
  | _ => False

/-- The non-fine branches in restricted coordinates (a tree on the `k` buyers). The `.fine`
constructor is not handled here and gets a placeholder. -/
noncomputable def nonFineInner {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (F : CalibratedFiller k P) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) : CalibratedLastState P → RWTree k (UnitLastOutcome k)
  | .discrepant Wt => runDiscrepant P table M Wt
  | .equal S => runEqual F B table M S
  | .nullReserve S _ _ _ => runNullReserve F B table M S
  | .comparable S fgL fgR site₁ site₂ => runComparable F B table M S fgL fgR site₁ site₂
  | .excessReserve S _ _ _ i₀ => runExcess table M S i₀
  | .fine .. => .pure (graphExitUnit B table P.G M)

/-- **The non-fine branches in restricted coordinates.** -/
theorem nonFineInner_spec {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {P : StockParams (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B P.G table M) (hN : CompNumeric k P) (hδ : gapThr k ≤ P.δ_raw)
    (hexc : gapThr k ≤ P.F - P.δ_raw - 2 * P.δ_raw / P.q)
    (F : CalibratedFiller k P) (cs : CalibratedLastState P) (hcs : CalibratedPost B W P cs)
    (hnf : ¬ IsFineState cs) :
    RWTree.Spec W (BranchPost W P table) ((F.C_fill + 20) * (P.G.numEdges + k * P.m + k))
      (nonFineInner F B table M cs) := by
  have hN1 : 1 ≤ P.G.numEdges + k * P.m + k := by have := C.hk; omega
  have h3 : k * 3 ≤ (F.C_fill + 20) * (P.G.numEdges + k * P.m + k) := by nlinarith
  have hF : F.C_fill * (P.G.numEdges + k * P.m + k) ≤
      (F.C_fill + 20) * (P.G.numEdges + k * P.m + k) := Nat.mul_le_mul_right _ (by omega)
  cases cs with
  | discrepant Wt => exact (runDiscrepant_spec C hδ Wt hcs).mono_budget h3
  | equal S => exact (runEqual_spec C F S hcs.1 hcs.2).mono_budget hF
  | nullReserve S fgL fgR i₀ =>
      exact (runNullReserve_spec C F S hcs.1 hcs.2.1 i₀ hcs.2.2.2).mono_budget hF
  | comparable S fgL fgR site₁ site₂ => exact runComparable_spec C hN F S fgL fgR site₁ site₂ hcs
  | excessReserve S fgL fgR zHost i₀ =>
      obtain ⟨hS, hfine, -, -, hz, hlow⟩ := hcs
      exact (runExcess_spec C hexc S hS hfine zHost i₀ hz hlow).mono_budget h3
  | fine => exact absurd trivial hnf

/-- The constant of the query bound: `3 (C_fill + 20)`. -/
def C_2b {k : ℕ} {P : StockParams (Fin k) (Fin k)} (F : CalibratedFiller k P) : ℕ :=
  3 * F.C_fill + 60

/-- **The non-fine branches of the Section F.4 state at the last scale**, on the remaining chart
`st.rem` of the tightened state: the inner tree on `(0, 1]` lifted to `st.rem` and relabeled to the
`n` buyers. -/
noncomputable def runNonFineCalibrated {n k : ℕ} (buyers : Fin k ↪ Fin n) (st : TightState k)
    {P : StockParams (Fin k) (Fin k)} (F : CalibratedFiller k P) (cs : CalibratedLastState P) :
    RWTree n (UnitLastOutcome k) :=
  relabel buyers (TrialToolkit.TK.liftToChart st.rem st.remVals
    (nonFineInner F (remEntrance st.remVals) st.table st.M cs))

/-- **Specification of the non-fine branches.** For the default stock parameters and a non-fine
state satisfying `CalibratedPost` on the remaining chart of a valid tightened state, the run returns
an outcome on `(0, 1]` that is valid under the restricted profile `remProfile V buyers st.rem` for
the entrance table `st.table`, whose continuations either delete at least `min(m, max deg) / 32`
incidences or halve the degree of a title, within `C_2b F (|G| + k m + k)` queries. -/
theorem runNonFineCalibrated_spec {n k m : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (hm1 : 1 ≤ m) (hmk : m ≤ k) (r d : Fin k)
    (F : CalibratedFiller k (lastStockParams k m hm1 hmk G r d))
    (st : TightState k) (hst : st.Valid V buyers G bank scores)
    (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (lastStockParams k m hm1 hmk G r d) cs)
    (hnf : ¬ IsFineState cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out)
      (C_2b F * (G.numEdges + k * m + k))
      (runNonFineCalibrated buyers st F cs) := by
  obtain ⟨-, hremv, -, -, -, hvals, -, hM, hshort, hhalf⟩ := hst
  have hk : 1 ≤ k := hm1.trans hmk
  have hrempos : ∀ a, 0 < (V (buyers a)).val st.rem.toSet := fun a => by
    have := hhalf a; have := hpos a; linarith
  have hW : ∀ a, (remProfile V buyers st.rem a).val (Set.Ioc 0 1) =
      (V (buyers a)).val st.rem.toSet := fun a => rv_unitSlot _ hremv
  have C : InnerCtx (remProfile V buyers st.rem) (remEntrance st.remVals)
      (lastStockParams k m hm1 hmk G r d).G st.table st.M :=
    { hk := hk
      hB := remEntrance_validFor hremv hvals hrempos
      hbank := rfl
      hidx := fun _ => rfl
      hM := hM
      hpos := fun a => by rw [hW]; exact hrempos a
      hshort := fun a => by rw [hW]; exact hshort a }
  have hinner := nonFineInner_spec C (lastStockParams_compNumeric hm1 hmk G r d)
    (lastStockParams_gapδ hm1 hmk G r d) (lastStockParams_excess hm1 hmk G r d) F cs hcs hnf
  unfold runNonFineCalibrated
  apply relabel_spec
  refine (TrialToolkit.TK.liftToChart_spec (fun a => V (buyers a)) st.rem st.remVals hremv hvals
    hinner).mono_budget ?_
  unfold C_2b
  change 3 * ((F.C_fill + 20) * (G.numEdges + k * m + k)) ≤ _
  nlinarith

end LeanCubic.UpperBound.OracleLastStep2b
