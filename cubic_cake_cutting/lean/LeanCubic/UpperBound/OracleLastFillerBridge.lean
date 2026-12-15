import LeanCubic.UpperBound.OracleLastFiller
import LeanCubic.UpperBound.OracleLastDirectGlue
import LeanCubic.UpperBound.OracleSmallSubtree

/-!
# The calibrated filler as a filler provider and as a filler family

The direct sparse trial (`OracleLastDirectGlue`) and the trial below the population cutoff
(`OracleSmallSubtree`) take the completion step of Lemma C.5 as an interface. We now fill both
interfaces with `OracleLastFiller.calibratedFiller`.

`OracleSmallSubtree.FillerFamily` asks only for the filler at stock size `m = 1` and its query
constant, so `fillerFamily` is a direct instance. `OracleLastDirectGlue.FillerProvider` also asks
that every exit records at most `C_rem (k + 1)` slots, since the lifter reads every recorded slot in
every row. We check this leaf by leaf (`fillComplement_leaves`). The longest exit is the compact
measured division after a failed open payment of the funded exchange. Its pool is the paying slot
followed by the anchor prefix and the reserve `R` with the paying slot erased, so it has at most `4`
slots, and the division records the discrepant slot together with the two halves of each pool slot
minus it, i.e., at most `9` slots. All other exits record at most `4` slots. We take `C_rem = 3`,
which suffices as `k ≥ 2`.
-/

namespace LeanCubic.UpperBound.OracleLastFillerBridge

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open OracleLastFiller OracleLastDirectGlue
open Set MeasureTheory

/-! ## Part 1: The open payment records few slots -/

section Payment

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-- A verified open payment records one slot, and a failed one records the discrepant slot and the
two halves of each slot of the pool minus it. -/
lemma payOpen_leaves (hk : 0 < k) (rd : Fin k → Fin n) (r₀ : Fin k)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot) (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) (L₀ : HoldLayout k)
    (M₀ : Fin k ≃ Fin k) (L : HoldLayout k) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (h : ℝ)
    (goal : PayGoal k) :
    LegalLeaves V (fun u => readLen u ≤ 1 + 2 * (otherSlots.length + 1))
      (payOpen hk rd r₀ runSlot otherSlots poolVal runRefVal G scores L₀ M₀ L M p h goal) := by
  unfold payOpen
  refine LegalLeaves.bind_all _ fun out => ?_
  cases out with
  | verified grants tail ogv tv =>
      refine .pure ?_
      cases goal <;> simp [payVerified, readLen]
  | discrepant piece pv i₁ i₂ =>
      unfold compactExit
      refine LegalLeaves.bind_all _ fun best => LegalLeaves.map_all _ fun vs => ?_
      simp only [OracleLastStep2.measuredExit, readLen, List.length_cons, poolMinus_length]
      omega

/-- Every outcome of the funded exchange records at most as many slots as a failed payment on
its pool. -/
lemma fundedExchangeOpen_leaves (hk : 0 < k) (I : FundedInput n k) :
    LegalLeaves V (fun u => readLen u ≤ 1 + 2 * (I.otherSlots.length + 1))
      (fundedExchangeOpen hk I) := by
  unfold fundedExchangeOpen
  dsimp only
  split_ifs
  all_goals first
    | exact payOpen_leaves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | exact .pure (by simp [readLen])

end Payment

/-! ## Part 2: The stages of the completion step record few slots -/

section Stages

variable {k : ℕ} {W : Fin k → CakeValuation}

/-- The exit at a discrepant slot records the three pieces of the unit slot around it. -/
lemma discExit_leaves (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r i : Fin k) (L : List CakeSlot) :
    LegalLeaves W (fun u => readLen u ≤ 3) (discExit B table G M r i L) := by
  unfold discExit
  exact LegalLeaves.bind_all _ fun _ => LegalLeaves.bind_all _ fun _ =>
    unitMeasured_leaves _ _ _ _ _ _

lemma wTree_leaves (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r : Fin k) (Wa : CakeSlot)
    (Apre : Fin k → Fin k → ℝ) :
    LegalLeaves W (Sum.elim (fun out => readLen out ≤ 3) fun _ => True)
      (wTree hk B table G M r Wa Apre) := by
  unfold wTree
  refine LegalLeaves.bind_all _ fun wv => LegalLeaves.bind_all _ fun xs =>
    LegalLeaves.bind_all _ fun ρ => ?_
  dsimp only
  split_ifs
  · exact (discExit_leaves _ _ _ _ _ _ _).map fun _ hu => hu
  · exact (discExit_leaves _ _ _ _ _ _ _).map fun _ hu => hu
  · exact LegalLeaves.bind_all _ fun _ => LegalLeaves.map_all _ fun _ => trivial

lemma anchorTree_leaves {p : UnitLastOutcome k → Prop} (h3 : ∀ u, readLen u ≤ 3 → p u)
    (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r : Fin k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (A0 : Fin k → Fin k → ℝ)
    (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k)
    (cont : Bool → Fin k → CakeSlot → CakeSlot → (Fin k → ℝ) → (Fin k → ℝ) → ℝ →
      (Fin k → ℝ) → RWTree k (UnitLastOutcome k))
    (hcont : ∀ as v Xa Ya zx zy pm Rv, LegalLeaves W p (cont as v Xa Ya zx zy pm Rv)) :
    LegalLeaves W p (anchorTree hk B table G M r S A0 obsF w cont) := by
  unfold anchorTree
  dsimp only
  split_ifs
  · exact (discExit_leaves _ _ _ _ _ _ _).mono h3
  · refine LegalLeaves.bind_all _ fun hv => LegalLeaves.bind_all _ fun pp =>
      LegalLeaves.bind_all _ fun res => LegalLeaves.bind_all _ fun zx =>
      LegalLeaves.bind_all _ fun zy => ?_
    split_ifs
    · exact (discExit_leaves _ _ _ _ _ _ _).mono h3
    · exact LegalLeaves.bind_all _ fun _ => LegalLeaves.bind_all _ fun _ => hcont _ _ _ _ _ _ _ _

lemma c4Tree_leaves {p : UnitLastOutcome k → Prop} (h3 : ∀ u, readLen u ≤ 3 → p u)
    (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (r d : Fin k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (su : Setup k) (as : Bool) (v : Fin k)
    (Rv : Fin k → ℝ) (onPass : (Fin k → CakeSlot) → RWTree k (UnitLastOutcome k))
    (onFail : Fin k → CakeSlot → ℝ → Fin k → RWTree k (UnitLastOutcome k))
    (hpass : ∀ G', LegalLeaves W p (onPass G'))
    (hfail : ∀ t Q wgt i, LegalLeaves W p (onFail t Q wgt i)) :
    LegalLeaves W p (c4Tree hk B table G M r d S su as v Rv onPass onFail) := by
  unfold c4Tree
  refine LegalLeaves.bind_all _ fun shv => ?_
  split_ifs
  · exact (discExit_leaves _ _ _ _ _ _ _).mono h3
  · refine LegalLeaves.bind_all _ fun out => ?_
    cases out with
    | passed G' => exact hpass G'
    | failed t Q wgt i => exact hfail t Q wgt i
  · exact .pure (h3 _ (by rw [graphExitUnit_readLen]; omega))

/-- Erasing the paying slot from the anchor prefix and at most two reserve slots leaves at most three
slots, so a failed payment records at most `9` slots. The instance `inst` is implicit, so that it
is read off the pool. -/
lemma pool_bound {α : Type} {inst : BEq α} (x y : α) (R : List α) (hR : R.length ≤ 2) :
    1 + 2 * ((@List.erase α inst (x :: R) y).length + 1) ≤ 9 := by
  have := @List.length_erase_le α inst y (x :: R)
  simp only [List.length_cons] at this
  omega

/-- After a passed rebalancing, a null or measured division records the anchor prefix and the
reserve, and the funded exchange pays on a pool of these slots. -/
lemma passTree_leaves (hk : 1 ≤ k) (hk0 : 0 < k) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X R : List CakeSlot) (hR : R.length ≤ 2)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k)
    (obsF : Bool → Fin k → Fin k → ℝ) (w : Bool → WRes k) (as : Bool) (v : Fin k)
    (Xa Ya : CakeSlot) (zx zy : Fin k → ℝ) (pm : ℝ) (Rv : Fin k → ℝ) (G' : Fin k → CakeSlot) :
    LegalLeaves W (fun u => readLen u ≤ 9)
      (passTree hk hk0 table G r d S X R held A0 su obsF w as v Xa Ya zx zy pm Rv G') := by
  unfold passTree
  dsimp only
  refine LegalLeaves.bind_all _ fun ob => LegalLeaves.bind_all _ fun bv =>
    LegalLeaves.bind_all _ fun r1s => LegalLeaves.bind_all _ fun r2s =>
    LegalLeaves.bind_all _ fun Rs => ?_
  split_ifs
  all_goals first
    | exact .pure (by simp only [readLen, List.length_cons]; omega)
    | exact .pure (by simp only [OracleLastStep2.measuredExit, readLen, List.length_cons]; omega)
    | exact LegalLeaves.bind_all _ fun rr => (fundedExchangeOpen_leaves hk0 _).mono fun u hu =>
        hu.trans (pool_bound _ _ _ hR)

/-- After a failed rebalancing, the division records the anchor prefix, the crop and the
reserve. -/
lemma failTree_leaves (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (d : Fin k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (X R : List CakeSlot) (hR : R.length ≤ 2)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) (su : Setup k) (w : Bool → WRes k)
    (as : Bool) (v : Fin k) (pm : ℝ) (Rv : Fin k → ℝ) (Q : CakeSlot) (i : Fin k) :
    LegalLeaves W (fun u => readLen u ≤ 9)
      (failTree hk table G d S X R held A0 su w as v pm Rv Q i) := by
  unfold failTree
  dsimp only
  refine LegalLeaves.bind_all _ fun ob => LegalLeaves.bind_all _ fun bv =>
    LegalLeaves.bind_all _ fun hs => LegalLeaves.bind_all _ fun tq =>
    LegalLeaves.bind_all _ fun qs => LegalLeaves.map_all _ fun Rs => ?_
  simp only [readLen, List.length_cons]
  omega

end Stages

/-! ## Part 3: The completion step records few slots -/

section Fill

variable {k m : ℕ} {W : Fin k → CakeValuation}

lemma FillReadOK_mono {L L' : ℕ} (hL : L ≤ L') {x : FillResult k} (h : FillReadOK L x) :
    FillReadOK L' x := by
  cases x with
  | exit out => exact (show readLen out ≤ L from h).trans hL
  | filled => trivial

variable (hm1 : 1 ≤ m) (hmk : m ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k)
  (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
  (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
  (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ)

include hm1 hmk in
lemma fillTail_leaves (hR : R.length ≤ 2) (su : Setup k) (obsF : Bool → Fin k → Fin k → ℝ)
    (w₁ w₂ : WRes k) :
    LegalLeaves W (FillReadOK 9) (fillTail hm1 hmk G r d B table M S X R held A0 su obsF w₁ w₂) := by
  unfold fillTail
  split_ifs
  · exact .pure trivial
  · exact .pure trivial
  · refine LegalLeaves.map (p := fun u => readLen u ≤ 9) ?_ fun _ hu => hu
    refine anchorTree_leaves (fun _ hu => by omega) _ _ _ _ _ _ _ _ _ _ _
      fun as v Xa Ya zx zy pm Rv => ?_
    exact c4Tree_leaves (fun _ hu => by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ => passTree_leaves (hR := hR) ..) (fun _ _ _ _ => failTree_leaves (hR := hR) ..)

lemma fillW_leaves (hR : R.length ≤ 2) (su : Setup k) (obsF : Bool → Fin k → Fin k → ℝ) :
    LegalLeaves W (FillReadOK 9) (fillW hm1 hmk G r d B table M S X R held A0 su obsF) := by
  unfold fillW
  refine (wTree_leaves _ _ _ _ _ _ _ _).bind fun res₁ h₁ => ?_
  cases res₁ with
  | inl out => exact .pure (show readLen out ≤ 9 from (show readLen out ≤ 3 from h₁).trans (by norm_num))
  | inr w₁ =>
      refine (wTree_leaves _ _ _ _ _ _ _ _).bind fun res₂ h₂ => ?_
      cases res₂ with
      | inl out =>
          exact .pure (show readLen out ≤ 9 from (show readLen out ≤ 3 from h₂).trans (by norm_num))
      | inr w₂ => exact fillTail_leaves hm1 hmk G r d B table M S X R held A0 hR su obsF w₁ w₂

lemma fillAfter_leaves (hR : R.length ≤ 2) (su : Setup k) (obsF : Bool → Fin k → Fin k → ℝ) :
    LegalLeaves W (FillReadOK 9) (fillAfter hm1 hmk G r d B table M S X R held A0 su obsF) := by
  unfold fillAfter
  split_ifs
  · exact (discExit_leaves _ _ _ _ _ _ _).map fun u hu =>
      (show readLen u ≤ 9 from hu.trans (by norm_num))
  · exact fillW_leaves hm1 hmk G r d B table M S X R held A0 hR su obsF

/-- **Every exit of the completion step records at most `9` slots**, if the reserve has at most two
slots. This holds along every sequence of replies. -/
theorem fillComplement_leaves (hR : R.length ≤ 2) :
    LegalLeaves W (FillReadOK 9) (fillComplement hm1 hmk G r d B table M S X R held A0) := by
  unfold fillComplement
  exact LegalLeaves.bind_all _ fun su => LegalLeaves.bind_all _ fun obsF =>
    fillAfter_leaves hm1 hmk G r d B table M S X R held A0 hR su obsF

end Fill

/-! ## Part 4: The two instances -/

/-- The slot constant of the completion step: every exit records at most `C_rem_const (k + 1)`
slots. -/
def C_rem_const : ℕ := 3

/-- Under `FillPre`, every exit of the calibrated filler records at most `C_rem_const (k + 1)`
slots. -/
theorem calibratedFiller_readLen {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock (lastStockParams k m hm1 hmk G r d))
    (X R : List CakeSlot) (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ)
    (hpre : FillPre W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0) :
    ∃ q, RWTree.Spec W (FillReadOK (C_rem_const * (k + 1))) q
      ((calibratedFiller hk2 hm1 hmk G r d hd).run B table M S X R held A0) := by
  have hext := FillPre.toExt hpre
  refine ⟨_, ((spec_leaves (fillComplement_spec hk2 hm1 hmk G r d hd W B table M S X R held A0 hext)
    (fillComplement_leaves hm1 hmk G r d B table M S X R held A0 hext.hRlen)).mono_post
      fun x hx => FillReadOK_mono ?_ hx.2)⟩
  unfold C_rem_const
  omega

/-- **The filler provider of the direct sparse trial**, from the calibrated filler. -/
noncomputable def fillerProvider : OracleLastDirectGlue.FillerProvider where
  C_fill := C_fill_const
  C_rem := C_rem_const
  filler hk2 hm1 hmk G r d hd := calibratedFiller hk2 hm1 hmk G r d hd
  C_fill_le _ _ _ _ _ _ _ := le_rfl
  exit_readLen hk2 hm1 hmk G r d hd W B table M S X R held A0 hpre :=
    calibratedFiller_readLen hk2 hm1 hmk G r d hd W B table M S X R held A0 hpre

/-- **The filler family of the trial below the population cutoff**, the calibrated filler at
stock size `m = 1`. -/
noncomputable def fillerFamily : OracleSmallSubtree.FillerFamily where
  C_fill := C_fill_const
  filler hk2 G r d hd := calibratedFiller hk2 le_rfl (Nat.le_of_succ_le hk2) G r d hd
  C_fill_le _ _ _ _ _ := le_rfl

end LeanCubic.UpperBound.OracleLastFillerBridge
