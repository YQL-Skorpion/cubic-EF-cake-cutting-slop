import Cake.Cubic.CompactSegmentedRejection

/-! Conditional coupon failure for the exact segmented implementation,
using the good physical training record and current live parent stock. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q m cap : ℕ} [NeZero n] {v : Fin n → Valuation}

omit [NeZero n] in
private theorem tagWholeBank_badSum (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (stock : Stock q n) (entering live : Finset (Fin q)) (subset : live ⊆ entering) :
    ((live.toList.map stock).map fun g => (originalBadContent v scale threshold owner).total (tagWholeParent g)).sum =
      ENNReal.ofReal (∑ g, stockEndpointMass v owner stock
        (compactLearnedEvent v stock scale owner entering live threshold) g) := by
  let W := originalBadContent v scale threshold owner
  have sumTagged (L : List (Fin q)) : W.total (L.flatMap fun g => tagWholeParent (stock g)) =
      ((L.map stock).map fun g => W.total (tagWholeParent g)).sum := by
    induction L with
    | nil => rfl
    | cons g rest ih => simp only [List.flatMap_cons,ParentContent.total_append,List.map_cons,List.sum_cons,ih]
  have bad := tagWholeBank_bad_eq v scale threshold owner stock entering live subset
  dsimp only at bad
  rw [taggedChartBad_mass] at bad
  rw [← sumTagged]
  exact bad

set_option maxHeartbeats 2500000 in
theorem compactPooled_segmented_coupon_cover (H : ChartTable n (Fin q))
    (scale : Fin n → ℝ) (observed : CompactSamples n q m) (initial : Finset (Fin q))
    (u : ℝ) (rounds : ℕ) (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {live : Finset (Fin q)} (subset : live ⊆ R.remaining)
    (scalePositive : 0 < scale c.center) {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (good : compactRecordPoints (observed c.center) ∉ compactMissedCenter v c.center H.cells scale c.entering rounds (ENNReal.ofReal ε))
    (current : List (PricedGroup n)) (order : current.Perm (live.toList.map H.cells))
    (remainingMass : α * H.rowTotal c.center ≤ total c.center current.flatten)
    (B : ℕ) (target : ℝ)
    (fits : ∀ g ∈ current, total c.center g < target / scale c.center ∧
      total c.center g + target / scale c.center ≤ total c.center current.flatten)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ current, ℓ ≤ total c.center g)
    (enough : target / scale c.center + 2*ℓ ≤ B*ℓ) :
    ∃ bad : Set (UnitPoint × UnitPoint), MeasurableSet bad ∧
      (uniformUnit.prod uniformUnit) bad ≤ ENNReal.ofReal (2*ε/α) ∧
      ∀ seed, Dialogue.Checked v (fun result => result = none → seed ∈ bad) (2*(n+1))
        (compactCycleProposal scale c.center c.training.threshold B current seed target) := by
  have enter : live ⊆ c.entering := subset.trans ((R.snapshot_subsets present).2.trans c.training.remaining_subset)
  have original : 0 < H.rowTotal c.center := H.row_pos c.center
  have width : 0 < total c.center current.flatten := (mul_pos hα original).trans_le remainingMass
  have source (g : PricedGroup n) (hg : g ∈ current) : ∃ j ∈ live, H.cells j = g := by
    obtain ⟨j,here,eq⟩ := List.mem_map.mp (order.mem_iff.mp hg)
    exact ⟨j,Finset.mem_toList.mp here,eq⟩
  have sound (g : PricedGroup n) (hg : g ∈ current) : Sound v g := by
    obtain ⟨j,_,rfl⟩ := source g hg
    exact valid.1 j
  have whole (g : PricedGroup n) (hg : g ∈ current) (i : Fin n) :
      pricedRowValue scale i g - pricedRowValue scale c.center g ≤ c.training.threshold i := by
    obtain ⟨j,hj,rfl⟩ := source g hg
    exact compactPooled_whole_pass H scale observed initial u rounds R present (subset hj) i
  obtain ⟨bad, measured, bound, cover⟩ := compactCycleProposal_rejection_cover v scale c.training.threshold c.center B current target
    sound (fun g hg => ℓPositive.trans_le (ℓLower g hg)) width scalePositive c.training.threshold_nonneg
    fits whole ℓPositive ℓLower enough
  refine ⟨bad,measured,bound.trans ?_,cover⟩
  let owner := c.center
  let E := compactLearnedEvent v H.cells scale owner c.entering live c.training.threshold
  let mass := total owner current.flatten
  let badRaw := ∑ g, stockEndpointMass v owner H.cells E g
  have massEq : (current.map fun g => (originalBadContent v scale c.training.threshold owner).total (tagWholeParent g)).sum =
      ENNReal.ofReal badRaw := by
    exact (order.map _).sum_eq.trans (tagWholeBank_badSum v scale c.training.threshold owner H.cells c.entering live enter)
  change 2 * (ENNReal.ofReal mass)⁻¹ * _ ≤ _
  rw [massEq,mul_assoc, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos width,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have scaled := compactPooled_scaled_mass_le H scale observed initial u rounds valid R present subset original
    scalePositive.le hε good
  have raw : badRaw ≤ ε * H.rowTotal owner := by
    apply le_of_mul_le_mul_left _ scalePositive
    simpa only [← Finset.mul_sum,mul_left_comm ε (scale owner),badRaw,ChartTable.rowTotal,E,owner] using scaled
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ width hα).mpr
  calc
    (2 * badRaw) * α ≤ (2 * (ε * H.rowTotal owner)) * α := by gcongr
    _ = (2*ε) * (α*H.rowTotal owner) := by ring
    _ ≤ (2*ε) * mass := mul_le_mul_of_nonneg_left remainingMass (by positivity)

theorem compactPooled_segmented_coupon_failure_le (H : ChartTable n (Fin q))
    (scale : Fin n → ℝ) (observed : CompactSamples n q m) (initial : Finset (Fin q))
    (u : ℝ) (rounds : ℕ) (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {live : Finset (Fin q)} (subset : live ⊆ R.remaining)
    (scalePositive : 0 < scale c.center) {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (good : compactRecordPoints (observed c.center) ∉ compactMissedCenter v c.center H.cells scale c.entering rounds (ENNReal.ofReal ε))
    (current : List (PricedGroup n)) (order : current.Perm (live.toList.map H.cells))
    (remainingMass : α * H.rowTotal c.center ≤ total c.center current.flatten)
    (B : ℕ) (target : ℝ)
    (fits : ∀ g ∈ current, total c.center g < target / scale c.center ∧
      total c.center g + target / scale c.center ≤ total c.center current.flatten)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ current, ℓ ≤ total c.center g)
    (enough : target / scale c.center + 2*ℓ ≤ B*ℓ) (π : ReplyPolicy v) :
    tapeLaw {tape | compactCouponOwnerOutput (cap := cap) c.center B (current,((scale,c.training.threshold),target)) π tape = none} ≤
      (ENNReal.ofReal (2*ε/α)) ^ cap := by
  obtain ⟨bad, measured, bound, cover⟩ := compactPooled_segmented_coupon_cover H scale observed initial u rounds valid R present
    subset scalePositive hε hα good current order remainingMass B target fits ℓPositive ℓLower enough
  exact (compactCouponOwner_failure_le π c.center B (current,((scale,c.training.threshold),target)) bad measured cover).trans
    (pow_le_pow_left' bound cap)

end
end Cake.Cubic
