import Cake.Cubic.CompactFreshComparison
import Cake.Cubic.CompactCouponPreparation

/-! Exact staged coupon output gives the partial bank allocation and,
when the learned height is positive, the bilateral split used at exit. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {n q m rounds B : ℕ} [NeZero n] {v : Fin n → Valuation}
    {H : ChartTable n (Fin q)} {S : CompactStock H} {prepared : CompactPreparedCoupons n q}
    {out : CompactCouponBatch n}

omit [NeZero n] in
theorem prepareCompactCoupons_readout (observed : CompactSamples n q m) (irregular : List (PricedGroup n))
    (pivot : Fin n) (found : prepareCompactCoupons H S rounds observed irregular pivot = some prepared) :
    let menu : CompactMenuRun H S m rounds := ⟨observed,
      (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
        (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
    ∃ R : menu.Run, ∃ C : CleanupSelection S.physicalScale (menu.cleanupItems R irregular) (4 / (q : ℝ)),
      menu.result = some R ∧ menu.tryCleanup R irregular pivot = some C ∧
        prepared = CompactPreparedCoupons.fromRun H S menu R irregular C := by
  let menu : CompactMenuRun H S m rounds := ⟨observed,
    (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
  change (menu.result.bind fun run => (menu.tryCleanup run irregular pivot).map fun cleanup =>
    CompactPreparedCoupons.fromRun H S menu run irregular cleanup) = some prepared at found
  cases trial : menu.result with
  | none => simp [trial] at found
  | some run =>
    cases paid : menu.tryCleanup run irregular pivot with
    | none => simp [trial, paid] at found
    | some cleanup =>
      simp only [trial, Option.bind_some, paid, Option.map_some, Option.some.injEq] at found
      exact ⟨run, cleanup, trial, paid, found.symm⟩

omit [NeZero n] in
private theorem compactAwards_sound (ready : CompactPreparedPost H v S B prepared)
    (obtained : CompactCouponBatchPost v prepared.scale prepared.threshold B prepared.target (List.finRange n)
      (prepared.live.toList.map H.cells) out) (i : Fin n) :
    Sound v (prepared.before i ++ out.award i) := by
  intro c hc j
  rcases List.mem_append.mp hc with was | paid
  · exact ready.sound i c was j
  · obtain ⟨a, member, _, eq⟩ := out.award_indexed obtained.order i
    rw [eq] at paid
    exact obtained.awards_sound a member c paid j

def CompactPreparedPost.partialBank (ready : CompactPreparedPost H v S B prepared)
    (obtained : CompactCouponBatchPost v prepared.scale prepared.threshold B prepared.target (List.finRange n)
      (prepared.live.toList.map H.cells) out) {entering : List (Cell n)}
    (bank : ∀ x, (∑ p, (atPoint x).cells (H.cells p)) = (atPoint x).cells entering)
    (positive : ∀ i, 0 < total i out.residue) (nonnegative : ∀ i j, 0 ≤ prepared.crossGap i j) :
    PartialBankAllocation v entering := by
  have comparison := obtained.realize prepared.before prepared.crossGap ready.support
  refine ⟨fun i => prepared.before i ++ out.award i, out.residue, ?_, ?_, obtained.residue_sound, positive⟩
  · intro x
    have bought := obtained.awards_conserve (atPoint x)
    have existing := ready.conserve ℕ (atPoint x)
    simp only [Content.cells_append, Finset.sum_add_distrib, add_assoc, bought, existing, bank]
  · intro i j
    simp only [cells_actual (compactAwards_sound ready obtained j), cells_actual (compactAwards_sound ready obtained i)]
    apply le_of_mul_le_mul_left _ (ready.scale_eq ▸ S.physicalScale_pos i)
    have margin := comparison i j
    unfold pricedRowValue at margin
    simp only [sub_self, zero_add] at margin
    linarith only [margin, nonnegative i j]

namespace CompactMenuRun

variable (menu : CompactMenuRun H S m rounds) (R : menu.Run)

def physicalBilateralSplit (ready : CompactPreparedPost H v S B prepared)
    (obtained : CompactCouponBatchPost v prepared.scale prepared.threshold B prepared.target (List.finRange n)
      (prepared.live.toList.map H.cells) out) {entering : List (Cell n)}
    (bank : ∀ x, (∑ p, (atPoint x).cells (H.cells p)) = (atPoint x).cells entering)
    (positive : ∀ i, 0 < total i out.residue)
    (cross : prepared.crossGap = R.crossGap)
    (massUpper : ∀ i, pricedRowValue S.physicalScale i out.residue ≤ 2)
    (height : 0 < R.maxHeight) : BilateralSplit v entering := by
  have kpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have nonnegative : ∀ i j, 0 ≤ prepared.crossGap i j := by
    intro i j
    rw [cross, CompactCenters.crossGap]
    split
    · exact le_rfl
    · positivity
  have massPos (i : Fin n) : 0 < pricedRowValue S.physicalScale i out.residue :=
    mul_pos (S.physicalScale_pos i) (positive i)
  let P := ready.partialBank obtained bank positive nonnegative
  have side := (R.high_nontrivial height).1
  have other : (Finset.univ \ R.high).Nonempty := by
    obtain ⟨i, neither⟩ := (R.high_nontrivial height).2
    exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, neither⟩⟩
  let scale (i : Fin n) := S.physicalScale i / pricedRowValue S.physicalScale i out.residue
  refine ⟨P, R.high, side, other,
    scale, R.maxHeight / (4 * (n : ℝ)), fun i => div_pos (S.physicalScale_pos i) (massPos i),
    by positivity, ?_⟩
  intro i j changeSide
  have scaleCross : R.crossGap i j = R.maxHeight / (2 * (n : ℝ)) := by
    have neq : ¬ (i ∈ R.high ↔ j ∈ R.high) := by
      intro same
      by_cases present : j ∈ R.high
      · exact (changeSide.mp (same.mpr present)) present
      · exact present (same.mp (changeSide.mpr present))
    simp only [CompactCenters.crossGap, if_neg neq, Fintype.card_fin]
  have prior := obtained.realize prepared.before prepared.crossGap ready.support i j
  simp only [cross, scaleCross, sub_self, zero_add, ready.scale_eq, pricedRowValue] at prior
  change _ ≤ scale i * ((byValue (v i)).cells (prepared.before i ++ out.award i) -
    (byValue (v i)).cells (prepared.before j ++ out.award j))
  rw [cells_actual (compactAwards_sound ready obtained i), cells_actual (compactAwards_sound ready obtained j)]
  unfold scale
  rw [div_mul_eq_mul_div, mul_sub]
  have bound := (div_le_div_of_nonneg_left (by positivity : 0 ≤ R.maxHeight / (2 * (n : ℝ))) (massPos i)
    (massUpper i)).trans (div_le_div_of_nonneg_right prior (massPos i).le)
  have half : R.maxHeight / (4 * (n : ℝ)) = (R.maxHeight / (2 * (n : ℝ))) / 2 := by ring
  rw [half]
  exact bound

theorem physicalBilateralSplit_residue_normalized (ready : CompactPreparedPost H v S B prepared)
    (obtained : CompactCouponBatchPost v prepared.scale prepared.threshold B prepared.target (List.finRange n)
      (prepared.live.toList.map H.cells) out) {entering : List (Cell n)}
    (bank : ∀ x, (∑ p, (atPoint x).cells (H.cells p)) = (atPoint x).cells entering)
    (positive : ∀ i, 0 < total i out.residue)
    (cross : prepared.crossGap = R.crossGap)
    (massUpper : ∀ i, pricedRowValue S.physicalScale i out.residue ≤ 2)
    (height : 0 < R.maxHeight) (i : Fin n) :
    let split := menu.physicalBilateralSplit R ready obtained bank positive cross massUpper height
    split.scale i * total i split.allocation.residue = 1 := by
  change (S.physicalScale i / pricedRowValue S.physicalScale i out.residue) * total i out.residue = 1
  unfold pricedRowValue
  field_simp [(positive i).ne', (S.physicalScale_pos i).ne']

end CompactMenuRun

end
end Cake.Cubic
