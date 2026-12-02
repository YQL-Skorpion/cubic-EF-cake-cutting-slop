import Cake.Cubic.CompactMenuPlan
import Cake.Cubic.CompactCouponPreparation
import Cake.Cubic.DrainTrialCleanupBorel

/-! The physical compact preparation as total numeric data. Its fields
agree with the certified planner on valid recorded transcripts. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q m : ℕ} [NeZero n]

abbrev CompactFeature (n q m : ℕ) := TrainingFeature (Fin n × Fin m) (Fin q)
abbrev CompactNumericPlan (n q m : ℕ) := CompactMenuNumeric.Plan (Fin n) (Fin q) (CompactFeature n q m)

variable (H : ChartTable n (Fin q)) (S : CompactStock H)

def compactNumericPlan (rounds : ℕ) (observed : CompactSamples n q m) : CompactNumericPlan n q m :=
  let t := compactTrainingTable H observed
  CompactMenuNumeric.plan (t.compactOffers compactCenterSamples S.eligibleParents) (4 / (q : ℝ))
    (t.featureValue S.physicalScale) rounds (List.finRange n) S.eligibleParents

def compactNumericAwards (T : TrainingFeatureTable (Fin n × Fin m) (Fin q) n)
    (data : CompactNumericPlan n q m) (i : Fin n) : PricedGroup n :=
  (data.2.1 i).flatMap fun p => T.piece p.2

def compactNumericClaim (data : CompactNumericPlan n q m) (g : Fin q) : Option (CompactFeature n q m) :=
  ((List.finRange n).flatMap data.2.1 |>.find? (fun p => @decide (p.1 = g) (Classical.propDecidable _))).map Prod.snd

def compactNumericCleanup (T : TrainingFeatureTable (Fin n × Fin m) (Fin q) n)
    (data : CompactNumericPlan n q m) (irregular : List (PricedGroup n)) : List (PricedGroup n) :=
  irregular ++ (S.shared.toList.map fun p => H.cells p.val) ++
    (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) S.eligibleParents data.1).toList.map (T.unassignedHalf (compactNumericClaim data)) ++
    (List.finRange n).flatMap (DrainWholePay.unused S.physicalScale data.2.2.1 S.reserveGroups)

def compactNumericPrepare (pivot : Fin n) (rounds : ℕ) (observed : CompactSamples n q m)
    (irregular : List (PricedGroup n)) : CompactPreparedCoupons n q :=
  let T := compactTrainingTable H observed
  let data := compactNumericPlan H S rounds observed
  let items := compactNumericCleanup H S T data irregular
  let credits := data.2.2.1
  let before := DrainWholePay.awards S.physicalScale credits S.reserveGroups (compactNumericAwards T data)
  ⟨fun i => before i ++ cleanupDataAwards pivot i (items,S.physicalScale), S.physicalScale,
    data.2.2.2.1, fun i => DrainWholePay.unpaid S.physicalScale credits S.reserveGroups i +
      cleanupDataCredit pivot i (items,S.physicalScale) + 2*(4 / (q : ℝ)),
    fun i j => if (i ∈ data.2.2.2.2.2 ↔ j ∈ data.2.2.2.2.2) then 0 else data.2.2.2.2.1 / (2*(Fintype.card (Fin n) : ℝ)),
    data.1⟩

set_option maxHeartbeats 2200000 in
omit [NeZero n] in
theorem compactNumericPrepare_eq {rounds : ℕ} (observed : CompactSamples n q m)
    (irregular : List (PricedGroup n)) (pivot : Fin n) {d : CompactPreparedCoupons n q}
    (exactSetup : prepareCompactCoupons H S rounds observed irregular pivot = some d) :
    compactNumericPrepare H S pivot rounds observed irregular = d := by
  let T := compactTrainingTable H observed
  let menu : CompactMenuRun H S m rounds := ⟨observed,T.tryCompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
  change menu.result.bind (fun run => (menu.tryCleanup run irregular pivot).map fun C =>
    CompactPreparedCoupons.fromRun H S menu run irregular C) = some d at exactSetup
  unfold CompactMenuRun.result at exactSetup
  change (T.tryCompactRun S.physicalScale compactCenterSamples (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents).bind _ = _ at exactSetup
  unfold TrainingFeatureTable.tryCompactRun at exactSetup
  split at exactSetup
  next valid =>
    let R := CompactCenters.choose (T.featureValue S.physicalScale)
      (T.compactOffers compactCenterSamples S.eligibleParents) (4 / (q : ℝ)) rounds valid.1 valid.2
      (List.finRange n) S.eligibleParents
    change (menu.tryCleanup R irregular pivot).map _ = _ at exactSetup
    unfold CompactMenuRun.tryCleanup at exactSetup
    split at exactSetup
    next ok =>
      simp only [Option.map_some,Option.some.injEq] at exactSetup
      subst d
      have data := CompactMenuNumeric.plan_eq (T.compactOffers compactCenterSamples S.eligibleParents)
        (4 / (q : ℝ)) (T.featureValue S.physicalScale) rounds valid.1 valid.2 (List.finRange n) S.eligibleParents
      change R.remaining = (compactNumericPlan H S rounds observed).1 ∧ _ at data
      let P := compactNumericPlan H S rounds observed
      have remaining : R.remaining = P.1 := data.1
      have awards : R.awards = P.2.1 := data.2.1
      have credit : R.credits = P.2.2.1 := data.2.2.1
      have thresholds : menu.couponThreshold R = P.2.2.2.1 := by
        funext h i
        unfold CompactMenuRun.couponThreshold
        convert data.2.2.2.1 h i using 4 <;> first
        | rfl
        | rename_i current _
          by_cases eq : current.center = h <;> simp [eq]
      have height : R.maxHeight = P.2.2.2.2.1 := data.2.2.2.2.1
      have high : R.high = P.2.2.2.2.2 := data.2.2.2.2.2
      have cleanup : menu.cleanupItems R irregular = compactNumericCleanup H S T P irregular := by
        unfold CompactMenuRun.cleanupItems compactNumericCleanup TrainingFeatureTable.compactCleanup
          TrainingFeatureTable.compactGroupCleanup TrainingFeatureTable.compactClaim compactNumericClaim
        rw [remaining,awards,credit]
      let C := CleanupSelection.choose pivot S.physicalScale (menu.cleanupItems R irregular) ok.1 ok.2
      have paid (i : Fin n) : menu.paidAwards R i = DrainWholePay.awards S.physicalScale P.2.2.1 S.reserveGroups
          (compactNumericAwards T P) i := by
        unfold CompactMenuRun.paidAwards compactNumericAwards TrainingFeatureTable.compactAwards
        rw [credit,awards]
      have creditCleanup (i : Fin n) : C.credit i = cleanupDataCredit pivot i
          (compactNumericCleanup H S T P irregular,S.physicalScale) := by
        have eq : C.credit i = cleanupDataCredit pivot i (menu.cleanupItems R irregular,S.physicalScale) := rfl
        simpa only [cleanup] using eq
      have awardCleanup (i : Fin n) : C.awards i = cleanupDataAwards pivot i
          (compactNumericCleanup H S T P irregular,S.physicalScale) := by
        have eq : C.awards i = cleanupDataAwards pivot i (menu.cleanupItems R irregular,S.physicalScale) := rfl
        simpa only [cleanup] using eq
      have incoming : C.appendAwards (menu.paidAwards R) =
          (fun i => DrainWholePay.awards S.physicalScale P.2.2.1 S.reserveGroups (compactNumericAwards T P) i ++
            cleanupDataAwards pivot i (compactNumericCleanup H S T P irregular,S.physicalScale)) := by
        funext i
        simp only [CleanupSelection.appendAwards,paid,awardCleanup]
      have target : menu.compactCouponTarget R irregular C =
          (fun i => DrainWholePay.unpaid S.physicalScale P.2.2.1 S.reserveGroups i +
            cleanupDataCredit pivot i (compactNumericCleanup H S T P irregular,S.physicalScale) + 2 * (4 / (q : ℝ))) := by
        funext i
        simp only [CompactMenuRun.compactCouponTarget,credit,creditCleanup]
      have cross : R.crossGap = (fun i j => if (i ∈ P.2.2.2.2.2 ↔ j ∈ P.2.2.2.2.2) then 0
          else P.2.2.2.2.1 / (2*(Fintype.card (Fin n) : ℝ))) := by
        funext i j
        by_cases eq : i ∈ P.2.2.2.2.2 ↔ j ∈ P.2.2.2.2.2 <;> simp [CompactCenters.crossGap,height,high,eq]
      change compactNumericPrepare H S pivot rounds observed irregular = CompactPreparedCoupons.fromRun H S menu R irregular C
      unfold CompactPreparedCoupons.fromRun
      rw [incoming,thresholds,target,cross,remaining]
      rfl
    next => simp at exactSetup
  next => simp at exactSetup

end
end Cake.Cubic
