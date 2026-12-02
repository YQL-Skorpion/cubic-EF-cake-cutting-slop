import Cake.Cubic.CompactTrainingPooledMass
import Cake.Cubic.CompactTrialResult

/-! Construct the physical coupon setup from the actual staged training
observations and recorded irregular fragments. Preparation itself uses no
further oracle queries and requires no hidden valuation access. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q m : ℕ} [NeZero n] {v : Fin n → Valuation}

structure CompactPreparedCoupons (n q : ℕ) where
  before : Fin n → PricedGroup n
  scale : Fin n → ℝ
  threshold : Fin n → Fin n → ℝ
  target : Fin n → ℝ
  crossGap : Fin n → Fin n → ℝ
  live : Finset (Fin q)

namespace CompactPreparedCoupons

variable (H : ChartTable n (Fin q)) (S : CompactStock H) {rounds : ℕ}
  (menu : CompactMenuRun H S m rounds) (run : menu.Run) (irregular : List (PricedGroup n))
  (cleanup : CleanupSelection S.physicalScale (menu.cleanupItems run irregular) (4 / (q : ℝ)))

def fromRun : CompactPreparedCoupons n q where
  before := cleanup.appendAwards (menu.paidAwards run)
  scale := S.physicalScale
  threshold := menu.couponThreshold run
  target := menu.compactCouponTarget run irregular cleanup
  crossGap := run.crossGap
  live := run.remaining

end CompactPreparedCoupons

def prepareCompactCoupons (H : ChartTable n (Fin q)) (S : CompactStock H)
    (rounds : ℕ) (observed : CompactSamples n q m) (irregular : List (PricedGroup n)) (pivot : Fin n) :
    Option (CompactPreparedCoupons n q) :=
  let menu : CompactMenuRun H S m rounds := ⟨observed,
    (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
  menu.result.bind fun run => (menu.tryCleanup run irregular pivot).map fun cleanup =>
    CompactPreparedCoupons.fromRun H S menu run irregular cleanup

structure CompactPreparedPost (H : ChartTable n (Fin q)) (v : Fin n → Valuation)
    (S : CompactStock H) (B : ℕ) (prepared : CompactPreparedCoupons n q) : Prop where
  sound : ∀ i, Sound v (prepared.before i)
  scale_eq : prepared.scale = S.physicalScale
  target_bounds : ∀ i, 2 * (4 / (q : ℝ)) ≤ prepared.target i ∧ prepared.target i < 4 * (4 / (q : ℝ))
  threshold_nonnegative : ∀ h i, 0 ≤ prepared.threshold h i
  remaining_subset : prepared.live ⊆ S.eligibleParents
  support : Supports (fun i j => pricedRowValue prepared.scale i (prepared.before j)) prepared.target
    (fun i j => (B : ℝ) * prepared.threshold j i + prepared.crossGap i j)
  conserve : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    (∑ i, w.cells (prepared.before i)) + w.cells (prepared.live.toList.map H.cells).flatten =
      ∑ p, w.cells (H.cells p)

theorem prepareCompactCoupons_checked (H : ChartTable n (Fin q)) (S : CompactStock H)
    (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ) (enough : B ≤ rounds)
    (π : ReplyPolicy v) (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g))
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (hq : 0 < q) (fine : 1024 * ((rounds : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (q : ℝ)) :
    let P := compactPhysicalSamples (m := m) H S fallback rounds π tape
    let ledger := compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape
    ∃ data, prepareCompactCoupons H S rounds P irregular pivot = some data ∧
      CompactPreparedPost H v S B data ∧ data.live = ledger.1 := by
  let P := compactPhysicalSamples (m := m) H S fallback rounds π tape
  let menu : CompactMenuRun H S m rounds := ⟨P, (compactTrainingTable H P).tryCompactRun
    S.physicalScale compactCenterSamples (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
  have valid := compactPhysicalSamples_valid (m := m) H S fallback rounds π tape sound
  obtain ⟨R,result,remain,recorded⟩ := compactPhysicalTraining_checked (m := m) H S fallback rounds π tape sound
  have result' : menu.result = some R := result
  obtain ⟨C, found⟩ := menu.tryCleanup_success R irregular valid irr pivot
  let data := CompactPreparedCoupons.fromRun H S menu R irregular C
  use data
  refine ⟨?_,?_,remain⟩
  · change menu.result.bind (fun run => (menu.tryCleanup run irregular pivot).map fun cleanup =>
      CompactPreparedCoupons.fromRun H S menu run irregular cleanup) = _
    rw [result']
    change (menu.tryCleanup R irregular pivot).map _ = _
    rw [found]
    rfl
  · have pre := menu.compactBeforeCoupon R irregular C valid irr hq fine
    refine ⟨pre.1,rfl,pre.2.1,fun h i => (menu.couponThreshold_checked R h i).1,R.remaining_subset,?_,?_⟩
    · apply pre.2.2.weaken
      exact fun i j => add_le_add (menu.couponThreshold_budget R enough j i) le_rfl
    · intro A _ w
      have eq := menu.compactBeforeCoupon_content R irregular C valid irr hq fine w
      rw [← menu.couponStock_flatten R] at eq
      exact eq

end
end Cake.Cubic
