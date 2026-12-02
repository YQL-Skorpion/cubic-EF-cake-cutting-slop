import Cake.Cubic.CompactCouponSequence
import Cake.Cubic.CompactTrainingExecution

/-! The actual earliest training finish hands the coupon stage the
certified physical allocation and targets from its observed ledger. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q cap m : ℕ} [NeZero n] {v : Fin n → Valuation}

set_option maxHeartbeats 1600000 in
theorem compactTrainingToCoupons_checked (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) (enough : B ≤ rounds) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g)) (hq : 0 < q)
    (fine : 1024 * ((rounds : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (q : ℝ))
    (k : ℕ) (timeBound : k ≤ compactCenterHorizon n m * n)
    (stop : (compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n)
      (compactInitialLedger (m := m) H S)).compile.stopped π tape k) :
    let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n)
      (compactInitialLedger (m := m) H S)
    ∃ data, CompactPreparedPost H v S B data ∧
      compactTrainingToCoupons (cap := cap) H S irregular pivot fallback rounds (M.decode (M.compile.state π tape k)) =
        compactCouponEnter (List.finRange n) (compactCouponCheckpoint H data) := by
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n)
    (compactInitialLedger (m := m) H S)
  obtain ⟨data,known,legal,_⟩ := prepareCompactCoupons_checked (m := m) H S fallback pivot rounds B enough
    π tape sound irregular irr hq fine
  have eq := compactNumericPrepare_eq H S _ irregular pivot known
  refine ⟨data,legal,?_⟩
  change compactTrainingToCoupons H S irregular pivot fallback rounds (M.decode (M.compile.state π tape k)) = _
  have time : k ≤ compactCenterHorizon n m * (List.finRange n).length := by simpa using timeBound
  rw [← M.compile.state_freeze π tape time stop]
  change compactCouponEnter (List.finRange n) (compactCouponCheckpoint H
    (compactNumericPrepare H S pivot rounds (compactPhysicalSamples (m := m) H S fallback rounds π tape) irregular)) = _
  rw [eq]

end
end Cake.Cubic
