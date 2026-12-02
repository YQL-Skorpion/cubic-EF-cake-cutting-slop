import Cake.Cubic.CompactThroughCouponObserved
import Cake.Cubic.CompactExitFixedCertificate
import Cake.Cubic.CompactAttemptExit

/-! The actual compact coupon checkpoint has a certified physical exit packet. -/

namespace Cake.Cubic.CompactParameters

open NearCubic NearCubic.Physical Market
open scoped Classical BigOperators

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation} {bank : List (Cell n)}

set_option maxHeartbeats 3000000 in
theorem compactThroughCoupon_packet (H : ChartTable n (Fin (parentCount n))) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (pivot : Fin n) (fallback : Fin (parentCount n)) (hn : 2 ≤ n) (π : ReplyPolicy v) (tape : RandomTape)
    (sound : ∀ g, Sound v (H.cells g))
    (passes : ∀ i, (∑ g, |H.numeric.raw i g - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    (bankContent : ∀ x, (∑ g, (atPoint x).cells (H.cells g)) = (atPoint x).cells bank) :
    let W := compactThroughCouponMachine (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds touched
    let final := W.compile.state π tape (compactThroughCouponHorizon n m (proposalCount n))
    let observed := compactPhysicalSamples (m := m) H S fallback rounds π tape
    let menu : CompactMenuRun H S m rounds := ⟨observed,
      (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
        (4 / (parentCount n : ℝ)) rounds (List.finRange n) S.eligibleParents⟩
    ∀ d, compactThroughCouponRead H S irregular pivot fallback rounds touched (W.decode final) = some d →
      ∃ R : menu.Run, menu.result = some R ∧
        CompactExitCertificate menu R v bank touched (compactExitPacketOrDefault (some d)) ∧
        (compactExitPacketOrDefault (some d)).2.parentFragments.length ≤ parentCount n + 2*n ∧
        ∀ c ∈ R.snapshots, (c.center,c.entering,menu.samples c.center) ∈
          (compactPhysicalTrainingLedger H S fallback rounds π tape).2 := by
  have sizes := size_bounds hn
  have fine := sizes.2.2.2.2.1
  have qpos := sizes.2.1
  have bought := (compactThroughCoupon_checked (m := m) (cap := proposalCount n)
    H S irregular irr pivot fallback rounds touched basic.1 π tape sound qpos fine).2
  have prepare := compactThroughCoupon_observed (m := m) (cap := proposalCount n)
    H S irregular irr pivot fallback rounds touched basic.1 π tape sound qpos fine
  have valid := compactPhysicalSamples_valid (m := m) H S fallback rounds π tape sound
  dsimp only
  intro d hd
  obtain ⟨prepared,paid⟩ := bought d hd
  obtain ⟨R,found,cert⟩ := CompactExitCertificate.ofRecordedPreparation _ irregular pivot hn
    valid passes bankContent (p := compactExitPacketOrDefault (some d)) (prepare d hd) prepared paid
  obtain ⟨recorded,got,_,ledger⟩ := compactPhysicalTraining_checked (m := m) H S fallback rounds π tape sound
  have same : R = recorded := Option.some.inj (found.symm.trans got)
  refine ⟨R,found,cert,?_,?_⟩
  · exact (CompactMenuRun.couponResidue_fragment_count _ R cert.batch)
  · simpa only [same] using ledger

end Cake.Cubic.CompactParameters
