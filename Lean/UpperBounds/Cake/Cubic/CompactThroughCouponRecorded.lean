import Cake.Cubic.CompactThroughCouponFamily
import Cake.Cubic.CompactThroughCouponExecution
import Cake.Cubic.CompactRecordedStock

/-! Passing recorded histograms run the exact certified training/coupon controller. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market TranscriptMachine
open scoped Classical BigOperators
noncomputable section

variable {n q m cap : ℕ} [NeZero n]

omit [NeZero n] in
theorem compactRecordedThroughCouponRead_specialize
    (H : ChartTable n (Fin q)) (S : CompactStock H) (irr : List (PricedGroup n))
    (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ)
    (state : CompactSequenceState n q m (List.finRange n) ⊕ CompactCouponSequenceState n q cap (List.finRange n)) :
    compactRecordedThroughCouponRead (m := m) (cap := cap) fallback pivot rounds B (List.finRange n) (List.finRange n)
      ((H,(((S.physicalScale,S.eligibleParents),(S.reserveGroups,S.shared.toList.map fun p => H.cells p.val)),irr)),state) =
      compactThroughCouponRead H S irr pivot fallback rounds B state := by
  cases state <;> rfl

theorem compactRecordedThroughCoupon_exact (H : ChartTable n (Fin q)) {β : ℝ} (small : β ≤ 1 / 80) (hn : 2 ≤ n) (hq : 0 < q)
    (passed : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (n : ℝ))
    (irr : List (PricedGroup n)) (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ) :
    let S := CompactStock.ofPassing H small hn hq passed
    let x : CompactParameterizedInput n q := (H,(compactRecordedStock H,irr))
    let F := compactRecordedThroughCouponFamily (m := m) (cap := cap) fallback pivot rounds B (List.finRange n) (List.finRange n)
    F.specialize x = compactThroughCouponMachine H S irr pivot fallback rounds B ∧
      ∀ state, compactRecordedThroughCouponRead (m := m) (cap := cap) fallback pivot rounds B (List.finRange n) (List.finRange n) (x,state) =
        compactThroughCouponRead H S irr pivot fallback rounds B state := by
  dsimp only
  rw [compactRecordedStock_exact H small hn hq passed]
  exact ⟨compactRecordedThroughCouponFamily_specialize H _ irr fallback pivot rounds B,
    compactRecordedThroughCouponRead_specialize H _ irr fallback pivot rounds B⟩

end
end Cake.Cubic
