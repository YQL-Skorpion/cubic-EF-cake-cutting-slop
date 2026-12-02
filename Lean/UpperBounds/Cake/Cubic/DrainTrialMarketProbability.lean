import Cake.Cubic.DrainTrialFixedProbability
import Cake.Cubic.DrainMarketProbability

/-! The population-independent training coefficient and four-percent
failure bound for the actual selected market, using its normalized rows
and physical disjoint private stock. -/

namespace Cake.Cubic.Market.RecordedMarket

open MeasureTheory Cake.NearCubic Cake.NearCubic.Physical
open scoped ENNReal Classical
noncomputable section

local instance verifiedMarketTags : MeasurableSpace (Finset ℕ) := ⊤

theorem exists_drain_probability_constant :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [NeZero (DrainParameters.blockCount n)] (a : ℝ)
      (s : RecordedMarket n a) (v : Fin n → Valuation),
      s.sound v → 0 < a → 4*a = DrainParameters.priceUnit n →
      ∀ (exclude : Option s.Cell) (base : Fin n → PricedGroup n) (credit : Fin n → ℝ)
        (margin : Fin n → Fin n → ℝ) (extra : List (PricedGroup n)),
      let D := s.drainInput exclude base credit margin extra
      ∀ (V : D.Valid v) (render : Option (DrainOutput n) → Allocation (Fin n))
        (fallback : Allocation (Fin n)) (π : ReplyPolicy v),
      let whole := D.fullDrainMachine (t := C*n) (r := DrainParameters.blockCount n)
        (m := DrainParameters.couponCount n) (D.trainingStock_positive V) (D.firstBuyer V)
        (s.normalize, DrainParameters.residueCap n) render fallback
      tapeLaw {tape | D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V)
        (s.normalize, DrainParameters.residueCap n)
        (whole.decode (whole.compile.state π tape (DrainTrialInput.defaultDrainHorizon n (C*n)))) = none} ≤
      ENNReal.ofReal (4 / 100) := by
  obtain ⟨C, pos, all⟩ := DrainTrialInput.exists_default_fixedDrain_probability
  refine ⟨C,pos,?_⟩
  intro n _ _ a s v sound positive scale exclude base credit margin extra
  dsimp only
  intro V render fallback π
  exact all n (s.drainInput exclude base credit margin extra) v V s.normalize (s.normalize_nonnegative)
    scale (s.normalize_le_rawScale positive)
    (fun table valid i => s.orderedMass_sum exclude base credit margin extra sound V table valid i) render fallback π

end

end Cake.Cubic.Market.RecordedMarket
