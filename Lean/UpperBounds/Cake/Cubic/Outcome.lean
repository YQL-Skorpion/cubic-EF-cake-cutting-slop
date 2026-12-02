import Cake.Cubic.RandomOracle
import Cake.NearCubic.ClosedCake

/-! Interpretation of the finite interval codes returned by the protocol as
a literal partition of the closed unit interval. -/

namespace Cake.Cubic.RandomProtocol

open MeasureTheory Set NearCubic

theorem closed_outcome {ι : Type*} [MeasurableSpace ι] [DecidableEq ι]
    (p : RandomProtocol ι) (legal : p.LegalAndSound) (v : ι → Valuation) (π : ReplyPolicy v)
    (tape : RandomTape) (step : ℕ) (done : p.stopped π tape step) (endpointOwner : ι) :
    let X := p.allocation (p.state π tape step)
    (∀ i, closedShare X endpointOwner i ⊆ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∃! i, x ∈ closedShare X endpointOwner i) ∧
    (∀ i j, (v i).measure.real (closedShare X endpointOwner j) ≤
      (v i).measure.real (closedShare X endpointOwner i)) := by
  obtain ⟨complete, fair⟩ := (legal v _ (p.state_legalTrace π tape step)).2 done
  exact ⟨(closed_partition complete endpointOwner).1, (closed_partition complete endpointOwner).2,
    closed_envy_free complete v fair endpointOwner⟩

end Cake.Cubic.RandomProtocol
