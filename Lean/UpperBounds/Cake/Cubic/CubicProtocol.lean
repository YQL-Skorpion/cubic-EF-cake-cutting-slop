import Cake.Cubic.CubicFromCompact
import Cake.Cubic.CompactHistogramProcedure

/-! Assemble the measured histogram, the two opening procedures, the
residue drains, and the smaller-side recursion. -/

namespace Cake.Cubic

open MeasureTheory Set HistogramProcedure TranscriptMachine
open scoped Classical ENNReal
noncomputable section

/-- The complete protocol from the finite compact trial. Repair and
subsequent draining use a common universal sample-size multiplier. -/
theorem cubic_of_compact_attempts (L : ℕ)
    (State : (n : ℕ) → (large : 2 ≤ n) → Fin n → Type)
    (space : ∀ n (large : 2 ≤ n) ref, MeasurableSpace (State n large ref))
    (trials : ∀ n (large : 2 ≤ n) ref,
      @CompactOpeningTrial n (OpeningParentCount n) (State n large ref) (space n large ref))
    (horizon : ∀ n (large : 2 ≤ n) ref, (trials n large ref).stepsPred+1 ≤ L*n^3)
    (correct : ∀ n (large : 2 ≤ n) ref,
      letI := space n large ref
      letI : NeZero n := ⟨by omega⟩
      RetryInput (trials n large ref) (ref := ref) (on := fun H => H ∉ failedHistogram ref)
        (CompactAccepted ref (CompactParameters.proposalCount n))) :
    CubicExpectedQueryBound := by
  obtain ⟨C,_,passing⟩ := exists_marketDrainsPass
  let compact (n : ℕ) (large : 2 ≤ n) (ref : Fin n) : HistogramProcedure n (OpeningParentCount n) :=
    letI := space n large ref
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
    compactHistogramProcedure (trials n large ref) C
  apply cubic_from_compact C (2*L+independentCost C) passing compact
  intro n large ref
  letI := space n large ref
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
  exact compactHistogramProcedure_correct (trials n large ref) C L large rfl passing
    (horizon n large ref) (correct n large ref)

end
end Cake.Cubic
