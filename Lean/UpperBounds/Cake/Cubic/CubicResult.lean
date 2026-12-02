import Cake.Cubic.CubicProtocol
import Cake.Cubic.CompactRecordedAttempt

/-! Complete exact envy-free cake cutting with cubic expected
Robertson–Webb query complexity. -/

namespace Cake.Cubic

open MeasureTheory Set HistogramProcedure
open scoped Classical
noncomputable section

set_option synthInstance.maxSize 512


/-- One universal constant bounds the expected number of individual Cut
and Eval queries for every nonatomic valuation profile and every
measurable nonanticipating legal reply policy. The protocol always
returns a complete, exactly envy-free allocation when it stops, and
it stops almost surely. -/
theorem cubic_expected_query_bound : CubicExpectedQueryBound := by
  obtain ⟨samples, _, training⟩ := exists_compactTrainingPass
  let State (n : ℕ) (_ : 2 ≤ n) (_ : Fin n) :=
    CompactRecordedAttemptState n (samples*n)
  let recordedSpace (n : ℕ) (large : 2 ≤ n) (ref : Fin n) : MeasurableSpace (State n large ref) :=
    inferInstanceAs (MeasurableSpace (CompactRecordedAttemptState n (samples*n)))
  let attempt (n : ℕ) (large : 2 ≤ n) (ref : Fin n) :
      @CompactOpeningTrial n (OpeningParentCount n) (State n large ref) (recordedSpace n large ref) :=
    letI : NeZero n := ⟨by omega⟩
    compactRecordedAttempt large ref (samples*n)
  apply cubic_of_compact_attempts (3*samples+14680194) State recordedSpace attempt
  · intro n large ref
    change compactAttemptStepsPred n (samples*n) + 1 ≤ (3*samples+14680194)*n^3
    exact compactAttemptStepsPred_cubic large le_rfl
  · intro n large ref
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
    exact compactRecordedAttempt_retry large ref samples training

end
end Cake.Cubic
