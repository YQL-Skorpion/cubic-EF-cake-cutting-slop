import Cake.Cubic.CompactParameters
import Cake.Cubic.CompactTrainingPhysicalBridge

/-! A fixed sample multiplier for actual, sequential compact training. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped ENNReal BigOperators

def CompactTrainingPass (sampleConstant : ℕ) : Prop :=
  ∀ {n q : ℕ} [NeZero n] (_ : 2 ≤ n) {v : Fin n → Valuation}
    (H : ChartTable n (Fin q)) (S : CompactStock H) (fallback : Fin q) (π : ReplyPolicy v),
    (∀ g, Sound v (H.cells g)) →
      tapeLaw {tape | (compactPhysicalTrainingLedger (m := sampleConstant * n) H S fallback
        CompactParameters.rounds π tape).2 ∈ compactBadRecords v H.cells S.physicalScale
          CompactParameters.rounds (ENNReal.ofReal CompactParameters.trainingTolerance)} ≤ ENNReal.ofReal (1 / 100)

theorem exists_compactTrainingPass : ∃ sampleConstant : ℕ, 0 < sampleConstant ∧ CompactTrainingPass sampleConstant := by
  obtain ⟨sampleConstant,positive,bound⟩ := exists_compact_sequential_training_rate
    CompactParameters.rounds 16 CompactParameters.basic.2.2.2
  refine ⟨sampleConstant,positive,?_⟩
  intro n q _ hn v H S fallback π sound
  calc
    _ ≤ (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (16*n) :=
      bound n q (by omega) v π fallback H.cells sound
        (fun h g => total_nonneg v _ (sound g) h) H.row_pos S.physicalScale S.eligibleParents
    _ ≤ ENNReal.ofReal (1 / 100) := CompactParameters.restore_budget hn

end Cake.Cubic
