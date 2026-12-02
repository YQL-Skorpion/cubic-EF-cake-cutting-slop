import Cake.Cubic.ChartMeasurable
import Cake.Cubic.SampleProduct
import Cake.Cubic.SeededDialogue

/-! Actual transcript execution of a fixed-size training sample on one
entering chart. The physical points have the intended product law even
though the legal reply policy can adapt inside the training dialogue. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {n m : ℕ}

def pricedTrainingMachine (i : Fin n) (C : List (Cell n)) :
    TranscriptMachine (Fin n) (Dialogue.SeededState m (List (Cell n))) :=
  Dialogue.seededMachine (borel_pricedChartSamples (m := m) i) C (fun _ _ => ∅) (fun _ => ∅)

def pricedTrainingResult (i : Fin n) (C : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) : RandomTape → Fin m → PricedChartSample n :=
  Dialogue.seededOutput (borel_pricedChartSamples (m := m) i) C (fun _ _ => ∅) (fun _ => ∅) π
    (fun _ => ⟨0, ([],[])⟩) (m * (n+1))

theorem measurable_pricedTrainingResult (i : Fin n) (C : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) : Measurable (pricedTrainingResult (m := m) i C π) :=
  Dialogue.measurable_seededOutput (borel_pricedChartSamples i) C (fun _ _ => ∅) (fun _ => ∅)
    π _ (m * (n+1))

theorem pricedTrainingResult_checked (i : Fin n) (C : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) (sound : Sound v C) (nonnegative : 0 ≤ total i C) (tape : RandomTape) :
    (∀ j : Fin m, (pricedTrainingResult i C π tape j).Correct v i C (tape j.val)) ∧
      (pricedTrainingMachine (m := m) i C).compile.stopped π tape (m + m * (n+1)) :=
  Dialogue.seededOutput_checked
    (post := fun u (out : Fin m → PricedChartSample n) => ∀ j, (out j).Correct v i C (u j))
    (borel_pricedChartSamples i) C (fun _ _ => ∅) (fun _ => ∅) π _ tape
    (fun u => pricedChartSamples_checked v i C sound nonnegative u)

theorem pricedTrainingResult_law (i : Fin n) (C : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) (sound : Sound v C) (positive : 0 < total i C) :
    tapeLaw.map (fun tape (j : Fin m) => (pricedTrainingResult i C π tape j).point) =
      Measure.pi (fun _ : Fin m => (ENNReal.ofReal (total i C))⁻¹ •
        ((virtualChartLayout C).joined (v i)).measure.restrict (Ioc 0 (virtualChartLayout C).length)) := by
  let layout := virtualChartLayout C
  let row := layout.joined (v i)
  have mass : row.mass 0 layout.length = total i C :=
    (layout.joined_total (v i)).trans (virtualChartLayout_total v i C sound)
  have law := valueMark_product_law tapeLaw (fun _ : Fin m => row) (fun _ => 0)
    (fun _ => layout.length) (fun _ => mass.symm ▸ positive)
    (SeedMachine.measurable_tapePrefix m) (SeedMachine.tapePrefix_law m)
    (fun tape j => (pricedTrainingResult i C π tape j).point) (fun tape j => by
      rw [mass, ← chartPrefix_joined]
      exact ((pricedTrainingResult_checked i C π sound positive.le tape).1 j).2.1)
  simpa only [mass] using law

end
end Cake.Cubic
