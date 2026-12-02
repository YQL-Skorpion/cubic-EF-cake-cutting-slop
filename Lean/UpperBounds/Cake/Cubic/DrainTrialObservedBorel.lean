import Cake.Cubic.DrainCompleteDialogue
import Cake.Cubic.DrainTrialSetupFixed

/-! Connect the measured training replies to the pure reserve and coupon
setup, making the complete fixed-input drain a Borel dialogue family. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Dialogue
open scoped Classical

noncomputable section

variable {n t r m : ℕ} {D : DrainTrialInput n}

local instance readNatTags : MeasurableSpace (Finset ℕ) := ⊤

theorem measurable_observedBeforeReserve (nonempty : ∀ h, 0 < (D.trainingStock h).length) :
    Measurable (fun out : Fin n → Fin t → IndexedSample n =>
      D.pureBeforeReserve (D.observedTraining nonempty out)) :=
  measurable_beforeReserve_fixedInput D (D.observedTraining nonempty)
    (fun _ => Finset.univ) (fun _ _ => rfl) (measurable_observedTrainingTable nonempty)

theorem borel_fullDrainDialogue [NeZero r] (D : DrainTrialInput n)
    (nonempty : ∀ h, 0 < (D.trainingStock h).length) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) :
    BorelFamily (fun seeds : DrainTrialSeeds n t r m => fullDrainDialogue D nonempty pivot normalization seeds) :=
  borel_fullDrainDialogue_of D nonempty pivot normalization (measurable_observedBeforeReserve nonempty)

end

end Cake.Cubic.DrainTrialInput
