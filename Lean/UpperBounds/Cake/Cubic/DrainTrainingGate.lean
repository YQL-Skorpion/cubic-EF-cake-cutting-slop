import Cake.Cubic.DrainTrainedMass
import Cake.Cubic.DrainCompleteDialogue

/-! The early bad-training event is measurable in the recorded output
alone. The probabilistic analysis can therefore condition before the
first reserve draw without revealing any further randomness. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {n m : ℕ} {D : DrainTrialInput n} {v : Fin n → Valuation} (V : D.Valid v)

abbrev TrainingReadout (n m : ℕ) := Fin n → Fin m → IndexedSample n

def observedBad (ε : ℝ≥0∞) : Set (TrainingReadout n m) := ⋃ h : Fin n,
  {out |
    let S := D.observedTraining (D.trainingStock_positive V) out
    let C := DrainStock.chart D.scale D.groups h
    trainingPoints S h ∈ trainingFailure (stockSampleLaw v h C)
      (fun i => stockEndpointFeature v C D.scale h i false) Prod.fst Set.univ (2*n) ε}

theorem measurableSet_observedBad (ε : ℝ≥0∞) : MeasurableSet (observedBad (m := m) V ε) := by
  unfold observedBad
  apply MeasurableSet.iUnion
  intro h
  let C := DrainStock.chart D.scale D.groups h
  let μ := stockSampleLaw v h C
  let f := fun i => stockEndpointFeature v C D.scale h i false
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_stockSampleLaw v h
    ⟨0,D.trainingStock_positive V h⟩ C (D.trainingStock_sound V h) (D.centerStockMass_positive V h)
  let points := fun out : TrainingReadout n m =>
    trainingPoints (D.observedTraining (D.trainingStock_positive V) out) h
  have features i : Measurable (f i) := measurable_stockEndpointFeature v C D.scale h i false
  have pointMeas : Measurable points := by
    apply measurable_pi_lambda
    intro j
    have shot : Measurable (fun out : TrainingReadout n m => out h j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply h)
    let tag (z : ℕ) : D.Index h :=
      if fits : z < (D.trainingStock h).length then ⟨z,fits⟩ else ⟨0,D.trainingStock_positive V h⟩
    exact ((measurable_of_countable tag).comp shot.fst).prodMk (measurable_sample_point.comp shot.snd)
  exact (measurableSet_trainingFailure μ features measurable_fst MeasurableSet.univ _ _).preimage pointMeas

theorem missesTraining_eq_observedBad (π : ReplyPolicy v) (ε : ℝ≥0∞) :
    D.missesTraining (m := m) V π ε = D.trainingOutput (m := m) π ⁻¹' observedBad (m := m) V ε := by
  ext tape
  unfold missesTraining observedBad
  rw [Set.mem_preimage, Set.mem_iUnion, Set.mem_iUnion]
  exact exists_congr fun h => Iff.rfl

theorem goodObserved_mass (ε : ℝ) (nonnegative : 0 ≤ ε) (out : TrainingReadout n m)
    (valid : (D.observedTraining (D.trainingStock_positive V) out).Valid (v := v))
    (good : out ∉ observedBad V (ENNReal.ofReal ε)) (h : Fin n) :
    let S := D.observedTraining (D.trainingStock_positive V) out
    (∑ g ∈ survivors V S valid h, scaledBad V S valid h g) ≤ ε / (8*(n : ℝ)) := by
  dsimp only
  apply learnedBad_scaled_mass_le V _ valid h rfl nonnegative
  intro failure
  apply good
  apply Set.mem_iUnion.mpr
  exact ⟨h, failure⟩

def trainingReadoutAt (D : DrainTrialInput n) (h : History) : TrainingReadout n m :=
  Dialogue.SeededState.output (fun p => trainingRead p.1 p.2) D.trainingStock (fun _ _ => ⟨0,0,([],[])⟩)
    ((D.trainingMachine (m := m)).decode h)

theorem measurable_trainingReadoutAt (D : DrainTrialInput n) :
    Measurable (trainingReadoutAt (m := m) D) :=
  ((measurable_id.sumElim measurable_const).comp
    (Dialogue.ReplayState.measurable_observation (borel_trainingRead (n := n) (m := m)))).comp
    ((Dialogue.SeededState.measurable_replay D.trainingStock).comp
      (D.trainingMachine (m := m)).decode_measurable)

theorem trainingReadoutAt_eq (π : ReplyPolicy v) (tape : RandomTape) :
    trainingReadoutAt (m := m) D
        ((D.trainingMachine (m := m)).compile.state π tape (n*(m+m) + n*(m*(n+1)))) =
      D.trainingOutput π tape := rfl

end
end Cake.Cubic.DrainTrialInput
