import Cake.Cubic.DrainTrainingMachine
import Cake.Cubic.DrainTrainingRate
import Cake.Cubic.FreshSuffix

/-! The marginal law of each center's stock samples in the actual
all-center read. The legal policy can see every revealed seed. -/

namespace Cake.Cubic.DrainTrialInput

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped BigOperators ENNReal Classical
noncomputable section

variable {n m : ℕ} (D : DrainTrialInput n) {v : Fin n → Valuation}
variable (V : D.Valid v) (π : ReplyPolicy v)

def centerSeed (h : Fin n) (tape : RandomTape) (j : Fin m) : UnitPoint × UnitPoint :=
  trainingPair (unflattenSeeds (SeedMachine.tapePrefix (n*(m+m)) tape) h) j

private theorem centerSeed_eq (h : Fin n) :
    (centerSeed (m := m) h) = SeedMachine.tapePairs m ∘ suffixTape ((m+m)*h.val) := by
  funext tape j
  apply Prod.ext
  · change tape (j.val + (m+m)*h.val) = tape ((m+m)*h.val + j.val)
    rw [Nat.add_comm]
  · change tape ((m+j.val) + (m+m)*h.val) = tape ((m+m)*h.val + (m+j.val))
    rw [Nat.add_comm]

theorem measurable_centerSeed (h : Fin n) : Measurable (centerSeed (m := m) h) := by
  rw [centerSeed_eq]
  exact (SeedMachine.measurable_tapePairs m).comp (measurable_suffixTape _)

theorem centerSeed_law (h : Fin n) :
    tapeLaw.map (centerSeed (m := m) h) = Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit) := by
  rw [centerSeed_eq, ← Measure.map_map (SeedMachine.measurable_tapePairs m) (measurable_suffixTape _),
    tapeLaw_suffix, SeedMachine.tapePairs_law]

def centerSamples (tape : RandomTape) (h : Fin n) (j : Fin m) :
    GroupedSample (D.trainingStock h).length n :=
  (((D.observedTraining (D.trainingStock_positive V) (D.trainingOutput π tape)).table h).group j,
    (D.trainingOutput π tape h j).2)

theorem centerSamples_checked (tape : RandomTape) (h : Fin n) (j : Fin m) :
    let out := D.centerSamples V π tape h j
    let stock := DrainStock.chart D.scale D.groups h
    out.1 = weightedTag (stockWeights h stock) ⟨0,D.trainingStock_positive V h⟩ (centerSeed h tape j).1 ∧
      out.2.Correct v h (stock out.1) (centerSeed h tape j).2 := by
  obtain ⟨g, recorded, tagged, cert⟩ := (D.trainingOutput_valid V π tape).1 h j
  have fits : (D.trainingOutput (m := m) π tape h j).1 < (D.trainingStock h).length :=
    recorded.symm ▸ g.isLt
  have which : (D.centerSamples (m := m) V π tape h j).1 = g := by
    apply Fin.ext
    simpa only [centerSamples, observedTraining, dif_pos fits] using recorded
  dsimp only
  rw [which]
  exact ⟨tagged,cert⟩

include V in
theorem centerStockMass_positive (h : Fin n) (g : D.Index h) :
    0 < total h (DrainStock.chart D.scale D.groups h g) := by
  have lower := (V.groupBounds h _ (DrainStock.training_mem D.scale D.groups h g)).1
  exact pos_of_mul_pos_right (V.unitPositive.trans_le lower) (V.scalePositive h).le

theorem centerSamples_law (h : Fin n) :
    tapeLaw.map (fun tape (j : Fin m) =>
      ((D.centerSamples V π tape h j).1, (D.centerSamples V π tape h j).2.point)) =
      sampleLaw (A := Fin m) (stockSampleLaw v h (DrainStock.chart D.scale D.groups h)) :=
  groupedPoints_law tapeLaw h ⟨0,D.trainingStock_positive V h⟩ _
    (D.trainingStock_sound V h) (D.centerStockMass_positive V h)
    (measurable_centerSeed h) (centerSeed_law h) _ (fun tape j => D.centerSamples_checked V π tape h j)

theorem measurable_centerSamples (h : Fin n) (j : Fin m) :
    Measurable (fun tape => D.centerSamples V π tape h j) := by
  have observations : Measurable (D.trainingOutput (m := m) π) :=
    Dialogue.measurable_seededOutput borel_trainingRead D.trainingStock _ _ π _ (n*(m*(n+1)))
  have read : Measurable (fun tape => D.trainingOutput (m := m) π tape h j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply h).comp observations)
  let tag (g : ℕ) : Fin (D.trainingStock h).length :=
    if good : g < _ then ⟨g,good⟩ else ⟨0,D.trainingStock_positive V h⟩
  exact ((measurable_of_countable tag).comp read.fst).prodMk read.snd

def missesTraining (ε : ℝ≥0∞) : Set RandomTape :=
  ⋃ h : Fin n, {tape | (fun j : Fin m =>
        ((D.centerSamples V π tape h j).1, (D.centerSamples V π tape h j).2.point)) ∈
      trainingFailure (stockSampleLaw v h (DrainStock.chart D.scale D.groups h))
        (fun i => stockEndpointFeature v (DrainStock.chart D.scale D.groups h) D.scale h i false)
        Prod.fst Set.univ (2*n) ε}

theorem allCenterTraining_rate (decay : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ n (D : DrainTrialInput n) (v : Fin n → Valuation) (V : D.Valid v)
        (π : ReplyPolicy v),
      tapeLaw (D.missesTraining (m := C*n) V π (ENNReal.ofReal ε)) ≤
        (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (decay*n) := by
  obtain ⟨C, positiveC, uniform⟩ := exists_uniform_linear_training_sample 2 decay positive
  refine ⟨C, positiveC, ?_⟩
  intro n D v V π
  unfold missesTraining
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have bound (h : Fin n) :
      tapeLaw {tape | (fun j : Fin (C*n) => ((D.centerSamples V π tape h j).1,
        (D.centerSamples V π tape h j).2.point)) ∈
        trainingFailure (stockSampleLaw v h (DrainStock.chart D.scale D.groups h))
          (fun i => stockEndpointFeature v (DrainStock.chart D.scale D.groups h) D.scale h i false)
          Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)} ≤ (2⁻¹ : ℝ≥0∞) ^ (decay*n) := by
    let g := (DrainStock.training D.scale D.groups h).length
    let stock := DrainStock.chart D.scale D.groups h
    let μ := stockSampleLaw v h stock
    let f := fun i => stockEndpointFeature v stock D.scale h i false
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_stockSampleLaw v h ⟨0,D.trainingStock_positive V h⟩ stock
      (D.trainingStock_sound V h) (D.centerStockMass_positive V h)
    let points (tape : RandomTape) (j : Fin (C*n)) : Fin g × ℝ :=
      ((D.centerSamples V π tape h j).1, (D.centerSamples V π tape h j).2.point)
    have measured : Measurable points := measurable_pi_lambda _ fun j =>
      ((D.measurable_centerSamples V π h j).fst).prodMk
        (measurable_sample_point.comp (D.measurable_centerSamples V π h j).snd)
    have features i : Measurable (f i) := measurable_stockEndpointFeature v stock D.scale h i false
    let missed : Set (Fin (C*n) → Fin g × ℝ) :=
      trainingFailure μ f Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)
    have measuredMissed : MeasurableSet missed :=
      measurableSet_trainingFailure μ features measurable_fst MeasurableSet.univ _ _
    change tapeLaw (points ⁻¹' missed) ≤ _
    rw [← Measure.map_apply (μ := tapeLaw) measured measuredMissed,
      show tapeLaw.map points = sampleLaw μ from D.centerSamples_law V π h]
    exact uniform (Fin g × ℝ) (Fin g) n (by have := V.population; omega) μ f features
      Prod.fst measurable_fst Set.univ MeasurableSet.univ
  calc
    _ ≤ ∑ _h : Fin n, (2⁻¹ : ℝ≥0∞) ^ (decay*n) := Finset.sum_le_sum (fun h _ => bound h)
    _ = _ := by simp [nsmul_eq_mul]

end
end Cake.Cubic.DrainTrialInput
