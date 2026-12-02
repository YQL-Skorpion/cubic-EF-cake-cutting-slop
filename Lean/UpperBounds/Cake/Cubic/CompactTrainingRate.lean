import Cake.Cubic.CompactTrialTraining
import Cake.Cubic.CompactTrainingSampleLaw
import Cake.Cubic.DrainTrainingRate

/-! Conditional one-center sampling bound for compact training. The drawn
points use the original bank even when eligibility was set by earlier
centers. Offered whole parents participate in the endpoint test. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Finset Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n q m : ℕ}

def compactEligibleEvent (live : Finset (Fin q)) : Set (Fin q × ℝ) :=
  {p | p.1 ∈ live}

theorem measurableSet_compactEligibleEvent (live : Finset (Fin q)) :
    MeasurableSet (compactEligibleEvent live) :=
  measurable_fst (live.finite_toSet.measurableSet)

def compactMissedCenter (v : Fin n → Valuation) (h : Fin n) (stock : Stock q n) (scale : Fin n → ℝ)
    (live : Finset (Fin q)) (rounds : ℕ) (ε : ℝ≥0∞) : Set (Fin m → Fin q × ℝ) :=
  trainingFailure (stockSampleLaw v h stock)
    (fun i => stockEndpointFeature v stock scale h i true) Prod.fst (compactEligibleEvent live)
    ((rounds + 1) * n) ε

theorem measurableSet_compactMissedCenter (v : Fin n → Valuation) (h : Fin n) (stock : Stock q n)
    [IsProbabilityMeasure (stockSampleLaw v h stock)]
    (scale : Fin n → ℝ) (live : Finset (Fin q)) (rounds : ℕ) (ε : ℝ≥0∞) :
    MeasurableSet (compactMissedCenter (m := m) v h stock scale live rounds ε) :=
  measurableSet_trainingFailure _ (fun i => measurable_stockEndpointFeature v stock scale h i true)
    measurable_fst (measurableSet_compactEligibleEvent live) _ _

/-- The training count is linear in buyers for fixed ordinary-round count.
Current eligibility may be any fixed finite set at this conditional entry. -/
theorem compact_center_training_rate (rounds decay : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ n q : ℕ, 0 < n → ∀ (v : Fin n → Valuation) (π : ReplyPolicy v)
      (h : Fin n) (fallback : Fin q) (stock : Stock q n),
      (∀ j, Sound v (stock j)) → (∀ j, 0 ≤ total h (stock j)) → (0 < ∑ j, total h (stock j)) →
      ∀ (scale : Fin n → ℝ) (live : Finset (Fin q)),
        tapeLaw {tape | groupedTrainingPoints (m := C*n) h fallback stock π tape ∈
          compactMissedCenter v h stock scale live rounds (ENNReal.ofReal ε)} ≤
          (2⁻¹ : ℝ≥0∞) ^ (decay*n) := by
  obtain ⟨C, hC, bound⟩ := exists_uniform_linear_training_sample (rounds+1) decay positive
  refine ⟨C,hC,?_⟩
  intro n q hn v π h fallback stock sound nonneg rowPositive scale live
  let μ := stockSampleLaw v h stock
  letI := isProbabilityMeasure_stockSampleLaw_nonnegative v h stock sound nonneg rowPositive
  let points := groupedTrainingPoints (m := C*n) h fallback stock π
  let missed := compactMissedCenter (m := C*n) v h stock scale live rounds (ENNReal.ofReal ε)
  have ms : MeasurableSet missed := measurableSet_compactMissedCenter v h stock scale live rounds _
  change tapeLaw (points ⁻¹' missed) ≤ _
  rw [← Measure.map_apply (measurable_groupedTrainingPoints h fallback stock π) ms,
    show tapeLaw.map points = sampleLaw μ from groupedTrainingOutput_law_nonnegative h fallback stock π
      sound nonneg rowPositive]
  exact bound (Fin q × ℝ) (Fin q) n hn μ
    (fun i => stockEndpointFeature v stock scale h i true)
    (fun i => measurable_stockEndpointFeature v stock scale h i true)
    Prod.fst measurable_fst (compactEligibleEvent live) (measurableSet_compactEligibleEvent live)

namespace TrainingFeatureTable

variable {A G : Type} (T : TrainingFeatureTable A G n) (draws : Finset A) (live : Finset G)

def compactLocalOffers (g : G) : Finset (TrainingFeature A G) :=
  if g ∈ live then T.offers draws true g else ∅

variable {v : Fin n → Valuation}

theorem compactLocalFeature_bound (scale : Fin n → ℝ) (valid : T.Valid v) {u : ℝ}
    (nonnegative : ∀ i, 0 ≤ scale i)
    (bound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ u) :
    ∀ i g f, f ∈ T.compactLocalOffers draws live g → 0 ≤ T.featureValue scale i f ∧ T.featureValue scale i f ≤ u := by
  intro i g f hf
  by_cases hg : g ∈ live
  · have pass : f ∈ T.offers draws true g := by simpa [compactLocalOffers, hg] using hf
    apply T.compact_feature_bound scale (fun _ => draws) u valid nonnegative i i g f pass
    exact bound i g hg
  · simp [compactLocalOffers, hg] at hf

def compactChooseLocal (scale : Fin n → ℝ) (h : Fin n) (u : ℝ) (rounds : ℕ) (valid : T.Valid v)
    (hu : 0 ≤ u) (nonnegative : ∀ i, 0 ≤ scale i)
    (bound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ u) :
    CompactTraining (T.featureValue scale) (T.compactLocalOffers draws live) h u rounds live :=
  CompactTraining.choose _ _ h u rounds live hu (T.compactLocalFeature_bound draws live scale valid nonnegative bound)

theorem compactLocal_remaining_subset (scale : Fin n → ℝ) (h : Fin n) (u : ℝ) (rounds : ℕ)
    (R : CompactTraining (T.featureValue scale) (T.compactLocalOffers draws live) h u rounds live) :
    R.remaining ⊆ live := R.final.remaining_subset.trans R.ordinary.remaining_subset

theorem compactLocal_sample_pass (scale : Fin n → ℝ) (h : Fin n) (u : ℝ) (rounds : ℕ)
    (R : CompactTraining (T.featureValue scale) (T.compactLocalOffers draws live) h u rounds live) (valid : T.Valid v)
    {a : A} (ha : a ∈ draws) (survivor : T.group a ∈ R.remaining) (i : Fin n) :
    trueEndpointFeature v (T.stock (T.group a)) scale h i true (T.mark a) ≤ R.threshold i := by
  have enter := T.compactLocal_remaining_subset draws live scale h u rounds R survivor
  have prefixOffer : (Sum.inr (a,true) : TrainingFeature A G) ∈ T.compactLocalOffers draws live (T.group a) := by
    simp [compactLocalOffers, enter, offers, trainingOffers, ha]
  have suffixOffer : (Sum.inr (a,false) : TrainingFeature A G) ∈ T.compactLocalOffers draws live (T.group a) := by
    simp [compactLocalOffers, enter, offers, trainingOffers, ha]
  have whole : (Sum.inl (T.group a) : TrainingFeature A G) ∈ T.compactLocalOffers draws live (T.group a) := by
    simp [compactLocalOffers, enter, offers, trainingOffers]
  have left := learnedThreshold_pass (i := i) (h := h) (v := T.featureValue scale) survivor prefixOffer
  have right := learnedThreshold_pass (i := i) (h := h) (v := T.featureValue scale) survivor suffixOffer
  have all := learnedThreshold_pass (i := i) (h := h) (v := T.featureValue scale) survivor whole
  have parent (j : Fin n) : (byValue (v j)).cells (T.stock (T.group a)) = total j (T.stock (T.group a)) :=
    cells_actual (valid.1 _) j
  have read (j : Fin n) : chartPrefix (v j) (T.stock (T.group a)) (T.mark a) = total j (T.left a) :=
    ((valid.2 a).2.2.2 j).1.symm
  have rest (j : Fin n) : total j (T.stock (T.group a)) - total j (T.left a) = total j (T.right a) := by
    linarith [((valid.2 a).2.2.2 j).2]
  unfold trueEndpointFeature endpointFeature
  simp only [parent, read, rest, if_true]
  exact max_le (max_le left right) all

end TrainingFeatureTable

end
end Cake.Cubic
