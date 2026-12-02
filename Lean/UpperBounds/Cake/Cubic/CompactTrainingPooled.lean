import Cake.Cubic.CompactTrainingOfferBridge
import Cake.Cubic.CompactTrainingRecords

/-! The staged controller records local sample indices. The physical award
calculation can pool those same observations in the original global table. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q m : ℕ} [NeZero n]

omit [NeZero n] in
private theorem mem_whole_offer {A G : Type} (T : TrainingFeatureTable A G n) (samples : Finset A) (g p : G) :
    Sum.inl p ∈ T.offers samples true g ↔ p = g := by
  simp [TrainingFeatureTable.offers, trainingOffers]

omit [NeZero n] in
private theorem mem_endpoint_offer {A G : Type} (T : TrainingFeatureTable A G n) (samples : Finset A)
    (g : G) (a : A) (left : Bool) :
    Sum.inr (a,left) ∈ T.offers samples true g ↔ a ∈ samples ∧ T.group a = g := by
  cases left <;> simp [TrainingFeatureTable.offers, trainingOffers]

theorem compactPooled_scores (H : ChartTable n (Fin q)) (scale : Fin n → ℝ) (h : Fin n)
    (observed : CompactSamples n q m) (initial live : Finset (Fin q)) (subset : live ⊆ initial) :
    DrainMenuSnapshot.SameScores
      ((groupedFeatureTable H.cells (observed h)).compactLocalOffers Finset.univ live)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial h) h
      ((groupedFeatureTable H.cells (observed h)).featureValue scale)
      ((compactTrainingTable H observed).featureValue scale) live := by
  intro i g hg x
  let localTable := groupedFeatureTable H.cells (observed h)
  let fullTable := compactTrainingTable H observed
  change (∃ f ∈ localTable.compactLocalOffers Finset.univ live g, _) ↔
    ∃ e ∈ fullTable.compactOffers compactCenterSamples initial h g, _
  simp only [TrainingFeatureTable.compactLocalOffers, hg, if_pos,
    TrainingFeatureTable.compactOffers, subset hg]
  constructor
  · rintro ⟨f,hf,score⟩
    rcases f with p | ⟨a,l⟩
    · exact ⟨Sum.inl p, (mem_whole_offer fullTable _ g p).mpr ((mem_whole_offer localTable _ g p).mp hf), score⟩
    · obtain ⟨_,same⟩ := (mem_endpoint_offer localTable _ g a l).mp hf
      have belongs : (h,a) ∈ compactCenterSamples h := by simp [compactCenterSamples]
      exact ⟨Sum.inr ((h,a),l), (mem_endpoint_offer fullTable _ g (h,a) l).mpr ⟨belongs,same⟩, score⟩
  · rintro ⟨f,hf,score⟩
    rcases f with p | ⟨⟨j,a⟩,l⟩
    · exact ⟨Sum.inl p, (mem_whole_offer localTable _ g p).mpr ((mem_whole_offer fullTable _ g p).mp hf), score⟩
    · obtain ⟨belongs,same⟩ := (mem_endpoint_offer fullTable _ g (j,a) l).mp hf
      have center : j = h := by simpa [compactCenterSamples] using belongs
      subst j
      exact ⟨Sum.inr (a,l), (mem_endpoint_offer localTable _ g a l).mpr ⟨Finset.mem_univ a,same⟩, score⟩

theorem compactPooled_remaining (H : ChartTable n (Fin q)) (scale : Fin n → ℝ) (h : Fin n)
    (observed : CompactSamples n q m) (initial live : Finset (Fin q)) (subset : live ⊆ initial)
    (u : ℝ) (hu : 0 ≤ u) (rounds : ℕ)
    (bounds : ∀ j i g f, f ∈ (compactTrainingTable H observed).compactOffers compactCenterSamples initial j g →
      0 ≤ (compactTrainingTable H observed).featureValue scale i f ∧
        (compactTrainingTable H observed).featureValue scale i f ≤ u) :
    (CompactTraining.choose ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial h)
      h u rounds live hu (bounds h)).remaining = compactNextEligible H.cells scale h rounds live (observed h) := by
  rw [DrainMenuSnapshot.compactRemaining_eq]
  exact DrainMenuSnapshot.iterateRemaining_eq_of_scores _ _ h _ _ live
    (fun i g hg x => (compactPooled_scores H scale h observed initial live subset i g hg x).symm) (rounds+1)

end
end Cake.Cubic
