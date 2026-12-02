import Cake.Cubic.GhostHits
import Cake.Cubic.ThresholdMeasurable
import Cake.Cubic.ThresholdTraces

/-! The training sample controls thresholds and deleted groups even when
both are selected from the observations. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section
open scoped Classical

variable {A I Ω G : Type*} [Fintype A] [Fintype I] [MeasurableSpace Ω]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

def trainingFailure (μ : Measure Ω) (f : I → Ω → ℝ) (group : Ω → G)
    (eligible : Set Ω) (d : ℕ) (ε : ℝ≥0∞) : Set (A → Ω) :=
  {sample | ∃ (t : I → ℝ) (deleted : Finset G), deleted.card ≤ d ∧
    ε < μ (thresholdSet f group eligible deleted t) ∧
    Disjoint (range sample) (thresholdSet f group eligible deleted t)}

theorem sampleLaw_trainingFailure_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : I → Ω → ℝ} (measurable_f : ∀ i, Measurable (f i))
    {group : Ω → G} (measurable_group : Measurable group) {eligible : Set Ω}
    (measurable_eligible : MeasurableSet eligible) (d r : ℕ) {ε : ℝ} (εnonnegative : 0 ≤ ε)
    (cutoff : (r : ℝ) ≤ (Fintype.card A : ℝ) * ε / 2)
    (meanLower : 32 ≤ (Fintype.card A : ℝ) * ε) :
    sampleLaw μ (trainingFailure (A := A) μ f group eligible d (ENNReal.ofReal ε)) ≤
      2 * (((∑ j ∈ Finset.Iic (Fintype.card I), (Fintype.card (A × Bool)).choose j) *
        (∑ j ∈ Finset.Iic d, (Fintype.card (A × Bool)).choose j) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by
  let J := {w : (I → ℚ) × Finset G // w.2.card ≤ d ∧
    ENNReal.ofReal ε < μ (thresholdSet f group eligible w.2 (fun i => w.1 i))}
  let family (j : J) := thresholdSet f group eligible j.val.2 (fun i => j.val.1 i)
  have repr : trainingFailure (A := A) μ f group eligible d (ENNReal.ofReal ε) = missesFamily family := by
    ext sample
    constructor
    · rintro ⟨t, deleted, few, mass, disjoint⟩
      obtain ⟨q, hq, misses⟩ := exists_rational_threshold_witness mass disjoint
      exact ⟨⟨(q, deleted), few, hq⟩, fun i member => Set.disjoint_left.mp misses ⟨i, rfl⟩ member⟩
    · rintro ⟨j, misses⟩
      exact ⟨fun i => j.val.1 i, j.val.2, j.property.1, j.property.2,
        Set.disjoint_left.mpr fun _ ⟨i, hx⟩ member => misses i (hx ▸ member)⟩
  have mass (j : J) : ε ≤ μ.real (family j) := by
    have greater := ENNReal.toReal_mono (measure_ne_top μ _) j.property.2.le
    rwa [ENNReal.toReal_ofReal εnonnegative] at greater
  rw [repr]
  refine sampleLaw_missesFamily_le (family := family) μ (fun (j : J) => measurableSet_thresholdSet
    measurable_f measurable_group measurable_eligible j.val.2 _) _ _ ?_ ?_ ?_
  · intro j
    exact cutoff.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass j) (by positivity)) (by norm_num))
  · intro j
    exact meanLower.trans (mul_le_mul_of_nonneg_left (mass j) (by positivity))
  · intro points
    letI : DecidableEq (A × Bool) := Classical.decEq _
    let features : I → A × Bool → ℝ := fun i p => f i (points p)
    let groups : A × Bool → G := fun p => group (points p)
    let allowed : Finset (A × Bool) := Finset.univ.filter fun p => points p ∈ eligible
    have sub : familyTraces family points ⊆ admissibleTraces features groups allowed d := by
      intro trace ht
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp ht).2
      have eq : sampleTrace (family j) points =
          (thresholdTrace features (fun i => j.val.1 i) \
            Finset.univ.filter (fun p => groups p ∈ j.val.2)) ∩ allowed := by
        ext p
        simp [sampleTrace, family, thresholdSet, thresholdTrace, features, groups, allowed]; tauto
      rw [eq]
      exact mem_admissibleTraces features groups allowed (fun i => j.val.1 i) _ j.property.1
    exact (Finset.card_le_card sub).trans (card_admissibleTraces features groups allowed d)

end
end Cake.Cubic
