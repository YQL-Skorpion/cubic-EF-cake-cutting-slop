import Cake.Cubic.GhostEvent

/-! The conditioning half of double sampling. A first sample that misses
a member of the class supplies a pointwise lower bound for the ghost sample.
No choice of a witness is included in the algorithm. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section
open scoped Classical

variable {A Ω J : Type*} [Fintype A] [MeasurableSpace Ω]

def sampleLaw (μ : Measure Ω) : Measure (A → Ω) := Measure.pi fun _ => μ

instance (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sampleLaw (A := A) μ) := by
  unfold sampleLaw
  infer_instance

private def flatPairs : (A → Ω × Ω) ≃ᵐ (A × Bool → Ω) where
  toFun := indexedPair
  invFun := fun x i => (x (i, false), x (i, true))
  left_inv := by intro x; funext i; simp [indexedPair]
  right_inv := by
    intro x
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> simp [indexedPair]
  measurable_toFun := by
    apply measurable_pi_lambda
    rintro ⟨i,b⟩
    cases b
    · simpa [indexedPair] using (measurable_pi_apply i).fst
    · simpa [indexedPair] using (measurable_pi_apply i).snd
  measurable_invFun := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (i, false)).prodMk (measurable_pi_apply (i, true))

def zipSamples (p : (A → Ω) × (A → Ω)) : A → Ω × Ω := fun i => (p.1 i, p.2 i)

omit [Fintype A] in
theorem measurable_zipSamples : Measurable (@zipSamples A Ω) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

/-- Grouping independent points into pairs gives the same law as taking
two independent sample vectors and zipping them together. -/
theorem zipSamples_law (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (@zipSamples A Ω) ((sampleLaw μ).prod (sampleLaw μ)) (pairLaw μ) := by
  refine ⟨measurable_zipSamples, ?_⟩
  apply (flatPairs (A := A) (Ω := Ω)).measurableEmbedding.map_injective
  rw [Measure.map_map flatPairs.measurable measurable_zipSamples]
  trans Measure.pi (fun _ : A × Bool => μ)
  · symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (flatPairs.measurable.comp measurable_zipSamples)
      (MeasurableSet.pi countable_univ fun i _ => hs i)]
    have eq : (flatPairs ∘ zipSamples) ⁻¹' univ.pi s =
        (univ.pi (fun i => s (i, false))) ×ˢ (univ.pi (fun i => s (i, true))) := by
      ext p
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro h
        exact ⟨fun i => h (i, false), fun i => h (i, true)⟩
      · rintro ⟨h₁,h₂⟩ ⟨a, b⟩
        cases b <;> solve | exact h₁ a | exact h₂ a
    rw [eq, Measure.prod_prod]
    simp only [sampleLaw, Measure.pi_pi]
    rw [Fintype.prod_prod_type_right, Fintype.prod_bool]
    ac_rfl
  · apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply flatPairs.measurable (MeasurableSet.pi countable_univ fun i _ => hs i)]
    have eq : flatPairs ⁻¹' univ.pi s = univ.pi (fun i => s (i, false) ×ˢ s (i, true)) := by
      ext p
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · exact fun h i => ⟨h (i, false), h (i, true)⟩
      · rintro h ⟨a,b⟩
        cases b <;> solve | exact (h a).1 | exact (h a).2
    rw [eq]
    simp only [pairLaw, Measure.pi_pi, Measure.prod_prod, Fintype.prod_prod_type,
      Fintype.prod_bool]
    simp [mul_comm]

def missesFamily (family : J → Set Ω) : Set (A → Ω) :=
  {sample | ∃ j, ∀ i, sample i ∉ family j}

def enoughHits (s : Set Ω) (r : ℕ) : Set (A → Ω) :=
  {sample | r ≤ (Finset.univ.filter fun i => sample i ∈ s).card}

theorem measurableSet_missesFamily [Countable J] {family : J → Set Ω}
    (sets : ∀ j, MeasurableSet (family j)) : MeasurableSet (missesFamily (A := A) family) := by
  have repr : missesFamily (A := A) family =
      ⋃ j, ⋂ i, (fun sample : A → Ω => sample i) ⁻¹' (family j)ᶜ := by
    ext sample
    simp [missesFamily]
  rw [repr]
  exact .iUnion fun j => .iInter fun i => measurable_pi_apply i (sets j).compl

/-- Given a uniform lower bound for ghost hits on each fixed witness set,
Fubini turns the ghost-event estimate into an ordinary missed-set estimate. -/
theorem ghostEvent_lower [Countable J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {family : J → Set Ω} (sets : ∀ j, MeasurableSet (family j)) (r : ℕ) {p : ℝ≥0∞}
    (ghostHits : ∀ j, p ≤ sampleLaw (A := A) μ (enoughHits (family j) r)) :
    p * sampleLaw (A := A) μ (missesFamily family) ≤ pairLaw μ (ghostEvent (A := A) family r) := by
  let paired := ghostEvent (A := A) family r
  have pairedMeasurable := measurableSet_ghostEvent (A := A) sets r
  rw [← (zipSamples_law (A := A) μ).measure_preimage pairedMeasurable.nullMeasurableSet,
    Measure.prod_apply (measurable_zipSamples pairedMeasurable),
    ← lintegral_indicator_const (measurableSet_missesFamily (A := A) sets)]
  apply lintegral_mono
  intro sample
  by_cases has : sample ∈ missesFamily family
  · obtain ⟨j, misses⟩ := has
    rw [Set.indicator_of_mem (show sample ∈ missesFamily family from ⟨j, misses⟩)]
    exact (ghostHits j).trans (measure_mono fun ghost hits =>
      show zipSamples (sample, ghost) ∈ paired from ⟨j, misses, hits⟩)
  · simp [Set.indicator_of_notMem has]

end
end Cake.Cubic
