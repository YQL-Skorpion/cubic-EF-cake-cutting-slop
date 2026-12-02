import Cake.Cubic.PairedSwaps

/-! The finite-trace half of the double-sampling bound. The witness set is
allowed to depend on the entire combined sample. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section
open scoped Classical

variable {A Ω J : Type*} [Fintype A] [MeasurableSpace Ω]

def pairLaw (μ : Measure Ω) : Measure (A → Ω × Ω) := Measure.pi fun _ => μ.prod μ

instance (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pairLaw (A := A) μ) := by
  unfold pairLaw
  infer_instance

instance : IsProbabilityMeasure (orientationLaw (A := A)) := by
  unfold orientationLaw
  infer_instance

def indexedPair (pairs : A → Ω × Ω) (p : A × Bool) : Ω :=
  if p.2 then (pairs p.1).2 else (pairs p.1).1

def sampleTrace (s : Set Ω) (sample : A × Bool → Ω) : Finset (A × Bool) :=
  Finset.univ.filter fun p => sample p ∈ s

def familyTraces (family : J → Set Ω) (sample : A × Bool → Ω) :
    Finset (Finset (A × Bool)) := Finset.univ.filter fun t => ∃ j, sampleTrace (family j) sample = t

def ghostEvent (family : J → Set Ω) (r : ℕ) : Set (A → Ω × Ω) :=
  {pairs | ∃ j, (∀ i, (pairs i).1 ∉ family j) ∧
    r ≤ (Finset.univ.filter fun i => (pairs i).2 ∈ family j).card}

theorem measurableSet_ghostEvent [Countable J] {family : J → Set Ω}
    (sets : ∀ j, MeasurableSet (family j)) (r : ℕ) :
    MeasurableSet (ghostEvent (A := A) family r) := by
  let witness (j : J) (s : {s : Finset A // r ≤ s.card}) : Set (A → Ω × Ω) :=
    (⋂ i, (fun pairs : A → Ω × Ω => (pairs i).1) ⁻¹' (family j)ᶜ) ∩
    (⋂ i : ↥s.val, (fun pairs : A → Ω × Ω => (pairs i).2) ⁻¹' family j)
  have repr : ghostEvent (A := A) family r = ⋃ j, ⋃ s, witness j s := by
    ext pairs
    simp only [ghostEvent, mem_setOf_eq, mem_iUnion, witness, mem_inter_iff,
      mem_iInter, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨j, misses, enough⟩
      exact ⟨j, ⟨_, enough⟩, misses, fun i => (Finset.mem_filter.mp i.property).2⟩
    · rintro ⟨j, s, misses, hits⟩
      exact ⟨j, misses, s.property.trans (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hits ⟨i, hi⟩⟩)⟩
  rw [repr]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun s =>
    (MeasurableSet.iInter fun i => (measurable_pi_apply i).fst (sets j).compl).inter
      (MeasurableSet.iInter fun i : ↥s.val => (measurable_pi_apply (i : A)).snd (sets j))

omit [MeasurableSpace Ω] in
private theorem trace_of_ghostEvent {family : J → Set Ω} {r : ℕ} (pairs : A → Ω × Ω)
    (orientation : A → Bool) (accepted : flipPairs orientation pairs ∈ ghostEvent family r) :
    ∃ t ∈ familyTraces family (indexedPair pairs), r ≤ t.card ∧ orientation ∈ entirelySecond t := by
  obtain ⟨j, misses, enough⟩ := accepted
  let trace := sampleTrace (family j) (indexedPair pairs)
  refine ⟨trace, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩, enough.trans ?_, ?_⟩
  · apply Finset.card_le_card_of_injOn (fun i => (i, orientation i))
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change indexedPair pairs (i, orientation i) ∈ family j
      cases ho : orientation i <;> simpa [flipPairs, indexedPair, ho] using h
    · intro i _ i' _ eq
      exact congrArg Prod.fst eq
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases p with ⟨i, b⟩
    have no := misses i
    cases ho : orientation i <;> cases b <;> simp_all [flipPairs, indexedPair]

/-- When every combined sample has at most `growth` traces, the probability
of a witness missing all first points and hitting at least `r` second
points is at most `growth * 2⁻ʳ`. -/
theorem pairLaw_ghostEvent_le [Countable J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {family : J → Set Ω} (sets : ∀ j, MeasurableSet (family j)) (r growth : ℕ)
    (traceBound : ∀ points, (familyTraces (A := A) family points).card ≤ growth) :
    pairLaw μ (ghostEvent (A := A) family r) ≤ (growth : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by
  let event := ghostEvent (A := A) family r
  let joint := {p : (A → Bool) × (A → Ω × Ω) | flipPairs p.1 p.2 ∈ event}
  have evt : MeasurableSet event := measurableSet_ghostEvent sets r
  have jointMeasurable : MeasurableSet joint := by
    apply MeasurableSet.preimage evt
    exact measurable_from_prod_countable_right fun o => (measurePreserving_flipPairs μ o).measurable
  have average : (orientationLaw (A := A)).prod (pairLaw μ) joint = pairLaw μ event := by
    rw [Measure.prod_apply jointMeasurable]
    have fixed (o : A → Bool) : pairLaw μ (Prod.mk o ⁻¹' joint) = pairLaw μ event :=
      (measurePreserving_flipPairs μ o).measure_preimage evt.nullMeasurableSet
    simp only [fixed, lintegral_const, measure_univ, mul_one]
  rw [← average, Measure.prod_apply_symm jointMeasurable]
  calc
    (∫⁻ pairs, orientationLaw ((fun o => (o, pairs)) ⁻¹' joint) ∂pairLaw μ) ≤
        ∫⁻ _ : A → Ω × Ω, (growth : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r ∂pairLaw μ := by
      apply lintegral_mono
      intro pairs
      refine ((measure_mono (fun o ho => trace_of_ghostEvent pairs o ho)).trans
        (orientationLaw_some_large_trace_le (familyTraces family (indexedPair pairs)) r)).trans ?_
      exact mul_le_mul_left (by exact_mod_cast traceBound (indexedPair pairs)) _
    _ = (growth : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by simp

end
end Cake.Cubic
