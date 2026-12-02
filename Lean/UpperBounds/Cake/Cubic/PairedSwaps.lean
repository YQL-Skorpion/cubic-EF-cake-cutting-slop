import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.UniformOn

/-! The random-swap step of the two-sample argument. Given the two sampled
points at every position, the only remaining randomness here is a fair bit
per pair, indicating which point belongs to the second sample. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def fairBit : Measure Bool := ProbabilityTheory.uniformOn univ

instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

theorem fairBit_singleton (b : Bool) : fairBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  classical
  rw [fairBit, ← Finset.coe_univ, ← Finset.coe_singleton, ProbabilityTheory.uniformOn_apply_finset]
  simp

variable {A : Type*} [Fintype A]

def orientationLaw : Measure (A → Bool) := Measure.pi fun _ => fairBit

/-- A point `(i,b)` of a combined sample lands in the second sample when
the orientation of its pair equals `b`. -/
def entirelySecond (trace : Finset (A × Bool)) : Set (A → Bool) :=
  {orientation | ∀ p ∈ trace, orientation p.1 = p.2}

theorem orientationLaw_entirelySecond_le (trace : Finset (A × Bool)) :
    orientationLaw (entirelySecond trace) ≤ (2⁻¹ : ℝ≥0∞) ^ trace.card := by
  classical
  by_cases possible : (entirelySecond trace).Nonempty
  · obtain ⟨witness, hw⟩ := possible
    let constrained := trace.image Prod.fst
    have unique : ∀ a ∈ trace, ∀ b ∈ trace, a.1 = b.1 → a = b := by
      intro a ha b hb same
      exact Prod.ext same (by rw [← hw a ha, ← hw b hb, same])
    have size : constrained.card = trace.card := Finset.card_image_of_injOn unique
    have incl : (entirelySecond trace) ⊆ (constrained : Set A).pi (fun i => {witness i}) := by
      intro orientation hor i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact Set.mem_singleton_iff.mpr ((hor p hp).trans (hw p hp).symm)
    refine (measure_mono incl).trans_eq ?_
    rw [orientationLaw, Measure.pi_pi_finset, ← size]
    simp [fairBit_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp possible, measure_empty]
    exact zero_le

/-- A union bound over the finite family of traces of the combined sample. -/
theorem orientationLaw_some_large_trace_le (traces : Finset (Finset (A × Bool))) (r : ℕ) :
    orientationLaw {orientation | ∃ trace ∈ traces, r ≤ trace.card ∧ orientation ∈ entirelySecond trace} ≤
      (traces.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by
  classical
  let large := traces.filter fun trace => r ≤ trace.card
  have repr : {orientation | ∃ trace ∈ traces, r ≤ trace.card ∧ orientation ∈ entirelySecond trace} =
      ⋃ trace ∈ large, entirelySecond trace := by
    ext orientation
    simp [large]; tauto
  rw [repr]
  calc
    orientationLaw (⋃ trace ∈ large, entirelySecond trace) ≤
        ∑ trace ∈ large, orientationLaw (entirelySecond trace) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _trace ∈ large, (2⁻¹ : ℝ≥0∞) ^ r := by
      apply Finset.sum_le_sum
      intro trace ht
      exact (orientationLaw_entirelySecond_le trace).trans
        (pow_le_pow_of_le_one zero_le (by simp) (Finset.mem_filter.mp ht).2)
    _ ≤ (traces.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast Finset.card_filter_le ..) _

/-- Reassign the members of each sampled pair according to its orientation. -/
def flipPairs {Ω : Type*} (orientation : A → Bool) (pairs : A → Ω × Ω) : A → Ω × Ω :=
  fun i => if orientation i then pairs i else Prod.swap (pairs i)

theorem measurePreserving_flipPairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (orientation : A → Bool) :
    MeasurePreserving (flipPairs orientation) (Measure.pi fun _ => μ.prod μ)
      (Measure.pi fun _ => μ.prod μ) := by
  refine measurePreserving_pi (fun _ : A => μ.prod μ) (fun _ => μ.prod μ)
    (f := fun i p => if orientation i then p else Prod.swap p) ?_
  intro i
  cases on : orientation i
  · simpa [on] using (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  · exact MeasurePreserving.id (μ.prod μ)

end
end Cake.Cubic
