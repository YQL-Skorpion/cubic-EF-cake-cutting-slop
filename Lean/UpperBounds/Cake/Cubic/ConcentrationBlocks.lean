import Cake.Cubic.ConcentrationTags
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The uniformly selected cyclic blocks in the cubic drain. Their mean
counts each stock group exactly once per offset. The scalar weights can be
any observer's masses, or the total uncertified mass in the owner's row. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

private theorem uniform_singleton_real {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (j : J) :
    (uniformOn (Set.univ : Set J)).real {j} = 1 / (Fintype.card J : ℝ) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
  simp

/-- The exact expectation of a function of one uniform finite label. -/
theorem integral_uniform_fintype {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (f : J → ℝ) :
    ∫ j, f j ∂uniformOn Set.univ = (∑ j, f j) / (Fintype.card J : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [uniform_singleton_real, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The mass of `width` consecutive groups starting at `start`, in the cyclic
order. When `width ≤ m`, all these groups are distinct. -/
noncomputable def cyclicBlockMass {m : ℕ} [NeZero m] (width : ℕ)
    (mass : Fin m → ℝ) (start : Fin m) : ℝ :=
  ∑ t ∈ Finset.range width, mass (start + Fin.ofNat m t)

theorem cyclicBlockMass_bounds {m : ℕ} [NeZero m] (width : ℕ) (mass : Fin m → ℝ)
    {b : ℝ} (bounds : ∀ i, mass i ∈ Icc 0 b) (start : Fin m) :
    cyclicBlockMass width mass start ∈ Icc 0 (width * b) := by
  refine ⟨Finset.sum_nonneg fun i _ => (bounds (start + Fin.ofNat m i)).1, ?_⟩
  exact (Finset.sum_le_sum (s := Finset.range width)
    (fun i _ => (bounds (start + Fin.ofNat m i)).2)).trans_eq (by simp)

/-- Uniform starts give mean `(width / m) * totalMass` exactly. -/
theorem cyclicBlockMass_mean {m : ℕ} [NeZero m] (width : ℕ) (mass : Fin m → ℝ) :
    ∫ start, cyclicBlockMass width mass start ∂uniformOn Set.univ =
      (width / (m : ℝ)) * ∑ i, mass i := by
  rw [integral_uniform_fintype, Fintype.card_fin]
  unfold cyclicBlockMass
  rw [Finset.sum_comm]
  have eq (t : ℕ) : (∑ i : Fin m, mass (i + Fin.ofNat m t)) = ∑ i, mass i :=
    Equiv.sum_comp (Equiv.addRight (Fin.ofNat m t)) mass
  simp only [eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

section

variable {I : Type*} [Fintype I] (m : I → ℕ) [∀ i, NeZero (m i)] (r : ℕ)

abbrev BlockStarts := (j : I × Fin r) → Fin (m j.1)

/-- A candidate start is chosen independently for each owner and trial. -/
noncomputable def candidateStartLaw : Measure (BlockStarts m r) :=
  Measure.pi (fun j : I × Fin r => uniformOn (Set.univ : Set (Fin (m j.1))))

instance : IsProbabilityMeasure (candidateStartLaw m r) := by
  unfold candidateStartLaw
  infer_instance

/-- The candidate-start law is induced by fresh continuous tape coordinates,
even when the stock sizes differ among owners. -/
theorem candidateStartLaw_from_uniform :
    (Measure.pi (fun _ : I × Fin r => uniformUnit)).map
      (fun a (j : I × Fin r) => uniformTag (m j.1) (a j)) = candidateStartLaw m r :=
  uniformTag_dependent_product_law (fun j : I × Fin r => m j.1)

noncomputable def blockContribution (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ)
    (j : I × Fin r) (start : BlockStarts m r) : ℝ :=
  cyclicBlockMass width (mass j.1) (start j)

omit [Fintype I] in
theorem blockContribution_measurable (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ)
    (j : I × Fin r) : Measurable (blockContribution m r width mass j) :=
  (measurable_of_finite _).comp (measurable_pi_apply j)

theorem blockContribution_independent (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ) :
    iIndepFun (blockContribution m r width mass) (candidateStartLaw m r) := by
  unfold blockContribution candidateStartLaw
  exact iIndepFun_pi (X := fun (j : I × Fin r) (t : Fin (m j.1)) => cyclicBlockMass width (mass j.1) t)
    (fun _ => (measurable_of_finite _).aemeasurable)

theorem blockContribution_mean (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ) (j : I × Fin r) :
    ∫ σ, blockContribution m r width mass j σ ∂candidateStartLaw m r =
      (width / (m j.1 : ℝ)) * ∑ i, mass j.1 i := by
  unfold blockContribution candidateStartLaw
  rw [integral_comp_eval (μ := fun j : I × Fin r => uniformOn (Set.univ : Set (Fin (m j.1))))
    (i := j) (f := cyclicBlockMass width (mass j.1)) (measurable_of_finite _).aestronglyMeasurable]
  exact cyclicBlockMass_mean width (mass j.1)

theorem blockContribution_total_mean (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ) :
    (∑ j, ∫ σ, blockContribution m r width mass j σ ∂candidateStartLaw m r) =
      (r : ℝ) * ∑ h, (width / (m h : ℝ)) * ∑ i, mass h i := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = ∑ _j : Fin r, ((width / (m h : ℝ)) * ∑ i, mass h i) :=
      Finset.sum_congr rfl (fun j _ => blockContribution_mean m r width mass (h, j))
    _ = _ := by simp

/-- Stock disjointness supplies the total observer mass bound. A common
lower bound on stock counts then bounds the expected sum of block masses. -/
theorem blockContribution_mean_le (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ)
    (nonneg : ∀ h i, 0 ≤ mass h i) {M budget : ℝ} (hM : 0 < M)
    (counts : ∀ h, M ≤ (m h : ℝ)) (total : (∑ h, ∑ i, mass h i) ≤ budget) :
    (∑ j, ∫ σ, blockContribution m r width mass j σ ∂candidateStartLaw m r) ≤
      (r : ℝ) * (width / M) * budget := by
  rw [blockContribution_total_mean]
  have per_owner (h : I) : (width / (m h : ℝ)) * ∑ i, mass h i ≤
      (width / M) * ∑ i, mass h i :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg width) hM (counts h))
      (Finset.sum_nonneg fun i _ => nonneg h i)
  calc
    _ ≤ (r : ℝ) * ∑ h, (width / M) * ∑ i, mass h i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => per_owner h) (Nat.cast_nonneg r)
    _ = (r : ℝ) * (width / M) * ∑ h, ∑ i, mass h i := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left total
      (mul_nonneg (Nat.cast_nonneg r) (div_nonneg (Nat.cast_nonneg width) hM.le))

/-- Concentration of the summed candidate-block masses. This also bounds
the mass of their physical union, which is at most the summed mass. -/
theorem reserve_mass_failure_le (width : ℕ) (mass : (i : I) → Fin (m i) → ℝ) {b : ℝ}
    (hb : 0 < b) (bounds : ∀ h start, cyclicBlockMass width (mass h) start ∈ Icc 0 b)
    (cut : ℝ) (cut_large : 4 * (r * ∑ h, (width / (m h : ℝ)) * ∑ i, mass h i) ≤ cut) :
    (candidateStartLaw m r).real {σ | cut ≤ ∑ j, blockContribution m r width mass j σ} ≤
      Real.exp (-cut / (2 * b)) := by
  have cap : 4 * (∑ j, ∫ σ, blockContribution m r width mass j σ ∂candidateStartLaw m r) ≤ cut := by
    rw [blockContribution_total_mean]
    exact cut_large
  have htail := measure_sum_large_le_exp (blockContribution_independent m r width mass)
    (blockContribution_measurable m r width mass) Finset.univ hb
    (fun j _ => Filter.Eventually.of_forall fun σ => bounds j.1 (σ j)) cut cap
  simpa only [Finset.sum_apply] using htail

end

end Cake.Cubic
