import Cake.Cubic.ConcentrationTails
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-! Independent uniform bin assignments of recorded fragment masses, and a
simultaneous estimate for the balance test and the unobserved bad mass test. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] {k : ℕ}

/-- Each fragment independently draws a uniform bin label. -/
noncomputable def binAssignmentLaw (I : Type*) [Fintype I] (k : ℕ) : Measure (I → Fin k) :=
  Measure.pi (fun _ : I => uniformOn (Set.univ : Set (Fin k)))

instance [NeZero k] : IsProbabilityMeasure (binAssignmentLaw I k) := by
  unfold binAssignmentLaw
  infer_instance

noncomputable def binContribution (mass : I → ℝ) (j : Fin k) (i : I) (labels : I → Fin k) : ℝ :=
  if labels i = j then mass i else 0

noncomputable def binLoad (mass : I → ℝ) (j : Fin k) (labels : I → Fin k) : ℝ :=
  ∑ i, binContribution mass j i labels

omit [Fintype I] in
theorem binContribution_measurable (mass : I → ℝ) (j : Fin k) (i : I) :
    Measurable (binContribution mass j i) := by
  classical
  change Measurable ((fun x : Fin k => if x = j then mass i else 0) ∘ fun a : I → Fin k => a i)
  exact (measurable_of_finite _).comp (measurable_pi_apply i)

theorem binContribution_indep [NeZero k] (mass : I → ℝ) (j : Fin k) :
    iIndepFun (binContribution mass j) (binAssignmentLaw I k) := by
  unfold binContribution binAssignmentLaw
  exact iIndepFun_pi (X := fun (i : I) (x : Fin k) => if x = j then mass i else 0)
    (fun _ => (measurable_of_finite _).aemeasurable)

/-- A single fragment contributes its recorded value with probability `1/k`. -/
theorem binContribution_integral [NeZero k] (mass : I → ℝ) (j : Fin k) (i : I) :
    ∫ a, binContribution mass j i a ∂(binAssignmentLaw I k) = mass i / (k : ℝ) := by
  classical
  let f (x : Fin k) : ℝ := if x = j then mass i else 0
  have meas : Measurable f := measurable_of_finite _
  change ∫ a : I → Fin k, f (a i) ∂(Measure.pi fun _ : I => uniformOn Set.univ) = _
  rw [integral_comp_eval (μ := fun _ : I => uniformOn (Set.univ : Set (Fin k))) (i := i)
    meas.aestronglyMeasurable]
  have hf : f = Set.indicator {j} (fun _ => mass i) := by ext a; simp [f, Set.indicator]
  rw [hf, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  have uniform (j : Fin k) : (uniformOn (Set.univ : Set (Fin k))).real {j} = 1 / (k : ℝ) := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div]
    simp
  rw [uniform]
  ring

theorem binLoad_mean [NeZero k] (mass : I → ℝ) (j : Fin k) :
    (∑ i, ∫ a, binContribution mass j i a ∂(binAssignmentLaw I k)) = (∑ i, mass i) / (k : ℝ) := by
  simp only [binContribution_integral, Finset.sum_div]

/-- The implemented balance tests and the auxiliary bad-mass test both pass
with the required probability under the concrete uniform product law. -/
theorem bin_assignment_failure_le [NeZero k] {q : ℝ} (hq : 0 < q) (mass bad : I → ℝ)
    (mass_bounds : ∀ i, mass i ∈ Icc 0 (4 / (3 * q)))
    (bad_bounds : ∀ i, bad i ∈ Icc 0 (4 / (3 * q)))
    (total_mass : ∑ i, mass i = 1) (total_bad : ∑ i, bad i ≤ 1 / 400) :
    (binAssignmentLaw I k).real {labels | ∃ j : Fin k,
      binLoad mass j labels < (1 - 1 / 32) / (k : ℝ) ∨
      (1 + 1 / 32) / (k : ℝ) < binLoad mass j labels ∨
      1 / (100 * (k : ℝ)) < binLoad bad j labels} ≤
      3 * (k : ℝ) * Real.exp (-(3 * q) / (32768 * (k : ℝ))) := by
  classical
  let μ := binAssignmentLaw I k
  let b : ℝ := 4 / (3 * q)
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let bound := Real.exp (-(3 * q) / (32768 * (k : ℝ)))
  let low (j : Fin k) := {labels | binLoad mass j labels ≤ (1 - 1 / 32) / (k : ℝ)}
  let high (j : Fin k) := {labels | (1 + 1 / 32) / (k : ℝ) ≤ binLoad mass j labels}
  let dirty (j : Fin k) := {labels | 1 / (100 * (k : ℝ)) ≤ binLoad bad j labels}
  have bw (w : I → ℝ) (hw : ∀ i, w i ∈ Icc 0 b) (j : Fin k) (i : I) :
      ∀ᵐ labels ∂μ, binContribution w j i labels ∈ Icc 0 b := by
    apply Filter.Eventually.of_forall
    intro a
    by_cases hj : a i = j
    · simpa [binContribution, hj] using hw i
    · simp [binContribution, hj, hb.le]
  have mass_tail (j : Fin k) : μ.real (high j) ≤ bound ∧ μ.real (low j) ≤ bound := by
    have tail := measure_sum_relative_le_exp (binContribution_indep mass j)
      (binContribution_measurable mass j) Finset.univ hb (fun i _ => bw mass mass_bounds j i)
      (d := 1 / 32) (by positivity) (by norm_num)
    simp only [binLoad_mean, total_mass] at tail
    have expo : -((1 / 32 : ℝ) ^ 2 / 8) * ((1 / (k : ℝ)) / b) =
        -(3 * q) / (32768 * (k : ℝ)) := by
      dsimp [b]; field_simp; ring
    have eq_high : (1 + (1 / 32 : ℝ)) * (1 / (k : ℝ)) = (1 + 1 / 32) / (k : ℝ) := by ring
    have eq_low : (1 - (1 / 32 : ℝ)) * (1 / (k : ℝ)) = (1 - 1 / 32) / (k : ℝ) := by ring
    simpa only [expo, eq_high, eq_low, high, low, bound, binLoad, Finset.sum_apply] using tail
  have dirty_tail (j : Fin k) : μ.real (dirty j) ≤ bound := by
    have cap : 4 * (∑ i, ∫ a, binContribution bad j i a ∂(binAssignmentLaw I k)) ≤
        1 / (100 * (k : ℝ)) := by
      rw [binLoad_mean]
      calc
        _ = (4 * ∑ i, bad i) / (k : ℝ) := by ring
        _ ≤ (1 / 100) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hk.le
        _ = _ := by ring
    have tail := measure_sum_large_le_exp (binContribution_indep bad j)
      (binContribution_measurable bad j) Finset.univ hb (fun i _ => bw bad bad_bounds j i)
      (1 / (100 * (k : ℝ))) cap
    refine (show μ.real (dirty j) ≤ Real.exp (-(1 / (100 * (k : ℝ))) / (2 * b)) by
      simpa [μ, dirty, binLoad, Finset.sum_apply] using tail).trans (Real.exp_le_exp.mpr ?_)
    dsimp [b]
    have eq : -(1 / (100 * (k : ℝ))) / (2 * (4 / (3 * q))) = -(3 * q) / (800 * (k : ℝ)) := by
      field_simp; ring
    change -(1 / (100 * (k : ℝ))) / (2 * (4 / (3 * q))) ≤ -(3 * q) / (32768 * (k : ℝ))
    rw [eq, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  let closedFailure := fun j : Fin k => high j ∪ low j ∪ dirty j
  have subset : {labels | ∃ j : Fin k,
      binLoad mass j labels < (1 - 1 / 32) / (k : ℝ) ∨
      (1 + 1 / 32) / (k : ℝ) < binLoad mass j labels ∨
      1 / (100 * (k : ℝ)) < binLoad bad j labels} ⊆ ⋃ j, closedFailure j := by
    rintro labels ⟨j, lo | hi | bd⟩
    · exact Set.mem_iUnion.mpr ⟨j, Or.inl (Or.inr lo.le)⟩
    · exact Set.mem_iUnion.mpr ⟨j, Or.inl (Or.inl hi.le)⟩
    · exact Set.mem_iUnion.mpr ⟨j, Or.inr bd.le⟩
  change μ.real _ ≤ 3 * (k : ℝ) * bound
  calc
    _ ≤ μ.real (⋃ j, closedFailure j) := measureReal_mono subset
    _ ≤ ∑ j, μ.real (closedFailure j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin k, (bound + bound + bound) := Finset.sum_le_sum fun j _ => by
      have hsub := measureReal_union_le (μ := μ) (high j ∪ low j) (dirty j)
      have hinner := measureReal_union_le (μ := μ) (high j) (low j)
      have ht := mass_tail j
      change μ.real ((high j ∪ low j) ∪ dirty j) ≤ _
      linarith [hsub, hinner, ht.1, ht.2, dirty_tail j]
    _ = _ := by simp; ring

/-- A single absolute quadratic choice of parent count ensures simultaneous
failure probability at most one percent. -/
theorem bin_assignment_failure_le_one_percent [NeZero k] {q : ℝ} (hq : 0 < q)
    (q_large : 655360 * (k : ℝ) ^ 2 ≤ q) (mass bad : I → ℝ)
    (mass_bounds : ∀ i, mass i ∈ Icc 0 (4 / (3 * q)))
    (bad_bounds : ∀ i, bad i ∈ Icc 0 (4 / (3 * q)))
    (total_mass : ∑ i, mass i = 1) (total_bad : ∑ i, bad i ≤ 1 / 400) :
    (binAssignmentLaw I k).real {labels | ∃ j : Fin k,
      binLoad mass j labels < (1 - 1 / 32) / (k : ℝ) ∨
      (1 + 1 / 32) / (k : ℝ) < binLoad mass j labels ∨
      1 / (100 * (k : ℝ)) < binLoad bad j labels} ≤ 1 / 100 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk0 : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
  refine (bin_assignment_failure_le hq mass bad mass_bounds bad_bounds total_mass total_bad).trans ?_
  have hq' : 60 * (k : ℝ) ≤ (3 * q) / (32768 * (k : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hsq : 300 * (k : ℝ) ≤ (1 + 30 * (k : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hk0.le]
  have hs : 300 * (k : ℝ) ≤ Real.exp (60 * (k : ℝ)) := by
    calc
      _ ≤ (1 + 30 * (k : ℝ)) ^ 2 := hsq
      _ ≤ Real.exp (30 * (k : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp (30 * (k : ℝ))
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ 3 * (k : ℝ) * Real.exp (-(60 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (by positivity)
    _ = (3 * (k : ℝ)) / Real.exp (60 * (k : ℝ)) := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ 1 / 100 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

end Cake.Cubic
