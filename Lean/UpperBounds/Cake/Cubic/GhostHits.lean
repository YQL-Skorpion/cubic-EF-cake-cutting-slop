import Cake.Cubic.ConcentrationTails
import Cake.Cubic.GhostLower
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

/-! Ghost samples hit a fixed large set often enough. Combined with the
paired-swap theorem this gives a uniform missed-set bound from trace counts. -/

namespace Cake.Cubic

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section
open scoped Classical

variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A]

theorem sampleLaw_enoughHits_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (r : ℕ)
    (cutoff : (r : ℝ) ≤ (Fintype.card A : ℝ) * μ.real s / 2)
    (meanLower : 32 ≤ (Fintype.card A : ℝ) * μ.real s) :
    (2⁻¹ : ℝ≥0∞) ≤ sampleLaw (A := A) μ (enoughHits s r) := by
  let X (i : A) (sample : A → Ω) := s.indicator (fun _ => (1 : ℝ)) (sample i)
  let law : Measure (A → Ω) := sampleLaw μ
  let E := (Fintype.card A : ℝ) * μ.real s
  have hX (i : A) : Measurable (X i) :=
    (measurable_const.indicator hs).comp (measurable_pi_apply i)
  have indep : iIndepFun X law := by
    unfold X law sampleLaw
    exact iIndepFun_pi (X := fun (_ : A) => s.indicator (fun _ => (1 : ℝ)))
      (fun _ => (measurable_const.indicator hs).aemeasurable)
  have bounds (i : A) (_ : i ∈ (Finset.univ : Finset A)) :
      ∀ᵐ sample ∂law, X i sample ∈ Icc 0 1 :=
    Filter.Eventually.of_forall fun sample => by
      by_cases member : sample i ∈ s <;> simp [X, member]
  have coord (i : A) : ∫ sample, X i sample ∂law = μ.real s := by
    unfold law sampleLaw X
    rw [integral_comp_eval (μ := fun _ : A => μ) (i := i)
      (measurable_const.indicator hs).aestronglyMeasurable]
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  have mean : (∑ i : A, ∫ sample, X i sample ∂law) = E := by
    simp [coord, E, nsmul_eq_mul]
  have count (sample : A → Ω) : (∑ i : A, X i) sample =
      ((Finset.univ.filter fun i => sample i ∈ s).card : ℝ) := by
    simp [X, Finset.sum_apply, indicator, Finset.sum_boole]
  have lower := (measure_sum_relative_le_exp indep hX Finset.univ zero_lt_one bounds
    (d := 1 / 2) (by norm_num) (by norm_num)).2
  rw [mean] at lower
  have small : Real.exp (-((1 / 2 : ℝ) ^ 2 / 8) * (E / 1)) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by dsimp [E]; nlinarith)
      _ ≤ _ := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
  have measurableEnough : MeasurableSet (enoughHits (A := A) s r) := by
    have eq : enoughHits (A := A) s r = {sample | (r : ℝ) ≤ (∑ i : A, X i) sample} := by
      ext sample
      simp [enoughHits, count]
    rw [eq]
    refine measurableSet_le measurable_const ?_
    have same : (∑ i : A, X i) = (fun sample => ∑ i : A, X i sample) :=
      funext fun sample => Finset.sum_apply sample Finset.univ X
    rw [same]
    exact Finset.measurable_sum Finset.univ fun i _ => hX i
  have missed : (enoughHits (A := A) s r)ᶜ ⊆ {sample | (∑ i : A, X i) sample ≤ (1 - 1 / 2) * E} := by
    intro sample miss
    simp only [mem_compl_iff, enoughHits, mem_setOf_eq, not_le] at miss
    rw [mem_setOf_eq, count]
    have casted : ((Finset.univ.filter fun i => sample i ∈ s).card : ℝ) ≤ r := by exact_mod_cast miss.le
    exact casted.trans ((show (r : ℝ) ≤ E / 2 from cutoff).trans_eq (by ring))
  have fail := (measureReal_mono (μ := law) missed).trans (lower.trans small)
  rw [measureReal_compl measurableEnough, probReal_univ] at fail
  have success : 1 / 2 ≤ law.real (enoughHits (A := A) s r) := by linarith only [fail]
  have casted := ENNReal.ofReal_le_ofReal success
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div] at casted
  exact casted

/-- A countable family with a uniform trace bound and a lower bound on the
mass of each member is hit by a sample except with the double-sample bound. -/
theorem sampleLaw_missesFamily_le [Countable J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {family : J → Set Ω} (sets : ∀ j, MeasurableSet (family j)) (r growth : ℕ)
    (cutoff : ∀ j, (r : ℝ) ≤ (Fintype.card A : ℝ) * μ.real (family j) / 2)
    (meanLower : ∀ j, 32 ≤ (Fintype.card A : ℝ) * μ.real (family j))
    (traceBound : ∀ points, (familyTraces (A := A) family points).card ≤ growth) :
    sampleLaw (A := A) μ (missesFamily family) ≤
      2 * (growth : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r := by
  have lower := ghostEvent_lower μ sets r (fun j => sampleLaw_enoughHits_half μ (sets j) r
    (cutoff j) (meanLower j))
  have upper := pairLaw_ghostEvent_le (A := A) μ sets r growth traceBound
  have both := mul_le_mul_right (lower.trans upper) (2 : ℝ≥0∞)
  rwa [ENNReal.mul_inv_cancel_left (by norm_num) (by simp), ← mul_assoc] at both

end
end Cake.Cubic
