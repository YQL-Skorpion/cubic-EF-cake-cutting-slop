import Cake.Cubic.ConcentrationBlocks

/-! A training certificate bounds the total bad stock mass. A randomly
chosen cyclic block rarely contains too much of that mass. Independent
candidate blocks give a high fraction of good ones for each owner. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators

variable {m : ℕ} [NeZero m]

/-- The bad mass of a single block is at most `cut` except with probability
one percent, provided its mean is at most `cut / 100`. -/
theorem bad_cyclic_block_le {width : ℕ} (bad : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ bad i)
    {cut : ℝ} (hcut : 0 < cut)
    (mean_small : (width / (m : ℝ)) * ∑ i, bad i ≤ cut / 100) :
    (uniformOn (Set.univ : Set (Fin m))).real {start | cut < cyclicBlockMass width bad start} ≤
      1 / 100 := by
  let μ := uniformOn (Set.univ : Set (Fin m))
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := cyclicBlockMass width bad)
    (Filter.Eventually.of_forall fun start => Finset.sum_nonneg fun t _ => nonneg (start + Fin.ofNat m t))
    Integrable.of_finite cut
  have rate : μ.real {start | cut ≤ cyclicBlockMass width bad start} ≤ 1 / 100 := by
    have hmean := cyclicBlockMass_mean width bad
    change ∫ start, cyclicBlockMass width bad start ∂μ = _ at hmean
    rw [hmean] at hMarkov
    have he : (cut / 100 : ℝ) = cut * (1 / 100) := by ring
    exact (mul_le_mul_iff_right₀ hcut).mp ((hMarkov.trans mean_small).trans_eq he)
  have incl : {start | cut < cyclicBlockMass width bad start} ⊆
      {start | cut ≤ cyclicBlockMass width bad start} := by
    intro start hs
    exact (show cut < cyclicBlockMass width bad start from hs).le
  exact (measureReal_mono (μ := μ) incl).trans rate

/-- If an independent candidate is bad with probability at most one percent,
the probability that at least one quarter of the `r` candidates are bad is
at most `exp (-r/8)`. -/
theorem bad_cyclic_block_fraction_le (r : ℕ) {width : ℕ} (bad : Fin m → ℝ) {cut : ℝ}
    (one_block : (uniformOn (Set.univ : Set (Fin m))).real
      {start | cut < cyclicBlockMass width bad start} ≤ 1 / 100) :
    (binAssignmentLaw (Fin r) m).real {starts |
      (r : ℝ) / 4 ≤ ((Finset.univ.filter (fun j : Fin r => cut < cyclicBlockMass width bad (starts j))).card : ℝ)} ≤
      Real.exp (-(r : ℝ) / 8) := by
  classical
  let μ := binAssignmentLaw (Fin r) m
  let flag (start : Fin m) : ℝ := if cut < cyclicBlockMass width bad start then 1 else 0
  let score (j : Fin r) (starts : Fin r → Fin m) := flag (starts j)
  have ind : iIndepFun score μ := by
    exact iIndepFun_pi (X := fun _ : Fin r => flag) (fun _ => (measurable_of_finite _).aemeasurable)
  have meas (j : Fin r) : Measurable (score j) :=
    (measurable_of_finite flag).comp (measurable_pi_apply j)
  have cap (j : Fin r) : ∀ᵐ starts ∂μ, score j starts ∈ Icc (0 : ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro starts
    dsimp [score, flag]
    split <;> simp
  have μscore (j : Fin r) : ∫ starts, score j starts ∂μ ≤ 1 / 100 := by
    change ∫ starts : Fin r → Fin m, flag (starts j) ∂Measure.pi (fun _ : Fin r => uniformOn Set.univ) ≤ _
    rw [integral_comp_eval (μ := fun _ : Fin r => uniformOn (Set.univ : Set (Fin m))) (i := j)
      (measurable_of_finite flag).aestronglyMeasurable]
    let S := {start : Fin m | cut < cyclicBlockMass width bad start}
    have hf : flag = Set.indicator S (fun _ => 1) := by ext x; simp [flag, S, Set.indicator]
    rw [hf, integral_indicator_const _ S.toFinite.measurableSet, smul_eq_mul, mul_one]
    exact one_block
  have cap_sum : 4 * (∑ j : Fin r, ∫ starts, score j starts ∂μ) ≤ (r : ℝ) / 4 := by
    calc
      _ ≤ 4 * ∑ _ : Fin r, (1 / 100 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => μscore j) (by norm_num)
      _ = 4 * (r : ℝ) * (1 / 100) := by simp; ring
      _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have prob := measure_sum_large_le_exp ind meas Finset.univ zero_lt_one
    (fun j _ => cap j) ((r : ℝ) / 4) cap_sum
  have count (starts : Fin r → Fin m) : (∑ j : Fin r, score j starts) =
      ((Finset.univ.filter (fun j : Fin r => cut < cyclicBlockMass width bad (starts j))).card : ℝ) := by
    simp [score, flag]
  have exponent : -((r : ℝ) / 4) / (2 * 1) = -(r : ℝ) / 8 := by ring
  simpa only [Finset.sum_apply, count, exponent] using prob

end Cake.Cubic
