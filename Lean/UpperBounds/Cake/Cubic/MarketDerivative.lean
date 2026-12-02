import Cake.Cubic.MarketMinimum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiation of the price tariff along changes of the logarithmic
scale. Each fixed assignment contributes a smooth candidate to the market
potential, even when a price equals the tariff threshold. -/

namespace Cake.Cubic.Market
open scoped BigOperators Topology
open Set Filter

noncomputable section

private theorem hasDerivAt_large_tariff {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    HasDerivAt (fun q => q + a + a * Real.log (q / a)) (1 + a / p) p := by
  have hpdiv : p / a ≠ 0 := (div_pos hp ha).ne'
  have hdiv : HasDerivAt (fun q : ℝ => q / a) (1 / a) p :=
    (hasDerivAt_id p).div_const a
  have hlog := (Real.hasDerivAt_log hpdiv).comp p hdiv
  have h := ((hasDerivAt_id p).add_const a).add (hlog.const_mul a)
  refine h.congr_deriv ?_
  field_simp [ha.ne', hp.ne']

theorem hasDerivAt_tariff {a p : ℝ} (ha : 0 < a) :
    HasDerivAt (tariff a) (if p ≤ a then 2 else 1 + a / p) p := by
  have small (q : ℝ) : HasDerivAt (fun r : ℝ => 2 * r) 2 q := by
    simpa using (hasDerivAt_id q).const_mul 2
  rcases lt_trichotomy p a with h | heq | h
  · rw [if_pos h.le]
    apply (small p).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with q hq
    exact tariff_eq_twice_price (le_of_lt hq)
  · subst p
    rw [if_pos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
    apply HasDerivWithinAt.union
    · exact (small a).hasDerivWithinAt.congr_of_mem
        (fun _ h => tariff_eq_twice_price h) self_mem_Iic
    · have h := hasDerivAt_large_tariff ha ha
      rw [div_self ha.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
      exact h.hasDerivWithinAt.congr_of_mem (fun _ h => tariff_eq_large ha h) self_mem_Ici
  · rw [if_neg (not_le_of_gt h)]
    apply (hasDerivAt_large_tariff ha (ha.trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with q hq
    exact tariff_eq_large ha (le_of_lt hq)

theorem hasDerivAt_tariff_along {a c β d : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => tariff a (Real.exp (β + t * d) * c))
      (charge a (Real.exp β * c) * d) 0 := by
  let p := Real.exp β * c
  have hline : HasDerivAt (fun t : ℝ => β + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add β
  have hprice : HasDerivAt (fun t : ℝ => Real.exp (β + t * d) * c) (p * d) 0 := by
    simpa [p, mul_assoc, mul_comm, mul_left_comm] using hline.exp.mul_const c
  have hbase : Real.exp (β + (0 : ℝ) * d) * c = p := by simp [p]
  have h := (hasDerivAt_tariff ha (p := Real.exp (β + (0 : ℝ) * d) * c)).comp 0 hprice
  rw [hbase] at h
  change HasDerivAt _ (charge a p * d) 0
  change HasDerivAt _ ((if p ≤ a then 2 else 1 + a / p) * (p * d)) 0 at h
  refine h.congr_deriv ?_
  unfold charge
  by_cases hpa : p ≤ a
  · simp only [min_eq_left hpa, if_pos hpa]
    ring
  · have hp : 0 < p := ha.trans (lt_of_not_ge hpa)
    simp only [min_eq_right (le_of_not_ge hpa), if_neg hpa]
    field_simp [hp.ne']

theorem hasDerivAt_tariff_along_of_nonneg {a c β d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    HasDerivAt (fun t : ℝ => tariff a (Real.exp (β + t * d) * c))
      (charge a (Real.exp β * c) * d) 0 := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have heq (t : ℝ) : tariff 0 (Real.exp (β + t * d) * c) = Real.exp (β + t * d) * c := by
      rw [tariff_zero, min_eq_right (mul_nonneg (Real.exp_pos _).le hc), add_zero]
    simp only [heq, charge, min_eq_right (mul_nonneg (Real.exp_pos _).le hc), add_zero]
    have hline : HasDerivAt (fun t : ℝ => β + t * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add β
    simpa [mul_assoc, mul_comm, mul_left_comm] using hline.exp.mul_const c
  · exact hasDerivAt_tariff_along h

/-- A strictly negative derivative yields strict improvement to the right. -/
theorem eventually_lt_value_of_deriv_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with t ht hpos
  have hpos' : 0 < t := hpos
  simp only [zero_add, smul_eq_mul] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr hpos'.le))

end
end Cake.Cubic.Market
