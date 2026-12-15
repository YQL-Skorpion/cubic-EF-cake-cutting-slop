import LeanCubic.Model
import LeanCubic.LowerBound.Main
import LeanCubic.UpperBound.CubicProtocol

/-!
# Exact Statements of the Main Theorems

This module states the two main bounds and derives Theorem 1.1 (`Θ(n^3)` optimal deterministic
Robertson–Webb query complexity) from them using the shared definitions in `LeanCubic.Model`:

* `cubic_lower_bound` (Theorem 2.1, Section 2, p. 1): For `n ≥ 10`, every correct deterministic
  Robertson–Webb protocol uses strictly more than `⌊n / 10⌋^3 / 2` queries on some input.
* `cubic_upper_bound` (Section 3.4(c) and Lemma 3.5.1, Section 3, pp. 17–18): There exists an
  absolute constant `C` and, for every `n ≥ 1`, a deterministic Robertson–Webb protocol `U`
  that returns a complete, exactly envy-free allocation for every valuation profile and every
  legal sequence of replies using at most `C * n ^ 3` queries.
* `optimal_query_complexity_theta_cubic` (Theorem 1.1, Section 1, p. 1): The optimal worst-case
  number of deterministic Robertson–Webb queries for a complete, exactly envy-free allocation
  among `n` buyers is `Θ(n^3)`.
-/

namespace LeanCubic

open Filter Asymptotics

/-- **Theorem 2.1** (Section 2, p. 1):
For `n ≥ 10`, every deterministic Robertson–Webb protocol that always returns a complete,
exactly envy-free allocation uses strictly more than `⌊n / 10⌋^3 / 2` queries on some input. -/
theorem cubic_lower_bound {n : ℕ} (hn : 10 ≤ n) (P : RWProtocol n)
    (hP : IsCorrectProtocol P) :
    ∃ (V : Fin n → CakeValuation) (rs : List ℝ) (alloc : Fin n → Set ℝ),
      IsReachableTranscript P V rs ∧
      P.step rs = .done alloc ∧
      (((n / 10 : ℕ) : ℝ) ^ 3) / 2 < (rs.length : ℝ) :=
  LowerBound.cubic_lower_bound_proof hn P hP

/-- **Section 3 Upper Bound** (Section 3.4(c) and Lemma 3.5.1, pp. 17–18):
There exists an absolute constant `C` such that for every `n ≥ 1`, protocol `U` returns a
complete, exactly envy-free allocation for every valuation profile and every legal sequence of
replies using at most `C * n ^ 3` individual Robertson–Webb queries. -/
theorem cubic_upper_bound :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  UpperBound.cubic_upper_bound_proof

/-- Upper bound on `optimalWorstCaseQueries n` derived directly from `cubic_upper_bound`. -/
lemma optimalWorstCaseQueries_le :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → optimalWorstCaseQueries n ≤ C * n ^ 3 := by
  obtain ⟨C, hC⟩ := cubic_upper_bound
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨U, hU⟩ := hC n hn
  exact Nat.sInf_le ⟨U, hU⟩

/-- Lower bound on `optimalWorstCaseQueries n` derived directly from `cubic_lower_bound`
and `cubic_upper_bound`. -/
lemma optimalWorstCaseQueries_gt {n : ℕ} (hn : 10 ≤ n) :
    (((n / 10 : ℕ) : ℝ) ^ 3) / 2 < (optimalWorstCaseQueries n : ℝ) := by
  obtain ⟨C, hC⟩ := cubic_upper_bound
  obtain ⟨U₀, hU₀⟩ := hC n (by omega)
  have hne : ({ q : ℕ | ∃ P : RWProtocol n, RunsWithinQueries P q }).Nonempty :=
    ⟨C * n ^ 3, U₀, hU₀⟩
  obtain ⟨P, hP_corr, hP_bound⟩ := Nat.sInf_mem hne
  obtain ⟨V, rs, _, hrs, _, hgt⟩ := cubic_lower_bound hn P hP_corr
  have hle : (rs.length : ℝ) ≤ (optimalWorstCaseQueries n : ℝ) := by
    exact_mod_cast hP_bound V rs hrs
  exact lt_of_lt_of_le hgt hle

/-- **Theorem 1.1** (Section 1, p. 1; proof in Section 3.5, p. 20):
The optimal worst-case number of deterministic Robertson–Webb queries for a complete,
exactly envy-free allocation among `n` buyers is `Θ(n^3)`. -/
theorem optimal_query_complexity_theta_cubic :
    (fun n : ℕ => (optimalWorstCaseQueries n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [Asymptotics.IsTheta]
  constructor
  · obtain ⟨C, hC⟩ := optimalWorstCaseQueries_le
    rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have h1 : (optimalWorstCaseQueries n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ 3 := by
      exact_mod_cast hC n hn
    have hnn1 : 0 ≤ (optimalWorstCaseQueries n : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    simpa [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2] using h1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨16000, Filter.eventually_atTop.mpr ⟨20, fun n hn => ?_⟩⟩
    have hgt := optimalWorstCaseQueries_gt (n := n) (by omega)
    have hdiv_nat : n ≤ 20 * (n / 10) := by omega
    have hdiv : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
      linarith
    have hpow : ((n : ℝ) / 20) ^ 3 ≤ (((n / 10 : ℕ) : ℝ)) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity) hdiv 3
    have hbound : (n : ℝ) ^ 3 ≤ 16000 * (optimalWorstCaseQueries n : ℝ) := by
      have : ((n : ℝ) / 20) ^ 3 / 2 < (optimalWorstCaseQueries n : ℝ) :=
        lt_of_le_of_lt (by linarith) hgt
      linarith
    have hnn1 : 0 ≤ (optimalWorstCaseQueries n : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    simpa [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2] using hbound

end LeanCubic
