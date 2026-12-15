import LeanAlmostCubic.Model
import LeanAlmostCubic.Section5.Protocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Result

Theorem 1 (p. 1) of *A deterministic `O(n³ log n)` protocol for exact envy-free cake cutting*:

> For `n ≥ 1` finite nonnegative nonatomic measures `v_1, ..., v_n` on `[0, 1]`, a deterministic
> protocol uses `O(n³ log(2n))` individual Robertson–Webb queries to partition the cake into
> finite unions of intervals `X_1, ..., X_n` such that `v_i(X_i) ≥ v_i(X_j)` for all `i, j`.
> It uses `n^{O(1)}` exact real arithmetic operations and comparisons. Both bounds hold for
> every legal choice of cut replies.

The query bound is stated as `⌊C_q n³ log(2n)⌋₊`. Since `C_q n³ log(2n) ≥ 0` for `n ≥ 1`, a
natural number `q` satisfies `q ≤ ⌊C_q n³ log(2n)⌋₊` exactly when `(q : ℝ) ≤ C_q n³ log(2n)`
(see `near_cubic_real_trace_bound`).
-/

namespace LeanAlmostCubic

/-- The query bound `C_q n³ log(2n)` is nonnegative for `n ≥ 1`. -/
lemma queryBound_nonneg (C_q n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3)) hlog

/-- **Theorem 1** (p. 1). There are constants `C_q, C_a, d` such that for every `n ≥ 1`, a
deterministic Robertson–Webb computation tree with exact real arithmetic, on every profile of
`n` finite nonnegative nonatomic measures on `[0, 1]` and along every legal choice of cut
replies, outputs a complete, exactly envy-free allocation into finite unions of intervals,
using at most `C_q n³ log(2n)` queries and at most `C_a n^d` exact real arithmetic operations
and comparisons. -/
theorem near_cubic_protocol :
    ∃ (C_q C_a d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ∃ P : RWProg n,
        RunsWithinQueriesAndOps P
          (Nat.floor ((C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ))))
          (C_a * n ^ d) :=
  Section5.near_cubic_protocol_proof

/-- Theorem 1 along every legal run: each legal execution outputs a complete, exactly envy-free
allocation, uses at most `C_q n³ log(2n)` queries (as a real bound), and uses at most `C_a n^d`
exact real arithmetic operations and comparisons. -/
theorem near_cubic_real_trace_bound :
    ∃ (C_q C_a d : ℕ), ∀ n : ℕ, 1 ≤ n → ∃ P : RWProg n,
      (∀ V : Fin n → CakeValuation,
        MustSucceedWithin P V []
          (Nat.floor ((C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)))) (C_a * n ^ d)) ∧
      (∀ (V : Fin n → CakeValuation) (alloc : Fin n → Set ℝ) (qUsed opUsed : ℕ),
        LegalRun V P [] alloc qUsed opUsed →
        IsCompleteEnvyFree V alloc ∧
        (qUsed : ℝ) ≤ (C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) ∧
        opUsed ≤ C_a * n ^ d) := by
  obtain ⟨C_q, C_a, d, h⟩ := near_cubic_protocol
  refine ⟨C_q, C_a, d, fun n hn => ?_⟩
  obtain ⟨P, hP⟩ := h n hn
  refine ⟨P, hP, fun V alloc qUsed opUsed hrun => ?_⟩
  obtain ⟨hok, hq, hop⟩ := (hP V).legalRun_sound hrun
  exact ⟨hok, (Nat.le_floor_iff (queryBound_nonneg C_q n hn)).mp hq, hop⟩

/-- Theorem 1 for transcript-driven Robertson–Webb protocols (where computation is free):
there is a correct deterministic protocol using at most `C_q n³ log(2n)` queries. -/
theorem near_cubic_rw_protocol :
    ∃ C_q : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ U : RWProtocol n,
      RunsWithinQueries U (Nat.floor ((C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)))) := by
  obtain ⟨C_q, C_a, d, h⟩ := near_cubic_protocol
  refine ⟨C_q, fun n hn => ?_⟩
  obtain ⟨P, hP⟩ := h n hn
  exact ⟨P.toRWProtocol, hP.toRWProtocol⟩

end LeanAlmostCubic
