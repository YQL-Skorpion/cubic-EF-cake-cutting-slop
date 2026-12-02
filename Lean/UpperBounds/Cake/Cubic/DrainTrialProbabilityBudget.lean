import Cake.Cubic.DrainTrialCandidateEvents
import Cake.Cubic.DrainParameters

/-! The uniform elementary estimates hold with the exact constants used
by the drain controller. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory ProbabilityTheory NearCubic Set Finset
open scoped ENNReal BigOperators Classical

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

theorem default_reserve_failure_le (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j)
    (unit : D.u = DrainParameters.priceUnit n)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ i, (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1) :
    (candidateStartLaw (survivorCount V S sv) (DrainParameters.blockCount n)).real
      {σ | ¬ reserveAccept V S sv (fun h j => σ (h, j)) normalize (DrainParameters.residueCap n)} ≤ 1 / 100 := by
  have bound := reserve_failure_le (r := DrainParameters.blockCount n) V S sv normalize nonnegative ratio budget
  rw [unit] at bound
  have exp : Real.exp (-32 * (DrainParameters.blockCount n : ℝ)) ≤
      Real.exp (-(DrainParameters.blockCount n : ℝ) / 8) := by
    apply Real.exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α := ℝ) (DrainParameters.blockCount n)]
  exact bound.trans ((mul_le_mul_of_nonneg_left exp (Nat.cast_nonneg _)).trans
    (DrainParameters.blockCount_error V.population))

variable [NeZero (DrainParameters.blockCount n)]

theorem default_bad_candidates_le
    (training : ∀ h, (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤
      DrainParameters.badTolerance / (8 * (n : ℝ))) :
    (candidateStartLaw (survivorCount V S sv) (DrainParameters.blockCount n)).real
      {σ | ∃ h, (goodTags V S sv (fun k j => σ (k,j)) h DrainParameters.endpointTolerance).card <
        (3 / 4 : ℝ) * DrainParameters.blockCount n} ≤ 1 / 100 := by
  have constants := DrainParameters.good_block_constants
  exact (candidates_bad_fraction_all V S sv _ _ constants.1.le constants.2.1 constants.2.2 training).trans
    (DrainParameters.blockCount_error V.population)

theorem default_candidate_gate_failure (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j)
    (unit : D.u = DrainParameters.priceUnit n)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ i, (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1)
    (training : ∀ h, (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤
      DrainParameters.badTolerance / (8 * (n : ℝ))) :
    (candidateStartLaw (survivorCount V S sv) (DrainParameters.blockCount n)).real
      {σ | ¬ (reserveAccept V S sv (fun h j => σ (h, j)) normalize (DrainParameters.residueCap n) ∧
        ∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
          (goodTags V S sv (fun k j => σ (k,j)) h DrainParameters.endpointTolerance).card)} ≤ 2 / 100 := by
  let μ := candidateStartLaw (survivorCount V S sv) (DrainParameters.blockCount n)
  let badReserve : Set (BlockStarts (survivorCount V S sv) (DrainParameters.blockCount n)) :=
    {σ | ¬ reserveAccept V S sv (fun h j => σ (h, j)) normalize (DrainParameters.residueCap n)}
  let badCandidates : Set (BlockStarts (survivorCount V S sv) (DrainParameters.blockCount n)) :=
    {σ | ∃ h, (goodTags V S sv (fun k j => σ (k,j)) h DrainParameters.endpointTolerance).card <
      (3 / 4 : ℝ) * DrainParameters.blockCount n}
  have events : {σ | ¬ (reserveAccept V S sv (fun h j => σ (h, j)) normalize (DrainParameters.residueCap n) ∧
      ∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
        (goodTags V S sv (fun k j => σ (k,j)) h DrainParameters.endpointTolerance).card)} =
      badReserve ∪ badCandidates := by
    ext σ
    simp only [badReserve, badCandidates, mem_setOf_eq, mem_union, not_and_or, not_forall, not_le]
  rw [events]
  have a := default_reserve_failure_le V S sv normalize nonnegative unit ratio budget
  have b := default_bad_candidates_le V S sv training
  exact (measureReal_union_le (μ := μ) badReserve badCandidates).trans (by linarith only [a, b])

variable (start : ∀ h, Fin (DrainParameters.blockCount n) → BlockStart V S sv h)

theorem default_coupon_batch_failure_le
    (render : CouponCollection n (DrainParameters.blockCount n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v)
    (good : ∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
      (goodTags V S sv start h DrainParameters.endpointTolerance).card) :
    tapeLaw {tape | ∃ h, couponBatchOutput V S sv start (DrainParameters.couponCount n) render fallback π tape h = none} ≤
      ENNReal.ofReal (1 / 100) := by
  have small : (1 - (3 / 4) * (1 - 2 * DrainParameters.endpointTolerance) : ℝ) ≤ 2⁻¹ := by
    norm_num [DrainParameters.endpointTolerance]
  have bound := couponBatch_goodTags_failure_le V S sv start (DrainParameters.couponCount n) render fallback π
    DrainParameters.endpointTolerance (by norm_num [DrainParameters.endpointTolerance])
    (by norm_num [DrainParameters.endpointTolerance]) good
  apply bound.trans
  have pow := pow_le_pow_left' (ENNReal.ofReal_le_ofReal small) (DrainParameters.couponCount n)
  calc
    _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (2⁻¹ : ℝ)) ^ (DrainParameters.couponCount n) := by gcongr
    _ = ENNReal.ofReal ((n : ℝ) * (2⁻¹ : ℝ) ^ DrainParameters.couponCount n) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (DrainParameters.linear_trials_error V.population)

end

end Cake.Cubic.DrainTrialInput
