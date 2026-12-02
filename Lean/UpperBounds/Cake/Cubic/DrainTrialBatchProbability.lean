import Cake.Cubic.DrainTrialGoodBlocks
import Cake.Cubic.DrainCouponBatch

/-! The fresh proposal rate bounds exhaustion of the actual capped batch.
The exceptional seed sets contain all legal failing answers. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory ProbabilityTheory NearCubic Set Finset
open scoped ENNReal BigOperators Classical

noncomputable section

variable {n r : ℕ} [NeZero r] {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → BlockStart V S sv h)

def goodTags (h : Fin n) (δ : ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun j => cyclicBlockMass 16 (orderedBad V S sv h) (start h j) ≤ δ * D.u

omit [NeZero r] in
theorem bad_tag_complement (h : Fin n) (δ : ℝ) :
    (Finset.univ : Finset (Fin r)) \ goodTags V S sv start h δ =
      Finset.univ.filter fun j => δ * D.u < cyclicBlockMass 16 (orderedBad V S sv h) (start h j) := by
  ext j
  simp [goodTags, not_le]

theorem proposal_failure_cover (h : Fin n) (δ : ℝ) (nonneg : 0 ≤ δ) (cap : 2 * δ ≤ 1)
    (good : (3 / 4 : ℝ) * r ≤ (goodTags V S sv start h δ).card) :
    ∃ bad : Set (CouponAttempt r), MeasurableSet bad ∧
      ((uniformOn (Set.univ : Set (Fin r))).prod uniformUnit) bad ≤
        ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ)) ∧
      ∀ u out, ProposalPriced V S sv start h u.1 u.2 out →
        ¬ ProposalPasses V S sv h out → u ∈ bad := by
  have covers (j : Fin r) : ∃ reject : Set UnitPoint, MeasurableSet reject ∧
      (j ∈ goodTags V S sv start h δ → uniformUnit.real reject ≤ 2 * δ) ∧
      ∀ seed out, ProposalPriced V S sv start h j seed out →
        ¬ ProposalPasses V S sv h out → seed ∈ reject := by
    by_cases hmem : j ∈ goodTags V S sv start h δ
    · have hg : cyclicBlockMass 16 (orderedBad V S sv h) (start h j) ≤ δ * D.u :=
        (Finset.mem_filter.mp hmem).2
      obtain ⟨E, m, small, all⟩ := good_candidate_all_rejections V S sv start h j nonneg hg
      exact ⟨E, m, fun _ => small, all⟩
    · exact ⟨univ, MeasurableSet.univ, fun h => (hmem h).elim, fun _ _ _ _ => trivial⟩
  choose E meas small all using covers
  let B : Set (CouponAttempt r) := {p | p.2 ∈ E p.1}
  let μ := (uniformOn (Set.univ : Set (Fin r))).prod uniformUnit
  have measured : MeasurableSet B := by
    have eq : B = ⋃ j : Fin r, ({j} : Set (Fin r)) ×ˢ E j := by ext p; simp [B]
    rw [eq]
    exact MeasurableSet.iUnion fun j => (measurableSet_singleton j).prod (meas j)
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have bound := uniform_choice_coupon_failure_le (goodTags V S sv start h δ)
    (by simpa only [Fintype.card_fin] using good) E meas cap small
  have prob : μ B ≤ ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ B)]
    exact ENNReal.ofReal_le_ofReal bound
  exact ⟨B, measured, prob, fun u out price fails => all u.1 u.2 out price fails⟩

theorem couponBatch_goodTags_failure_le (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v)
    (δ : ℝ) (nonneg : 0 ≤ δ) (cap : 2 * δ ≤ 1)
    (good : ∀ h, (3 / 4 : ℝ) * r ≤ (goodTags V S sv start h δ).card) :
    tapeLaw {tape | ∃ h, couponBatchOutput V S sv start m render fallback π tape h = none} ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ))) ^ m := by
  choose E em es eall using fun h => proposal_failure_cover V S sv start h δ nonneg cap (good h)
  have bound := couponBatch_failure_le V S sv start m render fallback π E em
    (fun _ => ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ))) es eall
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using bound

end

end Cake.Cubic.DrainTrialInput
