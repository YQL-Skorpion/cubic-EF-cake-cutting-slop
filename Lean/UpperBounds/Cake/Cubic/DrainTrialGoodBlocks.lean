import Cake.Cubic.DrainTrialBadMass
import Cake.Cubic.DrainTrialProposal
import Cake.Cubic.ConcentrationGoodBlocks

namespace Cake.Cubic

open MeasureTheory NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n r : ℕ} {A : Fin n → Type*}

namespace DrainTrialInput

variable {D : DrainTrialInput n} {v : Fin n → Valuation} (V : D.Valid v)
  (S : D.SampleInput A) (sv : S.Valid (v := v))

abbrev BlockStart (h : Fin n) := DrainReserve.Start (survivors V S sv) h

instance blockStartNeZero (h : Fin n) : NeZero (DrainReserve.order (survivors V S sv) h).length := by
  have big := (survivor_count_and_value V S sv h).2.2.2
  exact ⟨Nat.ne_of_gt (by simpa [DrainReserve.order] using
    (show 0 < (survivors V S sv h).card by omega))⟩

def scaledBad (h : Fin n) (g : D.Index h) : ℝ :=
  D.scale h * groupBadMass v h D.scale (fun i => (trained V S sv).threshold i h) ((S.table h).stock g)

def orderedBad (h : Fin n) (g : BlockStart V S sv h) : ℝ :=
  scaledBad V S sv h ((DrainReserve.order (survivors V S sv) h).get g)

theorem orderedBad_nonneg (h : Fin n) (g : BlockStart V S sv h) : 0 ≤ orderedBad V S sv h g :=
  mul_nonneg (V.scalePositive h).le ENNReal.toReal_nonneg

theorem orderedBad_sum (h : Fin n) :
    (∑ g, orderedBad V S sv h g) = ∑ g ∈ survivors V S sv h, scaledBad V S sv h g := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (scaledBad V S sv h ∘ (DrainReserve.order (survivors V S sv) h).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  change (((survivors V S sv h).toList.map (scaledBad V S sv h)).sum) = _
  rw [← List.sum_toFinset _ ((survivors V S sv h).nodup_toList)]
  simp

include V sv in
theorem training_stock_upper (h : Fin n) :
    (∑ g, pricedRowValue D.scale h ((S.table h).stock g)) ≤ 1 / (8 * (n : ℝ)) := by
  have bound := (DrainStock.training_bounds D.scale D.groups V.population V.unitPositive V.unitSmall
    V.portfolio (fun j g mem => (V.groupBounds j g mem).2.1) h).2
  have unit := (drain_unit_bounds V.population V.unitSmall).1
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := V.population; omega)
  have arith : (1 / (16 * (n : ℝ)) + 2 * (1 / (1024 * (n : ℝ)))) ≤ 1 / (8 * (n : ℝ)) := by
    field_simp
    norm_num
  simp_rw [sv.stock]
  exact bound.trans (by linarith [mul_le_mul_of_nonneg_left unit (by norm_num : (0 : ℝ) ≤ 2)])

theorem mean_bad_block (h : Fin n) {ε : ℝ} (_nonnegative : 0 ≤ ε)
    (training : (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤ ε / (8 * (n : ℝ))) :
    ((16 : ℝ) / ((DrainReserve.order (survivors V S sv) h).length : ℝ)) *
        ∑ g, orderedBad V S sv h g ≤ 128 * ε * D.u := by
  let m : ℝ := (DrainReserve.order (survivors V S sv) h).length
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := V.population; omega)
  have units := V.unitPositive
  have lower : 1 / (64 * (n : ℝ) * D.u) ≤ m := by
    simpa [m, DrainReserve.order] using (survivor_count_and_value V S sv h).2.2.1
  have divpos : 0 < 1 / (64 * (n : ℝ) * D.u) := by positivity
  have Sbound : (∑ g, orderedBad V S sv h g) ≤ ε / (8 * (n : ℝ)) := by rwa [orderedBad_sum]
  have Snonneg : 0 ≤ ∑ g, orderedBad V S sv h g :=
    Finset.sum_nonneg fun g _ => orderedBad_nonneg V S sv h g
  calc
    _ ≤ (16 / (1 / (64 * (n : ℝ) * D.u))) * ∑ g, orderedBad V S sv h g :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) divpos lower) Snonneg
    _ ≤ (16 / (1 / (64 * (n : ℝ) * D.u))) * (ε / (8 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left Sbound (by positivity)
    _ = _ := by field_simp; ring

theorem bad_candidate_fraction (h : Fin n) {ε δ : ℝ} (εnonnegative : 0 ≤ ε) (δpositive : 0 < δ)
    (parameters : 128 * ε ≤ δ / 100)
    (training : (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤ ε / (8 * (n : ℝ))) :
    (binAssignmentLaw (Fin r) (DrainReserve.order (survivors V S sv) h).length).real
      {starts | (r : ℝ) / 4 ≤ ((Finset.univ.filter
        (fun j : Fin r => δ * D.u < cyclicBlockMass 16 (orderedBad V S sv h) (starts j))).card : ℝ)} ≤
      Real.exp (-(r : ℝ) / 8) := by
  have hu := V.unitPositive
  apply bad_cyclic_block_fraction_le _ _
  apply bad_cyclic_block_le _ (orderedBad_nonneg V S sv h) (by positivity)
  apply (mean_bad_block V S sv h εnonnegative training).trans
  nlinarith [mul_le_mul_of_nonneg_right parameters hu.le]

variable (start : ∀ h, Fin r → BlockStart V S sv h)

theorem candidate_bad_sum (h : Fin n) (j : Fin r) :
    D.scale h * signedTotal (groupBadMass v h D.scale (fun i => (trained V S sv).threshold i h))
      (candidateGroups V S sv start h j) =
        cyclicBlockMass 16 (orderedBad V S sv h) (start h j) := by
  rw [cyclicBlockMass, Finset.sum_range]
  unfold signedTotal candidateGroups DrainReserve.candidate
  rw [List.map_ofFn, List.map_ofFn, Fin.sum_ofFn, Finset.mul_sum]
  rfl

theorem good_candidate_endpoint_cover (h : Fin n) (j : Fin r) {δ : ℝ} (nonnegative : 0 ≤ δ)
    (good : cyclicBlockMass 16 (orderedBad V S sv h) (start h j) ≤ δ * D.u)
    (out : UnitPoint → SegmentedCoupon n)
    (valid : ∀ seed, ProposalPriced V S sv start h j seed (out seed)) :
    ∃ reject : Set UnitPoint, MeasurableSet reject ∧ uniformUnit.real reject ≤ 2 * δ ∧
      ∀ seed, ¬ ProposalPasses V S sv h (out seed) → seed ∈ reject := by
  let unit := D.u / D.scale h
  have firstOkay := candidate_group_bounds V S sv start h j (firstGroup_mem V S sv start h j)
  have phasePositive := V.unitPositive
  have scalePositive := V.scalePositive h
  have width : unit ≤ total h (firstGroup V S sv start h j) := by
    dsimp only [unit]
    rw [div_le_iff₀ scalePositive, mul_comm]
    exact firstOkay.2.1
  apply SegmentedCoupon.block_rejection_cover_sum v h _ _ _ out valid firstOkay.1
    (fun g mem => (candidate_group_bounds V S sv start h j (nextGroups_mem V S sv start h j mem)).1)
    D.scale (fun i => (trained V S sv).threshold i h) (unit := unit) (by positivity) width nonnegative
  rw [candidateGroups_split V S sv start h j]
  apply le_of_mul_le_mul_left _ scalePositive
  rw [candidate_bad_sum, show D.scale h * (δ * unit) = δ * D.u by
    unfold unit; rw [← mul_assoc, mul_comm (D.scale h) δ, mul_assoc, mul_div_cancel₀ _ scalePositive.ne']]
  exact good

theorem good_candidate_endpoint_rejection (h : Fin n) (j : Fin r) {δ : ℝ} (nonnegative : 0 ≤ δ)
    (good : cyclicBlockMass 16 (orderedBad V S sv h) (start h j) ≤ δ * D.u)
    (out : UnitPoint → SegmentedCoupon n)
    (valid : ∀ seed, ProposalPriced V S sv start h j seed (out seed)) :
    uniformUnit.real {seed | ¬ ProposalPasses V S sv h (out seed)} ≤ 2 * δ := by
  obtain ⟨_, _, bound, contains⟩ := good_candidate_endpoint_cover V S sv start h j nonnegative good out valid
  exact (measureReal_mono (fun u hu => contains u hu)).trans bound

private theorem checked_exists {ι X : Type*} {v : ι → Valuation} {P : X → Prop} {D : Dialogue ι X} {k : ℕ}
    (good : Dialogue.Checked v P k D) : ∃ x, P x := by
  induction good with
  | ret good => exact ⟨_, good⟩
  | @ask budget q next good ih =>
    obtain ⟨reply, legal⟩ := legalReply_total v q
    exact ih reply legal

/-- A single Borel exception set works against every legal reply choice,
including policies that adapt after seeing the supplied seed. -/
theorem good_candidate_all_rejections (h : Fin n) (j : Fin r) {δ : ℝ} (nonnegative : 0 ≤ δ)
    (good : cyclicBlockMass 16 (orderedBad V S sv h) (start h j) ≤ δ * D.u) :
    ∃ reject : Set UnitPoint, MeasurableSet reject ∧ uniformUnit.real reject ≤ 2 * δ ∧
      ∀ seed out, ProposalPriced V S sv start h j seed out →
        ¬ ProposalPasses V S sv h out → seed ∈ reject := by
  have worst (seed : UnitPoint) : ∃ out, ProposalPriced V S sv start h j seed out ∧
      ((∃ c, ProposalPriced V S sv start h j seed c ∧ ¬ ProposalPasses V S sv h c) →
        ¬ ProposalPasses V S sv h out) := by
    by_cases no : ∃ c, ProposalPriced V S sv start h j seed c ∧ ¬ ProposalPasses V S sv h c
    · obtain ⟨c, priced, fails⟩ := no
      exact ⟨c, priced, fun _ => fails⟩
    · obtain ⟨_, c, _, priced⟩ := checked_exists (proposal_checked V S sv start h j seed)
      exact ⟨c, priced, fun h => (no h).elim⟩
  choose out valid rejected using worst
  obtain ⟨E, measurable, bound, contains⟩ :=
    good_candidate_endpoint_cover V S sv start h j nonnegative good out valid
  exact ⟨E, measurable, bound, fun seed c p fails => contains seed (rejected seed ⟨c, p, fails⟩)⟩

end DrainTrialInput

end

end Cake.Cubic
