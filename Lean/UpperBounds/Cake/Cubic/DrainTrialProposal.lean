import Cake.Cubic.DrainTrialFinish
import Cake.Cubic.DrainTrialCouponQueries

/-! Select a named candidate on each call. Its geometric proposal uses
only cached row values and two exact chart splits. A passing proposal
contributes its complement and the reserved groups outside that candidate
to the unspent bank. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n r : ℕ} {A : Fin n → Type*}

namespace DrainTrialInput

variable {D : DrainTrialInput n} {v : Fin n → Valuation} (V : D.Valid v)
  (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

def candidateGroups (h : Fin n) (j : Fin r) : List (PricedGroup n) :=
  (DrainReserve.candidate (survivors V S sv) start h j).map (S.table h).stock

def firstGroup (h : Fin n) (j : Fin r) : PricedGroup n := (candidateGroups V S sv start h j).headD []

def nextGroups (h : Fin n) (j : Fin r) : List (PricedGroup n) := (candidateGroups V S sv start h j).tail

theorem candidateGroups_length (h : Fin n) (j : Fin r) :
    (candidateGroups V S sv start h j).length = 16 := by
  simp [candidateGroups, DrainReserve.candidate]

theorem candidateGroups_split (h : Fin n) (j : Fin r) :
    firstGroup V S sv start h j :: nextGroups V S sv start h j = candidateGroups V S sv start h j := by
  have length := candidateGroups_length V S sv start h j
  unfold firstGroup nextGroups
  cases hG : candidateGroups V S sv start h j with
  | nil => simp [hG] at length
  | cons a b => rfl

theorem candidateChart_eq (h : Fin n) (j : Fin r) :
    candidateChart V S sv start h j =
      firstGroup V S sv start h j ++ (nextGroups V S sv start h j).flatten := by
  change (DrainReserve.candidate (survivors V S sv) start h j).flatMap (S.table h).stock = _
  rw [List.flatMap_def]
  change (candidateGroups V S sv start h j).flatten = _
  rw [← candidateGroups_split V S sv start h j, List.flatten_cons]

theorem group_mem_of_candidate (h : Fin n) (j : Fin r) {g : PricedGroup n}
    (mem : g ∈ candidateGroups V S sv start h j) :
    ∃ p : D.Index h, p ∈ survivors V S sv h ∧ g = (S.table h).stock p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact ⟨p, DrainReserve.candidate_mem _ _ _ _ hp, rfl⟩

theorem candidate_group_bounds (h : Fin n) (j : Fin r) {g : PricedGroup n}
    (mem : g ∈ candidateGroups V S sv start h j) :
    Sound v g ∧ D.u ≤ pricedRowValue D.scale h g ∧ pricedRowValue D.scale h g ≤ 2 * D.u ∧
      ∀ i, pricedRowValue D.scale i g ≤ pricedRowValue D.scale h g := by
  obtain ⟨p, _, rfl⟩ := group_mem_of_candidate V S sv start h j mem
  refine ⟨(sv.priced h).1 p, ?_⟩
  rw [sv.stock]
  exact V.groupBounds h _ (DrainStock.training_mem D.scale D.groups h p)

theorem firstGroup_mem (h : Fin n) (j : Fin r) :
    firstGroup V S sv start h j ∈ candidateGroups V S sv start h j := by
  rw [← candidateGroups_split V S sv start h j]
  exact List.mem_cons_self ..

theorem nextGroups_mem (h : Fin n) (j : Fin r) {g : PricedGroup n}
    (mem : g ∈ nextGroups V S sv start h j) : g ∈ candidateGroups V S sv start h j := by
  rw [← candidateGroups_split V S sv start h j]
  exact List.mem_cons_of_mem _ mem

theorem candidateChart_value (h : Fin n) (j : Fin r) :
    16 * D.u ≤ pricedRowValue D.scale h (candidateChart V S sv start h j) := by
  change 16 * D.u ≤ pricedRowValue D.scale h (candidateGroups V S sv start h j).flatten
  rw [pricedRowValue_flatten]
  have aux (xs : List (PricedGroup n)) (lb : ∀ g ∈ xs, D.u ≤ pricedRowValue D.scale h g) :
      (xs.length : ℝ) * D.u ≤ signedTotal (pricedRowValue D.scale h) xs := by
    induction xs with
    | nil => simp [signedTotal]
    | cons g gs ih =>
      have head := lb g (by simp)
      have tail := ih (fun g hg => lb g (List.mem_cons_of_mem _ hg))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      change _ ≤ pricedRowValue D.scale h g + signedTotal (pricedRowValue D.scale h) gs
      linarith
  simpa [candidateGroups_length V S sv start h j] using
    aux _ (fun g hg => (candidate_group_bounds V S sv start h j hg).2.1)

def proposal (h : Fin n) (j : Fin r) (seed : UnitPoint) : Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  segmentedCoupon h (firstGroup V S sv start h j) (nextGroups V S sv start h j) seed
    (target V S sv start h / D.scale h)

def ProposalPriced (h : Fin n) (j : Fin r) (seed : UnitPoint) (out : SegmentedCoupon n) : Prop :=
  out.Correct v h (firstGroup V S sv start h j) (nextGroups V S sv start h j) seed (target V S sv start h / D.scale h)

def ProposalPasses (h : Fin n) (out : SegmentedCoupon n) : Prop :=
  out.passes D.scale h (fun i => (trained V S sv).threshold i h)

theorem proposal_checked (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    Dialogue.Checked v (fun out => ∃ c, out = some c ∧ ProposalPriced V S sv start h j seed c)
      (2 * (n + 1)) (proposal V S sv start h j seed) := by
  have first := candidate_group_bounds V S sv start h j (firstGroup_mem V S sv start h j)
  have scale := V.scalePositive h
  have lower := (target_bounds V S sv start h).1
  have upper := (target_bounds V S sv start h).2
  have stock := candidateChart_value V S sv start h j
  rw [candidateChart_eq] at stock
  have firstCap := first.2.2.1
  dsimp only [pricedRowValue] at firstCap stock
  apply segmentedCoupon_checked _ _ _ _ _ _ first.1
    (fun g mem => (candidate_group_bounds V S sv start h j (nextGroups_mem V S sv start h j mem)).1)
  · rw [lt_div_iff₀ scale]
    rw [mul_comm]
    linarith [V.unitPositive]
  · apply (le_of_mul_le_mul_left ?_ scale)
    rw [mul_add, mul_div_cancel₀ _ scale.ne']
    linarith [V.unitPositive]

def untouched (h : Fin n) (j : Fin r) : PricedGroup n :=
  DrainReserve.remainingOutsideChart (survivors V S sv) (fun h => (S.table h).stock) start h j

theorem untouched_sound (h : Fin n) (j : Fin r) : Sound v (untouched V S sv start h j) := by
  intro c hc i
  obtain ⟨g, _, mem⟩ := List.mem_flatMap.mp hc
  exact (sv.priced h).1 g c mem i

theorem candidate_partition {B : Type*} [AddCommMonoid B] (w : Content B) (h : Fin n) (j : Fin r) :
    w.cells (untouched V S sv start h j) + w.cells (candidateChart V S sv start h j) =
      w.cells (reserveChart V S sv start h) := by
  exact DrainReserve.remaining_candidate_conserves (survivors V S sv) (fun i => (S.table i).stock)
    start w h j (survivor_count_and_value V S sv h).2.2.2

def couponResult (chosen : Fin n → Fin r) (out : Fin n → SegmentedCoupon n) : CouponResult n :=
  ⟨fun h => (out h).taken, fun h => (out h).left ++ untouched V S sv start h (chosen h)⟩

theorem couponResult_certified (chosen : Fin n → Fin r) (seed : Fin n → UnitPoint)
    (out : Fin n → SegmentedCoupon n)
    (priced : ∀ h, ProposalPriced V S sv start h (chosen h) (seed h) (out h))
    (pass : ∀ h, ProposalPasses V S sv h (out h)) :
    (couponResult V S sv start chosen out).Certified V S sv start := by
  have sound (h : Fin n) (g : PricedGroup n) (mem : g ∈ nextGroups V S sv start h (chosen h)) :
      Sound v g := (candidate_group_bounds V S sv start h (chosen h) (nextGroups_mem V S sv start h (chosen h) mem)).1
  have face (h : Fin n) : pricedRowValue D.scale h (out h).taken = target V S sv start h := by
    rw [pricedRowValue, (priced h).faceValue, mul_div_cancel₀ _ (V.scalePositive h).ne']
  constructor
  · exact face
  · intro i h
    have rivals := (priced h).rivals D.scale (fun i => (trained V S sv).threshold i h) (pass h)
      (fun i g mem => (candidate_group_bounds V S sv start h (chosen h)
        (nextGroups_mem V S sv start h (chosen h) mem)).2.2.2 i) i
    rw [face h] at rivals
    exact rivals
  · exact fun h => ((priced h).sound (sound h)).1
  · intro h c hc i
    rcases List.mem_append.mp hc with hm | hm
    · exact ((priced h).sound (sound h)).2 c hm i
    · exact untouched_sound V S sv start h (chosen h) c hm i
  · intro B _ w h
    change w.cells (out h).taken + w.cells ((out h).left ++ untouched V S sv start h (chosen h)) = _
    rw [Content.cells_append, ← add_assoc, (priced h).conserves, ← candidateChart_eq]
    rw [add_comm]
    exact candidate_partition V S sv start w h (chosen h)

def testedProposal (h : Fin n) (j : Fin r) (seed : UnitPoint) : Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  (proposal V S sv start h j seed).bind fun ans =>
    .ret (ans.filter (fun out => decide (ProposalPasses V S sv h out)))

theorem testedProposal_checked (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    Dialogue.Checked v (fun result => ∃ out, ProposalPriced V S sv start h j seed out ∧
      result = if ProposalPasses V S sv h out then some out else none)
      (2 * (n + 1)) (testedProposal V S sv start h j seed) := by
  unfold testedProposal
  simpa only [Nat.add_zero] using (proposal_checked V S sv start h j seed).bind (n := 0)
    (p' := fun result => ∃ out, ProposalPriced V S sv start h j seed out ∧
      result = if ProposalPasses V S sv h out then some out else none)
    (fun result => .ret (result.filter (fun out => decide (ProposalPasses V S sv h out))))
    (fun result hr => by
      obtain ⟨out, rfl, cert⟩ := hr
      apply Dialogue.Checked.ret
      exact ⟨out, cert, by by_cases p : ProposalPasses V S sv h out <;> simp [p]⟩)

end DrainTrialInput

end

end Cake.Cubic
