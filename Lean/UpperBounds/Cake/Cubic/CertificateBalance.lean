import Cake.Cubic.CertificateResidue
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The finite reference equalization schedule

Each scheduled arc has a value fixed by the current recorded donor and
recipient balances. This file proves the cardinality bound and that a
recipient never uses its incoming material to finance a later transfer. -/
namespace Cake.Cubic

open scoped BigOperators
noncomputable section
open Classical

variable {I : Type*}

def referenceMove (x target : I → ℝ) (donor recipient : I) (i : I) : ℝ :=
  let amount := min (x donor - target donor) (target recipient - x recipient)
  x i - (if i = donor then amount else 0) + (if i = recipient then amount else 0)

/-- One positive transfer exhausts either the donor's surplus or the
recipient's shortfall, possibly both. -/
def ReferenceStep (target x y : I → ℝ) : Prop :=
  ∃ donor recipient, target donor < x donor ∧ x recipient < target recipient ∧
    y = referenceMove x target donor recipient

inductive ReferenceSteps (target : I → ℝ) : ℕ → (I → ℝ) → (I → ℝ) → Prop
  | nil (x) : ReferenceSteps target 0 x x
  | cons {n x y z} :
    ReferenceStep target x y → ReferenceSteps target n y z → ReferenceSteps target (n + 1) x z

/-- All balances except the two participating bins are unchanged. Both bins
stay on their original side of the target or reach the target. -/
theorem referenceMove_bounds {x target : I → ℝ} {donor recipient : I}
    (surplus : target donor < x donor) (deficit : x recipient < target recipient) :
    let y := referenceMove x target donor recipient
    (target donor ≤ y donor ∧ y donor < x donor) ∧
    (x recipient < y recipient ∧ y recipient ≤ target recipient) ∧
    (∀ i, i ≠ donor → i ≠ recipient → y i = x i) ∧
    (y donor = target donor ∨ y recipient = target recipient) := by
  have different : donor ≠ recipient := by
    rintro rfl
    exact (lt_asymm surplus deficit).elim
  let amount := min (x donor - target donor) (target recipient - x recipient)
  have positive : 0 < amount := lt_min (sub_pos.mpr surplus) (sub_pos.mpr deficit)
  have lo : amount ≤ x donor - target donor := min_le_left ..
  have hi : amount ≤ target recipient - x recipient := min_le_right ..
  have hd : referenceMove x target donor recipient donor = x donor - amount := by
    simp [referenceMove, different, amount]
  have hr : referenceMove x target donor recipient recipient = x recipient + amount := by
    simp [referenceMove, Ne.symm different, amount]
  refine ⟨⟨by rw [hd]; linarith, by rw [hd]; linarith⟩,
    ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩, fun i hid hir => ?_, ?_⟩
  · simp [referenceMove, hid, hir]
  · rw [hd, hr]
    rcases min_choice (x donor - target donor) (target recipient - x recipient) with a | b
    · left
      dsimp only [amount]; rw [a]; ring
    · right
      dsimp only [amount]; rw [b]; ring

variable [Fintype I]

private def unbalanced (x target : I → ℝ) : Finset I := Finset.univ.filter fun i => x i ≠ target i

private theorem unbalanced_mem {x target : I → ℝ} {i : I} :
    i ∈ unbalanced x target ↔ x i ≠ target i := by simp [unbalanced]

theorem ReferenceStep.conserves {target x y : I → ℝ} (step : ReferenceStep target x y) :
    (∑ i, y i) = ∑ i, x i := by
  obtain ⟨d, r, _, _, rfl⟩ := step
  simp [referenceMove, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private theorem ReferenceStep.improves {target x y : I → ℝ} (step : ReferenceStep target x y) :
    (unbalanced y target).card < (unbalanced x target).card := by
  obtain ⟨d, r, hd, hr, rfl⟩ := step
  have hh := referenceMove_bounds hd hr
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, ?_⟩
  · rw [unbalanced_mem] at hi ⊢
    by_cases hid : i = d
    · subst i; exact hd.ne'
    by_cases hir : i = r
    · subst i; exact hr.ne
    · rwa [hh.2.2.1 i hid hir] at hi
  · intro eq
    rcases hh.2.2.2 with donorFixed | recipientFixed
    · have before : d ∈ unbalanced x target := unbalanced_mem.mpr hd.ne'
      rw [← eq] at before
      exact (unbalanced_mem.mp before) donorFixed
    · have before : r ∈ unbalanced x target := unbalanced_mem.mpr hr.ne
      rw [← eq] at before
      exact (unbalanced_mem.mp before) recipientFixed

private theorem different_bins {x target : I → ℝ} (total : (∑ i, x i) = ∑ i, target i)
    (dif : x ≠ target) : (∃ i, target i < x i) ∧ ∃ i, x i < target i := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ target j := by
    by_contra! all
    exact dif (funext all)
  constructor
  · by_contra! no
    have strict := Finset.sum_lt_sum (fun i _ => no i)
      ⟨j, Finset.mem_univ _, (no j).lt_of_ne hj⟩
    exact (ne_of_lt strict) total
  · by_contra! no
    have strict := Finset.sum_lt_sum (fun i _ => no i)
      ⟨j, Finset.mem_univ _, (no j).lt_of_ne hj.symm⟩
    exact (ne_of_lt strict) total.symm

private theorem two_unbalanced {x target : I → ℝ} {d r : I}
    (hd : target d < x d) (hr : x r < target r) :
    2 ≤ (unbalanced x target).card := by
  have dr : d ≠ r := by
    rintro rfl; exact (lt_asymm hd hr).elim
  have h : {d, r} ⊆ unbalanced x target := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact unbalanced_mem.mpr hd.ne'
    · exact unbalanced_mem.mpr hr.ne
  simpa [dr] using Finset.card_le_card h

omit [Fintype I] in
/-- A bin that has reached or started below the target is never a later
donor. Dually a bin at or above its target never receives a later transfer. -/
theorem ReferenceStep.signs {target x y : I → ℝ}
    (step : ReferenceStep target x y) (i : I) :
    (x i ≤ target i → y i ≤ target i) ∧ (target i ≤ x i → target i ≤ y i) := by
  obtain ⟨d, r, hd, hr, rfl⟩ := step
  have hh := referenceMove_bounds hd hr
  by_cases hdi : i = d
  · subst i; exact ⟨fun h => (not_le_of_gt hd h).elim, fun _ => hh.1.1⟩
  by_cases hri : i = r
  · subst i; exact ⟨fun _ => hh.2.1.2, fun h => (not_le_of_gt hr h).elim⟩
  rw [hh.2.2.1 i hdi hri]
  exact ⟨id, id⟩

omit [Fintype I] in
theorem ReferenceSteps.signs {target x y : I → ℝ} {n : ℕ}
    (steps : ReferenceSteps target n x y) (i : I) :
    (x i ≤ target i → y i ≤ target i) ∧ (target i ≤ x i → target i ≤ y i) := by
  induction steps with
  | nil => exact ⟨id, id⟩
  | cons one _ ih => exact ⟨ih.1 ∘ (one.signs i).1, ih.2 ∘ (one.signs i).2⟩

/-- The ordered scan selects the first qualifying donor and recipient
using only the recorded values. -/
def referencePair (order : List I) (x target : I → ℝ) : Option (I × I) :=
  (order.find? (fun i => decide (target i < x i))).bind fun d =>
    (order.find? (fun i => decide (x i < target i))).map fun r => (d, r)

omit [Fintype I] in
theorem referencePair_sound {order : List I} {x target : I → ℝ} {d r : I}
    (h : referencePair order x target = some (d, r)) :
    target d < x d ∧ x r < target r := by
  cases hd : order.find? (fun i => decide (target i < x i)) with
  | none => simp [referencePair, hd] at h
  | some d' =>
    cases hr : order.find? (fun i => decide (x i < target i)) with
    | none => simp [referencePair, hd, hr] at h
    | some r' =>
      have ⟨ed, er⟩ : d' = d ∧ r' = r := by simpa [referencePair, hd, hr] using h
      rw [ed] at hd
      rw [er] at hr
      have hd' := List.find?_some hd
      have hr' := List.find?_some hr
      exact ⟨of_decide_eq_true hd', of_decide_eq_true hr'⟩

private theorem referencePair_none {order : List I} {x target : I → ℝ}
    (orderCovers : ∀ i, i ∈ order) (total : (∑ i, x i) = ∑ i, target i)
    (h : referencePair order x target = none) : x = target := by
  by_contra ne
  obtain ⟨⟨d, hd⟩, ⟨r, hr⟩⟩ := different_bins total ne
  unfold referencePair at h
  have donorSome : (order.find? (fun i => decide (target i < x i))).isSome :=
    List.find?_isSome.mpr ⟨d, orderCovers d, decide_eq_true hd⟩
  have recipientSome : (order.find? (fun i => decide (x i < target i))).isSome :=
    List.find?_isSome.mpr ⟨r, orderCovers r, decide_eq_true hr⟩
  have hh : ((order.find? (fun i => decide (target i < x i))).bind fun d =>
      (order.find? (fun i => decide (x i < target i))).map fun r => (d, r)).isSome := by
    simp [Option.isSome_bind, donorSome, recipientSome]
  simp [h] at hh

/-- The deterministic arithmetic controller for balancing. The physical
protocol runs one arc transfer for each `some` branch. -/
def executeReference (order : List I) (target : I → ℝ) : ℕ → (I → ℝ) → ℕ × (I → ℝ)
  | 0, x => (0, x)
  | fuel + 1, x =>
    match referencePair order x target with
    | none => (0, x)
    | some (d, r) =>
      let result := executeReference order target fuel (referenceMove x target d r)
      (result.1 + 1, result.2)

private theorem executeReference_aux (order : List I) (target : I → ℝ) (orderCovers : ∀ i, i ∈ order)
    (fuel : ℕ) (x : I → ℝ) (funds : (∑ i, x i) = ∑ i, target i)
    (enough : (unbalanced x target).card ≤ fuel + 1) :
    let result := executeReference order target fuel x
    result.1 ≤ fuel ∧ result.2 = target ∧ ReferenceSteps target result.1 x target := by
  induction fuel generalizing x with
  | zero =>
    have eq : x = target := by
      by_contra ne
      obtain ⟨⟨d, hd⟩, ⟨r, hr⟩⟩ := different_bins funds ne
      have two := two_unbalanced hd hr
      omega
    subst x
    exact ⟨le_rfl, rfl, .nil _⟩
  | succ fuel ih =>
    cases hh : referencePair order x target with
    | none =>
      have eq := referencePair_none orderCovers funds hh
      subst x
      simp only [executeReference, hh]
      exact ⟨Nat.zero_le _, trivial, .nil _⟩
    | some pair =>
      obtain ⟨d, r⟩ := pair
      have hs := referencePair_sound hh
      let y := referenceMove x target d r
      have step : ReferenceStep target x y := ⟨d, r, hs.1, hs.2, rfl⟩
      have strict := step.improves
      have second := ih y (step.conserves.trans funds) (by omega)
      simp only [executeReference, hh]
      exact ⟨Nat.succ_le_succ second.1, second.2.1, .cons step second.2.2⟩

theorem executeReference_correct (order : List I) (target x : I → ℝ)
    (orderCovers : ∀ i, i ∈ order) (total : (∑ i, x i) = ∑ i, target i) :
    let fuel := Fintype.card I - 1
    let result := executeReference order target fuel x
    result.1 ≤ fuel ∧ result.2 = target ∧ ReferenceSteps target result.1 x target := by
  apply executeReference_aux order target orderCovers _ x total
  have hCard : (unbalanced x target).card ≤ Fintype.card I := Finset.card_le_univ _
  omega

/-- If the initial and final totals match, a schedule exists whose number
of positive transfers is at most one less than the number of bins. -/
theorem reference_equalization_schedule {x target : I → ℝ}
    (total : (∑ i, x i) = ∑ i, target i) :
    ∃ n ≤ Fintype.card I - 1, ReferenceSteps target n x target := by
  let order := (Finset.univ : Finset I).toList
  have covers (i : I) : i ∈ order := by simp [order]
  have done := executeReference_correct order target x covers total
  exact ⟨_, done.1, done.2.2⟩

/-- At every step of a prefix of the balancing schedule ending in a
positive surplus, this bin either lost material or was untouched. -/
inductive SpentOnly (target : I → ℝ) (i : I) : ℕ → (I → ℝ) → (I → ℝ) → Prop
  | nil (x) : SpentOnly target i 0 x x
  | cons {n x y z} : ReferenceStep target x y → y i ≤ x i →
      SpentOnly target i n y z → SpentOnly target i (n + 1) x z

omit [Fintype I] in
theorem ReferenceSteps.donor_spent_only {target x y : I → ℝ} {n : ℕ}
    (steps : ReferenceSteps target n x y) (i : I) (stillDonor : target i < y i) :
    SpentOnly target i n x y := by
  induction steps with
  | nil => exact .nil _
  | @cons n a b c first tail ih =>
    have current : target i < b i :=
      lt_of_not_ge fun bad => (not_le_of_gt stillDonor) ((tail.signs i).1 bad)
    refine .cons first ?_ (ih stillDonor)
    obtain ⟨d, r, hd, hr, rfl⟩ := first
    have hh := referenceMove_bounds hd hr
    by_cases id : i = d
    · subst i; exact hh.1.2.le
    by_cases ir : i = r
    · subst i; exact ((not_le_of_gt current) hh.2.1.2).elim
    exact (hh.2.2.1 i id ir).le

end
end Cake.Cubic
