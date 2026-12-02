import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! A finite nonnegative system, when feasible, has a solution whose
active columns are linearly independent. This gives the sparse solutions
needed for tight spending flows and justifies finite support enumeration. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section

variable {X Y : Type*} [Fintype X]
variable [AddCommGroup Y] [Module ℝ Y]

/-- Fill positions outside the selected columns with zero. -/
def extendColumns (P : X → Prop) : ({i // P i} → ℝ) →ₗ[ℝ] (X → ℝ) := by
  classical
  refine
    { toFun := fun x i => if hi : P i then x ⟨i, hi⟩ else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    ext i
    by_cases hi : P i <;> simp [hi]
  · intro c x
    ext i
    by_cases hi : P i <;> simp [hi]

omit [Fintype X] in
theorem extendColumns_of_mem {P : X → Prop} (x : {i // P i} → ℝ) {i : X} (hi : P i) :
    extendColumns P x i = x ⟨i, hi⟩ := by
  classical
  simp [extendColumns, hi]

omit [Fintype X] in
theorem extendColumns_of_not_mem {P : X → Prop} (x : {i // P i} → ℝ) {i : X} (hi : ¬ P i) :
    extendColumns P x i = 0 := by
  classical
  simp [extendColumns, hi]

def positiveColumns (x : X → ℝ) : Finset X :=
  Finset.univ.filter (fun i => 0 < x i)

@[simp]
theorem mem_positiveColumns (x : X → ℝ) (i : X) : i ∈ positiveColumns x ↔ 0 < x i := by
  simp [positiveColumns]

/-- A nonzero feasible direction on the positive coordinates allows one
of those coordinates to be set to zero. -/
private theorem shrink_positiveColumns (A : (X → ℝ) →ₗ[ℝ] Y) (x d : X → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hdir : A d = 0) (hd : ∀ i, ¬ 0 < x i → d i = 0)
    (hnegative : ∃ i, d i < 0) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ A y = A x ∧ positiveColumns y ⊂ positiveColumns x := by
  classical
  let N := Finset.univ.filter (fun i => d i < 0)
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hnegative
    exact ⟨i, by simpa [N] using hi⟩
  let ratio i := x i / -d i
  let r := N.inf' hN ratio
  obtain ⟨j, hj, hjr⟩ := Finset.exists_mem_eq_inf' hN ratio
  have hdj : d j < 0 := by simpa [N] using hj
  have hxj : 0 < x j := by
    by_contra h
    rw [hd j h] at hdj
    exact (lt_irrefl (0 : ℝ)) hdj
  have hr : 0 < r := by
    change r = ratio j at hjr
    rw [hjr]
    exact div_pos hxj (neg_pos.mpr hdj)
  let y : X → ℝ := x + r • d
  have hynonneg (i : X) : 0 ≤ y i := by
    change 0 ≤ x i + r * d i
    by_cases h : d i < 0
    · have hi : i ∈ N := by simpa [N] using h
      have hbound : r ≤ ratio i := Finset.inf'_le _ hi
      exact (by
        have hm := (le_div_iff₀ (neg_pos.mpr h)).mp hbound
        linarith only [hm] : 0 ≤ x i + r * d i)
    · exact add_nonneg (hx i) (mul_nonneg hr.le (le_of_not_gt h))
  have heq : A y = A x := by
    simp [y, hdir]
  have hzero : y j = 0 := by
    change x j + r * d j = 0
    change r = x j / -d j at hjr
    rw [hjr, div_neg, neg_mul, div_mul_cancel₀ _ hdj.ne]
    ring
  refine ⟨y, hynonneg, heq, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · intro i hi
    simp only [mem_positiveColumns] at hi ⊢
    by_contra h
    have hxzero : x i = 0 := le_antisymm (le_of_not_gt h) (hx i)
    have hyzero : y i = 0 := by simp [y, hxzero, hd i h]
    rw [hyzero] at hi
    exact (lt_irrefl (0 : ℝ)) hi
  · intro h
    have hm : j ∈ positiveColumns x := (mem_positiveColumns _ _).mpr hxj
    rw [← h, mem_positiveColumns, hzero] at hm
    exact (lt_irrefl (0 : ℝ)) hm

theorem exists_nonnegative_solution_with_independent_columns (A : (X → ℝ) →ₗ[ℝ] Y) (b : Y)
    (feasible : ∃ x, (∀ i, 0 ≤ x i) ∧ A x = b) :
    ∃ x, (∀ i, 0 ≤ x i) ∧ A x = b ∧
      Function.Injective (A.comp (extendColumns fun i => 0 < x i)) := by
  classical
  let feasibleSize n := ∃ x, (∀ i, 0 ≤ x i) ∧ A x = b ∧ (positiveColumns x).card = n
  have hsize : ∃ n, feasibleSize n := by
    obtain ⟨x, hx, hA⟩ := feasible
    exact ⟨_, x, hx, hA, rfl⟩
  obtain ⟨x, hx, hA, hnx⟩ := Nat.find_spec hsize
  refine ⟨x, hx, hA, ?_⟩
  by_contra hnot
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot
  let B := extendColumns (fun i => 0 < x i)
  let d₀ := B (u - v)
  have hAd₀ : A d₀ = 0 := by
    change A (B u) = A (B v) at huv
    simp [d₀, huv]
  have hsupport (i : X) (hi : ¬ 0 < x i) : d₀ i = 0 := extendColumns_of_not_mem _ hi
  have hne' : ∃ j, u j ≠ v j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hne'
  have hd₀j : d₀ j.val ≠ 0 := by
    have hval := extendColumns_of_mem (X := X) (P := fun i => 0 < x i) (u - v) j.property
    change d₀ j.val = (u - v) j at hval
    rw [hval]
    exact sub_ne_zero.mpr hj
  let d := if d₀ j.val < 0 then d₀ else -d₀
  have hdir : A d = 0 := by
    unfold d
    split <;> simp [hAd₀]
  have hd (i : X) (hi : ¬ 0 < x i) : d i = 0 := by
    unfold d
    split <;> simp [hsupport i hi]
  have hneg : d j.val < 0 := by
    unfold d
    split
    · assumption
    · rename_i hp
      change -d₀ j.val < 0
      exact neg_neg_of_pos ((le_of_not_gt hp).lt_of_ne (Ne.symm hd₀j))
  obtain ⟨y, hy, hAy, hproper⟩ := shrink_positiveColumns A x d hx hdir hd ⟨j.val, hneg⟩
  have hsizey : feasibleSize (positiveColumns y).card := ⟨y, hy, hAy.trans hA, rfl⟩
  have hleast := Nat.find_min' hsize hsizey
  exact (not_lt_of_ge (hnx.trans_le hleast)) (Finset.card_lt_card hproper)

end
end Cake.Cubic.Market
