import Cake.NearCubic.Rounding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Appendix A's bound on the number of cells requiring actual bisections.
It costs nothing to keep a cell with a single color. -/
namespace Cake.NearCubic.Rounding
open Finset
noncomputable section

theorem sparse_rates {D C R : Type*} [Fintype D] [Nonempty D] [Fintype C] [Fintype R]
    [DecidableEq D] [DecidableEq C] (v : R → D → ℝ) (f : D → C → ℝ)
    (nn : ∀ d c, 0 ≤ f d c) (row : ∀ d, ∑ c, f d c = 1) :
    ∃ (g : D → C → ℝ) (free : Finset D),
      (∀ d c, 0 ≤ g d c) ∧ (∀ d, ∑ c, g d c = 1) ∧
      (∀ r c, ∑ d, g d c * v r d = ∑ d, f d c * v r d) ∧
      free.card ≤ Fintype.card R * Fintype.card C + 1 ∧
      ∀ d ∉ free, ∃ t, ∀ c, g d c = if c = t then 1 else 0 := by
  classical
  obtain ⟨a,dc,w,small,pos,unit,exactRep⟩ := representative_plan v f nn row
  let fiber (d : D) := univ.filter (fun i : Fin a => (dc i).1 = d)
  let g (d : D) (c : C) := ∑ i : Fin a, if (dc i).1 = d then
    (if (dc i).2 = c then w i else 0) else 0
  have fibersum (d : D) : ∑ i ∈ fiber d, w i = 1 := by
    simpa only [fiber,Finset.sum_filter] using unit d
  have has (d : D) : (fiber d).Nonempty := by
    by_contra! empty
    have h := fibersum d
    rw [empty] at h
    norm_num at h
  let free := univ.filter (fun d => 2 ≤ (fiber d).card)
  refine ⟨g,free,?_,?_,?_,?_,?_⟩
  · intro d c
    apply sum_nonneg
    intro i _
    split_ifs <;> first | exact le_rfl | exact (pos i).le
  · intro d
    unfold g
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite] using unit d
  · intro r c
    unfold g
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    convert exactRep r c using 1
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  · have count : a = ∑ d, (fiber d).card := by
      simpa [fiber] using (card_eq_sum_card_fiberwise
        (f := fun i : Fin a => (dc i).1) (s := univ) (t := univ) (fun _ _ => mem_univ _))
    have extra (d : D) : 1 + (if d ∈ free then 1 else 0) ≤ (fiber d).card := by
      by_cases hd : d ∈ free
      · simpa [hd] using (mem_filter.mp hd).2
      · simpa [hd] using card_pos.mpr (has d)
    have all := sum_le_sum (s := univ) (fun d _ => extra d)
    simp only [sum_add_distrib] at all
    simp [← count] at all
    omega
  · intro d closed
    have card : (fiber d).card = 1 := by
      have low := card_pos.mpr (has d)
      have lt : ¬2 ≤ (fiber d).card := fun h => closed (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
    obtain ⟨i,unique⟩ := card_eq_one.mp card
    have one : w i = 1 := by simpa [unique] using fibersum d
    refine ⟨(dc i).2,?_⟩
    intro c
    change (∑ u : Fin a, if (dc u).1 = d then _ else _) = _
    rw [← Finset.sum_filter,show univ.filter (fun u : Fin a => (dc u).1=d) = {i} from unique]
    simp [one,eq_comm]

end
end Cake.NearCubic.Rounding
