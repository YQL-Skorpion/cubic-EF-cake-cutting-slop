import Cake.NearCubic.GroupRequest

/-! Group names may be arbitrary. Only their equality is used in the phase
controller; the number of positive classes never exceeds the number of real banks. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical
open scoped BigOperators
variable {n k d : ℕ} {B : Type*}

def groupIndex (g : Fin n → B) (i : Fin n) : Fin n :=
  Classical.choose (show ∃ l, g l = g i from ⟨i,rfl⟩)

theorem groupIndex_eq (g : Fin n → B) (i j : Fin n) :
    groupIndex g i = groupIndex g j ↔ g i = g j := by
  have h (l) : g (groupIndex g l) = g l := Classical.choose_spec (show ∃ a, g a = g l from ⟨l,rfl⟩)
  constructor
  · intro eq; rw [←h i,←h j,eq]
  · intro eq; unfold groupIndex; congr 1; simp only [eq]

def startingClasses (g : Fin n → B) : Signature n :=
  fun i => List.replicate (groupIndex g i).val true

theorem startingClasses_equal (g : Fin n → B) (i j : Fin n) :
    startingClasses g i = startingClasses g j ↔ g i = g j := by
  rw [←groupIndex_eq g i j]
  constructor
  · intro eq; apply Fin.ext; simpa [startingClasses] using congrArg List.length eq
  · intro eq; simp [startingClasses,eq]

theorem rep_key (name : Fin n ↪ Fin k) (sig : Signature n) (j : Fin k) :
    classKey name sig (bankRep name sig j) = classKey name sig j :=
  Classical.choose_spec (show ∃ l, classKey name sig l = classKey name sig j from ⟨j,rfl⟩)

theorem classes_le_banks (name : Fin n ↪ Fin k) (sig : Signature n) :
    (classes sig).card ≤ (bankSlots name sig).card := by
  have inside : (classes sig).image some ⊆ (bankSlots name sig).image (classKey name sig) := by
    intro a m
    obtain ⟨t,h,rfl⟩ := mem_image.mp m
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨bankRep name sig (name i), mem_image_of_mem _ (mem_univ _),
      (rep_key name sig _).trans (classKey_name ..)⟩
  have eq := Finset.card_image_of_injective (classes sig) (@Option.some_injective (List Bool))
  exact eq ▸ (card_le_card inside).trans card_image_le

theorem normalized_cap (D : Fin d → Cell n) (v : Fin n → Valuation) (ok : ∀ a, Sound v [D a])
    (one : ∀ i, (∑ a, (D a).mass i)=1) : ∀ a i, (D a).mass i ≤ 1 := by
  intro a i
  apply LE.le.trans _ (one i).le
  apply single_le_sum _ (mem_univ a)
  intro a _
  rw [ok a (D a) (by simp) i]
  exact (v i).mass_nonneg _ _

theorem counted_disjoint (D : Fin d → Cell n) (unique : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1) :
    DisjointInteriors D := by
  intro a b p ha hb
  by_contra ne
  have h (a) (inside : interior (D a).interval p) : (atPoint p.val).cells [D a] = 1 := by
    simp [Content.cells,Content.chart,atPoint]; exact ⟨inside.1.le,inside.2⟩
  have sub : ({a,b} : Finset (Fin d)) ⊆ univ := by simp
  have twos := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (atPoint p.val).cells [D a]) sub
    (fun _ _ _ => Nat.zero_le _)
  simp only [sum_pair ne,h a ha,h b hb] at twos
  have := unique p.val
  omega

end
end Cake.NearCubic.Rounding
