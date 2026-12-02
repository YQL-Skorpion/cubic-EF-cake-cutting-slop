import Cake.SingleLog.RoundingSeed
import Cake.SingleLog.BalancedPairs

/-! Choose a largest actual child after pooling all zero-bank buyers. If the
pooled null child is largest, an expensive attempt is impossible. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Rounding Finset Classical
noncomputable section
variable {n k : ℕ} {B : Type*} [DecidableEq B]
variable (name : Fin n ↪ Fin k) (old : Fin k → B)

def groupLabels (b : Fin (occupied name old).card) : Finset (Fin k) :=
  univ.filter (fun j => groupCode name old j=b)

def groupBuyers (b : Fin (occupied name old).card) : Finset (Fin n) :=
  univ.filter (fun i => groupCode name old (name i)=b)

def groupSizes (b : Fin (occupied name old).card) := (groupLabels name old b).card

theorem groupSizes_total : (∑ b, groupSizes name old b) = k := by
  classical
  symm
  simpa [groupSizes,groupLabels] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=groupCode name old)
      (fun j _ => mem_univ (groupCode name old j)))

theorem groupSizes_le (b) : groupSizes name old b ≤ k := by
  simpa [groupSizes] using (groupLabels name old b).card_le_univ

theorem groupSizes_lt (split : ∃ i j, groupCode name old i ≠ groupCode name old j) (b) :
    groupSizes name old b < k := by
  obtain ⟨i,j,diff⟩ := split
  by_contra! le
  have full : groupLabels name old b = univ := eq_univ_of_card _ (by simpa [groupSizes] using le.antisymm' (groupSizes_le name old b))
  have fi : groupCode name old i=b := (mem_filter.mp (show i∈groupLabels name old b by rw [full]; simp)).2
  have fj : groupCode name old j=b := (mem_filter.mp (show j∈groupLabels name old b by rw [full]; simp)).2
  exact diff (fi.trans fj.symm)

theorem largest_exists [NeZero n] : ∃ b, ∀ j, groupSizes name old j ≤ groupSizes name old b := by
  inhabit Fin n
  haveI : Nonempty (Fin (occupied name old).card) := ⟨groupCode name old (name default)⟩
  obtain ⟨b,_,h⟩ := univ.exists_max_image (groupSizes name old) univ_nonempty
  exact ⟨b,fun j => h j (mem_univ _)⟩

def largestGroup [NeZero n] := Classical.choose (largest_exists name old)

theorem largest_spec [NeZero n] (j) : groupSizes name old j ≤ groupSizes name old (largestGroup name old) :=
  Classical.choose_spec (largest_exists name old) j

theorem same_group (b) (i) (hi : i∈groupBuyers name old b) (j) (hj : j∈groupBuyers name old b) :
    startingClasses (fun x => old (name x)) i = startingClasses (fun x => old (name x)) j := by
  have ip : name i ∈ positives name := mem_image_of_mem _ (mem_univ _)
  apply (startingClasses_equal _ _ _).mpr
  exact ((pos_code name old ip).mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)).2

/-- A pooled group consists entirely of positive buyers, or every active row
lies outside the group. This treats the case of a largest null group directly. -/
theorem whole_or_outside (b) : (groupBuyers name old b).card = groupSizes name old b ∨
    n ≤ k-groupSizes name old b := by
  classical
  let F := groupLabels name old b
  let A := groupBuyers name old b
  have names : (positives name).card = n := by
    simp [positives,card_image_of_injective _ name.injective]
  by_cases h : A.Nonempty
  · left
    obtain ⟨i,hi⟩ := h
    have ip : name i ∈ positives name := mem_image_of_mem _ (mem_univ _)
    have same := (mem_filter.mp hi).2
    have all : A.image name = F := by
      ext j
      constructor
      · intro hj
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩
      · intro hj
        have pos := ((pos_code name old ip).mp (same.trans (mem_filter.mp hj).2.symm)).1
        obtain ⟨l,_,rfl⟩ := mem_image.mp pos
        exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
    exact (card_image_of_injective A name.injective).symm.trans (congrArg Finset.card all)
  · right
    have sub : positives name ⊆ univ \ F := by
      intro j mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      apply mem_sdiff.mpr
      exact ⟨mem_univ _,fun bad => h ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp bad).2⟩⟩⟩
    simpa [names,card_sdiff_of_subset (subset_univ F),F,groupSizes] using card_le_card sub

end
end Cake.SingleLog.Preparation
