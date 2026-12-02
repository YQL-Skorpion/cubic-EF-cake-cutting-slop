import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Real.Basic

/-! Growth bounds for the sets used in the training sample. The points are
indexed by sample positions, so repetitions in the sample are allowed. -/

namespace Cake.Cubic
open Finset

noncomputable section
open scoped Classical

variable {I A G : Type*} [Fintype I] [Fintype A]

/-- Keep a sample position if it exceeds some coordinate threshold. -/
def thresholdTrace (f : I → A → ℝ) (threshold : I → ℝ) : Finset A :=
  univ.filter fun x => ∃ i, threshold i < f i x

def thresholdTraces (f : I → A → ℝ) : Finset (Finset A) :=
  univ.filter fun s => ∃ threshold, thresholdTrace f threshold = s

theorem thresholdTraces_vcDim_le (f : I → A → ℝ) :
    (thresholdTraces f).vcDim ≤ Fintype.card I := by
  classical
  unfold Finset.vcDim
  apply Finset.sup_le
  intro s hs
  have shatters : (thresholdTraces f).Shatters s := Finset.mem_shatterer.mp hs
  have isolate (x : ↥s) : ∃ i, ∀ y : ↥s, y ≠ x → f i y.val < f i x.val := by
    obtain ⟨t, ht, hst⟩ := shatters.exists_inter_eq_singleton x.property
    obtain ⟨cutoff, rfl⟩ := (Finset.mem_filter.mp ht).2
    have hx : x.val ∈ thresholdTrace f cutoff := (Finset.mem_inter.mp (by rw [hst]; simp)).2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨i, fun y different => ?_⟩
    have below : ¬ cutoff i < f i y.val := by
      intro above
      have hy : y.val ∈ s ∩ thresholdTrace f cutoff :=
        Finset.mem_inter.mpr ⟨y.property, mem_filter.mpr ⟨mem_univ _, ⟨i, above⟩⟩⟩
      rw [hst] at hy
      exact different (Subtype.ext (Finset.mem_singleton.mp hy))
    exact (le_of_not_gt below).trans_lt hi
  choose coordinate separates using isolate
  have injective : Function.Injective coordinate := by
    intro x y same
    by_contra different
    have hxy := separates x y (Ne.symm different)
    have hyx := separates y x different
    rw [same] at hxy
    exact (lt_asymm hxy hyx)
  simpa using Fintype.card_le_of_injective coordinate injective

/-- The union-of-thresholds family has no more traces than a VC class of
dimension equal to the number of tested coordinates. -/
theorem card_thresholdTraces (f : I → A → ℝ) :
    (thresholdTraces f).card ≤ ∑ j ∈ Iic (Fintype.card I), (Fintype.card A).choose j := by
  classical
  exact ((thresholdTraces f).card_le_card_shatterer.trans
    (thresholdTraces f).card_shatterer_le_sum_vcDim).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iic_subset_Iic.mpr (thresholdTraces_vcDim_le f)) (fun _ _ _ => Nat.zero_le _))

/-- Only groups meeting the sample affect its trace. -/
def deletionTraces (group : A → G) (d : ℕ) : Finset (Finset A) :=
  (((univ : Finset A).image group).powerset.filter fun s => s.card ≤ d).image
    fun s => univ.filter fun x => group x ∈ s

theorem mem_deletionTraces_of_deleted (group : A → G) {d : ℕ} (deleted : Finset G)
    (few : deleted.card ≤ d) :
    (univ.filter fun x => group x ∈ deleted) ∈ deletionTraces group d := by
  classical
  let present := (univ : Finset A).image group
  refine Finset.mem_image.mpr ⟨deleted ∩ present, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_powerset.mpr inter_subset_right
  · exact (card_le_card inter_subset_left).trans few
  · ext x
    simp [present]

theorem card_deletionTraces (group : A → G) (d : ℕ) :
    (deletionTraces group d).card ≤ ∑ j ∈ Iic d, (Fintype.card A).choose j := by
  classical
  let present := (univ : Finset A).image group
  have strata : (present.powerset.filter fun s => s.card ≤ d) =
      (Iic d).biUnion present.powersetCard := by
    ext s
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Iic, mem_powersetCard]
    exact ⟨fun h => ⟨s.card, h.2, h.1, rfl⟩,
      fun ⟨j, hj, sub, size⟩ => ⟨sub, size ▸ hj⟩⟩
  have sampleBound : present.card ≤ Fintype.card A := by
    simpa only [present, card_univ] using (card_image_le (s := (univ : Finset A)) (f := group))
  calc
    (deletionTraces group d).card ≤ (present.powerset.filter fun s => s.card ≤ d).card := card_image_le
    _ ≤ ∑ j ∈ Iic d, (present.powersetCard j).card := by rw [strata]; exact card_biUnion_le
    _ ≤ ∑ j ∈ Iic d, (Fintype.card A).choose j := by
      simp only [card_powersetCard]
      exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j sampleBound

def admissibleTraces (f : I → A → ℝ) (group : A → G) (eligible : Finset A) (d : ℕ) :
    Finset (Finset A) :=
  ((thresholdTraces f) ×ˢ (deletionTraces group d)).image fun p => (p.1 \ p.2) ∩ eligible

theorem mem_admissibleTraces (f : I → A → ℝ) (group : A → G) (eligible : Finset A)
    (threshold : I → ℝ) {d : ℕ} (deleted : Finset G) (few : deleted.card ≤ d) :
    (thresholdTrace f threshold \ univ.filter (fun x => group x ∈ deleted)) ∩ eligible ∈
      admissibleTraces f group eligible d := by
  apply mem_image.mpr
  exact ⟨(thresholdTrace f threshold, univ.filter (fun x => group x ∈ deleted)), mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, threshold, rfl⟩, mem_deletionTraces_of_deleted group deleted few⟩, rfl⟩

theorem card_admissibleTraces (f : I → A → ℝ) (group : A → G) (eligible : Finset A) (d : ℕ) :
    (admissibleTraces f group eligible d).card ≤
      (∑ j ∈ Iic (Fintype.card I), (Fintype.card A).choose j) *
        (∑ j ∈ Iic d, (Fintype.card A).choose j) := by
  calc
    (admissibleTraces f group eligible d).card ≤ ((thresholdTraces f) ×ˢ (deletionTraces group d)).card :=
      card_image_le
    _ = (thresholdTraces f).card * (deletionTraces group d).card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul (card_thresholdTraces f) (card_deletionTraces group d)

end
end Cake.Cubic
