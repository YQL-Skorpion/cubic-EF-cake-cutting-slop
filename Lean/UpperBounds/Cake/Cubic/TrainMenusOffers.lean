import Cake.Cubic.TrainMenus

/-! The recorded offers for a menu are the sampled prefixes and suffixes
within each group, and optionally the entire group. The threshold tests use
precisely these offers. -/

namespace Cake.Cubic

open Finset Credits
open scoped Classical

noncomputable section

variable {A I G F : Type*}

/-- Group-bound sample positions generate the leftFeature and suffix offers for
their group. The compact preparation also includes the whole parent. -/
def trainingOffers (sample : Finset A) (group : A → G) (leftFeature rightFeature : A → F)
    (whole : G → Option F) (g : G) : Finset F :=
  let inGroup := sample.filter (fun a => group a = g)
  inGroup.image leftFeature ∪ inGroup.image rightFeature ∪ (whole g).toFinset

theorem trainingOffers_prefix (sample : Finset A) (group : A → G) (leftFeature rightFeature : A → F)
    (whole : G → Option F) {a : A} (ha : a ∈ sample) :
    leftFeature a ∈ trainingOffers sample group leftFeature rightFeature whole (group a) := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩

theorem trainingOffers_suffix (sample : Finset A) (group : A → G) (leftFeature rightFeature : A → F)
    (whole : G → Option F) {a : A} (ha : a ∈ sample) :
    rightFeature a ∈ trainingOffers sample group leftFeature rightFeature whole (group a) := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩

theorem trainingOffers_whole (sample : Finset A) (group : A → G) (leftFeature rightFeature : A → F)
    (whole : G → Option F) {g : G} {f : F} (hf : whole g = some f) :
    f ∈ trainingOffers sample group leftFeature rightFeature whole g := by
  apply Finset.mem_union_right
  simp [hf]

/-- A sampled position in a surviving group passes all the prefix, suffix
and optional whole-group tests against the learned threshold. -/
theorem learnedThreshold_sample_pass (v : I → F → ℝ) (h i : I) (sample : Finset A)
    (group : A → G) (leftFeature rightFeature : A → F) (whole : G → Option F) (live : Finset G)
    {a : A} (ha : a ∈ sample) (hg : group a ∈ live) :
    max (v i (leftFeature a) - v h (leftFeature a))
      (max (v i (rightFeature a) - v h (rightFeature a))
        ((whole (group a)).elim 0 (fun f => v i f - v h f))) ≤
      learnedThreshold v (trainingOffers sample group leftFeature rightFeature whole) h live i := by
  apply max_le
  · exact learnedThreshold_pass hg (trainingOffers_prefix sample group leftFeature rightFeature whole ha)
  · apply max_le
    · exact learnedThreshold_pass hg (trainingOffers_suffix sample group leftFeature rightFeature whole ha)
    · cases he : whole (group a) with
      | none => exact learnedThreshold_nonneg ..
      | some f =>
        exact learnedThreshold_pass hg (trainingOffers_whole sample group leftFeature rightFeature whole he)

/-- The complete-parent test is available on all surviving groups, even
when a group contained no sample point. -/
theorem learnedThreshold_whole_pass (v : I → F → ℝ) (h i : I) (sample : Finset A)
    (group : A → G) (leftFeature rightFeature : A → F) (whole : G → F) {live : Finset G}
    {g : G} (hg : g ∈ live) : v i (whole g) - v h (whole g) ≤
      learnedThreshold v (trainingOffers sample group leftFeature rightFeature (fun g => some (whole g))) h live i :=
  learnedThreshold_pass hg (trainingOffers_whole sample group leftFeature rightFeature _ rfl)

end

end Cake.Cubic
