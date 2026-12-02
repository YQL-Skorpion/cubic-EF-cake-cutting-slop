import Cake.Cubic.CompactTrainingSurvivors

/-! Relabeling offered features leaves the retired groups and learned
thresholds unchanged. The prioritized matching compares the best
available score of each group, independently of feature tie-breaking. -/

namespace Cake.Cubic

open Credits NearCubic.Matching
open scoped Classical
noncomputable section

private theorem chooseMaximum_eval_congr {J X Y : Type*} [Fintype J]
    (left : J → X → ℝ) (right : J → Y → ℝ) (x : X) (y : Y)
    (scores : ∀ j, left j x = right j y) (priority : List J) (default : J) :
    chooseMaximum left priority default x = chooseMaximum right priority default y := by
  have maximizes (j : J) : scoreMaximal left j x ↔ scoreMaximal right j y := by
    simp only [scoreMaximal, scores]
  induction priority with
  | nil => rfl
  | cons j js ih =>
    simp only [chooseMaximum] at ih ⊢
    simp only [selectFirst, maximizes, ih]

namespace DrainMenuSnapshot

variable {I G F E : Type*} [Fintype I] (offer : G → Finset F) (other : G → Finset E)
  (h : I) (v : MenuTable I F) (w : MenuTable I E)

def SameScores (live : Finset G) : Prop :=
  ∀ (i : I) (g : G), g ∈ live → ∀ x : ℝ,
    (∃ f ∈ offer g, v i f - v h f = x) ↔ ∃ e ∈ other g, w i e - w h e = x

omit [Fintype I] in
private theorem groupScore_le (live : Finset G) (same : SameScores offer other h v w live)
    (i : I) (g : live) :
    menuFeatureScore v h i (selectedFeature (fun g : live => offer g.val) h i g v) ≤
      menuFeatureScore w h i (selectedFeature (fun g : live => other g.val) h i g w) := by
  cases haveF : selectedFeature (fun g : live => offer g.val) h i g v with
  | none => exact selectedFeature_maximal (fun g : live => other g.val) h i g w none (by simp)
  | some f =>
    have hOffer := selectedFeature_offered (fun g : live => offer g.val) h i g v haveF
    obtain ⟨e,he,score⟩ := (same i g.val g.property (v i f - v h f)).mp ⟨f,hOffer,rfl⟩
    have maximal := selectedFeature_maximal (fun g : live => other g.val) h i g w (some e) (by simpa using he)
    change v i f - v h f ≤ _
    exact score ▸ maximal

theorem remaining_eq_of_scores (live : Finset G) (same : SameScores offer other h v w live) :
    remaining offer h live v = remaining other h live w := by
  have table : selectedPaddedTable (fun g : live => offer g.val) h v = selectedPaddedTable (fun g : live => other g.val) h w := by
    funext i g
    rcases i with i | i <;> rcases g with g | g
    · rfl
    · exact le_antisymm (groupScore_le offer other h v w live same i g)
        (groupScore_le other offer h w v live (fun i p hp x => (same i p hp x).symm) i g)
    · rfl
    · rfl
  have perm : selectedPermutation (fun g : live => offer g.val) h v = selectedPermutation (fun g : live => other g.val) h w := by
    unfold selectedPermutation
    refine @chooseMaximum_eval_congr _ _ _ ?_ _ _ _ _ ?_ _ _
    intro p
    exact congrArg (fun T => welfare T p) table
  simp only [remaining, group, selectedMenuGroup, perm]

theorem iterateRemaining_eq_of_scores (live : Finset G) (same : SameScores offer other h v w live)
    (rounds : ℕ) : iterateRemaining offer h v rounds live = iterateRemaining other h w rounds live := by
  induction rounds generalizing live with
  | zero => rfl
  | succ k ih =>
    simp only [iterateRemaining]
    rw [← remaining_eq_of_scores offer other h v w live same]
    apply ih
    intro i g hg x
    exact same i g (Finset.mem_filter.mp hg).1 x

omit [Fintype I] in
theorem learnedThreshold_eq_of_scores (live : Finset G) (same : SameScores offer other h v w live)
    (i : I) : learnedThreshold v offer h live i = learnedThreshold w other h live i := by
  apply le_antisymm
  · apply learnedThreshold_le (learnedThreshold_nonneg ..)
    intro g hg f hf
    obtain ⟨e,he,score⟩ := (same i g hg _).mp ⟨f,hf,rfl⟩
    exact score ▸ learnedThreshold_pass hg he
  · apply learnedThreshold_le (learnedThreshold_nonneg ..)
    intro g hg e he
    obtain ⟨f,hf,score⟩ := (same i g hg _).mpr ⟨e,he,rfl⟩
    exact score ▸ learnedThreshold_pass hg hf

end DrainMenuSnapshot
end
end Cake.Cubic
