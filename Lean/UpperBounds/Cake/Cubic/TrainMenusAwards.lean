import Cake.Cubic.TrainMenusCompact

/-! Each emitted feature carries its physical group label. Distinct claims
use distinct groups, and the value table is exactly the sum over the emitted
features. Thus the numerical training constraints can be evaluated on actual
disjoint physical awards. -/

namespace Cake.Cubic

open Finset Credits
open scoped Classical

noncomputable section

variable {I G F : Type*}

namespace CenterRound

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {live : Finset G}

theorem assignedGroup_iff (M : CenterRound v offer h b live) (i : I) (g : G) :
    M.assignedGroup i = some g ↔ ∃ g' : live, M.group i = some g' ∧ g'.val = g := by
  cases he : M.group i with
  | none => simp [assignedGroup, he]
  | some j => simp [assignedGroup, he]

theorem assignedGroup_unique (M : CenterRound v offer h b live) (i j : I) (g : G)
    (hi : M.assignedGroup i = some g) (hj : M.assignedGroup j = some g) : i = j := by
  obtain ⟨g₁, h₁, g₁eq⟩ := (M.assignedGroup_iff i g).mp hi
  obtain ⟨g₂, h₂, g₂eq⟩ := (M.assignedGroup_iff j g).mp hj
  have eq : g₁ = g₂ := Subtype.ext (g₁eq.trans g₂eq.symm)
  subst g₂
  exact M.group_unique i j g₁ h₁ h₂

/-- A selected feature carries its original physical group label. -/
def award (M : CenterRound v offer h b live) (i : I) : Option (G × F) :=
  (M.assignedGroup i).bind fun g => (M.feature i).map fun f => (g, f)

theorem award_eq_iff (M : CenterRound v offer h b live) (i : I) (g : G) (f : F) :
    M.award i = some (g, f) ↔ M.assignedGroup i = some g ∧ M.feature i = some f := by
  cases he : M.assignedGroup i <;> cases hf : M.feature i <;> simp [award, he, hf]

theorem award_mem [Fintype I] (M : CenterRound v offer h b live) (i : I) {g : G} {f : F}
    (mem : (g, f) ∈ (M.award i).toList) : g ∈ M.retired ∧ f ∈ offer g := by
  have ha : M.award i = some (g, f) := by
    cases he : M.award i <;> simp_all
  obtain ⟨hg, hf⟩ := (M.award_eq_iff i g f).mp ha
  refine ⟨(M.mem_retired_iff g).mpr ⟨i, hg⟩, ?_⟩
  obtain ⟨g', hgrp, hpiece⟩ := M.offered i f hf
  have he : g'.val = g := by simpa [assignedGroup, hgrp] using hg
  exact he ▸ hpiece

theorem award_groups_unique (M : CenterRound v offer h b live) {i j : I} {g : G} {f f' : F}
    (hi : (g, f) ∈ (M.award i).toList) (hj : (g, f') ∈ (M.award j).toList) : i = j := by
  have hai : M.award i = some (g, f) := by cases he : M.award i <;> simp_all
  have haj : M.award j = some (g, f') := by cases he : M.award j <;> simp_all
  exact M.assignedGroup_unique i j g ((M.award_eq_iff i g f).mp hai).1 ((M.award_eq_iff j g f').mp haj).1

theorem award_value (M : CenterRound v offer h b live) (i j : I) :
    ((M.award j).toList.map (fun pair => v i pair.2)).sum = featureValue v i (M.feature j) := by
  cases hf : M.feature j with
  | none => simp [award, hf, featureValue]
  | some f =>
    obtain ⟨g, hg, _⟩ := M.offered j f hf
    simp [award, assignedGroup, hg, hf, featureValue]

end CenterRound

variable [Fintype I]

namespace TrainingRun

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {n : ℕ} {live : Finset G}

/-- Awards indexed by the buyer, in their chronological order. -/
def awards : {k : ℕ} → {stock : Finset G} → TrainingRun v offer h b k stock → I → List (G × F)
  | _, _, .done _ => fun _ => []
  | _, _, .next M tail => fun i => (M.award i).toList ++ tail.awards i

theorem award_mem (run : TrainingRun v offer h b n live) (i : I) {g : G} {f : F}
    (mem : (g, f) ∈ run.awards i) : g ∈ live \ run.remaining ∧ f ∈ offer g := by
  induction run with
  | done _ => simp [awards] at mem
  | next M tail ih =>
    simp only [awards, List.mem_append] at mem
    rcases mem with first | later
    · obtain ⟨hr, ho⟩ := M.award_mem i first
      refine ⟨Finset.mem_sdiff.mpr ⟨M.retired_subset hr, ?_⟩, ho⟩
      intro rem
      exact (Finset.mem_sdiff.mp (tail.remaining_subset rem)).2 hr
    · obtain ⟨hg, hf⟩ := ih later
      exact ⟨Finset.mem_sdiff.mpr ⟨M.remaining_subset (Finset.mem_sdiff.mp hg).1,
        (Finset.mem_sdiff.mp hg).2⟩, hf⟩

theorem award_values (run : TrainingRun v offer h b n live) (i j : I) :
    run.values i j = ((run.awards j).map (fun pair => v i pair.2)).sum := by
  induction run with
  | done _ => simp [values, awards]
  | next M tail ih => simp [values, awards, ih, M.award_value]

private theorem head_group_not_in_tail (M : CenterRound v offer h b live)
    (tail : TrainingRun v offer h b n M.remaining) {i j : I} {g : G} {f f' : F}
    (first : (g, f) ∈ (M.award i).toList) (later : (g, f') ∈ tail.awards j) : False := by
  have hr := (M.award_mem i first).1
  have hstock := (Finset.mem_sdiff.mp (tail.award_mem j later).1).1
  exact (Finset.mem_sdiff.mp hstock).2 hr

/-- Different buyers cannot receive features from the same original group. -/
theorem award_groups_apart (run : TrainingRun v offer h b n live) {i j : I} (hne : i ≠ j)
    {g : G} {f f' : F} (hi : (g, f) ∈ run.awards i) (hj : (g, f') ∈ run.awards j) : False := by
  induction run with
  | done _ => simp [awards] at hi
  | next M tail ih =>
    simp only [awards, List.mem_append] at hi hj
    rcases hi with hif | hit <;> rcases hj with hjf | hjt
    · exact hne (M.award_groups_unique hif hjf)
    · exact head_group_not_in_tail M tail hif hjt
    · exact head_group_not_in_tail M tail hjf hit
    · exact ih hit hjt

/-- An individual buyer likewise receives at most one award from each group. -/
theorem award_groups_nodup (run : TrainingRun v offer h b n live) (i : I) :
    ((run.awards i).map Prod.fst).Nodup := by
  induction run with
  | done _ => simp [awards]
  | next M tail ih =>
    simp only [awards, List.map_append]
    refine List.Nodup.append (by cases M.award i <;> simp) ih ?_
    intro g hfirst hlater
    obtain ⟨⟨g₁, f₁⟩, h₁, rfl⟩ := List.mem_map.mp hfirst
    obtain ⟨⟨g₂, f₂⟩, h₂, he⟩ := List.mem_map.mp hlater
    change g₂ = g₁ at he
    subst g₂
    exact head_group_not_in_tail M tail h₁ h₂

end TrainingRun

namespace CenterRound.FinalChoice

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {live : Finset G}
  {M : CenterRound v offer h b live}

def award : M.FinalChoice → I → Option (G × F)
  | .ordinary _ => M.award
  | .thresholded _ result => fun i => if i ∈ result.high then M.award i else none

theorem award_retained (last : M.FinalChoice) (i : I) {g : G} {f : F}
    (mem : (g, f) ∈ (last.award i).toList) : (g, f) ∈ (M.award i).toList := by
  cases last with
  | ordinary _ => exact mem
  | thresholded _ result =>
    by_cases hi : i ∈ result.high <;> simp [award, hi] at mem
    simpa using mem

theorem award_value (last : M.FinalChoice) (i j : I) :
    ((last.award j).toList.map (fun pair => v i pair.2)).sum = last.values i j := by
  cases last with
  | ordinary _ => exact M.award_value i j
  | thresholded _ result =>
    by_cases hj : j ∈ result.high
    · simpa [award, values, hj] using M.award_value i j
    · simp [award, values, hj, featureValue]

end CenterRound.FinalChoice

namespace CompactTraining

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {n : ℕ} {live : Finset G}

def awards (R : CompactTraining v offer h b n live) (i : I) : List (G × F) :=
  R.ordinary.awards i ++ (R.output.award i).toList

theorem award_values (R : CompactTraining v offer h b n live) (i j : I) :
    R.values i j = ((R.awards j).map (fun pair => v i pair.2)).sum := by
  simp [values, awards, R.ordinary.award_values, R.output.award_value]

theorem award_mem (R : CompactTraining v offer h b n live) (i : I) {g : G} {f : F}
    (mem : (g, f) ∈ R.awards i) : g ∈ live \ R.remaining ∧ f ∈ offer g := by
  rcases List.mem_append.mp mem with early | final
  · obtain ⟨hg, hf⟩ := R.ordinary.award_mem i early
    exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hg).1,
      fun h => (Finset.mem_sdiff.mp hg).2 (R.final.remaining_subset h)⟩, hf⟩
  · obtain ⟨hg, hf⟩ := R.final.award_mem i (R.output.award_retained i final)
    exact ⟨Finset.mem_sdiff.mpr ⟨R.ordinary.remaining_subset (R.final.retired_subset hg),
      fun h => (Finset.mem_sdiff.mp h).2 hg⟩, hf⟩

private theorem early_group_not_in_final (R : CompactTraining v offer h b n live)
    {i j : I} {g : G} {f f' : F}
    (early : (g, f) ∈ R.ordinary.awards i) (final : (g, f') ∈ (R.output.award j).toList) : False := by
  have he := (Finset.mem_sdiff.mp (R.ordinary.award_mem i early).1).2
  exact he (R.final.retired_subset (R.final.award_mem j (R.output.award_retained j final)).1)

theorem award_groups_apart (R : CompactTraining v offer h b n live) {i j : I} (hne : i ≠ j)
    {g : G} {f f' : F} (hi : (g, f) ∈ R.awards i) (hj : (g, f') ∈ R.awards j) : False := by
  rcases List.mem_append.mp hi with earlyI | finalI <;> rcases List.mem_append.mp hj with earlyJ | finalJ
  · exact R.ordinary.award_groups_apart hne earlyI earlyJ
  · exact R.early_group_not_in_final earlyI finalJ
  · exact R.early_group_not_in_final earlyJ finalI
  · exact hne (R.final.award_groups_unique (R.output.award_retained i finalI) (R.output.award_retained j finalJ))

theorem award_groups_nodup (R : CompactTraining v offer h b n live) (i : I) :
    ((R.awards i).map Prod.fst).Nodup := by
  simp only [awards, List.map_append]
  refine List.Nodup.append (R.ordinary.award_groups_nodup i) (by cases R.output.award i <;> simp) ?_
  intro g he hf
  obtain ⟨⟨g₁, f₁⟩, h₁, rfl⟩ := List.mem_map.mp he
  obtain ⟨⟨g₂, f₂⟩, h₂, eq⟩ := List.mem_map.mp hf
  change g₂ = g₁ at eq
  subst g₂
  exact R.early_group_not_in_final h₁ h₂

end CompactTraining

end

end Cake.Cubic
