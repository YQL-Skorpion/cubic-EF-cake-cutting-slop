import Cake.Cubic.TrainMenusCenters

/-! The combined training awards remain disjoint across centers and retain
the exact value table from their recorded physical features. -/

namespace Cake.Cubic.CompactCenters

open Credits Finset
open scoped Classical

noncomputable section

variable {I G F : Type*} [Fintype I]
  {v : I → F → ℝ} {offers : I → G → Finset F} {b : ℝ} {rounds : ℕ}
  {centers : List I} {live : Finset G}

def awards : {cs : List I} → {stock : Finset G} →
    CompactCenters v offers b rounds cs stock → I → List (G × F)
  | _, _, .done _ => fun _ => []
  | _, _, .next C tail => fun i => C.awards i ++ tail.awards i

theorem award_values (R : CompactCenters v offers b rounds centers live) (i j : I) :
    R.values i j = ((R.awards j).map (fun pair => v i pair.2)).sum := by
  induction R with
  | done _ => simp [values, awards]
  | next C tail ih => simp [values, awards, C.award_values, ih]

theorem award_mem (R : CompactCenters v offers b rounds centers live) (i : I) {g : G} {f : F}
    (mem : (g, f) ∈ R.awards i) :
    g ∈ live \ R.remaining ∧ ∃ S ∈ R.snapshots, f ∈ offers S.center g := by
  induction R with
  | done _ => simp [awards] at mem
  | @next h hs live C tail ih =>
    simp only [awards, List.mem_append] at mem
    rcases mem with first | later
    · obtain ⟨hg, hf⟩ := C.award_mem i first
      refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hg).1, ?_⟩, ?_⟩
      · intro hr
        exact (Finset.mem_sdiff.mp hg).2 (tail.remaining_subset hr)
      · exact ⟨⟨h, live, C⟩, List.mem_cons_self, hf⟩
    · obtain ⟨hg, S, hs, hf⟩ := ih later
      exact ⟨Finset.mem_sdiff.mpr ⟨C.remaining_subset (Finset.mem_sdiff.mp hg).1,
        (Finset.mem_sdiff.mp hg).2⟩, S, List.mem_cons_of_mem _ hs, hf⟩

private theorem first_group_not_in_tail {h : I} (C : CompactTraining v (offers h) h b rounds live)
    (tail : CompactCenters v offers b rounds centers C.remaining) {i j : I} {g : G} {f f' : F}
    (first : (g, f) ∈ C.awards i) (later : (g, f') ∈ tail.awards j) : False :=
  (Finset.mem_sdiff.mp (C.award_mem i first).1).2 (Finset.mem_sdiff.mp (tail.award_mem j later).1).1

theorem award_groups_apart (R : CompactCenters v offers b rounds centers live) {i j : I} (hne : i ≠ j)
    {g : G} {f f' : F} (hi : (g, f) ∈ R.awards i) (hj : (g, f') ∈ R.awards j) : False := by
  induction R with
  | done _ => simp [awards] at hi
  | next C tail ih =>
    simp only [awards, List.mem_append] at hi hj
    rcases hi with hif | hit <;> rcases hj with hjf | hjt
    · exact C.award_groups_apart hne hif hjf
    · exact first_group_not_in_tail C tail hif hjt
    · exact first_group_not_in_tail C tail hjf hit
    · exact ih hit hjt

theorem award_groups_nodup (R : CompactCenters v offers b rounds centers live) (i : I) :
    ((R.awards i).map Prod.fst).Nodup := by
  induction R with
  | done _ => simp [awards]
  | next C tail ih =>
    simp only [awards, List.map_append]
    refine List.Nodup.append (C.award_groups_nodup i) ih ?_
    intro g hfirst hlater
    obtain ⟨⟨g₁, f₁⟩, h₁, rfl⟩ := List.mem_map.mp hfirst
    obtain ⟨⟨g₂, f₂⟩, h₂, he⟩ := List.mem_map.mp hlater
    change g₂ = g₁ at he
    subst g₂
    exact first_group_not_in_tail C tail h₁ h₂

end

end Cake.Cubic.CompactCenters
