import Cake.NearCubic.OnCake

/-! Interpret a protocol output as a literal partition of the closed cake.
The distinguished owner receives the endpoint 1, possibly as a singleton
interval. All valuations give it measure zero. -/
namespace Cake.NearCubic
open Set MeasureTheory
noncomputable section
variable {I : Type*} [DecidableEq I]

def covered (X : Allocation I) (i : I) : Set ℝ := ⋃ t ∈ X i, Ico t.1 t.2

def closedShare (X : Allocation I) (owner i : I) : Set ℝ :=
  covered X i ∪ if i=owner then {1} else ∅

private theorem covered_in {X : Allocation I} (good : Complete X) (i : I) :
    covered X i ⊆ Ico (0:ℝ) 1 := by
  intro x h
  obtain ⟨t,ht,mem⟩ : ∃ t ∈ X i, x∈Ico t.1 t.2 := by simpa only [covered,Set.mem_iUnion,exists_prop] using h
  have b := good.bounded i t ht
  exact ⟨b.1.trans mem.1,mem.2.trans_le b.2.2⟩

theorem closed_partition {X : Allocation I} (good : Complete X) (owner : I) :
    (∀ i, closedShare X owner i ⊆ Icc (0:ℝ) 1) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∃! i, x∈closedShare X owner i := by
  constructor
  · intro i x mem
    rcases mem with main | endpoint
    · have h := covered_in good i main; exact ⟨h.1,h.2.le⟩
    · split at endpoint
      · have e : x=1 := endpoint; subst x; norm_num
      · exact False.elim endpoint
  · intro x hx
    rcases hx.2.eq_or_lt with rfl|lt
    · refine ⟨owner,Or.inr (by simp),?_⟩
      intro j mem
      rcases mem with main | endpoint
      · exact ((lt_irrefl _) (covered_in good j main).2).elim
      · by_contra h; simp [h] at endpoint
    · obtain ⟨i,t,ht,inside⟩ := good.covers x ⟨hx.1,lt⟩
      refine ⟨i,Or.inl (by simpa only [covered,Set.mem_iUnion,exists_prop] using (show ∃ t∈X i, x∈Ico t.1 t.2 from ⟨t,ht,inside⟩)),?_⟩
      intro j mem
      rcases mem with main | endpoint
      · obtain ⟨u,hu,hin⟩ : ∃ u ∈ X j, x∈Ico u.1 u.2 := by simpa only [covered,Set.mem_iUnion,exists_prop] using main
        by_contra diff
        exact Set.disjoint_left.mp (good.separate j u i t hu ht (.inl diff)) hin inside
      · split at endpoint
        · have eq : x=1 := endpoint
          exact (lt.ne eq).elim
        · exact False.elim endpoint

theorem closed_value {X : Allocation I} (good : Complete X) (v : Valuation) (owner j : I) :
    v.measure.real (closedShare X owner j) = bundleValue v (X j) := by
  have eq := bundleValue_eq_measure v (X j)
    (fun a ha b hb ne => good.separate j a j b ha hb (.inr ne))
  change _ = v.measure.real (covered X j) at eq
  rw [eq]; unfold closedShare
  by_cases h : j=owner
  · rw [if_pos h,measureReal_union _ (measurableSet_singleton _) (measure_ne_top _ _) (measure_ne_top _ _)]
    · simp [MeasureTheory.Measure.real]
    · exact Set.disjoint_singleton_right.mpr (fun mem => (lt_irrefl _) (covered_in good j mem).2)
  · simp [h]

theorem closed_envy_free {X : Allocation I} (good : Complete X) (v : I → Valuation)
    (fair : IsEnvyFree v X) (owner i j : I) :
    (v i).measure.real (closedShare X owner j) ≤ (v i).measure.real (closedShare X owner i) := by
  rw [closed_value good,closed_value good]; exact fair i j

end
end Cake.NearCubic
