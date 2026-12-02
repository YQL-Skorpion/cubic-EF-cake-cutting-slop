import Cake.SingleLog.Deterministic

/-! Read the returned finite interval lists as a literal partition of [0,1].
Give the null endpoint 1 to the first buyer. The interval sums in the
protocol then equal each agent's measure of her actual set. -/
namespace Cake.SingleLog
open NearCubic MeasureTheory Set Classical
noncomputable section

def intervalShare {ι : Type*} (X : Allocation ι) (i : ι) : Set ℝ :=
  ⋃ t ∈ X i, Ico t.1 t.2

def closedShare {ι : Type*} (X : Allocation ι) (first i : ι) : Set ℝ :=
  intervalShare X i ∪ (if i=first then {1} else ∅)

theorem closed_partition {ι : Type*} (X : Allocation ι) (first : ι) (complete : Complete X) :
    (⋃ i, closedShare X first i)=Icc (0:ℝ) 1 ∧
    Pairwise (fun i j => Disjoint (closedShare X first i) (closedShare X first j)) ∧
    ∀ (v : Valuation) i, v.measure.real (closedShare X first i)=bundleValue v (X i) := by
  have inside {i x} (h : x∈intervalShare X i) : x∈Ico (0:ℝ) 1 := by
    obtain ⟨t,ht,mem⟩ := Set.mem_iUnion₂.mp h
    exact ⟨(complete.bounded i t ht).1.trans mem.1,mem.2.trans_le (complete.bounded i t ht).2.2⟩
  have memEnd (i : ι) (x : ℝ) : x∈(if i=first then ({1} : Set ℝ) else ∅) ↔ i=first ∧ x=1 := by
    by_cases h : i=first <;> simp [h]
  constructor
  · ext x; constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      rcases h with h | h
      · exact ⟨(inside h).1,(inside h).2.le⟩
      · rw [(memEnd i x).mp h |>.2]; exact ⟨zero_le_one,le_rfl⟩
    · intro h
      rcases h.2.eq_or_lt with atRight | below
      · exact mem_iUnion.mpr ⟨first,Or.inr ((memEnd first x).mpr ⟨rfl,atRight⟩)⟩
      · obtain ⟨i,t,ht,hx⟩ := complete.covers x ⟨h.1,below⟩
        exact mem_iUnion.mpr ⟨i,Or.inl (mem_iUnion₂.mpr ⟨t,ht,hx⟩)⟩
  constructor
  · intro i j ij; apply Set.disjoint_left.mpr; intro x hi hj
    rcases hi with a | a <;> rcases hj with b | b
    · obtain ⟨t,ht,xt⟩ := mem_iUnion₂.mp a
      obtain ⟨u,hu,xu⟩ := mem_iUnion₂.mp b
      exact Set.disjoint_left.mp (complete.separate i t j u ht hu (Or.inl ij)) xt xu
    · exact (inside a).2.ne ((memEnd j x).mp b).2
    · exact (inside b).2.ne ((memEnd i x).mp a).2
    · exact ij (((memEnd i x).mp a).1.trans ((memEnd j x).mp b).1.symm)
  · intro v i
    have val : v.measure.real (intervalShare X i)=bundleValue v (X i) := by
      rw [intervalShare,measureReal_biUnion_finset]
      · exact Finset.sum_congr rfl (fun t _ => measureReal_congr Ico_ae_eq_Ioc)
      · exact fun t ht u hu hne => complete.separate i t i u ht hu (Or.inr hne)
      · exact fun _ _ => measurableSet_Ico
    by_cases h : i=first
    · rw [closedShare,if_pos h,measureReal_union]
      · simpa only [measureReal_def,measure_singleton,ENNReal.toReal_zero,add_zero] using val
      · exact Set.disjoint_left.mpr fun x hx endpt => (inside hx).2.ne endpt
      · exact measurableSet_singleton _
    · simpa [closedShare,h] using val

end
end Cake.SingleLog
