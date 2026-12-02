import Cake.NearCubic.StageMarketStop
import Cake.NearCubic.StageMarketRetire

/-! Conclude a market of arbitrary size from an actual allocation of its
bank and a feasible matching of true open favorites. Every buyer's final
bundle is rendered as maximal half-open intervals in the global cake. -/
namespace Cake.NearCubic.Stage.Market
open Classical Finset Physical Matching Certificates Spatial
open scoped BigOperators
noncomputable section
variable {n : ℕ} (s : Market n)

def exactStock (grant : Fin s.k → Stock s.k) (j : Fin s.k) := s.fixed j ++ grant j

def exactAllocation (M : Equiv.Perm (Fin s.k)) (grant : Fin s.k → Stock s.k) : Allocation (Fin n) := fun x =>
  if h : ∃ i,s.buyer i=x then stockPieces (s.exactStock grant (M (Classical.choose h))) else ∅

theorem exactAllocation_at (M : Equiv.Perm (Fin s.k)) (grant : Fin s.k → Stock s.k) (i : Fin s.k) :
    s.exactAllocation M grant (s.buyer i) = stockPieces (s.exactStock grant (M i)) := by
  have h : ∃ j,s.buyer j=s.buyer i := ⟨i,rfl⟩
  unfold exactAllocation; rw [dif_pos h,s.buyer.injective (Classical.choose_spec h)]

theorem exact_correct_of_disjoint (v : Fin n → Valuation) (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1)
    (M : Equiv.Perm (Fin s.k)) (grant : Fin s.k → Stock s.k) (feas : Feasible s.graph M)
    (geom : ∀ x, (∑ j, (atPoint x).cells (grant j))=(atPoint x).cells s.bank)
    (flow : ∀ w : Valuation, (∑ j, (byValue w).cells (grant j))=(byValue w).cells s.bank)
    (fav : ∀ i j, s.graph i j → (byValue (s.localValues v i)).cells (s.exactStock grant j) ≤
      (byValue (s.localValues v i)).cells (s.exactStock grant (M i))) :
    Correct v s (s.exactAllocation M grant) := by
  have all (x) : (∑ j, (atPoint x).cells (s.exactStock grant j)) = s.sheet (atPoint x) := by
    simp only [exactStock,Content.cells_append,sum_add_distrib,geom,sheet]
  have sparse j x : (atPoint x).cells (s.exactStock grant j) ≤ 1 :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ((all x).le.trans (disjoint x))
  have count (i x) : pointCount (s.exactAllocation M grant (s.buyer i)) x =
      (atPoint x).cells (s.exactStock grant (M i)) := by rw [exactAllocation_at,stock_points _ (sparse _)]
  have mass (w : Valuation) (i) : bundleValue w (s.exactAllocation M grant (s.buyer i)) =
      (byValue w).cells (s.exactStock grant (M i)) := by rw [exactAllocation_at,stock_mass _ (sparse _)]
  have summed (x) : (∑ i,pointCount (s.exactAllocation M grant (s.buyer i)) x) = s.sheet (atPoint x) := by
    simp_rw [count]; exact (Equiv.sum_comp M _).trans (all x)
  refine ⟨⟨?_,?_,?_,summed⟩,M,feas,?_,?_⟩
  · intro i t ht; rw [exactAllocation_at] at ht; exact (render _ _).2.bounds ht
  · intro i t u ht hu; rw [exactAllocation_at] at ht hu; exact (render _ _).2.merged ht hu
  · intro i t j u ht hu diff
    by_cases eq : i=j
    · subst j; rw [exactAllocation_at] at ht hu
      exact (render _ _).2.separate ht hu (Or.inr (diff.resolve_left (not_not_intro rfl)))
    · apply Set.disjoint_left.mpr; intro x tx ux
      let f := fun i => pointCount (s.exactAllocation M grant (s.buyer i)) x
      have a : 1 ≤ f i := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,tx⟩⟩
      have b : 1 ≤ f j := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,ux⟩⟩
      have h := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := univ) (f := f) (subset_univ _)
          (fun k _ _ => Nat.zero_le _)
      simp [eq] at h
      have cap : (∑ z,f z)≤1 := (summed x).le.trans (disjoint x)
      omega
  · intro w j; rw [mass,M.apply_symm_apply,exactStock,Content.cells_append]
    have g := (single_le_sum (s := univ) (f := fun z => (byValue w).cells (grant z))
      (fun z _ => content_nonneg _ _) (mem_univ j)).trans (flow w).le
    exact ⟨le_add_of_nonneg_right (content_nonneg _ _),add_le_add_right g _⟩
  · intro i j edge; rw [mass,mass,M.apply_symm_apply]; exact fav _ _ edge

theorem exact_correct (v : Fin n → Valuation) (ok : Ready v s)
    (M : Equiv.Perm (Fin s.k)) (grant : Fin s.k → Stock s.k) (feas : Feasible s.graph M)
    (geom : ∀ x, (∑ j, (atPoint x).cells (grant j))=(atPoint x).cells s.bank)
    (flow : ∀ w : Valuation, (∑ j, (byValue w).cells (grant j))=(byValue w).cells s.bank)
    (fav : ∀ i j, s.graph i j → (byValue (s.localValues v i)).cells (s.exactStock grant j) ≤
      (byValue (s.localValues v i)).cells (s.exactStock grant (M i))) :
    Correct v s (s.exactAllocation M grant) :=
  s.exact_correct_of_disjoint v ok.disjoint M grant feas geom flow fav

end
end Cake.NearCubic.Stage.Market
