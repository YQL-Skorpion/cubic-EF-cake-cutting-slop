import Cake.Cubic.RenderLedger
import Cake.NearCubic.MeasureAgreement

/-! A protected recursive allocation can be joined directly to the priced
chart ledger. Observers outside the child need only the recorded value of
the entire child bank, even if their values inside it were never queried. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Spatial NearCubic.Stage.Market MeasureTheory Set
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

private theorem mass_of_stock (v : Valuation) (C : List (Cell n)) (sparse : ∀ x, (atPoint x).cells C ≤ 1) :
    (byValue v).cells C = v.measure.real (⋃ t ∈ stockPieces C, Ico t.1 t.2) := by
  rw [← stock_mass C sparse v]
  apply bundleValue_eq_measure
  intro t ht u hu different
  exact (render _ _).2.separate ht hu (.inr different)

/-- Point-count domination of charts implies value domination, independent
of the ordering of components in either chart. -/
theorem chart_value_le_of_pointCounts (v : Valuation) (A B : List (Cell n))
    (bsparse : ∀ x, (atPoint x).cells B ≤ 1)
    (sub : ∀ x, (atPoint x).cells A ≤ (atPoint x).cells B) :
    (byValue v).cells A ≤ (byValue v).cells B := by
  have asparse (x : ℝ) : (atPoint x).cells A ≤ 1 := (sub x).trans (bsparse x)
  rw [mass_of_stock v A asparse, mass_of_stock v B bsparse]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x member
  simp only [mem_iUnion] at member ⊢
  obtain ⟨t, ht, tx⟩ := member
  have hitA : 0 < pointCount (stockPieces A) x := Finset.card_pos.mpr
    ⟨t, Finset.mem_filter.mpr ⟨ht, tx⟩⟩
  have hitB : 0 < pointCount (stockPieces B) x := by
    rw [stock_points _ bsparse]
    rw [stock_points _ asparse] at hitA
    exact hitA.trans_le (sub x)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hitB
  exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩

private theorem cells_value_nonneg (v : Valuation) (C : List (Cell n)) : 0 ≤ (byValue v).cells C := by
  induction C with
  | nil => rfl
  | cons c rest ih =>
    change 0 ≤ v.mass _ _ + (byValue v).cells rest
    exact add_nonneg (v.mass_nonneg ..) ih

/-- Endow the smaller side with its child allocation. The parent and child
ledger equations yield exact coverage, while the old margin bounds every
outside agent's potential envy of the award to an inside agent. -/
theorem completeProtectedLedger (v : I → Valuation) (parent child : I → List (Cell n))
    (bank : List (Cell n)) (inside : I → Prop) (scale : I → ℝ) (d : ℝ)
    (positive : ∀ i, 0 < scale i)
    (parentSheet : ∀ x, (∑ i, (atPoint x).cells (parent i)) + (atPoint x).cells bank =
      if x ∈ Ico (0 : ℝ) 1 then 1 else 0)
    (childSheet : ∀ x, (∑ i, (atPoint x).cells (child i)) = (atPoint x).cells bank)
    (childInside : ∀ i, ¬inside i → child i = [])
    (parentFair : ∀ i j, (byValue (v i)).cells (parent j) ≤ (byValue (v i)).cells (parent i))
    (childFair : ∀ i j, inside i → inside j →
      (byValue (v i)).cells (child j) ≤ (byValue (v i)).cells (child i))
    (margin : ∀ i j, ¬inside i → inside j → d ≤ scale i *
      ((byValue (v i)).cells (parent i) - (byValue (v i)).cells (parent j)))
    (small : ∀ i, ¬inside i → scale i * (byValue (v i)).cells bank ≤ d) :
    let allocation := renderLedger (fun i => parent i ++ child i)
    Complete allocation ∧ IsEnvyFree v allocation := by
  have cover : CoversCakeOnce (fun i => parent i ++ child i) := by
    intro x
    simp only [Content.cells_append, Finset.sum_add_distrib, childSheet x, parentSheet x]
  have bankSparse (x : ℝ) : (atPoint x).cells bank ≤ 1 := by
    have sheet := parentSheet x
    split at sheet <;> omega
  have grantBound (i j : I) : (byValue (v i)).cells (child j) ≤ (byValue (v i)).cells bank := by
    apply chart_value_le_of_pointCounts _ _ _ bankSparse
    intro x
    rw [← childSheet x]
    exact Finset.single_le_sum (f := fun i => (atPoint x).cells (child i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  apply renderLedger_envyFree v cover
  intro i j
  simp only [Content.cells_append]
  have earlier := parentFair i j
  by_cases hi : inside i <;> by_cases hj : inside j
  · exact add_le_add earlier (childFair i j hi hj)
  · rw [childInside j hj, Content.cells_nil]
    linarith only [earlier, cells_value_nonneg (v i) (child i)]
  · rw [childInside i hi, Content.cells_nil]
    have additional : (byValue (v i)).cells (child j) ≤
        (byValue (v i)).cells (parent i) - (byValue (v i)).cells (parent j) :=
      le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (grantBound i j) (positive i).le).trans
        ((small i hi).trans (margin i j hi hj))) (positive i)
    linarith only [additional]
  · simp only [childInside i hi, childInside j hj, Content.cells_nil, add_zero]
    exact earlier

end
end Cake.Cubic
