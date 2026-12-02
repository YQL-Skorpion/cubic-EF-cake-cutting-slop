import Cake.NearCubic.StageMarketStop

/-! Turn the final priced chart ledger into one ordinary allocation.
Pointwise conservation in the chart programs gives a complete partition;
coalescing each share preserves its value to every observer. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Spatial NearCubic.Stage.Market Set
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

def renderLedger (ledger : I → List (Cell n)) : Allocation I := fun i => stockPieces (ledger i)

def CoversCakeOnce (ledger : I → List (Cell n)) : Prop :=
  ∀ x : ℝ, (∑ i, (atPoint x).cells (ledger i)) = if x ∈ Ico (0 : ℝ) 1 then 1 else 0

theorem CoversCakeOnce.sparse {ledger : I → List (Cell n)} (cover : CoversCakeOnce ledger) (i : I) (x : ℝ) :
    (atPoint x).cells (ledger i) ≤ 1 := by
  have atMost : (atPoint x).cells (ledger i) ≤ ∑ j, (atPoint x).cells (ledger j) :=
    Finset.single_le_sum (f := fun j => (atPoint x).cells (ledger j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [cover x] at atMost
  split at atMost <;> omega

theorem renderLedger_value {ledger : I → List (Cell n)} (cover : CoversCakeOnce ledger)
    (v : Valuation) (i : I) : bundleValue v (renderLedger ledger i) = (byValue v).cells (ledger i) :=
  stock_mass (ledger i) (cover.sparse i) v

theorem renderLedger_complete {ledger : I → List (Cell n)} (cover : CoversCakeOnce ledger) :
    Complete (renderLedger ledger) := by
  let X := renderLedger ledger
  have count (i : I) (x : ℝ) : pointCount (X i) x = (atPoint x).cells (ledger i) :=
    stock_points _ (cover.sparse i) x
  have sheet (x : ℝ) : (∑ i, pointCount (X i) x) = if x ∈ Ico (0 : ℝ) 1 then 1 else 0 := by
    simp_rw [count]
    exact cover x
  have countPositive {i : I} {t : ℝ × ℝ} {x : ℝ} (member : t ∈ X i) (inside : x ∈ Ico t.1 t.2) :
      0 < pointCount (X i) x := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨member, inside⟩⟩
  constructor
  · intro i t mem
    exact (render _ _).2.bounds mem
  · intro x hx
    have positive : 0 < ∑ i, pointCount (X i) x := by simp [sheet, hx]
    have found : ∃ i, 0 < pointCount (X i) x := by
      by_contra! none
      have zero (i : I) : pointCount (X i) x = 0 := Nat.eq_zero_of_le_zero (none i)
      simp [zero] at positive
    obtain ⟨i, hi⟩ := found
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hi
    exact ⟨i, t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
  · intro i t j u ht hu distinct
    by_cases same : i = j
    · subst j
      exact (render _ _).2.separate ht hu (.inr (distinct.resolve_left (by simp)))
    · apply Set.disjoint_left.mpr
      intro x htx hux
      have posi := countPositive ht htx
      have posj := countPositive hu hux
      have two : pointCount (X i) x + pointCount (X j) x ≤ ∑ b, pointCount (X b) x := by
        simpa only [Finset.sum_pair same] using
          (Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset I))
            (t := Finset.univ) (f := fun b => pointCount (X b) x)
            (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
      rw [sheet] at two
      split at two <;> omega
  · intro i t u ht hu
    exact (render _ _).2.merged ht hu

theorem renderLedger_envyFree (v : I → Valuation) {ledger : I → List (Cell n)} (cover : CoversCakeOnce ledger)
    (fair : ∀ i j, (byValue (v i)).cells (ledger j) ≤ (byValue (v i)).cells (ledger i)) :
    Complete (renderLedger ledger) ∧ IsEnvyFree v (renderLedger ledger) := by
  refine ⟨renderLedger_complete cover, fun i j => ?_⟩
  rw [renderLedger_value cover, renderLedger_value cover]
  exact fair i j

end
end Cake.Cubic
