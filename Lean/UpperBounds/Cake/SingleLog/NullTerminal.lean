import Cake.SingleLog.MarketSteps
import Cake.NearCubic.StageMarketExact

/-! A fully null child can finish immediately, at any population. Give the
entire residual bank to one label. Every buyer keeps the same open favorite;
all external observers retain the physical containment guarantees. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Dialogue Finset
noncomputable section
open Classical
variable {n : ℕ}

def nullGrant (s : Market n) (j : Fin s.k) : Stock s.k :=
  if j = ⟨0,s.positive⟩ then s.bank else []

theorem nullGrant_flow (s : Market n) {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ j, w.cells (nullGrant s j)) = w.cells s.bank := by
  let first : Fin s.k := ⟨0,s.positive⟩
  rw [Finset.sum_eq_single first]
  · simp [nullGrant,first]
  · intro j _ other; simp [nullGrant,show j ≠ ⟨0,s.positive⟩ from other,Content.cells,Content.chart]
  · simp

theorem null_terminal (b : ℕ) (f : Program n) (v : Fin n → Valuation) (s : Market n) (ok : Eligible v s)
    (zero : ∀ i, total i s.bank=0) (ρ : ℝ) (base fee : ℕ) :
    Checks b f v ρ base fee (ordinary s) (.done (s.exactAllocation s.incumbent (nullGrant s))) 0 := by
  have never (i j : Fin s.k) : (byValue (s.localValues v i)).cells (nullGrant s j) = 0 := by
    unfold nullGrant
    split
    · exact (cells_actual ok.bankSound i).trans (zero i)
    · rfl
  refine ⟨s.exact_correct_of_disjoint v ok.disjoint _ _ ok.feasible (fun x => nullGrant_flow s _)
    (fun w => nullGrant_flow s _) ?_,s.positive,GraphPotential.positive _ ok.feasible,rfl,Nat.zero_le _⟩
  intro i j edge
  simp only [Market.exactStock,Content.cells_append,never,add_zero]
  rw [cells_actual (ok.fixedSound j) i,cells_actual (ok.fixedSound (s.incumbent i)) i]
  exact ok.nullFavorite i (zero i) j edge

end
end Cake.SingleLog.Markets
