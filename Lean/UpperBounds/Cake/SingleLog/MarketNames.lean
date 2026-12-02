import Cake.SingleLog.MarketRun

/-! A fractional seed is often indexed by the current holder rather than by the
original label. Reindexing preserves the entire physical market assertion,
including the envelopes for observers outside this market. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Matching
open Classical
noncomputable section
variable {n : ℕ}

def byHolder (s : Market n) : Market n := { s with
  label := s.incumbent.toEmbedding.trans s.label
  fixed := fun j => s.fixed (s.incumbent j)
  graph := fun i j => s.graph i (s.incumbent j)
  incumbent := Equiv.refl _ }

theorem holder_sheet (s : Market n) {A : Type*} [AddCommMonoid A] (w : Content A) :
    (byHolder s).sheet w = s.sheet w := by
  unfold Market.sheet
  exact congrArg (· + w.cells s.bank) (Equiv.sum_comp s.incumbent (fun i => w.cells (s.fixed i)))

theorem holder_ready (s : Market n) (v : Fin n → Valuation) (old : Eligible v s) :
    Eligible v (byHolder s) :=
  ⟨fun j => old.fixedSound (s.incumbent j),old.bankSound,old.feasible,fun i j e => old.near i (s.incumbent j) e,
    fun i z j e => old.nullFavorite i z (s.incumbent j) e,
    fun x => (holder_sheet s (atPoint x)).trans_le (old.disjoint x)⟩

theorem holder_correct (s : Market n) (v : Fin n → Valuation) (X : Allocation (Fin n))
    (ok : Market.Correct v (byHolder s) X) : Market.Correct v s X := by
  obtain ⟨geom,M,feasible,env,favorite⟩ := ok
  let final := M.trans s.incumbent
  have inv (i : Fin s.k) : final.symm (s.incumbent i) = M.symm i := by
    change M.symm (s.incumbent.symm (s.incumbent i)) = M.symm i
    rw [s.incumbent.symm_apply_apply]
  refine ⟨⟨geom.bounded,geom.merged,geom.separate,fun z => (geom.conserves z).trans (holder_sheet s _)⟩,
    final,feasible,?_,?_⟩
  · intro w j
    change (byValue w).cells (s.fixed j) ≤ bundleValue w (X (s.buyer (final.symm j))) ∧
      bundleValue w (X (s.buyer (final.symm j))) ≤ (byValue w).cells (s.fixed j) + (byValue w).cells s.bank
    obtain ⟨i,rfl⟩ := s.incumbent.surjective j
    rw [inv]; exact env w i
  · intro i j edge
    change bundleValue (s.localValues v i) (X (s.buyer (final.symm j))) ≤
      bundleValue (s.localValues v i) (X (s.buyer i))
    obtain ⟨l,rfl⟩ := s.incumbent.surjective j
    rw [inv]; exact favorite i l edge

theorem holder_potential (s : Market n) : GraphPotential.potential (byHolder s) = GraphPotential.potential s := by
  apply le_antisymm
  · exact GraphPotential.relabel_le (Equiv.refl _) s.incumbent (fun _ _ e => e)
  · apply GraphPotential.relabel_le (s:=byHolder s) (t:=s) (Equiv.refl _) s.incumbent.symm
    intro i j e
    change s.graph i (s.incumbent (s.incumbent.symm j))
    rwa [s.incumbent.apply_symm_apply]
end
end Cake.SingleLog.Markets
