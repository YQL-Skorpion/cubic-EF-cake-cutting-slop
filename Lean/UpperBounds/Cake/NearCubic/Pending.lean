import Cake.NearCubic.StageMarket

/-! State invariant before testing whether a graph admits an immediate
elementary continuation. A paid step may instead require a physical
component split. -/
namespace Cake.NearCubic.Stage.Market
open Physical Matching Certificates

structure Pending {n : ℕ} (v : Fin n → Valuation) (s : Market n) : Prop where
  fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j)
  bankSound : Sound (s.localValues v) s.bank
  bankPositive : 1<s.k → ∀ i, 0<total i s.bank
  feasible : Feasible s.graph s.incumbent
  near : NearFavorite s.graph s.fixedAmount s.incumbent (tolerance s.k)
  disjoint : ∀ x : ℝ, s.sheet (atPoint x) ≤ 1

theorem Ready.pending {n : ℕ} {v : Fin n → Valuation} {s : Market n} (r : Ready v s) : Pending v s :=
  ⟨r.fixedSound,r.bankSound,r.bankPositive,r.feasible,r.near,r.disjoint⟩

theorem Pending.ready {n : ℕ} {v : Fin n → Valuation} {s : Market n}
    (p : Pending v s) (e : Elementary s.graph) : Ready v s :=
  ⟨p.fixedSound,p.bankSound,p.bankPositive,p.feasible,p.near,e,p.disjoint⟩

end Cake.NearCubic.Stage.Market
