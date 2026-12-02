import Cake.NearCubic.Pending
import Cake.NearCubic.StageMarketRetire

/-! A provisional allocation fixes stocks and reserves a newly calibrated
bank. Its arithmetic need not yet be near-favorite in that reserve's units.
The all-observer envelope lifts a later, actually funded, retirement or
division to the parent market. -/
namespace Cake.NearCubic.Stage.Market
noncomputable section
open Classical Physical Finset Matching Certificates
open scoped BigOperators
variable {n : ℕ} {s : Market n}

structure Placement (s : Market n) where
  grants : Fin s.k → Stock s.k
  reserve : Stock s.k

namespace Placement

def market (z : Placement s) : Market n := {s with
  fixed := fun j => s.fixed j ++ z.grants j, bank := z.reserve}

def Flow (z : Placement s) {A : Type*} [AddCommMonoid A] (w : Content A) :=
  (∑ j,w.cells (z.grants j))+w.cells z.reserve=w.cells s.bank

theorem sheet (z : Placement s) {A : Type*} [AddCommMonoid A] (w : Content A) (flow : z.Flow w) :
    z.market.sheet w=s.sheet w := by
  change (∑ j,w.cells (s.fixed j ++ z.grants j))+w.cells z.reserve = _
  simp only [Content.cells_append,sum_add_distrib,add_assoc,Market.sheet]
  exact congrArg ((∑ j,w.cells (s.fixed j))+·) flow

theorem correct (z : Placement s) (v : Fin n → Valuation) (X : Allocation (Fin n))
    (geometry : ∀ q, z.Flow (atPoint q)) (values : ∀ w, z.Flow (byValue w))
    (child : Correct v z.market X) : Correct v s X := by
  obtain ⟨geom,M,feas,env,fav⟩ := child
  refine ⟨⟨geom.bounded,geom.merged,geom.separate,fun q => (geom.conserves q).trans (z.sheet _ (geometry q))⟩,
    M,feas,?_,fav⟩
  intro w j
  obtain ⟨lo,hi⟩ := env w j
  change (byValue w).cells (s.fixed j ++ z.grants j) ≤ _ at lo
  change _ ≤ (byValue w).cells (s.fixed j ++ z.grants j)+(byValue w).cells z.reserve at hi
  rw [Content.cells_append] at lo hi
  have part := single_le_sum (s := univ) (f := fun j => (byValue w).cells (z.grants j))
    (fun _ _ => content_nonneg _ _) (mem_univ j)
  have flow := values w
  unfold Flow at flow
  refine ⟨(le_add_of_nonneg_right (content_nonneg w _)).trans lo,hi.trans ?_⟩
  linarith

theorem fixed_sound (z : Placement s) (v : Fin n → Valuation) (old : ∀ j, Sound (s.localValues v) (s.fixed j))
    (grants : ∀ j, Sound (s.localValues v) (z.grants j)) (j : Fin s.k) :
    Sound (z.market.localValues v) (z.market.fixed j) := by
  intro c hc; rcases List.mem_append.mp hc with h|h
  · exact old j c h
  · exact grants j c h

end Placement

theorem afterPay_pending (s : Market n) (v : Fin n → Valuation)
    (fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j))
    (bankPositive : ∀ i, 0<total i s.bank) (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1)
    {D : Fin s.k → Fin s.k → Prop} {M : Equiv.Perm (Fin s.k)} {out : Grants s.k}
    {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph D s.fixedAmount M (tolerance s.k) h (out,none)) :
    Pending v (s.afterPay out D M) := by
  obtain ⟨d,stays,pos,near,safe⟩ := paid
  constructor
  · intro j c hc i
    rcases List.mem_append.mp hc with before|after
    · exact fixedSound j c before i
    · exact grant_sound d j c after i
  · exact d.ledger.2
  · exact fun _ i => (pos i).1
  · exact stays
  · intro i j edge
    rw [afterPay_amount s D M i j (bankPositive i),afterPay_amount s D M i _ (bankPositive i)]
    exact near i j edge
  · intro q; rw [afterPay_sheet s d D M]; exact disjoint q

end
end Cake.NearCubic.Stage.Market
