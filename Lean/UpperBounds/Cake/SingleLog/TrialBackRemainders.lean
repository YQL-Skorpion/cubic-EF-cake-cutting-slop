import Cake.SingleLog.TrialBackPlacement
import Cake.SingleLog.MarketSteps

/-! Park every cropped withdrawal remainder on a prescribed retained label
and keep all prefixes in the new bank. This covers both nonflat and null
outcomes of the post-withdrawal calculation. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Withdrawals TwoTrial
open Cake.SingleLog.Markets Finset
noncomputable section
variable {n : ℕ}

def withdrawalParts {k : ℕ} (C : Stock k) (f : Fin k → Outcome k) : Option (Fin k) → Stock k
  | none => C
  | some j => (f j).left

theorem withdrawal_parts_sum {k : ℕ} (C : Stock k) (f : Fin k → Outcome k)
    {A : Type} [AddCommMonoid A] (w : Content A) :
    (∑ a,w.cells (withdrawalParts C f a))=w.cells (depositStock C f) := by
  rw [Fintype.sum_option,depositStock,w.cells_append,w.cells_collect]
  rfl

theorem withdrawal_parts_amount {k : ℕ} (C : Stock k) (f : Fin k → Outcome k) (i : Fin k) :
    (∑ a,total i (withdrawalParts C f a))=total i (depositStock C f) := by
  rw [Fintype.sum_option,deposit_total]
  rfl

def putRemainders (s : Market n) (C : Stock s.k) (rest : Fin s.k → Stock s.k)
    (f : Fin s.k → Outcome s.k) (M : Equiv.Perm (Fin s.k)) : Market.Placement s :=
  ⟨fun j => rest j ++ (f (M j)).right,depositStock C f⟩

theorem remainders_checked (s : Market n) (v : Fin n → Valuation) (initial : Recorded v s)
    (C : Stock s.k) (rest W : Fin s.k → Stock s.k) (f : Fin s.k → Outcome s.k)
    (T : Fin s.k → Fin s.k → ℝ) (M : Equiv.Perm (Fin s.k))
    (bankSound : Sound (s.localValues v) C) (restSound : ∀ j, Sound (s.localValues v) (rest j))
    (cuts : ∀ j, Boundary (s.localValues v) (W j) (f j).position ((f j).left,(f j).right))
    (cover : ∀ x, let w := atPoint x
      (∑ j, w.cells (rest j))+(∑ j,w.cells (W j))+w.cells C = w.cells s.bank)
    (paid : ∀ i j, T i j=total i (s.fixed j)+total i (rest j)+total i (W j)) :
    let z := putRemainders s C rest f M
    Recorded v z.market ∧ (∀ X, Market.Correct v z.market X → Market.Correct v s X) ∧
    (∀ c, Sound (s.localValues v) (withdrawalParts C f c)) ∧
    ∀ i j, physical T (fun i j => total i (W j)) (fun i j => total i (f j).left) M i j =
      total i (z.market.fixed j) := by
  intro z
  have granted (j) : Sound (s.localValues v) (z.grants j) :=
    fun c hc => (List.mem_append.mp hc).elim (restSound j c) ((cuts (M j)).2.1 c)
  have left (j) : Sound (s.localValues v) ((f j).left) := (cuts j).1
  have reserve : Sound (s.localValues v) z.reserve := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact bankSound c h
    · obtain ⟨l,hl,h⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact left j c h
  have geom (x) : z.Flow (atPoint x) := by
    let w := atPoint x
    have all := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => (cuts j).conserves w)
    simp only [sum_add_distrib] at all
    change (∑ j,w.cells (rest j++(f (M j)).right))+w.cells (depositStock C f) = _
    simp only [Content.cells_append,sum_add_distrib,depositStock,w.cells_collect]
    rw [Equiv.sum_comp M (fun j => w.cells (f j).right)]
    have budget := cover x
    dsimp only [w] at *
    omega
  have every (w : Valuation) : z.Flow (byValue w) := by
    let all := (List.ofFn z.grants).flatten ++ z.reserve
    have eq (x) : (atPoint x).cells all=(atPoint x).cells s.bank := by
      simpa [all,Content.cells_collect,Market.Placement.Flow] using geom x
    simpa [all,Content.cells_collect,Market.Placement.Flow] using same_points_value all s.bank eq w
  refine ⟨⟨z.fixed_sound v initial.fixedSound granted,reserve,fun x => (z.sheet _ (geom x)).le.trans (initial.disjoint x)⟩,
    fun X => z.correct v X geom every,?_,?_⟩
  · intro a; cases a with | none => exact bankSound | some j => exact left j
  · intro i j
    rw [physical,paid]
    change _=total i (s.fixed j++(rest j++(f (M j)).right))
    have add (A B : Stock s.k) : total i (A++B)=total i A+total i B := by simp [total]
    rw [add,add]
    linarith only [((cuts (M j)).2.2.2 i).2]

end
end Cake.SingleLog.TrialBack
