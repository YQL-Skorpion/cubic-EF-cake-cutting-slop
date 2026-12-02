import Cake.SingleLog.SimultaneousDispatch
import Cake.NearCubic.ComparableStock

/-! Physical scatter in a quiet comparable-stock trial. Two nominated parents
initially belong to each label. A scatter only changes those parents, preserving
the payment stocks and the reserve of the retained trial. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Matching NearCubic.Certificates
open NearCubic.Exchange NearCubic.Dialogue Preparation Finset Classical
noncomputable section
variable {n b : ℕ} {s : Market n}

structure ScatterSupply (s : Market n) where
  background : Fin s.k → Stock s.k
  left : Fin s.k → Stock s.k
  right : Fin s.k → Stock s.k
  reserve : Stock s.k

namespace ScatterSupply
variable (z : ScatterSupply s)

def placement (π : Equiv.Perm (Fin s.k)) (bits : Fin s.k → Bool) : Market.Placement s :=
  ⟨fun j => z.background j ++ foreground z.left z.right π bits j,z.reserve⟩

def base (i j : Fin s.k) := (total i (s.fixed j)+total i (z.background j)) / total i z.reserve

def value (side : Bool) (j i : Fin s.k) := total i ((if side then z.right else z.left) j)/total i z.reserve

def original (i j : Fin s.k) := z.base i j + (z.value false j i+z.value true j i)

theorem table (π : Equiv.Perm (Fin s.k)) (bits : Fin s.k → Bool) :
    (z.placement π bits).market.fixedAmount = placedTable z.base (z.value false) (z.value true) π bits := by
  change (fun i j : Fin s.k => total i (s.fixed j ++ (z.background j ++ foreground z.left z.right π bits j))/total i z.reserve) = _
  funext i j
  change total i (s.fixed j ++ (z.background j ++ foreground z.left z.right π bits j))/total i z.reserve =
    z.base i j + (if bits j then z.value true j i else z.value false j i) +
      (if bits (π.symm j) then z.value false (π.symm j) i else z.value true (π.symm j) i)
  have add (l r : Stock s.k) : total i (l++r)=total i l+total i r := by simp [total]
  cases hx : bits j <;> cases hy : bits (π.symm j) <;>
    simp only [foreground,hx,hy,Bool.false_eq_true,if_false,if_true,add,base,value,add_div] <;> ring

structure Tiled (v : Fin n → Valuation) : Prop where
  background : ∀ j, Sound (s.localValues v) (z.background j)
  left : ∀ j, Sound (s.localValues v) (z.left j)
  right : ∀ j, Sound (s.localValues v) (z.right j)
  reserve : Sound (s.localValues v) z.reserve
  points : ∀ x,
    (∑ j,(atPoint x).cells (z.background j))+
      (∑ j,((atPoint x).cells (z.left j)+(atPoint x).cells (z.right j)))+
      (atPoint x).cells z.reserve = (atPoint x).cells s.bank

theorem physical (v : Fin n → Valuation) (old : Recorded v s) (good : z.Tiled v)
    (π : Equiv.Perm (Fin s.k)) (bits : Fin s.k → Bool) :
    let c := z.placement π bits
    Recorded v c.market ∧ ∀ X, Market.Correct v c.market X → Market.Correct v s X := by
  intro c
  have joined {A B : Stock s.k} (aa : Sound (s.localValues v) A) (bb : Sound (s.localValues v) B) :
      Sound (s.localValues v) (A++B) := fun x h => (List.mem_append.mp h).elim (aa x) (bb x)
  have grants (j : Fin s.k) : Sound (s.localValues v) (c.grants j) := by
    apply joined (good.background j)
    change Sound _ ((_ ++ _) : Stock s.k)
    apply joined <;> split <;> first | exact good.left _ | exact good.right _
  have points (x : ℝ) : c.Flow (atPoint x) := by
    let w := atPoint x
    change (∑ j,w.cells (z.background j ++ foreground z.left z.right π bits j))+w.cells z.reserve = w.cells s.bank
    simp only [Content.cells_append,sum_add_distrib,foreground_conservation z.left z.right π bits w.cells w.cells_append]
    simpa only [w,sum_add_distrib] using good.points x
  have observed (w : Valuation) : c.Flow (byValue w) := by
    let stocks := (List.ofFn c.grants).flatten ++ c.reserve
    have eq (x) : (atPoint x).cells stocks = (atPoint x).cells s.bank := by
      simpa only [stocks,Content.cells_append,Content.cells_collect,Market.Placement.Flow] using points x
    have actual := same_points_value stocks s.bank eq w
    simpa only [stocks,Content.cells_append,Content.cells_collect,Market.Placement.Flow] using actual
  exact ⟨⟨c.fixed_sound v old.fixedSound grants,good.reserve,fun x => (c.sheet (atPoint x) (points x)).trans_le (old.disjoint x)⟩,
    fun X h => c.correct v X points observed h⟩

/-- All conditions for choosing a scatter and its payment quotes concern only
numerical charts, the current graph, and the public schedule. -/
structure Choice (b : ℕ) (ρ : ℝ) where
  π : Equiv.Perm (Fin s.k)
  orientation : Fin s.k → Bool
  deleted : Fin s.k → Fin s.k → Prop
  threshold : ℝ
  positive : 0<threshold
  unit : threshold≤1
  precise : ((1000*(s.k:ℝ))^b)⁻¹ ≤ payMargin s.k threshold
  quote : FineRetire.Quote s.graph deleted (z.placement π orientation).market.fixedAmount threshold
  hits : (Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬deleted i j)) : ℝ) ≤ ρ*s.count

def run (b : ℕ) (r : Fin s.k) (ρ : ℝ) : StageProgram s := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact if h : Nonempty (z.Choice b ρ) then
    let c := Classical.choice h
    letI : NeZero (z.placement c.π c.orientation).market.k := ⟨s.positive.ne'⟩
    settle (z.placement c.π c.orientation).market b c.deleted r c.quote
  else .ret (.done (fun _ => ∅))

theorem checked (v : Fin n → Valuation) (f : Program n) (records : Recorded v s)
    (tiled : z.Tiled v) (positive : ∀ i,0<total i z.reserve) (elem : Elementary s.graph)
    (r : Fin s.k) {ρ : ℝ} (rho : 0≤ρ) (level : 5≤b) (choice : Nonempty (z.Choice b ρ))
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (z.run b r ρ) o q) : Checks b f v ρ 2 fee (ordinary s) o q := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  let c := Classical.choice choice
  let placed := z.placement c.π c.orientation
  letI : NeZero placed.market.k := ⟨s.positive.ne'⟩
  have actual := z.physical v records tiled c.π c.orientation
  have cost := settle_checked placed.market c.deleted r c.quote f v actual.1 positive elem level c.positive
    c.unit c.precise rho c.hits large (show Completes v (settle placed.market b c.deleted r c.quote) o q by
      simpa only [run,dif_pos choice] using path)
  exact lift_market_step s placed.market f v rfl
    (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ h => h)) actual.2 rho cost

end ScatterSupply
end
end Cake.SingleLog.Markets
