import Cake.NearCubic.StageMarketPoint
import Cake.NearCubic.CertificateBound

/-! A terminal single-owner stage coalesces adjacent pieces of its entire
local stock. Its bank can be empty in that owner's measure. -/
namespace Cake.NearCubic.Stage.Market
noncomputable section
open Classical Finset Physical Spatial Certificates
open scoped BigOperators
variable {n k : ℕ}

def unitMesh : Mesh Unit 0 1 := .tile () (by norm_num) (.nil 1)

def stockMesh (C : List (Cell k)) := unitMesh.withEndpoints (boundaries C)
def stockOwner (C : List (Cell k)) (t : Tagged Unit) : Bool := decide (0<(atPoint t.2.1).cells C)
def stockPieces (C : List (Cell k)) := (render (stockMesh C) (stockOwner C)).2.pieces true

private theorem endpoint_mem (C : List (Cell k)) (a : Cell k) (h : a ∈ C) :
    a.interval.left.val ∈ boundaries C ∧ a.interval.right.val ∈ boundaries C :=
  ⟨List.mem_flatMap.mpr ⟨a,h,by simp⟩,List.mem_flatMap.mpr ⟨a,h,by simp⟩⟩

theorem stock_mass (C : List (Cell k)) (sparse : ∀ q, (atPoint q).cells C ≤ 1) (v : Valuation) :
    bundleValue v (stockPieces C) = (byValue v).cells C := by
  rw [stockPieces,render_value,←Mesh.weighted_indicator]
  refine ((stockMesh C).weighted_congr v _ (fun t => ((atPoint t.2.1).cells C : ℝ)) ?_).trans
    (chart_weight _ (unitMesh.endpoints_aligned _) _ (endpoint_mem C) v)
  apply Mesh.OnTiles.imp _ (unitMesh.endpoints_aligned _)
  intro u a b _
  by_cases h : 0 < (atPoint u.2.1).cells C
  · have one : (atPoint u.2.1).cells C = 1 := by have := sparse u.2.1; omega
    simp [stockOwner,one]
  · have zero : (atPoint u.2.1).cells C = 0 := by omega
    simp [stockOwner,zero]

private theorem cellsOutside (C : List (Cell k)) (q : ℝ) (out : ¬(0≤q ∧ q<1)) :
    (atPoint q).cells C = 0 := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have miss : ¬ (c.interval.left.val ≤ q ∧ q < c.interval.right.val) := fun h =>
      out ⟨c.interval.left.property.1.trans h.1,h.2.trans_le c.interval.right.property.2⟩
    change (if c.interval.left.val ≤ q ∧ q < c.interval.right.val then 1 else 0) + (atPoint q).cells C = 0
    simp [miss,ih]

theorem stock_points (C : List (Cell k)) (sparse : ∀ q, (atPoint q).cells C≤1) (q : ℝ) :
    pointCount (stockPieces C) q = (atPoint q).cells C := by
  rw [stockPieces,render_point]
  have fine := unitMesh.endpoints_aligned (boundaries C)
  have correct : (stockMesh C).OnTiles (fun u l r => l ≤ q → q < r →
      (stockOwner C u = true ↔ 0 < (atPoint q).cells C)) := by
    apply Mesh.OnTiles.imp _ fine
    rintro u l r ⟨coords,clear⟩ lq qr
    have left : u.2.1=l := congrArg Prod.fst coords
    simp [stockOwner,left,chart_local C _ (endpoint_mem C) lq qr clear]
  rw [Mesh.pointSum_of_tiles _ q _ _ correct]
  by_cases inside : 0≤q ∧ q<1
  · have le := sparse q; simp [pointMass,inside]; split <;> omega
  · simp [cellsOutside C q inside]

def allStock (s : Market n) := (List.ofFn s.fixed).flatten ++ s.bank

theorem allStock_cells (s : Market n) {A : Type*} [AddCommMonoid A] (w : Content A) :
    w.cells s.allStock = s.sheet w := by simp [allStock,sheet,w.cells_collect]

def singletonAllocation (s : Market n) : Allocation (Fin n) := fun x =>
  if x=s.buyer ⟨0,s.positive⟩ then stockPieces s.allStock else ∅

theorem singleton_correct {s : Market n} (v : Fin n → Valuation) (ready : Ready v s) (one : s.k=1) :
    Correct v s s.singletonAllocation := by
  let root : Fin s.k := ⟨0,s.positive⟩
  have same (i j : Fin s.k) : i=j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  have packed (i : Fin s.k) : s.singletonAllocation (s.buyer i) = stockPieces s.allStock := by
    simp only [singletonAllocation,show i=root from same _ _,root,if_true]
  have sparse (q) := (s.allStock_cells (atPoint q)).trans_le (ready.disjoint q)
  have sheetOne (w : Content ℝ) (j : Fin s.k) :
      s.sheet w = w.cells (s.fixed j)+w.cells s.bank := by
    unfold sheet; congr 1; exact sum_eq_single j (fun a _ diff => (diff (same a j)).elim) (by simp)
  refine ⟨⟨?_,?_,?_,?_⟩,s.incumbent,ready.feasible,?_,?_⟩
  · intro i t ht; rw [packed] at ht
    exact (render _ _).2.bounds ht
  · intro i t u ht hu; rw [packed] at ht hu
    exact (render _ _).2.merged ht hu
  · intro i t j u ht hu diff; rw [packed] at ht hu
    exact (render _ _).2.separate ht hu (diff.imp (fun bad => (bad (same i j)).elim) id)
  · intro q; simp_rw [packed]
    rw [sum_eq_single root (fun a _ neq => (neq (same a root)).elim) (by simp),stock_points _ sparse,s.allStock_cells]
  · intro w j
    rw [packed,stock_mass _ sparse,s.allStock_cells,sheetOne (byValue w) j]
    have nonneg : 0 ≤ (byValue w).cells s.bank := by
      apply List.sum_nonneg; intro x hx
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      exact w.mass_nonneg _ _
    exact ⟨le_add_of_nonneg_right nonneg,le_rfl⟩
  · intro i j _; rw [packed,packed]

end
end Cake.NearCubic.Stage.Market
