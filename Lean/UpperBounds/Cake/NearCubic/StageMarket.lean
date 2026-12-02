import Cake.NearCubic.Composition
import Cake.NearCubic.StageChildren
import Cake.NearCubic.StagePrecheck
import Cake.NearCubic.ChartGeometry

/-! The local market state in global physical coordinates. A child retains
only its own active names, but stores every value it will use in its own row
ledger. The output of each child is a globally indexed partial allocation.
Only the entries for its active buyers are read at a join. -/
namespace Cake.NearCubic.Stage
open Physical Dialogue Certificates Matching Finset
open scoped BigOperators
open Classical
noncomputable section

structure Market (n : ℕ) where
  k : ℕ
  positive : 0 < k
  buyer : Fin k ↪ Fin n
  label : Fin k ↪ Fin n
  fixed : Fin k → List (Cell k)
  bank : List (Cell k)
  graph : Fin k → Fin k → Prop
  incumbent : Equiv.Perm (Fin k)

namespace Market
variable {n : ℕ}

def count (s : Market n) := Fintype.card (Certificate s.graph)
def localValues (s : Market n) (v : Fin n → Valuation) := fun i => v (s.buyer i)
def fixedAmount (s : Market n) (i j : Fin s.k) := total i (s.fixed j) / total i s.bank
def sheet (s : Market n) {A : Type*} [AddCommMonoid A] (w : Content A) :=
  (∑ j, w.cells (s.fixed j)) + w.cells s.bank

structure Ready (v : Fin n → Valuation) (s : Market n) : Prop where
  fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j)
  bankSound : Sound (s.localValues v) s.bank
  bankPositive : 1 < s.k → ∀ i, 0 < total i s.bank
  feasible : Feasible s.graph s.incumbent
  near : NearFavorite s.graph s.fixedAmount s.incumbent (tolerance s.k)
  elementary : Elementary s.graph
  disjoint : ∀ x : ℝ, s.sheet (atPoint x) ≤ 1

/-- Number of intervals in a share covering a specified physical point. -/
def pointCount (share : Finset (ℝ × ℝ)) (x : ℝ) : ℕ :=
  (share.filter fun t => x ∈ Set.Ico t.1 t.2).card

/-- Well-formed output geometry and conservation of the *actual occupied
subset* of the cake. Two sibling markets may have disconnected domains. -/
structure Geometry (s : Market n) (X : Allocation (Fin n)) : Prop where
  bounded : ∀ i t, t ∈ X (s.buyer i) → 0 ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ 1
  merged : ∀ i t u, t ∈ X (s.buyer i) → u ∈ X (s.buyer i) → t.2 ≠ u.1
  separate : ∀ i t j u, t ∈ X (s.buyer i) → u ∈ X (s.buyer j) → i ≠ j ∨ t ≠ u →
    Disjoint (Set.Ico t.1 t.2) (Set.Ico u.1 u.2)
  conserves : ∀ x, (∑ i, pointCount (X (s.buyer i)) x) = s.sheet (atPoint x)

/-- The envelope applies to every external observer as well. This is what
lets the parent check a cross-group comparison after the two child
protocols have run independently in arbitrary local units. -/
def Correct (v : Fin n → Valuation) (s : Market n) (X : Allocation (Fin n)) : Prop :=
  Geometry s X ∧ ∃ M : Equiv.Perm (Fin s.k), Feasible s.graph M ∧
    (∀ (w : Valuation) j, let got := bundleValue w (X (s.buyer (M.symm j)))
      (byValue w).cells (s.fixed j) ≤ got ∧
      got ≤ (byValue w).cells (s.fixed j) + (byValue w).cells s.bank) ∧
    ∀ i j, s.graph i j →
      bundleValue (s.localValues v i) (X (s.buyer (M.symm j))) ≤ bundleValue (s.localValues v i) (X (s.buyer i))

def wholeCell (n : ℕ) : Cell n :=
  ⟨⟨⟨0,by norm_num⟩,⟨1,by norm_num⟩,by norm_num⟩,fun _ => 1⟩

def initial (hn : 0 < n) : Market n where
  k := n
  positive := hn
  buyer := Function.Embedding.refl _
  label := Function.Embedding.refl _
  fixed := fun _ => []
  bank := [wholeCell n]
  graph := fun _ _ => True
  incumbent := Equiv.refl _

theorem initial_ready (hn : 0 < n) (v : Fin n → Valuation) (norm : ∀ i, (v i).mass 0 1=1) :
    Ready v (initial hn) := by
  constructor
  · intro j c hc; exact (List.not_mem_nil hc).elim
  · intro c hc i
    have eq : c = wholeCell n := List.mem_singleton.mp hc; subst c
    exact (norm i).symm
  · intro _ i; change 0 < (1:ℝ)+0; norm_num
  · intro i; trivial
  · intro i j _; simp only [fixedAmount,initial,Physical.total,List.map_nil,List.sum_nil,zero_div,zero_add]
    unfold tolerance; positivity
  · intro M _ i j; exact Relation.ReflTransGen.single trivial
  · intro x
    simp [initial,sheet,Content.cells,Content.chart,wholeCell,atPoint]
    split <;> omega

theorem initial_complete (hn : 0 < n) (v : Fin n → Valuation) (X : Allocation (Fin n))
    (result : Correct v (initial hn) X) : Complete X ∧ IsEnvyFree v X := by
  obtain ⟨geom,M,_,_,fav⟩ := result
  refine ⟨⟨geom.bounded,?_,geom.separate,geom.merged⟩,?_⟩
  · intro x hx
    have eq := geom.conserves x
    change (∑ i, pointCount (X i) x) = _ at eq
    have one : (initial hn).sheet (atPoint x) = 1 := by
      simp [initial,sheet,Content.cells,Content.chart,wholeCell,atPoint,hx.1,hx.2]
    rw [one] at eq
    by_contra! none
    have zero : ∀ i, pointCount (X i) x = 0 := by
      intro i; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro t ht
      exact none i t ht
    simp [zero] at eq
  · intro i j
    have h := fav i (M j) trivial
    change bundleValue (v i) (X (M.symm (M j))) ≤ bundleValue (v i) (X i) at h
    rw [M.symm_apply_apply] at h; exact h

/-- Supply a real local-stage strategy and the verification required for
these concrete market states; recursive compilation and the positive
normalized root now have no uninstantiated initialization obligations. -/
def localStages (hn : 0<n) {ρ base fee : ℝ}
    (stage : Market n → Dialogue (Fin n) (Recursion.Step (Market n) (Allocation (Fin n))))
    (verify : ∀ v s, Ready v s → ∀ u q, Completes v (stage s) u q →
      Recursion.Certified (⟨Market.k,Market.count,stage,fun _ => ∅⟩ :
        Recursion.Machine (Fin n) (Market n) (Allocation (Fin n))) (Ready v) (Correct v) ρ base fee s u q) :
    LocalStages n ρ base fee where
  State := Market n
  machine := ⟨Market.k,Market.count,stage,fun _ => ∅⟩
  initial := initial hn
  population := rfl
  initialCount := rfl
  ready := Ready
  correct := Correct
  start := initial_ready hn
  finish := initial_complete hn
  localStep := verify

end Market
end
end Cake.NearCubic.Stage
