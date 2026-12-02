import Cake.NearCubic.Pending
import Cake.NearCubic.StageMarketSplit

/-! Return a concrete population split to the recursion machine. Child
allocations are independently matched; for a retired outside edge the
parent's envelope is evaluated at the other child's full bank. -/
namespace Cake.NearCubic.Stage.Market.Division
open Classical Finset Physical Matching Certificates Spatial
open scoped BigOperators
noncomputable section
variable {n : ℕ} {s : Market n} (d : Division s)

def kept (i j : Fin s.k) := ∃ b x y, d.row b x=i ∧ d.lab b y=j ∧ d.graph b x y

def newFixed (w : Valuation) (j : Fin s.k) := (byValue w).cells (s.fixed j)+(byValue w).cells (d.grants j)
def newBank (w : Valuation) (j : Fin s.k) := (byValue w).cells (d.banks (d.labels.symm j).1)

def Defends (v : Fin n → Valuation) := ∀ i j, s.graph i j → ¬d.kept i j →
  ∃ l, d.kept i l ∧ d.newFixed (s.localValues v i) j + d.newBank (s.localValues v i) j ≤
    d.newFixed (s.localValues v i) l

theorem child_pending (v : Fin n → Valuation) (old : Pending v s)
    (grantSound : ∀ j, Sound (s.localValues v) (d.grants j))
    (bankSound : ∀ b, Sound (s.localValues v) (d.banks b))
    (flow : ∀ x, d.Flow (atPoint x))
    (pos : ∀ b, 1<d.size b → ∀ i, 0<total (d.row b i) (d.banks b))
    (feas : ∀ b, Feasible (d.graph b) (d.incumbent b))
    (near : ∀ b, NearFavorite (d.graph b)
      (fun i j => (total (d.row b i) (s.fixed (d.lab b j)) + total (d.row b i) (d.grants (d.lab b j)))/
        total (d.row b i) (d.banks b)) (d.incumbent b) (tolerance (d.size b)))
    (b : Fin d.t) : Pending v (d.child b) := by
  constructor
  · intro j
    apply restrict_sound _ _ (s.localValues v)
    intro c hc; rcases List.mem_append.mp hc with h|h
    · exact old.fixedSound _ _ h
    · exact grantSound _ _ h
  · apply restrict_sound _ _ (s.localValues v) (bankSound b)
  · intro large i; rw [show (d.child b).bank = _ from rfl,restrict_total]
    exact pos b large i
  · exact feas b
  · intro i j good
    have normalize (u : Fin (d.size b)) : (d.child b).fixedAmount i u =
        (total (d.row b i) (s.fixed (d.lab b u)) + total (d.row b i) (d.grants (d.lab b u)))/
          total (d.row b i) (d.banks b) := by
      change total i (restrictStock (d.row b) (s.fixed (d.lab b u)++d.grants (d.lab b u)))/total i (restrictStock (d.row b) (d.banks b)) = _
      rw [restrict_total,restrict_total]; simp [total]
    rw [normalize,normalize]; exact near b i j good
  · intro x
    have one := single_le_sum (s := univ) (f := fun j => (d.child j).sheet (atPoint x))
      (fun j _ => Nat.zero_le _) (mem_univ b)
    exact one.trans ((d.sheet_sum _ (flow x)).le.trans (old.disjoint x))

theorem correct (v : Fin n → Valuation) (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1)
    (geomFlow : ∀ x, d.Flow (atPoint x)) (valFlow : ∀ w, d.Flow (byValue w))
    (sub : ∀ b x y, d.graph b x y → s.graph (d.row b x) (d.lab b y))
    (defend : d.Defends v) (X : Fin d.t → Allocation (Fin n))
    (answers : ∀ b, Correct v (d.child b) (X b)) : Correct v s (d.join X) := by
  let N := fun b => (answers b).2.choose
  have localOk (b) := (answers b).2.choose_spec
  let M := assembleMatching d.buyers d.labels N
  have match_row (b) (x : Fin (d.size b)) : M (d.row b x) = d.lab b (N b x) := by
    simp [M,assembleMatching,row,lab]
  have match_lab (b) (x : Fin (d.size b)) : M.symm (d.lab b x) = d.row b ((N b).symm x) := by
    apply M.injective; rw [M.apply_symm_apply,match_row,Equiv.apply_symm_apply]
  have fv (w : Valuation) (j : Fin s.k) :
      d.newFixed w j ≤ bundleValue w (d.join X (s.buyer (M.symm j))) ∧
      bundleValue w (d.join X (s.buyer (M.symm j))) ≤ d.newFixed w j + d.newBank w j := by
    obtain ⟨⟨b,y⟩,rfl⟩ := d.labels.surjective j
    change d.newFixed w (d.lab b y) ≤ _ ∧ _ ≤ d.newFixed w (d.lab b y)+d.newBank w (d.lab b y)
    rw [show d.labels ⟨b,y⟩ = d.lab b y from rfl, match_lab,d.join_row]
    have h := (localOk b).2.1 w y
    simpa only [N,child,restrict_content,Content.cells_append,newFixed,newBank,lab,Equiv.symm_apply_apply] using h
  have restricted (i j : Fin s.k) (live : d.kept i j) :
      bundleValue (s.localValues v i) (d.join X (s.buyer (M.symm j))) ≤
      bundleValue (s.localValues v i) (d.join X (s.buyer i)) := by
    obtain ⟨b,x,y,rfl,rfl,edge⟩ := live
    rw [match_lab,d.join_row,d.join_row]
    exact (localOk b).2.2 x y edge
  refine ⟨d.geometry disjoint X geomFlow (fun b => (answers b).1),M,?_,?_,?_⟩
  · intro i; obtain ⟨⟨b,x⟩,rfl⟩ := d.buyers.surjective i
    change s.graph (d.row b x) (M (d.row b x))
    rw [match_row]; exact sub b x _ ((localOk b).1 x)
  · intro w j
    obtain ⟨lo,hi⟩ := fv w j
    let f := fun j => (byValue w).cells (d.grants j)
    let g := fun b => (byValue w).cells (d.banks b)
    have one : f j ≤ ∑ j,f j := single_le_sum (fun _ _ => content_nonneg w _) (mem_univ j)
    have two : g (d.labels.symm j).1 ≤ ∑ b,g b := single_le_sum (fun _ _ => content_nonneg w _) (mem_univ _)
    have flow : (∑ j,f j)+(∑ b,g b) = (byValue w).cells s.bank := valFlow w
    change _ ≤ _ ∧ _ ≤ _
    constructor
    · exact (le_add_of_nonneg_right (content_nonneg w _)).trans lo
    · apply hi.trans
      change (byValue w).cells (s.fixed j) + f j + g (d.labels.symm j).1 ≤ _
      linarith
  · intro i j edge; by_cases openJ : d.kept i j
    · exact restricted i j openJ
    · obtain ⟨l,good,pays⟩ := defend i j edge openJ
      exact (fv _ j).2.trans (pays.trans ((fv _ l).1.trans (restricted i l good)))

end
end Cake.NearCubic.Stage.Market.Division
