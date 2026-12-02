import Cake.SingleLog.TrialFrontRetained
import Cake.SingleLog.TrialBackQuiet
import Cake.SingleLog.TrialBackPlacement
import Cake.SingleLog.NullTerminal

/-! Instantiate a retained paid table as a market with the minted residue
and the original unspent bank. This also produces the final physical
allocation on the quiet, identical-stock branch. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Matching TrialAudit TrialList CrossRead
open Cake.SingleLog.TrialFront Cake.SingleLog.Markets Finset
noncomputable section
variable {n m : ℕ}

def paidPlace (s : Market n) (D : ParkingData s.k) (t : Bool) (p : Paid s.k m)
    (residue : Fin s.k → Stock s.k) : Market.Placement s :=
  ⟨fun j => residue j ++ (List.ofFn fun a : Fin 1000 => after D t p.cuts (a,j)).flatten,D.reserve⟩

theorem retained_place (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (D : ParkingData s.k)
    (t : Bool) (p : Paid s.k m) (r : Fin s.k) (residue : Fin s.k → Stock s.k)
    (prior : Recorded v s) (data : PhysicalReady D (s.localValues v))
    (kept : Retained D (s.localValues v) t r p) (sounds : ∀ j, Sound (s.localValues v) (residue j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (residue j))
    (tiles : ∀ x, let w := atPoint x
      (∑ j,w.cells (residue j)) + (∑ j,∑ a : Fin 1000,w.cells (D.stock (a,j)))=w.cells s.bank) :
    let z := paidPlace s D t p residue
    Recorded v z.market ∧ (∀ x, z.Flow (atPoint x)) ∧
    (∀ i j, p.values i j=total i (z.market.fixed j)) ∧
    ∀ X, Market.Correct v z.market X → Market.Correct v s X := by
  intro z
  have rests (j) : Sound (s.localValues v) (List.ofFn fun a : Fin 1000 => after D t p.cuts (a,j)).flatten := by
    intro c hc
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hc
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
    exact kept.sound (a,j) c h
  have grants (j) : Sound (s.localValues v) (z.grants j) :=
    fun c hc => (List.mem_append.mp hc).elim (sounds j c) (rests j c)
  have cover (x) : z.Flow (atPoint x) := by
    let w := atPoint x
    change (∑ j,w.cells (residue j ++ _))+w.cells D.reserve = _
    simp only [Content.cells_append,w.cells_collect,sum_add_distrib,add_assoc]
    rw [kept.conserved ℕ _ w]
    exact tiles x
  have vals (w : Valuation) : z.Flow (byValue w) := by
    let all := (List.ofFn z.grants).flatten ++ z.reserve
    have eq (x) : (atPoint x).cells all=(atPoint x).cells s.bank := by
      simpa [all,Content.cells_collect,Market.Placement.Flow] using cover x
    simpa [all,Content.cells_collect,Market.Placement.Flow] using same_points_value all s.bank eq w
  refine ⟨⟨z.fixed_sound v prior.fixedSound grants,data.reserveSound,
    fun x => (z.sheet _ (cover x)).le.trans (prior.disjoint x)⟩,cover,?_,
    fun X => z.correct v X cover vals⟩
  intro i j
  rw [kept.value,base]
  change _ = total i (s.fixed j ++ (residue j ++ (List.ofFn fun a : Fin 1000 => after D t p.cuts (a,j)).flatten))
  have add (A B : Stock s.k) : total i (A++B)=total i A+total i B := by simp [total]
  rw [add,add,←cells_actual (rests j) i,Content.cells_collect]
  simp only [fun a => cells_actual (kept.sound (a,j)) i,add_assoc]

/-- A quiet exact trial can return a complete allocation at this node,
including the physical mint residue and even a bank null for every buyer. -/
theorem exact_return (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (p : Paid s.k m)
    (z : Readings s.k) (ready : Recorded v s)
    (ledger : ∀ i j, p.values i j=total i (s.fixed j))
    (zero : ∀ i, total i s.bank=0) (feas : Feasible s.graph p.assignment)
    {N t : ℝ} (N0 : 0≤N) (small : ∀ i, D z i≤t*total i s.bank)
    (short : ∀ i j, s.graph i j → p.values i j ≤ p.values i (p.assignment i)+8*N*D z i) :
    Market.Correct v s (s.exactAllocation p.assignment (nullGrant s)) := by
  have near := exact_quiet p z s.graph N0 (by simpa only [zero] using small) short
  apply s.exact_correct_of_disjoint v ready.disjoint p.assignment (nullGrant s) feas
    (fun x => nullGrant_flow s (atPoint x)) (fun w => nullGrant_flow s (byValue w))
  intro i j edge
  have empty (j : Fin s.k) : (byValue (s.localValues v i)).cells (nullGrant s j)=0 := by
    unfold nullGrant
    split
    · rw [cells_actual ready.bankSound i,zero]
    · rfl
  simp only [Market.exactStock,Content.cells_append,empty,add_zero,cells_actual (ready.fixedSound _) i,←ledger]
  simpa only [add_zero] using near i j edge

end
end Cake.SingleLog.TrialBack
