import Cake.SingleLog.MarketNames
import Cake.SingleLog.RoundingChartSeed

/-! A recorded subdivision may reorder the physical bank and a fractional seed
may use a new open matching. Relabel the market for that division, while
retaining the old incumbent as the witness to the ordinary input invariant. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Matching NearCubic.Recursion
open Classical Finset
noncomputable section
variable {n b : ℕ}

abbrev present (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k) : Market n := { s with
  label := M.toEmbedding.trans s.label
  fixed := fun j => s.fixed (M j)
  graph := fun i j => s.graph i (M j)
  bank := bank
  incumbent := s.incumbent.trans M.symm }

theorem present_sheet (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k)
    {A : Type*} [AddCommMonoid A] (w : Content A) (eq : w.cells bank = w.cells s.bank) :
    (present s M bank).sheet w = s.sheet w := by
  unfold Market.sheet
  change (∑ j, w.cells (s.fixed (M j))) + w.cells bank = _
  exact congrArg₂ (· + ·) (Equiv.sum_comp M (fun j => w.cells (s.fixed j))) eq

theorem present_eligible (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k)
    (v : Fin n → Valuation) (old : Eligible v s) (sound : Sound (s.localValues v) bank)
    (geom : ∀ x, (atPoint x).cells bank = (atPoint x).cells s.bank) :
    Eligible v (present s M bank) := by
  have mass (i : Fin s.k) : total i bank = total i s.bank :=
    (cells_actual sound i).symm.trans ((same_points_value bank s.bank geom _).trans (cells_actual old.bankSound i))
  have keep (i : Fin s.k) : M ((s.incumbent.trans M.symm) i) = s.incumbent i := M.apply_symm_apply _
  refine ⟨fun j => old.fixedSound (M j),sound,?_,?_,?_,fun x => (present_sheet s M bank _ (geom x)).trans_le (old.disjoint x)⟩
  · intro i; change s.graph i (M ((s.incumbent.trans M.symm) i))
    rw [keep]; exact old.feasible i
  · refine fun (i j : Fin s.k) e => ?_
    change total i (s.fixed (M j)) / total i bank ≤ total i (s.fixed (M ((s.incumbent.trans M.symm) i))) / total i bank + Stage.tolerance s.k
    rw [keep,mass i]; exact old.near i (M j) e
  · intro i z j e
    change total i (s.fixed (M j)) ≤ total i (s.fixed (M ((s.incumbent.trans M.symm) i)))
    rw [keep]; exact old.nullFavorite i ((mass i).symm.trans z) (M j) e

theorem present_correct (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k)
    (geom : ∀ x, (atPoint x).cells bank = (atPoint x).cells s.bank)
    (v : Fin n → Valuation) (X : Allocation (Fin n)) (ok : Market.Correct v (present s M bank) X) :
    Market.Correct v s X := by
  obtain ⟨g,O,feas,env,fav⟩ := ok
  have inv (j : Fin s.k) : (O.trans M).symm (M j) = O.symm j := congrArg O.symm (M.symm_apply_apply j)
  refine ⟨⟨g.bounded,g.merged,g.separate,fun x => (g.conserves x).trans (present_sheet s M bank _ (geom x))⟩,
    O.trans M,feas,?_,?_⟩
  · intro w j; obtain ⟨l,rfl⟩ := M.surjective j
    have h := env w l
    change (byValue w).cells (s.fixed (M l)) ≤ bundleValue w (X (s.buyer ((O.trans M).symm (M l)))) ∧
      bundleValue w (X (s.buyer ((O.trans M).symm (M l)))) ≤ (byValue w).cells (s.fixed (M l)) + (byValue w).cells s.bank
    rw [inv,← same_points_value bank s.bank geom w]; exact h
  · intro i j e; obtain ⟨l,rfl⟩ := M.surjective j
    change bundleValue (s.localValues v i) (X (s.buyer ((O.trans M).symm (M l)))) ≤ _
    rw [inv]; exact fav i l e

theorem present_potential (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k) :
    GraphPotential.potential (present s M bank) = GraphPotential.potential s := by
  apply le_antisymm
  · exact GraphPotential.relabel_le (Equiv.refl _) M (fun _ _ e => e)
  · apply GraphPotential.relabel_le (s:=present s M bank) (t:=s) (Equiv.refl _) M.symm
    intro i j e; change s.graph i (M (M.symm j)); rwa [M.apply_symm_apply]

/-- The split's actual output, including the join and all child instructions,
can be used without a conversion query in the old market. The sides of an
incoming instruction use buyer order, which is unchanged by relabeling. -/
theorem present_checks (s : Market n) (M : Equiv.Perm (Fin s.k)) (bank : Stock s.k)
    (geom : ∀ x, (atPoint x).cells bank = (atPoint x).cells s.bank)
    (p : Option (Instruction s.k)) (f : Program n) (v : Fin n → Valuation)
    {ρ : ℝ} {base fee q} {out : Step (Node n) (Allocation (Fin n))}
    (ok : Checks b f v ρ base fee ⟨present s M bank,p⟩ out q) :
    Checks b f v ρ base fee ⟨s,p⟩ out q := by
  have pot := present_potential s M bank
  cases out with
  | done x =>
    obtain ⟨h,hk,hc,hd,cost⟩ := ok
    exact ⟨present_correct s M bank geom v x h,hk,(show 0 < GraphPotential.potential (present s M bank) from hc).trans_le pot.le,hd,cost⟩
  | retire child =>
    obtain ⟨h,tr,hc,cc,hk,drop,hd,cost⟩ := ok
    change (_:ℝ) ≤ ρ * (GraphPotential.potential (present s M bank):ℝ) at drop
    rw [pot] at drop
    exact ⟨h,fun x hx => present_correct s M bank geom v x (tr x hx),(show 0 < GraphPotential.potential (present s M bank) from hc).trans_le pot.le,cc,hk,drop,hd,cost⟩
  | split t next join =>
    obtain ⟨h,tr,two,pos,cert,pop,prod,debt,cost⟩ := ok
    change _ ≤ GraphPotential.potential (present s M bank) at prod
    exact ⟨h,fun xs hx => present_correct s M bank geom v _ (tr xs hx),two,pos,cert,pop,prod.trans_eq pot,debt,cost⟩

end
end Cake.SingleLog.Markets
