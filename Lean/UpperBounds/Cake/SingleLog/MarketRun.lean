import Cake.SingleLog.RoundingMixedExecution
import Cake.SingleLog.MarketDivision

/-! Run the complete mixed division at the global buyer names of a physical
market. The returned grants produce the child states used by the recursion.
All observer-value conservation follows from the original pointwise tiling. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Dialogue Preparation
open Classical Finset
noncomputable section
variable {n a b : ℕ} {s : Market n} {B : Type} [DecidableEq B]

def parcels (x : MixedCall s.k a b B) (z : x.Output) : Parcels s x.data.groups :=
  ⟨z.matching,groupCode (rowName x.bank) x.old,every_group_used _ _,z.grant,z.bank⟩

theorem parcels_size (x : MixedCall s.k a b B) (z : x.Output) (j : Fin x.data.groups) :
    (parcels x z).size j = x.data.size j :=
  Fintype.card_subtype _

private def unitRows (k : ℕ) : Units (Fin k) := ⟨fun _ => 1,fun _ => by norm_num⟩

private theorem sameValues (v : Fin n → Valuation) :
    (unitRows s.k).local s.buyer v = s.localValues v := by
  funext i
  change (v (s.buyer i)).withScale _ = v (s.buyer i)
  cases v (s.buyer i) with
  | mk μ finite atomless =>
    simp [Valuation.withScale,unitRows]
    exact one_smul NNReal μ

def inspect (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card] :
    Dialogue (Fin n) (Option x.Output) := x.run.inUnits s.buyer (unitRows s.k)

theorem inspect_recorded (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card]
    (v : Fin n → Valuation) (old : Recorded v s) (stocks : x.fixed = s.fixed) (graph : x.graph = s.graph)
    (bank : List.ofFn x.bank = s.bank) (unit : x.margin ≤ 1) (precision : Schedule.lambda b s.k^30 ≤ x.margin)
    (separates : ∃ i j, groupCode (rowName x.bank) x.old i ≠ groupCode (rowName x.bank) x.old j)
    {out q} (path : Completes v (inspect s x) out q) :
    ∃ r : x.Raw, out=some (x.decode r) ∧ x.Bill (s.localValues v) q r ∧
      let p := parcels x (x.decode r)
      (∀ j, Eligible v (p.division.child j)) ∧
      (∀ xs, (∀ j, Market.Correct v (p.division.child j) (xs j)) → Market.Correct v s (p.division.join xs)) ∧
      (∀ z, p.division.Flow (atPoint z)) ∧ p.division.Defends v := by
  have localRun := Completes.of_inUnits s.buyer (unitRows s.k) v x.run path
  rw [sameValues] at localRun
  have sound (z) : Sound (s.localValues v) [x.bank z] := by
    intro c hc
    have eq : c = x.bank z := List.mem_singleton.mp hc
    subst c
    exact old.bankSound _ (bank ▸ List.mem_ofFn.mpr ⟨z,rfl⟩)
  have mass (w : Content ℕ) : (∑ z,w.cells [x.bank z]) = w.cells s.bank := by
    rw [←bank]
    simp [Content.cells,Content.chart,List.map_ofFn,Fin.sum_ofFn]
  have distinct (z) : (∑ i,(atPoint z).cells [x.bank i]) ≤ 1 := by
    rw [mass]
    have h := old.disjoint z
    unfold Market.sheet at h
    omega
  obtain ⟨r,eq,safe,bill⟩ := x.run_spec (s.localValues v) unit precision separates sound
    (stocks ▸ old.fixedSound) distinct localRun
  let p := parcels x (x.decode r)
  have feasible : NearCubic.Matching.Feasible s.graph p.matching := graph ▸ safe.feasible
  have points (z : ℝ) : p.division.Flow (atPoint z) := (safe.tiles z).trans (mass _)
  have comp : OriginalDivision x.bank (fun i j => total i (s.fixed j)) s.graph p.matching p.group
      p.grant p.bank (Stage.tolerance s.k) := by
    have h := safe.comparisons
    rw [stocks,graph] at h
    exact h
  have defended : p.division.Defends v := p.defends x.bank v old feasible safe.grants safe.banks comp
  refine ⟨r,eq,bill,p.child_eligible x.bank v old feasible safe.grants safe.banks points comp,?_,points,defended⟩
  exact p.division.correct v old.disjoint points (p.observer_flow points) (fun _ _ _ e => e) defended

theorem inspect_spec (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card]
    (v : Fin n → Valuation) (old : Eligible v s) (stocks : x.fixed = s.fixed) (graph : x.graph = s.graph)
    (bank : List.ofFn x.bank = s.bank) (unit : x.margin ≤ 1) (precision : Schedule.lambda b s.k^30 ≤ x.margin)
    (separates : ∃ i j, groupCode (rowName x.bank) x.old i ≠ groupCode (rowName x.bank) x.old j)
    {out q} (path : Completes v (inspect s x) out q) :
    ∃ r : x.Raw, out=some (x.decode r) ∧ x.Bill (s.localValues v) q r ∧
      let p := parcels x (x.decode r)
      (∀ j, Eligible v (p.division.child j)) ∧
      (∀ xs, (∀ j, Market.Correct v (p.division.child j) (xs j)) → Market.Correct v s (p.division.join xs)) ∧
      (∀ z, p.division.Flow (atPoint z)) ∧ p.division.Defends v :=
  inspect_recorded s x v old.recorded stocks graph bank unit precision separates path

end
end Cake.SingleLog.Markets
