import Cake.SingleLog.MarketPresentation
import Cake.SingleLog.DispatchSplit

/-! A measured fractional seed on actual recorded chart pieces starts the
next physical group division, including its possible paid second division. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Rounding NearCubic.Recursion NearCubic.Dialogue
open Preparation Classical Finset
noncomputable section
variable {n b : ℕ} {C B : Type} [Fintype C] [DecidableEq B] {s : Market n}

structure ChartPlan (s : Market n) (b : ℕ) (part : C → Stock s.k) (B : Type) where
  positive : ∀ i, 0 < total i s.bank
  measured : ∀ i, (∑ c, total i (part c)) = total i s.bank
  M : Equiv.Perm (Fin s.k)
  feasible : Matching.Feasible s.graph M
  margin : ℝ
  lower : ((1000*(s.k:ℝ))^b)⁻¹ ≤ margin
  seed : Stage.Seed B (fun i j => s.graph i (M j)) (fun i j => s.fixedAmount i (M j))
    (fun i c => total i (part c) / total i s.bank) (Stage.tolerance s.k) margin

namespace ChartPlan
variable {part : C → Stock s.k} (z : ChartPlan s b part B)

abbrev input : ChartInput s.k b C B where
  part := part
  units := ⟨fun i => total i s.bank,z.positive⟩
  measured := z.measured
  stock := s.fixed
  graph := s.graph
  incumbent := z.M
  openMatch := z.feasible
  margin := z.margin
  ordinary := z.lower
  seed := z.seed

abbrev stock := List.ofFn (Stage.chartAtom part)
theorem tiles {A : Type} [AddCommMonoid A] (w : Content A) :
    w.cells (stock (part:=part)) = ∑ c, w.cells (part c) := by
  rw [←Stage.chartAtom_content w part]
  simp only [stock,Content.cells,Content.chart,List.map_ofFn,Fin.sum_ofFn,List.map_singleton,List.sum_singleton]
  rfl

theorem sound (v : Fin n → Valuation) (measure : ∀ c, Sound (s.localValues v) (part c)) :
    Sound (s.localValues v) (stock (part:=part)) := by
  intro atom mem; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact Stage.chartAtom_sound part _ measure j _ (List.mem_singleton_self _)

def run (z : ChartPlan s b part B) : Dialogue (Fin n) (Step (Node n) (Allocation (Fin n))) := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  letI : NeZero (Stage.stockLength z.input.part) := ⟨z.input.atoms_pos.ne'⟩
  letI : NeZero (positiveSet z.input.call.bank).card := ⟨z.input.names_pos.ne'⟩
  exact dispatchSplit (present s z.M (stock (part:=part))) z.input.call

theorem checked (f : Program n) (v : Fin n → Valuation) (old : Recorded v s)
    (measure : ∀ c, Sound (s.localValues v) (part c))
    (cover : ∀ x, (∑ c,(atPoint x).cells (part c)) = (atPoint x).cells s.bank)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v z.run o q) : Checks b f v ρ base fee (ordinary s) o q := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  letI : NeZero (Stage.stockLength z.input.part) := ⟨z.input.atoms_pos.ne'⟩
  letI : NeZero (positiveSet z.input.call.bank).card := ⟨z.input.names_pos.ne'⟩
  have geom (x) := (tiles (part:=part) (atPoint x)).trans (cover x)
  apply present_checks s z.M (stock (part:=part)) geom none
  exact dispatchSplit_recorded (present s z.M (stock (part:=part))) z.input.call none f v
    ⟨fun j => old.fixedSound _,sound v measure,fun x => (present_sheet s z.M _ (atPoint x) (geom x)).trans_le (old.disjoint x)⟩ rfl rfl rfl
    z.input.margin_le_one (Schedule.ordinary s.positive z.lower).2 z.input.separated (Nat.zero_le _) large path

end ChartPlan

def useChart (s : Market n) (b : ℕ) (part : C → Stock s.k) (B : Type) [DecidableEq B] :
    Dialogue (Fin n) (Step (Node n) (Allocation (Fin n))) :=
  if h : Nonempty (ChartPlan s b part B) then (Classical.choice h).run else .ret (.done (fun _ => ∅))

theorem useChart_checked (s : Market n) (part : C → Stock s.k)
    (has : Nonempty (ChartPlan s b part B)) (f : Program n) (v : Fin n → Valuation) (old : Recorded v s)
    (measure : ∀ c, Sound (s.localValues v) (part c))
    (cover : ∀ x, (∑ c,(atPoint x).cells (part c)) = (atPoint x).cells s.bank)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (useChart s b part B) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  rw [useChart,dif_pos has] at path
  exact (Classical.choice has).checked f v old measure cover large path

end
end Cake.SingleLog.Markets
