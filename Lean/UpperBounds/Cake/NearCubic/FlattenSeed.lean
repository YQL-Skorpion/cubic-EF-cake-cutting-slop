import Cake.NearCubic.StageDiscrepancy
import Cake.NearCubic.PhysicalGroupDivision
import Cake.NearCubic.ScaledStock

/-! A stage may describe its initial fractional plan on a few disconnected
charts. Repeat each chart's rates on all its recorded components. This pure
table operation preserves the seed's exact comparisons. -/
namespace Cake.NearCubic.Stage
noncomputable section
open Classical Finset Physical GroupPlan Rounding
open scoped BigOperators
variable {C B : Type*} [Fintype C] {n : ℕ}

abbrev StockAddress (part : C → List (Cell n)) := (c : C) × Fin (part c).length
abbrev stockLength (part : C → List (Cell n)) := Fintype.card (StockAddress part)
def addressOf (part : C → List (Cell n)) : Fin (stockLength part) ≃ StockAddress part := (Fintype.equivFin _).symm

def chartAtom (part : C → List (Cell n)) (a : Fin (stockLength part)) : Cell n :=
  (part (addressOf part a).1).get (addressOf part a).2

theorem sum_atom_list {A : Type*} [AddCommMonoid A] {X : Type*} (xs : List X) (f : X → A) :
    (∑ t : Fin xs.length, f (xs.get t)) = (xs.map f).sum := by
  rw [←Fin.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem chartAtom_content {A : Type*} [AddCommMonoid A] (w : Content A) (part : C → List (Cell n)) :
    (∑ a, w.cells [chartAtom part a]) = ∑ c, w.cells (part c) := by
  calc _ = ∑ p : StockAddress part, w.weight ((part p.1).get p.2).interval := by
            simpa [chartAtom,Content.chart,Content.cells] using
              (addressOf part).sum_comp (fun p => w.weight ((part p.1).get p.2).interval)
       _ = _ := by rw [Fintype.sum_sigma]; apply sum_congr rfl; intro c _
                   simpa [Content.cells,Content.chart,Function.comp_def] using
                     sum_atom_list (part c) (fun a => w.weight a.interval)

theorem chartAtom_value (part : C → List (Cell n)) (i : Fin n) (rate : C → ℝ) :
    (∑ a, (chartAtom part a).mass i * rate (addressOf part a).1) = ∑ c, total i (part c)*rate c := by
  calc _ = ∑ p : StockAddress part, ((part p.1).get p.2).mass i * rate p.1 :=
            (addressOf part).sum_comp _
       _ = _ := by
            rw [Fintype.sum_sigma]; apply sum_congr rfl; intro c _
            change (∑ y : Fin (part c).length, ((part c).get y).mass i * rate c) = total i (part c) * rate c
            rw [←sum_mul]; exact congrArg (· * rate c) (sum_atom_list (part c) (fun t => t.mass i))

theorem chartAtom_sound (part : C → List (Cell n)) (v : Fin n → Valuation) (ok : ∀ c, Sound v (part c)) :
    ∀ a, Sound v [chartAtom part a] := by
  intro a t mem i; obtain rfl := List.mem_singleton.mp mem
  exact ok _ _ (List.get_mem ..) _

theorem chartAtom_one (part : C → List (Cell n)) (unit : ∀ i, ∑ c, total i (part c) = 1) :
    ∀ i, ∑ a, (chartAtom part a).mass i = 1 := by
  intro i; simpa [unit] using chartAtom_value part i (fun _ => 1)

theorem stockLength_pos [NeZero n] (part : C → List (Cell n))
    (unit : ∀ i, ∑ c, total i (part c) = 1) : 0 < stockLength part := by
  by_contra! h
  have empty : IsEmpty (Fin (stockLength part)) := by
    have e : stockLength part = 0 := by omega
    rw [e]; infer_instance
  have wrong := chartAtom_one part unit (0 : Fin n)
  simp at wrong

/-- Physical data retain all of the stage population in the all-positive
market case. The separate groupRun supports a proper positive subset. -/
def positiveNames (n : ℕ) : Fin n ↪ Fin n := Function.Embedding.refl _

@[simp] theorem positiveNames_apply (i : Fin n) : positiveNames n i = i := rfl

theorem positives_all (n : ℕ) : positives (positiveNames n) = univ := by
  ext i; simp [positives,positiveNames]

theorem lift_all {X : Type*} [Zero X] (f : Fin n → X) : liftRow (positiveNames n) f = f := by
  funext i; exact liftRow_name (positiveNames n) f i

def Seed.onAtoms [NeZero n] {G : Fin n → Fin n → Prop} {fixed : Fin n → Fin n → ℝ}
    {τ β : ℝ} (part : C → List (Cell n)) (s : Seed B G fixed (fun i c => Physical.total i (part c)) τ β) :
    Seed B G fixed (fun i a => (chartAtom part a).mass i) τ β where
  group := s.group
  separates := s.separates
  rate j a := s.rate j (addressOf part a).1
  rate0 j a := s.rate0 _ _
  total a := s.total _
  internal i j edge same := by
    simpa only [expected,chartAtom_value] using s.internal i j edge same
  apart i j edge diff := by
    simpa only [expected,chartAtom_value] using s.apart i j edge diff

end
end Cake.NearCubic.Stage
