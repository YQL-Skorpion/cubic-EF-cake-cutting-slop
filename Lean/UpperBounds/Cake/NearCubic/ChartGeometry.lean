import Cake.NearCubic.FinishRounding
import Mathlib.Algebra.BigOperators.Fin

/-! # Physical conservation in the sparse rounding algorithm

Counts of points include the left endpoint and exclude the right endpoint.
The proof actually preserves every additive interval observation, independent
of the participants whose values were measured. -/
namespace Cake.NearCubic.Physical
open Finset
noncomputable section
open Classical

structure Content (A : Type*) [AddCommMonoid A] where
  weight : Component → A
  split : ∀ (c : Component) (p : UnitPoint) (lo : c.left.val ≤ p.val) (hi : p.val ≤ c.right.val),
    weight ⟨c.left,p,lo⟩ + weight ⟨p,c.right,hi⟩ = weight c

def atPoint (x : ℝ) : Content ℕ where
  weight c := if c.left.val ≤ x ∧ x < c.right.val then 1 else 0
  split c p lo hi := by
    by_cases a : c.left.val ≤ x <;> by_cases b : x < p.val <;> by_cases d : x < c.right.val <;>
      simp_all <;> linarith

def byValue (v : Valuation) : Content ℝ where
  weight c := c.value v
  split c p lo hi := v.mass_add lo hi

variable {A : Type*} [AddCommMonoid A] {n : ℕ}

def Content.chart (v : Content A) (c : List Component) : A := (c.map v.weight).sum
def Content.cells (v : Content A) (c : List (Cell n)) : A := v.chart (c.map Cell.interval)

@[simp] theorem Content.cells_append (v : Content A) (a b : List (Cell n)) :
    v.cells (a++b) = v.cells a + v.cells b := by simp [cells,chart]

@[simp] theorem Content.cells_nil (v : Content A) : v.cells ([] : List (Cell n)) = 0 := rfl

theorem Content.cells_collect {d : ℕ} (v : Content A) (f : Fin d → List (Cell n)) :
    v.cells (List.ofFn f).flatten = ∑ a, v.cells (f a) := by
  have aux (z : List (List (Cell n))) : v.cells z.flatten = (z.map v.cells).sum := by
    induction z with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [aux,List.map_ofFn,Fin.sum_ofFn]; rfl

theorem Split.conserves {C L R : List Component} (h : Split C L R) (v : Content A) :
    v.chart L + v.chart R = v.chart C := by
  induction h with
  | start => simp [Content.chart]
  | head c h ih =>
    change (v.weight c + _) + _ = v.weight c + _
    exact (add_assoc _ _ _).trans (congrArg (v.weight c + ·) ih)
  | inside c y lo hi rest =>
    change (v.weight ⟨c.left,y,lo⟩+0) + (v.weight ⟨y,c.right,hi⟩ + _) = v.weight c + _
    rw [add_zero,←add_assoc,v.split]

theorem Boundary.conserves {v : Fin n → Valuation} {C : List (Cell n)} {x : ℝ} {lr}
    (h : Boundary v C x lr) (w : Content A) : w.cells lr.1 + w.cells lr.2 = w.cells C :=
  h.2.2.1.conserves w

theorem Bisection.conserves {v : Fin n → Valuation} {C : List (Cell n)} {lr}
    (h : Bisection v C lr) (w : Content A) : w.cells lr.1 + w.cells lr.2 = w.cells C :=
  h.1.choose_spec.conserves w

/-- A nested left or right portion of one original chart. The component lists
themselves remain in chart order, even when disconnected in physical space. -/
inductive Slice : List Component → List Component → Prop where
  | whole (C) : Slice C C
  | left {origin C L R} (parent : Slice origin C) (cut : Split C L R) : Slice origin L
  | right {origin C L R} (parent : Slice origin C) (cut : Split C L R) : Slice origin R

theorem Slice.trans {a b c : List Component} (ab : Slice a b) (bc : Slice b c) : Slice a c := by
  induction bc with
  | whole => exact ab
  | left p h ih => exact .left ih h
  | right p h ih => exact .right ih h

theorem cells_actual {v : Fin n → Valuation} {C : List (Cell n)} (sound : Sound v C) (i : Fin n) :
    (byValue (v i)).cells C = total i C := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    change c.interval.value (v i) + (byValue (v i)).cells cs = c.mass i + total i cs
    rw [← sound c (by simp) i,ih (fun a h => sound a (List.mem_cons_of_mem _ h))]

end
end Cake.NearCubic.Physical

namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Physical Finset
open scoped BigOperators
variable {n c r : ℕ} {A : Type*} [AddCommMonoid A]

def State.sheet (s : State n c) (v : Content A) : A :=
  (∑ j, v.cells (s.fixed j)) + ∑ a, v.cells (s.chart a)

theorem nextState_sheet (s : State n c) (rep : Fin r → Fin n) (u : PivotFor s rep)
    {lr : Fin u.free.card → List (Cell n) × List (Cell n)}
    {v : Fin n → Valuation} (h : ∀ a, Bisection v (s.chart (u.freeIndex a)) (lr a))
    (w : Content A) : (nextState s rep u lr).sheet w = s.sheet w := by
  let hold (j : Fin c) (a : Fin s.count) := if a ∉ u.free ∧ u.rate a j = 1 then s.chart a else []
  have fixed (j) : w.cells ((nextState s rep u lr).fixed j) =
      w.cells (s.fixed j) + ∑ a, w.cells (hold j a) := by
    change w.cells (s.fixed j ++ (List.ofFn (hold j)).flatten) = _
    rw [w.cells_append,w.cells_collect]
  have child : (∑ a, w.cells ((nextState s rep u lr).chart a)) = ∑ a ∈ u.free, w.cells (s.chart a) := by
    let term (a : Fin (u.free.card+u.free.card)) := w.cells ((nextState s rep u lr).chart a)
    change (∑ a : Fin (u.free.card+u.free.card), term a) = _
    rw [← (finSumFinEquiv (m := u.free.card) (n := u.free.card)).sum_comp term,Fintype.sum_sum_type]
    change (∑ a, w.cells (Sum.elim (fun a => (lr a).1) (fun a => (lr a).2)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a))))) +
      (∑ a, w.cells (Sum.elim (fun a => (lr a).1) (fun a => (lr a).2)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))))) = _
    simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [←Finset.sum_add_distrib]
    calc _ = ∑ a : Fin u.free.card, w.cells (s.chart (u.freeIndex a)) :=
             sum_congr rfl (fun a _ => (h a).conserves w)
         _ = ∑ a : {a // a ∈ u.free}, w.cells (s.chart a.val) := u.freeIndex.sum_comp (fun a => w.cells (s.chart a.val))
         _ = _ := Finset.sum_coe_sort u.free (fun a => w.cells (s.chart a))
  have column (a : Fin s.count) : (∑ j, w.cells (hold j a)) = if a ∈ u.free then 0 else w.cells (s.chart a) := by
    by_cases free : a ∈ u.free
    · simp [hold,free]
    · obtain ⟨owner,comp⟩ := u.frozen a free
      have each (j) : w.cells (hold j a) = if j = owner then w.cells (s.chart a) else 0 := by
        by_cases h : j=owner <;> simp [hold,free,comp,h]
      simp [each,free]
  unfold State.sheet
  simp_rw [fixed]; rw [Finset.sum_add_distrib,child,Finset.sum_comm (s := univ) (t := univ) (f := fun j a => w.cells (hold j a))]
  simp_rw [column]
  have comp : (∑ a, if a ∈ u.free then 0 else w.cells (s.chart a)) = ∑ a ∈ u.freeᶜ, w.cells (s.chart a) := by
    have sw (a : Fin s.count) : (if a ∈ u.free then 0 else w.cells (s.chart a)) =
        (if a ∉ u.free then w.cells (s.chart a) else 0) := by split <;> simp_all
    calc _ = ∑ a ∈ Finset.univ.filter (fun a => a ∉ u.free), w.cells (s.chart a) := by
           rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun a _ => sw a)
         _ = _ := by congr 1; ext a; simp
  rw [comp,add_assoc,add_comm (∑ a ∈ u.freeᶜ, _),Finset.sum_add_sum_compl]

theorem State.finish_sheet (s : State n c) (w : Content A) (owner : Fin c) :
    (∑ j, w.cells (s.finish owner j)) = s.sheet w := by
  have each (j) : w.cells (s.finish owner j) = w.cells (s.fixed j) +
      (if j=owner then ∑ a, w.cells (s.chart a) else 0) := by
    by_cases eq : j=owner <;> simp [State.finish,eq,w.cells_collect]
  simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,State.sheet]

def chartSlice (s : State n c) (C : List (Cell n)) : Prop :=
  ∃ a, Slice ((s.chart a).map Cell.interval) (C.map Cell.interval)

theorem nextState_slice (s : State n c) (rep : Fin r → Fin n) (u : PivotFor s rep)
    {lr : Fin u.free.card → List (Cell n) × List (Cell n)}
    {v : Fin n → Valuation} (h : ∀ a, Bisection v (s.chart (u.freeIndex a)) (lr a))
    {C : List (Cell n)} (added : chartSlice (nextState s rep u lr) C) : chartSlice s C := by
  obtain ⟨a,sub⟩ := added
  change Slice ((Sum.elim (fun a => (lr a).1) (fun a => (lr a).2)
    (finSumFinEquiv.symm a)).map Cell.interval) _ at sub
  cases ha : finSumFinEquiv.symm a with
  | inl j =>
    rw [ha,Sum.elim_inl] at sub
    exact ⟨u.freeIndex j,(Slice.left (.whole _) (h j).1.choose_spec.2.2.1).trans sub⟩
  | inr j =>
    rw [ha,Sum.elim_inr] at sub
    exact ⟨u.freeIndex j,(Slice.right (.whole _) (h j).1.choose_spec.2.2.1).trans sub⟩

end
end Cake.NearCubic.Rounding
