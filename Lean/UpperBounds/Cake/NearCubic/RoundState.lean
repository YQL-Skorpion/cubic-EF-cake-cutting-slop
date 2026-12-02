import Cake.NearCubic.PhysicalRound
import Mathlib.Algebra.BigOperators.Fin

/-! Updating a rounding phase after the sparse physical bisections. Each
integral cell goes to its unique color. The two children of every fractional
cell inherit its rates. The equality below uses the actual masses of those
children and the actual frozen pieces. -/
namespace Cake.NearCubic.Rounding
open Physical Finset
noncomputable section
open Classical
variable {n c : ℕ}

structure State (n c : ℕ) where
  fixed : Fin c → List (Cell n)
  count : ℕ
  chart : Fin count → List (Cell n)
  plan : Plan count c

def State.value (s : State n c) (i : Fin n) (j : Fin c) :=
  total i (s.fixed j) + rowTotal s.chart s.plan i j

def State.sound (s : State n c) (v : Fin n → Valuation) :=
  (∀ j, Sound v (s.fixed j)) ∧ (∀ a, Sound v (s.chart a))

def State.cap (s : State n c) (m : ℝ) :=
  ∀ a, (∑ i, total i (s.chart a)) ≤ m

private def collect {d} (f : Fin d → List (Cell n)) : List (Cell n) :=
  (List.ofFn f).flatten

private theorem total_append (a b : List (Cell n)) (i : Fin n) :
    total i (a++b) = total i a + total i b := by simp [total]

private theorem collect_value {d} (f : Fin d → List (Cell n)) (i : Fin n) :
    total i (collect f) = ∑ a, total i (f a) := by
  have aux (z : List (List (Cell n))) : total i z.flatten = (z.map (total i)).sum := by
    induction z with
    | nil => rfl
    | cons a t ih => simp [total_append,ih]
  rw [collect,aux,List.map_ofFn,Fin.sum_ofFn]; rfl

private theorem sound_append {v : Fin n → Valuation} {a b : List (Cell n)} (x : Sound v a) (y : Sound v b) :
    Sound v (a++b) := fun p hp i => (List.mem_append.mp hp).elim (fun h => x p h i) (fun h => y p h i)

private theorem collect_sound {d} (v : Fin n → Valuation) (f : Fin d → List (Cell n))
    (a : ∀ t, Sound v (f t)) : Sound v (collect f) := by
  intro c hc i
  obtain ⟨l,mem,hin⟩ := List.mem_flatten.mp hc
  obtain ⟨idx,rfl⟩ := List.mem_ofFn.mp mem
  exact a idx _ hin i

variable {r : ℕ} (s : State n c) (rep : Fin r → Fin n)
abbrev PivotFor := PivotData s.plan (fun i a => total (rep i) (s.chart a))

private def held (u : PivotFor s rep) (j : Fin c) (a : Fin s.count) : List (Cell n) :=
  if a ∉ u.free ∧ u.rate a j = 1 then s.chart a else []

private def childFn {m : ℕ} {X : Type} (lr : Fin m → X × X) (j : Fin (m+m)) : X :=
  Sum.elim (fun a => (lr a).1) (fun a => (lr a).2) (finSumFinEquiv.symm j)

def nextState (u : PivotFor s rep)
    (lr : Fin u.free.card → List (Cell n) × List (Cell n)) : State n c where
  fixed j := s.fixed j ++ collect (held s rep u j)
  count := u.free.card + u.free.card
  chart := childFn lr
  plan.rate a j := childFn (fun t => (u.rate (u.freeIndex t) j,u.rate (u.freeIndex t) j)) a
  plan.nonneg a j := by unfold childFn; cases finSumFinEquiv.symm a <;> apply u.nonneg
  plan.total a := by unfold childFn; cases finSumFinEquiv.symm a <;> apply u.total

theorem nextState_sound (v : Fin n → Valuation) (hs : s.sound v) (u : PivotFor s rep) {lr}
    (h : ∀ a, Bisection v (s.chart (u.freeIndex a)) (lr a)) :
    (nextState s rep u lr).sound v := by
  constructor
  · intro j
    apply sound_append (hs.1 j) (collect_sound v _ ?_)
    intro a; unfold held
    split
    · exact hs.2 a
    · exact fun d hd => False.elim (List.not_mem_nil hd)
  · intro a
    change Sound v (childFn lr a)
    unfold childFn
    cases finSumFinEquiv.symm a with
    | inl t => exact (h t).1.choose_spec.1
    | inr t => exact (h t).1.choose_spec.2.1

theorem nextState_cap (v : Fin n → Valuation) {m : ℝ} (cap : s.cap m)
    (u : PivotFor s rep) {lr} (h : ∀ a, Bisection v (s.chart (u.freeIndex a)) (lr a)) :
    (nextState s rep u lr).cap ((3/4)*m) := by
  intro a
  change (∑ i, total i (childFn lr a)) ≤ _
  unfold childFn
  cases finSumFinEquiv.symm a with
  | inl t => exact (h t).2.1.trans (mul_le_mul_of_nonneg_left (cap _) (by norm_num))
  | inr t => exact (h t).2.2.trans (mul_le_mul_of_nonneg_left (cap _) (by norm_num))

theorem nextState_value (v : Fin n → Valuation) (u : PivotFor s rep) {lr}
    (h : ∀ a, Bisection v (s.chart (u.freeIndex a)) (lr a)) (i : Fin n) (j : Fin c) :
    (nextState s rep u lr).value i j = total i (s.fixed j) + rowTotal s.chart u.toPlan i j := by
  let f := fun a : Fin s.count => u.rate a j * total i (s.chart a)
  have fixedPart (a : Fin s.count) : total i (held s rep u j a) = if a ∈ u.free then 0 else f a := by
    by_cases free : a ∈ u.free
    · simp [held,free,total]
    · obtain ⟨owner,mono⟩ := u.frozen a free
      by_cases own : j = owner <;> simp [held,free,mono,f,own,total]
  have children : rowTotal (nextState s rep u lr).chart (nextState s rep u lr).plan i j =
      ∑ a ∈ u.free, f a := by
    unfold rowTotal
    let term (a : Fin (u.free.card + u.free.card)) :=
      (nextState s rep u lr).plan.rate a j * total i ((nextState s rep u lr).chart a)
    change ∑ a, term a = _
    rw [← (finSumFinEquiv (m := u.free.card) (n := u.free.card)).sum_comp term, Fintype.sum_sum_type]
    unfold term
    simp only [nextState,childFn,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [← sum_add_distrib]
    calc _ = ∑ a : Fin u.free.card, f (u.freeIndex a) := by
           apply sum_congr rfl; intro a _
           have H := ((h a).1.choose_spec.2.2.2 i).2
           rw [←mul_add,H]
         _ = ∑ a : {a // a ∈ u.free}, f a.val := u.freeIndex.sum_comp (fun t => f t.val)
         _ = _ := Finset.sum_coe_sort _ _
  change total i (s.fixed j ++ collect _) + _ = _
  rw [children,total_append,collect_value]
  simp_rw [fixedPart]
  unfold rowTotal
  change _ = total i (s.fixed j) + ∑ a, f a
  have hf := sum_add_sum_compl u.free f
  have other : (∑ a, if a ∈ u.free then 0 else f a) = ∑ a ∈ u.freeᶜ, f a := by
    have changeIf a : (if a ∈ u.free then 0 else f a) = (if a ∉ u.free then f a else 0) := by split <;> simp_all
    calc _ = ∑ a ∈ univ.filter (fun a => a ∉ u.free), f a := by
           rw [sum_filter]; exact sum_congr rfl (fun a _ => changeIf a)
         _ = _ := by congr 1; ext a; simp
  rw [other]; linarith

end
end Cake.NearCubic.Rounding
