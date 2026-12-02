import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.Attempt
import Cake.NearCubic.PhaseGeometry

/-! A proposal may start with arbitrarily many *already measured* individual
physical intervals. The all-row vertex step preserves every measured color
exactly, asks no query, and leaves at most n*c+1 single-interval active charts.
Consequently each later test is itself at most one physical interval. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Physical Finset
open scoped BigOperators
variable {n c d : ℕ}

private def belongs {r : ℕ} {p : Plan d c} {v : Fin r → Fin d → ℝ}
    (u : PivotData p v) (D : Fin d → Cell n) (j : Fin c) (a : Fin d) : List (Cell n) :=
  if a ∉ u.free ∧ u.rate a j = 1 then [D a] else []

def compressed (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i)) :
    State n c where
  fixed j := (List.ofFn (belongs u D j)).flatten
  count := u.free.card
  chart a := [D (u.freeIndex a)]
  plan.rate a j := u.rate (u.freeIndex a) j
  plan.nonneg a j := u.nonneg (u.freeIndex a) j
  plan.total a := u.total (u.freeIndex a)

theorem compressed_sound (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i))
    (v : Fin n → Valuation) (hs : ∀ a, Sound v [D a]) : (compressed p D u).sound v := by
  refine ⟨?_,fun a => hs _⟩
  intro j x hx i
  obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hx
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
  unfold belongs at mem; split at mem
  · exact hs a x mem i
  · simp at mem

theorem compressed_count (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i)) :
    (compressed p D u).count ≤ n*c+1 := u.few

theorem compressed_cap (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i))
    (unit : ∀ a i, (D a).mass i ≤ 1) : (compressed p D u).cap n := by
  intro a
  simpa [compressed,total] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => unit (u.freeIndex a) i)

theorem compressed_value (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i))
    (i : Fin n) (j : Fin c) : (compressed p D u).value i j = ∑ a, p.rate a j * (D a).mass i := by
  let f := fun a => u.rate a j*(D a).mass i
  have comb (l : List (List (Cell n))) : total i l.flatten = (l.map (total i)).sum := by
    induction l with
    | nil => rfl
    | cons a as ih => simp [total] at ih ⊢; exact ih
  have fixed : total i ((compressed p D u).fixed j) = ∑ a ∈ u.freeᶜ, f a := by
    change total i (List.ofFn _).flatten = _
    rw [comb,List.map_ofFn,Fin.sum_ofFn]
    have each (a : Fin d) : total i (belongs u D j a) = if a ∉ u.free then f a else 0 := by
      by_cases free : a ∈ u.free
      · simp [belongs,free,total]
      · obtain ⟨own,mono⟩ := u.frozen a free
        by_cases yes : j=own <;> simp [belongs,free,mono,yes,total,f]
    change (∑ a : Fin d, total i (belongs u D j a)) = _
    simp_rw [each]
    rw [←Finset.sum_filter]; congr 1; ext a; simp
  have free : rowTotal (compressed p D u).chart (compressed p D u).plan i j = ∑ a ∈ u.free, f a := by
    calc _ = ∑ a : Fin u.free.card, f (u.freeIndex a) := by
              change (∑ a : Fin u.free.card, u.rate (u.freeIndex a) j * total i [D (u.freeIndex a)]) = _
              exact Finset.sum_congr rfl (fun a _ => by simp [total,f])
         _ = ∑ a : {a // a ∈ u.free}, f a.val := u.freeIndex.sum_comp (fun a => f a.val)
         _ = _ := Finset.sum_coe_sort u.free f
  unfold State.value; rw [fixed,free,add_comm,Finset.sum_add_sum_compl]; exact u.preserved i j

theorem compressed_sheet (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i))
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    (compressed p D u).sheet w = ∑ a, w.cells [D a] := by
  have fixed (j : Fin c) : w.cells ((compressed p D u).fixed j) = ∑ a, w.cells (belongs u D j a) :=
    w.cells_collect _
  have each (a : Fin d) : (∑ j, w.cells (belongs u D j a)) = if a ∉ u.free then w.cells [D a] else 0 := by
    by_cases free : a ∈ u.free
    · simp [belongs,free]
    · obtain ⟨own,mono⟩ := u.frozen a free
      have one (j) : w.cells (belongs u D j a) = if j=own then w.cells [D a] else 0 := by
        by_cases eq : j=own <;> simp [belongs,free,mono,eq]
      simp [one,free]
  have active : (∑ a, w.cells ((compressed p D u).chart a)) = ∑ a ∈ u.free, w.cells [D a] := by
    calc _ = ∑ a : Fin u.free.card, w.cells [D (u.freeIndex a)] := rfl
         _ = ∑ a : {a // a ∈ u.free}, w.cells [D a.val] := u.freeIndex.sum_comp (fun a => w.cells [D a.val])
         _ = _ := Finset.sum_coe_sort u.free (fun a => w.cells [D a])
  unfold State.sheet; simp_rw [fixed]
  rw [Finset.sum_comm,active]; simp_rw [each]
  have fold : (∑ a, if a ∉ u.free then w.cells [D a] else 0) = ∑ a ∈ u.freeᶜ, w.cells [D a] := by
    rw [←Finset.sum_filter]; congr 1; ext a; simp
  rw [fold,add_comm,sum_add_sum_compl]

theorem Split.left_length {C L R : List Component} (cut : Split C L R) : L.length ≤ C.length := by
  induction cut with
  | start => simp
  | head _ _ ih => simpa using ih
  | inside => simp

theorem Split.right_length {C L R : List Component} (cut : Split C L R) : R.length ≤ C.length := by
  induction cut with
  | start => exact le_rfl
  | head _ _ ih => simp; omega
  | inside => simp

theorem Slice.length_le {C S : List Component} (sub : Slice C S) : S.length ≤ C.length := by
  induction sub with
  | whole => exact le_rfl
  | left p h ih => exact (Split.left_length h).trans ih
  | right p h ih => exact (Split.right_length h).trans ih

def SingletonTests (s : State n c) := ∀ a, (s.chart a).length ≤ 1

theorem compressed_single (p : Plan d c) (D : Fin d → Cell n) (u : PivotData p (fun i a => (D a).mass i)) :
    SingletonTests (compressed p D u) := fun _ => le_rfl

/-- Physical restarts collect only single original intervals after the all-row
prepass. A winning attempt exactly tiles the proposed physical bank. -/
theorem attempt_locality_exact [NeZero n] (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (t b l : ℕ) (owner : Fin c) (ledger : s.sound v) (single : SingletonTests s) :
    Dialogue.Checked v (fun
      | .restart _ tests => ∀ z ∈ tests, z.chart.length ≤ 1 ∧ ∀ x, (atPoint x).cells z.chart ≤ s.sheet (atPoint x)
      | .done pieces => ∀ x, (∑ j, (atPoint x).cells (pieces j)) = s.sheet (atPoint x))
      (rounds b l*((2*t*c+1)*(2*n))) (attempt s sig t b l owner) := by
  have run := phase_geometry v t _ _ (gap_positive b (l+1)) (le_refl (refTolerance n b l))
    (rounds b l) s sig ledger
  apply run.bind (n := 0)
  intro res h
  cases res with
  | restart e logs =>
    apply Dialogue.Checked.ret
    intro z hz; obtain ⟨a,sub⟩ := h z hz
    have len : z.chart.length ≤ (s.chart a).length := by simpa using Slice.length_le sub
    refine ⟨len.trans (single a),?_⟩
    intro x
    have subBound {origin final : List Component} (p : Physical.Slice origin final) :
        (atPoint x).chart final ≤ (atPoint x).chart origin := by
      induction p with
      | whole => exact le_rfl
      | left parent cut ih => have H := cut.conserves (atPoint x); omega
      | right parent cut ih => have H := cut.conserves (atPoint x); omega
    have bound : (atPoint x).cells z.chart ≤ (atPoint x).cells (s.chart a) := subBound sub
    have sum := Finset.single_le_sum (f := fun a => (atPoint x).cells (s.chart a))
      (fun i _ => Nat.zero_le _) (mem_univ a)
    exact bound.trans (sum.trans (Nat.le_add_left ..))
  | done out e logs =>
    exact .ret (fun x => (out.finish_sheet (atPoint x) owner).trans (h.1 x))

theorem attempt_locality [NeZero n] (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (t b l : ℕ) (owner : Fin c) (depth : l≤b) (ledger : s.sound v) (single : SingletonTests s) :
    Dialogue.Checked v (fun
      | .restart _ tests => ∀ z ∈ tests, z.chart.length ≤ 1 ∧ ∀ x, (atPoint x).cells z.chart ≤ s.sheet (atPoint x)
      | .done pieces => ∀ x, (∑ j, (atPoint x).cells (pieces j)) = s.sheet (atPoint x))
      (100*(b+1)^2*((2*t*c+1)*(2*n))) (attempt s sig t b l owner) := by
  have run := phase_geometry v t _ _ (gap_positive b (l+1)) (le_refl (refTolerance n b l))
    (rounds b l) s sig ledger
  apply Dialogue.Checked.larger (m := rounds b l*((2*t*c+1)*(2*n)))
    (more := Nat.mul_le_mul_right _ (rounds_bound depth))
  apply run.bind (n := 0)
  intro res h
  cases res with
  | restart e logs =>
    apply Dialogue.Checked.ret
    intro z hz; obtain ⟨a,sub⟩ := h z hz
    have len : z.chart.length ≤ (s.chart a).length := by simpa using Slice.length_le sub
    refine ⟨len.trans (single a),?_⟩
    intro x
    have subBound {origin final : List Component} (p : Physical.Slice origin final) :
        (atPoint x).chart final ≤ (atPoint x).chart origin := by
      induction p with
      | whole => exact le_rfl
      | left parent cut ih => have H := cut.conserves (atPoint x); omega
      | right parent cut ih => have H := cut.conserves (atPoint x); omega
    have bound : (atPoint x).cells z.chart ≤ (atPoint x).cells (s.chart a) := subBound sub
    have sum := Finset.single_le_sum (f := fun a => (atPoint x).cells (s.chart a))
      (fun i _ => Nat.zero_le _) (mem_univ a)
    exact bound.trans (sum.trans (Nat.le_add_left ..))
  | done out e logs =>
    exact .ret (fun x => (out.finish_sheet (atPoint x) owner).trans (h.1 x))

/-- Physical restarts collect only single original intervals after the all-row
prepass. A winning attempt exactly tiles the proposed physical bank. -/
theorem attempt_geometry [NeZero n] (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (t b l : ℕ) (owner : Fin c) (depth : l≤b) (ledger : s.sound v) (single : SingletonTests s) :
    Dialogue.Checked v (fun
      | .restart _ tests => ∀ z ∈ tests, z.chart.length ≤ 1
      | .done pieces => ∀ x, (∑ j, (atPoint x).cells (pieces j)) = s.sheet (atPoint x))
      (100*(b+1)^2*((2*t*c+1)*(2*n))) (attempt s sig t b l owner) := by
  have run := phase_geometry v t _ _ (gap_positive b (l+1)) (le_refl (refTolerance n b l))
    (rounds b l) s sig ledger
  apply Dialogue.Checked.larger (m := rounds b l*((2*t*c+1)*(2*n)))
    (more := Nat.mul_le_mul_right _ (rounds_bound depth))
  apply run.bind (n := 0)
  intro res h
  cases res with
  | restart e logs =>
    apply Dialogue.Checked.ret
    intro z hz; obtain ⟨a,sub⟩ := h z hz
    have len : z.chart.length ≤ (s.chart a).length := by simpa using Slice.length_le sub
    exact len.trans (single a)
  | done out e logs =>
    exact .ret (fun x => (out.finish_sheet (atPoint x) owner).trans (h.1 x))

end
end Cake.NearCubic.Rounding
