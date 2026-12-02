import Cake.NearCubic.RoundState

namespace Cake.NearCubic.Rounding
open Physical Finset
noncomputable section
open Classical
variable {n c : ℕ}

/-- All remaining fractional cells can be assigned to a single named color. -/
def State.finish (s : State n c) (owner j : Fin c) : List (Cell n) :=
  s.fixed j ++ if j=owner then (List.ofFn s.chart).flatten else []

private theorem all_cells (s : State n c) (i : Fin n) :
    total i (List.ofFn s.chart).flatten = ∑ a, total i (s.chart a) := by
  have flatten (cs : List (List (Cell n))) : total i cs.flatten = (cs.map (total i)).sum := by
    induction cs with
    | nil => rfl
    | cons a as ih => simp [total] at ih ⊢; exact ih
  rw [flatten,List.map_ofFn,Fin.sum_ofFn]; rfl

theorem State.finish_error (s : State n c) (v : Fin n → Valuation) (sound : s.sound v)
    (owner i j) (m : ℝ) (cap : s.cap m) :
    |total i (s.finish owner j) - s.value i j| ≤ s.count*m := by
  have nn (a : Fin s.count) (i : Fin n) := total_nonneg v _ (sound.2 a) i
  have capRow (a : Fin s.count) : total i (s.chart a) ≤ m :=
    (single_le_sum (fun t _ => nn a t) (mem_univ i)).trans (cap a)
  have capTotal : ∑ a, total i (s.chart a) ≤ s.count*m := by
    simpa using sum_le_sum (s := univ) (fun a _ => capRow a)
  have lo : 0 ≤ rowTotal s.chart s.plan i j := sum_nonneg fun a _ => mul_nonneg (s.plan.nonneg a _) (nn a i)
  have hi : rowTotal s.chart s.plan i j ≤ ∑ a, total i (s.chart a) := by
    apply sum_le_sum
    intro a _
    have co : s.plan.rate a j ≤ 1 := (single_le_sum (fun t _ => s.plan.nonneg a t) (mem_univ j)).trans_eq (s.plan.total a)
    simpa using mul_le_mul_of_nonneg_right co (nn a i)
  have split (a b : List (Cell n)) : total i (a++b) = total i a + total i b := by simp [total]
  by_cases eq : j=owner
  · simp only [State.finish,eq,if_true,split,all_cells,State.value]
    subst j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [State.finish,eq,if_false,List.append_nil,State.value]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem State.finish_sound (s : State n c) (v : Fin n → Valuation) (sound : s.sound v)
    (o j) : Sound v (s.finish o j) := by
  intro p hp i
  rcases List.mem_append.mp hp with old | new
  · exact sound.1 _ p old i
  · split at new
    · obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp new
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
      exact sound.2 _ p hp i
    · simp at new

end
end Cake.NearCubic.Rounding
