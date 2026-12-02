import Cake.NearCubic.Boundary
import Cake.NearCubic.Rounding

/-! The weighted-median bisection of Appendix A as an adaptive ordinary
Robertson–Webb protocol on a possibly disconnected cell. The two child masses
are derived from the returned physical pieces, for every selection of cut marks. -/
namespace Cake.NearCubic.Physical
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

private def pivot (mass pos : Fin n → ℝ) : Fin n :=
  (Rounding.median_exists pos (fun i => max (mass i) 0) (fun _ => le_max_right ..)).choose

private theorem pivot_spec (mass pos : Fin n → ℝ) (nn : ∀ i, 0 ≤ mass i) :
    (∑ i, mass i)/2 ≤ ∑ i ∈ univ.filter (fun i => pos i ≤ pos (pivot mass pos)), mass i ∧
    (∑ i, mass i)/2 ≤ ∑ i ∈ univ.filter (fun i => pos (pivot mass pos) ≤ pos i), mass i := by
  have h := (Rounding.median_exists pos (fun i => max (mass i) 0) (fun _ => le_max_right ..)).choose_spec
  change _ ≤ ∑ i ∈ univ.filter (fun i => pos i ≤ pos (pivot mass pos)), _ ∧
    _ ≤ ∑ i ∈ univ.filter (fun i => pos (pivot mass pos) ≤ pos i), _ at h
  simpa only [max_eq_left (nn _)] using h

omit [NeZero n] in
theorem total_nonneg (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C) (i : Fin n) :
    0 ≤ total i C := by
  apply List.sum_nonneg; intro a ha
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp ha
  exact (s c mem i).symm ▸ (v i).mass_nonneg ..

def bisect (C : List (Cell n)) : Dialogue (Fin n) (List (Cell n) × List (Cell n)) :=
  (Dialogue.gather n (fun i => mark i C (total i C / 2))).bind fun pos =>
    separate C (pos (pivot (fun i => total i C) pos))

def Bisection (v : Fin n → Valuation) (C : List (Cell n))
    (out : List (Cell n) × List (Cell n)) : Prop :=
  (∃ x, Boundary v C x out) ∧
  (∑ i, total i out.1) ≤ (3/4) * ∑ i, total i C ∧
  (∑ i, total i out.2) ≤ (3/4) * ∑ i, total i C

theorem bisect_checked (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C) :
    Dialogue.Checked v (Bisection v C) (2*n) (bisect C) := by
  classical
  let mass := fun i : Fin n => total i C
  have nn : ∀ i, 0 ≤ mass i := total_nonneg v C s
  have marks := Dialogue.gather_checked v n 1 _ _
    (fun i => mark_checked v i C s (mass i/2) (by linarith [nn i]) (by dsimp [mass]; linarith [nn i]))
  rw [Nat.mul_one] at marks
  rw [two_mul]
  apply marks.bind
  intro pos exactMark
  let x := pos (pivot mass pos)
  have med := pivot_spec mass pos nn
  have cut := separate_checked v C s x
  have result : Dialogue.Checked v (Bisection v C) n ((separate C x).bind Dialogue.ret) := by
    simpa using cut.bind Dialogue.ret (n := 0) (p' := Bisection v C) (by
      intro out h
      apply Dialogue.Checked.ret
      have ln := total_nonneg v out.1 h.1
      have rn := total_nonneg v out.2 h.2.1
      have amounts i := h.2.2.2 i
      have cap (i : Fin n) : total i out.1 ≤ mass i := by
        have cons := (amounts i).2
        dsimp [mass]; linarith [rn i]
      have high i (hi : i ∈ univ.filter (fun i => pos i ≤ x)) : mass i/2 ≤ total i out.1 := by
        rw [(amounts i).1,←(exactMark i).2]
        exact prefix_mono _ _ (mem_filter.mp hi).2
      have low i (hi : i ∈ univ.filter (fun i => x ≤ pos i)) : total i out.1 ≤ mass i/2 := by
        rw [(amounts i).1,←(exactMark i).2]
        exact prefix_mono _ _ (mem_filter.mp hi).2
      have parts := Rounding.weighted_median_shrink mass (fun i => total i out.1) _ _ ln cap high low med.1 med.2
      refine ⟨⟨x,h⟩,parts.1,?_⟩
      have rest (i : Fin n) : total i out.2 = mass i - total i out.1 := by
        have cons := (amounts i).2; dsimp [mass]; linarith
      simpa only [rest] using parts.2)
  have idBind (d : Dialogue (Fin n) (List (Cell n) × List (Cell n))) : d.bind Dialogue.ret = d := by
    induction d with
    | ret => rfl
    | ask q k ih => simp [Dialogue.bind, funext ih]
  simpa only [idBind] using result

end
end Cake.NearCubic.Physical
