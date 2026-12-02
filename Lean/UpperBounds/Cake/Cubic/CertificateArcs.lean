import Cake.NearCubic.ChartGeometry

/-! # An interval-query implementation of circular chart arcs

The exact value start and the requested length are inputs. Rotating a
disconnected chart only reorders already measured cells. The primitive
executes two chart splits using ordinary Cut and Eval queries. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical
noncomputable section

variable {n : ℕ}

structure ArcPieces (n : ℕ) where
  startLeft : List (Cell n)
  startRight : List (Cell n)
  arc : List (Cell n)
  rest : List (Cell n)

def circularChartCut (i : Fin n) (start length : ℝ) (C : List (Cell n)) :
    Dialogue (Fin n) (ArcPieces n) :=
  (split i start C).bind fun first =>
    (split i length (first.2 ++ first.1)).bind fun second =>
      .ret ⟨first.1, first.2, second.1, second.2⟩

def ArcPieces.Correct (out : ArcPieces n) (v : Fin n → Valuation) (i : Fin n)
    (C : List (Cell n)) (start length : ℝ) : Prop :=
  spec v i start C (out.startLeft, out.startRight) ∧
  spec v i length (out.startRight ++ out.startLeft) (out.arc, out.rest)

@[simp] theorem total_append (i : Fin n) (A B : List (Cell n)) :
    total i (A ++ B) = total i A + total i B := by simp [total]

theorem circularCut_value {out : ArcPieces n} {v : Fin n → Valuation} {i : Fin n}
    {C : List (Cell n)} {start length : ℝ} (h : out.Correct v i C start length) :
    total i out.arc = length ∧
    ∀ j, total j out.arc + total j out.rest = total j C := by
  exact ⟨h.2.2.2.2.1, fun j => (h.2.2.2.2.2 j).trans (by
    rw [total_append, add_comm]
    exact h.1.2.2.2.2 j)⟩

/-- A circular cut conserves every additive observation, including the
number of owners of each physical point when `w = atPoint x`. -/
theorem circularCut_conserves {out : ArcPieces n} {v : Fin n → Valuation} {i : Fin n}
    {C : List (Cell n)} {start length : ℝ} (h : out.Correct v i C start length)
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    w.cells out.arc + w.cells out.rest = w.cells C := by
  have first : w.cells out.startLeft + w.cells out.startRight = w.cells C :=
    h.1.2.2.1.conserves w
  have second : w.cells out.arc + w.cells out.rest = w.cells (out.startRight ++ out.startLeft) :=
    h.2.2.2.1.conserves w
  rw [second, Content.cells_append, add_comm]
  exact first

theorem circularCut_no_overlap {out : ArcPieces n} {v : Fin n → Valuation} {i : Fin n}
    {C : List (Cell n)} {start length : ℝ} (h : out.Correct v i C start length)
    (disjoint : ∀ x, (atPoint x).cells C ≤ 1) (x : ℝ) :
    (atPoint x).cells out.arc = 0 ∨ (atPoint x).cells out.rest = 0 := by
  have conservation := circularCut_conserves h (atPoint x)
  have hC := disjoint x
  omega

/-- At most `2(n+1)` individual queries are needed regardless of the
number of disconnected components. Exact endpoint masses are recorded in
all rows, and both cuts work for every legal reply. -/
theorem circularChartCut_checked (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (start length : ℝ) (cached : Sound v C)
    (startLower : 0 ≤ start) (startUpper : start ≤ total i C)
    (lengthLower : 0 ≤ length) (lengthUpper : length ≤ total i C) :
    Dialogue.Checked v (fun out => out.Correct v i C start length) (2 * (n + 1))
      (circularChartCut i start length C) := by
  unfold circularChartCut
  rw [two_mul]
  apply (split_checked v i start C cached startLower startUpper).bind (n := n + 1)
  rintro ⟨L, R⟩ first
  have cachedAgain : Sound v (R ++ L) := by
    intro c hc j
    rcases List.mem_append.mp hc with h | h
    · exact first.2.1 c h j
    · exact first.1 c h j
  have balance : total i (R ++ L) = total i C := by
    rw [total_append, add_comm]
    exact first.2.2.2.2 i
  have second := split_checked v i length (R ++ L) cachedAgain lengthLower
    (by rwa [balance])
  simpa using second.bind (n := 0) (p' := fun (out : ArcPieces n) => out.Correct v i C start length)
    (fun out => .ret ⟨L,R,out.1,out.2⟩) (fun _ hr => .ret ⟨first, hr⟩)

end
end Cake.Cubic
