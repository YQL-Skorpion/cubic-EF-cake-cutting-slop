import Cake.NearCubic.Rechart
import Mathlib.Data.List.OfFn
import Cake.NearCubic.ChartPainting

/-! Enumerating rebuilt atoms and transporting the old row values and test-set
readings. Finite reindexing and summation are free transcript computations. -/
namespace Cake.NearCubic.Physical
noncomputable section
open Classical Finset
open scoped BigOperators
variable {n d : ℕ}

abbrev Address (D : Fin d → Cell n) (marks : List UnitPoint) :=
  (a : Fin d) × Fin (fragments marks (D a).interval).length

abbrev addressCount (D : Fin d → Cell n) (marks : List UnitPoint) := Fintype.card (Address D marks)

def locateAtom (D : Fin d → Cell n) (marks : List UnitPoint) :
    Fin (addressCount D marks) ≃ Address D marks := (Fintype.equivFin _).symm

def getPiece (D : Fin d → Cell n) (marks : List UnitPoint) (h : Address D marks) : Component :=
  (fragments marks (D h.1).interval).get h.2

def expanded (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (a : Fin (addressCount D marks)) : Cell n :=
  let h := locateAtom D marks a
  reconstructed D marks read h.1 (getPiece D marks h)

theorem expanded_sound (v : Fin n → Valuation) (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (sound : ∀ a, Sound v [D a])
    (rec : ∀ q a, interior (D a).interval (marks.get q) →
      ∀ i, read q i = (v i).mass (D a).interval.left (marks.get q)) :
    ∀ a, Sound v [expanded D marks read a] := fun a =>
  reconstructed_sound v D marks read sound rec _ _ (List.get_mem ..)

private theorem list_sum {A S : Type*} [AddCommMonoid A] (l : List S) (f : S → A) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [←Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f)
  
theorem expanded_content {A : Type*} [AddCommMonoid A] (w : Content A) (D : Fin d → Cell n)
    (marks : List UnitPoint) (read : Fin marks.length → Fin n → ℝ) :
    (∑ a, w.cells [expanded D marks read a]) = ∑ a, w.cells [D a] := by
  have one (j : Fin d) : (∑ q : Fin (fragments marks (D j).interval).length,
      w.weight ((fragments marks (D j).interval).get q)) = w.weight (D j).interval :=
    (list_sum _ _).trans (fragments_sum w marks _)
  calc _ = ∑ a : Address D marks, w.weight (getPiece D marks a) := by
            have H := (locateAtom D marks).sum_comp (fun a => w.weight (getPiece D marks a))
            simpa [expanded,reconstructed,Content.cells,Content.chart] using H
       _ = _ := by rw [Fintype.sum_sigma]; simp only [getPiece,one,Content.cells,Content.chart,
                    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem expanded_sum (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (v : Fin n → Valuation)
    (oldSound : ∀ a, Sound v [D a]) (newSound : ∀ a, Sound v [expanded D marks read a])
    (i : Fin n) (rate : Fin d → ℝ) :
    (∑ a, (expanded D marks read a).mass i * rate (locateAtom D marks a).1) =
      ∑ a, (D a).mass i * rate a := by
  have each (a) := newSound a (expanded D marks read a) (by simp) i
  have one (j : Fin d) : ∑ q : Fin (fragments marks (D j).interval).length,
      ((fragments marks (D j).interval).get q).value (v i) = (D j).mass i :=
    (list_sum _ _).trans ((fragments_sum (byValue (v i)) marks _).trans (oldSound j (D j) (by simp) i).symm)
  calc _ = ∑ a : Address D marks, (getPiece D marks a).value (v i) * rate a.1 := by
            rw [←(locateAtom D marks).sum_comp]
            apply Finset.sum_congr rfl
            intro a _; rw [each]; rfl
       _ = _ := by rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl
                   intro j _; simp only [getPiece,←Finset.sum_mul,one]

theorem fragments_nonempty (marks : List UnitPoint) (c : Component) : fragments marks c ≠ [] := by
  induction marks generalizing c with
  | nil => simp [fragments]
  | cons p rest ih =>
    unfold fragments; split
    next h => simp [ih]
    next => exact ih _

theorem expanded_positive {D : Fin d → Cell n} (marks : List UnitPoint) (hd : 0<d) :
    0 < addressCount D marks := by
  let a : Fin d := ⟨0,hd⟩
  have h := List.length_pos_iff.mpr (fragments_nonempty marks (D a).interval)
  exact Fintype.card_pos_iff.mpr ⟨⟨a,⟨0,h⟩⟩⟩

end
end Cake.NearCubic.Physical
