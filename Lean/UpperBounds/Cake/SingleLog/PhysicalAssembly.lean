import Cake.SingleLog.PhysicalThreshold
import Cake.NearCubic.Grants
import Cake.NearCubic.ChartGeometry

/-! Assemble the marked quantities as actual lists of intervals. Two independent
bijections redistribute whole stocks. The covers hold for every point and every
observer, including those outside the active subproblem. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {n : ℕ} {J : Type*}

def firstStock {x y : J → J → ℝ} {d : ℝ} (X : Assignment x d) (Y : Assignment y d)
    (c : ℝ) (left right : J → Stock n) (j : J) : Stock n :=
  if chooseFirst X Y c j then left (X.ownerPiece j) else right (Y.ownerPiece j)

def otherStock {x y : J → J → ℝ} {d : ℝ} (X : Assignment x d) (Y : Assignment y d)
    (c : ℝ) (left right : J → Stock n) (j : J) : Stock n :=
  if chooseFirst X Y c j then right (Y.ownerPiece j) else left (X.ownerPiece j)

def finalStock {x y : J → J → ℝ} {d : ℝ} (X : Assignment x d) (Y : Assignment y d)
    (c : ℝ) (base left right grant : J → Stock n) (M N : Equiv.Perm J) (j : J) : Stock n :=
  base (M j) ++ firstStock X Y c left right j ++ (otherStock X Y c left right (N j) ++ grant (N j))

/-- Take w=atPoint t for exact geometric conservation, or byValue for
conservation in the units of an arbitrary measure. -/
theorem assembly_conserves [Fintype J] {x y : J → J → ℝ} {d : ℝ}
    (X : Assignment x d) (Y : Assignment y d) (c : ℝ) (base left right grant : J → Stock n)
    (M N : Equiv.Perm J) {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ j, w.cells (finalStock X Y c base left right grant M N j)) =
    (∑ j, w.cells (base j)) + ((∑ j, w.cells (left j)) + ∑ j, w.cells (right j)) +
    ∑ j, w.cells (grant j) := by
  have sel (j : J) : w.cells (firstStock X Y c left right j) =
      if chooseFirst X Y c j then w.cells (left (X.ownerPiece j)) else w.cells (right (Y.ownerPiece j)) := by
    by_cases h : chooseFirst X Y c j <;> simp [firstStock,h]
  have other (j : J) : w.cells (otherStock X Y c left right j) =
      if chooseFirst X Y c j then w.cells (right (Y.ownerPiece j)) else w.cells (left (X.ownerPiece j)) := by
    by_cases h : chooseFirst X Y c j <;> simp [otherStock,h]
  have cover := selected_leftover_cover X Y c (fun j => w.cells (left j)) (fun j => w.cells (right j))
  simp only [finalStock,Content.cells_append,Finset.sum_add_distrib,
    Equiv.sum_comp M (fun j => w.cells (base j)),
    Equiv.sum_comp N (fun j => w.cells (otherStock X Y c left right j)),
    Equiv.sum_comp N (fun j => w.cells (grant j))]
  rw [← add_assoc,add_assoc (∑ j, w.cells (base j)),Finset.sum_congr rfl (fun j _ => sel j),
    Finset.sum_congr rfl (fun j _ => other j),cover]

theorem firstStock_value {d : ℝ} (row : J → Fin n) (left right : J → Stock n)
    (X : Assignment (fun i j => total (row i) (left j)) d)
    (Y : Assignment (fun i j => total (row i) (right j)) d)
    (c : ℝ) (i j : J) :
    total (row i) (firstStock X Y c left right j) = selected X Y c i j := by
  by_cases h : chooseFirst X Y c j <;> simp [firstStock,selected,h]

theorem otherStock_value {d : ℝ} (row : J → Fin n) (left right : J → Stock n)
    (X : Assignment (fun i j => total (row i) (left j)) d)
    (Y : Assignment (fun i j => total (row i) (right j)) d)
    (c : ℝ) (i j : J) :
    total (row i) (otherStock X Y c left right j) = leftover X Y c i j := by
  by_cases h : chooseFirst X Y c j <;> simp [otherStock,leftover,h]

/-- The table used by the split proof is evaluated on precisely these
assembled physical bundles. -/
theorem finalStock_value {d : ℝ} (row : J → Fin n) (base left right grant : J → Stock n)
    (X : Assignment (fun i j => total (row i) (left j)) d)
    (Y : Assignment (fun i j => total (row i) (right j)) d)
    (c : ℝ) (M N : Equiv.Perm J) (i j : J) :
    total (row i) (finalStock X Y c base left right grant M N j) =
    total (row i) (base (M j)) + selected X Y c i j +
      (leftover X Y c i (N j) + total (row i) (grant (N j))) := by
  have add (u v : Stock n) : total (row i) (u++v) = total (row i) u + total (row i) v := by
    simp [total]
  simp only [finalStock,add,firstStock_value row,otherStock_value row]

theorem finalStock_sound {x y : J → J → ℝ} {d : ℝ} (X : Assignment x d)
    (Y : Assignment y d) (c : ℝ) (base left right grant : J → Stock n) (M N : Equiv.Perm J)
    (v : Fin n → Valuation) (sb : ∀ j, Sound v (base j)) (sl : ∀ j, Sound v (left j))
    (sr : ∀ j, Sound v (right j)) (sg : ∀ j, Sound v (grant j)) (j : J) :
    Sound v (finalStock X Y c base left right grant M N j) := by
  have add {u t : Stock n} (hu : Sound v u) (ht : Sound v t) : Sound v (u++t) := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hu a h
    · exact ht a h
  unfold finalStock
  apply add (add (sb _) _) (add _ (sg _))
  · unfold firstStock
    split <;> first | apply sl | apply sr
  · unfold otherStock
    split <;> first | apply sl | apply sr

end
end Cake.SingleLog.PhysicalSplit
