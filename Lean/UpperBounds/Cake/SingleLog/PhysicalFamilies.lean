import Cake.NearCubic.Matching
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The two assignments of the finely distinguished pieces, in parent-bank units.
The piece indices range over positive buyers. Bijections record which physical
piece a buyer receives; all choices depend only on the table of observed values. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {I : Type*}

structure Assignment (a : I → I → ℝ) (spread : ℝ) where
  ownerPiece : Equiv.Perm I
  price : I → ℝ
  nonneg : ∀ j, 0 ≤ price j
  bounded : ∀ j, price j ≤ spread
  freePiece : ∃ j, price j = 0
  best : ∀ i j, a i j - price j ≤ a i (ownerPiece i) - price (ownerPiece i)

def Assignment.utility {a : I → I → ℝ} {d : ℝ} (X : Assignment a d) (i : I) :=
  a i (X.ownerPiece i) - X.price (X.ownerPiece i)

/-- In a complete assignment a price difference cannot exceed the spread
in the row of the buyer holding the cheaper piece. -/
theorem assignment_exists [Fintype I] [Nonempty I] (a : I → I → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (rows : ∀ i j l, a i j - a i l ≤ d) : Nonempty (Assignment a d) := by
  classical
  let G := fun (_ _ : I) => True
  have idOpen : Feasible G (Equiv.refl I) := fun _ => trivial
  have near : NearFavorite G a (Equiv.refl I) d :=
    fun i j _ => by simpa using (sub_le_iff_le_add'.mp (rows i j i))
  obtain ⟨M,opt⟩ := optimal_exists G a idOpen
  obtain ⟨p,_,supp,_,_⟩ := supporting_matching G a M (Equiv.refl I) opt idOpen hd near
  obtain ⟨t,_,high⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨⟨M, fun j => p t - p j, fun j => sub_nonneg.mpr (high j (mem_univ _)), ?_,
    ⟨t,sub_self _⟩, ?_⟩⟩
  · intro j
    have h := supp (M.symm j) t trivial
    rw [M.apply_symm_apply] at h
    linarith [rows (M.symm j) j t]
  · intro i j
    linarith [supp i j trivial]

/-- Uniform fine accuracy within one family transfers to net utility, even
when the coarse price bound is much larger. -/
theorem Assignment.utility_close {a : I → I → ℝ} {d ε v : ℝ}
    (X : Assignment a d) (i : I) (fine : ∀ j, |a i j - v| ≤ ε) :
    |X.utility i - v| ≤ ε := by
  obtain ⟨j,zero⟩ := X.freePiece
  have below := X.best i j
  rw [zero,sub_zero] at below
  obtain ⟨l,_⟩ := abs_le.mp (fine j)
  obtain ⟨_,u⟩ := abs_le.mp (fine (X.ownerPiece i))
  unfold Assignment.utility
  exact abs_le.mpr ⟨by linarith,by linarith [X.nonneg (X.ownerPiece i)]⟩

def chooseFirst {a b : I → I → ℝ} {d : ℝ} (X : Assignment a d)
    (Y : Assignment b d) (c : ℝ) (i : I) : Prop := c < X.utility i - Y.utility i

/-- Label indices in this table are the holders of the two original assignments. -/
def selected {a b : I → I → ℝ} {d : ℝ} (X : Assignment a d) (Y : Assignment b d)
    (c : ℝ) (i j : I) : ℝ := if chooseFirst X Y c j then a i (X.ownerPiece j) else b i (Y.ownerPiece j)

def leftover {a b : I → I → ℝ} {d : ℝ} (X : Assignment a d) (Y : Assignment b d)
    (c : ℝ) (i j : I) : ℝ := if chooseFirst X Y c j then b i (Y.ownerPiece j) else a i (X.ownerPiece j)

def selectedCredit {a b : I → I → ℝ} {d : ℝ} (X : Assignment a d) (Y : Assignment b d)
    (c : ℝ) (j : I) : ℝ :=
  if chooseFirst X Y c j then -X.price (X.ownerPiece j) - c else -Y.price (Y.ownerPiece j)

theorem selected_leftover_cover [Fintype I] {A : Type*} [AddCommMonoid A]
    {a b : I → I → ℝ} {d : ℝ} (X : Assignment a d) (Y : Assignment b d) (c : ℝ)
    (valueX valueY : I → A) :
    (∑ j, if chooseFirst X Y c j then valueX (X.ownerPiece j) else valueY (Y.ownerPiece j)) +
    (∑ j, if chooseFirst X Y c j then valueY (Y.ownerPiece j) else valueX (X.ownerPiece j)) =
    (∑ j, valueX j) + ∑ j, valueY j := by
  rw [← Equiv.sum_comp X.ownerPiece valueX, ← Equiv.sum_comp Y.ownerPiece valueY, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all [add_comm]

/-- Across the chosen sides the selected pieces retain the full threshold
margin in addition to ordinary price support. -/
theorem selected_margin {a b : I → I → ℝ} {d h c : ℝ} (X : Assignment a d)
    (Y : Assignment b d) (gap : ∀ i, h ≤ |X.utility i - Y.utility i - c|) (i j : I) :
    selected X Y c i j + selectedCredit X Y c j +
      (if (chooseFirst X Y c i ↔ chooseFirst X Y c j) then 0 else h) ≤
    selected X Y c i i + selectedCredit X Y c i := by
  have g := gap i
  have xb := X.best i (X.ownerPiece j)
  have yb := Y.best i (Y.ownerPiece j)
  by_cases hi : chooseFirst X Y c i <;> by_cases hj : chooseFirst X Y c j <;>
    simp [selected, selectedCredit, hi, hj] <;> try linarith
  · have gt : 0 < X.utility i - Y.utility i - c := sub_pos.mpr hi
    rw [abs_of_pos gt] at g
    unfold Assignment.utility at g
    linarith
  · have le : X.utility i - Y.utility i ≤ c := le_of_not_gt hi
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at g
    unfold Assignment.utility at g
    linarith

theorem selected_credit_range {a b : I → I → ℝ} {d g c : ℝ} (X : Assignment a d)
    (Y : Assignment b d) (cut : |c| ≤ g) (j l : I) :
    selectedCredit X Y c j - selectedCredit X Y c l ≤ d + 2*g := by
  obtain ⟨cl,cu⟩ := abs_le.mp cut
  unfold selectedCredit
  split <;> split <;> linarith [X.nonneg (X.ownerPiece j),X.nonneg (X.ownerPiece l),
    Y.nonneg (Y.ownerPiece j),Y.nonneg (Y.ownerPiece l),X.bounded (X.ownerPiece l),
    Y.bounded (Y.ownerPiece l)]

end
end Cake.SingleLog.PhysicalSplit
