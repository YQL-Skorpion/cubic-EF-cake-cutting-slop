import Cake.Cubic.RecursiveCharts
import Cake.Cubic.CertificateDrainScale
import Mathlib.Data.Finset.Sort

/-! Shape of an accepted split and the exact arithmetic needed to leave
the protected residue to its smaller side. Repeated drain increments
preserve both orientations of the split margin. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Finset Set
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {v : Fin n → Valuation}

structure PartialBankAllocation (v : Fin n → Valuation) (entering : List (Cell n)) where
  awards : Fin n → List (Cell n)
  residue : List (Cell n)
  conserve : ∀ x, (∑ i, (atPoint x).cells (awards i)) + (atPoint x).cells residue =
    (atPoint x).cells entering
  fair : ∀ i j, (byValue (v i)).cells (awards j) ≤ (byValue (v i)).cells (awards i)
  residue_sound : Sound v residue
  residue_positive : ∀ i, 0 < total i residue

namespace PartialBankAllocation

variable {entering : List (Cell n)}

def append (before : PartialBankAllocation v entering)
    (next : PartialBankAllocation v before.residue) : PartialBankAllocation v entering where
  awards i := before.awards i ++ next.awards i
  residue := next.residue
  conserve x := by
    simp only [Content.cells_append, Finset.sum_add_distrib, add_assoc, next.conserve, before.conserve]
  fair i j := by simpa only [Content.cells_append] using add_le_add (before.fair i j) (next.fair i j)
  residue_sound := next.residue_sound
  residue_positive := next.residue_positive

theorem append_gap (before : PartialBankAllocation v entering)
    (next : PartialBankAllocation v before.residue) (scale : Fin n → ℝ) (i j : Fin n) {d : ℝ}
    (nonnegative : 0 ≤ scale i)
    (old : d ≤ scale i * ((byValue (v i)).cells (before.awards i) - (byValue (v i)).cells (before.awards j))) :
    d ≤ scale i * ((byValue (v i)).cells ((before.append next).awards i) -
      (byValue (v i)).cells ((before.append next).awards j)) := by
  apply old.trans
  unfold append
  simp only [Content.cells_append]
  apply mul_le_mul_of_nonneg_left _ nonnegative
  linarith [next.fair i j]

end PartialBankAllocation

def smallerSide (side : Finset (Fin n)) : Finset (Fin n) :=
  if 2 * side.card ≤ n then side else Finset.univ \ side

theorem smallerSide_card (side : Finset (Fin n)) :
    2 * (smallerSide side).card ≤ n := by
  unfold smallerSide
  split
  · assumption
  · have sum := Finset.card_sdiff_add_card_eq_card (show side ⊆ Finset.univ from Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at sum
    omega

def smallerNames (side : Finset (Fin n)) : Fin (smallerSide side).card ↪ Fin n :=
  ((smallerSide side).orderEmbOfFin rfl).toEmbedding

theorem smallerNames_range (side : Finset (Fin n)) :
    Set.range (smallerNames side) = smallerSide side :=
  Finset.range_orderEmbOfFin ..

structure BilateralSplit (v : Fin n → Valuation) (entering : List (Cell n)) where
  allocation : PartialBankAllocation v entering
  side : Finset (Fin n)
  side_nonempty : side.Nonempty
  other_nonempty : (Finset.univ \ side).Nonempty
  scale : Fin n → ℝ
  margin : ℝ
  scale_pos : ∀ i, 0 < scale i
  margin_pos : 0 < margin
  cross : ∀ i j, (i ∈ side ↔ j ∉ side) →
    margin ≤ scale i * ((byValue (v i)).cells (allocation.awards i) -
      (byValue (v i)).cells (allocation.awards j))

namespace BilateralSplit

variable {entering : List (Cell n)} (S : BilateralSplit v entering)

def appendDrain (increment : PartialBankAllocation v S.allocation.residue) : BilateralSplit v entering where
  allocation := S.allocation.append increment
  side := S.side
  side_nonempty := S.side_nonempty
  other_nonempty := S.other_nonempty
  scale := S.scale
  margin := S.margin
  scale_pos := S.scale_pos
  margin_pos := S.margin_pos
  cross i j h := S.allocation.append_gap increment S.scale i j (S.scale_pos i).le (S.cross i j h)

private theorem crossed {i j : Fin n} (hi : i ∉ Set.range (smallerNames S.side))
    (hj : j ∈ Set.range (smallerNames S.side)) : i ∈ S.side ↔ j ∉ S.side := by
  rw [smallerNames_range] at hi hj
  unfold smallerSide at hi hj
  by_cases h : 2 * S.side.card ≤ n
  · rw [if_pos h] at hi hj
    exact iff_of_false hi (not_not.mpr hj)
  · rw [if_neg h] at hi hj
    have first : i ∈ S.side := by
      by_contra outside
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩)
    exact iff_of_true first (Finset.mem_sdiff.mp hj).2

def toProtected (bankSmall : ∀ i, S.scale i * total i S.allocation.residue ≤ S.margin) :
    ProtectedBankSplit v entering where
  awards := S.allocation.awards
  bank := S.allocation.residue
  scale := S.scale
  margin := S.margin
  smaller := (smallerSide S.side).card
  childNames := smallerNames S.side
  population_half := smallerSide_card S.side
  scale_positive := S.scale_pos
  bank_sound := S.allocation.residue_sound
  bank_positive := S.allocation.residue_positive
  conserve := S.allocation.conserve
  fair := S.allocation.fair
  outside_margin i j hi hj := S.cross i j (S.crossed hi hj)
  fits i _ := bankSmall i

theorem shrink_pays_margin (increment : PartialBankAllocation v S.allocation.residue)
    {factor : ℝ} (positive : 0 < factor)
    (before : ∀ i, S.scale i * total i S.allocation.residue ≤ factor * S.margin)
    (ratio : ∀ i, total i increment.residue ≤ (1/factor) * total i S.allocation.residue) :
    ∀ i, (S.appendDrain increment).scale i * total i (S.appendDrain increment).allocation.residue ≤ S.margin := by
  intro i
  change S.scale i * total i increment.residue ≤ _
  calc
    _ ≤ S.scale i * ((1/factor) * total i S.allocation.residue) :=
      mul_le_mul_of_nonneg_left (ratio i) (S.scale_pos i).le
    _ = (1/factor) * (S.scale i * total i S.allocation.residue) := by ring
    _ ≤ (1/factor) * (factor * S.margin) := mul_le_mul_of_nonneg_left (before i) (by positivity)
    _ = S.margin := by field_simp

end BilateralSplit

end
end Cake.Cubic
