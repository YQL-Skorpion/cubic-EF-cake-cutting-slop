import Cake.Cubic.SplitRecursion
import Cake.Cubic.CertificateCompletion

/-! Exact outcomes at the end of compact equalization. The tests can skip
equalization when the recorded split is already large, finish directly
at zero margin, or invoke the drain to repair the regular bundles. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators
noncomputable section

variable {n : ℕ} {v : Fin n → Valuation} {entering : List (Cell n)}

def residueShare (P : PartialBankAllocation v entering) (C : List (Cell n)) (i : Fin n) : ℝ :=
  total i C / total i P.residue

structure EqualizedResidue (P : PartialBankAllocation v entering) (γ ε : ℝ) where
  bins : Fin n → List (Cell n)
  buffer : List (Cell n)
  bins_sound : ∀ i, Sound v (bins i)
  buffer_sound : Sound v buffer
  conserve : ∀ x, (∑ i, (atPoint x).cells (bins i)) + (atPoint x).cells buffer =
    (atPoint x).cells P.residue
  equal : ∀ i j, |residueShare P (bins j) i - (1-γ) / (n : ℝ)| ≤ ε
  buffer_equal : ∀ i, |residueShare P buffer i - γ| ≤ ε

namespace EqualizedResidue

def complete_zero {P : PartialBankAllocation v entering} (R : EqualizedResidue P 0 0)
    (empty : R.buffer = []) : FairBankAllocation v entering := by
  refine ⟨fun i => P.awards i ++ R.bins i, ?_, ?_⟩
  · intro x
    have supply := R.conserve x
    rw [empty, Content.cells_nil, add_zero] at supply
    simp only [Content.cells_append, Finset.sum_add_distrib, supply, P.conserve]
  · intro i j
    have equal (k : Fin n) : total i (R.bins k) / total i P.residue =
        (1 : ℝ)/(n : ℝ) := by
      have certificate := R.equal i k
      change |total i (R.bins k) / total i P.residue - (1-0) / (n : ℝ)| ≤ 0 at certificate
      rw [sub_zero] at certificate
      obtain ⟨lo,hi⟩ := abs_le.mp certificate
      linarith
    have agreed := (div_left_inj' (P.residue_positive i).ne').mp ((equal j).trans (equal i).symm)
    simp only [Content.cells_append, cells_actual (R.bins_sound j) i, cells_actual (R.bins_sound i) i, agreed]
    exact add_le_add_left (P.fair i j) _

theorem repairable {P : PartialBankAllocation v entering} {γ ε τ : ℝ}
    (R : EqualizedResidue P γ ε) (positive : 0 < ε) (threshold : 0 < τ) (tauSmall : τ ≤ 1)
    (size : γ = 4*ε/τ) :
    (∀ i, 0 < total i R.buffer) ∧
      (∀ i j, (total i (R.bins j) - total i (R.bins i)) / total i R.buffer ≤ τ) ∧
      (∀ i, residueShare P R.buffer i ≤ 5*ε/τ) := by
  have estimates (i j : Fin n) := small_buffer_defect positive threshold tauSmall size
    (R.buffer_equal i) (approximate_equal_defect (R.equal i i) (R.equal i j))
  refine ⟨?_, ?_, fun i => (estimates i i).2.2⟩
  · intro i
    have pos := (estimates i i).1
    exact (div_pos_iff_of_pos_right (P.residue_positive i)).mp pos
  · intro i j
    have e := (estimates i j).2.1
    change (total i (R.bins j) / total i P.residue - total i (R.bins i) / total i P.residue) /
        (total i R.buffer / total i P.residue) ≤ τ at e
    rw [← sub_div, div_div_div_cancel_right₀ (P.residue_positive i).ne'] at e
    exact e

end EqualizedResidue

theorem BilateralSplit.largeBuffer_residue_bound (S : BilateralSplit v entering)
    {M L τ γ : ℝ} (Mn : 0 ≤ M)
    (size : γ = 4*(L*S.margin)/τ) (large : 1/(8*(n : ℝ)) ≤ γ)
    (residueBound : ∀ i, S.scale i * total i S.allocation.residue ≤ M) :
    ∀ i, S.scale i * total i S.allocation.residue ≤
      (M * (32*(n : ℝ)*L/τ)) * S.margin := by
  intro i
  have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have estimate := omitted_buffer_bound positive size large
  calc
    _ ≤ M := residueBound i
    _ = M * 1 := (mul_one _).symm
    _ ≤ M * ((32*(n : ℝ)*L/τ)*S.margin) := mul_le_mul_of_nonneg_left estimate Mn
    _ = _ := by ring

end
end Cake.Cubic
