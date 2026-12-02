import Cake.Cubic.CompactParameters
import Cake.Cubic.CompactPhysicalExit
import Cake.Cubic.DrainRepairedEntry
import Cake.Cubic.DrainCouponContinuation

/-! The compact buffer pays the defects of the reference bins. Keep the
pre-existing bilateral awards fixed while the drain repairs these bins. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market Market.RecordedMarket
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} [NeZero n] {v : Fin n → Valuation} {entering : List (Cell n)}

omit [NeZero n] in
theorem EqualizedResidue.compactRepair_ready (hn : 2 ≤ n) (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation (CompactParameters.bufferFraction n S.margin)
      (CompactParameters.comparisonMultiplier n * S.margin)) :
    (∀ i, 0 < total i R.buffer) ∧
    (∀ i j, (total i (R.bins j) - total i (R.bins i)) / total i R.buffer ≤ CompactParameters.repairTolerance n) ∧
    (∀ i, residueShare S.allocation R.buffer i ≤
      CompactParameters.residualFactor * (n : ℝ) ^ 6 * S.margin) := by
  have params := CompactParameters.repairTolerance_bounds hn
  have mult : 0 < CompactParameters.comparisonMultiplier n := by
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    unfold CompactParameters.comparisonMultiplier
    positivity
  obtain ⟨positive, defect, buffer⟩ := R.repairable (mul_pos mult S.margin_pos) params.1 params.2 rfl
  refine ⟨positive, defect, fun i => (buffer i).trans ?_⟩
  have factor := (CompactParameters.comparison_bounds hn (height := 0) (by norm_num)).2
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have H : 5 * (CompactParameters.comparisonMultiplier n * S.margin) / CompactParameters.repairTolerance n ≤
      32 * (n : ℝ) * (CompactParameters.comparisonMultiplier n * S.margin) / CompactParameters.repairTolerance n := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [one])
      (mul_nonneg mult.le S.margin_pos.le)) params.1.le
  refine H.trans ?_
  calc
    _ ≤ 32 * (n : ℝ) * ((2048 * 2097153 : ℝ) * (n : ℝ)^3 * S.margin) / CompactParameters.repairTolerance n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right factor S.margin_pos.le) (by positivity)) params.1.le
    _ = _ := by unfold CompactParameters.repairTolerance CompactParameters.residualFactor; field_simp; ring

theorem EqualizedResidue.compactRepair_defect (hn : 2 ≤ n) (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation (CompactParameters.bufferFraction n S.margin)
      (CompactParameters.comparisonMultiplier n * S.margin))
    {a : ℝ} (market : RecordedMarket n a) (input : ∀ i, market.chart.rowTotal i = total i R.buffer) :
    market.OldLabelDefect R.bins := fun i j => by
  rw [input]
  exact (R.compactRepair_ready hn S).2.1 i j

def EqualizedResidue.appendSuccessfulRepair {γ ε : ℝ} (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation γ ε) {a : ℝ} (market : RecordedMarket n a)
    (matching : ∀ x, market.content (atPoint x) = (atPoint x).cells R.buffer)
    {out : DrainOutput n}
    (checked : DrainTrialInput.DrainOutputCertified (D := market.repairedDrainInput R.bins) (v := v) out) :
    BilateralSplit v entering := by
  let increment : PartialBankAllocation v S.allocation.residue :=
    ⟨out.1, out.2, ?_, ?_, checked.residueSound, checked.residuePositive⟩
  · exact S.appendDrain increment
  · intro x
    have keep := checked.conserve (atPoint x)
    rw [market.repairedDrainInput_content, matching] at keep
    exact keep.trans (R.conserve x)
  · intro i j
    rw [cells_actual (checked.awardsSound j), cells_actual (checked.awardsSound i)]
    apply le_of_mul_le_mul_left _ (market.rawScale_positive i)
    have margin := checked.margin i j
    simp only [repairedDrainInput, drainInput, sub_self, zero_add, pricedRowValue] at margin
    linarith only [margin]

theorem EqualizedResidue.compactRepair_residue_bound (hn : 2 ≤ n) (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation (CompactParameters.bufferFraction n S.margin)
      (CompactParameters.comparisonMultiplier n * S.margin))
    (normalized : ∀ i, S.scale i * total i S.allocation.residue = 1)
    {a : ℝ} (market : RecordedMarket n a)
    (matching : ∀ x, market.content (atPoint x) = (atPoint x).cells R.buffer)
    {out : DrainOutput n}
    (checked : DrainTrialInput.DrainOutputCertified (D := market.repairedDrainInput R.bins) (v := v) out)
    (supply : ∀ i, total i out.2 ≤ total i R.buffer) (i : Fin n) :
    let split := R.appendSuccessfulRepair S market matching checked
    split.scale i * total i split.allocation.residue ≤ CompactParameters.residualFactor * (n : ℝ)^6 * split.margin := by
  change S.scale i * total i out.2 ≤ _
  have h := (R.compactRepair_ready hn S).2.2 i
  unfold residueShare at h
  have val : S.scale i * total i R.buffer = total i R.buffer / total i S.allocation.residue := by
    apply (eq_div_iff (S.allocation.residue_positive i).ne').2
    calc
      _ = (S.scale i * total i S.allocation.residue) * total i R.buffer := by ring
      _ = _ := by rw [normalized i, one_mul]
  rw [← val] at h
  exact (mul_le_mul_of_nonneg_left (supply i) (S.scale_pos i).le).trans h

end
end Cake.Cubic
