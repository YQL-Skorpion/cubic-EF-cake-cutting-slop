import Cake.Cubic.CompactParameters
import Cake.Cubic.CompactFreshAcceptance

/-! Fixed equalizer failure budget on a successful compact coupon stage
with a good reference-center training sample. -/
namespace Cake.Cubic.CompactParameters

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation}
    {H : ChartTable n (Fin (parentCount n))} {S : CompactStock H}

theorem equalization_failure_fixed (menu : CompactMenuRun H S m rounds) (R : menu.Run)
    (hn : 2 ≤ n) (valid : (compactTrainingTable H menu.samples).Valid v)
    (histogram : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    {goal : Fin n → ℝ} {out : CompactCouponBatch n}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) touched goal (List.finRange n)
      (menu.couponStock R) out)
    (ref : Fin n) {snapshot} (picked : (R.snapshots.find? (fun s => decide (s.center = ref))) = some snapshot)
    (trained : compactRecordPoints (menu.samples ref) ∉ compactMissedCenter v ref H.cells S.physicalScale
      snapshot.entering rounds (ENNReal.ofReal trainingTolerance))
    (γ : ℝ) (γLow : 0 ≤ γ) (γHigh : γ < 1 / (8 * (n : ℝ)))
    (render : CompactFreshOutput n → Allocation (Fin n)) (fallback : Allocation (Fin n)) (π : ReplyPolicy v) :
    let cap := proposalCount n
    let test := menu.couponThreshold R ref
    let M := compactFreshEqualizationMachine out ref S.physicalScale test γ cap render fallback
    tapeLaw {tape | compactFreshReadout out ref S.physicalScale test γ cap
      (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length n cap))) = none} ≤
      ENNReal.ofReal (1 / 50) := by
  have limits := size_bounds hn
  have original : 0 < H.rowTotal ref := H.row_pos ref
  have raw := (menu.couponResidue_raw_bounds R valid cert hn limits.2.1 basic.2.2.1 limits.2.2.1
    limits.2.2.2.1 histogram ref).1
  have width : 0 < total ref out.residue := (by positivity : (0 : ℝ) < 3 / 4 * H.rowTotal ref).trans_le
    ((le_div_iff₀ original).mp raw)
  have bad := menu.couponResidue_bin_failure_le_one_percent R valid cert hn limits.2.1 basic.2.2.1 limits.2.2.1
    limits.2.2.2.1 limits.2.2.2.2.2 histogram ref picked trained
  let μ := Measure.pi (fun _ : Fin out.parentFragments.length => uniformUnit)
  let E := compactBadInitialSeeds v out ref S.physicalScale (menu.couponThreshold R ref)
  have initial : μ E ≤ ENNReal.ofReal (1 / 100) := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by norm_num)).mpr bad
  have main := compactFreshEqualization_failure_le out ref S.physicalScale (menu.couponThreshold R ref) γ
    (proposalCount n) render fallback cert (menu.couponStock_sound R valid) width γLow γHigh
    (by unfold proposalCount; omega) π
  refine main.trans ?_
  refine (add_le_add initial (equalizer_retries_budget hn)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  norm_num

end
end Cake.Cubic.CompactParameters
