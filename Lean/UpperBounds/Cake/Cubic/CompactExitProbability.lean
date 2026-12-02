import Cake.Cubic.CompactExitExecution
import Cake.Cubic.CompactFreshFixedProbability

/-! The compact opening retry stops after bounded equalization. The
unbounded repair is scheduled only for an already accepted small buffer. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory TranscriptMachine
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation} {bank : List (Cell n)}
variable {H : ChartTable n (Fin (CompactParameters.parentCount n))} {S : CompactStock H}
variable {menu : CompactMenuRun H S m CompactParameters.rounds} {R : menu.Run}
variable {p : CompactExitData n (CompactParameters.parentCount n)}

theorem compactExitEqualization_failure (cert : CompactExitCertificate menu R v bank CompactParameters.touched p)
    (hn : 2 ≤ n)
    (histogram : ∀ i, (∑ g, |H.numeric.raw i g - 1 / (CompactParameters.parentCount n : ℝ)|) / 2 ≤
      CompactParameters.histogramTolerance / (n : ℝ))
    (ref : Fin n) {snapshot} (picked : (R.snapshots.find? (fun s => decide (s.center = ref))) = some snapshot)
    (trained : compactRecordPoints (menu.samples ref) ∉ compactMissedCenter v ref H.cells S.physicalScale
      snapshot.entering CompactParameters.rounds (ENNReal.ofReal CompactParameters.trainingTolerance)) (π : ReplyPolicy v) :
    let cap := CompactParameters.proposalCount n
    let M := (compactExitEqualizationFamily ref cap).specialize p
    tapeLaw {tape | ¬ compactExitLarge p ∧
      (compactExitBalancedReadout ref cap
        (p,M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap)))).2 = none} ≤
      ENNReal.ofReal (1 / 50) := by
  dsimp only
  by_cases large : compactExitLarge p
  · simp [large]
  · let cap := CompactParameters.proposalCount n
    have official := CompactParameters.equalization_failure_fixed menu R hn cert.valid histogram cert.batch ref picked trained
      (compactExitGamma p) (compactExitGamma_nonnegative cert) (lt_of_not_ge large) (fun _ _ => ∅) (fun _ => ∅) π
    dsimp only at official
    rw [compactExitEqualization_small ref cap p large]
    simp_rw [compactExitBalancedReadout_exact, cert.prepared.scale_eq, cert.threshold]
    simp only [large, not_false_eq_true, true_and, cap]
    exact official

end
end Cake.Cubic
