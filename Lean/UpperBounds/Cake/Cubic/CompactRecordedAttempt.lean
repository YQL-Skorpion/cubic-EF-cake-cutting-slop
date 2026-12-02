import Cake.Cubic.CompactCouponExitAttempt
import Cake.Cubic.SplitTrialHistogram

/-! The irregular refinement is deterministic given legal replies.
Its actual stopped state supplies the priced charts to the bounded
training, coupon, and equalization attempt. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine HistogramProcedure
open scoped Classical ENNReal BigOperators
noncomputable section

set_option synthInstance.maxSize 512

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]
local notation "parents" => CompactParameters.parentCount n
local notation "cap" => CompactParameters.proposalCount n
local notation "β" => CompactParameters.histogramTolerance

theorem compactRecordedHistogram_passes {v : Fin n → Valuation} {bank : List (Cell n)}
    {H : Histogram n parents} {ref : Fin n} (hist : HistogramSpec v ref bank H)
    (noFailure : ¬(failedHistogramRow H ref β).isSome = true) :
    ∀ i, (∑ p, |H.numeric.raw i p - 1/(parents : ℝ)|)/2 ≤ β/(n : ℝ) := by
  have noneRow : failedHistogramRow H ref β = none := by
    cases row : failedHistogramRow H ref β with
    | none => rfl
    | some i => exact (noFailure (by rw [row]; rfl)).elim
  intro i
  have gap := ((failedHistogramRow_correct H ref β).2.mp noneRow) i
  simpa only [histogramDiscrepancy,hist.relative] using gap

variable (large : 2 ≤ n) (ref : Fin n)
variable {v : Fin n → Valuation} {bank : List (Cell n)} {H : Histogram n (CompactParameters.parentCount n)}
  (hist : HistogramSpec v ref bank H)
  (pass : ∀ i, (∑ p, |H.numeric.raw i p - 1/(CompactParameters.parentCount n : ℝ)|)/2 ≤
    CompactParameters.histogramTolerance/(n : ℝ))

section Outer

variable (sampleConstant : ℕ) (training : CompactTrainingPass sampleConstant)

local notation "m₀" => sampleConstant*n
local notation "F" => compactIrregularFamily (n := n) (q := parents)
local notation "G" => compactCouponExitFamily large ref m₀
local notation "L" => Family.specialize F H
local notation "R" => Family.specialize (ReadoutTrial.controller (compactRecordedAttempt large ref m₀)) H
local notation "Q" => 12582912*n^3
local notation "J" => compactThroughCouponHorizon n m₀ cap + compactFreshHorizon (parents+2*n) n cap
local notation "pick" => compactIrregularHandoff (n := n) (q := parents)
local notation "pickM" => measurable_compactIrregularHandoff (n := n) (q := parents)
local notation "opost" => CompactAccepted ref cap v bank H

private theorem compactRecorded_outer_time : (compactRecordedAttempt large ref m₀).stepsPred+1 = Q+J := by
  change compactAttemptStepsPred n m₀ + 1 = _
  rw [compactAttemptStepsPred_succ (by omega : 0 < n)]
  unfold compactAttemptHorizon
  rw [Nat.add_assoc]

include large hist pass in
private theorem compactRecorded_irregular_done (π : ReplyPolicy v) (tape : RandomTape) :
    (L).compile.stopped π tape Q := by
  have atStop := compactIrregularFamily_stopped H (CompactParameters.size_bounds large).2.1 hist.sound π tape
  have eq := (L).compile.state_freeze π tape (compactIrregularCharge_cubic H large pass) atStop
  change (L).compile.command ((L).compile.state π tape Q) = Instruction.finish
  rw [eq]
  exact atStop

include hist pass in
private theorem compactRecorded_tail_stops (π : ReplyPolicy v) (j : ℕ) (tape : RandomTape)
    (first : (L).compile.state π tape j ∈ (L).compile.atFirstStop j) (fresh : RandomTape) :
    let h := (L).compile.state π tape j
    ((G).specialize (pick (H,(L).decode h))).compile.stopped (π.withPrefix h) fresh J := by
  let h := (L).compile.state π tape j
  let irr := compactIrregularRead (H,(L).decode h)
  have done := ((L).compile.atFirstStop_iff π tape j).mp first |>.1
  have proper := (compactIrregularFamily_path H (CompactParameters.size_bounds large).2.1 hist.sound π tape j).2 done
  exact compactCouponExit_stopped large ref m₀ hist pass irr proper (π.withPrefix h) fresh

include hist pass in
theorem compactRecordedAttempt_stops (π : ReplyPolicy v) (tape : RandomTape) :
    (R).compile.stopped π tape ((compactRecordedAttempt large ref m₀).stepsPred+1) := by
  rw [compactRecorded_outer_time large ref sampleConstant]
  exact (F).bounded_handoff_stops G pick pickM H π Q J
    (compactRecorded_irregular_done large ref hist pass π) (fun j _ t first =>
      compactRecorded_tail_stops large ref hist pass sampleConstant π j t first) tape

include hist pass training in
theorem compactRecordedAttempt_failure (π : ReplyPolicy v) :
    tapeLaw {tape | (compactRecordedAttempt large ref m₀).readout
      (H,(R).decode ((R).compile.state π tape ((compactRecordedAttempt large ref m₀).stepsPred+1))) = none} ≤
      (2 : ℝ≥0∞)⁻¹ := by
  rw [compactRecorded_outer_time large ref sampleConstant]
  let firstPass : History → Bool := fun _ => true
  let accept z := (compactCouponExitRead large ref m₀ z).isSome
  have measured : Measurable accept :=
    measurable_option_isSome.comp (measurable_compactCouponExitRead large ref m₀)
  have second (j : ℕ) (_ : j ≤ Q) (tape : RandomTape)
      (first : (L).compile.state π tape j ∈ (L).compile.atFirstStop j) :
      let h := (L).compile.state π tape j
      firstPass h = true →
      let x := pick (H,(L).decode h)
      let N := (G).specialize x
      tapeLaw {fresh | accept (x,N.decode (N.compile.state (π.withPrefix h) fresh J)) ≠ true} ≤
        ENNReal.ofReal (4/100) := by
    let h := (L).compile.state π tape j
    let irr := compactIrregularRead (H,(L).decode h)
    have ready := ((L).compile.atFirstStop_iff π tape j).mp first |>.1
    have proper := (compactIrregularFamily_path H (CompactParameters.size_bounds large).2.1 hist.sound π tape j).2 ready
    dsimp only
    intro _
    have localFailure := compactCouponExit_failure large ref m₀ hist pass irr proper
      sampleConstant rfl training (π.withPrefix h)
    refine (measure_mono (t := {fresh | _}) ?_).trans localFailure
    intro fresh no
    exact Classical.not_not.mp (fun present => no (Option.isSome_iff_ne_none.mpr present))
  have aggregate := (F).bounded_handoff_rejection G pick pickM H π Q J
    (compactRecorded_irregular_done large ref hist pass π)
    (fun j _ t first => compactRecorded_tail_stops large ref hist pass sampleConstant π j t first)
    firstPass accept measurable_const measured second
  have half : ENNReal.ofReal (4/100) ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  refine ((measure_mono (t := {tape | accept _ ≠ true}) ?_).trans aggregate).trans ?_
  · intro tape miss
    change (compactCouponExitRead large ref m₀ (rightState (Family.handoff G pick H)
      ((R).decode ((R).compile.state π tape (Q+J))))).isSome ≠ true
    change compactCouponExitRead large ref m₀ (rightState (Family.handoff G pick H)
      ((R).decode ((R).compile.state π tape (Q+J)))) = none at miss
    rw [miss]
    intro impossible
    cases impossible
  · simpa [firstPass] using half

include hist pass in
theorem compactRecordedAttempt_path (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let h := (R).compile.state π tape j
    (∀ i u a, (R).compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
      ((R).compile.command h = Instruction.finish → ∀ out,
        (compactRecordedAttempt large ref m₀).readout (H,(R).decode h) = some out → opost out) := by
  let post z := ∀ out, compactCouponExitRead large ref m₀ z = some out → opost out
  have tail (k : ℕ) (prior : RandomTape) (first : (L).compile.state π prior k ∈ (L).compile.atFirstStop k)
      (fresh : RandomTape) (l : ℕ) :
      let h := (L).compile.state π prior k
      let x := pick (H,(L).decode h)
      let N := (G).specialize x
      let observed := N.compile.state (π.withPrefix h) fresh l
      (∀ i u a, N.compile.command observed = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
        (N.compile.command observed = Instruction.finish → post (x,N.decode observed)) := by
    let h := (L).compile.state π prior k
    let irr := compactIrregularRead (H,(L).decode h)
    have ready := ((L).compile.atFirstStop_iff π prior k).mp first |>.1
    have proper := (compactIrregularFamily_path H (CompactParameters.size_bounds large).2.1 hist.sound π prior k).2 ready
    exact compactCouponExit_path large ref m₀ hist pass irr proper (π.withPrefix h) fresh l
  exact (F).bounded_handoff_path G pick pickM H π post (fun tape j =>
    (compactIrregularFamily_path H (CompactParameters.size_bounds large).2.1 hist.sound π tape j).1) tail tape j

end Outer

theorem compactRecordedAttempt_retry (large : 2 ≤ n) (ref : Fin n) (sampleConstant : ℕ)
    (training : CompactTrainingPass sampleConstant) :
    RetryInput (compactRecordedAttempt large ref (sampleConstant*n)) (ref := ref)
      (on := fun H => ¬(failedHistogramRow H ref β).isSome = true) (CompactAccepted ref cap) := by
  constructor
  · intro v bank _ H hist quiet π tape
    exact compactRecordedAttempt_stops large ref hist (compactRecordedHistogram_passes hist quiet) sampleConstant π tape
  · intro v bank _ H hist quiet π
    exact compactRecordedAttempt_failure large ref hist (compactRecordedHistogram_passes hist quiet) sampleConstant training π
  · intro v bank _ H hist quiet π tape j i u a
    dsimp only
    intro cut
    exact (compactRecordedAttempt_path large ref hist (compactRecordedHistogram_passes hist quiet) sampleConstant π tape j).1 i u a cut
  · intro v bank _ H hist quiet π tape j out
    dsimp only
    intro stop got
    exact (compactRecordedAttempt_path large ref hist (compactRecordedHistogram_passes hist quiet) sampleConstant π tape j).2 stop out got

end
end Cake.Cubic
