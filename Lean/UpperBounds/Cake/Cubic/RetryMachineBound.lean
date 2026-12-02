import Cake.Cubic.RetryMachineExecution

/-! Apply the conditional probability and expected bill theorem to an
actual resettable trial. The local policy may be the one induced by any
prior transcript. -/

namespace Cake.Cubic.TranscriptMachine.CappedTrial

open MeasureTheory Set
open scoped ENNReal
noncomputable section
open scoped Classical

variable {ι S : Type*} [MeasurableSpace ι] [MeasurableSpace S]
variable (T : CappedTrial ι S) (fallback : Allocation ι)
variable {v : ι → NearCubic.Valuation} (π : ReplyPolicy v)

local notation "R" => T.retry fallback

def rejects (π : ReplyPolicy v) : Set RandomTape := T.trialState π ⁻¹' T.acceptedᶜ

theorem measurableSet_rejects : MeasurableSet (T.rejects π) :=
  T.measurable_trialState π T.measurableSet_accepted.compl

theorem window_failure_eq (m : ℕ) (h : History) (reset : (R).decode h = .inl (0,T.machine.initial)) :
    blockLaw (RandomProtocol.trialWindow m T.length)
      (Prod.mk h ⁻¹' (R).compile.failsWindow π m T.length) =
      tapeLaw (T.rejects (π.withPrefix h)) := by
  let runner := T.retry fallback
  have windowMeasured : MeasurableSet (runner.compile.failsWindow π m T.length) :=
    (runner.compile.measurable_runWindow π m T.length) runner.compile.measurableSet_pendingHistory
  have sectionMeasured : MeasurableSet (Prod.mk h ⁻¹' runner.compile.failsWindow π m T.length) :=
    windowMeasured.preimage (show Measurable (Prod.mk h : Block (RandomProtocol.trialWindow m T.length) → _)
      from measurable_const.prodMk measurable_id)
  rw [← tapeLaw_block, Measure.map_apply (measurable_block _) sectionMeasured]
  have events : (fun tape : RandomTape => (RandomProtocol.trialWindow m T.length).restrict tape) ⁻¹'
      (Prod.mk h ⁻¹' runner.compile.failsWindow π m T.length) =
      suffixTape m ⁻¹' T.rejects (π.withPrefix h) := by
    ext tape
    change runner.compile.command (runner.compile.runWindow π m T.length h
      ((RandomProtocol.trialWindow m T.length).restrict tape)) ≠ Instruction.finish ↔
      T.trialState (π.withPrefix h) (suffixTape m tape) ∉ T.accepted
    rw [runner.compile.runWindow_restrict]
    change runner.instruction (runner.decode (runner.compile.continueFrom π h (suffixTape m tape) T.length)) ≠
      Instruction.finish ↔ _
    rw [T.retry_continue_closed fallback π h (suffixTape m tape) reset]
    by_cases pass : T.trialState (π.withPrefix h) (suffixTape m tape) ∈ T.accepted
    · rw [afterWindow, if_pos pass]
      change Instruction.finish (ι := ι) ≠ Instruction.finish ↔ _
      simp [pass]
    · rw [afterWindow, if_neg pass]
      exact iff_of_true (T.insideInstruction_ne_finish _) pass
  rw [events, ← Measure.map_apply (measurable_suffixTape m) (T.measurableSet_rejects (π.withPrefix h)),
    tapeLaw_suffix]

theorem retry_budget {failure : ℝ≥0∞} (hf : failure < 1)
    (uniform : ∀ policy : ReplyPolicy v, tapeLaw (T.rejects policy) ≤ failure) :
    (∀ᵐ tape ∂tapeLaw, ∃ m, (R).compile.stopped π tape m) ∧
      (∫⁻ tape, (R).compile.totalQueries π tape ∂tapeLaw) ≤
        (T.length : ℝ≥0∞) * (1-failure)⁻¹ := by
  apply (R).compile.retry_bound_on_states π (Nat.zero_lt_succ T.windowTail) hf
  · intro k tape pending
    rcases T.retry_aligned fallback π tape k with reset | stopped
    · exact (T.window_failure_eq fallback π _ _ reset).le.trans (uniform _)
    · exact (pending stopped).elim
  · intro k tape _
    unfold RandomProtocol.windowQueries
    have charge (tag : Instruction ι) : tag.queryCharge ≤ 1 := by
      rcases tag with _ | (_ | _) <;> simp [Instruction.queryCharge]
    calc
      _ ≤ ∑ _ : Fin T.length, (1 : ℝ≥0∞) := by
        exact Finset.sum_le_sum fun _ _ => charge _
      _ = _ := by simp

end
end Cake.Cubic.TranscriptMachine.CappedTrial
