import Cake.Cubic.RetryMachine
import Cake.Cubic.FreshSuffix
import Cake.Cubic.HistoryPrefix

/-! Couple each aligned retry window to a fresh execution of the padded
trial under the policy induced by its entering transcript. -/

namespace Cake.Cubic.TranscriptMachine.CappedTrial

open MeasureTheory Set
open scoped ENNReal
noncomputable section
open scoped Classical

variable {ι S : Type*} [MeasurableSpace ι] [MeasurableSpace S]
variable (T : CappedTrial ι S) (fallback : Allocation ι)
variable {v : ι → NearCubic.Valuation} (π : ReplyPolicy v)

def padded : TranscriptMachine ι S where
  initial := T.machine.initial
  instruction := T.insideInstruction
  instructionMeasurable := T.measurable_insideInstruction
  receive := T.insideReceive
  receiveMeasurable := T.measurable_insideReceive
  allocation := T.machine.allocation

local notation "R" => T.retry fallback
local notation "B" => T.padded

def trialState (tape : RandomTape) : S :=
  (B).decode ((B).compile.state π tape T.length)

theorem measurable_trialState : Measurable (T.trialState π) :=
  (B).decode_measurable.comp ((B).compile.measurable_state π T.length)

private theorem padded_ne_finish (h : History) : (B).compile.command h ≠ Instruction.finish := by
  exact T.insideInstruction_ne_finish ((B).decode h)

private theorem advance_pair (prior localHistory globalHistory : History) (u : UnitPoint)
    (joined : globalHistory = prior.append localHistory)
    (tags : (R).compile.command globalHistory = (B).compile.command localHistory) :
    ∃ e,
      (R).compile.advance π globalHistory u = globalHistory.push e ∧
      (B).compile.advance (π.withPrefix prior) localHistory u = localHistory.push e := by
  rcases tag : (B).compile.command localHistory with _ | (_ | q)
  · exact ((T.padded_ne_finish localHistory) (tag.trans rfl)).elim
  · rw [tag] at tags
    refine ⟨.inr u, ?_, ?_⟩
    · rw [RandomProtocol.advance, tags]
      rfl
    · rw [RandomProtocol.advance, tag]
      rfl
  · rw [tag] at tags
    have left : (R).compile.command globalHistory = Instruction.ask q := tags
    have right : (B).compile.command localHistory = Instruction.ask q := tag
    refine ⟨.inl (π.answer (globalHistory,q)), (R).compile.advance_ask π left u, ?_⟩
    rw [(B).compile.advance_ask (π.withPrefix prior) right u, joined]
    rfl

theorem retry_continue (prior : History) (fresh : RandomTape)
    (reset : (R).decode prior = .inl (0,T.machine.initial)) {j : ℕ} (within : j ≤ T.length) :
    let after := (R).compile.continueFrom π prior fresh j
    let localHistory := (B).compile.state (π.withPrefix prior) fresh j
    let s := (B).decode localHistory
    after = prior.append localHistory ∧
      (R).decode after =
        if j < T.length then .inl (j,s) else T.afterWindow s := by
  dsimp only
  induction j with
  | zero =>
    have positive : 0 < T.length := Nat.zero_lt_succ _
    rw [RandomProtocol.continueFrom, RandomProtocol.state, History.append_empty, if_pos positive]
    exact ⟨rfl,reset⟩
  | succ j ih =>
    let localHistory := (B).compile.state (π.withPrefix prior) fresh j
    let after := (R).compile.continueFrom π prior fresh j
    let s := (B).decode localHistory
    have before : j < T.length := Nat.lt_of_succ_le within
    obtain ⟨joined, decoded⟩ := ih before.le
    change after = prior.append localHistory at joined
    rw [if_pos before] at decoded
    change (R).decode after = .inl (j,s) at decoded
    have tags : (R).compile.command after = (B).compile.command localHistory := by
      change (R).instruction ((R).decode after) = T.insideInstruction s
      rw [decoded]
      rfl
    obtain ⟨e, advanced, localAdvance⟩ := T.advance_pair fallback π prior localHistory after
      (fresh j) joined tags
    change (R).compile.advance π after (fresh j) =
        prior.append ((B).compile.advance (π.withPrefix prior) localHistory (fresh j)) ∧
      (R).decode ((R).compile.advance π after (fresh j)) =
        if j+1 < T.length then .inl (j+1,
          (B).decode ((B).compile.advance (π.withPrefix prior) localHistory (fresh j))) else
          T.afterWindow ((B).decode ((B).compile.advance (π.withPrefix prior) localHistory (fresh j)))
    rw [advanced, localAdvance]
    refine ⟨by rw [joined, ← History.append_push], ?_⟩
    rw [(R).decode_push, decoded, (B).decode_push]
    change T.pendingReceive ((j,s),e) =
      if j+1 < T.length then .inl (j+1, T.insideReceive (s,e))
      else T.afterWindow (T.insideReceive (s,e))
    by_cases early : j+1 < T.length
    · have time : ¬T.windowTail ≤ j := by unfold length at early; omega
      simp [pendingReceive, time, early]
    · have time : T.windowTail ≤ j := by unfold length at early; omega
      simp [pendingReceive, time, early]

theorem retry_continue_closed (prior : History) (fresh : RandomTape)
    (reset : (R).decode prior = .inl (0,T.machine.initial)) :
    (R).decode ((R).compile.continueFrom π prior fresh T.length) =
      T.afterWindow (T.trialState (π.withPrefix prior) fresh) := by
  simpa only [lt_irrefl, if_false, trialState] using (T.retry_continue fallback π prior fresh reset le_rfl).2

theorem retry_aligned (tape : RandomTape) (k : ℕ) :
    let h := (R).compile.state π tape (k * T.length)
    (R).decode h = .inl (0,T.machine.initial) ∨ (R).compile.command h = Instruction.finish := by
  induction k with
  | zero =>
    dsimp only
    rw [Nat.zero_mul]
    exact Or.inl rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Nat.succ_mul]
    let m := k * T.length
    let h := (R).compile.state π tape m
    rcases ih with reset | stopped
    · change (R).decode h = _ at reset
      rw [show k*T.length = m from rfl, (R).compile.state_add π tape m T.length,
        T.retry_continue_closed fallback π h _ reset]
      by_cases pass : T.trialState (π.withPrefix h) (fun j => tape (m+j)) ∈ T.accepted
      · right
        change (R).instruction ((R).decode ((R).compile.continueFrom π h (fun j => tape (m+j)) T.length)) = _
        rw [T.retry_continue_closed fallback π h _ reset]
        simp [afterWindow, pass, retry]
      · exact Or.inl (by simp [afterWindow, pass])
    · right
      rw [(R).compile.state_add_eq_runWindow π,
        (R).compile.runWindow_of_finished π _ _ _ stopped]
      exact stopped

end
end Cake.Cubic.TranscriptMachine.CappedTrial
