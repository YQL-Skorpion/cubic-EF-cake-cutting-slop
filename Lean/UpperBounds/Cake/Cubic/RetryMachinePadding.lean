import Cake.Cubic.RetryMachineBound

/-! Padding with free draws preserves the local trial outcome, even
against an adaptive policy. The additional draws start only after the
trial has returned and cannot change its decoded state. -/

namespace Cake.Cubic.TranscriptMachine.CappedTrial

open MeasureTheory Set
noncomputable section
open scoped Classical

variable {ι S : Type*} [MeasurableSpace ι] [MeasurableSpace S]
variable (T : CappedTrial ι S) {v : ι → NearCubic.Valuation} (π : ReplyPolicy v)
variable (tape : RandomTape)

theorem padded_state_match (j : ℕ) :
    let a := T.machine.compile.state π tape j
    let b := T.padded.compile.state π tape j
    a = b ∧ T.machine.decode a = T.padded.decode b ∨
      T.machine.compile.command a = Instruction.finish ∧ T.machine.decode a = T.padded.decode b := by
  dsimp only
  induction j with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ j ih =>
    let a := T.machine.compile.state π tape j
    let b := T.padded.compile.state π tape j
    let g := T.machine.compile.advance π a (tape j)
    let h := T.padded.compile.advance π b (tape j)
    change (g = h ∧ T.machine.decode g = T.padded.decode h) ∨
      (T.machine.compile.command g = Instruction.finish ∧ T.machine.decode g = T.padded.decode h)
    have finished (done : T.machine.compile.command a = Instruction.finish)
        (same : T.machine.decode a = T.padded.decode b) :
        T.machine.compile.command g = Instruction.finish ∧ T.machine.decode g = T.padded.decode h := by
      have aStill : g = a := T.machine.compile.advance_finish π done _
      have marked : T.padded.decode b ∈ T.machine.finished := by
        rw [← same]
        exact done
      have tag : T.padded.compile.command b = Instruction.draw := by
        change T.insideInstruction (T.padded.decode b) = _
        simp [insideInstruction, marked]
      have moved : h = b.push (.inr (tape j)) := by
        unfold h
        rw [RandomProtocol.advance, tag]
        rfl
      rw [aStill, moved, T.padded.decode_push]
      change T.machine.compile.command a = Instruction.finish ∧
        T.machine.decode a = T.insideReceive (T.padded.decode b, .inr (tape j))
      rw [insideReceive, if_pos marked]
      exact ⟨done,same⟩
    rcases ih with ⟨equal, same⟩ | ⟨done, same⟩
    · change a = b at equal
      change T.machine.decode a = T.padded.decode b at same
      by_cases done : T.machine.compile.command a = Instruction.finish
      · exact Or.inr (finished done same)
      · have active : T.padded.decode b ∉ T.machine.finished := by
          rw [← same]
          exact done
        have tag : T.padded.compile.command b = T.machine.compile.command a := by
          change T.insideInstruction (T.padded.decode b) = T.machine.instruction (T.machine.decode a)
          rw [insideInstruction, if_neg active, same]
        have equalNext : g = h := by
          unfold g h
          rw [RandomProtocol.advance, RandomProtocol.advance, tag, equal]
        have push (e : TranscriptEvent) :
            T.machine.decode (a.push e) = T.padded.decode (b.push e) := by
          rw [T.machine.decode_push, T.padded.decode_push, same]
          change T.machine.receive (T.padded.decode b,e) = T.insideReceive (T.padded.decode b,e)
          rw [insideReceive, if_neg active]
        refine Or.inl ⟨equalNext, ?_⟩
        rcases he : T.machine.compile.command a with _ | (_ | q)
        · exact (done (he.trans rfl)).elim
        · unfold g h
          rw [RandomProtocol.advance, RandomProtocol.advance, tag, he]
          exact push _
        · unfold g h
          rw [T.machine.compile.advance_ask π he, T.padded.compile.advance_ask π (tag.trans he)]
          have reply : π.answer (b,q) = π.answer (a,q) :=
            congrArg (fun pref => π.answer (pref,q)) equal.symm
          rw [reply]
          exact push _
    · exact Or.inr (finished done same)

theorem trialState_matches :
    T.trialState π tape = T.machine.decode (T.machine.compile.state π tape T.length) := by
  rcases T.padded_state_match π tape T.length with ⟨_,same⟩ | ⟨_,same⟩ <;>
    exact same.symm

end
end Cake.Cubic.TranscriptMachine.CappedTrial
