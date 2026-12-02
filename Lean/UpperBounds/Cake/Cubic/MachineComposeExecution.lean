import Cake.Cubic.MachineCompose
import Cake.Cubic.HistoryPrefix
import Cake.Cubic.RetryProtocol

/-! Exact execution at a transcript-machine handoff. The next machine
inherits the accumulated public transcript through its reply policy and
uses only the fresh suffix of the tape. -/

namespace Cake.Cubic.TranscriptMachine

open MeasureTheory
noncomputable section
open scoped Classical

variable {ι S T : Type*} [MeasurableSpace ι] [MeasurableSpace S] [MeasurableSpace T]

def withInitial (M : TranscriptMachine ι S) (initial : S) : TranscriptMachine ι S :=
  {M with initial := initial}

variable (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
variable (handoff : S → T) (measured : Measurable handoff)

local notation "whole" => M.thenMachine N handoff measured

theorem thenMachine_before {v : ι → NearCubic.Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) (k : ℕ) (before : ∀ j < k, ¬M.compile.stopped π tape j) :
    let h := M.compile.state π tape k
    (whole).compile.state π tape k = h ∧ (whole).decode h = .inl (M.decode h) := by
  dsimp only
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let h := M.compile.state π tape k
    obtain ⟨same, decoded⟩ := ih (fun j hj => before j (Nat.lt_succ_of_lt hj))
    have pending : M.decode h ∉ M.finished := before k (Nat.lt_succ_self k)
    have command : (whole).compile.command h = M.compile.command h := by
      change (whole).instruction ((whole).decode h) = M.instruction (M.decode h)
      rw [decoded, M.thenMachine_instruction_left N handoff measured pending]
    have advanced : (whole).compile.advance π h (tape k) = M.compile.advance π h (tape k) := by
      rw [RandomProtocol.advance, RandomProtocol.advance, command]
    change (whole).compile.advance π ((whole).compile.state π tape k) (tape k) =
      M.compile.advance π h (tape k) ∧
      (whole).decode (M.compile.advance π h (tape k)) =
        .inl (M.decode (M.compile.advance π h (tape k)))
    rw [same]
    refine ⟨advanced, ?_⟩
    have push (e : TranscriptEvent) :
        (whole).decode (h.push e) = .inl (M.decode (h.push e)) := by
      rw [(whole).decode_push, decoded, M.decode_push,
        M.thenMachine_receive_left N handoff measured pending]
    rcases tag : M.compile.command h with _ | (_ | q)
    · exact (pending (tag.trans rfl)).elim
    · rw [RandomProtocol.advance, tag]
      exact push (.inr (tape k))
    · rw [M.compile.advance_ask π tag]
      exact push (.inl (π.answer (h,q)))

def rightReady : S ⊕ T → Prop
  | .inl s => s ∈ M.finished
  | .inr _ => True

def rightState : S ⊕ T → T := Sum.elim handoff id

private theorem rightInstruction {z : S ⊕ T} (ready : M.rightReady z) :
    (whole).instruction z = N.instruction (rightState handoff z) := by
  rcases z with s | t
  · exact M.thenMachine_instruction_handoff N handoff measured ready
  · rfl

private theorem rightReceive {z : S ⊕ T} (ready : M.rightReady z) (event : TranscriptEvent) :
    (whole).receive (z,event) = .inr (N.receive (rightState handoff z,event)) := by
  rcases z with s | t
  · exact M.thenMachine_receive_handoff N handoff measured ready event
  · rfl

theorem thenMachine_after {v : ι → NearCubic.Valuation} (π : ReplyPolicy v) (prior : History)
    (s : S) (ready : s ∈ M.finished) (decoded : (whole).decode prior = .inl s)
    (fresh : RandomTape) (k : ℕ) :
    let next := N.withInitial (handoff s)
    let h := next.compile.state (π.withPrefix prior) fresh k
    let global := (whole).compile.continueFrom π prior fresh k
    global = prior.append h ∧ M.rightReady ((whole).decode global) ∧
      rightState handoff ((whole).decode global) = next.decode h := by
  let next := N.withInitial (handoff s)
  change (whole).compile.continueFrom π prior fresh k =
      prior.append (next.compile.state (π.withPrefix prior) fresh k) ∧
    M.rightReady ((whole).decode ((whole).compile.continueFrom π prior fresh k)) ∧
    rightState handoff ((whole).decode ((whole).compile.continueFrom π prior fresh k)) =
      next.decode (next.compile.state (π.withPrefix prior) fresh k)
  induction k with
  | zero =>
    rw [RandomProtocol.continueFrom, RandomProtocol.state, History.append_empty, decoded]
    exact ⟨rfl, ready, rfl⟩
  | succ k ih =>
    let g := (whole).compile.continueFrom π prior fresh k
    let h := next.compile.state (π.withPrefix prior) fresh k
    obtain ⟨joined, ok, eq⟩ := ih
    change g = prior.append h at joined
    have tagged : (whole).compile.command g = next.compile.command h := by
      change (whole).instruction ((whole).decode g) = N.instruction (next.decode h)
      rw [M.rightInstruction N handoff measured ok, eq]
    let g' := (whole).compile.advance π g (fresh k)
    let h' := next.compile.advance (π.withPrefix prior) h (fresh k)
    change g' = prior.append h' ∧ M.rightReady ((whole).decode g') ∧
      rightState handoff ((whole).decode g') = next.decode h'
    have joined' : g' = prior.append h' := by
      simpa only [g', h', ← joined] using
        (whole).compile.advance_append next.compile π prior h (by rwa [← joined]) (fresh k)
    refine ⟨joined', ?_⟩
    have step {event : TranscriptEvent}
        (globalPush : g' = g.push event) (localPush : h' = h.push event) :
        M.rightReady ((whole).decode g') ∧ rightState handoff ((whole).decode g') = next.decode h' := by
      rw [globalPush, localPush, (whole).decode_push, next.decode_push,
        M.rightReceive N handoff measured ok, eq]
      exact ⟨trivial,rfl⟩
    rcases tag : next.compile.command h with _ | (_ | q)
    · have finish : next.compile.command h = Instruction.finish := tag.trans rfl
      change M.rightReady ((whole).decode ((whole).compile.advance π g (fresh k))) ∧
        rightState handoff ((whole).decode ((whole).compile.advance π g (fresh k))) =
          next.decode (next.compile.advance (π.withPrefix prior) h (fresh k))
      rw [(whole).compile.advance_finish π (tagged.trans finish),
        next.compile.advance_finish _ finish]
      exact ⟨ok,eq⟩
    · have first : g' = g.push (.inr (fresh k)) := by
        unfold g'
        rw [RandomProtocol.advance, tagged, tag]
        rfl
      have second : h' = h.push (.inr (fresh k)) := by
        unfold h'
        rw [RandomProtocol.advance, tag]
        rfl
      exact step first second
    · have first := (whole).compile.advance_ask π (tagged.trans tag) (fresh k)
      have second := next.compile.advance_ask (π.withPrefix prior) tag (fresh k)
      change h' = _ at second
      rw [show (π.withPrefix prior).answer (h,q) = π.answer (g,q) by rw [joined]; rfl] at second
      exact step first second

end
end Cake.Cubic.TranscriptMachine
