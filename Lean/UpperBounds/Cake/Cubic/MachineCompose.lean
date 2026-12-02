import Cake.Cubic.TranscriptMachine

/-! Sequential composition of measurable transcript machines. Handoff is
an arithmetic operation on recorded state, so it does not consume a query,
draw, or extra transcript slot. -/

namespace Cake.Cubic.TranscriptMachine

open MeasureTheory Set
noncomputable section
open scoped Classical

variable {ι S T : Type*} [MeasurableSpace ι] [MeasurableSpace S] [MeasurableSpace T]

def finished (M : TranscriptMachine ι S) : Set S := {s | M.instruction s = Instruction.finish}

theorem measurableSet_finished (M : TranscriptMachine ι S) : MeasurableSet M.finished := by
  have eq : M.finished = M.instruction ⁻¹' (range Sum.inl : Set (Instruction ι)) := by
    ext s
    cases h : M.instruction s with
    | inl u => cases u; simp [finished, Instruction.finish, h]
    | inr u => simp [finished, Instruction.finish, h]
  rw [eq]
  exact M.instructionMeasurable measurableSet_range_inl

/-- When the first machine returns, the second starts from `handoff s`.
The next received event is handled by the machine that issued its action. -/
def thenMachine (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
    (handoff : S → T) (measurableHandoff : Measurable handoff) : TranscriptMachine ι (S ⊕ T) where
  initial := .inl M.initial
  instruction := Sum.elim (fun s => if s ∈ M.finished then N.instruction (handoff s) else M.instruction s)
    N.instruction
  instructionMeasurable := ((N.instructionMeasurable.comp measurableHandoff).ite M.measurableSet_finished
    M.instructionMeasurable).sumElim N.instructionMeasurable
  receive p := match p.1 with
    | .inl s => if s ∈ M.finished then .inr (N.receive (handoff s, p.2)) else .inl (M.receive (s, p.2))
    | .inr t => .inr (N.receive (t, p.2))
  receiveMeasurable := by
    let e := MeasurableEquiv.sumProdDistrib S T TranscriptEvent
    have onFirst : Measurable (fun p : S × TranscriptEvent =>
        if p.1 ∈ M.finished then Sum.inr (N.receive (handoff p.1, p.2))
        else Sum.inl (M.receive (p.1, p.2))) := by
      apply (measurable_inr.comp
        (N.receiveMeasurable.comp ((measurableHandoff.comp measurable_fst).prodMk measurable_snd))).ite
      · exact measurable_fst M.measurableSet_finished
      · exact measurable_inl.comp M.receiveMeasurable
    have onSecond : Measurable (fun p : T × TranscriptEvent => (Sum.inr (N.receive p) : S ⊕ T)) :=
      measurable_inr.comp N.receiveMeasurable
    convert (onFirst.sumElim onSecond).comp e.measurable using 1
    funext p
    rcases p with ⟨_ | _, _⟩ <;> rfl
  allocation := Sum.elim (N.allocation ∘ handoff) N.allocation

theorem thenMachine_instruction_left (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
    (handoff : S → T) (measurableHandoff : Measurable handoff) {s : S} (active : s ∉ M.finished) :
    (M.thenMachine N handoff measurableHandoff).instruction (.inl s) = M.instruction s := by
  simp [thenMachine, active]

theorem thenMachine_receive_left (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
    (handoff : S → T) (measurableHandoff : Measurable handoff) {s : S} (active : s ∉ M.finished)
    (event : TranscriptEvent) :
    (M.thenMachine N handoff measurableHandoff).receive (.inl s, event) = .inl (M.receive (s, event)) := by
  simp [thenMachine, active]

theorem thenMachine_instruction_handoff (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
    (handoff : S → T) (measurableHandoff : Measurable handoff) {s : S} (done : s ∈ M.finished) :
    (M.thenMachine N handoff measurableHandoff).instruction (.inl s) = N.instruction (handoff s) := by
  simp [thenMachine, done]

theorem thenMachine_receive_handoff (M : TranscriptMachine ι S) (N : TranscriptMachine ι T)
    (handoff : S → T) (measurableHandoff : Measurable handoff) {s : S} (done : s ∈ M.finished)
    (event : TranscriptEvent) :
    (M.thenMachine N handoff measurableHandoff).receive (.inl s, event) = .inr (N.receive (handoff s, event)) := by
  simp [thenMachine, done]

end
end Cake.Cubic.TranscriptMachine
