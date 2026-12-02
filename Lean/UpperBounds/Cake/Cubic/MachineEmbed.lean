import Cake.Cubic.RestrictAgents
import Cake.Cubic.MachineComposeExecution

/-! Retain a read-only parameter or agent roster while executing a
machine. Every event is the same after renaming the requested row. -/

namespace Cake.Cubic.TranscriptMachine

open Cake.NearCubic MeasureTheory
noncomputable section

variable {I J S T P : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace P]

theorem restrict_id_eq {v : I → Valuation} (π : ReplyPolicy v) :
    π.restrict (measurable_id : Measurable (id : I → I)) = π := by
  cases π with
  | mk answer measured legal =>
    have requests (q : Request I) : q.rename id = q := by
      rcases q with ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl
    have eq : (fun x : History × Request I => answer (x.1, x.2.rename id)) = answer := by
      funext x
      cases x
      simp [requests]
    dsimp only [ReplyPolicy.restrict]
    congr 1

theorem embedding_execution (M : TranscriptMachine I S) (N : TranscriptMachine J T)
    {name : I → J} (names : Measurable name) (embed : S → T)
    (initial : N.initial = embed M.initial)
    (instruction : ∀ a, N.instruction (embed a) = (M.instruction a).rename name)
    (receive : ∀ a e, N.receive (embed a,e) = embed (M.receive (a,e)))
    {v : J → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let h := M.compile.state (π.restrict names) tape j
    N.compile.state π tape j = h ∧ N.decode h = embed (M.decode h) := by
  dsimp only
  induction j with
  | zero => exact ⟨rfl,initial⟩
  | succ j ih =>
    let h := M.compile.state (π.restrict names) tape j
    let h' := M.compile.advance (π.restrict names) h (tape j)
    have cmd : N.compile.command h = (M.compile.command h).rename name := by
      change N.instruction (N.decode h) = _
      rw [ih.2, instruction]
      rfl
    have same : N.compile.advance π h (tape j) = h' := by
      unfold h'
      rw [RandomProtocol.advance, RandomProtocol.advance, cmd]
      rcases M.compile.command h with _ | (_ | _) <;> rfl
    have push (e : TranscriptEvent) :
        N.decode (h.push e) = embed (M.decode (h.push e)) := by
      rw [N.decode_push, M.decode_push, ih.2, receive]
    change N.compile.advance π (N.compile.state π tape j) (tape j) = h' ∧
      N.decode h' = embed (M.decode h')
    rw [ih.1, same]
    constructor
    · rfl
    · unfold h'
      rw [RandomProtocol.advance]
      rcases M.compile.command h with _ | (_ | _) <;> first | exact ih.2 | exact push _

def carry (M : TranscriptMachine I S) (initial : P × S)
    (allocate : P × S → Allocation I) : TranscriptMachine I (P × S) where
  initial := initial
  instruction := M.instruction ∘ Prod.snd
  instructionMeasurable := M.instructionMeasurable.comp measurable_snd
  receive x := (x.1.1, M.receive (x.1.2,x.2))
  receiveMeasurable := measurable_fst.fst.prodMk
    (M.receiveMeasurable.comp (measurable_fst.snd.prodMk measurable_snd))
  allocation := allocate

theorem carry_execution (M : TranscriptMachine I S) (p : P) (s : S) (allocate : P × S → Allocation I)
    {v : I → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let N := M.carry (p,s) allocate
    let L := M.withInitial s
    let h := L.compile.state π tape j
    N.compile.state π tape j = h ∧ N.decode h = (p,L.decode h) := by
  have idName : Measurable (id : I → I) := measurable_id
  have restrictId : π.restrict idName = π := by
    cases π with
    | mk answer measured legal =>
      have requests (q : Request I) : q.rename id = q := by
        rcases q with ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl
      have eq : (fun x : History × Request I => answer (x.1, x.2.rename id)) = answer := by
        funext x
        cases x
        simp [requests]
      dsimp only [ReplyPolicy.restrict]
      congr 1
  have proof := (M.withInitial s).embedding_execution (M.carry (p,s) allocate) idName
    (fun a => (p,a)) rfl (fun a => by
      change M.instruction a = (M.instruction a).rename id
      rcases M.instruction a with u | (u | (⟨_,_⟩ | ⟨_,_,_⟩))
      · cases u; rfl
      · cases u; rfl
      · rfl
      · rfl) (fun _ _ => rfl) π tape j
  -- The two valuation functions are definitionally equal.
  rw [show π.restrict idName = π from restrictId] at proof
  exact proof

end
end Cake.Cubic.TranscriptMachine
