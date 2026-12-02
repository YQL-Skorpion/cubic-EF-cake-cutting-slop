import Cake.Cubic.MachineCompose
import Cake.Cubic.RetryProtocol

/-! Execute a bounded trial, restarting from its entering state on a
rejecting transcript. A rejected trial leaves its replies in the public
history for the oracle policy, while the trial state itself is reset.
Accepted states remain available for the next arithmetic handoff. -/

namespace Cake.Cubic.TranscriptMachine

open MeasureTheory Set
noncomputable section
open scoped Classical

variable {ι S : Type*} [MeasurableSpace ι] [MeasurableSpace S]

structure CappedTrial (ι S : Type*) [MeasurableSpace ι] [MeasurableSpace S] where
  machine : TranscriptMachine ι S
  accepts : Set S
  measurable_accepts : MeasurableSet accepts
  windowTail : ℕ

namespace CappedTrial

abbrev RetryState (S : Type*) := (ℕ × S) ⊕ S

variable (T : CappedTrial ι S)

def length : ℕ := T.windowTail+1

def accepted : Set S := T.machine.finished ∩ T.accepts

theorem measurableSet_accepted : MeasurableSet T.accepted :=
  T.machine.measurableSet_finished.inter T.measurable_accepts

def insideInstruction (s : S) : Instruction ι :=
  if s ∈ T.machine.finished then Instruction.draw else T.machine.instruction s

theorem measurable_insideInstruction : Measurable T.insideInstruction :=
  measurable_const.ite T.machine.measurableSet_finished T.machine.instructionMeasurable

def insideReceive (z : S × TranscriptEvent) : S :=
  if z.1 ∈ T.machine.finished then z.1 else T.machine.receive z

theorem measurable_insideReceive : Measurable T.insideReceive :=
  measurable_fst.ite (measurable_fst T.machine.measurableSet_finished) T.machine.receiveMeasurable

def afterWindow (s : S) : RetryState S :=
  if s ∈ T.accepted then .inr s else .inl (0, T.machine.initial)

theorem measurable_afterWindow : Measurable T.afterWindow :=
  measurable_inr.ite T.measurableSet_accepted measurable_const

def pendingReceive (z : (ℕ × S) × TranscriptEvent) : RetryState S :=
  let next := T.insideReceive (z.1.2, z.2)
  if T.windowTail ≤ z.1.1 then T.afterWindow next else .inl (z.1.1+1, next)

theorem measurable_pendingReceive : Measurable T.pendingReceive := by
  let step := fun z : (ℕ × S) × TranscriptEvent => T.insideReceive (z.1.2,z.2)
  have stepMeas : Measurable step :=
    T.measurable_insideReceive.comp (measurable_fst.snd.prodMk measurable_snd)
  have final : Measurable (fun z : (ℕ × S) × TranscriptEvent => T.afterWindow (step z)) :=
    T.measurable_afterWindow.comp stepMeas
  have early : Measurable (fun z : (ℕ × S) × TranscriptEvent =>
      (Sum.inl (z.1.1+1, step z) : RetryState S)) :=
    measurable_inl.comp (((measurable_of_countable (fun n : ℕ => n+1)).comp
      measurable_fst.fst).prodMk stepMeas)
  exact final.ite (measurable_fst.fst (MeasurableSet.of_discrete (s := Ici T.windowTail))) early

def retry (fallback : Allocation ι) : TranscriptMachine ι (RetryState S) where
  initial := .inl (0,T.machine.initial)
  instruction := Sum.elim (T.insideInstruction ∘ Prod.snd) (fun _ => Instruction.finish)
  instructionMeasurable := (T.measurable_insideInstruction.comp measurable_snd).sumElim measurable_const
  receive z := z.1.elim (fun left => T.pendingReceive (left,z.2)) Sum.inr
  receiveMeasurable := by
    let e := MeasurableEquiv.sumProdDistrib (ℕ × S) S TranscriptEvent
    convert (T.measurable_pendingReceive.sumElim (measurable_inr.comp measurable_fst)).comp e.measurable using 1
    funext z
    rcases z with ⟨_ | _, _⟩ <;> rfl
  allocation := Sum.elim (fun _ => fallback) T.machine.allocation

variable {v : ι → NearCubic.Valuation}

theorem insideInstruction_ne_finish (s : S) : T.insideInstruction s ≠ Instruction.finish := by
  by_cases done : s ∈ T.machine.finished
  · simp [insideInstruction, done, Instruction.draw, Instruction.finish]
  · rw [insideInstruction, if_neg done]
    exact done

private theorem insideReachable {s : S} (before : T.machine.Reachable v s)
    {e : TranscriptEvent}
    (legal : match e with
      | .inl r => ∃ q, T.insideInstruction s = Instruction.ask q ∧
          NearCubic.LegalReply v q.query r.reply
      | .inr _ => T.insideInstruction s = Instruction.draw) :
    T.machine.Reachable v (T.insideReceive (s,e)) := by
  by_cases done : s ∈ T.machine.finished
  · simpa [insideReceive, done] using before
  · rw [insideReceive, if_neg done]
    rcases e with r | u
    · obtain ⟨q, tag, reply⟩ := legal
      exact .ask before (by simpa [insideInstruction, done] using tag) r reply
    · exact .draw before (by simpa [insideInstruction, done] using legal) u

def RetryInvariant (v : ι → NearCubic.Valuation) : RetryState S → Prop
  | .inl (_,s) => T.machine.Reachable v s
  | .inr s => T.machine.Reachable v s ∧ s ∈ T.accepted

theorem retry_reachable (fallback : Allocation ι) {z : RetryState S}
    (reach : (T.retry fallback).Reachable v z) : T.RetryInvariant v z := by
  induction reach with
  | initial => exact .initial
  | @draw z _ tag u ih =>
    rcases z with ⟨j,s⟩ | s
    · have next := T.insideReachable ih (e := .inr u) tag
      change T.RetryInvariant v (T.pendingReceive ((j,s), .inr u))
      dsimp only [pendingReceive]
      split
      · unfold afterWindow
        split
        next passed => exact ⟨next, passed⟩
        next _ => exact .initial
      · exact next
    · change Instruction.finish = Instruction.draw at tag
      simp [Instruction.finish, Instruction.draw] at tag
  | @ask z q _ tag a legal ih =>
    rcases z with ⟨j,s⟩ | s
    · have next := T.insideReachable ih (e := .inl a) ⟨q, tag, legal⟩
      change T.RetryInvariant v (T.pendingReceive ((j,s), .inl a))
      dsimp only [pendingReceive]
      split
      · unfold afterWindow
        split
        next passed => exact ⟨next, passed⟩
        next _ => exact .initial
      · exact next
    · change Instruction.finish = Instruction.ask q at tag
      simp [Instruction.finish, Instruction.ask] at tag

theorem retry_cuts_feasible (fallback : Allocation ι)
    (legal : ∀ s, T.machine.Reachable v s → ∀ i x a,
      T.machine.instruction s = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1)
    {h : History} (past : (T.retry fallback).compile.LegalTrace v h)
    {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (T.retry fallback).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let M := T.retry fallback
  change M.instruction (M.decode h) = _ at tag
  rcases decoded : M.decode h with ⟨j,s⟩ | s
  · rw [decoded] at tag
    change T.insideInstruction s = _ at tag
    have reachable : M.Reachable v (.inl (j,s)) := decoded ▸ M.decode_reachable past
    have inner := T.retry_reachable fallback reachable
    by_cases done : s ∈ T.machine.finished
    · simp [insideInstruction, done, Instruction.draw, Instruction.ask] at tag
    · exact legal s inner i x a (by simpa [insideInstruction, done] using tag)
  · rw [decoded] at tag
    change Instruction.finish = Instruction.ask _ at tag
    simp [Instruction.finish, Instruction.ask] at tag

theorem retry_accepts (fallback : Allocation ι) {h : History}
    (past : (T.retry fallback).compile.LegalTrace v h)
    (stopped : (T.retry fallback).compile.command h = Instruction.finish) :
    ∃ s, (T.retry fallback).decode h = .inr s ∧ T.machine.Reachable v s ∧ s ∈ T.accepted := by
  let M := T.retry fallback
  change M.instruction (M.decode h) = _ at stopped
  rcases decoded : M.decode h with ⟨j,s⟩ | s
  · rw [decoded] at stopped
    exact (T.insideInstruction_ne_finish s stopped).elim
  · have reached : M.Reachable v (.inr s) := decoded ▸ M.decode_reachable past
    exact ⟨s, rfl, T.retry_reachable fallback reached⟩

end CappedTrial
end
end Cake.Cubic.TranscriptMachine
