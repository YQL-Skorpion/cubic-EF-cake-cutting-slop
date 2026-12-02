import Cake.Cubic.DialogueMachine
import Cake.Cubic.MachineCompose

/-! A fresh uniform draw followed by a finite Borel dialogue. Idle padding
draws keep the step count fixed, allowing independent fresh block arguments
at the following handoff. Padding does not change the returned result or
charge any oracle query. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
noncomputable section

variable {ι P X : Type*}

abbrev DrawState (P : Type*) := P ⊕ (ℕ × ReplayState (P × UnitPoint))

def DrawState.initial (p : P) : DrawState P := .inl p

def DrawState.instruction (d : P × UnitPoint → Dialogue ι X) (limit : ℕ) :
    DrawState P → Instruction ι
  | .inl _ => Instruction.draw
  | .inr (elapsed, s) =>
    if limit ≤ elapsed then Instruction.finish
    else (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask

def DrawState.receive : DrawState P × TranscriptEvent → DrawState P
  | (.inl p, .inl _) => .inl p
  | (.inl p, .inr u) => .inr (0, ReplayState.start (p,u))
  | (.inr (m,s), e) => .inr (m+1, s.receive e)

def DrawState.result (d : P × UnitPoint → Dialogue ι X) : DrawState P → Option X
  | .inl _ => none
  | .inr (_, s) => s.result d

theorem DrawState.measurable_instruction [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    {d : P × UnitPoint → Dialogue ι X} (borel : BorelFamily d) (limit : ℕ) :
    Measurable (DrawState.instruction d limit) := by
  have tag : Measurable fun s : ℕ × ReplayState (P × UnitPoint) =>
      ((s.2.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask) :=
    (measurable_const.sumElim (measurable_inr.comp measurable_inr)).comp
      ((ReplayState.measurable_observation borel).comp measurable_snd)
  exact measurable_const.sumElim (measurable_const.ite
    (measurable_fst MeasurableSet.of_discrete) tag)

theorem DrawState.measurable_receive [MeasurableSpace P] :
    Measurable (DrawState.receive : DrawState P × TranscriptEvent → DrawState P) := by
  let outer := MeasurableEquiv.sumProdDistrib P (ℕ × ReplayState (P × UnitPoint)) TranscriptEvent
  let first := MeasurableEquiv.prodSumDistrib P Answer UnitPoint
  have beginRead : Measurable (fun p : P × UnitPoint =>
      (Sum.inr (0, ReplayState.start p) : DrawState P)) :=
    measurable_inr.comp (measurable_const.prodMk ReplayState.measurable_start)
  have later : Measurable (fun p : (ℕ × ReplayState (P × UnitPoint)) × TranscriptEvent =>
      (Sum.inr (p.1.1+1, p.1.2.receive p.2) : DrawState P)) :=
    measurable_inr.comp (((measurable_of_countable (fun n : ℕ => n+1)).comp measurable_fst.fst).prodMk
      (ReplayState.measurable_receive.comp (measurable_fst.snd.prodMk measurable_snd)))
  have begin : Measurable (fun p : P × Answer => (Sum.inl p.1 : DrawState P)) :=
    measurable_inl.comp measurable_fst
  convert (((begin.sumElim beginRead).comp first.measurable).sumElim later).comp outer.measurable using 1
  funext p
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

def drawMachine [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    (d : P × UnitPoint → Dialogue ι X) (borel : BorelFamily d) (p : P) (limit : ℕ)
    (render : X → Allocation ι) (fallback : Allocation ι) : TranscriptMachine ι (DrawState P) where
  initial := DrawState.initial p
  instruction := DrawState.instruction d limit
  instructionMeasurable := DrawState.measurable_instruction borel limit
  receive := DrawState.receive
  receiveMeasurable := DrawState.measurable_receive
  allocation s := ((s.result d).map render).getD fallback

theorem drawMachine_reachable_checked
    [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    {d : P × UnitPoint → Dialogue ι X} (borel : BorelFamily d) {p : P}
    (render : X → Allocation ι) (fallback : Allocation ι)
    {v : ι → Valuation} {post : UnitPoint → X → Prop} {limit : ℕ}
    (cert : ∀ u, Checked v (post u) limit (d (p,u))) {z : DrawState P}
    (reach : (drawMachine d borel p limit render fallback).Reachable v z) :
    match z with
    | .inl w => w = p
    | .inr (m,s) => s.1.1 = p ∧ s.2.1 ≤ m ∧ m ≤ limit ∧
      Checked v (post s.1.2) (limit - m) (s.current d) := by
  induction reach with
  | initial => rfl
  | @draw z _ tag u ih =>
    rcases z with w | ⟨m,s⟩
    · change w = p at ih
      subst w
      exact ⟨rfl, le_rfl, Nat.zero_le _, cert u⟩
    · change s.1.1 = p ∧ s.2.1 ≤ m ∧ m ≤ limit ∧ _ at ih
      change (if limit ≤ m then Instruction.finish else
        (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask) =
        Instruction.draw at tag
      by_cases enough : limit ≤ m
      · simp [enough, Instruction.finish, Instruction.draw] at tag
      · rw [if_neg enough] at tag
        rcases done : s.current d with x | ⟨_,_⟩
        · obtain ⟨param, calls, count, checked⟩ := ih
          rw [done] at checked
          generalize fuel : limit - m = k at checked
          cases checked with
          | ret good =>
            change s.1.1 = p ∧ s.2.1 ≤ m+1 ∧ m+1 ≤ limit ∧
              Checked v (post s.1.2) (limit-(m+1)) (s.current d)
            rw [done]
            exact ⟨param, by omega, by omega, .ret good⟩
        · simp [done, observation, Instruction.ask, Instruction.draw] at tag
  | @ask z q _ tag a legal ih =>
    rcases z with w | ⟨m,s⟩
    · change Instruction.draw = Instruction.ask q at tag
      simp [Instruction.draw, Instruction.ask] at tag
    · obtain ⟨param, calls, count, checked⟩ := ih
      change (if limit ≤ m then Instruction.finish else
        (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask) =
        Instruction.ask q at tag
      by_cases enough : limit ≤ m
      · simp [enough, Instruction.finish, Instruction.ask] at tag
      · rw [if_neg enough] at tag
        rcases current : s.current d with x | ⟨q',next⟩
        · simp [current, observation, Instruction.ask, Instruction.draw] at tag
        · simp only [current, observation, Sum.elim_inr, Instruction.ask, Sum.inr.injEq] at tag
          have same : q' = q.query := by rw [← tag, Request.query_ofQuery]
          subst q'
          rw [current] at checked
          generalize fuel : limit - m = k at checked
          cases checked with
          | @ask left _ _ all =>
            change (s.push a).1.1 = p ∧ (s.push a).2.1 ≤ m+1 ∧ m+1 ≤ limit ∧
              Checked v (post (s.push a).1.2) (limit-(m+1)) ((s.push a).current d)
            rw [ReplayState.current_push, current]
            change s.1.1 = p ∧ s.2.1+1 ≤ m+1 ∧ m+1 ≤ limit ∧
              Checked v (post s.1.2) (limit-(m+1)) (next a.reply)
            exact ⟨param, by omega, by omega, (show limit-(m+1) = left by omega) ▸ all a.reply legal⟩

end
end Cake.NearCubic.Dialogue
