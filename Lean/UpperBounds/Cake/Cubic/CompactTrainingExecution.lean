import Cake.Cubic.CompactTrainingSequence
import Cake.Cubic.DrainTrialHandoffProbability
import Batteries.Tactic.OpenPrivate

/-! Exact fresh-suffix execution of sequential compact training. The next
center sees the entire earlier public history but receives no earlier seed
as part of its own sample. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped Classical
noncomputable section

open private rightInstruction from Cake.Cubic.MachineComposeExecution

variable {n q m : ℕ}

abbrev compactCenterHorizon (n m : ℕ) := m+m+m*(n+1)

theorem carryCompactCenter_stopped (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (input : CompactTrainingLedger n q m) {v : Fin n → Valuation} (π : ReplyPolicy v)
    (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ g, 0 ≤ total h (stock g)) (tape : RandomTape) :
    (carryCompactCenter stock fallback h input).compile.stopped π tape (compactCenterHorizon n m) := by
  let M := carryCompactCenter stock fallback h input
  let N := groupedTrainingMachine (m := m) h fallback stock
  let k := compactCenterHorizon n m
  have same := (carryCompactCenter_same stock fallback h input π tape k).2
  change M.instruction (M.decode (M.compile.state π tape k)) = Instruction.finish
  rw [same]
  exact (groupedTrainingOutput_correct h fallback stock π sound nonnegative tape).2

theorem carryCompactCenter_complete_at (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (scale : Fin n → ℝ) (rounds : ℕ) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) {k : ℕ}
    (hk : k ≤ compactCenterHorizon n m) (stop : (carryCompactCenter stock fallback h input).compile.stopped π tape k) :
    let M := carryCompactCenter stock fallback h input
    let out := groupedTrainingOutput h fallback stock π tape
    completeCompactCenter stock fallback h rounds scale (M.decode (M.compile.state π tape k)) =
      (compactNextEligible stock scale h rounds input.1 out, (h,input.1,out) :: input.2) := by
  let M := carryCompactCenter stock fallback h input
  dsimp only
  rw [← M.compile.state_freeze π tape hk stop]
  obtain ⟨initial,output⟩ := carryCompactCenter_output stock fallback h input π tape
  unfold completeCompactCenter
  rw [show (M.decode (M.compile.state π tape _)).1 = input from initial,
    show readCompactCenter stock fallback h (M.decode (M.compile.state π tape _)) = _ from output]

def compactTrainingObservation (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) : CompactTrainingLedger n q m :=
  let M := compactTrainingSequence stock fallback scale rounds centers input
  compactTrainingSequenceRead stock fallback scale rounds centers
    (M.decode (M.compile.state π tape (compactCenterHorizon n m * centers.length)))

theorem measurable_compactTrainingObservation (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) :
    Measurable (compactTrainingObservation stock fallback scale rounds centers input π) :=
  (measurable_compactTrainingSequenceRead stock fallback scale rounds centers).comp
    ((compactTrainingSequence stock fallback scale rounds centers input).decode_measurable.comp
      ((compactTrainingSequence stock fallback scale rounds centers input).compile.measurable_state π _))

set_option maxHeartbeats 2200000 in
theorem compactTrainingSequence_tail (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (h : Fin n) (cs : List (Fin n)) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (k j : ℕ)
    (first : let M := carryCompactCenter stock fallback h input
      M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    let M := carryCompactCenter stock fallback h input
    let prior := M.compile.state π tape k
    let later := completeCompactCenter stock fallback h rounds scale (M.decode prior)
    let whole := compactTrainingSequence stock fallback scale rounds (h::cs) input
    let next := compactTrainingSequence stock fallback scale rounds cs later
    let g := whole.compile.state π tape (k+j)
    let l := next.compile.state (π.withPrefix prior) (suffixTape k tape) j
    g = prior.append l ∧ whole.compile.command g = next.compile.command l ∧
      compactTrainingSequenceRead stock fallback scale rounds (h::cs) (whole.decode g) =
        compactTrainingSequenceRead stock fallback scale rounds cs (next.decode l) := by
  let M := carryCompactCenter stock fallback h input
  let prior := M.compile.state π tape k
  let N := compactTrainingSequence stock fallback scale rounds cs input
  let handoff : CompactTrainingStage n q m → CompactSequenceState n q m cs :=
    compactSequenceInitial stock fallback cs ∘ completeCompactCenter stock fallback h rounds scale
  have measurableHandoff : Measurable handoff := (measurable_compactSequenceInitial stock fallback cs).comp
    (measurable_completeCompactCenter stock fallback h rounds scale)
  let whole := M.thenMachine N handoff measurableHandoff
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N handoff measurableHandoff π tape k atFirst.2
  have after := M.thenMachine_after N handoff measurableHandoff π prior _ atFirst.1 before.2 (suffixTape k tape) j
  have cmd : whole.compile.command (whole.compile.continueFrom π prior (suffixTape k tape) j) =
      (N.withInitial (handoff (M.decode prior))).compile.command
        ((N.withInitial (handoff (M.decode prior))).compile.state (π.withPrefix prior) (suffixTape k tape) j) := by
    change whole.instruction _ = N.instruction _
    rw [rightInstruction M N handoff measurableHandoff after.2.1, after.2.2]
  have next := compactTrainingSequence_withInitial stock fallback scale rounds cs input
    (completeCompactCenter stock fallback h rounds scale (M.decode prior))
  change N.withInitial (handoff (M.decode prior)) = _ at next
  dsimp only at after cmd ⊢
  rw [next] at after cmd
  let nextM := compactTrainingSequence stock fallback scale rounds cs
    (completeCompactCenter stock fallback h rounds scale (M.decode prior))
  let localHistory := nextM.compile.state (π.withPrefix prior) (suffixTape k tape) j
  change whole.compile.state π tape (k+j) = prior.append localHistory ∧
    whole.compile.command (whole.compile.state π tape (k+j)) = nextM.compile.command localHistory ∧
    compactTrainingSequenceRead stock fallback scale rounds (h::cs)
      (whole.decode (whole.compile.state π tape (k+j))) =
        compactTrainingSequenceRead stock fallback scale rounds cs (nextM.decode localHistory)
  have prefixEq : whole.compile.state π tape k = prior := before.1
  rw [whole.compile.state_add π tape k j, prefixEq]
  refine ⟨after.1,cmd,?_⟩
  have readEq (z : CompactTrainingStage n q m ⊕ CompactSequenceState n q m cs) :
      compactTrainingSequenceRead stock fallback scale rounds (h::cs) z =
        compactTrainingSequenceRead stock fallback scale rounds cs (TranscriptMachine.rightState handoff z) := by
    cases z <;> rfl
  rw [readEq]
  exact congrArg (compactTrainingSequenceRead stock fallback scale rounds cs) after.2.2

set_option maxHeartbeats 2000000 in
theorem compactTrainingSequence_stopped (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape)
    (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g)) :
    (compactTrainingSequence stock fallback scale rounds centers input).compile.stopped π tape
      (compactCenterHorizon n m * centers.length) := by
  induction centers generalizing input π tape with
  | nil => rfl
  | cons h cs ih =>
    let M := carryCompactCenter stock fallback h input
    let W := compactTrainingSequence stock fallback scale rounds (h::cs) input
    have now := carryCompactCenter_stopped stock fallback h input π sound (nonnegative h) tape
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape now
    let j := compactCenterHorizon n m * cs.length
    have after := compactTrainingSequence_tail stock fallback scale rounds h cs input π tape k j first
    have stopped : W.compile.stopped π tape (k+j) := after.2.1.trans (ih _ _ _)
    have bound : k+j ≤ compactCenterHorizon n m * (h::cs).length := by
      rw [List.length_cons,Nat.mul_succ]
      exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left kle _)
    unfold RandomProtocol.stopped
    rwa [W.compile.state_freeze π tape bound stopped]

set_option maxHeartbeats 2000000 in
theorem compactTrainingObservation_cons (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (h : Fin n) (cs : List (Fin n)) (input : CompactTrainingLedger n q m)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (k : ℕ)
    (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g))
    (kle : k ≤ compactCenterHorizon n m)
    (first : let M := carryCompactCenter stock fallback h input
      M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    let M := carryCompactCenter stock fallback h input
    let prior := M.compile.state π tape k
    let out := groupedTrainingOutput h fallback stock π tape
    let later := (compactNextEligible stock scale h rounds input.1 out, (h,input.1,out) :: input.2)
    compactTrainingObservation stock fallback scale rounds (h::cs) input π tape =
      compactTrainingObservation stock fallback scale rounds cs later (π.withPrefix prior) (suffixTape k tape) := by
  let M := carryCompactCenter stock fallback h input
  let W := compactTrainingSequence stock fallback scale rounds (h::cs) input
  let prior := M.compile.state π tape k
  let later := completeCompactCenter stock fallback h rounds scale (M.decode prior)
  let j := compactCenterHorizon n m * cs.length
  have after := compactTrainingSequence_tail stock fallback scale rounds h cs input π tape k j first
  have tailStop := compactTrainingSequence_stopped stock fallback scale rounds cs later
    (π.withPrefix prior) (suffixTape k tape) sound nonnegative
  have stopped : W.compile.stopped π tape (k+j) := after.2.1.trans tailStop
  have bound : k+j ≤ compactCenterHorizon n m * (h::cs).length := by
    rw [List.length_cons,Nat.mul_succ]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left kle _)
  have complete := carryCompactCenter_complete_at stock fallback h scale rounds input π tape kle
    ((M.compile.atFirstStop_iff π tape k).mp first).1
  dsimp only
  dsimp only [compactTrainingObservation]
  have frozen : (compactTrainingSequence stock fallback scale rounds (h::cs) input).compile.state π tape
      (compactCenterHorizon n m * (h::cs).length) = W.compile.state π tape (k+j) :=
    W.compile.state_freeze π tape bound stopped
  dsimp only at complete
  rw [frozen, ← complete]
  exact after.2.2

end
end Cake.Cubic
