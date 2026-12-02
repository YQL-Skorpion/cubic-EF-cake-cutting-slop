import Cake.Cubic.FamilyMeasuredHandoff
import Cake.Cubic.MeasuredMachineRetry
import Cake.Cubic.MachineComposeBounded

/-! Bounded actual handoffs for measured families, including a
history-based gate on the first stage's success. -/

namespace Cake.Cubic.TranscriptMachine.Family

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {I P Q S T : Type*} [MeasurableSpace I] [MeasurableSpace P] [MeasurableSpace Q]
  [MeasurableSpace S] [MeasurableSpace T] {v : I → NearCubic.Valuation}

theorem machine_path_exact (G : Family I Q T) (x : Q) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let h := (G.specialize x).compile.state π tape j
    (G.machine x).compile.state π tape j = h ∧
      (G.machine x).decode h = (x,(G.specialize x).decode h) ∧
      (G.machine x).compile.command h = (G.specialize x).compile.command h := by
  intro h
  obtain ⟨same,decoded⟩ := G.machine_execution x π tape j
  refine ⟨same,decoded,?_⟩
  change G.action ((G.machine x).decode h) = G.action (x,(G.specialize x).decode h)
  rw [decoded]

variable (F : Family I P S) (G : Family I Q T) (pick : P × S → Q) (measured : Measurable pick) (p : P)

def handoff (s : S) : Q × T := (pick (p,s),G.start (pick (p,s)))

include measured in
theorem measurable_handoff : Measurable (handoff G pick p) :=
  (measured.prodMk (G.startMeasurable.comp measured)).comp (measurable_const.prodMk measurable_id)

theorem handoff_machine (s : S) :
    ((G.machine (pick (p,F.start p))).withInitial (handoff G pick p s)) = G.machine (pick (p,s)) := rfl

local notation "M" => F.specialize p
local notation "N" => G.machine (pick (p,F.start p))
local notation "R" => Family.specialize (Family.thenWithParams F G pick measured) p
local notation "transfer" => handoff G pick p
local notation "hm" => measurable_handoff G pick measured p

theorem bounded_handoff_tail (π : ReplyPolicy v) (a b : ℕ)
    (tail : ∀ j ≤ a, ∀ tape, (M).compile.state π tape j ∈ (M).compile.atFirstStop j → ∀ fresh,
      let h := (M).compile.state π tape j
      let x := pick (p,(M).decode h)
      (G.specialize x).compile.stopped (π.withPrefix h) fresh b) :
    TranscriptMachine.FirstStopTail (M) (N) (transfer) π a b := by
  intro j within tape first fresh
  dsimp only
  rw [handoff_machine F G pick p]
  let h := (M).compile.state π tape j
  let x := pick (p,(M).decode h)
  have eq := G.machine_path_exact x (π.withPrefix h) fresh b
  unfold RandomProtocol.stopped
  rw [eq.1,eq.2.2]
  exact tail j within tape first fresh

theorem bounded_handoff_stops (π : ReplyPolicy v) (a b : ℕ)
    (stops : ∀ tape, (M).compile.stopped π tape a)
    (tail : ∀ j ≤ a, ∀ tape, (M).compile.state π tape j ∈ (M).compile.atFirstStop j → ∀ fresh,
      let h := (M).compile.state π tape j
      let x := pick (p,(M).decode h)
      (G.specialize x).compile.stopped (π.withPrefix h) fresh b) (tape : RandomTape) :
    (R).compile.stopped π tape (a+b) := by
  rw [F.specialize_thenWithParams G pick measured p]
  exact (M).thenMachine_stopped_add (N) (transfer) (hm) π a b stops
    (bounded_handoff_tail F G pick p π a b tail) tape

theorem bounded_handoff_rejection (π : ReplyPolicy v) (a b : ℕ)
    (stops : ∀ tape, (M).compile.stopped π tape a)
    (tail : ∀ j ≤ a, ∀ tape, (M).compile.state π tape j ∈ (M).compile.atFirstStop j → ∀ fresh,
      let h := (M).compile.state π tape j
      let x := pick (p,(M).decode h)
      (G.specialize x).compile.stopped (π.withPrefix h) fresh b)
    (firstPass : History → Bool) (secondPass : Q × T → Bool)
    (fMeasured : Measurable firstPass) (sMeasured : Measurable secondPass) {failure : ℝ≥0∞}
    (sectionBound : ∀ j ≤ a, ∀ tape, (M).compile.state π tape j ∈ (M).compile.atFirstStop j →
      let h := (M).compile.state π tape j
      firstPass h = true →
      let x := pick (p,(M).decode h)
      let next := G.specialize x
      tapeLaw {fresh | secondPass (x,next.decode (next.compile.state (π.withPrefix h) fresh b)) ≠ true} ≤ failure) :
    tapeLaw {tape | secondPass (rightState (transfer) ((R).decode ((R).compile.state π tape (a+b)))) ≠ true} ≤
      tapeLaw {tape | firstPass ((M).compile.state π tape a) ≠ true} + failure := by
  rw [F.specialize_thenWithParams G pick measured p]
  apply (M).thenMachine_bounded_rejection_history (N) (transfer) (hm) π a b stops
    (bounded_handoff_tail F G pick p π a b tail) firstPass secondPass fMeasured sMeasured
  intro j within tape first h passed
  dsimp only
  rw [handoff_machine F G pick p]
  refine (measure_mono (t := {fresh | _}) ?_).trans (sectionBound j within tape first passed)
  intro fresh bad
  let x := pick (p,(M).decode h)
  have eq := G.machine_path_exact x (π.withPrefix h) fresh b
  change secondPass ((G.machine x).decode ((G.machine x).compile.state (π.withPrefix h) fresh b)) ≠ true at bad
  rw [eq.1,eq.2.1] at bad
  exact bad

theorem bounded_handoff_path (π : ReplyPolicy v) (post : Q × T → Prop)
    (firstCuts : ∀ tape j i u z, (M).compile.command ((M).compile.state π tape j) =
      Instruction.ask (.inr (i,u,z)) → z.val ≤ (v i).mass u.val 1)
    (tail : ∀ j tape, (M).compile.state π tape j ∈ (M).compile.atFirstStop j → ∀ fresh l,
      let h := (M).compile.state π tape j
      let x := pick (p,(M).decode h)
      let next := G.specialize x
      let observed := next.compile.state (π.withPrefix h) fresh l
      (∀ i u z, next.compile.command observed = Instruction.ask (.inr (i,u,z)) → z.val ≤ (v i).mass u.val 1) ∧
        (next.compile.command observed = Instruction.finish → post (x,next.decode observed)))
    (tape : RandomTape) (j : ℕ) :
    let h := (R).compile.state π tape j
    (∀ i u z, (R).compile.command h = Instruction.ask (.inr (i,u,z)) → z.val ≤ (v i).mass u.val 1) ∧
      ((R).compile.command h = Instruction.finish → post (rightState (transfer) ((R).decode h))) := by
  rw [F.specialize_thenWithParams G pick measured p]
  apply (M).thenMachine_path_post (N) (transfer) (hm) π post firstCuts _ tape j
  intro l history first fresh k
  dsimp only
  rw [handoff_machine F G pick p]
  let h := (M).compile.state π history l
  let x := pick (p,(M).decode h)
  have eq := G.machine_path_exact x (π.withPrefix h) fresh k
  change (∀ i u z, (G.machine x).compile.command ((G.machine x).compile.state (π.withPrefix h) fresh k) =
    Instruction.ask (.inr (i,u,z)) → z.val ≤ (v i).mass u.val 1) ∧
    ((G.machine x).compile.command ((G.machine x).compile.state (π.withPrefix h) fresh k) = Instruction.finish →
      post ((G.machine x).decode ((G.machine x).compile.state (π.withPrefix h) fresh k)))
  rw [eq.1,eq.2.2,eq.2.1]
  exact tail l history first fresh k

end
end Cake.Cubic.TranscriptMachine.Family
