import Cake.Cubic.DialogueDrawExecution
import Cake.Cubic.MachineComposeCost

/-! Sequential finite blocks of one fresh uniform draw and a Borel
dialogue. A block's output determines the next block's input. Future
proposal seeds are never visible to replies in the current block. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]

def DrawState.checkpoint (d : P × UnitPoint → Dialogue ι P) : DrawState P → P
  | .inl p => p
  | .inr (_,s) => (s.current d).observation.elim id (fun _ => s.1.1)

theorem DrawState.measurable_checkpoint {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d) :
    Measurable (DrawState.checkpoint d) := by
  let R := ReplayState (P × UnitPoint)
  have read : Measurable (fun p : R × (P ⊕ Request ι) => p.2.elim id (fun _ => p.1.1.1)) := by
    let e := MeasurableEquiv.prodSumDistrib R P (Request ι)
    convert (measurable_snd.sumElim measurable_fst.fst.fst).comp e.measurable using 1
    funext p
    rcases p with ⟨_, _ | _⟩ <;> rfl
  exact measurable_id.sumElim ((read.comp (measurable_id.prodMk (ReplayState.measurable_observation borel))).comp measurable_snd)

def FreshRoundState (P : Type*) : ℕ → Type _
  | 0 => P
  | n+1 => DrawState P ⊕ FreshRoundState P n

instance freshRoundMeasurableSpace : (n : ℕ) → MeasurableSpace (FreshRoundState P n)
  | 0 => ‹MeasurableSpace P›
  | n+1 =>
    letI := freshRoundMeasurableSpace n
    inferInstanceAs (MeasurableSpace (DrawState P ⊕ FreshRoundState P n))

def FreshRoundState.enter : (n : ℕ) → P → FreshRoundState P n
  | 0, p => p
  | _+1, p => .inl (.inl p)

theorem FreshRoundState.measurable_enter (n : ℕ) : Measurable (FreshRoundState.enter (P := P) n) := by
  cases n
  · exact measurable_id
  · exact measurable_inl.comp measurable_inl

def FreshRoundState.checkpoint (d : P × UnitPoint → Dialogue ι P) : (n : ℕ) → FreshRoundState P n → P
  | 0, p => p
  | _+1, .inl s => s.checkpoint d
  | n+1, .inr s => checkpoint d n s

theorem FreshRoundState.measurable_checkpoint {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d)
    (n : ℕ) : Measurable (FreshRoundState.checkpoint d n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (DrawState.measurable_checkpoint borel).sumElim ih

omit [MeasurableSpace ι] [MeasurableSpace P] in
@[simp] theorem FreshRoundState.checkpoint_enter (d : P × UnitPoint → Dialogue ι P) (n : ℕ) (p : P) :
    FreshRoundState.checkpoint d n (FreshRoundState.enter n p) = p := by cases n <;> rfl

variable {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d)
variable (cap : ℕ) (render : P → Allocation ι) (fallback : Allocation ι)

def freshRoundReadout (n : ℕ) (s : DrawState P) : FreshRoundState P n :=
  FreshRoundState.enter n (s.checkpoint d)

include borel in
theorem measurable_freshRoundReadout (n : ℕ) : Measurable (freshRoundReadout (d := d) n) :=
  (FreshRoundState.measurable_enter n).comp (DrawState.measurable_checkpoint borel)

def freshRounds : (n : ℕ) → P → TranscriptMachine ι (FreshRoundState P n)
  | 0, p => {
      initial := p
      instruction := fun _ => Instruction.finish
      instructionMeasurable := measurable_const
      receive := Prod.fst
      receiveMeasurable := measurable_fst
      allocation := render }
  | n+1, p => (drawMachine d borel p cap render fallback).thenMachine
      (freshRounds n p) (freshRoundReadout n) (measurable_freshRoundReadout borel n)

@[simp] theorem freshRounds_initial (n : ℕ) (p : P) :
    (freshRounds borel cap render fallback n p).initial = FreshRoundState.enter n p := by cases n <;> rfl

theorem freshRounds_withInitial (n : ℕ) (p next : P) :
    (freshRounds borel cap render fallback n p).withInitial (FreshRoundState.enter n next) =
      freshRounds borel cap render fallback n next := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let first := drawMachine d borel next cap render fallback
    let handoff := freshRoundReadout (d := d) n
    let hMeas := measurable_freshRoundReadout borel n
    have step := congrArg (fun machine => first.thenMachine machine handoff hMeas) ih
    exact step

theorem drawMachine_notStopped_before (p : P) {v : ι → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) {t : ℕ} (before : t < cap+1) :
    ¬(drawMachine d borel p cap render fallback).compile.stopped π tape t := by
  cases t with
  | zero =>
    change Instruction.draw (ι := ι) ≠ Instruction.finish
    simp [Instruction.draw, Instruction.finish]
  | succ t =>
    obtain ⟨s, whereNow, _⟩ := drawMachine_elapsed borel p cap render fallback π tape (k := t) (by omega)
    change (drawMachine d borel p cap render fallback).instruction
      ((drawMachine d borel p cap render fallback).decode _) ≠ Instruction.finish
    rw [whereNow]
    have short : ¬ cap ≤ t := by omega
    rcases now : s.current d with _ | ⟨_,_⟩ <;>
      simp [drawMachine, DrawState.instruction, short, now, observation, Instruction.draw, Instruction.finish, Instruction.ask]

def freshRoundsOutput {v : ι → Valuation} (π : ReplyPolicy v) (n : ℕ) (p : P) (tape : RandomTape) : P :=
  let M := freshRounds borel cap render fallback n p
  FreshRoundState.checkpoint d n (M.decode (M.compile.state π tape (n*(cap+1))))

theorem measurable_freshRoundsOutput {v : ι → Valuation} (π : ReplyPolicy v) (n : ℕ) (p : P) :
    Measurable (freshRoundsOutput borel cap render fallback π n p) :=
  (FreshRoundState.measurable_checkpoint borel n).comp
    ((freshRounds borel cap render fallback n p).decode_measurable.comp
      ((freshRounds borel cap render fallback n p).compile.measurable_state π _))

section Execution

variable {v : ι → Valuation} (π : ReplyPolicy v) (tape : RandomTape)

local notation "block" => drawMachine d borel
local notation "blocks" => freshRounds borel cap render fallback

theorem freshRounds_first (n : ℕ) (p : P) {j : ℕ} (early : j ≤ cap+1) :
    let one := block p cap render fallback
    let many := blocks (n+1) p
    let history := one.compile.state π tape j
    many.compile.state π tape j = history ∧
      many.decode history = Sum.inl (one.decode history) := by
  exact (block p cap render fallback).thenMachine_before (blocks n p) (freshRoundReadout n)
    (measurable_freshRoundReadout borel n) π tape j
      (fun l prev => drawMachine_notStopped_before borel cap render fallback p π tape (prev.trans_le early))

theorem freshRounds_after (n : ℕ) (p : P) (j : ℕ) :
    let one := block p cap render fallback
    let many := blocks (n+1) p
    let earlier := one.compile.state π tape (cap+1)
    let next := blocks n ((one.decode earlier).checkpoint d)
    let localHistory := next.compile.state (π.withPrefix earlier) (suffixTape (cap+1) tape) j
    let history := many.compile.state π tape ((cap+1)+j)
    history = earlier.append localHistory ∧
      many.compile.command history = next.compile.command localHistory ∧
      FreshRoundState.checkpoint d (n+1) (many.decode history) =
        FreshRoundState.checkpoint d n (next.decode localHistory) := by
  let M := block p cap render fallback
  let N := blocks n p
  let handoff := freshRoundReadout (d := d) n
  let trust := measurable_freshRoundReadout borel n
  let many := blocks (n+1) p
  let earlier := M.compile.state π tape (cap+1)
  let start := M.decode earlier
  let next := blocks n (start.checkpoint d)
  let fresh := suffixTape (cap+1) tape
  let curr := next.compile.state (π.withPrefix earlier) fresh j
  let whole := many.compile.state π tape ((cap+1)+j)
  have stopped : M.compile.stopped π tape (cap+1) := drawMachine_stopped borel p cap render fallback π tape
  obtain ⟨samePrefix, decoded⟩ := freshRounds_first borel cap render fallback π tape n p (j := cap+1) le_rfl
  have nextMachine : N.withInitial (handoff start) = next :=
    freshRounds_withInitial borel cap render fallback n p _
  have getWhole : whole = many.compile.continueFrom π earlier fresh j := by
    change many.compile.state π tape (cap+1+j) = _
    rw [many.compile.state_add, samePrefix]
    rfl
  have run := M.thenMachine_after N handoff trust π earlier start stopped decoded fresh j
  dsimp only at run
  rw [nextMachine] at run
  change many.compile.continueFrom π earlier fresh j = earlier.append curr ∧
    M.rightReady (many.decode (many.compile.continueFrom π earlier fresh j)) ∧
    TranscriptMachine.rightState handoff (many.decode (many.compile.continueFrom π earlier fresh j)) = next.decode curr at run
  rw [← getWhole] at run
  obtain ⟨joined, ready, state⟩ := run
  change whole = earlier.append curr ∧ many.compile.command whole = next.compile.command curr ∧ _
  refine ⟨joined, ?_, ?_⟩
  · have first : earlier ∈ M.compile.atFirstStop (cap+1) :=
      (M.compile.atFirstStop_iff π tape (cap+1)).mpr ⟨stopped, fun _ h =>
        drawMachine_notStopped_before borel cap render fallback p π tape h⟩
    rw [getWhole]
    have commands := M.thenMachine_after_command N handoff trust π tape (cap+1) first fresh j
    dsimp only at commands
    rw [nextMachine] at commands
    exact commands
  · rw [← state]
    cases many.decode whole with
    | inl previous => exact (FreshRoundState.checkpoint_enter d n (previous.checkpoint d)).symm
    | inr current => rfl

theorem freshRounds_stopped (n : ℕ) (p : P) :
    (blocks n p).compile.stopped π tape (n*(cap+1)) := by
  induction n generalizing p π tape with
  | zero => rfl
  | succ n ih =>
    have run := freshRounds_after borel cap render fallback π tape n p (n*(cap+1))
    unfold RandomProtocol.stopped at *
    rw [Nat.succ_mul, Nat.add_comm (n*(cap+1)), run.2.1]
    exact ih _ _ _

theorem freshRounds_succ_output (n : ℕ) (p : P) :
    let one := block p cap render fallback
    let earlier := one.compile.state π tape (cap+1)
    freshRoundsOutput borel cap render fallback π (n+1) p tape =
      freshRoundsOutput borel cap render fallback (π.withPrefix earlier) n
        ((one.decode earlier).checkpoint d) (suffixTape (cap+1) tape) := by
  unfold freshRoundsOutput
  dsimp only
  rw [Nat.succ_mul, Nat.add_comm (n*(cap+1))]
  exact (freshRounds_after borel cap render fallback π tape n p (n*(cap+1))).2.2

theorem freshRounds_prefix_checkpoint (n j : ℕ) (p : P) (within : j ≤ n) :
    let M := blocks n p
    FreshRoundState.checkpoint d n (M.decode (M.compile.state π tape (j*(cap+1)))) =
      freshRoundsOutput borel cap render fallback π j p tape := by
  induction n generalizing j p π tape with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero within
    rfl
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_mul, freshRoundsOutput, RandomProtocol.state]
      rfl
    | succ j =>
      have progress := freshRounds_after borel cap render fallback π tape n p (j*(cap+1))
      dsimp only
      rw [Nat.succ_mul, Nat.add_comm (j*(cap+1)), progress.2.2, freshRounds_succ_output]
      exact ih _ _ j _ (Nat.le_of_succ_le_succ within)

private theorem drawMachine_totalQueries_le (p : P) :
    (block p cap render fallback).compile.totalQueries π tape ≤ (cap : ℝ≥0∞) := by
  let M := block p cap render fallback
  rw [M.compile.totalQueries_split π tape (cap+1), M.compile.remainingQueries_of_stopped π _ _
    (drawMachine_stopped borel p cap render fallback π tape), add_zero]
  rw [Finset.sum_range_succ']
  have first : (M.compile.command (M.compile.state π tape 0)).queryCharge = 0 := rfl
  rw [first, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.range cap, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j _
      rcases M.compile.command (M.compile.state π tape (j+1)) with _ | (_ | _) <;>
        simp [Instruction.queryCharge]
    _ = cap := by simp

theorem freshRounds_totalQueries_le (n : ℕ) (p : P) :
    (blocks n p).compile.totalQueries π tape ≤ (n*cap : ℕ) := by
  induction n generalizing p π tape with
  | zero => simp [freshRounds, RandomProtocol.totalQueries, TranscriptMachine.compile, Instruction.queryCharge, Instruction.finish]
  | succ n ih =>
    let M := block p cap render fallback
    let N := blocks n p
    let earlier := M.compile.state π tape (cap+1)
    let shifted := π.withPrefix earlier
    let fresh := suffixTape (cap+1) tape
    let p' := (M.decode earlier).checkpoint d
    have first : earlier ∈ M.compile.atFirstStop (cap+1) :=
      (M.compile.atFirstStop_iff π tape (cap+1)).mpr
        ⟨drawMachine_stopped borel p cap render fallback π tape,
          fun _ h => drawMachine_notStopped_before borel cap render fallback p π tape h⟩
    have split := M.thenMachine_totalQueries_split N (freshRoundReadout (d := d) n)
      (measurable_freshRoundReadout borel n) π tape (cap+1) first
    change (blocks (n+1) p).compile.totalQueries π tape = M.compile.totalQueries π tape +
      (blocks (n+1) p).compile.remainingQueries π earlier fresh at split
    have remaining : (blocks (n+1) p).compile.remainingQueries π earlier fresh =
        (blocks n p').compile.totalQueries shifted fresh := by
      unfold RandomProtocol.remainingQueries RandomProtocol.totalQueries
      apply tsum_congr
      intro j
      have same : (blocks (n+1) p).compile.state π tape (cap+1) = earlier :=
        (freshRounds_first borel cap render fallback π tape n p (j := cap+1) le_rfl).1
      have global : (blocks (n+1) p).compile.state π tape (cap+1+j) =
          (blocks (n+1) p).compile.continueFrom π earlier fresh j := by
        rw [(blocks (n+1) p).compile.state_add π tape (cap+1) j, same]
        rfl
      rw [← global]
      exact congrArg Instruction.queryCharge (freshRounds_after borel cap render fallback π tape n p j).2.1
    rw [split, remaining, Nat.succ_mul, Nat.cast_add, add_comm]
    exact add_le_add (ih _ _ _) (drawMachine_totalQueries_le borel cap render fallback π tape p)

theorem drawMachine_checkpoint_checked (p : P) {post : UnitPoint → P → Prop}
    (cert : ∀ u, Checked v (post u) cap (d (p,u))) :
    let one := block p cap render fallback
    post (tape 0) ((one.decode (one.compile.state π tape (cap+1))).checkpoint d) := by
  let one := block p cap render fallback
  obtain ⟨r, state, param⟩ := drawMachine_elapsed borel p cap render fallback π tape (k := cap) le_rfl
  have reach : one.Reachable v (.inr (cap,r)) := state ▸
    one.decode_reachable (one.compile.state_legalTrace π tape (cap+1))
  obtain ⟨_,_,_,certified⟩ := drawMachine_reachable_checked borel render fallback cert reach
  rw [Nat.sub_self] at certified
  obtain ⟨result, now, valid⟩ : ∃ result, r.current d = .ret result ∧ post r.1.2 result := by
    generalize h : r.current d = D at certified
    cases certified with
    | ret valid => exact ⟨_,rfl,valid⟩
  change post (tape 0) ((one.decode (one.compile.state π tape (cap+1))).checkpoint d)
  rw [state]
  simpa only [DrawState.checkpoint, now, observation, Sum.elim_inl, id_eq, param] using valid

theorem freshRoundsOutput_invariant (n : ℕ) (p : P) (safe : P → Prop) (initial : safe p)
    (cert : ∀ p, safe p → ∀ u, Checked v safe cap (d (p,u))) :
    safe (freshRoundsOutput borel cap render fallback π n p tape) := by
  induction n generalizing p π tape with
  | zero =>
    rw [freshRoundsOutput, Nat.zero_mul]
    change safe p
    exact initial
  | succ n ih =>
    rw [freshRounds_succ_output]
    apply ih
    exact drawMachine_checkpoint_checked borel cap render fallback π tape p (post := fun _ => safe) (cert p initial)

end Execution

end
end Cake.NearCubic.Dialogue
