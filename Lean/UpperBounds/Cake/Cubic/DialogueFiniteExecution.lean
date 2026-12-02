import Cake.Cubic.DialogueMachine
import Cake.Cubic.DialogueFeasible
import Cake.Cubic.MachineComposeCost

/-! A capped deterministic Borel dialogue stops by its checked number of
queries, preserves the output certificate, and issues only feasible cuts
on every legal transcript. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι P X : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
variable {d : P → Dialogue ι X} (borel : BorelFamily d) (p : P)
variable (render : X → Allocation ι) (fallback : Allocation ι) {v : ι → Valuation}

local notation "D" => transcriptMachine d borel p render fallback

theorem transcriptMachine_pending_count (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (pending : ¬(D).compile.stopped π tape j) :
    ((D).decode ((D).compile.state π tape j)).2.1 = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let h := (D).compile.state π tape j
    have earlier : ¬(D).compile.stopped π tape j := by
      intro stop
      apply pending
      unfold RandomProtocol.stopped at stop ⊢
      change (D).compile.command ((D).compile.advance π h (tape j)) = Instruction.finish
      rw [(D).compile.advance_finish π stop]
      exact stop
    rcases tag : (D).compile.command h with u | (u | q)
    · cases u
      exact (earlier tag).elim
    · cases u
      exact ((ReplayState.instruction_ne_draw d ((D).decode h)) tag).elim
    · change ((D).decode ((D).compile.advance π h (tape j))).2.1 = j+1
      rw [(D).compile.advance_ask π tag,(D).decode_push]
      change (((D).decode h).push _).2.1 = j+1
      exact congrArg (fun b : ℕ => b+1) (ih earlier)

theorem transcriptMachine_stopped_checked {post : X → Prop} {cap : ℕ} (cert : Checked v post cap (d p))
    (π : ReplyPolicy v) (tape : RandomTape) : (D).compile.stopped π tape cap := by
  by_contra missing
  let h := (D).compile.state π tape cap
  let s := (D).decode h
  have seen : (D).Reachable v s := (D).decode_reachable ((D).compile.state_legalTrace π tape cap)
  obtain ⟨_,_,compiled⟩ := transcriptMachine_reachable_checked borel render fallback cert seen
  have count : s.2.1 = cap := transcriptMachine_pending_count borel p render fallback π tape cap missing
  rw [count,Nat.sub_self] at compiled
  generalize here : s.current d = current at compiled
  cases compiled with
  | ret actual =>
    apply missing
    change s.instruction d = Instruction.finish
    simp [ReplayState.instruction,here,observation]

theorem transcriptMachine_output_checked {post : X → Prop} {cap : ℕ} (cert : Checked v post cap (d p))
    {h : History} (past : (D).compile.LegalTrace v h) (done : (D).compile.command h = Instruction.finish) :
    ∃ x, ((D).decode h).result d = some x ∧ post x := by
  let s := (D).decode h
  have seen : (D).Reachable v s := (D).decode_reachable past
  obtain ⟨_,_,compiled⟩ := transcriptMachine_reachable_checked borel render fallback cert seen
  obtain ⟨x,here⟩ := ReplayState.current_of_finish d done
  change s.current d = _ at here
  rw [here] at compiled
  generalize fuel : cap-s.2.1 = b at compiled
  cases compiled with
  | ret actual =>
    refine ⟨x,?_ ,actual⟩
    change s.result d = some x
    simp [ReplayState.result,here,observation]

theorem transcriptMachine_queryBound {post : X → Prop} {cap : ℕ} (cert : Checked v post cap (d p))
    (π : ReplyPolicy v) (tape : RandomTape) : (D).compile.totalQueries π tape ≤ (cap : ℝ≥0∞) := by
  rw [(D).compile.totalQueries_split π tape cap,
    (D).compile.remainingQueries_of_stopped π _ _ (transcriptMachine_stopped_checked borel p render fallback cert π tape),add_zero]
  calc
    _ ≤ ∑ j ∈ Finset.range cap, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j _
      rcases (D).compile.command ((D).compile.state π tape j) with _ | (_ | _) <;> simp [Instruction.queryCharge]
    _ = _ := by simp

theorem transcriptMachine_reachable_feasible (legal : Feasible v (d p)) {s : ReplayState P}
    (seen : (D).Reachable v s) : Feasible v (s.current d) := by
  induction seen with
  | initial => exact legal
  | draw _ action _ _ => exact ((ReplayState.instruction_ne_draw d _) action).elim
  | @ask state q _ action a legalReply ih =>
    obtain ⟨next,here⟩ := ReplayState.current_of_ask d action
    change Feasible v ((state.push a).current d)
    rw [ReplayState.current_push,here]
    rw [here] at ih
    cases ih with
    | ask _ further => exact further a.reply legalReply

theorem transcriptMachine_cuts_feasible (legal : Feasible v (d p)) {h : History} (past : (D).compile.LegalTrace v h)
    {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (action : (D).compile.command h = Instruction.ask (.inr (i,x,a))) : a.val ≤ (v i).mass x.val 1 := by
  obtain ⟨next,here⟩ := ReplayState.current_of_ask d action
  have valid := transcriptMachine_reachable_feasible borel p render fallback legal ((D).decode_reachable past)
  rw [here] at valid
  cases valid with
  | ask fits _ => exact fits

end
end Cake.NearCubic.Dialogue
