import Cake.Cubic.FreshDialogueRounds
import Cake.Cubic.LegalTraceExecution
import Cake.Cubic.DialogueFeasible

/-! Every actual cut in every fresh round is feasible on every legal
history when the recorded checkpoint invariant controls the round. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory
noncomputable section

variable {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]
variable {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d)
variable (cap : ℕ) (render : P → Allocation ι) (fallback : Allocation ι) {v : ι → Valuation}

local notation "block" => drawMachine d borel
local notation "blocks" => freshRounds borel cap render fallback

theorem freshDrawMachine_reachable_feasible (p : P) (legal : ∀ u, Feasible v (d (p,u))) {z : DrawState P}
    (visited : (block p cap render fallback).Reachable v z) :
    match z with
    | .inl w => w = p
    | .inr (_,s) => s.1.1 = p ∧ Feasible v (s.current d) := by
  induction visited with
  | initial => rfl
  | @draw z _ tag u ih =>
    rcases z with w | ⟨j,s⟩
    · change w = p at ih
      subst w
      exact ⟨rfl,legal u⟩
    · exact ih
  | @ask z q _ tag a reply ih =>
    rcases z with w | ⟨j,s⟩
    · change Instruction.draw = Instruction.ask q at tag
      simp [Instruction.draw,Instruction.ask] at tag
    · change (if cap ≤ j then Instruction.finish else
        (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask) = Instruction.ask q at tag
      by_cases late : cap ≤ j
      · simp [late,Instruction.finish,Instruction.ask] at tag
      rw [if_neg late] at tag
      rcases here : s.current d with x | ⟨q',next⟩
      · simp [here,observation,Instruction.ask,Instruction.draw] at tag
      · simp only [here,observation,Sum.elim_inr,Instruction.ask,Sum.inr.injEq] at tag
        have same : q' = q.query := by rw [← tag, Request.query_ofQuery]
        subst q'
        obtain ⟨param,good⟩ := ih
        rw [here] at good
        change s.1.1 = p ∧ Feasible v ((s.push a).current d)
        rw [ReplayState.current_push,here]
        cases good with
        | ask _ all => exact ⟨param,all a.reply reply⟩

theorem drawMachine_feasible_cut (p : P) (legal : ∀ u, Feasible v (d (p,u))) {h : History}
    (visited : (block p cap render fallback).compile.LegalTrace v h)
    {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (block p cap render fallback).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let M := block p cap render fallback
  change M.instruction (M.decode h) = _ at tag
  rcases whereNow : M.decode h with _ | ⟨j,s⟩
  · rw [whereNow] at tag
    simp [M,drawMachine,DrawState.instruction,Instruction.draw,Instruction.ask] at tag
  · rw [whereNow] at tag
    have reach : M.Reachable v (.inr (j,s)) := whereNow ▸ M.decode_reachable visited
    have well := freshDrawMachine_reachable_feasible borel cap render fallback p legal reach
    change (if cap ≤ j then Instruction.finish else
        (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask) = _ at tag
    by_cases late : cap ≤ j
    · simp [late,Instruction.finish,Instruction.ask] at tag
    rw [if_neg late] at tag
    rcases here : s.current d with result | ⟨q,next⟩
    · simp [here,observation,Instruction.draw,Instruction.ask] at tag
    · simp only [here,observation,Sum.elim_inr,Instruction.ask,Sum.inr.injEq] at tag
      have same : q = IntervalRW.Query.cut i x a := by
        have eq := congrArg Request.query tag
        change (Request.ofQuery q).query = IntervalRW.Query.cut i x a at eq
        rwa [Request.query_ofQuery] at eq
      subst q
      have valid := well.2
      rw [here] at valid
      cases valid with
      | ask fits _ => exact fits

theorem freshRounds_path_cut (safe : P → Prop) (cert : ∀ p, safe p → ∀ u, Checked v safe cap (d (p,u)))
    (legal : ∀ p, safe p → ∀ u, Feasible v (d (p,u))) (π : ReplyPolicy v) (tape : RandomTape)
    (n : ℕ) (p : P) (initial : safe p) {j : ℕ} {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (blocks n p).compile.command ((blocks n p).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  induction n generalizing p π tape j with
  | zero => simp [freshRounds,TranscriptMachine.compile,Instruction.finish,Instruction.ask] at tag
  | succ n ih =>
    let M := block p cap render fallback
    let N := blocks n p
    by_cases early : j < cap+1
    · have localCommand := M.thenMachine_before_command N (freshRoundReadout (d := d) n)
        (measurable_freshRoundReadout borel n) π tape j
        (fun _ hj => drawMachine_notStopped_before borel cap render fallback p π tape (hj.trans_lt early))
      change (blocks (n+1) p).compile.command ((blocks (n+1) p).compile.state π tape j) = _ at localCommand
      rw [localCommand] at tag
      exact drawMachine_feasible_cut borel cap render fallback p (legal p initial)
        (M.compile.state_legalTrace π tape j) tag
    · have later : cap+1 ≤ j := Nat.le_of_not_gt early
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le later
      rw [(freshRounds_after borel cap render fallback π tape n p l).2.1] at tag
      exact ih _ _ _ (drawMachine_checkpoint_checked borel cap render fallback π tape p
        (post := fun _ => safe) (cert p initial)) tag

theorem freshRounds_feasible_cut [Fintype ι] [MeasurableSingletonClass ι]
    (safe : P → Prop) (cert : ∀ p, safe p → ∀ u, Checked v safe cap (d (p,u)))
    (legal : ∀ p, safe p → ∀ u, Feasible v (d (p,u))) (n : ℕ) (p : P) (initial : safe p) {h : History}
    (past : (blocks n p).compile.LegalTrace v h) {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (blocks n p).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  obtain ⟨π,tape,got⟩ := (blocks n p).compile.legalTrace_executable past
  exact freshRounds_path_cut borel cap render fallback safe cert legal π tape n p initial (got.symm ▸ tag)

end
end Cake.NearCubic.Dialogue
