import Cake.Cubic.DialogueDraw

/-! Execution of the fixed-length draw block against a policy that sees the
complete public transcript. The returned value depends on the first tape
coordinate alone. Padding draws can occur only after that value is fixed. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory
noncomputable section

variable {ι P X : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
variable {d : P × UnitPoint → Dialogue ι X} (borel : BorelFamily d)
variable (p : P) (limit : ℕ) (render : X → Allocation ι) (fallback : Allocation ι)
variable {v : ι → Valuation} (π : ReplyPolicy v)

local notation "M" => drawMachine d borel p limit render fallback

private theorem advance_draw (R : RandomProtocol ι) (π : ReplyPolicy v) {h : History}
    (tag : R.command h = Instruction.draw) (u : UnitPoint) :
    R.advance π h u = h.push (.inr u) := by
  rw [RandomProtocol.advance, tag]
  rfl

private theorem decode_after_first (tape : RandomTape) :
    (M).decode ((M).compile.state π tape 1) = .inr (0, ReplayState.start (p, tape 0)) := by
  change (M).decode ((M).compile.advance π History.empty (tape 0)) = _
  have tag : (M).compile.command History.empty = Instruction.draw := rfl
  rw [advance_draw _ _ tag, (M).decode_push]
  rfl

theorem drawMachine_elapsed (tape : RandomTape) {k : ℕ} (before : k ≤ limit) :
    ∃ s : ReplayState (P × UnitPoint),
      (M).decode ((M).compile.state π tape (k+1)) = .inr (k,s) ∧ s.1 = (p, tape 0) := by
  induction k with
  | zero => exact ⟨_, decode_after_first borel p limit render fallback π tape, rfl⟩
  | succ k ih =>
    obtain ⟨s, decoded, parameter⟩ := ih (by omega)
    let history := (M).compile.state π tape (k+1)
    have active : ¬limit ≤ k := by omega
    have tag : (M).compile.command history =
        (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask := by
      change (M).instruction ((M).decode history) = _
      rw [decoded]
      simp only [drawMachine, DrawState.instruction, if_neg active]
    rcases h : s.current d with x | ⟨q,next⟩
    · rw [h] at tag
      refine ⟨s, ?_, parameter⟩
      change (M).decode ((M).compile.advance π history (tape (k+1))) = _
      rw [advance_draw _ _ tag, (M).decode_push, show (M).decode history = .inr (k,s) from decoded]
      rfl
    · rw [h] at tag
      let request := Request.ofQuery q
      refine ⟨s.push (π.answer (history, request)), ?_, parameter⟩
      change (M).decode ((M).compile.advance π history (tape (k+1))) = _
      rw [(M).compile.advance_ask π tag, (M).decode_push,
        show (M).decode history = .inr (k,s) from decoded]
      rfl

theorem drawMachine_stopped (tape : RandomTape) :
    (M).compile.stopped π tape (limit+1) := by
  obtain ⟨s, decoded, _⟩ := drawMachine_elapsed borel p limit render fallback π tape le_rfl
  change (M).instruction ((M).decode _) = Instruction.finish
  rw [decoded]
  simp [drawMachine, DrawState.instruction]

def DrawState.output (d : P × UnitPoint → Dialogue ι X) (default : X) :
    DrawState P → X
  | .inl _ => default
  | .inr (_,s) => (s.current d).observation.elim id (fun _ => default)

include borel in
theorem DrawState.measurable_output (default : X) :
    Measurable (DrawState.output d default) :=
  measurable_const.sumElim ((measurable_id.sumElim measurable_const).comp
    ((ReplayState.measurable_observation borel).comp measurable_snd))

def drawBlockOutput (default : X) (tape : RandomTape) : X :=
  DrawState.output d default ((M).decode ((M).compile.state π tape (limit+1)))

theorem measurable_drawBlockOutput (default : X) :
    Measurable (drawBlockOutput borel p limit render fallback π default) :=
  (DrawState.measurable_output borel default).comp
    ((M).decode_measurable.comp ((M).compile.measurable_state π (limit+1)))

theorem drawBlockOutput_checked (default : X) (tape : RandomTape) {post : UnitPoint → X → Prop}
    (cert : ∀ u, Checked v (post u) limit (d (p,u))) :
    post (tape 0) (drawBlockOutput borel p limit render fallback π default tape) := by
  obtain ⟨s, decoded, param⟩ := drawMachine_elapsed borel p limit render fallback π tape le_rfl
  have reachable : (M).Reachable v (.inr (limit,s)) := decoded ▸
    (M).decode_reachable ((M).compile.state_legalTrace π tape (limit+1))
  obtain ⟨_, _, _, checked⟩ := drawMachine_reachable_checked borel render fallback cert reachable
  rw [Nat.sub_self] at checked
  obtain ⟨x, current, ok⟩ :
      ∃ x, s.current d = Dialogue.ret x ∧ post s.1.2 x := by
    generalize eq : s.current d = D at checked
    cases checked with
    | ret good => exact ⟨_, rfl, good⟩
  simpa [drawBlockOutput, decoded, DrawState.output, current, observation, param] using ok

private theorem same_state_or_return {a b : RandomTape} (sameSeed : a 0 = b 0)
    {k : ℕ} (before : k ≤ limit) :
    (M).compile.state π a (k+1) = (M).compile.state π b (k+1) ∨
      ∃ s : ReplayState (P × UnitPoint), ∃ x : X,
        (M).decode ((M).compile.state π a (k+1)) = .inr (k,s) ∧
        (M).decode ((M).compile.state π b (k+1)) = .inr (k,s) ∧
        s.current d = .ret x := by
  induction k with
  | zero =>
    left
    change (M).compile.advance π History.empty (a 0) =
      (M).compile.advance π History.empty (b 0)
    rw [sameSeed]
  | succ k ih =>
    let ha := (M).compile.state π a (k+1)
    let hb := (M).compile.state π b (k+1)
    have active : ¬limit ≤ k := by omega
    have tagged {h : History} {s : ReplayState (P × UnitPoint)}
        (decoded : (M).decode h = .inr (k,s)) :
        (M).compile.command h =
          (s.current d).observation.elim (fun _ => Instruction.draw) Instruction.ask := by
      change (M).instruction ((M).decode h) = _
      rw [decoded]
      simp only [drawMachine, DrawState.instruction, if_neg active]
    have nextRet {h : History} {s : ReplayState (P × UnitPoint)} {x : X} {u : UnitPoint}
        (decoded : (M).decode h = .inr (k,s)) (ret : s.current d = .ret x) :
        (M).decode ((M).compile.advance π h u) = .inr (k+1,s) := by
      have tag : (M).compile.command h = Instruction.draw := by
        rw [tagged decoded, ret]
        rfl
      rw [advance_draw _ _ tag, (M).decode_push, decoded]
      rfl
    rcases ih (by omega) with equal | ⟨s,x,da,db,ret⟩
    · obtain ⟨s, da, _⟩ := drawMachine_elapsed borel p limit render fallback π a (k := k) (by omega)
      change ha = hb at equal
      have db : (M).decode hb = .inr (k,s) := by rwa [← equal]
      rcases ret : s.current d with x | ⟨q,next⟩
      · exact Or.inr ⟨s,x,nextRet da ret,nextRet db ret,ret⟩
      · left
        have ta : (M).compile.command ha = Instruction.ask (Request.ofQuery q) := by
          rw [tagged da, ret]
          rfl
        have tb : (M).compile.command hb = Instruction.ask (Request.ofQuery q) := by rwa [← equal]
        change (M).compile.advance π ha (a (k+1)) = (M).compile.advance π hb (b (k+1))
        rw [(M).compile.advance_ask π ta, (M).compile.advance_ask π tb]
        exact congrArg (fun h : History => h.push (.inl (π.answer (h, Request.ofQuery q)))) equal
    · exact Or.inr ⟨s,x,nextRet da ret,nextRet db ret,ret⟩

theorem drawBlockOutput_congr (default : X) {a b : RandomTape} (sameSeed : a 0 = b 0) :
    drawBlockOutput borel p limit render fallback π default a =
      drawBlockOutput borel p limit render fallback π default b := by
  unfold drawBlockOutput
  rcases same_state_or_return borel p limit render fallback π sameSeed (k := limit) le_rfl with
    same | ⟨s,x,da,db,ret⟩
  · rw [same]
  · rw [da, db]

/-- This law allows substitution of the proof about all legal replies to a
single seed directly into a law about the actual randomized protocol. -/
theorem drawBlockOutput_map (default : X) :
    tapeLaw.map (drawBlockOutput borel p limit render fallback π default) =
      uniformUnit.map (fun u =>
        drawBlockOutput borel p limit render fallback π default (fun _ => u)) := by
  let sectionOutput := fun u : UnitPoint =>
    drawBlockOutput borel p limit render fallback π default (fun _ => u)
  have measured : Measurable sectionOutput := (measurable_drawBlockOutput
    borel p limit render fallback π default).comp (measurable_pi_lambda _ (fun _ => measurable_id))
  have factor : drawBlockOutput borel p limit render fallback π default =
      sectionOutput ∘ fun t => t 0 := by
    funext t
    exact drawBlockOutput_congr borel p limit render fallback π default rfl
  change tapeLaw.map (drawBlockOutput borel p limit render fallback π default) =
    uniformUnit.map sectionOutput
  rw [factor, ← Measure.map_map measured (measurable_pi_apply 0), tapeLaw_coordinate]

end
end Cake.NearCubic.Dialogue
