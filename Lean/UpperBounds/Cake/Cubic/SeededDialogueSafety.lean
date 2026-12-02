import Cake.Cubic.SeededDialogue
import Cake.Cubic.RetryProtocol

/-! Pathwise query accounting and feasible Cut questions for a seeded
dialogue. Revealing its full finite seed does not charge oracle queries. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι P X : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
variable {m : ℕ} {d : P × (Fin m → UnitPoint) → Dialogue ι X} (borel : BorelFamily d)
variable (p : P) (render : X → Allocation ι) (fallback : Allocation ι)
variable {v : ι → Valuation}

local notation "M" => seededMachine borel p render fallback

private theorem early_not_ready {r : SeedMachine.Register} (early : r.1 < m) :
    r ∉ (SeedMachine.machine m fallback).finished := by
  simp [TranscriptMachine.finished, SeedMachine.machine, early, Instruction.draw, Instruction.finish]

private theorem seededMachine_early {r : SeedMachine.Register} (early : r.1 < m) :
    (M).instruction (.inl r) = Instruction.draw := by
  change ((SeedMachine.machine m fallback).thenMachine _ _ _).instruction (.inl r) = _
  rw [(SeedMachine.machine m fallback).thenMachine_instruction_left _ _ _ (early_not_ready fallback early)]
  simp [SeedMachine.machine, early]

theorem seededMachine_reachable_feasible (safe : ∀ u, Feasible v (d (p,u))) {z : SeededState m P}
    (before : (M).Reachable v z) :
    Feasible v ((z.replay p).current d) := by
  induction before with
  | initial => exact safe _
  | @draw z _ tag u ih =>
    have wait : ¬ z.ready := by
      intro ready
      have cmd := seededMachine_instruction borel p render fallback ready
      exact (ReplayState.instruction_ne_draw d _) (cmd.symm.trans tag)
    rcases z with r | s
    · have early : r.1 < m := Nat.lt_of_not_ge wait
      change Feasible v ((SeededState.replay p ((M).receive (.inl r, .inr u))).current d)
      unfold seededMachine
      rw [(SeedMachine.machine m fallback).thenMachine_receive_left _ _ _
        (early_not_ready fallback early)]
      exact safe _
    · exact (wait trivial).elim
  | @ask z q _ tag answer legal ih =>
    have ready : z.ready := by
      rcases z with r | s
      · by_contra! early
        have q : r.1 < m := Nat.lt_of_not_ge early
        rw [seededMachine_early borel p render fallback q] at tag
        simp [Instruction.draw, Instruction.ask] at tag
      · trivial
    have asks : (z.replay p).instruction d = Instruction.ask q :=
      (seededMachine_instruction borel p render fallback ready).symm.trans tag
    obtain ⟨next, current⟩ := ReplayState.current_of_ask d asks
    rw [seededMachine_receive_answer borel p render fallback ready]
    change Feasible v ((((z.replay p).push answer)).current d)
    rw [ReplayState.current_push, current]
    rw [current] at ih
    cases ih with
    | ask _ rest => exact rest answer.reply legal

theorem seededMachine_cuts_feasible (safe : ∀ u, Feasible v (d (p,u))) {h : History}
    (past : (M).compile.LegalTrace v h) {i : ι} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (M).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let z := (M).decode h
  have valid : Feasible v ((z.replay p).current d) :=
    seededMachine_reachable_feasible borel p render fallback safe ((M).decode_reachable past)
  change (M).instruction z = _ at tag
  have ready : z.ready := by
    rcases z with r | s
    · by_contra! early
      have q : r.1 < m := Nat.lt_of_not_ge early
      rw [seededMachine_early borel p render fallback q] at tag
      simp [Instruction.draw, Instruction.ask] at tag
    · trivial
  have asks := (seededMachine_instruction borel p render fallback ready).symm.trans tag
  obtain ⟨next, current⟩ := ReplayState.current_of_ask d asks
  rw [current] at valid
  cases valid with
  | ask fits _ => exact fits

theorem seededMachine_totalQueries_le (π : ReplyPolicy v) (tape : RandomTape)
    {cap : ℕ} (stopped : (M).compile.stopped π tape (m+cap)) :
    (M).compile.totalQueries π tape ≤ (cap : ℝ≥0∞) := by
  classical
  unfold RandomProtocol.totalQueries
  rw [tsum_eq_sum (s := Finset.Ico m (m+cap))]
  · calc
      _ ≤ ∑ _j ∈ Finset.Ico m (m+cap), (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro j _
        rcases (M).compile.command ((M).compile.state π tape j) with _ | (_ | _) <;>
          simp [Instruction.queryCharge]
      _ = _ := by simp [Nat.card_Ico]
  · intro j outside
    by_cases early : j < m
    · obtain ⟨r, decoded, count, _⟩ := SeedMachine.register_prefix m fallback
        (transcriptMachine d borel (p, SeedMachine.tapePrefix m SeedMachine.start.2) render fallback)
        (SeededState.afterSeeds p) (SeededState.measurable_afterSeeds p) π tape early.le
      change (M).decode ((M).compile.state π tape j) = _ at decoded
      change ((M).instruction ((M).decode ((M).compile.state π tape j))).queryCharge = 0
      rw [decoded, seededMachine_early borel p render fallback (count.symm ▸ early)]
      rfl
    · have late : m+cap ≤ j := by
        by_contra! within
        exact outside (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt early, within⟩)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le late
      rw [(M).compile.state_add_eq_runWindow π,
        (M).compile.runWindow_of_finished π _ _ _ stopped, stopped]
      rfl

end
end Cake.NearCubic.Dialogue
