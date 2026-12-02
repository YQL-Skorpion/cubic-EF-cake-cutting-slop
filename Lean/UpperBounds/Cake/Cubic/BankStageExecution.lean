import Cake.Cubic.BankStageFrame
import Cake.Cubic.MachineEmbed
import Cake.Cubic.DrainTrialHandoffProbability

/-! A frame's path and query count agree with an execution on the local
names. The global policy sees the entire same transcript. -/

namespace Cake.Cubic.BankEntry

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {stages : ∀ k, BankStage k} {n k : ℕ} {v : Fin n → Valuation}
    (name : Roster k n) (bank : List (Cell k)) (π : ReplyPolicy v) (tape : RandomTape)

local notation "E" => enter (stages := stages) name bank
local notation "M" => machine (E)
local notation "L" => BankStage.run (stages k) bank
local notation "pol" => π.restrict (measurable_rosterApply name)

theorem frame_execution (j : ℕ) :
    let h := (L).compile.state (pol) tape j
    (M).compile.state π tape j = h ∧ (M).decode h = .inr ⟨k,name,(L).decode h⟩ :=
  (L).embedding_execution (M) (measurable_rosterApply name) (fun s => .inr ⟨k,name,s⟩)
    rfl (fun _ => rfl) (fun _ _ => rfl) π tape j

theorem frame_command (j : ℕ) :
    (M).compile.command ((M).compile.state π tape j) =
      ((L).compile.command ((L).compile.state (pol) tape j)).rename name := by
  have ex := frame_execution (stages := stages) name bank π tape j
  change (M).instruction ((M).decode ((M).compile.state π tape j)) = _
  rw [ex.1, ex.2]
  rfl

private theorem rename_finished (a : Instruction (Fin k)) :
    a.rename name = Instruction.finish ↔ a = Instruction.finish := by
  rcases a with _ | (_ | _) <;> simp [Instruction.rename, Instruction.finish, Instruction.draw, Instruction.ask]

theorem frame_stopped (j : ℕ) :
    (M).compile.stopped π tape j ↔ (L).compile.stopped (pol) tape j := by
  unfold RandomProtocol.stopped
  rw [frame_command]
  exact rename_finished name _

theorem frameTotalQueries :
    (M).compile.totalQueries π tape = (L).compile.totalQueries (pol) tape := by
  unfold RandomProtocol.totalQueries
  congr 1 with j
  rw [frame_command, Instruction.rename_charge]

variable {q : ℝ≥0∞} (verified : (stages k).Correct q) (good : PositiveBank (v ∘ name) bank)

include verified good

theorem frame_budget :
    (∀ᵐ tape ∂tapeLaw, ∃ j, (M).compile.stopped π tape j) ∧
    (∫⁻ tape, (M).compile.totalQueries π tape ∂tapeLaw) ≤ q := by
  have localBudget := verified.budget (v ∘ name) bank good (pol)
  constructor
  · filter_upwards [localBudget.1] with t ⟨j,stopped⟩
    exact ⟨j,(frame_stopped name bank π t j).mpr stopped⟩
  · simp_rw [frameTotalQueries]
    exact localBudget.2

theorem frame_feasible (j : ℕ) (i : Fin n) (x : UnitPoint) (a : IntervalRW.RequestedValue)
    (request : (M).compile.command ((M).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let h := (L).compile.state (pol) tape j
  have legal := (L).decode_reachable ((L).compile.state_legalTrace (pol) tape j)
  rw [frame_command] at request
  rcases cmd : (L).compile.command h with u | (u | q)
  · change ((L).compile.command h).rename name = _ at request
    rw [cmd] at request
    simp [Instruction.rename, Instruction.finish, Instruction.ask] at request
  · change ((L).compile.command h).rename name = _ at request
    rw [cmd] at request
    simp [Instruction.rename, Instruction.draw, Instruction.ask] at request
  · change ((L).compile.command h).rename name = _ at request
    rw [cmd] at request
    rcases q with ⟨dest,interval⟩ | ⟨dest,left,value⟩
    · simp [Instruction.rename, Instruction.ask, Request.rename] at request
    · simp only [Instruction.rename, Instruction.ask, Request.rename, Sum.inr.injEq,
        Prod.mk.injEq] at request
      obtain ⟨rfl,rfl,rfl⟩ := request
      exact verified.feasible (v ∘ name) bank good _ legal dest left value cmd

theorem frame_certified (j : ℕ) (stopped : (M).compile.stopped π tape j) :
    let h := (L).compile.state (pol) tape j
    let s := (L).decode h
    (M).decode ((M).compile.state π tape j) = .inr ⟨k,name,s⟩ ∧
      BankStageCertified (v := v ∘ name) (bank := bank) ((stages k).result s) := by
  dsimp only
  have ex := frame_execution (stages := stages) name bank π tape j
  rw [ex.1, ex.2]
  refine ⟨rfl, verified.sound (v ∘ name) bank good _ ?_ ((frame_stopped name bank π tape j).mp stopped)⟩
  exact (L).decode_reachable ((L).compile.state_legalTrace (pol) tape j)

end
end Cake.Cubic.BankEntry
