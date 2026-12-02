import Cake.Cubic.ClosedStage
import Cake.Cubic.RootBankController
import Cake.Cubic.CompactRepairController

/-! The initial read and recursion consume a verified uniform opening
controller, using the same universal drain constant in every branch. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {n : ℕ}

local instance terminalSideSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤

def terminalBankStage (n : ℕ) : BankStage n where
  State := List (Cell n)
  measuredState := inferInstance
  machine := ⟨[], fun _ => Instruction.finish, measurable_const, Prod.fst, measurable_fst, fun _ _ => ∅⟩
  enter := id
  measuredEnter := measurable_id
  result bank := (fun _ => bank,none)
  measuredResult := (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const

theorem terminalBankStage_correct (small : n ≤ 1) (cost : ℝ≥0∞) :
    (terminalBankStage n).Correct cost := by
  constructor
  · intro v bank valid s reachable i x a cut
    change Instruction.finish = Instruction.ask _ at cut
    simp [Instruction.finish, Instruction.ask] at cut
  · intro v bank valid s reached done
    have one : n = 1 := by have := valid.positivePopulation; omega
    subst n
    have same : s = bank := by
      cases reached with
      | initial => rfl
      | draw _ cmd _ => simp [BankStage.run, terminalBankStage, Instruction.finish, Instruction.draw] at cmd
      | ask _ cmd _ _ => simp [BankStage.run, terminalBankStage, Instruction.finish, Instruction.ask] at cmd
    subst s
    let actual : FairBankAllocation v bank :=
      ⟨fun _ => bank, fun x => by simp [Fin.sum_univ_one], fun i j => le_rfl⟩
    exact BankStageCertified.complete actual
  · intro v bank valid π
    refine ⟨Filter.Eventually.of_forall fun _ => ⟨0,rfl⟩,?_⟩
    simp [terminalBankStage, BankStage.run, TranscriptMachine.compile, RandomProtocol.totalQueries,
      Instruction.finish, Instruction.queryCharge]

theorem drains_block_neZero {n : ℕ} (large : 2 ≤ n) :
    NeZero (DrainParameters.blockCount n) :=
  ⟨(DrainParameters.blockCount_pos large).ne'⟩

/-- The opening stage need only return either a complete allocation or a
split with an absolute polynomial bound on the ratio to its margin. -/
theorem cubic_of_uniform_opening (factor : ℝ) (factorPos : 0 < factor) (C K : ℕ)
    (passing : MarketDrainsPass C)
    (choose : ∀ n : ℕ, 2 ≤ n → OpeningStage n)
    (verified : ∀ n (large : 2 ≤ n), (choose n large).Correct factor ((K*n^3 : ℕ) : ℝ≥0∞)) :
    CubicExpectedQueryBound := by
  obtain ⟨m,shrink⟩ := DrainParameters.residueCap_polynomial factor factorPos 6
  let all (n : ℕ) : BankStage n :=
    if large : 2 ≤ n then
      letI : NeZero n := ⟨by omega⟩
      letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
      closedStage (choose n large) C m
    else terminalBankStage n
  let bound := K+m*independentCost C
  have stages (n : ℕ) : (all n).Correct ((bound*n^3 : ℕ) : ℝ≥0∞) := by
    unfold all
    by_cases large : 2 ≤ n
    · rw [dif_pos large]
      letI : NeZero n := ⟨by omega⟩
      letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
      exact closedStage_correct (choose n large) C m (verified n large) large factorPos (shrink n large)
        (fun v bank _ ready => ready.passes_of_market large C passing)
    · rw [dif_neg large]
      exact terminalBankStage_correct (by omega) _
  refine ⟨2*bound+1,fun n large => ?_⟩
  let owner : Fin n := ⟨0,by omega⟩
  exact ⟨RootLedger.rootProtocol all owner,RootLedger.rootProtocol_solves all bound stages owner⟩

end
end Cake.Cubic
