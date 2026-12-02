import Cake.Cubic.SplitRecursion
import Cake.Cubic.ChartMeasurable
import Cake.Cubic.LegalTraceExecution
import Cake.Cubic.DrainCouponContinuation

/-! Recorded input and output of one recursive stage. A stage's machine
and its entry function are fixed before valuations are chosen. The
certificate concerns the valuation profile only in the correctness proof. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Finset Set
open scoped ENNReal Classical
noncomputable section

abbrev BankAwards (n : ℕ) := Fin n → List (Cell n)

local instance bankNamesMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤

abbrev BankSplitData (n : ℕ) := Finset (Fin n) × List (Cell n)
abbrev BankStageResult (n : ℕ) := BankAwards n × Option (BankSplitData n)

structure BankStage (n : ℕ) where
  State : Type
  measuredState : MeasurableSpace State
  machine : @TranscriptMachine (Fin n) State inferInstance measuredState
  enter : List (Cell n) → State
  measuredEnter : @Measurable (List (Cell n)) State inferInstance measuredState enter
  result : State → BankStageResult n
  measuredResult : @Measurable State (BankStageResult n) measuredState inferInstance result

attribute [instance] BankStage.measuredState

structure PositiveBank {n : ℕ} (v : Fin n → Valuation) (bank : List (Cell n)) : Prop where
  positivePopulation : 0 < n
  sound : Sound v bank
  positiveRows : ∀ i, 0 < total i bank
  sparse : ∀ x : ℝ, (atPoint x).cells bank ≤ 1

theorem BilateralSplit.smaller_nonempty {n : ℕ} {v : Fin n → Valuation} {bank : List (Cell n)}
    (S : BilateralSplit v bank) : (smallerSide S.side).Nonempty := by
  unfold smallerSide
  split
  · exact S.side_nonempty
  · exact S.other_nonempty

inductive BankStageCertified {n : ℕ} {v : Fin n → Valuation} {bank : List (Cell n)} :
    BankStageResult n → Prop
  | complete (A : FairBankAllocation v bank) : BankStageCertified (A.awards, none)
  | split (A : BilateralSplit v bank)
      (fit : ∀ i, A.scale i * total i A.allocation.residue ≤ A.margin) :
      BankStageCertified (A.allocation.awards, some (A.side, A.allocation.residue))

namespace BankStage

variable {n : ℕ} (S : BankStage n)

def run (bank : List (Cell n)) : TranscriptMachine (Fin n) S.State :=
  {S.machine with initial := S.enter bank}

structure Correct (q : ℝ≥0∞) : Prop where
  feasible : ∀ v bank, PositiveBank v bank → ∀ s, (S.run bank).Reachable v s →
    ∀ i x a, S.machine.instruction s = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1
  sound : ∀ v bank, PositiveBank v bank → ∀ s, (S.run bank).Reachable v s →
    S.machine.instruction s = Instruction.finish → BankStageCertified (v := v) (bank := bank) (S.result s)
  budget : ∀ v bank, PositiveBank v bank → ∀ π : ReplyPolicy v,
    (∀ᵐ tape ∂tapeLaw, ∃ m, (S.run bank).compile.stopped π tape m) ∧
    (∫⁻ tape, (S.run bank).compile.totalQueries π tape ∂tapeLaw) ≤ q

end BankStage

namespace AgentChart

variable {n k : ℕ}

theorem measurable_restrictCell (name : Fin k → Fin n) :
    Measurable (restrictCell name : Cell n → Cell k) := by
  apply measurable_cell_mk
  · exact measurable_cell_interval
  · exact measurable_pi_lambda _ fun i => measurable_cell_mass (name i)

theorem measurable_restrict (name : Fin k → Fin n) :
    Measurable (restrict name : List (Cell n) → List (Cell k)) :=
  measurable_list_map (measurable_restrictCell name)

theorem measurable_eraseRows :
    Measurable (eraseRows n : List (Cell k) → List (Cell n)) := by
  apply measurable_list_map
  exact measurable_cell_mk measurable_cell_interval measurable_const

theorem measurable_liftAward (name : Fin k ↪ Fin n) :
    Measurable (liftAward name : BankAwards k → BankAwards n) := by
  apply measurable_pi_lambda
  intro i
  unfold liftAward
  split
  · exact measurable_eraseRows.comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_appendAwards :
    Measurable (fun z : BankAwards n × BankAwards n => fun i => z.1 i ++ z.2 i) := by
  apply measurable_pi_lambda
  intro i
  have first : Measurable (fun z : BankAwards n × BankAwards n => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have second : Measurable (fun z : BankAwards n × BankAwards n => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact measurable_list_append.comp (first.prodMk second)

end AgentChart
end
end Cake.Cubic
