import Cake.Cubic.IndependentDrainController
import Cake.Cubic.BankStage

/-! A measured independent drain can start on the earlier stage's actual
remaining bank. Its fixed-bank specialization is the analyzed machine. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open Cake.Cubic.DrainTrialInput Cake.Cubic.TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]

local instance drainFamilyTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

open private noAllocation independentRead borel_independentRead from Cake.Cubic.IndependentDrainController

def independentFamily (C : ℕ) : Family (Fin n) (List (Cell n)) (IndependentState n C) :=
  let F := Family.seeded borel_independentRead id measurable_id [] (fun _ => noAllocation) noAllocation
  let N := variableDrainRetry (t := C*n) (0 : Fin n) noAllocation (emptyEnteringDrain n)
  let G := Family.fromMachine N (fun _ => N.initial) measurable_const
  let handoff := fun z : List (Cell n) × IndependentInputState n => independentMove C z.1 z.2
  have hm : Measurable handoff :=
    (measurable_variableDrainStart _ _).comp ((measurable_option_getD (emptyEnteringDrain n)).comp
      (Family.measurable_seededReadout measurable_id borel_independentRead none))
  F.thenFamily G handoff hm

theorem independentFamily_specialize (C : ℕ) (bank : List (Cell n)) :
    (independentFamily C).specialize bank = independentMachine C bank := by
  unfold independentFamily independentMachine
  rw [Family.specialize_thenFamily, Family.seeded_specialize]
  rfl

theorem measurable_independentJointResult (C : ℕ) :
    Measurable (fun z : List (Cell n) × IndependentState n C => independentResult C z.1 z.2) := by
  have hm : Measurable (fun z : List (Cell n) × IndependentInputState n => independentMove C z.1 z.2) :=
    (measurable_variableDrainStart _ _).comp ((measurable_option_getD (emptyEnteringDrain n)).comp
      (Family.measurable_seededReadout measurable_id borel_independentRead none))
  let R := VariableDrainState n (C*n)
  let e := MeasurableEquiv.prodSumDistrib (List (Cell n)) (IndependentInputState n) R
  have measured := ((measurable_variableDrainResult (0 : Fin n)).comp
    ((hm.sumElim (measurable_snd : Measurable (Prod.snd : List (Cell n) × R → R))).comp e.measurable))
  convert measured using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

abbrev DrainRunState (n C : ℕ) := List (Cell n) × IndependentState n C

def independentRun (C : ℕ) (bank : List (Cell n)) : TranscriptMachine (Fin n) (DrainRunState n C) :=
  (independentFamily C).machine bank

theorem measurable_independentRunInitial (C : ℕ) : Measurable (fun bank : List (Cell n) => (independentRun C bank).initial) :=
  measurable_id.prodMk (independentFamily C).startMeasurable

theorem independentRun_changeInitial (C : ℕ) (old new : List (Cell n)) :
    (independentRun C old).withInitial ((independentRun C new).initial) = independentRun C new := rfl

theorem independentRun_execution (C : ℕ) (bank : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := independentRun C bank
    let N := independentMachine C bank
    let h := N.compile.state π tape j
    M.compile.state π tape j = h ∧ M.decode h = (bank,N.decode h) ∧ M.compile.command h = N.compile.command h := by
  have exec := (independentFamily C).machine_execution bank π tape j
  rw [independentFamily_specialize C bank] at exec
  refine ⟨exec.1,exec.2,?_⟩
  let h := (independentMachine C bank).compile.state π tape j
  have tag : (independentRun C bank).compile.command h =
      ((independentFamily C).specialize bank).compile.command h := by
    change (independentFamily C).action (((independentFamily C).machine bank).decode
      ((independentMachine C bank).compile.state π tape j)) = _
    rw [exec.2]
    have eq := independentFamily_specialize (n := n) C bank
    change (independentFamily C).action (bank,(independentMachine C bank).decode h) =
      (independentFamily C).action (bank,((independentFamily C).specialize bank).decode h)
    rw [eq]
  rwa [independentFamily_specialize C bank] at tag

theorem independentRun_budget (C : ℕ) {v : Fin n → Valuation} {bank : List (Cell n)}
    (population : 2 ≤ n) (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (rate : ∀ p (ready : IndependentReady v bank p), IndependentReady.Passes C p (ready.valid population))
    (π : ReplyPolicy v) :
    (∀ᵐ tape ∂tapeLaw, ∃ j, (independentRun C bank).compile.stopped π tape j) ∧
      (∫⁻ tape, (independentRun C bank).compile.totalQueries π tape ∂tapeLaw) ≤
        ((independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
  have limit := independentMachine_budget C population positive sound rate π
  have tag (tape : RandomTape) (j : ℕ) :
      (independentRun C bank).compile.command ((independentRun C bank).compile.state π tape j) =
        (independentMachine C bank).compile.command ((independentMachine C bank).compile.state π tape j) := by
    have ex := independentRun_execution C bank π tape j
    rw [ex.1]
    exact ex.2.2
  constructor
  · filter_upwards [limit.1] with tape ⟨i,done⟩
    exact ⟨i,(tag tape i).trans done⟩
  · refine (lintegral_congr (fun tape => ?_)).le.trans limit.2
    unfold RandomProtocol.totalQueries
    congr 1 with i
    rw [tag tape i]

theorem independentRun_path (C : ℕ) {v : Fin n → Valuation} {bank : List (Cell n)}
    (population : 2 ≤ n) (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := independentRun C bank
    let h := M.compile.state π tape j
    (∀ i x a, M.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (M.compile.command h = Instruction.finish →
      ∃ alloc : PartialBankAllocation v bank,
        independentResult C (M.decode h).1 (M.decode h).2 = some (alloc.awards,alloc.residue) ∧
        ∀ i, total i alloc.residue ≤ DrainParameters.residueCap n * total i bank) := by
  dsimp only
  have ex := independentRun_execution C bank π tape j
  rw [ex.1, ex.2.2, ex.2.1]
  have proof := independentMachine_path C population positive sound π tape j
  refine ⟨proof.1,fun done => ?_⟩
  obtain ⟨out,alloc,result,eq,shrink⟩ := proof.2 done
  exact ⟨alloc,result.trans (congrArg some eq),shrink⟩

end
end Cake.Cubic
