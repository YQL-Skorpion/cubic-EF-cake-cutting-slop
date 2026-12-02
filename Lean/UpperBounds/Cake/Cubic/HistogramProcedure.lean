import Cake.Cubic.StageOpening
import Cake.Cubic.HistogramRead
import Cake.Cubic.MeasuredMachineRetry
import Cake.Cubic.MachineComposeCost
import Cake.Cubic.FamilyDispatch

/-! Run the histogram on the currently recorded bank and pass the
measured table to the selected opening procedure. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue Market MeasureTheory Set
open TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q : ℕ}

local instance histogramSides : MeasurableSpace (Finset (Fin n)) := ⊤

abbrev Histogram (n q : ℕ) := ChartTable n (Fin q)

structure HistogramProcedure (n q : ℕ) where
  State : Type
  measured : MeasurableSpace State
  controller : @Family (Fin n) (Histogram n q) State inferInstance inferInstance measured
  output : Histogram n q × State → OpeningData n
  outputMeasured : @Measurable (Histogram n q × State) (OpeningData n) (@Prod.instMeasurableSpace _ _ inferInstance measured)
    inferInstance output

attribute [instance] HistogramProcedure.measured

namespace HistogramProcedure

variable (P : HistogramProcedure n q)

def run (H : Histogram n q) : TranscriptMachine (Fin n) (Histogram n q × P.State) :=
  P.controller.machine H

structure Correct (ref : Fin n) (factor : ℝ) (cost : ℝ≥0∞) : Prop where
  budget : ∀ (v : Fin n → Valuation) (bank : List (Cell n)), PositiveBank v bank →
    ∀ H : Histogram n q, HistogramSpec v ref bank H → ∀ π : ReplyPolicy v,
    (∀ᵐ tape ∂tapeLaw, ∃ j, (P.run H).compile.stopped π tape j) ∧
      (∫⁻ tape, (P.run H).compile.totalQueries π tape ∂tapeLaw) ≤ cost
  path : ∀ (v : Fin n → Valuation) (bank : List (Cell n)), PositiveBank v bank →
    ∀ H : Histogram n q, HistogramSpec v ref bank H → ∀ π : ReplyPolicy v, ∀ tape j,
    let M := P.run H
    let h := M.compile.state π tape j
    (∀ i x a, M.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (M.compile.command h = Instruction.finish →
      OpeningCertified factor (v := v) (bank := bank) (P.output (M.decode h)))

structure LocalCorrect (ref : Fin n) (factor : ℝ) (cost : ℝ≥0∞)
    (condition : Histogram n q → Prop) : Prop where
  budget : ∀ (v : Fin n → Valuation) (bank : List (Cell n)), PositiveBank v bank →
    ∀ H : Histogram n q, HistogramSpec v ref bank H → condition H → ∀ π : ReplyPolicy v,
    let M := P.controller.specialize H
    (∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j) ∧
      (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ cost
  path : ∀ (v : Fin n → Valuation) (bank : List (Cell n)), PositiveBank v bank →
    ∀ H : Histogram n q, HistogramSpec v ref bank H → condition H → ∀ π : ReplyPolicy v, ∀ tape j,
    let M := P.controller.specialize H
    let h := M.compile.state π tape j
    (∀ i x a, M.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (M.compile.command h = Instruction.finish →
      OpeningCertified factor (v := v) (bank := bank) (P.output (H,M.decode h)))

theorem correct_of_local {ref : Fin n} {factor : ℝ} {cost : ℝ≥0∞}
    (all : P.LocalCorrect ref factor cost (fun _ => True)) : P.Correct ref factor cost := by
  have fromFixed (H : Histogram n q) {v : Fin n → Valuation} (π : ReplyPolicy v)
      (tape : RandomTape) (j : ℕ) :
        let L := P.controller.specialize H
        let h := L.compile.state π tape j
        (P.run H).compile.state π tape j = h ∧ (P.run H).decode h = (H,L.decode h) ∧
          (P.run H).compile.command h = L.compile.command h := by
    have e := P.controller.machine_execution H π tape j
    dsimp only at e
    refine ⟨e.1,e.2,?_⟩
    change P.controller.action ((P.controller.machine H).decode
      ((P.controller.specialize H).compile.state π tape j)) = _
    rw [e.2]
    rfl
  constructor
  · intro v bank valid H hist π
    have budget := all.budget v bank valid H hist trivial π
    constructor
    · filter_upwards [budget.1] with tape ⟨j,stop⟩
      have eq := fromFixed H π tape j
      exact ⟨j,by unfold RandomProtocol.stopped; rw [eq.1,eq.2.2]; exact stop⟩
    · refine (lintegral_congr (fun tape => ?_)).le.trans budget.2
      unfold RandomProtocol.totalQueries
      congr 1 with j
      have eq := fromFixed H π tape j
      rw [eq.1,eq.2.2]
  · intro v bank valid H hist π tape j
    have path := all.path v bank valid H hist trivial π tape j
    have eq := fromFixed H π tape j
    dsimp only
    rw [eq.1,eq.2.2,eq.2.1]
    exact path

def choose (Q : HistogramProcedure n q) (goLeft : Set (Histogram n q))
    (meas : MeasurableSet goLeft) : HistogramProcedure n q where
  State := P.State ⊕ Q.State
  measured := inferInstance
  controller := P.controller.select Q.controller goLeft meas
  output z := z.2.elim (fun a => P.output (z.1,a)) (fun b => Q.output (z.1,b))
  outputMeasured := by
    let e := MeasurableEquiv.prodSumDistrib (Histogram n q) P.State Q.State
    convert (P.outputMeasured.sumElim Q.outputMeasured).comp e.measurable using 1
    funext z
    rcases z with ⟨_,_ | _⟩ <;> rfl

theorem choose_correct (Q : HistogramProcedure n q) (goLeft : Set (Histogram n q))
    (meas : MeasurableSet goLeft) {ref : Fin n} {factor : ℝ} {cost : ℝ≥0∞}
    (left : P.LocalCorrect ref factor cost (fun H => H ∈ goLeft))
    (right : Q.LocalCorrect ref factor cost (fun H => H ∉ goLeft)) :
    (P.choose Q goLeft meas).Correct ref factor cost := by
  apply correct_of_local
  constructor
  · intro v bank valid H hist _ π
    by_cases h : H ∈ goLeft
    · have bound := left.budget v bank valid H hist h π
      have agrees (tape : RandomTape) (j : ℕ) :=
        P.controller.select_left_execution Q.controller goLeft meas H h π tape j
      constructor
      · filter_upwards [bound.1] with tape ⟨j,done⟩
        have eq := agrees tape j
        refine ⟨j,?_⟩
        change ((P.controller.select Q.controller goLeft meas).specialize H).compile.command
          (((P.controller.select Q.controller goLeft meas).specialize H).compile.state π tape j) = _
        rw [eq.1,eq.2.2]
        exact done
      · refine (lintegral_congr (fun tape => ?_)).le.trans bound.2
        unfold RandomProtocol.totalQueries
        congr 1 with j
        have eq := agrees tape j
        change (((P.controller.select Q.controller goLeft meas).specialize H).compile.command
          (((P.controller.select Q.controller goLeft meas).specialize H).compile.state π tape j)).queryCharge = _
        rw [eq.1,eq.2.2]
    · have bound := right.budget v bank valid H hist h π
      have agrees (tape : RandomTape) (j : ℕ) :=
        P.controller.select_right_execution Q.controller goLeft meas H h π tape j
      constructor
      · filter_upwards [bound.1] with tape ⟨j,done⟩
        have eq := agrees tape j
        refine ⟨j,?_⟩
        change ((P.controller.select Q.controller goLeft meas).specialize H).compile.command
          (((P.controller.select Q.controller goLeft meas).specialize H).compile.state π tape j) = _
        rw [eq.1,eq.2.2]
        exact done
      · refine (lintegral_congr (fun tape => ?_)).le.trans bound.2
        unfold RandomProtocol.totalQueries
        congr 1 with j
        have eq := agrees tape j
        change (((P.controller.select Q.controller goLeft meas).specialize H).compile.command
          (((P.controller.select Q.controller goLeft meas).specialize H).compile.state π tape j)).queryCharge = _
        rw [eq.1,eq.2.2]
  · intro v bank valid H hist _ π tape j
    let M := (P.controller.select Q.controller goLeft meas).specialize H
    change (∀ i x a, M.compile.command (M.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) →
          a.val ≤ (v i).mass x.val 1) ∧
      (M.compile.command (M.compile.state π tape j) = Instruction.finish →
        OpeningCertified factor (v := v) (bank := bank) ((P.choose Q goLeft meas).output (H,M.decode (M.compile.state π tape j))))
    by_cases h : H ∈ goLeft
    · have eq := P.controller.select_left_execution Q.controller goLeft meas H h π tape j
      rw [eq.1,eq.2.2,eq.2.1]
      exact left.path v bank valid H hist h π tape j
    · have eq := P.controller.select_right_execution Q.controller goLeft meas H h π tape j
      rw [eq.1,eq.2.2,eq.2.1]
      exact right.path v bank valid H hist h π tape j

end HistogramProcedure

abbrev HistogramBankState (n : ℕ) := List (Cell n) × SeededState 0 (List (Cell n))

private def histogramDialogue (ref : Fin n) (q : ℕ) (z : List (Cell n) × (Fin 0 → UnitPoint)) :=
  readHistogram ref q z.1

private theorem borel_histogramDialogue (ref : Fin n) (q : ℕ) : BorelFamily (histogramDialogue ref q) :=
  (borel_readHistogram ref q).comp measurable_fst

def histogramFamily (ref : Fin n) (q : ℕ) : Family (Fin n) (List (Cell n)) (SeededState 0 (List (Cell n))) :=
  Family.seeded (borel_histogramDialogue ref q) id measurable_id [] (fun _ _ => ∅) (fun _ => ∅)

def histogramFirst (ref : Fin n) (q : ℕ) (bank : List (Cell n)) :
    TranscriptMachine (Fin n) (HistogramBankState n) :=
  (histogramFamily ref q).machine bank

def histogramReadout (ref : Fin n) (q : ℕ) (s : HistogramBankState n) : Option (Histogram n q) :=
  SeededState.output (histogramDialogue ref q) s.1 none s.2

theorem measurable_histogramReadout (ref : Fin n) (q : ℕ) : Measurable (histogramReadout ref q) :=
  Family.measurable_seededReadout measurable_id (borel_histogramDialogue ref q) none

def histogramReplay (ref : Fin n) (q : ℕ) (bank : List (Cell n)) :
    TranscriptMachine (Fin n) (SeededState 0 (List (Cell n))) :=
  seededMachine (borel_histogramDialogue ref q) bank (fun _ _ => ∅) (fun _ => ∅)

theorem histogramFamily_specialize (ref : Fin n) (q : ℕ) (bank : List (Cell n)) :
    (histogramFamily ref q).specialize bank = histogramReplay ref q bank :=
  Family.seeded_specialize ..

theorem histogramFirst_execution (ref : Fin n) (q : ℕ) (bank : List (Cell n)) {v : Fin n → Valuation}
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := histogramFirst ref q bank
    let R := histogramReplay ref q bank
    let h := R.compile.state π tape j
    M.compile.state π tape j = h ∧ M.decode h = (bank,R.decode h) ∧ M.compile.command h = R.compile.command h := by
  let F := histogramFamily ref q
  have spec := histogramFamily_specialize ref q bank
  have ex := F.machine_execution bank π tape j
  rw [spec] at ex
  refine ⟨ex.1,ex.2,?_⟩
  let h := (histogramReplay ref q bank).compile.state π tape j
  change F.action ((F.machine bank).decode ((histogramReplay ref q bank).compile.state π tape j)) = _
  rw [ex.2]
  exact congrArg (fun R => R.instruction ((histogramReplay ref q bank).decode h)) spec

def histogramQueryCap (n q : ℕ) : ℕ := (q-1)*(n+1)

theorem histogramFirst_checked (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    {bank : List (Cell n)} {v : Fin n → Valuation} (valid : PositiveBank v bank)
    (π : ReplyPolicy v) (tape : RandomTape) :
    let M := histogramFirst ref q bank
    let j := histogramQueryCap n q
    M.compile.stopped π tape j ∧
      ∃ H, histogramReadout ref q (M.decode (M.compile.state π tape j)) = some H ∧ HistogramSpec v ref bank H := by
  have cert := seededOutput_checked (m := 0) (borel_histogramDialogue ref q) bank (fun _ _ => ∅) (fun _ => ∅)
    π none tape (fun _ => readHistogram_checked v ref q qpos bank valid.sound valid.positiveRows)
  dsimp only
  have ex := histogramFirst_execution ref q bank π tape (histogramQueryCap n q)
  constructor
  · unfold RandomProtocol.stopped
    rw [ex.1,ex.2.2]
    simpa only [Nat.zero_add, histogramQueryCap, histogramReplay, RandomProtocol.stopped] using cert.2
  · rw [ex.1,ex.2.1]
    simpa only [Nat.zero_add, histogramQueryCap, histogramReplay, histogramReadout, seededOutput] using cert.1

theorem histogramFirst_output (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    {bank : List (Cell n)} {v : Fin n → Valuation} (valid : PositiveBank v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (done : (histogramFirst ref q bank).compile.stopped π tape j) :
    let M := histogramFirst ref q bank
    ∃ H, histogramReadout ref q (M.decode (M.compile.state π tape j)) = some H ∧ HistogramSpec v ref bank H := by
  let M := histogramFirst ref q bank
  have correct := histogramFirst_checked ref q qpos valid π tape
  have same : M.compile.state π tape j = M.compile.state π tape (histogramQueryCap n q) := by
    rcases le_total j (histogramQueryCap n q) with earlier | later
    · exact (M.compile.state_freeze π tape earlier done).symm
    · exact M.compile.state_freeze π tape later correct.1
  dsimp only
  rw [same]
  exact correct.2

theorem histogramFirst_charge (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    {bank : List (Cell n)} {v : Fin n → Valuation} (valid : PositiveBank v bank)
    (π : ReplyPolicy v) (tape : RandomTape) :
    (histogramFirst ref q bank).compile.totalQueries π tape ≤ (histogramQueryCap n q : ℝ≥0∞) := by
  let M := histogramFirst ref q bank
  let R := histogramReplay ref q bank
  have cert := seededOutput_checked (m := 0) (borel_histogramDialogue ref q) bank (fun _ _ => ∅) (fun _ => ∅)
    π none tape (fun _ => readHistogram_checked v ref q qpos bank valid.sound valid.positiveRows)
  have same : M.compile.totalQueries π tape = R.compile.totalQueries π tape := by
    unfold RandomProtocol.totalQueries
    congr 1 with j
    have ex := histogramFirst_execution ref q bank π tape j
    rw [ex.1,ex.2.2]
  rw [same]
  exact seededMachine_totalQueries_le (borel_histogramDialogue ref q) bank (fun _ _ => ∅) (fun _ => ∅) π tape cert.2

theorem histogramFirst_feasible (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    {bank : List (Cell n)} {v : Fin n → Valuation} (valid : PositiveBank v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (i : Fin n) (x : UnitPoint)
    (a : IntervalRW.RequestedValue) (cut : (histogramFirst ref q bank).compile.command
      ((histogramFirst ref q bank).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  have ex := histogramFirst_execution ref q bank π tape j
  rw [ex.1,ex.2.2] at cut
  exact seededMachine_cuts_feasible (borel_histogramDialogue ref q) bank (fun _ _ => ∅) (fun _ => ∅)
    (fun _ => readHistogram_feasible v ref q qpos bank valid.sound)
    ((histogramReplay ref q bank).compile.state_legalTrace π tape j) cut

end
end Cake.Cubic
