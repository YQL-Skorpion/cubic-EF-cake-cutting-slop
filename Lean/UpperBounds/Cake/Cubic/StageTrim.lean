import Cake.Cubic.StageOpening
import Cake.Cubic.MachineComposeCost

/-! Closing the protected split. The phase is idle on a completed
opening and pays for a fixed number of independent drains otherwise. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set Finset
open Cake.Cubic.TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]
  (C m : ℕ)

local instance trimTagSpace : MeasurableSpace (Finset (Fin n)) := ⊤

theorem measurable_trimResult : Measurable (trimResult (n := n) C m) := by
  let A := OpeningData n
  let J := RepeatDrainState n C m
  let e := MeasurableEquiv.prodSumDistrib A Unit J
  have left : Measurable (fun z : A × Unit => ((z.1.1,none) : BankStageResult n)) :=
    measurable_fst.fst.prodMk measurable_const
  let out (z : A × J) := repeatDrainReadout n C m z.2
  have chart := (measurable_repeatDrainReadout n C m).comp
    (measurable_snd : Measurable (Prod.snd : A × J → J))
  have awards : Measurable (fun z : A × J => fun i => z.1.1 i ++ (out z).1 i) :=
    AgentChart.measurable_appendAwards.comp (measurable_fst.fst.prodMk chart.fst)
  have moving : Measurable (fun z : List (Cell n) × OpeningSplitData n => (z.2.1,z.1)) :=
    measurable_snd.fst.prodMk measurable_fst
  have bank : Measurable (fun z : A × J => z.1.2.map (fun t => (t.1,(out z).2))) :=
    (measurable_option_map_with moving).comp (chart.snd.prodMk measurable_fst.snd)
  convert (left.sumElim (awards.prodMk bank)).comp e.measurable using 1
  funext s
  rcases s with ⟨_,_ | _⟩ <;> rfl

theorem trimExecution (a : BankAwards n) (d : OpeningSplitData n) {v : Fin n → Valuation}
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let data : OpeningData n := (a,some d)
    let M := repeatDrainMachine n C m d.2.1
    let N := trimMachine C m (trimInit C m data)
    let h := M.compile.state π tape j
    N.compile.state π tape j = h ∧ N.decode h = (data,.inr (M.decode h)) ∧
      N.compile.command h = M.compile.command h := by
  let data : OpeningData n := (a,some d)
  let M := repeatDrainMachine n C m d.2.1
  let N := trimMachine C m (trimInit C m data)
  have onlyInitial := repeatDrainMachine_changeInitial n C m [] d.2.1
  have instr : (repeatDrainMachine n C m []).instruction = M.instruction :=
    by simpa only [TranscriptMachine.withInitial] using congrArg (fun R => R.instruction) onlyInitial
  have recv : (repeatDrainMachine n C m []).receive = M.receive :=
    by simpa only [TranscriptMachine.withInitial] using congrArg (fun R => R.receive) onlyInitial
  have tag (s : RepeatDrainState n C m) : N.instruction (data,.inr s) = (M.instruction s).rename id := by
    change (repeatDrainMachine n C m []).instruction s = _
    rw [instr]
    rcases M.instruction s with ⟨⟩ | (⟨⟩ | (⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  have step (s : RepeatDrainState n C m) (event : TranscriptEvent) :
      N.receive ((data,.inr s),event) = (data,.inr (M.receive (s,event))) := by
    change (data,Sum.inr ((repeatDrainMachine n C m []).receive (s,event))) = _
    rw [recv]
  have init : N.initial = (data,.inr M.initial) := by
    have eq := repeatDrainMachine_initial n C m d.2.1
    change (data,Sum.inr (repeatDrainInitial n C m d.2.1)) = _
    rw [eq]
  have e := M.embedding_execution N measurable_id (fun s => (data,.inr s)) init tag step π tape j
  rw [TranscriptMachine.restrict_id_eq π] at e
  refine ⟨e.1,e.2,?_⟩
  change N.instruction (N.decode (M.compile.state π tape j)) = _
  refine (congrArg N.instruction e.2).trans ?_
  change (repeatDrainMachine n C m []).instruction (M.decode (M.compile.state π tape j)) = _
  rw [instr]
  rfl

variable {factor : ℝ} {v : Fin n → Valuation} {bank : List (Cell n)}
  (population : 2 ≤ n)

theorem trim_budget {data : OpeningData n} (cert : OpeningCertified factor (v := v) (bank := bank) data)
    (uniform : ∀ chart p (ready : IndependentReady v chart p),
      IndependentReady.Passes C p (ready.valid population)) (π : ReplyPolicy v) :
    let N := trimMachine C m (trimInit C m data)
    (∀ᵐ tape ∂tapeLaw, ∃ j, N.compile.stopped π tape j) ∧
      (∫⁻ tape, N.compile.totalQueries π tape ∂tapeLaw) ≤ ((m*independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
  cases cert with
  | complete A =>
    let N := trimMachine C m (trimInit C m (A.awards,none))
    have stop (tape : RandomTape) : N.compile.stopped π tape 0 := rfl
    refine ⟨Filter.Eventually.of_forall fun t => ⟨0,stop t⟩, ?_⟩
    have zero (tape : RandomTape) : N.compile.totalQueries π tape = 0 := by
      rw [N.compile.totalQueries_split π tape 0]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact N.compile.remainingQueries_of_stopped π _ _ (stop tape)
    change (∫⁻ tape, N.compile.totalQueries π tape ∂tapeLaw) ≤ _
    simp [zero]
  | split A bound =>
    let N := trimMachine C m (trimInit C m A.openingData)
    let M := repeatDrainMachine n C m A.allocation.residue
    have limit := repeatDrainMachine_budget C population uniform m A.allocation.residue_positive
      A.allocation.residue_sound π
    have tag (tape : RandomTape) (j : ℕ) :
        N.compile.command (N.compile.state π tape j) = M.compile.command (M.compile.state π tape j) := by
      have e := trimExecution C m A.allocation.awards
        (A.side,A.allocation.residue,A.scale,A.margin) π tape j
      rw [show N.compile.state π tape j = M.compile.state π tape j from e.1]
      exact e.2.2
    refine ⟨?_, (lintegral_congr (fun t => ?_)).le.trans limit.2⟩
    · filter_upwards [limit.1] with t ⟨j,stop⟩
      exact ⟨j,(tag t j).trans stop⟩
    · change N.compile.totalQueries π t = M.compile.totalQueries π t
      unfold RandomProtocol.totalQueries
      congr 1 with j
      rw [tag t j]

include population in
theorem trim_path {data : OpeningData n} (cert : OpeningCertified factor (v := v) (bank := bank) data)
    (factorPos : 0 < factor)
    (small : Cake.Cubic.DrainParameters.residueCap n ^ m ≤ 1/(factor*(n : ℝ)^6))
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let N := trimMachine C m (trimInit C m data)
    let h := N.compile.state π tape j
    (∀ i x a, N.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (N.compile.command h = Instruction.finish →
      BankStageCertified (v := v) (bank := bank) (trimResult C m (N.decode h))) := by
  cases cert with
  | complete A =>
    let N := trimMachine C m (trimInit C m (A.awards,none))
    have stop : N.compile.stopped π tape 0 := rfl
    have same := N.compile.state_freeze π tape (Nat.zero_le j) stop
    have tag : N.compile.command (N.compile.state π tape j) = Instruction.finish := by rw [same]; exact stop
    refine ⟨?_,fun _ => ?_⟩
    · intro i x a cut
      rw [tag] at cut
      simp [Instruction.finish,Instruction.ask] at cut
    · change BankStageCertified (v := v) (bank := bank) (trimResult C m (N.decode (N.compile.state π tape j)))
      rw [same]
      exact BankStageCertified.complete A
  | split A bound =>
    have e := trimExecution C m A.allocation.awards
      (A.side,A.allocation.residue,A.scale,A.margin) π tape j
    have proof := repeatDrainMachine_path C population m A.allocation.residue_positive A.allocation.residue_sound π tape j
    dsimp only
    let N := trimMachine C m (trimInit C m A.openingData)
    let R := repeatDrainMachine n C m A.allocation.residue
    have same : N.compile.state π tape j = R.compile.state π tape j := e.1
    have tag : N.compile.command (N.compile.state π tape j) = R.compile.command (R.compile.state π tape j) :=
      (congrArg N.compile.command same).trans e.2.2
    have out : N.decode (N.compile.state π tape j) =
        (A.openingData,.inr (R.decode (R.compile.state π tape j))) :=
      (congrArg N.decode same).trans e.2.1
    refine ⟨fun i x a cut => proof.1 i x a (tag.symm.trans cut),fun done => ?_⟩
    change BankStageCertified (v := v) (bank := bank) (trimResult C m (N.decode (N.compile.state π tape j)))
    rw [out]
    exact trimResult_split C m A factorPos bound small _ (proof.2 (tag.symm.trans done))

end
end Cake.Cubic
