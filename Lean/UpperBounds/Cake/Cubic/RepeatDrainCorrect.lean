import Cake.Cubic.RepeatDrainMachine

/-! The verified repeated drain shrinks each active row geometrically.
All attempts are included in its expected cubic query bill. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open Cake.Cubic.TranscriptMachine Cake.Cubic.DrainTrialInput
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]

local instance repeatProofTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

def RepeatDrainPost (v : Fin n → Valuation) (bank : List (Cell n)) (stages : ℕ) (out : DrainOutput n) : Prop :=
  ∃ A : PartialBankAllocation v bank, out = (A.awards,A.residue) ∧
    ∀ i, total i A.residue ≤ DrainParameters.residueCap n ^ stages * total i bank

private def blankPartial {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) :
    PartialBankAllocation v bank :=
  ⟨BankEntry.emptyAwards n,bank,fun x => by simp [BankEntry.emptyAwards],
    fun _ _ => le_rfl,sound,pos⟩

theorem independentRun_committed (C : ℕ) {v : Fin n → Valuation} {bank : List (Cell n)}
    (population : 2 ≤ n) (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (stopped : (independentRun C bank).compile.stopped π tape j) :
    let M := independentRun C bank
    ∃ A : PartialBankAllocation v bank,
      repeatDrainCommit n C (M.decode (M.compile.state π tape j)) = (A.awards,A.residue) ∧
      ∀ i, total i A.residue ≤ DrainParameters.residueCap n * total i bank := by
  obtain ⟨A,eq,contraction⟩ := (independentRun_path C population positive sound π tape j).2 stopped
  refine ⟨A,?_,contraction⟩
  unfold repeatDrainCommit
  rw [eq]
  rfl

theorem repeatDrainMachine_path (C : ℕ) {v : Fin n → Valuation} (population : 2 ≤ n)
    (stages : ℕ) {bank : List (Cell n)} (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := repeatDrainMachine n C stages bank
    let h := R.compile.state π tape j
    (∀ i x a, R.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (R.compile.command h = Instruction.finish → RepeatDrainPost v bank stages (repeatDrainReadout n C stages (R.decode h))) := by
  induction stages generalizing bank π tape j with
  | zero =>
    let R := repeatDrainMachine n C 0 bank
    have finish : R.compile.stopped π tape 0 := rfl
    have freeze := R.compile.state_freeze π tape (Nat.zero_le j) finish
    constructor
    · intro i x a query
      change Instruction.finish = Instruction.ask _ at query
      simp [Instruction.finish,Instruction.ask] at query
    · intro _
      refine ⟨blankPartial positive sound, ?_,fun i => by simp [blankPartial]⟩
      change R.decode (R.compile.state π tape j) = _
      rw [freeze]
      rfl
  | succ stages ih =>
    let M := independentRun C bank
    let N := repeatDrainTail n C stages
    let move := repeatDrainHandoff n C stages
    let measured := measurable_repeatDrainHandoff n C stages
    let R := M.thenMachine N move measured
    dsimp only
    rw [repeatDrainMachine_succ]
    by_cases passes : ∃ k ≤ j, M.compile.stopped π tape k
    · obtain ⟨time,htime,stop⟩ := passes
      obtain ⟨k,hk,first⟩ := M.compile.some_first_stop π tape stop
      have initial := (M.compile.atFirstStop_iff π tape k).mp first
      let prior := M.compile.state π tape k
      let fresh := suffixTape k tape
      let policy := π.withPrefix prior
      let elapsed := j-k
      have timeEq : j = k+elapsed := by dsimp [elapsed]; omega
      obtain ⟨A,paid,small⟩ := independentRun_committed C population positive sound π tape k initial.1
      let S := repeatDrainMachine n C stages A.residue
      let render := repeatDrainRender (stages := stages) n C
      have same : N.withInitial (move (M.decode prior)) = S.carry (A.awards,S.initial) render := by
        rw [repeatDrainTail_at n C stages, paid]
      have past := M.thenMachine_before N move measured π tape k initial.2
      have here := M.thenMachine_after N move measured π prior (M.decode prior) initial.1 past.2 fresh elapsed
      have all := M.thenMachine_after_command N move measured π tape k first fresh elapsed
      have noChange : S.withInitial S.initial = S := by cases S; rfl
      have carried := S.carry_execution A.awards S.initial render policy fresh elapsed
      rw [noChange] at carried
      have timeState : R.compile.state π tape j = R.compile.continueFrom π prior fresh elapsed := by
        rw [timeEq, R.compile.state_add π tape k elapsed, past.1]
        rfl
      have command : R.compile.command (R.compile.state π tape j) =
          S.compile.command (S.compile.state policy fresh elapsed) := by
        rw [timeState]
        change R.compile.command (R.compile.continueFrom π prior fresh elapsed) =
          (N.withInitial (move (M.decode prior))).compile.command
            ((N.withInitial (move (M.decode prior))).compile.state policy fresh elapsed) at all
        rw [all, same, carried.1]
        change S.instruction ((S.carry (A.awards,S.initial) render).decode
          (S.compile.state policy fresh elapsed)).2 = _
        rw [carried.2]
        rfl
      have tail := ih A.residue_positive A.residue_sound policy fresh elapsed
      constructor
      · intro i x a query
        exact tail.1 i x a (command.symm.trans query)
      · intro done
        obtain ⟨B,out,shrink⟩ := tail.2 (command.symm.trans done)
        refine ⟨A.append B, ?_,?_⟩
        · have packet := here.2.2
          change rightState move (R.decode (R.compile.continueFrom π prior fresh elapsed)) =
            (N.withInitial (move (M.decode prior))).decode
              ((N.withInitial (move (M.decode prior))).compile.state policy fresh elapsed) at packet
          rw [same, carried.1, carried.2, ← timeState] at packet
          change (let components := rightState move (R.decode (R.compile.state π tape j))
                  let out := repeatDrainReadout n C stages components.2
                  ((fun i => components.1 i ++ out.1 i),out.2)) = _
          rw [packet]
          change (let out := repeatDrainReadout n C stages (S.decode (S.compile.state policy fresh elapsed))
                  ((fun i => A.awards i ++ out.1 i),out.2)) = _
          rw [out]
          rfl
        · intro i
          change total i B.residue ≤ _
          rw [pow_succ, mul_assoc]
          exact (shrink i).trans (mul_le_mul_of_nonneg_left (small i)
            (pow_nonneg (DrainParameters.residueCap_nonneg n) _))
    · have active (k : ℕ) (hk : k ≤ j) : ¬ M.compile.stopped π tape k := fun done => passes ⟨k,hk,done⟩
      have command := M.thenMachine_before_command N move measured π tape j active
      exact ⟨fun i x a cut => (independentRun_path C population positive sound π tape j).1 i x a
        (command.symm.trans cut),fun done => (active j le_rfl (command.symm.trans done)).elim⟩

theorem repeatDrainMachine_budget (C : ℕ) {v : Fin n → Valuation} (population : 2 ≤ n)
    (uniform : ∀ bank p (ready : IndependentReady v bank p), IndependentReady.Passes C p (ready.valid population))
    (stages : ℕ) {bank : List (Cell n)} (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (π : ReplyPolicy v) :
    let R := repeatDrainMachine n C stages bank
    (∀ᵐ tape ∂tapeLaw, ∃ j, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤
        ((stages * independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
  induction stages generalizing bank π with
  | zero =>
    refine ⟨Filter.Eventually.of_forall fun _ => ⟨0,rfl⟩,?_⟩
    simp [RandomProtocol.totalQueries, TranscriptMachine.compile, repeatDrainMachine,
      Instruction.finish, Instruction.queryCharge]
  | succ stages ih =>
    let M := independentRun C bank
    let N := repeatDrainTail n C stages
    let move := repeatDrainHandoff n C stages
    let measured := measurable_repeatDrainHandoff n C stages
    have first := independentRun_budget C population positive sound (uniform bank) π
    have localBudget (j : ℕ) (tape : RandomTape) (done : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let h := M.compile.state π tape j
        let R := N.withInitial (move (M.decode h))
        (∀ᵐ future ∂tapeLaw, ∃ k, R.compile.stopped (π.withPrefix h) future k) ∧
        (∫⁻ future, R.compile.totalQueries (π.withPrefix h) future ∂tapeLaw) ≤
          ((stages*independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
      let prior := M.compile.state π tape j
      obtain ⟨A,paid,_⟩ := independentRun_committed C population positive sound π tape j
        ((M.compile.atFirstStop_iff π tape j).mp done).1
      let S := repeatDrainMachine n C stages A.residue
      let render := repeatDrainRender (stages := stages) n C
      have same : N.withInitial (move (M.decode prior)) = S.carry (A.awards,S.initial) render := by
        rw [repeatDrainTail_at n C stages, paid]
      have limit := ih A.residue_positive A.residue_sound (π.withPrefix prior)
      have noChange : S.withInitial S.initial = S := by cases S; rfl
      have tags (future : RandomTape) (i : ℕ) :
          (S.carry (A.awards,S.initial) render).compile.command
            ((S.carry (A.awards,S.initial) render).compile.state (π.withPrefix prior) future i) =
          S.compile.command (S.compile.state (π.withPrefix prior) future i) := by
        have ex := S.carry_execution A.awards S.initial render (π.withPrefix prior) future i
        rw [noChange] at ex
        rw [ex.1]
        change S.instruction ((S.carry (A.awards,S.initial) render).decode
          (S.compile.state (π.withPrefix prior) future i)).2 = _
        rw [ex.2]
        rfl
      dsimp only
      rw [same]
      constructor
      · filter_upwards [limit.1] with future ⟨i,ret⟩
        exact ⟨i,(tags future i).trans ret⟩
      · refine (lintegral_congr (fun future => ?_)).le.trans limit.2
        unfold RandomProtocol.totalQueries
        congr 1 with i
        rw [tags future i]
    dsimp only
    rw [repeatDrainMachine_succ]
    refine ⟨M.thenMachine_almostSure N move measured π first.1 (fun j tape done => (localBudget j tape done).1),?_⟩
    refine (M.thenMachine_expected_le N move measured π first.1 (fun j tape done =>
      (localBudget j tape done).2)).trans ((add_le_add_left first.2 _).trans ?_)
    rw [← Nat.cast_add]
    exact_mod_cast (show independentCost C*n^3 + stages*independentCost C*n^3 ≤
      (stages+1)*independentCost C*n^3 by ring_nf; exact le_rfl)

end
end Cake.Cubic
