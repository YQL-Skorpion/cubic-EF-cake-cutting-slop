import Cake.Cubic.BankRecursionMachine
import Cake.Cubic.BankTasks
import Cake.Cubic.MachineComposeCost

/-! Exact correctness and the cubic bound for the recursive compiler,
given verified single-stage machines. The conditional cost is measured at
the actual first-stop history, with the full oracle policy carried over. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {stages : ∀ k, BankStage k} {n : ℕ}

def bankRecRight (stages : ∀ k, BankStage k) (n fuel : ℕ) :
    TranscriptMachine (Fin n) (BankAwards n × BankRecState stages n fuel) :=
  let rest := bankRecMachine stages n fuel (.inl (BankEntry.emptyAwards n))
  rest.carry (BankEntry.emptyAwards n, rest.initial) (bankRecRender stages n fuel)

theorem bankRecRight_at (fuel : ℕ) (earlier : BankEntry stages n) (child : BankEntry stages n)
    (same : (BankEntry.descend earlier).2 = child) :
    (bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel earlier) =
      let rest := bankRecMachine stages n fuel child
      rest.carry ((BankEntry.descend earlier).1, rest.initial) (bankRecRender stages n fuel) := by
  unfold bankRecRight bankRecHandoff
  rw [same]
  cases fuel <;> rfl

private theorem bankRec_succ (fuel : ℕ) (entry : BankEntry stages n) :
    bankRecMachine stages n (fuel+1) entry =
      (BankEntry.machine entry).thenMachine (bankRecRight stages n fuel)
        (bankRecHandoff stages n fuel) (measurable_bankRecHandoff stages n fuel) := rfl

namespace BankTask

variable (stages) (C : ℕ) (verified : ∀ k, (stages k).Correct (((C*k^3 : ℕ) : ℝ≥0∞)))
  {v : Fin n → Valuation}

private theorem halvedCost (k l : ℕ) (half : 2*l ≤ k) :
    (((2*C*l^3 : ℕ) : ℝ≥0∞)) ≤ ((C*k^3 : ℕ) : ℝ≥0∞) := by
  have cube : (2*l)^3 ≤ k^3 := Nat.pow_le_pow_left half 3
  have small : 2*l^3 ≤ (2*l)^3 := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  exact_mod_cast (show 2*C*l^3 ≤ C*k^3 by
    rw [Nat.mul_comm 2 C, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (small.trans cube))

include verified

theorem recursive_budget (fuel : ℕ) (task : BankTask n) (valid : task.Valid v)
    (room : task.population ≤ fuel+1) (π : ReplyPolicy v) :
    let R := bankRecMachine stages n fuel (task.entry stages)
    (∀ᵐ tape ∂tapeLaw, ∃ j, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤
        (((2*C*task.population^3 : ℕ) : ℝ≥0∞)) := by
  induction fuel generalizing task π with
  | zero =>
    have first := task.first_budget (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π
    refine ⟨first.1, first.2.trans ?_⟩
    exact_mod_cast (Nat.mul_le_mul_right (task.population^3) (show C ≤ 2*C by omega))
  | succ fuel ih =>
    let entry := task.entry stages
    let M := BankEntry.machine entry
    let N := bankRecRight stages n fuel
    let handoff := bankRecHandoff stages n fuel
    let measured := measurable_bankRecHandoff stages n fuel
    have first := task.first_budget (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π
    have tail (j : ℕ) (tape : RandomTape) (ready : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let prior := M.compile.state π tape j
        let next := N.withInitial (handoff (M.decode prior))
        (∀ᵐ fresh ∂tapeLaw, ∃ i, next.compile.stopped (π.withPrefix prior) fresh i) ∧
          (∫⁻ fresh, next.compile.totalQueries (π.withPrefix prior) fresh ∂tapeLaw) ≤
            ((C*task.population^3 : ℕ) : ℝ≥0∞) := by
      let prior := M.compile.state π tape j
      have stopped := (M.compile.atFirstStop_iff π tape j).mp ready |>.1
      obtain ⟨child, childGood, half, eq, _⟩ := task.first_drives_child _ verified valid π tape j stopped
      have depth : child.population ≤ fuel+1 := by omega
      have rest := ih child childGood depth (π.withPrefix prior)
      let R := bankRecMachine stages n fuel (child.entry stages)
      let carried := (BankEntry.descend (M.decode prior)).1
      have same := bankRecRight_at fuel (M.decode prior) (child.entry stages) eq
      have reads (fresh : RandomTape) (j : ℕ) := R.carry_execution carried R.initial
        (bankRecRender stages n fuel) (π.withPrefix prior) fresh j
      have inst : R.withInitial R.initial = R := by cases R; rfl
      have tags (fresh : RandomTape) (j : ℕ) :
          ((N.withInitial (handoff (M.decode prior))).compile.command
            ((N.withInitial (handoff (M.decode prior))).compile.state (π.withPrefix prior) fresh j)) =
            R.compile.command (R.compile.state (π.withPrefix prior) fresh j) := by
        change (((bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel (M.decode prior))).compile.command _) = _
        rw [same]
        dsimp only
        have agrees := reads fresh j
        rw [inst] at agrees
        rw [agrees.1]
        change R.instruction ((R.carry (carried,R.initial) (bankRecRender stages n fuel)).decode
          (R.compile.state (π.withPrefix prior) fresh j)).2 = _
        rw [agrees.2]
        rfl
      constructor
      · filter_upwards [rest.1] with fresh ⟨i,done⟩
        exact ⟨i,(tags fresh i).trans done⟩
      · have cost (fresh : RandomTape) :
            (N.withInitial (handoff (M.decode prior))).compile.totalQueries (π.withPrefix prior) fresh =
              R.compile.totalQueries (π.withPrefix prior) fresh := by
          unfold RandomProtocol.totalQueries
          congr 1 with i
          rw [tags]
        refine (lintegral_congr cost).le.trans ?_
        exact rest.2.trans (halvedCost C _ _ half)
    dsimp only
    rw [bankRec_succ]
    refine ⟨M.thenMachine_almostSure N handoff measured π first.1 (fun j tape ready => (tail j tape ready).1), ?_⟩
    apply (M.thenMachine_expected_le N handoff measured π first.1 (fun j tape ready => (tail j tape ready).2)).trans
    apply (add_le_add_left first.2 _).trans
    rw [← Nat.cast_add]
    exact_mod_cast (show C*task.population^3 + C*task.population^3 ≤ 2*C*task.population^3 by ring_nf; rfl)

theorem recursive_path (fuel : ℕ) (task : BankTask n) (valid : task.Valid v)
    (room : task.population ≤ fuel+1) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := bankRecMachine stages n fuel (task.entry stages)
    let h := R.compile.state π tape j
    (∀ i x a, R.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (R.compile.command h = Instruction.finish → task.Output v (bankRecReadout stages n fuel (R.decode h))) := by
  induction fuel generalizing task π tape j with
  | zero =>
    exact ⟨task.first_feasible (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π tape j,
      task.first_small_output (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π room tape j⟩
  | succ fuel ih =>
    let entry := task.entry stages
    let M := BankEntry.machine entry
    let N := bankRecRight stages n fuel
    let handoff := bankRecHandoff stages n fuel
    let measured := measurable_bankRecHandoff stages n fuel
    let R := M.thenMachine N handoff measured
    change (∀ i x a, R.compile.command (R.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) →
          a.val ≤ (v i).mass x.val 1) ∧
      (R.compile.command (R.compile.state π tape j) = Instruction.finish →
        task.Output v (bankRecReadout stages n (fuel+1) (R.decode (R.compile.state π tape j))))
    by_cases entered : ∃ k ≤ j, M.compile.stopped π tape k
    · obtain ⟨time,htime,halt⟩ := entered
      obtain ⟨k,hm,first⟩ := M.compile.some_first_stop π tape halt
      have hk : k ≤ j := hm.trans htime
      have early := (M.compile.atFirstStop_iff π tape k).mp first
      obtain ⟨child, childGood, half, eq, combines⟩ := task.first_drives_child
        (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π tape k early.1
      have depth : child.population ≤ fuel+1 := by omega
      let prior := M.compile.state π tape k
      let localPolicy := π.withPrefix prior
      let fresh := suffixTape k tape
      let l := j-k
      have timeEq : j = k+l := by dsimp [l]; omega
      let r := bankRecMachine stages n fuel (child.entry stages)
      let p := (BankEntry.descend (M.decode prior)).1
      have same := bankRecRight_at fuel (M.decode prior) (child.entry stages) eq
      have carried := r.carry_execution p r.initial (bankRecRender stages n fuel) localPolicy fresh l
      have ident : r.withInitial r.initial = r := by cases r; rfl
      rw [ident] at carried
      have before := M.thenMachine_before N handoff measured π tape k early.2
      have after := M.thenMachine_after N handoff measured π prior (M.decode prior) early.1 before.2 fresh l
      have stage : R.compile.state π tape j = R.compile.continueFrom π prior fresh l := by
        rw [timeEq, R.compile.state_add π tape k l, before.1]
        rfl
      have result :
          TranscriptMachine.rightState handoff (R.decode (R.compile.state π tape j)) =
            (p,r.decode (r.compile.state localPolicy fresh l)) := by
        rw [stage]
        have tail := after.2.2
        change TranscriptMachine.rightState handoff (R.decode (R.compile.continueFrom π prior fresh l)) =
          ((bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel (M.decode prior))).decode
            (((bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel (M.decode prior))).compile.state
              localPolicy fresh l) at tail
        rw [same] at tail
        rw [tail, carried.1, carried.2]
      have tag : R.compile.command (R.compile.state π tape j) =
          r.compile.command (r.compile.state localPolicy fresh l) := by
        rw [stage]
        have command := M.thenMachine_after_command N handoff measured π tape k first fresh l
        change _ = ((bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel
          (M.decode prior))).compile.command
          (((bankRecRight stages n fuel).withInitial (bankRecHandoff stages n fuel
            (M.decode prior))).compile.state localPolicy fresh l) at command
        rw [same] at command
        rw [command, carried.1]
        change r.instruction ((r.carry (p,r.initial) (bankRecRender stages n fuel)).decode
          (r.compile.state localPolicy fresh l)).2 = _
        rw [carried.2]
        rfl
      have smaller := ih child childGood depth localPolicy fresh l
      constructor
      · intro i x a ask
        exact smaller.1 i x a (tag.symm.trans ask)
      · intro stop
        have out := smaller.2 (tag.symm.trans stop)
        have contents : bankRecReadout stages n (fuel+1) (R.decode (R.compile.state π tape j)) =
            fun i => p i ++ bankRecReadout stages n fuel (r.decode (r.compile.state localPolicy fresh l)) i := by
          change (fun i => (TranscriptMachine.rightState handoff (R.decode (R.compile.state π tape j))).1 i ++
            bankRecReadout stages n fuel (TranscriptMachine.rightState handoff
              (R.decode (R.compile.state π tape j))).2 i) = _
          rw [result]
        rw [contents]
        exact combines _ out
    · have pending (k : ℕ) (h : k ≤ j) : ¬M.compile.stopped π tape k := fun done => entered ⟨k,h,done⟩
      rw [M.thenMachine_before_command N handoff measured π tape j pending]
      exact ⟨task.first_feasible (fun k => ((C*k^3 : ℕ) : ℝ≥0∞)) verified valid π tape j,
        fun stop => (pending j le_rfl stop).elim⟩

end BankTask
end
end Cake.Cubic
