import Cake.Cubic.MeasuredMachineRetry
import Cake.Cubic.RetryMachinePadding
import Cake.Cubic.RetryMachineBound
import Cake.Cubic.DrainVariableRetry

/-! Bounded measured trial whose final readout is an optional certificate.
The readout used for acceptance is also the data carried to the next phase. -/

namespace Cake.Cubic.TranscriptMachine

open NearCubic MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {I P S X : Type*} [MeasurableSpace I] [MeasurableSpace P]
  [MeasurableSpace S] [MeasurableSpace X]

structure ReadoutTrial where
  controller : Family I P S
  readout : P × S → Option X
  measurable_readout : Measurable readout
  stepsPred : ℕ

namespace ReadoutTrial

variable (A : ReadoutTrial (I := I) (P := P) (S := S) (X := X))

def good : Set (P × S) := {s | (A.readout s).isSome = true}

theorem measurableSet_good : MeasurableSet A.good :=
  (measurable_option_isSome.comp A.measurable_readout) (measurableSet_singleton true)

def retryFamily : Family I P (CappedTrial.RetryState S) :=
  A.controller.retryFamily A.good A.measurableSet_good A.stepsPred (fun _ => ∅)

def trial (p : P) : CappedTrial I S :=
  A.controller.trial A.good A.measurableSet_good A.stepsPred p

theorem specialize_retryFamily (p : P) :
    A.retryFamily.specialize p = (A.trial p).retry (fun _ => ∅) :=
  Family.specialize_retryFamily ..

def extract (default : X) (z : P × CappedTrial.RetryState S) : X :=
  z.2.elim (fun _ => default) (fun s => (A.readout (z.1,s)).getD default)

theorem measurable_extract (default : X) : Measurable (A.extract default) := by
  let E := MeasurableEquiv.prodSumDistrib P (ℕ × S) S
  convert ((measurable_const (a := default)).sumElim
    ((measurable_option_getD default).comp A.measurable_readout)).comp E.measurable using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

variable {v : I → Valuation} {p : P}

theorem rejects_eq (policy : ReplyPolicy v)
    (finish : ∀ tape, (A.controller.specialize p).compile.stopped policy tape (A.stepsPred+1)) :
    (A.trial p).rejects policy =
      {tape | let M := A.controller.specialize p
              A.readout (p,M.decode (M.compile.state policy tape (A.stepsPred+1))) = none} := by
  ext tape
  unfold CappedTrial.rejects
  rw [Set.mem_preimage, CappedTrial.trialState_matches]
  let T := A.trial p
  let M := A.controller.specialize p
  let s := M.decode (M.compile.state policy tape (A.stepsPred+1))
  change s ∉ T.accepted ↔ A.readout (p,s) = none
  have done : s ∈ T.machine.finished := finish tape
  rw [CappedTrial.accepted,Set.mem_inter_iff,and_iff_right done]
  change ¬(A.readout (p,s)).isSome = true ↔ _
  cases A.readout (p,s) <;> simp

theorem budget (π : ReplyPolicy v)
    (finish : ∀ (policy : ReplyPolicy v) tape,
      (A.controller.specialize p).compile.stopped policy tape (A.stepsPred+1))
    (failure : ∀ policy : ReplyPolicy v,
      tapeLaw {tape | let M := A.controller.specialize p
        A.readout (p,M.decode (M.compile.state policy tape (A.stepsPred+1))) = none} ≤ 2⁻¹) :
    let R := A.retryFamily.specialize p
    (∀ᵐ tape ∂tapeLaw, ∃ j, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤ (2*(A.stepsPred+1) : ℕ) := by
  dsimp only
  rw [A.specialize_retryFamily]
  have reject (policy : ReplyPolicy v) : tapeLaw ((A.trial p).rejects policy) ≤ 2⁻¹ := by
    rw [A.rejects_eq policy (finish policy)]
    exact failure policy
  have bounds := (A.trial p).retry_budget (fun _ => ∅) π (failure := 2⁻¹) (by norm_num) reject
  refine ⟨bounds.1,bounds.2.trans ?_⟩
  have inverse : (1-(2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by norm_num
  rw [inverse]
  change ((A.stepsPred+1 : ℕ) : ℝ≥0∞)*2 ≤ _
  simp [mul_comm]

theorem path [MeasurableSingletonClass I] [Fintype I] (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (default : X) (cert : X → Prop)
    (feasible : ∀ (policy : ReplyPolicy v) t k i x a,
      let M := A.controller.specialize p
      M.compile.command (M.compile.state policy t k) = Instruction.ask (.inr (i,x,a)) →
        a.val ≤ (v i).mass x.val 1)
    (valid : ∀ (policy : ReplyPolicy v) t k y,
      let M := A.controller.specialize p
      let h := M.compile.state policy t k
      M.compile.command h = Instruction.finish → A.readout (p,M.decode h) = some y → cert y) :
    let R := A.retryFamily.specialize p
    let h := R.compile.state π tape j
    (∀ i x a, R.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
      (R.compile.command h = Instruction.finish → cert (A.extract default (p,R.decode h))) := by
  dsimp only
  rw [A.specialize_retryFamily]
  let T := A.trial p
  let R := T.retry (fun _ => ∅)
  let h := R.compile.state π tape j
  have past := R.compile.state_legalTrace π tape j
  constructor
  · intro i x a query
    apply T.retry_cuts_feasible _ ?_ past query
    intro state reachable id x a cmd
    obtain ⟨localHistory,legal,same⟩ := T.machine.reachable_hasTrace reachable
    obtain ⟨policy,fresh,tapeEq⟩ := T.machine.compile.legalTrace_executable legal
    apply feasible policy fresh localHistory.1 id x a
    change T.machine.instruction (T.machine.decode (T.machine.compile.state policy fresh localHistory.1)) = _
    rwa [tapeEq,same]
  · intro stop
    obtain ⟨s,decoded,reachable,accepted⟩ := T.retry_accepts _ past stop
    obtain ⟨done,existsRead⟩ := accepted
    obtain ⟨localHistory,legal,same⟩ := T.machine.reachable_hasTrace reachable
    obtain ⟨policy,fresh,tapeEq⟩ := T.machine.compile.legalTrace_executable legal
    change (A.readout (p,s)).isSome = true at existsRead
    cases some : A.readout (p,s) with
    | none => simp [some] at existsRead
    | some y =>
      have out : A.extract default (p,R.decode h) = y := by
        rw [decoded]
        change (A.readout (p,s)).getD default = y
        rw [some]
        rfl
      have physical : cert y := by
        apply valid policy fresh localHistory.1 y
        · change T.machine.instruction (T.machine.decode (T.machine.compile.state policy fresh localHistory.1)) = _
          rw [tapeEq,same]
          exact done
        · change A.readout (p,T.machine.decode (T.machine.compile.state policy fresh localHistory.1)) = _
          rwa [tapeEq,same]
      exact out.symm ▸ physical

end ReadoutTrial
end
end Cake.Cubic.TranscriptMachine
