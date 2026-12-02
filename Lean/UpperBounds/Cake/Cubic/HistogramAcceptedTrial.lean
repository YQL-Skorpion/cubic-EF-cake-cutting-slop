import Cake.Cubic.HistogramProcedure
import Cake.Cubic.ReadoutRetry
import Cake.Cubic.FamilyMeasuredHandoff

/-! Retry the bounded compact trial, then use its accepted certified
readout to start the potentially unbounded repair stage. -/

namespace Cake.Cubic.HistogramProcedure

open NearCubic NearCubic.Physical MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q : ℕ} {S X T : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace T]

local instance trialNames : MeasurableSpace (Finset (Fin n)) := ⊤

variable (A : ReadoutTrial (I := Fin n) (P := Histogram n q) (S := S) (X := X))
  (G : Family (Fin n) X T) (default : X)

def acceptedTrialStart (z : Histogram n q × CappedTrial.RetryState S) : X × T :=
  let p := A.extract default z
  (p,G.start p)

theorem measurable_acceptedTrialStart : Measurable (acceptedTrialStart A G default) :=
  (A.measurable_extract default).prodMk (G.startMeasurable.comp (A.measurable_extract default))

variable (read : X × T → OpeningData n) (measured : Measurable read)

def withAcceptedTrial : HistogramProcedure n q where
  State := CappedTrial.RetryState S ⊕ (X × T)
  measured := inferInstance
  controller := A.retryFamily.thenWithParams G (A.extract default) (A.measurable_extract default)
  output z := read (z.2.elim (fun s => acceptedTrialStart A G default (z.1,s)) id)
  outputMeasured := by
    let E := MeasurableEquiv.prodSumDistrib (Histogram n q) (CappedTrial.RetryState S) (X × T)
    apply measured.comp
    convert ((measurable_acceptedTrialStart A G default).sumElim measurable_snd).comp E.measurable using 1
    funext z
    rcases z with ⟨_,_ | _⟩ <;> rfl

variable {ref : Fin n} {factor : ℝ} {cost : ℝ≥0∞} {on : Histogram n q → Prop}

/-- Soundness and the failure bound of one finite trial, as well as the
certificate carried past its first accepted run. -/
structure RetryInput (valid : (Fin n → Valuation) → List (Cell n) → Histogram n q → X → Prop) : Prop where
  stops : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ (π : ReplyPolicy v) tape,
      (A.controller.specialize H).compile.stopped π tape (A.stepsPred+1)
  failure : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ (π : ReplyPolicy v),
      tapeLaw {tape | let M := A.controller.specialize H
        A.readout (H,M.decode (M.compile.state π tape (A.stepsPred+1))) = none} ≤ 2⁻¹
  feasible : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ (π : ReplyPolicy v) tape j i x a, let M := A.controller.specialize H
      M.compile.command (M.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1
  output : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ (π : ReplyPolicy v) tape j x, let M := A.controller.specialize H
      let h := M.compile.state π tape j
      M.compile.command h = Instruction.finish → A.readout (H,M.decode h) = some x → valid v bank H x

structure AcceptedContinuation (valid : (Fin n → Valuation) → List (Cell n) → Histogram n q → X → Prop) : Prop where
  budget : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ x, valid v bank H x → ∀ (π : ReplyPolicy v),
      let M := G.machine x
      (∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j) ∧
        (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ cost
  path : ∀ v bank, PositiveBank v bank → ∀ H : Histogram n q, HistogramSpec v ref bank H → on H →
    ∀ x, valid v bank H x → ∀ (π : ReplyPolicy v) tape j,
      let M := G.machine x
      let h := M.compile.state π tape j
      (∀ i a z, M.compile.command h = Instruction.ask (.inr (i,a,z)) → z.val ≤ (v i).mass a.val 1) ∧
        (M.compile.command h = Instruction.finish →
          OpeningCertified factor (v := v) (bank := bank) (read (M.decode h)))

theorem withAcceptedTrial_correct
    {valid : (Fin n → Valuation) → List (Cell n) → Histogram n q → X → Prop}
    (checked : RetryInput A (ref := ref) (on := on) valid)
    (tail : AcceptedContinuation G read (ref := ref) (on := on) (factor := factor) (cost := cost) valid) :
    (withAcceptedTrial A G default read measured).LocalCorrect ref factor ((2*(A.stepsPred+1) : ℕ)+cost) on := by
  have body (H : Histogram n q) :
      (withAcceptedTrial A G default read measured).controller.specialize H =
        (A.retryFamily.specialize H).thenMachine
          (G.machine (A.extract default (H,A.retryFamily.start H)))
          (fun s => acceptedTrialStart A G default (H,s))
          ((measurable_acceptedTrialStart A G default).comp ((measurable_const (a := H)).prodMk measurable_id)) :=
    Family.specialize_thenWithParams A.retryFamily G (A.extract default) (A.measurable_extract default) H
  have accepted (v : Fin n → Valuation) (bank : List (Cell n)) (positive : PositiveBank v bank)
      (H : Histogram n q) (hist : HistogramSpec v ref bank H) (yes : on H)
      (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :=
    A.path (p := H) π tape j default (valid v bank H)
      (checked.feasible v bank positive H hist yes) (checked.output v bank positive H hist yes)
  constructor
  · intro v bank positive H hist yes π
    dsimp only
    rw [body H]
    let M := A.retryFamily.specialize H
    let N := G.machine (A.extract default (H,A.retryFamily.start H))
    let move := fun s => acceptedTrialStart A G default (H,s)
    let mm := (measurable_acceptedTrialStart A G default).comp ((measurable_const (a := H)).prodMk measurable_id)
    have first := A.budget (p := H) π (checked.stops v bank positive H hist yes)
      (checked.failure v bank positive H hist yes)
    have next (j : ℕ) (tape : RandomTape) (ready : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let h := M.compile.state π tape j
        let K := N.withInitial (move (M.decode h))
        (∀ᵐ fresh ∂tapeLaw, ∃ l, K.compile.stopped (π.withPrefix h) fresh l) ∧
          (∫⁻ fresh, K.compile.totalQueries (π.withPrefix h) fresh ∂tapeLaw) ≤ cost := by
      let h := M.compile.state π tape j
      have done := ((M.compile.atFirstStop_iff π tape j).mp ready).1
      have legal := (accepted v bank positive H hist yes π tape j).2 done
      exact tail.budget v bank positive H hist yes _ legal (π.withPrefix h)
    refine ⟨M.thenMachine_almostSure N move mm π first.1 (fun j t e => (next j t e).1),?_⟩
    exact (M.thenMachine_expected_le N move mm π first.1 (fun j t e => (next j t e).2)).trans
      (add_le_add_left first.2 _)
  · intro v bank positive H hist yes π tape j
    dsimp only
    rw [body H]
    let M := A.retryFamily.specialize H
    let N := G.machine (A.extract default (H,A.retryFamily.start H))
    let move := fun s => acceptedTrialStart A G default (H,s)
    let mm := (measurable_acceptedTrialStart A G default).comp ((measurable_const (a := H)).prodMk measurable_id)
    let R := M.thenMachine N move mm
    by_cases done : ∃ k ≤ j, M.compile.stopped π tape k
    · obtain ⟨k,hk,stop⟩ := done
      obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape stop
      have ready := (M.compile.atFirstStop_iff π tape l).mp first
      let h := M.compile.state π tape l
      let more := suffixTape l tape
      let steps := j-l
      let policy := π.withPrefix h
      let x := A.extract default (H,M.decode h)
      have time : j = l+steps := by dsimp [steps]; omega
      have previous := M.thenMachine_before N move mm π tape l ready.2
      have next := M.thenMachine_after N move mm π h (M.decode h) ready.1 previous.2 more steps
      have state : R.compile.state π tape j = R.compile.continueFrom π h more steps := by
        rw [time, R.compile.state_add π tape l steps, previous.1]
        rfl
      have tag : R.compile.command (R.compile.state π tape j) =
          (G.machine x).compile.command ((G.machine x).compile.state policy more steps) := by
        rw [state]
        exact M.thenMachine_after_command N move mm π tape l first more steps
      have conclusion := tail.path v bank positive H hist yes x
        ((accepted v bank positive H hist yes π tape l).2 ready.1) policy more steps
      refine ⟨fun i a z cut => conclusion.1 i a z (tag.symm.trans cut),fun stop => ?_⟩
      have out : rightState move (R.decode (R.compile.state π tape j)) =
          (G.machine x).decode ((G.machine x).compile.state policy more steps) := by
        rw [state]
        exact next.2.2
      change OpeningCertified factor (v := v) (bank := bank) (read (rightState move (R.decode (R.compile.state π tape j))))
      rw [out]
      exact conclusion.2 (tag.symm.trans stop)
    · have pending (k : ℕ) (hk : k ≤ j) : ¬ M.compile.stopped π tape k := fun ret => done ⟨k,hk,ret⟩
      have same := M.thenMachine_before_command N move mm π tape j pending
      exact ⟨fun i x a query => (accepted v bank positive H hist yes π tape j).1 i x a (same.symm.trans query),
        fun ret => (pending j le_rfl (same.symm.trans ret)).elim⟩

end
end Cake.Cubic.HistogramProcedure
