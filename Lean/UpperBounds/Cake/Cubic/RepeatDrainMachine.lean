import Cake.Cubic.IndependentDrainFamily
import Cake.Cubic.BankStageFrame

/-! A finite sequence of independent paid drains on the actual residual
banks. Each handoff appends newly earned awards and restarts the market
on the recorded remaining pieces. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open Cake.Cubic.TranscriptMachine Cake.Cubic.DrainTrialInput
open scoped Classical ENNReal
noncomputable section

variable (n C : ℕ)

local instance repeatedTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

abbrev BaseDrainResult (n : ℕ) := DrainOutput n

def RepeatDrainState : ℕ → Type
  | 0 => BaseDrainResult n
  | stages + 1 => DrainRunState n C ⊕ (BankAwards n × RepeatDrainState stages)

instance repeatDrainSpace : ∀ stages : ℕ, MeasurableSpace (RepeatDrainState n C stages)
  | 0 => inferInstanceAs (MeasurableSpace (BaseDrainResult n))
  | stages + 1 =>
    @Sum.instMeasurableSpace (DrainRunState n C) (BankAwards n × RepeatDrainState n C stages)
      inferInstance (@Prod.instMeasurableSpace (BankAwards n) (RepeatDrainState n C stages)
      inferInstance (repeatDrainSpace stages))

variable [NeZero n] [NeZero (DrainParameters.blockCount n)]

def repeatDrainInitial (stages : ℕ) (bank : List (Cell n)) : RepeatDrainState n C stages :=
  match stages with
  | 0 => (BankEntry.emptyAwards n,bank)
  | _+1 => .inl ((independentRun C bank).initial)

theorem measurable_repeatDrainInitial (stages : ℕ) :
    Measurable (repeatDrainInitial n C stages) := by
  cases stages
  · exact measurable_const.prodMk measurable_id
  · exact measurable_inl.comp (measurable_independentRunInitial C)

def repeatDrainCommit (s : DrainRunState n C) : DrainOutput n :=
  (independentResult C s.1 s.2).getD (BankEntry.emptyAwards n, s.1)

theorem measurable_repeatDrainCommit : Measurable (repeatDrainCommit n C) := by
  let P := DrainRunState n C
  let D := DrainOutput n
  let m := MeasurableEquiv.prodSumDistrib D D Unit
  have co : Measurable (fun q : D × (D ⊕ Unit) => q.2.elim id (fun _ => q.1)) := by
    convert (measurable_snd.sumElim measurable_fst).comp m.measurable using 1
    funext z
    rcases z with ⟨_,_ | _⟩ <;> rfl
  have fallback : Measurable (fun z : P => (BankEntry.emptyAwards n,z.1)) :=
    measurable_const.prodMk measurable_fst
  convert co.comp (fallback.prodMk (measurable_optionCoordinates.comp (measurable_independentJointResult C))) using 1
  funext z
  unfold repeatDrainCommit
  cases eq : independentResult C z.1 z.2 <;> simp [Function.comp_apply, eq, optionCoordinates]

def repeatDrainHandoff (stages : ℕ) (s : DrainRunState n C) : BankAwards n × RepeatDrainState n C stages :=
  let out := repeatDrainCommit n C s
  (out.1, repeatDrainInitial n C stages out.2)

theorem measurable_repeatDrainHandoff (stages : ℕ) :
    Measurable (repeatDrainHandoff n C stages) :=
  (measurable_fst.prodMk ((measurable_repeatDrainInitial n C stages).comp measurable_snd)).comp
    (measurable_repeatDrainCommit n C)

def repeatDrainReadout : (stages : ℕ) → RepeatDrainState n C stages → DrainOutput n
  | 0 => id
  | stages+1 => fun s =>
    let pair := s.elim (repeatDrainHandoff n C stages) id
    let rest := repeatDrainReadout stages pair.2
    (fun i => pair.1 i ++ rest.1 i, rest.2)

theorem measurable_repeatDrainReadout (stages : ℕ) : Measurable (repeatDrainReadout n C stages) := by
  induction stages with
  | zero => exact measurable_id
  | succ r ih =>
    let combine (x : BankAwards n × RepeatDrainState n C r) :=
      let rest := repeatDrainReadout n C r x.2
      ((fun i => x.1 i ++ rest.1 i),rest.2)
    have measured : Measurable combine :=
      (AgentChart.measurable_appendAwards.comp (measurable_fst.prodMk (ih.comp measurable_snd).fst)).prodMk
        (ih.comp measurable_snd).snd
    exact measured.comp ((measurable_repeatDrainHandoff n C r).sumElim measurable_id)

def repeatDrainRender (_ : BankAwards n × RepeatDrainState n C stages) : Allocation (Fin n) := fun _ => ∅

def repeatDrainMachine : (stages : ℕ) → (bank : List (Cell n)) →
    TranscriptMachine (Fin n) (RepeatDrainState n C stages)
  | 0, bank =>
    ⟨repeatDrainInitial n C 0 bank, fun _ => Instruction.finish, measurable_const, Prod.fst, measurable_fst, fun _ _ => ∅⟩
  | stages+1, bank =>
    let M := independentRun C bank
    let rest := repeatDrainMachine stages []
    let N := rest.carry (BankEntry.emptyAwards n, rest.initial) (repeatDrainRender n C)
    M.thenMachine N (repeatDrainHandoff n C stages) (measurable_repeatDrainHandoff n C stages)

theorem repeatDrainMachine_initial (stages : ℕ) (bank : List (Cell n)) :
    (repeatDrainMachine n C stages bank).initial = repeatDrainInitial n C stages bank := by
  cases stages <;> rfl

theorem repeatDrainMachine_changeInitial (stages : ℕ) (bank new : List (Cell n)) :
    (repeatDrainMachine n C stages bank).withInitial (repeatDrainInitial n C stages new) =
      repeatDrainMachine n C stages new := by
  cases stages <;> rfl

def repeatDrainTail (stages : ℕ) : TranscriptMachine (Fin n) (BankAwards n × RepeatDrainState n C stages) :=
  let rest := repeatDrainMachine n C stages []
  rest.carry (BankEntry.emptyAwards n,rest.initial) (repeatDrainRender n C)

theorem repeatDrainTail_at (stages : ℕ) (s : DrainRunState n C) :
    (repeatDrainTail n C stages).withInitial (repeatDrainHandoff n C stages s) =
      let out := repeatDrainCommit n C s
      let next := repeatDrainMachine n C stages out.2
      next.carry (out.1,next.initial) (repeatDrainRender n C) := by
  cases stages <;> rfl

theorem repeatDrainMachine_succ (stages : ℕ) (bank : List (Cell n)) :
    repeatDrainMachine n C (stages+1) bank =
      (independentRun C bank).thenMachine (repeatDrainTail n C stages)
        (repeatDrainHandoff n C stages) (measurable_repeatDrainHandoff n C stages) := rfl

end
end Cake.Cubic
