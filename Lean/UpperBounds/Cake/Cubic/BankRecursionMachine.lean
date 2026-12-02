import Cake.Cubic.BankStageFrame
import Cake.Cubic.MachineEmbed

/-! Compose a bounded number of participant-reducing stages on one
transcript. A finished stage supplies its awards and changes the active
roster while free arithmetic dispatches to the continuation. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set Finset
open scoped Classical
noncomputable section

variable (stages : ∀ k, BankStage k) (n : ℕ)

def BankRecState : ℕ → Type
  | 0 => BankEntry stages n
  | fuel + 1 => BankEntry stages n ⊕ (BankAwards n × BankRecState fuel)

instance bankRecStateMeasurable : ∀ fuel : ℕ, MeasurableSpace (BankRecState stages n fuel)
  | 0 => inferInstanceAs (MeasurableSpace (BankEntry stages n))
  | fuel + 1 =>
    @Sum.instMeasurableSpace (BankEntry stages n) (BankAwards n × BankRecState stages n fuel)
      inferInstance (@Prod.instMeasurableSpace (BankAwards n) (BankRecState stages n fuel)
      inferInstance (bankRecStateMeasurable fuel))

def bankRecInitial (fuel : ℕ) (entry : BankEntry stages n) : BankRecState stages n fuel :=
  match fuel with
  | 0 => entry
  | _ + 1 => .inl entry

theorem measurable_bankRecInitial (fuel : ℕ) :
    Measurable (bankRecInitial stages n fuel) := by
  cases fuel
  · exact measurable_id
  · exact measurable_inl

def bankRecHandoff (fuel : ℕ) (entry : BankEntry stages n) : BankAwards n × BankRecState stages n fuel :=
  ((BankEntry.descend entry).1, bankRecInitial stages n fuel (BankEntry.descend entry).2)

theorem measurable_bankRecHandoff (fuel : ℕ) :
    Measurable (bankRecHandoff stages n fuel) :=
  (measurable_fst.prodMk ((measurable_bankRecInitial stages n fuel).comp measurable_snd)).comp
    BankEntry.measurable_descend

def bankRecReadout : ∀ fuel : ℕ, BankRecState stages n fuel → BankAwards n
  | 0 => BankEntry.awards
  | fuel + 1 => fun state =>
    let combined := state.elim (bankRecHandoff stages n fuel) id
    fun i => combined.1 i ++ bankRecReadout fuel combined.2 i

def bankRecRender (fuel : ℕ) (p : BankAwards n × BankRecState stages n fuel) : Allocation (Fin n) :=
  renderLedger fun i => p.1 i ++ bankRecReadout stages n fuel p.2 i

/-- The zero-time handoff initializes the child roster and caches the
previous awards. The first phase does not query any archived labels. -/
def bankRecMachine : ∀ (fuel : ℕ) (entry : BankEntry stages n),
    TranscriptMachine (Fin n) (BankRecState stages n fuel)
  | 0, entry => BankEntry.machine entry
  | fuel + 1, entry =>
    let earlier := BankEntry.machine entry
    let rest := bankRecMachine fuel (Sum.inl (BankEntry.emptyAwards n))
    let later := rest.carry (BankEntry.emptyAwards n, rest.initial) (bankRecRender stages n fuel)
    earlier.thenMachine later (bankRecHandoff stages n fuel) (measurable_bankRecHandoff stages n fuel)

theorem bankRecMachine_initial (fuel : ℕ) (entry : BankEntry stages n) :
    (bankRecMachine stages n fuel entry).initial = bankRecInitial stages n fuel entry := by
  cases fuel <;> rfl

theorem bankRecMachine_allocation (fuel : ℕ) (entry : BankEntry stages n)
    (s : BankRecState stages n fuel) :
    (bankRecMachine stages n fuel entry).allocation s = renderLedger (bankRecReadout stages n fuel s) := by
  cases fuel
  · rfl
  · rcases s with left | right <;> rfl

theorem bankRecMachine_changeInitial (fuel : ℕ) (a b : BankEntry stages n) :
    (bankRecMachine stages n fuel a).withInitial (bankRecInitial stages n fuel b) =
      bankRecMachine stages n fuel b := by
  cases fuel <;> rfl

end
end Cake.Cubic
