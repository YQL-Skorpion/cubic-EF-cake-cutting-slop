import Cake.Cubic.BankStage
import Cake.Cubic.MachineComposeExecution
import Batteries.Tactic.OpenPrivate

/-! A stage on a selected roster of original agents. Reading and lifting
awards changes no oracle instruction apart from its agent name. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Finset Set
open scoped Classical
noncomputable section

open private measurable_sigmaInclusion measurable_from_sigma measurable_from_sigma_prod
  from Cake.Cubic.ChartMeasurable

variable (stages : ∀ k, BankStage k) (n : ℕ)

abbrev Roster (k n : ℕ) := Fin k ↪ Fin n

instance rosterMeasurableSpace (k n : ℕ) : MeasurableSpace (Roster k n) := ⊤

theorem measurable_rosterApply {k n : ℕ} (name : Roster k n) :
    Measurable (name : Fin k → Fin n) := measurable_of_finite _

abbrev StageFrame := Σ k, Roster k n × (stages k).State

/-- An entry may already consist of a finished allocation. This is used
when the split stage consumes the whole bank. -/
abbrev BankEntry := BankAwards n ⊕ StageFrame stages n

namespace BankEntry

variable {stages n}

local instance frameNamesMeasurable (k : ℕ) : MeasurableSpace (Finset (Fin k)) := ⊤

def emptyAwards (n : ℕ) : BankAwards n := fun _ => []

def enter {k : ℕ} (name : Roster k n) (bank : List (Cell k)) : BankEntry stages n :=
  .inr ⟨k, name, (stages k).enter bank⟩

theorem measurable_enter {k : ℕ} (name : Roster k n) :
    Measurable (enter (stages := stages) name) :=
  measurable_inr.comp ((measurable_sigmaInclusion k).comp
    (measurable_const.prodMk (stages k).measuredEnter))

def instruction : BankEntry stages n → Instruction (Fin n) :=
  Sum.elim (fun _ => .finish) (fun f => ((stages f.1).machine.instruction f.2.2).rename f.2.1)

theorem measurable_instruction : Measurable (instruction (stages := stages) (n := n)) := by
  apply measurable_const.sumElim
  apply measurable_from_sigma
  intro k
  apply measurable_from_prod_countable_right
  intro name
  exact (Instruction.measurable_rename (measurable_rosterApply name)).comp
    (stages k).machine.instructionMeasurable

def receive (p : BankEntry stages n × TranscriptEvent) : BankEntry stages n :=
  p.1.elim Sum.inl fun f => .inr ⟨f.1, f.2.1, (stages f.1).machine.receive (f.2.2,p.2)⟩

theorem measurable_receive : Measurable (receive (stages := stages) (n := n)) := by
  let rearrange := MeasurableEquiv.sumProdDistrib (BankAwards n) (StageFrame stages n) TranscriptEvent
  have done : Measurable (fun p : BankAwards n × TranscriptEvent => (Sum.inl p.1 : BankEntry stages n)) :=
    measurable_inl.comp measurable_fst
  have active : Measurable (fun p : StageFrame stages n × TranscriptEvent =>
      (Sum.inr ⟨p.1.1, p.1.2.1, (stages p.1.1).machine.receive (p.1.2.2,p.2)⟩ : BankEntry stages n)) := by
    apply measurable_from_sigma_prod
    intro k
    exact (measurable_inr.comp (measurable_sigmaInclusion k)).comp (measurable_fst.fst.prodMk
      ((stages k).machine.receiveMeasurable.comp (measurable_fst.snd.prodMk measurable_snd)))
  convert (done.sumElim active).comp rearrange.measurable using 1
  funext z
  rcases z with ⟨_ | _, _⟩ <;> rfl

def awards : BankEntry stages n → BankAwards n :=
  Sum.elim id (fun f => AgentChart.liftAward f.2.1 ((stages f.1).result f.2.2).1)

theorem measurable_awards : Measurable (awards (stages := stages) (n := n)) := by
  apply measurable_id.sumElim
  apply measurable_from_sigma
  intro k
  apply measurable_from_prod_countable_right
  intro name
  exact (AgentChart.measurable_liftAward name).comp (measurable_fst.comp (stages k).measuredResult)

def machine (initial : BankEntry stages n) : TranscriptMachine (Fin n) (BankEntry stages n) where
  initial := initial
  instruction := instruction
  instructionMeasurable := measurable_instruction
  receive := receive
  receiveMeasurable := measurable_receive
  allocation state := renderLedger (awards state)

def descend : BankEntry stages n → BankAwards n × BankEntry stages n
  | .inl a => (emptyAwards n, .inl a)
  | .inr ⟨k, name, state⟩ =>
    let res := (stages k).result state
    let placed := AgentChart.liftAward name res.1
    res.2.elim (emptyAwards n, .inl placed)
      (fun next => (placed, enter ((smallerNames next.1).trans name)
        (AgentChart.restrict (smallerNames next.1) next.2)))

theorem measurable_descend : Measurable (descend (stages := stages) (n := n)) := by
  apply (measurable_const.prodMk measurable_inl).sumElim
  apply measurable_from_sigma
  intro k
  apply measurable_from_prod_countable_right
  intro name
  let A := BankAwards k
  let B := BankSplitData k
  let E := BankAwards n × BankEntry stages n
  have base : Measurable (fun a : A => (emptyAwards n, Sum.inl (AgentChart.liftAward name a)) : A → E) :=
    measurable_const.prodMk (measurable_inl.comp (AgentChart.measurable_liftAward name))
  have child : Measurable (fun z : B => enter (stages := stages) ((smallerNames z.1).trans name)
      (AgentChart.restrict (smallerNames z.1) z.2)) := by
    apply measurable_from_prod_countable_right
    intro side
    exact (measurable_enter ((smallerNames side).trans name)).comp (AgentChart.measurable_restrict (smallerNames side))
  have next : Measurable (fun z : A × B => (AgentChart.liftAward name z.1,
      enter (stages := stages) ((smallerNames z.2.1).trans name)
        (AgentChart.restrict (smallerNames z.2.1) z.2.2)) : A × B → E) :=
    ((AgentChart.measurable_liftAward name).comp measurable_fst).prodMk (child.comp measurable_snd)
  let e := MeasurableEquiv.prodSumDistrib A B Unit
  have none : Measurable (fun z : A × Unit => (emptyAwards n, Sum.inl (AgentChart.liftAward name z.1)) : A × Unit → E) :=
    base.comp measurable_fst
  have lift := ((next.sumElim none).comp e.measurable).comp
    (measurable_fst.prodMk (measurable_optionCoordinates.comp measurable_snd))
  have eq : (fun z : BankStageResult k =>
      z.2.elim (emptyAwards n, Sum.inl (AgentChart.liftAward name z.1))
        (fun p => (AgentChart.liftAward name z.1,
          enter (stages := stages) ((smallerNames p.1).trans name)
            (AgentChart.restrict (smallerNames p.1) p.2)))) =
      ((Sum.elim (fun z : A × B => (AgentChart.liftAward name z.1,
        enter (stages := stages) ((smallerNames z.2.1).trans name)
          (AgentChart.restrict (smallerNames z.2.1) z.2.2)))
        (fun z : A × Unit => (emptyAwards n, Sum.inl (AgentChart.liftAward name z.1))) : A × B ⊕ A × Unit → E)
        ∘ e) ∘ (fun z => (z.1, optionCoordinates z.2)) := by
    funext z
    rcases z with ⟨_, _ | _⟩ <;> rfl
  simp only [Function.comp_apply] at lift
  rw [← eq] at lift
  have result : Measurable (fun s : (stages k).State => (stages k).result s) :=
    (stages k).measuredResult
  exact lift.comp result

end BankEntry

end
end Cake.Cubic
