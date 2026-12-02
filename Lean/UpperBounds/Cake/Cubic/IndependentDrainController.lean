import Cake.Cubic.IndependentDrainEntry
import Cake.Cubic.MachineComposeCost

/-! The independent drain pays a verified increment on a positively
recorded bank and uses bounded expected cubic cost. The dyadic market is
computed on the actual oracle transcript before any trial is started. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open Cake.Cubic.DrainTrialInput Cake.Cubic.TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]

local instance controllerNatTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

abbrev IndependentInputState (n : ℕ) := SeededState 0 (List (Cell n))
abbrev IndependentState (n C : ℕ) := IndependentInputState n ⊕ VariableDrainState n (C*n)

def emptyEnteringDrain (n : ℕ) : EnteringDrain n :=
  (⟨fun _ => 0,0,fun _ => [],fun _ => [],fun _ => 0,fun _ _ => 0,[]⟩, fun _ => 0)

private def noAllocation : Allocation (Fin n) := fun _ => ∅

private def independentRead (p : List (Cell n) × (Fin 0 → UnitPoint)) := independentPrepare p.1

private theorem borel_independentRead :
    BorelFamily (independentRead (n := n)) :=
  borel_independentPrepare.comp measurable_fst

def independentFirst (bank : List (Cell n)) : TranscriptMachine (Fin n) (IndependentInputState n) :=
  seededMachine borel_independentRead bank (fun _ => noAllocation) noAllocation

def independentReadout (bank : List (Cell n)) (s : IndependentInputState n) : Option (EnteringDrain n) :=
  SeededState.output independentRead bank none s

theorem measurable_independentReadout (bank : List (Cell n)) : Measurable (independentReadout bank) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation borel_independentRead)).comp
    (SeededState.measurable_replay bank)

def independentMove (C : ℕ) (bank : List (Cell n)) (state : IndependentInputState n) : VariableDrainState n (C*n) :=
  (variableDrainRetry (t := C*n) (0 : Fin n) noAllocation
    ((independentReadout bank state).getD (emptyEnteringDrain n))).initial

theorem measurable_independentMove (C : ℕ) (bank : List (Cell n)) :
    Measurable (independentMove C bank) :=
  (measurable_variableDrainStart _ _).comp
    ((measurable_option_getD (emptyEnteringDrain n)).comp (measurable_independentReadout bank))

def independentMachine (C : ℕ) (bank : List (Cell n)) :
    TranscriptMachine (Fin n) (IndependentState n C) :=
  (independentFirst bank).thenMachine (variableDrainRetry (t := C*n) (0 : Fin n) noAllocation (emptyEnteringDrain n))
    (independentMove C bank) (measurable_independentMove C bank)

def independentResult (C : ℕ) (bank : List (Cell n)) (state : IndependentState n C) :
    Option (DrainOutput n) :=
  variableDrainResult (0 : Fin n) (rightState (independentMove C bank) state)

theorem measurable_independentResult (C : ℕ) (bank : List (Cell n)) :
    Measurable (independentResult C bank) :=
  (measurable_variableDrainResult _).comp ((measurable_independentMove C bank).sumElim measurable_id)

namespace IndependentReady

variable {bank : List (Cell n)} {p : EnteringDrain n} {v : Fin n → Valuation}

def Passes (C : ℕ) (p : EnteringDrain n) {v : Fin n → Valuation} (V : p.1.Valid v) : Prop :=
  ∀ π : ReplyPolicy v,
    let T := fixedDrainTrial (t := C*n) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 noAllocation
    tapeLaw {tape | p.1.fullDrainReadout (p.1.trainingStock_positive V) (p.1.firstBuyer V)
      (p.2, DrainParameters.residueCap n)
      (T.machine.decode (T.machine.compile.state π tape (defaultDrainHorizon n (C*n)))) = none} ≤
      ENNReal.ofReal (4 / 100)

theorem nonnegative (ready : IndependentReady v bank p) (i : Fin n) : 0 ≤ p.2 i := by
  obtain ⟨s,rfl,_,_,_,_⟩ := ready.marketExists
  exact s.normalize_nonnegative i

end IndependentReady

theorem exists_independentPassingRate :
    ∃ C : ℕ, 0 < C ∧
      ∀ n [NeZero n] [NeZero (DrainParameters.blockCount n)] {v : Fin n → Valuation} {bank : List (Cell n)}
        {p : EnteringDrain n} (ready : IndependentReady v bank p) (population : 2 ≤ n),
        IndependentReady.Passes C p (ready.valid population) := by
  obtain ⟨C,large,bound⟩ := Market.RecordedMarket.exists_drain_probability_constant
  refine ⟨C,large,?_⟩
  intro n _ _ v bank p ready population
  obtain ⟨s,rfl,sound,_,_,_⟩ := ready.marketExists
  have tariff : 4*independentTariff n = DrainParameters.priceUnit n := by unfold independentTariff; ring
  intro π
  exact bound n _ s v sound independentTariff_pos tariff none (fun _ => []) (fun _ => 0)
    (fun _ _ => 0) [] (ready.valid population) (fun _ => noAllocation) noAllocation π

theorem independentFirst_checked {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) (π : ReplyPolicy v) (tape : RandomTape) :
    (independentFirst bank).compile.stopped π tape (independentPrepareCharge n) ∧
      ∃ p, independentReadout bank ((independentFirst bank).decode
        ((independentFirst bank).compile.state π tape (independentPrepareCharge n))) = some p ∧
        IndependentReady v bank p := by
  have check := seededOutput_checked (m := 0) borel_independentRead bank (fun _ => noAllocation) noAllocation
    π none tape (fun _ => independentPrepare_checked pos sound)
  exact ⟨by simpa [independentFirst] using check.2, by
    simpa [independentFirst, independentReadout, seededOutput] using check.1⟩

theorem independentFirst_result {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) (π : ReplyPolicy v) (tape : RandomTape)
    (j : ℕ) (done : (independentFirst bank).compile.stopped π tape j) :
    ∃ p, independentReadout bank ((independentFirst bank).decode
      ((independentFirst bank).compile.state π tape j)) = some p ∧ IndependentReady v bank p := by
  let M := independentFirst bank
  have checked := independentFirst_checked pos sound π tape
  have same : M.compile.state π tape j = M.compile.state π tape (independentPrepareCharge n) := by
    rcases le_total j (independentPrepareCharge n) with earlier | later
    · exact (M.compile.state_freeze π tape earlier done).symm
    · exact M.compile.state_freeze π tape later checked.1
  rw [same]
  exact checked.2

theorem independentFirst_path {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) (π : ReplyPolicy v) (tape : RandomTape)
    (j : ℕ) {i : Fin n} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (cut : (independentFirst bank).compile.command ((independentFirst bank).compile.state π tape j) =
      Instruction.ask (.inr (i,x,a))) : a.val ≤ (v i).mass x.val 1 :=
  seededMachine_cuts_feasible borel_independentRead bank (fun _ => noAllocation) noAllocation
    (fun _ => independentPrepare_feasible pos sound) ((independentFirst bank).compile.state_legalTrace π tape j) cut

theorem independentFirst_charge {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) (π : ReplyPolicy v) (tape : RandomTape) :
    (independentFirst bank).compile.totalQueries π tape ≤ (independentPrepareCharge n : ℝ≥0∞) :=
  seededMachine_totalQueries_le borel_independentRead bank (fun _ => noAllocation) noAllocation π tape
    (by simpa only [Nat.zero_add, independentFirst] using (independentFirst_checked pos sound π tape).1)

theorem independentMove_exact (C : ℕ) (bank : List (Cell n)) (s : IndependentInputState n)
    (p : EnteringDrain n) (read : independentReadout bank s = some p) :
    (variableDrainRetry (t := C*n) (0 : Fin n) noAllocation (emptyEnteringDrain n)).withInitial
      (independentMove C bank s) = variableDrainRetry (t := C*n) (0 : Fin n) noAllocation p := by
  unfold independentMove
  rw [read]
  rfl

def independentCost (C : ℕ) : ℕ := 8234 * 16777216 + (8*C+708)

theorem independentPrepareCharge_cubic :
    independentPrepareCharge n ≤ (8234 * 16777216)*n^3 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have small : DrainParameters.priceUnit n ≤ 1/(8*(n : ℝ)^2) :=
    (DrainParameters.priceUnit_small (Nat.pos_of_ne_zero (NeZero.ne n))).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num))
  have cap := Market.RecordedMarket.preparationQuery_bound
    (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n))) small
  have steps : (independentPrepareCharge n : ℝ) ≤
      ((8234*16777216 : ℕ) : ℝ) * (n : ℝ)^3 := by
    calc
      _ ≤ 8234 * (n : ℝ) / DrainParameters.priceUnit n := cap
      _ = _ := by unfold DrainParameters.priceUnit; push_cast; field_simp; ring
  exact_mod_cast steps

theorem independentMachine_budget (C : ℕ) {v : Fin n → Valuation} {bank : List (Cell n)}
    (population : 2 ≤ n) (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (rate : ∀ p (ready : IndependentReady v bank p), IndependentReady.Passes C p (ready.valid population))
    (π : ReplyPolicy v) :
    (∀ᵐ tape ∂tapeLaw, ∃ j, (independentMachine C bank).compile.stopped π tape j) ∧
      (∫⁻ tape, (independentMachine C bank).compile.totalQueries π tape ∂tapeLaw) ≤
        ((independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
  let M := independentFirst bank
  let N := variableDrainRetry (t := C*n) (0 : Fin n) noAllocation (emptyEnteringDrain n)
  let handoff := independentMove C bank
  let measured := measurable_independentMove C bank
  have first : ∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j :=
    Filter.Eventually.of_forall fun tape => ⟨_,(independentFirst_checked positive sound π tape).1⟩
  have localBound (j : ℕ) (tape : RandomTape) (stops : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
      let h := M.compile.state π tape j
      let R := N.withInitial (handoff (M.decode h))
      (∀ᵐ future ∂tapeLaw, ∃ k, R.compile.stopped (π.withPrefix h) future k) ∧
      (∫⁻ future, R.compile.totalQueries (π.withPrefix h) future ∂tapeLaw) ≤
        (((8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
    obtain ⟨p,read,ready⟩ := independentFirst_result positive sound π tape j
      ((M.compile.atFirstStop_iff π tape j).mp stops).1
    have V := ready.valid population
    have pivot : p.1.firstBuyer V = (0 : Fin n) := rfl
    have budget := variableDrain_retry_budget V C noAllocation (rate p ready)
      (π.withPrefix (M.compile.state π tape j))
    rw [pivot] at budget
    dsimp only
    rw [independentMove_exact C bank _ p read]
    exact budget
  change (∀ᵐ tape ∂tapeLaw, ∃ j, (M.thenMachine N handoff measured).compile.stopped π tape j) ∧ _
  refine ⟨M.thenMachine_almostSure N handoff measured π first (fun i tape done => (localBound i tape done).1),?_⟩
  refine (M.thenMachine_expected_le N handoff measured π first (fun i tape done => (localBound i tape done).2)).trans ?_
  have firstCap : (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤
      (((8234 * 16777216)*n^3 : ℕ) : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _ : RandomTape, (independentPrepareCharge n : ℝ≥0∞) ∂tapeLaw :=
        lintegral_mono (independentFirst_charge positive sound π)
      _ = (independentPrepareCharge n : ℝ≥0∞) := by simp
      _ ≤ _ := by exact_mod_cast independentPrepareCharge_cubic (n := n)
  apply (add_le_add_left firstCap _).trans
  rw [← Nat.cast_add]
  exact_mod_cast (show (8234*16777216)*n^3+(8*C+708)*n^3 ≤ independentCost C*n^3 by
    unfold independentCost
    ring_nf
    exact le_rfl)

theorem independentMachine_path (C : ℕ) {v : Fin n → Valuation} {bank : List (Cell n)}
    (population : 2 ≤ n) (positive : ∀ i, 0 < total i bank) (sound : Sound v bank)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := independentMachine C bank
    let h := M.compile.state π tape j
    (∀ i x a, M.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (M.compile.command h = Instruction.finish →
      ∃ out, ∃ alloc : PartialBankAllocation v bank,
        independentResult C bank (M.decode h) = some out ∧ out = (alloc.awards,alloc.residue) ∧
        ∀ i, total i alloc.residue ≤ DrainParameters.residueCap n * total i bank) := by
  let M := independentFirst bank
  let N := variableDrainRetry (t := C*n) (0 : Fin n) noAllocation (emptyEnteringDrain n)
  let handoff := independentMove C bank
  let measured := measurable_independentMove C bank
  let R := M.thenMachine N handoff measured
  dsimp only
  by_cases entered : ∃ k ≤ j, M.compile.stopped π tape k
  · obtain ⟨k,hk,stop⟩ := entered
    obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape stop
    have earlier := (M.compile.atFirstStop_iff π tape l).mp first
    obtain ⟨p,read,ready⟩ := independentFirst_result positive sound π tape l earlier.1
    let prior := M.compile.state π tape l
    let more := suffixTape l tape
    let steps := j-l
    have time : j = l+steps := by dsimp [steps]; omega
    have firstPart := M.thenMachine_before N handoff measured π tape l earlier.2
    have readout := M.thenMachine_after N handoff measured π prior (M.decode prior) earlier.1
      firstPart.2 more steps
    have tailEq := independentMove_exact C bank (M.decode prior) p read
    rw [tailEq] at readout
    have command := M.thenMachine_after_command N handoff measured π tape l first more steps
    change R.compile.command (R.compile.continueFrom π prior more steps) =
      (N.withInitial (handoff (M.decode prior))).compile.command
        ((N.withInitial (handoff (M.decode prior))).compile.state (π.withPrefix prior) more steps) at command
    rw [tailEq] at command
    have V := ready.valid population
    have expected : (0 : Fin n) = p.1.firstBuyer V := rfl
    have localPath := variableDrain_retry_path (t := C*n) V noAllocation ready.nonnegative
      (π.withPrefix prior) more steps
    rw [← expected] at localPath
    have globalEq : R.compile.state π tape j = R.compile.continueFrom π prior more steps := by
      rw [time, R.compile.state_add π tape l steps, firstPart.1]
      rfl
    constructor
    · intro i x a request
      change R.compile.command (R.compile.state π tape j) = _ at request
      rw [globalEq] at request
      exact localPath.1 i x a (command.symm.trans request)
    · intro returned
      change R.compile.command (R.compile.state π tape j) = _ at returned
      rw [globalEq] at returned
      obtain ⟨out,read,check,bound⟩ := localPath.2 (command.symm.trans returned)
      refine ⟨out, ready.toPartial population out check, ?_,rfl,fun i =>
        ready.residue_contracts sound positive out bound i⟩
      change variableDrainResult (0 : Fin n) (TranscriptMachine.rightState handoff
        (R.decode (R.compile.state π tape j))) = some out
      rw [globalEq,readout.2.2]
      exact read
  · have prefixActive (i : ℕ) (hi : i ≤ j) : ¬ M.compile.stopped π tape i := fun done => entered ⟨i,hi,done⟩
    have command := M.thenMachine_before_command N handoff measured π tape j prefixActive
    exact ⟨fun i x a request => independentFirst_path positive sound π tape j (command.symm.trans request),
      fun done => (prefixActive j le_rfl (command.symm.trans done)).elim⟩

end
end Cake.Cubic
