import Cake.Cubic.DrainCompleteMachine
import Cake.Cubic.FreshSuffix
import Batteries.Tactic.OpenPrivate

/-! Exact transcript boundaries of the staged drain: the training prefix
ends before any reservation draw, and the reservation prefix ends before
any coupon draw. -/

namespace Cake.Cubic

theorem History.append_assoc (a b c : History) : (a.append b).append c = a.append (b.append c) := by
  apply Prod.ext (by simp [History.append, Nat.add_assoc])
  funext j
  simp only [History.append]
  by_cases first : j < a.1
  · have h₁ : ¬(a.1 + b.1 ≤ j ∧ j < a.1 + b.1 + c.1) := by omega
    have h₂ : ¬(a.1 ≤ j ∧ j < a.1 + b.1) := by omega
    have h₃ : ¬(a.1 ≤ j ∧ j < a.1 + (b.1 + c.1)) := by omega
    simp only [if_neg h₁, if_neg h₂, if_neg h₃]
  · by_cases middle : j < a.1 + b.1
    · have h₁ : ¬(a.1 + b.1 ≤ j ∧ j < a.1 + b.1 + c.1) := by omega
      have h₂ : a.1 ≤ j ∧ j < a.1 + b.1 := by omega
      have h₃ : a.1 ≤ j ∧ j < a.1 + (b.1 + c.1) := by omega
      have h₄ : ¬(b.1 ≤ j-a.1 ∧ j-a.1 < b.1+c.1) := by omega
      simp only [if_neg h₁, if_pos h₂, if_pos h₃, if_neg h₄]
    · by_cases last : j < a.1 + b.1 + c.1
      · have h₁ : a.1 + b.1 ≤ j ∧ j < a.1 + b.1 + c.1 := by omega
        have h₃ : a.1 ≤ j ∧ j < a.1 + (b.1 + c.1) := by omega
        have h₄ : b.1 ≤ j-a.1 ∧ j-a.1 < b.1+c.1 := by omega
        simp only [if_pos h₁, if_pos h₃, if_pos h₄, Nat.sub_sub]
      · have h₁ : ¬(a.1 + b.1 ≤ j ∧ j < a.1 + b.1 + c.1) := by omega
        have h₂ : ¬(a.1 ≤ j ∧ j < a.1 + b.1) := by omega
        have h₃ : ¬(a.1 ≤ j ∧ j < a.1 + (b.1 + c.1)) := by omega
        simp only [if_neg h₁, if_neg h₂, if_neg h₃]

end Cake.Cubic

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

open private rightInstruction from Cake.Cubic.MachineComposeExecution

private theorem thenMachine_after_command {ι S T : Type*}
    [MeasurableSpace ι] [MeasurableSpace S] [MeasurableSpace T]
    (M : TranscriptMachine ι S) (N : TranscriptMachine ι T) (handoff : S → T) (meas : Measurable handoff)
    {v : ι → Valuation} (π : ReplyPolicy v) (prior : History)
    (s : S) (ready : s ∈ M.finished) (decoded : (M.thenMachine N handoff meas).decode prior = .inl s)
    (fresh : RandomTape) (k : ℕ) :
    let next := N.withInitial (handoff s)
    let h := next.compile.state (π.withPrefix prior) fresh k
    let whole := M.thenMachine N handoff meas
    whole.compile.command (whole.compile.continueFrom π prior fresh k) = next.compile.command h := by
  have run := M.thenMachine_after N handoff meas π prior s ready decoded fresh k
  dsimp only at run ⊢
  change (M.thenMachine N handoff meas).instruction _ = N.instruction _
  rw [rightInstruction M N handoff meas run.2.1, run.2.2]

variable {n t r m : ℕ} (D : DrainTrialInput n) {v : Fin n → Valuation}
  (V : D.Valid v) (π : ReplyPolicy v) (tape : RandomTape)

abbrev trainingHorizon (n t : ℕ) := n*(t+t) + n*(t*(n+1))

include V in
private theorem trainingStops : ∃ k, (D.trainingMachine (m := t)).compile.stopped π tape k :=
  ⟨trainingHorizon n t, (D.trainingOutput_valid V π tape).2⟩

def trainingEnd : ℕ := Nat.find (D.trainingStops (t := t) V π tape)

theorem trainingEnd_stopped : (D.trainingMachine (m := t)).compile.stopped π tape (D.trainingEnd (t := t) V π tape) :=
  Nat.find_spec (D.trainingStops (t := t) V π tape)

theorem trainingEnd_le : D.trainingEnd (t := t) V π tape ≤ trainingHorizon n t :=
  Nat.find_min' (D.trainingStops (t := t) V π tape) (D.trainingOutput_valid V π tape).2

theorem trainingEnd_earliest {j : ℕ} (early : j < D.trainingEnd (t := t) V π tape) :
    ¬ (D.trainingMachine (m := t)).compile.stopped π tape j :=
  Nat.find_min (D.trainingStops (t := t) V π tape) early

def trainingHistory : History :=
  (D.trainingMachine (m := t)).compile.state π tape (D.trainingEnd (t := t) V π tape)

def trainedBeforeReserve : DrainCouponSetup.BeforeReserve n :=
  D.pureBeforeReserve (D.observedTraining (D.trainingStock_positive V) (D.trainingOutput (m := t) π tape))

theorem trainingToReserve_eq :
    D.trainingToReserve (D.trainingStock_positive V) ((D.trainingMachine (m := t)).decode
      (D.trainingHistory (t := t) V π tape)) = (D.trainedBeforeReserve (t := t) V π tape, SeedMachine.start) := by
  let M := D.trainingMachine (m := t)
  let k := D.trainingEnd (t := t) V π tape
  have late : M.compile.state π tape (trainingHorizon n t) = M.compile.state π tape k := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (D.trainingEnd_le (t := t) V π tape)
    rw [eq, M.compile.state_add_eq_runWindow π, M.compile.runWindow_of_finished π _ _ _
      (D.trainingEnd_stopped (t := t) V π tape)]
  unfold trainingToReserve trainedBeforeReserve
  congr 2
  unfold trainingStageOutput trainingOutput seededOutput trainingHistory
  exact congrArg (fun hist => D.observedTraining (D.trainingStock_positive V)
    (SeededState.output (fun p => trainingRead p.1 p.2) D.trainingStock
      (fun _ _ => ⟨0,0,([],[])⟩) (M.decode hist))) late.symm

variable [NeZero r] (normalization : (Fin n → ℝ) × ℝ)
  (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))

local instance stageNatMeasurable : MeasurableSpace (Finset ℕ) := ⊤

local notation "Whole" => D.fullDrainMachine (t := t) (r := r) (m := m)
  (D.trainingStock_positive V) (D.firstBuyer V) normalization render fallback
local notation "Trained" => D.trainedBeforeReserve (t := t) V π tape
local notation "Prior" => D.trainingHistory (t := t) V π tape
local notation "TEnd" => D.trainingEnd (t := t) V π tape

theorem fullDrain_training_prefix :
    (Whole).compile.state π tape TEnd = Prior ∧
      (Whole).decode Prior = .inl ((D.trainingMachine (m := t)).decode Prior) := by
  apply TranscriptMachine.thenMachine_before
  exact fun _ early => D.trainingEnd_earliest (t := t) V π tape early

set_option maxHeartbeats 3000000 in
theorem fullDrain_after_training_full (j : ℕ) :
    let localMachine := postTrainingMachine (r := r) (m := m) Trained (D.firstBuyer V) normalization render fallback
    let localHistoric := localMachine.compile.state (π.withPrefix Prior) (suffixTape TEnd tape) j
    (Whole).compile.state π tape (TEnd + j) = (Prior).append localHistoric ∧
      (((Whole).decode ((Whole).compile.state π tape (TEnd + j))).elim
        (fun s => Sum.inl (D.trainingToReserve (D.trainingStock_positive V) s)) id = localMachine.decode localHistoric) ∧
      (Whole).compile.command ((Whole).compile.state π tape (TEnd + j)) = localMachine.compile.command localHistoric := by
  let M := D.trainingMachine (m := t)
  let s := M.decode Prior
  have ready : s ∈ M.finished := D.trainingEnd_stopped (t := t) V π tape
  obtain ⟨same, decoded⟩ := D.fullDrain_training_prefix (r := r) (m := m) V π tape normalization render fallback
  let next := postTrainingMachine (r := r) (m := m) (D.trainingToReserve (D.trainingStock_positive V) M.initial).1
    (D.firstBuyer V) normalization render fallback
  let handoff : TrainingStage n t → ReserveStage n ⊕ CouponStage n r m :=
    fun z => Sum.inl (D.trainingToReserve (D.trainingStock_positive V) z)
  have measured : Measurable handoff :=
    measurable_inl.comp (D.measurable_trainingToReserve (t := t) (D.trainingStock_positive V))
  have exactRun := M.thenMachine_after next handoff measured π Prior s ready decoded (suffixTape TEnd tape) j
  have command := thenMachine_after_command M next handoff measured π Prior s ready decoded (suffixTape TEnd tape) j
  have nextEq : next.withInitial (handoff s) =
      postTrainingMachine (r := r) (m := m) Trained (D.firstBuyer V) normalization render fallback := by
    have eq := D.trainingToReserve_eq (t := t) V π tape
    change D.trainingToReserve (D.trainingStock_positive V) s = _ at eq
    simp only [handoff, eq, next, postTrainingMachine, reserveStageMachine,
      carrySeedMachine, TranscriptMachine.withInitial, TranscriptMachine.thenMachine, TranscriptMachine.finished]
  rw [nextEq] at exactRun
  rw [nextEq] at command
  rw [RandomProtocol.state_add, same]
  exact ⟨exactRun.1, exactRun.2.2, command⟩

theorem fullDrain_after_training (j : ℕ) :
    let localMachine := postTrainingMachine (r := r) (m := m) Trained (D.firstBuyer V) normalization render fallback
    let localHistoric := localMachine.compile.state (π.withPrefix Prior) (suffixTape TEnd tape) j
    (Whole).compile.state π tape (TEnd + j) = (Prior).append localHistoric ∧
      ((Whole).decode ((Whole).compile.state π tape (TEnd + j))).elim
        (fun s => Sum.inl (D.trainingToReserve (D.trainingStock_positive V) s)) id = localMachine.decode localHistoric :=
  let run := D.fullDrain_after_training_full (r := r) (m := m) V π tape normalization render fallback j
  ⟨run.1,run.2.1⟩

def reservationHistory (r : ℕ) (fallback : Allocation (Fin n)) : History :=
  (reserveStageMachine r Trained fallback).compile.state (π.withPrefix Prior) (suffixTape TEnd tape) (n*r)

def reservationRegister (r : ℕ) (fallback : Allocation (Fin n)) : SeedMachine.Register :=
  ((reserveStageMachine r Trained fallback).decode (D.reservationHistory (t := t) V π tape r fallback)).2

theorem reservationRegister_correct (r : ℕ) (fallback : Allocation (Fin n)) :
    let reg := D.reservationRegister (t := t) V π tape r fallback
    (reserveStageMachine r Trained fallback).decode (D.reservationHistory (t := t) V π tape r fallback) =
      (Trained,reg) ∧ reg.1 = n*r ∧ ∀ j < n*r, reg.2 j = tape (TEnd+j) := by
  obtain ⟨reg, state, clock, draws⟩ := carrySeed_prefix (n*r) Trained (fun _ => true)
    measurable_const rfl fallback (π.withPrefix Prior) (suffixTape TEnd tape) le_rfl
  change (reserveStageMachine r Trained fallback).decode (D.reservationHistory (t := t) V π tape r fallback) = _ at state
  have eq : D.reservationRegister (t := t) V π tape r fallback = reg := congrArg Prod.snd state
  rw [eq]
  exact ⟨state,clock,draws⟩

theorem reservationRegister_seeds (r : ℕ) (fallback : Allocation (Fin n)) :
    decodeReserveSeeds (n := n) (r := r) (D.reservationRegister (t := t) V π tape r fallback) =
      fun h j => tape (TEnd + (finProdFinEquiv (h,j)).val) := by
  funext h j
  exact (D.reservationRegister_correct (t := t) V π tape r fallback).2.2 _ (finProdFinEquiv (h,j)).isLt

local notation "ReservedHistory" => D.reservationHistory (t := t) V π tape r fallback
local notation "ReservedReg" => D.reservationRegister (t := t) V π tape r fallback
local notation "AfterTraining" => postTrainingMachine (r := r) (m := m) Trained (D.firstBuyer V) normalization render fallback

theorem postTraining_reservation_prefix :
    (AfterTraining).compile.state (π.withPrefix Prior) (suffixTape TEnd tape) (n*r) = ReservedHistory ∧
      (AfterTraining).decode ReservedHistory = .inl (Trained,ReservedReg) := by
  have before (j : ℕ) (lt : j < n*r) : ¬ (reserveStageMachine r Trained fallback).compile.stopped
      (π.withPrefix Prior) (suffixTape TEnd tape) j :=
    carrySeed_notStopped (n*r) Trained (fun _ => true) measurable_const rfl fallback _ _ lt
  have reservePrefix := TranscriptMachine.thenMachine_before (reserveStageMachine r Trained fallback)
    (couponStageMachine (n := n) (r := r) m render fallback) (reserveToCoupon (D.firstBuyer V) normalization)
    (measurable_reserveToCoupon (D.firstBuyer V) normalization) (π.withPrefix Prior) (suffixTape TEnd tape) (n*r) before
  exact ⟨reservePrefix.1, reservePrefix.2.trans (congrArg Sum.inl
    (D.reservationRegister_correct (t := t) V π tape r fallback).1)⟩

def couponEntryHistory : History := (Prior).append ReservedHistory

def couponEntryMachine : TranscriptMachine (Fin n) (CouponStage n r m) :=
  (couponStageMachine m render fallback).withInitial
    (reserveToCoupon (D.firstBuyer V) normalization (Trained,ReservedReg))

set_option maxHeartbeats 1500000 in
theorem fullDrain_after_reservation_full (j : ℕ) :
    let localMachine := D.couponEntryMachine (t := t) (r := r) (m := m) V π tape normalization render fallback
    let localHistoric := localMachine.compile.state ((π.withPrefix Prior).withPrefix ReservedHistory)
      (suffixTape (n*r) (suffixTape TEnd tape)) j
    (Whole).compile.state π tape (TEnd+n*r+j) = (D.couponEntryHistory (t := t) (r := r) V π tape fallback).append localHistoric ∧
      D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V) normalization
        ((Whole).decode ((Whole).compile.state π tape (TEnd+n*r+j))) = couponStageOutput m (localMachine.decode localHistoric) ∧
      (Whole).compile.command ((Whole).compile.state π tape (TEnd+n*r+j)) = localMachine.compile.command localHistoric := by
  let entry := D.couponEntryHistory (t := t) (r := r) V π tape fallback
  let M := reserveStageMachine r Trained fallback
  let z := (Trained,ReservedReg)
  have ready : z ∈ M.finished := by
    have eq := (D.reservationRegister_correct (t := t) V π tape r fallback).2.1
    simp [TranscriptMachine.finished, M, z, reserveStageMachine, carrySeedMachine, SeedMachine.machine, eq]
  obtain ⟨same, decoded⟩ := D.postTraining_reservation_prefix (t := t) (r := r) (m := m)
    V π tape normalization render fallback
  have exactRun := M.thenMachine_after (couponStageMachine (n := n) (r := r) m render fallback)
    (reserveToCoupon (D.firstBuyer V) normalization) (measurable_reserveToCoupon (D.firstBuyer V) normalization)
    (π.withPrefix Prior) ReservedHistory z ready decoded (suffixTape (n*r) (suffixTape TEnd tape)) j
  have exactCommand := thenMachine_after_command M (couponStageMachine (n := n) (r := r) m render fallback)
    (reserveToCoupon (D.firstBuyer V) normalization) (measurable_reserveToCoupon (D.firstBuyer V) normalization)
    (π.withPrefix Prior) ReservedHistory z ready decoded (suffixTape (n*r) (suffixTape TEnd tape)) j
  have phases := D.fullDrain_after_training_full (t := t) (r := r) (m := m) V π tape normalization render fallback (n*r+j)
  have localState : (AfterTraining).compile.state (π.withPrefix Prior) (suffixTape TEnd tape) (n*r+j) =
      (AfterTraining).compile.continueFrom (π.withPrefix Prior) ReservedHistory
        (suffixTape (n*r) (suffixTape TEnd tape)) j := by
    rw [RandomProtocol.state_add, same]
    rfl
  dsimp only at phases exactRun ⊢
  rw [localState] at phases
  let qMachine := D.couponEntryMachine (t := t) (r := r) (m := m) V π tape normalization render fallback
  let qHist := qMachine.compile.state ((π.withPrefix Prior).withPrefix ReservedHistory)
    (suffixTape (n*r) (suffixTape TEnd tape)) j
  let postHist := (AfterTraining).compile.continueFrom (π.withPrefix Prior) ReservedHistory
    (suffixTape (n*r) (suffixTape TEnd tape)) j
  have runHistory : postHist = (ReservedHistory).append qHist := exactRun.1
  have runDecoded : ((AfterTraining).decode postHist).elim
      (reserveToCoupon (D.firstBuyer V) normalization) id = qMachine.decode qHist := exactRun.2.2
  rw [Nat.add_assoc]
  constructor
  · change _ = (D.couponEntryHistory (t := t) (r := r) V π tape fallback).append qHist
    rw [phases.1]
    change (Prior).append postHist = _
    rw [runHistory, couponEntryHistory, History.append_assoc]
  · unfold fullDrainReadout
    refine ⟨?_,?_⟩
    · rw [phases.2.1]
      exact congrArg (couponStageOutput m) runDecoded
    · rw [phases.2.2]
      exact exactCommand

theorem fullDrain_after_reservation (j : ℕ) :
    let localMachine := D.couponEntryMachine (t := t) (r := r) (m := m) V π tape normalization render fallback
    let localHistoric := localMachine.compile.state ((π.withPrefix Prior).withPrefix ReservedHistory)
      (suffixTape (n*r) (suffixTape TEnd tape)) j
    (Whole).compile.state π tape (TEnd+n*r+j) = (D.couponEntryHistory (t := t) (r := r) V π tape fallback).append localHistoric ∧
      D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V) normalization
        ((Whole).decode ((Whole).compile.state π tape (TEnd+n*r+j))) = couponStageOutput m (localMachine.decode localHistoric) :=
  let run := D.fullDrain_after_reservation_full (r := r) (m := m) V π tape normalization render fallback j
  ⟨run.1,run.2.1⟩

end
end Cake.Cubic.DrainTrialInput
