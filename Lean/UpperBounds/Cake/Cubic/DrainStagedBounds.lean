import Cake.Cubic.DrainStageHandoff
import Cake.Cubic.DrainCouponStageExecution
import Cake.Cubic.DrainTrialReserveChecked
import Cake.Cubic.LegalTraceExecution

/-! Pathwise correctness and cost at the actual staged execution boundary. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {n t r m : ℕ} [NeZero r] (D : DrainTrialInput n) {v : Fin n → Valuation}
  (V : D.Valid v) (π : ReplyPolicy v) (tape : RandomTape)

local instance boundsNatMeasurable : MeasurableSpace (Finset ℕ) := ⊤

abbrev couponQueryCap (n m : ℕ) := n*(m*(2*(n+1)))
abbrev stagedCouponHorizon (n m : ℕ) := n*m+n*m + couponQueryCap n m
abbrev fullDrainHorizon (n t r m : ℕ) := trainingHorizon n t + n*r + stagedCouponHorizon n m

private theorem stoppedStable {ι : Type*} [MeasurableSpace ι] {v : ι → Valuation}
    (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) {time : ℕ}
    (done : p.stopped π tape time) (extra : ℕ) :
    p.state π tape (time+extra) = p.state π tape time := by
  rw [p.state_add_eq_runWindow π, p.runWindow_of_finished π _ _ _ done]

def stagedSamples : D.SampleInput (fun _ => Fin t) :=
  D.observedTraining (D.trainingStock_positive V) (D.trainingOutput (m := t) π tape)

theorem stagedSamples_valid : (D.stagedSamples (t := t) V π tape).Valid (v := v) :=
  D.observedTraining_valid V π tape

def stagedStarts (h : Fin n) (j : Fin r) :
    DrainReserve.Start (survivors V (D.stagedSamples (t := t) V π tape) (D.stagedSamples_valid V π tape)) h :=
  reserveStartsOfTape V (D.stagedSamples (t := t) V π tape) (D.stagedSamples_valid V π tape)
    (suffixTape (D.trainingEnd (t := t) V π tape) tape) (h,j)

variable (normalization : (Fin n → ℝ) × ℝ)
  (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))

local notation "Samp" => D.stagedSamples (t := t) V π tape
local notation "ValidSamp" => D.stagedSamples_valid (t := t) V π tape
local notation "Starts" => D.stagedStarts (t := t) (r := r) V π tape
local notation "TEnd" => D.trainingEnd (t := t) V π tape
local notation "Norm" => Prod.fst normalization
local notation "Cap" => Prod.snd normalization
local notation "Prior" => D.trainingHistory (t := t) V π tape
local notation "ResHist" => D.reservationHistory (t := t) V π tape r fallback
local notation "ResReg" => D.reservationRegister (t := t) V π tape r fallback
local notation "Local" => D.couponEntryMachine (t := t) (r := r) (m := m) V π tape normalization render fallback
local notation "Whole" => D.fullDrainMachine (t := t) (r := r) (m := m) (D.trainingStock_positive V)
  (D.firstBuyer V) normalization render fallback
local notation "Fresh" => suffixTape (n*r) (suffixTape TEnd tape)
local notation "LocalPolicy" => ReplyPolicy.withPrefix (ReplyPolicy.withPrefix π Prior) ResHist

theorem couponEntry_parameter :
    (Local).initial = .inl
      ((if reserveAccept V Samp ValidSamp Starts Norm Cap then some (checkedCouponData V Samp ValidSamp Starts) else none),
        SeedMachine.start) := by
  change Sum.inl (checkedReservation (D.firstBuyer V) normalization (D.pureBeforeReserve Samp,ResReg), SeedMachine.start) = _
  have recorded : decodeReserveSeeds (n := n) (r := r) ResReg = reserveSeedsOfTape (suffixTape TEnd tape) :=
    D.reservationRegister_seeds (t := t) V π tape r fallback
  rw [checkedReservation_fromTape V Samp ValidSamp (suffixTape TEnd tape) Norm Cap ResReg recorded]
  rfl

theorem stagedCoupon_local_checked :
    let localHist := (Local).compile.state LocalPolicy Fresh (stagedCouponHorizon n m)
    let result := couponStageOutput m ((Local).decode localHist)
    (Local).compile.stopped LocalPolicy Fresh (stagedCouponHorizon n m) ∧
      if reserveAccept V Samp ValidSamp Starts Norm Cap then
        ∃ out, result = finalizeCoupons V Samp ValidSamp Starts out ∧
          ∀ h, FirstCouponPost V Samp ValidSamp Starts h
            (couponSeedLists n m r (SeedMachine.tapePrefix (n*m+n*m) Fresh) h) (out h)
      else result = none := by
  have init := D.couponEntry_parameter (t := t) (r := r) (m := m) V π tape normalization render fallback
  have same : (Local) = (couponStageMachine m render fallback).withInitial ((Local).initial) := by
    rfl
  rw [init] at same
  by_cases passed : reserveAccept V Samp ValidSamp Starts Norm Cap
  · simp only [if_pos passed] at same ⊢
    rw [same]
    have result := couponStage_checked m render fallback (some (checkedCouponData V Samp ValidSamp Starts)) rfl
      LocalPolicy Fresh (post := fun seed result => ∃ out, result = finalizeCoupons V Samp ValidSamp Starts out ∧
        ∀ h, FirstCouponPost V Samp ValidSamp Starts h (couponSeedLists n m r seed h) (out h)) (fun seed => by
          change Checked v _ _ ((checkedCouponData V Samp ValidSamp Starts).continuation m seed)
          rw [checkedCouponData_continuation]
          exact couponContinuation_checked_collection V Samp ValidSamp Starts m seed)
    exact ⟨result.2,result.1⟩
  · simp only [if_neg passed] at same ⊢
    rw [same]
    let trial := (couponStageMachine (r := r) m render fallback).withInitial (.inl (none, SeedMachine.start))
    have reject := couponStage_rejected (r := r) m render fallback LocalPolicy Fresh
    have unchanged : trial.compile.state LocalPolicy Fresh (stagedCouponHorizon n m) = History.empty := by
      simpa only [Nat.zero_add, RandomProtocol.state] using
        stoppedStable trial.compile LocalPolicy Fresh reject.1 (stagedCouponHorizon n m)
    change trial.compile.stopped LocalPolicy Fresh (stagedCouponHorizon n m) ∧
      couponStageOutput m (trial.decode (trial.compile.state LocalPolicy Fresh (stagedCouponHorizon n m))) = none
    unfold RandomProtocol.stopped
    rw [unchanged]
    exact reject

def stagedDrainOutput : Option (DrainOutput n) :=
  D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V) normalization
    ((Whole).decode ((Whole).compile.state π tape (fullDrainHorizon n t r m)))

theorem measurable_stagedDrainOutput :
    Measurable (fun tape => D.stagedDrainOutput (t := t) (r := r) (m := m) V π tape normalization render fallback) :=
  (D.measurable_fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V) normalization).comp
    ((Whole).decode_measurable.comp ((Whole).compile.measurable_state π (fullDrainHorizon n t r m)))

set_option maxHeartbeats 1400000 in
theorem stagedDrainOutput_checked :
    (Whole).compile.stopped π tape (fullDrainHorizon n t r m) ∧
      if reserveAccept V Samp ValidSamp Starts Norm Cap then
        ∃ out, D.stagedDrainOutput (t := t) (r := r) (m := m) V π tape normalization render fallback =
          finalizeCoupons V Samp ValidSamp Starts out ∧
          ∀ h, FirstCouponPost V Samp ValidSamp Starts h
            (couponSeedLists n m r (SeedMachine.tapePrefix (n*m+n*m) Fresh) h) (out h)
      else D.stagedDrainOutput (t := t) (r := r) (m := m) V π tape normalization render fallback = none := by
  have localResult := D.stagedCoupon_local_checked (t := t) (r := r) (m := m) V π tape normalization render fallback
  have phases := D.fullDrain_after_reservation_full (t := t) (r := r) (m := m) V π tape normalization render fallback
    (stagedCouponHorizon n m)
  have stopped : (Whole).compile.stopped π tape (TEnd+n*r+stagedCouponHorizon n m) :=
    phases.2.2.trans localResult.1
  have later : TEnd+n*r+stagedCouponHorizon n m ≤ fullDrainHorizon n t r m := by
    have bound := D.trainingEnd_le (t := t) V π tape
    dsimp only [fullDrainHorizon]
    omega
  have stable : (Whole).compile.state π tape (fullDrainHorizon n t r m) =
      (Whole).compile.state π tape (TEnd+n*r+stagedCouponHorizon n m) := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le later
    rw [eq, RandomProtocol.state_add_eq_runWindow, RandomProtocol.runWindow_of_finished _ _ _ _ _ stopped]
  constructor
  · unfold RandomProtocol.stopped
    rw [stable]
    exact stopped
  · rw [stagedDrainOutput, stable, phases.2.1]
    exact localResult.2

theorem stagedDrainOutput_certified (nonnegative : ∀ h, 0 ≤ Norm h) {out : DrainOutput n}
    (success : D.stagedDrainOutput (t := t) (r := r) (m := m) V π tape normalization render fallback = some out) :
    DrainOutputCertified (D := D) (v := v) out ∧ ∀ h, Norm h * total h out.2 ≤ Cap := by
  have evaluated := (D.stagedDrainOutput_checked (t := t) (r := r) (m := m) V π tape normalization render fallback).2
  by_cases accepted : reserveAccept V Samp ValidSamp Starts Norm Cap
  · rw [if_pos accepted] at evaluated
    obtain ⟨collection, result, checked⟩ := evaluated
    have eq := result.symm.trans success
    exact ⟨finalizeCoupons_certified V Samp ValidSamp Starts collection _ checked eq,
      finalizeCoupons_residue_cap V Samp ValidSamp Starts collection _ checked eq Norm nonnegative Cap accepted⟩
  · rw [if_neg accepted, success] at evaluated
    cases evaluated

theorem stagedCoupon_local_queryBound : (Local).compile.totalQueries LocalPolicy Fresh ≤ (couponQueryCap n m : ℝ≥0∞) := by
  have init := D.couponEntry_parameter (t := t) (r := r) (m := m) V π tape normalization render fallback
  have same : (Local) = (couponStageMachine m render fallback).withInitial ((Local).initial) := rfl
  rw [init] at same
  by_cases passed : reserveAccept V Samp ValidSamp Starts Norm Cap
  · simp only [if_pos passed] at same
    rw [same]
    exact couponStage_queryBound m render fallback (some (checkedCouponData V Samp ValidSamp Starts)) rfl
      LocalPolicy Fresh (post := fun _ result => ∀ out, result = some out → DrainOutputCertified (D := D) (v := v) out)
      (fun seed => by
        change Checked v _ _ ((checkedCouponData V Samp ValidSamp Starts).continuation m seed)
        rw [checkedCouponData_continuation]
        exact couponContinuation_checked V Samp ValidSamp Starts m seed)
  · simp only [if_neg passed] at same
    rw [same]
    let trial := (couponStageMachine (r := r) m render fallback).withInitial (.inl (none, SeedMachine.start))
    have reject := (couponStage_rejected (r := r) m render fallback LocalPolicy Fresh).1
    change trial.compile.totalQueries LocalPolicy Fresh ≤ _
    have free (j : ℕ) : Instruction.queryCharge (trial.compile.command (trial.compile.state LocalPolicy Fresh j)) = 0 := by
      have idle : trial.compile.state LocalPolicy Fresh j = History.empty := by
        simpa only [Nat.zero_add, RandomProtocol.state] using stoppedStable trial.compile LocalPolicy Fresh reject j
      have done : trial.compile.command History.empty = Instruction.finish := reject
      rw [idle, done]
      rfl
    simp only [RandomProtocol.totalQueries, free, tsum_zero, zero_le]

set_option maxHeartbeats 1000000 in
theorem fullDrain_training_command {j : ℕ} (early : j < TEnd) :
    (Whole).compile.command ((Whole).compile.state π tape j) =
      (D.trainingMachine (m := t)).compile.command ((D.trainingMachine (m := t)).compile.state π tape j) := by
  let train := D.trainingMachine (m := t)
  let next := postTrainingMachine (r := r) (m := m)
    (D.trainingToReserve (D.trainingStock_positive V) train.initial).1 (D.firstBuyer V) normalization render fallback
  let handoff : TrainingStage n t → ReserveStage n ⊕ CouponStage n r m :=
    fun z => Sum.inl (D.trainingToReserve (D.trainingStock_positive V) z)
  have measured : Measurable handoff :=
    measurable_inl.comp (D.measurable_trainingToReserve (t := t) (D.trainingStock_positive V))
  have ran := train.thenMachine_before next handoff measured π tape j
    (fun k hk => D.trainingEnd_earliest (t := t) V π tape (hk.trans early))
  have pending : train.decode (train.compile.state π tape j) ∉ train.finished :=
    D.trainingEnd_earliest (t := t) V π tape early
  let combine := train.thenMachine next handoff measured
  change combine.instruction (combine.decode (combine.compile.state π tape j)) = _
  rw [ran.1, ran.2, train.thenMachine_instruction_left next handoff measured pending]
  rfl

set_option maxHeartbeats 1200000 in
theorem fullDrain_reserve_command {j : ℕ} (early : j < n*r) :
    (Whole).compile.command ((Whole).compile.state π tape (TEnd+j)) = Instruction.draw := by
  let raw := D.trainedBeforeReserve (t := t) V π tape
  let reserve := reserveStageMachine r raw fallback
  let staged := postTrainingMachine (r := r) (m := m) raw (D.firstBuyer V) normalization render fallback
  let policy := π.withPrefix Prior
  let future := suffixTape TEnd tape
  have phase := D.fullDrain_after_training_full (t := t) (r := r) (m := m) V π tape normalization render fallback j
  rw [phase.2.2]
  have before (k : ℕ) (hk : k < j) : ¬ reserve.compile.stopped policy future k :=
    carrySeed_notStopped (n*r) raw (fun _ => true) measurable_const rfl fallback policy future (hk.trans early)
  have ran := reserve.thenMachine_before (couponStageMachine (n := n) (r := r) m render fallback)
    (reserveToCoupon (D.firstBuyer V) normalization) (measurable_reserveToCoupon (D.firstBuyer V) normalization)
    policy future j before
  have pending : reserve.decode (reserve.compile.state policy future j) ∉ reserve.finished :=
    carrySeed_notStopped (n*r) raw (fun _ => true) measurable_const rfl fallback policy future early
  obtain ⟨reg, recd, clock, _⟩ := carrySeed_prefix (n*r) raw (fun _ => true)
    measurable_const rfl fallback policy future early.le
  have same : staged.compile.state policy future j = reserve.compile.state policy future j := ran.1
  have decoded : staged.decode (reserve.compile.state policy future j) =
      .inl (reserve.decode (reserve.compile.state policy future j)) := ran.2
  change staged.instruction (staged.decode (staged.compile.state policy future j)) = _
  rw [same, decoded]
  rw [show staged.instruction (.inl (reserve.decode (reserve.compile.state policy future j))) =
    reserve.instruction (reserve.decode (reserve.compile.state policy future j)) from
    reserve.thenMachine_instruction_left _ _ _ pending]
  change reserve.decode (reserve.compile.state policy future j) = _ at recd
  rw [recd]
  simp [reserve, reserveStageMachine, carrySeedMachine, SeedMachine.machine, clock, early]

set_option maxHeartbeats 2000000 in
theorem stagedDrainMachine_queryBound : (Whole).compile.totalQueries π tape ≤ (fullDrainQueryCap n t m : ℝ≥0∞) := by
  let charge (j : ℕ) := Instruction.queryCharge ((Whole).compile.command ((Whole).compile.state π tape j))
  let endCoupons := TEnd+n*r+stagedCouponHorizon n m
  have finished : (Whole).compile.stopped π tape endCoupons := by
    have phase := D.fullDrain_after_reservation_full (t := t) (r := r) (m := m) V π tape normalization render fallback
      (stagedCouponHorizon n m)
    exact phase.2.2.trans (D.stagedCoupon_local_checked (t := t) (r := r) (m := m) V π tape normalization render fallback).1
  have finite : (Whole).compile.totalQueries π tape = ∑ j ∈ Finset.range endCoupons, charge j := by
    unfold RandomProtocol.totalQueries
    apply tsum_eq_sum
    intro j beyond
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt (fun h => beyond (Finset.mem_range.mpr h)))
    change charge (endCoupons+extra) = 0
    unfold charge
    rw [stoppedStable _ π tape finished extra, finished]
    rfl
  have training : (∑ j ∈ Finset.range TEnd, charge j) ≤ (n*(t*(n+1)) : ℕ) := by
    let train := D.trainingMachine (m := t)
    have same : (∑ j ∈ Finset.range TEnd, charge j) = ∑ j ∈ Finset.range TEnd,
        Instruction.queryCharge (train.compile.command (train.compile.state π tape j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold charge
      rw [D.fullDrain_training_command (t := t) (r := r) (m := m) V π tape normalization render fallback
        (Finset.mem_range.mp hj)]
    have chargeBound : train.compile.totalQueries π tape ≤ (n*(t*(n+1)) : ℕ) :=
      seededMachine_totalQueries_le (borel_trainingRead (m := t)) D.trainingStock _ _ π tape
        (D.trainingOutput_valid V π tape).2
    rw [same]
    exact (ENNReal.sum_le_tsum _).trans chargeBound
  have reserve : (∑ j ∈ Finset.range (n*r), charge (TEnd+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold charge
    rw [D.fullDrain_reserve_command (t := t) (r := r) (m := m) V π tape normalization render fallback
      (Finset.mem_range.mp hj)]
    rfl
  have coupon : (∑ j ∈ Finset.range (stagedCouponHorizon n m), charge (TEnd+n*r+j)) ≤ (couponQueryCap n m : ℝ≥0∞) := by
    have same : (∑ j ∈ Finset.range (stagedCouponHorizon n m), charge (TEnd+n*r+j)) =
        ∑ j ∈ Finset.range (stagedCouponHorizon n m), Instruction.queryCharge
          ((Local).compile.command ((Local).compile.state LocalPolicy Fresh j)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold charge
      rw [(D.fullDrain_after_reservation_full (t := t) (r := r) (m := m) V π tape normalization render fallback j).2.2]
    rw [same]
    exact (ENNReal.sum_le_tsum _).trans (D.stagedCoupon_local_queryBound (t := t) (r := r) (m := m)
      V π tape normalization render fallback)
  rw [finite]
  change (∑ j ∈ Finset.range (TEnd+n*r+stagedCouponHorizon n m), charge j) ≤ _
  rw [Finset.sum_range_add, Finset.sum_range_add, reserve, add_zero]
  simpa only [fullDrainQueryCap, Nat.cast_add] using add_le_add training coupon

include V in
private theorem trainingReadSafe (seed : Fin (n*(t+t)) → UnitPoint) : Feasible v (trainingRead D.trainingStock seed) := by
  apply Feasible.gather
  intro h
  unfold groupedTrainingList
  rw [dif_pos (D.trainingStock_positive V h)]
  apply (Feasible.gather (fun j => groupedSample_feasible v h ⟨0,D.trainingStock_positive V h⟩
    (D.trainingStock h).get (D.trainingStock_sound V h)
    (fun g => total_nonneg v _ (D.trainingStock_sound V h g) h)
    (trainingPair (unflattenSeeds seed h) j))).bind_all
  intro
  exact .ret _

set_option maxHeartbeats 2000000 in
theorem stagedDrainMachine_pathCut {j : ℕ} {i : Fin n} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (query : (Whole).compile.command ((Whole).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  by_cases training : j < TEnd
  · rw [D.fullDrain_training_command (t := t) (r := r) (m := m) V π tape normalization render fallback training] at query
    exact seededMachine_cuts_feasible (borel_trainingRead (m := t)) D.trainingStock (fun _ _ => ∅) (fun _ => ∅)
      (D.trainingReadSafe V) ((D.trainingMachine (m := t)).compile.state_legalTrace π tape j) query
  · obtain ⟨after, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt training)
    by_cases reserve : after < n*r
    · rw [D.fullDrain_reserve_command (t := t) (r := r) (m := m) V π tape normalization render fallback reserve] at query
      cases query
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt reserve)
      rw [← Nat.add_assoc, (D.fullDrain_after_reservation_full (t := t) (r := r) (m := m) V π tape
        normalization render fallback k).2.2] at query
      have init := D.couponEntry_parameter (t := t) (r := r) (m := m) V π tape normalization render fallback
      have same : (Local) = (couponStageMachine m render fallback).withInitial ((Local).initial) := rfl
      rw [init] at same
      by_cases passed : reserveAccept V Samp ValidSamp Starts Norm Cap
      · simp only [if_pos passed] at same
        rw [same, couponStage_command_eq _ _ _ _ rfl] at query
        exact seededMachine_cuts_feasible (borel_couponRead m)
          (some (checkedCouponData V Samp ValidSamp Starts)) render fallback (fun seed => by
            change Feasible v ((checkedCouponData V Samp ValidSamp Starts).continuation m seed)
            rw [checkedCouponData_continuation]
            exact couponContinuation_feasible V Samp ValidSamp Starts m seed)
          ((referenceCouponMachine m render fallback (some (checkedCouponData V Samp ValidSamp Starts))).compile.state_legalTrace
            LocalPolicy Fresh k) query
      · simp only [if_neg passed] at same
        rw [same] at query
        let trial := (couponStageMachine (r := r) m render fallback).withInitial (.inl (none, SeedMachine.start))
        have reject := (couponStage_rejected (r := r) m render fallback LocalPolicy Fresh).1
        have idle : trial.compile.state LocalPolicy Fresh k = History.empty := by
          simpa only [Nat.zero_add, RandomProtocol.state] using stoppedStable trial.compile LocalPolicy Fresh reject k
        change trial.compile.command (trial.compile.state LocalPolicy Fresh k) = _ at query
        have done : trial.compile.command History.empty = Instruction.finish := reject
        rw [idle, done] at query
        cases query

theorem stagedDrainMachine_cuts_feasible {h : History} (trace : (Whole).compile.LegalTrace v h)
    {i : Fin n} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (query : (Whole).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  obtain ⟨policy, draws, exactHistory⟩ := (Whole).compile.legalTrace_executable trace
  apply D.stagedDrainMachine_pathCut (t := t) (r := r) (m := m) V policy draws normalization render fallback
    (j := h.1)
  rwa [exactHistory]

end
end Cake.Cubic.DrainTrialInput
