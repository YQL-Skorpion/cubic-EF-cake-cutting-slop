import Cake.Cubic.DrainVariableReserve
import Cake.Cubic.MeasuredMachineRetry
import Cake.Cubic.FixedDrainRetry

/-! The same staged drain on a market selected from the earlier public
transcript. Specialization recovers the fixed-input machine whose query,
probability and physical certificates have already been checked. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue Cake.NearCubic.Physical MeasureTheory Set
open TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n t r m : ℕ}

local instance drainLiveTags : MeasurableSpace (Finset ℕ) := ⊤

abbrev EnteringDrain (n : ℕ) := DrainTrialInput n × (Fin n → ℝ)

def variableTraining : Family (Fin n) (EnteringDrain n) (TrainingStage n t) :=
  Family.seeded borel_trainingRead (fun p => p.1.trainingStock)
    (measurable_trainingStock.comp measurable_fst) (fun _ => [])
    (fun _ _ => ∅) (fun _ => ∅)

theorem variableTraining_specialize (p : EnteringDrain n) :
    (variableTraining (t := t)).specialize p = p.1.trainingMachine := by
  unfold variableTraining trainingMachine
  exact Family.seeded_specialize .. 

def variableObservations (z : EnteringDrain n × TrainingStage n t) : TrainingObservations n t :=
  z.1.1.trainingStageOutput z.2

theorem measurable_variableObservations : Measurable (variableObservations (n := n) (t := t)) :=
  Family.measurable_seededReadout (measurable_trainingStock.comp measurable_fst)
    borel_trainingRead (fun _ _ => ⟨0,0,([],[])⟩)

def variableTrainingToReserve (z : EnteringDrain n × TrainingStage n t) : ReserveStage n :=
  (z.1.1.recordedBeforeReserve (variableObservations z), SeedMachine.start)

theorem measurable_variableTrainingToReserve : Measurable (variableTrainingToReserve (n := n) (t := t)) :=
  (measurable_recordedBeforeReserve.comp (measurable_fst.fst.prodMk measurable_variableObservations)).prodMk
    measurable_const

theorem variableTrainingToReserve_exact (p : EnteringDrain n) (s : TrainingStage n t)
    (pos : ∀ h, 0 < (p.1.trainingStock h).length) :
    variableTrainingToReserve (p,s) = p.1.trainingToReserve pos s := by
  unfold variableTrainingToReserve trainingToReserve
  rw [recordedBeforeReserve_exact _ _ pos]
  rfl

def variableReservation (pivot : Fin n) (cap : ℝ) (z : EnteringDrain n × ReserveStage n) : CouponData n r :=
  checkedReservation pivot (z.1.2,cap) z.2

theorem measurable_variableReservation (pivot : Fin n) (cap : ℝ) :
    Measurable (variableReservation (r := r) pivot cap) := by
  let P := EnteringDrain n × ReserveStage n
  have data : Measurable (fun p : P => storedReservation (r := r) p.2) :=
    measurable_storedReservation.comp measurable_snd
  have test : MeasurableSet {p : P | DrainCouponSetup.reserveWithin p.1.2 cap (storedReservation (r := r) p.2)} :=
    DrainCouponSetup.measurableSet_reserveWithin.preimage ((measurable_fst.snd.prodMk measurable_const).prodMk data)
  have yes : Measurable (fun p : P => some (p.2.1.1.couponData (storedReservation (r := r) p.2) pivot)) :=
    measurable_option_some.comp ((DrainCouponSetup.measurable_couponData pivot).comp
      (measurable_snd.fst.fst.prodMk data))
  exact @Measurable.ite P (CouponData n r) _ _ _ _
    (fun p : P => DrainCouponSetup.reserveWithin p.1.2 cap (storedReservation (r := r) p.2))
    (fun _ => inferInstance) test yes measurable_const

variable [NeZero r]

def variableReserveToCoupon (pivot : Fin n) (cap : ℝ) (z : EnteringDrain n × ReserveStage n) :
    CouponStage n r m :=
  .inl (variableReservation pivot cap z, SeedMachine.start)

theorem measurable_variableReserveToCoupon (pivot : Fin n) (cap : ℝ) :
    Measurable (variableReserveToCoupon (r := r) (m := m) pivot cap) :=
  measurable_inl.comp ((measurable_variableReservation pivot cap).prodMk measurable_const)

def variablePostTraining (pivot : Fin n) (cap : ℝ) (fallback : Allocation (Fin n)) :
    Family (Fin n) (EnteringDrain n) (ReserveStage n ⊕ CouponStage n r m) :=
  let empty : DrainCouponSetup.BeforeReserve n :=
    (⟨fun _ => 0, 0, fun _ => [], fun _ => 0, fun _ _ => 0, []⟩, fun _ => [], fun _ => ∅)
  let R := Family.fromMachine (reserveStageMachine r empty fallback)
    (fun p : EnteringDrain n => variableTrainingToReserve (t := t) (p,.inl SeedMachine.start))
    (measurable_variableTrainingToReserve.comp (measurable_id.prodMk measurable_const))
  let S := couponStageMachine (r := r) m (fun _ => fallback) fallback
  R.thenFamily (Family.fromMachine S (fun _ => S.initial) measurable_const)
    (variableReserveToCoupon pivot cap) (measurable_variableReserveToCoupon pivot cap)

theorem variablePostTraining_specialize (p : EnteringDrain n) (pivot : Fin n) (cap : ℝ)
    (fallback : Allocation (Fin n)) (pos : ∀ h, 0 < (p.1.trainingStock h).length) :
    (variablePostTraining (t := t) (r := r) (m := m) pivot cap fallback).specialize p =
      postTrainingMachine (p.1.trainingToReserve (t := t) pos p.1.trainingMachine.initial).1 pivot
        (p.2,cap) (fun _ => fallback) fallback := by
  unfold variablePostTraining postTrainingMachine
  rw [Family.specialize_thenFamily]
  have move := variableTrainingToReserve_exact p (t := t) (.inl SeedMachine.start) pos
  have data : variableTrainingToReserve (t := t) (p, .inl SeedMachine.start) =
      (p.1.trainingToReserve (t := t) pos p.1.trainingMachine.initial) := move
  have works : (Family.fromMachine (reserveStageMachine r
      (⟨fun _ => 0, 0, fun _ => [], fun _ => 0, fun _ _ => 0, []⟩, fun _ => [], fun _ => ∅) fallback)
        (fun p : EnteringDrain n => variableTrainingToReserve (t := t) (p,.inl SeedMachine.start))
        (measurable_variableTrainingToReserve.comp (measurable_id.prodMk measurable_const))).specialize p =
      reserveStageMachine r (p.1.trainingToReserve (t := t) pos p.1.trainingMachine.initial).1 fallback := by
    apply TranscriptMachine.ext_fields <;> try rfl
    change variableTrainingToReserve (t := t) (p,.inl SeedMachine.start) = _
    rw [data]
    rfl
  rw [works]
  rfl

def variableFullDrain (pivot : Fin n) (cap : ℝ) (fallback : Allocation (Fin n)) :
    Family (Fin n) (EnteringDrain n) (FullDrainState n t r m) :=
  (variableTraining (t := t)).thenFamily (variablePostTraining (t := t) pivot cap fallback)
    (fun z => .inl (variableTrainingToReserve z))
    (measurable_inl.comp measurable_variableTrainingToReserve)

theorem variableFullDrain_specialize (p : EnteringDrain n) (pivot : Fin n) (cap : ℝ)
    (fallback : Allocation (Fin n)) (pos : ∀ h, 0 < (p.1.trainingStock h).length) :
    (variableFullDrain (t := t) (r := r) (m := m) pivot cap fallback).specialize p =
      p.1.fullDrainMachine pos pivot (p.2,cap) (fun _ => fallback) fallback := by
  unfold variableFullDrain fullDrainMachine
  rw [Family.specialize_thenFamily, variableTraining_specialize,
    variablePostTraining_specialize p pivot cap fallback pos]
  have handoff : (fun s : TrainingStage n t =>
      (Sum.inl (variableTrainingToReserve (p,s)) : ReserveStage n ⊕ CouponStage n r m)) =
      (fun s => .inl (p.1.trainingToReserve pos s)) := by
    funext s
    rw [variableTrainingToReserve_exact p s pos]
  congr 1

def variableFullOutput (pivot : Fin n) (cap : ℝ) (z : EnteringDrain n × FullDrainState n t r m) :
    Option (DrainOutput n) :=
  let postTraining := z.2.elim (fun s => Sum.inl (variableTrainingToReserve (z.1,s))) id
  couponStageOutput m (postTraining.elim (fun s => variableReserveToCoupon pivot cap (z.1,s)) id)

theorem variableFullOutput_exact (p : EnteringDrain n) (pivot : Fin n) (cap : ℝ)
    (s : FullDrainState n t r m) (pos : ∀ h, 0 < (p.1.trainingStock h).length) :
    variableFullOutput pivot cap (p,s) = p.1.fullDrainReadout pos pivot (p.2,cap) s := by
  rcases s with s | (s | s)
  · unfold variableFullOutput fullDrainReadout
    dsimp only [Sum.elim_inl]
    rw [variableTrainingToReserve_exact p s pos]
    rfl
  · rfl
  · rfl

theorem measurable_variableFullOutput (pivot : Fin n) (cap : ℝ) :
    Measurable (variableFullOutput (n := n) (t := t) (r := r) (m := m) pivot cap) := by
  let P := EnteringDrain n
  let A := TrainingStage n t
  let B := ReserveStage n
  let C := CouponStage n r m
  let outer := MeasurableEquiv.prodSumDistrib P A (B ⊕ C)
  let inner := MeasurableEquiv.prodSumDistrib P B C
  have trained : Measurable (fun z : P × A =>
      couponStageOutput m (variableReserveToCoupon (r := r) pivot cap (z.1,variableTrainingToReserve z))) :=
    (measurable_couponStageOutput m).comp ((measurable_variableReserveToCoupon pivot cap).comp
      (measurable_fst.prodMk measurable_variableTrainingToReserve))
  have reserved : Measurable (fun z : P × B =>
      couponStageOutput m (variableReserveToCoupon (r := r) pivot cap z)) :=
    (measurable_couponStageOutput m).comp (measurable_variableReserveToCoupon pivot cap)
  have coupon : Measurable (fun z : P × C => couponStageOutput m z.2) :=
    (measurable_couponStageOutput m).comp measurable_snd
  convert (trained.sumElim ((reserved.sumElim coupon).comp inner.measurable)).comp outer.measurable using 1
  funext z
  rcases z with ⟨_,_ | (_ | _)⟩ <;> rfl

end
end Cake.Cubic.DrainTrialInput
