import Cake.Cubic.DrainTrialAfterTrainingProbability
import Cake.Cubic.DrainTrialCouponStageProbability
import Cake.Cubic.DrainTrainingGate
import Cake.Cubic.DrainStageHandoff

/-! The complete staged fixed-input drain fails with probability at most
its early training error plus the three one-percent reserve/coupon errors.
Conditioning is at the actual end of the training transcript. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Dialogue Set Finset
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n t : ℕ} {D : DrainTrialInput n} {v : Fin n → Valuation} (V : D.Valid v)
  [NeZero (DrainParameters.blockCount n)]

local instance fixedProbabilityNatTags : MeasurableSpace (Finset ℕ) := ⊤

abbrev defaultDrainHorizon (n t : ℕ) :=
  trainingHorizon n t + n * DrainParameters.blockCount n + couponHorizon n (DrainParameters.couponCount n)

set_option maxHeartbeats 3000000 in
theorem fixedDrain_failure_le
    (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j) (unit : D.u = DrainParameters.priceUnit n)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ (S : D.SampleInput (fun _ => Fin t)) (sv : S.Valid (v := v)) i,
      (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (π : ReplyPolicy v) :
    let whole := D.fullDrainMachine (t := t) (r := DrainParameters.blockCount n) (m := DrainParameters.couponCount n)
      (D.trainingStock_positive V) (D.firstBuyer V) (normalize, DrainParameters.residueCap n) render fallback
    tapeLaw {tape | D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V)
      (normalize, DrainParameters.residueCap n)
      (whole.decode (whole.compile.state π tape (defaultDrainHorizon n t))) = none} ≤
      tapeLaw (D.missesTraining (m := t) V π (ENNReal.ofReal DrainParameters.badTolerance)) + ENNReal.ofReal (3 / 100) := by
  let r := DrainParameters.blockCount n
  let m := DrainParameters.couponCount n
  let pivot := D.firstBuyer V
  let norm := (normalize, DrainParameters.residueCap n)
  let whole := D.fullDrainMachine (t := t) (r := r) (m := m)
    (D.trainingStock_positive V) pivot norm render fallback
  let M := D.trainingMachine (m := t)
  let bound := trainingHorizon n t
  let horizon := defaultDrainHorizon n t
  let ε := ENNReal.ofReal DrainParameters.badTolerance
  let failed : Set RandomTape := {tape | D.fullDrainReadout (D.trainingStock_positive V) pivot norm
    (whole.decode (whole.compile.state π tape horizon)) = none}
  let early := D.missesTraining (m := t) V π ε
  let late : Set (History × RandomTape) := {p | D.fullDrainReadout (D.trainingStock_positive V) pivot norm
    (whole.decode (whole.compile.continueFrom π p.1 p.2 (horizon-p.1.1))) = none}
  let good := (trainingReadoutAt (m := t) D) ⁻¹' (observedBad V ε)ᶜ
  have goodMeas : MeasurableSet good :=
    (measurable_trainingReadoutAt D) (measurableSet_observedBad V ε).compl
  have futureMeas : Measurable (fun p : History × RandomTape => whole.compile.continueFrom π p.1 p.2 (horizon-p.1.1)) := by
    have gen : Measurable (fun z : ℕ × (History × RandomTape) => whole.compile.continueFrom π z.2.1 z.2.2 z.1) :=
      measurable_from_prod_countable_right (fun j => whole.compile.measurable_continueFrom π j)
    exact gen.comp (((measurable_of_countable (fun k : ℕ => horizon-k)).comp measurable_fst.fst).prodMk measurable_id)
  have lateMeas : MeasurableSet late :=
    measurableSet_readout_none ((D.measurable_fullDrainReadout (D.trainingStock_positive V) pivot norm).comp
      (whole.decode_measurable.comp futureMeas))
  have readAt (tape : RandomTape) (k : ℕ) (hk : k ≤ bound)
      (atFinish : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
      trainingReadoutAt (m := t) D (M.compile.state π tape k) = D.trainingOutput π tape := by
    have stop := (M.compile.atFirstStop_iff π tape k).mp atFinish |>.1
    rw [← M.compile.state_freeze π tape hk stop]
    exact trainingReadoutAt_eq π tape
  have measuredGood (k : ℕ) (hk : k ≤ bound) (tape : RandomTape)
      (atFinish : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
      tape ∉ early ↔ M.compile.state π tape k ∈ good := by
    change tape ∉ D.missesTraining V π ε ↔
      trainingReadoutAt (m := t) D (M.compile.state π tape k) ∉ observedBad V ε
    rw [missesTraining_eq_observedBad V π ε, readAt tape k hk atFinish]
    rfl
  have conditional (k : ℕ) (hk : k ≤ bound) (tape : RandomTape)
      (atFinish : M.compile.state π tape k ∈ M.compile.atFirstStop k) (he : tape ∉ early) :
      tapeLaw (Prod.mk (M.compile.state π tape k) ⁻¹' late) ≤ ENNReal.ofReal (3 / 100) := by
    let h := M.compile.state π tape k
    let st := M.decode h
    let out := D.trainingOutput (m := t) π tape
    let S := D.observedTraining (D.trainingStock_positive V) out
    let sv := D.observedTraining_valid (m := t) V π tape
    have certificate : S.Valid (v := v) := sv
    have trainingGood : out ∉ observedBad V ε := by
      change tape ∉ D.missesTraining V π ε at he
      rwa [missesTraining_eq_observedBad V π ε] at he
    have training (h : Fin n) : (∑ g ∈ survivors V S certificate h, scaledBad V S certificate h g) ≤
        DrainParameters.badTolerance / (8 * (n : ℝ)) :=
      goodObserved_mass V DrainParameters.badTolerance (by norm_num [DrainParameters.badTolerance]) out
        certificate trainingGood h
    let base := postTrainingMachine (r := r) (m := m)
      (D.trainingToReserve (D.trainingStock_positive V) M.initial).1 pivot norm render fallback
    let handoff (x : TrainingStage n t) : ReserveStage n ⊕ CouponStage n r m :=
      Sum.inl (D.trainingToReserve (D.trainingStock_positive V) x)
    have handoffMeas : Measurable handoff := measurable_inl.comp
      (D.measurable_trainingToReserve (D.trainingStock_positive V))
    have ready : st ∈ M.finished := atFinish.2
    have before := M.thenMachine_before base handoff handoffMeas π tape k
      ((M.compile.atFirstStop_iff π tape k).mp atFinish).2
    have inputEq : D.trainingToReserve (D.trainingStock_positive V) st = (D.pureBeforeReserve S, SeedMachine.start) := by
      change (D.pureBeforeReserve (D.observedTraining (D.trainingStock_positive V)
        (trainingReadoutAt (m := t) D h)), SeedMachine.start) = _
      rw [readAt tape k hk atFinish]
    let tail := postTrainingMachine (r := r) (m := m) (D.pureBeforeReserve S) pivot norm render fallback
    have tailEq : base.withInitial (handoff st) = tail := by
      simp only [handoff, inputEq, base, tail, postTrainingMachine, reserveStageMachine,
        carrySeedMachine, TranscriptMachine.withInitial, TranscriptMachine.thenMachine, TranscriptMachine.finished]
    let j := horizon - k - n*r
    have time : horizon - k = n*r+j := by dsimp [j, horizon, defaultDrainHorizon, r]; omega
    have enough : couponHorizon n m ≤ j := by
      change k ≤ trainingHorizon n t at hk
      dsimp [j, horizon, defaultDrainHorizon, m, r]
      omega
    have eventEq : Prod.mk h ⁻¹' late = {u | postTrainingReadout pivot norm
        (tail.decode (tail.compile.state (π.withPrefix h) u (n*r+j))) = none} := by
      ext u
      have eq := M.thenMachine_after base handoff handoffMeas π h st ready before.2 u (n*r+j)
      rw [tailEq] at eq
      have count : h.1 = k := atFinish.1
      change D.fullDrainReadout (D.trainingStock_positive V) pivot norm
        (whole.decode (whole.compile.continueFrom π h u (horizon-h.1))) = none ↔ _
      rw [count, time]
      have reads := congrArg (postTrainingReadout pivot norm) eq.2.2
      have outputs : D.fullDrainReadout (D.trainingStock_positive V) pivot norm
          (whole.decode (whole.compile.continueFrom π h u (n*r+j))) =
          postTrainingReadout pivot norm (tail.decode (tail.compile.state (π.withPrefix h) u (n*r+j))) := by
        simpa only [postTrainingReadout, fullDrainReadout, TranscriptMachine.rightState, handoff, whole,
          fullDrainMachine, base, M] using reads
      rw [outputs]
      rfl
    change tapeLaw (Prod.mk h ⁻¹' late) ≤ _
    rw [eventEq]
    exact postTraining_default_failure_le V S certificate normalize nonnegative unit ratio (budget S certificate)
      training render fallback (π.withPrefix h) j (fun start good policy =>
        couponStage_default_failure_le V S certificate start m render fallback good policy enough rfl)
  have path : ∀ tape ∈ failed, tape ∈ early ∨ ∃ k ≤ bound,
      M.compile.state π tape k ∈ M.compile.atFirstStop k ∧ (M.compile.state π tape k, suffixTape k tape) ∈ late := by
    intro tape hf
    let k := D.trainingEnd (t := t) V π tape
    have hk := D.trainingEnd_le (t := t) V π tape
    have atFinish : M.compile.state π tape k ∈ M.compile.atFirstStop k :=
      (M.compile.atFirstStop_iff π tape _).mpr ⟨D.trainingEnd_stopped (t := t) V π tape,
        fun _ hj => D.trainingEnd_earliest (t := t) V π tape hj⟩
    have before := (D.fullDrain_training_prefix V π tape norm render fallback (t := t) (r := r) (m := m)).1
    refine Or.inr ⟨k, hk, atFinish, ?_⟩
    have clock : k + (horizon - k) = horizon := by dsimp [horizon, defaultDrainHorizon]; omega
    have count := atFinish.1
    change D.fullDrainReadout (D.trainingStock_positive V) pivot norm
      (whole.decode (whole.compile.continueFrom π (M.compile.state π tape k) (suffixTape k tape)
        (horizon - (M.compile.state π tape k).1))) = none
    rw [count]
    change whole.compile.state π tape k = M.compile.state π tape k at before
    have ev := whole.compile.state_add π tape k (horizon-k)
    change whole.compile.state π tape (k+(horizon-k)) = whole.compile.continueFrom π
      (whole.compile.state π tape k) (suffixTape k tape) (horizon-k) at ev
    rw [← before, ← ev, clock]
    exact hf
  exact M.compile.handoff_failure_le π bound early failed late lateMeas good goodMeas path conditional measuredGood


/-- Fixed uniform constants give a four-percent complete trial failure
bound, including measured training, the reserve gate and the coupon cap. -/
theorem exists_default_fixedDrain_probability :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ) (D : DrainTrialInput n) (v : Fin n → Valuation) (V : D.Valid v)
        [NeZero (DrainParameters.blockCount n)] (normalize : Fin n → ℝ),
      (∀ j, 0 ≤ normalize j) → D.u = DrainParameters.priceUnit n →
      (∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i) →
      (∀ (S : D.SampleInput (fun _ => Fin (C*n))) (sv : S.Valid (v := v)) i,
        (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1) →
      ∀ (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))
        (π : ReplyPolicy v),
      let whole := D.fullDrainMachine (t := C*n) (r := DrainParameters.blockCount n)
        (m := DrainParameters.couponCount n) (D.trainingStock_positive V) (D.firstBuyer V)
        (normalize, DrainParameters.residueCap n) render fallback
      tapeLaw {tape | D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V)
        (normalize, DrainParameters.residueCap n)
        (whole.decode (whole.compile.state π tape (defaultDrainHorizon n (C*n)))) = none} ≤ ENNReal.ofReal (4 / 100) := by
  obtain ⟨C, pos, learned⟩ := allCenterTraining_rate 16 DrainParameters.good_block_constants.1
  refine ⟨C, pos, ?_⟩
  intro n D v V _ normalize nonnegative unit ratio budget render fallback π
  have training := learned n D v V π
  have update : (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (16*n) ≤ ENNReal.ofReal (1 / 100) := by
    have eq : ENNReal.ofReal ((n : ℝ) * (2⁻¹ : ℝ) ^ (16*n)) =
        (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (16*n) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num
    rw [← eq]
    exact ENNReal.ofReal_le_ofReal (DrainParameters.linear_trials_error V.population)
  have boundTrial := fixedDrain_failure_le V normalize nonnegative unit ratio budget render fallback π
  refine boundTrial.trans ?_
  have sum : ENNReal.ofReal (1 / 100) + ENNReal.ofReal (3 / 100) = ENNReal.ofReal (4 / 100) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [← sum]
  exact add_le_add_left (training.trans update) _

end

end Cake.Cubic.DrainTrialInput
