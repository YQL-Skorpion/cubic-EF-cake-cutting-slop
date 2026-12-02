import Cake.Cubic.DrainTrialReserveChecked
import Cake.Cubic.DrainTrialSectionProbability

/-! Condition the compiled post-training phase on its fixed reservation
boundary. Its readout has the same reserve check, and subsequently only
reads fresh coupon seeds. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Physical Set
open scoped ENNReal Classical
noncomputable section

variable {n r m : ℕ} [NeZero r]

local instance afterTrainingNatTags : MeasurableSpace (Finset ℕ) := ⊤

theorem measurableSet_readout_none {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {readout : X → Option Y} (measured : Measurable readout) : MeasurableSet {p | readout p = none} := by
  have eq : {p | readout p = none} = {p | (readout p).isSome = false} := by
    ext p
    cases readout p <;> simp
  rw [eq]
  exact measurableSet_eq_fun (measurable_option_isSome.comp measured) measurable_const

def postTrainingReadout (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ)
    (state : ReserveStage n ⊕ CouponStage n r m) : Option (DrainOutput n) :=
  couponStageOutput m (state.elim (reserveToCoupon pivot normalization) id)

theorem measurable_postTrainingReadout (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) :
    Measurable (postTrainingReadout (r := r) (m := m) pivot normalization) :=
  (measurable_couponStageOutput m).comp ((measurable_reserveToCoupon pivot normalization).sumElim measurable_id)

theorem postTrainingAfterReserve (input : DrainCouponSetup.BeforeReserve n) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) (render : Option (DrainOutput n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := reserveStageMachine r input fallback
    let N := couponStageMachine (r := r) m render fallback
    let whole := postTrainingMachine (r := r) (m := m) input pivot normalization render fallback
    let h := M.compile.state π tape (n*r)
    let s := M.decode h
    let next := N.withInitial (reserveToCoupon pivot normalization s)
    decodeReserveSeeds (n := n) (r := r) s.2 = reserveSeedsOfTape tape ∧ s.1 = input ∧
      postTrainingReadout pivot normalization (whole.decode (whole.compile.state π tape (n*r+j))) =
        couponStageOutput m (next.decode (next.compile.state (π.withPrefix h) (suffixTape (n*r) tape) j)) := by
  dsimp only
  let M := reserveStageMachine r input fallback
  let N := couponStageMachine (r := r) m render fallback
  let h := M.compile.state π tape (n*r)
  let s := M.decode h
  have no (j : ℕ) (hj : j < n*r) : ¬ M.compile.stopped π tape j :=
    carrySeed_notStopped (n*r) input (fun _ => true) measurable_const rfl fallback π tape hj
  have before := M.thenMachine_before N (reserveToCoupon pivot normalization)
    (measurable_reserveToCoupon pivot normalization) π tape (n*r) no
  obtain ⟨reg, decoded, count, reads⟩ := carrySeed_prefix (n*r) input (fun _ => true) measurable_const rfl fallback π tape le_rfl
  have eq : s = (input,reg) := decoded
  have ready : s ∈ M.finished := by
    simp [eq, M, reserveStageMachine, carrySeedMachine, SeedMachine.machine, TranscriptMachine.finished, count]
  have after := M.thenMachine_after N (reserveToCoupon pivot normalization)
    (measurable_reserveToCoupon pivot normalization) π h s ready before.2 (suffixTape (n*r) tape) j
  refine ⟨?_, congrArg Prod.fst eq, ?_⟩
  · change decodeReserveSeeds s.2 = _
    rw [eq]
    funext owner index
    exact reads _ (finProdFinEquiv (owner,index)).isLt
  · change postTrainingReadout pivot normalization
      ((M.thenMachine N (reserveToCoupon pivot normalization) (measurable_reserveToCoupon pivot normalization)).decode _) = _
    have eq := before.1
    change (postTrainingMachine (r := r) (m := m) input pivot normalization render fallback).compile.state π tape (n*r) = h at eq
    rw [RandomProtocol.state_add, eq]
    exact congrArg (couponStageOutput m) after.2.2


variable {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

/-- Starting from the actual observed training tables, reserve and coupon
errors add. The continuation's hypothesis is its uniform fixed-phase
coupon bound, including the exact selected comparison table. -/
theorem postTraining_default_failure_le [NeZero (DrainParameters.blockCount n)]
    (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j) (unit : D.u = DrainParameters.priceUnit n)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ i, (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1)
    (training : ∀ h, (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤
      DrainParameters.badTolerance / (8 * (n : ℝ)))
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (π : ReplyPolicy v) (j : ℕ)
    (couponBound : ∀ (start : ∀ h, Fin (DrainParameters.blockCount n) → BlockStart V S sv h),
      (∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
        (goodTags V S sv start h DrainParameters.endpointTolerance).card) →
      ∀ policy : ReplyPolicy v,
      let next := (couponStageMachine (r := DrainParameters.blockCount n) (DrainParameters.couponCount n)
        render fallback).withInitial (.inl (some (checkedCouponData V S sv start), SeedMachine.start))
      tapeLaw {tape | couponStageOutput (DrainParameters.couponCount n)
        (next.decode (next.compile.state policy tape j)) = none} ≤ ENNReal.ofReal (1 / 100)) :
    let whole := postTrainingMachine (r := DrainParameters.blockCount n) (m := DrainParameters.couponCount n)
      (D.pureBeforeReserve S) (D.firstBuyer V) (normalize, DrainParameters.residueCap n) render fallback
    tapeLaw {tape | postTrainingReadout (D.firstBuyer V) (normalize, DrainParameters.residueCap n)
      (whole.decode (whole.compile.state π tape (n * DrainParameters.blockCount n + j))) = none} ≤
      ENNReal.ofReal (3 / 100) := by
  let r := DrainParameters.blockCount n
  let m := DrainParameters.couponCount n
  let k := n*r
  let pivot := D.firstBuyer V
  let norm := (normalize, DrainParameters.residueCap n)
  let input := D.pureBeforeReserve S
  let M := reserveStageMachine r input fallback
  let N := couponStageMachine (r := r) m render fallback
  let whole := postTrainingMachine (r := r) (m := m) input pivot norm render fallback
  let futureFail : Set (History × RandomTape) := {z |
    postTrainingReadout pivot norm (whole.decode (whole.compile.continueFrom π z.1 z.2 j)) = none}
  have failMeas : MeasurableSet futureFail :=
    measurableSet_readout_none ((measurable_postTrainingReadout pivot norm).comp
      (whole.decode_measurable.comp (whole.compile.measurable_continueFrom π j)))
  let draw (h : History) := DrainReserve.drawStarts (r := r) (survivors V S sv)
    (fun h => by have := (survivor_count_and_value V S sv h).2.2.2; omega)
    (decodeReserveSeeds (M.decode h).2)
  have drawMeas : Measurable draw :=
    (DrainReserve.measurable_drawStarts _ _).comp (measurable_pi_lambda _ fun h =>
      measurable_pi_lambda _ fun a => (measurable_pi_apply (finProdFinEquiv (h,a)).val).comp
        (M.decode_measurable.snd.snd))
  let bad : Set (∀ h, Fin r → BlockStart V S sv h) := {start |
    ¬ (reserveAccept V S sv start normalize norm.2 ∧ ∀ h,
      (3 / 4 : ℝ) * r ≤ (goodTags V S sv start h DrainParameters.endpointTolerance).card)}
  let early := draw ⁻¹' bad
  have earlyMeas : MeasurableSet early := drawMeas bad.toFinite.measurableSet
  have earlyTape : tapeLaw {tape | M.compile.state π tape k ∈ early} ≤ ENNReal.ofReal (2 / 100) := by
    have eq (tape : RandomTape) : draw (M.compile.state π tape k) = fun h a => reserveStartsOfTape V S sv tape (h,a) := by
      have decoded := (postTrainingAfterReserve (r := r) (m := m) input pivot norm render fallback π tape j).1
      unfold draw
      rw [decoded]
      exact draws_eq_reserveStartsOfTape V S sv tape
    change tapeLaw {tape | draw (M.compile.state π tape k) ∈ bad} ≤ _
    simp_rw [eq]
    exact default_candidate_gate_tape_failure V S sv normalize nonnegative unit ratio budget training
  have conditional (tape : RandomTape) (good : M.compile.state π tape k ∉ early) :
      tapeLaw (Prod.mk (M.compile.state π tape k) ⁻¹' futureFail) ≤ ENNReal.ofReal (1 / 100) := by
    let h := M.compile.state π tape k
    let s := M.decode h
    let starts := fun h a => reserveStartsOfTape (r := r) V S sv tape (h,a)
    obtain ⟨seeds, fixed, _⟩ := postTrainingAfterReserve (r := r) (m := m) input pivot norm render fallback π tape j
    change decodeReserveSeeds s.2 = _ at seeds
    change s.1 = input at fixed
    have same : s = (input,s.2) := Prod.ext fixed rfl
    have chosen : draw h = starts := by
      unfold draw starts
      rw [seeds]
      exact draws_eq_reserveStartsOfTape V S sv tape
    have both : reserveAccept V S sv starts normalize norm.2 ∧
        ∀ h, (3 / 4 : ℝ) * r ≤ (goodTags V S sv starts h DrainParameters.endpointTolerance).card := by
      change draw h ∉ bad at good
      rw [chosen] at good
      exact not_not.mp good
    have data : checkedReservation pivot norm s = some (checkedCouponData V S sv starts) := by
      rw [same]
      exact (checkedReservation_fromTape V S sv tape normalize norm.2 s.2 seeds).trans (if_pos both.1)
    have before := M.thenMachine_before N (reserveToCoupon pivot norm) (measurable_reserveToCoupon pivot norm)
      π tape k (fun _ lt => carrySeed_notStopped k input (fun _ => true) measurable_const rfl fallback π tape lt)
    have ready : s ∈ M.finished := by
      obtain ⟨reg, eq, count, _⟩ := carrySeed_prefix k input (fun _ => true) measurable_const rfl fallback π tape le_rfl
      change s = (input,reg) at eq
      simp [eq, M, reserveStageMachine, carrySeedMachine, SeedMachine.machine, TranscriptMachine.finished, count, k]
    let next := N.withInitial (.inl (some (checkedCouponData V S sv starts), SeedMachine.start))
    have eq : Prod.mk h ⁻¹' futureFail =
        {tape | couponStageOutput m (next.decode (next.compile.state (π.withPrefix h) tape j)) = none} := by
      ext fresh
      have path := M.thenMachine_after N (reserveToCoupon pivot norm) (measurable_reserveToCoupon pivot norm)
        π h s ready before.2 fresh j
      have hn : reserveToCoupon (m := m) pivot norm s = (.inl (some (checkedCouponData V S sv starts), SeedMachine.start)) := by
        simp [reserveToCoupon, data]
      change postTrainingReadout pivot norm (whole.decode (whole.compile.continueFrom π h fresh j)) = none ↔ _
      have reads := congrArg (couponStageOutput m) path.2.2
      have outputs : postTrainingReadout pivot norm (whole.decode (whole.compile.continueFrom π h fresh j)) =
          couponStageOutput m (next.decode (next.compile.state (π.withPrefix h) fresh j)) := by
        simpa only [postTrainingReadout, TranscriptMachine.rightState, hn, next, whole,
          postTrainingMachine, M, N] using reads
      rw [outputs]
      rfl
    change tapeLaw (Prod.mk h ⁻¹' futureFail) ≤ _
    rw [eq]
    exact couponBound starts both.2 (π.withPrefix h)
  have total := M.compile.fixed_stage_failure_le π k failMeas earlyMeas conditional
  have path : {tape | postTrainingReadout pivot norm
      (whole.decode (whole.compile.state π tape (k+j))) = none} =
      {tape | (M.compile.state π tape k,suffixTape k tape) ∈ futureFail} := by
    ext tape
    have same := (M.thenMachine_before N (reserveToCoupon pivot norm) (measurable_reserveToCoupon pivot norm)
      π tape k (fun _ lt => carrySeed_notStopped k input (fun _ => true) measurable_const rfl fallback π tape lt)).1
    have eq : whole.compile.state π tape k = M.compile.state π tape k := same
    change postTrainingReadout pivot norm (whole.decode (whole.compile.state π tape (k+j))) = none ↔
      postTrainingReadout pivot norm (whole.decode (whole.compile.continueFrom π (M.compile.state π tape k)
        (suffixTape k tape) j)) = none
    rw [RandomProtocol.state_add, eq]
    rfl
  change tapeLaw {tape | postTrainingReadout pivot norm
    (whole.decode (whole.compile.state π tape (k+j))) = none} ≤ _
  rw [path]
  exact total.trans ((add_le_add_left earlyTape _).trans_eq (by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num))

end

end Cake.Cubic.DrainTrialInput
