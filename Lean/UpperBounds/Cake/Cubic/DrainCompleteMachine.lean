import Cake.Cubic.DrainTrialObservedBorel
import Cake.Cubic.DrainSeedBlocks
import Cake.Cubic.MachineComposeExecution

/-! The staged drain reveals each independent seed block only after the
preceding queries and decisions. A failed reserve check stops before any
coupon seed is revealed. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

abbrev CarrySeedState (P : Type*) := P × SeedMachine.Register

def carrySeedMachine {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P] (count : ℕ)
    (initial : P) (active : P → Bool) (activeMeas : Measurable active) (fallback : Allocation ι) :
    TranscriptMachine ι (CarrySeedState P) where
  initial := (initial, SeedMachine.start)
  instruction s := if active s.1 then (SeedMachine.machine count fallback).instruction s.2 else Instruction.finish
  instructionMeasurable := by
    exact ((SeedMachine.machine count fallback).instructionMeasurable.comp measurable_snd).ite
      (measurableSet_eq_fun (activeMeas.comp measurable_fst) measurable_const) measurable_const
  receive p := (p.1.1, (SeedMachine.machine count fallback).receive (p.1.2, p.2))
  receiveMeasurable := measurable_fst.fst.prodMk ((SeedMachine.machine count fallback).receiveMeasurable.comp
    (measurable_fst.snd.prodMk measurable_snd))
  allocation := fun _ => fallback

theorem carrySeed_prefix {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]
    (count : ℕ) (initial : P) (active : P → Bool) (meas : Measurable active) (on : active initial = true)
    (fallback : Allocation ι) {v : ι → Valuation} (π : ReplyPolicy v) (tape : RandomTape) {j : ℕ} (pos : j ≤ count) :
    let M := carrySeedMachine count initial active meas fallback
    ∃ reg, M.decode (M.compile.state π tape j) = (initial,reg) ∧ reg.1 = j ∧ ∀ k < j, reg.2 k = tape k := by
  let M := carrySeedMachine count initial active meas fallback
  change ∃ reg, M.decode (M.compile.state π tape j) = (initial,reg) ∧ reg.1 = j ∧ ∀ k < j, reg.2 k = tape k
  induction j with
  | zero => exact ⟨SeedMachine.start,rfl,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    obtain ⟨reg, decoded, atTime, draws⟩ := ih (by omega)
    let hist := M.compile.state π tape j
    have eq : M.decode hist = (initial,reg) := decoded
    have drawsNext : M.compile.command hist = Instruction.draw := by
      change M.instruction (M.decode hist) = Instruction.draw
      rw [eq]
      have early : reg.1 < count := by omega
      simp [M, carrySeedMachine, SeedMachine.machine, on, early]
    have next : M.compile.state π tape (j+1) = hist.push (.inr (tape j)) := by
      rw [RandomProtocol.state, RandomProtocol.advance, drawsNext]
      rfl
    refine ⟨SeedMachine.record reg (tape j), ?_, ?_, ?_⟩
    · rw [next, M.decode_push, eq]
      rfl
    · simp [SeedMachine.record, atTime]
    · intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with prev | last
      · simp [SeedMachine.record, atTime, ne_of_lt prev, draws k prev]
      · simp [SeedMachine.record, atTime, last]

theorem carrySeed_notStopped {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]
    (count : ℕ) (initial : P) (active : P → Bool) (meas : Measurable active) (on : active initial = true)
    (fallback : Allocation ι) {v : ι → Valuation} (π : ReplyPolicy v) (tape : RandomTape) {j : ℕ} (early : j < count) :
    ¬ (carrySeedMachine count initial active meas fallback).compile.stopped π tape j := by
  obtain ⟨reg, recorded, atTime, _⟩ := carrySeed_prefix count initial active meas on fallback π tape early.le
  intro stopped
  change (carrySeedMachine count initial active meas fallback).instruction
    ((carrySeedMachine count initial active meas fallback).decode _) = Instruction.finish at stopped
  rw [recorded] at stopped
  simp [carrySeedMachine, SeedMachine.machine, on, atTime, early, Instruction.draw, Instruction.finish] at stopped

namespace DrainTrialInput

variable {n t r m : ℕ} (D : DrainTrialInput n)

abbrev fullDrainQueryCap (n t m : ℕ) : ℕ := n*(t*(n+1)) + n*(m*(2*(n+1)))

local instance stageNatTags : MeasurableSpace (Finset ℕ) := ⊤

abbrev TrainingStage (n t : ℕ) := SeededState (n*(t+t)) (DrainStockChart n)
abbrev ReserveStage (n : ℕ) := CarrySeedState (DrainCouponSetup.BeforeReserve n)
abbrev CouponData (n r : ℕ) := Option (DrainCouponData n r)
abbrev CouponSeed (n m : ℕ) := Fin (n*m+n*m) → UnitPoint
abbrev CouponReplay (n r m : ℕ) := ReplayState (CouponData n r × CouponSeed n m)
abbrev CouponStage (n r m : ℕ) := CarrySeedState (CouponData n r) ⊕ CouponReplay n r m

def trainingStageOutput (s : TrainingStage n t) : Fin n → Fin t → IndexedSample n :=
  SeededState.output (fun p => trainingRead p.1 p.2) D.trainingStock (fun _ _ => ⟨0,0,([],[])⟩) s

theorem measurable_trainingStageOutput : Measurable (D.trainingStageOutput (t := t)) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation borel_trainingRead)).comp
    (SeededState.measurable_replay D.trainingStock)

def trainingToReserve (nonempty : ∀ h, 0 < (D.trainingStock h).length) (s : TrainingStage n t) : ReserveStage n :=
  (D.pureBeforeReserve (D.observedTraining nonempty (D.trainingStageOutput s)), SeedMachine.start)

theorem measurable_trainingToReserve (nonempty : ∀ h, 0 < (D.trainingStock h).length) :
    Measurable (D.trainingToReserve (t := t) nonempty) :=
  ((measurable_observedBeforeReserve nonempty).comp (D.measurable_trainingStageOutput (t := t))).prodMk measurable_const

def decodeReserveSeeds (reg : SeedMachine.Register) : DrainReserve.ReserveSeeds n r :=
  fun h j => reg.2 (finProdFinEquiv (h,j)).val

private theorem measurable_decodeReserveSeeds : Measurable (decodeReserveSeeds (n := n) (r := r)) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp measurable_snd))

def storedReservation (s : ReserveStage n) : DrainReserve.ReserveCharts n r :=
  DrainReserve.seededChartsFromLists s.1.2.1 s.1.2.2 (decodeReserveSeeds s.2)

theorem measurable_storedReservation : Measurable (storedReservation (n := n) (r := r)) :=
  DrainReserve.measurable_seededChartsFromLists.comp (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.prodMk (measurable_decodeReserveSeeds.comp measurable_snd)))

def checkedReservation (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) (s : ReserveStage n) : CouponData n r :=
  let reservation : DrainReserve.ReserveCharts n r := storedReservation s
  if DrainCouponSetup.reserveWithin normalization.1 normalization.2 reservation then
    some (s.1.1.couponData reservation pivot)
  else none

theorem measurable_checkedReservation (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) :
    Measurable (checkedReservation (r := r) pivot normalization) := by
  classical
  have pass : MeasurableSet {s : ReserveStage n |
      DrainCouponSetup.reserveWithin normalization.1 normalization.2 (storedReservation (r := r) s)} :=
    DrainCouponSetup.measurableSet_reserveWithin.preimage
      (measurable_const.prodMk (measurable_storedReservation (r := r)))
  have yes := measurable_option_some.comp ((DrainCouponSetup.measurable_couponData pivot).comp
    (measurable_fst.fst.prodMk (measurable_storedReservation (r := r))))
  exact @Measurable.ite _ _ _ _ _ _
    (fun s : ReserveStage n => DrainCouponSetup.reserveWithin normalization.1 normalization.2
      (storedReservation (r := r) s)) (fun _ => inferInstance) pass yes
    (measurable_const (a := (none : CouponData n r)))

variable [NeZero r]

def couponRead (m : ℕ) (p : CouponData n r × CouponSeed n m) :
    Dialogue (Fin n) (Option (DrainOutput n)) :=
  p.1.elim (.ret none) (fun data => data.continuation m p.2)

theorem borel_couponRead (m : ℕ) : BorelFamily (couponRead (n := n) (r := r) m) := by
  have yes : BorelFamily (fun p : CouponSeed n m × DrainCouponData n r => p.2.continuation m p.1) :=
    (DrainCouponData.borel_continuation m).comp (measurable_snd.prodMk measurable_fst)
  have no : BorelFamily (fun _ : CouponSeed n m => Dialogue.ret (ι := Fin n) (none : Option (DrainOutput n))) :=
    BorelFamily.ret measurable_const
  exact (borel_option_cases yes no).comp (measurable_snd.prodMk measurable_fst)

def afterCouponSeeds (reg : CarrySeedState (CouponData n r)) : CouponReplay n r m :=
  ReplayState.start (reg.1, SeedMachine.tapePrefix (n*m+n*m) reg.2.2)

omit [NeZero r] in
theorem measurable_afterCouponSeeds : Measurable (afterCouponSeeds (n := n) (r := r) (m := m)) :=
  ReplayState.measurable_start.comp (measurable_fst.prodMk
    ((SeedMachine.measurable_tapePrefix (n*m+n*m)).comp measurable_snd.snd))

def couponStageMachine (m : ℕ) (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n)) :
    TranscriptMachine (Fin n) (CouponStage n r m) :=
  (carrySeedMachine (n*m+n*m) (none : CouponData n r) Option.isSome measurable_option_isSome fallback).thenMachine
    (transcriptMachine (couponRead m) (borel_couponRead m) (none, fun _ => ⟨0, by simp⟩) render fallback)
    afterCouponSeeds measurable_afterCouponSeeds

def reserveToCoupon (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) (s : ReserveStage n) : CouponStage n r m :=
  .inl (checkedReservation pivot normalization s, SeedMachine.start)

theorem measurable_reserveToCoupon (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) :
    Measurable (reserveToCoupon (r := r) (m := m) pivot normalization) :=
  measurable_inl.comp ((measurable_checkedReservation pivot normalization).prodMk measurable_const)

abbrev FullDrainState (n t r m : ℕ) := TrainingStage n t ⊕ (ReserveStage n ⊕ CouponStage n r m)

omit [NeZero r] in
def reserveStageMachine (r : ℕ) (initial : DrainCouponSetup.BeforeReserve n) (fallback : Allocation (Fin n)) :
    TranscriptMachine (Fin n) (ReserveStage n) :=
  carrySeedMachine (n*r) initial (fun _ => true) measurable_const fallback

def postTrainingMachine (initial : DrainCouponSetup.BeforeReserve n) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) (render : Option (DrainOutput n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) : TranscriptMachine (Fin n) (ReserveStage n ⊕ CouponStage n r m) :=
  (reserveStageMachine r initial fallback).thenMachine (couponStageMachine (r := r) m render fallback)
    (reserveToCoupon pivot normalization) (measurable_reserveToCoupon pivot normalization)

def fullDrainMachine (nonempty : ∀ h, 0 < (D.trainingStock h).length) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) (render : Option (DrainOutput n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) : TranscriptMachine (Fin n) (FullDrainState n t r m) :=
  (D.trainingMachine (m := t)).thenMachine
    (postTrainingMachine (D.trainingToReserve (t := t) nonempty
      (D.trainingMachine (m := t)).initial).1 pivot normalization render fallback)
    (fun s => .inl (D.trainingToReserve nonempty s))
    (measurable_inl.comp (D.measurable_trainingToReserve nonempty))

def couponStageOutput (m : ℕ) (state : CouponStage n r m) : Option (DrainOutput n) :=
  let replay := state.elim afterCouponSeeds id
  (replay.current (couponRead m)).observation.elim id (fun _ => none)

theorem measurable_couponStageOutput (m : ℕ) : Measurable (couponStageOutput (n := n) (r := r) m) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation (borel_couponRead m))).comp
    (measurable_afterCouponSeeds.sumElim measurable_id)

def fullDrainStateOutput (state : FullDrainState n t r m) : Option (DrainOutput n) :=
  state.elim (fun _ => none) (Sum.elim (fun _ => none) (couponStageOutput m))

theorem measurable_fullDrainStateOutput : Measurable (fullDrainStateOutput (n := n) (t := t) (r := r) (m := m)) :=
  measurable_const.sumElim (measurable_const.sumElim (measurable_couponStageOutput m))

def fullDrainReadout (nonempty : ∀ h, 0 < (D.trainingStock h).length) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) (state : FullDrainState n t r m) : Option (DrainOutput n) :=
  let postTraining := state.elim (fun s => Sum.inl (D.trainingToReserve nonempty s)) id
  couponStageOutput m (postTraining.elim (reserveToCoupon pivot normalization) id)

theorem measurable_fullDrainReadout (nonempty : ∀ h, 0 < (D.trainingStock h).length) (pivot : Fin n)
    (normalization : (Fin n → ℝ) × ℝ) : Measurable (D.fullDrainReadout (t := t) (r := r) (m := m)
      nonempty pivot normalization) :=
  (measurable_couponStageOutput m).comp (((measurable_reserveToCoupon pivot normalization).sumElim measurable_id).comp
    ((measurable_inl.comp (D.measurable_trainingToReserve nonempty)).sumElim measurable_id))

end DrainTrialInput
end
end Cake.Cubic
