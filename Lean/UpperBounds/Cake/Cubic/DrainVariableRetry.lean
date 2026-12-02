import Cake.Cubic.DrainVariableMachine
import Cake.Cubic.LegalTraceExecution

/-! An accepted measured drain has a verified physical output and retains
the market chosen in the public prefix across every discarded attempt. -/

namespace Cake.Cubic.TranscriptMachine

open MeasureTheory Set NearCubic
noncomputable section

variable {I S : Type*} [MeasurableSpace I] [MeasurableSpace S]

theorem reachable_hasTrace (M : TranscriptMachine I S) {v : I → Valuation} {s : S}
    (reached : M.Reachable v s) : ∃ h, M.compile.LegalTrace v h ∧ M.decode h = s := by
  induction reached with
  | initial => exact ⟨History.empty,.start,rfl⟩
  | @draw s _ cmd u ih =>
    obtain ⟨h,legal,eq⟩ := ih
    refine ⟨h.push (.inr u),.draw legal ?_ u,?_⟩
    · change M.instruction (M.decode h) = _
      rwa [eq]
    · rw [M.decode_push,eq]
  | @ask s q _ cmd a reply ih =>
    obtain ⟨h,legal,eq⟩ := ih
    refine ⟨h.push (.inl a),.ask legal ?_ a reply,?_⟩
    · change M.instruction (M.decode h) = _
      rwa [eq]
    · rw [M.decode_push,eq]

theorem CappedTrial.ext_fields {A B : CappedTrial I S} (machine : A.machine = B.machine)
    (accepts : A.accepts = B.accepts) (length : A.windowTail = B.windowTail) : A = B := by
  cases A
  cases B
  cases machine
  cases accepts
  cases length
  rfl

end
end Cake.Cubic.TranscriptMachine

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open TranscriptMachine
open scoped ENNReal Classical
noncomputable section

variable {n t : ℕ} [NeZero (DrainParameters.blockCount n)]

set_option synthInstance.maxSize 512

local instance weightedDrainTags : MeasurableSpace (Finset ℕ) := ⊤

abbrev DefaultDrainState (n t : ℕ) :=
  FullDrainState n t (DrainParameters.blockCount n) (DrainParameters.couponCount n)

abbrev VariableDrainState (n t : ℕ) := EnteringDrain n × CappedTrial.RetryState (DefaultDrainState n t)

def variableDrainAccepts (pivot : Fin n) : Set (EnteringDrain n × DefaultDrainState n t) :=
  {z | (variableFullOutput pivot (DrainParameters.residueCap n) z).isSome}

theorem measurable_variableDrainAccepts (pivot : Fin n) :
    MeasurableSet (variableDrainAccepts (t := t) pivot) :=
  (measurable_option_isSome.comp (measurable_variableFullOutput pivot (DrainParameters.residueCap n)))
    (measurableSet_singleton true)

def variableDrainFamily (pivot : Fin n) (fallback : Allocation (Fin n)) :
    Family (Fin n) (EnteringDrain n) (DefaultDrainState n t) :=
  variableFullDrain pivot (DrainParameters.residueCap n) fallback

def variableDrainRetryFamily (pivot : Fin n) (fallback : Allocation (Fin n)) :
    Family (Fin n) (EnteringDrain n) (CappedTrial.RetryState (DefaultDrainState n t)) :=
  (variableDrainFamily pivot fallback).retryFamily (variableDrainAccepts pivot) (measurable_variableDrainAccepts pivot)
    (defaultDrainHorizon n t-1) fallback

def variableDrainRetry (pivot : Fin n) (fallback : Allocation (Fin n)) (p : EnteringDrain n) :
    TranscriptMachine (Fin n) (VariableDrainState n t) :=
  (variableDrainRetryFamily pivot fallback).machine p

def variableDrainResult (pivot : Fin n) (s : VariableDrainState n t) :
    Option (DrainOutput n) :=
  s.2.elim (fun _ => none) (fun x => variableFullOutput pivot (DrainParameters.residueCap n) (s.1,x))

theorem measurable_variableDrainResult (pivot : Fin n) :
    Measurable (variableDrainResult (t := t) pivot) := by
  let S := DefaultDrainState n t
  let e := MeasurableEquiv.prodSumDistrib (EnteringDrain n) (ℕ × S) S
  have none : Measurable (fun _ : EnteringDrain n × (ℕ × S) => (none : Option (DrainOutput n))) :=
    measurable_const
  convert (none.sumElim (measurable_variableFullOutput pivot (DrainParameters.residueCap n))).comp
    e.measurable using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

theorem variableDrainRetry_specialize (p : EnteringDrain n) (pivot : Fin n) (fallback : Allocation (Fin n))
    (pos : ∀ h, 0 < (p.1.trainingStock h).length) :
    (variableDrainRetryFamily (t := t) pivot fallback).specialize p =
      (fixedDrainTrial (t := t) pos pivot p.2 fallback).retry fallback := by
  have mEq : (variableDrainFamily (t := t) pivot fallback).specialize p =
      (fixedDrainTrial (t := t) pos pivot p.2 fallback).machine :=
    variableFullDrain_specialize p pivot (DrainParameters.residueCap n) fallback pos
  have goodEq : Prod.mk p ⁻¹' variableDrainAccepts (t := t) pivot =
      (fixedDrainTrial (t := t) pos pivot p.2 fallback).accepts := by
    ext s
    change (variableFullOutput pivot (DrainParameters.residueCap n) (p,s)).isSome = true ↔
      (p.1.fullDrainReadout pos pivot (p.2,DrainParameters.residueCap n) s).isSome = true
    rw [variableFullOutput_exact p pivot _ s pos]
  unfold variableDrainRetryFamily
  rw [Family.specialize_retryFamily]
  have TEq : (variableDrainFamily (t := t) pivot fallback).trial (variableDrainAccepts pivot)
      (measurable_variableDrainAccepts pivot) (defaultDrainHorizon n t-1) p =
      fixedDrainTrial (t := t) pos pivot p.2 fallback := by
    exact CappedTrial.ext_fields mEq goodEq rfl
  rw [TEq]

theorem variableDrainRetry_execution (p : EnteringDrain n) (pivot : Fin n) (fallback : Allocation (Fin n))
    (pos : ∀ h, 0 < (p.1.trainingStock h).length) {v : Fin n → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) (j : ℕ) :
    let R := variableDrainRetry (t := t) pivot fallback p
    let T := (fixedDrainTrial (t := t) pos pivot p.2 fallback).retry fallback
    let h := T.compile.state π tape j
    R.compile.state π tape j = h ∧ R.decode h = (p,T.decode h) := by
  have run := (variableDrainRetryFamily (t := t) pivot fallback).machine_execution p π tape j
  rw [variableDrainRetry_specialize _ _ _ pos] at run
  exact run

theorem measurable_variableDrainStart (pivot : Fin n) (fallback : Allocation (Fin n)) :
    Measurable (fun p : EnteringDrain n => (variableDrainRetry (t := t) pivot fallback p).initial) :=
  measurable_id.prodMk (variableDrainRetryFamily pivot fallback).startMeasurable

theorem variableDrain_retry_command (p : EnteringDrain n) (pivot : Fin n) (fallback : Allocation (Fin n))
    (pos : ∀ h, 0 < (p.1.trainingStock h).length) {v : Fin n → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) (j : ℕ) :
    let R := variableDrainRetry (t := t) pivot fallback p
    let T := (fixedDrainTrial (t := t) pos pivot p.2 fallback).retry fallback
    R.compile.command (R.compile.state π tape j) = T.compile.command (T.compile.state π tape j) := by
  let F := variableDrainRetryFamily (t := t) pivot fallback
  have ex := F.machine_execution p π tape j
  have res : (F.machine p).compile.command ((F.machine p).compile.state π tape j) =
      (F.specialize p).compile.command ((F.specialize p).compile.state π tape j) := by
    rw [ex.1]
    change F.action ((F.machine p).decode ((F.specialize p).compile.state π tape j)) = _
    rw [ex.2]
    rfl
  change (F.machine p).compile.command ((F.machine p).compile.state π tape j) = _
  rw [res, variableDrainRetry_specialize p pivot fallback pos]

theorem variableDrain_retry_budget {p : EnteringDrain n} {v : Fin n → Valuation} (V : p.1.Valid v) (C : ℕ)
    (fallback : Allocation (Fin n))
    (uniform : ∀ π : ReplyPolicy v,
      let T := fixedDrainTrial (t := C*n) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback
      tapeLaw {tape | p.1.fullDrainReadout (p.1.trainingStock_positive V) (p.1.firstBuyer V)
        (p.2, DrainParameters.residueCap n)
        (T.machine.decode (T.machine.compile.state π tape (defaultDrainHorizon n (C*n)))) = none} ≤
        ENNReal.ofReal (4 / 100)) (π : ReplyPolicy v) :
    let R := variableDrainRetry (t := C*n) (p.1.firstBuyer V) fallback p
    (∀ᵐ tape ∂tapeLaw, ∃ j, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤ (((8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
  let T := (fixedDrainTrial (t := C*n) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback).retry fallback
  have bound := fixedDrainTrial_retry_budget V C p.2 fallback uniform π
  have tag := variableDrain_retry_command (t := C*n) p (p.1.firstBuyer V) fallback (p.1.trainingStock_positive V) π
  constructor
  · filter_upwards [bound.1] with tape ⟨j,stops⟩
    exact ⟨j,(tag tape j).trans stops⟩
  · change (∫⁻ tape, (variableDrainRetry (t := C*n) (p.1.firstBuyer V) fallback p).compile.totalQueries π tape
        ∂tapeLaw) ≤ _
    refine (lintegral_congr (fun tape => ?_)).le.trans bound.2
    change _ = T.compile.totalQueries π tape
    unfold RandomProtocol.totalQueries
    congr 1 with j
    rw [tag tape j]

theorem fixedDrainAccepted_certified {p : EnteringDrain n} {v : Fin n → Valuation} (V : p.1.Valid v)
    (fallback : Allocation (Fin n)) (nonnegative : ∀ i, 0 ≤ p.2 i) {s : DefaultDrainState n t}
    (reach : (fixedDrainTrial (t := t) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback).machine.Reachable v s)
    (good : s ∈ (fixedDrainTrial (t := t) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback).accepted) :
    ∃ out, variableFullOutput (p.1.firstBuyer V) (DrainParameters.residueCap n) (p,s) = some out ∧
      DrainOutputCertified (D := p.1) (v := v) out ∧
      ∀ i, p.2 i * total i out.2 ≤ DrainParameters.residueCap n := by
  let T := fixedDrainTrial (t := t) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback
  obtain ⟨h,valid,decoded⟩ := T.machine.reachable_hasTrace reach
  obtain ⟨π,tape,path⟩ := T.machine.compile.legalTrace_executable valid
  have finished : T.machine.compile.stopped π tape h.1 := by
    change T.machine.instruction (T.machine.decode (T.machine.compile.state π tape h.1)) = _
    rw [path,decoded]
    exact good.1
  let k := defaultDrainHorizon n t
  have atEnd : T.machine.compile.stopped π tape k := fixedDrainTrial_stops V p.2 fallback π tape
  have final : T.machine.decode (T.machine.compile.state π tape k) = s := by
    have same : T.machine.compile.state π tape k = T.machine.compile.state π tape h.1 := by
      rcases le_total h.1 k with early | late
      · exact T.machine.compile.state_freeze π tape early finished
      · exact (T.machine.compile.state_freeze π tape late atEnd).symm
    rw [same,path,decoded]
  have has : (p.1.fullDrainReadout (p.1.trainingStock_positive V) (p.1.firstBuyer V)
      (p.2,DrainParameters.residueCap n) s).isSome := good.2
  obtain ⟨out, eq⟩ := Option.isSome_iff_exists.mp has
  have stages : p.1.stagedDrainOutput (t := t) (r := DrainParameters.blockCount n)
      (m := DrainParameters.couponCount n) V π tape
      (p.2,DrainParameters.residueCap n) (fun _ => fallback) fallback = some out := by
    unfold stagedDrainOutput
    change p.1.fullDrainReadout (p.1.trainingStock_positive V) (p.1.firstBuyer V)
      (p.2,DrainParameters.residueCap n) (T.machine.decode (T.machine.compile.state π tape k)) = _
    rw [final]
    exact eq
  refine ⟨out,?_ ,p.1.stagedDrainOutput_certified V π tape _ (fun _ => fallback) fallback nonnegative stages⟩
  rw [variableFullOutput_exact _ _ _ _ (p.1.trainingStock_positive V)]
  exact eq

theorem variableDrain_retry_path {p : EnteringDrain n} {v : Fin n → Valuation} (V : p.1.Valid v)
    (fallback : Allocation (Fin n)) (nonnegative : ∀ i, 0 ≤ p.2 i) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := variableDrainRetry (t := t) (p.1.firstBuyer V) fallback p
    let h := R.compile.state π tape j
    (∀ i x a, R.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (R.compile.command h = Instruction.finish →
      ∃ out, variableDrainResult (p.1.firstBuyer V) (R.decode h) = some out ∧
        DrainOutputCertified (D := p.1) (v := v) out ∧
        ∀ i, p.2 i * total i out.2 ≤ DrainParameters.residueCap n) := by
  let T := fixedDrainTrial (t := t) (p.1.trainingStock_positive V) (p.1.firstBuyer V) p.2 fallback
  let fixed := T.retry fallback
  let h := fixed.compile.state π tape j
  have trace := fixed.compile.state_legalTrace π tape j
  have command := variableDrain_retry_command (t := t) p (p.1.firstBuyer V) fallback
    (p.1.trainingStock_positive V) π tape j
  have ex := variableDrainRetry_execution (t := t) p (p.1.firstBuyer V) fallback
    (p.1.trainingStock_positive V) π tape j
  constructor
  · intro i x a query
    apply T.retry_cuts_feasible fallback ?_ trace (command.symm.trans query)
    intro s reach l y b cut
    obtain ⟨pfx, legal, eq⟩ := T.machine.reachable_hasTrace reach
    have tag : T.machine.compile.command pfx = Instruction.ask (.inr (l,y,b)) := by
      change T.machine.instruction (T.machine.decode pfx) = _
      rwa [eq]
    exact p.1.stagedDrainMachine_cuts_feasible (t := t) (r := DrainParameters.blockCount n)
      (m := DrainParameters.couponCount n) V (p.2,DrainParameters.residueCap n)
      (fun _ => fallback) fallback legal tag
  · intro done
    obtain ⟨s,decode,reach,ok⟩ := T.retry_accepts fallback trace (command.symm.trans done)
    obtain ⟨out,emptied,certificate,cap⟩ := fixedDrainAccepted_certified V fallback nonnegative reach ok
    refine ⟨out,?_,certificate,cap⟩
    rw [ex.1,ex.2,decode]
    exact emptied

end
end Cake.Cubic.DrainTrialInput
