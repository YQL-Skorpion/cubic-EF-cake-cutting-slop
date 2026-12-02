import Cake.Cubic.IndependentDrainController

/-! A deterministic priced preparation followed by a paid drain. The
recorded preparation packet is retained through every retry. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open Cake.Cubic.TranscriptMachine Cake.Cubic.DrainTrialInput
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

local instance preparedLiveTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

abbrev PreparedDrainState (X Y : Type) (n C : ℕ) :=
  SeededState 0 X ⊕ (Y × VariableDrainState n (C*n))

namespace PreparedDrain

variable {read : X → Dialogue (Fin n) (Option Y)} (borel : BorelFamily read)
  (pack : X × Y → EnteringDrain n) (packM : Measurable pack) (blank : Y) (C : ℕ)

private def noneAllocation : Allocation (Fin n) := fun _ => ∅

private def source (read : X → Dialogue (Fin n) (Option Y)) (z : X × (Fin 0 → UnitPoint)) := read z.1

include borel in
private theorem source_borel : BorelFamily (source read) := borel.comp measurable_fst

def first (x : X) : TranscriptMachine (Fin n) (SeededState 0 X) :=
  seededMachine (source_borel borel) x (fun _ => noneAllocation) noneAllocation

def observed (x : X) (s : SeededState 0 X) : Option Y :=
  SeededState.output (source read) x none s

include borel in
theorem measured_observed : Measurable (fun z : X × SeededState 0 X => observed (read := read) z.1 z.2) :=
  Family.measurable_seededReadout measurable_id (source_borel borel) none

def transfer (z : X × SeededState 0 X) : Y × VariableDrainState n (C*n) :=
  let y := (observed (read := read) z.1 z.2).getD blank
  (y, (variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation (pack (z.1,y))).initial)

include borel packM in
theorem measured_transfer : Measurable (transfer (read := read) pack blank C) := by
  let get := fun z : X × SeededState 0 X => (observed (read := read) z.1 z.2).getD blank
  have hm : Measurable get := (measurable_option_getD blank).comp (measured_observed borel)
  exact hm.prodMk ((measurable_variableDrainStart _ _).comp
    (packM.comp (measurable_fst.prodMk hm)))

def tail : TranscriptMachine (Fin n) (Y × VariableDrainState n (C*n)) :=
  let R := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation (emptyEnteringDrain n)
  R.carry (blank,R.initial) (fun _ => noneAllocation)

def family (default : X) : Family (Fin n) X (PreparedDrainState X Y n C) :=
  let initial := Family.seeded (source_borel borel) id measurable_id default
    (fun _ => noneAllocation) noneAllocation
  let next := tail (n := n) blank C
  let final := Family.fromMachine next (fun _ => next.initial) measurable_const
  initial.thenFamily final (transfer (read := read) pack blank C) (measured_transfer borel pack packM blank C)

def run (x : X) : TranscriptMachine (Fin n) (PreparedDrainState X Y n C) :=
  (first borel x).thenMachine (tail blank C) (fun s => transfer (read := read) pack blank C (x,s))
    ((measured_transfer borel pack packM blank C).comp (measurable_const.prodMk measurable_id))

theorem family_specialize (default x : X) :
    (family borel pack packM blank C default).specialize x = run borel pack packM blank C x := by
  unfold family run first
  rw [Family.specialize_thenFamily, Family.seeded_specialize]
  rfl

def output (x : X) (s : PreparedDrainState X Y n C) : Y × Option (DrainOutput n) :=
  let z := rightState (fun s => transfer (read := read) pack blank C (x,s)) s
  (z.1,variableDrainResult (0 : Fin n) z.2)

include borel packM in
theorem measured_output : Measurable (fun z : X × PreparedDrainState X Y n C =>
    output (read := read) pack blank C z.1 z.2) := by
  let L := SeededState 0 X
  let R := Y × VariableDrainState n (C*n)
  let e := MeasurableEquiv.prodSumDistrib X L R
  have finish : Measurable (fun s : R => (s.1,variableDrainResult (0 : Fin n) s.2)) :=
    measurable_fst.prodMk ((measurable_variableDrainResult _).comp measurable_snd)
  have hs := (measured_transfer borel pack packM blank C).sumElim
    (measurable_snd : Measurable (Prod.snd : X × R → R))
  convert finish.comp (hs.comp e.measurable) using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

variable {v : Fin n → Valuation} {x : X} {cost : ℕ} {P : Y → Prop}
  (readout : Checked v (fun out => ∃ y, out = some y ∧ P y) cost (read x))

include readout in
theorem first_done (π : ReplyPolicy v) (tape : RandomTape) :
    (first borel x).compile.stopped π tape cost ∧
    ∃ y, observed (read := read) x ((first borel x).decode ((first borel x).compile.state π tape cost)) = some y ∧
      P y := by
  have cert := seededOutput_checked (m := 0) (source_borel borel) x (fun _ => noneAllocation) noneAllocation π
    none tape (fun _ => readout)
  exact ⟨by simpa [first] using cert.2, by simpa [first, observed, seededOutput] using cert.1⟩

include readout in
theorem first_result (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (done : (first borel x).compile.stopped π tape j) :
    ∃ y, observed (read := read) x ((first borel x).decode ((first borel x).compile.state π tape j)) = some y ∧
      P y := by
  let M := first borel x
  have result := first_done borel readout π tape
  have same : M.compile.state π tape j = M.compile.state π tape cost := by
    rcases le_total j cost with earlier | later
    · exact (M.compile.state_freeze π tape earlier done).symm
    · exact M.compile.state_freeze π tape later result.1
  rw [same]
  exact result.2

theorem afterTransfer (s : SeededState 0 X) {y : Y} (seen : observed (read := read) x s = some y) :
    (tail blank C).withInitial (transfer (read := read) pack blank C (x,s)) =
      let M := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation (pack (x,y))
      M.carry (y,M.initial) (fun _ => noneAllocation) := by
  unfold transfer tail
  rw [seen]
  rfl

theorem carried_execution (y : Y) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation (pack (x,y))
    let R := M.carry (y,M.initial) (fun _ => noneAllocation)
    let h := M.compile.state π tape j
    R.compile.state π tape j = h ∧ R.decode h = (y,M.decode h) ∧ R.compile.command h = M.compile.command h := by
  let M := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation (pack (x,y))
  let R := M.carry (y,M.initial) (fun _ => noneAllocation)
  have eq : M.withInitial M.initial = M := by cases M; rfl
  have states := M.carry_execution y M.initial (fun _ => noneAllocation) π tape j
  rw [eq] at states
  refine ⟨states.1,states.2,?_⟩
  change M.instruction (R.decode (M.compile.state π tape j)).2 = _
  rw [states.2]
  rfl

include readout in
theorem budget (valid : ∀ y, P y → (pack (x,y)).1.Valid v)
    (rate : ∀ y (h : P y), IndependentReady.Passes C (pack (x,y)) (valid y h))
    (π : ReplyPolicy v) :
    let R := run borel pack packM blank C x
    (∀ᵐ tape ∂tapeLaw, ∃ j, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤
        ((cost + (8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
  let M := first borel x
  let N := tail (n := n) blank C
  let move := fun s => transfer (read := read) pack blank C (x,s)
  let mm : Measurable move := (measured_transfer borel pack packM blank C).comp
    ((measurable_const (a := x)).prodMk measurable_id)
  have firstStops : ∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j :=
    Filter.Eventually.of_forall fun tape => ⟨cost,(first_done borel readout π tape).1⟩
  have more (j : ℕ) (tape : RandomTape) (found : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
      let h := M.compile.state π tape j
      let N' := N.withInitial (move (M.decode h))
      (∀ᵐ t ∂tapeLaw, ∃ k, N'.compile.stopped (π.withPrefix h) t k) ∧
        (∫⁻ t, N'.compile.totalQueries (π.withPrefix h) t ∂tapeLaw) ≤ (((8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
    let h := M.compile.state π tape j
    let policy := π.withPrefix h
    obtain ⟨y,seen,cert⟩ := first_result borel readout π tape j ((M.compile.atFirstStop_iff π tape j).mp found).1
    let D := pack (x,y)
    have V := valid y cert
    have pivot : D.1.firstBuyer V = (0 : Fin n) := rfl
    have limits := variableDrain_retry_budget V C noneAllocation (rate y cert) policy
    rw [pivot] at limits
    let S := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation D
    let W := S.carry (y,S.initial) (fun _ => noneAllocation)
    have same : N.withInitial (move (M.decode h)) = W :=
      afterTransfer (read := read) pack blank C _ seen
    have tag (t : RandomTape) (i : ℕ) :
        W.compile.command (W.compile.state policy t i) = S.compile.command (S.compile.state policy t i) := by
      have e := carried_execution pack C (x := x) y policy t i
      rw [e.1]
      exact e.2.2
    dsimp only
    rw [same]
    constructor
    · filter_upwards [limits.1] with t ⟨k,done⟩
      exact ⟨k,(tag t k).trans done⟩
    · refine (lintegral_congr (fun t => ?_)).le.trans limits.2
      unfold RandomProtocol.totalQueries
      congr 1 with i
      rw [tag t i]
  dsimp only [run]
  refine ⟨M.thenMachine_almostSure N move mm π firstStops (fun i t f => (more i t f).1),?_⟩
  refine (M.thenMachine_expected_le N move mm π firstStops (fun i t f => (more i t f).2)).trans ?_
  have firstBill : (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ (cost : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _ : RandomTape, (cost : ℝ≥0∞) ∂tapeLaw := by
        apply lintegral_mono
        intro tape
        exact seededMachine_totalQueries_le (source_borel borel) x (fun _ => noneAllocation) noneAllocation π tape
          (by simpa only [Nat.zero_add, first] using (first_done borel readout π tape).1)
      _ = _ := by simp
  rw [Nat.cast_add]
  exact add_le_add_left firstBill _

include readout in
theorem path (feasible : Feasible v (read x)) (valid : ∀ y, P y → (pack (x,y)).1.Valid v)
    (normalized : ∀ y, P y → ∀ i, 0 ≤ (pack (x,y)).2 i)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := run borel pack packM blank C x
    let h := R.compile.state π tape j
    (∀ i u a, R.compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
    (R.compile.command h = Instruction.finish →
      ∃ y out, P y ∧ output (read := read) pack blank C x (R.decode h) = (y,some out) ∧
        DrainOutputCertified (D := (pack (x,y)).1) (v := v) out ∧
        ∀ i, (pack (x,y)).2 i * total i out.2 ≤ DrainParameters.residueCap n) := by
  let M := first borel x
  let N := tail (n := n) blank C
  let move := fun s => transfer (read := read) pack blank C (x,s)
  let mm : Measurable move := (measured_transfer borel pack packM blank C).comp
    ((measurable_const (a := x)).prodMk measurable_id)
  let R := M.thenMachine N move mm
  dsimp only
  by_cases moved : ∃ k ≤ j, M.compile.stopped π tape k
  · obtain ⟨k,hk,done⟩ := moved
    obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape done
    have ready := (M.compile.atFirstStop_iff π tape l).mp first
    let h := M.compile.state π tape l
    let more := suffixTape l tape
    let steps := j-l
    let policy := π.withPrefix h
    have time : j = l+steps := by dsimp [steps]; omega
    obtain ⟨y,seen,cert⟩ := first_result borel readout π tape l ready.1
    let D := pack (x,y)
    let V := valid y cert
    have pivot : D.1.firstBuyer V = (0 : Fin n) := rfl
    let S := variableDrainRetry (t := C*n) (0 : Fin n) noneAllocation D
    let W := S.carry (y,S.initial) (fun _ => noneAllocation)
    have carryEq : N.withInitial (move (M.decode h)) = W :=
      afterTransfer (read := read) pack blank C _ seen
    have prev := M.thenMachine_before N move mm π tape l ready.2
    have transition := M.thenMachine_after N move mm π h (M.decode h) ready.1 prev.2 more steps
    have linked := carried_execution pack C (x := x) y policy more steps
    have state : R.compile.state π tape j = R.compile.continueFrom π h more steps := by
      rw [time, R.compile.state_add π tape l steps, prev.1]
      rfl
    have tag : R.compile.command (R.compile.state π tape j) =
        S.compile.command (S.compile.state policy more steps) := by
      have after := M.thenMachine_after_command N move mm π tape l first more steps
      change R.compile.command (R.compile.continueFrom π h more steps) =
        (N.withInitial (move (M.decode h))).compile.command
          ((N.withInitial (move (M.decode h))).compile.state policy more steps) at after
      rw [state,after,carryEq,linked.1,linked.2.2]
    have tailPath := variableDrain_retry_path (t := C*n) V noneAllocation (normalized y cert) policy more steps
    rw [pivot] at tailPath
    constructor
    · intro i u a cut
      exact tailPath.1 i u a (tag.symm.trans cut)
    · intro stop
      obtain ⟨out,returned,proof,cap⟩ := tailPath.2 (tag.symm.trans stop)
      refine ⟨y,out,cert,?_,proof,cap⟩
      have final := transition.2.2
      change rightState move (R.decode (R.compile.continueFrom π h more steps)) =
        (N.withInitial (move (M.decode h))).decode
          ((N.withInitial (move (M.decode h))).compile.state policy more steps) at final
      rw [← state,carryEq,linked.1,linked.2.1] at final
      change ((rightState move (R.decode (R.compile.state π tape j))).1,
        variableDrainResult (0 : Fin n) (rightState move (R.decode (R.compile.state π tape j))).2) = _
      rw [final]
      exact congrArg (Prod.mk y) returned
  · have pending (k : ℕ) (hk : k ≤ j) : ¬M.compile.stopped π tape k := fun done => moved ⟨k,hk,done⟩
    have cmd := M.thenMachine_before_command N move mm π tape j pending
    exact ⟨fun i u a cut => seededMachine_cuts_feasible (source_borel borel) x
      (fun _ => noneAllocation) noneAllocation (fun _ => feasible)
      (M.compile.state_legalTrace π tape j) (cmd.symm.trans cut),
      fun done => (pending j le_rfl (cmd.symm.trans done)).elim⟩

end PreparedDrain
end
end Cake.Cubic
