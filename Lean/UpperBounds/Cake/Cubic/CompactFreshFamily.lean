import Cake.Cubic.CompactFreshParametric
import Cake.Cubic.CompactFreshMachine

/-! The adaptive equalization rounds can be restarted from parameters
recorded by the preceding oracle stage. Each specialization executes
exactly the same physical dialogue and padded draw blocks. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set TranscriptMachine
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k]

abbrev CompactReplay := ReplayState (CompactCheckpoint k × UnitPoint)

private def configuredReplay (x : CompactProposalParams k × CompactReplay (k := k)) :
    ReplayState (CompactProposalParams k × (CompactCheckpoint k × UnitPoint)) := ((x.1,x.2.1),x.2.2)

omit [NeZero k] in
private theorem measurable_configuredReplay : Measurable (configuredReplay (k := k)) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd

def compactRoundFor (cap : ℕ) (params : CompactProposalParams k) :
    CompactCheckpoint k × UnitPoint → Dialogue (Fin k) (CompactCheckpoint k) :=
  fun p => compactNumericRound cap (params,p)

theorem borel_compactRoundFor (cap : ℕ) (params : CompactProposalParams k) :
    BorelFamily (compactRoundFor cap params) :=
  (borel_compactNumericRound cap).comp ((measurable_const (a := params)).prodMk measurable_id)

private def drawCheckpointConfig (cap : ℕ) (x : CompactProposalParams k × DrawState (CompactCheckpoint k)) :
    CompactCheckpoint k := x.2.checkpoint (compactRoundFor cap x.1)

private theorem measurable_drawCheckpointConfig (cap : ℕ) : Measurable (drawCheckpointConfig (k := k) cap) := by
  let R := CompactProposalParams k × CompactReplay (k := k)
  let U := CompactProposalParams k × (ℕ × CompactReplay (k := k))
  let e := MeasurableEquiv.prodSumDistrib (CompactProposalParams k) (CompactCheckpoint k) (ℕ × CompactReplay (k := k))
  have observe : Measurable (fun p : R => (p.2.current (compactRoundFor cap p.1)).observation) :=
    (ReplayState.measurable_observation (borel_compactNumericRound cap)).comp measurable_configuredReplay
  have finish : Measurable (fun p : CompactCheckpoint k × (CompactCheckpoint k ⊕ Request (Fin k)) =>
      p.2.elim id (fun _ => p.1)) := by
    let combine := MeasurableEquiv.prodSumDistrib (CompactCheckpoint k) (CompactCheckpoint k) (Request (Fin k))
    convert (measurable_snd.sumElim measurable_fst).comp combine.measurable using 1
    funext p
    rcases p with ⟨_,_|_⟩ <;> rfl
  have got : Measurable (fun p : U => (p.2.2.current (compactRoundFor cap p.1)).observation.elim id (fun _ => p.2.2.1.1)) :=
    finish.comp (measurable_snd.snd.fst.fst.prodMk (observe.comp (measurable_fst.prodMk measurable_snd.snd)))
  convert (measurable_snd.sumElim got).comp e.measurable using 1
  funext p
  rcases p with ⟨_,_ | _⟩ <;> rfl

private theorem measurable_configDrawInstruction (cap : ℕ) :
    Measurable (fun p : CompactProposalParams k × DrawState (CompactCheckpoint k) =>
      DrawState.instruction (compactRoundFor cap p.1) (2*(k+1)) p.2) := by
  let C := CompactProposalParams k
  let P := CompactCheckpoint k
  let lift (x : (C × P) × UnitPoint) := compactNumericRound cap (x.1.1,(x.1.2,x.2))
  have measured : BorelFamily lift :=
    (borel_compactNumericRound cap).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let Left := C × P
  let Right := C × (ℕ × ReplayState (P × UnitPoint))
  let init (x : Left) : DrawState (C × P) := .inl x
  let active (x : Right) : DrawState (C × P) :=
    .inr (x.2.1,(((x.1,x.2.2.1.1),x.2.2.1.2),x.2.2.2))
  have mInit : Measurable init := measurable_inl
  have mActive : Measurable active := measurable_inr.comp (measurable_snd.fst.prodMk
    (((measurable_fst.prodMk measurable_snd.snd.fst.fst).prodMk measurable_snd.snd.fst.snd).prodMk
      measurable_snd.snd.snd))
  let e := MeasurableEquiv.prodSumDistrib C P (ℕ × ReplayState (P × UnitPoint))
  have same : (fun p : C × DrawState P => DrawState.instruction (compactRoundFor cap p.1) (2*(k+1)) p.2) =
      DrawState.instruction lift (2*(k+1)) ∘ (Sum.elim init active ∘ e) := by
    funext p
    rcases p with ⟨_,_ | _⟩ <;> rfl
  rw [same]
  exact (DrawState.measurable_instruction measured _).comp ((mInit.sumElim mActive).comp e.measurable)

def compactDrawFamily (cap : ℕ) (render : CompactProposalParams k × CompactCheckpoint k → Allocation (Fin k))
    (fallback : Allocation (Fin k)) : Family (Fin k) (CompactProposalParams k) (DrawState (CompactCheckpoint k)) where
  start := fun _ => .inl none
  startMeasurable := measurable_const
  action p := DrawState.instruction (compactRoundFor cap p.1) (2*(k+1)) p.2
  actionMeasurable := measurable_configDrawInstruction cap
  update p := DrawState.receive (p.1.2,p.2)
  updateMeasurable := DrawState.measurable_receive.comp (measurable_fst.snd.prodMk measurable_snd)
  output p := ((p.2.result (compactRoundFor cap p.1)).map (fun out => render (p.1,out))).getD fallback

def compactRoundsFamily (cap : ℕ) (render : CompactProposalParams k × CompactCheckpoint k → Allocation (Fin k))
    (fallback : Allocation (Fin k)) : (n : ℕ) → Family (Fin k) (CompactProposalParams k) (FreshRoundState (CompactCheckpoint k) n)
  | 0 => {
    start := fun _ => none
    startMeasurable := measurable_const
    action := fun _ => Instruction.finish
    actionMeasurable := measurable_const
    update := fun p => p.1.2
    updateMeasurable := measurable_fst.snd
    output := render }
  | n+1 => (compactDrawFamily cap render fallback).thenFamily (compactRoundsFamily cap render fallback n)
    (FreshRoundState.enter n ∘ drawCheckpointConfig cap)
    ((FreshRoundState.measurable_enter n).comp (measurable_drawCheckpointConfig cap))

theorem specialize_compactRoundsFamily (cap n : ℕ)
    (params : CompactProposalParams k) (render : CompactProposalParams k × CompactCheckpoint k → Allocation (Fin k))
    (fallback : Allocation (Fin k)) :
    (compactRoundsFamily cap render fallback n).specialize params =
      freshRounds (borel_compactRoundFor cap params)
        (2*(k+1)) (fun x => render (params,x)) fallback n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let first := compactDrawFamily cap render fallback
    let later := compactRoundsFamily cap render fallback n
    let next := FreshRoundState.enter n ∘ drawCheckpointConfig (k := k) cap
    let measured := (FreshRoundState.measurable_enter n).comp (measurable_drawCheckpointConfig (k := k) cap)
    have decomp := Family.specialize_thenFamily first later next measured params
    change (first.thenFamily later next measured).specialize params = _
    refine decomp.trans ?_
    have same := congrArg (fun G => (first.specialize params).thenMachine G (fun s => next (params,s))
      (measured.comp ((measurable_const (a := params)).prodMk measurable_id))) ih
    exact same

def compactRoundsReadout (cap : ℕ) : (n : ℕ) → CompactProposalParams k × FreshRoundState (CompactCheckpoint k) n → CompactCheckpoint k
  | 0, p => p.2
  | n+1, p => p.2.elim (fun s => drawCheckpointConfig cap (p.1,s))
      (fun s => compactRoundsReadout cap n (p.1,s))

theorem measurable_compactRoundsReadout (cap n : ℕ) : Measurable (compactRoundsReadout (k := k) cap n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    let e := MeasurableEquiv.prodSumDistrib (CompactProposalParams k) (DrawState (CompactCheckpoint k))
      (FreshRoundState (CompactCheckpoint k) n)
    have same : compactRoundsReadout cap (n+1) =
        (Sum.elim (drawCheckpointConfig cap) (compactRoundsReadout cap n)) ∘ e := by
      funext p
      rcases p with ⟨_,_ | _⟩ <;> rfl
    rw [same]
    exact ((measurable_drawCheckpointConfig cap).sumElim ih).comp e.measurable

theorem compactRoundsReadout_exact (cap n : ℕ) (params : CompactProposalParams k) (s : FreshRoundState (CompactCheckpoint k) n) :
    compactRoundsReadout cap n (params,s) = FreshRoundState.checkpoint (compactRoundFor cap params) n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with _ | _
    · rfl
    · exact ih _

end
end Cake.Cubic
