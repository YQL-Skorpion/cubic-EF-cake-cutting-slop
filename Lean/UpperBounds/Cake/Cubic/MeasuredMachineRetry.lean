import Cake.Cubic.MeasuredMachineFamily
import Cake.Cubic.SeededDialogue

/-! Finite seed blocks and bounded resets for parameterized controllers. -/

namespace Cake.Cubic.TranscriptMachine.Family

open MeasureTheory Set NearCubic NearCubic.Dialogue
open scoped Classical
noncomputable section

variable {I P A X : Type*} [MeasurableSpace I] [MeasurableSpace P]
  [MeasurableSpace A] [MeasurableSpace X]

variable {d : A × (Fin m → UnitPoint) → Dialogue I X}

def seeded (borel : BorelFamily d) (param : P → A) (hm : Measurable param)
    (blank : A) (render : X → Allocation I) (fallback : Allocation I) :
    Family I P (SeededState m A) :=
  let S := fromMachine (SeedMachine.machine m fallback) (fun _ : P => SeedMachine.start) measurable_const
  let T := fromMachine
    (transcriptMachine d borel (blank, SeedMachine.tapePrefix m SeedMachine.start.2) render fallback)
    (fun p : P => ReplayState.start (param p, SeedMachine.tapePrefix m SeedMachine.start.2))
    (ReplayState.measurable_start.comp (hm.prodMk measurable_const))
  let toReplay := fun z : P × SeedMachine.Register => SeededState.afterSeeds (param z.1) z.2
  have borelReplay : Measurable toReplay :=
    ReplayState.measurable_start.comp ((hm.comp measurable_fst).prodMk
      ((SeedMachine.measurable_tapePrefix m).comp measurable_snd.snd))
  S.thenFamily T toReplay borelReplay

theorem seeded_specialize (borel : BorelFamily d) (param : P → A) (hm : Measurable param)
    (blank : A) (render : X → Allocation I) (fallback : Allocation I) (p : P) :
    (seeded borel param hm blank render fallback).specialize p =
      seededMachine borel (param p) render fallback := by
  unfold seeded
  rw [specialize_thenFamily]
  rfl

theorem measurable_seededReplay {param : P → A} (hm : Measurable param) :
    Measurable (fun z : P × SeededState m A => z.2.replay (param z.1)) := by
  change Measurable (fun z : P × (SeedMachine.Register ⊕ ReplayState (A × (Fin m → UnitPoint))) =>
    SeededState.replay (param z.1) z.2)
  let e := MeasurableEquiv.prodSumDistrib P SeedMachine.Register
    (ReplayState (A × (Fin m → UnitPoint)))
  have left : Measurable (fun z : P × SeedMachine.Register => SeededState.afterSeeds (param z.1) z.2) :=
    ReplayState.measurable_start.comp ((hm.comp measurable_fst).prodMk
      ((SeedMachine.measurable_tapePrefix m).comp measurable_snd.snd))
  convert (left.sumElim measurable_snd).comp e.measurable using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

theorem measurable_seededReadout {param : P → A} (hm : Measurable param)
    (borel : BorelFamily d) (fallback : X) :
    Measurable (fun z : P × SeededState m A => SeededState.output d (param z.1) fallback z.2) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation borel)).comp
    (measurable_seededReplay hm)

section Retry

variable {S : Type*} [MeasurableSpace S]

def trial (F : Family I P S) (ok : Set (P × S)) (measured : MeasurableSet ok) (lengthTail : ℕ)
    (p : P) : CappedTrial I S where
  machine := F.specialize p
  accepts := Prod.mk p ⁻¹' ok
  measurable_accepts := (measurable_const.prodMk measurable_id) measured
  windowTail := lengthTail

def paddedAction (F : Family I P S) (p : P × S) : Instruction I :=
  if p ∈ F.done then Instruction.draw else F.action p

def paddedUpdate (F : Family I P S) (z : (P × S) × TranscriptEvent) : S :=
  if z.1 ∈ F.done then z.1.2 else F.update z

theorem measurable_paddedAction (F : Family I P S) : Measurable F.paddedAction :=
  measurable_const.ite F.measurableSet_done F.actionMeasurable

theorem measurable_paddedUpdate (F : Family I P S) : Measurable F.paddedUpdate :=
  measurable_fst.snd.ite (measurable_fst F.measurableSet_done) F.updateMeasurable

def dispatchWindow (F : Family I P S) (ok : Set (P × S)) (z : P × S) : CappedTrial.RetryState S :=
  if z ∈ F.done ∩ ok then .inr z.2 else .inl (0,F.start z.1)

theorem measurable_dispatchWindow (F : Family I P S) (ok : Set (P × S)) (measured : MeasurableSet ok) :
    Measurable (F.dispatchWindow ok) :=
  (measurable_inr.comp measurable_snd).ite (F.measurableSet_done.inter measured)
    (measurable_inl.comp (measurable_const.prodMk (F.startMeasurable.comp measurable_fst)))

def retryFamily (F : Family I P S) (ok : Set (P × S)) (measured : MeasurableSet ok) (lengthTail : ℕ)
    (fallback : Allocation I) : Family I P (CappedTrial.RetryState S) where
  start p := .inl (0,F.start p)
  startMeasurable := measurable_inl.comp (measurable_const.prodMk F.startMeasurable)
  action z := z.2.elim (fun s => F.paddedAction (z.1,s.2)) (fun _ => .finish)
  actionMeasurable := by
    let e := MeasurableEquiv.prodSumDistrib P (ℕ × S) S
    have a : Measurable (fun z : P × (ℕ × S) => F.paddedAction (z.1,z.2.2)) :=
      F.measurable_paddedAction.comp (measurable_fst.prodMk measurable_snd.snd)
    convert (a.sumElim (measurable_const (a := Instruction.finish (ι := I)) :
      Measurable (fun _ : P × S => Instruction.finish))).comp e.measurable using 1
    funext z
    rcases z with ⟨_,_ | _⟩ <;> rfl
  update z := z.1.2.elim
    (fun s =>
      let out := F.paddedUpdate ((z.1.1,s.2),z.2)
      if lengthTail ≤ s.1 then F.dispatchWindow ok (z.1.1,out) else .inl (s.1+1,out)) Sum.inr
  updateMeasurable := by
    let e := ((MeasurableEquiv.prodSumDistrib P (ℕ × S) S).prodCongr
      (MeasurableEquiv.refl TranscriptEvent)).trans
        (MeasurableEquiv.sumProdDistrib (P × (ℕ × S)) (P × S) TranscriptEvent)
    let Y := (P × (ℕ × S)) × TranscriptEvent
    have step : Measurable (fun z : Y => F.paddedUpdate ((z.1.1,z.1.2.2),z.2)) :=
      F.measurable_paddedUpdate.comp
        ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd)
    have reset := (F.measurable_dispatchWindow ok measured).comp (measurable_fst.fst.prodMk step)
    have advance : Measurable (fun z : Y =>
        (Sum.inl (z.1.2.1+1,F.paddedUpdate ((z.1.1,z.1.2.2),z.2)) : CappedTrial.RetryState S)) :=
      measurable_inl.comp (((measurable_of_countable (fun count : ℕ => count+1)).comp
        measurable_fst.snd.fst).prodMk step)
    have boundary : MeasurableSet {z : Y | lengthTail ≤ z.1.2.1} :=
      measurable_fst.snd.fst (MeasurableSet.of_discrete (s := Ici lengthTail))
    have left := @Measurable.ite Y (CappedTrial.RetryState S) _ _ _ _
      (fun z : Y => lengthTail ≤ z.1.2.1) (fun _ => inferInstance) boundary reset advance
    have right : Measurable (fun z : (P × S) × TranscriptEvent =>
        (Sum.inr z.1.2 : CappedTrial.RetryState S)) := measurable_inr.comp measurable_fst.snd
    convert (left.sumElim right).comp e.measurable using 1
    funext z
    rcases z with ⟨⟨_,_ | _⟩,_⟩ <;> rfl
  output z := z.2.elim (fun _ => fallback) (fun s => F.output (z.1,s))

theorem specialize_retryFamily (F : Family I P S) (ok : Set (P × S)) (measured : MeasurableSet ok)
    (lengthTail : ℕ) (fallback : Allocation I) (p : P) :
    (F.retryFamily ok measured lengthTail fallback).specialize p =
      (F.trial ok measured lengthTail p).retry fallback := by
  let T := F.trial ok measured lengthTail p
  have accept (s : S) : (p,s) ∈ F.done ∩ ok ↔ s ∈ T.accepted := by
    rw [Set.mem_inter_iff, F.mem_done_iff, CappedTrial.accepted, Set.mem_inter_iff]
    rfl
  have act (s : S) : F.paddedAction (p,s) = T.insideInstruction s := by
    unfold paddedAction CappedTrial.insideInstruction
    rw [F.mem_done_iff]
    rfl
  have next (s : S) (e : TranscriptEvent) : F.paddedUpdate ((p,s),e) = T.insideReceive (s,e) := by
    unfold paddedUpdate CappedTrial.insideReceive
    change (if (p,s) ∈ F.done then _ else _) = (if s ∈ (F.specialize p).finished then _ else _)
    rw [F.mem_done_iff]
    rfl
  have final (s : S) : F.dispatchWindow ok (p,s) = T.afterWindow s := by
    unfold dispatchWindow CappedTrial.afterWindow
    by_cases good : s ∈ T.accepted
    · rw [if_pos ((accept s).mpr good), if_pos good]
    · rw [if_neg (fun h => good ((accept s).mp h)), if_neg good]
      rfl
  apply TranscriptMachine.ext_fields <;> try rfl
  · funext z
    rcases z with ⟨j,s⟩ | s
    · exact act s
    · rfl
  · funext z
    rcases z with ⟨⟨j,s⟩ | s,e⟩
    · change (if lengthTail ≤ j then F.dispatchWindow ok (p,F.paddedUpdate ((p,s),e))
        else Sum.inl (j+1,F.paddedUpdate ((p,s),e))) = _
      change _ = T.pendingReceive ((j,s),e)
      unfold CappedTrial.pendingReceive
      rw [next, final]
      rfl
    · rfl

theorem machine_execution (F : Family I P S) (p : P) {v : I → NearCubic.Valuation}
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let h := (F.specialize p).compile.state π tape j
    (F.machine p).compile.state π tape j = h ∧ (F.machine p).decode h = (p,(F.specialize p).decode h) := by
  have idName : Measurable (id : I → I) := measurable_id
  have identity : π.restrict idName = π := by
    cases π with
    | mk answer measured legal =>
      have requests (q : Request I) : q.rename id = q := by
        rcases q with ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl
      have eq : (fun x : History × Request I => answer (x.1, x.2.rename id)) = answer := by
        funext x
        cases x
        simp [requests]
      dsimp only [ReplyPolicy.restrict]
      congr 1
  have law := (F.specialize p).embedding_execution (F.machine p) idName
    (fun s => (p,s)) rfl (fun s => by
      change F.action (p,s) = (F.action (p,s)).rename id
      rcases F.action (p,s) with ⟨⟩ | (⟨⟩ | (⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl)
    (fun _ _ => rfl) π tape j
  rwa [identity] at law

end Retry
end
end Cake.Cubic.TranscriptMachine.Family
