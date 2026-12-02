import Cake.Cubic.MachineEmbed
import Cake.Cubic.RetryMachine

/-! Parameterized transcript programs. A parameter obtained from earlier
queries stays in the measured state and is kept when a trial resets. -/

namespace Cake.Cubic.TranscriptMachine

open MeasureTheory Set
open scoped Classical
noncomputable section

variable {I P S T : Type*} [MeasurableSpace I] [MeasurableSpace P]
  [MeasurableSpace S] [MeasurableSpace T]

theorem ext_fields {A B : TranscriptMachine I S} (start : A.initial = B.initial)
    (tag : A.instruction = B.instruction) (update : A.receive = B.receive)
    (output : A.allocation = B.allocation) : A = B := by
  cases A
  cases B
  cases start
  cases tag
  cases update
  cases output
  rfl

structure Family (I P S : Type*) [MeasurableSpace I] [MeasurableSpace P] [MeasurableSpace S] where
  start : P → S
  startMeasurable : Measurable start
  action : P × S → Instruction I
  actionMeasurable : Measurable action
  update : (P × S) × TranscriptEvent → S
  updateMeasurable : Measurable update
  output : P × S → Allocation I

namespace Family

def specialize (F : Family I P S) (p : P) : TranscriptMachine I S where
  initial := F.start p
  instruction s := F.action (p,s)
  instructionMeasurable := F.actionMeasurable.comp (measurable_const.prodMk measurable_id)
  receive z := F.update ((p,z.1),z.2)
  receiveMeasurable := F.updateMeasurable.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  allocation s := F.output (p,s)

def machine (F : Family I P S) (p : P) : TranscriptMachine I (P × S) where
  initial := (p,F.start p)
  instruction := F.action
  instructionMeasurable := F.actionMeasurable
  receive z := (z.1.1, F.update z)
  receiveMeasurable := measurable_fst.fst.prodMk F.updateMeasurable
  allocation := F.output

def fromMachine (M : TranscriptMachine I S) (start : P → S) (hm : Measurable start) : Family I P S where
  start := start
  startMeasurable := hm
  action := M.instruction ∘ Prod.snd
  actionMeasurable := M.instructionMeasurable.comp measurable_snd
  update z := M.receive (z.1.2,z.2)
  updateMeasurable := M.receiveMeasurable.comp (measurable_fst.snd.prodMk measurable_snd)
  output := M.allocation ∘ Prod.snd

def done (F : Family I P S) : Set (P × S) := F.action ⁻¹' Set.range Sum.inl

theorem measurableSet_done (F : Family I P S) : MeasurableSet F.done :=
  F.actionMeasurable measurableSet_range_inl

theorem mem_done_iff (F : Family I P S) (p : P) (s : S) :
    (p,s) ∈ F.done ↔ s ∈ (F.specialize p).finished := by
  change F.action (p,s) ∈ Set.range Sum.inl ↔ F.action (p,s) = Instruction.finish
  constructor
  · rintro ⟨⟨⟩, eq⟩
    exact eq.symm
  · intro eq
    exact ⟨(),eq.symm⟩

def thenFamily (F : Family I P S) (G : Family I P T) (handoff : P × S → T)
    (hm : Measurable handoff) : Family I P (S ⊕ T) where
  start p := .inl (F.start p)
  startMeasurable := measurable_inl.comp F.startMeasurable
  action z := z.2.elim
    (fun s => if (z.1,s) ∈ F.done then G.action (z.1,handoff (z.1,s)) else F.action (z.1,s))
    (fun t => G.action (z.1,t))
  actionMeasurable := by
    let e := MeasurableEquiv.prodSumDistrib P S T
    have left : Measurable (fun z : P × S =>
        if z ∈ F.done then G.action (z.1,handoff z) else F.action z) :=
      (G.actionMeasurable.comp (measurable_fst.prodMk hm)).ite F.measurableSet_done F.actionMeasurable
    convert (left.sumElim G.actionMeasurable).comp e.measurable using 1
    funext z
    rcases z with ⟨p,_ | _⟩ <;> rfl
  update z := z.1.2.elim
    (fun s => if (z.1.1,s) ∈ F.done then .inr (G.update ((z.1.1,handoff (z.1.1,s)),z.2))
      else .inl (F.update ((z.1.1,s),z.2))) (fun t => .inr (G.update ((z.1.1,t),z.2)))
  updateMeasurable := by
    let e := (MeasurableEquiv.prodSumDistrib P S T).prodCongr
      (MeasurableEquiv.refl TranscriptEvent) |>.trans
        (MeasurableEquiv.sumProdDistrib (P × S) (P × T) TranscriptEvent)
    have onLeft : Measurable (fun z : (P × S) × TranscriptEvent =>
        if z.1 ∈ F.done then (Sum.inr (G.update ((z.1.1,handoff z.1),z.2)) : S ⊕ T)
        else .inl (F.update z)) :=
      (measurable_inr.comp (G.updateMeasurable.comp
        ((measurable_fst.fst.prodMk (hm.comp measurable_fst)).prodMk measurable_snd))).ite
          (measurable_fst F.measurableSet_done) (measurable_inl.comp F.updateMeasurable)
    have onRight : Measurable (fun z => (Sum.inr (G.update z) : S ⊕ T)) :=
      measurable_inr.comp G.updateMeasurable
    convert (onLeft.sumElim onRight).comp e.measurable using 1
    funext z
    rcases z with ⟨⟨p,_ | _⟩,_⟩ <;> rfl
  output z := z.2.elim (fun s => G.output (z.1,handoff (z.1,s))) (fun t => G.output (z.1,t))

theorem specialize_thenFamily (F : Family I P S) (G : Family I P T) (handoff : P × S → T)
    (hm : Measurable handoff) (p : P) :
    (F.thenFamily G handoff hm).specialize p =
      (F.specialize p).thenMachine (G.specialize p) (fun s => handoff (p,s))
        (hm.comp (measurable_const.prodMk measurable_id)) := by
  apply TranscriptMachine.ext_fields <;> try rfl
  · funext s
    rcases s with a | b
    · change (if (p,a) ∈ F.done then _ else _) =
        (if a ∈ (F.specialize p).finished then _ else _)
      rw [F.mem_done_iff]
      rfl
    · rfl
  · funext z
    rcases z with ⟨a | b, event⟩
    · change (if (p,a) ∈ F.done then _ else _) =
        (if a ∈ (F.specialize p).finished then _ else _)
      rw [F.mem_done_iff]
      rfl
    · rfl

end Family
end
end Cake.Cubic.TranscriptMachine
