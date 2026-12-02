import Cake.Cubic.CompactTrainingStaged

/-! A literal sequence of center machines. No handoff computes a future
seed. The current transcript's visible sample records and eligible set
become the next center's initial ledger. -/

namespace Cake.Cubic

open NearCubic MeasureTheory
open scoped Classical
noncomputable section

variable {n q m : ℕ}

def CompactSequenceState (n q m : ℕ) : List (Fin n) → Type
  | [] => CompactTrainingLedger n q m
  | _ :: cs => CompactTrainingStage n q m ⊕ CompactSequenceState n q m cs

instance compactSequenceSpace (n q m : ℕ) (centers : List (Fin n)) :
    MeasurableSpace (CompactSequenceState n q m centers) :=
  match centers with
  | [] => inferInstanceAs (MeasurableSpace (CompactTrainingLedger n q m))
  | _ :: cs =>
    letI := compactSequenceSpace n q m cs
    inferInstanceAs (MeasurableSpace (CompactTrainingStage n q m ⊕ CompactSequenceState n q m cs))

def compactSequenceInitial (stock : Stock q n) (fallback : Fin q) :
    (centers : List (Fin n)) → CompactTrainingLedger n q m → CompactSequenceState n q m centers
  | [], input => input
  | h :: _, input => .inl (carryCompactCenter stock fallback h input).initial

theorem measurable_compactSequenceInitial (stock : Stock q n) (fallback : Fin q) (centers : List (Fin n)) :
    Measurable (compactSequenceInitial (m := m) stock fallback centers) := by
  cases centers with
  | nil => exact measurable_id
  | cons h cs => exact measurable_inl.comp (measurable_id.prodMk measurable_const)

def compactTrainingSequence (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) :
    (centers : List (Fin n)) → CompactTrainingLedger n q m → TranscriptMachine (Fin n) (CompactSequenceState n q m centers)
  | [], input => {
      initial := input
      instruction := fun _ => Instruction.finish
      instructionMeasurable := measurable_const
      receive := Prod.fst
      receiveMeasurable := measurable_fst
      allocation := fun _ _ => ∅ }
  | h :: cs, input =>
    let here := carryCompactCenter stock fallback h input
    let next := compactTrainingSequence stock fallback scale rounds cs input
    let transfer := compactSequenceInitial stock fallback cs ∘ completeCompactCenter stock fallback h rounds scale
    here.thenMachine next transfer ((measurable_compactSequenceInitial stock fallback cs).comp
      (measurable_completeCompactCenter stock fallback h rounds scale))

theorem compactTrainingSequence_initial (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m) :
    (compactTrainingSequence stock fallback scale rounds centers input).initial =
      compactSequenceInitial stock fallback centers input := by
  cases centers <;> rfl

def compactTrainingSequenceRead (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) : (centers : List (Fin n)) → CompactSequenceState n q m centers → CompactTrainingLedger n q m
  | [], s => s
  | h :: cs, s =>
    let read := compactTrainingSequenceRead stock fallback scale rounds cs
    s.elim (read ∘ compactSequenceInitial stock fallback cs ∘ completeCompactCenter stock fallback h rounds scale) read

theorem measurable_compactTrainingSequenceRead (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) :
    Measurable (compactTrainingSequenceRead (m := m) stock fallback scale rounds centers) := by
  induction centers with
  | nil => exact measurable_id
  | cons h cs ih =>
    exact (ih.comp ((measurable_compactSequenceInitial stock fallback cs).comp
      (measurable_completeCompactCenter stock fallback h rounds scale))).sumElim ih

/-- Only the initial ledger varies between stage entries; the subsequent
instructions, receipt maps, and emitted allocation are unchanged. -/
theorem compactTrainingSequence_withInitial (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input next : CompactTrainingLedger n q m) :
    (compactTrainingSequence stock fallback scale rounds centers input).withInitial
      (compactSequenceInitial stock fallback centers next) =
      compactTrainingSequence stock fallback scale rounds centers next := by
  induction centers with
  | nil => rfl
  | cons h cs ih =>
    simp only [compactTrainingSequence, compactSequenceInitial, TranscriptMachine.thenMachine,
      TranscriptMachine.withInitial, TranscriptMachine.finished, carryCompactCenter]
    have i := congrArg TranscriptMachine.instruction ih
    have r := congrArg TranscriptMachine.receive ih
    have a := congrArg TranscriptMachine.allocation ih
    simp only [TranscriptMachine.withInitial] at i r a
    simp only [i, r, a]
    rfl

end
end Cake.Cubic
