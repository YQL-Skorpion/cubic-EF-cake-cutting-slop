import Cake.Cubic.CompactCouponControllers
import Cake.Cubic.DrainCompleteMachine
import Cake.Cubic.CompactTrainingSequence

/-! The compact training-to-coupon handoff runs literal transcript machines.
Every recipient receives a new block of seeds only after the preceding
recipient either commits or exhausts its cap. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q cap m : ℕ}

abbrev CompactCouponReplay (n q cap : ℕ) := ReplayState (CompactCouponCheckpoint n q × (Fin (cap+cap) → UnitPoint))
abbrev CompactCouponStage (n q cap : ℕ) := CarrySeedState (CompactCouponCheckpoint n q) ⊕ CompactCouponReplay n q cap

def compactCheckpointAfterSeeds (reg : CarrySeedState (CompactCouponCheckpoint n q)) : CompactCouponReplay n q cap :=
  ReplayState.start (reg.1, SeedMachine.tapePrefix (cap+cap) reg.2.2)

theorem measurable_compactCheckpointAfterSeeds :
    Measurable (compactCheckpointAfterSeeds (n := n) (q := q) (cap := cap)) :=
  ReplayState.measurable_start.comp (measurable_fst.prodMk
    ((SeedMachine.measurable_tapePrefix (cap+cap)).comp measurable_snd.snd))

def compactFreshOwnerMachine (h : Fin n) (B : ℕ) (input : CompactCouponCheckpoint n q) :
    TranscriptMachine (Fin n) (CompactCouponStage n q cap) :=
  (carrySeedMachine (cap+cap) input Option.isSome measurable_option_isSome (fun _ => ∅)).thenMachine
    (transcriptMachine _ (borel_compactCouponCheckpointStep h B) (none,fun _ => ⟨0,by simp⟩) (fun _ _ => ∅) (fun _ => ∅))
    compactCheckpointAfterSeeds measurable_compactCheckpointAfterSeeds

def compactFreshOwnerRead (h : Fin n) (B : ℕ) (s : CompactCouponStage n q cap) : CompactCouponCheckpoint n q :=
  ((s.elim compactCheckpointAfterSeeds id).current (compactCouponCheckpointStep h B)).observation.elim id (fun _ => none)

theorem measurable_compactFreshOwnerRead (h : Fin n) (B : ℕ) :
    Measurable (compactFreshOwnerRead (q := q) (cap := cap) h B) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation
    (borel_compactCouponCheckpointStep h B))).comp (measurable_compactCheckpointAfterSeeds.sumElim measurable_id)

def CompactCouponSequenceState (n q cap : ℕ) : List (Fin n) → Type
  | [] => CompactCouponCheckpoint n q
  | _ :: cs => CompactCouponStage n q cap ⊕ CompactCouponSequenceState n q cap cs

instance compactCouponSequenceSpace (n q cap : ℕ) (cs : List (Fin n)) :
    MeasurableSpace (CompactCouponSequenceState n q cap cs) :=
  match cs with
  | [] => inferInstanceAs (MeasurableSpace (CompactCouponCheckpoint n q))
  | _::rest =>
    letI := compactCouponSequenceSpace n q cap rest
    inferInstanceAs (MeasurableSpace (CompactCouponStage n q cap ⊕ CompactCouponSequenceState n q cap rest))

def compactCouponEnter : (cs : List (Fin n)) → CompactCouponCheckpoint n q → CompactCouponSequenceState n q cap cs
  | [], p => p
  | _::_, p => .inl (.inl (p,SeedMachine.start))

theorem measurable_compactCouponEnter (cs : List (Fin n)) :
    Measurable (compactCouponEnter (q := q) (cap := cap) cs) := by
  cases cs with
  | nil => exact measurable_id
  | cons h cs => exact measurable_inl.comp (measurable_inl.comp (measurable_id.prodMk measurable_const))

def compactCouponSequence (B : ℕ) :
    (cs : List (Fin n)) → CompactCouponCheckpoint n q → TranscriptMachine (Fin n) (CompactCouponSequenceState n q cap cs)
  | [], p => {
      initial := p
      instruction := fun _ => Instruction.finish
      instructionMeasurable := measurable_const
      receive := Prod.fst
      receiveMeasurable := measurable_fst
      allocation := fun _ _ => ∅ }
  | h::cs, p => (compactFreshOwnerMachine h B p).thenMachine (compactCouponSequence B cs p)
    (compactCouponEnter cs ∘ compactFreshOwnerRead h B)
    ((measurable_compactCouponEnter cs).comp (measurable_compactFreshOwnerRead h B))

def compactCouponSequenceRead (B : ℕ) :
    (cs : List (Fin n)) → CompactCouponSequenceState n q cap cs → CompactCouponCheckpoint n q
  | [], s => s
  | h::cs, s =>
    let read := compactCouponSequenceRead B cs
    s.elim (read ∘ compactCouponEnter cs ∘ compactFreshOwnerRead h B) read

theorem measurable_compactCouponSequenceRead (B : ℕ) (cs : List (Fin n)) :
    Measurable (compactCouponSequenceRead (q := q) (cap := cap) B cs) := by
  induction cs with
  | nil => exact measurable_id
  | cons h cs ih => exact (ih.comp ((measurable_compactCouponEnter cs).comp (measurable_compactFreshOwnerRead h B))).sumElim ih

variable [NeZero n]

def compactTrainingToCoupons (H : ChartTable n (Fin q)) (S : CompactStock H)
    (fixedIrregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds : ℕ)
    (s : CompactSequenceState n q m (List.finRange n)) : CompactCouponSequenceState n q cap (List.finRange n) :=
  let final := compactTrainingSequenceRead H.cells fallback S.physicalScale rounds (List.finRange n) s
  let samples := readCompactLedger fallback final.2
  compactCouponEnter (List.finRange n)
    (compactCouponCheckpoint H (compactNumericPrepare H S pivot rounds samples fixedIrregular))


set_option maxHeartbeats 1200000 in
private theorem measurable_compactTrainingToCouponsAt (H : ChartTable n (Fin q)) (S : CompactStock H)
    (fixedIrregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds : ℕ)
    (centers owners : List (Fin n)) :
    Measurable (fun s : CompactSequenceState n q m centers => compactCouponEnter (cap := cap) owners
      (compactCouponCheckpoint H (compactNumericPrepare H S pivot rounds
        (readCompactLedger fallback (compactTrainingSequenceRead H.cells fallback S.physicalScale rounds centers s).2)
        fixedIrregular))) := by
  have ledger := measurable_compactTrainingSequenceRead (m := m) H.cells fallback S.physicalScale rounds centers
  have samples := (measurable_readCompactLedger (m := m) fallback).comp ledger.snd
  have prepared := (measurable_compactNumericPrepare (m := m) H S pivot rounds).comp
    (samples.prodMk (measurable_const (a := fixedIrregular)))
  exact (measurable_compactCouponEnter (q := q) (cap := cap) owners).comp
    ((measurable_compactCouponCheckpoint H).comp prepared)

theorem measurable_compactTrainingToCoupons (H : ChartTable n (Fin q)) (S : CompactStock H)
    (fixedIrregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds : ℕ) :
    Measurable (compactTrainingToCoupons (m := m) (cap := cap) H S fixedIrregular pivot fallback rounds) :=
  measurable_compactTrainingToCouponsAt H S fixedIrregular pivot fallback rounds (List.finRange n) (List.finRange n)

def compactThroughCouponMachine (H : ChartTable n (Fin q)) (S : CompactStock H)
    (fixedIrregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) :
    TranscriptMachine (Fin n) (CompactSequenceState n q m (List.finRange n) ⊕ CompactCouponSequenceState n q cap (List.finRange n)) :=
  (compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (S.eligibleParents,[])).thenMachine
    (compactCouponSequence B (List.finRange n) none)
    (compactTrainingToCoupons H S fixedIrregular pivot fallback rounds)
    (measurable_compactTrainingToCoupons H S fixedIrregular pivot fallback rounds)

end
end Cake.Cubic
