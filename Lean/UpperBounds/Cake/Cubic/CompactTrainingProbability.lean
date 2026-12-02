import Cake.Cubic.CompactTrainingExecution
import Cake.Cubic.CompactTrainingMass

/-! Uniform probability across the actual, conditionally fresh compact
center sequence. Each term is weighted at the exact earlier-center
stopping time, so the number of possible handoff times incurs no factor. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {n q m : ℕ} {v : Fin n → Valuation}

def compactBadRecords (v : Fin n → Valuation) (stock : Stock q n) (scale : Fin n → ℝ)
    (rounds : ℕ) (ε : ℝ≥0∞) : Set (List (CompactCenterRecord n q m)) :=
  {records | ∃ r ∈ records, compactRecordPoints r.2.2 ∈ compactMissedCenter v r.1 stock scale r.2.1 rounds ε}

theorem compactBadRecords_cons (stock : Stock q n) (scale : Fin n → ℝ) (rounds : ℕ) (ε : ℝ≥0∞)
    (r : CompactCenterRecord n q m) (records : List (CompactCenterRecord n q m)) :
    r :: records ∈ compactBadRecords v stock scale rounds ε ↔
      compactRecordPoints r.2.2 ∈ compactMissedCenter v r.1 stock scale r.2.1 rounds ε ∨
        records ∈ compactBadRecords v stock scale rounds ε := by
  constructor
  · rintro ⟨x,hx,hit⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Or.inl hit
    · exact Or.inr ⟨x,hm,hit⟩
  · rintro (hit | ⟨x,hm,hit⟩)
    · exact ⟨r,List.mem_cons_self,hit⟩
    · exact ⟨x,List.mem_cons_of_mem _ hm,hit⟩

theorem measurableSet_compactBadRecords (stock : Stock q n) (scale : Fin n → ℝ)
    (rounds : ℕ) (ε : ℝ≥0∞) (sound : ∀ g, Sound v (stock g))
    (nonnegative : ∀ h g, 0 ≤ total h (stock g)) (positive : ∀ h, 0 < ∑ g, total h (stock g)) :
    MeasurableSet (compactBadRecords (m := m) v stock scale rounds ε) := by
  apply measurableSet_setOf.mpr
  apply measurable_from_list
  intro k
  have byCenter (h : Fin n) (live : Finset (Fin q)) :
      MeasurableSet (compactMissedCenter (m := m) v h stock scale live rounds ε) := by
    letI := isProbabilityMeasure_stockSampleLaw_nonnegative v h stock sound (nonnegative h) (positive h)
    exact measurableSet_compactMissedCenter v h stock scale live rounds ε
  have test : Measurable (fun r : CompactCenterRecord n q m =>
      compactRecordPoints r.2.2 ∈ compactMissedCenter v r.1 stock scale r.2.1 rounds ε) := by
    apply measurable_from_prod_countable_right
    intro h
    apply measurable_from_prod_countable_right
    intro live
    exact measurableSet_setOf.mp (measurable_compactRecordPoints (byCenter h live))
  apply measurableSet_setOf.mp
  change MeasurableSet {x : Fin k → CompactCenterRecord n q m | List.ofFn x ∈ compactBadRecords v stock scale rounds ε}
  have eq : {x : Fin k → CompactCenterRecord n q m | List.ofFn x ∈ compactBadRecords v stock scale rounds ε} =
      ⋃ j : Fin k, {x : Fin k → CompactCenterRecord n q m |
        compactRecordPoints (x j).2.2 ∈ compactMissedCenter v (x j).1 stock scale (x j).2.1 rounds ε} := by
    ext x
    simp only [compactBadRecords, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_ofFn]
    constructor
    · rintro ⟨r,⟨j,rfl⟩,hit⟩
      exact ⟨j,hit⟩
    · rintro ⟨j,hit⟩
      exact ⟨x j,⟨j,rfl⟩,hit⟩
  rw [eq]
  exact MeasurableSet.iUnion fun j => measurableSet_setOf.mpr (test.comp (measurable_pi_apply j))


set_option maxHeartbeats 3000000 in
theorem compactTrainingSequence_failure_le (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (ε δ : ℝ≥0∞) (centers : List (Fin n)) (input : CompactTrainingLedger n q m)
    (π : ReplyPolicy v) (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g))
    (positive : ∀ h, 0 < ∑ g, total h (stock g))
    (each : ∀ (h : Fin n) (live : Finset (Fin q)) (p : ReplyPolicy v),
      tapeLaw {tape | groupedTrainingPoints (m := m) h fallback stock p tape ∈
        compactMissedCenter v h stock scale live rounds ε} ≤ δ)
    (priorGood : input.2 ∉ compactBadRecords v stock scale rounds ε) :
    tapeLaw {tape | (compactTrainingObservation stock fallback scale rounds centers input π tape).2 ∈
      compactBadRecords v stock scale rounds ε} ≤ centers.length * δ := by
  induction centers generalizing input π with
  | nil =>
    have eq : {tape | (compactTrainingObservation stock fallback scale rounds [] input π tape).2 ∈
        compactBadRecords v stock scale rounds ε} = ∅ := by
      ext tape
      exact iff_false_intro priorGood
    rw [eq, measure_empty]
    simp
  | cons h cs ih =>
    let M := carryCompactCenter stock fallback h input
    let W := compactTrainingSequence stock fallback scale rounds (h::cs) input
    let bad := compactBadRecords (m := m) v stock scale rounds ε
    let complete := completeCompactCenter (m := m) stock fallback h rounds scale
    let firstBad : Set RandomTape := {tape | groupedTrainingPoints (m := m) h fallback stock π tape ∈
      compactMissedCenter v h stock scale input.1 rounds ε}
    let good : Set History := {hist | (complete (M.decode hist)).2 ∉ bad}
    let j := compactCenterHorizon n m * cs.length
    let late : Set (History × RandomTape) := {z |
      (compactTrainingSequenceRead stock fallback scale rounds (h::cs)
        (W.decode (W.compile.continueFrom π z.1 z.2 j))).2 ∈ bad}
    have badMeas : MeasurableSet bad := measurableSet_compactBadRecords stock scale rounds ε sound nonnegative positive
    have goodMeas : MeasurableSet good := ((measurable_completeCompactCenter stock fallback h rounds scale).snd.comp
      M.decode_measurable) badMeas.compl
    have lateMeas : MeasurableSet late :=
      ((measurable_compactTrainingSequenceRead stock fallback scale rounds (h::cs)).snd.comp
        (W.decode_measurable.comp (W.compile.measurable_continueFrom π j))) badMeas
    have laterGood (k : ℕ) (kle : k ≤ compactCenterHorizon n m) (tape : RandomTape)
        (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
        tape ∉ firstBad ↔ M.compile.state π tape k ∈ good := by
      have eq := carryCompactCenter_complete_at stock fallback h scale rounds input π tape kle
        ((M.compile.atFirstStop_iff π tape k).mp first).1
      change _ ↔ (complete (M.decode (M.compile.state π tape k))).2 ∉ bad
      dsimp only at eq
      change complete (M.decode (M.compile.state π tape k)) = _ at eq
      rw [eq]
      change _ ↔ (h,input.1,groupedTrainingOutput h fallback stock π tape) :: input.2 ∉
        compactBadRecords v stock scale rounds ε
      rw [compactBadRecords_cons]
      change _ ↔ ¬ (tape ∈ firstBad ∨ input.2 ∈ compactBadRecords v stock scale rounds ε)
      simp [priorGood]
    have atSuffix (k : ℕ) (tape fresh : RandomTape)
        (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
        let prior := M.compile.state π tape k
        (prior,fresh) ∈ late ↔
          (compactTrainingObservation stock fallback scale rounds cs (complete (M.decode prior))
            (π.withPrefix prior) fresh).2 ∈ bad := by
      let prior := M.compile.state π tape k
      let N := compactTrainingSequence stock fallback scale rounds cs input
      let transfer := compactSequenceInitial stock fallback cs ∘ complete
      have measured : Measurable transfer := (measurable_compactSequenceInitial stock fallback cs).comp
        (measurable_completeCompactCenter stock fallback h rounds scale)
      have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
      have before := M.thenMachine_before N transfer measured π tape k atFirst.2
      have replay := M.thenMachine_after N transfer measured π prior _ atFirst.1 before.2 fresh j
      have new := compactTrainingSequence_withInitial stock fallback scale rounds cs input (complete (M.decode prior))
      change N.withInitial (transfer (M.decode prior)) = _ at new
      dsimp only at replay ⊢
      rw [new] at replay
      show _ ∈ bad ↔ _ ∈ bad
      apply iff_of_eq
      congr 1
      have readEq (z : CompactTrainingStage n q m ⊕ CompactSequenceState n q m cs) :
          compactTrainingSequenceRead stock fallback scale rounds (h::cs) z =
            compactTrainingSequenceRead stock fallback scale rounds cs (TranscriptMachine.rightState transfer z) := by
        cases z <;> rfl
      change (compactTrainingSequenceRead stock fallback scale rounds (h::cs)
        (W.decode (W.compile.continueFrom π prior fresh j))).2 = _
      rw [readEq]
      exact congrArg (fun z => (compactTrainingSequenceRead stock fallback scale rounds cs z).2) replay.2.2
    let failed : Set RandomTape := {tape | (compactTrainingObservation stock fallback scale rounds
      (h::cs) input π tape).2 ∈ bad}
    have global := M.compile.handoff_failure_le π (compactCenterHorizon n m) firstBad failed late lateMeas good goodMeas
      (q := cs.length * δ) (by
        intro tape failedTape
        by_cases failFirst : tape ∈ firstBad
        · exact Or.inl failFirst
        · have stop := carryCompactCenter_stopped stock fallback h input π sound (nonnegative h) tape
          obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stop
          refine Or.inr ⟨k,kle,first,(atSuffix k tape (suffixTape k tape) first).mpr ?_⟩
          have eq := compactTrainingObservation_cons stock fallback scale rounds h cs input π tape k
            sound nonnegative kle first
          have completeAt := carryCompactCenter_complete_at stock fallback h scale rounds input π tape kle
            ((M.compile.atFirstStop_iff π tape k).mp first).1
          dsimp only at completeAt eq
          change complete (M.decode (M.compile.state π tape k)) = _ at completeAt
          rw [completeAt, ← eq]
          exact failedTape) (by
        intro k kle tape first pass
        rw [show Prod.mk (M.compile.state π tape k) ⁻¹' late =
          {fresh | (compactTrainingObservation stock fallback scale rounds cs
            (complete (M.decode (M.compile.state π tape k))) (π.withPrefix (M.compile.state π tape k)) fresh).2 ∈ bad} by
          ext fresh
          exact atSuffix k tape fresh first]
        exact ih _ _ ((laterGood k kle tape first).mp pass)) laterGood
    change tapeLaw failed ≤ _
    refine global.trans ?_
    calc
      _ ≤ δ + cs.length * δ := add_le_add (each h input.1 π) le_rfl
      _ = _ := by rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem exists_compact_sequential_training_rate (rounds decay : ℕ) {ε : ℝ} (εpositive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ n q : ℕ, 0 < n → ∀ (v : Fin n → Valuation) (π : ReplyPolicy v)
      (fallback : Fin q) (stock : Stock q n), (∀ g, Sound v (stock g)) →
      (∀ h g, 0 ≤ total h (stock g)) → (∀ h, 0 < ∑ g, total h (stock g)) →
      ∀ (scale : Fin n → ℝ) (live : Finset (Fin q)),
      tapeLaw {tape | (compactTrainingObservation stock fallback scale rounds (List.finRange n)
        ((live,[]) : CompactTrainingLedger n q (C*n)) π tape).2 ∈
          compactBadRecords v stock scale rounds (ENNReal.ofReal ε)} ≤ n * (2⁻¹ : ℝ≥0∞) ^ (decay*n) := by
  obtain ⟨C,Cpositive,each⟩ := compact_center_training_rate rounds decay εpositive
  refine ⟨C,Cpositive,?_⟩
  intro n q hn v π fallback stock sound nonnegative positive scale live
  simpa only [List.length_finRange] using
    compactTrainingSequence_failure_le stock fallback scale rounds (ENNReal.ofReal ε) _ (List.finRange n)
      ((live,[]) : CompactTrainingLedger n q (C*n)) π sound nonnegative positive
      (fun h groups p => each n q hn v p h fallback stock sound (nonnegative h) (positive h) scale groups)
      (by simp [compactBadRecords])

end
end Cake.Cubic
