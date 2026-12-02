import Cake.Cubic.CompactTrainingSurvivors
import Cake.Cubic.MachineComposeExecution

/-! A center reveals just its own fresh seeds and reads their original-bank
samples. The next center receives the updated eligibility and raw measured
records only after this stage finishes. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n q m : ℕ}

abbrev CompactCenterRecord (n q m : ℕ) := Fin n × (Finset (Fin q) × (Fin m → GroupedSample q n))

abbrev CompactTrainingLedger (n q m : ℕ) := Finset (Fin q) × List (CompactCenterRecord n q m)

abbrev CompactTrainingStage (n q m : ℕ) :=
  CompactTrainingLedger n q m × SeededState (m+m) (Stock q n)

def carryCompactCenter (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (input : CompactTrainingLedger n q m) : TranscriptMachine (Fin n) (CompactTrainingStage n q m) where
  initial := (input, (groupedTrainingMachine (m := m) h fallback stock).initial)
  instruction s := (groupedTrainingMachine (m := m) h fallback stock).instruction s.2
  instructionMeasurable := (groupedTrainingMachine (m := m) h fallback stock).instructionMeasurable.comp measurable_snd
  receive z := (z.1.1, (groupedTrainingMachine (m := m) h fallback stock).receive (z.1.2, z.2))
  receiveMeasurable := measurable_fst.fst.prodMk
    ((groupedTrainingMachine (m := m) h fallback stock).receiveMeasurable.comp
      (measurable_fst.snd.prodMk measurable_snd))
  allocation := fun _ => fun _ => ∅

def readCompactCenter (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (s : CompactTrainingStage n q m) : Fin m → GroupedSample q n :=
  SeededState.output (fun p => groupedTraining h fallback p.1 p.2) stock
    (fun _ => ⟨fallback,0,([],[])⟩) s.2

theorem measurable_readCompactCenter (stock : Stock q n) (fallback : Fin q) (h : Fin n) :
    Measurable (readCompactCenter (m := m) stock fallback h) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation (borel_groupedTraining h fallback))).comp
    ((SeededState.measurable_replay stock).comp measurable_snd)

def completeCompactCenter (stock : Stock q n) (fallback : Fin q) (h : Fin n) (rounds : ℕ)
    (scale : Fin n → ℝ) (s : CompactTrainingStage n q m) : CompactTrainingLedger n q m :=
  let out := readCompactCenter stock fallback h s
  (compactNextEligible stock scale h rounds s.1.1 out, (h,s.1.1,out) :: s.1.2)

theorem measurable_completeCompactCenter (stock : Stock q n) (fallback : Fin q) (h : Fin n) (rounds : ℕ)
    (scale : Fin n → ℝ) : Measurable (completeCompactCenter (m := m) stock fallback h rounds scale) := by
  have current : Measurable (fun p : Finset (Fin q) × (Fin m → GroupedSample q n) =>
      compactNextEligible stock scale h rounds p.1 p.2) :=
    measurable_from_prod_countable_right (measurable_compactNextEligible stock scale h rounds)
  have sample := measurable_readCompactCenter (m := m) stock fallback h
  have tag : Measurable (fun s : CompactTrainingStage n q m =>
      (h,s.1.1,readCompactCenter stock fallback h s)) :=
    measurable_const.prodMk (measurable_fst.fst.prodMk sample)
  exact (current.comp (measurable_fst.fst.prodMk sample)).prodMk
    (measurable_list_cons.comp (tag.prodMk measurable_fst.snd))

theorem carryCompactCenter_same (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (input : CompactTrainingLedger n q m) {v : Fin n → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) (j : ℕ) :
    let M := carryCompactCenter stock fallback h input
    let N := groupedTrainingMachine (m := m) h fallback stock
    M.compile.state π tape j = N.compile.state π tape j ∧
      M.decode (M.compile.state π tape j) = (input, N.decode (N.compile.state π tape j)) := by
  let M := carryCompactCenter stock fallback h input
  let N := groupedTrainingMachine (m := m) h fallback stock
  change M.compile.state π tape j = N.compile.state π tape j ∧
    M.decode (M.compile.state π tape j) = (input, N.decode (N.compile.state π tape j))
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    let g := M.compile.state π tape j
    let a := N.compile.state π tape j
    have eq : g = a := ih.1
    have record : M.decode g = (input,N.decode a) := ih.2
    have cmd : M.compile.command g = N.compile.command a := by
      change M.instruction (M.decode g) = N.instruction (N.decode a)
      rw [record]
      rfl
    have next : M.compile.advance π g (tape j) = N.compile.advance π a (tape j) := by
      rw [RandomProtocol.advance, RandomProtocol.advance, cmd, eq]
    refine ⟨next, ?_⟩
    change M.decode (M.compile.advance π g (tape j)) = (input,N.decode (N.compile.advance π a (tape j)))
    have advanced (e : TranscriptEvent) :
        M.decode (g.push e) = (input,N.decode (a.push e)) := by
      rw [M.decode_push, N.decode_push, record]
      rfl
    rcases action : N.compile.command a with _ | (_ | q)
    · rw [M.compile.advance_finish π (cmd.trans (action.trans rfl)), N.compile.advance_finish π (action.trans rfl)]
      exact record
    · rw [RandomProtocol.advance, RandomProtocol.advance, cmd, action]
      exact advanced _
    · rw [M.compile.advance_ask π (cmd.trans (action.trans rfl)), N.compile.advance_ask π (action.trans rfl), eq]
      rw [← eq]
      simpa only [← eq] using advanced (Sum.inl (π.answer (g,q)))

theorem carryCompactCenter_output (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (input : CompactTrainingLedger n q m) {v : Fin n → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) :
    let M := carryCompactCenter stock fallback h input
    let s := M.decode (M.compile.state π tape (m+m+m*(n+1)))
    s.1 = input ∧ readCompactCenter stock fallback h s = groupedTrainingOutput h fallback stock π tape := by
  dsimp only
  rw [(carryCompactCenter_same stock fallback h input π tape _).2]
  exact ⟨rfl,rfl⟩

end
end Cake.Cubic
