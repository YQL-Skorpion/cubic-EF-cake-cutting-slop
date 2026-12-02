import Cake.Cubic.HistogramProcedure
import Cake.Cubic.RootLedger

/-! Assemble the priced histogram with the verified branch selected by
its numerical test. The cost theorem charges every histogram query. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue Market MeasureTheory Set Finset
open Cake.Cubic.TranscriptMachine
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q : ℕ} (P : HistogramProcedure n q) (ref : Fin n) (qpos : 0 < q)

local instance openingNames : MeasurableSpace (Finset (Fin n)) := ⊤

def histogramDefault (n q : ℕ) (qpos : 0 < q) : Histogram n q where
  cells := fun _ => RootLedger.fromTotals (fun _ => 1)
  row_pos := by
    intro i
    have a : (0 : ℝ) < q := Nat.cast_pos.mpr qpos
    simpa [RootLedger.fromTotals,total] using a
  cell_nonneg := by
    intro i j
    norm_num [RootLedger.fromTotals,total]

def enterProcedure (s : HistogramBankState n) : Histogram n q × P.State :=
  (P.run ((histogramReadout ref q s).getD (histogramDefault n q qpos))).initial

theorem measurable_enterProcedure : Measurable (enterProcedure P ref qpos) :=
  (measurable_id.prodMk P.controller.startMeasurable).comp
    ((measurable_option_getD (histogramDefault n q qpos)).comp (measurable_histogramReadout ref q))

def histogramOpening : OpeningStage n where
  State := HistogramBankState n ⊕ (Histogram n q × P.State)
  measuredState := inferInstance
  machine := (histogramFirst ref q []).thenMachine (P.run (histogramDefault n q qpos))
    (enterProcedure P ref qpos) (measurable_enterProcedure P ref qpos)
  enter bank := .inl ((histogramFirst ref q bank).initial)
  measuredEnter := measurable_inl.comp (measurable_id.prodMk (histogramFamily ref q).startMeasurable)
  result s := P.output (rightState (enterProcedure P ref qpos) s)
  measuredResult := P.outputMeasured.comp ((measurable_enterProcedure P ref qpos).sumElim measurable_id)

theorem histogramOpening_run (bank : List (Cell n)) :
    (histogramOpening P ref qpos).run bank =
      (histogramFirst ref q bank).thenMachine (P.run (histogramDefault n q qpos))
        (enterProcedure P ref qpos) (measurable_enterProcedure P ref qpos) := rfl

theorem enterProcedure_exact (s : HistogramBankState n) {H : Histogram n q}
    (seen : histogramReadout ref q s = some H) :
    (P.run (histogramDefault n q qpos)).withInitial (enterProcedure P ref qpos s) = P.run H := by
  unfold enterProcedure
  rw [seen]
  rfl

variable {factor : ℝ} {cost : ℝ≥0∞} (proof : P.Correct ref factor cost)

include proof in
theorem histogramOpening_correct :
    (histogramOpening P ref qpos).Correct factor ((histogramQueryCap n q : ℝ≥0∞) + cost) := by
  constructor
  · intro v bank valid π
    let M := histogramFirst ref q bank
    let N := P.run (histogramDefault n q qpos)
    let move := enterProcedure P ref qpos
    let mm := measurable_enterProcedure P ref qpos
    have stops : ∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j :=
      Filter.Eventually.of_forall fun tape => ⟨_,(histogramFirst_checked ref q qpos valid π tape).1⟩
    have next (j : ℕ) (tape : RandomTape) (ready : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let h := M.compile.state π tape j
        let S := N.withInitial (move (M.decode h))
        (∀ᵐ fresh ∂tapeLaw, ∃ k, S.compile.stopped (π.withPrefix h) fresh k) ∧
        (∫⁻ fresh, S.compile.totalQueries (π.withPrefix h) fresh ∂tapeLaw) ≤ cost := by
      obtain ⟨H,seen,cert⟩ := histogramFirst_output ref q qpos valid π tape j
        ((M.compile.atFirstStop_iff π tape j).mp ready).1
      dsimp only
      rw [enterProcedure_exact P ref qpos _ seen]
      exact proof.budget v bank valid H cert (π.withPrefix (M.compile.state π tape j))
    rw [histogramOpening_run]
    refine ⟨M.thenMachine_almostSure N move mm π stops (fun j t f => (next j t f).1),?_⟩
    refine (M.thenMachine_expected_le N move mm π stops (fun j t f => (next j t f).2)).trans ?_
    apply add_le_add_left
    calc
      _ ≤ ∫⁻ _ : RandomTape, (histogramQueryCap n q : ℝ≥0∞) ∂tapeLaw :=
        lintegral_mono (histogramFirst_charge ref q qpos valid π)
      _ = _ := by simp
  · intro v bank valid π tape j
    let M := histogramFirst ref q bank
    let N := P.run (histogramDefault n q qpos)
    let move := enterProcedure P ref qpos
    let mm := measurable_enterProcedure P ref qpos
    let R := M.thenMachine N move mm
    dsimp only
    rw [histogramOpening_run]
    by_cases done : ∃ k ≤ j, M.compile.stopped π tape k
    · obtain ⟨k,hk,stop⟩ := done
      obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape stop
      have ready := (M.compile.atFirstStop_iff π tape l).mp first
      let h := M.compile.state π tape l
      let more := suffixTape l tape
      let steps := j-l
      let policy := π.withPrefix h
      have time : j = l+steps := by dsimp [steps]; omega
      obtain ⟨H,seen,cert⟩ := histogramFirst_output ref q qpos valid π tape l ready.1
      have same := enterProcedure_exact P ref qpos (M.decode h) seen
      have previous := M.thenMachine_before N move mm π tape l ready.2
      have next := M.thenMachine_after N move mm π h (M.decode h) ready.1 previous.2 more steps
      rw [same] at next
      have state : R.compile.state π tape j = R.compile.continueFrom π h more steps := by
        rw [time, R.compile.state_add π tape l steps, previous.1]
        rfl
      have tag : R.compile.command (R.compile.state π tape j) =
          (P.run H).compile.command ((P.run H).compile.state policy more steps) := by
        have now := M.thenMachine_after_command N move mm π tape l first more steps
        change R.compile.command (R.compile.continueFrom π h more steps) =
          (N.withInitial (move (M.decode h))).compile.command
            ((N.withInitial (move (M.decode h))).compile.state policy more steps) at now
        rw [state,now,same]
      have conclusion := proof.path v bank valid H cert policy more steps
      refine ⟨fun i x a cut => conclusion.1 i x a (tag.symm.trans cut),fun stop => ?_⟩
      have output := next.2.2
      change rightState move (R.decode (R.compile.continueFrom π h more steps)) =
        (P.run H).decode ((P.run H).compile.state policy more steps) at output
      change OpeningCertified factor (v := v) (bank := bank)
        (P.output (rightState move (R.decode (R.compile.state π tape j))))
      rw [state,output]
      exact conclusion.2 (tag.symm.trans stop)
    · have pending (k : ℕ) (hk : k ≤ j) : ¬M.compile.stopped π tape k := fun ret => done ⟨k,hk,ret⟩
      have same := M.thenMachine_before_command N move mm π tape j pending
      exact ⟨fun i x a query => histogramFirst_feasible ref q qpos valid π tape j i x a (same.symm.trans query),
        fun ret => (pending j le_rfl (same.symm.trans ret)).elim⟩

end
end Cake.Cubic
