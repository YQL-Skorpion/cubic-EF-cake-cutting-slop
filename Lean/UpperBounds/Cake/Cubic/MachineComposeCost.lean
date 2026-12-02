import Cake.Cubic.MachineComposeExecution
import Cake.Cubic.DrainTrialHandoffProbability
import Batteries.Tactic.OpenPrivate

/-! Charges across a dynamically timed handoff. The prefix and continuation
share one public transcript. A measurable first-stop event selects one
summand, even when the first machine runs for an unbounded time. -/

namespace Cake.Cubic

open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
open scoped Classical

namespace RandomProtocol

variable {I : Type*} [MeasurableSpace I] {v : I → NearCubic.Valuation}
  (p : RandomProtocol I) (π : ReplyPolicy v)

def remainingQueries (p : RandomProtocol I) (π : ReplyPolicy v) (prior : History)
    (fresh : RandomTape) : ℝ≥0∞ :=
  ∑' j : ℕ, (p.command (p.continueFrom π prior fresh j)).queryCharge

theorem measurable_remainingQueries :
    Measurable (fun z : History × RandomTape => p.remainingQueries π z.1 z.2) :=
  Measurable.tsum fun j => Instruction.measurable_queryCharge.comp
    (p.measurable_command.comp (p.measurable_continueFrom π j))

theorem remainingQueries_at (tape : RandomTape) (k : ℕ) :
    p.remainingQueries π (p.state π tape k) (suffixTape k tape) =
      ∑' j : ℕ, (p.command (p.state π tape (k+j))).queryCharge := by
  unfold remainingQueries
  congr 1 with j
  exact congrArg (fun h => (p.command h).queryCharge) (p.state_add π tape k j).symm

set_option maxHeartbeats 1200000 in
theorem totalQueries_split (tape : RandomTape) (k : ℕ) :
    p.totalQueries π tape =
      (∑ j ∈ Finset.range k, (p.command (p.state π tape j)).queryCharge) +
      p.remainingQueries π (p.state π tape k) (suffixTape k tape) := by
  rw [remainingQueries_at]
  let f (j : ℕ) : ℝ≥0∞ := (p.command (p.state π tape j)).queryCharge
  have fs : Summable (fun j => f (j+k)) := ENNReal.summable
  change (∑' j, f j) = (∑ j ∈ Finset.range k, f j) + (∑' j, f (k+j))
  simp_rw [Nat.add_comm k]
  exact (fs.sum_add_tsum_nat_add' (k := k)).symm

theorem remainingQueries_of_stopped (prior : History) (fresh : RandomTape)
    (finish : p.command prior = Instruction.finish) :
    p.remainingQueries π prior fresh = 0 := by
  have frozen (j : ℕ) : p.continueFrom π prior fresh j = prior := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [continueFrom, ih, p.advance_finish π finish]
  simp [remainingQueries, frozen, finish, Instruction.queryCharge, Instruction.finish]

/-- Integrate a fresh continuation once, at the first stop of the first
protocol. The right side may charge a history-dependent budget. -/
theorem lintegral_atFirstStop_le
    {charge : History × RandomTape → ℝ≥0∞} (hm : Measurable charge)
    {budget : History → ℝ≥0∞} (bm : Measurable budget)
    (bounded : ∀ k tape,
      p.state π tape k ∈ p.atFirstStop k →
      (∫⁻ fresh, charge (p.state π tape k,fresh) ∂tapeLaw) ≤ budget (p.state π tape k)) :
    (∫⁻ tape, ∑' k, (p.atFirstStop k).indicator
      (fun h => charge (h,suffixTape k tape)) (p.state π tape k) ∂tapeLaw) ≤
      ∫⁻ tape, ∑' k, (p.atFirstStop k).indicator budget (p.state π tape k) ∂tapeLaw := by
  let billed (k : ℕ) := (Prod.fst ⁻¹' p.atFirstStop k).indicator charge
  have billedMeas (k : ℕ) : Measurable (billed k) :=
    hm.indicator (measurable_fst (p.measurableSet_atFirstStop k))
  have traceBill (k : ℕ) : AEMeasurable (fun tape =>
      (p.atFirstStop k).indicator (fun h => charge (h,suffixTape k tape)) (p.state π tape k)) tapeLaw := by
    change AEMeasurable (fun tape => billed k (p.state π tape k, suffixTape k tape)) tapeLaw
    exact ((billedMeas k).comp ((p.measurable_state π k).prodMk (measurable_suffixTape k))).aemeasurable
  have traceBudget (k : ℕ) : AEMeasurable (fun tape =>
      (p.atFirstStop k).indicator budget (p.state π tape k)) tapeLaw :=
    ((bm.indicator (p.measurableSet_atFirstStop k)).comp (p.measurable_state π k)).aemeasurable
  rw [lintegral_tsum traceBill, lintegral_tsum traceBudget]
  apply ENNReal.tsum_le_tsum
  intro k
  change (∫⁻ tape, billed k (p.state π tape k,suffixTape k tape) ∂tapeLaw) ≤ _
  rw [p.lintegral_continuation π k (billedMeas k)]
  apply lintegral_mono
  intro tape
  change (∫⁻ future, billed k (p.state π tape k,future) ∂tapeLaw) ≤
    (p.atFirstStop k).indicator budget (p.state π tape k)
  by_cases stop : p.state π tape k ∈ p.atFirstStop k
  · have eq : (fun fresh : RandomTape => billed k (p.state π tape k,fresh)) =
        (fun fresh : RandomTape => charge (p.state π tape k,fresh)) := by
      funext fresh
      exact indicator_of_mem (show (p.state π tape k,fresh) ∈
        Prod.fst ⁻¹' p.atFirstStop k from stop) charge
    rw [eq, indicator_of_mem stop]
    exact bounded k tape stop
  · have eq : (fun fresh : RandomTape => billed k (p.state π tape k,fresh)) = 0 := by
      funext fresh
      exact indicator_of_notMem (show (p.state π tape k,fresh) ∉
        Prod.fst ⁻¹' p.atFirstStop k from stop) charge
    rw [eq, indicator_of_notMem stop]
    change (∫⁻ _ : RandomTape, (0 : ℝ≥0∞) ∂tapeLaw) ≤ 0
    simp

theorem firstStop_unique (tape : RandomTape) {j k : ℕ}
    (a : p.state π tape j ∈ p.atFirstStop j) (b : p.state π tape k ∈ p.atFirstStop k) :
    j = k := by
  rcases lt_trichotomy j k with small | same | large
  · exact (((p.atFirstStop_iff π tape k).mp b).2 j small ((p.atFirstStop_iff π tape j).mp a).1).elim
  · exact same
  · exact (((p.atFirstStop_iff π tape j).mp a).2 k large ((p.atFirstStop_iff π tape k).mp b).1).elim

theorem firstStop_sum_const (tape : RandomTape) (b : ℝ≥0∞) :
    (∑' k, (p.atFirstStop k).indicator (fun _ => b) (p.state π tape k)) ≤ b := by
  classical
  by_cases existsStop : ∃ k, p.state π tape k ∈ p.atFirstStop k
  · obtain ⟨k,first⟩ := existsStop
    rw [tsum_eq_single k]
    · rw [indicator_of_mem first]
    · intro j different
      exact indicator_of_notMem (fun other => different (p.firstStop_unique π tape other first)) _
  · have eq : (fun k => (p.atFirstStop k).indicator (fun _ => b) (p.state π tape k)) = 0 := by
      funext k
      exact indicator_of_notMem (fun stop => existsStop ⟨k,stop⟩) _
    rw [eq]
    change (∑' _ : ℕ, (0 : ℝ≥0∞)) ≤ b
    simp

end RandomProtocol

namespace TranscriptMachine

variable {I S T : Type*} [MeasurableSpace I] [MeasurableSpace S] [MeasurableSpace T]
  {v : I → NearCubic.Valuation} (M : TranscriptMachine I S) (N : TranscriptMachine I T)
  (handoff : S → T) (hm : Measurable handoff) (π : ReplyPolicy v)

open private rightInstruction from Cake.Cubic.MachineComposeExecution

local notation "whole" => M.thenMachine N handoff hm

theorem thenMachine_before_command (tape : RandomTape) (k : ℕ)
    (pending : ∀ j ≤ k, ¬M.compile.stopped π tape j) :
    (whole).compile.command ((whole).compile.state π tape k) =
      M.compile.command (M.compile.state π tape k) := by
  obtain ⟨eq, decoded⟩ := M.thenMachine_before N handoff hm π tape k (fun j hj => pending j hj.le)
  rw [eq]
  change (whole).instruction ((whole).decode (M.compile.state π tape k)) = _
  rw [decoded, M.thenMachine_instruction_left N handoff hm (pending k le_rfl)]
  rfl

theorem thenMachine_after_command (tape : RandomTape) (k : ℕ)
    (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) (fresh : RandomTape) (j : ℕ) :
    let h := M.compile.state π tape k
    let next := N.withInitial (handoff (M.decode h))
    (whole).compile.command ((whole).compile.continueFrom π h fresh j) =
      next.compile.command (next.compile.state (π.withPrefix h) fresh j) := by
  let h := M.compile.state π tape k
  have stopped := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N handoff hm π tape k stopped.2
  have ready : M.decode h ∈ M.finished := stopped.1
  have after := M.thenMachine_after N handoff hm π h (M.decode h) ready before.2 fresh j
  change (whole).instruction ((whole).decode ((whole).compile.continueFrom π h fresh j)) = _
  rw [rightInstruction M N handoff hm after.2.1, after.2.2]
  rfl

theorem thenMachine_totalQueries_split (tape : RandomTape) (k : ℕ)
    (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    (whole).compile.totalQueries π tape =
      M.compile.totalQueries π tape +
      (whole).compile.remainingQueries π (M.compile.state π tape k) (suffixTape k tape) := by
  have stopped := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N handoff hm π tape k stopped.2
  rw [(whole).compile.totalQueries_split π tape k, M.compile.totalQueries_split π tape k, before.1,
    M.compile.remainingQueries_of_stopped π _ _ stopped.1, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [M.thenMachine_before_command N handoff hm π tape j
    (fun l hl => stopped.2 l (hl.trans_lt (Finset.mem_range.mp hj)))]

theorem thenMachine_almostSure
    (firstStops : ∀ᵐ tape ∂tapeLaw, ∃ k, M.compile.stopped π tape k)
    (nextStops : ∀ k tape, M.compile.state π tape k ∈ M.compile.atFirstStop k →
      let h := M.compile.state π tape k
      let next := N.withInitial (handoff (M.decode h))
      ∀ᵐ fresh ∂tapeLaw, ∃ j, next.compile.stopped (π.withPrefix h) fresh j) :
    ∀ᵐ tape ∂tapeLaw, ∃ k, (whole).compile.stopped π tape k := by
  let failed : Set (History × RandomTape) := {z | ∀ j,
    (whole).compile.command ((whole).compile.continueFrom π z.1 z.2 j) ≠ Instruction.finish}
  have failedMeas : MeasurableSet failed := by
    have eq : failed = (⋂ j : ℕ, (fun z : History × RandomTape =>
        (whole).compile.continueFrom π z.1 z.2 j) ⁻¹' (whole).compile.pendingHistory) := by
      ext z
      simp only [failed, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, RandomProtocol.pendingHistory]
    rw [eq]
    exact MeasurableSet.iInter fun j => ((whole).compile.measurable_continueFrom π j)
      (whole).compile.measurableSet_pendingHistory
  let bad := failed.indicator (fun _ => (1 : ℝ≥0∞))
  have badMeas : Measurable bad := measurable_const.indicator failedMeas
  let bill (tape : RandomTape) := ∑' k, (M.compile.atFirstStop k).indicator
    (fun h => bad (h,suffixTape k tape)) (M.compile.state π tape k)
  have billMeas : Measurable bill := by
    apply Measurable.tsum
    intro k
    exact (badMeas.indicator (measurable_fst (M.compile.measurableSet_atFirstStop k))).comp
      ((M.compile.measurable_state π k).prodMk (measurable_suffixTape k))
  have zero : (∫⁻ tape, bill tape ∂tapeLaw) = 0 := by
    apply le_antisymm _ zero_le
    refine (M.compile.lintegral_atFirstStop_le π badMeas (measurable_const (a := 0)) ?_).trans ?_
    · intro k tape first
      have localStop := nextStops k tape first
      have locals : (fun fresh : RandomTape => bad (M.compile.state π tape k, fresh)) =ᵐ[tapeLaw] 0 := by
        filter_upwards [localStop] with fresh someStop
        obtain ⟨j,done⟩ := someStop
        have tag := M.thenMachine_after_command N handoff hm π tape k first fresh j
        exact indicator_of_notMem (fun fail => (fail j) (tag.trans done)) _
      exact (lintegral_eq_zero_iff' ((badMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable)).mpr locals |>.le
    · refine (lintegral_mono (fun tape => M.compile.firstStop_sum_const π tape 0)).trans ?_
      simp
  have aeZero := (lintegral_eq_zero_iff billMeas).mp zero
  filter_upwards [firstStops,aeZero] with tape someStop billZero
  obtain ⟨k,done⟩ := someStop
  obtain ⟨j,_,first⟩ := M.compile.some_first_stop π tape done
  by_contra never
  have before := M.thenMachine_before N handoff hm π tape j ((M.compile.atFirstStop_iff π tape j).mp first).2
  have fails : (M.compile.state π tape j,suffixTape j tape) ∈ failed := by
    intro l hl
    apply never
    refine ⟨j+l,?_⟩
    unfold RandomProtocol.stopped
    rw [(whole).compile.state_add π tape j l, before.1]
    exact hl
  have paid : (1 : ℝ≥0∞) ≤ bill tape := by
    apply le_trans _ (ENNReal.le_tsum j)
    rw [indicator_of_mem first]
    change (1 : ℝ≥0∞) ≤ failed.indicator (fun _ => 1) _
    rw [indicator_of_mem fails]
  change bill tape = 0 at billZero
  rw [billZero] at paid
  exact (not_le_of_gt zero_lt_one) paid

theorem thenMachine_expected_le (firstStops : ∀ᵐ tape ∂tapeLaw, ∃ k, M.compile.stopped π tape k)
    {b : ℝ≥0∞}
    (nextBound : ∀ k tape, M.compile.state π tape k ∈ M.compile.atFirstStop k →
      let h := M.compile.state π tape k
      let next := N.withInitial (handoff (M.decode h))
      (∫⁻ fresh, next.compile.totalQueries (π.withPrefix h) fresh ∂tapeLaw) ≤ b) :
    (∫⁻ tape, (whole).compile.totalQueries π tape ∂tapeLaw) ≤
      (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) + b := by
  let q : History × RandomTape → ℝ≥0∞ := fun z => (whole).compile.remainingQueries π z.1 z.2
  let bill (tape : RandomTape) := ∑' k, (M.compile.atFirstStop k).indicator
    (fun h => q (h,suffixTape k tape)) (M.compile.state π tape k)
  have billMeas : Measurable bill := by
    apply Measurable.tsum
    intro k
    exact (((whole).compile.measurable_remainingQueries π).indicator
      (measurable_fst (M.compile.measurableSet_atFirstStop k))).comp
        ((M.compile.measurable_state π k).prodMk (measurable_suffixTape k))
  have eq : (whole).compile.totalQueries π =ᵐ[tapeLaw]
      (fun tape => M.compile.totalQueries π tape + bill tape) := by
    filter_upwards [firstStops] with tape existsStop
    obtain ⟨k,hk⟩ := existsStop
    obtain ⟨j,_,first⟩ := M.compile.some_first_stop π tape hk
    rw [M.thenMachine_totalQueries_split N handoff hm π tape j first]
    congr 1
    unfold bill
    rw [tsum_eq_single j, indicator_of_mem first]
    intro l ne
    exact indicator_of_notMem (fun other => ne (M.compile.firstStop_unique π tape other first)) _
  calc
    _ = (∫⁻ tape, M.compile.totalQueries π tape + bill tape ∂tapeLaw) := lintegral_congr_ae eq
    _ = (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) + (∫⁻ tape, bill tape ∂tapeLaw) :=
      lintegral_add_left (M.compile.measurable_totalQueries π) _
    _ ≤ _ := by
      apply add_le_add_right
      apply (M.compile.lintegral_atFirstStop_le π ((whole).compile.measurable_remainingQueries π)
        (measurable_const (a := b)) ?_).trans
      · calc
          _ ≤ ∫⁻ _ : RandomTape, b ∂tapeLaw := lintegral_mono fun tape =>
            M.compile.firstStop_sum_const π tape b
          _ = b := by simp
      · intro k tape first
        apply le_trans _ (nextBound k tape first)
        apply le_of_eq
        apply lintegral_congr
        intro fresh
        unfold RandomProtocol.remainingQueries RandomProtocol.totalQueries
        congr 1 with j
        exact congrArg Instruction.queryCharge
          (M.thenMachine_after_command N handoff hm π tape k first fresh j)

end TranscriptMachine
end
end Cake.Cubic
