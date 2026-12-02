import Cake.Cubic.CompactRecordedStock
import Cake.Cubic.MeasuredMachineRetry
import Cake.Cubic.DrainCouponFeasible
import Cake.Cubic.DialogueFiniteExecution
import Cake.Cubic.CompactParameters

/-! The compact irregular-parent refinement as a uniform family on
recorded histograms. Its handoff carries the exact sorted market reserves
and the actual refined irregular charts, with no hidden valuation access. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q : ℕ} [NeZero n]


abbrev CompactIrregularState := ℕ × AnswerTape
abbrev CompactRecordedInput (n q : ℕ) := ChartTable n (Fin q) × (CompactRecordedStock n q × List (PricedGroup n))

def compactIrregularFamily : Family (Fin n) (ChartTable n (Fin q)) CompactIrregularState where
  start := fun _ => (ReplayState.start ()).2
  startMeasurable := measurable_const
  action := ReplayState.instruction compactRefineIrregular
  actionMeasurable := (measurable_const.sumElim (measurable_inr.comp measurable_inr)).comp
    (ReplayState.measurable_observation borel_compactRefineIrregular)
  update p := (ReplayState.receive ((),p.1.2) p.2).2
  updateMeasurable := measurable_snd.comp (ReplayState.measurable_receive.comp
    ((measurable_const.prodMk measurable_fst.snd).prodMk measurable_snd))
  output := fun _ _ => ∅

def compactIrregularRead (s : ChartTable n (Fin q) × CompactIrregularState) : List (PricedGroup n) :=
  (ReplayState.result compactRefineIrregular s).getD []

theorem measurable_compactIrregularRead : Measurable (compactIrregularRead (n := n) (q := q)) := by
  have read := ((measurable_id : Measurable (id : List (PricedGroup n) → _)).sumElim
    (measurable_const (a := ([] : List (PricedGroup n))))).comp
    (ReplayState.measurable_observation (borel_compactRefineIrregular (k := n) (q := q)))
  convert read using 1
  funext s
  unfold compactIrregularRead ReplayState.result
  simp only [Function.comp_apply,id_eq]
  cases (ReplayState.current compactRefineIrregular s).observation <;> rfl

def compactIrregularHandoff (s : ChartTable n (Fin q) × CompactIrregularState) : CompactRecordedInput n q :=
  (s.1,compactRecordedStock s.1,compactIrregularRead s)

theorem measurable_compactIrregularHandoff : Measurable (compactIrregularHandoff (n := n) (q := q)) :=
  measurable_fst.prodMk ((measurable_compactRecordedStock.comp measurable_fst).prodMk measurable_compactIrregularRead)

omit [NeZero n] in
theorem compactIrregularFamily_machine_exact (H : ChartTable n (Fin q)) :
    (compactIrregularFamily (n := n) (q := q)).machine H =
      transcriptMachine compactRefineIrregular borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅) := by
  apply TranscriptMachine.ext_fields
  · rfl
  · rfl
  · funext p
    rcases p with ⟨⟨_,_⟩,_|_⟩ <;> rfl
  · funext p
    rcases h : ReplayState.current compactRefineIrregular p with _ | ⟨_,_⟩ <;> simp [compactIrregularFamily,Family.machine,transcriptMachine,
      ReplayState.result,h,observation]

omit [NeZero n] in
theorem compactCutReferenceParents_feasible (v : Fin n → Valuation) (ref : Fin n) (width : ℝ)
    (cuts : ℕ) (C : List (Cell n)) (sound : Sound v C) (widthNonneg : 0 ≤ width)
    (full : total ref C = (cuts+1 : ℕ) * width) : Feasible v (cutReferenceParents ref width cuts C) := by
  induction cuts generalizing C with
  | zero => exact .ret _
  | succ cuts ih =>
    have fits : width ≤ total ref C := by
      rw [full]
      have enough : (1 : ℝ) ≤ (cuts+1+1 : ℕ) := by exact_mod_cast (show 1 ≤ cuts+1+1 by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right enough widthNonneg
    unfold cutReferenceParents
    apply (chartSplit_feasible v ref C sound width widthNonneg fits).bind_checked
      (split_checked v ref width C sound widthNonneg fits)
    rintro ⟨L,R⟩ first
    have rest : total ref R = (cuts+1 : ℕ) * width := by
      have paid := first.2.2.2.1
      have sum := first.2.2.2.2 ref
      simp only at paid sum
      push_cast at full ⊢
      linarith
    exact (ih R first.2.1 rest).bind_all _ (fun _ => .ret _)

omit [NeZero n] in
theorem compactRefinePiece_feasible (v : Fin n → Valuation) (owner : Fin n) (step : ℝ)
    (C : List (Cell n)) (sound : Sound v C) : Feasible v (compactRefinePiece owner step C) := by
  unfold compactRefinePiece
  let cuts := scanMarks (total owner C) step
  have count : (0 : ℝ) < (cuts+1 : ℕ) := by exact_mod_cast (Nat.zero_lt_succ cuts)
  change Feasible v (cutReferenceParents owner (total owner C / (cuts+1 : ℕ)) cuts C)
  exact compactCutReferenceParents_feasible v owner _ cuts C sound
    (div_nonneg (total_nonneg v C sound owner) count.le) (by rw [mul_comm,div_mul_cancel₀ _ count.ne'])

theorem compactRefineList_feasible (v : Fin n → Valuation) (owner : Fin n) (step : ℝ) (_positive : 0 < step)
    (C : List (List (Cell n))) (sound : ∀ p ∈ C, Sound v p) : Feasible v (compactRefineList owner step C) := by
  induction C with
  | nil => exact .ret _
  | cons p ps ih =>
    have hp := sound p (List.mem_cons_self ..)
    have rest : ∀ a ∈ ps, Sound v a := fun a h => sound a (List.mem_cons_of_mem _ h)
    unfold compactRefineList
    exact (compactRefinePiece_feasible v owner step p hp).bind_all _ (fun _ => (ih rest).bind_all _ (fun _ => .ret _))

theorem compactRefineRows_feasible (v : Fin n → Valuation) (H : ChartTable n (Fin q)) (p : Fin q) (hq : 0 < q)
    (rows : List (Fin n)) (C : List (List (Cell n))) (sound : ∀ p ∈ C, Sound v p) :
    Feasible v (compactRefineRows H p rows C) := by
  induction rows generalizing C with
  | nil => exact .ret _
  | cons i rest ih =>
    unfold compactRefineRows
    split
    · have positive : 0 < compactRawUnit H i := div_pos (H.row_pos i) (Nat.cast_pos.mpr hq)
      exact (compactRefineList_feasible v i _ positive C sound).bind_checked
        (compactRefineList_checked v i _ positive C sound) _ (fun _ good => ih _ good.conservation.sound)
    · exact ih _ sound

theorem compactRefineIrregular_feasible (v : Fin n → Valuation) (H : ChartTable n (Fin q)) (hq : 0 < q)
    (sound : ∀ p, Sound v (H.cells p)) : Feasible v (compactRefineIrregular H) := by
  unfold compactRefineIrregular
  induction (compactIrregular H).toList with
  | nil => exact .ret _
  | cons p ps ih =>
    have first : ∀ a ∈ [H.cells p], Sound v a := by simpa only [List.mem_singleton, forall_eq] using sound p
    unfold compactRefineParents
    exact (compactRefineRows_feasible v H p hq _ _ first).bind_all _ (fun _ => ih.bind_all _ (fun _ => .ret _))

section Execution

variable {v : Fin n → Valuation} (H : ChartTable n (Fin q)) (hq : 0 < q) (ledger : ∀ p, Sound v (H.cells p))
variable (π : ReplyPolicy v) (tape : RandomTape)

local notation "F" => compactIrregularFamily (n := n) (q := q)
local notation "A" => transcriptMachine compactRefineIrregular borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅)
local notation "M" => Family.specialize F H

theorem compactIrregularFamily_execution (j : ℕ) :
    let h := (A).compile.state π tape j
    (M).compile.state π tape j = h ∧ (A).decode h = (H,(M).decode h) ∧
      (A).compile.command h = (M).compile.command h := by
  rw [← compactIrregularFamily_machine_exact]
  let C := (F).machine H
  let gh := C.compile.state π tape j
  let lh := (M).compile.state π tape j
  have path := (F).machine_execution H π tape j
  have joined : gh = lh := path.1
  have decoded : C.decode gh = (H,(M).decode gh) := by rw [joined]; exact path.2
  refine ⟨joined.symm,decoded,?_⟩
  change (F).action (C.decode gh) = (F).action (H,(M).decode gh)
  exact congrArg (F).action decoded

include hq ledger

theorem compactIrregularFamily_stopped : (M).compile.stopped π tape (compactIrregularCharge H) := by
  have run := compactIrregularFamily_execution H π tape (compactIrregularCharge H)
  unfold RandomProtocol.stopped
  rw [run.1, ← run.2.2]
  exact transcriptMachine_stopped_checked borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅)
    (compactRefineIrregular_checked H hq v ledger) π tape

theorem compactIrregularFamily_queryBound : (M).compile.totalQueries π tape ≤ (compactIrregularCharge H : ℝ≥0∞) := by
  have eq : (M).compile.totalQueries π tape = (A).compile.totalQueries π tape := by
    unfold RandomProtocol.totalQueries
    apply tsum_congr
    intro j
    have e := compactIrregularFamily_execution H π tape j
    rw [e.1, e.2.2]
  rw [eq]
  exact transcriptMachine_queryBound borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅)
    (compactRefineIrregular_checked H hq v ledger) π tape

theorem compactIrregularFamily_path (j : ℕ) :
    let h := (M).compile.state π tape j
    (∀ i x a, (M).compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    ((M).compile.command h = Instruction.finish →
      IrregularItemsPost v H (compactIrregular H).toList (compactIrregularRead (H,(M).decode h))) := by
  obtain ⟨state,decoded,command⟩ := compactIrregularFamily_execution H π tape j
  dsimp only
  rw [state, ← command, ← decoded]
  have legal := (A).compile.state_legalTrace π tape j
  refine ⟨?_,?_⟩
  · exact fun i x a => transcriptMachine_cuts_feasible borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅)
      (compactRefineIrregular_feasible v H hq ledger) legal
  · intro finish
    obtain ⟨out,read,valid⟩ := transcriptMachine_output_checked borel_compactRefineIrregular H (fun _ _ => ∅) (fun _ => ∅)
      (compactRefineIrregular_checked H hq v ledger) legal finish
    unfold compactIrregularRead
    rw [read]
    exact valid

end Execution

theorem compactIrregularCharge_cubic (H : ChartTable n (Fin (CompactParameters.parentCount n))) (large : 2 ≤ n)
    (passed : ∀ i, (∑ p, |H.numeric.raw i p - 1/(CompactParameters.parentCount n : ℝ)|)/2 ≤
      CompactParameters.histogramTolerance / (n : ℝ)) :
    compactIrregularCharge H ≤ 12582912 * n^3 := by
  have positive : 0 < CompactParameters.parentCount n := (CompactParameters.size_bounds large).2.1
  have limit := compactIrregularCharge_bound H positive (β := CompactParameters.histogramTolerance) passed
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have estimate : 6 * CompactParameters.histogramTolerance * (CompactParameters.parentCount n : ℝ) * ((n : ℝ)+1) ≤
      12582912 * (n : ℝ)^3 := by
    simp only [CompactParameters.histogramTolerance,CompactParameters.parentCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left one (sq_nonneg (n : ℝ)), pow_nonneg nn 3]
  exact_mod_cast limit.trans estimate

end
end Cake.Cubic
