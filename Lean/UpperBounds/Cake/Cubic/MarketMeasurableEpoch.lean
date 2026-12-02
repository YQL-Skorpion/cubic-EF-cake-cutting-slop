import Cake.Cubic.MarketPhysicalPrepare
import Cake.Cubic.ChartArcMeasurable

/-! Borel replay of the deterministic refinement. A continuation is
specified for every finite chart shape, so a refinement may change the
cell type without introducing an observable choice of a type. -/

namespace Cake.Cubic.Market

open NearCubic NearCubic.Dialogue NearCubic.Physical MeasureTheory Set
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} {P : Type} [Fintype P]

instance : MeasurableSpace (ChartTable k P) := MeasurableSpace.comap ChartTable.cells inferInstance

theorem measurable_chartTable_cells (p : P) :
    Measurable (fun C : ChartTable k P => C.cells p) :=
  (measurable_pi_apply p).comp (comap_measurable ChartTable.cells)

theorem measurable_chartTable_total (i : Fin k) :
    Measurable (fun C : ChartTable k P => C.rowTotal i) :=
  Finset.measurable_sum _ fun p _ => (measurable_chart_total i).comp (measurable_chartTable_cells p)

theorem measurable_chartTable_raw (i : Fin k) (p : P) :
    Measurable (fun C : ChartTable k P => C.numeric.raw i p) :=
  ((measurable_chart_total i).comp (measurable_chartTable_cells p)).div (measurable_chartTable_total i)

section Clearing

variable [NeZero k] [DecidableEq P] {a : ℝ}
open RecordedMarket

theorem measurable_ofChart_scale (ha : 0 < a) (i : Fin k) :
    Measurable (fun C : ChartTable k P => (ofChart C ha).clearing.scale i) := by
  change Measurable (fun C : ChartTable k P => selectedVector C.numeric.raw a (.scale i))
  exact measurable_selectedVector (fun C : ChartTable k P => C.numeric.raw) (fun _ => a)
    measurable_chartTable_raw measurable_const (.scale i)

theorem measurable_ofChart_price (ha : 0 < a) (p : P) :
    Measurable (fun C : ChartTable k P => (ofChart C ha).price p) := by
  change Measurable (fun C : ChartTable k P => Finset.univ.sup' Finset.univ_nonempty
    (fun i => (ofChart C ha).clearing.scale i * C.numeric.raw i p))
  have h := Finset.measurable_sup' (f := fun i (C : ChartTable k P) =>
      (ofChart C ha).clearing.scale i * C.numeric.raw i p) Finset.univ_nonempty
      (fun i _ => (measurable_ofChart_scale ha i).mul (measurable_chartTable_raw i p))
  convert h using 1
  funext C
  rw [Finset.sup'_apply]

theorem measurableSet_oversize (ha : 0 < a) (p : P) :
    MeasurableSet {C : ChartTable k P | 4 * a < (ofChart C ha).price p} :=
  measurableSet_lt measurable_const (measurable_ofChart_price ha p)

theorem measurableSet_tightOwner (ha : 0 < a) (p : P) (i : Fin k) :
    MeasurableSet {C : ChartTable k P |
      (ofChart C ha).clearing.scale i * C.numeric.raw i p = (ofChart C ha).price p} :=
  measurableSet_eq_fun ((measurable_ofChart_scale ha i).mul (measurable_chartTable_raw i p))
    (measurable_ofChart_price ha p)

end Clearing

theorem borel_findCases {I X Y J : Type*} [MeasurableSpace I] [MeasurableSpace X]
    [MeasurableSpace Y] {test : J → X → Prop} [∀ j x, Decidable (test j x)]
    {yes : J → X → Dialogue I Y} {no : X → Dialogue I Y}
    (hm : ∀ j, MeasurableSet {x | test j x}) (hy : ∀ j, BorelFamily (yes j))
    (hn : BorelFamily no) (ls : List J) :
    BorelFamily (fun x => ((ls.find? fun j => decide (test j x)).elim (no x) (fun j => yes j x))) := by
  induction ls with
  | nil => exact hn
  | cons j js ih =>
    have h := BorelFamily.ite (hm j) (hy j) ih
    convert h using 1
    funext x
    by_cases decided : test j x <;> simp [decided]

abbrev HalvingInput (k : ℕ) (P : Type) [Fintype P] :=
  ChartTable k P × (List (Cell k) × List (Cell k))

section Refine

variable [DecidableEq P]

omit [DecidableEq P] in
theorem measurableSet_halvingLedger (p : P) (owner : Fin k) :
    MeasurableSet {x : HalvingInput k P | x.1.HalvingLedger p owner x.2} := by
  have left (i : Fin k) := (measurable_chart_total i).comp
    (measurable_snd.fst : Measurable (fun x : HalvingInput k P => x.2.1))
  have right (i : Fin k) := (measurable_chart_total i).comp
    (measurable_snd.snd : Measurable (fun x : HalvingInput k P => x.2.2))
  have whole (i : Fin k) := (measurable_chart_total i).comp
    ((measurable_chartTable_cells p).comp
      (measurable_fst : Measurable (fun x : HalvingInput k P => x.1)))
  rw [show {x : HalvingInput k P | x.1.HalvingLedger p owner x.2} =
    (⋂ i, {x | 0 ≤ total i x.2.1}) ∩ (⋂ i, {x | 0 ≤ total i x.2.2}) ∩
    (⋂ i, {x | total i x.2.1 + total i x.2.2 = total i (x.1.cells p)}) ∩
    {x | total owner x.2.1 = total owner (x.1.cells p) / 2} by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.left_nonneg, h.right_nonneg⟩, h.conserves⟩, h.halves⟩,
        fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩]
  exact (((MeasurableSet.iInter fun i => measurableSet_le measurable_const (left i)).inter
    (MeasurableSet.iInter fun i => measurableSet_le measurable_const (right i))).inter
    (MeasurableSet.iInter fun i => measurableSet_eq_fun ((left i).add (right i)) (whole i))).inter
    (measurableSet_eq_fun (left owner) ((whole owner).div measurable_const))

def embedChart (C : ChartTable k P) : ChartTable k (Option P) where
  cells := fun q => q.elim [] C.cells
  row_pos i := by simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, total, List.map_nil,
    List.sum_nil, zero_add] using C.row_pos i
  cell_nonneg i q := by cases q with
    | none => simp [total]
    | some p => exact C.cell_nonneg i p

def refineOrEmbed (p : P) (owner : Fin k) (x : HalvingInput k P) : ChartTable k (Option P) :=
  if h : x.1.HalvingLedger p owner x.2 then x.1.refineWithLedger h else embedChart x.1

theorem measurable_refineOrEmbed (p : P) (owner : Fin k) :
    Measurable (refineOrEmbed (k := k) p owner) := by
  classical
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda
  intro q
  have refined : Measurable (fun x : HalvingInput k P => x.1.refinedCells p x.2 q) := by
    cases q with
    | none => exact measurable_snd.fst
    | some j =>
      by_cases same : j = p
      · simpa [ChartTable.refinedCells, same, Function.comp_def] using
          (measurable_snd.snd : Measurable (fun x : HalvingInput k P => x.2.2))
      · have hm : Measurable (fun x : HalvingInput k P => x.1.cells j) :=
          (measurable_chartTable_cells j).comp measurable_fst
        simpa [ChartTable.refinedCells, same] using hm
  have embedded : Measurable (fun x : HalvingInput k P => (embedChart x.1).cells q) := by
    cases q with
    | none => exact measurable_const
    | some j => exact (measurable_chartTable_cells j).comp measurable_fst
  have merge := @Measurable.ite _ _ _ _ _ _
    (fun x : HalvingInput k P => x.1.HalvingLedger p owner x.2)
    (fun _ => Classical.propDecidable _) (measurableSet_halvingLedger p owner) refined embedded
  convert merge using 1
  funext x
  by_cases good : x.1.HalvingLedger p owner x.2 <;>
    simp [refineOrEmbed, good, ChartTable.refineWithLedger]

end Refine

namespace RecordedMarket

variable [NeZero k] {a : ℝ} {Y : Type*} [MeasurableSpace Y]

def ChartContinuationBorel (ha : 0 < a) (finish : RecordedMarket k a → Dialogue (Fin k) Y) : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    BorelFamily (fun C : ChartTable k Q => finish (ofChart C ha))

theorem dialogue_bind_assoc {I X Z W : Type*} (d : Dialogue I X)
    (f : X → Dialogue I Z) (g : Z → Dialogue I W) :
    (d.bind f).bind g = d.bind (fun x => (f x).bind g) := by
  induction d with
  | ret => rfl
  | ask q _ ih =>
    simp only [Dialogue.bind]
    congr
    exact funext ih

private theorem borel_halvesThen [DecidableEq P] (ha : 0 < a) (p : P) (owner : Fin k)
    (yes no : RecordedMarket k a → Dialogue (Fin k) Y)
    (hy : ChartContinuationBorel ha yes) (hn : ChartContinuationBorel ha no) :
    BorelFamily (fun C : ChartTable k P =>
      ((ofChart C ha).queryHalve ha p owner).bind (fun out => out.elim (no (ofChart C ha)) yes)) := by
  classical
  have ask : BorelFamily (fun C : ChartTable k P => C.halves p owner) :=
    (borel_chartSplit owner).comp ((measurable_chartTable_cells p).prodMk
      (((measurable_chart_total owner).comp (measurable_chartTable_cells p)).div measurable_const))
  have good : BorelFamily (fun x : HalvingInput k P => yes (ofChart (refineOrEmbed p owner x) ha)) :=
    (hy (Option P)).comp (measurable_refineOrEmbed p owner)
  have bad : BorelFamily (fun x : HalvingInput k P => no (ofChart x.1 ha)) :=
    (hn P).comp measurable_fst
  have cond := BorelFamily.ite (measurableSet_halvingLedger p owner) good bad
  have both := ask.bind (f := fun C out => if C.HalvingLedger p owner out then
    yes (ofChart (refineOrEmbed p owner (C, out)) ha) else no (ofChart C ha)) cond
  convert both using 1
  funext C
  rw [queryHalve, dialogue_bind_assoc]
  congr
  funext out
  change ((if h : C.HalvingLedger p owner out then
    Dialogue.ret (some (ofChart (C.refineWithLedger h) ha)) else Dialogue.ret none).bind
      (fun out => out.elim (no (ofChart C ha)) yes)) = _
  by_cases h : C.HalvingLedger p owner out
  · rw [dif_pos h, if_pos h]
    unfold refineOrEmbed
    rw [dif_pos h]
    rfl
  · rw [dif_neg h, if_neg h]
    rfl

theorem borel_runEpoch_bind (ha : 0 < a) (fuel : ℕ)
    (finish : RecordedMarket k a → Dialogue (Fin k) Y)
    (hf : ChartContinuationBorel ha finish) :
    ChartContinuationBorel ha (fun s => (runEpoch ha fuel s).bind finish) := by
  classical
  induction fuel with
  | zero => exact hf
  | succ fuel ih =>
    intro Q _ _
    let recurse (s : RecordedMarket k a) := (runEpoch ha fuel s).bind finish
    let after (p : Q) (i : Fin k) (C : ChartTable k Q) :=
      ((ofChart C ha).queryHalve ha p i).bind (fun out => out.elim (finish (ofChart C ha)) recurse)
    have searchOwner (p : Q) :
        BorelFamily (fun C : ChartTable k Q => after p ((ofChart C ha).tightOwner p) C) := by
      have h := borel_findCases (fun i => measurableSet_tightOwner ha p i)
        (fun i => borel_halvesThen ha p i recurse finish ih hf)
        (borel_halvesThen ha p 0 recurse finish ih hf) (Finset.univ : Finset (Fin k)).toList
      convert h using 1
      funext C
      let pick := (Finset.univ : Finset (Fin k)).toList.find? (fun i =>
        decide ((ofChart C ha).clearing.scale i * C.numeric.raw i p = (ofChart C ha).price p))
      have ht : (ofChart C ha).tightOwner p = pick.getD 0 := rfl
      change after p ((ofChart C ha).tightOwner p) C = pick.elim (after p 0 C) (fun i => after p i C)
      rw [ht]
      cases pick <;> rfl
    let test (p : Q) (C : ChartTable k Q) := 4 * a < (ofChart C ha).price p
    let decision (p : Q) (C : ChartTable k Q) : Decidable (test p C) := Classical.propDecidable _
    have searchCell := @borel_findCases (Fin k) (ChartTable k Q) Y Q _ _ _ test decision
      (fun p C => after p ((ofChart C ha).tightOwner p) C)
      (fun C => finish (ofChart C ha)) (fun p => measurableSet_oversize ha p) searchOwner
      (hf Q) (Finset.univ : Finset Q).toList
    convert searchCell using 1
    funext C
    change ((runEpoch ha (fuel + 1) (ofChart C ha)).bind finish) = _
    rw [runEpoch]
    let pick := (Finset.univ : Finset Q).toList.find? (fun p => @decide (test p C) (decision p C))
    have hp : (ofChart C ha).oversized = pick := by
      unfold oversized pick
      apply congrArg (fun f : Q → Bool => (Finset.univ : Finset Q).toList.find? f)
      funext q
      by_cases h : 4 * a < (ofChart C ha).price q <;> simp [test, h]
    rw [hp]
    change _ = pick.elim (finish (ofChart C ha)) (fun p => after p ((ofChart C ha).tightOwner p) C)
    cases pick
    · rfl
    · simp only [Option.elim_some, after, dialogue_bind_assoc, recurse]
      congr
      funext out
      cases out <;> rfl

end RecordedMarket

end
end Cake.Cubic.Market
