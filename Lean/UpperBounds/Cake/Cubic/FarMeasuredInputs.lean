import Cake.Cubic.SplitTrialFar
import Cake.Cubic.DrainEntryMeasurable
import Cake.Cubic.ReferenceControllerMeasurable
import Cake.Cubic.ChartSampleFeasible
import Batteries.Tactic.OpenPrivate

/-! The failed-histogram market and forcing scan are Borel computations
on the cached histograms and the actual two-row replies. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Market.RecordedMarket
open MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section

open private measurable_filter_finite from Cake.Cubic.DrainEntryMeasurable
open private measurable_findFirst from Cake.Cubic.ReferenceControllerMeasurable

variable {n : ℕ} {P : Type} [Fintype P]

local instance farFinsets (X : Type*) : MeasurableSpace (Finset X) := ⊤
local instance farSingletons (X : Type*) : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩

theorem measurable_histogramDiscrepancy (row ref : Fin n) :
    Measurable (fun H : ChartTable n P => histogramDiscrepancy H row ref) :=
  (Finset.measurable_sum _ (fun p _ =>
    (continuous_abs.measurable.comp ((measurable_chartTable_raw row p).sub
      (measurable_chartTable_raw ref p))))).div_const _

theorem measurable_failedHistogramRow (ref : Fin n) (β : ℝ) :
    Measurable (fun H : ChartTable n P => failedHistogramRow H ref β) :=
  measurable_findFirst (fun row => measurableSet_lt measurable_const (measurable_histogramDiscrepancy row ref)) _

theorem measurable_disagreementUnion (row ref : Fin n) :
    Measurable (fun H : ChartTable n P => disagreementUnion H row ref) := by
  have eq := measurable_filter_finite (test := fun p (H : ChartTable n P) =>
    H.numeric.raw ref p < H.numeric.raw row p)
    (fun p => measurableSet_lt (measurable_chartTable_raw ref p) (measurable_chartTable_raw row p))
  exact eq

private theorem total_flatMap (i : Fin n) (charts : P → List (Cell n)) (ids : List P) :
    total i (ids.flatMap charts) = (ids.map (total i ∘ charts)).sum := by
  induction ids with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, total_append, Function.comp_apply, ih]

private theorem total_selected (H : ChartTable n P) (i : Fin n) (s : Finset P) :
    total i (s.toList.flatMap H.cells) = ∑ p ∈ s, total i (H.cells p) := by
  rw [total_flatMap, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset]
  rfl

def cachedSubbanks (H : ChartTable n P) (row ref : Fin n) : ChartTable n Bool where
  cells := separatedParents H (disagreementUnion H row ref)
  cell_nonneg i b := by
    cases b <;> simp only [separatedParents, total_selected] <;>
      exact Finset.sum_nonneg (fun p _ => H.cell_nonneg i p)
  row_pos i := by
    rw [Fintype.sum_bool]
    simp only [separatedParents, total_selected]
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    exact H.row_pos i

theorem cachedSubbanks_eq {v : Fin n → Valuation} (H : ChartTable n P)
    (row ref : Fin n) (sound : ∀ p, Sound v (H.cells p)) :
    cachedSubbanks H row ref = twoSubbanks H (disagreementUnion H row ref) v sound := rfl

theorem measurable_cachedSubbanks (row ref : Fin n) :
    Measurable (fun H : ChartTable n P => cachedSubbanks H row ref) := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda
  intro b
  let f (x : Finset P × ChartTable n P) := separatedParents x.2 x.1 b
  have fm : Measurable f := by
    apply measurable_from_prod_countable_right
    intro s
    let keys := if b then s.toList else (Finset.univ \ s).toList
    change Measurable (fun H : ChartTable n P => separatedParents H s b)
    have read : Measurable (fun H : ChartTable n P => keys.flatMap H.cells) := by
      induction keys with
      | nil => exact measurable_const
      | cons k ks ih => exact measurable_list_append.comp ((measurable_chartTable_cells k).prodMk ih)
    cases b <;> simpa only [keys, Bool.false_eq_true, if_false, if_true, separatedParents] using read
  exact fm.comp ((measurable_disagreementUnion row ref).prodMk measurable_id)

theorem forcingPieces_feasible {v : Fin n → Valuation} (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (cached : Sound v C) (stepPos : 0 < forcingStep scale owner center C) :
    Dialogue.Feasible v (forcingPiecesDialogue scale owner center C) := by
  have repricer (marks : List ℝ) : Dialogue.Feasible v (priceRetainedPrefixes C marks) := by
    induction marks with
    | nil => exact .ret _
    | cons x xs ih =>
      unfold priceRetainedPrefixes
      exact (Dialogue.Feasible.gather (fun i => readPrefix_feasible v i C x)).bind_all _
        (fun _ => ih.bind_all _ (fun _ => .ret _))
  unfold forcingPiecesDialogue
  apply Dialogue.Feasible.bind_all
  · apply Dialogue.Feasible.gather
    intro j
    unfold scanReading
    have fits := scanTargets_interior stepPos j
    exact (mark_feasible v owner C cached _ fits.1.le fits.2.le).bind_all _
      (fun x => (readPrefix_feasible v center C x).bind_all _ (fun _ => .ret _))
  · intro _
    unfold repriceSlices
    exact (repricer _).bind_all _ (fun _ => .ret _)

section Recorded

variable [NeZero n] [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P] {a : ℝ}

private theorem chooseMaximum_at {X Y : Type*} (f : P → X → ℝ) (g : P → Y → ℝ)
    (order : List P) (deflt : P) (x : X) (y : Y) (same : ∀ p, f p x = g p y) :
    chooseMaximum f order deflt x = chooseMaximum g order deflt y := by
  unfold chooseMaximum
  induction order with
  | nil => rfl
  | cons p ps ih =>
    have yes : scoreMaximal f p x ↔ scoreMaximal g p y := by
      unfold scoreMaximal
      simp_rw [same]
    by_cases pass : scoreMaximal f p x
    · simp only [selectFirst, if_pos pass, if_pos (yes.mp pass)]
    · simp only [selectFirst, if_neg pass, if_neg (fun ng => pass (yes.mpr ng))]
      exact ih

theorem measurable_scaledDifference (ha : 0 < a) (row ref : Fin n) (p : P) :
    Measurable (fun C : ChartTable n P => (ofChart C ha).scaledDifference row ref p) :=
  ((measurable_ofChart_scale ha row).mul (measurable_chartTable_raw row p)).sub
    ((measurable_ofChart_scale ha ref).mul (measurable_chartTable_raw ref p))

theorem measurable_disagreementCell (ha : 0 < a) (row ref : Fin n) :
    Measurable (fun C : ChartTable n P => (ofChart C ha).disagreementCell row ref) := by
  by_cases existsCell : Nonempty P
  · let score (p : P) (C : ChartTable n P) := |(ofChart C ha).scaledDifference row ref p|
    have choice := measurable_chooseMaximum (score := score)
      (fun p => continuous_abs.measurable.comp (measurable_scaledDifference ha row ref p))
      Finset.univ.toList (Classical.choice existsCell)
    convert choice using 1
    funext C
    unfold RecordedMarket.disagreementCell
    change chooseMaximum (fun p : P => fun _ : Unit => |(ofChart C ha).scaledDifference row ref p|)
      Finset.univ.toList (Classical.choice existsCell) () =
      chooseMaximum score Finset.univ.toList (Classical.choice existsCell) C
    exact chooseMaximum_at (P := P) _ _ _ _ () C (fun _ => rfl)
  · intro s _
    have empty : (fun C : ChartTable n P => (ofChart C ha).disagreementCell row ref) ⁻¹' s = ∅ := by
      ext C
      exact (existsCell (ofChart C ha).hasCell).elim
    rw [empty]
    exact MeasurableSet.empty

theorem measurable_disagreementSign (ha : 0 < a) (row ref : Fin n) :
    Measurable (fun C : ChartTable n P =>
      (ofChart C ha).scaledDifference row ref ((ofChart C ha).disagreementCell row ref)) := by
  have d : Measurable (fun p : P × ChartTable n P => (ofChart p.2 ha).scaledDifference row ref p.1) :=
    measurable_from_prod_countable_right (measurable_scaledDifference ha row ref)
  change Measurable ((fun p : P × ChartTable n P => (ofChart p.2 ha).scaledDifference row ref p.1) ∘
    (fun C => ((ofChart C ha).disagreementCell row ref,C)))
  exact d.comp ((measurable_disagreementCell ha row ref).prodMk measurable_id)

theorem measurable_disagreementOwner (ha : 0 < a) (row ref : Fin n) :
    Measurable (fun C : ChartTable n P => (ofChart C ha).disagreementOwner row ref) :=
  measurable_const.ite (measurableSet_le measurable_const (measurable_disagreementSign ha row ref)) measurable_const

theorem measurable_disagreementCenter (ha : 0 < a) (row ref : Fin n) :
    Measurable (fun C : ChartTable n P => (ofChart C ha).disagreementCenter row ref) :=
  measurable_const.ite (measurableSet_le measurable_const (measurable_disagreementSign ha row ref)) measurable_const

theorem measurable_disagreementChart (ha : 0 < a) (row ref : Fin n) :
    Measurable (fun C : ChartTable n P => (ofChart C ha).chart.cells ((ofChart C ha).disagreementCell row ref)) := by
  have cells : Measurable (fun p : P × ChartTable n P => p.2.cells p.1) :=
    measurable_from_prod_countable_right measurable_chartTable_cells
  change Measurable ((fun p : P × ChartTable n P => p.2.cells p.1) ∘
    (fun C => ((ofChart C ha).disagreementCell row ref,C)))
  exact cells.comp ((measurable_disagreementCell ha row ref).prodMk measurable_id)

end Recorded
end
end Cake.Cubic
