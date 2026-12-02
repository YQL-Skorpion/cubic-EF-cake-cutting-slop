import Cake.Cubic.CompactTrialIrregular
import Cake.Cubic.MarketMeasurableEpoch
import Cake.Cubic.ForcingMeasurable

/-! Borel replay of compact parent refinement, including the dynamic
number of cuts within a recorded interval chart. -/

namespace Cake.Cubic

open NearCubic NearCubic.Dialogue NearCubic.Physical Market MeasureTheory Set
open scoped Classical
noncomputable section

variable {k q : ℕ}

private abbrev Cells (k : ℕ) := List (Cell k)
private abbrev Pieces (k : ℕ) := List (Cells k)

theorem borel_cutReferenceParents (i : Fin k) (cuts : ℕ) :
    BorelFamily (fun p : Cells k × ℝ => cutReferenceParents i p.2 cuts p.1) := by
  induction cuts with
  | zero =>
    simpa only [cutReferenceParents, Function.comp_def] using BorelFamily.ret (ι := Fin k)
      (measurable_list_cons.comp (measurable_fst.prodMk (measurable_const (a := ([] : Pieces k)))))
  | succ cuts ih =>
    let Input := Cells k × ℝ
    let Halves := Cells k × Cells k
    have rem : BorelFamily (fun x : Input × Halves => cutReferenceParents i x.1.2 cuts x.2.2) :=
      ih.comp (measurable_snd.snd.prodMk measurable_fst.snd)
    have glue : BorelFamily (fun x : (Input × Halves) × Pieces k =>
        Dialogue.ret (ι := Fin k) (x.1.2.1 :: x.2)) :=
      BorelFamily.ret (measurable_list_cons.comp (measurable_fst.snd.fst.prodMk measurable_snd))
    have next := rem.bind (f := fun x tail => Dialogue.ret (x.2.1 :: tail)) glue
    exact (borel_chartSplit i).bind (f := fun x out =>
      (cutReferenceParents i x.2 cuts out.2).bind (fun tail => Dialogue.ret (out.1 :: tail))) next

theorem borel_compactRefinePiece (i : Fin k) :
    BorelFamily (fun p : Cells k × ℝ => compactRefinePiece i p.2 p.1) := by
  have count : Measurable (fun p : Cells k × ℝ => scanMarks (total i p.1) p.2) :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp
      (Nat.measurable_ceil.comp (((measurable_chart_total i).comp measurable_fst).div measurable_snd))
  apply borel_natural_index (d := fun m (p : Cells k × ℝ) =>
    cutReferenceParents i (total i p.1 / ((m + 1 : ℕ) : ℝ)) m p.1) count
  intro m
  exact (borel_cutReferenceParents i m).comp (measurable_fst.prodMk
    (((measurable_chart_total i).comp measurable_fst).div_const ((m + 1 : ℕ) : ℝ)))

theorem borel_compactRefineList (i : Fin k) :
    BorelFamily (fun p : Pieces k × ℝ => compactRefineList i p.2 p.1) := by
  apply borel_from_list_prod
  intro count
  induction count with
  | zero => simpa only [List.ofFn_zero, compactRefineList] using BorelFamily.ret measurable_const
  | succ count ih =>
    let Input := (Fin (count + 1) → Cells k) × ℝ
    have head : Measurable (fun x : Input => x.1 0) :=
      (measurable_pi_apply _).comp measurable_fst
    have tail : Measurable (fun x : Input => fun j : Fin count => x.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have first := (borel_compactRefinePiece i).comp (head.prodMk measurable_snd)
    have rest := ih.comp ((tail.comp measurable_fst).prodMk
      (measurable_fst.snd : Measurable (fun x : Input × Pieces k => x.1.2)))
    have join : BorelFamily (fun x : (Input × Pieces k) × Pieces k =>
        Dialogue.ret (ι := Fin k) (x.1.2 ++ x.2)) :=
      BorelFamily.ret (measurable_list_append.comp (measurable_fst.snd.prodMk measurable_snd))
    have both := first.bind (f := fun (x : Input) sub =>
      (compactRefineList i x.2 (List.ofFn fun j : Fin count => x.1 j.succ)).bind
        (fun tail => Dialogue.ret (sub ++ tail)))
      (rest.bind (f := fun x tail => Dialogue.ret (x.2 ++ tail)) join)
    simpa only [List.ofFn_succ, compactRefineList, Function.comp_def] using both

theorem measurable_compactRawUnit (i : Fin k) :
    Measurable (fun H : ChartTable k (Fin q) => compactRawUnit H i) :=
  (measurable_chartTable_total i).div_const _

theorem measurableSet_compactHeavy (p : Fin q) (i : Fin k) :
    MeasurableSet {H : ChartTable k (Fin q) | compactHeavy H p i} :=
  measurableSet_lt (measurable_const.mul (measurable_compactRawUnit i))
    ((measurable_chart_total i).comp (measurable_chartTable_cells p))

theorem borel_compactRefineRows (p : Fin q) (rows : List (Fin k)) :
    BorelFamily (fun z : ChartTable k (Fin q) × Pieces k => compactRefineRows z.1 p rows z.2) := by
  induction rows with
  | nil => exact BorelFamily.ret measurable_snd
  | cons i rows ih =>
    let Input := ChartTable k (Fin q) × Pieces k
    have branch : MeasurableSet {z : Input | compactHeavy z.1 p i} :=
      measurable_fst (measurableSet_compactHeavy p i)
    have read : BorelFamily (fun z : Input => compactRefineList i (compactRawUnit z.1 i) z.2) :=
      (borel_compactRefineList i).comp (measurable_snd.prodMk
        ((measurable_compactRawUnit i).comp measurable_fst))
    have step : BorelFamily (fun x : Input × Pieces k => compactRefineRows x.1.1 p rows x.2) :=
      ih.comp (measurable_fst.fst.prodMk measurable_snd)
    exact BorelFamily.ite branch (read.bind step) ih

theorem borel_compactRefineParent (p : Fin q) :
    BorelFamily (fun H : ChartTable k (Fin q) => compactRefineParent H p) :=
  (borel_compactRefineRows p (List.finRange k)).comp (measurable_id.prodMk
    (measurable_list_cons.comp ((measurable_chartTable_cells p).prodMk
      (measurable_const (a := ([] : Pieces k))))))

theorem borel_compactRefineParents (parents : List (Fin q)) :
    BorelFamily (fun H : ChartTable k (Fin q) => compactRefineParents H parents) := by
  induction parents with
  | nil => exact BorelFamily.ret measurable_const
  | cons p rest ih =>
    have next := ih.comp (measurable_fst : Measurable (Prod.fst : ChartTable k (Fin q) × Pieces k → _))
    have join : BorelFamily (fun x : (ChartTable k (Fin q) × Pieces k) × Pieces k =>
        Dialogue.ret (ι := Fin k) (x.1.2 ++ x.2)) :=
      BorelFamily.ret (measurable_list_append.comp (measurable_fst.snd.prodMk measurable_snd))
    exact (borel_compactRefineParent p).bind (next.bind
      (f := fun x tail => Dialogue.ret (x.2 ++ tail)) join)

theorem measurableSet_compactIrregular_mem (p : Fin q) :
    MeasurableSet {H : ChartTable k (Fin q) | p ∈ compactIrregular H} := by
  rw [show {H : ChartTable k (Fin q) | p ∈ compactIrregular H} =
    ⋃ i : Fin k, {H : ChartTable k (Fin q) | H.numeric.raw i p < (1 / (q : ℝ)) / 2} ∪
      {H : ChartTable k (Fin q) | 2 * (1 / (q : ℝ)) < H.numeric.raw i p} by
        ext H
        simp [compactIrregular, irregularParents]]
  exact MeasurableSet.iUnion fun i => (measurableSet_lt (measurable_chartTable_raw i p) measurable_const).union
    (measurableSet_lt measurable_const (measurable_chartTable_raw i p))

local instance compactParentSetMeasurable : MeasurableSpace (Finset (Fin q)) := ⊤
local instance compactParentSetSingleton : MeasurableSingletonClass (Finset (Fin q)) := ⟨fun _ => trivial⟩

private theorem measurable_compactIrregular :
    Measurable (compactIrregular (k := k) (q := q)) := by
  apply measurable_to_countable'
  intro s
  change MeasurableSet {H : ChartTable k (Fin q) | compactIrregular H = s}
  rw [show {H : ChartTable k (Fin q) | compactIrregular H = s} =
      ⋂ p : Fin q, if p ∈ s then {H | p ∈ compactIrregular H} else {H | p ∉ compactIrregular H} by
        ext H
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
        apply forall_congr'
        intro p
        by_cases h : p ∈ s <;> simp [h]]
  apply MeasurableSet.iInter
  intro p
  by_cases hp : p ∈ s
  · simpa only [if_pos hp] using measurableSet_compactIrregular_mem (k := k) p
  · simpa only [if_neg hp, Set.compl_setOf] using (measurableSet_compactIrregular_mem (k := k) p).compl

theorem borel_compactRefineIrregular :
    BorelFamily (fun H : ChartTable k (Fin q) => compactRefineIrregular H) := by
  intro start steps
  have observed : Measurable (fun z : Finset (Fin q) × (ChartTable k (Fin q) × AnswerTape) =>
      ((compactRefineParents z.2.1 z.1.toList).replay z.2.2 start steps).observation) :=
    measurable_from_prod_countable_right (fun selected => borel_compactRefineParents selected.toList start steps)
  exact observed.comp ((measurable_compactIrregular.comp measurable_fst).prodMk measurable_id)

end
end Cake.Cubic
