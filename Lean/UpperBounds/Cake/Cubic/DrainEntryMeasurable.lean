import Cake.Cubic.DrainTrialEntry
import Cake.Cubic.DrainCouponContinuation
import Cake.Cubic.MarketMeasurablePrepare
import Batteries.Tactic.OpenPrivate

/-! The groups and unused cleanup charts of a recorded market are Borel
functions of its cached raw values. The finite market cell shape may
change as part of the measurable market continuation. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
open private measurableEmbedding_sigmaInclusion from Cake.Cubic.ChartMeasurable

variable {n : ℕ} {X A : Type*} [MeasurableSpace X]

local instance discreteFinset (A : Type*) : MeasurableSpace (Finset A) := ⊤

local instance recordedListSingleton [MeasurableSpace A] [MeasurableSingletonClass A] :
    MeasurableSingletonClass (List A) where
  measurableSet_singleton l := by
    let t := List.equivSigmaTuple l
    have ht : MeasurableSet ({t} : Set (Σ k, Fin k → A)) := by
      have mem := (measurableEmbedding_sigmaInclusion (F := fun k => Fin k → A) t.1).measurableSet_image.mpr
        (measurableSet_singleton t.2)
      simpa only [Set.image_singleton] using mem
    have m := (comap_measurable (List.equivSigmaTuple (α := A))) ht
    have eq : (List.equivSigmaTuple (α := A)) ⁻¹' {t} = {l} := by
      ext x
      change List.equivSigmaTuple x = List.equivSigmaTuple l ↔ x = l
      exact List.equivSigmaTuple.injective.eq_iff
    rwa [eq] at m

def DrainTrialInput.fields (D : DrainTrialInput n) :=
  (D.scale, D.u, D.groups, D.baseAwards, D.baseCredit, D.baseMargin, D.baseCleanup)

instance : MeasurableSpace (DrainTrialInput n) :=
  MeasurableSpace.comap DrainTrialInput.fields inferInstance

theorem DrainTrialInput.measurable_of_fields {D : X → DrainTrialInput n}
    (h : Measurable (DrainTrialInput.fields ∘ D)) : Measurable D :=
  measurable_comap_iff.mpr h

theorem DrainTrialInput.measurable_fields :
    Measurable (DrainTrialInput.fields (n := n)) :=
  comap_measurable _

private theorem measurable_filter_finite [Fintype A] {test : A → X → Prop}
    (passes : ∀ a, MeasurableSet {x | test a x}) :
    Measurable (fun x => (Finset.univ : Finset A).filter (fun a => test a x)) := by
  apply measurable_to_countable'
  intro s
  have eq : (fun x => (Finset.univ : Finset A).filter (fun a => test a x)) ⁻¹' {s} =
      ⋂ a, if a ∈ s then {x | test a x} else {x | ¬ test a x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_iInter]
    apply forall_congr'
    intro a
    by_cases h : a ∈ s <;> simp [h]
  rw [eq]
  exact MeasurableSet.iInter fun a => by
    split
    · exact passes a
    · exact (passes a).compl

private theorem measurable_signedTotal [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {value : X → A → ℝ} (measured : ∀ a, Measurable (fun x => value x a)) :
    Measurable (fun z : List A × X => signedTotal (value z.2) z.1) := by
  apply measurable_from_prod_countable_right
  intro l
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact (measured a).add ih

private theorem measurable_excessScan [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {value : X → A → ℝ} (measured : ∀ a, Measurable (fun x => value x a)) {u : X → ℝ}
    (uMeas : Measurable u) :
    Measurable (fun z : List A × X => excessScan (value z.2) (u z.2) z.1) := by
  apply measurable_from_prod_countable_right
  intro l
  have step (a : A) {current : X → List (List A) × List A} (hm : Measurable current) :
      Measurable (fun x => excessStep (value x) (u x) (current x) a) := by
    let next := fun x => (current x).2 ++ [a]
    have nm : Measurable next :=
      measurable_list_append.comp (hm.snd.prodMk measurable_const)
    have test : MeasurableSet {x | u x ≤ signedTotal (value x) (next x)} :=
      measurableSet_le uMeas ((measurable_signedTotal measured).comp (nm.prodMk measurable_id))
    have completed : Measurable (fun x => ((current x).1 ++ [next x], ([] : List A))) :=
      (measurable_list_append.comp (hm.fst.prodMk
        (measurable_list_cons.comp (nm.prodMk measurable_const)))).prodMk measurable_const
    exact completed.ite test (hm.fst.prodMk nm)
  have fold (ls : List A) {state : X → List (List A) × List A} (stateMeasured : Measurable state) :
      Measurable (fun x => ls.foldl (excessStep (value x) (u x)) (state x)) := by
    induction ls generalizing state with
    | nil => exact stateMeasured
    | cons a ls ih => exact ih (step a stateMeasured)
  exact fold l measurable_const

namespace Market.RecordedMarket

variable {k : ℕ} [NeZero k] {a : ℝ} {P : Type} [Fintype P] [DecidableEq P]

variable [MeasurableSpace P] [MeasurableSingletonClass P]

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
theorem measurable_rawScale (ha : 0 < a) :
    Measurable (fun C : ChartTable k P => (ofChart C ha).rawScale) :=
  measurable_pi_lambda _ fun i =>
    (measurable_ofChart_scale ha i).div (measurable_chartTable_total i)

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
theorem measurable_privateFraction (ha : 0 < a) (h : Fin k) (p : P) :
    Measurable (fun C : ChartTable k P => (ofChart C ha).clearing.fraction h p) := by
  change Measurable (fun C : ChartTable k P =>
    reconstructedFraction a (selectedVector C.numeric.raw a) h p)
  exact measurable_selectedFraction (fun C : ChartTable k P => C.numeric.raw) (fun _ => a)
    measurable_chartTable_raw measurable_const h p

private def chartPrivateGroups (C : ChartTable k P) (ha : 0 < a) (h : Fin k)
    (excluded : Option P) : List (List P) × List P :=
  excessScan (fun p => (C.numeric.selectedClearing ha.le).scale h * C.numeric.raw h p)
    (4*a) (usablePrivateCells (C.numeric.selectedClearing ha.le).fraction h excluded).toList

private def chartCleanup (C : ChartTable k P) (ha : 0 < a) (excluded : Option P) : Finset P :=
  (Finset.univ.filter fun p => excluded ≠ some p) \
    Finset.univ.biUnion (fun h => (chartPrivateGroups C ha h excluded).1.flatten.toFinset)

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem measurable_marketGroupRow (ha : 0 < a) (h : Fin k) (p : P) :
    Measurable (fun C : ChartTable k P => (C.numeric.selectedClearing ha.le).scale h * C.numeric.raw h p) :=
  (measurable_ofChart_scale ha h).mul (measurable_chartTable_raw h p)

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem measurable_usablePrivateCells (ha : 0 < a) (h : Fin k) (excluded : Option P) :
    Measurable (fun C : ChartTable k P =>
      usablePrivateCells (C.numeric.selectedClearing ha.le).fraction h excluded) := by
  have select (p : P) : MeasurableSet
      {C : ChartTable k P | (C.numeric.selectedClearing ha.le).fraction h p = 1 ∧ excluded ≠ some p} := by
    by_cases same : excluded = some p
    · simp [same]
    · have one : MeasurableSet {C : ChartTable k P |
          (C.numeric.selectedClearing ha.le).fraction h p = 1} :=
        measurableSet_eq_fun (measurable_privateFraction ha h p) (measurable_const (a := (1 : ℝ)))
      simpa [same] using one
  have filter := measurable_filter_finite (test := fun p (C : ChartTable k P) =>
    (C.numeric.selectedClearing ha.le).fraction h p = 1 ∧ excluded ≠ some p) select
  convert filter using 1
  funext C
  ext p
  simp only [usablePrivateCells_mem, Finset.mem_filter, Finset.mem_univ, true_and]

theorem measurable_privateGroups (ha : 0 < a) (h : Fin k) (excluded : Option P) :
    Measurable (fun C : ChartTable k P => chartPrivateGroups C ha h excluded) := by
  let value (C : ChartTable k P) (p : P) :=
    (C.numeric.selectedClearing ha.le).scale h * C.numeric.raw h p
  unfold chartPrivateGroups
  let arr : ChartTable k P → List P × ChartTable k P := fun C =>
    ((usablePrivateCells (C.numeric.selectedClearing ha.le).fraction h excluded).toList, C)
  have arrM : Measurable arr :=
    ((measurable_of_countable (Finset.toList : Finset P → List P)).comp
      (measurable_usablePrivateCells ha h excluded)).prodMk measurable_id
  have scan : Measurable (fun z : List P × ChartTable k P =>
      excessScan (value z.2) (4*a) z.1) :=
    measurable_excessScan (value := value) (measurable_marketGroupRow ha h) (u := fun _ => 4*a) measurable_const
  change Measurable ((fun z : List P × ChartTable k P =>
    excessScan (value z.2) (4*a) z.1) ∘ arr)
  exact scan.comp arrM

private theorem measurable_groupChart (ha : 0 < a) :
    Measurable (fun z : List P × ChartTable k P => (ofChart z.2 ha).groupChart z.1) := by
  apply measurable_from_prod_countable_right
  intro xs
  induction xs with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact measurable_list_append.comp ((measurable_chartTable_cells p).prodMk ih)

theorem measurable_marketGroups (ha : 0 < a) (excluded : Option P) :
    Measurable (fun C : ChartTable k P => fun h =>
      (chartPrivateGroups C ha h excluded).1.map (fun xs => xs.flatMap C.cells)) := by
  have lookup : Measurable (fun z : List (List P) × ChartTable k P =>
      z.1.map (ofChart z.2 ha).groupChart) := by
    apply measurable_from_prod_countable_right
    intro xs
    induction xs with
    | nil => exact measurable_const
    | cons xs xss ih =>
      have chart : Measurable (fun C : ChartTable k P => (ofChart C ha).groupChart xs) :=
        (measurable_groupChart ha).comp (measurable_const.prodMk measurable_id)
      exact measurable_list_cons.comp (chart.prodMk ih)
  exact measurable_pi_lambda _ fun h =>
    lookup.comp ((measurable_privateGroups ha h excluded).fst.prodMk measurable_id)

theorem measurable_marketCleanup (ha : 0 < a) (excluded : Option P) :
    Measurable (fun C : ChartTable k P =>
      (chartCleanup C ha excluded).toList.map C.cells) := by
  have used : Measurable (fun C : ChartTable k P => fun h =>
      (chartPrivateGroups C ha h excluded).1.flatten.toFinset) := by
    apply measurable_pi_lambda
    intro h
    exact (measurable_of_countable (fun xs : List (List P) => xs.flatten.toFinset)).comp
      (measurable_privateGroups ha h excluded).fst
  have names : Measurable (fun C : ChartTable k P => chartCleanup C ha excluded) :=
    (measurable_of_countable (fun ids : Fin k → Finset P =>
      (Finset.univ.filter (fun p => excluded ≠ some p)) \ Finset.univ.biUnion ids)).comp used
  have lookup : Measurable (fun z : Finset P × ChartTable k P => z.1.toList.map z.2.cells) := by
    have row (entries : List P) : Measurable (fun C : ChartTable k P => entries.map C.cells) := by
      induction entries with
      | nil => exact measurable_const
      | cons p ps ih => exact measurable_list_cons.comp ((measurable_chartTable_cells p).prodMk ih)
    exact measurable_from_prod_countable_right fun p => row p.toList
  exact lookup.comp (names.prodMk measurable_id)

theorem measurable_independentDrain (ha : 0 < a) :
    Measurable (fun C : ChartTable k P =>
      (ofChart C ha).drainInput none (fun _ => []) (fun _ => 0) (fun _ _ => 0) []) := by
  apply DrainTrialInput.measurable_of_fields
  exact (measurable_rawScale ha).prodMk (measurable_const.prodMk
    ((measurable_marketGroups ha none).prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk (measurable_marketCleanup ha none))))))

theorem borel_prepareIndependentDrain (u : ℝ) (hu : 0 < u) (hub : u ≤ budget (Fin k)) :
    ChartContinuationBorel (div_pos budget_pos (by norm_num))
      (fun s => (prepareDialogue u hu hub s).bind fun t =>
        Dialogue.ret (t.drainInput none (fun _ => []) (fun _ => 0) (fun _ _ => 0) [])) := by
  apply borel_prepareDialogue_bind u hu hub
  intro Q _ _
  letI : MeasurableSpace Q := ⊤
  letI : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  exact Dialogue.BorelFamily.ret (measurable_independentDrain (div_pos hu (by norm_num)))

end Market.RecordedMarket
end
end Cake.Cubic
