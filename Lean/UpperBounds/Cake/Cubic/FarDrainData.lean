import Cake.Cubic.FarForcingMeasurable
import Cake.Cubic.DrainRepairedEntry
import Cake.Cubic.DrainVariableRetry

/-! Record the forcing side, its certified cross margin, and the paid
drain input after the cut scan. The same prepared market is reused. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Market.RecordedMarket
open MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {a : ℝ} {P : Type} [Fintype P] [DecidableEq P]
  [MeasurableSpace P] [MeasurableSingletonClass P]

local instance dataFinsets : MeasurableSpace (Finset (Fin n)) := ⊤
local instance dataFinsetSingleton : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩

local instance dataOptionSingleton : MeasurableSingletonClass (Option (Fin n)) where
  measurableSet_singleton value := by
    have singleton : MeasurableSet ({optionCoordinates value} : Set (Fin n ⊕ Unit)) := by
      cases value with
      | none => simpa [optionCoordinates] using (measurableSet_singleton ()).inr_image (α := Fin n)
      | some g => simpa [optionCoordinates] using (measurableSet_singleton g).inl_image (β := Unit)
    have measured := measurable_optionCoordinates singleton
    have eq : optionCoordinates ⁻¹' ({optionCoordinates value} : Set (Fin n ⊕ Unit)) = {value} := by
      ext y
      cases value <;> cases y <;> simp [optionCoordinates]
    rwa [eq] at measured

abbrev ForcingResult (n : ℕ) := List (List (Cell n)) × ForcingAward n
abbrev FarDrainData (n : ℕ) := DrainTrialInput.EnteringDrain n × Finset (Fin n) × ℝ

theorem measurable_forcingAllocated (i : Fin n) :
    Measurable (fun z : ForcingResult n => z.2.allocated z.1 i) := by
  have charts : Measurable (fun z : List (List (Cell n)) × Option (Fin n) =>
      z.2.elim [] (forcingFeature z.1)) := by
    apply measurable_from_prod_countable_left
    intro tag
    cases tag with
    | none => exact measurable_const
    | some g => exact measurable_forcingFeature g
  exact charts.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
    (measurable_ForcingAward_feature.comp measurable_snd)))

theorem measurable_forcingLeftover : Measurable (fun z : ForcingResult n => z.2.leftover z.1) := by
  let leftover (z : (Fin n → Option (Fin n)) × List (List (Cell n))) :=
    let used := Finset.univ.biUnion (fun i => (z.1 i).toFinset)
    z.2.headD [] ++ ((Finset.univ \ used).toList.map (forcingFeature z.2)).flatten
  have assemble : Measurable leftover := by
    apply measurable_from_prod_countable_right
    intro feature
    let names := (Finset.univ \ Finset.univ.biUnion (fun i => (feature i).toFinset)).toList
    have parts : Measurable (fun pieces : List (List (Cell n)) => names.map (forcingFeature pieces)) := by
      induction names with
      | nil => exact measurable_const
      | cons g gs ih => exact measurable_list_cons.comp ((measurable_forcingFeature g).prodMk ih)
    have first : Measurable (fun pieces : List (List (Cell n)) => pieces.headD []) := by
      convert (DrainReserve.measurable_list_getD_fixed ([] : List (Cell n)) 0) using 1
      funext p
      cases p <;> rfl
    exact measurable_list_append.comp (first.prodMk (measurable_list_flatten.comp parts))
  exact assemble.comp ((measurable_ForcingAward_feature.comp measurable_snd).prodMk measurable_fst)

theorem measurable_ForcingAward_mem (i : Fin n) :
    MeasurableSet {r : ForcingResult n | i ∈ r.2.high} :=
  (measurable_ForcingAward_high.comp measurable_snd) (MeasurableSet.of_discrete (s := {S | i ∈ S}))

def forcingDrainPacket (s : RecordedMarket n a) (p : s.Cell) (owner center : Fin n)
    (f : ForcingResult n) : FarDrainData n :=
  ((s.forcingDrainInput (fun _ => []) owner center p f.1 f.2,s.normalize),
    f.2.high, forcingGap s.rawScale owner center (s.chart.cells p) / (2 * (n : ℝ)))

def forcingDrainFixed (C : ChartTable n P) (ha : 0 < a) (p : P) (owner center : Fin n)
    (f : ForcingResult n) : FarDrainData n := forcingDrainPacket (ofChart C ha) p owner center f

theorem measurable_forcingDrainFixed (ha : 0 < a) (p : P) (owner center : Fin n) :
    Measurable (fun z : ChartTable n P × ForcingResult n => forcingDrainFixed z.1 ha p owner center z.2) := by
  let X := ChartTable n P × ForcingResult n
  let s (z : X) := ofChart z.1 ha
  have scale : Measurable (fun z : X => (s z).rawScale) := (measurable_rawScale ha).comp measurable_fst
  have norm : Measurable (fun z : X => (s z).normalize) := measurable_pi_lambda _ fun i =>
    ((measurable_chartTable_total i).inv).comp measurable_fst
  have high : Measurable (fun z : X => z.2.2.high) := measurable_ForcingAward_high.comp measurable_snd.snd
  have groups : Measurable (fun z : X => fun h =>
      ((s z).privateGroups h (some p)).1.map (s z).groupChart) := by
    exact (measurable_marketGroups ha (some p)).comp measurable_fst
  have cleanup : Measurable (fun z : X => ((s z).cleanupIndices (some p)).toList.map z.1.cells) :=
    (measurable_marketCleanup ha (some p)).comp measurable_fst
  have margin : Measurable (fun z : X => forcingGap (s z).rawScale owner center (z.1.cells p) /
      (2 * (n : ℝ))) :=
    ((measurable_forcingGap owner center).comp
      (scale.prodMk ((measurable_chartTable_cells p).comp measurable_fst))).div_const _
  have baseCredit : Measurable (fun z : X => fun i =>
      repairOldCredit (s z).rawScale (fun _ => []) i + z.2.2.credits i) := by
    have repaired := measurable_repairOldCredit.comp (scale.prodMk
      (measurable_const (a := (fun _ : Fin n => ([] : PricedGroup n)))))
    have source := measurable_ForcingAward_credits.comp (measurable_snd.snd : Measurable (Prod.snd ∘ (Prod.snd : X → ForcingResult n)))
    apply measurable_pi_lambda
    intro i
    exact ((measurable_pi_apply i).comp repaired).add ((measurable_pi_apply i).comp source)
  have baseAwards : Measurable (fun z : X => fun i =>
      repairOldAwards (s z).rawScale (fun _ => []) i ++ z.2.2.allocated z.2.1 i) :=
    measurable_pi_lambda _ fun i => (measurable_forcingAllocated i).comp measurable_snd
  have margins : Measurable (fun z : X => (s z).forcingDrainMargin owner center p z.2.2) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    have first := (measurable_ForcingAward_mem i).preimage (measurable_snd : Measurable (Prod.snd : X → ForcingResult n))
    have second := (measurable_ForcingAward_mem j).preimage (measurable_snd : Measurable (Prod.snd : X → ForcingResult n))
    have same : MeasurableSet {z : X | i ∈ z.2.2.high ↔ j ∈ z.2.2.high} := by
      have eq : {z : X | i ∈ z.2.2.high ↔ j ∈ z.2.2.high} =
          {z : X | i ∈ z.2.2.high} ∩ {z : X | j ∈ z.2.2.high} ∪
            ({z : X | i ∈ z.2.2.high}ᶜ ∩ {z : X | j ∈ z.2.2.high}ᶜ) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      rw [eq]
      exact (first.inter second).union (first.compl.inter second.compl)
    unfold forcingDrainMargin
    exact measurable_const.ite same margin
  have leftover : Measurable (fun z : X => [z.2.2.leftover z.2.1]) :=
    measurable_list_cons.comp ((measurable_forcingLeftover.comp measurable_snd).prodMk measurable_const)
  have paid : Measurable (fun z : X => (s z).forcingDrainInput (fun _ => []) owner center p z.2.1 z.2.2) := by
    apply DrainTrialInput.measurable_of_fields
    exact scale.prodMk (measurable_const.prodMk (groups.prodMk (baseAwards.prodMk
      (baseCredit.prodMk (margins.prodMk (measurable_list_append.comp (leftover.prodMk cleanup)))))))
  exact (paid.prodMk norm).prodMk (high.prodMk margin)

end
end Cake.Cubic
