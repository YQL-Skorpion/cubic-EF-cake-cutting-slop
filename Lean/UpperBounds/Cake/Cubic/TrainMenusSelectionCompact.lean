import Cake.Cubic.TrainMenusCompact

/-! Borel numerical fields for the fixed-eligibility compact final menu.
The validity tests, the zero-height branch and the high-side comparisons use
only the recorded table. -/

namespace Cake.Cubic

open Credits MeasureTheory Finset Set
open scoped Classical

noncomputable section

variable {I G F : Type*} [Fintype I]

namespace CenterRound

variable {v : MenuTable I F} {offer : G → Finset F} {h : I} {b : ℝ} {live : Finset G}

theorem height_eq_maximumUtility (M : CenterRound v offer h b live) :
    M.height = maximumUtility h M.utility := by
  apply le_antisymm
  · unfold height
    apply Finset.max'_le
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.le_sup' _ (Finset.mem_univ i)
  · unfold maximumUtility
    exact Finset.sup'_le _ _ fun i _ => M.utility_le_height i

theorem final_credit_formula (M : CenterRound v offer h b live) (i : I) :
    M.chooseFinal.credits i = if 0 < M.height then
      if selectedThreshold (M.height, M.utility) < M.utility i then
        M.credit i - selectedThreshold (M.height, M.utility) else b
      else M.credit i := by
  by_cases hp : 0 < M.height
  · rw [chooseFinal, dif_pos hp, if_pos hp]
    change (if i ∈ Finset.univ.filter (fun x => selectedThreshold (M.height, M.utility) < M.utility x)
      then M.credit i - selectedThreshold (M.height, M.utility) else b) = _
    simp
  · rw [chooseFinal, dif_neg hp, if_neg hp]
    rfl

theorem final_value_formula (M : CenterRound v offer h b live) (i j : I) :
    M.chooseFinal.values i j = if 0 < M.height then
      if selectedThreshold (M.height, M.utility) < M.utility j then featureValue v i (M.feature j) else 0
      else featureValue v i (M.feature j) := by
  by_cases hp : 0 < M.height
  · rw [chooseFinal, dif_pos hp, if_pos hp]
    change featureValue v i
      (if j ∈ Finset.univ.filter (fun x => selectedThreshold (M.height, M.utility) < M.utility x)
        then M.feature j else none) = _
    by_cases hj : selectedThreshold (M.height, M.utility) < M.utility j <;> simp [hj, featureValue]
  · rw [chooseFinal, dif_neg hp, if_neg hp]
    rfl

theorem final_high_iff (M : CenterRound v offer h b live) (i : I) :
    i ∈ M.chooseFinal.high ↔ 0 < M.height ∧ selectedThreshold (M.height, M.utility) < M.utility i := by
  by_cases hp : 0 < M.height
  · rw [chooseFinal, dif_pos hp]
    change i ∈ Finset.univ.filter (fun x => selectedThreshold (M.height, M.utility) < M.utility x) ↔ _
    simp [hp]
  · rw [chooseFinal, dif_neg hp]
    simp [FinalChoice.high, hp]

/-- Domain where all offered features have values in the specified range. -/
abbrev ValidTable (offer : G → Finset F) (b : ℝ) := ↥(boundedOfferTable (I := I) offer b)

def fromTable (offer : G → Finset F) (h : I) (live : Finset G) {b : ℝ} (hb : 0 ≤ b)
    (v : ValidTable (I := I) offer b) : CenterRound v.val offer h b live :=
  chooseRound v.val offer h b live hb v.property

theorem measurable_fromTable_utility (offer : G → Finset F) (h : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) :
    Measurable (fun v : ValidTable (I := I) offer b => (fromTable offer h live hb v).utility) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun v : ValidTable (I := I) offer b =>
    selectedMenuUtility (fun g : live => offer g.val) h b v.val i)
  exact (measurable_selectedMenuUtility _ h b i).comp measurable_subtype_coe

theorem measurable_fromTable_height (offer : G → Finset F) (h : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) :
    Measurable (fun v : ValidTable (I := I) offer b => (fromTable offer h live hb v).height) := by
  simp only [height_eq_maximumUtility]
  exact (measurable_maximumUtility h).comp (measurable_fromTable_utility offer h live hb)

theorem measurableSet_fromTable_final_high (offer : G → Finset F) (h i : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) : MeasurableSet
      {v : ValidTable (I := I) offer b | i ∈ (fromTable offer h live hb v).chooseFinal.high} := by
  let C := fromTable offer h live hb
  let input (v : ValidTable (I := I) offer b) : UtilityInput I := ((C v).height, (C v).utility)
  have hi : Measurable input := (measurable_fromTable_height offer h live hb).prodMk
    (measurable_fromTable_utility offer h live hb)
  have hp : MeasurableSet {v : ValidTable (I := I) offer b | 0 < (C v).height} :=
    measurableSet_lt measurable_const (measurable_fromTable_height offer h live hb)
  have eq : {v : ValidTable (I := I) offer b | i ∈ (C v).chooseFinal.high} =
      {v | 0 < (C v).height} ∩ input ⁻¹' {x | selectedThreshold x < x.2 i} := by
    ext x
    simp [input, final_high_iff]
  change MeasurableSet {v | i ∈ (C v).chooseFinal.high}
  rw [eq]
  exact hp.inter (hi (measurableSet_selectedThreshold_high i))

theorem measurable_fromTable_final_credit (offer : G → Finset F) (h i : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) :
    Measurable (fun v : ValidTable (I := I) offer b => (fromTable offer h live hb v).chooseFinal.credits i) := by
  classical
  let C := fromTable offer h live hb
  let z (v : ValidTable (I := I) offer b) := selectedThreshold ((C v).height, (C v).utility)
  have hHeight := measurable_fromTable_height offer h live hb
  have hUtil := measurable_fromTable_utility offer h live hb
  have hz : Measurable z := measurable_selectedThreshold.comp (hHeight.prodMk hUtil)
  have hc : Measurable (fun v => (C v).credit i) := by
    change Measurable (fun v : ValidTable (I := I) offer b =>
      selectedMenuCredit (fun g : live => offer g.val) h b v.val i)
    exact (measurable_selectedMenuCredit _ _ _ _).comp measurable_subtype_coe
  have hp : MeasurableSet {v : ValidTable (I := I) offer b | 0 < (C v).height} :=
    measurableSet_lt measurable_const hHeight
  have hm : MeasurableSet {v : ValidTable (I := I) offer b | z v < (C v).utility i} :=
    measurableSet_lt hz ((measurable_pi_apply i).comp hUtil)
  simp only [final_credit_formula]
  have hdiff : Measurable (fun v => (C v).credit i - z v) := hc.sub hz
  exact (hdiff.ite hm measurable_const).ite hp hc

theorem measurable_fromTable_final_value (offer : G → Finset F) (h i j : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) :
    Measurable (fun v : ValidTable (I := I) offer b => (fromTable offer h live hb v).chooseFinal.values i j) := by
  classical
  let C := fromTable offer h live hb
  let z (v : ValidTable (I := I) offer b) := selectedThreshold ((C v).height, (C v).utility)
  have hHeight := measurable_fromTable_height offer h live hb
  have hUtil := measurable_fromTable_utility offer h live hb
  have hz : Measurable z := measurable_selectedThreshold.comp (hHeight.prodMk hUtil)
  have hv : Measurable (fun v => featureValue v.val i ((C v).feature j)) := by
    change Measurable (fun v : ValidTable (I := I) offer b =>
      featureValue v.val i (selectedMenuFeature (fun g : live => offer g.val) h v.val j))
    exact (measurable_selectedMenuFeature_value _ h i j).comp measurable_subtype_coe
  have hp : MeasurableSet {v : ValidTable (I := I) offer b | 0 < (C v).height} :=
    measurableSet_lt measurable_const hHeight
  have hm : MeasurableSet {v : ValidTable (I := I) offer b | z v < (C v).utility j} :=
    measurableSet_lt hz ((measurable_pi_apply j).comp hUtil)
  simp only [final_value_formula]
  exact (hv.ite hm measurable_const).ite hp hv

/-- Each original group is retired by a Borel test, so later eligibility
can branch over the finitely many possible sets of retired groups. -/
theorem measurableSet_fromTable_retired (offer : G → Finset F) (h : I) (live : Finset G)
    {b : ℝ} (hb : 0 ≤ b) (g : G) : MeasurableSet
      {v : ValidTable (I := I) offer b | g ∈ (fromTable offer h live hb v).retired} := by
  letI : MeasurableSpace (Option G) := ⊤
  letI : MeasurableSingletonClass (Option G) := ⟨fun _ => trivial⟩
  letI : MeasurableSpace (Option ↥live) := ⊤
  letI : MeasurableSingletonClass (Option ↥live) := ⟨fun _ => trivial⟩
  let C := fromTable offer h live hb
  have ma (i : I) : Measurable (fun v => (C v).assignedGroup i) := by
    change Measurable (fun v : ValidTable (I := I) offer b =>
      (selectedMenuGroup (fun j : live => offer j.val) h v.val i).map Subtype.val)
    exact (measurable_of_finite (fun a : Option ↥live => a.map Subtype.val)).comp
      ((measurable_selectedMenuGroup _ h i).comp measurable_subtype_coe)
  have repr : {v : ValidTable (I := I) offer b | g ∈ (C v).retired} =
      ⋃ i, {v | (C v).assignedGroup i = some g} := by
    ext v
    simp [(C v).mem_retired_iff]
  change MeasurableSet {v | g ∈ (C v).retired}
  rw [repr]
  exact MeasurableSet.iUnion fun i => ma i (measurableSet_singleton (some g))

end CenterRound

end

end Cake.Cubic
