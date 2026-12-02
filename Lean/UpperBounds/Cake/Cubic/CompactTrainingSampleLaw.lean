import Cake.Cubic.GroupedTrainingLaw

/-! Compact training samples the original whole bank, where an irregular
parent can have zero mass in an observer's row. Such a tag has probability
zero; the exact tagged product law still holds on the other parents. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n g m : ℕ}

theorem groupedPoints_law_nonnegative {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (i : Fin n) (fallback : Fin g) (stock : Stock g n) {v : Fin n → Valuation}
    (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total i (stock j))
    (allPos : 0 < ∑ j, total i (stock j))
    {seed : E → Fin m → UnitPoint × UnitPoint} (seedMeas : Measurable seed)
    (seedLaw : μ.map seed = Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit))
    (output : E → Fin m → GroupedSample g n)
    (certified : ∀ tape a, (output tape a).1 =
      weightedTag (stockWeights i stock) fallback (seed tape a).1 ∧
      (output tape a).2.Correct v i (stock (output tape a).1) (seed tape a).2) :
    μ.map (fun tape a => ((output tape a).1, (output tape a).2.point)) =
      Measure.pi (fun _ : Fin m => stockSampleLaw v i stock) := by
  let layout (j : Fin g) := virtualChartLayout (stock j)
  let row (j : Fin g) := (layout j).joined (v i)
  have mass (j : Fin g) : (row j).mass 0 (layout j).length = total i (stock j) :=
    ((layout j).joined_total (v i)).trans (virtualChartLayout_total v i (stock j) (sound j))
  have rowPositive (j : Fin g) (positive : 0 < total i (stock j)) : 0 < (row j).mass 0 (layout j).length :=
    mass j ▸ positive
  have inv (j : Fin g) : ∃ f : UnitPoint → ℝ, Measurable f ∧
      (0 < total i (stock j) → (∀ u, f u ∈ Icc 0 (layout j).length) ∧
        ∀ u, (row j).mass 0 (f u) = u.val * (row j).mass 0 (layout j).length) := by
    by_cases pos : 0 < total i (stock j)
    · obtain ⟨f,mf,within,amount⟩ := exists_measurable_value_mark (row j) (rowPositive j pos)
      exact ⟨f,mf, fun _ => ⟨within,amount⟩⟩
    · exact ⟨fun _ => 0,measurable_const, fun h => (pos h).elim⟩
  choose f fMeas fSpec using inv
  have zeroWeight (j : Fin g) (bad : ¬ 0 < total i (stock j)) : stockWeights i stock j = 0 := by
    simp [stockWeights, le_antisymm (le_of_not_gt bad) (nonnegative j)]
  let inside (j : Fin g) (u : UnitPoint) : Fin g × ℝ := (j, f j u)
  have insideMeas (j : Fin g) : Measurable (inside j) := measurable_const.prodMk (fMeas j)
  let read := weightedSample (stockWeights i stock) fallback inside
  have readMeas : Measurable read :=
    weightedSample_measurable (stockWeights i stock) fallback insideMeas
  have single : (uniformUnit.prod uniformUnit).map read = stockSampleLaw v i stock := by
    rw [weightedSample_law (stockWeights i stock) (stockWeights_nonneg i stock nonnegative)
      (stockWeights_sum i stock allPos) fallback insideMeas (fun j => uniformUnit.map (inside j)) (fun _ => rfl)]
    unfold stockSampleLaw
    congr 1
    funext j
    by_cases pos : 0 < total i (stock j)
    · have embed : Measurable (fun x : ℝ => (j,x)) := measurable_const.prodMk measurable_id
      rw [show inside j = (fun x : ℝ => (j,x)) ∘ f j from rfl, ← Measure.map_map embed (fMeas j),
        legal_value_draw_law (row j) (rowPositive j pos) (fSpec j pos).1 (fSpec j pos).2, mass j]
      rfl
    · simp [zeroWeight j pos]
  let tagged := fun tape (a : Fin m) => ((output tape a).1, (output tape a).2.point)
  let replayProduct (seeds : Fin m → UnitPoint × UnitPoint) (a : Fin m) := read (seeds a)
  have measurableProduct : Measurable replayProduct :=
    measurable_pi_lambda _ (fun a => readMeas.comp (measurable_pi_apply a))
  have good (a : Fin m) (j : Fin g) : ∀ᵐ tape ∂μ, 0 < total i (stock j) → ∀ x y : ℝ,
      (row j).mass 0 x = (seed tape a).2.val * (row j).mass 0 (layout j).length →
      (row j).mass 0 y = (seed tape a).2.val * (row j).mass 0 (layout j).length → x = y := by
    by_cases pos : 0 < total i (stock j)
    · have actual := ae_unique_value_mark (row j) (rowPositive j pos)
      let second : (Fin m → UnitPoint × UnitPoint) → UnitPoint := fun z => (z a).2
      have secondMeas : Measurable second := measurable_snd.comp (measurable_pi_apply a)
      have finalMeas : Measurable (second ∘ seed) := secondMeas.comp seedMeas
      have secondLaw : μ.map (second ∘ seed) = uniformUnit := by
        rw [← Measure.map_map secondMeas seedMeas, seedLaw]
        change (Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit)).map
          (Prod.snd ∘ Function.eval a) = _
        rw [← Measure.map_map measurable_snd (measurable_pi_apply a),
          (measurePreserving_eval (μ := fun _ : Fin m => uniformUnit.prod uniformUnit) a).map_eq]
        exact (measurePreserving_snd (μ := uniformUnit) (ν := uniformUnit)).map_eq
      rw [← secondLaw] at actual
      exact (ae_of_ae_map finalMeas.aemeasurable actual).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ h => (pos h).elim
  have goodTag (a : Fin m) : ∀ᵐ tape ∂μ,
      0 < total i (stock (weightedTag (stockWeights i stock) fallback (seed tape a).1)) := by
    let first : (Fin m → UnitPoint × UnitPoint) → UnitPoint := fun z => (z a).1
    have firstMeas : Measurable first := measurable_fst.comp (measurable_pi_apply a)
    have firstLaw : μ.map (first ∘ seed) = uniformUnit := by
      rw [← Measure.map_map firstMeas seedMeas, seedLaw]
      change (Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit)).map
        (Prod.fst ∘ Function.eval a) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply a),
        (measurePreserving_eval (μ := fun _ : Fin m => uniformUnit.prod uniformUnit) a).map_eq]
      exact (measurePreserving_fst (μ := uniformUnit) (ν := uniformUnit)).map_eq
    have goodUnit : ∀ᵐ u ∂uniformUnit, 0 < total i (stock (weightedTag (stockWeights i stock) fallback u)) := by
      have no (j : Fin g) : ∀ᵐ u ∂uniformUnit, ¬ 0 < total i (stock j) →
            weightedTag (stockWeights i stock) fallback u ≠ j := by
        by_cases pos : 0 < total i (stock j)
        · exact Filter.Eventually.of_forall fun _ hp => (hp pos).elim
        · have h := weightedTag_law (stockWeights i stock) (stockWeights_nonneg i stock nonnegative)
            (stockWeights_sum i stock allPos) fallback j
          rw [zeroWeight j pos, ENNReal.ofReal_zero, Measure.map_apply (weightedTag_measurable _ _) (measurableSet_singleton j)] at h
          have zero : ∀ᵐ u ∂uniformUnit, weightedTag (stockWeights i stock) fallback u ≠ j := by
            rw [ae_iff]
            have eq : weightedTag (stockWeights i stock) fallback ⁻¹' {j} =
                {u | weightedTag (stockWeights i stock) fallback u = j} := rfl
            rw [eq] at h
            simpa using h
          exact zero.mono fun _ h _ => h
      filter_upwards [ae_all_iff.mpr no] with u avoids
      by_contra bad
      exact avoids _ bad rfl
    rw [← firstLaw] at goodUnit
    exact ae_of_ae_map (firstMeas.comp seedMeas).aemeasurable goodUnit
  have same : tagged =ᵐ[μ] replayProduct ∘ seed := by
    have allGood : ∀ᵐ tape ∂μ, ∀ (a : Fin m) (j : Fin g), 0 < total i (stock j) → ∀ x y : ℝ,
        (row j).mass 0 x = (seed tape a).2.val * (row j).mass 0 (layout j).length →
        (row j).mass 0 y = (seed tape a).2.val * (row j).mass 0 (layout j).length → x = y :=
      ae_all_iff.mpr fun a => ae_all_iff.mpr (good a)
    filter_upwards [allGood, ae_all_iff.mpr goodTag] with tape legal positive
    funext a
    let pair := seed tape a
    let j := weightedTag (stockWeights i stock) fallback pair.1
    have cert := certified tape a
    have gEq : (output tape a).1 = j := cert.1
    have hits : (row j).mass 0 (output tape a).2.point =
        pair.2.val * (row j).mass 0 (layout j).length := by
      rw [mass, ← chartPrefix_joined]
      have value := cert.2.2.1
      change chartPrefix (v i) (stock (output tape a).1) (output tape a).2.point =
        pair.2.val * total i (stock (output tape a).1) at value
      simpa only [gEq] using value
    exact Prod.ext gEq (legal a j (positive a) _ _ hits ((fSpec j (positive a)).2 pair.2))
  change μ.map tagged = _
  rw [Measure.map_congr same, ← Measure.map_map measurableProduct seedMeas, seedLaw]
  haveI probability : IsProbabilityMeasure ((uniformUnit.prod uniformUnit).map read) :=
    Measure.isProbabilityMeasure_map readMeas.aemeasurable
  rw [Measure.pi_map_pi (μ := fun _ : Fin m => uniformUnit.prod uniformUnit) (fun _ =>
    readMeas.aemeasurable), single]



theorem groupedTrainingOutput_law_nonnegative (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (sound : ∀ j, Sound v (stock j))
    (nonnegative : ∀ j, 0 ≤ total i (stock j)) (positive : 0 < ∑ l, total i (stock l)) :
    tapeLaw.map (fun tape (a : Fin m) =>
      ((groupedTrainingOutput i fallback stock π tape a).1, (groupedTrainingOutput i fallback stock π tape a).2.point)) =
      Measure.pi (fun _ : Fin m => stockSampleLaw v i stock) :=
  groupedPoints_law_nonnegative tapeLaw i fallback stock sound nonnegative positive
    (SeedMachine.measurable_tapePairs m) (SeedMachine.tapePairs_law m) _
      (fun tape a => (groupedTrainingOutput_correct i fallback stock π sound nonnegative tape).1 a)

theorem isProbabilityMeasure_stockSampleLaw_nonnegative (v : Fin n → Valuation) (h : Fin n)
    (stock : Stock g n) (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total h (stock j))
    (positive : 0 < ∑ j, total h (stock j)) :
    IsProbabilityMeasure (stockSampleLaw v h stock) where
  measure_univ := by
    unfold stockSampleLaw
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have weighted (j : Fin g) :
        (ENNReal.ofReal (stockWeights h stock j) •
          (chartSampleLaw v h (stock j)).map (fun x => (j,x))) Set.univ =
          ENNReal.ofReal (stockWeights h stock j) := by
      by_cases pos : 0 < total h (stock j)
      · letI := isProbabilityMeasure_chartSampleLaw v h (stock j) (sound j) pos
        have tag : Measurable (fun x : ℝ => (j,x)) := measurable_const.prodMk measurable_id
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply tag MeasurableSet.univ, preimage_univ,
          measure_univ, mul_one]
      · have zero : total h (stock j) = 0 := le_antisymm (le_of_not_gt pos) (nonnegative j)
        simp [stockWeights,zero]
    simp_rw [weighted]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => stockWeights_nonneg h stock nonnegative j),
      stockWeights_sum h stock positive, ENNReal.ofReal_one]

end
end Cake.Cubic
