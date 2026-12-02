import Cake.Cubic.GroupedTrainingLaw
import Cake.Cubic.DrainTrainingPhysical

/-! The physical two-menu training phase learns small bad endpoint mass
even when the menus and the groups they retire depend on their samples. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Finset Set
open scoped ENNReal Classical
noncomputable section

variable {n g m : ℕ}

def stockEndpointFeature (v : Fin n → Valuation) (stock : Stock g n) (scale : Fin n → ℝ)
    (h i : Fin n) (whole : Bool) (z : Fin g × ℝ) : ℝ :=
  trueEndpointFeature v (stock z.1) scale h i whole z.2

theorem measurable_stockEndpointFeature (v : Fin n → Valuation) (stock : Stock g n)
    (scale : Fin n → ℝ) (h i : Fin n) (whole : Bool) :
    Measurable (stockEndpointFeature v stock scale h i whole) :=
  measurable_from_prod_countable_right (fun j =>
    measurable_trueEndpointFeature v (stock j) scale h i whole)

def stockEndpointMass (v : Fin n → Valuation) (h : Fin n) (stock : Stock g n)
    (bad : Set (Fin g × ℝ)) (j : Fin g) : ℝ :=
  let L := virtualChartLayout (stock j)
  (((L.joined (v h)).measure.restrict (Ioc 0 L.length)).real (Prod.mk j ⁻¹' bad))

theorem stockSampleLaw_apply (v : Fin n → Valuation) (h : Fin n) (fallback : Fin g)
    (stock : Stock g n) (positive : ∀ j, 0 < total h (stock j)) {E : Set (Fin g × ℝ)}
    (measurableE : MeasurableSet E) :
    stockSampleLaw v h stock E =
      ENNReal.ofReal ((∑ j, stockEndpointMass v h stock E j) / ∑ j, total h (stock j)) := by
  let totalMass := ∑ j, total h (stock j)
  have totalPositive : 0 < totalMass :=
    Finset.sum_pos' (fun j _ => (positive j).le) ⟨fallback, Finset.mem_univ _, positive fallback⟩
  unfold stockSampleLaw
  rw [Measure.sum_apply _ measurableE, tsum_fintype]
  calc
    _ = ∑ j, ENNReal.ofReal (stockEndpointMass v h stock E j / totalMass) := by
      apply Finset.sum_congr rfl
      intro j _
      let L := virtualChartLayout (stock j)
      let μ := (L.joined (v h)).measure.restrict (Ioc 0 L.length)
      let event := Prod.mk j ⁻¹' E
      have embed : Measurable (fun x : ℝ => (j,x)) := measurable_const.prodMk measurable_id
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply embed measurableE,
        chartSampleLaw, Measure.smul_apply, smul_eq_mul]
      change ENNReal.ofReal (total h (stock j) / totalMass) *
          ((ENNReal.ofReal (total h (stock j)))⁻¹ * μ event) =
        ENNReal.ofReal (μ.real event / totalMass)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ event), ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos (positive j),
        ← ENNReal.ofReal_mul (div_nonneg (positive j).le totalPositive.le)]
      congr 1
      field_simp [(positive j).ne', totalPositive.ne']
      rfl
    _ = _ := by
      have nonnegative (j : Fin g) : 0 ≤ stockEndpointMass v h stock E j / totalMass :=
        div_nonneg measureReal_nonneg totalPositive.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => nonnegative j), ← Finset.sum_div]

theorem stockEndpointMass_le_of_sampleLaw (v : Fin n → Valuation) (h : Fin n) (fallback : Fin g)
    (stock : Stock g n) (positive : ∀ j, 0 < total h (stock j)) {E : Set (Fin g × ℝ)}
    (measurableE : MeasurableSet E) {ε : ℝ} (εnonnegative : 0 ≤ ε)
    (bound : stockSampleLaw v h stock E ≤ ENNReal.ofReal ε) :
    (∑ j, stockEndpointMass v h stock E j) ≤ ε * ∑ j, total h (stock j) := by
  have totalPositive : 0 < ∑ j, total h (stock j) :=
    Finset.sum_pos' (fun j _ => (positive j).le) ⟨fallback, Finset.mem_univ _, positive fallback⟩
  rw [stockSampleLaw_apply v h fallback stock positive measurableE,
    ENNReal.ofReal_le_ofReal_iff εnonnegative] at bound
  exact (div_le_iff₀ totalPositive).mp bound

theorem isProbabilityMeasure_stockSampleLaw (v : Fin n → Valuation) (h : Fin n)
    (fallback : Fin g) (stock : Stock g n) (sound : ∀ j, Sound v (stock j))
    (positive : ∀ j, 0 < total h (stock j)) :
    IsProbabilityMeasure (stockSampleLaw v h stock) where
  measure_univ := by
    unfold stockSampleLaw
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have chartFull (j : Fin g) :
        ((chartSampleLaw v h (stock j)).map (fun x => (j,x))) Set.univ = 1 := by
      letI := isProbabilityMeasure_chartSampleLaw v h (stock j) (sound j) (positive j)
      have embed : Measurable (fun x : ℝ => (j,x)) := measurable_const.prodMk measurable_id
      rw [Measure.map_apply embed MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp_rw [Measure.smul_apply, smul_eq_mul, chartFull, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => stockWeights_nonneg h stock (fun j => (positive j).le) j)]
    rw [stockWeights_sum h stock (Finset.sum_pos' (fun j _ => (positive j).le)
      ⟨fallback, Finset.mem_univ _, positive fallback⟩), ENNReal.ofReal_one]

def groupedTrainingPoints (h : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (a : Fin m) :
    Fin g × ℝ :=
  let o := groupedTrainingOutput h fallback stock π tape a
  (o.1, o.2.point)

theorem measurable_groupedTrainingPoints (h : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) :
    Measurable (groupedTrainingPoints (m := m) h fallback stock π) := by
  apply measurable_pi_lambda
  intro a
  exact (measurable_fst.prodMk (measurable_sample_point.comp measurable_snd)).comp
    ((measurable_pi_apply a).comp (measurable_groupedTrainingOutput h fallback stock π))

theorem drainTraining_rate (decay : ℕ) {ε : ℝ} (εpositive : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ n g : ℕ, 0 < n → ∀ (v : Fin n → Valuation) (π : ReplyPolicy v)
      (h : Fin n) (fallback : Fin g) (stock : Stock g n),
      (∀ j, Sound v (stock j)) → (∀ j, 0 < total h (stock j)) →
      ∀ scale : Fin n → ℝ,
      tapeLaw {tape | groupedTrainingPoints (m := C*n) h fallback stock π tape ∈
        trainingFailure (stockSampleLaw v h stock) (fun i => stockEndpointFeature v stock scale h i false)
          Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)} ≤ (2⁻¹ : ℝ≥0∞) ^ (decay*n) := by
  obtain ⟨C, hC, bound⟩ := exists_uniform_linear_training_sample 2 decay εpositive
  refine ⟨C,hC,?_⟩
  intro n g hn v π h fallback stock sound positive scale
  letI := isProbabilityMeasure_stockSampleLaw v h fallback stock sound positive
  let f := fun i => stockEndpointFeature v stock scale h i false
  let μ := stockSampleLaw v h stock
  let points := groupedTrainingPoints (m := C*n) h fallback stock π
  have features i : Measurable (f i) := measurable_stockEndpointFeature v stock scale h i false
  have measured : MeasurableSet
      (trainingFailure (A := Fin (C*n)) μ f Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)) :=
    measurableSet_trainingFailure μ features measurable_fst MeasurableSet.univ _ _
  change tapeLaw (points ⁻¹' trainingFailure μ f Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)) ≤ _
  rw [← Measure.map_apply (measurable_groupedTrainingPoints h fallback stock π) measured,
    show tapeLaw.map points = sampleLaw μ from groupedTrainingOutput_law h fallback stock π sound positive]
  exact bound (Fin g × ℝ) (Fin g) n hn μ f features Prod.fst measurable_fst Set.univ MeasurableSet.univ

theorem drainTraining_bad_mass_of_success (v : Fin n → Valuation) (π : ReplyPolicy v)
    (h : Fin n) (fallback : Fin g) (stock : Stock g n) (scale : Fin n → ℝ)
    (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total h (stock j))
    (tape : RandomTape) (u : ℝ) (ε : ℝ≥0∞)
    (good : groupedTrainingPoints (m := m) h fallback stock π tape ∉
      trainingFailure (stockSampleLaw v h stock) (fun i => stockEndpointFeature v stock scale h i false)
        Prod.fst Set.univ (2*n) ε) :
    let T := groupedFeatureTable stock (groupedTrainingOutput (m := m) h fallback stock π tape)
    ∀ run : T.DrainRun scale Finset.univ h u Finset.univ,
      stockSampleLaw v h stock
        (thresholdSet (fun i => stockEndpointFeature v stock scale h i false) Prod.fst Set.univ
          (Finset.univ \ run.remaining)
          (fun i => learnedThreshold (T.featureValue scale) (T.offers Finset.univ false) h run.remaining i))
        ≤ ε := by
  dsimp only
  intro run
  by_contra! much
  apply good
  let T := groupedFeatureTable stock (groupedTrainingOutput (m := m) h fallback stock π tape)
  have valid : T.Valid v := groupedTrainingOutput_features_valid h fallback stock π sound nonnegative tape
  refine ⟨_, _, ?_, much, ?_⟩
  · have counted := run.deletion_count
    simp only [Fintype.card_fin] at counted
    have same : (Finset.univ \ run.remaining).card ≤ 2 * (n-1) := by
      convert counted using 2
      ext j
      simp
    exact same.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · apply Set.disjoint_left.mpr
    rintro z ⟨a, rfl⟩
    rintro ⟨_, hremain, i, above⟩
    have remains : T.group a ∈ run.remaining := by
      by_contra missing
      exact hremain (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missing⟩)
    have pass := T.drainSamplePass_actual scale Finset.univ h u Finset.univ valid run
      (Finset.mem_univ a) remains i
    exact (not_lt_of_ge pass) above

end
end Cake.Cubic
