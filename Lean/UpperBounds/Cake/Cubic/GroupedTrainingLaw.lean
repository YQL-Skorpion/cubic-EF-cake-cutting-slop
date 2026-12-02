import Cake.Cubic.GroupedTraining
import Cake.Cubic.SeedPairs
import Cake.Cubic.TrainingMachineRate

/-! The tagged product law of the actual grouped samples. Even if the
oracle uses other draws when deciding a mark, almost-sure uniqueness on
each positive-mass group identifies the returned point. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n g m : ℕ}

def stockSampleLaw (v : Fin n → Valuation) (i : Fin n) (stock : Stock g n) :
    Measure (Fin g × ℝ) :=
  Measure.sum (fun j => ENNReal.ofReal (stockWeights i stock j) •
    (chartSampleLaw v i (stock j)).map (fun x => (j,x)))

theorem stockWeights_nonneg (i : Fin n) (stock : Stock g n) (nonnegative : ∀ j, 0 ≤ total i (stock j))
    (j : Fin g) : 0 ≤ stockWeights i stock j :=
  div_nonneg (nonnegative j) (Finset.sum_nonneg (fun l _ => nonnegative l))

theorem stockWeights_sum (i : Fin n) (stock : Stock g n) (positive : 0 < ∑ l, total i (stock l)) :
    (∑ j, stockWeights i stock j) = 1 := by
  simp only [stockWeights, ← Finset.sum_div, div_self positive.ne']

theorem groupedPoints_law {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (i : Fin n) (fallback : Fin g) (stock : Stock g n) {v : Fin n → Valuation}
    (sound : ∀ j, Sound v (stock j)) (positive : ∀ j, 0 < total i (stock j))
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
  have rowPositive (j : Fin g) : 0 < (row j).mass 0 (layout j).length := mass j ▸ positive j
  choose f fMeas fInside fHits using fun j => exists_measurable_value_mark (row j) (rowPositive j)
  let inside (j : Fin g) (u : UnitPoint) : Fin g × ℝ := (j, f j u)
  have insideMeas (j : Fin g) : Measurable (inside j) := measurable_const.prodMk (fMeas j)
  let read := weightedSample (stockWeights i stock) fallback inside
  have readMeas : Measurable read :=
    weightedSample_measurable (stockWeights i stock) fallback insideMeas
  have one (j : Fin g) :
      uniformUnit.map (inside j) = (chartSampleLaw v i (stock j)).map (fun x => (j,x)) := by
    have embed : Measurable (fun x : ℝ => (j,x)) := measurable_const.prodMk measurable_id
    rw [show inside j = (fun x : ℝ => (j,x)) ∘ f j from rfl,
      ← Measure.map_map embed (fMeas j),
      legal_value_draw_law (row j) (rowPositive j) (fInside j) (fHits j), mass j]
    rfl
  have allPos : 0 < ∑ j, total i (stock j) :=
    Finset.sum_pos' (fun j _ => (positive j).le) ⟨fallback, Finset.mem_univ _, positive fallback⟩
  have single : (uniformUnit.prod uniformUnit).map read = stockSampleLaw v i stock :=
    weightedSample_law (stockWeights i stock) (stockWeights_nonneg i stock (fun j => (positive j).le))
      (stockWeights_sum i stock allPos) fallback insideMeas _ one
  let tagged := fun tape (a : Fin m) => ((output tape a).1, (output tape a).2.point)
  let replayProduct (seeds : Fin m → UnitPoint × UnitPoint) (a : Fin m) := read (seeds a)
  have measurableProduct : Measurable replayProduct :=
    measurable_pi_lambda _ (fun a => readMeas.comp (measurable_pi_apply a))
  have good (a : Fin m) (j : Fin g) : ∀ᵐ tape ∂μ, ∀ x y : ℝ,
      (row j).mass 0 x = (seed tape a).2.val * (row j).mass 0 (layout j).length →
      (row j).mass 0 y = (seed tape a).2.val * (row j).mass 0 (layout j).length → x = y := by
    have actual := ae_unique_value_mark (row j) (rowPositive j)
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
    exact ae_of_ae_map finalMeas.aemeasurable actual
  have same : tagged =ᵐ[μ] replayProduct ∘ seed := by
    have allGood : ∀ᵐ tape ∂μ, ∀ (a : Fin m) (j : Fin g) (x y : ℝ),
        (row j).mass 0 x = (seed tape a).2.val * (row j).mass 0 (layout j).length →
        (row j).mass 0 y = (seed tape a).2.val * (row j).mass 0 (layout j).length → x = y :=
      ae_all_iff.mpr fun a => ae_all_iff.mpr (good a)
    filter_upwards [allGood] with tape legal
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
    exact Prod.ext gEq (legal a j _ _ hits (fHits j pair.2))
  change μ.map tagged = _
  rw [Measure.map_congr same, ← Measure.map_map measurableProduct seedMeas, seedLaw]
  haveI probability : IsProbabilityMeasure ((uniformUnit.prod uniformUnit).map read) :=
    Measure.isProbabilityMeasure_map readMeas.aemeasurable
  rw [Measure.pi_map_pi (μ := fun _ : Fin m => uniformUnit.prod uniformUnit) (fun _ =>
    readMeas.aemeasurable), single]

theorem groupedTrainingOutput_law (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (sound : ∀ j, Sound v (stock j))
    (positive : ∀ j, 0 < total i (stock j)) :
    tapeLaw.map (fun tape (a : Fin m) =>
      ((groupedTrainingOutput i fallback stock π tape a).1,
        (groupedTrainingOutput i fallback stock π tape a).2.point)) =
      Measure.pi (fun _ : Fin m => stockSampleLaw v i stock) :=
  groupedPoints_law tapeLaw i fallback stock sound positive (SeedMachine.measurable_tapePairs m)
    (SeedMachine.tapePairs_law m) _ (fun tape a =>
      (groupedTrainingOutput_correct i fallback stock π sound (fun j => (positive j).le) tape).1 a)

end
end Cake.Cubic
