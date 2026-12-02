import Cake.Cubic.FreshSuffix

/-! Compose two successive drain stages by conditioning on their recorded
first input. The bound allows arbitrary dependence in each measurable
rejection section. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

theorem product_rejection_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {early : Set X} (earlyMeasurable : MeasurableSet early) {reject : Set (X × Y)}
    (measurable : MeasurableSet reject) {later : ℝ≥0∞}
    (sectionBound : ∀ x ∉ early, ν (Prod.mk x ⁻¹' reject) ≤ later) :
    (μ.prod ν) reject ≤ μ early + later := by
  rw [Measure.prod_apply measurable]
  have rows (x : X) : ν (Prod.mk x ⁻¹' reject) ≤ early.indicator (fun _ => 1) x + later := by
    by_cases hx : x ∈ early
    · rw [indicator_of_mem hx]
      have mass : ν (Prod.mk x ⁻¹' reject) ≤ 1 := by
        calc
          _ ≤ ν univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      exact mass.trans le_self_add
    · rw [indicator_of_notMem hx, zero_add]
      exact sectionBound x hx
  refine (lintegral_mono rows).trans ?_
  rw [lintegral_add_left (measurable_const.indicator earlyMeasurable), lintegral_indicator_const earlyMeasurable,
    lintegral_const, measure_univ, one_mul, mul_one]

theorem RandomProtocol.fixed_stage_failure_le {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}
    (p : RandomProtocol ι) (π : ReplyPolicy v) (k : ℕ)
    {reject : Set (History × RandomTape)} (measurable : MeasurableSet reject)
    {early : Set History} (earlyMeasurable : MeasurableSet early) {later : ℝ≥0∞}
    (sections : ∀ tape, p.state π tape k ∉ early →
      tapeLaw (Prod.mk (p.state π tape k) ⁻¹' reject) ≤ later) :
    tapeLaw {tape | (p.state π tape k, suffixTape k tape) ∈ reject} ≤
      tapeLaw {tape | p.state π tape k ∈ early} + later := by
  let history := fun tape => p.state π tape k
  let μ := tapeLaw.map history
  have mapMeas : Measurable (fun tape => (history tape, suffixTape k tape)) :=
    (p.measurable_state π k).prodMk (measurable_suffixTape k)
  let A (h : History) := tapeLaw (Prod.mk h ⁻¹' reject)
  let B (h : History) := early.indicator (fun _ => (1 : ℝ≥0∞)) h + later
  have Am : Measurable A := measurable_measure_prodMk_left measurable
  have Bm : Measurable B := (measurable_const.indicator earlyMeasurable).add measurable_const
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (p.measurable_state π k).aemeasurable
  have bound : ∫⁻ h, A h ∂μ ≤ ∫⁻ h, B h ∂μ := by
    rw [lintegral_map Am (p.measurable_state π k), lintegral_map Bm (p.measurable_state π k)]
    apply lintegral_mono
    intro tape
    change tapeLaw (Prod.mk (history tape) ⁻¹' reject) ≤ early.indicator (fun _ => 1) (history tape) + later
    by_cases hx : history tape ∈ early
    · rw [indicator_of_mem hx]
      exact ((measure_mono (subset_univ _)).trans_eq measure_univ).trans le_self_add
    · rw [indicator_of_notMem hx, zero_add]
      exact sections tape hx
  have simplify : ∫⁻ h, B h ∂μ = μ early + later := by
    unfold B
    rw [lintegral_add_left (measurable_const.indicator earlyMeasurable), lintegral_indicator_const earlyMeasurable,
      lintegral_const, measure_univ, one_mul, mul_one]
  change tapeLaw ((fun tape => (history tape, suffixTape k tape)) ⁻¹' reject) ≤ tapeLaw (history ⁻¹' early) + later
  rw [← Measure.map_apply mapMeas measurable, p.state_suffix_law, Measure.prod_apply measurable,
    ← Measure.map_apply (p.measurable_state π k) earlyMeasurable]
  exact bound.trans_eq simplify

end Cake.Cubic
