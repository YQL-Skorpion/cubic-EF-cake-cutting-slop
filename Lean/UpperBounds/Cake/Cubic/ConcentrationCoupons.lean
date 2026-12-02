import Cake.Cubic.ConcentrationTags

/-! A good block works for every target selected from the preceding transcript.
The two endpoint draws need not be independent: both are uniform on intervals
inside the block, so a union bound suffices. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Map a unit draw onto a value-coordinate interval of the specified width. -/
def affineDraw (start width : ℝ) (u : UnitPoint) : ℝ := start + width * u.val

theorem affineDraw_measurable (start width : ℝ) : Measurable (affineDraw start width) :=
  measurable_const.add (measurable_subtype_coe.const_mul _)

theorem affineDraw_law (start : ℝ) {width : ℝ} (hw : 0 < width) :
    uniformUnit.map (affineDraw start width) =
      (ENNReal.ofReal width)⁻¹ • volume.restrict (Icc start (start + width)) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (affineDraw_measurable ..) measurableSet_Iic,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  by_cases hx : x < start
  · have pre : affineDraw start width ⁻¹' Iic x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hx.not_ge ((le_add_of_nonneg_right (mul_nonneg hw.le u.property.1)).trans hu)
    have inter : Iic x ∩ Icc start (start + width) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx.not_ge (hy.2.1.trans hy.1)
    rw [pre, inter, measure_empty, measure_empty, mul_zero]
  · have hstart : start ≤ x := le_of_not_gt hx
    by_cases hxw : start + width ≤ x
    · have pre : affineDraw start width ⁻¹' Iic x = Set.univ := by
        apply eq_univ_of_forall
        intro u
        change start + width * u.val ≤ x
        linarith [mul_le_mul_of_nonneg_left u.property.2 hw.le]
      have inter : Iic x ∩ Icc start (start + width) = Icc start (start + width) :=
        inter_eq_right.mpr (fun _ hy => hy.2.trans hxw)
      rw [pre, inter, measure_univ, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top]
    · have hxw : x ≤ start + width := (lt_of_not_ge hxw).le
      let q := (x - start) / width
      have hq : q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hstart) hw.le, (div_le_one hw).mpr (by linarith)⟩
      have pre : affineDraw start width ⁻¹' Iic x = {u | u.val ≤ q} := by
        ext u
        change start + width * u.val ≤ x ↔ u.val ≤ (x - start) / width
        rw [le_div_iff₀ hw]
        constructor <;> intro h <;> linarith [mul_comm width u.val]
      have inter : Iic x ∩ Icc start (start + width) = Icc start x := by
        ext y
        constructor
        · intro hy; exact ⟨hy.2.1, hy.1⟩
        · intro hy; exact ⟨hy.2, hy.1, hy.2.trans hxw⟩
      rw [pre, inter, uniformUnit_le q hq, Real.volume_Icc, ← ENNReal.div_eq_inv_mul]
      exact ENNReal.ofReal_div_of_pos hw

/-- The probability of a bad endpoint is at most the bad coordinate mass
in the entire block divided by the length of the sampling interval. -/
theorem affineDraw_bad_le (start : ℝ) {width u δ c d : ℝ} (hu : 0 < u) (huw : u ≤ width)
    (hδ : 0 ≤ δ) {bad : Set ℝ} (meas : MeasurableSet bad)
    (fits : Icc start (start + width) ⊆ Icc c d)
    (small : volume.real (bad ∩ Icc c d) ≤ δ * u) :
    uniformUnit.real (affineDraw start width ⁻¹' bad) ≤ δ := by
  have hw := hu.trans_le huw
  have finite : volume (bad ∩ Icc c d) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono inter_subset_right)
  have hmass : volume.real (bad ∩ Icc start (start + width)) ≤ volume.real (bad ∩ Icc c d) :=
    measureReal_mono (inter_subset_inter_right bad fits) finite
  have prob : uniformUnit.real (affineDraw start width ⁻¹' bad) =
      volume.real (bad ∩ Icc start (start + width)) / width := by
    rw [measureReal_def, ← Measure.map_apply (affineDraw_measurable ..) meas, affineDraw_law start hw,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hw.le, ← measureReal_def]
    ring
  rw [prob, div_le_iff₀ hw]
  exact hmass.trans (small.trans (mul_le_mul_of_nonneg_left huw hδ))

/-- Goodness controls the failure probability for any target whose two
uniform endpoint intervals lie inside the candidate block. -/
theorem good_block_coupon_failure_le (start target : ℝ) {width u δ c d : ℝ}
    (hu : 0 < u) (huw : u ≤ width) (hδ : 0 ≤ δ) {bad : Set ℝ} (meas : MeasurableSet bad)
    (first : Icc start (start + width) ⊆ Icc c d)
    (last : Icc (start + target) (start + target + width) ⊆ Icc c d)
    (small : volume.real (bad ∩ Icc c d) ≤ δ * u) :
    uniformUnit.real {x | affineDraw start width x ∈ bad ∨ affineDraw start width x + target ∈ bad} ≤
      2 * δ := by
  have hTranslation (x : UnitPoint) : affineDraw start width x + target =
      affineDraw (start + target) width x := by unfold affineDraw; ring
  have eq : {x | affineDraw start width x ∈ bad ∨ affineDraw start width x + target ∈ bad} =
      (affineDraw start width ⁻¹' bad) ∪ (affineDraw (start + target) width ⁻¹' bad) := by
    ext x; simp [hTranslation]
  rw [eq]
  exact (measureReal_union_le _ _).trans ((add_le_add
    (affineDraw_bad_le start hu huw hδ meas first small)
    (affineDraw_bad_le (start + target) hu huw hδ meas last small)).trans_eq (by ring))

/-- The drain's range of coupon targets fits inside a block of sixteen groups.
The tested start is uniform on the first group's coordinate interval. -/
theorem drain_good_block_coupon_failure_le (target : ℝ) {width u δ blockMass : ℝ}
    (hu : 0 < u) (firstSize : width ∈ Icc u (2 * u)) (blockSize : 16 * u ≤ blockMass)
    (targetSize : target ∈ Icc (4 * u) (8 * u)) (hδ : 0 ≤ δ)
    {bad : Set ℝ} (meas : MeasurableSet bad) (small : volume.real (bad ∩ Icc 0 blockMass) ≤ δ * u) :
    uniformUnit.real {x | affineDraw 0 width x ∈ bad ∨ affineDraw 0 width x + target ∈ bad} ≤ 2 * δ := by
  apply good_block_coupon_failure_le 0 target hu firstSize.1 hδ meas _ _ small
  · apply Icc_subset_Icc le_rfl
    linarith [firstSize.2]
  · apply Icc_subset_Icc (by linarith [targetSize.1])
    linarith [firstSize.2, targetSize.2]

/-- Choosing uniformly among candidate blocks preserves a lower bound of
`(3/4) * (1 - 2δ)` on success whenever at least three quarters are good.
The rejection sections, and thus the target, may depend on the chosen
candidate collection before this fresh draw. -/
theorem uniform_choice_coupon_failure_le {J : Type*} [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (good : Finset J)
    (good_fraction : (3 / 4 : ℝ) * Fintype.card J ≤ good.card)
    (reject : J → Set UnitPoint) (meas : ∀ j, MeasurableSet (reject j)) {δ : ℝ}
    (hδ : 2 * δ ≤ 1) (good_bound : ∀ j ∈ good, uniformUnit.real (reject j) ≤ 2 * δ) :
    ((uniformOn (Set.univ : Set J)).prod uniformUnit).real {p | p.2 ∈ reject p.1} ≤
      1 - (3 / 4) * (1 - 2 * δ) := by
  classical
  let μ := uniformOn (Set.univ : Set J)
  let N := (Fintype.card J : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hre : ∀ j : J, μ.real {j} = 1 / N := by
    intro j
    unfold μ N
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
    simp
  let rect (j : J) := ({j} : Set J) ×ˢ reject j
  have union_eq : {p : J × UnitPoint | p.2 ∈ reject p.1} = ⋃ j, rect j := by
    ext p
    simp [rect]
  have disj : Pairwise (fun j l => Disjoint (rect j) (rect l)) := by
    intro j l hne
    apply Set.disjoint_left.mpr
    rintro ⟨x, t⟩ hj hl
    exact hne ((Set.mem_singleton_iff.mp hj.1).symm.trans (Set.mem_singleton_iff.mp hl.1))
  have hm (j : J) : MeasurableSet (rect j) := (measurableSet_singleton j).prod (meas j)
  have sumBound : (∑ j, uniformUnit.real (reject j)) ≤ N - (good.card : ℝ) * (1 - 2 * δ) := by
    calc
      _ ≤ ∑ j, (1 - if j ∈ good then (1 - 2 * δ) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ good
        · simpa [hj] using good_bound j hj
        · simp [hj]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [N]
        ring
  have frac : (3 / 4 : ℝ) ≤ (good.card : ℝ) / N := (le_div_iff₀ hN).mpr good_fraction
  change (μ.prod uniformUnit).real _ ≤ _
  rw [union_eq, measureReal_iUnion_fintype disj hm]
  calc
    _ = ∑ j, (1 / N) * uniformUnit.real (reject j) := by
      apply Finset.sum_congr rfl
      intro j _
      change (μ.prod uniformUnit).real (({j} : Set J) ×ˢ reject j) = _
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hre]
    _ = (1 / N) * ∑ j, uniformUnit.real (reject j) := by rw [Finset.mul_sum]
    _ ≤ (1 / N) * (N - (good.card : ℝ) * (1 - 2 * δ)) :=
      mul_le_mul_of_nonneg_left sumBound (div_nonneg zero_le_one hN.le)
    _ = 1 - ((good.card : ℝ) / N) * (1 - 2 * δ) := by field_simp
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right frac (sub_nonneg.mpr hδ)) _

/-- Fewer than a quarter bad candidates leaves at least three quarters good. -/
theorem good_fraction_of_bad_lt {J : Type*} [Fintype J] (good : J → Prop) [DecidablePred good]
    (few_bad : ((Finset.univ.filter fun j => ¬ good j).card : ℝ) < Fintype.card J / 4) :
    (3 / 4 : ℝ) * Fintype.card J ≤ (Finset.univ.filter good).card := by
  have count : ((Finset.univ.filter good).card : ℝ) +
      ((Finset.univ.filter fun j => ¬ good j).card : ℝ) = Fintype.card J := by
    exact_mod_cast (by simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) good
      : (Finset.univ.filter good).card + (Finset.univ.filter fun j => ¬good j).card = Fintype.card J)
  linarith

end Cake.Cubic
