import Cake.Cubic.CompactCouponValueLaw
import Cake.Cubic.CompactCouponBadMass

/-! The bad positions of each segmented coupon parent occupy a measurable
subset of the original concatenated owner-value coordinate. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n : ℕ}

def compactParentBadSeeds (v : Fin n → Valuation) (scale threshold : Fin n → ℝ) (owner : Fin n)
    (parent : PricedGroup n) : Set UnitPoint :=
  let layout := virtualChartLayout parent
  badValueSeeds (layout.joined (v owner)) layout.length (wholeBadPositions v scale threshold owner parent)

private theorem measurable_wholeBadPositions (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (parent : PricedGroup n) : MeasurableSet (wholeBadPositions v scale threshold owner parent) := by
  unfold wholeBadPositions
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_trueEndpointFeature v parent scale owner i true)

theorem compactParentBadSeeds_law (v : Fin n → Valuation) (scale threshold : Fin n → ℝ) (owner : Fin n)
    (parent : PricedGroup n) (sound : Sound v parent) (positive : 0 < total owner parent) :
    MeasurableSet (compactParentBadSeeds v scale threshold owner parent) ∧
      uniformUnit (compactParentBadSeeds v scale threshold owner parent) =
        (ENNReal.ofReal (total owner parent))⁻¹ * (originalBadContent v scale threshold owner).total (tagWholeParent parent) := by
  let A := virtualChartLayout parent
  have eq : (A.joined (v owner)).mass 0 A.length = total owner parent :=
    (A.joined_total (v owner)).trans (virtualChartLayout_total v owner parent sound)
  obtain ⟨meas, law⟩ := badValueSeeds_measure (A.joined (v owner)) (eq.symm ▸ positive)
    (measurable_wholeBadPositions v scale threshold owner parent)
  refine ⟨meas,?_⟩
  change uniformUnit (badValueSeeds (A.joined (v owner)) A.length (wholeBadPositions v scale threshold owner parent)) = _
  rw [law,eq,wholeParent_badContent_eq]
  rfl

private theorem measurableEmbedding_affineDraw (start : ℝ) {width : ℝ} (positive : 0 < width) :
    MeasurableEmbedding (affineDraw start width) := by
  let scale : MeasurableEmbedding (fun x : ℝ => width * x) := measurableEmbedding_mulLeft₀ positive.ne'
  let add : MeasurableEmbedding (fun x : ℝ => start + x) := measurableEmbedding_addLeft start
  exact add.comp (scale.comp (MeasurableEmbedding.subtype_coe measurableSet_Icc))

def fixedCompactBadBand (v : Fin n → Valuation) (scale threshold : Fin n → ℝ) (owner : Fin n)
    (groups : List (PricedGroup n)) (j : Fin groups.length) : Set ℝ :=
  affineDraw (tagLower (compactCycleWeights owner groups) j) (compactCycleWeights owner groups j) ''
    compactParentBadSeeds v scale threshold owner (groups.get j)

def fixedCompactBadSeeds (v : Fin n → Valuation) (scale threshold : Fin n → ℝ) (owner : Fin n)
    (groups : List (PricedGroup n)) : Set UnitPoint :=
  Subtype.val ⁻¹' ⋃ j, fixedCompactBadBand v scale threshold owner groups j

set_option maxHeartbeats 1900000 in
theorem fixedCompactBadSeeds_le (v : Fin n → Valuation) (scale threshold : Fin n → ℝ) (owner : Fin n)
    (groups : List (PricedGroup n)) (sound : ∀ g ∈ groups, Sound v g)
    (positive : ∀ g ∈ groups, 0 < total owner g) (mass : 0 < total owner groups.flatten) :
    MeasurableSet (fixedCompactBadSeeds v scale threshold owner groups) ∧
      uniformUnit (fixedCompactBadSeeds v scale threshold owner groups) ≤
        (ENNReal.ofReal (total owner groups.flatten))⁻¹ *
          ((groups.map fun g => (originalBadContent v scale threshold owner).total (tagWholeParent g)).sum) := by
  let μ : Measure ℝ := volume
  let W := originalBadContent v scale threshold owner
  let pre := fixedCompactBadBand v scale threshold owner groups
  let m := total owner groups.flatten
  let w := compactCycleWeights owner groups
  have wp (j : Fin groups.length) : 0 < w j := div_pos (positive _ (List.get_mem ..)) mass
  have embed (j : Fin groups.length) : MeasurableEmbedding (affineDraw (tagLower w j) (w j)) :=
    measurableEmbedding_affineDraw _ (wp j)
  have each (j : Fin groups.length) := compactParentBadSeeds_law v scale threshold owner (groups.get j)
    (sound _ (List.get_mem ..)) (positive _ (List.get_mem ..))
  have measurable (j : Fin groups.length) : MeasurableSet (pre j) := (embed j).measurableSet_image.mpr (each j).1
  refine ⟨measurable_subtype_coe (MeasurableSet.iUnion measurable),?_⟩
  have law (j : Fin groups.length) : μ (pre j) = (ENNReal.ofReal m)⁻¹ * W.total (tagWholeParent (groups.get j)) := by
    let B := compactParentBadSeeds v scale threshold owner (groups.get j)
    let image := pre j
    have within : image ⊆ Icc (tagLower w j) (tagLower w j + w j) := by
      rintro _ ⟨u,_,rfl⟩
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (wp j).le u.property.1)
      · exact add_le_add le_rfl (mul_le_of_le_one_right (wp j).le u.property.2)
    have eq := affineDraw_law (tagLower w j) (wp j)
    have calcMeasure := congrArg (fun (ν : Measure ℝ) => ν image) eq
    rw [(embed j).map_apply, show affineDraw (tagLower w j) (w j) ⁻¹' image = B from
      Set.preimage_image_eq _ (embed j).injective, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurable j), inter_eq_left.mpr within] at calcMeasure
    have tot := (each j).2
    change uniformUnit B = _ at tot
    have cancel : ENNReal.ofReal (w j) * uniformUnit B = μ image := by
      rw [calcMeasure,← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (wp j)).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [← cancel,tot,show w j = total owner (groups.get j) / m from rfl,
      ENNReal.ofReal_div_of_pos mass,div_eq_mul_inv]
    let a := ENNReal.ofReal (total owner (groups.get j))
    let b := ENNReal.ofReal m
    let c := W.total (tagWholeParent (groups.get j))
    change (a*b⁻¹)*(a⁻¹*c) = b⁻¹*c
    calc
      _ = (a*a⁻¹)*(b⁻¹*c) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (positive _ (List.get_mem ..))).ne'
        ENNReal.ofReal_ne_top,one_mul]
  have unit : uniformUnit.map (Subtype.val : UnitPoint → ℝ) = μ.restrict (Icc 0 1) := by
    rw [uniformUnit,map_comap_subtype_coe measurableSet_Icc]
  change uniformUnit (Subtype.val ⁻¹' ⋃ j, pre j) ≤ _
  rw [← Measure.map_apply measurable_subtype_coe (MeasurableSet.iUnion measurable),unit,
    Measure.restrict_apply (MeasurableSet.iUnion measurable)]
  refine (measure_mono inter_subset_left).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp_rw [law]
  rw [← Finset.mul_sum]
  have exactSum : (∑ i : Fin groups.length, W.total (tagWholeParent (groups.get i))) =
      (groups.map fun g => W.total (tagWholeParent g)).sum := by
    rw [← Fin.sum_ofFn]
    change (List.ofFn ((fun g => W.total (tagWholeParent g)) ∘ groups.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [exactSum]

end
end Cake.Cubic
