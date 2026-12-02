import Cake.Cubic.FiniteSelection
import Cake.Cubic.ValueSampling
import Mathlib.Order.Interval.Finset.Basic

/-! A uniform draw chooses a group with probability given by its recorded
nonnegative mass fraction. This yields a query-free group selection before
sampling a point inside the selected stock group. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {m : ℕ}

def tagLower (weight : Fin m → ℝ) (i : Fin m) : ℝ := ∑ j ∈ Finset.Iio i, weight j

def tagUpper (weight : Fin m → ℝ) (i : Fin m) : ℝ := ∑ j ∈ Finset.Iic i, weight j

theorem tagUpper_eq (weight : Fin m → ℝ) (i : Fin m) :
    tagUpper weight i = tagLower weight i + weight i := by
  unfold tagUpper tagLower
  rw [← Finset.Iio_insert i, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

def tagInterval (weight : Fin m → ℝ) (i : Fin m) : Set UnitPoint :=
  Subtype.val ⁻¹' Ioc (tagLower weight i) (tagUpper weight i)

theorem tagInterval_measurable (weight : Fin m → ℝ) (i : Fin m) : MeasurableSet (tagInterval weight i) :=
  measurable_subtype_coe measurableSet_Ioc

theorem tagInterval_disjoint (weight : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ weight i) :
    Pairwise fun i j => Disjoint (tagInterval weight i) (tagInterval weight j) := by
  intro i j different
  have ordered {i j : Fin m} (before : i < j) : tagUpper weight i ≤ tagLower weight j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp ht).trans_lt before)) (fun t _ _ => nonnegative t)
  rcases lt_or_gt_of_ne different with earlier | later
  · exact Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (hi.2.trans (ordered earlier))) hj.1
  · exact Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (hj.2.trans (ordered later))) hi.1

theorem tagInterval_mass (weight : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : (∑ i, weight i) = 1) (i : Fin m) :
    uniformUnit (tagInterval weight i) = ENNReal.ofReal (weight i) := by
  have embed : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have low : 0 ≤ tagLower weight i := Finset.sum_nonneg fun j _ => nonnegative j
  have high : tagUpper weight i ≤ 1 := by
    rw [← normalized]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => nonnegative j)
  have image : (Subtype.val : UnitPoint → ℝ) '' tagInterval weight i =
      Ioc (tagLower weight i) (tagUpper weight i) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, low.trans hx.1.le, hx.2.trans high⟩, hx, rfl⟩
  rw [uniformUnit, Measure.comap_apply _ embed.injective (fun _ => embed.measurableSet_image.mpr)
    _ (tagInterval_measurable weight i), image, Real.volume_Ioc, tagUpper_eq, add_sub_cancel_left]

def weightedTag (weight : Fin m → ℝ) (default : Fin m) : UnitPoint → Fin m :=
  selectFirst (fun j u => u ∈ tagInterval weight j) (fun j _ => j) (fun _ => default)
    (Finset.univ : Finset (Fin m)).toList

theorem weightedTag_measurable (weight : Fin m → ℝ) (default : Fin m) : Measurable (weightedTag weight default) :=
  measurable_selectFirst (tagInterval_measurable weight) (fun _ => measurable_const) measurable_const _

theorem weightedTag_eq_on_interval {weight : Fin m → ℝ} (nonnegative : ∀ i, 0 ≤ weight i)
    (default j : Fin m) {u : UnitPoint} (hit : u ∈ tagInterval weight j) : weightedTag weight default u = j := by
  have found := selectFirst_found (pass := fun j u => u ∈ tagInterval weight j)
    (value := fun j _ => j) (fallback := fun _ => default) (Finset.univ : Finset (Fin m)).toList u
    ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), hit⟩
  obtain ⟨chosen, _, chosenHit, answer⟩ := found
  change weightedTag weight default u = chosen at answer
  by_cases eq : chosen = j
  · exact answer.trans eq
  · exact ((Set.disjoint_left.mp (tagInterval_disjoint weight nonnegative eq)) chosenHit hit).elim

theorem weightedTag_law (weight : Fin m → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : (∑ i, weight i) = 1) (default j : Fin m) :
    (uniformUnit.map (weightedTag weight default)) {j} = ENNReal.ofReal (weight j) := by
  let support := ⋃ i, tagInterval weight i
  have measurableSupport : MeasurableSet support := MeasurableSet.iUnion (tagInterval_measurable weight)
  have supportFull : uniformUnit support = 1 := by
    rw [MeasureTheory.measure_iUnion (tagInterval_disjoint weight nonnegative) (tagInterval_measurable weight),
      tsum_fintype]
    simp_rw [tagInterval_mass weight nonnegative normalized]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nonnegative i), normalized, ENNReal.ofReal_one]
  have supportAE : ∀ᵐ u ∂uniformUnit, u ∈ support := by
    rw [ae_iff]
    change uniformUnit supportᶜ = 0
    rw [measure_compl measurableSupport (measure_ne_top _ _), measure_univ, supportFull, tsub_self]
  rw [Measure.map_apply (weightedTag_measurable weight default) (measurableSet_singleton j),
    ← tagInterval_mass weight nonnegative normalized j]
  apply measure_congr
  filter_upwards [supportAE] with u hu
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  change (weightedTag weight default u ∈ ({j} : Set (Fin m))) = (u ∈ tagInterval weight j)
  apply propext
  rw [mem_singleton_iff, weightedTag_eq_on_interval nonnegative default i hi]
  constructor
  · rintro rfl
    exact hi
  · intro hj
    by_contra ne
    exact Set.disjoint_left.mp (tagInterval_disjoint weight nonnegative ne) hi hj

end
end Cake.Cubic
