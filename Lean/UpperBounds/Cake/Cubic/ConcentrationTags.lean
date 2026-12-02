import Cake.Cubic.ConcentrationBins
import Cake.Cubic.ValueSampling
import Mathlib.MeasureTheory.Function.Floor

/-! Finite uniform tags computed from exact continuous draws. The endpoint
one is assigned to the final tag and has probability zero. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable (k : ℕ) [NeZero k]

private def boundedTag (n : ℕ) : Fin k :=
  ⟨min n (k - 1), (Nat.min_le_right _ _).trans_lt
    (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne k)) Nat.zero_lt_one)⟩

/-- A uniform tag is the index of the subinterval containing the draw. -/
noncomputable def uniformTag (u : UnitPoint) : Fin k :=
  boundedTag k ⌊(k : ℝ) * u.val⌋₊

theorem uniformTag_measurable : Measurable (uniformTag k) :=
  (measurable_of_countable (boundedTag k)).comp
    (Nat.measurable_floor.comp (measurable_subtype_coe.const_mul _))

private theorem uniformTag_eq_iff (u : UnitPoint) (hu : u.val < 1) (i : Fin k) :
    uniformTag k u = i ↔ u.val ∈ Ico ((i.val : ℝ) / (k : ℝ)) ((i.val + 1 : ℝ) / (k : ℝ)) := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have nonneg : 0 ≤ (k : ℝ) * u.val := mul_nonneg hk.le u.property.1
  have floor_lt : ⌊(k : ℝ) * u.val⌋₊ < k := (Nat.floor_lt nonneg).mpr (by
    simpa using mul_lt_mul_of_pos_left hu hk)
  rw [Fin.ext_iff]
  change min ⌊(k : ℝ) * u.val⌋₊ (k - 1) = i.val ↔ _
  rw [min_eq_left (show ⌊(k : ℝ) * u.val⌋₊ ≤ k - 1 by omega), Nat.floor_eq_iff nonneg,
    Set.mem_Ico, div_le_iff₀ hk, lt_div_iff₀ hk, mul_comm u.val]

/-- Exact continuous sampling followed by interval indexing has the uniform
law on the finite set of labels. -/
theorem uniformTag_law : uniformUnit.map (uniformTag k) = uniformOn (Set.univ : Set (Fin k)) := by
  apply Measure.ext_of_singleton
  intro i
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let a : ℝ := (i.val : ℝ) / (k : ℝ)
  let b : ℝ := (i.val + 1 : ℝ) / (k : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : b ≤ 1 := by
    dsimp [b]
    exact (div_le_one hk).mpr (by exact_mod_cast i.isLt)
  have ae_lt : ∀ᵐ u ∂uniformUnit, u.val < 1 := by
    apply (mem_ae_iff_prob_eq_one (measurable_subtype_coe (measurableSet_Iio (a := (1 : ℝ))))).mpr
    change uniformUnit {u : UnitPoint | u.val < 1} = 1
    simpa only [ENNReal.ofReal_one] using uniformUnit_lt 1 (by norm_num)
  have agree : (uniformTag k ⁻¹' {i}) =ᵐ[uniformUnit]
      ((Subtype.val : UnitPoint → ℝ) ⁻¹' Ico a b) := by
    filter_upwards [ae_lt] with u hu
    exact propext (uniformTag_eq_iff k u hu i)
  rw [Measure.map_apply (uniformTag_measurable k) (measurableSet_singleton i), measure_congr agree]
  have emb : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have image : (Subtype.val : UnitPoint → ℝ) '' ((Subtype.val : UnitPoint → ℝ) ⁻¹' Ico a b) =
      Ico a b := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hu
      exact ⟨⟨u, ha.trans hu.1, hu.2.le.trans hb⟩, hu, rfl⟩
  have diff : b - a = 1 / (k : ℝ) := by dsimp [a, b]; ring
  rw [uniformUnit, Measure.comap_apply _ emb.injective (fun _ => emb.measurableSet_image.mpr)
    _ (measurable_subtype_coe measurableSet_Ico), image, Real.volume_Ico, diff, uniformOn_univ,
    Fintype.card_fin, Measure.count_singleton, ENNReal.ofReal_div_of_pos hk]
  simp

/-- Transport the uniform tag law along any enumeration of a finite type. -/
theorem uniformTag_equiv_law {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (e : Fin k ≃ J) :
    uniformUnit.map (e ∘ uniformTag k) = uniformOn (Set.univ : Set J) := by
  have hme : Measurable e := measurable_of_finite _
  rw [← Measure.map_map hme (uniformTag_measurable k), uniformTag_law]
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply hme (measurableSet_singleton j),
    show e ⁻¹' {j} = {e.symm j} by ext x; simp [Equiv.eq_symm_apply],
    uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton,
    ← Fintype.card_congr e]

/-- Independent coordinates on a finite block induce the product bin law. -/
theorem uniformTag_product_law {I : Type*} [Fintype I] :
    (Measure.pi (fun _ : I => uniformUnit)).map (fun a i => uniformTag k (a i)) =
      binAssignmentLaw I k := by
  letI (i : I) : SigmaFinite (uniformUnit.map (uniformTag k)) := by rw [uniformTag_law]; infer_instance
  rw [Measure.pi_map_pi (f := fun _ : I => uniformTag k) (fun _ => (uniformTag_measurable k).aemeasurable)]
  simp [uniformTag_law, binAssignmentLaw]

/-- The same product-law implementation permits a distinct range of labels
in every coordinate, as needed for unequal candidate stock lengths. -/
theorem uniformTag_dependent_product_law {I : Type*} [Fintype I] (size : I → ℕ)
    [∀ i, NeZero (size i)] :
    (Measure.pi (fun _ : I => uniformUnit)).map (fun a i => uniformTag (size i) (a i)) =
      Measure.pi (fun i : I => uniformOn (Set.univ : Set (Fin (size i)))) := by
  letI (i : I) : SigmaFinite (uniformUnit.map (uniformTag (size i))) := by
    rw [uniformTag_law]
    infer_instance
  rw [Measure.pi_map_pi (f := fun i : I => uniformTag (size i))
    (fun i => (uniformTag_measurable (size i)).aemeasurable)]
  simp [uniformTag_law]

/-- Choose a fixed finite enumeration once and transport the tag to it. -/
noncomputable def uniformFiniteTag (J : Type*) [Fintype J] [Nonempty J] (u : UnitPoint) : J :=
  letI : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin J).symm (uniformTag (Fintype.card J) u)

theorem uniformFiniteTag_measurable (J : Type*) [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J] : Measurable (uniformFiniteTag J) := by
  letI : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  exact (measurable_of_finite (Fintype.equivFin J).symm).comp (uniformTag_measurable _)

theorem uniformFiniteTag_law (J : Type*) [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J] :
    uniformUnit.map (uniformFiniteTag J) = uniformOn (Set.univ : Set J) := by
  letI : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  exact uniformTag_equiv_law _ (Fintype.equivFin J).symm

end Cake.Cubic
