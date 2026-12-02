import Cake.Cubic.CreditsSplit
import Cake.Cubic.FiniteSelection
import Mathlib.MeasureTheory.Order.Lattice

/-! A fixed-priority grid replaces arbitrary choice in the final threshold.
Both the selected threshold and its high-side tests are Borel. -/

namespace Cake.Cubic

open Credits MeasureTheory Finset Set
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I]

abbrev UtilityInput (I : Type*) := ℝ × (I → ℝ)

def thresholdPass (j : Fin (Fintype.card I)) (data : UtilityInput I) : Prop :=
  ∀ i, data.1 / (2 * (Fintype.card I : ℝ)) ≤ |data.2 i - utilityGridPoint data.1 j|

/-- Choose the first satisfactory midpoint. The fallback is unused when
one utility is zero and the maximum is strictly positive. -/
def selectedThreshold (data : UtilityInput I) : ℝ :=
  selectFirst thresholdPass (fun j x => utilityGridPoint x.1 j) (fun _ => 0)
    (Finset.univ : Finset (Fin (Fintype.card I))).toList data

theorem selectedThreshold_spec (data : UtilityInput I) (h : I) (hzero : data.2 h = 0) (pos : 0 < data.1) :
    0 < selectedThreshold data ∧ selectedThreshold data < data.1 ∧
      ∀ i, data.1 / (2 * (Fintype.card I : ℝ)) ≤ |data.2 i - selectedThreshold data| := by
  obtain ⟨j, _, _, hj⟩ := utility_grid_gap data.2 h hzero pos
  obtain ⟨k, _, passes, eq⟩ := selectFirst_found (pass := thresholdPass)
    (value := fun j x => utilityGridPoint x.1 j) (fallback := fun _ => 0) Finset.univ.toList
    data ⟨j, by simp, hj⟩
  change selectedThreshold data = utilityGridPoint data.1 k at eq
  rw [eq]
  have hk : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨h⟩)
  let d := data.1 / (2 * (Fintype.card I : ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  have step : (k.val : ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast k.isLt
  have hH : 2 * (Fintype.card I : ℝ) * d = data.1 := by
    dsimp [d]
    rw [mul_comm, div_mul_cancel₀]; positivity
  refine ⟨?_, ?_, passes⟩
  · change 0 < (2 * (k.val : ℝ) + 1) * d
    positivity
  · change (2 * (k.val : ℝ) + 1) * d < data.1
    nlinarith [mul_le_mul_of_nonneg_right step hd.le]

private theorem measurable_gridPoint (j : Fin (Fintype.card I)) :
    Measurable (fun data : UtilityInput I => utilityGridPoint data.1 j) :=
  measurable_const.mul (measurable_fst.div measurable_const)

theorem measurable_selectedThreshold : Measurable (selectedThreshold (I := I)) := by
  apply measurable_selectFirst _ measurable_gridPoint measurable_const
  intro j
  have eq : {x : UtilityInput I | thresholdPass j x} =
      ⋂ i, {x : UtilityInput I | x.1 / (2 * (Fintype.card I : ℝ)) ≤ |x.2 i - utilityGridPoint x.1 j|} := by
    ext x
    simp [thresholdPass]
  rw [eq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (measurable_fst.div measurable_const)
      (continuous_abs.measurable.comp
        (((measurable_pi_apply i).comp measurable_snd).sub (measurable_gridPoint j)))

theorem measurableSet_selectedThreshold_high (i : I) :
    MeasurableSet {x : UtilityInput I | selectedThreshold x < x.2 i} :=
  measurableSet_lt measurable_selectedThreshold ((measurable_pi_apply i).comp measurable_snd)

/-- The utility maximum is a finite numerical maximum and hence Borel. -/
def maximumUtility (center : I) (u : I → ℝ) : ℝ :=
  (Finset.univ : Finset I).sup' ⟨center, Finset.mem_univ _⟩ u

theorem measurable_maximumUtility (center : I) : Measurable (maximumUtility center) := by
  have eval_eq : maximumUtility center =
      (Finset.univ : Finset I).sup' ⟨center, Finset.mem_univ _⟩ (fun i (u : I → ℝ) => u i) := by
    funext u
    rw [Finset.sup'_apply]
    rfl
  rw [eval_eq]
  exact Finset.measurable_sup' _ (fun i _ => measurable_pi_apply i)

end

end Cake.Cubic
