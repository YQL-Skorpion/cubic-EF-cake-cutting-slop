import Cake.Cubic.DrainTrialEndpointBridge
import Cake.Cubic.ConcentrationCoupons

/-! A legal oracle may pick any endpoint at a plateau. A target moving
uniformly through a positive interval of owner values still samples
according to the owner measure on the corresponding chart subinterval. -/

namespace Cake.Cubic

open MeasureTheory NearCubic Set
open scoped ENNReal

noncomputable section

theorem affine_value_mark_monotone (v : Valuation) {a base width : ℝ}
    (positive : 0 < width) {mark : UnitPoint → ℝ}
    (attains : ∀ u, v.mass a (mark u) = base + width * u.val) : Monotone mark := by
  intro u t hut
  rcases eq_or_lt_of_le hut with eq | lt
  · rw [eq]
  · by_contra! wrong
    have no := mass_monotone v a wrong.le
    rw [attains, attains] at no
    have h : u.val < t.val := lt
    linarith [mul_lt_mul_of_pos_left h positive]

theorem legal_affine_value_draw_subinterval (v : Valuation) {a b base width : ℝ}
    (positive : 0 < width) {mark : UnitPoint → ℝ} (within : ∀ u, mark u ∈ Icc a b)
    (attains : ∀ u, v.mass a (mark u) = base + width * u.val) :
    ∃ x y, Ioc x y ⊆ Icc a b ∧ v.mass x y = width ∧
      uniformUnit.map mark = (ENNReal.ofReal width)⁻¹ • v.measure.restrict (Ioc x y) := by
  have mono := affine_value_mark_monotone v positive attains
  let z : UnitPoint := ⟨0, le_rfl, zero_le_one⟩
  let o : UnitPoint := ⟨1, zero_le_one, le_rfl⟩
  let x := mark z
  let y := mark o
  have cut (u : UnitPoint) : mark u ∈ Icc x y :=
    ⟨mono u.property.1, mono u.property.2⟩
  have sub (u : UnitPoint) : v.mass x (mark u) = u.val * width := by
    have eq := v.mass_add (within z).1 (cut u).1
    rw [attains, attains] at eq
    change base + width * 0 + v.mass x (mark u) = base + width * u.val at eq
    linarith [mul_comm width u.val]
  have size : v.mass x y = width := by
    simpa [o, y] using sub o
  refine ⟨x, y, fun t ht => ⟨(within z).1.trans ht.1.le, ht.2.trans (within o).2⟩, size, ?_⟩
  have law := legal_value_draw_law v (a := x) (b := y) (size.symm ▸ positive) cut
    (fun u => by rw [size]; exact sub u)
  rwa [size] at law

theorem legal_affine_value_bad_le (v : Valuation) {a b base width : ℝ}
    (positive : 0 < width) {mark : UnitPoint → ℝ} (within : ∀ u, mark u ∈ Icc a b)
    (attains : ∀ u, v.mass a (mark u) = base + width * u.val)
    {bad : Set ℝ} (meas : MeasurableSet bad) :
    uniformUnit.real (mark ⁻¹' bad) ≤ v.measure.real (bad ∩ Icc a b) / width := by
  obtain ⟨x, y, inside, _, law⟩ := legal_affine_value_draw_subinterval v positive within attains
  have mono := affine_value_mark_monotone v positive attains
  have measured : uniformUnit.real (mark ⁻¹' bad) = v.measure.real (bad ∩ Ioc x y) / width := by
    rw [measureReal_def, ← Measure.map_apply mono.measurable meas, law, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal positive.le, ← measureReal_def, div_eq_mul_inv, mul_comm]
  rw [measured]
  exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _ inside)) positive.le

/-- For the start and the translated endpoint, the same arbitrary set of
bad positions is controlled by the bad mass of the candidate block. -/
theorem legal_affine_coupon_bad_le (v : Valuation) {a b width target unit δ : ℝ}
    (hu : 0 < unit) (hwidth : unit ≤ width) (hδ : 0 ≤ δ)
    {start finish : UnitPoint → ℝ}
    (startWithin : ∀ u, start u ∈ Icc a b) (finishWithin : ∀ u, finish u ∈ Icc a b)
    (startValue : ∀ u, v.mass a (start u) = width * u.val)
    (finishValue : ∀ u, v.mass a (finish u) = target + width * u.val)
    {bad : Set ℝ} (meas : MeasurableSet bad)
    (small : v.measure.real (bad ∩ Icc a b) ≤ δ * unit) :
    uniformUnit.real {u | start u ∈ bad ∨ finish u ∈ bad} ≤ 2 * δ := by
  have pos := hu.trans_le hwidth
  have left := legal_affine_value_bad_le (base := 0) v pos startWithin
    (by simpa only [zero_add] using startValue) meas
  have right := legal_affine_value_bad_le (base := target) v pos finishWithin finishValue meas
  have bound : v.measure.real (bad ∩ Icc a b) / width ≤ δ :=
    (div_le_iff₀ pos).2 (small.trans (mul_le_mul_of_nonneg_left hwidth hδ))
  change uniformUnit.real ((start ⁻¹' bad) ∪ (finish ⁻¹' bad)) ≤ 2 * δ
  exact (measureReal_union_le _ _).trans ((add_le_add (left.trans bound) (right.trans bound)).trans_eq (by ring))

end

end Cake.Cubic
