import Cake.Cubic.CertificateChartLayout
import Cake.NearCubic.Boundary
import Cake.NearCubic.Verification

/-! # Priced samples on ordinary Robertson–Webb charts

One supplied unit draw determines the requested owner mass. The existing
ordinary mark followed by separation records the same boundary in every
active row. The virtual-coordinate prefix is the cumulative function of
the chart's normalized physical sampling law. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {n : ℕ}

def virtualChartLayout (C : List (Cell n)) : ChartLayout (Fin C.length) where
  left p := C[p.val].interval.left.val
  right p := C[p.val].interval.right.val
  offset p := 2 * (p.val : ℝ) + C[p.val].interval.left.val
  length := 2 * C.length
  componentOrder p := C[p.val].interval.order
  offsetPositive p := by have := C[p.val].interval.left.property.1; positivity
  totalFits p := by
    have h : (p.val : ℝ) + 1 ≤ C.length := by exact_mod_cast p.isLt
    linarith [C[p.val].interval.right.property.2]
  ordered p q before := by
    have h : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast before
    linarith [C[p.val].interval.right.property.2, C[q.val].interval.left.property.1]

private theorem mass_boundedPoint (v : Valuation) (c : Component) (x : ℝ) :
    v.mass c.left (boundedPoint c x) = v.mass c.left (min x c.right.val) := by
  by_cases fits : c.left.val ≤ min x c.right.val
  · simp [boundedPoint, max_eq_right fits]
  · unfold Valuation.mass boundedPoint
    simp only [max_eq_left (le_of_not_ge fits), Ioc_self, measureReal_empty]
    rw [Ioc_eq_empty_of_le (le_of_not_ge fits), measureReal_empty]

theorem chartPrefix_sum (v : Valuation) (C : List (Cell n)) (x : ℝ) :
    chartPrefix v C x = ∑ p : Fin C.length,
      v.mass C[p.val].interval.left (min C[p.val].interval.right.val (x - 2 * p.val)) := by
  induction C generalizing x with
  | nil => simp [chartPrefix]
  | cons c cs ih =>
    rw [chartPrefix]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Nat.cast_add, Nat.cast_one]
    by_cases head : x < 2
    · rw [if_pos head, mass_boundedPoint, min_comm x]
      have zero (j : Fin cs.length) :
          v.mass cs[j.val].interval.left (min cs[j.val].interval.right.val (x - 2 * ((j.val : ℝ) + 1))) = 0 := by
        have j0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have left := cs[j.val].interval.left.property.1
        unfold Valuation.mass
        rw [Ioc_eq_empty_of_le ((min_le_right _ _).trans (by linarith)), measureReal_empty]
      simp [zero]
    · rw [if_neg head, ih]
      have x1 : c.interval.right.val ≤ x := c.interval.right.property.2.trans (by linarith)
      rw [min_eq_left x1]
      apply congrArg (fun r => c.interval.value v + r)
      exact Finset.sum_congr rfl fun p _ => by
        congr 2
        ring

theorem chartPrefix_joined (v : Valuation) (C : List (Cell n)) (x : ℝ) :
    chartPrefix v C x = ((virtualChartLayout C).joined v).mass 0 x := by
  rw [chartPrefix_sum, ChartLayout.joined_prefix_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change v.mass _ (min _ (x - 2 * p.val)) =
    v.mass _ (min _ (C[p.val].interval.left.val + (x - (2 * p.val + C[p.val].interval.left.val))))
  congr 2
  ring

theorem virtualChartLayout_total (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) : (virtualChartLayout C).total (v i) = total i C := by
  unfold ChartLayout.total total
  rw [← Fin.sum_ofFn, show List.ofFn (fun p : Fin C.length =>
    (v i).mass ((virtualChartLayout C).left p) ((virtualChartLayout C).right p)) =
      C.map (fun c => (v i).mass c.interval.left c.interval.right) from
      List.ofFn_getElem_eq_map C (fun c => (v i).mass c.interval.left c.interval.right)]
  apply congrArg List.sum
  exact List.map_congr_left fun c hc => (sound c hc i).symm

private theorem chartPrefix_after (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) {x : ℝ} (later : (virtualChartLayout C).length ≤ x) :
    chartPrefix (v i) C x = total i C := by
  rw [chartPrefix_joined, ChartLayout.joined_prefix_sum, ← virtualChartLayout_total v i C sound]
  apply Finset.sum_congr rfl
  intro p _
  have bound : (virtualChartLayout C).right p ≤ (virtualChartLayout C).physical p x := by
    unfold ChartLayout.physical
    linarith [(virtualChartLayout C).totalFits p]
  rw [min_eq_left bound]

structure PricedChartSample (n : ℕ) where
  point : ℝ
  pieces : List (Cell n) × List (Cell n)

/-- The clipped last coordinate is only a convention for the right chart
endpoint. It leaves the prefix value unchanged. -/
def pricedChartSample (i : Fin n) (C : List (Cell n)) (u : UnitPoint) :
    Dialogue (Fin n) (PricedChartSample n) :=
  (mark i C (u.val * total i C)).bind fun raw =>
    let point := min raw (virtualChartLayout C).length
    (separate C point).bind fun out => .ret ⟨point, out⟩

def PricedChartSample.Correct (out : PricedChartSample n) (v : Fin n → Valuation)
    (i : Fin n) (C : List (Cell n)) (u : UnitPoint) : Prop :=
  out.point ∈ Icc 0 (virtualChartLayout C).length ∧
  chartPrefix (v i) C out.point = u.val * total i C ∧ Boundary v C out.point out.pieces

theorem pricedChartSample_checked (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (amount : 0 ≤ total i C) (u : UnitPoint) :
    Dialogue.Checked v (fun out : PricedChartSample n => out.Correct v i C u) (n + 1)
      (pricedChartSample i C u) := by
  rw [Nat.add_comm]
  apply (mark_checked v i C sound (u.val * total i C) (mul_nonneg u.property.1 amount)
    (mul_le_of_le_one_left amount u.property.2)).bind
  rintro raw ⟨nonnegative, value⟩
  let point := min raw (virtualChartLayout C).length
  have box : point ∈ Icc 0 (virtualChartLayout C).length := ⟨
    le_min nonnegative (by change 0 ≤ 2 * (C.length : ℝ); positivity), min_le_right ..⟩
  have same : chartPrefix (v i) C point = u.val * total i C := by
    by_cases within : raw ≤ (virtualChartLayout C).length
    · simpa [point, min_eq_left within] using value
    · have outside := le_of_not_ge within
      rw [show point = (virtualChartLayout C).length from min_eq_right outside,
        chartPrefix_after v i C sound le_rfl, ← value, chartPrefix_after v i C sound outside]
  have priced := separate_checked v C sound point
  simpa using priced.bind (n := 0) (p' := fun out : PricedChartSample n => out.Correct v i C u)
    (fun out => .ret ⟨point,out⟩) (fun _ boundary => .ret ⟨box,same,boundary⟩)

private theorem checked_legal_run {ι X : Type*} {v : ι → Valuation} {P : X → Prop}
    {D : Dialogue ι X} {x : X} {cost budget : ℕ}
    (checked : Dialogue.Checked v P budget D) (run : Dialogue.Completes v D x cost) :
    P x ∧ cost ≤ budget := by
  induction run generalizing budget with
  | ret => cases checked with | ret hx => exact ⟨hx, Nat.zero_le _⟩
  | ask legal _ ih =>
    cases checked with
    | ask next =>
      obtain ⟨correct, bound⟩ := ih (next _ legal)
      exact ⟨correct, Nat.succ_le_succ bound⟩

/-- In the transcript semantics, every complete legal execution returns the
certified priced endpoint within the stated query bound. -/
theorem pricedChartSample_run (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (amount : 0 ≤ total i C) (u : UnitPoint)
    {out : PricedChartSample n} {cost : ℕ}
    (run : Dialogue.Completes v (pricedChartSample i C u) out cost) :
    out.Correct v i C u ∧ cost ≤ n + 1 :=
  checked_legal_run (x := out) (pricedChartSample_checked v i C sound amount u) run

/-- Training samples reuse the entering chart and its cached prices. -/
def pricedChartSamples (i : Fin n) (C : List (Cell n)) {m : ℕ} (seeds : Fin m → UnitPoint) :
    Dialogue (Fin n) (Fin m → PricedChartSample n) :=
  Dialogue.gather m (fun j => pricedChartSample i C (seeds j))

theorem pricedChartSamples_checked (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (amount : 0 ≤ total i C) {m : ℕ} (seeds : Fin m → UnitPoint) :
    Dialogue.Checked v (fun out => ∀ j, (out j).Correct v i C (seeds j)) (m * (n + 1))
      (pricedChartSamples i C seeds) :=
  Dialogue.gather_checked v m (n + 1) _ _ (fun j => pricedChartSample_checked v i C sound amount (seeds j))

/-- The virtual coordinate returned using any legal replies has the owner
distribution of the joined chart. No choice of an inverse of a plateau
is required. -/
theorem pricedChartSample_law (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (positive : 0 < total i C) (out : UnitPoint → PricedChartSample n)
    (cert : ∀ u, (out u).Correct v i C u) :
    uniformUnit.map (fun u => (out u).point) = (ENNReal.ofReal (total i C))⁻¹ •
      ((virtualChartLayout C).joined (v i)).measure.restrict (Ioc 0 (virtualChartLayout C).length) := by
  let layout := virtualChartLayout C
  have mass : (layout.joined (v i)).mass 0 layout.length = total i C :=
    (layout.joined_total (v i)).trans (virtualChartLayout_total v i C sound)
  have law := legal_value_draw_law (layout.joined (v i)) (mass.symm ▸ positive)
    (fun u => (cert u).1) (fun u => by rw [mass, ← chartPrefix_joined]; exact (cert u).2.1)
  rwa [mass] at law

/-- The probability of a physical event can be computed by transporting
it into the virtual bands. With disjoint components this is the normalized
valuation of the physical event inside the chart. -/
theorem pricedChartSample_physical_event (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (positive : 0 < total i C) (out : UnitPoint → PricedChartSample n)
    (cert : ∀ u, (out u).Correct v i C u)
    (disjoint : Pairwise (fun p q : Fin C.length =>
      Disjoint (Ioc C[p.val].interval.left.val C[p.val].interval.right.val)
        (Ioc C[q.val].interval.left.val C[q.val].interval.right.val)))
    {B : Set ℝ} (hB : MeasurableSet B) :
    (uniformUnit.map (fun u => (out u).point)) ((virtualChartLayout C).placeSet B) =
      (ENNReal.ofReal (total i C))⁻¹ *
        ((v i).measure.restrict (⋃ p : Fin C.length,
          Ioc C[p.val].interval.left.val C[p.val].interval.right.val)) B := by
  rw [pricedChartSample_law v i C sound positive out cert, Measure.smul_apply, smul_eq_mul,
    ChartLayout.placeSet_mass _ _ hB, Measure.restrict_iUnion disjoint (fun _ => measurableSet_Ioc),
    Measure.sum_fintype]
  rfl

end
end Cake.Cubic
