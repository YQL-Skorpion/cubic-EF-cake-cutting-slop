import Cake.Cubic.DrainTrainingAggregate

/-! The input to the drain is a priced chart portfolio for each buyer.
The first finite planning step gives training its original stock IDs
and keeps the remaining groups, in order, for whole-group payments. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

namespace DrainStock

variable (scale : Fin n → ℝ) (groups : Fin n → List (PricedGroup n))

def split (h : Fin n) := reserveWholeGroups (pricedRowValue scale h) (1 / (16 * (n : ℝ))) (groups h)

def training (h : Fin n) : List (PricedGroup n) := (split scale groups h).1

def payment (h : Fin n) : List (PricedGroup n) := (split scale groups h).2

abbrev Index (h : Fin n) := Fin (training scale groups h).length

def chart (h : Fin n) (p : Index scale groups h) : PricedGroup n := (training scale groups h).get p

theorem order (h : Fin n) : training scale groups h ++ payment scale groups h = groups h :=
  reserveWholeGroups_conserves _ _ _

theorem training_mem (h : Fin n) (p : Index scale groups h) : chart scale groups h p ∈ groups h := by
  rw [← order scale groups h]
  exact List.mem_append_left _ (List.get_mem ..)

theorem payment_mem (h : Fin n) {g : PricedGroup n} (mem : g ∈ payment scale groups h) : g ∈ groups h := by
  rw [← order scale groups h]
  exact List.mem_append_right _ mem

theorem training_value_sum (i h : Fin n) :
    (∑ p, pricedRowValue scale i (chart scale groups h p)) =
      pricedRowValue scale i (training scale groups h).flatten := by
  rw [pricedRowValue_flatten, ← Fin.sum_ofFn]
  change (List.ofFn (pricedRowValue scale i ∘ (training scale groups h).get)).sum =
    ((training scale groups h).map (pricedRowValue scale i)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem training_chart_content {B : Type*} [AddCommMonoid B] (w : Content B) (h : Fin n) :
    (∑ p, w.cells (chart scale groups h p)) = w.cells (training scale groups h).flatten := by
  rw [← Content.cells_collect]
  unfold chart
  rw [List.ofFn_get]

theorem training_bounds (hk : 2 ≤ n) {u : ℝ} (hu : 0 < u)
    (cap : u ≤ 1 / (1024 * (n : ℝ) ^ 2))
    (portfolio : ∀ h, 3 / (8 * (n : ℝ)) ≤ pricedRowValue scale h (groups h).flatten)
    (groupCap : ∀ h g, g ∈ groups h → pricedRowValue scale h g ≤ 2 * u) (h : Fin n) :
    1 / (16 * (n : ℝ)) ≤ (∑ p, pricedRowValue scale h (chart scale groups h p)) ∧
    (∑ p, pricedRowValue scale h (chart scale groups h p)) ≤ 1 / (16 * (n : ℝ)) + 2 * u := by
  have bound := drain_nonsample_payments (pricedRowValue scale h) (groups h) hk hu cap
    (by simpa only [pricedRowValue_flatten] using portfolio h) (groupCap h)
    (credit := 0) le_rfl (by positivity)
  rw [training_value_sum, pricedRowValue_flatten]
  exact ⟨bound.1, bound.2.1⟩

theorem unpaid_bounds (hk : 2 ≤ n) {u : ℝ} (hu : 0 < u)
    (cap : u ≤ 1 / (1024 * (n : ℝ) ^ 2))
    (portfolio : ∀ h, 3 / (8 * (n : ℝ)) ≤ pricedRowValue scale h (groups h).flatten)
    (groupCap : ∀ h g, g ∈ groups h → pricedRowValue scale h g ≤ 2 * u)
    (credit : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ credit i)
    (creditBudget : ∀ i, credit i ≤ 1 / (16 * (n : ℝ)) + 4 * (n : ℝ) * u + u) (i : Fin n) :
    0 ≤ DrainWholePay.unpaid scale credit (payment scale groups) i ∧
    DrainWholePay.unpaid scale credit (payment scale groups) i < 2 * u := by
  have bound := drain_nonsample_payments (pricedRowValue scale i) (groups i) hk hu cap
    (by simpa only [pricedRowValue_flatten] using portfolio i) (groupCap i) (nonnegative i) (creditBudget i)
  simpa only [DrainWholePay.unpaid, DrainWholePay.paid, DrainWholePay.selection, pricedRowValue_flatten,
    payment, split] using bound.2.2.2

end DrainStock

end

end Cake.Cubic
