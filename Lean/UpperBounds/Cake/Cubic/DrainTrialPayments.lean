import Cake.Cubic.DrainTrainingPhysical
import Cake.Cubic.CertificateArcs

/-! Physical execution of the drain's whole-group payments. Every price used
by the greedy procedure comes from the chart table, and all unspent groups
are passed forward as separate cleanup items. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

abbrev PricedGroup (n : ℕ) := List (Cell n)

def pricedRowValue (scale : Fin n → ℝ) (i : Fin n) (C : PricedGroup n) : ℝ :=
  scale i * total i C

theorem pricedRowValue_append (scale : Fin n → ℝ) (i : Fin n) (C D : PricedGroup n) :
    pricedRowValue scale i (C ++ D) = pricedRowValue scale i C + pricedRowValue scale i D := by
  simp [pricedRowValue, total_append, mul_add]

theorem pricedRowValue_flatten (scale : Fin n → ℝ) (i : Fin n) (C : List (PricedGroup n)) :
    pricedRowValue scale i C.flatten = signedTotal (pricedRowValue scale i) C := by
  induction C with
  | nil => simp [pricedRowValue, total]
  | cons c cs ih =>
    rw [List.flatten_cons, pricedRowValue_append, ih]
    rfl

namespace DrainWholePay

variable (scale credit : Fin n → ℝ) (stock : Fin n → List (PricedGroup n))

/-- Select complete private groups in their recorded order. -/
def selection (i : Fin n) : List (PricedGroup n) × List (PricedGroup n) :=
  payWholeGroups (pricedRowValue scale i) (credit i) (stock i)

def paid (i : Fin n) : PricedGroup n := (selection scale credit stock i).1.flatten
def unused (i : Fin n) : List (PricedGroup n) := (selection scale credit stock i).2
def unpaid (i : Fin n) : ℝ := credit i - pricedRowValue scale i (paid scale credit stock i)

def awards (before : Fin n → PricedGroup n) (i : Fin n) : PricedGroup n :=
  before i ++ paid scale credit stock i

theorem selected_order (nonnegative : ∀ i, 0 ≤ credit i) (i : Fin n) :
    (selection scale credit stock i).1 ++ (selection scale credit stock i).2 = stock i :=
  (payWholeGroups_correct (pricedRowValue scale i) (credit i) (stock i) (nonnegative i)).1

theorem unpaid_bounds (nonnegative : ∀ i, 0 ≤ credit i) {cap : ℝ}
    (supply : ∀ i, credit i < signedTotal (pricedRowValue scale i) (stock i))
    (small : ∀ i g, g ∈ stock i → pricedRowValue scale i g ≤ cap) (i : Fin n) :
    0 ≤ unpaid scale credit stock i ∧ unpaid scale credit stock i < cap := by
  simpa [unpaid, paid, selection, pricedRowValue_flatten] using
    payWholeGroups_balance (pricedRowValue scale i) (credit i) cap (stock i)
      (nonnegative i) (supply i) (small i)

theorem paid_dominated (nonnegative : ∀ i, 0 ≤ credit i)
    (dominated : ∀ i j g, g ∈ stock j → pricedRowValue scale i g ≤ pricedRowValue scale j g)
    (i j : Fin n) :
    pricedRowValue scale i (paid scale credit stock j) ≤ pricedRowValue scale j (paid scale credit stock j) := by
  simp only [paid, pricedRowValue_flatten]
  apply signedTotal_mono
  intro group member
  apply dominated i j group
  rw [← selected_order scale credit stock nonnegative j]
  exact List.mem_append_left _ member

/-- Whole-group payments preserve all numerical margins and debit precisely
the recipient's own face value. -/
theorem supports (nonnegative : ∀ i, 0 ≤ credit i)
    (dominated : ∀ i j g, g ∈ stock j → pricedRowValue scale i g ≤ pricedRowValue scale j g)
    (before : Fin n → PricedGroup n) {gap : Fin n → Fin n → ℝ}
    (support : Supports (fun i j => pricedRowValue scale i (before j)) credit gap) :
    Supports (fun i j => pricedRowValue scale i (awards scale credit stock before j))
      (unpaid scale credit stock) gap := by
  have h := support.spend (pay := fun i j => pricedRowValue scale i (paid scale credit stock j))
    (paid_dominated scale credit stock nonnegative dominated)
  intro i j
  simpa [awards, unpaid, pricedRowValue_append] using h i j

theorem awards_sound {v : Fin n → Valuation} (nonnegative : ∀ i, 0 ≤ credit i)
    (before : Fin n → PricedGroup n) (hb : ∀ i, Sound v (before i))
    (hg : ∀ i g, g ∈ stock i → Sound v g) (i : Fin n) :
    Sound v (awards scale credit stock before i) := by
  intro c hc j
  rcases List.mem_append.mp hc with early | late
  · exact hb i c early j
  · obtain ⟨g, member, inside⟩ := List.mem_flatten.mp late
    have mem : g ∈ stock i := by
      rw [← selected_order scale credit stock nonnegative i]
      exact List.mem_append_left _ member
    exact hg i g mem c inside j

theorem unused_sound {v : Fin n → Valuation} (nonnegative : ∀ i, 0 ≤ credit i)
    (hg : ∀ i g, g ∈ stock i → Sound v g) {i : Fin n} {g : PricedGroup n}
    (mem : g ∈ unused scale credit stock i) : Sound v g := by
  apply hg i g
  rw [← selected_order scale credit stock nonnegative i]
  exact List.mem_append_right _ mem

/-- Awards and unused group items preserve every additive content of the
old awards and the entering payment stock. -/
theorem conserves {A : Type*} [AddCommMonoid A] (w : Content A) (nonnegative : ∀ i, 0 ≤ credit i)
    (before : Fin n → PricedGroup n) :
    (∑ i, w.cells (awards scale credit stock before i)) +
      (∑ i, w.cells (unused scale credit stock i).flatten) =
        (∑ i, w.cells (before i)) + ∑ i, w.cells (stock i).flatten := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have all := congrArg List.flatten (selected_order scale credit stock nonnegative i)
  rw [List.flatten_append] at all
  have h := congrArg w.cells all
  simp only [Content.cells_append] at h
  change w.cells (before i ++ paid scale credit stock i) + w.cells (unused scale credit stock i).flatten =
    w.cells (before i) + w.cells (stock i).flatten
  rw [Content.cells_append, add_assoc]
  exact congrArg (w.cells (before i) + ·) h

end DrainWholePay

end

end Cake.Cubic
