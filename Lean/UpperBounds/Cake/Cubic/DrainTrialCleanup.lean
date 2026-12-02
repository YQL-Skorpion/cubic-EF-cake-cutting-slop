import Cake.Cubic.DrainTrialPayments
import Cake.Cubic.CreditsSmall

/-! The drain allocates cleanup items by their recorded values. Their
individual indices distinguish occurrences, and no item is left outside
the awards. Adding the common padding gives the exact coupon targets. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Credits Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def cleanupValues (scale : Fin n → ℝ) (items : List (PricedGroup n))
    (i : Fin n) (p : Fin items.length) : ℝ := pricedRowValue scale i (items.get p)

structure CleanupSelection (scale : Fin n → ℝ) (items : List (PricedGroup n)) (cap : ℝ) where
  assign : Fin items.length → Fin n
  credit : Fin n → ℝ
  bounded : ∀ i, 0 ≤ credit i ∧ credit i ≤ cap
  envyFree : EnvyFreeWith (itemBundleValue (cleanupValues scale items) assign) credit

theorem cleanupSelection_exists [Nonempty (Fin n)] (scale : Fin n → ℝ) (items : List (PricedGroup n))
    {cap : ℝ} (hc : 0 ≤ cap) (bounds : ∀ i p, 0 ≤ cleanupValues scale items i p ∧
      cleanupValues scale items i p ≤ cap) : Nonempty (CleanupSelection scale items cap) := by
  obtain ⟨assign, credit, bound, yes⟩ := small_item_credits (cleanupValues scale items) hc bounds
  exact ⟨⟨assign, credit, bound, yes⟩⟩

namespace CleanupSelection

variable {scale : Fin n → ℝ} {items : List (PricedGroup n)} {cap : ℝ}
  (C : CleanupSelection scale items cap)

def awards (j : Fin n) : PricedGroup n :=
  (Finset.univ.filter fun p => C.assign p = j).toList.flatMap items.get

theorem awards_sound {v : Fin n → Valuation} (sound : ∀ p : Fin items.length, Sound v (items.get p))
    (j : Fin n) : Sound v (C.awards j) := by
  intro c hc i
  obtain ⟨p, _, appears⟩ := List.mem_flatMap.mp hc
  exact sound p c appears i

theorem awards_content {B : Type*} [AddCommMonoid B] (w : Content B) (j : Fin n) :
    w.cells (C.awards j) = ∑ p, if C.assign p = j then w.cells (items.get p) else 0 := by
  rw [awards, cells_collectFinset, Finset.sum_filter]

theorem conserve {B : Type*} [AddCommMonoid B] (w : Content B) :
    (∑ j, w.cells (C.awards j)) = w.cells items.flatten := by
  simp_rw [C.awards_content]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p, w.cells (items.get p) := by
      apply Finset.sum_congr rfl
      intro p _
      simp
    _ = w.cells (List.ofFn items.get).flatten := (Content.cells_collect w _).symm
    _ = _ := by rw [List.ofFn_get]

theorem awards_value {v : Fin n → Valuation} (sound : ∀ p : Fin items.length, Sound v (items.get p))
    (i j : Fin n) :
    pricedRowValue scale i (C.awards j) = itemBundleValue (cleanupValues scale items) C.assign i j := by
  rw [pricedRowValue, ← cells_actual (C.awards_sound sound j), C.awards_content, Finset.mul_sum]
  unfold itemBundleValue
  apply Finset.sum_congr rfl
  intro p _
  rw [cells_actual (sound p)]
  by_cases hp : C.assign p = j <;> simp [hp, cleanupValues, pricedRowValue]

theorem support {v : Fin n → Valuation} (sound : ∀ p : Fin items.length, Sound v (items.get p)) :
    Supports (fun i j => pricedRowValue scale i (C.awards j)) C.credit (fun _ _ => 0) := by
  intro i j
  simp only [C.awards_value sound, add_zero]
  linarith [C.envyFree i j]

def appendAwards (before : Fin n → PricedGroup n) (i : Fin n) : PricedGroup n :=
  before i ++ C.awards i

def couponTarget (unpaid : Fin n → ℝ) (u : ℝ) (i : Fin n) : ℝ := unpaid i + C.credit i + 4 * u

theorem couponTarget_bounds (unpaid : Fin n → ℝ) {u : ℝ}
    (hc : cap = 2 * u) (bounds : ∀ i, 0 ≤ unpaid i ∧ unpaid i < 2 * u) (i : Fin n) :
    4 * u ≤ C.couponTarget unpaid u i ∧ C.couponTarget unpaid u i < 8 * u := by
  unfold couponTarget
  constructor <;> linarith [(C.bounded i).1, (C.bounded i).2, (bounds i).1, (bounds i).2]

/-- Adding cleanup awards and a common credit padding preserves the comparison
margin needed for the endpoint-tested coupons. -/
theorem support_before_coupon {v : Fin n → Valuation} (sound : ∀ p : Fin items.length, Sound v (items.get p))
    (before : Fin n → PricedGroup n) (unpaid : Fin n → ℝ) (u : ℝ) (gap : Fin n → Fin n → ℝ)
    (prior : Supports (fun i j => pricedRowValue scale i (before j)) unpaid gap) :
    Supports (fun i j => pricedRowValue scale i (C.appendAwards before j)) (C.couponTarget unpaid u) gap := by
  intro i j
  have h := ((prior.add (C.support sound)).translate (4 * u)) i j
  simpa [appendAwards, pricedRowValue_append, couponTarget] using h

theorem conserve_appended {B : Type*} [AddCommMonoid B] (w : Content B)
    (before : Fin n → PricedGroup n) :
    (∑ i, w.cells (C.appendAwards before i)) =
      (∑ i, w.cells (before i)) + w.cells items.flatten := by
  simp [appendAwards, Finset.sum_add_distrib, C.conserve]

/-- The final append converts all the numerical credit into physical
allocations and retains the specified comparison margins. -/
theorem support_after_coupons {v : Fin n → Valuation}
    (sound : ∀ p : Fin items.length, Sound v (items.get p))
    (before coupon : Fin n → PricedGroup n) (unpaid : Fin n → ℝ) (u : ℝ)
    (excess gap : Fin n → Fin n → ℝ)
    (prior : Supports (fun i j => pricedRowValue scale i (before j)) unpaid (fun i j => excess i j + gap i j))
    (own : ∀ i, pricedRowValue scale i (coupon i) = C.couponTarget unpaid u i)
    (rival : ∀ i j, pricedRowValue scale i (coupon j) ≤ C.couponTarget unpaid u j + excess i j) :
    Supports (fun i j => pricedRowValue scale i (C.appendAwards before j ++ coupon j))
      (fun _ => 0) gap := by
  intro i j
  have h := ((C.support_before_coupon sound before unpaid u _ prior).realize own rival) i j
  simpa [pricedRowValue_append] using h

end CleanupSelection

end

end Cake.Cubic
