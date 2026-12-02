import Cake.NearCubic.SpatialLedger
import Mathlib.Tactic.Linarith

/-! Numerical envy comparisons with credits, and their realization on a
common subdivision of the actual cake (Lemma 6, equation (6)). -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Spatial
open scoped BigOperators
noncomputable section

variable {I T : Type*} {a b : ℝ}

/-- The entries are own value minus rival value, before credit is added. -/
def Supports (x : I → I → ℝ) (credit : I → ℝ) (gap : I → I → ℝ) : Prop :=
  ∀ i j, credit j - credit i + gap i j ≤ x i i - x i j

theorem Supports.add {x y : I → I → ℝ} {c d : I → ℝ} {g h : I → I → ℝ}
    (hx : Supports x c g) (hy : Supports y d h) :
    Supports (fun i j => x i j + y i j) (fun i => c i + d i)
      (fun i j => g i j + h i j) := by
  intro i j
  have a := hx i j
  have b := hy i j
  linarith

/-- A common addition to all credits does not affect a comparison. -/
theorem Supports.translate {x : I → I → ℝ} {c : I → ℝ} {g : I → I → ℝ}
    (h : Supports x c g) (r : ℝ) : Supports x (fun i => c i + r) g := by
  intro i j
  have h' := h i j
  linarith

/-- Spending whole owner-dominated groups debits only the recipient's
credit and preserves every certified margin. -/
theorem Supports.spend {x pay : I → I → ℝ} {c : I → ℝ} {g : I → I → ℝ}
    (h : Supports x c g) (dominated : ∀ i j, pay i j ≤ pay j j) :
    Supports (fun i j => x i j + pay i j) (fun i => c i - pay i i) g := by
  intro i j
  have h' := h i j
  have hpay := dominated i j
  linarith

/-- The additive bound for an arc formed by a suffix, whole groups, and a
prefix. Each bound is measured against the same owner's valuation. -/
theorem coupon_excess {α : Type*} (inside : Finset α)
    (left right : ℝ) (whole : α → ℝ) (T : ℝ)
    (hl : left ≤ T) (hr : right ≤ T) (hw : ∀ p ∈ inside, whole p ≤ 0) :
    left + (∑ p ∈ inside, whole p) + right ≤ 2 * T := by
  have hsum : ∑ p ∈ inside, whole p ≤ 0 := Finset.sum_nonpos hw
  linarith

/-- The compact preparation uses a certificate on each intersected parent
instead of owner domination on interior groups. -/
theorem compact_coupon_excess {α : Type*} (parents : Finset α)
    (excess : α → ℝ) {T : ℝ} {B : ℕ} (hT : 0 ≤ T)
    (count : parents.card ≤ B) (tested : ∀ p ∈ parents, excess p ≤ T) :
    (∑ p ∈ parents, excess p) ≤ B * T := by
  calc
    (∑ p ∈ parents, excess p) ≤ ∑ _p ∈ parents, T := Finset.sum_le_sum tested
    _ = parents.card * T := by simp
    _ ≤ B * T := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) hT

/-- Realizing exactly the remaining own credit and bounding cross-value
excess pays all the credits and retains every additional margin. -/
theorem Supports.realize {x pay : I → I → ℝ} {c : I → ℝ} {g excess : I → I → ℝ}
    (h : Supports x c (fun i j => excess i j + g i j))
    (own : ∀ i, pay i i = c i) (rival : ∀ i j, pay i j ≤ c j + excess i j) :
    Supports (fun i j => x i j + pay i j) (fun _ => 0) g := by
  intro i j
  have already := h i j
  have against := rival i j
  linarith [own i]

/-- Exact additivity of disjoint recorded pieces on a common mesh. -/
theorem mesh_value_or (m : Mesh T a b) (v : Valuation) {p q : T → Prop}
    (apart : ∀ t, ¬ (p t ∧ q t)) :
    m.value v (fun t => p t ∨ q t) = m.value v p + m.value v q := by
  classical
  induction m with
  | nil => simp [Mesh.value]
  | tile t _ _ ih =>
    by_cases hp : p t <;> by_cases hq : q t
    · exact (apart t ⟨hp, hq⟩).elim
    · simp [Mesh.value, ih, hp, hq, add_assoc]
    · simp [Mesh.value, ih, hp, hq, add_left_comm]
    · simp [Mesh.value, ih, hp, hq]

/-- The physical version of equation (6). Every row is evaluated on the
actual disjoint pieces. The scaling is positive and may be removed. -/
theorem mesh_coupons {m : Mesh T a b} {v : I → Valuation} {scale credit : I → ℝ}
    {before coupon : I → T → Prop} {gap excess : I → I → ℝ}
    (apart : ∀ j t, ¬ (before j t ∧ coupon j t))
    (beforeCredits : Supports (fun i j => scale i * m.value (v i) (before j)) credit
      (fun i j => excess i j + gap i j))
    (own : ∀ i, scale i * m.value (v i) (coupon i) = credit i)
    (rival : ∀ i j, scale i * m.value (v i) (coupon j) ≤ credit j + excess i j) :
    ∀ i j, gap i j ≤ scale i *
      (m.value (v i) (fun t => before i t ∨ coupon i t) -
        m.value (v i) (fun t => before j t ∨ coupon j t)) := by
  have paid := beforeCredits.realize own rival
  intro i j
  have comparison := paid i j
  rw [mesh_value_or m (v i) (apart i), mesh_value_or m (v i) (apart j)]
  rw [mul_sub, mul_add, mul_add]
  simpa only [sub_self, zero_add] using comparison

end
end Cake.Cubic
