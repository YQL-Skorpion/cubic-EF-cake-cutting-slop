import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residue certificate

Lemmas 8 and 9 use bounds on prefixes, suffixes, and whole parents to
control comparison rows after two changes of units. This file states the
estimate for an arbitrary recorded finite family of parent fragments.
-/
namespace Cake.Cubic

open scoped BigOperators
noncomputable section

variable {I P F : Type*}

/-- An endpoint is certified relative to one center if its two sides both
pass the center's one-sided comparison tests. The parent and prefix are
valued using the same scaled rows. -/
def CertifiedBoundary (parent pre : I → ℝ) (center : I) (D : ℝ) : Prop :=
  (∀ i, pre i - pre center ≤ D) ∧
  ∀ i, (parent i - pre i) - (parent center - pre center) ≤ D

/-- Whole-parent tests in both directions provide the missing lower bounds
for the differences at a certified endpoint. -/
theorem CertifiedBoundary.prefix_difference {parent pre : I → ℝ}
    {center : I} {D : ℝ} (h : CertifiedBoundary parent pre center D)
    (whole : ∀ i j, |parent i - parent j| ≤ D) (i j : I) :
    |pre i - pre j| ≤ 3 * D := by
  have low (a : I) : -2 * D ≤ pre a - pre center := by
    have parentLower := (abs_le.mp (whole a center)).1
    have suffixUpper := h.2 a
    linarith
  have top (a : I) := h.1 a
  exact abs_le.mpr ⟨by linarith [low i, top j], by linarith [top i, low j]⟩

theorem CertifiedBoundary.suffix_difference {parent pre : I → ℝ}
    {center : I} {D : ℝ} (h : CertifiedBoundary parent pre center D)
    (whole : ∀ i j, |parent i - parent j| ≤ D) (i j : I) :
    |(parent i - pre i) - (parent j - pre j)| ≤ 3 * D := by
  refine CertifiedBoundary.prefix_difference
    (pre := fun a => parent a - pre a) (center := center) ?_ whole i j
  refine ⟨h.2, fun a => ?_⟩
  convert h.1 a using 1
  ring

/-- Difference of the two certified prefixes describing a fragment.
Their certificates can use different centers. -/
theorem fragment_difference {left right : I → ℝ} {D : ℝ}
    (hl : ∀ i j, |left i - left j| ≤ 3 * D)
    (hr : ∀ i j, |right i - right j| ≤ 3 * D) (i j : I) :
    |(right i - left i) - (right j - left j)| ≤ 6 * D := by
  rw [show (right i - left i) - (right j - left j) =
    (right i - right j) + (left j - left i) by ring]
  exact (abs_add_le _ _).trans (by linarith [hr i j, hl j i])

/-- Triangle inequality with the number of logical fragments recorded
explicitly. -/
theorem sum_difference {A : Type*} (s : Finset A) (x y : A → ℝ) {D : ℝ}
    (h : ∀ a ∈ s, |x a - y a| ≤ D) :
    |(∑ a ∈ s, x a) - ∑ a ∈ s, y a| ≤ s.card * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ s, (x a - y a)| ≤ ∑ a ∈ s, |x a - y a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ s, D := Finset.sum_le_sum h
    _ = s.card * D := by simp

/-- Effect of changing row units separately. The upper bound `cap` is on
the second row in its new units. -/
theorem normalized_difference {x y u v m D E cap : ℝ}
    (hm : 0 < m) (hmu : m ≤ u) (hv : 0 < v)
    (raw : |x - y| ≤ D) (totals : |u - v| ≤ E) (hn : 0 ≤ y / v)
    (upper : y / v ≤ cap) :
    |x / u - y / v| ≤ (D + cap * E) / m := by
  have hu : 0 < u := hm.trans_le hmu
  have hE : 0 ≤ E := (abs_nonneg _).trans totals
  have hD : 0 ≤ D := (abs_nonneg _).trans raw
  have hcap : 0 ≤ cap := hn.trans upper
  rw [show x / u - y / v = ((x - y) + (y / v) * (v - u)) / u by
    field_simp; ring, abs_div, abs_of_pos hu]
  have hprod : |y / v * (v - u)| ≤ cap * E := by
    rw [abs_mul, abs_of_nonneg hn, abs_sub_comm]
    exact mul_le_mul upper totals (abs_nonneg _) hcap
  calc
    |x - y + y / v * (v - u)| / u ≤ (D + cap * E) / u :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add raw hprod)) hu.le
    _ ≤ (D + cap * E) / m :=
      div_le_div_of_nonneg_left (by positivity) hm hmu

/-- First normalization by the total on surviving whole parents. The
`q⁻¹` size of one fragment cancels the `q` factor in the totals bound. -/
theorem normalize_fragment {parents : Finset P} (a : P → I → ℝ) (b : I → ℝ)
    (left right : I → ℝ) {D cap q m : ℝ} (hD : 0 ≤ D) (hq : 0 < q) (hm : 0 < m)
    (count : (parents.card : ℝ) ≤ q) (bdef : ∀ i, b i = ∑ p ∈ parents, a p i)
    (bmin : ∀ i, m ≤ b i)
    (whole : ∀ p ∈ parents, ∀ i j, |a p i - a p j| ≤ D)
    (hl : ∀ i j, |left i - left j| ≤ 3 * D)
    (hr : ∀ i j, |right i - right j| ≤ 3 * D)
    (nonneg : ∀ i, 0 ≤ (right i - left i) / b i)
    (upper : ∀ i, (right i - left i) / b i ≤ cap / q) (i j : I) :
    |(right i - left i) / b i - (right j - left j) / b j| ≤ (6 + cap) * D / m := by
  have totals : |b i - b j| ≤ q * D := by
    rw [bdef i, bdef j]
    exact (sum_difference parents (fun p => a p i) (fun p => a p j)
      (fun p hp => whole p hp i j)).trans (mul_le_mul_of_nonneg_right count hD)
  have bound := normalized_difference hm (bmin i) (hm.trans_le (bmin j))
    (fragment_difference hl hr i j) totals (nonneg j) (upper j)
  convert bound using 1
  rw [show cap / q * (q * D) = cap * D by field_simp, add_mul]

/-- Second normalization by the surviving residue. The normalized value
of any piece of it is between zero and one. -/
theorem normalize_residue {w : I → ℝ} {v : I → ℝ} {D E m : ℝ}
    (hm : 0 < m) (wmin : ∀ i, m ≤ w i)
    (part : ∀ i j, |v i - v j| ≤ D) (full : ∀ i j, |w i - w j| ≤ E)
    (nonneg : ∀ i, 0 ≤ v i) (inside : ∀ i, v i ≤ w i) (i j : I) :
    |v i / w i - v j / w j| ≤ (D + E) / m := by
  have wj := hm.trans_le (wmin j)
  have bound := normalized_difference hm (wmin i) wj (part i j) (full i j)
    (div_nonneg (nonneg j) wj.le) ((div_le_one wj).mpr (inside j))
  simpa only [one_mul] using bound

/-- Full certificate after the two normalizations, with a concrete constant.
The residue itself and the returned piece may have different fragmentations. -/
theorem compact_residue_certificate [DecidableEq F]
    {parents : Finset P} {residue piece : Finset F}
    (a : P → I → ℝ) (b : I → ℝ) (left right : F → I → ℝ)
    {D cap q m : ℝ} {N : ℕ} (hD : 0 ≤ D) (hq : 0 < q) (hm : 0 < m)
    (capNonneg : 0 ≤ cap) (parentCount : (parents.card : ℝ) ≤ q)
    (residueCount : residue.card ≤ N) (pieceCount : piece.card ≤ N)
    (bdef : ∀ i, b i = ∑ p ∈ parents, a p i) (bmin : ∀ i, m ≤ b i)
    (whole : ∀ p ∈ parents, ∀ i j, |a p i - a p j| ≤ D)
    (hl : ∀ f ∈ residue ∪ piece, ∀ i j, |left f i - left f j| ≤ 3 * D)
    (hr : ∀ f ∈ residue ∪ piece, ∀ i j, |right f i - right f j| ≤ 3 * D)
    (nonneg : ∀ f ∈ residue ∪ piece, ∀ i, 0 ≤ (right f i - left f i) / b i)
    (upper : ∀ f ∈ residue ∪ piece, ∀ i, (right f i - left f i) / b i ≤ cap / q)
    (sumPositive : ∀ i, 3 / 4 ≤ ∑ f ∈ residue, (right f i - left f i) / b i)
    (sumInside : ∀ i, (∑ f ∈ piece, (right f i - left f i) / b i) ≤
      ∑ f ∈ residue, (right f i - left f i) / b i) (i j : I) :
    |((∑ f ∈ piece, (right f i - left f i) / b i) /
        (∑ f ∈ residue, (right f i - left f i) / b i)) -
      ((∑ f ∈ piece, (right f j - left f j) / b j) /
        (∑ f ∈ residue, (right f j - left f j) / b j))| ≤
      (8 / 3) * N * ((6 + cap) * D / m) := by
  classical
  let X (s : Finset F) (i : I) := ∑ f ∈ s, (right f i - left f i) / b i
  let C := (6 + cap) * D / m
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
  have rowBound (s : Finset F) (count : s.card ≤ N) (within : s ⊆ residue ∪ piece) (i j : I) :
      |X s i - X s j| ≤ N * C := by
    apply (sum_difference s _ _ (D := C) ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) Cpos)
    intro f hf
    have ff := within hf
    exact normalize_fragment a b (left f) (right f) hD hq hm parentCount bdef bmin whole
      (hl f ff) (hr f ff) (nonneg f ff) (upper f ff) i j
  have pieceNonneg (i : I) : 0 ≤ X piece i :=
    Finset.sum_nonneg fun f hf => nonneg f (Finset.mem_union_right _ hf) i
  have bound := normalize_residue (m := (3 : ℝ) / 4) (by norm_num) sumPositive
    (rowBound piece pieceCount Finset.subset_union_right)
    (rowBound residue residueCount Finset.subset_union_left) pieceNonneg sumInside i j
  convert bound using 1
  dsimp [C]
  ring

end
end Cake.Cubic
