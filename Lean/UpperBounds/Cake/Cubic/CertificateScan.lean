import Cake.Cubic.CertificateResidue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Finding the forcing pieces in a disagreeing parent

The scan depends only on the two recorded rows and on the order of the
physical chunks, and never permutes or duplicates chunks. Signed increments
may be negative. -/
namespace Cake.Cubic

open scoped BigOperators
noncomputable section

variable {A : Type*}

def signedTotal (value : A → ℝ) (chunks : List A) : ℝ := (chunks.map value).sum

@[simp] theorem signedTotal_append (value : A → ℝ) (a b : List A) :
    signedTotal value (a ++ b) = signedTotal value a + signedTotal value b := by
  simp [signedTotal]

@[simp] theorem signedTotal_nil (value : A → ℝ) : signedTotal value [] = 0 := rfl

@[simp] theorem signedTotal_singleton (value : A → ℝ) (x : A) :
    signedTotal value [x] = value x := by simp [signedTotal]

@[simp] theorem signedTotal_flatten (value : A → ℝ) (blocks : List (List A)) :
    signedTotal value blocks.flatten = (blocks.map (signedTotal value)).sum := by
  induction blocks with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Every time the pending signed value reaches the target, emit it as one
block. The second field is the unallocated tail. -/
def excessStep (value : A → ℝ) (e : ℝ) (state : List (List A) × List A) (x : A) :
    List (List A) × List A :=
  let next := state.2 ++ [x]
  if e ≤ signedTotal value next then (state.1 ++ [next], []) else (state.1, next)

def excessScan (value : A → ℝ) (e : ℝ) (chunks : List A) : List (List A) × List A :=
  chunks.foldl (excessStep value e) ([], [])

private theorem excessStep_conserves (value : A → ℝ) (e : ℝ)
    (state : List (List A) × List A) (x : A) :
    (excessStep value e state x).1.flatten ++ (excessStep value e state x).2 =
      (state.1.flatten ++ state.2) ++ [x] := by
  unfold excessStep
  dsimp only
  split <;> simp [List.append_assoc]

private theorem excessFold_conserves (value : A → ℝ) (e : ℝ)
    (state : List (List A) × List A) (chunks : List A) :
    (chunks.foldl (excessStep value e) state).1.flatten ++
      (chunks.foldl (excessStep value e) state).2 = (state.1.flatten ++ state.2) ++ chunks := by
  induction chunks generalizing state with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, excessStep_conserves, List.append_assoc]
    rfl

/-- The output blocks followed by the pending tail are the entire ordered
input. In particular, different blocks use disjoint occurrences. -/
theorem excessScan_conserves (value : A → ℝ) (e : ℝ) (chunks : List A) :
    (excessScan value e chunks).1.flatten ++ (excessScan value e chunks).2 = chunks := by
  simpa [excessScan] using excessFold_conserves value e ([], []) chunks

private def ExcessInvariant (value : A → ℝ) (e : ℝ) (state : List (List A) × List A) : Prop :=
  (∀ block ∈ state.1, e ≤ signedTotal value block ∧ signedTotal value block ≤ 2 * e) ∧
  signedTotal value state.2 < e

private theorem ExcessInvariant.step {value : A → ℝ} {e : ℝ} {state : List (List A) × List A}
    (valid : ExcessInvariant value e state) (he : 0 < e) {x : A} (hx : value x ≤ e) :
    ExcessInvariant value e (excessStep value e state x) := by
  unfold excessStep
  dsimp only
  split
  · rename_i enough
    refine ⟨fun block hb => ?_, by simpa using he⟩
    rcases List.mem_append.mp hb with before | new
    · exact valid.1 block before
    · have eq := List.mem_singleton.mp new
      subst block
      refine ⟨enough, ?_⟩
      rw [signedTotal_append, signedTotal_singleton]
      linarith [valid.2]
  · rename_i insufficient
    exact ⟨valid.1, lt_of_not_ge insufficient⟩

private theorem excessFold_invariant {value : A → ℝ} {e : ℝ}
    (he : 0 < e) {state : List (List A) × List A} {chunks : List A}
    (small : ∀ x ∈ chunks, value x ≤ e) (valid : ExcessInvariant value e state) :
    ExcessInvariant value e (chunks.foldl (excessStep value e) state) := by
  induction chunks generalizing state with
  | nil => exact valid
  | cons x xs ih =>
    refine ih (fun y hy => small y (List.mem_cons_of_mem _ hy)) ?_
    exact ExcessInvariant.step valid he (small x (by simp))

/-- The scan returns certified groups and a tail below the target even when
the initial total is too small to guarantee any particular group count. -/
theorem excessScan_bounds (value : A → ℝ) (e : ℝ) (chunks : List A)
    (he : 0 < e) (small : ∀ x ∈ chunks, value x ≤ e) :
    let s := excessScan value e chunks
    (∀ block ∈ s.1, e ≤ signedTotal value block ∧ signedTotal value block ≤ 2 * e) ∧
    signedTotal value s.2 < e :=
  excessFold_invariant he small ⟨by simp, by simpa using he⟩

private theorem signedTotal_bounded (value : A → ℝ) (chunks : List A) (e : ℝ)
    (h : ∀ x ∈ chunks, value x ≤ e) :
    signedTotal value chunks ≤ chunks.length * e := by
  induction chunks with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have front := h x (by simp)
    simp only [signedTotal, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at rest ⊢
    linarith

/-- With a total signed difference of at least `4ke`, the greedy scan
can supply at least `k` forcing pieces, each with signed difference in
`[e,2e]`. The value of one chunk is required to be at most `e` only in
the upward direction. -/
theorem excessScan_enough (value : A → ℝ) (e : ℝ) (chunks : List A) (k : ℕ)
    (hk : 0 < k) (he : 0 < e) (small : ∀ x ∈ chunks, value x ≤ e)
    (total : 4 * k * e ≤ signedTotal value chunks) :
    let s := excessScan value e chunks
    k ≤ s.1.length ∧
    (∀ block ∈ s.1, e ≤ signedTotal value block ∧ signedTotal value block ≤ 2 * e) ∧
    s.1.flatten ++ s.2 = chunks := by
  let s := excessScan value e chunks
  have valid : ExcessInvariant value e s := excessScan_bounds value e chunks he small
  have conservation : s.1.flatten ++ s.2 = chunks := excessScan_conserves value e chunks
  have mass : signedTotal value chunks =
      signedTotal (signedTotal value) s.1 + signedTotal value s.2 := by
    rw [← conservation, signedTotal_append, signedTotal_flatten]; rfl
  have paid := signedTotal_bounded (signedTotal value) s.1 (2 * e)
    (fun b hb => (valid.1 b hb).2)
  refine ⟨?_, valid.1, conservation⟩
  by_contra! short
  have hshort : (s.1.length : ℝ) ≤ k := Nat.cast_le.mpr short.le
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have products := mul_le_mul_of_nonneg_right hshort he.le
  have large := mul_le_mul_of_nonneg_right h1 he.le
  nlinarith [valid.2]

/-- A histogram discrepancy survives positive row rescaling somewhere in
the refined partition. The reference mass of the selected union is at most
one. This is the quantitative inequality used on p. 11. -/
theorem histogram_disagreement (cells selected : Finset A) (x ref : A → ℝ)
    {scale referenceScale η : ℝ} (hη : 0 ≤ η)
    (xTotal : ∑ p ∈ cells, x p = 1) (refTotal : ∑ p ∈ cells, ref p = 1)
    (refPart : 0 ≤ ∑ p ∈ selected, ref p)
    (refBound : (∑ p ∈ selected, ref p) ≤ 1)
    (subset : selected ⊆ cells)
    (within : ∀ p ∈ cells, |scale * x p - referenceScale * ref p| ≤ η) :
    scale * ((∑ p ∈ selected, x p) - ∑ p ∈ selected, ref p) ≤ 2 * cells.card * η := by
  have whole := sum_difference cells (fun p => scale * x p) (fun p => referenceScale * ref p) within
  simp only [← Finset.mul_sum, xTotal, refTotal, mul_one] at whole
  have part := sum_difference selected (fun p => scale * x p) (fun p => referenceScale * ref p)
    (fun p h => within p (subset h))
  simp only [← Finset.mul_sum] at part
  have size : (selected.card : ℝ) ≤ cells.card := Nat.cast_le.mpr (Finset.card_le_card subset)
  have part' := part.trans (mul_le_mul_of_nonneg_right size hη)
  have err : (referenceScale - scale) * (∑ p ∈ selected, ref p) ≤ cells.card * η :=
    calc
      (referenceScale - scale) * (∑ p ∈ selected, ref p) ≤
          |referenceScale - scale| * (∑ p ∈ selected, ref p) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) refPart
      _ ≤ |referenceScale - scale| := mul_le_of_le_one_right (abs_nonneg _) refBound
      _ ≤ cells.card * η := by rwa [abs_sub_comm]
  linarith [(abs_le.mp part').2]

end
end Cake.Cubic
