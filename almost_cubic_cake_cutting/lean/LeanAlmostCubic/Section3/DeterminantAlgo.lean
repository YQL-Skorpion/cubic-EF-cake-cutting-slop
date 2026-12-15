import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Division-Safe `O(d³)` Exact Gaussian Elimination for `det(I + c Aᵀ A)`

In Section 3.2–3.3 and Section 5 of *A deterministic `O(n³ log n)` protocol for exact envy-free
cake cutting*, a trial tests whether deleting marked edges leaves at most `63/64` of
`Z(G) = det(I + L_* A_Gᵀ A_G)`, where `M = I + L_* A_Gᵀ A_G` is a `3k × 3k` symmetric matrix
satisfying `xᵀ M x ≥ ‖x‖₂²`.

This module implements an explicit, branch-free, step-by-step Gaussian elimination algorithm
(`spdDetElim`) using `O(d³)` static arithmetic operations (`+`, `-`, `*`, `/`) without pivoting,
and proves:

1. **Schur-complement `M - I ≥ 0` preservation & zero-division safety**:
   After `p` elimination steps on any symmetric matrix `M` satisfying
   `∀ x, ∑ i, (x i)² ≤ ∑ i, ∑ j, x i * M i j * x j`, the remaining `(d - p) × (d - p)` trailing
   submatrix remains symmetric and still satisfies `∑_{i ≥ p} (y i)² ≤ yᵀ S_p y`.
   Consequently, every diagonal pivot `elimPivot d M p` satisfies `1 ≤ elimPivot d M p`
   (and in particular is strictly positive and nonzero, so division by zero never occurs).
2. **Exact determinant equality**:
   `spdDetElim d M = (Matrix.of M).det` (and `1 ≤ (Matrix.of M).det`).
3. **Gram matrix specializations**:
   Every matrix of the form `1 + Bᵀ * B` or `1 + c • (Aᵀ * A)` (`0 ≤ c`) satisfies symmetry and
   the unit quadratic lower bound, so all pivots are `≥ 1` and
   `spdDetElim d (1 + c • (Aᵀ * A)) = (1 + c • (Aᵀ * A)).det`.
4. **Explicit branch-free `O(d³)` straight-line register trace**:
   `spdDetSLProg` compiles `spdDetElim` into at most `2 d³ + d² + d + 2` static straight-line
   arithmetic operations (`DetSLOp`: `const`, `add`, `sub`, `mul`, `div`) with zero branching,
   proved valid (all register reads in bounds and all division denominators nonzero) and equal to
   `M.det` (`spdDetSLProg_length_le`, `spdDetSLProg_valid_and_eval`).
-/

namespace LeanAlmostCubic.Section3

open Matrix BigOperators Finset

/-! ### 1. Step-by-step Gaussian elimination without pivoting -/

/-- Single elimination step at pivot index `p : Fin d` on a `d × d` real matrix `cur`.
Using the diagonal pivot `piv := cur p p`, rows `r > p` are updated on columns `c > p` via
`cur r c - (cur r p / piv) * cur p c` and zeroed on columns `c ≤ p`; rows `r ≤ p` are unchanged. -/
noncomputable def elimStep (d : ℕ) (p : Fin d) (cur : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c =>
    if p < r then
      if p < c then
        cur r c - (cur r p / cur p p) * cur p c
      else
        0
    else
      cur r c

/-- Result of performing the first `k` pivot elimination steps (`p = 0, ..., min k d - 1`) on `M`. -/
noncomputable def elimSteps (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => M
  | k + 1 =>
    if hk : k < d then
      elimStep d ⟨k, hk⟩ (elimSteps d M k)
    else
      elimSteps d M k

/-- The final upper-triangular matrix obtained after all `d` Gaussian elimination steps. -/
noncomputable def elimFinal (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  elimSteps d M d

/-- The `p`-th diagonal pivot `cur p p` divided by at elimination step `p : Fin d`. -/
noncomputable def elimPivot (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) : ℝ :=
  elimSteps d M p.1 p p

/-- Explicit, branch-free Gaussian elimination determinant algorithm without pivoting:
eliminates columns `p = 0, ..., d - 1` using diagonal pivots and returns the product of the
final diagonal entries. Note that `Matrix (Fin d) (Fin d) ℝ` is definitionally
`Fin d → Fin d → ℝ`, while ensuring `1 + c • (Aᵀ * A)` elaborates `1` as the identity matrix. -/
noncomputable def spdDetElim (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∏ p : Fin d, elimFinal d M p p

@[simp]
lemma elimSteps_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    elimSteps d M 0 = M := rfl

lemma elimSteps_succ_of_lt (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : k < d) :
    elimSteps d M (k + 1) = elimStep d ⟨k, hk⟩ (elimSteps d M k) := by
  simp [elimSteps, hk]

lemma elimSteps_succ_of_ge (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : d ≤ k) :
    elimSteps d M (k + 1) = elimSteps d M k := by
  have hnot : ¬ k < d := Nat.not_lt.mpr hk
  simp [elimSteps, hnot]

/-- Once elimination has reached step `k ≥ r.1`, row `r` never changes in subsequent steps. -/
lemma elimSteps_row_eq_of_le (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) {r : Fin d} {k m : ℕ}
    (hrk : r.1 ≤ k) (hkm : k ≤ m) (c : Fin d) :
    elimSteps d M m r c = elimSteps d M k r c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ]
    by_cases hlt : k + t < d
    · rw [elimSteps_succ_of_lt d M hlt]
      have hnot : ¬ (⟨k + t, hlt⟩ : Fin d) < r := by
        change ¬ k + t < r.1
        omega
      simp [elimStep, hnot, ih (Nat.le_add_right k t)]
    · rw [elimSteps_succ_of_ge d M (Nat.not_lt.mp hlt)]
      exact ih (Nat.le_add_right k t)

/-- Row `p` of `elimFinal d M` agrees with row `p` at step `p.1`, right before pivot `p` is used. -/
lemma elimFinal_row_eq_elimSteps (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (p c : Fin d) :
    elimFinal d M p c = elimSteps d M p.1 p c :=
  elimSteps_row_eq_of_le d M le_rfl (Nat.le_of_lt p.2) c

/-- The `p`-th diagonal entry of `elimFinal d M` is exactly the pivot `elimPivot d M p` divided by
at step `p`. -/
lemma elimFinal_diag_eq_elimPivot (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    elimFinal d M p p = elimPivot d M p :=
  elimFinal_row_eq_elimSteps d M p p

/-- `spdDetElim d M` equals the product of the `d` pivots encountered during elimination. -/
lemma spdDetElim_eq_prod_pivots (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    spdDetElim d M = ∏ p : Fin d, elimPivot d M p := by
  unfold spdDetElim
  refine Finset.prod_congr rfl fun p _ => ?_
  exact elimFinal_diag_eq_elimPivot d M p

/-- Connection to `Fin.foldl`: `elimFinal d M` is identical to folding `elimStep d` across
`p = 0, ..., d - 1`. -/
lemma elimFinal_eq_foldl (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    elimFinal d M = Fin.foldl d (fun cur p => elimStep d p cur) M := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ d),
      elimSteps d M k =
        Fin.foldl k (fun cur (p : Fin k) => elimStep d ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩ cur) M by
    simpa [elimFinal] using h d le_rfl
  intro k hk
  induction k with
  | zero =>
    simp [elimSteps]
  | succ k ih =>
    have hk_lt : k < d := Nat.lt_of_succ_le hk
    rw [elimSteps_succ_of_lt d M hk_lt, Fin.foldl_succ_last]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (Nat.le_of_lt hk_lt)]

/-- After `k` elimination steps, all entries strictly below the diagonal in columns `< k` are `0`. -/
lemma elimSteps_zero_below_diag (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (i j : Fin d) (hjk : j.1 < k) (hji : j < i) :
    elimSteps d M k i j = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < d
    · rw [elimSteps_succ_of_lt d M hk]
      by_cases hpi : (⟨k, hk⟩ : Fin d) < i
      · have hnpj : ¬ (⟨k, hk⟩ : Fin d) < j := by
          change ¬ k < j.1
          omega
        simp [elimStep, hpi, hnpj]
      · have hj_lt_k : j.1 < k := by
          change ¬ k < i.1 at hpi
          have hji' : j.1 < i.1 := hji
          omega
        simp [elimStep, hpi, ih hj_lt_k]
    · rw [elimSteps_succ_of_ge d M (Nat.not_lt.mp hk)]
      have hj_lt_k : j.1 < k := lt_of_lt_of_le j.2 (Nat.not_lt.mp hk)
      exact ih hj_lt_k

/-- For every input matrix `M`, `elimFinal d M` is upper triangular. -/
lemma elimFinal_isUpperTriangular (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (elimFinal d M).IsUpperTriangular := by
  intro i j hji
  exact elimSteps_zero_below_diag d M d i j j.2 hji

/-! ### 2. Schur-complement preservation of `S_pᵀ = S_p` and `S_p - I ≥ 0` (Pivot bounds `≥ 1`) -/

/-- The active index set `{i : Fin d | k ≤ i.1}` of the `(d - k) × (d - k)` trailing submatrix
after `k` elimination steps. -/
def trailingIndices (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i : Fin d => k ≤ i.1)

@[simp]
lemma mem_trailingIndices {d k : ℕ} {i : Fin d} :
    i ∈ trailingIndices d k ↔ k ≤ i.1 := by
  simp [trailingIndices]

@[simp]
lemma trailingIndices_zero (d : ℕ) :
    trailingIndices d 0 = Finset.univ := by
  ext i
  simp [trailingIndices]

lemma trailingIndices_eq_insert {d k : ℕ} (hk : k < d) :
    trailingIndices d k = insert (⟨k, hk⟩ : Fin d) (trailingIndices d (k + 1)) := by
  ext i
  simp only [trailingIndices, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

lemma notMem_trailingIndices_succ {d k : ℕ} (hk : k < d) :
    (⟨k, hk⟩ : Fin d) ∉ trailingIndices d (k + 1) := by
  simp [trailingIndices]

/-- Invariant on the `(d - k) × (d - k)` trailing submatrix (`i, j ≥ k`) of `S`:
1. `S` is symmetric on indices `≥ k`;
2. `S - I` is positive semidefinite on indices `≥ k`:
   `∑_{i ≥ k} (y i)² ≤ ∑_{i ≥ k} ∑_{j ≥ k} y i * S i j * y j` for all `y : Fin d → ℝ`. -/
def TrailingSymmAndGeOne (d k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j : Fin d, k ≤ i.1 → k ≤ j.1 → S i j = S j i) ∧
  (∀ y : Fin d → ℝ,
    (∑ i ∈ trailingIndices d k, (y i) ^ 2) ≤
      ∑ i ∈ trailingIndices d k, ∑ j ∈ trailingIndices d k, y i * S i j * y j)

/-- Evaluating the trailing quadratic form at the `p`-th standard basis vector (`k ≤ p.1`) yields
`1 ≤ S p p`. -/
lemma TrailingSymmAndGeOne.diag_ge_one {d k : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : TrailingSymmAndGeOne d k S) {p : Fin d} (hp : k ≤ p.1) :
    1 ≤ S p p := by
  have hp_mem : p ∈ trailingIndices d k := mem_trailingIndices.mpr hp
  let e : Fin d → ℝ := fun i => if i = p then 1 else 0
  have hquad := hS.2 e
  have hLHS : (∑ i ∈ trailingIndices d k, (e i) ^ 2) = 1 := by
    rw [Finset.sum_eq_single p]
    · simp [e]
    · intro i _ hip
      simp [e, hip]
    · intro hnot
      exact False.elim (hnot hp_mem)
  have hRHS : (∑ i ∈ trailingIndices d k, ∑ j ∈ trailingIndices d k, e i * S i j * e j) = S p p := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · simp [e]
      · intro j _ hjp
        simp [e, hjp]
      · intro hnot
        exact False.elim (hnot hp_mem)
    · intro i _ hip
      apply Finset.sum_eq_zero
      intro j _
      simp [e, hip]
    · intro hnot
      exact False.elim (hnot hp_mem)
  linarith

lemma TrailingSymmAndGeOne.diag_pos {d k : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : TrailingSymmAndGeOne d k S) {p : Fin d} (hp : k ≤ p.1) :
    0 < S p p :=
  lt_of_lt_of_le zero_lt_one (hS.diag_ge_one hp)

lemma TrailingSymmAndGeOne.diag_ne_zero {d k : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : TrailingSymmAndGeOne d k S) {p : Fin d} (hp : k ≤ p.1) :
    S p p ≠ 0 :=
  ne_of_gt (hS.diag_pos hp)

/-- **Key Schur-complement lemma**: eliminating row and column `k` preserves symmetry and the
unit quadratic lower bound `S - I ≥ 0` on the remaining `(d - (k + 1)) × (d - (k + 1))`
trailing submatrix.

Proof: given `y`, evaluate `xᵀ S x` at `x_k := -(1 / S_{k,k}) ∑_{j > k} S_{k,j} y_j` and
`x_j := y_j` (`j > k`). Then `yᵀ S' y = xᵀ S x ≥ x_k² + ∑_{j > k} y_j² ≥ ∑_{j > k} y_j²`. -/
lemma TrailingSymmAndGeOne.elimStep {d k : ℕ} (hk : k < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : TrailingSymmAndGeOne d k S) :
    TrailingSymmAndGeOne d (k + 1) (Section3.elimStep d ⟨k, hk⟩ S) := by
  set pk : Fin d := ⟨k, hk⟩
  have hpk_val : pk.1 = k := rfl
  let piv : ℝ := S pk pk
  have hpiv_ge : 1 ≤ piv := hS.diag_ge_one (by rw [hpk_val])
  have hpiv_ne : piv ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hpiv_ge)
  refine ⟨?_, ?_⟩
  · -- 1. Symmetry on indices `≥ k + 1`
    intro i j hi hj
    have hpi : pk < i := Fin.lt_def.mpr (by rw [hpk_val]; omega)
    have hpj : pk < j := Fin.lt_def.mpr (by rw [hpk_val]; omega)
    have hij_symm : S i j = S j i := hS.1 i j (by omega) (by omega)
    have hip_symm : S i pk = S pk i := hS.1 i pk (by omega) (by rw [hpk_val])
    have hjp_symm : S j pk = S pk j := hS.1 j pk (by omega) (by rw [hpk_val])
    simp only [Section3.elimStep, Matrix.of_apply, hpi, hpj, ↓reduceIte]
    rw [hij_symm, hip_symm, ← hjp_symm]
    ring
  · -- 2. Quadratic form lower bound `∑_{i ≥ k+1} y_i² ≤ yᵀ S' y`
    intro y
    let T : Finset (Fin d) := trailingIndices d (k + 1)
    have hsplit : trailingIndices d k = insert pk T := trailingIndices_eq_insert hk
    have hpk_notMem : pk ∉ T := notMem_trailingIndices_succ hk
    let s : ℝ := ∑ j ∈ T, S pk j * y j
    let x : Fin d → ℝ := fun i => if i = pk then -(s / piv) else y i
    have hx_pk : x pk = -(s / piv) := by simp [x]
    have hx_T : ∀ i ∈ T, x i = y i := by
      intro i hi
      have hne : i ≠ pk := fun h => hpk_notMem (h ▸ hi)
      simp [x, hne]
    -- Compare LHS: `∑_{i ∈ T} y_i² ≤ x_pk² + ∑_{i ∈ T} y_i² = ∑_{i ≥ k} x_i²`
    have hLHS_eq : (∑ i ∈ trailingIndices d k, (x i) ^ 2) =
        (x pk) ^ 2 + ∑ i ∈ T, (y i) ^ 2 := by
      rw [hsplit, Finset.sum_insert hpk_notMem]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hx_T i hi]
    have hLHS_le : (∑ i ∈ T, (y i) ^ 2) ≤ ∑ i ∈ trailingIndices d k, (x i) ^ 2 := by
      rw [hLHS_eq]
      linarith [sq_nonneg (x pk)]
    -- Compute RHS: `∑_{i, j ≥ k} x_i S_{i,j} x_j = ∑_{i, j ∈ T} y_i S'_{i,j} y_j`
    have hRHS_expand :
        (∑ i ∈ trailingIndices d k, ∑ j ∈ trailingIndices d k, x i * S i j * x j) =
        x pk * piv * x pk + x pk * s + s * x pk +
          ∑ i ∈ T, ∑ j ∈ T, y i * S i j * y j := by
      rw [hsplit, Finset.sum_insert hpk_notMem, Finset.sum_insert hpk_notMem]
      have h_row_pk : (∑ j ∈ T, x pk * S pk j * x j) = x pk * s := by
        have h1 : (∑ j ∈ T, x pk * S pk j * x j) = ∑ j ∈ T, x pk * (S pk j * y j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hx_T j hj, mul_assoc]
        rw [h1, ← Finset.mul_sum]
      have h_rows_T :
          (∑ i ∈ T, ∑ j ∈ insert pk T, x i * S i j * x j) =
          s * x pk + ∑ i ∈ T, ∑ j ∈ T, y i * S i j * y j := by
        have h1 : (∑ i ∈ T, ∑ j ∈ insert pk T, x i * S i j * x j) =
            (∑ i ∈ T, x i * S i pk * x pk) + ∑ i ∈ T, ∑ j ∈ T, x i * S i j * x j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_insert hpk_notMem
        rw [h1]
        congr 1
        · have h2 : (∑ i ∈ T, x i * S i pk * x pk) = ∑ i ∈ T, (S pk i * y i) * x pk := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_ge : k ≤ i.1 := by
              have hi' : k + 1 ≤ i.1 := mem_trailingIndices.mp hi
              omega
            rw [hx_T i hi, hS.1 i pk hi_ge (by rw [hpk_val])]
            ring
          rw [h2, ← Finset.sum_mul]
        · refine Finset.sum_congr rfl fun i hi => ?_
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hx_T i hi, hx_T j hj]
      rw [h_row_pk, h_rows_T]
      change x pk * piv * x pk + x pk * s + (s * x pk + ∑ i ∈ T, ∑ j ∈ T, y i * S i j * y j) = _
      ring
    -- Expand `yᵀ S' y`
    have hS'_quad :
        (∑ i ∈ T, ∑ j ∈ T, y i * Section3.elimStep d pk S i j * y j) =
        (∑ i ∈ T, ∑ j ∈ T, y i * S i j * y j) - (s / piv) * s := by
      have h1 :
          (∑ i ∈ T, ∑ j ∈ T, y i * Section3.elimStep d pk S i j * y j) =
          ∑ i ∈ T, ∑ j ∈ T, (y i * S i j * y j - ((S pk i * y i) * piv⁻¹) * (S pk j * y j)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi' : k + 1 ≤ i.1 := mem_trailingIndices.mp hi
        have hj' : k + 1 ≤ j.1 := mem_trailingIndices.mp hj
        have hpi : pk < i := Fin.lt_def.mpr (by rw [hpk_val]; omega)
        have hpj : pk < j := Fin.lt_def.mpr (by rw [hpk_val]; omega)
        have hip_symm : S i pk = S pk i := hS.1 i pk (by omega) (by rw [hpk_val])
        simp only [Section3.elimStep, Matrix.of_apply, hpi, hpj, ↓reduceIte]
        change y i * (S i j - (S i pk / piv) * S pk j) * y j = _
        rw [hip_symm, div_eq_mul_inv]
        ring
      rw [h1]
      have h2 :
          (∑ i ∈ T, ∑ j ∈ T, (y i * S i j * y j - ((S pk i * y i) * piv⁻¹) * (S pk j * y j))) =
          (∑ i ∈ T, ∑ j ∈ T, y i * S i j * y j) -
            ∑ i ∈ T, ∑ j ∈ T, ((S pk i * y i) * piv⁻¹) * (S pk j * y j) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [h2]
      congr 1
      have h3 : (∑ i ∈ T, ∑ j ∈ T, ((S pk i * y i) * piv⁻¹) * (S pk j * y j)) =
          ∑ i ∈ T, ((S pk i * y i) * piv⁻¹) * s := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
      rw [h3, ← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
    -- Match the Schur-complement scalar terms: `x_pk * piv * x_pk + 2 * s * x_pk = -(s / piv) * s`
    have hscalar : x pk * piv * x pk + x pk * s + s * x pk = -((s / piv) * s) := by
      rw [hx_pk]
      field_simp [hpiv_ne]
      ring
    have hRHS_eq :
        (∑ i ∈ trailingIndices d k, ∑ j ∈ trailingIndices d k, x i * S i j * x j) =
        ∑ i ∈ T, ∑ j ∈ T, y i * Section3.elimStep d pk S i j * y j := by
      rw [hRHS_expand, hS'_quad, hscalar]
      ring
    exact le_trans hLHS_le (hRHS_eq ▸ hS.2 x)

/-- By induction on elimination steps `k`, every intermediate matrix `elimSteps d M k` preserves
symmetry and `S_k - I ≥ 0` on its `(d - k) × (d - k)` trailing submatrix whenever `M` is symmetric
and satisfies `∀ x, ∑ i, (x i)² ≤ xᵀ M x`. -/
theorem elimSteps_trailingSymmAndGeOne (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (k : ℕ) :
    TrailingSymmAndGeOne d k (elimSteps d M k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j _ _
      have h := congr_fun (congr_fun hSymm j) i
      simpa [Matrix.transpose_apply] using h
    · intro y
      simpa [trailingIndices_zero] using hQuad y
  | succ k ih =>
    by_cases hk : k < d
    · rw [elimSteps_succ_of_lt d M hk]
      exact ih.elimStep hk
    · rw [elimSteps_succ_of_ge d M (Nat.not_lt.mp hk)]
      have hempty : trailingIndices d (k + 1) = ∅ := by
        ext i
        simp only [mem_trailingIndices, Finset.notMem_empty, iff_false]
        omega
      refine ⟨?_, ?_⟩
      · intro i _ hi _
        omega
      · intro y
        simp [hempty]

/-- Explicit `(d - p) × (d - p)` trailing submatrix `S_p` remaining after `p` elimination steps. -/
noncomputable def trailingSubmatrix (d p : ℕ) (hp : p ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d - p)) (Fin (d - p)) ℝ :=
  Matrix.of fun i j =>
    elimSteps d M p ⟨p + i.1, by omega⟩ ⟨p + j.1, by omega⟩

/-- After `p ≤ d` elimination steps, the `(d - p) × (d - p)` trailing submatrix `S_p` is symmetric:
`S_pᵀ = S_p`. -/
theorem trailingSubmatrix_transpose (d p : ℕ) (hp : p ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    (trailingSubmatrix d p hp M)ᵀ = trailingSubmatrix d p hp M := by
  have htr := elimSteps_trailingSymmAndGeOne d M hSymm hQuad p
  ext i j
  simp only [trailingSubmatrix, Matrix.transpose_apply, Matrix.of_apply]
  exact htr.1 ⟨p + j.1, by omega⟩ ⟨p + i.1, by omega⟩ (Nat.le_add_right p j.1) (Nat.le_add_right p i.1)

/-- After `p ≤ d` elimination steps, the `(d - p) × (d - p)` trailing submatrix `S_p` satisfies
`∀ y, ∑ i, (y i)² ≤ yᵀ S_p y` (i.e., `S_p - I` remains positive semidefinite). -/
theorem trailingSubmatrix_quad_ge_one (d p : ℕ) (hp : p ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (y : Fin (d - p) → ℝ) :
    (∑ i : Fin (d - p), (y i) ^ 2) ≤
      ∑ i : Fin (d - p), ∑ j : Fin (d - p), y i * trailingSubmatrix d p hp M i j * y j := by
  have htr := (elimSteps_trailingSymmAndGeOne d M hSymm hQuad p).2
  let yExt : Fin d → ℝ := fun idx =>
    if h : p ≤ idx.1 then y ⟨idx.1 - p, by omega⟩ else 0
  let emb : Fin (d - p) → Fin d := fun i => ⟨p + i.1, by omega⟩
  have hemb_mem : ∀ i ∈ (Finset.univ : Finset (Fin (d - p))), emb i ∈ trailingIndices d p := by
    intro i _
    simp [emb]
  have hemb_inj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (d - p))),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin (d - p))), emb i₁ = emb i₂ → i₁ = i₂ := by
    intro i₁ _ i₂ _ h
    rw [Fin.ext_iff] at h ⊢
    dsimp [emb] at h
    omega
  have hemb_surj : ∀ idx ∈ trailingIndices d p,
      ∃ i, ∃ (_ : i ∈ (Finset.univ : Finset (Fin (d - p)))), emb i = idx := by
    intro idx hidx
    have hge : p ≤ idx.1 := mem_trailingIndices.mp hidx
    refine ⟨⟨idx.1 - p, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp [emb]
    omega
  have hyExt_emb : ∀ i : Fin (d - p), yExt (emb i) = y i := by
    intro i
    have hge : p ≤ (emb i).1 := Nat.le_add_right p i.1
    simp only [yExt, hge, ↓reduceDIte]
    congr 1
    ext
    dsimp [emb]
    omega
  have hLHS : (∑ i : Fin (d - p), (y i) ^ 2) = ∑ idx ∈ trailingIndices d p, (yExt idx) ^ 2 := by
    refine Finset.sum_bij (fun i _ => emb i) hemb_mem hemb_inj hemb_surj ?_
    intro i _
    rw [hyExt_emb i]
  have hRHS :
      (∑ i : Fin (d - p), ∑ j : Fin (d - p), y i * trailingSubmatrix d p hp M i j * y j) =
      ∑ idx₁ ∈ trailingIndices d p, ∑ idx₂ ∈ trailingIndices d p,
        yExt idx₁ * elimSteps d M p idx₁ idx₂ * yExt idx₂ := by
    refine Finset.sum_bij (fun i _ => emb i) hemb_mem hemb_inj hemb_surj ?_
    intro i _
    refine Finset.sum_bij (fun j _ => emb j) hemb_mem hemb_inj hemb_surj ?_
    intro j _
    rw [hyExt_emb i, hyExt_emb j]
    rfl
  rw [hLHS, hRHS]
  exact htr yExt

/-- **Pivot lower bound (`≥ 1`)**: every diagonal pivot `elimPivot d M p` encountered during
`spdDetElim d M` is at least `1`. -/
theorem elimPivot_ge_one (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (p : Fin d) :
    1 ≤ elimPivot d M p :=
  (elimSteps_trailingSymmAndGeOne d M hSymm hQuad p.1).diag_ge_one le_rfl

/-- Every diagonal pivot encountered during `spdDetElim d M` is strictly positive. -/
theorem elimPivot_pos (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (p : Fin d) :
    0 < elimPivot d M p :=
  lt_of_lt_of_le zero_lt_one (elimPivot_ge_one d M hSymm hQuad p)

/-- **Zero-division safety**: no pivot encountered during `spdDetElim d M` is ever zero. -/
theorem elimPivot_ne_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (p : Fin d) :
    elimPivot d M p ≠ 0 :=
  ne_of_gt (elimPivot_pos d M hSymm hQuad p)

/-! ### 3. Determinant invariance of row elimination and `spdDetElim d M = M.det` -/

/-- Adding scalar multiples `α r` of a fixed pivot row `pk` to all other rows (`α pk = 0`) leaves
the matrix determinant unchanged. -/
lemma det_add_row_multiples (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (pk : Fin d)
    (α : Fin d → ℝ) (hα : α pk = 0) :
    (Matrix.of fun r c => A r c + α r * A pk c).det = A.det := by
  let B : ℕ → Matrix (Fin d) (Fin d) ℝ := fun m =>
    Matrix.of fun r c => if r.1 < m then A r c + α r * A pk c else A r c
  suffices hB : ∀ m : ℕ, (B m).det = A.det by
    have hBd : B d = Matrix.of fun r c => A r c + α r * A pk c := by
      ext r c
      simp [B, r.2]
    rw [← hBd]
    exact hB d
  intro m
  induction m with
  | zero =>
    have hB0 : B 0 = A := by
      ext r c
      simp [B]
    rw [hB0]
  | succ m ih =>
    by_cases hm : m < d
    · let rm : Fin d := ⟨m, hm⟩
      by_cases hrm_pk : rm = pk
      · have hEq : B (m + 1) = B m := by
          ext r c
          by_cases hr : r = rm
          · subst hr
            subst hrm_pk
            simp [B, hα]
          · have hiff : (r.1 < m + 1) ↔ (r.1 < m) := by
              have hne : r.1 ≠ m := fun h => hr (Fin.ext h)
              omega
            simp [B, hiff]
        rw [hEq, ih]
      · have hUpd : B (m + 1) = (B m).updateRow rm (B m rm + α rm • B m pk) := by
          have hBm_pk : ∀ c : Fin d, B m pk c = A pk c := by
            intro c
            simp [B, hα]
          have hBm_rm : ∀ c : Fin d, B m rm c = A rm c := by
            intro c
            have hnot : ¬ rm.1 < m := Nat.lt_irrefl m
            simp [B, hnot]
          ext r c
          by_cases hr : r = rm
          · subst hr
            have hlt : rm.1 < m + 1 := Nat.lt_succ_self m
            simp [Matrix.updateRow_self, B, hlt, hBm_rm, hBm_pk, smul_eq_mul]
          · have hiff : (r.1 < m + 1) ↔ (r.1 < m) := by
              have hne : r.1 ≠ m := fun h => hr (Fin.ext h)
              omega
            simp [Matrix.updateRow_ne hr, B, hiff]
        rw [hUpd, Matrix.det_updateRow_add_smul_self (B m) hrm_pk (α rm), ih]
    · have hEq : B (m + 1) = B m := by
        ext r c
        have hlt1 : r.1 < m := lt_of_lt_of_le r.2 (Nat.not_lt.mp hm)
        have hlt2 : r.1 < m + 1 := Nat.lt_succ_of_lt hlt1
        simp [B, hlt1, hlt2]
      rw [hEq, ih]

/-- Whenever `cur` already has zeros strictly below the diagonal in columns `< p.1` and has a
nonzero pivot `cur p p ≠ 0`, `elimStep d p cur` is an exact row-addition operation across *all*
columns and therefore preserves the determinant. -/
lemma det_elimStep_eq (d : ℕ) (p : Fin d) (cur : Matrix (Fin d) (Fin d) ℝ)
    (hzeros : ∀ i j : Fin d, j.1 < p.1 → j < i → cur i j = 0)
    (hpiv : cur p p ≠ 0) :
    (elimStep d p cur).det = cur.det := by
  let α : Fin d → ℝ := fun r => if p < r then -(cur r p / cur p p) else 0
  have hα : α p = 0 := by simp [α]
  have hmat : elimStep d p cur =
      Matrix.of (fun r c => cur r c + α r * cur p c) := by
    ext r c
    simp only [Matrix.of_apply, elimStep, α]
    by_cases hpr : p < r
    · simp only [hpr, ↓reduceIte]
      by_cases hpc : p < c
      · simp only [hpc, ↓reduceIte]
        ring
      · simp only [hpc, ↓reduceIte]
        rcases eq_or_lt_of_le (not_lt.mp hpc) with rfl | hcp
        · -- Column `c = p`: `cur r p - (cur r p / cur p p) * cur p p = 0`
          have hcancel : (cur r c / cur c c) * cur c c = cur r c :=
            div_mul_cancel₀ (cur r c) hpiv
          linarith
        · -- Column `c < p`: both `cur r c = 0` and `cur p c = 0` by `hzeros`
          have hrc : cur r c = 0 := hzeros r c hcp (lt_trans hcp hpr)
          have hpc0 : cur p c = 0 := hzeros p c hcp hcp
          simp [hrc, hpc0]
    · simp [hpr]
  rw [hmat]
  exact det_add_row_multiples d cur p α hα

/-- Determinant preservation across `k` elimination steps whenever all pivots up to `k` are
nonzero. -/
lemma det_elimSteps_eq_of_pivots_ne_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (hpiv : ∀ p : Fin d, p.1 < k → elimPivot d M p ≠ 0) :
    (elimSteps d M k).det = M.det := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [elimSteps_succ_of_lt d M hk]
      let pk : Fin d := ⟨k, hk⟩
      have hpiv_pk : elimSteps d M k pk pk ≠ 0 := by
        simpa [elimPivot, pk] using hpiv pk (Nat.lt_succ_self k)
      have hstep := det_elimStep_eq d pk (elimSteps d M k)
        (elimSteps_zero_below_diag d M k) hpiv_pk
      rw [hstep]
      exact ih (fun p hp => hpiv p (Nat.lt_succ_of_lt hp))
    · rw [elimSteps_succ_of_ge d M (Nat.not_lt.mp hk)]
      exact ih (fun p hp => hpiv p (Nat.lt_succ_of_lt hp))

/-- General determinant correctness of `spdDetElim` whenever all `d` elimination pivots are
nonzero. -/
theorem spdDetElim_eq_det_of_pivots_ne_zero (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hpiv : ∀ p : Fin d, elimPivot d M p ≠ 0) :
    spdDetElim d M = M.det := by
  have hdet : (elimFinal d M).det = M.det :=
    det_elimSteps_eq_of_pivots_ne_zero d M d (fun p _ => hpiv p)
  have htri : (elimFinal d M).det = ∏ p : Fin d, elimFinal d M p p :=
    Matrix.det_of_isUpperTriangular (elimFinal_isUpperTriangular d M)
  unfold spdDetElim
  rw [← htri, hdet]

/-- **Exact Determinant Equality**: for every symmetric `d × d` matrix `M` satisfying
`∀ x, ∑ i, (x i)² ≤ ∑ i, ∑ j, x i * M i j * x j` (i.e., `M - I` is positive semidefinite),
`spdDetElim d M` never divides by zero and computes `M.det` (`= (Matrix.of M).det`) exactly. -/
theorem spdDetElim_eq_det (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    spdDetElim d M = M.det :=
  spdDetElim_eq_det_of_pivots_ne_zero d M (elimPivot_ne_zero d M hSymm hQuad)

/-- Equivalent `Fin d → Fin d → ℝ` formulation: `spdDetElim d M = (Matrix.of M).det`. -/
theorem spdDetElim_eq_det_ofFn (d : ℕ) (M : Fin d → Fin d → ℝ)
    (hSymm : (Matrix.of M)ᵀ = Matrix.of M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    spdDetElim d M = (Matrix.of M).det :=
  spdDetElim_eq_det d (Matrix.of M) hSymm hQuad

/-- Because every pivot is `≥ 1`, both `spdDetElim d M` and `M.det` are `≥ 1`. -/
theorem one_le_spdDetElim (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    1 ≤ spdDetElim d M := by
  rw [spdDetElim_eq_prod_pivots]
  refine Finset.prod_induction (elimPivot d M) (fun z : ℝ => 1 ≤ z) ?_ le_rfl ?_
  · intro a b ha hb
    nlinarith
  · intro p _
    exact elimPivot_ge_one d M hSymm hQuad p

theorem one_le_det_of_quad_ge_one (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    1 ≤ M.det := by
  rw [← spdDetElim_eq_det d M hSymm hQuad]
  exact one_le_spdDetElim d M hSymm hQuad

/-! ### 4. Specializations to `1 + c • (Aᵀ * A)` (`0 ≤ c`) and `1 + Bᵀ * B` -/

/-- `1 + c • (Aᵀ * A)` is symmetric (`Mᵀ = M`) for any `A : Matrix ι (Fin d) ℝ` and `c : ℝ`. -/
theorem one_add_smul_transpose_mul_self_transpose {ι : Type*} [Fintype ι]
    (d : ℕ) (c : ℝ) (A : Matrix ι (Fin d) ℝ) :
    (1 + c • (Aᵀ * A))ᵀ = 1 + c • (Aᵀ * A) := by
  simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Quadratic identity:
`xᵀ (I + c Aᵀ A) x = ∑ i, (x i)² + c * ∑ r, (∑ i, A r i * x i)²`. -/
lemma quadForm_one_add_smul_transpose_mul_self {ι : Type*} [Fintype ι]
    (d : ℕ) (c : ℝ) (A : Matrix ι (Fin d) ℝ) (x : Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d,
        x i * ((1 : Matrix (Fin d) (Fin d) ℝ) + c • (Aᵀ * A)) i j * x j) =
      (∑ i : Fin d, (x i) ^ 2) + c * ∑ r : ι, (∑ i : Fin d, A r i * x i) ^ 2 := by
  have hsplit :
      (∑ i : Fin d, ∑ j : Fin d,
          x i * ((1 : Matrix (Fin d) (Fin d) ℝ) + c • (Aᵀ * A)) i j * x j) =
      (∑ i : Fin d, ∑ j : Fin d, x i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * x j) +
        ∑ i : Fin d, ∑ j : Fin d, x i * (c • (Aᵀ * A)) i j * x j := by
    simp_rw [Matrix.add_apply, left_distrib, right_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply_eq, sq]
    · intro j _ hji
      simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  · have hgram :
        (∑ i : Fin d, ∑ j : Fin d, x i * (c • (Aᵀ * A)) i j * x j) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ r : ι, (c * (A r i * x i)) * (A r j * x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hgram]
    have hswap1 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ r : ι, (c * (A r i * x i)) * (A r j * x j)) =
        ∑ i : Fin d, ∑ r : ι, ∑ j : Fin d, (c * (A r i * x i)) * (A r j * x j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfactor :
        (∑ i : Fin d, ∑ j : Fin d, (c * (A r i * x i)) * (A r j * x j)) =
        c * ((∑ i : Fin d, A r i * x i) * (∑ j : Fin d, A r j * x j)) := by
      have hinner :
          (∑ i : Fin d, ∑ j : Fin d, (c * (A r i * x i)) * (A r j * x j)) =
          ∑ i : Fin d, c * ((A r i * x i) * ∑ j : Fin d, A r j * x j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, mul_assoc]
      rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor, sq]

/-- For `0 ≤ c` and any `A : Matrix ι (Fin d) ℝ`, `M = 1 + c • (Aᵀ * A)` satisfies the unit
quadratic lower bound `∀ x, ∑ i, (x i)² ≤ ∑ i, ∑ j, x i * M i j * x j`. -/
theorem one_add_smul_transpose_mul_self_quad_ge_one {ι : Type*} [Fintype ι]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι (Fin d) ℝ) (x : Fin d → ℝ) :
    (∑ i : Fin d, (x i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d,
        x i * ((1 : Matrix (Fin d) (Fin d) ℝ) + c • (Aᵀ * A)) i j * x j := by
  rw [quadForm_one_add_smul_transpose_mul_self]
  have hsum_nonneg : 0 ≤ ∑ r : ι, (∑ i : Fin d, A r i * x i) ^ 2 :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  linarith [mul_nonneg hc hsum_nonneg]

/-- Every pivot encountered by `spdDetElim` on `1 + c • (Aᵀ * A)` (`0 ≤ c`) is at least `1`. -/
theorem elimPivot_one_add_smul_transpose_mul_self_ge_one {ι : Type*} [Fintype ι]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι (Fin d) ℝ) (p : Fin d) :
    1 ≤ elimPivot d (1 + c • (Aᵀ * A)) p :=
  elimPivot_ge_one d (1 + c • (Aᵀ * A))
    (one_add_smul_transpose_mul_self_transpose d c A)
    (one_add_smul_transpose_mul_self_quad_ge_one d hc A) p

/-- Zero-division safety on `1 + c • (Aᵀ * A)` (`0 ≤ c`): every pivot is nonzero. -/
theorem elimPivot_one_add_smul_transpose_mul_self_ne_zero {ι : Type*} [Fintype ι]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι (Fin d) ℝ) (p : Fin d) :
    elimPivot d (1 + c • (Aᵀ * A)) p ≠ 0 :=
  elimPivot_ne_zero d (1 + c • (Aᵀ * A))
    (one_add_smul_transpose_mul_self_transpose d c A)
    (one_add_smul_transpose_mul_self_quad_ge_one d hc A) p

/-- **Exact determinant equality for `1 + c • (Aᵀ * A)` (`0 ≤ c`)**:
`spdDetElim d (1 + c • (Aᵀ * A)) = (1 + c • (Aᵀ * A)).det`. -/
theorem spdDetElim_one_add_smul_transpose_mul_self {ι : Type*} [Fintype ι]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι (Fin d) ℝ) :
    spdDetElim d (1 + c • (Aᵀ * A)) = (1 + c • (Aᵀ * A)).det :=
  spdDetElim_eq_det d (1 + c • (Aᵀ * A))
    (one_add_smul_transpose_mul_self_transpose d c A)
    (one_add_smul_transpose_mul_self_quad_ge_one d hc A)

/-- Determinant lower bound `1 ≤ (1 + c • (Aᵀ * A)).det` for `0 ≤ c`. -/
theorem one_le_det_one_add_smul_transpose_mul_self {ι : Type*} [Fintype ι]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι (Fin d) ℝ) :
    1 ≤ (1 + c • (Aᵀ * A)).det :=
  one_le_det_of_quad_ge_one d (1 + c • (Aᵀ * A))
    (one_add_smul_transpose_mul_self_transpose d c A)
    (one_add_smul_transpose_mul_self_quad_ge_one d hc A)

/-- `1 + Bᵀ * B` is symmetric (`Mᵀ = M`). -/
theorem one_add_transpose_mul_self_transpose {ι : Type*} [Fintype ι]
    (d : ℕ) (B : Matrix ι (Fin d) ℝ) :
    (1 + Bᵀ * B)ᵀ = 1 + Bᵀ * B := by
  simp [Matrix.transpose_add, Matrix.transpose_mul]

/-- `1 + Bᵀ * B` satisfies the unit quadratic lower bound `∀ x, ∑ i, (x i)² ≤ xᵀ (1 + Bᵀ B) x`. -/
theorem one_add_transpose_mul_self_quad_ge_one {ι : Type*} [Fintype ι]
    (d : ℕ) (B : Matrix ι (Fin d) ℝ) (x : Fin d → ℝ) :
    (∑ i : Fin d, (x i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d,
        x i * ((1 : Matrix (Fin d) (Fin d) ℝ) + Bᵀ * B) i j * x j := by
  simpa using one_add_smul_transpose_mul_self_quad_ge_one d zero_le_one B x

/-- Every pivot encountered by `spdDetElim` on `1 + Bᵀ * B` is at least `1` (hence nonzero). -/
theorem elimPivot_one_add_transpose_mul_self_ge_one {ι : Type*} [Fintype ι]
    (d : ℕ) (B : Matrix ι (Fin d) ℝ) (p : Fin d) :
    1 ≤ elimPivot d (1 + Bᵀ * B) p := by
  simpa using elimPivot_one_add_smul_transpose_mul_self_ge_one d zero_le_one B p

theorem elimPivot_one_add_transpose_mul_self_ne_zero {ι : Type*} [Fintype ι]
    (d : ℕ) (B : Matrix ι (Fin d) ℝ) (p : Fin d) :
    elimPivot d (1 + Bᵀ * B) p ≠ 0 := by
  simpa using elimPivot_one_add_smul_transpose_mul_self_ne_zero d zero_le_one B p

/-- **Exact determinant equality for `1 + Bᵀ * B`**:
`spdDetElim d (1 + Bᵀ * B) = (1 + Bᵀ * B).det`. -/
theorem spdDetElim_one_add_transpose_mul_self {ι : Type*} [Fintype ι]
    (d : ℕ) (B : Matrix ι (Fin d) ℝ) :
    spdDetElim d (1 + Bᵀ * B) = (1 + Bᵀ * B).det := by
  simpa using spdDetElim_one_add_smul_transpose_mul_self d zero_le_one B

/-- Section 3.3 `63/64` trial determinant comparison: testing
`64 * spdDetElim d (1 + c • (A'ᵀ * A')) ≤ 63 * spdDetElim d (1 + c • (Aᵀ * A))`
is equivalent to `(1 + c • (A'ᵀ * A')).det ≤ (63 / 64 : ℝ) * (1 + c • (Aᵀ * A)).det`. -/
theorem spdDetElim_trial_le_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (A' : Matrix ι₁ (Fin d) ℝ) (A : Matrix ι₂ (Fin d) ℝ) :
    64 * spdDetElim d (1 + c • (A'ᵀ * A')) ≤ 63 * spdDetElim d (1 + c • (Aᵀ * A)) ↔
      (1 + c • (A'ᵀ * A')).det ≤ (63 / 64 : ℝ) * (1 + c • (Aᵀ * A)).det := by
  rw [spdDetElim_one_add_smul_transpose_mul_self d hc A',
    spdDetElim_one_add_smul_transpose_mul_self d hc A]
  constructor <;> intro h <;> linarith

/-! ### 5. Explicit branch-free `O(d³)` straight-line arithmetic trace (`DetSLOp`) -/

/-- A single straight-line exact real arithmetic instruction on a growing register file
`regs : List ℝ` (isomorphic to `ArithOp` in the Robertson–Webb computation model, with zero
branching). -/
inductive DetSLOp where
  | const (q : ℚ)
  | add (r₁ r₂ : ℕ)
  | sub (r₁ r₂ : ℕ)
  | mul (r₁ r₂ : ℕ)
  | div (r₁ r₂ : ℕ)
  deriving DecidableEq, Repr

/-- Read register `r` from `regs` (defaulting to `0` if out of range). -/
def slEvalReg (regs : List ℝ) (r : ℕ) : ℝ := regs.getD r 0

/-- An arithmetic operation is valid when its input registers are already written and any division
has a nonzero denominator. -/
def ValidDetSLOp (regs : List ℝ) : DetSLOp → Prop
  | .const _ => True
  | .add r₁ r₂ | .sub r₁ r₂ | .mul r₁ r₂ => r₁ < regs.length ∧ r₂ < regs.length
  | .div r₁ r₂ => r₁ < regs.length ∧ r₂ < regs.length ∧ slEvalReg regs r₂ ≠ 0

/-- Result of executing a single straight-line arithmetic instruction on `regs`. -/
noncomputable def evalDetSLOp (regs : List ℝ) : DetSLOp → ℝ
  | .const q => (q : ℝ)
  | .add r₁ r₂ => slEvalReg regs r₁ + slEvalReg regs r₂
  | .sub r₁ r₂ => slEvalReg regs r₁ - slEvalReg regs r₂
  | .mul r₁ r₂ => slEvalReg regs r₁ * slEvalReg regs r₂
  | .div r₁ r₂ => slEvalReg regs r₁ / slEvalReg regs r₂

/-- Inductive validity of executing a static straight-line sequence of arithmetic operations:
every instruction reads in-range registers and never divides by zero. -/
inductive ValidDetSLProg : List ℝ → List DetSLOp → Prop
  | nil (regs : List ℝ) : ValidDetSLProg regs []
  | cons {regs : List ℝ} {op : DetSLOp} {ops : List DetSLOp} :
      ValidDetSLOp regs op →
      ValidDetSLProg (regs ++ [evalDetSLOp regs op]) ops →
      ValidDetSLProg regs (op :: ops)

/-- Final register file obtained after executing a straight-line arithmetic instruction list. -/
noncomputable def runDetSLProg : List ℝ → List DetSLOp → List ℝ
  | regs, [] => regs
  | regs, op :: ops => runDetSLProg (regs ++ [evalDetSLOp regs op]) ops

lemma slEvalReg_append_of_lt {regs : List ℝ} (t : List ℝ) {r : ℕ} (hr : r < regs.length) :
    slEvalReg (regs ++ t) r = slEvalReg regs r := by
  simp [slEvalReg, List.getD_eq_getElem?_getD, List.getElem?_append_left hr]

@[simp]
lemma slEvalReg_append_last (regs : List ℝ) (x : ℝ) :
    slEvalReg (regs ++ [x]) regs.length = x := by
  simp [slEvalReg, List.getD_eq_getElem?_getD]

lemma isPrefix_runDetSLProg (regs : List ℝ) (ops : List DetSLOp) :
    regs.IsPrefix (runDetSLProg regs ops) := by
  induction ops generalizing regs with
  | nil => exact List.prefix_rfl
  | cons op ops ih =>
    exact (List.prefix_append regs [evalDetSLOp regs op]).trans (ih _)

lemma slEvalReg_of_isPrefix {regs regs' : List ℝ} (h : regs.IsPrefix regs') {r : ℕ}
    (hr : r < regs.length) : slEvalReg regs' r = slEvalReg regs r := by
  obtain ⟨t, rfl⟩ := h
  exact slEvalReg_append_of_lt t hr

lemma runDetSLProg_append (regs : List ℝ) (ops₁ ops₂ : List DetSLOp) :
    runDetSLProg regs (ops₁ ++ ops₂) = runDetSLProg (runDetSLProg regs ops₁) ops₂ := by
  induction ops₁ generalizing regs with
  | nil => rfl
  | cons op ops₁ ih => exact ih (regs ++ [evalDetSLOp regs op])

lemma runDetSLProg_length (regs : List ℝ) (ops : List DetSLOp) :
    (runDetSLProg regs ops).length = regs.length + ops.length := by
  induction ops generalizing regs with
  | nil => simp [runDetSLProg]
  | cons op ops ih =>
    simp only [runDetSLProg, List.length_cons]
    rw [ih]
    simp
    omega

lemma ValidDetSLProg.append {regs : List ℝ} {ops₁ ops₂ : List DetSLOp}
    (h₁ : ValidDetSLProg regs ops₁) (h₂ : ValidDetSLProg (runDetSLProg regs ops₁) ops₂) :
    ValidDetSLProg regs (ops₁ ++ ops₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hop _ ih => exact .cons hop (ih h₂)

/-- Update the first `m` columns of row `r` (`p < r`) given `facReg` holding `cur r p / cur p p`. -/
def slElimCols (d : ℕ) (p : Fin d) (zeroReg facReg : ℕ)
    (pivRowRegs oldRowRegs : Fin d → ℕ) (baseLen : ℕ) :
    ℕ → List DetSLOp × (Fin d → ℕ) × ℕ
  | 0 => ([], oldRowRegs, baseLen)
  | m + 1 =>
    let res := slElimCols d p zeroReg facReg pivRowRegs oldRowRegs baseLen m
    let ops := res.1
    let rowRegs := res.2.1
    let len := res.2.2
    if hm : m < d then
      let cm : Fin d := ⟨m, hm⟩
      if p < cm then
        let opMul := DetSLOp.mul facReg (pivRowRegs cm)
        let opSub := DetSLOp.sub (oldRowRegs cm) len
        (ops ++ [opMul, opSub],
          fun c => if c = cm then len + 1 else rowRegs c,
          len + 2)
      else
        (ops,
          fun c => if c = cm then zeroReg else rowRegs c,
          len)
    else
      (ops, rowRegs, len)

private lemma slElimCols_spec (d : ℕ) (p r : Fin d) (hpr : p < r)
    (cur : Matrix (Fin d) (Fin d) ℝ) (regs : List ℝ)
    (zeroReg facReg : ℕ) (pivRowRegs oldRowRegs : Fin d → ℕ)
    (hzero_lt : zeroReg < regs.length) (hzero_val : slEvalReg regs zeroReg = 0)
    (hfac_lt : facReg < regs.length) (hfac_val : slEvalReg regs facReg = cur r p / cur p p)
    (hpiv_lt : ∀ c, pivRowRegs c < regs.length)
    (hpiv_val : ∀ c, slEvalReg regs (pivRowRegs c) = cur p c)
    (hold_lt : ∀ c, oldRowRegs c < regs.length)
    (hold_val : ∀ c, slEvalReg regs (oldRowRegs c) = cur r c)
    (m : ℕ) :
    let res := slElimCols d p zeroReg facReg pivRowRegs oldRowRegs regs.length m
    ValidDetSLProg regs res.1 ∧
      (runDetSLProg regs res.1).length = res.2.2 ∧
      res.1.length ≤ 2 * m ∧
      (∀ c : Fin d, res.2.1 c < res.2.2) ∧
      (∀ c : Fin d, slEvalReg (runDetSLProg regs res.1) (res.2.1 c) =
        if c.1 < m then elimStep d p cur r c else cur r c) := by
  induction m with
  | zero =>
    dsimp only [slElimCols, runDetSLProg]
    refine ⟨.nil regs, rfl, Nat.zero_le _, hold_lt, ?_⟩
    intro c
    simp [hold_val c]
  | succ m ih =>
    dsimp only [slElimCols] at ih ⊢
    set res := slElimCols d p zeroReg facReg pivRowRegs oldRowRegs regs.length m
    rcases ih with ⟨hvalid, hlen_eq, hops_le, hreg_lt, hreg_val⟩
    set regs₁ := runDetSLProg regs res.1
    have hpref₁ : regs.IsPrefix regs₁ := isPrefix_runDetSLProg regs res.1
    have hbase_le : regs.length ≤ res.2.2 := by
      rw [← hlen_eq]
      exact hpref₁.length_le
    by_cases hm : m < d
    · simp only [hm, ↓reduceDIte]
      set cm : Fin d := ⟨m, hm⟩
      by_cases hpcm : p < cm
      · simp only [hpcm, ↓reduceIte]
        let opMul := DetSLOp.mul facReg (pivRowRegs cm)
        let opSub := DetSLOp.sub (oldRowRegs cm) res.2.2
        have hfac₁_lt : facReg < regs₁.length := lt_of_lt_of_le hfac_lt hpref₁.length_le
        have hpiv₁_lt : pivRowRegs cm < regs₁.length :=
          lt_of_lt_of_le (hpiv_lt cm) hpref₁.length_le
        have hvalid_mul : ValidDetSLOp regs₁ opMul := ⟨hfac₁_lt, hpiv₁_lt⟩
        let vMul := evalDetSLOp regs₁ opMul
        have hvMul : vMul = (cur r p / cur p p) * cur p cm := by
          simp only [vMul, opMul, evalDetSLOp,
            slEvalReg_of_isPrefix hpref₁ hfac_lt,
            slEvalReg_of_isPrefix hpref₁ (hpiv_lt cm), hfac_val, hpiv_val]
        let regs₂ := regs₁ ++ [vMul]
        have hpref₁₂ : regs₁.IsPrefix regs₂ := List.prefix_append _ _
        have hpref₂ : regs.IsPrefix regs₂ := hpref₁.trans hpref₁₂
        have hold₂_lt : oldRowRegs cm < regs₂.length :=
          lt_of_lt_of_le (hold_lt cm) hpref₂.length_le
        have hlen₂_lt : res.2.2 < regs₂.length := by
          simp [regs₂, hlen_eq]
        have hvalid_sub : ValidDetSLOp regs₂ opSub := ⟨hold₂_lt, hlen₂_lt⟩
        let vSub := evalDetSLOp regs₂ opSub
        have hvSub : vSub = cur r cm - (cur r p / cur p p) * cur p cm := by
          have hread_len : slEvalReg regs₂ res.2.2 = vMul := by
            rw [← hlen_eq]
            exact slEvalReg_append_last regs₁ vMul
          simp only [vSub, opSub, evalDetSLOp,
            slEvalReg_of_isPrefix hpref₂ (hold_lt cm), hold_val, hread_len, hvMul]
        let regs₃ := regs₂ ++ [vSub]
        have hrun_eq : runDetSLProg regs (res.1 ++ [opMul, opSub]) = regs₃ := by
          rw [runDetSLProg_append]
          rfl
        have hvalid_all : ValidDetSLProg regs (res.1 ++ [opMul, opSub]) :=
          hvalid.append (.cons hvalid_mul (.cons hvalid_sub (.nil _)))
        have hlen₃ : regs₃.length = res.2.2 + 2 := by
          simp [regs₃, regs₂, hlen_eq]
        refine ⟨hvalid_all, ?_, ?_, ?_, ?_⟩
        · rw [hrun_eq, hlen₃]
        · rw [List.length_append]
          have hpair : ([opMul, opSub] : List DetSLOp).length = 2 := rfl
          rw [hpair]
          omega
        · intro c
          by_cases hc : c = cm
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            exact lt_trans (hreg_lt c) (by omega)
        · intro c
          rw [hrun_eq]
          by_cases hc : c = cm
          · subst hc
            have hlt_m : cm.1 < m + 1 := Nat.lt_succ_self m
            have hread : slEvalReg regs₃ (res.2.2 + 1) = vSub := by
              have hlen₂_eq : regs₂.length = res.2.2 + 1 := by simp [regs₂, hlen_eq]
              rw [← hlen₂_eq]
              exact slEvalReg_append_last regs₂ vSub
            simp only [↓reduceIte, hread, hlt_m, elimStep, Matrix.of_apply, hpr, hpcm, hvSub]
          · have hiff : (c.1 < m + 1) ↔ (c.1 < m) := by
              have hne : c.1 ≠ m := fun h => hc (Fin.ext h)
              omega
            have hpref₁₃ : regs₁.IsPrefix regs₃ := hpref₁₂.trans (List.prefix_append _ _)
            have hrc_lt : res.2.1 c < regs₁.length := by
              rw [hlen_eq]
              exact hreg_lt c
            simp only [hc, ↓reduceIte, hiff, slEvalReg_of_isPrefix hpref₁₃ hrc_lt]
            exact hreg_val c
      · simp only [hpcm, ↓reduceIte]
        refine ⟨hvalid, hlen_eq, by omega, ?_, ?_⟩
        · intro c
          by_cases hc : c = cm
          · simp only [hc, ↓reduceIte]
            exact lt_of_lt_of_le hzero_lt hbase_le
          · simp only [hc, ↓reduceIte]
            exact hreg_lt c
        · intro c
          by_cases hc : c = cm
          · subst hc
            have hlt_m : cm.1 < m + 1 := Nat.lt_succ_self m
            simp only [↓reduceIte, hlt_m, elimStep, Matrix.of_apply, hpr, hpcm]
            exact (slEvalReg_of_isPrefix hpref₁ hzero_lt).trans hzero_val
          · have hiff : (c.1 < m + 1) ↔ (c.1 < m) := by
              have hne : c.1 ≠ m := fun h => hc (Fin.ext h)
              omega
            simp only [hc, ↓reduceIte, hiff]
            exact hreg_val c
    · simp only [hm, ↓reduceDIte]
      refine ⟨hvalid, hlen_eq, by omega, hreg_lt, ?_⟩
      intro c
      have hlt1 : c.1 < m := lt_of_lt_of_le c.2 (Nat.not_lt.mp hm)
      have hlt2 : c.1 < m + 1 := Nat.lt_succ_of_lt hlt1
      simpa [hlt1, hlt2] using hreg_val c

/-- Update the first `m` rows for pivot step `p : Fin d`. -/
def slElimRows (d : ℕ) (p : Fin d) (zeroReg : ℕ)
    (curRegs : Fin d → Fin d → ℕ) (baseLen : ℕ) :
    ℕ → List DetSLOp × (Fin d → Fin d → ℕ) × ℕ
  | 0 => ([], curRegs, baseLen)
  | m + 1 =>
    let res := slElimRows d p zeroReg curRegs baseLen m
    let ops := res.1
    let matRegs := res.2.1
    let len := res.2.2
    if hm : m < d then
      let rm : Fin d := ⟨m, hm⟩
      if p < rm then
        let opDiv := DetSLOp.div (curRegs rm p) (curRegs p p)
        let cRes := slElimCols d p zeroReg len (curRegs p) (curRegs rm) (len + 1) d
        (ops ++ (opDiv :: cRes.1),
          fun r => if r = rm then cRes.2.1 else matRegs r,
          cRes.2.2)
      else
        (ops, matRegs, len)
    else
      (ops, matRegs, len)

private lemma slElimRows_spec (d : ℕ) (p : Fin d)
    (cur : Matrix (Fin d) (Fin d) ℝ) (hpiv_ne : cur p p ≠ 0)
    (regs : List ℝ) (zeroReg : ℕ) (curRegs : Fin d → Fin d → ℕ)
    (hzero_lt : zeroReg < regs.length) (hzero_val : slEvalReg regs zeroReg = 0)
    (hcur_lt : ∀ r c, curRegs r c < regs.length)
    (hcur_val : ∀ r c, slEvalReg regs (curRegs r c) = cur r c)
    (m : ℕ) :
    let res := slElimRows d p zeroReg curRegs regs.length m
    ValidDetSLProg regs res.1 ∧
      (runDetSLProg regs res.1).length = res.2.2 ∧
      res.1.length ≤ m * (2 * d + 1) ∧
      (∀ r c : Fin d, res.2.1 r c < res.2.2) ∧
      (∀ r c : Fin d, slEvalReg (runDetSLProg regs res.1) (res.2.1 r c) =
        if r.1 < m then elimStep d p cur r c else cur r c) := by
  induction m with
  | zero =>
    dsimp only [slElimRows, runDetSLProg]
    refine ⟨.nil regs, rfl, Nat.zero_le _, hcur_lt, ?_⟩
    intro r c
    simp [hcur_val r c]
  | succ m ih =>
    dsimp only [slElimRows] at ih ⊢
    set res := slElimRows d p zeroReg curRegs regs.length m
    rcases ih with ⟨hvalid, hlen_eq, hops_le, hreg_lt, hreg_val⟩
    set regs₁ := runDetSLProg regs res.1
    have hpref₁ : regs.IsPrefix regs₁ := isPrefix_runDetSLProg regs res.1
    by_cases hm : m < d
    · simp only [hm, ↓reduceDIte]
      set rm : Fin d := ⟨m, hm⟩
      by_cases hprm : p < rm
      · simp only [hprm, ↓reduceIte]
        let opDiv := DetSLOp.div (curRegs rm p) (curRegs p p)
        have hnum_lt : curRegs rm p < regs₁.length :=
          lt_of_lt_of_le (hcur_lt rm p) hpref₁.length_le
        have hden_lt : curRegs p p < regs₁.length :=
          lt_of_lt_of_le (hcur_lt p p) hpref₁.length_le
        have hden_val : slEvalReg regs₁ (curRegs p p) = cur p p := by
          rw [slEvalReg_of_isPrefix hpref₁ (hcur_lt p p), hcur_val]
        have hvalid_div : ValidDetSLOp regs₁ opDiv :=
          ⟨hnum_lt, hden_lt, by rw [hden_val]; exact hpiv_ne⟩
        let vDiv := evalDetSLOp regs₁ opDiv
        have hvDiv : vDiv = cur rm p / cur p p := by
          simp only [vDiv, opDiv, evalDetSLOp,
            slEvalReg_of_isPrefix hpref₁ (hcur_lt rm p), hden_val, hcur_val]
        let regs₂ := regs₁ ++ [vDiv]
        have hpref₁₂ : regs₁.IsPrefix regs₂ := List.prefix_append _ _
        have hpref₂ : regs.IsPrefix regs₂ := hpref₁.trans hpref₁₂
        have hlen₂ : regs₂.length = res.2.2 + 1 := by simp [regs₂, hlen_eq]
        have hfac_lt : res.2.2 < regs₂.length := by omega
        have hfac_val : slEvalReg regs₂ res.2.2 = cur rm p / cur p p := by
          rw [← hlen_eq, slEvalReg_append_last, hvDiv]
        have hcols := slElimCols_spec d p rm hprm cur regs₂ zeroReg res.2.2
          (curRegs p) (curRegs rm)
          (lt_of_lt_of_le hzero_lt hpref₂.length_le)
          (by rw [slEvalReg_of_isPrefix hpref₂ hzero_lt, hzero_val])
          hfac_lt hfac_val
          (fun c => lt_of_lt_of_le (hcur_lt p c) hpref₂.length_le)
          (fun c => by rw [slEvalReg_of_isPrefix hpref₂ (hcur_lt p c), hcur_val])
          (fun c => lt_of_lt_of_le (hcur_lt rm c) hpref₂.length_le)
          (fun c => by rw [slEvalReg_of_isPrefix hpref₂ (hcur_lt rm c), hcur_val])
          d
        dsimp only at hcols
        rw [hlen₂] at hcols
        set cRes := slElimCols d p zeroReg res.2.2 (curRegs p) (curRegs rm) (res.2.2 + 1) d
        rcases hcols with ⟨hc_valid, hc_len, hc_ops_le, hc_reg_lt, hc_reg_val⟩
        have hrun_eq : runDetSLProg regs (res.1 ++ (opDiv :: cRes.1)) =
            runDetSLProg regs₂ cRes.1 := by
          rw [runDetSLProg_append]
          rfl
        have hvalid_all : ValidDetSLProg regs (res.1 ++ (opDiv :: cRes.1)) :=
          hvalid.append (.cons hvalid_div hc_valid)
        have hpref₂₃ : regs₂.IsPrefix (runDetSLProg regs₂ cRes.1) :=
          isPrefix_runDetSLProg regs₂ cRes.1
        have hpref₁₃ : regs₁.IsPrefix (runDetSLProg regs₂ cRes.1) := hpref₁₂.trans hpref₂₃
        refine ⟨hvalid_all, ?_, ?_, ?_, ?_⟩
        · rw [hrun_eq]
          exact hc_len
        · rw [List.length_append, List.length_cons]
          calc
            res.1.length + (cRes.1.length + 1)
                ≤ m * (2 * d + 1) + (2 * d + 1) := by omega
            _ = (m + 1) * (2 * d + 1) := by ring
        · intro r c
          by_cases hr : r = rm
          · simp only [hr, ↓reduceIte]
            exact hc_reg_lt c
          · simp only [hr, ↓reduceIte]
            have h1 : res.2.1 r c < regs₁.length := by
              rw [hlen_eq]
              exact hreg_lt r c
            have h2 : regs₁.length ≤ cRes.2.2 := by
              rw [← hc_len]
              exact hpref₁₃.length_le
            exact lt_of_lt_of_le h1 h2
        · intro r c
          rw [hrun_eq]
          by_cases hr : r = rm
          · subst hr
            have hlt_m : rm.1 < m + 1 := Nat.lt_succ_self m
            simp only [↓reduceIte, hlt_m]
            simpa [c.2] using hc_reg_val c
          · have hiff : (r.1 < m + 1) ↔ (r.1 < m) := by
              have hne : r.1 ≠ m := fun h => hr (Fin.ext h)
              omega
            have hrc_lt : res.2.1 r c < regs₁.length := by
              rw [hlen_eq]
              exact hreg_lt r c
            simp only [hr, ↓reduceIte, hiff, slEvalReg_of_isPrefix hpref₁₃ hrc_lt]
            exact hreg_val r c
      · simp only [hprm, ↓reduceIte]
        refine ⟨hvalid, hlen_eq, ?_, hreg_lt, ?_⟩
        · calc
            res.1.length ≤ m * (2 * d + 1) := hops_le
            _ ≤ (m + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
        · intro r c
          by_cases hr : r = rm
          · subst hr
            have hlt_m : rm.1 < m + 1 := Nat.lt_succ_self m
            have hnlt : ¬ rm.1 < m := Nat.lt_irrefl m
            have hval := hreg_val rm c
            simp only [hnlt, ↓reduceIte] at hval
            simp only [hlt_m, ↓reduceIte, elimStep, Matrix.of_apply, hprm]
            exact hval
          · have hiff : (r.1 < m + 1) ↔ (r.1 < m) := by
              have hne : r.1 ≠ m := fun h => hr (Fin.ext h)
              omega
            simpa [hiff] using hreg_val r c
    · simp only [hm, ↓reduceDIte]
      refine ⟨hvalid, hlen_eq, ?_, hreg_lt, ?_⟩
      · calc
          res.1.length ≤ m * (2 * d + 1) := hops_le
          _ ≤ (m + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
      · intro r c
        have hlt1 : r.1 < m := lt_of_lt_of_le r.2 (Nat.not_lt.mp hm)
        have hlt2 : r.1 < m + 1 := Nat.lt_succ_of_lt hlt1
        simpa [hlt1, hlt2] using hreg_val r c

/-- Perform `k` full pivot elimination steps (`p = 0, ..., min k d - 1`) as straight-line ops. -/
def slElimSteps (d : ℕ) (zeroReg : ℕ)
    (initRegs : Fin d → Fin d → ℕ) (baseLen : ℕ) :
    ℕ → List DetSLOp × (Fin d → Fin d → ℕ) × ℕ
  | 0 => ([], initRegs, baseLen)
  | k + 1 =>
    let res := slElimSteps d zeroReg initRegs baseLen k
    let ops := res.1
    let matRegs := res.2.1
    let len := res.2.2
    if hk : k < d then
      let sRes := slElimRows d ⟨k, hk⟩ zeroReg matRegs len d
      (ops ++ sRes.1, sRes.2.1, sRes.2.2)
    else
      (ops, matRegs, len)

private lemma slElimSteps_spec (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hpiv_ne : ∀ p : Fin d, elimPivot d M p ≠ 0)
    (regs : List ℝ) (zeroReg : ℕ) (initRegs : Fin d → Fin d → ℕ)
    (hzero_lt : zeroReg < regs.length) (hzero_val : slEvalReg regs zeroReg = 0)
    (hinit_lt : ∀ r c, initRegs r c < regs.length)
    (hinit_val : ∀ r c, slEvalReg regs (initRegs r c) = M r c)
    (k : ℕ) :
    let res := slElimSteps d zeroReg initRegs regs.length k
    ValidDetSLProg regs res.1 ∧
      (runDetSLProg regs res.1).length = res.2.2 ∧
      res.1.length ≤ k * (d * (2 * d + 1)) ∧
      (∀ r c : Fin d, res.2.1 r c < res.2.2) ∧
      (∀ r c : Fin d,
        slEvalReg (runDetSLProg regs res.1) (res.2.1 r c) = elimSteps d M k r c) := by
  induction k with
  | zero =>
    dsimp only [slElimSteps, runDetSLProg, elimSteps]
    refine ⟨.nil regs, rfl, Nat.zero_le _, hinit_lt, hinit_val⟩
  | succ k ih =>
    dsimp only [slElimSteps] at ih ⊢
    set res := slElimSteps d zeroReg initRegs regs.length k
    rcases ih with ⟨hvalid, hlen_eq, hops_le, hreg_lt, hreg_val⟩
    set regs₁ := runDetSLProg regs res.1
    have hpref₁ : regs.IsPrefix regs₁ := isPrefix_runDetSLProg regs res.1
    by_cases hk : k < d
    · simp only [hk, ↓reduceDIte]
      set pk : Fin d := ⟨k, hk⟩
      have hpk_ne : elimSteps d M k pk pk ≠ 0 := hpiv_ne pk
      have hrows := slElimRows_spec d pk (elimSteps d M k) hpk_ne regs₁ zeroReg res.2.1
        (lt_of_lt_of_le hzero_lt hpref₁.length_le)
        (by rw [slEvalReg_of_isPrefix hpref₁ hzero_lt, hzero_val])
        (fun r c => by rw [hlen_eq]; exact hreg_lt r c)
        hreg_val
        d
      dsimp only at hrows
      rw [hlen_eq] at hrows
      set sRes := slElimRows d pk zeroReg res.2.1 res.2.2 d
      rcases hrows with ⟨hr_valid, hr_len, hr_ops_le, hr_reg_lt, hr_reg_val⟩
      refine ⟨hvalid.append hr_valid, ?_, ?_, hr_reg_lt, ?_⟩
      · rw [runDetSLProg_append]
        exact hr_len
      · rw [List.length_append]
        calc
          res.1.length + sRes.1.length
              ≤ k * (d * (2 * d + 1)) + d * (2 * d + 1) := Nat.add_le_add hops_le hr_ops_le
          _ = (k + 1) * (d * (2 * d + 1)) := by ring
      · intro r c
        rw [runDetSLProg_append, elimSteps_succ_of_lt d M hk]
        simpa [r.2] using hr_reg_val r c
    · simp only [hk, ↓reduceDIte]
      refine ⟨hvalid, hlen_eq, ?_, hreg_lt, ?_⟩
      · calc
          res.1.length ≤ k * (d * (2 * d + 1)) := hops_le
          _ ≤ (k + 1) * (d * (2 * d + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ k)
      · intro r c
        rw [elimSteps_succ_of_ge d M (Nat.not_lt.mp hk)]
        exact hreg_val r c

/-- Multiply the first `m` diagonal entries of `finalRegs` starting from `oneReg` (holding `1`). -/
def slDiagProd (d : ℕ) (oneReg : ℕ) (finalRegs : Fin d → Fin d → ℕ) (baseLen : ℕ) :
    ℕ → List DetSLOp × ℕ × ℕ
  | 0 => ([], oneReg, baseLen)
  | m + 1 =>
    let res := slDiagProd d oneReg finalRegs baseLen m
    let ops := res.1
    let accReg := res.2.1
    let len := res.2.2
    if hm : m < d then
      let pm : Fin d := ⟨m, hm⟩
      (ops ++ [DetSLOp.mul accReg (finalRegs pm pm)], len, len + 1)
    else
      (ops, accReg, len)

private lemma slDiagProd_spec (d : ℕ) (F : Matrix (Fin d) (Fin d) ℝ)
    (regs : List ℝ) (oneReg : ℕ) (finalRegs : Fin d → Fin d → ℕ)
    (hone_lt : oneReg < regs.length) (hone_val : slEvalReg regs oneReg = 1)
    (hfin_lt : ∀ r c, finalRegs r c < regs.length)
    (hfin_val : ∀ r c, slEvalReg regs (finalRegs r c) = F r c)
    (m : ℕ) :
    let res := slDiagProd d oneReg finalRegs regs.length m
    ValidDetSLProg regs res.1 ∧
      (runDetSLProg regs res.1).length = res.2.2 ∧
      res.1.length ≤ m ∧
      res.2.1 < res.2.2 ∧
      slEvalReg (runDetSLProg regs res.1) res.2.1 =
        ∏ p ∈ Finset.univ.filter (fun p : Fin d => p.1 < m), F p p := by
  induction m with
  | zero =>
    dsimp only [slDiagProd, runDetSLProg]
    have hempty : Finset.univ.filter (fun p : Fin d => p.1 < 0) = ∅ := by
      ext p
      simp
    refine ⟨.nil regs, rfl, Nat.zero_le _, hone_lt, ?_⟩
    rw [hempty, Finset.prod_empty]
    exact hone_val
  | succ m ih =>
    dsimp only [slDiagProd] at ih ⊢
    set res := slDiagProd d oneReg finalRegs regs.length m
    rcases ih with ⟨hvalid, hlen_eq, hops_le, hacc_lt, hacc_val⟩
    set regs₁ := runDetSLProg regs res.1
    have hpref₁ : regs.IsPrefix regs₁ := isPrefix_runDetSLProg regs res.1
    by_cases hm : m < d
    · simp only [hm, ↓reduceDIte]
      set pm : Fin d := ⟨m, hm⟩
      have hacc₁_lt : res.2.1 < regs₁.length := by
        rw [hlen_eq]
        exact hacc_lt
      have hdiag₁_lt : finalRegs pm pm < regs₁.length :=
        lt_of_lt_of_le (hfin_lt pm pm) hpref₁.length_le
      let opMul := DetSLOp.mul res.2.1 (finalRegs pm pm)
      have hvalid_mul : ValidDetSLOp regs₁ opMul := ⟨hacc₁_lt, hdiag₁_lt⟩
      let vMul := evalDetSLOp regs₁ opMul
      have hvMul : vMul =
          (∏ p ∈ Finset.univ.filter (fun p : Fin d => p.1 < m), F p p) * F pm pm := by
        simp only [vMul, opMul, evalDetSLOp, hacc_val,
          slEvalReg_of_isPrefix hpref₁ (hfin_lt pm pm), hfin_val]
      have hfilter_eq :
          Finset.univ.filter (fun p : Fin d => p.1 < m + 1) =
            insert pm (Finset.univ.filter (fun p : Fin d => p.1 < m)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change p.1 < m + 1 ↔ p.1 = m ∨ p.1 < m
        omega
      have hpm_notMem : pm ∉ Finset.univ.filter (fun p : Fin d => p.1 < m) := by
        simp [pm]
      refine ⟨hvalid.append (.cons hvalid_mul (.nil _)), ?_, ?_, ?_, ?_⟩
      · rw [runDetSLProg_append]
        change (regs₁ ++ [vMul]).length = res.2.2 + 1
        simp [hlen_eq]
      · rw [List.length_append]
        have hone : ([opMul] : List DetSLOp).length = 1 := rfl
        rw [hone]
        omega
      · omega
      · rw [runDetSLProg_append]
        change slEvalReg (regs₁ ++ [vMul]) res.2.2 = _
        rw [← hlen_eq, slEvalReg_append_last, hvMul, hfilter_eq,
          Finset.prod_insert hpm_notMem, mul_comm]
    · simp only [hm, ↓reduceDIte]
      have hfilter_eq :
          Finset.univ.filter (fun p : Fin d => p.1 < m + 1) =
            Finset.univ.filter (fun p : Fin d => p.1 < m) := by
        ext p
        have hlt1 : p.1 < m := lt_of_lt_of_le p.2 (Nat.not_lt.mp hm)
        have hlt2 : p.1 < m + 1 := Nat.lt_succ_of_lt hlt1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => hlt1, fun _ => hlt2⟩
      refine ⟨hvalid, hlen_eq, by omega, hacc_lt, ?_⟩
      rw [hfilter_eq]
      exact hacc_val

/-- Compile `spdDetElim d M` into a static, branch-free list of straight-line arithmetic operations
(`const`, `sub`, `mul`, `div`) starting at register file length `baseLen`, returning
`(ops, detReg)`. -/
def spdDetSLProg (d : ℕ) (matRegs : Fin d → Fin d → ℕ) (baseLen : ℕ) :
    List DetSLOp × ℕ :=
  let zeroReg := baseLen
  let oneReg := baseLen + 1
  let initOps := [DetSLOp.const 0, DetSLOp.const 1]
  let elimRes := slElimSteps d zeroReg matRegs (baseLen + 2) d
  let prodRes := slDiagProd d oneReg elimRes.2.1 elimRes.2.2 d
  (initOps ++ (elimRes.1 ++ prodRes.1), prodRes.2.1)

/-- **Static `O(d³)` operation bound**: `spdDetSLProg` emits at most `2 d³ + d² + d + 2`
arithmetic operations and zero comparisons/branches. -/
theorem spdDetSLProg_length_le (d : ℕ) (matRegs : Fin d → Fin d → ℕ) (baseLen : ℕ) :
    (spdDetSLProg d matRegs baseLen).1.length ≤ 2 * d ^ 3 + d ^ 2 + d + 2 := by
  -- Prove length bounds directly from structure without requiring register state
  have hCols : ∀ (p : Fin d) (z f : ℕ) (pr or_ : Fin d → ℕ) (bl m : ℕ),
      (slElimCols d p z f pr or_ bl m).1.length ≤ 2 * m := by
    intro p z f pr or_ bl m
    induction m with
    | zero => simp [slElimCols]
    | succ m ih =>
      by_cases hm : m < d
      · by_cases hp : p < ⟨m, hm⟩
        · simp only [slElimCols, hm, hp, ↓reduceDIte, ↓reduceIte, List.length_append]
          simp
          omega
        · simp only [slElimCols, hm, hp, ↓reduceDIte, ↓reduceIte]
          omega
      · simp only [slElimCols, hm, ↓reduceDIte]
        omega
  have hRows : ∀ (p : Fin d) (z : ℕ) (cr : Fin d → Fin d → ℕ) (bl m : ℕ),
      (slElimRows d p z cr bl m).1.length ≤ m * (2 * d + 1) := by
    intro p z cr bl m
    induction m with
    | zero => simp [slElimRows]
    | succ m ih =>
      by_cases hm : m < d
      · by_cases hp : p < ⟨m, hm⟩
        · simp only [slElimRows, hm, hp, ↓reduceDIte, ↓reduceIte,
            List.length_append, List.length_cons]
          have hc := hCols p z (slElimRows d p z cr bl m).2.2 (cr p) (cr ⟨m, hm⟩)
            ((slElimRows d p z cr bl m).2.2 + 1) d
          calc
            (slElimRows d p z cr bl m).1.length +
                ((slElimCols d p z (slElimRows d p z cr bl m).2.2 (cr p) (cr ⟨m, hm⟩)
                  ((slElimRows d p z cr bl m).2.2 + 1) d).1.length + 1)
                ≤ m * (2 * d + 1) + (2 * d + 1) := by omega
            _ = (m + 1) * (2 * d + 1) := by ring
        · simp only [slElimRows, hm, hp, ↓reduceDIte, ↓reduceIte]
          calc
            (slElimRows d p z cr bl m).1.length ≤ m * (2 * d + 1) := ih
            _ ≤ (m + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
      · simp only [slElimRows, hm, ↓reduceDIte]
        calc
          (slElimRows d p z cr bl m).1.length ≤ m * (2 * d + 1) := ih
          _ ≤ (m + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
  have hSteps : ∀ (z : ℕ) (ir : Fin d → Fin d → ℕ) (bl k : ℕ),
      (slElimSteps d z ir bl k).1.length ≤ k * (d * (2 * d + 1)) := by
    intro z ir bl k
    induction k with
    | zero => simp [slElimSteps]
    | succ k ih =>
      by_cases hk : k < d
      · simp only [slElimSteps, hk, ↓reduceDIte, List.length_append]
        have hr := hRows ⟨k, hk⟩ z (slElimSteps d z ir bl k).2.1 (slElimSteps d z ir bl k).2.2 d
        calc
          (slElimSteps d z ir bl k).1.length +
              (slElimRows d ⟨k, hk⟩ z (slElimSteps d z ir bl k).2.1
                (slElimSteps d z ir bl k).2.2 d).1.length
              ≤ k * (d * (2 * d + 1)) + d * (2 * d + 1) := Nat.add_le_add ih hr
          _ = (k + 1) * (d * (2 * d + 1)) := by ring
      · simp only [slElimSteps, hk, ↓reduceDIte]
        calc
          (slElimSteps d z ir bl k).1.length ≤ k * (d * (2 * d + 1)) := ih
          _ ≤ (k + 1) * (d * (2 * d + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hProd : ∀ (o : ℕ) (fr : Fin d → Fin d → ℕ) (bl m : ℕ),
      (slDiagProd d o fr bl m).1.length ≤ m := by
    intro o fr bl m
    induction m with
    | zero => simp [slDiagProd]
    | succ m ih =>
      by_cases hm : m < d
      · simp only [slDiagProd, hm, ↓reduceDIte, List.length_append]
        simp
        omega
      · simp only [slDiagProd, hm, ↓reduceDIte]
        omega
  simp only [spdDetSLProg, List.length_append]
  have hs := hSteps baseLen matRegs (baseLen + 2) d
  have hp := hProd (baseLen + 1) (slElimSteps d baseLen matRegs (baseLen + 2) d).2.1
    (slElimSteps d baseLen matRegs (baseLen + 2) d).2.2 d
  have hpoly : d * (d * (2 * d + 1)) + d + 2 = 2 * d ^ 3 + d ^ 2 + d + 2 := by ring
  have hinit : ([DetSLOp.const 0, DetSLOp.const 1] : List DetSLOp).length = 2 := rfl
  rw [hinit]
  omega

/-- **Complete straight-line execution soundness & zero-division safety**:
Given any symmetric matrix `M : Matrix (Fin d) (Fin d) ℝ` satisfying
`∀ x, ∑ i, (x i)² ≤ ∑ i, ∑ j, x i * M i j * x j` whose entries are stored in `regs` at indices
`matRegs i j < regs.length`, executing `(ops, detReg) := spdDetSLProg d matRegs regs.length`
performs only valid register accesses, never divides by zero, and writes `M.det` into `detReg`. -/
theorem spdDetSLProg_valid_and_eval (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j)
    (regs : List ℝ) (matRegs : Fin d → Fin d → ℕ)
    (hmat_lt : ∀ i j, matRegs i j < regs.length)
    (hmat_val : ∀ i j, slEvalReg regs (matRegs i j) = M i j) :
    let prog := spdDetSLProg d matRegs regs.length
    ValidDetSLProg regs prog.1 ∧
      prog.2 < (runDetSLProg regs prog.1).length ∧
      slEvalReg (runDetSLProg regs prog.1) prog.2 = M.det := by
  let zeroReg := regs.length
  let oneReg := regs.length + 1
  let initOps := [DetSLOp.const 0, DetSLOp.const 1]
  let regs₀ := runDetSLProg regs initOps
  have hregs₀_eq : regs₀ = (regs ++ [(0 : ℝ)]) ++ [(1 : ℝ)] := by
    simp [regs₀, initOps, runDetSLProg, evalDetSLOp]
  have hvalid_init : ValidDetSLProg regs initOps :=
    .cons trivial (.cons trivial (.nil _))
  have hregs₀_len : regs₀.length = regs.length + 2 := by
    simp [hregs₀_eq]
  have hpref₀ : regs.IsPrefix regs₀ := isPrefix_runDetSLProg regs initOps
  have hzero_lt : zeroReg < regs₀.length := by omega
  have hone_lt : oneReg < regs₀.length := by omega
  have hzero_val : slEvalReg regs₀ zeroReg = 0 := by
    rw [hregs₀_eq]
    have hlt1 : zeroReg < (regs ++ [(0 : ℝ)]).length := by simp [zeroReg]
    rw [slEvalReg_append_of_lt [(1 : ℝ)] hlt1]
    exact slEvalReg_append_last regs 0
  have hone_val : slEvalReg regs₀ oneReg = 1 := by
    rw [hregs₀_eq]
    have hlen1 : (regs ++ [(0 : ℝ)]).length = oneReg := by simp [oneReg]
    rw [← hlen1]
    exact slEvalReg_append_last (regs ++ [(0 : ℝ)]) 1
  have helim := slElimSteps_spec d M (elimPivot_ne_zero d M hSymm hQuad)
    regs₀ zeroReg matRegs hzero_lt hzero_val
    (fun r c => lt_of_lt_of_le (hmat_lt r c) hpref₀.length_le)
    (fun r c => by rw [slEvalReg_of_isPrefix hpref₀ (hmat_lt r c), hmat_val])
    d
  dsimp only at helim
  rw [hregs₀_len] at helim
  rcases helim with ⟨he_valid, he_len, _, he_reg_lt, he_reg_val⟩
  let elimRes := slElimSteps d zeroReg matRegs (regs.length + 2) d
  let regs₁ := runDetSLProg regs₀ elimRes.1
  have hpref₀₁ : regs₀.IsPrefix regs₁ := isPrefix_runDetSLProg regs₀ elimRes.1
  have hprod := slDiagProd_spec d (elimFinal d M) regs₁ oneReg elimRes.2.1
    (lt_of_lt_of_le hone_lt hpref₀₁.length_le)
    (by rw [slEvalReg_of_isPrefix hpref₀₁ hone_lt, hone_val])
    (fun r c => by rw [he_len]; exact he_reg_lt r c)
    he_reg_val
    d
  dsimp only at hprod
  rw [he_len] at hprod
  rcases hprod with ⟨hp_valid, hp_len, _, hp_acc_lt, hp_acc_val⟩
  let prodRes := slDiagProd d oneReg elimRes.2.1 elimRes.2.2 d
  have hall_valid : ValidDetSLProg regs (initOps ++ (elimRes.1 ++ prodRes.1)) :=
    hvalid_init.append (he_valid.append hp_valid)
  have hrun_all :
      runDetSLProg regs (initOps ++ (elimRes.1 ++ prodRes.1)) =
        runDetSLProg regs₁ prodRes.1 := by
    rw [runDetSLProg_append, runDetSLProg_append]
  have hfilter_univ :
      Finset.univ.filter (fun p : Fin d => p.1 < d) = Finset.univ := by
    ext p
    simp
  refine ⟨hall_valid, ?_, ?_⟩
  · change prodRes.2.1 < (runDetSLProg regs (initOps ++ (elimRes.1 ++ prodRes.1))).length
    rw [hrun_all, hp_len]
    exact hp_acc_lt
  · change slEvalReg (runDetSLProg regs (initOps ++ (elimRes.1 ++ prodRes.1))) prodRes.2.1 = M.det
    rw [hrun_all, hp_acc_val, hfilter_univ]
    change spdDetElim d M = M.det
    exact spdDetElim_eq_det d M hSymm hQuad

end LeanAlmostCubic.Section3
