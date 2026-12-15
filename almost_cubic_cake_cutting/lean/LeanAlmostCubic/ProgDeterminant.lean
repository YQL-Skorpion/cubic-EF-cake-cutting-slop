import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section3.DeterminantAlgo
import LeanAlmostCubic.Section3.ElementaryAndZ

/-!
# `ProgM` Lifting of Division-Safe Determinant Elimination and Section 3.3 Trial Tests

This module lifts the branch-free, division-safe `O(d³)` Gaussian elimination algorithm of
`LeanAlmostCubic.Section3.DeterminantAlgo` into the Robertson–Webb computation monad `ProgM n` of
`LeanAlmostCubic.ProgM`, and implements the Section 3.3 `63/64` trial determinant test on
`Z(G) = det(I + L_* A_Gᵀ A_G)` from `LeanAlmostCubic.Section3.ElementaryAndZ`:

* `spdDetM d matReg : ProgM n Reg` — computes `M.det` in `0` queries and at most
  `2 * d ^ 3 + d ^ 2 + d + 2` arithmetic operations without ever dividing by zero whenever
  `M i j = evalReg regs (matReg i j)` is symmetric and satisfies `∀ x, ∑ i, (x i)² ≤ xᵀ M x`
  (`spdDetM_spec`, `spdDetM_spec_of_matrix`).
* `coordEquivFin k : Section3.Coord k ≃ Fin (3 * k)` — explicit computable bijection reindexing
  `Section3.Z_mat n t H` to a `(3 * k) × (3 * k)` matrix preserving its determinant and `I + c Aᵀ A`
  Gram structure.
* `checkTrialSucceedsM k t G marks : ProgM n Bool` — tests whether deleting `marks` from `G`
  leaves at most `63/64` of `Z(G)` in `0` queries and at most `C_det * (k + 1) ^ 3` (`C_det = 108`)
  exact arithmetic operations and one comparison (`checkTrialSucceedsM_spec`).
-/

namespace LeanAlmostCubic

open Matrix BigOperators Finset

variable {n : ℕ}

/-! ### 1. Lifting `Section3.DetSLOp` and `Section3.spdDetSLProg` into `ProgM n` -/

/-- Translate a straight-line arithmetic instruction `Section3.DetSLOp` into `ArithOp`. -/
def detSLOpToArithOp : Section3.DetSLOp → ArithOp
  | .const q => .const q
  | .add r₁ r₂ => .add r₁ r₂
  | .sub r₁ r₂ => .sub r₁ r₂
  | .mul r₁ r₂ => .mul r₁ r₂
  | .div r₁ r₂ => .div r₁ r₂

lemma validArithOp_detSLOpToArithOp (regs : List ℝ) (op : Section3.DetSLOp) :
    ValidArithOp regs (detSLOpToArithOp op) ↔ Section3.ValidDetSLOp regs op := by
  cases op <;> rfl

lemma evalArithOp_detSLOpToArithOp (regs : List ℝ) (op : Section3.DetSLOp) :
    evalArithOp regs (detSLOpToArithOp op) = Section3.evalDetSLOp regs op := by
  cases op <;> rfl

/-- Read the current register file length `s` in `ProgM n` at zero query and operation cost. -/
def getRegCount : ProgM n ℕ := ⟨fun s k => k s s⟩

theorem getRegCount_spec {V : Fin n → CakeValuation} {regs : List ℝ} :
    ProgSpec (getRegCount : ProgM n ℕ) V regs 0 0 fun s regs' =>
      regs' = regs ∧ s = regs.length := by
  intro k qRem opRem hk
  rw [Nat.zero_add, Nat.zero_add]
  exact hk regs.length regs (List.prefix_refl regs) ⟨rfl, rfl⟩

/-- Execute a static list of straight-line arithmetic instructions in `ProgM n`. -/
def execDetSLOps : List Section3.DetSLOp → ProgM n PUnit
  | [] => pure ⟨⟩
  | op :: ops => do
    let _ ← emitArith (detSLOpToArithOp op)
    execDetSLOps ops

theorem execDetSLOps_spec {V : Fin n → CakeValuation} {regs : List ℝ}
    {ops : List Section3.DetSLOp} (hv : Section3.ValidDetSLProg regs ops) :
    ProgSpec (execDetSLOps (n := n) ops) V regs 0 ops.length fun _ regs' =>
      regs' = Section3.runDetSLProg regs ops := by
  induction ops generalizing regs with
  | nil =>
    exact ProgSpec.pure rfl
  | cons op ops ih =>
    cases hv with
    | cons hop hrest =>
      have hop' : ValidArithOp regs (detSLOpToArithOp op) :=
        (validArithOp_detSLOpToArithOp regs op).mpr hop
      have hstep : ProgSpec (emitArith (detSLOpToArithOp op)) V regs 0 1 fun _ regs₁ =>
          regs₁ = regs ++ [Section3.evalDetSLOp regs op] :=
        emitArith_wp hop' (by rw [evalArithOp_detSLOpToArithOp])
      refine ProgSpec.bind_le hstep (fun _ regs₁ _ hregs₁ => ?_)
        (q₂ := 0) (op₂ := ops.length) le_rfl (by simp; omega)
      subst hregs₁
      exact ih hrest

/-- Compute the exact determinant of a `d × d` matrix stored at registers `matReg i j` using
branch-free, division-safe `O(d³)` Gaussian elimination (`Section3.spdDetSLProg`). -/
def spdDetM (d : ℕ) (matReg : Fin d → Fin d → Reg) : ProgM n Reg := do
  let s ← getRegCount
  let prog := Section3.spdDetSLProg d matReg s
  execDetSLOps prog.1
  return prog.2

/-- Hoare specification of `spdDetM` against an explicit matrix `M : Matrix (Fin d) (Fin d) ℝ`
satisfying `Mᵀ = M` and `∀ x, ∑ i, (x i)² ≤ xᵀ M x`. Uses `0` queries and at most
`2 * d ^ 3 + d ^ 2 + d + 2` arithmetic operations, never dividing by zero. -/
theorem spdDetM_spec_of_matrix {V : Fin n → CakeValuation} {regs : List ℝ}
    (d : ℕ) (matReg : Fin d → Fin d → Reg) (M : Matrix (Fin d) (Fin d) ℝ)
    (hmat_lt : ∀ i j : Fin d, matReg i j < regs.length)
    (hmat_val : ∀ i j : Fin d, evalReg regs (matReg i j) = M i j)
    (hSymm : Mᵀ = M)
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j) :
    ProgSpec (spdDetM (n := n) d matReg) V regs 0 (2 * d ^ 3 + d ^ 2 + d + 2)
      fun outReg regs' =>
        outReg < regs'.length ∧ evalReg regs' outReg = M.det := by
  have hsl := Section3.spdDetSLProg_valid_and_eval d M hSymm hQuad regs matReg hmat_lt hmat_val
  dsimp only at hsl
  rcases hsl with ⟨hvalid, hout_lt, hout_val⟩
  have hlen := Section3.spdDetSLProg_length_le d matReg regs.length
  unfold spdDetM
  refine ProgSpec.bind_le getRegCount_spec (fun s regs₁ _ ⟨hregs₁, hs⟩ => ?_)
    (q₂ := 0) (op₂ := 2 * d ^ 3 + d ^ 2 + d + 2) le_rfl (by omega)
  subst hregs₁
  subst hs
  refine ProgSpec.bind_le (execDetSLOps_spec hvalid) (fun _ regs₂ _ hregs₂ => ?_)
    (q₂ := 0) (op₂ := 0) le_rfl (by omega)
  subst hregs₂
  exact ProgSpec.pure ⟨hout_lt, hout_val⟩

/-- Hoare specification of `spdDetM` directly in terms of the register matrix
`M i j := evalReg regs (matReg i j)`: whenever `Mᵀ = M` and `∀ x, ∑ i, (x i)² ≤ xᵀ M x`,
`spdDetM d matReg` uses `0` queries and at most `2 * d ^ 3 + d ^ 2 + d + 2` operations, never
divides by zero, and returns `outReg < regs'.length` with `evalReg regs' outReg = M.det`. -/
theorem spdDetM_spec {V : Fin n → CakeValuation} {regs : List ℝ}
    (d : ℕ) (matReg : Fin d → Fin d → Reg)
    (hmat_lt : ∀ i j : Fin d, matReg i j < regs.length)
    (hSymm : (Matrix.of fun i j : Fin d => evalReg regs (matReg i j))ᵀ =
      Matrix.of fun i j : Fin d => evalReg regs (matReg i j))
    (hQuad : ∀ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, x i * evalReg regs (matReg i j) * x j) :
    ProgSpec (spdDetM (n := n) d matReg) V regs 0 (2 * d ^ 3 + d ^ 2 + d + 2)
      fun outReg regs' =>
        outReg < regs'.length ∧
          evalReg regs' outReg =
            (Matrix.of fun i j : Fin d => evalReg regs (matReg i j)).det :=
  spdDetM_spec_of_matrix d matReg (Matrix.of fun i j => evalReg regs (matReg i j))
    hmat_lt (fun _ _ => rfl) hSymm hQuad

/-! ### 2. Computable Reindexing `Coord k ≃ Fin (3 * k)` of `Section3.Z_mat` -/

/-- Explicit computable equivalence `Section3.Coord k = Fin k ⊕ Fin k ⊕ Fin k ≃ Fin (3 * k)`. -/
def coordEquivFin (k : ℕ) : Section3.Coord k ≃ Fin (3 * k) where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr (.inl i) => ⟨k + i.1, by omega⟩
    | .inr (.inr ℓ) => ⟨2 * k + ℓ.1, by omega⟩
  invFun idx :=
    if h₁ : idx.1 < k then
      .inl ⟨idx.1, h₁⟩
    else if h₂ : idx.1 < 2 * k then
      .inr (.inl ⟨idx.1 - k, by omega⟩)
    else
      .inr (.inr ⟨idx.1 - 2 * k, by omega⟩)
  left_inv := by
    rintro (i | i | ℓ)
    · simp only [i.2, ↓reduceDIte]
    · have h₁ : ¬ (k + i.1 < k) := by omega
      have h₂ : k + i.1 < 2 * k := by omega
      simp only [h₁, h₂, ↓reduceDIte]
      congr 2
      ext
      dsimp only
      omega
    · have h₁ : ¬ (2 * k + ℓ.1 < k) := by omega
      have h₂ : ¬ (2 * k + ℓ.1 < 2 * k) := by omega
      simp only [h₁, h₂, ↓reduceDIte]
      congr 2
      ext
      dsimp only
      omega
  right_inv := by
    intro idx
    by_cases h₁ : idx.1 < k
    · simp only [h₁, ↓reduceDIte]
    · by_cases h₂ : idx.1 < 2 * k
      · simp only [h₁, h₂, ↓reduceDIte]
        ext
        dsimp only
        omega
      · simp only [h₁, h₂, ↓reduceDIte]
        ext
        dsimp only
        omega

/-- Exact integer entry `(u, v)` of `Section3.Z_mat n t H = I + (1024 n⁴) A_Hᵀ A_H`. -/
def zMatEntryZ {k : ℕ} (n : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k))
    (u v : Section3.Coord k) : ℤ :=
  (if u = v then 1 else 0) +
    (1024 * (n : ℤ) ^ 4) * ∑ e ∈ H, Section3.edgeRowZ t e u * Section3.edgeRowZ t e v

/-- Exact integer entry `(i, j)` of `Section3.Z_mat n t H` reindexed to `Fin (3 * k)`. -/
def zMatFinEntryZ (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k))
    (i j : Fin (3 * k)) : ℤ :=
  zMatEntryZ n t H ((coordEquivFin k).symm i) ((coordEquivFin k).symm j)

/-- `Section3.Z_mat n t H` reindexed along `coordEquivFin k` to `Fin (3 * k) × Fin (3 * k)`. -/
noncomputable def zMatFin (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ :=
  (Section3.Z_mat n t H).reindex (coordEquivFin k) (coordEquivFin k)

/-- Edge-row matrix `A_H` with columns reindexed to `Fin (3 * k)`. -/
noncomputable def rowMatFin (k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    Matrix H (Fin (3 * k)) ℝ :=
  Matrix.of fun e i => Section3.edgeRow t e.1 ((coordEquivFin k).symm i)

lemma zMatFin_apply_eq_intCast (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k))
    (i j : Fin (3 * k)) :
    zMatFin n k t H i j = (zMatFinEntryZ n k t H i j : ℝ) := by
  simp only [zMatFin, Matrix.reindex_apply, Matrix.submatrix_apply, Section3.Z_mat,
    Section3.L_star, Section3.gramCol, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Section3.edgeRow_eq_cast, zMatFinEntryZ, zMatEntryZ]
  split_ifs <;> push_cast <;> rfl

lemma zMatFin_eq_one_add_smul (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    zMatFin n k t H =
      1 + Section3.L_star n • ((rowMatFin k t H)ᵀ * rowMatFin k t H) := by
  ext i j
  simp only [zMatFin, Matrix.reindex_apply, Matrix.submatrix_apply, Section3.Z_mat,
    Section3.gramCol, rowMatFin, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
    Equiv.apply_eq_iff_eq]
  congr 2
  exact (Finset.sum_coe_sort H (fun e =>
    Section3.edgeRow t e ((coordEquivFin k).symm i) *
      Section3.edgeRow t e ((coordEquivFin k).symm j))).symm

lemma zMatFin_transpose (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    (zMatFin n k t H)ᵀ = zMatFin n k t H := by
  rw [zMatFin_eq_one_add_smul]
  exact Section3.one_add_smul_transpose_mul_self_transpose (3 * k) (Section3.L_star n)
    (rowMatFin k t H)

lemma zMatFin_quad_ge_one (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k))
    (x : Fin (3 * k) → ℝ) :
    (∑ i : Fin (3 * k), (x i) ^ 2) ≤
      ∑ i : Fin (3 * k), ∑ j : Fin (3 * k), x i * zMatFin n k t H i j * x j := by
  have h := Section3.one_add_smul_transpose_mul_self_quad_ge_one (3 * k)
    (Section3.L_star_nonneg n) (rowMatFin k t H) x
  rwa [← zMatFin_eq_one_add_smul] at h

lemma zMatFin_det (n k : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    (zMatFin n k t H).det = Section3.Z_val n t H := by
  unfold zMatFin Section3.Z_val
  exact Matrix.det_reindex_self (coordEquivFin k) (Section3.Z_mat n t H)

/-! ### 3. Emitting Constant Integer Matrices and Section 3.3 `63/64` Trial Comparator -/

/-- Emit a row of `d` exact integer values into registers via `emitConst`. -/
def emitIntRowM (d : ℕ) (rowZ : Fin d → ℤ) : ProgM n (Fin d → Reg) :=
  Fin.foldlM d (fun rowReg j => do
    let r ← emitConst (rowZ j : ℚ)
    return fun j' => if j' = j then r else rowReg j') (fun _ => 0)

theorem emitIntRowM_spec {V : Fin n → CakeValuation} {regs : List ℝ}
    (d : ℕ) (rowZ : Fin d → ℤ) :
    ProgSpec (emitIntRowM (n := n) d rowZ) V regs 0 d fun rowReg regs' =>
      ∀ j : Fin d, rowReg j < regs'.length ∧ evalReg regs' (rowReg j) = (rowZ j : ℝ) := by
  unfold emitIntRowM
  refine (ProgSpec.finFoldlM
    (Inv := fun m (rowReg : Fin d → Reg) regsCur =>
      ∀ j : Fin d, j.1 < m →
        rowReg j < regsCur.length ∧ evalReg regsCur (rowReg j) = (rowZ j : ℝ))
    0 1
    (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j rowReg regsCur _ hinv => ?_)).mono
    (by simp) (by simp) (fun rowReg regs' _ hinv j => hinv j j.2)
  refine ProgSpec.bind_le (emitConst_spec (V := V) (regs := regsCur) (rowZ j : ℚ)).prefix
    (fun r regsNext _ ⟨hpNext, hr_lt, hr_val⟩ => ProgSpec.pure ?_)
    (q₂ := 0) (op₂ := 0) le_rfl le_rfl
  intro j' hj'
  by_cases hjj : j' = j
  · subst hjj
    simp only [↓reduceIte]
    exact ⟨hr_lt, by rw [hr_val, Rat.cast_intCast]⟩
  · simp only [hjj, ↓reduceIte]
    have hj'_lt : j'.1 < j.1 := by
      have hne : j'.1 ≠ j.1 := fun h => hjj (Fin.ext h)
      omega
    obtain ⟨hprev_lt, hprev_val⟩ := hinv j' hj'_lt
    exact ⟨lt_length_of_isPrefix hpNext hprev_lt,
      by rw [evalReg_of_isPrefix hpNext hprev_lt, hprev_val]⟩

/-- Emit a `d × d` matrix of exact integer values into registers via `emitConst`. -/
def emitIntMatrixM (d : ℕ) (entryZ : Fin d → Fin d → ℤ) : ProgM n (Fin d → Fin d → Reg) :=
  Fin.foldlM d (fun matReg i => do
    let rowReg ← emitIntRowM d (entryZ i)
    return fun i' => if i' = i then rowReg else matReg i') (fun _ _ => 0)

theorem emitIntMatrixM_spec {V : Fin n → CakeValuation} {regs : List ℝ}
    (d : ℕ) (entryZ : Fin d → Fin d → ℤ) :
    ProgSpec (emitIntMatrixM (n := n) d entryZ) V regs 0 (d * d) fun matReg regs' =>
      ∀ i j : Fin d, matReg i j < regs'.length ∧ evalReg regs' (matReg i j) = (entryZ i j : ℝ) := by
  unfold emitIntMatrixM
  refine (ProgSpec.finFoldlM
    (Inv := fun m (matReg : Fin d → Fin d → Reg) regsCur =>
      ∀ i j : Fin d, i.1 < m →
        matReg i j < regsCur.length ∧ evalReg regsCur (matReg i j) = (entryZ i j : ℝ))
    0 d
    (fun i _ hi => absurd hi (Nat.not_lt_zero _))
    (fun i matReg regsCur _ hinv => ?_)).mono
    (by simp) le_rfl (fun matReg regs' _ hinv i j => hinv i j i.2)
  refine ProgSpec.bind_le (emitIntRowM_spec (V := V) (regs := regsCur) d (entryZ i)).prefix
    (fun rowReg regsNext _ ⟨hpNext, hrow⟩ => ProgSpec.pure ?_)
    (q₂ := 0) (op₂ := 0) le_rfl le_rfl
  intro i' j hi'
  by_cases hii : i' = i
  · subst hii
    simp only [↓reduceIte]
    exact hrow j
  · simp only [hii, ↓reduceIte]
    have hi'_lt : i'.1 < i.1 := by
      have hne : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
      omega
    obtain ⟨hprev_lt, hprev_val⟩ := hinv i' j hi'_lt
    exact ⟨lt_length_of_isPrefix hpNext hprev_lt,
      by rw [evalReg_of_isPrefix hpNext hprev_lt, hprev_val]⟩

/-- Universal constant `C_det = 108` bounding the exact arithmetic operation count
`opCost ≤ C_det * (k + 1) ^ 3` of `checkTrialSucceedsM`. -/
def C_det : ℕ := 108

/-- Section 3.3 `63/64` trial determinant comparator in `ProgM n`:
emits the exact integer entries of `Section3.Z_mat n t G` and `Section3.Z_mat n t (G \ marks)`
(reindexed via `coordEquivFin k : Section3.Coord k ≃ Fin (3 * k)`) via `emitConst`, computes both
determinants via division-safe `spdDetM (3 * k)`, multiplies `64 * detAfter` and `63 * detG`, and
tests `64 * detAfter ≤ 63 * detG` via `emitLe`. -/
def checkTrialSucceedsM (k : ℕ) (t : Fin k → ℕ) (G marks : Finset (Fin k × Fin k)) :
    ProgM n Bool := do
  let matRegG ← emitIntMatrixM (3 * k) (zMatFinEntryZ n k t G)
  let matRegAfter ← emitIntMatrixM (3 * k) (zMatFinEntryZ n k t (G \ marks))
  let detG ← spdDetM (3 * k) matRegG
  let detAfter ← spdDetM (3 * k) matRegAfter
  let c64 ← emitConst 64
  let c63 ← emitConst 63
  let lhs ← emitMul c64 detAfter
  let rhs ← emitMul c63 detG
  emitLe lhs rhs

/-- Complete correctness, zero-division safety, and `O(k³)` operation bound (`qCost = 0`,
`opCost = C_det * (k + 1) ^ 3`) for the Section 3.3 `63/64` trial determinant comparator. -/
theorem checkTrialSucceedsM_spec {V : Fin n → CakeValuation} {regs : List ℝ}
    (k : ℕ) (t : Fin k → ℕ) (G marks : Finset (Fin k × Fin k)) :
    ProgSpec (checkTrialSucceedsM (n := n) k t G marks) V regs 0 (C_det * (k + 1) ^ 3)
      fun b _ =>
        (b = true ↔
          Section3.Z_val n t (G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val n t G) ∧
        (b = false ↔
          (63 / 64 : ℝ) * Section3.Z_val n t G < Section3.Z_val n t (G \ marks)) := by
  let d := 3 * k
  let detCost := 2 * d ^ 3 + d ^ 2 + d + 2
  have hcost_le : d * d + (d * d + (detCost + (detCost + 5))) ≤ C_det * (k + 1) ^ 3 := by
    have hpoly : C_det * (k + 1) ^ 3 = 108 * k ^ 3 + 324 * k ^ 2 + 324 * k + 108 := by
      unfold C_det
      ring
    have hraw : d * d + (d * d + (detCost + (detCost + 5))) =
        108 * k ^ 3 + 36 * k ^ 2 + 6 * k + 9 := by
      dsimp only [detCost, d]
      ring
    omega
  unfold checkTrialSucceedsM
  -- 1. Emit `Z_mat n t G`
  refine ProgSpec.bind_le
    (emitIntMatrixM_spec (V := V) (regs := regs) d (zMatFinEntryZ n k t G))
    (fun matRegG regs₁ _ hmatG => ?_)
    (q₂ := 0) (op₂ := d * d + (detCost + (detCost + 5))) le_rfl hcost_le
  -- 2. Emit `Z_mat n t (G \ marks)`
  refine ProgSpec.bind_le
    (emitIntMatrixM_spec (V := V) (regs := regs₁) d (zMatFinEntryZ n k t (G \ marks))).prefix
    (fun matRegAfter regs₂ _ ⟨hp₁₂, hmatAfter⟩ => ?_)
    (q₂ := 0) (op₂ := detCost + (detCost + 5)) le_rfl le_rfl
  -- 3. Compute `detG ← spdDetM (3 * k) matRegG`
  have hmatG₂_lt : ∀ i j : Fin d, matRegG i j < regs₂.length :=
    fun i j => lt_length_of_isPrefix hp₁₂ (hmatG i j).1
  have hmatG₂_val : ∀ i j : Fin d, evalReg regs₂ (matRegG i j) = zMatFin n k t G i j := by
    intro i j
    rw [evalReg_of_isPrefix hp₁₂ (hmatG i j).1, (hmatG i j).2, zMatFin_apply_eq_intCast]
  refine ProgSpec.bind_le
    (spdDetM_spec_of_matrix (V := V) (regs := regs₂) d matRegG (zMatFin n k t G)
      hmatG₂_lt hmatG₂_val (zMatFin_transpose n k t G) (zMatFin_quad_ge_one n k t G)).prefix
    (fun detG regs₃ _ ⟨hp₂₃, hdetG_lt, hdetG_val⟩ => ?_)
    (q₂ := 0) (op₂ := detCost + 5) le_rfl le_rfl
  -- 4. Compute `detAfter ← spdDetM (3 * k) matRegAfter`
  have hmatAfter₃_lt : ∀ i j : Fin d, matRegAfter i j < regs₃.length :=
    fun i j => lt_length_of_isPrefix hp₂₃ (hmatAfter i j).1
  have hmatAfter₃_val :
      ∀ i j : Fin d, evalReg regs₃ (matRegAfter i j) = zMatFin n k t (G \ marks) i j := by
    intro i j
    rw [evalReg_of_isPrefix hp₂₃ (hmatAfter i j).1, (hmatAfter i j).2, zMatFin_apply_eq_intCast]
  refine ProgSpec.bind_le
    (spdDetM_spec_of_matrix (V := V) (regs := regs₃) d matRegAfter (zMatFin n k t (G \ marks))
      hmatAfter₃_lt hmatAfter₃_val
      (zMatFin_transpose n k t (G \ marks)) (zMatFin_quad_ge_one n k t (G \ marks))).prefix
    (fun detAfter regs₄ _ ⟨hp₃₄, hdetAfter_lt, hdetAfter_val⟩ => ?_)
    (q₂ := 0) (op₂ := 5) le_rfl le_rfl
  -- 5. Emit `64`, `63`, multiply `64 * detAfter` and `63 * detG`, and compare via `emitLe`
  refine ProgSpec.bind_le
    (emitConst_spec (V := V) (regs := regs₄) 64).prefix
    (fun c64 regs₅ _ ⟨hp₄₅, hc64_lt, hc64_val⟩ => ?_)
    (q₂ := 0) (op₂ := 4) le_rfl le_rfl
  refine ProgSpec.bind_le
    (emitConst_spec (V := V) (regs := regs₅) 63).prefix
    (fun c63 regs₆ _ ⟨hp₅₆, hc63_lt, hc63_val⟩ => ?_)
    (q₂ := 0) (op₂ := 3) le_rfl le_rfl
  have hp₄₆ : regs₄.IsPrefix regs₆ := hp₄₅.trans hp₅₆
  have hp₃₆ : regs₃.IsPrefix regs₆ := hp₃₄.trans hp₄₆
  refine ProgSpec.bind_le
    (emitMul_spec (V := V) (regs := regs₆)
      (lt_length_of_isPrefix hp₅₆ hc64_lt)
      (lt_length_of_isPrefix hp₄₆ hdetAfter_lt)).prefix
    (fun lhs regs₇ _ ⟨hp₆₇, hlhs_lt, hlhs_val⟩ => ?_)
    (q₂ := 0) (op₂ := 2) le_rfl le_rfl
  have hp₃₇ : regs₃.IsPrefix regs₇ := hp₃₆.trans hp₆₇
  refine ProgSpec.bind_le
    (emitMul_spec (V := V) (regs := regs₇)
      (lt_length_of_isPrefix hp₆₇ hc63_lt)
      (lt_length_of_isPrefix hp₃₇ hdetG_lt)).prefix
    (fun rhs regs₈ _ ⟨hp₇₈, hrhs_lt, hrhs_val⟩ => ?_)
    (q₂ := 0) (op₂ := 1) le_rfl le_rfl
  refine (emitLe_spec (V := V) (regs := regs₈)
    (lt_length_of_isPrefix hp₇₈ hlhs_lt) hrhs_lt).weaken ?_
  intro b regs₉ _ ⟨_, hb_true, hb_false⟩
  have hlhs_eq : evalReg regs₈ lhs = 64 * Section3.Z_val n t (G \ marks) := by
    rw [evalReg_of_isPrefix hp₇₈ hlhs_lt, hlhs_val,
      evalReg_of_isPrefix hp₅₆ hc64_lt, hc64_val,
      evalReg_of_isPrefix hp₄₆ hdetAfter_lt, hdetAfter_val, zMatFin_det]
    norm_num
  have hrhs_eq : evalReg regs₈ rhs = 63 * Section3.Z_val n t G := by
    rw [hrhs_val,
      evalReg_of_isPrefix hp₆₇ hc63_lt, hc63_val,
      evalReg_of_isPrefix hp₃₇ hdetG_lt, hdetG_val, zMatFin_det]
    norm_num
  rw [hlhs_eq, hrhs_eq] at hb_true hb_false
  refine ⟨?_, ?_⟩
  · rw [hb_true]
    constructor <;> intro h <;> linarith
  · rw [hb_false]
    constructor <;> intro h <;> linarith

end LeanAlmostCubic
