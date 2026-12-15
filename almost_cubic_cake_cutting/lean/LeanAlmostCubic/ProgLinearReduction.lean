import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section2.LinearReduction
import LeanAlmostCubic.Section2.BisectionAndSignFlip

/-!
# The linear reduction and the statistic `Q` as register programs

This file transcribes the exact-real-arithmetic algorithms of `Section2/LinearReduction.lean`
and the sign-flip loop of `Section2/BisectionAndSignFlip.lean` into the program monad `ProgM n`.
For each program, a `ProgSpec` shows that it computes the result of its model, with no query and
an explicit polynomial number of operations.

* **Gaussian elimination** (`gaussKernelM`). It follows `Section2.gaussKernel` step by step, and
  every pivot `x` passes the test `x ≠ 0` (`emitNeZero`) before we divide by it. The output holds
  `Section2.gaussKernel M`. So it is either `none`, and then the kernel is trivial and `V ≤ R`,
  or a vector of registers that holds a nonzero kernel vector (`gaussKernelM_spec`). It uses at
  most `gaussOps R V = 3 (R + 1) (V + 1) V` operations.
* **One round of the attempt** (`greedyPairM`, `reduceFractionsM`, `attemptRoundM`). These follow
  `Section2.greedyPair`, `Section2.reduceFractions` and `Section2.attemptRound`. The returned
  pairs and fractions are those of `Section2.attemptRound` (`attemptRoundM_spec`), so the
  guarantees of `Section2.attemptRound_success` and `Section2.attemptRound_overrun` carry over
  (`attemptRoundM_correct`). A round uses at most `20 (m + k + 1)^4 (C_col + 1)^4` operations
  (`attemptOps_le`).
* **The statistic `Q`** (`computeStepQM`). It follows `Section2.signFlipLoop` and
  `Section2.stepQ` on the designated pairs. The output holds `Section2.stepQ`, so `|Q| ≤ 1` and
  every designated pair has scores at least `xi / (2 m u)` apart (`computeStepQM_spec`), within
  `20 (m + 1)^2 (u + 1)^3` operations (`stepQOps_le`).

## Conventions

* `RegIs regs r x` says that register `r` is written and holds `x`, and `VecIs` and `MatIs` say
  this for families of registers. Since every register is written once, these facts survive
  extensions of the register file (`RegIs.mono`).
* The programs decide only through comparisons, and they keep the outcomes as Booleans. The
  discrete parts of the models (the free cells, the rows and unknowns of the linear system, and
  the greedy loop) are then computed from these Booleans (`freeCellsB`, `eqRowsB`, `posVarsB`,
  `greedyPairLoopB`), and they agree with the models (`freeCellsB_eq`, `eqRowsB_eq`,
  `posVarsB_eq`, `greedyPairLoopB_eq`).
* The size of the linear system depends on the fractions. To avoid casts between `Fin` types, we
  state a round for arbitrary lists `rows` and `vars` of rows and unknowns
  (`reduceRoundTailM_spec`), and substitute `rows = Section2.eqRows f P_pres` and
  `vars = Section2.posVars f` inside the proof.
-/

namespace LeanAlmostCubic

open Finset

variable {n : ℕ}

/-! ## Registers that hold given values -/

/-- Register `r` is written and holds `x`. -/
def RegIs (regs : List ℝ) (r : Reg) (x : ℝ) : Prop :=
  r < regs.length ∧ evalReg regs r = x

theorem RegIs.mono {regs regs' : List ℝ} {r : Reg} {x : ℝ} (h : regs <+: regs')
    (hr : RegIs regs r x) : RegIs regs' r x :=
  ⟨lt_length_of_isPrefix h hr.1, by rw [evalReg_of_isPrefix h hr.1, hr.2]⟩

/-- Every register of the family `vR` holds the corresponding entry of `v`. -/
def VecIs {ι : Type} (regs : List ℝ) (vR : ι → Reg) (v : ι → ℝ) : Prop :=
  ∀ j, RegIs regs (vR j) (v j)

theorem VecIs.mono {ι : Type} {regs regs' : List ℝ} {vR : ι → Reg} {v : ι → ℝ}
    (h : regs <+: regs') (hv : VecIs regs vR v) : VecIs regs' vR v :=
  fun j => (hv j).mono h

/-- Every register of the matrix `MR` holds the corresponding entry of `M`. -/
def MatIs {ι κ : Type} (regs : List ℝ) (MR : ι → κ → Reg) (M : ι → κ → ℝ) : Prop :=
  ∀ i j, RegIs regs (MR i j) (M i j)

theorem MatIs.mono {ι κ : Type} {regs regs' : List ℝ} {MR : ι → κ → Reg} {M : ι → κ → ℝ}
    (h : regs <+: regs') (hM : MatIs regs MR M) : MatIs regs' MR M :=
  fun i j => (hM i j).mono h

theorem optionRel_mono {α β : Type} {r₁ r₂ : α → β → Prop} (h : ∀ a b, r₁ a b → r₂ a b) :
    ∀ {o : Option α} {o' : Option β}, Option.Rel r₁ o o' → Option.Rel r₂ o o'
  | _, _, .some hab => .some (h _ _ hab)
  | _, _, .none => .none

theorem optionRel_none_left {α β : Type} {r : α → β → Prop} {o' : Option β}
    (h : Option.Rel r none o') : o' = none := by
  cases h
  rfl

theorem optionRel_some_left {α β : Type} {r : α → β → Prop} {a : α} {o' : Option β}
    (h : Option.Rel r (some a) o') : ∃ b, o' = some b ∧ r a b := by
  cases h
  exact ⟨_, rfl, ‹_›⟩

/-- The values of a matrix of registers. -/
def evalMat {ι κ : Type} (regs : List ℝ) (MR : ι → κ → Reg) : ι → κ → ℝ :=
  fun i j => evalReg regs (MR i j)

theorem eq_decide_of_iff {b : Bool} {P : Prop} {_ : Decidable P} (h : b = true ↔ P) :
    b = decide P :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact h)

/-! ## Primitive instructions on registers that hold given values -/

section RegSpecs

variable {Vp : Fin n → CakeValuation} {regs : List ℝ}

theorem emitConst_regIs (q : ℚ) :
    ProgSpec (emitConst q) Vp regs 0 1 fun r regs' => RegIs regs' r q :=
  emitConst_spec q

theorem emitAdd_regIs {r₁ r₂ : Reg} {x₁ x₂ : ℝ} (h₁ : RegIs regs r₁ x₁)
    (h₂ : RegIs regs r₂ x₂) :
    ProgSpec (emitAdd r₁ r₂) Vp regs 0 1 fun r regs' => RegIs regs' r (x₁ + x₂) :=
  (emitAdd_spec h₁.1 h₂.1).weaken fun _ _ _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩

theorem emitSub_regIs {r₁ r₂ : Reg} {x₁ x₂ : ℝ} (h₁ : RegIs regs r₁ x₁)
    (h₂ : RegIs regs r₂ x₂) :
    ProgSpec (emitSub r₁ r₂) Vp regs 0 1 fun r regs' => RegIs regs' r (x₁ - x₂) :=
  (emitSub_spec h₁.1 h₂.1).weaken fun _ _ _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩

theorem emitMul_regIs {r₁ r₂ : Reg} {x₁ x₂ : ℝ} (h₁ : RegIs regs r₁ x₁)
    (h₂ : RegIs regs r₂ x₂) :
    ProgSpec (emitMul r₁ r₂) Vp regs 0 1 fun r regs' => RegIs regs' r (x₁ * x₂) :=
  (emitMul_spec h₁.1 h₂.1).weaken fun _ _ _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩

theorem emitDiv_regIs {r₁ r₂ : Reg} {x₁ x₂ : ℝ} (h₁ : RegIs regs r₁ x₁)
    (h₂ : RegIs regs r₂ x₂) (hx₂ : x₂ ≠ 0) :
    ProgSpec (emitDiv r₁ r₂) Vp regs 0 1 fun r regs' => RegIs regs' r (x₁ / x₂) :=
  (emitDiv_spec h₁.1 h₂.1 (by rw [h₂.2]; exact hx₂)).weaken fun _ _ _ h =>
    ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩

theorem emitAbs_regIs {r rZero : Reg} {x : ℝ} (h : RegIs regs r x) (hz : RegIs regs rZero 0) :
    ProgSpec (emitAbs r rZero) Vp regs 0 2 fun out regs' => RegIs regs' out |x| :=
  (emitAbs_spec h.1 hz.1 hz.2).weaken fun _ _ _ ho => ⟨ho.1, by rw [ho.2, h.2]⟩

theorem emitLt_regIs {r₁ r₂ : Reg} {x₁ x₂ : ℝ} (h₁ : RegIs regs r₁ x₁)
    (h₂ : RegIs regs r₂ x₂) :
    ProgSpec (emitLt r₁ r₂) Vp regs 0 1 fun b regs' => regs' = regs ∧ b = decide (x₁ < x₂) :=
  (emitLt_spec h₁.1 h₂.1).weaken fun _ _ _ h =>
    ⟨h.1, eq_decide_of_iff (by rw [h.2.1, h₁.2, h₂.2])⟩

theorem emitNeZero_regIs {r rZero : Reg} {x : ℝ} (h : RegIs regs r x)
    (hz : RegIs regs rZero 0) :
    ProgSpec (emitNeZero r rZero) Vp regs 0 2 fun b regs' => regs' = regs ∧ b = decide (x ≠ 0) :=
  (emitNeZero_spec h.1 hz.1 hz.2).weaken fun _ _ _ hb =>
    ⟨hb.1, eq_decide_of_iff (by rw [hb.2, h.2])⟩

end RegSpecs

/-! ## Tabulation and sums -/

/-- Run `f 0, f 1, …, f (L - 1)` in order and collect the results. -/
def ofFnM {β : Type} : (L : ℕ) → (Fin L → ProgM n β) → ProgM n (Fin L → β)
  | 0, _ => pure Fin.elim0
  | L + 1, f => do
    let b ← f 0
    let bs ← ofFnM L fun i => f i.succ
    pure (Fin.cons b bs)

/-- The sum of the registers `rs`, given a register `rZero` that holds `0`. -/
def sumRegsM (rZero : Reg) : (L : ℕ) → (Fin L → Reg) → ProgM n Reg
  | 0, _ => pure rZero
  | L + 1, rs => do
    let s ← sumRegsM rZero L fun i => rs i.succ
    emitAdd (rs 0) s

/-- Compute `L` registers with `f` and add them up. -/
def sumOfM (rZero : Reg) (L : ℕ) (f : Fin L → ProgM n Reg) : ProgM n Reg := do
  let rs ← ofFnM L f
  sumRegsM rZero L rs

section Tabulation

variable {Vp : Fin n → CakeValuation}

/-- If the `i`-th step establishes `P i`, and `P i` survives extensions of the register file,
then the tabulated results all satisfy their `P`. -/
theorem ofFnM_spec {β : Type} {L : ℕ} {f : Fin L → ProgM n β} {regs : List ℝ}
    (P : Fin L → β → List ℝ → Prop) {c : ℕ}
    (hP : ∀ i b regs₁ regs₂, regs₁ <+: regs₂ → P i b regs₁ → P i b regs₂)
    (hf : ∀ i regsCur, regs <+: regsCur → ProgSpec (f i) Vp regsCur 0 c (P i)) :
    ProgSpec (ofFnM L f) Vp regs 0 (L * c) fun g regs' => ∀ i, P i (g i) regs' := by
  induction L generalizing regs with
  | zero => exact ProgSpec.pure_le fun i => i.elim0
  | succ L ih =>
    refine ProgSpec.bind_le (hf 0 regs (List.prefix_refl _)) (fun b regs₁ hp₁ hb => ?_)
      (q₂ := 0) (op₂ := L * c) le_rfl (le_of_eq (by ring))
    refine ProgSpec.bind_le (ih (f := fun i => f i.succ) (fun i => P i.succ)
      (fun i => hP i.succ) (fun i regsCur hp => hf i.succ regsCur (hp₁.trans hp)))
      (fun bs regs₂ hp₂ hbs => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl (by simp)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hP 0 b _ _ hp₂ hb
    · simpa using hbs j

theorem sumRegsM_spec {rZero : Reg} {regs : List ℝ} (hz : RegIs regs rZero 0) :
    ∀ {L : ℕ} {rs : Fin L → Reg} {x : Fin L → ℝ}, VecIs regs rs x →
      ProgSpec (sumRegsM rZero L rs) Vp regs 0 L fun s regs' => RegIs regs' s (∑ i, x i)
  | 0, _, _, _ => ProgSpec.pure_le (by simpa using hz)
  | L + 1, rs, x, hrs => by
    refine ProgSpec.bind_le (sumRegsM_spec hz (L := L) (rs := fun i => rs i.succ)
      (x := fun i => x i.succ) fun i => hrs i.succ) (fun s regs₁ hp₁ hs => ?_)
      (q₂ := 0) (op₂ := 1) le_rfl le_rfl
    refine (emitAdd_regIs ((hrs 0).mono hp₁) hs).weaken fun _ _ _ ho => ?_
    rwa [Fin.sum_univ_succ]

theorem sumOfM_spec {rZero : Reg} {regs : List ℝ} (hz : RegIs regs rZero 0) {L c : ℕ}
    {f : Fin L → ProgM n Reg} {x : Fin L → ℝ}
    (hf : ∀ i regsCur, regs <+: regsCur →
      ProgSpec (f i) Vp regsCur 0 c fun r regs' => RegIs regs' r (x i)) :
    ProgSpec (sumOfM rZero L f) Vp regs 0 (L * c + L) fun s regs' =>
      RegIs regs' s (∑ i, x i) :=
  ProgSpec.bind_le (ofFnM_spec (fun i r regs' => RegIs regs' r (x i))
      (fun _ _ _ _ h hr => hr.mono h) hf)
    (fun _ _ hp₁ hrs => sumRegsM_spec (hz.mono hp₁) hrs) le_rfl le_rfl

end Tabulation

/-! ## Gaussian elimination -/

section Gauss

open Section2

/-- `Section2.findPivot`: test `M r 0 ≠ 0` for every row and take the first row that passes. -/
def findPivotM (rZero : Reg) {R V : ℕ} (MR : Fin R → Fin (V + 1) → Reg) :
    ProgM n (Option (Fin R)) := do
  let nz ← ofFnM R fun r => emitNeZero (MR r 0) rZero
  pure ((List.finRange R).find? fun r => nz r)

/-- `Section2.elimMatrix`: the entry `M r j.succ - M r 0 / M p 0 * M p j.succ` for every `r`
and `j`. -/
def elimMatrixM {R V : ℕ} (MR : Fin R → Fin (V + 1) → Reg) (p : Fin R) :
    ProgM n (Fin R → Fin V → Reg) :=
  ofFnM R fun r => ofFnM V fun j => do
    let q ← emitDiv (MR r 0) (MR p 0)
    let t ← emitMul q (MR p j.succ)
    emitSub (MR r j.succ) t

/-- `Section2.gaussKernelAux`, step by step. The register `rZero` holds `0`. It serves the
tests `x ≠ 0` and the zero entries of the returned vectors. -/
def gaussKernelAuxM (rZero : Reg) (R : ℕ) :
    (V : ℕ) → (Fin R → Fin V → Reg) → ProgM n (Option (Fin V → Reg))
  | 0, _ => pure none
  | V + 1, MR => do
    let piv ← findPivotM rZero MR
    match piv with
    | none => do
      let rOne ← emitConst 1
      pure (some (Fin.cons (α := fun _ => Reg) rOne fun _ => rZero))
    | some p => do
      let EM ← elimMatrixM MR p
      let res ← gaussKernelAuxM rZero R V EM
      match res with
      | none => pure none
      | some v' => do
        let s ← sumOfM rZero V fun j => emitMul (MR p j.succ) (v' j)
        let ns ← emitSub rZero s
        let x ← emitDiv ns (MR p 0)
        pure (some (Fin.cons (α := fun _ => Reg) x v'))

/-- `Section2.gaussKernel` on a matrix of registers. -/
def gaussKernelM (rZero : Reg) {R V : ℕ} (MR : Fin R → Fin V → Reg) :
    ProgM n (Option (Fin V → Reg)) :=
  gaussKernelAuxM rZero R V MR

/-- The operations of `gaussKernelM` on an `R × V` matrix. -/
def gaussOps (R V : ℕ) : ℕ :=
  3 * (R + 1) * (V + 1) * V

theorem gaussOps_mono {R R' V V' : ℕ} (hR : R ≤ R') (hV : V ≤ V') :
    gaussOps R V ≤ gaussOps R' V' := by
  unfold gaussOps
  gcongr

theorem gaussOps_succ (R V : ℕ) :
    R * 2 + R * (V * 3) + gaussOps R V + (V * 1 + V) + 1 + 1 ≤ gaussOps R (V + 1) := by
  unfold gaussOps
  ring_nf
  omega

variable {Vp : Fin n → CakeValuation}

theorem findPivotM_spec {rZero : Reg} {R V : ℕ} {MR : Fin R → Fin (V + 1) → Reg}
    {M : Fin R → Fin (V + 1) → ℝ} {regs : List ℝ} (hz : RegIs regs rZero 0)
    (hM : MatIs regs MR M) :
    ProgSpec (findPivotM rZero MR) Vp regs 0 (R * 2) fun o _ => o = findPivot M := by
  refine ProgSpec.bind_le (ofFnM_spec (c := 2) (fun r b _ => b = decide (M r 0 ≠ 0))
      (fun _ _ _ _ _ h => h) fun r regsCur hp => ?_)
    (fun nz _ _ hnz => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl (by simp)
  · exact (emitNeZero_regIs ((hM r 0).mono hp) (hz.mono hp)).weaken fun _ _ _ h => h.2
  · have : nz = fun r => decide (M r 0 ≠ 0) := funext hnz
    subst this
    rfl

theorem elimMatrixM_spec {R V : ℕ} {MR : Fin R → Fin (V + 1) → Reg}
    {M : Fin R → Fin (V + 1) → ℝ} {regs : List ℝ} (hM : MatIs regs MR M) {p : Fin R}
    (hp : M p 0 ≠ 0) :
    ProgSpec (elimMatrixM MR p) Vp regs 0 (R * (V * 3)) fun EM regs' =>
      MatIs regs' EM (elimMatrix M p) := by
  refine ofFnM_spec (c := V * 3)
    (fun r (row : Fin V → Reg) regs' => ∀ j, RegIs regs' (row j) (elimMatrix M p r j))
    (fun _ _ _ _ h hr j => (hr j).mono h) fun r regs₀ hp₀ => ?_
  refine ofFnM_spec (c := 3) (fun j x regs' => RegIs regs' x (elimMatrix M p r j))
    (fun _ _ _ _ h hr => hr.mono h) fun j regs₁ hp₁ => ?_
  have hM₁ := (hM.mono hp₀).mono hp₁
  exact ProgSpec.mono le_rfl le_rfl (fun _ _ _ h => h) <|
    ProgSpec.bind (emitDiv_regIs (hM₁ r 0) (hM₁ p 0) hp) fun q regs₂ hp₂ hq =>
    ProgSpec.bind (emitMul_regIs hq ((hM₁ p j.succ).mono hp₂)) fun t regs₃ hp₃ ht =>
    emitSub_regIs (((hM₁ r j.succ).mono hp₂).mono hp₃) ht

theorem gaussKernelAuxM_spec (rZero : Reg) (R : ℕ) :
    ∀ (V : ℕ) (MR : Fin R → Fin V → Reg) (M : Fin R → Fin V → ℝ) (regs : List ℝ),
      RegIs regs rZero 0 → MatIs regs MR M →
      ProgSpec (gaussKernelAuxM rZero R V MR) Vp regs 0 (gaussOps R V) fun o regs' =>
        Option.Rel (VecIs regs') o (gaussKernelAux R V M)
  | 0, _, _, _, _, _ => ProgSpec.pure_le Option.Rel.none
  | V + 1, MR, M, regs, hz, hM => by
    have hcost := gaussOps_succ R V
    refine ProgSpec.bind_sub (findPivotM_spec hz hM) le_rfl (by omega)
      fun piv regs₁ hp₁ hpiv => ?_
    have hz₁ := hz.mono hp₁
    have hM₁ := hM.mono hp₁
    rcases piv with _ | p
    · have href : gaussKernelAux R (V + 1) M = some (Fin.cons 1 0) := by
        simp only [gaussKernelAux, ← hpiv]
      rw [href]
      refine ProgSpec.bind_sub (emitConst_regIs 1) le_rfl (by omega)
        fun rOne regs₂ hp₂ hOne => ProgSpec.pure_le (Option.Rel.some fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hOne
      · simpa using hz₁.mono hp₂
    · have hp0 : M p 0 ≠ 0 := findPivot_some hpiv.symm
      refine ProgSpec.bind_sub (elimMatrixM_spec hM₁ hp0) le_rfl (by omega)
        fun EM regs₂ hp₂ hEM => ?_
      refine ProgSpec.bind_sub (gaussKernelAuxM_spec rZero R V EM _ regs₂ (hz₁.mono hp₂) hEM)
        le_rfl (by omega) fun res regs₃ hp₃ hres => ?_
      have hM₃ := (hM₁.mono hp₂).mono hp₃
      have hz₃ := (hz₁.mono hp₂).mono hp₃
      rcases hk : gaussKernelAux R V (elimMatrix M p) with _ | v'
      · rw [hk] at hres
        cases hres
        have href : gaussKernelAux R (V + 1) M = none := by
          simp only [gaussKernelAux, ← hpiv, hk]
        rw [href]
        exact ProgSpec.pure_le Option.Rel.none
      · rw [hk] at hres
        rcases hres with ⟨hv'⟩
        rename_i vR'
        have href : gaussKernelAux R (V + 1) M =
            some (Fin.cons (-(∑ j : Fin V, M p j.succ * v' j) / M p 0) v') := by
          simp only [gaussKernelAux, ← hpiv, hk]
        rw [href]
        refine ProgSpec.bind_sub (sumOfM_spec hz₃ (c := 1)
          (x := fun j => M p j.succ * v' j) fun j regsCur hp =>
            emitMul_regIs ((hM₃ p j.succ).mono hp) ((hv' j).mono hp))
          le_rfl (by omega) fun s regs₄ hp₄ hs => ?_
        refine ProgSpec.bind_sub (emitSub_regIs (hz₃.mono hp₄) hs) le_rfl (by omega)
          fun ns regs₅ hp₅ hns => ?_
        refine ProgSpec.bind_sub (emitDiv_regIs hns (((hM₃ p 0).mono hp₄).mono hp₅) hp0)
          le_rfl (by omega) fun x regs₆ hp₆ hx => ProgSpec.pure_le (Option.Rel.some fun j => ?_)
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hx
        · simpa using (((hv' j).mono hp₄).mono hp₅).mono hp₆

/-- **Gaussian elimination on registers.** The output evaluates to `Section2.gaussKernel M`.
So it is either `none`, and then the kernel of `M` is trivial and `V ≤ R`, or a vector of
registers that holds a nonzero kernel vector of `M`. -/
theorem gaussKernelM_spec {rZero : Reg} {R V : ℕ} {MR : Fin R → Fin V → Reg}
    {M : Fin R → Fin V → ℝ} {regs : List ℝ} (hz : RegIs regs rZero 0) (hM : MatIs regs MR M) :
    ProgSpec (gaussKernelM rZero MR) Vp regs 0 (gaussOps R V) fun o regs' =>
      Option.Rel (VecIs regs') o (gaussKernel M) ∧
      ((o = none ∧ (∀ v : Fin V → ℝ, (∀ r, ∑ j, M r j * v j = 0) → v = 0) ∧ V ≤ R) ∨
        (∃ vR, o = some vR ∧ (∀ j, vR j < regs'.length) ∧ (∃ j, evalReg regs' (vR j) ≠ 0) ∧
          ∀ r, ∑ j, M r j * evalReg regs' (vR j) = 0)) := by
  refine (gaussKernelAuxM_spec rZero R V MR M regs hz hM).weaken fun o regs' _ hrel => ⟨hrel, ?_⟩
  rcases hg : gaussKernel M with _ | v
  · have hg' : gaussKernelAux R V M = none := hg
    rw [hg'] at hrel
    cases hrel
    exact Or.inl ⟨rfl, gaussKernel_none hg, gaussKernel_none_le hg⟩
  · have hg' : gaussKernelAux R V M = some v := hg
    rw [hg'] at hrel
    rcases hrel with ⟨hv⟩
    rename_i vR
    have heq : (fun j => evalReg regs' (vR j)) = v := funext fun j => (hv j).2
    obtain ⟨⟨j, hj⟩, hker⟩ := gaussKernel_some hg
    refine Or.inr ⟨vR, rfl, fun j => (hv j).1, ⟨j, by rw [(hv j).2]; exact hj⟩, fun r => ?_⟩
    rw [← hker r]
    exact Finset.sum_congr rfl fun j _ => by rw [(hv j).2]

end Gauss

/-! ## The reduction loop -/

section Reduction

open Section2

variable {m C_col k : ℕ}

/-- `Section2.freeCells`, read off the pattern `pos c d = decide (0 < f c d)`. -/
def freeCellsB (pos : Fin m → Fin C_col → Bool) : Finset (Fin m) :=
  univ.filter fun c => 2 ≤ (univ.filter fun d => pos c d = true).card

/-- `Section2.posVars`, read off the positivity pattern. -/
def posVarsB (pos : Fin m → Fin C_col → Bool) : List (Fin m × Fin C_col) :=
  (allVars m C_col).filter fun x => decide (x.1 ∈ freeCellsB pos ∧ pos x.1 x.2 = true)

/-- `Section2.eqRows`, read off the positivity pattern. -/
def eqRowsB (pos : Fin m → Fin C_col → Bool) (P_pres : Finset (Fin k)) :
    List (Fin m ⊕ (Fin k × Fin C_col)) :=
  ((List.finRange m).filter fun c => decide (c ∈ freeCellsB pos)).map Sum.inl ++
    (((List.finRange k).filter fun i => decide (i ∈ P_pres)) ×ˢ List.finRange C_col).map Sum.inr

theorem freeCellsB_eq (f : Fin m → Fin C_col → ℝ) :
    freeCellsB (fun c d => decide (0 < f c d)) = freeCells f := by
  ext c
  simp [freeCellsB, freeCells, IsFreeCell]

theorem posVarsB_eq (f : Fin m → Fin C_col → ℝ) :
    posVarsB (fun c d => decide (0 < f c d)) = posVars f := by
  simp only [posVarsB, posVars, freeCellsB_eq, decide_eq_true_eq]

theorem eqRowsB_eq (f : Fin m → Fin C_col → ℝ) (P_pres : Finset (Fin k)) :
    eqRowsB (fun c d => decide (0 < f c d)) P_pres = eqRows f P_pres := by
  simp only [eqRowsB, eqRows, freeCellsB_eq]

/-- The registers of the coefficients `Section2.eqCoeff`, given registers `rOne` and `rZero`
that hold `1` and `0`. Selecting them takes no operation. -/
def eqCoeffReg (valR : Fin k → Fin m → Reg) (rOne rZero : Reg) :
    Fin m ⊕ (Fin k × Fin C_col) → Fin m × Fin C_col → Reg
  | Sum.inl c', x => if x.1 = c' then rOne else rZero
  | Sum.inr (i, d'), x => if x.2 = d' then valR i x.1 else rZero

/-- The positivity pattern `pos c d = decide (0 < f c d)` of the fractions. -/
def posPatternM (rZero : Reg) (fR : Fin m → Fin C_col → Reg) :
    ProgM n (Fin m → Fin C_col → Bool) :=
  ofFnM m fun c => ofFnM C_col fun d => emitLt rZero (fR c d)

/-- `Section2.scatter`: entry `(c, d)` is `∑ j, if vars[j] = (c, d) then v j else 0`. -/
def scatterM (rZero : Reg) (vars : List (Fin m × Fin C_col)) (vR : Fin vars.length → Reg) :
    ProgM n (Fin m → Fin C_col → Reg) :=
  ofFnM m fun c => ofFnM C_col fun d =>
    sumRegsM rZero vars.length fun j => if vars[j] = (c, d) then vR j else rZero

/-- One step `List.argAux` of `List.argmin`: the new element `b` replaces the current candidate
`c` if its value is strictly smaller. -/
def argminStepM {α : Type} (gR : α → Reg) (acc : Option α) (b : α) : ProgM n (Option α) :=
  match acc with
  | none => pure (some b)
  | some c => do
    let lt ← emitLt (gR b) (gR c)
    pure (if lt then some b else some c)

/-- `List.argmin`, where the register `gR x` holds the value of `x`. -/
def argminM {α : Type} (gR : α → Reg) (l : List α) : ProgM n (Option α) :=
  l.foldlM (argminStepM gR) none

/-- `Section2.elimStep`. We test which entries of `δ` are negative (`Section2.negVars`), compute
their ratios `f c d / -δ c d` (`Section2.elimRatio`), take the least ratio
(`Section2.elimStepSize`), and move every fraction to `f c d + t * δ c d`. -/
def elimStepM (rZero : Reg) (fR δR : Fin m → Fin C_col → Reg) :
    ProgM n (Fin m → Fin C_col → Reg) := do
  let neg ← ofFnM m fun c => ofFnM C_col fun d => emitLt (δR c d) rZero
  let ratio ← ofFnM m fun c => ofFnM C_col fun d =>
    if neg c d then do
      let nd ← emitSub rZero (δR c d)
      emitDiv (fR c d) nd
    else pure rZero
  let best ← argminM (fun x => ratio x.1 x.2) ((allVars m C_col).filter fun x => neg x.1 x.2)
  ofFnM m fun c => ofFnM C_col fun d => do
    let s ← emitMul (best.elim rZero fun x => ratio x.1 x.2) (δR c d)
    emitAdd (fR c d) s

/-- The part of a round of `Section2.reduceLoop` after the system is known: its rows are `rows`
and its unknowns are `vars`. We run Gaussian elimination on `Section2.sysMatrix`, and on a kernel
vector we perform one elimination step. The result is `none` if the columns are independent. -/
def reduceRoundTailM (valR : Fin k → Fin m → Reg) (rZero rOne : Reg)
    (fR : Fin m → Fin C_col → Reg) (rows : List (Fin m ⊕ (Fin k × Fin C_col)))
    (vars : List (Fin m × Fin C_col)) : ProgM n (Option (Fin m → Fin C_col → Reg)) := do
  let res ← gaussKernelM rZero fun (r : Fin rows.length) (j : Fin vars.length) =>
    eqCoeffReg valR rOne rZero rows[r] vars[j]
  match res with
  | none => pure none
  | some vR => do
    let δR ← scatterM rZero vars vR
    let fR' ← elimStepM rZero fR δR
    pure (some fR')

/-- One round of `Section2.reduceLoop`: the free cells and the positive fractions determine the
system, which we then solve. -/
def reduceRoundM (valR : Fin k → Fin m → Reg) (P_pres : Finset (Fin k)) (rZero rOne : Reg)
    (fR : Fin m → Fin C_col → Reg) : ProgM n (Option (Fin m → Fin C_col → Reg)) := do
  let pos ← posPatternM rZero fR
  reduceRoundTailM valR rZero rOne fR (eqRowsB pos P_pres) (posVarsB pos)

/-- `Section2.reduceLoop` with `fuel` rounds. -/
def reduceLoopM (valR : Fin k → Fin m → Reg) (P_pres : Finset (Fin k)) (rZero rOne : Reg) :
    ℕ → (Fin m → Fin C_col → Reg) → ProgM n (Fin m → Fin C_col → Reg)
  | 0, fR => pure fR
  | fuel + 1, fR => do
    let res ← reduceRoundM valR P_pres rZero rOne fR
    match res with
    | none => pure fR
    | some fR' => reduceLoopM valR P_pres rZero rOne fuel fR'

/-- `Section2.reduceFractions`: the reduction loop with `m * C_col` rounds. -/
def reduceFractionsM (valR : Fin k → Fin m → Reg) (P_pres : Finset (Fin k)) (rZero rOne : Reg)
    (fR : Fin m → Fin C_col → Reg) : ProgM n (Fin m → Fin C_col → Reg) :=
  reduceLoopM valR P_pres rZero rOne (m * C_col) fR

/-- One round of `Section2.reduceLoop`: `none` if the columns of the system are independent, and
otherwise the fractions after one elimination step. -/
noncomputable def reduceRound (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    (f : Fin m → Fin C_col → ℝ) : Option (Fin m → Fin C_col → ℝ) :=
  match gaussKernel (sysMatrix val P_pres f) with
  | none => none
  | some v => some (elimStep f (scatter (posVars f) v))

theorem reduceLoop_succ_eq (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k)) (fuel : ℕ)
    (f : Fin m → Fin C_col → ℝ) :
    reduceLoop val P_pres (fuel + 1) f =
      match reduceRound val P_pres f with
      | none => f
      | some f' => reduceLoop val P_pres fuel f' := by
  simp only [reduceLoop, reduceRound]
  rcases gaussKernel (sysMatrix val P_pres f) with _ | v <;> rfl

/-- The operations of one round after the system is known. -/
def roundTailOps (m k C_col : ℕ) : ℕ :=
  gaussOps (m + k * C_col) (m * C_col) + m * (C_col * (m * C_col)) + 6 * (m * C_col)

/-- The operations of one round. -/
def roundOps (m k C_col : ℕ) : ℕ :=
  m * (C_col * 1) + roundTailOps m k C_col

/-- The operations of `reduceFractionsM`. -/
def reduceOps (m k C_col : ℕ) : ℕ :=
  m * C_col * roundOps m k C_col

variable {Vp : Fin n → CakeValuation}

theorem eqCoeffReg_regIs {regs : List ℝ} {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {rOne rZero : Reg} (hval : MatIs regs valR val) (hOne : RegIs regs rOne 1)
    (hz : RegIs regs rZero 0) (ρ : Fin m ⊕ (Fin k × Fin C_col)) (x : Fin m × Fin C_col) :
    RegIs regs (eqCoeffReg valR rOne rZero ρ x) (eqCoeff val ρ x) := by
  rcases ρ with c' | ⟨i, d'⟩
  · simp only [eqCoeffReg, eqCoeff]
    split_ifs
    · exact hOne
    · exact hz
  · simp only [eqCoeffReg, eqCoeff]
    split_ifs
    · exact hval i x.1
    · exact hz

theorem posPatternM_spec {rZero : Reg} {fR : Fin m → Fin C_col → Reg}
    {f : Fin m → Fin C_col → ℝ} {regs : List ℝ} (hz : RegIs regs rZero 0)
    (hf : MatIs regs fR f) :
    ProgSpec (posPatternM rZero fR) Vp regs 0 (m * (C_col * 1)) fun pos _ =>
      pos = fun c d => decide (0 < f c d) := by
  refine (ofFnM_spec (c := C_col * 1)
    (fun c (row : Fin C_col → Bool) _ => ∀ d, row d = decide (0 < f c d))
    (fun _ _ _ _ _ h => h) fun c regs₀ hp₀ => ?_).weaken
    fun pos _ _ h => funext fun c => funext (h c)
  exact ofFnM_spec (c := 1) (fun d b _ => b = decide (0 < f c d)) (fun _ _ _ _ _ h => h)
    fun d regs₁ hp₁ => (emitLt_regIs ((hz.mono hp₀).mono hp₁) (((hf c d).mono hp₀).mono hp₁)).weaken
      fun _ _ _ h => h.2

theorem scatterM_spec {rZero : Reg} {vars : List (Fin m × Fin C_col)}
    {vR : Fin vars.length → Reg} {v : Fin vars.length → ℝ} {regs : List ℝ}
    (hz : RegIs regs rZero 0) (hv : VecIs regs vR v) :
    ProgSpec (scatterM rZero vars vR) Vp regs 0 (m * (C_col * vars.length)) fun δR regs' =>
      MatIs regs' δR (scatter vars v) := by
  refine ofFnM_spec (c := C_col * vars.length)
    (fun c (row : Fin C_col → Reg) regs' => ∀ d, RegIs regs' (row d) (scatter vars v c d))
    (fun _ _ _ _ h hr d => (hr d).mono h) fun c regs₀ hp₀ => ?_
  refine ofFnM_spec (c := vars.length) (fun d r regs' => RegIs regs' r (scatter vars v c d))
    (fun _ _ _ _ h hr => hr.mono h) fun d regs₁ hp₁ => ?_
  have hp := hp₀.trans hp₁
  exact sumRegsM_spec (hz.mono hp) (x := fun j => if vars[j] = (c, d) then v j else 0)
    fun j => by
      dsimp only
      split_ifs
      · exact (hv j).mono hp
      · exact hz.mono hp

theorem argminStepM_spec {α : Type} {gR : α → Reg} {g : α → ℝ} {regs : List ℝ}
    {acc : Option α} {b : α} (hb : RegIs regs (gR b) (g b))
    (hacc : ∀ c ∈ acc, RegIs regs (gR c) (g c)) :
    ProgSpec (argminStepM gR acc b) Vp regs 0 1 fun o regs' =>
      regs' = regs ∧ o = List.argAux (fun b c => g b < g c) acc b := by
  rcases acc with _ | c
  · exact ProgSpec.pure_le ⟨rfl, rfl⟩
  · refine ProgSpec.bind_le (emitLt_regIs hb (hacc c rfl))
      (fun lt regs₁ _ hlt => ProgSpec.pure ⟨hlt.1, ?_⟩) (q₂ := 0) (op₂ := 0) le_rfl le_rfl
    rw [hlt.2]
    simp [List.argAux]

theorem foldlM_argminStepM_spec {α : Type} {gR : α → Reg} {g : α → ℝ} :
    ∀ (l : List α) (acc : Option α) (regs : List ℝ), (∀ x ∈ l, RegIs regs (gR x) (g x)) →
      (∀ c ∈ acc, RegIs regs (gR c) (g c)) →
      ProgSpec (l.foldlM (argminStepM gR) acc) Vp regs 0 l.length fun o regs' =>
        regs' = regs ∧ o = l.foldl (List.argAux fun b c => g b < g c) acc
  | [], _, _, _, _ => ProgSpec.pure_le ⟨rfl, rfl⟩
  | x :: xs, acc, regs, hl, hacc => by
    rw [List.foldlM_cons]
    refine ProgSpec.bind_le (argminStepM_spec (hl x List.mem_cons_self) hacc)
      (fun acc' regs₁ _ h₁ => ?_) (q₂ := 0) (op₂ := xs.length) le_rfl (by simp; omega)
    obtain ⟨hr, rfl⟩ := h₁
    subst hr
    refine (foldlM_argminStepM_spec xs _ regs₁ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      ?_).weaken fun o regs' _ h => ⟨h.1, by rw [h.2, List.foldl_cons]⟩
    intro c hc
    rcases acc with _ | a
    · simp only [List.argAux, Option.mem_def, Option.some.injEq] at hc
      subst hc
      exact hl x List.mem_cons_self
    · simp only [List.argAux] at hc
      split_ifs at hc
      · simp only [Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact hl x List.mem_cons_self
      · simp only [Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact hacc a rfl

theorem argminM_spec {α : Type} {gR : α → Reg} {g : α → ℝ} {l : List α} {regs : List ℝ}
    (hl : ∀ x ∈ l, RegIs regs (gR x) (g x)) :
    ProgSpec (argminM gR l) Vp regs 0 l.length fun o regs' => regs' = regs ∧ o = l.argmin g :=
  foldlM_argminStepM_spec l none regs hl (fun _ h => by simp at h)

theorem elimStepM_spec {rZero : Reg} {fR δR : Fin m → Fin C_col → Reg}
    {f δ : Fin m → Fin C_col → ℝ} {regs : List ℝ} (hz : RegIs regs rZero 0)
    (hf : MatIs regs fR f) (hδ : MatIs regs δR δ) :
    ProgSpec (elimStepM rZero fR δR) Vp regs 0 (6 * (m * C_col)) fun fR' regs' =>
      MatIs regs' fR' (elimStep f δ) := by
  have e1 : m * (C_col * 1) = m * C_col := by ring
  have e2 : m * (C_col * 2) = 2 * (m * C_col) := by ring
  have hlen : (negVars δ).length ≤ m * C_col :=
    (List.length_filter_le _ _).trans (by simp [allVars, List.length_product])
  refine ProgSpec.bind_sub (ofFnM_spec (c := C_col * 1)
      (fun c (row : Fin C_col → Bool) _ => ∀ d, row d = decide (δ c d < 0))
      (fun _ _ _ _ _ h => h) fun c regs₀ hp₀ =>
        ofFnM_spec (c := 1) (fun d b _ => b = decide (δ c d < 0)) (fun _ _ _ _ _ h => h)
          fun d regs₁ hp₁ => (emitLt_regIs (((hδ c d).mono hp₀).mono hp₁)
            ((hz.mono hp₀).mono hp₁)).weaken fun _ _ _ h => h.2)
    le_rfl (by omega) fun neg regs₁ hp₁ hneg => ?_
  have hneg' : neg = fun c d => decide (δ c d < 0) := funext fun c => funext (hneg c)
  subst hneg'
  refine ProgSpec.bind_sub (ofFnM_spec (c := C_col * 2)
      (fun c (row : Fin C_col → Reg) regs' =>
        ∀ d, δ c d < 0 → RegIs regs' (row d) (elimRatio f δ (c, d)))
      (fun _ _ _ _ h hr d hd => (hr d hd).mono h) fun c regs₂ hp₂ =>
        ofFnM_spec (c := 2) (fun d r regs' => δ c d < 0 → RegIs regs' r (elimRatio f δ (c, d)))
          (fun _ _ _ _ h hr hd => (hr hd).mono h) fun d regs₃ hp₃ => ?_)
    le_rfl (by omega) fun ratio regs₄ hp₄ hratio => ?_
  · have hp := hp₁.trans (hp₂.trans hp₃)
    refine ProgSpec.ite' (fun hd => ?_)
      (fun hd => ProgSpec.pure_le fun hd' => absurd (by simpa using hd') hd)
    have hd' : δ c d < 0 := by simpa using hd
    have e : elimRatio f δ (c, d) = f c d / (0 - δ c d) := by simp [elimRatio]
    rw [e]
    exact ProgSpec.mono le_rfl le_rfl (fun _ _ _ h _ => h) <|
      ProgSpec.bind (emitSub_regIs (hz.mono hp) ((hδ c d).mono hp)) fun nd regs₅ hp₅ hnd =>
      emitDiv_regIs (((hf c d).mono hp).mono hp₅) hnd (by linarith)
  · have hp := hp₁.trans hp₄
    have hmemN : ∀ x ∈ negVars δ, δ x.1 x.2 < 0 := fun x hx => by
      simpa using (List.mem_filter.1 hx).2
    refine ProgSpec.bind_sub ((argminM_spec (g := elimRatio f δ) (l := negVars δ)
        fun x hx => hratio x.1 x.2 (hmemN x hx)).mono le_rfl hlen fun _ _ _ h => h)
      le_rfl (by omega) fun best regs₅ _ hbest => ?_
    obtain ⟨rfl, hbest⟩ := hbest
    have ht : RegIs regs₅ (best.elim rZero fun x => ratio x.1 x.2) (elimStepSize f δ) := by
      rw [hbest]
      unfold elimStepSize
      rcases hx : (negVars δ).argmin (elimRatio f δ) with _ | x
      · exact hz.mono hp
      · exact hratio x.1 x.2 (hmemN x (List.argmin_mem hx))
    refine (ofFnM_spec (c := C_col * 2)
      (fun c (row : Fin C_col → Reg) regs' => ∀ d, RegIs regs' (row d) (elimStep f δ c d))
      (fun _ _ _ _ h hr d => (hr d).mono h) fun c regs₆ hp₆ =>
        ofFnM_spec (c := 2) (fun d r regs' => RegIs regs' r (elimStep f δ c d))
          (fun _ _ _ _ h hr => hr.mono h) fun d regs₇ hp₇ => ?_).mono le_rfl (by omega)
      fun _ _ _ h => h
    have hp' := hp₆.trans hp₇
    exact ProgSpec.mono le_rfl le_rfl (fun _ _ _ h => h) <|
      ProgSpec.bind (emitMul_regIs (ht.mono hp') (((hδ c d).mono hp).mono hp'))
        fun s regs₈ hp₈ hs => emitAdd_regIs ((((hf c d).mono hp).mono hp').mono hp₈) hs

theorem reduceRoundTailM_spec {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {rZero rOne : Reg} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {P_pres : Finset (Fin k)} {regs : List ℝ} (hval : MatIs regs valR val)
    (hz : RegIs regs rZero 0) (hOne : RegIs regs rOne 1) (hf : MatIs regs fR f)
    (rows : List (Fin m ⊕ (Fin k × Fin C_col))) (vars : List (Fin m × Fin C_col))
    (hrows : rows = eqRows f P_pres) (hvars : vars = posVars f) :
    ProgSpec (reduceRoundTailM valR rZero rOne fR rows vars) Vp regs 0 (roundTailOps m k C_col)
      fun o regs' => Option.Rel (MatIs regs') o (reduceRound val P_pres f) := by
  subst hrows hvars
  have hR : (eqRows f P_pres).length ≤ m + k * C_col := by
    rw [eqRows_length]
    have h1 : (freeCells f).card ≤ m := by simpa using card_le_univ (freeCells f)
    have h2 : P_pres.card ≤ k := by simpa using card_le_univ P_pres
    exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)
  have hV : (posVars f).length ≤ m * C_col :=
    (List.length_filter_le _ _).trans (by simp [allVars, List.length_product])
  have hg := gaussOps_mono hR hV
  have hsc : m * (C_col * (posVars f).length) ≤ m * (C_col * (m * C_col)) := by gcongr
  unfold roundTailOps
  refine ProgSpec.bind_sub (gaussKernelM_spec (M := sysMatrix val P_pres f) hz
      fun r j => eqCoeffReg_regIs hval hOne hz _ _) le_rfl (by omega)
    fun res regs₁ hp₁ hres => ?_
  obtain ⟨hres, -⟩ := hres
  rcases hk : gaussKernel (sysMatrix val P_pres f) with _ | v
  · rw [hk] at hres
    cases hres
    have href : reduceRound val P_pres f = none := by simp [reduceRound, hk]
    rw [href]
    exact ProgSpec.pure_le Option.Rel.none
  · rw [hk] at hres
    rcases hres with ⟨hv⟩
    have href : reduceRound val P_pres f = some (elimStep f (scatter (posVars f) v)) := by
      simp [reduceRound, hk]
    rw [href]
    refine ProgSpec.bind_sub (scatterM_spec (hz.mono hp₁) hv) le_rfl (by omega)
      fun δR regs₂ hp₂ hδ => ?_
    refine ProgSpec.bind_sub (elimStepM_spec ((hz.mono hp₁).mono hp₂) ((hf.mono hp₁).mono hp₂)
      hδ) le_rfl (by omega) fun fR' regs₃ _ hf' => ProgSpec.pure_le (Option.Rel.some hf')

theorem reduceRoundM_spec {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {rZero rOne : Reg} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {P_pres : Finset (Fin k)} {regs : List ℝ} (hval : MatIs regs valR val)
    (hz : RegIs regs rZero 0) (hOne : RegIs regs rOne 1) (hf : MatIs regs fR f) :
    ProgSpec (reduceRoundM valR P_pres rZero rOne fR) Vp regs 0 (roundOps m k C_col)
      fun o regs' => Option.Rel (MatIs regs') o (reduceRound val P_pres f) := by
  refine ProgSpec.bind_le (posPatternM_spec hz hf) (fun pos regs₁ hp₁ hpos => ?_)
    (q₂ := 0) (op₂ := roundTailOps m k C_col) le_rfl le_rfl
  subst hpos
  exact reduceRoundTailM_spec (hval.mono hp₁) (hz.mono hp₁) (hOne.mono hp₁) (hf.mono hp₁) _ _
    (eqRowsB_eq f P_pres) (posVarsB_eq f)

theorem reduceLoopM_spec {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {rZero rOne : Reg} {P_pres : Finset (Fin k)} :
    ∀ (fuel : ℕ) (fR : Fin m → Fin C_col → Reg) (f : Fin m → Fin C_col → ℝ) (regs : List ℝ),
      MatIs regs valR val → RegIs regs rZero 0 → RegIs regs rOne 1 → MatIs regs fR f →
      ProgSpec (reduceLoopM valR P_pres rZero rOne fuel fR) Vp regs 0
        (fuel * roundOps m k C_col) fun fR' regs' =>
          MatIs regs' fR' (reduceLoop val P_pres fuel f)
  | 0, _, _, _, _, _, _, hf => ProgSpec.pure_le hf
  | fuel + 1, fR, f, regs, hval, hz, hOne, hf => by
    rw [reduceLoop_succ_eq]
    refine ProgSpec.bind_le (reduceRoundM_spec hval hz hOne hf)
      (fun res regs₁ hp₁ hres => ?_) (q₂ := 0) (op₂ := fuel * roundOps m k C_col) le_rfl
      (le_of_eq (by ring))
    generalize reduceRound val P_pres f = o at hres ⊢
    rcases hres with ⟨hf'⟩ | _
    · exact reduceLoopM_spec fuel _ _ regs₁ (hval.mono hp₁) (hz.mono hp₁) (hOne.mono hp₁) hf'
    · exact ProgSpec.pure_le (hf.mono hp₁)

/-- **The reduction on registers.** The output holds `Section2.reduceFractions val P_pres f`. -/
theorem reduceFractionsM_spec {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {rZero rOne : Reg} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {P_pres : Finset (Fin k)} {regs : List ℝ} (hval : MatIs regs valR val)
    (hz : RegIs regs rZero 0) (hOne : RegIs regs rOne 1) (hf : MatIs regs fR f) :
    ProgSpec (reduceFractionsM valR P_pres rZero rOne fR) Vp regs 0 (reduceOps m k C_col)
      fun fR' regs' => MatIs regs' fR' (reduceFractions val P_pres f) :=
  reduceLoopM_spec (m * C_col) fR f regs hval hz hOne hf

end Reduction

/-! ## Greedy disagreement pairing and one round of the attempt -/

section Attempt

open Section2

variable {m C_col k : ℕ}

/-- `Section2.greedyPairStep`, where `gt i j = decide (xi < D i j)` holds the outcomes of the
comparisons. -/
def greedyPairStepB (C_set : Finset (Fin k)) (gt : Fin k → Fin k → Bool)
    (pairs : List (Fin k × Fin k)) : Option (Fin k × Fin k) :=
  (List.finRange k ×ˢ List.finRange k).find? fun p =>
    decide (p.1 ∈ C_set ∧ p.2 ∈ C_set ∧ p.1 ∉ endpoints pairs ∧ p.2 ∉ endpoints pairs ∧
      p.1 < p.2 ∧ gt p.1 p.2 = true)

/-- `Section2.greedyPairLoop`, driven by the comparison outcomes `gt`. -/
def greedyPairLoopB (C_set : Finset (Fin k)) (gt : Fin k → Fin k → Bool) (w : ℕ) :
    ℕ → List (Fin k × Fin k) → List (Fin k × Fin k)
  | 0, pairs => pairs
  | fuel + 1, pairs =>
    if w < pairs.length then pairs
    else
      match greedyPairStepB C_set gt pairs with
      | none => pairs
      | some p => greedyPairLoopB C_set gt w fuel (pairs ++ [p])

theorem greedyPairStepB_eq (C_set : Finset (Fin k)) (D : Fin k → Fin k → ℝ) (xi : ℝ)
    (pairs : List (Fin k × Fin k)) :
    greedyPairStepB C_set (fun i j => decide (xi < D i j)) pairs =
      greedyPairStep C_set D xi pairs := by
  simp only [greedyPairStepB, greedyPairStep, decide_eq_true_eq]

theorem greedyPairLoopB_eq (C_set : Finset (Fin k)) (D : Fin k → Fin k → ℝ) (xi : ℝ) (w : ℕ) :
    ∀ (fuel : ℕ) (pairs : List (Fin k × Fin k)),
      greedyPairLoopB C_set (fun i j => decide (xi < D i j)) w fuel pairs =
        greedyPairLoop C_set D xi w fuel pairs
  | 0, _ => rfl
  | fuel + 1, pairs => by
    simp only [greedyPairLoopB, greedyPairLoop, greedyPairStepB_eq]
    rcases greedyPairStep C_set D xi pairs with _ | p
    · rfl
    · simp only [greedyPairLoopB_eq C_set D xi w fuel]

/-- `Section2.l1DiffOn F val i j`, the sum of `|val i c - val j c|` over the cells `c ∈ F`. -/
def l1DiffOnM (rZero : Reg) (F : Finset (Fin m)) (valR : Fin k → Fin m → Reg) (i j : Fin k) :
    ProgM n Reg :=
  sumOfM rZero m fun c =>
    if c ∈ F then do
      let s ← emitSub (valR i c) (valR j c)
      emitAbs s rZero
    else pure rZero

/-- `Section2.greedyPair`. The distances `Section2.l1DiffOn (freeCells f) val i j` and their
comparisons with `xi` do not change during the loop, so we compute them all first. The loop
itself then only reads the outcomes of these comparisons. -/
def greedyPairM (C_set : Finset (Fin k)) (valR : Fin k → Fin m → Reg)
    (fR : Fin m → Fin C_col → Reg) (xiR rZero : Reg) (w : ℕ)
    (initPairs : List (Fin k × Fin k)) : ProgM n (List (Fin k × Fin k)) := do
  let pos ← posPatternM rZero fR
  let gt ← ofFnM k fun i => ofFnM k fun j => do
    let dR ← l1DiffOnM rZero (freeCellsB pos) valR i j
    emitLt xiR dR
  pure (greedyPairLoopB C_set gt w (k + 1) initPairs)

/-- `Section2.attemptRound`: the greedy pairing, followed by the reduction with the preserved
buyers `Section2.presBuyers` if the budget `w` does not overrun. -/
def attemptRoundM (posB C_set : Finset (Fin k)) (valR : Fin k → Fin m → Reg)
    (fR : Fin m → Fin C_col → Reg) (xiR : Reg) (w : ℕ) (initPairs : List (Fin k × Fin k)) :
    ProgM n (List (Fin k × Fin k) × Option (Fin m → Fin C_col → Reg)) := do
  let rZero ← emitConst 0
  let rOne ← emitConst 1
  let pairs ← greedyPairM C_set valR fR xiR rZero w initPairs
  if w < pairs.length then pure (pairs, none)
  else do
    let fOut ← reduceFractionsM valR (presBuyers posB C_set pairs) rZero rOne fR
    pure (pairs, some fOut)

/-- The operations of `greedyPairM`. -/
def greedyOps (m k C_col : ℕ) : ℕ :=
  m * (C_col * 1) + k * (k * (m * 3 + m + 1))

/-- The operations of `attemptRoundM`. -/
def attemptOps (m k C_col : ℕ) : ℕ :=
  1 + 1 + greedyOps m k C_col + reduceOps m k C_col

theorem attemptRound_eq (posB C_set : Finset (Fin k)) (val : Fin k → Fin m → ℝ)
    (f : Fin m → Fin C_col → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k)) :
    attemptRound posB C_set val f xi w initPairs =
      if w < (greedyPair C_set f val xi w initPairs).length then
        (greedyPair C_set f val xi w initPairs, none)
      else
        (greedyPair C_set f val xi w initPairs, some (reduceFractions val
          (presBuyers posB C_set (greedyPair C_set f val xi w initPairs)) f)) :=
  rfl

variable {Vp : Fin n → CakeValuation}

theorem l1DiffOnM_spec {rZero : Reg} {valR : Fin k → Fin m → Reg} {val : Fin k → Fin m → ℝ}
    {regs : List ℝ} (hz : RegIs regs rZero 0) (hval : MatIs regs valR val) (F : Finset (Fin m))
    (i j : Fin k) :
    ProgSpec (l1DiffOnM rZero F valR i j) Vp regs 0 (m * 3 + m) fun r regs' =>
      RegIs regs' r (l1DiffOn F val i j) := by
  refine (sumOfM_spec hz (c := 3) (x := fun c => if c ∈ F then |val i c - val j c| else 0)
    fun c regsCur hp => ?_).weaken fun r regs' _ h => ?_
  · refine ProgSpec.ite' (fun hc => ?_) (fun hc => ?_)
    · rw [ite_eq_left hc]
      exact ProgSpec.mono le_rfl (by norm_num) (fun _ _ _ h => h) <|
        ProgSpec.bind (emitSub_regIs ((hval i c).mono hp) ((hval j c).mono hp))
          fun s regs₁ hp₁ hs => emitAbs_regIs hs ((hz.mono hp).mono hp₁)
    · rw [ite_eq_right hc]
      exact ProgSpec.pure_le (hz.mono hp)
  · rw [l1DiffOn]
    rwa [Finset.sum_ite_mem, Finset.univ_inter] at h

/-- **Greedy pairing on registers.** The output is `Section2.greedyPair C_set f val xi w
initPairs`. -/
theorem greedyPairM_spec {C_set : Finset (Fin k)} {valR : Fin k → Fin m → Reg}
    {val : Fin k → Fin m → ℝ} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {xiR rZero : Reg} {xi : ℝ} {w : ℕ} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    (hz : RegIs regs rZero 0) (hval : MatIs regs valR val) (hf : MatIs regs fR f)
    (hxi : RegIs regs xiR xi) :
    ProgSpec (greedyPairM C_set valR fR xiR rZero w initPairs) Vp regs 0 (greedyOps m k C_col)
      fun pairs _ => pairs = greedyPair C_set f val xi w initPairs := by
  refine ProgSpec.bind_le (posPatternM_spec hz hf) (fun pos regs₁ hp₁ hpos => ?_)
    (q₂ := 0) (op₂ := k * (k * (m * 3 + m + 1))) le_rfl le_rfl
  subst hpos
  rw [freeCellsB_eq]
  refine ProgSpec.bind_le (ofFnM_spec (c := k * (m * 3 + m + 1))
      (fun i (row : Fin k → Bool) _ => ∀ j, row j = decide (xi < l1DiffOn (freeCells f) val i j))
      (fun _ _ _ _ _ h => h) fun i regs₂ hp₂ =>
        ofFnM_spec (c := m * 3 + m + 1)
          (fun j b _ => b = decide (xi < l1DiffOn (freeCells f) val i j))
          (fun _ _ _ _ _ h => h) fun j regs₃ hp₃ => ?_)
    (fun gt _ _ hgt => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl (by simp)
  · have hp := hp₁.trans (hp₂.trans hp₃)
    exact ProgSpec.mono le_rfl le_rfl (fun _ _ _ h => h) <|
      ProgSpec.bind (l1DiffOnM_spec (hz.mono hp) (hval.mono hp) (freeCells f) i j)
        fun dR regs₄ hp₄ hd =>
          (emitLt_regIs ((hxi.mono hp).mono hp₄) hd).weaken fun _ _ _ h => h.2
  · have hgt' : gt = fun i j => decide (xi < l1DiffOn (freeCells f) val i j) :=
      funext fun i => funext (hgt i)
    subst hgt'
    exact greedyPairLoopB_eq C_set _ xi w (k + 1) initPairs

/-- **One round of the attempt on registers.** The returned pairs are those of
`Section2.attemptRound`, and the returned fractions, if any, hold those of
`Section2.attemptRound`. -/
theorem attemptRoundM_spec {posB C_set : Finset (Fin k)} {valR : Fin k → Fin m → Reg}
    {val : Fin k → Fin m → ℝ} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {xiR : Reg} {xi : ℝ} {w : ℕ} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    (hval : MatIs regs valR val) (hf : MatIs regs fR f) (hxi : RegIs regs xiR xi) :
    ProgSpec (attemptRoundM posB C_set valR fR xiR w initPairs) Vp regs 0 (attemptOps m k C_col)
      fun res regs' => res.1 = (attemptRound posB C_set val f xi w initPairs).1 ∧
        Option.Rel (MatIs regs') res.2 (attemptRound posB C_set val f xi w initPairs).2 := by
  unfold attemptOps
  refine ProgSpec.bind_sub (emitConst_regIs 0) le_rfl (by omega) fun rZero regs₁ hp₁ hz => ?_
  refine ProgSpec.bind_sub (emitConst_regIs 1) le_rfl (by omega) fun rOne regs₂ hp₂ hOne => ?_
  have hz₂ : RegIs regs₂ rZero 0 := by simpa using hz.mono hp₂
  have hOne₂ : RegIs regs₂ rOne 1 := by simpa using hOne
  have hp := hp₁.trans hp₂
  refine ProgSpec.bind_sub (greedyPairM_spec (C_set := C_set) (w := w) (initPairs := initPairs)
      hz₂ (hval.mono hp) (hf.mono hp) (hxi.mono hp)) le_rfl (by omega)
    fun pairs regs₃ hp₃ hpairs => ?_
  subst hpairs
  rw [attemptRound_eq]
  refine ProgSpec.ite' (fun hw => ?_) (fun hw => ?_)
  · rw [ite_eq_left hw]
    exact ProgSpec.pure_le ⟨rfl, Option.Rel.none⟩
  · rw [ite_eq_right hw]
    refine ProgSpec.bind_sub (reduceFractionsM_spec ((hval.mono hp).mono hp₃)
      (hz₂.mono hp₃) (hOne₂.mono hp₃) ((hf.mono hp).mono hp₃)) le_rfl (by omega)
      fun fOut regs₄ _ hfOut => ProgSpec.pure_le ⟨rfl, Option.Rel.some hfOut⟩

/-- `attemptRoundM` uses at most `20 (m + k + 1)^4 (C_col + 1)^4` operations. -/
theorem attemptOps_le (m k C_col : ℕ) :
    attemptOps m k C_col ≤ 20 * (m + k + 1) ^ 4 * (C_col + 1) ^ 4 := by
  unfold attemptOps greedyOps reduceOps roundOps roundTailOps gaussOps
  ring_nf
  omega

/-- **One round of the attempt on registers, with the guarantees of `Section2.attemptRound`.**
The returned pairs are those of `Section2.attemptRound`. On an overrun (`none`), there are
exactly `w + 1` disjoint pairs in `C_set` that extend `initPairs` by pairs that disagree by more
than `xi` (`Section2.attemptRound_overrun`). On success, the returned registers hold valid
fractions with at most `((posB \ C_set).card + 2 * w + 1) * C_col` free cells. They agree with
`f` outside its free cells, every positive buyer outside `C_set` and every paired buyer keeps her
color values exactly, and every buyer of `C_set` changes by at most `xi` on each color
(`Section2.attemptRound_success`). -/
theorem attemptRoundM_correct {posB C_set : Finset (Fin k)} {valR : Fin k → Fin m → Reg}
    {val : Fin k → Fin m → ℝ} {fR : Fin m → Fin C_col → Reg} {f : Fin m → Fin C_col → ℝ}
    {xiR : Reg} {xi : ℝ} {w : ℕ} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    (hval : MatIs regs valR val) (hfR : MatIs regs fR f) (hxiR : RegIs regs xiR xi)
    (hf : IsValidFractions f) (hxi : 0 ≤ xi) (hinit : PairsIn C_set initPairs)
    (hw : initPairs.length ≤ w) :
    ProgSpec (attemptRoundM posB C_set valR fR xiR w initPairs) Vp regs 0
      (20 * (m + k + 1) ^ 4 * (C_col + 1) ^ 4) fun res regs' =>
        res.1 = (attemptRound posB C_set val f xi w initPairs).1 ∧
        (res.2 = none →
          PairsIn C_set res.1 ∧
          (∃ new, res.1 = initPairs ++ new ∧
            ∀ p ∈ new, p.1 < p.2 ∧ xi < l1DiffOn (freeCells f) val p.1 p.2) ∧
          res.1.length = w + 1 ∧ 2 * (w + 1) ≤ C_set.card) ∧
        (∀ fOutR, res.2 = some fOutR →
          (∀ c d, fOutR c d < regs'.length) ∧
          PairsIn C_set res.1 ∧
          (∃ new, res.1 = initPairs ++ new ∧
            ∀ p ∈ new, p.1 < p.2 ∧ xi < l1DiffOn (freeCells f) val p.1 p.2) ∧
          res.1.length ≤ w ∧
          IsValidFractions (evalMat regs' fOutR) ∧
          (freeCells (evalMat regs' fOutR)).card ≤ ((posB \ C_set).card + 2 * w + 1) * C_col ∧
          (∀ c ∉ freeCells f, ∀ d, evalMat regs' fOutR c d = f c d) ∧
          (∀ i ∈ posB \ C_set, ∀ d,
            colorVal val (evalMat regs' fOutR) i d = colorVal val f i d) ∧
          (∀ i ∈ endpoints res.1, ∀ d,
            colorVal val (evalMat regs' fOutR) i d = colorVal val f i d) ∧
          (∀ i ∈ C_set, ∀ d,
            |colorVal val (evalMat regs' fOutR) i d - colorVal val f i d| ≤ xi)) := by
  refine (attemptRoundM_spec (posB := posB) (C_set := C_set) (w := w) (initPairs := initPairs)
    hval hfR hxiR).mono le_rfl (attemptOps_le m k C_col)
    fun res regs' _ ⟨h1, h2⟩ => ⟨h1, fun hnone => ?_, fun fOutR hsome => ?_⟩
  · rw [hnone] at h2
    rw [h1]
    exact attemptRound_overrun posB C_set val f xi w initPairs hinit hw (optionRel_none_left h2)
  · rw [hsome] at h2
    obtain ⟨fOut, hout, hmat⟩ := optionRel_some_left h2
    have heq : evalMat regs' fOutR = fOut := funext fun c => funext fun d => (hmat c d).2
    rw [heq, h1]
    exact ⟨fun c d => (hmat c d).1,
      attemptRound_success posB C_set val hf hxi w initPairs hinit hw hout⟩

end Attempt

/-! ## The sign-flip loop and the statistic `Q` -/

section StepQ

open Section2

variable {m u k : ℕ}

/-- `Section2.Z_vec z σ`: entry `c` is `∑ ℓ, (if σ ℓ then 1 else -1) * z ℓ c`, where the
registers `rOne` and `rNegOne` hold `1` and `-1`. -/
def zVecM (rZero rOne rNegOne : Reg) (zR : Fin u → Fin m → Reg) (σ : Fin u → Bool) :
    ProgM n (Fin m → Reg) :=
  ofFnM m fun c => sumOfM rZero u fun ℓ => emitMul (if σ ℓ then rOne else rNegOne) (zR ℓ c)

/-- `Section2.firstBad z σ`: the first `ℓ` with `σ_ℓ ⟨Z, z_ℓ⟩ < 1/(2m)`, where the register
`rThr` holds `1/(2m)`. -/
def firstBadM (rZero rOne rNegOne rThr : Reg) (zR : Fin u → Fin m → Reg) (σ : Fin u → Bool) :
    ProgM n (Option (Fin u)) := do
  let ZR ← zVecM rZero rOne rNegOne zR σ
  let bad ← ofFnM u fun ℓ => do
    let s ← sumOfM rZero m fun c => emitMul (ZR c) (zR ℓ c)
    let t ← emitMul (if σ ℓ then rOne else rNegOne) s
    emitLt t rThr
  pure ((List.finRange u).find? fun ℓ => bad ℓ)

/-- `Section2.signFlipAux`: flip the first bad sign, as long as one exists and the fuel lasts. -/
def signFlipAuxM (rZero rOne rNegOne rThr : Reg) (zR : Fin u → Fin m → Reg) :
    ℕ → (Fin u → Bool) → ProgM n (Fin u → Bool)
  | 0, σ => pure σ
  | fuel + 1, σ => do
    let bad ← firstBadM rZero rOne rNegOne rThr zR σ
    match bad with
    | none => pure σ
    | some ℓ => signFlipAuxM rZero rOne rNegOne rThr zR fuel (Function.update σ ℓ (!σ ℓ))

/-- `Section2.stepQ d` for the designated pairs `pairs ℓ = (i_ℓ, j_ℓ)`, whose difference vectors
are `d ℓ c = val i_ℓ c - val j_ℓ c`. We compute `d`, the norms `‖d_ℓ‖₁`, the normalized vectors
`z_ℓ = d_ℓ / ‖d_ℓ‖₁` (`Section2.normalizeL1`), the signs of `Section2.signFlipLoop`, and
`Q = Z / u`. We divide by `u` as a multiplication by the rational constant `1 / u`, which is
`0` for `u = 0`, just as `Z / 0 = 0` in `Section2.stepQ`. -/
def computeStepQM (pairs : Fin u → Fin k × Fin k) (valR : Fin k → Fin m → Reg) (rZero : Reg) :
    ProgM n (Fin m → Reg) := do
  let dR ← ofFnM u fun ℓ => ofFnM m fun c => emitSub (valR (pairs ℓ).1 c) (valR (pairs ℓ).2 c)
  let nR ← ofFnM u fun ℓ => sumOfM rZero m fun c => emitAbs (dR ℓ c) rZero
  let zR ← ofFnM u fun ℓ => ofFnM m fun c => emitDiv (dR ℓ c) (nR ℓ)
  let rOne ← emitConst 1
  let rNegOne ← emitConst (-1)
  let rThr ← emitConst (1 / (2 * (m : ℚ)))
  let σ ← signFlipAuxM rZero rOne rNegOne rThr zR (m * u * u + 1) fun _ => true
  let ZR ← zVecM rZero rOne rNegOne zR σ
  let rInvU ← emitConst (1 / (u : ℚ))
  ofFnM m fun c => emitMul (ZR c) rInvU

/-- The operations of one round of the sign-flip loop. -/
def signIterOps (m u : ℕ) : ℕ :=
  m * (u * 1 + u) + u * (m * 1 + m + 1 + 1)

/-- The operations of `computeStepQM`. -/
def stepQOps (m u : ℕ) : ℕ :=
  u * (m * 1) + u * (m * 2 + m) + u * (m * 1) + 1 + 1 + 1 +
    (m * u * u + 1) * signIterOps m u + m * (u * 1 + u) + 1 + m * 1

/-- `computeStepQM` uses at most `20 (m + 1)^2 (u + 1)^3` operations. -/
theorem stepQOps_le (m u : ℕ) : stepQOps m u ≤ 20 * (m + 1) ^ 2 * (u + 1) ^ 3 := by
  unfold stepQOps signIterOps
  ring_nf
  omega

variable {Vp : Fin n → CakeValuation}

theorem signReg_regIs {regs : List ℝ} {rOne rNegOne : Reg} (hOne : RegIs regs rOne 1)
    (hNeg : RegIs regs rNegOne (-1)) (b : Bool) :
    RegIs regs (if b then rOne else rNegOne) (if b then 1 else -1) := by
  cases b
  · simpa using hNeg
  · simpa using hOne

theorem zVecM_spec {rZero rOne rNegOne : Reg} {zR : Fin u → Fin m → Reg} {z : Fin u → Fin m → ℝ}
    {σ : Fin u → Bool} {regs : List ℝ} (hz : RegIs regs rZero 0) (hOne : RegIs regs rOne 1)
    (hNeg : RegIs regs rNegOne (-1)) (hzR : MatIs regs zR z) :
    ProgSpec (zVecM rZero rOne rNegOne zR σ) Vp regs 0 (m * (u * 1 + u)) fun ZR regs' =>
      VecIs regs' ZR (Z_vec z σ) :=
  ofFnM_spec (c := u * 1 + u) (fun c r regs' => RegIs regs' r (Z_vec z σ c))
    (fun _ _ _ _ h hr => hr.mono h) fun c _ hp₀ =>
      sumOfM_spec (hz.mono hp₀) (c := 1) (x := fun ℓ => (if σ ℓ then 1 else -1) * z ℓ c)
        fun ℓ _ hp => emitMul_regIs ((signReg_regIs hOne hNeg (σ ℓ)).mono (hp₀.trans hp))
          ((hzR ℓ c).mono (hp₀.trans hp))

theorem firstBadM_spec {rZero rOne rNegOne rThr : Reg} {zR : Fin u → Fin m → Reg}
    {z : Fin u → Fin m → ℝ} {σ : Fin u → Bool} {regs : List ℝ} (hz : RegIs regs rZero 0)
    (hOne : RegIs regs rOne 1) (hNeg : RegIs regs rNegOne (-1))
    (hThr : RegIs regs rThr (1 / (2 * (m : ℝ)))) (hzR : MatIs regs zR z) :
    ProgSpec (firstBadM rZero rOne rNegOne rThr zR σ) Vp regs 0 (signIterOps m u) fun o _ =>
      o = firstBad z σ := by
  refine ProgSpec.bind_le (zVecM_spec (σ := σ) hz hOne hNeg hzR) (fun ZR regs₁ hp₁ hZ => ?_)
    (q₂ := 0) (op₂ := u * (m * 1 + m + 1 + 1)) le_rfl le_rfl
  refine ProgSpec.bind_le (ofFnM_spec (c := m * 1 + m + 1 + 1)
      (fun ℓ b _ => b = true ↔
        (if σ ℓ then 1 else -1) * (∑ c, Z_vec z σ c * z ℓ c) < 1 / (2 * (m : ℝ)))
      (fun _ _ _ _ _ h => h) fun ℓ regs₂ hp₂ => ?_)
    (fun bad _ _ hbad => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl (by simp)
  · have hp := hp₁.trans hp₂
    exact ProgSpec.mono le_rfl le_rfl (fun _ _ _ h => h) <|
      ProgSpec.bind (sumOfM_spec (hz.mono hp) (c := 1) (x := fun c => Z_vec z σ c * z ℓ c)
        fun c regsCur hp' => emitMul_regIs ((hZ c).mono (hp₂.trans hp'))
          ((hzR ℓ c).mono (hp.trans hp'))) fun s regs₃ hp₃ hs =>
      ProgSpec.bind (emitMul_regIs (((signReg_regIs hOne hNeg (σ ℓ)).mono hp).mono hp₃) hs)
        fun t regs₄ hp₄ ht => (emitLt_regIs ht (((hThr.mono hp).mono hp₃).mono hp₄)).weaken
          fun _ _ _ h => by rw [h.2, decide_eq_true_iff]
  · unfold firstBad
    congr 1
    funext ℓ
    exact eq_decide_of_iff (hbad ℓ)

theorem signFlipAuxM_spec {rZero rOne rNegOne rThr : Reg} {zR : Fin u → Fin m → Reg}
    {z : Fin u → Fin m → ℝ} :
    ∀ (fuel : ℕ) (σ : Fin u → Bool) (regs : List ℝ), RegIs regs rZero 0 → RegIs regs rOne 1 →
      RegIs regs rNegOne (-1) → RegIs regs rThr (1 / (2 * (m : ℝ))) → MatIs regs zR z →
      ProgSpec (signFlipAuxM rZero rOne rNegOne rThr zR fuel σ) Vp regs 0
        (fuel * signIterOps m u) fun σ' _ => σ' = signFlipAux z fuel σ
  | 0, _, _, _, _, _, _, _ => ProgSpec.pure_le rfl
  | fuel + 1, σ, regs, hz, hOne, hNeg, hThr, hzR => by
    refine ProgSpec.bind_le (firstBadM_spec (σ := σ) hz hOne hNeg hThr hzR)
      (fun bad regs₁ hp₁ hbad => ?_) (q₂ := 0) (op₂ := fuel * signIterOps m u) le_rfl
      (le_of_eq (by ring))
    have e : signFlipAux z (fuel + 1) σ = match firstBad z σ with
        | none => σ
        | some ℓ => signFlipAux z fuel (Function.update σ ℓ (!σ ℓ)) := rfl
    rw [e, ← hbad]
    rcases bad with _ | ℓ
    · exact ProgSpec.pure_le rfl
    · exact signFlipAuxM_spec fuel _ regs₁ (hz.mono hp₁) (hOne.mono hp₁) (hNeg.mono hp₁)
        (hThr.mono hp₁) (hzR.mono hp₁)

/-- **The statistic `Q` on registers.** Suppose every designated pair `pairs ℓ = (i_ℓ, j_ℓ)`
has `ℓ₁` difference `∑ c, |val i_ℓ c - val j_ℓ c| > xi > 0`, so that every division by
`‖d_ℓ‖₁` is safe. Then the output holds `Section2.stepQ d` for `d ℓ c = val i_ℓ c - val j_ℓ c`,
every entry has `|Q c| ≤ 1`, and every designated pair has scores
`|q_{i_ℓ} - q_{j_ℓ}| ≥ xi / (2 m u)`. -/
theorem computeStepQM_spec {pairs : Fin u → Fin k × Fin k} {valR : Fin k → Fin m → Reg}
    {val : Fin k → Fin m → ℝ} {rZero : Reg} {regs : List ℝ} (hm : 1 ≤ m)
    (hz : RegIs regs rZero 0) (hval : MatIs regs valR val) {xi : ℝ} (hxi : 0 < xi)
    (hd : ∀ ℓ, xi < ∑ c, |val (pairs ℓ).1 c - val (pairs ℓ).2 c|) :
    ProgSpec (computeStepQM pairs valR rZero) Vp regs 0 (20 * (m + 1) ^ 2 * (u + 1) ^ 3)
      fun QR regs' =>
        VecIs regs' QR (stepQ fun ℓ c => val (pairs ℓ).1 c - val (pairs ℓ).2 c) ∧
        (∀ c, |evalReg regs' (QR c)| ≤ 1) ∧
        ∀ ℓ, xi / (2 * (m : ℝ) * (u : ℝ)) ≤
          |qScore (fun c => evalReg regs' (QR c)) (val (pairs ℓ).1) -
            qScore (fun c => evalReg regs' (QR c)) (val (pairs ℓ).2)| := by
  set d : Fin u → Fin m → ℝ := fun ℓ c => val (pairs ℓ).1 c - val (pairs ℓ).2 c with hd_def
  have hdisp := stepQ_display hm val pairs xi hxi hd
  refine ProgSpec.mono le_rfl (stepQOps_le m u) (fun QR regs' _ hQ => ⟨hQ, ?_⟩) ?_
  · have hfun : (fun c => evalReg regs' (QR c)) = stepQ d := funext fun c => (hQ c).2
    rw [hfun]
    exact ⟨fun c => by rw [(hQ c).2]; exact hdisp.1 c, hdisp.2⟩
  unfold stepQOps
  -- the differences `d`
  refine ProgSpec.bind_sub (ofFnM_spec (c := m * 1)
      (fun ℓ (row : Fin m → Reg) regs' => ∀ c, RegIs regs' (row c) (d ℓ c))
      (fun _ _ _ _ h hr c => (hr c).mono h) fun ℓ regs₀ hp₀ =>
        ofFnM_spec (c := 1) (fun c r regs' => RegIs regs' r (d ℓ c))
          (fun _ _ _ _ h hr => hr.mono h) fun c regs₁ hp₁ =>
            emitSub_regIs ((hval _ c).mono (hp₀.trans hp₁)) ((hval _ c).mono (hp₀.trans hp₁)))
    le_rfl (by omega) fun dR regs₁ hp₁ hdR => ?_
  -- the norms `‖d_ℓ‖₁`
  have hz₁ := hz.mono hp₁
  refine ProgSpec.bind_sub (ofFnM_spec (c := m * 2 + m)
      (fun ℓ r regs' => RegIs regs' r (∑ c, |d ℓ c|)) (fun _ _ _ _ h hr => hr.mono h)
      fun ℓ regs₂ hp₂ => sumOfM_spec (hz₁.mono hp₂) (c := 2) (x := fun c => |d ℓ c|)
        fun c regsCur hp => emitAbs_regIs ((hdR ℓ c).mono (hp₂.trans hp))
          (hz₁.mono (hp₂.trans hp)))
    le_rfl (by omega) fun nR regs₂ hp₂ hnR => ?_
  -- the normalized vectors `z_ℓ`
  refine ProgSpec.bind_sub (ofFnM_spec (c := m * 1)
      (fun ℓ (row : Fin m → Reg) regs' => ∀ c, RegIs regs' (row c) (normalizeL1 d ℓ c))
      (fun _ _ _ _ h hr c => (hr c).mono h) fun ℓ regs₃ hp₃ =>
        ofFnM_spec (c := 1) (fun c r regs' => RegIs regs' r (normalizeL1 d ℓ c))
          (fun _ _ _ _ h hr => hr.mono h) fun c regs₄ hp₄ =>
            emitDiv_regIs (((hdR ℓ c).mono hp₂).mono (hp₃.trans hp₄))
              ((hnR ℓ).mono (hp₃.trans hp₄)) (hxi.trans (hd ℓ)).ne')
    le_rfl (by omega) fun zR regs₃ hp₃ hzR => ?_
  -- the constants `1`, `-1` and `1 / (2m)`
  have hz₃ := (hz₁.mono hp₂).mono hp₃
  refine ProgSpec.bind_sub (emitConst_regIs 1) le_rfl (by omega) fun rOne regs₄ hp₄ hOne => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (-1)) le_rfl (by omega)
    fun rNegOne regs₅ hp₅ hNeg => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (1 / (2 * (m : ℚ)))) le_rfl (by omega)
    fun rThr regs₆ hp₆ hThr => ?_
  have hp₄₆ := hp₄.trans (hp₅.trans hp₆)
  have hz₆ := hz₃.mono hp₄₆
  have hOne₆ : RegIs regs₆ rOne 1 := by simpa using hOne.mono (hp₅.trans hp₆)
  have hNeg₆ : RegIs regs₆ rNegOne (-1) := by simpa using hNeg.mono hp₆
  have hThr₆ : RegIs regs₆ rThr (1 / (2 * (m : ℝ))) := ⟨hThr.1, by rw [hThr.2]; push_cast; ring⟩
  have hzR₆ : MatIs regs₆ zR (normalizeL1 d) := fun ℓ c => (hzR ℓ c).mono hp₄₆
  -- the sign-flip loop
  refine ProgSpec.bind_sub (signFlipAuxM_spec (m * u * u + 1) (fun _ => true) regs₆ hz₆ hOne₆
      hNeg₆ hThr₆ hzR₆) le_rfl (by omega) fun σ regs₇ hp₇ hσ => ?_
  -- `Z` for the final signs and `Q = Z / u`
  refine ProgSpec.bind_sub (zVecM_spec (σ := σ) (hz₆.mono hp₇) (hOne₆.mono hp₇) (hNeg₆.mono hp₇)
      (hzR₆.mono hp₇)) le_rfl (by omega) fun ZR regs₈ hp₈ hZ => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (1 / (u : ℚ))) le_rfl (by omega)
    fun rInvU regs₉ hp₉ hInvU => ?_
  have hInvU' : RegIs regs₉ rInvU (1 / (u : ℝ)) := ⟨hInvU.1, by rw [hInvU.2]; push_cast; ring⟩
  refine (ofFnM_spec (c := 1) (fun c r regs' => RegIs regs' r (stepQ d c))
    (fun _ _ _ _ h hr => hr.mono h) fun c regs₁₀ hp₁₀ => ?_).mono le_rfl (by omega)
    fun _ _ _ h => h
  refine (emitMul_regIs (((hZ c).mono hp₉).mono hp₁₀) (hInvU'.mono hp₁₀)).weaken
    fun r regs' _ h => ⟨h.1, ?_⟩
  rw [h.2, hσ, mul_one_div]
  rfl

end StepQ

end LeanAlmostCubic
