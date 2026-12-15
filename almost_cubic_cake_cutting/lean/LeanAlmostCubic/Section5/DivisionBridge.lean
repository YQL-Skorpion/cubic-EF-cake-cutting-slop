import LeanAlmostCubic.Section2.RoundingProg
import LeanAlmostCubic.Section5.ProtocolCore

/-!
# Section 5: the division of Section 2 as a `DivisionRunner`

This file builds `divisionRunner : DivisionRunner`, the interface through which the protocol of
`ProtocolCore` divides a group with a plan, from the division
`Section2.ExecInput.executeDivisionM` of `RoundingProg`.

* **The program.** `DivBridge.runDiv d plan` checks the plan (`DivOK`) and prepares the
  registers of the division without a query (`prepM`): every buyer's value of the bank and of
  each cell, the values of the cells and the labels in units of the bank for the positive buyers,
  and `ξ`. It runs `executeDivisionM` on these data, with `C` the larger positive side of the
  plan, and turns the outcome into one child group per group of the division (`postM`).
* **The children.** Every buyer `i` of a group holds a new label `lam i` with a new chart, and the
  group gets its child bank (`mkChild`). After a first-attempt success, `lam` is the rematching
  `M₁` and the new charts carry the rounded base grants. After a restart success, a positive buyer
  `i` holds the positive label `σ i` of the second division, a null buyer keeps her label, and the
  child of `C` gets the prescribed plan with `S' = 1 - ∑_{j ∈ C} childR j` and `β' = λ¹⁵`
  (`presPlan`).
* **The proof.** `divPost_of_facts` derives `DivPost` from facts about the new labels and banks
  (`ChildFacts`), which `first_childFacts` and `restart_childFacts` prove from `FirstOutput` and
  `SecondDivPost`. `presOK_restart` proves that the prescribed plan is valid.

## Main results

* `DivBridge.runDiv_spec`: on a valid plan, `runDiv` asks at most `divCost 160 k` queries on the
  paths that end in each result, uses at most `C_div_a (k + bB + lB + L + 1)^40` operations, and its
  result satisfies `DivPost` with `Δ = C_seg (k + 1)^5`.
* `divisionRunner`: the `DivisionRunner` with these constants.

## Design notes

* **The division input.** `ExecInput` holds a `DivisionInput` with the real values of the plan
  and proofs about them. The program does not know these values, so it runs `executeDivisionM`
  on `dummyD`, which has the positive buyers, the groups and the matching of the plan and
  placeholder real values. The proof uses the true input `trueD`. The two runs are the same
  program (`executeDivisionM_heq`), since `executeDivisionM` reads only the positive buyers, the
  groups and the matching of its input. We prove this bind by bind with `HEq` (`bind_heq`),
  keeping the types of each side. With `rfl`, the kernel unfolds the binds of `ProgM` into their
  continuations and evaluates the number of rounds of an attempt, and it does not finish.
* **The rematching after a restart.** `DivOutcome.restartSuccess` does not return the rematching
  `M₁` of the restart, which the new labels need. The program chooses one with
  `Classical.epsilon` among the permutations that agree with the outcome (`MProp`): they give
  positive label `j` the content `parentCh (inl j)`, have the open edges of `I`, and fix the null
  buyers. `M₁` is one of them, and the proof of `DivPost` works for every such permutation.
* **The facts of the second division.** `RestartFacts.toSecondDivFactsExplicit` repeats the proof
  of `RestartFacts.toSecondDivFacts` and states the buyers, the readers, the units and the open
  null labels of the facts it builds.
-/

/-! ## The congruence of `executeDivisionM` in the division input -/

namespace LeanAlmostCubic.Section2

variable {n : ℕ}

/-- An outcome-dependent fragment followed by a query-free fragment whose outcome declares at
least the cost of the first outcome. -/
theorem ProgSpecR.bind_post {V : Fin n → CakeValuation} {regs : List ℝ} {α β : Type}
    {m : ProgM n α} {f : α → ProgM n β} {Q op₁ op₂ : ℕ} {c₁ : α → ℕ} {c₂ : β → ℕ}
    {P₁ : α → List ℝ → Prop} {P₂ : β → List ℝ → Prop}
    (hm : ProgSpecR m V regs Q c₁ op₁ P₁)
    (hf : ∀ a regs₁, regs <+: regs₁ → P₁ a regs₁ →
      ProgSpec (f a) V regs₁ 0 op₂ fun b regs₂ => P₂ b regs₂ ∧ c₁ a ≤ c₂ b) :
    ProgSpecR (m >>= f) V regs Q c₂ (op₁ + op₂) P₂ := by
  intro k qRem opRem hk
  refine (hm (fun a s' => (f a).build s' k) qRem (op₂ + opRem) fun a regs₁ hp₁ h₁ => ?_).mono
    le_rfl (by omega)
  refine (hf a regs₁ hp₁ h₁ k (Q - c₁ a + qRem) opRem fun b regs₂ hp₂ h₂ => ?_).mono
    (by omega) le_rfl
  exact (hk b regs₂ (hp₁.trans hp₂) h₂.1).mono (by have := h₂.2; omega) le_rfl

namespace ExecInput

variable {k m₀ : ℕ}

/-- Two binds with heterogeneously equal parts are heterogeneously equal. We apply it as
`refine bind_heq ?_ ?_ ?_ fun a a' h => ?_`, with all premises as goals, so that both sides keep
the types of the goal. Then the kernel never compares two binds whose types differ only in their
form, which would make it unfold `ProgM` into continuations. -/
theorem bind_heq {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) {m₁ : ProgM n α₁}
    {m₂ : ProgM n α₂} {f₁ : α₁ → ProgM n β₁} {f₂ : α₂ → ProgM n β₂} (hm : HEq m₁ m₂)
    (hf : ∀ a₁ a₂, HEq a₁ a₂ → HEq (f₁ a₁) (f₂ a₂)) : HEq (m₁ >>= f₁) (m₂ >>= f₂) := by
  subst hα hβ
  obtain rfl := eq_of_heq hm
  have : f₁ = f₂ := funext fun a => eq_of_heq (hf a a HEq.rfl)
  subst this
  rfl

/-- **`executeDivisionM` reads only the positive buyers, the groups and the matching of its
division input.** Two inputs that differ only in their real values and proofs give the same
program. -/
theorem executeDivisionM_heq [NeZero k] (E : ExecInput n k m₀) (D' : DivisionInput k m₀)
    (hpos : D'.posB = E.D.posB) (hgrp : D'.grp₀ = E.D.grp₀) (hM : D'.M₀ = E.D.M₀) :
    HEq ({ E with D := D' }.executeDivisionM) E.executeDivisionM := by
  obtain ⟨D, X₀, Uc, cellCh, rawR, valR, labelCh, openB, cB, SR, betaR, planR, cellR, preR⟩ := E
  obtain ⟨S, β, pr, cv, pv, oe, M₀, grp₀, posB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := D
  obtain ⟨S', β', pr', cv', pv', oe', M₀', grp₀', posB', h1', h2', h3', h4', h5', h6', h7', h8',
    h9', h10', h11'⟩ := D'
  dsimp only at hpos hgrp hM
  subst hpos hgrp hM
  let E₁ : ExecInput n k m₀ := ⟨⟨S', β', pr', cv', pv', oe', M₀', grp₀', posB', h1', h2', h3', h4',
    h5', h6', h7', h8', h9', h10', h11'⟩, X₀, Uc, cellCh, rawR, valR, labelCh, openB, cB, SR, betaR,
    planR, cellR, preR⟩
  let E₂ : ExecInput n k m₀ := ⟨⟨S, β, pr, cv, pv, oe, M₀', grp₀', posB', h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11⟩, X₀, Uc, cellCh, rawR, valR, labelCh, openB, cB, SR, betaR, planR, cellR, preR⟩
  have hstep : ∀ {C' : ℕ} (P : List (Fin k × Fin k)) (L : List (AttemptCell n k C' × Fin m₀))
      (next₁ : List (Fin k × Fin k) → List (AttemptCell n k E₁.C₁ × Fin m₀) →
        ProgM n (DivOutcome n k E₁.p E₁.q E₁.g))
      (next₂ : List (Fin k × Fin k) → List (AttemptCell n k E₂.C₁ × Fin m₀) →
        ProgM n (DivOutcome n k E₂.p E₂.q E₂.g)),
      (∀ P' L₁ L₂, HEq L₁ L₂ → HEq (next₁ P' L₁) (next₂ P' L₂)) →
      HEq (E₁.restartStepM P L next₁) (E₂.restartStepM P L next₂) := by
    intro C' P L next₁ next₂ hnext
    unfold restartStepM
    by_cases hp : 1 ≤ E₂.p
    · rw [dite_eq_left hp, dite_eq_left (show 1 ≤ E₁.p from hp)]
      refine bind_heq ?_ ?_ ?_ fun zR zR' hz => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq hz
      refine bind_heq ?_ ?_ ?_ fun QR QR' hQ => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq hQ
      refine bind_heq ?_ ?_ ?_ fun rates rates' hr => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq hr
      refine bind_heq ?_ ?_ ?_ fun optR optR' ho => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq ho
      refine bind_heq ?_ ?_ ?_ fun base base' hb => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq hb
      refine bind_heq ?_ ?_ ?_ fun res res' hres => ?_
      · rfl
      · rfl
      · exact HEq.rfl
      obtain rfl := eq_of_heq hres
      cases res with
      | overrun P' L' => exact hnext P' L' L' HEq.rfl
      | success cc => exact HEq.rfl
    · rw [dite_eq_right hp, dite_eq_right (show ¬ 1 ≤ E₁.p from hp)]
      exact HEq.rfl
  have hloop : ∀ (fuel : ℕ) {C' : ℕ} (P : List (Fin k × Fin k))
      (L : List (AttemptCell n k C' × Fin m₀)),
      HEq (E₁.restartLoopM fuel P L) (E₂.restartLoopM fuel P L) := by
    intro fuel
    induction fuel with
    | zero => intro C' P L; exact HEq.rfl
    | succ f ih =>
      intro C' P L
      rw [restartLoopM, restartLoopM]
      refine hstep P L _ _ fun P' L₁ L₂ hL => ?_
      obtain rfl := eq_of_heq hL
      exact ih P' L₁
  show HEq E₁.executeDivisionM E₂.executeDivisionM
  unfold executeDivisionM
  refine bind_heq ?_ ?_ ?_ fun zR zR' hz => ?_
  · rfl
  · rfl
  · exact HEq.rfl
  obtain rfl := eq_of_heq hz
  refine bind_heq ?_ ?_ ?_ fun base base' hb => ?_
  · rfl
  · rfl
  · exact HEq.rfl
  obtain rfl := eq_of_heq hb
  refine bind_heq ?_ ?_ ?_ fun res res' hres => ?_
  · rfl
  · rfl
  · exact HEq.rfl
  obtain rfl := eq_of_heq hres
  cases res with
  | success cc => exact HEq.rfl
  | overrun P L => exact hloop k P L

end ExecInput

end LeanAlmostCubic.Section2

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

/-! ## The combinatorial data of a plan -/

section Comb

variable (plan : Section4.DivPlanInput n k c)

/-- The old group of buyer `i` in the division input: `1` on side `true`, `0` on side
`false`. -/
def sideGrp (i : Fin k) : ℕ := if plan.side i then 1 else 0

/-- The positive buyers on side `b`. -/
def sideSet (b : Bool) : Finset (Fin k) := plan.pos.filter fun i => plan.side i = b

/-- The side of `C`, the larger of the two positive sides. -/
def bigSide : Bool := decide ((sideSet plan false).card ≤ (sideSet plan true).card)

/-- The group `C`: the positive buyers on the larger side. -/
def cSetOf : Finset (Fin k) := sideSet plan (bigSide plan)

/-- A buyer of `C` (buyer `0` if `C` is empty). -/
noncomputable def cBOf (hk : 0 < k) : Fin k :=
  if h : (cSetOf plan).Nonempty then (cSetOf plan).min' h else ⟨0, hk⟩

/-- What the program checks before it divides: at least two buyers, between one and four cells,
and at least two groups once the null buyers are separated (unless all buyers are null). -/
def DivOK : Prop :=
  2 ≤ k ∧ 1 ≤ c ∧ c ≤ 4 ∧
    (plan.pos.Nonempty → 2 ≤ (univ.image (Section2.sepGroup plan.pos (sideGrp plan))).card)

instance : Decidable (DivOK plan) := by
  unfold DivOK; infer_instance

theorem sideGrp_eq_iff {i i' : Fin k} : sideGrp plan i = sideGrp plan i' ↔ plan.side i = plan.side i' := by
  unfold sideGrp
  cases plan.side i <;> cases plan.side i' <;> simp

theorem mem_cSetOf {i : Fin k} : i ∈ cSetOf plan ↔ i ∈ plan.pos ∧ plan.side i = bigSide plan := by
  simp [cSetOf, sideSet]

theorem card_sideSet_le_cSetOf (b : Bool) : (sideSet plan b).card ≤ (cSetOf plan).card := by
  unfold cSetOf bigSide
  cases b <;> by_cases h : (sideSet plan false).card ≤ (sideSet plan true).card <;> simp [h]
  omega

theorem cBOf_mem (hk : 0 < k) (hne : plan.pos.Nonempty) : cBOf plan hk ∈ cSetOf plan := by
  have hC : (cSetOf plan).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    refine Finset.card_pos.mp (lt_of_lt_of_le ?_ (card_sideSet_le_cSetOf plan (plan.side i)))
    exact Finset.card_pos.mpr ⟨i, by simp [sideSet, hi]⟩
  unfold cBOf
  rw [dite_eq_left hC]
  exact Finset.min'_mem _ _

end Comb

/-! ## The division input of the program -/

theorem one_le_P_scale (k : ℕ) : (1 : ℝ) ≤ (Section2.P_scale k : ℝ) := by
  exact_mod_cast (show 1 ≤ Section2.P_scale k by unfold Section2.P_scale Section2.L_const; omega)

/-- The division input that the program hands to `executeDivisionM`. The program only reads its
positive buyers, its old groups and its matching, which are those of the plan. The real values
are placeholders that make it a valid input. -/
noncomputable def dummyD (plan : Section4.DivPlanInput n k c) (h : DivOK plan) :
    Section2.DivisionInput k c where
  S := 1
  beta := 1
  planRate _ _ := 0
  cellVal i a := if i ∈ plan.pos ∧ (a : ℕ) = 0 then 1 else 0
  preVal _ _ := 0
  openE i ℓ := ℓ = plan.M i
  M₀ := plan.M
  grp₀ := sideGrp plan
  posB := plan.pos
  regime := ⟨h.1, le_rfl, le_rfl, Or.inl (pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _))
    (inv_le_one_of_one_le₀ (one_le_P_scale k)))⟩
  planRate_nonneg _ _ := le_rfl
  planRate_sum _ := by simp
  cellVal_nonneg i a := by split_ifs <;> norm_num
  cellVal_sum i hi := by
    rw [Finset.sum_eq_single (⟨0, h.2.1⟩ : Fin c)]
    · simp [hi]
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · simp
  cellVal_null i hi a := by simp [hi]
  M₀_open _ := rfl
  shortfall_le i _ ℓ hℓ _ := by
    subst hℓ
    have := Section2.tau_pos (le_trans (by norm_num) h.1)
    linarith
  advantage_ge i _ ℓ hℓ hg := by
    subst hℓ
    exact absurd (by rw [Equiv.symm_apply_apply]) hg
  null_favorite i _ ℓ hℓ := by subst hℓ; exact le_rfl
  two_groups := h.2.2.2

/-! ## The data of the division -/

/-- The registers that the program prepares for the division. -/
structure PrepRegs (k c : ℕ) where
  totR : Fin k → Reg
  rawR : Fin c → Fin k → Reg
  valR : Fin c → Fin k → Reg
  preR : Fin k → Fin k → Reg
  xiR : Reg

/-- The data of the division of the group `d` with `plan`, with the division input `D` and the
registers `R`. -/
noncomputable def mkExec (D : Section2.DivisionInput k c) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (hk : 0 < k) (R : PrepRegs k c) :
    Section2.ExecInput n k c where
  D := D
  X₀ := ⟨d.buyer, plan.pos, cSetOf plan, d.readers, R.totR, 0, 0, 0, R.xiR⟩
  Uc := d.bank
  cellCh := plan.cells
  rawR := R.rawR
  valR := R.valR
  labelCh := d.labCh
  openB i ℓ := decide ((i, ℓ) ∈ d.G)
  cB := cBOf plan hk
  SR := plan.SReg
  betaR := plan.betaReg
  planR ℓ a := plan.rateReg a ℓ
  cellR i a := R.valR a i
  preR := R.preR

/-! ## The registers of the division -/

/-- The ratio `x / v_i(U)` for a positive buyer, and `0` for a null one. -/
noncomputable def ratioM (pos : Bool) (rX rTot rZ : Reg) : ProgM n Reg :=
  if pos then emitDiv rX rTot else pure rZ

/-- Buyer `i`'s value of the chart `C` in units of the bank, for a positive buyer, and `0` for a
null one. -/
noncomputable def preRegM (pos : Bool) (C : Chart n) (i : Fin n) (rTot rZ : Reg) :
    ProgM n Reg :=
  if pos then (Section1.totalChartValM C i >>= fun v => emitDiv v rTot) else pure rZ

/-- The scale `λ¹¹ P⁻³` of `ξ = λ η = β λ¹¹ P⁻³`. -/
def xiScaleQ (k : ℕ) : ℚ := Section2.lamQ k ^ 11 * Section2.gamScaleQ k

/-- **The registers of the division.** Every buyer reads her value of the bank and of every cell,
the positive buyers compute their values of the cells and the labels in units of the bank, and we
compute `ξ` from `β`. No query is asked. -/
noncomputable def prepM (d : GroupData n k) (plan : Section4.DivPlanInput n k c) :
    ProgM n (PrepRegs k c) := do
  let totR ← ofFnM k fun i => Section1.totalChartValM d.bank (d.buyer i)
  let zR ← emitConst 0
  let rawR ← ofFnM c fun a => ofFnM k fun i => Section1.totalChartValM (plan.cells a) (d.buyer i)
  let valR ← ofFnM c fun a => ofFnM k fun i =>
    ratioM (decide (i ∈ plan.pos)) (rawR a i) (totR i) zR
  let preR ← ofFnM k fun i => ofFnM k fun ℓ =>
    preRegM (decide (i ∈ plan.pos)) (d.labCh ℓ) (d.buyer i) (totR i) zR
  let xs ← emitConst (xiScaleQ k)
  let xiR ← emitMul xs plan.betaReg
  pure ⟨totR, rawR, valR, preR, xiR⟩

/-- Buyer `i`'s value of `C` in units of the bank, and `0` for a null buyer. -/
noncomputable def ratioV (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (i : Fin k) (C : Chart n) : ℝ :=
  if i ∈ plan.pos then d.vc V regs i C / d.vc V regs i d.bank else 0

/-- What the prepared registers hold. -/
structure PrepPost (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (R : PrepRegs k c) (regs' : List ℝ) : Prop where
  tot : ∀ i, RegIs regs' (R.totR i) (d.vc V regs i d.bank)
  raw : ∀ a i, RegIs regs' (R.rawR a i) (d.vc V regs i (plan.cells a))
  val : ∀ a i, RegIs regs' (R.valR a i) (ratioV V regs d plan i (plan.cells a))
  pre : ∀ i ℓ, RegIs regs' (R.preR i ℓ) (ratioV V regs d plan i (d.labCh ℓ))
  xi : RegIs regs' R.xiR (Section2.xi k (evalReg regs plan.betaReg))

/-- The operations of `prepM`. -/
def prepOps (k c bB lB L : ℕ) : ℕ :=
  k * (bB + 1) + 1 + c * (k * (L + 1)) + c * (k * 1) + k * (k * (lB + 2)) + 2

theorem xi_eq_scale (k : ℕ) (β : ℝ) : Section2.xi k β = ((xiScaleQ k : ℚ) : ℝ) * β := by
  rw [Section2.xi, Section2.eta, Section2.gam_eq_mul_scale, xiScaleQ]
  push_cast
  rw [Section2.lamQ_cast]
  ring

section PrepSpec

variable {V : Fin n → CakeValuation} {regs : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c}

theorem chartVal_spec {C : Chart n} (hC : ChartValid regs V d.readers C) (i : Fin k)
    {regsCur : List ℝ} (hp : regs <+: regsCur) :
    ProgSpec (Section1.totalChartValM C (d.buyer i)) V regsCur 0 (C.length + 1) fun r regs' =>
      RegIs regs' r (d.vc V regs i C) := by
  refine (Section1.totalChartValM_spec (hC.of_isPrefix hp) (d.buyer_mem_readers i)).weaken
    fun r regs' _ h => ⟨h.1, ?_⟩
  rw [h.2, hC.chartSet_of_isPrefix hp]
  rfl

theorem ratioM_spec {pos : Bool} {rX rTot rZ : Reg} {x t : ℝ} {regsCur : List ℝ}
    (hX : RegIs regsCur rX x) (hT : RegIs regsCur rTot t) (hZ : RegIs regsCur rZ 0)
    (ht : pos = true → t ≠ 0) :
    ProgSpec (ratioM pos rX rTot rZ) V regsCur 0 1 fun r regs' =>
      RegIs regs' r (if pos = true then x / t else 0) := by
  unfold ratioM
  cases pos
  · exact ProgSpec.pure_le (by simpa using hZ)
  · simpa using emitDiv_regIs hX hT (ht rfl)

theorem preRegM_spec {pos : Bool} {C : Chart n} (hC : ChartValid regs V d.readers C) (i : Fin k)
    {rTot rZ : Reg} {t : ℝ} {regsCur : List ℝ} (hp : regs <+: regsCur)
    (hT : RegIs regsCur rTot t) (hZ : RegIs regsCur rZ 0) (ht : pos = true → t ≠ 0) :
    ProgSpec (preRegM pos C (d.buyer i) rTot rZ) V regsCur 0 (C.length + 2) fun r regs' =>
      RegIs regs' r (if pos = true then d.vc V regs i C / t else 0) := by
  unfold preRegM
  cases pos
  · exact ProgSpec.pure_le (by simpa using hZ)
  · simp only [ite_true]
    refine Section1.progSpec_bind0 (chartVal_spec hC i hp) (by omega) fun v regs₁ hp₁ hv => ?_
    exact (emitDiv_regIs hv (hT.mono hp₁) (ht rfl)).mono le_rfl (by omega) fun _ _ _ h => h

/-- **The registers of the division**: `prepM` asks no query, uses `prepOps` operations, and
its registers hold the values of `PrepPost`. -/
theorem prepM_spec {bB lB : ℕ} (hd : DivIn V regs d bB lB)
    (hcells : ∀ a, ChartValid regs V d.readers (plan.cells a))
    (hβ : plan.betaReg < regs.length)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank) :
    ProgSpec (prepM d plan) V regs 0 (prepOps k c bB lB (∑ x, (plan.cells x).length))
      (PrepPost V regs d plan) := by
  have hbank := hd.bank_valid
  have hlab := hd.lab_valid
  have hbB : d.bank.length ≤ bB := hd.len.1
  have hlB : ∀ ℓ, (d.labCh ℓ).length ≤ lB := hd.len.2
  have hL : ∀ a, (plan.cells a).length ≤ ∑ x, (plan.cells x).length := fun a =>
    Finset.single_le_sum (f := fun x => (plan.cells x).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have hne : ∀ i, i ∈ plan.pos → d.vc V regs i d.bank ≠ 0 := fun i hi => ((hpos i).1 hi).ne'
  unfold prepM prepOps
  refine Section1.progSpec_bind0 (ofFnM_spec (c := bB + 1)
    (fun i r regs' => RegIs regs' r (d.vc V regs i d.bank)) (fun _ _ _ _ h hr => hr.mono h)
    fun i regsCur hp => (chartVal_spec hbank i hp).mono le_rfl (by omega) fun _ _ _ h => h)
    (by omega) fun totR regs₁ hp₁ htot => ?_
  refine Section1.progSpec_bind0 (emitConst_regIs 0) (by omega) fun zR regs₂ hp₂ hz => ?_
  have hz' : RegIs regs₂ zR 0 := by simpa using hz
  refine Section1.progSpec_bind0 (ofFnM_spec (c := k * (∑ x, (plan.cells x).length + 1))
    (fun a r regs' => ∀ i, RegIs regs' (r i) (d.vc V regs i (plan.cells a)))
    (fun _ (b : Fin k → Reg) _ _ h hr i => RegIs.mono (r := b i) h (hr i)) fun a regsCur hp =>
      ofFnM_spec (c := ∑ x, (plan.cells x).length + 1)
        (fun i r regs' => RegIs regs' r (d.vc V regs i (plan.cells a)))
        (fun _ _ _ _ h hr => hr.mono h) fun i regsCur' hp' =>
          (chartVal_spec (hcells a) i ((hp₁.trans hp₂).trans (hp.trans hp'))).mono le_rfl
            (by have := hL a; omega) fun _ _ _ h => h)
    (by omega) fun rawR regs₃ hp₃ hraw => ?_
  have htot₃ : ∀ i, RegIs regs₃ (totR i) (d.vc V regs i d.bank) := fun i =>
    (htot i).mono (hp₂.trans hp₃)
  refine Section1.progSpec_bind0 (ofFnM_spec (c := k * 1)
    (fun a r regs' => ∀ i, RegIs regs' (r i) (ratioV V regs d plan i (plan.cells a)))
    (fun _ (b : Fin k → Reg) _ _ h hr i => RegIs.mono (r := b i) h (hr i)) fun a regsCur hp =>
      ofFnM_spec (c := 1)
        (fun i r regs' => RegIs regs' r (ratioV V regs d plan i (plan.cells a)))
        (fun _ _ _ _ h hr => hr.mono h) fun i regsCur' hp' => ?_)
    (by omega) fun valR regs₄ hp₄ hval => ?_
  · refine (ratioM_spec ((hraw a i).mono (hp.trans hp')) ((htot₃ i).mono (hp.trans hp'))
      (hz'.mono (hp₃.trans (hp.trans hp'))) fun h => hne i (by simpa using h)).weaken
      fun r regs' _ hr => ?_
    unfold ratioV
    by_cases hi : i ∈ plan.pos <;> simpa [hi] using hr
  have htot₄ : ∀ i, RegIs regs₄ (totR i) (d.vc V regs i d.bank) := fun i =>
    (htot₃ i).mono hp₄
  refine Section1.progSpec_bind0 (ofFnM_spec (c := k * (lB + 2))
    (fun i r regs' => ∀ ℓ, RegIs regs' (r ℓ) (ratioV V regs d plan i (d.labCh ℓ)))
    (fun _ (b : Fin k → Reg) _ _ h hr ℓ => RegIs.mono (r := b ℓ) h (hr ℓ)) fun i regsCur hp =>
      ofFnM_spec (c := lB + 2)
        (fun ℓ r regs' => RegIs regs' r (ratioV V regs d plan i (d.labCh ℓ)))
        (fun _ _ _ _ h hr => hr.mono h) fun ℓ regsCur' hp' => ?_)
    (by omega) fun preR regs₅ hp₅ hpre => ?_
  · refine ((preRegM_spec (hlab ℓ) i
      ((((hp₁.trans hp₂).trans hp₃).trans hp₄).trans (hp.trans hp'))
      ((htot₄ i).mono (hp.trans hp')) (hz'.mono ((hp₃.trans hp₄).trans (hp.trans hp')))
      fun h => hne i (by simpa using h)).mono le_rfl (by have := hlB ℓ; omega)
      fun _ _ _ h => h).weaken fun r regs' _ hr => ?_
    unfold ratioV
    by_cases hi : i ∈ plan.pos <;> simpa [hi] using hr
  refine Section1.progSpec_bind0 (emitConst_regIs (xiScaleQ k)) (by omega) fun xs regs₆ hp₆ hxs => ?_
  have hp₀₅ : regs <+: regs₅ := (((hp₁.trans hp₂).trans hp₃).trans hp₄).trans hp₅
  have hβ₆ : RegIs regs₆ plan.betaReg (evalReg regs plan.betaReg) :=
    RegIs.mono (hp₀₅.trans hp₆) (show RegIs regs plan.betaReg _ from ⟨hβ, rfl⟩)
  refine Section1.progSpec_bind0 (emitMul_regIs hxs hβ₆) (by omega) fun xiR regs₇ hp₇ hxi => ?_
  refine ProgSpec.pure_le ⟨fun i => (htot₄ i).mono ((hp₅.trans hp₆).trans hp₇),
    fun a i => (hraw a i).mono (((hp₄.trans hp₅).trans hp₆).trans hp₇),
    fun a i => (hval a i).mono ((hp₅.trans hp₆).trans hp₇),
    fun i ℓ => (hpre i ℓ).mono (hp₆.trans hp₇), ?_⟩
  rw [xi_eq_scale]
  exact hxi

end PrepSpec

end LeanAlmostCubic.Section5.DivBridge

/-! ## The true division input of a valid plan -/

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

section TrueD

variable {V : Fin n → CakeValuation} {regs : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c}

theorem tau_eq (k : ℕ) : Section4.tau k = Section2.tau k := rfl

/-- For a buyer who values the bank as in the plan, `ratioV` is the value in units of the bank. -/
theorem ratioV_eq_unitVal (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank) (i : Fin k)
    (X : Chart n) :
    ratioV V regs d plan i X =
      Section4.unitVal V d.buyer (chartSet regs d.bank) (chartSet regs X) i := by
  unfold ratioV Section4.unitVal
  by_cases hi : i ∈ plan.pos
  · rw [ite_eq_left hi]; rfl
  · rw [ite_eq_right hi]
    have h0 : (V (d.buyer i)).val (chartSet regs d.bank) = 0 :=
      le_antisymm (not_lt.mp fun h => hi ((hpos i).mpr h)) ((V _).val_nonneg _)
    rw [h0, div_zero]

theorem ratioV_nonneg (i : Fin k) (X : Chart n) : 0 ≤ ratioV V regs d plan i X := by
  unfold ratioV GroupData.vc
  split_ifs
  · exact div_nonneg ((V _).val_nonneg _) ((V _).val_nonneg _)
  · exact le_rfl

theorem ratioV_null {i : Fin k} (hi : i ∉ plan.pos) (X : Chart n) :
    ratioV V regs d plan i X = 0 := by
  simp [ratioV, hi]

/-- **The true division input** of a valid plan: the unspent rate `S`, the margin `β`, the rates
of the plan, and the values of the cells and the labels in units of the bank. -/
noncomputable def trueD (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (S β : ℝ) (hM : plan.M = d.M)
    (hopen : ∀ a, (a, d.M a) ∈ d.G) (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank)
    (hv : plan.Valid regs V d.buyer (chartSet regs d.bank) (fun a b => (a, b) ∈ d.G)
      (d.preTable V regs) S β)
    (hreg : Section2.ValidDivRegime k S β) : Section2.DivisionInput k c where
  S := S
  beta := β
  planRate ℓ a := evalReg regs (plan.rateReg a ℓ)
  cellVal i a := ratioV V regs d plan i (plan.cells a)
  preVal i ℓ := ratioV V regs d plan i (d.labCh ℓ)
  openE i ℓ := (i, ℓ) ∈ d.G
  M₀ := plan.M
  grp₀ := sideGrp plan
  posB := plan.pos
  regime := hreg
  planRate_nonneg ℓ a := hv.split.rate_nonneg a ℓ
  planRate_sum a := hv.split.unspent a
  cellVal_nonneg i a := ratioV_nonneg i _
  cellVal_sum i hi := by
    rw [← hv.split.cell_sum i hi]
    exact Finset.sum_congr rfl fun a _ => ratioV_eq_unitVal hpos i _
  cellVal_null i hi a := ratioV_null hi _
  M₀_open i := by rw [hM]; exact hopen i
  shortfall_le i hi ℓ ho hg := by
    have h := hv.split.within i hi ℓ ho ((sideGrp_eq_iff plan).mp hg)
    unfold Section4.plannedVal at h
    unfold Section2.plannedVal
    simp only [← ratioV_eq_unitVal hpos, GroupData.preTable, unitTable] at h
    rw [tau_eq] at h
    have e : ∀ j : Fin k, ∑ a, evalReg regs (plan.rateReg a j) * ratioV V regs d plan i (plan.cells a) =
        ∑ a, ratioV V regs d plan i (plan.cells a) * evalReg regs (plan.rateReg a j) :=
      fun j => Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e, e]
    linarith
  advantage_ge i hi ℓ ho hg := by
    have h := hv.split.across i hi ℓ ho fun h' => hg ((sideGrp_eq_iff plan).mpr h')
    unfold Section4.plannedVal at h
    unfold Section2.plannedVal
    simp only [← ratioV_eq_unitVal hpos, GroupData.preTable, unitTable] at h
    have e : ∀ j : Fin k, ∑ a, evalReg regs (plan.rateReg a j) * ratioV V regs d plan i (plan.cells a) =
        ∑ a, ratioV V regs d plan i (plan.cells a) * evalReg regs (plan.rateReg a j) :=
      fun j => Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e, e]
    linarith
  null_favorite i hi ℓ _ := by rw [ratioV_null hi, ratioV_null hi]
  two_groups _ := by
    obtain ⟨i, hi, i', hi'⟩ := hv.split.two_groups
    have hne : Section2.sepGroup plan.pos (sideGrp plan) i ≠
        Section2.sepGroup plan.pos (sideGrp plan) i' := by
      unfold Section2.sepGroup
      rcases hi' with hi' | ⟨hi', hs⟩
      · simp [hi, hi']
      · simp only [hi, hi', ite_true, ne_eq, Nat.add_right_cancel_iff]
        exact fun h => hs ((sideGrp_eq_iff plan).mp h).symm
    calc 2 = ({Section2.sepGroup plan.pos (sideGrp plan) i,
          Section2.sepGroup plan.pos (sideGrp plan) i'} : Finset ℕ).card := (card_pair hne).symm
      _ ≤ _ := Finset.card_le_card (by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _))

end TrueD

/-! ## The facts of the division -/

section Facts

variable {V : Fin n → CakeValuation} {regs regs₁ : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ}

theorem divOK_of (hd : DivIn V regs d bB lB) (hplan : PlanOK V regs d plan) : DivOK plan := by
  obtain ⟨S, β, hv, hreg⟩ := hplan.valid
  have hc : 1 ≤ c := by
    obtain ⟨i, hi, -⟩ := hv.split.two_groups
    have := hv.split.cell_sum i hi
    by_contra h
    have h0 : c = 0 := by omega
    subst h0
    simp at this
  have hk := hd.two_le
  refine ⟨hk, hc, hplan.c_le, fun _ => ?_⟩
  have hcount := (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg).two_groups
  exact hcount ⟨_, hv.split.two_groups.choose_spec.1⟩

/-- **The facts of the division.** Started in a register file `regs₁` that extends `regs` and
holds the prepared registers `R`, the data of the division with the true division input satisfy
`Facts` and `LabelFacts`. -/
theorem facts_true (hd : DivIn V regs d bB lB) (hplan : PlanOK V regs d plan) {S β : ℝ}
    (hv : plan.Valid regs V d.buyer (chartSet regs d.bank) (fun a b => (a, b) ∈ d.G)
      (d.preTable V regs) S β)
    (hreg : Section2.ValidDivRegime k S β) (hk : 0 < k) {R : PrepRegs k c}
    (hp : regs <+: regs₁) (hR : PrepPost V regs d plan R regs₁) :
    (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan hk
        R).Facts V regs₁ ∧
      (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan hk
        R).LabelFacts V regs₁ := by
  have hpos := hplan.pos_iff
  have hU := hd.bank_valid
  have hUs : chartSet regs₁ d.bank = chartSet regs d.bank := hU.chartSet_of_isPrefix hp
  have hcs : ∀ a, chartSet regs₁ (plan.cells a) = chartSet regs (plan.cells a) := fun a =>
    (hv.cells_valid a).chartSet_of_isPrefix hp
  have hls : ∀ ℓ, chartSet regs₁ (d.labCh ℓ) = chartSet regs (d.labCh ℓ) := fun ℓ =>
    (hd.lab_valid ℓ).chartSet_of_isPrefix hp
  have hne : (plan.pos).Nonempty := ⟨_, hv.split.two_groups.choose_spec.1⟩
  have hcB := cBOf_mem plan hk hne
  have hnval : ∀ i (X : Chart n), chartSet regs₁ X = chartSet regs X →
      Section2.nval V ⟨d.buyer, plan.pos, cSetOf plan, d.readers, R.totR, 0, 0, 0, R.xiR⟩
        (chartSet regs₁ d.bank) i (chartSet regs₁ X) = ratioV V regs d plan i X := by
    intro i X hX
    unfold Section2.nval ratioV GroupData.vc
    rw [hX, hUs]
  refine ⟨{ posB_eq := rfl
            C_iff := fun i => ?_
            cB_mem := hcB
            S_reg := hv.S_holds.mono hp
            beta_reg := hv.beta_holds.mono hp
            plan_reg := fun ℓ a => RegIs.mono hp ⟨hv.rate_lt a ℓ, rfl⟩
            cell_reg := fun i a => hR.val a i
            pre_reg := fun i ℓ => hR.pre i ℓ
            open_iff := fun i ℓ => by
              show (i, ℓ) ∈ d.G ↔ decide ((i, ℓ) ∈ d.G) = true
              simp
            U_valid := hU.of_isPrefix hp
            tot_pos := fun i hi => by
              show 0 < (V (d.buyer i)).val (chartSet regs₁ d.bank)
              rw [hUs]; exact (hpos i).mp hi
            readers := fun i _ => d.buyer_mem_readers i
            readers_card := Section4.card_grpSet_le _
            xi_reg := ?_
            cell_valid := fun a => (hv.cells_valid a).of_isPrefix hp
            cell_disj := fun a a' hne => by
              show Disjoint (chartSet regs₁ (plan.cells a)) (chartSet regs₁ (plan.cells a'))
              rw [hcs, hcs]; exact hv.cells_disjoint a a' hne
            cell_cover := ?_
            cell_raw := fun a i _ => by
              show RegIs regs₁ (R.rawR a i) ((V (d.buyer i)).val (chartSet regs₁ (plan.cells a)))
              rw [hcs]
              exact hR.raw a i
            cell_val := fun a i =>
              (congrArg (RegIs regs₁ (R.valR a i)) (hnval i _ (hcs a))).mpr (hR.val a i)
            cellVal_eq := fun i a => (hnval i _ (hcs a)).symm
            m₀_le := hplan.c_le }, ?_⟩
  · rw [mem_cSetOf] at hcB
    show i ∈ cSetOf plan ↔ i ∈ plan.pos ∧ sideGrp plan i = sideGrp plan (cBOf plan hk)
    rw [mem_cSetOf, sideGrp_eq_iff, hcB.2]
  · have := hR.xi
    rw [hv.beta_holds.2] at this
    exact this
  · show (⋃ a, chartSet regs₁ (plan.cells a)) = chartSet regs₁ d.bank
    ext x
    rw [hUs, Set.mem_iUnion]
    simp only [hcs]
    exact ((hv.cells_cover x).trans Iff.rfl).symm
  · refine ⟨fun ℓ => (hd.lab_valid ℓ).of_isPrefix hp,
      fun ℓ ℓ' hne => by
        show Disjoint (chartSet regs₁ (d.labCh ℓ)) (chartSet regs₁ (d.labCh ℓ'))
        rw [hls, hls]; exact hd.lab_disj ℓ ℓ' hne,
      fun ℓ => by
        show Disjoint (chartSet regs₁ (d.labCh ℓ)) (chartSet regs₁ d.bank)
        rw [hls, hUs]; exact hd.lab_bank ℓ, fun i hi ℓ => ?_⟩
    have hi' : i ∈ plan.pos := hi
    show ratioV V regs d plan i (d.labCh ℓ) =
      (V (d.buyer i)).val (chartSet regs₁ (d.labCh ℓ)) / (V (d.buyer i)).val (chartSet regs₁ d.bank)
    unfold ratioV GroupData.vc
    rw [ite_eq_left hi', hls, hUs]

end Facts

end LeanAlmostCubic.Section5.DivBridge

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k g : ℕ}

/-! ## The children of a division -/

section Children

/-- The buyers of group `t`. -/
def grpBuyers (grpI : Fin k → Fin g) (t : Fin g) : Finset (Fin k) := univ.filter fun i => grpI i = t

/-- The buyers of group `t`, in increasing order. -/
def grpEmb (grpI : Fin k → Fin g) (t : Fin g) : Fin (grpBuyers grpI t).card ↪ Fin k :=
  ((grpBuyers grpI t).orderEmbOfFin rfl).toEmbedding

theorem grpI_grpEmb (grpI : Fin k → Fin g) (t : Fin g) (a : Fin (grpBuyers grpI t).card) :
    grpI (grpEmb grpI t a) = t :=
  (Finset.mem_filter.mp ((grpBuyers grpI t).orderEmbOfFin_mem rfl a)).2

theorem exists_grpEmb (grpI : Fin k → Fin g) {t : Fin g} {i : Fin k} (hi : grpI i = t) :
    ∃ a, grpEmb grpI t a = i := by
  have : i ∈ Set.range ((grpBuyers grpI t).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; simpa [grpBuyers] using hi
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

/-- The child of group `t`: its buyers are the buyers of the group, buyer `i` holds label
`lam i` with the chart `labChart i`, the child bank is `bankCh t`, and `pres` is its prescribed
plan, if any. -/
abbrev mkChild (grpI : Fin k → Fin g) (lam : Fin k ↪ Fin k) (labChart : Fin k → Chart n)
    (bankCh : Fin g → Chart n) (t : Fin g)
    (pres : Option (Section4.DivPlanInput n (grpBuyers grpI t).card 1)) : DivChild n k where
  k' := (grpBuyers grpI t).card
  eB := grpEmb grpI t
  eL := (grpEmb grpI t).trans lam
  labCh b := labChart (grpEmb grpI t b)
  bank := bankCh t
  M := Equiv.refl _
  pres := pres

/-- The children of all groups. -/
def mkChildren (grpI : Fin k → Fin g) (lam : Fin k ↪ Fin k) (labChart : Fin k → Chart n)
    (bankCh : Fin g → Chart n)
    (pres : (t : Fin g) → Option (Section4.DivPlanInput n (grpBuyers grpI t).card 1)) :
    List (DivChild n k) :=
  List.ofFn fun t => mkChild grpI lam labChart bankCh t (pres t)

/-- The facts about the new labels and banks from which `DivPost` follows. Buyer `i` holds the
new label `lam i`, whose new chart is `labChart i`, and group `t` gets the child bank
`bankCh t`. -/
structure ChildFacts (V : Fin n → CakeValuation) (regs regs' : List ℝ) (d : GroupData n k)
    (grpI : Fin k → Fin g) (lam : Fin k ↪ Fin k) (labChart : Fin k → Chart n)
    (bankCh : Fin g → Chart n) : Prop where
  pre : regs <+: regs'
  grp_ne : ∀ t, ∃ i, grpI i = t
  M_open : ∀ i, (i, lam i) ∈ d.G
  lab_valid : ∀ i, ChartValid regs' V d.readers (labChart i)
  bank_valid : ∀ t, ChartValid regs' V d.readers (bankCh t)
  lab_ge : ∀ i, chartSet regs (d.labCh (lam i)) ⊆ chartSet regs' (labChart i)
  lab_le : ∀ i, chartSet regs' (labChart i) ⊆ chartSet regs (d.labCh (lam i)) ∪ chartSet regs d.bank
  lab_disj : ∀ i i', i ≠ i' →
    Disjoint (chartSet regs' (labChart i)) (chartSet regs' (labChart i'))
  bank_le : ∀ t, chartSet regs' (bankCh t) ⊆ chartSet regs d.bank
  bank_disj : ∀ t t', t ≠ t' → Disjoint (chartSet regs' (bankCh t)) (chartSet regs' (bankCh t'))
  bank_lab : ∀ t i, Disjoint (chartSet regs' (bankCh t)) (chartSet regs' (labChart i))
  cover : chartSet regs d.bank ⊆
    (⋃ i, chartSet regs' (labChart i)) ∪ ⋃ t, chartSet regs' (bankCh t)
  cross : ∀ i i', grpI i' ≠ grpI i → (i, lam i') ∈ d.G →
    d.vc V regs' i (labChart i') + d.vc V regs' i (bankCh (grpI i')) ≤ d.vc V regs' i (labChart i)
  pos_or_null : ∀ t, (∀ i, grpI i = t → 0 < d.vc V regs' i (bankCh t)) ∨
    (∀ i, grpI i = t → d.vc V regs' i (bankCh t) = 0)
  entry : ∀ i i', grpI i' = grpI i → (i, lam i') ∈ d.G →
    d.vc V regs' i (labChart i') - d.vc V regs' i (labChart i) ≤
      Section2.tau (grpBuyers grpI (grpI i)).card * d.vc V regs' i (bankCh (grpI i))

variable {grpI : Fin k → Fin g} {lam : Fin k ↪ Fin k} {labChart : Fin k → Chart n}
  {bankCh : Fin g → Chart n}
  {pres : (t : Fin g) → Option (Section4.DivPlanInput n (grpBuyers grpI t).card 1)}

theorem mem_mkChildren {ch : DivChild n k} :
    ch ∈ mkChildren grpI lam labChart bankCh pres ↔
      ∃ t, mkChild grpI lam labChart bankCh t (pres t) = ch :=
  List.mem_ofFn

theorem mkChild_mem (t : Fin g) :
    mkChild grpI lam labChart bankCh t (pres t) ∈ mkChildren grpI lam labChart bankCh pres :=
  mem_mkChildren.mpr ⟨t, rfl⟩

/-- **`DivPost` from the facts of the children.** -/
theorem divPost_of_facts {c : ℕ} {V : Fin n → CakeValuation} {regs regs' : List ℝ}
    {d : GroupData n k} {plan : Section4.DivPlanInput n k c} {lB L Δ : ℕ} {kind : DivKind}
    {s : ℕ} (h : ChildFacts V regs regs' d grpI lam labChart bankCh)
    (hs1 : 1 ≤ s) (hsk : s + 1 ≤ k) (hlt : ∀ t, (grpBuyers grpI t).card < k)
    (hgap : ∀ t, (∀ i, grpI i = t → 0 < d.vc V regs' i (bankCh t)) →
      (grpBuyers grpI t).card + s ≤ k)
    (hside : plan.pos = univ → ∃ b : Bool, (univ.filter fun i => plan.side i = b).card ≤ s)
    (hfirst : kind = .first → ∀ t, pres t = none)
    (hrestart : ∀ u, kind = .restart u → (∃ t, (pres t).isSome) ∧
      ∀ t q, pres t = some q →
        PresOK V regs' ((mkChild grpI lam labChart bankCh t (pres t)).data d) q k u)
    (hbank_len : ∀ t, (bankCh t).length ≤ L + Δ)
    (hlab_len : ∀ i, (labChart i).length ≤ lB + 3 * (L + Δ)) :
    DivPost V regs regs' d plan lB L Δ ⟨mkChildren grpI lam labChart bankCh pres, kind, s⟩ := by
  have hmem := fun {ch : DivChild n k} => (mem_mkChildren (grpI := grpI) (lam := lam)
    (labChart := labChart) (bankCh := bankCh) (pres := pres) (ch := ch))
  refine
    { pre := h.pre
      one_le := ?_
      buyer_cover := ?_
      buyer_pw := ?_
      lab_cover := ?_
      lab_pw := ?_
      M_open := ?_
      lab_valid := ?_
      bank_valid := ?_
      lab_ge := ?_
      lab_le := ?_
      lab_disj := ?_
      bank_le := ?_
      bank_pw := ?_
      bank_lab := ?_
      cover := ?_
      cross := ?_
      pos_or_null := ?_
      entry := ?_
      size_lt := ?_
      s_pos := hs1
      s_le := hsk
      gap := ?_
      side_le := hside
      first_pres := ?_
      restart_pres := ?_
      bank_len := ?_
      lab_len := ?_ }
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    obtain ⟨i, hi⟩ := h.grp_ne t
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · intro a
    obtain ⟨a', ha'⟩ := exists_grpEmb grpI (rfl : grpI a = grpI a)
    exact ⟨_, mkChild_mem (grpI a), a', ha'⟩
  · refine List.pairwise_ofFn.mpr fun t t' htt a a' heq => ?_
    have h1 := grpI_grpEmb grpI t a
    have h2 := grpI_grpEmb grpI t' a'
    exact (ne_of_lt htt) (h1.symm.trans ((congrArg grpI heq).trans h2))
  · intro b
    obtain ⟨i, rfl⟩ := ((Finite.injective_iff_surjective).mp lam.injective) b
    obtain ⟨a', ha'⟩ := exists_grpEmb grpI (rfl : grpI i = grpI i)
    exact ⟨_, mkChild_mem (grpI i), a', by
      show lam (grpEmb grpI (grpI i) a') = lam i
      rw [ha']⟩
  · refine List.pairwise_ofFn.mpr fun t t' htt b b' heq => ?_
    have heq' : grpEmb grpI t b = grpEmb grpI t' b' := lam.injective heq
    have h1 := grpI_grpEmb grpI t b
    have h2 := grpI_grpEmb grpI t' b'
    exact (ne_of_lt htt) (h1.symm.trans ((congrArg grpI heq').trans h2))
  · rintro _ hch a
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.M_open _
  · rintro _ hch b
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.lab_valid _
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.bank_valid t
  · rintro _ hch b
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.lab_ge _
  · rintro _ hch b
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.lab_le _
  · rintro _ hch _ hch' b b' hne
    obtain ⟨t, rfl⟩ := hmem.mp hch
    obtain ⟨t', rfl⟩ := hmem.mp hch'
    exact h.lab_disj _ _ fun heq => hne (by
      show lam (grpEmb grpI t b) = lam (grpEmb grpI t' b')
      rw [heq])
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact h.bank_le t
  · exact List.pairwise_ofFn.mpr fun t t' htt => h.bank_disj t t' (ne_of_lt htt)
  · rintro _ hch _ hch' b
    obtain ⟨t, rfl⟩ := hmem.mp hch
    obtain ⟨t', rfl⟩ := hmem.mp hch'
    exact h.bank_lab t _
  · intro x hx
    rcases h.cover hx with hx | hx
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a', ha'⟩ := exists_grpEmb grpI (rfl : grpI i = grpI i)
      refine Or.inl (Set.mem_iUnion₂.mpr ⟨_, mkChild_mem (grpI i), Set.mem_iUnion.mpr ⟨a', ?_⟩⟩)
      simpa [mkChild, ha'] using hi
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, mkChild_mem t, ht⟩)
  · rintro _ hch _ hch' a b' hG hne
    obtain ⟨t, rfl⟩ := hmem.mp hch
    obtain ⟨t', rfl⟩ := hmem.mp hch'
    have hgi := grpI_grpEmb grpI t a
    have hgi' := grpI_grpEmb grpI t' b'
    have hgrp : grpI (grpEmb grpI t' b') ≠ grpI (grpEmb grpI t a) := by
      intro heq
      rw [hgi] at heq
      obtain ⟨b, hb⟩ := exists_grpEmb grpI heq
      exact hne b (by
        show lam (grpEmb grpI t b) = lam (grpEmb grpI t' b')
        rw [hb])
    have := h.cross _ _ hgrp hG
    rw [hgi'] at this
    exact this
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    rcases h.pos_or_null t with hp | hp
    · exact Or.inl fun a => hp _ (grpI_grpEmb grpI t a)
    · exact Or.inr fun a => hp _ (grpI_grpEmb grpI t a)
  · rintro _ hch a b hG
    obtain ⟨t, rfl⟩ := hmem.mp hch
    have hgi := grpI_grpEmb grpI t a
    have hgi' := grpI_grpEmb grpI t b
    have := h.entry _ _ (hgi'.trans hgi.symm) hG
    rw [hgi] at this
    exact this
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact hlt t
  · rintro _ hch hpos
    obtain ⟨t, rfl⟩ := hmem.mp hch
    refine hgap t fun i hi => ?_
    obtain ⟨a, rfl⟩ := exists_grpEmb grpI hi
    exact hpos a
  · rintro hk _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact hfirst hk t
  · intro u hu
    obtain ⟨⟨t, ht⟩, hall⟩ := hrestart u hu
    refine ⟨⟨_, mkChild_mem t, ht⟩, ?_⟩
    rintro _ hch q hq
    obtain ⟨t', rfl⟩ := hmem.mp hch
    exact hall t' q hq
  · rintro _ hch
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact hbank_len t
  · rintro _ hch b
    obtain ⟨t, rfl⟩ := hmem.mp hch
    exact hlab_len _

end Children

end LeanAlmostCubic.Section5.DivBridge

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

/-! ## The groups of a division -/

section Groups

variable (E : Section2.ExecInput n k c)

theorem grpIdx_surj (t : Fin E.g) : ∃ i, E.grpIdx i = t := by
  have hx := ((E.D.groupSet.orderIsoOfFin rfl) t).2
  unfold Section2.DivisionInput.groupSet at hx
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
  refine ⟨i, ?_⟩
  have h1 : (⟨Section2.sepGroup E.D.posB E.D.grp₀ i, Finset.mem_image_of_mem _ (mem_univ i)⟩ :
      E.D.groupSet) = (E.D.groupSet.orderIsoOfFin rfl) t := Subtype.ext hi
  show (E.D.groupSet.orderIsoOfFin rfl).symm _ = t
  rw [h1]
  exact (E.D.groupSet.orderIsoOfFin rfl).symm_apply_apply t

theorem mem_posB_of_grpIdx {i i' : Fin k} (hi : i ∈ E.D.posB) (h : E.grpIdx i' = E.grpIdx i) :
    i' ∈ E.D.posB := by
  have := (E.grpIdx_eq_iff).mp h
  by_contra hi'
  simp [Section2.sepGroup, hi, hi'] at this

theorem not_mem_posB_of_grpIdx {i i' : Fin k} (hi : i ∉ E.D.posB) (h : E.grpIdx i' = E.grpIdx i) :
    i' ∉ E.D.posB := fun hi' => hi (mem_posB_of_grpIdx E hi' h.symm)

theorem grpBuyers_pos {i : Fin k} (hi : i ∈ E.D.posB) :
    grpBuyers E.grpIdx (E.grpIdx i) = E.D.posB.filter fun i' => E.D.grp₀ i' = E.D.grp₀ i := by
  ext i'
  simp only [grpBuyers, mem_filter, mem_univ, true_and, E.grpIdx_eq_iff]
  constructor
  · intro h
    have hi' : i' ∈ E.D.posB := by
      by_contra hi'
      simp [Section2.sepGroup, hi, hi'] at h
    simp only [Section2.sepGroup, hi, hi', ite_true, Nat.add_right_cancel_iff] at h
    exact ⟨hi', h⟩
  · rintro ⟨hi', h⟩
    simp [Section2.sepGroup, hi, hi', h]

theorem card_grpBuyers_lt (h2 : 2 ≤ E.g) (t : Fin E.g) : (grpBuyers E.grpIdx t).card < k := by
  by_contra hlt
  have hall : ∀ i, E.grpIdx i = t := by
    have hle : (grpBuyers E.grpIdx t).card ≤ k := (card_le_univ _).trans (by simp)
    have heq : grpBuyers E.grpIdx t = univ :=
      Finset.eq_univ_of_card _ (by simp; omega)
    intro i
    have := heq ▸ mem_univ i
    simpa [grpBuyers] using this
  obtain ⟨t', ht'⟩ : ∃ t' : Fin E.g, t' ≠ t := by
    by_cases h0 : (t : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  obtain ⟨i, hi⟩ := grpIdx_surj E t'
  exact ht' (hi.symm.trans (hall i))

theorem two_le_g (hne : E.D.posB.Nonempty) : 2 ≤ E.g := E.D.two_groups hne

end Groups

/-! ## Values of null buyers -/

section Null

variable {V : Fin n → CakeValuation} {regs regs' : List ℝ} {d : GroupData n k}

/-- A buyer who values the bank at `0` values a chart between a label and the label with part of
the bank as the label. -/
theorem val_null {i : Fin k} (h0 : d.vc V regs i d.bank = 0) {X L U : Set ℝ}
    (hU : U = chartSet regs d.bank) (hLX : L ⊆ X) (hXL : X ⊆ L ∪ U) :
    (V (d.buyer i)).val X = (V (d.buyer i)).val L := by
  subst hU
  refine le_antisymm ?_ ((V _).val_mono hLX)
  calc (V (d.buyer i)).val X ≤ (V (d.buyer i)).val (L ∪ chartSet regs d.bank) := (V _).val_mono hXL
    _ ≤ (V (d.buyer i)).val L + (V (d.buyer i)).val (chartSet regs d.bank) :=
        MeasureTheory.measureReal_union_le _ _
    _ = _ := by rw [show (V (d.buyer i)).val (chartSet regs d.bank) = 0 from h0, add_zero]

theorem val_null_bank {i : Fin k} (h0 : d.vc V regs i d.bank = 0) {X : Set ℝ}
    (hX : X ⊆ chartSet regs d.bank) : (V (d.buyer i)).val X = 0 :=
  le_antisymm (((V _).val_mono hX).trans (le_of_eq h0)) ((V _).val_nonneg _)

end Null

/-! ## The children after a first-attempt success -/

section First

variable {V : Fin n → CakeValuation} {regs regs₁ regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ} {D : Section2.DivisionInput k c}
  {hk : 0 < k} {R : PrepRegs k c}

/-- **The children after a first-attempt success**: each group of the division becomes a child,
buyer `i` holds the base label `M₁ i` with its rounded base grant, and each group keeps its rounded
bank. -/
theorem first_childFacts (hd : DivIn V regs d bB lB)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank)
    (hDpos : D.posB = plan.pos) (hDM : D.M₀ = d.M)
    (hDopen : ∀ i ℓ, D.openE i ℓ ↔ (i, ℓ) ∈ d.G)
    (hp₁ : regs <+: regs₁)
    {M₁ : Equiv.Perm (Fin k)} {cc : Fin (k + (mkExec D d plan hk R).g) → Chart n}
    (hpre : regs₁ <+: regs')
    (hFP : (mkExec D d plan hk R).FirstPost V regs₁ M₁ cc regs')
    (hFO : (mkExec D d plan hk R).FirstOutput V regs₁ M₁ cc regs') :
    ChildFacts V regs regs' d (mkExec D d plan hk R).grpIdx M₁.toEmbedding
      (fun i => (mkExec D d plan hk R).firstLabel cc (M₁ i))
      ((mkExec D d plan hk R).firstBank cc) := by
  obtain ⟨Rm, hRM, -, -, hcc, -, -⟩ := hFP
  have hp : regs <+: regs' := hp₁.trans hpre
  have hU₁ : chartSet regs₁ d.bank = chartSet regs d.bank := hd.bank_valid.chartSet_of_isPrefix hp₁
  have hls : ∀ ℓ, chartSet regs' (d.labCh ℓ) = chartSet regs (d.labCh ℓ) := fun ℓ =>
    (hd.lab_valid ℓ).chartSet_of_isPrefix hp
  have hccU : ∀ x, chartSet regs' (cc x) ⊆ chartSet regs d.bank := fun x => by
    rw [← hU₁]
    have : chartSet regs₁ (mkExec D d plan hk R).Uc = chartSet regs₁ d.bank := rfl
    rw [← this, ← hcc]
    exact Set.subset_iUnion (fun x => chartSet regs' (cc x)) x
  have hlabset : ∀ ℓ, chartSet regs' ((mkExec D d plan hk R).firstLabel cc ℓ) =
      chartSet regs (d.labCh ℓ) ∪ chartSet regs' (cc (Fin.castAdd (mkExec D d plan hk R).g ℓ)) := fun ℓ => by
    show chartSet regs' (d.labCh ℓ ++ cc (Fin.castAdd (mkExec D d plan hk R).g ℓ)) = _
    rw [Section1.chartSet_append, hls]
  have hM₁ : ∀ i, M₁ i = Rm.M₁ i := fun i => by rw [hRM]
  have hgrp : ∀ i, (mkExec D d plan hk R).D.labelGroup (M₁ i) = (mkExec D d plan hk R).D.group i := fun i => by
    rw [hM₁]; exact Rm.labelGroup_M₁ i
  have hposE : ∀ i, i ∈ (mkExec D d plan hk R).D.posB ↔ i ∈ plan.pos := fun i => by
    show i ∈ D.posB ↔ _; rw [hDpos]
  -- the null buyers
  have hnull : ∀ i, i ∉ plan.pos → d.vc V regs i d.bank = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hpos i).mpr h)) ((V _).val_nonneg _)
  have hnullLab : ∀ i, i ∉ plan.pos → ∀ ℓ, d.vc V regs' i ((mkExec D d plan hk R).firstLabel cc ℓ) =
      d.vc V regs i (d.labCh ℓ) := fun i hi ℓ => by
    unfold GroupData.vc
    rw [hlabset]
    exact val_null (hnull i hi) rfl Set.subset_union_left
      (Set.union_subset_union_right _ (hccU _))
  have hnullBank : ∀ i, i ∉ plan.pos → ∀ t, d.vc V regs' i ((mkExec D d plan hk R).firstBank cc t) = 0 :=
    fun i hi t => val_null_bank (hnull i hi) (hccU _)
  have hM₁null : ∀ i, i ∉ plan.pos → M₁ i = d.M i := fun i hi => by
    rw [hM₁, Rm.null_fixed i ((hposE i).not.mpr hi)]
    show D.M₀ i = d.M i
    rw [hDM]
  have hopenR : ∀ i ℓ, (mkExec D d plan hk R).D.openE i ℓ ↔ (i, ℓ) ∈ d.G := fun i ℓ => hDopen i ℓ
  refine
    { pre := hp
      grp_ne := grpIdx_surj _
      M_open := fun i => by
        show (i, M₁ i) ∈ d.G
        rw [hM₁]; exact (hopenR _ _).mp (Rm.M₁_open i)
      lab_valid := fun i => hFO.label_valid (M₁ i)
      bank_valid := fun t => hFO.bank_valid t
      lab_ge := fun i => by
        show chartSet regs (d.labCh (M₁ i)) ⊆ _
        rw [hlabset]; exact Set.subset_union_left
      lab_le := fun i => by
        show _ ⊆ chartSet regs (d.labCh (M₁ i)) ∪ _
        rw [hlabset]; exact Set.union_subset_union_right _ (hccU _)
      lab_disj := fun i i' hne => hFO.label_disj _ _ fun h => hne (M₁.injective h)
      bank_le := fun t => hccU _
      bank_disj := fun t t' hne => hFO.bank_disj t t' hne
      bank_lab := fun t i => (hFO.label_bank_disj _ t).symm
      cover := ?_
      cross := ?_
      pos_or_null := ?_
      entry := ?_ }
  · intro x hx
    have hx₁ : x ∈ (⋃ ℓ, chartSet regs₁ ((mkExec D d plan hk R).labelCh ℓ)) ∪
        chartSet regs₁ (mkExec D d plan hk R).Uc :=
      Or.inr (by show x ∈ chartSet regs₁ d.bank; rw [hU₁]; exact hx)
    rw [← hFO.cover] at hx₁
    rcases hx₁ with hx₁ | hx₁
    · obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hx₁
      refine Or.inl (Set.mem_iUnion.mpr ⟨M₁.symm ℓ, ?_⟩)
      simpa using hℓ
    · exact Or.inr hx₁
  · intro i i' hgne hG
    by_cases hi : i ∈ plan.pos
    · have hiE := (hposE i).mpr hi
      have hlg : (mkExec D d plan hk R).D.labelGroup (M₁ i') ≠ (mkExec D d plan hk R).D.group i := by
        rw [hgrp]
        exact fun h => hgne (((mkExec D d plan hk R).grpIdx_eq_iff).mpr h)
      exact (hFO.cross_cover i hiE (M₁ i') ((hopenR _ _).mpr hG) hlg
        ((mkExec D d plan hk R).grpIdx i')).le
    · rw [hnullLab i hi, hnullLab i hi, hnullBank i hi, add_zero, hM₁null i hi]
      exact hd.null_fav i (hnull i hi) _ hG
  · intro t
    by_cases ht : ∃ i, (mkExec D d plan hk R).grpIdx i = t ∧ i ∈ plan.pos
    · obtain ⟨i₀, hi₀, hpos₀⟩ := ht
      refine Or.inl fun i hi => ?_
      have hiE : i ∈ (mkExec D d plan hk R).D.posB :=
        mem_posB_of_grpIdx _ ((hposE i₀).mpr hpos₀) (hi.trans hi₀.symm)
      have := hFO.bank_pos i hiE
      rw [hi] at this
      exact this
    · push Not at ht
      exact Or.inr fun i hi => hnullBank i (ht i hi) t
  · intro i i' hg hG
    by_cases hi : i ∈ plan.pos
    · have hiE := (hposE i).mpr hi
      have hlg : (mkExec D d plan hk R).D.labelGroup (M₁ i') = (mkExec D d plan hk R).D.group i := by
        rw [hgrp]; exact ((mkExec D d plan hk R).grpIdx_eq_iff).mp hg
      have := hFO.within_short i hiE (M₁ i') ((hopenR _ _).mpr hG) hlg
      have hcard : (grpBuyers (mkExec D d plan hk R).grpIdx ((mkExec D d plan hk R).grpIdx i)).card =
          (mkExec D d plan hk R).grpSize i := by
        rw [grpBuyers_pos _ hiE]; rfl
      rw [hcard]
      exact this
    · rw [hnullLab i hi, hnullLab i hi, hnullBank i hi, mul_zero, hM₁null i hi, sub_nonpos]
      exact hd.null_fav i (hnull i hi) _ hG

end First

end LeanAlmostCubic.Section5.DivBridge

/-! ## The facts of the second division with explicit buyers -/

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

namespace ExecInput

variable {k m₀ : ℕ} {E : ExecInput n k m₀} {regs₀ : List ℝ} {hp : 1 ≤ E.p} {u : ℕ}
  {P : List (Fin k × Fin k)} {R : Rematch E.D} {cc : Fin E.C₁ → Chart n} {m : ℕ}
  {valK : Fin k → Fin m → ℝ} {Q : Fin m → ℝ} {regsI : List ℝ} {I : SecondDivInput E.p E.g}

/-- `RestartFacts.toSecondDivFacts`, with the buyers, the readers, the units and the open null
labels of the facts made explicit. -/
theorem RestartFacts.toSecondDivFactsExplicit (ef : E.Facts V regs₀) (lf : E.LabelFacts V regs₀)
    (h2u : 2 * u ≤ E.X₀.C_set.card) (h : E.RestartFacts V regs₀ hp u P R cc m valK Q regsI I) :
    ∃ F : SecondDivFacts I (E.secondCharts R.M₁ cc) V regsI hp k m u E.D.S E.D.beta,
      F.B = E.X₀.readers ∧ F.pb = (fun i => E.X₀.buyer (E.pos i)) ∧
      F.unit = (fun i => (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)) ∧
      ∀ i t, F.openNull i t ↔ E.D.openE (E.pos i) (R.M₁ (E.nb t)) := by
  have hpre := h.pre
  have hU₀ := ef.U_valid
  have hUI : chartSet regsI E.Uc = chartSet regs₀ E.Uc := hU₀.chartSet_of_isPrefix hpre
  have hlabI : ∀ ℓ, chartSet regsI (E.labelCh ℓ) = chartSet regs₀ (E.labelCh ℓ) := fun ℓ =>
    (lf.label_valid ℓ).chartSet_of_isPrefix hpre
  have hCsub : ∀ i ∈ E.X₀.C_set, i ∈ E.D.posB := fun i hi => ((ef.C_iff i).mp hi).1
  have hcard := card_cSet ef hp h.I_grp h.I_cGrp
  have hCk := ef.C_card_le
  have hu8 := h.u_gt
  have hk2 : 2 ≤ k := E.D.regime.two_le
  have hJ1 : 1 ≤ rounds_J k := one_le_rounds_J k
  have hunit : ∀ j, 0 < (V (E.X₀.buyer (E.pos j))).val (chartSet regs₀ E.Uc) := fun j =>
    ef.tot_pos _ (ef.posB_eq ▸ E.pos_mem j)
  have hnv : ∀ j S, nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos j) S =
      (V (E.X₀.buyer (E.pos j))).val S / (V (E.X₀.buyer (E.pos j))).val (chartSet regs₀ E.Uc) :=
    fun j S => nval_of_mem (ef.posB_eq ▸ E.pos_mem j)
  have hbase : ∀ i j, evalReg regsI (I.baseR i j) = E.D.preVal (E.pos i) (R.M₁ (E.pos j)) +
      nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos i)
        (chartSet regsI (cc (E.labelColor (R.M₁ (E.pos j))))) := fun i j => by
    rw [(h.base_reg i j).2, hnv]
  have hgam := E.D.regime.gam_pos
  -- the outgoing margin of a base label
  have hmarg : ∀ i (ℓ : Fin k), E.D.openE (E.pos i) ℓ →
      E.D.labelGroup ℓ ≠ E.D.group (E.pos i) →
      E.D.preVal (E.pos i) ℓ + nval V E.X₀ (chartSet regs₀ E.Uc) (E.pos i)
        (chartSet regsI (cc (E.labelColor ℓ))) ≤
        evalReg regsI (I.baseR i i) - (20 * gam k E.D.beta - 2 * eta k E.D.beta) := by
    intro i ℓ ho hg
    have hm := R.base_margin_gt (opt := 2 * E.p * lam k) (E.pos_mem i) ho hg
    rw [E.D.bankVal_pos (E.pos_mem i)] at hm
    have h1 := h.label_close (E.pos_mem i) ℓ
    have h2 := h.label_close (E.pos_mem i) (R.M₁ (E.pos i))
    rw [hbase]
    rw [abs_le] at h1 h2
    linarith
  -- the partition
  obtain ⟨hinv, hindisj, hincov⟩ := E.secondCharts_partition (regs := regsI) (B := E.X₀.readers)
    R.M₁ hp (fun ℓ => (lf.label_valid ℓ).of_isPrefix hpre)
    (fun ℓ ℓ' hne => by rw [hlabI, hlabI]; exact lf.label_disj ℓ ℓ' hne)
    (fun ℓ => by rw [hlabI, hUI]; exact lf.label_U ℓ) h.cc_valid h.cc_disj
    (by rw [hUI]; exact h.cc_cover)
  have hccU : ∀ d, chartSet regsI (cc d) ⊆ chartSet regs₀ E.Uc := fun d => by
    rw [← h.cc_cover]; exact Set.subset_iUnion (fun d => chartSet regsI (cc d)) d
  have hphys : ∀ i (ℓ : Fin k), (V (E.X₀.buyer (E.pos i))).val
      (chartSet regsI (E.labelCh ℓ ++ cc (E.labelColor ℓ))) =
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc) *
        (E.D.preVal (E.pos i) ℓ + (V (E.X₀.buyer (E.pos i))).val (chartSet regsI
          (cc (E.labelColor ℓ))) / (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)) := by
    intro i ℓ
    have hne := (hunit i).ne'
    rw [chartSet_append, (V _).val_union_disjoint
      (by rw [hlabI]; exact (lf.label_U ℓ).mono_right (hccU _)) (h.cc_valid _).measurableSet,
      lf.preVal_eq _ (E.pos_mem i), hlabI]
    field_simp
  refine ⟨{
    regime := E.D.regime
    p_le := E.p_le
    m_le := ?_
    C_card := by rw [hcard]; unfold s at hu8; omega
    u_gt := by rw [hcard]; exact hu8
    rawXR_lt := fun i j => (h.rawX_reg i j).1
    rawYR_lt := fun i j => (h.rawY_reg i j).1
    baseR_lt := fun i j => (h.base_reg i j).1
    betaR_lt := by rw [h.I_beta]; exact (ef.beta_reg.mono hpre).1
    beta_eq := by rw [h.I_beta]; exact (ef.beta_reg.mono hpre).2
    Q := Q
    val := fun j c => valK (E.pos j) c
    abs_Q_le := h.Q_le
    val_nonneg := fun j c => h.val_nonneg _ c
    val_sum := fun j => h.val_sum _ (E.pos_mem j)
    pairs := E.desigPairs hp P u h.P_len h.pairs_in hCsub
    pairs_in_C := fun t => ⟨(mem_cSet_iff ef h.I_grp h.I_cGrp _).mpr ?_,
      (mem_cSet_iff ef h.I_grp h.I_cGrp _).mpr ?_⟩
    q_sep := fun t => ?_
    rawX_close := fun i j => ?_
    rawY_close := fun i j => ?_
    rawX_close_desig := fun i hi j => ?_
    rawY_close_desig := fun i hi j => ?_
    openNull := fun i t => E.D.openE (E.pos i) (R.M₁ (E.nb t))
    baseNull := fun i t => E.D.preVal (E.pos i) (R.M₁ (E.nb t)) +
      (V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.labelColor (R.M₁ (E.nb t))))) /
        (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    open_self := fun i => by rw [h.I_open]; exact (ef.open_iff _ _).mp (R.M₁_open _)
    short := fun i j hij hg => ?_
    margin := fun i j hij hg => ?_
    marginNull := fun i t hot => ?_
    zB := fun i t => (V (E.X₀.buyer (E.pos i))).val (chartSet regsI (cc (E.bankColor t))) /
      (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    zB_close := fun i t => by rw [← hnv]; exact h.bank_close (E.pos_mem i) t
    B := E.X₀.readers
    pb := fun i => E.X₀.buyer (E.pos i)
    unit := fun i => (V (E.X₀.buyer (E.pos i))).val (chartSet regs₀ E.Uc)
    unit_pos := hunit
    in_valid := hinv
    in_disjoint := hindisj
    in_cover := hincov
    phys_base := fun i j => by rw [(h.base_reg i j).2]; exact hphys i _
    phys_copyX := fun i j => by
      rw [(h.rawX_reg i j).2]; have := (hunit i).ne'; field_simp; rfl
    phys_copyY := fun i j => by
      rw [(h.rawY_reg i j).2]; have := (hunit i).ne'; field_simp; rfl
    phys_null := fun i t => hphys i _
    phys_bank := fun i t => by have := (hunit i).ne'; field_simp; rfl }, rfl, rfl, rfl,
    fun _ _ => Iff.rfl⟩
  · -- m ≤ 64 k² J
    have h1 := h.m_le
    have hm₀ := ef.m₀_le
    have hu : u ≤ k := by omega
    have h2 : 4 * k * rounds_J k * (5 * u) ≤ 20 * (k ^ 2 * rounds_J k) := by
      calc 4 * k * rounds_J k * (5 * u) ≤ 4 * k * rounds_J k * (5 * k) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 20 * (k ^ 2 * rounds_J k) := by ring
    have h3 : 4 ≤ k ^ 2 * rounds_J k := by
      have : 4 ≤ k ^ 2 := by nlinarith
      calc 4 ≤ k ^ 2 := this
        _ = k ^ 2 * 1 := by ring
        _ ≤ k ^ 2 * rounds_J k := Nat.mul_le_mul_left _ hJ1
    have e : 64 * k ^ 2 * rounds_J k = 64 * (k ^ 2 * rounds_J k) := by ring
    rw [e]
    omega
  · rw [E.pos_pa]
    exact h.pairs_in.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem P _)))
  · rw [E.pos_pb]
    exact h.pairs_in.2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem P _)))
  · have := h.q_sep (P.get (Fin.cast h.P_len.symm t)) (List.get_mem P _)
    show _ ≤ |qScore Q (fun c => valK (E.pos ((E.desigPairs hp P u h.P_len h.pairs_in hCsub).pa t)) c) -
      qScore Q (fun c => valK (E.pos ((E.desigPairs hp P u h.P_len h.pairs_in hCsub).pb t)) c)|
    rw [E.pos_pa, E.pos_pb]
    exact this
  · have h1 := h.acc_opt (E.pos i) (E.pos_mem i) .X j
    rw [(h.rawX_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_opt (E.pos i) (E.pos_mem i) .Y j
    rw [(h.rawY_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_desig (E.pos i) (E.pos_mem_endpoints_of_isDesig hp h.P_len h.pairs_in hCsub hi)
      .X j
    rw [(h.rawX_reg i j).2, ← hnv]
    exact h1
  · have h1 := h.acc_desig (E.pos i) (E.pos_mem_endpoints_of_isDesig hp h.P_len h.pairs_in hCsub hi)
      .Y j
    rw [(h.rawY_reg i j).2, ← hnv]
    exact h1
  · -- the shortfall inside a positive group
    have ho : E.D.openE (E.pos i) (R.M₁ (E.pos j)) :=
      (ef.open_iff _ _).mpr (by rw [h.I_open] at hij; exact hij)
    have hgrp : E.D.labelGroup (R.M₁ (E.pos j)) = E.D.group (E.pos i) := by
      rw [R.labelGroup_M₁]
      rw [h.I_grp] at hg
      exact (E.grpIdx_eq_iff).mp hg
    have hfav := R.base_favorite_in_group (opt := 2 * E.p * lam k) (E.pos_mem i) ho hgrp
    have h1 := h.label_close (E.pos_mem i) (R.M₁ (E.pos j))
    have h2 := h.label_close (E.pos_mem i) (R.M₁ (E.pos i))
    rw [hbase, hbase]
    rw [abs_le] at h1 h2
    linarith
  · -- the margin against another group
    have ho : E.D.openE (E.pos i) (R.M₁ (E.pos j)) :=
      (ef.open_iff _ _).mpr (by rw [h.I_open] at hij; exact hij)
    have hgrp : E.D.labelGroup (R.M₁ (E.pos j)) ≠ E.D.group (E.pos i) := by
      rw [R.labelGroup_M₁]
      rw [h.I_grp] at hg
      exact fun h' => hg ((E.grpIdx_eq_iff).mpr h')
    rw [hbase]
    exact hmarg i _ ho hgrp
  · -- the margin against a null label
    have hgrp : E.D.labelGroup (R.M₁ (E.nb t)) ≠ E.D.group (E.pos i) := by
      rw [R.null_fixed _ (E.nb_not_mem t), DivisionInput.labelGroup, Equiv.symm_apply_apply,
        DivisionInput.group_pos _ (E.pos_mem i)]
      simp [sepGroup, E.nb_not_mem t]
    have := hmarg i _ hot hgrp
    rw [hnv] at this
    exact this

end ExecInput

end LeanAlmostCubic.Section2

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

/-! ## The new labels after a restart success -/

section RestartDefs

variable (E : Section2.ExecInput n k c)

/-- What the program knows about the rematching `M₁` of a successful restart: it gives the
positive label `j` the content of `parentCh (inl j)`, it has the open edges of `I`, and it fixes
the null buyers. -/
def MProp (I : Section2.SecondDivInput E.p E.g) (Ch : Section2.SecondDivCharts n E.p E.q E.g)
    (M : Equiv.Perm (Fin k)) : Prop :=
  (∀ j, E.labelCh (M (E.pos j)) = Ch.parentCh (.inl j)) ∧
    (∀ i j, E.openB (E.pos i) (M (E.pos j)) = I.openB i j) ∧ ∀ t, M (E.nb t) = E.D.M₀ (E.nb t)

/-- A rematching with `MProp`, if there is one. -/
noncomputable def chooseM (I : Section2.SecondDivInput E.p E.g)
    (Ch : Section2.SecondDivCharts n E.p E.q E.g) : Equiv.Perm (Fin k) :=
  Classical.epsilon (MProp E I Ch)

theorem chooseM_spec {I : Section2.SecondDivInput E.p E.g}
    {Ch : Section2.SecondDivCharts n E.p E.q E.g} (h : ∃ M, MProp E I Ch M) :
    MProp E I Ch (chooseM E I Ch) :=
  Classical.epsilon_spec h

/-- Buyer `i` takes the positive label `σ i` of the second division if she is positive, and keeps
her label otherwise. -/
noncomputable def restartPi (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) (i : Fin k) : Fin k :=
  if i ∈ E.D.posB then E.pos (σ (E.posIdx hp i)) else i

theorem restartPi_pos {hp : 1 ≤ E.p} {σ : Equiv.Perm (Fin E.p)} {i : Fin k} (hi : i ∈ E.D.posB) :
    restartPi E hp σ i = E.pos (σ (E.posIdx hp i)) := by
  unfold restartPi; rw [ite_eq_left hi]

theorem restartPi_null {hp : 1 ≤ E.p} {σ : Equiv.Perm (Fin E.p)} {i : Fin k}
    (hi : i ∉ E.D.posB) : restartPi E hp σ i = i := by
  unfold restartPi; rw [ite_eq_right hi]

theorem restartPi_injective (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) :
    Function.Injective (restartPi E hp σ) := by
  intro i i' h
  by_cases hi : i ∈ E.D.posB <;> by_cases hi' : i' ∈ E.D.posB
  · rw [restartPi_pos E hi, restartPi_pos E hi'] at h
    have := σ.injective (E.pos_injective h)
    rw [← E.pos_posIdx hp hi, ← E.pos_posIdx hp hi', this]
  · rw [restartPi_pos E hi, restartPi_null E hi'] at h
    exact absurd (h ▸ E.pos_mem _) hi'
  · rw [restartPi_null E hi, restartPi_pos E hi'] at h
    exact absurd (h ▸ E.pos_mem _) hi
  · rwa [restartPi_null E hi, restartPi_null E hi'] at h

/-- The new label of every buyer after a restart success, with the rematching `M`. -/
noncomputable def restartLam (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) (M : Equiv.Perm (Fin k)) :
    Fin k ↪ Fin k :=
  ⟨fun i => M (restartPi E hp σ i), M.injective.comp (restartPi_injective E hp σ)⟩

/-- The index of a null buyer among the null buyers. -/
noncomputable def nullIdx (i : Fin k) (hi : i ∉ E.D.posB) : Fin E.q :=
  E.nbIdx ⟨0, Finset.card_pos.mpr ⟨i, Finset.mem_compl.mpr hi⟩⟩ i

theorem nb_nullIdx {i : Fin k} (hi : i ∉ E.D.posB) : E.nb (nullIdx E i hi) = i :=
  E.nb_nbIdx _ hi

/-- The bundle of the new label of buyer `i`: the positive label `σ i`, or her null label. -/
noncomputable def restartOut (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) (i : Fin k) :
    Section2.OutPiece E.p E.q E.g :=
  if h : i ∈ E.D.posB then .inl (σ (E.posIdx hp i)) else .inr (.inl (nullIdx E i h))

/-- The chart of the new label of buyer `i`. -/
noncomputable def restartChart (hp : 1 ≤ E.p) (Ch : Section2.SecondDivCharts n E.p E.q E.g)
    (out : Section2.SecondDivOut E.p) (i : Fin k) : Chart n :=
  Ch.outCh out (restartOut E hp out.σ i)

theorem restartOut_pos {hp : 1 ≤ E.p} {σ : Equiv.Perm (Fin E.p)} {i : Fin k} (hi : i ∈ E.D.posB) :
    restartOut E hp σ i = .inl (σ (E.posIdx hp i)) := by
  unfold restartOut; rw [dite_eq_left hi]

theorem restartOut_null {hp : 1 ≤ E.p} {σ : Equiv.Perm (Fin E.p)} {i : Fin k}
    (hi : i ∉ E.D.posB) : restartOut E hp σ i = .inr (.inl (nullIdx E i hi)) := by
  unfold restartOut; rw [dite_eq_right hi]

theorem restartOut_injective (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) :
    Function.Injective (restartOut E hp σ) := by
  intro i i' h
  by_cases hi : i ∈ E.D.posB <;> by_cases hi' : i' ∈ E.D.posB
  · rw [restartOut_pos E hi, restartOut_pos E hi'] at h
    have := σ.injective (Sum.inl.inj h)
    rw [← E.pos_posIdx hp hi, ← E.pos_posIdx hp hi', this]
  · rw [restartOut_pos E hi, restartOut_null E hi'] at h
    exact absurd h (by simp)
  · rw [restartOut_null E hi, restartOut_pos E hi'] at h
    exact absurd h (by simp)
  · rw [restartOut_null E hi, restartOut_null E hi'] at h
    have h' := Sum.inl.inj (Sum.inr.inj h)
    rw [← nb_nullIdx E hi, ← nb_nullIdx E hi', h']

theorem exists_restartOut_inl (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) (j : Fin E.p) :
    ∃ i, i ∈ E.D.posB ∧ restartOut E hp σ i = .inl j := by
  refine ⟨E.pos (σ.symm j), E.pos_mem _, ?_⟩
  rw [restartOut_pos E (E.pos_mem _), E.posIdx_pos, Equiv.apply_symm_apply]

theorem exists_restartOut_null (hp : 1 ≤ E.p) (σ : Equiv.Perm (Fin E.p)) (t : Fin E.q) :
    ∃ i, ∃ _ : i ∉ E.D.posB, restartOut E hp σ i = .inr (.inl t) := by
  refine ⟨E.nb t, E.nb_not_mem t, ?_⟩
  rw [restartOut_null E (E.nb_not_mem t)]
  congr 2
  exact E.nb_injective (nb_nullIdx E _)

theorem card_posGroup (i₀ : Fin E.p) :
    (univ.filter fun j : Fin E.p => E.grpIdx (E.pos j) = E.grpIdx (E.pos i₀)).card =
      (grpBuyers E.grpIdx (E.grpIdx (E.pos i₀))).card := by
  rw [← Finset.card_map ⟨E.pos, E.pos_injective⟩]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, grpBuyers]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    obtain ⟨j, rfl⟩ := E.exists_pos_eq (mem_posB_of_grpIdx E (E.pos_mem i₀) hi)
    exact ⟨j, hi, rfl⟩

end RestartDefs

/-! ## Moving the facts of the children to a longer register file -/

theorem ChildFacts.mono {g : ℕ} {V : Fin n → CakeValuation} {regs regs' regs'' : List ℝ}
    {d : GroupData n k} {grpI : Fin k → Fin g} {lam : Fin k ↪ Fin k} {labChart : Fin k → Chart n}
    {bankCh : Fin g → Chart n} (h : ChildFacts V regs regs' d grpI lam labChart bankCh)
    (hp : regs' <+: regs'') : ChildFacts V regs regs'' d grpI lam labChart bankCh := by
  have hl : ∀ i, chartSet regs'' (labChart i) = chartSet regs' (labChart i) := fun i =>
    (h.lab_valid i).chartSet_of_isPrefix hp
  have hb : ∀ t, chartSet regs'' (bankCh t) = chartSet regs' (bankCh t) := fun t =>
    (h.bank_valid t).chartSet_of_isPrefix hp
  have hvl : ∀ i i', d.vc V regs'' i (labChart i') = d.vc V regs' i (labChart i') := fun i i' => by
    unfold GroupData.vc; rw [hl]
  have hvb : ∀ i t, d.vc V regs'' i (bankCh t) = d.vc V regs' i (bankCh t) := fun i t => by
    unfold GroupData.vc; rw [hb]
  refine
    { pre := h.pre.trans hp
      grp_ne := h.grp_ne
      M_open := h.M_open
      lab_valid := fun i => (h.lab_valid i).of_isPrefix hp
      bank_valid := fun t => (h.bank_valid t).of_isPrefix hp
      lab_ge := fun i => by rw [hl]; exact h.lab_ge i
      lab_le := fun i => by rw [hl]; exact h.lab_le i
      lab_disj := fun i i' hne => by rw [hl, hl]; exact h.lab_disj i i' hne
      bank_le := fun t => by rw [hb]; exact h.bank_le t
      bank_disj := fun t t' hne => by rw [hb, hb]; exact h.bank_disj t t' hne
      bank_lab := fun t i => by rw [hb, hl]; exact h.bank_lab t i
      cover := fun x hx => by
        simp only [hl, hb]
        exact h.cover hx
      cross := fun i i' hg hG => by rw [hvl, hvl, hvb]; exact h.cross i i' hg hG
      pos_or_null := fun t => by simp only [hvb]; exact h.pos_or_null t
      entry := fun i i' hg hG => by rw [hvl, hvl, hvb]; exact h.entry i i' hg hG }

/-! ## The children after a restart success -/

section Restart

variable {V : Fin n → CakeValuation} {regs regs₁ regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ} {D : Section2.DivisionInput k c}
  {hk : 0 < k} {R : PrepRegs k c}

/-- **The children after a restart success**: each group of the division becomes a child, a
positive buyer `i` holds the positive label `σ i` with its option pieces, a null buyer keeps her
label, and each group keeps its rounded bank. -/
theorem restart_childFacts (hd : DivIn V regs d bB lB)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank)
    (hDpos : D.posB = plan.pos) (hDM : D.M₀ = d.M) (hDopen : ∀ i ℓ, D.openE i ℓ ↔ (i, ℓ) ∈ d.G)
    (hp₁ : regs <+: regs₁) (ef : (mkExec D d plan hk R).Facts V regs₁)
    (lf : (mkExec D d plan hk R).LabelFacts V regs₁)
    {I : Section2.SecondDivInput (mkExec D d plan hk R).p (mkExec D d plan hk R).g}
    {Ch : Section2.SecondDivCharts n (mkExec D d plan hk R).p (mkExec D d plan hk R).q
      (mkExec D d plan hk R).g}
    {out : Section2.SecondDivOut (mkExec D d plan hk R).p} {u : ℕ}
    (h2u : 2 * u ≤ (mkExec D d plan hk R).X₀.C_set.card)
    (hpost : (mkExec D d plan hk R).RestartPost V regs₁ I Ch out u regs')
    (hp : 1 ≤ (mkExec D d plan hk R).p) {M : Equiv.Perm (Fin k)}
    (hM : MProp (mkExec D d plan hk R) I Ch M) :
    ChildFacts V regs regs' d (mkExec D d plan hk R).grpIdx
      (restartLam (mkExec D d plan hk R) hp out.σ M) (restartChart (mkExec D d plan hk R) hp Ch out)
      Ch.bankCh := by
  obtain ⟨hp', P, Rm, cc, m, valK, Q, regsI, hf, rfl, hpI, hout⟩ := hpost
  obtain ⟨F, hFB, hFpb, -, hFnull⟩ := hf.toSecondDivFactsExplicit ef lf h2u
  have sp := Section2.post_of_outcome F hpI hout
  have hpI₁ : regs₁ <+: regsI := hf.pre
  have hpr : regs <+: regs' := (hp₁.trans hpI₁).trans hpI
  have hU₁ : chartSet regs₁ d.bank = chartSet regs d.bank := hd.bank_valid.chartSet_of_isPrefix hp₁
  have hls : ∀ ℓ, chartSet regs' (d.labCh ℓ) = chartSet regs (d.labCh ℓ) := fun ℓ =>
    (hd.lab_valid ℓ).chartSet_of_isPrefix hpr
  have hccU : ∀ x, chartSet regs' (cc x) ⊆ chartSet regs d.bank := fun x => by
    rw [(hf.cc_valid x).chartSet_of_isPrefix hpI, ← hU₁]
    have : chartSet regs₁ (mkExec D d plan hk R).Uc = chartSet regs₁ d.bank := rfl
    rw [← this, ← hf.cc_cover]
    exact Set.subset_iUnion (fun x => chartSet regsI (cc x)) x
  have hposE : ∀ i, i ∈ (mkExec D d plan hk R).D.posB ↔ i ∈ plan.pos := fun i => by
    show i ∈ D.posB ↔ _; rw [hDpos]
  have hnull : ∀ i, i ∉ plan.pos → d.vc V regs i d.bank = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hpos i).mpr h)) ((V _).val_nonneg _)
  have hlabEq : ∀ j, d.labCh (M ((mkExec D d plan hk R).pos j)) =
      d.labCh (Rm.M₁ ((mkExec D d plan hk R).pos j)) := fun j => hM.1 j
  have hRnull : ∀ t, Rm.M₁ ((mkExec D d plan hk R).nb t) = M ((mkExec D d plan hk R).nb t) :=
    fun t => (Rm.null_fixed _ ((mkExec D d plan hk R).nb_not_mem t)).trans (hM.2.2 t).symm
  -- the new label of each buyer, and its chart
  have hlamPos : ∀ i, i ∈ plan.pos → restartLam (mkExec D d plan hk R) hp out.σ M i =
      M ((mkExec D d plan hk R).pos (out.σ ((mkExec D d plan hk R).posIdx hp i))) := fun i hi => by
    show M (restartPi _ hp out.σ i) = _
    rw [restartPi_pos _ ((hposE i).mpr hi)]
  have hlamNull : ∀ i, i ∉ plan.pos → restartLam (mkExec D d plan hk R) hp out.σ M i = d.M i :=
    fun i hi => by
      have hiE : i ∉ (mkExec D d plan hk R).D.posB := (hposE i).not.mpr hi
      show M (restartPi _ hp out.σ i) = _
      rw [restartPi_null _ hiE]
      have := hM.2.2 (nullIdx _ i hiE)
      rw [nb_nullIdx _ hiE] at this
      rw [this]
      show D.M₀ i = d.M i
      rw [hDM]
  have hchPos : ∀ i, i ∈ plan.pos → restartChart (mkExec D d plan hk R) hp
      ((mkExec D d plan hk R).secondCharts Rm.M₁ cc) out i =
      ((mkExec D d plan hk R).secondCharts Rm.M₁ cc).labelCh out
        (out.σ ((mkExec D d plan hk R).posIdx hp i)) := fun i hi => by
    unfold restartChart
    rw [restartOut_pos _ ((hposE i).mpr hi)]
    rfl
  have hchNull : ∀ i (hi : i ∉ plan.pos), restartChart (mkExec D d plan hk R) hp
      ((mkExec D d plan hk R).secondCharts Rm.M₁ cc) out i =
      ((mkExec D d plan hk R).secondCharts Rm.M₁ cc).nullCh
        (nullIdx _ i ((hposE i).not.mpr hi)) := fun i hi => by
    unfold restartChart
    rw [restartOut_null _ ((hposE i).not.mpr hi)]
    rfl
  -- every new chart is the old label together with a part of the bank
  have hdecomp : ∀ i, ∃ X, X ⊆ chartSet regs d.bank ∧
      chartSet regs' (restartChart (mkExec D d plan hk R) hp
        ((mkExec D d plan hk R).secondCharts Rm.M₁ cc) out i) =
      chartSet regs (d.labCh (restartLam (mkExec D d plan hk R) hp out.σ M i)) ∪ X := by
    intro i
    by_cases hi : i ∈ plan.pos
    · rw [hchPos i hi, hlamPos i hi, hlabEq]
      obtain ⟨jj, hjj⟩ : ∃ jj, jj = out.σ ((mkExec D d plan hk R).posIdx hp i) := ⟨_, rfl⟩
      rw [← hjj]
      refine ⟨chartSet regs' (cc ((mkExec D d plan hk R).labelColor
          (Rm.M₁ ((mkExec D d plan hk R).pos jj)))) ∪
        (chartSet regs' (cc ((mkExec D d plan hk R).optColor (out.rs.secFam jj)
          (out.rs.secCopy jj))) ∪
        chartSet regs' (cc ((mkExec D d plan hk R).optColor (out.rs.firstFam (out.σ.symm jj))
          (out.rs.firstCopy (out.σ.symm jj))))),
        Set.union_subset (hccU _) (Set.union_subset (hccU _) (hccU _)), ?_⟩
      show chartSet regs' ((d.labCh (Rm.M₁ ((mkExec D d plan hk R).pos jj)) ++ cc _) ++
        (cc _ ++ cc _)) = _
      rw [Section1.chartSet_append, Section1.chartSet_append, Section1.chartSet_append, hls,
        Set.union_assoc]
    · have hiE : i ∉ (mkExec D d plan hk R).D.posB := (hposE i).not.mpr hi
      have hMi : M i = d.M i := by
        rw [← hlamNull i hi]
        show M i = M (restartPi _ hp out.σ i)
        rw [restartPi_null _ hiE]
      rw [hchNull i hi, hlamNull i hi]
      refine ⟨chartSet regs' (cc ((mkExec D d plan hk R).labelColor
        (Rm.M₁ ((mkExec D d plan hk R).nb (nullIdx _ i hiE))))), hccU _, ?_⟩
      show chartSet regs' (d.labCh (Rm.M₁ ((mkExec D d plan hk R).nb (nullIdx _ i hiE))) ++
        cc _) = _
      rw [Section1.chartSet_append, hls, hRnull, nb_nullIdx, hMi]
  have hnullLab : ∀ i, i ∉ plan.pos → ∀ i', d.vc V regs' i (restartChart (mkExec D d plan hk R) hp
      ((mkExec D d plan hk R).secondCharts Rm.M₁ cc) out i') =
      d.vc V regs i (d.labCh (restartLam (mkExec D d plan hk R) hp out.σ M i')) := by
    intro i hi i'
    obtain ⟨X, hX, heq⟩ := hdecomp i'
    unfold GroupData.vc
    rw [heq]
    exact val_null (hnull i hi) rfl Set.subset_union_left (Set.union_subset_union_right _ hX)
  have hnullBank : ∀ i, i ∉ plan.pos → ∀ t, d.vc V regs' i
      (((mkExec D d plan hk R).secondCharts Rm.M₁ cc).bankCh t) = 0 :=
    fun i hi t => val_null_bank (hnull i hi) (hccU _)
  -- the values of the second division
  have hvL : ∀ i₀ j, F.vLabel out regs' i₀ j = d.vc V regs' ((mkExec D d plan hk R).pos i₀)
      (((mkExec D d plan hk R).secondCharts Rm.M₁ cc).labelCh out j) := fun i₀ j => by
    unfold Section2.SecondDivFacts.vLabel; rw [hFpb]; rfl
  have hvB : ∀ i₀ t, F.vBank regs' i₀ t = d.vc V regs' ((mkExec D d plan hk R).pos i₀)
      (((mkExec D d plan hk R).secondCharts Rm.M₁ cc).bankCh t) := fun i₀ t => by
    unfold Section2.SecondDivFacts.vBank; rw [hFpb]; rfl
  have hvN : ∀ i₀ t, F.vNull regs' i₀ t = d.vc V regs' ((mkExec D d plan hk R).pos i₀)
      (((mkExec D d plan hk R).secondCharts Rm.M₁ cc).nullCh t) := fun i₀ t => by
    unfold Section2.SecondDivFacts.vNull; rw [hFpb]; rfl
  have hopen : ∀ i₀ j, I.openB i₀ j = true ↔
      ((mkExec D d plan hk R).pos i₀, M ((mkExec D d plan hk R).pos j)) ∈ d.G := fun i₀ j => by
    rw [← hM.2.1 i₀ j]
    show decide (_ ∈ d.G) = true ↔ _
    simp
  have hIgrp : ∀ j, I.grp j = (mkExec D d plan hk R).grpIdx ((mkExec D d plan hk R).pos j) :=
    fun j => by rw [hf.I_grp]
  have hppos : ∀ i (hi : i ∈ plan.pos),
      (mkExec D d plan hk R).pos ((mkExec D d plan hk R).posIdx hp i) = i := fun i hi =>
    (mkExec D d plan hk R).pos_posIdx hp ((hposE i).mpr hi)
  have hgrpσ : ∀ i, i ∈ plan.pos → (mkExec D d plan hk R).grpIdx
      ((mkExec D d plan hk R).pos (out.σ ((mkExec D d plan hk R).posIdx hp i))) =
      (mkExec D d plan hk R).grpIdx i := fun i hi => by
    rw [← hIgrp, sp.grp_σ, hIgrp, hppos i hi]
  have hFB' : F.B = d.readers := hFB
  refine
    { pre := hpr
      grp_ne := grpIdx_surj _
      M_open := ?_
      lab_valid := fun i => hFB' ▸ sp.out_valid _
      bank_valid := fun t => hFB' ▸ sp.out_valid (.inr (.inr t))
      lab_ge := fun i => by
        obtain ⟨X, -, heq⟩ := hdecomp i
        rw [heq]; exact Set.subset_union_left
      lab_le := fun i => by
        obtain ⟨X, hX, heq⟩ := hdecomp i
        rw [heq]; exact Set.union_subset_union_right _ hX
      lab_disj := fun i i' hne =>
        sp.out_disjoint fun h => hne (restartOut_injective _ hp out.σ h)
      bank_le := fun t => hccU _
      bank_disj := fun t t' hne =>
        sp.out_disjoint (i := .inr (.inr t)) (j := .inr (.inr t')) fun h => hne (by simpa using h)
      bank_lab := fun t i => sp.out_disjoint (i := .inr (.inr t))
        (j := restartOut (mkExec D d plan hk R) hp out.σ i) (by
          by_cases hi : i ∈ (mkExec D d plan hk R).D.posB
          · rw [restartOut_pos _ hi]; simp
          · rw [restartOut_null _ hi]; simp)
      cover := ?_
      cross := ?_
      pos_or_null := ?_
      entry := ?_ }
  · intro i
    by_cases hi : i ∈ plan.pos
    · rw [hlamPos i hi]
      have := (hopen _ _).mp (sp.open_σ ((mkExec D d plan hk R).posIdx hp i))
      rwa [hppos i hi] at this
    · rw [hlamNull i hi]
      exact hd.M_open i
  · intro x hx
    have hx₁ : x ∈ ((mkExec D d plan hk R).secondCharts Rm.M₁ cc).parentSet regsI := by
      refine Or.inr ?_
      show x ∈ chartSet regsI d.bank
      rw [hd.bank_valid.chartSet_of_isPrefix (hp₁.trans hpI₁)]
      exact hx
    rw [← sp.out_cover] at hx₁
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx₁
    rcases a with j | t | t
    · obtain ⟨i, -, hi⟩ := exists_restartOut_inl _ hp out.σ j
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      unfold restartChart; rw [hi]; exact ha
    · obtain ⟨i, -, hi⟩ := exists_restartOut_null _ hp out.σ t
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      unfold restartChart; rw [hi]; exact ha
    · exact Or.inr (Set.mem_iUnion.mpr ⟨t, ha⟩)
  · intro i i' hgne hG
    by_cases hi : i ∈ plan.pos
    · set i₀ := (mkExec D d plan hk R).posIdx hp i with hi₀
      have hpi₀ : (mkExec D d plan hk R).pos i₀ = i := hppos i hi
      rw [hchPos i hi]
      by_cases hi' : i' ∈ plan.pos
      · rw [hchPos i' hi']
        rw [hlamPos i' hi'] at hG
        have hop : I.openB i₀ (out.σ ((mkExec D d plan hk R).posIdx hp i')) = true := by
          rw [hopen, hpi₀]; exact hG
        have hgr : I.grp (out.σ ((mkExec D d plan hk R).posIdx hp i')) ≠ I.grp i₀ := by
          rw [hIgrp, hIgrp, hgrpσ i' hi', hpi₀]; exact hgne
        have := (sp.cross_cover i₀ _ hop hgr ((mkExec D d plan hk R).grpIdx i')).le
        rw [hvL, hvL, hvB, hpi₀] at this
        exact this
      · rw [hchNull i' hi']
        rw [hlamNull i' hi'] at hG
        have hiE' : i' ∉ (mkExec D d plan hk R).D.posB := (hposE i').not.mpr hi'
        have hop : F.openNull i₀ (nullIdx _ i' hiE') := by
          rw [hFnull, hpi₀, nb_nullIdx]
          refine (hDopen _ _).mpr ?_
          rw [Rm.null_fixed i' hiE']
          show (i, D.M₀ i') ∈ d.G
          rw [hDM]; exact hG
        have := (sp.null_cover i₀ _ hop ((mkExec D d plan hk R).grpIdx i')).le
        rw [hvN, hvB, hvL, hpi₀] at this
        exact this
    · rw [hnullLab i hi, hnullLab i hi, hnullBank i hi, add_zero, hlamNull i hi]
      exact hd.null_fav i (hnull i hi) _ hG
  · intro t
    by_cases ht : ∃ i, (mkExec D d plan hk R).grpIdx i = t ∧ i ∈ plan.pos
    · obtain ⟨i₁, hi₁, hpos₁⟩ := ht
      refine Or.inl fun i hit => ?_
      have hiE : i ∈ (mkExec D d plan hk R).D.posB :=
        mem_posB_of_grpIdx _ ((hposE i₁).mpr hpos₁) (hit.trans hi₁.symm)
      have hi : i ∈ plan.pos := (hposE i).mp hiE
      have := sp.bank_pos ((mkExec D d plan hk R).posIdx hp i)
      rw [hvB, hIgrp, hppos i hi, hit] at this
      exact this
    · push Not at ht
      exact Or.inr fun i hit => hnullBank i (ht i hit) t
  · intro i i' hg hG
    by_cases hi : i ∈ plan.pos
    · set i₀ := (mkExec D d plan hk R).posIdx hp i with hi₀
      have hpi₀ : (mkExec D d plan hk R).pos i₀ = i := hppos i hi
      have hi' : i' ∈ plan.pos := (hposE i').mp
        (mem_posB_of_grpIdx _ ((hposE i).mpr hi) hg)
      rw [hchPos i hi, hchPos i' hi']
      rw [hlamPos i' hi'] at hG
      have hop : I.openB i₀ (out.σ ((mkExec D d plan hk R).posIdx hp i')) = true := by
        rw [hopen, hpi₀]; exact hG
      have hgr : I.grp (out.σ ((mkExec D d plan hk R).posIdx hp i')) = I.grp i₀ := by
        rw [hIgrp, hIgrp, hgrpσ i' hi', hpi₀]; exact hg
      have := sp.within_short i₀ _ hop hgr
      rw [hvL, hvL, hvB, hpi₀] at this
      have hcard : (univ.filter fun j' => I.grp j' = I.grp i₀).card =
          (grpBuyers (mkExec D d plan hk R).grpIdx ((mkExec D d plan hk R).grpIdx i)).card := by
        simp only [hIgrp]
        rw [card_posGroup, hpi₀]
      rw [hcard, hIgrp, hpi₀] at this
      exact this
    · rw [hnullLab i hi, hnullLab i hi, hnullBank i hi, mul_zero, hlamNull i hi, sub_nonpos]
      exact hd.null_fav i (hnull i hi) _ hG

end Restart

end LeanAlmostCubic.Section5.DivBridge

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

/-! ## The registers and the plan -/

/-- The registers of the prescribed plan: `S' = 1 - ∑_{j ∈ C} childR j` and `β' = λ¹⁵`. -/
noncomputable def presRegsM {p r : ℕ} (k : ℕ) (I : Section2.SecondDivInput p r)
    (out : Section2.SecondDivOut p) : ProgM n (Reg × Reg) := do
  let zR ← emitConst 0
  let sR ← sumRegsM zR p fun j => if I.grp j = I.cGrp then out.childR j else zR
  let oneR ← emitConst 1
  let SR ← emitSub oneR sR
  let bR ← emitConst (Section2.lamQ k ^ 15)
  pure (SR, bR)

theorem presRegsM_spec {V : Fin n → CakeValuation} {regs : List ℝ} {p r : ℕ} (k : ℕ)
    (I : Section2.SecondDivInput p r) (out : Section2.SecondDivOut p)
    (hlt : ∀ j, out.childR j < regs.length) :
    ProgSpec (presRegsM k I out) V regs 0 (p + 4) fun res regs' =>
      RegIs regs' res.1 (1 - ∑ j ∈ I.cSet, evalReg regs (out.childR j)) ∧
        RegIs regs' res.2 (Section2.lam k ^ 15) := by
  unfold presRegsM
  refine Section1.progSpec_bind0 (emitConst_regIs 0) (by omega) fun zR regs₁ hp₁ hz => ?_
  have hz' : RegIs regs₁ zR 0 := by simpa using hz
  have hvec : VecIs regs₁ (fun j => if I.grp j = I.cGrp then out.childR j else zR)
      (fun j => if I.grp j = I.cGrp then evalReg regs (out.childR j) else 0) := by
    intro j
    show RegIs regs₁ (if I.grp j = I.cGrp then out.childR j else zR)
      (if I.grp j = I.cGrp then evalReg regs (out.childR j) else 0)
    by_cases hj : I.grp j = I.cGrp
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact RegIs.mono hp₁ (show RegIs regs (out.childR j) _ from ⟨hlt j, rfl⟩)
    · rw [ite_eq_right hj, ite_eq_right hj]; exact hz'
  refine Section1.progSpec_bind0 (sumRegsM_spec hz' hvec) (by omega) fun sR regs₂ hp₂ hs => ?_
  refine Section1.progSpec_bind0 (emitConst_regIs 1) (by omega) fun oneR regs₃ hp₃ ho => ?_
  refine Section1.progSpec_bind0 (emitSub_regIs ho (hs.mono hp₃)) (by omega)
    fun SR regs₄ hp₄ hS => ?_
  refine Section1.progSpec_bind0 (emitConst_regIs (Section2.lamQ k ^ 15)) (by omega)
    fun bR regs₅ hp₅ hb => ProgSpec.pure_le ⟨?_, ?_⟩
  · show RegIs regs₅ SR _
    have : ∑ j, (if I.grp j = I.cGrp then evalReg regs (out.childR j) else 0) =
        ∑ j ∈ I.cSet, evalReg regs (out.childR j) := by
      rw [Section2.SecondDivInput.cSet, Finset.sum_filter]
    rw [← this]
    simpa using hS.mono hp₅
  · refine ⟨hb.1, ?_⟩
    rw [hb.2]
    push_cast
    rw [Section2.lamQ_cast]

section PresPlan

variable (E : Section2.ExecInput n k c)

/-- The prescribed plan of group `t` after a restart success: its child bank is the one cell,
the rate of label `b` is the child rate of the positive label it holds, the registers `SR` and
`bR` hold `S'` and `β'`, all buyers are positive, and a buyer's side is the family of her first
piece. -/
noncomputable def presPlan (hp : 1 ≤ E.p) (Ch : Section2.SecondDivCharts n E.p E.q E.g)
    (out : Section2.SecondDivOut E.p) (SR bR : Reg) (t : Fin E.g) :
    Section4.DivPlanInput n (grpBuyers E.grpIdx t).card 1 where
  cells _ := Ch.bankCh t
  rateReg _ b := out.childR (out.σ (E.posIdx hp (grpEmb E.grpIdx t b)))
  SReg := SR
  betaReg := bR
  pos := univ
  side b := decide (out.rs.firstFam (E.posIdx hp (grpEmb E.grpIdx t b)) = .Y)
  M := Equiv.refl _

/-- The prescribed plans: only the group of `C` has one. -/
noncomputable def presOf (hp : 1 ≤ E.p) (Ch : Section2.SecondDivCharts n E.p E.q E.g)
    (out : Section2.SecondDivOut E.p) (SR bR : Reg) (t : Fin E.g) :
    Option (Section4.DivPlanInput n (grpBuyers E.grpIdx t).card 1) :=
  if t = E.grpIdx E.cB then some (presPlan E hp Ch out SR bR t) else none

end PresPlan

/-! ## The prescribed plan is valid -/

section PresOK

variable {V : Fin n → CakeValuation} {regs regs₁ regs' regs'' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ} {D : Section2.DivisionInput k c}
  {hk : 0 < k} {R : PrepRegs k c}

local notation "𝔼" => mkExec D d plan hk R

/-- A measured split of a bank into one cell, in which every buyer is positive and values the
cell at `1` bank unit. -/
theorem measuredSplit_one {k' : ℕ} {G : Fin k' → Fin k' → Prop} {side : Fin k' → Bool}
    {pre : Fin k' → Fin k' → ℝ} {w : Fin k' → Fin 1 → ℝ} {rate : Fin 1 → Fin k' → ℝ} {S β : ℝ}
    (hw : ∀ i, w i 0 = 1) (hrate : ∀ ℓ, 0 ≤ rate 0 ℓ) (hsum : ∑ ℓ, rate 0 ℓ = 1 - S)
    (hβ : 0 < β) (hβS : β ≤ S)
    (hwithin : ∀ i j, G i j → side j = side i →
      (pre i j + rate 0 j) - (pre i i + rate 0 i) ≤ Section4.tau k' * β)
    (hacross : ∀ i j, G i j → side j ≠ side i →
      4 * β ≤ (pre i i + rate 0 i) - (pre i j + rate 0 j))
    (htwo : ∃ i i', side i' ≠ side i) :
    Section4.MeasuredSplit G (Equiv.refl _) univ side pre w rate S β where
  cell_nonneg i _ x := by rw [Subsingleton.elim x 0, hw]; norm_num
  cell_sum i _ := by rw [Fin.sum_univ_one, hw]
  rate_nonneg x ℓ := by rw [Subsingleton.elim x 0]; exact hrate ℓ
  unspent x := by rw [Subsingleton.elim x 0]; exact hsum
  beta_pos := hβ
  beta_le := hβS
  within i _ j hG hs := by
    unfold Section4.plannedVal
    simp only [Fin.sum_univ_one, hw, one_mul, Equiv.refl_apply]
    exact hwithin i j hG hs
  across i _ j hG hs := by
    unfold Section4.plannedVal
    simp only [Fin.sum_univ_one, hw, one_mul, Equiv.refl_apply]
    exact hacross i j hG hs
  null_fav i hi := absurd (mem_univ i) hi
  two_groups := by
    obtain ⟨i, i', h⟩ := htwo
    exact ⟨i, mem_univ _, i', Or.inr ⟨mem_univ _, h⟩⟩

theorem fam_eq_of_decide {F F' : Section2.SecondDiv.Fam}
    (h : decide (F = .Y) = decide (F' = .Y)) : F = F' := by
  cases F <;> cases F' <;> simp_all

/-- **The prescribed plan after a restart success is valid** (`PresOK`). -/
theorem presOK_restart (hd : DivIn V regs d bB lB)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank)
    (hDpos : D.posB = plan.pos) (hDM : D.M₀ = d.M) (hDopen : ∀ i ℓ, D.openE i ℓ ↔ (i, ℓ) ∈ d.G)
    (hp₁ : regs <+: regs₁) (ef : (mkExec D d plan hk R).Facts V regs₁)
    (lf : (mkExec D d plan hk R).LabelFacts V regs₁)
    {I : Section2.SecondDivInput (mkExec D d plan hk R).p (mkExec D d plan hk R).g}
    {Ch : Section2.SecondDivCharts n (mkExec D d plan hk R).p (mkExec D d plan hk R).q
      (mkExec D d plan hk R).g}
    {out : Section2.SecondDivOut (mkExec D d plan hk R).p} {u : ℕ}
    (h2u : 2 * u ≤ (mkExec D d plan hk R).X₀.C_set.card)
    (hkC : k < 2 * (mkExec D d plan hk R).X₀.C_set.card)
    (hpost : (mkExec D d plan hk R).RestartPost V regs₁ I Ch out u regs')
    (hp : 1 ≤ (mkExec D d plan hk R).p) {M : Equiv.Perm (Fin k)}
    (hM : MProp (mkExec D d plan hk R) I Ch M) (hp₂ : regs' <+: regs'') {SR bR : Reg}
    (hSR : RegIs regs'' SR (1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)))
    (hbR : RegIs regs'' bR (Section2.lam k ^ 15)) :
    PresOK V regs''
      ((mkChild (mkExec D d plan hk R).grpIdx (restartLam (mkExec D d plan hk R) hp out.σ M)
        (restartChart (mkExec D d plan hk R) hp Ch out) Ch.bankCh
        ((mkExec D d plan hk R).grpIdx (mkExec D d plan hk R).cB)
        (presOf (mkExec D d plan hk R) hp Ch out SR bR
          ((mkExec D d plan hk R).grpIdx (mkExec D d plan hk R).cB))).data d)
      (presPlan (mkExec D d plan hk R) hp Ch out SR bR
        ((mkExec D d plan hk R).grpIdx (mkExec D d plan hk R).cB)) k u := by
  have hCF0 := restart_childFacts hd hpos hDpos hDM hDopen hp₁ ef lf h2u hpost hp hM
  have hCF := hCF0.mono hp₂
  obtain ⟨hp', P, Rm, cc, m, valK, Q, regsI, hf, rfl, hpI, hout⟩ := hpost
  obtain ⟨F, -, hFpb, -, -⟩ := hf.toSecondDivFactsExplicit ef lf h2u
  have sp := Section2.post_of_outcome F hpI hout
  generalize ht : (𝔼).grpIdx (𝔼).cB = t
  have hposE : ∀ i, i ∈ (𝔼).D.posB ↔ i ∈ plan.pos := fun i => by
    show i ∈ D.posB ↔ _; rw [hDpos]
  have hcB : (𝔼).cB ∈ (𝔼).D.posB := ef.cB_pos
  have hgrpPos : ∀ i, (𝔼).grpIdx i = t → i ∈ (𝔼).D.posB := fun i hi =>
    mem_posB_of_grpIdx (𝔼) hcB (hi.trans ht.symm)
  have hIgrp : ∀ j, I.grp j = (𝔼).grpIdx ((𝔼).pos j) := fun j => by rw [hf.I_grp]
  have hIc : I.cGrp = t := by rw [hf.I_cGrp, ht]
  -- the buyers of `C` and their positive indices
  have heBt : ∀ b, (𝔼).grpIdx ((grpEmb (𝔼).grpIdx t) b) = t := fun b => grpI_grpEmb (𝔼).grpIdx t b
  have heBpos : ∀ b, (grpEmb (𝔼).grpIdx t) b ∈ (𝔼).D.posB := fun b => hgrpPos _ (heBt b)
  have hpp : ∀ b, (𝔼).pos ((𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b)) = (grpEmb (𝔼).grpIdx t) b := fun b => (𝔼).pos_posIdx hp (heBpos b)
  let ψ : Fin (grpBuyers (𝔼).grpIdx t).card ↪ Fin (𝔼).p :=
    ⟨fun b => (𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b), fun b b' h => (grpEmb (𝔼).grpIdx t).injective (by
      have h' : (𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b) = (𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b') := h
      rw [← hpp b, ← hpp b', h'])⟩
  have hψ : univ.map ψ = I.cSet := by
    ext j
    simp only [mem_map, mem_univ, true_and, Section2.SecondDivInput.cSet, mem_filter, hIgrp,
      hIc]
    constructor
    · rintro ⟨b, rfl⟩
      show (𝔼).grpIdx ((𝔼).pos ((𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b))) = t
      rw [hpp, heBt]
    · intro hj
      obtain ⟨b, hb⟩ := exists_grpEmb (𝔼).grpIdx hj
      refine ⟨b, ?_⟩
      show (𝔼).posIdx hp ((grpEmb (𝔼).grpIdx t) b) = j
      rw [hb, (𝔼).posIdx_pos]
  have hσC : ∀ j, j ∈ I.cSet → out.σ j ∈ I.cSet := fun j hj => by
    simp only [Section2.SecondDivInput.cSet, mem_filter, mem_univ, true_and] at hj ⊢
    rw [sp.grp_σ]; exact hj
  let φ : Fin (grpBuyers (𝔼).grpIdx t).card ↪ Fin (𝔼).p := ψ.trans out.σ.toEmbedding
  have hφ : univ.map φ = I.cSet := by
    have hsub : univ.map φ ⊆ I.cSet := by
      intro j hj
      obtain ⟨b, -, rfl⟩ := mem_map.mp hj
      exact hσC _ (hψ ▸ mem_map_of_mem ψ (mem_univ b))
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_map, ← hψ, card_map]
  have hψC : ∀ b, ψ b ∈ I.cSet := fun b => hψ ▸ mem_map_of_mem ψ (mem_univ b)
  have hφC : ∀ b, φ b ∈ I.cSet := fun b => hφ ▸ mem_map_of_mem φ (mem_univ b)
  have hcard : (grpBuyers (𝔼).grpIdx t).card = I.cSet.card := by
    rw [← hψ, card_map, card_univ, Fintype.card_fin]
  -- values
  have hbank'' : chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t) = chartSet regs' (((𝔼).secondCharts Rm.M₁ cc).bankCh t) :=
    (hCF0.bank_valid t).chartSet_of_isPrefix hp₂
  have hlab'' : ∀ i, chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out i) =
      chartSet regs' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out i) := fun i =>
    (hCF0.lab_valid i).chartSet_of_isPrefix hp₂
  have hchart : ∀ b, restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) b) = ((𝔼).secondCharts Rm.M₁ cc).labelCh out (φ b) := fun b => by
    unfold restartChart
    rw [restartOut_pos (𝔼) (heBpos b)]
    rfl
  have hvL : ∀ i₀ j, F.vLabel out regs' i₀ j = d.vc V regs' ((𝔼).pos i₀) (((𝔼).secondCharts Rm.M₁ cc).labelCh out j) :=
    fun i₀ j => by unfold Section2.SecondDivFacts.vLabel; rw [hFpb]; rfl
  have hvB : ∀ i₀ g, F.vBank regs' i₀ g = d.vc V regs' ((𝔼).pos i₀) (((𝔼).secondCharts Rm.M₁ cc).bankCh g) :=
    fun i₀ g => by unfold Section2.SecondDivFacts.vBank; rw [hFpb]; rfl
  have hbpos : ∀ b, 0 < d.vc V regs' ((grpEmb (𝔼).grpIdx t) b) (((𝔼).secondCharts Rm.M₁ cc).bankCh t) := fun b => by
    have := sp.bank_pos (ψ b)
    rw [hvB, hIgrp] at this
    show 0 < d.vc V regs' ((grpEmb (𝔼).grpIdx t) b) _
    have h1 : (𝔼).pos (ψ b) = (grpEmb (𝔼).grpIdx t) b := hpp b
    rw [h1, heBt] at this
    exact this
  have hrate : ∀ b, evalReg regs'' (out.childR (φ b)) = evalReg regs' (out.childR (φ b)) :=
    fun b => evalReg_of_isPrefix hp₂ (sp.childR_lt _)
  have hopenφ : ∀ a b, ((grpEmb (𝔼).grpIdx t) a, (restartLam (𝔼) hp out.σ M) ((grpEmb (𝔼).grpIdx t) b)) ∈ d.G ↔
      I.openB (ψ a) (φ b) = true := fun a b => by
    have hl : (restartLam (𝔼) hp out.σ M) ((grpEmb (𝔼).grpIdx t) b) = M ((𝔼).pos (φ b)) := by
      show M (restartPi (𝔼) hp out.σ ((grpEmb (𝔼).grpIdx t) b)) = _
      rw [restartPi_pos (𝔼) (heBpos b)]
      rfl
    rw [hl, ← hM.2.1]
    show _ ↔ decide (((𝔼).pos (ψ a), M ((𝔼).pos (φ b))) ∈ d.G) = true
    rw [decide_eq_true_iff]
    have h1 : (𝔼).pos (ψ a) = (grpEmb (𝔼).grpIdx t) a := hpp a
    rw [h1]
  -- the regime of the plan
  have hreg := sp.regime'
  rw [← hcard] at hreg
  have hreg' : Section2.ValidDivRegime (grpBuyers (𝔼).grpIdx t).card
      (1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)) (Section2.lam k ^ 15) := hreg
  have hS : Section1.RegHolds regs'' SR (1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)) := hSR
  have hβ : Section1.RegHolds regs'' bR (Section2.lam k ^ 15) := hbR
  have hunit : ∀ b, (V (d.buyer ((grpEmb (𝔼).grpIdx t) b))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) ≠ 0 := fun b => by
    rw [hbank'']; exact (hbpos b).ne'
  -- the planned values
  have hplanned : ∀ a b,
      (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) b))) /
        (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) +
        evalReg regs'' (out.childR (φ b)) =
      F.vLabel out regs' (ψ a) (φ b) / F.vBank regs' (ψ a) I.cGrp +
        evalReg regs' (out.childR (φ b)) := fun a b => by
    rw [hvL, hvB, hIc]
    have h1 : (𝔼).pos (ψ a) = (grpEmb (𝔼).grpIdx t) a := hpp a
    rw [h1, hrate, hlab'', hbank'', hchart]
    rfl
  have hφa : ∀ a, φ a = out.σ (ψ a) := fun a => rfl
  refine
    { pos := fun a => ?_
      half := ?_
      plan_ok := ?_
      pos_univ := rfl
      sides := ?_
      cell_len := le_rfl }
  · show 0 < (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t))
    rw [hbank'']; exact hbpos a
  · show k < 2 * (grpBuyers (𝔼).grpIdx t).card
    rw [hcard]
    have := Section2.ExecInput.card_cSet ef hp hf.I_grp hf.I_cGrp
    rw [this]
    exact hkC
  · refine ⟨by norm_num, rfl, fun a => ⟨fun _ => ?_, fun _ => mem_univ a⟩, ?_⟩
    · show 0 < (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t))
      rw [hbank'']; exact hbpos a
    refine ⟨_, _, ⟨fun _ => ?_, fun x y hxy => absurd (Subsingleton.elim x y) hxy,
      fun x => ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩, fun _ b => ?_, hS, hβ, ?_⟩, hreg'⟩
    · refine (hCF.bank_valid t).mono ?_
      intro x hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
      exact d.buyer_mem_readers _
    · exact lt_length_of_isPrefix hp₂ (sp.childR_lt _)
    refine measuredSplit_one (fun a => ?_) (fun b => ?_) ?_ (pow_pos (Section2.lam_pos k) _)
      hreg'.beta_le (fun a b hG hside => ?_) (fun a b hG hside => ?_) ?_
    · show (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) /
        (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) = 1
      exact div_self (hunit a)
    · show 0 ≤ evalReg regs'' (out.childR (φ b))
      rw [hrate]; exact sp.child_nonneg _ (hφC b)
    · show ∑ b, evalReg regs'' (out.childR (φ b)) = 1 - (1 - _)
      rw [sub_sub_cancel, ← hφ, Finset.sum_map]
      exact Finset.sum_congr rfl fun b _ => hrate b
    · -- the shortfall inside a family
      have hG' : ((grpEmb (𝔼).grpIdx t) a, (restartLam (𝔼) hp out.σ M) ((grpEmb (𝔼).grpIdx t) b)) ∈ d.G :=
        (Finset.mem_filter.mp hG).2
      have hfam : out.rs.firstFam (out.σ.symm (φ b)) = out.rs.firstFam (ψ a) := by
        rw [hφa, Equiv.symm_apply_apply]
        exact fam_eq_of_decide hside
      have := sp.plan_within (ψ a) (φ b) (hψC a) (hφC b) ((hopenφ a b).mp hG') hfam
      show (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) b))) /
          (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) +
          evalReg regs'' (out.childR (φ b)) -
        ((V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) a))) /
          (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) +
          evalReg regs'' (out.childR (φ a))) ≤
        Section4.tau (grpBuyers (𝔼).grpIdx t).card * Section2.lam k ^ 15
      rw [hplanned, hplanned, tau_eq]
      rw [← hφa, sub_div, ← hcard] at this
      linarith
    · -- the margin across the families
      have hG' : ((grpEmb (𝔼).grpIdx t) a, (restartLam (𝔼) hp out.σ M) ((grpEmb (𝔼).grpIdx t) b)) ∈ d.G :=
        (Finset.mem_filter.mp hG).2
      have hfam : out.rs.firstFam (out.σ.symm (φ b)) ≠ out.rs.firstFam (ψ a) := by
        rw [hφa, Equiv.symm_apply_apply]
        intro h
        apply hside
        show decide (out.rs.firstFam (ψ b) = .Y) = decide (out.rs.firstFam (ψ a) = .Y)
        rw [h]
      have := sp.plan_cross (ψ a) (φ b) (hψC a) (hφC b) ((hopenφ a b).mp hG') hfam
      show 4 * Section2.lam k ^ 15 ≤
        (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) a))) /
          (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) +
          evalReg regs'' (out.childR (φ a)) -
        ((V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (restartChart (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out ((grpEmb (𝔼).grpIdx t) b))) /
          (V (d.buyer ((grpEmb (𝔼).grpIdx t) a))).val (chartSet regs'' (((𝔼).secondCharts Rm.M₁ cc).bankCh t)) +
          evalReg regs'' (out.childR (φ b)))
      rw [hplanned, hplanned]
      rw [← hφa, sub_div] at this
      linarith
    · -- both families are nonempty
      have hu : 0 < u := by have := hf.u_gt; omega
      have hY := sp.sides .Y
      have hX := sp.sides .X
      have hpos3 : (0 : ℝ) ≤ 3 * (u : ℝ) / 8 := by positivity
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by exact_mod_cast hpos3.trans_lt hY)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hpos3.trans_lt hX)
      rw [mem_filter] at hx hy
      obtain ⟨by', -, hby⟩ := mem_map.mp (hψ ▸ hy.1)
      obtain ⟨bx, -, hbx⟩ := mem_map.mp (hψ ▸ hx.1)
      refine ⟨by', bx, ?_⟩
      show decide (out.rs.firstFam (ψ bx) = .Y) ≠ decide (out.rs.firstFam (ψ by') = .Y)
      rw [hbx, hby, hx.2, hy.2]
      decide
  · -- each side holds more than `3u/8` buyers of `C`
    intro b
    have hfilter : ((univ.filter fun a => (presPlan (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out SR bR t).side a = b).map ψ) =
        I.cSet.filter fun i => out.rs.firstFam i = (if b then .Y else .X) := by
      rw [← hψ, Finset.filter_map]
      congr 1
      ext a
      simp only [mem_filter, mem_univ, true_and, Function.comp]
      show decide (out.rs.firstFam (ψ a) = .Y) = b ↔ out.rs.firstFam (ψ a) = if b then .Y else .X
      cases b <;> cases out.rs.firstFam (ψ a) <;> simp
    have := sp.sides (if b then .Y else .X)
    rw [← hfilter, card_map] at this
    have h8 : (3 * u : ℝ) < 8 * ((univ.filter fun a =>
        (presPlan (𝔼) hp ((𝔼).secondCharts Rm.M₁ cc) out SR bR t).side a = b).card : ℝ) := by linarith
    exact_mod_cast h8

end PresOK

end LeanAlmostCubic.Section5.DivBridge

/-! ## The sizes of the children -/

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

section Sizes

variable {V : Fin n → CakeValuation} {d : GroupData n k} {plan : Section4.DivPlanInput n k c}
  {D : Section2.DivisionInput k c} {hk : 0 < k} {R : PrepRegs k c}

local notation "𝔼" => mkExec D d plan hk R

theorem grpBuyers_pos_side (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan) {i : Fin k}
    (hi : i ∈ plan.pos) :
    grpBuyers (𝔼).grpIdx ((𝔼).grpIdx i) = sideSet plan (plan.side i) := by
  have hiE : i ∈ (𝔼).D.posB := by show i ∈ D.posB; rw [hDpos]; exact hi
  rw [grpBuyers_pos _ hiE]
  ext i'
  show i' ∈ D.posB.filter (fun i' => D.grp₀ i' = D.grp₀ i) ↔ _
  rw [hDpos, hDgrp]
  simp only [mem_filter, sideSet, sideGrp_eq_iff]

theorem card_cSetOf_eq (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan)
    (hne : plan.pos.Nonempty) :
    (cSetOf plan).card = (grpBuyers (𝔼).grpIdx ((𝔼).grpIdx (𝔼).cB)).card := by
  have hcB := cBOf_mem plan hk hne
  rw [mem_cSetOf] at hcB
  show (cSetOf plan).card = (grpBuyers (𝔼).grpIdx ((𝔼).grpIdx (cBOf plan hk))).card
  rw [grpBuyers_pos_side (d := d) (R := R) (hk := hk) hDpos hDgrp hcB.1, hcB.2]
  rfl

theorem two_le_g' (hDpos : D.posB = plan.pos) (hne : plan.pos.Nonempty) : 2 ≤ (𝔼).g :=
  two_le_g (𝔼) (by show D.posB.Nonempty; rw [hDpos]; exact hne)

/-- The gap `s = k - |C|` is at least `1`, and `C` is not empty. -/
theorem s_bounds (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan)
    (hne : plan.pos.Nonempty) : 1 ≤ (𝔼).s ∧ (𝔼).s + 1 ≤ k := by
  have h1 := card_cSetOf_eq (R := R) (d := d) hDpos hDgrp hne (hk := hk)
  have h2 := card_grpBuyers_lt (𝔼) (two_le_g' hDpos hne) ((𝔼).grpIdx (𝔼).cB)
  have h3 : 1 ≤ (cSetOf plan).card :=
    Finset.card_pos.mpr ⟨_, cBOf_mem plan hk hne⟩
  show 1 ≤ k - (cSetOf plan).card ∧ k - (cSetOf plan).card + 1 ≤ k
  omega

/-- A positive group has at most `|C| = k - s` buyers. -/
theorem gap_of (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan)
    (hne : plan.pos.Nonempty) {regs' : List ℝ} {bankCh : Fin (𝔼).g → Chart n}
    (hnull : ∀ i t, i ∉ plan.pos → d.vc V regs' i (bankCh t) = 0) (t : Fin (𝔼).g)
    (hpos : ∀ i, (𝔼).grpIdx i = t → 0 < d.vc V regs' i (bankCh t)) :
    (grpBuyers (𝔼).grpIdx t).card + (𝔼).s ≤ k := by
  obtain ⟨i, hi⟩ := grpIdx_surj (𝔼) t
  have hip : i ∈ plan.pos := by
    by_contra h
    have := hpos i hi
    rw [hnull i t h] at this
    exact lt_irrefl _ this
  subst hi
  rw [grpBuyers_pos_side hDpos hDgrp hip]
  have h1 := card_sideSet_le_cSetOf plan (plan.side i)
  have h2 := (s_bounds (R := R) (d := d) (hk := hk) hDpos hDgrp hne).2
  show _ + (k - (cSetOf plan).card) ≤ k
  have h3 : (cSetOf plan).card ≤ k := (card_le_univ _).trans (by simp)
  omega

/-- If all buyers are positive, the smaller side has at most `s` buyers. -/
theorem side_le_of (hpos : plan.pos = univ) :
    ∃ b : Bool, (univ.filter fun i => plan.side i = b).card ≤ (𝔼).s := by
  refine ⟨!bigSide plan, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := plan.pos)
    (fun i => plan.side i = bigSide plan)
  have hneg : (plan.pos.filter fun i => ¬ plan.side i = bigSide plan) =
      univ.filter fun i => plan.side i = !bigSide plan := by
    rw [hpos]
    congr 1
    ext i
    cases plan.side i <;> cases bigSide plan <;> simp
  rw [hneg] at hsum
  show _ ≤ k - (cSetOf plan).card
  have : (cSetOf plan).card = (plan.pos.filter fun i => plan.side i = bigSide plan).card := rfl
  rw [hpos] at hsum
  simp only [card_univ, Fintype.card_fin] at hsum
  rw [this, hpos]
  omega

end Sizes

/-! ## `DivPost` after a first-attempt success -/

section DivPostFirst

variable {V : Fin n → CakeValuation} {regs regs₁ regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ} {D : Section2.DivisionInput k c}
  {hk : 0 < k} {R : PrepRegs k c}

local notation "𝔼" => mkExec D d plan hk R

theorem len_le_of {L x Δ : ℕ} (k : ℕ) (h : x ≤ L + Section2.C_seg * (k + 1) ^ 3)
    (hΔ : Δ = Section2.C_seg * (k + 1) ^ 5) : x ≤ L + Δ := by
  subst hΔ
  have : Section2.C_seg * (k + 1) ^ 3 ≤ Section2.C_seg * (k + 1) ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  omega

/-- **`DivPost` after a first-attempt success.** -/
theorem divPost_first (hd : DivIn V regs d bB lB)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank) (hne : plan.pos.Nonempty)
    (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan) (hDM : D.M₀ = d.M)
    (hDopen : ∀ i ℓ, D.openE i ℓ ↔ (i, ℓ) ∈ d.G) (hp₁ : regs <+: regs₁)
    {M₁ : Equiv.Perm (Fin k)} {cc : Fin (k + (𝔼).g) → Chart n} (hpre : regs₁ <+: regs')
    (hfull : (𝔼).FullPost V regs₁ (.firstAttemptSuccess M₁ cc) regs') :
    DivPost V regs regs' d plan lB (∑ x, (plan.cells x).length) (Section2.C_seg * (k + 1) ^ 5)
      ⟨mkChildren (𝔼).grpIdx M₁.toEmbedding (fun i => (𝔼).firstLabel cc (M₁ i))
        ((𝔼).firstBank cc) (fun _ => none), .first, (𝔼).s⟩ := by
  obtain ⟨hFP, hFO, hlen⟩ := hfull
  have hCF := first_childFacts hd hpos hDpos hDM hDopen hp₁ hpre hFP hFO
  have hnull : ∀ i, i ∉ plan.pos → d.vc V regs i d.bank = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hpos i).mpr h)) ((V _).val_nonneg _)
  obtain ⟨hs1, hsk⟩ := s_bounds (R := R) (d := d) (hk := hk) hDpos hDgrp hne
  refine divPost_of_facts hCF hs1 hsk (card_grpBuyers_lt _ (two_le_g' hDpos hne))
    (gap_of hDpos hDgrp hne (fun i t hi => val_null_bank (hnull i hi) (hCF.bank_le t)))
    (fun h => side_le_of h) (fun _ _ => rfl) (fun u h => by cases h) (fun t => ?_) (fun i => ?_)
  · exact len_le_of k (hlen _) rfl
  · show (d.labCh (M₁ i) ++ cc (Fin.castAdd (𝔼).g (M₁ i))).length ≤ _
    rw [List.length_append]
    have h1 := hd.len.2 (M₁ i)
    have h2 := len_le_of (L := ∑ x, (plan.cells x).length) k
      (hlen (Fin.castAdd (𝔼).g (M₁ i))) rfl
    omega

end DivPostFirst

/-! ## `DivPost` after a restart success -/

section DivPostRestart

variable {V : Fin n → CakeValuation} {regs regs₁ regs' regs'' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ} {D : Section2.DivisionInput k c}
  {hk : 0 < k} {R : PrepRegs k c}

local notation "𝔼" => mkExec D d plan hk R

/-- **`DivPost` after a restart success.** -/
theorem divPost_restart (hd : DivIn V regs d bB lB)
    (hpos : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank) (hne : plan.pos.Nonempty)
    (hDpos : D.posB = plan.pos) (hDgrp : D.grp₀ = sideGrp plan) (hDM : D.M₀ = d.M)
    (hDopen : ∀ i ℓ, D.openE i ℓ ↔ (i, ℓ) ∈ d.G) (hp₁ : regs <+: regs₁)
    (ef : (𝔼).Facts V regs₁) (lf : (𝔼).LabelFacts V regs₁)
    {I : Section2.SecondDivInput (𝔼).p (𝔼).g} {Ch : Section2.SecondDivCharts n (𝔼).p (𝔼).q (𝔼).g}
    {out : Section2.SecondDivOut (𝔼).p} {u : ℕ}
    (hfull : (𝔼).FullPost V regs₁ (.restartSuccess I Ch out u) regs')
    (hp : 1 ≤ (𝔼).p) {M : Equiv.Perm (Fin k)} (hM : MProp (𝔼) I Ch M)
    (hp₂ : regs' <+: regs'') {SR bR : Reg}
    (hSR : RegIs regs'' SR (1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)))
    (hbR : RegIs regs'' bR (Section2.lam k ^ 15)) :
    DivPost V regs regs'' d plan lB (∑ x, (plan.cells x).length) (Section2.C_seg * (k + 1) ^ 5)
      ⟨mkChildren (𝔼).grpIdx (restartLam (𝔼) hp out.σ M) (restartChart (𝔼) hp Ch out) Ch.bankCh
        (presOf (𝔼) hp Ch out SR bR), .restart u, (𝔼).s⟩ := by
  obtain ⟨-, h2u, hkC, hpost, ⟨M₁, cc, hCh, hlen⟩, -⟩ := hfull
  have hCF0 := restart_childFacts hd hpos hDpos hDM hDopen hp₁ ef lf h2u hpost hp hM
  have hCF := hCF0.mono hp₂
  have hnull : ∀ i, i ∉ plan.pos → d.vc V regs i d.bank = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hpos i).mpr h)) ((V _).val_nonneg _)
  obtain ⟨hs1, hsk⟩ := s_bounds (R := R) (d := d) (hk := hk) hDpos hDgrp hne
  have hL : ∀ x, (cc x).length ≤ ∑ x, (plan.cells x).length + Section2.C_seg * (k + 1) ^ 5 :=
    fun x => len_le_of k (hlen x) rfl
  refine divPost_of_facts hCF hs1 hsk (card_grpBuyers_lt _ (two_le_g' hDpos hne))
    (gap_of hDpos hDgrp hne (fun i t hi => val_null_bank (hnull i hi) (hCF.bank_le t)))
    (fun h => side_le_of h) (fun h => by cases h) (fun u' hu => ?_) (fun t => ?_) (fun i => ?_)
  · cases hu
    refine ⟨⟨(𝔼).grpIdx (𝔼).cB, ?_⟩, fun t q hq => ?_⟩
    · unfold presOf; rw [ite_eq_left rfl]; rfl
    · unfold presOf at hq
      split_ifs at hq with ht
      · subst ht
        cases hq
        exact presOK_restart hd hpos hDpos hDM hDopen hp₁ ef lf h2u hkC hpost hp hM hp₂ hSR hbR
  · subst hCh
    exact hL _
  · subst hCh
    have h1 : ∀ ℓ, (d.labCh ℓ).length ≤ lB := hd.len.2
    unfold restartChart
    by_cases hi : i ∈ (𝔼).D.posB
    · rw [restartOut_pos _ hi]
      show ((d.labCh _ ++ cc _) ++ (cc _ ++ cc _)).length ≤ _
      simp only [List.length_append]
      have := h1 (M₁ ((𝔼).pos (out.σ ((𝔼).posIdx hp i))))
      have := hL ((𝔼).labelColor (M₁ ((𝔼).pos (out.σ ((𝔼).posIdx hp i)))))
      have := hL ((𝔼).optColor (out.rs.secFam (out.σ ((𝔼).posIdx hp i)))
        (out.rs.secCopy (out.σ ((𝔼).posIdx hp i))))
      have := hL ((𝔼).optColor (out.rs.firstFam (out.σ.symm (out.σ ((𝔼).posIdx hp i))))
        (out.rs.firstCopy (out.σ.symm (out.σ ((𝔼).posIdx hp i)))))
      omega
    · rw [restartOut_null _ hi]
      show (d.labCh _ ++ cc _).length ≤ _
      rw [List.length_append]
      have := h1 (M₁ ((𝔼).nb (nullIdx (𝔼) i hi)))
      have := hL ((𝔼).labelColor (M₁ ((𝔼).nb (nullIdx (𝔼) i hi))))
      omega

end DivPostRestart

end LeanAlmostCubic.Section5.DivBridge

namespace LeanAlmostCubic.Section5.DivBridge

open Finset
open Section1 (Chart ChartValid chartSet)

variable {n k c : ℕ}

/-! ## The program -/

theorem divOK_pos {plan : Section4.DivPlanInput n k c} (h : DivOK plan) : 0 < k := by
  have := h.1; omega

theorem divOK_neZero {plan : Section4.DivPlanInput n k c} (h : DivOK plan) : NeZero k :=
  ⟨by have := h.1; omega⟩

/-- The result after a first-attempt success: one child per group, with the rounded base grants
and the group banks. -/
noncomputable def resFirst (E : Section2.ExecInput n k c) (M₁ : Equiv.Perm (Fin k))
    (cc : Fin (k + E.g) → Chart n) : DivResult n k :=
  ⟨mkChildren E.grpIdx M₁.toEmbedding (fun i => E.firstLabel cc (M₁ i)) (E.firstBank cc)
    (fun _ => none), .first, E.s⟩

/-- The result after a restart success: one child per group, with the labels of the second
division and the group banks, and the prescribed plan of `C`. -/
noncomputable def resRestart (E : Section2.ExecInput n k c) (hp : 1 ≤ E.p)
    (I : Section2.SecondDivInput E.p E.g) (Ch : Section2.SecondDivCharts n E.p E.q E.g)
    (out : Section2.SecondDivOut E.p) (u : ℕ) (SR bR : Reg) : DivResult n k :=
  ⟨mkChildren E.grpIdx (restartLam E hp out.σ (chooseM E I Ch)) (restartChart E hp Ch out)
    Ch.bankCh (presOf E hp Ch out SR bR), .restart u, E.s⟩

/-- The end of a restart success: compute the registers of the prescribed plan. -/
noncomputable def restartResM (E : Section2.ExecInput n k c) (I : Section2.SecondDivInput E.p E.g)
    (Ch : Section2.SecondDivCharts n E.p E.q E.g) (out : Section2.SecondDivOut E.p) (u : ℕ) :
    ProgM n (DivResult n k) :=
  if hp : 1 ≤ E.p then presRegsM k I out >>= fun r => pure (resRestart E hp I Ch out u r.1 r.2)
  else pure ⟨[], .first, E.s⟩

/-- The result of a division from the outcome of `executeDivisionM`. -/
noncomputable def postM (E : Section2.ExecInput n k c) :
    Section2.DivOutcome n k E.p E.q E.g → ProgM n (DivResult n k)
  | .firstAttemptSuccess M₁ cc => pure (resFirst E M₁ cc)
  | .restartSuccess I Ch out u => restartResM E I Ch out u
  | .failed => pure ⟨[], .first, E.s⟩

/-- **The division of a group with a plan.** The program checks the plan, prepares the
registers of the division, runs `executeDivisionM` on the division input `dummyD` (whose
positive buyers, groups and matching are those of the plan), and turns the outcome into child
groups. -/
noncomputable def runDiv (d : GroupData n k) (plan : Section4.DivPlanInput n k c) :
    ProgM n (DivResult n k) :=
  if h : DivOK plan then
    haveI := divOK_neZero h
    prepM d plan >>= fun R =>
      (mkExec (dummyD plan h) d plan (divOK_pos h) R).executeDivisionM >>=
        postM (mkExec (dummyD plan h) d plan (divOK_pos h) R)
  else pure ⟨[], .first, 1⟩

/-! ## The bounds -/

/-- The constant of the operation bound. -/
def C_div_a : ℕ := Section2.ExecInput.C_round_a + 20

theorem cost_first_le (k J x : ℕ) : 9 * (16 * k ^ 2 * J) * (x + 1) ≤ 160 * k ^ 2 * (x + 1) * J := by
  have e1 : 9 * (16 * k ^ 2 * J) * (x + 1) = 144 * (k ^ 2 * (x + 1) * J) := by ring
  have e2 : 160 * k ^ 2 * (x + 1) * J = 160 * (k ^ 2 * (x + 1) * J) := by ring
  omega

theorem cost_restart_le (k J u : ℕ) : 10 * (16 * k ^ 2 * J) * u ≤ 160 * k ^ 2 * u * J :=
  le_of_eq (by ring)

theorem Qexec_le {E : Section2.ExecInput n k c} (hk : 1 ≤ k) (hs : E.s ≤ k) :
    E.Qexec ≤ 160 * k ^ 3 * Section2.rounds_J k := by
  unfold Section2.ExecInput.Qexec Section2.Qloop Section2.ExecInput.T₁
  have hw : E.w₀ ≤ k := min_le_right _ _
  obtain ⟨U, hU⟩ : ∃ U, U = Section2.unitQ k := ⟨_, rfl⟩
  rw [← hU]
  have h1 : U * (E.s + E.w₀ + 1) + U * (5 * k - (E.s + 2 * E.w₀ + 1)) ≤ U * (5 * k) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : U * (5 * k) ≤ 160 * k ^ 3 * Section2.rounds_J k := by
    rw [hU, Section2.unitQ]
    have : 16 * k ^ 2 * Section2.rounds_J k * (5 * k) = 80 * (k ^ 3 * Section2.rounds_J k) := by
      ring
    have e2 : 160 * k ^ 3 * Section2.rounds_J k = 160 * (k ^ 3 * Section2.rounds_J k) := by ring
    omega
  omega

theorem prepOps_le {k c bB lB L Y : ℕ} (hc : c ≤ 4) (hY : k + bB + lB + L + 1 ≤ Y) :
    prepOps k c bB lB L ≤ 14 * Y ^ 3 := by
  unfold prepOps
  have hY1 : 1 ≤ Y := by omega
  have e1 : k * (bB + 1) ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
  have e2 : c * (k * (L + 1)) ≤ 4 * (Y * Y) :=
    Nat.mul_le_mul hc (Nat.mul_le_mul (by omega) (by omega))
  have e3 : c * (k * 1) ≤ 4 * Y := by
    have := Nat.mul_le_mul hc (show k * 1 ≤ Y by omega); omega
  have e4 : k * (k * (lB + 2)) ≤ Y * (Y * (2 * Y)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h2 : Y * Y ≤ Y ^ 3 := by
    calc Y * Y = Y ^ 2 := by ring
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h1 : Y ≤ Y ^ 3 := by simpa using Nat.pow_le_pow_right hY1 (show 1 ≤ 3 by norm_num)
  have h3 : Y * (Y * (2 * Y)) = 2 * Y ^ 3 := by ring
  omega

theorem ops_le {k c bB lB L o : ℕ} (hc : c ≤ 4)
    (ho : o ≤ Section2.ExecInput.C_round_a * (k + bB + L + 1) ^ Section2.ExecInput.d_round) :
    prepOps k c bB lB L + (o + (k + 4)) ≤ C_div_a * (k + bB + lB + L + 1) ^ 40 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = k + bB + lB + L + 1 := ⟨_, rfl⟩
  rw [← hY]
  have hY1 : 1 ≤ Y := by omega
  have hp := prepOps_le (lB := lB) (k := k) (bB := bB) (L := L) hc (le_of_eq hY.symm)
  have h3 : Y ^ 3 ≤ Y ^ 40 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h1 : Y ≤ Y ^ 40 := by simpa using Nat.pow_le_pow_right hY1 (show 1 ≤ 40 by norm_num)
  have ho' : o ≤ Section2.ExecInput.C_round_a * Y ^ 40 := by
    refine ho.trans (Nat.mul_le_mul_left _ ?_)
    unfold Section2.ExecInput.d_round
    exact Nat.pow_le_pow_left (by omega) _
  have e : C_div_a * Y ^ 40 = Section2.ExecInput.C_round_a * Y ^ 40 + 20 * Y ^ 40 := by
    unfold C_div_a; ring
  omega

/-! ## The specification -/

section Spec

variable {V : Fin n → CakeValuation} {regs : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {bB lB : ℕ}

theorem mprop_of_restartPost {E : Section2.ExecInput n k c} {regs₁ regs' : List ℝ}
    {I : Section2.SecondDivInput E.p E.g} {Ch : Section2.SecondDivCharts n E.p E.q E.g}
    {out : Section2.SecondDivOut E.p} {u : ℕ} (h : E.RestartPost V regs₁ I Ch out u regs') :
    ∃ M, MProp E I Ch M := by
  obtain ⟨hp, P, Rm, cc, m, valK, Q, regsI, hf, rfl, -, -⟩ := h
  refine ⟨Rm.M₁, fun j => rfl, fun i j => ?_, fun t => Rm.null_fixed _ (E.nb_not_mem t)⟩
  rw [hf.I_open]

/-- **The specification of the division.** -/
theorem runDiv_spec (hd : DivIn V regs d bB lB) (hplan : PlanOK V regs d plan) :
    Section2.ProgSpecR (runDiv d plan) V regs (160 * k ^ 3 * Section2.rounds_J k) (divCost 160 k)
      (C_div_a * (k + bB + lB + (∑ x, (plan.cells x).length) + 1) ^ 40)
      (fun res regs' => DivPost V regs regs' d plan lB (∑ x, (plan.cells x).length)
        (Section2.C_seg * (k + 1) ^ 5) res) := by
  have h := divOK_of hd hplan
  have hk2 := h.1
  have := divOK_neZero h
  obtain ⟨S, β, hv, hreg⟩ := hplan.valid
  have hne : plan.pos.Nonempty := ⟨_, hv.split.two_groups.choose_spec.1⟩
  unfold runDiv
  rw [dite_eq_left h]
  have hcell : ∀ a, ChartValid regs V d.readers (plan.cells a) := hv.cells_valid
  have hlenU : k + d.bank.length + (∑ x, (plan.cells x).length) + 1 ≤
      k + bB + (∑ x, (plan.cells x).length) + 1 := by have := hd.len.1; omega
  refine Section2.ProgSpecR.bind0 (prepM_spec hd hcell hv.beta_holds.1 hplan.pos_iff)
    ?_ fun R regs₁ hp₁ hR => ?_
  · have := ops_le (k := k) (bB := bB) (lB := lB) (L := ∑ x, (plan.cells x).length) (o := 0)
      hplan.c_le (Nat.zero_le _)
    omega
  obtain ⟨ef, lf⟩ := facts_true hd hplan hv hreg (divOK_pos h) hp₁ hR
  have hspec := Section2.ExecInput.executeDivisionM_full_spec ef lf
  have hcong := Section2.ExecInput.executeDivisionM_heq
    (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
      (divOK_pos h) R) (dummyD plan h) rfl rfl rfl
  have heq : (mkExec (dummyD plan h) d plan (divOK_pos h) R).executeDivisionM =
      (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
        (divOK_pos h) R).executeDivisionM := eq_of_heq hcong
  have hspec' : Section2.ProgSpecR (mkExec (dummyD plan h) d plan (divOK_pos h) R).executeDivisionM
      V regs₁
      (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
        (divOK_pos h) R).Qexec
      (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
        (divOK_pos h) R).costExec
      (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
        (divOK_pos h) R).opsExec
      ((mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
        (divOK_pos h) R).FullPost V regs₁) := by
    rw [heq]; exact hspec
  have hops := Section2.ExecInput.opsExec_le
    (mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
      (divOK_pos h) R) hk2 hplan.c_le
  have hsk : (mkExec (dummyD plan h) d plan (divOK_pos h) R).s ≤ k := Nat.sub_le _ _
  refine Section2.ProgSpecR.mono (Section2.ProgSpecR.bind_post (op₂ := k + 4)
    (c₂ := divCost 160 k) hspec' fun a regs' hpre hpost => ?_)
    (Qexec_le (by omega) hsk) ?_ fun _ _ _ hP => ⟨hP, le_rfl⟩
  · cases a with
    | firstAttemptSuccess M₁ cc =>
      refine ProgSpec.pure_le ⟨?_, ?_⟩
      · exact divPost_first (D := trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg)
          (hk := divOK_pos h) (R := R) hd hplan.pos_iff hne rfl rfl hplan.M_eq
          (fun _ _ => Iff.rfl) hp₁ hpre hpost
      · exact cost_first_le k _ _
    | restartSuccess I Ch out u =>
      have hRP := hpost.2.2.2.1
      have hp := hRP.fst
      obtain ⟨_, m, regsI, F, sp⟩ := hpost.2.2.2.2.2
      have hM0 : ∃ M, MProp (mkExec (dummyD plan h) d plan (divOK_pos h) R) I Ch M :=
        mprop_of_restartPost
          (E := mkExec (trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg) d plan
            (divOK_pos h) R) hRP
      have hM := chooseM_spec (mkExec (dummyD plan h) d plan (divOK_pos h) R) hM0
      show ProgSpec (restartResM (mkExec (dummyD plan h) d plan (divOK_pos h) R) I Ch out u) _ _ _
        _ _
      unfold restartResM
      refine ProgSpec.dite' (fun hp' => ?_) (fun hn => absurd hp hn)
      have hpk := (mkExec (dummyD plan h) d plan (divOK_pos h) R).p_le
      refine Section1.progSpec_bind0 (presRegsM_spec k I out sp.childR_lt) (by omega)
        fun r regs'' hp₂ hr => ProgSpec.pure_le ⟨?_, ?_⟩
      · exact divPost_restart
          (D := trueD V regs d plan S β hplan.M_eq hd.M_open hplan.pos_iff hv hreg)
          (hk := divOK_pos h) (R := R) hd hplan.pos_iff hne rfl rfl hplan.M_eq
          (fun _ _ => Iff.rfl) hp₁ ef lf hpost hp hM hp₂ hr.1 hr.2
      · exact cost_restart_le k _ u
    | failed => exact hpost.elim
  · have := ops_le (lB := lB) hplan.c_le (hops.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hlenU _)))
    omega

end Spec

end LeanAlmostCubic.Section5.DivBridge

namespace LeanAlmostCubic.Section5

/-- **The division of Section 2 as a `DivisionRunner`.** -/
noncomputable def divisionRunner : DivisionRunner where
  C_div_q := 160
  C_div_a := DivBridge.C_div_a
  d_div := 40
  C_div_seg := Section2.C_seg
  run := fun d plan => DivBridge.runDiv d plan
  spec := fun _ _ _ _ _ _ hd hplan => DivBridge.runDiv_spec hd hplan

end LeanAlmostCubic.Section5
