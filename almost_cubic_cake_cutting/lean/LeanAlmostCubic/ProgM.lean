import LeanAlmostCubic.Model
import Mathlib.Data.Nat.Size

/-!
# A register-allocating program monad with a Hoare logic

Writing protocol phases directly as `RWProg n` trees is impractical, since every instruction must
know the index of the register that its result will occupy, and every continuation must be
threaded by hand. This module provides the following.

* The continuation-passing monad `ProgM n α`. A program fragment receives the number `s` of
  registers written so far and a continuation. Every instruction that writes a register returns
  its index `s` and passes `s + 1` on, so registers are allocated automatically (each register is
  written exactly once) and protocol phases can be written in `do`-notation. The whole program is
  `ProgM.toRWProg`.
* The specification `ProgSpec m V regs qCost opCost Post`. Started from register file `regs` on
  profile `V`, the fragment `m` uses at most `qCost` queries and at most `opCost` arithmetic
  operations and comparisons before it hands a result `a` and a register file `regs'` that extends
  `regs` and satisfies `Post a regs'` to its continuation.
* The structural rules `ProgSpec.pure`, `ProgSpec.bind`, `ProgSpec.map`, `ProgSpec.mono` (and
  `ProgSpec.weaken`, `ProgSpec.prefix`), `ProgSpec.ite`, `ProgSpec.dite`, `ProgSpec.cond`, and
  `ProgSpec.toRWProg`, which turns a specification of a whole program into `MustSucceedWithin`
  (and `ProgSpec.runsWithinQueriesAndOps`, which gives `RunsWithinQueriesAndOps`).
* The primitive instructions, each with a weakest-precondition lemma `emitX_wp` and a Hoare-style
  lemma `emitX_spec`.
* Derived combinators `emitNeg`, `emitEq`, `emitNeZero`, `emitAbs`, `emitMin`, `emitMax`, and
  `emitPowNat` (binary exponentiation with `2 log₂ e + 1` operations).
* Loop rules for `List.foldlM`, `List.mapM`, `Fin.foldlM`, `List.forM`, and `for` loops over lists
  (`forIn`): if every step preserves an invariant within a fixed budget, then a loop of `L` steps
  stays within `L` times this budget.

## Two proof styles

`ProgSpec.bind` adds up the budgets of its two parts. It suits term-mode proofs, where the budgets
are computed from the leaves and one `ProgSpec.mono` at the top fits them to the target. In
tactic proofs with `refine`, the budget of a continuation cannot be left open, so we use the
budget-passing rules instead: `ProgSpec.bind_sub` hands the continuation what is left of the
budget, `ProgSpec.ite'` and `ProgSpec.dite'` give both branches the same budget, and
`ProgSpec.pure_le` closes a branch within any budget. The examples at the end of this file show
both styles.
-/

namespace LeanAlmostCubic

/-! ### The monad -/

/-- A program fragment for `n` buyers that returns a value of type `α`. Given the number `s` of
registers written so far and a continuation `k`, it builds an `RWProg n`, and it calls `k a s'`
with its result `a` and the new number `s'` of registers. -/
structure ProgM (n : ℕ) (α : Type) where
  build : ℕ → (α → ℕ → RWProg n) → RWProg n

namespace ProgM

variable {n : ℕ}

instance : Monad (ProgM n) where
  pure a := ⟨fun s k => k a s⟩
  bind m f := ⟨fun s k => m.build s (fun a s' => (f a).build s' k)⟩

instance : LawfulMonad (ProgM n) :=
  LawfulMonad.mk' (ProgM n)
    (id_map := fun _ => rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun _ _ _ => rfl)

@[simp]
lemma build_pure {α : Type} (a : α) (s : ℕ) (k : α → ℕ → RWProg n) :
    (pure a : ProgM n α).build s k = k a s := rfl

@[simp]
lemma build_bind {α β : Type} (m : ProgM n α) (f : α → ProgM n β) (s : ℕ)
    (k : β → ℕ → RWProg n) :
    (m >>= f).build s k = m.build s (fun a s' => (f a).build s' k) := rfl

@[simp]
lemma build_map {α β : Type} (f : α → β) (m : ProgM n α) (s : ℕ) (k : β → ℕ → RWProg n) :
    (f <$> m).build s k = m.build s (fun a s' => k (f a) s') := rfl

/-- The whole program: it starts from the empty register file and halts with the bundles that
`m` returns. -/
def toRWProg (m : ProgM n (Fin n → List RegInterval)) : RWProg n :=
  m.build 0 (fun bundles _ => .done bundles)

end ProgM

variable {n : ℕ}

/-! ### Specifications -/

/-- Hoare-style specification of a program fragment. Started from register file `regs` on
profile `V`, the fragment `m` performs only valid operations and queries, and along every legal
choice of cut replies it uses at most `qCost` queries and at most `opCost` arithmetic operations
and comparisons before it passes a result `a` and a register file `regs'` with `regs <+: regs'`
and `Post a regs'` to its continuation. Formally, `m` must succeed with every continuation that
must succeed from every such `a` and `regs'` within the remaining budgets `qRem` and `opRem`. -/
def ProgSpec {α : Type} (m : ProgM n α) (V : Fin n → CakeValuation) (regs : List ℝ)
    (qCost opCost : ℕ) (Post : α → List ℝ → Prop) : Prop :=
  ∀ (k : α → ℕ → RWProg n) (qRem opRem : ℕ),
    (∀ (a : α) (regs' : List ℝ), regs.IsPrefix regs' → Post a regs' →
      MustSucceedWithin (k a regs'.length) V regs' qRem opRem) →
    MustSucceedWithin (m.build regs.length k) V regs (qCost + qRem) (opCost + opRem)

section Rules

variable {α β : Type} {V : Fin n → CakeValuation} {regs : List ℝ}

theorem ProgSpec.pure {a : α} {Post : α → List ℝ → Prop} (h : Post a regs) :
    ProgSpec (Pure.pure a : ProgM n α) V regs 0 0 Post := by
  intro k qRem opRem hk
  rw [Nat.zero_add, Nat.zero_add]
  exact hk a regs (List.prefix_refl regs) h

/-- Budget and postcondition weakening. -/
theorem ProgSpec.mono {m : ProgM n α} {q₁ q₂ op₁ op₂ : ℕ} {Post₁ Post₂ : α → List ℝ → Prop}
    (hq : q₁ ≤ q₂) (hop : op₁ ≤ op₂)
    (hPost : ∀ a regs', regs.IsPrefix regs' → Post₁ a regs' → Post₂ a regs')
    (h : ProgSpec m V regs q₁ op₁ Post₁) : ProgSpec m V regs q₂ op₂ Post₂ := by
  intro k qRem opRem hk
  exact (h k qRem opRem fun a regs' hp h₁ => hk a regs' hp (hPost a regs' hp h₁)).mono
    (by omega) (by omega)

/-- Postcondition weakening. -/
theorem ProgSpec.weaken {m : ProgM n α} {q op : ℕ} {Post₁ Post₂ : α → List ℝ → Prop}
    (h : ProgSpec m V regs q op Post₁)
    (hPost : ∀ a regs', regs.IsPrefix regs' → Post₁ a regs' → Post₂ a regs') :
    ProgSpec m V regs q op Post₂ :=
  h.mono le_rfl le_rfl hPost

/-- The final register file always extends the initial one. -/
theorem ProgSpec.prefix {m : ProgM n α} {q op : ℕ} {Post : α → List ℝ → Prop}
    (h : ProgSpec m V regs q op Post) :
    ProgSpec m V regs q op fun a regs' => regs.IsPrefix regs' ∧ Post a regs' :=
  h.weaken fun _ _ hp h' => ⟨hp, h'⟩

/-- Sequential composition: the budgets add up. -/
theorem ProgSpec.bind {m : ProgM n α} {f : α → ProgM n β} {q₁ op₁ q₂ op₂ : ℕ}
    {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs q₁ op₁ Post₁)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpec (f a) V regs₁ q₂ op₂ Post₂) :
    ProgSpec (m >>= f) V regs (q₁ + q₂) (op₁ + op₂) Post₂ := by
  intro k qRem opRem hk
  exact (hm (fun a s' => (f a).build s' k) (q₂ + qRem) (op₂ + opRem) fun a regs₁ hp₁ h₁ =>
    hf a regs₁ hp₁ h₁ k qRem opRem fun b regs₂ hp₂ h₂ =>
      hk b regs₂ (hp₁.trans hp₂) h₂).mono (by omega) (by omega)

/-- Sequential composition into given budgets. -/
theorem ProgSpec.bind_le {m : ProgM n α} {f : α → ProgM n β} {q₁ op₁ q₂ op₂ q op : ℕ}
    {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs q₁ op₁ Post₁)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpec (f a) V regs₁ q₂ op₂ Post₂)
    (hq : q₁ + q₂ ≤ q) (hop : op₁ + op₂ ≤ op) :
    ProgSpec (m >>= f) V regs q op Post₂ :=
  (ProgSpec.bind hm hf).mono hq hop fun _ _ _ h => h

/-- Sequential composition in budget-passing style: the continuation gets what is left of the
budget. All budgets are determined by `hm` and the goal, so this rule works well with `refine`. -/
theorem ProgSpec.bind_sub {m : ProgM n α} {f : α → ProgM n β} {q₁ op₁ q op : ℕ}
    {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs q₁ op₁ Post₁) (hq : q₁ ≤ q) (hop : op₁ ≤ op)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpec (f a) V regs₁ (q - q₁) (op - op₁) Post₂) :
    ProgSpec (m >>= f) V regs q op Post₂ :=
  ProgSpec.bind_le hm hf (by omega) (by omega)

/-- `ProgSpec.pure` within any budget. -/
theorem ProgSpec.pure_le {a : α} {q op : ℕ} {Post : α → List ℝ → Prop} (h : Post a regs) :
    ProgSpec (Pure.pure a : ProgM n α) V regs q op Post :=
  (ProgSpec.pure h).mono (Nat.zero_le _) (Nat.zero_le _) fun _ _ _ h => h

theorem ProgSpec.map {m : ProgM n α} {f : α → β} {q op : ℕ} {Post₁ : α → List ℝ → Prop}
    {Post₂ : β → List ℝ → Prop} (h : ProgSpec m V regs q op Post₁)
    (hf : ∀ a regs', regs.IsPrefix regs' → Post₁ a regs' → Post₂ (f a) regs') :
    ProgSpec (f <$> m) V regs q op Post₂ := by
  intro k qRem opRem hk
  exact h (fun a s' => k (f a) s') qRem opRem fun a regs' hp h₁ =>
    hk (f a) regs' hp (hf a regs' hp h₁)

/-- Branching on a decidable proposition costs the larger of the two budgets. -/
theorem ProgSpec.ite {c : Prop} [Decidable c] {m₁ m₂ : ProgM n α} {q₁ op₁ q₂ op₂ : ℕ}
    {Post : α → List ℝ → Prop}
    (h₁ : c → ProgSpec m₁ V regs q₁ op₁ Post) (h₂ : ¬c → ProgSpec m₂ V regs q₂ op₂ Post) :
    ProgSpec (if c then m₁ else m₂) V regs (max q₁ q₂) (max op₁ op₂) Post := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact (h₁ hc).mono (le_max_left _ _) (le_max_left _ _) fun _ _ _ h => h
  · rw [ite_eq_right hc]
    exact (h₂ hc).mono (le_max_right _ _) (le_max_right _ _) fun _ _ _ h => h

theorem ProgSpec.dite {c : Prop} [Decidable c] {m₁ : c → ProgM n α} {m₂ : ¬c → ProgM n α}
    {q₁ op₁ q₂ op₂ : ℕ} {Post : α → List ℝ → Prop}
    (h₁ : ∀ hc : c, ProgSpec (m₁ hc) V regs q₁ op₁ Post)
    (h₂ : ∀ hc : ¬c, ProgSpec (m₂ hc) V regs q₂ op₂ Post) :
    ProgSpec (if hc : c then m₁ hc else m₂ hc) V regs (max q₁ q₂) (max op₁ op₂) Post := by
  by_cases hc : c
  · rw [dite_eq_left hc]
    exact (h₁ hc).mono (le_max_left _ _) (le_max_left _ _) fun _ _ _ h => h
  · rw [dite_eq_right hc]
    exact (h₂ hc).mono (le_max_right _ _) (le_max_right _ _) fun _ _ _ h => h

/-- Branching on a decidable proposition in budget-passing style: both branches get the same
budget. -/
theorem ProgSpec.ite' {c : Prop} [Decidable c] {m₁ m₂ : ProgM n α} {q op : ℕ}
    {Post : α → List ℝ → Prop}
    (h₁ : c → ProgSpec m₁ V regs q op Post) (h₂ : ¬c → ProgSpec m₂ V regs q op Post) :
    ProgSpec (if c then m₁ else m₂) V regs q op Post := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact h₁ hc
  · rw [ite_eq_right hc]
    exact h₂ hc

theorem ProgSpec.dite' {c : Prop} [Decidable c] {m₁ : c → ProgM n α} {m₂ : ¬c → ProgM n α}
    {q op : ℕ} {Post : α → List ℝ → Prop}
    (h₁ : ∀ hc : c, ProgSpec (m₁ hc) V regs q op Post)
    (h₂ : ∀ hc : ¬c, ProgSpec (m₂ hc) V regs q op Post) :
    ProgSpec (if hc : c then m₁ hc else m₂ hc) V regs q op Post := by
  by_cases hc : c
  · rw [dite_eq_left hc]
    exact h₁ hc
  · rw [dite_eq_right hc]
    exact h₂ hc

/-- Branching on a Boolean with `bif`. (For `if b then ...` with `b : Bool`, use `ProgSpec.ite`
with `c := b = true`.) -/
theorem ProgSpec.cond {b : Bool} {m₁ m₂ : ProgM n α} {q₁ op₁ q₂ op₂ : ℕ}
    {Post : α → List ℝ → Prop}
    (h₁ : b = true → ProgSpec m₁ V regs q₁ op₁ Post)
    (h₂ : b = false → ProgSpec m₂ V regs q₂ op₂ Post) :
    ProgSpec (bif b then m₁ else m₂) V regs (max q₁ q₂) (max op₁ op₂) Post := by
  cases b
  · exact (h₂ rfl).mono (le_max_right _ _) (le_max_right _ _) fun _ _ _ h => h
  · exact (h₁ rfl).mono (le_max_left _ _) (le_max_left _ _) fun _ _ _ h => h

/-- A whole program whose returned bundles are valid and form a complete, exactly envy-free
allocation must succeed within its budgets. -/
theorem ProgSpec.toRWProg {m : ProgM n (Fin n → List RegInterval)} {qBudget opBudget : ℕ}
    (h : ProgSpec m V [] qBudget opBudget fun bundles regs' =>
      ValidRegBundles regs' bundles ∧ IsCompleteEnvyFree V (evalAlloc regs' bundles)) :
    MustSucceedWithin m.toRWProg V [] qBudget opBudget :=
  h (fun bundles _ => .done bundles) 0 0 fun _ _ _ hok => .done hok.1 hok.2

theorem ProgSpec.runsWithinQueriesAndOps {m : ProgM n (Fin n → List RegInterval)}
    {qBudget opBudget : ℕ}
    (h : ∀ V : Fin n → CakeValuation, ProgSpec m V [] qBudget opBudget fun bundles regs' =>
      ValidRegBundles regs' bundles ∧ IsCompleteEnvyFree V (evalAlloc regs' bundles)) :
    RunsWithinQueriesAndOps m.toRWProg qBudget opBudget :=
  fun V => (h V).toRWProg

end Rules

/-! ### Primitive instructions -/

/-- Append the result of an arithmetic operation to the register file and return its
register. -/
def emitArith (op : ArithOp) : ProgM n Reg := ⟨fun s k => .arith op (k s (s + 1))⟩

def emitConst (q : ℚ) : ProgM n Reg := emitArith (.const q)

def emitNat (m : ℕ) : ProgM n Reg := emitConst (m : ℚ)

def emitInt (z : ℤ) : ProgM n Reg := emitConst (z : ℚ)

def emitAdd (r₁ r₂ : Reg) : ProgM n Reg := emitArith (.add r₁ r₂)

def emitSub (r₁ r₂ : Reg) : ProgM n Reg := emitArith (.sub r₁ r₂)

def emitMul (r₁ r₂ : Reg) : ProgM n Reg := emitArith (.mul r₁ r₂)

def emitDiv (r₁ r₂ : Reg) : ProgM n Reg := emitArith (.div r₁ r₂)

/-- Compare two registers and return the outcome. -/
def emitCmp (op : CmpOp) : ProgM n Bool := ⟨fun s k => .cmp op (k true s) (k false s)⟩

def emitLt (r₁ r₂ : Reg) : ProgM n Bool := emitCmp (.lt r₁ r₂)

def emitLe (r₁ r₂ : Reg) : ProgM n Bool := emitCmp (.le r₁ r₂)

/-- Ask `buyer` for `V_buyer([a, b])`, where `a` and `b` are the contents of `ra` and `rb`. -/
def emitEval (buyer : Fin n) (ra rb : Reg) : ProgM n Reg :=
  ⟨fun s k => .eval buyer ra rb (k s (s + 1))⟩

/-- Ask `buyer` for a point `b ∈ [a, 1]` with `V_buyer([a, b]) = t`, where `a` and `t` are the
contents of `ra` and `rt`. -/
def emitCut (buyer : Fin n) (ra rt : Reg) : ProgM n Reg :=
  ⟨fun s k => .cut buyer ra rt (k s (s + 1))⟩

section Primitives

variable {V : Fin n → CakeValuation} {regs : List ℝ}

lemma lt_length_append_singleton (regs : List ℝ) (x : ℝ) : regs.length < (regs ++ [x]).length := by
  simp

theorem emitArith_wp {op : ArithOp} {Post : Reg → List ℝ → Prop} (hv : ValidArithOp regs op)
    (hPost : Post regs.length (regs ++ [evalArithOp regs op])) :
    ProgSpec (emitArith op) V regs 0 1 Post := by
  intro k qRem opRem hk
  have hnext := hk regs.length _ (List.prefix_append _ _) hPost
  rw [List.length_append, List.length_singleton] at hnext
  rw [Nat.zero_add]
  exact .arith (by omega) hv (by rwa [Nat.add_sub_cancel_left])

theorem emitArith_spec {op : ArithOp} (hv : ValidArithOp regs op) :
    ProgSpec (emitArith op) V regs 0 1 fun r regs' =>
      r < regs'.length ∧ evalReg regs' r = evalArithOp regs op :=
  emitArith_wp hv ⟨lt_length_append_singleton _ _, evalReg_append_last _ _⟩

theorem emitConst_wp (q : ℚ) {Post : Reg → List ℝ → Prop}
    (hPost : Post regs.length (regs ++ [(q : ℝ)])) : ProgSpec (emitConst q) V regs 0 1 Post :=
  emitArith_wp trivial hPost

theorem emitConst_spec (q : ℚ) :
    ProgSpec (emitConst q) V regs 0 1 fun r regs' => r < regs'.length ∧ evalReg regs' r = q :=
  emitArith_spec trivial

theorem emitNat_spec (m : ℕ) :
    ProgSpec (emitNat m) V regs 0 1 fun r regs' => r < regs'.length ∧ evalReg regs' r = m :=
  (emitConst_spec (m : ℚ)).weaken fun _ _ _ ⟨hr, hv⟩ => ⟨hr, by rw [hv, Rat.cast_natCast]⟩

theorem emitInt_spec (z : ℤ) :
    ProgSpec (emitInt z) V regs 0 1 fun r regs' => r < regs'.length ∧ evalReg regs' r = z :=
  (emitConst_spec (z : ℚ)).weaken fun _ _ _ ⟨hr, hv⟩ => ⟨hr, by rw [hv, Rat.cast_intCast]⟩

theorem emitAdd_wp {r₁ r₂ : Reg} {Post : Reg → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hPost : Post regs.length (regs ++ [evalReg regs r₁ + evalReg regs r₂])) :
    ProgSpec (emitAdd r₁ r₂) V regs 0 1 Post :=
  emitArith_wp ⟨h₁, h₂⟩ hPost

theorem emitAdd_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitAdd r₁ r₂) V regs 0 1 fun r regs' =>
      r < regs'.length ∧ evalReg regs' r = evalReg regs r₁ + evalReg regs r₂ :=
  emitArith_spec ⟨h₁, h₂⟩

theorem emitSub_wp {r₁ r₂ : Reg} {Post : Reg → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hPost : Post regs.length (regs ++ [evalReg regs r₁ - evalReg regs r₂])) :
    ProgSpec (emitSub r₁ r₂) V regs 0 1 Post :=
  emitArith_wp ⟨h₁, h₂⟩ hPost

theorem emitSub_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitSub r₁ r₂) V regs 0 1 fun r regs' =>
      r < regs'.length ∧ evalReg regs' r = evalReg regs r₁ - evalReg regs r₂ :=
  emitArith_spec ⟨h₁, h₂⟩

theorem emitMul_wp {r₁ r₂ : Reg} {Post : Reg → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hPost : Post regs.length (regs ++ [evalReg regs r₁ * evalReg regs r₂])) :
    ProgSpec (emitMul r₁ r₂) V regs 0 1 Post :=
  emitArith_wp ⟨h₁, h₂⟩ hPost

theorem emitMul_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitMul r₁ r₂) V regs 0 1 fun r regs' =>
      r < regs'.length ∧ evalReg regs' r = evalReg regs r₁ * evalReg regs r₂ :=
  emitArith_spec ⟨h₁, h₂⟩

theorem emitDiv_wp {r₁ r₂ : Reg} {Post : Reg → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hz : evalReg regs r₂ ≠ 0)
    (hPost : Post regs.length (regs ++ [evalReg regs r₁ / evalReg regs r₂])) :
    ProgSpec (emitDiv r₁ r₂) V regs 0 1 Post :=
  emitArith_wp ⟨h₁, h₂, hz⟩ hPost

theorem emitDiv_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length)
    (hz : evalReg regs r₂ ≠ 0) :
    ProgSpec (emitDiv r₁ r₂) V regs 0 1 fun r regs' =>
      r < regs'.length ∧ evalReg regs' r = evalReg regs r₁ / evalReg regs r₂ :=
  emitArith_spec ⟨h₁, h₂, hz⟩

theorem emitCmp_wp {op : CmpOp} {Post : Bool → List ℝ → Prop} (hv : ValidCmpOp regs op)
    (hPost : Post (evalCmpOp regs op) regs) : ProgSpec (emitCmp op) V regs 0 1 Post := by
  intro k qRem opRem hk
  have hnext := hk _ regs (List.prefix_refl regs) hPost
  rw [Nat.zero_add]
  refine .cmp (by omega) hv ?_
  rw [Nat.add_sub_cancel_left]
  cases hb : evalCmpOp regs op <;> rw [hb] at hnext <;> exact hnext

theorem emitLt_wp {r₁ r₂ : Reg} {Post : Bool → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hPost : Post (decide (evalReg regs r₁ < evalReg regs r₂)) regs) :
    ProgSpec (emitLt r₁ r₂) V regs 0 1 Post :=
  emitCmp_wp ⟨h₁, h₂⟩ hPost

theorem emitLt_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitLt r₁ r₂) V regs 0 1 fun b regs' => regs' = regs ∧
      (b = true ↔ evalReg regs r₁ < evalReg regs r₂) ∧
      (b = false ↔ evalReg regs r₂ ≤ evalReg regs r₁) :=
  emitLt_wp h₁ h₂ ⟨rfl, by simp, by simp⟩

theorem emitLe_wp {r₁ r₂ : Reg} {Post : Bool → List ℝ → Prop} (h₁ : r₁ < regs.length)
    (h₂ : r₂ < regs.length) (hPost : Post (decide (evalReg regs r₁ ≤ evalReg regs r₂)) regs) :
    ProgSpec (emitLe r₁ r₂) V regs 0 1 Post :=
  emitCmp_wp ⟨h₁, h₂⟩ hPost

theorem emitLe_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitLe r₁ r₂) V regs 0 1 fun b regs' => regs' = regs ∧
      (b = true ↔ evalReg regs r₁ ≤ evalReg regs r₂) ∧
      (b = false ↔ evalReg regs r₂ < evalReg regs r₁) :=
  emitLe_wp h₁ h₂ ⟨rfl, by simp, by simp⟩

theorem emitEval_wp (buyer : Fin n) {ra rb : Reg} {Post : Reg → List ℝ → Prop}
    (ha : ra < regs.length) (hb : rb < regs.length) (h0 : 0 ≤ evalReg regs ra)
    (hab : evalReg regs ra ≤ evalReg regs rb) (h1 : evalReg regs rb ≤ 1)
    (hPost : Post regs.length
      (regs ++ [(V buyer).val (Set.Icc (evalReg regs ra) (evalReg regs rb))])) :
    ProgSpec (emitEval buyer ra rb) V regs 1 0 Post := by
  intro k qRem opRem hk
  have hnext := hk regs.length _ (List.prefix_append _ _) hPost
  rw [List.length_append, List.length_singleton] at hnext
  rw [Nat.zero_add]
  exact .eval (by omega) ha hb h0 hab h1 (by rwa [Nat.add_sub_cancel_left])

theorem emitEval_spec (buyer : Fin n) {ra rb : Reg} (ha : ra < regs.length)
    (hb : rb < regs.length) (h0 : 0 ≤ evalReg regs ra) (hab : evalReg regs ra ≤ evalReg regs rb)
    (h1 : evalReg regs rb ≤ 1) :
    ProgSpec (emitEval buyer ra rb) V regs 1 0 fun r regs' => r < regs'.length ∧
      evalReg regs' r = (V buyer).val (Set.Icc (evalReg regs ra) (evalReg regs rb)) :=
  emitEval_wp buyer ha hb h0 hab h1 ⟨lt_length_append_singleton _ _, evalReg_append_last _ _⟩

theorem emitCut_wp (buyer : Fin n) {ra rt : Reg} {Post : Reg → List ℝ → Prop}
    (ha : ra < regs.length) (ht : rt < regs.length) (ha0 : 0 ≤ evalReg regs ra)
    (ha1 : evalReg regs ra ≤ 1) (ht0 : 0 ≤ evalReg regs rt)
    (ht1 : evalReg regs rt ≤ (V buyer).val (Set.Icc (evalReg regs ra) 1))
    (hPost : ∀ b : ℝ, evalReg regs ra ≤ b → b ≤ 1 →
      (V buyer).val (Set.Icc (evalReg regs ra) b) = evalReg regs rt →
      Post regs.length (regs ++ [b])) :
    ProgSpec (emitCut buyer ra rt) V regs 1 0 Post := by
  intro k qRem opRem hk
  rw [Nat.zero_add]
  refine .cut (by omega) ha ht ha0 ha1 ht0 ht1 fun b hb hb1 hval => ?_
  have hnext := hk regs.length _ (List.prefix_append _ _) (hPost b hb hb1 hval)
  rw [List.length_append, List.length_singleton] at hnext
  rwa [Nat.add_sub_cancel_left]

theorem emitCut_spec (buyer : Fin n) {ra rt : Reg} (ha : ra < regs.length)
    (ht : rt < regs.length) (ha0 : 0 ≤ evalReg regs ra) (ha1 : evalReg regs ra ≤ 1)
    (ht0 : 0 ≤ evalReg regs rt)
    (ht1 : evalReg regs rt ≤ (V buyer).val (Set.Icc (evalReg regs ra) 1)) :
    ProgSpec (emitCut buyer ra rt) V regs 1 0 fun r regs' => r < regs'.length ∧
      evalReg regs ra ≤ evalReg regs' r ∧ evalReg regs' r ≤ 1 ∧
      (V buyer).val (Set.Icc (evalReg regs ra) (evalReg regs' r)) = evalReg regs rt :=
  emitCut_wp buyer ha ht ha0 ha1 ht0 ht1 fun b hb hb1 hval => by
    simp only [evalReg_append_last]
    exact ⟨lt_length_append_singleton _ _, hb, hb1, hval⟩

end Primitives

/-! ### Derived combinators -/

/-- `-r`, computed as `0 - r`. -/
def emitNeg (r : Reg) : ProgM n Reg := do
  let z ← emitConst 0
  emitSub z r

/-- Whether `r₁ = r₂`, tested as `r₁ ≤ r₂` and then `r₂ ≤ r₁`. -/
def emitEq (r₁ r₂ : Reg) : ProgM n Bool := do
  let b ← emitLe r₁ r₂
  if b then emitLe r₂ r₁ else pure false

/-- Whether `r ≠ 0`, tested as `r < 0` and then `0 < r`, given a register `zZero` holding `0`. -/
def emitNeZero (r zZero : Reg) : ProgM n Bool := do
  let b ← emitLt r zZero
  if b then pure true else emitLt zZero r

/-- `|r|`, given a register `zZero` holding `0`. -/
def emitAbs (r zZero : Reg) : ProgM n Reg := do
  let b ← emitLt r zZero
  if b then emitSub zZero r else pure r

/-- The register holding `min r₁ r₂`. No register is written. -/
def emitMin (r₁ r₂ : Reg) : ProgM n Reg := do
  let b ← emitLe r₁ r₂
  pure (if b then r₁ else r₂)

/-- The register holding `max r₁ r₂`. No register is written. -/
def emitMax (r₁ r₂ : Reg) : ProgM n Reg := do
  let b ← emitLe r₁ r₂
  pure (if b then r₂ else r₁)

/-- `r ^ e` by binary exponentiation: `r ^ e = (r ^ ⌊e / 2⌋) ^ 2 * r ^ (e % 2)`. It uses at most
`2 log₂ e + 1` multiplications and constants (`emitPowNat_spec`). -/
def emitPowNat (r : Reg) : ℕ → ProgM n Reg
  | 0 => emitConst 1
  | 1 => pure r
  | e + 2 => do
    let h ← emitPowNat r ((e + 2) / 2)
    let sq ← emitMul h h
    if (e + 2) % 2 = 0 then pure sq else emitMul sq r

section Derived

variable {V : Fin n → CakeValuation} {regs : List ℝ}

theorem emitNeg_spec {r : Reg} (hr : r < regs.length) :
    ProgSpec (emitNeg r) V regs 0 2 fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = -evalReg regs r := by
  refine ProgSpec.bind_le (emitConst_spec 0) (fun z regs₁ hp₁ ⟨hz, hzv⟩ => ?_)
    (q₂ := 0) (op₂ := 1) le_rfl le_rfl
  refine (emitSub_spec hz (lt_length_of_isPrefix hp₁ hr)).weaken
    fun out regs₂ _ ⟨ho, hv⟩ => ⟨ho, ?_⟩
  rw [hv, hzv, evalReg_of_isPrefix hp₁ hr]
  simp

theorem emitEq_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitEq r₁ r₂) V regs 0 2 fun b regs' =>
      regs' = regs ∧ (b = true ↔ evalReg regs r₁ = evalReg regs r₂) := by
  refine ProgSpec.bind_le (emitLe_spec h₁ h₂) (fun b regs₁ _ ⟨hregs₁, hle, hgt⟩ => ?_)
    (q₂ := max 0 0) (op₂ := max 1 0) (by norm_num) (by norm_num)
  subst hregs₁
  refine ProgSpec.ite (fun hb => ?_) (fun hb => ?_)
  · refine (emitLe_spec h₂ h₁).weaken fun b' regs₂ _ ⟨hregs₂, hle', _⟩ => ⟨hregs₂, ?_⟩
    rw [hle']
    exact ⟨fun h => le_antisymm (hle.mp hb) h, fun h => h.ge⟩
  · refine ProgSpec.pure ⟨rfl, ?_⟩
    have hb' : b = false := by simpa using hb
    have := hgt.mp hb'
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => this.ne h.symm

theorem emitNeZero_spec {r zZero : Reg} (hr : r < regs.length) (hz : zZero < regs.length)
    (hz0 : evalReg regs zZero = 0) :
    ProgSpec (emitNeZero r zZero) V regs 0 2 fun b regs' =>
      regs' = regs ∧ (b = true ↔ evalReg regs r ≠ 0) := by
  refine ProgSpec.bind_le (emitLt_spec hr hz) (fun b regs₁ _ ⟨hregs₁, hlt, hge⟩ => ?_)
    (q₂ := max 0 0) (op₂ := max 0 1) (by norm_num) (by norm_num)
  subst hregs₁
  refine ProgSpec.ite (fun hb => ?_) (fun hb => ?_)
  · refine ProgSpec.pure ⟨rfl, ?_⟩
    have hneg := hlt.mp hb
    rw [hz0] at hneg
    exact ⟨fun _ => hneg.ne, fun _ => rfl⟩
  · refine (emitLt_spec hz hr).weaken fun b' regs₂ _ ⟨hregs₂, hlt', _⟩ => ⟨hregs₂, ?_⟩
    have hnn := hge.mp (by simpa using hb)
    rw [hz0] at hnn
    rw [hlt', hz0]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hnn (Ne.symm h)⟩

theorem emitAbs_spec {r zZero : Reg} (hr : r < regs.length) (hz : zZero < regs.length)
    (hz0 : evalReg regs zZero = 0) :
    ProgSpec (emitAbs r zZero) V regs 0 2 fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = |evalReg regs r| := by
  refine ProgSpec.bind_le (emitLt_spec hr hz) (fun b regs₁ _ ⟨hregs₁, hlt, hge⟩ => ?_)
    (q₂ := max 0 0) (op₂ := max 1 0) (by norm_num) (by norm_num)
  subst hregs₁
  refine ProgSpec.ite (fun hb => ?_) (fun hb => ?_)
  · refine (emitSub_spec hz hr).weaken fun out regs₂ _ ⟨ho, hv⟩ => ⟨ho, ?_⟩
    have hneg := hlt.mp hb
    rw [hz0] at hneg
    rw [hv, hz0, zero_sub, abs_of_neg hneg]
  · refine ProgSpec.pure ⟨hr, ?_⟩
    have hnn := hge.mp (by simpa using hb)
    rw [hz0] at hnn
    rw [abs_of_nonneg hnn]

theorem emitMin_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitMin r₁ r₂) V regs 0 1 fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = min (evalReg regs r₁) (evalReg regs r₂) := by
  refine ProgSpec.bind_le (emitLe_spec h₁ h₂) (fun b regs₁ _ ⟨hregs₁, hle, hgt⟩ => ?_)
    (q₂ := 0) (op₂ := 0) le_rfl le_rfl
  subst hregs₁
  refine ProgSpec.pure ?_
  cases b
  · exact ⟨h₂, (min_eq_right (hgt.mp rfl).le).symm⟩
  · exact ⟨h₁, (min_eq_left (hle.mp rfl)).symm⟩

theorem emitMax_spec {r₁ r₂ : Reg} (h₁ : r₁ < regs.length) (h₂ : r₂ < regs.length) :
    ProgSpec (emitMax r₁ r₂) V regs 0 1 fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = max (evalReg regs r₁) (evalReg regs r₂) := by
  refine ProgSpec.bind_le (emitLe_spec h₁ h₂) (fun b regs₁ _ ⟨hregs₁, hle, hgt⟩ => ?_)
    (q₂ := 0) (op₂ := 0) le_rfl le_rfl
  subst hregs₁
  refine ProgSpec.pure ?_
  cases b
  · exact ⟨h₁, (max_eq_left (hgt.mp rfl).le).symm⟩
  · exact ⟨h₂, (max_eq_right (hle.mp rfl)).symm⟩

/-- Binary exponentiation uses at most `2 log₂ e + 1` operations. For instance, `e = 25000` takes
at most `29` operations. -/
theorem emitPowNat_spec {r : Reg} (hr : r < regs.length) (e : ℕ) :
    ProgSpec (emitPowNat r e) V regs 0 (2 * Nat.log 2 e + 1) fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = evalReg regs r ^ e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  rcases e with _ | _ | e
  · rw [emitPowNat]
    exact ProgSpec.mono le_rfl (by simp) (fun _ _ _ ⟨ho, hv⟩ => ⟨ho, by simp [hv]⟩)
      (emitConst_spec 1)
  · rw [emitPowNat]
    exact ProgSpec.mono le_rfl (Nat.zero_le _) (fun _ _ _ h => h) (ProgSpec.pure ⟨hr, by simp⟩)
  · show ProgSpec (emitPowNat r (e + 2)) V regs 0 (2 * Nat.log 2 (e + 2) + 1) _
    rw [emitPowNat]
    have hlog : Nat.log 2 ((e + 2) / 2) + 1 = Nat.log 2 (e + 2) := by
      have := Nat.log_pos (b := 2) (n := e + 2) (by norm_num) (by omega)
      rw [Nat.log_div_base]
      omega
    refine ProgSpec.bind_le (ih _ (by omega)) (fun h regs₁ hp₁ ⟨hh, hhv⟩ => ?_)
      (q₂ := 0) (op₂ := 2) le_rfl (by omega)
    refine ProgSpec.bind_le (emitMul_spec hh hh) (fun sq regs₂ hp₂ ⟨hsq, hsqv⟩ => ?_)
      (q₂ := max 0 0) (op₂ := max 0 1) (by norm_num) (by norm_num)
    have hp : regs.IsPrefix regs₂ := hp₁.trans hp₂
    refine ProgSpec.ite (fun hpar => ?_) (fun hpar => ?_)
    · refine ProgSpec.pure ⟨hsq, ?_⟩
      rw [hsqv, hhv, ← pow_add]
      congr 1
      omega
    · refine (emitMul_spec hsq (lt_length_of_isPrefix hp hr)).weaken
        fun out regs₃ _ ⟨ho, hv⟩ => ⟨ho, ?_⟩
      rw [hv, hsqv, hhv, evalReg_of_isPrefix hp hr, ← pow_add, ← pow_succ]
      congr 1
      omega

lemma log_two_le_size (e : ℕ) : Nat.log 2 e ≤ Nat.size e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · exact (Nat.log_lt_of_lt_pow he.ne' (Nat.lt_size_self e)).le

theorem emitPowNat_spec_size {r : Reg} (hr : r < regs.length) (e : ℕ) :
    ProgSpec (emitPowNat r e) V regs 0 (3 * (Nat.size e + 1)) fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = evalReg regs r ^ e :=
  (emitPowNat_spec hr e).mono le_rfl (by have := log_two_le_size e; omega) fun _ _ _ h => h

end Derived

/-! ### Loops -/

/-- The postcondition of one step of a `for` loop: `Yield b` after `.yield b` and `Done b` after
`.done b`. -/
def ForInStepPost {β : Type} (Yield Done : β → List ℝ → Prop) : ForInStep β → List ℝ → Prop
  | .yield b, regs => Yield b regs
  | .done b, regs => Done b regs

section Loops

variable {V : Fin n → CakeValuation}

/-- Loop rule for `List.foldlM`. -/
theorem ProgSpec.foldlM {β γ : Type} {f : β → γ → ProgM n β} {l : List γ} {init : β}
    {regs : List ℝ} (Inv : ℕ → β → List ℝ → Prop) (qStep opStep : ℕ) (h0 : Inv 0 init regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (acc : β) (regsCur : List ℝ),
      regs.IsPrefix regsCur → Inv i acc regsCur →
      ProgSpec (f acc l[i]) V regsCur qStep opStep fun acc' regsNext => Inv (i + 1) acc' regsNext) :
    ProgSpec (l.foldlM f init) V regs (l.length * qStep) (l.length * opStep)
      fun acc regs' => Inv l.length acc regs' := by
  induction l generalizing init regs Inv with
  | nil => exact ProgSpec.mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ h => h) (ProgSpec.pure h0)
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine ProgSpec.bind_le (hstep 0 (Nat.succ_pos _) init regs (List.prefix_refl _) h0)
      (fun acc regs₁ hp₁ h₁ => ih (fun i => Inv (i + 1)) h₁ fun i hi acc' regsCur hp hinv =>
        hstep (i + 1) (Nat.succ_lt_succ hi) acc' regsCur (hp₁.trans hp) hinv)
      (le_of_eq ?_) (le_of_eq ?_) <;> simp only [List.length_cons] <;> ring

/-- Loop rule for `List.mapM`, where the invariant may refer to the results so far. -/
theorem ProgSpec.mapM_aux {β γ : Type} {f : γ → ProgM n β} {l : List γ} {regs : List ℝ}
    {acc₀ : List β} (Inv : ℕ → List β → List ℝ → Prop) (qStep opStep : ℕ)
    (h0 : Inv 0 acc₀ regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (acc : List β) (regsCur : List ℝ),
      regs.IsPrefix regsCur → Inv i acc regsCur →
      ProgSpec (f l[i]) V regsCur qStep opStep fun b regsNext => Inv (i + 1) (acc ++ [b]) regsNext) :
    ProgSpec (l.mapM f) V regs (l.length * qStep) (l.length * opStep)
      fun bs regs' => Inv l.length (acc₀ ++ bs) regs' := by
  induction l generalizing acc₀ regs Inv with
  | nil =>
    rw [List.mapM_nil]
    refine ProgSpec.mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ h => h) (ProgSpec.pure ?_)
    rw [List.append_nil]
    exact h0
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine ProgSpec.bind_le (hstep 0 (Nat.succ_pos _) acc₀ regs (List.prefix_refl _) h0)
      (fun b regs₁ hp₁ h₁ => ProgSpec.bind_le
        (ih (fun i => Inv (i + 1)) h₁ fun i hi acc regsCur hp hinv =>
          hstep (i + 1) (Nat.succ_lt_succ hi) acc regsCur (hp₁.trans hp) hinv)
        (fun bs regs₂ _ h₂ => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl le_rfl)
      (q₂ := xs.length * qStep + 0) (op₂ := xs.length * opStep + 0) (le_of_eq ?_) (le_of_eq ?_)
    · rw [List.append_assoc, List.singleton_append] at h₂
      exact h₂
    all_goals simp only [List.length_cons]; ring

/-- Loop rule for `List.mapM`: the invariant `Inv i bs regs'` may refer to the list `bs` of the
first `i` results. -/
theorem ProgSpec.mapM {β γ : Type} {f : γ → ProgM n β} {l : List γ} {regs : List ℝ}
    (Inv : ℕ → List β → List ℝ → Prop) (qStep opStep : ℕ) (h0 : Inv 0 [] regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (acc : List β) (regsCur : List ℝ),
      regs.IsPrefix regsCur → Inv i acc regsCur →
      ProgSpec (f l[i]) V regsCur qStep opStep fun b regsNext => Inv (i + 1) (acc ++ [b]) regsNext) :
    ProgSpec (l.mapM f) V regs (l.length * qStep) (l.length * opStep)
      fun bs regs' => Inv l.length bs regs' :=
  ProgSpec.mapM_aux (acc₀ := []) Inv qStep opStep h0 hstep

/-- Pointwise rule for `List.mapM`: if the `i`-th call establishes `P i b`, and `P i b` survives
extensions of the register file, then every result satisfies its `P`. -/
theorem ProgSpec.mapM_pointwise {β γ : Type} {f : γ → ProgM n β} {l : List γ} {regs : List ℝ}
    (P : ℕ → β → List ℝ → Prop) (qStep opStep : ℕ)
    (hP : ∀ i b regs₁ regs₂, regs₁.IsPrefix regs₂ → P i b regs₁ → P i b regs₂)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (regsCur : List ℝ), regs.IsPrefix regsCur →
      ProgSpec (f l[i]) V regsCur qStep opStep (P i)) :
    ProgSpec (l.mapM f) V regs (l.length * qStep) (l.length * opStep) fun bs regs' =>
      bs.length = l.length ∧ ∀ (i : ℕ) (hi : i < bs.length), P i bs[i] regs' := by
  refine (ProgSpec.mapM (fun i acc regs' => acc.length = i ∧
      ∀ (j : ℕ) (hj : j < acc.length), P j acc[j] regs') qStep opStep
      ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_).weaken fun _ _ _ h => h
  intro i hi acc regsCur hp ⟨hlen, hacc⟩
  refine (hstep i hi regsCur hp).prefix.weaken fun b regsNext _ ⟨hpn, hb⟩ =>
    ⟨by simp [hlen], fun j hj => ?_⟩
  rcases Nat.lt_or_ge j acc.length with hj' | hj'
  · rw [List.getElem_append_left hj']
    exact hP _ _ _ _ hpn (hacc j hj')
  · have hj'' : j = acc.length := by simp at hj; omega
    subst hj''
    rw [List.getElem_concat_length rfl, hlen]
    exact hb

/-- Loop rule for `Fin.foldlM`. -/
theorem ProgSpec.finFoldlM {β : Type} {L : ℕ} {f : β → Fin L → ProgM n β} {init : β}
    {regs : List ℝ} (Inv : ℕ → β → List ℝ → Prop) (qStep opStep : ℕ) (h0 : Inv 0 init regs)
    (hstep : ∀ (i : Fin L) (acc : β) (regsCur : List ℝ), regs.IsPrefix regsCur →
      Inv i.val acc regsCur →
      ProgSpec (f acc i) V regsCur qStep opStep fun acc' regsNext => Inv (i.val + 1) acc' regsNext) :
    ProgSpec (Fin.foldlM L f init) V regs (L * qStep) (L * opStep)
      fun acc regs' => Inv L acc regs' := by
  rw [Fin.foldlM_eq_foldlM_finRange]
  have h := ProgSpec.foldlM (l := List.finRange L) (f := f) (V := V) Inv qStep opStep h0
    fun i hi acc regsCur hp hinv => by
      rw [List.getElem_finRange, Fin.cast_mk]
      exact hstep ⟨i, by simpa using hi⟩ acc regsCur hp hinv
  rw [List.length_finRange] at h
  exact h

/-- Loop rule for `List.forM`. -/
theorem ProgSpec.forM {γ : Type} {f : γ → ProgM n PUnit} {l : List γ} {regs : List ℝ}
    (Inv : ℕ → List ℝ → Prop) (qStep opStep : ℕ) (h0 : Inv 0 regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (regsCur : List ℝ), regs.IsPrefix regsCur →
      Inv i regsCur → ProgSpec (f l[i]) V regsCur qStep opStep fun _ regsNext => Inv (i + 1) regsNext) :
    ProgSpec (ForM.forM l f) V regs (l.length * qStep) (l.length * opStep)
      fun _ regs' => Inv l.length regs' := by
  induction l generalizing regs Inv with
  | nil =>
    rw [List.forM_nil]
    exact ProgSpec.mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ h => h) (ProgSpec.pure h0)
  | cons x xs ih =>
    rw [List.forM_cons]
    refine ProgSpec.bind_le (hstep 0 (Nat.succ_pos _) regs (List.prefix_refl _) h0)
      (fun _ regs₁ hp₁ h₁ => ih (fun i => Inv (i + 1)) h₁ fun i hi regsCur hp hinv =>
        hstep (i + 1) (Nat.succ_lt_succ hi) regsCur (hp₁.trans hp) hinv)
      (le_of_eq ?_) (le_of_eq ?_) <;> simp only [List.length_cons] <;> ring

/-- Loop rule for `for x in l do ...` (`forIn` over a list). A step that yields must establish
the invariant for the next index, and a step that breaks must establish the final invariant. -/
theorem ProgSpec.forIn {β γ : Type} {l : List γ} {init : β} {f : γ → β → ProgM n (ForInStep β)}
    {regs : List ℝ} (Inv : ℕ → β → List ℝ → Prop) (qStep opStep : ℕ) (h0 : Inv 0 init regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (acc : β) (regsCur : List ℝ),
      regs.IsPrefix regsCur → Inv i acc regsCur →
      ProgSpec (f l[i] acc) V regsCur qStep opStep (ForInStepPost (Inv (i + 1)) (Inv l.length))) :
    ProgSpec (ForIn.forIn l init f) V regs (l.length * qStep) (l.length * opStep)
      fun acc regs' => Inv l.length acc regs' := by
  induction l generalizing init regs Inv with
  | nil =>
    rw [List.forIn_nil]
    exact ProgSpec.mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ h => h) (ProgSpec.pure h0)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine ProgSpec.bind_le (hstep 0 (Nat.succ_pos _) init regs (List.prefix_refl _) h0)
      (fun step regs₁ hp₁ h₁ => ?_) (q₂ := xs.length * qStep) (op₂ := xs.length * opStep)
      (le_of_eq ?_) (le_of_eq ?_)
    · cases step with
      | done b =>
        exact ProgSpec.mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ h => h)
          (ProgSpec.pure h₁)
      | yield b =>
        exact ih (fun i => Inv (i + 1)) h₁ fun i hi acc regsCur hp hinv =>
          hstep (i + 1) (Nat.succ_lt_succ hi) acc regsCur (hp₁.trans hp) hinv
    all_goals simp only [List.length_cons]; ring

/-- Loop rule for `for x in l do ...` (`forIn` over a list) whose body never breaks. -/
theorem ProgSpec.forIn_yield {β γ : Type} {l : List γ} {init : β}
    {f : γ → β → ProgM n (ForInStep β)} {regs : List ℝ} (Inv : ℕ → β → List ℝ → Prop)
    (qStep opStep : ℕ) (h0 : Inv 0 init regs)
    (hstep : ∀ (i : ℕ) (hi : i < l.length) (acc : β) (regsCur : List ℝ),
      regs.IsPrefix regsCur → Inv i acc regsCur →
      ProgSpec (f l[i] acc) V regsCur qStep opStep fun step regsNext =>
        ∃ acc', step = .yield acc' ∧ Inv (i + 1) acc' regsNext) :
    ProgSpec (ForIn.forIn l init f) V regs (l.length * qStep) (l.length * opStep)
      fun acc regs' => Inv l.length acc regs' :=
  ProgSpec.forIn Inv qStep opStep h0 fun i hi acc regsCur hp hinv =>
    (hstep i hi acc regsCur hp hinv).weaken fun _ _ _ ⟨_, hs, hinv'⟩ => by
      subst hs
      exact hinv'

end Loops

/-! ### Examples -/

section Examples

variable {V : Fin n → CakeValuation} {regs : List ℝ}

/-- A `for` loop with a mutable register, proved in budget-passing style: summing the registers
`rs` costs `|rs| + 1` operations. -/
example {rs : List Reg} (hrs : ∀ r ∈ rs, r < regs.length) :
    ProgSpec (n := n) (do
        let mut acc ← emitConst 0
        for r in rs do
          acc ← emitAdd acc r
        return acc) V regs 0 (rs.length + 1) fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = (rs.map (evalReg regs)).sum := by
  refine ProgSpec.bind_sub (emitConst_spec 0) le_rfl (by omega) fun z regs₁ hp₁ hz => ?_
  refine ProgSpec.bind_sub (ProgSpec.forIn_yield (l := rs)
      (fun i acc regs' => acc < regs'.length ∧ regs₁ <+: regs' ∧
        evalReg regs' acc = ((rs.take i).map (evalReg regs)).sum) 0 1
      ⟨hz.1, List.prefix_refl _, by simp [hz.2]⟩ ?_) (by simp) (by simp)
    fun acc regs₂ _ hacc => ProgSpec.pure_le ⟨hacc.1, by simpa using hacc.2.2⟩
  intro i hi acc regsCur _ ⟨ha, hp, hv⟩
  have hri : rs[i] < regs.length := hrs _ (List.getElem_mem hi)
  refine ProgSpec.bind_sub (emitAdd_spec ha (lt_length_of_isPrefix (hp₁.trans hp) hri)) le_rfl
    le_rfl fun out regs'' hp'' ho => ProgSpec.pure_le ⟨out, rfl, ho.1, hp.trans hp'', ?_⟩
  rw [ho.2, hv, evalReg_of_isPrefix (hp₁.trans hp) hri, List.take_add_one, List.map_append,
    List.sum_append]
  simp [List.getElem?_eq_getElem hi]

/-- A term-mode proof in forward style: the budgets add up from the leaves. -/
example {r : Reg} (hr : r < regs.length) :
    ProgSpec (n := n) (do let a ← emitNeg r; emitAdd a r) V regs 0 3 fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = 0 :=
  ProgSpec.mono le_rfl le_rfl (fun _ _ _ h => h) <|
    ProgSpec.bind (emitNeg_spec hr) fun _ regs₁ hp₁ ha =>
      (emitAdd_spec ha.1 (lt_length_of_isPrefix hp₁ hr)).weaken fun _ _ _ hb =>
        ⟨hb.1, by rw [hb.2, ha.2, evalReg_of_isPrefix hp₁ hr]; ring⟩

end Examples

end LeanAlmostCubic
