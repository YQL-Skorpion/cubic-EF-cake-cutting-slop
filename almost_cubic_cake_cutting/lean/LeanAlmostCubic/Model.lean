import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Robertson–Webb + Exact Real Arithmetic Model

This module formalizes the shared mathematical model behind Theorem 1 (p. 1) of
*A deterministic `O(n³ log n)` protocol for exact envy-free cake cutting*:

* The cake `Cake = [0, 1] ⊆ ℝ`.
* Buyer valuations `CakeValuation`: finite, nonnegative, nonatomic Borel measures on `[0, 1]`.
  By nonatomicity, all four interval kinds `[a, b]`, `[a, b)`, `(a, b]`, `(a, b)` have the same
  value (`CakeValuation.val_Ico_eq_Icc`, `val_Ioc_eq_Icc`, `val_Ioo_eq_Icc`).
* Bundles (`IsCakeBundle`, finite unions of subintervals of `[0, 1]`), allocations
  (`IsAllocation`), completeness (`IsComplete`), and exact envy-freeness (`IsEnvyFree`).
* Deterministic Robertson–Webb computation trees with exact real arithmetic (`RWProg n`).
  A program holds a growing register file `regs : List ℝ`, which starts empty. The only ways a
  real number enters the register file are
  - a rational constant or an arithmetic operation `+, -, ×, ÷` on registers (one counted
    operation each, `ArithOp`),
  - the reply to an evaluation or cut query (one counted Robertson–Webb query each).
  The program branches only through comparisons `<, ≤` of two registers (one counted operation
  each, `CmpOp`), and it outputs bundles whose interval endpoints are registers
  (`RegInterval`). Thus a program can neither inspect nor fabricate a real number outside its
  counted operations, comparisons and queries.
* The inductive specification `MustSucceedWithin P V regs qBudget opBudget`: along *every* legal
  choice of cut replies (including every choice of cut point on a zero-value interval), every
  operation and query is valid, at most `qBudget` queries and `opBudget` arithmetic operations
  and comparisons are used, and the output is a complete, exactly envy-free allocation.
* The operational big-step semantics `LegalRun`, with soundness
  (`MustSucceedWithin.legalRun_sound`) and existence of a legal run
  (`MustSucceedWithin.exists_legalRun`).
* The top-level predicate `RunsWithinQueriesAndOps`.
* The transcript-driven Robertson–Webb protocols `RWProtocol n` of the companion cubic-protocol
  formalization, where computation from replies is free, and the bridge
  `RunsWithinQueriesAndOps.toRWProtocol`.
-/

namespace LeanAlmostCubic

open Set MeasureTheory Filter

/-- The cake is the closed unit interval `[0, 1] ⊆ ℝ`. -/
def Cake : Set ℝ := Set.Icc (0 : ℝ) 1

lemma measurableSet_cake : MeasurableSet Cake := measurableSet_Icc

lemma zero_mem_cake : (0 : ℝ) ∈ Cake := ⟨le_rfl, zero_le_one⟩

lemma one_mem_cake : (1 : ℝ) ∈ Cake := ⟨zero_le_one, le_rfl⟩

lemma cake_nonempty : Cake.Nonempty := ⟨0, zero_mem_cake⟩

/-- A buyer's valuation on the cake `[0, 1]`: a finite, nonnegative, nonatomic Borel measure
supported on `Cake = [0, 1]`. -/
structure CakeValuation where
  measure : Measure ℝ
  supp : measure Cakeᶜ = 0
  isFinite : IsFiniteMeasure measure
  noAtoms : NoAtoms measure

attribute [instance] CakeValuation.isFinite CakeValuation.noAtoms

namespace CakeValuation

/-- Every nonatomic Borel measure on `ℝ` assigns measure zero to singletons. -/
instance instNullSingletonClass (v : CakeValuation) : NullSingletonClass v.measure := by
  refine ⟨fun x => ?_⟩
  by_contra hne
  have hpos : 0 < v.measure {x} := pos_iff_ne_zero.mpr hne
  exact v.noAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr hpos)

/-- Real-valued measure `V_i(S) ∈ ℝ` of a subset `S ⊆ ℝ`. -/
noncomputable def val (v : CakeValuation) (S : Set ℝ) : ℝ :=
  v.measure.real S

@[simp]
lemma val_empty (v : CakeValuation) : v.val ∅ = 0 := by
  simp [val]

lemma val_nonneg (v : CakeValuation) (S : Set ℝ) : 0 ≤ v.val S :=
  measureReal_nonneg

@[simp]
lemma val_singleton (v : CakeValuation) (x : ℝ) : v.val {x} = 0 := by
  simp [val, Measure.real]

lemma val_mono (v : CakeValuation) {S T : Set ℝ} (hST : S ⊆ T) : v.val S ≤ v.val T :=
  measureReal_mono hST

lemma val_union_disjoint (v : CakeValuation) {S T : Set ℝ}
    (hd : Disjoint S T) (hT : MeasurableSet T) :
    v.val (S ∪ T) = v.val S + v.val T :=
  measureReal_union hd hT

/-- Adding a single point does not change the value of a set. -/
lemma val_union_singleton (v : CakeValuation) (S : Set ℝ) (x : ℝ) :
    v.val (S ∪ {x}) = v.val S := by
  apply le_antisymm
  · calc v.val (S ∪ {x}) ≤ v.val S + v.val {x} := measureReal_union_le S {x}
      _ = v.val S := by rw [v.val_singleton, add_zero]
  · exact v.val_mono Set.subset_union_left

/-- By nonatomicity, `V_i([a, b)) = V_i([a, b])`. -/
lemma val_Ico_eq_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ico a b) = v.val (Set.Icc a b) := by
  rw [← Set.Ico_union_right hab, v.val_union_singleton]

/-- By nonatomicity, `V_i((a, b]) = V_i([a, b])`. -/
lemma val_Ioc_eq_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ioc a b) = v.val (Set.Icc a b) := by
  rw [← Set.Ioc_union_left hab, v.val_union_singleton]

/-- By nonatomicity, `V_i((a, b)) = V_i([a, b])`. -/
lemma val_Ioo_eq_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ioo a b) = v.val (Set.Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [← v.val_Ico_eq_Icc hab, ← Set.Ioo_union_left hlt, v.val_union_singleton]

/-- Continuity of `b ↦ V_i([a, b])` on `[a, c]`. -/
lemma continuousOn_val_Icc (v : CakeValuation) (a c : ℝ) :
    ContinuousOn (fun b => v.val (Set.Icc a b)) (Set.Icc a c) := by
  have h_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a c) v.measure := by
    simp
  have h_prim := intervalIntegral.continuousOn_primitive_Icc (μ := v.measure) h_int
  refine h_prim.congr ?_
  intro b hb
  simp [val]

/-- Existence of a legal cut reply: for every `a ∈ [0, 1]` and `0 ≤ t ≤ V_i([a, 1])`,
there exists at least one endpoint `b ∈ [a, 1]` such that `V_i([a, b]) = t`. -/
lemma exists_cut_point (v : CakeValuation) {a t : ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ v.val (Set.Icc a 1)) :
    ∃ b ∈ Set.Icc a 1, v.val (Set.Icc a b) = t := by
  have hcont : ContinuousOn (fun b => v.val (Set.Icc a b)) (Set.Icc a 1) :=
    v.continuousOn_val_Icc a 1
  have hfa : v.val (Set.Icc a a) = 0 := by
    rw [Set.Icc_self, v.val_singleton]
  have ht_mem : t ∈ Set.Icc (v.val (Set.Icc a a)) (v.val (Set.Icc a 1)) := by
    rw [hfa]
    exact ⟨ht0, ht1⟩
  exact intermediate_value_Icc ha1 hcont ht_mem

end CakeValuation

/-! ### Intervals, Bundles, and Allocations -/

/-- A subset `I` of the cake `[0, 1]` is an interval if `I ⊆ Cake` and `I` has one of the four
standard interval forms `[a, b]`, `[a, b)`, `(a, b]`, or `(a, b)`. -/
def IsCakeInterval (I : Set ℝ) : Prop :=
  I ⊆ Cake ∧ ∃ a b : ℝ, I = Set.Icc a b ∨ I = Set.Ico a b ∨ I = Set.Ioc a b ∨ I = Set.Ioo a b

lemma IsCakeInterval.subset_cake {I : Set ℝ} (hI : IsCakeInterval I) : I ⊆ Cake :=
  hI.1

lemma IsCakeInterval.measurableSet {I : Set ℝ} (hI : IsCakeInterval I) : MeasurableSet I := by
  rcases hI.2 with ⟨a, b, rfl | rfl | rfl | rfl⟩
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

/-- `IsCakeInterval I` is equivalent to `I ⊆ Cake ∧ I.OrdConnected` (every connected subset
of `[0, 1]`). -/
lemma isCakeInterval_iff_ordConnected {I : Set ℝ} :
    IsCakeInterval I ↔ I ⊆ Cake ∧ I.OrdConnected := by
  constructor
  · rintro ⟨hsub, a, b, rfl | rfl | rfl | rfl⟩
    · exact ⟨hsub, Set.ordConnected_Icc⟩
    · exact ⟨hsub, Set.ordConnected_Ico⟩
    · exact ⟨hsub, Set.ordConnected_Ioc⟩
    · exact ⟨hsub, Set.ordConnected_Ioo⟩
  · rintro ⟨hsub, hord⟩
    refine ⟨hsub, ?_⟩
    by_cases hne : I.Nonempty
    · have hbddBelow : BddBelow I := ⟨0, fun x hx => (hsub hx).1⟩
      have hbddAbove : BddAbove I := ⟨1, fun x hx => (hsub hx).2⟩
      let a := sInf I
      let b := sSup I
      have hIoo : Set.Ioo a b ⊆ I := by
        intro x ⟨hax, hxb⟩
        obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt hne hax
        obtain ⟨w, hwI, hxw⟩ := exists_lt_of_lt_csSup hne hxb
        exact hord.out huI hwI ⟨hux.le, hxw.le⟩
      have hIcc : I ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hbddBelow hx, le_csSup hbddAbove hx⟩
      refine ⟨a, b, ?_⟩
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
      · left
        refine Set.Subset.antisymm hIcc ?_
        intro x ⟨hax, hxb⟩
        rcases eq_or_lt_of_le hax with rfl | hax'
        · exact ha
        · rcases eq_or_lt_of_le hxb with rfl | hxb'
          · exact hb
          · exact hIoo ⟨hax', hxb'⟩
      · right; left
        refine Set.Subset.antisymm ?_ ?_
        · intro x hx
          have h1 := hIcc hx
          exact ⟨h1.1, lt_of_le_of_ne h1.2 (fun h => hb (h ▸ hx))⟩
        · intro x ⟨hax, hxb⟩
          rcases eq_or_lt_of_le hax with rfl | hax'
          · exact ha
          · exact hIoo ⟨hax', hxb⟩
      · right; right; left
        refine Set.Subset.antisymm ?_ ?_
        · intro x hx
          have h1 := hIcc hx
          exact ⟨lt_of_le_of_ne h1.1 (fun h => ha (h.symm ▸ hx)), h1.2⟩
        · intro x ⟨hax, hxb⟩
          rcases eq_or_lt_of_le hxb with rfl | hxb'
          · exact hb
          · exact hIoo ⟨hax, hxb'⟩
      · right; right; right
        refine Set.Subset.antisymm ?_ hIoo
        intro x hx
        have h1 := hIcc hx
        exact ⟨lt_of_le_of_ne h1.1 (fun h => ha (h.symm ▸ hx)),
               lt_of_le_of_ne h1.2 (fun h => hb (h ▸ hx))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, 0, Or.inr (Or.inr (Or.inr (by simp)))⟩

/-- A bundle (piece of cake) is a finite union of intervals in `[0, 1]`. -/
def IsCakeBundle (X : Set ℝ) : Prop :=
  ∃ L : List (Set ℝ), (∀ I ∈ L, IsCakeInterval I) ∧ X = ⋃ I ∈ L, I

lemma IsCakeBundle.subset_cake {X : Set ℝ} (hX : IsCakeBundle X) : X ⊆ Cake := by
  rcases hX with ⟨L, hL, rfl⟩
  exact Set.iUnion₂_subset fun I hI => (hL I hI).subset_cake

lemma IsCakeBundle.measurableSet {X : Set ℝ} (hX : IsCakeBundle X) : MeasurableSet X := by
  rcases hX with ⟨L, hL, rfl⟩
  have : (⋃ I ∈ L, I) = ⋃ I ∈ L.toFinset, I := by simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun I hI => (hL I (List.mem_toFinset.mp hI)).measurableSet

/-- An allocation among `n` buyers consists of pairwise disjoint bundles `X_1, ..., X_n`,
each a finite union of intervals in `[0, 1]`. -/
def IsAllocation {n : ℕ} (X : Fin n → Set ℝ) : Prop :=
  (∀ i : Fin n, IsCakeBundle (X i)) ∧ Pairwise (fun i j => Disjoint (X i) (X j))

/-- An allocation is complete if the bundles cover the cake `[0, 1]`. -/
def IsComplete {n : ℕ} (X : Fin n → Set ℝ) : Prop :=
  (⋃ i : Fin n, X i) = Cake

/-- An allocation is (exactly) envy-free for valuation profile `V` if `V_i(X_i) ≥ V_i(X_j)`
for every `i, j`. -/
def IsEnvyFree {n : ℕ} (V : Fin n → CakeValuation) (X : Fin n → Set ℝ) : Prop :=
  ∀ i j : Fin n, (V i).val (X j) ≤ (V i).val (X i)

/-- `X` is a complete, exactly envy-free allocation for valuation profile `V`. -/
def IsCompleteEnvyFree {n : ℕ} (V : Fin n → CakeValuation) (X : Fin n → Set ℝ) : Prop :=
  IsAllocation X ∧ IsComplete X ∧ IsEnvyFree V X

/-! ### Registers -/

/-- A register is an index into the register file `regs : List ℝ`. -/
abbrev Reg := ℕ

/-- The content of register `r`, or `0` if `r` has not been written yet. Every operation that
reads a register requires `r < regs.length`, so the default value is never observed by a
program that satisfies `MustSucceedWithin`. -/
def evalReg (regs : List ℝ) (r : Reg) : ℝ := regs.getD r 0

@[simp]
lemma evalReg_nil (r : Reg) : evalReg [] r = 0 := by
  simp [evalReg]

lemma evalReg_eq_getElem {regs : List ℝ} {r : Reg} (hr : r < regs.length) :
    evalReg regs r = regs[r] := by
  simp [evalReg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

lemma evalReg_of_length_le {regs : List ℝ} {r : Reg} (hr : regs.length ≤ r) :
    evalReg regs r = 0 := by
  simp [evalReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hr]

/-- Appending registers does not change the content of an existing register. -/
lemma evalReg_append_of_lt {regs : List ℝ} (t : List ℝ) {r : Reg} (hr : r < regs.length) :
    evalReg (regs ++ t) r = evalReg regs r := by
  simp [evalReg, List.getD_eq_getElem?_getD, List.getElem?_append_left hr]

@[simp]
lemma evalReg_append_last (regs : List ℝ) (x : ℝ) : evalReg (regs ++ [x]) regs.length = x := by
  simp [evalReg, List.getD_eq_getElem?_getD]

/-- Prefix stability: extending the register file does not change existing registers. -/
lemma evalReg_of_isPrefix {regs regs' : List ℝ} (h : regs.IsPrefix regs') {r : Reg}
    (hr : r < regs.length) : evalReg regs' r = evalReg regs r := by
  obtain ⟨t, rfl⟩ := h
  exact evalReg_append_of_lt t hr

/-- Prefix stability: an existing register remains in range in an extended register file. -/
lemma lt_length_of_isPrefix {regs regs' : List ℝ} (h : regs.IsPrefix regs') {r : Reg}
    (hr : r < regs.length) : r < regs'.length :=
  lt_of_lt_of_le hr h.length_le

/-! ### Register intervals and bundles -/

/-- The four kinds of intervals `[a, b]`, `[a, b)`, `(a, b]`, `(a, b)`. -/
inductive IntervalKind where
  | Icc
  | Ico
  | Ioc
  | Ioo
  deriving DecidableEq, Repr

/-- The interval of kind `k` with endpoints `a` and `b`. -/
def IntervalKind.toSet : IntervalKind → ℝ → ℝ → Set ℝ
  | .Icc, a, b => Set.Icc a b
  | .Ico, a, b => Set.Ico a b
  | .Ioc, a, b => Set.Ioc a b
  | .Ioo, a, b => Set.Ioo a b

lemma IntervalKind.toSet_subset_Icc (k : IntervalKind) (a b : ℝ) :
    k.toSet a b ⊆ Set.Icc a b := by
  cases k
  · exact subset_rfl
  · exact Set.Ico_subset_Icc_self
  · exact Set.Ioc_subset_Icc_self
  · exact Set.Ioo_subset_Icc_self

lemma IntervalKind.measurableSet_toSet (k : IntervalKind) (a b : ℝ) :
    MeasurableSet (k.toSet a b) := by
  cases k
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

/-- By nonatomicity, every kind of interval with endpoints `a ≤ b` has the value of `[a, b]`. -/
lemma CakeValuation.val_toSet (v : CakeValuation) (k : IntervalKind) {a b : ℝ} (hab : a ≤ b) :
    v.val (k.toSet a b) = v.val (Set.Icc a b) := by
  cases k
  · rfl
  · exact v.val_Ico_eq_Icc hab
  · exact v.val_Ioc_eq_Icc hab
  · exact v.val_Ioo_eq_Icc hab

/-- An interval whose endpoints are read from two registers. -/
structure RegInterval where
  kind : IntervalKind
  leftReg : Reg
  rightReg : Reg
  deriving DecidableEq, Repr

/-- The interval described by `I` under the register file `regs`. -/
def RegInterval.toSet (regs : List ℝ) (I : RegInterval) : Set ℝ :=
  I.kind.toSet (evalReg regs I.leftReg) (evalReg regs I.rightReg)

/-- Both endpoint registers of `I` are written, and `0 ≤ left ≤ right ≤ 1`. -/
def ValidRegInterval (regs : List ℝ) (I : RegInterval) : Prop :=
  I.leftReg < regs.length ∧ I.rightReg < regs.length ∧ 0 ≤ evalReg regs I.leftReg ∧
    evalReg regs I.leftReg ≤ evalReg regs I.rightReg ∧ evalReg regs I.rightReg ≤ 1

lemma ValidRegInterval.isCakeInterval {regs : List ℝ} {I : RegInterval}
    (h : ValidRegInterval regs I) : IsCakeInterval (I.toSet regs) := by
  obtain ⟨-, -, h0, hlr, h1⟩ := h
  refine ⟨?_, evalReg regs I.leftReg, evalReg regs I.rightReg, ?_⟩
  · intro x hx
    have hx' := I.kind.toSet_subset_Icc _ _ hx
    exact ⟨h0.trans hx'.1, hx'.2.trans h1⟩
  · unfold RegInterval.toSet
    cases I.kind
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Validity of a register interval is preserved when the register file is extended. -/
lemma ValidRegInterval.of_isPrefix {regs regs' : List ℝ} (h : regs.IsPrefix regs')
    {I : RegInterval} (hI : ValidRegInterval regs I) : ValidRegInterval regs' I := by
  obtain ⟨hl, hr, h0, hlr, h1⟩ := hI
  rw [ValidRegInterval, evalReg_of_isPrefix h hl, evalReg_of_isPrefix h hr]
  exact ⟨lt_length_of_isPrefix h hl, lt_length_of_isPrefix h hr, h0, hlr, h1⟩

lemma RegInterval.toSet_of_isPrefix {regs regs' : List ℝ} (h : regs.IsPrefix regs')
    {I : RegInterval} (hI : ValidRegInterval regs I) : I.toSet regs' = I.toSet regs := by
  rw [RegInterval.toSet, RegInterval.toSet, evalReg_of_isPrefix h hI.1,
    evalReg_of_isPrefix h hI.2.1]

/-- The bundle described by a list of register intervals: their union. -/
def evalBundle (regs : List ℝ) (L : List RegInterval) : Set ℝ :=
  ⋃ I ∈ L, I.toSet regs

/-- Every register interval of every bundle is valid. -/
def ValidRegBundles {n : ℕ} (regs : List ℝ) (bundles : Fin n → List RegInterval) : Prop :=
  ∀ i, ∀ I ∈ bundles i, ValidRegInterval regs I

/-- The allocation described by register bundles. -/
def evalAlloc {n : ℕ} (regs : List ℝ) (bundles : Fin n → List RegInterval) : Fin n → Set ℝ :=
  fun i => evalBundle regs (bundles i)

lemma ValidRegBundles.isCakeBundle {n : ℕ} {regs : List ℝ} {bundles : Fin n → List RegInterval}
    (h : ValidRegBundles regs bundles) : ∀ i, IsCakeBundle (evalAlloc regs bundles i) := by
  intro i
  refine ⟨(bundles i).map (RegInterval.toSet regs), ?_, ?_⟩
  · intro J hJ
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hJ
    exact (h i I hI).isCakeInterval
  · ext x
    simp [evalAlloc, evalBundle]

/-! ### Exact real arithmetic and comparisons -/

/-- An exact real arithmetic operation. Its result is appended to the register file. -/
inductive ArithOp where
  | const (q : ℚ)
  | add (r₁ r₂ : Reg)
  | sub (r₁ r₂ : Reg)
  | mul (r₁ r₂ : Reg)
  | div (r₁ r₂ : Reg)
  deriving DecidableEq, Repr

/-- An arithmetic operation reads only written registers and never divides by zero. -/
def ValidArithOp (regs : List ℝ) : ArithOp → Prop
  | .const _ => True
  | .add r₁ r₂ | .sub r₁ r₂ | .mul r₁ r₂ => r₁ < regs.length ∧ r₂ < regs.length
  | .div r₁ r₂ => r₁ < regs.length ∧ r₂ < regs.length ∧ evalReg regs r₂ ≠ 0

/-- The exact real result of an arithmetic operation. -/
noncomputable def evalArithOp (regs : List ℝ) : ArithOp → ℝ
  | .const q => (q : ℝ)
  | .add r₁ r₂ => evalReg regs r₁ + evalReg regs r₂
  | .sub r₁ r₂ => evalReg regs r₁ - evalReg regs r₂
  | .mul r₁ r₂ => evalReg regs r₁ * evalReg regs r₂
  | .div r₁ r₂ => evalReg regs r₁ / evalReg regs r₂

/-- An exact comparison of two registers. -/
inductive CmpOp where
  | lt (r₁ r₂ : Reg)
  | le (r₁ r₂ : Reg)
  deriving DecidableEq, Repr

/-- A comparison reads only written registers. -/
def ValidCmpOp (regs : List ℝ) : CmpOp → Prop
  | .lt r₁ r₂ | .le r₁ r₂ => r₁ < regs.length ∧ r₂ < regs.length

/-- The exact outcome of a comparison. -/
noncomputable def evalCmpOp (regs : List ℝ) : CmpOp → Bool
  | .lt r₁ r₂ => decide (evalReg regs r₁ < evalReg regs r₂)
  | .le r₁ r₂ => decide (evalReg regs r₁ ≤ evalReg regs r₂)

/-! ### Robertson–Webb computation trees -/

/-- A deterministic Robertson–Webb computation tree with exact real arithmetic for `n` buyers.
* `done bundles`: halt and output the allocation `evalAlloc regs bundles`.
* `arith op next`: append `evalArithOp regs op` to the register file (one operation).
* `cmp op onTrue onFalse`: branch on `evalCmpOp regs op` (one operation).
* `eval buyer leftReg rightReg next`: ask `buyer` for `V_buyer([a, b])`, where `a` and `b` are
  the contents of `leftReg` and `rightReg`, and append the reply (one query).
* `cut buyer leftReg targetReg next`: ask `buyer` for a point `b ∈ [a, 1]` with
  `V_buyer([a, b]) = t`, where `a` and `t` are the contents of `leftReg` and `targetReg`, and
  append the reply (one query). -/
inductive RWProg (n : ℕ) where
  | done (bundles : Fin n → List RegInterval) : RWProg n
  | arith (op : ArithOp) (next : RWProg n) : RWProg n
  | cmp (op : CmpOp) (onTrue : RWProg n) (onFalse : RWProg n) : RWProg n
  | eval (buyer : Fin n) (leftReg rightReg : Reg) (next : RWProg n) : RWProg n
  | cut (buyer : Fin n) (leftReg targetReg : Reg) (next : RWProg n) : RWProg n

/-- Inductive correctness and complexity specification: started from register file `regs` on
profile `V`, program `P` performs only valid operations and queries, uses at most `qBudget`
Robertson–Webb queries and at most `opBudget` arithmetic operations and comparisons along
*every* legal choice of cut replies (including every choice of cut point on a zero-value
interval), and outputs valid register bundles that form a complete, exactly envy-free
allocation. -/
inductive MustSucceedWithin {n : ℕ} :
    RWProg n → (Fin n → CakeValuation) → List ℝ → ℕ → ℕ → Prop
  | done {bundles : Fin n → List RegInterval} {V : Fin n → CakeValuation} {regs : List ℝ}
      {qBudget opBudget : ℕ} :
      ValidRegBundles regs bundles →
      IsCompleteEnvyFree V (evalAlloc regs bundles) →
      MustSucceedWithin (.done bundles) V regs qBudget opBudget
  | arith {op : ArithOp} {next : RWProg n} {V : Fin n → CakeValuation} {regs : List ℝ}
      {qBudget opBudget : ℕ} :
      1 ≤ opBudget →
      ValidArithOp regs op →
      MustSucceedWithin next V (regs ++ [evalArithOp regs op]) qBudget (opBudget - 1) →
      MustSucceedWithin (.arith op next) V regs qBudget opBudget
  | cmp {op : CmpOp} {onTrue onFalse : RWProg n} {V : Fin n → CakeValuation} {regs : List ℝ}
      {qBudget opBudget : ℕ} :
      1 ≤ opBudget →
      ValidCmpOp regs op →
      MustSucceedWithin (if evalCmpOp regs op then onTrue else onFalse) V regs qBudget
        (opBudget - 1) →
      MustSucceedWithin (.cmp op onTrue onFalse) V regs qBudget opBudget
  | eval {buyer : Fin n} {leftReg rightReg : Reg} {next : RWProg n} {V : Fin n → CakeValuation}
      {regs : List ℝ} {qBudget opBudget : ℕ} :
      1 ≤ qBudget →
      leftReg < regs.length →
      rightReg < regs.length →
      0 ≤ evalReg regs leftReg →
      evalReg regs leftReg ≤ evalReg regs rightReg →
      evalReg regs rightReg ≤ 1 →
      MustSucceedWithin next V
        (regs ++ [(V buyer).val (Set.Icc (evalReg regs leftReg) (evalReg regs rightReg))])
        (qBudget - 1) opBudget →
      MustSucceedWithin (.eval buyer leftReg rightReg next) V regs qBudget opBudget
  | cut {buyer : Fin n} {leftReg targetReg : Reg} {next : RWProg n} {V : Fin n → CakeValuation}
      {regs : List ℝ} {qBudget opBudget : ℕ} :
      1 ≤ qBudget →
      leftReg < regs.length →
      targetReg < regs.length →
      0 ≤ evalReg regs leftReg →
      evalReg regs leftReg ≤ 1 →
      0 ≤ evalReg regs targetReg →
      evalReg regs targetReg ≤ (V buyer).val (Set.Icc (evalReg regs leftReg) 1) →
      (∀ b : ℝ, evalReg regs leftReg ≤ b → b ≤ 1 →
        (V buyer).val (Set.Icc (evalReg regs leftReg) b) = evalReg regs targetReg →
        MustSucceedWithin next V (regs ++ [b]) (qBudget - 1) opBudget) →
      MustSucceedWithin (.cut buyer leftReg targetReg next) V regs qBudget opBudget

/-- Budget monotonicity. -/
lemma MustSucceedWithin.mono {n : ℕ} {P : RWProg n} {V : Fin n → CakeValuation}
    {regs : List ℝ} {q₁ q₂ op₁ op₂ : ℕ} (hq : q₁ ≤ q₂) (hop : op₁ ≤ op₂)
    (h : MustSucceedWithin P V regs q₁ op₁) : MustSucceedWithin P V regs q₂ op₂ := by
  induction h generalizing q₂ op₂ with
  | done hb hok => exact .done hb hok
  | arith h1 hv _ ih => exact .arith (h1.trans hop) hv (ih hq (Nat.sub_le_sub_right hop 1))
  | cmp h1 hv _ ih => exact .cmp (h1.trans hop) hv (ih hq (Nat.sub_le_sub_right hop 1))
  | eval h1 hl hr h0 hlr hr1 _ ih =>
      exact .eval (h1.trans hq) hl hr h0 hlr hr1 (ih (Nat.sub_le_sub_right hq 1) hop)
  | cut h1 hl ht hl0 hl1 ht0 ht1 _ ih =>
      exact .cut (h1.trans hq) hl ht hl0 hl1 ht0 ht1
        fun b hb hb1 hval => ih b hb hb1 hval (Nat.sub_le_sub_right hq 1) hop

/-! ### Operational semantics -/

/-- Big-step legal execution: `LegalRun V P regs alloc qUsed opUsed` says that, started from
register file `regs` on profile `V`, program `P` can halt with allocation `alloc` after `qUsed`
Robertson–Webb queries and `opUsed` arithmetic operations and comparisons, where every operation
and query is valid and every cut reply is one legal choice. -/
inductive LegalRun {n : ℕ} (V : Fin n → CakeValuation) :
    RWProg n → List ℝ → (Fin n → Set ℝ) → ℕ → ℕ → Prop
  | done {bundles : Fin n → List RegInterval} {regs : List ℝ} :
      LegalRun V (.done bundles) regs (evalAlloc regs bundles) 0 0
  | arith {op : ArithOp} {next : RWProg n} {regs : List ℝ} {alloc : Fin n → Set ℝ}
      {qUsed opUsed : ℕ} :
      ValidArithOp regs op →
      LegalRun V next (regs ++ [evalArithOp regs op]) alloc qUsed opUsed →
      LegalRun V (.arith op next) regs alloc qUsed (opUsed + 1)
  | cmp {op : CmpOp} {onTrue onFalse : RWProg n} {regs : List ℝ} {alloc : Fin n → Set ℝ}
      {qUsed opUsed : ℕ} :
      ValidCmpOp regs op →
      LegalRun V (if evalCmpOp regs op then onTrue else onFalse) regs alloc qUsed opUsed →
      LegalRun V (.cmp op onTrue onFalse) regs alloc qUsed (opUsed + 1)
  | eval {buyer : Fin n} {leftReg rightReg : Reg} {next : RWProg n} {regs : List ℝ}
      {alloc : Fin n → Set ℝ} {qUsed opUsed : ℕ} :
      leftReg < regs.length →
      rightReg < regs.length →
      0 ≤ evalReg regs leftReg →
      evalReg regs leftReg ≤ evalReg regs rightReg →
      evalReg regs rightReg ≤ 1 →
      LegalRun V next
        (regs ++ [(V buyer).val (Set.Icc (evalReg regs leftReg) (evalReg regs rightReg))])
        alloc qUsed opUsed →
      LegalRun V (.eval buyer leftReg rightReg next) regs alloc (qUsed + 1) opUsed
  | cut {buyer : Fin n} {leftReg targetReg : Reg} {next : RWProg n} {regs : List ℝ}
      {alloc : Fin n → Set ℝ} {qUsed opUsed : ℕ} {b : ℝ} :
      leftReg < regs.length →
      targetReg < regs.length →
      0 ≤ evalReg regs leftReg →
      evalReg regs leftReg ≤ 1 →
      0 ≤ evalReg regs targetReg →
      evalReg regs targetReg ≤ (V buyer).val (Set.Icc (evalReg regs leftReg) 1) →
      evalReg regs leftReg ≤ b →
      b ≤ 1 →
      (V buyer).val (Set.Icc (evalReg regs leftReg) b) = evalReg regs targetReg →
      LegalRun V next (regs ++ [b]) alloc qUsed opUsed →
      LegalRun V (.cut buyer leftReg targetReg next) regs alloc (qUsed + 1) opUsed

/-- Soundness: every legal run of a program that must succeed within the budgets outputs a
complete, exactly envy-free allocation and stays within both budgets. -/
lemma MustSucceedWithin.legalRun_sound {n : ℕ} {P : RWProg n} {V : Fin n → CakeValuation}
    {regs : List ℝ} {qBudget opBudget : ℕ} {alloc : Fin n → Set ℝ} {qUsed opUsed : ℕ}
    (h : MustSucceedWithin P V regs qBudget opBudget)
    (hrun : LegalRun V P regs alloc qUsed opUsed) :
    IsCompleteEnvyFree V alloc ∧ qUsed ≤ qBudget ∧ opUsed ≤ opBudget := by
  induction hrun generalizing qBudget opBudget with
  | done =>
      cases h with
      | done _ hok => exact ⟨hok, Nat.zero_le _, Nat.zero_le _⟩
  | arith _ _ ih =>
      cases h with
      | arith h1 _ hnext =>
          obtain ⟨hok, hq, hop⟩ := ih hnext
          exact ⟨hok, hq, by omega⟩
  | cmp _ _ ih =>
      cases h with
      | cmp h1 _ hnext =>
          obtain ⟨hok, hq, hop⟩ := ih hnext
          exact ⟨hok, hq, by omega⟩
  | eval _ _ _ _ _ _ ih =>
      cases h with
      | eval h1 _ _ _ _ _ hnext =>
          obtain ⟨hok, hq, hop⟩ := ih hnext
          exact ⟨hok, by omega, hop⟩
  | cut _ _ _ _ _ _ hb hb1 hval _ ih =>
      cases h with
      | cut h1 _ _ _ _ _ _ hnext =>
          obtain ⟨hok, hq, hop⟩ := ih (hnext _ hb hb1 hval)
          exact ⟨hok, by omega, hop⟩

/-- Existence: a program that must succeed within the budgets has at least one legal run
(choosing a legal cut reply by `CakeValuation.exists_cut_point` at every cut query). -/
lemma MustSucceedWithin.exists_legalRun {n : ℕ} {P : RWProg n} {V : Fin n → CakeValuation}
    {regs : List ℝ} {qBudget opBudget : ℕ} (h : MustSucceedWithin P V regs qBudget opBudget) :
    ∃ (alloc : Fin n → Set ℝ) (qUsed opUsed : ℕ), LegalRun V P regs alloc qUsed opUsed := by
  induction h with
  | done _ _ => exact ⟨_, 0, 0, .done⟩
  | arith _ hv _ ih =>
      obtain ⟨alloc, q, o, hrun⟩ := ih
      exact ⟨alloc, q, o + 1, .arith hv hrun⟩
  | cmp _ hv _ ih =>
      obtain ⟨alloc, q, o, hrun⟩ := ih
      exact ⟨alloc, q, o + 1, .cmp hv hrun⟩
  | eval _ hl hr h0 hlr hr1 _ ih =>
      obtain ⟨alloc, q, o, hrun⟩ := ih
      exact ⟨alloc, q + 1, o, .eval hl hr h0 hlr hr1 hrun⟩
  | @cut buyer leftReg targetReg next V regs qBudget opBudget _ hl ht hl0 hl1 ht0 ht1 _ ih =>
      obtain ⟨b, ⟨hb, hb1⟩, hval⟩ := (V buyer).exists_cut_point hl0 hl1 ht0 ht1
      obtain ⟨alloc, q, o, hrun⟩ := ih b hb hb1 hval
      exact ⟨alloc, q + 1, o, .cut hl ht hl0 hl1 ht0 ht1 hb hb1 hval hrun⟩

/-- Program `P` must succeed from the empty register file on every valuation profile, using at
most `qBudget` Robertson–Webb queries and at most `opBudget` exact real arithmetic operations
and comparisons along every legal choice of cut replies. -/
def RunsWithinQueriesAndOps {n : ℕ} (P : RWProg n) (qBudget opBudget : ℕ) : Prop :=
  ∀ V : Fin n → CakeValuation, MustSucceedWithin P V [] qBudget opBudget

/-! ### Transcript-driven Robertson–Webb protocols -/

/-- A single action of a Robertson–Webb protocol:
* `done alloc`: halt and output allocation `alloc`.
* `eval buyer a b`: query `buyer` for `V_buyer([a, b])`.
* `cut buyer a t`: query `buyer` for a point `b ∈ [a, 1]` such that `V_buyer([a, b]) = t`. -/
inductive RWAction (n : ℕ) where
  | done (alloc : Fin n → Set ℝ)
  | eval (buyer : Fin n) (a b : ℝ)
  | cut (buyer : Fin n) (a t : ℝ)

/-- A deterministic Robertson–Webb protocol for `n` buyers.
At each step, the next action depends solely on the list `List ℝ` of query replies observed so far
(in chronological order). Thus the protocol cannot inspect the measures `V` directly, and arbitrary
computation from the observed replies is free. -/
structure RWProtocol (n : ℕ) where
  step : List ℝ → RWAction n

/-- Validity of a protocol action under profile `V`:
an evaluation query must specify `[a, b] ⊆ [0, 1]`, and a cut query must specify `a ∈ [0, 1]`
and target `0 ≤ t ≤ V_i([a, 1])`. -/
def ValidAction {n : ℕ} (V : Fin n → CakeValuation) : RWAction n → Prop
  | .done _ => True
  | .eval _ a b => 0 ≤ a ∧ a ≤ b ∧ b ≤ 1
  | .cut i a t => 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ (V i).val (Set.Icc a 1)

/-- `r` is a legal Robertson–Webb reply to `act` under profile `V`.
For `cut i a t`, *every* `b ∈ [a, 1]` satisfying `V_i([a, b]) = t` is legal, including every
choice of cut point on an interval of zero value. -/
def LegalReply {n : ℕ} (V : Fin n → CakeValuation) : RWAction n → ℝ → Prop
  | .done _, _ => False
  | .eval i a b, r => 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ r = (V i).val (Set.Icc a b)
  | .cut i a t, b =>
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ (V i).val (Set.Icc a 1) ∧
      a ≤ b ∧ b ≤ 1 ∧ (V i).val (Set.Icc a b) = t

/-- A transcript `rs : List ℝ` is reachable by protocol `P` on profile `V` if every reply in `rs`
is a legal reply to the action chosen by `P` on the preceding prefix of replies. -/
inductive IsReachableTranscript {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation) :
    List ℝ → Prop
  | nil : IsReachableTranscript P V []
  | snoc {rs : List ℝ} {r : ℝ} :
      IsReachableTranscript P V rs →
      LegalReply V (P.step rs) r →
      IsReachableTranscript P V (rs ++ [r])

/-- Inductive specification that from reply transcript `rs` on profile `V`, protocol `P`
issues only valid Robertson–Webb queries, terminates along *every* legal sequence of replies
(including every choice of cut point on zero-value intervals), and returns a complete,
exactly envy-free allocation when it halts. -/
inductive MustSucceed {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation) :
    List ℝ → Prop
  | done {rs : List ℝ} {alloc : Fin n → Set ℝ} :
      P.step rs = .done alloc →
      IsCompleteEnvyFree V alloc →
      MustSucceed P V rs
  | eval {rs : List ℝ} {i : Fin n} {a b : ℝ} :
      P.step rs = .eval i a b →
      0 ≤ a → a ≤ b → b ≤ 1 →
      MustSucceed P V (rs ++ [(V i).val (Set.Icc a b)]) →
      MustSucceed P V rs
  | cut {rs : List ℝ} {i : Fin n} {a t : ℝ} :
      P.step rs = .cut i a t →
      0 ≤ a → a ≤ 1 →
      0 ≤ t → t ≤ (V i).val (Set.Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        MustSucceed P V (rs ++ [b])) →
      MustSucceed P V rs

/-- A deterministic Robertson–Webb protocol is correct if it succeeds from the initial empty
transcript on every valuation profile `V`. -/
def IsCorrectProtocol {n : ℕ} (P : RWProtocol n) : Prop :=
  ∀ V : Fin n → CakeValuation, MustSucceed P V []

/-- Protocol `P` is correct and uses at most `q` Robertson–Webb queries in the worst case
across all valuation profiles and all legal sequences of replies. -/
def RunsWithinQueries {n : ℕ} (P : RWProtocol n) (q : ℕ) : Prop :=
  IsCorrectProtocol P ∧
  ∀ (V : Fin n → CakeValuation) (rs : List ℝ),
    IsReachableTranscript P V rs → rs.length ≤ q

/-! ### From computation trees to transcript-driven protocols -/

/-- Simulate program `P` from register file `regs`, feeding the replies `rs` to its queries in
order. Arithmetic operations and comparisons are stepped through deterministically. The result
is the output allocation once `.done` is reached, or the next query once the replies run out. -/
noncomputable def RWProg.simulate {n : ℕ} : RWProg n → List ℝ → List ℝ → RWAction n
  | .done bundles, regs, _ => .done (evalAlloc regs bundles)
  | .arith op next, regs, rs => next.simulate (regs ++ [evalArithOp regs op]) rs
  | .cmp op onTrue onFalse, regs, rs =>
      if evalCmpOp regs op then onTrue.simulate regs rs else onFalse.simulate regs rs
  | .eval buyer leftReg rightReg _, regs, [] =>
      .eval buyer (evalReg regs leftReg) (evalReg regs rightReg)
  | .eval _ _ _ next, regs, r :: rs => next.simulate (regs ++ [r]) rs
  | .cut buyer leftReg targetReg _, regs, [] =>
      .cut buyer (evalReg regs leftReg) (evalReg regs targetReg)
  | .cut _ _ _ next, regs, r :: rs => next.simulate (regs ++ [r]) rs

/-- The transcript-driven protocol that runs `P` from the empty register file. -/
noncomputable def RWProg.toRWProtocol {n : ℕ} (P : RWProg n) : RWProtocol n :=
  ⟨fun rs => P.simulate [] rs⟩

namespace RWProg

variable {n : ℕ}

@[simp]
lemma simulate_done (bundles : Fin n → List RegInterval) (regs rs : List ℝ) :
    (RWProg.done bundles).simulate regs rs = .done (evalAlloc regs bundles) := by
  cases rs <;> rfl

@[simp]
lemma simulate_arith (op : ArithOp) (next : RWProg n) (regs rs : List ℝ) :
    (RWProg.arith op next).simulate regs rs = next.simulate (regs ++ [evalArithOp regs op]) rs := by
  cases rs <;> rfl

lemma simulate_cmp (op : CmpOp) (onTrue onFalse : RWProg n) (regs rs : List ℝ) :
    (RWProg.cmp op onTrue onFalse).simulate regs rs =
      (if evalCmpOp regs op then onTrue else onFalse).simulate regs rs := by
  cases h : evalCmpOp regs op <;> cases rs <;> simp [simulate, h]

@[simp]
lemma simulate_eval_nil (buyer : Fin n) (leftReg rightReg : Reg) (next : RWProg n)
    (regs : List ℝ) :
    (RWProg.eval buyer leftReg rightReg next).simulate regs [] =
      .eval buyer (evalReg regs leftReg) (evalReg regs rightReg) := rfl

@[simp]
lemma simulate_eval_cons (buyer : Fin n) (leftReg rightReg : Reg) (next : RWProg n)
    (regs : List ℝ) (r : ℝ) (rs : List ℝ) :
    (RWProg.eval buyer leftReg rightReg next).simulate regs (r :: rs) =
      next.simulate (regs ++ [r]) rs := rfl

@[simp]
lemma simulate_cut_nil (buyer : Fin n) (leftReg targetReg : Reg) (next : RWProg n)
    (regs : List ℝ) :
    (RWProg.cut buyer leftReg targetReg next).simulate regs [] =
      .cut buyer (evalReg regs leftReg) (evalReg regs targetReg) := rfl

@[simp]
lemma simulate_cut_cons (buyer : Fin n) (leftReg targetReg : Reg) (next : RWProg n)
    (regs : List ℝ) (r : ℝ) (rs : List ℝ) :
    (RWProg.cut buyer leftReg targetReg next).simulate regs (r :: rs) =
      next.simulate (regs ++ [r]) rs := rfl

end RWProg

/-- If, after the transcript `rs`, protocol `U` behaves like program `P` started from register
file `regs`, and `P` must succeed within its budgets, then `U` must succeed after `rs`. -/
lemma MustSucceedWithin.mustSucceed {n : ℕ} {P : RWProg n} {V : Fin n → CakeValuation}
    {regs : List ℝ} {qBudget opBudget : ℕ} (h : MustSucceedWithin P V regs qBudget opBudget)
    {U : RWProtocol n} {rs : List ℝ} (hU : ∀ rs', U.step (rs ++ rs') = P.simulate regs rs') :
    MustSucceed U V rs := by
  induction h generalizing rs with
  | done _ hok =>
      refine .done ?_ hok
      simpa using hU []
  | arith _ _ _ ih => exact ih fun rs' => by simpa using hU rs'
  | cmp _ _ _ ih => exact ih fun rs' => by rw [hU rs', RWProg.simulate_cmp]
  | @eval buyer leftReg rightReg next V regs qBudget opBudget _ _ _ h0 hlr hr1 _ ih =>
      refine .eval (by simpa using hU []) h0 hlr hr1 (ih fun rs' => ?_)
      rw [List.append_assoc, List.singleton_append, hU, RWProg.simulate_eval_cons]
  | @cut buyer leftReg targetReg next V regs qBudget opBudget _ _ _ hl0 hl1 ht0 ht1 _ ih =>
      refine .cut (by simpa using hU []) hl0 hl1 ht0 ht1 fun b hb hb1 hval => ih b hb hb1 hval
        fun rs' => ?_
      rw [List.append_assoc, List.singleton_append, hU, RWProg.simulate_cut_cons]

/-- One legal reply to a protocol `U` that behaves like a program `P` which must succeed within
its budgets leads to a state of some program that must succeed within one fewer query. -/
lemma MustSucceedWithin.step_legal {n : ℕ} {P : RWProg n} {V : Fin n → CakeValuation}
    {regs : List ℝ} {qBudget opBudget : ℕ} (h : MustSucceedWithin P V regs qBudget opBudget)
    {U : RWProtocol n} {rs : List ℝ} (hU : ∀ rs', U.step (rs ++ rs') = P.simulate regs rs')
    {r : ℝ} (hl : LegalReply V (U.step rs) r) :
    ∃ (P' : RWProg n) (regs' : List ℝ) (qBudget' opBudget' : ℕ),
      MustSucceedWithin P' V regs' qBudget' opBudget' ∧
      (∀ rs', U.step (rs ++ [r] ++ rs') = P'.simulate regs' rs') ∧
      qBudget' + 1 ≤ qBudget := by
  induction h generalizing rs with
  | done _ _ =>
      rw [show rs = rs ++ [] by simp, hU] at hl
      simp [LegalReply] at hl
  | arith _ _ _ ih => exact ih (fun rs' => by simpa using hU rs') hl
  | cmp _ _ _ ih => exact ih (fun rs' => by rw [hU rs', RWProg.simulate_cmp]) hl
  | @eval buyer leftReg rightReg next V regs qBudget opBudget h1 _ _ _ _ _ hnext _ =>
      rw [show rs = rs ++ [] by simp, hU] at hl
      obtain ⟨-, -, -, rfl⟩ := hl
      refine ⟨next, _, qBudget - 1, opBudget, hnext, fun rs' => ?_, by omega⟩
      rw [List.append_assoc, List.singleton_append, hU, RWProg.simulate_eval_cons]
  | @cut buyer leftReg targetReg next V regs qBudget opBudget h1 _ _ _ _ _ _ hnext _ =>
      rw [show rs = rs ++ [] by simp, hU] at hl
      obtain ⟨-, -, -, -, hb, hb1, hval⟩ := hl
      refine ⟨next, regs ++ [r], qBudget - 1, opBudget, hnext r hb hb1 hval, fun rs' => ?_,
        by omega⟩
      rw [List.append_assoc, List.singleton_append, hU, RWProg.simulate_cut_cons]

/-- Bridge: a computation tree that runs within `qBudget` queries and `opBudget` operations
yields a correct transcript-driven Robertson–Webb protocol that runs within `qBudget`
queries. -/
lemma RunsWithinQueriesAndOps.toRWProtocol {n qBudget opBudget : ℕ} {P : RWProg n}
    (h : RunsWithinQueriesAndOps P qBudget opBudget) :
    RunsWithinQueries P.toRWProtocol qBudget := by
  have hU : ∀ rs', P.toRWProtocol.step ([] ++ rs') = P.simulate [] rs' := fun _ => rfl
  refine ⟨fun V => (h V).mustSucceed hU, fun V rs hrs => ?_⟩
  -- Every reachable transcript is tracked by a program state whose remaining query budget
  -- leaves room for the replies already received.
  have key : ∀ rs : List ℝ, IsReachableTranscript P.toRWProtocol V rs →
      ∃ (P' : RWProg n) (regs' : List ℝ) (qBudget' opBudget' : ℕ),
        MustSucceedWithin P' V regs' qBudget' opBudget' ∧
        (∀ rs', P.toRWProtocol.step (rs ++ rs') = P'.simulate regs' rs') ∧
        rs.length + qBudget' ≤ qBudget := by
    intro rs hrs
    induction hrs with
    | nil => exact ⟨P, [], qBudget, opBudget, h V, hU, by simp⟩
    | snoc _ hl ih =>
        obtain ⟨P', regs', q', op', hm, hstep, hlen⟩ := ih
        obtain ⟨P'', regs'', q'', op'', hm', hstep', hq⟩ := hm.step_legal hstep hl
        refine ⟨P'', regs'', q'', op'', hm', hstep', ?_⟩
        simp only [List.length_append, List.length_singleton]
        omega
  obtain ⟨_, _, q', _, _, _, hlen⟩ := key rs hrs
  omega

end LeanAlmostCubic
