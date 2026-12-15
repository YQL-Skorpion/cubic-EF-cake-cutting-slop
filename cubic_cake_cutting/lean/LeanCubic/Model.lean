import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Shared Robertson–Webb Cake-Cutting Model

This module formalizes the shared mathematical model from Section 1 (p. 1) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

* The cake `Cake = [0, 1] ⊆ ℝ`.
* Buyer valuations `CakeValuation`: finite, nonnegative, nonatomic Borel measures on `[0, 1]`.
* Bundles (`IsCakeBundle`, finite unions of subintervals of `[0, 1]`), allocations (`IsAllocation`),
  completeness (`IsComplete`), and exact envy-freeness (`IsEnvyFree`).
* Deterministic Robertson–Webb protocols (`RWProtocol`), where the protocol observes only the
  chronological sequence of real query replies (`List ℝ`), computation from replies is free,
  every query addresses one buyer, and the protocol must issue valid queries and succeed for
  *every* legal sequence of replies (including every legal choice of cut point on zero-value
  intervals).
* Worst-case query bounds (`RunsWithinQueries`) and the optimal deterministic worst-case query
  complexity (`optimalWorstCaseQueries`).
-/

namespace LeanCubic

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

/-! ### Deterministic Robertson–Webb Protocols -/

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

lemma MustSucceed.step_legal {n : ℕ} {P : RWProtocol n} {V : Fin n → CakeValuation}
    {rs : List ℝ} {r : ℝ} (hm : MustSucceed P V rs) (hl : LegalReply V (P.step rs) r) :
    MustSucceed P V (rs ++ [r]) := by
  cases hm with
  | done hstep _ =>
      rw [hstep] at hl
      exact False.elim hl
  | eval hstep _ _ _ hnext =>
      rw [hstep] at hl
      rcases hl with ⟨_, _, _, rfl⟩
      exact hnext
  | cut hstep _ _ _ _ hnext =>
      rw [hstep] at hl
      rcases hl with ⟨_, _, _, _, hab, hb1, hval⟩
      exact hnext r hab hb1 hval

lemma IsCorrectProtocol.mustSucceed_of_reachable {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation} {rs : List ℝ}
    (hrs : IsReachableTranscript P V rs) : MustSucceed P V rs := by
  induction hrs with
  | nil => exact hP V
  | snoc _ hl ih => exact ih.step_legal hl

lemma MustSucceed.validAction {n : ℕ} {P : RWProtocol n} {V : Fin n → CakeValuation}
    {rs : List ℝ} (hm : MustSucceed P V rs) : ValidAction V (P.step rs) := by
  cases hm with
  | done hstep _ => rw [hstep]; trivial
  | eval hstep ha0 hab hb1 _ => rw [hstep]; exact ⟨ha0, hab, hb1⟩
  | cut hstep ha0 ha1 ht0 ht1 _ => rw [hstep]; exact ⟨ha0, ha1, ht0, ht1⟩

lemma MustSucceed.completeEnvyFree_of_done {n : ℕ} {P : RWProtocol n}
    {V : Fin n → CakeValuation} {rs : List ℝ} {alloc : Fin n → Set ℝ}
    (hm : MustSucceed P V rs) (hdone : P.step rs = .done alloc) :
    IsCompleteEnvyFree V alloc := by
  cases hm with
  | done hstep hok =>
      rw [hdone] at hstep
      injection hstep with hEq
      exact hEq ▸ hok
  | eval hstep _ _ _ _ => rw [hdone] at hstep; cases hstep
  | cut hstep _ _ _ _ _ => rw [hdone] at hstep; cases hstep

/-- Every `MustSucceed` state on a reachable transcript extends to at least one complete legal
halting execution (using `CakeValuation.exists_cut_point` at every cut query). -/
lemma MustSucceed.exists_halting_extension {n : ℕ} {P : RWProtocol n}
    {V : Fin n → CakeValuation} {rs : List ℝ}
    (hm : MustSucceed P V rs) (hrs : IsReachableTranscript P V rs) :
    ∃ (rs' : List ℝ) (alloc : Fin n → Set ℝ),
      rs.IsPrefix rs' ∧
      IsReachableTranscript P V rs' ∧
      P.step rs' = .done alloc ∧
      IsCompleteEnvyFree V alloc := by
  induction hm with
  | @done rs alloc hstep hok =>
      exact ⟨rs, alloc, List.prefix_rfl, hrs, hstep, hok⟩
  | @eval rs i a b hstep ha0 hab hb1 _ ih =>
      have hl : LegalReply V (P.step rs) ((V i).val (Set.Icc a b)) := by
        rw [hstep]; exact ⟨ha0, hab, hb1, rfl⟩
      obtain ⟨rs', alloc, hpref, hrs', hdone, hok⟩ := ih (hrs.snoc hl)
      exact ⟨rs', alloc, (List.prefix_append rs _).trans hpref, hrs', hdone, hok⟩
  | @cut rs i a t hstep ha0 ha1 ht0 ht1 _ ih =>
      obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha0 ha1 ht0 ht1
      have hl : LegalReply V (P.step rs) b := by
        rw [hstep]; exact ⟨ha0, ha1, ht0, ht1, hab, hb1, hval⟩
      obtain ⟨rs', alloc, hpref, hrs', hdone, hok⟩ := ih b hab hb1 hval (hrs.snoc hl)
      exact ⟨rs', alloc, (List.prefix_append rs _).trans hpref, hrs', hdone, hok⟩

/-- Protocol `P` is correct and uses at most `q` Robertson–Webb queries in the worst case
across all valuation profiles and all legal sequences of replies. -/
def RunsWithinQueries {n : ℕ} (P : RWProtocol n) (q : ℕ) : Prop :=
  IsCorrectProtocol P ∧
  ∀ (V : Fin n → CakeValuation) (rs : List ℝ),
    IsReachableTranscript P V rs → rs.length ≤ q

/-- The optimal worst-case deterministic Robertson–Webb query complexity of complete,
exact envy-free cake cutting among `n` buyers. -/
noncomputable def optimalWorstCaseQueries (n : ℕ) : ℕ :=
  sInf { q : ℕ | ∃ P : RWProtocol n, RunsWithinQueries P q }

end LeanCubic
