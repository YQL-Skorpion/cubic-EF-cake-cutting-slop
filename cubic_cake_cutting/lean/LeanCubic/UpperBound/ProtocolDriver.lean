import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import LeanCubic.UpperBound.PrivateFit
import LeanCubic.UpperBound.ChartsAndIntervals
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.ScaleAndCharging
import LeanCubic.UpperBound.VerifiedReturns
import LeanCubic.UpperBound.GlobalComplexity

/-!
# Outer Recursive Robertson–Webb Protocol Driver and Global $O(n^3)$ Proof

This module formalizes the outer recursive Robertson–Webb protocol driver, global completeness and
exact envy-freeness (`IsCompleteEnvyFree`), and deterministic $O(n^3)$ worst-case query bound
(`RunsWithinQueries`) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*
(Sections 3.1, 3.2, 3.3, 3.4(b)–(c), 3.5, and Appendices A.1–A.2 & B):

1. **Outcome-Dependent Query Specification (`SpecDep`, `seqFinDep`)**:
   Compositional outcome-dependent query-count calculus over `RWTree n α` and dependent sequential
   execution across `Fin m` child subproblems, bridging directly to `RWTree.Spec` and
   `RWTree.Spec.runsWithinQueries`.
2. **Recorded Chart Plans & Appendix A.1–A.2 Quantitative Division Plan Compiler
   (`numLogicalAtoms`, `RawDivisionPlan.IsQuantProperPlan`, `selectQuantDivisionPlan`)**:
   `V`-free deterministic fractional-division plan selection on recorded chart segment sums,
   compiling mixed bank-null separations, non-elementary graph component splits
   (`component_fractional_division`), and Proposition 3.2.1(3) unspent-account returns
   (`.null`, `.graph`, `.measured` via Lemma A.1 + `translateRefundPlan`) into proper physical
   `FractionalDivisionPlan`s carrying the exact Section B.1/B.4 quantitative bounds on `plan.beta`,
   exceptional refund colors and `≤ 6`-dimensional non-exceptional span, and logical atoms.
3. **History-Free Section 3.5 Phase Potential (`phasePotential`)**:
   Explicit nonnegative potential function over `(K, k, inPB, inPT, G)` bounding all eight
   Section 3.5 charging buckets by `phasePotentialConst * K^3` above `K_0_cutoff`, decreasing by at
   least `trialW C_w K j` on every certified level-`j` event, and decreasing by at least `w_1`
   across every phase-continuing division via `certPotential_division_le`.
4. **Oracle Interfaces (`GenuineTrialOracle`, `PhysicalDivisionOracle`)**:
   Clean, `V`-free `RWTree` subroutine interfaces and Hoare specifications for genuine elementary
   trials (Proposition 3.2.1 & Section 3.4(b)) and physical division compilation (Appendix B).
5. **Recursive Positive-Population Solver (`solveSubproblem`) & Global Driver
   (`runTopLevelProtocol`, `cubic_upper_bound_from_oracles`)**:
   Initial $n$-query cake evaluation, zero-total reduction, positive-population recursion over
   base $k = 1$, all-null banks (`allNullBankCompletion`), mixed bank-null splits, non-elementary
   splits, and elementary trials, establishing lexicographic well-foundedness on `(k, |G|)`,
   one-step guard-invariant preservation, `IsCompleteEnvyFree`, and deterministic $O(n^3)$
   `RunsWithinQueries`.
-/

namespace LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: Outcome-Dependent Query-Tree Specification (`SpecDep`) -/

/-- Outcome-dependent specification `SpecDep V post t` on `RWTree n α`:
on valuation profile `V`, tree `t` issues only valid Robertson–Webb queries and terminates along
*every* legal sequence of replies (including every legal cut choice on zero-value plateaus) with a
return value `x : α` after `m : ℕ` queries satisfying `post x m`. -/
inductive SpecDep {n : ℕ} (V : Fin n → CakeValuation) {α : Type} :
    (α → ℕ → Prop) → RWTree n α → Prop
  | pure {post : α → ℕ → Prop} {x : α} :
      post x 0 →
      SpecDep V post (.pure x)
  | eval {post : α → ℕ → Prop} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ b → b ≤ 1 →
      SpecDep V (fun x m => post x (m + 1)) (k ((V i).val (Set.Icc a b))) →
      SpecDep V post (.eval i a b k)
  | cut {post : α → ℕ → Prop} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ 1 →
      0 ≤ t → t ≤ (V i).val (Set.Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        SpecDep V (fun x m => post x (m + 1)) (k b)) →
      SpecDep V post (.cut i a t k)

namespace SpecDep

lemma mono {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post₁ post₂ : α → ℕ → Prop} {t : RWTree n α}
    (hs : SpecDep V post₁ t)
    (himp : ∀ x m, post₁ x m → post₂ x m) :
    SpecDep V post₂ t := by
  induction hs generalizing post₂ with
  | pure hp => exact .pure (himp _ 0 hp)
  | eval ha0 hab hb1 _ ih =>
      exact .eval ha0 hab hb1 (ih fun x m h => himp x (m + 1) h)
  | cut ha0 ha1 ht0 ht1 _ ih =>
      exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 =>
        ih b h1 h2 h3 fun x m h => himp x (m + 1) h

lemma of_spec {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {P : α → Prop} {q : ℕ} {t : RWTree n α}
    (hs : RWTree.Spec V P q t) :
    SpecDep V (fun x m => P x ∧ m ≤ q) t := by
  induction hs with
  | pure hp => exact .pure ⟨hp, Nat.zero_le _⟩
  | eval ha0 hab hb1 _ ih =>
      exact .eval ha0 hab hb1 (ih.mono fun _ _ ⟨h1, h2⟩ => ⟨h1, Nat.succ_le_succ h2⟩)
  | cut ha0 ha1 ht0 ht1 _ ih =>
      exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 =>
        (ih b h1 h2 h3).mono fun _ _ ⟨ha, hb⟩ => ⟨ha, Nat.succ_le_succ hb⟩

lemma exists_witness {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → ℕ → Prop} {t : RWTree n α}
    (hs : SpecDep V post t) :
    ∃ x m, post x m := by
  induction hs with
  | pure hp => exact ⟨_, 0, hp⟩
  | eval _ _ _ _ ih =>
      obtain ⟨x, m, hm⟩ := ih
      exact ⟨x, m + 1, hm⟩
  | @cut _ i a t₀ _ ha0 ha1 ht0 ht1 _ ih =>
      obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha0 ha1 ht0 ht1
      obtain ⟨x, m, hm⟩ := ih b hab hb1 hval
      exact ⟨x, m + 1, hm⟩

lemma to_spec {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post : α → ℕ → Prop} {t : RWTree n α}
    (hs : SpecDep V post t)
    {P : α → Prop} {Q : ℕ}
    (himp : ∀ x m, post x m → P x ∧ m ≤ Q) :
    RWTree.Spec V P Q t := by
  induction hs generalizing P Q with
  | pure hp => exact .pure (himp _ 0 hp).1
  | eval ha0 hab hb1 hnext ih =>
      obtain ⟨x₀, m₀, hm₀⟩ := hnext.exists_witness
      have hQ : m₀ + 1 ≤ Q := (himp x₀ (m₀ + 1) hm₀).2
      rcases Q with _ | Q'
      · omega
      · exact .eval ha0 hab hb1 (ih fun x m h =>
          ⟨(himp x (m + 1) h).1, Nat.le_of_succ_le_succ (himp x (m + 1) h).2⟩)
  | @cut _ i a t₀ _ ha0 ha1 ht0 ht1 hnext ih =>
      obtain ⟨b₀, ⟨hab₀, hb1₀⟩, hval₀⟩ := (V i).exists_cut_point ha0 ha1 ht0 ht1
      obtain ⟨x₀, m₀, hm₀⟩ := (hnext b₀ hab₀ hb1₀ hval₀).exists_witness
      have hQ : m₀ + 1 ≤ Q := (himp x₀ (m₀ + 1) hm₀).2
      rcases Q with _ | Q'
      · omega
      · exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 =>
          ih b h1 h2 h3 fun x m h =>
            ⟨(himp x (m + 1) h).1, Nat.le_of_succ_le_succ (himp x (m + 1) h).2⟩

lemma bind {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → ℕ → Prop} {postB : β → ℕ → Prop}
    {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : SpecDep V postA t₁)
    (h₂ : ∀ x m₁, postA x m₁ → SpecDep V (fun y m₂ => postB y (m₁ + m₂)) (t₂ x)) :
    SpecDep V postB (t₁.bind t₂) := by
  induction h₁ generalizing postB with
  | pure hp =>
      dsimp [RWTree.bind]
      exact (h₂ _ 0 hp).mono fun y m₂ h => by simpa using h
  | eval ha0 hab hb1 _ ih =>
      dsimp [RWTree.bind]
      refine .eval ha0 hab hb1 (ih fun x m₁ h => ?_)
      exact (h₂ x (m₁ + 1) h).mono fun y m₂ hm => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at hm
  | cut ha0 ha1 ht0 ht1 _ ih =>
      dsimp [RWTree.bind]
      refine .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 fun x m₁ h => ?_
      exact (h₂ x (m₁ + 1) h).mono fun y m₂ hm => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at hm

lemma map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → ℕ → Prop} {postB : β → ℕ → Prop}
    {t : RWTree n α} {f : α → β}
    (ht : SpecDep V postA t)
    (hf : ∀ x m, postA x m → postB (f x) m) :
    SpecDep V postB (t.map f) := by
  unfold RWTree.map
  refine ht.bind fun x m₁ hx => .pure ?_
  simpa using hf x m₁ hx

end SpecDep

/-- Sequentially execute a dependently typed family of `m` query trees indexed by `Fin m`. -/
def seqFinDep {n : ℕ} :
    ∀ {m : ℕ} {α : Fin m → Type},
      (∀ c : Fin m, RWTree n (α c)) → RWTree n (∀ c : Fin m, α c)
  | 0, _, _ => .pure (fun c => Fin.elim0 c)
  | _ + 1, _, ts =>
      (ts 0).bind fun x₀ =>
        (seqFinDep (fun c => ts c.succ)).map fun xs =>
          Fin.cases x₀ xs

/-- Dependent `SpecDep` rule for `seqFinDep`: runs each `c : Fin m` in order and sums their query
counts `q = ∑ c : Fin m, qs c`. -/
lemma seqFinDep_specDep {n : ℕ} {V : Fin n → CakeValuation} :
    ∀ {m : ℕ} {α : Fin m → Type}
      {post : ∀ c : Fin m, α c → ℕ → Prop}
      {ts : ∀ c : Fin m, RWTree n (α c)},
      (∀ c : Fin m, SpecDep V (post c) (ts c)) →
      SpecDep V
        (fun xs q => ∃ qs : Fin m → ℕ, q = ∑ c : Fin m, qs c ∧ ∀ c : Fin m, post c (xs c) (qs c))
        (seqFinDep ts)
  | 0, _, _, _, _ =>
      .pure ⟨fun c => Fin.elim0 c, by simp, fun c => Fin.elim0 c⟩
  | m + 1, _, post, ts, hts => by
      dsimp [seqFinDep]
      refine (hts 0).bind fun x₀ q₀ hx₀ => ?_
      refine (seqFinDep_specDep (fun c : Fin m => hts c.succ)).map fun xs q_rest hrest => ?_
      rcases hrest with ⟨qs_rest, rfl, hxs⟩
      refine ⟨Fin.cases q₀ qs_rest, ?_, ?_⟩
      · symm
        exact Fin.sum_univ_succ (Fin.cases q₀ qs_rest)
      · intro c
        refine Fin.cases ?_ ?_ c
        · simpa using hx₀
        · intro c'
          simpa using hxs c'

/-! ## Section 2: Recorded Chart Integrals & Appendix A.1–A.2 Division Plan Compiler -/

/-- Total 0-default lookup at index `i` of a real list. -/
def listAtZero : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listAtZero xs i

lemma listAtZero_map_get {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (r : Fin l.length),
      listAtZero (l.map f) r.1 = f (l.get r)
  | [], r => Fin.elim0 r
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: as, ⟨i + 1, h⟩ => listAtZero_map_get f as ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Number of logical atoms of a family of step functions `f : Fin k → StepFn B` on chart `B`
(Section B.1, lines 1435–1437 & Appendix H): `1` plus the number of internal adjacent segment
boundaries `i + 1 < B.segs.length` across which *some* `b : Fin k` changes value. -/
noncomputable def numLogicalAtoms {k : ℕ} (B : Chart) (f : Fin k → StepFn B) : ℕ :=
  1 + (Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
    ∃ b : Fin k,
      f b ⟨i.1, by omega⟩ ≠ f b ⟨i.1 + 1, by omega⟩).card

lemma one_le_numLogicalAtoms {k : ℕ} (B : Chart) (f : Fin k → StepFn B) :
    1 ≤ numLogicalAtoms B f := by
  unfold numLogicalAtoms
  omega

lemma numLogicalAtoms_le_max_length {k : ℕ} (B : Chart) (f : Fin k → StepFn B) :
    numLogicalAtoms B f ≤ max 1 B.segs.length := by
  unfold numLogicalAtoms
  have hcard : (Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
      ∃ b : Fin k, f b ⟨i.1, by omega⟩ ≠ f b ⟨i.1 + 1, by omega⟩).card ≤ B.segs.length - 1 := by
    calc _ ≤ (Finset.univ : Finset (Fin (B.segs.length - 1))).card := Finset.card_le_univ _
      _ = B.segs.length - 1 := Fintype.card_fin _
  omega

/-- Prepend a step function `Q` at index `0` to a family `f : Fin k → StepFn B`. -/
def consStepFn {k : ℕ} {B : Chart} (Q : StepFn B) (f : Fin k → StepFn B) :
    Fin (k + 1) → StepFn B :=
  Fin.cases (motive := fun _ => StepFn B) Q f

/-- Concatenate two families of step functions `f : Fin k₁ → StepFn B` and `g : Fin k₂ → StepFn B`. -/
def appendStepFn {k₁ k₂ : ℕ} {B : Chart} (f : Fin k₁ → StepFn B) (g : Fin k₂ → StepFn B) :
    Fin (k₁ + k₂) → StepFn B :=
  fun c => if h : c.1 < k₁ then f ⟨c.1, h⟩ else g ⟨c.1 - k₁, by omega⟩

lemma numLogicalAtoms_eq_one_of_const {k : ℕ} (B : Chart) (c : Fin k → ℝ) :
    numLogicalAtoms B (fun b _ => c b) = 1 := by
  simp [numLogicalAtoms]

lemma numLogicalAtoms_le_of_agree {k₁ k₂ : ℕ} (B : Chart)
    (f : Fin k₁ → StepFn B) (g : Fin k₂ → StepFn B)
    (hagree : ∀ r₁ r₂ : Fin B.segs.length,
      (∀ c : Fin k₁, f c r₁ = f c r₂) → (∀ b : Fin k₂, g b r₁ = g b r₂)) :
    numLogicalAtoms B g ≤ numLogicalAtoms B f := by
  unfold numLogicalAtoms
  refine Nat.add_le_add_left (Finset.card_le_card fun i hi => ?_) 1
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨b, hb⟩ := hi.2
  exact hb (hagree ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ hnot b)

lemma one_le_atomBound (k C_atom : ℕ) : 1 ≤ (1000 * (k + 2)) ^ C_atom :=
  Nat.one_le_pow C_atom (1000 * (k + 2)) (by omega)

private lemma zpow_neg_le_zpow_neg {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ (-(n : ℤ)) ≤ x ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le zero_lt_one hx) m) (pow_le_pow_right₀ hx hmn)

/-- Runtime (`V`-free) unspent account on chart `B` passed into `PhysicalDivisionOracle` so that
if Section B.4 reaches the `k^{0.95}` class-count threshold (`stopThr`), Section B.3 restores `B`
and its unspent account `(M_acct, refund, w_star)` directly with `≤ 2 * H_levels k + C_ref`
exceptional refund titles (Section B.4, line 1749 & Section B.3, lines 1590–1597). -/
structure UnspentAccount (k : ℕ) (B : Chart) where
  M_acct : Fin k ≃ Fin k
  refund : Fin k → StepFn B
  w_star : ℝ

namespace UnspentAccount

/-- Trivial zero-refund unspent account (`refund = 0`, `w_star = 1`) for subproblem-entry splits
(mixed bank-null splits and non-elementary graph splits). -/
def zero (k : ℕ) (B : Chart) (M₀ : Fin k ≃ Fin k) : UnspentAccount k B where
  M_acct := M₀
  refund := fun _ _ => 0
  w_star := 1

/-- Semantic and quantitative validity of an `UnspentAccount k B` (Proposition 3.2.1(3) &
Section B.3 entrance hypothesis): nonnegative refunds on `≤ 2 * H_levels k + C_ref` titles,
residual density `1 - ∑ refund ≥ w_star ≥ (1000 k)^{-c_r}`, open perfect matching `M_acct` of
`G_div`, and effective row shortfall `≤ τ_k * ∫_B (1 - ∑ refund) dv_a`. -/
def Valid (c_r C_ref : ℕ) {k : ℕ} {B : Chart}
    (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ)
    (v : Fin k → CakeValuation)
    (acct : UnspentAccount k B) : Prop :=
  (∀ (b : Fin k) (r : Fin B.segs.length), 0 ≤ acct.refund b r) ∧
  (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ acct.w_star ∧
  (∀ r : Fin B.segs.length, acct.w_star ≤ 1 - ∑ b : Fin k, acct.refund b r) ∧
  (Finset.univ.filter (fun b : Fin k => ∃ r, acct.refund b r ≠ 0)).card ≤
    2 * H_levels k + C_ref ∧
  G_div.IsPerfectMatching acct.M_acct ∧
  (∀ a : Fin k,
    G_div.rowShortfall
      (fun a' b' => preScores a' b' + stepIntegral B (acct.refund b') (v a'))
      acct.M_acct a ≤
      tauParam k * stepIntegral B (fun r => 1 - ∑ b : Fin k, acct.refund b r) (v a))

lemma zero_valid {c_r C_ref k : ℕ} (hk1 : 1 ≤ k) {B : Chart} (hB : B.Valid)
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v : Fin k → CakeValuation} {M₀ : Fin k ≃ Fin k}
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * (v a).val B.toSet) :
    (zero k B M₀).Valid c_r C_ref G scores v := by
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    linarith
  have hw_ge : (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ (1 : ℝ) := by
    simpa using zpow_neg_le_zpow_neg hN1 (Nat.zero_le c_r)
  have hstep0 : ∀ a' : Fin k, stepIntegral B (fun _ => (0 : ℝ)) (v a') = 0 := by
    intro a'
    simp [stepIntegral]
  have hstep1 : ∀ a : Fin k,
      stepIntegral B (fun _ => 1 - ∑ _ : Fin k, (0 : ℝ)) (v a) = (v a).val B.toSet := by
    intro a
    have hfn : (fun _ : Fin B.segs.length => 1 - ∑ _ : Fin k, (0 : ℝ)) = (1 : StepFn B) := by
      ext
      simp
    rw [hfn, stepIntegral_one hB (v a)]
  refine ⟨fun _ _ => le_rfl, hw_ge, fun _ => by simp [zero], by simp [zero], hM₀, fun a => ?_⟩
  dsimp only [zero]
  simp_rw [hstep0, add_zero, hstep1]
  exact hshort a

end UnspentAccount

/-- Pure (`V`-free) data of a fractional division plan on chart `B` for `k` buyers and `k` titles. -/
structure RawDivisionPlan (k : ℕ) (B : Chart) where
  f : Fin k → StepFn B
  spare : ℝ
  beta : ℝ
  M : Fin k ≃ Fin k
  part : Fin k → Option ℕ

namespace RawDivisionPlan

/-- Fallback dummy plan used only in unreachable branches when preconditions do not hold. -/
def dummy (k : ℕ) (B : Chart) : RawDivisionPlan k B where
  f := fun _ _ => 0
  spare := 1
  beta := 1
  M := Equiv.refl (Fin k)
  part := fun _ => some 0

/-- Forget the valuation proof fields of a `FractionalDivisionPlan` to obtain `V`-free data. -/
def ofFractional {k : ℕ} {B : Chart}
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v : Fin k → CakeValuation}
    (P : FractionalDivisionPlan B G scores v) : RawDivisionPlan k B where
  f := P.f
  spare := P.spare
  beta := P.beta
  M := P.M
  part := P.part

/-- `plan` is a valid, proper `FractionalDivisionPlan` on `(B, G, scores)` for valuations `v`. -/
def IsProperPlan {k : ℕ} {B : Chart}
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (v : Fin k → CakeValuation) (plan : RawDivisionPlan k B) : Prop :=
  ∃ P : FractionalDivisionPlan B G scores v,
    ofFractional P = plan ∧ P.IsProper

/-- `V`-free quantitative Appendix B bounds on a fractional division plan `plan` paired with
unspent-account refund rates `refund` (Proposition 3.2.1(3), Section B.1 lines 1399–1402 &
1435–1450, and Section B.4 lines 1705 & 1715–1722):
1. Inverse-polynomial margin lower bound `((1000 * (k : ℝ)) ^ (-(b_0 : ℤ))) ≤ plan.beta`.
2. At most `2 * H_levels k + C_ref` exceptional colors containing the support of `refund`, with all
   non-exceptional rates `plan.f b` lying in a `≤ 6`-dimensional subspace of `StepFn B` containing
   the constant step function `1`.
3. At most `(1000 * (k + 2)) ^ C_atom` joint logical atoms of `(plan.f, refund)` on `B`. -/
def HasQuantBounds {k : ℕ} {B : Chart} (b_0 C_ref C_atom : ℕ)
    (refund : Fin k → StepFn B) (plan : RawDivisionPlan k B) : Prop :=
  (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ plan.beta ∧
  (∃ exc : Finset (Fin k),
    exc.card ≤ 2 * H_levels k + C_ref ∧
    (∀ b : Fin k, b ∉ exc → ∀ r : Fin B.segs.length, refund b r = 0) ∧
    ∃ basis : Fin 6 → StepFn B,
      (1 : StepFn B) ∈ Submodule.span ℝ (Set.range basis) ∧
      ∀ b : Fin k, b ∉ exc → plan.f b ∈ Submodule.span ℝ (Set.range basis)) ∧
  numLogicalAtoms B (appendStepFn plan.f refund) ≤ (1000 * (k + 2)) ^ C_atom

/-- `plan` is a valid, proper `FractionalDivisionPlan` on `(B, G, scores)` for valuations `v`
satisfying all three Appendix B quantitative invariants `(b_0, C_ref, C_atom)` jointly with
`refund`. -/
def IsQuantProperPlan {k : ℕ} {B : Chart} (b_0 C_ref C_atom : ℕ)
    (refund : Fin k → StepFn B)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ)
    (v : Fin k → CakeValuation) (plan : RawDivisionPlan k B) : Prop :=
  plan.IsProperPlan G scores v ∧ plan.HasQuantBounds b_0 C_ref C_atom refund

lemma HasQuantBounds.mono {k : ℕ} (hk : 1 ≤ k) {B : Chart}
    {b₀ b₀' C_ref C_ref' C_atom C_atom' : ℕ}
    (hb : b₀ ≤ b₀') (hC_ref : C_ref ≤ C_ref') (hC_atom : C_atom ≤ C_atom')
    {refund : Fin k → StepFn B} {plan : RawDivisionPlan k B}
    (h : plan.HasQuantBounds b₀ C_ref C_atom refund) :
    plan.HasQuantBounds b₀' C_ref' C_atom' refund := by
  rcases h with ⟨hbeta, ⟨exc, hexc, href0, hspan⟩, hatom⟩
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  refine ⟨(zpow_neg_le_zpow_neg hN1 hb).trans hbeta, ⟨exc, by omega, href0, hspan⟩,
    hatom.trans (Nat.pow_le_pow_right (by omega) hC_atom)⟩

end RawDivisionPlan

/-- Valuation profile `v : Fin k → CakeValuation` agrees on all segments of `B` with the recorded
segment-value lists `bvals`. -/
def MatchesRecorded (k : ℕ) (B : Chart) (bvals : Fin k → List ℝ)
    (v : Fin k → CakeValuation) : Prop :=
  ∀ (a : Fin k) (r : Fin B.segs.length),
    (v a).val (B.segs.get r).toSet = listAtZero (bvals a) r.1

lemma matchesRecorded_of_bankVals {k : ℕ} {B : Chart} (hB : B.Valid)
    {bvals : Fin k → List ℝ} {v : Fin k → CakeValuation}
    (hbvals : ∀ a : Fin k, bvals a = B.segs.map (fun s => (v a).val (Set.Icc s.a s.b))) :
    MatchesRecorded k B bvals v := by
  intro a r
  rw [hbvals a, listAtZero_map_get]
  have hs : (B.segs.get r).Valid := hB.1 _ (List.get_mem B.segs r)
  exact (B.segs.get r).val_toSet (v a) hs.2.1

lemma sum_bankVals_eq_val {k : ℕ} {B : Chart} (hB : B.Valid)
    {bvals : Fin k → List ℝ} {v : Fin k → CakeValuation}
    (hbvals : ∀ a : Fin k, bvals a = B.segs.map (fun s => (v a).val (Set.Icc s.a s.b)))
    (a : Fin k) :
    (bvals a).sum = (v a).val B.toSet := by
  rw [hB.val_toSet_Icc (v a), hbvals a]

lemma stepIntegral_eq_of_matchesRecorded {k : ℕ} {B : Chart} {bvals : Fin k → List ℝ}
    {v₁ v₂ : Fin k → CakeValuation}
    (hm₁ : MatchesRecorded k B bvals v₁)
    (hm₂ : MatchesRecorded k B bvals v₂)
    (g : StepFn B) (a : Fin k) :
    stepIntegral B g (v₁ a) = stepIntegral B g (v₂ a) := by
  unfold stepIntegral
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hm₁ a r, hm₂ a r]

lemma isProperPlan_congr_matchesRecorded {k : ℕ} {B : Chart} {bvals : Fin k → List ℝ}
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v₁ v₂ : Fin k → CakeValuation}
    (hm₁ : MatchesRecorded k B bvals v₁)
    (hm₂ : MatchesRecorded k B bvals v₂)
    {plan : RawDivisionPlan k B}
    (hp₁ : plan.IsProperPlan G scores v₁) :
    plan.IsProperPlan G scores v₂ := by
  rcases hp₁ with ⟨P, rfl, hprop⟩
  have heq : ∀ (g : StepFn B) (a : Fin k), stepIntegral B g (v₁ a) = stepIntegral B g (v₂ a) :=
    stepIntegral_eq_of_matchesRecorded hm₁ hm₂
  let P₂ : FractionalDivisionPlan B G scores v₂ :=
    { f := P.f
      spare := P.spare
      beta := P.beta
      M := P.M
      part := P.part
      f_nonneg := P.f_nonneg
      const_spare := P.const_spare
      beta_pos := P.beta_pos
      beta_le_spare := P.beta_le_spare
      is_matching := P.is_matching
      part_none_iff := fun a => by rw [← heq 1 a]; exact P.part_none_iff a
      within_shortfall := fun a b hpos hedge hpart => by
        rw [← heq 1 a] at hpos ⊢
        rw [← heq (fun r => (1 : StepFn B) r * P.f b r) a,
            ← heq (fun r => (1 : StepFn B) r * P.f (P.M a) r) a]
        exact P.within_shortfall a b hpos hedge hpart
      outside_lead := fun a b hpos hedge hpart => by
        rw [← heq 1 a] at hpos ⊢
        rw [← heq (fun r => (1 : StepFn B) r * P.f b r) a,
            ← heq (fun r => (1 : StepFn B) r * P.f (P.M a) r) a]
        exact P.outside_lead a b hpos hedge hpart
      null_favorite := fun a b hzero hedge => by
        rw [← heq 1 a] at hzero
        rw [← heq (fun r => (1 : StepFn B) r * P.f b r) a,
            ← heq (fun r => (1 : StepFn B) r * P.f (P.M a) r) a]
        exact P.null_favorite a b hzero hedge }
  exact ⟨P₂, rfl, hprop⟩

lemma isQuantProperPlan_congr_matchesRecorded {k : ℕ} {B : Chart}
    {b_0 C_ref C_atom : ℕ} {bvals : Fin k → List ℝ}
    {refund : Fin k → StepFn B}
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v₁ v₂ : Fin k → CakeValuation}
    (hm₁ : MatchesRecorded k B bvals v₁)
    (hm₂ : MatchesRecorded k B bvals v₂)
    {plan : RawDivisionPlan k B}
    (hp₁ : plan.IsQuantProperPlan b_0 C_ref C_atom refund G scores v₁) :
    plan.IsQuantProperPlan b_0 C_ref C_atom refund G scores v₂ :=
  ⟨isProperPlan_congr_matchesRecorded hm₁ hm₂ hp₁.1, hp₁.2⟩

/-- Deterministic, `V`-free fractional-division plan selector from recorded chart segment values. -/
noncomputable def selectDivisionPlan (k : ℕ) (B : Chart) (bvals : Fin k → List ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) :
    RawDivisionPlan k B :=
  if h : ∃ plan : RawDivisionPlan k B,
      ∀ v : Fin k → CakeValuation, MatchesRecorded k B bvals v →
        plan.IsProperPlan G scores v
  then h.choose
  else RawDivisionPlan.dummy k B

/-- Soundness of `selectDivisionPlan`: whenever *some* proper `FractionalDivisionPlan` exists for
the true valuations `v₀` and `bvals` matches `v₀`, `selectDivisionPlan` returns a proper
`FractionalDivisionPlan` for `v₀` without ever inspecting `v₀` directly. -/
lemma selectDivisionPlan_of_exists {k : ℕ} {B : Chart} {bvals : Fin k → List ℝ}
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v₀ : Fin k → CakeValuation}
    (hm₀ : MatchesRecorded k B bvals v₀)
    (hex : ∃ P : FractionalDivisionPlan B G scores v₀, P.IsProper) :
    (selectDivisionPlan k B bvals G scores).IsProperPlan G scores v₀ := by
  obtain ⟨P, hprop⟩ := hex
  have h_all : ∃ plan : RawDivisionPlan k B,
      ∀ v : Fin k → CakeValuation, MatchesRecorded k B bvals v →
        plan.IsProperPlan G scores v := by
    refine ⟨RawDivisionPlan.ofFractional P, fun v hmv => ?_⟩
    exact isProperPlan_congr_matchesRecorded hm₀ hmv ⟨P, rfl, hprop⟩
  unfold selectDivisionPlan
  simp only [h_all, ↓reduceDIte]
  exact h_all.choose_spec v₀ hm₀

/-- Deterministic, `V`-free quantitative fractional-division plan selector from recorded chart
segment values and `refund`, guaranteeing all three Appendix B quantitative invariants
`(b_0, C_ref, C_atom)` jointly with `refund`. -/
noncomputable def selectQuantDivisionPlan (b_0 C_ref C_atom : ℕ)
    (k : ℕ) (B : Chart) (bvals : Fin k → List ℝ)
    (refund : Fin k → StepFn B)
    (G : BipOpenGraph (Fin k) (Fin k)) (scores : Fin k → Fin k → ℝ) :
    RawDivisionPlan k B :=
  if h : ∃ plan : RawDivisionPlan k B,
      ∀ v : Fin k → CakeValuation, MatchesRecorded k B bvals v →
        plan.IsQuantProperPlan b_0 C_ref C_atom refund G scores v
  then h.choose
  else RawDivisionPlan.dummy k B

/-- Soundness of `selectQuantDivisionPlan`: whenever *some* proper `FractionalDivisionPlan`
satisfying `HasQuantBounds b_0 C_ref C_atom refund` exists for the true valuations `v₀` and `bvals`
matches `v₀`, `selectQuantDivisionPlan` returns a quantitative proper `FractionalDivisionPlan` for
`v₀` without ever inspecting `v₀` directly. -/
lemma selectQuantDivisionPlan_of_exists {b_0 C_ref C_atom k : ℕ} {B : Chart}
    {bvals : Fin k → List ℝ}
    {refund : Fin k → StepFn B}
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v₀ : Fin k → CakeValuation}
    (hm₀ : MatchesRecorded k B bvals v₀)
    (hex : ∃ P : FractionalDivisionPlan B G scores v₀,
      P.IsProper ∧ (RawDivisionPlan.ofFractional P).HasQuantBounds b_0 C_ref C_atom refund) :
    (selectQuantDivisionPlan b_0 C_ref C_atom k B bvals refund G scores).IsQuantProperPlan
      b_0 C_ref C_atom refund G scores v₀ := by
  obtain ⟨P, hprop, hquant⟩ := hex
  have h_all : ∃ plan : RawDivisionPlan k B,
      ∀ v : Fin k → CakeValuation, MatchesRecorded k B bvals v →
        plan.IsQuantProperPlan b_0 C_ref C_atom refund G scores v := by
    refine ⟨RawDivisionPlan.ofFractional P, fun v hmv => ?_⟩
    exact isQuantProperPlan_congr_matchesRecorded hm₀ hmv ⟨⟨P, rfl, hprop⟩, hquant⟩
  unfold selectQuantDivisionPlan
  simp only [h_all, ↓reduceDIte]
  exact h_all.choose_spec v₀ hm₀

private lemma hasQuantBounds_of_const_f {k b_0 C_ref C_atom : ℕ} {B : Chart}
    {plan : RawDivisionPlan k B}
    (hbeta : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ plan.beta)
    (hconst : ∃ f_const : Fin k → ℝ, plan.f = fun b _ => f_const b) :
    plan.HasQuantBounds b_0 C_ref C_atom (fun _ _ => 0) := by
  obtain ⟨f_const, hf_eq⟩ := hconst
  let basis : Fin 6 → StepFn B := fun i => if i.1 = 0 then (1 : StepFn B) else 0
  have hb0 : (1 : StepFn B) ∈ Submodule.span ℝ (Set.range basis) :=
    Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
  refine ⟨hbeta, ⟨∅, by simp, fun _ _ _ => rfl, basis, hb0, fun b _ => ?_⟩, ?_⟩
  · have hfb : plan.f b = f_const b • (1 : StepFn B) := by
      rw [hf_eq]
      ext r
      simp
    rw [hfb]
    exact Submodule.smul_mem _ (f_const b) hb0
  · have happ_const :
        appendStepFn plan.f (fun _ _ => (0 : ℝ)) =
          fun (c : Fin (k + k)) (_ : Fin B.segs.length) =>
            if h : c.1 < k then f_const ⟨c.1, h⟩ else 0 := by
      ext c r
      unfold appendStepFn
      split_ifs with h
      · rw [hf_eq]
      · rfl
    rw [happ_const, numLogicalAtoms_eq_one_of_const]
    exact one_le_atomBound k C_atom

private lemma stepIntegral_mul_eq_zero_of_zero' {B : Chart} {w : StepFn B}
    (hw_nn : ∀ r, 0 ≤ w r) (f : StepFn B) (v : CakeValuation)
    (hzero : stepIntegral B w v = 0) :
    stepIntegral B (fun r => w r * f r) v = 0 := by
  unfold stepIntegral at hzero ⊢
  have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin B.segs.length)),
      0 ≤ w r * v.val (B.segs.get r).toSet :=
    fun r _ => mul_nonneg (hw_nn r) (v.val_nonneg _)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
  refine Finset.sum_eq_zero fun r hr => ?_
  calc w r * f r * v.val (B.segs.get r).toSet
      = f r * (w r * v.val (B.segs.get r).toSet) := by ring
    _ = 0 := by rw [hall0 r hr, mul_zero]

/-- Quantitative refinement of `ChartsAndIntervals.separateBankNullBuyers` exposing that the
constructed rate family `P.f` is segment-constant (`P.f = fun l _ => f_const l`). -/
private theorem separateBankNullBuyers_const {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M₀ : Buyer ≃ Title) {τ : ℝ}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hM₀ : G.IsPerfectMatching M₀)
    (hnull_fav : ∀ (i : Buyer) (l : Title),
      stepIntegral B w (v i) = 0 → (i, l) ∈ G.edges → A i l ≤ A i (M₀ i))
    (hpos_short : ∀ (i : Buyer) (l : Title),
      0 < stepIntegral B w (v i) → (i, l) ∈ G.edges →
      A i l - A i (M₀ i) ≤
        (1 / (100 * (Fintype.card Buyer : ℝ) ^ (3 : ℕ))) * stepIntegral B w (v i))
    (hex_null : ∃ i : Buyer, stepIntegral B w (v i) = 0)
    (hex_pos : ∃ i : Buyer, 0 < stepIntegral B w (v i))
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      P.beta = 1 / (40 * (Fintype.card Buyer : ℝ)) ∧
      (∃ f_const : Title → ℝ, P.f = fun l _ => f_const l) ∧
      P.IsProper := by
  let U : Buyer → ℝ := fun i => stepIntegral B w (v i)
  have hU_nn : ∀ i : Buyer, 0 ≤ U i := fun i => stepIntegral_nonneg B hw_nn (v i)
  rcases hex_null with ⟨i_null, hi_null⟩
  rcases hex_pos with ⟨i_pos, hi_pos⟩
  have hi_ne : i_null ≠ i_pos := by
    intro hEq; subst hEq; linarith
  set k := Fintype.card Buyer
  have hk_ge2 : 2 ≤ k := by
    calc 2 = ({i_null, i_pos} : Finset Buyer).card := (Finset.card_pair hi_ne).symm
      _ ≤ (Finset.univ : Finset Buyer).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let PosB := { i : Buyer // 0 < U i }
  let PosT := { l : Title // 0 < U (M₀.symm l) }
  let M₀_pos : PosB ≃ PosT :=
    { toFun := fun i => ⟨M₀ i.1, by simpa using i.2⟩
      invFun := fun l => ⟨M₀.symm l.1, l.2⟩
      left_inv := fun i => Subtype.ext (Equiv.symm_apply_apply M₀ i.1)
      right_inv := fun l => Subtype.ext (Equiv.apply_symm_apply M₀ l.1) }
  let G_pos : BipOpenGraph PosB PosT :=
    ⟨Finset.univ.filter (fun p : PosB × PosT => (p.1.1, p.2.1) ∈ G.edges)⟩
  have hM₀_pos : G_pos.IsPerfectMatching M₀_pos := by
    intro i
    simp only [G_pos, Finset.mem_filter, Finset.mem_univ, true_and, M₀_pos]
    exact hM₀ i.1
  let a_pos : PosB → PosT → ℝ := fun i l => A i.1 l.1 / U i.1
  set t₀ := 1 / (100 * (k : ℝ) ^ (3 : ℕ))
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have hshort_pos : ∀ i : PosB, G_pos.rowShortfall a_pos M₀_pos i ≤ t₀ := by
    intro i
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun l hl => ?_
      have he : (i.1, l.1) ∈ G.edges := by
        have hm := G_pos.mem_neighbors.mp hl
        simpa [G_pos] using hm
      have hle := hpos_short i.1 l.1 i.2 he
      dsimp [a_pos, M₀_pos]
      rw [← sub_div, div_le_iff₀ i.2]
      exact hle
    · exact ht₀_nn
  obtain ⟨M_pos, p_pos, hM_pos, hp_pos_supp, _, hp_pos_sum⟩ :=
    exists_supporting_subsidy_of_shortfall G_pos a_pos M₀_pos hM₀_pos ht₀_nn hshort_pos
  have hcard_pos_le : Fintype.card PosB ≤ k := Fintype.card_subtype_le _
  have hcard_posT_le : Fintype.card PosT ≤ k :=
    (Fintype.card_congr M_pos).symm ▸ hcard_pos_le
  have hp_sum_le_quarter : (∑ l : PosT, p_pos l) ≤ 1 / 4 := by
    have hk_cast : (Fintype.card PosB : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_pos_le
    have hsq : (Fintype.card PosB : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_cast 2
    have h1 : (Fintype.card PosB : ℝ) ^ (2 : ℕ) * t₀ ≤ (k : ℝ) ^ (2 : ℕ) * t₀ :=
      mul_le_mul_of_nonneg_right hsq ht₀_nn
    have h2 : (k : ℝ) ^ (2 : ℕ) * t₀ = 1 / (100 * (k : ℝ)) := by
      dsimp [t₀]
      field_simp [hk_pos.ne']
    have h3 : 1 / (100 * (k : ℝ)) ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    exact (hp_pos_sum.trans h1).trans (h2.symm ▸ h3)
  let M : Buyer ≃ Title :=
    { toFun := fun i => if h : 0 < U i then (M_pos ⟨i, h⟩).1 else M₀ i
      invFun := fun l => if h : 0 < U (M₀.symm l) then (M_pos.symm ⟨l, h⟩).1 else M₀.symm l
      left_inv := fun i => by
        by_cases h : 0 < U i
        · simp only [h, ↓reduceDIte]
          have h2 : 0 < U (M₀.symm (M_pos ⟨i, h⟩).1) := (M_pos ⟨i, h⟩).2
          simp only [h2, ↓reduceDIte]
          exact congrArg Subtype.val (Equiv.symm_apply_apply M_pos ⟨i, h⟩)
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      right_inv := fun l => by
        by_cases h : 0 < U (M₀.symm l)
        · simp only [h, ↓reduceDIte]
          have h2 : 0 < U (M_pos.symm ⟨l, h⟩).1 := (M_pos.symm ⟨l, h⟩).2
          simp only [h2, ↓reduceDIte]
          exact congrArg Subtype.val (Equiv.apply_symm_apply M_pos ⟨l, h⟩)
        · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply] }
  have hM_valid : G.IsPerfectMatching M := by
    intro i
    dsimp [M]
    split_ifs with h
    · have hm := hM_pos ⟨i, h⟩
      simpa [G_pos] using hm
    · exact hM₀ i
  let rateVal : Title → ℝ := fun l =>
    if h : 0 < U (M₀.symm l) then p_pos ⟨l, h⟩ + 1 / (8 * (k : ℝ)) else 0
  let f : Title → StepFn B := fun l _ => rateVal l
  set S := 1 - ∑ l : Title, rateVal l
  have hsum_rateVal :
      (∑ l : Title, rateVal l) =
        (∑ l : PosT, p_pos l) + (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ))) := by
    have hsub_sum :
        (∑ l : Title, rateVal l) =
          ∑ l : PosT, (p_pos l + 1 / (8 * (k : ℝ))) := by
      let posFilter : Finset Title := Finset.univ.filter (fun l : Title => 0 < U (M₀.symm l))
      have h1 : (∑ l : Title, rateVal l) = ∑ l ∈ posFilter, rateVal l := by
        symm
        refine Finset.sum_subset (Finset.subset_univ posFilter) fun l _ hl_not => ?_
        have hnot : ¬ (0 < U (M₀.symm l)) := by simpa [posFilter] using hl_not
        simp [rateVal, hnot]
      have h2 : (∑ l ∈ posFilter, rateVal l) =
          ∑ l : PosT, (p_pos l + 1 / (8 * (k : ℝ))) := by
        have hsub_t := Finset.sum_subtype posFilter
          (p := fun l : Title => 0 < U (M₀.symm l))
          (F := inferInstanceAs (Fintype PosT))
          (fun _ => by simp [posFilter]) rateVal
        refine hsub_t.trans ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp [rateVal]
        simp [l.2]
      exact h1.trans h2
    rw [hsub_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS_ge : 5 / 8 ≤ S := by
    have hposT_cast : (Fintype.card PosT : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_posT_le
    have hterm2 : (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ))) ≤ 1 / 8 := by
      calc (Fintype.card PosT : ℝ) * (1 / (8 * (k : ℝ)))
          ≤ (k : ℝ) * (1 / (8 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hposT_cast (by positivity)
        _ = 1 / 8 := by field_simp [hk_pos.ne']
    dsimp [S]
    linarith [hsum_rateVal, hp_sum_le_quarter, hterm2]
  set β := 1 / (40 * (k : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hβ_le_S : β ≤ S := by
    have hβ_le : β ≤ 1 / 40 := by
      dsimp [β]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    linarith [hS_ge]
  let part : Buyer → Option ℕ := fun i => if 0 < U i then some 0 else none
  have hpart_symm :
      ∀ l : Title, part (M.symm l) = (if 0 < U (M₀.symm l) then some 0 else none) := by
    intro l
    change (if 0 < U (M.symm l) then some 0 else none) = _
    dsimp [M]
    by_cases h1 : 0 < U (M₀.symm l)
    · have h2 : 0 < U (M_pos.symm ⟨l, h1⟩).1 := (M_pos.symm ⟨l, h1⟩).2
      simp [h1, h2]
    · simp [h1]
  have hint_const : ∀ (i : Buyer) (l : Title),
      stepIntegral B (fun r => w r * f l r) (v i) = rateVal l * U i := by
    intro i l
    have hfn : (fun r => w r * f l r) = fun r => rateVal l * w r := by
      ext r; dsimp [f]; ring
    rw [hfn, stepIntegral_smul]
  let plan : WeightedDivisionPlan B w G A v τ :=
    { f := f
      spare := S
      beta := β
      M := M
      part := part
      f_nonneg := fun l _ => by
        dsimp [f, rateVal]
        split_ifs with h
        · have := hp_pos_supp.1 ⟨l, h⟩; positivity
        · exact le_rfl
      const_spare := fun _ => rfl
      beta_pos := hβ_pos
      beta_le_spare := hβ_le_S
      is_matching := hM_valid
      part_none_iff := fun i => by
        dsimp [part, U]
        split_ifs with h
        · simp [h.ne']
        · have h0 : stepIntegral B w (v i) = 0 := le_antisymm (le_of_not_gt h) (hU_nn i)
          simp [h0]
      within_shortfall := by
        intro i l hpos hedge hpart_eq
        have hi : 0 < U i := hpos
        have hl : 0 < U (M₀.symm l) := by
          rw [hpart_symm l] at hpart_eq
          dsimp [part] at hpart_eq
          simp only [hi, ↓reduceIte] at hpart_eq
          by_contra hnot
          simp [hnot] at hpart_eq
        have he_pos : (⟨i, hi⟩, ⟨l, hl⟩) ∈ G_pos.edges := by simp [G_pos, hedge]
        have hsupp_i := hp_pos_supp.2 ⟨i, hi⟩ ⟨l, hl⟩ he_pos
        dsimp [a_pos] at hsupp_i
        have hmul := mul_le_mul_of_nonneg_right hsupp_i hi.le
        rw [add_mul, add_mul, div_mul_cancel₀ _ hi.ne', div_mul_cancel₀ _ hi.ne'] at hmul
        have hMi : M i = (M_pos ⟨i, hi⟩).1 := by simp [M, hi]
        have hMi_pos : 0 < U (M₀.symm (M i)) := by rw [hMi]; exact (M_pos ⟨i, hi⟩).2
        have hr_l : rateVal l = p_pos ⟨l, hl⟩ + 1 / (8 * (k : ℝ)) := by simp [rateVal, hl]
        have hr_Mi : rateVal (M i) = p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ)) := by
          have hsub_eq : (⟨M i, hMi_pos⟩ : PosT) = M_pos ⟨i, hi⟩ := Subtype.ext hMi
          simp [rateVal, hMi_pos, hsub_eq]
        rw [hint_const i l, hint_const i (M i), hr_l, hr_Mi]
        have hMi_A : A i (M i) = A i (M_pos ⟨i, hi⟩).1 := congrArg (A i) hMi
        rw [hMi_A]
        have hle0 :
            (A i l + (p_pos ⟨l, hl⟩ + 1 / (8 * (k : ℝ))) * U i) -
              (A i (M_pos ⟨i, hi⟩).1 + (p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ))) * U i) ≤ 0 := by
          linarith
        exact hle0.trans (by positivity)
      outside_lead := by
        intro i l hpos hedge hpart_ne
        have hi : 0 < U i := hpos
        have hl_not : ¬ (0 < U (M₀.symm l)) := by
          intro hl
          apply hpart_ne
          rw [hpart_symm l]
          dsimp [part]
          simp [hi, hl]
        have hM₀i_pos : 0 < U (M₀.symm (M₀ i)) := by simpa using hi
        have he_former : (⟨i, hi⟩, ⟨M₀ i, hM₀i_pos⟩) ∈ G_pos.edges := by simp [G_pos, hM₀ i]
        have hsupp_former := hp_pos_supp.2 ⟨i, hi⟩ ⟨M₀ i, hM₀i_pos⟩ he_former
        dsimp [a_pos] at hsupp_former
        have hp_former_nn : 0 ≤ p_pos ⟨M₀ i, hM₀i_pos⟩ := hp_pos_supp.1 _
        have hmul := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right hp_former_nn).trans hsupp_former) hi.le
        rw [div_mul_cancel₀ _ hi.ne', add_mul, div_mul_cancel₀ _ hi.ne'] at hmul
        have hMi : M i = (M_pos ⟨i, hi⟩).1 := by simp [M, hi]
        have hMi_pos : 0 < U (M₀.symm (M i)) := by rw [hMi]; exact (M_pos ⟨i, hi⟩).2
        have hr_l : rateVal l = 0 := by simp [rateVal, hl_not]
        have hr_Mi : rateVal (M i) = p_pos (M_pos ⟨i, hi⟩) + 1 / (8 * (k : ℝ)) := by
          have hsub_eq : (⟨M i, hMi_pos⟩ : PosT) = M_pos ⟨i, hi⟩ := Subtype.ext hMi
          simp [rateVal, hMi_pos, hsub_eq]
        rw [hint_const i l, hint_const i (M i), hr_l, zero_mul, add_zero, hr_Mi]
        have hMi_A : A i (M i) = A i (M_pos ⟨i, hi⟩).1 := congrArg (A i) hMi
        rw [hMi_A]
        have hshort_l := hpos_short i l hi hedge
        have hlead_coef : 4 * β ≤ 1 / (8 * (k : ℝ)) - t₀ := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hpow : (k : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := by
            have := pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 3)
            simpa using this
          have ht₀_le : t₀ ≤ 1 / (100 * (k : ℝ)) := by
            dsimp [t₀]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have hdiff_coef : 4 * β ≤ 1 / (8 * (k : ℝ)) - 1 / (100 * (k : ℝ)) := by
            dsimp [β]
            field_simp [hk_pos.ne']
            norm_num
          linarith
        have hlead_U : 4 * β * U i ≤ (1 / (8 * (k : ℝ)) - t₀) * U i :=
          mul_le_mul_of_nonneg_right hlead_coef hi.le
        dsimp [t₀] at hlead_U
        linarith
      null_favorite := by
        intro i l hzero hedge
        have hU0 : U i = 0 := hzero
        have hnot_pos : ¬ (0 < U i) := by rw [hU0]; exact lt_irrefl 0
        have hMi : M i = M₀ i := by simp [M, hnot_pos]
        have hfav := hnull_fav i l hzero hedge
        have hint_l : stepIntegral B (fun r => w r * f l r) (v i) = 0 :=
          stepIntegral_mul_eq_zero_of_zero' hw_nn (f l) (v i) hzero
        have hint_M₀i : stepIntegral B (fun r => w r * f (M₀ i) r) (v i) = 0 :=
          stepIntegral_mul_eq_zero_of_zero' hw_nn (f (M₀ i)) (v i) hzero
        rw [hMi, hint_l, hint_M₀i, add_zero, add_zero]
        exact ⟨hfav, hfav⟩ }
  refine ⟨plan, rfl, ⟨rateVal, rfl⟩, ?_⟩
  refine plan.isProper_of_ne (i₁ := i_pos) (i₂ := i_null) ?_
  change part i_pos ≠ part i_null
  have hU_null0 : U i_null = 0 := hi_null
  have hU_pos_gt : 0 < U i_pos := hi_pos
  have hnot_null : ¬ (0 < U i_null) := by rw [hU_null0]; exact lt_irrefl 0
  simp [part, hU_pos_gt, hnot_null]

/-- Quantitative refinement of `ChartsAndIntervals.lemma_A1_of_mean_range` exposing that every
constructed rate `P.f j` is an affine function `α j + γ j * Q` of the separating statistic `Q`. -/
private theorem lemma_A1_of_mean_range_affine {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (v : Buyer → CakeValuation)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (Q : StepFn B) {r_range τ : ℝ} {i₁ i₂ : Buyer}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hU_pos : ∀ i : Buyer, 0 < stepIntegral B w (v i))
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / stepIntegral B w (v i)) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hQ : ∀ r, 0 ≤ Q r ∧ Q r ≤ 1)
    (hr_pos : 0 < r_range)
    (hrange : r_range ≤
      stepIntegral B (fun r => w r * Q r) (v i₂) / stepIntegral B w (v i₂) -
      stepIntegral B (fun r => w r * Q r) (v i₁) / stepIntegral B w (v i₁))
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      r_range / (1000 * (Fintype.card Buyer : ℝ) * ((Fintype.card Buyer : ℝ) - 1)) ≤ P.beta ∧
      (∃ α γ : Title → ℝ, ∀ (j : Title) (r : Fin B.segs.length), P.f j r = α j + γ j * Q r) ∧
      P.IsProper := by
  let U : Buyer → ℝ := fun i => stepIntegral B w (v i)
  let q : Buyer → ℝ := fun i => stepIntegral B (fun r => w r * Q r) (v i) / U i
  obtain ⟨u_low, u_high, hgap_ge, hg_pos, hsep, hne_low, hne_high⟩ :=
    exists_mean_gap_of_range q hr_pos hrange
  have hq_bounds : ∀ i : Buyer, 0 ≤ q i ∧ q i ≤ 1 := by
    intro i
    have hUi : 0 < U i := hU_pos i
    have hnn : 0 ≤ stepIntegral B (fun r => w r * Q r) (v i) :=
      stepIntegral_nonneg B (fun r => mul_nonneg (hw_nn r) (hQ r).1) (v i)
    have hle : stepIntegral B (fun r => w r * Q r) (v i) ≤ U i :=
      stepIntegral_mono B (fun r => mul_le_of_le_one_right (hw_nn r) (hQ r).2) (v i)
    exact ⟨div_nonneg hnn hUi.le, (div_le_one hUi).mpr hle⟩
  rcases hne_low with ⟨i_lo, hi_lo⟩
  rcases hne_high with ⟨i_hi, hi_hi⟩
  have hu_low_nn : 0 ≤ u_low := (hq_bounds i_lo).1.trans hi_lo
  have hu_high_le1 : u_high ≤ 1 := hi_hi.trans (hq_bounds i_hi).2
  set g := u_high - u_low
  have hg_le1 : g ≤ 1 := by linarith
  set m := (u_low + u_high) / 2
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 := by dsimp [m]; constructor <;> linarith
  have hi_ne : i_lo ≠ i_hi := by
    intro hEq; subst hEq; linarith
  set k := Fintype.card Buyer
  have hk_ge2 : 2 ≤ k := by
    calc 2 = ({i_lo, i_hi} : Finset Buyer).card := (Finset.card_pair hi_ne).symm
      _ ≤ (Finset.univ : Finset Buyer).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set β := g / (1000 * (k : ℝ))
  have hβ_pos : 0 < β := div_pos hg_pos (by positivity)
  have hβ_le : β ≤ 1 / 2000 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    dsimp [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2000)]
    nlinarith
  let I_pos : Finset Buyer := Finset.univ.filter (fun i => u_high ≤ q i)
  let I_neg : Finset Buyer := Finset.univ.filter (fun i => ¬ (u_high ≤ q i))
  have hcard_sum : I_pos.card + I_neg.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Buyer))
      (p := fun i => u_high ≤ q i)
    simpa [I_pos, I_neg, k] using this
  have hcard_sum_cast : (I_pos.card : ℝ) + (I_neg.card : ℝ) = (k : ℝ) := by
    exact_mod_cast hcard_sum
  have hi_hi_mem : i_hi ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_hi⟩
  have hi_lo_not_mem : i_lo ∉ I_pos := by
    simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  let base : Title → ℝ := fun j => p j + (1 - 2 * β - ∑ l : Title, p l) / (k : ℝ)
  let f : Title → StepFn B := fun j r =>
    if M.symm j ∈ I_pos then
      base j + (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
    else
      base j - (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
  let part : Buyer → Option ℕ := fun i => if i ∈ I_pos then some 1 else some 0
  have hf_nn : ∀ (j : Title) (r : Fin B.segs.length), 0 ≤ f j r := by
    intro j r
    have hpj : 0 ≤ p j := hp_supp.1 j
    have hrem : 1 / 2 ≤ 1 - 2 * β - ∑ l : Title, p l := by linarith
    have hbase_ge : 1 / (2 * (k : ℝ)) ≤ base j := by
      dsimp [base]
      have hdiv : (1 / 2 : ℝ) / (k : ℝ) ≤ (1 - 2 * β - ∑ l : Title, p l) / (k : ℝ) :=
        div_le_div_of_nonneg_right hrem hk_pos.le
      have hrewrite : (1 / 2 : ℝ) / (k : ℝ) = 1 / (2 * (k : ℝ)) := by ring
      linarith
    have hQm : |Q r - m| ≤ 1 := abs_le.mpr ⟨by linarith [(hQ r).1, hm_bounds.2],
      by linarith [(hQ r).2, hm_bounds.1]⟩
    have hpos_le : (I_pos.card : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) I_neg.card]
    have hneg_le : (I_neg.card : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) I_pos.card]
    have hden_pos : (0 : ℝ) < 8 * (k : ℝ) ^ (2 : ℕ) := by positivity
    have hbound1 : |(I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))| ≤ 1 / (8 * (k : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos]
      have hmul : (I_neg.card : ℝ) * |Q r - m| ≤ (k : ℝ) * 1 :=
        mul_le_mul hneg_le hQm (abs_nonneg _) hk_pos.le
      calc (I_neg.card : ℝ) * |Q r - m| / (8 * (k : ℝ) ^ (2 : ℕ))
          ≤ ((k : ℝ) * 1) / (8 * (k : ℝ) ^ (2 : ℕ)) :=
            div_le_div_of_nonneg_right hmul hden_pos.le
        _ = 1 / (8 * (k : ℝ)) := by field_simp [hk_pos.ne']
    have hbound2 : |(I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))| ≤ 1 / (8 * (k : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden_pos]
      have hmul : (I_pos.card : ℝ) * |Q r - m| ≤ (k : ℝ) * 1 :=
        mul_le_mul hpos_le hQm (abs_nonneg _) hk_pos.le
      calc (I_pos.card : ℝ) * |Q r - m| / (8 * (k : ℝ) ^ (2 : ℕ))
          ≤ ((k : ℝ) * 1) / (8 * (k : ℝ) ^ (2 : ℕ)) :=
            div_le_div_of_nonneg_right hmul hden_pos.le
        _ = 1 / (8 * (k : ℝ)) := by field_simp [hk_pos.ne']
    have h1_ge : 1 / (8 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [f]
    split_ifs
    · have := (abs_le.mp hbound1).1; linarith
    · have := (abs_le.mp hbound2).2; linarith
  have hspare : ∀ r : Fin B.segs.length, 1 - ∑ j : Title, f j r = 2 * β := by
    intro r
    have hsum_M : (∑ j : Title, f j r) = ∑ i : Buyer, f (M i) r :=
      (Equiv.sum_comp M (fun j => f j r)).symm
    rw [hsum_M]
    have hsum_base : (∑ i : Buyer, base (M i)) = 1 - 2 * β := by
      dsimp [base]
      rw [Finset.sum_add_distrib, Equiv.sum_comp M p, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hk_eq : (Fintype.card Buyer : ℝ) = (k : ℝ) := rfl
      rw [hk_eq, mul_div_cancel₀ _ hk_pos.ne']
      ring
    have hsum_pert :
        (∑ i : Buyer,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Buyer => i ∈ I_pos)]
      have hf1 : Finset.univ.filter (fun i : Buyer => i ∈ I_pos) = I_pos := by ext i; simp
      have hf2 : Finset.univ.filter (fun i : Buyer => ¬ (i ∈ I_pos)) = I_neg := by
        ext i; simp [I_pos, I_neg]
      rw [hf1, hf2]
      have hs1 : (∑ i ∈ I_pos,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) =
          (I_pos.card : ℝ) * ((I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) := by
        calc _ = ∑ _i ∈ I_pos, ((I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) :=
            Finset.sum_congr rfl fun i hi => by simp [hi]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hs2 : (∑ i ∈ I_neg,
          (if i ∈ I_pos then
            (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
           else
            -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) =
          (I_neg.card : ℝ) * (-((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))) := by
        have hnot_mem : ∀ i ∈ I_neg, ¬ (i ∈ I_pos) := by
          intro i hi
          simp only [I_pos, I_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        calc _ = ∑ _i ∈ I_neg, (-((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))) :=
            Finset.sum_congr rfl fun i hi => by simp [hnot_mem i hi]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hs1, hs2]
      ring
    have hsplit :
        (∑ i : Buyer, f (M i) r) =
          (∑ i : Buyer, base (M i)) +
          (∑ i : Buyer,
            (if i ∈ I_pos then
              (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))
             else
              -((I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> ring
    linarith
  have hsupp_unnorm : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
      A i l + p l * U i ≤ A i (M i) + p (M i) * U i := by
    intro i l hedge
    have hUi : 0 < U i := hU_pos i
    have hdiv := hp_supp.2 i l hedge
    have hmul := mul_le_mul_of_nonneg_right hdiv hUi.le
    rwa [add_mul, add_mul, div_mul_cancel₀ _ hUi.ne', div_mul_cancel₀ _ hUi.ne'] at hmul
  have hint_Qm : ∀ i : Buyer,
      stepIntegral B (fun r => w r * (Q r - m)) (v i) = (q i - m) * U i := by
    intro i
    have hUi : 0 < U i := hU_pos i
    have hsub_fn : (fun r => w r * (Q r - m)) =
        (fun r => w r * Q r) - (fun r => m * w r) := by
      ext r; simp only [Pi.sub_apply]; ring
    rw [hsub_fn, stepIntegral_sub, stepIntegral_smul]
    have hqi : stepIntegral B (fun r => w r * Q r) (v i) = q i * U i := by
      dsimp [q]; exact (div_mul_cancel₀ _ hUi.ne').symm
    rw [hqi]; ring
  let plan : WeightedDivisionPlan B w G A v τ :=
    { f := f
      spare := 2 * β
      beta := β
      M := M
      part := part
      f_nonneg := hf_nn
      const_spare := hspare
      beta_pos := hβ_pos
      beta_le_spare := by linarith
      is_matching := hM
      part_none_iff := fun i => by
        have hUi : stepIntegral B w (v i) ≠ 0 := (hU_pos i).ne'
        dsimp [part]; split_ifs <;> simp [hUi]
      within_shortfall := by
        intro i l hpos hedge hpart_eq
        have hmem_iff : (M.symm l ∈ I_pos) ↔ (i ∈ I_pos) := by
          dsimp [part] at hpart_eq
          by_cases h1 : M.symm l ∈ I_pos <;> by_cases h2 : i ∈ I_pos <;>
            simp [h1, h2] at hpart_eq ⊢
        have hdiff_fn :
            (fun r => w r * f l r) - (fun r => w r * f (M i) r) =
              fun r => (p l - p (M i)) * w r := by
          ext r
          dsimp [f, base]
          simp only [Equiv.symm_apply_apply]
          by_cases hi : i ∈ I_pos
          · have hl : M.symm l ∈ I_pos := hmem_iff.mpr hi
            simp only [hi, hl, ↓reduceIte]; ring
          · have hl : M.symm l ∉ I_pos := fun h => hi (hmem_iff.mp h)
            simp only [hi, hl, ↓reduceIte]; ring
        have hint_diff :
            stepIntegral B (fun r => w r * f l r) (v i) -
              stepIntegral B (fun r => w r * f (M i) r) (v i) =
              (p l - p (M i)) * U i := by
          rw [← stepIntegral_sub, hdiff_fn, stepIntegral_smul]
        have hle0 :
            (A i l + stepIntegral B (fun r => w r * f l r) (v i)) -
              (A i (M i) + stepIntegral B (fun r => w r * f (M i) r) (v i)) ≤ 0 := by
          have hs := hsupp_unnorm i l hedge
          linarith
        exact hle0.trans (by positivity)
      outside_lead := by
        intro i l hpos hedge hpart_ne
        have hUi : 0 < U i := hpos
        have hs := hsupp_unnorm i l hedge
        by_cases hi : i ∈ I_pos
        · have hl : M.symm l ∉ I_pos := by
            intro h; apply hpart_ne; dsimp [part]; simp [hi, h]
          have hdiff_fn :
              (fun r => w r * f (M i) r) - (fun r => w r * f l r) =
                (fun r => (p (M i) - p l) * w r) +
                (fun r => (1 / (8 * (k : ℝ))) * (w r * (Q r - m))) := by
            ext r
            dsimp [f, base]
            simp only [Equiv.symm_apply_apply, hi, hl, ↓reduceIte]
            have hsum_c : (I_neg.card : ℝ) + (I_pos.card : ℝ) = (k : ℝ) := by
              linarith [hcard_sum_cast]
            calc w r * (p (M i) + (1 - 2 * β - ∑ l', p l') / (k : ℝ) +
                  (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) -
                w r * (p l + (1 - 2 * β - ∑ l', p l') / (k : ℝ) -
                  (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))
                = (p (M i) - p l) * w r +
                    (((I_neg.card : ℝ) + (I_pos.card : ℝ)) / (8 * (k : ℝ) ^ (2 : ℕ))) *
                      (w r * (Q r - m)) := by ring
              _ = (p (M i) - p l) * w r +
                    (1 / (8 * (k : ℝ))) * (w r * (Q r - m)) := by
                  rw [hsum_c]; congr 2; field_simp [hk_pos.ne']
          have hint_diff :
              stepIntegral B (fun r => w r * f (M i) r) (v i) -
                stepIntegral B (fun r => w r * f l r) (v i) =
                (p (M i) - p l) * U i + ((q i - m) / (8 * (k : ℝ))) * U i := by
            rw [← stepIntegral_sub, hdiff_fn, stepIntegral_add, stepIntegral_smul,
              stepIntegral_smul, hint_Qm i]
            ring
          have hqi_hi : u_high ≤ q i := (Finset.mem_filter.mp hi).2
          have hqm_ge : g / 2 ≤ q i - m := by dsimp [g, m]; linarith
          have hgain_ge : 4 * β ≤ (q i - m) / (8 * (k : ℝ)) := by
            have h1 : (g / 2) / (8 * (k : ℝ)) ≤ (q i - m) / (8 * (k : ℝ)) :=
              div_le_div_of_nonneg_right hqm_ge (by positivity)
            have h2 : 4 * β ≤ (g / 2) / (8 * (k : ℝ)) := by
              dsimp [β]
              rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact h2.trans h1
          have hgain_U : 4 * β * U i ≤ ((q i - m) / (8 * (k : ℝ))) * U i :=
            mul_le_mul_of_nonneg_right hgain_ge hUi.le
          linarith
        · have hl : M.symm l ∈ I_pos := by
            by_contra hnot; apply hpart_ne; dsimp [part]; simp [hi, hnot]
          have hdiff_fn :
              (fun r => w r * f (M i) r) - (fun r => w r * f l r) =
                (fun r => (p (M i) - p l) * w r) -
                (fun r => (1 / (8 * (k : ℝ))) * (w r * (Q r - m))) := by
            ext r
            dsimp [f, base]
            simp only [Equiv.symm_apply_apply, hi, hl, ↓reduceIte]
            have hsum_c : (I_pos.card : ℝ) + (I_neg.card : ℝ) = (k : ℝ) := hcard_sum_cast
            calc w r * (p (M i) + (1 - 2 * β - ∑ l', p l') / (k : ℝ) -
                  (I_pos.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ))) -
                w r * (p l + (1 - 2 * β - ∑ l', p l') / (k : ℝ) +
                  (I_neg.card : ℝ) * (Q r - m) / (8 * (k : ℝ) ^ (2 : ℕ)))
                = (p (M i) - p l) * w r -
                    (((I_pos.card : ℝ) + (I_neg.card : ℝ)) / (8 * (k : ℝ) ^ (2 : ℕ))) *
                      (w r * (Q r - m)) := by ring
              _ = (p (M i) - p l) * w r -
                    (1 / (8 * (k : ℝ))) * (w r * (Q r - m)) := by
                  rw [hsum_c]; congr 2; field_simp [hk_pos.ne']
          have hint_diff :
              stepIntegral B (fun r => w r * f (M i) r) (v i) -
                stepIntegral B (fun r => w r * f l r) (v i) =
                (p (M i) - p l) * U i + ((m - q i) / (8 * (k : ℝ))) * U i := by
            rw [← stepIntegral_sub, hdiff_fn, stepIntegral_sub, stepIntegral_smul,
              stepIntegral_smul, hint_Qm i]
            ring
          have hqi_lo : q i ≤ u_low := by
            rcases hsep i with hle | hge
            · exact hle
            · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
          have hmq_ge : g / 2 ≤ m - q i := by dsimp [g, m]; linarith
          have hgain_ge : 4 * β ≤ (m - q i) / (8 * (k : ℝ)) := by
            have h1 : (g / 2) / (8 * (k : ℝ)) ≤ (m - q i) / (8 * (k : ℝ)) :=
              div_le_div_of_nonneg_right hmq_ge (by positivity)
            have h2 : 4 * β ≤ (g / 2) / (8 * (k : ℝ)) := by
              dsimp [β]
              rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact h2.trans h1
          have hgain_U : 4 * β * U i ≤ ((m - q i) / (8 * (k : ℝ))) * U i :=
            mul_le_mul_of_nonneg_right hgain_ge hUi.le
          linarith
      null_favorite := fun i _ hzero _ => False.elim ((hU_pos i).ne' hzero) }
  let γ : Title → ℝ := fun j =>
    if M.symm j ∈ I_pos then
      (I_neg.card : ℝ) / (8 * (k : ℝ) ^ (2 : ℕ))
    else
      -((I_pos.card : ℝ) / (8 * (k : ℝ) ^ (2 : ℕ)))
  let α : Title → ℝ := fun j => base j - m * γ j
  refine ⟨plan, ?_, ⟨α, γ, fun j r => ?_⟩, ?_⟩
  · have hden_nn : (0 : ℝ) ≤ 1000 * (Fintype.card Buyer : ℝ) := by positivity
    calc r_range / (1000 * (Fintype.card Buyer : ℝ) * ((Fintype.card Buyer : ℝ) - 1))
        = (r_range / ((Fintype.card Buyer : ℝ) - 1)) / (1000 * (Fintype.card Buyer : ℝ)) := by
          rw [div_div, mul_comm ((Fintype.card Buyer : ℝ) - 1)]
      _ ≤ (u_high - u_low) / (1000 * (Fintype.card Buyer : ℝ)) :=
          div_le_div_of_nonneg_right hgap_ge hden_nn
  · change f j r = α j + γ j * Q r
    dsimp [f, α, γ]
    split_ifs <;> ring
  · refine plan.isProper_of_ne (i₁ := i_hi) (i₂ := i_lo) ?_
    change part i_hi ≠ part i_lo
    simp [part, hi_hi_mem, hi_lo_not_mem]

/-- **Mixed Bank-Null Quantitative Plan Existence** (Appendix A.2, `separateBankNullBuyers`):
when some active buyers value `B` at `0` and some value `B` positively, freezing bank-null buyers at
`M₀` and rematching positive buyers produces a proper `FractionalDivisionPlan` with constant title
rates (`numLogicalAtoms = 1`), `0` exceptional colors, and `β = 1 / (40 k) ≥ (1000 k)^{-b_0}` for
every `1 ≤ b_0`. -/
theorem exists_fractionalPlan_of_mixed_null {k b_0 C_ref C_atom : ℕ}
    (hk : 1 ≤ k) (hb₀ : 1 ≤ b_0)
    {B : Chart} (hB : B.Valid)
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v : Fin k → CakeValuation} {M₀ : Fin k ≃ Fin k}
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * (v a).val B.toSet)
    (hex_null : ∃ a : Fin k, (v a).val B.toSet = 0)
    (hex_pos : ∃ a : Fin k, 0 < (v a).val B.toSet) :
    ∃ P : FractionalDivisionPlan B G scores v,
      P.IsProper ∧
        (RawDivisionPlan.ofFractional P).HasQuantBounds b_0 C_ref C_atom (fun _ _ => 0) := by
  have h1 : ∀ a : Fin k, stepIntegral B 1 (v a) = (v a).val B.toSet :=
    fun a => stepIntegral_one hB (v a)
  have hk_card : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨P, hbeta_eq, hconst, hprop⟩ :=
    separateBankNullBuyers_const B 1 G scores v M₀
      (τ := tauParam (Fintype.card (Fin k)))
      (fun _ => zero_le_one)
      hM₀
      (fun a b hzero hedge => by
        rw [h1 a] at hzero
        have hle := (G.sub_le_rowShortfall scores M₀ hedge).trans (hshort a)
        rw [hzero, mul_zero] at hle
        linarith)
      (fun a b hpos hedge => by
        rw [h1 a] at hpos ⊢
        rw [hk_card]
        have hle := (G.sub_le_rowShortfall scores M₀ hedge).trans (hshort a)
        exact hle.trans (mul_le_mul_of_nonneg_right (tauParam_le_null_sep_tol hk) hpos.le))
      (by rcases hex_null with ⟨a, ha⟩; exact ⟨a, (h1 a).trans ha⟩)
      (by rcases hex_pos with ⟨a, ha⟩; exact ⟨a, (h1 a).symm ▸ ha⟩)
      (tauParam_nonneg _)
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
  have hbeta_ge : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ P.beta := by
    rw [hbeta_eq, hk_card]
    calc (1000 * (k : ℝ)) ^ (-(b_0 : ℤ))
        ≤ (1000 * (k : ℝ)) ^ (-(1 : ℤ)) := zpow_neg_le_zpow_neg hN1 hb₀
      _ = 1 / (1000 * (k : ℝ)) := by rw [zpow_neg, zpow_one, one_div]
      _ ≤ 1 / (40 * (k : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨P, hprop, hasQuantBounds_of_const_f hbeta_ge hconst⟩

/-- **Weighted Non-Elementary Graph Plan Existence** (Appendix A.1, `component_fractional_division`):
on any positive weighted bank `(B, w)` (`∀ a, 0 < ∫_B w dv_a`) with `2 ≤ k` and `¬ G.IsElementary`,
decomposing into strongly connected components of the contraction digraph yields a proper
`WeightedDivisionPlan` with segment-constant title rates and `β = (1000 k)^{-5}` for every
tolerance `τ ≥ 0`. -/
theorem exists_weightedPlan_of_not_isElementary {k : ℕ} (hk : 2 ≤ k)
    (B : Chart) (w : StepFn B)
    (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ)
    (v : Fin k → CakeValuation) (M₀ : Fin k ≃ Fin k) (τ : ℝ)
    (_hw_nn : ∀ r, 0 ≤ w r)
    (hU_pos : ∀ a : Fin k, 0 < stepIntegral B w (v a))
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall A M₀ a ≤ tauParam k * stepIntegral B w (v a))
    (hnot_elem : ¬ G.IsElementary)
    (hτ : 0 ≤ τ) :
    ∃ P : WeightedDivisionPlan B w G A v τ,
      P.beta = (1000 * (k : ℝ)) ^ (-5 : ℤ) ∧
      (∃ f_const : Fin k → ℝ, P.f = fun b _ => f_const b) ∧
      P.IsProper := by
  let U : Fin k → ℝ := fun a => stepIntegral B w (v a)
  let a_norm : Fin k → Fin k → ℝ := fun a b => A a b / U a
  have hk_card : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hN_pos : (0 : ℝ) < 1000 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have htau_eq : tauParam k = (1000 * (Fintype.card (Fin k) : ℝ)) ^ (-12 : ℤ) := by
    rw [hk_card]
    unfold tauParam
    rw [zpow_neg]
    rfl
  have htol_norm : ∀ a : Fin k,
      G.rowShortfall a_norm M₀ a ≤ (1000 * (Fintype.card (Fin k) : ℝ)) ^ (-12 : ℤ) := by
    intro a
    rw [← htau_eq]
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun b hb => ?_
      have hedge : (a, b) ∈ G.edges := G.mem_neighbors.mp hb
      have hUa : 0 < U a := hU_pos a
      dsimp [a_norm]
      rw [← sub_div, div_le_iff₀ hUa]
      exact (G.sub_le_rowShortfall A M₀ hedge).trans (hshort a)
    · exact tauParam_nonneg k
  obtain ⟨M, numComp, comp, _, f_const, hM_mem, _, htwo, _, hsurj, _, _, _, _,
      hf_nn, _, hbeta_le, h4beta, hinternal, hexternal⟩ :=
    G.component_fractional_division a_norm (by rw [hk_card]; exact hk)
      (G.mem_perfectMatchings.mpr hM₀) htol_norm hnot_elem
  rw [hk_card] at hbeta_le h4beta hexternal
  set β : ℝ := (1000 * (k : ℝ)) ^ (-5 : ℤ)
  have hβ_pos : 0 < β := zpow_pos hN_pos (-5)
  have hint_const : ∀ (a b : Fin k),
      stepIntegral B (fun r => w r * f_const b) (v a) = f_const b * U a := by
    intro a b
    have hfn : (fun r => w r * f_const b) = fun r => f_const b * w r := by
      ext r; ring
    rw [hfn, stepIntegral_smul]
  let P : WeightedDivisionPlan B w G A v τ :=
    { f := fun b _ => f_const b
      spare := 1 - ∑ b : Fin k, f_const b
      beta := β
      M := M
      part := fun a => some (comp (M a)).1
      f_nonneg := fun b _ => hf_nn b
      const_spare := fun _ => rfl
      beta_pos := hβ_pos
      beta_le_spare := hbeta_le
      is_matching := G.mem_perfectMatchings.mp hM_mem
      part_none_iff := fun a => by
        simp [(hU_pos a).ne']
      within_shortfall := fun a b _ hedge hpart => by
        have hcomp_eq : comp (M a) = comp b := by
          have hinj : (comp (M (M.symm b))).1 = (comp (M a)).1 := Option.some.inj hpart
          rw [M.apply_symm_apply] at hinj
          exact (Fin.ext hinj).symm
        have hin := hinternal a b hcomp_eq hedge
        have hUa : 0 < U a := hU_pos a
        have hmul := mul_le_mul_of_nonneg_right hin hUa.le
        dsimp [a_norm] at hmul
        rw [add_mul, add_mul, div_mul_cancel₀ _ hUa.ne', div_mul_cancel₀ _ hUa.ne'] at hmul
        rw [hint_const a b, hint_const a (M a)]
        have hle0 : (A a b + f_const b * U a) - (A a (M a) + f_const (M a) * U a) ≤ 0 := by
          linarith
        exact hle0.trans (mul_nonneg (mul_nonneg hτ hβ_pos.le) hUa.le)
      outside_lead := fun a b _ hedge hpart => by
        have hcomp_ne : comp (M a) ≠ comp b := by
          intro hEq
          apply hpart
          rw [M.apply_symm_apply, hEq]
        have hex := hexternal a b hcomp_ne hedge
        have hUa : 0 < U a := hU_pos a
        have h4 : a_norm a b + f_const b + 4 * β ≤ a_norm a (M a) + f_const (M a) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right h4 hUa.le
        dsimp [a_norm] at hmul
        rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hUa.ne', div_mul_cancel₀ _ hUa.ne'] at hmul
        rw [hint_const a (M a), hint_const a b]
        linarith
      null_favorite := fun a _ hzero _ => False.elim ((hU_pos a).ne' hzero) }
  refine ⟨P, rfl, ⟨f_const, rfl⟩, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨b₁, hb₁⟩ := hsurj ⟨1, by omega⟩
  refine P.isProper_of_ne (i₁ := M.symm b₀) (i₂ := M.symm b₁) ?_
  change some (comp (M (M.symm b₀))).1 ≠ some (comp (M (M.symm b₁))).1
  rw [M.apply_symm_apply, M.apply_symm_apply, hb₀, hb₁]
  simp

/-- **Unweighted Non-Elementary Graph Quantitative Plan Existence**: direct specialization to
`w = 1` with `β = (1000 k)^{-5} ≥ (1000 k)^{-b_0}` for every `5 ≤ b_0`, `0` exceptional colors, and
`numLogicalAtoms = 1`. -/
theorem exists_fractionalPlan_of_not_isElementary {k b_0 C_ref C_atom : ℕ}
    (hk : 2 ≤ k) (hb₀ : 5 ≤ b_0)
    {B : Chart} (hB : B.Valid)
    {G : BipOpenGraph (Fin k) (Fin k)} {scores : Fin k → Fin k → ℝ}
    {v : Fin k → CakeValuation} {M₀ : Fin k ≃ Fin k}
    (hpos : ∀ a : Fin k, 0 < (v a).val B.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * (v a).val B.toSet)
    (hnot_elem : ¬ G.IsElementary) :
    ∃ P : FractionalDivisionPlan B G scores v,
      P.IsProper ∧
        (RawDivisionPlan.ofFractional P).HasQuantBounds b_0 C_ref C_atom (fun _ _ => 0) := by
  have h1 : ∀ a : Fin k, stepIntegral B 1 (v a) = (v a).val B.toSet :=
    fun a => stepIntegral_one hB (v a)
  obtain ⟨P, hbeta_eq, hconst, hprop⟩ :=
    exists_weightedPlan_of_not_isElementary hk B 1 G scores v M₀
      (tauParam (Fintype.card (Fin k)))
      (fun _ => zero_le_one)
      (fun a => (h1 a).symm ▸ hpos a)
      hM₀
      (fun a => (h1 a).symm ▸ hshort a)
      hnot_elem
      (tauParam_nonneg _)
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hbeta_ge : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ P.beta := by
    rw [hbeta_eq]
    exact zpow_neg_le_zpow_neg hN1 hb₀
  exact ⟨P, hprop, hasQuantBounds_of_const_f hbeta_ge hconst⟩

/-- Evidence payload of a Proposition 3.2.1(3) unspent-account division on chart `B`. -/
inductive TrialDivisionEvidence (k : ℕ) (B : Chart)
  | graph
  | null
  | measured (Q : StepFn B) (r_range : ℝ) (i₁ i₂ : Fin k)

/-- Quantitative and semantic validity of `TrialDivisionEvidence` on `(B, refund, G_div, v)` with
residual density `w = 1 - ∑ b, refund b` (Proposition 3.2.1(3), lines 502–507). -/
def TrialDivisionEvidence.Valid (c_gap C_atom : ℕ) {k : ℕ} {B : Chart}
    (refund : Fin k → StepFn B) (G_div : BipOpenGraph (Fin k) (Fin k))
    (v : Fin k → CakeValuation) : TrialDivisionEvidence k B → Prop
  | .graph =>
      let w : StepFn B := fun r => 1 - ∑ b : Fin k, refund b r
      (∀ a : Fin k, 0 < stepIntegral B w (v a)) ∧
      ¬ G_div.IsElementary ∧
      numLogicalAtoms B refund ≤ (1000 * (k + 2)) ^ C_atom
  | .null =>
      let w : StepFn B := fun r => 1 - ∑ b : Fin k, refund b r
      (∃ a : Fin k, stepIntegral B w (v a) = 0) ∧
      (∃ a : Fin k, 0 < stepIntegral B w (v a)) ∧
      numLogicalAtoms B refund ≤ (1000 * (k + 2)) ^ C_atom
  | .measured Q r_range i₁ i₂ =>
      let w : StepFn B := fun r => 1 - ∑ b : Fin k, refund b r
      (∀ a : Fin k, 0 < stepIntegral B w (v a)) ∧
      (∀ r : Fin B.segs.length, 0 ≤ Q r ∧ Q r ≤ 1) ∧
      (1000 * (k : ℝ)) ^ (-(c_gap : ℤ)) ≤ r_range ∧
      r_range ≤
        |stepIntegral B (fun r => w r * Q r) (v i₁) / stepIntegral B w (v i₁) -
          stepIntegral B (fun r => w r * Q r) (v i₂) / stepIntegral B w (v i₂)| ∧
      numLogicalAtoms B (consStepFn Q refund) ≤ (1000 * (k + 2)) ^ C_atom

/-- **Appendix A.2 Quantitative Unspent-Account Division Compiler** (`separateBankNullBuyers`,
`component_fractional_division`, Lemma A.1, and `translateRefundPlan`):
every Proposition 3.2.1(3) unspent-account division (graph, null, or measured) translates into a
proper physical `FractionalDivisionPlan` on `B` satisfying all three Appendix B quantitative
invariants `(b_0, C_ref, C_atom)` whenever `c_r + c_gap + 5 ≤ b_0` (in particular for
`b_0 = 2 * c_r + 2 * c_gap + 20`). -/
theorem exists_fractionalPlan_of_unspent_division
    {k c_r c_gap C_ref C_atom b_0 : ℕ}
    (hk : 2 ≤ k) (hb₀ : c_r + c_gap + 5 ≤ b_0)
    {B : Chart} (hB : B.Valid)
    {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ}
    {v : Fin k → CakeValuation}
    {M_acct : Fin k ≃ Fin k}
    {refund : Fin k → StepFn B} {w_star : ℝ}
    (ev : TrialDivisionEvidence k B)
    (hrefund_nn : ∀ b r, 0 ≤ refund b r)
    (hw_star_ge : (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ w_star)
    (hw_ge : ∀ r, w_star ≤ 1 - ∑ b : Fin k, refund b r)
    (hrefund_card :
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund b r ≠ 0)).card ≤ 2 * H_levels k + C_ref)
    (hM_acct : G_div.IsPerfectMatching M_acct)
    (hshort_eff : ∀ a : Fin k,
      G_div.rowShortfall (fun a' b' => preScores a' b' + stepIntegral B (refund b') (v a'))
        M_acct a ≤
        tauParam k * stepIntegral B (fun r => 1 - ∑ b : Fin k, refund b r) (v a))
    (hev : ev.Valid c_gap C_atom refund G_div v) :
    ∃ P : FractionalDivisionPlan B G_div preScores v,
      P.IsProper ∧ (RawDivisionPlan.ofFractional P).HasQuantBounds b_0 C_ref C_atom refund := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  set N : ℝ := 1000 * (k : ℝ)
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hw_star_pos : 0 < w_star := lt_of_lt_of_le (zpow_pos hN_pos _) hw_star_ge
  let w : StepFn B := fun r => 1 - ∑ b : Fin k, refund b r
  let A_eff : Fin k → Fin k → ℝ :=
    fun a b => preScores a b + stepIntegral B (refund b) (v a)
  have hw_nn : ∀ r, 0 ≤ w r := fun r => hw_star_pos.le.trans (hw_ge r)
  have hk1 : 1 ≤ k := by omega
  have hk_card : Fintype.card (Fin k) = k := Fintype.card_fin k
  set τ_eff : ℝ := tauParam (Fintype.card (Fin k)) * w_star
  have hτ_eff_nn : 0 ≤ τ_eff := mul_nonneg (tauParam_nonneg _) hw_star_pos.le
  have hatom_zero_lift :
      numLogicalAtoms B refund ≤ (1000 * (k + 2)) ^ C_atom →
        numLogicalAtoms B (consStepFn (0 : StepFn B) refund) ≤ (1000 * (k + 2)) ^ C_atom := by
    intro hatom
    refine le_trans (numLogicalAtoms_le_of_agree B refund (consStepFn (0 : StepFn B) refund) ?_) hatom
    intro r₁ r₂ h c
    refine Fin.cases ?_ ?_ c
    · rfl
    · intro b
      exact h b
  -- Construct an effective `WeightedDivisionPlan B w G_div A_eff v τ_eff` with unified affine shape
  have hex_eff :
      ∃ (P_eff : WeightedDivisionPlan B w G_div A_eff v τ_eff)
        (Q₀ : StepFn B) (α γ : Fin k → ℝ),
        N ^ (-((c_gap + 5 : ℕ) : ℤ)) ≤ P_eff.beta ∧
        (∀ (b : Fin k) (r : Fin B.segs.length), P_eff.f b r = α b + γ b * Q₀ r) ∧
        numLogicalAtoms B (consStepFn Q₀ refund) ≤ (1000 * (k + 2)) ^ C_atom ∧
        P_eff.IsProper := by
    cases ev with
    | graph =>
        rcases hev with ⟨hU_pos, hnot_elem, hatom⟩
        obtain ⟨P_eff, hbeta_eq, ⟨f_const, hf_eq⟩, hprop⟩ :=
          exists_weightedPlan_of_not_isElementary hk B w G_div A_eff v M_acct τ_eff
            hw_nn hU_pos hM_acct hshort_eff hnot_elem hτ_eff_nn
        refine ⟨P_eff, 0, f_const, fun _ => 0, ?_, ?_, hatom_zero_lift hatom, hprop⟩
        · rw [hbeta_eq]
          exact zpow_neg_le_zpow_neg hN1 (by omega : 5 ≤ c_gap + 5)
        · intro b r
          rw [hf_eq]
          simp
    | null =>
        rcases hev with ⟨hex_null, hex_pos, hatom⟩
        obtain ⟨P_eff, hbeta_eq, ⟨f_const, hf_eq⟩, hprop⟩ :=
          separateBankNullBuyers_const B w G_div A_eff v M_acct hw_nn hM_acct
            (fun a b hzero hedge => by
              have hle := (G_div.sub_le_rowShortfall A_eff M_acct hedge).trans (hshort_eff a)
              change _ ≤ tauParam k * stepIntegral B w (v a) at hle
              rw [hzero, mul_zero] at hle
              linarith)
            (fun a b hpos hedge => by
              rw [hk_card]
              have hle := (G_div.sub_le_rowShortfall A_eff M_acct hedge).trans (hshort_eff a)
              exact hle.trans (mul_le_mul_of_nonneg_right (tauParam_le_null_sep_tol hk1) hpos.le))
            hex_null hex_pos hτ_eff_nn
        refine ⟨P_eff, 0, f_const, fun _ => 0, ?_, ?_, hatom_zero_lift hatom, hprop⟩
        · rw [hbeta_eq, hk_card]
          calc N ^ (-((c_gap + 5 : ℕ) : ℤ))
              ≤ N ^ (-(1 : ℤ)) := zpow_neg_le_zpow_neg hN1 (by omega : 1 ≤ c_gap + 5)
            _ = 1 / N := by rw [zpow_neg, zpow_one, one_div]
            _ ≤ 1 / (40 * (k : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) (by dsimp [N]; linarith)
        · intro b r
          rw [hf_eq]
          simp
    | measured Q r_range i₁ i₂ =>
        rcases hev with ⟨hU_pos, hQ_bds, hr_ge, hrange_abs, hatom⟩
        have hr_pos : 0 < r_range := lt_of_lt_of_le (zpow_pos hN_pos _) hr_ge
        let a_norm : Fin k → Fin k → ℝ := fun a b => A_eff a b / stepIntegral B w (v a)
        have hshort_norm : ∀ a : Fin k, G_div.rowShortfall a_norm M_acct a ≤ tauParam k := by
          intro a
          unfold BipOpenGraph.rowShortfall
          split_ifs with hne
          · refine Finset.sup'_le hne _ fun b hb => ?_
            have hedge : (a, b) ∈ G_div.edges := G_div.mem_neighbors.mp hb
            have hUa : 0 < stepIntegral B w (v a) := hU_pos a
            dsimp [a_norm]
            rw [← sub_div, div_le_iff₀ hUa]
            exact (G_div.sub_le_rowShortfall A_eff M_acct hedge).trans (hshort_eff a)
          · exact tauParam_nonneg k
        obtain ⟨M_opt, p, hM_opt, hp_supp, _, hp_sum⟩ :=
          exists_supporting_subsidy_of_shortfall G_div a_norm M_acct hM_acct
            (tauParam_nonneg k) hshort_norm
        rw [hk_card] at hp_sum
        have hp_quarter : ∑ b : Fin k, p b ≤ 1 / 4 :=
          hp_sum.trans (card_sq_mul_tauParam_le_quarter hk1)
        let mean : Fin k → ℝ := fun a =>
          stepIntegral B (fun r => w r * Q r) (v a) / stepIntegral B w (v a)
        have hbeta_from_div :
            r_range / (1000 * (Fintype.card (Fin k) : ℝ) * ((Fintype.card (Fin k) : ℝ) - 1)) ≥
              N ^ (-((c_gap + 5 : ℕ) : ℤ)) := by
          rw [hk_card]
          set D : ℝ := 1000 * (k : ℝ) * ((k : ℝ) - 1)
          have hD_pos : 0 < D := by dsimp [D]; nlinarith
          have hD_le : D ≤ N ^ (2 : ℕ) := by dsimp [D, N]; nlinarith
          calc N ^ (-((c_gap + 5 : ℕ) : ℤ))
              ≤ N ^ (-((c_gap + 2 : ℕ) : ℤ)) :=
                zpow_neg_le_zpow_neg hN1 (by omega : c_gap + 2 ≤ c_gap + 5)
            _ = N ^ (-(c_gap : ℤ) + -((2 : ℕ) : ℤ)) := by congr 1; omega
            _ = N ^ (-(c_gap : ℤ)) * N ^ (-((2 : ℕ) : ℤ)) := zpow_add₀ hN_ne _ _
            _ = N ^ (-(c_gap : ℤ)) / N ^ (2 : ℕ) := by
                rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]
            _ ≤ N ^ (-(c_gap : ℤ)) / D :=
                div_le_div_of_nonneg_left (zpow_nonneg hN_pos.le _) hD_pos hD_le
            _ ≤ r_range / D :=
                div_le_div_of_nonneg_right hr_ge hD_pos.le
        rcases le_total (mean i₁) (mean i₂) with hle | hle
        · have hdiff : r_range ≤ mean i₂ - mean i₁ := by
            have : |mean i₁ - mean i₂| = mean i₂ - mean i₁ := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hrange_abs]
          obtain ⟨P_eff, hbeta_ge, ⟨α, γ, haff⟩, hprop⟩ :=
            lemma_A1_of_mean_range_affine B w G_div A_eff v M_opt p Q
              hw_nn hU_pos hM_opt hp_supp hp_quarter hQ_bds hr_pos hdiff hτ_eff_nn
          exact ⟨P_eff, Q, α, γ, hbeta_from_div.trans hbeta_ge, haff, hatom, hprop⟩
        · have hdiff : r_range ≤ mean i₁ - mean i₂ := by
            have : |mean i₁ - mean i₂| = mean i₁ - mean i₂ :=
              abs_of_nonneg (sub_nonneg.mpr hle)
            linarith [hrange_abs]
          obtain ⟨P_eff, hbeta_ge, ⟨α, γ, haff⟩, hprop⟩ :=
            lemma_A1_of_mean_range_affine B w G_div A_eff v M_opt p Q
              hw_nn hU_pos hM_opt hp_supp hp_quarter hQ_bds hr_pos hdiff hτ_eff_nn
          exact ⟨P_eff, Q, α, γ, hbeta_from_div.trans hbeta_ge, haff, hatom, hprop⟩
  obtain ⟨P_eff, Q₀, α, γ, hP_eff_beta, hP_eff_f, hatom_Q₀, hP_eff_prop⟩ := hex_eff
  let f_phys : Fin k → StepFn B := translateRefundRate B refund P_eff.f w w_star P_eff.spare
  let P_phys := translateRefundPlan B hB refund w w_star G_div preScores v
    (tauParam (Fintype.card (Fin k)))
    hrefund_nn (fun _ => rfl) hw_star_pos hw_ge (tauParam_nonneg _) P_eff
  have hP_phys_f : (RawDivisionPlan.ofFractional P_phys).f = f_phys := rfl
  refine ⟨P_phys, hP_eff_prop, ?_, ?_, ?_⟩
  · -- 1. Inverse-polynomial lower bound on `P_phys.beta = w_star * P_eff.beta`:
    change N ^ (-(b_0 : ℤ)) ≤ w_star * P_eff.beta
    calc N ^ (-(b_0 : ℤ))
        ≤ N ^ (-((c_r + c_gap + 5 : ℕ) : ℤ)) := zpow_neg_le_zpow_neg hN1 hb₀
      _ = N ^ (-(c_r : ℤ) + -((c_gap + 5 : ℕ) : ℤ)) := by congr 1; omega
      _ = N ^ (-(c_r : ℤ)) * N ^ (-((c_gap + 5 : ℕ) : ℤ)) := zpow_add₀ hN_ne _ _
      _ ≤ w_star * P_eff.beta :=
          mul_le_mul hw_star_ge hP_eff_beta
            (zpow_nonneg hN_pos.le _) hw_star_pos.le
  · -- 2. Exceptional refund colors (`≤ 2 * H_levels k + C_ref`) and `≤ 6`-dimensional span:
    let exc : Finset (Fin k) := Finset.univ.filter fun b : Fin k => ∃ r, refund b r ≠ 0
    let basis : Fin 6 → StepFn B := fun i =>
      if i.1 = 0 then (1 : StepFn B)
      else if i.1 = 1 then w
      else if i.1 = 2 then fun r => w r * Q₀ r
      else 0
    let S := Submodule.span ℝ (Set.range basis)
    have hb0 : (1 : StepFn B) ∈ S := Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
    have hb1 : w ∈ S := Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩
    have hb2 : (fun r => w r * Q₀ r) ∈ S := Submodule.subset_span ⟨⟨2, by decide⟩, rfl⟩
    have href0_exc : ∀ b : Fin k, b ∉ exc → ∀ r : Fin B.segs.length, refund b r = 0 := by
      intro b hb_not r
      by_contra hne
      exact hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b, r, hne⟩)
    refine ⟨exc, hrefund_card, href0_exc, basis, hb0, fun b hb_not => ?_⟩
    rw [hP_phys_f]
    have href0 : ∀ r, refund b r = 0 := href0_exc b hb_not
    let c₀ : ℝ := -(w_star * P_eff.spare / (k : ℝ))
    let c₁ : ℝ := α b + P_eff.spare / (k : ℝ)
    let c₂ : ℝ := γ b
    have hfb_eq :
        f_phys b = c₀ • (1 : StepFn B) + c₁ • w + c₂ • (fun r => w r * Q₀ r) := by
      ext r
      change translateRefundRate B refund P_eff.f w w_star P_eff.spare b r =
        c₀ * 1 + c₁ * w r + c₂ * (w r * Q₀ r)
      unfold translateRefundRate
      rw [href0 r, hP_eff_f b r, hk_card]
      dsimp [c₀, c₁, c₂]
      ring
    rw [hfb_eq]
    exact Submodule.add_mem S
      (Submodule.add_mem S (Submodule.smul_mem S c₀ hb0) (Submodule.smul_mem S c₁ hb1))
      (Submodule.smul_mem S c₂ hb2)
  · -- 3. Polynomial logical-atom bound on `(P_phys.f, refund)`:
    rw [hP_phys_f]
    refine le_trans
      (numLogicalAtoms_le_of_agree B (consStepFn Q₀ refund) (appendStepFn f_phys refund) ?_)
      hatom_Q₀
    intro r₁ r₂ hagree c
    have hQ_eq : Q₀ r₁ = Q₀ r₂ := hagree 0
    have href_eq : ∀ b' : Fin k, refund b' r₁ = refund b' r₂ := fun b' => hagree b'.succ
    unfold appendStepFn
    split_ifs with hc
    · set b : Fin k := ⟨c.1, hc⟩
      have hw_eq : w r₁ = w r₂ := by
        dsimp [w]
        simp_rw [href_eq]
      change translateRefundRate B refund P_eff.f w w_star P_eff.spare b r₁ =
        translateRefundRate B refund P_eff.f w w_star P_eff.spare b r₂
      unfold translateRefundRate
      rw [hP_eff_f b r₁, hP_eff_f b r₂, href_eq b, hw_eq, hQ_eq]
    · exact href_eq ⟨c.1 - k, by omega⟩

/-! ## Section 3: History-Free Section 3.5 Phase Events & Phase Potential (`phasePotential`) -/

private lemma nat_choose_le_pow : ∀ (m n : ℕ), n.choose m ≤ n ^ m
  | 0, _ => by simp
  | m + 1, 0 => by simp
  | m + 1, n + 1 => by
      have h1 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) := rfl
      rw [h1]
      calc n.choose m + n.choose (m + 1)
          ≤ n ^ m + n ^ (m + 1) :=
            Nat.add_le_add (nat_choose_le_pow m n) (nat_choose_le_pow (m + 1) n)
        _ = (n + 1) * n ^ m := by ring
        _ ≤ (n + 1) * (n + 1) ^ m :=
            Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) m)
        _ = (n + 1) ^ (m + 1) := by ring

/-- Subgraph monotonicity of `certPotential` on a fixed vertex set. -/
lemma certPotential_mono_edges {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K : ℕ) {G' G : BipOpenGraph Buyer Title} (hsub : G'.edges ⊆ G.edges) :
    certPotential K G' ≤ certPotential K G := by
  unfold certPotential
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro I hI
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
  exact ⟨hI.1.trans hsub, hI.1.trans hsub, hI.2.2⟩

/-- Sharp `exp(O(K log(2K)))` bound on `certPotential K G` (Section 3.5, lines 922–923):
every certificate-independent edge subset has cardinality `≤ 4K` drawn from `≤ K^2` edges, so
`certPotential K G ≤ (2K)^{23 K}` whenever `1 ≤ K`, `|Buyer| ≤ K`, and `|Title| ≤ K`. -/
theorem certPotential_le_pow_linear {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) (G : BipOpenGraph Buyer Title)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K) :
    certPotential K G ≤ ((2 * K : ℕ) : ℝ) ^ (23 * K) := by
  have hbase_nat : 2 ≤ 2 * K := by omega
  have hbase : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K := by omega
    exact_mod_cast this
  have hedges_le : G.edges.card ≤ K ^ 2 := by
    calc G.edges.card ≤ Fintype.card (Buyer × Title) := Finset.card_le_univ _
      _ = Fintype.card Buyer * Fintype.card Title := Fintype.card_prod Buyer Title
      _ ≤ K * K := Nat.mul_le_mul hB hT
      _ = K ^ 2 := (sq K).symm
  have hterm : ∀ I ∈ G.edges.powerset.filter G.IsCertIndependent,
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card) ≤ ((2 * K : ℕ) : ℝ) ^ (12 * K) := by
    intro I hI
    have hcert : G.IsCertIndependent I := (Finset.mem_filter.mp hI).2
    have hcard_le : I.card ≤ 4 * K := by
      have h1 := hcert.card_le
      omega
    exact pow_le_pow_right₀ hbase (by omega)
  have hsub_powerset : G.edges.powerset.filter G.IsCertIndependent ⊆
      (Finset.range (4 * K + 1)).biUnion (fun m => G.edges.powersetCard m) := by
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powerset] at hI
    have hcard_le : I.card ≤ 4 * K := by
      have h1 := hI.2.card_le
      omega
    exact Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hI.1, rfl⟩⟩
  have hcount_nat : (G.edges.powerset.filter G.IsCertIndependent).card ≤ (2 * K) ^ (11 * K) := by
    calc (G.edges.powerset.filter G.IsCertIndependent).card
        ≤ ((Finset.range (4 * K + 1)).biUnion (fun m => G.edges.powersetCard m)).card :=
          Finset.card_le_card hsub_powerset
      _ ≤ ∑ m ∈ Finset.range (4 * K + 1), (G.edges.powersetCard m).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range (4 * K + 1), (2 * K) ^ (8 * K) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ 4 * K := by
            have := Finset.mem_range.mp hm; omega
          rw [Finset.card_powersetCard]
          calc G.edges.card.choose m
              ≤ G.edges.card ^ m := nat_choose_le_pow m G.edges.card
            _ ≤ (K ^ 2) ^ m := Nat.pow_le_pow_left hedges_le m
            _ = K ^ (2 * m) := (pow_mul K 2 m).symm
            _ ≤ (2 * K) ^ (2 * m) := Nat.pow_le_pow_left (by omega) (2 * m)
            _ ≤ (2 * K) ^ (8 * K) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (4 * K + 1) * (2 * K) ^ (8 * K) := by simp
      _ ≤ (2 * K) ^ (3 * K) * (2 * K) ^ (8 * K) := by
          refine Nat.mul_le_mul_right _ ?_
          calc 4 * K + 1 ≤ (2 * K) ^ 3 := by nlinarith
            _ ≤ (2 * K) ^ (3 * K) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 * K) ^ (11 * K) := by
          rw [← pow_add]
          congr 1
          omega
  have hcount : ((G.edges.powerset.filter G.IsCertIndependent).card : ℝ) ≤
      ((2 * K : ℕ) : ℝ) ^ (11 * K) := by
    exact_mod_cast hcount_nat
  calc certPotential K G
      ≤ ∑ _I ∈ G.edges.powerset.filter G.IsCertIndependent, ((2 * K : ℕ) : ℝ) ^ (12 * K) :=
        Finset.sum_le_sum hterm
    _ = ((G.edges.powerset.filter G.IsCertIndependent).card : ℝ) *
          ((2 * K : ℕ) : ℝ) ^ (12 * K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * K : ℕ) : ℝ) ^ (11 * K) * ((2 * K : ℕ) : ℝ) ^ (12 * K) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((2 * K : ℕ) : ℝ) ^ (23 * K) := by
        rw [← pow_add]
        congr 1
        omega

/-- Embed a current subproblem graph `G : BipOpenGraph (Fin u) (Fin u)` into the fixed `K`-vertex
frame of its enclosing phase via `inPB, inPT : Fin u ↪ Fin K` (making departed vertices isolated,
Section 3.5, lines 937–938). -/
def embedToPhase {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) : BipOpenGraph (Fin K) (Fin K) where
  edges := G.edges.map (Function.Embedding.prodMap inPB inPT)

@[simp]
lemma embedToPhase_numEdges {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) :
    (embedToPhase inPB inPT G).numEdges = G.numEdges :=
  Finset.card_map _

lemma embedToPhase_mono {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    {G' G : BipOpenGraph (Fin u) (Fin u)} (hsub : G'.edges ⊆ G.edges) :
    (embedToPhase inPB inPT G').edges ⊆ (embedToPhase inPB inPT G).edges :=
  Finset.map_subset_map.mpr hsub

lemma embedToPhase_child_subset {K u u₁ : ℕ}
    (inPB inPT : Fin u ↪ Fin K) (buyers₁ titles₁ : Fin u₁ ↪ Fin u)
    {G : BipOpenGraph (Fin u) (Fin u)} {G₁ : BipOpenGraph (Fin u₁) (Fin u₁)}
    (hG₁ : ∀ e ∈ G₁.edges, (buyers₁ e.1, titles₁ e.2) ∈ G.edges) :
    (embedToPhase (buyers₁.trans inPB) (titles₁.trans inPT) G₁).edges ⊆
      (embedToPhase inPB inPT G).edges := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
  exact Finset.mem_map.mpr ⟨(buyers₁ a, titles₁ b), hG₁ (a, b) hab, rfl⟩

/-- Level-`j` heavy degree cutoff `D_j` (`d_j` for `1 ≤ j ≤ H`, and `d_H` at bottom `j = H + 1`). -/
noncomputable def levelCutoff (K j : ℕ) : ℕ :=
  if j ≤ GlobalComplexity.levelsH K then GlobalComplexity.cutoffD K j
  else GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K)

lemma scaleT_levelsH_le_of_cutoff {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K := by
  have hK1_nat : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1_nat
  have hTH : (T_scale (H_levels K) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 5) :=
    T_scale_H_levels_le_half_rpow hK
  have hrp : (K : ℝ) ^ ((1 : ℝ) / 5) ≤ (K : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
  have hreal : (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ≤ (K : ℝ) := by
    change (T_scale (H_levels K) : ℝ) ≤ (K : ℝ)
    linarith
  exact_mod_cast hreal

lemma one_le_levelCutoff_of_cutoff {K j : ℕ} (hK : 25600 ^ 50 ≤ K)
    (_hjH : j ≤ GlobalComplexity.levelsH K + 1) :
    1 ≤ levelCutoff K j := by
  have hTH : GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K :=
    scaleT_levelsH_le_of_cutoff hK
  unfold levelCutoff
  split_ifs with hj
  · have hTj : GlobalComplexity.scaleT j ≤ K :=
      le_trans (T_scale_mono hj) hTH
    exact (Nat.one_le_div_iff (GlobalComplexity.scaleT_pos j)).mpr hTj
  · exact (Nat.one_le_div_iff (GlobalComplexity.scaleT_pos _)).mpr hTH

lemma levelCutoff_le_of_cutoff (K j : ℕ) : levelCutoff K j ≤ K := by
  unfold levelCutoff GlobalComplexity.cutoffD
  split_ifs <;> exact Nat.div_le_self K _

/-- Single-step local stopping event at dense level `j` on `Fin K`
(mirroring `GlobalComplexity.IsLevelStop`, Section 3.5, lines 935–943). -/
def IsLevelStopStep (K j : ℕ) (G_pre G_post : BipOpenGraph (Fin K) (Fin K)) : Prop :=
  let d := GlobalComplexity.cutoffD K j
  let θ := 100 * K / GlobalComplexity.scaleT j
  let N := 500 * GlobalComplexity.budgetA K j
  (∃ l, d ≤ G_pre.titleDeg l ∧ G_post.titleDeg l < d) ∨
  (∃ i, (1 < GlobalComplexity.heavyDeg G_pre d i ∧ GlobalComplexity.heavyDeg G_post d i ≤ 1) ∨
        (0 < GlobalComplexity.heavyDeg G_pre d i ∧ GlobalComplexity.heavyDeg G_post d i = 0)) ∨
  (∃ u v, (GlobalComplexity.heavyGraph G_pre d).Reachable u v ∧
          ¬ (GlobalComplexity.heavyGraph G_post d).Reachable u v) ∨
  (∃ v, GlobalComplexity.IsRetainedComp G_pre d θ v ∧
        ¬ GlobalComplexity.IsRetainedComp G_post d θ v) ∨
  (N < (G_pre.numEdges : ℝ) ∧ (G_post.numEdges : ℝ) ≤ N)

/-- Certified Section 3.4(b) / 3.5 leaf charging event at level `j` along a verified transition
`G_pre → G_post` (`G_post.edges ⊆ G_pre.edges`) in a phase of entrance size `K`. -/
inductive PhaseLeafEvent (c_ord c_sp : ℝ) {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G_pre G_post : BipOpenGraph (Fin u) (Fin u)) : ℕ → Prop
  | ordinaryBatch1 (B : Finset (Fin K × Fin K)) :
      B ⊆ (embedToPhase inPB inPT G_pre).edges \ (embedToPhase inPB inPT G_post).edges →
      c_ord * (GlobalComplexity.cutoffD K 1 : ℝ) ≤ (B.card : ℝ) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post 1
  | ordinaryBatchDense {j : ℕ} (B : Finset (Fin K × Fin K)) :
      2 ≤ j → j ≤ GlobalComplexity.levelsH K + 1 →
      B ⊆ (embedToPhase inPB inPT G_pre).edges \ (embedToPhase inPB inPT G_post).edges →
      c_ord * (levelCutoff K j : ℝ) ≤ (B.card : ℝ) →
      (((embedToPhase inPB inPT G_pre).numEdges : ℝ) ≤
          500 * GlobalComplexity.budgetA K (j - 1) ∨
        ∀ e ∈ B, ¬ GlobalComplexity.IsRetainedComp (embedToPhase inPB inPT G_pre)
          (GlobalComplexity.cutoffD K (j - 1))
          (100 * K / GlobalComplexity.scaleT (j - 1))
          (Sum.inr e.2)) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post j
  | certDrop :
      1 ≤ certPotential K G_post →
      Real.sqrt (K : ℝ) * certPotential K G_post ≤ certPotential K G_pre →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post 1
  | privatePrice {j : ℕ} (B : Finset (Fin K × Fin K)) :
      1 ≤ j → j ≤ GlobalComplexity.levelsH K + 1 →
      B ⊆ (embedToPhase inPB inPT G_pre).edges \ (embedToPhase inPB inPT G_post).edges →
      (∀ e ∈ B, levelCutoff K j ≤ (embedToPhase inPB inPT G_pre).titleDeg e.2) →
      (1 : ℝ) / 8 ≤ ∑ e ∈ B, (embedToPhase inPB inPT G_pre).edgeWeight e →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post j
  | levelStop {j : ℕ} :
      1 ≤ j → j ≤ GlobalComplexity.levelsH K + 1 →
      IsLevelStopStep K j (embedToPhase inPB inPT G_pre) (embedToPhase inPB inPT G_post) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post j
  | cumLossStop {j : ℕ} :
      1 ≤ j → j ≤ GlobalComplexity.levelsH K + 1 →
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
        ((embedToPhase inPB inPT G_pre).numEdges : ℝ) -
          ((embedToPhase inPB inPT G_post).numEdges : ℝ) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post j
  | degreeHalving (l : Fin K) :
      1 ≤ (embedToPhase inPB inPT G_pre).titleDeg l →
      2 * (embedToPhase inPB inPT G_post).titleDeg l ≤
        (embedToPhase inPB inPT G_pre).titleDeg l →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post (GlobalComplexity.levelsH K + 1)
  | sparseLargeBatch :
      ((embedToPhase inPB inPT G_pre).numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) →
      c_sp * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ) ≤
        ((embedToPhase inPB inPT G_pre).numEdges : ℝ) -
          ((embedToPhase inPB inPT G_post).numEdges : ℝ) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post (GlobalComplexity.levelsH K + 1)
  | sparseSmallBatch :
      1 ≤ (embedToPhase inPB inPT G_pre).numEdges →
      ((embedToPhase inPB inPT G_post).numEdges : ℝ) ≤
        (1 - c_sp / (K : ℝ)) * ((embedToPhase inPB inPT G_pre).numEdges : ℝ) →
      PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post (GlobalComplexity.levelsH K + 1)

/-- Linear chain of Section 3.4(b) charged leaf transitions from `G_start` to `G_end` summing
level weights `∑ w_j = totalCharge`. -/
inductive PhaseProgressChain (C_w c_ord c_sp : ℝ) {K u : ℕ} (inPB inPT : Fin u ↪ Fin K) :
    BipOpenGraph (Fin u) (Fin u) → BipOpenGraph (Fin u) (Fin u) → ℝ → Prop
  | refl (G : BipOpenGraph (Fin u) (Fin u)) :
      PhaseProgressChain C_w c_ord c_sp inPB inPT G G 0
  | step {G₁ G₂ G₃ : BipOpenGraph (Fin u) (Fin u)} {j : ℕ} {rest : ℝ} :
      G₂.edges ⊆ G₁.edges →
      PhaseLeafEvent c_ord c_sp inPB inPT G₁ G₂ j →
      PhaseProgressChain C_w c_ord c_sp inPB inPT G₂ G₃ rest →
      PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₃
        (GlobalComplexity.trialW C_w K j + rest)

/-! ### The Eight Monotone Components of `phasePotential` -/

/-- Level-`j` eligible ordinary-batch incidence pool (`|G|` at `j = 1`, and
`min(|G|, 500 A_{j-1}) + ∑_l min(deg l, d_{j-1}) + ∑_i min(heavyDeg i, θ_{j-1})` at `j ≥ 2`). -/
noncomputable def ordPoolPot (K j : ℕ) (G_ph : BipOpenGraph (Fin K) (Fin K)) : ℝ :=
  if j ≤ 1 then
    (G_ph.numEdges : ℝ)
  else
    let p := j - 1
    let d_p := GlobalComplexity.cutoffD K p
    let θ_p := 100 * K / GlobalComplexity.scaleT p
    min (G_ph.numEdges : ℝ) (500 * GlobalComplexity.budgetA K p) +
      (∑ l : Fin K, ((min (G_ph.titleDeg l) d_p : ℕ) : ℝ)) +
      (∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph d_p i) θ_p : ℕ) : ℝ))

/-- Per-title harmonic reciprocal-degree potential above cutoff `d` (Section 3.5, lines 929–932). -/
noncomputable def titleHarmonicPot (d deg : ℕ) : ℝ :=
  (if d ≤ deg then (1 : ℝ) else 0) + ∑ r ∈ Finset.Icc d deg, (1 : ℝ) / (r : ℝ)

/-- Monotone integer counter for `IsLevelStopStep` at level `j` (`≤ 6 K` when `1 ≤ K`). -/
noncomputable def stopPotCount (K j : ℕ) (G_ph : BipOpenGraph (Fin K) (Fin K)) : ℕ :=
  let d := GlobalComplexity.cutoffD K j
  let θ := 100 * K / GlobalComplexity.scaleT j
  let N := 500 * GlobalComplexity.budgetA K j
  (Finset.univ.filter (fun l : Fin K => d ≤ G_ph.titleDeg l)).card +
  (Finset.univ.filter (fun i : Fin K => 1 < GlobalComplexity.heavyDeg G_ph d i)).card +
  (Finset.univ.filter (fun i : Fin K => 0 < GlobalComplexity.heavyDeg G_ph d i)).card +
  (2 * K - min (2 * K) (Nat.card (GlobalComplexity.heavyGraph G_ph d).ConnectedComponent)) +
  (Finset.univ.filter (fun i : Fin K => θ < GlobalComplexity.heavyDeg G_ph d i)).card +
  (if N < (G_ph.numEdges : ℝ) then 1 else 0)

/-- Per-title degree-halving counter (`0` when `deg = 0`, `⌊log_2 deg⌋ + 1` when `1 ≤ deg`). -/
def natLogHalfPot (deg : ℕ) : ℕ :=
  if deg = 0 then 0 else Nat.log 2 deg + 1

/-- Sparse-bottom `Δ < m_H` exponential edge-decay potential (`0` when `e = 0`,
`1 + K log(e) / c_sp` when `1 ≤ e`). -/
noncomputable def sparseSmallPot (c_sp : ℝ) (K e : ℕ) : ℝ :=
  if e = 0 then 0 else 1 + (K : ℝ) * Real.log (e : ℝ) / c_sp

/-- Complete history-free Section 3.5 phase potential `phasePotential` at phase entrance size `K`,
current population `u`, phase embeddings `inPB, inPT : Fin u ↪ Fin K`, and open graph `G`. -/
noncomputable def phasePotential (C_w c_ord c_sp : ℝ) {K u : ℕ}
    (inPB inPT : Fin u ↪ Fin K) (G : BipOpenGraph (Fin u) (Fin u)) : ℝ :=
  let H := GlobalComplexity.levelsH K
  let G_ph := embedToPhase inPB inPT G
  let potDiv := (u : ℝ) * GlobalComplexity.trialW C_w K 1
  let potCert :=
    (2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ)) *
      GlobalComplexity.trialW C_w K 1
  let potOrd :=
    ∑ j ∈ Finset.Icc 1 (H + 1),
      (ordPoolPot K j G_ph / (c_ord * (levelCutoff K j : ℝ))) *
        GlobalComplexity.trialW C_w K j
  let potPriv :=
    ∑ j ∈ Finset.Icc 1 (H + 1),
      (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K j) (G_ph.titleDeg l)) *
        GlobalComplexity.trialW C_w K j
  let potStop :=
    ∑ j ∈ Finset.Icc 1 (H + 1),
      (stopPotCount K j G_ph : ℝ) * GlobalComplexity.trialW C_w K j
  let potLoss :=
    ∑ j ∈ Finset.Icc 1 (H + 1),
      ((G_ph.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
        GlobalComplexity.trialW C_w K j
  let potSparse :=
    (((∑ l : Fin K, (natLogHalfPot (G_ph.titleDeg l) : ℝ)) +
      min (G_ph.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
        (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
      sparseSmallPot c_sp K G_ph.numEdges)) *
      GlobalComplexity.trialW C_w K (H + 1)
  potDiv + potCert + potOrd + potPriv + potStop + potLoss + potSparse

/-- Explicit cubic constant `C_ph` such that `phasePotential ≤ C_ph * K^3` whenever `K ≥ K_0`. -/
noncomputable def phasePotentialConst (C_w c_ord c_sp : ℝ) : ℝ :=
  (1 + 92 + 2 * GlobalComplexity.ordCountConst c_ord + 800 + 12 + 2 + (3 + 502 / c_sp)) * C_w

lemma phasePotentialConst_pos {C_w c_ord c_sp : ℝ}
    (hCw : 0 < C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp) :
    0 < phasePotentialConst C_w c_ord c_sp := by
  unfold phasePotentialConst GlobalComplexity.ordCountConst
  positivity

private lemma max_zero_log_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    max 0 (Real.log x) ≤ max 0 (Real.log y) := by
  by_cases hx1 : x ≤ 1
  · have hlogx : Real.log x ≤ 0 := by
      rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · simp
      · exact Real.log_nonpos hxpos.le hx1
    rw [max_eq_left hlogx]
    exact le_max_left _ _
  · push Not at hx1
    have hxpos : 0 < x := lt_trans zero_lt_one hx1
    exact max_le_max_left 0 (Real.log_le_log hxpos hxy)

private lemma ordPoolPot_nonneg (K j : ℕ) (G_ph : BipOpenGraph (Fin K) (Fin K)) :
    0 ≤ ordPoolPot K j G_ph := by
  unfold ordPoolPot
  split_ifs
  · exact Nat.cast_nonneg _
  · refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact le_min (Nat.cast_nonneg _) (by unfold GlobalComplexity.budgetA; positivity)
    · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma ordPoolPot_mono (K j : ℕ) {G' G : BipOpenGraph (Fin K) (Fin K)}
    (hsub : G'.edges ⊆ G.edges) :
    ordPoolPot K j G' ≤ ordPoolPot K j G := by
  have he : (G'.numEdges : ℝ) ≤ (G.numEdges : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  unfold ordPoolPot
  split_ifs
  · exact he
  · refine add_le_add (add_le_add (min_le_min_right _ he) ?_) ?_
    · refine Finset.sum_le_sum fun l _ => Nat.cast_le.mpr ?_
      exact min_le_min_right _ (GlobalComplexity.titleDeg_le_of_subset hsub l)
    · refine Finset.sum_le_sum fun i _ => Nat.cast_le.mpr ?_
      exact min_le_min_right _ (GlobalComplexity.heavyDeg_le_of_subset hsub _ i)

private lemma titleHarmonicPot_nonneg (d deg : ℕ) : 0 ≤ titleHarmonicPot d deg := by
  unfold titleHarmonicPot
  refine add_nonneg ?_ (Finset.sum_nonneg fun _ _ => by positivity)
  split_ifs <;> norm_num

private lemma titleHarmonicPot_mono (d : ℕ) {deg' deg : ℕ} (h : deg' ≤ deg) :
    titleHarmonicPot d deg' ≤ titleHarmonicPot d deg := by
  unfold titleHarmonicPot
  refine add_le_add ?_ ?_
  · split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    exact Finset.Icc_subset_Icc_right h

private lemma stopPotCount_mono (K j : ℕ) {G' G : BipOpenGraph (Fin K) (Fin K)}
    (hsub : G'.edges ⊆ G.edges) :
    stopPotCount K j G' ≤ stopPotCount K j G := by
  unfold stopPotCount
  dsimp only
  have h1 : (Finset.univ.filter (fun l : Fin K =>
        GlobalComplexity.cutoffD K j ≤ G'.titleDeg l)).card ≤
      (Finset.univ.filter (fun l : Fin K =>
        GlobalComplexity.cutoffD K j ≤ G.titleDeg l)).card :=
    Finset.card_le_card fun l hl => by
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans (GlobalComplexity.titleDeg_le_of_subset hsub l)⟩
  have h2 : (Finset.univ.filter (fun i : Fin K =>
        1 < GlobalComplexity.heavyDeg G' (GlobalComplexity.cutoffD K j) i)).card ≤
      (Finset.univ.filter (fun i : Fin K =>
        1 < GlobalComplexity.heavyDeg G (GlobalComplexity.cutoffD K j) i)).card :=
    Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans_le (GlobalComplexity.heavyDeg_le_of_subset hsub _ i)⟩
  have h3 : (Finset.univ.filter (fun i : Fin K =>
        0 < GlobalComplexity.heavyDeg G' (GlobalComplexity.cutoffD K j) i)).card ≤
      (Finset.univ.filter (fun i : Fin K =>
        0 < GlobalComplexity.heavyDeg G (GlobalComplexity.cutoffD K j) i)).card :=
    Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans_le (GlobalComplexity.heavyDeg_le_of_subset hsub _ i)⟩
  have hcc : Nat.card (GlobalComplexity.heavyGraph G (GlobalComplexity.cutoffD K j)).ConnectedComponent ≤
      Nat.card (GlobalComplexity.heavyGraph G' (GlobalComplexity.cutoffD K j)).ConnectedComponent :=
    GlobalComplexity.card_cc_le_of_le (GlobalComplexity.heavyGraph_mono hsub _)
  have h4 : 2 * K - min (2 * K)
        (Nat.card (GlobalComplexity.heavyGraph G' (GlobalComplexity.cutoffD K j)).ConnectedComponent) ≤
      2 * K - min (2 * K)
        (Nat.card (GlobalComplexity.heavyGraph G (GlobalComplexity.cutoffD K j)).ConnectedComponent) := by
    have hm : min (2 * K)
        (Nat.card (GlobalComplexity.heavyGraph G (GlobalComplexity.cutoffD K j)).ConnectedComponent) ≤
      min (2 * K)
        (Nat.card (GlobalComplexity.heavyGraph G' (GlobalComplexity.cutoffD K j)).ConnectedComponent) :=
      min_le_min_left (2 * K) hcc
    omega
  have h5 : (Finset.univ.filter (fun i : Fin K =>
        100 * K / GlobalComplexity.scaleT j <
          GlobalComplexity.heavyDeg G' (GlobalComplexity.cutoffD K j) i)).card ≤
      (Finset.univ.filter (fun i : Fin K =>
        100 * K / GlobalComplexity.scaleT j <
          GlobalComplexity.heavyDeg G (GlobalComplexity.cutoffD K j) i)).card :=
    Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans_le (GlobalComplexity.heavyDeg_le_of_subset hsub _ i)⟩
  have h6 : (if 500 * GlobalComplexity.budgetA K j < (G'.numEdges : ℝ) then 1 else 0) ≤
      (if 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ) then 1 else 0) := by
    have he : (G'.numEdges : ℝ) ≤ (G.numEdges : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    split_ifs with ha hb
    · exact le_rfl
    · linarith
    · omega
    · exact le_rfl
  omega

private lemma natLogHalfPot_mono {deg' deg : ℕ} (h : deg' ≤ deg) :
    natLogHalfPot deg' ≤ natLogHalfPot deg := by
  unfold natLogHalfPot
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right h)

private lemma sparseSmallPot_nonneg {c_sp : ℝ} (hc_sp : 0 < c_sp) (K e : ℕ) :
    0 ≤ sparseSmallPot c_sp K e := by
  unfold sparseSmallPot
  split_ifs with he
  · exact le_rfl
  · have he1 : (1 : ℝ) ≤ (e : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero he)
    have hlog : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg he1
    positivity

private lemma sparseSmallPot_mono {c_sp : ℝ} (hc_sp : 0 < c_sp) (K : ℕ)
    {e' e : ℕ} (h : e' ≤ e) :
    sparseSmallPot c_sp K e' ≤ sparseSmallPot c_sp K e := by
  rcases eq_or_ne e' 0 with rfl | he'
  · simpa [sparseSmallPot] using sparseSmallPot_nonneg hc_sp K e
  · have he : e ≠ 0 := by omega
    unfold sparseSmallPot
    simp only [he', he, ↓reduceIte]
    have he'_pos : (0 : ℝ) < (e' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he')
    have hlog : Real.log (e' : ℝ) ≤ Real.log (e : ℝ) :=
      Real.log_le_log he'_pos (Nat.cast_le.mpr h)
    have hmul : (K : ℝ) * Real.log (e' : ℝ) / c_sp ≤ (K : ℝ) * Real.log (e : ℝ) / c_sp := by
      refine div_le_div_of_nonneg_right ?_ hc_sp.le
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K)
    linarith

/-- Unconditional nonnegativity of `phasePotential`. -/
lemma phasePotential_nonneg {C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp)
    {K u : ℕ} (inPB inPT : Fin u ↪ Fin K) (G : BipOpenGraph (Fin u) (Fin u)) :
    0 ≤ phasePotential C_w c_ord c_sp inPB inPT G := by
  unfold phasePotential
  dsimp only
  have hw : ∀ j, 0 ≤ GlobalComplexity.trialW C_w K j :=
    fun j => GlobalComplexity.trialW_nonneg hCw K j
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact mul_nonneg (Nat.cast_nonneg u) (hw 1)
  · refine mul_nonneg ?_ (hw 1)
    by_cases hK2 : 2 ≤ K
    · have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK2)
      exact div_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _)) hlogK.le
    · have hcases : K = 0 ∨ K = 1 := by omega
      rcases hcases with rfl | rfl <;> simp
  · refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hw j)
    exact div_nonneg (ordPoolPot_nonneg K j _) (by positivity)
  · refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hw j)
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => titleHarmonicPot_nonneg _ _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
  · refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hw j)
    unfold GlobalComplexity.budgetA
    positivity
  · refine mul_nonneg (add_nonneg (add_nonneg ?_ ?_) (sparseSmallPot_nonneg hc_sp K _)) (hw _)
    · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · refine div_nonneg (le_min (Nat.cast_nonneg _) ?_) (by positivity)
      unfold GlobalComplexity.budgetA
      positivity

/-- General monotonicity of `phasePotential`: if `(u', G'_ph)` shrinks population (`u' ≤ u`),
phase-embedded edges (`G'_ph.edges ⊆ G_ph.edges`), and certificate potential
(`certPotential K G' ≤ certPotential K G`), then `phasePotential` decreases by at least
`(u - u') * w_1`. -/
lemma phasePotential_sub_ge_of_mono {C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp)
    {K u u' : ℕ} (hu' : u' ≤ u)
    (inPB inPT : Fin u ↪ Fin K) (inPB' inPT' : Fin u' ↪ Fin K)
    {G : BipOpenGraph (Fin u) (Fin u)} {G' : BipOpenGraph (Fin u') (Fin u')}
    (hph : (embedToPhase inPB' inPT' G').edges ⊆ (embedToPhase inPB inPT G).edges)
    (hcert : certPotential K G' ≤ certPotential K G) :
    phasePotential C_w c_ord c_sp inPB' inPT' G' +
      ((u - u' : ℕ) : ℝ) * GlobalComplexity.trialW C_w K 1 ≤
      phasePotential C_w c_ord c_sp inPB inPT G := by
  unfold phasePotential
  dsimp only
  have hw : ∀ j, 0 ≤ GlobalComplexity.trialW C_w K j :=
    fun j => GlobalComplexity.trialW_nonneg hCw K j
  have h1 : (u' : ℝ) * GlobalComplexity.trialW C_w K 1 +
      ((u - u' : ℕ) : ℝ) * GlobalComplexity.trialW C_w K 1 =
      (u : ℝ) * GlobalComplexity.trialW C_w K 1 := by
    rw [← add_mul, Nat.cast_sub hu']
    ring
  have h2 : (2 * max 0 (Real.log (certPotential K G')) / Real.log (K : ℝ)) *
      GlobalComplexity.trialW C_w K 1 ≤
      (2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ)) *
      GlobalComplexity.trialW C_w K 1 := by
    refine mul_le_mul_of_nonneg_right ?_ (hw 1)
    by_cases hK2 : 2 ≤ K
    · have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK2)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (max_zero_log_mono (certPotential_nonneg K G') hcert) (by norm_num)) hlogK.le
    · have hcases : K = 0 ∨ K = 1 := by omega
      rcases hcases with rfl | rfl <;> simp
  have h3 : ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (ordPoolPot K j (embedToPhase inPB' inPT' G') / (c_ord * (levelCutoff K j : ℝ))) *
        GlobalComplexity.trialW C_w K j ≤
      ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (ordPoolPot K j (embedToPhase inPB inPT G) / (c_ord * (levelCutoff K j : ℝ))) *
        GlobalComplexity.trialW C_w K j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j)
    exact div_le_div_of_nonneg_right (ordPoolPot_mono K j hph) (by positivity)
  have h4 : ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (8 * ∑ l : Fin K,
        titleHarmonicPot (levelCutoff K j) ((embedToPhase inPB' inPT' G').titleDeg l)) *
        GlobalComplexity.trialW C_w K j ≤
      ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (8 * ∑ l : Fin K,
        titleHarmonicPot (levelCutoff K j) ((embedToPhase inPB inPT G).titleDeg l)) *
        GlobalComplexity.trialW C_w K j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.sum_le_sum fun l _ =>
      titleHarmonicPot_mono _ (GlobalComplexity.titleDeg_le_of_subset hph l)
  have h5 : ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (stopPotCount K j (embedToPhase inPB' inPT' G') : ℝ) * GlobalComplexity.trialW C_w K j ≤
      ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (stopPotCount K j (embedToPhase inPB inPT G) : ℝ) * GlobalComplexity.trialW C_w K j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j)
    exact Nat.cast_le.mpr (stopPotCount_mono K j hph)
  have he : ((embedToPhase inPB' inPT' G').numEdges : ℝ) ≤
      ((embedToPhase inPB inPT G).numEdges : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hph)
  have h6 : ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (((embedToPhase inPB' inPT' G').numEdges : ℝ) /
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) *
        GlobalComplexity.trialW C_w K j ≤
      ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (((embedToPhase inPB inPT G).numEdges : ℝ) /
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) *
        GlobalComplexity.trialW C_w K j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j)
    refine div_le_div_of_nonneg_right he ?_
    unfold GlobalComplexity.budgetA
    positivity
  have h7 : (((∑ l : Fin K, (natLogHalfPot ((embedToPhase inPB' inPT' G').titleDeg l) : ℝ)) +
      min ((embedToPhase inPB' inPT' G').numEdges : ℝ)
        (500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) /
        (c_sp * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ)) +
      sparseSmallPot c_sp K (embedToPhase inPB' inPT' G').numEdges)) *
      GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) ≤
      (((∑ l : Fin K, (natLogHalfPot ((embedToPhase inPB inPT G).titleDeg l) : ℝ)) +
      min ((embedToPhase inPB inPT G).numEdges : ℝ)
        (500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) /
        (c_sp * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ)) +
      sparseSmallPot c_sp K (embedToPhase inPB inPT G).numEdges)) *
      GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) := by
    refine mul_le_mul_of_nonneg_right ?_ (hw _)
    refine add_le_add (add_le_add ?_ ?_)
      (sparseSmallPot_mono hc_sp K (Finset.card_le_card hph))
    · exact Finset.sum_le_sum fun l _ =>
        Nat.cast_le.mpr (natLogHalfPot_mono (GlobalComplexity.titleDeg_le_of_subset hph l))
    · exact div_le_div_of_nonneg_right (min_le_min_right _ he) (by positivity)
  linarith

/-- **Division Decrease of `phasePotential`**:
at any proper division passing from `(u, inPB, inPT, G)` to a continuing child `(u₁, buyers₁,
titles₁, G₁)` with `u₁ < u` where the complementary buyers and titles admit a matching in `G`,
`phasePotential` decreases by at least `w_1 = trialW C_w K 1` (`certPotential_division_le`). -/
theorem phasePotential_division_drop {C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp)
    {K u u₁ : ℕ} (hK1 : 1 ≤ K) (hu₁_lt : u₁ < u)
    (inPB inPT : Fin u ↪ Fin K)
    (buyers₁ titles₁ : Fin u₁ ↪ Fin u)
    {G G_div : BipOpenGraph (Fin u) (Fin u)}
    {G₁ : BipOpenGraph (Fin u₁) (Fin u₁)}
    {M_div : Fin u ≃ Fin u}
    (hG_div : G_div.edges ⊆ G.edges)
    (hM_div : G_div.IsPerfectMatching M_div)
    (hG₁ : ∀ e ∈ G₁.edges, (buyers₁ e.1, titles₁ e.2) ∈ G_div.edges)
    (hmatch₁ : ∀ a : Fin u, a ∈ Set.range buyers₁ ↔ M_div a ∈ Set.range titles₁) :
    phasePotential C_w c_ord c_sp (buyers₁.trans inPB) (titles₁.trans inPT) G₁ +
      GlobalComplexity.trialW C_w K 1 ≤
      phasePotential C_w c_ord c_sp inPB inPT G := by
  let Buyer₂ := { a : Fin u // a ∉ Set.range buyers₁ }
  let Title₂ := { b : Fin u // b ∉ Set.range titles₁ }
  let eB₁ : Fin u₁ ≃ { a : Fin u // a ∈ Set.range buyers₁ } :=
    Equiv.ofInjective buyers₁ buyers₁.injective
  let eT₁ : Fin u₁ ≃ { b : Fin u // b ∈ Set.range titles₁ } :=
    Equiv.ofInjective titles₁ titles₁.injective
  let eB : Fin u₁ ⊕ Buyer₂ ≃ Fin u :=
    (Equiv.sumCongr eB₁ (Equiv.refl Buyer₂)).trans (Equiv.sumCompl (· ∈ Set.range buyers₁))
  let eT : Fin u₁ ⊕ Title₂ ≃ Fin u :=
    (Equiv.sumCongr eT₁ (Equiv.refl Title₂)).trans (Equiv.sumCompl (· ∈ Set.range titles₁))
  have hM₂_fwd : ∀ a : Buyer₂, M_div a.1 ∉ Set.range titles₁ :=
    fun a hmem => a.2 ((hmatch₁ a.1).mpr hmem)
  have hM₂_inv : ∀ b : Title₂, M_div.symm b.1 ∉ Set.range buyers₁ := by
    intro b hmem
    apply b.2
    have h := (hmatch₁ (M_div.symm b.1)).mp hmem
    rwa [M_div.apply_symm_apply] at h
  let M₂ : Buyer₂ ≃ Title₂ :=
    { toFun := fun a => ⟨M_div a.1, hM₂_fwd a⟩
      invFun := fun b => ⟨M_div.symm b.1, hM₂_inv b⟩
      left_inv := fun a => Subtype.ext (M_div.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (M_div.apply_symm_apply b.1) }
  have hcert : certPotential K G₁ ≤ certPotential K G := by
    refine certPotential_division_le hK1 eB eT G₁ G M₂ ?_ ?_
    · intro e he
      have h1 : eB (Sum.inl e.1) = buyers₁ e.1 := rfl
      have h2 : eT (Sum.inl e.2) = titles₁ e.2 := rfl
      rw [h1, h2]
      exact hG_div (hG₁ e he)
    · intro a
      have h1 : eB (Sum.inr a) = a.1 := rfl
      have h2 : eT (Sum.inr (M₂ a)) = M_div a.1 := rfl
      rw [h1, h2]
      exact hG_div (hM_div a.1)
  have hph : (embedToPhase (buyers₁.trans inPB) (titles₁.trans inPT) G₁).edges ⊆
      (embedToPhase inPB inPT G).edges :=
    embedToPhase_child_subset inPB inPT buyers₁ titles₁ fun e he => hG_div (hG₁ e he)
  have hbase := phasePotential_sub_ge_of_mono hCw hc_ord hc_sp hu₁_lt.le
    inPB inPT (buyers₁.trans inPB) (titles₁.trans inPT) hph hcert
  have h1 : (1 : ℝ) ≤ ((u - u₁ : ℕ) : ℝ) := by
    have : 1 ≤ u - u₁ := by omega
    exact_mod_cast this
  have hw1 : GlobalComplexity.trialW C_w K 1 ≤
      ((u - u₁ : ℕ) : ℝ) * GlobalComplexity.trialW C_w K 1 := by
    simpa using mul_le_mul_of_nonneg_right h1 (GlobalComplexity.trialW_nonneg hCw K 1)
  linarith

/-- **$O(K^3)$ Phase Potential Upper Bound** (Lemma 3.5.1, per-phase bound):
for any `K ≥ K_0_cutoff C_star` and `u ≤ K`, `phasePotential ≤ phasePotentialConst * K^3`. -/
theorem phasePotential_le_cubic {C_star C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp)
    {K u : ℕ} (hK₀ : K_0_cutoff C_star ≤ K) (hu : u ≤ K)
    (inPB inPT : Fin u ↪ Fin K) (G : BipOpenGraph (Fin u) (Fin u)) :
    phasePotential C_w c_ord c_sp inPB inPT G ≤
      phasePotentialConst C_w c_ord c_sp * (K : ℝ) ^ 3 := by
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK₀
  have hK2 : 2 ≤ K := le_trans (by norm_num : 2 ≤ 25600 ^ 50) hK_num
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hTH : GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K :=
    scaleT_levelsH_le_of_cutoff hK_num
  set H := GlobalComplexity.levelsH K
  set G_ph := embedToPhase inPB inPT G
  -- 1. Divisions & completion: `u * w_1 ≤ C_w * K^3`
  have h_div : (u : ℝ) * GlobalComplexity.trialW C_w K 1 ≤ 1 * C_w * (K : ℝ) ^ 3 := by
    rw [GlobalComplexity.trialW_one]
    have hur : (u : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hu
    calc (u : ℝ) * (C_w * (K : ℝ) ^ 2)
        ≤ (K : ℝ) * (C_w * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hur (by positivity)
      _ = 1 * C_w * (K : ℝ) ^ 3 := by ring
  -- 2. Certificates: `potCert ≤ 92 * C_w * K^3`
  have h_cert :
      (2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ)) *
        GlobalComplexity.trialW C_w K 1 ≤ 92 * C_w * (K : ℝ) ^ 3 := by
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
    have hpot_ub : certPotential K G ≤ ((2 * K : ℕ) : ℝ) ^ (23 * K) :=
      certPotential_le_pow_linear hK1 G (by simpa using hu) (by simpa using hu)
    have hlog_ub : max 0 (Real.log (certPotential K G)) ≤ 46 * (K : ℝ) * Real.log (K : ℝ) := by
      refine max_le (by positivity) ?_
      rcases eq_or_lt_of_le (certPotential_nonneg K G) with hzero | hpos
      · rw [← hzero, Real.log_zero]
        positivity
      · have h1 := Real.log_le_log hpos hpot_ub
        rw [Real.log_pow] at h1
        have h2K : (2 * (K : ℝ)) ≤ (K : ℝ) ^ 2 := by nlinarith
        have hlog2K : Real.log (2 * (K : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
          have := Real.log_le_log (by positivity) h2K
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        push_cast at h1
        nlinarith
    have hquot : 2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ) ≤ 92 * (K : ℝ) := by
      rw [div_le_iff₀ hlogK_pos]
      linarith
    rw [GlobalComplexity.trialW_one]
    calc (2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ)) * (C_w * (K : ℝ) ^ 2)
        ≤ (92 * (K : ℝ)) * (C_w * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hquot (by positivity)
      _ = 92 * C_w * (K : ℝ) ^ 3 := by ring
  -- 3. Ordinary batches: `potOrd ≤ 2 * ordCountConst c_ord * C_w * K^3`
  have h_ord :
      ∑ j ∈ Finset.Icc 1 (H + 1),
        (ordPoolPot K j G_ph / (c_ord * (levelCutoff K j : ℝ))) *
          GlobalComplexity.trialW C_w K j ≤
      2 * GlobalComplexity.ordCountConst c_ord * C_w * (K : ℝ) ^ 3 := by
    refine GlobalComplexity.ordinary_batches_charge_le hCw hc_ord K H _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hj2
    · -- `j = 1`
      have h1H : 1 ≤ GlobalComplexity.levelsH K := le_max_left 1 _
      have hlev1 : levelCutoff K 1 = GlobalComplexity.cutoffD K 1 := by
        simp [levelCutoff, h1H]
      have hT1 : GlobalComplexity.scaleT 1 ≤ K :=
        le_trans (T_scale_mono (one_le_H_levels K)) hTH
      have hd1 : (K : ℝ) / (2 * (GlobalComplexity.scaleT 1 : ℝ)) ≤
          (GlobalComplexity.cutoffD K 1 : ℝ) := GlobalComplexity.half_le_cutoffD hT1
      have hT1_pos : (0 : ℝ) < (GlobalComplexity.scaleT 1 : ℝ) :=
        Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos 1)
      have hd1_pos : (0 : ℝ) < (GlobalComplexity.cutoffD K 1 : ℝ) :=
        lt_of_lt_of_le (by positivity) hd1
      have he_le : (G_ph.numEdges : ℝ) ≤ (K : ℝ) ^ 2 := by
        have : G_ph.numEdges ≤ K ^ 2 := by
          rw [embedToPhase_numEdges]
          calc G.edges.card ≤ Fintype.card (Fin u × Fin u) := Finset.card_le_univ _
            _ = u * u := by simp
            _ ≤ K * K := Nat.mul_le_mul hu hu
            _ = K ^ 2 := (sq K).symm
        exact_mod_cast this
      simp only [ordPoolPot, le_refl, ↓reduceIte, hlev1]
      unfold GlobalComplexity.ordCountConst
      rw [div_le_iff₀ (mul_pos hc_ord hd1_pos)]
      have hT1_val : (GlobalComplexity.scaleT 1 : ℝ) = 128 ^ 5 := by
        norm_num [GlobalComplexity.scaleT]
      rw [hT1_val] at hd1
      have hcD' : c_ord * ((K : ℝ) / (2 * 128 ^ 5)) ≤
          c_ord * (GlobalComplexity.cutoffD K 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hd1 hc_ord.le
      have hexp : 1202 * 128 ^ 5 / c_ord * (K : ℝ) * (c_ord * ((K : ℝ) / (2 * 128 ^ 5))) =
          601 * (K : ℝ) ^ 2 := by
        field_simp; ring
      have hnn : 0 ≤ 1202 * 128 ^ 5 / c_ord * (K : ℝ) := by positivity
      calc (G_ph.numEdges : ℝ) ≤ (K : ℝ) ^ 2 := he_le
        _ ≤ 601 * (K : ℝ) ^ 2 := by nlinarith
        _ = 1202 * 128 ^ 5 / c_ord * (K : ℝ) * (c_ord * ((K : ℝ) / (2 * 128 ^ 5))) := hexp.symm
        _ ≤ 1202 * 128 ^ 5 / c_ord * (K : ℝ) * (c_ord * (GlobalComplexity.cutoffD K 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcD' hnn
    · -- `2 ≤ j ≤ H + 1`
      have hnot1 : ¬ (j ≤ 1) := by omega
      let p := j - 1
      have hpH : p ≤ H := by omega
      have hD_lb : (K : ℝ) / (2 * 128 ^ 5 * (GlobalComplexity.scaleT p : ℝ)) ≤
          (levelCutoff K j : ℝ) := by
        unfold levelCutoff
        split_ifs with hj_le
        · exact GlobalComplexity.cutoffD_ge_level (by omega)
            (le_trans (T_scale_mono hj_le) hTH)
        · have hp_eq : p = H := by omega
          rw [hp_eq]
          exact GlobalComplexity.cutoffD_ge_bottom hTH
      have hD_pos : (0 : ℝ) < (levelCutoff K j : ℝ) :=
        lt_of_lt_of_le (by
          have : (0 : ℝ) < (GlobalComplexity.scaleT p : ℝ) :=
            Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos p)
          positivity) hD_lb
      have hpool_ub : ordPoolPot K j G_ph ≤
          601 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT p : ℝ) := by
        unfold ordPoolPot
        simp only [hnot1, ↓reduceIte]
        have h1 : min (G_ph.numEdges : ℝ) (500 * GlobalComplexity.budgetA K p) ≤
            500 * GlobalComplexity.budgetA K p := min_le_right _ _
        have h2 : (∑ l : Fin K, ((min (G_ph.titleDeg l) (GlobalComplexity.cutoffD K p) : ℕ) : ℝ)) ≤
            (K : ℝ) * (GlobalComplexity.cutoffD K p : ℕ) := by
          calc _ ≤ ∑ _l : Fin K, ((GlobalComplexity.cutoffD K p : ℕ) : ℝ) :=
                Finset.sum_le_sum fun l _ => Nat.cast_le.mpr (min_le_right _ _)
            _ = (K : ℝ) * (GlobalComplexity.cutoffD K p : ℕ) := by simp
        have h3 : (∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph
              (GlobalComplexity.cutoffD K p) i) (100 * K / GlobalComplexity.scaleT p) : ℕ) : ℝ)) ≤
            (K : ℝ) * ((100 * K / GlobalComplexity.scaleT p : ℕ) : ℝ) := by
          calc _ ≤ ∑ _i : Fin K, ((100 * K / GlobalComplexity.scaleT p : ℕ) : ℝ) :=
                Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (min_le_right _ _)
            _ = (K : ℝ) * ((100 * K / GlobalComplexity.scaleT p : ℕ) : ℝ) := by simp
        exact le_trans (add_le_add (add_le_add h1 h2) h3) (GlobalComplexity.public_budget_le le_rfl)
      unfold GlobalComplexity.ordCountConst
      rw [div_le_iff₀ (mul_pos hc_ord hD_pos)]
      have hcD' : c_ord * ((K : ℝ) / (2 * 128 ^ 5 * (GlobalComplexity.scaleT p : ℝ))) ≤
          c_ord * (levelCutoff K j : ℝ) :=
        mul_le_mul_of_nonneg_left hD_lb hc_ord.le
      have hTp_pos : (0 : ℝ) < (GlobalComplexity.scaleT p : ℝ) :=
        Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos p)
      have hexp : 1202 * 128 ^ 5 / c_ord * (K : ℝ) *
          (c_ord * ((K : ℝ) / (2 * 128 ^ 5 * (GlobalComplexity.scaleT p : ℝ)))) =
          601 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT p : ℝ) := by
        field_simp; ring
      have hnn : 0 ≤ 1202 * 128 ^ 5 / c_ord * (K : ℝ) := by positivity
      calc ordPoolPot K j G_ph
          ≤ 601 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT p : ℝ) := hpool_ub
        _ = 1202 * 128 ^ 5 / c_ord * (K : ℝ) *
              (c_ord * ((K : ℝ) / (2 * 128 ^ 5 * (GlobalComplexity.scaleT p : ℝ)))) := hexp.symm
        _ ≤ 1202 * 128 ^ 5 / c_ord * (K : ℝ) * (c_ord * (levelCutoff K j : ℝ)) :=
            mul_le_mul_of_nonneg_left hcD' hnn
  -- 4. Private prices: `potPriv ≤ 800 * C_w * K^3`
  have h_priv :
      ∑ j ∈ Finset.Icc 1 (H + 1),
        (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K j) (G_ph.titleDeg l)) *
          GlobalComplexity.trialW C_w K j ≤
      800 * C_w * (K : ℝ) ^ 3 := by
    refine GlobalComplexity.private_payment_charge_le hCw K H _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    set d := levelCutoff K j
    have hd1 : 1 ≤ d := one_le_levelCutoff_of_cutoff hK_num hj.2
    have hdK : d ≤ K := levelCutoff_le_of_cutoff K j
    have hdj : (K : ℝ) / (2 * (GlobalComplexity.scaleT j : ℝ)) ≤ (d : ℝ) := by
      dsimp [d]
      unfold levelCutoff
      split_ifs with hj_le
      · exact GlobalComplexity.half_le_cutoffD (le_trans (T_scale_mono hj_le) hTH)
      · refine le_trans ?_ (GlobalComplexity.half_le_cutoffD hTH)
        have hleT : (GlobalComplexity.scaleT H : ℝ) ≤ (GlobalComplexity.scaleT j : ℝ) :=
          Nat.cast_le.mpr (T_scale_mono (by omega))
        have hTH_pos : (0 : ℝ) < (GlobalComplexity.scaleT H : ℝ) :=
          Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos H)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity) (by linarith)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hTj_pos : (0 : ℝ) < (GlobalComplexity.scaleT j : ℝ) :=
      Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos j)
    have hratio : (K : ℝ) / (d : ℝ) ≤ 2 * (GlobalComplexity.scaleT j : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      rw [div_le_iff₀ (by positivity)] at hdj
      linarith
    have hlog : Real.log ((K : ℝ) / (d : ℝ)) ≤ 1 + 25 * (j : ℝ) :=
      le_trans (Real.log_le_log (by positivity) hratio)
        (GlobalComplexity.log_two_mul_scaleT_le j)
    have htitle_ub : ∀ l : Fin K,
        titleHarmonicPot d (G_ph.titleDeg l) ≤ 2 + Real.log ((K : ℝ) / (d : ℝ)) := by
      intro l
      have hdeg_le : G_ph.titleDeg l ≤ K := by
        simpa using GlobalComplexity.titleDeg_le_card G_ph l
      calc titleHarmonicPot d (G_ph.titleDeg l)
          ≤ titleHarmonicPot d K := titleHarmonicPot_mono d hdeg_le
        _ = (if d ≤ K then (1 : ℝ) else 0) + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) := rfl
        _ ≤ 1 + (1 + Real.log ((K : ℝ) / (d : ℝ))) := by
            simp only [hdK, ↓reduceIte]
            linarith [harmonic_Icc_le_one_add_log hd1 hdK]
        _ = 2 + Real.log ((K : ℝ) / (d : ℝ)) := by ring
    calc 8 * ∑ l : Fin K, titleHarmonicPot d (G_ph.titleDeg l)
        ≤ 8 * ∑ _l : Fin K, (2 + Real.log ((K : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => htitle_ub l) (by norm_num)
      _ = 8 * (K : ℝ) * (2 + Real.log ((K : ℝ) / (d : ℝ))) := by simp; ring
      _ ≤ 8 * (K : ℝ) * (3 + 25 * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 200 * (K : ℝ) * (1 + (j : ℝ)) := by
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
  -- 5. Local stopping events: `potStop ≤ 12 * C_w * K^3`
  have h_stop :
      ∑ j ∈ Finset.Icc 1 (H + 1),
        (stopPotCount K j G_ph : ℝ) * GlobalComplexity.trialW C_w K j ≤
      12 * C_w * (K : ℝ) ^ 3 := by
    have h6 := GlobalComplexity.sum_mul_trialW_le_of_le hCw (C := 6) (by norm_num) K H
      (fun j => (stopPotCount K j G_ph : ℝ)) fun j _ => by
        have hne : Nonempty (Fin K ⊕ Fin K) := ⟨Sum.inl ⟨0, by omega⟩⟩
        have hcc1 : 1 ≤ Nat.card
            (GlobalComplexity.heavyGraph G_ph (GlobalComplexity.cutoffD K j)).ConnectedComponent :=
          GlobalComplexity.one_le_card_cc _
        have hmin1 : 1 ≤ min (2 * K) (Nat.card
            (GlobalComplexity.heavyGraph G_ph (GlobalComplexity.cutoffD K j)).ConnectedComponent) :=
          le_min (by omega) hcc1
        have hc1 : (Finset.univ.filter (fun l : Fin K =>
            GlobalComplexity.cutoffD K j ≤ G_ph.titleDeg l)).card ≤ K := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _
        have hc2 : (Finset.univ.filter (fun i : Fin K =>
            1 < GlobalComplexity.heavyDeg G_ph (GlobalComplexity.cutoffD K j) i)).card ≤ K := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _
        have hc3 : (Finset.univ.filter (fun i : Fin K =>
            0 < GlobalComplexity.heavyDeg G_ph (GlobalComplexity.cutoffD K j) i)).card ≤ K := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _
        have hc5 : (Finset.univ.filter (fun i : Fin K =>
            100 * K / GlobalComplexity.scaleT j <
              GlobalComplexity.heavyDeg G_ph (GlobalComplexity.cutoffD K j) i)).card ≤ K := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _
        have hc6 : (if 500 * GlobalComplexity.budgetA K j < (G_ph.numEdges : ℝ) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have htot : stopPotCount K j G_ph ≤ 6 * K := by
          unfold stopPotCount
          dsimp only
          omega
        exact_mod_cast htot
    linarith
  -- 6. Cumulative-loss stops: `potLoss ≤ 2 * C_w * K^3`
  have h_loss :
      ∑ j ∈ Finset.Icc 1 (H + 1),
        ((G_ph.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
          GlobalComplexity.trialW C_w K j ≤
      2 * C_w * (K : ℝ) ^ 3 := by
    have he_le : (G_ph.numEdges : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : G_ph.numEdges ≤ K ^ 2 := by
        rw [embedToPhase_numEdges]
        calc G.edges.card ≤ Fintype.card (Fin u × Fin u) := Finset.card_le_univ _
          _ = u * u := by simp
          _ ≤ K * K := Nat.mul_le_mul hu hu
          _ = K ^ 2 := (sq K).symm
      exact_mod_cast this
    have hquot : (G_ph.numEdges : ℝ) / GlobalComplexity.budgetA K H ≤ (K : ℝ) := by
      unfold GlobalComplexity.budgetA
      have hTH_pos : (0 : ℝ) < (GlobalComplexity.scaleT H : ℝ) :=
        Nat.cast_pos.mpr (GlobalComplexity.scaleT_pos H)
      have hTH_r : (GlobalComplexity.scaleT H : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hTH
      calc (G_ph.numEdges : ℝ) / ((K : ℝ) ^ 2 / (GlobalComplexity.scaleT H : ℝ))
          ≤ (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 / (GlobalComplexity.scaleT H : ℝ)) :=
            div_le_div_of_nonneg_right he_le (by positivity)
        _ = (GlobalComplexity.scaleT H : ℝ) := by field_simp
        _ ≤ (K : ℝ) := hTH_r
    have h1 := GlobalComplexity.sum_mul_trialW_le_of_le hCw (C := 1) (by norm_num) K H
      (fun _ => (G_ph.numEdges : ℝ) / GlobalComplexity.budgetA K H)
      (fun _ _ => by simpa using hquot)
    linarith
  -- 7 & 8. Sparse bottom: `potSparse ≤ (3 + 502 / c_sp) * C_w * K^3`
  have h_sparse :
      (((∑ l : Fin K, (natLogHalfPot (G_ph.titleDeg l) : ℝ)) +
        min (G_ph.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
          (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
        sparseSmallPot c_sp K G_ph.numEdges)) *
        GlobalComplexity.trialW C_w K (H + 1) ≤
      (3 + 502 / c_sp) * C_w * (K : ℝ) ^ 3 := by
    refine GlobalComplexity.sparse_charge_le hCw hc_sp hK1 _ _ _ ?_ ?_ ?_
    · have hsum_nat : ∑ l : Fin K, natLogHalfPot (G_ph.titleDeg l) ≤ K * (Nat.log 2 K + 1) := by
        calc ∑ l : Fin K, natLogHalfPot (G_ph.titleDeg l)
            ≤ ∑ _l : Fin K, natLogHalfPot K := Finset.sum_le_sum fun l _ =>
                natLogHalfPot_mono (by simpa using GlobalComplexity.titleDeg_le_card G_ph l)
          _ = K * (Nat.log 2 K + 1) := by
              unfold natLogHalfPot
              have hKne : K ≠ 0 := by omega
              simp [hKne]
      exact_mod_cast hsum_nat
    · have hm1 : (1 : ℝ) ≤ (GlobalComplexity.stockM K H : ℝ) := by
        have : 1 ≤ GlobalComplexity.stockM K H := by
          unfold GlobalComplexity.stockM
          exact (Nat.one_le_div_iff (GlobalComplexity.scaleT_pos H)).mpr (by omega)
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (GlobalComplexity.stockM K H : ℝ) := by linarith
      have hA := GlobalComplexity.budgetA_le_mul_stockM K H
      rw [div_le_iff₀ (mul_pos hc_sp hm_pos)]
      have hmin_le : min (G_ph.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) ≤
          500 * ((K : ℝ) * (GlobalComplexity.stockM K H : ℝ)) :=
        le_trans (min_le_right _ _) (by linarith)
      have hexp : 500 * (K : ℝ) / c_sp * (c_sp * (GlobalComplexity.stockM K H : ℝ)) =
          500 * ((K : ℝ) * (GlobalComplexity.stockM K H : ℝ)) := by
        field_simp
      linarith
    · unfold sparseSmallPot
      split_ifs with he0
      · have hlog2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      · have he_le : (G_ph.numEdges : ℝ) ≤ (K : ℝ) ^ 2 := by
          have : G_ph.numEdges ≤ K ^ 2 := by
            rw [embedToPhase_numEdges]
            calc G.edges.card ≤ Fintype.card (Fin u × Fin u) := Finset.card_le_univ _
              _ = u * u := by simp
              _ ≤ K * K := Nat.mul_le_mul hu hu
              _ = K ^ 2 := (sq K).symm
          exact_mod_cast this
        have he_pos : (0 : ℝ) < (G_ph.numEdges : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero he0)
        have hlog1 : Real.log (G_ph.numEdges : ℝ) ≤ 2 * Real.log (2 * (K : ℝ)) := by
          have h1 := Real.log_le_log he_pos he_le
          rw [Real.log_pow, Nat.cast_ofNat] at h1
          have h2 : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
            Real.log_le_log hKpos (by linarith)
          linarith
        have hdiv : (K : ℝ) * Real.log (G_ph.numEdges : ℝ) / c_sp ≤
            2 * (K : ℝ) * Real.log (2 * (K : ℝ)) / c_sp := by
          refine div_le_div_of_nonneg_right ?_ hc_sp.le
          nlinarith
        linarith
  unfold phasePotential phasePotentialConst
  dsimp only
  linarith

/-! ### Single-Step `PhaseLeafEvent` Drop & `PhaseProgressChain` Telescoping -/

private lemma card_sdiff_le_sub {α : Type*} [DecidableEq α] {B S' S : Finset α}
    (hsub : S' ⊆ S) (hB : B ⊆ S \ S') :
    S'.card + B.card ≤ S.card := by
  have hdisj : Disjoint S' B := by
    rw [Finset.disjoint_left]
    intro x hx' hxB
    exact (Finset.mem_sdiff.mp (hB hxB)).2 hx'
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset hsub (hB.trans Finset.sdiff_subset))

private lemma div_add_one_le_div {a b d : ℝ} (hd : 0 < d) (h : a + d ≤ b) :
    a / d + 1 ≤ b / d := by
  rw [div_add_one hd.ne', div_le_div_iff_of_pos_right hd]
  exact h

private lemma readers_sdiff_card_le {K : ℕ} {G' G : BipOpenGraph (Fin K) (Fin K)}
    (hsub : G'.edges ⊆ G.edges) {B : Finset (Fin K × Fin K)}
    (hB : B ⊆ G.edges \ G'.edges) (l : Fin K) :
    G'.titleDeg l + (B.filter (fun e => e.2 = l)).card ≤ G.titleDeg l := by
  let Bl := B.filter (fun e => e.2 = l)
  have himg_sub : Bl.image Prod.fst ⊆ G.readers l \ G'.readers l := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨i', l'⟩, hmem, rfl⟩
    obtain ⟨hmemB, rfl⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hinG, hnotG'⟩ := Finset.mem_sdiff.mp (hB hmemB)
    exact Finset.mem_sdiff.mpr ⟨G.mem_readers.mpr hinG, fun h => hnotG' (G'.mem_readers.mp h)⟩
  have hcard_eq : (Bl.image Prod.fst).card = Bl.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => ?_
    exact Prod.ext hEq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
  unfold BipOpenGraph.titleDeg
  rw [← hcard_eq]
  exact card_sdiff_le_sub (fun i hi => G.mem_readers.mpr (hsub (G'.mem_readers.mp hi))) himg_sub

/-- **Single-Step `PhaseLeafEvent` Decrease**:
for every `K ≥ K_0_cutoff C_star`, any certified level-`j` event `PhaseLeafEvent` along
`G_post.edges ⊆ G_pre.edges` decreases `phasePotential` by at least `trialW C_w K j`. -/
theorem phasePotential_leaf_drop {C_star C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp0 : 0 < c_sp) (hc_sp1 : c_sp ≤ 1)
    {K u j : ℕ} (hK₀ : K_0_cutoff C_star ≤ K)
    (inPB inPT : Fin u ↪ Fin K)
    {G_pre G_post : BipOpenGraph (Fin u) (Fin u)}
    (hsub : G_post.edges ⊆ G_pre.edges)
    (hev : PhaseLeafEvent c_ord c_sp inPB inPT G_pre G_post j) :
    phasePotential C_w c_ord c_sp inPB inPT G_post + GlobalComplexity.trialW C_w K j ≤
      phasePotential C_w c_ord c_sp inPB inPT G_pre := by
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK₀
  have hK2 : 2 ≤ K := le_trans (by norm_num : 2 ≤ 25600 ^ 50) hK_num
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  set H := GlobalComplexity.levelsH K with hH_def
  set G_ph_pre := embedToPhase inPB inPT G_pre with hG_pre_def
  set G_ph_post := embedToPhase inPB inPT G_post with hG_post_def
  have hph_sub : G_ph_post.edges ⊆ G_ph_pre.edges := embedToPhase_mono inPB inPT hsub
  have hcert_mono : certPotential K G_post ≤ certPotential K G_pre :=
    certPotential_mono_edges K hsub
  have hw : ∀ r, 0 ≤ GlobalComplexity.trialW C_w K r :=
    fun r => GlobalComplexity.trialW_nonneg hCw K r
  -- All 7 non-div groups are individually monotone:
  have hm_cert :
      (2 * max 0 (Real.log (certPotential K G_post)) / Real.log (K : ℝ)) *
        GlobalComplexity.trialW C_w K 1 ≤
      (2 * max 0 (Real.log (certPotential K G_pre)) / Real.log (K : ℝ)) *
        GlobalComplexity.trialW C_w K 1 := by
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (hw 1)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (max_zero_log_mono (certPotential_nonneg K G_post) hcert_mono) (by norm_num)) hlogK.le
  have hm_ord_term : ∀ r,
      (ordPoolPot K r G_ph_post / (c_ord * (levelCutoff K r : ℝ))) *
        GlobalComplexity.trialW C_w K r ≤
      (ordPoolPot K r G_ph_pre / (c_ord * (levelCutoff K r : ℝ))) *
        GlobalComplexity.trialW C_w K r := fun r =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (ordPoolPot_mono K r hph_sub) (by positivity)) (hw r)
  have hm_ord :
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (ordPoolPot K r G_ph_post / (c_ord * (levelCutoff K r : ℝ))) *
          GlobalComplexity.trialW C_w K r ≤
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (ordPoolPot K r G_ph_pre / (c_ord * (levelCutoff K r : ℝ))) *
          GlobalComplexity.trialW C_w K r :=
    Finset.sum_le_sum fun r _ => hm_ord_term r
  have hm_priv_term : ∀ r,
      (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K r) (G_ph_post.titleDeg l)) *
        GlobalComplexity.trialW C_w K r ≤
      (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K r) (G_ph_pre.titleDeg l)) *
        GlobalComplexity.trialW C_w K r := fun r =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ =>
        titleHarmonicPot_mono _ (GlobalComplexity.titleDeg_le_of_subset hph_sub l))
      (by norm_num)) (hw r)
  have hm_priv :
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K r) (G_ph_post.titleDeg l)) *
          GlobalComplexity.trialW C_w K r ≤
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (8 * ∑ l : Fin K, titleHarmonicPot (levelCutoff K r) (G_ph_pre.titleDeg l)) *
          GlobalComplexity.trialW C_w K r :=
    Finset.sum_le_sum fun r _ => hm_priv_term r
  have hm_stop_term : ∀ r,
      (stopPotCount K r G_ph_post : ℝ) * GlobalComplexity.trialW C_w K r ≤
      (stopPotCount K r G_ph_pre : ℝ) * GlobalComplexity.trialW C_w K r := fun r =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stopPotCount_mono K r hph_sub)) (hw r)
  have hm_stop :
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (stopPotCount K r G_ph_post : ℝ) * GlobalComplexity.trialW C_w K r ≤
      ∑ r ∈ Finset.Icc 1 (H + 1),
        (stopPotCount K r G_ph_pre : ℝ) * GlobalComplexity.trialW C_w K r :=
    Finset.sum_le_sum fun r _ => hm_stop_term r
  have he_mono : (G_ph_post.numEdges : ℝ) ≤ (G_ph_pre.numEdges : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hph_sub)
  have hm_loss_term : ∀ r,
      ((G_ph_post.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
        GlobalComplexity.trialW C_w K r ≤
      ((G_ph_pre.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
        GlobalComplexity.trialW C_w K r := fun r =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he_mono (by unfold GlobalComplexity.budgetA; positivity)) (hw r)
  have hm_loss :
      ∑ r ∈ Finset.Icc 1 (H + 1),
        ((G_ph_post.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
          GlobalComplexity.trialW C_w K r ≤
      ∑ r ∈ Finset.Icc 1 (H + 1),
        ((G_ph_pre.numEdges : ℝ) / GlobalComplexity.budgetA K H) *
          GlobalComplexity.trialW C_w K r :=
    Finset.sum_le_sum fun r _ => hm_loss_term r
  have hm_sp_half : ∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ) ≤
      ∑ l : Fin K, (natLogHalfPot (G_ph_pre.titleDeg l) : ℝ) :=
    Finset.sum_le_sum fun l _ =>
      Nat.cast_le.mpr (natLogHalfPot_mono (GlobalComplexity.titleDeg_le_of_subset hph_sub l))
  have hm_sp_big :
      min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
        (c_sp * (GlobalComplexity.stockM K H : ℝ)) ≤
      min (G_ph_pre.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
        (c_sp * (GlobalComplexity.stockM K H : ℝ)) :=
    div_le_div_of_nonneg_right (min_le_min_right _ he_mono) (by positivity)
  have hm_sp_small : sparseSmallPot c_sp K G_ph_post.numEdges ≤
      sparseSmallPot c_sp K G_ph_pre.numEdges :=
    sparseSmallPot_mono hc_sp0 K (Finset.card_le_card hph_sub)
  have hm_sparse :
      (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
        min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
          (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
        sparseSmallPot c_sp K G_ph_post.numEdges)) *
        GlobalComplexity.trialW C_w K (H + 1) ≤
      (((∑ l : Fin K, (natLogHalfPot (G_ph_pre.titleDeg l) : ℝ)) +
        min (G_ph_pre.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
          (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
        sparseSmallPot c_sp K G_ph_pre.numEdges)) *
        GlobalComplexity.trialW C_w K (H + 1) :=
    mul_le_mul_of_nonneg_right (add_le_add (add_le_add hm_sp_half hm_sp_big) hm_sp_small) (hw _)
  -- Helper to lift a single-level drop in a `Finset.Icc 1 (H + 1)` sum:
  have sum_drop : ∀ (f_post f_pre : ℕ → ℝ) (r₀ : ℕ),
      r₀ ∈ Finset.Icc 1 (H + 1) →
      (∀ r, f_post r ≤ f_pre r) →
      f_post r₀ + GlobalComplexity.trialW C_w K r₀ ≤ f_pre r₀ →
      (∑ r ∈ Finset.Icc 1 (H + 1), f_post r) + GlobalComplexity.trialW C_w K r₀ ≤
        ∑ r ∈ Finset.Icc 1 (H + 1), f_pre r := by
    intro f_post f_pre r₀ hr₀ hall hdrop
    rw [← Finset.add_sum_erase _ _ hr₀, ← Finset.add_sum_erase _ _ hr₀]
    have hrest : ∑ r ∈ (Finset.Icc 1 (H + 1)).erase r₀, f_post r ≤
        ∑ r ∈ (Finset.Icc 1 (H + 1)).erase r₀, f_pre r :=
      Finset.sum_le_sum fun r _ => hall r
    linarith
  cases hev with
  | ordinaryBatch1 B hB hsize =>
      have h1H : 1 ≤ GlobalComplexity.levelsH K := le_max_left 1 _
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (H + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hlev1 : levelCutoff K 1 = GlobalComplexity.cutoffD K 1 := by
        simp [levelCutoff, h1H]
      have hd1_pos : (0 : ℝ) < (levelCutoff K 1 : ℝ) :=
        Nat.cast_pos.mpr (one_le_levelCutoff_of_cutoff hK_num (by omega))
      have hcard := card_sdiff_le_sub hph_sub hB
      have hpool : ordPoolPot K 1 G_ph_post + c_ord * (levelCutoff K 1 : ℝ) ≤
          ordPoolPot K 1 G_ph_pre := by
        simp only [ordPoolPot, le_refl, ↓reduceIte, hlev1]
        have hcast : (G_ph_post.numEdges : ℝ) + (B.card : ℝ) ≤ (G_ph_pre.numEdges : ℝ) := by
          exact_mod_cast hcard
        linarith
      have hdiv_drop : ordPoolPot K 1 G_ph_post / (c_ord * (levelCutoff K 1 : ℝ)) + 1 ≤
          ordPoolPot K 1 G_ph_pre / (c_ord * (levelCutoff K 1 : ℝ)) :=
        div_add_one_le_div (mul_pos hc_ord hd1_pos) hpool
      have hterm_drop := mul_le_mul_of_nonneg_right hdiv_drop (hw 1)
      rw [add_mul, one_mul] at hterm_drop
      have hsum := sum_drop _ _ 1 h1_mem hm_ord_term hterm_drop
      unfold phasePotential; dsimp only; linarith
  | @ordinaryBatchDense j B hj2 hjH hB hsize helig =>
      have hj_mem : j ∈ Finset.Icc 1 (H + 1) := Finset.mem_Icc.mpr ⟨by omega, hjH⟩
      have hnot1 : ¬ (j ≤ 1) := by omega
      have hDj_pos : (0 : ℝ) < (levelCutoff K j : ℝ) :=
        Nat.cast_pos.mpr (one_le_levelCutoff_of_cutoff hK_num hjH)
      let p := j - 1
      let d_p := GlobalComplexity.cutoffD K p
      let θ_p := 100 * K / GlobalComplexity.scaleT p
      have hpool : ordPoolPot K j G_ph_post + (B.card : ℝ) ≤ ordPoolPot K j G_ph_pre := by
        unfold ordPoolPot
        simp only [hnot1, ↓reduceIte]
        rcases helig with hgen | henc
        · have hcard := card_sdiff_le_sub hph_sub hB
          have hpost_le : (G_ph_post.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K p :=
            he_mono.trans hgen
          rw [min_eq_left hpost_le, min_eq_left hgen]
          have hcast : (G_ph_post.numEdges : ℝ) + (B.card : ℝ) ≤ (G_ph_pre.numEdges : ℝ) := by
            exact_mod_cast hcard
          have hs1 : ∑ l : Fin K, ((min (G_ph_post.titleDeg l) d_p : ℕ) : ℝ) ≤
              ∑ l : Fin K, ((min (G_ph_pre.titleDeg l) d_p : ℕ) : ℝ) :=
            Finset.sum_le_sum fun l _ => Nat.cast_le.mpr
              (min_le_min_right _ (GlobalComplexity.titleDeg_le_of_subset hph_sub l))
          have hs2 : ∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph_post d_p i) θ_p : ℕ) : ℝ) ≤
              ∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph_pre d_p i) θ_p : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ => Nat.cast_le.mpr
              (min_le_min_right _ (GlobalComplexity.heavyDeg_le_of_subset hph_sub _ i))
          linarith
        · let B_light := B.filter (fun e => G_ph_pre.titleDeg e.2 < d_p)
          let B_heavy := B.filter (fun e => d_p ≤ G_ph_pre.titleDeg e.2)
          have hB_split : B.card = B_light.card + B_heavy.card := by
            rw [add_comm]
            have h := Finset.card_filter_add_card_filter_not
              (s := B) (fun e : Fin K × Fin K => d_p ≤ G_ph_pre.titleDeg e.2)
            have hnot_eq : B.filter (fun e => ¬ d_p ≤ G_ph_pre.titleDeg e.2) = B_light := by
              ext e; simp [B_light]
            rw [hnot_eq] at h
            exact h.symm
          have hlight_drop :
              (∑ l : Fin K, min (G_ph_post.titleDeg l) d_p) + B_light.card ≤
                ∑ l : Fin K, min (G_ph_pre.titleDeg l) d_p := by
            have hfib : B_light.card =
                ∑ l : Fin K, (B_light.filter (fun e => e.2 = l)).card :=
              Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
                (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            rw [hfib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun l _ => ?_
            by_cases hne : (B_light.filter (fun e => e.2 = l)).Nonempty
            · obtain ⟨e₀, he₀⟩ := hne
              obtain ⟨he₀_light, rfl⟩ := Finset.mem_filter.mp he₀
              have hlt : G_ph_pre.titleDeg e₀.2 < d_p := (Finset.mem_filter.mp he₀_light).2
              have hpost_lt : G_ph_post.titleDeg e₀.2 < d_p :=
                lt_of_le_of_lt (GlobalComplexity.titleDeg_le_of_subset hph_sub _) hlt
              rw [min_eq_left hpost_lt.le, min_eq_left hlt.le]
              exact readers_sdiff_card_le hph_sub (Finset.filter_subset _ B |>.trans hB) e₀.2
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, add_zero]
              exact min_le_min_right _ (GlobalComplexity.titleDeg_le_of_subset hph_sub l)
          have hheavy_drop :
              (∑ i : Fin K, min (GlobalComplexity.heavyDeg G_ph_post d_p i) θ_p) + B_heavy.card ≤
                ∑ i : Fin K, min (GlobalComplexity.heavyDeg G_ph_pre d_p i) θ_p := by
            have hfib : B_heavy.card =
                ∑ i : Fin K, (B_heavy.filter (fun e => e.1 = i)).card :=
              Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
                (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            rw [hfib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            set Bi := B_heavy.filter (fun e => e.1 = i)
            by_cases hne : Bi.Nonempty
            · obtain ⟨e₀, he₀⟩ := hne
              obtain ⟨he₀_heavy, rfl⟩ := Finset.mem_filter.mp he₀
              obtain ⟨he₀_B, hd_le⟩ := Finset.mem_filter.mp he₀_heavy
              have he₀_edge : e₀ ∈ G_ph_pre.edges := (Finset.mem_sdiff.mp (hB he₀_B)).1
              have hdeg_le_θ : GlobalComplexity.heavyDeg G_ph_pre d_p e₀.1 ≤ θ_p :=
                GlobalComplexity.heavyDeg_le_of_not_isRetainedComp
                  (show (e₀.1, e₀.2) ∈ G_ph_pre.edges from he₀_edge) hd_le (henc e₀ he₀_B)
              have hpost_le_θ : GlobalComplexity.heavyDeg G_ph_post d_p e₀.1 ≤ θ_p :=
                le_trans (GlobalComplexity.heavyDeg_le_of_subset hph_sub _ _) hdeg_le_θ
              rw [min_eq_left hpost_le_θ, min_eq_left hdeg_le_θ]
              have himg_sub : Bi.image Prod.snd ⊆
                  GlobalComplexity.heavyNbrs G_ph_pre d_p e₀.1 \
                    GlobalComplexity.heavyNbrs G_ph_post d_p e₀.1 := by
                intro l hl
                rcases Finset.mem_image.mp hl with ⟨⟨i', l'⟩, hmem, rfl⟩
                obtain ⟨hmem_h, hEq_i⟩ := Finset.mem_filter.mp hmem
                dsimp only at hEq_i
                subst hEq_i
                obtain ⟨hmem_B, hheavy_l⟩ := Finset.mem_filter.mp hmem_h
                obtain ⟨hinG, hnotG'⟩ := Finset.mem_sdiff.mp (hB hmem_B)
                rw [Finset.mem_sdiff, GlobalComplexity.mem_heavyNbrs,
                  GlobalComplexity.mem_heavyNbrs]
                exact ⟨⟨hinG, hheavy_l⟩, fun h => hnotG' h.1⟩
              have hcard_img : (Bi.image Prod.snd).card = Bi.card := by
                refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hEq => ?_
                have hi₁ : x₁.1 = e₀.1 := (Finset.mem_filter.mp hx₁).2
                have hi₂ : x₂.1 = e₀.1 := (Finset.mem_filter.mp hx₂).2
                exact Prod.ext (hi₁.trans hi₂.symm) hEq
              unfold GlobalComplexity.heavyDeg
              rw [← hcard_img]
              exact card_sdiff_le_sub
                (GlobalComplexity.heavyNbrs_subset_of_subset hph_sub d_p e₀.1) himg_sub
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, add_zero]
              exact min_le_min_right _ (GlobalComplexity.heavyDeg_le_of_subset hph_sub _ i)
          have hmin_e : min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K p) ≤
              min (G_ph_pre.numEdges : ℝ) (500 * GlobalComplexity.budgetA K p) :=
            min_le_min_right _ he_mono
          have hl_r : (∑ l : Fin K, ((min (G_ph_post.titleDeg l) d_p : ℕ) : ℝ)) + (B_light.card : ℝ) ≤
              ∑ l : Fin K, ((min (G_ph_pre.titleDeg l) d_p : ℕ) : ℝ) := by
            exact_mod_cast hlight_drop
          have hh_r : (∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph_post d_p i) θ_p : ℕ) : ℝ)) +
              (B_heavy.card : ℝ) ≤
              ∑ i : Fin K, ((min (GlobalComplexity.heavyDeg G_ph_pre d_p i) θ_p : ℕ) : ℝ) := by
            exact_mod_cast hheavy_drop
          have hB_r : (B.card : ℝ) = (B_light.card : ℝ) + (B_heavy.card : ℝ) := by
            exact_mod_cast hB_split
          linarith
      have hdiv_drop : ordPoolPot K j G_ph_post / (c_ord * (levelCutoff K j : ℝ)) + 1 ≤
          ordPoolPot K j G_ph_pre / (c_ord * (levelCutoff K j : ℝ)) :=
        div_add_one_le_div (mul_pos hc_ord hDj_pos) (by linarith)
      have hterm_drop := mul_le_mul_of_nonneg_right hdiv_drop (hw j)
      rw [add_mul, one_mul] at hterm_drop
      have hsum := sum_drop _ _ j hj_mem hm_ord_term hterm_drop
      unfold phasePotential; dsimp only; linarith
  | certDrop hlow hdrop =>
      have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
      have hpost_pos : 0 < certPotential K G_post := lt_of_lt_of_le zero_lt_one hlow
      have hlog_post_nn : 0 ≤ Real.log (certPotential K G_post) := Real.log_nonneg hlow
      have hpre_ge : 1 ≤ certPotential K G_pre := by
        have h1 : 1 ≤ Real.sqrt (K : ℝ) := by
          rw [Real.le_sqrt zero_le_one hKpos.le]; linarith
        exact le_trans (by nlinarith) hdrop
      have hlog_pre_nn : 0 ≤ Real.log (certPotential K G_pre) := Real.log_nonneg hpre_ge
      have hlog_step : (1 / 2 : ℝ) * Real.log (K : ℝ) + Real.log (certPotential K G_post) ≤
          Real.log (certPotential K G_pre) := by
        have h1 := Real.log_le_log (mul_pos hsqrt_pos hpost_pos) hdrop
        rw [Real.log_mul hsqrt_pos.ne' hpost_pos.ne', Real.log_sqrt hKpos.le] at h1
        linarith
      have hquot_drop :
          2 * max 0 (Real.log (certPotential K G_post)) / Real.log (K : ℝ) + 1 ≤
            2 * max 0 (Real.log (certPotential K G_pre)) / Real.log (K : ℝ) := by
        rw [max_eq_right hlog_post_nn, max_eq_right hlog_pre_nn]
        exact div_add_one_le_div hlogK_pos (by linarith)
      have hterm_drop := mul_le_mul_of_nonneg_right hquot_drop (hw 1)
      rw [add_mul, one_mul] at hterm_drop
      unfold phasePotential; dsimp only; linarith
  | @privatePrice j B hj1 hjH hB hheavy hwt =>
      have hj_mem : j ∈ Finset.Icc 1 (H + 1) := Finset.mem_Icc.mpr ⟨hj1, hjH⟩
      set d := levelCutoff K j
      have hd1 : 1 ≤ d := one_le_levelCutoff_of_cutoff hK_num hjH
      have hwt_fib : ∑ e ∈ B, G_ph_pre.edgeWeight e =
          ∑ l : Fin K, (((B.filter (fun e => e.2 = l)).card : ℝ) / (G_ph_pre.titleDeg l : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        calc ∑ e ∈ B.filter (fun e => e.2 = l), G_ph_pre.edgeWeight e
            = ∑ _e ∈ B.filter (fun e => e.2 = l), (1 / (G_ph_pre.titleDeg l : ℝ)) := by
              refine Finset.sum_congr rfl fun e he => ?_
              unfold BipOpenGraph.edgeWeight
              rw [(Finset.mem_filter.mp he).2]
          _ = ((B.filter (fun e => e.2 = l)).card : ℝ) / (G_ph_pre.titleDeg l : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hharm_drop : ∀ l : Fin K,
          titleHarmonicPot d (G_ph_post.titleDeg l) +
            ((B.filter (fun e => e.2 = l)).card : ℝ) / (G_ph_pre.titleDeg l : ℝ) ≤
            titleHarmonicPot d (G_ph_pre.titleDeg l) := by
        intro l
        set b_l := (B.filter (fun e => e.2 = l)).card
        set D_pre := G_ph_pre.titleDeg l
        set D_post := G_ph_post.titleDeg l
        have hdeg_step : D_post + b_l ≤ D_pre := readers_sdiff_card_le hph_sub hB l
        rcases eq_or_lt_of_le (Nat.zero_le b_l) with hb0 | hb_pos
        · rw [← hb0, Nat.cast_zero, zero_div, add_zero]
          exact titleHarmonicPot_mono d (by omega)
        · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hb_pos
          obtain ⟨he₀_B, rfl⟩ := Finset.mem_filter.mp he₀
          have hd_pre : d ≤ D_pre := hheavy e₀ he₀_B
          by_cases hd_post : d ≤ D_post
          · unfold titleHarmonicPot
            simp only [hd_post, hd_pre, ↓reduceIte]
            have hIoc_sub : Finset.Ioc (D_pre - b_l) D_pre ⊆
                Finset.Icc d D_pre \ Finset.Icc d D_post := by
              intro r hr
              rw [Finset.mem_Ioc] at hr
              rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
              exact ⟨⟨by omega, hr.2⟩, by omega⟩
            have hpost_sub : Finset.Icc d D_post ⊆ Finset.Icc d D_pre :=
              Finset.Icc_subset_Icc_right (by omega)
            have hsplit_sum : ∑ r ∈ Finset.Icc d D_pre, (1 : ℝ) / (r : ℝ) =
                (∑ r ∈ Finset.Icc d D_post, (1 : ℝ) / (r : ℝ)) +
                (∑ r ∈ Finset.Icc d D_pre \ Finset.Icc d D_post, (1 : ℝ) / (r : ℝ)) := by
              rw [add_comm, Finset.sum_sdiff hpost_sub]
            have hdiv_le : (b_l : ℝ) / (D_pre : ℝ) ≤
                ∑ r ∈ Finset.Icc d D_pre \ Finset.Icc d D_post, (1 : ℝ) / (r : ℝ) :=
              le_trans (div_le_harmonic_Ioc (by omega))
                (Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub (fun _ _ _ => by positivity))
            linarith
          · unfold titleHarmonicPot
            have hemp : Finset.Icc d D_post = ∅ :=
              Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hd_post)
            simp only [hd_post, hd_pre, ↓reduceIte, hemp, Finset.sum_empty, add_zero]
            have hD_pos : (0 : ℝ) < (D_pre : ℝ) := Nat.cast_pos.mpr (le_trans hd1 hd_pre)
            have hb_le_one : (b_l : ℝ) / (D_pre : ℝ) ≤ 1 :=
              (div_le_one hD_pos).mpr (Nat.cast_le.mpr (by omega))
            have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc d D_pre, (1 : ℝ) / (r : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
      have hsum_harm := Finset.sum_le_sum (s := Finset.univ) fun l _ => hharm_drop l
      rw [Finset.sum_add_distrib, ← hwt_fib] at hsum_harm
      have h8 : (8 * ∑ l : Fin K, titleHarmonicPot d (G_ph_post.titleDeg l)) + 1 ≤
          8 * ∑ l : Fin K, titleHarmonicPot d (G_ph_pre.titleDeg l) := by
        linarith
      have hterm_drop := mul_le_mul_of_nonneg_right h8 (hw j)
      rw [add_mul, one_mul] at hterm_drop
      have hsum := sum_drop _ _ j hj_mem hm_priv_term hterm_drop
      unfold phasePotential; dsimp only; linarith
  | @levelStop j hj1 hjH hstop =>
      have hj_mem : j ∈ Finset.Icc 1 (H + 1) := Finset.mem_Icc.mpr ⟨hj1, hjH⟩
      have hstrict : stopPotCount K j G_ph_post + 1 ≤ stopPotCount K j G_ph_pre := by
        unfold stopPotCount
        dsimp only
        unfold IsLevelStopStep at hstop
        dsimp only at hstop
        rw [← hG_pre_def, ← hG_post_def] at hstop
        set d := GlobalComplexity.cutoffD K j
        set θ := 100 * K / GlobalComplexity.scaleT j
        set N := 500 * GlobalComplexity.budgetA K j
        have m1 : (Finset.univ.filter (fun l : Fin K => d ≤ G_ph_post.titleDeg l)).card ≤
            (Finset.univ.filter (fun l : Fin K => d ≤ G_ph_pre.titleDeg l)).card :=
          Finset.card_le_card fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l,
            (Finset.mem_filter.mp hl).2.trans (GlobalComplexity.titleDeg_le_of_subset hph_sub l)⟩
        have m2 : (Finset.univ.filter (fun i : Fin K =>
              1 < GlobalComplexity.heavyDeg G_ph_post d i)).card ≤
            (Finset.univ.filter (fun i : Fin K =>
              1 < GlobalComplexity.heavyDeg G_ph_pre d i)).card :=
          Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans_le
              (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i)⟩
        have m3 : (Finset.univ.filter (fun i : Fin K =>
              0 < GlobalComplexity.heavyDeg G_ph_post d i)).card ≤
            (Finset.univ.filter (fun i : Fin K =>
              0 < GlobalComplexity.heavyDeg G_ph_pre d i)).card :=
          Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans_le
              (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i)⟩
        have hcc_mono : Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent ≤
            Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent :=
          GlobalComplexity.card_cc_le_of_le (GlobalComplexity.heavyGraph_mono hph_sub d)
        have hV : Nat.card (Fin K ⊕ Fin K) = 2 * K := by
          simp [Nat.card_eq_fintype_card]
          ring
        have hcc_post_ub :
            Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent ≤ 2 * K :=
          le_trans (GlobalComplexity.card_cc_le_card _) hV.le
        have hcc_pre_ub :
            Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent ≤ 2 * K :=
          le_trans hcc_mono hcc_post_ub
        have m4 : 2 * K - min (2 * K)
              (Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent) ≤
            2 * K - min (2 * K)
              (Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent) := by
          rw [min_eq_right hcc_post_ub, min_eq_right hcc_pre_ub]
          omega
        have m5 : (Finset.univ.filter (fun i : Fin K =>
              θ < GlobalComplexity.heavyDeg G_ph_post d i)).card ≤
            (Finset.univ.filter (fun i : Fin K =>
              θ < GlobalComplexity.heavyDeg G_ph_pre d i)).card :=
          Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans_le
              (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i)⟩
        have m6 : (if N < (G_ph_post.numEdges : ℝ) then 1 else 0) ≤
            (if N < (G_ph_pre.numEdges : ℝ) then 1 else 0) := by
          split_ifs with ha hb
          · exact le_rfl
          · linarith
          · omega
          · exact le_rfl
        rcases hstop with ⟨l, hl1, hl2⟩ | ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩ |
            ⟨u_v, v_v, hr1, hr2⟩ | ⟨v_v, ⟨i, hr_pre, hθ_pre⟩, hnot_post⟩ | ⟨hN1, hN2⟩
        · have hs1 : (Finset.univ.filter (fun l' : Fin K => d ≤ G_ph_post.titleDeg l')).card <
              (Finset.univ.filter (fun l' : Fin K => d ≤ G_ph_pre.titleDeg l')).card := by
            refine Finset.card_lt_card ⟨fun l' hl' => Finset.mem_filter.mpr ⟨Finset.mem_univ l',
              (Finset.mem_filter.mp hl').2.trans
                (GlobalComplexity.titleDeg_le_of_subset hph_sub l')⟩, fun hrev => ?_⟩
            have := (Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl1⟩))).2
            omega
          omega
        · have hs2 : (Finset.univ.filter (fun i' : Fin K =>
                1 < GlobalComplexity.heavyDeg G_ph_post d i')).card <
              (Finset.univ.filter (fun i' : Fin K =>
                1 < GlobalComplexity.heavyDeg G_ph_pre d i')).card := by
            refine Finset.card_lt_card ⟨fun i' hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ i',
              (Finset.mem_filter.mp hi').2.trans_le
                (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i')⟩, fun hrev => ?_⟩
            have := (Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩))).2
            omega
          omega
        · have hs3 : (Finset.univ.filter (fun i' : Fin K =>
                0 < GlobalComplexity.heavyDeg G_ph_post d i')).card <
              (Finset.univ.filter (fun i' : Fin K =>
                0 < GlobalComplexity.heavyDeg G_ph_pre d i')).card := by
            refine Finset.card_lt_card ⟨fun i' hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ i',
              (Finset.mem_filter.mp hi').2.trans_le
                (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i')⟩, fun hrev => ?_⟩
            have := (Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩))).2
            omega
          omega
        · have hcc_lt : Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent <
              Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent :=
            GlobalComplexity.card_cc_lt_of_split
              (GlobalComplexity.heavyGraph_mono hph_sub d) hr1 hr2
          have hs4 : 2 * K - min (2 * K)
                (Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent) <
              2 * K - min (2 * K)
                (Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent) := by
            rw [min_eq_right hcc_post_ub, min_eq_right hcc_pre_ub]
            omega
          omega
        · by_cases hr_post : (GlobalComplexity.heavyGraph G_ph_post d).Reachable v_v (Sum.inl i)
          · have hθ_post : GlobalComplexity.heavyDeg G_ph_post d i ≤ θ := by
              by_contra hgt; push Not at hgt
              exact hnot_post ⟨i, hr_post, hgt⟩
            have hs5 : (Finset.univ.filter (fun i' : Fin K =>
                  θ < GlobalComplexity.heavyDeg G_ph_post d i')).card <
                (Finset.univ.filter (fun i' : Fin K =>
                  θ < GlobalComplexity.heavyDeg G_ph_pre d i')).card := by
              refine Finset.card_lt_card ⟨fun i' hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ i',
                (Finset.mem_filter.mp hi').2.trans_le
                  (GlobalComplexity.heavyDeg_le_of_subset hph_sub d i')⟩, fun hrev => ?_⟩
              have := (Finset.mem_filter.mp
                (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hθ_pre⟩))).2
              omega
            omega
          · have hcc_lt : Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent <
                Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent :=
              GlobalComplexity.card_cc_lt_of_split
                (GlobalComplexity.heavyGraph_mono hph_sub d) hr_pre hr_post
            have hs4 : 2 * K - min (2 * K)
                  (Nat.card (GlobalComplexity.heavyGraph G_ph_post d).ConnectedComponent) <
                2 * K - min (2 * K)
                  (Nat.card (GlobalComplexity.heavyGraph G_ph_pre d).ConnectedComponent) := by
              rw [min_eq_right hcc_post_ub, min_eq_right hcc_pre_ub]
              omega
            omega
        · have hs6a : (if N < (G_ph_post.numEdges : ℝ) then 1 else 0) = 0 :=
            ite_eq_right_iff.mpr fun hlt => False.elim ((not_lt.mpr hN2) hlt)
          have hs6b : (if N < (G_ph_pre.numEdges : ℝ) then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr fun hnot => False.elim (hnot hN1)
          omega
      have hstrict_r : (stopPotCount K j G_ph_post : ℝ) + 1 ≤ (stopPotCount K j G_ph_pre : ℝ) := by
        exact_mod_cast hstrict
      have hterm_drop := mul_le_mul_of_nonneg_right hstrict_r (hw j)
      rw [add_mul, one_mul] at hterm_drop
      have hsum := sum_drop _ _ j hj_mem hm_stop_term hterm_drop
      unfold phasePotential; dsimp only; linarith
  | @cumLossStop j hj1 hjH hloss =>
      have hj_mem : j ∈ Finset.Icc 1 (H + 1) := Finset.mem_Icc.mpr ⟨hj1, hjH⟩
      have hAH_pos : 0 < GlobalComplexity.budgetA K H := A_budget_pos hK1 H
      have hquot : (G_ph_post.numEdges : ℝ) / GlobalComplexity.budgetA K H + 1 ≤
          (G_ph_pre.numEdges : ℝ) / GlobalComplexity.budgetA K H :=
        div_add_one_le_div hAH_pos (by linarith)
      have hterm_drop := mul_le_mul_of_nonneg_right hquot (hw j)
      rw [add_mul, one_mul] at hterm_drop
      have hsum := sum_drop _ _ j hj_mem hm_loss_term hterm_drop
      unfold phasePotential; dsimp only; linarith
  | degreeHalving l₀ hd1 hhalf =>
      rw [← hG_pre_def] at hd1 hhalf
      rw [← hG_post_def] at hhalf
      have hl₀_drop : natLogHalfPot (G_ph_post.titleDeg l₀) + 1 ≤
          natLogHalfPot (G_ph_pre.titleDeg l₀) := by
        unfold natLogHalfPot
        have hpre_ne : G_ph_pre.titleDeg l₀ ≠ 0 := by omega
        split_ifs with hpost0
        · omega
        · have hlog_mul : Nat.log 2 (2 * G_ph_post.titleDeg l₀) =
              Nat.log 2 (G_ph_post.titleDeg l₀) + 1 := by
            rw [mul_comm]
            exact @Nat.log_mul_base 2 (G_ph_post.titleDeg l₀) (by norm_num) hpost0
          have hlog_le : Nat.log 2 (2 * G_ph_post.titleDeg l₀) ≤
              Nat.log 2 (G_ph_pre.titleDeg l₀) :=
            Nat.log_mono_right hhalf
          omega
      have hl₀_r : (natLogHalfPot (G_ph_post.titleDeg l₀) : ℝ) + 1 ≤
          (natLogHalfPot (G_ph_pre.titleDeg l₀) : ℝ) := by
        exact_mod_cast hl₀_drop
      have hsum_half : (∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) + 1 ≤
          ∑ l : Fin K, (natLogHalfPot (G_ph_pre.titleDeg l) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
        have hrest : ∑ l ∈ (Finset.univ : Finset (Fin K)).erase l₀,
              (natLogHalfPot (G_ph_post.titleDeg l) : ℝ) ≤
            ∑ l ∈ (Finset.univ : Finset (Fin K)).erase l₀,
              (natLogHalfPot (G_ph_pre.titleDeg l) : ℝ) :=
          Finset.sum_le_sum fun l _ => Nat.cast_le.mpr
            (natLogHalfPot_mono (GlobalComplexity.titleDeg_le_of_subset hph_sub l))
        linarith
      have hsp_drop := mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add hsum_half hm_sp_big) hm_sp_small) (hw (H + 1))
      have hsp_eq :
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) + 1 +
            min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
            sparseSmallPot c_sp K G_ph_post.numEdges)) *
            GlobalComplexity.trialW C_w K (H + 1) =
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
            min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
            sparseSmallPot c_sp K G_ph_post.numEdges)) *
            GlobalComplexity.trialW C_w K (H + 1) +
            GlobalComplexity.trialW C_w K (H + 1) := by ring
      rw [hsp_eq] at hsp_drop
      unfold phasePotential; dsimp only; linarith
  | sparseLargeBatch hcap hdrop =>
      rw [← hG_pre_def, ← hH_def] at hcap hdrop
      rw [← hG_post_def] at hdrop
      have hm1 : (1 : ℝ) ≤ (GlobalComplexity.stockM K H : ℝ) := by
        have : 1 ≤ GlobalComplexity.stockM K H := by
          unfold GlobalComplexity.stockM
          exact (Nat.one_le_div_iff (GlobalComplexity.scaleT_pos H)).mpr (by omega)
        exact_mod_cast this
      have hden_pos : 0 < c_sp * (GlobalComplexity.stockM K H : ℝ) := by positivity
      have hpost_cap : (G_ph_post.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K H :=
        he_mono.trans hcap
      have hbig_drop :
          min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
            (c_sp * (GlobalComplexity.stockM K H : ℝ)) + 1 ≤
          min (G_ph_pre.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
            (c_sp * (GlobalComplexity.stockM K H : ℝ)) := by
        rw [min_eq_left hpost_cap, min_eq_left hcap]
        exact div_add_one_le_div hden_pos (by linarith)
      have hsp_drop := mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add hm_sp_half hbig_drop) hm_sp_small) (hw (H + 1))
      have hsp_eq :
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
            (min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) + 1) +
            sparseSmallPot c_sp K G_ph_post.numEdges)) *
            GlobalComplexity.trialW C_w K (H + 1) =
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
            min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
            sparseSmallPot c_sp K G_ph_post.numEdges)) *
            GlobalComplexity.trialW C_w K (H + 1) +
            GlobalComplexity.trialW C_w K (H + 1) := by ring
      rw [hsp_eq] at hsp_drop
      unfold phasePotential; dsimp only; linarith
  | sparseSmallBatch he1 hcontr =>
      rw [← hG_pre_def] at he1 hcontr
      rw [← hG_post_def] at hcontr
      have hsm_drop :
          sparseSmallPot c_sp K G_ph_post.numEdges + 1 ≤
            sparseSmallPot c_sp K G_ph_pre.numEdges := by
        unfold sparseSmallPot
        have hpre_ne : G_ph_pre.numEdges ≠ 0 := by omega
        split_ifs with hpost0
        · have he_r : (1 : ℝ) ≤ (G_ph_pre.numEdges : ℝ) := Nat.one_le_cast.mpr he1
          have hlog_nn : 0 ≤ Real.log (G_ph_pre.numEdges : ℝ) := Real.log_nonneg he_r
          have hdiv_nn : 0 ≤ (K : ℝ) * Real.log (G_ph_pre.numEdges : ℝ) / c_sp := by positivity
          linarith
        · have hpost_pos : (0 : ℝ) < (G_ph_post.numEdges : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpost0)
          have hpre_pos : (0 : ℝ) < (G_ph_pre.numEdges : ℝ) := Nat.cast_pos.mpr he1
          have hcK : c_sp / (K : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hKpos]; linarith
          have hq_exp : 1 - c_sp / (K : ℝ) ≤ Real.exp (-(c_sp / (K : ℝ))) := by
            have := Real.add_one_le_exp (-(c_sp / (K : ℝ)))
            linarith
          have hexp_bound : (G_ph_post.numEdges : ℝ) ≤
              Real.exp (-(c_sp / (K : ℝ))) * (G_ph_pre.numEdges : ℝ) :=
            hcontr.trans (mul_le_mul_of_nonneg_right hq_exp hpre_pos.le)
          have hlog_step : Real.log (G_ph_post.numEdges : ℝ) ≤
              -(c_sp / (K : ℝ)) + Real.log (G_ph_pre.numEdges : ℝ) := by
            have h1 := Real.log_le_log hpost_pos hexp_bound
            rwa [Real.log_mul (Real.exp_pos _).ne' hpre_pos.ne', Real.log_exp] at h1
          have hmul := mul_le_mul_of_nonneg_left hlog_step
            (div_nonneg hKpos.le hc_sp0.le)
          have hcancel : (K : ℝ) / c_sp * (-(c_sp / (K : ℝ))) = -1 := by
            field_simp
          have hrew1 : (K : ℝ) / c_sp * Real.log (G_ph_post.numEdges : ℝ) =
              (K : ℝ) * Real.log (G_ph_post.numEdges : ℝ) / c_sp := by ring
          have hrew2 : (K : ℝ) / c_sp *
                (-(c_sp / (K : ℝ)) + Real.log (G_ph_pre.numEdges : ℝ)) =
              -1 + (K : ℝ) * Real.log (G_ph_pre.numEdges : ℝ) / c_sp := by
            rw [mul_add, hcancel]; ring
          rw [hrew1, hrew2] at hmul
          linarith
      have hsp_drop := mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add hm_sp_half hm_sp_big) hsm_drop) (hw (H + 1))
      have hsp_eq :
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
            min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
            (sparseSmallPot c_sp K G_ph_post.numEdges + 1))) *
            GlobalComplexity.trialW C_w K (H + 1) =
          (((∑ l : Fin K, (natLogHalfPot (G_ph_post.titleDeg l) : ℝ)) +
            min (G_ph_post.numEdges : ℝ) (500 * GlobalComplexity.budgetA K H) /
              (c_sp * (GlobalComplexity.stockM K H : ℝ)) +
            sparseSmallPot c_sp K G_ph_post.numEdges)) *
            GlobalComplexity.trialW C_w K (H + 1) +
            GlobalComplexity.trialW C_w K (H + 1) := by ring
      rw [hsp_eq] at hsp_drop
      unfold phasePotential; dsimp only; linarith

/-- **Chain Telescoping of `phasePotential`**:
along any `PhaseProgressChain` from `G` to `G'` of total weight `totalCharge`,
`phasePotential G' + totalCharge ≤ phasePotential G`. -/
theorem phasePotential_chain_drop {C_star C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp0 : 0 < c_sp) (hc_sp1 : c_sp ≤ 1)
    {K u : ℕ} (hK₀ : K_0_cutoff C_star ≤ K)
    (inPB inPT : Fin u ↪ Fin K)
    {G G' : BipOpenGraph (Fin u) (Fin u)} {totalCharge : ℝ}
    (hchain : PhaseProgressChain C_w c_ord c_sp inPB inPT G G' totalCharge) :
    phasePotential C_w c_ord c_sp inPB inPT G' + totalCharge ≤
      phasePotential C_w c_ord c_sp inPB inPT G := by
  induction hchain with
  | refl _ => linarith
  | step hsub hev _ ih =>
      have hstep := phasePotential_leaf_drop hCw hc_ord hc_sp0 hc_sp1 hK₀ inPB inPT hsub hev
      linarith

/-! ## Section 4: `GenuineTrialOracle`, `PhysicalDivisionOracle`, and Global `totalPotential` -/

/-- Runtime (`V`-free) outcome of a genuine elementary trial on `k` active buyers and `k` titles
(Proposition 3.2.1):
1. `completion`: physical grants partitioning `bank` and an exact open-favorite matching `M_fin`.
2. `continuation`: physical grants and positive remaining `tail` partitioning `bank`, recorded
   `tailVals`, strict subgraph `G'` (`|G'| < |G|`), updated `newScores`, renewed matching `M'`,
   with witness lead `> 12 v_a(tail)` on all newly deleted edges.
3. `division`: optional prefix grants `preGrants` and remaining subchart `remBank` partitioning
   `bank`, recorded `remBankVals`, `preScores`, subgraph `G_div`, unspent-account matching `M_acct`,
   step refunds `refund`, residual lower bound `w_star`, and `TrialDivisionEvidence` (`.graph`,
   `.null`, or `.measured`). -/
inductive TrialOutcome (k : ℕ)
  | completion
      (grants : Fin k → Chart)
      (M_fin : Fin k ≃ Fin k)
  | continuation
      (grants : Fin k → Chart)
      (tail : Chart)
      (tailVals : Fin k → List ℝ)
      (G' : BipOpenGraph (Fin k) (Fin k))
      (newScores : Fin k → Fin k → ℝ)
      (M' : Fin k ≃ Fin k)
  | division
      (preGrants : Fin k → Chart)
      (remBank : Chart)
      (remBankVals : Fin k → List ℝ)
      (preScores : Fin k → Fin k → ℝ)
      (G_div : BipOpenGraph (Fin k) (Fin k))
      (M_acct : Fin k ≃ Fin k)
      (refund : Fin k → StepFn remBank)
      (w_star : ℝ)
      (ev : TrialDivisionEvidence k remBank)

/-- Semantic and query-charging validity of a `TrialOutcome k` returned after `m : ℕ` queries
(Proposition 3.2.1 & Section 3.4(b)). -/
def TrialOutcome.Valid (C_star C_w c_ord c_sp : ℝ)
    (q_small c_r c_gap C_ref C_atom : ℕ)
    {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) : TrialOutcome k → ℕ → Prop
  | .completion grants M_fin, m =>
      (∀ b : Fin k, (grants b).Valid) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) = bank.toSet ∧
      G.IsPerfectMatching M_fin ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + (V (buyers a)).val (grants b).toSet ≤
          scores a (M_fin a) + (V (buyers a)).val (grants (M_fin a)).toSet) ∧
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)
  | .continuation grants tail tailVals G' newScores M', m =>
      (∀ b : Fin k, (grants b).Valid) ∧
      tail.Valid ∧
      (∀ a : Fin k, 0 < (V (buyers a)).val tail.toSet) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (grants b).toSet tail.toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) ∪ tail.toSet = bank.toSet ∧
      (∀ a : Fin k, tailVals a =
        tail.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G'.edges →
        newScores a b = scores a b + (V (buyers a)).val (grants b).toSet) ∧
      G'.edges ⊆ G.edges ∧
      G'.numEdges < G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a : Fin k, G'.rowShortfall newScores M' a ≤
        tauParam k * (V (buyers a)).val tail.toSet) ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
        12 * (V (buyers a)).val tail.toSet <
          (scores a (M' a) + (V (buyers a)).val (grants (M' a)).toSet) -
            (scores a b + (V (buyers a)).val (grants b).toSet)) ∧
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K →
        ∃ totalCharge : ℝ,
          (m : ℝ) ≤ totalCharge ∧
          PhaseProgressChain C_w c_ord c_sp inPB inPT G G' totalCharge)
  | .division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev, m =>
      (∀ b : Fin k, (preGrants b).Valid) ∧
      remBank.Valid ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (preGrants b₁).toSet (preGrants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (preGrants b).toSet remBank.toSet) ∧
      (⋃ b : Fin k, (preGrants b).toSet) ∪ remBank.toSet = bank.toSet ∧
      (∀ a : Fin k, remBankVals a =
        remBank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G_div.edges →
        preScores a b = scores a b + (V (buyers a)).val (preGrants b).toSet) ∧
      G_div.edges ⊆ G.edges ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
        ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
          (V (buyers a)).val remBank.toSet ≤
            (scores a w + (V (buyers a)).val (preGrants w).toSet) -
              (scores a b + (V (buyers a)).val (preGrants b).toSet)) ∧
      (∀ b r, 0 ≤ refund b r) ∧
      (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ w_star ∧
      (∀ r, w_star ≤ 1 - ∑ b : Fin k, refund b r) ∧
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund b r ≠ 0)).card ≤
        2 * H_levels k + C_ref ∧
      G_div.IsPerfectMatching M_acct ∧
      (∀ a : Fin k,
        G_div.rowShortfall
          (fun a' b' => preScores a' b' + stepIntegral remBank (refund b') (V (buyers a')))
          M_acct a ≤
          tauParam k *
            stepIntegral remBank (fun r => 1 - ∑ b : Fin k, refund b r) (V (buyers a))) ∧
      ev.Valid c_gap C_atom refund G_div (fun a => V (buyers a)) ∧
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)

/-- Self-contained `RWTree` subroutine interface for a genuine elementary trial on positive rows
(Proposition 3.2.1, Section 3.3, Section 3.4(a)–(b), and Appendices C–H). -/
structure GenuineTrialOracle where
  C_star : ℝ
  C_w : ℝ
  c_ord : ℝ
  c_sp : ℝ
  q_small : ℕ
  c_r : ℕ
  c_gap : ℕ
  C_ref : ℕ
  C_atom : ℕ
  C_star_pos : 0 < C_star
  C_w_pos : 0 < C_w
  c_ord_pos : 0 < c_ord
  c_sp_pos : 0 < c_sp
  c_sp_le_one : c_sp ≤ 1
  run :
    ∀ {n K k : ℕ},
      (buyers : Fin k ↪ Fin n) →
      (inPB inPT : Fin k ↪ Fin K) →
      (G : BipOpenGraph (Fin k) (Fin k)) →
      (bank : Chart) →
      (bankVals : Fin k → List ℝ) →
      (scores : Fin k → Fin k → ℝ) →
      (M₀ : Fin k ≃ Fin k) →
      RWTree n (TrialOutcome k)
  spec :
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation)
      (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
      (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
      (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ)
      (M₀ : Fin k ≃ Fin k),
      2 ≤ k → k ≤ K →
      (K_0_cutoff C_star ≤ K → K < 2 * k) →
      bank.Valid →
      (∀ a : Fin k, bankVals a =
        bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
      (∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet) →
      G.IsElementary →
      G.IsPerfectMatching M₀ →
      (∀ a : Fin k, G.rowShortfall scores M₀ a ≤
        tauParam k * (V (buyers a)).val bank.toSet) →
      SpecDep V
        (TrialOutcome.Valid C_star C_w c_ord c_sp q_small c_r c_gap C_ref C_atom
          V buyers inPB inPT G bank scores)
        (run buyers inPB inPT G bank bankVals scores M₀)

/-- Combined fractional-division margin exponent `b_0 = T.c_r + T.c_gap + 20` guaranteed
across all mixed bank-null, non-elementary graph, and Proposition 3.2.1(3) unspent-account
divisions produced from `T : GenuineTrialOracle`. -/
def planBetaExp (T : GenuineTrialOracle) : ℕ :=
  T.c_r + T.c_gap + 20

/-- Runtime (`V`-free) child subproblem produced by `PhysicalDivisionOracle`. -/
structure DivisionChild (k : ℕ) where
  k_sub : ℕ
  buyers : Fin k_sub ↪ Fin k
  titles : Fin k_sub ↪ Fin k
  G : BipOpenGraph (Fin k_sub) (Fin k_sub)
  bank : Chart
  bankVals : Fin k_sub → List ℝ
  scores : Fin k_sub → Fin k_sub → ℝ
  M₀ : Fin k_sub ≃ Fin k_sub

/-- Runtime (`V`-free) output of `PhysicalDivisionOracle` (Appendix B):
immediate physical grants `divGrants : Fin k → Chart` to titles, `m` positive child subproblems
`child : Fin m → DivisionChild k`, and a global division matching `M_div : Fin k ≃ Fin k`. -/
structure PhysicalDivisionResult (k : ℕ) where
  divGrants : Fin k → Chart
  numChildren : ℕ
  child : Fin numChildren → DivisionChild k
  M_div : Fin k ≃ Fin k

/-- Semantic and query-count specification of `PhysicalDivisionResult k` (Appendix B & Section B.5):
`divGrants` and `(child c).bank` partition `B`, `M_div` is a perfect matching of `G_div`
restricting to `(child c).M₀` on each positive child and pairing frozen null buyers with frozen
titles, every child satisfies the entrance shortfall tolerance, all newly closed internal edges,
cross-part edges, and frozen favorites of `G_div` are guarded, and `m_div ≤ C_div (k^2(1 + s) + k e_+)`. -/
def PhysicalDivisionResult.Valid (C_div : ℕ) {n k : ℕ}
    (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (B : Chart) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ)
    (res : PhysicalDivisionResult k) (m_div : ℕ) : Prop :=
  let divScores : Fin k → Fin k → ℝ :=
    fun a b => preScores a b + (V (buyers a)).val (res.divGrants b).toSet
  1 ≤ res.numChildren ∧
  (∀ b : Fin k, (res.divGrants b).Valid) ∧
  (∀ c : Fin res.numChildren, (res.child c).bank.Valid) ∧
  (Pairwise fun b₁ b₂ : Fin k =>
    Disjoint (res.divGrants b₁).toSet (res.divGrants b₂).toSet) ∧
  (Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (res.child c₁).bank.toSet (res.child c₂).bank.toSet) ∧
  (∀ (b : Fin k) (c : Fin res.numChildren),
    Disjoint (res.divGrants b).toSet (res.child c).bank.toSet) ∧
  (⋃ b : Fin k, (res.divGrants b).toSet) ∪
    (⋃ c : Fin res.numChildren, (res.child c).bank.toSet) = B.toSet ∧
  (∀ c : Fin res.numChildren, 1 ≤ (res.child c).k_sub ∧ (res.child c).k_sub < k) ∧
  (Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers)) ∧
  (Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).titles) (Set.range (res.child c₂).titles)) ∧
  G_div.IsPerfectMatching res.M_div ∧
  (∀ (c : Fin res.numChildren) (a : Fin k),
    a ∈ Set.range (res.child c).buyers ↔ res.M_div a ∈ Set.range (res.child c).titles) ∧
  (∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
    (res.child c).titles ((res.child c).M₀ a') = res.M_div ((res.child c).buyers a')) ∧
  (∀ c : Fin res.numChildren,
    (∀ e ∈ (res.child c).G.edges,
      ((res.child c).buyers e.1, (res.child c).titles e.2) ∈ G_div.edges) ∧
    (res.child c).G.IsPerfectMatching (res.child c).M₀ ∧
    (∀ a' : Fin (res.child c).k_sub,
      (res.child c).bankVals a' =
        (res.child c).bank.segs.map
          (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) ∧
    (∀ a' b' : Fin (res.child c).k_sub, (a', b') ∈ (res.child c).G.edges →
      (res.child c).scores a' b' =
        divScores ((res.child c).buyers a') ((res.child c).titles b')) ∧
    (∀ a' : Fin (res.child c).k_sub,
      (res.child c).G.rowShortfall (res.child c).scores (res.child c).M₀ a' ≤
        tauParam (res.child c).k_sub *
          (V (buyers ((res.child c).buyers a'))).val (res.child c).bank.toSet) ∧
    (∀ a' b' : Fin (res.child c).k_sub,
      ((res.child c).buyers a', (res.child c).titles b') ∈ G_div.edges →
      (a', b') ∉ (res.child c).G.edges →
      divScores ((res.child c).buyers a') ((res.child c).titles b') +
        (V (buyers ((res.child c).buyers a'))).val (res.child c).bank.toSet ≤
        divScores ((res.child c).buyers a') ((res.child c).titles ((res.child c).M₀ a')))) ∧
  -- Cross-part guards for active child buyers on open edges of `G_div`:
  (∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub) (b : Fin k),
    let a := (res.child c).buyers a'
    b ∉ Set.range (res.child c).titles →
    (a, b) ∈ G_div.edges →
    (∀ c' : Fin res.numChildren, b ∈ Set.range (res.child c').titles →
      divScores a b + (V (buyers a)).val (res.child c').bank.toSet ≤
        divScores a (res.M_div a)) ∧
    ((∀ c' : Fin res.numChildren, b ∉ Set.range (res.child c').titles) →
      divScores a b ≤ divScores a (res.M_div a))) ∧
  -- Frozen buyers (`a` outside all positive children) value `B` at `0` and hold exact favorites:
  (∀ a : Fin k,
    (∀ c : Fin res.numChildren, a ∉ Set.range (res.child c).buyers) →
    (V (buyers a)).val B.toSet = 0 ∧
    ∀ b : Fin k, (a, b) ∈ G_div.edges → divScores a b ≤ divScores a (res.M_div a)) ∧
  -- Closed-edge accounting and Appendix B.5 query bound:
  (∃ e_plus : ℕ,
    e_plus + (∑ c : Fin res.numChildren, (res.child c).G.numEdges) ≤ G_div.numEdges ∧
    m_div ≤ C_div * (k ^ 2 *
      (1 + (k - Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub))) +
      k * e_plus))

/-- Self-contained `RWTree` subroutine interface for Appendix B physical division compilation,
parameterized by the quantitative unspent-account and fractional-plan invariants
`(c_r, b_0, C_ref, C_atom)` (Sections B.1, B.3, & B.4). -/
structure PhysicalDivisionOracle (c_r b_0 C_ref C_atom : ℕ) where
  C_div : ℕ
  run :
    ∀ {n k : ℕ},
      (buyers : Fin k ↪ Fin n) →
      (B : Chart) →
      (bvals : Fin k → List ℝ) →
      (G_div : BipOpenGraph (Fin k) (Fin k)) →
      (preScores : Fin k → Fin k → ℝ) →
      (acct : UnspentAccount k B) →
      (plan : RawDivisionPlan k B) →
      RWTree n (PhysicalDivisionResult k)
  spec :
    ∀ {n k : ℕ} (V : Fin n → CakeValuation)
      (buyers : Fin k ↪ Fin n) (B : Chart) (bvals : Fin k → List ℝ)
      (G_div : BipOpenGraph (Fin k) (Fin k))
      (preScores : Fin k → Fin k → ℝ)
      (acct : UnspentAccount k B) (plan : RawDivisionPlan k B),
      2 ≤ k →
      B.Valid →
      (∀ a : Fin k, bvals a =
        B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
      acct.Valid c_r C_ref G_div preScores (fun a => V (buyers a)) →
      plan.IsQuantProperPlan b_0 C_ref C_atom acct.refund G_div preScores
        (fun a => V (buyers a)) →
      SpecDep V
        (PhysicalDivisionResult.Valid C_div V buyers B G_div preScores)
        (run buyers B bvals G_div preScores acct plan)

/-! ### Global Subproblem Potential `totalPotential` and One-Step Budget Drops -/

/-- Small-subtree potential (`K < K_0`): pays `q_small` for each of `≤ |G|` continuations and
each of `< 2k` splits across a maximal small subtree (Section 3.5, lines 964–975). -/
noncomputable def smallPot (q_small k : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) : ℝ :=
  (q_small : ℝ) * ((G.numEdges : ℝ) + ((2 * k - 1 : ℕ) : ℝ))

/-- Phase/small mode potential switching on `K < K_0_cutoff T.C_star`. -/
noncomputable def modePotential (T : GenuineTrialOracle)
    {K k : ℕ} (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) : ℝ :=
  let K₀ := K_0_cutoff T.C_star
  let C_ph := phasePotentialConst T.C_w T.c_ord T.c_sp
  let C_sm := (T.q_small : ℝ) * ((K₀ + 2 : ℕ) : ℝ)
  if K < K₀ then
    smallPot T.q_small k G
  else
    phasePotential T.C_w T.c_ord T.c_sp inPB inPT G +
      2 * C_ph * (k : ℝ) * (K : ℝ) ^ 2 +
      C_sm * (k : ℝ)

lemma modePotential_of_lt (T : GenuineTrialOracle) {K k : ℕ}
    (h : K < K_0_cutoff T.C_star)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) :
    modePotential T inPB inPT G = smallPot T.q_small k G := by
  unfold modePotential
  dsimp only
  simp only [h, ↓reduceIte]

lemma modePotential_of_le (T : GenuineTrialOracle) {K k : ℕ}
    (h : K_0_cutoff T.C_star ≤ K)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) :
    modePotential T inPB inPT G =
      phasePotential T.C_w T.c_ord T.c_sp inPB inPT G +
        2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (k : ℝ) * (K : ℝ) ^ 2 +
        (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) * (k : ℝ) := by
  unfold modePotential
  dsimp only
  have hnot : ¬ K < K_0_cutoff T.C_star := not_lt.mpr h
  simp only [hnot, ↓reduceIte]

/-- Amortized Appendix B.5 physical-division potential `2 C_div k^3 + C_div n |G|`. -/
noncomputable def divTailPotential {c_r b_0 C_ref C_atom : ℕ}
    (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom) (n k : ℕ)
    (G : BipOpenGraph (Fin k) (Fin k)) : ℝ :=
  2 * (D.C_div : ℝ) * (k : ℝ) ^ 3 + (D.C_div : ℝ) * (n : ℝ) * (G.numEdges : ℝ)

/-- Total deterministic potential bounding the remaining query count of `solveSubproblem`. -/
noncomputable def totalPotential {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    (n : ℕ) {K k : ℕ} (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) : ℝ :=
  modePotential T inPB inPT G + divTailPotential D n k G

/-- Child phase entrance size at a division: continues `K` when `K ≥ K_0` and `2 k_c > K`,
otherwise opens a new phase (or small subtree) of size `k_c`. -/
def childPhaseK (K₀ K k_c : ℕ) : ℕ :=
  if K₀ ≤ K ∧ K < 2 * k_c then K else k_c

/-- Child phase vertex embedding into `Fin (childPhaseK K₀ K k_c)`. -/
def childPhaseEmb {K₀ K k k_c : ℕ} (inP : Fin k ↪ Fin K) (emb_c : Fin k_c ↪ Fin k) :
    Fin k_c ↪ Fin (childPhaseK K₀ K k_c) :=
  if h : K₀ ≤ K ∧ K < 2 * k_c then
    (emb_c.trans inP).trans (finCongr (by simp [childPhaseK, h])).toEmbedding
  else
    (finCongr (by simp [childPhaseK, h])).toEmbedding

lemma childPhaseK_ge_sub (K₀ K k_c : ℕ) (hkK : k_c ≤ K) :
    k_c ≤ childPhaseK K₀ K k_c := by
  unfold childPhaseK
  split_ifs
  · exact hkK
  · exact le_rfl

lemma childPhaseK_half_lt (K₀ K k_c : ℕ) (hk1 : 1 ≤ k_c) :
    K₀ ≤ childPhaseK K₀ K k_c → childPhaseK K₀ K k_c < 2 * k_c := by
  unfold childPhaseK
  split_ifs with h
  · exact fun _ => h.2
  · intro _; omega

private lemma phasePotential_finCongr {C_w c_ord c_sp : ℝ} {K K' u : ℕ} (hKK' : K = K')
    (inPB inPT : Fin u ↪ Fin K) (G : BipOpenGraph (Fin u) (Fin u)) :
    phasePotential C_w c_ord c_sp
      (inPB.trans (finCongr hKK').toEmbedding)
      (inPT.trans (finCongr hKK').toEmbedding) G =
    phasePotential C_w c_ord c_sp inPB inPT G := by
  subst hKK'
  rfl

lemma totalPotential_nonneg {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    (n : ℕ) {K k : ℕ} (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) :
    0 ≤ totalPotential T D n inPB inPT G := by
  unfold totalPotential modePotential divTailPotential smallPot
  dsimp only
  refine add_nonneg ?_ (by positivity)
  split_ifs
  · positivity
  · have hph_nn := phasePotential_nonneg T.C_w_pos.le T.c_ord_pos T.c_sp_pos inPB inPT G
    have hC_ph := phasePotentialConst_pos T.C_w_pos T.c_ord_pos T.c_sp_pos
    positivity

lemma smallPot_le_linear {q_small K₀ k : ℕ} (hk0 : k < K₀)
    (G : BipOpenGraph (Fin k) (Fin k)) :
    smallPot q_small k G ≤ ((q_small : ℝ) * ((K₀ + 2 : ℕ) : ℝ)) * (k : ℝ) := by
  unfold smallPot
  have he : G.numEdges ≤ k * K₀ := by
    calc G.edges.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
      _ = k * k := by simp
      _ ≤ k * K₀ := Nat.mul_le_mul_left k hk0.le
  have hnat : G.numEdges + (2 * k - 1) ≤ (K₀ + 2) * k := by
    have h1 : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
    have h2 : k * K₀ + 2 * k = (K₀ + 2) * k := by ring
    omega
  have hreal : (G.numEdges : ℝ) + ((2 * k - 1 : ℕ) : ℝ) ≤ ((K₀ + 2 : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast hnat
  calc (q_small : ℝ) * ((G.numEdges : ℝ) + ((2 * k - 1 : ℕ) : ℝ))
      ≤ (q_small : ℝ) * (((K₀ + 2 : ℕ) : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
    _ = ((q_small : ℝ) * ((K₀ + 2 : ℕ) : ℝ)) * (k : ℝ) := by ring

lemma sum_child_sizes_le {k m : ℕ} {k_sub : Fin m → ℕ}
    (emb : ∀ c : Fin m, Fin (k_sub c) ↪ Fin k)
    (hdisj : Pairwise fun c₁ c₂ : Fin m =>
      Disjoint (Set.range (emb c₁)) (Set.range (emb c₂))) :
    ∑ c : Fin m, k_sub c ≤ k := by
  let S : Fin m → Finset (Fin k) := fun c => Finset.univ.map (emb c)
  have hS_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S := by
    intro c₁ _ c₂ _ hne
    change Disjoint (S c₁) (S c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨a₂, _, hEq⟩
    exact Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩ ⟨a₂, hEq⟩
  calc ∑ c : Fin m, k_sub c
      = ∑ c : Fin m, (S c).card := by simp [S]
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hS_disj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

private lemma trialW_one_le_phasePotential {C_w c_ord c_sp : ℝ}
    (hCw : 0 ≤ C_w) (hc_ord : 0 < c_ord) (hc_sp : 0 < c_sp)
    {K k : ℕ} (hK2 : 2 ≤ K) (hk1 : 1 ≤ k)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) :
    GlobalComplexity.trialW C_w K 1 ≤
      phasePotential C_w c_ord c_sp inPB inPT G := by
  unfold phasePotential
  dsimp only
  have hw : ∀ r, 0 ≤ GlobalComplexity.trialW C_w K r :=
    fun r => GlobalComplexity.trialW_nonneg hCw K r
  have h1 : GlobalComplexity.trialW C_w K 1 ≤
      (k : ℝ) * GlobalComplexity.trialW C_w K 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    simpa using mul_le_mul_of_nonneg_right hkr (hw 1)
  have h2 : 0 ≤ (2 * max 0 (Real.log (certPotential K G)) / Real.log (K : ℝ)) *
      GlobalComplexity.trialW C_w K 1 := by
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK2)
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _)) hlogK.le) (hw 1)
  have h3 : 0 ≤ ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (ordPoolPot K j (embedToPhase inPB inPT G) / (c_ord * (levelCutoff K j : ℝ))) *
        GlobalComplexity.trialW C_w K j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (ordPoolPot_nonneg K j _)
        (mul_nonneg hc_ord.le (Nat.cast_nonneg _))) (hw j)
  have h4 : 0 ≤ ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (8 * ∑ l : Fin K,
        titleHarmonicPot (levelCutoff K j) ((embedToPhase inPB inPT G).titleDeg l)) *
        GlobalComplexity.trialW C_w K j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => titleHarmonicPot_nonneg _ _)) (hw j)
  have h5 : 0 ≤ ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (stopPotCount K j (embedToPhase inPB inPT G) : ℝ) * GlobalComplexity.trialW C_w K j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
  have h6 : 0 ≤ ∑ j ∈ Finset.Icc 1 (GlobalComplexity.levelsH K + 1),
      (((embedToPhase inPB inPT G).numEdges : ℝ) /
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) *
        GlobalComplexity.trialW C_w K j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (by unfold GlobalComplexity.budgetA; positivity)) (hw j)
  have h7 : 0 ≤ (((∑ l : Fin K,
        (natLogHalfPot ((embedToPhase inPB inPT G).titleDeg l) : ℝ)) +
      min ((embedToPhase inPB inPT G).numEdges : ℝ)
        (500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) /
        (c_sp * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ)) +
      sparseSmallPot c_sp K (embedToPhase inPB inPT G).numEdges)) *
      GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) := by
    refine mul_nonneg (add_nonneg (add_nonneg ?_ ?_)
      (sparseSmallPot_nonneg hc_sp K _)) (hw _)
    · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · refine div_nonneg (le_min (Nat.cast_nonneg _)
        (by unfold GlobalComplexity.budgetA; positivity))
        (mul_nonneg hc_sp.le (Nat.cast_nonneg _))
  linarith

/-- **Trial Completion Budget Bound**: at any `.completion` outcome of `T.run` (`1 ≤ k`),
`(m : ℝ) ≤ totalPotential T D n inPB inPT G`. -/
lemma totalPotential_completion_bound {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    (n : ℕ) {K k m : ℕ} (hk1 : 1 ≤ k)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (hsm : K < K_0_cutoff T.C_star → m ≤ T.q_small)
    (hlg : K_0_cutoff T.C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW T.C_w K 1) :
    (m : ℝ) ≤ totalPotential T D n inPB inPT G := by
  have htail_nn : 0 ≤ divTailPotential D n k G := by unfold divTailPotential; positivity
  unfold totalPotential modePotential
  dsimp only
  split_ifs with hlt
  · have hm : (m : ℝ) ≤ (T.q_small : ℝ) := Nat.cast_le.mpr (hsm hlt)
    have h2k : (1 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * k - 1 := by omega
      exact_mod_cast this
    have hsp : (T.q_small : ℝ) ≤ smallPot T.q_small k G := by
      unfold smallPot
      have he : (0 : ℝ) ≤ (G.numEdges : ℝ) := Nat.cast_nonneg _
      nlinarith [Nat.cast_nonneg (α := ℝ) T.q_small]
    linarith
  · have hK₀ : K_0_cutoff T.C_star ≤ K := Nat.le_of_not_lt hlt
    have hm : (m : ℝ) ≤ GlobalComplexity.trialW T.C_w K 1 := hlg hK₀
    have hph_ge : GlobalComplexity.trialW T.C_w K 1 ≤
        phasePotential T.C_w T.c_ord T.c_sp inPB inPT G :=
      trialW_one_le_phasePotential T.C_w_pos.le T.c_ord_pos T.c_sp_pos
        (le_trans (two_le_K_0_cutoff T.C_star) hK₀) hk1 inPB inPT G
    have hC_ph := phasePotentialConst_pos T.C_w_pos T.c_ord_pos T.c_sp_pos
    have hextra_nn : 0 ≤ 2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (k : ℝ) * (K : ℝ) ^ 2 +
        (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) * (k : ℝ) := by positivity
    linarith

/-- **Trial Continuation Budget Drop**: across any `.continuation` outcome of `T.run`,
`totalPotential G' + m ≤ totalPotential G`. -/
lemma totalPotential_continuation_drop {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    (n : ℕ) {K k m : ℕ}
    (inPB inPT : Fin k ↪ Fin K) {G G' : BipOpenGraph (Fin k) (Fin k)}
    (_hsub : G'.edges ⊆ G.edges) (hlt_edges : G'.numEdges < G.numEdges)
    (hsm : K < K_0_cutoff T.C_star → m ≤ T.q_small)
    (hlg : K_0_cutoff T.C_star ≤ K →
      ∃ totalCharge : ℝ, (m : ℝ) ≤ totalCharge ∧
        PhaseProgressChain T.C_w T.c_ord T.c_sp inPB inPT G G' totalCharge) :
    totalPotential T D n inPB inPT G' + (m : ℝ) ≤ totalPotential T D n inPB inPT G := by
  have htail_mono : divTailPotential D n k G' ≤ divTailPotential D n k G := by
    unfold divTailPotential
    have he : (G'.numEdges : ℝ) ≤ (G.numEdges : ℝ) := Nat.cast_le.mpr hlt_edges.le
    have hmul : (D.C_div : ℝ) * (n : ℝ) * (G'.numEdges : ℝ) ≤
        (D.C_div : ℝ) * (n : ℝ) * (G.numEdges : ℝ) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    linarith
  unfold totalPotential modePotential
  dsimp only
  split_ifs with hlt
  · have hm : (m : ℝ) ≤ (T.q_small : ℝ) := Nat.cast_le.mpr (hsm hlt)
    have he1 : (G'.numEdges : ℝ) + 1 ≤ (G.numEdges : ℝ) := by
      have : G'.numEdges + 1 ≤ G.numEdges := hlt_edges
      exact_mod_cast this
    unfold smallPot
    have hq_nn : (0 : ℝ) ≤ (T.q_small : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hK₀ : K_0_cutoff T.C_star ≤ K := Nat.le_of_not_lt hlt
    obtain ⟨totalCharge, hm_le, hchain⟩ := hlg hK₀
    have hdrop := phasePotential_chain_drop T.C_w_pos.le T.c_ord_pos T.c_sp_pos T.c_sp_le_one
      hK₀ inPB inPT hchain
    linarith

private lemma phasePotential_childPhaseEmb_noncont {C_w c_ord c_sp : ℝ}
    {K₀ K k k_c : ℕ} (hnot : ¬ (K₀ ≤ K ∧ K < 2 * k_c))
    (inPB inPT : Fin k ↪ Fin K) (embB embT : Fin k_c ↪ Fin k)
    (G_c : BipOpenGraph (Fin k_c) (Fin k_c)) :
    phasePotential C_w c_ord c_sp
      (childPhaseEmb (K₀ := K₀) inPB embB)
      (childPhaseEmb (K₀ := K₀) inPT embT) G_c =
    phasePotential C_w c_ord c_sp
      (Function.Embedding.refl (Fin k_c))
      (Function.Embedding.refl (Fin k_c)) G_c := by
  have hEq : childPhaseK K₀ K k_c = k_c := by simp [childPhaseK, hnot]
  unfold childPhaseEmb
  simp only [hnot, ↓reduceDIte]
  exact phasePotential_finCongr hEq.symm
    (Function.Embedding.refl _) (Function.Embedding.refl _) G_c

private lemma phasePotential_childPhaseEmb_cont {C_w c_ord c_sp : ℝ}
    {K₀ K k k_c : ℕ} (hcont : K₀ ≤ K ∧ K < 2 * k_c)
    (inPB inPT : Fin k ↪ Fin K) (embB embT : Fin k_c ↪ Fin k)
    (G_c : BipOpenGraph (Fin k_c) (Fin k_c)) :
    phasePotential C_w c_ord c_sp
      (childPhaseEmb (K₀ := K₀) inPB embB)
      (childPhaseEmb (K₀ := K₀) inPT embT) G_c =
    phasePotential C_w c_ord c_sp (embB.trans inPB) (embT.trans inPT) G_c := by
  have hEq : childPhaseK K₀ K k_c = K := by simp [childPhaseK, hcont]
  unfold childPhaseEmb
  simp only [hcont]
  exact phasePotential_finCongr hEq.symm (embB.trans inPB) (embT.trans inPT) G_c

/-- **Division Budget Drop**: across any proper physical division (`PhysicalDivisionResult.Valid`)
preceded by `m_trial` trial queries (`0` for early splits, `≤ w_1` or `≤ q_small` for trial
divisions) and `m_div` physical division queries, the sum of `m_trial + m_div` and all child
`totalPotential`s is bounded by the parent's `totalPotential`. -/
theorem totalPotential_division_drop {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    {n K k m_trial m_div : ℕ} {V : Fin n → CakeValuation}
    (hk2 : 2 ≤ k) (hkK : k ≤ K) (hkn : k ≤ n)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    {G G_div : BipOpenGraph (Fin k) (Fin k)} {B : Chart} {preScores : Fin k → Fin k → ℝ}
    {res : PhysicalDivisionResult k}
    (hG_div : G_div.edges ⊆ G.edges)
    (hsm_trial : K < K_0_cutoff T.C_star → m_trial ≤ T.q_small)
    (hlg_trial : K_0_cutoff T.C_star ≤ K → (m_trial : ℝ) ≤ GlobalComplexity.trialW T.C_w K 1)
    (hres : res.Valid D.C_div V buyers B G_div preScores m_div) :
    (∑ c : Fin res.numChildren,
      totalPotential T D n
        (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
        (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
        (res.child c).G) +
      (m_trial : ℝ) + (m_div : ℝ) ≤
      totalPotential T D n inPB inPT G := by
  have hC_ph_pos : 0 < phasePotentialConst T.C_w T.c_ord T.c_sp :=
    phasePotentialConst_pos T.C_w_pos T.c_ord_pos T.c_sp_pos
  rcases hres with ⟨hm1, _, _, _, _, _, _, hchild_bds, hdisj_B, _, hM_div, hmatch_range, _,
    hchild_props, _, _, ⟨e_plus, he_plus, hm_div_le⟩⟩
  have hsum_k : ∑ c : Fin res.numChildren, (res.child c).k_sub ≤ k :=
    sum_child_sizes_le (fun c => (res.child c).buyers) hdisj_B
  have hsup_lt : Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub) < k := by
    rw [Finset.sup_lt_iff (by omega : 0 < k)]
    exact fun c _ => (hchild_bds c).2
  have hs1 : 1 ≤ k - Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub) := by
    omega
  -- 1. Bound `divTailPotential` across the split:
  have hdiv_drop :
      (∑ c : Fin res.numChildren, divTailPotential D n (res.child c).k_sub (res.child c).G) +
        (m_div : ℝ) ≤ divTailPotential D n k G := by
    have hcubic := (cubic_split_step_finset_real Finset.univ
      (fun c : Fin res.numChildren => (res.child c).k_sub) hsum_k hs1).2
    have hG_div_le : G_div.numEdges ≤ G.numEdges := Finset.card_le_card hG_div
    have he_le :
        (e_plus : ℝ) + ∑ c : Fin res.numChildren, ((res.child c).G.numEdges : ℝ) ≤
          (G.numEdges : ℝ) := by
      have : e_plus + ∑ c : Fin res.numChildren, (res.child c).G.numEdges ≤ G.numEdges :=
        he_plus.trans hG_div_le
      exact_mod_cast this
    have hm_r : (m_div : ℝ) ≤ (D.C_div : ℝ) *
        ((k : ℝ) ^ 2 * (1 + ((k - Finset.univ.sup
            (fun c : Fin res.numChildren => (res.child c).k_sub) : ℕ) : ℝ)) +
          (k : ℝ) * (e_plus : ℝ)) := by
      exact_mod_cast hm_div_le
    have hke_le : (k : ℝ) * (e_plus : ℝ) ≤ (n : ℝ) * (e_plus : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (Nat.cast_nonneg _)
    have hC_nn : (0 : ℝ) ≤ (D.C_div : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hmul_cubic :
        (D.C_div : ℝ) * ((k : ℝ) ^ 2 * (1 + ((k - Finset.univ.sup
            (fun c : Fin res.numChildren => (res.child c).k_sub) : ℕ) : ℝ))) ≤
        2 * (D.C_div : ℝ) *
          ((k : ℝ) ^ 3 - ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ) ^ 3) := by
      calc (D.C_div : ℝ) * ((k : ℝ) ^ 2 * (1 + ((k - Finset.univ.sup
              (fun c : Fin res.numChildren => (res.child c).k_sub) : ℕ) : ℝ)))
          ≤ (D.C_div : ℝ) * (2 * ((k : ℝ) ^ 3 -
              ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hcubic hC_nn
        _ = 2 * (D.C_div : ℝ) *
              ((k : ℝ) ^ 3 - ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ) ^ 3) := by ring
    have hmul_ke :
        (D.C_div : ℝ) * ((k : ℝ) * (e_plus : ℝ)) ≤ (D.C_div : ℝ) * ((n : ℝ) * (e_plus : ℝ)) :=
      mul_le_mul_of_nonneg_left hke_le hC_nn
    have hmul_edges :
        (D.C_div : ℝ) * (n : ℝ) *
          ((e_plus : ℝ) + ∑ c : Fin res.numChildren, ((res.child c).G.numEdges : ℝ)) ≤
        (D.C_div : ℝ) * (n : ℝ) * (G.numEdges : ℝ) :=
      mul_le_mul_of_nonneg_left he_le (mul_nonneg hC_nn hn_nn)
    unfold divTailPotential
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  -- 2. Bound `modePotential` across the split:
  have hmode_drop :
      (∑ c : Fin res.numChildren,
        modePotential T
          (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
          (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
          (res.child c).G) + (m_trial : ℝ) ≤
        modePotential T inPB inPT G := by
    by_cases hK_lt : K < K_0_cutoff T.C_star
    · -- Small mode (`K < K_0_cutoff T.C_star`)
      have hnot_K₀ : ¬ K_0_cutoff T.C_star ≤ K := not_le.mpr hK_lt
      have hchild_sm : ∀ c : Fin res.numChildren,
          modePotential T
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
            (res.child c).G =
          smallPot T.q_small (res.child c).k_sub (res.child c).G := by
        intro c
        have hkc_lt : childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub <
            K_0_cutoff T.C_star := by
          have hfalse : ¬ (K_0_cutoff T.C_star ≤ K ∧ K < 2 * (res.child c).k_sub) :=
            fun h => hnot_K₀ h.1
          simp only [childPhaseK, hfalse, ↓reduceIte]
          exact lt_trans (hchild_bds c).2 (lt_of_le_of_lt hkK hK_lt)
        exact modePotential_of_lt T hkc_lt _ _ _
      simp_rw [hchild_sm]
      rw [modePotential_of_lt T hK_lt]
      have hm_r : (m_trial : ℝ) ≤ (T.q_small : ℝ) := Nat.cast_le.mpr (hsm_trial hK_lt)
      have hedges_sum : ∑ c : Fin res.numChildren, (res.child c).G.numEdges ≤ G.numEdges := by
        have hG_div_le : G_div.numEdges ≤ G.numEdges := Finset.card_le_card hG_div
        omega
      have h2k_sum :
          (∑ c : Fin res.numChildren, (2 * (res.child c).k_sub - 1)) + 1 ≤ 2 * k - 1 := by
        rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_ge2
        · have hc0 : Fin res.numChildren := ⟨0, by omega⟩
          have huniv : (Finset.univ : Finset (Fin res.numChildren)) = {hc0} := by
            ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by omega)
          rw [huniv, Finset.sum_singleton]
          have hlt0 : (res.child hc0).k_sub < k := (hchild_bds hc0).2
          have hge0 : 1 ≤ (res.child hc0).k_sub := (hchild_bds hc0).1
          omega
        · have h1 :
              (∑ c : Fin res.numChildren, (2 * (res.child c).k_sub - 1)) +
                ∑ _c : Fin res.numChildren, 1 =
              2 * ∑ c : Fin res.numChildren, (res.child c).k_sub := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have := (hchild_bds c).1
            omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at h1
          omega
      unfold smallPot
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have he_r :
          ∑ c : Fin res.numChildren, ((res.child c).G.numEdges : ℝ) ≤ (G.numEdges : ℝ) := by
        exact_mod_cast hedges_sum
      have hk_r :
          (∑ c : Fin res.numChildren, ((2 * (res.child c).k_sub - 1 : ℕ) : ℝ)) + 1 ≤
            ((2 * k - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2k_sum
      have hq_nn : (0 : ℝ) ≤ (T.q_small : ℝ) := Nat.cast_nonneg _
      have hmul_sm :
          (T.q_small : ℝ) *
            ((∑ c : Fin res.numChildren, ((res.child c).G.numEdges : ℝ) +
                ∑ c : Fin res.numChildren, ((2 * (res.child c).k_sub - 1 : ℕ) : ℝ)) + 1) ≤
          (T.q_small : ℝ) * ((G.numEdges : ℝ) + ((2 * k - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hq_nn
      linarith
    · -- Large-phase mode (`K_0_cutoff T.C_star ≤ K`)
      have hK₀ : K_0_cutoff T.C_star ≤ K := Nat.le_of_not_lt hK_lt
      have hK1 : 1 ≤ K := le_trans (by have := two_le_K_0_cutoff T.C_star; omega) hK₀
      have hm_r : (m_trial : ℝ) ≤ GlobalComplexity.trialW T.C_w K 1 := hlg_trial hK₀
      have hnoncont_le : ∀ c : Fin res.numChildren, 2 * (res.child c).k_sub ≤ K →
          modePotential T
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
            (res.child c).G ≤
          2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
              ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 +
            (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) * ((res.child c).k_sub : ℝ) := by
        intro c h2le
        have hnot_cont : ¬ (K_0_cutoff T.C_star ≤ K ∧ K < 2 * (res.child c).k_sub) :=
          fun h => by omega
        have hKc_eq : childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub =
            (res.child c).k_sub := by
          simp [childPhaseK, hnot_cont]
        by_cases hkc_sm : (res.child c).k_sub < K_0_cutoff T.C_star
        · have hKc_lt : childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub <
              K_0_cutoff T.C_star := hKc_eq.symm ▸ hkc_sm
          rw [modePotential_of_lt T hKc_lt]
          have hsm_ub : smallPot T.q_small (res.child c).k_sub (res.child c).G ≤
              ((T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ)) *
                ((res.child c).k_sub : ℝ) :=
            smallPot_le_linear (q_small := T.q_small) hkc_sm _
          have hextra : 0 ≤ 2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
              ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 := by positivity
          linarith
        · have hkc_ge : K_0_cutoff T.C_star ≤ (res.child c).k_sub := Nat.le_of_not_lt hkc_sm
          have hKc_ge : K_0_cutoff T.C_star ≤
              childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub := hKc_eq.symm ▸ hkc_ge
          have hph_eq := phasePotential_childPhaseEmb_noncont
            (C_w := T.C_w) (c_ord := T.c_ord) (c_sp := T.c_sp) hnot_cont
            inPB inPT (res.child c).buyers (res.child c).titles (res.child c).G
          rw [modePotential_of_le T hKc_ge, hph_eq, hKc_eq]
          have hph_ub : phasePotential T.C_w T.c_ord T.c_sp
              (Function.Embedding.refl (Fin (res.child c).k_sub))
              (Function.Embedding.refl (Fin (res.child c).k_sub))
              (res.child c).G ≤
              phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ) ^ 3 :=
            phasePotential_le_cubic T.C_w_pos.le T.c_ord_pos T.c_sp_pos hkc_ge le_rfl _ _ _
          have hK_ge_2kc : 2 * ((res.child c).k_sub : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2le
          have hK2_ge : 4 * ((res.child c).k_sub : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
            calc 4 * ((res.child c).k_sub : ℝ) ^ 2
                = (2 * ((res.child c).k_sub : ℝ)) ^ 2 := by ring
              _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK_ge_2kc 2
          have h8 : 3 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ) ^ 3 ≤
              2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 := by
            have h1 :
                8 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ) ^ 3 ≤
                2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                  ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 := by
              calc 8 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ) ^ 3
                  = (2 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ)) *
                      (4 * ((res.child c).k_sub : ℝ) ^ 2) := by ring
                _ ≤ (2 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ)) *
                      (K : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left hK2_ge (by positivity)
                _ = 2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                      ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 := by ring
            have hkc_nn : (0 : ℝ) ≤ phasePotentialConst T.C_w T.c_ord T.c_sp *
                ((res.child c).k_sub : ℝ) ^ 3 := by positivity
            linarith
          have hrew_cube :
              2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                ((res.child c).k_sub : ℝ) * ((res.child c).k_sub : ℝ) ^ 2 =
              2 * phasePotentialConst T.C_w T.c_ord T.c_sp * ((res.child c).k_sub : ℝ) ^ 3 := by
            ring
          linarith
      -- Linear entrant-pool inequality across all children:
      have hpool_split :
          ∑ c : Fin res.numChildren,
            (2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 +
              (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) *
                ((res.child c).k_sub : ℝ)) ≤
            2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (k : ℝ) * (K : ℝ) ^ 2 +
              (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) * (k : ℝ) := by
        have hsum_r : ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast hsum_k
        have hrew :
            ∑ c : Fin res.numChildren,
              (2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                  ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) *
                  ((res.child c).k_sub : ℝ)) =
            (2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (K : ℝ) ^ 2 +
              (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ)) *
              ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hrew]
        have hfac_nn : 0 ≤ 2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (K : ℝ) ^ 2 +
            (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) := by positivity
        calc (2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ)) *
              ∑ c : Fin res.numChildren, ((res.child c).k_sub : ℝ)
            ≤ (2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_r hfac_nn
          _ = 2 * phasePotentialConst T.C_w T.c_ord T.c_sp * (k : ℝ) * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) * (k : ℝ) := by ring
      -- Split on whether a phase-continuing child (`K < 2 * (res.child c).k_sub`) exists:
      by_cases hex_cont : ∃ c : Fin res.numChildren, K < 2 * (res.child c).k_sub
      · obtain ⟨c₀, hc₀⟩ := hex_cont
        have hc₀_uniq : ∀ c : Fin res.numChildren, c ≠ c₀ → 2 * (res.child c).k_sub ≤ K := by
          intro c hne
          have hpair : (res.child c).k_sub + (res.child c₀).k_sub ≤
              ∑ c' : Fin res.numChildren, (res.child c').k_sub := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
            have hmem : c ∈ (Finset.univ : Finset (Fin res.numChildren)).erase c₀ :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩
            have hsingle : (res.child c).k_sub ≤
                ∑ c' ∈ (Finset.univ : Finset (Fin res.numChildren)).erase c₀,
                  (res.child c').k_sub :=
              Finset.single_le_sum (f := fun c' => (res.child c').k_sub)
                (fun _ _ => Nat.zero_le _) hmem
            omega
          omega
        have hc₀_cond : K_0_cutoff T.C_star ≤ K ∧ K < 2 * (res.child c₀).k_sub := ⟨hK₀, hc₀⟩
        have hKc₀_eq : childPhaseK (K_0_cutoff T.C_star) K (res.child c₀).k_sub = K := by
          simp [childPhaseK, hc₀_cond]
        have hc₀_mode :
            modePotential T
              (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c₀).buyers)
              (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c₀).titles)
              (res.child c₀).G =
            phasePotential T.C_w T.c_ord T.c_sp
              ((res.child c₀).buyers.trans inPB)
              ((res.child c₀).titles.trans inPT)
              (res.child c₀).G +
            (2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                ((res.child c₀).k_sub : ℝ) * (K : ℝ) ^ 2 +
              (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) *
                ((res.child c₀).k_sub : ℝ)) := by
          have hKc₀_ge : K_0_cutoff T.C_star ≤
              childPhaseK (K_0_cutoff T.C_star) K (res.child c₀).k_sub := hKc₀_eq.symm ▸ hK₀
          have hph_eq := phasePotential_childPhaseEmb_cont
            (C_w := T.C_w) (c_ord := T.c_ord) (c_sp := T.c_sp) hc₀_cond
            inPB inPT (res.child c₀).buyers (res.child c₀).titles (res.child c₀).G
          rw [modePotential_of_le T hKc₀_ge, hph_eq, hKc₀_eq]
          ring
        have hph_drop :
            phasePotential T.C_w T.c_ord T.c_sp
              ((res.child c₀).buyers.trans inPB)
              ((res.child c₀).titles.trans inPT)
              (res.child c₀).G +
              GlobalComplexity.trialW T.C_w K 1 ≤
            phasePotential T.C_w T.c_ord T.c_sp inPB inPT G :=
          phasePotential_division_drop T.C_w_pos.le T.c_ord_pos T.c_sp_pos hK1
            (hchild_bds c₀).2 inPB inPT (res.child c₀).buyers (res.child c₀).titles
            hG_div hM_div (hchild_props c₀).1 (hmatch_range c₀)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), hc₀_mode]
        have herase_le :
            ∑ c ∈ (Finset.univ : Finset (Fin res.numChildren)).erase c₀,
              modePotential T
                (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
                (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
                (res.child c).G ≤
            ∑ c ∈ (Finset.univ : Finset (Fin res.numChildren)).erase c₀,
              (2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                  ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) *
                  ((res.child c).k_sub : ℝ)) :=
          Finset.sum_le_sum fun c hc =>
            hnoncont_le c (hc₀_uniq c (Finset.mem_erase.mp hc).1)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at hpool_split
        rw [modePotential_of_le T hK₀]
        linarith
      · push Not at hex_cont
        have hall_le :
            ∑ c : Fin res.numChildren,
              modePotential T
                (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
                (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
                (res.child c).G ≤
            ∑ c : Fin res.numChildren,
              (2 * phasePotentialConst T.C_w T.c_ord T.c_sp *
                  ((res.child c).k_sub : ℝ) * (K : ℝ) ^ 2 +
                (T.q_small : ℝ) * ((K_0_cutoff T.C_star + 2 : ℕ) : ℝ) *
                  ((res.child c).k_sub : ℝ)) :=
          Finset.sum_le_sum fun c _ => hnoncont_le c (hex_cont c)
        have hph_ge_w1 : GlobalComplexity.trialW T.C_w K 1 ≤
            phasePotential T.C_w T.c_ord T.c_sp inPB inPT G :=
          trialW_one_le_phasePotential T.C_w_pos.le T.c_ord_pos T.c_sp_pos
            (le_trans (two_le_K_0_cutoff T.C_star) hK₀) (by omega) inPB inPT G
        rw [modePotential_of_le T hK₀]
        linarith
  unfold totalPotential
  rw [Finset.sum_add_distrib]
  linarith

/-- Explicit global cubic constant `C_total(T, D) ≥ 1` bounding `n + totalPotential` at the root
by `C_total * n^3` for all `n ≥ 1`. -/
noncomputable def cubicProtocolConst {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom) : ℕ :=
  let K₀ := K_0_cutoff T.C_star
  let C_ph := phasePotentialConst T.C_w T.c_ord T.c_sp
  let C_sm := (T.q_small : ℝ) * ((K₀ + 2 : ℕ) : ℝ)
  ⌈3 * C_ph + C_sm + 3 * (D.C_div : ℝ) + 1⌉₊ + 1

/-- Root budget bound: for `1 ≤ p ≤ n`, `n + totalPotential` on the complete `p × p` graph is at
most `cubicProtocolConst T D * n^3`. -/
lemma root_totalPotential_add_le_cubic {c_r b_0 C_ref C_atom : ℕ}
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom)
    {n p : ℕ} (hn1 : 1 ≤ n) (_hp1 : 1 ≤ p) (hpn : p ≤ n)
    (G₀ : BipOpenGraph (Fin p) (Fin p)) :
    (n : ℝ) + totalPotential T D n
      (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p)) G₀ ≤
      ((cubicProtocolConst T D * n ^ 3 : ℕ) : ℝ) := by
  set K₀ := K_0_cutoff T.C_star
  set C_ph := phasePotentialConst T.C_w T.c_ord T.c_sp
  set C_sm := (T.q_small : ℝ) * ((K₀ + 2 : ℕ) : ℝ)
  have hC_ph_pos : 0 < C_ph := phasePotentialConst_pos T.C_w_pos T.c_ord_pos T.c_sp_pos
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hp_le_n : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpn
  have hp3_le : (p : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_n 3
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have h2 : n ≤ n * n ^ 2 := Nat.le_mul_of_pos_right n (by omega)
    have h3 : n ≤ n ^ 3 := by linarith [show n * n ^ 2 = n ^ 3 by ring]
    exact_mod_cast h3
  have hp_le_n3 : (p : ℝ) ≤ (n : ℝ) ^ 3 := le_trans hp_le_n hn_le_n3
  have he_le : (G₀.numEdges : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : G₀.numEdges ≤ n ^ 2 := by
      calc G₀.edges.card ≤ Fintype.card (Fin p × Fin p) := Finset.card_le_univ _
        _ = p * p := by simp
        _ ≤ n * n := Nat.mul_le_mul hpn hpn
        _ = n ^ 2 := (sq n).symm
    exact_mod_cast this
  have htail_ub : divTailPotential D n p G₀ ≤ 3 * (D.C_div : ℝ) * (n : ℝ) ^ 3 := by
    unfold divTailPotential
    have h1 : 2 * (D.C_div : ℝ) * (p : ℝ) ^ 3 ≤ 2 * (D.C_div : ℝ) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hp3_le (by positivity)
    have h2 : (D.C_div : ℝ) * (n : ℝ) * (G₀.numEdges : ℝ) ≤ (D.C_div : ℝ) * (n : ℝ) ^ 3 := by
      calc (D.C_div : ℝ) * (n : ℝ) * (G₀.numEdges : ℝ)
          ≤ (D.C_div : ℝ) * (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = (D.C_div : ℝ) * (n : ℝ) ^ 3 := by ring
    linarith
  have hmode_ub : modePotential T
      (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p)) G₀ ≤
      (3 * C_ph + C_sm) * (n : ℝ) ^ 3 := by
    unfold modePotential
    dsimp only
    split_ifs with hlt
    · have hsm := smallPot_le_linear (q_small := T.q_small) hlt G₀
      have h1 : C_sm * (p : ℝ) ≤ C_sm * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hp_le_n3 (by positivity)
      have h2 : 0 ≤ 3 * C_ph * (n : ℝ) ^ 3 := by positivity
      dsimp only [C_ph, C_sm, K₀] at hsm h1 h2 ⊢
      linarith
    · have hph := phasePotential_le_cubic T.C_w_pos.le T.c_ord_pos T.c_sp_pos
        (Nat.le_of_not_lt hlt) le_rfl
        (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p)) G₀
      have h1 : 3 * C_ph * (p : ℝ) ^ 3 ≤ 3 * C_ph * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hp3_le (by positivity)
      have h2 : C_sm * (p : ℝ) ≤ C_sm * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hp_le_n3 (by positivity)
      have hrew : 2 * C_ph * (p : ℝ) * (p : ℝ) ^ 2 = 2 * C_ph * (p : ℝ) ^ 3 := by ring
      dsimp only [C_ph, C_sm, K₀] at hph h1 h2 hrew ⊢
      linarith
  have hceil : 3 * C_ph + C_sm + 3 * (D.C_div : ℝ) + 1 ≤ (cubicProtocolConst T D : ℝ) := by
    let X : ℝ := 3 * C_ph + C_sm + 3 * (D.C_div : ℝ) + 1
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (cubicProtocolConst T D : ℝ) = (⌈X⌉₊ : ℝ) + 1 := by
      unfold cubicProtocolConst
      dsimp only [X, C_ph, C_sm, K₀]
      exact Nat.cast_add ⌈X⌉₊ 1
    dsimp only [X] at h1 h2
    linarith
  have hprod : (3 * C_ph + C_sm + 3 * (D.C_div : ℝ) + 1) * (n : ℝ) ^ 3 ≤
      (cubicProtocolConst T D : ℝ) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hceil (by positivity)
  unfold totalPotential
  push_cast
  linarith

/-! ## Section 5: Recursive Positive-Population Solver (`solveSubproblem`) & Exact Envy-Freeness -/

/-- Lexicographic termination measure `(k, |G|)` of a positive-population subproblem
(Section 3.4(c)). -/
def subproblemMeasure {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) : ℕ × ℕ :=
  (k, G.numEdges)

/-- One strict step in the subproblem recursion: either an edge-deleting continuation at fixed
population `k` (`|G'| < |G|`) or a proper physical division to a smaller positive population
(`k' < k`). -/
abbrev SubproblemStep : (ℕ × ℕ) → (ℕ × ℕ) → Prop :=
  VerifiedReturns.GenuineStep

/-- Well-foundedness of `SubproblemStep` on `(k, |G|)` (`VerifiedReturns.genuineStep_wellFounded`). -/
theorem subproblemStep_wellFounded : WellFounded (fun y x => SubproblemStep x y) :=
  VerifiedReturns.genuineStep_wellFounded

lemma subproblemStep_of_continuation {k : ℕ} {G G' : BipOpenGraph (Fin k) (Fin k)}
    (h : G'.numEdges < G.numEdges) :
    SubproblemStep (subproblemMeasure G) (subproblemMeasure G') :=
  Or.inl ⟨rfl, h⟩

lemma subproblemStep_of_division {k k' : ℕ}
    (G : BipOpenGraph (Fin k) (Fin k)) (G' : BipOpenGraph (Fin k') (Fin k'))
    (h : k' < k) :
    SubproblemStep (subproblemMeasure G) (subproblemMeasure G') :=
  Or.inr h

/-- Subproblem guard invariant (Sections 3.1 & 3.4(c)): every closed buyer-title comparison
`(a, b) ∉ G.edges` is witnessed by an open comparison `(a, w) ∈ G.edges` whose accumulated score
lead over `b` covers buyer `a`'s value of the entire remaining `bank`. -/
def SubproblemGuard {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (scores : Fin k → Fin k → ℝ) : Prop :=
  ∀ a b : Fin k, (a, b) ∉ G.edges →
    ∃ w : Fin k, (a, w) ∈ G.edges ∧
      (V (buyers a)).val bank.toSet ≤ scores a w - scores a b

/-- Semantic postcondition of `solveSubproblem` on `(buyers, bank, scores)`:
returns `(adds, μ)` where `adds : Fin k → Set ℝ` partitions `bank.toSet` into `k` pairwise-disjoint
`IsCakeBundle`s and `μ : Fin k ≃ Fin k` assigns every active buyer `a` a final title `μ a` that
beats or ties every title `b : Fin k` after adding `adds` to `scores`. -/
def SubproblemPost {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (out : (Fin k → Set ℝ) × (Fin k ≃ Fin k)) : Prop :=
  (∀ b : Fin k, IsCakeBundle (out.1 b)) ∧
  (Pairwise fun b₁ b₂ : Fin k => Disjoint (out.1 b₁) (out.1 b₂)) ∧
  (⋃ b : Fin k, out.1 b) = bank.toSet ∧
  (∀ a b : Fin k,
    scores a b + (V (buyers a)).val (out.1 b) ≤
      scores a (out.2 a) + (V (buyers a)).val (out.1 (out.2 a)))

lemma subproblemGuard_of_complete {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (bank : Chart) (scores : Fin k → Fin k → ℝ) :
    SubproblemGuard V buyers ⟨Finset.univ⟩ bank scores := by
  intro a b hnot
  exact False.elim (hnot (Finset.mem_univ (a, b)))

private lemma val_grant_add_rem_le {k : ℕ} (v : CakeValuation)
    (grants : Fin k → Chart) (rem bank : Chart)
    (hdisj : ∀ b : Fin k, Disjoint (grants b).toSet rem.toSet)
    (hcov : (⋃ b : Fin k, (grants b).toSet) ∪ rem.toSet = bank.toSet)
    (b : Fin k) :
    v.val (grants b).toSet + v.val rem.toSet ≤ v.val bank.toSet := by
  rw [← v.val_union_disjoint (hdisj b) (Chart.measurableSet_toSet rem)]
  refine v.val_mono ?_
  rw [← hcov]
  exact Set.union_subset_union_left rem.toSet (Set.subset_iUnion (fun b' => (grants b').toSet) b)

/-- `SubproblemGuard` is preserved across any verified `.continuation` step (whose witness lead on
newly deleted edges is `> 12 v_a(tail) ≥ v_a(tail)`). -/
lemma subproblemGuard_of_continuation {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G G' : BipOpenGraph (Fin k) (Fin k)}
    {bank tail : Chart} {grants : Fin k → Chart}
    {scores newScores : Fin k → Fin k → ℝ} {M' : Fin k ≃ Fin k}
    (hG : SubproblemGuard V buyers G bank scores)
    (hdisj : ∀ b : Fin k, Disjoint (grants b).toSet tail.toSet)
    (hcov : (⋃ b : Fin k, (grants b).toSet) ∪ tail.toSet = bank.toSet)
    (hscores : ∀ a b : Fin k, newScores a b = scores a b + (V (buyers a)).val (grants b).toSet)
    (hM' : G'.IsPerfectMatching M')
    (hdel : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
      12 * (V (buyers a)).val tail.toSet < newScores a (M' a) - newScores a b) :
    SubproblemGuard V buyers G' tail newScores := by
  intro a b hnot'
  have htail_nn : 0 ≤ (V (buyers a)).val tail.toSet := (V (buyers a)).val_nonneg _
  by_cases he : (a, b) ∈ G.edges
  · have h12 := hdel a b he hnot'
    exact ⟨M' a, hM' a, by linarith⟩
  · obtain ⟨w₀, hw₀, hlead₀⟩ := hG a b he
    have hsum := val_grant_add_rem_le (V (buyers a)) grants tail bank hdisj hcov b
    have hgw₀ : 0 ≤ (V (buyers a)).val (grants w₀).toSet := (V (buyers a)).val_nonneg _
    have hnb := hscores a b
    have hnw₀ := hscores a w₀
    by_cases hw₀' : (a, w₀) ∈ G'.edges
    · exact ⟨w₀, hw₀', by linarith⟩
    · have h12 := hdel a w₀ hw₀ hw₀'
      exact ⟨M' a, hM' a, by linarith⟩

/-- `SubproblemGuard` is preserved from `(G, bank, scores)` to `(G_div, remBank, preScores)` at a
trial `.division` return. -/
lemma subproblemGuard_of_trial_division {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G G_div : BipOpenGraph (Fin k) (Fin k)}
    {bank remBank : Chart} {preGrants : Fin k → Chart}
    {scores preScores : Fin k → Fin k → ℝ}
    (hG : SubproblemGuard V buyers G bank scores)
    (hdisj : ∀ b : Fin k, Disjoint (preGrants b).toSet remBank.toSet)
    (hcov : (⋃ b : Fin k, (preGrants b).toSet) ∪ remBank.toSet = bank.toSet)
    (hscores : ∀ a b : Fin k, preScores a b = scores a b + (V (buyers a)).val (preGrants b).toSet)
    (hdel : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
      ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
        (V (buyers a)).val remBank.toSet ≤ preScores a w - preScores a b) :
    SubproblemGuard V buyers G_div remBank preScores := by
  intro a b hnot_div
  by_cases he : (a, b) ∈ G.edges
  · exact hdel a b he hnot_div
  · obtain ⟨w₀, hw₀, hlead₀⟩ := hG a b he
    have hsum := val_grant_add_rem_le (V (buyers a)) preGrants remBank bank hdisj hcov b
    have hgw₀ : 0 ≤ (V (buyers a)).val (preGrants w₀).toSet := (V (buyers a)).val_nonneg _
    have hpb := hscores a b
    have hpw₀ := hscores a w₀
    by_cases hw₀_div : (a, w₀) ∈ G_div.edges
    · exact ⟨w₀, hw₀_div, by linarith⟩
    · obtain ⟨w₁, hw₁_div, hlead₁⟩ := hdel a w₀ hw₀ hw₀_div
      have hrem_nn : 0 ≤ (V (buyers a)).val remBank.toSet := (V (buyers a)).val_nonneg _
      exact ⟨w₁, hw₁_div, by linarith⟩

/-- Prepending disjoint prefix chart grants `grants` (from `.continuation` or `.division`) to a
valid solution `(remAdds, μ)` on the remaining subchart `rem` yields a valid solution on `bank`. -/
lemma subproblemPost_prepend_grants {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {bank rem : Chart}
    {grants : Fin k → Chart} {scores nextScores : Fin k → Fin k → ℝ}
    {remAdds : Fin k → Set ℝ} {μ : Fin k ≃ Fin k}
    (hg_val : ∀ b : Fin k, (grants b).Valid)
    (hg_disj : Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet)
    (hg_rem : ∀ b : Fin k, Disjoint (grants b).toSet rem.toSet)
    (hcov : (⋃ b : Fin k, (grants b).toSet) ∪ rem.toSet = bank.toSet)
    (hscores : ∀ a b : Fin k, nextScores a b = scores a b + (V (buyers a)).val (grants b).toSet)
    (hpost : SubproblemPost V buyers rem nextScores (remAdds, μ)) :
    SubproblemPost V buyers bank scores (fun b => (grants b).toSet ∪ remAdds b, μ) := by
  rcases hpost with ⟨hrem_bun, hrem_disj, hrem_cov, hrem_ef⟩
  have hsub : ∀ b : Fin k, remAdds b ⊆ rem.toSet := fun b => by
    rw [← hrem_cov]; exact Set.subset_iUnion remAdds b
  refine ⟨fun b => VerifiedReturns.IsCakeBundle.union (hg_val b).isCakeBundle (hrem_bun b),
    VerifiedReturns.disjoint_add_grants hg_disj hg_rem hrem_disj hsub, ?_, ?_⟩
  · rw [Set.iUnion_union_distrib, hrem_cov, hcov]
  · intro a b
    have hval : ∀ b' : Fin k,
        scores a b' + (V (buyers a)).val ((grants b').toSet ∪ remAdds b') =
          nextScores a b' + (V (buyers a)).val (remAdds b') := by
      intro b'
      rw [(V (buyers a)).val_union_disjoint ((hg_rem b').mono_right (hsub b'))
        (hrem_bun b').measurableSet, hscores a b', add_assoc]
    rw [hval b, hval (μ a)]
    exact hrem_ef a b

/-- Base case `k = 1` (`0` queries): awarding the entire `bank` to the sole title satisfies
`SubproblemPost`. -/
lemma subproblemPost_base_one {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {bank : Chart} {scores : Fin k → Fin k → ℝ}
    (hk1 : k = 1) (hbank : bank.Valid) :
    SubproblemPost V buyers bank scores (fun _ => bank.toSet, Equiv.refl (Fin k)) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun _ => hbank.isCakeBundle, ?_, Set.iUnion_const bank.toSet, ?_⟩
  · intro b₁ b₂ hne
    exact False.elim (hne (Fin.ext (by omega)))
  · intro a b
    have hba : b = a := Fin.ext (by omega)
    subst hba
    exact le_rfl

/-- Bridge to `ChartsAndIntervals.allNullBankCompletion` when all active buyers value `bank` at `0`:
a constant fractional completion on `bank` exists and preserves exact open favorites at `M₀`. -/
lemma allNullBank_fractional_completion_exists {n k : ℕ} (hk1 : 1 ≤ k)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k}
    (hbank : bank.Valid)
    (hall0 : ∀ a : Fin k, (V (buyers a)).val bank.toSet = 0)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet) :
    ∃ f : Fin k → StepFn bank,
      (∀ b r, 0 ≤ f b r) ∧
      (∀ r, 1 - ∑ b : Fin k, f b r = 0) ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + stepIntegral bank (f b) (V (buyers a)) ≤
          scores a (M₀ a) + stepIntegral bank (f (M₀ a)) (V (buyers a))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  obtain ⟨f, hf_nn, hf_exh, _, hf_fav⟩ :=
    allNullBankCompletion bank 1 G scores (fun a => V (buyers a)) M₀
      (fun _ => zero_le_one) hM₀
      (fun a => (stepIntegral_one hbank (V (buyers a))).trans (hall0 a))
      (fun a b he => by
        have hle := (G.sub_le_rowShortfall scores M₀ he).trans (hshort a)
        rw [hall0 a, mul_zero] at hle
        linarith)
  refine ⟨f, hf_nn, hf_exh, fun a b he => ?_⟩
  have h := hf_fav a b he
  simpa using h

/-- All-null bank physical completion (`0` queries): when every active buyer values `bank` at `0`,
placing `bank.toSet` on title `0` and keeping matching `M₀` satisfies `SubproblemPost`. -/
lemma subproblemPost_all_null {n k : ℕ} (hk1 : 1 ≤ k)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores trueScores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k}
    (hbank : bank.Valid)
    (hall0 : ∀ a : Fin k, (V (buyers a)).val bank.toSet = 0)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet)
    (hagree : ∀ a b : Fin k, (a, b) ∈ G.edges → scores a b = trueScores a b)
    (hG : SubproblemGuard V buyers G bank trueScores) :
    SubproblemPost V buyers bank trueScores
      (fun b => if b = ⟨0, hk1⟩ then bank.toSet else ∅, M₀) := by
  have hval0 : ∀ (a b : Fin k),
      (V (buyers a)).val (if b = ⟨0, hk1⟩ then bank.toSet else ∅) = 0 := by
    intro a b
    have hsub : (if b = ⟨0, hk1⟩ then bank.toSet else ∅) ⊆ bank.toSet := by
      split_ifs
      · exact Set.Subset.rfl
      · exact Set.empty_subset _
    exact le_antisymm (((V (buyers a)).val_mono hsub).trans_eq (hall0 a))
      ((V (buyers a)).val_nonneg _)
  have hopen_fav : ∀ (a b : Fin k), (a, b) ∈ G.edges → trueScores a b ≤ trueScores a (M₀ a) := by
    intro a b he
    have hle := (G.sub_le_rowShortfall scores M₀ he).trans (hshort a)
    rw [hall0 a, mul_zero, hagree a b he, hagree a (M₀ a) (hM₀ a)] at hle
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    dsimp only
    split_ifs
    · exact hbank.isCakeBundle
    · exact VerifiedReturns.isCakeBundle_empty
  · intro b₁ b₂ hne
    dsimp only
    by_cases hb₁ : b₁ = ⟨0, hk1⟩
    · have hb₂ : b₂ ≠ ⟨0, hk1⟩ := fun h => hne (hb₁.trans h.symm)
      simp only [hb₂, ↓reduceIte]
      exact Set.disjoint_empty _
    · simp only [hb₁, ↓reduceIte]
      exact Set.empty_disjoint _
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      split_ifs at hb
      · exact hb
      · exact False.elim hb
    · intro hx
      exact ⟨⟨0, hk1⟩, by simp only [↓reduceIte]; exact hx⟩
  · intro a b
    dsimp only
    rw [hval0 a b, hval0 a (M₀ a), add_zero, add_zero]
    by_cases he : (a, b) ∈ G.edges
    · exact hopen_fav a b he
    · obtain ⟨w, hw, hlead⟩ := hG a b he
      have hw_fav := hopen_fav a w hw
      rw [hall0 a] at hlead
      linarith

/-- Verified trial `.completion` satisfies `SubproblemPost` across all open and closed rivals. -/
lemma subproblemPost_trial_completion {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)}
    {bank : Chart} {scores trueScores : Fin k → Fin k → ℝ}
    {grants : Fin k → Chart} {M_fin : Fin k ≃ Fin k}
    (hg_val : ∀ b : Fin k, (grants b).Valid)
    (hg_disj : Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet)
    (hg_cov : (⋃ b : Fin k, (grants b).toSet) = bank.toSet)
    (hM_fin : G.IsPerfectMatching M_fin)
    (hfav : ∀ a b : Fin k, (a, b) ∈ G.edges →
      scores a b + (V (buyers a)).val (grants b).toSet ≤
        scores a (M_fin a) + (V (buyers a)).val (grants (M_fin a)).toSet)
    (hagree : ∀ a b : Fin k, (a, b) ∈ G.edges → scores a b = trueScores a b)
    (hG : SubproblemGuard V buyers G bank trueScores) :
    SubproblemPost V buyers bank trueScores (fun b => (grants b).toSet, M_fin) := by
  have hfav_true : ∀ a b : Fin k, (a, b) ∈ G.edges →
      trueScores a b + (V (buyers a)).val (grants b).toSet ≤
        trueScores a (M_fin a) + (V (buyers a)).val (grants (M_fin a)).toSet := by
    intro a b he
    have h := hfav a b he
    rwa [hagree a b he, hagree a (M_fin a) (hM_fin a)] at h
  refine ⟨fun b => (hg_val b).isCakeBundle, hg_disj, hg_cov, fun a b => ?_⟩
  by_cases he : (a, b) ∈ G.edges
  · exact hfav_true a b he
  · obtain ⟨w, hw, hlead⟩ := hG a b he
    have hsub_b : (grants b).toSet ⊆ bank.toSet := by
      rw [← hg_cov]; exact Set.subset_iUnion (fun b' => (grants b').toSet) b
    have hgb_le : (V (buyers a)).val (grants b).toSet ≤ (V (buyers a)).val bank.toSet :=
      (V (buyers a)).val_mono hsub_b
    have hgw_nn : 0 ≤ (V (buyers a)).val (grants w).toSet := (V (buyers a)).val_nonneg _
    have hfw := hfav_true a w hw
    linarith

/-! ### Division Assembly (`assembleDivisionAdds`, `assembleDivisionMatching`) & Cross-Part Guards -/

/-- Structural (`V`-free) matching consistency predicate on a `PhysicalDivisionResult k`, satisfied
by every valid physical division (`PhysicalDivisionResult.Valid`). -/
def PhysicalDivisionResult.WellFormedMatch {k : ℕ} (res : PhysicalDivisionResult k) : Prop :=
  (Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers)) ∧
  (Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).titles) (Set.range (res.child c₂).titles)) ∧
  (∀ (c : Fin res.numChildren) (a : Fin k),
    a ∈ Set.range (res.child c).buyers ↔ res.M_div a ∈ Set.range (res.child c).titles)

private lemma child_eq_of_mem_disjoint {k m : ℕ} {k_sub : Fin m → ℕ}
    {emb : ∀ c : Fin m, Fin (k_sub c) ↪ Fin k}
    (hdisj : Pairwise fun c₁ c₂ : Fin m =>
      Disjoint (Set.range (emb c₁)) (Set.range (emb c₂)))
    {c₁ c₂ : Fin m} {x₁ : Fin (k_sub c₁)} {x₂ : Fin (k_sub c₂)}
    (hEq : emb c₁ x₁ = emb c₂ x₂) :
    c₁ = c₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) ⟨x₁, rfl⟩ ⟨x₂, hEq.symm⟩

private lemma apply_child_of_emb_eq {k m : ℕ} {k_sub : Fin m → ℕ} {α : Type*}
    {emb : ∀ c : Fin m, Fin (k_sub c) ↪ Fin k}
    (hdisj : Pairwise fun c₁ c₂ : Fin m =>
      Disjoint (Set.range (emb c₁)) (Set.range (emb c₂)))
    (f : ∀ c : Fin m, Fin (k_sub c) → α)
    {c₁ c₂ : Fin m} {x₁ : Fin (k_sub c₁)} {x₂ : Fin (k_sub c₂)}
    (hEq : emb c₁ x₁ = emb c₂ x₂) :
    f c₁ x₁ = f c₂ x₂ := by
  have hc : c₁ = c₂ := child_eq_of_mem_disjoint hdisj hEq
  subst hc
  rw [(emb c₁).injective hEq]

/-- Recursive child cake additions routed to each parent title `b : Fin k` (`∅` for frozen titles). -/
noncomputable def assembleExtraAdds {k : ℕ} (res : PhysicalDivisionResult k)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (b : Fin k) : Set ℝ :=
  if h : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
      (res.child c).titles b' = b
  then
    (childOut h.choose).1 h.choose_spec.choose
  else
    ∅

/-- Total physical cake additions `divGrants b ∪ assembleExtraAdds res childOut b` on `B`. -/
noncomputable def assembleDivisionAdds {k : ℕ} (res : PhysicalDivisionResult k)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (b : Fin k) : Set ℝ :=
  (res.divGrants b).toSet ∪ assembleExtraAdds res childOut b

lemma assembleExtraAdds_apply_child {k : ℕ} {res : PhysicalDivisionResult k}
    (hdisj_T : Pairwise fun c₁ c₂ : Fin res.numChildren =>
      Disjoint (Set.range (res.child c₁).titles) (Set.range (res.child c₂).titles))
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub) :
    assembleExtraAdds res childOut ((res.child c).titles b') = (childOut c).1 b' := by
  have hex : ∃ (c₁ : Fin res.numChildren) (b₁ : Fin (res.child c₁).k_sub),
      (res.child c₁).titles b₁ = (res.child c).titles b' := ⟨c, b', rfl⟩
  unfold assembleExtraAdds
  simp only [hex, ↓reduceDIte]
  exact apply_child_of_emb_eq hdisj_T (fun c'' x => (childOut c'').1 x)
    hex.choose_spec.choose_spec

lemma assembleExtraAdds_of_not_mem {k : ℕ} {res : PhysicalDivisionResult k}
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    {b : Fin k} (hnot : ∀ c : Fin res.numChildren, b ∉ Set.range (res.child c).titles) :
    assembleExtraAdds res childOut b = ∅ := by
  have hfalse : ¬ ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
      (res.child c).titles b' = b := by
    rintro ⟨c, b', rfl⟩
    exact hnot c ⟨b', rfl⟩
  unfold assembleExtraAdds
  simp only [hfalse, ↓reduceDIte]

/-- Forward map of the assembled global matching across positive children and frozen null buyers. -/
private noncomputable def divisionMatchFwd {k : ℕ} (res : PhysicalDivisionResult k)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (a : Fin k) : Fin k :=
  if h : ∃ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
      (res.child c).buyers a' = a
  then
    (res.child h.choose).titles ((childOut h.choose).2 h.choose_spec.choose)
  else
    res.M_div a

/-- Inverse map of the assembled global matching across positive children and frozen null titles. -/
private noncomputable def divisionMatchInv {k : ℕ} (res : PhysicalDivisionResult k)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (b : Fin k) : Fin k :=
  if h : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
      (res.child c).titles b' = b
  then
    (res.child h.choose).buyers (((childOut h.choose).2).symm h.choose_spec.choose)
  else
    res.M_div.symm b

private lemma divisionMatchFwd_apply_child {k : ℕ} {res : PhysicalDivisionResult k}
    (hdisj_B : Pairwise fun c₁ c₂ : Fin res.numChildren =>
      Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers))
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub) :
    divisionMatchFwd res childOut ((res.child c).buyers a') =
      (res.child c).titles ((childOut c).2 a') := by
  have hex : ∃ (c₁ : Fin res.numChildren) (a₁ : Fin (res.child c₁).k_sub),
      (res.child c₁).buyers a₁ = (res.child c).buyers a' := ⟨c, a', rfl⟩
  unfold divisionMatchFwd
  simp only [hex, ↓reduceDIte]
  exact apply_child_of_emb_eq hdisj_B
    (fun c'' x => (res.child c'').titles ((childOut c'').2 x))
    hex.choose_spec.choose_spec

private lemma divisionMatchInv_apply_child {k : ℕ} {res : PhysicalDivisionResult k}
    (hdisj_T : Pairwise fun c₁ c₂ : Fin res.numChildren =>
      Disjoint (Set.range (res.child c₁).titles) (Set.range (res.child c₂).titles))
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub) :
    divisionMatchInv res childOut ((res.child c).titles b') =
      (res.child c).buyers (((childOut c).2).symm b') := by
  have hex : ∃ (c₁ : Fin res.numChildren) (b₁ : Fin (res.child c₁).k_sub),
      (res.child c₁).titles b₁ = (res.child c).titles b' := ⟨c, b', rfl⟩
  unfold divisionMatchInv
  simp only [hex, ↓reduceDIte]
  exact apply_child_of_emb_eq hdisj_T
    (fun c'' x => (res.child c'').buyers (((childOut c'').2).symm x))
    hex.choose_spec.choose_spec

/-- Assembled `V`-free global matching `Fin k ≃ Fin k` combining all recursive child matchings
`(childOut c).2` with `res.M_div` on frozen null buyers/titles. -/
noncomputable def assembleDivisionMatching {k : ℕ} (res : PhysicalDivisionResult k)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub)) :
    Fin k ≃ Fin k :=
  if hwf : res.WellFormedMatch then
    { toFun := divisionMatchFwd res childOut
      invFun := divisionMatchInv res childOut
      left_inv := fun a => by
        rcases hwf with ⟨hdisj_B, hdisj_T, hmatch_range⟩
        by_cases hex : ∃ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
            (res.child c).buyers a' = a
        · rcases hex with ⟨c, a', rfl⟩
          rw [divisionMatchFwd_apply_child hdisj_B childOut c a',
            divisionMatchInv_apply_child hdisj_T childOut c ((childOut c).2 a'),
            Equiv.symm_apply_apply]
        · have hnot_T : ¬ ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
              (res.child c).titles b' = res.M_div a := by
            rintro ⟨c, b', hb'⟩
            have ha_mem : a ∈ Set.range (res.child c).buyers :=
              (hmatch_range c a).mpr ⟨b', hb'⟩
            rcases ha_mem with ⟨a', ha'⟩
            exact hex ⟨c, a', ha'⟩
          have hfwd : divisionMatchFwd res childOut a = res.M_div a := by
            unfold divisionMatchFwd; simp only [hex, ↓reduceDIte]
          rw [hfwd]
          unfold divisionMatchInv
          simp only [hnot_T, ↓reduceDIte, Equiv.symm_apply_apply]
      right_inv := fun b => by
        rcases hwf with ⟨hdisj_B, hdisj_T, hmatch_range⟩
        by_cases hex : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
            (res.child c).titles b' = b
        · rcases hex with ⟨c, b', rfl⟩
          rw [divisionMatchInv_apply_child hdisj_T childOut c b',
            divisionMatchFwd_apply_child hdisj_B childOut c (((childOut c).2).symm b'),
            Equiv.apply_symm_apply]
        · have hnot_B : ¬ ∃ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
              (res.child c).buyers a' = res.M_div.symm b := by
            rintro ⟨c, a', ha'⟩
            have hb_mem : res.M_div (res.M_div.symm b) ∈ Set.range (res.child c).titles :=
              (hmatch_range c (res.M_div.symm b)).mp ⟨a', ha'⟩
            rw [Equiv.apply_symm_apply] at hb_mem
            rcases hb_mem with ⟨b', hb'⟩
            exact hex ⟨c, b', hb'⟩
          have hinv : divisionMatchInv res childOut b = res.M_div.symm b := by
            unfold divisionMatchInv; simp only [hex, ↓reduceDIte]
          rw [hinv]
          unfold divisionMatchFwd
          simp only [hnot_B, ↓reduceDIte, Equiv.apply_symm_apply] }
  else
    res.M_div

lemma assembleDivisionMatching_apply_child {k : ℕ} {res : PhysicalDivisionResult k}
    (hwf : res.WellFormedMatch)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub) :
    assembleDivisionMatching res childOut ((res.child c).buyers a') =
      (res.child c).titles ((childOut c).2 a') := by
  unfold assembleDivisionMatching
  simp only [hwf, ↓reduceDIte]
  exact divisionMatchFwd_apply_child hwf.1 childOut c a'

lemma assembleDivisionMatching_of_not_mem {k : ℕ} {res : PhysicalDivisionResult k}
    (hwf : res.WellFormedMatch)
    (childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub))
    {a : Fin k} (hnot : ∀ c : Fin res.numChildren, a ∉ Set.range (res.child c).buyers) :
    assembleDivisionMatching res childOut a = res.M_div a := by
  have hfalse : ¬ ∃ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
      (res.child c).buyers a' = a := by
    rintro ⟨c, a', rfl⟩
    exact hnot c ⟨a', rfl⟩
  unfold assembleDivisionMatching
  simp only [hwf, ↓reduceDIte]
  change divisionMatchFwd res childOut a = res.M_div a
  unfold divisionMatchFwd
  simp only [hfalse, ↓reduceDIte]

/-- Universal closed-comparison witness bound across a physical division: if `(a, b) ∉ G_div.edges`
and `SubproblemGuard` holds on `(G_div, B, preScores)`, then for *every* measurable `X ⊆ B.toSet`
disjoint from `(res.divGrants b).toSet`, there is an open witness `(a, w₀) ∈ G_div.edges` with
`divScores a b + v_a(X) ≤ divScores a w₀`. -/
private lemma divScores_add_le_witness_of_not_edge {n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {B : Chart} {preScores : Fin k → Fin k → ℝ} {res : PhysicalDivisionResult k}
    (hG_div : SubproblemGuard V buyers G_div B preScores)
    (hsub_div : ∀ b : Fin k, (res.divGrants b).toSet ⊆ B.toSet)
    {a b : Fin k} (hnot : (a, b) ∉ G_div.edges)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (hX_sub : X ⊆ B.toSet)
    (hX_disj : Disjoint (res.divGrants b).toSet X) :
    ∃ w₀ : Fin k, (a, w₀) ∈ G_div.edges ∧
      (preScores a b + (V (buyers a)).val (res.divGrants b).toSet) + (V (buyers a)).val X ≤
        preScores a w₀ + (V (buyers a)).val (res.divGrants w₀).toSet := by
  obtain ⟨w₀, hw₀_edge, hlead₀⟩ := hG_div a b hnot
  have hsum : (V (buyers a)).val (res.divGrants b).toSet + (V (buyers a)).val X ≤
      (V (buyers a)).val B.toSet := by
    rw [← (V (buyers a)).val_union_disjoint hX_disj hX_meas]
    exact (V (buyers a)).val_mono (Set.union_subset (hsub_div b) hX_sub)
  have hgw₀ : 0 ≤ (V (buyers a)).val (res.divGrants w₀).toSet := (V (buyers a)).val_nonneg _
  exact ⟨w₀, hw₀_edge, by linarith⟩

private lemma cross_part_divScores_le_M_div {C_div n k m_div : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores truePreScores : Fin k → Fin k → ℝ} {res : PhysicalDivisionResult k}
    (hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges → preScores a b = truePreScores a b)
    (hres : res.Valid C_div V buyers B G_div preScores m_div)
    (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub) {w₀ : Fin k}
    (hw₀_not : w₀ ∉ Set.range (res.child c).titles)
    (hw₀_edge : ((res.child c).buyers a', w₀) ∈ G_div.edges) :
    truePreScores ((res.child c).buyers a') w₀ +
      (V (buyers ((res.child c).buyers a'))).val (res.divGrants w₀).toSet ≤
    truePreScores ((res.child c).buyers a') (res.M_div ((res.child c).buyers a')) +
      (V (buyers ((res.child c).buyers a'))).val
        (res.divGrants (res.M_div ((res.child c).buyers a'))).toSet := by
  rcases hres with ⟨_, _, _, _, _, _, _, _, _, _, hM_div, _, _, _, hcross, _, _⟩
  have hcw := hcross c a' w₀ hw₀_not hw₀_edge
  have hpre :
      preScores ((res.child c).buyers a') w₀ +
        (V (buyers ((res.child c).buyers a'))).val (res.divGrants w₀).toSet ≤
      preScores ((res.child c).buyers a') (res.M_div ((res.child c).buyers a')) +
        (V (buyers ((res.child c).buyers a'))).val
          (res.divGrants (res.M_div ((res.child c).buyers a'))).toSet := by
    by_cases hex : ∃ c' : Fin res.numChildren, w₀ ∈ Set.range (res.child c').titles
    · rcases hex with ⟨c', hc'⟩
      have h1 := hcw.1 c' hc'
      have hnn : 0 ≤ (V (buyers ((res.child c).buyers a'))).val (res.child c').bank.toSet :=
        (V (buyers ((res.child c).buyers a'))).val_nonneg _
      linarith
    · push Not at hex
      exact hcw.2 hex
  rwa [hagree_div _ _ hw₀_edge, hagree_div _ _ (hM_div ((res.child c).buyers a'))] at hpre

/-- Ghost full-table physical holding scores of child `c` induced by `truePreScores` and
`res.divGrants`, agreeing with runtime `(res.child c).scores` on open edges of `(res.child c).G`. -/
noncomputable def trueChildScores {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (truePreScores : Fin k → Fin k → ℝ)
    (res : PhysicalDivisionResult k) (c : Fin res.numChildren) :
    Fin (res.child c).k_sub → Fin (res.child c).k_sub → ℝ :=
  fun x y =>
    truePreScores ((res.child c).buyers x) ((res.child c).titles y) +
      (V (buyers ((res.child c).buyers x))).val
        (res.divGrants ((res.child c).titles y)).toSet

lemma child_scores_agree_true {C_div n k m_div : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores truePreScores : Fin k → Fin k → ℝ} {res : PhysicalDivisionResult k}
    (hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges → preScores a b = truePreScores a b)
    (hres : res.Valid C_div V buyers B G_div preScores m_div)
    (c : Fin res.numChildren) :
    ∀ a' b' : Fin (res.child c).k_sub, (a', b') ∈ (res.child c).G.edges →
      (res.child c).scores a' b' = trueChildScores V buyers truePreScores res c a' b' := by
  rcases hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hchild_props, _, _, _⟩
  rcases hchild_props c with ⟨hedges_c, _, _, hscores_c, _, _⟩
  intro a' b' he
  rw [hscores_c a' b' he]
  dsimp only [trueChildScores]
  rw [hagree_div _ _ (hedges_c (a', b') he)]

/-- `SubproblemGuard` is inherited by every positive child `res.child c` of a valid physical
division (`PhysicalDivisionResult.Valid`) on `trueChildScores`. -/
lemma subproblemGuard_of_child {C_div n k m_div : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores truePreScores : Fin k → Fin k → ℝ} {res : PhysicalDivisionResult k}
    (hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges → preScores a b = truePreScores a b)
    (hG_div : SubproblemGuard V buyers G_div B truePreScores)
    (hres : res.Valid C_div V buyers B G_div preScores m_div)
    (c : Fin res.numChildren) :
    SubproblemGuard V ((res.child c).buyers.trans buyers)
      (res.child c).G (res.child c).bank
      (trueChildScores V buyers truePreScores res c) := by
  have hres_copy := hres
  rcases hres with ⟨_, _, _, _, _, hdisj_gb, hcov_B, _, _, _, _, _, hM₀_eq, hchild_props, _, _, _⟩
  rcases hchild_props c with ⟨hedges_c, hM₀_c, _, _, _, hclosed_c⟩
  have hsub_div : ∀ b : Fin k, (res.divGrants b).toSet ⊆ B.toSet := fun b => by
    rw [← hcov_B]
    exact (Set.subset_iUnion (fun b' => (res.divGrants b').toSet) b).trans Set.subset_union_left
  have hsub_bank : (res.child c).bank.toSet ⊆ B.toSet := by
    rw [← hcov_B]
    exact (Set.subset_iUnion (fun c' => (res.child c').bank.toSet) c).trans Set.subset_union_right
  intro a' b' hnot_c
  simp only [Function.Embedding.trans_apply]
  have hM₀_edge_div :
      ((res.child c).buyers a', (res.child c).titles ((res.child c).M₀ a')) ∈ G_div.edges :=
    hedges_c (a', (res.child c).M₀ a') (hM₀_c a')
  by_cases he_div : ((res.child c).buyers a', (res.child c).titles b') ∈ G_div.edges
  · refine ⟨(res.child c).M₀ a', hM₀_c a', ?_⟩
    have hcl := hclosed_c a' b' he_div hnot_c
    dsimp only [trueChildScores]
    rw [← hagree_div _ _ he_div, ← hagree_div _ _ hM₀_edge_div]
    linarith
  · obtain ⟨w₀, hw₀_edge, hlead₀⟩ :=
      divScores_add_le_witness_of_not_edge hG_div hsub_div he_div
        (Chart.measurableSet_toSet (res.child c).bank) hsub_bank
        (hdisj_gb ((res.child c).titles b') c)
    have hsc_M₀ : trueChildScores V buyers truePreScores res c a' ((res.child c).M₀ a') =
        truePreScores ((res.child c).buyers a') (res.M_div ((res.child c).buyers a')) +
          (V (buyers ((res.child c).buyers a'))).val
            (res.divGrants (res.M_div ((res.child c).buyers a'))).toSet := by
      dsimp only [trueChildScores]
      rw [hM₀_eq c a']
    by_cases hw₀_mem : w₀ ∈ Set.range (res.child c).titles
    · rcases hw₀_mem with ⟨w₀', rfl⟩
      by_cases hw₀_c : (a', w₀') ∈ (res.child c).G.edges
      · refine ⟨w₀', hw₀_c, ?_⟩
        dsimp only [trueChildScores]
        linarith
      · have hcl := hclosed_c a' w₀' hw₀_edge hw₀_c
        dsimp only at hcl
        rw [hagree_div _ _ hw₀_edge, hagree_div _ _ hM₀_edge_div] at hcl
        have hnn : 0 ≤ (V (buyers ((res.child c).buyers a'))).val (res.child c).bank.toSet :=
          (V (buyers ((res.child c).buyers a'))).val_nonneg _
        refine ⟨(res.child c).M₀ a', hM₀_c a', ?_⟩
        dsimp only [trueChildScores] at hcl ⊢
        linarith
    · have hcross_le := cross_part_divScores_le_M_div hagree_div hres_copy c a' hw₀_mem hw₀_edge
      refine ⟨(res.child c).M₀ a', hM₀_c a', ?_⟩
      dsimp only [trueChildScores] at hsc_M₀ ⊢
      linarith

/-- **Division Assembly Soundness**: combining `res.divGrants` with valid recursive solutions
`childOut c` on all positive children of `res` yields a valid `SubproblemPost` on `B`. -/
theorem division_subproblemPost {C_div n k m_div : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores truePreScores : Fin k → Fin k → ℝ} {res : PhysicalDivisionResult k}
    (hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges → preScores a b = truePreScores a b)
    (hG_div : SubproblemGuard V buyers G_div B truePreScores)
    (hres : res.Valid C_div V buyers B G_div preScores m_div)
    {childOut : ∀ c : Fin res.numChildren,
      (Fin (res.child c).k_sub → Set ℝ) ×
      (Fin (res.child c).k_sub ≃ Fin (res.child c).k_sub)}
    (hchildren : ∀ c : Fin res.numChildren,
      SubproblemPost V ((res.child c).buyers.trans buyers)
        (res.child c).bank (trueChildScores V buyers truePreScores res c) (childOut c)) :
    SubproblemPost V buyers B truePreScores
      (assembleDivisionAdds res childOut, assembleDivisionMatching res childOut) := by
  have hres_copy := hres
  rcases hres with ⟨_, hdg_val, _, hdg_disj, hcb_disj, hdisj_gb, hcov_B, _,
    hdisj_B, hdisj_T, hM_div, hmatch_range, hM₀_eq, _, hcross, hfrozen, _⟩
  have hwf : res.WellFormedMatch := ⟨hdisj_B, hdisj_T, hmatch_range⟩
  have hchild_sub : ∀ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
      (childOut c).1 b' ⊆ (res.child c).bank.toSet := fun c b' => by
    rw [← (hchildren c).2.2.1]
    exact Set.subset_iUnion (childOut c).1 b'
  have hsub_div : ∀ b : Fin k, (res.divGrants b).toSet ⊆ B.toSet := fun b => by
    rw [← hcov_B]
    exact (Set.subset_iUnion (fun b' => (res.divGrants b').toSet) b).trans Set.subset_union_left
  have hsub_cb : ∀ c : Fin res.numChildren, (res.child c).bank.toSet ⊆ B.toSet := fun c => by
    rw [← hcov_B]
    exact (Set.subset_iUnion (fun c' => (res.child c').bank.toSet) c).trans Set.subset_union_right
  -- Properties of `assembleExtraAdds`:
  have hextra_bun : ∀ b : Fin k, IsCakeBundle (assembleExtraAdds res childOut b) := by
    intro b
    by_cases hex : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
        (res.child c).titles b' = b
    · rcases hex with ⟨c, b', rfl⟩
      rw [assembleExtraAdds_apply_child hdisj_T childOut c b']
      exact (hchildren c).1 b'
    · push Not at hex
      rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex c b' hb']
      exact VerifiedReturns.isCakeBundle_empty
  have hextra_disj_dg : ∀ b₁ b₂ : Fin k,
      Disjoint (res.divGrants b₁).toSet (assembleExtraAdds res childOut b₂) := by
    intro b₁ b₂
    by_cases hex : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
        (res.child c).titles b' = b₂
    · rcases hex with ⟨c, b', rfl⟩
      rw [assembleExtraAdds_apply_child hdisj_T childOut c b']
      exact (hdisj_gb b₁ c).mono_right (hchild_sub c b')
    · push Not at hex
      rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex c b' hb']
      exact Set.disjoint_empty _
  have hextra_disj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (assembleExtraAdds res childOut b₁) (assembleExtraAdds res childOut b₂) := by
    intro b₁ b₂ hne
    by_cases hex₁ : ∃ (c₁ : Fin res.numChildren) (b₁' : Fin (res.child c₁).k_sub),
        (res.child c₁).titles b₁' = b₁
    · by_cases hex₂ : ∃ (c₂ : Fin res.numChildren) (b₂' : Fin (res.child c₂).k_sub),
          (res.child c₂).titles b₂' = b₂
      · rcases hex₁ with ⟨c₁, b₁', rfl⟩
        rcases hex₂ with ⟨c₂, b₂', rfl⟩
        rw [assembleExtraAdds_apply_child hdisj_T childOut c₁ b₁',
          assembleExtraAdds_apply_child hdisj_T childOut c₂ b₂']
        by_cases hc : c₁ = c₂
        · subst hc
          have hb_ne : b₁' ≠ b₂' := fun h => hne (congrArg (res.child c₁).titles h)
          exact (hchildren c₁).2.1 hb_ne
        · exact ((hcb_disj hc).mono_left (hchild_sub c₁ b₁')).mono_right (hchild_sub c₂ b₂')
      · push Not at hex₂
        rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex₂ c b' hb']
        exact Set.disjoint_empty _
    · push Not at hex₁
      rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex₁ c b' hb']
      exact Set.empty_disjoint _
  have hextra_sub_B : ∀ b : Fin k, assembleExtraAdds res childOut b ⊆ B.toSet := by
    intro b
    by_cases hex : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
        (res.child c).titles b' = b
    · rcases hex with ⟨c, b', rfl⟩
      rw [assembleExtraAdds_apply_child hdisj_T childOut c b']
      exact (hchild_sub c b').trans (hsub_cb c)
    · push Not at hex
      rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex c b' hb']
      exact Set.empty_subset _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Each `assembleDivisionAdds res childOut b` is a cake bundle:
    intro b
    exact VerifiedReturns.IsCakeBundle.union (hdg_val b).isCakeBundle (hextra_bun b)
  · -- 2. Pairwise disjointness across all `k` titles:
    intro b₁ b₂ hne
    unfold assembleDivisionAdds
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hdg_disj hne, hextra_disj_dg b₁ b₂⟩, (hextra_disj_dg b₂ b₁).symm, hextra_disj hne⟩
  · -- 3. Completeness on `B.toSet`:
    unfold assembleDivisionAdds
    rw [Set.iUnion_union_distrib]
    have hcov_extra :
        (⋃ b : Fin k, assembleExtraAdds res childOut b) =
          ⋃ c : Fin res.numChildren, (res.child c).bank.toSet := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨b, hx⟩
        by_cases hex : ∃ (c : Fin res.numChildren) (b' : Fin (res.child c).k_sub),
            (res.child c).titles b' = b
        · rcases hex with ⟨c, b', rfl⟩
          rw [assembleExtraAdds_apply_child hdisj_T childOut c b'] at hx
          exact ⟨c, hchild_sub c b' hx⟩
        · push Not at hex
          rw [assembleExtraAdds_of_not_mem childOut fun c ⟨b', hb'⟩ => hex c b' hb'] at hx
          exact False.elim hx
      · rintro ⟨c, hx⟩
        rw [← (hchildren c).2.2.1] at hx
        rcases Set.mem_iUnion.mp hx with ⟨b', hxb'⟩
        refine ⟨(res.child c).titles b', ?_⟩
        rw [assembleExtraAdds_apply_child hdisj_T childOut c b']
        exact hxb'
    rw [hcov_extra, hcov_B]
  · -- 4. Global envy-freeness across all `a, b : Fin k`:
    intro a b
    have hval_split : ∀ b' : Fin k,
        truePreScores a b' + (V (buyers a)).val (assembleDivisionAdds res childOut b') =
          (truePreScores a b' + (V (buyers a)).val (res.divGrants b').toSet) +
            (V (buyers a)).val (assembleExtraAdds res childOut b') := by
      intro b'
      unfold assembleDivisionAdds
      rw [(V (buyers a)).val_union_disjoint (hextra_disj_dg b' b') (hextra_bun b').measurableSet,
        add_assoc]
    rw [hval_split b, hval_split (assembleDivisionMatching res childOut a)]
    by_cases ha_act : ∃ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
        (res.child c).buyers a' = a
    · -- Active buyer `a = (res.child c).buyers a'`:
      rcases ha_act with ⟨c, a', rfl⟩
      have hsc_c : ∀ x y : Fin (res.child c).k_sub,
          trueChildScores V buyers truePreScores res c x y =
            truePreScores ((res.child c).buyers x) ((res.child c).titles y) +
              (V (buyers ((res.child c).buyers x))).val
                (res.divGrants ((res.child c).titles y)).toSet := fun _ _ => rfl
      rw [assembleDivisionMatching_apply_child hwf childOut c a',
        assembleExtraAdds_apply_child hdisj_T childOut c ((childOut c).2 a'),
        ← hsc_c a' ((childOut c).2 a')]
      by_cases hb_same : ∃ b' : Fin (res.child c).k_sub, (res.child c).titles b' = b
      · -- Same child `c`:
        rcases hb_same with ⟨b', rfl⟩
        rw [assembleExtraAdds_apply_child hdisj_T childOut c b', ← hsc_c a' b']
        have hef_same := (hchildren c).2.2.2 a' b'
        simpa only [Function.Embedding.trans_apply] using hef_same
      · -- Rival title `b` outside child `c` (either another child `c'` or a frozen title):
        have hb_not_c : b ∉ Set.range (res.child c).titles := fun ⟨b', hb'⟩ => hb_same ⟨b', hb'⟩
        have hex_wit : ∃ w' : Fin (res.child c).k_sub,
            (truePreScores ((res.child c).buyers a') b +
              (V (buyers ((res.child c).buyers a'))).val (res.divGrants b).toSet) +
              (V (buyers ((res.child c).buyers a'))).val (assembleExtraAdds res childOut b) ≤
            trueChildScores V buyers truePreScores res c a' w' := by
          by_cases hb_other : ∃ (c' : Fin res.numChildren) (b' : Fin (res.child c').k_sub),
              (res.child c').titles b' = b
          · -- Rival `b = (res.child c').titles b'` belongs to another positive child `c' ≠ c`:
            rcases hb_other with ⟨c', b', rfl⟩
            have hextra_le :
                (V (buyers ((res.child c).buyers a'))).val
                    (assembleExtraAdds res childOut ((res.child c').titles b')) ≤
                  (V (buyers ((res.child c).buyers a'))).val (res.child c').bank.toSet := by
              rw [assembleExtraAdds_apply_child hdisj_T childOut c' b']
              exact (V (buyers ((res.child c).buyers a'))).val_mono (hchild_sub c' b')
            by_cases he_div : ((res.child c).buyers a', (res.child c').titles b') ∈ G_div.edges
            · refine ⟨(res.child c).M₀ a', ?_⟩
              rw [hsc_c a' ((res.child c).M₀ a'), hM₀_eq c a']
              have hcr := (hcross c a' ((res.child c').titles b') hb_not_c he_div).1 c' ⟨b', rfl⟩
              dsimp only at hcr
              rw [hagree_div _ _ he_div, hagree_div _ _ (hM_div ((res.child c).buyers a'))] at hcr
              linarith
            · obtain ⟨w₀, hw₀_edge, hlead₀⟩ :=
                divScores_add_le_witness_of_not_edge hG_div hsub_div he_div
                  (Chart.measurableSet_toSet (res.child c').bank) (hsub_cb c')
                  (hdisj_gb ((res.child c').titles b') c')
              by_cases hw₀_c : w₀ ∈ Set.range (res.child c).titles
              · rcases hw₀_c with ⟨w₀', rfl⟩
                refine ⟨w₀', ?_⟩
                rw [hsc_c a' w₀']
                linarith
              · refine ⟨(res.child c).M₀ a', ?_⟩
                rw [hsc_c a' ((res.child c).M₀ a'), hM₀_eq c a']
                have hcr_w₀ := cross_part_divScores_le_M_div hagree_div hres_copy c a' hw₀_c hw₀_edge
                linarith
          · -- Rival `b` is a frozen title outside all positive children (`extra b = ∅`):
            push Not at hb_other
            have hb_not_any : ∀ c' : Fin res.numChildren, b ∉ Set.range (res.child c').titles :=
              fun c' ⟨b', hb'⟩ => hb_other c' b' hb'
            have hextra0 :
                (V (buyers ((res.child c).buyers a'))).val
                  (assembleExtraAdds res childOut b) = 0 := by
              rw [assembleExtraAdds_of_not_mem childOut hb_not_any,
                (V (buyers ((res.child c).buyers a'))).val_empty]
            by_cases he_div : ((res.child c).buyers a', b) ∈ G_div.edges
            · refine ⟨(res.child c).M₀ a', ?_⟩
              rw [hsc_c a' ((res.child c).M₀ a'), hM₀_eq c a', hextra0, add_zero]
              have hcr := (hcross c a' b hb_not_c he_div).2 hb_not_any
              dsimp only at hcr
              rwa [hagree_div _ _ he_div, hagree_div _ _ (hM_div ((res.child c).buyers a'))] at hcr
            · obtain ⟨w₀, hw₀_edge, hlead₀⟩ :=
                divScores_add_le_witness_of_not_edge hG_div hsub_div he_div
                  MeasurableSet.empty (Set.empty_subset _) (Set.disjoint_empty _)
              rw [(V (buyers ((res.child c).buyers a'))).val_empty] at hlead₀
              by_cases hw₀_c : w₀ ∈ Set.range (res.child c).titles
              · rcases hw₀_c with ⟨w₀', rfl⟩
                refine ⟨w₀', ?_⟩
                rw [hsc_c a' w₀', hextra0]
                linarith
              · refine ⟨(res.child c).M₀ a', ?_⟩
                rw [hsc_c a' ((res.child c).M₀ a'), hM₀_eq c a', hextra0]
                have hcr_w₀ := cross_part_divScores_le_M_div hagree_div hres_copy c a' hw₀_c hw₀_edge
                linarith
        obtain ⟨w', hw'_le⟩ := hex_wit
        have hw'_nn : 0 ≤ (V (buyers ((res.child c).buyers a'))).val ((childOut c).1 w') :=
          (V (buyers ((res.child c).buyers a'))).val_nonneg _
        have hchild_ef := (hchildren c).2.2.2 a' w'
        simp only [Function.Embedding.trans_apply] at hchild_ef
        linarith
    · -- Frozen buyer `a` outside all positive children (`v_a(B.toSet) = 0`):
      push Not at ha_act
      have ha_not_any : ∀ c : Fin res.numChildren, a ∉ Set.range (res.child c).buyers :=
        fun c ⟨a', ha'⟩ => ha_act c a' ha'
      obtain ⟨hB0, hfav_froz⟩ := hfrozen a ha_not_any
      have hfav_froz_true : ∀ b' : Fin k, (a, b') ∈ G_div.edges →
          truePreScores a b' + (V (buyers a)).val (res.divGrants b').toSet ≤
            truePreScores a (res.M_div a) +
              (V (buyers a)).val (res.divGrants (res.M_div a)).toSet := by
        intro b' he'
        have hf := hfav_froz b' he'
        dsimp only at hf
        rwa [hagree_div a b' he', hagree_div a (res.M_div a) (hM_div a)] at hf
      rw [assembleDivisionMatching_of_not_mem hwf childOut ha_not_any]
      have hextra_zero : ∀ b' : Fin k,
          (V (buyers a)).val (assembleExtraAdds res childOut b') = 0 := fun b' =>
        le_antisymm (((V (buyers a)).val_mono (hextra_sub_B b')).trans_eq hB0)
          ((V (buyers a)).val_nonneg _)
      rw [hextra_zero b, hextra_zero (res.M_div a), add_zero, add_zero]
      by_cases he_div : (a, b) ∈ G_div.edges
      · exact hfav_froz_true b he_div
      · obtain ⟨w₀, hw₀_edge, hlead₀⟩ :=
          divScores_add_le_witness_of_not_edge hG_div hsub_div he_div
            MeasurableSet.empty (Set.empty_subset _) (Set.disjoint_empty _)
        rw [(V (buyers a)).val_empty, add_zero] at hlead₀
        exact hlead₀.trans (hfav_froz_true w₀ hw₀_edge)

/-! ### Recursive Positive-Population Driver `solveSubproblem` and `solveSubproblem_specDep` -/

mutual

/-- Recursive positive-population Robertson–Webb protocol driver (Sections 3.2 & 3.4(c)).
Uses structural outer fuel `divFuel` (with invariant `k ≤ divFuel`, strictly decreasing on every
proper division `k_sub < k`) and inner continuation fuel `G.numEdges + 1` (strictly decreasing on
every verified continuation `G'.numEdges < G.numEdges`). -/
noncomputable def solveSubproblem
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} :
    ℕ → ∀ (K k : ℕ),
      (buyers : Fin k ↪ Fin n) →
      (inPB inPT : Fin k ↪ Fin K) →
      (G : BipOpenGraph (Fin k) (Fin k)) →
      (bank : Chart) →
      (bankVals : Fin k → List ℝ) →
      (scores : Fin k → Fin k → ℝ) →
      (M₀ : Fin k ≃ Fin k) →
      RWTree n ((Fin k → Set ℝ) × (Fin k ≃ Fin k))
  | 0, _, k, _, _, _, _, _, _, _, _ =>
      .pure (fun _ => ∅, Equiv.refl (Fin k))
  | divFuel' + 1, K, k, buyers, inPB, inPT, G, bank, bankVals, scores, M₀ =>
      if hk2 : 2 ≤ k then
        solveContLoop T D divFuel' K k hk2 (G.numEdges + 1)
          buyers inPB inPT G bank bankVals scores M₀
      else
        .pure (fun _ => bank.toSet, Equiv.refl (Fin k))

/-- Inner continuation loop at fixed population `k ≥ 2` with structural fuel `contFuel`
(satisfying `G.numEdges < contFuel`). -/
noncomputable def solveContLoop
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} :
    ℕ → ∀ (K k : ℕ), 2 ≤ k → ℕ →
      (buyers : Fin k ↪ Fin n) →
      (inPB inPT : Fin k ↪ Fin K) →
      (G : BipOpenGraph (Fin k) (Fin k)) →
      (bank : Chart) →
      (bankVals : Fin k → List ℝ) →
      (scores : Fin k → Fin k → ℝ) →
      (M₀ : Fin k ≃ Fin k) →
      RWTree n ((Fin k → Set ℝ) × (Fin k ≃ Fin k))
  | _, _, k, _, 0, _, _, _, _, _, _, _, _ =>
      .pure (fun _ => ∅, Equiv.refl (Fin k))
  | divFuel', K, k, hk2, contFuel' + 1, buyers, inPB, inPT, G, bank, bankVals, scores, M₀ =>
      if ∀ a : Fin k, (bankVals a).sum ≤ 0 then
        -- Branch 1: All active buyers value `bank` at `0` (`0` queries)
        .pure (fun b => if b = ⟨0, by omega⟩ then bank.toSet else ∅, M₀)
      else if ∃ a : Fin k, (bankVals a).sum ≤ 0 then
        -- Branch 2: Mixed bank-null and bank-positive active buyers
        let acct := UnspentAccount.zero k bank M₀
        let plan := selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
          k bank bankVals acct.refund G scores
        runDivisionStep T D divFuel' K k buyers inPB inPT bank bankVals G scores acct plan
      else if ¬ G.IsElementary then
        -- Branch 3: All active rows positive, open graph `G` non-elementary
        let acct := UnspentAccount.zero k bank M₀
        let plan := selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
          k bank bankVals acct.refund G scores
        runDivisionStep T D divFuel' K k buyers inPB inPT bank bankVals G scores acct plan
      else
        -- Branch 4: All active rows positive, open graph `G` elementary — run genuine trial
        (T.run buyers inPB inPT G bank bankVals scores M₀).bind fun out =>
          match out with
          | .completion grants M_fin =>
              .pure (fun b => (grants b).toSet, M_fin)
          | .continuation grants tail tailVals G' newScores M' =>
              (solveContLoop T D divFuel' K k hk2 contFuel'
                buyers inPB inPT G' tail tailVals newScores M').map fun (tailAdds, μ) =>
                  (fun b => (grants b).toSet ∪ tailAdds b, μ)
          | .division preGrants remBank remBankVals preScores G_div M_acct refund w_star _ev =>
              let acct : UnspentAccount k remBank := ⟨M_acct, refund, w_star⟩
              let plan := selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
                k remBank remBankVals acct.refund G_div preScores
              (runDivisionStep T D divFuel' K k
                buyers inPB inPT remBank remBankVals G_div preScores acct plan).map
                fun (remAdds, μ) =>
                  (fun b => (preGrants b).toSet ∪ remAdds b, μ)

/-- Execute a physical division on `(B, G_div, preScores, acct, plan)` via `D.run`, recurse
sequentially on all `res.numChildren` positive child subproblems at outer fuel `divFuel'`, and
assemble the combined physical additions and global matching. -/
noncomputable def runDivisionStep
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ}
    (divFuel' K k : ℕ)
    (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K)
    (B : Chart) (bvals : Fin k → List ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k B)
    (plan : RawDivisionPlan k B) :
    RWTree n ((Fin k → Set ℝ) × (Fin k ≃ Fin k)) :=
  (D.run buyers B bvals G_div preScores acct plan).bind fun res =>
    (seqFinDep fun c : Fin res.numChildren =>
      let ch := res.child c
      let K_c := childPhaseK (K_0_cutoff T.C_star) K ch.k_sub
      let inPB_c := childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB ch.buyers
      let inPT_c := childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT ch.titles
      solveSubproblem T D divFuel' K_c ch.k_sub
        (ch.buyers.trans buyers) inPB_c inPT_c
        ch.G ch.bank ch.bankVals ch.scores ch.M₀).map fun childOut =>
      (assembleDivisionAdds res childOut, assembleDivisionMatching res childOut)

end

/-- Compositional `SpecDep` theorem for `runDivisionStep`, factored out from `solveSubproblem` so
that mixed bank-null splits, non-elementary splits, and trial unspent-account splits share the same
proof. -/
private lemma runDivisionStep_specDep
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n divFuel' K k m_trial : ℕ} {V : Fin n → CakeValuation}
    (ih_div : ∀ (K' k' : ℕ)
      (buyers' : Fin k' ↪ Fin n) (inPB' inPT' : Fin k' ↪ Fin K')
      (G' : BipOpenGraph (Fin k') (Fin k')) (bank' : Chart)
      (bankVals' : Fin k' → List ℝ) (scores' trueScores' : Fin k' → Fin k' → ℝ)
      (M₀' : Fin k' ≃ Fin k'),
      1 ≤ k' → k' ≤ divFuel' → k' ≤ K' → k' ≤ n →
      (K_0_cutoff T.C_star ≤ K' → K' < 2 * k') →
      bank'.Valid →
      (∀ a : Fin k', bankVals' a =
        bank'.segs.map (fun s => (V (buyers' a)).val (Set.Icc s.a s.b))) →
      G'.IsPerfectMatching M₀' →
      (∀ a : Fin k', G'.rowShortfall scores' M₀' a ≤
        tauParam k' * (V (buyers' a)).val bank'.toSet) →
      (∀ a b : Fin k', (a, b) ∈ G'.edges → scores' a b = trueScores' a b) →
      SubproblemGuard V buyers' G' bank' trueScores' →
      SpecDep V
        (fun out q => SubproblemPost V buyers' bank' trueScores' out ∧
          (q : ℝ) ≤ totalPotential T D n inPB' inPT' G')
        (solveSubproblem T D divFuel' K' k' buyers' inPB' inPT' G' bank' bankVals' scores' M₀'))
    (hk2 : 2 ≤ k) (hk_fuel : k ≤ divFuel' + 1) (hkK : k ≤ K) (hkn : k ≤ n)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    {G G_div : BipOpenGraph (Fin k) (Fin k)}
    {B : Chart} {bvals : Fin k → List ℝ} {preScores truePreScores : Fin k → Fin k → ℝ}
    {acct : UnspentAccount k B} {plan : RawDivisionPlan k B}
    (hB : B.Valid)
    (hbvals : ∀ a : Fin k, bvals a =
      B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hacct : acct.Valid T.c_r T.C_ref G_div preScores (fun a => V (buyers a)))
    (hplan : plan.IsQuantProperPlan (planBetaExp T) T.C_ref T.C_atom acct.refund
      G_div preScores (fun a => V (buyers a)))
    (hG_sub : G_div.edges ⊆ G.edges)
    (hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges → preScores a b = truePreScores a b)
    (hG_guard : SubproblemGuard V buyers G_div B truePreScores)
    (hsm_trial : K < K_0_cutoff T.C_star → m_trial ≤ T.q_small)
    (hlg_trial : K_0_cutoff T.C_star ≤ K → (m_trial : ℝ) ≤ GlobalComplexity.trialW T.C_w K 1) :
    SpecDep V
      (fun out q => SubproblemPost V buyers B truePreScores out ∧
        ((m_trial + q : ℕ) : ℝ) ≤ totalPotential T D n inPB inPT G)
      (runDivisionStep T D divFuel' K k buyers inPB inPT B bvals G_div preScores acct plan) := by
  unfold runDivisionStep
  refine (D.spec V buyers B bvals G_div preScores acct plan hk2 hB hbvals hacct hplan).bind
    fun res m_div hres => ?_
  have hres_copy := hres
  rcases hres with ⟨_, _, hcb_val, _, _, _, _, hchild_bds, _, _, _, _, _, hchild_props, _, _, _⟩
  have hchild_specs : ∀ c : Fin res.numChildren,
      SpecDep V
        (fun out q =>
          SubproblemPost V ((res.child c).buyers.trans buyers)
            (res.child c).bank (trueChildScores V buyers truePreScores res c) out ∧
          (q : ℝ) ≤ totalPotential T D n
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
            (res.child c).G)
        (solveSubproblem T D divFuel'
          (childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub)
          (res.child c).k_sub
          ((res.child c).buyers.trans buyers)
          (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
          (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
          (res.child c).G (res.child c).bank (res.child c).bankVals
          (res.child c).scores (res.child c).M₀) := by
    intro c
    have hk_c1 : 1 ≤ (res.child c).k_sub := (hchild_bds c).1
    have hk_c_lt : (res.child c).k_sub < k := (hchild_bds c).2
    rcases hchild_props c with ⟨_, hM₀_c, hbvals_c, _, hshort_c, _⟩
    exact ih_div
      (childPhaseK (K_0_cutoff T.C_star) K (res.child c).k_sub)
      (res.child c).k_sub
      ((res.child c).buyers.trans buyers)
      (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
      (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
      (res.child c).G (res.child c).bank (res.child c).bankVals
      (res.child c).scores (trueChildScores V buyers truePreScores res c) (res.child c).M₀
      hk_c1 (by omega)
      (childPhaseK_ge_sub (K_0_cutoff T.C_star) K (res.child c).k_sub (le_trans hk_c_lt.le hkK))
      (le_trans hk_c_lt.le hkn)
      (childPhaseK_half_lt (K_0_cutoff T.C_star) K (res.child c).k_sub hk_c1)
      (hcb_val c) hbvals_c hM₀_c hshort_c
      (child_scores_agree_true hagree_div hres_copy c)
      (subproblemGuard_of_child hagree_div hG_guard hres_copy c)
  refine (seqFinDep_specDep hchild_specs).map fun childOut q_children hseq => ?_
  rcases hseq with ⟨qs, rfl, hqs⟩
  refine ⟨division_subproblemPost hagree_div hG_guard hres_copy fun c => (hqs c).1, ?_⟩
  have hsum_q :
      (∑ c : Fin res.numChildren, (qs c : ℝ)) ≤
        ∑ c : Fin res.numChildren,
          totalPotential T D n
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPB (res.child c).buyers)
            (childPhaseEmb (K₀ := K_0_cutoff T.C_star) inPT (res.child c).titles)
            (res.child c).G :=
    Finset.sum_le_sum fun c _ => (hqs c).2
  have hdrop := totalPotential_division_drop T D hk2 hkK hkn buyers inPB inPT
    hG_sub hsm_trial hlg_trial hres_copy
  push_cast
  linarith

/-- **Main Subproblem Correctness and Deterministic Budget Theorem**:
Every valid positive-population subproblem `(k, K, G, bank, scores, M₀)` with `1 ≤ k ≤ divFuel`
(where runtime `scores` agrees on open edges of `G` with ghost full-table holding values
`trueScores`) terminates along every legal Robertson–Webb execution path with a complete,
pairwise-disjoint, exact-favorite partition of `bank.toSet` wrt `trueScores` using at most
`totalPotential T D n inPB inPT G` queries. -/
theorem solveSubproblem_specDep
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} (V : Fin n → CakeValuation) :
    ∀ (divFuel K k : ℕ)
      (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
      (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
      (bankVals : Fin k → List ℝ) (scores trueScores : Fin k → Fin k → ℝ)
      (M₀ : Fin k ≃ Fin k),
      1 ≤ k → k ≤ divFuel → k ≤ K → k ≤ n →
      (K_0_cutoff T.C_star ≤ K → K < 2 * k) →
      bank.Valid →
      (∀ a : Fin k, bankVals a =
        bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
      G.IsPerfectMatching M₀ →
      (∀ a : Fin k, G.rowShortfall scores M₀ a ≤
        tauParam k * (V (buyers a)).val bank.toSet) →
      (∀ a b : Fin k, (a, b) ∈ G.edges → scores a b = trueScores a b) →
      SubproblemGuard V buyers G bank trueScores →
      SpecDep V
        (fun out q => SubproblemPost V buyers bank trueScores out ∧
          (q : ℝ) ≤ totalPotential T D n inPB inPT G)
        (solveSubproblem T D divFuel K k buyers inPB inPT G bank bankVals scores M₀) := by
  intro divFuel
  induction divFuel with
  | zero =>
      intro _ k _ _ _ _ _ _ _ _ _ hk1 hk0
      omega
  | succ divFuel' ih_div =>
      intro K k buyers inPB inPT G bank bankVals scores trueScores M₀
        hk1 hk_fuel hkK hkn hhalf hbank hbvals hM₀ hshort hagree hguard
      rw [solveSubproblem]
      by_cases hk2 : 2 ≤ k
      · simp only [hk2, ↓reduceDIte]
        -- Inner induction on `contFuel` with invariant `G.numEdges < contFuel`:
        suffices hloop :
            ∀ (contFuel : ℕ)
              (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
              (bankVals : Fin k → List ℝ) (scores trueScores : Fin k → Fin k → ℝ)
              (M₀ : Fin k ≃ Fin k),
              G.numEdges < contFuel →
              bank.Valid →
              (∀ a : Fin k, bankVals a =
                bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
              G.IsPerfectMatching M₀ →
              (∀ a : Fin k, G.rowShortfall scores M₀ a ≤
                tauParam k * (V (buyers a)).val bank.toSet) →
              (∀ a b : Fin k, (a, b) ∈ G.edges → scores a b = trueScores a b) →
              SubproblemGuard V buyers G bank trueScores →
              SpecDep V
                (fun out q => SubproblemPost V buyers bank trueScores out ∧
                  (q : ℝ) ≤ totalPotential T D n inPB inPT G)
                (solveContLoop T D divFuel' K k hk2 contFuel
                  buyers inPB inPT G bank bankVals scores M₀) by
          exact hloop (G.numEdges + 1) G bank bankVals scores trueScores M₀
            (Nat.lt_succ_self _) hbank hbvals hM₀ hshort hagree hguard
        intro contFuel
        induction contFuel with
        | zero =>
            intro G _ _ _ _ _ hlt
            omega
        | succ contFuel' ih_cont =>
            intro G bank bankVals scores trueScores M₀
              hlt_fuel hbank hbvals hM₀ hshort hagree hguard
            rw [solveContLoop]
            have hsum_eq : ∀ a : Fin k, (bankVals a).sum = (V (buyers a)).val bank.toSet :=
              sum_bankVals_eq_val hbank hbvals
            have hm_rec : MatchesRecorded k bank bankVals (fun a => V (buyers a)) :=
              matchesRecorded_of_bankVals hbank hbvals
            split_ifs with hall_null hmixed_null helem
            · -- Branch 1: All-null bank (`0` queries)
              have hall0 : ∀ a : Fin k, (V (buyers a)).val bank.toSet = 0 := fun a =>
                le_antisymm ((hsum_eq a).symm ▸ hall_null a) ((V (buyers a)).val_nonneg _)
              exact .pure ⟨subproblemPost_all_null (by omega) hbank hall0 hM₀ hshort hagree hguard,
                by simpa using totalPotential_nonneg T D n inPB inPT G⟩
            · -- Branch 2: Mixed bank-null and bank-positive rows
              have hex_null : ∃ a : Fin k, (V (buyers a)).val bank.toSet = 0 := by
                rcases hmixed_null with ⟨a, ha⟩
                exact ⟨a, le_antisymm ((hsum_eq a).symm ▸ ha) ((V (buyers a)).val_nonneg _)⟩
              have hex_pos : ∃ a : Fin k, 0 < (V (buyers a)).val bank.toSet := by
                push Not at hall_null
                rcases hall_null with ⟨a, ha⟩
                exact ⟨a, (hsum_eq a) ▸ ha⟩
              have hacct :
                  (UnspentAccount.zero k bank M₀).Valid T.c_r T.C_ref G scores
                    (fun a => V (buyers a)) :=
                UnspentAccount.zero_valid hk1 hbank hM₀ hshort
              have hplan :
                  (selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
                    k bank bankVals (UnspentAccount.zero k bank M₀).refund G scores).IsQuantProperPlan
                    (planBetaExp T) T.C_ref T.C_atom (UnspentAccount.zero k bank M₀).refund
                    G scores (fun a => V (buyers a)) :=
                selectQuantDivisionPlan_of_exists hm_rec
                  (exists_fractionalPlan_of_mixed_null hk1 (by unfold planBetaExp; omega)
                    hbank hM₀ hshort hex_null hex_pos)
              have hdiv := runDivisionStep_specDep T D ih_div hk2 hk_fuel hkK hkn
                buyers inPB inPT (m_trial := 0) hbank hbvals hacct hplan
                (Finset.Subset.refl G.edges) hagree hguard
                (fun _ => Nat.zero_le _)
                (fun _ => by simpa using GlobalComplexity.trialW_nonneg T.C_w_pos.le K 1)
              exact hdiv.mono fun out q hq => ⟨hq.1, by simpa using hq.2⟩
            · -- Branch 4: All rows positive, `G.IsElementary` — run `T.run`
              have hall_pos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet := by
                push Not at hmixed_null
                exact fun a => (hsum_eq a) ▸ hmixed_null a
              refine (T.spec V buyers inPB inPT G bank bankVals scores M₀
                hk2 hkK hhalf hbank hbvals hall_pos helem hM₀ hshort).bind
                fun trialOut m_trial htrial => ?_
              cases trialOut with
              | completion grants M_fin =>
                  rcases htrial with ⟨hg_val, hg_disj, hg_cov, hM_fin, hfav, hsm, hlg⟩
                  refine .pure ⟨subproblemPost_trial_completion hg_val hg_disj hg_cov
                    hM_fin hfav hagree hguard, ?_⟩
                  simpa using totalPotential_completion_bound T D n hk1 inPB inPT G hsm hlg
              | continuation grants tail tailVals G' newScores M' =>
                  rcases htrial with ⟨hg_val, htail_val, _, hg_disj, hg_rem, hcov,
                    htailVals, hnewScores, hG_sub, hG_lt, hM', hshort', hdel, hsm, hlg⟩
                  let trueScores' : Fin k → Fin k → ℝ :=
                    fun a b => trueScores a b + (V (buyers a)).val (grants b).toSet
                  have hagree' : ∀ a b : Fin k, (a, b) ∈ G'.edges →
                      newScores a b = trueScores' a b := by
                    intro a b he'
                    rw [hnewScores a b he', hagree a b (hG_sub he')]
                  have hdel_true : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
                      12 * (V (buyers a)).val tail.toSet <
                        trueScores' a (M' a) - trueScores' a b := by
                    intro a b he hnot'
                    have hd := hdel a b he hnot'
                    rwa [hagree a (M' a) (hG_sub (hM' a)), hagree a b he] at hd
                  have hguard' : SubproblemGuard V buyers G' tail trueScores' :=
                    subproblemGuard_of_continuation hguard hg_rem hcov (fun _ _ => rfl) hM'
                      hdel_true
                  have hrec := ih_cont G' tail tailVals newScores trueScores' M'
                    (by omega) htail_val htailVals hM' hshort' hagree' hguard'
                  refine hrec.map fun (tailAdds, μ) m_tail htail_res => ?_
                  refine ⟨subproblemPost_prepend_grants hg_val hg_disj hg_rem hcov
                    (fun _ _ => rfl) htail_res.1, ?_⟩
                  have hdrop := totalPotential_continuation_drop T D n inPB inPT
                    hG_sub hG_lt hsm hlg
                  push_cast
                  linarith [htail_res.2]
              | division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
                  rcases htrial with ⟨hpg_val, hrem_val, hpg_disj, hpg_rem, hcov,
                    hremVals, hpreScores, hG_sub, hdel_div, hrefund_nn, hw_star_ge, hw_ge,
                    hrefund_card, hM_acct, hshort_eff, hev, hsm, hlg⟩
                  let truePreScores : Fin k → Fin k → ℝ :=
                    fun a b => trueScores a b + (V (buyers a)).val (preGrants b).toSet
                  have hagree_div : ∀ a b : Fin k, (a, b) ∈ G_div.edges →
                      preScores a b = truePreScores a b := by
                    intro a b he_div
                    rw [hpreScores a b he_div, hagree a b (hG_sub he_div)]
                  have hdel_div_true : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
                      ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
                        (V (buyers a)).val remBank.toSet ≤
                          truePreScores a w - truePreScores a b := by
                    intro a b he hnot_div
                    obtain ⟨w, hw, hlead⟩ := hdel_div a b he hnot_div
                    rw [hagree a w (hG_sub hw), hagree a b he] at hlead
                    exact ⟨w, hw, hlead⟩
                  have hguard_div : SubproblemGuard V buyers G_div remBank truePreScores :=
                    subproblemGuard_of_trial_division hguard hpg_rem hcov (fun _ _ => rfl)
                      hdel_div_true
                  have hm_rem : MatchesRecorded k remBank remBankVals (fun a => V (buyers a)) :=
                    matchesRecorded_of_bankVals hrem_val hremVals
                  let acct : UnspentAccount k remBank := ⟨M_acct, refund, w_star⟩
                  have hacct : acct.Valid T.c_r T.C_ref G_div preScores (fun a => V (buyers a)) :=
                    ⟨hrefund_nn, hw_star_ge, hw_ge, hrefund_card, hM_acct, hshort_eff⟩
                  have hplan :
                      (selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
                        k remBank remBankVals acct.refund G_div preScores).IsQuantProperPlan
                        (planBetaExp T) T.C_ref T.C_atom acct.refund
                        G_div preScores (fun a => V (buyers a)) :=
                    selectQuantDivisionPlan_of_exists hm_rem
                      (exists_fractionalPlan_of_unspent_division hk2
                        (by unfold planBetaExp; omega) hrem_val ev
                        hrefund_nn hw_star_ge hw_ge hrefund_card hM_acct hshort_eff hev)
                  have hdiv := runDivisionStep_specDep T D ih_div hk2 hk_fuel hkK hkn
                    buyers inPB inPT (m_trial := m_trial) hrem_val hremVals hacct hplan
                    hG_sub hagree_div hguard_div hsm hlg
                  refine hdiv.map fun (remAdds, μ) q_div hdiv_res => ?_
                  exact ⟨subproblemPost_prepend_grants hpg_val hpg_disj hpg_rem hcov
                    (fun _ _ => rfl) hdiv_res.1, hdiv_res.2⟩
            · -- Branch 3: All rows positive, `¬ G.IsElementary`
              have hall_pos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet := by
                push Not at hmixed_null
                exact fun a => (hsum_eq a) ▸ hmixed_null a
              have hacct :
                  (UnspentAccount.zero k bank M₀).Valid T.c_r T.C_ref G scores
                    (fun a => V (buyers a)) :=
                UnspentAccount.zero_valid hk1 hbank hM₀ hshort
              have hplan :
                  (selectQuantDivisionPlan (planBetaExp T) T.C_ref T.C_atom
                    k bank bankVals (UnspentAccount.zero k bank M₀).refund G scores).IsQuantProperPlan
                    (planBetaExp T) T.C_ref T.C_atom (UnspentAccount.zero k bank M₀).refund
                    G scores (fun a => V (buyers a)) :=
                selectQuantDivisionPlan_of_exists hm_rec
                  (exists_fractionalPlan_of_not_isElementary hk2 (by unfold planBetaExp; omega)
                    hbank hall_pos hM₀ hshort helem)
              have hdiv := runDivisionStep_specDep T D ih_div hk2 hk_fuel hkK hkn
                buyers inPB inPT (m_trial := 0) hbank hbvals hacct hplan
                (Finset.Subset.refl G.edges) hagree hguard
                (fun _ => Nat.zero_le _)
                (fun _ => by simpa using GlobalComplexity.trialW_nonneg T.C_w_pos.le K 1)
              exact hdiv.mono fun out q hq => ⟨hq.1, by simpa using hq.2⟩
      · -- Base case `k = 1` (`1 ≤ k` and `¬ 2 ≤ k`, `0` queries)
        simp only [hk2, ↓reduceDIte]
        have hk_eq1 : k = 1 := by omega
        exact .pure ⟨subproblemPost_base_one hk_eq1 hbank,
          by simpa using totalPotential_nonneg T D n inPB inPT G⟩

/-! ## Section 6: Top-Level Initial Evaluation, Zero-Total Reduction, and $O(n^3)$ Main Theorem -/

/-- Subset of buyers with nonzero total cake value from the initial `n` evaluation replies `t`. -/
noncomputable def posBuyerFinset {n : ℕ} (t : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => t i ≠ 0

@[simp]
lemma mem_posBuyerFinset {n : ℕ} {t : Fin n → ℝ} {i : Fin n} :
    i ∈ posBuyerFinset t ↔ t i ≠ 0 := by
  simp [posBuyerFinset]

/-- Canonical equivalence `Fin p ≃ { i : Fin n // i ∈ posBuyerFinset t }`
(`p = (posBuyerFinset t).card`). -/
noncomputable def posBuyerEquiv {n : ℕ} (t : Fin n → ℝ) :
    Fin (posBuyerFinset t).card ≃ { i : Fin n // i ∈ posBuyerFinset t } :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (posBuyerFinset t))).symm

/-- Embedding `Fin p ↪ Fin n` of positive-total buyers into the global buyer population. -/
noncomputable def posBuyersEmb {n : ℕ} (t : Fin n → ℝ) :
    Fin (posBuyerFinset t).card ↪ Fin n where
  toFun a := (posBuyerEquiv t a).1
  inj' _ _ h := (posBuyerEquiv t).injective (Subtype.ext h)

/-- Extend a `p`-title partition and matching `(adds, μ)` on `posBuyerFinset t` by `∅` for all
zero-total buyers outside `posBuyerFinset t`. -/
noncomputable def extendPositiveAlloc {n : ℕ} (t : Fin n → ℝ)
    (adds : Fin (posBuyerFinset t).card → Set ℝ)
    (μ : Fin (posBuyerFinset t).card ≃ Fin (posBuyerFinset t).card)
    (i : Fin n) : Set ℝ :=
  if hi : i ∈ posBuyerFinset t then
    adds (μ ((posBuyerEquiv t).symm ⟨i, hi⟩))
  else
    ∅

/-- Extending a valid `SubproblemPost` on `(posBuyersEmb t, Chart.cake, 0)` by `∅` for zero-total
buyers satisfies `VerifiedReturns.PositiveOK V t`. -/
lemma extendPositiveAlloc_positiveOK {n : ℕ} (V : Fin n → CakeValuation) (t : Fin n → ℝ)
    {adds : Fin (posBuyerFinset t).card → Set ℝ}
    {μ : Fin (posBuyerFinset t).card ≃ Fin (posBuyerFinset t).card}
    (hpost : SubproblemPost V (posBuyersEmb t) Chart.cake (fun _ _ => 0) (adds, μ)) :
    VerifiedReturns.PositiveOK V t (extendPositiveAlloc t adds μ) := by
  rcases hpost with ⟨hbun, hdisj, hcov, hef⟩
  have halloc_bun : ∀ i : Fin n, IsCakeBundle (extendPositiveAlloc t adds μ i) := by
    intro i
    unfold extendPositiveAlloc
    split_ifs
    · exact hbun _
    · exact VerifiedReturns.isCakeBundle_empty
  have halloc_disj : Pairwise fun i j : Fin n =>
      Disjoint (extendPositiveAlloc t adds μ i) (extendPositiveAlloc t adds μ j) := by
    intro i j hij
    unfold extendPositiveAlloc
    by_cases hi : i ∈ posBuyerFinset t <;> by_cases hj : j ∈ posBuyerFinset t
    · simp only [hi, hj, ↓reduceDIte]
      refine hdisj fun hEq => hij ?_
      have hsymm := (posBuyerEquiv t).symm.injective (μ.injective hEq)
      exact congrArg Subtype.val hsymm
    · simp only [hj, ↓reduceDIte]
      exact Set.disjoint_empty _
    · simp only [hi, ↓reduceDIte]
      exact Set.empty_disjoint _
    · simp only [hi, ↓reduceDIte]
      exact Set.empty_disjoint _
  refine ⟨⟨halloc_bun, halloc_disj⟩, ?_, ?_, ?_⟩
  · -- Completeness `(⋃ i, X i) = Cake`:
    unfold IsComplete
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      exact (halloc_bun i).subset_cake hxi
    · intro hx
      have hx_adds : x ∈ ⋃ b : Fin (posBuyerFinset t).card, adds b := by
        rw [hcov, Chart.cake_toSet]
        exact hx
      rcases Set.mem_iUnion.mp hx_adds with ⟨b, hxb⟩
      let i_sub := posBuyerEquiv t (μ.symm b)
      refine ⟨i_sub.1, ?_⟩
      unfold extendPositiveAlloc
      simp only [i_sub.2, ↓reduceDIte]
      have hsub_eq : (⟨i_sub.1, i_sub.2⟩ : { i : Fin n // i ∈ posBuyerFinset t }) = i_sub :=
        Subtype.ext rfl
      rw [hsub_eq, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact hxb
  · -- Zero-total buyers receive `∅`:
    intro i hi0
    have hnot : i ∉ posBuyerFinset t := by simp [hi0]
    unfold extendPositiveAlloc
    simp only [hnot, ↓reduceDIte]
  · -- Positive-total buyers do not envy any buyer `j : Fin n`:
    intro i hi_ne j
    have hi : i ∈ posBuyerFinset t := mem_posBuyerFinset.mpr hi_ne
    have hXi : extendPositiveAlloc t adds μ i =
        adds (μ ((posBuyerEquiv t).symm ⟨i, hi⟩)) := by
      unfold extendPositiveAlloc
      simp only [hi, ↓reduceDIte]
    rw [hXi]
    by_cases hj : j ∈ posBuyerFinset t
    · have hXj : extendPositiveAlloc t adds μ j =
          adds (μ ((posBuyerEquiv t).symm ⟨j, hj⟩)) := by
        unfold extendPositiveAlloc
        simp only [hj, ↓reduceDIte]
      rw [hXj]
      let ai := (posBuyerEquiv t).symm ⟨i, hi⟩
      have hemb_ai : posBuyersEmb t ai = i := by
        change (posBuyerEquiv t ((posBuyerEquiv t).symm ⟨i, hi⟩)).1 = i
        rw [Equiv.apply_symm_apply]
      have h := hef ai (μ ((posBuyerEquiv t).symm ⟨j, hj⟩))
      rw [hemb_ai, zero_add, zero_add] at h
      exact h
    · have hXj : extendPositiveAlloc t adds μ j = ∅ := by
        unfold extendPositiveAlloc
        simp only [hj, ↓reduceDIte]
      rw [hXj, (V i).val_empty]
      exact (V i).val_nonneg _

/-- Positive-population protocol invoked after the `n` initial cake-total queries when at least one
buyer has positive total cake value. -/
noncomputable def runPositiveProtocol
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    (n : ℕ) (t : Fin n → ℝ) : RWTree n (Fin n → Set ℝ) :=
  let p := (posBuyerFinset t).card
  let buyers := posBuyersEmb t
  let inP := Function.Embedding.refl (Fin p)
  let G₀ : BipOpenGraph (Fin p) (Fin p) := ⟨Finset.univ⟩
  let bankVals₀ : Fin p → List ℝ := fun a => [t (buyers a)]
  let scores₀ : Fin p → Fin p → ℝ := fun _ _ => 0
  let M₀ : Fin p ≃ Fin p := Equiv.refl (Fin p)
  (solveSubproblem T D p p p buyers inP inP G₀ Chart.cake bankVals₀ scores₀ M₀).map
    fun out => extendPositiveAlloc t out.1 out.2

/-- Specification of `runPositiveProtocol`: satisfies `VerifiedReturns.PositiveOK V t` within
`cubicProtocolConst T D * n ^ 3 - n` queries whenever at least one buyer has nonzero total. -/
theorem runPositiveProtocol_spec
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} (hn1 : 1 ≤ n) (V : Fin n → CakeValuation) (t : Fin n → ℝ)
    (htot : ∀ i : Fin n, t i = (V i).val Cake)
    (hex_pos : ∃ i : Fin n, t i ≠ 0) :
    RWTree.Spec V (VerifiedReturns.PositiveOK V t)
      (cubicProtocolConst T D * n ^ 3 - n) (runPositiveProtocol T D n t) := by
  unfold runPositiveProtocol
  dsimp only
  let p := (posBuyerFinset t).card
  have hp1 : 1 ≤ p := by
    rcases hex_pos with ⟨i₀, hi₀⟩
    exact Finset.card_pos.mpr ⟨i₀, mem_posBuyerFinset.mpr hi₀⟩
  have hpn : p ≤ n := by
    calc (posBuyerFinset t).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  let G₀ : BipOpenGraph (Fin p) (Fin p) := ⟨Finset.univ⟩
  have hM₀ : G₀.IsPerfectMatching (Equiv.refl (Fin p)) := fun a => Finset.mem_univ _
  have hshort₀ : ∀ a : Fin p,
      G₀.rowShortfall (fun _ _ => (0 : ℝ)) (Equiv.refl (Fin p)) a ≤
        tauParam p * (V (posBuyersEmb t a)).val Chart.cake.toSet := by
    intro a
    have hnn : 0 ≤ tauParam p * (V (posBuyersEmb t a)).val Chart.cake.toSet :=
      mul_nonneg (tauParam_nonneg p) ((V (posBuyersEmb t a)).val_nonneg _)
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun _ _ => ?_
      rw [sub_self]
      exact hnn
    · exact hnn
  have hbvals₀ : ∀ a : Fin p,
      [t (posBuyersEmb t a)] =
        Chart.cake.segs.map (fun s => (V (posBuyersEmb t a)).val (Set.Icc s.a s.b)) := by
    intro a
    rw [htot (posBuyersEmb t a)]
    rfl
  have hsub_spec := solveSubproblem_specDep T D V p p p
    (posBuyersEmb t) (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p))
    G₀ Chart.cake (fun a => [t (posBuyersEmb t a)]) (fun _ _ => 0) (fun _ _ => 0)
    (Equiv.refl (Fin p))
    hp1 le_rfl le_rfl hpn (fun _ => by omega)
    Chart.cake_valid hbvals₀ hM₀ hshort₀ (fun _ _ _ => rfl)
    (subproblemGuard_of_complete V (posBuyersEmb t) Chart.cake (fun _ _ => 0))
  have hmap_spec :
      SpecDep V
        (fun X q => VerifiedReturns.PositiveOK V t X ∧
          (q : ℝ) ≤ totalPotential T D n
            (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p)) G₀)
        ((solveSubproblem T D p p p (posBuyersEmb t)
          (Function.Embedding.refl (Fin p)) (Function.Embedding.refl (Fin p))
          G₀ Chart.cake (fun a => [t (posBuyersEmb t a)]) (fun _ _ => 0)
          (Equiv.refl (Fin p))).map fun out => extendPositiveAlloc t out.1 out.2) :=
    hsub_spec.map fun _ _ hq => ⟨extendPositiveAlloc_positiveOK V t hq.1, hq.2⟩
  refine hmap_spec.to_spec fun X q hq => ⟨hq.1, ?_⟩
  have hroot := root_totalPotential_add_le_cubic T D hn1 hp1 hpn G₀
  have hnq_real : ((n + q : ℕ) : ℝ) ≤ ((cubicProtocolConst T D * n ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    linarith [hq.2]
  have hnq_nat : n + q ≤ cubicProtocolConst T D * n ^ 3 := Nat.cast_le.mp hnq_real
  omega

/-- **Top-Level Robertson–Webb Protocol Tree** (`runTopLevelProtocol`, Section 3.2(a),
lines 379–382):
1. Evaluate `V_i([0, 1])` in every buyer's measure (`n` evaluation queries).
2. If all totals vanish, give `Cake` to buyer `0` and `∅` to all other buyers.
3. Otherwise give zero-total buyers `∅` and run `solveSubproblem` on the `p ≥ 1` positive buyers
   with empty initial holdings, the complete `p × p` open graph, identity matching, and
   `Chart.cake` as bank. -/
noncomputable def runTopLevelProtocol
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    (n : ℕ) (hn : 1 ≤ n) : RWTree n (Fin n → Set ℝ) :=
  VerifiedReturns.topProtocol (by omega : 0 < n) (runPositiveProtocol T D n)

/-- **Global Completeness, Exact Envy-Freeness, and $O(n^3)$ `RWTree.Spec` Bound**:
For every `n ≥ 1` and every valuation profile `V : Fin n → CakeValuation`, `runTopLevelProtocol`
returns a complete, exactly envy-free allocation (`IsCompleteEnvyFree V`) along every legal
Robertson–Webb reply sequence within `cubicProtocolConst T D * n ^ 3` queries. -/
theorem runTopLevelProtocol_spec
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} (hn : 1 ≤ n) (V : Fin n → CakeValuation) :
    RWTree.Spec V (IsCompleteEnvyFree V)
      (cubicProtocolConst T D * n ^ 3) (runTopLevelProtocol T D n hn) := by
  have htop := VerifiedReturns.topProtocol_spec (by omega : 0 < n) (runPositiveProtocol T D n)
    (fun V' t htot hex_pos => runPositiveProtocol_spec T D hn V' t htot hex_pos) V
  have hC1 : 1 ≤ cubicProtocolConst T D := by
    unfold cubicProtocolConst
    dsimp only
    omega
  have hn_le : n ≤ cubicProtocolConst T D * n ^ 3 := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have h2 : n ≤ n * n ^ 2 := Nat.le_mul_of_pos_right n (by omega)
    have h3 : n ≤ 1 * n ^ 3 := by linarith [show n * n ^ 2 = n ^ 3 by ring]
    exact le_trans h3 (Nat.mul_le_mul_right (n ^ 3) hC1)
  have hbud : n + (cubicProtocolConst T D * n ^ 3 - n) ≤ cubicProtocolConst T D * n ^ 3 := by
    omega
  exact htop.mono_budget hbud

/-- **Global $O(n^3)$ `RunsWithinQueries` Guarantee** for `(runTopLevelProtocol T D n hn).toProtocol`. -/
theorem runTopLevelProtocol_runsWithinQueries
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom)
    {n : ℕ} (hn : 1 ≤ n) :
    RunsWithinQueries (runTopLevelProtocol T D n hn).toProtocol
      (cubicProtocolConst T D * n ^ 3) :=
  RWTree.Spec.runsWithinQueries (fun V => runTopLevelProtocol_spec T D hn V)

/-- **Main Section 3 Upper Bound Theorem** (Section 3.4(c) & Lemma 3.5.1):
Given valid trial and physical-division subroutines `T : GenuineTrialOracle` and
`D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom`, there exists an explicit constant
`C : ℕ` (`cubicProtocolConst T D`) such that for every `n ≥ 1`, there is a deterministic
Robertson–Webb protocol `U : RWProtocol n` that returns a complete, exactly envy-free allocation
on every valuation profile and every legal sequence of replies within `C * n ^ 3` queries. -/
theorem cubic_upper_bound_from_oracles
    (T : GenuineTrialOracle) (D : PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  ⟨cubicProtocolConst T D, fun n hn =>
    ⟨(runTopLevelProtocol T D n hn).toProtocol,
      runTopLevelProtocol_runsWithinQueries T D hn⟩⟩

end LeanCubic.UpperBound
