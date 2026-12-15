import LeanCubic.Model

/-!
# Compositional Robertson–Webb Query Tree Monad

This module provides a free monad `RWTree n α` over single-buyer Robertson–Webb `eval` and `cut`
queries, its translation `RWTree.toProtocol` to `RWProtocol n`, and a compositional Hoare-style
specification `RWTree.Spec V post q t` guaranteeing:
* query validity at every step,
* correctness for *every* legal cut reply (including plateaus of zero value),
* worst-case query bound `≤ q`, and
* direct soundness `RunsWithinQueries t.toProtocol q` for top-level allocation protocols.
-/

namespace LeanCubic.UpperBound

open Set

/-- A deterministic query-tree subroutine addressing `n` buyers and returning a value of type `α`.
Continuation functions observe only the real reply `r : ℝ` returned by each query. -/
inductive RWTree (n : ℕ) (α : Type) : Type
  | pure (val : α) : RWTree n α
  | eval (buyer : Fin n) (a b : ℝ) (next : ℝ → RWTree n α) : RWTree n α
  | cut (buyer : Fin n) (a t : ℝ) (next : ℝ → RWTree n α) : RWTree n α

namespace RWTree

/-- Monadic sequential composition of Robertson–Webb query subroutines. -/
def bind {n : ℕ} {α β : Type} : RWTree n α → (α → RWTree n β) → RWTree n β
  | .pure x, f => f x
  | .eval i a b k, f => .eval i a b (fun r => bind (k r) f)
  | .cut i a t k, f => .cut i a t (fun r => bind (k r) f)

/-- Map a pure function over the result of a query tree. -/
def map {n : ℕ} {α β : Type} (f : α → β) (t : RWTree n α) : RWTree n β :=
  t.bind (fun x => .pure (f x))

instance instMonad {n : ℕ} : Monad (RWTree n) where
  pure := RWTree.pure
  bind := RWTree.bind
  map := RWTree.map

/-- Single evaluation query returning `V_i([a, b])`. -/
def askEval {n : ℕ} (buyer : Fin n) (a b : ℝ) : RWTree n ℝ :=
  .eval buyer a b .pure

/-- Single cut query from `a` of target value `t`, returning `b ∈ [a, 1]` with `V_i([a, b]) = t`. -/
def askCut {n : ℕ} (buyer : Fin n) (a t : ℝ) : RWTree n ℝ :=
  .cut buyer a t .pure

/-- Walk down a full allocation query tree along a chronological reply transcript `rs : List ℝ`
to produce the next `RWAction n`. -/
def stepAt {n : ℕ} : RWTree n (Fin n → Set ℝ) → List ℝ → RWAction n
  | .pure alloc, _ => .done alloc
  | .eval i a b _, [] => .eval i a b
  | .eval _ _ _ k, r :: rs => stepAt (k r) rs
  | .cut i a t _, [] => .cut i a t
  | .cut _ _ _ k, r :: rs => stepAt (k r) rs

/-- Convert a complete allocation query tree `RWTree n (Fin n → Set ℝ)` into an `RWProtocol n`. -/
def toProtocol {n : ℕ} (t : RWTree n (Fin n → Set ℝ)) : RWProtocol n :=
  ⟨t.stepAt⟩

/-- Compositional specification `Spec V post q t`: on profile `V`, subroutine `t` issues only
valid Robertson–Webb queries, uses at most `q` queries along every legal sequence of replies
(including every legal cut point on zero-value intervals), and terminates with a value satisfying
`post`. -/
inductive Spec {n : ℕ} (V : Fin n → CakeValuation) {α : Type} (post : α → Prop) :
    ℕ → RWTree n α → Prop
  | pure {q : ℕ} {x : α} :
      post x →
      Spec V post q (.pure x)
  | eval {q : ℕ} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ b → b ≤ 1 →
      Spec V post q (k ((V i).val (Set.Icc a b))) →
      Spec V post (q + 1) (.eval i a b k)
  | cut {q : ℕ} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ 1 →
      0 ≤ t → t ≤ (V i).val (Set.Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        Spec V post q (k b)) →
      Spec V post (q + 1) (.cut i a t k)

lemma Spec.mono_budget {n : ℕ} {V : Fin n → CakeValuation} {α : Type} {post : α → Prop}
    {q₁ : ℕ} {t : RWTree n α} (hs : Spec V post q₁ t) :
    ∀ {q₂ : ℕ}, q₁ ≤ q₂ → Spec V post q₂ t := by
  induction hs with
  | pure hp =>
      intro q₂ _
      exact .pure hp
  | eval ha0 hab hb1 _ ih =>
      intro q₂ hle
      rcases q₂ with _ | q₂'
      · omega
      · exact .eval ha0 hab hb1 (ih (Nat.le_of_succ_le_succ hle))
  | cut ha0 ha1 ht0 ht1 _ ih =>
      intro q₂ hle
      rcases q₂ with _ | q₂'
      · omega
      · exact .cut ha0 ha1 ht0 ht1 (fun b h1 h2 h3 => ih b h1 h2 h3 (Nat.le_of_succ_le_succ hle))

lemma Spec.mono_post {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post₁ post₂ : α → Prop} (himp : ∀ x, post₁ x → post₂ x)
    {q : ℕ} {t : RWTree n α} (hs : Spec V post₁ q t) :
    Spec V post₂ q t := by
  induction hs with
  | pure hp => exact .pure (himp _ hp)
  | eval ha0 hab hb1 _ ih => exact .eval ha0 hab hb1 ih
  | cut ha0 ha1 ht0 ht1 _ ih => exact .cut ha0 ha1 ht0 ht1 ih

lemma Spec.bind {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q₁ q₂ : ℕ}
    {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : Spec V postA q₁ t₁)
    (h₂ : ∀ x, postA x → Spec V postB q₂ (t₂ x)) :
    Spec V postB (q₁ + q₂) (t₁.bind t₂) := by
  induction h₁ with
  | @pure q x hp =>
      dsimp [RWTree.bind]
      exact (h₂ x hp).mono_budget (Nat.le_add_left q₂ q)
  | @eval q i a b k ha0 hab hb1 _ ih =>
      dsimp [RWTree.bind]
      rw [Nat.add_right_comm q 1 q₂]
      exact .eval ha0 hab hb1 ih
  | @cut q i a t k ha0 ha1 ht0 ht1 _ ih =>
      dsimp [RWTree.bind]
      rw [Nat.add_right_comm q 1 q₂]
      exact .cut ha0 ha1 ht0 ht1 ih

lemma Spec.askEval {n : ℕ} {V : Fin n → CakeValuation} (i : Fin n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Spec V (fun r => r = (V i).val (Set.Icc a b)) 1 (askEval i a b) :=
  .eval ha0 hab hb1 (.pure rfl)

lemma Spec.askCut {n : ℕ} {V : Fin n → CakeValuation} (i : Fin n) {a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ (V i).val (Set.Icc a 1)) :
    Spec V (fun b => a ≤ b ∧ b ≤ 1 ∧ (V i).val (Set.Icc a b) = t) 1 (askCut i a t) :=
  .cut ha0 ha1 ht0 ht1 (fun _ hab hb1 hval => .pure ⟨hab, hb1, hval⟩)

private lemma mustSucceed_of_spec_aux {n : ℕ} {P : RWProtocol n} {V : Fin n → CakeValuation}
    {q : ℕ} {sub : RWTree n (Fin n → Set ℝ)}
    (hs : Spec V (IsCompleteEnvyFree V) q sub) :
    ∀ (pref : List ℝ),
      (∀ suf : List ℝ, P.step (pref ++ suf) = sub.stepAt suf) →
      MustSucceed P V pref := by
  induction hs with
  | @pure _ x hok =>
      intro pref hagree
      have h0 : P.step pref = .done x := by
        simpa [stepAt] using hagree []
      exact .done h0 hok
  | @eval _ i a b k ha0 hab hb1 _ ih =>
      intro pref hagree
      have h0 : P.step pref = .eval i a b := by
        simpa [stepAt] using hagree []
      refine .eval h0 ha0 hab hb1 (ih (pref ++ [(V i).val (Set.Icc a b)]) fun suf => ?_)
      rw [List.append_assoc]
      simpa [stepAt] using hagree ((V i).val (Set.Icc a b) :: suf)
  | @cut _ i a t k ha0 ha1 ht0 ht1 _ ih =>
      intro pref hagree
      have h0 : P.step pref = .cut i a t := by
        simpa [stepAt] using hagree []
      refine .cut h0 ha0 ha1 ht0 ht1 (fun b hab hb1 hval => ih b hab hb1 hval (pref ++ [b]) fun suf => ?_)
      rw [List.append_assoc]
      simpa [stepAt] using hagree (b :: suf)

/-- Recursive characterization of legal transcripts starting at subtree `sub`. -/
private def SubtreeLegal {n : ℕ} (V : Fin n → CakeValuation) :
    RWTree n (Fin n → Set ℝ) → List ℝ → Prop
  | .pure _, [] => True
  | .eval _ _ _ _, [] => True
  | .cut _ _ _ _, [] => True
  | .pure _, _ :: _ => False
  | .eval i a b k, r :: rs =>
      (0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ r = (V i).val (Set.Icc a b)) ∧ SubtreeLegal V (k r) rs
  | .cut i a t k, r :: rs =>
      (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ (V i).val (Set.Icc a 1) ∧
       a ≤ r ∧ r ≤ 1 ∧ (V i).val (Set.Icc a r) = t) ∧ SubtreeLegal V (k r) rs

private lemma subtreeLegal_nil {n : ℕ} (V : Fin n → CakeValuation)
    (sub : RWTree n (Fin n → Set ℝ)) : SubtreeLegal V sub [] := by
  cases sub <;> trivial

private lemma subtreeLegal_snoc {n : ℕ} {V : Fin n → CakeValuation} :
    ∀ (sub : RWTree n (Fin n → Set ℝ)) (rs : List ℝ) (r : ℝ),
      SubtreeLegal V sub rs →
      LegalReply V (sub.stepAt rs) r →
      SubtreeLegal V sub (rs ++ [r])
  | .pure _, [], _, _, hl => by simp [stepAt, LegalReply] at hl
  | .pure _, _ :: _, _, hsl, _ => False.elim hsl
  | .eval _ _ _ k, [], r, _, hl => by
      simp only [stepAt, LegalReply] at hl
      exact ⟨hl, subtreeLegal_nil V (k r)⟩
  | .eval _ _ _ k, r₀ :: rs, r, ⟨h0, hsl⟩, hl => by
      simp only [stepAt] at hl
      exact ⟨h0, subtreeLegal_snoc (k r₀) rs r hsl hl⟩
  | .cut _ _ _ k, [], r, _, hl => by
      simp only [stepAt, LegalReply] at hl
      exact ⟨hl, subtreeLegal_nil V (k r)⟩
  | .cut _ _ _ k, r₀ :: rs, r, ⟨h0, hsl⟩, hl => by
      simp only [stepAt] at hl
      exact ⟨h0, subtreeLegal_snoc (k r₀) rs r hsl hl⟩

private lemma subtreeLegal_of_reachable {n : ℕ} {t : RWTree n (Fin n → Set ℝ)}
    {V : Fin n → CakeValuation} {rs : List ℝ}
    (hrs : IsReachableTranscript t.toProtocol V rs) :
    SubtreeLegal V t rs := by
  induction hrs with
  | nil => exact subtreeLegal_nil V t
  | snoc _ hl ih => exact subtreeLegal_snoc t _ _ ih hl

private lemma length_le_of_spec {n : ℕ} {V : Fin n → CakeValuation}
    {post : (Fin n → Set ℝ) → Prop} {q : ℕ} {sub : RWTree n (Fin n → Set ℝ)}
    (hs : Spec V post q sub) :
    ∀ {rs : List ℝ}, SubtreeLegal V sub rs → rs.length ≤ q := by
  induction hs with
  | pure _ =>
      intro rs hsl
      cases rs with
      | nil => exact Nat.zero_le _
      | cons _ _ => exact False.elim hsl
  | eval _ _ _ _ ih =>
      intro rs hsl
      cases rs with
      | nil => exact Nat.zero_le _
      | cons r rest =>
          rcases hsl with ⟨⟨_, _, _, rfl⟩, hrest⟩
          exact Nat.succ_le_succ (ih hrest)
  | cut _ _ _ _ _ ih =>
      intro rs hsl
      cases rs with
      | nil => exact Nat.zero_le _
      | cons r rest =>
          rcases hsl with ⟨⟨_, _, _, _, har, hr1, hval⟩, hrest⟩
          exact Nat.succ_le_succ (ih r har hr1 hval hrest)

/-- Soundness theorem: if `t : RWTree n (Fin n → Set ℝ)` satisfies `Spec V (IsCompleteEnvyFree V) q t`
for every valuation profile `V`, then `t.toProtocol` is a correct deterministic Robertson–Webb
protocol running within `q` queries in the worst case. -/
theorem Spec.runsWithinQueries {n : ℕ} {q : ℕ} {t : RWTree n (Fin n → Set ℝ)}
    (hspec : ∀ V : Fin n → CakeValuation, Spec V (IsCompleteEnvyFree V) q t) :
    RunsWithinQueries t.toProtocol q := by
  refine ⟨fun V => mustSucceed_of_spec_aux (hspec V) [] (fun _ => rfl), ?_⟩
  intro V rs hrs
  exact length_le_of_spec (hspec V) (subtreeLegal_of_reachable hrs)

end RWTree

end LeanCubic.UpperBound
