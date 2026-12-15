import LeanCubic.UpperBound.GraphDefs
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Supporting Subsidies, Raised-Table Payments, and Component Division

This module formalizes Section 3.1 (supporting subsidies, raised-table payments, and
common-reader exact allocation, PDF pp. 6–7, lines 279–316) and Appendix A.1
("Subsidies that support an assignment" and "Dividing along components", PDF p. 22,
lines 1110–1147) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

namespace BipOpenGraph

/-! ### Contraction Digraph, Walks, Simple Paths, and Directed Cycles -/

section ContractionDigraph

variable {Buyer Title : Type*}

/-- Contraction digraph arc on `Title` with respect to matching `M : Buyer ≃ Title`:
there is a directed arc `l₁ → l₂` iff `(M.symm l₁, l₂) ∈ G.edges`
(equivalently, `M i → l₂` for `(i, l₂) ∈ G.edges`). -/
def contractionArc (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l₁ l₂ : Title) : Prop :=
  (M.symm l₁, l₂) ∈ G.edges

instance instDecidableContractionArc [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l₁ l₂ : Title) :
    Decidable (G.contractionArc M l₁ l₂) :=
  inferInstanceAs (Decidable ((M.symm l₁, l₂) ∈ G.edges))

@[simp]
lemma contractionArc_iff {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {l₁ l₂ : Title} :
    G.contractionArc M l₁ l₂ ↔ (M.symm l₁, l₂) ∈ G.edges :=
  Iff.rfl

@[simp]
lemma contractionArc_apply_iff {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {i : Buyer} {l : Title} :
    G.contractionArc M (M i) l ↔ (i, l) ∈ G.edges := by
  simp [contractionArc]

lemma contractionArc_refl {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    (hM : G.IsPerfectMatching M) (l : Title) :
    G.contractionArc M l l := by
  have h := hM (M.symm l)
  simpa [contractionArc] using h

/-- Arc weight `w(l₁, l₂) = A (M.symm l₁) l₂ - A (M.symm l₁) l₁` in the contraction digraph. -/
def contractionWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (l₁ l₂ : Title) : ℝ :=
  A (M.symm l₁) l₂ - A (M.symm l₁) l₁

@[simp]
lemma contractionWeight_apply (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (i : Buyer) (l : Title) :
    contractionWeight A M (M i) l = A i l - A i (M i) := by
  simp [contractionWeight]

@[simp]
lemma contractionWeight_self (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (l : Title) :
    contractionWeight A M l l = 0 := by
  simp [contractionWeight]

/-- Directed walk in the contraction digraph starting at `l` and traversing subsequent
titles `ls`. -/
def IsContractionWalk (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    Title → List Title → Prop
  | _, [] => True
  | l₁, l₂ :: ls => G.contractionArc M l₁ l₂ ∧ G.IsContractionWalk M l₂ ls

@[simp]
lemma isContractionWalk_nil (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) :
    G.IsContractionWalk M l [] :=
  trivial

@[simp]
lemma isContractionWalk_cons {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l₁ l₂ : Title} {ls : List Title} :
    G.IsContractionWalk M l₁ (l₂ :: ls) ↔
      G.contractionArc M l₁ l₂ ∧ G.IsContractionWalk M l₂ ls :=
  Iff.rfl

/-- Terminal title of a walk starting at `l` with subsequent vertices `ls`. -/
def walkEnd : Title → List Title → Title
  | l, [] => l
  | _, l₂ :: ls => walkEnd l₂ ls

@[simp]
lemma walkEnd_nil (l : Title) : walkEnd l [] = l := rfl

@[simp]
lemma walkEnd_cons (l₁ l₂ : Title) (ls : List Title) :
    walkEnd l₁ (l₂ :: ls) = walkEnd l₂ ls := rfl

lemma walkEnd_append (l : Title) (ls₁ ls₂ : List Title) :
    walkEnd l (ls₁ ++ ls₂) = walkEnd (walkEnd l ls₁) ls₂ := by
  induction ls₁ generalizing l with
  | nil => rfl
  | cons x xs ih => exact ih x

@[simp]
lemma walkEnd_concat (l last : Title) (ls : List Title) :
    walkEnd l (ls ++ [last]) = last := by
  rw [walkEnd_append]
  rfl

/-- Total arc weight of a walk starting at `l` with subsequent vertices `ls`. -/
def walkWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    Title → List Title → ℝ
  | _, [] => 0
  | l₁, l₂ :: ls => contractionWeight A M l₁ l₂ + walkWeight A M l₂ ls

@[simp]
lemma walkWeight_nil (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (l : Title) :
    walkWeight A M l [] = 0 := rfl

@[simp]
lemma walkWeight_cons (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    (l₁ l₂ : Title) (ls : List Title) :
    walkWeight A M l₁ (l₂ :: ls) = contractionWeight A M l₁ l₂ + walkWeight A M l₂ ls := rfl

lemma isContractionWalk_append_iff {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    (l : Title) (ls₁ ls₂ : List Title) :
    G.IsContractionWalk M l (ls₁ ++ ls₂) ↔
      G.IsContractionWalk M l ls₁ ∧ G.IsContractionWalk M (walkEnd l ls₁) ls₂ := by
  induction ls₁ generalizing l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, isContractionWalk_cons, walkEnd_cons, ih x, and_assoc]

lemma walkWeight_append (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    (l : Title) (ls₁ ls₂ : List Title) :
    walkWeight A M l (ls₁ ++ ls₂) =
      walkWeight A M l ls₁ + walkWeight A M (walkEnd l ls₁) ls₂ := by
  induction ls₁ generalizing l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, walkWeight_cons, walkEnd_cons, ih x]
      ring

/-- A simple directed path in the contraction digraph starting at `l` with subsequent
vertices `ls`: a directed walk visiting no title more than once. -/
def IsSimpleContractionPath (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (l : Title) (ls : List Title) : Prop :=
  G.IsContractionWalk M l ls ∧ (l :: ls).Nodup

/-- Directed reachability in the contraction digraph. -/
def ContractionReachable (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (l₁ l₂ : Title) : Prop :=
  ∃ ls : List Title, G.IsContractionWalk M l₁ ls ∧ walkEnd l₁ ls = l₂

lemma ContractionReachable.refl {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (l : Title) :
    G.ContractionReachable M l l :=
  ⟨[], trivial, rfl⟩

lemma ContractionReachable.trans {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l₁ l₂ l₃ : Title} (h₁₂ : G.ContractionReachable M l₁ l₂)
    (h₂₃ : G.ContractionReachable M l₂ l₃) :
    G.ContractionReachable M l₁ l₃ := by
  rcases h₁₂ with ⟨ls₁, hw₁, rfl⟩
  rcases h₂₃ with ⟨ls₂, hw₂, rfl⟩
  exact ⟨ls₁ ++ ls₂, (isContractionWalk_append_iff l₁ ls₁ ls₂).mpr ⟨hw₁, hw₂⟩,
    walkEnd_append l₁ ls₁ ls₂⟩

lemma ContractionReachable.of_arc {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l₁ l₂ : Title} (h : G.contractionArc M l₁ l₂) :
    G.ContractionReachable M l₁ l₂ :=
  ⟨[l₂], ⟨h, trivial⟩, rfl⟩

/-- Loop-erasure: every directed walk in the contraction digraph can be shortened to a
simple directed path with the same start and end titles. -/
lemma exists_simpleContractionPath_of_walk [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {l : Title} {ls : List Title}
    (hw : G.IsContractionWalk M l ls) :
    ∃ ls' : List Title, G.IsSimpleContractionPath M l ls' ∧ walkEnd l ls' = walkEnd l ls := by
  induction ls generalizing l with
  | nil =>
      exact ⟨[], ⟨trivial, List.nodup_singleton l⟩, rfl⟩
  | cons l₂ ls ih =>
      rcases hw with ⟨harc, hw'⟩
      obtain ⟨ls', ⟨hw_simple, hnodup⟩, hend⟩ := ih hw'
      by_cases hmem : l ∈ l₂ :: ls'
      · obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
        have hfull : G.IsContractionWalk M l ((pre ++ [l]) ++ suf) := by
          have : l₂ :: ls' = (pre ++ [l]) ++ suf := by simpa using hsplit
          rw [← this]
          exact ⟨harc, hw_simple⟩
        have hsuf_walk : G.IsContractionWalk M l suf := by
          have hpair := (isContractionWalk_append_iff l (pre ++ [l]) suf).mp hfull
          simpa using hpair.2
        have hsuf_nodup : (l :: suf).Nodup := by
          have hnd : (pre ++ l :: suf).Nodup := by rwa [← hsplit]
          exact (List.nodup_append.mp hnd).2.1
        have hsuf_end : walkEnd l suf = walkEnd l₂ ls' := by
          have : walkEnd l (l₂ :: ls') = walkEnd l (pre ++ l :: suf) := by rw [hsplit]
          have h1 : walkEnd l (pre ++ l :: suf) = walkEnd l ((pre ++ [l]) ++ suf) := by simp
          rw [walkEnd_cons, hend] at this
          rw [h1, walkEnd_append, walkEnd_concat] at this
          simpa [hend] using this.symm
        exact ⟨suf, ⟨hsuf_walk, hsuf_nodup⟩, by simpa [hend] using hsuf_end⟩
      · exact ⟨l₂ :: ls', ⟨⟨harc, hw_simple⟩, List.nodup_cons.mpr ⟨hmem, hnodup⟩⟩,
          by simpa using hend⟩

lemma contractionReachable_iff_exists_simplePath [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {l₁ l₂ : Title} :
    G.ContractionReachable M l₁ l₂ ↔
      ∃ ls : List Title, G.IsSimpleContractionPath M l₁ ls ∧ walkEnd l₁ ls = l₂ := by
  constructor
  · rintro ⟨ls, hw, rfl⟩
    exact exists_simpleContractionPath_of_walk hw
  · rintro ⟨ls, ⟨hw, _⟩, hend⟩
    exact ⟨ls, hw, hend⟩

/-- Mutual reachability (same strongly connected component) in the contraction digraph. -/
def ContractionSameSCC (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (l₁ l₂ : Title) : Prop :=
  G.ContractionReachable M l₁ l₂ ∧ G.ContractionReachable M l₂ l₁

lemma ContractionSameSCC.refl {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (l : Title) :
    G.ContractionSameSCC M l l :=
  ⟨ContractionReachable.refl l, ContractionReachable.refl l⟩

lemma ContractionSameSCC.symm {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l₁ l₂ : Title} (h : G.ContractionSameSCC M l₁ l₂) :
    G.ContractionSameSCC M l₂ l₁ :=
  ⟨h.2, h.1⟩

lemma ContractionSameSCC.trans {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l₁ l₂ l₃ : Title} (h₁₂ : G.ContractionSameSCC M l₁ l₂)
    (h₂₃ : G.ContractionSameSCC M l₂ l₃) :
    G.ContractionSameSCC M l₁ l₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- A directed cycle (nonempty closed directed walk `l₀ → l₁ → ... → l_{r-1} → l₀`)
in the contraction digraph, represented by its nonempty list of vertices `c = [l₀, ..., l_{r-1}]`. -/
def IsContractionCycle (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (c : List Title) : Prop :=
  ∃ l₀ tl, c = l₀ :: tl ∧ G.IsContractionWalk M l₀ (tl ++ [l₀])

/-- A simple directed cycle in the contraction digraph: a directed cycle with no repeated titles. -/
def IsSimpleContractionCycle (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title)
    (c : List Title) : Prop :=
  G.IsContractionCycle M c ∧ c.Nodup

/-- Total weight of a directed cycle `c = [l₀, ..., l_{r-1}]` (`l₀ → ... → l_{r-1} → l₀`). -/
def cycleWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) : List Title → ℝ
  | [] => 0
  | l₀ :: tl => walkWeight A M l₀ (tl ++ [l₀])

@[simp]
lemma cycleWeight_cons (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (l₀ : Title) (tl : List Title) :
    cycleWeight A M (l₀ :: tl) = walkWeight A M l₀ (tl ++ [l₀]) := rfl

private lemma exists_dup_split [DecidableEq Title] {xs : List Title} (h : ¬ xs.Nodup) :
    ∃ (p m s : List Title) (x : Title), xs = p ++ (x :: m ++ (x :: s)) := by
  induction xs with
  | nil => exact False.elim (h List.nodup_nil)
  | cons y ys ih =>
      rw [List.nodup_cons, not_and_or] at h
      rcases h with hy | hnd
      · rw [not_not] at hy
        obtain ⟨m, s, rfl⟩ := List.append_of_mem hy
        exact ⟨[], m, s, y, by simp⟩
      · obtain ⟨p, m, s, x, rfl⟩ := ih hnd
        exact ⟨y :: p, m, s, x, by simp⟩

/-- If no simple directed cycle has positive weight, then no directed cycle (closed walk)
of any length has positive weight. -/
lemma cycleWeight_nonpos_of_simple [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    (hsimple : ∀ c : List Title, G.IsSimpleContractionCycle M c → cycleWeight A M c ≤ 0) :
    ∀ c : List Title, G.IsContractionCycle M c → cycleWeight A M c ≤ 0 := by
  suffices ∀ n : ℕ, ∀ c : List Title, c.length ≤ n →
      G.IsContractionCycle M c → cycleWeight A M c ≤ 0 by
    intro c hc
    exact this c.length c le_rfl hc
  intro n
  induction n with
  | zero =>
      rintro c hlen ⟨l₀, tl, rfl, _⟩
      simp at hlen
  | succ n ih =>
      intro c hlen hc
      by_cases hnd : c.Nodup
      · exact hsimple c ⟨hc, hnd⟩
      · rcases hc with ⟨l₀, tl, rfl, hwalk⟩
        obtain ⟨p, m, s, x, heq⟩ := exists_dup_split hnd
        cases p with
        | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            have hsplit : (m ++ l₀ :: s) ++ [l₀] = (m ++ [l₀]) ++ (s ++ [l₀]) := by simp
            rw [hsplit] at hwalk
            have hpair := (isContractionWalk_append_iff l₀ (m ++ [l₀]) (s ++ [l₀])).mp hwalk
            rw [walkEnd_concat] at hpair
            have hc₁ : G.IsContractionCycle M (l₀ :: m) := ⟨l₀, m, rfl, hpair.1⟩
            have hc₂ : G.IsContractionCycle M (l₀ :: s) := ⟨l₀, s, rfl, hpair.2⟩
            have hlen₁ : (l₀ :: m).length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen ⊢
              omega
            have hlen₂ : (l₀ :: s).length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen ⊢
              omega
            have hw₁ := ih (l₀ :: m) hlen₁ hc₁
            have hw₂ := ih (l₀ :: s) hlen₂ hc₂
            have hwt : cycleWeight A M (l₀ :: (m ++ l₀ :: s)) =
                cycleWeight A M (l₀ :: m) + cycleWeight A M (l₀ :: s) := by
              simp only [cycleWeight_cons]
              rw [hsplit, walkWeight_append, walkEnd_concat]
            linarith
        | cons y p' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            have hsplit : p' ++ x :: (m ++ x :: s) ++ [l₀] =
                (p' ++ [x]) ++ ((m ++ [x]) ++ (s ++ [l₀])) := by simp
            rw [hsplit] at hwalk
            have hp1 := (isContractionWalk_append_iff l₀ (p' ++ [x])
              ((m ++ [x]) ++ (s ++ [l₀]))).mp hwalk
            rw [walkEnd_concat] at hp1
            have hp2 := (isContractionWalk_append_iff x (m ++ [x]) (s ++ [l₀])).mp hp1.2
            rw [walkEnd_concat] at hp2
            have hc₁ : G.IsContractionCycle M (x :: m) := ⟨x, m, rfl, hp2.1⟩
            have houter_walk : G.IsContractionWalk M l₀ ((p' ++ x :: s) ++ [l₀]) := by
              have hs' : (p' ++ x :: s) ++ [l₀] = (p' ++ [x]) ++ (s ++ [l₀]) := by simp
              rw [hs']
              refine (isContractionWalk_append_iff l₀ (p' ++ [x]) (s ++ [l₀])).mpr ⟨hp1.1, ?_⟩
              simpa using hp2.2
            have hc₂ : G.IsContractionCycle M (l₀ :: (p' ++ x :: s)) :=
              ⟨l₀, p' ++ x :: s, rfl, houter_walk⟩
            have hlen₁ : (x :: m).length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen ⊢
              omega
            have hlen₂ : (l₀ :: (p' ++ x :: s)).length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen ⊢
              omega
            have hw₁ := ih (x :: m) hlen₁ hc₁
            have hw₂ := ih (l₀ :: (p' ++ x :: s)) hlen₂ hc₂
            have hwt : cycleWeight A M (l₀ :: (p' ++ x :: (m ++ x :: s))) =
                cycleWeight A M (x :: m) + cycleWeight A M (l₀ :: (p' ++ x :: s)) := by
              simp only [cycleWeight_cons]
              have hs' : (p' ++ x :: s) ++ [l₀] = (p' ++ [x]) ++ (s ++ [l₀]) := by simp
              rw [hsplit, hs',
                walkWeight_append A M l₀ (p' ++ [x]), walkEnd_concat,
                walkWeight_append A M x (m ++ [x]), walkEnd_concat,
                walkWeight_append A M l₀ (p' ++ [x]), walkEnd_concat]
              ring
            linarith

end ContractionDigraph

/-! ### Cycle Rotation, Permutation Cycle Decomposition, and Optimality Criterion -/

section CycleOptimality

variable {Buyer Title : Type*}

private lemma isContractionWalk_iff_forall_getElem {G : BipOpenGraph Buyer Title}
    {M : Buyer ≃ Title} (x : Title) (ys : List Title) :
    G.IsContractionWalk M x ys ↔
      ∀ (k : ℕ) (hk : k < ys.length),
        G.contractionArc M ((x :: ys)[k]'(Nat.lt_succ_of_lt hk))
          ((x :: ys)[k + 1]'(Nat.succ_lt_succ hk)) := by
  induction ys generalizing x with
  | nil => simp
  | cons y ys ih =>
      constructor
      · rintro ⟨harc, hw⟩ k hk
        cases k with
        | zero => simpa using harc
        | succ k =>
            have hk' : k < ys.length := Nat.lt_of_succ_lt_succ hk
            exact (ih y).mp hw k hk'
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ _), (ih y).mpr fun k hk => ?_⟩
        exact h (k + 1) (Nat.succ_lt_succ hk)

private lemma walkWeight_eq_sum_fin (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    (x : Title) (ys : List Title) :
    walkWeight A M x ys =
      ∑ k : Fin ys.length,
        contractionWeight A M ((x :: ys)[k.1]'(Nat.lt_succ_of_lt k.2))
          ((x :: ys)[k.1 + 1]'(Nat.succ_lt_succ k.2)) := by
  induction ys generalizing x with
  | nil => simp
  | cons y ys ih =>
      rw [walkWeight_cons, ih y]
      symm
      change (∑ k : Fin (ys.length + 1),
        contractionWeight A M ((x :: y :: ys)[k.1]'(Nat.lt_succ_of_lt k.2))
          ((x :: y :: ys)[k.1 + 1]'(Nat.succ_lt_succ k.2))) = _
      rw [Fin.sum_univ_succ]
      rfl

private lemma concat_getElem_left (l₀ : Title) (tl : List Title)
    (k : ℕ) (hk : k < (l₀ :: tl).length) :
    (l₀ :: (tl ++ [l₀]))[k]'(by simp only [List.length_cons, List.length_append] at hk ⊢; omega) =
      (l₀ :: tl)[k]'hk := by
  have heq : (l₀ :: (tl ++ [l₀])) = (l₀ :: tl) ++ [l₀] := rfl
  simp_rw [heq]
  exact List.getElem_append_left hk

private lemma formPerm_getElem_eq_concat_succ [DecidableEq Title]
    {l₀ : Title} {tl : List Title}
    (hnd : (l₀ :: tl).Nodup) (k : ℕ) (hk : k < (l₀ :: tl).length) :
    (l₀ :: tl).formPerm ((l₀ :: tl)[k]'hk) =
      ((l₀ :: (tl ++ [l₀]))[k + 1]'(by simp only [List.length_cons, List.length_append] at hk ⊢; omega)) := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · have hk1 : k + 1 < (l₀ :: tl).length := Nat.succ_lt_succ hlt
    rw [List.formPerm_apply_lt_getElem (l₀ :: tl) hnd k hk1]
    exact (concat_getElem_left l₀ tl (k + 1) hk1).symm
  · rw [List.formPerm_apply_getElem_length l₀ tl]
    have heq : (l₀ :: (tl ++ [l₀])) = (l₀ :: tl) ++ [l₀] := rfl
    simp_rw [heq]
    simp

private lemma sum_fin_getElem_eq_sum_toFinset [DecidableEq Title]
    (f : Title → ℝ) : ∀ (xs : List Title), xs.Nodup →
      (∑ k : Fin xs.length, f (xs[k.1]'k.2)) = ∑ l ∈ xs.toFinset, f l
  | [], _ => by simp
  | x :: xs, hnd => by
      obtain ⟨hx_notmem, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_not_fin : x ∉ xs.toFinset := by simpa using hx_notmem
      change (∑ k : Fin (xs.length + 1), f ((x :: xs)[k.1]'k.2)) = _
      rw [Fin.sum_univ_succ, List.toFinset_cons, Finset.sum_insert hx_not_fin]
      congr 1
      exact sum_fin_getElem_eq_sum_toFinset f xs hxs_nd

lemma isSimpleContractionCycle_iff_formPerm [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    {M : Buyer ≃ Title} {l₀ : Title} {tl : List Title} (hnd : (l₀ :: tl).Nodup) :
    G.IsSimpleContractionCycle M (l₀ :: tl) ↔
      ∀ l ∈ (l₀ :: tl), G.contractionArc M l ((l₀ :: tl).formPerm l) := by
  constructor
  · rintro ⟨⟨l₀', tl', heq, hwalk⟩, _⟩ l hl
    simp only [List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have hk' : k < (tl ++ [l₀]).length := by simpa using hk
    have harc := (isContractionWalk_iff_forall_getElem l₀ (tl ++ [l₀])).mp hwalk k hk'
    rw [concat_getElem_left l₀ tl k hk, ← formPerm_getElem_eq_concat_succ hnd k hk] at harc
    exact harc
  · intro hall
    refine ⟨⟨l₀, tl, rfl, (isContractionWalk_iff_forall_getElem l₀ (tl ++ [l₀])).mpr ?_⟩, hnd⟩
    intro k hk
    have hk' : k < (l₀ :: tl).length := by simpa using hk
    have hmem : (l₀ :: tl)[k]'hk' ∈ (l₀ :: tl) := List.getElem_mem hk'
    have harc := hall _ hmem
    rw [concat_getElem_left l₀ tl k hk', ← formPerm_getElem_eq_concat_succ hnd k hk']
    exact harc

lemma cycleWeight_eq_sum_toFinset [DecidableEq Title]
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    {c : List Title} (hnd : c.Nodup) :
    cycleWeight A M c =
      ∑ l ∈ c.toFinset, contractionWeight A M l (c.formPerm l) := by
  cases c with
  | nil => simp [cycleWeight]
  | cons l₀ tl =>
      rw [cycleWeight_cons, walkWeight_eq_sum_fin]
      have hlen : (tl ++ [l₀]).length = (l₀ :: tl).length := by simp
      let e : Fin (tl ++ [l₀]).length ≃ Fin (l₀ :: tl).length := finCongr hlen
      rw [← Equiv.sum_comp e.symm]
      have hsum_fin :
          (∑ k : Fin (l₀ :: tl).length,
            contractionWeight A M
              ((l₀ :: (tl ++ [l₀]))[(e.symm k).1]'(Nat.lt_succ_of_lt (e.symm k).2))
              ((l₀ :: (tl ++ [l₀]))[(e.symm k).1 + 1]'(Nat.succ_lt_succ (e.symm k).2))) =
          ∑ k : Fin (l₀ :: tl).length,
            contractionWeight A M ((l₀ :: tl)[k.1]'k.2)
              ((l₀ :: tl).formPerm ((l₀ :: tl)[k.1]'k.2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 := concat_getElem_left l₀ tl k.1 k.2
        have h2 := formPerm_getElem_eq_concat_succ hnd k.1 k.2
        simpa [e, h1] using congrArg (contractionWeight A M ((l₀ :: tl)[k.1]'k.2)) h2.symm
      rw [hsum_fin]
      exact sum_fin_getElem_eq_sum_toFinset
        (fun l => contractionWeight A M l ((l₀ :: tl).formPerm l)) (l₀ :: tl) hnd

/-- Rotating a perfect matching `M` along a list `c : List Title` via `c.formPerm`. -/
def rotateMatching [DecidableEq Title] (M : Buyer ≃ Title) (c : List Title) : Buyer ≃ Title :=
  M.trans c.formPerm

/-- Rotating a perfect matching `M ∈ G.perfectMatchings` along any simple directed cycle `c`
yields a valid perfect matching `M' ∈ G.perfectMatchings`. -/
lemma rotateMatching_mem_perfectMatchings [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {c : List Title} (hc : G.IsSimpleContractionCycle M c) :
    rotateMatching M c ∈ G.perfectMatchings := by
  rw [mem_perfectMatchings] at hM ⊢
  intro i
  rcases hc with ⟨⟨l₀, tl, rfl, hwalk⟩, hnd⟩
  have hall := (isSimpleContractionCycle_iff_formPerm hnd).mp ⟨⟨l₀, tl, rfl, hwalk⟩, hnd⟩
  by_cases hmem : M i ∈ l₀ :: tl
  · have harc := hall (M i) hmem
    simpa [rotateMatching, contractionArc] using harc
  · have hfix : (l₀ :: tl).formPerm (M i) = M i := List.formPerm_apply_of_notMem hmem
    simpa [rotateMatching, hfix] using hM i

/-- Rotating a matching `M` along a simple directed cycle `c` changes its matching score by
`cycleWeight A M c`. -/
lemma matchingScore_rotateMatching [Fintype Buyer] [Fintype Title] [DecidableEq Title]
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    {c : List Title} (hnd : c.Nodup) :
    matchingScore A (rotateMatching M c) = matchingScore A M + cycleWeight A M c := by
  have hdiff : matchingScore A (rotateMatching M c) - matchingScore A M =
      ∑ i : Buyer, (A i (c.formPerm (M i)) - A i (M i)) := by
    simp only [matchingScore, rotateMatching, Equiv.trans_apply, Finset.sum_sub_distrib]
  have hreindex : (∑ i : Buyer, (A i (c.formPerm (M i)) - A i (M i))) =
      ∑ l : Title, contractionWeight A M l (c.formPerm l) := by
    rw [← Equiv.sum_comp M.symm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [contractionWeight]
  have hsupp : (∑ l : Title, contractionWeight A M l (c.formPerm l)) =
      ∑ l ∈ c.toFinset, contractionWeight A M l (c.formPerm l) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hnotmem => ?_
    have hnl : l ∉ c := by simpa using hnotmem
    rw [List.formPerm_apply_of_notMem hnl, contractionWeight_self]
  rw [cycleWeight_eq_sum_toFinset hnd, ← hsupp, ← hreindex, ← hdiff]
  ring

/-- Every cycle factor `τ ∈ Equiv.Perm.cycleFactorsFinset (M.symm.trans M')` of the permutation
relating two perfect matchings `M, M' ∈ G.perfectMatchings` arises from a simple directed cycle `c`
in the contraction digraph with `c.formPerm = τ` and
`cycleWeight A M c = ∑ l ∈ τ.support, contractionWeight A M l (τ l)`. -/
lemma exists_simpleCycle_of_mem_cycleFactorsFinset [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    {M M' : Buyer ≃ Title} (_hM : M ∈ G.perfectMatchings) (hM' : M' ∈ G.perfectMatchings)
    {τ : Equiv.Perm Title}
    (hτ : τ ∈ Equiv.Perm.cycleFactorsFinset (M.symm.trans M' : Equiv.Perm Title)) :
    ∃ c : List Title,
      G.IsSimpleContractionCycle M c ∧
      c.formPerm = τ ∧
      cycleWeight A M c = ∑ l ∈ τ.support, contractionWeight A M l (τ l) := by
  let σ : Equiv.Perm Title := M.symm.trans M'
  obtain ⟨hτ_cycle, hτ_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ
  obtain ⟨l₀, hl₀⟩ := hτ_cycle.nonempty_support
  let c : List Title := τ.toList l₀
  have hc_nd : c.Nodup := Equiv.Perm.nodup_toList τ l₀
  have hc_len : 2 ≤ c.length := Equiv.Perm.two_le_length_toList_iff_mem_support.mpr hl₀
  have hc_mem_iff : ∀ y : Title, y ∈ c ↔ y ∈ τ.support := by
    intro y
    rw [Equiv.Perm.mem_toList_iff]
    constructor
    · rintro ⟨hsc, _⟩
      exact hsc.mem_support_iff.mp hl₀
    · intro hy
      exact ⟨hτ_cycle.sameCycle (Equiv.Perm.mem_support.mp hl₀) (Equiv.Perm.mem_support.mp hy), hl₀⟩
  have hc_toFinset : c.toFinset = τ.support := by
    ext y
    simpa using hc_mem_iff y
  have hc_formPerm : c.formPerm = τ := by
    ext y
    by_cases hy : y ∈ c
    · rw [List.formPerm_apply_mem_eq_next hc_nd y hy, Equiv.Perm.next_toList_eq_apply τ l₀ y hy]
    · have hys : y ∉ τ.support := fun hs => hy ((hc_mem_iff y).mpr hs)
      rw [List.formPerm_apply_of_notMem hy, Equiv.Perm.notMem_support.mp hys]
  have hc_nonempty : ∃ a tl, c = a :: tl := by
    cases h : c with
    | nil => simp [h] at hc_len
    | cons a tl => exact ⟨a, tl, rfl⟩
  obtain ⟨a, tl, hc_eq⟩ := hc_nonempty
  have hc_simple : G.IsSimpleContractionCycle M c := by
    rw [hc_eq]
    have hnd' : (a :: tl).Nodup := hc_eq ▸ hc_nd
    rw [isSimpleContractionCycle_iff_formPerm hnd']
    intro l hl
    have hl_c : l ∈ c := hc_eq ▸ hl
    have hl_supp : l ∈ τ.support := (hc_mem_iff l).mp hl_c
    have hfp : (a :: tl).formPerm l = σ l := by
      have : (a :: tl).formPerm = τ := hc_eq ▸ hc_formPerm
      rw [this, hτ_eq l hl_supp]
    rw [hfp, contractionArc_iff]
    have hM'_pm := mem_perfectMatchings.mp hM'
    exact hM'_pm (M.symm l)
  refine ⟨c, hc_simple, hc_formPerm, ?_⟩
  rw [cycleWeight_eq_sum_toFinset hc_nd, hc_toFinset]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc_formPerm]

/-- Decomposition of `matchingScore A M' - matchingScore A M` into the disjoint cycle factors
of `M.symm.trans M'`. -/
lemma matchingScore_sub_eq_sum_cycleFactors [Fintype Buyer] [Fintype Title] [DecidableEq Title]
    (A : Buyer → Title → ℝ) (M M' : Buyer ≃ Title) :
    matchingScore A M' - matchingScore A M =
      ∑ τ ∈ Equiv.Perm.cycleFactorsFinset (M.symm.trans M' : Equiv.Perm Title),
        ∑ l ∈ τ.support, contractionWeight A M l (τ l) := by
  let σ : Equiv.Perm Title := M.symm.trans M'
  have hdiff : matchingScore A M' - matchingScore A M =
      ∑ l : Title, contractionWeight A M l (σ l) := by
    simp only [matchingScore, ← Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp M.symm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [contractionWeight, σ]
  have hsupp : (∑ l : Title, contractionWeight A M l (σ l)) =
      ∑ l ∈ σ.support, contractionWeight A M l (σ l) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hnotmem => ?_
    rw [Equiv.Perm.notMem_support.mp hnotmem, contractionWeight_self]
  have hbiUnion : σ.cycleFactorsFinset.biUnion Equiv.Perm.support = σ.support := by
    ext l
    simp only [Finset.mem_biUnion]
    exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.symm
  have hdisj : (σ.cycleFactorsFinset : Set (Equiv.Perm Title)).PairwiseDisjoint Equiv.Perm.support := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    exact (σ.cycleFactorsFinset_pairwise_disjoint hτ₁ hτ₂ hne).disjoint_support
  rw [hdiff, hsupp, ← hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  obtain ⟨_, hτ_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hτ_eq l hl]

/-- A perfect matching `M ∈ G.perfectMatchings` attains `G.maxMatchingScore hM A` if and only if
no simple directed cycle in the contraction digraph has positive weight. -/
theorem matchingScore_eq_maxMatchingScore_iff_no_pos_simpleCycle
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM_mem : M ∈ G.perfectMatchings) :
    matchingScore A M = G.maxMatchingScore hM A ↔
      ∀ c : List Title, G.IsSimpleContractionCycle M c → cycleWeight A M c ≤ 0 := by
  constructor
  · intro hopt c hc
    have hrot_mem := rotateMatching_mem_perfectMatchings hM_mem hc
    have hle := G.matchingScore_le_maxMatchingScore hM A hrot_mem
    rw [matchingScore_rotateMatching A M hc.2, ← hopt] at hle
    linarith
  · intro hno_pos
    apply le_antisymm (G.matchingScore_le_maxMatchingScore hM A hM_mem)
    refine Finset.sup'_le hM (matchingScore A) fun M' hM'_mem => ?_
    have hdecomp := matchingScore_sub_eq_sum_cycleFactors A M M'
    have hnonpos :
        (∑ τ ∈ Equiv.Perm.cycleFactorsFinset (M.symm.trans M' : Equiv.Perm Title),
          ∑ l ∈ τ.support, contractionWeight A M l (τ l)) ≤ 0 := by
      refine Finset.sum_nonpos fun τ hτ => ?_
      obtain ⟨c, hc, _, hwt⟩ := exists_simpleCycle_of_mem_cycleFactorsFinset A hM_mem hM'_mem hτ
      rw [← hwt]
      exact hno_pos c hc
    linarith

/-- A perfect matching `M ∈ G.perfectMatchings` attains `G.maxMatchingScore hM A` if and only if
no directed cycle (of any length, simple or non-simple) in the contraction digraph has positive
total weight. -/
theorem matchingScore_eq_maxMatchingScore_iff_no_pos_cycle
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM_mem : M ∈ G.perfectMatchings) :
    matchingScore A M = G.maxMatchingScore hM A ↔
      ∀ c : List Title, G.IsContractionCycle M c → cycleWeight A M c ≤ 0 := by
  rw [matchingScore_eq_maxMatchingScore_iff_no_pos_simpleCycle hM A hM_mem]
  constructor
  · exact cycleWeight_nonpos_of_simple
  · intro h c hc
    exact h c hc.1

end CycleOptimality

/-! ### Longest-Path Supporting Subsidies and Supporting Slack Bounds -/

section LongestPathSubsidies

variable {Buyer Title : Type*}

/-- Finite set of all directed walks of length at most `n` in the contraction digraph
starting at `l`. -/
def walksUpTo [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    ℕ → Title → Finset (List Title)
  | 0, _ => {[]}
  | n + 1, l =>
      insert []
        ((Finset.univ.filter (fun l' => G.contractionArc M l l')).biUnion
          (fun l' => (G.walksUpTo M n l').image (fun ls => l' :: ls)))

lemma nil_mem_walksUpTo [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (n : ℕ) (l : Title) :
    [] ∈ G.walksUpTo M n l := by
  cases n <;> simp [walksUpTo]

lemma walksUpTo_nonempty [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (n : ℕ) (l : Title) :
    (G.walksUpTo M n l).Nonempty :=
  ⟨[], G.nil_mem_walksUpTo M n l⟩

@[simp]
lemma mem_walksUpTo_iff [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {n : ℕ} {l : Title} {ls : List Title} :
    ls ∈ G.walksUpTo M n l ↔ G.IsContractionWalk M l ls ∧ ls.length ≤ n := by
  induction n generalizing l ls with
  | zero =>
      cases ls <;> simp [walksUpTo]
  | succ n ih =>
      cases ls with
      | nil => simp [walksUpTo]
      | cons l' ls' =>
          simp only [walksUpTo, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq,
            isContractionWalk_cons, List.length_cons, Nat.add_le_add_iff_right]
          constructor
          · rintro ⟨a, ha, b, hb, rfl, rfl⟩
            obtain ⟨hw, hlen⟩ := ih.mp hb
            exact ⟨⟨ha, hw⟩, hlen⟩
          · rintro ⟨⟨ha, hw⟩, hlen⟩
            exact ⟨l', ha, ls', ih.mpr ⟨hw, hlen⟩, rfl, rfl⟩

/-- Finite set of all simple directed paths in the contraction digraph starting at `l`. -/
def simplePathsFrom [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) :
    Finset (List Title) :=
  (G.walksUpTo M (Fintype.card Title) l).filter (fun ls => (l :: ls).Nodup)

lemma nil_mem_simplePathsFrom [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) :
    [] ∈ G.simplePathsFrom M l := by
  simp [simplePathsFrom]

lemma simplePathsFrom_nonempty [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) :
    (G.simplePathsFrom M l).Nonempty :=
  ⟨[], G.nil_mem_simplePathsFrom M l⟩

@[simp]
lemma mem_simplePathsFrom_iff [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {l : Title} {ls : List Title} :
    ls ∈ G.simplePathsFrom M l ↔ G.IsSimpleContractionPath M l ls := by
  simp only [simplePathsFrom, Finset.mem_filter, mem_walksUpTo_iff, IsSimpleContractionPath]
  constructor
  · rintro ⟨⟨hw, _⟩, hnd⟩
    exact ⟨hw, hnd⟩
  · rintro ⟨hw, hnd⟩
    have hcard : (l :: ls).length ≤ Fintype.card Title := hnd.length_le_card
    simp only [List.length_cons] at hcard
    exact ⟨⟨hw, Nat.le_of_succ_le hcard⟩, hnd⟩

instance instDecidableContractionReachable [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l₁ l₂ : Title) :
    Decidable (G.ContractionReachable M l₁ l₂) :=
  decidable_of_iff (∃ ls ∈ G.simplePathsFrom M l₁, walkEnd l₁ ls = l₂)
    (by simp [contractionReachable_iff_exists_simplePath])

instance instDecidableContractionSameSCC [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l₁ l₂ : Title) :
    Decidable (G.ContractionSameSCC M l₁ l₂) :=
  inferInstanceAs (Decidable (G.ContractionReachable M l₁ l₂ ∧ G.ContractionReachable M l₂ l₁))

/-- Minimum supporting subsidy at title `l`: the maximum weight over all simple directed paths
in the contraction digraph starting at `l` (including the empty path of weight `0`). -/
noncomputable def minSubsidy [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (l : Title) : ℝ :=
  (G.simplePathsFrom M l).sup' (G.simplePathsFrom_nonempty M l) (walkWeight A M l)

lemma walkWeight_le_minSubsidy [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) {l : Title} {ls : List Title}
    (hls : G.IsSimpleContractionPath M l ls) :
    walkWeight A M l ls ≤ G.minSubsidy A M l :=
  Finset.le_sup' (walkWeight A M l) (G.mem_simplePathsFrom_iff.mpr hls)

lemma exists_simplePath_eq_minSubsidy [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (l : Title) :
    ∃ ls : List Title, G.IsSimpleContractionPath M l ls ∧
      walkWeight A M l ls = G.minSubsidy A M l := by
  obtain ⟨ls, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup' (G.simplePathsFrom_nonempty M l) (walkWeight A M l)
  exact ⟨ls, G.mem_simplePathsFrom_iff.mp hmem, heq.symm⟩

/-- Every longest-path subsidy is nonnegative (`0 ≤ minSubsidy G A M l`), witnessed by the
empty path starting at `l`. -/
theorem minSubsidy_nonneg [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (l : Title) :
    0 ≤ G.minSubsidy A M l := by
  have h := G.walkWeight_le_minSubsidy A M (l := l) (ls := []) ⟨trivial, List.nodup_singleton l⟩
  simpa using h

/-- If no simple directed cycle has positive weight, `minSubsidy G A M` supports `M`. -/
lemma isSupportingSubsidy_minSubsidy_of_no_pos_simpleCycle
    [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    (hno_pos : ∀ c : List Title, G.IsSimpleContractionCycle M c → cycleWeight A M c ≤ 0) :
    G.IsSupportingSubsidy A M (G.minSubsidy A M) := by
  refine ⟨G.minSubsidy_nonneg A M, fun i l hil => ?_⟩
  obtain ⟨ls, ⟨hw, hnd⟩, hwt⟩ := G.exists_simplePath_eq_minSubsidy A M l
  have harc : G.contractionArc M (M i) l := G.contractionArc_apply_iff.mpr hil
  by_cases hmem : M i ∈ l :: ls
  · obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
    have hnd_split : (pre ++ M i :: suf).Nodup := hsplit ▸ hnd
    have hpre_nd : pre.Nodup := (List.nodup_append.mp hnd_split).1
    have hsuf_nd : (M i :: suf).Nodup := (List.nodup_append.mp hnd_split).2.1
    have hnotmem_pre : M i ∉ pre :=
      fun hp => (List.nodup_append.mp hnd_split).2.2 (M i) hp (M i) List.mem_cons_self rfl
    have hc_nd : (M i :: pre).Nodup := List.nodup_cons.mpr ⟨hnotmem_pre, hpre_nd⟩
    have hfull_walk : G.IsContractionWalk M (M i) ((pre ++ [M i]) ++ suf) := by
      have : l :: ls = (pre ++ [M i]) ++ suf := by simpa using hsplit
      rw [← this]
      exact ⟨harc, hw⟩
    have hpair := (isContractionWalk_append_iff (M i) (pre ++ [M i]) suf).mp hfull_walk
    rw [walkEnd_concat] at hpair
    have hc_simple : G.IsSimpleContractionCycle M (M i :: pre) :=
      ⟨⟨M i, pre, rfl, hpair.1⟩, hc_nd⟩
    have hcyc_le : cycleWeight A M (M i :: pre) ≤ 0 := hno_pos (M i :: pre) hc_simple
    have hsuf_le : walkWeight A M (M i) suf ≤ G.minSubsidy A M (M i) :=
      G.walkWeight_le_minSubsidy A M ⟨hpair.2, hsuf_nd⟩
    have htot : (A i l - A i (M i)) + G.minSubsidy A M l =
        cycleWeight A M (M i :: pre) + walkWeight A M (M i) suf := by
      rw [← hwt, ← contractionWeight_apply A M i l, ← walkWeight_cons]
      have : l :: ls = (pre ++ [M i]) ++ suf := by simpa using hsplit
      rw [this, walkWeight_append, walkEnd_concat, cycleWeight_cons]
    linarith
  · have hpath : G.IsSimpleContractionPath M (M i) (l :: ls) :=
      ⟨⟨harc, hw⟩, List.nodup_cons.mpr ⟨hmem, hnd⟩⟩
    have hle := G.walkWeight_le_minSubsidy A M hpath
    rw [walkWeight_cons, contractionWeight_apply, hwt] at hle
    linarith

/-- For an optimal matching `M ∈ G.perfectMatchings` attaining `G.maxMatchingScore hM A`,
`minSubsidy G A M` is a supporting subsidy (`G.IsSupportingSubsidy A M (minSubsidy G A M)`). -/
theorem isSupportingSubsidy_minSubsidy
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A) :
    G.IsSupportingSubsidy A M (G.minSubsidy A M) :=
  isSupportingSubsidy_minSubsidy_of_no_pos_simpleCycle A M
    ((G.matchingScore_eq_maxMatchingScore_iff_no_pos_simpleCycle hM A hM_mem).mp hopt)

/-- Summing supporting inequalities along any contraction walk shows `walkWeight + q(end) ≤ q(start)`. -/
lemma walkWeight_add_end_le_of_isSupportingSubsidy
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    {q : Title → ℝ} (hq : G.IsSupportingSubsidy A M q)
    {l : Title} {ls : List Title} (hw : G.IsContractionWalk M l ls) :
    walkWeight A M l ls + q (walkEnd l ls) ≤ q l := by
  induction ls generalizing l with
  | nil => simp
  | cons l₂ ls ih =>
      rcases hw with ⟨harc, hw'⟩
      have hedge : (M.symm l, l₂) ∈ G.edges := harc
      have hstep := hq.2 (M.symm l) l₂ hedge
      simp only [Equiv.apply_symm_apply] at hstep
      have hih := ih hw'
      simp only [walkWeight_cons, walkEnd_cons, contractionWeight]
      linarith

lemma walkWeight_le_of_isSupportingSubsidy
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    {q : Title → ℝ} (hq : G.IsSupportingSubsidy A M q)
    {l : Title} {ls : List Title} (hw : G.IsContractionWalk M l ls) :
    walkWeight A M l ls ≤ q l := by
  have h1 := walkWeight_add_end_le_of_isSupportingSubsidy hq hw
  have h2 := hq.1 (walkEnd l ls)
  linarith

/-- Minimality of `minSubsidy`: every supporting subsidy `q` for `M` dominates `minSubsidy G A M`
pointwise (`∀ l, minSubsidy G A M l ≤ q l`). -/
theorem minSubsidy_le_of_isSupportingSubsidy
    [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    {q : Title → ℝ} (hq : G.IsSupportingSubsidy A M q) (l : Title) :
    G.minSubsidy A M l ≤ q l := by
  refine Finset.sup'_le (G.simplePathsFrom_nonempty M l) (walkWeight A M l) fun ls hls => ?_
  exact walkWeight_le_of_isSupportingSubsidy hq (G.mem_simplePathsFrom_iff.mp hls).1

/-- For an optimal matching `M`, `minSubsidy G A M l` also equals the maximum weight over all
directed walks of length at most `n` (for any `n ≥ Fintype.card Title`, in particular
`n = Fintype.card Title`). -/
theorem minSubsidy_eq_sup_walksUpTo
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A)
    {n : ℕ} (hn : Fintype.card Title ≤ n) (l : Title) :
    G.minSubsidy A M l =
      (G.walksUpTo M n l).sup' (G.walksUpTo_nonempty M n l) (walkWeight A M l) := by
  have hsupp := G.isSupportingSubsidy_minSubsidy hM A hM_mem hopt
  apply le_antisymm
  · refine Finset.sup'_le (G.simplePathsFrom_nonempty M l) (walkWeight A M l) fun ls hls => ?_
    obtain ⟨hw, hnd⟩ := G.mem_simplePathsFrom_iff.mp hls
    have hcard : (l :: ls).length ≤ Fintype.card Title := hnd.length_le_card
    simp only [List.length_cons] at hcard
    have hmem : ls ∈ G.walksUpTo M n l :=
      G.mem_walksUpTo_iff.mpr ⟨hw, (Nat.le_of_succ_le hcard).trans hn⟩
    exact Finset.le_sup' (walkWeight A M l) hmem
  · refine Finset.sup'_le (G.walksUpTo_nonempty M n l) (walkWeight A M l) fun ls hls => ?_
    exact walkWeight_le_of_isSupportingSubsidy hsupp (G.mem_walksUpTo_iff.mp hls).1

/-- When `[Nonempty Title]` and `M` attains `G.maxMatchingScore hM A`, the smallest coordinate
of `minSubsidy G A M` is `0` (`∃ l₀ : Title, minSubsidy G A M l₀ = 0`). -/
theorem exists_minSubsidy_eq_zero [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A) :
    ∃ l₀ : Title, G.minSubsidy A M l₀ = 0 := by
  let p := G.minSubsidy A M
  have hp_supp : G.IsSupportingSubsidy A M p := G.isSupportingSubsidy_minSubsidy hM A hM_mem hopt
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hmin : ∀ l : Title, p l₀ ≤ p l := fun l => by
    rw [← hl₀]
    exact Finset.inf'_le p (Finset.mem_univ l)
  let q : Title → ℝ := fun l => p l - p l₀
  have hq_supp : G.IsSupportingSubsidy A M q := by
    refine ⟨fun l => sub_nonneg.mpr (hmin l), fun i l hil => ?_⟩
    have hstep := hp_supp.2 i l hil
    dsimp [q]
    linarith
  have hle : p l₀ ≤ q l₀ := G.minSubsidy_le_of_isSupportingSubsidy hq_supp l₀
  have hnonneg : 0 ≤ p l₀ := hp_supp.1 l₀
  refine ⟨l₀, ?_⟩
  dsimp [q] at hle
  linarith

/-- Supporting slack is nonnegative on every open edge `(i, l) ∈ G.edges`. -/
theorem supportSlack_nonneg {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} {p : Title → ℝ}
    (hp : G.IsSupportingSubsidy A M p) {i : Buyer} {l : Title} (hil : (i, l) ∈ G.edges) :
    0 ≤ supportSlack A M p i l := by
  have h := hp.2 i l hil
  unfold supportSlack
  linarith

/-- Supporting slack bound (Lemma 3.3.3 & Proposition 3.3.4): if `G.IsSupportingSubsidy A M p`
and `M` attains `G.maxMatchingScore hM A`, then for every matching `M' ∈ G.matchingsThrough i l`,
`supportSlack A M p i l ≤ G.maxMatchingScore hM A - matchingScore A M'`. -/
theorem supportSlack_le_loss [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM : G.perfectMatchings.Nonempty) {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {p : Title → ℝ}
    (hp : G.IsSupportingSubsidy A M p)
    (hopt : matchingScore A M = G.maxMatchingScore hM A)
    {i : Buyer} {l : Title} {M' : Buyer ≃ Title}
    (hM' : M' ∈ G.matchingsThrough i l) :
    supportSlack A M p i l ≤ G.maxMatchingScore hM A - matchingScore A M' := by
  obtain ⟨hM'_pm, hM'_eq⟩ := G.mem_matchingsThrough.mp hM'
  have hM'_edges : G.IsPerfectMatching M' := G.mem_perfectMatchings.mp hM'_pm
  have hnonneg : ∀ u ∈ (Finset.univ : Finset Buyer), 0 ≤ supportSlack A M p u (M' u) :=
    fun u _ => G.supportSlack_nonneg hp (hM'_edges u)
  have hle : supportSlack A M p i (M' i) ≤ ∑ u : Buyer, supportSlack A M p u (M' u) :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i)
  rw [hM'_eq, sum_supportSlack_matching A M M' p, hopt] at hle
  exact hle

end LongestPathSubsidies

/-! ### Shortfall Identities, Total Subsidy Bounds, and Rematch Loss -/

section ShortfallBounds

variable {Buyer Title : Type*}

/-- Maximum score `max_{l ∈ N(i)} A_{i, l}` in buyer `i`'s open neighborhood `N(i)`
(returns `0` if `N(i)` is empty). -/
noncomputable def rowMax [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (i : Buyer) : ℝ :=
  if hne : (G.neighbors i).Nonempty then
    (G.neighbors i).sup' hne (fun l => A i l)
  else
    0

lemma le_rowMax [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    {i : Buyer} {l : Title} (hl : (i, l) ∈ G.edges) :
    A i l ≤ G.rowMax A i := by
  have hmem : l ∈ G.neighbors i := G.mem_neighbors.mpr hl
  have hne : (G.neighbors i).Nonempty := ⟨l, hmem⟩
  simp only [rowMax, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun l' => A i l') hmem

lemma rowShortfall_eq_rowMax_sub_of_nonempty [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) {i : Buyer}
    (hne : (G.neighbors i).Nonempty) :
    G.rowShortfall A M i = G.rowMax A i - A i (M i) := by
  simp only [rowShortfall, rowMax, hne, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun l hl => ?_
    have hle : A i l ≤ (G.neighbors i).sup' hne (fun l' => A i l') :=
      Finset.le_sup' (fun l' => A i l') hl
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le hne _ fun l hl => ?_
    have hle : A i l - A i (M i) ≤ (G.neighbors i).sup' hne (fun l' => A i l' - A i (M i)) :=
      Finset.le_sup' (fun l' => A i l' - A i (M i)) hl
    linarith

lemma rowShortfall_eq_rowMax_sub [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) (i : Buyer) :
    G.rowShortfall A M i = G.rowMax A i - A i (M i) := by
  have hi : (i, M i) ∈ G.edges := (G.mem_perfectMatchings.mp hM) i
  exact G.rowShortfall_eq_rowMax_sub_of_nonempty A M ⟨M i, G.mem_neighbors.mpr hi⟩

/-- Sum of shortfalls identity (Section A.1, line 1124):
`∑ i, e_i(M₀) = (∑ i, rowMax G A i) - matchingScore A M₀`. -/
theorem sum_rowShortfall_eq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) :
    ∑ i : Buyer, G.rowShortfall A M₀ i = (∑ i : Buyer, G.rowMax A i) - matchingScore A M₀ := by
  have hpt : ∀ i : Buyer, G.rowShortfall A M₀ i = G.rowMax A i - A i (M₀ i) :=
    G.rowShortfall_eq_rowMax_sub A hM₀
  simp [hpt, Finset.sum_sub_distrib, matchingScore]

/-- Score improvement from `M₀` to any perfect matching `M` is bounded by the sum of shortfalls
of `M₀`. -/
theorem matchingScore_sub_le_sum_rowShortfall [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings) :
    matchingScore A M - matchingScore A M₀ ≤ ∑ i : Buyer, G.rowShortfall A M₀ i := by
  rw [G.sum_rowShortfall_eq A hM₀]
  have hM_pm := G.mem_perfectMatchings.mp hM
  have hle : matchingScore A M ≤ ∑ i : Buyer, G.rowMax A i :=
    Finset.sum_le_sum fun i _ => G.le_rowMax A (hM_pm i)
  linarith

/-- Whenever `matchingScore A M₀ ≤ matchingScore A M`, the sum of shortfalls under `M` is at most
the sum of shortfalls under `M₀`. -/
theorem sum_rowShortfall_le_of_matchingScore_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hle : matchingScore A M₀ ≤ matchingScore A M) :
    ∑ i : Buyer, G.rowShortfall A M i ≤ ∑ i : Buyer, G.rowShortfall A M₀ i := by
  rw [G.sum_rowShortfall_eq A hM, G.sum_rowShortfall_eq A hM₀]
  linarith

/-- For an optimal matching `M` and any entrance matching `M₀ ∈ G.perfectMatchings`,
`∑ i, G.rowShortfall A M i ≤ ∑ i, G.rowShortfall A M₀ i`. -/
theorem sum_rowShortfall_le_of_maxMatchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) :
    ∑ i : Buyer, G.rowShortfall A M i ≤ ∑ i : Buyer, G.rowShortfall A M₀ i := by
  refine G.sum_rowShortfall_le_of_matchingScore_le A hM₀ hM ?_
  rw [hopt]
  exact G.matchingScore_le_maxMatchingScore hM_ne A hM₀

lemma rowShortfall_le_sum_entrance_rowShortfall [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) (i : Buyer) :
    G.rowShortfall A M i ≤ ∑ u : Buyer, G.rowShortfall A M₀ u := by
  have hM_pm := G.mem_perfectMatchings.mp hM
  have hsingle : G.rowShortfall A M i ≤ ∑ u : Buyer, G.rowShortfall A M u :=
    Finset.single_le_sum (fun u _ => G.rowShortfall_nonneg_of_mem A (hM_pm u)) (Finset.mem_univ i)
  exact hsingle.trans (G.sum_rowShortfall_le_of_maxMatchingScore hM_ne A hM₀ hM hopt)

private lemma simplePath_walkWeight_le_sum_visited_rowShortfall
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {l : Title} {ls : List Title} (hp : G.IsSimpleContractionPath M l ls) :
    walkWeight A M l ls ≤
      ∑ u ∈ (l :: ls).toFinset.image M.symm, G.rowShortfall A M u := by
  have hM_pm := G.mem_perfectMatchings.mp hM
  induction ls generalizing l with
  | nil =>
      simp only [walkWeight_nil]
      exact Finset.sum_nonneg fun u _ => G.rowShortfall_nonneg_of_mem A (hM_pm u)
  | cons l₂ ls ih =>
      rcases hp with ⟨⟨harc, hw⟩, hnd⟩
      obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
      have hih := ih ⟨hw, hnd'⟩
      have hstep : contractionWeight A M l l₂ ≤ G.rowShortfall A M (M.symm l) := by
        have hedge : (M.symm l, l₂) ∈ G.edges := harc
        have hsub := G.sub_le_rowShortfall A M hedge
        simpa [contractionWeight] using hsub
      have hnotmem_img : M.symm l ∉ (l₂ :: ls).toFinset.image M.symm := by
        simp only [Finset.mem_image, List.mem_toFinset, EmbeddingLike.apply_eq_iff_eq]
        rintro ⟨x, hx, rfl⟩
        exact hnotmem hx
      have himg : (l :: l₂ :: ls).toFinset.image M.symm =
          insert (M.symm l) ((l₂ :: ls).toFinset.image M.symm) := by
        simp [Finset.image_insert]
      rw [himg, Finset.sum_insert hnotmem_img, walkWeight_cons]
      linarith

/-- Along any simple directed path starting at `l`, each buyer is visited at most once and
contributes at most her shortfall, so `minSubsidy G A M l ≤ ∑ i, G.rowShortfall A M i`. -/
theorem minSubsidy_le_sum_rowShortfall [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) (l : Title) :
    G.minSubsidy A M l ≤ ∑ i : Buyer, G.rowShortfall A M i := by
  have hM_pm := G.mem_perfectMatchings.mp hM
  refine Finset.sup'_le (G.simplePathsFrom_nonempty M l) (walkWeight A M l) fun ls hls => ?_
  have hp := G.mem_simplePathsFrom_iff.mp hls
  have h1 := simplePath_walkWeight_le_sum_visited_rowShortfall A hM hp
  have h2 : ∑ u ∈ (l :: ls).toFinset.image M.symm, G.rowShortfall A M u ≤
      ∑ u : Buyer, G.rowShortfall A M u :=
    Finset.sum_le_univ_sum_of_nonneg fun u => G.rowShortfall_nonneg_of_mem A (hM_pm u)
  exact h1.trans h2

/-- Under an optimal matching `M` and any entrance matching `M₀ ∈ G.perfectMatchings`,
every title's minimum supporting subsidy is at most `∑ i, G.rowShortfall A M₀ i`. -/
theorem minSubsidy_le_sum_entrance_rowShortfall [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) (l : Title) :
    G.minSubsidy A M l ≤ ∑ i : Buyer, G.rowShortfall A M₀ i :=
  (G.minSubsidy_le_sum_rowShortfall A hM l).trans
    (G.sum_rowShortfall_le_of_maxMatchingScore hM_ne A hM₀ hM hopt)

/-- If an entrance matching `M₀` has `∀ i, G.rowShortfall A M₀ i ≤ t`, then for an optimal
matching `M`, `∀ l, minSubsidy G A M l ≤ (Fintype.card Buyer : ℝ) * t`. -/
theorem minSubsidy_le_card_mul [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {t : ℝ} (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t) (l : Title) :
    G.minSubsidy A M l ≤ (Fintype.card Buyer : ℝ) * t := by
  have h1 := G.minSubsidy_le_sum_entrance_rowShortfall hM_ne A hM₀ hM hopt l
  have h2 : ∑ i : Buyer, G.rowShortfall A M₀ i ≤ ∑ _i : Buyer, t :=
    Finset.sum_le_sum fun i _ => ht i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  exact h1.trans h2

/-- If an entrance matching `M₀` has `∀ i, G.rowShortfall A M₀ i ≤ t`, then for an optimal
matching `M`, `∑ l, minSubsidy G A M l ≤ (Fintype.card Buyer : ℝ) ^ 2 * t`. -/
theorem sum_minSubsidy_le_sq_mul [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {t : ℝ} (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t) :
    ∑ l : Title, G.minSubsidy A M l ≤ (Fintype.card Buyer : ℝ) ^ 2 * t := by
  have hcard : Fintype.card Title = Fintype.card Buyer := (Fintype.card_congr M).symm
  have hle : ∑ l : Title, G.minSubsidy A M l ≤
      ∑ _l : Title, ((Fintype.card Buyer : ℝ) * t) :=
    Finset.sum_le_sum fun l _ => G.minSubsidy_le_card_mul hM_ne A hM₀ hM hopt ht l
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hle
  linarith [show (Fintype.card Buyer : ℝ) * ((Fintype.card Buyer : ℝ) * t) =
      (Fintype.card Buyer : ℝ) ^ 2 * t by ring]

lemma sq_mul_le_cube_mul {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (k : ℝ) ^ 2 * t ≤ (k : ℝ) ^ 3 * t := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  exact mul_le_mul_of_nonneg_right hpow ht

/-- For `1 ≤ Fintype.card Buyer` and `0 ≤ t`,
`∑ l, minSubsidy G A M l ≤ (Fintype.card Buyer : ℝ) ^ 3 * t`. -/
theorem sum_minSubsidy_le_cube_mul [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    (hk : 1 ≤ Fintype.card Buyer) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t) :
    ∑ l : Title, G.minSubsidy A M l ≤ (Fintype.card Buyer : ℝ) ^ 3 * t :=
  (G.sum_minSubsidy_le_sq_mul hM_ne A hM₀ hM hopt ht).trans (sq_mul_le_cube_mul hk ht0)

/-- Rematch loss bound (Sections A.2 & B.4, lines 1183 & 1691): when replacing `M₀` by any
perfect matching `M` with `matchingScore A M₀ ≤ matchingScore A M` (in particular an optimal
matching `M`), each buyer loses at most `∑ u, G.rowShortfall A M₀ u` against her former title. -/
theorem rematch_loss_le_sum_rowShortfall_of_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hscore : matchingScore A M₀ ≤ matchingScore A M) (i : Buyer) :
    A i (M₀ i) - A i (M i) ≤ ∑ u : Buyer, G.rowShortfall A M₀ u := by
  have hM₀_pm := G.mem_perfectMatchings.mp hM₀
  have hM_pm := G.mem_perfectMatchings.mp hM
  have htot : 0 ≤ ∑ u : Buyer, (A u (M u) - A u (M₀ u)) := by
    simp only [Finset.sum_sub_distrib]
    change 0 ≤ matchingScore A M - matchingScore A M₀
    linarith
  rw [← Finset.add_sum_erase Finset.univ (fun u => A u (M u) - A u (M₀ u)) (Finset.mem_univ i)]
    at htot
  have herase : ∑ u ∈ Finset.univ.erase i, (A u (M u) - A u (M₀ u)) ≤
      ∑ u ∈ Finset.univ.erase i, G.rowShortfall A M₀ u :=
    Finset.sum_le_sum fun u _ => G.sub_le_rowShortfall A M₀ (hM_pm u)
  have hsub_univ : ∑ u ∈ Finset.univ.erase i, G.rowShortfall A M₀ u ≤
      ∑ u : Buyer, G.rowShortfall A M₀ u :=
    Finset.sum_le_univ_sum_of_nonneg fun u => G.rowShortfall_nonneg_of_mem A (hM₀_pm u)
  linarith

/-- Rematch loss bound for an optimal matching `M` attaining `G.maxMatchingScore hM_ne A`. -/
theorem rematch_loss_le_sum_rowShortfall [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (hM_ne : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) (i : Buyer) :
    A i (M₀ i) - A i (M i) ≤ ∑ u : Buyer, G.rowShortfall A M₀ u := by
  refine G.rematch_loss_le_sum_rowShortfall_of_le A hM₀ hM ?_ i
  rw [hopt]
  exact G.matchingScore_le_maxMatchingScore hM_ne A hM₀

end ShortfallBounds

/-! ### Raised-Table Payment Boost and Common-Reader Exact Allocation -/

section RaisedTableAndCommonReader

variable {Buyer Title : Type*}

/-- Raised score table (Section 3.1, lines 292–297; Section A.1, lines 1128–1129):
raises every designated edge `(i, l) ∈ D` by `h / k` where `k = Fintype.card Buyer`. -/
noncomputable def raisedTable [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (A : Buyer → Title → ℝ) (D : Finset (Buyer × Title)) (h : ℝ)
    (i : Buyer) (l : Title) : ℝ :=
  A i l + if (i, l) ∈ D then h / (Fintype.card Buyer : ℝ) else 0

/-- Any optimal matching `M` of `A` uses no designated edge `(i, l) ∈ D` when `0 < h` and
every edge in `D` has forcing loss at least `h`. -/
theorem optimal_notMem_designated [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {D : Finset (Buyer × Title)} {h : ℝ} (hh : 0 < h)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l)
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) (i : Buyer) :
    (i, M i) ∉ D := by
  intro hiD
  have hmem : M ∈ G.matchingsThrough i (M i) := G.mem_matchingsThrough.mpr ⟨hM, rfl⟩
  have hle := hloss i (M i) hiD M hmem
  linarith

/-- On an optimal matching `M` of `A`, raising designated edges of forcing loss `≥ h > 0`
leaves `M`'s matching score unchanged. -/
lemma matchingScore_raisedTable_of_optimal [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {D : Finset (Buyer × Title)} {h : ℝ} (hh : 0 < h)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l)
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) :
    matchingScore (raisedTable A D h) M = matchingScore A M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnot := G.optimal_notMem_designated hM_ne A hh hloss hM hopt i
  simp [raisedTable, hnot]

/-- Raising edges of forcing loss `≥ h > 0` by `h / k` (`1 ≤ k`) does not change the maximum
matching score `W`, and any optimal matching `M` of `A` remains optimal in `raisedTable A D h`. -/
theorem maxMatchingScore_raisedTable_eq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {D : Finset (Buyer × Title)} {h : ℝ} (hh : 0 < h)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l) :
    G.maxMatchingScore hM_ne (raisedTable A D h) = G.maxMatchingScore hM_ne A := by
  have hk_pos : (0 : ℝ) < (Fintype.card Buyer : ℝ) := by exact_mod_cast Fintype.card_pos (α := Buyer)
  have hdiv_nonneg : 0 ≤ h / (Fintype.card Buyer : ℝ) := div_nonneg hh.le hk_pos.le
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A
  apply le_antisymm
  · refine Finset.sup'_le hM_ne (matchingScore (raisedTable A D h)) fun M' hM' => ?_
    by_cases hex : ∃ i₀ : Buyer, (i₀, M' i₀) ∈ D
    · obtain ⟨i₀, hi₀⟩ := hex
      have hthrough : M' ∈ G.matchingsThrough i₀ (M' i₀) :=
        G.mem_matchingsThrough.mpr ⟨hM', rfl⟩
      have hbase_le : matchingScore A M' ≤ G.maxMatchingScore hM_ne A - h :=
        hloss i₀ (M' i₀) hi₀ M' hthrough
      have hdecomp : matchingScore (raisedTable A D h) M' =
          matchingScore A M' +
            ∑ i : Buyer, (if (i, M' i) ∈ D then h / (Fintype.card Buyer : ℝ) else 0) := by
        simp [matchingScore, raisedTable, Finset.sum_add_distrib]
      have hboost_le :
          (∑ i : Buyer, (if (i, M' i) ∈ D then h / (Fintype.card Buyer : ℝ) else 0)) ≤ h := by
        have h1 : (∑ i : Buyer, (if (i, M' i) ∈ D then h / (Fintype.card Buyer : ℝ) else 0)) ≤
            ∑ _i : Buyer, (h / (Fintype.card Buyer : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · exact hdiv_nonneg
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
        rwa [mul_div_cancel₀ h hk_pos.ne'] at h1
      linarith
    · push Not at hex
      have heq : matchingScore (raisedTable A D h) M' = matchingScore A M' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [raisedTable, hex i]
      rw [heq]
      exact G.matchingScore_le_maxMatchingScore hM_ne A hM'
  · have hM_le := G.matchingScore_le_maxMatchingScore hM_ne (raisedTable A D h) hM
    rwa [G.matchingScore_raisedTable_of_optimal hM_ne A hh hloss hM hopt, hopt] at hM_le

/-- Any optimal matching `M` of `A` still attains `G.maxMatchingScore hM_ne (raisedTable A D h)`. -/
theorem matchingScore_raisedTable_eq_maxMatchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {D : Finset (Buyer × Title)} {h : ℝ} (hh : 0 < h)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l)
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A) :
    matchingScore (raisedTable A D h) M = G.maxMatchingScore hM_ne (raisedTable A D h) := by
  rw [G.matchingScore_raisedTable_of_optimal hM_ne A hh hloss hM hopt,
    G.maxMatchingScore_raisedTable_eq hM_ne A hh hloss, hopt]

/-- Raising designated edges by `h / k` (`h > 0`) increases each row shortfall of `M₀` by at
most `h / k`. -/
lemma rowShortfall_raisedTable_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (D : Finset (Buyer × Title)) {h : ℝ} (hh : 0 ≤ h)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (i : Buyer) :
    G.rowShortfall (raisedTable A D h) M₀ i ≤
      G.rowShortfall A M₀ i + h / (Fintype.card Buyer : ℝ) := by
  have hdiv_nonneg : 0 ≤ h / (Fintype.card Buyer : ℝ) :=
    div_nonneg hh (Nat.cast_nonneg (Fintype.card Buyer))
  have hi_edge : (i, M₀ i) ∈ G.edges := (G.mem_perfectMatchings.mp hM₀) i
  have hne : (G.neighbors i).Nonempty := ⟨M₀ i, G.mem_neighbors.mpr hi_edge⟩
  simp only [rowShortfall, hne, ↓reduceDIte]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hl_edge : (i, l) ∈ G.edges := G.mem_neighbors.mp hl
  have hbase : A i l - A i (M₀ i) ≤ G.rowShortfall A M₀ i := G.sub_le_rowShortfall A M₀ hl_edge
  simp only [rowShortfall, hne, ↓reduceDIte] at hbase
  have h_up : raisedTable A D h i l ≤ A i l + h / (Fintype.card Buyer : ℝ) := by
    dsimp [raisedTable]
    split_ifs <;> linarith
  have h_dn : A i (M₀ i) ≤ raisedTable A D h i (M₀ i) := by
    dsimp [raisedTable]
    split_ifs <;> linarith
  linarith

/-- Any subsidy `p` supporting `M` in `raisedTable A D h` (`0 ≤ h`) where `M` uses no edge of `D`
also supports `M` in the unraised table `A`. -/
lemma isSupportingSubsidy_of_raisedTable [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (D : Finset (Buyer × Title)) {h : ℝ} (hh : 0 ≤ h)
    {M : Buyer ≃ Title} (hnotD : ∀ i : Buyer, (i, M i) ∉ D)
    {p : Title → ℝ} (hp_raised : G.IsSupportingSubsidy (raisedTable A D h) M p) :
    G.IsSupportingSubsidy A M p := by
  have hdiv_nonneg : 0 ≤ h / (Fintype.card Buyer : ℝ) :=
    div_nonneg hh (Nat.cast_nonneg (Fintype.card Buyer))
  refine ⟨hp_raised.1, fun i l hil => ?_⟩
  have hstep := hp_raised.2 i l hil
  have hMi : raisedTable A D h i (M i) = A i (M i) := by simp [raisedTable, hnotD i]
  rw [hMi] at hstep
  have hil_ge : A i l ≤ raisedTable A D h i l := by
    dsimp [raisedTable]
    split_ifs <;> linarith
  linarith

/-- Any subsidy `p` supporting `M` in `raisedTable A D h` where `M` uses no edge of `D`
leaves supporting slack at least `h / k` on every designated edge `(i, l) ∈ D` (`D ⊆ G.edges`). -/
lemma supportSlack_ge_of_raisedTable [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges) (h : ℝ)
    {M : Buyer ≃ Title} (hnotD : ∀ i : Buyer, (i, M i) ∉ D)
    {p : Title → ℝ} (hp_raised : G.IsSupportingSubsidy (raisedTable A D h) M p)
    {i : Buyer} {l : Title} (hilD : (i, l) ∈ D) :
    h / (Fintype.card Buyer : ℝ) ≤ supportSlack A M p i l := by
  have hil : (i, l) ∈ G.edges := hD hilD
  have hstep := hp_raised.2 i l hil
  have hMi : raisedTable A D h i (M i) = A i (M i) := by simp [raisedTable, hnotD i]
  have hil_eq : raisedTable A D h i l = A i l + h / (Fintype.card Buyer : ℝ) := by
    simp [raisedTable, hilD]
  rw [hMi, hil_eq] at hstep
  unfold supportSlack
  linarith

/-- Minimum subsidies `G.minSubsidy (raisedTable A D h) M` of the raised table support `M`
in the original unraised table `A`. -/
theorem isSupportingSubsidy_raisedTable_minSubsidy [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {h : ℝ} (hh : 0 < h) {D : Finset (Buyer × Title)}
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l) :
    G.IsSupportingSubsidy A M (G.minSubsidy (raisedTable A D h) M) := by
  have hnotD := G.optimal_notMem_designated hM_ne A hh hloss hM hopt
  have hopt_raised := G.matchingScore_raisedTable_eq_maxMatchingScore hM_ne A hh hloss hM hopt
  have hp_raised := G.isSupportingSubsidy_minSubsidy hM_ne (raisedTable A D h) hM hopt_raised
  exact G.isSupportingSubsidy_of_raisedTable A D hh.le hnotD hp_raised

/-- Minimum subsidies `G.minSubsidy (raisedTable A D h) M` of the raised table leave supporting
slack at least `h / k` on every designated edge `(i, l) ∈ D` in the original table `A`. -/
theorem supportSlack_raisedTable_minSubsidy [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {h : ℝ} (hh : 0 < h) {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l)
    {i : Buyer} {l : Title} (hilD : (i, l) ∈ D) :
    h / (Fintype.card Buyer : ℝ) ≤
      supportSlack A M (G.minSubsidy (raisedTable A D h) M) i l := by
  have hnotD := G.optimal_notMem_designated hM_ne A hh hloss hM hopt
  have hopt_raised := G.matchingScore_raisedTable_eq_maxMatchingScore hM_ne A hh hloss hM hopt
  have hp_raised := G.isSupportingSubsidy_minSubsidy hM_ne (raisedTable A D h) hM hopt_raised
  exact G.supportSlack_ge_of_raisedTable A hD h hnotD hp_raised hilD

/-- Total raised-table minimum subsidy is at most `k^2 * (t + h / k)`. -/
theorem sum_raisedTable_minSubsidy_le_sq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {t h : ℝ} (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t)
    (hh : 0 < h) {D : Finset (Buyer × Title)}
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l) :
    ∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤
      (Fintype.card Buyer : ℝ) ^ 2 * (t + h / (Fintype.card Buyer : ℝ)) := by
  have hopt_raised := G.matchingScore_raisedTable_eq_maxMatchingScore hM_ne A hh hloss hM hopt
  have ht_raised : ∀ i : Buyer,
      G.rowShortfall (raisedTable A D h) M₀ i ≤ t + h / (Fintype.card Buyer : ℝ) := by
    intro i
    have h1 := G.rowShortfall_raisedTable_le A D hh.le hM₀ i
    have h2 := ht i
    linarith
  exact G.sum_minSubsidy_le_sq_mul hM_ne (raisedTable A D h) hM₀ hM hopt_raised ht_raised

/-- Total raised-table minimum subsidy is at most `k^3 * (t + h / k)`. -/
theorem sum_raisedTable_minSubsidy_le_cube [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {t h : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t)
    (hh : 0 < h) {D : Finset (Buyer × Title)}
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l) :
    ∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤
      (Fintype.card Buyer : ℝ) ^ 3 * (t + h / (Fintype.card Buyer : ℝ)) := by
  have hk1 : 1 ≤ Fintype.card Buyer := Nat.succ_le_of_lt (Fintype.card_pos (α := Buyer))
  have hdiv_nonneg : 0 ≤ h / (Fintype.card Buyer : ℝ) :=
    div_nonneg hh.le (Nat.cast_nonneg (Fintype.card Buyer))
  exact (G.sum_raisedTable_minSubsidy_le_sq hM_ne A hM₀ hM hopt ht hh hloss).trans
    (sq_mul_le_cube_mul hk1 (add_nonneg ht0 hdiv_nonneg))

/-- Minimum subsidies `p := G.minSubsidy (raisedTable A D h) M` of the raised table support `M`
in the original table `A`, guarantee slack at least `h / k` on every designated edge `(i, l) ∈ D`,
and have total sum at most `k^2 * (t + h / k)` (and `≤ k^3 * (t + h / k)`). -/
theorem raisedTable_minSubsidy_properties [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {t h : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ t)
    (hh : 0 < h) {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A h i l) :
    (∀ i : Buyer, (i, M i) ∉ D) ∧
    matchingScore (raisedTable A D h) M = G.maxMatchingScore hM_ne (raisedTable A D h) ∧
    G.IsSupportingSubsidy A M (G.minSubsidy (raisedTable A D h) M) ∧
    (∀ i l, (i, l) ∈ D →
      h / (Fintype.card Buyer : ℝ) ≤
        supportSlack A M (G.minSubsidy (raisedTable A D h) M) i l) ∧
    (∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤
      (Fintype.card Buyer : ℝ) ^ 2 * (t + h / (Fintype.card Buyer : ℝ))) ∧
    (∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤
      (Fintype.card Buyer : ℝ) ^ 3 * (t + h / (Fintype.card Buyer : ℝ))) :=
  ⟨G.optimal_notMem_designated hM_ne A hh hloss hM hopt,
   G.matchingScore_raisedTable_eq_maxMatchingScore hM_ne A hh hloss hM hopt,
   G.isSupportingSubsidy_raisedTable_minSubsidy hM_ne A hM hopt hh hloss,
   fun _ _ hilD => G.supportSlack_raisedTable_minSubsidy hM_ne A hM hopt hh hD hloss hilD,
   G.sum_raisedTable_minSubsidy_le_sq hM_ne A hM₀ hM hopt ht hh hloss,
   G.sum_raisedTable_minSubsidy_le_cube hM_ne A hM₀ hM hopt ht0 ht hh hloss⟩

/-- Common-reader grant values `p l + (1 - ∑ l', p l') / k` (Section 3.1, lines 310–315). -/
noncomputable def commonReaderGrant [Fintype Buyer] [Fintype Title]
    (p : Title → ℝ) (l : Title) : ℝ :=
  p l + (1 - ∑ l' : Title, p l') / (Fintype.card Buyer : ℝ)

/-- Common-reader exact allocation lemma (Section 3.1, lines 310–315):
if `G.IsSupportingSubsidy A M p` with total subsidy `P = ∑ l, p l ≤ 1` (`[Nonempty Buyer]`),
then `grant l = p l + (1 - P) / k` is nonnegative, sums to `1`, and makes every matched title
an exact open favorite (`A i l + grant l ≤ A i (M i) + grant (M i)` for `(i, l) ∈ G.edges`). -/
theorem commonReader_exact_allocation [Fintype Buyer] [Fintype Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {p : Title → ℝ}
    (hp : G.IsSupportingSubsidy A M p) (hP : ∑ l : Title, p l ≤ 1) :
    (∀ l : Title, 0 ≤ commonReaderGrant (Buyer := Buyer) p l) ∧
    (∑ l : Title, commonReaderGrant (Buyer := Buyer) p l = 1) ∧
    (∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
      A i l + commonReaderGrant (Buyer := Buyer) p l ≤
        A i (M i) + commonReaderGrant (Buyer := Buyer) p (M i)) := by
  have hk_pos : (0 : ℝ) < (Fintype.card Buyer : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Buyer)
  have hcard : (Fintype.card Title : ℝ) = (Fintype.card Buyer : ℝ) := by
    exact_mod_cast (Fintype.card_congr M).symm
  refine ⟨?_, ?_, ?_⟩
  · intro l
    have hp0 : 0 ≤ p l := hp.1 l
    have hrem : 0 ≤ (1 - ∑ l' : Title, p l') / (Fintype.card Buyer : ℝ) :=
      div_nonneg (sub_nonneg.mpr hP) hk_pos.le
    dsimp [commonReaderGrant]
    linarith
  · simp only [commonReaderGrant, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    rw [mul_div_cancel₀ _ hk_pos.ne']
    ring
  · intro i l hil
    have hstep := hp.2 i l hil
    dsimp [commonReaderGrant]
    linarith

end RaisedTableAndCommonReader

/-! ### Elementary Characterization and Component Fractional Division -/

section ElementaryAndComponentDivision

variable {Buyer Title : Type*}

private lemma contractionReachable_pow_perm [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M M' : Buyer ≃ Title}
    (hM' : M' ∈ G.perfectMatchings) :
    ∀ (n : ℕ) (x : Title),
      G.ContractionReachable M x (((M.symm.trans M' : Equiv.Perm Title) ^ n) x)
  | 0, x => by simpa using ContractionReachable.refl x
  | n + 1, x => by
      let σ : Equiv.Perm Title := M.symm.trans M'
      have hih : G.ContractionReachable M x ((σ ^ n) x) :=
        contractionReachable_pow_perm hM' n x
      have harc : G.contractionArc M ((σ ^ n) x) (σ ((σ ^ n) x)) := by
        rw [contractionArc_iff]
        exact (G.mem_perfectMatchings.mp hM') (M.symm ((σ ^ n) x))
      have hstep : ((σ ^ (n + 1)) x) = σ ((σ ^ n) x) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      change G.ContractionReachable M x ((σ ^ (n + 1)) x)
      rw [hstep]
      exact hih.trans (ContractionReachable.of_arc harc)

/-- Given `M ∈ G.perfectMatchings`, an open edge `(i, l) ∈ G.edges` belongs to at least one
perfect matching `M' ∈ G.perfectMatchings` (`M' i = l`) if and only if in the contraction
digraph on `Title` there is a directed path from `l` to `M i`. -/
theorem exists_perfectMatching_through_iff_contractionReachable
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {i : Buyer} {l : Title} (hil : (i, l) ∈ G.edges) :
    (∃ M' ∈ G.perfectMatchings, M' i = l) ↔ G.ContractionReachable M l (M i) := by
  constructor
  · rintro ⟨M', hM', hM'i⟩
    by_cases hEq : l = M i
    · subst hEq
      exact ContractionReachable.refl _
    · let σ : Equiv.Perm Title := M.symm.trans M'
      have hσ_Mi : σ (M i) = l := by simp [σ, hM'i]
      have hl_supp : l ∈ σ.support := by
        rw [Equiv.Perm.mem_support]
        intro hfix
        apply hEq
        apply σ.injective
        rw [hfix, hσ_Mi]
      have hsc : σ.SameCycle l (M i) := by
        refine Equiv.Perm.SameCycle.symm ?_
        exact ⟨1, by simpa using hσ_Mi⟩
      obtain ⟨n, _, hn⟩ := hsc.exists_pow_eq_of_mem_support hl_supp
      have hreach := contractionReachable_pow_perm (M := M) hM' n l
      simpa [σ, hn] using hreach
  · intro hreach
    obtain ⟨ls, ⟨hw, hnd⟩, hend⟩ := contractionReachable_iff_exists_simplePath.mp hreach
    induction ls using List.reverseRecOn with
    | nil =>
        simp only [walkEnd_nil] at hend
        exact ⟨M, hM, hend.symm⟩
    | append_singleton mid last _ =>
        rw [walkEnd_concat] at hend
        subst hend
        let c : List Title := M i :: l :: mid
        have hnd_concat : ((l :: mid) ++ [M i]).Nodup := by simpa using hnd
        have hMi_notmem : M i ∉ l :: mid := fun hmem =>
          (List.nodup_append.mp hnd_concat).2.2 (M i) hmem (M i) List.mem_cons_self rfl
        have hc_nd : c.Nodup :=
          List.nodup_cons.mpr ⟨hMi_notmem, (List.nodup_append.mp hnd_concat).1⟩
        have hc_walk : G.IsContractionWalk M (M i) ((l :: mid) ++ [M i]) := by
          change G.IsContractionWalk M (M i) (l :: (mid ++ [M i]))
          exact ⟨G.contractionArc_apply_iff.mpr hil, hw⟩
        have hc_simple : G.IsSimpleContractionCycle M c :=
          ⟨⟨M i, l :: mid, rfl, hc_walk⟩, hc_nd⟩
        refine ⟨rotateMatching M c, rotateMatching_mem_perfectMatchings hM hc_simple, ?_⟩
        dsimp [rotateMatching, c]
        exact List.formPerm_apply_head (M i) l mid hc_nd

/-- Equivalently, an open edge `(i, l) ∈ G.edges` belongs to at least one perfect matching
if and only if `M i` and `l` lie in the same strongly connected component of the contraction
digraph. -/
theorem exists_perfectMatching_through_iff_contractionSameSCC
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {i : Buyer} {l : Title} (hil : (i, l) ∈ G.edges) :
    (∃ M' ∈ G.perfectMatchings, M' i = l) ↔ G.ContractionSameSCC M (M i) l := by
  rw [exists_perfectMatching_through_iff_contractionReachable hM hil]
  constructor
  · intro hrl
    exact ⟨ContractionReachable.of_arc (G.contractionArc_apply_iff.mpr hil), hrl⟩
  · exact And.right

private lemma toSimpleGraph_reachable_of_contractionReachable
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (hM : G.IsPerfectMatching M)
    {l₁ l₂ : Title} (hr : G.ContractionReachable M l₁ l₂) :
    G.toSimpleGraph.Reachable (Sum.inr l₁) (Sum.inr l₂) := by
  rcases hr with ⟨ls, hw, rfl⟩
  induction ls generalizing l₁ with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons l' ls ih =>
      rcases hw with ⟨harc, hw'⟩
      have hadj₁ : G.toSimpleGraph.Adj (Sum.inr l₁) (Sum.inl (M.symm l₁)) := by
        simpa [toSimpleGraph] using hM (M.symm l₁)
      have hadj₂ : G.toSimpleGraph.Adj (Sum.inl (M.symm l₁)) (Sum.inr l') := harc
      exact (hadj₁.reachable.trans hadj₂.reachable).trans (ih hw')

/-- Given `M ∈ G.perfectMatchings` and `[Nonempty Buyer]`, `G` is elementary if and only if
the contraction digraph on `Title` is strongly connected
(`∀ l₁ l₂ : Title, G.ContractionReachable M l₁ l₂`). -/
theorem isElementary_iff_contractionStronglyConnected
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) :
    G.IsElementary ↔ ∀ l₁ l₂ : Title, G.ContractionReachable M l₁ l₂ := by
  have hM_pm : G.IsPerfectMatching M := G.mem_perfectMatchings.mp hM
  constructor
  · rintro ⟨hconn, hall_edges⟩ l₁ l₂
    have hedge_scc : ∀ i l, (i, l) ∈ G.edges → G.ContractionSameSCC M (M i) l := by
      intro i l hil
      exact (exists_perfectMatching_through_iff_contractionSameSCC hM hil).mp
        (hall_edges (i, l) hil)
    let vTitle : Buyer ⊕ Title → Title
      | Sum.inl i => M i
      | Sum.inr l => l
    have hadj_scc : ∀ u v : Buyer ⊕ Title,
        G.toSimpleGraph.Adj u v → G.ContractionSameSCC M (vTitle u) (vTitle v) := by
      intro u v hadj
      cases u with
      | inl i =>
          cases v with
          | inl j => exact False.elim hadj
          | inr l => exact hedge_scc i l hadj
      | inr l =>
          cases v with
          | inl i => exact (hedge_scc i l hadj).symm
          | inr l' => exact False.elim hadj
    have hwalk_scc : ∀ (u v : Buyer ⊕ Title),
        G.toSimpleGraph.Walk u v → G.ContractionSameSCC M (vTitle u) (vTitle v) := by
      intro u v p
      induction p with
      | nil => exact ContractionSameSCC.refl _
      | cons ha _ ih => exact (hadj_scc _ _ ha).trans ih
    obtain ⟨p⟩ := hconn.preconnected (Sum.inr l₁) (Sum.inr l₂)
    exact (hwalk_scc (Sum.inr l₁) (Sum.inr l₂) p).1
  · intro hsc
    have : Nonempty (Buyer ⊕ Title) := ⟨Sum.inl (Classical.arbitrary Buyer)⟩
    have hbuyer_to_title : ∀ i : Buyer,
        G.toSimpleGraph.Reachable (Sum.inl i) (Sum.inr (M i)) := fun i =>
      SimpleGraph.Adj.reachable (hM_pm i)
    have hpre : G.toSimpleGraph.Preconnected := by
      intro u v
      cases u with
      | inl i =>
          cases v with
          | inl j =>
              exact (hbuyer_to_title i).trans
                ((toSimpleGraph_reachable_of_contractionReachable hM_pm (hsc (M i) (M j))).trans
                  (hbuyer_to_title j).symm)
          | inr l =>
              exact (hbuyer_to_title i).trans
                (toSimpleGraph_reachable_of_contractionReachable hM_pm (hsc (M i) l))
      | inr l₁ =>
          cases v with
          | inl j =>
              exact (toSimpleGraph_reachable_of_contractionReachable hM_pm (hsc l₁ (M j))).trans
                (hbuyer_to_title j).symm
          | inr l₂ =>
              exact toSimpleGraph_reachable_of_contractionReachable hM_pm (hsc l₁ l₂)
    refine ⟨⟨hpre⟩, ?_⟩
    rintro ⟨i, l⟩ hil
    exact (exists_perfectMatching_through_iff_contractionReachable hM hil).mpr (hsc l (M i))

/-! #### Strongly Connected Components and Topological Ranking -/

/-- Strongly connected component of title `l` in the contraction digraph as a `Finset Title`. -/
def sccFinset [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) : Finset Title :=
  Finset.univ.filter (fun l' => G.ContractionSameSCC M l l')

lemma mem_sccFinset_iff [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {l l' : Title} :
    l' ∈ G.sccFinset M l ↔ G.ContractionSameSCC M l l' := by
  simp [sccFinset]

lemma self_mem_sccFinset [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (l : Title) :
    l ∈ G.sccFinset M l :=
  G.mem_sccFinset_iff.mpr (ContractionSameSCC.refl l)

lemma sccFinset_eq_iff [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {l₁ l₂ : Title} :
    G.sccFinset M l₁ = G.sccFinset M l₂ ↔ G.ContractionSameSCC M l₁ l₂ := by
  constructor
  · intro h
    have hmem : l₂ ∈ G.sccFinset M l₁ := h ▸ G.self_mem_sccFinset M l₂
    exact G.mem_sccFinset_iff.mp hmem
  · intro hscc
    ext x
    simp only [mem_sccFinset_iff]
    exact ⟨hscc.symm.trans, hscc.trans⟩

private def sccReaches [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (C₁ C₂ : Finset Title) : Prop :=
  ∃ l₁ ∈ C₁, ∃ l₂ ∈ C₂, G.ContractionReachable M l₁ l₂

private instance instDecidableSccReaches [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) (C₁ C₂ : Finset Title) :
    Decidable (sccReaches G M C₁ C₂) :=
  inferInstanceAs (Decidable (∃ l₁ ∈ C₁, ∃ l₂ ∈ C₂, G.ContractionReachable M l₁ l₂))

private lemma sccReaches_iff [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} {a b : Title} :
    sccReaches G M (G.sccFinset M a) (G.sccFinset M b) ↔ G.ContractionReachable M a b := by
  constructor
  · rintro ⟨l₁, hl₁, l₂, hl₂, hr⟩
    have ha : G.ContractionSameSCC M a l₁ := G.mem_sccFinset_iff.mp hl₁
    have hb : G.ContractionSameSCC M b l₂ := G.mem_sccFinset_iff.mp hl₂
    exact ha.1.trans (hr.trans hb.2)
  · intro hr
    exact ⟨a, G.self_mem_sccFinset M a, b, G.self_mem_sccFinset M b, hr⟩

private def listIdx {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else listIdx x ys + 1

private lemma listIdx_lt_length {α : Type*} [DecidableEq α] {x : α} :
    ∀ {ys : List α}, x ∈ ys → listIdx x ys < ys.length
  | [], h => by simp at h
  | y :: ys, h => by
      dsimp [listIdx]
      split_ifs with hxy
      · exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact False.elim (hxy rfl)
        · exact Nat.succ_lt_succ (listIdx_lt_length hmem)

private lemma getElem_listIdx {α : Type*} [DecidableEq α] {x : α} :
    ∀ {ys : List α} (hx : x ∈ ys), ys[listIdx x ys]'(listIdx_lt_length hx) = x
  | [], h => by simp at h
  | y :: ys, h => by
      dsimp [listIdx]
      split_ifs with hxy
      · exact hxy.symm
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact False.elim (hxy rfl)
        · exact getElem_listIdx hmem

private lemma listIdx_getElem {α : Type*} [DecidableEq α] :
    ∀ {ys : List α}, ys.Nodup → ∀ (k : ℕ) (hk : k < ys.length), listIdx (ys[k]'hk) ys = k
  | [], _, k, hk => by simp at hk
  | y :: ys, hnd, k, hk => by
      obtain ⟨hy_notmem, hys_nd⟩ := List.nodup_cons.mp hnd
      cases k with
      | zero => simp [listIdx]
      | succ k' =>
          have hk' : k' < ys.length := Nat.lt_of_succ_lt_succ hk
          have hne : ys[k']'hk' ≠ y := fun heq => hy_notmem (heq ▸ List.getElem_mem hk')
          simp only [List.getElem_cons_succ, listIdx, hne, ↓reduceIte]
          exact congrArg (· + 1) (listIdx_getElem hys_nd k' hk')

private lemma exists_reverse_topo_scc_list [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    let allSCCs : Finset (Finset Title) := Finset.univ.image (G.sccFinset M)
    ∃ L : List (Finset Title),
      L.Nodup ∧
      L.toFinset = allSCCs ∧
      ∀ C₁ ∈ L, ∀ C₂ ∈ L, C₁ ≠ C₂ → sccReaches G M C₁ C₂ →
        listIdx C₂ L < listIdx C₁ L := by
  intro allSCCs
  suffices ∀ (n : ℕ) (S : Finset (Finset Title)), S.card = n → S ⊆ allSCCs →
      ∃ L : List (Finset Title),
        L.Nodup ∧
        L.toFinset = S ∧
        ∀ C₁ ∈ L, ∀ C₂ ∈ L, C₁ ≠ C₂ → sccReaches G M C₁ C₂ →
          listIdx C₂ L < listIdx C₁ L by
    exact this allSCCs.card allSCCs rfl (Finset.Subset.refl _)
  intro n
  induction n with
  | zero =>
      intro S hcard _
      rw [Finset.card_eq_zero.mp hcard]
      exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | succ n ih =>
      intro S hcard hsub
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let outDeg : Finset Title → ℕ := fun C => (S.filter (fun C' => sccReaches G M C C')).card
      obtain ⟨C₀, hC₀_S, hC₀_min⟩ := Finset.exists_min_image S outDeg hne
      have hmem_rep : ∀ C ∈ S, ∃ a : Title, G.sccFinset M a = C := by
        intro C hC
        simpa [allSCCs] using hsub hC
      have hC₀_sink : ∀ C ∈ S, sccReaches G M C₀ C → C = C₀ := by
        intro C hC hreach
        by_contra hne_c
        obtain ⟨a₀, ha₀⟩ := hmem_rep C₀ hC₀_S
        obtain ⟨a, ha⟩ := hmem_rep C hC
        have hr₀ : G.ContractionReachable M a₀ a := by
          rw [← ha₀, ← ha] at hreach
          exact sccReaches_iff.mp hreach
        have hsub_filt :
            S.filter (fun C' => sccReaches G M C C') ⊆
              S.filter (fun C' => sccReaches G M C₀ C') := by
          intro C' hC'
          simp only [Finset.mem_filter] at hC' ⊢
          obtain ⟨a', ha'⟩ := hmem_rep C' hC'.1
          have hr' : G.ContractionReachable M a a' := by
            have := hC'.2
            rw [← ha, ← ha'] at this
            exact sccReaches_iff.mp this
          refine ⟨hC'.1, ?_⟩
          rw [← ha₀, ← ha']
          exact sccReaches_iff.mpr (hr₀.trans hr')
        have hC₀_in : C₀ ∈ S.filter (fun C' => sccReaches G M C₀ C') := by
          simp only [Finset.mem_filter]
          refine ⟨hC₀_S, ?_⟩
          rw [← ha₀]
          exact sccReaches_iff.mpr (ContractionReachable.refl a₀)
        have hC₀_not_in : C₀ ∉ S.filter (fun C' => sccReaches G M C C') := by
          simp only [Finset.mem_filter]
          rintro ⟨_, hback⟩
          rw [← ha, ← ha₀] at hback
          have hback' : G.ContractionReachable M a a₀ := sccReaches_iff.mp hback
          have heq_scc : G.sccFinset M a = G.sccFinset M a₀ :=
            sccFinset_eq_iff.mpr ⟨hback', hr₀⟩
          rw [ha, ha₀] at heq_scc
          exact hne_c heq_scc
        have hssub : S.filter (fun C' => sccReaches G M C C') ⊂
            S.filter (fun C' => sccReaches G M C₀ C') :=
          Finset.ssubset_iff_of_subset hsub_filt |>.mpr ⟨C₀, hC₀_in, hC₀_not_in⟩
        have hlt_card : outDeg C < outDeg C₀ := Finset.card_lt_card hssub
        exact not_le_of_gt hlt_card (hC₀_min C hC)
      have hcard_erase : (S.erase C₀).card = n := by
        rw [Finset.card_erase_of_mem hC₀_S, hcard]
        rfl
      obtain ⟨L', hL'_nd, hL'_fin, hL'_ord⟩ :=
        ih (S.erase C₀) hcard_erase ((Finset.erase_subset C₀ S).trans hsub)
      have hC₀_not_L' : C₀ ∉ L' := by
        intro hmem
        have : C₀ ∈ S.erase C₀ := hL'_fin ▸ List.mem_toFinset.mpr hmem
        exact (Finset.notMem_erase C₀ S) this
      refine ⟨C₀ :: L', List.nodup_cons.mpr ⟨hC₀_not_L', hL'_nd⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hL'_fin, Finset.insert_erase hC₀_S]
      · intro C₁ hC₁ C₂ hC₂ hne₁₂ hreach₁₂
        rcases List.mem_cons.mp hC₁ with rfl | hC₁'
        · have hC₂_S : C₂ ∈ S := by
            rcases List.mem_cons.mp hC₂ with rfl | hC₂'
            · exact hC₀_S
            · exact Finset.mem_of_mem_erase (hL'_fin ▸ List.mem_toFinset.mpr hC₂')
          exact False.elim (hne₁₂ (hC₀_sink C₂ hC₂_S hreach₁₂).symm)
        · have hne₁₀ : C₁ ≠ C₀ := fun h => hC₀_not_L' (h ▸ hC₁')
          rcases List.mem_cons.mp hC₂ with rfl | hC₂'
          · simp [listIdx, hne₁₀]
          · have hne₂₀ : C₂ ≠ C₀ := fun h => hC₀_not_L' (h ▸ hC₂')
            simp only [listIdx, hne₁₀, hne₂₀, ↓reduceIte]
            exact Nat.succ_lt_succ (hL'_ord C₁ hC₁' C₂ hC₂' hne₁₂ hreach₁₂)

/-- Topological ranking of the strongly connected components of the contraction digraph:
partitions `Title` into `numComp ≤ k` nonempty strongly connected components via a surjective
map `comp : Title → Fin numComp` and ranks `rank l = (comp l).1 < k` that strictly decrease
along every contraction arc crossing between distinct components. When `[Nonempty Buyer]` and
`¬ G.IsElementary`, there are at least `2` nonempty components (`2 ≤ numComp`). -/
theorem exists_scc_topological_rank [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) :
    ∃ (numComp : ℕ) (comp : Title → Fin numComp) (rank : Title → ℕ),
      Function.Surjective comp ∧
      numComp ≤ Fintype.card Buyer ∧
      (∀ l : Title, rank l = (comp l).1) ∧
      (∀ l : Title, rank l < Fintype.card Buyer) ∧
      (∀ l₁ l₂ : Title, comp l₁ = comp l₂ ↔ G.ContractionSameSCC M l₁ l₂) ∧
      (∀ l₁ l₂ : Title, G.contractionArc M l₁ l₂ → comp l₁ ≠ comp l₂ → rank l₂ < rank l₁) ∧
      (Nonempty Buyer → ¬ G.IsElementary → 2 ≤ numComp) := by
  let allSCCs : Finset (Finset Title) := Finset.univ.image (G.sccFinset M)
  obtain ⟨L, hL_nd, hL_fin, hL_ord⟩ := exists_reverse_topo_scc_list G M
  change L.toFinset = allSCCs at hL_fin
  have hcard_title : Fintype.card Title = Fintype.card Buyer := (Fintype.card_congr M).symm
  have hlen_eq : L.length = allSCCs.card := by
    rw [← hL_fin, List.toFinset_card_of_nodup hL_nd]
  have hnum_le : L.length ≤ Fintype.card Buyer := by
    rw [hlen_eq, ← hcard_title]
    exact Finset.card_image_le.trans (by simp)
  have hmem_L : ∀ l : Title, G.sccFinset M l ∈ L := by
    intro l
    rw [← List.mem_toFinset, hL_fin]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  let comp : Title → Fin L.length := fun l =>
    ⟨listIdx (G.sccFinset M l) L, listIdx_lt_length (hmem_L l)⟩
  let rank : Title → ℕ := fun l => (comp l).1
  refine ⟨L.length, comp, rank, ?_, hnum_le, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    have hk_mem : L[k]'hk ∈ allSCCs := by
      rw [← hL_fin]
      exact List.mem_toFinset.mpr (List.getElem_mem hk)
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hk_mem
    refine ⟨l, Fin.ext ?_⟩
    dsimp [comp]
    rw [hl]
    exact listIdx_getElem hL_nd k hk
  · intro l
    exact (comp l).2.trans_le hnum_le
  · intro l₁ l₂
    constructor
    · intro hEq
      have hidx : listIdx (G.sccFinset M l₁) L = listIdx (G.sccFinset M l₂) L :=
        congrArg Fin.val hEq
      have hget₁ := getElem_listIdx (hmem_L l₁)
      have hget₂ := getElem_listIdx (hmem_L l₂)
      have hscc_eq : G.sccFinset M l₁ = G.sccFinset M l₂ := by
        rw [← hget₁, ← hget₂]
        simp [hidx]
      exact sccFinset_eq_iff.mp hscc_eq
    · intro hscc
      apply Fin.ext
      dsimp [comp]
      rw [sccFinset_eq_iff.mpr hscc]
  · intro l₁ l₂ harc hne_comp
    have hne_scc : G.sccFinset M l₁ ≠ G.sccFinset M l₂ := by
      intro heq
      apply hne_comp
      apply Fin.ext
      dsimp [comp]
      rw [heq]
    have hreach : sccReaches G M (G.sccFinset M l₁) (G.sccFinset M l₂) :=
      sccReaches_iff.mpr (ContractionReachable.of_arc harc)
    exact hL_ord _ (hmem_L l₁) _ (hmem_L l₂) hne_scc hreach
  · intro hne_buyer hnot_elem
    have hnot_sc : ¬ ∀ l₁ l₂ : Title, G.ContractionReachable M l₁ l₂ := fun hsc =>
      hnot_elem ((isElementary_iff_contractionStronglyConnected hM).mpr hsc)
    push Not at hnot_sc
    obtain ⟨l₁, l₂, hnot_reach⟩ := hnot_sc
    have hne_scc : G.sccFinset M l₁ ≠ G.sccFinset M l₂ := by
      intro heq
      exact hnot_reach (sccFinset_eq_iff.mp heq).1
    have htwo : 1 < allSCCs.card := Finset.one_lt_card.mpr
      ⟨G.sccFinset M l₁, Finset.mem_image_of_mem _ (Finset.mem_univ l₁),
       G.sccFinset M l₂, Finset.mem_image_of_mem _ (Finset.mem_univ l₂), hne_scc⟩
    omega

/-- **Component fractional division** (Section A.1, "Dividing along components", PDF p. 22,
lines 1139–1146):
Suppose `2 ≤ k` (`k = Fintype.card Buyer`), `M₀ ∈ G.perfectMatchings` has entrance row
shortfalls at most `(1000 * (k : ℝ)) ^ (-12 : ℤ)`, and `¬ G.IsElementary`.
Then there exist an optimal matching `M ∈ G.perfectMatchings`, a partition of `Title` into
`numComp ≥ 2` nonempty strongly connected components (`comp : Title → Fin numComp` surjective),
topological ranks `rank : Title → ℕ` (`rank l = (comp l).1 < k`, decreasing along every crossing
contraction arc), and constant title rates `f : Title → ℝ` such that:
* `∀ l, 0 ≤ f l`,
* constant spare `1 - ∑ l, f l = (k : ℝ) * (1000 * (k : ℝ)) ^ (-5 : ℤ) ≥ (1000 * (k : ℝ)) ^ (-5 : ℤ)`,
* zero internal shortfall: within the same component (`comp (M i) = comp l`),
  `(i, l) ∈ G.edges → A i l + f l ≤ A i (M i) + f (M i)`,
* strict separation across components: whenever `comp (M i) ≠ comp l` and `(i, l) ∈ G.edges`,
  `A i l + f l + (1000 * (k : ℝ)) ^ (-4 : ℤ) ≤ A i (M i) + f (M i)` (with
  `4 * (1000 * (k : ℝ)) ^ (-5 : ℤ) ≤ (1000 * (k : ℝ)) ^ (-4 : ℤ)`). -/
theorem component_fractional_division [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (hk : 2 ≤ Fintype.card Buyer)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    (htol : ∀ i : Buyer,
      G.rowShortfall A M₀ i ≤ (1000 * (Fintype.card Buyer : ℝ)) ^ (-12 : ℤ))
    (hnot_elem : ¬ G.IsElementary) :
    let k := Fintype.card Buyer
    let N : ℝ := 1000 * (k : ℝ)
    let β : ℝ := N ^ (-5 : ℤ)
    ∃ (M : Buyer ≃ Title) (numComp : ℕ) (comp : Title → Fin numComp)
      (rank : Title → ℕ) (f : Title → ℝ),
      M ∈ G.perfectMatchings ∧
      matchingScore A M = G.maxMatchingScore ⟨M₀, hM₀⟩ A ∧
      2 ≤ numComp ∧
      numComp ≤ k ∧
      Function.Surjective comp ∧
      (∀ l : Title, rank l = (comp l).1) ∧
      (∀ l : Title, rank l < k) ∧
      (∀ l₁ l₂ : Title, comp l₁ = comp l₂ ↔ G.ContractionSameSCC M l₁ l₂) ∧
      (∀ l₁ l₂ : Title, G.contractionArc M l₁ l₂ → comp l₁ ≠ comp l₂ → rank l₂ < rank l₁) ∧
      (∀ l : Title, 0 ≤ f l) ∧
      (1 - ∑ l : Title, f l = (k : ℝ) * β) ∧
      (β ≤ 1 - ∑ l : Title, f l) ∧
      (4 * β ≤ N ^ (-4 : ℤ)) ∧
      (∀ i : Buyer, ∀ l : Title, comp (M i) = comp l → (i, l) ∈ G.edges →
        A i l + f l ≤ A i (M i) + f (M i)) ∧
      (∀ i : Buyer, ∀ l : Title, comp (M i) ≠ comp l → (i, l) ∈ G.edges →
        A i l + f l + N ^ (-4 : ℤ) ≤ A i (M i) + f (M i)) := by
  intro k N β
  have hM_ne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀⟩
  have hk_pos_nat : 0 < k := by omega
  have hne_buyer : Nonempty Buyer := Fintype.card_pos_iff.mp hk_pos_nat
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hN_ge : (2000 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A
  have hcard_title : (Fintype.card Title : ℝ) = (k : ℝ) := by
    exact_mod_cast (Fintype.card_congr M).symm
  obtain ⟨numComp, comp, rank, hsurj, hnum_le, hrank_eq, hrank_lt, hcomp_iff, hrank_dec, htwo_fn⟩ :=
    G.exists_scc_topological_rank hM
  have htwo : 2 ≤ numComp := htwo_fn hne_buyer hnot_elem
  let p : Title → ℝ := G.minSubsidy A M
  have hp_supp : G.IsSupportingSubsidy A M p := G.isSupportingSubsidy_minSubsidy hM_ne A hM hopt
  have hsum_p : ∑ l : Title, p l ≤ (k : ℝ) ^ 2 * N ^ (-12 : ℤ) :=
    G.sum_minSubsidy_le_sq_mul hM_ne A hM₀ hM hopt htol
  let p₁ : Title → ℝ := fun l => p l + (rank l : ℝ) * N ^ (-4 : ℤ)
  let S : ℝ := (k : ℝ) * β
  let P₁ : ℝ := ∑ l : Title, p₁ l
  let shift : ℝ := (1 - S - P₁) / (k : ℝ)
  let f : Title → ℝ := fun l => p₁ l + shift
  have hz_cancel : ∀ (a : ℤ) (b : ℕ), a + (b : ℤ) = 0 → N ^ a * N ^ b = 1 := by
    intro a b hab
    rw [← zpow_natCast, ← zpow_add₀ hN_ne, hab, zpow_zero]
  have hz12 : N ^ (-12 : ℤ) * N ^ 12 = 1 := hz_cancel (-12) 12 (by decide)
  have hz5 : N ^ (-5 : ℤ) * N ^ 5 = 1 := hz_cancel (-5) 5 (by decide)
  have hz4 : N ^ (-4 : ℤ) * N ^ 4 = 1 := hz_cancel (-4) 4 (by decide)
  have hz4_nonneg : 0 ≤ N ^ (-4 : ℤ) := zpow_nonneg hN_pos.le (-4)
  have hz5_nonneg : 0 ≤ β := zpow_nonneg hN_pos.le (-5)
  have h4k2_le_N2 : 4 * (k : ℝ) ^ 2 ≤ N ^ 2 := by
    dsimp [N]
    nlinarith
  have hterm1 : (k : ℝ) ^ 2 * N ^ (-12 : ℤ) ≤ 1 / 4 := by
    have hpow12 : N ^ 2 ≤ N ^ 12 := pow_le_pow_right₀ hN1 (by omega)
    have hmul : ((k : ℝ) ^ 2 * N ^ (-12 : ℤ)) * N ^ 12 ≤ (1 / 4) * N ^ 12 := by
      have hlhs : ((k : ℝ) ^ 2 * N ^ (-12 : ℤ)) * N ^ 12 = (k : ℝ) ^ 2 := by
        calc ((k : ℝ) ^ 2 * N ^ (-12 : ℤ)) * N ^ 12
            = (k : ℝ) ^ 2 * (N ^ (-12 : ℤ) * N ^ 12) := by ring
          _ = (k : ℝ) ^ 2 := by rw [hz12, mul_one]
      rw [hlhs]
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 12)
  have hterm2 : (k : ℝ) ^ 2 * N ^ (-4 : ℤ) ≤ 1 / 4 := by
    have hpow4 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by omega)
    have hmul : ((k : ℝ) ^ 2 * N ^ (-4 : ℤ)) * N ^ 4 ≤ (1 / 4) * N ^ 4 := by
      have hlhs : ((k : ℝ) ^ 2 * N ^ (-4 : ℤ)) * N ^ 4 = (k : ℝ) ^ 2 := by
        calc ((k : ℝ) ^ 2 * N ^ (-4 : ℤ)) * N ^ 4
            = (k : ℝ) ^ 2 * (N ^ (-4 : ℤ) * N ^ 4) := by ring
          _ = (k : ℝ) ^ 2 := by rw [hz4, mul_one]
      rw [hlhs]
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 4)
  have hterm3 : S ≤ 1 / 4 := by
    have h4k_le_N : 4 * (k : ℝ) ≤ N := by dsimp [N]; linarith
    have hpow5 : N ^ 1 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by omega)
    have hmul : S * N ^ 5 ≤ (1 / 4) * N ^ 5 := by
      have hlhs : S * N ^ 5 = (k : ℝ) := by
        dsimp [S, β]
        calc ((k : ℝ) * N ^ (-5 : ℤ)) * N ^ 5
            = (k : ℝ) * (N ^ (-5 : ℤ) * N ^ 5) := by ring
          _ = (k : ℝ) := by rw [hz5, mul_one]
      rw [hlhs]
      simp only [pow_one] at hpow5
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 5)
  have h4beta_le : 4 * β ≤ N ^ (-4 : ℤ) := by
    have hmul : (4 * β) * N ^ 5 ≤ N ^ (-4 : ℤ) * N ^ 5 := by
      have hlhs : (4 * β) * N ^ 5 = 4 := by
        dsimp [β]
        calc (4 * N ^ (-5 : ℤ)) * N ^ 5 = 4 * (N ^ (-5 : ℤ) * N ^ 5) := by ring
          _ = 4 := by rw [hz5, mul_one]
      have hrhs : N ^ (-4 : ℤ) * N ^ 5 = N := by
        calc N ^ (-4 : ℤ) * N ^ 5 = (N ^ (-4 : ℤ) * N ^ 4) * N := by ring
          _ = N := by rw [hz4, one_mul]
      rw [hlhs, hrhs]
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 5)
  have hsum_rank : ∑ l : Title, (rank l : ℝ) * N ^ (-4 : ℤ) ≤ (k : ℝ) ^ 2 * N ^ (-4 : ℤ) := by
    have h1 : ∑ l : Title, (rank l : ℝ) * N ^ (-4 : ℤ) ≤
        ∑ _l : Title, ((k : ℝ) * N ^ (-4 : ℤ)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hrl : (rank l : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hrank_lt l).le
      exact mul_le_mul_of_nonneg_right hrl hz4_nonneg
    simp only [Finset.sum_const, Finset.card_univ, hcard_title, nsmul_eq_mul] at h1
    linarith [show (k : ℝ) * ((k : ℝ) * N ^ (-4 : ℤ)) = (k : ℝ) ^ 2 * N ^ (-4 : ℤ) by ring]
  have hP₁_le : P₁ ≤ 1 / 2 := by
    have hsplit : P₁ = (∑ l : Title, p l) + ∑ l : Title, (rank l : ℝ) * N ^ (-4 : ℤ) := by
      simp [P₁, p₁, Finset.sum_add_distrib]
    linarith
  have hshift_nonneg : 0 ≤ shift := by
    refine div_nonneg ?_ hk_pos.le
    linarith
  have hf_nonneg : ∀ l : Title, 0 ≤ f l := by
    intro l
    have hp0 : 0 ≤ p l := hp_supp.1 l
    have hr0 : 0 ≤ (rank l : ℝ) * N ^ (-4 : ℤ) :=
      mul_nonneg (Nat.cast_nonneg (rank l)) hz4_nonneg
    dsimp [f, p₁]
    linarith
  have hsum_f : 1 - ∑ l : Title, f l = S := by
    have hsum : ∑ l : Title, f l = P₁ + (k : ℝ) * shift := by
      simp [f, P₁, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard_title]
    rw [hsum]
    dsimp [shift]
    rw [mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hbeta_le_spare : β ≤ 1 - ∑ l : Title, f l := by
    rw [hsum_f]
    dsimp [S]
    nlinarith
  have hinternal : ∀ i : Buyer, ∀ l : Title, comp (M i) = comp l → (i, l) ∈ G.edges →
      A i l + f l ≤ A i (M i) + f (M i) := by
    intro i l hcomp_eq hil
    have hr_eq : rank (M i) = rank l := by rw [hrank_eq, hrank_eq, hcomp_eq]
    have hstep := hp_supp.2 i l hil
    dsimp [f, p₁]
    rw [hr_eq]
    linarith
  have hexternal : ∀ i : Buyer, ∀ l : Title, comp (M i) ≠ comp l → (i, l) ∈ G.edges →
      A i l + f l + N ^ (-4 : ℤ) ≤ A i (M i) + f (M i) := by
    intro i l hcomp_ne hil
    have harc : G.contractionArc M (M i) l := G.contractionArc_apply_iff.mpr hil
    have hr_lt : rank l < rank (M i) := hrank_dec (M i) l harc hcomp_ne
    have hr_succ : (rank l : ℝ) + 1 ≤ (rank (M i) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hr_lt
    have hr_gap : (rank l : ℝ) * N ^ (-4 : ℤ) + N ^ (-4 : ℤ) ≤
        (rank (M i) : ℝ) * N ^ (-4 : ℤ) := by
      have hmul := mul_le_mul_of_nonneg_right hr_succ hz4_nonneg
      linarith
    have hstep := hp_supp.2 i l hil
    dsimp [f, p₁]
    linarith
  exact ⟨M, numComp, comp, rank, f, hM, hopt, htwo, hnum_le, hsurj, hrank_eq, hrank_lt,
    hcomp_iff, hrank_dec, hf_nonneg, hsum_f, hbeta_le_spare, h4beta_le, hinternal, hexternal⟩

end ElementaryAndComponentDivision

end BipOpenGraph

export BipOpenGraph (
  contractionArc
  contractionWeight
  IsContractionWalk
  walkEnd
  walkWeight
  IsSimpleContractionPath
  ContractionReachable
  ContractionSameSCC
  IsContractionCycle
  IsSimpleContractionCycle
  cycleWeight
  rotateMatching
  rotateMatching_mem_perfectMatchings
  matchingScore_rotateMatching
  exists_simpleCycle_of_mem_cycleFactorsFinset
  matchingScore_sub_eq_sum_cycleFactors
  matchingScore_eq_maxMatchingScore_iff_no_pos_simpleCycle
  matchingScore_eq_maxMatchingScore_iff_no_pos_cycle
  walksUpTo
  simplePathsFrom
  minSubsidy
  minSubsidy_nonneg
  isSupportingSubsidy_minSubsidy
  minSubsidy_le_of_isSupportingSubsidy
  minSubsidy_eq_sup_walksUpTo
  exists_minSubsidy_eq_zero
  supportSlack_nonneg
  supportSlack_le_loss
  rowMax
  rowShortfall_eq_rowMax_sub
  sum_rowShortfall_eq
  matchingScore_sub_le_sum_rowShortfall
  sum_rowShortfall_le_of_matchingScore_le
  sum_rowShortfall_le_of_maxMatchingScore
  rowShortfall_le_sum_entrance_rowShortfall
  minSubsidy_le_sum_rowShortfall
  minSubsidy_le_sum_entrance_rowShortfall
  minSubsidy_le_card_mul
  sum_minSubsidy_le_sq_mul
  sq_mul_le_cube_mul
  sum_minSubsidy_le_cube_mul
  rematch_loss_le_sum_rowShortfall_of_le
  rematch_loss_le_sum_rowShortfall
  raisedTable
  optimal_notMem_designated
  maxMatchingScore_raisedTable_eq
  matchingScore_raisedTable_eq_maxMatchingScore
  rowShortfall_raisedTable_le
  isSupportingSubsidy_raisedTable_minSubsidy
  supportSlack_raisedTable_minSubsidy
  sum_raisedTable_minSubsidy_le_sq
  sum_raisedTable_minSubsidy_le_cube
  raisedTable_minSubsidy_properties
  commonReaderGrant
  commonReader_exact_allocation
  exists_perfectMatching_through_iff_contractionReachable
  exists_perfectMatching_through_iff_contractionSameSCC
  isElementary_iff_contractionStronglyConnected
  sccFinset
  exists_scc_topological_rank
  component_fractional_division
)

end LeanCubic.UpperBound
