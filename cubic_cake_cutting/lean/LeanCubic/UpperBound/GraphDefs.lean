import LeanCubic.Model
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Perm

/-!
# Shared Bipartite Open Graph, Matching, Shortfall, and Subsidy Definitions

This module defines the shared combinatorial and score-table primitives used across Section 3 and
Appendices A–H of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

/-- A bipartite open comparison graph between participating buyers `Buyer` and titles `Title`. -/
structure BipOpenGraph (Buyer Title : Type*) where
  edges : Finset (Buyer × Title)
deriving DecidableEq

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-- Number of open incidences `|G|`. -/
def numEdges (G : BipOpenGraph Buyer Title) : ℕ :=
  G.edges.card

/-- Open titles `N(i)` still compared by buyer `i`. -/
def neighbors [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (i : Buyer) : Finset Title :=
  Finset.univ.filter (fun l => (i, l) ∈ G.edges)

/-- Open buyers reading title `l`. -/
def readers [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (l : Title) : Finset Buyer :=
  Finset.univ.filter (fun i => (i, l) ∈ G.edges)

@[simp]
lemma mem_neighbors [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {i : Buyer} {l : Title} :
    l ∈ G.neighbors i ↔ (i, l) ∈ G.edges := by
  simp [neighbors]

@[simp]
lemma mem_readers [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {i : Buyer} {l : Title} :
    i ∈ G.readers l ↔ (i, l) ∈ G.edges := by
  simp [readers]

/-- Degree of buyer `i` in `G`. -/
def buyerDeg [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (i : Buyer) : ℕ :=
  (G.neighbors i).card

/-- Degree of title `l` in `G`. -/
def titleDeg [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (l : Title) : ℕ :=
  (G.readers l).card

lemma sum_buyerDeg [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) :
    ∑ i : Buyer, G.buyerDeg i = G.numEdges := by
  unfold buyerDeg neighbors numEdges
  simp only [Finset.card_filter]
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
  have h : (Finset.univ : Finset (Buyer × Title)).filter (fun x => (x.1, x.2) ∈ G.edges) = G.edges := by
    ext ⟨i, l⟩; simp
  simp [h]

lemma sum_titleDeg [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) :
    ∑ l : Title, G.titleDeg l = G.numEdges := by
  unfold titleDeg readers numEdges
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
  have h : (Finset.univ : Finset (Buyer × Title)).filter (fun x => (x.1, x.2) ∈ G.edges) = G.edges := by
    ext ⟨i, l⟩; simp
  simp [h]

/-- `M : Buyer ≃ Title` is a perfect matching in `G` if `(i, M i) ∈ G.edges` for every buyer `i`. -/
def IsPerfectMatching (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) : Prop :=
  ∀ i : Buyer, (i, M i) ∈ G.edges

instance instDecidableIsPerfectMatching [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    Decidable (G.IsPerfectMatching M) :=
  inferInstanceAs (Decidable (∀ i : Buyer, (i, M i) ∈ G.edges))

/-- Finset of all perfect matchings in `G`. -/
noncomputable def perfectMatchings [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title) : Finset (Buyer ≃ Title) :=
  Finset.univ.filter G.IsPerfectMatching

@[simp]
lemma mem_perfectMatchings [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} :
    M ∈ G.perfectMatchings ↔ G.IsPerfectMatching M := by
  simp [perfectMatchings]

/-- Total score `∑_i A_{i, M(i)}` of a matching `M` on score table `A`. -/
def matchingScore [Fintype Buyer] (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) : ℝ :=
  ∑ i : Buyer, A i (M i)

/-- Maximum total score `W(A)` over all perfect matchings of `G`. -/
noncomputable def maxMatchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) : ℝ :=
  G.perfectMatchings.sup' hM (matchingScore A)

lemma matchingScore_le_maxMatchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M : Buyer ≃ Title} (hmem : M ∈ G.perfectMatchings) :
    matchingScore A M ≤ G.maxMatchingScore hM A :=
  Finset.le_sup' (matchingScore A) hmem

lemma exists_max_matching [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) :
    ∃ M ∈ G.perfectMatchings, matchingScore A M = G.maxMatchingScore hM A := by
  obtain ⟨M, hmem, heq⟩ := Finset.exists_mem_eq_sup' hM (matchingScore A)
  exact ⟨M, hmem, heq.symm⟩

/-- Perfect matchings of `G` that assign title `l` to buyer `i`. -/
noncomputable def matchingsThrough [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (i : Buyer) (l : Title) : Finset (Buyer ≃ Title) :=
  G.perfectMatchings.filter (fun M => M i = l)

@[simp]
lemma mem_matchingsThrough [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title} {i : Buyer} {l : Title}
    {M : Buyer ≃ Title} :
    M ∈ G.matchingsThrough i l ↔ M ∈ G.perfectMatchings ∧ M i = l := by
  simp [matchingsThrough]

/-- Edge `(i, l)` has forcing loss at least `h` on table `A` if every perfect matching of `G`
assigning `l` to `i` has score at most `W(A) - h` (including vacuously when `(i, l)` belongs to
no perfect matching, i.e., forcing loss `+∞`). -/
def HasForcingLossAtLeast [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    (h : ℝ) (i : Buyer) (l : Title) : Prop :=
  ∀ M ∈ G.matchingsThrough i l, matchingScore A M ≤ G.maxMatchingScore hM A - h

/-- Buyer `i`'s shortfall `e_i(M) = max_{l ∈ N(i)} (A_{i, l} - A_{i, M(i)})` under `M`
(returns `0` if `N(i)` is empty). -/
noncomputable def rowShortfall [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (i : Buyer) : ℝ :=
  if hne : (G.neighbors i).Nonempty then
    (G.neighbors i).sup' hne (fun l => A i l - A i (M i))
  else
    0

lemma sub_le_rowShortfall [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) {i : Buyer} {l : Title}
    (hl : (i, l) ∈ G.edges) :
    A i l - A i (M i) ≤ G.rowShortfall A M i := by
  have hmem : l ∈ G.neighbors i := G.mem_neighbors.mpr hl
  have hne : (G.neighbors i).Nonempty := ⟨l, hmem⟩
  simp only [rowShortfall, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun l' => A i l' - A i (M i)) hmem

lemma rowShortfall_nonneg_of_mem [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title}
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} {i : Buyer}
    (hi : (i, M i) ∈ G.edges) :
    0 ≤ G.rowShortfall A M i := by
  simpa using G.sub_le_rowShortfall A M hi

/-- Nonnegative subsidies `p : Title → ℝ` support matching `M` on open graph `G` and table `A` if
`p_l ≥ 0` and `A_{i, M(i)} + p_{M(i)} ≥ A_{i, l} + p_l` for every open `(i, l) ∈ G.edges`. -/
def IsSupportingSubsidy (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (p : Title → ℝ) : Prop :=
  (∀ l : Title, 0 ≤ p l) ∧
  ∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges → A i l + p l ≤ A i (M i) + p (M i)

/-- Supporting slack `(A_{i, M(i)} + p_{M(i)}) - (A_{i, l} + p_l)` at `(i, l)`. -/
def supportSlack (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (p : Title → ℝ)
    (i : Buyer) (l : Title) : ℝ :=
  (A i (M i) + p (M i)) - (A i l + p l)

/-- Summing supporting slacks along any perfect matching `M'` cancels all subsidies `p_l`
and equals `matchingScore A M - matchingScore A M'` (Section 3.1, p. 7, lines 289–290). -/
lemma sum_supportSlack_matching [Fintype Buyer] [Fintype Title]
    (A : Buyer → Title → ℝ) (M M' : Buyer ≃ Title) (p : Title → ℝ) :
    (∑ i : Buyer, supportSlack A M p i (M' i)) =
      matchingScore A M - matchingScore A M' := by
  have hpM : (∑ i : Buyer, p (M i)) = ∑ l : Title, p l :=
    Equiv.sum_comp M p
  have hpM' : (∑ i : Buyer, p (M' i)) = ∑ l : Title, p l :=
    Equiv.sum_comp M' p
  unfold supportSlack matchingScore
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpM, hpM']
  exact add_sub_add_right_eq_sub _ _ _

/-- Undirected `SimpleGraph (Buyer ⊕ Title)` associated with `G`. -/
def toSimpleGraph (G : BipOpenGraph Buyer Title) : SimpleGraph (Buyer ⊕ Title) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr l => (i, l) ∈ G.edges
    | Sum.inr l, Sum.inl i => (i, l) ∈ G.edges
    | _, _ => False
  symm := ⟨fun u v => by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

/-- `G` is elementary if it is connected (as a bipartite graph on `Buyer ⊕ Title`) and every open
edge occurs in at least one perfect matching (Section 3.2(a), p. 9, line 388). -/
def IsElementary [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) : Prop :=
  G.toSimpleGraph.Connected ∧
  ∀ e ∈ G.edges, ∃ M ∈ G.perfectMatchings, M e.1 = e.2

/-- Subgraph obtained by keeping only edges satisfying predicate `P`. -/
def filterEdges (G : BipOpenGraph Buyer Title) (P : Buyer × Title → Prop)
    [DecidablePred P] : BipOpenGraph Buyer Title :=
  ⟨G.edges.filter P⟩

end BipOpenGraph

end LeanCubic.UpperBound
