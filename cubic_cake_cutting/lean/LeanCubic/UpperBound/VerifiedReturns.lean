import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.PrivateFit
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Verified Returns, Termination, Completeness, and Exact Envy-Freeness

This module formalizes Section 3.2(a)–(b) with Proposition 3.2.1 (`res:3.2.1`) and
Section 3.4(b)–(c) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*
(`good_docs/cubic_cake_cutting.tex`, lines 327–530 and 835–877).

All auxiliary declarations live in the namespace `LeanCubic.UpperBound.VerifiedReturns`, so that
they never clash with the scale parameters of other modules; the proposition itself is
`LeanCubic.UpperBound.proposition_3_2_1_verified_returns`.  (`LeanCubic.UpperBound.Subsidies` is
not imported: it and `PrivateFit` both declare `BipOpenGraph.rowMax`, so they cannot be imported
together, and nothing here needs it.)

1. **Scale parameters and the local stopping rule** (Section 3.2(a)): `branch = 128`,
   `denseLevels`, `scaleT`, `budgetA`, `heavyCut`, `stockSize`, heavy titles and heavy components,
   retained components, the heavy structure, monotone stability of unretained components,
   the four-clause stopping rule, and the three facts of "Why the parent can wait".
2. **Unspent accounts and verified returns** (Section 3.2(b)): unspent accounts with step refund
   functions, residual densities and effective valuations; the three outcomes of
   Proposition 3.2.1; the witness chain that carries an early deletion through later
   continuations; and `proposition_3_2_1_verified_returns`, proved by backward induction on the
   scale for a protocol assembled from a last-scale handler (Lemma C.5) and a dense-level
   preliminary/audit handler (Appendices F–G).  The guarantees of these appendices enter as
   hypotheses on the handlers (`hLast`, `hPre`, `hAudit`); everything else in the induction is
   proved here, including the layout loop of step 4 over up to `b^3` sequential children in each
   of the two layouts, witness-lead preservation along a list, the child entrance tolerance and
   edge threshold, and the preservation of the stopping condition by a retained list.
3. **Discarded-layout charging** (Section 3.4(b)): the geometric bound on the trial tree, the
   identity `w_j / b^3 = w_{j+1}`, and conservation of charges along retained lists.
4. **Termination and correctness** (Section 3.4(c)): every verified continuation deletes an edge,
   the lexicographic measure `(k, |G|)` is well founded, zero-total buyers are handled after `n`
   evaluation queries (`topProtocol_spec`, with the positive-buyer protocol as a parameter), a
   genuine run of continuations ending in a completion yields a complete, exactly envy-free
   allocation (`isCompleteEnvyFree_of_genuine_run`), and cross-part guards make division trees
   envy-free (`DivTree.envyFree`) while grants and child banks partition the bank
   (`division_partition`).
-/

namespace LeanCubic.UpperBound

open scoped BigOperators
open Set

namespace VerifiedReturns

/-! ## Section 3.2(a): scale parameters -/

section ScaleParameters

/-- The fixed branching parameter `b = 128`. -/
def branch : ℕ := 128

lemma branch_eq : branch = 128 := rfl

/-- The number of dense levels `H = max {1, ⌈log_b log(2K)⌉}` above the population cutoff. -/
noncomputable def denseLevels (K : ℕ) : ℕ :=
  max 1 ⌈Real.logb (branch : ℝ) (Real.log (2 * (K : ℝ)))⌉₊

/-- Below the population cutoff `K₀` there are no dense levels (`H = 0`). -/
noncomputable def denseLevelsCut (K₀ K : ℕ) : ℕ :=
  if K < K₀ then 0 else denseLevels K

lemma one_le_denseLevels (K : ℕ) : 1 ≤ denseLevels K := le_max_left _ _

lemma denseLevelsCut_of_lt {K₀ K : ℕ} (h : K < K₀) : denseLevelsCut K₀ K = 0 := by
  simp [denseLevelsCut, h]

lemma denseLevelsCut_of_le {K₀ K : ℕ} (h : K₀ ≤ K) : denseLevelsCut K₀ K = denseLevels K := by
  simp [denseLevelsCut, Nat.not_lt.mpr h]

/-- The scale `T_j = b^{5j}`. -/
def scaleT (j : ℕ) : ℕ := branch ^ (5 * j)

/-- The edge budget `A_j = K^2 / T_j`. -/
noncomputable def budgetA (K j : ℕ) : ℝ := (K : ℝ) ^ 2 / (scaleT j : ℝ)

/-- The heavy-degree cutoff `d_j = ⌊K / T_j⌋`. -/
noncomputable def heavyCut (K j : ℕ) : ℕ := ⌊(K : ℝ) / (scaleT j : ℝ)⌋₊

/-- The stock size `m_j = ⌈K / T_j⌉`. -/
noncomputable def stockSize (K j : ℕ) : ℕ := ⌈(K : ℝ) / (scaleT j : ℝ)⌉₊

/-- The retention threshold `100 K / T_j` on a buyer's number of heavy neighbors. -/
noncomputable def retainCut (K j : ℕ) : ℝ := 100 * (K : ℝ) / (scaleT j : ℝ)

lemma scaleT_pos (j : ℕ) : 0 < scaleT j := by
  unfold scaleT branch; positivity

lemma scaleT_cast_pos (j : ℕ) : (0 : ℝ) < (scaleT j : ℝ) := by
  exact_mod_cast scaleT_pos j

@[simp] lemma scaleT_zero : scaleT 0 = 1 := by simp [scaleT]

lemma scaleT_succ (j : ℕ) : scaleT (j + 1) = branch ^ 5 * scaleT j := by
  unfold scaleT
  rw [show 5 * (j + 1) = 5 + 5 * j by ring, pow_add]

@[simp] lemma budgetA_zero (K : ℕ) : budgetA K 0 = (K : ℝ) ^ 2 := by simp [budgetA]

@[simp] lemma stockSize_zero (K : ℕ) : stockSize K 0 = K := by simp [stockSize]

@[simp] lemma heavyCut_zero (K : ℕ) : heavyCut K 0 = K := by simp [heavyCut]

lemma budgetA_nonneg (K j : ℕ) : 0 ≤ budgetA K j := by
  unfold budgetA; have := scaleT_cast_pos j; positivity

lemma budgetA_pos {K : ℕ} (hK : 1 ≤ K) (j : ℕ) : 0 < budgetA K j := by
  unfold budgetA
  have := scaleT_cast_pos j
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  positivity

/-- `A_j = b^5 A_{j+1}`. -/
lemma budgetA_eq_mul_succ (K j : ℕ) : budgetA K j = (branch : ℝ) ^ 5 * budgetA K (j + 1) := by
  unfold budgetA
  rw [scaleT_succ]
  have := scaleT_cast_pos j
  have hb : (branch : ℝ) ≠ 0 := by unfold branch; norm_num
  push_cast
  field_simp

/-- The edge budgets decrease with the level. -/
lemma budgetA_anti {K j j' : ℕ} (h : j ≤ j') : budgetA K j' ≤ budgetA K j := by
  unfold budgetA
  apply div_le_div_of_nonneg_left (sq_nonneg _) (scaleT_cast_pos j)
  unfold scaleT branch
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Why the parent can wait (inequality).**  For `K ≥ 1` and a child level `j + 1 ≤ H`,
`500 A_j - A_H > 500 A_{j+1}`. -/
theorem parent_wait_inequality {K H j : ℕ} (hK : 1 ≤ K) (hjH : j + 1 ≤ H) :
    500 * budgetA K (j + 1) < 500 * budgetA K j - budgetA K H := by
  have hpos := budgetA_pos hK (j + 1)
  have hH : budgetA K H ≤ budgetA K (j + 1) := budgetA_anti hjH
  rw [budgetA_eq_mul_succ K j]
  unfold branch
  push_cast
  nlinarith

end ScaleParameters

/-! ## Section 3.2(a): heavy titles, heavy components, and retained components -/

section GraphBasics

variable {ι τ : Type*}

/-- Two open graphs with the same edge set are equal. -/
lemma graph_ext {G G' : BipOpenGraph ι τ} (h : G.edges = G'.edges) : G = G' := by
  cases G; cases G'; cases h; rfl

lemma toSimpleGraph_adj_inl_inr (G : BipOpenGraph ι τ) (i : ι) (l : τ) :
    G.toSimpleGraph.Adj (Sum.inl i) (Sum.inr l) ↔ (i, l) ∈ G.edges := Iff.rfl

lemma toSimpleGraph_adj_inr_inl (G : BipOpenGraph ι τ) (i : ι) (l : τ) :
    G.toSimpleGraph.Adj (Sum.inr l) (Sum.inl i) ↔ (i, l) ∈ G.edges := Iff.rfl

lemma toSimpleGraph_not_adj_inl_inl (G : BipOpenGraph ι τ) (i i' : ι) :
    ¬ G.toSimpleGraph.Adj (Sum.inl i) (Sum.inl i') := fun h => h

lemma toSimpleGraph_not_adj_inr_inr (G : BipOpenGraph ι τ) (l l' : τ) :
    ¬ G.toSimpleGraph.Adj (Sum.inr l) (Sum.inr l') := fun h => h

lemma toSimpleGraph_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) :
    G'.toSimpleGraph ≤ G.toSimpleGraph := by
  intro u v huv
  rcases u with i | l <;> rcases v with i' | l'
  · exact absurd huv (toSimpleGraph_not_adj_inl_inl G' i i')
  · exact h huv
  · exact h huv
  · exact absurd huv (toSimpleGraph_not_adj_inr_inr G' l l')

/-- A proper edge subset is a strict subset. -/
lemma ssubset_of_ne {G G' : BipOpenGraph ι τ} (hsub : G'.edges ⊆ G.edges) (hne : G' ≠ G) :
    G'.edges ⊂ G.edges :=
  ⟨hsub, fun h => hne (graph_ext (Finset.Subset.antisymm hsub h))⟩

/-- A proper edge subset has strictly fewer edges. -/
lemma numEdges_lt_of_ne {G G' : BipOpenGraph ι τ} (hsub : G'.edges ⊆ G.edges) (hne : G' ≠ G) :
    G'.numEdges < G.numEdges :=
  Finset.card_lt_card (ssubset_of_ne hsub hne)

end GraphBasics

section HeavyStructure

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [Fintype τ] in
/-- Deleting edges can only lower title degrees. -/
lemma titleDeg_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) (l : τ) :
    G'.titleDeg l ≤ G.titleDeg l := by
  unfold BipOpenGraph.titleDeg
  apply Finset.card_le_card
  intro i hi
  rw [BipOpenGraph.mem_readers] at hi ⊢
  exact h hi

omit [Fintype τ] in
/-- Deleting edges can only shrink the set of readers of a title. -/
lemma readers_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) (l : τ) :
    G'.readers l ⊆ G.readers l := by
  intro i hi
  rw [BipOpenGraph.mem_readers] at hi ⊢
  exact h hi

/-- At cutoff `d`, a title is heavy if its degree is at least `d`. -/
def heavyTitles (G : BipOpenGraph ι τ) (d : ℕ) : Finset τ :=
  Finset.univ.filter fun l => d ≤ G.titleDeg l

/-- The heavy subgraph: the edges at heavy titles. -/
def heavyEdges (G : BipOpenGraph ι τ) (d : ℕ) : BipOpenGraph ι τ :=
  G.filterEdges fun e => d ≤ G.titleDeg e.2

/-- The heavy subgraph as a simple graph on buyers and titles; its connected components through
heavy edges are the heavy components. -/
def heavyGraph (G : BipOpenGraph ι τ) (d : ℕ) : SimpleGraph (ι ⊕ τ) :=
  (heavyEdges G d).toSimpleGraph

omit [Fintype τ] in
lemma mem_heavyEdges {G : BipOpenGraph ι τ} {d : ℕ} {e : ι × τ} :
    e ∈ (heavyEdges G d).edges ↔ e ∈ G.edges ∧ d ≤ G.titleDeg e.2 := by
  simp [heavyEdges, BipOpenGraph.filterEdges]

/-- The number of heavy neighbors of buyer `i`. -/
def heavyDeg (G : BipOpenGraph ι τ) (d : ℕ) (i : ι) : ℕ :=
  ((G.neighbors i).filter fun l => d ≤ G.titleDeg l).card

/-- The heavy component of `v` is retained if it contains a buyer with more than `θ` heavy
neighbors (at level `j`, `θ = 100 K / T_j`). -/
def IsRetainedAt (G : BipOpenGraph ι τ) (d : ℕ) (θ : ℝ) (v : ι ⊕ τ) : Prop :=
  ∃ i : ι, (heavyGraph G d).Reachable v (Sum.inl i) ∧ θ < (heavyDeg G d i : ℝ)

/-- The heavy structure at a cutoff records the heavy titles, the vertex sets (buyers and
titles) of the heavy components, and which components are retained. -/
structure HeavyStructure (ι τ : Type*) where
  heavy : Finset τ
  comp : ι ⊕ τ → Set (ι ⊕ τ)
  retained : Set (ι ⊕ τ)

/-- The heavy structure of `G` at cutoff `d` and retention threshold `θ`. -/
def heavyStructure (G : BipOpenGraph ι τ) (d : ℕ) (θ : ℝ) : HeavyStructure ι τ where
  heavy := heavyTitles G d
  comp v := {u | (heavyGraph G d).Reachable v u}
  retained := {v | IsRetainedAt G d θ v}

omit [Fintype τ] in
/-- Deleting edges at a fixed cutoff only removes heavy edges. -/
lemma heavyEdges_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) (d : ℕ) :
    (heavyEdges G' d).edges ⊆ (heavyEdges G d).edges := by
  intro e he
  rw [mem_heavyEdges] at he ⊢
  exact ⟨h he.1, le_trans he.2 (titleDeg_mono h e.2)⟩

omit [Fintype τ] in
lemma heavyGraph_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) (d : ℕ) :
    heavyGraph G' d ≤ heavyGraph G d :=
  toSimpleGraph_mono (heavyEdges_mono h d)

lemma heavyDeg_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) (d : ℕ) (i : ι) :
    heavyDeg G' d i ≤ heavyDeg G d i := by
  unfold heavyDeg
  apply Finset.card_le_card
  intro l hl
  simp only [Finset.mem_filter, BipOpenGraph.mem_neighbors] at hl ⊢
  exact ⟨h hl.1, le_trans hl.2 (titleDeg_mono h l)⟩

/-- Retention can only be lost when edges are deleted at a fixed cutoff. -/
lemma isRetainedAt_mono {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges) {d : ℕ} {θ : ℝ}
    {v : ι ⊕ τ} (hv : IsRetainedAt G' d θ v) : IsRetainedAt G d θ v := by
  obtain ⟨i, hreach, hdeg⟩ := hv
  refine ⟨i, hreach.mono (heavyGraph_mono h d), lt_of_lt_of_le hdeg ?_⟩
  exact_mod_cast heavyDeg_mono h d i

/-- **Monotone stability of unretained components** (Section 3.2(a)).  Deleting edges at a fixed
cutoff can never create a retained descendant inside an unretained heavy component: every vertex
of the component of `v` lies, after the deletion, in an unretained component. -/
theorem unretained_component_stable {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges)
    {d : ℕ} {θ : ℝ} {v u : ι ⊕ τ} (hv : ¬ IsRetainedAt G d θ v)
    (hvu : (heavyGraph G d).Reachable v u) : ¬ IsRetainedAt G' d θ u := by
  intro hu
  obtain ⟨i, hreach, hdeg⟩ := isRetainedAt_mono h hu
  exact hv ⟨i, hvu.trans hreach, hdeg⟩

/-- A change of heavy structure requires a change of the graph. -/
lemma ne_of_heavyStructure_ne {G G' : BipOpenGraph ι τ} {d : ℕ} {θ : ℝ}
    (h : heavyStructure G' d θ ≠ heavyStructure G d θ) : G' ≠ G := by
  rintro rfl
  exact h rfl

end HeavyStructure

/-! ## Section 3.2(a): the local stopping rule -/

section StoppingRule

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- The stopping events of a level-`j` trial with entrance graph `Gent` and current graph
`Gcur`: the graph crossed `500 A_j`, lost at least `A_H` edges, or changed its heavy structure at
level `j`. -/
def StopEvent (K H j : ℕ) (Gent Gcur : BipOpenGraph ι τ) : Prop :=
  ((Gcur.numEdges : ℝ) ≤ 500 * budgetA K j ∧ 500 * budgetA K j < Gent.numEdges) ∨
  budgetA K H ≤ (Gent.numEdges : ℝ) - Gcur.numEdges ∨
  heavyStructure Gcur (heavyCut K j) (retainCut K j) ≠
    heavyStructure Gent (heavyCut K j) (retainCut K j)

/-- **The local stopping rule** (step 4 of Section 3.2(a)): end the layout after `b^3` children,
or earlier if the graph has at most `500 A_j` edges, has lost at least `A_H` edges, or has
changed its heavy structure at level `j`. -/
def StopRule (K H j : ℕ) (Gent Gcur : BipOpenGraph ι τ) (count : ℕ) : Prop :=
  branch ^ 3 ≤ count ∨
  (Gcur.numEdges : ℝ) ≤ 500 * budgetA K j ∨
  budgetA K H ≤ (Gent.numEdges : ℝ) - Gcur.numEdges ∨
  heavyStructure Gcur (heavyCut K j) (retainCut K j) ≠
    heavyStructure Gent (heavyCut K j) (retainCut K j)

/-- When a trial entered above its edge threshold, a stop before `b^3` children is a stopping
event. -/
lemma stopEvent_of_stopRule {K H j : ℕ} {Gent Gcur : BipOpenGraph ι τ} {count : ℕ}
    (hrule : StopRule K H j Gent Gcur count) (hcount : count < branch ^ 3)
    (hent : 500 * budgetA K j < Gent.numEdges) : StopEvent K H j Gent Gcur := by
  rcases hrule with h | h | h | h
  · exact absurd h (Nat.not_le.mpr hcount)
  · exact Or.inl ⟨h, hent⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Every stopping event deletes at least one edge from the trial's entrance graph. -/
theorem stopEvent_deletes_edge {K H j : ℕ} (hK : 1 ≤ K) {Gent Gcur : BipOpenGraph ι τ}
    (hsub : Gcur.edges ⊆ Gent.edges) (hev : StopEvent K H j Gent Gcur) :
    Gcur.numEdges < Gent.numEdges := by
  rcases hev with ⟨h1, h2⟩ | h | h
  · exact_mod_cast lt_of_le_of_lt h1 h2
  · have := budgetA_pos hK H
    have : (Gcur.numEdges : ℝ) < Gent.numEdges := by linarith
    exact_mod_cast this
  · exact numEdges_lt_of_ne hsub (ne_of_heavyStructure_ne h)

/-- If the layout did not stop, the current graph still has more than `500 A_j` edges. -/
lemma not_stopRule_edges {K H j : ℕ} {Gent Gcur : BipOpenGraph ι τ} {count : ℕ}
    (h : ¬ StopRule K H j Gent Gcur count) : 500 * budgetA K j < Gcur.numEdges := by
  unfold StopRule at h
  push Not at h
  exact h.2.1

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
/-- **Why the parent can wait (edge count).**  If the parent at level `j` entered with more than
`500 A_j` edges and has lost fewer than `A_H` edges since, then a child at level `j + 1 ≤ H`
starts with more than `500 A_j - A_H > 500 A_{j+1}` edges. -/
theorem child_entrance_edges {K H j : ℕ} (hK : 1 ≤ K) (hjH : j + 1 ≤ H)
    {Gent Gcur : BipOpenGraph ι τ} (hent : 500 * budgetA K j < Gent.numEdges)
    (hlost : (Gent.numEdges : ℝ) - Gcur.numEdges < budgetA K H) :
    500 * budgetA K (j + 1) < Gcur.numEdges := by
  have := parent_wait_inequality (K := K) (H := H) (j := j) hK hjH
  linarith

omit [Fintype τ] in
/-- **Why the parent can wait (private titles).**  While a child runs, deleting edges can only
shrink the set of readers at a title, so a title private to a class stays private to it. -/
theorem isPrivateTo_of_subset {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges)
    {C : Finset ι} {l : τ} (hl : G.IsPrivateTo C l) : G'.IsPrivateTo C l :=
  (readers_mono h l).trans hl

/-- The private titles of a class at the parent's entrance remain private while the child runs. -/
theorem privateTitles_subset {G G' : BipOpenGraph ι τ} (h : G'.edges ⊆ G.edges)
    (C : Finset ι) : G.privateTitles C ⊆ G'.privateTitles C := by
  intro l hl
  rw [BipOpenGraph.mem_privateTitles] at hl ⊢
  exact isPrivateTo_of_subset h hl

end StoppingRule

/-! ## Section 3.2(a): the trial tree of a direct entrance -/

section TrialTree

/-- A finite tree of calls: each call lists its children (over both layouts). -/
inductive TrialTree : Type
  | node (m : ℕ) (child : Fin m → TrialTree)

namespace TrialTree

/-- The number of calls in a trial tree. -/
def calls : TrialTree → ℕ
  | node _ child => 1 + ∑ p, (child p).calls

/-- `Bounded B d t`: every call has at most `B` children, and calls at remaining depth `0`
(the last level) have none. -/
inductive Bounded (B : ℕ) : ℕ → TrialTree → Prop
  | leaf {d : ℕ} {child : Fin 0 → TrialTree} : Bounded B d (node 0 child)
  | node {d m : ℕ} {child : Fin m → TrialTree} :
      m ≤ B → (∀ p, Bounded B d (child p)) → Bounded B (d + 1) (node m child)

/-- A tree with branching at most `B` and depth at most `d` has at most `∑_{h ≤ d} B^h` calls. -/
theorem calls_le_geom {B d : ℕ} {t : TrialTree} (ht : Bounded B d t) :
    t.calls ≤ ∑ h ∈ Finset.range (d + 1), B ^ h := by
  induction ht with
  | @leaf d child =>
      simp only [calls, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Finset.sum_range_succ']
      simp
  | @node d m child hm _ ih =>
      simp only [calls]
      have hsum : ∑ p, (child p).calls ≤ m * ∑ h ∈ Finset.range (d + 1), B ^ h := by
        calc ∑ p, (child p).calls ≤ ∑ _p : Fin m, ∑ h ∈ Finset.range (d + 1), B ^ h :=
              Finset.sum_le_sum fun p _ => ih p
          _ = m * ∑ h ∈ Finset.range (d + 1), B ^ h := by simp
      have hgeom : ∑ h ∈ Finset.range (d + 1 + 1), B ^ h =
          1 + B * ∑ h ∈ Finset.range (d + 1), B ^ h := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_succ, mul_comm, add_comm]
      rw [hgeom]
      have := Nat.mul_le_mul_right (∑ h ∈ Finset.range (d + 1), B ^ h) hm
      omega

lemma geom_le_pow (B d : ℕ) : ∑ h ∈ Finset.range (d + 1), B ^ h ≤ (1 + B) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ', pow_succ]
      have h1 : 1 ≤ (1 + B) ^ d := Nat.one_le_pow _ _ (by omega)
      have : ∑ h ∈ Finset.range (d + 1), B ^ (h + 1) = B * ∑ h ∈ Finset.range (d + 1), B ^ h := by
        rw [Finset.mul_sum]; simp [pow_succ, mul_comm]
      rw [this]
      simp only [pow_zero]
      have := Nat.mul_le_mul_left B ih
      nlinarith

/-- **Why the parent can wait (trial tree).**  With at most two layouts and at most `b^3`
children per layout, a direct entrance at level `j ≤ H + 1` spawns at most
`∑_{h=0}^{H+1-j} (2b^3)^h ≤ (1 + 2b^3)^{H+1}` calls. -/
theorem direct_entrance_calls_le {H j : ℕ} {t : TrialTree}
    (ht : Bounded (2 * branch ^ 3) (H + 1 - j) t) :
    t.calls ≤ ∑ h ∈ Finset.range (H + 1 - j + 1), (2 * branch ^ 3) ^ h ∧
    t.calls ≤ (1 + 2 * branch ^ 3) ^ (H + 1) := by
  refine ⟨calls_le_geom ht, ?_⟩
  calc t.calls ≤ ∑ h ∈ Finset.range (H + 1 - j + 1), (2 * branch ^ 3) ^ h := calls_le_geom ht
    _ ≤ (1 + 2 * branch ^ 3) ^ (H + 1 - j) := geom_le_pow _ _
    _ ≤ (1 + 2 * branch ^ 3) ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)

end TrialTree

end TrialTree

/-! ## Section 3.2(b): unspent accounts -/

section UnspentAccounts

open MeasureTheory

/-- A step function on the cake: a finite combination of constant functions on cake intervals. -/
def IsStepFunction (f : ℝ → ℝ) : Prop :=
  ∃ L : List (Set ℝ × ℝ), (∀ p ∈ L, IsCakeInterval p.1) ∧
    ∀ x, f x = (L.map fun p => p.1.indicator (fun _ => p.2) x).sum

lemma measurable_listIndicatorSum (L : List (Set ℝ × ℝ)) (hL : ∀ p ∈ L, IsCakeInterval p.1) :
    Measurable fun x => (L.map fun p => p.1.indicator (fun _ => p.2) x).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Measurable.add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
      exact measurable_const.indicator (hL p List.mem_cons_self).measurableSet

lemma IsStepFunction.measurable {f : ℝ → ℝ} (hf : IsStepFunction f) : Measurable f := by
  obtain ⟨L, hL, hfL⟩ := hf
  have : f = fun x => (L.map fun p => p.1.indicator (fun _ => p.2) x).sum := funext hfL
  rw [this]
  exact measurable_listIndicatorSum L hL

/-- The **unspent account** of a division: fixed physical holdings per title, their matching,
the remaining chart `E`, and step refund functions `g_l` on `E`.  Title `l` is promised the
value `∫_E g_l dv_i` in row `i`. -/
structure UnspentAccount (ι τ : Type) where
  holdings : τ → Set ℝ
  M : ι ≃ τ
  E : Set ℝ
  refund : τ → ℝ → ℝ

variable {ι τ : Type} [Fintype τ]

/-- The residual density `r = 1 - ∑_l g_l`. -/
def UnspentAccount.residual (U : UnspentAccount ι τ) (x : ℝ) : ℝ :=
  1 - ∑ l, U.refund l x

/-- Well-formedness of an unspent account: bundles, disjointness, and nonnegative step refunds
with `∑_l g_l ≤ 1` on `E`. -/
structure UnspentAccount.WellFormed (U : UnspentAccount ι τ) : Prop where
  E_bundle : IsCakeBundle U.E
  holdings_bundle : ∀ l, IsCakeBundle (U.holdings l)
  holdings_disj : Pairwise fun l l' => Disjoint (U.holdings l) (U.holdings l')
  holdings_E : ∀ l, Disjoint (U.holdings l) U.E
  refund_nonneg : ∀ l x, 0 ≤ U.refund l x
  refund_step : ∀ l, IsStepFunction (U.refund l)
  refund_sum_le : ∀ x ∈ U.E, ∑ l, U.refund l x ≤ 1

/-- The promised refund value `∫_E g_l dv` of title `l` in a row with valuation `v`. -/
noncomputable def UnspentAccount.refundVal (U : UnspentAccount ι τ) (v : CakeValuation)
    (l : τ) : ℝ :=
  ∫ x in U.E, U.refund l x ∂v.measure

/-- The effective valuation `U_i = ∫_E r dv_i` of the effective bank in a row. -/
noncomputable def UnspentAccount.effVal (U : UnspentAccount ι τ) (v : CakeValuation) : ℝ :=
  ∫ x in U.E, U.residual x ∂v.measure

lemma UnspentAccount.WellFormed.measurable_residual {U : UnspentAccount ι τ}
    (hU : U.WellFormed) : Measurable U.residual := by
  unfold UnspentAccount.residual
  exact measurable_const.sub (Finset.measurable_sum _ fun l _ => (hU.refund_step l).measurable)

lemma UnspentAccount.WellFormed.residual_nonneg {U : UnspentAccount ι τ} (hU : U.WellFormed)
    {x : ℝ} (hx : x ∈ U.E) : 0 ≤ U.residual x := by
  unfold UnspentAccount.residual
  linarith [hU.refund_sum_le x hx]

lemma UnspentAccount.WellFormed.residual_le_one {U : UnspentAccount ι τ} (hU : U.WellFormed)
    (x : ℝ) : U.residual x ≤ 1 := by
  unfold UnspentAccount.residual
  have : 0 ≤ ∑ l, U.refund l x := Finset.sum_nonneg fun l _ => hU.refund_nonneg l x
  linarith

lemma UnspentAccount.WellFormed.integrableOn_residual {U : UnspentAccount ι τ}
    (hU : U.WellFormed) (v : CakeValuation) : IntegrableOn U.residual U.E v.measure := by
  have hE := hU.E_bundle.measurableSet
  refine Integrable.mono' (integrable_const (1 : ℝ)) hU.measurable_residual.aestronglyMeasurable ?_
  refine (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hU.residual_nonneg hx], hU.residual_le_one x⟩

/-- The effective valuation is nonnegative. -/
lemma UnspentAccount.WellFormed.effVal_nonneg {U : UnspentAccount ι τ} (hU : U.WellFormed)
    (v : CakeValuation) : 0 ≤ U.effVal v :=
  setIntegral_nonneg hU.E_bundle.measurableSet fun _ hx => hU.residual_nonneg hx

/-- The effective valuation is at most the value of the remaining chart. -/
lemma UnspentAccount.WellFormed.effVal_le {U : UnspentAccount ι τ} (hU : U.WellFormed)
    (v : CakeValuation) : U.effVal v ≤ v.val U.E := by
  have hE := hU.E_bundle.measurableSet
  calc U.effVal v ≤ ∫ _ in U.E, (1 : ℝ) ∂v.measure :=
        setIntegral_mono_on (hU.integrableOn_residual v) (integrableOn_const) hE
          fun x _ => hU.residual_le_one x
    _ = v.val U.E := by simp [CakeValuation.val]

/-- A uniform lower bound `ρ` on the residual density gives `U_i ≥ ρ v_i(E)`. -/
lemma UnspentAccount.WellFormed.le_effVal {U : UnspentAccount ι τ} (hU : U.WellFormed)
    (v : CakeValuation) {ρ : ℝ} (hρ : ∀ x ∈ U.E, ρ ≤ U.residual x) :
    ρ * v.val U.E ≤ U.effVal v := by
  have hE := hU.E_bundle.measurableSet
  calc ρ * v.val U.E = ∫ _ in U.E, ρ ∂v.measure := by
        simp [CakeValuation.val, mul_comm]
    _ ≤ U.effVal v :=
        setIntegral_mono_on integrableOn_const (hU.integrableOn_residual v) hE hρ

/-- The titles carrying refunds attached to cut pieces of the account. -/
noncomputable def UnspentAccount.refundTitles [DecidableEq τ] (U : UnspentAccount ι τ) :
    Finset τ := by
  classical
  exact Finset.univ.filter fun l => ∃ x ∈ U.E, U.refund l x ≠ 0

end UnspentAccounts

/-! ## Section 3.2(b): invocations, continuations, and the three verified outcomes -/

section Outcomes

open MeasureTheory

/-- The recorded state of an invocation: the readers supplying each row's measure (a genuine
invocation uses the buyers themselves), the bank, the fixed scores of the holdings, the open
graph and the matching. -/
structure InvState (n : ℕ) (ι τ : Type) where
  rd : ι → Fin n
  bank : Set ℝ
  score : ι → τ → ℝ
  G : BipOpenGraph ι τ
  M : ι ≃ τ

variable {n : ℕ} {ι τ : Type}

/-- The value of a set in row `i`, in the invocation's incoming measure. -/
noncomputable def InvState.rv (V : Fin n → CakeValuation) (s : InvState n ι τ) (i : ι)
    (S : Set ℝ) : ℝ :=
  (V (s.rd i)).val S

/-- The data of a continuation: the positive physical tail, the provisional grants, the restored
score table, the remaining open graph and matching, and the ordered list of certified deletions. -/
structure ContData (ι τ : Type) where
  tail : Set ℝ
  grant : τ → Set ℝ
  score : ι → τ → ℝ
  G : BipOpenGraph ι τ
  M : ι ≃ τ
  dels : List (ι × τ)

/-- The state on which the next invocation runs after a continuation. -/
def ContData.next (c : ContData ι τ) (s : InvState n ι τ) : InvState n ι τ :=
  { rd := s.rd, bank := c.tail, score := c.score, G := c.G, M := c.M }

/-- The state after a list of continuations. -/
def stateAfter : InvState n ι τ → List (ContData ι τ) → InvState n ι τ
  | s, [] => s
  | s, c :: cs => stateAfter (c.next s) cs

@[simp] lemma stateAfter_nil (s : InvState n ι τ) : stateAfter s [] = s := rfl

@[simp] lemma stateAfter_cons (s : InvState n ι τ) (c : ContData ι τ) (cs : List (ContData ι τ)) :
    stateAfter s (c :: cs) = stateAfter (c.next s) cs := rfl

lemma stateAfter_append (s : InvState n ι τ) (cs ds : List (ContData ι τ)) :
    stateAfter s (cs ++ ds) = stateAfter (stateAfter s cs) ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (c.next s)

lemma stateAfter_rd (s : InvState n ι τ) (cs : List (ContData ι τ)) :
    (stateAfter s cs).rd = s.rd := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (c.next s)

/-- A property `Q` holds at every step of a list of continuations. -/
def ChainOK (Q : InvState n ι τ → ContData ι τ → Prop) :
    InvState n ι τ → List (ContData ι τ) → Prop
  | _, [] => True
  | s, c :: cs => Q s c ∧ ChainOK Q (c.next s) cs

@[simp] lemma chainOK_nil (Q : InvState n ι τ → ContData ι τ → Prop) (s : InvState n ι τ) :
    ChainOK Q s [] := trivial

@[simp] lemma chainOK_cons (Q : InvState n ι τ → ContData ι τ → Prop) (s : InvState n ι τ)
    (c : ContData ι τ) (cs : List (ContData ι τ)) :
    ChainOK Q s (c :: cs) ↔ Q s c ∧ ChainOK Q (c.next s) cs := Iff.rfl

lemma chainOK_append {Q : InvState n ι τ → ContData ι τ → Prop} {s : InvState n ι τ}
    {cs ds : List (ContData ι τ)} :
    ChainOK Q s (cs ++ ds) ↔ ChainOK Q s cs ∧ ChainOK Q (stateAfter s cs) ds := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih => simp [ih, and_assoc]

lemma ChainOK.mono {Q Q' : InvState n ι τ → ContData ι τ → Prop} (h : ∀ s c, Q s c → Q' s c) :
    ∀ {s : InvState n ι τ} {cs : List (ContData ι τ)}, ChainOK Q s cs → ChainOK Q' s cs
  | _, [], _ => trivial
  | _, _ :: _, ⟨hq, hcs⟩ => ⟨h _ _ hq, ChainOK.mono h hcs⟩

variable [Fintype τ] [DecidableEq ι] [DecidableEq τ]

/-- **Completion** (Proposition 3.2.1(1)): the grants partition the whole input bank into cake
bundles, and every buyer is matched to an exact open favorite. -/
structure CompletionOK (V : Fin n → CakeValuation) (s : InvState n ι τ) (grant : τ → Set ℝ)
    (M : ι ≃ τ) : Prop where
  grant_bundle : ∀ l, IsCakeBundle (grant l)
  grant_disj : Pairwise fun l l' => Disjoint (grant l) (grant l')
  cover : (⋃ l, grant l) = s.bank
  perfect : s.G.IsPerfectMatching M
  favorite : ∀ i l, (i, l) ∈ s.G.edges →
    s.score i l + s.rv V i (grant l) ≤ s.score i (M i) + s.rv V i (grant (M i))

/-- **Continuation** (Proposition 3.2.1(2)) with renewed tolerance `ret` and lead factor `γ`:
a positive physical tail, grants partitioning the rest of the bank, a perfect matching of the
remaining open graph at the renewed tolerance, and an ordered list of exactly the deleted edges,
each certified by a lead of at least `γ` times (and, in a positive row, strictly more than) the
row's value of the whole remaining tail. -/
structure ContOK (V : Fin n → CakeValuation) (ret γ : ℝ) (s : InvState n ι τ)
    (c : ContData ι τ) : Prop where
  tail_bundle : IsCakeBundle c.tail
  tail_sub : c.tail ⊆ s.bank
  tail_pos : ∀ i, 0 < s.rv V i s.bank → 0 < s.rv V i c.tail
  grant_bundle : ∀ l, IsCakeBundle (c.grant l)
  grant_sub : ∀ l, c.grant l ⊆ s.bank \ c.tail
  grant_disj : Pairwise fun l l' => Disjoint (c.grant l) (c.grant l')
  cover : c.tail ∪ (⋃ l, c.grant l) = s.bank
  score_eq : ∀ i l, c.score i l = s.score i l + s.rv V i (c.grant l)
  G_sub : c.G.edges ⊆ s.G.edges
  perfect : c.G.IsPerfectMatching c.M
  tol : ∀ i, c.G.rowShortfall c.score c.M i ≤ ret * s.rv V i c.tail
  dels_eq : c.dels.toFinset = s.G.edges \ c.G.edges
  lead : ∀ e ∈ c.dels, γ * s.rv V e.1 c.tail ≤ c.score e.1 (c.M e.1) - c.score e.1 e.2
  lead_strict : ∀ e ∈ c.dels, 0 < s.rv V e.1 s.bank →
    s.rv V e.1 c.tail < c.score e.1 (c.M e.1) - c.score e.1 e.2

/-- The three kinds of division. -/
inductive DivisionKind
  | graph
  | null
  | measured

/-- The data of a division: its kind, its unspent account, the feasible matching graph, and for a
measured division the step statistic `Q` with the two separated buyers. -/
structure DivisionData (ι τ : Type) where
  kind : DivisionKind
  acct : UnspentAccount ι τ
  G : BipOpenGraph ι τ
  Q : ℝ → ℝ
  i₁ : ι
  i₂ : ι

/-- The precision base `N = 1000 k`. -/
noncomputable def precBase (k : ℕ) : ℝ := 1000 * (k : ℝ)

/-- The effective score of title `l` in row `i`: the fixed score plus the promised refund. -/
noncomputable def effScore (V : Fin n → CakeValuation) (s : InvState n ι τ)
    (U : UnspentAccount ι τ) (i : ι) (l : τ) : ℝ :=
  s.score i l + U.refundVal (V (s.rd i)) l

/-- The normalized mean of the statistic `Q` in the effective measure `r dv`. -/
noncomputable def effMean (U : UnspentAccount ι τ) (v : CakeValuation) (Q : ℝ → ℝ) : ℝ :=
  (∫ x in U.E, Q x * U.residual x ∂v.measure) / U.effVal v

/-- **Division** (Proposition 3.2.1(3)) with prescribed shortfall factor `tol`, exponents
`cR`, `cGap` and refund allowance `2H + Cref`: the account is well formed and lies in the bank,
the matching has the prescribed shortfall in effective-bank units (an exact favorite in every
null row), the effective density is at least `(1000k)^{-cR}` on `E`, at most `2H + Cref` titles
carry refunds, and the kind-specific evidence holds. -/
structure DivisionOK [Fintype ι] (V : Fin n → CakeValuation) (tol : ℝ) (cR cGap Cref H : ℕ)
    (s : InvState n ι τ) (D : DivisionData ι τ) : Prop where
  wf : D.acct.WellFormed
  E_sub : D.acct.E ⊆ s.bank
  G_sub : D.G.edges ⊆ s.G.edges
  perfect : D.G.IsPerfectMatching D.acct.M
  shortfall : ∀ i, D.G.rowShortfall (effScore V s D.acct) D.acct.M i ≤
    tol * D.acct.effVal (V (s.rd i))
  density : ∀ x ∈ D.acct.E, (precBase (Fintype.card ι))⁻¹ ^ cR ≤ D.acct.residual x
  refunds : D.acct.refundTitles.card ≤ 2 * H + Cref
  evidence :
    match D.kind with
    | .graph => ¬ D.G.toSimpleGraph.Connected ∨
        ∃ e ∈ D.G.edges, ∀ M' ∈ D.G.perfectMatchings, M' e.1 ≠ e.2
    | .null => (∃ i, D.acct.effVal (V (s.rd i)) = 0) ∧ (∃ i, 0 < D.acct.effVal (V (s.rd i)))
    | .measured => IsStepFunction D.Q ∧ (∀ x, 0 ≤ D.Q x ∧ D.Q x ≤ 1) ∧
        0 < D.acct.effVal (V (s.rd D.i₁)) ∧ 0 < D.acct.effVal (V (s.rd D.i₂)) ∧
        (precBase (Fintype.card ι))⁻¹ ^ cGap ≤
          |effMean D.acct (V (s.rd D.i₁)) D.Q - effMean D.acct (V (s.rd D.i₂)) D.Q|

end Outcomes

/-! ## Section F.1: why the final matching still witnesses an early deletion -/

section WitnessChain

open MeasureTheory

variable {n : ℕ} {ι τ : Type} [Fintype τ] [DecidableEq ι] [DecidableEq τ]

/-- Within one continuation, every title's score grows by its grant, which is worth at most the
part of the bank that the continuation spends. -/
lemma ContOK.score_step {V : Fin n → CakeValuation} {ret γ : ℝ} {s : InvState n ι τ}
    {c : ContData ι τ} (h : ContOK V ret γ s c) (i : ι) (l : τ) :
    0 ≤ c.score i l - s.score i l ∧
      c.score i l - s.score i l ≤ s.rv V i s.bank - s.rv V i c.tail := by
  rw [h.score_eq i l]
  refine ⟨by simp only [add_sub_cancel_left]; exact CakeValuation.val_nonneg _ _, ?_⟩
  simp only [add_sub_cancel_left, InvState.rv, CakeValuation.val]
  calc (V (s.rd i)).measure.real (c.grant l) ≤ (V (s.rd i)).measure.real (s.bank \ c.tail) :=
        measureReal_mono (h.grant_sub l)
    _ = (V (s.rd i)).measure.real s.bank - (V (s.rd i)).measure.real c.tail :=
        measureReal_sdiff h.tail_sub h.tail_bundle.measurableSet

lemma ContOK.tail_le {V : Fin n → CakeValuation} {ret γ : ℝ} {s : InvState n ι τ}
    {c : ContData ι τ} (h : ContOK V ret γ s c) (i : ι) :
    s.rv V i c.tail ≤ s.rv V i s.bank :=
  CakeValuation.val_mono _ h.tail_sub

/-- Along a chain of continuations, each score grows by at most the value spent from the
bank, and the tail value decreases. -/
lemma chain_drift {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s cs → ∀ i l,
      s.rv V i (stateAfter s cs).bank ≤ s.rv V i s.bank ∧
      0 ≤ (stateAfter s cs).score i l - s.score i l ∧
      (stateAfter s cs).score i l - s.score i l ≤
        s.rv V i s.bank - s.rv V i (stateAfter s cs).bank
  | [], s, _, i, l => by simp
  | c :: cs, s, ⟨hc, hcs⟩, i, l => by
      obtain ⟨h1, h2, h3⟩ := chain_drift cs (c.next s) hcs i l
      obtain ⟨g1, g2⟩ := hc.score_step i l
      have ht := hc.tail_le i
      simp only [stateAfter_cons]
      change s.rv V i _ ≤ s.rv V i c.tail at h1
      change 0 ≤ _ - c.score i l at h2
      change _ - c.score i l ≤ s.rv V i c.tail - s.rv V i _ at h3
      refine ⟨le_trans h1 ht, by linarith, by linarith⟩

/-- The final state of a nonempty chain of continuations meets the renewed tolerance. -/
lemma chain_final_tol {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (c : ContData ι τ) (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s (c :: cs) → ∀ i x,
      (i, x) ∈ (stateAfter s (c :: cs)).G.edges →
      (stateAfter s (c :: cs)).score i x -
          (stateAfter s (c :: cs)).score i ((stateAfter s (c :: cs)).M i) ≤
        ret * s.rv V i (stateAfter s (c :: cs)).bank
  | c, [], s, ⟨hc, _⟩, i, x, hx => by
      simp only [stateAfter_cons, stateAfter_nil] at hx ⊢
      exact le_trans (BipOpenGraph.sub_le_rowShortfall c.score c.M hx) (hc.tol i)
  | c, d :: cs, s, ⟨_, hcs⟩, i, x, hx => by
      simp only [stateAfter_cons] at hx ⊢
      exact chain_final_tol d cs (c.next s) hcs i x hx

/-- Positivity of a row on the bank persists along a chain of continuations. -/
lemma chain_pos {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s cs → ∀ i,
      0 < s.rv V i s.bank → 0 < s.rv V i (stateAfter s cs).bank
  | [], _, _, _, h => h
  | c :: cs, s, ⟨hc, hcs⟩, i, h => chain_pos cs (c.next s) hcs i (hc.tail_pos i h)

/-- The open graphs shrink along a chain of continuations. -/
lemma chain_G_sub {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s cs → (stateAfter s cs).G.edges ⊆ s.G.edges
  | [], _, _ => le_rfl
  | c :: cs, s, ⟨hc, hcs⟩ => (chain_G_sub cs (c.next s) hcs).trans hc.G_sub

/-- **Witness chain** (Section F.1).  Consider a chain of continuations, each certified with
lead factor `γc ≥ 1` and renewed tolerance `retc` (the child's level), and suppose the final
matching has row shortfall at most `retc` times the final tail value.  Then

* every title still open in row `i` at the start trails the final matched title by at most
  `retc` times the final tail value, and
* every listed deletion `(i, l)` is beaten by the final matched title by at least `γp` times the
  final tail value, and by strictly more than the final tail value in a positive row,

provided `0 ≤ γp ≤ γc - retc` and `retc < γc - 1`.  If the witnessing title was itself retired
later, the argument follows its later witness. -/
theorem chain_witness_lead {V : Fin n → CakeValuation} {retc γc γp : ℝ}
    (hγc : 1 ≤ γc) (hret0 : 0 ≤ retc) (hγp0 : 0 ≤ γp) (hmargin : γp ≤ γc - retc) (hstrict : retc < γc - 1) :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V retc γc s c) s cs → ∀ i,
      (∀ x, (i, x) ∈ (stateAfter s cs).G.edges →
        (stateAfter s cs).score i x - (stateAfter s cs).score i ((stateAfter s cs).M i) ≤
          retc * s.rv V i (stateAfter s cs).bank) →
      (∀ x, (i, x) ∈ s.G.edges →
        -(retc * s.rv V i (stateAfter s cs).bank) ≤
          (stateAfter s cs).score i ((stateAfter s cs).M i) - (stateAfter s cs).score i x) ∧
      (∀ c ∈ cs, ∀ e ∈ c.dels, e.1 = i →
        γp * s.rv V i (stateAfter s cs).bank ≤
          (stateAfter s cs).score i ((stateAfter s cs).M i) - (stateAfter s cs).score i e.2 ∧
        (0 < s.rv V i s.bank → s.rv V i (stateAfter s cs).bank <
          (stateAfter s cs).score i ((stateAfter s cs).M i) - (stateAfter s cs).score i e.2))
  | [], s, _, i, hfin => by
      refine ⟨fun x hx => ?_, fun c hc => absurd hc (List.not_mem_nil)⟩
      have := hfin x hx
      simp only [stateAfter_nil] at this ⊢
      linarith
  | c :: cs, s, ⟨hc, hcs⟩, i, hfin => by
      -- the suffix starting at `c.next s`
      have ih := chain_witness_lead hγc hret0 hγp0 hmargin hstrict cs (c.next s) hcs i hfin
      obtain ⟨ihReach, ihDel⟩ := ih
      set f := stateAfter (c.next s) cs with hf
      have hrv : ∀ S, (c.next s).rv V i S = s.rv V i S := fun _ => rfl
      simp only [hrv] at ihReach ihDel
      have hfE : 0 ≤ s.rv V i f.bank := CakeValuation.val_nonneg _ _
      -- drift of the scores after `c`
      have hdrift := chain_drift cs (c.next s) hcs i
      simp only [hrv] at hdrift
      -- the lead bound for a deletion of `c` in row `i`
      have hfirst : ∀ e ∈ c.dels, e.1 = i →
          γp * s.rv V i f.bank ≤ f.score i (f.M i) - f.score i e.2 ∧
          (0 < s.rv V i s.bank → s.rv V i f.bank < f.score i (f.M i) - f.score i e.2) := by
        intro e he hei
        obtain ⟨e1, l⟩ := e
        simp only at hei
        subst hei
        set w := c.M e1 with hw
        have hwopen : (e1, w) ∈ c.G.edges := hc.perfect e1
        have hreach := ihReach w hwopen
        obtain ⟨hEf, hw0, _⟩ := hdrift w
        obtain ⟨_, _, hl1⟩ := hdrift l
        change s.rv V e1 f.bank ≤ s.rv V e1 c.tail at hEf
        change 0 ≤ f.score e1 w - c.score e1 w at hw0
        change f.score e1 l - c.score e1 l ≤ s.rv V e1 c.tail - s.rv V e1 f.bank at hl1
        have hlead := hc.lead (e1, l) he
        simp only at hlead
        rw [← hw] at hlead
        constructor
        · have h1 : (γc - 1) * s.rv V e1 f.bank ≤ (γc - 1) * s.rv V e1 c.tail :=
            mul_le_mul_of_nonneg_left hEf (by linarith)
          nlinarith
        · intro hpos
          have hstr := hc.lead_strict (e1, l) he hpos
          simp only at hstr
          rw [← hw] at hstr
          have hkey : retc * s.rv V e1 f.bank <
              c.score e1 w - c.score e1 l - s.rv V e1 c.tail := by
            rcases (eq_or_lt_of_le hfE) with h0 | h0
            · rw [← h0]; linarith
            · have h1 : (γc - 1) * s.rv V e1 f.bank ≤ (γc - 1) * s.rv V e1 c.tail :=
                mul_le_mul_of_nonneg_left hEf (by linarith)
              have h2 : retc * s.rv V e1 f.bank < (γc - 1) * s.rv V e1 f.bank :=
                mul_lt_mul_of_pos_right hstrict h0
              linarith
          linarith
      refine ⟨fun x hx => ?_, fun c' hc' e he hei => ?_⟩
      · by_cases hxc : (i, x) ∈ c.G.edges
        · exact ihReach x hxc
        · have hdel : (i, x) ∈ c.dels := by
            have : (i, x) ∈ c.dels.toFinset := by
              rw [hc.dels_eq]; exact Finset.mem_sdiff.mpr ⟨hx, hxc⟩
            exact List.mem_toFinset.mp this
          have := (hfirst (i, x) hdel rfl).1
          have : 0 ≤ γp * s.rv V i f.bank := mul_nonneg hγp0 hfE
          have : 0 ≤ retc * s.rv V i f.bank := mul_nonneg hret0 hfE
          simp only [stateAfter_cons]
          linarith
      · simp only [stateAfter_cons]
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hfirst e he hei
        · refine ⟨(ihDel c' hc' e he hei).1, fun hpos => (ihDel c' hc' e he hei).2 ?_⟩
          exact hc.tail_pos i hpos

end WitnessChain

/-! ## Section 3.4(c): certificates that a continuation deleted an edge -/

section DeletionCertificates

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- The local payments of Section 3.4(c), from the old graph `G` to the new graph `G'` of a
level-`j` invocation: a batch closes a nonempty set of edges; a private-price payment closes
edges of reciprocal-degree weight more than `1/8` (Lemma D.1); a pendant payment closes a buyer's
last heavy incidence; a payment changes the heavy structure at level `j`; a payment decreases a
potential `Φ` that depends only on the graph; or a last-scale payment halves a title's degree
(Section C.4). -/
inductive LocalPayment (K j : ℕ) (G G' : BipOpenGraph ι τ) : Prop
  | batch (S : Finset (ι × τ)) : S.Nonempty → S ⊆ G.edges \ G'.edges → LocalPayment K j G G'
  | privatePrice (S : Finset (ι × τ)) : S ⊆ G.edges \ G'.edges →
      (1 : ℝ) / 8 < ∑ e ∈ S, G.edgeWeight e → LocalPayment K j G G'
  | pendant (i : ι) (l : τ) : (i, l) ∈ G.edges → (i, l) ∉ G'.edges → LocalPayment K j G G'
  | heavyChange : heavyStructure G' (heavyCut K j) (retainCut K j) ≠
      heavyStructure G (heavyCut K j) (retainCut K j) → LocalPayment K j G G'
  | potentialDrop (Φ : BipOpenGraph ι τ → ℝ) : Φ G' < Φ G → LocalPayment K j G G'
  | degreeHalving (l : τ) : 1 ≤ G.titleDeg l → 2 * G'.titleDeg l ≤ G.titleDeg l →
      LocalPayment K j G G'

/-- Every local payment changes the graph.  In particular `Φ` cannot fall on an unchanged
graph. -/
theorem LocalPayment.ne {K j : ℕ} {G G' : BipOpenGraph ι τ} (h : LocalPayment K j G G') :
    G' ≠ G := by
  rintro rfl
  cases h with
  | batch S hS hsub =>
      obtain ⟨e, he⟩ := hS
      have := Finset.mem_sdiff.mp (hsub he)
      exact this.2 this.1
  | privatePrice S hsub hw =>
      have hS : S.Nonempty := by
        by_contra hS
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        simp at hw
        linarith
      obtain ⟨e, he⟩ := hS
      have := Finset.mem_sdiff.mp (hsub he)
      exact this.2 this.1
  | pendant i l h1 h2 => exact h2 h1
  | heavyChange h => exact h rfl
  | potentialDrop Φ h => exact lt_irrefl _ h
  | degreeHalving l h1 h2 => omega

/-- A certificate that a level-`j` continuation from `G` to `G'` deleted edges: either a local
payment, or a retained list of `m` child continuations at level `j + 1` (each certified in turn)
of length `b^3` or ending in a stopping event of the current trial. -/
inductive DelCert (K H : ℕ) : ℕ → BipOpenGraph ι τ → BipOpenGraph ι τ → Prop
  | pay {j : ℕ} {G G' : BipOpenGraph ι τ} :
      G'.edges ⊆ G.edges → LocalPayment K j G G' → DelCert K H j G G'
  | list {j : ℕ} {G G' : BipOpenGraph ι τ} (m : ℕ) (Gs : ℕ → BipOpenGraph ι τ) :
      Gs 0 = G → Gs m = G' → (∀ p, p < m → DelCert K H (j + 1) (Gs p) (Gs (p + 1))) →
      (m = branch ^ 3 ∨ StopEvent K H j G G') → DelCert K H j G G'

/-- **Every verified continuation deletes an edge** (Section 3.4(c)), by induction from the last
level: local payments change the graph, a stopping event requires an edge loss, and a full list
consists of `b^3 ≥ 1` continuations at the next level, each of which deletes an edge. -/
theorem DelCert.ssubset {K H : ℕ} (hK : 1 ≤ K) {j : ℕ} {G G' : BipOpenGraph ι τ}
    (h : DelCert K H j G G') : G'.edges ⊂ G.edges := by
  induction h with
  | pay hsub hpay => exact ssubset_of_ne hsub hpay.ne
  | @list j G G' m Gs h0 hm _ hstop ih =>
      subst h0; subst hm
      have hchain : ∀ q, q ≤ m → (Gs q).edges ⊆ (Gs 0).edges ∧
          (0 < q → (Gs q).edges ⊂ (Gs 0).edges) := by
        intro q
        induction q with
        | zero => intro _; exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
        | succ q ihq =>
            intro hq
            have hstep := ih q (by omega)
            have hprev := (ihq (by omega)).1
            exact ⟨hstep.subset.trans hprev, fun _ => Finset.ssubset_of_ssubset_of_subset hstep hprev⟩
      rcases hstop with hlen | hev
      · exact (hchain m le_rfl).2 (by rw [hlen]; unfold branch; norm_num)
      · have hsub := (hchain m le_rfl).1
        have hlt := stopEvent_deletes_edge hK hsub hev
        refine ssubset_of_ne hsub fun heq => ?_
        rw [heq] at hlt
        exact lt_irrefl _ hlt

theorem DelCert.numEdges_lt {K H : ℕ} (hK : 1 ≤ K) {j : ℕ} {G G' : BipOpenGraph ι τ}
    (h : DelCert K H j G G') : G'.numEdges < G.numEdges :=
  Finset.card_lt_card (h.ssubset hK)

end DeletionCertificates

/-! ## Section 3.2: the schedule of tolerances and the verified outcomes at each level -/

section VerifiedOutcomes

/-- The parameters of one phase: the population size `K` at the phase entrance, the number `H` of
dense levels, the entrance tolerances `ent j`, the renewed tolerances `ret j` of continuations,
the lead factors `γ j` of certified deletions, the prescribed division shortfalls `divTol j`, and
the exponents `cR`, `cGap` and the refund allowance `Cref` of Proposition 3.2.1(3). -/
structure Schedule where
  K : ℕ
  H : ℕ
  ent : ℕ → ℝ
  ret : ℕ → ℝ
  γ : ℕ → ℝ
  divTol : ℕ → ℝ
  cR : ℕ
  cGap : ℕ
  Cref : ℕ

/-- The conditions of the tolerance schedule of Section G.2 that the witness chain uses. -/
structure Schedule.Valid (P : Schedule) : Prop where
  K_pos : 1 ≤ P.K
  ret_nonneg : ∀ j, 0 ≤ P.ret j
  ret_le_ent : ∀ j, P.ret j ≤ P.ent j
  γ_ge_one : ∀ j, 1 ≤ P.γ j
  margin : ∀ j, P.γ j ≤ P.γ (j + 1) - P.ret (j + 1)
  strict : ∀ j, P.ret (j + 1) < P.γ (j + 1) - 1

/-- The lead factors `γ_j = 12 + j/(H+2)` of Section F.1 with renewed tolerances at most
`1/(H+2)` form a valid schedule. -/
theorem schedule_valid_of_gamma (K H : ℕ) (hK : 1 ≤ K) (ent ret divTol : ℕ → ℝ)
    (cR cGap Cref : ℕ) (hret0 : ∀ j, 0 ≤ ret j) (hret : ∀ j, ret j ≤ 1 / ((H : ℝ) + 2))
    (hent : ∀ j, ret j ≤ ent j) :
    Schedule.Valid
      { K := K, H := H, ent := ent, ret := ret, γ := fun j => 12 + (j : ℝ) / ((H : ℝ) + 2),
        divTol := divTol, cR := cR, cGap := cGap, Cref := Cref } := by
  have hH : (0 : ℝ) < (H : ℝ) + 2 := by positivity
  refine ⟨hK, hret0, hent, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have : 0 ≤ (j : ℝ) / ((H : ℝ) + 2) := by positivity
    simp only; linarith
  · simp only
    have h1 := hret (j + 1)
    have : ((j + 1 : ℕ) : ℝ) / ((H : ℝ) + 2) = (j : ℝ) / ((H : ℝ) + 2) + 1 / ((H : ℝ) + 2) := by
      push_cast; field_simp
    linarith
  · simp only
    have h1 := hret (j + 1)
    have h2 : 1 / ((H : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hH]; linarith
    have : 0 ≤ ((j + 1 : ℕ) : ℝ) / ((H : ℝ) + 2) := by positivity
    linarith

/-- Every lead factor above the first level exceeds one, so a certified lead of `γ_j v_i(E)` is
strictly more than `v_i(E)` whenever `v_i(E) > 0`. -/
lemma Schedule.Valid.one_lt_γ {P : Schedule} (hP : P.Valid) {j : ℕ} (hj : 1 ≤ j) : 1 < P.γ j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have := hP.strict j'
  have := hP.ret_nonneg (j' + 1)
  linarith

variable {n : ℕ} {ι τ : Type}

/-- The three outcomes of an invocation. -/
inductive Outcome (ι τ : Type)
  | completion (grant : τ → Set ℝ) (M : ι ≃ τ)
  | continuation (c : ContData ι τ)
  | division (D : DivisionData ι τ)

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- A chain of verified child continuations at level `j`, each with its deletion certificate. -/
def ChildChainOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) :
    InvState n ι τ → List (ContData ι τ) → Prop :=
  ChainOK fun s c => ContOK V (P.ret j) (P.γ j) s c ∧ DelCert P.K P.H j s.G c.G

/-- **The dense stopping-list dichotomy** of Proposition 3.2.1: a dense continuation either
certifies a local payment, or keeps one layout's entire list of child continuations, whose
length is `b^3` or whose final graph satisfies one of the current trial's stopping conditions. -/
def DenseCert (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ)
    (c : ContData ι τ) : Prop :=
  LocalPayment P.K j s.G c.G ∨
  ∃ (s₀ : InvState n ι τ) (cs : List (ContData ι τ)), s₀.G = s.G ∧
    ChildChainOK V P (j + 1) s₀ cs ∧ (stateAfter s₀ cs).G = c.G ∧
    (cs.length = branch ^ 3 ∨ StopEvent P.K P.H j s.G c.G)

/-- **The verified outcomes of Proposition 3.2.1** at level `j`, with respect to the incoming
measures of the invocation `s`. -/
def Verified (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ) :
    Outcome ι τ → Prop
  | .completion g M => CompletionOK V s g M
  | .continuation c => ContOK V (P.ret j) (P.γ j) s c ∧ DelCert P.K P.H j s.G c.G ∧
      (j ≤ P.H → DenseCert V P j s c)
  | .division D => DivisionOK V (P.divTol j) P.cR P.cGap P.Cref P.H s D

/-- An outcome certified by a local test at level `j` (a completion, a division, or a
continuation paid by a local payment). -/
def LocalOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ) :
    Outcome ι τ → Prop
  | .completion g M => CompletionOK V s g M
  | .continuation c => ContOK V (P.ret j) (P.γ j) s c ∧ LocalPayment P.K j s.G c.G
  | .division D => DivisionOK V (P.divTol j) P.cR P.cGap P.Cref P.H s D

theorem LocalOK.verified {V : Fin n → CakeValuation} {P : Schedule} {j : ℕ}
    {s : InvState n ι τ} : ∀ {o : Outcome ι τ}, LocalOK V P j s o → Verified V P j s o
  | .completion _ _, h => h
  | .continuation _, ⟨hc, hpay⟩ => ⟨hc, .pay hc.G_sub hpay, fun _ => Or.inl hpay⟩
  | .division _, h => h

/-- The tolerance part of an entrance at level `j`. -/
structure TolOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ) :
    Prop where
  bank_bundle : IsCakeBundle s.bank
  perfect : s.G.IsPerfectMatching s.M
  tol : ∀ i, s.G.rowShortfall s.score s.M i ≤ P.ent j * s.rv V i s.bank

/-- An entrance at level `j`: the recorded bank, open graph and fixed holdings with an entrance
matching at the required tolerance; at a dense level the graph has more than `500 A_j` edges. -/
structure EntranceOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ) :
    Prop extends TolOK V P j s where
  dense : j ≤ P.H → 500 * budgetA P.K j < s.G.numEdges

/-- **Every verified continuation deletes at least one edge** (Section 3.4(c)). -/
theorem verified_continuation_deletes_edge {V : Fin n → CakeValuation} {P : Schedule}
    (hK : 1 ≤ P.K) {j : ℕ} {s : InvState n ι τ} {c : ContData ι τ}
    (h : Verified V P j s (.continuation c)) : c.G.numEdges < s.G.numEdges :=
  h.2.1.numEdges_lt hK

omit [Fintype ι] in
/-- A verified continuation is a valid entrance for the next invocation at the same level,
provided its graph still has more than `500 A_j` edges at a dense level. -/
lemma ContOK.entranceOK_next {V : Fin n → CakeValuation} {P : Schedule} (hP : P.Valid)
    {j : ℕ} {s : InvState n ι τ} {c : ContData ι τ} (hc : ContOK V (P.ret j) (P.γ j) s c)
    (hdense : j ≤ P.H → 500 * budgetA P.K j < c.G.numEdges) :
    EntranceOK V P j (c.next s) where
  bank_bundle := hc.tail_bundle
  perfect := hc.perfect
  tol i := by
    have h1 := hc.tol i
    have h2 : 0 ≤ s.rv V i c.tail := CakeValuation.val_nonneg _ _
    have h3 : P.ret j * s.rv V i c.tail ≤ P.ent j * s.rv V i c.tail :=
      mul_le_mul_of_nonneg_right (hP.ret_le_ent j) h2
    exact le_trans h1 h3
  dense := hdense

/-- The witness-lead property of a list of continuations from `s₀`: in the final state, every
row's matched title leads every rival deleted anywhere in the list by at least `γ` times her value
of the final tail, and by strictly more than that value in a positive row. -/
def ListLead (V : Fin n → CakeValuation) (γ : ℝ) (s₀ : InvState n ι τ)
    (cs : List (ContData ι τ)) : Prop :=
  ∀ c ∈ cs, ∀ e ∈ c.dels,
    γ * s₀.rv V e.1 (stateAfter s₀ cs).bank ≤
      (stateAfter s₀ cs).score e.1 ((stateAfter s₀ cs).M e.1) - (stateAfter s₀ cs).score e.1 e.2 ∧
    (0 < s₀.rv V e.1 s₀.bank → s₀.rv V e.1 (stateAfter s₀ cs).bank <
      (stateAfter s₀ cs).score e.1 ((stateAfter s₀ cs).M e.1) - (stateAfter s₀ cs).score e.1 e.2)

/-- **Witness-lead preservation across sequential continuations** (Sections F.1 and 3.2(b)).
In a list of child continuations at level `j + 1`, the final matched title of each row leads every
rival deleted anywhere in the list by at least `γ_j` times her value of the final tail, and by
strictly more than that value in a positive row. -/
theorem listLead_of_chain {V : Fin n → CakeValuation} {P : Schedule} (hP : P.Valid) {j : ℕ}
    {s₀ : InvState n ι τ} {cs : List (ContData ι τ)} (h : ChildChainOK V P (j + 1) s₀ cs) :
    ListLead V (P.γ j) s₀ cs := by
  have hch : ChainOK (fun s c => ContOK V (P.ret (j + 1)) (P.γ (j + 1)) s c) s₀ cs :=
    ChainOK.mono (fun _ _ h => h.1) h
  intro c hc e he
  cases cs with
  | nil => exact absurd hc List.not_mem_nil
  | cons c₀ cs' =>
      have hfin := chain_final_tol c₀ cs' s₀ hch e.1
      have hγp : 0 ≤ P.γ j := le_trans zero_le_one (hP.γ_ge_one j)
      exact (chain_witness_lead (hP.γ_ge_one (j + 1)) (hP.ret_nonneg (j + 1)) hγp
        (hP.margin j) (hP.strict j) _ s₀ hch e.1 hfin).2 c hc e he rfl

end VerifiedOutcomes

/-! ## Section 3.2(a), steps 1–6: the protocol at each level -/

section Protocol

variable {n : ℕ} {ι τ : Type}

/-- The result of the preliminary steps 1–3 of a dense trial: an immediate outcome from a
preliminary test, or two layouts given by the child's entrance state on each working slot. -/
inductive Prelim (n : ℕ) (ι τ : Type)
  | immediate (o : Outcome ι τ)
  | layouts (s₁ s₂ : InvState n ι τ)

/-- The record of one layout: its ordered list of child continuations, and the completion or
division that ended it, if any. -/
structure LayoutRec (ι τ : Type) where
  conts : List (ContData ι τ)
  last : Option (Outcome ι τ)

/-- The handlers that the recursion of Proposition 3.2.1 composes: the last-scale invocation of
Lemma C.5, the preliminary steps 1–3 of a dense trial (Sections F.2 and G.1), and the audit of
step 5 with the reserve settlement of Sections F.5, G.3 and G.4. -/
structure Handlers (n : ℕ) (ι τ : Type) where
  last : InvState n ι τ → RWTree n (Outcome ι τ)
  prelim : ℕ → InvState n ι τ → RWTree n (Prelim n ι τ)
  audit : ℕ → InvState n ι τ → InvState n ι τ → InvState n ι τ → LayoutRec ι τ →
    LayoutRec ι τ → RWTree n (Outcome ι τ)

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

open Classical in
/-- **Step 4 at a dense level `j`**: run successive children in the working slot.  A completion
or division ends the layout immediately.  After a continuation, keep the child's record and apply
the local stopping rule against the trial's entrance graph `Gent`; if the rule does not stop the
layout, run the next child on the returned tail.  The fuel is the cap `b^3`. -/
noncomputable def runLayout (P : Schedule) (j : ℕ) (Gent : BipOpenGraph ι τ)
    (child : InvState n ι τ → RWTree n (Outcome ι τ)) :
    ℕ → InvState n ι τ → List (ContData ι τ) → RWTree n (LayoutRec ι τ)
  | 0, _, acc => .pure ⟨acc, none⟩
  | fuel + 1, s, acc => (child s).bind fun o =>
      match o with
      | .continuation c =>
          if StopRule P.K P.H j Gent c.G (acc.length + 1) then .pure ⟨acc ++ [c], none⟩
          else runLayout P j Gent child fuel (c.next s) (acc ++ [c])
      | .completion g M => .pure ⟨acc, some (.completion g M)⟩
      | .division D => .pure ⟨acc, some (.division D)⟩

/-- A dense trial at level `j`: the preliminary steps, the two layouts from the saved entrance,
and the audit of both stopped layouts. -/
noncomputable def denseTrial (Hd : Handlers n ι τ) (P : Schedule) (j : ℕ)
    (child : InvState n ι τ → RWTree n (Outcome ι τ)) (s : InvState n ι τ) :
    RWTree n (Outcome ι τ) :=
  (Hd.prelim j s).bind fun pre =>
    match pre with
    | .immediate o => .pure o
    | .layouts s₁ s₂ =>
        (runLayout P j s.G child (branch ^ 3) s₁ []).bind fun r₁ =>
          (runLayout P j s.G child (branch ^ 3) s₂ []).bind fun r₂ =>
            Hd.audit j s s₁ s₂ r₁ r₂

/-- The protocol `m` levels above the last one, i.e., at level `H + 1 - m`.  Enclosed calls go
one level deeper. -/
noncomputable def protocolAt (Hd : Handlers n ι τ) (P : Schedule) :
    ℕ → InvState n ι τ → RWTree n (Outcome ι τ)
  | 0 => Hd.last
  | m + 1 => denseTrial Hd P (P.H - m) (protocolAt Hd P m)

/-- The query budget of `protocolAt`: the preliminary steps, `b^3` children in each of the two
layouts, and the audit. -/
def budgetAt (qLast qPre qAudit : ℕ) : ℕ → ℕ
  | 0 => qLast
  | m + 1 => qPre + (branch ^ 3 * budgetAt qLast qPre qAudit m +
      (branch ^ 3 * budgetAt qLast qPre qAudit m + qAudit))

/-- How a layout ended: a list of length `b^3` or with a stopping event of the trial, or a
verified completion or division of the last child. -/
def LayoutEnd (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (Gent : BipOpenGraph ι τ)
    (s₀ : InvState n ι τ) (r : LayoutRec ι τ) : Prop :=
  match r.last with
  | none => r.conts.length = branch ^ 3 ∨ StopEvent P.K P.H j Gent (stateAfter s₀ r.conts).G
  | some o => Verified V P (j + 1) (stateAfter s₀ r.conts) o ∧ ∀ c, o ≠ .continuation c

/-- What a stopped layout certifies to the audit: a chain of verified child continuations with
their deletion certificates, at most `b^3` of them, the way the layout ended, and the
witness-lead property of the whole list. -/
structure LayoutOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ)
    (Gent : BipOpenGraph ι τ) (s₀ : InvState n ι τ) (r : LayoutRec ι τ) : Prop where
  chain : ChildChainOK V P (j + 1) s₀ r.conts
  len : r.conts.length ≤ branch ^ 3
  stop : LayoutEnd V P j Gent s₀ r
  lead : ListLead V (P.γ j) s₀ r.conts

/-- The guarantee of the preliminary steps: an immediate locally certified outcome, or two child
entrance states at the child's entrance tolerance on the saved entrance graph. -/
def PrelimOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s : InvState n ι τ) :
    Prelim n ι τ → Prop
  | .immediate o => LocalOK V P j s o
  | .layouts s₁ s₂ => TolOK V P (j + 1) s₁ ∧ TolOK V P (j + 1) s₂ ∧ s₁.G = s.G ∧ s₂.G = s.G

/-- A continuation that keeps one layout's entire list of child continuations: it is verified in
the incoming measures, and it preserves the graph on which that layout stopped. -/
def KeptList (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s s₁ s₂ : InvState n ι τ)
    (r₁ r₂ : LayoutRec ι τ) : Outcome ι τ → Prop
  | .continuation c => ContOK V (P.ret j) (P.γ j) s c ∧
      ((r₁.last = none ∧ c.G = (stateAfter s₁ r₁.conts).G) ∨
        (r₂.last = none ∧ c.G = (stateAfter s₂ r₂.conts).G))
  | _ => False

/-- The guarantee of the audit of step 5: a locally certified outcome on physical cake at this
scale, or a continuation that keeps one layout's list. -/
def AuditOK (V : Fin n → CakeValuation) (P : Schedule) (j : ℕ) (s s₁ s₂ : InvState n ι τ)
    (r₁ r₂ : LayoutRec ι τ) (o : Outcome ι τ) : Prop :=
  LocalOK V P j s o ∨ KeptList V P j s s₁ s₂ r₁ r₂ o

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
lemma chainOK_getElem {Q : InvState n ι τ → ContData ι τ → Prop} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ), ChainOK Q s cs →
      ∀ (p : ℕ) (hp : p < cs.length), Q (stateAfter s (cs.take p)) cs[p]
  | [], _, _, p, hp => absurd hp (by simp)
  | c :: cs, s, ⟨hc, _⟩, 0, _ => by simpa using hc
  | c :: cs, s, ⟨_, hcs⟩, p + 1, hp => by
      simpa using chainOK_getElem cs (c.next s) hcs p (by simpa using hp)

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
lemma stateAfter_take_succ :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ) (p : ℕ) (hp : p < cs.length),
      stateAfter s (cs.take (p + 1)) = cs[p].next (stateAfter s (cs.take p))
  | [], _, p, hp => absurd hp (by simp)
  | _ :: _, _, 0, _ => rfl
  | c :: cs, s, p + 1, hp => by
      simpa using stateAfter_take_succ cs (c.next s) p (by simpa using hp)

/-- A retained list of child continuations at level `j + 1`, of length `b^3` or ending in a
stopping event of the trial, certifies that the level-`j` continuation deleted edges. -/
theorem delCert_of_childChain {V : Fin n → CakeValuation} {P : Schedule} {j : ℕ}
    {s₀ : InvState n ι τ} {cs : List (ContData ι τ)} (h : ChildChainOK V P (j + 1) s₀ cs)
    (hdich : cs.length = branch ^ 3 ∨ StopEvent P.K P.H j s₀.G (stateAfter s₀ cs).G) :
    DelCert P.K P.H j s₀.G (stateAfter s₀ cs).G := by
  refine DelCert.list cs.length (fun p => (stateAfter s₀ (cs.take p)).G) (by simp) (by simp)
    (fun p hp => ?_) hdich
  have := (chainOK_getElem cs s₀ h p hp).2
  rw [stateAfter_take_succ cs s₀ p hp]
  exact this

/-- **Stopping-condition preservation.**  If the audit keeps one layout's list of continuations,
it preserves the graph on which the layout stopped, so a list shorter than `b^3` still certifies
the change that ended the layout in step 4.  Hence the kept continuation is verified, with its
deletion certificate and the dense dichotomy. -/
theorem verified_of_keptList {V : Fin n → CakeValuation} {P : Schedule} {j : ℕ}
    {s sₐ : InvState n ι τ} {r : LayoutRec ι τ} {c : ContData ι τ}
    (hr : LayoutOK V P j s.G sₐ r) (hG : sₐ.G = s.G) (hlast : r.last = none)
    (hcG : c.G = (stateAfter sₐ r.conts).G) (hc : ContOK V (P.ret j) (P.γ j) s c) :
    Verified V P j s (.continuation c) := by
  have hstop : r.conts.length = branch ^ 3 ∨
      StopEvent P.K P.H j s.G (stateAfter sₐ r.conts).G := by
    have := hr.stop
    unfold LayoutEnd at this
    rw [hlast] at this
    exact this
  have hdel := delCert_of_childChain hr.chain (by rw [hG]; exact hstop)
  rw [hG, ← hcG] at hdel
  refine ⟨hc, hdel, fun _ => Or.inr ⟨sₐ, r.conts, hG, hr.chain, hcG.symm, ?_⟩⟩
  rw [hcG]
  exact hstop

/-- **The layout loop** (step 4 and the inductive loop over up to `b^3` sequential child calls).
If every child call at level `j + 1` returns a verified outcome from a valid entrance, then a
layout started from a valid child entrance returns a chain of verified child continuations of
length at most `b^3`, ending with a completion or division of the last child, with `b^3`
children, or with a stopping event of the trial.  Each returned continuation is a valid entrance
for the next child: the renewed tolerance fits the entrance tolerance, and the parent did not
stop, so the graph still has more than `500 A_j ≥ 500 A_{j+1}` edges. -/
theorem runLayout_spec {V : Fin n → CakeValuation} {P : Schedule} (hP : P.Valid) {j : ℕ}
    {Gent : BipOpenGraph ι τ} (hent : 500 * budgetA P.K j < Gent.numEdges)
    {child : InvState n ι τ → RWTree n (Outcome ι τ)} {q : ℕ}
    (hchild : ∀ s', EntranceOK V P (j + 1) s' →
      RWTree.Spec V (Verified V P (j + 1) s') q (child s'))
    (s₀ : InvState n ι τ) :
    ∀ (f : ℕ) (s : InvState n ι τ) (acc : List (ContData ι τ)),
      acc.length + f = branch ^ 3 → ChildChainOK V P (j + 1) s₀ acc →
      stateAfter s₀ acc = s → EntranceOK V P (j + 1) s →
      RWTree.Spec V (fun r => ChildChainOK V P (j + 1) s₀ r.conts ∧
          r.conts.length ≤ branch ^ 3 ∧ LayoutEnd V P j Gent s₀ r)
        (f * q) (runLayout P j Gent child f s acc) := by
  intro f
  induction f with
  | zero =>
      intro s acc hlen hch _ _
      exact .pure ⟨hch, by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
  | succ f ih =>
      intro s acc hlen hch hst hE
      rw [show (f + 1) * q = q + f * q by ring]
      refine RWTree.Spec.bind (hchild s hE) fun o ho => ?_
      cases o with
      | completion g M =>
          refine .pure ⟨hch, by dsimp only; omega, ?_⟩
          show Verified V P (j + 1) (stateAfter s₀ acc) (.completion g M) ∧ _
          rw [hst]
          exact ⟨ho, fun c h => by cases h⟩
      | division D =>
          refine .pure ⟨hch, by dsimp only; omega, ?_⟩
          show Verified V P (j + 1) (stateAfter s₀ acc) (.division D) ∧ _
          rw [hst]
          exact ⟨ho, fun c h => by cases h⟩
      | continuation c =>
          obtain ⟨hc, hdel, _⟩ := ho
          have hch' : ChildChainOK V P (j + 1) s₀ (acc ++ [c]) := by
            unfold ChildChainOK at hch ⊢
            rw [chainOK_append]
            refine ⟨hch, ?_⟩
            rw [hst]
            exact ⟨⟨hc, hdel⟩, trivial⟩
          have hst' : stateAfter s₀ (acc ++ [c]) = c.next s := by
            rw [stateAfter_append, hst]; rfl
          by_cases hstop : StopRule P.K P.H j Gent c.G (acc.length + 1)
          · dsimp only
            rw [ite_eq_left hstop]
            refine .pure ⟨hch', by simp; omega, ?_⟩
            show (acc ++ [c]).length = branch ^ 3 ∨
              StopEvent P.K P.H j Gent (stateAfter s₀ (acc ++ [c])).G
            rw [hst']
            by_cases hfull : acc.length + 1 = branch ^ 3
            · left; simpa using hfull
            · right
              exact stopEvent_of_stopRule hstop (by omega) hent
          · dsimp only
            rw [ite_eq_right hstop]
            have hdense : j + 1 ≤ P.H → 500 * budgetA P.K (j + 1) < c.G.numEdges := by
              intro _
              have h1 := not_stopRule_edges hstop
              have h2 : budgetA P.K (j + 1) ≤ budgetA P.K j := budgetA_anti (Nat.le_succ j)
              linarith
            exact (ih (c.next s) (acc ++ [c]) (by simp; omega) hch' hst'
              (hc.entranceOK_next hP hdense)).mono_budget le_rfl

/-- **One dense trial** (steps 1–6 at a dense level `1 ≤ j ≤ H`).  Given verified child calls at
level `j + 1`, the preliminary steps, both layouts and the audit return a verified outcome at
level `j`. -/
theorem denseTrial_spec {V : Fin n → CakeValuation} {P : Schedule} (hP : P.Valid)
    (Hd : Handlers n ι τ) {j : ℕ} (hjH : j ≤ P.H)
    {child : InvState n ι τ → RWTree n (Outcome ι τ)} {q qPre qAudit : ℕ}
    (hchild : ∀ s', EntranceOK V P (j + 1) s' →
      RWTree.Spec V (Verified V P (j + 1) s') q (child s'))
    (hPre : ∀ s, EntranceOK V P j s → RWTree.Spec V (PrelimOK V P j s) qPre (Hd.prelim j s))
    (hAudit : ∀ s s₁ s₂ r₁ r₂, EntranceOK V P j s → s₁.G = s.G → s₂.G = s.G →
      LayoutOK V P j s.G s₁ r₁ → LayoutOK V P j s.G s₂ r₂ →
      RWTree.Spec V (AuditOK V P j s s₁ s₂ r₁ r₂) qAudit (Hd.audit j s s₁ s₂ r₁ r₂))
    (s : InvState n ι τ) (hs : EntranceOK V P j s) :
    RWTree.Spec V (Verified V P j s) (qPre + (branch ^ 3 * q + (branch ^ 3 * q + qAudit)))
      (denseTrial Hd P j child s) := by
  unfold denseTrial
  refine RWTree.Spec.bind (hPre s hs) fun pre hpre => ?_
  cases pre with
  | immediate o => exact .pure (LocalOK.verified hpre)
  | layouts s₁ s₂ =>
      obtain ⟨ht₁, ht₂, hg₁, hg₂⟩ := hpre
      have hentG : 500 * budgetA P.K j < s.G.numEdges := hs.dense hjH
      have hE : ∀ sₐ : InvState n ι τ, TolOK V P (j + 1) sₐ → sₐ.G = s.G →
          EntranceOK V P (j + 1) sₐ := by
        intro sₐ ht hg
        refine ⟨ht, fun _ => ?_⟩
        rw [hg]
        have h2 : budgetA P.K (j + 1) ≤ budgetA P.K j := budgetA_anti (Nat.le_succ j)
        linarith
      have hL : ∀ sₐ : InvState n ι τ, TolOK V P (j + 1) sₐ → sₐ.G = s.G →
          RWTree.Spec V (LayoutOK V P j s.G sₐ) (branch ^ 3 * q)
            (runLayout P j s.G child (branch ^ 3) sₐ []) := by
        intro sₐ ht hg
        have := runLayout_spec hP hentG hchild sₐ (branch ^ 3) sₐ [] (by simp) trivial rfl
          (hE sₐ ht hg)
        exact this.mono_post fun r h => ⟨h.1, h.2.1, h.2.2, listLead_of_chain hP h.1⟩
      refine RWTree.Spec.bind (hL s₁ ht₁ hg₁) fun r₁ hr₁ => ?_
      refine RWTree.Spec.bind (hL s₂ ht₂ hg₂) fun r₂ hr₂ => ?_
      refine (hAudit s s₁ s₂ r₁ r₂ hs hg₁ hg₂ hr₁ hr₂).mono_post fun o ho => ?_
      rcases ho with ho | ho
      · exact ho.verified
      · cases o with
        | continuation c =>
            obtain ⟨hc, hk⟩ := ho
            rcases hk with ⟨hl, hG⟩ | ⟨hl, hG⟩
            · exact verified_of_keptList hr₁ hg₁ hl hG hc
            · exact verified_of_keptList hr₂ hg₂ hl hG hc
        | completion g M => exact ho.elim
        | division D => exact ho.elim

end Protocol

end VerifiedReturns

/-- **Proposition 3.2.1 (Verified returns).**  Consider the protocol assembled from a last-scale
handler satisfying Lemma C.5 and a dense-level preliminary/audit handler satisfying Appendices
F–G.  For every level `1 ≤ j ≤ H + 1`, every valuation profile, and every invocation with its
recorded bank, open graph, fixed holdings and an entrance matching at the required tolerance, the
invocation produces, with respect to its incoming measures and for every legal sequence of
replies, a verified outcome:

1. a completion that allocates the whole input bank and matches every buyer to an exact open
   favorite,
2. a continuation with a positive physical tail, a matching at the renewed entrance tolerance and
   an ordered list of certified deletions, in which the final matched title of a positive row leads
   each listed rival by strictly more than her value of the whole remaining tail, or
3. a graph, null or measured division with its unspent account, prescribed shortfall in
   effective-bank units, an exact favorite in every null row, effective density at least
   `(1000k)^{-cR}`, separation at least `(1000k)^{-cGap}` on a measured return, and at most
   `2H + Cref` titles carrying refunds.

A dense continuation either certifies a local payment or keeps one layout's entire list of child
continuations, of length `b^3` or whose final graph satisfies one of the current trial's stopping
conditions.  The proof is by backward induction on the scale. -/
theorem proposition_3_2_1_verified_returns {n : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (Hd : VerifiedReturns.Handlers n ι τ)
    (P : VerifiedReturns.Schedule) (hP : P.Valid) {qLast qPre qAudit : ℕ}
    (hLast : ∀ (V : Fin n → CakeValuation) (s : VerifiedReturns.InvState n ι τ),
      VerifiedReturns.EntranceOK V P (P.H + 1) s →
      RWTree.Spec V (VerifiedReturns.LocalOK V P (P.H + 1) s) qLast (Hd.last s))
    (hPre : ∀ (V : Fin n → CakeValuation) (j : ℕ) (s : VerifiedReturns.InvState n ι τ),
      1 ≤ j → j ≤ P.H → VerifiedReturns.EntranceOK V P j s →
      RWTree.Spec V (VerifiedReturns.PrelimOK V P j s) qPre (Hd.prelim j s))
    (hAudit : ∀ (V : Fin n → CakeValuation) (j : ℕ) (s s₁ s₂ : VerifiedReturns.InvState n ι τ)
      (r₁ r₂ : VerifiedReturns.LayoutRec ι τ), 1 ≤ j → j ≤ P.H →
      VerifiedReturns.EntranceOK V P j s → s₁.G = s.G → s₂.G = s.G →
      VerifiedReturns.LayoutOK V P j s.G s₁ r₁ → VerifiedReturns.LayoutOK V P j s.G s₂ r₂ →
      RWTree.Spec V (VerifiedReturns.AuditOK V P j s s₁ s₂ r₁ r₂) qAudit
        (Hd.audit j s s₁ s₂ r₁ r₂))
    (V : Fin n → CakeValuation) {j : ℕ} (hj1 : 1 ≤ j) (hjH : j ≤ P.H + 1)
    (s : VerifiedReturns.InvState n ι τ) (hs : VerifiedReturns.EntranceOK V P j s) :
    RWTree.Spec V (VerifiedReturns.Verified V P j s)
      (VerifiedReturns.budgetAt qLast qPre qAudit (P.H + 1 - j))
      (VerifiedReturns.protocolAt Hd P (P.H + 1 - j) s) := by
  open VerifiedReturns in
  suffices h : ∀ m, m ≤ P.H → ∀ s : InvState n ι τ, EntranceOK V P (P.H + 1 - m) s →
      RWTree.Spec V (Verified V P (P.H + 1 - m) s) (budgetAt qLast qPre qAudit m)
        (protocolAt Hd P m s) by
    have hj : P.H + 1 - (P.H + 1 - j) = j := by omega
    have := h (P.H + 1 - j) (by omega) s (by rw [hj]; exact hs)
    rwa [hj] at this
  intro m
  induction m with
  | zero =>
      intro _ s hs
      exact (hLast V s hs).mono_post fun o h => h.verified
  | succ m ih =>
      intro hm s hs
      have hlev : P.H + 1 - (m + 1) = P.H - m := by omega
      have hchild : P.H + 1 - m = P.H - m + 1 := by omega
      rw [hlev] at hs ⊢
      have ih' : ∀ s' : InvState n ι τ, EntranceOK V P (P.H - m + 1) s' →
          RWTree.Spec V (Verified V P (P.H - m + 1) s') (budgetAt qLast qPre qAudit m)
            (protocolAt Hd P m s') := by
        rw [← hchild]; exact ih (by omega)
      exact denseTrial_spec hP Hd (by omega) ih'
        (fun s hs => hPre V (P.H - m) s (by omega) (by omega) hs)
        (fun s s₁ s₂ r₁ r₂ hs h₁ h₂ hr₁ hr₂ =>
          hAudit V (P.H - m) s s₁ s₂ r₁ r₂ (by omega) (by omega) hs h₁ h₂ hr₁ hr₂) s hs

namespace VerifiedReturns

/-! ## Section 3.4(b): who pays for discarded layouts -/

section DiscardedLayouts

private lemma exp_half_le_two' : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (- ((1 : ℝ) / 2)) := by
    have := Real.add_one_le_exp (- ((1 : ℝ) / 2))
    linarith
  rw [Real.exp_neg] at h1
  have hexp : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have h2 : (1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2) ≤ 1 := by
    calc (1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2)
        ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ * Real.exp ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 hexp.le
      _ = 1 := inv_mul_cancel₀ hexp.ne'
  linarith

/-- The polynomial constant `P_r = 2 (2(r+1))^r`. -/
noncomputable def polyConst (r : ℕ) : ℝ := 2 * (2 * ((r : ℝ) + 1)) ^ r

lemma polyConst_pos (r : ℕ) : 0 < polyConst r := by unfold polyConst; positivity

/-- Polynomial against exponential: `(m+1)^r ≤ P_r 2^m`. -/
lemma succ_pow_le_polyConst_mul (r m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ r ≤ polyConst r * (2 : ℝ) ^ m := by
  unfold polyConst
  cases r with
  | zero =>
      simp only [pow_zero]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  | succ r' =>
      set R : ℝ := (Nat.succ r' : ℝ)
      have hR_pos : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos r')
      set v : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * R)
      have hv_le : v ≤ Real.exp v := by
        have := Real.add_one_le_exp v
        linarith
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 * R) * Real.exp v := by
        have h2R : 0 < 2 * R := by positivity
        exact (div_le_iff₀' h2R).mp hv_le
      have hpow : ((m + 1 : ℕ) : ℝ) ^ (r' + 1) ≤
          (2 * R) ^ (r' + 1) * (Real.exp v) ^ (r' + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le (r' + 1)
      have hexp_eq : (Real.exp v) ^ (r' + 1) =
          Real.exp ((1 : ℝ) / 2) * (Real.exp ((1 : ℝ) / 2)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hR_ne : R ≠ 0 := hR_pos.ne'
        have hcast : ((r' + 1 : ℕ) : ℝ) = R := rfl
        rw [hcast]
        dsimp [v]
        push_cast
        field_simp [hR_ne]
        ring
      rw [hexp_eq] at hpow
      have hbase : (2 * R) ^ (r' + 1) ≤ (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) :=
        pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) (r' + 1)
      have hexp_m : (Real.exp ((1 : ℝ) / 2)) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two' m
      calc ((m + 1 : ℕ) : ℝ) ^ (r' + 1)
          ≤ (2 * R) ^ (r' + 1) * (Real.exp ((1 : ℝ) / 2) * (Real.exp ((1 : ℝ) / 2)) ^ m) := hpow
        _ ≤ (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) * (2 * (2 : ℝ) ^ m) := by
            refine mul_le_mul hbase ?_ (by positivity) (by positivity)
            exact mul_le_mul exp_half_le_two' hexp_m (by positivity) (by norm_num)
        _ = 2 * (2 * ((Nat.succ r' : ℝ) + 1)) ^ (r' + 1) * (2 : ℝ) ^ m := by ring

/-- A finite geometric sum with ratio at most `1/2` is at most `2`. -/
lemma geom_sum_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    ∑ h ∈ Finset.range N, x ^ h ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ']
      have : ∑ h ∈ Finset.range N, x ^ (h + 1) = x * ∑ h ∈ Finset.range N, x ^ h := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
      rw [this, pow_zero]
      nlinarith [Finset.sum_nonneg (fun h (_ : h ∈ Finset.range N) => pow_nonneg hx0 h)]

/-- The charge `w_j = C K^2 / b^{3(j-1)}` of a verified level-`j` result. -/
noncomputable def chargeW (C : ℝ) (K j : ℕ) : ℝ := C * (K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))

lemma chargeW_nonneg {C : ℝ} (hC : 0 ≤ C) (K j : ℕ) : 0 ≤ chargeW C K j := by
  unfold chargeW branch; positivity

/-- **Equal split.**  A full list divides its charge among `b^3` children: `w_j / b^3 = w_{j+1}`.
This is why the exponent of `w_j` is `3(j-1)`. -/
theorem chargeW_div_cube (C : ℝ) (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    chargeW C K j / (branch : ℝ) ^ 3 = chargeW C K (j + 1) := by
  unfold chargeW
  rw [show 3 * (j + 1 - 1) = 3 * (j - 1) + 3 by omega, pow_add, div_div]

/-- Depth shift: `(2b^3)^h A_{j+h-1} = A_{j-1} (2/b^2)^h` since `A_{j+h-1} = A_{j-1} b^{-5h}`. -/
lemma discarded_term_eq (K : ℕ) {j : ℕ} (hj : 1 ≤ j) (h : ℕ) :
    (2 * (branch : ℝ) ^ 3) ^ h * budgetA K (j + h - 1) =
      budgetA K (j - 1) * (2 / (branch : ℝ) ^ 2) ^ h := by
  unfold budgetA scaleT
  rw [show 5 * (j + h - 1) = 5 * (j - 1) + 3 * h + 2 * h by omega]
  unfold branch
  push_cast
  rw [pow_add, pow_add, mul_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp

/-- **Section 3.4(b).**  For every polynomial exponent `r` and constant `B₀ > 0` there is an
explicit `C > 0` such that, for all `K`, all levels `j ≥ 1` and every depth bound `N`
(in particular `N = H + 1 - j`), the cost `B₀ (j+h+2)^r A_{j+h-1}` of the at most `(2b^3)^h` calls
at depth `j + h`, summed over all depths, is at most `w_j = C K^2 / b^{3(j-1)}`:
`B₀ ∑_{h ≤ N} (2b^3)^h A_{j+h-1} (j+h+2)^r = B₀ A_{j-1} ∑_{h ≤ N} (j+h+2)^r (2/b^2)^h ≤ w_j`.
Here `C = 2 B₀ 3^r P_r^2`, since `b^{2(j-1)}` absorbs the polynomial dependence on `j`. -/
theorem discarded_layouts_charge {B₀ : ℝ} (hB₀ : 0 < B₀) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ C = 2 * B₀ * 3 ^ r * polyConst r ^ 2 ∧
      ∀ (K j N : ℕ), 1 ≤ j →
        B₀ * ∑ h ∈ Finset.range (N + 1),
            (2 * (branch : ℝ) ^ 3) ^ h * budgetA K (j + h - 1) * ((j + h + 2 : ℕ) : ℝ) ^ r =
          B₀ * (budgetA K (j - 1) *
            ∑ h ∈ Finset.range (N + 1), ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h) ∧
        B₀ * ∑ h ∈ Finset.range (N + 1),
            (2 * (branch : ℝ) ^ 3) ^ h * budgetA K (j + h - 1) * ((j + h + 2 : ℕ) : ℝ) ^ r ≤
          chargeW C K j := by
  set Pr := polyConst r with hPr
  have hPr_pos : 0 < Pr := polyConst_pos r
  refine ⟨2 * B₀ * 3 ^ r * Pr ^ 2, by positivity, rfl, fun K j N hj => ?_⟩
  have hident : ∑ h ∈ Finset.range (N + 1),
      (2 * (branch : ℝ) ^ 3) ^ h * budgetA K (j + h - 1) * ((j + h + 2 : ℕ) : ℝ) ^ r =
      budgetA K (j - 1) *
        ∑ h ∈ Finset.range (N + 1), ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [discarded_term_eq K hj h]
    ring
  refine ⟨by rw [hident], ?_⟩
  rw [hident]
  -- bound each term of the series
  have hterm : ∀ h : ℕ, ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h ≤
      (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * (4 / (branch : ℝ) ^ 2) ^ h := by
    intro h
    have h1 : j + h + 2 ≤ 3 * j * (h + 1) := by nlinarith
    have h1r : ((j + h + 2 : ℕ) : ℝ) ^ r ≤ (3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r := by
      have : (3 * (j : ℝ) * ((h + 1 : ℕ) : ℝ)) ^ r =
          (3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r := by ring
      rw [← this]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) r
    have h2r := succ_pow_le_polyConst_mul r h
    calc ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h
        ≤ ((3 : ℝ) ^ r * (j : ℝ) ^ r * ((h + 1 : ℕ) : ℝ) ^ r) * (2 / (branch : ℝ) ^ 2) ^ h :=
          mul_le_mul_of_nonneg_right h1r (by unfold branch; positivity)
      _ ≤ ((3 : ℝ) ^ r * (j : ℝ) ^ r * (Pr * (2 : ℝ) ^ h)) * (2 / (branch : ℝ) ^ 2) ^ h := by
          refine mul_le_mul_of_nonneg_right ?_ (by unfold branch; positivity)
          exact mul_le_mul_of_nonneg_left h2r (by positivity)
      _ = (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * ((2 : ℝ) ^ h * (2 / (branch : ℝ) ^ 2) ^ h) := by ring
      _ = (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * (4 / (branch : ℝ) ^ 2) ^ h := by
          have h4 : (2 : ℝ) ^ h * (2 / (branch : ℝ) ^ 2) ^ h = (4 / (branch : ℝ) ^ 2) ^ h := by
            rw [← mul_pow]; congr 1; ring
          rw [h4]
  have hsum : ∑ h ∈ Finset.range (N + 1), ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h ≤
      (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * 2 := by
    calc ∑ h ∈ Finset.range (N + 1), ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h
        ≤ ∑ h ∈ Finset.range (N + 1), (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * (4 / (branch : ℝ) ^ 2) ^ h :=
          Finset.sum_le_sum fun h _ => hterm h
      _ = (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * ∑ h ∈ Finset.range (N + 1), (4 / (branch : ℝ) ^ 2) ^ h :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * 2 := by
          refine mul_le_mul_of_nonneg_left
            (geom_sum_le_two (by unfold branch; positivity) (by unfold branch; norm_num) _)
            (by positivity)
  -- absorb `j^r` into `b^{2(j-1)}`
  have hj_absorb : (j : ℝ) ^ r ≤ Pr * (branch : ℝ) ^ (2 * (j - 1)) := by
    have hj_eq : ((j : ℕ) : ℝ) = ((j - 1 + 1 : ℕ) : ℝ) := by congr 1; omega
    rw [hj_eq]
    calc ((j - 1 + 1 : ℕ) : ℝ) ^ r ≤ Pr * (2 : ℝ) ^ (j - 1) := succ_pow_le_polyConst_mul r (j - 1)
      _ ≤ Pr * ((branch : ℝ) ^ 2) ^ (j - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hPr_pos.le
          exact pow_le_pow_left₀ (by norm_num) (by unfold branch; norm_num) (j - 1)
      _ = Pr * (branch : ℝ) ^ (2 * (j - 1)) := by rw [← pow_mul]
  have hA_split : budgetA K (j - 1) =
      ((K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))) / (branch : ℝ) ^ (2 * (j - 1)) := by
    unfold budgetA scaleT
    push_cast
    rw [div_div, ← pow_add]
    congr 2
    omega
  have hb_pos : (0 : ℝ) < (branch : ℝ) ^ (2 * (j - 1)) := by unfold branch; positivity
  have hj_div : (j : ℝ) ^ r / (branch : ℝ) ^ (2 * (j - 1)) ≤ Pr := (div_le_iff₀ hb_pos).mpr hj_absorb
  have hX : 0 ≤ (K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1)) := by unfold branch; positivity
  unfold chargeW
  rw [hA_split]
  calc B₀ * (((K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))) / (branch : ℝ) ^ (2 * (j - 1)) *
        ∑ h ∈ Finset.range (N + 1), ((j + h + 2 : ℕ) : ℝ) ^ r * (2 / (branch : ℝ) ^ 2) ^ h)
      ≤ B₀ * (((K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))) / (branch : ℝ) ^ (2 * (j - 1)) *
          ((3 : ℝ) ^ r * (j : ℝ) ^ r * Pr * 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum ?_) hB₀.le
        exact div_nonneg hX hb_pos.le
    _ = (2 * B₀ * 3 ^ r * Pr) * ((j : ℝ) ^ r / (branch : ℝ) ^ (2 * (j - 1))) *
          ((K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))) := by ring
    _ ≤ (2 * B₀ * 3 ^ r * Pr) * Pr * ((K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        exact mul_le_mul_of_nonneg_left hj_div (by positivity)
    _ = 2 * B₀ * 3 ^ r * Pr ^ 2 * (K : ℝ) ^ 2 / (branch : ℝ) ^ (3 * (j - 1)) := by ring

/-- The verified results that receive charges: a division, completion, local payment or stopping
event takes the whole charge of its level; a full list passes `w_j / b^3 = w_{j+1}` to each of its
`b^3` children, which apply the same rule. -/
inductive ChargeTree : Type
  | event
  | full (child : Fin (branch ^ 3) → ChargeTree)

/-- The total charge that the events of a retained-list tree at level `j` receive. -/
noncomputable def ChargeTree.received (C : ℝ) (K : ℕ) : ℕ → ChargeTree → ℝ
  | j, .event => chargeW C K j
  | j, .full child => ∑ p, (child p).received C K (j + 1)

/-- **Charge conservation.**  Splitting the charge of a full list equally among its `b^3`
children and recursing hands out exactly the charge `w_j` of the original result. -/
theorem ChargeTree.received_eq (C : ℝ) (K : ℕ) :
    ∀ (t : ChargeTree) (j : ℕ), 1 ≤ j → t.received C K j = chargeW C K j
  | .event, _, _ => rfl
  | .full child, j, hj => by
      simp only [ChargeTree.received]
      rw [Finset.sum_congr rfl fun p _ => ChargeTree.received_eq C K (child p) (j + 1) (by omega)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← chargeW_div_cube C K hj]
      have hb : (branch : ℝ) ^ 3 ≠ 0 := by unfold branch; norm_num
      push_cast
      exact mul_div_cancel₀ _ hb

end DiscardedLayouts

/-! ## Section 3.4(c): termination -/

section Termination

/-- One step of the genuine protocol on the measure `(k, |G|)`: a continuation keeps the
population and deletes an edge; a proper division passes to a strictly smaller population. -/
def GenuineStep (x y : ℕ × ℕ) : Prop :=
  (y.1 = x.1 ∧ y.2 < x.2) ∨ y.1 < x.1

/-- **Well-founded termination** of the outer genuine loop under the lexicographic measure
`(active buyer count k, open edge count |G|)`: there is no infinite sequence of genuine steps. -/
theorem genuineStep_wellFounded : WellFounded fun y x => GenuineStep x y := by
  refine Subrelation.wf (r := Prod.Lex (· < ·) (· < ·)) ?_
    (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  intro y x h
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨y1, y2⟩ := y; obtain ⟨x1, x2⟩ := x
    simp only at h1 h2
    subst h1
    exact Prod.Lex.right _ h2
  · exact Prod.Lex.left _ _ h

variable {n : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- A verified continuation is a genuine step on `(k, |G|)`. -/
theorem genuineStep_of_verified_continuation {V : Fin n → CakeValuation} {P : Schedule}
    (hK : 1 ≤ P.K) {j : ℕ} {s : InvState n ι τ} {c : ContData ι τ}
    (h : Verified V P j s (.continuation c)) :
    GenuineStep (Fintype.card ι, s.G.numEdges) (Fintype.card ι, c.G.numEdges) :=
  Or.inl ⟨rfl, verified_continuation_deletes_edge hK h⟩

omit [DecidableEq ι] [DecidableEq τ] in
/-- The open graph has at most `k^2` edges. -/
lemma numEdges_le_sq (G : BipOpenGraph ι τ) (hcard : Fintype.card τ = Fintype.card ι) :
    G.numEdges ≤ Fintype.card ι ^ 2 := by
  classical
  unfold BipOpenGraph.numEdges
  calc G.edges.card ≤ (Finset.univ : Finset (ι × τ)).card := Finset.card_le_univ _
    _ = Fintype.card ι ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, hcard, sq]

/-- **Finitely many continuations before a split or completion.**  A chain of verified
continuations on a fixed population has length at most `|G| ≤ k^2`. -/
theorem chain_length_le_numEdges {V : Fin n → CakeValuation} {P : Schedule} (hK : 1 ≤ P.K)
    {j : ℕ} : ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => Verified V P j s (.continuation c)) s cs →
      cs.length + (stateAfter s cs).G.numEdges ≤ s.G.numEdges
  | [], _, _ => by simp
  | c :: cs, s, ⟨hc, hcs⟩ => by
      have h1 := chain_length_le_numEdges hK cs (c.next s) hcs
      have h2 := verified_continuation_deletes_edge hK hc
      simp only [List.length_cons, stateAfter_cons]
      change cs.length + _ ≤ c.G.numEdges at h1
      omega

end Termination

/-! ## Section 3.2(a), protocol in order: zero totals and positive buyers -/

section InitialReduction

variable {n : ℕ}

lemma isCakeBundle_empty : IsCakeBundle (∅ : Set ℝ) := ⟨[], by simp, by simp⟩

lemma isCakeBundle_cake : IsCakeBundle Cake :=
  ⟨[Cake], fun I hI => by
    rw [List.mem_singleton] at hI
    subst hI
    exact ⟨le_rfl, 0, 1, Or.inl rfl⟩, by simp⟩

/-- A finite union of two bundles is a bundle. -/
lemma IsCakeBundle.union {X Y : Set ℝ} (hX : IsCakeBundle X) (hY : IsCakeBundle Y) :
    IsCakeBundle (X ∪ Y) := by
  obtain ⟨L₁, h₁, rfl⟩ := hX
  obtain ⟨L₂, h₂, rfl⟩ := hY
  refine ⟨L₁ ++ L₂, fun I hI => (List.mem_append.mp hI).elim (h₁ I) (h₂ I), ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, exists_prop]
  constructor
  · rintro (⟨I, hI, hx⟩ | ⟨I, hI, hx⟩)
    · exact ⟨I, Or.inl hI, hx⟩
    · exact ⟨I, Or.inr hI, hx⟩
  · rintro ⟨I, hI | hI, hx⟩
    · exact Or.inl ⟨I, hI, hx⟩
    · exact Or.inr ⟨I, hI, hx⟩

/-- Read the totals `V_i([0,1])` of the listed buyers, one evaluation query each. -/
def readTotals : List (Fin n) → (Fin n → ℝ) → RWTree n (Fin n → ℝ)
  | [], acc => .pure acc
  | i :: is, acc => .eval i 0 1 fun r => readTotals is (Function.update acc i r)

theorem readTotals_spec (V : Fin n → CakeValuation) :
    ∀ (is : List (Fin n)) (acc : Fin n → ℝ),
      RWTree.Spec V (fun t => (∀ i ∈ is, t i = (V i).val Cake) ∧ ∀ i, i ∉ is → t i = acc i)
        is.length (readTotals is acc)
  | [], acc => .pure ⟨fun i hi => absurd hi List.not_mem_nil, fun _ _ => rfl⟩
  | i :: is, acc => by
      refine .eval le_rfl zero_le_one le_rfl ?_
      refine (readTotals_spec V is _).mono_post ?_
      rintro t ⟨h1, h2⟩
      refine ⟨fun i' hi' => ?_, fun i' hi' => ?_⟩
      · by_cases hmem : i' ∈ is
        · exact h1 i' hmem
        · rcases List.mem_cons.mp hi' with rfl | h
          · rw [h2 i' hmem, Function.update_self]; rfl
          · exact absurd h hmem
      · have hne : i' ≠ i := fun h => hi' (h ▸ List.mem_cons_self)
        have hnot : i' ∉ is := fun h => hi' (List.mem_cons_of_mem _ h)
        rw [h2 i' hnot, Function.update_of_ne hne]

/-- The allocation for a zero-total profile: the whole cake to buyer `0`, nothing to the others. -/
def zeroAlloc (hn : 0 < n) : Fin n → Set ℝ := fun i => if i = ⟨0, hn⟩ then Cake else ∅

/-- **Zero-total profile.**  If every buyer values the whole cake at zero, giving the cake to one
buyer and nothing to the others is complete and exactly envy-free. -/
theorem zeroAlloc_completeEnvyFree (hn : 0 < n) (V : Fin n → CakeValuation)
    (hz : ∀ i, (V i).val Cake = 0) : IsCompleteEnvyFree V (zeroAlloc hn) := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_, fun i j => ?_⟩
  · unfold zeroAlloc; split_ifs
    · exact isCakeBundle_cake
    · exact isCakeBundle_empty
  · unfold zeroAlloc
    by_cases hi : i = ⟨0, hn⟩
    · have hj : j ≠ ⟨0, hn⟩ := fun h => hij (hi.trans h.symm)
      simp [hj]
    · simp [hi]
  · unfold IsComplete zeroAlloc
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact hi
      · exact absurd hi (Set.notMem_empty x)
    · intro hx
      exact ⟨⟨0, hn⟩, by simp [hx]⟩
  · have h1 : (V i).val (zeroAlloc hn j) ≤ (V i).val Cake := by
      apply CakeValuation.val_mono
      unfold zeroAlloc; split_ifs
      · exact le_rfl
      · exact Set.empty_subset _
    rw [hz i] at h1
    exact le_trans h1 (CakeValuation.val_nonneg _ _)

/-- **Positive-buyer reduction.**  Zero-total buyers value every bundle at zero, so they envy
nobody.  Hence, if the positive buyers do not envy anybody, the allocation is complete and exactly
envy-free (in the protocol the zero-total buyers receive empty bundles). -/
theorem completeEnvyFree_of_positive (V : Fin n → CakeValuation) (X : Fin n → Set ℝ)
    (hA : IsAllocation X) (hC : IsComplete X)
    (hpos : ∀ i, (V i).val Cake ≠ 0 → ∀ j, (V i).val (X j) ≤ (V i).val (X i)) :
    IsCompleteEnvyFree V X := by
  refine ⟨hA, hC, fun i j => ?_⟩
  by_cases hi : (V i).val Cake = 0
  · have h1 : (V i).val (X j) ≤ (V i).val Cake :=
      CakeValuation.val_mono _ (hA.1 j).subset_cake
    rw [hi] at h1
    exact le_trans h1 (CakeValuation.val_nonneg _ _)
  · exact hpos i hi j

/-- The guarantee of the protocol on the positive buyers, given the read totals `t`. -/
def PositiveOK (V : Fin n → CakeValuation) (t : Fin n → ℝ) (X : Fin n → Set ℝ) : Prop :=
  IsAllocation X ∧ IsComplete X ∧ (∀ i, t i = 0 → X i = ∅) ∧
    ∀ i, t i ≠ 0 → ∀ j, (V i).val (X j) ≤ (V i).val (X i)

open Classical in
/-- **The protocol in order.**  First evaluate the entire cake in every buyer's measure.  If all
totals vanish, give the cake to one buyer.  Otherwise run the protocol on the positive buyers. -/
noncomputable def topProtocol (hn : 0 < n) (posProto : (Fin n → ℝ) → RWTree n (Fin n → Set ℝ)) :
    RWTree n (Fin n → Set ℝ) :=
  (readTotals (List.finRange n) fun _ => 0).bind fun t =>
    if ∀ i, t i = 0 then .pure (zeroAlloc hn) else posProto t

/-- **Initial reduction in `RWTree.Spec`.**  The `n` initial evaluation queries and the zero-total
case cost `n` queries in addition to the positive-buyer protocol, and the result is complete and
exactly envy-free for every legal sequence of replies. -/
theorem topProtocol_spec (hn : 0 < n) (posProto : (Fin n → ℝ) → RWTree n (Fin n → Set ℝ))
    {q : ℕ} (hpos : ∀ (V : Fin n → CakeValuation) (t : Fin n → ℝ), (∀ i, t i = (V i).val Cake) →
      (∃ i, t i ≠ 0) → RWTree.Spec V (PositiveOK V t) q (posProto t))
    (V : Fin n → CakeValuation) :
    RWTree.Spec V (IsCompleteEnvyFree V) (n + q) (topProtocol hn posProto) := by
  unfold topProtocol
  have hread := readTotals_spec V (List.finRange n) (fun _ => 0)
  rw [List.length_finRange] at hread
  refine RWTree.Spec.bind hread fun t ht => ?_
  have htot : ∀ i, t i = (V i).val Cake := fun i => ht.1 i (List.mem_finRange i)
  by_cases hall : ∀ i, t i = 0
  · simp only [hall, implies_true, ↓reduceIte]
    refine .pure (zeroAlloc_completeEnvyFree hn V fun i => ?_)
    rw [← htot i]; exact hall i
  · simp only [hall, ↓reduceIte]
    push Not at hall
    refine (hpos V t htot hall).mono_post fun X hX => ?_
    obtain ⟨hA, hC, _, hp⟩ := hX
    exact completeEnvyFree_of_positive V X hA hC fun i hi => hp i (by rw [htot i]; exact hi)

/-- The initial reduction yields a correct Robertson–Webb protocol within `n + q` queries. -/
theorem topProtocol_runsWithinQueries (hn : 0 < n)
    (posProto : (Fin n → ℝ) → RWTree n (Fin n → Set ℝ)) {q : ℕ}
    (hpos : ∀ (V : Fin n → CakeValuation) (t : Fin n → ℝ), (∀ i, t i = (V i).val Cake) →
      (∃ i, t i ≠ 0) → RWTree.Spec V (PositiveOK V t) q (posProto t)) :
    RunsWithinQueries (topProtocol hn posProto).toProtocol (n + q) :=
  RWTree.Spec.runsWithinQueries fun V => topProtocol_spec hn posProto hpos V

end InitialReduction

/-! ## Section 3.4(c): completeness and exact envy-freeness -/

section EnvyFreeness

open MeasureTheory

/-- **Guard soundness** (Section 3.1).  If the witness `w` led the rival `l` by at least the value
of all the cake `R` that can still reach `l`, then, whatever `l` later receives from `R` and
whatever `w` later gains, `l` never beats `w`. -/
theorem guard_sound (v : CakeValuation) {Xl Xl₀ R Xw₀ Xw : Set ℝ} (hl : Xl ⊆ Xl₀ ∪ R)
    (hlead : v.val Xl₀ + v.val R ≤ v.val Xw₀) (hw : Xw₀ ⊆ Xw) : v.val Xl ≤ v.val Xw :=
  calc v.val Xl ≤ v.val (Xl₀ ∪ R) := v.val_mono hl
    _ ≤ v.val Xl₀ + v.val R := measureReal_union_le _ _
    _ ≤ v.val Xw₀ := hlead
    _ ≤ v.val Xw := v.val_mono hw

variable {n : ℕ} {ι τ : Type} [Fintype τ] [DecidableEq ι] [DecidableEq τ]

/-- The guard invariant: every closed comparison `(i, l)` has an open witness `w` whose lead over
`l` is at least the row's value of the whole bank, i.e., of all the cake that can still reach `l`. -/
def GuardInv (V : Fin n → CakeValuation) (s : InvState n ι τ) : Prop :=
  ∀ i l, (i, l) ∉ s.G.edges → ∃ w, (i, w) ∈ s.G.edges ∧ s.rv V i s.bank ≤ s.score i w - s.score i l

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] in
/-- At a genuine start the graph is complete, so the guard invariant holds vacuously. -/
lemma guardInv_of_complete {V : Fin n → CakeValuation} {s : InvState n ι τ}
    (h : ∀ i l, (i, l) ∈ s.G.edges) : GuardInv V s :=
  fun i l hl => absurd (h i l) hl

/-- Every edge that disappears along a chain of continuations is listed by one of them. -/
lemma chain_deleted_listed {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s cs → ∀ e, e ∈ s.G.edges →
      e ∉ (stateAfter s cs).G.edges → ∃ c ∈ cs, e ∈ c.dels
  | [], _, _, _, h1, h2 => absurd h1 h2
  | c :: cs, s, ⟨hc, hcs⟩, e, h1, h2 => by
      by_cases he : e ∈ c.G.edges
      · obtain ⟨c', hc', he'⟩ := chain_deleted_listed cs (c.next s) hcs e he h2
        exact ⟨c', List.mem_cons_of_mem _ hc', he'⟩
      · refine ⟨c, List.mem_cons_self, ?_⟩
        have : e ∈ c.dels.toFinset := by
          rw [hc.dels_eq]; exact Finset.mem_sdiff.mpr ⟨h1, he⟩
        exact List.mem_toFinset.mp this

lemma chain_final_perfect {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (c : ContData ι τ) (cs : List (ContData ι τ)) (s : InvState n ι τ),
      ChainOK (fun s c => ContOK V ret γ s c) s (c :: cs) →
      (stateAfter s (c :: cs)).G.IsPerfectMatching (stateAfter s (c :: cs)).M
  | _, [], _, ⟨hc, _⟩ => hc.perfect
  | c, d :: cs, s, ⟨_, hcs⟩ => chain_final_perfect d cs (c.next s) hcs

/-- **Surviving witness chains** (Sections 3.1 and F.1).  The guard invariant survives any chain
of verified continuations whose lead factor `γ` and renewed tolerance `ret` satisfy
`ret < γ - 1` and `γ - ret ≥ 1`: an early guard keeps its lead over the shrinking tail, and if its
witness is later retired, the final matched title takes over as witness. -/
theorem guardInv_chain {V : Fin n → CakeValuation} {ret γ : ℝ} (hret0 : 0 ≤ ret)
    (hstrict : ret < γ - 1) (hγ1 : 1 ≤ γ - ret) {s : InvState n ι τ} :
    ∀ {cs : List (ContData ι τ)}, GuardInv V s →
      ChainOK (fun s c => ContOK V ret γ s c) s cs → GuardInv V (stateAfter s cs)
  | [], hG, _ => hG
  | c :: cs', hG, hch => by
      intro i l hl
      have hγc : 1 ≤ γ := by linarith
      have hfin := chain_final_tol c cs' s hch i
      obtain ⟨_, hdel⟩ := chain_witness_lead hγc hret0 zero_le_one hγ1 hstrict (c :: cs') s hch i
        hfin
      have hperf := chain_final_perfect c cs' s hch i
      have hfrv : (stateAfter s (c :: cs')).rv V i (stateAfter s (c :: cs')).bank =
          s.rv V i (stateAfter s (c :: cs')).bank := by
        unfold InvState.rv; rw [stateAfter_rd]
      rw [hfrv]
      by_cases hl0 : (i, l) ∈ s.G.edges
      · obtain ⟨c', hc', he'⟩ := chain_deleted_listed _ s hch (i, l) hl0 hl
        refine ⟨_, hperf, ?_⟩
        have := (hdel c' hc' (i, l) he' rfl).1
        simpa using this
      · obtain ⟨w₀, hw₀, hlead₀⟩ := hG i l hl0
        obtain ⟨_, hw0d, _⟩ := chain_drift (c :: cs') s hch i w₀
        obtain ⟨_, _, hl0d⟩ := chain_drift (c :: cs') s hch i l
        have hkey : s.rv V i (stateAfter s (c :: cs')).bank ≤
            (stateAfter s (c :: cs')).score i w₀ - (stateAfter s (c :: cs')).score i l := by
          linarith
        by_cases hwf : (i, w₀) ∈ (stateAfter s (c :: cs')).G.edges
        · exact ⟨w₀, hwf, hkey⟩
        · obtain ⟨c', hc', he'⟩ := chain_deleted_listed _ s hch (i, w₀) hw₀ hwf
          have := (hdel c' hc' (i, w₀) he' rfl).1
          refine ⟨_, hperf, ?_⟩
          simp only [one_mul] at this
          have h0 : 0 ≤ s.rv V i (stateAfter s (c :: cs')).bank := CakeValuation.val_nonneg _ _
          linarith

omit [Fintype τ] in
/-- **At a completion leaf** every buyer's matched title beats or ties every rival: open rivals
by the exact favorite, closed rivals through their surviving witness, whose lead covers
everything the rival can still receive. -/
theorem completion_beats_all {V : Fin n → CakeValuation} {s : InvState n ι τ}
    (hG : GuardInv V s) {g : τ → Set ℝ} {M : ι ≃ τ} (hc : CompletionOK V s g M) (i : ι) (l : τ) :
    s.score i l + s.rv V i (g l) ≤ s.score i (M i) + s.rv V i (g (M i)) := by
  by_cases hl : (i, l) ∈ s.G.edges
  · exact hc.favorite i l hl
  · obtain ⟨w, hw, hlead⟩ := hG i l hl
    have hgl : s.rv V i (g l) ≤ s.rv V i s.bank :=
      CakeValuation.val_mono _ (by rw [← hc.cover]; exact Set.subset_iUnion g l)
    have hgw : 0 ≤ s.rv V i (g w) := CakeValuation.val_nonneg _ _
    have := hc.favorite i w hw
    linarith

/-- The physical holdings `Y` of an invocation: disjoint bundles outside the bank whose values are
the recorded scores. -/
structure Holds (V : Fin n → CakeValuation) (s : InvState n ι τ) (Y : τ → Set ℝ) : Prop where
  bundle : ∀ l, IsCakeBundle (Y l)
  disj : Pairwise fun l l' => Disjoint (Y l) (Y l')
  bank_disj : ∀ l, Disjoint (Y l) s.bank
  score : ∀ i l, s.score i l = s.rv V i (Y l)

/-- The holdings after a list of continuations: each continuation adds its grants. -/
def holdingsAfter : (τ → Set ℝ) → List (ContData ι τ) → τ → Set ℝ
  | Y, [] => Y
  | Y, c :: cs => holdingsAfter (fun l => Y l ∪ c.grant l) cs

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] in
/-- Adding disjoint grants inside the bank keeps the holdings disjoint. -/
lemma disjoint_add_grants {Y g : τ → Set ℝ} {B : Set ℝ}
    (hY : Pairwise fun l l' => Disjoint (Y l) (Y l')) (hYB : ∀ l, Disjoint (Y l) B)
    (hg : Pairwise fun l l' => Disjoint (g l) (g l')) (hgB : ∀ l, g l ⊆ B) :
    Pairwise fun l l' => Disjoint (Y l ∪ g l) (Y l' ∪ g l') := by
  intro l l' hll'
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨hY hll', (hYB l).mono_right (hgB l')⟩, ((hYB l').mono_right (hgB l)).symm, hg hll'⟩

/-- A verified continuation turns its grants into physical holdings whose values are the restored
scores. -/
lemma Holds.next {V : Fin n → CakeValuation} {ret γ : ℝ} {s : InvState n ι τ}
    {c : ContData ι τ} {Y : τ → Set ℝ} (hY : Holds V s Y) (hc : ContOK V ret γ s c) :
    Holds V (c.next s) (fun l => Y l ∪ c.grant l) where
  bundle l := IsCakeBundle.union (hY.bundle l) (hc.grant_bundle l)
  disj := disjoint_add_grants hY.disj hY.bank_disj hc.grant_disj
    fun l => (hc.grant_sub l).trans Set.sdiff_subset
  bank_disj l := by
    change Disjoint (Y l ∪ c.grant l) c.tail
    rw [Set.disjoint_union_left]
    exact ⟨(hY.bank_disj l).mono_right hc.tail_sub,
      Set.disjoint_of_subset_left (hc.grant_sub l) Set.disjoint_sdiff_left⟩
  score i l := by
    change c.score i l = s.rv V i (Y l ∪ c.grant l)
    rw [hc.score_eq, hY.score]
    unfold InvState.rv
    rw [CakeValuation.val_union_disjoint _ _ (hc.grant_bundle l).measurableSet]
    exact (hY.bank_disj l).mono_right ((hc.grant_sub l).trans Set.sdiff_subset)

/-- Along a chain of verified continuations the holdings stay physical, and holdings plus bank
always cover the same cake. -/
lemma Holds.chain {V : Fin n → CakeValuation} {ret γ : ℝ} :
    ∀ (cs : List (ContData ι τ)) (s : InvState n ι τ) (Y : τ → Set ℝ), Holds V s Y →
      ChainOK (fun s c => ContOK V ret γ s c) s cs →
      Holds V (stateAfter s cs) (holdingsAfter Y cs) ∧
        (⋃ l, holdingsAfter Y cs l) ∪ (stateAfter s cs).bank = (⋃ l, Y l) ∪ s.bank
  | [], _, _, hY, _ => ⟨hY, rfl⟩
  | c :: cs, s, Y, hY, ⟨hc, hcs⟩ => by
      obtain ⟨h1, h2⟩ := Holds.chain cs (c.next s) _ (hY.next hc) hcs
      refine ⟨h1, ?_⟩
      simp only [stateAfter_cons, holdingsAfter]
      rw [h2]
      change (⋃ l, Y l ∪ c.grant l) ∪ c.tail = (⋃ l, Y l) ∪ s.bank
      rw [Set.iUnion_union_distrib, Set.union_assoc, Set.union_comm (⋃ l, c.grant l), hc.cover]

/-- **A population that ends in a completion.**  Starting from physical holdings and the guard
invariant, run any chain of verified continuations and finish with a verified completion.  The
final bundles are disjoint cake bundles that exhaust the holdings and the bank, and every buyer's
final title beats or ties every other title in her incoming measure. -/
theorem population_completion {V : Fin n → CakeValuation} {ret γ : ℝ} (hret0 : 0 ≤ ret)
    (hstrict : ret < γ - 1) (hγ1 : 1 ≤ γ - ret) {s₀ : InvState n ι τ} {Y₀ : τ → Set ℝ}
    (hY : Holds V s₀ Y₀) (hG : GuardInv V s₀) {cs : List (ContData ι τ)}
    (hch : ChainOK (fun s c => ContOK V ret γ s c) s₀ cs) {g : τ → Set ℝ} {M : ι ≃ τ}
    (hcomp : CompletionOK V (stateAfter s₀ cs) g M) :
    (∀ l, IsCakeBundle (holdingsAfter Y₀ cs l ∪ g l)) ∧
    (Pairwise fun l l' => Disjoint (holdingsAfter Y₀ cs l ∪ g l) (holdingsAfter Y₀ cs l' ∪ g l')) ∧
    (⋃ l, holdingsAfter Y₀ cs l ∪ g l) = (⋃ l, Y₀ l) ∪ s₀.bank ∧
    ∀ i l, s₀.rv V i (holdingsAfter Y₀ cs l ∪ g l) ≤
      s₀.rv V i (holdingsAfter Y₀ cs (M i) ∪ g (M i)) := by
  obtain ⟨hYf, hcov⟩ := Holds.chain cs s₀ Y₀ hY hch
  have hGf := guardInv_chain hret0 hstrict hγ1 hG hch
  set f := stateAfter s₀ cs with hf
  set Yf := holdingsAfter Y₀ cs with hYfdef
  have hgB : ∀ l, g l ⊆ f.bank := fun l => by rw [← hcomp.cover]; exact Set.subset_iUnion g l
  have hval : ∀ i l, s₀.rv V i (Yf l ∪ g l) = f.score i l + f.rv V i (g l) := by
    intro i l
    have hrd : f.rd = s₀.rd := stateAfter_rd s₀ cs
    rw [hYf.score i l]
    unfold InvState.rv
    rw [hrd, CakeValuation.val_union_disjoint _ _ (hcomp.grant_bundle l).measurableSet]
    exact (hYf.bank_disj l).mono_right (hgB l)
  refine ⟨fun l => IsCakeBundle.union (hYf.bundle l) (hcomp.grant_bundle l),
    disjoint_add_grants hYf.disj hYf.bank_disj hcomp.grant_disj hgB, ?_, fun i l => ?_⟩
  · rw [Set.iUnion_union_distrib, hcomp.cover, hcov]
  · rw [hval, hval]
    exact completion_beats_all hGf hcomp i l

/-- **Exact envy-freeness and completeness of a genuine run without divisions.**  Start the `n`
buyers with empty holdings, the complete graph and the whole cake as bank, in their own measures.
After any chain of verified continuations and a verified completion, giving each buyer the final
bundle of her matched title is a complete, exactly envy-free allocation. -/
theorem isCompleteEnvyFree_of_genuine_run {V : Fin n → CakeValuation} {ret γ : ℝ}
    (hret0 : 0 ≤ ret) (hstrict : ret < γ - 1) (hγ1 : 1 ≤ γ - ret)
    {s₀ : InvState n (Fin n) τ} (hrd : s₀.rd = id) (hbank : s₀.bank = Cake)
    (hscore : ∀ i l, s₀.score i l = 0) (hcomplete : ∀ i l, (i, l) ∈ s₀.G.edges)
    {cs : List (ContData (Fin n) τ)} (hch : ChainOK (fun s c => ContOK V ret γ s c) s₀ cs)
    {g : τ → Set ℝ} {M : Fin n ≃ τ} (hcomp : CompletionOK V (stateAfter s₀ cs) g M) :
    IsCompleteEnvyFree V fun i => holdingsAfter (fun _ => ∅) cs (M i) ∪ g (M i) := by
  have hY : Holds V s₀ fun _ => ∅ :=
    { bundle := fun _ => isCakeBundle_empty
      disj := fun _ _ _ => Set.disjoint_empty _
      bank_disj := fun _ => Set.empty_disjoint _
      score := fun i l => by rw [hscore]; unfold InvState.rv; simp }
  obtain ⟨hb, hd, hu, hef⟩ :=
    population_completion hret0 hstrict hγ1 hY (guardInv_of_complete hcomplete) hch hcomp
  refine ⟨⟨fun i => hb (M i), fun i j hij => hd (M.injective.ne hij)⟩, ?_, fun i j => ?_⟩
  · unfold IsComplete
    rw [show (⋃ i, holdingsAfter (fun _ => ∅) cs (M i) ∪ g (M i)) =
        ⋃ l, holdingsAfter (fun _ => ∅) cs l ∪ g l from
        M.surjective.iUnion_comp fun l => holdingsAfter (fun _ => ∅) cs l ∪ g l, hu, hbank]
    simp
  · have := hef i (M j)
    unfold InvState.rv at this
    rw [hrd] at this
    exact this

variable [Fintype ι]

/-- **Divisions** (Section 3.4(c)).  A certificate that the final bundles `X` and final assignment
`μ` are envy-free across a division tree.  At a leaf the buyers of the population envy nobody in
it.  At a split into parts, a title of part `Q` ends with its holdings and grant `Z` at the split
plus cake from `Q`'s child bank; every buyer's matched title at the split is the final title of a
buyer `wit i` of her part and only grows; and the guards against every outside title allow that
title to receive its entire child bank. -/
inductive DivTree (w : ι → CakeValuation) (X : τ → Set ℝ) (μ : ι → τ) : Finset ι → Prop
  | leaf {P : Finset ι} :
      (∀ i ∈ P, ∀ i' ∈ P, (w i).val (X (μ i')) ≤ (w i).val (X (μ i))) → DivTree w X μ P
  | split {P : Finset ι} (parts : Finset (Finset ι)) (Z : τ → Set ℝ)
      (bankOf : Finset ι → Set ℝ) (wit : ι → ι) :
      (∀ i ∈ P, ∃ Q ∈ parts, i ∈ Q) → (∀ Q ∈ parts, DivTree w X μ Q) →
      (∀ Q ∈ parts, ∀ i ∈ Q, X (μ i) ⊆ Z (μ i) ∪ bankOf Q) →
      (∀ Q ∈ parts, ∀ i ∈ Q, wit i ∈ Q ∧ Z (μ (wit i)) ⊆ X (μ (wit i))) →
      (∀ Q ∈ parts, ∀ Q' ∈ parts, ∀ i ∈ Q, ∀ i' ∈ Q', i' ∉ Q →
        (w i).val (Z (μ i')) + (w i).val (bankOf Q') ≤ (w i).val (Z (μ (wit i)))) →
      DivTree w X μ P

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] [Fintype ι] in
/-- **Exact envy-freeness across divisions.**  Inside a part, envy-freeness comes from the part's
own run; against an outside title, the cross-part guard bounds everything that title can receive,
and the witness in the buyer's own part only grows and is beaten by her final title. -/
theorem DivTree.envyFree {w : ι → CakeValuation} {X : τ → Set ℝ} {μ : ι → τ} {P : Finset ι}
    (h : DivTree w X μ P) : ∀ i ∈ P, ∀ i' ∈ P, (w i).val (X (μ i')) ≤ (w i).val (X (μ i)) := by
  induction h with
  | leaf hleaf => exact hleaf
  | @split P parts Z bankOf wit hcov _ hsub hwit hguard ih =>
      intro i hi i' hi'
      obtain ⟨Q, hQ, hiQ⟩ := hcov i hi
      obtain ⟨Q', hQ', hiQ'⟩ := hcov i' hi'
      by_cases hin : i' ∈ Q
      · exact ih Q hQ i hiQ i' hin
      · obtain ⟨hwQ, hwZ⟩ := hwit Q hQ i hiQ
        have h1 : (w i).val (X (μ i')) ≤ (w i).val (X (μ (wit i))) :=
          guard_sound (w i) (hsub Q' hQ' i' hiQ') (hguard Q hQ Q' hQ' i hiQ i' hiQ' hin) hwZ
        exact le_trans h1 (ih Q hQ i hiQ (wit i) hwQ)

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] [Fintype ι] in
/-- **Divisions partition the bank** (Section 3.4(c)).  At a division the physical title grants
`g` and the disjoint child banks `b k` partition the current bank `B`.  If each part `k` in turn
hands out its child bank to its own titles (`partOf l = k`) by disjoint additions `A k l`, then the
total additions `g l ∪ A (partOf l) l` are pairwise disjoint and exhaust `B`. -/
theorem division_partition {κ : Type} {partOf : τ → κ} {B : Set ℝ} {g : τ → Set ℝ}
    {b : κ → Set ℝ} {A : κ → τ → Set ℝ}
    (hB : B = (⋃ l, g l) ∪ ⋃ k, b k)
    (hg : Pairwise fun l l' => Disjoint (g l) (g l'))
    (hb : Pairwise fun k k' => Disjoint (b k) (b k'))
    (hgb : ∀ l k, Disjoint (g l) (b k))
    (hAsub : ∀ k l, A k l ⊆ b k)
    (hAdisj : ∀ k, Pairwise fun l l' => Disjoint (A k l) (A k l'))
    (hAcov : ∀ k, (⋃ l, ⋃ (_ : partOf l = k), A k l) = b k) :
    (Pairwise fun l l' => Disjoint (g l ∪ A (partOf l) l) (g l' ∪ A (partOf l') l')) ∧
    (⋃ l, g l ∪ A (partOf l) l) = B := by
  refine ⟨fun l l' hll' => ?_, ?_⟩
  · show Disjoint (g l ∪ A (partOf l) l) (g l' ∪ A (partOf l') l')
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hg hll', (hgb l _).mono_right (hAsub _ l')⟩,
      ((hgb l' _).mono_right (hAsub _ l)).symm, ?_⟩
    by_cases hk : partOf l = partOf l'
    · rw [hk]; exact hAdisj _ hll'
    · exact ((hb hk).mono_left (hAsub _ l)).mono_right (hAsub _ l')
  · rw [hB, Set.iUnion_union_distrib]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hx⟩
      exact ⟨partOf l, hAsub _ l hx⟩
    · rintro ⟨k, hx⟩
      rw [← hAcov k] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨l, hl, hx⟩ := hx
      exact ⟨l, by rw [hl]; exact hx⟩

end EnvyFreeness

end VerifiedReturns

end LeanCubic.UpperBound
