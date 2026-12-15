import LeanCubic.UpperBound.GraphDefs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.GroupTheory.Perm.List
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3.3: Choosing Where a Disagreement Will Close Comparisons

This module formalizes Section 3.3 (including Subsections 3.3(a), 3.3(b), 3.3(c), and 3.3(d):
Lemmas 3.3.1, 3.3.2, 3.3.3, the certificate potential `Φ(G)`, Equation (3.3.1),
Proposition 3.3.4, and Proposition 3.3.5, together with the dense-scale parameters and population
cutoff `K₀` of Section 3.2(a)) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators Classical

/-! ### Physical Matching Scores, Forcing Losses, and Optimal Supporting Subsidies -/

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-- Maximum physical score over all perfect matchings of `G` for an arbitrary matching weight
function `phys : (Buyer ≃ Title) → ℝ`. When `phys = matchingScore A`, this coincides definitionally
with `G.maxMatchingScore hM A`. -/
noncomputable def maxPhysScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) : ℝ :=
  G.perfectMatchings.sup' hM phys

lemma phys_le_maxPhysScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ)
    {M : Buyer ≃ Title} (hmem : M ∈ G.perfectMatchings) :
    phys M ≤ G.maxPhysScore hM phys :=
  Finset.le_sup' phys hmem

lemma exists_max_phys_matching [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) :
    ∃ M ∈ G.perfectMatchings, phys M = G.maxPhysScore hM phys := by
  obtain ⟨M, hmem, heq⟩ := Finset.exists_mem_eq_sup' hM phys
  exact ⟨M, hmem, heq.symm⟩

@[simp]
lemma maxPhysScore_matchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) :
    G.maxPhysScore hM (matchingScore A) = G.maxMatchingScore hM A :=
  rfl

/-- Edge `(i, l)` has physical forcing loss at least `h` under matching weight function `phys`
if every perfect matching of `G` assigning `l` to `i` has weight at most `maxPhysScore - h`. -/
def HasPhysForcingLossAtLeast [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ)
    (h : ℝ) (i : Buyer) (l : Title) : Prop :=
  ∀ M ∈ G.matchingsThrough i l, phys M ≤ G.maxPhysScore hM phys - h

@[simp]
lemma hasPhysForcingLossAtLeast_matchingScore [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    (h : ℝ) (i : Buyer) (l : Title) :
    G.HasPhysForcingLossAtLeast hM (matchingScore A) h i l ↔
      G.HasForcingLossAtLeast hM A h i l :=
  Iff.rfl

/-- Subgraph retained after removing all edges whose physical forcing loss is at least `h`. -/
noncomputable def retainedGraph [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) (h : ℝ) :
    BipOpenGraph Buyer Title :=
  G.filterEdges (fun e => ¬ G.HasPhysForcingLossAtLeast hM phys h e.1 e.2)

@[simp]
lemma mem_retainedGraph_edges [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) (h : ℝ)
    {e : Buyer × Title} :
    e ∈ (G.retainedGraph hM phys h).edges ↔
      e ∈ G.edges ∧ ¬ G.HasPhysForcingLossAtLeast hM phys h e.1 e.2 := by
  simp [retainedGraph, filterEdges]

lemma retainedGraph_edges_subset [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) (h : ℝ) :
    (G.retainedGraph hM phys h).edges ⊆ G.edges :=
  Finset.filter_subset _ _

/-- Every matching `M` of `G` with physical loss strictly below `h` survives completely in
`G.retainedGraph hM phys h`. -/
lemma mem_retainedGraph_perfectMatchings_of_lt [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) {h : ℝ}
    {M : Buyer ≃ Title} (hMm : M ∈ G.perfectMatchings)
    (hlt : G.maxPhysScore hM phys - h < phys M) :
    M ∈ (G.retainedGraph hM phys h).perfectMatchings := by
  rw [mem_perfectMatchings]
  intro i
  rw [mem_retainedGraph_edges]
  refine ⟨(mem_perfectMatchings.mp hMm) i, ?_⟩
  intro hloss
  have hle := hloss M (mem_matchingsThrough.mpr ⟨hMm, rfl⟩)
  linarith

lemma retainedGraph_perfectMatchings_nonempty [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) {h : ℝ} (hh : 0 < h) :
    (G.retainedGraph hM phys h).perfectMatchings.Nonempty := by
  obtain ⟨M, hMm, heq⟩ := G.exists_max_phys_matching hM phys
  exact ⟨M, G.mem_retainedGraph_perfectMatchings_of_lt hM phys hMm (by linarith)⟩

/-- Every surviving edge of `G.retainedGraph hM phys h` lies on a perfect matching of the retained
graph (Section 3.3(d), lines 786–788). -/
lemma retainedGraph_exists_matching_through [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) (h : ℝ) :
    ∀ e ∈ (G.retainedGraph hM phys h).edges,
      ∃ M ∈ (G.retainedGraph hM phys h).perfectMatchings, M e.1 = e.2 := by
  intro e he
  rw [mem_retainedGraph_edges] at he
  rcases he with ⟨_, hnot⟩
  unfold HasPhysForcingLossAtLeast at hnot
  push Not at hnot
  obtain ⟨M, hMth, hlt⟩ := hnot
  rw [mem_matchingsThrough] at hMth
  exact ⟨M, G.mem_retainedGraph_perfectMatchings_of_lt hM phys hMth.1 hlt, hMth.2⟩

/-- Consequently, `G.retainedGraph hM phys h` is elementary if and only if it is connected. -/
lemma retainedGraph_isElementary_iff_connected [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (phys : (Buyer ≃ Title) → ℝ) (h : ℝ) :
    (G.retainedGraph hM phys h).IsElementary ↔
      (G.retainedGraph hM phys h).toSimpleGraph.Connected :=
  ⟨fun hE => hE.1, fun hC => ⟨hC, G.retainedGraph_exists_matching_through hM phys h⟩⟩

/-! #### Longest-Path Supporting Subsidies for Optimal Matchings -/

private def IsArcWalk (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) : List Title → Prop
  | [] => False
  | [_] => True
  | l₁ :: l₂ :: rest => (M.symm l₁, l₂) ∈ G.edges ∧ IsArcWalk G M (l₂ :: rest)

private def arcWalkWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) : List Title → ℝ
  | [] => 0
  | [_] => 0
  | l₁ :: l₂ :: rest =>
      (A (M.symm l₁) l₂ - A (M.symm l₁) l₁) + arcWalkWeight A M (l₂ :: rest)

private lemma isArcWalk_append {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {w₁ w₂ : List Title} {x : Title}
    (hw : IsArcWalk G M (w₁ ++ x :: w₂)) (hne : w₁ ≠ []) :
    IsArcWalk G M (w₁ ++ [x]) ∧ IsArcWalk G M (x :: w₂) := by
  induction w₁ with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append, IsArcWalk] at hw ⊢
      exact ⟨⟨hw.1, trivial⟩, hw.2⟩
    | cons b tl' =>
      simp only [List.cons_append, IsArcWalk] at hw ⊢
      have ⟨h1, h2⟩ := ih hw.2 (List.cons_ne_nil b tl')
      exact ⟨⟨hw.1, h1⟩, h2⟩

private lemma arcWalkWeight_append {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    (w₁ w₂ : List Title) (x : Title) :
    arcWalkWeight A M (w₁ ++ x :: w₂) =
      arcWalkWeight A M (w₁ ++ [x]) + arcWalkWeight A M (x :: w₂) := by
  induction w₁ with
  | nil => simp [arcWalkWeight]
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append, arcWalkWeight]
      ring
    | cons b tl' =>
      change (A (M.symm a) b - A (M.symm a) a) + arcWalkWeight A M ((b :: tl') ++ x :: w₂) =
        ((A (M.symm a) b - A (M.symm a) a) + arcWalkWeight A M ((b :: tl') ++ [x])) +
          arcWalkWeight A M (x :: w₂)
      rw [ih]
      ring

private lemma arcWalkWeight_eq_sum_of_next (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    (z : Title) (σ : Title → Title) :
    ∀ (u : Title) (us : List Title),
      (∀ (a b : Title) (tl₁ tl₂ : List Title),
        u :: us = tl₁ ++ a :: b :: tl₂ → σ a = b) →
      σ ((u :: us).getLast (List.cons_ne_nil u us)) = z →
      arcWalkWeight A M ((u :: us) ++ [z]) =
        ((u :: us).map (fun l => A (M.symm l) (σ l) - A (M.symm l) l)).sum
  | u, [], _, hlast => by
      simp only [List.getLast_singleton] at hlast
      simp [arcWalkWeight, hlast]
  | u, v :: vs, hnext, hlast => by
      have huv : σ u = v := hnext u v [] vs rfl
      have hnext' : ∀ (a b : Title) (tl₁ tl₂ : List Title),
          v :: vs = tl₁ ++ a :: b :: tl₂ → σ a = b := fun a b tl₁ tl₂ hEq =>
        hnext a b (u :: tl₁) tl₂ (by simp [hEq])
      have hlast' : σ ((v :: vs).getLast (List.cons_ne_nil v vs)) = z := by
        simpa using hlast
      have hih := arcWalkWeight_eq_sum_of_next A M z σ v vs hnext' hlast'
      change (A (M.symm u) v - A (M.symm u) u) + arcWalkWeight A M ((v :: vs) ++ [z]) =
        (A (M.symm u) (σ u) - A (M.symm u) u) +
          ((v :: vs).map (fun l => A (M.symm l) (σ l) - A (M.symm l) l)).sum
      rw [huv, hih]

private lemma isArcWalk_edge_of_mem {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    {z : Title} {σ : Title → Title} :
    ∀ (u : Title) (us : List Title),
      IsArcWalk G M ((u :: us) ++ [z]) →
      (∀ (a b : Title) (tl₁ tl₂ : List Title),
        u :: us = tl₁ ++ a :: b :: tl₂ → σ a = b) →
      σ ((u :: us).getLast (List.cons_ne_nil u us)) = z →
      ∀ l ∈ (u :: us), (M.symm l, σ l) ∈ G.edges
  | u, [], hw, _, hlast, l, hl => by
      simp only [List.mem_singleton] at hl
      subst l
      simp only [List.getLast_singleton] at hlast
      simp only [List.singleton_append, IsArcWalk] at hw
      rw [hlast]
      exact hw.1
  | u, v :: vs, hw, hnext, hlast, l, hl => by
      have huv : σ u = v := hnext u v [] vs rfl
      simp only [List.cons_append, IsArcWalk] at hw
      rcases List.mem_cons.mp hl with rfl | hmem
      · rw [huv]
        exact hw.1
      · refine isArcWalk_edge_of_mem v vs hw.2
          (fun a b tl₁ tl₂ hEq => hnext a b (u :: tl₁) tl₂ (by simp [hEq]))
          (by simpa using hlast) l hmem

private lemma formPerm_next_of_split [DecidableEq Title] {C : List Title} (hnodup : C.Nodup)
    {a b : Title} {tl₁ tl₂ : List Title} (hEq : C = tl₁ ++ a :: b :: tl₂) :
    C.formPerm a = b := by
  let n := tl₁.length
  have hn1 : n + 1 < C.length := by
    rw [hEq, List.length_append]
    simp
    omega
  have ha : C[n]'(Nat.lt_of_succ_lt hn1) = a := by
    subst hEq
    simp [n]
  have hb : C[n + 1]'hn1 = b := by
    subst hEq
    have haux : ∀ (l₁ l₂ : List Title) (x y : Title) (h : l₁.length + 1 < (l₁ ++ x :: y :: l₂).length),
        (l₁ ++ x :: y :: l₂)[l₁.length + 1]'h = y := by
      intro l₁ l₂ x y h
      induction l₁ with
      | nil => rfl
      | cons w ws ih =>
        have h' : ws.length + 1 < (ws ++ x :: y :: l₂).length := by simp at h ⊢
        simp [ih h']
    exact haux tl₁ tl₂ a b hn1
  have hfp := List.formPerm_apply_lt_getElem C hnodup n hn1
  rwa [ha, hb] at hfp

private lemma arcWalk_cycle_nonpos [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    (hM : G.perfectMatchings.Nonempty) {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} (hMm : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A)
    {x : Title} {xs : List Title} (hnodup : (x :: xs).Nodup)
    (hwalk : IsArcWalk G M ((x :: xs) ++ [x])) :
    arcWalkWeight A M ((x :: xs) ++ [x]) ≤ 0 := by
  let C := x :: xs
  let σ : Equiv.Perm Title := C.formPerm
  let M' : Buyer ≃ Title := M.trans σ
  have hnext : ∀ (a b : Title) (tl₁ tl₂ : List Title),
      x :: xs = tl₁ ++ a :: b :: tl₂ → σ a = b :=
    fun _ _ _ _ hEq => formPerm_next_of_split hnodup hEq
  have hlast : σ ((x :: xs).getLast (List.cons_ne_nil x xs)) = x :=
    List.formPerm_apply_getLast x xs
  have hM' : M' ∈ G.perfectMatchings := by
    rw [mem_perfectMatchings]
    intro i
    by_cases hmem : M i ∈ C
    · have hedge := isArcWalk_edge_of_mem x xs hwalk hnext hlast (M i) hmem
      rwa [M.symm_apply_apply] at hedge
    · have hfix : σ (M i) = M i := List.formPerm_apply_of_notMem hmem
      change (i, σ (M i)) ∈ G.edges
      rw [hfix]
      exact (mem_perfectMatchings.mp hMm) i
  have hdiff : matchingScore A M' - matchingScore A M = arcWalkWeight A M (C ++ [x]) := by
    rw [arcWalkWeight_eq_sum_of_next A M x σ x xs hnext hlast]
    rw [← List.sum_toFinset _ hnodup]
    unfold matchingScore
    rw [← Finset.sum_sub_distrib]
    have hbij : (∑ i : Buyer, (A i (M' i) - A i (M i))) =
        ∑ l : Title, (A (M.symm l) (σ l) - A (M.symm l) l) := by
      simpa [M'] using (Equiv.sum_comp M.symm (fun i => A i (M' i) - A i (M i))).symm
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [List.mem_toFinset] at hl
    rw [List.formPerm_apply_of_notMem hl, sub_self]
  have hle : matchingScore A M' ≤ matchingScore A M := by
    rw [hopt]
    exact G.matchingScore_le_maxMatchingScore hM A hM'
  linarith

private lemma exists_nodup_arcWalk [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    (hM : G.perfectMatchings.Nonempty) {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} (hMm : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A) :
    ∀ w : List Title, IsArcWalk G M w →
      ∃ w' : List Title, w'.Nodup ∧ w'.head? = w.head? ∧
        IsArcWalk G M w' ∧ arcWalkWeight A M w ≤ arcWalkWeight A M w'
  | [], hw => False.elim hw
  | [x], _ => ⟨[x], List.nodup_singleton x, rfl, trivial, le_rfl⟩
  | x :: y :: ys, hw => by
      obtain ⟨hadj, htail⟩ := hw
      obtain ⟨ws, hnodup_ws, hhead_ws, hwalk_ws, hle_ws⟩ :=
        exists_nodup_arcWalk hM hMm hopt (y :: ys) htail
      rcases ws with _ | ⟨z, zs⟩
      · simp at hhead_ws
      simp only [List.head?_cons, Option.some.injEq] at hhead_ws
      subst z
      have hwalk_x : IsArcWalk G M (x :: y :: zs) := ⟨hadj, hwalk_ws⟩
      have hle_x : arcWalkWeight A M (x :: y :: ys) ≤ arcWalkWeight A M (x :: y :: zs) := by
        simp only [arcWalkWeight]
        linarith
      by_cases hx : x ∈ (y :: zs)
      · obtain ⟨s₁, s₂, hs⟩ := List.append_of_mem hx
        have hnodup_split : (s₁ ++ x :: s₂).Nodup := hs ▸ hnodup_ws
        rcases List.nodup_append.mp hnodup_split with ⟨hnodup_s₁, hnodup_s₂, hd⟩
        have hx_not_s₁ : x ∉ s₁ := fun hmem => hd x hmem x List.mem_cons_self rfl
        have hnodup_cyc : (x :: s₁).Nodup := List.nodup_cons.mpr ⟨hx_not_s₁, hnodup_s₁⟩
        have hwalk_eq : x :: y :: zs = (x :: s₁) ++ (x :: s₂) := by simp [hs]
        rw [hwalk_eq] at hwalk_x hle_x
        have ⟨hcyc_walk, hs₂_walk⟩ := isArcWalk_append hwalk_x (List.cons_ne_nil x s₁)
        have hw_split := arcWalkWeight_append (A := A) (M := M) (x :: s₁) s₂ x
        have hcyc_le := arcWalk_cycle_nonpos hM hMm hopt hnodup_cyc hcyc_walk
        exact ⟨x :: s₂, hnodup_s₂, rfl, hs₂_walk, by linarith⟩
      · exact ⟨x :: y :: zs, List.nodup_cons.mpr ⟨hx, hnodup_ws⟩, rfl, hwalk_x, hle_x⟩

private noncomputable def bellmanFord [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) : ℕ → Title → ℝ
  | 0, _ => 0
  | n + 1, l =>
      max (bellmanFord G A M n l)
        (if hne : (G.neighbors (M.symm l)).Nonempty then
          (G.neighbors (M.symm l)).sup' hne
            (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l')
        else 0)

private lemma bellmanFord_nonneg [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    ∀ (n : ℕ) (l : Title), 0 ≤ bellmanFord G A M n l
  | 0, _ => le_rfl
  | n + 1, l => le_trans (bellmanFord_nonneg G A M n l) (le_max_left _ _)

private lemma exists_arcWalk_eq_bellmanFord [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    ∀ (n : ℕ) (l : Title),
      ∃ w : List Title, w.head? = some l ∧ IsArcWalk G M w ∧
        bellmanFord G A M n l = arcWalkWeight A M w
  | 0, l => ⟨[l], rfl, trivial, rfl⟩
  | n + 1, l => by
      let stepVal :=
        if hne : (G.neighbors (M.symm l)).Nonempty then
          (G.neighbors (M.symm l)).sup' hne
            (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l')
        else 0
      change ∃ w, w.head? = some l ∧ IsArcWalk G M w ∧
        max (bellmanFord G A M n l) stepVal = arcWalkWeight A M w
      rcases max_choice (bellmanFord G A M n l) stepVal with hmax | hmax
      · obtain ⟨w, hhead, hw, heq⟩ := exists_arcWalk_eq_bellmanFord G A M n l
        exact ⟨w, hhead, hw, hmax.trans heq⟩
      · by_cases hne : (G.neighbors (M.symm l)).Nonempty
        · have hstep : stepVal = (G.neighbors (M.symm l)).sup' hne
              (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l') := by
            simp [stepVal, hne]
          obtain ⟨l', hl', hsup⟩ := Finset.exists_mem_eq_sup' hne
            (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l')
          obtain ⟨w, hhead, hw, heq⟩ := exists_arcWalk_eq_bellmanFord G A M n l'
          rcases w with _ | ⟨z, zs⟩
          · simp at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst z
          refine ⟨l :: l' :: zs, rfl, ⟨G.mem_neighbors.mp hl', hw⟩, ?_⟩
          rw [hmax, hstep, hsup, heq]
          rfl
        · have hstep : stepVal = 0 := by simp [stepVal, hne]
          exact ⟨[l], rfl, trivial, hmax.trans hstep⟩

private lemma arcWalkWeight_le_bellmanFord [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    ∀ (n : ℕ) (w : List Title) (l : Title),
      w.head? = some l → IsArcWalk G M w → w.length ≤ n + 1 →
      arcWalkWeight A M w ≤ bellmanFord G A M n l
  | 0, w, l, hhead, _, hlen => by
      rcases w with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hhead
      · exact bellmanFord_nonneg G A M 0 l
      · simp at hlen
  | n + 1, w, l, hhead, hw, hlen => by
      rcases w with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hhead
      · exact bellmanFord_nonneg G A M (n + 1) l
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a
        obtain ⟨hadj, htail⟩ := hw
        have hih := arcWalkWeight_le_bellmanFord G A M n (b :: tl) b rfl htail (by simpa using hlen)
        have hmem : b ∈ G.neighbors (M.symm l) := G.mem_neighbors.mpr hadj
        have hne : (G.neighbors (M.symm l)).Nonempty := ⟨b, hmem⟩
        have hle_sup : (A (M.symm l) b - A (M.symm l) l) + bellmanFord G A M n b ≤
            (G.neighbors (M.symm l)).sup' hne
              (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l') :=
          Finset.le_sup'
            (fun l' => (A (M.symm l) l' - A (M.symm l) l) + bellmanFord G A M n l') hmem
        refine le_trans ?_ (le_max_right (bellmanFord G A M n l) _)
        simp only [hne, ↓reduceDIte, arcWalkWeight]
        linarith

/-- Every maximum-score perfect matching `M` of `G` on score table `A` admits a nonnegative
supporting subsidy vector `p : Title → ℝ` (Section A.1, p. 22, lines 1111–1121). -/
theorem exists_supportingSubsidy_of_maxMatchingScore
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title}
    (hMm : M ∈ G.perfectMatchings) (hopt : matchingScore A M = G.maxMatchingScore hM A) :
    ∃ p : Title → ℝ, G.IsSupportingSubsidy A M p := by
  let k := Fintype.card Title
  refine ⟨bellmanFord G A M k, fun l => bellmanFord_nonneg G A M k l, ?_⟩
  intro i l' hedge
  let l := M i
  have hsymm : M.symm l = i := M.symm_apply_apply i
  have hmem : l' ∈ G.neighbors (M.symm l) := by
    rw [hsymm]
    exact G.mem_neighbors.mpr hedge
  have hne : (G.neighbors (M.symm l)).Nonempty := ⟨l', hmem⟩
  have hstep : (A i l' - A i l) + bellmanFord G A M k l' ≤ bellmanFord G A M (k + 1) l := by
    refine le_trans ?_ (le_max_right (bellmanFord G A M k l) _)
    simp only [hne, ↓reduceDIte]
    have hsup := Finset.le_sup'
      (fun l'' => (A (M.symm l) l'' - A (M.symm l) l) + bellmanFord G A M k l'') hmem
    have hEq : A (M.symm l) l' - A (M.symm l) l = A i l' - A i l := by rw [hsymm]
    linarith
  obtain ⟨w, hhead, hw, heq⟩ := exists_arcWalk_eq_bellmanFord G A M (k + 1) l
  obtain ⟨w', hnodup, hhead', hw', hle'⟩ := exists_nodup_arcWalk hM hMm hopt w hw
  have hlen' : w'.length ≤ k + 1 :=
    le_trans hnodup.length_le_card (Nat.le_succ k)
  have hbf_le : bellmanFord G A M (k + 1) l ≤ bellmanFord G A M k l := by
    rw [heq]
    exact le_trans hle' (arcWalkWeight_le_bellmanFord G A M k w' l (hhead'.trans hhead) hw' hlen')
  linarith

private lemma supportSlack_nonneg {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} {p : Title → ℝ}
    (hp : G.IsSupportingSubsidy A M p) {i : Buyer} {l : Title} (he : (i, l) ∈ G.edges) :
    0 ≤ supportSlack A M p i l := by
  have h := hp.2 i l he
  unfold supportSlack
  linarith

/-- Under any supporting subsidy `p` for an optimal matching `M`, the nonnegative supporting slack
of an open edge `(i, l)` is at most the loss `W(A) - matchingScore A M'` of any perfect matching
`M'` through `(i, l)` (Section 3.3(a), p. 13, lines 625–627). -/
lemma supportSlack_le_of_matchingThrough
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ)
    {M : Buyer ≃ Title} (hopt : matchingScore A M = G.maxMatchingScore hM A)
    {p : Title → ℝ} (hp : G.IsSupportingSubsidy A M p)
    {i : Buyer} {l : Title} {M' : Buyer ≃ Title} (hM' : M' ∈ G.matchingsThrough i l) :
    supportSlack A M p i l ≤ G.maxMatchingScore hM A - matchingScore A M' := by
  rw [mem_matchingsThrough] at hM'
  rcases hM' with ⟨hM'm, rfl⟩
  rw [← hopt, ← sum_supportSlack_matching A M M' p]
  refine Finset.single_le_sum (f := fun i' => supportSlack A M p i' (M' i'))
    (fun i' _ => ?_) (Finset.mem_univ i)
  exact supportSlack_nonneg hp ((mem_perfectMatchings.mp hM'm) i')

end BipOpenGraph

/-! ### Section 3.3(a): Path Certificates over the Rational Function Field and Lemma 3.3.1 -/

/-- The field of rational functions `ℝ(t_l : l ∈ Title)` in one indeterminate `t_l` per title. -/
abbrev RatFuncField (Title : Type*) : Type _ :=
  FractionRing (MvPolynomial Title ℝ)

/-- Indeterminate `t_l ∈ ℝ(t)` associated with title `l`. -/
noncomputable def titleIndet {Title : Type*} (l : Title) : RatFuncField Title :=
  algebraMap (MvPolynomial Title ℝ) (RatFuncField Title) (MvPolynomial.X l)

lemma titleIndet_injective (Title : Type*) : Function.Injective (@titleIndet Title) :=
  (IsFractionRing.injective (MvPolynomial Title ℝ) (RatFuncField Title)).comp
    MvPolynomial.X_injective

/-- Coordinates for the polynomial-and-title equations `f_i(t_l) = y_l`, where buyer `i` has three
polynomial coefficients `(c_{i,0}, c_{i,1}, c_{i,2})` and title `l` has scalar `y_l`. -/
abbrev CertVar (Buyer Title : Type*) : Type _ :=
  (Buyer × Fin 3) ⊕ Title

lemma card_certVar (Buyer Title : Type*) [Fintype Buyer] [Fintype Title] :
    Fintype.card (CertVar Buyer Title) = 3 * Fintype.card Buyer + Fintype.card Title := by
  simp only [CertVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Equation vector for an open incidence `e = (i, l)`, encoding `c_{i,0} + c_{i,1} t_l + c_{i,2} t_l^2 - y_l = 0`. -/
noncomputable def edgeVec {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title]
    (e : Buyer × Title) : CertVar Buyer Title → RatFuncField Title
  | Sum.inl (i, m) => if i = e.1 then (titleIndet e.2) ^ (m : ℕ) else 0
  | Sum.inr l => if l = e.2 then -1 else 0

lemma edgeVec_injective {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title] :
    Function.Injective (@edgeVec Buyer Title _ _) := by
  intro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ h
  have hi : i₁ = i₂ := by
    have h1 := congr_fun h (Sum.inl (i₁, 0))
    simp only [edgeVec, Fin.val_zero, pow_zero, ↓reduceIte] at h1
    split_ifs at h1 with heq
    · exact heq
    · exact False.elim (one_ne_zero h1)
  have hl : l₁ = l₂ := by
    have h2 := congr_fun h (Sum.inr l₁)
    simp only [edgeVec, ↓reduceIte] at h2
    split_ifs at h2 with heq
    · exact heq
    · exact False.elim ((neg_ne_zero.mpr one_ne_zero) h2)
  exact Prod.ext hi hl

/-- Submodule of equation vectors spanned by a finite set of incidences `E`. -/
noncomputable def edgeSpan {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title]
    (E : Finset (Buyer × Title)) :
    Submodule (RatFuncField Title) (CertVar Buyer Title → RatFuncField Title) :=
  Submodule.span (RatFuncField Title) (edgeVec '' (E : Set (Buyer × Title)))

/-- An edge set `I` is certificate-independent if its equation vectors `edgeVec` are linearly
independent over `ℝ(t)` and `I` contains a perfect matching. -/
def IsEdgeSetCertIndependent {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (I : Finset (Buyer × Title)) : Prop :=
  LinearIndependent (RatFuncField Title) (fun e : I => edgeVec e.1) ∧
  (⟨I⟩ : BipOpenGraph Buyer Title).perfectMatchings.Nonempty

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-- Submodule spanned by all open-incidence equations of `G`. -/
noncomputable def edgeSpan [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) :
    Submodule (RatFuncField Title) (CertVar Buyer Title → RatFuncField Title) :=
  LeanCubic.UpperBound.edgeSpan G.edges

/-- `I ⊆ G.edges` is an independent edge set of `G` containing a perfect matching
(Section 3.3(b), p. 13, lines 637–639). -/
def IsCertIndependent [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (I : Finset (Buyer × Title)) : Prop :=
  I ⊆ G.edges ∧ IsEdgeSetCertIndependent I

/-- A path certificate `B` of `G` is a basis of `G`'s open-incidence equations whose edges contain
a perfect matching (Section 3.3(a), p. 12, lines 574–576). -/
def IsPathCertificate [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (B : Finset (Buyer × Title)) : Prop :=
  G.IsCertIndependent B ∧ G.edgeSpan ≤ LeanCubic.UpperBound.edgeSpan B

lemma IsPathCertificate.edgeSpan_eq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {B : Finset (Buyer × Title)} (hB : G.IsPathCertificate B) :
    LeanCubic.UpperBound.edgeSpan B = G.edgeSpan := by
  refine le_antisymm ?_ hB.2
  exact Submodule.span_mono (Set.image_mono hB.1.1)

/-- The edges of any perfect matching `M` of `G` form a `G.IsCertIndependent` set, since their rows
are linearly independent in the title coordinates (Section 3.3(a), lines 575–576). -/
lemma isCertIndependent_matchingEdges [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) :
    G.IsCertIndependent (Finset.univ.image (fun i : Buyer => (i, M i))) := by
  let I_M := Finset.univ.image (fun i : Buyer => (i, M i))
  have hsub : I_M ⊆ G.edges := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact (mem_perfectMatchings.mp hM) i
  have hpm : M ∈ (⟨I_M⟩ : BipOpenGraph Buyer Title).perfectMatchings := by
    rw [mem_perfectMatchings]
    intro i
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨hsub, ?_, ⟨M, hpm⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨⟨i, l⟩, he⟩
  have hl : l = M i := by
    rcases Finset.mem_image.mp he with ⟨i', _, hEq⟩
    injection hEq with hi' hl'
    subst hi'
    exact hl'.symm
  have heval := congr_fun hg (Sum.inr l)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single ⟨(i, l), he⟩] at heval
  · simp only [edgeVec, ↓reduceIte, mul_neg, mul_one, neg_eq_zero] at heval
    exact heval
  · intro ⟨⟨i', l'⟩, he'⟩ _ hne
    have hl' : l' = M i' := by
      rcases Finset.mem_image.mp he' with ⟨i'', _, hEq⟩
      injection hEq with hi'' hl''
      subst hi''
      exact hl''.symm
    have hne_l : l ≠ l' := by
      intro hEq
      apply hne
      apply Subtype.ext
      have hi_eq : i = i' := M.injective (by rw [← hl, ← hl', hEq])
      simp [hi_eq, hEq]
    simp [edgeVec, hne_l]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Every non-spanning `G.IsCertIndependent` set `I` extends by one edge `e ∈ G.edges \ I` to a
larger `G.IsCertIndependent` set `insert e I` (Section 3.3(b), lines 647–648). -/
lemma exists_insert_of_not_isPathCertificate [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {I : Finset (Buyer × Title)} (hI : G.IsCertIndependent I)
    (hnot : ¬ G.IsPathCertificate I) :
    ∃ e ∈ G.edges, e ∉ I ∧ G.IsCertIndependent (insert e I) := by
  have hnot_span : ¬ (G.edgeSpan ≤ LeanCubic.UpperBound.edgeSpan I) := fun h => hnot ⟨hI, h⟩
  unfold edgeSpan LeanCubic.UpperBound.edgeSpan at hnot_span
  rw [Submodule.span_le, Set.not_subset] at hnot_span
  obtain ⟨_, ⟨e, heG, rfl⟩, hnot_mem⟩ := hnot_span
  have heI : e ∉ I := fun hmem =>
    hnot_mem (Submodule.subset_span (Set.mem_image_of_mem edgeVec hmem))
  refine ⟨e, heG, heI, Finset.insert_subset heG hI.1, ?_, ?_⟩
  · have hlin : LinearIndepOn (RatFuncField Title) edgeVec (I : Set (Buyer × Title)) := hI.2.1
    have hins : LinearIndepOn (RatFuncField Title) edgeVec
        (insert e (I : Set (Buyer × Title))) := hlin.insert hnot_mem
    rwa [← Finset.coe_insert] at hins
  · obtain ⟨M, hMm⟩ := hI.2.2
    refine ⟨M, ?_⟩
    rw [mem_perfectMatchings] at hMm ⊢
    intro i
    exact Finset.mem_insert_of_mem (hMm i)

/-- A `G.IsCertIndependent` set `B` is a path certificate of `G` if and only if it is maximal
among `G.IsCertIndependent` sets. -/
theorem isPathCertificate_iff_maximal [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {B : Finset (Buyer × Title)} :
    G.IsPathCertificate B ↔
      G.IsCertIndependent B ∧ ∀ I, G.IsCertIndependent I → B ⊆ I → I = B := by
  constructor
  · rintro ⟨hB, hspan⟩
    refine ⟨hB, fun I hI hsub => ?_⟩
    by_contra hne
    have hpsub : B ⊂ I := ssubset_of_subset_of_ne hsub (Ne.symm hne)
    obtain ⟨e, heI, heB⟩ := Finset.exists_of_ssubset hpsub
    have hlinI : LinearIndepOn (RatFuncField Title) edgeVec (I : Set (Buyer × Title)) := hI.2.1
    have hsub_erase : (B : Set (Buyer × Title)) ⊆ (I.erase e : Set (Buyer × Title)) := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hEq => heB (hEq ▸ hx), hsub hx⟩
    have hlin_ins : LinearIndepOn (RatFuncField Title) edgeVec
        (insert e (I.erase e : Set (Buyer × Title))) := by
      rw [← Finset.coe_insert, Finset.insert_erase heI]
      exact hlinI
    rw [linearIndepOn_insert (by simp)] at hlin_ins
    have he_mem_spanB : edgeVec e ∈ LeanCubic.UpperBound.edgeSpan B :=
      hspan (Submodule.subset_span (Set.mem_image_of_mem edgeVec (hI.1 heI)))
    have he_mem_erase : edgeVec e ∈
        Submodule.span (RatFuncField Title) (edgeVec '' (I.erase e : Set (Buyer × Title))) :=
      Submodule.span_mono (Set.image_mono hsub_erase) he_mem_spanB
    exact hlin_ins.2 he_mem_erase
  · rintro ⟨hB, hmax⟩
    by_contra hnot
    obtain ⟨e, _, heB, hins⟩ := exists_insert_of_not_isPathCertificate hB hnot
    have hEq := hmax (insert e B) hins (Finset.subset_insert e B)
    exact heB (hEq ▸ Finset.mem_insert_self e B)

/-- Existence of a path certificate whenever `G` admits a perfect matching
(Section 3.3(a), lines 575–576). -/
theorem exists_pathCertificate [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) :
    ∃ B : Finset (Buyer × Title), G.IsPathCertificate B := by
  obtain ⟨M, hMm⟩ := hM
  let S := G.edges.powerset.filter G.IsCertIndependent
  have hSne : S.Nonempty := by
    refine ⟨Finset.univ.image (fun i => (i, M i)), ?_⟩
    have hcert := G.isCertIndependent_matchingEdges hMm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcert.1, hcert⟩
  obtain ⟨B, hBS, hmax_card⟩ := S.exists_max_image Finset.card hSne
  have hB : G.IsCertIndependent B := (Finset.mem_filter.mp hBS).2
  refine ⟨B, isPathCertificate_iff_maximal.mpr ⟨hB, fun I hI hsub => ?_⟩⟩
  have hIS : I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI.1, hI⟩
  exact (Finset.eq_of_subset_of_card_le hsub (hmax_card I hIS)).symm

/-- Every path certificate `B` of `G` has cardinality equal to `Module.finrank` of `G.edgeSpan`;
in particular, all path certificates of `G` have the exact same cardinality
(Section 3.3(b), lines 649–650). -/
theorem IsPathCertificate.card_eq_finrank [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {B : Finset (Buyer × Title)} (hB : G.IsPathCertificate B) :
    B.card = Module.finrank (RatFuncField Title) G.edgeSpan := by
  let v : B → G.edgeSpan := fun e =>
    ⟨edgeVec e.1, Submodule.subset_span (Set.mem_image_of_mem edgeVec (hB.1.1 e.2))⟩
  have hlin : LinearIndependent (RatFuncField Title) v := by
    have hcomp : (G.edgeSpan.subtype ∘ v) = (fun e : B => edgeVec e.1) := rfl
    have h1 : LinearIndependent (RatFuncField Title) (G.edgeSpan.subtype ∘ v) := by
      rw [hcomp]
      exact hB.1.2.1
    exact LinearIndependent.of_comp G.edgeSpan.subtype h1
  have hspan : ⊤ ≤ Submodule.span (RatFuncField Title) (Set.range v) := by
    rintro ⟨w, hw⟩ _
    have hwB : w ∈ LeanCubic.UpperBound.edgeSpan B := by rwa [hB.edgeSpan_eq]
    have hmap : LeanCubic.UpperBound.edgeSpan B ≤
        Submodule.map G.edgeSpan.subtype
          (Submodule.span (RatFuncField Title) (Set.range v)) := by
      rw [LeanCubic.UpperBound.edgeSpan, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_map]
      exact ⟨⟨edgeVec e, Submodule.subset_span (Set.mem_image_of_mem _ (hB.1.1 he))⟩,
        Submodule.subset_span ⟨⟨e, he⟩, rfl⟩, rfl⟩
    obtain ⟨u, hu, hEq⟩ := Submodule.mem_map.mp (hmap hwB)
    have hu_eq : u = ⟨w, hw⟩ := Subtype.ext hEq
    rwa [← hu_eq]
  let bas : Module.Basis B (RatFuncField Title) G.edgeSpan := Module.Basis.mk hlin hspan
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe]

lemma IsPathCertificate.card_eq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {B₁ B₂ : Finset (Buyer × Title)}
    (hB₁ : G.IsPathCertificate B₁) (hB₂ : G.IsPathCertificate B₂) :
    B₁.card = B₂.card :=
  hB₁.card_eq_finrank.trans hB₂.card_eq_finrank.symm

/-- Every `IsEdgeSetCertIndependent` edge set contains at most `3 |Buyer| + |Title|` edges
(`= 4 k` when `|Buyer| = |Title| = k`). -/
theorem IsEdgeSetCertIndependent.card_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {I : Finset (Buyer × Title)}
    (hI : IsEdgeSetCertIndependent I) :
    I.card ≤ 3 * Fintype.card Buyer + Fintype.card Title := by
  have h1 := hI.1.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, card_certVar] at h1
  exact h1

lemma IsCertIndependent.card_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    {I : Finset (Buyer × Title)} (hI : G.IsCertIndependent I) :
    I.card ≤ 3 * Fintype.card Buyer + Fintype.card Title :=
  IsEdgeSetCertIndependent.card_le hI.2

/-! #### Proof of Lemma 3.3.1 -/

private lemma exists_quad_coeffs_vanishing_iff [DecidableEq Title]
    (S : Finset Title) (hS : S.card ≤ 2) :
    ∃ c : Fin 3 → RatFuncField Title,
      ∀ l : Title, (c 0 + c 1 * titleIndet l + c 2 * titleIndet l ^ 2 = 0 ↔ l ∈ S) := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    refine ⟨fun m => match m with | 0 => 1 | 1 => 0 | 2 => 0, fun l => ?_⟩
    simp
  · rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, rfl⟩
    refine ⟨fun m => match m with | 0 => -titleIndet a | 1 => 1 | 2 => 0, fun l => ?_⟩
    dsimp only
    rw [one_mul, zero_mul, add_zero, neg_add_eq_zero, eq_comm,
      (titleIndet_injective Title).eq_iff, Finset.mem_singleton]
  · rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨a, b, _, rfl⟩
    refine ⟨fun m => match m with
      | 0 => titleIndet a * titleIndet b
      | 1 => -(titleIndet a + titleIndet b)
      | 2 => 1, fun l => ?_⟩
    dsimp only
    have hfac : titleIndet a * titleIndet b +
        -(titleIndet a + titleIndet b) * titleIndet l + 1 * titleIndet l ^ 2 =
        (titleIndet l - titleIndet a) * (titleIndet l - titleIndet b) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      (titleIndet_injective Title).eq_iff, (titleIndet_injective Title).eq_iff,
      Finset.mem_insert, Finset.mem_singleton]

/-- Induced subgraph of `G.toSimpleGraph` after deleting a set `S` of titles (`G - S`). -/
def deleteTitlesGraph (G : BipOpenGraph Buyer Title) (S : Finset Title) :
    SimpleGraph { v : Buyer ⊕ Title // v ∉ Sum.inr '' (S : Set Title) } :=
  G.toSimpleGraph.induce { v : Buyer ⊕ Title | v ∉ Sum.inr '' (S : Set Title) }

/-- **Lemma 3.3.1 (Preserving paths)** (`res:3.3.1`, p. 12, lines 579–589):
Every path certificate `B` of `G` contains at most `3 |Buyer| + |Title|` edges (`4 k` when
`|Buyer| = |Title| = k`), and for every set `S` of at most two titles, `B - S` and `G - S`
have the exact same connected components (identical reachability on all remaining vertices). -/
theorem lemma_3_3_1 [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {B : Finset (Buyer × Title)}
    (hB : G.IsPathCertificate B) :
    B.card ≤ 3 * Fintype.card Buyer + Fintype.card Title ∧
    ∀ (S : Finset Title), S.card ≤ 2 →
      ∀ u v : { w : Buyer ⊕ Title // w ∉ Sum.inr '' (S : Set Title) },
        ((⟨B⟩ : BipOpenGraph Buyer Title).deleteTitlesGraph S).Reachable u v ↔
          (G.deleteTitlesGraph S).Reachable u v := by
  refine ⟨hB.1.card_le, fun S hS => ?_⟩
  let B_S := (⟨B⟩ : BipOpenGraph Buyer Title).deleteTitlesGraph S
  let G_S := G.deleteTitlesGraph S
  have hmono : B_S ≤ G_S := by
    rintro ⟨x, _⟩ ⟨y, _⟩ hxy
    cases x <;> cases y
    · exact False.elim hxy
    · exact hB.1.1 hxy
    · exact hB.1.1 hxy
    · exact False.elim hxy
  suffices hadj_reach : ∀ x y : { w : Buyer ⊕ Title // w ∉ Sum.inr '' (S : Set Title) },
      G_S.Adj x y → B_S.Reachable x y by
    intro u v
    constructor
    · exact fun h => h.mono hmono
    · intro h
      rcases h with ⟨W⟩
      induction W with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih => exact (hadj_reach _ _ hadj).trans ih
  suffices hbuyer_title : ∀ (i : Buyer) (l : Title) (hl : l ∉ S),
      (i, l) ∈ G.edges →
      B_S.Reachable ⟨Sum.inl i, by simp⟩ ⟨Sum.inr l, by simpa using hl⟩ by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact False.elim hadj
      | inr l' =>
        have hl' : l' ∉ S := fun h => hy ⟨l', h, rfl⟩
        exact hbuyer_title i l' hl' hadj
    | inr l =>
      cases y with
      | inl i' =>
        have hl : l ∉ S := fun h => hx ⟨l, h, rfl⟩
        exact (hbuyer_title i' l hl hadj).symm
      | inr l' => exact False.elim hadj
  intro i l hl hedge
  by_contra hnot_reach
  obtain ⟨c, hc⟩ := exists_quad_coeffs_vanishing_iff S hS
  let i_v : { w : Buyer ⊕ Title // w ∉ Sum.inr '' (S : Set Title) } := ⟨Sum.inl i, by simp⟩
  let inComp : Buyer ⊕ Title → Prop := fun w =>
    ∃ hw : w ∉ Sum.inr '' (S : Set Title), B_S.Reachable i_v ⟨w, hw⟩
  let u : CertVar Buyer Title → RatFuncField Title
    | Sum.inl (i', m) => if inComp (Sum.inl i') then c m else 0
    | Sum.inr l' =>
        if inComp (Sum.inr l') then c 0 + c 1 * titleIndet l' + c 2 * titleIndet l' ^ 2 else 0
  let φ : (CertVar Buyer Title → RatFuncField Title) →ₗ[RatFuncField Title] RatFuncField Title :=
    { toFun := fun w => ∑ v : CertVar Buyer Title, w v * u v
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hφ_edge : ∀ e : Buyer × Title,
      φ (edgeVec e) =
        u (Sum.inl (e.1, 0)) + titleIndet e.2 * u (Sum.inl (e.1, 1)) +
        titleIndet e.2 ^ 2 * u (Sum.inl (e.1, 2)) - u (Sum.inr e.2) := by
    intro ⟨i', l'⟩
    change (∑ v : CertVar Buyer Title, edgeVec (i', l') v * u v) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsum1 : (∑ x : Buyer, ∑ m : Fin 3, edgeVec (i', l') (Sum.inl (x, m)) * u (Sum.inl (x, m))) =
        ∑ m : Fin 3, edgeVec (i', l') (Sum.inl (i', m)) * u (Sum.inl (i', m)) := by
      refine Finset.sum_eq_single i' (fun x _ hx => ?_) (fun h => False.elim (h (Finset.mem_univ _)))
      exact Finset.sum_eq_zero fun m _ => by simp [edgeVec, hx]
    have hsum2 : (∑ y : Title, edgeVec (i', l') (Sum.inr y) * u (Sum.inr y)) = - u (Sum.inr l') := by
      rw [Finset.sum_eq_single l']
      · simp [edgeVec]
      · intro y _ hy
        simp [edgeVec, hy]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hsum1, hsum2, Fin.sum_univ_three]
    simp only [edgeVec, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
      Fin.val_two]
    ring
  have hker_B : LeanCubic.UpperBound.edgeSpan B ≤ LinearMap.ker φ := by
    rw [LeanCubic.UpperBound.edgeSpan, Submodule.span_le]
    rintro _ ⟨⟨i', l'⟩, heB, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ_edge (i', l')]
    by_cases hl' : l' ∈ S
    · have hnot_l' : ¬ inComp (Sum.inr l') := by
        rintro ⟨hw, _⟩
        exact hw ⟨l', hl', rfl⟩
      have hvan : c 0 + c 1 * titleIndet l' + c 2 * titleIndet l' ^ 2 = 0 := (hc l').mpr hl'
      simp only [u, hnot_l', ↓reduceIte, sub_zero]
      by_cases hi' : inComp (Sum.inl i')
      · simp only [hi', ↓reduceIte]
        linear_combination hvan
      · simp [hi']
    · have hadjB : B_S.Adj ⟨Sum.inl i', by simp⟩ ⟨Sum.inr l', by simpa using hl'⟩ := heB
      have hiff : inComp (Sum.inl i') ↔ inComp (Sum.inr l') := by
        constructor
        · rintro ⟨_, hr⟩
          exact ⟨by simpa using hl', hr.trans hadjB.reachable⟩
        · rintro ⟨_, hr⟩
          exact ⟨by simp, hr.trans hadjB.symm.reachable⟩
      by_cases hi' : inComp (Sum.inl i')
      · have hl'_in : inComp (Sum.inr l') := hiff.mp hi'
        simp only [u, hi', hl'_in, ↓reduceIte]
        ring
      · have hl'_not : ¬ inComp (Sum.inr l') := fun h => hi' (hiff.mpr h)
        simp [u, hi', hl'_not]
  have he_ker : edgeVec (i, l) ∈ LinearMap.ker φ :=
    hker_B (hB.2 (Submodule.subset_span (Set.mem_image_of_mem edgeVec hedge)))
  rw [LinearMap.mem_ker, hφ_edge (i, l)] at he_ker
  have hi_in : inComp (Sum.inl i) := ⟨by simp, SimpleGraph.Reachable.refl i_v⟩
  have hl_not : ¬ inComp (Sum.inr l) := by
    rintro ⟨hw, hr⟩
    exact hnot_reach hr
  simp only [u, hi_in, hl_not, ↓reduceIte, sub_zero] at he_ker
  have hzero : c 0 + c 1 * titleIndet l + c 2 * titleIndet l ^ 2 = 0 := by
    linear_combination he_ker
  exact hl ((hc l).mp hzero)

/-! #### Single-Vertex Deletion Connectivity, Caro–Wei Greedy Independent Set, and Lemma 3.3.2 -/

/-- Induced subgraph of `G.toSimpleGraph` after deleting a set `S` of buyers. -/
def deleteBuyersGraph (G : BipOpenGraph Buyer Title) (S : Finset Buyer) :
    SimpleGraph { v : Buyer ⊕ Title // v ∉ Sum.inl '' (S : Set Buyer) } :=
  G.toSimpleGraph.induce { v : Buyer ⊕ Title | v ∉ Sum.inl '' (S : Set Buyer) }

/-- Transpose of a bipartite open graph, exchanging `Buyer` and `Title`. -/
def transpose [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) : BipOpenGraph Title Buyer :=
  ⟨G.edges.image Prod.swap⟩

@[simp]
lemma mem_transpose_edges [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {l : Title} {i : Buyer} :
    (l, i) ∈ G.transpose.edges ↔ (i, l) ∈ G.edges := by
  simp [transpose]

lemma IsElementary.transpose [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    (hElem : G.IsElementary) : G.transpose.IsElementary := by
  refine ⟨?_, ?_⟩
  · let iso : G.toSimpleGraph ≃g G.transpose.toSimpleGraph :=
      { toEquiv := Equiv.sumComm Buyer Title
        map_rel_iff' := by
          rintro (i₁ | l₁) (i₂ | l₂) <;> simp [toSimpleGraph] }
    exact hElem.1.map iso.toHom iso.surjective
  · intro ⟨l, i⟩ hmem
    rw [mem_transpose_edges] at hmem
    obtain ⟨M, hMm, hMi⟩ := hElem.2 (i, l) hmem
    refine ⟨M.symm, ?_, ?_⟩
    · rw [mem_perfectMatchings] at hMm ⊢
      intro l'
      rw [mem_transpose_edges]
      simpa using hMm (M.symm l')
    · dsimp only at hMi ⊢
      rw [← hMi, M.symm_apply_apply]

/-- Deleting any single title `l₀` from an elementary graph `G` with `|Buyer| = |Title|` leaves
the graph connected (Section 3.3(a), Proof of Lemma 3.3.2, lines 597–600). -/
theorem IsElementary.connected_delete_single_title
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary)
    (hcard : Fintype.card Buyer = Fintype.card Title) (l₀ : Title) :
    (G.deleteTitlesGraph {l₀}).Connected := by
  let S₀ : Finset Title := {l₀}
  let H := G.deleteTitlesGraph S₀
  have hposT : 0 < Fintype.card Title := Fintype.card_pos_iff.mpr ⟨l₀⟩
  have hposB : 0 < Fintype.card Buyer := hcard.symm ▸ hposT
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hposB
  have hneV : Nonempty { v : Buyer ⊕ Title // v ∉ Sum.inr '' (S₀ : Set Title) } :=
    ⟨⟨Sum.inl i₀, by simp⟩⟩
  have hex_neigh : ∀ (w z : Buyer ⊕ Title) (W : G.toSimpleGraph.Walk w z),
      z = Sum.inr l₀ →
      ∀ (hw : w ∉ Sum.inr '' (S₀ : Set Title)),
      ∃ i : Buyer, (i, l₀) ∈ G.edges ∧ H.Reachable ⟨w, hw⟩ ⟨Sum.inl i, by simp⟩ := by
    intro w z W
    induction W with
    | nil =>
      intro hz hw
      subst hz
      simp [S₀] at hw
    | @cons u v _ hadj W' ih =>
      intro hz hu
      by_cases hv : v = Sum.inr l₀
      · subst hv
        cases u with
        | inl i => exact ⟨i, hadj, SimpleGraph.Reachable.refl _⟩
        | inr l => exact False.elim hadj
      · have hv' : v ∉ Sum.inr '' (S₀ : Set Title) := by simp [S₀, hv]
        have hadjH : H.Adj ⟨u, hu⟩ ⟨v, hv'⟩ := hadj
        obtain ⟨i, hedge, hreach⟩ := ih hz hv'
        exact ⟨i, hedge, hadjH.reachable.trans hreach⟩
  let buyersIn : H.ConnectedComponent → Finset Buyer := fun C =>
    Finset.univ.filter (fun i => H.connectedComponentMk ⟨Sum.inl i, by simp⟩ = C)
  let titlesIn : H.ConnectedComponent → Finset Title := fun C =>
    (Finset.univ.erase l₀).filter (fun l =>
      ∃ hl : (Sum.inr l : Buyer ⊕ Title) ∉ Sum.inr '' (S₀ : Set Title),
        H.connectedComponentMk ⟨Sum.inr l, hl⟩ = C)
  have hexcess : ∀ C : H.ConnectedComponent, (titlesIn C).card + 1 ≤ (buyersIn C).card := by
    intro C
    obtain ⟨u, hCu⟩ := Quot.exists_rep C
    have hCu' : H.connectedComponentMk u = C := hCu
    rw [← hCu']
    obtain ⟨W⟩ := hElem.1.preconnected u.1 (Sum.inr l₀)
    obtain ⟨i_C, hedge, hreach⟩ := hex_neigh u.1 (Sum.inr l₀) W rfl u.2
    have hi_mem : i_C ∈ buyersIn (H.connectedComponentMk u) := by
      simp only [buyersIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
    obtain ⟨M, hMm, hMi⟩ := hElem.2 (i_C, l₀) hedge
    have hmaps : Set.MapsTo M.symm (titlesIn (H.connectedComponentMk u))
        ((buyersIn (H.connectedComponentMk u)).erase i_C) := by
      intro l hl
      rw [Finset.mem_coe, Finset.mem_filter] at hl
      rcases hl with ⟨hl_er, hl_not, hl_comp⟩
      have hl_ne : l ≠ l₀ := (Finset.mem_erase.mp hl_er).1
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hEq
        apply hl_ne
        calc
          l = M (M.symm l) := (M.apply_symm_apply l).symm
          _ = M i_C := by rw [hEq]
          _ = l₀ := hMi
      · simp only [buyersIn, Finset.mem_filter, Finset.mem_univ, true_and]
        have hedge_l : (M.symm l, l) ∈ G.edges := by
          simpa using (mem_perfectMatchings.mp hMm) (M.symm l)
        have hadjH : H.Adj ⟨Sum.inl (M.symm l), by simp⟩ ⟨Sum.inr l, hl_not⟩ := hedge_l
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable).trans hl_comp
    have hcard_le : (titlesIn (H.connectedComponentMk u)).card ≤
        ((buyersIn (H.connectedComponentMk u)).erase i_C).card :=
      Finset.card_le_card_of_injOn M.symm hmaps M.symm.injective.injOn
    have herase := Finset.card_erase_add_one hi_mem
    omega
  have hsum_buyers : (∑ C : H.ConnectedComponent, (buyersIn C).card) = Fintype.card Buyer := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun i : Buyer => H.connectedComponentMk ⟨Sum.inl i, by simp⟩)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [buyersIn] using h.symm
  have hsum_titles :
      (∑ C : H.ConnectedComponent, (titlesIn C).card) = Fintype.card Title - 1 := by
    let fT : Title → H.ConnectedComponent := fun l =>
      if hl : l = l₀ then H.connectedComponentMk ⟨Sum.inl i₀, by simp⟩
      else H.connectedComponentMk ⟨Sum.inr l, by simp [S₀, hl]⟩
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fT) (s := Finset.univ.erase l₀) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hcongr : ∀ C : H.ConnectedComponent,
        ((Finset.univ.erase l₀).filter (fun l => fT l = C)) = titlesIn C := by
      intro C
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, titlesIn, fT]
      by_cases hl : l = l₀
      · simp [hl]
      · simp [S₀, hl]
    simp only [hcongr] at h
    rw [← h, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ]
  have hsum_ineq :
      (∑ C : H.ConnectedComponent, ((titlesIn C).card + 1)) ≤
        ∑ C : H.ConnectedComponent, (buyersIn C).card :=
    Finset.sum_le_sum fun C _ => hexcess C
  rw [Finset.sum_add_distrib, hsum_titles, hsum_buyers, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hsum_ineq
  have hcc_le : Fintype.card H.ConnectedComponent ≤ 1 := by omega
  have _ : Nonempty { v : Buyer ⊕ Title // v ∉ Sum.inr '' (S₀ : Set Title) } := hneV
  refine ⟨fun u v => ?_⟩
  apply SimpleGraph.ConnectedComponent.exact
  have hsub : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcc_le
  exact Subsingleton.elim _ _

/-- Dual version: deleting any single buyer `i₀` from an elementary graph `G` with
`|Buyer| = |Title|` leaves the graph connected (Section 3.3(a), line 600). -/
theorem IsElementary.connected_delete_single_buyer
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary)
    (hcard : Fintype.card Buyer = Fintype.card Title) (i₀ : Buyer) :
    (G.deleteBuyersGraph {i₀}).Connected := by
  have hconn := hElem.transpose.connected_delete_single_title hcard.symm i₀
  let S₀ : Finset Buyer := {i₀}
  let eV : { v : Title ⊕ Buyer // v ∉ Sum.inr '' (S₀ : Set Buyer) } ≃
      { v : Buyer ⊕ Title // v ∉ Sum.inl '' (S₀ : Set Buyer) } :=
    { toFun := fun ⟨v, hv⟩ => ⟨Equiv.sumComm Title Buyer v, by
        rcases v with l | i
        · simp
        · simpa [S₀] using hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨Equiv.sumComm Buyer Title v, by
        rcases v with i | l
        · simpa [S₀] using hv
        · simp⟩
      left_inv := fun ⟨v, _⟩ => by rcases v with l | i <;> rfl
      right_inv := fun ⟨v, _⟩ => by rcases v with i | l <;> rfl }
  let iso : G.transpose.deleteTitlesGraph S₀ ≃g G.deleteBuyersGraph S₀ :=
    { toEquiv := eV
      map_rel_iff' := by
        rintro ⟨v₁, _⟩ ⟨v₂, _⟩
        rcases v₁ with l₁ | i₁ <;> rcases v₂ with l₂ | i₂ <;>
          simp [deleteTitlesGraph, deleteBuyersGraph, toSimpleGraph, eV] }
  exact hconn.map iso.toHom iso.surjective

/-! #### Deterministic Caro–Wei Independent Set Bound -/

private def degIn {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (v : V) : ℕ :=
  (U.filter (H.Adj v)).card

private noncomputable def caroWeiSum {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℝ :=
  ∑ u ∈ U, (1 : ℝ) / ((degIn H U u : ℝ) + 1)

private lemma exists_indepSet_ge_caroWeiSum {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ U : Finset V,
      ∃ X ⊆ U, (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) ∧ caroWeiSum H U ≤ (X.card : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ X ⊆ U, (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) ∧ caroWeiSum H U ≤ (X.card : ℝ) from
    fun U => h U.card U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hcard
    by_cases hne : U.Nonempty
    · obtain ⟨v, hvU, hmin⟩ := U.exists_min_image (degIn H U) hne
      let d := degIn H U v
      let N_v := insert v (U.filter (H.Adj v))
      let U' := U \ N_v
      have hNv_sub : N_v ⊆ U :=
        Finset.insert_subset hvU (Finset.filter_subset _ _)
      have hv_not_filt : v ∉ U.filter (H.Adj v) := by simp
      have hNv_card : N_v.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_filt]
        rfl
      have hU'_lt : U'.card < n := by
        rw [← hcard]
        have h1 : U'.card + N_v.card = U.card := Finset.card_sdiff_add_card_eq_card hNv_sub
        omega
      obtain ⟨X', hX'sub, hX'ind, hX'bound⟩ := ih U'.card hU'_lt U' rfl
      have hv_not_X' : v ∉ X' := by
        intro hvX'
        have hvU' := hX'sub hvX'
        rw [Finset.mem_sdiff] at hvU'
        exact hvU'.2 (Finset.mem_insert_self v _)
      refine ⟨insert v X', Finset.insert_subset hvU (hX'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact H.loopless.irrefl _ hadj
        · have hyU' := hX'sub hy'
          rw [Finset.mem_sdiff] at hyU'
          exact hyU'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU'.1, hadj⟩))
        · have hxU' := hX'sub hx'
          rw [Finset.mem_sdiff] at hxU'
          exact hxU'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU'.1, hadj.symm⟩))
        · exact hX'ind x hx' y hy' hadj
      · rw [Finset.card_insert_of_notMem hv_not_X', Nat.cast_add, Nat.cast_one]
        have hdisj : Disjoint U' N_v := Finset.sdiff_disjoint
        have hunion : U' ∪ N_v = U := Finset.sdiff_union_of_subset hNv_sub
        have hsplit : caroWeiSum H U =
            (∑ u ∈ U', (1 : ℝ) / ((degIn H U u : ℝ) + 1)) +
            (∑ u ∈ N_v, (1 : ℝ) / ((degIn H U u : ℝ) + 1)) := by
          unfold caroWeiSum
          rw [← hunion, Finset.sum_union hdisj, hunion]
        have hpart1 : (∑ u ∈ U', (1 : ℝ) / ((degIn H U u : ℝ) + 1)) ≤ caroWeiSum H U' := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hdeg_le : degIn H U' u ≤ degIn H U u :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hpos : (0 : ℝ) < (degIn H U' u : ℝ) + 1 := by positivity
          have hcast_le : ((degIn H U' u : ℝ) + 1) ≤ (degIn H U u : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hdeg_le 1
          exact one_div_le_one_div_of_le hpos hcast_le
        have hpart2 : (∑ u ∈ N_v, (1 : ℝ) / ((degIn H U u : ℝ) + 1)) ≤ 1 := by
          have hle_each : ∀ u ∈ N_v,
              (1 : ℝ) / ((degIn H U u : ℝ) + 1) ≤ (1 : ℝ) / ((d : ℝ) + 1) := by
            intro u hu
            have hd_le : d ≤ degIn H U u := hmin u (hNv_sub hu)
            have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
            have hcast : ((d : ℝ) + 1) ≤ (degIn H U u : ℝ) + 1 := by
              exact_mod_cast Nat.add_le_add_right hd_le 1
            exact one_div_le_one_div_of_le hpos hcast
          calc
            (∑ u ∈ N_v, (1 : ℝ) / ((degIn H U u : ℝ) + 1))
                ≤ ∑ _u ∈ N_v, (1 : ℝ) / ((d : ℝ) + 1) := Finset.sum_le_sum hle_each
            _ = (N_v.card : ℝ) * ((1 : ℝ) / ((d : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = 1 := by
                rw [hNv_card]
                push_cast
                have hne0 : ((d : ℝ) + 1) ≠ 0 := by positivity
                exact mul_one_div_cancel hne0
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
      · simp
      · simp [caroWeiSum]

private lemma sq_card_le_sum_mul_sum_inv {V : Type*} (U : Finset V) (a : V → ℝ)
    (ha : ∀ u ∈ U, 0 < a u) :
    ((U.card : ℝ) ^ 2) ≤ (∑ u ∈ U, a u) * (∑ u ∈ U, (1 : ℝ) / a u) := by
  have hpair : ∀ u ∈ U, ∀ v ∈ U, (2 : ℝ) ≤ a u * ((1 : ℝ) / a v) + a v * ((1 : ℝ) / a u) := by
    intro u hu v hv
    have hau := ha u hu
    have hav := ha v hv
    have hdiff : a u * ((1 : ℝ) / a v) + a v * ((1 : ℝ) / a u) - 2 =
        (a u - a v) ^ 2 / (a u * a v) := by
      field_simp
      ring
    have hnn : 0 ≤ (a u - a v) ^ 2 / (a u * a v) :=
      div_nonneg (sq_nonneg _) (mul_pos hau hav).le
    linarith
  have hsum2 : (∑ _u ∈ U, ∑ _v ∈ U, (2 : ℝ)) ≤
      ∑ u ∈ U, ∑ v ∈ U, (a u * ((1 : ℝ) / a v) + a v * ((1 : ℝ) / a u)) :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair u hu v hv
  have hlhs : (∑ _u ∈ U, ∑ _v ∈ U, (2 : ℝ)) = 2 * ((U.card : ℝ) ^ 2) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrhs : (∑ u ∈ U, ∑ v ∈ U, (a u * ((1 : ℝ) / a v) + a v * ((1 : ℝ) / a u))) =
      2 * ((∑ u ∈ U, a u) * (∑ v ∈ U, (1 : ℝ) / a v)) := by
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ u ∈ U, ∑ v ∈ U, a u * ((1 : ℝ) / a v)) =
        (∑ u ∈ U, a u) * (∑ v ∈ U, (1 : ℝ) / a v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    have h2 : (∑ u ∈ U, ∑ v ∈ U, a v * ((1 : ℝ) / a u)) =
        (∑ u ∈ U, a u) * (∑ v ∈ U, (1 : ℝ) / a v) := by
      rw [Finset.sum_comm]
      exact h1
    rw [h1, h2]
    ring
  linarith

/-- **Lemma 3.3.2 (Eligible titles with surviving paths)** (`res:3.3.2`, p. 12, lines 591–610):
Among `p` titles `T` incident to one buyer `r` of an elementary graph `G` on `k` buyers and `k`
titles, there exists a subset `X ⊆ T` of size at least `p^2 / (p + 4 k)` such that deleting any
subset `Y ⊆ X` leaves `G - Y` connected. -/
theorem lemma_3_3_2 [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary)
    {k : ℕ} (hkB : Fintype.card Buyer = k) (hkT : Fintype.card Title = k)
    (r : Buyer) (T : Finset Title) (hT : T ⊆ G.neighbors r)
    {p : ℕ} (hp : T.card = p) :
    ∃ X ⊆ T,
      ((p : ℝ) ^ 2) / ((p : ℝ) + 4 * (k : ℝ)) ≤ (X.card : ℝ) ∧
      ∀ Y ⊆ X, (G.deleteTitlesGraph Y).Connected := by
  let G_T := G.deleteTitlesGraph T
  let r_T : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (T : Set Title) } := ⟨Sum.inl r, by simp⟩
  let C_r := G_T.connectedComponentMk r_T
  let compBoundary : G_T.ConnectedComponent → Finset Title := fun C =>
    T.filter (fun l =>
      ∃ u : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (T : Set Title) },
        G_T.connectedComponentMk u = C ∧ G.toSimpleGraph.Adj u.1 (Sum.inr l))
  have hwalk_hit : ∀ (z : Buyer ⊕ Title) (v : Buyer ⊕ Title)
      (W : G.toSimpleGraph.Walk v z) (hv : v ∉ Sum.inr '' (T : Set Title)),
      (∃ hz : z ∉ Sum.inr '' (T : Set Title), G_T.Reachable ⟨v, hv⟩ ⟨z, hz⟩) ∨
      ∃ l ∈ compBoundary (G_T.connectedComponentMk ⟨v, hv⟩), Sum.inr l ∈ W.support := by
    intro z v W
    induction W with
    | nil =>
      intro hv
      exact Or.inl ⟨hv, SimpleGraph.Reachable.refl _⟩
    | @cons a b _ hadj W' ih =>
      intro ha
      by_cases hb : b ∉ Sum.inr '' (T : Set Title)
      · have hadjT : G_T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
        have hcomp_eq : G_T.connectedComponentMk ⟨b, hb⟩ = G_T.connectedComponentMk ⟨a, ha⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr hadjT.symm.reachable
        rcases ih hb with ⟨hz, hreach⟩ | ⟨l, hl_mem, hl_supp⟩
        · exact Or.inl ⟨hz, hadjT.reachable.trans hreach⟩
        · rw [hcomp_eq] at hl_mem
          exact Or.inr ⟨l, hl_mem, List.mem_cons_of_mem _ hl_supp⟩
      · simp only [Set.mem_image, Finset.mem_coe, not_exists, not_and, Classical.not_forall,
          Classical.not_not] at hb
        rcases hb with ⟨l, hlT, hb_eq⟩
        subst hb_eq
        refine Or.inr ⟨l, ?_, ?_⟩
        · simp only [compBoundary, Finset.mem_filter]
          exact ⟨hlT, ⟨⟨a, ha⟩, rfl, hadj⟩⟩
        · exact List.mem_cons_of_mem _ W'.start_mem_support
  have htwo_neigh : ∀ C : G_T.ConnectedComponent, C ≠ C_r →
      ∃ p_l : Title × Title,
        p_l.1 ∈ compBoundary C ∧ p_l.2 ∈ compBoundary C ∧ p_l.1 ≠ p_l.2 := by
    intro C hC_ne
    obtain ⟨v, rfl⟩ := Quot.exists_rep C
    have hnot_reach : ¬ G_T.Reachable v r_T := fun hr =>
      hC_ne (SimpleGraph.ConnectedComponent.eq.mpr hr)
    obtain ⟨W₁⟩ := hElem.1.preconnected v.1 (Sum.inl r)
    have hhit₁ := hwalk_hit (Sum.inl r) v.1 W₁ v.2
    rcases hhit₁ with ⟨_, hr⟩ | ⟨l₁, hl₁_mem, _⟩
    · exact False.elim (hnot_reach hr)
    · have hconn₁ := hElem.connected_delete_single_title (hkB.trans hkT.symm) l₁
      let S₁ : Finset Title := {l₁}
      have hv_ne₁ : v.1 ∉ Sum.inr '' (S₁ : Set Title) := by
        have hl₁T : l₁ ∈ T := (Finset.mem_filter.mp hl₁_mem).1
        intro hmem
        simp only [S₁, Finset.coe_singleton, Set.image_singleton, Set.mem_singleton_iff] at hmem
        exact v.2 ⟨l₁, hl₁T, hmem.symm⟩
      obtain ⟨W₂⟩ := hconn₁.preconnected ⟨v.1, hv_ne₁⟩ ⟨Sum.inl r, by simp⟩
      let hom₁ : G.deleteTitlesGraph S₁ →g G.toSimpleGraph :=
        ⟨Subtype.val, fun h => h⟩
      let W₂' : G.toSimpleGraph.Walk v.1 (Sum.inl r) := W₂.map hom₁
      rcases hwalk_hit (Sum.inl r) v.1 W₂' v.2 with ⟨_, hr⟩ | ⟨l₂, hl₂_mem, hl₂_supp⟩
      · exact False.elim (hnot_reach hr)
      · have hl₂_ne : l₁ ≠ l₂ := by
          intro hEq
          subst hEq
          have hsupp_eq : W₂'.support = W₂.support.map Subtype.val :=
            SimpleGraph.Walk.support_map hom₁ W₂
          rw [hsupp_eq] at hl₂_supp
          rcases List.mem_map.mp hl₂_supp with ⟨⟨w, hw⟩, _, hw_eq⟩
          exact hw ⟨l₁, Finset.mem_singleton_self l₁, hw_eq.symm⟩
        exact ⟨(l₁, l₂), hl₁_mem, hl₂_mem, hl₂_ne⟩
  let otherComps : Finset G_T.ConnectedComponent := Finset.univ.erase C_r
  let chosenPair : { C : G_T.ConnectedComponent // C ∈ otherComps } → Title × Title :=
    fun C => Classical.choose (htwo_neigh C.1 (Finset.ne_of_mem_erase C.2))
  have hchosen_spec : ∀ C : { C : G_T.ConnectedComponent // C ∈ otherComps },
      (chosenPair C).1 ∈ compBoundary C.1 ∧
      (chosenPair C).2 ∈ compBoundary C.1 ∧
      (chosenPair C).1 ≠ (chosenPair C).2 :=
    fun C => Classical.choose_spec (htwo_neigh C.1 (Finset.ne_of_mem_erase C.2))
  let pairs : Finset (Title × Title) := Finset.univ.image chosenPair
  have hpairs_card : pairs.card ≤ 2 * k := by
    calc
      pairs.card ≤ Fintype.card { C : G_T.ConnectedComponent // C ∈ otherComps } :=
        Finset.card_image_le
      _ = otherComps.card := Fintype.card_coe otherComps
      _ ≤ Fintype.card G_T.ConnectedComponent := Finset.card_le_univ _
      _ ≤ Fintype.card { v : Buyer ⊕ Title // v ∉ Sum.inr '' (T : Set Title) } :=
        Fintype.card_le_of_surjective G_T.connectedComponentMk Quot.exists_rep
      _ ≤ Fintype.card (Buyer ⊕ Title) := Fintype.card_subtype_le _
      _ = 2 * k := by rw [Fintype.card_sum, hkB, hkT]; omega
  let H_mark : SimpleGraph Title :=
    { Adj := fun x y => (x, y) ∈ pairs ∨ (y, x) ∈ pairs
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with h1 | h1 <;>
        · rcases Finset.mem_image.mp h1 with ⟨C, _, hEq⟩
          have hne := (hchosen_spec C).2.2
          rw [hEq] at hne
          exact hne rfl⟩ }
  obtain ⟨X, hXT, hXind, hXcw⟩ := exists_indepSet_ge_caroWeiSum H_mark T
  refine ⟨X, hXT, ?_, ?_⟩
  · by_cases hp0 : p = 0
    · subst hp0
      simp
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hdeg_sum : (∑ u ∈ T, degIn H_mark T u) ≤ 4 * k := by
        have hprod_eq : (∑ u ∈ T, degIn H_mark T u) =
            ((T ×ˢ T).filter (fun q => H_mark.Adj q.1 q.2)).card := by
          unfold degIn
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
        rw [hprod_eq]
        have hsub_pairs : (T ×ˢ T).filter (fun q => H_mark.Adj q.1 q.2) ⊆
            pairs ∪ pairs.image Prod.swap := by
          intro ⟨x, y⟩ hxy
          rw [Finset.mem_filter] at hxy
          rw [Finset.mem_union]
          rcases hxy.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Finset.mem_image.mpr ⟨(y, x), h2, rfl⟩)
        calc
          ((T ×ˢ T).filter (fun q => H_mark.Adj q.1 q.2)).card
              ≤ (pairs ∪ pairs.image Prod.swap).card := Finset.card_le_card hsub_pairs
          _ ≤ pairs.card + (pairs.image Prod.swap).card := Finset.card_union_le _ _
          _ ≤ pairs.card + pairs.card := Nat.add_le_add_left Finset.card_image_le _
          _ ≤ 4 * k := by omega
      let a : Title → ℝ := fun u => (degIn H_mark T u : ℝ) + 1
      have ha_pos : ∀ u ∈ T, 0 < a u := fun _ _ => by dsimp [a]; positivity
      have hcs := sq_card_le_sum_mul_sum_inv T a ha_pos
      have hsum_a_pos : 0 < ∑ u ∈ T, a u :=
        Finset.sum_pos ha_pos (Finset.card_pos.mp (by omega))
      have hsum_a_le : (∑ u ∈ T, a u) ≤ (p : ℝ) + 4 * (k : ℝ) := by
        have h1 : (∑ u ∈ T, a u) = ((∑ u ∈ T, degIn H_mark T u : ℕ) : ℝ) + (T.card : ℝ) := by
          simp [a, Finset.sum_add_distrib]
        rw [h1, hp]
        have h2 : ((∑ u ∈ T, degIn H_mark T u : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
          exact_mod_cast hdeg_sum
        linarith
      have hdiv_le : ((p : ℝ) ^ 2) / ((p : ℝ) + 4 * (k : ℝ)) ≤ caroWeiSum H_mark T := by
        calc
          ((p : ℝ) ^ 2) / ((p : ℝ) + 4 * (k : ℝ))
              ≤ ((T.card : ℝ) ^ 2) / (∑ u ∈ T, a u) := by
                rw [hp]
                exact div_le_div_of_nonneg_left (sq_nonneg _) hsum_a_pos hsum_a_le
          _ ≤ caroWeiSum H_mark T := by
                rw [div_le_iff₀' hsum_a_pos]
                exact hcs
      exact le_trans hdiv_le hXcw
  · intro Y hYX
    have hYT : Y ⊆ T := hYX.trans hXT
    let G_Y := G.deleteTitlesGraph Y
    let r_Y : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) } := ⟨Sum.inl r, by simp⟩
    have hlift_reach : ∀ x y : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (T : Set Title) },
        G_T.Reachable x y →
        G_Y.Reachable
          ⟨x.1, fun h => x.2 (Set.image_mono hYT h)⟩
          ⟨y.1, fun h => y.2 (Set.image_mono hYT h)⟩ := by
      intro x y hxy
      rcases hxy with ⟨W⟩
      induction W with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u_c v_c _ hadj _ ih =>
        have hadjY :
            G_Y.Adj
              ⟨u_c.1, fun h => u_c.2 (Set.image_mono hYT h)⟩
              ⟨v_c.1, fun h => v_c.2 (Set.image_mono hYT h)⟩ := hadj
        exact hadjY.reachable.trans ih
    have hreach_all : ∀ w : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) },
        G_Y.Reachable r_Y w := by
      rintro ⟨w, hwY⟩
      by_cases hwT : w ∉ Sum.inr '' (T : Set Title)
      · let w_T : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (T : Set Title) } := ⟨w, hwT⟩
        by_cases hcomp : G_T.connectedComponentMk w_T = C_r
        · have hr : G_T.Reachable r_T w_T :=
            SimpleGraph.ConnectedComponent.exact hcomp.symm
          exact hlift_reach r_T w_T hr
        · have hmem_other : G_T.connectedComponentMk w_T ∈ otherComps :=
            Finset.mem_erase.mpr ⟨hcomp, Finset.mem_univ _⟩
          let CSub : { C : G_T.ConnectedComponent // C ∈ otherComps } :=
            ⟨G_T.connectedComponentMk w_T, hmem_other⟩
          obtain ⟨hl1, hl2, _⟩ := hchosen_spec CSub
          have hpair_mem : chosenPair CSub ∈ pairs :=
            Finset.mem_image_of_mem chosenPair (Finset.mem_univ CSub)
          have hadj_mark : H_mark.Adj (chosenPair CSub).1 (chosenPair CSub).2 :=
            Or.inl hpair_mem
          have hnot_both : ¬ ((chosenPair CSub).1 ∈ X ∧ (chosenPair CSub).2 ∈ X) :=
            fun ⟨h1, h2⟩ => hXind _ h1 _ h2 hadj_mark
          have hex_surv : ∃ l ∈ compBoundary (G_T.connectedComponentMk w_T), l ∉ Y := by
            by_cases h1 : (chosenPair CSub).1 ∈ X
            · have h2 : (chosenPair CSub).2 ∉ X := fun h2 => hnot_both ⟨h1, h2⟩
              exact ⟨(chosenPair CSub).2, hl2, fun hy => h2 (hYX hy)⟩
            · exact ⟨(chosenPair CSub).1, hl1, fun hy => h1 (hYX hy)⟩
          obtain ⟨l, hl_bnd, hlY⟩ := hex_surv
          rw [Finset.mem_filter] at hl_bnd
          rcases hl_bnd with ⟨hlT, u_T, hu_comp, hadj_ul⟩
          let l_Y : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) } :=
            ⟨Sum.inr l, by simpa using hlY⟩
          let u_Y : { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) } :=
            ⟨u_T.1, fun h => u_T.2 (Set.image_mono hYT h)⟩
          have hadj_rl : G_Y.Adj r_Y l_Y := G.mem_neighbors.mp (hT hlT)
          have hadj_lu : G_Y.Adj l_Y u_Y := hadj_ul.symm
          have hreach_uw : G_Y.Reachable u_Y ⟨w, hwY⟩ :=
            hlift_reach u_T w_T (SimpleGraph.ConnectedComponent.exact hu_comp)
          exact hadj_rl.reachable.trans (hadj_lu.reachable.trans hreach_uw)
      · simp only [Set.mem_image, Finset.mem_coe, not_exists, not_and, Classical.not_forall,
          Classical.not_not] at hwT
        rcases hwT with ⟨l, hlT, hw_eq⟩
        subst hw_eq
        have hadj_rl : G_Y.Adj r_Y ⟨Sum.inr l, hwY⟩ := G.mem_neighbors.mp (hT hlT)
        exact hadj_rl.reachable
    have _ : Nonempty { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) } := ⟨r_Y⟩
    exact ⟨fun u v => (hreach_all u).symm.trans (hreach_all v)⟩

/-! #### Alternating Simple Paths and Lemma 3.3.3 -/

private lemma sum_sub_succ_fin :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      (∑ s : Fin m, (f s.castSucc - f s.succ)) = f 0 - f (Fin.last m)
  | 0, f => by simp
  | m + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_succ_fin m (fun s => f s.castSucc)
      have hcomm : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
      simp_rw [hcomm]
      rw [ih]
      simp only [Fin.castSucc_zero, Fin.succ_last]
      ring

private lemma extract_bipartite_path
    [DecidableEq Buyer] [DecidableEq Title]
    (B : Finset (Buyer × Title)) (S : Finset Title) (u : Buyer) :
    ∀ (n : ℕ) (i : Buyer)
      (p : ((⟨B⟩ : BipOpenGraph Buyer Title).deleteTitlesGraph S).Walk
        ⟨Sum.inl i, by simp⟩ ⟨Sum.inl u, by simp⟩),
      p.length = n → p.support.Nodup →
      ∃ (m : ℕ) (b : Fin (m + 1) → Buyer) (t : Fin m → Title),
        Function.Injective b ∧
        b 0 = i ∧
        b (Fin.last m) = u ∧
        (∀ r : Fin (m + 1),
          (⟨Sum.inl (b r), by simp⟩ :
            { v : Buyer ⊕ Title // v ∉ Sum.inr '' (S : Set Title) }) ∈ p.support) ∧
        (∀ s : Fin m, t s ∉ S ∧ (b s.castSucc, t s) ∈ B ∧ (b s.succ, t s) ∈ B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i p hlen hnodup
    cases p with
    | nil =>
      refine ⟨0, fun _ => u, Fin.elim0, ?_, rfl, rfl, ?_, fun s => Fin.elim0 s⟩
      · intro x y _
        exact Fin.ext (by omega)
      · intro _
        simp
    | @cons _ w _ hadj₁ rest =>
      rcases w with ⟨w_val, hw⟩
      cases w_val with
      | inl i₁ => exact False.elim hadj₁
      | inr l₀ =>
        have hl₀S : l₀ ∉ S := fun h => hw ⟨l₀, h, rfl⟩
        cases rest with
        | @cons _ w₂ _ hadj₂ p' =>
          rcases w₂ with ⟨w₂_val, hw₂⟩
          cases w₂_val with
          | inl i₁ =>
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            rcases hnodup with ⟨hi_not, _, hp'_nodup⟩
            have hi_not_p' :
                (⟨Sum.inl i, by simp⟩ :
                  { v : Buyer ⊕ Title // v ∉ Sum.inr '' (S : Set Title) }) ∉ p'.support :=
              fun hmem => hi_not (List.mem_cons_of_mem _ hmem)
            have hlen_lt : p'.length < n := by
              rw [← hlen]
              simp
            obtain ⟨m', b', t', hinj', hb'0, hb'last, hsupp', hedges'⟩ :=
              ih p'.length hlen_lt i₁ p' rfl hp'_nodup
            refine ⟨m' + 1, Fin.cons i b', Fin.cons l₀ t', ?_, Fin.cons_zero _ _, ?_, ?_, ?_⟩
            · intro x y hxy
              rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
              · rfl
              · simp only [Fin.cons_zero, Fin.cons_succ] at hxy
                have hmem := hsupp' y'
                rw [← hxy] at hmem
                exact False.elim (hi_not_p' hmem)
              · simp only [Fin.cons_zero, Fin.cons_succ] at hxy
                have hmem := hsupp' x'
                rw [hxy] at hmem
                exact False.elim (hi_not_p' hmem)
              · simp only [Fin.cons_succ] at hxy
                rw [hinj' hxy]
            · rw [← Fin.succ_last, Fin.cons_succ, hb'last]
            · intro r
              rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
              · simp
              · simp only [Fin.cons_succ, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsupp' r'))
            · intro s
              rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
              · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, hb'0]
                exact ⟨hl₀S, hadj₁, hadj₂⟩
              · simp only [Fin.cons_succ, Fin.castSucc_succ]
                exact hedges' s'
          | inr l₁ => exact False.elim hadj₂

/-- **Lemma 3.3.3 (A surviving cycle bounds disagreement)** (`res:3.3.3`, p. 13, lines 612–632):
Suppose in each of two placements `phys₁, phys₂` on `G` (`|Buyer| = |Title| = k`), the physical
weight of every perfect matching of `G` is its weight in an additive score table (`A₁`, `A₂`) plus a
placement constant (`c₁`, `c₂`) and an error of absolute value at most `ρ`. Suppose that after
subtracting row and column constants (`rowDiff`, `colDiff`), `A₁` and `A₂` differ only at titles
`j, h`, with entry `(i', j)` having additional difference `z i'`. If `G - {j, h}` is connected,
both retained subgraphs `G₁, G₂` (`⊆ G`) retain a common path certificate `B` of `G`, and every
retained edge of `G₁` (resp. `G₂`) has physical forcing loss at most `λ` in `G`, then any two
common surviving readers `i, u` at `j` satisfy `|z i - z u| ≤ 2 k (λ + 2 ρ)`. -/
theorem lemma_3_3_3 [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G G₁ G₂ : BipOpenGraph Buyer Title)
    {k : ℕ} (hkB : Fintype.card Buyer = k)
    (hM : G.perfectMatchings.Nonempty)
    (hsub₁ : G₁.edges ⊆ G.edges) (hsub₂ : G₂.edges ⊆ G.edges)
    (phys₁ phys₂ : (Buyer ≃ Title) → ℝ)
    (A₁ A₂ : Buyer → Title → ℝ) (c₁ c₂ rho lam : ℝ)
    (herr₁ : ∀ M ∈ G.perfectMatchings, |phys₁ M - (matchingScore A₁ M + c₁)| ≤ rho)
    (herr₂ : ∀ M ∈ G.perfectMatchings, |phys₂ M - (matchingScore A₂ M + c₂)| ≤ rho)
    (j h : Title) (rowDiff : Buyer → ℝ) (colDiff : Title → ℝ) (z : Buyer → ℝ)
    (hdiff_other : ∀ (i' : Buyer) (l : Title), l ≠ j → l ≠ h →
      A₁ i' l - A₂ i' l = rowDiff i' + colDiff l)
    (hdiff_j : ∀ i' : Buyer, A₁ i' j - A₂ i' j = rowDiff i' + colDiff j + z i')
    (hconn : (G.deleteTitlesGraph {j, h}).Connected)
    {B : Finset (Buyer × Title)} (hB : G.IsPathCertificate B)
    (hB₁ : B ⊆ G₁.edges) (hB₂ : B ⊆ G₂.edges)
    (hloss₁ : ∀ e ∈ G₁.edges, ∃ M ∈ G.matchingsThrough e.1 e.2,
      G.maxPhysScore hM phys₁ - phys₁ M ≤ lam)
    (hloss₂ : ∀ e ∈ G₂.edges, ∃ M ∈ G.matchingsThrough e.1 e.2,
      G.maxPhysScore hM phys₂ - phys₂ M ≤ lam)
    {i u : Buyer}
    (hi₁ : (i, j) ∈ G₁.edges) (hi₂ : (i, j) ∈ G₂.edges)
    (hu₁ : (u, j) ∈ G₁.edges) (hu₂ : (u, j) ∈ G₂.edges) :
    |z i - z u| ≤ 2 * (k : ℝ) * (lam + 2 * rho) := by
  have hrho_nn : 0 ≤ rho := by
    obtain ⟨M₀, hM₀⟩ := hM
    exact le_trans (abs_nonneg _) (herr₁ M₀ hM₀)
  have hlam_nn : 0 ≤ lam := by
    obtain ⟨M, hMth, hle⟩ := hloss₁ (i, j) hi₁
    have hm_le := G.phys_le_maxPhysScore hM phys₁ (mem_matchingsThrough.mp hMth).1
    linarith
  by_cases hiu : i = u
  · subst hiu
    rw [sub_self, abs_zero]
    positivity
  · have hS_card : ({j, h} : Finset Title).card ≤ 2 := Finset.card_le_two
    have hreach_G : (G.deleteTitlesGraph {j, h}).Reachable
        ⟨Sum.inl i, by simp⟩ ⟨Sum.inl u, by simp⟩ :=
      hconn.preconnected _ _
    have hreach_B : ((⟨B⟩ : BipOpenGraph Buyer Title).deleteTitlesGraph {j, h}).Reachable
        ⟨Sum.inl i, by simp⟩ ⟨Sum.inl u, by simp⟩ :=
      ((G.lemma_3_3_1 hB).2 {j, h} hS_card _ _).mpr hreach_G
    obtain ⟨p, hp⟩ := hreach_B.exists_isPath
    obtain ⟨m, b, t, hinj_b, hb0, hblast, _, ht_edges⟩ :=
      extract_bipartite_path B {j, h} u p.length i p rfl hp.support_nodup
    have hm_le_k : m + 1 ≤ k := by
      have h1 := Fintype.card_le_of_injective b hinj_b
      simpa [hkB] using h1
    let altSum : (Buyer → Title → ℝ) → ℝ := fun A =>
      (∑ s : Fin m, (A (b s.castSucc) (t s) - A (b s.succ) (t s))) +
        (A (b (Fin.last m)) j - A (b 0) j)
    have halt_bound : ∀ (G' : BipOpenGraph Buyer Title) (phys : (Buyer ≃ Title) → ℝ)
        (A : Buyer → Title → ℝ) (c : ℝ),
        G'.edges ⊆ G.edges →
        B ⊆ G'.edges →
        (i, j) ∈ G'.edges →
        (u, j) ∈ G'.edges →
        (∀ M ∈ G.perfectMatchings, |phys M - (matchingScore A M + c)| ≤ rho) →
        (∀ e ∈ G'.edges, ∃ M ∈ G.matchingsThrough e.1 e.2,
          G.maxPhysScore hM phys - phys M ≤ lam) →
        |altSum A| ≤ (k : ℝ) * (lam + 2 * rho) := by
      intro G' phys A c hsub hBG' hij' huj' herr hloss
      obtain ⟨M_opt, hM_opt_mem, hM_opt_eq⟩ := G.exists_max_matching hM A
      obtain ⟨sub_p, hsub_p⟩ :=
        G.exists_supportingSubsidy_of_maxMatchingScore hM A hM_opt_mem hM_opt_eq
      have hslack_le : ∀ e ∈ G'.edges,
          0 ≤ supportSlack A M_opt sub_p e.1 e.2 ∧
          supportSlack A M_opt sub_p e.1 e.2 ≤ lam + 2 * rho := by
        intro e he
        refine ⟨G.supportSlack_nonneg hsub_p (hsub he), ?_⟩
        obtain ⟨M', hM'th, hM'loss⟩ := hloss e he
        have hM'm : M' ∈ G.perfectMatchings := (mem_matchingsThrough.mp hM'th).1
        have h1 := G.supportSlack_le_of_matchingThrough hM A hM_opt_eq hsub_p hM'th
        have he_opt := abs_le.mp (herr M_opt hM_opt_mem)
        have he_M' := abs_le.mp (herr M' hM'm)
        have hphys_opt := G.phys_le_maxPhysScore hM phys hM_opt_mem
        rw [← hM_opt_eq] at h1
        linarith
      let R : Buyer → ℝ := fun x => A x (M_opt x) + sub_p (M_opt x)
      have hterm : ∀ (x y : Buyer) (l : Title),
          A x l - A y l =
            (R x - R y) + supportSlack A M_opt sub_p y l - supportSlack A M_opt sub_p x l := by
        intro x y l
        dsimp [R, supportSlack]
        ring
      let posSlack : ℝ :=
        (∑ s : Fin m, supportSlack A M_opt sub_p (b s.succ) (t s)) +
          supportSlack A M_opt sub_p (b 0) j
      let negSlack : ℝ :=
        (∑ s : Fin m, supportSlack A M_opt sub_p (b s.castSucc) (t s)) +
          supportSlack A M_opt sub_p (b (Fin.last m)) j
      have halt_eq : altSum A = posSlack - negSlack := by
        dsimp [altSum, posSlack, negSlack]
        have hsum_eq :
            (∑ s : Fin m, (A (b s.castSucc) (t s) - A (b s.succ) (t s))) =
              (∑ s : Fin m, (R (b s.castSucc) - R (b s.succ))) +
              (∑ s : Fin m, supportSlack A M_opt sub_p (b s.succ) (t s)) -
              (∑ s : Fin m, supportSlack A M_opt sub_p (b s.castSucc) (t s)) := by
          simp_rw [hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum_eq, hterm (b (Fin.last m)) (b 0) j]
        have htel := sum_sub_succ_fin m (fun r => R (b r))
        linarith
      have hpos_nn : 0 ≤ posSlack := by
        refine add_nonneg (Finset.sum_nonneg fun s _ => ?_) ?_
        · exact (hslack_le _ (hBG' (ht_edges s).2.2)).1
        · rw [hb0]; exact (hslack_le _ hij').1
      have hneg_nn : 0 ≤ negSlack := by
        refine add_nonneg (Finset.sum_nonneg fun s _ => ?_) ?_
        · exact (hslack_le _ (hBG' (ht_edges s).2.1)).1
        · rw [hblast]; exact (hslack_le _ huj').1
      have hpos_ub : posSlack ≤ (k : ℝ) * (lam + 2 * rho) := by
        have h1 : posSlack ≤ ((m : ℝ) + 1) * (lam + 2 * rho) := by
          have hs : (∑ s : Fin m, supportSlack A M_opt sub_p (b s.succ) (t s)) ≤
              (m : ℝ) * (lam + 2 * rho) := by
            calc
              (∑ s : Fin m, supportSlack A M_opt sub_p (b s.succ) (t s))
                  ≤ ∑ _s : Fin m, (lam + 2 * rho) :=
                    Finset.sum_le_sum fun s _ => (hslack_le _ (hBG' (ht_edges s).2.2)).2
              _ = (m : ℝ) * (lam + 2 * rho) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h0 : supportSlack A M_opt sub_p (b 0) j ≤ lam + 2 * rho := by
            rw [hb0]; exact (hslack_le _ hij').2
          dsimp [posSlack]
          linarith
        have hmk : ((m : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hm_le_k
        exact le_trans h1 (mul_le_mul_of_nonneg_right hmk (by linarith))
      have hneg_ub : negSlack ≤ (k : ℝ) * (lam + 2 * rho) := by
        have h1 : negSlack ≤ ((m : ℝ) + 1) * (lam + 2 * rho) := by
          have hs : (∑ s : Fin m, supportSlack A M_opt sub_p (b s.castSucc) (t s)) ≤
              (m : ℝ) * (lam + 2 * rho) := by
            calc
              (∑ s : Fin m, supportSlack A M_opt sub_p (b s.castSucc) (t s))
                  ≤ ∑ _s : Fin m, (lam + 2 * rho) :=
                    Finset.sum_le_sum fun s _ => (hslack_le _ (hBG' (ht_edges s).2.1)).2
              _ = (m : ℝ) * (lam + 2 * rho) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hlast_le : supportSlack A M_opt sub_p (b (Fin.last m)) j ≤ lam + 2 * rho := by
            rw [hblast]; exact (hslack_le _ huj').2
          dsimp [negSlack]
          linarith
        have hmk : ((m : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hm_le_k
        exact le_trans h1 (mul_le_mul_of_nonneg_right hmk (by linarith))
      rw [halt_eq, abs_le]
      constructor <;> linarith
    have hb1 := halt_bound G₁ phys₁ A₁ c₁ hsub₁ hB₁ hi₁ hu₁ herr₁ hloss₁
    have hb2 := halt_bound G₂ phys₂ A₂ c₂ hsub₂ hB₂ hi₂ hu₂ herr₂ hloss₂
    have hdiff_alt : altSum A₁ - altSum A₂ = z u - z i := by
      dsimp [altSum]
      have hpath_diff :
          (∑ s : Fin m, (A₁ (b s.castSucc) (t s) - A₁ (b s.succ) (t s))) -
          (∑ s : Fin m, (A₂ (b s.castSucc) (t s) - A₂ (b s.succ) (t s))) =
            ∑ s : Fin m, (rowDiff (b s.castSucc) - rowDiff (b s.succ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hts_not : t s ∉ ({j, h} : Finset Title) := (ht_edges s).1
        have hne_j : t s ≠ j := fun hEq => hts_not (by simp [hEq])
        have hne_h : t s ≠ h := fun hEq => hts_not (by simp [hEq])
        have hd1 := hdiff_other (b s.castSucc) (t s) hne_j hne_h
        have hd2 := hdiff_other (b s.succ) (t s) hne_j hne_h
        linarith
      have hj_diff :
          (A₁ (b (Fin.last m)) j - A₁ (b 0) j) - (A₂ (b (Fin.last m)) j - A₂ (b 0) j) =
            (rowDiff (b (Fin.last m)) - rowDiff (b 0)) + (z u - z i) := by
        have hd1 := hdiff_j (b (Fin.last m))
        have hd2 := hdiff_j (b 0)
        rw [hblast] at hd1 ⊢
        rw [hb0] at hd2 ⊢
        linarith
      have htel := sum_sub_succ_fin m (fun r => rowDiff (b r))
      linarith
    have habs : |z i - z u| = |altSum A₁ - altSum A₂| := by
      rw [hdiff_alt, abs_sub_comm]
    calc
      |z i - z u| = |altSum A₁ - altSum A₂| := habs
      _ ≤ |altSum A₁| + |altSum A₂| := abs_sub _ _
      _ ≤ 2 * (k : ℝ) * (lam + 2 * rho) := by linarith

end BipOpenGraph

/-! ### Section 3.3(b): Certificate Potential `Φ(G)` -/

/-- Finset of all certificate-independent edge subsets `I ⊆ G.edges`. -/
noncomputable def certIndepSets {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) : Finset (Finset (Buyer × Title)) :=
  G.edges.powerset.filter G.IsCertIndependent

/-- Finset of all path certificates `B ⊆ G.edges` of `G`. -/
noncomputable def pathCertificates {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) : Finset (Finset (Buyer × Title)) :=
  G.edges.powerset.filter G.IsPathCertificate

/-- The certificate potential `Φ(G) = ∑_{I ∈ indep(G)} (2 K)^{3 |I|}` for phase size `K`
(Section 3.3(b), p. 13, Eq. on line 641). -/
noncomputable def certPotential {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K : ℕ) (G : BipOpenGraph Buyer Title) : ℝ :=
  ∑ I ∈ G.edges.powerset.filter G.IsCertIndependent, ((2 * K : ℕ) : ℝ) ^ (3 * I.card)

lemma certPotential_nonneg {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (K : ℕ) (G : BipOpenGraph Buyer Title) :
    0 ≤ certPotential K G := by
  refine Finset.sum_nonneg fun I _ => ?_
  positivity

/-- Whenever `G` has a perfect matching and `1 ≤ K`, `1 ≤ Φ(G)`
(Section 3.5, p. 19, lines 923–924). -/
theorem one_le_certPotential {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) :
    1 ≤ certPotential K G := by
  obtain ⟨M, hMm⟩ := hM
  let I_M := Finset.univ.image (fun i : Buyer => (i, M i))
  have hcert := G.isCertIndependent_matchingEdges hMm
  have hmem : I_M ∈ G.edges.powerset.filter G.IsCertIndependent :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcert.1, hcert⟩
  have hbase : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K := by omega
    exact_mod_cast this
  have hone : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) ^ (3 * I_M.card) :=
    one_le_pow₀ hbase
  refine le_trans hone ?_
  exact Finset.single_le_sum
    (f := fun I : Finset (Buyer × Title) => ((2 * K : ℕ) : ℝ) ^ (3 * I.card))
    (fun _ _ => by positivity) hmem

/-- Upper bound `Φ(G) ≤ 2^{K^2} (2 K)^{12 K}` when `|Buyer| ≤ K`, `|Title| ≤ K`, and `1 ≤ K`
(Section 3.3(b), line 643 & Section 3.5, lines 922–923). -/
theorem certPotential_le_upper_bound {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) (G : BipOpenGraph Buyer Title)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K) :
    certPotential K G ≤ (2 : ℝ) ^ (K ^ 2) * ((2 * K : ℕ) : ℝ) ^ (12 * K) := by
  have hbase : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K := by omega
    exact_mod_cast this
  have hterm : ∀ I ∈ G.edges.powerset.filter G.IsCertIndependent,
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card) ≤ ((2 * K : ℕ) : ℝ) ^ (12 * K) := by
    intro I hI
    have hcert : G.IsCertIndependent I := (Finset.mem_filter.mp hI).2
    have hcard_le : I.card ≤ 4 * K := by
      have h1 := hcert.card_le
      omega
    exact pow_le_pow_right₀ hbase (by omega)
  have hcount_nat : (G.edges.powerset.filter G.IsCertIndependent).card ≤ 2 ^ (K ^ 2) := by
    have hedges_le : G.edges.card ≤ K ^ 2 := by
      calc
        G.edges.card ≤ Fintype.card (Buyer × Title) := Finset.card_le_univ _
        _ = Fintype.card Buyer * Fintype.card Title := Fintype.card_prod Buyer Title
        _ ≤ K * K := Nat.mul_le_mul hB hT
        _ = K ^ 2 := (sq K).symm
    calc
      (G.edges.powerset.filter G.IsCertIndependent).card
          ≤ G.edges.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ G.edges.card := Finset.card_powerset _
      _ ≤ 2 ^ (K ^ 2) := Nat.pow_le_pow_right (by norm_num) hedges_le
  have hcount : ((G.edges.powerset.filter G.IsCertIndependent).card : ℝ) ≤ (2 : ℝ) ^ (K ^ 2) := by
    exact_mod_cast hcount_nat
  calc
    certPotential K G
        ≤ ∑ _I ∈ G.edges.powerset.filter G.IsCertIndependent, ((2 * K : ℕ) : ℝ) ^ (12 * K) :=
          Finset.sum_le_sum hterm
    _ = ((G.edges.powerset.filter G.IsCertIndependent).card : ℝ) *
          ((2 * K : ℕ) : ℝ) ^ (12 * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (K ^ 2) * ((2 * K : ℕ) : ℝ) ^ (12 * K) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)

/-- Total weight of all non-spanning independent sets in `G` is at most
`(4 K / (2 K)^3) Φ(G)` (Section 3.3(b), p. 14, lines 647–649). -/
theorem certPotential_nonspanning_le {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) (G : BipOpenGraph Buyer Title)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K) :
    (∑ I ∈ (certIndepSets G).filter (fun I => ¬ G.IsPathCertificate I),
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) ≤
      ((4 * (K : ℝ)) / ((2 * (K : ℝ)) ^ 3)) * certPotential K G := by
  let nonSpan := (certIndepSets G).filter (fun I => ¬ G.IsPathCertificate I)
  have hex : ∀ I : { I // I ∈ nonSpan },
      ∃ e ∈ G.edges, e ∉ I.1 ∧ G.IsCertIndependent (insert e I.1) := by
    rintro ⟨I, hI⟩
    rw [Finset.mem_filter, certIndepSets, Finset.mem_filter] at hI
    exact BipOpenGraph.exists_insert_of_not_isPathCertificate hI.1.2 hI.2
  let extEdge : nonSpan → Buyer × Title := fun I => Classical.choose (hex I)
  have hext_spec : ∀ I : nonSpan,
      extEdge I ∈ G.edges ∧ extEdge I ∉ I.1 ∧
      G.IsCertIndependent (insert (extEdge I) I.1) :=
    fun I => Classical.choose_spec (hex I)
  let extSet : Finset (Buyer × Title) → Finset (Buyer × Title) := fun I =>
    if h : I ∈ nonSpan then insert (extEdge ⟨I, h⟩) I else I
  have hmaps : ∀ I ∈ nonSpan, extSet I ∈ certIndepSets G := by
    intro I hI
    simp only [extSet, hI, ↓reduceDIte, certIndepSets, Finset.mem_filter, Finset.mem_powerset]
    have hcert := (hext_spec ⟨I, hI⟩).2.2
    exact ⟨hcert.1, hcert⟩
  have h2K_ne : ((2 * K : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 2 * K := by omega
    exact_mod_cast (Nat.ne_of_gt this)
  have h2K_eq : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; rfl
  have hweight_rel : ∀ I ∈ nonSpan,
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card) =
        ((2 * (K : ℝ)) ^ 3)⁻¹ * ((2 * K : ℕ) : ℝ) ^ (3 * (extSet I).card) := by
    intro I hI
    have hnot_mem := (hext_spec ⟨I, hI⟩).2.1
    have hcard : (extSet I).card = I.card + 1 := by
      simp [extSet, hI, Finset.card_insert_of_notMem hnot_mem]
    rw [hcard, Nat.mul_add, mul_one, pow_add, ← h2K_eq]
    have h3_ne : (((2 * K : ℕ) : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 h2K_ne
    field_simp [h3_ne]
  have hfiber_card : ∀ J ∈ certIndepSets G,
      (nonSpan.filter (fun I => extSet I = J)).card ≤ 4 * K := by
    intro J hJ
    have hcertJ : G.IsCertIndependent J := (Finset.mem_filter.mp hJ).2
    have hJ_card : J.card ≤ 4 * K := by
      have h1 := hcertJ.card_le
      omega
    have hsub : nonSpan.filter (fun I => extSet I = J) ⊆ J.image (fun e => J.erase e) := by
      intro I hI
      rw [Finset.mem_filter] at hI
      rcases hI with ⟨hInon, hIJ⟩
      simp only [extSet, hInon, ↓reduceDIte] at hIJ
      have he_not := (hext_spec ⟨I, hInon⟩).2.1
      have he_mem : extEdge ⟨I, hInon⟩ ∈ J := by
        rw [← hIJ]
        exact Finset.mem_insert_self _ _
      have herase : J.erase (extEdge ⟨I, hInon⟩) = I := by
        rw [← hIJ]
        exact Finset.erase_insert he_not
      exact Finset.mem_image.mpr ⟨extEdge ⟨I, hInon⟩, he_mem, herase⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hJ_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold certPotential
  change (∑ J ∈ certIndepSets G,
      ∑ I ∈ nonSpan.filter (fun I => extSet I = J), ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) ≤
    ((4 * (K : ℝ)) / ((2 * (K : ℝ)) ^ 3)) *
      (∑ J ∈ certIndepSets G, ((2 * K : ℕ) : ℝ) ^ (3 * J.card))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hfib_eq : (∑ I ∈ nonSpan.filter (fun I => extSet I = J),
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) =
      ((nonSpan.filter (fun I => extSet I = J)).card : ℝ) *
        (((2 * (K : ℝ)) ^ 3)⁻¹ * ((2 * K : ℕ) : ℝ) ^ (3 * J.card)) := by
    calc
      (∑ I ∈ nonSpan.filter (fun I => extSet I = J), ((2 * K : ℕ) : ℝ) ^ (3 * I.card))
          = ∑ _I ∈ nonSpan.filter (fun I => extSet I = J),
              (((2 * (K : ℝ)) ^ 3)⁻¹ * ((2 * K : ℕ) : ℝ) ^ (3 * J.card)) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [Finset.mem_filter] at hI
            rw [hweight_rel I hI.1, hI.2]
      _ = ((nonSpan.filter (fun I => extSet I = J)).card : ℝ) *
            (((2 * (K : ℝ)) ^ 3)⁻¹ * ((2 * K : ℕ) : ℝ) ^ (3 * J.card)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib_eq, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hfiber_card J hJ

/-- Subgraph potential ratio bound: if `G'` (`G'.edges ⊆ G.edges`) preserves at most a fraction
`f` (`0 ≤ f`) of the path certificates of `G`, then
`Φ(G') ≤ (f + 4 K / (2 K)^3) Φ(G)` (Section 3.3(b), p. 14, lines 649–651). -/
theorem certPotential_subgraph_le {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K) {G G' : BipOpenGraph Buyer Title}
    (hsub : G'.edges ⊆ G.edges)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K)
    {f : ℝ} (hf_nn : 0 ≤ f)
    (hf : (((pathCertificates G).filter (fun B => B ⊆ G'.edges)).card : ℝ) ≤
      f * ((pathCertificates G).card : ℝ)) :
    certPotential K G' ≤
      (f + (4 * (K : ℝ)) / ((2 * (K : ℝ)) ^ 3)) * certPotential K G := by
  let r := Module.finrank (RatFuncField Title) G.edgeSpan
  have hind_sub : certIndepSets G' ⊆ certIndepSets G := by
    intro I hI
    simp only [certIndepSets, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    exact ⟨hI.1.trans hsub, hI.1.trans hsub, hI.2.2⟩
  have hsplit : certPotential K G' =
      (∑ I ∈ (certIndepSets G').filter G.IsPathCertificate,
        ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) +
      (∑ I ∈ (certIndepSets G').filter (fun I => ¬ G.IsPathCertificate I),
        ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) := by
    unfold certPotential
    change (∑ I ∈ certIndepSets G', ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) = _
    rw [← Finset.sum_filter_add_sum_filter_not (certIndepSets G') G.IsPathCertificate]
  have hspan_eq : (certIndepSets G').filter G.IsPathCertificate =
      (pathCertificates G).filter (fun B => B ⊆ G'.edges) := by
    ext B
    simp only [certIndepSets, pathCertificates, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hBG', _⟩, hcertG⟩
      exact ⟨⟨hcertG.1.1, hcertG⟩, hBG'⟩
    · rintro ⟨⟨_, hcertG⟩, hBG'⟩
      exact ⟨⟨hBG', hBG', hcertG.1.2⟩, hcertG⟩
  have hpart1 : (∑ I ∈ (certIndepSets G').filter G.IsPathCertificate,
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) ≤ f * certPotential K G := by
    rw [hspan_eq]
    have hconst_surv : (∑ B ∈ (pathCertificates G).filter (fun B => B ⊆ G'.edges),
        ((2 * K : ℕ) : ℝ) ^ (3 * B.card)) =
        (((pathCertificates G).filter (fun B => B ⊆ G'.edges)).card : ℝ) *
          ((2 * K : ℕ) : ℝ) ^ (3 * r) := by
      calc
        (∑ B ∈ (pathCertificates G).filter (fun B => B ⊆ G'.edges),
            ((2 * K : ℕ) : ℝ) ^ (3 * B.card))
            = ∑ _B ∈ (pathCertificates G).filter (fun B => B ⊆ G'.edges),
                ((2 * K : ℕ) : ℝ) ^ (3 * r) := by
              refine Finset.sum_congr rfl fun B hB_mem => ?_
              have hcert : G.IsPathCertificate B :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hB_mem).1).2
              rw [hcert.card_eq_finrank]
        _ = (((pathCertificates G).filter (fun B => B ⊆ G'.edges)).card : ℝ) *
              ((2 * K : ℕ) : ℝ) ^ (3 * r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hconst_all : ((pathCertificates G).card : ℝ) * ((2 * K : ℕ) : ℝ) ^ (3 * r) =
        ∑ B ∈ pathCertificates G, ((2 * K : ℕ) : ℝ) ^ (3 * B.card) := by
      symm
      calc
        (∑ B ∈ pathCertificates G, ((2 * K : ℕ) : ℝ) ^ (3 * B.card))
            = ∑ _B ∈ pathCertificates G, ((2 * K : ℕ) : ℝ) ^ (3 * r) := by
              refine Finset.sum_congr rfl fun B hB_mem => ?_
              have hcert : G.IsPathCertificate B := (Finset.mem_filter.mp hB_mem).2
              rw [hcert.card_eq_finrank]
        _ = ((pathCertificates G).card : ℝ) * ((2 * K : ℕ) : ℝ) ^ (3 * r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpath_le_pot : (∑ B ∈ pathCertificates G, ((2 * K : ℕ) : ℝ) ^ (3 * B.card)) ≤
        certPotential K G := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro B hB_mem
      simp only [pathCertificates, Finset.mem_filter] at hB_mem
      exact Finset.mem_filter.mpr ⟨hB_mem.1, hB_mem.2.1⟩
    calc
      (∑ B ∈ (pathCertificates G).filter (fun B => B ⊆ G'.edges),
          ((2 * K : ℕ) : ℝ) ^ (3 * B.card))
          = (((pathCertificates G).filter (fun B => B ⊆ G'.edges)).card : ℝ) *
              ((2 * K : ℕ) : ℝ) ^ (3 * r) := hconst_surv
      _ ≤ (f * ((pathCertificates G).card : ℝ)) * ((2 * K : ℕ) : ℝ) ^ (3 * r) :=
            mul_le_mul_of_nonneg_right hf (by positivity)
      _ = f * (((pathCertificates G).card : ℝ) * ((2 * K : ℕ) : ℝ) ^ (3 * r)) :=
            mul_assoc _ _ _
      _ = f * (∑ B ∈ pathCertificates G, ((2 * K : ℕ) : ℝ) ^ (3 * B.card)) := by
            rw [hconst_all]
      _ ≤ f * certPotential K G :=
            mul_le_mul_of_nonneg_left hpath_le_pot hf_nn
  have hpart2 : (∑ I ∈ (certIndepSets G').filter (fun I => ¬ G.IsPathCertificate I),
      ((2 * K : ℕ) : ℝ) ^ (3 * I.card)) ≤
      ((4 * (K : ℝ)) / ((2 * (K : ℝ)) ^ 3)) * certPotential K G := by
    refine le_trans ?_ (certPotential_nonspanning_le hK G hB hT)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    exact Finset.filter_subset_filter _ hind_sub
  rw [hsplit, add_mul]
  exact add_le_add hpart1 hpart2

lemma four_mul_div_two_mul_cubed {K : ℕ} (hK : 1 ≤ K) :
    (4 * (K : ℝ)) / ((2 * (K : ℝ)) ^ 3) = 1 / (2 * (K : ℝ) ^ 2) := by
  have hK0 : (K : ℝ) ≠ 0 := by
    have : 0 < K := by omega
    exact_mod_cast (Nat.ne_of_gt this)
  field_simp [hK0]
  ring

/-- Division monotonicity of the certificate potential `Φ` (Section 3.3(b), p. 14, lines 651–655):
at a division separating `(Buyer, Title)` into `(Buyer₁ ⊕ Buyer₂, Title₁ ⊕ Title₂)` via
equivalences `eB, eT`, if every edge of the continuing child `G₁` belongs to `G` and the remaining
part admits a fixed matching `M₂ : Buyer₂ ≃ Title₂` in `G`, then `Φ(G₁) ≤ Φ(G)`. -/
theorem certPotential_division_le {Buyer₁ Buyer₂ Title₁ Title₂ Buyer Title : Type*}
    [Fintype Buyer₁] [DecidableEq Buyer₁] [Fintype Buyer₂] [DecidableEq Buyer₂]
    [Fintype Title₁] [DecidableEq Title₁] [Fintype Title₂] [DecidableEq Title₂]
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K : ℕ} (hK : 1 ≤ K)
    (eB : Buyer₁ ⊕ Buyer₂ ≃ Buyer) (eT : Title₁ ⊕ Title₂ ≃ Title)
    (G₁ : BipOpenGraph Buyer₁ Title₁) (G : BipOpenGraph Buyer Title)
    (M₂ : Buyer₂ ≃ Title₂)
    (hG₁ : ∀ e ∈ G₁.edges, (eB (Sum.inl e.1), eT (Sum.inl e.2)) ∈ G.edges)
    (hM₂ : ∀ i : Buyer₂, (eB (Sum.inr i), eT (Sum.inr (M₂ i))) ∈ G.edges) :
    certPotential K G₁ ≤ certPotential K G := by
  let ιT : Title₁ → Title := fun l₁ => eT (Sum.inl l₁)
  have hιT_inj : Function.Injective ιT :=
    eT.injective.comp Sum.inl_injective
  let polyHom : MvPolynomial Title₁ ℝ →+* RatFuncField Title :=
    (algebraMap (MvPolynomial Title ℝ) (RatFuncField Title)).comp
      (MvPolynomial.rename ιT).toRingHom
  have hpoly_inj : Function.Injective polyHom :=
    (IsFractionRing.injective (MvPolynomial Title ℝ) (RatFuncField Title)).comp
      (MvPolynomial.rename_injective _ hιT_inj)
  let ψ : RatFuncField Title₁ →+* RatFuncField Title :=
    IsFractionRing.lift hpoly_inj
  have hψ_indet : ∀ l₁ : Title₁, ψ (titleIndet l₁) = titleIndet (ιT l₁) := by
    intro l₁
    unfold titleIndet
    rw [IsFractionRing.lift_algebraMap]
    simp [polyHom, MvPolynomial.rename_X]
  let emb₁ : Buyer₁ × Title₁ → Buyer × Title :=
    fun e => (eB (Sum.inl e.1), eT (Sum.inl e.2))
  have hemb₁_inj : Function.Injective emb₁ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    injection h with ha hb
    exact Prod.ext (Sum.inl_injective (eB.injective ha)) (Sum.inl_injective (eT.injective hb))
  let M₂_edges : Finset (Buyer × Title) :=
    Finset.univ.image (fun i : Buyer₂ => (eB (Sum.inr i), eT (Sum.inr (M₂ i))))
  let φ : Finset (Buyer₁ × Title₁) → Finset (Buyer × Title) :=
    fun I₁ => I₁.image emb₁ ∪ M₂_edges
  have hdisj_emb : ∀ I₁ : Finset (Buyer₁ × Title₁), Disjoint (I₁.image emb₁) M₂_edges := by
    intro I₁
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨⟨i₁, l₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨i₂, _, hEq⟩
    injection hEq with ha _
    exact Sum.inl_ne_inr (eB.injective ha.symm)
  have hφ_inj : Function.Injective φ := by
    intro I₁ I₂ hEq
    ext e
    have h1 : emb₁ e ∈ φ I₁ ↔ e ∈ I₁ := by
      simp only [φ, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', heq⟩ | hm₂)
        · exact hemb₁_inj heq ▸ he'
        · rcases Finset.mem_image.mp hm₂ with ⟨i₂, _, hmEq⟩
          injection hmEq with ha _
          exact False.elim (Sum.inl_ne_inr (eB.injective ha.symm))
      · intro he
        exact Or.inl ⟨e, he, rfl⟩
    have h2 : emb₁ e ∈ φ I₂ ↔ e ∈ I₂ := by
      simp only [φ, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', heq⟩ | hm₂)
        · exact hemb₁_inj heq ▸ he'
        · rcases Finset.mem_image.mp hm₂ with ⟨i₂, _, hmEq⟩
          injection hmEq with ha _
          exact False.elim (Sum.inl_ne_inr (eB.injective ha.symm))
      · intro he
        exact Or.inl ⟨e, he, rfl⟩
    rw [← h1, hEq, h2]
  let ιV : CertVar Buyer₁ Title₁ → CertVar Buyer Title
    | Sum.inl (i₁, m) => Sum.inl (eB (Sum.inl i₁), m)
    | Sum.inr l₁ => Sum.inr (eT (Sum.inl l₁))
  have hedge_compat : ∀ (e : Buyer₁ × Title₁) (v₁ : CertVar Buyer₁ Title₁),
      edgeVec (emb₁ e) (ιV v₁) = ψ (edgeVec e v₁) := by
    intro ⟨i₁, l₁⟩ v₁
    rcases v₁ with ⟨i', m⟩ | l'
    · simp only [ιV, emb₁, edgeVec]
      have hiff : eB (Sum.inl i') = eB (Sum.inl i₁) ↔ i' = i₁ :=
        (eB.injective.comp Sum.inl_injective).eq_iff
      by_cases hi : i' = i₁
      · subst hi
        simp [map_pow, hψ_indet, ιT]
      · have hne : eB (Sum.inl i') ≠ eB (Sum.inl i₁) := fun h => hi (hiff.mp h)
        simp [hi, hne]
    · simp only [ιV, emb₁, edgeVec]
      have hiff : eT (Sum.inl l') = eT (Sum.inl l₁) ↔ l' = l₁ :=
        (eT.injective.comp Sum.inl_injective).eq_iff
      by_cases hl : l' = l₁
      · subst hl
        simp
      · have hne : eT (Sum.inl l') ≠ eT (Sum.inl l₁) := fun h => hl (hiff.mp h)
        simp [hl, hne]
  have hmaps : ∀ I₁ ∈ certIndepSets G₁, φ I₁ ∈ certIndepSets G := by
    intro I₁ hI₁
    simp only [certIndepSets, Finset.mem_filter, Finset.mem_powerset] at hI₁ ⊢
    rcases hI₁ with ⟨_, hsub₁, hlin₁, ⟨M₁, hM₁m⟩⟩
    have hφ_sub : φ I₁ ⊆ G.edges := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        exact hG₁ e (hsub₁ he)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i₂, _, rfl⟩
        exact hM₂ i₂
    have hφ_pm : (⟨φ I₁⟩ : BipOpenGraph Buyer Title).perfectMatchings.Nonempty := by
      let M_full : Buyer ≃ Title :=
        eB.symm.trans ((Equiv.sumCongr M₁ M₂).trans eT)
      refine ⟨M_full, ?_⟩
      rw [BipOpenGraph.mem_perfectMatchings]
      intro b
      obtain ⟨s, rfl⟩ := eB.surjective b
      rcases s with i₁ | i₂
      · simp only [M_full, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inl, φ, Finset.mem_union]
        exact Or.inl (Finset.mem_image_of_mem emb₁ ((BipOpenGraph.mem_perfectMatchings.mp hM₁m) i₁))
      · simp only [M_full, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inr, φ, Finset.mem_union]
        exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i₂))
    refine ⟨hφ_sub, hφ_sub, ?_, hφ_pm⟩
    let _ : Algebra (RatFuncField Title₁) (RatFuncField Title) := ψ.toAlgebra
    have _ : FaithfulSMul (RatFuncField Title₁) (RatFuncField Title) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr ψ.injective
    have hlin_ext : LinearIndependent (RatFuncField Title)
        (fun e : I₁ => algebraMap (RatFuncField Title₁) (RatFuncField Title) ∘ edgeVec e.1) :=
      linearIndependent_algebraMap_comp_iff.mpr hlin₁
    rw [Fintype.linearIndependent_iff] at hlin_ext ⊢
    intro c hc
    have hc_m₂ : ∀ x : φ I₁, x.1 ∈ M₂_edges → c x = 0 := by
      rintro ⟨x, hx⟩ hxm₂
      rcases Finset.mem_image.mp hxm₂ with ⟨i₂, _, rfl⟩
      have heval := congr_fun hc (Sum.inr (eT (Sum.inr (M₂ i₂))))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single ⟨(eB (Sum.inr i₂), eT (Sum.inr (M₂ i₂))), hx⟩] at heval
      · simp only [edgeVec, ↓reduceIte, mul_neg, mul_one, neg_eq_zero] at heval
        exact heval
      · rintro ⟨y, hy⟩ _ hne
        rcases Finset.mem_union.mp hy with hy₁ | hy₂
        · rcases Finset.mem_image.mp hy₁ with ⟨⟨a₁, b₁⟩, _, rfl⟩
          have hne_t : eT (Sum.inr (M₂ i₂)) ≠ eT (Sum.inl b₁) := fun h =>
            Sum.inr_ne_inl (eT.injective h)
          simp [edgeVec, emb₁, hne_t]
        · rcases Finset.mem_image.mp hy₂ with ⟨j₂, _, rfl⟩
          have hne_i : i₂ ≠ j₂ := by
            intro hEq
            subst hEq
            exact hne rfl
          have hne_t : eT (Sum.inr (M₂ i₂)) ≠ eT (Sum.inr (M₂ j₂)) := fun h =>
            hne_i (M₂.injective (Sum.inr_injective (eT.injective h)))
          simp [edgeVec, hne_t]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    let c₁ : I₁ → RatFuncField Title := fun e =>
      c ⟨emb₁ e.1, Finset.mem_union_left M₂_edges (Finset.mem_image_of_mem emb₁ e.2)⟩
    have hc₁_zero : ∀ e : I₁, c₁ e = 0 := by
      apply hlin_ext
      ext v₁
      have heval := congr_fun hc (ιV v₁)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.comp_apply] at heval ⊢
      have hsum_eq : (∑ x : φ I₁, c x * edgeVec x.1 (ιV v₁)) =
          ∑ e : I₁, c₁ e * ψ (edgeVec e.1 v₁) := by
        have hzero_m₂ : (∑ x : φ I₁, c x * edgeVec x.1 (ιV v₁)) =
            ∑ x ∈ (Finset.univ : Finset (φ I₁)).filter (fun x => x.1 ∈ I₁.image emb₁),
              c x * edgeVec x.1 (ιV v₁) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot => ?_
          rw [Finset.mem_filter] at hnot
          have hxm₂ : x.1 ∈ M₂_edges := by
            rcases Finset.mem_union.mp x.2 with h1 | h2
            · exact False.elim (hnot ⟨Finset.mem_univ x, h1⟩)
            · exact h2
          rw [hc_m₂ x hxm₂, zero_mul]
        rw [hzero_m₂]
        symm
        refine Finset.sum_bij
          (fun (e : I₁) _ =>
            (⟨emb₁ e.1, Finset.mem_union_left M₂_edges (Finset.mem_image_of_mem emb₁ e.2)⟩ :
              φ I₁))
          ?_ ?_ ?_ ?_
        · intro e _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem emb₁ e.2⟩
        · intro e₁ _ e₂ _ hEq
          exact Subtype.ext (hemb₁_inj (congrArg Subtype.val hEq))
        · intro x hx
          rw [Finset.mem_filter] at hx
          rcases Finset.mem_image.mp hx.2 with ⟨e, he, hEq⟩
          exact ⟨⟨e, he⟩, Finset.mem_univ _, Subtype.ext hEq⟩
        · intro e _
          rw [hedge_compat e.1 v₁]
      have hψ_alg : ∀ r : RatFuncField Title₁,
          (algebraMap (RatFuncField Title₁) (RatFuncField Title)) r = ψ r := fun _ => rfl
      simp_rw [hψ_alg]
      rw [← hsum_eq]
      exact heval
    intro x
    rcases Finset.mem_union.mp x.2 with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨e, he, hEq⟩
      have hx_eq : x = ⟨emb₁ e, Finset.mem_union_left M₂_edges (Finset.mem_image_of_mem emb₁ he)⟩ :=
        Subtype.ext hEq.symm
      rw [hx_eq]
      exact hc₁_zero ⟨e, he⟩
    · exact hc_m₂ x hx₂
  have hbase : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K := by omega
    exact_mod_cast this
  unfold certPotential
  change (∑ I₁ ∈ certIndepSets G₁, ((2 * K : ℕ) : ℝ) ^ (3 * I₁.card)) ≤
    ∑ I ∈ certIndepSets G, ((2 * K : ℕ) : ℝ) ^ (3 * I.card)
  calc
    (∑ I₁ ∈ certIndepSets G₁, ((2 * K : ℕ) : ℝ) ^ (3 * I₁.card))
        ≤ ∑ I₁ ∈ certIndepSets G₁, ((2 * K : ℕ) : ℝ) ^ (3 * (φ I₁).card) := by
          refine Finset.sum_le_sum fun I₁ _ => ?_
          have hcard_le : I₁.card ≤ (φ I₁).card := by
            rw [← Finset.card_image_of_injective I₁ hemb₁_inj]
            exact Finset.card_le_card Finset.subset_union_left
          exact pow_le_pow_right₀ hbase (Nat.mul_le_mul_left 3 hcard_le)
    _ = ∑ I ∈ (certIndepSets G₁).image φ, ((2 * K : ℕ) : ℝ) ^ (3 * I.card) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    _ ≤ ∑ I ∈ certIndepSets G, ((2 * K : ℕ) : ℝ) ^ (3 * I.card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro I hI
          rcases Finset.mem_image.mp hI with ⟨I₁, hI₁, rfl⟩
          exact hmaps I₁ hI₁

/-- Direct `Sum`-type specialization of `certPotential_division_le`. -/
theorem certPotential_division_sum_le {Buyer₁ Buyer₂ Title₁ Title₂ : Type*}
    [Fintype Buyer₁] [DecidableEq Buyer₁] [Fintype Buyer₂] [DecidableEq Buyer₂]
    [Fintype Title₁] [DecidableEq Title₁] [Fintype Title₂] [DecidableEq Title₂]
    {K : ℕ} (hK : 1 ≤ K)
    (G₁ : BipOpenGraph Buyer₁ Title₁)
    (G : BipOpenGraph (Buyer₁ ⊕ Buyer₂) (Title₁ ⊕ Title₂))
    (M₂ : Buyer₂ ≃ Title₂)
    (hG₁ : ∀ e ∈ G₁.edges, (Sum.inl e.1, Sum.inl e.2) ∈ G.edges)
    (hM₂ : ∀ i : Buyer₂, (Sum.inr i, Sum.inr (M₂ i)) ∈ G.edges) :
    certPotential K G₁ ≤ certPotential K G :=
  certPotential_division_le hK (Equiv.refl _) (Equiv.refl _) G₁ G M₂ hG₁ hM₂

/-! ### Section 3.2(a) Scale Parameters, Population Cutoff `K₀`, and Heavy Structure -/

/-- Fixed branching parameter `b = 128` (Section 3.2(a), p. 8, line 350). -/
def branchingParam : ℕ := 128

/-- Number of dense levels `H = max {1, ⌈log_b log(2 K)⌉}` (Section 3.2(a), line 352). -/
noncomputable def numDenseLevels (K : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.logb (branchingParam : ℝ) (Real.log (2 * (K : ℝ)))))

/-- Scale divisor `T_j = b^{5 j}` at level `j` (Section 3.2(a), line 352). -/
def scaleT (j : ℕ) : ℕ :=
  branchingParam ^ (5 * j)

/-- Edge-density unit `A_j = K^2 / T_j` at level `j` (Section 3.2(a), line 353). -/
noncomputable def scaleA (K j : ℕ) : ℝ :=
  ((K : ℝ) ^ 2) / (scaleT j : ℝ)

/-- Heavy title degree threshold `d_j = ⌊K / T_j⌋` at level `j` (Section 3.2(a), line 353). -/
def heavyCutoff (K j : ℕ) : ℕ :=
  K / scaleT j

/-- Stock size `m_j = ⌈K / T_j⌉` for the next level (Section 3.2(a), line 353). -/
def nextStockSize (K j : ℕ) : ℕ :=
  (K + scaleT j - 1) / scaleT j

/-- Quantitative large-population scale conditions at phase size `K` and heavy cutoff `d`
(Section 3.2(a), p. 8, lines 370–373). -/
def ScaleConditions (C_star : ℝ) (K d : ℕ) : Prop :=
  1 ≤ K ∧
  1000 ≤ d ∧
  (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d : ℝ) ∧
  (K : ℝ) / (d : ℝ) ≤ (d : ℝ) / 10000 ∧
  C_star * (K : ℝ) / ((d : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) ≤ 1 / Real.sqrt (K : ℝ)

/-- Existence of the population cutoff `K₀` so that `ScaleConditions C_star K (heavyCutoff K j)`
holds for every `K ≥ K₀` and every dense level `1 ≤ j ≤ H(K)`
(Section 3.2(a), p. 8, lines 368–373). -/
theorem exists_populationCutoff (C_star : ℝ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ j : ℕ, 1 ≤ j → j ≤ numDenseLevels K →
      ScaleConditions C_star K (heavyCutoff K j) := by
  let B₁ : ℝ := (4 * ((12800 : ℝ) ^ 5)) ^ (10 : ℕ)
  let B₂ : ℝ := (100000 : ℝ) ^ (2 : ℕ)
  let B₃ : ℝ := (max C_star 0 + 2) ^ (10 : ℕ)
  let K₀ : ℕ := max 2 (max (Nat.ceil B₁) (max (Nat.ceil B₂) (Nat.ceil B₃)))
  refine ⟨K₀, fun K hK j hj1 hjH => ?_⟩
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have hK1 : 1 ≤ K := by omega
  have hK_right : max (Nat.ceil B₁) (max (Nat.ceil B₂) (Nat.ceil B₃)) ≤ K :=
    le_trans (le_max_right _ _) hK
  have hK_ge1 : B₁ ≤ (K : ℝ) := by
    have hnat : Nat.ceil B₁ ≤ K := le_trans (le_max_left _ _) hK_right
    exact le_trans (Nat.le_ceil B₁) (by exact_mod_cast hnat)
  have hK_ge2 : B₂ ≤ (K : ℝ) := by
    have hnat : Nat.ceil B₂ ≤ K :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK_right)
    exact le_trans (Nat.le_ceil B₂) (by exact_mod_cast hnat)
  have hK_ge3 : B₃ ≤ (K : ℝ) := by
    have hnat : Nat.ceil B₃ ≤ K :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK_right)
    exact le_trans (Nat.le_ceil B₃) (by exact_mod_cast hnat)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have h2K_gt1 : (1 : ℝ) < 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hlog2K_pos : 0 < Real.log (2 * (K : ℝ)) := Real.log_pos h2K_gt1
  -- Bound `log(2 K) ≤ 50 * (2 K)^{1/50}` using `log y ≤ y - 1` at `y = (2 K)^{1/50}`:
  have hlog_bound : Real.log (2 * (K : ℝ)) ≤ 50 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50)) := by
    let y := (2 * (K : ℝ)) ^ ((1 : ℝ) / 50)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos h2K_pos _
    have h1 := Real.log_le_sub_one_of_pos hy_pos
    have h2 : Real.log y = ((1 : ℝ) / 50) * Real.log (2 * (K : ℝ)) :=
      Real.log_rpow h2K_pos ((1 : ℝ) / 50)
    rw [h2] at h1
    linarith
  -- Bound `128^{H(K)} ≤ 128 * max 1 (log(2 K))`
  let H := numDenseLevels K
  have h128H : ((branchingParam : ℝ) ^ H) ≤ 128 * max 1 (Real.log (2 * (K : ℝ))) := by
    dsimp [H, numDenseLevels, branchingParam]
    let c := Nat.ceil (Real.logb 128 (Real.log (2 * (K : ℝ))))
    by_cases hc : c ≤ 1
    · have hmax : max 1 c = 1 := Nat.max_eq_left hc
      rw [hmax, pow_one]
      have h1 : (1 : ℝ) ≤ max 1 (Real.log (2 * (K : ℝ))) := le_max_left _ _
      linarith
    · have hc2 : 2 ≤ c := by omega
      have hmax : max 1 c = c := Nat.max_eq_right (by omega)
      rw [hmax]
      have hlogb_pos : 0 ≤ Real.logb 128 (Real.log (2 * (K : ℝ))) := by
        by_contra hneg
        push Not at hneg
        have hc0 : c = 0 := Nat.ceil_eq_zero.mpr hneg.le
        omega
      have hlt : ((c - 1 : ℕ) : ℝ) < Real.logb 128 (Real.log (2 * (K : ℝ))) := by
        have h1 := Nat.ceil_lt_add_one hlogb_pos
        have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hlog128_pos : 0 < Real.log 128 := Real.log_pos (by norm_num)
      rw [Real.logb] at hlt
      have hmul_lt : ((c - 1 : ℕ) : ℝ) * Real.log 128 < Real.log (Real.log (2 * (K : ℝ))) :=
        (lt_div_iff₀ hlog128_pos).mp hlt
      have hexp : ((128 : ℝ) ^ (c - 1)) ≤ Real.log (2 * (K : ℝ)) := by
        have hpow_exp : ((128 : ℝ) ^ (c - 1)) = Real.exp (((c - 1 : ℕ) : ℝ) * Real.log 128) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
          ring_nf
        rw [hpow_exp, ← Real.exp_log hlog2K_pos]
        exact Real.exp_le_exp.mpr hmul_lt.le
      have hc_eq : (128 : ℝ) ^ c = 128 * (128 : ℝ) ^ (c - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ c by omega), pow_succ, mul_comm]
      rw [hc_eq]
      have hle_max : Real.log (2 * (K : ℝ)) ≤ max 1 (Real.log (2 * (K : ℝ))) := le_max_right _ _
      linarith
  have hmax_log :
      max (1 : ℝ) (Real.log (2 * (K : ℝ))) ≤ 50 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50)) := by
    refine max_le ?_ hlog_bound
    have h1 : (1 : ℝ) ≤ (2 * (K : ℝ)) ^ ((1 : ℝ) / 50) :=
      Real.one_le_rpow h2K_gt1.le (by norm_num)
    linarith
  have hTH_le : (scaleT H : ℝ) ≤ ((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10)) := by
    have hTH_eq : (scaleT H : ℝ) = ((branchingParam : ℝ) ^ H) ^ 5 := by
      unfold scaleT
      push_cast
      rw [mul_comm 5 H, pow_mul]
    rw [hTH_eq]
    have hbase_le : ((branchingParam : ℝ) ^ H) ≤ 6400 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50)) := by
      calc
        ((branchingParam : ℝ) ^ H) ≤ 128 * max 1 (Real.log (2 * (K : ℝ))) := h128H
        _ ≤ 128 * (50 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50))) := by linarith
        _ = 6400 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50)) := by ring
    have hpow5 : (6400 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50))) ^ 5 =
        ((6400 : ℝ) ^ 5) * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 10)) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * (K : ℝ)) ^ _), ← Real.rpow_mul h2K_pos.le]
      norm_num
    have h2rpow : (2 * (K : ℝ)) ^ ((1 : ℝ) / 10) ≤ 2 * ((K : ℝ) ^ ((1 : ℝ) / 10)) := by
      rw [Real.mul_rpow (by norm_num) hK_pos.le]
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2le
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hK_pos.le _)
    calc
      ((branchingParam : ℝ) ^ H) ^ 5
          ≤ (6400 * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 50))) ^ 5 :=
            pow_le_pow_left₀ (by positivity) hbase_le 5
      _ = ((6400 : ℝ) ^ 5) * ((2 * (K : ℝ)) ^ ((1 : ℝ) / 10)) := hpow5
      _ ≤ ((6400 : ℝ) ^ 5) * (2 * ((K : ℝ) ^ ((1 : ℝ) / 10))) :=
            mul_le_mul_of_nonneg_left h2rpow (by positivity)
      _ ≤ ((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10)) := by
            have h64 : ((6400 : ℝ) ^ 5) * 2 ≤ (12800 : ℝ) ^ 5 := by
              have : (12800 : ℝ) ^ 5 = (2 : ℝ) ^ 5 * (6400 : ℝ) ^ 5 := by ring
              rw [this]
              have h64_pos : (0 : ℝ) < (6400 : ℝ) ^ 5 := by positivity
              linarith
            have hr_nn : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hK_pos.le _
            calc
              ((6400 : ℝ) ^ 5) * (2 * ((K : ℝ) ^ ((1 : ℝ) / 10)))
                  = (((6400 : ℝ) ^ 5) * 2) * ((K : ℝ) ^ ((1 : ℝ) / 10)) := by ring
              _ ≤ ((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10)) :=
                  mul_le_mul_of_nonneg_right h64 hr_nn
  -- Deduce `K^{1/10} ≥ 4 * 12800^5`, so `K / T_H ≥ K^{4/5} + 1`
  have hK10_ge : 4 * ((12800 : ℝ) ^ 5) ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := by
    have hr := Real.rpow_le_rpow (by dsimp [B₁]; positivity) hK_ge1 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    dsimp [B₁] at hr
    rw [← Real.rpow_natCast (4 * ((12800 : ℝ) ^ 5)),
      ← Real.rpow_mul (by positivity)] at hr
    have hexp1 : ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 := by norm_num
    rw [hexp1, Real.rpow_one] at hr
    exact hr
  have hTH_pos_nat : 0 < scaleT H := by
    unfold scaleT branchingParam
    positivity
  have hTH_pos : (0 : ℝ) < (scaleT H : ℝ) := by exact_mod_cast hTH_pos_nat
  have hK_split : (K : ℝ) = (K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  have hK5_split : (K : ℝ) ^ ((1 : ℝ) / 5) =
      (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  have hdiv_TH : (K : ℝ) ^ ((4 : ℝ) / 5) + 1 ≤ (K : ℝ) / (scaleT H : ℝ) := by
    rw [le_div_iff₀ hTH_pos]
    have h1 : ((K : ℝ) ^ ((4 : ℝ) / 5) + 1) * (scaleT H : ℝ) ≤
        (2 * (K : ℝ) ^ ((4 : ℝ) / 5)) * (((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10))) := by
      have hK45_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ ((4 : ℝ) / 5) :=
        Real.one_le_rpow (by exact_mod_cast hK1) (by norm_num)
      refine mul_le_mul (by linarith) hTH_le hTH_pos.le (by positivity)
    have h2 : (2 * (K : ℝ) ^ ((4 : ℝ) / 5)) * (((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10))) ≤
        (K : ℝ) := by
      conv_rhs => rw [hK_split, hK5_split]
      have hmul : (2 : ℝ) * ((12800 : ℝ) ^ 5) ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := by
        have : (0 : ℝ) < (12800 : ℝ) ^ 5 := by positivity
        linarith
      calc
        (2 * (K : ℝ) ^ ((4 : ℝ) / 5)) * (((12800 : ℝ) ^ 5) * ((K : ℝ) ^ ((1 : ℝ) / 10)))
            = ((K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 10)) *
                (2 * ((12800 : ℝ) ^ 5)) := by ring
        _ ≤ ((K : ℝ) ^ ((4 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 10)) *
              ((K : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (K : ℝ) ^ ((4 : ℝ) / 5) * ((K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 10)) := by
            ring
    linarith
  have hdH_ge : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (heavyCutoff K H : ℝ) := by
    unfold heavyCutoff
    have hmod := Nat.mod_add_div K (scaleT H)
    have hlt_mod : K % scaleT H < scaleT H := Nat.mod_lt K hTH_pos_nat
    have hcast_eq : (K : ℝ) = ((K % scaleT H : ℕ) : ℝ) +
        (scaleT H : ℝ) * ((K / scaleT H : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    have hmod_le : ((K % scaleT H : ℕ) : ℝ) ≤ (scaleT H : ℝ) := by exact_mod_cast hlt_mod.le
    have hdiv_le : (K : ℝ) / (scaleT H : ℝ) - 1 ≤ ((K / scaleT H : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hTH_pos]
      linarith
    linarith
  have hTj_le : scaleT j ≤ scaleT H := by
    unfold scaleT branchingParam
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 5 hjH)
  have hTj_pos : 0 < scaleT j := by
    unfold scaleT branchingParam
    positivity
  have hdj_ge_dH : heavyCutoff K H ≤ heavyCutoff K j :=
    Nat.div_le_div_left hTj_le hTj_pos
  have hdj_ge_K45 : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (heavyCutoff K j : ℝ) :=
    le_trans hdH_ge (by exact_mod_cast hdj_ge_dH)
  -- Verify `1000 ≤ d_j` and `K / d_j ≤ d_j / 10000`
  have hK35_ge : (10000 : ℝ) ≤ (K : ℝ) ^ ((3 : ℝ) / 5) := by
    have hr := Real.rpow_le_rpow (by dsimp [B₂]; positivity) hK_ge2 (show (0 : ℝ) ≤ 3 / 5 by norm_num)
    dsimp [B₂] at hr
    rw [← Real.rpow_natCast (100000 : ℝ), ← Real.rpow_mul (by norm_num)] at hr
    have h65 : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 5) = 6 / 5 := by norm_num
    rw [h65] at hr
    have h10 : (10000 : ℝ) ≤ (100000 : ℝ) ^ ((6 : ℝ) / 5) := by
      have h1 : (100000 : ℝ) ^ (1 : ℝ) ≤ (100000 : ℝ) ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1
      linarith
    exact le_trans h10 hr
  have hd_ge_1000 : 1000 ≤ heavyCutoff K j := by
    have h1 : (10000 : ℝ) ≤ (K : ℝ) ^ ((4 : ℝ) / 5) := by
      refine le_trans hK35_ge ?_
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by norm_num)
    have h2 : (1000 : ℝ) ≤ (heavyCutoff K j : ℝ) := by linarith
    exact_mod_cast h2
  have hd_pos : (0 : ℝ) < (heavyCutoff K j : ℝ) := by
    have : (1000 : ℝ) ≤ (heavyCutoff K j : ℝ) := by exact_mod_cast hd_ge_1000
    linarith
  have hKd_ratio : (K : ℝ) / (heavyCutoff K j : ℝ) ≤ (heavyCutoff K j : ℝ) / 10000 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    have hsq : ((K : ℝ) ^ ((4 : ℝ) / 5)) * ((K : ℝ) ^ ((4 : ℝ) / 5)) ≤
        (heavyCutoff K j : ℝ) * (heavyCutoff K j : ℝ) :=
      mul_le_mul hdj_ge_K45 hdj_ge_K45 (by positivity) hd_pos.le
    have hexp : (K : ℝ) * (10000 : ℝ) ≤ ((K : ℝ) ^ ((4 : ℝ) / 5)) * ((K : ℝ) ^ ((4 : ℝ) / 5)) := by
      rw [← Real.rpow_add hK_pos]
      have h85 : (4 : ℝ) / 5 + 4 / 5 = 1 + 3 / 5 := by norm_num
      rw [h85, Real.rpow_add hK_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hK35_ge hK_pos.le
    linarith
  -- Verify `C_* K / d_j^2 + 1 / (2 K^2) ≤ 1 / √K`
  have hcert_ratio : C_star * (K : ℝ) / ((heavyCutoff K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) ≤
      1 / Real.sqrt (K : ℝ) := by
    let Cplus : ℝ := max C_star 0
    have hC_le : C_star ≤ Cplus := le_max_left _ _
    have hC_nn : 0 ≤ Cplus := le_max_right _ _
    have hd2_ge : (K : ℝ) ^ ((8 : ℝ) / 5) ≤ (heavyCutoff K j : ℝ) ^ 2 := by
      have hsq : ((K : ℝ) ^ ((4 : ℝ) / 5)) ^ (2 : ℕ) ≤ (heavyCutoff K j : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdj_ge_K45 2
      rw [← Real.rpow_natCast ((K : ℝ) ^ _), ← Real.rpow_mul hK_pos.le] at hsq
      have h85 : (4 : ℝ) / 5 * ((2 : ℕ) : ℝ) = 8 / 5 := by norm_num
      rwa [h85] at hsq
    have hsub_pow : (K : ℝ) / ((K : ℝ) ^ ((8 : ℝ) / 5)) = (K : ℝ) ^ (-(3 : ℝ) / 5) := by
      nth_rw 1 [← Real.rpow_one (K : ℝ)]
      rw [← Real.rpow_sub hK_pos]
      norm_num
    have hterm1 : C_star * (K : ℝ) / ((heavyCutoff K j : ℝ) ^ 2) ≤
        Cplus * ((K : ℝ) ^ (-(3 : ℝ) / 5)) := by
      calc
        C_star * (K : ℝ) / ((heavyCutoff K j : ℝ) ^ 2)
            ≤ Cplus * (K : ℝ) / ((heavyCutoff K j : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right hC_le hK_pos.le
        _ ≤ Cplus * (K : ℝ) / ((K : ℝ) ^ ((8 : ℝ) / 5)) := by
              refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hK_pos _) hd2_ge
        _ = Cplus * ((K : ℝ) ^ (-(3 : ℝ) / 5)) := by
              rw [mul_div_assoc, hsub_pow]
    have hterm2 : 1 / (2 * (K : ℝ) ^ 2) ≤ (K : ℝ) ^ (-(3 : ℝ) / 5) := by
      have hK_1le : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hr : (K : ℝ) ^ ((3 : ℝ) / 5) ≤ (K : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hK_1le (by norm_num)
      rw [Real.rpow_ofNat] at hr
      have h2K2 : (K : ℝ) ^ ((3 : ℝ) / 5) ≤ 2 * (K : ℝ) ^ 2 := by linarith [sq_nonneg (K : ℝ)]
      have hneg : (K : ℝ) ^ (-(3 : ℝ) / 5) = 1 / ((K : ℝ) ^ ((3 : ℝ) / 5)) := by
        rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hK_pos.le, one_div]
      rw [hneg]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hK_pos _) h2K2
    have hMc_le : Cplus + 1 ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := by
      have hr := Real.rpow_le_rpow (by dsimp [B₃]; positivity) hK_ge3 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      dsimp [B₃] at hr
      rw [← Real.rpow_natCast (max C_star 0 + 2), ← Real.rpow_mul (by positivity)] at hr
      have hexp1 : ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 := by norm_num
      rw [hexp1, Real.rpow_one] at hr
      dsimp [Cplus]
      linarith
    have hsqrt_eq : 1 / Real.sqrt (K : ℝ) =
        ((K : ℝ) ^ ((1 : ℝ) / 10)) * ((K : ℝ) ^ (-(3 : ℝ) / 5)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hK_pos.le, ← Real.rpow_add hK_pos]
      norm_num
    rw [hsqrt_eq]
    calc
      C_star * (K : ℝ) / ((heavyCutoff K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2)
          ≤ (Cplus + 1) * ((K : ℝ) ^ (-(3 : ℝ) / 5)) := by linarith
      _ ≤ ((K : ℝ) ^ ((1 : ℝ) / 10)) * ((K : ℝ) ^ (-(3 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hMc_le (Real.rpow_nonneg hK_pos.le _)
  exact ⟨hK1, hd_ge_1000, hdj_ge_K45, hKd_ratio, hcert_ratio⟩

/-! ### Heavy Titles, Heavy Components, and Monitored Heavy Structure -/

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-- Title `l` is heavy at degree threshold `d` if `d ≤ G.titleDeg l` (Section 3.2(a), line 359). -/
def IsHeavyTitle [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) (l : Title) : Prop :=
  d ≤ G.titleDeg l

/-- Finset of all heavy titles of `G` at threshold `d`. -/
def heavyTitles [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) : Finset Title :=
  Finset.univ.filter (fun l => d ≤ G.titleDeg l)

@[simp]
lemma mem_heavyTitles [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {l : Title} :
    l ∈ G.heavyTitles d ↔ d ≤ G.titleDeg l := by
  simp [heavyTitles]

/-- Subgraph of `G` formed by all incidences at heavy titles (Section 3.2(a), lines 359–360). -/
def heavySubgraph [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) : BipOpenGraph Buyer Title :=
  G.filterEdges (fun e => d ≤ G.titleDeg e.2)

@[simp]
lemma mem_heavySubgraph_edges [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {e : Buyer × Title} :
    e ∈ (G.heavySubgraph d).edges ↔ e ∈ G.edges ∧ d ≤ G.titleDeg e.2 := by
  simp [heavySubgraph, filterEdges]

/-- `(R_B, R_T)` is a heavy component of `G` at threshold `d` if `R_T` is nonempty, consists of
heavy titles, and `R_B ⊕ R_T` is a single connected component of `(G.heavySubgraph d).toSimpleGraph`
(Section 3.2(a), lines 359–360). -/
def IsHeavyComponent [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ)
    (R_B : Finset Buyer) (R_T : Finset Title) : Prop :=
  R_T.Nonempty ∧
  R_T ⊆ G.heavyTitles d ∧
  ∃ c : (G.heavySubgraph d).toSimpleGraph.ConnectedComponent,
    (∀ i : Buyer, i ∈ R_B ↔
      (G.heavySubgraph d).toSimpleGraph.connectedComponentMk (Sum.inl i) = c) ∧
    (∀ l : Title, l ∈ R_T ↔
      l ∈ G.heavyTitles d ∧
      (G.heavySubgraph d).toSimpleGraph.connectedComponentMk (Sum.inr l) = c)

/-- A heavy component `(R_B, R_T)` is retained at threshold `(d, retCutoff)` (where
`retCutoff = 100 K / t` at scale `t`) if some buyer in `R_B` has strictly more than `retCutoff`
heavy neighbors in `G` (Section 3.2(a), line 361 & Section 3.3, lines 544–545). -/
def IsRetainedHeavyComponent [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) (retCutoff : ℝ)
    (R_B : Finset Buyer) (R_T : Finset Title) : Prop :=
  G.IsHeavyComponent d R_B R_T ∧
  ∃ i ∈ R_B, retCutoff < (((G.neighbors i).filter (fun l => d ≤ G.titleDeg l)).card : ℝ)

/-- Every reader in `G` of a heavy title `l ∈ R_T` in a heavy component `(R_B, R_T)` belongs to
`R_B`. -/
lemma readers_subset_of_isHeavyComponent
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {R_B : Finset Buyer} {R_T : Finset Title}
    (hcomp : G.IsHeavyComponent d R_B R_T) {l : Title} (hl : l ∈ R_T) :
    G.readers l ⊆ R_B := by
  rcases hcomp with ⟨_, _, c, hRB, hRT⟩
  obtain ⟨hl_heavy, hl_c⟩ := (hRT l).mp hl
  rw [mem_heavyTitles] at hl_heavy
  intro i hi
  rw [mem_readers] at hi
  rw [hRB]
  have hadj : (G.heavySubgraph d).toSimpleGraph.Adj (Sum.inl i) (Sum.inr l) := by
    simp [toSimpleGraph, hi, hl_heavy]
  exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hl_c

/-- Every heavy neighbor in `G` of a buyer `i ∈ R_B` in a heavy component `(R_B, R_T)` belongs to
`R_T`. -/
lemma heavyNeighbors_subset_of_isHeavyComponent
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {R_B : Finset Buyer} {R_T : Finset Title}
    (hcomp : G.IsHeavyComponent d R_B R_T) {i : Buyer} (hi : i ∈ R_B) :
    (G.neighbors i).filter (fun l => d ≤ G.titleDeg l) ⊆ R_T := by
  rcases hcomp with ⟨_, _, c, hRB, hRT⟩
  have hi_c := (hRB i).mp hi
  intro l hl
  rw [Finset.mem_filter, mem_neighbors] at hl
  rw [hRT]
  refine ⟨mem_heavyTitles.mpr hl.2, ?_⟩
  have hadj : (G.heavySubgraph d).toSimpleGraph.Adj (Sum.inr l) (Sum.inl i) := by
    simp [toSimpleGraph, hl.1, hl.2]
  exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hi_c

/-- Dense-entrance guarantee (Section 3.3, p. 11, lines 540–545): if `|Buyer| ≤ K`, `|Title| ≤ K`,
`d = ⌊K / t⌋` (`t ≥ 1`), and `G` has strictly more than `500 K^2 / t` edges, then `G` possesses at
least one retained heavy component `(R_B, R_T)`. -/
theorem exists_retained_heavy_component
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {K t : ℕ} (ht : 1 ≤ t)
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K)
    (hdense : (500 * (K : ℝ) ^ 2) / (t : ℝ) < (G.numEdges : ℝ)) :
    ∃ (R_B : Finset Buyer) (R_T : Finset Title),
      G.IsRetainedHeavyComponent (K / t) ((100 * (K : ℝ)) / (t : ℝ)) R_B R_T := by
  let d := K / t
  let retCutoff : ℝ := (100 * (K : ℝ)) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hd_le : (d : ℝ) ≤ (K : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    have hmul : (K / t) * t ≤ K := Nat.div_mul_le_self K t
    exact_mod_cast hmul
  -- Partition `G.edges` into incidences at light titles and incidences at heavy titles:
  let lightTitles := Finset.univ.filter (fun l : Title => ¬ (d ≤ G.titleDeg l))
  have hsplit_edges : G.numEdges =
      (∑ l ∈ lightTitles, G.titleDeg l) +
      (∑ i : Buyer, ((G.neighbors i).filter (fun l => d ≤ G.titleDeg l)).card) := by
    have hpart_edges :
        (G.edges.filter (fun e => ¬ (d ≤ G.titleDeg e.2))).card +
        (G.edges.filter (fun e => d ≤ G.titleDeg e.2)).card = G.edges.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hlight_eq : (G.edges.filter (fun e => ¬ (d ≤ G.titleDeg e.2))).card =
        ∑ l ∈ lightTitles, G.titleDeg l := by
      let G_light := G.filterEdges (fun e => ¬ (d ≤ G.titleDeg e.2))
      change G_light.numEdges = _
      rw [← G_light.sum_titleDeg]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Title => ¬ (d ≤ G.titleDeg l))]
      have hzero : (∑ l ∈ Finset.univ.filter (fun l : Title => ¬ ¬ (d ≤ G.titleDeg l)),
          G_light.titleDeg l) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finset.mem_filter, Classical.not_not] at hl
        have hEmpty : G_light.readers l = ∅ := by
          ext i; simp [G_light, filterEdges, hl]
        simp [titleDeg, hEmpty]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_filter] at hl
      have hEq : G_light.readers l = G.readers l := by
        ext i
        simp only [G_light, filterEdges, mem_readers, Finset.mem_filter, and_iff_left_iff_imp]
        exact fun _ => hl.2
      simp [titleDeg, hEq]
    have hheavy_eq : (G.edges.filter (fun e => d ≤ G.titleDeg e.2)).card =
        ∑ i : Buyer, ((G.neighbors i).filter (fun l => d ≤ G.titleDeg l)).card := by
      change (G.heavySubgraph d).numEdges = _
      rw [← (G.heavySubgraph d).sum_buyerDeg]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold buyerDeg
      congr 1
      ext l
      simp
    unfold numEdges
    rw [← hpart_edges, hlight_eq, hheavy_eq]
  have hlight_le : ((∑ l ∈ lightTitles, G.titleDeg l : ℕ) : ℝ) ≤ ((K : ℝ) ^ 2) / (t : ℝ) := by
    have hnat : (∑ l ∈ lightTitles, G.titleDeg l) ≤ K * d := by
      calc
        (∑ l ∈ lightTitles, G.titleDeg l) ≤ ∑ _l ∈ lightTitles, d := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [Finset.mem_filter] at hl
          omega
        _ = lightTitles.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Fintype.card Title * d := Nat.mul_le_mul_right d (Finset.card_le_univ _)
        _ ≤ K * d := Nat.mul_le_mul_right d hT
    calc
      ((∑ l ∈ lightTitles, G.titleDeg l : ℕ) : ℝ) ≤ (K : ℝ) * (d : ℝ) := by exact_mod_cast hnat
      _ ≤ (K : ℝ) * ((K : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = ((K : ℝ) ^ 2) / (t : ℝ) := by ring
  have hex_buyer : ∃ r : Buyer,
      retCutoff < (((G.neighbors r).filter (fun l => d ≤ G.titleDeg l)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hheavy_le :
        ((∑ i : Buyer, ((G.neighbors i).filter (fun l => d ≤ G.titleDeg l)).card : ℕ) : ℝ) ≤
          (100 * (K : ℝ) ^ 2) / (t : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (∑ i : Buyer, (((G.neighbors i).filter (fun l => d ≤ G.titleDeg l)).card : ℝ))
            ≤ ∑ _i : Buyer, retCutoff := Finset.sum_le_sum fun i _ => hnone i
        _ = (Fintype.card Buyer : ℝ) * retCutoff := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (K : ℝ) * retCutoff :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
        _ = (100 * (K : ℝ) ^ 2) / (t : ℝ) := by dsimp [retCutoff]; ring
    have h101 : ((K : ℝ) ^ 2) / (t : ℝ) + (100 * (K : ℝ) ^ 2) / (t : ℝ) =
        (101 * (K : ℝ) ^ 2) / (t : ℝ) := by ring
    have htot_le : (G.numEdges : ℝ) ≤ (101 * (K : ℝ) ^ 2) / (t : ℝ) := by
      rw [hsplit_edges, Nat.cast_add, ← h101]
      exact add_le_add hlight_le hheavy_le
    have h101_le_500 : (101 * (K : ℝ) ^ 2) / (t : ℝ) ≤ (500 * (K : ℝ) ^ 2) / (t : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ ht_pos.le
      nlinarith [sq_nonneg (K : ℝ)]
    linarith
  obtain ⟨r, hr_gt⟩ := hex_buyer
  have hne_nhd : ((G.neighbors r).filter (fun l => d ≤ G.titleDeg l)).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (((G.neighbors r).filter (fun l => d ≤ G.titleDeg l)).card : ℝ) :=
      lt_of_le_of_lt (by positivity) hr_gt
    exact_mod_cast hpos
  obtain ⟨l₀, hl₀⟩ := hne_nhd
  rw [Finset.mem_filter, mem_neighbors] at hl₀
  let H_sub := (G.heavySubgraph d).toSimpleGraph
  let c := H_sub.connectedComponentMk (Sum.inr l₀)
  let R_B := Finset.univ.filter (fun i : Buyer => H_sub.connectedComponentMk (Sum.inl i) = c)
  let R_T := (G.heavyTitles d).filter (fun l : Title => H_sub.connectedComponentMk (Sum.inr l) = c)
  have hl₀_RT : l₀ ∈ R_T :=
    Finset.mem_filter.mpr ⟨mem_heavyTitles.mpr hl₀.2, rfl⟩
  have hr_RB : r ∈ R_B := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, ?_⟩
    have hadj : H_sub.Adj (Sum.inl r) (Sum.inr l₀) := by
      simp [H_sub, toSimpleGraph, hl₀.1, hl₀.2]
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  refine ⟨R_B, R_T, ⟨⟨l₀, hl₀_RT⟩, Finset.filter_subset _ _, c, ?_, ?_⟩, ⟨r, hr_RB, hr_gt⟩⟩
  · intro i
    simp [R_B, H_sub, d]
  · intro l
    simp [R_T, H_sub, d]

/-- `G` and `G'` have the same monitored heavy structure at `(d, retCutoff)` if they have the same
heavy titles, the same heavy components `(R_B, R_T)`, and the same retained heavy components
(Section 3.2(a), p. 9, lines 419–421). -/
def SameHeavyStructure [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (d : ℕ) (retCutoff : ℝ) (G G' : BipOpenGraph Buyer Title) : Prop :=
  G'.heavyTitles d = G.heavyTitles d ∧
  (∀ (R_B : Finset Buyer) (R_T : Finset Title),
    G'.IsHeavyComponent d R_B R_T ↔ G.IsHeavyComponent d R_B R_T) ∧
  (∀ (R_B : Finset Buyer) (R_T : Finset Title),
    G'.IsRetainedHeavyComponent d retCutoff R_B R_T ↔
      G.IsRetainedHeavyComponent d retCutoff R_B R_T)

/-! ### Section 3.3(c): Equation (3.3.1) and Proposition 3.3.4 -/

/-- **Equation (3.3.1)** (`eq:3.3.1`, p. 14, lines 688–695):
For an oriented score vector `y` (`y = z` or `y = -z`), suppose matching `P` of `G` has base weight
at least `W - ℓ` on base table `a`, and `y_{P[h]}` is within `δ` of the lowest `y`-score among
`G`-readers at `h`. If the physical matching weight `phys` satisfies
`|phys(Q) - (a(Q) + y_{Q[j]} - y_{Q[h]} + c)| ≤ ρ` for every perfect matching `Q` of `G`, then
every incidence `(i, j)` has physical forcing loss at least `y_{P[j]} - y_i - δ - ℓ - 2 ρ`. -/
theorem eq_3_3_1_forcing_loss_lower_bound
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (a : Buyer → Title → ℝ) (y : Buyer → ℝ) (j h : Title) (c rho ell delta : ℝ)
    (phys : (Buyer ≃ Title) → ℝ)
    (herr : ∀ Q ∈ G.perfectMatchings,
      |phys Q - (matchingScore a Q + y (Q.symm j) - y (Q.symm h) + c)| ≤ rho)
    {P : Buyer ≃ Title} (hPm : P ∈ G.perfectMatchings)
    (hbase : G.maxMatchingScore hM a - ell ≤ matchingScore a P)
    (hmin_h : ∀ u ∈ G.readers h, y (P.symm h) - delta ≤ y u)
    (i : Buyer) :
    G.HasPhysForcingLossAtLeast hM phys (y (P.symm j) - y i - delta - ell - 2 * rho) i j := by
  intro Q hQth
  rw [mem_matchingsThrough] at hQth
  rcases hQth with ⟨hQm, hQi⟩
  have hQsymm_j : Q.symm j = i := by
    rw [← hQi, Q.symm_apply_apply]
  have hQsymm_h_mem : Q.symm h ∈ G.readers h := by
    rw [mem_readers]
    simpa using (mem_perfectMatchings.mp hQm) (Q.symm h)
  have hh_diff := hmin_h (Q.symm h) hQsymm_h_mem
  have haQ_le := G.matchingScore_le_maxMatchingScore hM a hQm
  have heP := (abs_le.mp (herr P hPm)).1
  have heQ := (abs_le.mp (herr Q hQm)).2
  have hP_le_max := G.phys_le_maxPhysScore hM phys hPm
  rw [hQsymm_j] at heQ
  linarith

end BipOpenGraph

/-! #### Auxiliary Pigeonhole Gap and Median Lemmas for Proposition 3.3.4 -/

private lemma exists_score_gap {Buyer : Type*} [DecidableEq Buyer]
    (R_B : Finset Buyer) (z : Buyer → ℝ) {g : ℝ} (hg : 0 < g)
    {i_min i_max : Buyer} (hmin : i_min ∈ R_B) (hmax : i_max ∈ R_B)
    (hrange : g ≤ z i_max - z i_min) :
    ∃ tau : ℝ,
      (R_B.filter (fun i => z i ≤ tau)).Nonempty ∧
      (R_B.filter (fun i => tau + g / ((R_B.card : ℝ) - 1) ≤ z i)).Nonempty ∧
      ∀ i ∈ R_B, z i ≤ tau ∨ tau + g / ((R_B.card : ℝ) - 1) ≤ z i := by
  have hne_idx : i_min ≠ i_max := by
    intro hEq
    subst hEq
    linarith
  have hcard2 : 2 ≤ R_B.card :=
    Finset.one_lt_card.mpr ⟨i_min, hmin, i_max, hmax, hne_idx⟩
  let m : ℕ := R_B.card - 1
  have hm_pos : 0 < m := by omega
  have hm_cast : (m : ℝ) = (R_B.card : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let delta : ℝ := g / (m : ℝ)
  have hdelta_pos : 0 < delta := div_pos hg (by positivity)
  let inner := (R_B.erase i_min).erase i_max
  have hinner_card : inner.card < m := by
    have hmax_mem : i_max ∈ R_B.erase i_min :=
      Finset.mem_erase.mpr ⟨hne_idx.symm, hmax⟩
    rw [Finset.card_erase_of_mem hmax_mem, Finset.card_erase_of_mem hmin]
    omega
  let bucket : Fin m → Finset Buyer := fun r =>
    inner.filter (fun i =>
      z i_min + (r.1 : ℝ) * delta < z i ∧ z i < z i_min + ((r.1 : ℝ) + 1) * delta)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) bucket := by
    intro r₁ _ r₂ _ hne
    change Disjoint (bucket r₁) (bucket r₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [bucket, Finset.mem_filter] at hi₁ hi₂
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | hEq | hgt
    · have hle : ((r₁.1 : ℝ) + 1) ≤ (r₂.1 : ℝ) := by exact_mod_cast hlt
      have hmul : ((r₁.1 : ℝ) + 1) * delta ≤ (r₂.1 : ℝ) * delta :=
        mul_le_mul_of_nonneg_right hle hdelta_pos.le
      linarith
    · exact hne (Fin.ext hEq)
    · have hle : ((r₂.1 : ℝ) + 1) ≤ (r₁.1 : ℝ) := by exact_mod_cast hgt
      have hmul : ((r₂.1 : ℝ) + 1) * delta ≤ (r₁.1 : ℝ) * delta :=
        mul_le_mul_of_nonneg_right hle hdelta_pos.le
      linarith
  have hbiUnion_sub : Finset.univ.biUnion bucket ⊆ inner := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
    exact (Finset.mem_filter.mp hir).1
  have hex_empty : ∃ r : Fin m, bucket r = ∅ := by
    by_contra hall
    push Not at hall
    have hsum_ge : m ≤ (Finset.univ.biUnion bucket).card := by
      rw [Finset.card_biUnion hdisj]
      calc
        m = ∑ _r : Fin m, 1 := by simp
        _ ≤ ∑ r : Fin m, (bucket r).card :=
              Finset.sum_le_sum fun r _ => Finset.card_pos.mpr (hall r)
    have hle_inner := Finset.card_le_card hbiUnion_sub
    omega
  obtain ⟨r, hr_empty⟩ := hex_empty
  let tau : ℝ := z i_min + (r.1 : ℝ) * delta
  have htau_min : z i_min ≤ tau := by
    dsimp [tau]
    nlinarith [hdelta_pos]
  have htau_max : tau + g / ((R_B.card : ℝ) - 1) ≤ z i_max := by
    rw [← hm_cast]
    change z i_min + (r.1 : ℝ) * delta + delta ≤ z i_max
    have hr1 : ((r.1 : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast r.2
    have hmul : ((r.1 : ℝ) + 1) * delta ≤ (m : ℝ) * delta :=
      mul_le_mul_of_nonneg_right hr1 hdelta_pos.le
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hmdelta : (m : ℝ) * delta = g := mul_div_cancel₀ g hm_ne
    linarith
  refine ⟨tau, ⟨i_min, Finset.mem_filter.mpr ⟨hmin, htau_min⟩⟩,
    ⟨i_max, Finset.mem_filter.mpr ⟨hmax, htau_max⟩⟩, fun i hi => ?_⟩
  by_cases himin : i = i_min
  · subst himin; exact Or.inl htau_min
  · by_cases himax : i = i_max
    · subst himax; exact Or.inr htau_max
    · have hi_inner : i ∈ inner :=
        Finset.mem_erase.mpr ⟨himax, Finset.mem_erase.mpr ⟨himin, hi⟩⟩
      have hnot_b : i ∉ bucket r := by simp [hr_empty]
      simp only [bucket, Finset.mem_filter, hi_inner, true_and, not_and_or, not_lt] at hnot_b
      rcases hnot_b with h1 | h2
      · exact Or.inl h1
      · rw [← hm_cast]
        exact Or.inr (by dsimp [tau, delta] at h2 ⊢; linarith)

private lemma exists_reader_median {Buyer : Type*} [DecidableEq Buyer]
    (F : Finset Buyer) (hF : F.Nonempty) (z : Buyer → ℝ) :
    ∃ c : ℝ,
      F.card ≤ 2 * (F.filter (fun i => z i ≤ c)).card ∧
      F.card ≤ 2 * (F.filter (fun i => c ≤ z i)).card := by
  let V := F.image z
  have hVne : V.Nonempty := hF.image z
  let V_big := V.filter (fun c => F.card ≤ 2 * (F.filter (fun i => z i ≤ c)).card)
  have hV_big_ne : V_big.Nonempty := by
    let c_max := V.max' hVne
    refine ⟨c_max, Finset.mem_filter.mpr ⟨V.max'_mem hVne, ?_⟩⟩
    have hEq : F.filter (fun i => z i ≤ c_max) = F := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi
      exact V.le_max' (z i) (Finset.mem_image_of_mem z hi)
    rw [hEq]
    omega
  let c := V_big.min' hV_big_ne
  have hc_mem : c ∈ V_big := V_big.min'_mem hV_big_ne
  have hc_le : F.card ≤ 2 * (F.filter (fun i => z i ≤ c)).card :=
    (Finset.mem_filter.mp hc_mem).2
  refine ⟨c, hc_le, ?_⟩
  let F_lt := F.filter (fun i => z i < c)
  have hpart : F_lt.card + (F.filter (fun i => c ≤ z i)).card = F.card := by
    have hEq : F.filter (fun i => c ≤ z i) = F.filter (fun i => ¬ (z i < c)) := by
      ext i; simp [not_lt]
    rw [hEq]
    exact Finset.card_filter_add_card_filter_not _
  by_cases hlt_ne : F_lt.Nonempty
  · let V_lt := F_lt.image z
    have hV_lt_ne : V_lt.Nonempty := hlt_ne.image z
    let c' := V_lt.max' hV_lt_ne
    have hc'_mem_lt : c' ∈ V_lt := V_lt.max'_mem hV_lt_ne
    rcases Finset.mem_image.mp hc'_mem_lt with ⟨i₀, hi₀, hc'_eq⟩
    rw [Finset.mem_filter] at hi₀
    have hc'_in_V : c' ∈ V := hc'_eq ▸ Finset.mem_image_of_mem z hi₀.1
    have hc'_lt_c : c' < c := hc'_eq ▸ hi₀.2
    have hc'_not_big : c' ∉ V_big := fun hmem =>
      not_le_of_gt hc'_lt_c (V_big.min'_le c' hmem)
    have hsmall : 2 * (F.filter (fun i => z i ≤ c')).card < F.card := by
      by_contra hge
      push Not at hge
      exact hc'_not_big (Finset.mem_filter.mpr ⟨hc'_in_V, hge⟩)
    have hEq_lt : F_lt = F.filter (fun i => z i ≤ c') := by
      ext i
      simp only [F_lt, Finset.mem_filter]
      constructor
      · rintro ⟨hiF, hlt⟩
        exact ⟨hiF, V_lt.le_max' (z i) (Finset.mem_image_of_mem z (Finset.mem_filter.mpr ⟨hiF, hlt⟩))⟩
      · rintro ⟨hiF, hle⟩
        exact ⟨hiF, lt_of_le_of_lt hle hc'_lt_c⟩
    rw [← hEq_lt] at hsmall
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
    have hzero : F_lt.card = 0 := by simp [hlt_ne]
    omega

namespace BipOpenGraph

variable {Buyer Title : Type*}

private lemma exists_straddling_heavy_title
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G₀ : BipOpenGraph Buyer Title) (d : ℕ)
    {R_B R_low R_high : Finset Buyer} {R_T : Finset Title}
    (hcomp : G₀.IsHeavyComponent d R_B R_T)
    (hdisj_lh : Disjoint R_low R_high)
    (hcov_lh : ∀ b ∈ R_B, b ∈ R_low ∨ b ∈ R_high)
    {i_low i_high : Buyer}
    (hlow_RB : i_low ∈ R_B) (hlow_mem : i_low ∈ R_low)
    (hhigh_RB : i_high ∈ R_B) (hhigh_mem : i_high ∈ R_high) :
    ∃ j ∈ R_T,
      (∃ u_low ∈ G₀.readers j, u_low ∈ R_low) ∧
      (∃ u_high ∈ G₀.readers j, u_high ∈ R_high) := by
  rcases hcomp with ⟨hRT_ne, hRT_sub, c₀, hRB₀, hRT₀⟩
  have hcomp' : G₀.IsHeavyComponent d R_B R_T := ⟨hRT_ne, hRT_sub, c₀, hRB₀, hRT₀⟩
  have hc_low : (G₀.heavySubgraph d).toSimpleGraph.connectedComponentMk (Sum.inl i_low) = c₀ :=
    (hRB₀ i_low).mp hlow_RB
  have hc_high : (G₀.heavySubgraph d).toSimpleGraph.connectedComponentMk (Sum.inl i_high) = c₀ :=
    (hRB₀ i_high).mp hhigh_RB
  have hreach : (G₀.heavySubgraph d).toSimpleGraph.Reachable (Sum.inl i_low) (Sum.inl i_high) :=
    SimpleGraph.ConnectedComponent.exact (hc_low.trans hc_high.symm)
  rcases hreach with ⟨W⟩
  suffices hwalk : ∀ (n : ℕ) (b₁ : Buyer)
      (_ : (G₀.heavySubgraph d).toSimpleGraph.Walk (Sum.inl b₁) (Sum.inl i_high)),
      ∀ (W' : (G₀.heavySubgraph d).toSimpleGraph.Walk (Sum.inl b₁) (Sum.inl i_high)),
      W'.length = n → b₁ ∈ R_low →
      ∃ j ∈ R_T,
        (∃ u_low ∈ G₀.readers j, u_low ∈ R_low) ∧
        (∃ u_high ∈ G₀.readers j, u_high ∈ R_high) from
    hwalk W.length i_low W W rfl hlow_mem
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b₁ _ W' hlen hb₁_low
    cases W' with
    | nil =>
      exact False.elim (Finset.disjoint_left.mp hdisj_lh hb₁_low hhigh_mem)
    | @cons _ w_mid _ hadj₁ rest =>
      cases w_mid with
      | inl _ => exact False.elim hadj₁
      | inr j_mid =>
        cases rest with
        | @cons _ w_next _ hadj₂ rest₂ =>
          cases w_next with
          | inr _ => exact False.elim hadj₂
          | inl b_next =>
            have hj_edge₁ : (b₁, j_mid) ∈ G₀.edges ∧ d ≤ G₀.titleDeg j_mid := by
              simpa [toSimpleGraph] using hadj₁
            have hj_edge₂ : (b_next, j_mid) ∈ G₀.edges ∧ d ≤ G₀.titleDeg j_mid := by
              simpa [toSimpleGraph] using hadj₂
            have hj_RT : j_mid ∈ R_T :=
              G₀.heavyNeighbors_subset_of_isHeavyComponent hcomp'
                (by
                  rw [hRB₀]
                  have hr_high : (G₀.heavySubgraph d).toSimpleGraph.Reachable
                      (Sum.inl b₁) (Sum.inl i_high) :=
                    hadj₁.reachable.trans (hadj₂.reachable.trans rest₂.reachable)
                  exact (SimpleGraph.ConnectedComponent.eq.mpr hr_high).trans hc_high)
                (Finset.mem_filter.mpr ⟨G₀.mem_neighbors.mpr hj_edge₁.1, hj_edge₁.2⟩)
            have hb_next_RB : b_next ∈ R_B :=
              G₀.readers_subset_of_isHeavyComponent hcomp' hj_RT
                (G₀.mem_readers.mpr hj_edge₂.1)
            rcases hcov_lh b_next hb_next_RB with hnext_low | hnext_high
            · have hlt : rest₂.length < n := by
                rw [← hlen]; simp
              exact ih rest₂.length hlt b_next rest₂ rest₂ rfl hnext_low
            · exact ⟨j_mid, hj_RT,
                ⟨b₁, G₀.mem_readers.mpr hj_edge₁.1, hb₁_low⟩,
                ⟨b_next, G₀.mem_readers.mpr hj_edge₂.1, hnext_high⟩⟩

/-- **Proposition 3.3.4 (Choosing an exchange)** (`res:3.3.4`, pp. 14–16, lines 700–767):
Let `G` be an elementary open graph on `k` buyers and `k` titles in a phase of size `K`
(`K / 2 < k ≤ K`), and let `(R_B, R_T)` be a retained heavy component at a dense level with heavy
threshold `d` (`100 d ≤ retCutoff`, satisfying `ScaleConditions C_star K d` for some `1 ≤ C_star`).
Suppose the recorded buyer score differences `z : Buyer → ℝ` have range at least `g > 0` on `R_B`,
`s₀ = ⌊d / 1000⌋`, `R₀ = g / (1600 (k + 1))`, `λ = R₀ / (10^7 (K + 1)^3)`,
`0 < η ≤ λ / (100 (K + 1))`, and `0 ≤ ρ ≤ λ / 100`. Suppose for every ordered pair of distinct
heavy titles `j, h ∈ R_T`, the physical matching weights satisfy
`|phys_{jh}(P) - (a(P) + z_{P[j]} - z_{P[h]} + c_{jh})| ≤ ρ`.
Then either the base payment graph `G₀ = G.retainedGraph hM (matchingScore a) η` or some candidate
ordered exchange graph `G_{jh} = G.retainedGraph hM (phys j h) λ` (`j, h ∈ R_T`, `j ≠ h`)
gives a graph division (`¬ IsElementary`), changes the monitored heavy structure
(`¬ SameHeavyStructure d retCutoff G _`), closes at least `s₀` incidences at heavy titles of `R_T`,
or reduces `Φ` by a factor of at least `K^{1/2}` (`√K · Φ(G_{jh}) ≤ Φ(G)`). -/
theorem proposition_3_3_4
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (_hElem : G.IsElementary)
    {K k d : ℕ} {C_star retCutoff : ℝ}
    (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K d)
    (hkB : Fintype.card Buyer = k) (hkT : Fintype.card Title = k)
    (hk_le : k ≤ K) (hK_lt : K < 2 * k)
    (hret_cut : 100 * (d : ℝ) ≤ retCutoff)
    {R_B : Finset Buyer} {R_T : Finset Title}
    (hret : G.IsRetainedHeavyComponent d retCutoff R_B R_T)
    (hM : G.perfectMatchings.Nonempty)
    (a : Buyer → Title → ℝ) (z : Buyer → ℝ)
    (c : Title → Title → ℝ) (phys : Title → Title → (Buyer ≃ Title) → ℝ)
    {g eta rho : ℝ} (hg : 0 < g)
    (hrange : ∃ i_min ∈ R_B, ∃ i_max ∈ R_B, g ≤ z i_max - z i_min)
    (heta_pos : 0 < eta)
    (heta_le : eta ≤ (g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3)) /
      (100 * ((K : ℝ) + 1)))
    (_hrho_nn : 0 ≤ rho)
    (hrho_le : rho ≤ (g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3)) / 100)
    (herr : ∀ j ∈ R_T, ∀ h ∈ R_T, j ≠ h → ∀ P ∈ G.perfectMatchings,
      |phys j h P - (matchingScore a P + z (P.symm j) - z (P.symm h) + c j h)| ≤ rho) :
    let s₀ : ℕ := d / 1000
    let R₀ : ℝ := g / (1600 * ((k : ℝ) + 1))
    let lam : ℝ := R₀ / (10 ^ 7 * ((K : ℝ) + 1) ^ 3)
    let G₀ := G.retainedGraph hM (matchingScore a) eta
    (¬ G₀.IsElementary ∨
     ¬ SameHeavyStructure d retCutoff G G₀ ∨
     s₀ ≤ (G.edges.filter (fun e => e.2 ∈ R_T)).card -
          (G₀.edges.filter (fun e => e.2 ∈ R_T)).card) ∨
    ∃ j ∈ R_T, ∃ h ∈ R_T, j ≠ h ∧
      (¬ (G.retainedGraph hM (phys j h) lam).IsElementary ∨
       ¬ SameHeavyStructure d retCutoff G (G.retainedGraph hM (phys j h) lam) ∨
       s₀ ≤ (G.edges.filter (fun e => e.2 ∈ R_T)).card -
            ((G.retainedGraph hM (phys j h) lam).edges.filter (fun e => e.2 ∈ R_T)).card ∨
       Real.sqrt (K : ℝ) * certPotential K (G.retainedGraph hM (phys j h) lam) ≤
         certPotential K G) := by
  intro s₀ R₀ lam G₀
  rcases hscale with ⟨hK1, hd1000, _, hKd_ratio, hcert_scale⟩
  have hk1 : 1 ≤ k := by omega
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have heta_lam : eta ≤ lam / (100 * ((K : ℝ) + 1)) := heta_le
  have hrho_lam : rho ≤ lam / 100 := hrho_le
  by_contra hfail
  push Not at hfail
  rcases hfail with ⟨⟨hG₀_elem, hG₀_struct, hG₀_drop⟩, hcand_fail⟩
  -- Every matching `P` of `G₀` has base score `matchingScore a P ≥ W - k η`:
  obtain ⟨M_base, hM_base_mem, hM_base_opt⟩ := G.exists_max_matching hM a
  obtain ⟨p_base, hp_base⟩ :=
    G.exists_supportingSubsidy_of_maxMatchingScore hM a hM_base_mem hM_base_opt
  have hG₀_base_loss : ∀ P ∈ G₀.perfectMatchings,
      G.maxMatchingScore hM a - (k : ℝ) * eta ≤ matchingScore a P := by
    intro P hPm
    have hslack_each : ∀ i : Buyer, supportSlack a M_base p_base i (P i) ≤ eta := by
      intro i
      have heG₀ : (i, P i) ∈ G₀.edges := (mem_perfectMatchings.mp hPm) i
      rw [mem_retainedGraph_edges] at heG₀
      rcases heG₀ with ⟨_, hnot_loss⟩
      unfold HasPhysForcingLossAtLeast at hnot_loss
      push Not at hnot_loss
      obtain ⟨M', hM'th, hlt⟩ := hnot_loss
      have h1 := G.supportSlack_le_of_matchingThrough hM a hM_base_opt hp_base hM'th
      rw [maxPhysScore_matchingScore] at hlt
      linarith
    have hsum := sum_supportSlack_matching a M_base P p_base
    rw [hM_base_opt] at hsum
    have hsum_le : (∑ i : Buyer, supportSlack a M_base p_base i (P i)) ≤ (k : ℝ) * eta := by
      calc
        (∑ i : Buyer, supportSlack a M_base p_base i (P i))
            ≤ ∑ _i : Buyer, eta := Finset.sum_le_sum fun i _ => hslack_each i
        _ = (k : ℝ) * eta := by rw [Finset.sum_const, Finset.card_univ, hkB, nsmul_eq_mul]
    linarith
  -- Case split on whether some heavy title `h ∈ R_T` has reader range `< R₀` in `G`:
  by_cases hsmall_range : ∃ h ∈ R_T, ∀ i₁ ∈ G.readers h, ∀ i₂ ∈ G.readers h, z i₁ - z i₂ < R₀
  · -- Case 1 (lines 714–725): Score gap on `R_B` straddled by a heavy title `j ∈ R_T`
    obtain ⟨h, hh_RT, hh_narrow⟩ := hsmall_range
    obtain ⟨i_min, hmin_RB, i_max, hmax_RB, hrange_g⟩ := hrange
    obtain ⟨tau, hlow_ne, hhigh_ne, hRB_split⟩ :=
      exists_score_gap R_B z hg hmin_RB hmax_RB hrange_g
    let gap : ℝ := g / ((R_B.card : ℝ) - 1)
    let R_low := R_B.filter (fun i => z i ≤ tau)
    let R_high := R_B.filter (fun i => tau + gap ≤ z i)
    have hRB_card_le_k : R_B.card ≤ k := by
      rw [← hkB]; exact Finset.card_le_univ _
    have hRB_card_ge2 : 2 ≤ R_B.card := by
      have hne : i_min ≠ i_max := fun hEq => by subst hEq; linarith
      exact Finset.one_lt_card.mpr ⟨i_min, hmin_RB, i_max, hmax_RB, hne⟩
    have hgap_ge : g / ((k : ℝ) + 1) ≤ gap := by
      dsimp [gap]
      refine div_le_div_of_nonneg_left hg.le ?_ ?_
      · have : (2 : ℝ) ≤ (R_B.card : ℝ) := by exact_mod_cast hRB_card_ge2
        linarith
      · have : (R_B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hRB_card_le_k
        linarith
    have h1600_R₀ : 1600 * R₀ = g / ((k : ℝ) + 1) := by
      dsimp [R₀]
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk_ne]
    have hR₀_lt_gap : R₀ < gap := by linarith
    have hdisj_lh : Disjoint R_low R_high := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      linarith
    have hcov_lh : ∀ b ∈ R_B, b ∈ R_low ∨ b ∈ R_high := by
      intro b hb
      rcases hRB_split b hb with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hb, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hb, h2⟩)
    have hcomp_G₀ : G₀.IsHeavyComponent d R_B R_T :=
      (hG₀_struct.2.1 R_B R_T).mpr hret.1
    obtain ⟨i_low₀, hi_low₀⟩ := hlow_ne
    obtain ⟨i_high₀, hi_high₀⟩ := hhigh_ne
    obtain ⟨j, hj_RT, ⟨u_low, hu_low_G₀, hu_low_R⟩, ⟨u_high, hu_high_G₀, hu_high_R⟩⟩ :=
      exists_straddling_heavy_title G₀ d hcomp_G₀ hdisj_lh hcov_lh
        (Finset.mem_filter.mp hi_low₀).1 hi_low₀
        (Finset.mem_filter.mp hi_high₀).1 hi_high₀
    have hj_ne_h : j ≠ h := by
      intro hEq
      subst hEq
      have hu_low_G : u_low ∈ G.readers j :=
        G.mem_readers.mpr ((G.retainedGraph_edges_subset hM _ eta) (G₀.mem_readers.mp hu_low_G₀))
      have hu_high_G : u_high ∈ G.readers j :=
        G.mem_readers.mpr ((G.retainedGraph_edges_subset hM _ eta) (G₀.mem_readers.mp hu_high_G₀))
      have hlt_R₀ := hh_narrow u_high hu_high_G u_low hu_low_G
      rw [Finset.mem_filter] at hu_low_R hu_high_R
      linarith
    have hj_readers_RB : G.readers j ⊆ R_B :=
      G.readers_subset_of_isHeavyComponent hret.1 hj_RT
    have hj_deg : d ≤ (G.readers j).card :=
      mem_heavyTitles.mp (hret.1.2.1 hj_RT)
    let J_low := (G.readers j).filter (fun i => z i ≤ tau)
    let J_high := (G.readers j).filter (fun i => tau + gap ≤ z i)
    have hJ_sum : (G.readers j).card ≤ J_low.card + J_high.card := by
      have hsub_u : G.readers j ⊆ J_low ∪ J_high := by
        intro i hi
        rw [Finset.mem_union]
        rcases hRB_split i (hj_readers_RB hi) with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hi, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hi, h2⟩)
      exact le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
    have hmargin : lam < gap - R₀ - (k : ℝ) * eta - 2 * rho := by
      have hlam_le_R₀ : lam ≤ R₀ := by
        dsimp [lam]
        refine div_le_self hR₀_pos.le ?_
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
        have h1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
        have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
        exact one_le_mul_of_one_le_of_one_le h10 h1
      have hketa_le : (k : ℝ) * eta ≤ lam / 100 := by
        have hkK : (k : ℝ) ≤ (K : ℝ) + 1 := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
          linarith
        have h1 : (k : ℝ) * eta ≤ ((K : ℝ) + 1) * eta :=
          mul_le_mul_of_nonneg_right hkK heta_pos.le
        have h2 : ((K : ℝ) + 1) * eta ≤ lam / 100 := by
          have hmul := mul_le_mul_of_nonneg_left heta_lam
            (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
          have hneK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
          have hrhs : ((K : ℝ) + 1) * (lam / (100 * ((K : ℝ) + 1))) = lam / 100 := by
            field_simp [hneK1]
          linarith
        linarith
      linarith
    have hs₀_le_half : 2 * s₀ ≤ d := by dsimp [s₀]; omega
    by_cases hJ_side : s₀ ≤ J_low.card
    · obtain ⟨P, hP_G₀, hPu⟩ := hG₀_elem.2 (u_high, j) (G₀.mem_readers.mp hu_high_G₀)
      have hP_G : P ∈ G.perfectMatchings := by
        rw [mem_perfectMatchings] at hP_G₀ ⊢
        exact fun i => (G.retainedGraph_edges_subset hM _ eta) (hP_G₀ i)
      have hPsymm_j : P.symm j = u_high := by
        dsimp only at hPu; rw [← hPu, P.symm_apply_apply]
      have hPh_mem : P.symm h ∈ G.readers h := by
        rw [mem_readers]; simpa using (mem_perfectMatchings.mp hP_G) (P.symm h)
      have hmin_h : ∀ u ∈ G.readers h, z (P.symm h) - R₀ ≤ z u :=
        fun u hu => by linarith [hh_narrow (P.symm h) hPh_mem u hu]
      have hall_del : ∀ i ∈ J_low,
          (i, j) ∈ G.edges ∧ (i, j) ∉ (G.retainedGraph hM (phys j h) lam).edges := by
        intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨G.mem_readers.mp hi.1, ?_⟩
        rw [mem_retainedGraph_edges]
        rintro ⟨_, hnot_loss⟩
        apply hnot_loss
        have hloss := G.eq_3_3_1_forcing_loss_lower_bound hM a z j h (c j h) rho ((k : ℝ) * eta) R₀
          (phys j h) (herr j hj_RT h hh_RT hj_ne_h) hP_G (hG₀_base_loss P hP_G₀) hmin_h i
        intro Q hQ
        have hQ_le := hloss Q hQ
        have hzP : tau + gap ≤ z (P.symm j) := by
          rw [hPsymm_j]; exact (Finset.mem_filter.mp hu_high_R).2
        linarith
      have hdrop_ge : s₀ ≤ (G.edges.filter (fun e => e.2 ∈ R_T)).card -
          ((G.retainedGraph hM (phys j h) lam).edges.filter (fun e => e.2 ∈ R_T)).card := by
        let E_G := G.edges.filter (fun e => e.2 ∈ R_T)
        let E_cand := (G.retainedGraph hM (phys j h) lam).edges.filter (fun e => e.2 ∈ R_T)
        have hsub_E : E_cand ⊆ E_G :=
          Finset.filter_subset_filter _ (G.retainedGraph_edges_subset hM _ lam)
        rw [← Finset.card_sdiff_of_subset hsub_E]
        have himg_sub : J_low.image (fun i => (i, j)) ⊆ E_G \ E_cand := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
          obtain ⟨heG, he_not⟩ := hall_del i hi
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨heG, hj_RT⟩, fun h => he_not h.1⟩
        have hinj : Function.Injective (fun i : Buyer => (i, j)) := fun _ _ h => (Prod.mk.inj h).1
        calc
          s₀ ≤ J_low.card := hJ_side
          _ = (J_low.image (fun i => (i, j))).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (E_G \ E_cand).card := Finset.card_le_card himg_sub
      exact not_le_of_gt (hcand_fail j hj_RT h hh_RT hj_ne_h).2.2.1 hdrop_ge
    · have hJ_high_ge : s₀ ≤ J_high.card := by omega
      obtain ⟨P, hP_G₀, hPu⟩ := hG₀_elem.2 (u_low, j) (G₀.mem_readers.mp hu_low_G₀)
      have hP_G : P ∈ G.perfectMatchings := by
        rw [mem_perfectMatchings] at hP_G₀ ⊢
        exact fun i => (G.retainedGraph_edges_subset hM _ eta) (hP_G₀ i)
      have hPsymm_j : P.symm j = u_low := by
        dsimp only at hPu; rw [← hPu, P.symm_apply_apply]
      have hPh_mem : P.symm h ∈ G.readers h := by
        rw [mem_readers]; simpa using (mem_perfectMatchings.mp hP_G) (P.symm h)
      let y_neg : Buyer → ℝ := fun i => - z i
      have hmin_h : ∀ u ∈ G.readers h, y_neg (P.symm h) - R₀ ≤ y_neg u :=
        fun u hu => by dsimp [y_neg]; linarith [hh_narrow u hu (P.symm h) hPh_mem]
      have herr_hj : ∀ Q ∈ G.perfectMatchings,
          |phys h j Q - (matchingScore a Q + y_neg (Q.symm j) - y_neg (Q.symm h) + c h j)| ≤ rho := by
        intro Q hQm
        have h1 := herr h hh_RT j hj_RT hj_ne_h.symm Q hQm
        have hEq : matchingScore a Q + y_neg (Q.symm j) - y_neg (Q.symm h) + c h j =
            matchingScore a Q + z (Q.symm h) - z (Q.symm j) + c h j := by
          dsimp [y_neg]; ring
        rwa [hEq]
      have hall_del : ∀ i ∈ J_high,
          (i, j) ∈ G.edges ∧ (i, j) ∉ (G.retainedGraph hM (phys h j) lam).edges := by
        intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨G.mem_readers.mp hi.1, ?_⟩
        rw [mem_retainedGraph_edges]
        rintro ⟨_, hnot_loss⟩
        apply hnot_loss
        have hloss := G.eq_3_3_1_forcing_loss_lower_bound hM a y_neg j h (c h j) rho
          ((k : ℝ) * eta) R₀ (phys h j) herr_hj hP_G (hG₀_base_loss P hP_G₀) hmin_h i
        intro Q hQ
        have hQ_le := hloss Q hQ
        have hzP : z (P.symm j) ≤ tau := by
          rw [hPsymm_j]; exact (Finset.mem_filter.mp hu_low_R).2
        dsimp [y_neg] at hQ_le
        linarith
      have hdrop_ge : s₀ ≤ (G.edges.filter (fun e => e.2 ∈ R_T)).card -
          ((G.retainedGraph hM (phys h j) lam).edges.filter (fun e => e.2 ∈ R_T)).card := by
        let E_G := G.edges.filter (fun e => e.2 ∈ R_T)
        let E_cand := (G.retainedGraph hM (phys h j) lam).edges.filter (fun e => e.2 ∈ R_T)
        have hsub_E : E_cand ⊆ E_G :=
          Finset.filter_subset_filter _ (G.retainedGraph_edges_subset hM _ lam)
        rw [← Finset.card_sdiff_of_subset hsub_E]
        have himg_sub : J_high.image (fun i => (i, j)) ⊆ E_G \ E_cand := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
          obtain ⟨heG, he_not⟩ := hall_del i hi
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨heG, hj_RT⟩, fun h => he_not h.1⟩
        have hinj : Function.Injective (fun i : Buyer => (i, j)) := fun _ _ h => (Prod.mk.inj h).1
        calc
          s₀ ≤ J_high.card := hJ_high_ge
          _ = (J_high.image (fun i => (i, j))).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (E_G \ E_cand).card := Finset.card_le_card himg_sub
      exact not_le_of_gt (hcand_fail h hh_RT j hj_RT hj_ne_h.symm).2.2.1 hdrop_ge
  · -- Case 2 (lines 727–767): Every heavy title of `R_T` has reader range `≥ R₀` in `G`
    push Not at hsmall_range
    obtain ⟨r, hr_RB, hr_heavy⟩ := hret.2
    let N_r_heavy := (G.neighbors r).filter (fun l => d ≤ G.titleDeg l)
    have hNr_sub_RT : N_r_heavy ⊆ R_T :=
      G.heavyNeighbors_subset_of_isHeavyComponent hret.1 hr_RB
    have hNr_card : 100 * d < N_r_heavy.card := by
      have h1 : 100 * (d : ℝ) < (N_r_heavy.card : ℝ) := lt_of_le_of_lt hret_cut hr_heavy
      exact_mod_cast h1
    let T_untouched := N_r_heavy.filter (fun l => G₀.readers l = G.readers l)
    have hT_untouched_card : 99 * d ≤ T_untouched.card := by
      let T_touched := N_r_heavy.filter (fun l => ¬ (G₀.readers l = G.readers l))
      have hpart : T_untouched.card + T_touched.card = N_r_heavy.card :=
        Finset.card_filter_add_card_filter_not _
      let E_G := G.edges.filter (fun e => e.2 ∈ R_T)
      let E_G₀ := G₀.edges.filter (fun e => e.2 ∈ R_T)
      have hsub_E : E_G₀ ⊆ E_G :=
        Finset.filter_subset_filter _ (G.retainedGraph_edges_subset hM _ eta)
      have hlost_lt : (E_G \ E_G₀).card < s₀ := by
        rw [Finset.card_sdiff_of_subset hsub_E]
        exact hG₀_drop
      have htouched_le_lost : T_touched.card ≤ (E_G \ E_G₀).card := by
        have hsub_img : T_touched ⊆ (E_G \ E_G₀).image Prod.snd := by
          intro l hl
          rw [Finset.mem_filter] at hl
          rcases hl with ⟨hl_Nr, hl_ne⟩
          have hr_sub : G₀.readers l ⊆ G.readers l := by
            intro i hi
            exact G.mem_readers.mpr
              ((G.retainedGraph_edges_subset hM _ eta) (G₀.mem_readers.mp hi))
          have hpsub : G₀.readers l ⊂ G.readers l := ssubset_of_subset_of_ne hr_sub hl_ne
          obtain ⟨i, hiG, hiG₀⟩ := Finset.exists_of_ssubset hpsub
          refine Finset.mem_image.mpr ⟨(i, l), ?_, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨G.mem_readers.mp hiG, hNr_sub_RT hl_Nr⟩,
            fun h => hiG₀ (G₀.mem_readers.mpr h.1)⟩
        exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      have hs₀_le_d : s₀ ≤ d := Nat.div_le_self d 1000
      omega
    have hT_sub_G₀ : T_untouched ⊆ G₀.neighbors r := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rcases hl with ⟨hl_Nr, hl_eq⟩
      rw [Finset.mem_filter, mem_neighbors] at hl_Nr
      have hr_in_G : r ∈ G.readers l := G.mem_readers.mpr hl_Nr.1
      rw [← hl_eq] at hr_in_G
      exact G₀.mem_neighbors.mpr (G₀.mem_readers.mp hr_in_G)
    obtain ⟨S, hS_sub, hS_card_ge, hS_conn⟩ :=
      G₀.lemma_3_3_2 hG₀_elem hkB hkT r T_untouched hT_sub_G₀ rfl
    have hS_sub_RT : S ⊆ R_T := fun l hl =>
      hNr_sub_RT ((Finset.mem_filter.mp (hS_sub hl)).1)
    have hS_G_conn : ∀ Y ⊆ S, (G.deleteTitlesGraph Y).Connected := by
      intro Y hYS
      have hconn₀ := hS_conn Y hYS
      have hmono : G₀.deleteTitlesGraph Y ≤ G.deleteTitlesGraph Y := by
        rintro ⟨x, _⟩ ⟨y, _⟩ hxy
        cases x <;> cases y
        · exact False.elim hxy
        · exact (G.retainedGraph_edges_subset hM _ eta) hxy
        · exact (G.retainedGraph_edges_subset hM _ eta) hxy
        · exact False.elim hxy
      have _ : Nonempty { v : Buyer ⊕ Title // v ∉ Sum.inr '' (Y : Set Title) } :=
        ⟨⟨Sum.inl r, by simp⟩⟩
      exact ⟨fun u v => (hconn₀.preconnected u v).mono hmono⟩
    have hp_le_K : T_untouched.card ≤ K :=
      le_trans (Finset.card_le_univ _) (hkT ▸ hk_le)
    have hS_real_lb : 1960 * ((d : ℝ) ^ 2 / (K : ℝ)) ≤ (S.card : ℝ) := by
      have hp_ge : 99 * (d : ℝ) ≤ (T_untouched.card : ℝ) := by exact_mod_cast hT_untouched_card
      have hp_ub : (T_untouched.card : ℝ) + 4 * (k : ℝ) ≤ 5 * (K : ℝ) := by
        have h1 : (T_untouched.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp_le_K
        have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
        linarith
      have hdenom_pos : (0 : ℝ) < (T_untouched.card : ℝ) + 4 * (k : ℝ) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
          linarith
        linarith
      calc
        1960 * ((d : ℝ) ^ 2 / (K : ℝ))
            ≤ ((99 * (d : ℝ)) ^ 2) / (5 * (K : ℝ)) := by
              have h1960 : (1960 : ℝ) ≤ 99 ^ 2 / 5 := by norm_num
              have hnn : 0 ≤ (d : ℝ) ^ 2 / (K : ℝ) := by positivity
              calc
                1960 * ((d : ℝ) ^ 2 / (K : ℝ)) ≤ (99 ^ 2 / 5) * ((d : ℝ) ^ 2 / (K : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1960 hnn
                _ = ((99 * (d : ℝ)) ^ 2) / (5 * (K : ℝ)) := by ring
        _ ≤ ((T_untouched.card : ℝ) ^ 2) / (5 * (K : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hp_ge 2
        _ ≤ ((T_untouched.card : ℝ) ^ 2) / ((T_untouched.card : ℝ) + 4 * (k : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hp_ub
        _ ≤ (S.card : ℝ) := hS_card_ge
    have hd2_ge_K : 10000 * (K : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        linarith
      have h1 := (div_le_div_iff₀ hd_pos (by norm_num)).mp hKd_ratio
      linarith
    have hS_ge2 : 2 ≤ S.card := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        linarith
      have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact_mod_cast h2
    have hreaders_ne : ∀ l ∈ R_T, (G.readers l).Nonempty := by
      intro l hl
      apply Finset.card_pos.mp
      have hd_l : d ≤ (G.readers l).card := mem_heavyTitles.mp (hret.1.2.1 hl)
      omega
    let med : Title → ℝ := fun l =>
      if hl : l ∈ R_T then Classical.choose (exists_reader_median (G.readers l) (hreaders_ne l hl) z)
      else 0
    have hmed_spec : ∀ l ∈ R_T,
        (G.readers l).card ≤ 2 * ((G.readers l).filter (fun i => z i ≤ med l)).card ∧
        (G.readers l).card ≤ 2 * ((G.readers l).filter (fun i => med l ≤ z i)).card := by
      intro l hl
      simp only [med, hl, ↓reduceDIte]
      exact Classical.choose_spec (exists_reader_median (G.readers l) (hreaders_ne l hl) z)
    let beta : ℝ := 16 * ((k : ℝ) + 1) * lam
    have hM₀_ne : G₀.perfectMatchings.Nonempty :=
      G.retainedGraph_perfectMatchings_nonempty hM (matchingScore a) heta_pos
    have h4kbeta_lt : 4 * (k : ℝ) * beta < R₀ := by
      have hlam_def : lam = R₀ / ((10000000 : ℝ) * ((K : ℝ) + 1) ^ 3) := by
        dsimp [lam]; norm_num
      have h64_lt : 64 * (k : ℝ) * ((k : ℝ) + 1) < (10000000 : ℝ) * ((K : ℝ) + 1) ^ 3 := by
        have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
        have hk_prod : (k : ℝ) * ((k : ℝ) + 1) ≤ ((K : ℝ) + 1) ^ 2 := by
          have h1 : (k : ℝ) ≤ (K : ℝ) + 1 := by linarith
          have h2 : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by linarith
          calc
            (k : ℝ) * ((k : ℝ) + 1) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = ((K : ℝ) + 1) ^ 2 := (sq _).symm
        have hsq_le_cube : ((K : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 1) ^ 3 := by
          calc
            ((K : ℝ) + 1) ^ 2 = ((K : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
            _ ≤ ((K : ℝ) + 1) ^ 2 * ((K : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            _ = ((K : ℝ) + 1) ^ 3 := by ring
        have hpos_cube : (0 : ℝ) < ((K : ℝ) + 1) ^ 3 := by positivity
        linarith
      have hrew : 4 * (k : ℝ) * beta =
          R₀ * ((64 * (k : ℝ) * ((k : ℝ) + 1)) / ((10000000 : ℝ) * ((K : ℝ) + 1) ^ 3)) := by
        dsimp [beta]
        rw [hlam_def]
        ring
      rw [hrew]
      have hdiv_lt : (64 * (k : ℝ) * ((k : ℝ) + 1)) / ((10000000 : ℝ) * ((K : ℝ) + 1) ^ 3) < 1 :=
        (div_lt_one (by positivity)).mpr h64_lt
      calc
        R₀ * ((64 * (k : ℝ) * ((k : ℝ) + 1)) / ((10000000 : ℝ) * ((K : ℝ) + 1) ^ 3))
            < R₀ * 1 := mul_lt_mul_of_pos_left hdiv_lt hR₀_pos
        _ = R₀ := mul_one R₀
    have horient_exists : ∀ j ∈ S, ∀ h ∈ S, j ≠ h →
        (∃ P ∈ G₀.perfectMatchings, (z (P.symm j) - med j) - (z (P.symm h) - med h) > beta) ∨
        (∃ P ∈ G₀.perfectMatchings, (z (P.symm h) - med h) - (z (P.symm j) - med j) > beta) := by
      intro j hjS h hhS hjh
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hle1, hle2⟩
      let A_two : Buyer → Title → ℝ := fun i l =>
        if l = j then z i - med j else if l = h then -(z i - med h) else 0
      let A_zero : Buyer → Title → ℝ := fun _ _ => 0
      have hA_two_score : ∀ P ∈ G₀.perfectMatchings,
          matchingScore A_two P = (z (P.symm j) - med j) - (z (P.symm h) - med h) := by
        intro P _
        unfold matchingScore
        have hbij := (Equiv.sum_comp P.symm (fun i => A_two i (P i))).symm
        simp only [Equiv.apply_symm_apply] at hbij
        rw [hbij]
        have hsplit_sum : (∑ l : Title, A_two (P.symm l) l) =
            A_two (P.symm j) j + A_two (P.symm h) h := by
          rw [← Finset.sum_subset (s₁ := {j, h}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hjh]
          · intro l _ hl
            have hlj : l ≠ j := fun hEq => hl (by simp [hEq])
            have hlh : l ≠ h := fun hEq => hl (by simp [hEq])
            simp [A_two, hlj, hlh]
        rw [hsplit_sum]
        simp only [A_two, ↓reduceIte, hjh.symm]
        ring
      have hloss_two : ∀ e ∈ G₀.edges, ∃ P ∈ G₀.matchingsThrough e.1 e.2,
          G₀.maxPhysScore hM₀_ne (matchingScore A_two) - matchingScore A_two P ≤ 2 * beta := by
        intro e he
        obtain ⟨P, hPm, hPe⟩ := hG₀_elem.2 e he
        refine ⟨P, mem_matchingsThrough.mpr ⟨hPm, hPe⟩, ?_⟩
        have hmax_two : G₀.maxMatchingScore hM₀_ne A_two ≤ beta := by
          unfold maxMatchingScore
          rw [Finset.sup'_le_iff]
          intro Q hQm
          rw [hA_two_score Q hQm]
          exact hle1 Q hQm
        rw [maxPhysScore_matchingScore, hA_two_score P hPm]
        have hlow := hle2 P hPm
        linarith
      have hloss_zero : ∀ e ∈ G₀.edges, ∃ P ∈ G₀.matchingsThrough e.1 e.2,
          G₀.maxPhysScore hM₀_ne (matchingScore A_zero) - matchingScore A_zero P ≤ 2 * beta := by
        intro e he
        obtain ⟨P, hPm, hPe⟩ := hG₀_elem.2 e he
        refine ⟨P, mem_matchingsThrough.mpr ⟨hPm, hPe⟩, ?_⟩
        have hzero_all : ∀ Q : Buyer ≃ Title, matchingScore A_zero Q = 0 := fun _ => by
          simp [matchingScore, A_zero]
        have hmax0 : G₀.maxPhysScore hM₀_ne (matchingScore A_zero) = 0 := by
          obtain ⟨Q, _, hQeq⟩ := G₀.exists_max_phys_matching hM₀_ne (matchingScore A_zero)
          rw [← hQeq, hzero_all Q]
        rw [hmax0, hzero_all P, sub_zero]
        dsimp [beta]
        positivity
      obtain ⟨B₀, hB₀⟩ := G₀.exists_pathCertificate hM₀_ne
      obtain ⟨i₁, hi₁G, i₂, hi₂G, hR₀_le⟩ := hsmall_range j (hS_sub_RT hjS)
      have hj_untouched : G₀.readers j = G.readers j :=
        (Finset.mem_filter.mp (hS_sub hjS)).2
      rw [← hj_untouched] at hi₁G hi₂G
      have hbound := G₀.lemma_3_3_3 G₀ G₀ hkB hM₀_ne
        (Finset.Subset.refl _) (Finset.Subset.refl _)
        (matchingScore A_two) (matchingScore A_zero) A_two A_zero 0 0 0 (2 * beta)
        (fun _ _ => by simp) (fun _ _ => by simp)
        j h (fun _ => 0) (fun l => if l = j then -med j else 0) z
        (fun i' l hlj hlh => by simp [A_two, A_zero, hlj, hlh])
        (fun i' => by simp [A_two, A_zero]; ring)
        (hS_conn {j, h} (Finset.insert_subset hjS (Finset.singleton_subset_iff.mpr hhS)))
        hB₀ hB₀.1.1 hB₀.1.1 hloss_two hloss_zero
        (G₀.mem_readers.mp hi₁G) (G₀.mem_readers.mp hi₁G)
        (G₀.mem_readers.mp hi₂G) (G₀.mem_readers.mp hi₂G)
      have hle_abs : z i₁ - z i₂ ≤ |z i₁ - z i₂| := le_abs_self _
      have hbound' : |z i₁ - z i₂| ≤ 4 * (k : ℝ) * beta := by
        calc
          |z i₁ - z i₂| ≤ 2 * (k : ℝ) * (2 * beta + 2 * 0) := hbound
          _ = 4 * (k : ℝ) * beta := by ring
      linarith
    -- Build the `|S|(|S|-1)/2` oriented candidate placements `Cands`:
    let ord : Title ≃ Fin k := (Fintype.equivFin Title).trans (Equiv.cast (congrArg Fin hkT))
    let halfPairs := (S ×ˢ S).filter (fun q => (ord q.1).1 < (ord q.2).1)
    have hhalf_card : 2 * halfPairs.card = S.card * (S.card - 1) := by
      have hoff : S.offDiag = halfPairs ∪ halfPairs.image Prod.swap := by
        ext ⟨a₁, b₁⟩
        simp only [Finset.mem_offDiag, Finset.mem_union, halfPairs, Finset.mem_filter,
          Finset.mem_product, Finset.mem_image, Prod.exists]
        constructor
        · rintro ⟨haS, hbS, hne⟩
          have hne_ord : (ord a₁).1 ≠ (ord b₁).1 := fun h =>
            hne (ord.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne_ord with hlt | hgt
          · exact Or.inl ⟨⟨haS, hbS⟩, hlt⟩
          · exact Or.inr ⟨b₁, a₁, ⟨⟨hbS, haS⟩, hgt⟩, rfl⟩
        · rintro (⟨⟨haS, hbS⟩, hlt⟩ | ⟨x, y, ⟨⟨hxS, hyS⟩, hlt⟩, hEq⟩)
          · exact ⟨haS, hbS, fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩
          · dsimp only [Prod.swap] at hEq
            injection hEq with h1 h2
            subst h1; subst h2
            exact ⟨hyS, hxS, fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩
      have hdisj_half : Disjoint halfPairs (halfPairs.image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro ⟨a₁, b₁⟩ h1 h2
        rw [Finset.mem_filter] at h1
        rcases Finset.mem_image.mp h2 with ⟨⟨x, y⟩, hxy, hEq⟩
        rw [Finset.mem_filter] at hxy
        dsimp only [Prod.swap] at h1 hxy hEq
        injection hEq with hx hy
        subst hx; subst hy
        omega
      have hswap_inj : Function.Injective (Prod.swap : Title × Title → Title × Title) :=
        Prod.swap_injective
      have hoff_card : S.offDiag.card = S.card * (S.card - 1) := by
        rw [Finset.offDiag_card]
        exact (Nat.mul_sub_one S.card S.card).symm
      rw [← hoff_card, hoff, Finset.card_union_of_disjoint hdisj_half,
        Finset.card_image_of_injective _ hswap_inj]
      omega
    let orientPair : Title × Title → Title × Title := fun q =>
      if ∃ P ∈ G₀.perfectMatchings, (z (P.symm q.1) - med q.1) - (z (P.symm q.2) - med q.2) > beta
      then q else (q.2, q.1)
    have horient_inj : Set.InjOn orientPair ↑halfPairs := by
      intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp only [orientPair] at h1 h2 hEq
      split_ifs at hEq
      · exact hEq
      · injection hEq with ha hb; subst ha; subst hb; omega
      · injection hEq with ha hb; subst ha; subst hb; omega
      · injection hEq with ha hb; exact Prod.ext hb ha
    let Cands := halfPairs.image orientPair
    have hCands_card : 2 * Cands.card = S.card * (S.card - 1) := by
      rw [Finset.card_image_of_injOn horient_inj, hhalf_card]
    have hCands_ne : Cands.Nonempty := by
      apply Finset.card_pos.mp
      have : 2 ≤ S.card * (S.card - 1) := by
        have h1 : 1 ≤ S.card - 1 := by omega
        exact le_trans (show 2 ≤ 2 * 1 by omega) (Nat.mul_le_mul hS_ge2 h1)
      omega
    have hCands_spec : ∀ q ∈ Cands,
        q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2 ∧
        ∃ P ∈ G₀.perfectMatchings,
          (z (P.symm q.1) - med q.1) - (z (P.symm q.2) - med q.2) > beta := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨a₁, b₁⟩, hab, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product] at hab
      rcases hab with ⟨⟨haS, hbS⟩, hlt⟩
      dsimp only at hlt
      have hne : a₁ ≠ b₁ := fun h => by subst h; omega
      dsimp [orientPair]
      split_ifs with hcond
      · exact ⟨haS, hbS, hne, hcond⟩
      · obtain h1 | h2 := horient_exists a₁ haS b₁ hbS hne
        · exact False.elim (hcond h1)
        · exact ⟨hbS, haS, hne.symm, h2⟩
    -- Prove that EVERY path certificate `B` of `G` survives in at most `2 |S|` placements in `Cands`:
    let D_cyc : ℝ := 2 * (k : ℝ) * (lam + 2 * rho)
    have hbeta_gt_cyc : 2 * D_cyc + (k : ℝ) * eta + (k : ℝ) * (lam + 2 * rho) < beta := by
      have hketa_le : (k : ℝ) * eta ≤ (k : ℝ) * lam := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos : (1 : ℝ) ≤ 100 * ((K : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (K : ℝ) := by positivity
          linarith
        exact le_trans heta_lam (div_le_self hlam_pos.le hpos)
      have h2rho_le : 2 * rho ≤ lam := by linarith
      have hlhs_le : 2 * D_cyc + (k : ℝ) * eta + (k : ℝ) * (lam + 2 * rho) ≤
          11 * (k : ℝ) * lam := by
        have h1 : 2 * D_cyc + (k : ℝ) * (lam + 2 * rho) = 5 * (k : ℝ) * (lam + 2 * rho) := by
          dsimp [D_cyc]; ring
        have h2 : 5 * (k : ℝ) * (lam + 2 * rho) ≤ 5 * (k : ℝ) * (2 * lam) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h11_lt : 11 * (k : ℝ) * lam < beta := by
        dsimp [beta]
        have h11_16 : 11 * (k : ℝ) < 16 * ((k : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (k : ℝ) := by positivity
          linarith
        exact mul_lt_mul_of_pos_right h11_16 hlam_pos
      linarith
    have hcert_surv_le : ∀ B ∈ pathCertificates G,
        (Cands.filter (fun q => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card ≤
          2 * S.card := by
      intro B hB_mem
      have hB : G.IsPathCertificate B := (Finset.mem_filter.mp hB_mem).2
      obtain ⟨M, hM_in_B⟩ := hB.1.2.2
      have hM_in_G : M ∈ G.perfectMatchings := by
        rw [mem_perfectMatchings] at hM_in_B ⊢
        exact fun i => hB.1.1 (hM_in_B i)
      let E_B := Cands.filter (fun q => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)
      let A_ex : Title → Title → Buyer → Title → ℝ := fun j h i l =>
        a i l + (if l = j then z i else 0) - (if l = h then z i else 0)
      have hA_ex_score : ∀ (j h : Title) (Q : Buyer ≃ Title),
          matchingScore (A_ex j h) Q = matchingScore a Q + z (Q.symm j) - z (Q.symm h) := by
        intro j h Q
        unfold matchingScore
        simp only [A_ex, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hj_sum : (∑ i : Buyer, if Q i = j then z i else 0) = z (Q.symm j) := by
          rw [Finset.sum_eq_single (Q.symm j)]
          · simp
          · intro i _ hne
            have hQi : Q i ≠ j := fun hEq => hne (by rw [← hEq, Q.symm_apply_apply])
            simp [hQi]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        have hh_sum : (∑ i : Buyer, if Q i = h then z i else 0) = z (Q.symm h) := by
          rw [Finset.sum_eq_single (Q.symm h)]
          · simp
          · intro i _ hne
            have hQi : Q i ≠ h := fun hEq => hne (by rw [← hEq, Q.symm_apply_apply])
            simp [hQi]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        rw [hj_sum, hh_sum]
      have hM_gap : ∀ q ∈ E_B,
          2 * D_cyc < (z (M.symm q.1) - med q.1) - (z (M.symm q.2) - med q.2) := by
        intro ⟨j, h⟩ hq
        rw [Finset.mem_filter] at hq
        rcases hq with ⟨hq_cand, hB_sub⟩
        obtain ⟨hjS, hhS, hjh, P, hP_G₀, hP_beta⟩ := hCands_spec (j, h) hq_cand
        have hP_G : P ∈ G.perfectMatchings := by
          rw [mem_perfectMatchings] at hP_G₀ ⊢
          exact fun i => (G.retainedGraph_edges_subset hM _ eta) (hP_G₀ i)
        obtain ⟨M_opt, hM_opt_mem, hM_opt_eq⟩ := G.exists_max_matching hM (A_ex j h)
        obtain ⟨p_ex, hp_ex⟩ :=
          G.exists_supportingSubsidy_of_maxMatchingScore hM (A_ex j h) hM_opt_mem hM_opt_eq
        have herr_ex : ∀ Q ∈ G.perfectMatchings,
            |phys j h Q - (matchingScore (A_ex j h) Q + c j h)| ≤ rho := by
          intro Q hQm
          rw [hA_ex_score j h Q]
          exact herr j (hS_sub_RT hjS) h (hS_sub_RT hhS) hjh Q hQm
        have hslack_M : ∀ i : Buyer,
            supportSlack (A_ex j h) M_opt p_ex i (M i) ≤ lam + 2 * rho := by
          intro i
          have he_ret : (i, M i) ∈ (G.retainedGraph hM (phys j h) lam).edges :=
            hB_sub ((mem_perfectMatchings.mp hM_in_B) i)
          rw [mem_retainedGraph_edges] at he_ret
          rcases he_ret with ⟨_, hnot_loss⟩
          unfold HasPhysForcingLossAtLeast at hnot_loss
          push Not at hnot_loss
          obtain ⟨M', hM'th, hlt⟩ := hnot_loss
          have hM'm : M' ∈ G.perfectMatchings := (mem_matchingsThrough.mp hM'th).1
          have h1 := G.supportSlack_le_of_matchingThrough hM (A_ex j h) hM_opt_eq hp_ex hM'th
          have he1 := (abs_le.mp (herr_ex M_opt hM_opt_mem)).1
          have he2 := (abs_le.mp (herr_ex M' hM'm)).2
          have hphys_le := G.phys_le_maxPhysScore hM (phys j h) hM_opt_mem
          rw [← hM_opt_eq] at h1
          linarith
        have hM_loss_ex :
            G.maxMatchingScore hM (A_ex j h) - matchingScore (A_ex j h) M ≤
              (k : ℝ) * (lam + 2 * rho) := by
          rw [← hM_opt_eq, ← sum_supportSlack_matching (A_ex j h) M_opt M p_ex]
          calc
            (∑ i : Buyer, supportSlack (A_ex j h) M_opt p_ex i (M i))
                ≤ ∑ _i : Buyer, (lam + 2 * rho) := Finset.sum_le_sum fun i _ => hslack_M i
            _ = (k : ℝ) * (lam + 2 * rho) := by
                  rw [Finset.sum_const, Finset.card_univ, hkB, nsmul_eq_mul]
        have hP_le_opt := G.matchingScore_le_maxMatchingScore hM (A_ex j h) hP_G
        have hP_M_ex : matchingScore (A_ex j h) P - matchingScore (A_ex j h) M ≤
            (k : ℝ) * (lam + 2 * rho) := by linarith
        rw [hA_ex_score j h P, hA_ex_score j h M] at hP_M_ex
        have hP_base := hG₀_base_loss P hP_G₀
        have hM_base := G.matchingScore_le_maxMatchingScore hM a hM_in_G
        linarith
      have hret_loss : ∀ (x y : Title) (e : Buyer × Title),
          e ∈ (G.retainedGraph hM (phys x y) lam).edges →
          ∃ Q ∈ G.matchingsThrough e.1 e.2, G.maxPhysScore hM (phys x y) - phys x y Q ≤ lam := by
        intro x y e he
        rw [mem_retainedGraph_edges] at he
        rcases he with ⟨_, hnot⟩
        unfold HasPhysForcingLossAtLeast at hnot
        push Not at hnot
        obtain ⟨Q, hQth, hlt⟩ := hnot
        exact ⟨Q, hQth, by linarith⟩
      have hmed_interval : ∀ (l : Title), l ∈ R_T →
          ∀ (U : Finset Buyer), U ⊆ G.readers l →
          (G.readers l \ U).card < 2 * s₀ →
          M.symm l ∈ U →
          (∀ u₁ ∈ U, ∀ u₂ ∈ U, |z u₁ - z u₂| ≤ D_cyc) →
          |z (M.symm l) - med l| ≤ D_cyc := by
        intro l hl U _ hmiss hMl hpair
        have ⟨hmed_lo, hmed_hi⟩ := hmed_spec l hl
        have h4s₀_lt : 4 * s₀ < (G.readers l).card := by
          have hd_l : d ≤ (G.readers l).card := mem_heavyTitles.mp (hret.1.2.1 hl)
          dsimp [s₀]
          omega
        have hex_lo : ∃ u₁ ∈ U, z u₁ ≤ med l := by
          by_contra hnone
          push Not at hnone
          have hsub_miss : (G.readers l).filter (fun i => z i ≤ med l) ⊆ G.readers l \ U := by
            intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨hi.1, fun hiU => not_lt_of_ge hi.2 (hnone i hiU)⟩
          have hc_le := Finset.card_le_card hsub_miss
          omega
        have hex_hi : ∃ u₂ ∈ U, med l ≤ z u₂ := by
          by_contra hnone
          push Not at hnone
          have hsub_miss : (G.readers l).filter (fun i => med l ≤ z i) ⊆ G.readers l \ U := by
            intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨hi.1, fun hiU => not_lt_of_ge hi.2 (hnone i hiU)⟩
          have hc_le := Finset.card_le_card hsub_miss
          omega
        obtain ⟨u₁, hu₁U, hu₁_le⟩ := hex_lo
        obtain ⟨u₂, hu₂U, hu₂_ge⟩ := hex_hi
        have hb1 := (abs_le.mp (hpair (M.symm l) hMl u₁ hu₁U)).2
        have hb2 := (abs_le.mp (hpair u₂ hu₂U (M.symm l) hMl)).2
        rw [abs_le]
        constructor <;> linarith
      have hmiss_two : ∀ (l : Title), l ∈ R_T →
          ∀ (q₁ q₂ : Title × Title), q₁ ∈ Cands → q₂ ∈ Cands →
          (G.readers l \ ((G.retainedGraph hM (phys q₁.1 q₁.2) lam).readers l ∩
            (G.retainedGraph hM (phys q₂.1 q₂.2) lam).readers l)).card < 2 * s₀ := by
        intro l hl q₁ q₂ hq₁ hq₂
        obtain ⟨hq₁1, hq₁2, hq₁ne, _⟩ := hCands_spec q₁ hq₁
        obtain ⟨hq₂1, hq₂2, hq₂ne, _⟩ := hCands_spec q₂ hq₂
        let G₁ := G.retainedGraph hM (phys q₁.1 q₁.2) lam
        let G₂ := G.retainedGraph hM (phys q₂.1 q₂.2) lam
        have hloss_rt : ∀ (G' : BipOpenGraph Buyer Title),
            G'.edges ⊆ G.edges →
            (G.edges.filter (fun e => e.2 ∈ R_T)).card -
              (G'.edges.filter (fun e => e.2 ∈ R_T)).card < s₀ →
            (G.readers l \ G'.readers l).card < s₀ := by
          intro G' hsub' hlt'
          let E_G := G.edges.filter (fun e => e.2 ∈ R_T)
          let E_G' := G'.edges.filter (fun e => e.2 ∈ R_T)
          rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub')] at hlt'
          have himg : (G.readers l \ G'.readers l).image (fun i => (i, l)) ⊆ E_G \ E_G' := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
            rw [Finset.mem_sdiff, mem_readers, mem_readers] at hi
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨hi.1, hl⟩, fun h => hi.2 h.1⟩
          have hinj : Function.Injective (fun i : Buyer => (i, l)) := fun _ _ h => (Prod.mk.inj h).1
          have hle_c : (G.readers l \ G'.readers l).card ≤ (E_G \ E_G').card := by
            rw [← Finset.card_image_of_injective _ hinj]
            exact Finset.card_le_card himg
          exact lt_of_le_of_lt hle_c hlt'
        have hl1 := hloss_rt G₁ (G.retainedGraph_edges_subset hM _ lam)
          (hcand_fail q₁.1 (hS_sub_RT hq₁1) q₁.2 (hS_sub_RT hq₁2) hq₁ne).2.2.1
        have hl2 := hloss_rt G₂ (G.retainedGraph_edges_subset hM _ lam)
          (hcand_fail q₂.1 (hS_sub_RT hq₂1) q₂.2 (hS_sub_RT hq₂2) hq₂ne).2.2.1
        have hsub_u : G.readers l \ (G₁.readers l ∩ G₂.readers l) ⊆
            (G.readers l \ G₁.readers l) ∪ (G.readers l \ G₂.readers l) := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hi ⊢
          by_cases h1 : i ∈ G₁.readers l
          · exact Or.inr ⟨hi.1, fun h2 => hi.2 ⟨h1, h2⟩⟩
          · exact Or.inl ⟨hi.1, h1⟩
        have hle_u := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
        dsimp only [G₁, G₂] at hl1 hl2 hle_u ⊢
        omega
      have hshared_right : ∀ j j' h : Title,
          (j, h) ∈ E_B → (j', h) ∈ E_B → j ≠ j' → |z (M.symm j) - med j| ≤ D_cyc := by
        intro j j' h hjh hj'h hjj'
        rw [Finset.mem_filter] at hjh hj'h
        obtain ⟨hjS, hhS, hjne_h, _⟩ := hCands_spec (j, h) hjh.1
        obtain ⟨hj'S, _, hj'ne_h, _⟩ := hCands_spec (j', h) hj'h.1
        let G₁ := G.retainedGraph hM (phys j h) lam
        let G₂ := G.retainedGraph hM (phys j' h) lam
        let U := G₁.readers j ∩ G₂.readers j
        have hU_sub : U ⊆ G.readers j := by
          intro i hi
          rw [Finset.mem_inter] at hi
          exact G.mem_readers.mpr
            ((G.retainedGraph_edges_subset hM _ lam) (G₁.mem_readers.mp hi.1))
        have hMj_in_B : (M.symm j, j) ∈ B := by
          simpa using (mem_perfectMatchings.mp hM_in_B) (M.symm j)
        have hMj_U : M.symm j ∈ U :=
          Finset.mem_inter.mpr ⟨G₁.mem_readers.mpr (hjh.2 hMj_in_B),
            G₂.mem_readers.mpr (hj'h.2 hMj_in_B)⟩
        refine hmed_interval j (hS_sub_RT hjS) U hU_sub
          (hmiss_two j (hS_sub_RT hjS) (j, h) (j', h) hjh.1 hj'h.1) hMj_U ?_
        intro u₁ hu₁ u₂ hu₂
        rw [Finset.mem_inter] at hu₁ hu₂
        exact G.lemma_3_3_3 G₁ G₂ hkB hM
          (G.retainedGraph_edges_subset hM _ lam) (G.retainedGraph_edges_subset hM _ lam)
          (phys j h) (phys j' h) (A_ex j h) (A_ex j' h) (c j h) (c j' h) rho lam
          (fun Q hQm => by
            rw [hA_ex_score j h Q]
            exact herr j (hS_sub_RT hjS) h (hS_sub_RT hhS) hjne_h Q hQm)
          (fun Q hQm => by
            rw [hA_ex_score j' h Q]
            exact herr j' (hS_sub_RT hj'S) h (hS_sub_RT hhS) hj'ne_h Q hQm)
          j j' (fun _ => 0) (fun _ => 0) z
          (fun i' l hlj hlj' => by simp [A_ex, hlj, hlj'])
          (fun i' => by simp [A_ex, hjj', hjne_h])
          (hS_G_conn {j, j'} (Finset.insert_subset hjS (Finset.singleton_subset_iff.mpr hj'S)))
          hB hjh.2 hj'h.2 (hret_loss j h) (hret_loss j' h)
          (G₁.mem_readers.mp hu₁.1) (G₂.mem_readers.mp hu₁.2)
          (G₁.mem_readers.mp hu₂.1) (G₂.mem_readers.mp hu₂.2)
      have hshared_left : ∀ j h h' : Title,
          (j, h) ∈ E_B → (j, h') ∈ E_B → h ≠ h' → |z (M.symm h) - med h| ≤ D_cyc := by
        intro j h h' hjh hjh' hhh'
        rw [Finset.mem_filter] at hjh hjh'
        obtain ⟨hjS, hhS, hjne_h, _⟩ := hCands_spec (j, h) hjh.1
        obtain ⟨_, hh'S, hjne_h', _⟩ := hCands_spec (j, h') hjh'.1
        let G₁ := G.retainedGraph hM (phys j h) lam
        let G₂ := G.retainedGraph hM (phys j h') lam
        let U := G₁.readers h ∩ G₂.readers h
        have hU_sub : U ⊆ G.readers h := by
          intro i hi
          rw [Finset.mem_inter] at hi
          exact G.mem_readers.mpr
            ((G.retainedGraph_edges_subset hM _ lam) (G₁.mem_readers.mp hi.1))
        have hMh_in_B : (M.symm h, h) ∈ B := by
          simpa using (mem_perfectMatchings.mp hM_in_B) (M.symm h)
        have hMh_U : M.symm h ∈ U :=
          Finset.mem_inter.mpr ⟨G₁.mem_readers.mpr (hjh.2 hMh_in_B),
            G₂.mem_readers.mpr (hjh'.2 hMh_in_B)⟩
        refine hmed_interval h (hS_sub_RT hhS) U hU_sub
          (hmiss_two h (hS_sub_RT hhS) (j, h) (j, h') hjh.1 hjh'.1) hMh_U ?_
        intro u₁ hu₁ u₂ hu₂
        rw [Finset.mem_inter] at hu₁ hu₂
        have hneg := G.lemma_3_3_3 G₁ G₂ hkB hM
          (G.retainedGraph_edges_subset hM _ lam) (G.retainedGraph_edges_subset hM _ lam)
          (phys j h) (phys j h') (A_ex j h) (A_ex j h') (c j h) (c j h') rho lam
          (fun Q hQm => by
            rw [hA_ex_score j h Q]
            exact herr j (hS_sub_RT hjS) h (hS_sub_RT hhS) hjne_h Q hQm)
          (fun Q hQm => by
            rw [hA_ex_score j h' Q]
            exact herr j (hS_sub_RT hjS) h' (hS_sub_RT hh'S) hjne_h' Q hQm)
          h h' (fun _ => 0) (fun _ => 0) (fun i' => -z i')
          (fun i' l hlh hlh' => by simp [A_ex, hlh, hlh'])
          (fun i' => by simp [A_ex, hhh', hjne_h.symm])
          (hS_G_conn {h, h'} (Finset.insert_subset hhS (Finset.singleton_subset_iff.mpr hh'S)))
          hB hjh.2 hjh'.2 (hret_loss j h) (hret_loss j h')
          (G₁.mem_readers.mp hu₁.1) (G₂.mem_readers.mp hu₁.2)
          (G₁.mem_readers.mp hu₂.1) (G₂.mem_readers.mp hu₂.2)
        have habs_eq : |(-z u₁) - (-z u₂)| = |z u₁ - z u₂| := by
          rw [show (-z u₁) - (-z u₂) = -(z u₁ - z u₂) by ring, abs_neg]
        rwa [habs_eq] at hneg
      let E_left := E_B.filter (fun q => ∀ q' ∈ E_B, q'.1 = q.1 → q' = q)
      let E_right := E_B.filter (fun q => ∀ q' ∈ E_B, q'.2 = q.2 → q' = q)
      have hcov : E_B ⊆ E_left ∪ E_right := by
        intro ⟨j, h⟩ hjh
        rw [Finset.mem_union]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hnl, hnr⟩
        simp only [E_left, E_right, Finset.mem_filter, hjh, true_and, not_forall] at hnl hnr
        rcases hnl with ⟨⟨j₁, h'⟩, hjh', hj_eq, hne_l⟩
        rcases hnr with ⟨⟨j', h₁⟩, hj'h, hh_eq, hne_r⟩
        dsimp only at hj_eq hh_eq
        subst j₁; subst h₁
        have hhh' : h ≠ h' := fun hEq => hne_l (by rw [hEq])
        have hjj' : j ≠ j' := fun hEq => hne_r (by rw [hEq])
        have hb_j := hshared_right j j' h hjh hj'h hjj'
        have hb_h := hshared_left j h h' hjh hjh' hhh'
        have hstrict := hM_gap (j, h) hjh
        have h1 := le_abs_self (z (M.symm j) - med j)
        have h2 := neg_le_abs (z (M.symm h) - med h)
        linarith
      have hleft_le : E_left.card ≤ S.card := by
        have hmaps_l : Set.MapsTo Prod.fst (E_left : Set (Title × Title)) (S : Set Title) := by
          intro q hq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq
          exact (hCands_spec q hq.1.1).1
        have hinj_l : Set.InjOn Prod.fst (E_left : Set (Title × Title)) := by
          intro q₁ hq₁ q₂ hq₂ hEq
          rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          exact (hq₁.2 q₂ hq₂.1 hEq.symm).symm
        exact Finset.card_le_card_of_injOn Prod.fst hmaps_l hinj_l
      have hright_le : E_right.card ≤ S.card := by
        have hmaps_r : Set.MapsTo Prod.snd (E_right : Set (Title × Title)) (S : Set Title) := by
          intro q hq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq
          exact (hCands_spec q hq.1.1).2.1
        have hinj_r : Set.InjOn Prod.snd (E_right : Set (Title × Title)) := by
          intro q₁ hq₁ q₂ hq₂ hEq
          rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          exact (hq₁.2 q₂ hq₂.1 hEq.symm).symm
        exact Finset.card_le_card_of_injOn Prod.snd hmaps_r hinj_r
      calc
        E_B.card ≤ (E_left ∪ E_right).card := Finset.card_le_card hcov
        _ ≤ E_left.card + E_right.card := Finset.card_union_le _ _
        _ ≤ 2 * S.card := by omega
    have hdouble_count :
        (∑ q ∈ Cands,
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card) ≤
          (pathCertificates G).card * (2 * S.card) := by
      have hswap_sum :
          (∑ q ∈ Cands,
            ((pathCertificates G).filter
              (fun B => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card) =
          ∑ B ∈ pathCertificates G,
            (Cands.filter
              (fun q => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap_sum]
      calc
        (∑ B ∈ pathCertificates G,
            (Cands.filter
              (fun q => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card)
            ≤ ∑ _B ∈ pathCertificates G, (2 * S.card) :=
              Finset.sum_le_sum fun B hB_mem => hcert_surv_le B hB_mem
        _ = (pathCertificates G).card * (2 * S.card) := by
              rw [Finset.sum_const, smul_eq_mul]
    obtain ⟨q₀, hq₀_cand, hq₀_min⟩ :=
      Cands.exists_min_image
        (fun q =>
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card)
        hCands_ne
    have hq₀_mul :
        Cands.card *
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys q₀.1 q₀.2) lam).edges)).card ≤
          (pathCertificates G).card * (2 * S.card) := by
      calc
        Cands.card *
            ((pathCertificates G).filter
              (fun B => B ⊆ (G.retainedGraph hM (phys q₀.1 q₀.2) lam).edges)).card
            = ∑ _q ∈ Cands,
                ((pathCertificates G).filter
                  (fun B => B ⊆ (G.retainedGraph hM (phys q₀.1 q₀.2) lam).edges)).card := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ q ∈ Cands,
              ((pathCertificates G).filter
                (fun B => B ⊆ (G.retainedGraph hM (phys q.1 q.2) lam).edges)).card :=
              Finset.sum_le_sum fun q hq => hq₀_min q hq
        _ ≤ (pathCertificates G).card * (2 * S.card) := hdouble_count
    let f : ℝ := ((2 * S.card : ℕ) : ℝ) / (Cands.card : ℝ)
    have hCands_pos : (0 : ℝ) < (Cands.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hCands_ne
    have hf_nn : 0 ≤ f := by dsimp [f]; positivity
    have hf_surv :
        (((pathCertificates G).filter
          (fun B => B ⊆ (G.retainedGraph hM (phys q₀.1 q₀.2) lam).edges)).card : ℝ) ≤
          f * ((pathCertificates G).card : ℝ) := by
      dsimp [f]
      rw [div_mul_eq_mul_div, le_div_iff₀ hCands_pos]
      have hcast :
          (Cands.card : ℝ) *
            (((pathCertificates G).filter
              (fun B => B ⊆ (G.retainedGraph hM (phys q₀.1 q₀.2) lam).edges)).card : ℝ) ≤
            ((pathCertificates G).card : ℝ) * ((2 * S.card : ℕ) : ℝ) := by
        exact_mod_cast hq₀_mul
      linarith
    have hf_le_Kd2 : f ≤ C_star * (K : ℝ) / ((d : ℝ) ^ 2) := by
      have hf_eq : f = 4 / ((S.card : ℝ) - 1) := by
        dsimp [f]
        have h2C : 2 * (Cands.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have h1 : ((2 * Cands.card : ℕ) : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) :=
            congrArg Nat.cast hCands_card
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
            Nat.cast_sub (by omega), Nat.cast_one] at h1
          exact h1
        have hS1_pos : (0 : ℝ) < (S.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge2
          linarith
        rw [div_eq_div_iff hCands_pos.ne' hS1_pos.ne']
        push_cast
        calc
          2 * (S.card : ℝ) * ((S.card : ℝ) - 1)
              = 2 * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by ring
          _ = 2 * (2 * (Cands.card : ℝ)) := by rw [h2C]
          _ = 4 * (Cands.card : ℝ) := by ring
      have hS1_ge_half : (S.card : ℝ) / 2 ≤ (S.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge2
        linarith
      have hf_le8 : f ≤ 8 / (S.card : ℝ) := by
        rw [hf_eq]
        calc
          4 / ((S.card : ℝ) - 1) ≤ 4 / ((S.card : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hS1_ge_half
          _ = 8 / (S.card : ℝ) := by ring
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
        have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        positivity
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc
        f ≤ 8 / (S.card : ℝ) := hf_le8
        _ ≤ 8 / (1960 * ((d : ℝ) ^ 2 / (K : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hS_real_lb
        _ = (8 / 1960) * ((K : ℝ) / ((d : ℝ) ^ 2)) := by
              clear * - hd2_pos hK_pos
              field_simp
        _ ≤ 1 * ((K : ℝ) / ((d : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ C_star * ((K : ℝ) / ((d : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hC_star (by positivity)
        _ = C_star * (K : ℝ) / ((d : ℝ) ^ 2) := (mul_div_assoc _ _ _).symm
    have hpot_le :=
      certPotential_subgraph_le hK1 (G.retainedGraph_edges_subset hM (phys q₀.1 q₀.2) lam)
        (hkB ▸ hk_le) (hkT ▸ hk_le) hf_nn hf_surv
    rw [four_mul_div_two_mul_cubed hK1] at hpot_le
    have hratio_le : f + 1 / (2 * (K : ℝ) ^ 2) ≤ 1 / Real.sqrt (K : ℝ) := by linarith
    have hpot_G_nn := certPotential_nonneg K G
    have hpot_drop :
        Real.sqrt (K : ℝ) *
          certPotential K (G.retainedGraph hM (phys q₀.1 q₀.2) lam) ≤
          certPotential K G := by
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h1 : certPotential K (G.retainedGraph hM (phys q₀.1 q₀.2) lam) ≤
          (1 / Real.sqrt (K : ℝ)) * certPotential K G :=
        le_trans hpot_le (mul_le_mul_of_nonneg_right hratio_le hpot_G_nn)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrt_pos] at h1
      exact h1
    obtain ⟨hq₀1, hq₀2, hq₀_ne, _⟩ := hCands_spec q₀ hq₀_cand
    exact not_le_of_gt (hcand_fail q₀.1 (hS_sub_RT hq₀1) q₀.2 (hS_sub_RT hq₀2) hq₀_ne).2.2.2 hpot_drop

/-! ### Section 3.3(d): Protected Incidences and Proposition 3.3.5 -/

/-- An incidence `(i, j)` of `G` is protected at scale cutoff `d` if `(i, j) ∈ G.edges` and `j` is
buyer `i`'s unique heavy neighbor in `G` (Section 3.3(d), p. 16, lines 779–780). -/
def IsProtectedIncidence [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) (j : Title) : Prop :=
  (i, j) ∈ G.edges ∧ (G.neighbors i).filter (fun l => d ≤ G.titleDeg l) = {j}

/-- **Proposition 3.3.5 (Choosing one title)** (`res:3.3.5`, p. 16, lines 775–812):
Let `G` be an elementary open graph on `k` buyers and `k` titles in a phase of size `K`
(`1 ≤ k ≤ K`), with heavy cutoff `d` satisfying `ScaleConditions C_star K d` (`1 ≤ C_star`).
Suppose `T_cand ⊆ G.neighbors r` is a set of at least `10 d` candidate titles adjacent to one buyer
`r`. Placing the piece at `j ∈ T_cand` gives every perfect matching `M` physical weight
`a(M) + z_{M[j]} + c_j` up to error `ρ` (`0 ≤ ρ ≤ λ / 100`), where
`g = max_{i ∈ ⋃_{j ∈ T_cand} readers(j)} |z_i| ≥ g₀ > 0`, `λ = g₀ / (10^4 k)`, and
`s = ⌊d / 100⌋`. Suppose at each candidate `j ∈ T_cand`, at least `d / 2` readers are neutral
(`|z_i| ≤ e`, with `0 ≤ e ≤ g₀ / 1000`), and every other reader at `j` has `j` as her only heavy
neighbor (`IsProtectedIncidence G d i j`). Then there exists a candidate `h ∈ T_cand` whose
retained graph `G_h = G.retainedGraph hM (phys h) λ` divides the graph (`¬ G_h.IsElementary`),
deletes a protected incidence, deletes at least `s` incidences, or lowers `Φ` by a factor of at
least `K^{1/2}` (`√K · Φ(G_h) ≤ Φ(G)`). -/
theorem proposition_3_3_5
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary)
    {K k d : ℕ} {C_star : ℝ}
    (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K d)
    (hkB : Fintype.card Buyer = k) (hkT : Fintype.card Title = k)
    (hk1 : 1 ≤ k) (hk_le : k ≤ K)
    (hM : G.perfectMatchings.Nonempty)
    (r : Buyer) (T_cand : Finset Title) (hT_cand : T_cand ⊆ G.neighbors r)
    (hT_card : 10 * d ≤ T_cand.card)
    (a : Buyer → Title → ℝ) (z : Buyer → ℝ)
    (c : Title → ℝ) (phys : Title → (Buyer ≃ Title) → ℝ)
    {g₀ e rho : ℝ} (hg₀ : 0 < g₀)
    (_he_nn : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (_hrho_nn : 0 ≤ rho) (hrho_le : rho ≤ (g₀ / (10000 * (k : ℝ))) / 100)
    (herr : ∀ j ∈ T_cand, ∀ M ∈ G.perfectMatchings,
      |phys j M - (matchingScore a M + z (M.symm j) + c j)| ≤ rho)
    (hmax_g₀ : ∃ j₀ ∈ T_cand, ∃ i₀ ∈ G.readers j₀, g₀ ≤ |z i₀|)
    (hneutral : ∀ j ∈ T_cand,
      ((d : ℝ) / 2) ≤ (((G.readers j).filter (fun i => |z i| ≤ e)).card : ℝ))
    (hprotected : ∀ j ∈ T_cand, ∀ i ∈ G.readers j,
      |z i| ≤ e ∨ G.IsProtectedIncidence d i j) :
    let lam : ℝ := g₀ / (10000 * (k : ℝ))
    let s : ℕ := d / 100
    ∃ h ∈ T_cand,
      ¬ (G.retainedGraph hM (phys h) lam).IsElementary ∨
      (∃ (i : Buyer) (j : Title),
        G.IsProtectedIncidence d i j ∧ (i, j) ∉ (G.retainedGraph hM (phys h) lam).edges) ∨
      s ≤ G.edges.card - (G.retainedGraph hM (phys h) lam).edges.card ∨
      Real.sqrt (K : ℝ) * certPotential K (G.retainedGraph hM (phys h) lam) ≤
        certPotential K G := by
  intro lam s
  rcases hscale with ⟨hK1, hd1000, _, _, hcert_scale⟩
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hrho_lam : rho ≤ lam / 100 := hrho_le
  by_contra hfail
  push Not at hfail
  -- Define `candReaders` and `g = max_{i ∈ candReaders} |z i| ≥ g₀`:
  let candReaders := T_cand.biUnion G.readers
  obtain ⟨j₀, hj₀, i₀, hi₀, hg₀_le_i₀⟩ := hmax_g₀
  have hcr_ne : candReaders.Nonempty := ⟨i₀, Finset.mem_biUnion.mpr ⟨j₀, hj₀, hi₀⟩⟩
  let g : ℝ := candReaders.sup' hcr_ne (fun i => |z i|)
  have hg_ge_g₀ : g₀ ≤ g :=
    le_trans hg₀_le_i₀
      (Finset.le_sup' (fun i => |z i|) (Finset.mem_biUnion.mpr ⟨j₀, hj₀, hi₀⟩))
  have hg_pos : 0 < g := lt_of_lt_of_le hg₀ hg_ge_g₀
  obtain ⟨i_star, hi_star_mem, hi_star_eq⟩ :=
    Finset.exists_mem_eq_sup' hcr_ne (fun i => |z i|)
  have hi_star_abs : |z i_star| = g := hi_star_eq.symm
  obtain ⟨j_star, hj_star_T, hi_star_j⟩ := Finset.mem_biUnion.mp hi_star_mem
  -- Case split on whether some candidate `f ∈ T_cand` has `|z_i| ≤ g / 20` for all its readers:
  by_cases hquiet : ∃ f ∈ T_cand, ∀ i ∈ G.readers f, |z i| ≤ g / 20
  · -- Case 1 (lines 791–801): Compare quiet offer `f` with attaining offer `j_star`
    obtain ⟨f, hf_T, hf_quiet⟩ := hquiet
    let G_f := G.retainedGraph hM (phys f) lam
    obtain ⟨_, hf_prot, hf_drop, _⟩ := hfail f hf_T
    have hi_star_prot : G.IsProtectedIncidence d i_star j_star := by
      rcases hprotected j_star hj_star_T i_star hi_star_j with hle_e | hprot
      · linarith
      · exact hprot
    have hstar_in_Gf : (i_star, j_star) ∈ G_f.edges :=
      hf_prot i_star j_star hi_star_prot
    -- At least one neutral reader `i_neut` at `j_star` survives in `G_f`:
    let Neut_j := (G.readers j_star).filter (fun i => |z i| ≤ e)
    have hNeut_surv : ∃ i_neut ∈ Neut_j, (i_neut, j_star) ∈ G_f.edges := by
      by_contra hall_lost
      push Not at hall_lost
      have hsub_Gf : G_f.edges ⊆ G.edges := G.retainedGraph_edges_subset hM (phys f) lam
      have himg_sub : Neut_j.image (fun i => (i, j_star)) ⊆ G.edges \ G_f.edges := by
        intro ed hed
        rcases Finset.mem_image.mp hed with ⟨i, hi, rfl⟩
        have hi_rd : (i, j_star) ∈ G.edges := G.mem_readers.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_sdiff.mpr ⟨hi_rd, hall_lost i hi⟩
      have hinj : Function.Injective (fun i : Buyer => (i, j_star)) := fun _ _ h => (Prod.mk.inj h).1
      have hcard_le : Neut_j.card ≤ G.edges.card - G_f.edges.card := by
        rw [← Finset.card_sdiff_of_subset hsub_Gf, ← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card himg_sub
      have hneut_ge : (d : ℝ) / 2 ≤ (Neut_j.card : ℝ) := hneutral j_star hj_star_T
      have hs_lt : (((G.edges.card - G_f.edges.card : ℕ) : ℝ)) < (s : ℝ) := by
        exact_mod_cast hf_drop
      have hs_le_d : (s : ℝ) ≤ (d : ℝ) / 100 := by
        dsimp [s]
        have h1 : (d / 100) * 100 ≤ d := Nat.div_mul_le_self d 100
        have h2 : ((d / 100 : ℕ) : ℝ) * 100 ≤ (d : ℝ) := by exact_mod_cast h1
        linarith
      have hd_ge_r : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
      have hcast_le : (Neut_j.card : ℝ) ≤ (((G.edges.card - G_f.edges.card : ℕ) : ℝ)) := by
        exact_mod_cast hcard_le
      linarith
    obtain ⟨i_neut, hi_neut_mem, hneut_in_Gf⟩ := hNeut_surv
    have hi_neut_e : |z i_neut| ≤ e := (Finset.mem_filter.mp hi_neut_mem).2
    -- Extract matchings `M_star` and `M_neut` of physical `f`-loss `< lam`:
    have hex_f_match : ∀ i : Buyer, (i, j_star) ∈ G_f.edges →
        ∃ M ∈ G.matchingsThrough i j_star,
          G.maxMatchingScore hM a - (lam + 2 * rho + g / 10) ≤ matchingScore a M := by
      intro i hi_Gf
      rw [mem_retainedGraph_edges] at hi_Gf
      rcases hi_Gf with ⟨_, hnot_loss⟩
      unfold HasPhysForcingLossAtLeast at hnot_loss
      push Not at hnot_loss
      obtain ⟨M, hMth, hlt⟩ := hnot_loss
      have hMm : M ∈ G.perfectMatchings := (mem_matchingsThrough.mp hMth).1
      obtain ⟨M_base, hM_base_mem, hM_base_opt⟩ := G.exists_max_matching hM a
      have hphys_base := G.phys_le_maxPhysScore hM (phys f) hM_base_mem
      have he_base := (abs_le.mp (herr f hf_T M_base hM_base_mem)).1
      have he_M := (abs_le.mp (herr f hf_T M hMm)).2
      have hMf_rd : M.symm f ∈ G.readers f := by
        rw [mem_readers]; simpa using (mem_perfectMatchings.mp hMm) (M.symm f)
      have hMbase_rd : M_base.symm f ∈ G.readers f := by
        rw [mem_readers]; simpa using (mem_perfectMatchings.mp hM_base_mem) (M_base.symm f)
      have hzf1 := (abs_le.mp (hf_quiet (M.symm f) hMf_rd)).2
      have hzf2 := (abs_le.mp (hf_quiet (M_base.symm f) hMbase_rd)).1
      refine ⟨M, hMth, ?_⟩
      rw [← hM_base_opt]
      linarith
    obtain ⟨M_star, hM_star_th, hM_star_base⟩ := hex_f_match i_star hstar_in_Gf
    obtain ⟨M_neut, hM_neut_th, hM_neut_base⟩ := hex_f_match i_neut hneut_in_Gf
    have hM_star_m : M_star ∈ G.perfectMatchings := (mem_matchingsThrough.mp hM_star_th).1
    have hM_star_symm : M_star.symm j_star = i_star := by
      rw [← (mem_matchingsThrough.mp hM_star_th).2, M_star.symm_apply_apply]
    have hM_neut_m : M_neut ∈ G.perfectMatchings := (mem_matchingsThrough.mp hM_neut_th).1
    have hM_neut_symm : M_neut.symm j_star = i_neut := by
      rw [← (mem_matchingsThrough.mp hM_neut_th).2, M_neut.symm_apply_apply]
    let L_f : ℝ := lam + 2 * rho + g / 10
    have hmargin : lam < g - e - L_f - 2 * rho := by
      dsimp [L_f]
      have hlam_ub : lam ≤ g₀ / 10000 := by
        dsimp [lam]
        refine div_le_div_of_nonneg_left hg₀.le (by norm_num) ?_
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hrho_ub : rho ≤ lam / 100 := hrho_le
      linarith
    rcases eq_or_eq_neg_of_abs_eq hi_star_abs with hz_pos | hz_neg
    · -- `z i_star = g`: `M_star` beats every neutral reader at `j_star` by `> lam`:
      let G_j := G.retainedGraph hM (phys j_star) lam
      have hall_neut_del : ∀ u ∈ Neut_j, (u, j_star) ∈ G.edges ∧ (u, j_star) ∉ G_j.edges := by
        intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨G.mem_readers.mp hu.1, ?_⟩
        rw [mem_retainedGraph_edges]
        rintro ⟨_, hnot_loss⟩
        apply hnot_loss
        intro Q hQth
        rw [mem_matchingsThrough] at hQth
        rcases hQth with ⟨hQm, hQu⟩
        dsimp only at hQu
        have hQsymm : Q.symm j_star = u := by rw [← hQu, Q.symm_apply_apply]
        have hzu : z u ≤ e := (abs_le.mp hu.2).2
        have he_star := (abs_le.mp (herr j_star hj_star_T M_star hM_star_m)).1
        have he_Q := (abs_le.mp (herr j_star hj_star_T Q hQm)).2
        have hQ_base := G.matchingScore_le_maxMatchingScore hM a hQm
        have hphys_star := G.phys_le_maxPhysScore hM (phys j_star) hM_star_m
        rw [hM_star_symm, hz_pos] at he_star
        rw [hQsymm] at he_Q
        dsimp only [L_f] at hmargin
        linarith
      have hsub_Gj : G_j.edges ⊆ G.edges := G.retainedGraph_edges_subset hM (phys j_star) lam
      have himg_sub : Neut_j.image (fun u => (u, j_star)) ⊆ G.edges \ G_j.edges := by
        intro ed hed
        rcases Finset.mem_image.mp hed with ⟨u, hu, rfl⟩
        exact Finset.mem_sdiff.mpr (hall_neut_del u hu)
      have hinj : Function.Injective (fun u : Buyer => (u, j_star)) :=
        fun _ _ h => (Prod.mk.inj h).1
      have hcard_del : Neut_j.card ≤ G.edges.card - G_j.edges.card := by
        rw [← Finset.card_sdiff_of_subset hsub_Gj, ← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card himg_sub
      have hs_le_neut : s ≤ Neut_j.card := by
        have h1 : (d : ℝ) / 2 ≤ (Neut_j.card : ℝ) := hneutral j_star hj_star_T
        have hs_le_d : (s : ℝ) ≤ (d : ℝ) / 100 := by
          dsimp [s]
          have hm : (d / 100) * 100 ≤ d := Nat.div_mul_le_self d 100
          have hm' : ((d / 100 : ℕ) : ℝ) * 100 ≤ (d : ℝ) := by exact_mod_cast hm
          linarith
        have hd_ge_r : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        have h2 : (s : ℝ) ≤ (Neut_j.card : ℝ) := by linarith
        exact_mod_cast h2
      exact absurd (le_trans hs_le_neut hcard_del) (not_le_of_gt (hfail j_star hj_star_T).2.2.1)
    · -- `z i_star = -g`: `M_neut` beats `(i_star, j_star)` at `j_star` by `> lam`, deleting a protected edge!
      let G_j := G.retainedGraph hM (phys j_star) lam
      have hstar_del : (i_star, j_star) ∉ G_j.edges := by
        rw [mem_retainedGraph_edges]
        rintro ⟨_, hnot_loss⟩
        apply hnot_loss
        intro Q hQth
        rw [mem_matchingsThrough] at hQth
        rcases hQth with ⟨hQm, hQi⟩
        dsimp only at hQi
        have hQsymm : Q.symm j_star = i_star := by rw [← hQi, Q.symm_apply_apply]
        have hzneut : -e ≤ z i_neut := (abs_le.mp hi_neut_e).1
        have he_neut := (abs_le.mp (herr j_star hj_star_T M_neut hM_neut_m)).1
        have he_Q := (abs_le.mp (herr j_star hj_star_T Q hQm)).2
        have hQ_base := G.matchingScore_le_maxMatchingScore hM a hQm
        have hphys_neut := G.phys_le_maxPhysScore hM (phys j_star) hM_neut_m
        rw [hM_neut_symm] at he_neut
        rw [hQsymm, hz_neg] at he_Q
        dsimp only [L_f] at hmargin
        linarith
      exact hstar_del ((hfail j_star hj_star_T).2.1 i_star j_star hi_star_prot)
  · -- Case 2 (lines 803–811): Every candidate `h ∈ T_cand` has a protected reader with `|z_i| > g / 20`
    push Not at hquiet
    obtain ⟨S, hS_sub, hS_card_ge, hS_conn⟩ :=
      G.lemma_3_3_2 hElem hkB hkT r T_cand hT_cand rfl
    have hS_lb : 20 * ((d : ℝ) ^ 2 / (K : ℝ)) ≤ (S.card : ℝ) := by
      have hp_ge : 10 * (d : ℝ) ≤ (T_cand.card : ℝ) := by exact_mod_cast hT_card
      have hp_le_K : T_cand.card ≤ K :=
        le_trans (Finset.card_le_univ _) (hkT ▸ hk_le)
      have hp_ub : (T_cand.card : ℝ) + 4 * (k : ℝ) ≤ 5 * (K : ℝ) := by
        have h1 : (T_cand.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp_le_K
        have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
        linarith
      have hdenom_pos : (0 : ℝ) < (T_cand.card : ℝ) + 4 * (k : ℝ) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
          linarith
        linarith
      calc
        20 * ((d : ℝ) ^ 2 / (K : ℝ))
            = ((10 * (d : ℝ)) ^ 2) / (5 * (K : ℝ)) := by ring
        _ ≤ ((T_cand.card : ℝ) ^ 2) / (5 * (K : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hp_ge 2
        _ ≤ ((T_cand.card : ℝ) ^ 2) / ((T_cand.card : ℝ) + 4 * (k : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hp_ub
        _ ≤ (S.card : ℝ) := hS_card_ge
    have hS_pos_real : (0 : ℝ) < (S.card : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        linarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      exact lt_of_lt_of_le (by positivity) hS_lb
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos_real)
    -- Show every path certificate `B` of `G` survives in AT MOST ONE candidate `h ∈ S`:
    have hcert_at_most_one : ∀ B ∈ pathCertificates G,
        (S.filter (fun h => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card ≤ 1 := by
      intro B hB_mem
      have hB : G.IsPathCertificate B := (Finset.mem_filter.mp hB_mem).2
      rw [Finset.card_le_one_iff]
      intro h j hh hj
      by_contra hne
      rw [Finset.mem_filter] at hh hj
      rcases hh with ⟨hhS, hBh⟩
      rcases hj with ⟨hjS, hBj⟩
      have hhT : h ∈ T_cand := hS_sub hhS
      have hjT : j ∈ T_cand := hS_sub hjS
      let G_h := G.retainedGraph hM (phys h) lam
      let G_j := G.retainedGraph hM (phys j) lam
      -- Protected reader `i_h` at `h` with `|z i_h| > g / 20` survives in both `G_h` and `G_j`:
      obtain ⟨i_h, hi_h_rd, hi_h_gt⟩ := hquiet h hhT
      have hi_h_prot : G.IsProtectedIncidence d i_h h := by
        rcases hprotected h hhT i_h hi_h_rd with hle_e | hprot
        · linarith
        · exact hprot
      have hi_h_Gh : (i_h, h) ∈ G_h.edges :=
        (hfail h hhT).2.1 i_h h hi_h_prot
      have hi_h_Gj : (i_h, h) ∈ G_j.edges :=
        (hfail j hjT).2.1 i_h h hi_h_prot
      -- At least one common neutral reader `u_neut` at `h` survives in both `G_h` and `G_j`:
      let Neut_h := (G.readers h).filter (fun i => |z i| ≤ e)
      have hex_common_neut : ∃ u_neut ∈ Neut_h,
          (u_neut, h) ∈ G_h.edges ∧ (u_neut, h) ∈ G_j.edges := by
        by_contra hall_lost
        push Not at hall_lost
        let lost_h := G.edges \ G_h.edges
        let lost_j := G.edges \ G_j.edges
        have himg_sub : Neut_h.image (fun i => (i, h)) ⊆ lost_h ∪ lost_j := by
          intro ed hed
          rcases Finset.mem_image.mp hed with ⟨u, hu, rfl⟩
          have huG : (u, h) ∈ G.edges := G.mem_readers.mp (Finset.mem_filter.mp hu).1
          rw [Finset.mem_union]
          by_cases huGh : (u, h) ∈ G_h.edges
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨huG, hall_lost u hu huGh⟩)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨huG, huGh⟩)
        have hinj : Function.Injective (fun u : Buyer => (u, h)) :=
          fun _ _ hEq => (Prod.mk.inj hEq).1
        have hcard_le : Neut_h.card ≤ lost_h.card + lost_j.card := by
          calc
            Neut_h.card = (Neut_h.image (fun u => (u, h))).card :=
              (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (lost_h ∪ lost_j).card := Finset.card_le_card himg_sub
            _ ≤ lost_h.card + lost_j.card := Finset.card_union_le _ _
        have hlost_h_lt : lost_h.card < s := by
          rw [Finset.card_sdiff_of_subset (G.retainedGraph_edges_subset hM (phys h) lam)]
          exact (hfail h hhT).2.2.1
        have hlost_j_lt : lost_j.card < s := by
          rw [Finset.card_sdiff_of_subset (G.retainedGraph_edges_subset hM (phys j) lam)]
          exact (hfail j hjT).2.2.1
        have hneut_ge : (d : ℝ) / 2 ≤ (Neut_h.card : ℝ) := hneutral h hhT
        have hsum_lt : (Neut_h.card : ℝ) < 2 * (s : ℝ) := by
          have : Neut_h.card < 2 * s := by omega
          exact_mod_cast this
        have hs_le_d : (s : ℝ) ≤ (d : ℝ) / 100 := by
          dsimp [s]
          have hm : (d / 100) * 100 ≤ d := Nat.div_mul_le_self d 100
          have hm' : ((d / 100 : ℕ) : ℝ) * 100 ≤ (d : ℝ) := by exact_mod_cast hm
          linarith
        have hd_ge_r : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        linarith
      obtain ⟨u_neut, hu_neut_mem, hu_Gh, hu_Gj⟩ := hex_common_neut
      have hu_neut_e : |z u_neut| ≤ e := (Finset.mem_filter.mp hu_neut_mem).2
      -- Apply Lemma 3.3.3 to `(G_h, G_j)` at `{h, j}`:
      let A_one : Title → Buyer → Title → ℝ := fun x i l =>
        a i l + if l = x then z i else 0
      have hA_one_score : ∀ (x : Title) (Q : Buyer ≃ Title),
          matchingScore (A_one x) Q = matchingScore a Q + z (Q.symm x) := by
        intro x Q
        unfold matchingScore
        simp only [A_one, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (Q.symm x)]
        · simp
        · intro i _ hne_i
          have hQi : Q i ≠ x := fun hEq => hne_i (by rw [← hEq, Q.symm_apply_apply])
          simp [hQi]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have hret_loss : ∀ (x : Title) (ed : Buyer × Title),
          ed ∈ (G.retainedGraph hM (phys x) lam).edges →
          ∃ Q ∈ G.matchingsThrough ed.1 ed.2, G.maxPhysScore hM (phys x) - phys x Q ≤ lam := by
        intro x ed hed
        rw [mem_retainedGraph_edges] at hed
        rcases hed with ⟨_, hnot⟩
        unfold HasPhysForcingLossAtLeast at hnot
        push Not at hnot
        obtain ⟨Q, hQth, hlt⟩ := hnot
        exact ⟨Q, hQth, by linarith⟩
      have hbound := G.lemma_3_3_3 G_h G_j hkB hM
        (G.retainedGraph_edges_subset hM (phys h) lam)
        (G.retainedGraph_edges_subset hM (phys j) lam)
        (phys h) (phys j) (A_one h) (A_one j) (c h) (c j) rho lam
        (fun Q hQm => by rw [hA_one_score h Q]; exact herr h hhT Q hQm)
        (fun Q hQm => by rw [hA_one_score j Q]; exact herr j hjT Q hQm)
        h j (fun _ => 0) (fun _ => 0) z
        (fun i' l hlh hlj => by simp [A_one, hlh, hlj])
        (fun i' => by simp [A_one, hne])
        (hS_conn {h, j} (Finset.insert_subset hhS (Finset.singleton_subset_iff.mpr hjS)))
        hB hBh hBj (hret_loss h) (hret_loss j)
        hi_h_Gh hi_h_Gj hu_Gh hu_Gj
      have htri : |z i_h| - |z u_neut| ≤ |z i_h - z u_neut| := abs_sub_abs_le_abs_sub _ _
      have h2klam : 2 * (k : ℝ) * lam = g₀ / 5000 := by
        dsimp only [lam]
        have hk_ne : (k : ℝ) ≠ 0 := by
          have : 0 < k := by omega
          exact_mod_cast (Nat.ne_of_gt this)
        clear * - hk_ne
        field_simp [hk_ne]
        ring
      have h4krho : 4 * (k : ℝ) * rho ≤ g₀ / 5000 := by
        have h1 : 4 * (k : ℝ) * rho ≤ 4 * (k : ℝ) * (lam / 100) :=
          mul_le_mul_of_nonneg_left hrho_lam (by positivity)
        have h2 : 4 * (k : ℝ) * (lam / 100) = (2 * (k : ℝ) * lam) / 50 := by ring
        rw [h2, h2klam] at h1
        linarith
      have hrhs_le : 2 * (k : ℝ) * (lam + 2 * rho) ≤ (2 / 5000) * g₀ := by
        have hlin : 2 * (k : ℝ) * (lam + 2 * rho) = 2 * (k : ℝ) * lam + 4 * (k : ℝ) * rho := by ring
        rw [hlin, h2klam]
        linarith
      have hlhs_gt : (49 / 1000) * g₀ < |z i_h - z u_neut| := by
        have h1 : g₀ / 20 < |z i_h| := lt_of_le_of_lt (by linarith) hi_h_gt
        linarith
      linarith
    -- Average over `h ∈ S` to find an offer retaining at most `1 / |S|` of `pathCertificates G`:
    have hdouble_count :
        (∑ h ∈ S,
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card) ≤
          (pathCertificates G).card := by
      have hswap_sum :
          (∑ h ∈ S,
            ((pathCertificates G).filter
              (fun B => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card) =
          ∑ B ∈ pathCertificates G,
            (S.filter
              (fun h => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap_sum]
      calc
        (∑ B ∈ pathCertificates G,
            (S.filter (fun h => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card)
            ≤ ∑ _B ∈ pathCertificates G, 1 := Finset.sum_le_sum fun B hB => hcert_at_most_one B hB
        _ = (pathCertificates G).card := by simp
    obtain ⟨h₀, hh₀_S, hh₀_min⟩ :=
      S.exists_min_image
        (fun h =>
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card)
        hS_ne
    have hh₀_mul :
        S.card *
          ((pathCertificates G).filter
            (fun B => B ⊆ (G.retainedGraph hM (phys h₀) lam).edges)).card ≤
          (pathCertificates G).card := by
      calc
        S.card *
            ((pathCertificates G).filter
              (fun B => B ⊆ (G.retainedGraph hM (phys h₀) lam).edges)).card
            = ∑ _h ∈ S,
                ((pathCertificates G).filter
                  (fun B => B ⊆ (G.retainedGraph hM (phys h₀) lam).edges)).card := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ S,
              ((pathCertificates G).filter
                (fun B => B ⊆ (G.retainedGraph hM (phys h) lam).edges)).card :=
              Finset.sum_le_sum fun h hh => hh₀_min h hh
        _ ≤ (pathCertificates G).card := hdouble_count
    let f : ℝ := 1 / (S.card : ℝ)
    have hf_nn : 0 ≤ f := by dsimp [f]; positivity
    have hf_surv :
        (((pathCertificates G).filter
          (fun B => B ⊆ (G.retainedGraph hM (phys h₀) lam).edges)).card : ℝ) ≤
          f * ((pathCertificates G).card : ℝ) := by
      dsimp [f]
      rw [one_div_mul_eq_div, le_div_iff₀' hS_pos_real]
      exact_mod_cast hh₀_mul
    have hf_le_Kd2 : f ≤ C_star * (K : ℝ) / ((d : ℝ) ^ 2) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
        linarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc
        f = 1 / (S.card : ℝ) := rfl
        _ ≤ 1 / (20 * ((d : ℝ) ^ 2 / (K : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) hS_lb
        _ = (1 / 20) * ((K : ℝ) / ((d : ℝ) ^ 2)) := by
              clear * - hd_pos hK_pos
              field_simp
        _ ≤ 1 * ((K : ℝ) / ((d : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ C_star * ((K : ℝ) / ((d : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hC_star (by positivity)
        _ = C_star * (K : ℝ) / ((d : ℝ) ^ 2) := (mul_div_assoc _ _ _).symm
    have hpot_le :=
      certPotential_subgraph_le hK1 (G.retainedGraph_edges_subset hM (phys h₀) lam)
        (hkB ▸ hk_le) (hkT ▸ hk_le) hf_nn hf_surv
    rw [four_mul_div_two_mul_cubed hK1] at hpot_le
    have hratio_le : f + 1 / (2 * (K : ℝ) ^ 2) ≤ 1 / Real.sqrt (K : ℝ) := by linarith
    have hpot_G_nn := certPotential_nonneg K G
    have hpot_drop :
        Real.sqrt (K : ℝ) *
          certPotential K (G.retainedGraph hM (phys h₀) lam) ≤
          certPotential K G := by
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h1 : certPotential K (G.retainedGraph hM (phys h₀) lam) ≤
          (1 / Real.sqrt (K : ℝ)) * certPotential K G :=
        le_trans hpot_le (mul_le_mul_of_nonneg_right hratio_le hpot_G_nn)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrt_pos] at h1
      exact h1
    exact not_le_of_gt (hfail h₀ (hS_sub hh₀_S)).2.2.2 hpot_drop

end BipOpenGraph

end LeanCubic.UpperBound
