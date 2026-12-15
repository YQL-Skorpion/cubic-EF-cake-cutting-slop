import Mathlib

/-!
# Sections 3.3–3.4 of `near_cubic.tex`: four trials, one pair, several pairs

This file formalizes Lemma 2 (a common tree for four trials, Eq. (1)), Proposition 1 (one pair)
and Proposition 2 (several pairs) of `good_docs/near_cubic.tex`, lines 351–446. It imports only
Mathlib.

The weight `Z(G) = ∑_{H ⊆ G} w(H)` of Section 3.2 enters only through `GoodWeightHyp`, the
conclusion of Lemma 1: good sets carry more than `63/64` of the weight. A trial on a score table
`T` marks the edges of `G` with supported slack at least `u`, and it succeeds if deleting the
marks leaves at most `63/64` of `Z(G)`.

## Main results

* `exists_good_avoiding_four`: if four trials fail, some good set avoids all their marks.
* `lemma2_four_trials`: **Lemma 2**, `|alt_C (F⁺ - B⁺ - E⁺)| ≤ k(4k+3)u + (36k+12)e`.
* `exists_cycle_of_good`: the cycle of Section 3.1 for a vector of range at least `g`.
* `prop1_one_pair`: **Proposition 1**, with `physical_swap_errors` for the `6e` error bound and
  `prop1_one_pair_physical` for the swap model of the proof.
* `bertrandPrime`, `affinePerm`, `prop2Candidates`: the computable prime `q ∈ [k, 2k)`, the
  completed affine maps modulo `q`, and the `(q-1)q(2+2k) ≤ 16k³` candidate placements.
* `affine_hit_count`: a quarter of the affine maps hit some prescribed target.
* `prop2_several_pairs`: **Proposition 2**, some candidate placement succeeds.
-/

open Finset

noncomputable section

namespace LeanAlmostCubic.Section3.Trials

/-! ## Good edge sets -/

/-- Adjacency in the bipartite graph of an edge set `E`, on the vertex set `Fin k ⊕ Fin k`
(buyers on the left, labels on the right). -/
def bipAdj {k : ℕ} (E : Finset (Fin k × Fin k)) (u v : Fin k ⊕ Fin k) : Prop :=
  ∃ i j, (i, j) ∈ E ∧ ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i))

/-- `E` connects all buyers and labels. -/
def IsBipConnected (k : ℕ) (E : Finset (Fin k × Fin k)) : Prop :=
  1 ≤ k ∧ ∀ u v : Fin k ⊕ Fin k, Relation.ReflTransGen (bipAdj E) u v

/-- `E` still connects all buyers and all labels other than `j₀` after deleting label `j₀`. -/
def IsBipConnectedWithoutLabel (k : ℕ) (E : Finset (Fin k × Fin k)) (j₀ : Fin k) : Prop :=
  ∀ u v : Fin k ⊕ Fin k, u ≠ .inr j₀ → v ≠ .inr j₀ →
    Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ j₀))) u v

/-- A *good* edge set: connected, and connected after deleting any one label (Section 3.1). -/
def IsGoodFinset (k : ℕ) (E : Finset (Fin k × Fin k)) : Prop :=
  IsBipConnected k E ∧ ∀ j₀ : Fin k, IsBipConnectedWithoutLabel k E j₀

/-- The bipartite graph of `E` as a `SimpleGraph`. -/
def bipGraph {k : ℕ} (E : Finset (Fin k × Fin k)) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj := bipAdj E
  symm := ⟨by
    rintro u v ⟨i, j, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨i, j, h, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, h, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨i, j, -, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ <;> cases h⟩

lemma bipGraph_reachable {k : ℕ} {E : Finset (Fin k × Fin k)} {u v : Fin k ⊕ Fin k}
    (h : Relation.ReflTransGen (bipAdj E) u v) : (bipGraph E).Reachable u v :=
  (SimpleGraph.reachable_iff_reflTransGen u v).2 h

/-! ## Weights and trials -/

/-- The weight `Z(G) = ∑_{H ⊆ G} w(H)`. -/
def Z_of {k : ℕ} (w : Finset (Fin k × Fin k) → ℝ) (G : Finset (Fin k × Fin k)) : ℝ :=
  ∑ H ∈ G.powerset, w H

open scoped Classical in
/-- The conclusion of Lemma 1, used as the hypothesis on the weight `w`: nonnegative, positive
in total, and good sets carry more than `63/64` of it. -/
structure GoodWeightHyp (k : ℕ) (G : Finset (Fin k × Fin k))
    (w : Finset (Fin k × Fin k) → ℝ) : Prop where
  nonneg : ∀ H ∈ G.powerset, 0 ≤ w H
  pos_total : 0 < ∑ H ∈ G.powerset, w H
  good_gt : (63 / 64 : ℝ) * (∑ H ∈ G.powerset, w H) <
    ∑ H ∈ G.powerset.filter (IsGoodFinset k), w H

/-- Supported slack `s_T(i,j) = r_i + c_j - T_{ij}`. -/
def supSlack {k : ℕ} (T : Fin k → Fin k → ℝ) (r c : Fin k → ℝ) (i j : Fin k) : ℝ :=
  r i + c j - T i j

/-- A trial: a score table `T` on `G` with supported utilities `r_i` and negative credits `c_j`
whose slacks are nonnegative on `G`, tested at threshold `u`. -/
structure TrialData (k : ℕ) (G : Finset (Fin k × Fin k)) (T : Fin k → Fin k → ℝ) (u : ℝ) where
  rowUtil : Fin k → ℝ
  negCred : Fin k → ℝ
  slack_nonneg : ∀ e ∈ G, 0 ≤ supSlack T rowUtil negCred e.1 e.2

namespace TrialData

variable {k : ℕ} {G : Finset (Fin k × Fin k)} {T : Fin k → Fin k → ℝ} {u : ℝ}

/-- The supported slack table of a trial. -/
def slack (tr : TrialData k G T u) : Fin k → Fin k → ℝ := supSlack T tr.rowUtil tr.negCred

/-- The marks of a trial: the edges of `G` with slack at least `u`. -/
def marks (tr : TrialData k G T u) : Finset (Fin k × Fin k) :=
  G.filter (fun e => u ≤ tr.slack e.1 e.2)

/-- A trial succeeds if deleting its marks leaves at most `63/64` of `Z(G)`. -/
def Succeeds (w : Finset (Fin k × Fin k) → ℝ) (tr : TrialData k G T u) : Prop :=
  Z_of w (G \ tr.marks) ≤ (63 / 64 : ℝ) * Z_of w G

/-- Any matching `M` with supporting credits `p` gives a trial, with `r_i = T_{iM(i)} + p_{M(i)}`
and `c_j = -p_j`. -/
def ofMatching (M : Fin k → Fin k) (p : Fin k → ℝ)
    (hp : ∀ e ∈ G, T e.1 e.2 + p e.2 ≤ T e.1 (M e.1) + p (M e.1)) : TrialData k G T u where
  rowUtil i := T i (M i) + p (M i)
  negCred j := -p j
  slack_nonneg e he := by
    have := hp e he
    unfold supSlack
    linarith

lemma slack_eq (tr : TrialData k G T u) (i j : Fin k) :
    tr.slack i j = tr.rowUtil i + tr.negCred j - T i j := rfl

lemma slack_nonneg' (tr : TrialData k G T u) {e : Fin k × Fin k} (he : e ∈ G) :
    0 ≤ tr.slack e.1 e.2 :=
  tr.slack_nonneg e he

lemma slack_lt_of_mem_sdiff (tr : TrialData k G T u) {e : Fin k × Fin k}
    (he : e ∈ G \ tr.marks) : tr.slack e.1 e.2 < u := by
  rw [mem_sdiff] at he
  by_contra h
  exact he.2 (mem_filter.2 ⟨he.1, not_lt.1 h⟩)

lemma mem_sdiff_of_disjoint (tr : TrialData k G T u) {H : Finset (Fin k × Fin k)}
    (hHG : H ⊆ G) (hH : Disjoint H tr.marks) {e : Fin k × Fin k} (he : e ∈ H) :
    e ∈ G \ tr.marks :=
  mem_sdiff.2 ⟨hHG he, Finset.disjoint_left.1 hH he⟩

end TrialData

/-! ## The union bound -/

section UnionBound

variable {k : ℕ} {G : Finset (Fin k × Fin k)} {w : Finset (Fin k × Fin k) → ℝ}

lemma powerset_sdiff_eq_filter (G m : Finset (Fin k × Fin k)) :
    (G \ m).powerset = G.powerset.filter (fun H => Disjoint H m) := by
  ext H
  simp [Finset.subset_sdiff]

/-- The weight of the subsets of `G` that meet `m` is `Z(G) - Z(G \ m)`. -/
lemma sum_hit_eq (G m : Finset (Fin k × Fin k)) :
    ∑ H ∈ G.powerset, (if Disjoint H m then 0 else w H) = Z_of w G - Z_of w (G \ m) := by
  have h := Finset.sum_filter_add_sum_filter_not G.powerset (fun H => Disjoint H m) w
  rw [Z_of, Z_of, powerset_sdiff_eq_filter, ← h, Finset.sum_ite, Finset.sum_const_zero,
    zero_add]
  ring

/-- **Union bound.** If at most `63` trials all fail, some good subset of `G` avoids all their
marks. -/
theorem exists_good_avoiding {ι : Type*} (s : Finset ι) (hs : s.card ≤ 63)
    (hw : GoodWeightHyp k G w) (m : ι → Finset (Fin k × Fin k))
    (hfail : ∀ t ∈ s, (63 / 64 : ℝ) * Z_of w G < Z_of w (G \ m t)) :
    ∃ H ⊆ G, IsGoodFinset k H ∧ ∀ t ∈ s, Disjoint H (m t) := by
  classical
  by_contra hcon
  push Not at hcon
  have hpt : ∀ H ∈ G.powerset, (if IsGoodFinset k H then w H else 0) ≤
      ∑ t ∈ s, (if Disjoint H (m t) then 0 else w H) := by
    intro H hH
    have hw0 := hw.nonneg H hH
    split_ifs with hg
    · obtain ⟨t, ht, hd⟩ := hcon H (mem_powerset.1 hH) hg
      calc w H = (if Disjoint H (m t) then 0 else w H) := by simp [hd]
        _ ≤ ∑ t ∈ s, (if Disjoint H (m t) then 0 else w H) :=
          Finset.single_le_sum (f := fun t => if Disjoint H (m t) then 0 else w H)
            (fun t _ => by split_ifs <;> simp [hw0]) ht
    · exact Finset.sum_nonneg (fun t _ => by split_ifs <;> simp [hw0])
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at h1
  simp_rw [sum_hit_eq (w := w) G] at h1
  rw [← Finset.sum_filter] at h1
  have h2 : ∑ t ∈ s, (Z_of w G - Z_of w (G \ m t)) ≤ ∑ t ∈ s, (1 / 64 : ℝ) * Z_of w G :=
    Finset.sum_le_sum (fun t ht => by linarith [hfail t ht])
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hgood := hw.good_gt
  have hpos := hw.pos_total
  have hs' : (s.card : ℝ) ≤ 63 := by exact_mod_cast hs
  rw [Z_of] at h1 h2
  nlinarith

/-- **Union bound for Lemma 2.** If four trials fail, some good subset of `G` avoids all four
sets of marks, since the bad sets and the sets hit by each trial each carry less than `1/64`. -/
theorem exists_good_avoiding_four (hw : GoodWeightHyp k G w)
    (m₁ m₂ m₃ m₄ : Finset (Fin k × Fin k))
    (h₁ : (63 / 64 : ℝ) * Z_of w G < Z_of w (G \ m₁))
    (h₂ : (63 / 64 : ℝ) * Z_of w G < Z_of w (G \ m₂))
    (h₃ : (63 / 64 : ℝ) * Z_of w G < Z_of w (G \ m₃))
    (h₄ : (63 / 64 : ℝ) * Z_of w G < Z_of w (G \ m₄)) :
    ∃ H ⊆ G, IsGoodFinset k H ∧
      Disjoint H m₁ ∧ Disjoint H m₂ ∧ Disjoint H m₃ ∧ Disjoint H m₄ := by
  obtain ⟨H, hHG, hHgood, hH⟩ := exists_good_avoiding (Finset.univ : Finset (Fin 4)) (by simp)
    hw ![m₁, m₂, m₃, m₄] (by
      intro t _
      fin_cases t
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄)
  exact ⟨H, hHG, hHgood, hH 0 (mem_univ _), hH 1 (mem_univ _), hH 2 (mem_univ _),
    hH 3 (mem_univ _)⟩

end UnionBound


/-! ## Column errors -/

section ColErr

variable {k : ℕ}

/-- `colMax G E ℓ = max_{i : iℓ ∈ G} |E_{iℓ}|`, with the value `0` on an empty column. -/
def colMax (G : Finset (Fin k × Fin k)) (E : Fin k → Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  (((G.filter (fun e => e.2 = ℓ)).sup (fun e => ‖E e.1 e.2‖₊) : NNReal) : ℝ)

/-- The column error `∑_ℓ max_{i : iℓ ∈ G} |E_{iℓ}|` of Lemma 2. -/
def colErr (G : Finset (Fin k × Fin k)) (E : Fin k → Fin k → ℝ) : ℝ :=
  ∑ ℓ, colMax G E ℓ

variable {G : Finset (Fin k × Fin k)} {E : Fin k → Fin k → ℝ}

lemma colMax_nonneg (ℓ : Fin k) : 0 ≤ colMax G E ℓ := NNReal.coe_nonneg _

lemma colErr_nonneg : 0 ≤ colErr G E := Finset.sum_nonneg (fun ℓ _ => colMax_nonneg ℓ)

lemma abs_le_colMax {i ℓ : Fin k} (h : (i, ℓ) ∈ G) : |E i ℓ| ≤ colMax G E ℓ := by
  have hle : ‖E i ℓ‖₊ ≤ (G.filter (fun e => e.2 = ℓ)).sup (fun e => ‖E e.1 e.2‖₊) :=
    Finset.le_sup (f := fun e => ‖E e.1 e.2‖₊)
      (show (i, ℓ) ∈ G.filter (fun e => e.2 = ℓ) from mem_filter.2 ⟨h, rfl⟩)
  have h2 : ((‖E i ℓ‖₊ : NNReal) : ℝ) = |E i ℓ| := by
    rw [coe_nnNorm, Real.norm_eq_abs]
  rw [← h2]
  exact_mod_cast hle

lemma colMax_le_colErr (ℓ : Fin k) : colMax G E ℓ ≤ colErr G E :=
  Finset.single_le_sum (f := fun ℓ => colMax G E ℓ) (fun ℓ _ => colMax_nonneg ℓ) (mem_univ ℓ)

lemma abs_le_colErr {i ℓ : Fin k} (h : (i, ℓ) ∈ G) : |E i ℓ| ≤ colErr G E :=
  (abs_le_colMax h).trans (colMax_le_colErr ℓ)

/-- Distinct columns: the sum over an injective family of columns is at most `colErr`. -/
lemma sum_colMax_comp_le {n : ℕ} (f : Fin n → Fin k) (hf : Function.Injective f) :
    ∑ t, colMax G E (f t) ≤ colErr G E := by
  have : ∑ t, colMax G E (f t) = ∑ ℓ ∈ univ.map ⟨f, hf⟩, colMax G E ℓ := by
    rw [Finset.sum_map]; rfl
  rw [this, colErr]
  exact Finset.sum_le_univ_sum_of_nonneg (fun ℓ => colMax_nonneg ℓ)

end ColErr

/-! ## Recovering a row-plus-column table along a path -/

section Walks

variable {V : Type*} {Γ : SimpleGraph V}

/-- Along a walk, `|val x - val y|` is at most `length * c` plus twice the vertex weights
visited, when each edge `xy` has `|val x - val y| ≤ c + β x + β y`. -/
theorem walk_abs_sub_le (val β : V → ℝ) (c : ℝ)
    (hadj : ∀ x y, Γ.Adj x y → |val x - val y| ≤ c + β x + β y) {x y : V} (p : Γ.Walk x y) :
    |val x - val y| + β x + β y ≤ p.length * c + 2 * (p.support.map β).sum := by
  induction p with
  | nil => simp; linarith
  | @cons a b d h p ih =>
    have h1 := hadj _ _ h
    have h2 := abs_sub_le (val a) (val b) (val d)
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.map_cons,
      List.sum_cons]
    push_cast
    linarith

/-- The same bound along a simple path: `|val x - val y| ≤ (|V| - 1) c + 2 ∑_v β v`. -/
theorem reachable_abs_sub_le [Fintype V] [DecidableEq V] (val β : V → ℝ) (c : ℝ)
    (hβ : ∀ v, 0 ≤ β v) (hc : 0 ≤ c)
    (hadj : ∀ x y, Γ.Adj x y → |val x - val y| ≤ c + β x + β y) {x y : V}
    (hxy : Γ.Reachable x y) :
    |val x - val y| ≤ ((Fintype.card V : ℝ) - 1) * c + 2 * ∑ v, β v := by
  obtain ⟨p⟩ := hxy
  have hpath := p.bypass_isPath
  have h1 := walk_abs_sub_le val β c hadj p.bypass
  have hlen : (p.bypass.length : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have := hpath.length_lt
    have : (p.bypass.length : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast this
    linarith
  have hsum : (p.bypass.support.map β).sum ≤ ∑ v, β v := by
    rw [← List.sum_toFinset β hpath.support_nodup]
    exact Finset.sum_le_univ_sum_of_nonneg hβ
  have := hβ x
  have := hβ y
  nlinarith

end Walks

/-! ## Simple cycles and alternating sums -/

/-- A simple cycle `i₀ ℓ₀ i₁ ℓ₁ ⋯ i_{len-1} ℓ_{len-1} i₀` in the bipartite graph: its edges are
the forward edges `(i_t, ℓ_t)` and the backward edges `(i_{t+1}, ℓ_t)`. -/
structure SimpleBipCycle (k : ℕ) where
  len : ℕ
  two_le : 2 ≤ len
  buyers : Fin len → Fin k
  labels : Fin len → Fin k
  buyers_inj : Function.Injective buyers
  labels_inj : Function.Injective labels

namespace SimpleBipCycle

variable {k : ℕ} (C : SimpleBipCycle k)

/-- The cyclic successor of a position. -/
def next : Fin C.len → Fin C.len := finRotate C.len

/-- The forward edge `(i_t, ℓ_t)`. -/
def fwd (t : Fin C.len) : Fin k × Fin k := (C.buyers t, C.labels t)

/-- The backward edge `(i_{t+1}, ℓ_t)`. -/
def bwd (t : Fin C.len) : Fin k × Fin k := (C.buyers (C.next t), C.labels t)

/-- All edges of the cycle lie in `S`. -/
def InEdges (S : Finset (Fin k × Fin k)) : Prop := ∀ t, C.fwd t ∈ S ∧ C.bwd t ∈ S

lemma len_le : C.len ≤ k := by
  simpa using Fintype.card_le_of_injective C.buyers C.buyers_inj

lemma InEdges.mono {C : SimpleBipCycle k} {S S' : Finset (Fin k × Fin k)} (h : C.InEdges S)
    (hS : S ⊆ S') : C.InEdges S' := fun t => ⟨hS (h t).1, hS (h t).2⟩

end SimpleBipCycle

/-- The alternating sum `alt_C T = ∑_t (T_{i_t ℓ_t} - T_{i_{t+1} ℓ_t})`. -/
def alt {k : ℕ} (C : SimpleBipCycle k) (T : Fin k → Fin k → ℝ) : ℝ :=
  ∑ t, (T (C.buyers t) (C.labels t) - T (C.buyers (C.next t)) (C.labels t))

section Alt

variable {k : ℕ} (C : SimpleBipCycle k)

/-- The alternating sum cancels every row and column term. -/
lemma alt_rowCol (r c : Fin k → ℝ) : alt C (fun i j => r i + c j) = 0 := by
  unfold alt
  have : ∑ t, r (C.buyers (C.next t)) = ∑ t, r (C.buyers t) :=
    Equiv.sum_comp (finRotate C.len) (fun t => r (C.buyers t))
  simp only [add_sub_add_right_eq_sub, Finset.sum_sub_distrib, this, sub_self]

lemma alt_eq_of_rowCol {T T' : Fin k → Fin k → ℝ} (r c : Fin k → ℝ)
    (h : ∀ i j, T i j = r i + c j + T' i j) : alt C T = alt C T' := by
  have h0 := alt_rowCol C r c
  unfold alt at h0 ⊢
  simp only [h]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← h0]
  exact Finset.sum_congr rfl (fun t _ => by ring)

lemma alt_sub (T T' : Fin k → Fin k → ℝ) :
    alt C (fun i j => T i j - T' i j) = alt C T - alt C T' := by
  unfold alt
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun t _ => by ring)

lemma alt_congr {T T' : Fin k → Fin k → ℝ} {S : Finset (Fin k × Fin k)} (hC : C.InEdges S)
    (h : ∀ e ∈ S, T e.1 e.2 = T' e.1 e.2) : alt C T = alt C T' := by
  unfold alt
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have h1 := h _ (hC t).1
  have h2 := h _ (hC t).2
  simp only [SimpleBipCycle.fwd, SimpleBipCycle.bwd] at h1 h2
  rw [h1, h2]

lemma abs_alt_le (T : Fin k → Fin k → ℝ) :
    |alt C T| ≤ ∑ t, |T (C.buyers t) (C.labels t) - T (C.buyers (C.next t)) (C.labels t)| :=
  Finset.abs_sum_le_sum_abs _ _

end Alt

/-! ## Lemma 2: a common tree for four trials -/

section Lemma2

variable {k : ℕ} {G : Finset (Fin k × Fin k)} {w : Finset (Fin k × Fin k) → ℝ}

/-- **Lemma 2, deterministic part.** Suppose a connected `H ⊆ G` avoids the marks of all four
trials. Then every simple cycle in `G` avoiding the marks of `B⁺` and `B⁻` satisfies Eq. (1). -/
theorem lemma2_of_common_connected {u e : ℝ} (hu : 0 ≤ u)
    {Bp Bm Fp Fm Ep Em : Fin k → Fin k → ℝ}
    (trBp : TrialData k G Bp u) (trBm : TrialData k G Bm u)
    (trFp : TrialData k G Fp u) (trFm : TrialData k G Fm u)
    (hsum : ∀ x ∈ G, Fp x.1 x.2 + Fm x.1 x.2 = Bp x.1 x.2 + Bm x.1 x.2 + Ep x.1 x.2 + Em x.1 x.2)
    (hEp : colErr G Ep ≤ 6 * e) (hEm : colErr G Em ≤ 6 * e)
    {H : Finset (Fin k × Fin k)} (hHG : H ⊆ G) (hHc : IsBipConnected k H)
    (hHBp : Disjoint H trBp.marks) (hHBm : Disjoint H trBm.marks)
    (hHFp : Disjoint H trFp.marks) (hHFm : Disjoint H trFm.marks)
    (C : SimpleBipCycle k) (hCp : C.InEdges (G \ trBp.marks)) (hCm : C.InEdges (G \ trBm.marks)) :
    |alt C (fun i j => Fp i j - Bp i j - Ep i j)| ≤ k * (4 * k + 3) * u + (36 * k + 12) * e := by
  classical
  have he : 0 ≤ e := by linarith [colErr_nonneg (G := G) (E := Ep)]
  -- the row-plus-column table `P = s_{F⁺} + s_{F⁻} - s_{B⁺} - s_{B⁻} + E⁺ + E⁻`
  set R : Fin k → ℝ := fun i => trFp.rowUtil i + trFm.rowUtil i - trBp.rowUtil i - trBm.rowUtil i
    with hR
  set Cc : Fin k → ℝ := fun ℓ => trFp.negCred ℓ + trFm.negCred ℓ - trBp.negCred ℓ - trBm.negCred ℓ
    with hCc
  have hP : ∀ x ∈ G, R x.1 + Cc x.2 = trFp.slack x.1 x.2 + trFm.slack x.1 x.2
      - trBp.slack x.1 x.2 - trBm.slack x.1 x.2 + Ep x.1 x.2 + Em x.1 x.2 := by
    intro x hx
    have := hsum x hx
    simp only [hR, hCc, TrialData.slack_eq]
    linarith
  -- on the common good set, `|P| ≤ 2u + |E⁺| + |E⁻|`
  have hPH : ∀ i ℓ, (i, ℓ) ∈ H → |R i + Cc ℓ| ≤ 2 * u + (colMax G Ep ℓ + colMax G Em ℓ) := by
    intro i ℓ h
    have hG := hHG h
    have a1 := trFp.slack_nonneg' hG
    have a2 := trFm.slack_nonneg' hG
    have a3 := trBp.slack_nonneg' hG
    have a4 := trBm.slack_nonneg' hG
    have b1 := trFp.slack_lt_of_mem_sdiff (trFp.mem_sdiff_of_disjoint hHG hHFp h)
    have b2 := trFm.slack_lt_of_mem_sdiff (trFm.mem_sdiff_of_disjoint hHG hHFm h)
    have b3 := trBp.slack_lt_of_mem_sdiff (trBp.mem_sdiff_of_disjoint hHG hHBp h)
    have b4 := trBm.slack_lt_of_mem_sdiff (trBm.mem_sdiff_of_disjoint hHG hHBm h)
    have c1 := abs_le_colMax (E := Ep) hG
    have c2 := abs_le_colMax (E := Em) hG
    have := hP (i, ℓ) hG
    simp only at a1 a2 a3 a4 b1 b2 b3 b4 this
    rw [this, abs_le]
    constructor <;> linarith [abs_le.1 c1, abs_le.1 c2]
  -- recovering `P` along a path of `H`: `|P| ≤ 4ku + 24e` everywhere
  have hPall : ∀ i ℓ, |R i + Cc ℓ| ≤ 4 * k * u + 24 * e := by
    intro i ℓ
    let val : Fin k ⊕ Fin k → ℝ := Sum.elim R (fun ℓ => -Cc ℓ)
    let β : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 0) (fun ℓ => colMax G Ep ℓ + colMax G Em ℓ)
    have hβ : ∀ v, 0 ≤ β v := by
      rintro (v | v)
      · simp [β]
      · exact add_nonneg (colMax_nonneg _) (colMax_nonneg _)
    have hadj : ∀ x y, (bipGraph H).Adj x y → |val x - val y| ≤ 2 * u + β x + β y := by
      rintro x y ⟨a, b, hab, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · simpa [val, β] using hPH a b hab
      · have := hPH a b hab
        simp only [val, β, Sum.elim_inl, Sum.elim_inr]
        rw [show -Cc b - R a = -(R a + Cc b) by ring, abs_neg]
        linarith
    have hreach := bipGraph_reachable (hHc.2 (.inl i) (.inr ℓ))
    have key := reachable_abs_sub_le val β (2 * u) hβ (by linarith) hadj hreach
    simp only [val, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add, Fintype.card_sum,
      Fintype.card_fin, Fintype.sum_sum_type, β, Finset.sum_const_zero, zero_add,
      Finset.sum_add_distrib] at key
    have hsE : ∑ ℓ, colMax G Ep ℓ + ∑ ℓ, colMax G Em ℓ ≤ 12 * e := by
      have := hEp; have := hEm; unfold colErr at *; linarith
    push_cast at key
    nlinarith
  -- on `C`, both new slacks are at most `(4k+2)u + 36e`
  have hsF : ∀ x, x ∈ G \ trBp.marks → x ∈ G \ trBm.marks →
      -((4 * k + 2) * u + 36 * e) ≤ trBp.slack x.1 x.2 - trFp.slack x.1 x.2 ∧
        trBp.slack x.1 x.2 - trFp.slack x.1 x.2 ≤ u := by
    intro x hx1 hx2
    have hG := (mem_sdiff.1 hx1).1
    have a1 := trFp.slack_nonneg' hG
    have a2 := trFm.slack_nonneg' hG
    have a3 := trBp.slack_nonneg' hG
    have b3 := trBp.slack_lt_of_mem_sdiff hx1
    have b4 := trBm.slack_lt_of_mem_sdiff hx2
    have c1 := abs_le_colErr (E := Ep) hG
    have c2 := abs_le_colErr (E := Em) hG
    have hPx := hPall x.1 x.2
    have := hP x hG
    rw [abs_le] at hPx c1 c2
    constructor <;> linarith
  -- the alternating sum
  have halt : alt C (fun i j => Fp i j - Bp i j - Ep i j) =
      alt C (fun i j => trBp.slack i j - trFp.slack i j - Ep i j) := by
    apply alt_eq_of_rowCol C (fun i => trFp.rowUtil i - trBp.rowUtil i)
      (fun j => trFp.negCred j - trBp.negCred j)
    intro i j
    simp only [TrialData.slack_eq]
    ring
  rw [halt]
  refine (abs_alt_le C _).trans ?_
  have hterm : ∀ t, |(trBp.slack (C.buyers t) (C.labels t) - trFp.slack (C.buyers t) (C.labels t)
        - Ep (C.buyers t) (C.labels t)) -
      (trBp.slack (C.buyers (C.next t)) (C.labels t) - trFp.slack (C.buyers (C.next t)) (C.labels t)
        - Ep (C.buyers (C.next t)) (C.labels t))| ≤
      ((4 * k + 3) * u + 36 * e) + 2 * colMax G Ep (C.labels t) := by
    intro t
    have d1 := hsF (C.fwd t) (hCp t).1 (hCm t).1
    have d2 := hsF (C.bwd t) (hCp t).2 (hCm t).2
    have e1 := abs_le_colMax (E := Ep) (mem_sdiff.1 (hCp t).1).1
    have e2 := abs_le_colMax (E := Ep) (mem_sdiff.1 (hCp t).2).1
    simp only [SimpleBipCycle.fwd, SimpleBipCycle.bwd] at d1 d2 e1 e2
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith
  refine (Finset.sum_le_sum (fun t _ => hterm t)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  have hlen : (C.len : ℝ) ≤ k := by exact_mod_cast C.len_le
  have hcol := sum_colMax_comp_le (G := G) (E := Ep) C.labels C.labels_inj
  have hX : 0 ≤ (4 * (k : ℝ) + 3) * u + 36 * e := by positivity
  nlinarith

/-- **Lemma 2.** If `G` carries a good weight (Lemma 1), all four trials fail, and
`F⁺ + F⁻ = B⁺ + B⁻ + E⁺ + E⁻` on `G` with `∑_ℓ max_{i : iℓ ∈ G} |E^±_{iℓ}| ≤ 6e`, then every
simple cycle `C` in `G` avoiding the marks of `B⁺` and `B⁻` satisfies
`|alt_C (F⁺ - B⁺ - E⁺)| ≤ k(4k+3)u + (36k+12)e`. -/
theorem lemma2_four_trials (hw : GoodWeightHyp k G w) {u e : ℝ} (hu : 0 ≤ u)
    {Bp Bm Fp Fm Ep Em : Fin k → Fin k → ℝ}
    (trBp : TrialData k G Bp u) (trBm : TrialData k G Bm u)
    (trFp : TrialData k G Fp u) (trFm : TrialData k G Fm u)
    (hBp : ¬ trBp.Succeeds w) (hBm : ¬ trBm.Succeeds w)
    (hFp : ¬ trFp.Succeeds w) (hFm : ¬ trFm.Succeeds w)
    (hsum : ∀ x ∈ G, Fp x.1 x.2 + Fm x.1 x.2 = Bp x.1 x.2 + Bm x.1 x.2 + Ep x.1 x.2 + Em x.1 x.2)
    (hEp : colErr G Ep ≤ 6 * e) (hEm : colErr G Em ≤ 6 * e)
    (C : SimpleBipCycle k) (hCp : C.InEdges (G \ trBp.marks)) (hCm : C.InEdges (G \ trBm.marks)) :
    |alt C (fun i j => Fp i j - Bp i j - Ep i j)| ≤ k * (4 * k + 3) * u + (36 * k + 12) * e := by
  obtain ⟨H, hHG, hHgood, h₁, h₂, h₃, h₄⟩ := exists_good_avoiding_four hw _ _ _ _
    (not_le.1 hBp) (not_le.1 hBm) (not_le.1 hFp) (not_le.1 hFm)
  exact lemma2_of_common_connected hu trBp trBm trFp trFm hsum hEp hEm hHG hHgood.1
    h₁ h₂ h₃ h₄ C hCp hCm

end Lemma2


/-! ## Section 3.1: the cycle of a good set for a range-`g` vector -/

section Cycles

variable {k : ℕ}

/-- Column `ℓ`'s contribution `a_ℓ` to `alt_C` of the table with entry `y_i` in every column of
row `i`. -/
def colContrib (C : SimpleBipCycle k) (y : Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  ∑ t, if C.labels t = ℓ then y (C.buyers t) - y (C.buyers (C.next t)) else 0

/-- The table adding `δ` to column `a` and `-δ` to column `b`. -/
def colTransfer (a b : Fin k) (δ : Fin k → ℝ) : Fin k → Fin k → ℝ :=
  fun i ℓ => (if ℓ = a then δ i else 0) - (if ℓ = b then δ i else 0)

lemma sum_colContrib (C : SimpleBipCycle k) (y : Fin k → ℝ) : ∑ ℓ, colContrib C y ℓ = 0 := by
  unfold colContrib
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have := alt_rowCol C y (fun _ => 0)
  simpa [alt] using this

lemma alt_colTransfer (C : SimpleBipCycle k) (a b : Fin k) (δ : Fin k → ℝ) :
    alt C (colTransfer a b δ) = colContrib C δ a - colContrib C δ b := by
  unfold alt colTransfer colContrib
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs <;> ring

lemma bipAdj_inl {E : Finset (Fin k × Fin k)} {a : Fin k} {v : Fin k ⊕ Fin k}
    (h : bipAdj E (.inl a) v) : ∃ j, v = .inr j ∧ (a, j) ∈ E := by
  obtain ⟨i, j, hij, (⟨h1, rfl⟩ | ⟨h1, -⟩)⟩ := h
  · cases h1
    exact ⟨j, rfl, hij⟩
  · cases h1

lemma bipAdj_inr {E : Finset (Fin k × Fin k)} {b : Fin k} {v : Fin k ⊕ Fin k}
    (h : bipAdj E (.inr b) v) : ∃ i, v = .inl i ∧ (i, b) ∈ E := by
  obtain ⟨i, j, hij, (⟨h1, -⟩ | ⟨h1, rfl⟩)⟩ := h
  · cases h1
  · cases h1
    exact ⟨i, rfl, hij⟩

/-- A walk from a buyer alternates: even steps are buyers and odd steps are labels. -/
lemma walk_side {E : Finset (Fin k × Fin k)} {x : Fin k} {v : Fin k ⊕ Fin k}
    (p : (bipGraph E).Walk (.inl x) v) (n : ℕ) (hn : n ≤ p.length) :
    (Even n → ∃ a, p.getVert n = .inl a) ∧ (¬ Even n → ∃ b, p.getVert n = .inr b) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨x, p.getVert_zero⟩, fun h => absurd ⟨0, rfl⟩ h⟩
  | succ n ih =>
    have hadj := p.adj_getVert_succ (show n < p.length by omega)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    by_cases hev : Even n
    · obtain ⟨a, ha⟩ := ih1 hev
      rw [ha] at hadj
      obtain ⟨j, hj, -⟩ := bipAdj_inl hadj
      exact ⟨fun h => absurd hev (Nat.even_add_one.1 h), fun _ => ⟨j, hj⟩⟩
    · obtain ⟨b, hb⟩ := ih2 hev
      rw [hb] at hadj
      obtain ⟨i, hi, -⟩ := bipAdj_inr hadj
      exact ⟨fun _ => ⟨i, hi⟩, fun h => absurd (Nat.even_add_one.2 hev) h⟩

/-- A simple bipartite path `c₀ m₀ c₁ m₁ ⋯ m_{r-1} c_r` in `E` from buyer `x` to buyer `y`. -/
structure BipPath (k : ℕ) (E : Finset (Fin k × Fin k)) (x y : Fin k) where
  r : ℕ
  c : Fin (r + 1) → Fin k
  m : Fin r → Fin k
  c_inj : Function.Injective c
  m_inj : Function.Injective m
  c_zero : c 0 = x
  c_last : c (Fin.last r) = y
  edge_left : ∀ t : Fin r, (c t.castSucc, m t) ∈ E
  edge_right : ∀ t : Fin r, (c t.succ, m t) ∈ E

/-- Connected buyers are joined by a simple bipartite path. -/
theorem exists_bipPath {E : Finset (Fin k × Fin k)} {x y : Fin k}
    (h : (bipGraph E).Reachable (.inl x) (.inl y)) : Nonempty (BipPath k E x y) := by
  classical
  obtain ⟨p₀⟩ := h
  set p := p₀.bypass with hpdef
  have hp : p.IsPath := p₀.bypass_isPath
  have hev : Even p.length := by
    by_contra hne
    obtain ⟨b, hb⟩ := (walk_side p p.length le_rfl).2 hne
    rw [p.getVert_length] at hb
    cases hb
  obtain ⟨r, hr⟩ := hev
  let f : Fin k ⊕ Fin k → Fin k := Sum.elim id id
  have hc : ∀ t ≤ r, p.getVert (2 * t) = .inl (f (p.getVert (2 * t))) := by
    intro t ht
    obtain ⟨a, ha⟩ := (walk_side p (2 * t) (by omega)).1 (even_two_mul t)
    rw [ha]
    rfl
  have hm : ∀ t < r, p.getVert (2 * t + 1) = .inr (f (p.getVert (2 * t + 1))) := by
    intro t ht
    obtain ⟨b, hb⟩ := (walk_side p (2 * t + 1) (by omega)).2
      (Nat.not_even_iff_odd.2 (odd_two_mul_add_one t))
    rw [hb]
    rfl
  have hinj : ∀ a b : ℕ, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b :=
    fun a b ha hb hab => hp.getVert_injOn (show a ≤ p.length from ha) (show b ≤ p.length from hb) hab
  let cf : Fin (r + 1) → Fin k := fun t => f (p.getVert (2 * (t : ℕ)))
  let mf : Fin r → Fin k := fun t => f (p.getVert (2 * (t : ℕ) + 1))
  refine ⟨⟨r, cf, mf, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t t' htt
    have h1 := hc t (by omega)
    have h2 := hc t' (by omega)
    have : p.getVert (2 * (t : ℕ)) = p.getVert (2 * (t' : ℕ)) := by
      rw [h1, h2]
      simp only [cf] at htt
      rw [htt]
    have := hinj _ _ (by omega) (by omega) this
    ext
    omega
  · intro t t' htt
    have h1 := hm t t.isLt
    have h2 := hm t' t'.isLt
    have : p.getVert (2 * (t : ℕ) + 1) = p.getVert (2 * (t' : ℕ) + 1) := by
      rw [h1, h2]
      simp only [mf] at htt
      rw [htt]
    have := hinj _ _ (by omega) (by omega) this
    ext
    omega
  · simp [cf, f, p.getVert_zero]
  · simp only [cf, Fin.val_last]
    rw [show 2 * r = p.length by omega, p.getVert_length]
    rfl
  · intro t
    have hadj := p.adj_getVert_succ (show 2 * (t : ℕ) < p.length by omega)
    rw [hc t (by omega), hm t t.isLt] at hadj
    obtain ⟨j, hj, hmem⟩ := bipAdj_inl hadj
    simp only [Sum.inr.injEq] at hj
    simpa [cf, mf, hj] using hmem
  · intro t
    have hadj := p.adj_getVert_succ (show 2 * (t : ℕ) + 1 < p.length by omega)
    have e1 : 2 * (t : ℕ) + 1 + 1 = 2 * ((t.succ : Fin (r + 1)) : ℕ) := by
      rw [Fin.val_succ]
      ring
    rw [hm t t.isLt, e1, hc t.succ (by rw [Fin.val_succ]; omega)] at hadj
    obtain ⟨i, hi, hmem⟩ := bipAdj_inr hadj
    simp only [Sum.inl.injEq] at hi
    simpa [cf, mf, hi] using hmem

/-- Telescoping along a path. -/
lemma sum_castSucc_sub_succ {r : ℕ} (f : Fin (r + 1) → ℝ) :
    ∑ t : Fin r, (f t.castSucc - f t.succ) = f 0 - f (Fin.last r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun t => f t.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this, Fin.castSucc_zero, Fin.succ_last]
    ring

lemma snoc_injective {n : ℕ} {m : Fin n → Fin k} (hm : Function.Injective m) {j : Fin k}
    (hj : ∀ s, m s ≠ j) : Function.Injective (Fin.snoc (α := fun _ => Fin k) m j) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hj b)
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (hj a)
    | cast b => simp only [Fin.snoc_castSucc] at hab; rw [hm hab]

lemma next_castSucc {n : ℕ} (s : Fin n) : finRotate (n + 1) s.castSucc = s.succ := by
  ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last s).ne]
  simp

/-- **Section 3.1.** In a good set, a vector of range at least `g > 0` is visible on a simple
cycle: some column contributes at least `g/(k-1)` to the alternating sum. -/
theorem exists_cycle_of_good {H : Finset (Fin k × Fin k)} (hH : IsGoodFinset k H)
    (y : Fin k → ℝ) {g : ℝ} (hg : 0 < g) {i₁ i₂ : Fin k} (hi : g ≤ y i₁ - y i₂) :
    ∃ C : SimpleBipCycle k, C.InEdges H ∧ ∃ j, g / ((k : ℝ) - 1) ≤ colContrib C y j := by
  classical
  -- a simple path between the extreme buyers
  obtain ⟨P⟩ := exists_bipPath (bipGraph_reachable (hH.1.2 (.inl i₁) (.inl i₂)))
  have hrk : P.r + 1 ≤ k := by simpa using Fintype.card_le_of_injective P.c P.c_inj
  have hr1 : 1 ≤ P.r := by
    by_contra h0
    have h0 : P.r = 0 := by omega
    have e0 : (0 : Fin (P.r + 1)) = Fin.last P.r := by ext; simp [h0]
    have : i₂ = i₁ := by
      have := P.c_zero
      rwa [e0, P.c_last] at this
    subst this
    linarith
  -- two consecutive buyers on it differ by at least `g/(k-1)`
  have htel := sum_castSucc_sub_succ (fun t => y (P.c t))
  rw [P.c_zero, P.c_last] at htel
  have hrpos : (0 : ℝ) < P.r := by exact_mod_cast hr1
  obtain ⟨t, ht⟩ : ∃ t : Fin P.r, g / P.r ≤ y (P.c t.castSucc) - y (P.c t.succ) := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (Fin P.r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun t _ => hcon t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hrpos.ne'] at this
    linarith
  have hk1 : (P.r : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((P.r + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hrk
    push_cast at this
    linarith
  have hgk : g / ((k : ℝ) - 1) ≤ g / P.r := div_le_div_of_nonneg_left hg.le hrpos hk1
  set b := P.c t.castSucc with hb
  set b' := P.c t.succ with hb'
  set j := P.m t with hj
  have hbj : (b, j) ∈ H := P.edge_left t
  have hb'j : (b', j) ∈ H := P.edge_right t
  have hdiff : g / ((k : ℝ) - 1) ≤ y b - y b' := hgk.trans ht
  have hgk0 : 0 < g / ((k : ℝ) - 1) := div_pos hg (by linarith)
  have hbb' : b ≠ b' := by
    intro h
    rw [h] at hdiff
    linarith
  -- a simple path from `b'` back to `b` avoiding label `j`
  obtain ⟨Q⟩ := exists_bipPath (bipGraph_reachable
    (hH.2 j (.inl b') (.inl b) (by simp) (by simp)))
  have hQj : ∀ s, Q.m s ≠ j := fun s => (mem_filter.1 (Q.edge_left s)).2
  have hQ1 : 1 ≤ Q.r := by
    by_contra h0
    have h0 : Q.r = 0 := by omega
    have e0 : (0 : Fin (Q.r + 1)) = Fin.last Q.r := by ext; simp [h0]
    apply hbb'
    have := Q.c_zero
    rwa [e0, Q.c_last] at this
  -- the two incidences at `j` close a simple cycle
  let C : SimpleBipCycle k :=
    { len := Q.r + 1
      two_le := by omega
      buyers := Q.c
      labels := Fin.snoc (α := fun _ => Fin k) Q.m j
      buyers_inj := Q.c_inj
      labels_inj := snoc_injective Q.m_inj hQj }
  have hnext : ∀ t, C.next t = finRotate (Q.r + 1) t := fun _ => rfl
  refine ⟨C, ?_, j, ?_⟩
  · intro t
    simp only [SimpleBipCycle.fwd, SimpleBipCycle.bwd, hnext]
    induction t using Fin.lastCases with
    | last =>
      simp only [C, Fin.snoc_last, finRotate_last, Q.c_last, Q.c_zero]
      exact ⟨hbj, hb'j⟩
    | cast s =>
      simp only [C, Fin.snoc_castSucc, next_castSucc]
      exact ⟨(mem_filter.1 (Q.edge_left s)).1, (mem_filter.1 (Q.edge_right s)).1⟩
  · unfold colContrib
    simp only [hnext]
    rw [Fin.sum_univ_castSucc]
    simp only [C, Fin.snoc_castSucc, Fin.snoc_last, hQj, ite_false, Finset.sum_const_zero,
      zero_add, ite_true, finRotate_last, Q.c_last, Q.c_zero]
    exact hdiff

/-- With column contributions summing to zero, some other column has the opposite weak sign. -/
lemma exists_opposite_col (C : SimpleBipCycle k) (y : Fin k → ℝ) {j : Fin k}
    (hj : 0 < colContrib C y j) : ∃ ℓ, ℓ ≠ j ∧ colContrib C y ℓ ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h0 := sum_colContrib C y
  rw [← Finset.add_sum_erase _ _ (mem_univ j)] at h0
  have : 0 ≤ ∑ ℓ ∈ univ.erase j, colContrib C y ℓ :=
    Finset.sum_nonneg (fun ℓ hℓ => (hcon ℓ (ne_of_mem_erase hℓ)).le)
  linarith

end Cycles


/-! ## Column errors of transfers -/

section Transfers

variable {k : ℕ} {G : Finset (Fin k × Fin k)}

lemma colMax_le {E : Fin k → Fin k → ℝ} {ℓ : Fin k} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, (i, ℓ) ∈ G → |E i ℓ| ≤ M) : colMax G E ℓ ≤ M := by
  unfold colMax
  have : (G.filter (fun e => e.2 = ℓ)).sup (fun e => ‖E e.1 e.2‖₊) ≤ M.toNNReal := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨hxG, hx2⟩ := mem_filter.1 hx
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnNorm, Real.norm_eq_abs, hx2]
    exact h x.1 (by rw [← hx2]; exact hxG)
  calc _ ≤ ((M.toNNReal : NNReal) : ℝ) := NNReal.coe_le_coe.2 this
    _ = M := Real.coe_toNNReal M hM

@[simp] lemma colErr_zero : colErr G (fun _ _ => 0) = 0 := by
  refine le_antisymm ?_ colErr_nonneg
  unfold colErr
  exact (Finset.sum_le_sum (fun ℓ _ => colMax_le le_rfl (fun i _ => by simp))).trans
    (by simp)

lemma colErr_add_le (E₁ E₂ : Fin k → Fin k → ℝ) :
    colErr G (fun i ℓ => E₁ i ℓ + E₂ i ℓ) ≤ colErr G E₁ + colErr G E₂ := by
  unfold colErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ℓ _ => colMax_le
    (add_nonneg (colMax_nonneg ℓ) (colMax_nonneg ℓ)) (fun i hi => ?_))
  exact (abs_add_le _ _).trans (add_le_add (abs_le_colMax hi) (abs_le_colMax hi))

/-- A transfer of `δ` between two columns, with `|δ| ≤ e` in each row, costs at most `2e`. -/
lemma colErr_colTransfer_le (a b : Fin k) (δ : Fin k → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hδ : ∀ i, |δ i| ≤ e) : colErr G (colTransfer a b δ) ≤ 2 * e := by
  unfold colErr
  have hcol : ∀ ℓ, colMax G (colTransfer a b δ) ℓ ≤
      (if ℓ = a then e else 0) + (if ℓ = b then e else 0) := by
    intro ℓ
    refine colMax_le (by positivity) (fun i _ => ?_)
    unfold colTransfer
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp [hδ i]
  refine (Finset.sum_le_sum (fun ℓ _ => hcol ℓ)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
  ring

end Transfers

/-! ## Proposition 1: one pair -/

section Prop1

variable {k : ℕ} {G : Finset (Fin k × Fin k)} {w : Finset (Fin k × Fin k) → ℝ}

/-- The cycle bound of Eq. (1) is below `g/(k-1)` at `u ≤ g/(128k³)` and `e ≤ g/(80k²)`. -/
lemma contrast_lt_of_params (hk : 2 ≤ k) {g u e : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (hug : u ≤ g / (128 * (k : ℝ) ^ 3)) (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2)) :
    ((k : ℝ) - 1) * (k * (4 * k + 3) * u + (36 * k + 12) * e) < g := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK3 : 0 < 128 * (k : ℝ) ^ 3 := by positivity
  have hK2 : 0 < 80 * (k : ℝ) ^ 2 := by positivity
  have h3 : u * (128 * (k : ℝ) ^ 3) ≤ g := (le_div_iff₀ hK3).1 hug
  have h4 : e * (80 * (k : ℝ) ^ 2) ≤ g := (le_div_iff₀ hK2).1 heg
  have h1 : ((k : ℝ) - 1) * (k * (4 * k + 3) * u) ≤ 4 * (k : ℝ) ^ 3 * u := by
    have : 0 ≤ ((k : ℝ) ^ 2 + 3 * k) * u := mul_nonneg (by positivity) hu
    nlinarith
  have h2 : ((k : ℝ) - 1) * ((36 * k + 12) * e) ≤ 36 * (k : ℝ) ^ 2 * e := by
    have : 0 ≤ (24 * (k : ℝ) + 12) * e := mul_nonneg (by positivity) he
    nlinarith
  nlinarith

/-- **Proposition 1 (One pair).** Let `z` have range at least `g > 0`, and for each pair of
distinct labels `j ≠ ℓ` let the two exchanged tables be `F^±_{jℓ} = B ± V_{jℓ} + E^±_{jℓ}` on `G`,
where `V_{jℓ}` adds `z` to column `j` and `-z` to column `ℓ`, and the errors have column sums at
most `6e`. At threshold `0 < u ≤ g/(128k³)` with `0 ≤ e ≤ g/(80k²)`, the baseline trial or one of
the `2k(k-1)` exchanged trials succeeds. -/
theorem prop1_one_pair (hk : 2 ≤ k) (hw : GoodWeightHyp k G w)
    {z : Fin k → ℝ} {g u e : ℝ} (hg : 0 < g) (hz : ∃ i₁ i₂, g ≤ z i₁ - z i₂)
    (hu : 0 < u) (hug : u ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    {B : Fin k → Fin k → ℝ} (trB : TrialData k G B u)
    {Fpos Fneg Epos Eneg : Fin k → Fin k → Fin k → Fin k → ℝ}
    (trFp : ∀ j ℓ, j ≠ ℓ → TrialData k G (Fpos j ℓ) u)
    (trFm : ∀ j ℓ, j ≠ ℓ → TrialData k G (Fneg j ℓ) u)
    (hFp : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G,
      Fpos j ℓ x.1 x.2 = B x.1 x.2 + colTransfer j ℓ z x.1 x.2 + Epos j ℓ x.1 x.2)
    (hFm : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G,
      Fneg j ℓ x.1 x.2 = B x.1 x.2 - colTransfer j ℓ z x.1 x.2 + Eneg j ℓ x.1 x.2)
    (hEp : ∀ j ℓ, j ≠ ℓ → colErr G (Epos j ℓ) ≤ 6 * e)
    (hEm : ∀ j ℓ, j ≠ ℓ → colErr G (Eneg j ℓ) ≤ 6 * e) :
    trB.Succeeds w ∨
      ∃ j ℓ, ∃ h : j ≠ ℓ, (trFp j ℓ h).Succeeds w ∨ (trFm j ℓ h).Succeeds w := by
  classical
  by_cases hB : trB.Succeeds w
  · exact Or.inl hB
  right
  by_contra hcon
  push Not at hcon
  -- the baseline fails, so some good set survives it
  obtain ⟨H, hHG, hHgood, hH⟩ := exists_good_avoiding (Finset.univ : Finset (Fin 1)) (by simp)
    hw (fun _ => trB.marks) (fun _ _ => not_le.1 hB)
  have hHB : Disjoint H trB.marks := hH 0 (mem_univ _)
  -- its cycle for `z`, and a column `ℓ` of opposite weak sign to `j`
  obtain ⟨i₁, i₂, hi⟩ := hz
  obtain ⟨C, hCH, j, hj⟩ := exists_cycle_of_good hHgood z hg hi
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hgk : 0 < g / ((k : ℝ) - 1) := div_pos hg (by linarith)
  obtain ⟨ℓ, hℓj, hℓ⟩ := exists_opposite_col C z (hgk.trans_le hj)
  have hjℓ : j ≠ ℓ := hℓj.symm
  have hCB : C.InEdges (G \ trB.marks) := hCH.mono (Finset.subset_sdiff.2 ⟨hHG, hHB⟩)
  -- if both exchanged trials fail, Lemma 2 bounds the alternating sum of `V`
  obtain ⟨hFp', hFm'⟩ := hcon j ℓ hjℓ
  have hL2 := lemma2_four_trials hw hu.le trB trB (trFp j ℓ hjℓ) (trFm j ℓ hjℓ) hB hB hFp' hFm'
    (fun x hx => by rw [hFp j ℓ hjℓ x hx, hFm j ℓ hjℓ x hx]; ring)
    (hEp j ℓ hjℓ) (hEm j ℓ hjℓ) C hCB hCB
  have hV : alt C (fun i j' => Fpos j ℓ i j' - B i j' - Epos j ℓ i j') =
      alt C (colTransfer j ℓ z) :=
    alt_congr C (hCB.mono sdiff_subset) (fun x hx => by rw [hFp j ℓ hjℓ x hx]; ring)
  rw [hV, alt_colTransfer] at hL2
  have hge : g / ((k : ℝ) - 1) ≤ colContrib C z j - colContrib C z ℓ := by linarith
  have hlt := contrast_lt_of_params hk hg hu.le hug he heg
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hk1] at hge
  have := (le_abs_self _).trans hL2
  nlinarith

end Prop1

/-! ## The physical swap model behind the `6e` error bound of Proposition 1 -/

section Physical

variable {k : ℕ} {ι : Type*}

/-- The table of a placement `σ` of whole pieces: label `ℓ` holds piece `σ ℓ`, and buyer `i`
scores it `back i ℓ + val i (σ ℓ)`. -/
def placeTable (back : Fin k → Fin k → ℝ) (val : Fin k → ι → ℝ) (σ : Fin k → ι) :
    Fin k → Fin k → ℝ :=
  fun i ℓ => back i ℓ + val i (σ ℓ)

/-- With parents `σ₁ j` at `j` and `σ₁ ℓ` at `ℓ`, containing subpieces of values `w₁` and `w₂`,
exchange the two subpieces, then keep the resulting parents in place (`inter = false`) or
interchange them (`inter = true`). -/
def exchTable (back : Fin k → Fin k → ℝ) (val : Fin k → ι → ℝ) (σ₁ : Fin k → ι) (j ℓ : Fin k)
    (w₁ w₂ : Fin k → ℝ) (inter : Bool) : Fin k → Fin k → ℝ :=
  fun i ℓ' => back i ℓ' +
    if ℓ' = j then
      (if inter then val i (σ₁ ℓ) - w₂ i + w₁ i else val i (σ₁ j) - w₁ i + w₂ i)
    else if ℓ' = ℓ then
      (if inter then val i (σ₁ j) - w₁ i + w₂ i else val i (σ₁ ℓ) - w₂ i + w₁ i)
    else val i (σ₁ ℓ')

/-- The placement after swapping the pieces at `a₁, b₁` and then those at `a₂, b₂`. -/
def twoSwaps (σ : Fin k → ι) (a₁ b₁ a₂ b₂ : Fin k) : Fin k → ι :=
  fun x => σ (Equiv.swap a₁ b₁ (Equiv.swap a₂ b₂ x))

/-- Swapping the pieces at two labels is a transfer between their columns. -/
lemma placeTable_swap (back : Fin k → Fin k → ℝ) (val : Fin k → ι → ℝ) (σ : Fin k → ι)
    (a b : Fin k) (i ℓ : Fin k) :
    placeTable back val (fun x => σ (Equiv.swap a b x)) i ℓ =
      placeTable back val σ i ℓ + colTransfer a b (fun i => val i (σ b) - val i (σ a)) i ℓ := by
  unfold placeTable colTransfer
  by_cases hab : a = b
  · subst hab
    simp
  by_cases ha : ℓ = a
  · subst ha
    simp [hab]
  by_cases hb : ℓ = b
  · subst hb
    simp [Ne.symm hab]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

/-- **The `6e` error bound of Proposition 1.** Move the parents to `j ≠ ℓ` by two swaps of whole
parents, where all parents used have value diameter at most `e` in each row. Then the kept
exchange is `B + V + E⁺` and the interchanged one is `B - V + E⁻`, where `V` adds
`z = w₂ - w₁` to column `j` and `-z` to column `ℓ`, and the column errors are at most `4e` and
`6e`. -/
theorem physical_swap_errors (G : Finset (Fin k × Fin k)) (back : Fin k → Fin k → ℝ)
    (val : Fin k → ι → ℝ) (Par : Set ι) {e : ℝ}
    (hdiam : ∀ i, ∀ p ∈ Par, ∀ p' ∈ Par, |val i p - val i p'| ≤ e)
    (σ : Fin k → ι) (a₁ b₁ a₂ b₂ : Fin k) (hpar : ∀ x, x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ → σ x ∈ Par)
    {j ℓ : Fin k} (hjℓ : j ≠ ℓ)
    (hj : twoSwaps σ a₁ b₁ a₂ b₂ j ∈ Par) (hℓ : twoSwaps σ a₁ b₁ a₂ b₂ ℓ ∈ Par)
    (w₁ w₂ : Fin k → ℝ) :
    let σ₁ : Fin k → ι := twoSwaps σ a₁ b₁ a₂ b₂
    let Epos : Fin k → Fin k → ℝ := fun i x => val i (σ₁ x) - val i (σ x)
    let Eneg : Fin k → Fin k → ℝ := fun i x =>
      Epos i x + colTransfer j ℓ (fun i => val i (σ₁ ℓ) - val i (σ₁ j)) i x
    (∀ i x, exchTable back val σ₁ j ℓ w₁ w₂ false i x =
      placeTable back val σ i x + colTransfer j ℓ (fun i => w₂ i - w₁ i) i x + Epos i x) ∧
    (∀ i x, exchTable back val σ₁ j ℓ w₁ w₂ true i x =
      placeTable back val σ i x - colTransfer j ℓ (fun i => w₂ i - w₁ i) i x + Eneg i x) ∧
    colErr G Epos ≤ 4 * e ∧ colErr G Eneg ≤ 6 * e := by
  intro σ₁ Epos Eneg
  have he : 0 ≤ e := by
    have := hdiam j _ hj _ hj
    simpa using this
  -- each of the two swaps is a transfer of a parent-value difference
  have hpos : colErr G Epos ≤ 4 * e := by
    have hdecomp : ∀ i x, Epos i x =
        colTransfer a₁ b₁ (fun i => val i (σ b₁) - val i (σ a₁)) i x +
        colTransfer a₂ b₂ (fun i => val i (σ (Equiv.swap a₁ b₁ b₂)) -
          val i (σ (Equiv.swap a₁ b₁ a₂))) i x := by
      intro i x
      have h1 := placeTable_swap (fun _ _ => 0) val σ a₁ b₁ i (Equiv.swap a₂ b₂ x)
      have h2 := placeTable_swap (fun _ _ => 0) val (fun y => σ (Equiv.swap a₁ b₁ y)) a₂ b₂ i x
      have h3 := placeTable_swap (fun _ _ => 0) val σ a₁ b₁ i x
      simp only [placeTable] at h1 h2 h3
      simp only [Epos, σ₁, twoSwaps]
      linarith
    have hS : ∀ x, x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ →
        σ (Equiv.swap a₁ b₁ x) ∈ Par := by
      intro x hx
      apply hpar
      rcases hx with rfl | rfl | rfl | rfl <;> simp [Equiv.swap_apply_def] <;> split_ifs <;> simp_all
    calc colErr G Epos = colErr G (fun i x =>
          colTransfer a₁ b₁ (fun i => val i (σ b₁) - val i (σ a₁)) i x +
          colTransfer a₂ b₂ (fun i => val i (σ (Equiv.swap a₁ b₁ b₂)) -
            val i (σ (Equiv.swap a₁ b₁ a₂))) i x) := by
          congr 1; funext i x; exact hdecomp i x
      _ ≤ 2 * e + 2 * e := (colErr_add_le _ _).trans (add_le_add
          (colErr_colTransfer_le _ _ _ he (fun i => hdiam i _ (hpar _ (by simp)) _
            (hpar _ (by simp))))
          (colErr_colTransfer_le _ _ _ he (fun i => hdiam i _ (hS _ (by simp)) _
            (hS _ (by simp)))))
      _ = 4 * e := by ring
  refine ⟨fun i x => ?_, fun i x => ?_, hpos, ?_⟩
  · simp only [exchTable, placeTable, colTransfer, Epos]
    by_cases h1 : x = j
    · subst h1
      simp [hjℓ]
      ring
    by_cases h2 : x = ℓ
    · subst h2
      simp [Ne.symm hjℓ]
      ring
    simp [h1, h2]
  · simp only [exchTable, placeTable, colTransfer, Eneg, Epos]
    by_cases h1 : x = j
    · subst h1
      simp [hjℓ]
      ring
    by_cases h2 : x = ℓ
    · subst h2
      simp [Ne.symm hjℓ]
      ring
    simp [h1, h2]
  -- in the opposite orientation, the two whole-parent values also switch columns: `2e` more
  · calc colErr G Eneg ≤ colErr G Epos +
          colErr G (colTransfer j ℓ (fun i => val i (σ₁ ℓ) - val i (σ₁ j))) :=
          colErr_add_le _ _
      _ ≤ 4 * e + 2 * e :=
          add_le_add hpos (colErr_colTransfer_le _ _ _ he (fun i => hdiam i _ hℓ _ hj))
      _ = 6 * e := by ring

/-- **Proposition 1 in the swap model.** For each pair `j ≠ ℓ` of distinct labels, the two swaps
`(a₁, b₁)` and `(a₂, b₂)` of whole parents bring the two parents to `j` and `ℓ`, all parents used
have value diameter at most `e ≤ g/(80k²)` in each row, and the subpieces have values `w₁, w₂`
whose difference has range at least `g`. Then the baseline or a placement exchanging the two
subpieces, kept or interchanged, succeeds at threshold `0 < u ≤ g/(128k³)`. -/
theorem prop1_one_pair_physical {G : Finset (Fin k × Fin k)} {w : Finset (Fin k × Fin k) → ℝ}
    (hk : 2 ≤ k) (hw : GoodWeightHyp k G w)
    (back : Fin k → Fin k → ℝ) (val : Fin k → ι → ℝ) (Par : Set ι) (σ : Fin k → ι)
    (w₁ w₂ : Fin k → ℝ) {g u e : ℝ} (hg : 0 < g)
    (hz : ∃ i₁ i₂, g ≤ (w₂ i₁ - w₁ i₁) - (w₂ i₂ - w₁ i₂))
    (hu : 0 < u) (hug : u ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    (hdiam : ∀ i, ∀ p ∈ Par, ∀ p' ∈ Par, |val i p - val i p'| ≤ e)
    (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k)
    (hpar : ∀ j ℓ, j ≠ ℓ → ∀ x, x = a₁ j ℓ ∨ x = b₁ j ℓ ∨ x = a₂ j ℓ ∨ x = b₂ j ℓ → σ x ∈ Par)
    (hj : ∀ j ℓ, j ≠ ℓ → twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) j ∈ Par)
    (hℓ : ∀ j ℓ, j ≠ ℓ → twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) ℓ ∈ Par)
    (trB : TrialData k G (placeTable back val σ) u)
    (trF : ∀ j ℓ, j ≠ ℓ → ∀ inter : Bool, TrialData k G
      (exchTable back val (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ)) j ℓ w₁ w₂ inter) u) :
    trB.Succeeds w ∨ ∃ j ℓ, ∃ h : j ≠ ℓ, ∃ inter : Bool, (trF j ℓ h inter).Succeeds w := by
  have key := fun j ℓ (h : j ≠ ℓ) => physical_swap_errors G back val Par hdiam σ (a₁ j ℓ)
    (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) (hpar j ℓ h) h (hj j ℓ h) (hℓ j ℓ h) w₁ w₂
  rcases prop1_one_pair (z := fun i => w₂ i - w₁ i)
      (Fpos := fun j ℓ => exchTable back val (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ))
        j ℓ w₁ w₂ false)
      (Fneg := fun j ℓ => exchTable back val (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ))
        j ℓ w₁ w₂ true)
      (Epos := fun j ℓ i x => val i (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) x) -
        val i (σ x))
      (Eneg := fun j ℓ i x => (val i (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) x) -
          val i (σ x)) +
        colTransfer j ℓ (fun i => val i (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) ℓ) -
          val i (twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) j)) i x)
      hk hw hg hz hu hug he heg trB (fun j ℓ h => trF j ℓ h false) (fun j ℓ h => trF j ℓ h true)
      (fun j ℓ h x _ => (key j ℓ h).1 x.1 x.2) (fun j ℓ h x _ => (key j ℓ h).2.1 x.1 x.2)
      (fun j ℓ h => (key j ℓ h).2.2.1.trans (by linarith)) (fun j ℓ h => (key j ℓ h).2.2.2)
    with hB | ⟨j, ℓ, h, hF | hF⟩
  · exact Or.inl hB
  · exact Or.inr ⟨j, ℓ, h, false, hF⟩
  · exact Or.inr ⟨j, ℓ, h, true, hF⟩

end Physical


/-! ## Proposition 2: several pairs -/

/-! ### A prime `q ∈ [k, 2k)` by Bertrand's postulate -/

lemma exists_bertrand (k : ℕ) (hk : 2 ≤ k) : ∃ q, Nat.Prime q ∧ k ≤ q ∧ q < 2 * k := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (k - 1) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- The least prime `q` with `k ≤ q < 2k`, found by trial division. -/
def bertrandPrime (k : ℕ) (hk : 2 ≤ k) : ℕ := Nat.find (exists_bertrand k hk)

theorem bertrandPrime_spec (k : ℕ) (hk : 2 ≤ k) :
    Nat.Prime (bertrandPrime k hk) ∧ k ≤ bertrandPrime k hk ∧ bertrandPrime k hk < 2 * k :=
  Nat.find_spec (exists_bertrand k hk)

/-! ### Completing an affine map modulo `q` to a permutation of the positions -/

section Affine

variable {q : ℕ} [hq : Fact q.Prime]

/-- The affine map `x ↦ a x + b` of `ZMod q`. -/
def affMap (a b : ZMod q) (x : ZMod q) : ZMod q := a * x + b

/-- The slope `a mod q`, replaced by `1` when it vanishes. -/
def affSlope (q : ℕ) (a : ℕ) : ZMod q := if (a : ZMod q) = 0 then 1 else (a : ZMod q)

lemma affSlope_ne_zero (a : ℕ) : affSlope q a ≠ 0 := by
  unfold affSlope
  split_ifs with h
  · exact one_ne_zero
  · exact h

lemma affMap_injective {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) :
    Function.Injective (affMap a b) := by
  intro x y h
  simp only [affMap, add_left_inj] at h
  exact mul_left_cancel₀ ha h

lemma exists_iterate_affMap_eq {a : ZMod q} (ha : a ≠ 0) (b x : ZMod q) :
    ∃ n, 1 ≤ n ∧ (affMap a b)^[n] x = x := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hinj := affMap_injective ha b
  let τ : Equiv.Perm (ZMod q) :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
  have h1 : (τ ^ orderOf τ) x = x := by rw [pow_orderOf_eq_one]; rfl
  rw [Equiv.Perm.coe_pow] at h1
  exact h1

lemma exists_return (k : ℕ) (hkq : k ≤ q) (a b : ℕ) (x : Fin k) :
    ∃ n, 1 ≤ n ∧ ((affMap (affSlope q a) (b : ZMod q))^[n] (x.val : ZMod q)).val < k := by
  obtain ⟨n, hn, hx⟩ := exists_iterate_affMap_eq (affSlope_ne_zero a) (b : ZMod q)
    (x.val : ZMod q)
  refine ⟨n, hn, ?_⟩
  rw [hx, ZMod.val_cast_of_lt (lt_of_lt_of_le x.isLt hkq)]
  exact x.isLt

/-- The number of steps until `x` first returns to the positions `0, …, k-1`. -/
def affReturn (k : ℕ) (hkq : k ≤ q) (a b : ℕ) (x : Fin k) : ℕ :=
  Nat.find (exists_return k hkq a b x)

/-- The first-return map of the affine map on the positions `0, …, k-1`. It agrees with the
affine map wherever the affine map stays among the positions. -/
def affRet (k : ℕ) (hkq : k ≤ q) (a b : ℕ) (x : Fin k) : Fin k :=
  ⟨((affMap (affSlope q a) (b : ZMod q))^[affReturn k hkq a b x] (x.val : ZMod q)).val,
    (Nat.find_spec (exists_return k hkq a b x)).2⟩

lemma affRet_injective (k : ℕ) (hkq : k ≤ q) (a b : ℕ) :
    Function.Injective (affRet k hkq a b) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  set F := affMap (affSlope q a) (b : ZMod q) with hFdef
  have hF : Function.Injective F := affMap_injective (affSlope_ne_zero a) _
  have hlt : ∀ x : Fin k, (x.val : ZMod q).val = x.val :=
    fun x => ZMod.val_cast_of_lt (lt_of_lt_of_le x.isLt hkq)
  have key : ∀ x y : Fin k, affReturn k hkq a b x ≤ affReturn k hkq a b y →
      F^[affReturn k hkq a b x] (x.val : ZMod q) =
        F^[affReturn k hkq a b y] (y.val : ZMod q) → x = y := by
    intro x y hle heq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, Function.iterate_add_apply] at heq
    have h1 := (hF.iterate _) heq
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      simp only [Function.iterate_zero, id_eq] at h1
      apply Fin.ext
      rw [← hlt x, ← hlt y, h1]
    · exfalso
      have hRx : 1 ≤ affReturn k hkq a b x := (Nat.find_spec (exists_return k hkq a b x)).1
      have hmin := Nat.find_min (exists_return k hkq a b y)
        (show d < affReturn k hkq a b y by omega)
      apply hmin
      refine ⟨hd0, ?_⟩
      rw [← h1, hlt x]
      exact x.isLt
  intro x y hxy
  have hv : F^[affReturn k hkq a b x] (x.val : ZMod q) =
      F^[affReturn k hkq a b y] (y.val : ZMod q) :=
    ZMod.val_injective q (congrArg Fin.val hxy)
  rcases le_total (affReturn k hkq a b x) (affReturn k hkq a b y) with h | h
  · exact key x y h hv
  · exact (key y x h hv.symm).symm

/-- The completed affine permutation of the positions `0, …, k-1`. -/
def affPerm (k : ℕ) (hkq : k ≤ q) (a b : ℕ) : Equiv.Perm (Fin k) :=
  let hbij : Function.Bijective (affRet k hkq a b) :=
    ⟨affRet_injective k hkq a b, Finite.injective_iff_surjective.1 (affRet_injective k hkq a b)⟩
  { toFun := affRet k hkq a b
    invFun := Fintype.bijInv hbij
    left_inv := Fintype.leftInverse_bijInv hbij
    right_inv := Fintype.rightInverse_bijInv hbij }

lemma affPerm_apply_of_lt (k : ℕ) (hkq : k ≤ q) {a b : ℕ} (ha : (a : ZMod q) ≠ 0) (x : Fin k)
    (hx : (a * x.val + b) % q < k) : (affPerm k hkq a b x).val = (a * x.val + b) % q := by
  have hval : (affMap (affSlope q a) (b : ZMod q) (x.val : ZMod q)).val = (a * x.val + b) % q := by
    rw [affSlope, ite_eq_right ha, affMap, ← ZMod.val_natCast q (a * x.val + b)]
    push_cast
    rfl
  have h1 : affReturn k hkq a b x = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨le_rfl, by rw [Function.iterate_one, hval]; exact hx⟩
    · exact (Nat.find_spec (exists_return k hkq a b x)).1
  show ((affMap (affSlope q a) (b : ZMod q))^[affReturn k hkq a b x] (x.val : ZMod q)).val = _
  rw [h1, Function.iterate_one, hval]

end Affine

/-- The completed affine permutation `x ↦ (a x + b) mod q` of the `k` positions, for the prime
`q = bertrandPrime k hk`. -/
def affinePerm (k : ℕ) (hk : 2 ≤ k) (a b : ℕ) : Equiv.Perm (Fin k) :=
  haveI : Fact (bertrandPrime k hk).Prime := ⟨(bertrandPrime_spec k hk).1⟩
  affPerm k (bertrandPrime_spec k hk).2.1 a b

/-- Whenever `(a s + b) mod q` is a position, the completed permutation sends `s` there. -/
theorem affinePerm_apply {k : ℕ} {hk : 2 ≤ k} {a b : ℕ}
    (ha : a ∈ Finset.Ico 1 (bertrandPrime k hk)) (s : Fin k)
    (hs : (a * s.val + b) % bertrandPrime k hk < k) :
    (affinePerm k hk a b s).val = (a * s.val + b) % bertrandPrime k hk := by
  have : Fact (bertrandPrime k hk).Prime := ⟨(bertrandPrime_spec k hk).1⟩
  have ha0 : (a : ZMod (bertrandPrime k hk)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt (Finset.mem_Ico.1 ha).2, ZMod.val_zero] at this
    have := (Finset.mem_Ico.1 ha).1
    omega
  exact affPerm_apply_of_lt k (bertrandPrime_spec k hk).2.1 ha0 s hs

/-! ### Counting the affine maps that hit a target -/

/-- **The hit bound.** For any targets, at least a quarter of the `(q-1)q` invertible affine maps
modulo `q` send some position `s` to its target. -/
theorem affine_hit_count (k : ℕ) (hk : 2 ≤ k) (target : Fin k → Fin k) :
    (((bertrandPrime k hk - 1) * bertrandPrime k hk : ℕ) : ℝ) / 4 ≤
      (((Finset.Ico 1 (bertrandPrime k hk) ×ˢ Finset.range (bertrandPrime k hk)).filter
        (fun ab => ∃ s, affinePerm k hk ab.1 ab.2 s = target s)).card : ℝ) := by
  classical
  obtain ⟨hprime, hkq, hq2⟩ := bertrandPrime_spec k hk
  set q := bertrandPrime k hk with hqdef
  have : Fact q.Prime := ⟨hprime⟩
  have : NeZero q := ⟨hprime.ne_zero⟩
  set maps := Finset.Ico 1 q ×ˢ Finset.range q with hmaps
  have hlt : ∀ s : Fin k, s.val < q := fun s => lt_of_lt_of_le s.isLt hkq
  -- `hit s ab`: the affine map `ab` sends `s` to its target
  let hit : Fin k → ℕ × ℕ → Prop := fun s ab =>
    ((ab.1 * s.val + ab.2 : ℕ) : ZMod q) = ((target s).val : ZMod q)
  -- an affine hit is a hit of the completed permutation
  have hA : ∀ ab ∈ maps, ∀ s, hit s ab → affinePerm k hk ab.1 ab.2 s = target s := by
    intro ab hab s hs
    have ha : ab.1 ∈ Finset.Ico 1 q := (Finset.mem_product.1 hab).1
    have hmod : (ab.1 * s.val + ab.2) % q = (target s).val := by
      have := congrArg ZMod.val hs
      rwa [ZMod.val_natCast, ZMod.val_cast_of_lt (hlt (target s))] at this
    apply Fin.ext
    rw [affinePerm_apply ha s (by rw [hmod]; exact (target s).isLt), hmod]
  -- each single target is hit by exactly `q - 1` maps
  have hsingle : ∀ s, (maps.filter (hit s)).card = q - 1 := by
    intro s
    rw [Finset.card_filter, hmaps, Finset.sum_product]
    have hinner : ∀ a ∈ Finset.Ico 1 q,
        (∑ b ∈ Finset.range q, if hit s (a, b) then 1 else 0) = 1 := by
      intro a _
      rw [← Finset.card_filter, Finset.card_eq_one]
      refine ⟨(((target s).val : ZMod q) - ((a * s.val : ℕ) : ZMod q)).val, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hit]
      constructor
      · rintro ⟨hb, h⟩
        rw [← h]
        push_cast
        rw [add_sub_cancel_left, ZMod.val_cast_of_lt hb]
      · rintro rfl
        refine ⟨ZMod.val_lt _, ?_⟩
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
    rw [Finset.sum_congr rfl hinner]
    simp
  -- two distinct positions are hit together by at most one map
  have hdouble : ∀ s₁ s₂ : Fin k, s₁ ≠ s₂ →
      (maps.filter (fun ab => hit s₁ ab ∧ hit s₂ ab)).card ≤ 1 := by
    intro s₁ s₂ hs
    rw [Finset.card_le_one]
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
    simp only [hmaps, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
      hit] at hab hab'
    obtain ⟨⟨⟨-, ha⟩, hb⟩, h1, h2⟩ := hab
    obtain ⟨⟨⟨-, ha'⟩, hb'⟩, h3, h4⟩ := hab'
    push_cast at h1 h2 h3 h4
    have hsne : ((s₁.val : ℕ) : ZMod q) - (s₂.val : ZMod q) ≠ 0 := by
      intro h
      apply hs
      rw [sub_eq_zero] at h
      apply Fin.ext
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt s₁), ZMod.val_cast_of_lt (hlt s₂)] at this
    have hA' : (a : ZMod q) = (a' : ZMod q) := by
      have : ((a : ZMod q) - a') * ((s₁.val : ZMod q) - s₂.val) = 0 := by
        linear_combination h1 - h2 - h3 + h4
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hsne
    have hB' : (b : ZMod q) = (b' : ZMod q) := by
      have := h1.trans h3.symm
      rw [hA'] at this
      exact add_left_cancel this
    have ha_eq : a = a' := by
      have := congrArg ZMod.val hA'
      rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt ha'] at this
    have hb_eq : b = b' := by
      have := congrArg ZMod.val hB'
      rwa [ZMod.val_cast_of_lt hb, ZMod.val_cast_of_lt hb'] at this
    rw [ha_eq, hb_eq]
  -- second-order inclusion–exclusion
  let I : Fin k → ℕ × ℕ → ℝ := fun s ab => if hit s ab then 1 else 0
  let N : ℕ × ℕ → ℝ := fun ab => ∑ s, I s ab
  have hN1 : ∑ ab ∈ maps, N ab = k * ((q : ℝ) - 1) := by
    simp only [N, I]
    rw [Finset.sum_comm]
    have : ∀ s : Fin k, (∑ ab ∈ maps, if hit s ab then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
      intro s
      rw [Finset.sum_boole, hsingle s, Nat.cast_sub hprime.one_le]
      simp
    rw [Finset.sum_congr rfl (fun s _ => this s)]
    simp
    ring
  have hN2 : ∑ ab ∈ maps, N ab ^ 2 ≤ k * ((k : ℝ) + q - 2) := by
    have hsq : ∀ ab, N ab ^ 2 = ∑ s₁, ∑ s₂, (if hit s₁ ab ∧ hit s₂ ab then (1 : ℝ) else 0) := by
      intro ab
      simp only [N, I, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      by_cases h1 : hit s₁ ab <;> by_cases h2 : hit s₂ ab <;> simp [h1, h2]
    simp only [hsq]
    rw [Finset.sum_comm]
    have hpair : ∀ s₁ s₂ : Fin k, (∑ ab ∈ maps, if hit s₁ ab ∧ hit s₂ ab then (1 : ℝ) else 0) ≤
        1 + (if s₁ = s₂ then (q : ℝ) - 2 else 0) := by
      intro s₁ s₂
      rw [Finset.sum_boole]
      by_cases h : s₁ = s₂
      · subst h
        simp only [and_self, ite_true, hsingle, Nat.cast_sub hprime.one_le, Nat.cast_one]
        linarith
      · simp only [h, ite_false, add_zero]
        exact_mod_cast hdouble s₁ s₂ h
    calc ∑ s₁, ∑ ab ∈ maps, ∑ s₂, (if hit s₁ ab ∧ hit s₂ ab then (1 : ℝ) else 0)
        = ∑ s₁, ∑ s₂, ∑ ab ∈ maps, (if hit s₁ ab ∧ hit s₂ ab then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun s₁ _ => Finset.sum_comm)
      _ ≤ ∑ s₁ : Fin k, ∑ s₂ : Fin k, (1 + (if s₁ = s₂ then (q : ℝ) - 2 else 0)) :=
          Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ => hpair s₁ s₂))
      _ = k * ((k : ℝ) + q - 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
  have hpt : ∀ ab, (3 * N ab - N ab ^ 2) / 2 ≤ if ∃ s, hit s ab then (1 : ℝ) else 0 := by
    intro ab
    have hNc : N ab = ((Finset.univ.filter (fun s => hit s ab)).card : ℝ) := by
      simp only [N, I]
      rw [Finset.sum_boole]
    rw [hNc]
    set n := (Finset.univ.filter (fun s => hit s ab)).card with hn
    by_cases hex : ∃ s, hit s ab
    · rw [ite_eq_left hex]
      obtain ⟨s, hs⟩ := hex
      have h1 : 1 ≤ n := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · have : n = 1 := by omega
        rw [this]
        norm_num
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h2
        nlinarith
    · rw [ite_eq_right hex]
      have : n = 0 := by
        rw [hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hs
        exact hex ⟨s, hs⟩
      rw [this]
      norm_num
  have hcount : (k : ℝ) * ((q : ℝ) - 1) - k * ((k : ℝ) - 1) / 2 ≤
      ((maps.filter (fun ab => ∃ s, hit s ab)).card : ℝ) := by
    rw [← Finset.sum_boole]
    calc (k : ℝ) * ((q : ℝ) - 1) - k * ((k : ℝ) - 1) / 2
        ≤ (3 * ∑ ab ∈ maps, N ab - ∑ ab ∈ maps, N ab ^ 2) / 2 := by
          rw [hN1]
          linarith
      _ = ∑ ab ∈ maps, (3 * N ab - N ab ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun ab _ => hpt ab)
  have hmono : (maps.filter (fun ab => ∃ s, hit s ab)).card ≤
      (maps.filter (fun ab => ∃ s, affinePerm k hk ab.1 ab.2 s = target s)).card := by
    apply Finset.card_le_card
    intro ab hab
    obtain ⟨hab, s, hs⟩ := Finset.mem_filter.1 hab
    exact Finset.mem_filter.2 ⟨hab, s, hA ab hab s hs⟩
  have hmono' : ((maps.filter (fun ab => ∃ s, hit s ab)).card : ℝ) ≤
      ((maps.filter (fun ab => ∃ s, affinePerm k hk ab.1 ab.2 s = target s)).card : ℝ) := by
    exact_mod_cast hmono
  refine le_trans ?_ (hcount.trans hmono')
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (k : ℝ) ≤ q := by exact_mod_cast hkq
  have hQ2 : (q : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hq2
  rw [Nat.cast_mul, Nat.cast_sub hprime.one_le, Nat.cast_one]
  nlinarith [mul_nonneg (sub_nonneg.2 hQ1) (show (0 : ℝ) ≤ 2 * k - 1 - q by linarith)]


/-! ### Placements of the pairs and the candidate list -/

/-- A placement of `k` pairs of pieces: pair `s` goes to the first destination `π₁ s` and the
second destination `π₂ s` (possibly equal), with orientation `orient s`. -/
structure Placement (k : ℕ) where
  π₁ : Equiv.Perm (Fin k)
  π₂ : Equiv.Perm (Fin k)
  orient : Fin k → Bool

section Pairs

variable {k : ℕ}

/-- The value difference `z_s(i) = v_i(W_s) - v_i(W'_s)` of pair `s`. -/
def pairDiff (valA valB : Fin k → Fin k → ℝ) (s i : Fin k) : ℝ := valA s i - valB s i

/-- The contribution of pair `s` to entry `(i, ℓ)`: orientation `true` puts `W_s` (values
`valA s`) on `π₁ s` and `W'_s` (values `valB s`) on `π₂ s`, and `false` the reverse. -/
def pairTerm (valA valB : Fin k → Fin k → ℝ) (π₁ π₂ : Equiv.Perm (Fin k)) (o : Bool)
    (s i ℓ : Fin k) : ℝ :=
  (if π₁ s = ℓ then (if o then valA s i else valB s i) else 0) +
    (if π₂ s = ℓ then (if o then valB s i else valA s i) else 0)

/-- The score table of a placement over a background table `B₀`. -/
def pairTable (B₀ valA valB : Fin k → Fin k → ℝ) (P : Placement k) : Fin k → Fin k → ℝ :=
  fun i ℓ => B₀ i ℓ + ∑ s, pairTerm valA valB P.π₁ P.π₂ (P.orient s) s i ℓ

/-- A placement and its opposite sum to the two constant orientations: each pair contributes
once in each orientation. -/
lemma pairTable_add_not (B₀ valA valB : Fin k → Fin k → ℝ) (π₁ π₂ : Equiv.Perm (Fin k))
    (o : Fin k → Bool) (i ℓ : Fin k) :
    pairTable B₀ valA valB ⟨π₁, π₂, o⟩ i ℓ + pairTable B₀ valA valB ⟨π₁, π₂, fun s => !o s⟩ i ℓ =
      pairTable B₀ valA valB ⟨π₁, π₂, fun _ => true⟩ i ℓ +
        pairTable B₀ valA valB ⟨π₁, π₂, fun _ => false⟩ i ℓ := by
  unfold pairTable
  have h : ∀ s, pairTerm valA valB π₁ π₂ (o s) s i ℓ + pairTerm valA valB π₁ π₂ (!o s) s i ℓ =
      pairTerm valA valB π₁ π₂ true s i ℓ + pairTerm valA valB π₁ π₂ false s i ℓ := by
    intro s
    cases o s <;> simp [add_comm]
  have := Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => h s)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith

/-- Flipping pair `s₀` changes the table by `∓ z_{s₀}` on its two destinations. -/
lemma pairTable_flip_sub (B₀ valA valB : Fin k → Fin k → ℝ) (π₁ π₂ : Equiv.Perm (Fin k))
    (s₀ i ℓ : Fin k) :
    pairTable B₀ valA valB ⟨π₁, π₂, fun s => s != s₀⟩ i ℓ -
        pairTable B₀ valA valB ⟨π₁, π₂, fun _ => true⟩ i ℓ =
      -colTransfer (π₁ s₀) (π₂ s₀) (pairDiff valA valB s₀) i ℓ := by
  classical
  unfold pairTable
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single s₀ (fun s _ hs => by simp only [bne_iff_ne.2 hs, sub_self]) (by simp)]
  simp only [bne_self_eq_false]
  unfold pairTerm colTransfer pairDiff
  simp only [@eq_comm _ ℓ, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> ring

end Pairs

/-- The `O(k³)` candidate placements of Proposition 2: `π₁` is the identity, `π₂` ranges over
the completed affine maps modulo `q = bertrandPrime k hk`, and the orientations are the constant
vector, its opposite, all single flips, and their opposites. -/
def prop2Candidates (k : ℕ) (hk : 2 ≤ k) : List (Placement k) :=
  (List.range' 1 (bertrandPrime k hk - 1)).flatMap fun a =>
    (List.range (bertrandPrime k hk)).flatMap fun b =>
      [⟨Equiv.refl _, affinePerm k hk a b, fun _ => true⟩,
        ⟨Equiv.refl _, affinePerm k hk a b, fun _ => false⟩] ++
      (List.finRange k).flatMap fun s₀ =>
        [⟨Equiv.refl _, affinePerm k hk a b, fun s => s != s₀⟩,
          ⟨Equiv.refl _, affinePerm k hk a b, fun s => s == s₀⟩]

theorem length_prop2Candidates (k : ℕ) (hk : 2 ≤ k) :
    (prop2Candidates k hk).length =
      (bertrandPrime k hk - 1) * bertrandPrime k hk * (2 + 2 * k) := by
  simp [prop2Candidates, List.length_flatMap, List.map_const', List.sum_replicate]
  ring

/-- There are at most `16k³` candidate placements. -/
theorem length_prop2Candidates_le (k : ℕ) (hk : 2 ≤ k) :
    (prop2Candidates k hk).length ≤ 16 * k ^ 3 := by
  rw [length_prop2Candidates]
  obtain ⟨-, -, hq⟩ := bertrandPrime_spec k hk
  set q := bertrandPrime k hk
  calc (q - 1) * q * (2 + 2 * k) ≤ (2 * k) * (2 * k) * (2 + 2 * k) := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 16 * k ^ 3 := by
        have : 2 + 2 * k ≤ 4 * k := by omega
        calc (2 * k) * (2 * k) * (2 + 2 * k) ≤ (2 * k) * (2 * k) * (4 * k) :=
              Nat.mul_le_mul_left _ this
          _ = 16 * k ^ 3 := by ring

lemma mem_prop2Candidates {k : ℕ} {hk : 2 ≤ k} {a b : ℕ}
    (ha : a ∈ Finset.Ico 1 (bertrandPrime k hk)) (hb : b ∈ Finset.range (bertrandPrime k hk))
    {o : Fin k → Bool}
    (ho : o = (fun _ => true) ∨ o = (fun _ => false) ∨
      ∃ s₀, o = (fun s => s != s₀) ∨ o = (fun s => s == s₀)) :
    (⟨Equiv.refl _, affinePerm k hk a b, o⟩ : Placement k) ∈ prop2Candidates k hk := by
  unfold prop2Candidates
  rw [List.mem_flatMap]
  refine ⟨a, ?_, ?_⟩
  · rw [List.mem_range'_1]
    have := Finset.mem_Ico.1 ha
    omega
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_range.2 (Finset.mem_range.1 hb), ?_⟩
  rcases ho with rfl | rfl | ⟨s₀, rfl | rfl⟩
  · simp
  · simp
  · apply List.mem_append_right
    rw [List.mem_flatMap]
    exact ⟨s₀, List.mem_finRange _, by simp⟩
  · apply List.mem_append_right
    rw [List.mem_flatMap]
    exact ⟨s₀, List.mem_finRange _, by simp⟩

/-! ### Proposition 2 -/

section Prop2

variable {k : ℕ} {G : Finset (Fin k × Fin k)} {w : Finset (Fin k × Fin k) → ℝ}

lemma alt_neg (C : SimpleBipCycle k) (T : Fin k → Fin k → ℝ) :
    alt C (fun i j => -T i j) = -alt C T := by
  unfold alt
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun t _ => by ring)

/-- For a good set and any column `c`, the cycle of a range-`g` vector has a target column `ℓ`
with `|a_c - a_ℓ| ≥ g/(2k)`. -/
lemma exists_target (hk : 2 ≤ k) {H : Finset (Fin k × Fin k)} (hH : IsGoodFinset k H)
    (y : Fin k → ℝ) {g : ℝ} (hg : 0 < g) (hy : ∃ i₁ i₂, g ≤ y i₁ - y i₂) (c : Fin k) :
    ∃ C : SimpleBipCycle k, C.InEdges H ∧
      ∃ ℓ, g / (2 * k) ≤ |colContrib C y c - colContrib C y ℓ| := by
  obtain ⟨i₁, i₂, hi⟩ := hy
  obtain ⟨C, hC, j, hj⟩ := exists_cycle_of_good hH y hg hi
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hgk : g / (2 * k) ≤ g / ((k : ℝ) - 1) / 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hg.le (by linarith) (by linarith)
  have hpos : 0 < colContrib C y j := lt_of_lt_of_le (div_pos hg (by linarith)) hj
  obtain ⟨m, -, hm⟩ := exists_opposite_col C y hpos
  refine ⟨C, hC, ?_⟩
  by_cases h1 : g / (2 * k) ≤ |colContrib C y c - colContrib C y j|
  · exact ⟨j, h1⟩
  · refine ⟨m, ?_⟩
    push Not at h1
    have h2 := abs_sub_le (colContrib C y j) (colContrib C y c) (colContrib C y m)
    rw [abs_sub_comm (colContrib C y j) (colContrib C y c)] at h2
    have h3 := le_abs_self (colContrib C y j - colContrib C y m)
    linarith

/-- **Proposition 2 (Several pairs).** Let each of the `k` pairs have a value-difference vector
of range at least `g > 0`. For any trials on the `O(k³)` placements of `prop2Candidates` at
threshold `0 < u ≤ g/(128k³)`, at least one of them succeeds. -/
theorem prop2_several_pairs (hk : 2 ≤ k) (hw : GoodWeightHyp k G w)
    (B₀ valA valB : Fin k → Fin k → ℝ) {g u : ℝ} (hg : 0 < g)
    (hz : ∀ s, ∃ i₁ i₂, g ≤ pairDiff valA valB s i₁ - pairDiff valA valB s i₂)
    (hu : 0 < u) (hug : u ≤ g / (128 * (k : ℝ) ^ 3))
    (tr : ∀ P ∈ prop2Candidates k hk, TrialData k G (pairTable B₀ valA valB P) u) :
    ∃ P, ∃ hP : P ∈ prop2Candidates k hk, (tr P hP).Succeeds w := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hprime, hkq, hq2⟩ := bertrandPrime_spec k hk
  set q := bertrandPrime k hk with hqdef
  set maps := Finset.Ico 1 q ×ˢ Finset.range q with hmaps
  set z := pairDiff valA valB with hzdef
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- for each good `H` and each pair `s`, a cycle and a target column `ℓ_s(H)`
  have htgt : ∀ H : Finset (Fin k × Fin k), ∃ t : Fin k → Fin k, IsGoodFinset k H →
      ∀ s, ∃ C : SimpleBipCycle k, C.InEdges H ∧
        g / (2 * k) ≤ |colContrib C (z s) s - colContrib C (z s) (t s)| := by
    intro H
    by_cases hH : IsGoodFinset k H
    · have : ∀ s, ∃ ℓ, ∃ C : SimpleBipCycle k, C.InEdges H ∧
          g / (2 * k) ≤ |colContrib C (z s) s - colContrib C (z s) ℓ| := fun s => by
        obtain ⟨C, hC, ℓ, hℓ⟩ := exists_target hk hH (z s) hg (hz s) s
        exact ⟨ℓ, C, hC, hℓ⟩
      choose t ht using this
      exact ⟨t, fun _ s => ht s⟩
    · exact ⟨id, fun h => absurd h hH⟩
  choose tgt htgt using htgt
  -- the candidate trials
  let PB : ℕ × ℕ → (Fin k → Bool) → Placement k :=
    fun m o => ⟨Equiv.refl _, affinePerm k hk m.1 m.2, o⟩
  have hmem : ∀ m ∈ maps, ∀ o : Fin k → Bool, (o = (fun _ => true) ∨ o = (fun _ => false) ∨
      ∃ s₀, o = (fun s => s != s₀) ∨ o = (fun s => s == s₀)) →
      PB m o ∈ prop2Candidates k hk := fun m hm o ho =>
    mem_prop2Candidates (Finset.mem_product.1 hm).1 (Finset.mem_product.1 hm).2 ho
  let mkP : ℕ × ℕ → Finset (Fin k × Fin k) := fun m =>
    if h : m ∈ maps then (tr _ (hmem m h _ (Or.inl rfl))).marks else ∅
  let mkM : ℕ × ℕ → Finset (Fin k × Fin k) := fun m =>
    if h : m ∈ maps then (tr _ (hmem m h _ (Or.inr (Or.inl rfl)))).marks else ∅
  have failP : ∀ m ∈ maps, Z_of w G - Z_of w (G \ mkP m) < Z_of w G / 64 := by
    intro m hm
    have := not_le.1 (hcon _ (hmem m hm _ (Or.inl rfl)))
    simp only [mkP, dite_eq_left hm]
    linarith
  have failM : ∀ m ∈ maps, Z_of w G - Z_of w (G \ mkM m) < Z_of w G / 64 := by
    intro m hm
    have := not_le.1 (hcon _ (hmem m hm _ (Or.inr (Or.inl rfl))))
    simp only [mkM, dite_eq_left hm]
    linarith
  -- draw the map and `H` independently: some good `H` survives both trials of a hitting map
  let hitP : ℕ × ℕ → Finset (Fin k × Fin k) → Prop := fun m H =>
    ∃ s, affinePerm k hk m.1 m.2 s = tgt H s
  have hZ := hw.pos_total
  have hmapsC : (maps.card : ℝ) = ((q - 1) * q : ℕ) := by
    rw [hmaps, Finset.card_product, Nat.card_Ico, Finset.card_range]
  have hmaps_pos : (0 : ℝ) < maps.card := by
    rw [hmapsC]
    have : 0 < (q - 1) * q := Nat.mul_pos (by have := hprime.two_le; omega) hprime.pos
    exact_mod_cast this
  have hT1 : (maps.card : ℝ) / 4 * ((63 / 64) * Z_of w G) <
      ∑ m ∈ maps, ∑ H ∈ G.powerset,
        (if IsGoodFinset k H ∧ hitP m H then w H else 0) := by
    rw [Finset.sum_comm]
    have hH : ∀ H ∈ G.powerset, (if IsGoodFinset k H then w H * ((maps.card : ℝ) / 4) else 0) ≤
        ∑ m ∈ maps, (if IsGoodFinset k H ∧ hitP m H then w H else 0) := by
      intro H hH
      split_ifs with hg'
      · simp only [hg', true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg H hH)
        rw [hmapsC]
        exact affine_hit_count k hk (tgt H)
      · exact Finset.sum_nonneg (fun m _ => by split_ifs <;> simp [hw.nonneg H hH])
    refine lt_of_lt_of_le ?_ (Finset.sum_le_sum hH)
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hg' := hw.good_gt
    rw [Z_of]
    nlinarith
  have hT2 : ∑ m ∈ maps, ∑ H ∈ G.powerset, (if Disjoint H (mkP m) then 0 else w H) ≤
      (maps.card : ℝ) * (Z_of w G / 64) := by
    simp_rw [sum_hit_eq (w := w) G]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun m hm => (failP m hm).le)
  have hT3 : ∑ m ∈ maps, ∑ H ∈ G.powerset, (if Disjoint H (mkM m) then 0 else w H) ≤
      (maps.card : ℝ) * (Z_of w G / 64) := by
    simp_rw [sum_hit_eq (w := w) G]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun m hm => (failM m hm).le)
  have hpt : ∀ m ∈ maps, ∀ H ∈ G.powerset,
      (if IsGoodFinset k H ∧ hitP m H then w H else 0) -
        (if Disjoint H (mkP m) then 0 else w H) - (if Disjoint H (mkM m) then 0 else w H) ≤
      (if IsGoodFinset k H ∧ hitP m H ∧ Disjoint H (mkP m) ∧ Disjoint H (mkM m)
        then w H else 0) := by
    intro m _ H hH
    have h0 := hw.nonneg H hH
    by_cases h1 : IsGoodFinset k H ∧ hitP m H <;> by_cases h2 : Disjoint H (mkP m) <;>
      by_cases h3 : Disjoint H (mkM m) <;> simp [h1, h2, h3, h0]
  have hS : 0 < ∑ m ∈ maps, ∑ H ∈ G.powerset,
      (if IsGoodFinset k H ∧ hitP m H ∧ Disjoint H (mkP m) ∧ Disjoint H (mkM m)
        then w H else 0) := by
    have := Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (hpt m hm))
    simp only [Finset.sum_sub_distrib] at this
    have hZ' : 0 < Z_of w G := hZ
    nlinarith
  obtain ⟨m, hm, H, hHG', hHcond⟩ : ∃ m ∈ maps, ∃ H ∈ G.powerset,
      IsGoodFinset k H ∧ hitP m H ∧ Disjoint H (mkP m) ∧ Disjoint H (mkM m) := by
    by_contra hno
    push Not at hno
    refine hS.ne' (Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun H hH => ?_)))
    rw [ite_eq_right_iff]
    intro hc
    exact absurd hc.2.2.2 (hno m hm H hH hc.1 hc.2.1 hc.2.2.1)
  obtain ⟨hHgood, ⟨s₀, hs₀⟩, hDP, hDM⟩ := hHcond
  have hHG := Finset.mem_powerset.1 hHG'
  -- the four trials: `B^±` for this map, and the single flip of `s₀` with its opposite
  set trBp := tr _ (hmem m hm _ (Or.inl rfl)) with htrBp
  set trBm := tr _ (hmem m hm _ (Or.inr (Or.inl rfl))) with htrBm
  set trFp := tr _ (hmem m hm _ (Or.inr (Or.inr ⟨s₀, Or.inl rfl⟩))) with htrFp
  set trFm := tr _ (hmem m hm _ (Or.inr (Or.inr ⟨s₀, Or.inr rfl⟩))) with htrFm
  have hDP' : Disjoint H trBp.marks := by simpa only [mkP, dite_eq_left hm] using hDP
  have hDM' : Disjoint H trBm.marks := by simpa only [mkM, dite_eq_left hm] using hDM
  obtain ⟨C, hCH, hCg⟩ := htgt H hHgood s₀
  have hCP : C.InEdges (G \ trBp.marks) := hCH.mono (Finset.subset_sdiff.2 ⟨hHG, hDP'⟩)
  have hCM : C.InEdges (G \ trBm.marks) := hCH.mono (Finset.subset_sdiff.2 ⟨hHG, hDM'⟩)
  have hsum : ∀ x ∈ G,
      pairTable B₀ valA valB (PB m (fun s => s != s₀)) x.1 x.2 +
        pairTable B₀ valA valB (PB m (fun s => s == s₀)) x.1 x.2 =
      pairTable B₀ valA valB (PB m (fun _ => true)) x.1 x.2 +
        pairTable B₀ valA valB (PB m (fun _ => false)) x.1 x.2 + 0 + 0 := by
    intro x _
    have h := pairTable_add_not B₀ valA valB (Equiv.refl _) (affinePerm k hk m.1 m.2)
      (fun s => s != s₀) x.1 x.2
    have he : (fun s : Fin k => !(s != s₀)) = (fun s => s == s₀) := by
      funext s
      simp [bne]
    rw [he] at h
    simp only [PB, add_zero]
    exact h
  have hL2 := lemma2_four_trials (Ep := fun _ _ => 0) (Em := fun _ _ => 0) (e := 0) hw hu.le
    trBp trBm trFp trFm (hcon _ _) (hcon _ _) (hcon _ _) (hcon _ _) hsum (by simp) (by simp)
    C hCP hCM
  have hdiff : (fun i j => pairTable B₀ valA valB (PB m (fun s => s != s₀)) i j -
      pairTable B₀ valA valB (PB m (fun _ => true)) i j - (0 : ℝ)) =
      (fun i j => -colTransfer s₀ (affinePerm k hk m.1 m.2 s₀) (z s₀) i j) := by
    funext i j
    rw [sub_zero]
    exact pairTable_flip_sub B₀ valA valB (Equiv.refl _) (affinePerm k hk m.1 m.2) s₀ i j
  rw [hdiff, alt_neg, alt_colTransfer, abs_neg, hs₀] at hL2
  -- the alternating sum changes by at least `g/(2k)`, contradicting Eq. (1) with `e = 0`
  have hlt : (k : ℝ) * (4 * k + 3) * u < g / (2 * k) := by
    have hK3 : 0 < 128 * (k : ℝ) ^ 3 := by positivity
    have h3 : u * (128 * (k : ℝ) ^ 3) ≤ g := (le_div_iff₀ hK3).1 hug
    rw [lt_div_iff₀ (by positivity)]
    have : (k : ℝ) * (4 * k + 3) * u * (2 * k) ≤ 14 * (k : ℝ) ^ 3 * u := by
      have : 0 ≤ (6 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2) * u :=
        mul_nonneg (by nlinarith) hu.le
      nlinarith
    nlinarith
  linarith

end Prop2

end LeanAlmostCubic.Section3.Trials
