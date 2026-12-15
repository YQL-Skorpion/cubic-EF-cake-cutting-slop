import Mathlib

/-!
# Section 3.1: What prices cannot change

This file formalizes Section 3.1 of `good_docs/near_cubic.tex` (PDF p. 5).

* `SimpleBipCycle k`: a simple cycle in the bipartite buyer–label graph on `Fin k ⊕ Fin k`,
  with buyers `b r` and labels `l r` for `r : Fin len`, forward edges `(b r, l r)` and
  backward edges `(b r, l (r + 1 mod len))`.
* `SimpleBipCycle.alt`: the alternating sum `alt_C`, which cancels every row and column term
  (`alt_rowCol`, `alt_slack`).
* The bounds used in Lemma 2 (`four`): a column-error bound (`abs_alt_le_two_mul_sum`,
  `abs_alt_le_of_colMax`) and slack bounds (`abs_alt_le_of_bounds`, `abs_alt_le_of_nonneg`).
* Good spanning edge sets (`IsGoodEdgeSet`): connected, and connected after deleting any
  one label.
* Recovering a row-plus-column table along a simple buyer–label path
  (`BuyerLabelPath.rowCol_eq_altSum`, `abs_rowCol_le_of_isBipConnected`).
* The visible cycle of a value vector `z` of range at least `g` (`exists_visibleCycle`), with
  column contributions `colContrib` summing to zero (`sum_colContrib`), `a_j ≥ g/(k-1)`, and
  the consequences used in Proposition 1 (`onepair`) and Proposition 2 (`manypairs`).
-/

namespace LeanAlmostCubic.Section3.Cycles

open Finset

/-! ## Simple bipartite cycles -/

/-- A simple cycle in the bipartite buyer–label graph. Its buyers `buyers r` and labels
`labels r` (`r : Fin len`) are pairwise distinct. The forward edges are
`(buyers r, labels r)` and the backward edges are `(buyers r, labels (r + 1 mod len))`, so the
cycle visits `labels 0, buyers 0, labels 1, buyers 1, …, buyers (len - 1), labels 0`. -/
structure SimpleBipCycle (k : ℕ) where
  /-- The number of buyers (equivalently, of labels) on the cycle. -/
  len : ℕ
  two_le_len : 2 ≤ len
  /-- The buyers on the cycle. -/
  buyers : Fin len → Fin k
  buyers_inj : Function.Injective buyers
  /-- The labels on the cycle. -/
  labels : Fin len → Fin k
  labels_inj : Function.Injective labels

namespace SimpleBipCycle

variable {k : ℕ} (C : SimpleBipCycle k)

theorem len_pos : 0 < C.len := lt_of_lt_of_le two_pos C.two_le_len

/-- The cyclic successor `r + 1 mod len` of an index on the cycle. -/
def nextIdx (r : Fin C.len) : Fin C.len := ⟨(r.val + 1) % C.len, Nat.mod_lt _ C.len_pos⟩

theorem nextIdx_val_of_lt {r : Fin C.len} (h : r.val + 1 < C.len) :
    (C.nextIdx r).val = r.val + 1 :=
  Nat.mod_eq_of_lt h

theorem nextIdx_val_of_eq {r : Fin C.len} (h : r.val + 1 = C.len) :
    (C.nextIdx r).val = 0 := by
  simp only [nextIdx, h, Nat.mod_self]

theorem nextIdx_injective : Function.Injective C.nextIdx := by
  intro a b hab
  have h := congrArg Fin.val hab
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  rcases Nat.lt_or_ge (a.val + 1) C.len with h1 | h1 <;>
    rcases Nat.lt_or_ge (b.val + 1) C.len with h2 | h2
  · rw [C.nextIdx_val_of_lt h1, C.nextIdx_val_of_lt h2] at h
    omega
  · rw [C.nextIdx_val_of_lt h1, C.nextIdx_val_of_eq (by omega)] at h
    omega
  · rw [C.nextIdx_val_of_eq (by omega), C.nextIdx_val_of_lt h2] at h
    omega
  · omega

theorem nextIdx_ne (r : Fin C.len) : C.nextIdx r ≠ r := by
  intro h
  have h' := congrArg Fin.val h
  have hr := r.isLt
  have h2 := C.two_le_len
  rcases Nat.lt_or_ge (r.val + 1) C.len with h1 | h1
  · rw [C.nextIdx_val_of_lt h1] at h'
    omega
  · rw [C.nextIdx_val_of_eq (by omega)] at h'
    omega

/-- The cyclic successor as a permutation of the indices. -/
noncomputable def nextPerm : Equiv.Perm (Fin C.len) :=
  Equiv.ofBijective C.nextIdx (Finite.injective_iff_bijective.mp C.nextIdx_injective)

@[simp] theorem nextPerm_apply (r : Fin C.len) : C.nextPerm r = C.nextIdx r := rfl

/-- Summing a function of the successor index is the same as summing the function. -/
theorem sum_comp_nextIdx (f : Fin C.len → ℝ) : ∑ r, f (C.nextIdx r) = ∑ r, f r :=
  Equiv.sum_comp C.nextPerm f

/-- On a cycle there are at most as many buyers as there are buyers in total. -/
theorem len_le : C.len ≤ k := by
  simpa using Fintype.card_le_of_injective C.buyers C.buyers_inj

/-! ### Edges -/

/-- The forward edge at index `r`. -/
def fwdEdge (r : Fin C.len) : Fin k × Fin k := (C.buyers r, C.labels r)

/-- The backward edge at index `r`. -/
def bwdEdge (r : Fin C.len) : Fin k × Fin k := (C.buyers r, C.labels (C.nextIdx r))

/-- The forward edges of the cycle. -/
def fwdEdges : Finset (Fin k × Fin k) := univ.image C.fwdEdge

/-- The backward edges of the cycle. -/
def bwdEdges : Finset (Fin k × Fin k) := univ.image C.bwdEdge

/-- All edges of the cycle. -/
def edges : Finset (Fin k × Fin k) := C.fwdEdges ∪ C.bwdEdges

/-- Every forward and every backward edge of `C` is an edge of `G`. -/
def InGraph (G : Fin k → Fin k → Prop) : Prop :=
  ∀ r : Fin C.len, G (C.buyers r) (C.labels r) ∧ G (C.buyers r) (C.labels (C.nextIdx r))

theorem fwdEdge_injective : Function.Injective C.fwdEdge := by
  intro a b h
  exact C.buyers_inj (congrArg Prod.fst h)

theorem bwdEdge_injective : Function.Injective C.bwdEdge := by
  intro a b h
  exact C.buyers_inj (congrArg Prod.fst h)

theorem fwdEdge_ne_bwdEdge (r s : Fin C.len) : C.fwdEdge r ≠ C.bwdEdge s := by
  intro h
  have hb : r = s := C.buyers_inj (congrArg Prod.fst h)
  subst hb
  have hl : r = C.nextIdx r := C.labels_inj (congrArg Prod.snd h)
  exact C.nextIdx_ne r hl.symm

/-- The forward and the backward edges of a simple cycle are disjoint. -/
theorem disjoint_fwdEdges_bwdEdges : Disjoint C.fwdEdges C.bwdEdges := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [fwdEdges, bwdEdges, mem_image, mem_univ, true_and] at he he'
  obtain ⟨r, rfl⟩ := he
  obtain ⟨s, hs⟩ := he'
  exact C.fwdEdge_ne_bwdEdge r s hs.symm

theorem card_fwdEdges : C.fwdEdges.card = C.len := by
  rw [fwdEdges, card_image_of_injective _ C.fwdEdge_injective, card_univ, Fintype.card_fin]

theorem card_bwdEdges : C.bwdEdges.card = C.len := by
  rw [bwdEdges, card_image_of_injective _ C.bwdEdge_injective, card_univ, Fintype.card_fin]

theorem card_edges : C.edges.card = 2 * C.len := by
  rw [edges, card_union_of_disjoint C.disjoint_fwdEdges_bwdEdges, card_fwdEdges,
    card_bwdEdges, two_mul]

theorem mem_edges {e : Fin k × Fin k} :
    e ∈ C.edges ↔ ∃ r, e = C.fwdEdge r ∨ e = C.bwdEdge r := by
  simp only [edges, fwdEdges, bwdEdges, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨r, Or.inl rfl⟩
    · exact ⟨r, Or.inr rfl⟩
  · rintro ⟨r, rfl | rfl⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨r, rfl⟩

theorem fwdEdge_mem_edges (r : Fin C.len) : C.fwdEdge r ∈ C.edges :=
  C.mem_edges.mpr ⟨r, Or.inl rfl⟩

theorem bwdEdge_mem_edges (r : Fin C.len) : C.bwdEdge r ∈ C.edges :=
  C.mem_edges.mpr ⟨r, Or.inr rfl⟩

theorem inGraph_iff (G : Fin k → Fin k → Prop) :
    C.InGraph G ↔ ∀ e ∈ C.edges, G e.1 e.2 := by
  constructor
  · intro h e he
    obtain ⟨r, rfl | rfl⟩ := C.mem_edges.mp he
    · exact (h r).1
    · exact (h r).2
  · intro h r
    exact ⟨h _ (C.fwdEdge_mem_edges r), h _ (C.bwdEdge_mem_edges r)⟩

theorem InGraph.mono {G G' : Fin k → Fin k → Prop} (hC : C.InGraph G)
    (hG : ∀ i ℓ, G i ℓ → G' i ℓ) : C.InGraph G' :=
  fun r => ⟨hG _ _ (hC r).1, hG _ _ (hC r).2⟩

/-! ### Alternating sums -/

/-- The alternating sum `alt_C T`: forward entries minus backward entries. -/
def alt (T : Fin k → Fin k → ℝ) : ℝ :=
  ∑ r : Fin C.len, (T (C.buyers r) (C.labels r) - T (C.buyers r) (C.labels (C.nextIdx r)))

/-- The sum of the forward entries. -/
def fwdSum (T : Fin k → Fin k → ℝ) : ℝ := ∑ r : Fin C.len, T (C.buyers r) (C.labels r)

/-- The sum of the backward entries. -/
def bwdSum (T : Fin k → Fin k → ℝ) : ℝ :=
  ∑ r : Fin C.len, T (C.buyers r) (C.labels (C.nextIdx r))

theorem alt_eq_fwdSum_sub_bwdSum (T : Fin k → Fin k → ℝ) :
    C.alt T = C.fwdSum T - C.bwdSum T := by
  simp only [alt, fwdSum, bwdSum, sum_sub_distrib]

theorem alt_add (T T' : Fin k → Fin k → ℝ) : C.alt (T + T') = C.alt T + C.alt T' := by
  simp only [alt, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem alt_sub (T T' : Fin k → Fin k → ℝ) : C.alt (T - T') = C.alt T - C.alt T' := by
  simp only [alt, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem alt_neg (T : Fin k → Fin k → ℝ) : C.alt (-T) = -C.alt T := by
  simp only [alt, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem alt_smul (c : ℝ) (T : Fin k → Fin k → ℝ) : C.alt (c • T) = c * C.alt T := by
  simp only [alt, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem alt_zero : C.alt 0 = 0 := by
  simp [alt]

theorem alt_sum {ι : Type*} (s : Finset ι) (T : ι → Fin k → Fin k → ℝ) :
    C.alt (fun i ℓ => ∑ a ∈ s, T a i ℓ) = ∑ a ∈ s, C.alt (T a) := by
  simp only [alt, ← sum_sub_distrib]
  rw [sum_comm]

/-- The alternating sum only sees the entries on the edges of the cycle. -/
theorem alt_congr {T T' : Fin k → Fin k → ℝ} (h : ∀ e ∈ C.edges, T e.1 e.2 = T' e.1 e.2) :
    C.alt T = C.alt T' := by
  refine sum_congr rfl fun r _ => ?_
  have h1 := h _ (C.fwdEdge_mem_edges r)
  have h2 := h _ (C.bwdEdge_mem_edges r)
  simp only [fwdEdge, bwdEdge] at h1 h2
  rw [h1, h2]

theorem alt_congr_of_inGraph {G : Fin k → Fin k → Prop} (hC : C.InGraph G)
    {T T' : Fin k → Fin k → ℝ} (h : ∀ i ℓ, G i ℓ → T i ℓ = T' i ℓ) : C.alt T = C.alt T' :=
  C.alt_congr fun e he => h _ _ ((C.inGraph_iff G).mp hC e he)

/-- Row terms cancel. -/
theorem alt_row (row : Fin k → ℝ) : C.alt (fun i _ => row i) = 0 := by
  simp [alt]

/-- Column terms cancel. -/
theorem alt_col (col : Fin k → ℝ) : C.alt (fun _ ℓ => col ℓ) = 0 := by
  simp only [alt, sum_sub_distrib]
  rw [C.sum_comp_nextIdx (fun r => col (C.labels r)), sub_self]

/-- **Row-and-column cancellation.** The alternating sum of a row-plus-column table is zero. -/
theorem alt_rowCol (row col : Fin k → ℝ) : C.alt (fun i ℓ => row i + col ℓ) = 0 := by
  have h := C.alt_add (fun i _ => row i) (fun _ ℓ => col ℓ)
  rw [C.alt_row, C.alt_col, add_zero] at h
  exact h

/-- A supported slack table `s i ℓ = row i + col ℓ - T i ℓ` has alternating sum `-alt_C T`. -/
theorem alt_slack (row col : Fin k → ℝ) (T : Fin k → Fin k → ℝ) :
    C.alt (fun i ℓ => row i + col ℓ - T i ℓ) = -C.alt T := by
  have h := C.alt_sub (fun i ℓ => row i + col ℓ) T
  rw [C.alt_rowCol, zero_sub] at h
  exact h

/-- A table is a row-plus-column table. -/
def _root_.LeanAlmostCubic.Section3.Cycles.IsRowColTable {k : ℕ} (T : Fin k → Fin k → ℝ) : Prop :=
  ∃ row col : Fin k → ℝ, ∀ i ℓ, T i ℓ = row i + col ℓ

theorem alt_eq_zero_of_isRowColTable {T : Fin k → Fin k → ℝ} (hT : IsRowColTable T) :
    C.alt T = 0 := by
  obtain ⟨row, col, h⟩ := hT
  rw [show T = fun i ℓ => row i + col ℓ from funext fun i => funext fun ℓ => h i ℓ]
  exact C.alt_rowCol row col

/-! ### Bounds on alternating sums -/

/-- If a nonnegative weight is summed along an injective sequence, the sum is at most the total
weight. -/
theorem _root_.LeanAlmostCubic.Section3.Cycles.sum_comp_le_sum_of_injective {n k : ℕ}
    {f : Fin n → Fin k} (hf : Function.Injective f) {B : Fin k → ℝ} (hB : ∀ ℓ, 0 ≤ B ℓ) :
    ∑ t, B (f t) ≤ ∑ ℓ, B ℓ := by
  rw [← Finset.sum_image (s := univ) (g := f) (fun a _ b _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ℓ _ _ => hB ℓ)

/-- **Column-error bound.** Each label appears at most once as a forward label and at most once
as a backward label, so an error table bounded by `B ℓ` in column `ℓ` has alternating sum at
most `2 ∑ ℓ, B ℓ`. -/
theorem abs_alt_le_two_mul_sum {G : Fin k → Fin k → Prop} (hC : C.InGraph G)
    {E : Fin k → Fin k → ℝ} {B : Fin k → ℝ} (hB0 : ∀ ℓ, 0 ≤ B ℓ)
    (hE : ∀ i ℓ, G i ℓ → |E i ℓ| ≤ B ℓ) :
    |C.alt E| ≤ 2 * ∑ ℓ, B ℓ := by
  have h1 : |C.alt E| ≤ ∑ r : Fin C.len, (B (C.labels r) + B (C.labels (C.nextIdx r))) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact hE _ _ (hC r).1
    · exact hE _ _ (hC r).2
  have h2 : ∑ r : Fin C.len, (B (C.labels r) + B (C.labels (C.nextIdx r))) =
      2 * ∑ r : Fin C.len, B (C.labels r) := by
    rw [sum_add_distrib, C.sum_comp_nextIdx (fun r => B (C.labels r)), two_mul]
  have h3 := sum_comp_le_sum_of_injective C.labels_inj hB0
  rw [h2] at h1
  linarith

/-- The column-error bound with a total budget `S`. With `S = 6e` it gives `12e`. -/
theorem abs_alt_le_two_mul {G : Fin k → Fin k → Prop} (hC : C.InGraph G)
    {E : Fin k → Fin k → ℝ} {B : Fin k → ℝ} {S : ℝ} (hB0 : ∀ ℓ, 0 ≤ B ℓ)
    (hE : ∀ i ℓ, G i ℓ → |E i ℓ| ≤ B ℓ) (hS : ∑ ℓ, B ℓ ≤ S) :
    |C.alt E| ≤ 2 * S := by
  have := C.abs_alt_le_two_mul_sum hC hB0 hE
  linarith

end SimpleBipCycle

/-- The largest error `max_{i : iℓ ∈ G} |E i ℓ|` in column `ℓ`, and `0` if column `ℓ` has no
edge of `G`. -/
noncomputable def colMax {k : ℕ} (G : Fin k → Fin k → Prop) (E : Fin k → Fin k → ℝ)
    (ℓ : Fin k) : ℝ :=
  ⨆ i : {i : Fin k // G i ℓ}, |E i.1 ℓ|

theorem colMax_nonneg {k : ℕ} (G : Fin k → Fin k → Prop) (E : Fin k → Fin k → ℝ) (ℓ : Fin k) :
    0 ≤ colMax G E ℓ :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_le_colMax {k : ℕ} {G : Fin k → Fin k → Prop} (E : Fin k → Fin k → ℝ) {i ℓ : Fin k}
    (h : G i ℓ) : |E i ℓ| ≤ colMax G E ℓ :=
  le_ciSup (f := fun i : {i : Fin k // G i ℓ} => |E i.1 ℓ|) (Set.finite_range _).bddAbove ⟨i, h⟩

namespace SimpleBipCycle

variable {k : ℕ} (C : SimpleBipCycle k)

/-- The column-error bound in the form of Lemma 2: if `∑ ℓ, max_{i : iℓ ∈ G} |E i ℓ| ≤ S` then
`|alt_C E| ≤ 2 S`. -/
theorem abs_alt_le_of_colMax {G : Fin k → Fin k → Prop} (hC : C.InGraph G)
    {E : Fin k → Fin k → ℝ} {S : ℝ} (hS : ∑ ℓ, colMax G E ℓ ≤ S) :
    |C.alt E| ≤ 2 * S :=
  C.abs_alt_le_two_mul hC (colMax_nonneg G E) (fun _ _ h => abs_le_colMax E h) hS

/-- **Slack bound.** If `-u ≤ d ≤ M` on every edge of `C`, then `|alt_C d| ≤ len (M + u)`:
both the forward sum and the backward sum lie in `[-len u, len M]`. -/
theorem abs_alt_le_len_mul_of_bounds {d : Fin k → Fin k → ℝ} {M u : ℝ}
    (hd : ∀ e ∈ C.edges, -u ≤ d e.1 e.2 ∧ d e.1 e.2 ≤ M) :
    |C.alt d| ≤ (C.len : ℝ) * (M + u) := by
  have hF : ∀ r, -u ≤ d (C.buyers r) (C.labels r) ∧ d (C.buyers r) (C.labels r) ≤ M :=
    fun r => hd _ (C.fwdEdge_mem_edges r)
  have hB : ∀ r, -u ≤ d (C.buyers r) (C.labels (C.nextIdx r)) ∧
      d (C.buyers r) (C.labels (C.nextIdx r)) ≤ M :=
    fun r => hd _ (C.bwdEdge_mem_edges r)
  have hF1 : (C.len : ℝ) * (-u) ≤ C.fwdSum d := by
    have := sum_le_sum (s := univ) fun r _ => (hF r).1
    simpa [fwdSum] using this
  have hF2 : C.fwdSum d ≤ (C.len : ℝ) * M := by
    have := sum_le_sum (s := univ) fun r _ => (hF r).2
    simpa [fwdSum] using this
  have hB1 : (C.len : ℝ) * (-u) ≤ C.bwdSum d := by
    have := sum_le_sum (s := univ) fun r _ => (hB r).1
    simpa [bwdSum] using this
  have hB2 : C.bwdSum d ≤ (C.len : ℝ) * M := by
    have := sum_le_sum (s := univ) fun r _ => (hB r).2
    simpa [bwdSum] using this
  rw [C.alt_eq_fwdSum_sub_bwdSum, abs_le]
  constructor <;> nlinarith

/-- **Slack bound.** If `-u ≤ d ≤ M` on every edge of `C`, then `|alt_C d| ≤ k (M + u)`. -/
theorem abs_alt_le_of_bounds {d : Fin k → Fin k → ℝ} {M u : ℝ}
    (hd : ∀ e ∈ C.edges, -u ≤ d e.1 e.2 ∧ d e.1 e.2 ≤ M) :
    |C.alt d| ≤ (k : ℝ) * (M + u) := by
  have h0 := hd _ (C.fwdEdge_mem_edges ⟨0, C.len_pos⟩)
  have hMu : 0 ≤ M + u := by linarith [h0.1, h0.2]
  have hlen : (C.len : ℝ) ≤ k := by exact_mod_cast C.len_le
  exact (C.abs_alt_le_len_mul_of_bounds hd).trans (mul_le_mul_of_nonneg_right hlen hMu)

/-- **Slack bound for nonnegative slacks.** If `0 ≤ s ≤ M` on every edge of `C`, then
`|alt_C s| ≤ len M ≤ k M`. -/
theorem abs_alt_le_of_nonneg {s : Fin k → Fin k → ℝ} {M : ℝ}
    (hs : ∀ e ∈ C.edges, 0 ≤ s e.1 e.2 ∧ s e.1 e.2 ≤ M) :
    |C.alt s| ≤ (k : ℝ) * M := by
  have := C.abs_alt_le_of_bounds (u := 0) (fun e he => by simpa using hs e he)
  simpa using this

theorem abs_alt_le_len_mul_of_nonneg {s : Fin k → Fin k → ℝ} {M : ℝ}
    (hs : ∀ e ∈ C.edges, 0 ≤ s e.1 e.2 ∧ s e.1 e.2 ≤ M) :
    |C.alt s| ≤ (C.len : ℝ) * M := by
  have := C.abs_alt_le_len_mul_of_bounds (u := 0) (fun e he => by simpa using hs e he)
  simpa using this

/-- The slack bound for `d` bounded on the edges of a graph containing `C`. -/
theorem abs_alt_le_of_bounds_of_inGraph {G : Fin k → Fin k → Prop} (hC : C.InGraph G)
    {d : Fin k → Fin k → ℝ} {M u : ℝ} (hd : ∀ i ℓ, G i ℓ → -u ≤ d i ℓ ∧ d i ℓ ≤ M) :
    |C.alt d| ≤ (k : ℝ) * (M + u) :=
  C.abs_alt_le_of_bounds fun e he => hd _ _ ((C.inGraph_iff G).mp hC e he)

end SimpleBipCycle

/-! ## Good spanning edge sets -/

section Graphs

variable {k : ℕ}

/-- The adjacency relation of the bipartite graph of an edge set `G`: buyer `i` (`Sum.inl i`)
and label `ℓ` (`Sum.inr ℓ`) are adjacent exactly when `G i ℓ`. -/
def bipAdj (G : Fin k → Fin k → Prop) : Fin k ⊕ Fin k → Fin k ⊕ Fin k → Prop
  | .inl i, .inr ℓ => G i ℓ
  | .inr ℓ, .inl i => G i ℓ
  | _, _ => False

/-- The bipartite buyer–label graph of an edge set `G` on `Fin k ⊕ Fin k`. -/
def bipGraph (G : Fin k → Fin k → Prop) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj := bipAdj G
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

@[simp] theorem bipGraph_adj_inl_inr {G : Fin k → Fin k → Prop} {i ℓ : Fin k} :
    (bipGraph G).Adj (.inl i) (.inr ℓ) ↔ G i ℓ := Iff.rfl

@[simp] theorem bipGraph_adj_inr_inl {G : Fin k → Fin k → Prop} {i ℓ : Fin k} :
    (bipGraph G).Adj (.inr ℓ) (.inl i) ↔ G i ℓ := Iff.rfl

@[simp] theorem not_bipGraph_adj_inl_inl {G : Fin k → Fin k → Prop} {i i' : Fin k} :
    ¬(bipGraph G).Adj (.inl i) (.inl i') := id

@[simp] theorem not_bipGraph_adj_inr_inr {G : Fin k → Fin k → Prop} {ℓ ℓ' : Fin k} :
    ¬(bipGraph G).Adj (.inr ℓ) (.inr ℓ') := id

theorem bipGraph_adj_inl {G : Fin k → Fin k → Prop} {i : Fin k} {y : Fin k ⊕ Fin k}
    (h : (bipGraph G).Adj (.inl i) y) : ∃ ℓ, y = .inr ℓ ∧ G i ℓ := by
  cases y with
  | inl i' => exact absurd h not_bipGraph_adj_inl_inl
  | inr ℓ => exact ⟨ℓ, rfl, h⟩

theorem bipGraph_adj_inr {G : Fin k → Fin k → Prop} {ℓ : Fin k} {y : Fin k ⊕ Fin k}
    (h : (bipGraph G).Adj (.inr ℓ) y) : ∃ i, y = .inl i ∧ G i ℓ := by
  cases y with
  | inl i => exact ⟨i, rfl, h⟩
  | inr ℓ' => exact absurd h not_bipGraph_adj_inr_inr

/-- The edge set `G` is connected: there is at least one buyer, and there is a walk between any
two vertices of its bipartite graph. -/
def IsBipConnected (G : Fin k → Fin k → Prop) : Prop :=
  1 ≤ k ∧ (bipGraph G).Preconnected

/-- The edge set `G` stays connected after deleting label `j`: between any two vertices other
than `Sum.inr j` there is a walk in the bipartite graph of `G` that avoids `Sum.inr j`. -/
def IsBipConnectedWithoutLabel (G : Fin k → Fin k → Prop) (j : Fin k) : Prop :=
  ∀ u v : Fin k ⊕ Fin k, u ≠ .inr j → v ≠ .inr j →
    ∃ p : (bipGraph G).Walk u v, Sum.inr j ∉ p.support

/-- A spanning edge set is **good** if it is connected and remains connected after deleting any
one label. -/
def IsGoodEdgeSet (G : Fin k → Fin k → Prop) : Prop :=
  IsBipConnected G ∧ ∀ j : Fin k, IsBipConnectedWithoutLabel G j

theorem bipGraph_mono {G G' : Fin k → Fin k → Prop} (h : ∀ i ℓ, G i ℓ → G' i ℓ) :
    bipGraph G ≤ bipGraph G' := by
  intro x y hxy
  cases x <;> cases y
  · exact hxy
  · exact h _ _ hxy
  · exact h _ _ hxy
  · exact hxy

theorem IsBipConnected.mono {G G' : Fin k → Fin k → Prop} (hG : IsBipConnected G)
    (h : ∀ i ℓ, G i ℓ → G' i ℓ) : IsBipConnected G' :=
  ⟨hG.1, fun u v => (hG.2 u v).mono (bipGraph_mono h)⟩

theorem IsBipConnectedWithoutLabel.mono {G G' : Fin k → Fin k → Prop} {j : Fin k}
    (hG : IsBipConnectedWithoutLabel G j) (h : ∀ i ℓ, G i ℓ → G' i ℓ) :
    IsBipConnectedWithoutLabel G' j := by
  intro u v hu hv
  obtain ⟨p, hp⟩ := hG u v hu hv
  refine ⟨p.mapLe (bipGraph_mono h), ?_⟩
  rwa [SimpleGraph.Walk.support_mapLe_eq_support]

/-- Adding edges to a good edge set keeps it good. -/
theorem IsGoodEdgeSet.mono {G G' : Fin k → Fin k → Prop} (hG : IsGoodEdgeSet G)
    (h : ∀ i ℓ, G i ℓ → G' i ℓ) : IsGoodEdgeSet G' :=
  ⟨hG.1.mono h, fun j => (hG.2 j).mono h⟩

/-- The edge set `G` with label `j` deleted. -/
def deleteLabel (G : Fin k → Fin k → Prop) (j : Fin k) : Fin k → Fin k → Prop :=
  fun i ℓ => G i ℓ ∧ ℓ ≠ j

/-- A walk in `G - j` that does not start at `Sum.inr j` never visits `Sum.inr j`. -/
theorem inr_notMem_support_deleteLabel {G : Fin k → Fin k → Prop} {j : Fin k}
    {u v : Fin k ⊕ Fin k} (p : (bipGraph (deleteLabel G j)).Walk u v) (hu : u ≠ .inr j) :
    Sum.inr j ∉ p.support := by
  induction p with
  | nil => simpa using hu.symm
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨fun h => hu h.symm, ih ?_⟩
    rintro rfl
    rename_i u' _
    cases u' with
    | inl i => exact (show deleteLabel G j i j from hadj).2 rfl
    | inr ℓ => exact hadj

/-- Connectivity of `G - j` in the usual sense gives `IsBipConnectedWithoutLabel G j`. -/
theorem isBipConnectedWithoutLabel_of_reachable {G : Fin k → Fin k → Prop} {j : Fin k}
    (h : ∀ u v : Fin k ⊕ Fin k, u ≠ .inr j → v ≠ .inr j →
      (bipGraph (deleteLabel G j)).Reachable u v) :
    IsBipConnectedWithoutLabel G j := by
  intro u v hu hv
  obtain ⟨p⟩ := h u v hu hv
  refine ⟨p.mapLe (bipGraph_mono fun _ _ h => h.1), ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support]
  exact inr_notMem_support_deleteLabel p hu

/-! ### Simple alternating paths -/

/-- A simple alternating path from buyer `i` to buyer `i'`:
`buyers 0 = i, labels 0, buyers 1, labels 1, …, labels (m - 1), buyers m = i'`. -/
structure BuyerPath (G : Fin k → Fin k → Prop) (i i' : Fin k) where
  /-- The number of labels on the path; the path has `2 m` edges. -/
  m : ℕ
  /-- The buyers on the path. -/
  buyers : Fin (m + 1) → Fin k
  /-- The labels on the path. -/
  labels : Fin m → Fin k
  buyers_inj : Function.Injective buyers
  labels_inj : Function.Injective labels
  buyers_zero : buyers 0 = i
  buyers_last : buyers (Fin.last m) = i'
  fwd : ∀ t : Fin m, G (buyers t.castSucc) (labels t)
  bwd : ∀ t : Fin m, G (buyers t.succ) (labels t)

/-- A simple alternating path from buyer `i` to label `ℓ`:
`buyers 0 = i, labels 0, buyers 1, labels 1, …, buyers r, labels r = ℓ`. -/
structure BuyerLabelPath (G : Fin k → Fin k → Prop) (i ℓ : Fin k) where
  /-- The path has `r + 1` buyers, `r + 1` labels, and `2 r + 1` edges. -/
  r : ℕ
  /-- The buyers on the path. -/
  buyers : Fin (r + 1) → Fin k
  /-- The labels on the path. -/
  labels : Fin (r + 1) → Fin k
  buyers_inj : Function.Injective buyers
  labels_inj : Function.Injective labels
  buyers_zero : buyers 0 = i
  labels_last : labels (Fin.last r) = ℓ
  fwd : ∀ t : Fin (r + 1), G (buyers t) (labels t)
  bwd : ∀ t : Fin r, G (buyers t.succ) (labels t.castSucc)

/-- The underlying index of a vertex of the bipartite graph. -/
def vtx : Fin k ⊕ Fin k → Fin k := Sum.elim id id

@[simp] theorem vtx_inl (i : Fin k) : vtx (.inl i) = i := rfl

@[simp] theorem vtx_inr (ℓ : Fin k) : vtx (.inr ℓ) = ℓ := rfl

/-- Along a walk from a buyer, the even steps are buyers and the odd steps are labels. -/
theorem getVert_parity {G : Fin k → Fin k → Prop} {i₀ : Fin k} {y : Fin k ⊕ Fin k}
    (p : (bipGraph G).Walk (.inl i₀) y) (t : ℕ) :
    (2 * t ≤ p.length → ∃ i, p.getVert (2 * t) = .inl i) ∧
      (2 * t + 1 ≤ p.length → ∃ ℓ, p.getVert (2 * t + 1) = .inr ℓ) := by
  induction t with
  | zero =>
    refine ⟨fun _ => ⟨i₀, by simp⟩, fun h => ?_⟩
    have hadj := p.adj_getVert_succ (i := 0) (by omega)
    rw [p.getVert_zero] at hadj
    obtain ⟨ℓ, hℓ, -⟩ := bipGraph_adj_inl hadj
    exact ⟨ℓ, by simpa using hℓ⟩
  | succ t ih =>
    have h1 : 2 * (t + 1) ≤ p.length → ∃ i, p.getVert (2 * (t + 1)) = .inl i := by
      intro h
      obtain ⟨ℓ, hℓ⟩ := ih.2 (by omega)
      have hadj := p.adj_getVert_succ (i := 2 * t + 1) (by omega)
      rw [hℓ] at hadj
      obtain ⟨i, hi, -⟩ := bipGraph_adj_inr hadj
      exact ⟨i, by rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]; exact hi⟩
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := h1 (by omega)
    have hadj := p.adj_getVert_succ (i := 2 * (t + 1)) (by omega)
    rw [hi] at hadj
    obtain ⟨ℓ, hℓ, -⟩ := bipGraph_adj_inl hadj
    exact ⟨ℓ, hℓ⟩

theorem getVert_even_eq {G : Fin k → Fin k → Prop} {i₀ : Fin k} {y : Fin k ⊕ Fin k}
    (p : (bipGraph G).Walk (.inl i₀) y) {t : ℕ} (ht : 2 * t ≤ p.length) :
    p.getVert (2 * t) = .inl (vtx (p.getVert (2 * t))) := by
  obtain ⟨i, hi⟩ := (getVert_parity p t).1 ht
  rw [hi]
  rfl

theorem getVert_odd_eq {G : Fin k → Fin k → Prop} {i₀ : Fin k} {y : Fin k ⊕ Fin k}
    (p : (bipGraph G).Walk (.inl i₀) y) {t : ℕ} (ht : 2 * t + 1 ≤ p.length) :
    p.getVert (2 * t + 1) = .inr (vtx (p.getVert (2 * t + 1))) := by
  obtain ⟨ℓ, hℓ⟩ := (getVert_parity p t).2 ht
  rw [hℓ]
  rfl

/-- A path between two buyers yields a simple alternating `BuyerPath`, whose labels lie on the
path. -/
theorem exists_buyerPath_of_isPath {G : Fin k → Fin k → Prop} {i i' : Fin k}
    (p : (bipGraph G).Walk (.inl i) (.inl i')) (hp : p.IsPath) :
    ∃ P : BuyerPath G i i', ∀ t, (Sum.inr (P.labels t) : Fin k ⊕ Fin k) ∈ p.support := by
  obtain ⟨m, hm⟩ : ∃ m, p.length = 2 * m := by
    rcases Nat.even_or_odd' p.length with ⟨m, hm | hm⟩
    · exact ⟨m, hm⟩
    · exfalso
      obtain ⟨ℓ, hℓ⟩ := (getVert_parity p m).2 (by omega)
      rw [← hm, p.getVert_length] at hℓ
      exact Sum.inl_ne_inr hℓ
  have hb : ∀ t : ℕ, t ≤ m → p.getVert (2 * t) = .inl (vtx (p.getVert (2 * t))) :=
    fun t ht => getVert_even_eq p (by omega)
  have hl : ∀ t : ℕ, t < m → p.getVert (2 * t + 1) = .inr (vtx (p.getVert (2 * t + 1))) :=
    fun t ht => getVert_odd_eq p (by omega)
  refine ⟨{ m := m
            buyers := fun t => vtx (p.getVert (2 * t.val))
            labels := fun t => vtx (p.getVert (2 * t.val + 1))
            buyers_inj := ?_
            labels_inj := ?_
            buyers_zero := ?_
            buyers_last := ?_
            fwd := ?_
            bwd := ?_ }, ?_⟩
  · intro a b hab
    have ha := a.isLt
    have hb' := b.isLt
    have hv : p.getVert (2 * a.val) = p.getVert (2 * b.val) := by
      rw [hb a.val (by omega), hb b.val (by omega)]
      exact congrArg Sum.inl hab
    have := hp.getVert_injOn (show 2 * a.val ≤ p.length by omega)
      (show 2 * b.val ≤ p.length by omega) hv
    exact Fin.ext (by omega)
  · intro a b hab
    have ha := a.isLt
    have hb' := b.isLt
    have hv : p.getVert (2 * a.val + 1) = p.getVert (2 * b.val + 1) := by
      rw [hl a.val ha, hl b.val hb']
      exact congrArg Sum.inr hab
    have := hp.getVert_injOn (show 2 * a.val + 1 ≤ p.length by omega)
      (show 2 * b.val + 1 ≤ p.length by omega) hv
    exact Fin.ext (by omega)
  · simp
  · simp [← hm]
  · intro t
    have ht := t.isLt
    have hadj := p.adj_getVert_succ (i := 2 * t.val) (by omega)
    rw [hb t.val (by omega), hl t.val ht] at hadj
    exact hadj
  · intro t
    have ht := t.isLt
    have hadj := p.adj_getVert_succ (i := 2 * t.val + 1) (by omega)
    rw [show 2 * t.val + 1 + 1 = 2 * (t.val + 1) by ring, hl t.val ht,
      hb (t.val + 1) (by omega)] at hadj
    exact hadj
  · intro t
    have ht := t.isLt
    have hmem := p.getVert_mem_support (2 * t.val + 1)
    rw [hl t.val ht] at hmem
    exact hmem

/-- A path from a buyer to a label yields a simple alternating `BuyerLabelPath`. -/
theorem exists_buyerLabelPath_of_isPath {G : Fin k → Fin k → Prop} {i ℓ : Fin k}
    (p : (bipGraph G).Walk (.inl i) (.inr ℓ)) (hp : p.IsPath) :
    Nonempty (BuyerLabelPath G i ℓ) := by
  obtain ⟨r, hr⟩ : ∃ r, p.length = 2 * r + 1 := by
    rcases Nat.even_or_odd' p.length with ⟨r, hr | hr⟩
    · exfalso
      obtain ⟨i', hi'⟩ := (getVert_parity p r).1 (by omega)
      rw [← hr, p.getVert_length] at hi'
      exact Sum.inr_ne_inl hi'
    · exact ⟨r, hr⟩
  have hb : ∀ t : ℕ, t ≤ r → p.getVert (2 * t) = .inl (vtx (p.getVert (2 * t))) :=
    fun t ht => getVert_even_eq p (by omega)
  have hl : ∀ t : ℕ, t ≤ r → p.getVert (2 * t + 1) = .inr (vtx (p.getVert (2 * t + 1))) :=
    fun t ht => getVert_odd_eq p (by omega)
  refine ⟨{ r := r
            buyers := fun t => vtx (p.getVert (2 * t.val))
            labels := fun t => vtx (p.getVert (2 * t.val + 1))
            buyers_inj := ?_
            labels_inj := ?_
            buyers_zero := ?_
            labels_last := ?_
            fwd := ?_
            bwd := ?_ }⟩
  · intro a b hab
    have ha := a.isLt
    have hb' := b.isLt
    have hv : p.getVert (2 * a.val) = p.getVert (2 * b.val) := by
      rw [hb a.val (by omega), hb b.val (by omega)]
      exact congrArg Sum.inl hab
    have := hp.getVert_injOn (show 2 * a.val ≤ p.length by omega)
      (show 2 * b.val ≤ p.length by omega) hv
    exact Fin.ext (by omega)
  · intro a b hab
    have ha := a.isLt
    have hb' := b.isLt
    have hv : p.getVert (2 * a.val + 1) = p.getVert (2 * b.val + 1) := by
      rw [hl a.val (by omega), hl b.val (by omega)]
      exact congrArg Sum.inr hab
    have := hp.getVert_injOn (show 2 * a.val + 1 ≤ p.length by omega)
      (show 2 * b.val + 1 ≤ p.length by omega) hv
    exact Fin.ext (by omega)
  · simp
  · simp [← hr]
  · intro t
    have ht := t.isLt
    have hadj := p.adj_getVert_succ (i := 2 * t.val) (by omega)
    rw [hb t.val (by omega), hl t.val (by omega)] at hadj
    exact hadj
  · intro t
    have ht := t.isLt
    have hadj := p.adj_getVert_succ (i := 2 * t.val + 1) (by omega)
    rw [show 2 * t.val + 1 + 1 = 2 * (t.val + 1) by ring, hl t.val (by omega),
      hb (t.val + 1) (by omega)] at hadj
    exact hadj

end Graphs

/-! ### Recovering a row-plus-column table along a path -/

section Paths

variable {k : ℕ} {G : Fin k → Fin k → Prop}

/-- Between two buyers joined by a walk there is a simple alternating path. -/
theorem exists_buyerPath {i i' : Fin k} (h : (bipGraph G).Reachable (.inl i) (.inl i')) :
    Nonempty (BuyerPath G i i') := by
  obtain ⟨p⟩ := h
  obtain ⟨P, -⟩ := exists_buyerPath_of_isPath p.bypass p.bypass_isPath
  exact ⟨P⟩

/-- If `G` stays connected after deleting label `j`, then any two buyers are joined by a simple
alternating path in `G` that does not use label `j`. -/
theorem exists_buyerPath_avoiding {j : Fin k} (hG : IsBipConnectedWithoutLabel G j)
    (i i' : Fin k) : ∃ P : BuyerPath G i i', ∀ t, P.labels t ≠ j := by
  obtain ⟨p, hp⟩ := hG (.inl i) (.inl i') Sum.inl_ne_inr Sum.inl_ne_inr
  obtain ⟨P, hP⟩ := exists_buyerPath_of_isPath p.bypass p.bypass_isPath
  refine ⟨P, fun t ht => hp ?_⟩
  have := p.support_bypass_subset_support (hP t)
  rwa [ht] at this

/-- Between a buyer and a label of a connected edge set there is a simple alternating path. -/
theorem exists_buyerLabelPath (hG : IsBipConnected G) (i ℓ : Fin k) :
    Nonempty (BuyerLabelPath G i ℓ) := by
  obtain ⟨p⟩ := hG.2 (.inl i) (.inr ℓ)
  exact exists_buyerLabelPath_of_isPath p.bypass p.bypass_isPath

namespace BuyerPath

variable {i i' : Fin k} (P : BuyerPath G i i')

/-- A simple path visits at most `k` buyers. -/
theorem m_add_one_le : P.m + 1 ≤ k := by
  simpa using Fintype.card_le_of_injective P.buyers P.buyers_inj

/-- A simple path between two distinct buyers uses at least one label. -/
theorem one_le_m (h : i ≠ i') : 1 ≤ P.m := by
  rcases Nat.eq_zero_or_pos P.m with h0 | h0
  · exfalso
    apply h
    have h1 := P.buyers_zero
    have h2 := P.buyers_last
    have h3 : (0 : Fin (P.m + 1)) = Fin.last P.m := Fin.ext (by simp [h0])
    rw [h3] at h1
    exact h1.symm.trans h2
  · exact h0

/-- Telescoping along the buyers of the path. -/
theorem sum_sub_succ (f : Fin k → ℝ) :
    ∑ t : Fin P.m, (f (P.buyers t.castSucc) - f (P.buyers t.succ)) = f i - f i' := by
  have h1 := Fin.sum_univ_succ (fun t => f (P.buyers t))
  have h2 := Fin.sum_univ_castSucc (fun t => f (P.buyers t))
  rw [P.buyers_zero] at h1
  rw [P.buyers_last] at h2
  rw [sum_sub_distrib]
  linarith

end BuyerPath

namespace BuyerLabelPath

variable {i ℓ : Fin k} (P : BuyerLabelPath G i ℓ)

/-- A simple path visits at most `k` buyers. -/
theorem r_add_one_le : P.r + 1 ≤ k := by
  simpa using Fintype.card_le_of_injective P.buyers P.buyers_inj

/-- The path has `2 r + 1 ≤ 2 k - 1` edges. -/
theorem length_le : 2 * P.r + 1 ≤ 2 * k - 1 := by
  have := P.r_add_one_le
  omega

/-- The alternating sum of a table along the path: entries on the edges `(buyers t, labels t)`
minus entries on the edges `(buyers (t + 1), labels t)`. -/
def altSum (T : Fin k → Fin k → ℝ) : ℝ :=
  ∑ t : Fin (P.r + 1), T (P.buyers t) (P.labels t) -
    ∑ t : Fin P.r, T (P.buyers t.succ) (P.labels t.castSucc)

/-- Along the path, a row-plus-column table telescopes to its entry at the two ends. -/
theorem altSum_rowCol (row col : Fin k → ℝ) :
    P.altSum (fun i' ℓ' => row i' + col ℓ') = row i + col ℓ := by
  have h1 := Fin.sum_univ_succ (fun t => row (P.buyers t))
  have h2 := Fin.sum_univ_castSucc (fun t => col (P.labels t))
  rw [P.buyers_zero] at h1
  rw [P.labels_last] at h2
  simp only [altSum, sum_add_distrib]
  linarith

/-- **Recovering an entry along the path.** If a table `T` agrees with `row i' + col ℓ'` on the
edges of `G`, then `row i + col ℓ` is the alternating sum of `T` along the path. -/
theorem rowCol_eq_altSum {row col : Fin k → ℝ} {T : Fin k → Fin k → ℝ}
    (hT : ∀ i' ℓ', G i' ℓ' → T i' ℓ' = row i' + col ℓ') :
    row i + col ℓ = P.altSum T := by
  rw [← P.altSum_rowCol row col, altSum, altSum]
  congr 1
  · exact sum_congr rfl fun t _ => (hT _ _ (P.fwd t)).symm
  · exact sum_congr rfl fun t _ => (hT _ _ (P.bwd t)).symm

/-- A row-plus-column table equals its alternating sum along the path. -/
theorem eq_altSum {T : Fin k → Fin k → ℝ} (hT : IsRowColTable T) : T i ℓ = P.altSum T := by
  obtain ⟨row, col, h⟩ := hT
  rw [h]
  exact P.rowCol_eq_altSum fun i' ℓ' _ => h i' ℓ'

/-- If `|T| ≤ A + B ℓ'` on every edge of `G` in column `ℓ'`, then the alternating sum along the
path is at most `(2 r + 1) A + 2 ∑ ℓ', B ℓ'`, since the path uses each column at most twice. -/
theorem abs_altSum_le {T : Fin k → Fin k → ℝ} {A : ℝ} {B : Fin k → ℝ}
    (hB : ∀ ℓ', 0 ≤ B ℓ') (hE : ∀ i' ℓ', G i' ℓ' → |T i' ℓ'| ≤ A + B ℓ') :
    |P.altSum T| ≤ (2 * P.r + 1 : ℝ) * A + 2 * ∑ ℓ', B ℓ' := by
  have h1 : |∑ t : Fin (P.r + 1), T (P.buyers t) (P.labels t)| ≤
      ∑ t : Fin (P.r + 1), (A + B (P.labels t)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => hE _ _ (P.fwd t))
  have h2 : |∑ t : Fin P.r, T (P.buyers t.succ) (P.labels t.castSucc)| ≤
      ∑ t : Fin P.r, (A + B (P.labels t.castSucc)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => hE _ _ (P.bwd t))
  have h3 : ∑ t : Fin (P.r + 1), (A + B (P.labels t)) =
      (P.r + 1 : ℝ) * A + ∑ t : Fin (P.r + 1), B (P.labels t) := by
    simp [sum_add_distrib]
  have h4 : ∑ t : Fin P.r, (A + B (P.labels t.castSucc)) =
      (P.r : ℝ) * A + ∑ t : Fin P.r, B (P.labels t.castSucc) := by
    simp [sum_add_distrib]
  have h5 := Fin.sum_univ_castSucc (fun t => B (P.labels t))
  have h6 := hB (P.labels (Fin.last P.r))
  have h7 := sum_comp_le_sum_of_injective P.labels_inj hB
  have h8 := abs_sub (∑ t : Fin (P.r + 1), T (P.buyers t) (P.labels t))
    (∑ t : Fin P.r, T (P.buyers t.succ) (P.labels t.castSucc))
  rw [altSum]
  linarith

/-- The bound of `abs_altSum_le` with `2 r + 1 ≤ 2 k - 1`. -/
theorem abs_altSum_le' {T : Fin k → Fin k → ℝ} {A : ℝ} {B : Fin k → ℝ} (hA : 0 ≤ A)
    (hB : ∀ ℓ', 0 ≤ B ℓ') (hE : ∀ i' ℓ', G i' ℓ' → |T i' ℓ'| ≤ A + B ℓ') :
    |P.altSum T| ≤ (2 * k - 1 : ℝ) * A + 2 * ∑ ℓ', B ℓ' := by
  have hr : (P.r + 1 : ℝ) ≤ k := by exact_mod_cast P.r_add_one_le
  have h := P.abs_altSum_le hB hE
  have : (2 * P.r + 1 : ℝ) * A ≤ (2 * k - 1 : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  linarith

end BuyerLabelPath

/-- **Path recovery.** In a connected edge set `G`, between any buyer `i` and label `ℓ` there is a
simple alternating path with `2 r + 1 ≤ 2 k - 1` edges along which every table that agrees
with a row-plus-column table on `G` recovers that table's entry at `(i, ℓ)`. -/
theorem exists_path_recovery (hG : IsBipConnected G) (i ℓ : Fin k) :
    ∃ P : BuyerLabelPath G i ℓ, 2 * P.r + 1 ≤ 2 * k - 1 ∧
      ∀ (row col : Fin k → ℝ) (T : Fin k → Fin k → ℝ),
        (∀ i' ℓ', G i' ℓ' → T i' ℓ' = row i' + col ℓ') → row i + col ℓ = P.altSum T := by
  obtain ⟨P⟩ := exists_buyerLabelPath hG i ℓ
  exact ⟨P, P.length_le, fun _ _ _ hT => P.rowCol_eq_altSum hT⟩

/-- **Path recovery bound.** Let `G` be connected and let `T` agree with `row i + col ℓ` on the
edges of `G`. If `|T| ≤ A + B ℓ` on every edge of `G` in column `ℓ`, then everywhere
`|row i + col ℓ| ≤ (2 k - 1) A + 2 ∑ ℓ, B ℓ`. With `A = 2u` and `∑ ℓ, B ℓ = 12 e` this is the
bound `4 k u + 24 e` of Lemma 2. -/
theorem abs_rowCol_le_of_isBipConnected (hG : IsBipConnected G) {row col : Fin k → ℝ}
    {T : Fin k → Fin k → ℝ} {A : ℝ} {B : Fin k → ℝ} (hA : 0 ≤ A) (hB : ∀ ℓ, 0 ≤ B ℓ)
    (hT : ∀ i ℓ, G i ℓ → T i ℓ = row i + col ℓ) (hE : ∀ i ℓ, G i ℓ → |T i ℓ| ≤ A + B ℓ)
    (i ℓ : Fin k) :
    |row i + col ℓ| ≤ (2 * k - 1 : ℝ) * A + 2 * ∑ ℓ', B ℓ' := by
  obtain ⟨P⟩ := exists_buyerLabelPath hG i ℓ
  rw [P.rowCol_eq_altSum hT]
  exact P.abs_altSum_le' hA hB hE

/-- The path recovery bound with the cruder factor `2 k`. -/
theorem abs_rowCol_le_of_isBipConnected' (hG : IsBipConnected G) {row col : Fin k → ℝ}
    {T : Fin k → Fin k → ℝ} {A : ℝ} {B : Fin k → ℝ} (hA : 0 ≤ A) (hB : ∀ ℓ, 0 ≤ B ℓ)
    (hT : ∀ i ℓ, G i ℓ → T i ℓ = row i + col ℓ) (hE : ∀ i ℓ, G i ℓ → |T i ℓ| ≤ A + B ℓ)
    (i ℓ : Fin k) :
    |row i + col ℓ| ≤ 2 * (k : ℝ) * A + 2 * ∑ ℓ', B ℓ' := by
  have h := abs_rowCol_le_of_isBipConnected hG hA hB hT hE i ℓ
  nlinarith

/-- The path recovery bound for a row-plus-column table `T`. -/
theorem abs_le_of_isRowColTable (hG : IsBipConnected G) {T : Fin k → Fin k → ℝ}
    (hT : IsRowColTable T) {A : ℝ} {B : Fin k → ℝ} (hA : 0 ≤ A) (hB : ∀ ℓ, 0 ≤ B ℓ)
    (hE : ∀ i ℓ, G i ℓ → |T i ℓ| ≤ A + B ℓ) (i ℓ : Fin k) :
    |T i ℓ| ≤ (2 * k - 1 : ℝ) * A + 2 * ∑ ℓ', B ℓ' := by
  obtain ⟨row, col, h⟩ := hT
  rw [h]
  exact abs_rowCol_le_of_isBipConnected hG hA hB (fun i ℓ _ => h i ℓ) hE i ℓ

end Paths

/-! ## The visible cycle of a disagreement -/

section Visible

variable {k : ℕ}

/-- The single-column table with entry `z i` in column `ℓ` of row `i`, and zero elsewhere. -/
def colTable (ℓ : Fin k) (z : Fin k → ℝ) : Fin k → Fin k → ℝ :=
  fun i ℓ' => if ℓ' = ℓ then z i else 0

namespace SimpleBipCycle

variable (C : SimpleBipCycle k)

/-- Column `ℓ`'s contribution `a_ℓ` to `alt_C` of the table with entry `z i` in every column of
row `i`, i.e. the alternating sum of the single-column table `colTable ℓ z`. -/
def colContrib (z : Fin k → ℝ) (ℓ : Fin k) : ℝ := C.alt (colTable ℓ z)

theorem colContrib_eq (z : Fin k → ℝ) (ℓ : Fin k) :
    C.colContrib z ℓ = ∑ r, ((if C.labels r = ℓ then z (C.buyers r) else 0) -
      (if C.labels (C.nextIdx r) = ℓ then z (C.buyers r) else 0)) := rfl

/-- The column contributions sum to zero, by row cancellation. -/
theorem sum_colContrib (z : Fin k → ℝ) : ∑ ℓ, C.colContrib z ℓ = 0 := by
  have h : (fun i ℓ' => ∑ ℓ ∈ univ, colTable ℓ z i ℓ') = fun i _ => z i := by
    funext i ℓ'
    simp [colTable]
  have h' := C.alt_sum univ (fun ℓ => colTable ℓ z)
  rw [h, C.alt_row] at h'
  exact h'.symm

/-- Adding `z` to column `j` and `-z` to column `ℓ` changes the alternating sum by
`a_j - a_ℓ`. -/
theorem alt_moveTable (z : Fin k → ℝ) (j ℓ : Fin k) :
    C.alt (fun i ℓ' => (if ℓ' = j then z i else 0) - (if ℓ' = ℓ then z i else 0)) =
      C.colContrib z j - C.colContrib z ℓ :=
  C.alt_sub (colTable j z) (colTable ℓ z)

/-- The contribution of a label on the cycle is the difference of `z` at its two buyers. -/
theorem colContrib_labels_nextIdx (z : Fin k → ℝ) (r : Fin C.len) :
    C.colContrib z (C.labels (C.nextIdx r)) = z (C.buyers (C.nextIdx r)) - z (C.buyers r) := by
  simp [colContrib_eq, C.labels_inj.eq_iff, C.nextIdx_injective.eq_iff, sum_sub_distrib]

/-- A label off the cycle contributes nothing. -/
theorem colContrib_of_forall_ne (z : Fin k → ℝ) {ℓ : Fin k} (h : ∀ r, C.labels r ≠ ℓ) :
    C.colContrib z ℓ = 0 := by
  simp [colContrib_eq, h]

end SimpleBipCycle

/-- Closing a simple path between buyers `i₁ ≠ i₂` that avoids label `j` into a cycle through
`j`: the cycle is `j, i₁, labels 0, buyers 1, …, labels (m - 1), i₂, j`. -/
def closeCycle {G : Fin k → Fin k → Prop} {i₁ i₂ j : Fin k} (P : BuyerPath G i₁ i₂)
    (hne : i₁ ≠ i₂) (hP : ∀ t, P.labels t ≠ j) : SimpleBipCycle k where
  len := P.m + 1
  two_le_len := by have := P.one_le_m hne; omega
  buyers := P.buyers
  buyers_inj := P.buyers_inj
  labels := (Fin.cons j P.labels : Fin (P.m + 1) → Fin k)
  labels_inj := Fin.cons_injective_iff.mpr ⟨fun ⟨t, ht⟩ => hP t ht, P.labels_inj⟩

section closeCycle

variable {G : Fin k → Fin k → Prop} {i₁ i₂ j : Fin k} (P : BuyerPath G i₁ i₂)
  (hne : i₁ ≠ i₂) (hP : ∀ t, P.labels t ≠ j)

theorem closeCycle_nextIdx_last :
    (closeCycle P hne hP).nextIdx (Fin.last P.m) = (0 : Fin (P.m + 1)) := by
  apply Fin.ext
  exact (closeCycle P hne hP).nextIdx_val_of_eq (by simp [closeCycle])

theorem closeCycle_labels_zero : (closeCycle P hne hP).labels (0 : Fin (P.m + 1)) = j := rfl

/-- The closed cycle lies in `G` once `i₁` and `i₂` are both adjacent to `j`. -/
theorem closeCycle_inGraph (h₁ : G i₁ j) (h₂ : G i₂ j) :
    (closeCycle P hne hP).InGraph G := by
  intro r
  constructor
  · rcases Fin.eq_zero_or_eq_succ (n := P.m) r with h | ⟨s, h⟩
    · subst h
      show G (P.buyers 0) j
      rw [P.buyers_zero]
      exact h₁
    · subst h
      show G (P.buyers s.succ) ((Fin.cons j P.labels : Fin (P.m + 1) → Fin k) s.succ)
      rw [Fin.cons_succ]
      exact P.bwd s
  · have hr : r.val < P.m + 1 := r.isLt
    rcases Nat.lt_or_ge r.val P.m with h | h
    · have hn : (closeCycle P hne hP).nextIdx r = (⟨r.val, h⟩ : Fin P.m).succ := by
        apply Fin.ext
        rw [(closeCycle P hne hP).nextIdx_val_of_lt (by simp [closeCycle]; omega)]
        simp
      rw [hn]
      show G (P.buyers r)
        ((Fin.cons j P.labels : Fin (P.m + 1) → Fin k) (⟨r.val, h⟩ : Fin P.m).succ)
      rw [Fin.cons_succ]
      exact P.fwd ⟨r.val, h⟩
    · have hr' : r = Fin.last P.m := Fin.ext (by simp; omega)
      subst hr'
      rw [closeCycle_nextIdx_last]
      show G (P.buyers (Fin.last P.m)) j
      rw [P.buyers_last]
      exact h₂

/-- In the closed cycle, the contribution of `j` is `z i₁ - z i₂`. -/
theorem closeCycle_colContrib (z : Fin k → ℝ) :
    (closeCycle P hne hP).colContrib z j = z i₁ - z i₂ := by
  have h := (closeCycle P hne hP).colContrib_labels_nextIdx z (Fin.last P.m)
  rw [closeCycle_nextIdx_last] at h
  exact h.trans (by rw [show (closeCycle P hne hP).buyers = P.buyers from rfl,
    P.buyers_zero, P.buyers_last])

end closeCycle

/-- A cycle on which a change of placement by a value vector `z` of range at least `g` is
visible: two distinct buyers `i₁, i₂` sharing the label `j` with `z i₁ - z i₂ ≥ g/(k-1)`, closed
into a simple cycle `C` in `H` through `j` whose column contribution at `j` is `z i₁ - z i₂`. -/
structure VisibleCycle (H : Fin k → Fin k → Prop) (z : Fin k → ℝ) (g : ℝ) where
  /-- The cycle. -/
  C : SimpleBipCycle k
  /-- The shared label. -/
  j : Fin k
  /-- The first buyer at `j`. -/
  i₁ : Fin k
  /-- The second buyer at `j`. -/
  i₂ : Fin k
  inGraph : C.InGraph H
  ne : i₁ ≠ i₂
  adj₁ : H i₁ j
  adj₂ : H i₂ j
  gap : g / ((k : ℝ) - 1) ≤ z i₁ - z i₂
  colContrib_j : C.colContrib z j = z i₁ - z i₂

/-- **The visible cycle.** If `H` is good and `z` has range at least `g > 0`, then a simple
path in `H` between the extreme buyers contains two buyers sharing a label `j` whose values
differ by at least `g/(k-1)`. Joining them by a simple path in `H - j` and adding the two
incidences at `j` closes a simple cycle in `H` with `a_j ≥ g/(k-1)`. -/
theorem exists_visibleCycle {H : Fin k → Fin k → Prop} (hH : IsGoodEdgeSet H)
    {z : Fin k → ℝ} {g : ℝ} (hg : 0 < g) {imax imin : Fin k} (hz : g ≤ z imax - z imin) :
    Nonempty (VisibleCycle H z g) := by
  have hne : imax ≠ imin := by
    rintro rfl
    simp only [sub_self] at hz
    linarith
  obtain ⟨P⟩ := exists_buyerPath (hH.1.2 (.inl imax) (.inl imin))
  have hm1 := P.one_le_m hne
  have hmk := P.m_add_one_le
  have htel := P.sum_sub_succ z
  obtain ⟨t, ht⟩ : ∃ t : Fin P.m, g / P.m ≤ z (P.buyers t.castSucc) - z (P.buyers t.succ) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ t : Fin P.m, (z (P.buyers t.castSucc) - z (P.buyers t.succ)) <
        ∑ _t : Fin P.m, g / P.m :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun t _ => hcon t
    have hmpos : (P.m : ℝ) ≠ 0 := by
      have : (0 : ℝ) < P.m := by exact_mod_cast hm1
      exact this.ne'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hmpos] at hlt
    linarith
  have hgap : g / ((k : ℝ) - 1) ≤ z (P.buyers t.castSucc) - z (P.buyers t.succ) := by
    have hm : (P.m : ℝ) ≤ k - 1 := by
      have : (P.m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
      linarith
    have hmpos : (0 : ℝ) < P.m := by exact_mod_cast hm1
    exact (div_le_div_of_nonneg_left hg.le hmpos hm).trans ht
  have hne12 : P.buyers t.castSucc ≠ P.buyers t.succ := fun h =>
    (Fin.castSucc_lt_succ : t.castSucc < t.succ).ne (P.buyers_inj h)
  obtain ⟨Q, hQ⟩ := exists_buyerPath_avoiding (hH.2 (P.labels t)) (P.buyers t.castSucc)
    (P.buyers t.succ)
  exact ⟨{ C := closeCycle Q hne12 hQ
           j := P.labels t
           i₁ := P.buyers t.castSucc
           i₂ := P.buyers t.succ
           inGraph := closeCycle_inGraph Q hne12 hQ (P.fwd t) (P.bwd t)
           ne := hne12
           adj₁ := P.fwd t
           adj₂ := P.bwd t
           gap := hgap
           colContrib_j := closeCycle_colContrib Q hne12 hQ z }⟩

/-- `exists_visibleCycle` with the range hypothesis stated existentially. -/
theorem exists_visibleCycle' {H : Fin k → Fin k → Prop} (hH : IsGoodEdgeSet H)
    {z : Fin k → ℝ} {g : ℝ} (hg : 0 < g) (hz : ∃ imax imin, g ≤ z imax - z imin) :
    Nonempty (VisibleCycle H z g) := by
  obtain ⟨imax, imin, h⟩ := hz
  exact exists_visibleCycle hH hg h

/-- If some entry of a vector with sum zero is positive, then another entry is nonpositive. -/
theorem exists_ne_nonpos_of_sum_eq_zero {a : Fin k → ℝ} (ha : ∑ ℓ, a ℓ = 0) {j : Fin k}
    (hj : 0 < a j) : ∃ ℓ, ℓ ≠ j ∧ a ℓ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ∑ ℓ, a ℓ := by
    refine sum_pos (fun ℓ _ => ?_) ⟨j, mem_univ j⟩
    by_cases h : ℓ = j
    · rw [h]
      exact hj
    · exact hcon ℓ h
  linarith

/-- If `|a j - a ℓ| ≥ D`, then every entry is at distance at least `D/2` from `a j` or `a ℓ`. -/
theorem exists_abs_sub_ge_half {a : Fin k → ℝ} {j ℓ : Fin k} {D : ℝ} (h : D ≤ |a j - a ℓ|)
    (p₀ : Fin k) : ∃ ℓ', D / 2 ≤ |a p₀ - a ℓ'| := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon j
  have h2 := hcon ℓ
  have h3 := abs_sub_le (a j) (a p₀) (a ℓ)
  rw [abs_sub_comm (a j) (a p₀)] at h3
  linarith

namespace VisibleCycle

variable {H : Fin k → Fin k → Prop} {z : Fin k → ℝ} {g : ℝ} (V : VisibleCycle H z g)

theorem two_le_k (V : VisibleCycle H z g) : 2 ≤ k := by
  by_contra h
  have h1 := V.i₁.isLt
  have h2 := V.i₂.isLt
  exact V.ne (Fin.ext (by omega))

theorem gap_pos (V : VisibleCycle H z g) (hg : 0 < g) : 0 < g / ((k : ℝ) - 1) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast V.two_le_k
  exact div_pos hg (by linarith)

/-- The column contributions sum to zero. -/
theorem sum_colContrib : ∑ ℓ, V.C.colContrib z ℓ = 0 := V.C.sum_colContrib z

/-- `a_j ≥ g/(k-1)`. -/
theorem le_colContrib_j : g / ((k : ℝ) - 1) ≤ V.C.colContrib z V.j := by
  rw [V.colContrib_j]
  exact V.gap

/-- `|a_j| = |z i₁ - z i₂| ≥ g/(k-1)`. -/
theorem le_abs_colContrib_j : g / ((k : ℝ) - 1) ≤ |V.C.colContrib z V.j| :=
  V.le_colContrib_j.trans (le_abs_self _)

/-- **For Proposition 1.** Some other label `ℓ` has contribution of the opposite weak sign to
`a_j`, so `a_j - a_ℓ ≥ g/(k-1)`. -/
theorem exists_opposite (hg : 0 < g) :
    ∃ ℓ, ℓ ≠ V.j ∧ V.C.colContrib z ℓ ≤ 0 ∧
      g / ((k : ℝ) - 1) ≤ V.C.colContrib z V.j - V.C.colContrib z ℓ := by
  obtain ⟨ℓ, hℓ, hneg⟩ := exists_ne_nonpos_of_sum_eq_zero V.sum_colContrib
    ((V.gap_pos hg).trans_le V.le_colContrib_j)
  exact ⟨ℓ, hℓ, hneg, by linarith [V.le_colContrib_j]⟩

/-- **For Proposition 1.** `∃ ℓ ≠ j, |a_j - a_ℓ| ≥ g/(k-1)`. -/
theorem exists_ne_le_abs_sub (hg : 0 < g) :
    ∃ ℓ, ℓ ≠ V.j ∧ g / ((k : ℝ) - 1) ≤ |V.C.colContrib z V.j - V.C.colContrib z ℓ| := by
  obtain ⟨ℓ, hℓ, -, h⟩ := V.exists_opposite hg
  exact ⟨ℓ, hℓ, h.trans (le_abs_self _)⟩

/-- **For Proposition 1.** Moving `z` from column `ℓ` to column `j` changes `alt_C` by
`a_j - a_ℓ`. -/
theorem alt_moveTable (ℓ : Fin k) :
    V.C.alt (fun i ℓ' => (if ℓ' = V.j then z i else 0) - (if ℓ' = ℓ then z i else 0)) =
      V.C.colContrib z V.j - V.C.colContrib z ℓ :=
  V.C.alt_moveTable z V.j ℓ

/-- **For Proposition 2.** For every label `p₀` some target `ℓ` satisfies
`|a_{p₀} - a_ℓ| ≥ g/(2k)`. -/
theorem exists_target (hg : 0 < g) (p₀ : Fin k) :
    ∃ ℓ, g / (2 * (k : ℝ)) ≤ |V.C.colContrib z p₀ - V.C.colContrib z ℓ| := by
  obtain ⟨ℓ, -, h⟩ := V.exists_ne_le_abs_sub hg
  obtain ⟨ℓ', h'⟩ := exists_abs_sub_ge_half h p₀
  refine ⟨ℓ', le_trans ?_ h'⟩
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast V.two_le_k
  rw [div_div]
  exact div_le_div_of_nonneg_left hg.le (by nlinarith) (by nlinarith)

end VisibleCycle

end Visible

end LeanAlmostCubic.Section3.Cycles
