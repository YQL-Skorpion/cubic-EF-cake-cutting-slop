import Mathlib

/-!
# Section 3.2: Counting enough surviving paths

Formalization of Section 3.2 of `good_docs/near_cubic.tex` (PDF p. 6), together with the
sink-component split of Section 4.1 and the initial `log Z` bound used in Section 5.

Main results:
* `isElementaryAt_iff`: being elementary does not depend on the matching;
* `exists_sink_of_not_isElementary`: a non-elementary graph has a closed proper set of pairs;
* `isGoodFinset_of_isElementary`: for an elementary graph, the full edge set is good;
* `Z_val_eq_sum_subWeight`: Cauchy–Binet, `Z(G) = ∑_{H ⊆ G} L_*^{|H|} det (A_H A_Hᵀ)`;
* `Z_val_split`, `Z_val_division`: the weight factors across divisions;
* `log_Z_val_le`: initially `log Z(G) ≤ 40 n log (2n)`;
* `good_weight_gt_63_64`: **Lemma 1**, good sets carry more than `63/64` of `Z(G)`.
-/

namespace LeanAlmostCubic.Section3

open Relation

/-! ### Bipartite connectivity and good edge sets -/

/-- The edge relation of a finite edge set: buyer `i` and label `j` are joined. -/
def Finset.toRel {k : ℕ} (E : Finset (Fin k × Fin k)) : Fin k → Fin k → Prop :=
  fun i j => (i, j) ∈ E

/-- Adjacency in the bipartite graph on buyers (`inl`) and labels (`inr`). -/
def bipAdj {k : ℕ} (E : Finset (Fin k × Fin k)) (u v : Fin k ⊕ Fin k) : Prop :=
  ∃ i j, (i, j) ∈ E ∧ ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i))

/-- The bipartite graph of `E` is connected (and has at least one buyer). -/
def IsBipConnected (k : ℕ) (E : Finset (Fin k × Fin k)) : Prop :=
  1 ≤ k ∧ ∀ u v : Fin k ⊕ Fin k, ReflTransGen (bipAdj E) u v

/-- After deleting label `j₀`, the remaining buyers and labels are still connected. -/
def IsBipConnectedWithoutLabel (k : ℕ) (E : Finset (Fin k × Fin k)) (j₀ : Fin k) : Prop :=
  ∀ u v : Fin k ⊕ Fin k, u ≠ .inr j₀ → v ≠ .inr j₀ →
    ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ j₀))) u v

/-- A good edge set: connected, and connected after deleting any single label. -/
def IsGoodFinset (k : ℕ) (E : Finset (Fin k × Fin k)) : Prop :=
  IsBipConnected k E ∧ ∀ j₀ : Fin k, IsBipConnectedWithoutLabel k E j₀

lemma bipAdj_symm {k : ℕ} (E : Finset (Fin k × Fin k)) {u v : Fin k ⊕ Fin k}
    (h : bipAdj E u v) : bipAdj E v u := by
  obtain ⟨i, j, hij, h | h⟩ := h
  · exact ⟨i, j, hij, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨i, j, hij, Or.inl ⟨h.2, h.1⟩⟩

lemma reflTransGen_bipAdj_symm {k : ℕ} (E : Finset (Fin k × Fin k)) {u v : Fin k ⊕ Fin k}
    (h : ReflTransGen (bipAdj E) u v) : ReflTransGen (bipAdj E) v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih => exact (ReflTransGen.single (bipAdj_symm E hab)).trans ih

lemma bipAdj_mono {k : ℕ} {E E' : Finset (Fin k × Fin k)} (hE : E ⊆ E')
    {u v : Fin k ⊕ Fin k} (h : bipAdj E u v) : bipAdj E' u v := by
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨i, j, hE hij, h⟩

lemma reflTransGen_bipAdj_mono {k : ℕ} {E E' : Finset (Fin k × Fin k)} (hE : E ⊆ E')
    {u v : Fin k ⊕ Fin k} (h : ReflTransGen (bipAdj E) u v) : ReflTransGen (bipAdj E') u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (bipAdj_mono hE hab)

lemma bipAdj_inl_inr {k : ℕ} {E : Finset (Fin k × Fin k)} {i j : Fin k} (h : (i, j) ∈ E) :
    bipAdj E (.inl i) (.inr j) :=
  ⟨i, j, h, Or.inl ⟨rfl, rfl⟩⟩

lemma bipAdj_inr_inl {k : ℕ} {E : Finset (Fin k × Fin k)} {i j : Fin k} (h : (i, j) ∈ E) :
    bipAdj E (.inr j) (.inl i) :=
  ⟨i, j, h, Or.inr ⟨rfl, rfl⟩⟩

/-- If a set of vertices contains a vertex but not another vertex connected to it, then some
edge of `E` has exactly one endpoint in the set. -/
lemma exists_crossing_edge {k : ℕ} {E : Finset (Fin k × Fin k)} (C : Fin k ⊕ Fin k → Prop)
    {u v : Fin k ⊕ Fin k} (hu : C u) (hv : ¬ C v) (huv : ReflTransGen (bipAdj E) u v) :
    ∃ e ∈ E, ¬ (C (.inl e.1) ↔ C (.inr e.2)) := by
  by_contra hcon
  push Not at hcon
  have hCv : C v := by
    clear hv
    induction huv with
    | refl => exact hu
    | tail _ hab ih =>
      obtain ⟨i, j, hij, h | h⟩ := hab
      · rw [h.2]; rw [h.1] at ih; exact (hcon _ hij).1 ih
      · rw [h.2]; rw [h.1] at ih; exact (hcon _ hij).2 ih
  exact hv hCv

/-! ### Elementary graphs -/

section Elementary

variable {k : ℕ}

/-- Contract the pairs of the matching `M` and direct each open edge `(i, ℓ)` from the pair of
`i` to the pair of `ℓ`, i.e. to buyer `M.symm ℓ`. -/
def dirAdj (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) (i i' : Fin k) : Prop :=
  (i, M i') ∈ G

/-- The contracted digraph is strongly connected. -/
def IsElementaryAt (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) : Prop :=
  ∀ i i' : Fin k, ReflTransGen (dirAdj G M) i i'

/-- An open graph is elementary: it has a perfect matching, and the contracted digraph is
strongly connected for every perfect matching. -/
def IsElementary (k : ℕ) (G : Finset (Fin k × Fin k)) : Prop :=
  (∃ M : Equiv.Perm (Fin k), ∀ i, (i, M i) ∈ G) ∧
    ∀ M : Equiv.Perm (Fin k), (∀ i, (i, M i) ∈ G) → IsElementaryAt G M

lemma dirAdj_symm_apply {G : Finset (Fin k × Fin k)} {M : Equiv.Perm (Fin k)} {i ℓ : Fin k}
    (h : (i, ℓ) ∈ G) : dirAdj G M i (M.symm ℓ) := by
  simpa [dirAdj] using h

/-- Each other matching `M'` stays within the strong components of the digraph of `M`: the arc
from `i` to the pair of `M' i` can be followed back to `i` along the alternating cycle. -/
theorem matching_step_returns (G : Finset (Fin k × Fin k)) (M M' : Equiv.Perm (Fin k))
    (hM' : ∀ i, (i, M' i) ∈ G) (i : Fin k) :
    dirAdj G M i (M.symm (M' i)) ∧ ReflTransGen (dirAdj G M) (M.symm (M' i)) i := by
  set σ : Equiv.Perm (Fin k) := M'.trans M.symm with hσ
  have hstep : ∀ x, dirAdj G M x (σ x) := fun x => dirAdj_symm_apply (hM' x)
  refine ⟨hstep i, ?_⟩
  have hpath : ∀ m : ℕ, ReflTransGen (dirAdj G M) (σ i) ((σ ^ (m + 1)) i) := by
    intro m
    induction m with
    | zero => rw [zero_add, pow_one]
    | succ m ih =>
      refine ih.tail ?_
      rw [pow_succ' σ (m + 1), Equiv.Perm.mul_apply]
      exact hstep _
  have hpos := orderOf_pos σ
  have h := hpath (orderOf σ - 1)
  rwa [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Equiv.Perm.one_apply] at h

/-- Reachability in the digraph of one perfect matching implies reachability in the digraph of
any other. -/
theorem reflTransGen_dirAdj_of_matching (G : Finset (Fin k × Fin k))
    {M M' : Equiv.Perm (Fin k)} (hM : ∀ i, (i, M i) ∈ G) {i i' : Fin k}
    (h : ReflTransGen (dirAdj G M) i i') : ReflTransGen (dirAdj G M') i i' := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih =>
    rename_i x y _
    have h1 : dirAdj G M' x (M'.symm (M y)) := dirAdj_symm_apply hxy
    exact (ih.tail h1).trans (matching_step_returns G M' M hM y).2

/-- The definition of an elementary graph does not depend on the matching. -/
theorem isElementaryAt_iff (G : Finset (Fin k × Fin k)) {M M' : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ G) (hM' : ∀ i, (i, M' i) ∈ G) :
    IsElementaryAt G M ↔ IsElementaryAt G M' :=
  ⟨fun h i i' => reflTransGen_dirAdj_of_matching G hM (h i i'),
    fun h i i' => reflTransGen_dirAdj_of_matching G hM' (h i i')⟩

theorem isElementary_iff_isElementaryAt (G : Finset (Fin k × Fin k)) {M : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ G) : IsElementary k G ↔ IsElementaryAt G M :=
  ⟨fun h => h.2 M hM, fun h => ⟨⟨M, hM⟩, fun _ hM' => (isElementaryAt_iff G hM hM').1 h⟩⟩

/-- A sink set when the graph is not elementary: a nonempty proper set `S` of buyers such that
no open edge leaves `(S, M '' S)`. -/
theorem exists_sink_of_not_isElementary (G : Finset (Fin k × Fin k)) {M : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ G) (hG : ¬ IsElementary k G) :
    ∃ S : Finset (Fin k), 0 < S.card ∧ S.card < k ∧
      ∀ i ∈ S, ∀ ℓ : Fin k, (i, ℓ) ∈ G → M.symm ℓ ∈ S := by
  classical
  rw [isElementary_iff_isElementaryAt G hM, IsElementaryAt] at hG
  push Not at hG
  obtain ⟨i, i', hii'⟩ := hG
  refine ⟨Finset.univ.filter (fun x => ReflTransGen (dirAdj G M) i x), ?_, ?_, ?_⟩
  · exact Finset.card_pos.2 ⟨i, by simpa using ReflTransGen.refl⟩
  · calc _ < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i', by simp, hii'⟩)
      _ = k := by simp
  · intro x hx ℓ hxℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.tail (dirAdj_symm_apply hxℓ)

/-- Every perfect matching restricts to the sink set: it maps `S` into `M '' S`. -/
theorem matching_maps_sink (G : Finset (Fin k × Fin k)) (M M' : Equiv.Perm (Fin k))
    (hM' : ∀ i, (i, M' i) ∈ G) {S : Finset (Fin k)}
    (hS : ∀ i ∈ S, ∀ ℓ : Fin k, (i, ℓ) ∈ G → M.symm ℓ ∈ S) {i : Fin k} (hi : i ∈ S) :
    M' i ∈ S.image M :=
  Finset.mem_image.2 ⟨M.symm (M' i), hS i hi _ (hM' i), by simp⟩

/-- Starting at the buyer matched to `j₀` and following directed paths out of her pair, we reach
every buyer without using label `j₀`. -/
lemma reach_without_label (G : Finset (Fin k × Fin k)) {M : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ G) (j₀ : Fin k) {i : Fin k}
    (h : ReflTransGen (dirAdj G M) (M.symm j₀) i) :
    ReflTransGen (bipAdj (G.filter (fun e => e.2 ≠ j₀))) (.inl (M.symm j₀)) (.inl i) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih =>
    rename_i x y _
    by_cases hy : y = M.symm j₀
    · rw [hy]
    · have hMy : M y ≠ j₀ := fun h => hy (by rw [← h]; simp)
      have h1 : (x, M y) ∈ G.filter (fun e => e.2 ≠ j₀) := Finset.mem_filter.2 ⟨hxy, hMy⟩
      have h2 : (y, M y) ∈ G.filter (fun e => e.2 ≠ j₀) := Finset.mem_filter.2 ⟨hM y, hMy⟩
      exact (ih.tail (bipAdj_inl_inr h1)).tail (bipAdj_inr_inl h2)

/-- In an elementary graph every vertex other than `inr j₀` is joined to the buyer matched to
`j₀` without using label `j₀`. -/
lemma reach_all_without_label (G : Finset (Fin k × Fin k)) {M : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ G) (hel : IsElementaryAt G M) (j₀ : Fin k)
    (u : Fin k ⊕ Fin k) (hu : u ≠ .inr j₀) :
    ReflTransGen (bipAdj (G.filter (fun e => e.2 ≠ j₀))) (.inl (M.symm j₀)) u := by
  rcases u with i | ℓ
  · exact reach_without_label G hM j₀ (hel _ _)
  · have hℓ : ℓ ≠ j₀ := fun h => hu (by rw [h])
    have h2 : (M.symm ℓ, ℓ) ∈ G.filter (fun e => e.2 ≠ j₀) := by
      refine Finset.mem_filter.2 ⟨?_, hℓ⟩
      simpa using hM (M.symm ℓ)
    exact (reach_without_label G hM j₀ (hel _ _)).tail (bipAdj_inl_inr h2)

/-- For an elementary graph `G`, the full edge set is good. -/
theorem isGoodFinset_of_isElementary {G : Finset (Fin k × Fin k)} (hk : 1 ≤ k)
    (hG : IsElementary k G) : IsGoodFinset k G := by
  obtain ⟨⟨M, hM⟩, hall⟩ := hG
  have hel := hall M hM
  have hwl : ∀ j₀, IsBipConnectedWithoutLabel k G j₀ := fun j₀ u v hu hv =>
    (reflTransGen_bipAdj_symm _ (reach_all_without_label G hM hel j₀ u hu)).trans
      (reach_all_without_label G hM hel j₀ v hv)
  refine ⟨⟨hk, ?_⟩, hwl⟩
  -- connect everything to the buyer `i₀`, using label deletion at `j₀ = M i₀`
  set i₀ : Fin k := ⟨0, hk⟩
  have hsub : G.filter (fun e => e.2 ≠ M i₀) ⊆ G := Finset.filter_subset _ _
  have hbuyer : ∀ i, ReflTransGen (bipAdj G) (.inl i₀) (.inl i) := fun i =>
    reflTransGen_bipAdj_mono hsub (by simpa using hwl (M i₀) (.inl i₀) (.inl i) (by simp) (by simp))
  have hall' : ∀ u, ReflTransGen (bipAdj G) (.inl i₀) u := by
    rintro (i | ℓ)
    · exact hbuyer i
    · have : (M.symm ℓ, ℓ) ∈ G := by simpa using hM (M.symm ℓ)
      exact (hbuyer _).tail (bipAdj_inl_inr this)
  exact fun u v => (reflTransGen_bipAdj_symm _ (hall' u)).trans (hall' v)

end Elementary

/-! ### The matrix `A_G` and the weight `Z(G)` -/

section Weight

open Matrix

/-- Coordinates of a buyer's linear function `a_i + x b_i` and of a label value `y_ℓ`:
`inl i` is `a_i`, `inr (inl i)` is `b_i`, and `inr (inr ℓ)` is `y_ℓ`. -/
abbrev Coord (k : ℕ) := Fin k ⊕ Fin k ⊕ Fin k

/-- The coefficient row of `a_i + t_ℓ b_i - y_ℓ` for the edge `e = (i, ℓ)`. -/
def edgeRow {k : ℕ} (t : Fin k → ℕ) (e : Fin k × Fin k) : Coord k → ℝ
  | .inl i => if i = e.1 then 1 else 0
  | .inr (.inl i) => if i = e.1 then (t e.2 : ℝ) else 0
  | .inr (.inr ℓ) => if ℓ = e.2 then -1 else 0

/-- `L_* = 1024 n^4`. -/
def L_star (n : ℕ) : ℝ := 1024 * (n : ℝ) ^ 4

variable {k : ℕ}

/-- The matrix `A_H`, whose rows are the edge rows of `H`. -/
def rowMat (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) : Matrix H (Coord k) ℝ :=
  Matrix.of fun e u => edgeRow t e.1 u

/-- The `3k × 3k` matrix `A_Hᵀ A_H`. -/
def gramCol (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) : Matrix (Coord k) (Coord k) ℝ :=
  Matrix.of fun u v => ∑ e ∈ H, edgeRow t e u * edgeRow t e v

/-- The Gram matrix `A_H A_Hᵀ` of the rows of `H`. -/
def gramRow (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) : Matrix H H ℝ :=
  Matrix.of fun e₁ e₂ => ∑ u : Coord k, edgeRow t e₁.1 u * edgeRow t e₂.1 u

/-- The matrix `I + L_* A_Gᵀ A_G`. -/
def Z_mat (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) :
    Matrix (Coord k) (Coord k) ℝ :=
  1 + L_star n • gramCol t G

/-- The weight `Z(G) = det (I + L_* A_Gᵀ A_G)`. -/
def Z_val (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) : ℝ :=
  (Z_mat n t G).det

/-- The weight `L_*^{|H|} det (A_H A_Hᵀ)` of a set of rows. -/
def subWeight (n : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) : ℝ :=
  L_star n ^ H.card *
    (Matrix.of fun (e₁ e₂ : H) => ∑ u : Coord k, edgeRow t e₁.1 u * edgeRow t e₂.1 u).det

lemma subWeight_eq (n : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    subWeight n t H = L_star n ^ H.card * (gramRow t H).det := rfl

lemma L_star_nonneg (n : ℕ) : 0 ≤ L_star n := by
  unfold L_star; positivity

lemma L_star_pos {n : ℕ} (hn : 0 < n) : 0 < L_star n := by
  unfold L_star; positivity

lemma gramCol_eq (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    gramCol t H = (rowMat t H)ᵀ * rowMat t H := by
  ext u v
  simp only [gramCol, rowMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact (Finset.sum_coe_sort H (fun e => edgeRow t e u * edgeRow t e v)).symm

lemma gramCol_eq_sum_replicateCol (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    gramCol t H = ∑ e ∈ H, replicateCol (Fin 1) (edgeRow t e) *
      (replicateCol (Fin 1) (edgeRow t e))ᵀ := by
  ext u v
  simp [gramCol, Matrix.sum_apply, Matrix.mul_apply, replicateCol]

lemma gramRow_eq (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    gramRow t H = rowMat t H * (rowMat t H)ᵀ := by
  ext e₁ e₂
  simp [gramRow, rowMat, Matrix.mul_apply]


/-- Expansion of `det (1 + N)` into principal minors. -/
theorem det_one_add_eq_sum_det_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℝ) :
    (1 + N).det = ∑ S : Finset ι, (N.submatrix (fun x : S => (x : ι)) (fun x : S => (x : ι))).det := by
  rw [det_apply]
  have hexp : ∀ σ : Equiv.Perm ι, ∏ i, (1 + N) (σ i) i =
      ∑ S : Finset ι, (∏ i ∈ S, N (σ i) i) * ∏ i ∈ Finset.univ \ S, (1 : Matrix ι ι ℝ) (σ i) i := by
    intro σ
    simp_rw [Matrix.add_apply, add_comm ((1 : Matrix ι ι ℝ) _ _)]
    rw [Finset.prod_add, Finset.powerset_univ]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [det_apply]
  symm
  -- sum over permutations of `S` equals sum over permutations of `ι` fixing the complement
  have hg : ∀ τ : Equiv.Perm S, Equiv.Perm.sign τ •
      ∏ x : S, (N.submatrix (fun x : S => (x : ι)) (fun x : S => (x : ι))) (τ x) x =
      Equiv.Perm.sign (Equiv.Perm.ofSubtype τ) • ((∏ i ∈ S, N (Equiv.Perm.ofSubtype τ i) i) *
        ∏ i ∈ Finset.univ \ S, (1 : Matrix ι ι ℝ) (Equiv.Perm.ofSubtype τ i) i) := by
    intro τ
    rw [Equiv.Perm.sign_ofSubtype]
    congr 1
    rw [Finset.prod_eq_one (s := Finset.univ \ S), mul_one]
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Equiv.Perm.ofSubtype_apply_coe]
      rfl
    · intro i hi
      have hi' : i ∉ S := by simpa using hi
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hi', Matrix.one_apply_eq]
  rw [Finset.sum_congr rfl fun τ _ => hg τ]
  rw [← Finset.sum_image (f := fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ((∏ i ∈ S, N (σ i) i) *
        ∏ i ∈ Finset.univ \ S, (1 : Matrix ι ι ℝ) (σ i) i))
    (fun x _ y _ h => Equiv.Perm.ofSubtype_injective h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
  have : ∃ i ∉ S, σ i ≠ i := by
    by_contra hcon
    push Not at hcon
    apply hσ
    refine Finset.mem_image.2 ⟨σ.subtypePerm (p := fun x => x ∈ S) ?_, Finset.mem_univ _, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · simp only [hx, iff_true]
        by_contra h
        have hσx : σ x = x := σ.injective (hcon (σ x) h)
        rw [hσx] at h
        exact h hx
      · rw [hcon x hx]
    · exact Equiv.Perm.ofSubtype_subtypePerm _ fun x hx => by
        by_contra h; exact hx (hcon x h)
  obtain ⟨i, hiS, hi⟩ := this
  have h0 : ∏ i ∈ Finset.univ \ S, (1 : Matrix ι ι ℝ) (σ i) i = 0 :=
    Finset.prod_eq_zero (by simpa using hiS) (Matrix.one_apply_ne hi)
  rw [h0, mul_zero, smul_zero]


/-- The bijection between a finite set and its image under an embedding. -/
noncomputable def finsetMapEquiv {α β : Type*} (f : α ↪ β) (s : Finset α) : s ≃ s.map f :=
  Equiv.ofBijective (fun x => ⟨f x.1, Finset.mem_map_of_mem f x.2⟩)
    ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨a, ha, hay⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩

/-- **Cauchy–Binet**: `Z(G) = ∑_{H ⊆ G} L_*^{|H|} det (A_H A_Hᵀ)`. -/
theorem Z_val_eq_sum_subWeight (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) :
    Z_val n t G = ∑ H ∈ G.powerset, subWeight n t H := by
  have h1 : Z_mat n t G = 1 + (L_star n • (rowMat t G)ᵀ) * rowMat t G := by
    rw [Z_mat, gramCol_eq, Matrix.smul_mul]
  have h2 : rowMat t G * (L_star n • (rowMat t G)ᵀ) = L_star n • gramRow t G := by
    rw [Matrix.mul_smul, gramRow_eq]
  rw [Z_val, h1, det_one_add_mul_comm, h2, det_one_add_eq_sum_det_submatrix]
  refine Finset.sum_nbij' (fun S => S.map (Function.Embedding.subtype (· ∈ G)))
    (fun H => H.subtype (· ∈ G)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx
    exact a.2
  · intro H _
    exact Finset.mem_univ _
  · intro S _
    ext x
    simp
  · intro H hH
    exact Finset.subtype_map_of_mem fun x hx => Finset.mem_powerset.1 hH hx
  · intro S _
    rw [show (L_star n • gramRow t G).submatrix (fun x : S => (x : G)) (fun x : S => (x : G)) =
      L_star n • (gramRow t G).submatrix (fun x : S => (x : G)) (fun x : S => (x : G)) from rfl,
      det_smul, Fintype.card_coe, subWeight_eq, Finset.card_map,
      ← det_submatrix_equiv_self (finsetMapEquiv (Function.Embedding.subtype (· ∈ G)) S)]
    rfl

/-- The Gram matrix is positive semidefinite, so its determinant is nonnegative. -/
lemma det_gramRow_nonneg (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    0 ≤ (gramRow t H).det := by
  have h := posSemidef_self_mul_conjTranspose (rowMat t H)
  rw [conjTranspose_eq_transpose_of_trivial, ← gramRow_eq] at h
  exact h.det_nonneg

theorem subWeight_nonneg (n : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    0 ≤ subWeight n t H :=
  mul_nonneg (pow_nonneg (L_star_nonneg n) _) (det_gramRow_nonneg t H)

theorem subWeight_empty (n : ℕ) (t : Fin k → ℕ) :
    subWeight n t (∅ : Finset (Fin k × Fin k)) = 1 := by
  have : IsEmpty (∅ : Finset (Fin k × Fin k)) := Finset.isEmpty_coe_sort.2 rfl
  rw [subWeight_eq, det_isEmpty]
  simp

theorem one_le_Z_val (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) :
    1 ≤ Z_val n t G := by
  rw [Z_val_eq_sum_subWeight, ← subWeight_empty n t]
  exact Finset.single_le_sum (fun H _ => subWeight_nonneg n t H) (Finset.empty_mem_powerset G)

theorem Z_val_pos (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) : 0 < Z_val n t G :=
  lt_of_lt_of_le one_pos (one_le_Z_val n t G)

/-- Deleting edges can only decrease `Z`. -/
theorem Z_val_mono (n : ℕ) (t : Fin k → ℕ) {G' G : Finset (Fin k × Fin k)} (h : G' ⊆ G) :
    Z_val n t G' ≤ Z_val n t G := by
  rw [Z_val_eq_sum_subWeight, Z_val_eq_sum_subWeight]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 h)
    fun H _ _ => subWeight_nonneg n t H

/-- Integer version of `edgeRow`. -/
def edgeRowZ (t : Fin k → ℕ) (e : Fin k × Fin k) : Coord k → ℤ
  | .inl i => if i = e.1 then 1 else 0
  | .inr (.inl i) => if i = e.1 then (t e.2 : ℤ) else 0
  | .inr (.inr ℓ) => if ℓ = e.2 then -1 else 0

lemma edgeRow_eq_cast (t : Fin k → ℕ) (e : Fin k × Fin k) (u : Coord k) :
    edgeRow t e u = (edgeRowZ t e u : ℝ) := by
  rcases u with i | i | ℓ <;> simp only [edgeRow, edgeRowZ] <;> split_ifs <;> simp

/-- `Z(G)` is an integer. -/
theorem Z_val_isInt (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) :
    ∃ z : ℤ, (z : ℝ) = Z_val n t G := by
  refine ⟨(1 + (1024 * (n : ℤ) ^ 4) •
    Matrix.of (fun u v : Coord k => ∑ e ∈ G, edgeRowZ t e u * edgeRowZ t e v)).det, ?_⟩
  rw [show ((_ : ℤ) : ℝ) = Int.castRingHom ℝ _ from rfl, RingHom.map_det, Z_val]
  congr 1
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Z_mat, gramCol, L_star,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, edgeRow_eq_cast, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- A set has positive Gram determinant exactly when its rows are independent. -/
theorem det_gramRow_pos_iff (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    0 < (gramRow t H).det ↔ LinearIndependent ℝ (fun e : H => edgeRow t e.1) := by
  rw [Fintype.linearIndependent_iff]
  have hcomb : ∀ g : H → ℝ, ∑ e, g e • edgeRow t e.1 = (rowMat t H)ᵀ *ᵥ g := by
    intro g
    ext u
    simp [mulVec, dotProduct, rowMat, Finset.sum_apply, mul_comm]
  constructor
  · intro hpos g hg i
    by_contra hgi
    have h0 : (gramRow t H).det = 0 := by
      rw [← exists_mulVec_eq_zero_iff]
      refine ⟨g, fun h => hgi (by rw [h]; rfl), ?_⟩
      rw [gramRow_eq, ← mulVec_mulVec, ← hcomb, hg, mulVec_zero]
    linarith
  · intro hli
    rcases (det_gramRow_nonneg t H).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨g, hg0, hg⟩ := exists_mulVec_eq_zero_iff.2 h.symm
      have hw : (rowMat t H)ᵀ *ᵥ g = 0 := by
        have h' : g ⬝ᵥ ((gramRow t H) *ᵥ g) = 0 := by rw [hg, dotProduct_zero]
        rw [gramRow_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h'
        exact dotProduct_self_eq_zero.1 h'
      apply hg0
      funext e
      exact hli g (by rw [hcomb, hw]) e

theorem subWeight_pos_iff {n : ℕ} (hn : 0 < n) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    0 < subWeight n t H ↔ LinearIndependent ℝ (fun e : H => edgeRow t e.1) := by
  rw [subWeight_eq, mul_pos_iff_of_pos_left (pow_pos (L_star_pos hn) _), det_gramRow_pos_iff]

/-- An independent set of rows has at most `3k` elements. -/
theorem card_le_of_det_gramRow_pos {t : Fin k → ℕ} {H : Finset (Fin k × Fin k)}
    (h : 0 < (gramRow t H).det) : H.card ≤ 3 * k := by
  have := ((det_gramRow_pos_iff t H).1 h).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  simp only [Coord, Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem card_le_of_subWeight_pos {n : ℕ} {t : Fin k → ℕ} {H : Finset (Fin k × Fin k)}
    (h : 0 < subWeight n t H) : H.card ≤ 3 * k :=
  card_le_of_det_gramRow_pos (pos_of_mul_pos_right h (pow_nonneg (L_star_nonneg n) _))

/-! ### Pairings with edge rows -/

lemma edgeRow_dot (t : Fin k → ℕ) (e : Fin k × Fin k) (v : Coord k → ℝ) :
    edgeRow t e ⬝ᵥ v = v (.inl e.1) + (t e.2 : ℝ) * v (.inr (.inl e.1)) - v (.inr (.inr e.2)) := by
  simp only [dotProduct, Fintype.sum_sum_type, edgeRow, ite_mul, one_mul, zero_mul, neg_one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma edgeRow_dot_edgeRow (t : Fin k → ℕ) (e₁ e₂ : Fin k × Fin k) :
    edgeRow t e₁ ⬝ᵥ edgeRow t e₂ =
      (if e₁.1 = e₂.1 then 1 + (t e₁.2 : ℝ) * t e₂.2 else 0) + (if e₁.2 = e₂.2 then 1 else 0) := by
  rw [edgeRow_dot]
  simp only [edgeRow]
  by_cases h1 : e₁.1 = e₂.1 <;> by_cases h2 : e₁.2 = e₂.2 <;> simp [h1, h2]

/-! ### Appending a row to a Gram determinant -/

lemma det_gram_nonneg {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] (r : ι → C → ℝ) :
    0 ≤ (Matrix.of fun a b => r a ⬝ᵥ r b).det := by
  have h := posSemidef_self_mul_conjTranspose (Matrix.of r)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have he : Matrix.of r * (Matrix.of r)ᵀ = Matrix.of fun a b => r a ⬝ᵥ r b := by
    ext a b
    simp [Matrix.mul_apply, dotProduct]
  rw [he] at h
  exact h.det_nonneg

/-- **Gram determinant formula.** If `v` annihilates the vectors `r a`, then appending the
vector `q` multiplies the Gram determinant by at least `(q ⬝ v)² / (v ⬝ v)`, the squared
distance bound from `q` to the span of the `r a`. -/
theorem gram_extend {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
    (r : ι → C → ℝ) (q v : C → ℝ) (hv : ∀ a, r a ⬝ᵥ v = 0) :
    (Matrix.of fun a b => r a ⬝ᵥ r b).det * (q ⬝ᵥ v) ^ 2 ≤
      (Matrix.of fun a b : ι ⊕ Unit =>
        Sum.elim r (fun _ => q) a ⬝ᵥ Sum.elim r (fun _ => q) b).det * (v ⬝ᵥ v) := by
  set Γ : Matrix ι ι ℝ := Matrix.of fun a b => r a ⬝ᵥ r b with hΓ
  set R : Matrix ι C ℝ := Matrix.of r with hR
  set β : ι → ℝ := fun a => r a ⬝ᵥ q with hβ
  have hbig : (Matrix.of fun a b : ι ⊕ Unit =>
      Sum.elim r (fun _ => q) a ⬝ᵥ Sum.elim r (fun _ => q) b) =
      fromBlocks Γ (replicateCol Unit β) (replicateRow Unit β) (Matrix.of fun _ _ => q ⬝ᵥ q) := by
    ext (a | a) (b | b) <;> simp [β, Γ, dotProduct_comm]
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  rcases eq_or_ne Γ.det 0 with h0 | h0
  · rw [h0, zero_mul]
    exact mul_nonneg (det_gram_nonneg _) hvv
  have hΓpos : 0 < Γ.det := lt_of_le_of_ne (det_gram_nonneg r) (Ne.symm h0)
  have : Invertible Γ := invertibleOfIsUnitDet Γ (isUnit_iff_ne_zero.2 h0)
  set x : ι → ℝ := β ᵥ* ⅟Γ with hx
  set w : C → ℝ := q - x ᵥ* R with hw
  have hRv : R *ᵥ v = 0 := by
    ext a
    exact hv a
  have hRq : R *ᵥ q = β := rfl
  have hxΓ : x ᵥ* Γ = β := by rw [hx, vecMul_vecMul, invOf_mul_self, vecMul_one]
  have hΓR : Γ = R * Rᵀ := by
    ext a b
    simp [Γ, R, Matrix.mul_apply, dotProduct]
  have hwv : w ⬝ᵥ v = q ⬝ᵥ v := by
    rw [hw, sub_dotProduct, ← dotProduct_mulVec, hRv, dotProduct_zero, sub_zero]
  have e1 : (x ᵥ* R) ⬝ᵥ q = x ⬝ᵥ β := by rw [← dotProduct_mulVec, hRq]
  have e2 : (x ᵥ* R) ⬝ᵥ (x ᵥ* R) = x ⬝ᵥ β := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hΓR, dotProduct_mulVec, hxΓ,
      dotProduct_comm]
  have hww : w ⬝ᵥ w = q ⬝ᵥ q - x ⬝ᵥ β := by
    rw [hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q (x ᵥ* R), e1, e2]
    ring
  have hschur : (Matrix.of fun _ _ => q ⬝ᵥ q : Matrix Unit Unit ℝ) -
      replicateRow Unit β * ⅟Γ * replicateCol Unit β = Matrix.of fun _ _ => w ⬝ᵥ w := by
    ext a b
    rw [hww]
    simp [Matrix.mul_apply, replicateRow, replicateCol, x, vecMul, dotProduct, Finset.sum_mul]
  have hcs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  rw [hbig, det_fromBlocks₁₁, hschur,
    det_unique (Matrix.of fun _ _ => w ⬝ᵥ w : Matrix Unit Unit ℝ), Matrix.of_apply, ← hwv]
  calc Γ.det * (w ⬝ᵥ v) ^ 2 ≤ Γ.det * ((w ⬝ᵥ w) * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hcs hΓpos.le
    _ = Γ.det * (w ⬝ᵥ w) * (v ⬝ᵥ v) := by ring

/-- The index set of `insert a s` is that of `s` plus one more point. -/
noncomputable def insertEquiv {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s) :
    s ⊕ Unit ≃ (insert a s : Finset α) :=
  Equiv.ofBijective
    (Sum.elim (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) (fun _ => ⟨a, Finset.mem_insert_self a s⟩))
    ⟨by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val h :))
      · have hxa : (x : α) = a := congrArg Subtype.val h
        exact absurd (hxa ▸ x.2) ha
      · have hay : a = (y : α) := congrArg Subtype.val h
        exact absurd (hay ▸ y.2) ha
      · rfl,
     by
      rintro ⟨y, hy⟩
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl ⟨y, hy'⟩, rfl⟩⟩

/-- Appending a row whose squared distance to the span of `A_H` is at least `1 / c`
multiplies the weight by at least `L_* / c`. -/
theorem subWeight_insert_ge (n : ℕ) (t : Fin k → ℕ) {H : Finset (Fin k × Fin k)}
    {e : Fin k × Fin k} (he : e ∉ H) (v : Coord k → ℝ) (hv : ∀ h ∈ H, edgeRow t h ⬝ᵥ v = 0)
    {c : ℝ} (hpair : 1 ≤ (edgeRow t e ⬝ᵥ v) ^ 2) (hvc : v ⬝ᵥ v ≤ c) :
    L_star n * subWeight n t H ≤ c * subWeight n t (insert e H) := by
  have hext := gram_extend (fun h : H => edgeRow t h.1) (edgeRow t e) v (fun h => hv h.1 h.2)
  have hbig : (Matrix.of fun a b : H ⊕ Unit =>
      Sum.elim (fun h : H => edgeRow t h.1) (fun _ => edgeRow t e) a ⬝ᵥ
        Sum.elim (fun h : H => edgeRow t h.1) (fun _ => edgeRow t e) b) =
      (gramRow t (insert e H)).submatrix (insertEquiv he) (insertEquiv he) := by
    ext (a | a) (b | b) <;> rfl
  rw [hbig, det_submatrix_equiv_self] at hext
  have hΓ : (Matrix.of fun a b : H => edgeRow t a.1 ⬝ᵥ edgeRow t b.1) = gramRow t H := rfl
  rw [hΓ] at hext
  have hD := det_gramRow_nonneg t (insert e H)
  have hΓ0 := det_gramRow_nonneg t H
  have h1 : (gramRow t H).det ≤ (gramRow t (insert e H)).det * c :=
    calc (gramRow t H).det ≤ (gramRow t H).det * (edgeRow t e ⬝ᵥ v) ^ 2 :=
          le_mul_of_one_le_right hΓ0 hpair
      _ ≤ _ := hext
      _ ≤ _ := mul_le_mul_of_nonneg_left hvc hD
  rw [subWeight_eq, subWeight_eq, Finset.card_insert_of_notMem he, pow_succ]
  have hL := pow_nonneg (L_star_nonneg n) H.card
  calc L_star n * (L_star n ^ H.card * (gramRow t H).det)
      ≤ L_star n * (L_star n ^ H.card * ((gramRow t (insert e H)).det * c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hL) (L_star_nonneg n)
    _ = c * (L_star n ^ H.card * L_star n * (gramRow t (insert e H)).det) := by ring

/-! ### Test vectors from components -/

/-- The test vector of a set `C` of vertices and a buyer function `P(x) = α + β x`: on `C`, the
buyers get `P` and the labels get `y_ℓ = P(t_ℓ)`; everything else is zero. -/
def testVec (t : Fin k → ℕ) (C : Fin k ⊕ Fin k → Prop) [DecidablePred C] (α β : ℝ) :
    Coord k → ℝ
  | .inl i => if C (.inl i) then α else 0
  | .inr (.inl i) => if C (.inl i) then β else 0
  | .inr (.inr ℓ) => if C (.inr ℓ) then α + β * t ℓ else 0

lemma edgeRow_dot_testVec (t : Fin k → ℕ) (C : Fin k ⊕ Fin k → Prop) [DecidablePred C]
    (α β : ℝ) (e : Fin k × Fin k) :
    edgeRow t e ⬝ᵥ testVec t C α β =
      (if C (.inl e.1) then α + β * t e.2 else 0) - (if C (.inr e.2) then α + β * t e.2 else 0) := by
  rw [edgeRow_dot]
  simp only [testVec]
  split_ifs <;> ring

lemma testVec_dot_self_le (t : Fin k → ℕ) (C : Fin k ⊕ Fin k → Prop) [DecidablePred C]
    (α β c : ℝ) (hb : ∀ ℓ, α ^ 2 + β ^ 2 + (α + β * t ℓ) ^ 2 ≤ c) :
    testVec t C α β ⬝ᵥ testVec t C α β ≤ k * c := by
  simp only [dotProduct, Fintype.sum_sum_type, testVec]
  have h1 : ∀ i : Fin k, (if C (.inl i) then α else 0) * (if C (.inl i) then α else 0) ≤ α ^ 2 := by
    intro i; split_ifs <;> nlinarith [sq_nonneg α]
  have h2 : ∀ i : Fin k, (if C (.inl i) then β else 0) * (if C (.inl i) then β else 0) ≤ β ^ 2 := by
    intro i; split_ifs <;> nlinarith [sq_nonneg β]
  have h3 : ∀ ℓ : Fin k, (if C (.inr ℓ) then α + β * t ℓ else 0) *
      (if C (.inr ℓ) then α + β * t ℓ else 0) ≤ (α + β * t ℓ) ^ 2 := by
    intro ℓ; split_ifs <;> nlinarith [sq_nonneg (α + β * t ℓ)]
  calc _ ≤ ∑ i : Fin k, α ^ 2 + (∑ i : Fin k, β ^ 2 + ∑ ℓ : Fin k, (α + β * t ℓ) ^ 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => h1 i)
          (add_le_add (Finset.sum_le_sum fun i _ => h2 i) (Finset.sum_le_sum fun ℓ _ => h3 ℓ))
    _ = ∑ ℓ : Fin k, (α ^ 2 + β ^ 2 + (α + β * t ℓ) ^ 2) := by
        rw [← add_assoc, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ ∑ ℓ : Fin k, c := Finset.sum_le_sum fun ℓ _ => hb ℓ
    _ = k * c := by simp

/-- One extension step: a set `C` that no row of `H` crosses (except rows on which the buyer
function vanishes), crossed by the edge `e`, gives the extension `insert e H`. -/
theorem extension_of_test {n : ℕ} (hkn : k ≤ n) (t : Fin k → ℕ) {H : Finset (Fin k × Fin k)}
    {e : Fin k × Fin k} (C : Fin k ⊕ Fin k → Prop) (α β : ℝ)
    (hb : ∀ ℓ, α ^ 2 + β ^ 2 + (α + β * t ℓ) ^ 2 ≤ 3 * (n : ℝ) ^ 2)
    (hH : ∀ h ∈ H, (C (.inl h.1) ↔ C (.inr h.2)) ∨ α + β * t h.2 = 0)
    (hcross : ¬ (C (.inl e.1) ↔ C (.inr e.2))) (hpair : 1 ≤ (α + β * t e.2) ^ 2) :
    e ∉ H ∧ L_star n * subWeight n t H ≤ 3 * (n : ℝ) ^ 3 * subWeight n t (insert e H) := by
  classical
  have heH : e ∉ H := by
    intro he
    rcases hH e he with h | h
    · exact hcross h
    · rw [h] at hpair; norm_num at hpair
  refine ⟨heH, subWeight_insert_ge n t heH (testVec t C α β) ?_ ?_ ?_⟩
  · intro h hh
    rw [edgeRow_dot_testVec]
    rcases hH h hh with h' | h'
    · by_cases hc : C (.inl h.1)
      · rw [ite_eq_left hc, ite_eq_left (h'.1 hc), sub_self]
      · rw [ite_eq_right hc, ite_eq_right (fun h'' => hc (h'.2 h'')), sub_self]
    · simp [h']
  · rw [edgeRow_dot_testVec]
    by_cases hc : C (.inl e.1)
    · rw [ite_eq_left hc, ite_eq_right (fun h'' => hcross ⟨fun _ => h'', fun _ => hc⟩), sub_zero]
      exact hpair
    · have hc' : C (.inr e.2) := by
        by_contra hc'
        exact hcross ⟨fun h'' => absurd h'' hc, fun h'' => absurd h'' hc'⟩
      rw [ite_eq_right hc, ite_eq_left hc', zero_sub, neg_sq]
      exact hpair
  · calc _ ≤ (k : ℝ) * (3 * (n : ℝ) ^ 2) := testVec_dot_self_le t C α β _ hb
      _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (by positivity)
      _ = 3 * (n : ℝ) ^ 3 := by ring

lemma reach_iff_of_mem {E : Finset (Fin k × Fin k)} {u : Fin k ⊕ Fin k} {h : Fin k × Fin k}
    (hh : h ∈ E) :
    ReflTransGen (bipAdj E) u (.inl h.1) ↔ ReflTransGen (bipAdj E) u (.inr h.2) :=
  ⟨fun hu => hu.tail (bipAdj_inl_inr hh), fun hu => hu.tail (bipAdj_inr_inl hh)⟩

/-- Every bad set has an extension inside a good graph `G` that multiplies its weight by at least
`L_* / (3 n³)`. -/
theorem exists_extension_of_not_good {n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_le : ∀ ℓ, t ℓ ≤ n)
    {G H : Finset (Fin k × Fin k)} (hG : IsGoodFinset k G) (hH : ¬ IsGoodFinset k H) :
    ∃ e ∈ G, e ∉ H ∧ L_star n * subWeight n t H ≤ 3 * (n : ℝ) ^ 3 * subWeight n t (insert e H) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  by_cases hc : IsBipConnected k H
  · -- Case 1: a label `j₀` whose deletion disconnects `H`; use `P(x) = x - t j₀`
    have hj : ∃ j₀, ¬ IsBipConnectedWithoutLabel k H j₀ := by
      by_contra hcon
      push Not at hcon
      exact hH ⟨hc, hcon⟩
    obtain ⟨j₀, hj₀⟩ := hj
    simp only [IsBipConnectedWithoutLabel] at hj₀
    push Not at hj₀
    obtain ⟨u, w, hu, hw, huw⟩ := hj₀
    set C : Fin k ⊕ Fin k → Prop :=
      ReflTransGen (bipAdj (H.filter (fun e => e.2 ≠ j₀))) u with hC
    obtain ⟨e, heG, he⟩ := exists_crossing_edge C ReflTransGen.refl huw (hG.2 j₀ u w hu hw)
    obtain ⟨heG, hej⟩ := Finset.mem_filter.1 heG
    have hne : t e.2 ≠ t j₀ := fun h => hej (ht_inj h)
    have hb : ∀ ℓ, (-(t j₀ : ℝ)) ^ 2 + 1 ^ 2 + (-(t j₀ : ℝ) + 1 * t ℓ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
      intro ℓ
      have h1 : (t ℓ : ℝ) ≤ n := by exact_mod_cast ht_le ℓ
      have h2 : (t j₀ : ℝ) ≤ n := by exact_mod_cast ht_le j₀
      have h3 : (0 : ℝ) ≤ t ℓ := by positivity
      have h4 : (0 : ℝ) ≤ t j₀ := by positivity
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - t ℓ + t j₀)
        (by linarith : (0 : ℝ) ≤ n + t ℓ - t j₀), mul_nonneg h4 (by linarith : (0 : ℝ) ≤ n - t j₀)]
    have hH' : ∀ h ∈ H, (C (.inl h.1) ↔ C (.inr h.2)) ∨ -(t j₀ : ℝ) + 1 * t h.2 = 0 := by
      intro h hh
      by_cases hj : h.2 = j₀
      · right; rw [hj]; ring
      · left; exact reach_iff_of_mem (Finset.mem_filter.2 ⟨hh, hj⟩)
    have hp : 1 ≤ (-(t j₀ : ℝ) + 1 * t e.2) ^ 2 := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : (t e.2 : ℝ) + 1 ≤ t j₀ := by exact_mod_cast hlt
        nlinarith
      · have : (t j₀ : ℝ) + 1 ≤ t e.2 := by exact_mod_cast hlt
        nlinarith
    obtain ⟨heH, hle⟩ := extension_of_test hkn t C (-(t j₀ : ℝ)) 1 hb hH' he hp
    exact ⟨e, heG, heH, hle⟩
  · -- Case 0: `H` is disconnected; use `P(x) = 1`
    simp only [IsBipConnected, not_and, not_forall] at hc
    obtain ⟨u, w, huw⟩ := hc hk
    set C : Fin k ⊕ Fin k → Prop := ReflTransGen (bipAdj H) u with hC
    obtain ⟨e, heG, he⟩ := exists_crossing_edge C ReflTransGen.refl huw (hG.1.2 u w)
    have hb : ∀ ℓ, (1 : ℝ) ^ 2 + 0 ^ 2 + (1 + 0 * t ℓ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
      intro ℓ
      nlinarith
    have hH' : ∀ h ∈ H, (C (.inl h.1) ↔ C (.inr h.2)) ∨ (1 : ℝ) + 0 * t h.2 = 0 :=
      fun h hh => Or.inl (reach_iff_of_mem hh)
    have hp : 1 ≤ ((1 : ℝ) + 0 * t e.2) ^ 2 := by norm_num
    obtain ⟨heH, hle⟩ := extension_of_test hkn t C 1 0 hb hH' he hp
    exact ⟨e, heG, heH, hle⟩

/-! ### Factoring across divisions -/

/-- If the rows of `G₁` are orthogonal to those of `G₂`, then `I + L_* A_Gᵀ A_G` factors. -/
theorem Z_mat_union (n : ℕ) (t : Fin k → ℕ) {G₁ G₂ : Finset (Fin k × Fin k)}
    (hdisj : Disjoint G₁ G₂)
    (horth : ∀ e₁ ∈ G₁, ∀ e₂ ∈ G₂, edgeRow t e₁ ⬝ᵥ edgeRow t e₂ = 0) :
    Z_mat n t (G₁ ∪ G₂) = Z_mat n t G₁ * Z_mat n t G₂ := by
  have hsum : gramCol t (G₁ ∪ G₂) = gramCol t G₁ + gramCol t G₂ := by
    ext u v
    simp [gramCol, Finset.sum_union hdisj]
  have hprod : gramCol t G₁ * gramCol t G₂ = 0 := by
    have h0 : rowMat t G₁ * (rowMat t G₂)ᵀ = 0 := by
      ext a b
      exact horth a.1 a.2 b.1 b.2
    rw [gramCol_eq, gramCol_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (rowMat t G₁), h0,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [Z_mat, Z_mat, Z_mat, hsum, add_mul, Matrix.one_mul, mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hprod, smul_zero, smul_zero, add_zero, smul_add]
  abel

theorem Z_val_union (n : ℕ) (t : Fin k → ℕ) {G₁ G₂ : Finset (Fin k × Fin k)}
    (hdisj : Disjoint G₁ G₂)
    (horth : ∀ e₁ ∈ G₁, ∀ e₂ ∈ G₂, edgeRow t e₁ ⬝ᵥ edgeRow t e₂ = 0) :
    Z_val n t (G₁ ∪ G₂) = Z_val n t G₁ * Z_val n t G₂ := by
  rw [Z_val, Z_mat_union n t hdisj horth, det_mul, Z_val, Z_val]

/-- **Block factorization.** If no edge of `G` joins the buyers `B₁` to labels outside `L₁` or
the other buyers to labels in `L₁`, then `Z(G)` is the product of the two determinants. -/
theorem Z_val_split (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k))
    (B₁ L₁ : Finset (Fin k)) (h : ∀ e ∈ G, e.1 ∈ B₁ ↔ e.2 ∈ L₁) :
    Z_val n t G =
      Z_val n t (G.filter (fun e => e.1 ∈ B₁)) * Z_val n t (G.filter (fun e => e.1 ∉ B₁)) := by
  rw [← Z_val_union n t (Finset.disjoint_filter_filter_not _ _ _), Finset.filter_union_filter_not_eq]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  have h1 : e₁.1 ≠ e₂.1 := fun h' => he₂.2 (h' ▸ he₁.2)
  have h2 : e₁.2 ≠ e₂.2 := fun h' => he₂.2 ((h e₂ he₂.1).2 (h' ▸ (h e₁ he₁.1).1 he₁.2))
  rw [edgeRow_dot_edgeRow]
  simp [h1, h2]

/-- Weights do not change when buyers and labels are renamed injectively, keeping the label
numbers. -/
theorem subWeight_map {k₁ : ℕ} (n : ℕ) (t : Fin k → ℕ) (eB eL : Fin k₁ ↪ Fin k)
    (H : Finset (Fin k₁ × Fin k₁)) :
    subWeight n t (H.map (eB.prodMap eL)) = subWeight n (t ∘ eL) H := by
  rw [subWeight_eq, subWeight_eq, Finset.card_map,
    ← det_submatrix_equiv_self (finsetMapEquiv (eB.prodMap eL) H)]
  congr 2
  ext a b
  change edgeRow t _ ⬝ᵥ edgeRow t _ = edgeRow (t ∘ eL) _ ⬝ᵥ edgeRow (t ∘ eL) _
  rw [edgeRow_dot_edgeRow, edgeRow_dot_edgeRow]
  simp [finsetMapEquiv]

theorem Z_val_map {k₁ : ℕ} (n : ℕ) (t : Fin k → ℕ) (eB eL : Fin k₁ ↪ Fin k)
    (G₁ : Finset (Fin k₁ × Fin k₁)) :
    Z_val n t (G₁.map (eB.prodMap eL)) = Z_val n (t ∘ eL) G₁ := by
  rw [Z_val_eq_sum_subWeight, Z_val_eq_sum_subWeight]
  symm
  refine Finset.sum_bij (fun H _ => H.map (eB.prodMap eL)) ?_ ?_ ?_ ?_
  · intro H hH
    rw [Finset.mem_powerset] at hH ⊢
    exact Finset.map_subset_map.2 hH
  · intro H₁ _ H₂ _ h
    exact Finset.map_injective _ h
  · intro H' hH'
    rw [Finset.mem_powerset, Finset.subset_map_iff] at hH'
    obtain ⟨u, hu, rfl⟩ := hH'
    exact ⟨u, Finset.mem_powerset.2 hu, rfl⟩
  · intro H _
    exact (subWeight_map n t eB eL H).symm

/-- **Division.** After the crossing edges are deleted, `Z` is the product of the child
determinants, computed with the children's own buyers and labels and the original label
numbers. -/
theorem Z_val_division {k₁ k₂ : ℕ} (n : ℕ) (t : Fin k → ℕ)
    (eB₁ eL₁ : Fin k₁ ↪ Fin k) (eB₂ eL₂ : Fin k₂ ↪ Fin k)
    (hB : ∀ a b, eB₁ a ≠ eB₂ b) (hL : ∀ a b, eL₁ a ≠ eL₂ b)
    (G₁ : Finset (Fin k₁ × Fin k₁)) (G₂ : Finset (Fin k₂ × Fin k₂)) :
    Z_val n t (G₁.map (eB₁.prodMap eL₁) ∪ G₂.map (eB₂.prodMap eL₂)) =
      Z_val n (t ∘ eL₁) G₁ * Z_val n (t ∘ eL₂) G₂ := by
  rw [Z_val_union, Z_val_map, Z_val_map]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx₁
    obtain ⟨b, _, hb⟩ := Finset.mem_map.1 hx₂
    exact hB a.1 b.1 (congrArg Prod.fst hb).symm
  · intro e₁ he₁ e₂ he₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 he₁
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 he₂
    rw [edgeRow_dot_edgeRow]
    simp [hB, hL]

/-! ### The initial bound on `log Z` -/

lemma abs_edgeRow_le {n : ℕ} (hn : 1 ≤ n) {t : Fin k → ℕ} (ht : ∀ ℓ, t ℓ ≤ n)
    (e : Fin k × Fin k) (u : Coord k) : |edgeRow t e u| ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (t e.2 : ℝ) ≤ n := by exact_mod_cast ht e.2
  rcases u with i | i | ℓ <;> simp only [edgeRow] <;> split_ifs <;> simp [hnR, htR]

theorem Z_val_le_pow {n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : Fin k → ℕ) (ht : ∀ ℓ, t ℓ ≤ n)
    (G : Finset (Fin k × Fin k)) : Z_val n t G ≤ (2 * (n : ℝ)) ^ (39 * n) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : G.card ≤ k * k := by simpa using Finset.card_le_univ G
    have h2 : G.card ≤ n ^ 2 := h1.trans (by rw [sq]; exact Nat.mul_le_mul hkn hkn)
    exact_mod_cast h2
  have hentry : ∀ u v, AbsoluteValue.abs (Z_mat n t G u v) ≤ (2 * (n : ℝ)) ^ 11 := by
    intro u v
    rw [AbsoluteValue.abs_apply]
    have hsum : |gramCol t G u v| ≤ (n : ℝ) ^ 4 := by
      calc |∑ e ∈ G, edgeRow t e u * edgeRow t e v|
          ≤ ∑ e ∈ G, |edgeRow t e u * edgeRow t e v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ G, (n : ℝ) ^ 2 := Finset.sum_le_sum fun e _ => by
            rw [abs_mul, sq]
            exact mul_le_mul (abs_edgeRow_le hn ht e u) (abs_edgeRow_le hn ht e v)
              (abs_nonneg _) (by positivity)
        _ = G.card * (n : ℝ) ^ 2 := by simp
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have h1 : |(1 : Matrix (Coord k) (Coord k) ℝ) u v| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ hnR
    have h11 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 11 := pow_le_pow_right₀ hnR (by norm_num)
    calc |Z_mat n t G u v|
        = |(1 : Matrix (Coord k) (Coord k) ℝ) u v + L_star n * gramCol t G u v| := rfl
      _ ≤ |(1 : Matrix (Coord k) (Coord k) ℝ) u v| + |L_star n * gramCol t G u v| := abs_add_le _ _
      _ ≤ 1 + L_star n * (n : ℝ) ^ 4 := by
          rw [abs_mul, abs_of_nonneg (L_star_nonneg n)]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left hsum (L_star_nonneg n))
      _ ≤ (2 * (n : ℝ)) ^ 11 := by
          unfold L_star
          rw [mul_pow]
          nlinarith
  have hdet := Matrix.det_le hentry
  have hcard : Fintype.card (Coord k) = 3 * k := by
    simp only [Coord, Fintype.card_sum, Fintype.card_fin]
    ring
  rw [hcard, nsmul_eq_mul, AbsoluteValue.abs_apply] at hdet
  have hfact : ((3 * k).factorial : ℝ) ≤ (2 * (n : ℝ)) ^ (6 * k) := by
    have h1 : (3 * k).factorial ≤ (3 * k) ^ (3 * k) := Nat.factorial_le_pow _
    have h2 : 3 * k ≤ (2 * n) ^ 2 := by nlinarith
    have h3 : (3 * k) ^ (3 * k) ≤ ((2 * n) ^ 2) ^ (3 * k) := Nat.pow_le_pow_left h2 _
    have h4 : ((2 * n) ^ 2) ^ (3 * k) = (2 * n) ^ (6 * k) := by
      rw [← pow_mul]
      ring_nf
    exact_mod_cast h1.trans (h3.trans h4.le)
  calc Z_val n t G = |Z_val n t G| := (abs_of_pos (Z_val_pos n t G)).symm
    _ ≤ (3 * k).factorial * ((2 * (n : ℝ)) ^ 11) ^ (3 * k) := hdet
    _ ≤ (2 * (n : ℝ)) ^ (6 * k) * ((2 * (n : ℝ)) ^ 11) ^ (3 * k) :=
        mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = (2 * (n : ℝ)) ^ (39 * k) := by
        rw [← pow_mul, ← pow_add]
        ring_nf
    _ ≤ (2 * (n : ℝ)) ^ (39 * n) := pow_le_pow_right₀ (by linarith) (by omega)

/-- **Initial bound.** `log Z(G) = O(n log (2n))`. -/
theorem log_Z_val_le {n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : Fin k → ℕ) (ht : ∀ ℓ, t ℓ ≤ n)
    (G : Finset (Fin k × Fin k)) :
    Real.log (Z_val n t G) ≤ 40 * (n : ℝ) * Real.log (2 * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  calc Real.log (Z_val n t G) ≤ Real.log ((2 * (n : ℝ)) ^ (39 * n)) :=
        Real.log_le_log (Z_val_pos n t G) (Z_val_le_pow hk hkn t ht G)
    _ = ((39 * n : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) := Real.log_pow _ _
    _ ≤ 40 * (n : ℝ) * Real.log (2 * (n : ℝ)) := by
        push_cast
        nlinarith

/-! ### Lemma 1 -/

noncomputable instance (k : ℕ) : DecidablePred (IsGoodFinset k) := Classical.decPred _

/-- **Lemma 1.** In an elementary graph the good sets account for more than `63/64` of `Z(G)`. -/
theorem good_weight_gt_63_64 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : Fin k → ℕ) (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    (G : Finset (Fin k × Fin k)) (hElem : IsElementary k G) :
    (63 / 64 : ℝ) * Z_val n t G < ∑ H ∈ G.powerset.filter (IsGoodFinset k), subWeight n t H := by
  have hn : 0 < n := by omega
  have hGood := isGoodFinset_of_isElementary hk hElem
  set Bad := G.powerset.filter (fun H => ¬ IsGoodFinset k H) with hBad
  have hext : ∀ H ∈ Bad, ∃ e, e ∈ G ∧ e ∉ H ∧
      L_star n * subWeight n t H ≤ 3 * (n : ℝ) ^ 3 * subWeight n t (insert e H) := by
    intro H hH
    obtain ⟨e, he, heH, hle⟩ := exists_extension_of_not_good hk hkn ht_inj
      (fun ℓ => (ht_range ℓ).2) hGood (Finset.mem_filter.1 hH).2
    exact ⟨e, he, heH, hle⟩
  have : Nonempty (Fin k × Fin k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
  choose! f hfG hfH hf using hext
  -- each extension has at most `3n` preimages, since it is still independent
  have hφ : ∑ H ∈ Bad, subWeight n t (insert (f H) H) ≤ 3 * n * Z_val n t G := by
    rw [Finset.sum_comp (fun H' => subWeight n t H') (fun H => insert (f H) H)]
    calc ∑ H' ∈ Bad.image (fun H => insert (f H) H),
          (Bad.filter (fun H => insert (f H) H = H')).card • subWeight n t H'
        ≤ ∑ H' ∈ Bad.image (fun H => insert (f H) H), (3 * n : ℝ) * subWeight n t H' := by
          refine Finset.sum_le_sum fun H' _ => ?_
          rw [nsmul_eq_mul]
          rcases (subWeight_nonneg n t H').lt_or_eq with hpos | h0
          · refine mul_le_mul_of_nonneg_right ?_ (subWeight_nonneg n t H')
            have hcard : (Bad.filter (fun H => insert (f H) H = H')).card ≤ H'.card := by
              refine Finset.card_le_card_of_injOn f ?_ ?_
              · intro H hH
                obtain ⟨_, hφH⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH)
                rw [Finset.mem_coe, ← hφH]
                exact Finset.mem_insert_self _ _
              · intro H₁ hH₁ H₂ hH₂ hf12
                obtain ⟨hB1, h1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH₁)
                obtain ⟨hB2, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH₂)
                calc H₁ = (insert (f H₁) H₁).erase (f H₁) :=
                      (Finset.erase_insert (hfH H₁ hB1)).symm
                  _ = H'.erase (f H₂) := by rw [h1, hf12]
                  _ = H₂ := by rw [← h2, Finset.erase_insert (hfH H₂ hB2)]
            have h3k := card_le_of_subWeight_pos hpos
            have : (Bad.filter (fun H => insert (f H) H = H')).card ≤ 3 * n := by omega
            exact_mod_cast this
          · rw [← h0]
            simp
      _ ≤ ∑ H' ∈ G.powerset, (3 * n : ℝ) * subWeight n t H' := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun H' _ _ => mul_nonneg (by positivity) (subWeight_nonneg n t H')
          intro H' hH'
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hH'
          rw [Finset.mem_powerset]
          exact Finset.insert_subset (hfG H hH) (Finset.mem_powerset.1 (Finset.mem_filter.1 hH).1)
      _ = 3 * n * Z_val n t G := by rw [Z_val_eq_sum_subWeight, Finset.mul_sum]
  have hbad : L_star n * ∑ H ∈ Bad, subWeight n t H ≤ 3 * (n : ℝ) ^ 3 * (3 * n * Z_val n t G) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ H ∈ Bad, 3 * (n : ℝ) ^ 3 * subWeight n t (insert (f H) H) :=
          Finset.sum_le_sum fun H hH => hf H hH
      _ = 3 * (n : ℝ) ^ 3 * ∑ H ∈ Bad, subWeight n t (insert (f H) H) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hφ (by positivity)
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hbad' : 1024 * ∑ H ∈ Bad, subWeight n t H ≤ 9 * Z_val n t G := by
    refine le_of_mul_le_mul_left ?_ hn4
    calc (n : ℝ) ^ 4 * (1024 * ∑ H ∈ Bad, subWeight n t H)
        = L_star n * ∑ H ∈ Bad, subWeight n t H := by unfold L_star; ring
      _ ≤ _ := hbad
      _ = (n : ℝ) ^ 4 * (9 * Z_val n t G) := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not G.powerset (IsGoodFinset k) (subWeight n t)
  rw [← Z_val_eq_sum_subWeight] at hsplit
  have hZ := one_le_Z_val n t G
  linarith

end Weight

end LeanAlmostCubic.Section3

