import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.RWTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Appendix D: Pricing Old Holdings When Buyers Share a Reader on New Cake

This module formalizes Appendix D (Lemma D.1, Section D.1, and Section D.2, pp. 43–45,
lines 2263–2355) and the Section 3.5 harmonic degree-drop charging inequality for private-price
payments (p. 19, lines 927–934) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*.

## Main Results

1. **Private titles, heavy private incidences, and exact `L_∞` fit existence**:
   * `BipOpenGraph.card_privateTitles_le`: in any open graph with a perfect matching, at most
     `|H|` titles are private to a reader class `H`.
   * `BipOpenGraph.one_div_card_le_edgeWeight` & `BipOpenGraph.card_le_div_eight_of_weight_le`:
     every heavy private incidence of `H` has reciprocal-degree weight `≥ 1 / |H|`, so any
     exception set `S` of weight `≤ 1 / 8` has `|S| ≤ |H| / 8`.
   * `exists_min_fitMaxError` & `exists_optimalPrivateFit`: gauge-fixing one potential per
     connected component of `E \ S` confines candidate `(u, p)` to a nonempty compact box, so an
     exact global minimizer `(S_opt, u_opt, p_opt)` attaining error `g ≥ 0` (`b_H = 2 g`) exists.

2. **Lemma D.1 (`res:D.1`, what an inaccurate fit can pay for)**:
   * `OptimalPrivateFit.le_compressedTable_and_le_add_b`,
     `OptimalPrivateFit.rowMax_compressedTable`, `OptimalPrivateFit.compressedTable_matching`:
     clipping `u_i + p_l + g` at `rowMax G A i` while keeping exceptions and matching entries
     exact gives upper bounds within `[A_{i,l}, A_{i,l} + b_H]` preserving open row maxima and
     prescribed matching entries.
   * `partition_privateParamCount_le`: across any partition of `Buyer` into classes `H_c`, the
     private representation uses at most `k * (d + 5)` entries and parameters.
   * `OptimalPrivateFit.one_div_eight_lt_weight_payableEdges` &
     `OptimalPrivateFit.exists_payable_subset`: when `b_H > 0`, any supporting subsidy `(M*, q)`
     of a row- and private-title-shifted true table `A_true` has heavy private edges of slack
     `≥ b_H` with total reciprocal-degree weight `> 1 / 8`, and admits a subset `E_sel` of
     cardinality `≤ |H| / 8 + 1` with weight `> 1 / 8` and forcing loss `≥ b_H` (hence
     `≥ b_H / B_H` in paying-bank units `B_H > 0`).

3. **Section 3.5 harmonic degree-drop charging**:
   * `sum_degree_drop_le_one_add_harmonic` & `harmonic_Icc_le_one_add_log`: along any sequence of
     edge-deletion batches, the reciprocal-degree charges at a title of initial degree `≤ K` above
     cutoff `d ≥ 1` sum to at most `1 + ∑_{r=d}^K 1/r ≤ 2 + log (K / d)`.

4. **Sections D.1 & D.2 (5-interval working-slot deficit representation and error tests)**:
   * `slotQuot_sub_bounds`, `periodic_Ioc_decomposition`, `workingSlotPieces`,
     `workingSlotPieces_sum_measureReal`, `workingSlotPieces_cakeValuation`,
     `modeledDeficitVal_exact`, `modeledDeficitVal_error_le`: any deficit `0 < a_i - p_l < 4 w`
     decomposes into at most `5` intervals of the working slot `W` counted with multiplicity whose
     `v`-value equals `(m_i - n_l) v(W) + v(P_{r_i}) - v(P_{s_l})`, recovering `a_i - p_l` under
     `μ` and bounding modeled-price error by `δ` under `δ / 6` mark comparisons.
   * Section D.2 shortfall perturbation bound (`BipOpenGraph.abs_rowShortfall_sub_le_of_compressed`),
     capped-threshold payment lemma (`OptimalPrivateFit.exists_payable_subset_at_capped_threshold`),
     and withdrawal-tax anchor-budget bound (`tax_mul_error_le_div`, `sum_tax_mul_error_le`).
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

section PrivateTitlesAndWeights

variable {Buyer Title : Type*}

/-- Title `l` is private to reader class `H` in `G` if every open reader of `l` belongs to `H`
(Appendix D, p. 43, lines 2270–2271). -/
def BipOpenGraph.IsPrivateTo [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (l : Title) : Prop :=
  G.readers l ⊆ H

instance BipOpenGraph.instDecidableIsPrivateTo [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (l : Title) :
    Decidable (G.IsPrivateTo H l) :=
  inferInstanceAs (Decidable (G.readers l ⊆ H))

/-- Finset of titles private to reader class `H`. -/
def BipOpenGraph.privateTitles [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) : Finset Title :=
  Finset.univ.filter (G.IsPrivateTo H)

@[simp]
lemma BipOpenGraph.mem_privateTitles [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {l : Title} :
    l ∈ G.privateTitles H ↔ G.IsPrivateTo H l := by
  simp [BipOpenGraph.privateTitles]

/-- In any open graph with a perfect matching `M₀`, every title has at least one open reader
(namely `M₀.symm l`). -/
lemma BipOpenGraph.readers_nonempty_of_perfectMatchings [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty) (l : Title) :
    (G.readers l).Nonempty := by
  obtain ⟨M₀, hM₀⟩ := hM
  rw [G.mem_perfectMatchings] at hM₀
  refine ⟨M₀.symm l, G.mem_readers.mpr ?_⟩
  simpa using hM₀ (M₀.symm l)

/-- Every title private to `H` has degree at most `|H|`. -/
lemma BipOpenGraph.titleDeg_le_card_of_isPrivateTo [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {l : Title}
    (hpriv : G.IsPrivateTo H l) :
    G.titleDeg l ≤ H.card :=
  Finset.card_le_card hpriv

/-- If `G` has a perfect matching, at most `|H|` titles are private to `H`
(Appendix D, p. 43, lines 2271–2272). -/
lemma BipOpenGraph.card_privateTitles_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty) (H : Finset Buyer) :
    (G.privateTitles H).card ≤ H.card := by
  obtain ⟨M₀, hM₀⟩ := hM
  rw [G.mem_perfectMatchings] at hM₀
  refine Finset.card_le_card_of_injOn (fun l => M₀.symm l) ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, G.mem_privateTitles] at hl
    have hread : M₀.symm l ∈ G.readers l := by
      rw [G.mem_readers]
      simpa using hM₀ (M₀.symm l)
    exact Finset.mem_coe.mpr (hl hread)
  · intro l₁ _ l₂ _ hEq
    exact M₀.symm.injective hEq

/-- Nonempty-reader variant: at most `|H|` titles with nonempty open reader set are private to `H`
(even without using `|Buyer| = |Title|` beyond `G.perfectMatchings.Nonempty`). -/
lemma BipOpenGraph.card_privateTitles_nonempty_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty) (H : Finset Buyer) :
    (Finset.univ.filter (fun l : Title => G.IsPrivateTo H l ∧ (G.readers l).Nonempty)).card ≤
      H.card := by
  refine le_trans (Finset.card_le_card ?_) (G.card_privateTitles_le hM H)
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_privateTitles] at hl ⊢
  exact hl.1

/-- Heavy private incidences `E` of class `H` at degree cutoff `d`: open edges `(i, l)` with
`i ∈ H`, `l` private to `H`, and `d ≤ titleDeg l` (Appendix D, p. 43, lines 2277–2279). -/
def BipOpenGraph.heavyPrivateEdges [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ) : Finset (Buyer × Title) :=
  G.edges.filter (fun e => e.1 ∈ H ∧ G.IsPrivateTo H e.2 ∧ d ≤ G.titleDeg e.2)

/-- Light private incidences of class `H` below degree cutoff `d`. -/
def BipOpenGraph.lightPrivateEdges [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ) : Finset (Buyer × Title) :=
  G.edges.filter (fun e => e.1 ∈ H ∧ G.IsPrivateTo H e.2 ∧ G.titleDeg e.2 < d)

@[simp]
lemma BipOpenGraph.mem_heavyPrivateEdges [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {e : Buyer × Title} :
    e ∈ G.heavyPrivateEdges H d ↔
      e ∈ G.edges ∧ e.1 ∈ H ∧ G.IsPrivateTo H e.2 ∧ d ≤ G.titleDeg e.2 := by
  simp [BipOpenGraph.heavyPrivateEdges]

@[simp]
lemma BipOpenGraph.mem_lightPrivateEdges [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {e : Buyer × Title} :
    e ∈ G.lightPrivateEdges H d ↔
      e ∈ G.edges ∧ e.1 ∈ H ∧ G.IsPrivateTo H e.2 ∧ G.titleDeg e.2 < d := by
  simp [BipOpenGraph.lightPrivateEdges]

/-- Reciprocal-degree weight `1 / deg_G(l)` of an incidence `e = (i, l)` (line 2278). -/
noncomputable def BipOpenGraph.edgeWeight [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (e : Buyer × Title) : ℝ :=
  1 / (G.titleDeg e.2 : ℝ)

/-- Unqualified alias for `BipOpenGraph.edgeWeight`. -/
noncomputable abbrev edgeWeight [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (e : Buyer × Title) : ℝ :=
  G.edgeWeight e

lemma BipOpenGraph.edgeWeight_nonneg [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (e : Buyer × Title) :
    0 ≤ G.edgeWeight e := by
  unfold BipOpenGraph.edgeWeight
  positivity

lemma BipOpenGraph.one_le_titleDeg_of_mem_edges [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {e : Buyer × Title} (he : e ∈ G.edges) :
    1 ≤ G.titleDeg e.2 :=
  Finset.card_pos.mpr ⟨e.1, G.mem_readers.mpr he⟩

lemma BipOpenGraph.edgeWeight_pos_of_mem_edges [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {e : Buyer × Title} (he : e ∈ G.edges) :
    0 < G.edgeWeight e := by
  unfold BipOpenGraph.edgeWeight
  have hdeg : (0 : ℝ) < (G.titleDeg e.2 : ℝ) :=
    Nat.cast_pos.mpr (G.one_le_titleDeg_of_mem_edges he)
  exact one_div_pos.mpr hdeg

/-- Every heavy private incidence `e ∈ E` of class `H` has reciprocal-degree weight at least
`1 / |H|` (line 2298). Note that `e ∈ G.edges` already forces `1 ≤ titleDeg e.2 ≤ |H|`, so this
holds for every `d : ℕ` (in particular whenever `1 ≤ d`). -/
lemma BipOpenGraph.one_div_card_le_edgeWeight [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ}
    {e : Buyer × Title} (he : e ∈ G.heavyPrivateEdges H d) :
    1 / (H.card : ℝ) ≤ G.edgeWeight e := by
  rw [G.mem_heavyPrivateEdges] at he
  rcases he with ⟨hedge, _, hpriv, _⟩
  unfold BipOpenGraph.edgeWeight
  have hpos : (0 : ℝ) < (G.titleDeg e.2 : ℝ) :=
    Nat.cast_pos.mpr (G.one_le_titleDeg_of_mem_edges hedge)
  have hle : (G.titleDeg e.2 : ℝ) ≤ (H.card : ℝ) :=
    Nat.cast_le.mpr (G.titleDeg_le_card_of_isPrivateTo hpriv)
  exact one_div_le_one_div_of_le hpos hle

/-- Any subset `S ⊆ E` of total reciprocal-degree weight at most `1 / 8` has cardinality at most
`|H| / 8` (lines 2297–2298). -/
lemma BipOpenGraph.card_le_div_eight_of_weight_le [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ}
    {S : Finset (Buyer × Title)} (hSE : S ⊆ G.heavyPrivateEdges H d)
    (hw : ∑ e ∈ S, G.edgeWeight e ≤ (1 : ℝ) / 8) :
    S.card ≤ H.card / 8 := by
  by_cases hSne : S.Nonempty
  · obtain ⟨e₀, he₀⟩ := hSne
    have he₀E := hSE he₀
    rw [G.mem_heavyPrivateEdges] at he₀E
    have hHpos : (0 : ℝ) < (H.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀.1, he₀E.2.1⟩)
    have hsum_ge : (S.card : ℝ) * (1 / (H.card : ℝ)) ≤ ∑ e ∈ S, G.edgeWeight e := by
      calc
        (S.card : ℝ) * (1 / (H.card : ℝ)) = ∑ _e ∈ S, (1 / (H.card : ℝ)) := by simp
        _ ≤ ∑ e ∈ S, G.edgeWeight e :=
          Finset.sum_le_sum (fun e he => G.one_div_card_le_edgeWeight (hSE he))
    have hbound : (S.card : ℝ) * (1 / (H.card : ℝ)) ≤ (1 : ℝ) / 8 := hsum_ge.trans hw
    have h8r : (8 : ℝ) * (S.card : ℝ) ≤ (H.card : ℝ) := by
      have h1 : (S.card : ℝ) / (H.card : ℝ) ≤ 1 / 8 := by simpa [div_eq_mul_inv] using hbound
      rw [div_le_div_iff₀ hHpos (by norm_num : (0 : ℝ) < 8)] at h1
      linarith
    have h8 : 8 * S.card ≤ H.card := by exact_mod_cast h8r
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp [hSne]

/-- Open row maximum `M_i = max_{l ∈ N(i)} A_{i, l}` (returns `0` if `N(i)` is empty). -/
noncomputable def BipOpenGraph.openRowMax [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (i : Buyer) : ℝ :=
  if hne : (G.neighbors i).Nonempty then
    (G.neighbors i).sup' hne (fun l => A i l)
  else
    0

/-- Unqualified alias for `BipOpenGraph.openRowMax`. -/
noncomputable abbrev openRowMax [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ) (i : Buyer) : ℝ :=
  G.openRowMax A i

lemma BipOpenGraph.le_openRowMax [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ) {i : Buyer} {l : Title}
    (hl : (i, l) ∈ G.edges) :
    A i l ≤ G.openRowMax A i := by
  have hmem : l ∈ G.neighbors i := G.mem_neighbors.mpr hl
  have hne : (G.neighbors i).Nonempty := ⟨l, hmem⟩
  simp only [BipOpenGraph.openRowMax, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun l' => A i l') hmem

lemma BipOpenGraph.openRowMax_le_of_forall [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {i : Buyer} {c : ℝ}
    (hne : (G.neighbors i).Nonempty) (h : ∀ l : Title, (i, l) ∈ G.edges → A i l ≤ c) :
    G.openRowMax A i ≤ c := by
  simp only [BipOpenGraph.openRowMax, hne, ↓reduceDIte, Finset.sup'_le_iff]
  intro l hl
  exact h l (G.mem_neighbors.mp hl)

lemma BipOpenGraph.rowShortfall_eq_openRowMax_sub [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) {i : Buyer} (hi : (i, M i) ∈ G.edges) :
    G.rowShortfall A M i = G.openRowMax A i - A i (M i) := by
  have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi⟩
  simp only [BipOpenGraph.rowShortfall, BipOpenGraph.openRowMax, hne, ↓reduceDIte]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro l hl
    exact sub_le_sub_right (Finset.le_sup' (fun l' => A i l') hl) (A i (M i))
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro l hl
    have hle : A i l - A i (M i) ≤ (G.neighbors i).sup' hne (fun l' => A i l' - A i (M i)) :=
      Finset.le_sup' (fun l' => A i l' - A i (M i)) hl
    linarith

end PrivateTitlesAndWeights

section ChebyshevFitExistence

variable {Buyer Title : Type*}

/-- Maximum additive fit error `max_{e ∈ F} |A_{i, l} - u_i - p_l|` on edge set `F`
(`0` when `F` is empty; Appendix D, p. 43, lines 2281–2283). -/
noncomputable def fitMaxError (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ)
    (u : Buyer → ℝ) (p : Title → ℝ) : ℝ :=
  if hF : F.Nonempty then
    F.sup' hF (fun e => |A e.1 e.2 - u e.1 - p e.2|)
  else
    0

lemma fitMaxError_empty (A : Buyer → Title → ℝ) (u : Buyer → ℝ) (p : Title → ℝ) :
    fitMaxError ∅ A u p = 0 := by
  simp [fitMaxError]

lemma fitMaxError_nonneg (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ)
    (u : Buyer → ℝ) (p : Title → ℝ) :
    0 ≤ fitMaxError F A u p := by
  unfold fitMaxError
  split_ifs with hF
  · obtain ⟨e, he⟩ := hF
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun e' : Buyer × Title => |A e'.1 e'.2 - u e'.1 - p e'.2|) he)
  · exact le_rfl

lemma abs_sub_le_fitMaxError {F : Finset (Buyer × Title)} (A : Buyer → Title → ℝ)
    (u : Buyer → ℝ) (p : Title → ℝ) {e : Buyer × Title} (he : e ∈ F) :
    |A e.1 e.2 - u e.1 - p e.2| ≤ fitMaxError F A u p := by
  have hF : F.Nonempty := ⟨e, he⟩
  simp only [fitMaxError, hF, ↓reduceDIte]
  exact Finset.le_sup' (f := fun e' : Buyer × Title => |A e'.1 e'.2 - u e'.1 - p e'.2|) he

lemma fitMaxError_le_iff {F : Finset (Buyer × Title)} {A : Buyer → Title → ℝ}
    {u : Buyer → ℝ} {p : Title → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    fitMaxError F A u p ≤ B ↔ ∀ e ∈ F, |A e.1 e.2 - u e.1 - p e.2| ≤ B := by
  unfold fitMaxError
  split_ifs with hF
  · rw [Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    simp [hB]

lemma fitMaxError_lt_iff {F : Finset (Buyer × Title)} {A : Buyer → Title → ℝ}
    {u : Buyer → ℝ} {p : Title → ℝ} {B : ℝ} (hB : 0 < B) :
    fitMaxError F A u p < B ↔ ∀ e ∈ F, |A e.1 e.2 - u e.1 - p e.2| < B := by
  unfold fitMaxError
  split_ifs with hF
  · rw [Finset.sup'_lt_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    simp [hB]

/-- Continuity of `(u, p) ↦ fitMaxError F A u p` on the product space `(Buyer → ℝ) × (Title → ℝ)`. -/
lemma continuous_fitMaxError (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ) :
    Continuous (fun x : (Buyer → ℝ) × (Title → ℝ) => fitMaxError F A x.1 x.2) := by
  induction F using Finset.cons_induction with
  | empty =>
      simpa [fitMaxError] using (continuous_const : Continuous fun _ : (Buyer → ℝ) × (Title → ℝ) => (0 : ℝ))
  | cons e₀ s hnotmem ih =>
      have hsingle : Continuous (fun x : (Buyer → ℝ) × (Title → ℝ) =>
          |A e₀.1 e₀.2 - x.1 e₀.1 - x.2 e₀.2|) :=
        ((continuous_const.sub ((continuous_apply e₀.1).comp continuous_fst)).sub
          ((continuous_apply e₀.2).comp continuous_snd)).abs
      by_cases hs : s.Nonempty
      · have heq : (fun x : (Buyer → ℝ) × (Title → ℝ) =>
            fitMaxError (s.cons e₀ hnotmem) A x.1 x.2) =
            (fun x => max |A e₀.1 e₀.2 - x.1 e₀.1 - x.2 e₀.2| (fitMaxError s A x.1 x.2)) := by
          ext x
          have hcons : (s.cons e₀ hnotmem).Nonempty := Finset.cons_nonempty hnotmem
          simp only [fitMaxError, hcons, hs, ↓reduceDIte, Finset.sup'_cons hs]
        rw [heq]
        exact hsingle.max ih
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have heq : (fun x : (Buyer → ℝ) × (Title → ℝ) =>
            fitMaxError (Finset.cons e₀ ∅ hnotmem) A x.1 x.2) =
            (fun x => |A e₀.1 e₀.2 - x.1 e₀.1 - x.2 e₀.2|) := by
          ext x
          simp [fitMaxError]
        rw [heq]
        exact hsingle

/-- Canonical anchor vertex chosen uniformly on each connected component of a `SimpleGraph V`. -/
private noncomputable def compAnchor {V : Type*} (Γ : SimpleGraph V) (v : V) : V :=
  @Classical.choose V (fun u => Γ.Reachable v u) ⟨v, SimpleGraph.Reachable.refl v⟩

private lemma compAnchor_reachable {V : Type*} (Γ : SimpleGraph V) (v : V) :
    Γ.Reachable v (compAnchor Γ v) :=
  @Classical.choose_spec V (fun u => Γ.Reachable v u) ⟨v, SimpleGraph.Reachable.refl v⟩

private lemma compAnchor_eq_of_reachable {V : Type*} {Γ : SimpleGraph V} {v₁ v₂ : V}
    (h : Γ.Reachable v₁ v₂) :
    compAnchor Γ v₁ = compAnchor Γ v₂ := by
  have hpred : (fun u => Γ.Reachable v₁ u) = (fun u => Γ.Reachable v₂ u) :=
    funext fun u => propext ⟨fun h1 => h.symm.trans h1, fun h2 => h.trans h2⟩
  simp only [compAnchor, hpred]

/-- Along any walk `w` in `Γ`, if adjacent vertices differ in potential `φ` by at most `C` (`0 ≤ C`),
then the endpoints of `w` differ in `φ` by at most `w.length * C`. -/
private lemma abs_sub_le_walk_length_mul {V : Type*} {Γ : SimpleGraph V}
    (φ : V → ℝ) {C : ℝ} (hadj : ∀ ⦃x y : V⦄, Γ.Adj x y → |φ x - φ y| ≤ C)
    {x₀ y₀ : V} (w : Γ.Walk x₀ y₀) :
    |φ x₀ - φ y₀| ≤ (w.length : ℝ) * C := by
  induction w with
  | nil => simp
  | @cons u v z huv wvz ih =>
      have h1 : |φ u - φ v| ≤ C := hadj huv
      have htri : |φ u - φ z| ≤ |φ u - φ v| + |φ v - φ z| := by
        have : φ u - φ z = (φ u - φ v) + (φ v - φ z) := by ring
        rw [this]
        exact abs_add_le _ _
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- For any fixed finite set `F ⊆ Buyer × Title` and score table `A`, the Chebyshev (`L_∞`)
additive approximation problem `inf_{u, p} fitMaxError F A u p` attains an exact global minimum
`(u_opt, p_opt)` on `(Buyer → ℝ) × (Title → ℝ)`. -/
theorem exists_min_fitMaxError [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ) :
    ∃ (u_opt : Buyer → ℝ) (p_opt : Title → ℝ),
      ∀ (u : Buyer → ℝ) (p : Title → ℝ),
        fitMaxError F A u_opt p_opt ≤ fitMaxError F A u p := by
  let R₀ : ℝ := fitMaxError F A 0 0
  have hR₀ : 0 ≤ R₀ := fitMaxError_nonneg F A 0 0
  let M_A : ℝ := ∑ e ∈ F, |A e.1 e.2|
  have hMA : 0 ≤ M_A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let stepB : ℝ := R₀ + M_A
  have hstepB : 0 ≤ stepB := add_nonneg hR₀ hMA
  let B : ℝ := (Fintype.card (Buyer ⊕ Title) : ℝ) * stepB
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hstepB
  let boxU : Set (Buyer → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  let boxP : Set (Title → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  let K : Set ((Buyer → ℝ) × (Title → ℝ)) := boxU ×ˢ boxP
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      (isCompact_univ_pi (fun _ => isCompact_Icc))
  have h0_mem : ((0 : Buyer → ℝ), (0 : Title → ℝ)) ∈ K := by
    refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      simp only [Pi.zero_apply, Set.mem_Icc] <;>
      exact ⟨by linarith, hB⟩
  have hK_ne : K.Nonempty := ⟨(0, 0), h0_mem⟩
  let obj : (Buyer → ℝ) × (Title → ℝ) → ℝ := fun x => fitMaxError F A x.1 x.2
  obtain ⟨⟨u_opt, p_opt⟩, hopt_mem, hopt_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_fitMaxError F A).continuousOn
  refine ⟨u_opt, p_opt, fun u p => ?_⟩
  have hopt_le_R₀ : fitMaxError F A u_opt p_opt ≤ R₀ :=
    isMinOn_iff.mp hopt_min (0, 0) h0_mem
  by_cases hle : fitMaxError F A u p ≤ R₀
  · -- Gauge-fix the signed potential `φ = Sum.elim u (-p)` on each connected component of `F`.
    let Γ : SimpleGraph (Buyer ⊕ Title) := (BipOpenGraph.mk F).toSimpleGraph
    let φ : Buyer ⊕ Title → ℝ := Sum.elim u (fun l => - p l)
    let φ' : Buyer ⊕ Title → ℝ := fun v => φ v - φ (compAnchor Γ v)
    let u' : Buyer → ℝ := fun i => φ' (Sum.inl i)
    let p' : Title → ℝ := fun l => - φ' (Sum.inr l)
    have h_err_eq : fitMaxError F A u' p' = fitMaxError F A u p := by
      unfold fitMaxError
      split_ifs with hF
      · refine Finset.sup'_congr hF rfl (fun e he => ?_)
        have hadj : Γ.Adj (Sum.inl e.1) (Sum.inr e.2) := he
        have hanch : compAnchor Γ (Sum.inl e.1) = compAnchor Γ (Sum.inr e.2) :=
          compAnchor_eq_of_reachable hadj.reachable
        have hsum : u' e.1 + p' e.2 = u e.1 + p e.2 := by
          dsimp [u', p', φ', φ]
          rw [hanch]
          ring
        have hsub : A e.1 e.2 - u' e.1 - p' e.2 = A e.1 e.2 - u e.1 - p e.2 := by linarith
        rw [hsub]
      · rfl
    have hadj_bound : ∀ ⦃x y : Buyer ⊕ Title⦄, Γ.Adj x y → |φ x - φ y| ≤ stepB := by
      intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact False.elim hxy
          | inr l =>
              have he : (i, l) ∈ F := hxy
              have herr : |A i l - u i - p l| ≤ R₀ :=
                le_trans (abs_sub_le_fitMaxError A u p he) hle
              have hAi : |A i l| ≤ M_A :=
                Finset.single_le_sum (f := fun e : Buyer × Title => |A e.1 e.2|)
                  (fun _ _ => abs_nonneg _) he
              have hdecomp : φ (Sum.inl i) - φ (Sum.inr l) =
                  A i l - (A i l - u i - p l) := by
                dsimp [φ]; ring
              rw [hdecomp]
              exact le_trans (abs_sub _ _) (by dsimp [stepB]; linarith)
      | inr l =>
          cases y with
          | inl i =>
              have he : (i, l) ∈ F := hxy
              have herr : |A i l - u i - p l| ≤ R₀ :=
                le_trans (abs_sub_le_fitMaxError A u p he) hle
              have hAi : |A i l| ≤ M_A :=
                Finset.single_le_sum (f := fun e : Buyer × Title => |A e.1 e.2|)
                  (fun _ _ => abs_nonneg _) he
              have hdecomp : φ (Sum.inr l) - φ (Sum.inl i) =
                  (A i l - u i - p l) - A i l := by
                dsimp [φ]; ring
              rw [hdecomp]
              exact le_trans (abs_sub _ _) (by dsimp [stepB]; linarith)
          | inr l' => exact False.elim hxy
    have hφ'_bound : ∀ v : Buyer ⊕ Title, |φ' v| ≤ B := by
      intro v
      obtain ⟨w⟩ := compAnchor_reachable Γ v
      let pth := w.bypass
      have hpth : pth.IsPath := w.bypass_isPath
      have hlen_lt : pth.length ≤ Fintype.card (Buyer ⊕ Title) := by
        have hsup := hpth.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hsup
        omega
      have hwalk := abs_sub_le_walk_length_mul φ hadj_bound pth
      have hmul : (pth.length : ℝ) * stepB ≤ B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_lt) hstepB
      exact le_trans hwalk hmul
    have hmem' : (u', p') ∈ K := by
      refine ⟨fun i _ => abs_le.mp (hφ'_bound (Sum.inl i)),
              fun l _ => abs_le.mp ?_⟩
      dsimp [p']
      rw [abs_neg]
      exact hφ'_bound (Sum.inr l)
    calc
      fitMaxError F A u_opt p_opt ≤ fitMaxError F A u' p' :=
        isMinOn_iff.mp hopt_min (u', p') hmem'
      _ = fitMaxError F A u p := h_err_eq
  · exact le_trans hopt_le_R₀ (le_of_not_ge hle)

/-- Optimal `L_∞` fit error for a fixed edge set `F` and table `A`, equal to the infimum over all
`(u, p)`. -/
noncomputable def optFixedSetFitError [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ) : ℝ :=
  let h := exists_min_fitMaxError F A
  fitMaxError F A h.choose h.choose_spec.choose

lemma optFixedSetFitError_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ)
    (u : Buyer → ℝ) (p : Title → ℝ) :
    optFixedSetFitError F A ≤ fitMaxError F A u p := by
  unfold optFixedSetFitError
  exact (exists_min_fitMaxError F A).choose_spec.choose_spec u p

lemma optFixedSetFitError_eq_csInf [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ) :
    optFixedSetFitError F A =
      sInf (Set.range (fun x : (Buyer → ℝ) × (Title → ℝ) => fitMaxError F A x.1 x.2)) := by
  let h := exists_min_fitMaxError F A
  let u₀ := h.choose
  let p₀ := h.choose_spec.choose
  have hmin : ∀ x : (Buyer → ℝ) × (Title → ℝ),
      fitMaxError F A u₀ p₀ ≤ fitMaxError F A x.1 x.2 :=
    fun x => h.choose_spec.choose_spec x.1 x.2
  apply le_antisymm
  · refine le_csInf ⟨fitMaxError F A 0 0, ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hmin x
  · exact csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact fitMaxError_nonneg F A x.1 x.2⟩
      ⟨(u₀, p₀), rfl⟩

/-- Valid exception sets `S ⊆ E` of reciprocal-degree weight at most `1 / 8` (line 2281). -/
noncomputable def validExceptionSets [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ) :
    Finset (Finset (Buyer × Title)) :=
  letI := Classical.decPred (fun S : Finset (Buyer × Title) =>
    ∑ e ∈ S, G.edgeWeight e ≤ (1 : ℝ) / 8)
  (G.heavyPrivateEdges H d).powerset.filter
    (fun S => ∑ e ∈ S, G.edgeWeight e ≤ (1 : ℝ) / 8)

lemma empty_mem_validExceptionSets [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ) :
    ∅ ∈ validExceptionSets G H d := by
  unfold validExceptionSets
  simp

lemma validExceptionSets_nonempty [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ) :
    (validExceptionSets G H d).Nonempty :=
  ⟨∅, empty_mem_validExceptionSets G H d⟩

/-- An exact global minimizer `(S, u, p)` of `max_{e ∈ E \ S} |A_{i, l} - u_i - p_l|` over all
exception sets `S ⊆ E` of reciprocal-degree weight `≤ 1 / 8` and row/title terms `(u, p)`
(Appendix D, p. 43, lines 2281–2283). -/
structure OptimalPrivateFit [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ)
    (A : Buyer → Title → ℝ) where
  S : Finset (Buyer × Title)
  u : Buyer → ℝ
  p : Title → ℝ
  S_subset : S ⊆ G.heavyPrivateEdges H d
  S_weight_le : ∑ e ∈ S, G.edgeWeight e ≤ (1 : ℝ) / 8
  is_min : ∀ (S' : Finset (Buyer × Title)),
    S' ⊆ G.heavyPrivateEdges H d →
    (∑ e ∈ S', G.edgeWeight e ≤ (1 : ℝ) / 8) →
    ∀ (u' : Buyer → ℝ) (p' : Title → ℝ),
      fitMaxError (G.heavyPrivateEdges H d \ S) A u p ≤
        fitMaxError (G.heavyPrivateEdges H d \ S') A u' p'

/-- Existence of an exact global minimizer `(S_opt, u_opt, p_opt)` for the private fit problem
(Appendix D, p. 43, lines 2281–2283). -/
theorem exists_optimalPrivateFit [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ)
    (A : Buyer → Title → ℝ) :
    Nonempty (OptimalPrivateFit G H d A) := by
  let E := G.heavyPrivateEdges H d
  obtain ⟨S_opt, hS_mem, hS_min⟩ :=
    Finset.exists_min_image (validExceptionSets G H d)
      (fun S => optFixedSetFitError (E \ S) A)
      (validExceptionSets_nonempty G H d)
  have hS_sub : S_opt ⊆ E := by
    unfold validExceptionSets at hS_mem
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS_mem
    exact hS_mem.1
  have hS_wt : ∑ e ∈ S_opt, G.edgeWeight e ≤ (1 : ℝ) / 8 := by
    unfold validExceptionSets at hS_mem
    simp only [Finset.mem_filter] at hS_mem
    exact hS_mem.2
  let hmin_fixed := exists_min_fitMaxError (E \ S_opt) A
  let u_opt := hmin_fixed.choose
  let p_opt := hmin_fixed.choose_spec.choose
  have h_eq : fitMaxError (E \ S_opt) A u_opt p_opt = optFixedSetFitError (E \ S_opt) A := rfl
  refine ⟨⟨S_opt, u_opt, p_opt, hS_sub, hS_wt, ?_⟩⟩
  intro S' hS'_sub hS'_wt u' p'
  have hS'_mem : S' ∈ validExceptionSets G H d := by
    unfold validExceptionSets
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS'_sub, hS'_wt⟩
  calc
    fitMaxError (E \ S_opt) A u_opt p_opt
      = optFixedSetFitError (E \ S_opt) A := h_eq
    _ ≤ optFixedSetFitError (E \ S') A := hS_min S' hS'_mem
    _ ≤ fitMaxError (E \ S') A u' p' := optFixedSetFitError_le (E \ S') A u' p'

/-- Canonical chosen optimal private fit for `(G, H, d, A)`. -/
noncomputable def chooseOptimalPrivateFit [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (H : Finset Buyer) (d : ℕ)
    (A : Buyer → Title → ℝ) : OptimalPrivateFit G H d A :=
  Classical.choice (exists_optimalPrivateFit G H d A)

end ChebyshevFitExistence

section LemmaD1

open BipOpenGraph

variable {Buyer Title : Type*}

namespace OptimalPrivateFit

/-- Minimum `L_∞` fit error `g ≥ 0` attained by `fit` (line 2283). -/
noncomputable def g [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) : ℝ :=
  fitMaxError (G.heavyPrivateEdges H d \ fit.S) A fit.u fit.p

/-- Class row-error bound `b_H = 2 g` (line 2283). -/
noncomputable def b [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) : ℝ :=
  2 * fit.g

lemma g_nonneg [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) :
    0 ≤ fit.g :=
  fitMaxError_nonneg _ A fit.u fit.p

lemma b_nonneg [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) :
    0 ≤ fit.b := by
  unfold OptimalPrivateFit.b
  linarith [fit.g_nonneg]

lemma abs_sub_le_g [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) {e : Buyer × Title}
    (he : e ∈ G.heavyPrivateEdges H d \ fit.S) :
    |A e.1 e.2 - fit.u e.1 - fit.p e.2| ≤ fit.g :=
  abs_sub_le_fitMaxError A fit.u fit.p he

lemma g_eq_zero_of_empty [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (hemp : G.heavyPrivateEdges H d = ∅) :
    fit.g = 0 := by
  simp [OptimalPrivateFit.g, hemp, fitMaxError]

lemma card_S_le [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) :
    fit.S.card ≤ H.card / 8 :=
  G.card_le_div_eight_of_weight_le fit.S_subset fit.S_weight_le

/-- `fit.g` equals the global infimum of `fitMaxError (E \ S') A u' p'` over all valid `(S', u', p')`. -/
lemma g_eq_csInf [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) :
    fit.g = sInf { err : ℝ |
      ∃ S' ⊆ G.heavyPrivateEdges H d,
        (∑ e ∈ S', G.edgeWeight e ≤ (1 : ℝ) / 8) ∧
        ∃ (u' : Buyer → ℝ) (p' : Title → ℝ),
          err = fitMaxError (G.heavyPrivateEdges H d \ S') A u' p' } := by
  apply le_antisymm
  · refine le_csInf ⟨fit.g, ⟨fit.S, fit.S_subset, fit.S_weight_le, fit.u, fit.p, rfl⟩⟩ ?_
    rintro _ ⟨S', hS', hw', u', p', rfl⟩
    exact fit.is_min S' hS' hw' u' p'
  · refine csInf_le ⟨0, ?_⟩ ⟨fit.S, fit.S_subset, fit.S_weight_le, fit.u, fit.p, rfl⟩
    rintro _ ⟨S', _, _, u', p', rfl⟩
    exact fitMaxError_nonneg _ A u' p'

/-- Compressed upper-bound table `Â` for reader class `H` and prescribed matching `M₀`:
keeps exceptions `S`, prescribed matching entries `(i, M₀ i)`, light private titles (`< d`),
public titles, and rows outside `H` exact, and sets
`Â_{i, l} = min (rowMax G A i) (u_i + p_l + g)` on `(E \ S) \ {(i, M₀ i)}`
(Lemma D.1, lines 2294–2297). -/
noncomputable def compressedTable [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) (i : Buyer) (l : Title) : ℝ :=
  if (i, l) ∈ G.heavyPrivateEdges H d \ fit.S ∧ l ≠ M₀ i then
    min (G.openRowMax A i) (fit.u i + fit.p l + fit.g)
  else
    A i l

@[simp]
lemma compressedTable_matching [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) (i : Buyer) :
    fit.compressedTable M₀ i (M₀ i) = A i (M₀ i) := by
  simp [OptimalPrivateFit.compressedTable]

lemma compressedTable_of_mem_S [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) {i : Buyer} {l : Title}
    (hS : (i, l) ∈ fit.S) :
    fit.compressedTable M₀ i l = A i l := by
  unfold OptimalPrivateFit.compressedTable
  split_ifs with h
  · exact False.elim ((Finset.mem_sdiff.mp h.1).2 hS)
  · rfl

lemma compressedTable_of_not_mem_H [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) {i : Buyer} {l : Title}
    (hi : i ∉ H) :
    fit.compressedTable M₀ i l = A i l := by
  unfold OptimalPrivateFit.compressedTable
  split_ifs with h
  · have hE := (Finset.mem_sdiff.mp h.1).1
    rw [G.mem_heavyPrivateEdges] at hE
    exact False.elim (hi hE.2.1)
  · rfl

lemma compressedTable_of_not_private [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) {i : Buyer} {l : Title}
    (hpub : ¬ G.IsPrivateTo H l) :
    fit.compressedTable M₀ i l = A i l := by
  unfold OptimalPrivateFit.compressedTable
  split_ifs with h
  · have hE := (Finset.mem_sdiff.mp h.1).1
    rw [G.mem_heavyPrivateEdges] at hE
    exact False.elim (hpub hE.2.2.1)
  · rfl

lemma compressedTable_of_light [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) {i : Buyer} {l : Title}
    (hlight : G.titleDeg l < d) :
    fit.compressedTable M₀ i l = A i l := by
  unfold OptimalPrivateFit.compressedTable
  split_ifs with h
  · have hE := (Finset.mem_sdiff.mp h.1).1
    rw [G.mem_heavyPrivateEdges] at hE
    exact False.elim (not_le_of_gt hlight hE.2.2.2)
  · rfl

/-- Upper-bound and `b_H = 2 g` row-error guarantee on every open edge `(i, l) ∈ G.edges`
(Lemma D.1, lines 2286–2287 and 2295–2297). -/
theorem le_compressedTable_and_le_add_b [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title)
    {i : Buyer} {l : Title} (hedge : (i, l) ∈ G.edges) :
    A i l ≤ fit.compressedTable M₀ i l ∧
      fit.compressedTable M₀ i l ≤ A i l + fit.b := by
  unfold OptimalPrivateFit.compressedTable
  split_ifs with hcond
  · have hdiff : |A i l - fit.u i - fit.p l| ≤ fit.g := fit.abs_sub_le_g hcond.1
    rw [abs_le] at hdiff
    have hrow : A i l ≤ G.openRowMax A i := G.le_openRowMax A hedge
    constructor
    · exact le_min hrow (by linarith [hdiff.2])
    · refine le_trans (min_le_right _ _) ?_
      unfold OptimalPrivateFit.b
      linarith [hdiff.1]
  · exact ⟨le_rfl, le_add_of_nonneg_right fit.b_nonneg⟩

/-- Class-scoped statement of `le_compressedTable_and_le_add_b` for `i ∈ H`. -/
theorem le_compressedTable_and_le_add_b_on_class [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) :
    ∀ i ∈ H, ∀ l : Title, (i, l) ∈ G.edges →
      A i l ≤ fit.compressedTable M₀ i l ∧
        fit.compressedTable M₀ i l ≤ A i l + fit.b :=
  fun _ _ _ hedge => fit.le_compressedTable_and_le_add_b M₀ hedge

/-- Open row maxima are preserved everywhere by `fit.compressedTable M₀`
(Lemma D.1, line 2287 and line 2297). -/
theorem rowMax_compressedTable [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (M₀ : Buyer ≃ Title) (i : Buyer) :
    G.openRowMax (fit.compressedTable M₀) i = G.openRowMax A i := by
  by_cases hne : (G.neighbors i).Nonempty
  · apply le_antisymm
    · refine G.openRowMax_le_of_forall hne (fun l hl => ?_)
      unfold OptimalPrivateFit.compressedTable
      split_ifs
      · exact min_le_left _ _
      · exact G.le_openRowMax A hl
    · refine G.openRowMax_le_of_forall hne (fun l hl => ?_)
      exact (fit.le_compressedTable_and_le_add_b M₀ hl).1.trans
        (G.le_openRowMax (fit.compressedTable M₀) hl)
  · simp [BipOpenGraph.openRowMax, hne]

/-- Open row shortfalls under `M₀` are preserved everywhere when `(i, M₀ i) ∈ G.edges`. -/
theorem rowShortfall_compressedTable [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) {M₀ : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (i : Buyer) :
    G.rowShortfall (fit.compressedTable M₀) M₀ i = G.rowShortfall A M₀ i := by
  have hi : (i, M₀ i) ∈ G.edges := (G.mem_perfectMatchings.mp hM₀) i
  rw [G.rowShortfall_eq_openRowMax_sub (fit.compressedTable M₀) M₀ hi,
      G.rowShortfall_eq_openRowMax_sub A M₀ hi,
      fit.rowMax_compressedTable M₀ i,
      fit.compressedTable_matching M₀ i]

end OptimalPrivateFit

/-! ### Parameter Count Across All Reader Classes -/

/-- In any open graph with a perfect matching, reader class `H` has at most `|H| * d` light
private incidences below cutoff `d` (line 2299). -/
lemma BipOpenGraph.card_lightPrivateEdges_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    (H : Finset Buyer) (d : ℕ) :
    (G.lightPrivateEdges H d).card ≤ H.card * d := by
  let L_titles : Finset Title := (G.privateTitles H).filter (fun l => G.titleDeg l < d)
  let fiber : Title → Finset (Buyer × Title) := fun l =>
    (G.readers l).map ⟨fun i => (i, l), fun i₁ i₂ h => (Prod.mk.inj h).1⟩
  have hEq : G.lightPrivateEdges H d = L_titles.biUnion fiber := by
    ext ⟨i, l⟩
    simp only [BipOpenGraph.mem_lightPrivateEdges, Finset.mem_biUnion, Finset.mem_filter,
      BipOpenGraph.mem_privateTitles, Finset.mem_map, BipOpenGraph.mem_readers, L_titles, fiber]
    constructor
    · rintro ⟨hedge, _, hpriv, hlt⟩
      exact ⟨l, ⟨hpriv, hlt⟩, i, hedge, rfl⟩
    · rintro ⟨l', ⟨hpriv, hlt⟩, i', hedge, heq⟩
      cases Prod.mk.inj heq with
      | intro hi hl =>
          subst hi; subst hl
          exact ⟨hedge, hpriv (G.mem_readers.mpr hedge), hpriv, hlt⟩
  have hdisj : (L_titles : Set Title).PairwiseDisjoint fiber := by
    intro l₁ _ l₂ _ hne
    change Disjoint (fiber l₁) (fiber l₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [fiber, Finset.mem_map] at he₁ he₂
    rcases he₁ with ⟨i₁, _, rfl⟩
    rcases he₂ with ⟨i₂, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm
  rw [hEq, Finset.card_biUnion hdisj]
  calc
    ∑ l ∈ L_titles, (fiber l).card
      = ∑ l ∈ L_titles, G.titleDeg l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          simp [fiber, BipOpenGraph.titleDeg]
    _ ≤ ∑ _l ∈ L_titles, d := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          have hlt : G.titleDeg l < d := (Finset.mem_filter.mp hl).2
          exact Nat.le_of_lt hlt
    _ = L_titles.card * d := by simp
    _ ≤ (G.privateTitles H).card * d :=
          Nat.mul_le_mul_right d (Finset.card_filter_le _ _)
    _ ≤ H.card * d :=
          Nat.mul_le_mul_right d (G.card_privateTitles_le hM H)

/-- Number of private-representation entries and parameters stored for class `H`:
exceptions `|S|`, prescribed matching entries `|H|`, row terms `|H|`, private title terms
`|privateTitles H|`, and light private incidences `|lightPrivateEdges H d|`
(Lemma D.1, lines 2287–2288 and 2297–2299). -/
def OptimalPrivateFit.classParamCount [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) : ℕ :=
  fit.S.card + H.card + H.card + (G.privateTitles H).card + (G.lightPrivateEdges H d).card

/-- Extended parameter count for class `H` additionally counting the `|H|` open row maxima `M_i`. -/
def OptimalPrivateFit.fullClassParamCount [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) : ℕ :=
  fit.classParamCount + H.card

lemma OptimalPrivateFit.classParamCount_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (hM : G.perfectMatchings.Nonempty) (fit : OptimalPrivateFit G H d A) :
    fit.classParamCount ≤ H.card * (d + 5) := by
  unfold OptimalPrivateFit.classParamCount
  have hS : fit.S.card ≤ H.card / 8 := fit.card_S_le
  have hP : (G.privateTitles H).card ≤ H.card := G.card_privateTitles_le hM H
  have hL : (G.lightPrivateEdges H d).card ≤ H.card * d := G.card_lightPrivateEdges_le hM H d
  have hdiv : H.card / 8 ≤ H.card := Nat.div_le_self H.card 8
  calc
    fit.S.card + H.card + H.card + (G.privateTitles H).card + (G.lightPrivateEdges H d).card
      ≤ H.card + H.card + H.card + H.card + H.card * d := by omega
    _ ≤ H.card * (d + 5) := by
      have : H.card * (d + 5) = H.card * d + 5 * H.card := by ring
      omega

lemma OptimalPrivateFit.fullClassParamCount_le [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (hM : G.perfectMatchings.Nonempty) (fit : OptimalPrivateFit G H d A) :
    fit.fullClassParamCount ≤ H.card * (d + 5) := by
  unfold OptimalPrivateFit.fullClassParamCount OptimalPrivateFit.classParamCount
  have hS : fit.S.card ≤ H.card / 8 := fit.card_S_le
  have hP : (G.privateTitles H).card ≤ H.card := G.card_privateTitles_le hM H
  have hL : (G.lightPrivateEdges H d).card ≤ H.card * d := G.card_lightPrivateEdges_le hM H d
  have hdiv : H.card / 8 ≤ H.card := Nat.div_le_self H.card 8
  have hexpand : H.card * (d + 5) = H.card * d + 5 * H.card := by ring
  omega

/-- Across any pairwise-disjoint family of reader classes `H_c` (`c ∈ C`), the total number of
exceptions, matching entries, row/title terms, and light private incidences (`< d`) is at most
`k * (d + 5)` where `k = Fintype.card Buyer` (Lemma D.1, lines 2287–2288). -/
theorem partition_privateParamCount_le {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {d : ℕ} {A : Buyer → Title → ℝ}
    (C : Finset ι) (H : ι → Finset Buyer)
    (hdisj : (C : Set ι).PairwiseDisjoint H)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A) :
    ∑ c ∈ C, (fit c).classParamCount ≤ Fintype.card Buyer * (d + 5) := by
  have hsum_card : ∑ c ∈ C, (H c).card ≤ Fintype.card Buyer := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  calc
    ∑ c ∈ C, (fit c).classParamCount
      ≤ ∑ c ∈ C, (H c).card * (d + 5) :=
        Finset.sum_le_sum (fun c _ => (fit c).classParamCount_le hM)
    _ = (∑ c ∈ C, (H c).card) * (d + 5) := (Finset.sum_mul C (fun c => (H c).card) (d + 5)).symm
    _ ≤ Fintype.card Buyer * (d + 5) := Nat.mul_le_mul_right (d + 5) hsum_card

/-- Extended partition parameter bound including the open row maxima `M_i` in every class:
still at most `k * (d + 5)`. -/
theorem partition_fullPrivateParamCount_le {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {d : ℕ} {A : Buyer → Title → ℝ}
    (C : Finset ι) (H : ι → Finset Buyer)
    (hdisj : (C : Set ι).PairwiseDisjoint H)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A) :
    ∑ c ∈ C, (fit c).fullClassParamCount ≤ Fintype.card Buyer * (d + 5) := by
  have hsum_card : ∑ c ∈ C, (H c).card ≤ Fintype.card Buyer := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  calc
    ∑ c ∈ C, (fit c).fullClassParamCount
      ≤ ∑ c ∈ C, (H c).card * (d + 5) :=
        Finset.sum_le_sum (fun c _ => (fit c).fullClassParamCount_le hM)
    _ = (∑ c ∈ C, (H c).card) * (d + 5) := (Finset.sum_mul C (fun c => (H c).card) (d + 5)).symm
    _ ≤ Fintype.card Buyer * (d + 5) := Nat.mul_le_mul_right (d + 5) hsum_card

/-- Global compressed upper-bound table across a family of pairwise-disjoint reader classes `H_c`:
on each row `i ∈ H_c`, uses `(fit c).compressedTable M₀ i l`, and keeps rows outside `⋃_{c ∈ C} H_c`
exact. -/
noncomputable def partitionCompressedTable {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {A : Buyer → Title → ℝ}
    (C : Finset ι) (H : ι → Finset Buyer)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A)
    (M₀ : Buyer ≃ Title) (i : Buyer) (l : Title) : ℝ :=
  if hmem : ∃ c ∈ C, i ∈ H c then
    (fit hmem.choose).compressedTable M₀ i l
  else
    A i l

lemma partitionCompressedTable_eq_of_mem {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {A : Buyer → Title → ℝ}
    {C : Finset ι} {H : ι → Finset Buyer}
    (hdisj : (C : Set ι).PairwiseDisjoint H)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A)
    (M₀ : Buyer ≃ Title) {c : ι} (hc : c ∈ C) {i : Buyer} (hi : i ∈ H c) (l : Title) :
    partitionCompressedTable C H fit M₀ i l = (fit c).compressedTable M₀ i l := by
  have hex : ∃ c' ∈ C, i ∈ H c' := ⟨c, hc, hi⟩
  simp only [partitionCompressedTable, hex, ↓reduceDIte]
  obtain ⟨hc', hi'⟩ := hex.choose_spec
  have hceq : hex.choose = c := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hc' hc hne) hi' hi
  rw [hceq]

theorem partitionCompressedTable_bounds {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {A : Buyer → Title → ℝ}
    {C : Finset ι} {H : ι → Finset Buyer}
    (hdisj : (C : Set ι).PairwiseDisjoint H)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A)
    (M₀ : Buyer ≃ Title) {c : ι} (hc : c ∈ C) {i : Buyer} (hi : i ∈ H c)
    {l : Title} (hedge : (i, l) ∈ G.edges) :
    A i l ≤ partitionCompressedTable C H fit M₀ i l ∧
      partitionCompressedTable C H fit M₀ i l ≤ A i l + (fit c).b := by
  rw [partitionCompressedTable_eq_of_mem hdisj fit M₀ hc hi l]
  exact (fit c).le_compressedTable_and_le_add_b M₀ hedge

theorem partitionCompressedTable_rowMax {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {A : Buyer → Title → ℝ}
    (C : Finset ι) (H : ι → Finset Buyer)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A)
    (M₀ : Buyer ≃ Title) (i : Buyer) :
    G.openRowMax (partitionCompressedTable C H fit M₀) i = G.openRowMax A i := by
  by_cases hex : ∃ c ∈ C, i ∈ H c
  · have hfun : partitionCompressedTable C H fit M₀ i =
        (fit hex.choose).compressedTable M₀ i := by
      ext l
      simp [partitionCompressedTable, hex]
    unfold BipOpenGraph.openRowMax
    simp only [hfun]
    exact (fit hex.choose).rowMax_compressedTable M₀ i
  · have hfun : partitionCompressedTable C H fit M₀ i = A i := by
      ext l
      simp [partitionCompressedTable, hex]
    unfold BipOpenGraph.openRowMax
    simp [hfun]

@[simp]
theorem partitionCompressedTable_matching {ι : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {d : ℕ} {A : Buyer → Title → ℝ}
    (C : Finset ι) (H : ι → Finset Buyer)
    (fit : (c : ι) → OptimalPrivateFit G (H c) d A)
    (M₀ : Buyer ≃ Title) (i : Buyer) :
    partitionCompressedTable C H fit M₀ i (M₀ i) = A i (M₀ i) := by
  unfold partitionCompressedTable
  split_ifs with hex
  · exact (fit hex.choose).compressedTable_matching M₀ i
  · rfl

/-! ### Supporting Subsidy Forcing-Loss Helpers & Payment Guarantee (`b_H > 0`) -/

lemma BipOpenGraph.supportSlack_nonneg_of_isSupportingSubsidy
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} {q : Title → ℝ}
    (hsupp : G.IsSupportingSubsidy A M q) {i : Buyer} {l : Title} (hl : (i, l) ∈ G.edges) :
    0 ≤ supportSlack A M q i l := by
  unfold supportSlack
  linarith [hsupp.2 i l hl]

/-- Any perfect matching `M*` supported by nonnegative subsidies `q` attains `maxMatchingScore`. -/
lemma BipOpenGraph.maxMatchingScore_eq_of_isSupportingSubsidy
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {A : Buyer → Title → ℝ} {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hM_star : M_star ∈ G.perfectMatchings)
    (hsupp : G.IsSupportingSubsidy A M_star q) :
    matchingScore A M_star = G.maxMatchingScore hM A := by
  apply le_antisymm (G.matchingScore_le_maxMatchingScore hM A hM_star)
  unfold BipOpenGraph.maxMatchingScore
  rw [Finset.sup'_le_iff]
  intro M' hM'
  have hsum := sum_supportSlack_matching A M_star M' q
  have hnonneg : 0 ≤ ∑ i : Buyer, supportSlack A M_star q i (M' i) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    exact G.supportSlack_nonneg_of_isSupportingSubsidy hsupp ((G.mem_perfectMatchings.mp hM') i)
  linarith

/-- Supporting slack is a lower bound on forcing loss (line 2307). -/
lemma BipOpenGraph.hasForcingLossAtLeast_supportSlack
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {A : Buyer → Title → ℝ} {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hM_star : M_star ∈ G.perfectMatchings)
    (hsupp : G.IsSupportingSubsidy A M_star q)
    (i : Buyer) (l : Title) :
    G.HasForcingLossAtLeast hM A (supportSlack A M_star q i l) i l := by
  intro M' hM'
  rw [G.mem_matchingsThrough] at hM'
  rcases hM' with ⟨hM'_perf, hM'_eq⟩
  have hmax : matchingScore A M_star = G.maxMatchingScore hM A :=
    G.maxMatchingScore_eq_of_isSupportingSubsidy hM hM_star hsupp
  have hsum := sum_supportSlack_matching A M_star M' q
  have hle : supportSlack A M_star q i (M' i) ≤
      ∑ j : Buyer, supportSlack A M_star q j (M' j) := by
    refine Finset.single_le_sum (f := fun j : Buyer => supportSlack A M_star q j (M' j)) ?_
      (Finset.mem_univ i)
    intro j _
    exact G.supportSlack_nonneg_of_isSupportingSubsidy hsupp
      ((G.mem_perfectMatchings.mp hM'_perf) j)
  rw [hM'_eq] at hle
  linarith

lemma BipOpenGraph.hasForcingLossAtLeast_mono
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) {i : Buyer} {l : Title}
    (hloss : G.HasForcingLossAtLeast hM A h₂ i l) :
    G.HasForcingLossAtLeast hM A h₁ i l := by
  intro M' hM'
  have h := hloss M' hM'
  linarith

/-- Rescaling a score table by positive paying-bank value `B_H > 0` rescales forcing loss to
`h / B_H` (lines 2309–2310). -/
lemma BipOpenGraph.hasForcingLossAtLeast_div_pos
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {h B_H : ℝ} (hB : 0 < B_H) {i : Buyer} {l : Title}
    (hloss : G.HasForcingLossAtLeast hM A h i l) :
    G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B_H) (h / B_H) i l := by
  let A_bank : Buyer → Title → ℝ := fun i' l' => A i' l' / B_H
  have hscore : ∀ M' : Buyer ≃ Title, matchingScore A_bank M' = matchingScore A M' / B_H := by
    intro M'
    unfold matchingScore A_bank
    exact (Finset.sum_div Finset.univ (fun j => A j (M' j)) B_H).symm
  have hmax : G.maxMatchingScore hM A_bank = G.maxMatchingScore hM A / B_H := by
    obtain ⟨M₀, hM₀, heq₀⟩ := G.exists_max_matching hM A
    apply le_antisymm
    · unfold BipOpenGraph.maxMatchingScore
      rw [Finset.sup'_le_iff]
      intro M' hM'
      rw [hscore M']
      exact div_le_div_of_nonneg_right
        (G.matchingScore_le_maxMatchingScore hM A hM') hB.le
    · rw [← heq₀, ← hscore M₀]
      exact G.matchingScore_le_maxMatchingScore hM A_bank hM₀
  intro M' hM'
  rw [hscore M', hmax]
  have hm := hloss M' hM'
  have hdiv := div_le_div_of_nonneg_right hm hB.le
  rwa [sub_div] at hdiv

/-- Heavy private incidences `E_pay ⊆ E` whose supporting slack under `(A_true, M*, q)` is at least
`b_H = 2 g` in entrance units (lines 2289–2290 and 2305). -/
noncomputable def OptimalPrivateFit.payableEdges
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A)
    (A_true : Buyer → Title → ℝ) (M_star : Buyer ≃ Title) (q : Title → ℝ) :
    Finset (Buyer × Title) :=
  letI := Classical.decPred (fun e : Buyer × Title =>
    fit.b ≤ supportSlack A_true M_star q e.1 e.2)
  (G.heavyPrivateEdges H d).filter
    (fun e => fit.b ≤ supportSlack A_true M_star q e.1 e.2)

lemma OptimalPrivateFit.payableEdges_subset
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A)
    (A_true : Buyer → Title → ℝ) (M_star : Buyer ≃ Title) (q : Title → ℝ) :
    fit.payableEdges A_true M_star q ⊆ G.heavyPrivateEdges H d := by
  unfold OptimalPrivateFit.payableEdges
  exact Finset.filter_subset _ _

lemma OptimalPrivateFit.mem_payableEdges
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A)
    {A_true : Buyer → Title → ℝ} {M_star : Buyer ≃ Title} {q : Title → ℝ}
    {e : Buyer × Title} :
    e ∈ fit.payableEdges A_true M_star q ↔
      e ∈ G.heavyPrivateEdges H d ∧ fit.b ≤ supportSlack A_true M_star q e.1 e.2 := by
  unfold OptimalPrivateFit.payableEdges
  simp

/-- **Lemma D.1 payment guarantee (`res:D.1`, lines 2301–2308)**:
If `b_H > 0`, `A_true` differs from `A` on `E` by a row shift `r` and a private-title shift `c`,
and `(M*, q)` is a supporting subsidy on `A_true`, then the heavy private edges of slack `≥ b_H`
have total reciprocal-degree weight strictly greater than `1 / 8`. -/
theorem OptimalPrivateFit.one_div_eight_lt_weight_payableEdges
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (hb : 0 < fit.b)
    {A_true : Buyer → Title → ℝ} {r : Buyer → ℝ} {c : Title → ℝ}
    (hshift : ∀ e ∈ G.heavyPrivateEdges H d, A_true e.1 e.2 = A e.1 e.2 + r e.1 + c e.2)
    {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hsupp : G.IsSupportingSubsidy A_true M_star q) :
    (1 : ℝ) / 8 < ∑ e ∈ fit.payableEdges A_true M_star q, G.edgeWeight e := by
  have hg_pos : 0 < fit.g := by
    unfold OptimalPrivateFit.b at hb
    linarith
  by_contra hnot_raw
  have hnot : ∑ e ∈ fit.payableEdges A_true M_star q, G.edgeWeight e ≤ (1 : ℝ) / 8 :=
    not_lt.mp hnot_raw
  let E := G.heavyPrivateEdges H d
  let S := fit.payableEdges A_true M_star q
  have hS_sub : S ⊆ E := fit.payableEdges_subset A_true M_star q
  let R := E \ S
  let x : Buyer → ℝ := fun i => A_true i (M_star i) + q (M_star i) - r i
  let y : Title → ℝ := fun l => - q l - c l
  have hslack_eq : ∀ e ∈ E,
      supportSlack A_true M_star q e.1 e.2 = x e.1 + y e.2 - A e.1 e.2 := by
    intro e he
    have hsh := hshift e he
    dsimp [x, y, supportSlack]
    linarith
  have hslack_nonneg : ∀ e ∈ E, 0 ≤ supportSlack A_true M_star q e.1 e.2 := by
    intro e he
    have hedge : e ∈ G.edges := (G.mem_heavyPrivateEdges.mp he).1
    exact G.supportSlack_nonneg_of_isSupportingSubsidy hsupp hedge
  let L : ℝ :=
    if hR : R.Nonempty then
      R.sup' hR (fun e => supportSlack A_true M_star q e.1 e.2)
    else
      0
  have hL_lt : L < 2 * fit.g := by
    dsimp [L]
    split_ifs with hR
    · rw [Finset.sup'_lt_iff]
      intro e he
      have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
      have heNotS : e ∉ S := (Finset.mem_sdiff.mp he).2
      rw [fit.mem_payableEdges] at heNotS
      have hlt : supportSlack A_true M_star q e.1 e.2 < fit.b :=
        lt_of_not_ge (fun hge => heNotS ⟨heE, hge⟩)
      simpa [OptimalPrivateFit.b] using hlt
    · linarith
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    split_ifs with hR
    · obtain ⟨e₀, he₀⟩ := hR
      exact le_trans (hslack_nonneg e₀ (Finset.mem_sdiff.mp he₀).1)
        (Finset.le_sup' (f := fun e : Buyer × Title => supportSlack A_true M_star q e.1 e.2) he₀)
    · exact le_rfl
  let u' : Buyer → ℝ := fun i => x i - L / 2
  let p' : Title → ℝ := y
  have herr_le : fitMaxError R A u' p' ≤ L / 2 := by
    rw [fitMaxError_le_iff (by linarith)]
    intro e he
    have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
    have h0 : 0 ≤ supportSlack A_true M_star q e.1 e.2 := hslack_nonneg e heE
    have hleL : supportSlack A_true M_star q e.1 e.2 ≤ L := by
      have hR : R.Nonempty := ⟨e, he⟩
      simp only [L, hR, ↓reduceDIte]
      exact Finset.le_sup'
        (f := fun e' : Buyer × Title => supportSlack A_true M_star q e'.1 e'.2) he
    have hrew : A e.1 e.2 - u' e.1 - p' e.2 =
        L / 2 - supportSlack A_true M_star q e.1 e.2 := by
      have hs := hslack_eq e heE
      dsimp [u', p']
      linarith
    rw [hrew, abs_le]
    constructor <;> linarith
  have herr_lt : fitMaxError R A u' p' < fit.g :=
    lt_of_le_of_lt herr_le (by linarith)
  have hmin : fit.g ≤ fitMaxError R A u' p' :=
    fit.is_min S hS_sub hnot u' p'
  linarith

/-- **Lemma D.1 payable-subset selection and forcing-loss guarantee (`res:D.1`, lines 2307–2310)**:
When `b_H > 0`, there exists a subset `E_sel ⊆ E_pay` of cardinality at most `|H| / 8 + 1` with
reciprocal-degree weight strictly greater than `1 / 8` such that every `e ∈ E_sel` has supporting
slack `≥ b_H`, forcing loss `≥ b_H` in entrance units on `A_true`, and forcing loss `≥ b_H / B_H`
in positive paying-bank units `B_H > 0`. -/
theorem OptimalPrivateFit.exists_payable_subset
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (hb : 0 < fit.b)
    {A_true : Buyer → Title → ℝ} {r : Buyer → ℝ} {c : Title → ℝ}
    (hshift : ∀ e ∈ G.heavyPrivateEdges H d, A_true e.1 e.2 = A e.1 e.2 + r e.1 + c e.2)
    {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hM_star : M_star ∈ G.perfectMatchings)
    (hsupp : G.IsSupportingSubsidy A_true M_star q) :
    ∃ E_sel : Finset (Buyer × Title),
      E_sel ⊆ fit.payableEdges A_true M_star q ∧
      E_sel.card ≤ H.card / 8 + 1 ∧
      (1 : ℝ) / 8 < ∑ e ∈ E_sel, G.edgeWeight e ∧
      (∀ e ∈ E_sel, fit.b ≤ supportSlack A_true M_star q e.1 e.2) ∧
      (∀ e ∈ E_sel, G.HasForcingLossAtLeast ⟨M_star, hM_star⟩ A_true fit.b e.1 e.2) ∧
      (∀ ⦃B_H : ℝ⦄, 0 < B_H → ∀ e ∈ E_sel,
        G.HasForcingLossAtLeast ⟨M_star, hM_star⟩
          (fun i l => A_true i l / B_H) (fit.b / B_H) e.1 e.2) := by
  let E_pay := fit.payableEdges A_true M_star q
  have hpay_wt : (1 : ℝ) / 8 < ∑ e ∈ E_pay, G.edgeWeight e :=
    fit.one_div_eight_lt_weight_payableEdges hb hshift hsupp
  have : DecidablePred (fun T : Finset (Buyer × Title) =>
      (1 : ℝ) / 8 < ∑ e ∈ T, G.edgeWeight e) :=
    Classical.decPred _
  let heavySubs : Finset (Finset (Buyer × Title)) :=
    E_pay.powerset.filter (fun T => (1 : ℝ) / 8 < ∑ e ∈ T, G.edgeWeight e)
  have hheavy_ne : heavySubs.Nonempty :=
    ⟨E_pay, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hpay_wt⟩⟩
  obtain ⟨E_sel, hsel_mem, hsel_min⟩ :=
    Finset.exists_min_image heavySubs Finset.card hheavy_ne
  simp only [heavySubs, Finset.mem_filter, Finset.mem_powerset] at hsel_mem
  rcases hsel_mem with ⟨hsel_sub, hsel_wt⟩
  have hsel_ne : E_sel.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hsel_wt
    norm_num at hsel_wt
  obtain ⟨e₀, he₀⟩ := hsel_ne
  have herase_not : E_sel.erase e₀ ∉ heavySubs := by
    intro hmem
    have hle := hsel_min (E_sel.erase e₀) hmem
    have hlt : (E_sel.erase e₀).card < E_sel.card := Finset.card_erase_lt_of_mem he₀
    omega
  have herase_wt : ∑ e ∈ E_sel.erase e₀, G.edgeWeight e ≤ (1 : ℝ) / 8 := by
    by_contra hgt_raw
    have hgt : (1 : ℝ) / 8 < ∑ e ∈ E_sel.erase e₀, G.edgeWeight e := not_le.mp hgt_raw
    apply herase_not
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e₀ E_sel).trans hsel_sub), hgt⟩
  have herase_subE : E_sel.erase e₀ ⊆ G.heavyPrivateEdges H d :=
    ((Finset.erase_subset e₀ E_sel).trans hsel_sub).trans
      (fit.payableEdges_subset A_true M_star q)
  have herase_card : (E_sel.erase e₀).card ≤ H.card / 8 :=
    G.card_le_div_eight_of_weight_le herase_subE herase_wt
  have hsel_card : E_sel.card ≤ H.card / 8 + 1 := by
    have hadd := Finset.card_erase_add_one he₀
    omega
  have hslack_ge : ∀ e ∈ E_sel, fit.b ≤ supportSlack A_true M_star q e.1 e.2 :=
    fun e he => (fit.mem_payableEdges.mp (hsel_sub he)).2
  have hloss : ∀ e ∈ E_sel, G.HasForcingLossAtLeast ⟨M_star, hM_star⟩ A_true fit.b e.1 e.2 := by
    intro e he
    exact G.hasForcingLossAtLeast_mono (hslack_ge e he)
      (G.hasForcingLossAtLeast_supportSlack ⟨M_star, hM_star⟩ hM_star hsupp e.1 e.2)
  refine ⟨E_sel, hsel_sub, hsel_card, hsel_wt, hslack_ge, hloss, ?_⟩
  intro B_H hBH e he
  exact G.hasForcingLossAtLeast_div_pos hBH (hloss e he)

/-- Convenience variant of `exists_payable_subset` when the row/title shift holds on all of
`H × { l | G.IsPrivateTo H l }`. -/
theorem OptimalPrivateFit.exists_payable_subset_of_class_shift
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A) (hb : 0 < fit.b)
    {A_true : Buyer → Title → ℝ} {r : Buyer → ℝ} {c : Title → ℝ}
    (hshift : ∀ i ∈ H, ∀ l : Title, G.IsPrivateTo H l → A_true i l = A i l + r i + c l)
    {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hM_star : M_star ∈ G.perfectMatchings)
    (hsupp : G.IsSupportingSubsidy A_true M_star q) :
    ∃ E_sel : Finset (Buyer × Title),
      E_sel ⊆ fit.payableEdges A_true M_star q ∧
      E_sel.card ≤ H.card / 8 + 1 ∧
      (1 : ℝ) / 8 < ∑ e ∈ E_sel, G.edgeWeight e ∧
      (∀ e ∈ E_sel, G.HasForcingLossAtLeast ⟨M_star, hM_star⟩ A_true fit.b e.1 e.2) := by
  have hshiftE : ∀ e ∈ G.heavyPrivateEdges H d, A_true e.1 e.2 = A e.1 e.2 + r e.1 + c e.2 := by
    intro e he
    rw [G.mem_heavyPrivateEdges] at he
    exact hshift e.1 he.2.1 e.2 he.2.2.1
  obtain ⟨E_sel, hsub, hcard, hwt, _, hloss, _⟩ :=
    fit.exists_payable_subset hb hshiftE hM_star hsupp
  exact ⟨E_sel, hsub, hcard, hwt, hloss⟩

end LemmaD1

/-! ### Section 3.5: Harmonic Degree-Drop Charging for Private-Price Payments -/

section HarmonicCharging

variable {Buyer Title : Type*}

/-- Single-batch reciprocal-degree charging inequality: losing `b ≤ D` incidences from a title of
degree `D` charges `b / D ≤ ∑_{r ∈ (D - b, D]} 1 / r` (Section 3.5, p. 19, line 930). -/
lemma div_le_harmonic_Ioc {b D : ℕ} (hbD : b ≤ D) :
    (b : ℝ) / (D : ℝ) ≤ ∑ r ∈ Finset.Ioc (D - b) D, (1 : ℝ) / (r : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · simp
  · have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hb_pos hbD)
    have hcard : (Finset.Ioc (D - b) D).card = b := by
      rw [Nat.card_Ioc]
      omega
    calc
      (b : ℝ) / (D : ℝ)
        = ((Finset.Ioc (D - b) D).card : ℝ) * ((1 : ℝ) / (D : ℝ)) := by
            rw [hcard]; ring
      _ = ∑ _r ∈ Finset.Ioc (D - b) D, (1 : ℝ) / (D : ℝ) := by simp
      _ ≤ ∑ r ∈ Finset.Ioc (D - b) D, (1 : ℝ) / (r : ℝ) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            rw [Finset.mem_Ioc] at hr
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hr.1)
            exact one_div_le_one_div_of_le hr_pos (Nat.cast_le.mpr hr.2)

/-- Equivalent `Finset.Icc (D - b + 1) D` form of `div_le_harmonic_Ioc` when `1 ≤ b ≤ D`
(line 930). -/
lemma div_le_harmonic_Icc {b D : ℕ} (_hb : 1 ≤ b) (hbD : b ≤ D) :
    (b : ℝ) / (D : ℝ) ≤ ∑ r ∈ Finset.Icc (D - b + 1) D, (1 : ℝ) / (r : ℝ) := by
  have hset : Finset.Icc (D - b + 1) D = Finset.Ioc (D - b) D := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  exact div_le_harmonic_Ioc hbD

/-- Along any sequence of `m` batches where a title has degree `D t` (`D 0 ≤ K`) and loses `b t ≤ D t`
charged incidences (`D (t + 1) ≤ D t - b t`, allowing additional uncharged deletions as well),
the total charge over all steps with `d ≤ D t` (`1 ≤ d`) is at most
`1 + ∑_{r = d}^K 1 / r` (Section 3.5, p. 19, lines 929–932). -/
theorem sum_degree_drop_le_one_add_harmonic {m d K : ℕ} (hd : 1 ≤ d)
    (D b : ℕ → ℕ) (hD0 : D 0 ≤ K)
    (hbD : ∀ t < m, b t ≤ D t)
    (hstep : ∀ t < m, D (t + 1) ≤ D t - b t) :
    ∑ t ∈ (Finset.range m).filter (fun t => d ≤ D t), (b t : ℝ) / (D t : ℝ) ≤
      1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) := by
  -- Auxiliary monotonicity: `t₁ ≤ t₂ ≤ m → D t₂ ≤ D t₁` and `t₁ < t₂ ≤ m → D t₂ ≤ D t₁ - b t₁`.
  have hmono : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → t₂ ≤ m → D t₂ ≤ D t₁ := by
    intro t₁ t₂ h12 h2m
    induction h12 with
    | refl => exact le_rfl
    | @step k h1k ih =>
        have hkm : k < m := Nat.lt_of_succ_le h2m
        exact le_trans (hstep k hkm) (le_trans (Nat.sub_le _ _) (ih (le_of_lt hkm)))
  have hdrop : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < t₂ → t₂ ≤ m → D t₂ ≤ D t₁ - b t₁ := by
    intro t₁ t₂ h12 h2m
    have h1m : t₁ < m := lt_of_lt_of_le h12 h2m
    exact le_trans (hmono (Nat.succ_le_of_lt h12) h2m) (hstep t₁ h1m)
  let T : Finset ℕ := (Finset.range m).filter (fun t => d ≤ D t)
  let T_stay : Finset ℕ := T.filter (fun t => d ≤ D t - b t)
  let T_cross : Finset ℕ := T.filter (fun t => ¬ (d ≤ D t - b t))
  have hsplit :
      (∑ t ∈ T, (b t : ℝ) / (D t : ℝ)) =
        (∑ t ∈ T_cross, (b t : ℝ) / (D t : ℝ)) +
          (∑ t ∈ T_stay, (b t : ℝ) / (D t : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not T (fun t => d ≤ D t - b t)
      (fun t => (b t : ℝ) / (D t : ℝ))).symm
  -- At most one step can cross below cutoff `d`, contributing at most `1`.
  have hcross_card : T_cross.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro t₁ t₂ ht₁ ht₂
    simp only [T_cross, T, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hd2 : D t₂ ≤ D t₁ - b t₁ := hdrop hlt (le_of_lt ht₂.1.1)
      omega
    · rfl
    · have hd1 : D t₁ ≤ D t₂ - b t₂ := hdrop hgt (le_of_lt ht₁.1.1)
      omega
  have hcross_sum : ∑ t ∈ T_cross, (b t : ℝ) / (D t : ℝ) ≤ 1 := by
    calc
      ∑ t ∈ T_cross, (b t : ℝ) / (D t : ℝ)
        ≤ ∑ _t ∈ T_cross, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            simp only [T_cross, T, Finset.mem_filter, Finset.mem_range] at ht
            have hDt_pos : (0 : ℝ) < (D t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hd ht.1.2))
            rw [div_le_one hDt_pos]
            exact Nat.cast_le.mpr (hbD t ht.1.1)
      _ = (T_cross.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcross_card
  -- Non-crossing steps consume pairwise disjoint intervals `(D t - b t, D t] ⊆ [d, K]`.
  let intervalOf : ℕ → Finset ℕ := fun t => Finset.Ioc (D t - b t) (D t)
  have hstay_disj : (T_stay : Set ℕ).PairwiseDisjoint intervalOf := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.mem_coe, T_stay, T, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    change Disjoint (intervalOf t₁) (intervalOf t₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [intervalOf, Finset.mem_Ioc] at hr₁ hr₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hd2 : D t₂ ≤ D t₁ - b t₁ := hdrop hlt (le_of_lt ht₂.1.1)
      omega
    · exact hne rfl
    · have hd1 : D t₁ ≤ D t₂ - b t₂ := hdrop hgt (le_of_lt ht₁.1.1)
      omega
  have hstay_sub : T_stay.biUnion intervalOf ⊆ Finset.Icc d K := by
    intro r hr
    simp only [Finset.mem_biUnion, T_stay, T, Finset.mem_filter, Finset.mem_range,
      intervalOf, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢
    rcases hr with ⟨t, ⟨⟨htm, _⟩, hstay⟩, hlow, hhigh⟩
    have hDt_le_D0 : D t ≤ D 0 := hmono (Nat.zero_le t) (le_of_lt htm)
    omega
  have hstay_sum :
      ∑ t ∈ T_stay, (b t : ℝ) / (D t : ℝ) ≤ ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) := by
    calc
      ∑ t ∈ T_stay, (b t : ℝ) / (D t : ℝ)
        ≤ ∑ t ∈ T_stay, ∑ r ∈ intervalOf t, (1 : ℝ) / (r : ℝ) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            simp only [T_stay, T, Finset.mem_filter, Finset.mem_range] at ht
            exact div_le_harmonic_Ioc (hbD t ht.1.1)
      _ = ∑ r ∈ T_stay.biUnion intervalOf, (1 : ℝ) / (r : ℝ) :=
            (Finset.sum_biUnion hstay_disj).symm
      _ ≤ ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hstay_sub (fun _ _ _ => by positivity)
  rw [hsplit]
  linarith

/-- Specialization of `sum_degree_drop_le_one_add_harmonic` when `D (t + 1) = D t - b t` holds
with equality at every batch. -/
theorem sum_degree_drop_eq_le_one_add_harmonic {m d K : ℕ} (hd : 1 ≤ d)
    (D b : ℕ → ℕ) (hD0 : D 0 ≤ K)
    (hbD : ∀ t < m, b t ≤ D t)
    (hstep : ∀ t < m, D (t + 1) = D t - b t) :
    ∑ t ∈ (Finset.range m).filter (fun t => d ≤ D t), (b t : ℝ) / (D t : ℝ) ≤
      1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) :=
  sum_degree_drop_le_one_add_harmonic hd D b hD0 hbD (fun t ht => (hstep t ht).le)

/-- Logarithmic upper bound on the truncated harmonic sum:
for `1 ≤ d ≤ K`, `∑_{r = d}^K 1 / r ≤ 1 + log (K / d)` (Section 3.5, p. 19, line 932). -/
theorem harmonic_Icc_le_one_add_log {d K : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K) :
    ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log ((K : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  induction K, hdK using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, div_self (ne_of_gt hd_pos), Real.log_one,
        add_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      exact div_le_one_of_le₀ hd1 hd_pos.le
  | succ k hdk ih =>
      have hk1 : 1 ≤ k := le_trans hd hdk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      -- Elementary `1 + x ≤ exp x` bound at `x = - 1 / (k + 1)`.
      have hstep_log :
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hexp := Real.add_one_le_exp (- ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
        have hratio_eq : - ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 =
            (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [ne_of_gt hk1_pos]
          ring
        rw [hratio_eq] at hexp
        have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
        rw [Real.log_exp, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
        linarith
      have hIcc : Finset.Icc d (k + 1) = insert (k + 1) (Finset.Icc d k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc d k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hlog_k : Real.log ((k : ℝ) / (d : ℝ)) = Real.log (k : ℝ) - Real.log (d : ℝ) :=
        Real.log_div (ne_of_gt hk_pos) (ne_of_gt hd_pos)
      have hlog_k1 : Real.log (((k + 1 : ℕ) : ℝ) / (d : ℝ)) =
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (d : ℝ) :=
        Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hd_pos)
      linarith

/-- Combined degree-drop and logarithmic harmonic bound: when `1 ≤ d ≤ K` and `D 0 ≤ K`,
the total reciprocal-degree charge at a title is at most `2 + log (K / d)`. -/
theorem sum_degree_drop_le_two_add_log {m d K : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K)
    (D b : ℕ → ℕ) (hD0 : D 0 ≤ K)
    (hbD : ∀ t < m, b t ≤ D t)
    (hstep : ∀ t < m, D (t + 1) ≤ D t - b t) :
    ∑ t ∈ (Finset.range m).filter (fun t => d ≤ D t), (b t : ℝ) / (D t : ℝ) ≤
      2 + Real.log ((K : ℝ) / (d : ℝ)) := by
  have h1 := sum_degree_drop_le_one_add_harmonic hd D b hD0 hbD hstep
  have h2 := harmonic_Icc_le_one_add_log hd hdK
  linarith

/-- Graph-sequence charging bound for a single title `l` along `G 0 ⊇ G 1 ⊇ ... ⊇ G m`:
if batch `B t ⊆ (G t).edges \ (G (t + 1)).edges` deletes edges at step `t`, the reciprocal-degree
charges of `B t` at title `l` across steps with `d ≤ (G t).titleDeg l` sum to at most
`1 + ∑_{r = d}^K 1 / r` whenever `(G 0).titleDeg l ≤ K` and `1 ≤ d` (Section 3.5, lines 927–932). -/
theorem BipOpenGraph.sum_title_batch_charge_le
    [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {m d K : ℕ} (hd : 1 ≤ d)
    (G : ℕ → BipOpenGraph Buyer Title)
    (hsub : ∀ t < m, (G (t + 1)).edges ⊆ (G t).edges)
    (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t < m, B t ⊆ (G t).edges \ (G (t + 1)).edges)
    (l : Title) (hK : (G 0).titleDeg l ≤ K) :
    let b : ℕ → ℕ := fun t => ((B t).filter (fun e => e.2 = l)).card
    ∑ t ∈ (Finset.range m).filter (fun t => d ≤ (G t).titleDeg l),
        (b t : ℝ) / ((G t).titleDeg l : ℝ) ≤
      1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ) := by
  intro b
  let D : ℕ → ℕ := fun t => (G t).titleDeg l
  have h_inj : ∀ t < m,
      ((B t).filter (fun e => e.2 = l)).image Prod.fst ⊆
        (G t).readers l \ (G (t + 1)).readers l := by
    intro t ht i hi
    rcases Finset.mem_image.mp hi with ⟨⟨i', l'⟩, hmem, rfl⟩
    simp only [Finset.mem_filter] at hmem
    rcases hmem with ⟨hmemB, rfl⟩
    have hdiff := hB t ht hmemB
    rw [Finset.mem_sdiff] at hdiff ⊢
    exact ⟨(G t).mem_readers.mpr hdiff.1, fun h2 => hdiff.2 ((G (t + 1)).mem_readers.mp h2)⟩
  have h_card_img : ∀ t : ℕ,
      (((B t).filter (fun e => e.2 = l)).image Prod.fst).card = b t := by
    intro t
    refine Finset.card_image_of_injOn ?_
    intro ⟨i₁, l₁⟩ h₁ ⟨i₂, l₂⟩ h₂ hfst
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    dsimp at hfst
    rw [hfst, h₁.2, h₂.2]
  have hb_diff : ∀ t < m, b t ≤ D t - D (t + 1) := by
    intro t ht
    have hreaders_sub : (G (t + 1)).readers l ⊆ (G t).readers l := by
      intro i hi
      exact (G t).mem_readers.mpr (hsub t ht ((G (t + 1)).mem_readers.mp hi))
    calc
      b t = (((B t).filter (fun e => e.2 = l)).image Prod.fst).card := (h_card_img t).symm
      _ ≤ ((G t).readers l \ (G (t + 1)).readers l).card := Finset.card_le_card (h_inj t ht)
      _ = D t - D (t + 1) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hreaders_sub]
          rfl
  have hbD : ∀ t < m, b t ≤ D t := fun t ht => le_trans (hb_diff t ht) (Nat.sub_le _ _)
  have hstep : ∀ t < m, D (t + 1) ≤ D t - b t := by
    intro t ht
    have hreaders_sub : (G (t + 1)).readers l ⊆ (G t).readers l := by
      intro i hi
      exact (G t).mem_readers.mpr (hsub t ht ((G (t + 1)).mem_readers.mp hi))
    have hD_le : D (t + 1) ≤ D t := Finset.card_le_card hreaders_sub
    have hbd := hb_diff t ht
    omega
  exact sum_degree_drop_le_one_add_harmonic hd D b hK hbD hstep

/-- Global private-price batch count bound across all titles (Section 3.5, lines 927–933):
if along `G 0 ⊇ G 1 ⊇ ... ⊇ G m`, each step `t < m` deletes a batch `B t ⊆ (G t).edges \ (G (t + 1)).edges`
supported on titles of degree `≥ d` (`1 ≤ d`) with reciprocal-degree weight `> 1 / 8` (as given by
Lemma D.1), then `(m : ℝ) / 8 ≤ |Title| * (1 + ∑_{r = d}^K 1 / r)`. -/
theorem BipOpenGraph.private_payment_batches_bound
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {m d K : ℕ} (hd : 1 ≤ d)
    (G : ℕ → BipOpenGraph Buyer Title)
    (hsub : ∀ t < m, (G (t + 1)).edges ⊆ (G t).edges)
    (hK : ∀ l : Title, (G 0).titleDeg l ≤ K)
    (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t < m, B t ⊆ (G t).edges \ (G (t + 1)).edges)
    (hheavy : ∀ t < m, ∀ e ∈ B t, d ≤ (G t).titleDeg e.2)
    (hwt : ∀ t < m, (1 : ℝ) / 8 ≤ ∑ e ∈ B t, (G t).edgeWeight e) :
    (m : ℝ) / 8 ≤
      (Fintype.card Title : ℝ) * (1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ)) := by
  let b : ℕ → Title → ℕ := fun t l => ((B t).filter (fun e => e.2 = l)).card
  have hstep_decomp : ∀ t < m,
      (∑ e ∈ B t, (G t).edgeWeight e) ≤
        ∑ l : Title,
          if d ≤ (G t).titleDeg l then (b t l : ℝ) / ((G t).titleDeg l : ℝ) else 0 := by
    intro t ht
    have hfib : (∑ e ∈ B t, (G t).edgeWeight e) =
        ∑ l : Title, ∑ e ∈ (B t).filter (fun e => e.2 = l), (G t).edgeWeight e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    refine Finset.sum_le_sum (fun l _ => ?_)
    by_cases hdl : d ≤ (G t).titleDeg l
    · simp only [hdl, ↓reduceIte]
      have hconst : ∑ e ∈ (B t).filter (fun e => e.2 = l), (G t).edgeWeight e =
          (b t l : ℝ) * (1 / ((G t).titleDeg l : ℝ)) := by
        calc
          ∑ e ∈ (B t).filter (fun e => e.2 = l), (G t).edgeWeight e
            = ∑ _e ∈ (B t).filter (fun e => e.2 = l), (1 / ((G t).titleDeg l : ℝ)) := by
                refine Finset.sum_congr rfl (fun e he => ?_)
                have hel : e.2 = l := (Finset.mem_filter.mp he).2
                simp [BipOpenGraph.edgeWeight, hel]
          _ = (b t l : ℝ) * (1 / ((G t).titleDeg l : ℝ)) := by simp [b]
      rw [hconst, mul_one_div]
    · simp only [hdl, ↓reduceIte]
      have hemp : (B t).filter (fun e => e.2 = l) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hel
        exact hdl (hel ▸ hheavy t ht e he)
      simp [hemp]
  calc
    (m : ℝ) / 8
      = ∑ _t ∈ Finset.range m, ((1 : ℝ) / 8) := by simp; ring
    _ ≤ ∑ t ∈ Finset.range m, ∑ e ∈ B t, (G t).edgeWeight e :=
          Finset.sum_le_sum (fun t ht => hwt t (Finset.mem_range.mp ht))
    _ ≤ ∑ t ∈ Finset.range m, ∑ l : Title,
          (if d ≤ (G t).titleDeg l then (b t l : ℝ) / ((G t).titleDeg l : ℝ) else 0) :=
          Finset.sum_le_sum (fun t ht => hstep_decomp t (Finset.mem_range.mp ht))
    _ = ∑ l : Title, ∑ t ∈ (Finset.range m).filter (fun t => d ≤ (G t).titleDeg l),
          (b t l : ℝ) / ((G t).titleDeg l : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.sum_filter]
    _ ≤ ∑ _l : Title, (1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ)) :=
          Finset.sum_le_sum (fun l _ =>
            BipOpenGraph.sum_title_batch_charge_le hd G hsub B hB l (hK l))
    _ = (Fintype.card Title : ℝ) * (1 + ∑ r ∈ Finset.Icc d K, (1 : ℝ) / (r : ℝ)) := by
          simp
          ring

end HarmonicCharging

/-! ### Sections D.1 & D.2: Working-Slot 5-Interval Deficit Representation & Error Test -/

section WorkingSlotAndErrorTest

open BipOpenGraph

/-- Integer quotient `⌊x / w⌋` of `x` with respect to working-slot width `w = μ(W) > 0`
(Section D.1, p. 44, line 2321). -/
noncomputable def slotQuot (w x : ℝ) : ℤ :=
  ⌊x / w⌋

/-- Remainder `x - ⌊x / w⌋ * w ∈ [0, w)` of `x` modulo `w > 0` (Section D.1, p. 44, line 2321). -/
noncomputable def slotRem (w x : ℝ) : ℝ :=
  x - (slotQuot w x : ℝ) * w

lemma slotQuot_mul_add_slotRem (w x : ℝ) :
    (slotQuot w x : ℝ) * w + slotRem w x = x := by
  unfold slotRem
  ring

lemma slotRem_nonneg {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 ≤ slotRem w x := by
  unfold slotRem slotQuot
  have hle : (⌊x / w⌋ : ℝ) ≤ x / w := Int.floor_le (x / w)
  have hmul : (⌊x / w⌋ : ℝ) * w ≤ (x / w) * w := mul_le_mul_of_nonneg_right hle hw.le
  rw [div_mul_cancel₀ x (ne_of_gt hw)] at hmul
  linarith

lemma slotRem_lt {w : ℝ} (hw : 0 < w) (x : ℝ) :
    slotRem w x < w := by
  unfold slotRem slotQuot
  have hlt : x / w < (⌊x / w⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / w)
  have hmul : (x / w) * w < ((⌊x / w⌋ : ℝ) + 1) * w := mul_lt_mul_of_pos_right hlt hw
  rw [div_mul_cancel₀ x (ne_of_gt hw)] at hmul
  linarith

lemma slotRem_mem_Ico {w : ℝ} (hw : 0 < w) (x : ℝ) :
    slotRem w x ∈ Set.Ico 0 w :=
  ⟨slotRem_nonneg hw x, slotRem_lt hw x⟩

/-- When `0 < w` and `0 < a_i - p_l < 4 * w`, the integer quotient difference
`m_i - n_l = ⌊a_i / w⌋ - ⌊p_l / w⌋` satisfies `0 ≤ m_i - n_l ≤ 4`
(Section D.1, p. 44, lines 2323–2324). -/
theorem slotQuot_sub_bounds {w a_i p_l : ℝ} (hw : 0 < w)
    (hpos : 0 < a_i - p_l) (hlt : a_i - p_l < 4 * w) :
    0 ≤ slotQuot w a_i - slotQuot w p_l ∧ slotQuot w a_i - slotQuot w p_l ≤ 4 := by
  constructor
  · have hpl_lt : p_l ≤ a_i := by linarith
    have hdiv : p_l / w ≤ a_i / w := div_le_div_of_nonneg_right hpl_lt hw.le
    have hfl : slotQuot w p_l ≤ slotQuot w a_i := Int.floor_mono hdiv
    omega
  · have hr : 0 ≤ slotRem w a_i := slotRem_nonneg hw a_i
    have hs : slotRem w p_l < w := slotRem_lt hw p_l
    have hdecomp : a_i - p_l =
        ((slotQuot w a_i - slotQuot w p_l : ℤ) : ℝ) * w + (slotRem w a_i - slotRem w p_l) := by
      have ha := slotQuot_mul_add_slotRem w a_i
      have hp := slotQuot_mul_add_slotRem w p_l
      push_cast
      linarith
    have h5w : ((slotQuot w a_i - slotQuot w p_l : ℤ) : ℝ) * w < 5 * w := by linarith
    have h5r : ((slotQuot w a_i - slotQuot w p_l : ℤ) : ℝ) < ((5 : ℤ) : ℝ) := by
      have h1 := (mul_lt_mul_iff_left₀ hw).mp h5w
      norm_num at h1 ⊢
      exact h1
    have h5z : slotQuot w a_i - slotQuot w p_l < 5 := Int.cast_lt.mp h5r
    omega

/-- When `m_i - n_l = 4` (with `a_i - p_l < 4 * w`), the remainders satisfy `r_i < s_l`
(so `P_{r_i} ⊆ P_{s_l}`). -/
lemma slotRem_lt_of_slotQuot_sub_eq_four {w a_i p_l : ℝ}
    (hlt : a_i - p_l < 4 * w) (heq : slotQuot w a_i - slotQuot w p_l = 4) :
    slotRem w a_i < slotRem w p_l := by
  have ha := slotQuot_mul_add_slotRem w a_i
  have hp := slotQuot_mul_add_slotRem w p_l
  have hcast : (slotQuot w a_i : ℝ) - (slotQuot w p_l : ℝ) = 4 := by
    exact_mod_cast heq
  have hdiff : a_i - p_l = 4 * w + (slotRem w a_i - slotRem w p_l) := by
    calc
      a_i - p_l = ((slotQuot w a_i : ℝ) - (slotQuot w p_l : ℝ)) * w +
          (slotRem w a_i - slotRem w p_l) := by linarith
      _ = 4 * w + (slotRem w a_i - slotRem w p_l) := by rw [hcast]
  linarith

/-- When `m_i - n_l = 0` (with `0 < a_i - p_l`), the remainders satisfy `s_l < r_i`
(so `P_{s_l} ⊆ P_{r_i}`). -/
lemma slotRem_gt_of_slotQuot_sub_eq_zero {w a_i p_l : ℝ}
    (hpos : 0 < a_i - p_l) (heq : slotQuot w a_i - slotQuot w p_l = 0) :
    slotRem w p_l < slotRem w a_i := by
  have ha := slotQuot_mul_add_slotRem w a_i
  have hp := slotQuot_mul_add_slotRem w p_l
  have hcast : (slotQuot w a_i : ℝ) - (slotQuot w p_l : ℝ) = 0 := by
    exact_mod_cast heq
  have hdiff : a_i - p_l = slotRem w a_i - slotRem w p_l := by
    calc
      a_i - p_l = ((slotQuot w a_i : ℝ) - (slotQuot w p_l : ℝ)) * w +
          (slotRem w a_i - slotRem w p_l) := by linarith
      _ = slotRem w a_i - slotRem w p_l := by rw [hcast]; ring
  linarith

/-- Modeled 5-interval deficit formula `(m_i - n_l) * v(W) + v(P_{r_i}) - v(P_{s_l})`
(Section D.1, p. 44, equation (2327)). -/
def modeledDeficitVal (m_i n_l : ℤ) (v_W v_Pr v_Ps : ℝ) : ℝ :=
  ((m_i - n_l : ℤ) : ℝ) * v_W + v_Pr - v_Ps

/-- Taking `v = μ` (`v_W = w`, `v_Pr = r_i`, `v_Ps = s_l`) recovers `a_i - p_l` **exactly**
(Section D.1, p. 44, lines 2323–2328). -/
theorem modeledDeficitVal_exact (w a_i p_l : ℝ) :
    modeledDeficitVal (slotQuot w a_i) (slotQuot w p_l)
      w (slotRem w a_i) (slotRem w p_l) = a_i - p_l := by
  unfold modeledDeficitVal slotRem
  push_cast
  ring

/-- Error bound for the 5-interval deficit formula (Section D.1, p. 44, lines 2331–2335):
if `0 ≤ m_i - n_l ≤ 4` and the normalized readings on `W`, `P_{r_i}`, and `P_{s_l}` agree to
tolerance `δ / 6`, then the modeled deficit differs from the incoming deficit by at most `δ`. -/
theorem modeledDeficitVal_error_le {m_i n_l : ℤ}
    (h0 : 0 ≤ m_i - n_l) (h4 : m_i - n_l ≤ 4)
    {v_W μ_W v_Pr μ_Pr v_Ps μ_Ps δ : ℝ}
    (hW : |v_W - μ_W| ≤ δ / 6)
    (hPr : |v_Pr - μ_Pr| ≤ δ / 6)
    (hPs : |v_Ps - μ_Ps| ≤ δ / 6) :
    |modeledDeficitVal m_i n_l v_W v_Pr v_Ps -
      modeledDeficitVal m_i n_l μ_W μ_Pr μ_Ps| ≤ δ := by
  have hδ : 0 ≤ δ := by
    have h0' : 0 ≤ |v_W - μ_W| := abs_nonneg _
    linarith
  have hk0 : (0 : ℝ) ≤ ((m_i - n_l : ℤ) : ℝ) := by exact_mod_cast h0
  have hk4 : ((m_i - n_l : ℤ) : ℝ) ≤ 4 := by exact_mod_cast h4
  have hrew : modeledDeficitVal m_i n_l v_W v_Pr v_Ps -
      modeledDeficitVal m_i n_l μ_W μ_Pr μ_Ps =
      ((m_i - n_l : ℤ) : ℝ) * (v_W - μ_W) + (v_Pr - μ_Pr) - (v_Ps - μ_Ps) := by
    unfold modeledDeficitVal
    ring
  rw [hrew]
  have htri1 : |((m_i - n_l : ℤ) : ℝ) * (v_W - μ_W) + (v_Pr - μ_Pr) - (v_Ps - μ_Ps)| ≤
      |((m_i - n_l : ℤ) : ℝ) * (v_W - μ_W) + (v_Pr - μ_Pr)| + |v_Ps - μ_Ps| :=
    abs_sub _ _
  have htri2 : |((m_i - n_l : ℤ) : ℝ) * (v_W - μ_W) + (v_Pr - μ_Pr)| ≤
      |((m_i - n_l : ℤ) : ℝ) * (v_W - μ_W)| + |v_Pr - μ_Pr| :=
    abs_add_le _ _
  rw [abs_mul, abs_of_nonneg hk0] at htri2
  have hmul : ((m_i - n_l : ℤ) : ℝ) * |v_W - μ_W| ≤ 4 * (δ / 6) :=
    mul_le_mul hk4 hW (abs_nonneg _) (by norm_num)
  linarith

/-- Direct specialization of `modeledDeficitVal_error_le` when `0 < w` and `0 < a_i - p_l < 4 * w`. -/
theorem modeledDeficitVal_error_le_of_deficit_bounds {w a_i p_l : ℝ}
    (hw : 0 < w) (hpos : 0 < a_i - p_l) (hlt : a_i - p_l < 4 * w)
    {v_W μ_W v_Pr μ_Pr v_Ps μ_Ps δ : ℝ}
    (hW : |v_W - μ_W| ≤ δ / 6)
    (hPr : |v_Pr - μ_Pr| ≤ δ / 6)
    (hPs : |v_Ps - μ_Ps| ≤ δ / 6) :
    |modeledDeficitVal (slotQuot w a_i) (slotQuot w p_l) v_W v_Pr v_Ps -
      modeledDeficitVal (slotQuot w a_i) (slotQuot w p_l) μ_W μ_Pr μ_Ps| ≤ δ := by
  obtain ⟨h0, h4⟩ := slotQuot_sub_bounds hw hpos hlt
  exact modeledDeficitVal_error_le h0 h4 hW hPr hPs

/-- Error bound for individually marked or capped entries `x ∈ [0, 4 w]` represented by
`q ∈ [0, 4]` whole copies of `W` and one residual prefix `P_r` (Section D.1, lines 2319–2320
and 2334–2335). -/
lemma individualSlotVal_error_le {q : ℤ} (hq0 : 0 ≤ q) (hq4 : q ≤ 4)
    {v_W μ_W v_Pr μ_Pr δ : ℝ}
    (hW : |v_W - μ_W| ≤ δ / 6) (hPr : |v_Pr - μ_Pr| ≤ δ / 6) :
    |((q : ℝ) * v_W + v_Pr) - ((q : ℝ) * μ_W + μ_Pr)| ≤ δ := by
  simpa [modeledDeficitVal] using
    modeledDeficitVal_error_le (m_i := q) (n_l := 0) (by simpa using hq0) (by simpa using hq4)
      hW hPr (v_Ps := 0) (μ_Ps := 0) (by
        have hδ : 0 ≤ δ := by
          have := abs_nonneg (v_W - μ_W)
          linarith
        simp; linarith)

/-- Explicit multiset (as a `List`) of **at most 5 subintervals** of the working slot `W`
representing the periodic interval from copy `n_l` mark `P_s` to copy `m_i` mark `P_r`
(Section D.1, p. 44, lines 2322–2328):
* when `m_i ≤ n_l` (`m_i = n_l`, where `s_l < r_i` so `P_s ⊆ P_r`), the single interval `[P_r \ P_s]`;
* when `n_l < m_i`, the suffix `W \ P_s`, `m_i - n_l - 1` whole copies of `W`, and the prefix `P_r`. -/
def workingSlotPieces (W P_r P_s : Set ℝ) (m_i n_l : ℤ) : List (Set ℝ) :=
  if m_i ≤ n_l then
    [P_r \ P_s]
  else
    [W \ P_s] ++ List.replicate (Int.toNat (m_i - n_l - 1)) W ++ [P_r]

/-- Whenever `m_i - n_l ≤ 4` (in particular whenever `0 < w` and `0 < a_i - p_l < 4 * w`),
`workingSlotPieces W P_r P_s m_i n_l` consists of **at most 5** pieces of `W`. -/
theorem workingSlotPieces_length_le_five (W P_r P_s : Set ℝ) {m_i n_l : ℤ}
    (h4 : m_i - n_l ≤ 4) :
    (workingSlotPieces W P_r P_s m_i n_l).length ≤ 5 := by
  unfold workingSlotPieces
  split_ifs with hle
  · simp
  · simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega

theorem workingSlotPieces_subset {W P_r P_s : Set ℝ} (hPr : P_r ⊆ W) (m_i n_l : ℤ) :
    ∀ S ∈ workingSlotPieces W P_r P_s m_i n_l, S ⊆ W := by
  unfold workingSlotPieces
  split_ifs with hle
  · intro S hS
    simp only [List.mem_singleton] at hS
    subst hS
    exact Set.sdiff_subset.trans hPr
  · intro S hS
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hS
    rcases hS with ((rfl | ⟨_, rfl⟩) | rfl)
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
    · exact hPr

/-- General additive-valuation evaluation of the `≤ 5` pieces in `workingSlotPieces`:
for any set function `v : Set ℝ → ℝ` that is subtractive on `P_s ⊆ W` (`v (W \ P_s) = v W - v P_s`)
and, when `m_i = n_l`, on `P_s ⊆ P_r` (`v (P_r \ P_s) = v P_r - v P_s`), the sum of `v` across
the pieces counted with multiplicity equals `((m_i - n_l : ℤ) : ℝ) * v W + v P_r - v P_s`. -/
theorem workingSlotPieces_sum_additive (W P_r P_s : Set ℝ) {m_i n_l : ℤ}
    (h0 : 0 ≤ m_i - n_l)
    (v : Set ℝ → ℝ)
    (hvW : v (W \ P_s) = v W - v P_s)
    (hvPr : m_i = n_l → v (P_r \ P_s) = v P_r - v P_s) :
    ((workingSlotPieces W P_r P_s m_i n_l).map v).sum =
      modeledDeficitVal m_i n_l (v W) (v P_r) (v P_s) := by
  unfold workingSlotPieces modeledDeficitVal
  split_ifs with hle
  · have heq : m_i = n_l := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hvPr heq,
      heq, sub_self, Int.cast_zero, zero_mul, zero_add]
  · have hpos : 1 ≤ m_i - n_l := by omega
    have hcast : ((Int.toNat (m_i - n_l - 1) : ℕ) : ℝ) = ((m_i - n_l : ℤ) : ℝ) - 1 := by
      have hnn : 0 ≤ m_i - n_l - 1 := by omega
      have h1 : ((Int.toNat (m_i - n_l - 1) : ℤ) : ℝ) = ((m_i - n_l - 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      simpa using h1
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, hvW, hcast]
    ring

/-- Measure-theoretic 5-interval valuation identity on any measurable working slot `W` with
monotone prefixes `P_{r_i}, P_{s_l} ⊆ W` (`P_{r_i} ⊆ P_{s_l}` when `r_i ≤ s_l` and
`P_{s_l} ⊆ P_{r_i}` when `s_l ≤ r_i`): for **every** finite measure `v` on `ℝ` (even with atoms),
the `≤ 5` pieces of `W` in `workingSlotPieces` have total `v`-value
`((m_i - n_l : ℤ) : ℝ) * v(W) + v(P_{r_i}) - v(P_{s_l})` (Section D.1, lines 2324–2328). -/
theorem workingSlotPieces_sum_measureReal
    {w a_i p_l : ℝ} (hw : 0 < w) (hpos : 0 < a_i - p_l) (hlt : a_i - p_l < 4 * w)
    {W P_r P_s : Set ℝ}
    (hPsW : P_s ⊆ W) (hPs_meas : MeasurableSet P_s)
    (hmono_sr : slotRem w p_l ≤ slotRem w a_i → P_s ⊆ P_r)
    (_hmono_rs : slotRem w a_i ≤ slotRem w p_l → P_r ⊆ P_s)
    (v : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure v] :
    let m_i := slotQuot w a_i
    let n_l := slotQuot w p_l
    (workingSlotPieces W P_r P_s m_i n_l).length ≤ 5 ∧
    ((workingSlotPieces W P_r P_s m_i n_l).map v.real).sum =
      modeledDeficitVal m_i n_l (v.real W) (v.real P_r) (v.real P_s) := by
  obtain ⟨h0, h4⟩ := slotQuot_sub_bounds hw hpos hlt
  refine ⟨workingSlotPieces_length_le_five W P_r P_s h4, ?_⟩
  have hdiff_measure : ∀ {T : Set ℝ}, P_s ⊆ T → v.real (T \ P_s) = v.real T - v.real P_s := by
    intro T hsub
    have hunion : (T \ P_s) ∪ P_s = T := Set.sdiff_union_of_subset hsub
    have hval := MeasureTheory.measureReal_union (μ := v) (s₁ := T \ P_s) (s₂ := P_s)
      Set.disjoint_sdiff_left hPs_meas
    rw [hunion] at hval
    linarith
  refine workingSlotPieces_sum_additive W P_r P_s h0 v.real (hdiff_measure hPsW) (fun heq => ?_)
  have hlt_rem : slotRem w p_l < slotRem w a_i :=
    slotRem_gt_of_slotQuot_sub_eq_zero hpos (by omega)
  exact hdiff_measure (hmono_sr hlt_rem.le)

/-- Concrete physical working-slot theorem on `Cake = [0, 1]`:
if `W = [a_W, b_W] ⊆ Cake` (`0 ≤ a_W ≤ b_W ≤ 1`) and `x_r, x_s ∈ [a_W, b_W]` mark the prefixes
`P_r = [a_W, x_r]` and `P_s = [a_W, x_s]` in monotone order (`s_l ≤ r_i → x_s ≤ x_r` and
`r_i ≤ s_l → x_r ≤ x_s`), then `workingSlotPieces W P_r P_s m_i n_l` consists of **at most 5
`IsCakeInterval` subintervals of `W`**, and for every `CakeValuation` `v` their total `v`-value
equals `((m_i - n_l : ℤ) : ℝ) * v(W) + v(P_r) - v(P_s)` (recovering `a_i - p_l` when `v = μ`). -/
theorem workingSlotPieces_cakeValuation
    {w a_i p_l : ℝ} (hw : 0 < w) (hpos : 0 < a_i - p_l) (hlt : a_i - p_l < 4 * w)
    {a_W b_W x_r x_s : ℝ}
    (ha0 : 0 ≤ a_W) (hxr : a_W ≤ x_r ∧ x_r ≤ b_W) (hxs : a_W ≤ x_s ∧ x_s ≤ b_W)
    (hb1 : b_W ≤ 1)
    (hord_sr : slotRem w p_l ≤ slotRem w a_i → x_s ≤ x_r)
    (hord_rs : slotRem w a_i ≤ slotRem w p_l → x_r ≤ x_s) :
    let W := Set.Icc a_W b_W
    let P_r := Set.Icc a_W x_r
    let P_s := Set.Icc a_W x_s
    let m_i := slotQuot w a_i
    let n_l := slotQuot w p_l
    let L := workingSlotPieces W P_r P_s m_i n_l
    L.length ≤ 5 ∧
    (∀ I ∈ L, I ⊆ W ∧ IsCakeInterval I) ∧
    (∀ v : CakeValuation,
      (L.map v.val).sum = modeledDeficitVal m_i n_l (v.val W) (v.val P_r) (v.val P_s)) := by
  intro W P_r P_s m_i n_l L
  obtain ⟨h0, h4⟩ := slotQuot_sub_bounds hw hpos hlt
  have hW_cake : W ⊆ Cake := fun y hy => ⟨le_trans ha0 hy.1, le_trans hy.2 hb1⟩
  have hPrW : P_r ⊆ W := Set.Icc_subset_Icc_right hxr.2
  have hPsW : P_s ⊆ W := Set.Icc_subset_Icc_right hxs.2
  have hdiff_Ioc : ∀ {y : ℝ}, a_W ≤ x_s → Set.Icc a_W y \ Set.Icc a_W x_s = Set.Ioc x_s y := by
    intro y haxs
    ext z
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨haz, hzy⟩, hnot⟩
      exact ⟨lt_of_not_ge (fun hle => hnot ⟨haz, hle⟩), hzy⟩
    · rintro ⟨hxsz, hzy⟩
      exact ⟨⟨le_trans haxs hxsz.le, hzy⟩, fun h => not_le_of_gt hxsz h.2⟩
  refine ⟨workingSlotPieces_length_le_five W P_r P_s h4, ?_, ?_⟩
  · intro I hI
    have hsubW : I ⊆ W := workingSlotPieces_subset hPrW m_i n_l I hI
    refine ⟨hsubW, hsubW.trans hW_cake, ?_⟩
    unfold L workingSlotPieces at hI
    split_ifs at hI with hle
    · simp only [List.mem_singleton] at hI
      subst hI
      exact ⟨x_s, x_r, Or.inr (Or.inr (Or.inl (hdiff_Ioc hxs.1)))⟩
    · simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
      rcases hI with ((rfl | ⟨_, rfl⟩) | rfl)
      · exact ⟨x_s, b_W, Or.inr (Or.inr (Or.inl (hdiff_Ioc hxs.1)))⟩
      · exact ⟨a_W, b_W, Or.inl rfl⟩
      · exact ⟨a_W, x_r, Or.inl rfl⟩
  · intro v
    exact (workingSlotPieces_sum_measureReal hw hpos hlt hPsW measurableSet_Icc
      (fun h => Set.Icc_subset_Icc_right (hord_sr h))
      (fun h => Set.Icc_subset_Icc_right (hord_rs h)) v.measure).2

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : ℕ) (hi : i < l₁.length) :
    l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h
  rfl

/-- Exact periodic concatenation decomposition on `ℝ`:
for `0 < w` and `0 < a_i - p_l < 4 * w`, using the half-open chart `W₀ = (0, w]` and prefixes
`P_t = (0, t]` (`P_{r_i} ⊆ P_{s_l}` when `r_i ≤ s_l` and `P_{s_l} ⊆ P_{r_i}` when `s_l ≤ r_i`),
the periodic half-open interval `(n_l * w + s_l, m_i * w + r_i] = (p_l, a_i]` is the **pairwise
disjoint union** of the integer-`w`-translates of the `≤ 5` subintervals of `(0, w]` in
`workingSlotPieces (0, w] (0, r_i] (0, s_l] m_i n_l` (Section D.1, lines 2322–2325). -/
theorem periodic_Ioc_decomposition
    {w a_i p_l : ℝ} (hw : 0 < w) (hpos : 0 < a_i - p_l) (hlt : a_i - p_l < 4 * w) :
    let m_i := slotQuot w a_i
    let n_l := slotQuot w p_l
    let r_i := slotRem w a_i
    let s_l := slotRem w p_l
    let pieces := workingSlotPieces (Set.Ioc 0 w) (Set.Ioc 0 r_i) (Set.Ioc 0 s_l) m_i n_l
    let shifted : Fin pieces.length → Set ℝ := fun idx =>
      (fun x => (((n_l + (idx.1 : ℤ) : ℤ) : ℝ) * w) + x) '' (pieces[idx.1]'idx.2)
    pieces.length ≤ 5 ∧
    (∀ I ∈ pieces, I ⊆ Set.Icc 0 w) ∧
    Pairwise (fun i j => Disjoint (shifted i) (shifted j)) ∧
    (⋃ idx : Fin pieces.length, shifted idx) =
      Set.Ioc ((n_l : ℝ) * w + s_l) ((m_i : ℝ) * w + r_i) := by
  intro m_i n_l r_i s_l pieces shifted
  obtain ⟨h0, h4⟩ := slotQuot_sub_bounds hw hpos hlt
  have hr0 : 0 ≤ r_i := slotRem_nonneg hw a_i
  have hrw : r_i < w := slotRem_lt hw a_i
  have hs0 : 0 ≤ s_l := slotRem_nonneg hw p_l
  have hsw : s_l < w := slotRem_lt hw p_l
  have hPrW : Set.Ioc 0 r_i ⊆ Set.Ioc 0 w := Set.Ioc_subset_Ioc_right hrw.le
  have hsub_Ioc : ∀ I ∈ pieces, I ⊆ Set.Ioc 0 w :=
    workingSlotPieces_subset hPrW m_i n_l
  have hpw_disj : Pairwise (fun i j => Disjoint (shifted i) (shifted j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases hyi with ⟨xi, hxi, rfl⟩
    rcases hyj with ⟨xj, hxj, heq⟩
    have hxi_bd : xi ∈ Set.Ioc 0 w := hsub_Ioc (pieces[i.1]'i.2) (List.getElem_mem _) hxi
    have hxj_bd : xj ∈ Set.Ioc 0 w := hsub_Ioc (pieces[j.1]'j.2) (List.getElem_mem _) hxj
    rw [Set.mem_Ioc] at hxi_bd hxj_bd
    have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_trichotomy i.1 j.1 with hlt_ij | h_eq | hgt_ij
    · have hz : (n_l + (i.1 : ℤ) : ℤ) + 1 ≤ (n_l + (j.1 : ℤ) : ℤ) := by omega
      have hr : ((n_l + (i.1 : ℤ) : ℤ) : ℝ) + 1 ≤ ((n_l + (j.1 : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hz
      have hmul := mul_le_mul_of_nonneg_right hr hw.le
      linarith
    · exact hne_val h_eq
    · have hz : (n_l + (j.1 : ℤ) : ℤ) + 1 ≤ (n_l + (i.1 : ℤ) : ℤ) := by omega
      have hr : ((n_l + (j.1 : ℤ) : ℤ) : ℝ) + 1 ≤ ((n_l + (i.1 : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hz
      have hmul := mul_le_mul_of_nonneg_right hr hw.le
      linarith
  refine ⟨workingSlotPieces_length_le_five _ _ _ h4,
          fun I hI => (hsub_Ioc I hI).trans Set.Ioc_subset_Icc_self,
          hpw_disj,
          ?_⟩
  have hshift_Ioc : ∀ (c u v : ℝ),
      (fun x => c + x) '' (Set.Ioc u v) = Set.Ioc (c + u) (c + v) := by
    intro c u v
    ext y
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨x, ⟨hux, hxv⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hy1, hy2⟩
      exact ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩
  have hdiff_Ioc : ∀ {u : ℝ}, 0 ≤ s_l → Set.Ioc 0 u \ Set.Ioc 0 s_l = Set.Ioc s_l u := by
    intro u hs_nn
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxu⟩, hnot⟩
      exact ⟨lt_of_not_ge (fun hle => hnot ⟨hx0, hle⟩), hxu⟩
    · rintro ⟨hsx, hxu⟩
      exact ⟨⟨lt_of_le_of_lt hs_nn hsx, hxu⟩, fun h => not_le_of_gt hsx h.2⟩
  by_cases hle : m_i ≤ n_l
  · have heq : m_i = n_l := by omega
    have hpieces : pieces = [Set.Ioc s_l r_i] := by
      simp [pieces, workingSlotPieces, hle, hdiff_Ioc hs0]
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    rw [heq]
    constructor
    · rintro ⟨⟨idx, hidx⟩, hy⟩
      have hlen1 : pieces.length = 1 := by simp [hpieces]
      have h0idx : idx = 0 := by omega
      subst h0idx
      dsimp only [shifted] at hy
      rw [list_getElem_of_eq hpieces 0 hidx] at hy
      simp only [List.getElem_cons_zero, Nat.cast_zero, add_zero, hshift_Ioc, Set.mem_Ioc] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rintro ⟨hy1, hy2⟩
      have h0lt : 0 < pieces.length := by simp [hpieces]
      refine ⟨⟨0, h0lt⟩, ?_⟩
      dsimp only [shifted]
      rw [list_getElem_of_eq hpieces 0 h0lt]
      simp only [List.getElem_cons_zero, Nat.cast_zero, add_zero, hshift_Ioc, Set.mem_Ioc]
      exact ⟨by linarith, by linarith⟩
  · have hgt : n_l < m_i := not_le.mp hle
    let k : ℕ := Int.toNat (m_i - n_l - 1)
    have hk_eq : (k : ℤ) = m_i - n_l - 1 := Int.toNat_of_nonneg (by omega)
    let target : List (Set ℝ) :=
      [Set.Ioc s_l w] ++ List.replicate k (Set.Ioc 0 w) ++ [Set.Ioc 0 r_i]
    have hpieces : pieces = target := by
      simp [pieces, target, workingSlotPieces, hle, hdiff_Ioc hs0, k]
    have hlen : pieces.length = k + 2 := by
      simp [hpieces, target]
    have htarget_zero : ∀ (h : 0 < target.length), target[0]'h = Set.Ioc s_l w := by
      intro _; simp [target]
    have htarget_last : ∀ (h : k + 1 < target.length), target[k + 1]'h = Set.Ioc 0 r_i := by
      intro _; simp [target]
    have htarget_mid : ∀ {idx : ℕ}, 1 ≤ idx → idx ≤ k → ∀ (h : idx < target.length),
        target[idx]'h = Set.Ioc 0 w := by
      intro idx h1 hk h
      rcases idx with _ | idx'
      · omega
      · dsimp [target]
        have hlt_rep : idx' < (List.replicate k (Set.Ioc (0 : ℝ) w)).length := by
          simp; omega
        rw [List.getElem_append_left hlt_rep]
        simp
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨idx, hidx⟩, hy⟩
      dsimp only [shifted] at hy
      rw [list_getElem_of_eq hpieces idx hidx] at hy
      by_cases h0i : idx = 0
      · subst h0i
        rw [htarget_zero, hshift_Ioc, Set.mem_Ioc] at hy
        have hmn : ((n_l : ℝ) + 1) * w ≤ (m_i : ℝ) * w + r_i := by
          have h1 : (n_l : ℝ) + 1 ≤ (m_i : ℝ) := by exact_mod_cast hgt
          have hmul : ((n_l : ℝ) + 1) * w ≤ (m_i : ℝ) * w :=
            mul_le_mul_of_nonneg_right h1 hw.le
          linarith
        simp only [Nat.cast_zero, add_zero] at hy
        exact ⟨hy.1, by linarith [hy.2]⟩
      · by_cases hlast : idx = k + 1
        · subst hlast
          have hcast_m : ((n_l + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (m_i : ℝ) := by
            have hz : n_l + ((k + 1 : ℕ) : ℤ) = m_i := by omega
            exact_mod_cast hz
          rw [htarget_last, hshift_Ioc, hcast_m, Set.mem_Ioc] at hy
          have hlow : (n_l : ℝ) * w + s_l ≤ (m_i : ℝ) * w := by
            have h1 : (n_l : ℝ) + 1 ≤ (m_i : ℝ) := by exact_mod_cast hgt
            have hmul : ((n_l : ℝ) + 1) * w ≤ (m_i : ℝ) * w :=
              mul_le_mul_of_nonneg_right h1 hw.le
            linarith
          exact ⟨by linarith [hy.1], hy.2⟩
        · have hmid : 1 ≤ idx ∧ idx ≤ k := by omega
          rw [htarget_mid hmid.1 hmid.2, hshift_Ioc, Set.mem_Ioc] at hy
          have hlow : (n_l : ℝ) * w + s_l ≤ ((n_l + (idx : ℤ) : ℤ) : ℝ) * w := by
            have h1 : (n_l : ℝ) + 1 ≤ ((n_l + (idx : ℤ) : ℤ) : ℝ) := by
              push_cast
              have : (1 : ℝ) ≤ (idx : ℝ) := Nat.one_le_cast.mpr hmid.1
              linarith
            have hmul := mul_le_mul_of_nonneg_right h1 hw.le
            linarith
          have hhigh : ((n_l + (idx : ℤ) : ℤ) : ℝ) * w + w ≤ (m_i : ℝ) * w + r_i := by
            have h1 : ((n_l + (idx : ℤ) : ℤ) : ℝ) + 1 ≤ (m_i : ℝ) := by
              have hz : n_l + (idx : ℤ) + 1 ≤ m_i := by omega
              exact_mod_cast hz
            have hmul := mul_le_mul_of_nonneg_right h1 hw.le
            linarith
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rintro ⟨hy_low, hy_high⟩
      by_cases hfirst_le : y ≤ ((n_l : ℝ) + 1) * w
      · have h0lt : 0 < pieces.length := by omega
        refine ⟨⟨0, h0lt⟩, ?_⟩
        dsimp only [shifted]
        rw [list_getElem_of_eq hpieces 0 h0lt, htarget_zero, hshift_Ioc, Set.mem_Ioc]
        simp only [Nat.cast_zero, add_zero]
        exact ⟨hy_low, by linarith⟩
      · have hfirst : ((n_l : ℝ) + 1) * w < y := lt_of_not_ge hfirst_le
        by_cases htop : (m_i : ℝ) * w < y
        · have hklt : k + 1 < pieces.length := by omega
          refine ⟨⟨k + 1, hklt⟩, ?_⟩
          dsimp only [shifted]
          have hcast_m : ((n_l + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (m_i : ℝ) := by
            have hz : n_l + ((k + 1 : ℕ) : ℤ) = m_i := by omega
            exact_mod_cast hz
          rw [list_getElem_of_eq hpieces (k + 1) hklt, htarget_last, hshift_Ioc, hcast_m,
            Set.mem_Ioc]
          exact ⟨by linarith, hy_high⟩
        · have htop_le : y ≤ (m_i : ℝ) * w := not_lt.mp htop
          -- `((n_l + 1) * w, m_i * w]` falls in middle copy `j = ⌈y / w⌉ - 1 - n_l ∈ [1, k]`.
          let qy : ℤ := ⌈y / w⌉ - 1
          have hqy_lt : (qy : ℝ) * w < y := by
            have h1 : (⌈y / w⌉ : ℝ) - 1 < y / w := by linarith [Int.ceil_lt_add_one (y / w)]
            have hmul := mul_lt_mul_of_pos_right h1 hw
            rw [div_mul_cancel₀ y (ne_of_gt hw)] at hmul
            simpa [qy] using hmul
          have hy_le_qy : y ≤ ((qy : ℝ) + 1) * w := by
            have h1 : y / w ≤ (⌈y / w⌉ : ℝ) := Int.le_ceil (y / w)
            have hmul := mul_le_mul_of_nonneg_right h1 hw.le
            rw [div_mul_cancel₀ y (ne_of_gt hw)] at hmul
            simpa [qy] using hmul
          have hqy_ge : n_l + 1 ≤ qy := by
            have hltw : ((n_l : ℝ) + 1) * w < ((qy : ℝ) + 1) * w := lt_of_lt_of_le hfirst hy_le_qy
            have hlt1 : (n_l : ℝ) + 1 < (qy : ℝ) + 1 := (mul_lt_mul_iff_left₀ hw).mp hltw
            have hlt_r : (n_l : ℝ) < (qy : ℝ) := by linarith
            have hltz : n_l < qy := Int.cast_lt.mp hlt_r
            omega
          have hqy_le : qy ≤ m_i - 1 := by
            have hltw : (qy : ℝ) * w < (m_i : ℝ) * w := lt_of_lt_of_le hqy_lt htop_le
            have hlt1 : (qy : ℝ) < (m_i : ℝ) := (mul_lt_mul_iff_left₀ hw).mp hltw
            have hltz : qy < m_i := Int.cast_lt.mp hlt1
            omega
          let idx : ℕ := Int.toNat (qy - n_l)
          have hidx_bounds : 1 ≤ idx ∧ idx ≤ k := by omega
          have hidx_cast : n_l + (idx : ℤ) = qy := by omega
          have hidx_lt : idx < pieces.length := by omega
          refine ⟨⟨idx, hidx_lt⟩, ?_⟩
          dsimp only [shifted]
          rw [list_getElem_of_eq hpieces idx hidx_lt,
            htarget_mid hidx_bounds.1 hidx_bounds.2, hshift_Ioc, hidx_cast, Set.mem_Ioc]
          exact ⟨by linarith, by linarith⟩

/-! ### Section D.2: Shortfall Perturbation & Tax-Budget Fit Before Deleting Comparisons -/

/-- Clipped fitted deficit `min {4 w, max {0, a_i - p_l}}` where `a_i = M_i - u_i - g`
(Section D.1, p. 44, lines 2316–2317). -/
def clippedFittedDeficit (w a_i p_l : ℝ) : ℝ :=
  min (4 * w) (max 0 (a_i - p_l))

lemma clippedFittedDeficit_mem_Icc {w : ℝ} (hw : 0 ≤ w) (a_i p_l : ℝ) :
    clippedFittedDeficit w a_i p_l ∈ Set.Icc 0 (4 * w) := by
  unfold clippedFittedDeficit
  refine ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

lemma BipOpenGraph.rowShortfall_le_of_forall
    {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    {i : Buyer} {c : ℝ} (hne : (G.neighbors i).Nonempty)
    (h : ∀ l : Title, (i, l) ∈ G.edges → A i l - A i (M i) ≤ c) :
    G.rowShortfall A M i ≤ c := by
  simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte, Finset.sup'_le_iff]
  intro l hl
  exact h l (G.mem_neighbors.mp hl)

/-- Evaluating compressed and true entrance scores on the same holders, grants, and within-class
quota recuts changes every open score by `[0, b_i]` and perturbs every buyer's shortfall by at most
`b_i` (Section D.2, p. 44, lines 2350–2352). -/
theorem BipOpenGraph.abs_rowShortfall_sub_le_of_compressed
    {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title)
    {A A_hat grant : Buyer → Title → ℝ} {b_i : ℝ} {i : Buyer}
    (hbound : ∀ l : Title, (i, l) ∈ G.edges → A i l ≤ A_hat i l ∧ A_hat i l ≤ A i l + b_i)
    (M : Buyer ≃ Title) (hMi : (i, M i) ∈ G.edges) :
    let S_true : Buyer → Title → ℝ := fun i' l' => A i' l' + grant i' l'
    let S_hat : Buyer → Title → ℝ := fun i' l' => A_hat i' l' + grant i' l'
    |G.rowShortfall S_hat M i - G.rowShortfall S_true M i| ≤ b_i := by
  intro S_true S_hat
  have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hMi⟩
  have hM_bd := hbound (M i) hMi
  rw [abs_le]
  constructor
  · have hle : G.rowShortfall S_true M i ≤ G.rowShortfall S_hat M i + b_i := by
      refine G.rowShortfall_le_of_forall hne (fun l hedge => ?_)
      have hl_bd := hbound l hedge
      have hhat_le : S_hat i l - S_hat i (M i) ≤ G.rowShortfall S_hat M i :=
        G.sub_le_rowShortfall S_hat M hedge
      have hrel : (S_true i l - S_true i (M i)) ≤ (S_hat i l - S_hat i (M i)) + b_i := by
        dsimp [S_true, S_hat]
        linarith
      linarith
    linarith
  · have hle : G.rowShortfall S_hat M i ≤ G.rowShortfall S_true M i + b_i := by
      refine G.rowShortfall_le_of_forall hne (fun l hedge => ?_)
      have hl_bd := hbound l hedge
      have htrue_le : S_true i l - S_true i (M i) ≤ G.rowShortfall S_true M i :=
        G.sub_le_rowShortfall S_true M hedge
      have hrel : (S_hat i l - S_hat i (M i)) ≤ (S_true i l - S_true i (M i)) + b_i := by
        dsimp [S_true, S_hat]
        linarith
      linarith
    linarith

/-- Section D.2 immediate payment branch (`b_H > δ_cap`, lines 2344–2347):
if `b_H > δ_cap ≥ 0` and `θ_force` is any affordable forcing threshold (`θ_force > 0`), then
`min b_H θ_force > 0` and Lemma D.1 supplies `E_sel ⊆ E` of cardinality `≤ |H| / 8 + 1` and
reciprocal-degree weight `> 1 / 8` whose edges all have forcing loss at least `min b_H θ_force`
in entrance units (and `(min b_H θ_force) / B_H` in paying-bank units `B_H > 0`). -/
theorem OptimalPrivateFit.exists_payable_subset_at_capped_threshold
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ} {A : Buyer → Title → ℝ}
    (fit : OptimalPrivateFit G H d A)
    {δ_cap : ℝ} (hδ_nn : 0 ≤ δ_cap) (hgt : δ_cap < fit.b)
    (θ_force : ℝ)
    {A_true : Buyer → Title → ℝ} {r : Buyer → ℝ} {c : Title → ℝ}
    (hshift : ∀ e ∈ G.heavyPrivateEdges H d, A_true e.1 e.2 = A e.1 e.2 + r e.1 + c e.2)
    {M_star : Buyer ≃ Title} {q : Title → ℝ}
    (hM_star : M_star ∈ G.perfectMatchings)
    (hsupp : G.IsSupportingSubsidy A_true M_star q) :
    ∃ E_sel : Finset (Buyer × Title),
      E_sel ⊆ fit.payableEdges A_true M_star q ∧
      E_sel.card ≤ H.card / 8 + 1 ∧
      (1 : ℝ) / 8 < ∑ e ∈ E_sel, G.edgeWeight e ∧
      (∀ e ∈ E_sel,
        G.HasForcingLossAtLeast ⟨M_star, hM_star⟩ A_true (min fit.b θ_force) e.1 e.2) ∧
      (∀ ⦃B_H : ℝ⦄, 0 < B_H → ∀ e ∈ E_sel,
        G.HasForcingLossAtLeast ⟨M_star, hM_star⟩
          (fun i l => A_true i l / B_H) (min fit.b θ_force / B_H) e.1 e.2) := by
  have hb : 0 < fit.b := lt_of_le_of_lt hδ_nn hgt
  obtain ⟨E_sel, hsub, hcard, hwt, _, hloss, _⟩ :=
    fit.exists_payable_subset hb hshift hM_star hsupp
  have hloss_min : ∀ e ∈ E_sel,
      G.HasForcingLossAtLeast ⟨M_star, hM_star⟩ A_true (min fit.b θ_force) e.1 e.2 :=
    fun e he => G.hasForcingLossAtLeast_mono (min_le_left _ _) (hloss e he)
  refine ⟨E_sel, hsub, hcard, hwt, hloss_min, ?_⟩
  intro B_H hBH e he
  exact G.hasForcingLossAtLeast_div_pos hBH (hloss_min e he)

/-- Section D.2 tax-withdrawal budget bound (lines 2340–2342 and 2352–2354):
when `0 ≤ b_i ≤ δ_cap ≤ F / (200 * k * K_tax_max)` and `0 ≤ K_tax ≤ K_tax_max` (`0 < K_tax_max`,
`0 < k`, `0 ≤ F`), each buyer's withdrawal tax `K_tax * b_i` is at most `F / (200 * k)`, and the
sum across all `k` buyers is at most `F / 200 ≤ F / 2`. -/
theorem tax_mul_error_le_div {F k K_tax K_tax_max b_i δ_cap : ℝ}
    (hF : 0 ≤ F) (hk : 0 < k) (hKmax : 0 < K_tax_max)
    (_hK0 : 0 ≤ K_tax) (hKle : K_tax ≤ K_tax_max)
    (hb0 : 0 ≤ b_i) (hble : b_i ≤ δ_cap)
    (hδ : δ_cap ≤ F / (200 * k * K_tax_max)) :
    K_tax * b_i ≤ F / (200 * k) := by
  have h1 : K_tax * b_i ≤ K_tax_max * (F / (200 * k * K_tax_max)) :=
    mul_le_mul hKle (hble.trans hδ) hb0 hKmax.le
  have h2 : K_tax_max * (F / (200 * k * K_tax_max)) = F / (200 * k) := by
    field_simp [ne_of_gt hk, ne_of_gt hKmax]
  have _ := hF
  linarith

theorem sum_tax_mul_error_le {Buyer : Type*} [Fintype Buyer]
    {F K_tax_max δ_cap : ℝ} (hF : 0 ≤ F) (hKmax : 0 < K_tax_max)
    (K_tax b : Buyer → ℝ)
    (hK : ∀ i : Buyer, 0 ≤ K_tax i ∧ K_tax i ≤ K_tax_max)
    (hb : ∀ i : Buyer, 0 ≤ b i ∧ b i ≤ δ_cap)
    (hδ : δ_cap ≤ F / (200 * (Fintype.card Buyer : ℝ) * K_tax_max)) :
    ∑ i : Buyer, K_tax i * b i ≤ F / 200 ∧ F / 200 ≤ F / 2 := by
  refine ⟨?_, by linarith⟩
  by_cases hne : Nonempty Buyer
  · have hk : (0 : ℝ) < (Fintype.card Buyer : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc
      ∑ i : Buyer, K_tax i * b i
        ≤ ∑ _i : Buyer, F / (200 * (Fintype.card Buyer : ℝ)) :=
          Finset.sum_le_sum (fun i _ =>
            tax_mul_error_le_div hF hk hKmax (hK i).1 (hK i).2 (hb i).1 (hb i).2 hδ)
      _ = (Fintype.card Buyer : ℝ) * (F / (200 * (Fintype.card Buyer : ℝ))) := by simp
      _ = F / 200 := by
          field_simp [ne_of_gt hk]
  · have hemp : IsEmpty Buyer := not_nonempty_iff.mp hne
    simp
    linarith

end WorkingSlotAndErrorTest

end LeanCubic.UpperBound
