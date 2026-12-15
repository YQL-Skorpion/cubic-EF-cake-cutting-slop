import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.PrivateFit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.5: Global `O(n^3)` Query Complexity (Lemma 3.5.1)

This module formalizes the counting arguments in the proof of Lemma 3.5.1 (`res:3.5.1`,
Section 3.5, PDF pp. 18–20, lines 878–997) of *Optimal Query Complexity of Exact Envy-Free Cake
Cutting*. The protocol itself is not available here, so each paragraph of the proof is stated as a
combinatorial fact about shrinking chains of open graphs, event counts and division trees.

* **Part 1** (trial weights, Section 3.4(b)): `w_j = C_w K^2 / b^{3(j-1)}` with `b = 128`,
  `sum_trialW_le` (`∑_{j=1}^{H+1} w_j ≤ 2 C_w K^2`) and `sum_one_add_mul_trialW_le`
  (`∑_{j=1}^{H+1} (1 + j) w_j ≤ 4 C_w K^2`).
* **Part 2** (ordinary batches): heavy neighbors, the heavy graph and retained components,
  `card_public_incidences_le` (`|F| + K d' + K θ` public incidences), `card_eligible_incidences_le`
  (`601 K^2 / T_{j-1}`), `ordinary_batches_count_le` (`O(K)` batches per level) and
  `ordinary_batches_charge_le`.
* **Part 3** (certificates and private prices): `certificate_drops_card_le` (`≤ 4 C_Φ K` drops),
  `certificate_charge_le`, `private_payment_count_le_level` (`≤ 200 K (1 + j)` batches) and
  `private_payment_charge_le`.
* **Part 4** (stopping events): titles losing heaviness, buyers reaching heavy degree one or zero,
  heavy component splits (`≤ 2K - 1`), retained-status losses without a split, edge-threshold
  crossings, `level_stops_card_le` (`≤ 6K` per level), cumulative-loss stops (`≤ T_H`), genuine
  divisions along a phase, and `exists_scaleT_levelsH_le` (`T_H ≤ b^5 log^5 (2K) ≤ K` for large
  `K`).
* **Part 5** (the sparse bottom): degree halvings, sparse batches with `Δ ≥ m_H` and `Δ < m_H`,
  and `sparse_charge_le`.
* **Per phase**: `PhaseLedger.charge_le` bounds the charge of one phase by `phaseConst · K^3`.
* **Part 6** (summing): `sum_phase_cubes_le` and `DivTree.phase_cubes_le` (`∑_P |P|^3 ≤ (4/3) n^3`),
  `card_le_of_pairwise_disjoint_nonempty` (small subtrees), `cubic_split_inequality`,
  `DivTree.sum_nodes_div_le` (`∑_v u_v^2 (1 + s_v) ≤ 2 n^3`), `DivTree.sum_nodes_size_mul_card_le`
  (`∑_v u_v e_+(v) ≤ n^3`), and the final bounds `lemma_3_5_1_total_queries_cubic` and
  `lemma_3_5_1_total_queries_cubic_of_ledgers` on `GlobalComplexity.totalQueries`.

Helper declarations live in `LeanCubic.UpperBound.GlobalComplexity`; the two final theorems live
in `LeanCubic.UpperBound`.
-/

namespace LeanCubic.UpperBound

namespace GlobalComplexity

open scoped BigOperators
open Finset

/-! ## Part 1: Scale parameters and trial weights -/

section Scales

/-- Scale divisor `T_j = b^{5j}` with `b = 128` (Section 3.2(a), line 352). -/
def scaleT (j : ℕ) : ℕ := 128 ^ (5 * j)

/-- Heavy-title degree cutoff `d_j = ⌊K / T_j⌋` (Section 3.2(a), line 353). -/
def cutoffD (K j : ℕ) : ℕ := K / scaleT j

/-- Stock size `m_j = ⌈K / T_j⌉` (Section 3.2(a), line 353). -/
def stockM (K j : ℕ) : ℕ := (K + scaleT j - 1) / scaleT j

/-- Incidence budget `A_j = K^2 / T_j` (Section 3.2(a), line 353). -/
noncomputable def budgetA (K j : ℕ) : ℝ := (K : ℝ) ^ 2 / (scaleT j : ℝ)

/-- Number of dense levels `H = max {1, ⌈log_b log (2K)⌉}` (Section 3.2(a), line 351). -/
noncomputable def levelsH (K : ℕ) : ℕ :=
  max 1 ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊

/-- Trial weight `w_j = C_w K^2 / b^{3(j-1)}` (Section 3.4(b), line 842). -/
noncomputable def trialW (Cw : ℝ) (K j : ℕ) : ℝ :=
  Cw * (K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * (j - 1))

lemma scaleT_pos (j : ℕ) : 0 < scaleT j := by
  unfold scaleT; positivity

lemma scaleT_succ (j : ℕ) : scaleT (j + 1) = 128 ^ 5 * scaleT j := by
  unfold scaleT
  rw [show 5 * (j + 1) = 5 + 5 * j by ring, pow_add]

lemma scaleT_zero : scaleT 0 = 1 := rfl

lemma one_le_scaleT (j : ℕ) : 1 ≤ scaleT j := scaleT_pos j

lemma trialW_nonneg {Cw : ℝ} (hCw : 0 ≤ Cw) (K j : ℕ) : 0 ≤ trialW Cw K j := by
  unfold trialW; positivity

lemma trialW_le_trialW_one {Cw : ℝ} (hCw : 0 ≤ Cw) (K j : ℕ) :
    trialW Cw K j ≤ trialW Cw K 1 := by
  unfold trialW
  simp only [Nat.sub_self, mul_zero, pow_zero, div_one]
  have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ (3 * (j - 1)) := one_le_pow₀ (by norm_num)
  have hnum : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
  exact div_le_self hnum h1

lemma trialW_one (Cw : ℝ) (K : ℕ) : trialW Cw K 1 = Cw * (K : ℝ) ^ 2 := by
  simp [trialW]

/-- Splitting identity `w_j / b^3 = w_{j+1}` for `j ≥ 1` (Section 3.4(b), line 846). -/
lemma trialW_succ (Cw : ℝ) (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    trialW Cw K (j + 1) = trialW Cw K j / (128 : ℝ) ^ 3 := by
  unfold trialW
  have : 3 * (j + 1 - 1) = 3 * (j - 1) + 3 := by omega
  rw [this, pow_add, div_div]

/-- Reindexing `∑_{j = 1}^{H + 1} f j = ∑_{i < H + 1} f (i + 1)`. -/
lemma sum_Icc_one_eq_sum_range (H : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (H + 1), f j = ∑ i ∈ range (H + 1), f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (H + 1) 1]
  rfl

/-- **Part 1(a).** `∑_{j=1}^{H+1} w_j ≤ 2 C_w K^2`, independently of `H`. -/
theorem sum_trialW_le {Cw : ℝ} (hCw : 0 ≤ Cw) (K H : ℕ) :
    ∑ j ∈ Icc 1 (H + 1), trialW Cw K j ≤ 2 * (Cw * (K : ℝ) ^ 2) := by
  rw [sum_Icc_one_eq_sum_range]
  have hterm : ∀ i ∈ range (H + 1),
      trialW Cw K (i + 1) ≤ (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
    intro i _
    unfold trialW
    simp only [Nat.add_sub_cancel]
    have hpow : (2 : ℝ) ^ i ≤ (128 : ℝ) ^ (3 * i) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have hnum : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
    rw [div_eq_mul_one_div, one_div_pow]
    refine mul_le_mul_of_nonneg_left ?_ hnum
    exact one_div_le_one_div_of_le (by positivity) hpow
  calc ∑ i ∈ range (H + 1), trialW Cw K (i + 1)
      ≤ ∑ i ∈ range (H + 1), (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := sum_le_sum hterm
    _ = (Cw * (K : ℝ) ^ 2) * ∑ i ∈ range (H + 1), (1 / 2 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ (Cw * (K : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * (Cw * (K : ℝ) ^ 2) := by ring

/-- **Part 1(b).** `∑_{j=1}^{H+1} (1 + j) w_j ≤ 4 C_w K^2`, independently of `H`. -/
theorem sum_one_add_mul_trialW_le {Cw : ℝ} (hCw : 0 ≤ Cw) (K H : ℕ) :
    ∑ j ∈ Icc 1 (H + 1), (1 + (j : ℝ)) * trialW Cw K j ≤ 4 * (Cw * (K : ℝ) ^ 2) := by
  rw [sum_Icc_one_eq_sum_range (f := fun j => (1 + (j : ℝ)) * trialW Cw K j)]
  have hterm : ∀ i ∈ range (H + 1),
      (1 + ((i + 1 : ℕ) : ℝ)) * trialW Cw K (i + 1) ≤
        2 * (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
    intro i _
    unfold trialW
    simp only [Nat.add_sub_cancel]
    have hlin : (1 + ((i + 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ i := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) i
      have h2 : (1 + 1 : ℝ) ^ i = (2 : ℝ) ^ i := by norm_num
      rw [h2, mul_one] at h
      push_cast
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hpow : (4 : ℝ) ^ i ≤ (128 : ℝ) ^ (3 * i) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have hnum : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
    have hden : (0 : ℝ) < (128 : ℝ) ^ (3 * i) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    have h4 : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
      rw [← mul_pow]; norm_num
    have hhalf : (1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 + ((i + 1 : ℕ) : ℝ)) * (Cw * (K : ℝ) ^ 2)
        ≤ (2 * (2 : ℝ) ^ i) * (Cw * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hlin hnum
      _ = 2 * (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i * (4 : ℝ) ^ i := by
          rw [h4]
          have : (2 * (2 : ℝ) ^ i) * (Cw * (K : ℝ) ^ 2) =
              2 * (Cw * (K : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i) * (2 : ℝ) ^ i := by
            rw [hhalf]; ring
          rw [this]; ring
      _ ≤ 2 * (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i * (128 : ℝ) ^ (3 * i) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  calc ∑ i ∈ range (H + 1), (1 + ((i + 1 : ℕ) : ℝ)) * trialW Cw K (i + 1)
      ≤ ∑ i ∈ range (H + 1), 2 * (Cw * (K : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := sum_le_sum hterm
    _ = 2 * (Cw * (K : ℝ) ^ 2) * ∑ i ∈ range (H + 1), (1 / 2 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ 2 * (Cw * (K : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 4 * (Cw * (K : ℝ) ^ 2) := by ring

end Scales


/-- Generic `O(K)`-per-level charging: if the level-`j` event counts satisfy `N j ≤ C K` for
`1 ≤ j ≤ H + 1`, their total charge is at most `2 C C_w K^3`. -/
theorem sum_mul_trialW_le_of_le {Cw C : ℝ} (hCw : 0 ≤ Cw) (hC : 0 ≤ C) (K H : ℕ) (N : ℕ → ℝ)
    (hN : ∀ j ∈ Icc 1 (H + 1), N j ≤ C * K) :
    ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j ≤ 2 * C * Cw * (K : ℝ) ^ 3 := by
  calc ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j
      ≤ ∑ j ∈ Icc 1 (H + 1), (C * K) * trialW Cw K j :=
        sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hN j hj) (trialW_nonneg hCw K j))
    _ = (C * K) * ∑ j ∈ Icc 1 (H + 1), trialW Cw K j := by rw [mul_sum]
    _ ≤ (C * K) * (2 * (Cw * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_trialW_le hCw K H) (by positivity)
    _ = 2 * C * Cw * (K : ℝ) ^ 3 := by ring

/-- Generic `O(K(1 + j))`-per-level charging: if `N j ≤ C K (1 + j)` for `1 ≤ j ≤ H + 1`, the total
charge is at most `4 C C_w K^3`. -/
theorem sum_mul_trialW_le_of_le_one_add {Cw C : ℝ} (hCw : 0 ≤ Cw) (hC : 0 ≤ C) (K H : ℕ)
    (N : ℕ → ℝ) (hN : ∀ j ∈ Icc 1 (H + 1), N j ≤ C * K * (1 + (j : ℝ))) :
    ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j ≤ 4 * C * Cw * (K : ℝ) ^ 3 := by
  calc ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j
      ≤ ∑ j ∈ Icc 1 (H + 1), (C * K) * ((1 + (j : ℝ)) * trialW Cw K j) := by
        refine sum_le_sum (fun j hj => ?_)
        have := mul_le_mul_of_nonneg_right (hN j hj) (trialW_nonneg hCw K j)
        linarith
    _ = (C * K) * ∑ j ∈ Icc 1 (H + 1), (1 + (j : ℝ)) * trialW Cw K j := by rw [mul_sum]
    _ ≤ (C * K) * (4 * (Cw * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_one_add_mul_trialW_le hCw K H) (by positivity)
    _ = 4 * C * Cw * (K : ℝ) ^ 3 := by ring

/-- `d_j = ⌊K / T_j⌋ ≥ K / (2 T_j)` whenever `T_j ≤ K` (i.e. `d_j ≥ 1`). -/
lemma half_le_cutoffD {K j : ℕ} (hTK : scaleT j ≤ K) :
    (K : ℝ) / (2 * (scaleT j : ℝ)) ≤ (cutoffD K j : ℝ) := by
  unfold cutoffD
  have hT : 0 < scaleT j := scaleT_pos j
  have hq : 1 ≤ K / scaleT j := (Nat.one_le_div_iff hT).mpr hTK
  have hlt : K < scaleT j * (K / scaleT j + 1) := by
    have := Nat.lt_div_mul_add (a := K) hT
    nlinarith [Nat.div_add_mod K (scaleT j), Nat.mod_lt K hT]
  have hTr : (0 : ℝ) < (scaleT j : ℝ) := by exact_mod_cast hT
  have hltr : (K : ℝ) < (scaleT j : ℝ) * (((K / scaleT j : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  have hqr : (1 : ℝ) ≤ ((K / scaleT j : ℕ) : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `d_j ≤ K / T_j` as real numbers. -/
lemma cutoffD_le (K j : ℕ) : (cutoffD K j : ℝ) ≤ (K : ℝ) / (scaleT j : ℝ) :=
  Nat.cast_div_le

/-! ## Part 2: Heavy structure and ordinary batches -/

section HeavyStructure

variable {Buyer Title : Type*} [Fintype Buyer] [Fintype Title] [DecidableEq Buyer]
  [DecidableEq Title]

/-- A chain of verified graphs `G 0 ⊇ G 1 ⊇ ⋯` that only loses incidences. -/
def IsShrinking (G : ℕ → BipOpenGraph Buyer Title) : Prop :=
  ∀ t, (G (t + 1)).edges ⊆ (G t).edges

omit [Fintype Buyer] [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] in
lemma IsShrinking.edges_subset {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {s t : ℕ} (hst : s ≤ t) : (G t).edges ⊆ (G s).edges := by
  induction hst with
  | refl => exact subset_refl _
  | step _ ih => exact (hG _).trans ih

omit [Fintype Buyer] [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] in
/-- A finite chain `G 0 ⊇ ⋯ ⊇ G T` extends to a shrinking chain by repeating `G T`. -/
lemma isShrinking_min {G : ℕ → BipOpenGraph Buyer Title} {T : ℕ}
    (hG : ∀ t < T, (G (t + 1)).edges ⊆ (G t).edges) : IsShrinking (fun t => G (min t T)) := by
  intro t
  rcases lt_or_ge t T with h | h
  · simp only
    rw [Nat.min_eq_left (by omega : t + 1 ≤ T), Nat.min_eq_left h.le]
    exact hG t h
  · simp only
    rw [Nat.min_eq_right (by omega : T ≤ t + 1), Nat.min_eq_right h]

omit [Fintype Title] in
lemma titleDeg_le_of_subset {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (l : Title) : G'.titleDeg l ≤ G.titleDeg l := by
  unfold BipOpenGraph.titleDeg
  refine card_le_card (fun i hi => ?_)
  rw [BipOpenGraph.mem_readers] at hi ⊢
  exact h hi

omit [Fintype Buyer] in
lemma buyerDeg_le_of_subset {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (i : Buyer) : G'.buyerDeg i ≤ G.buyerDeg i := by
  unfold BipOpenGraph.buyerDeg
  refine card_le_card (fun l hl => ?_)
  rw [BipOpenGraph.mem_neighbors] at hl ⊢
  exact h hl

/-- Heavy neighbors of buyer `i` at cutoff `d`: titles `l` with `(i, l)` open and degree `≥ d`. -/
def heavyNbrs (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) : Finset Title :=
  univ.filter (fun l => (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l)

/-- Heavy degree of buyer `i` at cutoff `d`. -/
def heavyDeg (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) : ℕ :=
  (heavyNbrs G d i).card

@[simp]
lemma mem_heavyNbrs {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title} :
    l ∈ heavyNbrs G d i ↔ (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l := by
  simp [heavyNbrs]

lemma heavyNbrs_subset_of_subset {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (d : ℕ) (i : Buyer) : heavyNbrs G' d i ⊆ heavyNbrs G d i := by
  intro l hl
  rw [mem_heavyNbrs] at hl ⊢
  exact ⟨h hl.1, le_trans hl.2 (titleDeg_le_of_subset h l)⟩

lemma heavyDeg_le_of_subset {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (d : ℕ) (i : Buyer) : heavyDeg G' d i ≤ heavyDeg G d i :=
  card_le_card (heavyNbrs_subset_of_subset h d i)

/-- The heavy subgraph at cutoff `d` on all `|Buyer| + |Title|` vertices: it keeps exactly the
open incidences at titles of degree at least `d`; all other vertices are isolated. -/
def heavyGraph (G : BipOpenGraph Buyer Title) (d : ℕ) : SimpleGraph (Buyer ⊕ Title) :=
  (G.filterEdges (fun e => d ≤ G.titleDeg e.2)).toSimpleGraph

omit [Fintype Title] in
lemma heavyGraph_adj_inl_inr {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title} :
    (heavyGraph G d).Adj (Sum.inl i) (Sum.inr l) ↔ (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l := by
  simp [heavyGraph, BipOpenGraph.toSimpleGraph, BipOpenGraph.filterEdges]

omit [Fintype Title] in
lemma heavyGraph_adj_inr_inl {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title} :
    (heavyGraph G d).Adj (Sum.inr l) (Sum.inl i) ↔ (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l := by
  simp [heavyGraph, BipOpenGraph.toSimpleGraph, BipOpenGraph.filterEdges]

omit [Fintype Title] in
lemma heavyGraph_not_adj_inl_inl {G : BipOpenGraph Buyer Title} {d : ℕ} {i i' : Buyer} :
    ¬ (heavyGraph G d).Adj (Sum.inl i) (Sum.inl i') := by
  simp [heavyGraph, BipOpenGraph.toSimpleGraph]

omit [Fintype Title] in
lemma heavyGraph_not_adj_inr_inr {G : BipOpenGraph Buyer Title} {d : ℕ} {l l' : Title} :
    ¬ (heavyGraph G d).Adj (Sum.inr l) (Sum.inr l') := by
  simp [heavyGraph, BipOpenGraph.toSimpleGraph]

omit [Fintype Title] in
/-- Deleting incidences can only delete heavy edges. -/
lemma heavyGraph_mono {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges) (d : ℕ) :
    heavyGraph G' d ≤ heavyGraph G d := by
  intro u v huv
  rcases u with i | l <;> rcases v with i' | l'
  · exact absurd huv heavyGraph_not_adj_inl_inl
  · rw [heavyGraph_adj_inl_inr] at huv ⊢
    exact ⟨h huv.1, le_trans huv.2 (titleDeg_le_of_subset h l')⟩
  · rw [heavyGraph_adj_inr_inl] at huv ⊢
    exact ⟨h huv.1, le_trans huv.2 (titleDeg_le_of_subset h l)⟩
  · exact absurd huv heavyGraph_not_adj_inr_inr

/-- The heavy component of `v` is *retained* at buyer threshold `θ` if some buyer in it has more
than `θ` heavy neighbors (Section 3.2(a), line 361, with `θ = ⌊100 K / T_j⌋`). -/
def IsRetainedComp (G : BipOpenGraph Buyer Title) (d θ : ℕ) (v : Buyer ⊕ Title) : Prop :=
  ∃ i : Buyer, (heavyGraph G d).Reachable v (Sum.inl i) ∧ θ < heavyDeg G d i

/-- Retention is a property of the heavy component. -/
lemma isRetainedComp_iff_of_reachable {G : BipOpenGraph Buyer Title} {d θ : ℕ}
    {u v : Buyer ⊕ Title} (huv : (heavyGraph G d).Reachable u v) :
    IsRetainedComp G d θ u ↔ IsRetainedComp G d θ v := by
  constructor
  · rintro ⟨i, hi, hθ⟩
    exact ⟨i, huv.symm.trans hi, hθ⟩
  · rintro ⟨i, hi, hθ⟩
    exact ⟨i, huv.trans hi, hθ⟩

/-- An unretained component never acquires a retained descendant by deleting edges at the same
cutoff (Section 3.2(a), lines 365–366). -/
lemma not_isRetainedComp_of_subset {G' G : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    {d θ : ℕ} {v : Buyer ⊕ Title} (hv : ¬ IsRetainedComp G d θ v) :
    ¬ IsRetainedComp G' d θ v := by
  rintro ⟨i, hi, hθ⟩
  exact hv ⟨i, hi.mono (heavyGraph_mono h d), lt_of_lt_of_le hθ (heavyDeg_le_of_subset h d i)⟩

/-- Every buyer of an unretained component has at most `θ` heavy neighbors; in particular every
reader of a public heavy title does (Section 3.5, lines 912–913). -/
lemma heavyDeg_le_of_not_isRetainedComp {G : BipOpenGraph Buyer Title} {d θ : ℕ}
    {i : Buyer} {l : Title} (he : (i, l) ∈ G.edges) (hheavy : d ≤ G.titleDeg l)
    (hpub : ¬ IsRetainedComp G d θ (Sum.inr l)) : heavyDeg G d i ≤ θ := by
  by_contra hlt
  push Not at hlt
  exact hpub ⟨i, (heavyGraph_adj_inr_inl.mpr ⟨he, hheavy⟩).reachable, hlt⟩

/-- A title that is light at cutoff `d` is isolated in the heavy graph, hence public. -/
lemma not_isRetainedComp_of_light {G : BipOpenGraph Buyer Title} {d θ : ℕ} {l : Title}
    (hl : G.titleDeg l < d) : ¬ IsRetainedComp G d θ (Sum.inr l) := by
  rintro ⟨i, hi, _⟩
  obtain ⟨p⟩ := hi
  have hnadj : ∀ v, ¬ (heavyGraph G d).Adj (Sum.inr l) v := by
    intro v hv
    rcases v with i' | l'
    · rw [heavyGraph_adj_inr_inl] at hv
      omega
    · exact heavyGraph_not_adj_inr_inr hv
  cases p with
  | cons hadj _ => exact hnadj _ hadj

omit [Fintype Title] in
/-- **Light titles.** From the first time a title is light at cutoff `d`, it contributes fewer than
`d` incidences over the remainder of the chain (Section 3.5, lines 911–912). -/
lemma card_filter_title_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G) (d : ℕ)
    (U : Finset (Buyer × Title)) (l : Title)
    (hU : ∀ e ∈ U, e.2 = l → ∃ t, e ∈ (G t).edges ∧ (G t).titleDeg l < d) :
    (U.filter (fun e => e.2 = l)).card ≤ d := by
  classical
  by_cases hex : ∃ t, (G t).titleDeg l < d
  · let t0 := Nat.find hex
    have ht0 : (G t0).titleDeg l < d := Nat.find_spec hex
    have hmaps : Set.MapsTo Prod.fst (U.filter (fun e => e.2 = l) : Set (Buyer × Title))
        ((G t0).readers l : Set Buyer) := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      obtain ⟨t, het, hlt⟩ := hU e he.1 he.2
      have hle : t0 ≤ t := Nat.find_min' hex hlt
      have he0 : e ∈ (G t0).edges := hG.edges_subset hle het
      rw [Finset.mem_coe, BipOpenGraph.mem_readers]
      have : e = (e.1, l) := Prod.ext rfl he.2
      rw [this] at he0
      exact he0
    have hinj : Set.InjOn Prod.fst (U.filter (fun e => e.2 = l) : Set (Buyer × Title)) := by
      intro e he e' he' hfst
      rw [Finset.mem_coe, Finset.mem_filter] at he he'
      exact Prod.ext hfst (he.2.trans he'.2.symm)
    have := card_le_card_of_injOn Prod.fst hmaps hinj
    unfold BipOpenGraph.titleDeg at ht0
    omega
  · push Not at hex
    have hemp : U.filter (fun e => e.2 = l) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hel
      obtain ⟨t, _, hlt⟩ := hU e he hel
      exact absurd (hex t) (not_le.mpr hlt)
    rw [hemp]
    exact Nat.zero_le _

/-- **Low heavy-degree buyers.** From the first time buyer `i` has heavy degree at most `θ`, she
contributes at most `θ` heavy incidences over the remainder of the chain (lines 913–915). -/
lemma card_filter_buyer_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G) (d θ : ℕ)
    (U : Finset (Buyer × Title)) (i : Buyer)
    (hU : ∀ e ∈ U, e.1 = i →
      ∃ t, e ∈ (G t).edges ∧ d ≤ (G t).titleDeg e.2 ∧ heavyDeg (G t) d i ≤ θ) :
    (U.filter (fun e => e.1 = i)).card ≤ θ := by
  classical
  by_cases hex : ∃ t, heavyDeg (G t) d i ≤ θ
  · let t0 := Nat.find hex
    have ht0 : heavyDeg (G t0) d i ≤ θ := Nat.find_spec hex
    have hmaps : Set.MapsTo Prod.snd (U.filter (fun e => e.1 = i) : Set (Buyer × Title))
        (heavyNbrs (G t0) d i : Set Title) := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      obtain ⟨t, het, hheavy, hdeg⟩ := hU e he.1 he.2
      have hle : t0 ≤ t := Nat.find_min' hex hdeg
      have hmem : e.2 ∈ heavyNbrs (G t) d i := by
        rw [mem_heavyNbrs]
        have : e = (i, e.2) := Prod.ext he.2 rfl
        rw [this] at het
        exact ⟨het, hheavy⟩
      exact heavyNbrs_subset_of_subset (hG.edges_subset hle) d i hmem
    have hinj : Set.InjOn Prod.snd (U.filter (fun e => e.1 = i) : Set (Buyer × Title)) := by
      intro e he e' he' hsnd
      rw [Finset.mem_coe, Finset.mem_filter] at he he'
      exact Prod.ext (he.2.trans he'.2.symm) hsnd
    have := card_le_card_of_injOn Prod.snd hmaps hinj
    unfold heavyDeg at ht0
    omega
  · push Not at hex
    have hemp : U.filter (fun e => e.1 = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hei
      obtain ⟨t, _, _, hdeg⟩ := hU e he hei
      exact absurd (hex t) (not_lt.mpr hdeg)
    rw [hemp]
    exact Nat.zero_le _

/-- **Public-at-preceding-cutoff incidence count** (Section 3.5, lines 896–916).
Along a shrinking chain, let `U` be any set of incidences each of which either lies in a fixed set
`F` (the edges of the first genuine entrance at this level) or was, at some time `t`, an open
incidence at a title that is public at cutoff `d` (its heavy component is unretained at buyer
threshold `θ`). Then `|U| ≤ |F| + |Title| · d + |Buyer| · θ`. -/
theorem card_public_incidences_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {d θ : ℕ} (F U : Finset (Buyer × Title))
    (hU : ∀ e ∈ U, e ∈ F ∨
      ∃ t, e ∈ (G t).edges ∧ ¬ IsRetainedComp (G t) d θ (Sum.inr e.2)) :
    U.card ≤ F.card + Fintype.card Title * d + Fintype.card Buyer * θ := by
  classical
  let UL := U.filter (fun e => ∃ t, e ∈ (G t).edges ∧ (G t).titleDeg e.2 < d)
  let UH := U.filter (fun e =>
    ∃ t, e ∈ (G t).edges ∧ d ≤ (G t).titleDeg e.2 ∧ heavyDeg (G t) d e.1 ≤ θ)
  have hsub : U ⊆ F ∪ UL ∪ UH := by
    intro e he
    rcases hU e he with hF | ⟨t, het, hpub⟩
    · exact mem_union_left _ (mem_union_left _ hF)
    · by_cases hlight : (G t).titleDeg e.2 < d
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, t, het, hlight⟩))
      · push Not at hlight
        have het' : (e.1, e.2) ∈ (G t).edges := het
        have hdeg := heavyDeg_le_of_not_isRetainedComp het' hlight hpub
        exact mem_union_right _ (mem_filter.mpr ⟨he, t, het, hlight, hdeg⟩)
  have hUL : UL.card ≤ Fintype.card Title * d := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
    calc ∑ l : Title, (UL.filter (fun e => e.2 = l)).card
        ≤ ∑ _l : Title, d := by
          refine sum_le_sum (fun l _ => card_filter_title_le hG d UL l ?_)
          intro e he hel
          obtain ⟨_, t, het, hlt⟩ := mem_filter.mp he
          exact ⟨t, het, hel ▸ hlt⟩
      _ = Fintype.card Title * d := by simp
  have hUH : UH.card ≤ Fintype.card Buyer * θ := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
    calc ∑ i : Buyer, (UH.filter (fun e => e.1 = i)).card
        ≤ ∑ _i : Buyer, θ := by
          refine sum_le_sum (fun i _ => card_filter_buyer_le hG d θ UH i ?_)
          intro e he hei
          obtain ⟨_, t, het, hheavy, hdeg⟩ := mem_filter.mp he
          exact ⟨t, het, hheavy, hei ▸ hdeg⟩
      _ = Fintype.card Buyer * θ := by simp
  calc U.card ≤ (F ∪ UL ∪ UH).card := card_le_card hsub
    _ ≤ (F ∪ UL).card + UH.card := card_union_le _ _
    _ ≤ F.card + UL.card + UH.card := by
        have := card_union_le F UL
        omega
    _ ≤ F.card + Fintype.card Title * d + Fintype.card Buyer * θ := by omega

omit [Fintype Buyer] [Fintype Title] in
/-- Batches deleted at distinct steps of a shrinking chain are pairwise disjoint, so the number
of distinct incidences they delete is the sum of their sizes. -/
theorem sum_card_batches_eq {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    (S : Finset ℕ) (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t ∈ S, B t ⊆ (G t).edges \ (G (t + 1)).edges) :
    ∑ t ∈ S, (B t).card = (S.biUnion B).card := by
  classical
  have hdisj_lt : ∀ s ∈ S, ∀ t ∈ S, s < t → Disjoint (B s) (B t) := by
    intro s hs t ht hst
    rw [Finset.disjoint_left]
    intro e hes het
    have h1 := hB s hs hes
    have h2 := hB t ht het
    rw [Finset.mem_sdiff] at h1 h2
    exact h1.2 (hG.edges_subset (Nat.succ_le_of_lt hst) h2.1)
  rw [card_biUnion]
  intro s hs t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdisj_lt s hs t ht hlt
  · exact (hdisj_lt t ht s hs hgt).symm

/-- A title public at an earlier time stays public: its degree only falls and its heavy
component can only split (Section 3.5, lines 907–908). -/
lemma not_isRetainedComp_of_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {d θ s t : ℕ} (hst : s ≤ t) {v : Buyer ⊕ Title} (hv : ¬ IsRetainedComp (G s) d θ v) :
    ¬ IsRetainedComp (G t) d θ v :=
  not_isRetainedComp_of_subset (hG.edges_subset hst) hv

/-- **Ordinary batches at one level** (Section 3.5, lines 896–920). Along a shrinking chain,
suppose the level-`j` ordinary batches occur at the steps of `S`, each batch `B t` deletes at least
`c · D` incidences, and each deleted incidence lies in the first genuine entrance graph `F` or is
at a title that was public at the preceding cutoff `d` at some earlier time. Then
`|S| · c · D ≤ |F| + |Title| · d + |Buyer| · θ`. -/
theorem ordinary_batches_mul_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {d θ : ℕ} {c D : ℝ} (F : Finset (Buyer × Title)) (S : Finset ℕ)
    (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t ∈ S, B t ⊆ (G t).edges \ (G (t + 1)).edges)
    (helig : ∀ t ∈ S, ∀ e ∈ B t, e ∈ F ∨
      ∃ s ≤ t, ¬ IsRetainedComp (G s) d θ (Sum.inr e.2))
    (hsize : ∀ t ∈ S, c * D ≤ ((B t).card : ℝ)) :
    (S.card : ℝ) * (c * D) ≤
      (F.card : ℝ) + (Fintype.card Title : ℝ) * d + (Fintype.card Buyer : ℝ) * θ := by
  classical
  have hcount := card_public_incidences_le hG (d := d) (θ := θ) F (S.biUnion B) (by
    intro e he
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    rcases helig t ht e het with hF | ⟨s, hst, hpub⟩
    · exact Or.inl hF
    · refine Or.inr ⟨t, (mem_sdiff.mp (hB t ht het)).1, ?_⟩
      exact not_isRetainedComp_of_le hG hst hpub)
  have hsum := sum_card_batches_eq hG S B hB
  calc (S.card : ℝ) * (c * D) = ∑ _t ∈ S, c * D := by simp
    _ ≤ ∑ t ∈ S, ((B t).card : ℝ) := sum_le_sum hsize
    _ = ((S.biUnion B).card : ℝ) := by rw [← hsum]; push_cast; rfl
    _ ≤ (F.card : ℝ) + (Fintype.card Title : ℝ) * d + (Fintype.card Buyer : ℝ) * θ := by
        exact_mod_cast hcount

/-- The public budget at the preceding cutoff: `|F| + K d_p + K ⌊100 K / T_p⌋ ≤ 601 K^2 / T_p`
whenever `|F| ≤ 500 A_p`. -/
lemma public_budget_le {K p : ℕ} {f : ℝ} (hF : f ≤ 500 * budgetA K p) :
    f + (K : ℝ) * (cutoffD K p : ℕ) + (K : ℝ) * ((100 * K / scaleT p : ℕ) : ℝ) ≤
      601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by
  have hT : (0 : ℝ) < (scaleT p : ℝ) := by exact_mod_cast scaleT_pos p
  have hd' : ((cutoffD K p : ℕ) : ℝ) ≤ (K : ℝ) / (scaleT p : ℝ) := cutoffD_le K p
  have hθ : ((100 * K / scaleT p : ℕ) : ℝ) ≤ 100 * (K : ℝ) / (scaleT p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := 100 * K) (n := scaleT p)
    simpa using this
  unfold budgetA at hF
  have h1 := mul_le_mul_of_nonneg_left hd' (by positivity : (0 : ℝ) ≤ K)
  have h2 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ K)
  have e1 : (K : ℝ) * ((K : ℝ) / (scaleT p : ℝ)) = (K : ℝ) ^ 2 / (scaleT p : ℝ) := by ring
  have e2 : (K : ℝ) * (100 * (K : ℝ) / (scaleT p : ℝ)) = 100 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) := by
    ring
  have e3 : 500 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) + (K : ℝ) ^ 2 / (scaleT p : ℝ) +
      100 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) = 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by ring
  linarith

/-- **Eligible incidences at one level** (Section 3.5, lines 896–917). On `K` buyers and `K` titles,
with preceding cutoff `d' = d_p`, public threshold `θ = ⌊100 K / T_p⌋` and a first genuine entrance
with at most `500 A_p` edges, at most `601 K^2 / T_p` distinct incidences can ever be charged by
ordinary batches at the next level. -/
theorem card_eligible_incidences_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K p : ℕ} (hBuyer : Fintype.card Buyer = K) (hTitle : Fintype.card Title = K)
    (F U : Finset (Buyer × Title)) (hF : (F.card : ℝ) ≤ 500 * budgetA K p)
    (hU : ∀ e ∈ U, e ∈ F ∨ ∃ t, e ∈ (G t).edges ∧
      ¬ IsRetainedComp (G t) (cutoffD K p) (100 * K / scaleT p) (Sum.inr e.2)) :
    (U.card : ℝ) ≤ 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by
  have h := card_public_incidences_le hG F U hU
  rw [hBuyer, hTitle] at h
  have hr : (U.card : ℝ) ≤ (F.card : ℝ) + (K : ℝ) * (cutoffD K p : ℕ) +
      (K : ℝ) * ((100 * K / scaleT p : ℕ) : ℝ) := by exact_mod_cast h
  exact le_trans hr (public_budget_le hF)

omit [Fintype Buyer] [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] in
/-- At a dense level `j ≥ 1` with `T_j ≤ K`, `d_j ≥ K / (2 T_j) = K / (2 b^5 T_{j-1})`. -/
lemma cutoffD_ge_level {K j : ℕ} (hj : 1 ≤ j) (hTK : scaleT j ≤ K) :
    (K : ℝ) / (2 * 128 ^ 5 * (scaleT (j - 1) : ℝ)) ≤ (cutoffD K j : ℝ) := by
  have h := half_le_cutoffD hTK
  have hT : scaleT j = 128 ^ 5 * scaleT (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simpa using scaleT_succ i
  rw [hT] at h
  have e1 : ((128 ^ 5 * scaleT (j - 1) : ℕ) : ℝ) = 128 ^ 5 * (scaleT (j - 1) : ℝ) := by
    push_cast; ring
  rw [e1] at h
  have e : (2 : ℝ) * 128 ^ 5 * (scaleT (j - 1) : ℝ) = 2 * (128 ^ 5 * (scaleT (j - 1) : ℝ)) := by
    ring
  rw [e]
  exact h

omit [Fintype Buyer] [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] in
/-- At the enclosed bottom (`p = H`, `D = d_H`) with `T_H ≤ K`, `d_H ≥ K / (2 b^5 T_H)`. -/
lemma cutoffD_ge_bottom {K H : ℕ} (hTK : scaleT H ≤ K) :
    (K : ℝ) / (2 * 128 ^ 5 * (scaleT H : ℝ)) ≤ (cutoffD K H : ℝ) := by
  refine le_trans ?_ (half_le_cutoffD hTK)
  have hT : (0 : ℝ) < (scaleT H : ℝ) := by exact_mod_cast scaleT_pos H
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- Explicit constant in the per-level count of ordinary batches. -/
noncomputable def ordCountConst (c : ℝ) : ℝ := 1202 * 128 ^ 5 / c

/-- **Ordinary batches at a level `j ≥ 2`, or at the enclosed bottom** (Section 3.5,
lines 896–920). On `K` buyers and `K` titles, with preceding cutoff `d' = d_p` (`p = j - 1`),
public buyer threshold `θ = ⌊100 K / T_p⌋`, a first genuine entrance with at most `500 A_p` edges,
and batches each deleting at least `c · D` eligible incidences where `D ≥ K / (2 b^5 T_p)`
(true for `D = d_j`, `T_j = b^5 T_p`, and for `D = d_H` at `p = H`), there are at most
`1202 b^5 K / c` ordinary batches at this level. -/
theorem ordinary_batches_count_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K p : ℕ} (hK : 1 ≤ K) (hBuyer : Fintype.card Buyer = K) (hTitle : Fintype.card Title = K)
    {c D : ℝ} (hc : 0 < c) (hD : (K : ℝ) / (2 * 128 ^ 5 * (scaleT p : ℝ)) ≤ D)
    (F : Finset (Buyer × Title)) (hF : (F.card : ℝ) ≤ 500 * budgetA K p)
    (S : Finset ℕ) (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t ∈ S, B t ⊆ (G t).edges \ (G (t + 1)).edges)
    (helig : ∀ t ∈ S, ∀ e ∈ B t, e ∈ F ∨
      ∃ s ≤ t, ¬ IsRetainedComp (G s) (cutoffD K p) (100 * K / scaleT p) (Sum.inr e.2))
    (hsize : ∀ t ∈ S, c * D ≤ ((B t).card : ℝ)) :
    (S.card : ℝ) ≤ ordCountConst c * K := by
  have hmain := ordinary_batches_mul_le hG F S B hB helig hsize
  rw [hBuyer, hTitle] at hmain
  have hT : (0 : ℝ) < (scaleT p : ℝ) := by exact_mod_cast scaleT_pos p
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd' : ((cutoffD K p : ℕ) : ℝ) ≤ (K : ℝ) / (scaleT p : ℝ) := cutoffD_le K p
  have hθ : ((100 * K / scaleT p : ℕ) : ℝ) ≤ 100 * (K : ℝ) / (scaleT p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := 100 * K) (n := scaleT p)
    simpa using this
  have hbound : (F.card : ℝ) + (K : ℝ) * (cutoffD K p : ℕ) + (K : ℝ) * ((100 * K / scaleT p : ℕ) : ℝ)
      ≤ 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by
    unfold budgetA at hF
    have h1 := mul_le_mul_of_nonneg_left hd' (by positivity : (0 : ℝ) ≤ K)
    have h2 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ K)
    have e1 : (K : ℝ) * ((K : ℝ) / (scaleT p : ℝ)) = (K : ℝ) ^ 2 / (scaleT p : ℝ) := by ring
    have e2 : (K : ℝ) * (100 * (K : ℝ) / (scaleT p : ℝ)) = 100 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) := by
      ring
    have e3 : 500 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) + (K : ℝ) ^ 2 / (scaleT p : ℝ) +
        100 * ((K : ℝ) ^ 2 / (scaleT p : ℝ)) = 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by ring
    linarith
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hcard : (S.card : ℝ) * (c * D) ≤ 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by
    linarith
  -- `|S| ≤ 601 K^2 / (T_p c D) ≤ 1202 b^5 K / c`.
  have hcD : 0 < c * D := mul_pos hc hDpos
  have hS : (S.card : ℝ) ≤ 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) / (c * D) := by
    rw [le_div_iff₀ hcD]; exact hcard
  refine le_trans hS ?_
  unfold ordCountConst
  rw [div_le_iff₀ hcD]
  have hcD' : c * ((K : ℝ) / (2 * 128 ^ 5 * (scaleT p : ℝ))) ≤ c * D :=
    mul_le_mul_of_nonneg_left hD hc.le
  have hexp : 1202 * 128 ^ 5 / c * (K : ℝ) * (c * ((K : ℝ) / (2 * 128 ^ 5 * (scaleT p : ℝ)))) =
      601 * (K : ℝ) ^ 2 / (scaleT p : ℝ) := by
    field_simp
    ring
  have hnn : 0 ≤ 1202 * 128 ^ 5 / c * (K : ℝ) := by positivity
  calc 601 * (K : ℝ) ^ 2 / (scaleT p : ℝ)
      = 1202 * 128 ^ 5 / c * (K : ℝ) * (c * ((K : ℝ) / (2 * 128 ^ 5 * (scaleT p : ℝ)))) :=
        hexp.symm
    _ ≤ 1202 * 128 ^ 5 / c * (K : ℝ) * (c * D) := mul_le_mul_of_nonneg_left hcD' hnn

/-- **Ordinary batches at level one** (Section 3.5, line 917): with all `K^2` incidences as the
bound and batches deleting at least `c · D` incidences with `D ≥ K / (2 T_1)`, there are at most
`2 b^5 K / c ≤ 1202 b^5 K / c` batches. -/
theorem ordinary_batches_count_le_level_one {G : ℕ → BipOpenGraph Buyer Title}
    (hG : IsShrinking G) {K : ℕ} (hK : 1 ≤ K) (hBuyer : Fintype.card Buyer = K)
    (hTitle : Fintype.card Title = K) {c D : ℝ} (hc : 0 < c)
    (hD : (K : ℝ) / (2 * (scaleT 1 : ℝ)) ≤ D) (S : Finset ℕ) (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ t ∈ S, B t ⊆ (G t).edges \ (G (t + 1)).edges)
    (hsize : ∀ t ∈ S, c * D ≤ ((B t).card : ℝ)) :
    (S.card : ℝ) ≤ ordCountConst c * K := by
  classical
  have hsum := sum_card_batches_eq hG S B hB
  have hall : (S.biUnion B).card ≤ K ^ 2 := by
    calc (S.biUnion B).card ≤ (univ : Finset (Buyer × Title)).card := card_le_card (subset_univ _)
      _ = K ^ 2 := by rw [card_univ, Fintype.card_prod, hBuyer, hTitle]; ring
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT1 : (scaleT 1 : ℝ) = 128 ^ 5 := by norm_num [scaleT]
  rw [hT1] at hD
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hcD : 0 < c * D := mul_pos hc hDpos
  have hcard : (S.card : ℝ) * (c * D) ≤ (K : ℝ) ^ 2 := by
    calc (S.card : ℝ) * (c * D) = ∑ _t ∈ S, c * D := by simp
      _ ≤ ∑ t ∈ S, ((B t).card : ℝ) := sum_le_sum hsize
      _ = ((S.biUnion B).card : ℝ) := by rw [← hsum]; push_cast; rfl
      _ ≤ (K : ℝ) ^ 2 := by exact_mod_cast hall
  have hS : (S.card : ℝ) ≤ (K : ℝ) ^ 2 / (c * D) := by
    rw [le_div_iff₀ hcD]; exact hcard
  refine le_trans hS ?_
  unfold ordCountConst
  rw [div_le_iff₀ hcD]
  have hcD' : c * ((K : ℝ) / (2 * 128 ^ 5)) ≤ c * D := mul_le_mul_of_nonneg_left hD hc.le
  have hexp : 1202 * 128 ^ 5 / c * (K : ℝ) * (c * ((K : ℝ) / (2 * 128 ^ 5))) =
      601 * (K : ℝ) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ 1202 * 128 ^ 5 / c * (K : ℝ) := by positivity
  have hK2 : 0 ≤ (K : ℝ) ^ 2 := by positivity
  calc (K : ℝ) ^ 2 ≤ 601 * (K : ℝ) ^ 2 := by linarith
    _ = 1202 * 128 ^ 5 / c * (K : ℝ) * (c * ((K : ℝ) / (2 * 128 ^ 5))) := hexp.symm
    _ ≤ 1202 * 128 ^ 5 / c * (K : ℝ) * (c * D) := mul_le_mul_of_nonneg_left hcD' hnn

end HeavyStructure

/-- **Total ordinary-batch charge in a phase** (Section 3.5, lines 919–920): if the number of
ordinary batches at each level `1 ≤ j ≤ H + 1` is at most `1202 b^5 K / c`, their total charge
`∑_j N_j w_j` is at most `2 · (1202 b^5 / c) · C_w K^3`. -/
theorem ordinary_batches_charge_le {Cw c : ℝ} (hCw : 0 ≤ Cw) (hc : 0 < c) (K H : ℕ)
    (N : ℕ → ℝ) (hN : ∀ j ∈ Icc 1 (H + 1), N j ≤ ordCountConst c * K) :
    ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j ≤ 2 * ordCountConst c * Cw * (K : ℝ) ^ 3 :=
  sum_mul_trialW_le_of_le hCw (by unfold ordCountConst; positivity) K H N hN

/-! ## Part 3: Certificates and private prices -/

section Certificates

/-- Along a nonincreasing nonnegative sequence, every step with `Φ (t + 1) ≤ q Φ t` contributes a
factor `q`: `Φ T ≤ Φ 0 · q^{#drops before T}`. -/
lemma le_mul_pow_card_drops {Φ : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) :
    ∀ T : ℕ, (∀ t < T, Φ (t + 1) ≤ Φ t) →
      Φ T ≤ Φ 0 * q ^ ((range T).filter (fun t => Φ (t + 1) ≤ q * Φ t)).card
  | 0, _ => by simp
  | T + 1, hmono => by
      have ih := le_mul_pow_card_drops hq0 T (fun t ht => hmono t (Nat.lt_succ_of_lt ht))
      rw [range_add_one, filter_insert]
      by_cases hdrop : Φ (T + 1) ≤ q * Φ T
      · simp only [hdrop, ↓reduceIte]
        rw [card_insert_of_notMem (by simp), pow_succ]
        calc Φ (T + 1) ≤ q * Φ T := hdrop
          _ ≤ q * (Φ 0 * q ^ ((range T).filter (fun t => Φ (t + 1) ≤ q * Φ t)).card) :=
              mul_le_mul_of_nonneg_left ih hq0
          _ = _ := by ring
      · simp only [hdrop, ↓reduceIte]
        exact le_trans (hmono T (Nat.lt_succ_self T)) ih

/-- **Certificate potential drops** (Section 3.5, lines 922–925). Let `Φ_0 ≥ Φ_1 ≥ ⋯ ≥ Φ_T ≥ 1`
with `Φ_0 ≤ (2K)^{C_Φ K}` and `K ≥ 2`. Then the number of steps with `Φ_{t+1} ≤ K^{-1/2} Φ_t` is at
most `4 C_Φ K`. -/
theorem certificate_drops_card_le {K : ℕ} (hK : 2 ≤ K) {CΦ : ℝ} (hCΦ : 0 ≤ CΦ)
    {Φ : ℕ → ℝ} {T : ℕ} (hmono : ∀ t < T, Φ (t + 1) ≤ Φ t) (hlow : 1 ≤ Φ T)
    (hstart : Φ 0 ≤ (2 * (K : ℝ)) ^ (CΦ * K)) :
    (((range T).filter (fun t => Φ (t + 1) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * Φ t)).card : ℝ) ≤
      4 * CΦ * K := by
  set m := ((range T).filter (fun t => Φ (t + 1) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * Φ t)).card
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hq0 : (0 : ℝ) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hKpos.le _
  have hchain := le_mul_pow_card_drops hq0 T hmono
  have hΦ0pos : 0 < Φ 0 := by
    have hq_pow_nonneg : 0 ≤ ((K : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := pow_nonneg hq0 m
    by_contra hneg
    push Not at hneg
    have : Φ 0 * ((K : ℝ) ^ (-(1 / 2 : ℝ))) ^ m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hq_pow_nonneg
    linarith
  have hprod_pos : 0 < Φ 0 * ((K : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by linarith
  -- Take logarithms of `1 ≤ Φ_0 K^{-m/2}`.
  have hlog0 : 0 ≤ Real.log (Φ 0 * ((K : ℝ) ^ (-(1 / 2 : ℝ))) ^ m) :=
    Real.log_nonneg (le_trans hlow hchain)
  have hqpos : 0 < (K : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hKpos _
  rw [Real.log_mul hΦ0pos.ne' (pow_pos hqpos m).ne', Real.log_pow,
    Real.log_rpow hKpos] at hlog0
  have hlogΦ0 : Real.log (Φ 0) ≤ CΦ * K * Real.log (2 * (K : ℝ)) := by
    have := Real.log_le_log hΦ0pos hstart
    rwa [Real.log_rpow (by positivity)] at this
  have hlog2K : Real.log (2 * (K : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
    rw [← Real.log_rpow hKpos]
    refine Real.log_le_log (by positivity) ?_
    rw [show (K : ℝ) ^ (2 : ℝ) = (K : ℝ) * (K : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    nlinarith
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hCK : 0 ≤ CΦ * K := by positivity
  have h1 : (m : ℝ) * (1 / 2) * Real.log (K : ℝ) ≤ CΦ * K * (2 * Real.log (K : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog2K hCK
    linarith
  have h2 : ((m : ℝ) - 4 * CΦ * K) * Real.log (K : ℝ) ≤ 0 := by linarith
  have h3 : (m : ℝ) - 4 * CΦ * K ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos hpos hlogK
    linarith
  linarith

/-- **Certificate charge** (Section 3.5, line 925): each factor-`K^{1/2}` decrease costs at most
`w_1 = C_w K^2`, so the total certificate charge in a phase is at most `4 C_Φ C_w K^3`. -/
theorem certificate_charge_le {K : ℕ} (hK : 2 ≤ K) {CΦ Cw : ℝ} (hCΦ : 0 ≤ CΦ) (hCw : 0 ≤ Cw)
    {Φ : ℕ → ℝ} {T : ℕ} (hmono : ∀ t < T, Φ (t + 1) ≤ Φ t) (hlow : 1 ≤ Φ T)
    (hstart : Φ 0 ≤ (2 * (K : ℝ)) ^ (CΦ * K)) :
    (((range T).filter (fun t => Φ (t + 1) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * Φ t)).card : ℝ) *
        trialW Cw K 1 ≤ 4 * CΦ * Cw * (K : ℝ) ^ 3 := by
  have h := certificate_drops_card_le hK hCΦ hmono hlow hstart
  rw [trialW_one]
  have hnn : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
  calc _ ≤ (4 * CΦ * K) * (Cw * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h hnn
    _ = 4 * CΦ * Cw * (K : ℝ) ^ 3 := by ring

end Certificates

section PrivatePrices

variable {Buyer Title : Type*} [Fintype Buyer] [Fintype Title] [DecidableEq Buyer]
  [DecidableEq Title]

omit [Fintype Title] in
lemma titleDeg_le_card (G : BipOpenGraph Buyer Title) (l : Title) :
    G.titleDeg l ≤ Fintype.card Buyer := by
  unfold BipOpenGraph.titleDeg BipOpenGraph.readers
  exact le_trans (card_filter_le _ _) (by rw [card_univ])

/-- **Private-price payments at one level** (Section 3.5, lines 927–933). Along a shrinking chain
on `K` buyers and `K` titles, let `m` private-price batches occur at increasing steps `τ 0 < τ 1 < ⋯`,
each deleting reciprocal-degree weight at least `1/8` (Lemma D.1) from titles of degree at least
`d`, `1 ≤ d ≤ K`. Then `m ≤ 8 K (2 + log (K / d))`. -/
theorem private_payment_count_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K d m : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K) (hBuyer : Fintype.card Buyer = K)
    (hTitle : Fintype.card Title = K) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ k < m, B k ⊆ (G (τ k)).edges \ (G (τ k + 1)).edges)
    (hheavy : ∀ k < m, ∀ e ∈ B k, d ≤ (G (τ k)).titleDeg e.2)
    (hwt : ∀ k < m, (1 : ℝ) / 8 ≤ ∑ e ∈ B k, (G (τ k)).edgeWeight e) :
    (m : ℝ) ≤ 8 * K * (2 + Real.log ((K : ℝ) / (d : ℝ))) := by
  let G' : ℕ → BipOpenGraph Buyer Title := fun k => G (τ k)
  have hsub' : ∀ k < m, (G' (k + 1)).edges ⊆ (G' k).edges :=
    fun k _ => hG.edges_subset (hτ.monotone (Nat.le_succ k))
  have hB' : ∀ k < m, B k ⊆ (G' k).edges \ (G' (k + 1)).edges := by
    intro k hk e he
    have h := hB k hk he
    rw [mem_sdiff] at h ⊢
    refine ⟨h.1, fun h2 => h.2 ?_⟩
    exact hG.edges_subset (Nat.succ_le_of_lt (hτ (Nat.lt_succ_self k))) h2
  have hK' : ∀ l : Title, (G' 0).titleDeg l ≤ K := fun l => hBuyer ▸ titleDeg_le_card _ l
  have hmain := BipOpenGraph.private_payment_batches_bound hd G' hsub' hK' B hB' hheavy hwt
  have hharm := harmonic_Icc_le_one_add_log hd hdK
  rw [hTitle] at hmain
  have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have := mul_le_mul_of_nonneg_left hharm hKr
  have h2 : (K : ℝ) * (1 + ∑ r ∈ Icc d K, (1 : ℝ) / (r : ℝ)) ≤
      (K : ℝ) * (2 + Real.log ((K : ℝ) / (d : ℝ))) := by nlinarith
  linarith

/-- Numerical bound `log (2 T_j) ≤ 1 + 25 j` (since `log 2 < 1` and `5 log 128 = 35 log 2 < 25`). -/
lemma log_two_mul_scaleT_le (j : ℕ) :
    Real.log (2 * (scaleT j : ℝ)) ≤ 1 + 25 * (j : ℝ) := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hT : (scaleT j : ℝ) = (2 : ℝ) ^ (35 * j) := by
    unfold scaleT
    push_cast
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]
    ring_nf
  rw [hT, ← pow_succ', Real.log_pow]
  push_cast
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

/-- **Private-price payments at level `j`** (Section 3.5, lines 932–933): if the cutoff satisfies
`d ≥ K / (2 T_j)` (true for `d = d_j` at a dense level when `T_j ≤ K`, and for `d = d_H` at the
bottom level `j = H + 1`), there are at most `200 K (1 + j) = O(K (1 + j))` such batches. -/
theorem private_payment_count_le_level {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K d m j : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K) (hBuyer : Fintype.card Buyer = K)
    (hTitle : Fintype.card Title = K) (hdj : (K : ℝ) / (2 * (scaleT j : ℝ)) ≤ d)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (B : ℕ → Finset (Buyer × Title))
    (hB : ∀ k < m, B k ⊆ (G (τ k)).edges \ (G (τ k + 1)).edges)
    (hheavy : ∀ k < m, ∀ e ∈ B k, d ≤ (G (τ k)).titleDeg e.2)
    (hwt : ∀ k < m, (1 : ℝ) / 8 ≤ ∑ e ∈ B k, (G (τ k)).edgeWeight e) :
    (m : ℝ) ≤ 200 * K * (1 + (j : ℝ)) := by
  have hmain := private_payment_count_le hG hd hdK hBuyer hTitle τ hτ B hB hheavy hwt
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast le_trans hd hdK
  have hTpos : (0 : ℝ) < (scaleT j : ℝ) := by exact_mod_cast scaleT_pos j
  have hratio : (K : ℝ) / (d : ℝ) ≤ 2 * (scaleT j : ℝ) := by
    rw [div_le_iff₀ hdpos]
    rw [div_le_iff₀ (by positivity)] at hdj
    linarith
  have hlog : Real.log ((K : ℝ) / (d : ℝ)) ≤ 1 + 25 * (j : ℝ) :=
    le_trans (Real.log_le_log (by positivity) hratio) (log_two_mul_scaleT_le j)
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := hKpos.le
  have h2 : 8 * (K : ℝ) * (2 + Real.log ((K : ℝ) / (d : ℝ))) ≤ 8 * K * (3 + 25 * (j : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2 + Real.log ((K : ℝ) / (d : ℝ)) ≤
      3 + 25 * (j : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * K)
    linarith
  nlinarith

end PrivatePrices

/-- **Total private-price charge in a phase** (Section 3.5, line 933): if at most `200 K (1 + j)`
private-price batches occur at each level `1 ≤ j ≤ H + 1`, their total charge is at most
`800 C_w K^3`. -/
theorem private_payment_charge_le {Cw : ℝ} (hCw : 0 ≤ Cw) (K H : ℕ) (N : ℕ → ℝ)
    (hN : ∀ j ∈ Icc 1 (H + 1), N j ≤ 200 * K * (1 + (j : ℝ))) :
    ∑ j ∈ Icc 1 (H + 1), N j * trialW Cw K j ≤ 800 * Cw * (K : ℝ) ^ 3 := by
  have := sum_mul_trialW_le_of_le_one_add hCw (C := 200) (by norm_num) K H N hN
  linarith

/-! ## Part 4: Stopping events -/

section Crossings

lemma pred_of_le_of_succ {P : ℕ → Prop} (hP : ∀ t, P t → P (t + 1)) {s t : ℕ} (hst : s ≤ t)
    (hs : P s) : P t := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact hP _ ih

/-- A property that stays true once it holds switches on at most once. -/
lemma card_switch_on_le_one (P : ℕ → Prop) [DecidablePred P] (hP : ∀ t, P t → P (t + 1))
    (T : ℕ) : ((range T).filter (fun t => ¬ P t ∧ P (t + 1))).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter, mem_range] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hb.2.1 (pred_of_le_of_succ hP (Nat.succ_le_of_lt h) ha.2.2)
  · exact ha.2.1 (pred_of_le_of_succ hP (Nat.succ_le_of_lt h) hb.2.2)

/-- If each of the members of a finite family has a property that stays true once it holds, the
steps at which some member switches it on number at most the size of the family. -/
lemma card_some_switch_on_le {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop)
    [∀ x, DecidablePred (P x)] (hP : ∀ x t, P x t → P x (t + 1)) (T : ℕ) :
    ((range T).filter (fun t => ∃ x, ¬ P x t ∧ P x (t + 1))).card ≤ Fintype.card ι := by
  classical
  calc ((range T).filter (fun t => ∃ x, ¬ P x t ∧ P x (t + 1))).card
      ≤ (univ.biUnion (fun x => (range T).filter (fun t => ¬ P x t ∧ P x (t + 1)))).card := by
        refine card_le_card (fun t ht => ?_)
        rw [mem_filter] at ht
        obtain ⟨x, hx⟩ := ht.2
        exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨ht.1, hx⟩⟩
    _ ≤ ∑ x, ((range T).filter (fun t => ¬ P x t ∧ P x (t + 1))).card := card_biUnion_le
    _ ≤ ∑ _x : ι, 1 := sum_le_sum (fun x _ => card_switch_on_le_one (P x) (hP x) T)
    _ = Fintype.card ι := by simp

/-- Steps at which a nondecreasing `ℕ`-valued quantity strictly increases number at most its total
increase. -/
lemma card_increase_steps_add_le (f : ℕ → ℕ) (hf : ∀ t, f t ≤ f (t + 1)) :
    ∀ T : ℕ, ((range T).filter (fun t => f t < f (t + 1))).card + f 0 ≤ f T
  | 0 => by simp
  | T + 1 => by
      have ih := card_increase_steps_add_le f hf T
      rw [range_add_one, filter_insert]
      by_cases hinc : f T < f (T + 1)
      · simp only [hinc, ↓reduceIte]
        rw [card_insert_of_notMem (by simp)]
        omega
      · simp only [hinc, ↓reduceIte]
        have := hf T
        omega

lemma card_filter_le_card_filter_of_imp {s : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ t ∈ s, p t → q t) : (s.filter p).card ≤ (s.filter q).card :=
  card_le_card (monotone_filter_right s h)

end Crossings

section Components

variable {V : Type*} [Finite V]

omit [Finite V] in
lemma map_ofLE_surjective {H' H : SimpleGraph V} (h : H' ≤ H) :
    Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h)) := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
  exact ⟨H'.connectedComponentMk v, by rw [SimpleGraph.ConnectedComponent.map_mk]; rfl⟩

/-- Deleting edges cannot merge components. -/
lemma card_cc_le_of_le {H' H : SimpleGraph V} (h : H' ≤ H) :
    Nat.card H.ConnectedComponent ≤ Nat.card H'.ConnectedComponent :=
  Nat.card_le_card_of_surjective _ (map_ofLE_surjective h)

/-- Each split strictly increases the number of components. -/
lemma card_cc_lt_of_split {H' H : SimpleGraph V} (h : H' ≤ H) {u v : V}
    (huv : H.Reachable u v) (hnot : ¬ H'.Reachable u v) :
    Nat.card H.ConnectedComponent < Nat.card H'.ConnectedComponent := by
  by_contra hle
  push Not at hle
  have hbij := (map_ofLE_surjective h).bijective_of_nat_card_le hle
  apply hnot
  apply SimpleGraph.ConnectedComponent.exact
  apply hbij.1
  rw [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
  exact SimpleGraph.ConnectedComponent.sound huv

lemma card_cc_le_card (H : SimpleGraph V) : Nat.card H.ConnectedComponent ≤ Nat.card V := by
  refine Nat.card_le_card_of_surjective H.connectedComponentMk ?_
  intro c
  exact SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c

lemma one_le_card_cc [Nonempty V] (H : SimpleGraph V) : 1 ≤ Nat.card H.ConnectedComponent := by
  have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
  exact Nat.card_pos

end Components

section StoppingEvents

variable {Buyer Title : Type*} [Fintype Buyer] [Fintype Title] [DecidableEq Buyer]
  [DecidableEq Title]

/-- **Titles losing heaviness** (Section 3.5, line 936): at a fixed cutoff, each title loses
heaviness at most once, so at most `|Title|` steps see a title lose heaviness. -/
theorem title_heaviness_losses_card_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    (d T : ℕ) :
    ((range T).filter (fun t => ∃ l, d ≤ (G t).titleDeg l ∧ (G (t + 1)).titleDeg l < d)).card ≤
      Fintype.card Title := by
  refine le_trans (card_filter_le_card_filter_of_imp ?_)
    (card_some_switch_on_le (fun l t => (G t).titleDeg l < d)
      (fun l t h => lt_of_le_of_lt (titleDeg_le_of_subset (hG t) l) h) T)
  rintro t _ ⟨l, h1, h2⟩
  exact ⟨l, not_lt.mpr h1, h2⟩

/-- **Buyers reaching heavy degree one or losing their last heavy edge** (lines 936–937): each
buyer's heavy degree falls to at most one at most once and to zero at most once, so at most
`2 |Buyer|` steps see such an event. -/
theorem buyer_heavy_events_card_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    (d T : ℕ) :
    ((range T).filter (fun t => ∃ i,
        (1 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i ≤ 1) ∨
        (0 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i = 0))).card ≤
      2 * Fintype.card Buyer := by
  have hmono : ∀ (k : ℕ) (i : Buyer) (t : ℕ), heavyDeg (G t) d i ≤ k →
      heavyDeg (G (t + 1)) d i ≤ k :=
    fun k i t h => le_trans (heavyDeg_le_of_subset (hG t) d i) h
  have h1 := card_some_switch_on_le (fun i t => heavyDeg (G t) d i ≤ 1)
    (fun i t h => hmono 1 i t h) T
  have h0 := card_some_switch_on_le (fun i t => heavyDeg (G t) d i ≤ 0)
    (fun i t h => hmono 0 i t h) T
  calc _ ≤ ((range T).filter
          (fun t => ∃ i, ¬ heavyDeg (G t) d i ≤ 1 ∧ heavyDeg (G (t + 1)) d i ≤ 1) ∪
        (range T).filter
          (fun t => ∃ i, ¬ heavyDeg (G t) d i ≤ 0 ∧ heavyDeg (G (t + 1)) d i ≤ 0)).card := by
        refine card_le_card (fun t ht => ?_)
        rw [mem_filter] at ht
        obtain ⟨i, hi⟩ := ht.2
        rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨ht.1, i, by omega, hb⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ht.1, i, by omega, by omega⟩)
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 * Fintype.card Buyer := by omega

/-- Each buyer crosses the retention threshold `θ` (from more than `θ` heavy neighbors to at most
`θ`) at most once (lines 941–942). -/
theorem buyer_threshold_crossings_card_le {G : ℕ → BipOpenGraph Buyer Title}
    (hG : IsShrinking G) (d θ T : ℕ) :
    ((range T).filter (fun t => ∃ i, θ < heavyDeg (G t) d i ∧
        heavyDeg (G (t + 1)) d i ≤ θ)).card ≤ Fintype.card Buyer := by
  refine le_trans (card_filter_le_card_filter_of_imp ?_)
    (card_some_switch_on_le (fun i t => heavyDeg (G t) d i ≤ θ)
      (fun i t h => le_trans (heavyDeg_le_of_subset (hG t) d i) h) T)
  rintro t _ ⟨i, h1, h2⟩
  exact ⟨i, not_le.mpr h1, h2⟩

omit [Fintype Buyer] [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] in
/-- **Edge threshold** (line 942): the edge count crosses from above `N = 500 A_j` to at most `N` at
most once. -/
theorem edge_threshold_crossing_card_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    (N : ℝ) (T : ℕ) :
    ((range T).filter (fun t => N < ((G t).numEdges : ℝ) ∧
        ((G (t + 1)).numEdges : ℝ) ≤ N)).card ≤ 1 := by
  refine le_trans (card_filter_le_card_filter_of_imp ?_)
    (card_switch_on_le_one (fun t => ((G t).numEdges : ℝ) ≤ N) ?_ T)
  · rintro t _ ⟨h1, h2⟩
    exact ⟨not_le.mpr h1, h2⟩
  · intro t h
    have h1 : (G (t + 1)).numEdges ≤ (G t).numEdges := card_le_card (hG t)
    have h2 : ((G (t + 1)).numEdges : ℝ) ≤ (G t).numEdges := by exact_mod_cast h1
    linarith

open Classical in
/-- **Heavy component splits** (lines 938–940). Keep all `2K` vertices and make departed vertices
isolated. Deleting heavy edges can only split components, every change of the component structure
strictly increases the number of components, and that number stays between `1` and `2K`. Hence
at most `2K - 1` steps change the heavy components. -/
theorem heavy_component_splits_card_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K : ℕ} (hK : 1 ≤ K) (hBuyer : Fintype.card Buyer = K) (hTitle : Fintype.card Title = K)
    (d T : ℕ) :
    ((range T).filter (fun t => ∃ u v, (heavyGraph (G t) d).Reachable u v ∧
        ¬ (heavyGraph (G (t + 1)) d).Reachable u v)).card ≤ 2 * K - 1 := by
  let f : ℕ → ℕ := fun t => Nat.card (heavyGraph (G t) d).ConnectedComponent
  have hf : ∀ t, f t ≤ f (t + 1) := fun t => card_cc_le_of_le (heavyGraph_mono (hG t) d)
  have hsub : (range T).filter (fun t => ∃ u v, (heavyGraph (G t) d).Reachable u v ∧
        ¬ (heavyGraph (G (t + 1)) d).Reachable u v) ⊆
      (range T).filter (fun t => f t < f (t + 1)) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    obtain ⟨u, v, h1, h2⟩ := ht.2
    exact ⟨ht.1, card_cc_lt_of_split (heavyGraph_mono (hG t) d) h1 h2⟩
  have hinc := card_increase_steps_add_le f hf T
  have hV : Nat.card (Buyer ⊕ Title) = 2 * K := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hBuyer, hTitle]
    ring
  have hfT : f T ≤ 2 * K := le_trans (card_cc_le_card _) hV.le
  have hne : Nonempty (Buyer ⊕ Title) := by
    have : 0 < Fintype.card Buyer := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp this
    exact ⟨Sum.inl i⟩
  have hf0 : 1 ≤ f 0 := one_le_card_cc _
  have := card_le_card hsub
  omega

open Classical in
/-- A component that loses retained status either splits or loses its last buyer above the
threshold `θ` (lines 940–942). -/
theorem retained_losses_subset {G : ℕ → BipOpenGraph Buyer Title} (d θ T : ℕ) :
    (range T).filter (fun t => ∃ v, IsRetainedComp (G t) d θ v ∧
        ¬ IsRetainedComp (G (t + 1)) d θ v) ⊆
      (range T).filter (fun t => ∃ u v, (heavyGraph (G t) d).Reachable u v ∧
          ¬ (heavyGraph (G (t + 1)) d).Reachable u v) ∪
        (range T).filter (fun t => ∃ i, θ < heavyDeg (G t) d i ∧
          heavyDeg (G (t + 1)) d i ≤ θ) := by
  intro t ht
  rw [mem_filter] at ht
  obtain ⟨v, ⟨i, hreach, hθ⟩, hnot⟩ := ht.2
  by_cases hr : (heavyGraph (G (t + 1)) d).Reachable v (Sum.inl i)
  · refine mem_union_right _ (mem_filter.mpr ⟨ht.1, i, hθ, ?_⟩)
    by_contra hgt
    push Not at hgt
    exact hnot ⟨i, hr, hgt⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨ht.1, v, Sum.inl i, hreach, hr⟩)

open Classical in
/-- **Retained components losing status without a split** (lines 940–942): at most `|Buyer|`
steps, since each buyer crosses the threshold `θ` at most once. -/
theorem retained_losses_without_split_card_le {G : ℕ → BipOpenGraph Buyer Title}
    (hG : IsShrinking G) (d θ T : ℕ) :
    ((range T).filter (fun t => (∃ v, IsRetainedComp (G t) d θ v ∧
        ¬ IsRetainedComp (G (t + 1)) d θ v) ∧
        ¬ ∃ u v, (heavyGraph (G t) d).Reachable u v ∧
          ¬ (heavyGraph (G (t + 1)) d).Reachable u v)).card ≤ Fintype.card Buyer := by
  refine le_trans (card_le_card ?_) (buyer_threshold_crossings_card_le hG d θ T)
  intro t ht
  rw [mem_filter] at ht
  have h := retained_losses_subset (G := G) d θ T (mem_filter.mpr ⟨ht.1, ht.2.1⟩)
  rcases mem_union.mp h with h1 | h2
  · exact absurd (mem_filter.mp h1).2 ht.2.2
  · exact h2

/-- Local stopping events at one level with cutoff `d`, retention threshold `θ` and edge threshold
`N` (Sections 3.2(a) and 3.5, lines 935–943): a title loses heaviness, a buyer's heavy degree
falls to one or to zero, the heavy components change, a component loses retained status, or the
graph crosses its edge threshold. -/
def IsLevelStop (G : ℕ → BipOpenGraph Buyer Title) (d θ : ℕ) (N : ℝ) (t : ℕ) : Prop :=
  (∃ l, d ≤ (G t).titleDeg l ∧ (G (t + 1)).titleDeg l < d) ∨
  (∃ i, (1 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i ≤ 1) ∨
      (0 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i = 0)) ∨
  (∃ u v, (heavyGraph (G t) d).Reachable u v ∧ ¬ (heavyGraph (G (t + 1)) d).Reachable u v) ∨
  (∃ v, IsRetainedComp (G t) d θ v ∧ ¬ IsRetainedComp (G (t + 1)) d θ v) ∨
  (N < ((G t).numEdges : ℝ) ∧ ((G (t + 1)).numEdges : ℝ) ≤ N)

open Classical in
/-- **Local stopping events at one level** (lines 935–943): along a shrinking chain on `K` buyers
and `K` titles, at most `K + 2K + (2K - 1) + K + 1 = 6K` steps carry a local stopping event at a
fixed level. -/
theorem level_stops_card_le {G : ℕ → BipOpenGraph Buyer Title} (hG : IsShrinking G)
    {K : ℕ} (hK : 1 ≤ K) (hBuyer : Fintype.card Buyer = K) (hTitle : Fintype.card Title = K)
    (d θ : ℕ) (N : ℝ) (T : ℕ) :
    ((range T).filter (IsLevelStop G d θ N)).card ≤ 6 * K := by
  set A1 := (range T).filter (fun t => ∃ l, d ≤ (G t).titleDeg l ∧ (G (t + 1)).titleDeg l < d)
  set A2 := (range T).filter (fun t => ∃ i,
        (1 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i ≤ 1) ∨
        (0 < heavyDeg (G t) d i ∧ heavyDeg (G (t + 1)) d i = 0))
  set A3 := (range T).filter (fun t => ∃ u v, (heavyGraph (G t) d).Reachable u v ∧
        ¬ (heavyGraph (G (t + 1)) d).Reachable u v)
  set A4 := (range T).filter (fun t => ∃ i, θ < heavyDeg (G t) d i ∧
        heavyDeg (G (t + 1)) d i ≤ θ)
  set A5 := (range T).filter (fun t => N < ((G t).numEdges : ℝ) ∧
        ((G (t + 1)).numEdges : ℝ) ≤ N)
  have h1 : A1.card ≤ K := hTitle ▸ title_heaviness_losses_card_le hG d T
  have h2 : A2.card ≤ 2 * K := hBuyer ▸ buyer_heavy_events_card_le hG d T
  have h3 : A3.card ≤ 2 * K - 1 := heavy_component_splits_card_le hG hK hBuyer hTitle d T
  have h4 : A4.card ≤ K := hBuyer ▸ buyer_threshold_crossings_card_le hG d θ T
  have h5 : A5.card ≤ 1 := edge_threshold_crossing_card_le hG N T
  have hsub : (range T).filter (IsLevelStop G d θ N) ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htT, hstop⟩ := ht
    rcases hstop with h | h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨htT, h⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨htT, h⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨htT, h⟩)))
    · have hr := retained_losses_subset (G := G) d θ T (mem_filter.mpr ⟨htT, h⟩)
      rcases mem_union.mp hr with hr3 | hr4
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hr3))
      · exact mem_union_left _ (mem_union_right _ hr4)
    · exact mem_union_right _ (mem_filter.mpr ⟨htT, h⟩)
  have hu : (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5).card ≤
      A1.card + A2.card + A3.card + A4.card + A5.card := by
    have e1 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
    have e2 := card_union_le (A1 ∪ A2 ∪ A3) A4
    have e3 := card_union_le (A1 ∪ A2) A3
    have e4 := card_union_le A1 A2
    omega
  have := card_le_card hsub
  omega

end StoppingEvents

/-- Telescoping over disjoint loss intervals: if `a 0 ≤ b 0 ≤ a 1 ≤ b 1 ≤ ⋯` and each interval
`[a k, b k]` loses at least `A` from a nonincreasing nonnegative quantity `e`, then `m A ≤ e 0`. -/
theorem cumulative_loss_intervals_mul_le {e : ℕ → ℝ} (hmono : ∀ t, e (t + 1) ≤ e t)
    (hnn : ∀ t, 0 ≤ e t) {a b : ℕ → ℕ} {m : ℕ} (hab : ∀ k < m, a k ≤ b k)
    (hba : ∀ k, k + 1 < m → b k ≤ a (k + 1)) {A : ℝ}
    (hloss : ∀ k < m, A ≤ e (a k) - e (b k)) :
    (m : ℝ) * A ≤ e 0 := by
  have hanti : Antitone e := antitone_nat_of_succ_le hmono
  have key : ∀ k, k < m → e (b k) + ((k : ℝ) + 1) * A ≤ e (a 0) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have := hloss 0 hk
        simp only [Nat.cast_zero, zero_add, one_mul]
        linarith
    | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hl := hloss (k + 1) hk
        have hab' : e (a (k + 1)) ≤ e (b k) := hanti (hba k hk)
        push_cast
        linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simpa using hnn 0
  · have := key (m - 1) (by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at this
    have h0 : e (a 0) ≤ e 0 := hanti (Nat.zero_le _)
    linarith [hnn (b (m - 1))]

/-- **Cumulative-loss stops** (Section 3.5, lines 944–946): the verified stops for cumulative loss
at one level consume disjoint intervals of at least `A_H = K^2 / T_H` lost incidences out of at most
`K^2`, so there are at most `T_H` of them. -/
theorem cumulative_loss_stops_le {e : ℕ → ℝ} (hmono : ∀ t, e (t + 1) ≤ e t)
    (hnn : ∀ t, 0 ≤ e t) {K H : ℕ} (hK : 1 ≤ K) (he0 : e 0 ≤ (K : ℝ) ^ 2)
    {a b : ℕ → ℕ} {m : ℕ} (hab : ∀ k < m, a k ≤ b k)
    (hba : ∀ k, k + 1 < m → b k ≤ a (k + 1))
    (hloss : ∀ k < m, budgetA K H ≤ e (a k) - e (b k)) :
    (m : ℝ) ≤ (scaleT H : ℝ) := by
  have h := cumulative_loss_intervals_mul_le hmono hnn hab hba hloss
  unfold budgetA at h
  have hT : (0 : ℝ) < (scaleT H : ℝ) := by exact_mod_cast scaleT_pos H
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    positivity
  have h2 : (m : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (scaleT H : ℝ) := by
    have := le_trans h he0
    rw [mul_div_assoc'] at this
    rw [div_le_iff₀ hT] at this
    linarith
  nlinarith

/-- **Genuine divisions along a phase** (line 947): the continuing population strictly shrinks at
each genuine division and stays positive, so a phase of entrance size `K` has at most `K - 1`
divisions, and together with the completion at most `K` such events. -/
theorem phase_divisions_add_one_le {k : ℕ → ℕ} {m K : ℕ} (hk0 : k 0 ≤ K)
    (hdec : ∀ r < m, k (r + 1) < k r) (hpos : 1 ≤ k m) : m + 1 ≤ K := by
  have key : ∀ r, r ≤ m → k r + r ≤ k 0 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have := ih (by omega)
        have := hdec r (by omega)
        omega
  have := key m le_rfl
  omega

/-- The division and completion charges along a phase total at most `K w_1 = C_w K^3`. -/
theorem phase_divisions_charge_le {Cw : ℝ} (hCw : 0 ≤ Cw) {k : ℕ → ℕ} {m K : ℕ}
    (hk0 : k 0 ≤ K) (hdec : ∀ r < m, k (r + 1) < k r) (hpos : 1 ≤ k m) :
    ((m + 1 : ℕ) : ℝ) * trialW Cw K 1 ≤ Cw * (K : ℝ) ^ 3 := by
  have h := phase_divisions_add_one_le hk0 hdec hpos
  have hr : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
  rw [trialW_one]
  calc ((m + 1 : ℕ) : ℝ) * (Cw * (K : ℝ) ^ 2) ≤ (K : ℝ) * (Cw * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
    _ = Cw * (K : ℝ) ^ 3 := by ring

/-- `(K + 1) w_1 ≤ 2 C_w K^3` for `K ≥ 1` (line 948). -/
lemma succ_mul_trialW_one_le {Cw : ℝ} (hCw : 0 ≤ Cw) {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) + 1) * trialW Cw K 1 ≤ 2 * Cw * (K : ℝ) ^ 3 := by
  rw [trialW_one]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (K : ℝ) + 1 ≤ 2 * K := by linarith
  have h0 : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
  calc ((K : ℝ) + 1) * (Cw * (K : ℝ) ^ 2) ≤ (2 * K) * (Cw * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 h0
    _ = 2 * Cw * (K : ℝ) ^ 3 := by ring

/-- **Cumulative-loss charge** (lines 944–946): `∑_{j=1}^{H+1} T_H w_j ≤ 2 C_w K^2 T_H`, which is at
most `2 C_w K^3` when `T_H ≤ K`. -/
theorem cumulative_loss_charge_le {Cw : ℝ} (hCw : 0 ≤ Cw) (K H TH : ℕ) :
    ∑ j ∈ Icc 1 (H + 1), (TH : ℝ) * trialW Cw K j ≤ 2 * Cw * (K : ℝ) ^ 2 * TH ∧
      (TH ≤ K → 2 * Cw * (K : ℝ) ^ 2 * TH ≤ 2 * Cw * (K : ℝ) ^ 3) := by
  constructor
  · rw [← mul_sum]
    have h := mul_le_mul_of_nonneg_left (sum_trialW_le hCw K H) (Nat.cast_nonneg (α := ℝ) TH)
    linarith
  · intro hTH
    have hr : (TH : ℝ) ≤ K := by exact_mod_cast hTH
    have h0 : 0 ≤ 2 * Cw * (K : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hr h0
    linarith

/-! ### The number of dense levels and the last scale `T_H` -/

private lemma log_128_pos : (0 : ℝ) < Real.log 128 := Real.log_pos (by norm_num)

/-- `b^H ≥ log (2K)` for every `K ≥ 1`, since `H ≥ log_b log (2K)`. -/
theorem log_two_mul_le_pow_levelsH {K : ℕ} (hK : 1 ≤ K) :
    Real.log (2 * (K : ℝ)) ≤ (128 : ℝ) ^ levelsH K := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL : 0 < Real.log (2 * (K : ℝ)) := Real.log_pos (by linarith)
  set x := Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 with hx
  have hpowx : (128 : ℝ) ^ x = Real.log (2 * (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num), hx, mul_div_cancel₀ _ log_128_pos.ne',
      Real.exp_log hL]
  have hle : x ≤ (levelsH K : ℝ) := by
    unfold levelsH
    calc x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      _ ≤ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  calc Real.log (2 * (K : ℝ)) = (128 : ℝ) ^ x := hpowx.symm
    _ ≤ (128 : ℝ) ^ (levelsH K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = (128 : ℝ) ^ levelsH K := Real.rpow_natCast _ _

/-- `b^H ≤ b log (2K)` for every `K ≥ 2`. -/
theorem pow_levelsH_le {K : ℕ} (hK : 2 ≤ K) :
    (128 : ℝ) ^ levelsH K ≤ 128 * Real.log (2 * (K : ℝ)) := by
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL1 : 1 < Real.log (2 * (K : ℝ)) := by
    have h4 : Real.log 4 ≤ Real.log (2 * (K : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hL : 0 < Real.log (2 * (K : ℝ)) := by linarith
  set x := Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 with hx
  have hx0 : 0 ≤ x := div_nonneg (Real.log_nonneg hL1.le) log_128_pos.le
  have hpowx : (128 : ℝ) ^ x = Real.log (2 * (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num), hx, mul_div_cancel₀ _ log_128_pos.ne',
      Real.exp_log hL]
  have hle : (levelsH K : ℝ) ≤ x + 1 := by
    unfold levelsH
    rcases le_total 1 ⌈x⌉₊ with h | h
    · rw [max_eq_right h]
      exact (Nat.ceil_lt_add_one hx0).le
    · rw [max_eq_left h]
      push_cast
      linarith
  calc (128 : ℝ) ^ levelsH K = (128 : ℝ) ^ (levelsH K : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (128 : ℝ) ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = 128 * Real.log (2 * (K : ℝ)) := by
        rw [Real.rpow_add (by norm_num), hpowx, Real.rpow_one]; ring

/-- `T_H = b^{5H} ≤ b^5 log^5 (2K)` for every `K ≥ 2`. -/
theorem scaleT_levelsH_le {K : ℕ} (hK : 2 ≤ K) :
    (scaleT (levelsH K) : ℝ) ≤ 128 ^ 5 * Real.log (2 * (K : ℝ)) ^ 5 := by
  have h := pow_levelsH_le hK
  have h0 : (0 : ℝ) ≤ (128 : ℝ) ^ levelsH K := by positivity
  have hT : (scaleT (levelsH K) : ℝ) = ((128 : ℝ) ^ levelsH K) ^ 5 := by
    unfold scaleT; push_cast; rw [← pow_mul, mul_comm]
  rw [hT]
  calc ((128 : ℝ) ^ levelsH K) ^ 5 ≤ (128 * Real.log (2 * (K : ℝ))) ^ 5 :=
        pow_le_pow_left₀ h0 h 5
    _ = 128 ^ 5 * Real.log (2 * (K : ℝ)) ^ 5 := by ring

/-- There is a population cutoff above which `T_H ≤ b^5 log^5 (2K) ≤ K`. -/
theorem exists_scaleT_levelsH_le : ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    128 ^ 5 * Real.log (2 * (K : ℝ)) ^ 5 ≤ (K : ℝ) ∧ scaleT (levelsH K) ≤ K := by
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound
    (show (0 : ℝ) < 1 / (2 * 128 ^ 5) by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max 2 ⌈X⌉₊, le_max_left _ _, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hXK : X ≤ 2 * (K : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hK
    linarith
  have hb := hX (2 * (K : ℝ)) hXK
  have hL : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at hb
  have hmain : 128 ^ 5 * Real.log (2 * (K : ℝ)) ^ 5 ≤ (K : ℝ) := by
    have : 128 ^ 5 * Real.log (2 * (K : ℝ)) ^ 5 ≤ 128 ^ 5 * (1 / (2 * 128 ^ 5) * (2 * (K : ℝ))) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    calc _ ≤ _ := this
      _ = (K : ℝ) := by field_simp
  refine ⟨hmain, ?_⟩
  have := le_trans (scaleT_levelsH_le hK2) hmain
  exact_mod_cast this

/-- **Total stopping charge in a phase** (lines 935–949). If at each level `1 ≤ j ≤ H + 1` at most
`6K` steps carry a local stopping event and at most `T_H` cumulative-loss stops occur, with
`T_H ≤ K`, then the total stopping charge is at most `14 C_w K^3`. -/
theorem stopping_charge_le {Cw : ℝ} (hCw : 0 ≤ Cw) {K H TH : ℕ} (hTH : TH ≤ K)
    (Nstop Nloss : ℕ → ℝ) (hstop : ∀ j ∈ Icc 1 (H + 1), Nstop j ≤ 6 * K)
    (hloss : ∀ j ∈ Icc 1 (H + 1), Nloss j ≤ TH) :
    ∑ j ∈ Icc 1 (H + 1), (Nstop j + Nloss j) * trialW Cw K j ≤ 14 * Cw * (K : ℝ) ^ 3 := by
  have hTHr : (TH : ℝ) ≤ (K : ℝ) := by exact_mod_cast hTH
  have h := sum_mul_trialW_le_of_le hCw (C := 7) (by norm_num) K H (fun j => Nstop j + Nloss j)
    (fun j hj => by have := hstop j hj; have := hloss j hj; linarith)
  linarith

/-! ## Part 5: The sparse bottom -/

/-- **Degree halvings** (Section 3.5, line 951): a nonincreasing degree starting at most `K` can be
at least halved from a positive value at most `⌊log_2 K⌋ + 1` times. -/
theorem halvings_card_le {D : ℕ → ℕ} (hmono : ∀ t, D (t + 1) ≤ D t) {K : ℕ} (hD0 : D 0 ≤ K)
    (T : ℕ) :
    ((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card ≤ Nat.log 2 K + 1 := by
  have inv : ∀ T : ℕ,
      D T * 2 ^ ((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card ≤ D 0 ∧
      (((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card = 0 ∨
        2 ^ (((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card - 1) ≤ D 0) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
        obtain ⟨ih1, ih2⟩ := ih
        rw [range_add_one, filter_insert]
        by_cases hh : 1 ≤ D T ∧ 2 * D (T + 1) ≤ D T
        · simp only [hh, and_self, ↓reduceIte]
          rw [card_insert_of_notMem (by simp)]
          set c := ((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card
          refine ⟨?_, Or.inr ?_⟩
          · calc D (T + 1) * 2 ^ (c + 1) = (2 * D (T + 1)) * 2 ^ c := by ring
              _ ≤ D T * 2 ^ c := Nat.mul_le_mul_right _ hh.2
              _ ≤ D 0 := ih1
          · simp only [Nat.add_sub_cancel]
            calc 2 ^ c = 1 * 2 ^ c := (one_mul _).symm
              _ ≤ D T * 2 ^ c := Nat.mul_le_mul_right _ hh.1
              _ ≤ D 0 := ih1
        · simp only [hh, ↓reduceIte]
          refine ⟨le_trans (Nat.mul_le_mul_right _ (hmono T)) ih1, ih2⟩
  obtain ⟨_, h2⟩ := inv T
  rcases h2 with h0 | hpow
  · omega
  · have hK0 : 2 ^ (((range T).filter (fun t => 1 ≤ D t ∧ 2 * D (t + 1) ≤ D t)).card - 1) ≤ K :=
      le_trans hpow hD0
    have := Nat.le_log_of_pow_le (by norm_num) hK0
    omega

/-- `⌊log_2 K⌋ + 1 ≤ log (2K) / log 2 ≤ 2 log (2K)` for `K ≥ 1`. -/
theorem nat_log_two_add_one_le {K : ℕ} (hK : 1 ≤ K) :
    ((Nat.log 2 K : ℕ) : ℝ) + 1 ≤ 2 * Real.log (2 * (K : ℝ)) := by
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hpow : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by exact_mod_cast hpow
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog : ((Nat.log 2 K : ℕ) : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (by positivity) hpowr
    rwa [Real.log_pow] at this
  have h2K : Real.log (2 * (K : ℝ)) = Real.log 2 + Real.log (K : ℝ) :=
    Real.log_mul (by norm_num) hKpos.ne'
  have hn : (0 : ℝ) ≤ ((Nat.log 2 K : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Total halvings** over all titles along a shrinking chain on `K` buyers and `K` titles: at most
`K (⌊log_2 K⌋ + 1)`. -/
theorem title_halvings_total_le {Buyer Title : Type*} [Fintype Buyer] [Fintype Title]
    [DecidableEq Buyer] [DecidableEq Title] {G : ℕ → BipOpenGraph Buyer Title}
    (hG : IsShrinking G) {K : ℕ} (hBuyer : Fintype.card Buyer = K)
    (hTitle : Fintype.card Title = K) (T : ℕ) :
    ∑ l : Title, ((range T).filter (fun t => 1 ≤ (G t).titleDeg l ∧
        2 * (G (t + 1)).titleDeg l ≤ (G t).titleDeg l)).card ≤ K * (Nat.log 2 K + 1) := by
  calc _ ≤ ∑ _l : Title, (Nat.log 2 K + 1) := by
        refine sum_le_sum (fun l _ => ?_)
        exact halvings_card_le (D := fun t => (G t).titleDeg l)
          (fun t => titleDeg_le_of_subset (hG t) l) (hBuyer ▸ titleDeg_le_card _ l) T
    _ = K * (Nat.log 2 K + 1) := by simp [hTitle]

/-- Steps that remove at least `δ > 0` from a nonincreasing quantity: `#steps · δ ≤ e 0 - e T`. -/
theorem card_big_drops_mul_le {e : ℕ → ℝ} (hmono : ∀ t, e (t + 1) ≤ e t) (δ : ℝ) :
    ∀ T : ℕ, (((range T).filter (fun t => δ ≤ e t - e (t + 1))).card : ℝ) * δ ≤ e 0 - e T
  | 0 => by simp
  | T + 1 => by
      have ih := card_big_drops_mul_le hmono δ T
      rw [range_add_one, filter_insert]
      by_cases hbig : δ ≤ e T - e (T + 1)
      · simp only [hbig, ↓reduceIte]
        rw [card_insert_of_notMem (by simp)]
        push_cast
        linarith
      · simp only [hbig, ↓reduceIte]
        linarith [hmono T]

/-- `A_j ≤ K m_j`, since `m_j = ⌈K / T_j⌉ ≥ K / T_j`. -/
theorem budgetA_le_mul_stockM (K j : ℕ) : budgetA K j ≤ (K : ℝ) * (stockM K j : ℝ) := by
  unfold budgetA stockM
  have hT := scaleT_pos j
  have hTr : (0 : ℝ) < (scaleT j : ℝ) := by exact_mod_cast hT
  have hnat : K ≤ scaleT j * ((K + scaleT j - 1) / scaleT j) := by
    have h1 := Nat.div_add_mod (K + scaleT j - 1) (scaleT j)
    have h2 := Nat.mod_lt (K + scaleT j - 1) hT
    omega
  have hreal : (K : ℝ) ≤ (scaleT j : ℝ) * (((K + scaleT j - 1) / scaleT j : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_iff₀ hTr]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

/-- **Sparse batches with `Δ ≥ m_H`** (lines 953–955): each deletes at least `c_s m_H` edges out of
at most `500 A_H ≤ 500 K m_H`, so there are at most `500 K / c_s` of them. -/
theorem sparse_large_batches_card_le {e : ℕ → ℝ} (hmono : ∀ t, e (t + 1) ≤ e t)
    (hnn : ∀ t, 0 ≤ e t) {K H : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc : 0 < c)
    (he0 : e 0 ≤ 500 * budgetA K H) (T : ℕ) :
    (((range T).filter (fun t => c * (stockM K H : ℝ) ≤ e t - e (t + 1))).card : ℝ) ≤
      500 * K / c := by
  have h := card_big_drops_mul_le hmono (c * (stockM K H : ℝ)) T
  have hm : (1 : ℝ) ≤ (stockM K H : ℝ) := by
    have hT := scaleT_pos H
    have : 1 ≤ stockM K H := by
      unfold stockM
      exact (Nat.one_le_div_iff hT).mpr (by omega)
    exact_mod_cast this
  have hA := budgetA_le_mul_stockM K H
  have hcm : 0 < c * (stockM K H : ℝ) := mul_pos hc (by linarith)
  have hle : (((range T).filter (fun t => c * (stockM K H : ℝ) ≤ e t - e (t + 1))).card : ℝ) *
      (c * (stockM K H : ℝ)) ≤ 500 * K / c * (c * (stockM K H : ℝ)) := by
    have : 500 * (K : ℝ) / c * (c * (stockM K H : ℝ)) = 500 * (K * (stockM K H : ℝ)) := by
      field_simp
    rw [this]
    linarith [hnn T]
  exact le_of_mul_le_mul_right hle hcm

/-- The largest buyer degree is at least the average `e / K` (used in lines 955–956). -/
theorem exists_numEdges_le_card_mul_buyerDeg {Buyer Title : Type*} [Fintype Buyer]
    [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] [Nonempty Buyer]
    (G : BipOpenGraph Buyer Title) :
    ∃ i : Buyer, G.numEdges ≤ Fintype.card Buyer * G.buyerDeg i := by
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset Buyer) G.buyerDeg univ_nonempty
  refine ⟨i, ?_⟩
  rw [← G.sum_buyerDeg]
  calc ∑ i' : Buyer, G.buyerDeg i' ≤ ∑ _i' : Buyer, G.buyerDeg i :=
        sum_le_sum (fun i' _ => hi i' (mem_univ _))
    _ = Fintype.card Buyer * G.buyerDeg i := by simp

/-- Along a nonincreasing nonnegative sequence, every step in a set `Q` with `e (t + 1) ≤ q e t`
contributes a factor `q`. -/
lemma le_mul_pow_card_filter {e : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ t, Q t → e (t + 1) ≤ q * e t) (hmono : ∀ t, e (t + 1) ≤ e t) :
    ∀ T : ℕ, e T ≤ e 0 * q ^ ((range T).filter Q).card
  | 0 => by simp
  | T + 1 => by
      have ih := le_mul_pow_card_filter hq0 Q hQ hmono T
      rw [range_add_one, filter_insert]
      by_cases hq : Q T
      · simp only [hq, ↓reduceIte]
        rw [card_insert_of_notMem (by simp), pow_succ]
        calc e (T + 1) ≤ q * e T := hQ T hq
          _ ≤ q * (e 0 * q ^ ((range T).filter Q).card) := mul_le_mul_of_nonneg_left ih hq0
          _ = _ := by ring
      · simp only [hq, ↓reduceIte]
        exact le_trans (hmono T) ih

/-- **Sparse batches with `Δ < m_H`** (lines 955–957): each such batch on a nonempty graph removes at
least `c e / K` edges, i.e. `e (t + 1) ≤ (1 - c / K) e t` with `e t ≥ 1`. Starting from at most
`K^2` edges, at most `1 + 2 K log (2K) / c = O(K log (2K))` such batches occur. -/
theorem sparse_small_batches_card_le {e : ℕ → ℝ} (hmono : ∀ t, e (t + 1) ≤ e t) {K : ℕ}
    (hK : 2 ≤ K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (he0 : e 0 ≤ (K : ℝ) ^ 2) (T : ℕ) :
    (((range T).filter (fun t => 1 ≤ e t ∧ e (t + 1) ≤ (1 - c / K) * e t)).card : ℝ) ≤
      1 + 2 * K * Real.log (2 * (K : ℝ)) / c := by
  classical
  set S := (range T).filter (fun t => 1 ≤ e t ∧ e (t + 1) ≤ (1 - c / K) * e t) with hS
  have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hcK : c / K ≤ 1 / 2 := by
    rw [div_le_iff₀ hKpos]; linarith
  have hcK0 : 0 < c / K := div_pos hc0 hKpos
  set q := 1 - c / K with hq
  have hq0 : 0 < q := by linarith
  have hL : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty, Nat.cast_zero]
    positivity
  · set tm := S.max' hne
    have htm : tm ∈ S := S.max'_mem hne
    rw [hS, mem_filter, mem_range] at htm
    -- Steps of `S` before `tm` are exactly `S.erase tm`.
    have hbefore : (range tm).filter (fun t => 1 ≤ e t ∧ e (t + 1) ≤ q * e t) = S.erase tm := by
      ext t
      simp only [mem_filter, mem_range, mem_erase, hS]
      constructor
      · rintro ⟨htlt, hP⟩
        exact ⟨by omega, by omega, hP⟩
      · rintro ⟨hne', htT, hP⟩
        refine ⟨?_, hP⟩
        have : t ≤ tm := S.le_max' t (by rw [hS, mem_filter, mem_range]; exact ⟨htT, hP⟩)
        omega
    have hcardS : (S.erase tm).card = S.card - 1 := card_erase_of_mem (S.max'_mem hne)
    have hchain := le_mul_pow_card_filter hq0.le (fun t => 1 ≤ e t ∧ e (t + 1) ≤ q * e t)
      (fun t h => h.2) hmono tm
    rw [hbefore, hcardS] at hchain
    have h1 : 1 ≤ e 0 * q ^ (S.card - 1) := le_trans htm.2.1 hchain
    have he0pos : 0 < e 0 := by
      by_contra h
      push Not at h
      have : e 0 * q ^ (S.card - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hq0.le _)
      linarith
    -- `q ≤ exp (- c / K)`.
    have hqexp : q ≤ Real.exp (-(c / K)) := by
      have := Real.add_one_le_exp (-(c / K)); rw [hq]; linarith
    have h2 : 1 ≤ e 0 * Real.exp (-(c / K)) ^ (S.card - 1) :=
      le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqexp _) he0pos.le)
    rw [← Real.exp_nat_mul] at h2
    have h3 : 0 ≤ Real.log (e 0) + ((S.card - 1 : ℕ) : ℝ) * (-(c / K)) := by
      have := Real.log_nonneg h2
      rwa [Real.log_mul he0pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hloge0 : Real.log (e 0) ≤ 2 * Real.log (2 * (K : ℝ)) := by
      have := Real.log_le_log he0pos he0
      rw [Real.log_pow] at this
      have hKK : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
        Real.log_le_log hKpos (by linarith)
      push_cast at this
      linarith
    have h4 : ((S.card - 1 : ℕ) : ℝ) * (c / K) ≤ 2 * Real.log (2 * (K : ℝ)) := by linarith
    have h5 : ((S.card - 1 : ℕ) : ℝ) ≤ 2 * K * Real.log (2 * (K : ℝ)) / c := by
      rw [le_div_iff₀ hc0]
      have := mul_le_mul_of_nonneg_left h4 hKpos.le
      field_simp at this ⊢
      linarith
    have h6 : (S.card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) + 1 := by
      have : S.card ≤ (S.card - 1) + 1 := by omega
      exact_mod_cast this
    linarith

/-- A sparse batch that removes at least `c Δ` edges, where the largest buyer degree satisfies
`e ≤ K Δ`, contracts the edge count: `e' ≤ (1 - c / K) e` (lines 955–956). -/
lemma small_batch_contracts {e e' Δ c : ℝ} {K : ℕ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    (hdel : c * Δ ≤ e - e') (hΔ : e ≤ K * Δ) : e' ≤ (1 - c / K) * e := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hce : c * e ≤ c * Δ * K := by
    have := mul_le_mul_of_nonneg_left hΔ hc
    linarith
  have : c / K * e ≤ c * Δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    exact hce
  linarith

/-- `log (2K) / b^{3H} ≤ 1` for `K ≥ 1`, since `b^{3H} ≥ b^H ≥ log (2K)` (line 958). -/
lemma log_two_mul_div_pow_le_one {K : ℕ} (hK : 1 ≤ K) :
    Real.log (2 * (K : ℝ)) / (128 : ℝ) ^ (3 * levelsH K) ≤ 1 := by
  have h1 := log_two_mul_le_pow_levelsH hK
  have h2 : (128 : ℝ) ^ levelsH K ≤ (128 : ℝ) ^ (3 * levelsH K) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_one (by positivity)]
  linarith

/-- **Total sparse charge in a phase** (lines 950–958). With `N_half ≤ K (⌊log_2 K⌋ + 1)` degree
halvings, `N_big ≤ 500 K / c` batches with `Δ ≥ m_H` and `N_small ≤ 1 + 2K log (2K) / c` batches
with `Δ < m_H`, each charged `w_{H+1} = C_w K^2 / b^{3H}`, the total sparse charge is at most
`(3 + 502 / c) C_w K^3`, because `log (2K) ≤ b^H ≤ b^{3H}`. -/
theorem sparse_charge_le {Cw c : ℝ} (hCw : 0 ≤ Cw) (hc : 0 < c) {K : ℕ} (hK : 1 ≤ K)
    (Nhalf Nbig Nsmall : ℝ) (hhalf : Nhalf ≤ K * (((Nat.log 2 K : ℕ) : ℝ) + 1))
    (hbig : Nbig ≤ 500 * K / c) (hsmall : Nsmall ≤ 1 + 2 * K * Real.log (2 * (K : ℝ)) / c) :
    (Nhalf + Nbig + Nsmall) * trialW Cw K (levelsH K + 1) ≤ (3 + 502 / c) * Cw * (K : ℝ) ^ 3 := by
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set L := Real.log (2 * (K : ℝ)) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set P := (128 : ℝ) ^ (3 * levelsH K) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hLP : L ≤ P := by
    have h1 := log_two_mul_le_pow_levelsH hK
    have h2 : (128 : ℝ) ^ levelsH K ≤ P := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hw : trialW Cw K (levelsH K + 1) = Cw * (K : ℝ) ^ 2 / P := by
    simp [trialW, hP]
  rw [hw]
  have hnat := nat_log_two_add_one_le hK
  have hsum : Nhalf + Nbig + Nsmall ≤ K * (2 * L + 1 + 2 * L / c + 500 / c) := by
    have e1 : (K : ℝ) * (((Nat.log 2 K : ℕ) : ℝ) + 1) ≤ K * (2 * L) :=
      mul_le_mul_of_nonneg_left hnat (by linarith)
    have e2 : (1 : ℝ) ≤ K := hKr
    have e3 : 500 * (K : ℝ) / c = K * (500 / c) := by ring
    have e4 : 2 * (K : ℝ) * L / c = K * (2 * L / c) := by ring
    nlinarith
  have hbound : 2 * L + 1 + 2 * L / c + 500 / c ≤ (3 + 502 / c) * P := by
    have hLc : 2 * L / c ≤ 2 * P / c := div_le_div_of_nonneg_right (by linarith) hc.le
    have h500 : 500 / c ≤ 500 * P / c := div_le_div_of_nonneg_right (by nlinarith) hc.le
    have : (3 + 502 / c) * P = 3 * P + 2 * P / c + 500 * P / c := by ring
    nlinarith
  have hPpos : 0 < P := by linarith
  have hKCw : 0 ≤ Cw * (K : ℝ) ^ 2 / P := by positivity
  have hsum_nn : 0 ≤ (K : ℝ) * (2 * L + 1 + 2 * L / c + 500 / c) := by positivity
  calc (Nhalf + Nbig + Nsmall) * (Cw * (K : ℝ) ^ 2 / P)
      ≤ ((K : ℝ) * (2 * L + 1 + 2 * L / c + 500 / c)) * (Cw * (K : ℝ) ^ 2 / P) :=
        mul_le_mul_of_nonneg_right hsum hKCw
    _ ≤ ((K : ℝ) * ((3 + 502 / c) * P)) * (Cw * (K : ℝ) ^ 2 / P) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by linarith)) hKCw
    _ = (3 + 502 / c) * Cw * (K : ℝ) ^ 3 := by field_simp

/-! ### The work of one phase -/

/-- Explicit per-phase constant: ordinary batches, certificates, private prices, stopping events
(local stops and cumulative loss), divisions and the completion, and the sparse bottom. -/
noncomputable def phaseConst (Cw c_ord CΦ c_sp : ℝ) : ℝ :=
  2 * ordCountConst c_ord * Cw + 4 * CΦ * Cw + 800 * Cw + 14 * Cw + Cw + (3 + 502 / c_sp) * Cw

/-- The verified events of one phase of entrance size `K` (Section 3.5, lines 880–958), counted per
level `1 ≤ j ≤ H + 1`, with the bounds established in Parts 2–5. -/
structure PhaseLedger (c_ord CΦ c_sp : ℝ) (K : ℕ) where
  /-- Ordinary batches at level `j` (`ordinary_batches_count_le`). -/
  ord : ℕ → ℝ
  /-- Private-price batches at level `j` (`private_payment_count_le_level`). -/
  priv : ℕ → ℝ
  /-- Steps with a local stopping event at level `j` (`level_stops_card_le`). -/
  stop : ℕ → ℝ
  /-- Cumulative-loss stops at level `j` (`cumulative_loss_stops_le`). -/
  loss : ℕ → ℝ
  /-- Factor-`K^{1/2}` certificate decreases (`certificate_drops_card_le`). -/
  cert : ℝ
  /-- Genuine divisions and the completion (`phase_divisions_add_one_le`). -/
  div : ℝ
  /-- Degree halvings at the sparse bottom (`title_halvings_total_le`). -/
  half : ℝ
  /-- Sparse batches with `Δ ≥ m_H` (`sparse_large_batches_card_le`). -/
  big : ℝ
  /-- Sparse batches with `Δ < m_H` (`sparse_small_batches_card_le`). -/
  small : ℝ
  ord_le : ∀ j ∈ Icc 1 (levelsH K + 1), ord j ≤ ordCountConst c_ord * K
  priv_le : ∀ j ∈ Icc 1 (levelsH K + 1), priv j ≤ 200 * K * (1 + (j : ℝ))
  stop_le : ∀ j ∈ Icc 1 (levelsH K + 1), stop j ≤ 6 * K
  loss_le : ∀ j ∈ Icc 1 (levelsH K + 1), loss j ≤ scaleT (levelsH K)
  cert_le : cert ≤ 4 * CΦ * K
  div_le : div ≤ K
  half_le : half ≤ K * (((Nat.log 2 K : ℕ) : ℝ) + 1)
  big_le : big ≤ 500 * K / c_sp
  small_le : small ≤ 1 + 2 * K * Real.log (2 * (K : ℝ)) / c_sp

/-- The total charge of a phase: level-`j` events pay `w_j`, certificate decreases, divisions and
the completion pay `w_1`, and sparse events pay `w_{H+1}`. -/
noncomputable def PhaseLedger.charge {c_ord CΦ c_sp : ℝ} {K : ℕ} (Cw : ℝ)
    (L : PhaseLedger c_ord CΦ c_sp K) : ℝ :=
  ∑ j ∈ Icc 1 (levelsH K + 1), (L.ord j + L.priv j + L.stop j + L.loss j) * trialW Cw K j +
    (L.cert + L.div) * trialW Cw K 1 + (L.half + L.big + L.small) * trialW Cw K (levelsH K + 1)

/-- **The work of one phase is `O(K^3)`** (Section 3.5, line 960): when `T_H ≤ K`, the total charge
of a phase is at most `phaseConst · K^3`. -/
theorem PhaseLedger.charge_le {Cw c_ord CΦ c_sp : ℝ} (hCw : 0 ≤ Cw) (hc_ord : 0 < c_ord)
    (hc_sp : 0 < c_sp) {K : ℕ} (hK : 1 ≤ K) (hTH : scaleT (levelsH K) ≤ K)
    (L : PhaseLedger c_ord CΦ c_sp K) :
    L.charge Cw ≤ phaseConst Cw c_ord CΦ c_sp * (K : ℝ) ^ 3 := by
  unfold PhaseLedger.charge phaseConst
  have hsplit : ∑ j ∈ Icc 1 (levelsH K + 1),
      (L.ord j + L.priv j + L.stop j + L.loss j) * trialW Cw K j =
      ∑ j ∈ Icc 1 (levelsH K + 1), L.ord j * trialW Cw K j +
        ∑ j ∈ Icc 1 (levelsH K + 1), L.priv j * trialW Cw K j +
        ∑ j ∈ Icc 1 (levelsH K + 1), (L.stop j + L.loss j) * trialW Cw K j := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  have h1 := ordinary_batches_charge_le hCw hc_ord K (levelsH K) L.ord L.ord_le
  have h2 := private_payment_charge_le hCw K (levelsH K) L.priv L.priv_le
  have h3 := stopping_charge_le hCw hTH L.stop L.loss L.stop_le L.loss_le
  have h4 : (L.cert + L.div) * trialW Cw K 1 ≤ (4 * CΦ * Cw + Cw) * (K : ℝ) ^ 3 := by
    rw [trialW_one]
    have hsum : L.cert + L.div ≤ 4 * CΦ * K + K := by linarith [L.cert_le, L.div_le]
    have h0 : 0 ≤ Cw * (K : ℝ) ^ 2 := by positivity
    calc (L.cert + L.div) * (Cw * (K : ℝ) ^ 2) ≤ (4 * CΦ * K + K) * (Cw * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum h0
      _ = (4 * CΦ * Cw + Cw) * (K : ℝ) ^ 3 := by ring
  have h5 := sparse_charge_le hCw hc_sp hK L.half L.big L.small L.half_le L.big_le L.small_le
  linarith

/-! ## Part 6: Summing phases, small populations, and the division tree -/

section AbstractSums

/-- If any two of the sizes `k p ≤ N` in a finite family differ by a factor of at least two, then
`∑ k^2 ≤ (4/3) N^2`: sorted in decreasing order, the `r`-th size is at most `N / 2^r`. -/
theorem sum_sq_le_of_pairwise_halving {ι : Type*} [DecidableEq ι] (k : ι → ℕ) :
    ∀ (P : Finset ι) (N : ℝ), (∀ p ∈ P, (k p : ℝ) ≤ N) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * k p ≤ k q ∨ 2 * k q ≤ k p) →
      ∑ p ∈ P, ((k p : ℝ)) ^ 2 ≤ 4 / 3 * N ^ 2 := by
  intro P
  induction P using Finset.induction_on_max_value (f := k) with
  | empty =>
      intro N _ _
      simp only [sum_empty]
      positivity
  | insert a P haP hmax ih =>
      intro N hN hhalf
      have hkaN : (k a : ℝ) ≤ N := hN a (mem_insert_self a P)
      have hsmall : ∀ x ∈ P, 2 * k x ≤ k a := by
        intro x hx
        have hxa : x ≠ a := fun h => haP (h ▸ hx)
        rcases hhalf x (mem_insert_of_mem hx) a (mem_insert_self a P) hxa with h | h
        · exact h
        · have := hmax x hx
          omega
      have hrest := ih ((k a : ℝ) / 2)
        (fun x hx => by
          have := hsmall x hx
          have : (2 : ℝ) * (k x : ℝ) ≤ (k a : ℝ) := by exact_mod_cast this
          linarith)
        (fun p hp q hq hpq => hhalf p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) hpq)
      rw [sum_insert haP]
      have hka0 : (0 : ℝ) ≤ (k a : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **Successive phase sizes halve** (Section 3.5, lines 960–962): if a buyer's successive phase
entrance sizes satisfy `2 K_{r+1} ≤ K_r` and `K_0 ≤ n`, then `2^r K_r ≤ n`. -/
theorem phase_sizes_halve {Ks : ℕ → ℕ} {n : ℕ} (h0 : Ks 0 ≤ n)
    (hstep : ∀ r, 2 * Ks (r + 1) ≤ Ks r) : ∀ r, 2 ^ r * Ks r ≤ n := by
  intro r
  induction r with
  | zero => simpa using h0
  | succ r ih =>
      calc 2 ^ (r + 1) * Ks (r + 1) = 2 ^ r * (2 * Ks (r + 1)) := by ring
        _ ≤ 2 ^ r * Ks r := Nat.mul_le_mul_left _ (hstep r)
        _ ≤ n := ih

/-- **Summing the phases** (Section 3.5, lines 959–963), per-buyer form. Let phases `p ∈ P` have
entrant sets `S p ⊆ Fin n`, such that any two distinct phases sharing a buyer differ in size by a
factor of at least two (a buyer's successive phases at least halve). Then
`∑_P |P|^3 = ∑_i ∑_{P ∋ i} |P|^2 ≤ n · (4/3) n^2 = (4/3) n^3`. -/
theorem sum_phase_cubes_le {n : ℕ} {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (S : ι → Finset (Fin n))
    (hhalf : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (S p ∩ S q).Nonempty →
      2 * (S p).card ≤ (S q).card ∨ 2 * (S q).card ≤ (S p).card) :
    ∑ p ∈ P, ((S p).card : ℝ) ^ 3 ≤ 4 / 3 * (n : ℝ) ^ 3 := by
  classical
  have hswap : ∑ p ∈ P, ((S p).card : ℝ) ^ 3 =
      ∑ i : Fin n, ∑ p ∈ P.filter (fun p => i ∈ S p), ((S p).card : ℝ) ^ 2 := by
    calc ∑ p ∈ P, ((S p).card : ℝ) ^ 3
        = ∑ p ∈ P, ∑ i : Fin n, if i ∈ S p then ((S p).card : ℝ) ^ 2 else 0 := by
          refine sum_congr rfl (fun p _ => ?_)
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
          ring
      _ = ∑ i : Fin n, ∑ p ∈ P, if i ∈ S p then ((S p).card : ℝ) ^ 2 else 0 := sum_comm
      _ = ∑ i : Fin n, ∑ p ∈ P.filter (fun p => i ∈ S p), ((S p).card : ℝ) ^ 2 := by
          refine sum_congr rfl (fun i _ => ?_)
          rw [sum_filter]
  rw [hswap]
  calc ∑ i : Fin n, ∑ p ∈ P.filter (fun p => i ∈ S p), ((S p).card : ℝ) ^ 2
      ≤ ∑ _i : Fin n, 4 / 3 * (n : ℝ) ^ 2 := by
        refine sum_le_sum (fun i _ => ?_)
        refine sum_sq_le_of_pairwise_halving (fun p => (S p).card) _ (n : ℝ) ?_ ?_
        · intro p _
          have := card_le_univ (S p)
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        · intro p hp q hq hpq
          rw [mem_filter] at hp hq
          exact hhalf p hp.1 q hq.1 hpq ⟨i, mem_inter.mpr ⟨hp.2, hq.2⟩⟩
    _ = 4 / 3 * (n : ℝ) ^ 3 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Small populations** (Section 3.5, line 981): pairwise disjoint nonempty buyer sets in
`Fin n` number at most `n`. -/
theorem card_le_of_pairwise_disjoint_nonempty {n : ℕ} {ι : Type*} (Q : Finset ι)
    (S : ι → Finset (Fin n)) (hne : ∀ q ∈ Q, (S q).Nonempty)
    (hdisj : (Q : Set ι).PairwiseDisjoint S) : Q.card ≤ n := by
  classical
  calc Q.card = ∑ _q ∈ Q, 1 := by simp
    _ ≤ ∑ q ∈ Q, (S q).card := sum_le_sum (fun q hq => (hne q hq).card_pos)
    _ = (Q.biUnion S).card := (card_biUnion hdisj).symm
    _ ≤ n := by
        have := card_le_univ (Q.biUnion S)
        rwa [Fintype.card_fin] at this

/-- **Cubic split inequality** (Section 3.5, lines 986–989). For child sizes `u_1, …, u_m` with
`∑ u_l ≤ u`, `M = max_l u_l` and `s = u - M`,
`∑ u_l^3 ≤ (∑ u_l) M^2 ≤ u (u - s)^2`, `u^3 - u (u - s)^2 = 2 u^2 s - u s^2`, and
`u^3 - ∑ u_l^3 ≥ u^2 s`. -/
theorem cubic_split_inequality {m : ℕ} (u : ℕ) (us : Fin m → ℕ) (hsum : ∑ l, us l ≤ u)
    {M s : ℕ} (hM : M = univ.sup us) (hs : s = u - M) :
    ∑ l, us l ^ 3 ≤ (∑ l, us l) * M ^ 2 ∧
    (∑ l, us l) * M ^ 2 ≤ u * (u - s) ^ 2 ∧
    ((u : ℤ) ^ 3 - u * ((u : ℤ) - s) ^ 2 = 2 * u ^ 2 * s - u * s ^ 2) ∧
    u ^ 2 * s + ∑ l, us l ^ 3 ≤ u ^ 3 := by
  have hle : ∀ l, us l ≤ M := fun l => hM ▸ le_sup (mem_univ l)
  have hMu : M ≤ u := by
    rw [hM]
    exact Finset.sup_le (fun l _ => le_trans (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_univ l)) hsum)
  have h1 : ∑ l, us l ^ 3 ≤ (∑ l, us l) * M ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum (fun l _ => ?_)
    calc us l ^ 3 = us l * us l ^ 2 := by ring
      _ ≤ us l * M ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hle l) 2)
  have hus : u - s = M := by omega
  have h2 : (∑ l, us l) * M ^ 2 ≤ u * (u - s) ^ 2 := by
    rw [hus]; exact Nat.mul_le_mul_right _ hsum
  refine ⟨h1, h2, by ring, ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', u = M + s' := ⟨u - M, by omega⟩
  have hs' : s = s' := by omega
  subst hs'
  have hid : (M + s) ^ 3 = (M + s) ^ 2 * s + (M + s) * M ^ 2 + (M + s) * M * s := by ring
  have h2' : (∑ l, us l) * M ^ 2 ≤ (M + s) * M ^ 2 := Nat.mul_le_mul_right _ hsum
  nlinarith [Nat.zero_le ((M + s) * M * s)]

end AbstractSums

/-- A finite division tree. Each node carries its population `S` (the buyers present at that
call) and its `m` positive children. -/
inductive DivTree (β : Type) : Type
  | node (S : Finset β) (m : ℕ) (kids : Fin m → DivTree β)

namespace DivTree

variable {β : Type}

/-- The population at the root. -/
def pop : DivTree β → Finset β
  | node S _ _ => S

/-- The population size `u` at the root. -/
def size (t : DivTree β) : ℕ := t.pop.card

/-- The size `max_l u_l` of the largest child (zero at a leaf). -/
def maxKid : DivTree β → ℕ
  | node _ _ kids => univ.sup (fun i => (kids i).size)

/-- The number `s = u - max_l u_l` of buyers outside the largest child. -/
def outside (t : DivTree β) : ℕ := t.size - t.maxKid

/-- All nodes of the tree, in preorder (one entry per node). -/
def nodes : DivTree β → List (DivTree β)
  | node S m kids => node S m kids :: (List.ofFn (fun i => nodes (kids i))).flatten

/-- Well-formed division trees: children are nonempty, pairwise disjoint, contained in the parent's
population, and every proper split leaves at least one buyer outside each child (`s ≥ 1`). -/
inductive WF : DivTree β → Prop
  | intro {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β} :
      (∀ i, (kids i).pop ⊆ S) →
      (∀ i, (kids i).pop.Nonempty) →
      (∀ i j, i ≠ j → Disjoint (kids i).pop (kids j).pop) →
      (∀ i, (kids i).size < S.card) →
      (∀ i, WF (kids i)) →
      WF (DivTree.node S m kids)

/-- The phase-structured cost fold. A subtree in a phase of entrance size `K` pays its node charge
`fnd`; a child of size greater than `K/2` continues the phase; every other child of size at least
`K0` starts a new phase and pays the phase charge `fph`; every other child below the cutoff `K0` is
the root of a maximal small subtree and pays `fsm`. -/
def phaseFold {M : Type} [AddCommMonoid M] (K0 : ℕ) (fph fsm fnd : DivTree β → M) :
    ℕ → DivTree β → M
  | K, node S m kids => fnd (node S m kids) + ∑ i : Fin m,
      if K < 2 * (kids i).size then phaseFold K0 fph fsm fnd K (kids i)
      else if K0 ≤ (kids i).size then
        fph (kids i) + phaseFold K0 fph fsm fnd (kids i).size (kids i)
      else fsm (kids i)

lemma nodes_node (S : Finset β) (m : ℕ) (kids : Fin m → DivTree β) :
    (node S m kids).nodes = node S m kids :: (List.ofFn (fun i => (kids i).nodes)).flatten := by
  rw [nodes]

lemma phaseFold_node {M : Type} [AddCommMonoid M] (K0 K : ℕ) (fph fsm fnd : DivTree β → M)
    (S : Finset β) (m : ℕ) (kids : Fin m → DivTree β) :
    phaseFold K0 fph fsm fnd K (node S m kids) = fnd (node S m kids) + ∑ i : Fin m,
      (if K < 2 * (kids i).size then phaseFold K0 fph fsm fnd K (kids i)
      else if K0 ≤ (kids i).size then
        fph (kids i) + phaseFold K0 fph fsm fnd (kids i).size (kids i)
      else fsm (kids i)) := by
  rw [phaseFold]

lemma mem_nodes_self (t : DivTree β) : t ∈ t.nodes := by
  cases t with
  | node S m kids => rw [nodes_node]; exact List.mem_cons_self

lemma mem_nodes_of_mem_kid {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β} (i : Fin m)
    {v : DivTree β} (hv : v ∈ (kids i).nodes) : v ∈ (node S m kids).nodes := by
  rw [nodes_node]
  exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨(kids i).nodes, List.mem_ofFn.mpr ⟨i, rfl⟩, hv⟩)

lemma kid_mem_nodes {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β} (i : Fin m) :
    kids i ∈ (node S m kids).nodes :=
  mem_nodes_of_mem_kid i (mem_nodes_self _)

lemma sum_map_nodes_node {M : Type} [AddCommMonoid M] (f : DivTree β → M) (S : Finset β)
    (m : ℕ) (kids : Fin m → DivTree β) :
    ((node S m kids).nodes.map f).sum = f (node S m kids) + ∑ i, ((kids i).nodes.map f).sum := by
  rw [nodes_node, List.map_cons, List.sum_cons, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.map_ofFn, List.sum_ofFn]
  rfl

lemma WF.kid {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β} (h : (node S m kids).WF)
    (i : Fin m) : (kids i).WF := by
  cases h with
  | intro _ _ _ _ hk => exact hk i

lemma WF.kid_nonempty {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β}
    (h : (node S m kids).WF) (i : Fin m) : 1 ≤ (kids i).size := by
  cases h with
  | intro _ hne _ _ _ => exact (hne i).card_pos

lemma WF.kid_lt {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β} (h : (node S m kids).WF)
    (i : Fin m) : (kids i).size < S.card := by
  cases h with
  | intro _ _ _ hlt _ => exact hlt i

/-- Disjoint children inside the parent: `∑_l u_l ≤ u`. -/
lemma WF.sum_kid_size_le [DecidableEq β] {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β}
    (h : (node S m kids).WF) : ∑ i, (kids i).size ≤ S.card := by
  cases h with
  | intro hsub _ hdisj _ _ =>
      have hpd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => (kids i).pop) :=
        fun i _ j _ hij => hdisj i j hij
      calc ∑ i, (kids i).size = ((univ : Finset (Fin m)).biUnion (fun i => (kids i).pop)).card := by
            rw [card_biUnion hpd]; rfl
        _ ≤ S.card := card_le_card (biUnion_subset.mpr (fun i _ => hsub i))

/-- At every node of a well-formed tree, `u^2 (1 + s) + 2 ∑_l u_l^3 ≤ 2 u^3` (Section 3.5,
lines 986–990: `u^3 - ∑ u_l^3 ≥ u^2 s` and `1 + s ≤ 2 s` since `s ≥ 1`). -/
lemma WF.node_cubic [DecidableEq β] {S : Finset β} {m : ℕ} {kids : Fin m → DivTree β}
    (h : (node S m kids).WF) :
    S.card ^ 2 * (1 + (node S m kids).outside) + 2 * ∑ i, (kids i).size ^ 3 ≤ 2 * S.card ^ 3 := by
  have hsum := h.sum_kid_size_le
  set u := S.card with hu
  have hcub := (cubic_split_inequality u (fun i => (kids i).size) hsum
    (M := univ.sup (fun i => (kids i).size)) (s := (node S m kids).outside) rfl rfl).2.2.2
  have hout : (node S m kids).outside = u - univ.sup (fun i => (kids i).size) := rfl
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · rw [hu0] at hcub ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
      nonpos_iff_eq_zero] at hcub ⊢
    simp [hcub]
  · have hMlt : univ.sup (fun i => (kids i).size) < u := by
      rw [Finset.sup_lt_iff (by simpa using hupos)]
      exact fun i _ => h.kid_lt i
    have hs1 : 1 ≤ (node S m kids).outside := by rw [hout]; omega
    have : u ^ 2 * 1 ≤ u ^ 2 * (node S m kids).outside := Nat.mul_le_mul_left _ hs1
    nlinarith

/-- **Division sum** (Section 3.5, lines 986–990): over all nodes of a well-formed tree,
`∑_v u_v^2 (1 + s_v) ≤ 2 u_root^3`. -/
theorem sum_nodes_div_le [DecidableEq β] :
    ∀ t : DivTree β, t.WF →
      (t.nodes.map (fun v => v.size ^ 2 * (1 + v.outside))).sum ≤ 2 * t.size ^ 3 := by
  intro t
  induction t with
  | node S m kids ih =>
      intro h
      rw [sum_map_nodes_node]
      have hkids : ∀ i, ((kids i).nodes.map (fun v => v.size ^ 2 * (1 + v.outside))).sum ≤
          2 * (kids i).size ^ 3 := fun i => ih i (h.kid i)
      have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) => hkids i)
      rw [← mul_sum] at hsum
      have hnode := h.node_cubic
      have hsz : (node S m kids).size = S.card := rfl
      rw [hsz]
      omega

/-- Pairwise disjoint finite sets along a list: their sizes add up to at most the size of the
ambient type. -/
theorem list_sum_card_le_of_pairwise_disjoint {α ι : Type*} [DecidableEq α] [Fintype α]
    (E : ι → Finset α) :
    ∀ l : List ι, l.Pairwise (fun v w => Disjoint (E v) (E w)) →
      (l.map (fun v => (E v).card)).sum ≤ Fintype.card α := by
  have hmem : ∀ (l : List ι) (x : α), x ∈ l.foldr (fun v acc => E v ∪ acc) ∅ → ∃ w ∈ l, x ∈ E w := by
    intro l x
    induction l with
    | nil => simp
    | cons v l ih =>
        intro hx
        rw [List.foldr_cons, mem_union] at hx
        rcases hx with hx | hx
        · exact ⟨v, List.mem_cons_self, hx⟩
        · obtain ⟨w, hw, hxw⟩ := ih hx
          exact ⟨w, List.mem_cons_of_mem _ hw, hxw⟩
  have heq : ∀ l : List ι, l.Pairwise (fun v w => Disjoint (E v) (E w)) →
      (l.map (fun v => (E v).card)).sum = (l.foldr (fun v acc => E v ∪ acc) ∅).card := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
        intro h
        rw [List.pairwise_cons] at h
        have hdisj : Disjoint (E v) (l.foldr (fun v acc => E v ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxv hxU
          obtain ⟨w, hw, hxw⟩ := hmem l x hxU
          exact Finset.disjoint_left.mp (h.1 w hw) hxv hxw
        rw [List.map_cons, List.sum_cons, List.foldr_cons, card_union_of_disjoint hdisj, ih h.2]
  intro l h
  rw [heq l h]
  exact card_le_univ _

/-- **Closed comparisons** (Section 3.5, lines 994–996): if the sets `E_+(v) ⊆ Fin n × Fin n` of
comparisons closed at the nodes are pairwise disjoint, then `∑_v u_v e_+(v) ≤ n ∑_v e_+(v) ≤ n^3`. -/
theorem sum_nodes_size_mul_card_le {n : ℕ} (t : DivTree (Fin n))
    (E : DivTree (Fin n) → Finset (Fin n × Fin n))
    (hE : t.nodes.Pairwise (fun v w => Disjoint (E v) (E w))) :
    (t.nodes.map (fun v => v.size * (E v).card)).sum ≤ n ^ 3 := by
  have hcard := list_sum_card_le_of_pairwise_disjoint E t.nodes hE
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  have hsize : ∀ v : DivTree (Fin n), v.size ≤ n := fun v => by
    have := card_le_univ v.pop
    rwa [Fintype.card_fin] at this
  calc (t.nodes.map (fun v => v.size * (E v).card)).sum
      ≤ (t.nodes.map (fun v => n * (E v).card)).sum :=
        List.sum_le_sum (fun v _ => Nat.mul_le_mul_right _ (hsize v))
    _ = n * (t.nodes.map (fun v => (E v).card)).sum := List.sum_map_mul_left _ _ _
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ hcard
    _ = n ^ 3 := by ring

/-- Additive maps commute with the cost fold. -/
lemma map_phaseFold {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) (K0 : ℕ)
    (fph fsm fnd : DivTree β → M) :
    ∀ (t : DivTree β) (K : ℕ),
      φ (phaseFold K0 fph fsm fnd K t) = phaseFold K0 (φ ∘ fph) (φ ∘ fsm) (φ ∘ fnd) K t := by
  intro t
  induction t with
  | node S m kids ih =>
      intro K
      rw [phaseFold_node, phaseFold_node, map_add, map_sum]
      congr 1
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs
      · exact ih i K
      · rw [map_add, ih i]; rfl
      · rfl

/-- **The phase-structured bound** (Section 3.5, lines 959–996). For a well-formed subtree in a
phase of entrance size `K ≥ size`, if each phase charge is at most `C_ph K'^3` (with `K'` the new
phase's entrance size), each maximal small subtree costs at most `C_sm`, and each node charge is at
most `C_div u^2 (1 + s) + g`, then the fold is at most
`C_ph u K^2 / 3 + C_sm u + 2 C_div u^3 + ∑_v g v`. The first term is the per-buyer halving bound:
each buyer's later phases have sizes at most `K/2, K/4, …`, so they contribute at most
`(4/3) (K/2)^2 = K^2/3` per buyer. -/
theorem phaseFold_le [DecidableEq β] {K0 : ℕ} {fph fsm fnd g : DivTree β → ℝ}
    {Cph Csm Cdiv : ℝ} (hCph : 0 ≤ Cph) (hCsm : 0 ≤ Csm) (hCdiv : 0 ≤ Cdiv) :
    ∀ (t : DivTree β) (K : ℕ), t.WF → t.size ≤ K →
      (∀ v ∈ t.nodes, K0 ≤ v.size → fph v ≤ Cph * (v.size : ℝ) ^ 3) →
      (∀ v ∈ t.nodes, v.size < K0 → fsm v ≤ Csm) →
      (∀ v ∈ t.nodes, fnd v ≤ Cdiv * ((v.size : ℝ) ^ 2 * (1 + (v.outside : ℝ))) + g v) →
      (∀ v ∈ t.nodes, 0 ≤ g v) →
      phaseFold K0 fph fsm fnd K t ≤
        Cph * (t.size : ℝ) * (K : ℝ) ^ 2 / 3 + Csm * (t.size : ℝ) +
          Cdiv * (2 * (t.size : ℝ) ^ 3) + (t.nodes.map g).sum := by
  intro t
  induction t with
  | node S m kids ih =>
      intro K hwf hK hph hsm hnd hg
      rw [phaseFold_node, sum_map_nodes_node]
      have hsz : (node S m kids).size = S.card := rfl
      rw [hsz] at hK ⊢
      set u := S.card with hu
      have hKr : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      -- Bound for each child.
      have hchild : ∀ i : Fin m,
          (if K < 2 * (kids i).size then phaseFold K0 fph fsm fnd K (kids i)
            else if K0 ≤ (kids i).size then
              fph (kids i) + phaseFold K0 fph fsm fnd (kids i).size (kids i)
            else fsm (kids i)) ≤
          Cph * ((kids i).size : ℝ) * (K : ℝ) ^ 2 / 3 + Csm * ((kids i).size : ℝ) +
            Cdiv * (2 * ((kids i).size : ℝ) ^ 3) + ((kids i).nodes.map g).sum := by
        intro i
        have hph' : ∀ v ∈ (kids i).nodes, K0 ≤ v.size → fph v ≤ Cph * (v.size : ℝ) ^ 3 :=
          fun v hv => hph v (mem_nodes_of_mem_kid i hv)
        have hsm' : ∀ v ∈ (kids i).nodes, v.size < K0 → fsm v ≤ Csm :=
          fun v hv => hsm v (mem_nodes_of_mem_kid i hv)
        have hnd' : ∀ v ∈ (kids i).nodes,
            fnd v ≤ Cdiv * ((v.size : ℝ) ^ 2 * (1 + (v.outside : ℝ))) + g v :=
          fun v hv => hnd v (mem_nodes_of_mem_kid i hv)
        have hg' : ∀ v ∈ (kids i).nodes, 0 ≤ g v :=
          fun v hv => hg v (mem_nodes_of_mem_kid i hv)
        have hlt := hwf.kid_lt i
        have hone := hwf.kid_nonempty i
        set ui := (kids i).size with hui
        have hui0 : (0 : ℝ) ≤ (ui : ℝ) := Nat.cast_nonneg _
        have hgsum : 0 ≤ ((kids i).nodes.map g).sum :=
          List.sum_nonneg (fun x hx => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
            exact hg' v hv)
        split_ifs with hcont hbig
        · exact ih i K (hwf.kid i) (by omega) hph' hsm' hnd' hg'
        · have hrec := ih i ui (hwf.kid i) le_rfl hph' hsm' hnd' hg'
          have hphase := hph (kids i) (kid_mem_nodes i) hbig
          have h2u : 2 * (ui : ℝ) ≤ (K : ℝ) := by
            have : 2 * ui ≤ K := by omega
            exact_mod_cast this
          have hcube : Cph * (ui : ℝ) ^ 3 + Cph * (ui : ℝ) * (ui : ℝ) ^ 2 / 3 ≤
              Cph * (ui : ℝ) * (K : ℝ) ^ 2 / 3 := by
            have hsq : 4 * (ui : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
            have : Cph * (ui : ℝ) * (4 * (ui : ℝ) ^ 2) ≤ Cph * (ui : ℝ) * (K : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            nlinarith
          linarith
        · have hsmall := hsm (kids i) (kid_mem_nodes i) (by omega)
          have h1 : (1 : ℝ) ≤ (ui : ℝ) := by exact_mod_cast hone
          have hCs : Csm ≤ Csm * (ui : ℝ) := by nlinarith
          have hp : 0 ≤ Cph * (ui : ℝ) * (K : ℝ) ^ 2 / 3 := by positivity
          have hd : 0 ≤ Cdiv * (2 * (ui : ℝ) ^ 3) := by positivity
          linarith
      have hsumchild := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) => hchild i)
      have hrewrite : ∑ i : Fin m, (Cph * ((kids i).size : ℝ) * (K : ℝ) ^ 2 / 3 +
            Csm * ((kids i).size : ℝ) + Cdiv * (2 * ((kids i).size : ℝ) ^ 3) +
            ((kids i).nodes.map g).sum) =
          Cph * (K : ℝ) ^ 2 / 3 * (∑ i : Fin m, ((kids i).size : ℝ)) +
            Csm * (∑ i : Fin m, ((kids i).size : ℝ)) +
            2 * Cdiv * (∑ i : Fin m, ((kids i).size : ℝ) ^ 3) +
            ∑ i : Fin m, ((kids i).nodes.map g).sum := by
        simp only [sum_add_distrib, mul_sum]
        congr 1
        congr 1
        congr 1
        · refine sum_congr rfl (fun i _ => by ring)
        · refine sum_congr rfl (fun i _ => by ring)
      rw [hrewrite] at hsumchild
      have hkidsum : (∑ i : Fin m, ((kids i).size : ℝ)) ≤ (u : ℝ) := by
        exact_mod_cast hwf.sum_kid_size_le
      have hcubic := hwf.node_cubic
      have hcubicr : (u : ℝ) ^ 2 * (1 + ((node S m kids).outside : ℝ)) +
          2 * ∑ i : Fin m, ((kids i).size : ℝ) ^ 3 ≤ 2 * (u : ℝ) ^ 3 := by
        exact_mod_cast hcubic
      have hnode := hnd (node S m kids) (mem_nodes_self _)
      have hsz' : ((node S m kids).size : ℝ) = (u : ℝ) := rfl
      rw [hsz'] at hnode
      have hA : Cph * (K : ℝ) ^ 2 / 3 * (∑ i : Fin m, ((kids i).size : ℝ)) ≤
          Cph * (K : ℝ) ^ 2 / 3 * (u : ℝ) :=
        mul_le_mul_of_nonneg_left hkidsum (by positivity)
      have hB : Csm * (∑ i : Fin m, ((kids i).size : ℝ)) ≤ Csm * (u : ℝ) :=
        mul_le_mul_of_nonneg_left hkidsum hCsm
      have hC : Cdiv * ((u : ℝ) ^ 2 * (1 + ((node S m kids).outside : ℝ))) +
          2 * Cdiv * (∑ i : Fin m, ((kids i).size : ℝ) ^ 3) ≤ Cdiv * (2 * (u : ℝ) ^ 3) := by
        have := mul_le_mul_of_nonneg_left hcubicr hCdiv
        linarith
      nlinarith

/-- **Phase tree summation** (Section 3.5, lines 959–963), tree form: the root phase together with
all phases started below it have `∑_P |P|^3 ≤ (4/3) u^3`. -/
theorem phase_cubes_le [DecidableEq β] (K0 : ℕ) (t : DivTree β) (ht : t.WF) :
    (t.size : ℝ) ^ 3 + phaseFold K0 (fun v => (v.size : ℝ) ^ 3) (fun _ => 0) (fun _ => 0) t.size t ≤
      4 / 3 * (t.size : ℝ) ^ 3 := by
  have h := phaseFold_le (K0 := K0) (fph := fun v => (v.size : ℝ) ^ 3) (fsm := fun _ => 0)
    (fnd := fun _ => 0) (g := fun _ => 0) (Cph := 1) (Csm := 0) (Cdiv := 0) (by norm_num) le_rfl
    le_rfl t t.size ht le_rfl (fun v _ _ => by simp) (fun v _ _ => le_rfl)
    (fun v _ => by simp) (fun v _ => le_rfl)
  have hz : (t.nodes.map (fun _ : DivTree β => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at h
  nlinarith

/-- **Small-population forest** (Section 3.5, lines 964–981), tree form: the maximal subtrees below
the cutoff `K0` reached from a subtree number at most its size (they have pairwise disjoint
nonempty populations). -/
theorem small_subtrees_count_le [DecidableEq β] (K0 K : ℕ) (t : DivTree β) (ht : t.WF)
    (hK : t.size ≤ K) :
    phaseFold K0 (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => 0) K t ≤ (t.size : ℝ) := by
  have h := phaseFold_le (K0 := K0) (fph := fun _ => (0 : ℝ)) (fsm := fun _ => 1)
    (fnd := fun _ => 0) (g := fun _ => 0) (Cph := 0) (Csm := 1) (Cdiv := 0) le_rfl (by norm_num)
    le_rfl t K ht hK (fun v _ _ => by simp) (fun v _ _ => le_rfl) (fun v _ => by simp)
    (fun v _ => le_rfl)
  have hz : (t.nodes.map (fun _ : DivTree β => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at h
  linarith

/-- In a well-formed node of size at most `K`, at most one child has size greater than `K / 2`:
a phase continues along at most one child (Section 3.2(a), lines 345–347). -/
lemma WF.continuing_child_unique [DecidableEq β] {S : Finset β} {m : ℕ}
    {kids : Fin m → DivTree β} (h : (node S m kids).WF) {K : ℕ} (hK : S.card ≤ K) {i j : Fin m}
    (hi : K < 2 * (kids i).size) (hj : K < 2 * (kids j).size) : i = j := by
  by_contra hij
  have hsum := h.sum_kid_size_le
  have hpair : (kids i).size + (kids j).size ≤ ∑ l, (kids l).size := by
    rw [← sum_pair (f := fun l => (kids l).size) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-- **Division sum on `n` buyers** (lines 986–990): `∑_v u_v^2 (1 + s_v) ≤ 2 n^3`. -/
theorem sum_nodes_div_le_two_mul_cube {n : ℕ} (t : DivTree (Fin n)) (ht : t.WF) :
    (t.nodes.map (fun v => v.size ^ 2 * (1 + v.outside))).sum ≤ 2 * n ^ 3 := by
  have h := sum_nodes_div_le t ht
  have hs : t.size ≤ n := by
    have := card_le_univ t.pop
    rwa [Fintype.card_fin] at this
  have : t.size ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hs 3
  omega

/-- **Small-population cost** (lines 964–981): the maximal subtrees below `K0` cost at most
`C_small(K0)` each and number at most `n`, so together at most `C_small(K0) n ≤ C_small(K0) n^3`. -/
theorem small_subtrees_cost_le {n : ℕ} (hn : 1 ≤ n) (K0 K : ℕ) (t : DivTree (Fin n))
    (ht : t.WF) (hK : t.size ≤ K) {Csmall : ℝ} (hC : 0 ≤ Csmall) :
    Csmall * phaseFold K0 (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => 0) K t ≤
      Csmall * (n : ℝ) ^ 3 := by
  have h := small_subtrees_count_le K0 K t ht hK
  have hs : (t.size : ℝ) ≤ (n : ℝ) := by
    have := card_le_univ t.pop
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (n : ℝ) ^ 3 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) hC

end DivTree

open DivTree in
/-- The total query count of a run of protocol `U` (Lemma 3.5.1), organized by its division tree
`t` on the positive buyers among `Fin n`: the `n` initial total readings, then the phase work
`phaseW` of every phase whose entrance size is at least the population cutoff `K0`, the cost
`smallW` of every maximal subtree below the cutoff, and the physical division work `divW` at every
node in a large phase. -/
def totalQueries {n : ℕ} (K0 : ℕ) (phaseW smallW divW : DivTree (Fin n) → ℕ)
    (t : DivTree (Fin n)) : ℕ :=
  n + if K0 ≤ t.size then phaseW t + phaseFold K0 phaseW smallW divW t.size t else smallW t

end GlobalComplexity

open Finset GlobalComplexity GlobalComplexity.DivTree in
/-- **Lemma 3.5.1 (worst-case query count `O(n^3)`)**, accounting form (Section 3.5,
pp. 18–20). Fix the absolute constants: a per-phase constant `C_ph` (every phase of entrance size
`K ≥ K0` does at most `C_ph K^3` work, see `phase_charge_le`), the cost `C_small = C_small(K0)` of
a subtree below the population cutoff, and the division constant `C_div` (a division of `u` buyers
with `s = u - max_l u_l` outside its largest child that closes the comparisons `E_+(v)` costs at
most `C_div (u^2 (1 + s) + u e_+)`, Section B.5). Then there is `C_cubic : ℕ`, independent of `n`,
the profile and the replies, such that every run on `n ≥ 1` buyers whose division tree is
well-formed and whose closed comparison sets are pairwise disjoint uses at most `C_cubic n^3`
queries. -/
theorem lemma_3_5_1_total_queries_cubic (Cph Csmall Cdiv : ℝ) (hCph : 0 ≤ Cph)
    (hCsmall : 0 ≤ Csmall) (hCdiv : 0 ≤ Cdiv) (K0 : ℕ) :
    ∃ C_cubic : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (t : DivTree (Fin n)), t.WF →
      ∀ (phaseW smallW divW : DivTree (Fin n) → ℕ)
        (E : DivTree (Fin n) → Finset (Fin n × Fin n)),
      (∀ v ∈ t.nodes, K0 ≤ v.size → (phaseW v : ℝ) ≤ Cph * (v.size : ℝ) ^ 3) →
      (∀ v ∈ t.nodes, v.size < K0 → (smallW v : ℝ) ≤ Csmall) →
      (∀ v ∈ t.nodes, (divW v : ℝ) ≤
        Cdiv * ((v.size : ℝ) ^ 2 * (1 + (v.outside : ℝ)) + (v.size : ℝ) * ((E v).card : ℝ))) →
      t.nodes.Pairwise (fun v w => Disjoint (E v) (E w)) →
      totalQueries K0 phaseW smallW divW t ≤ C_cubic * n ^ 3 := by
  refine ⟨⌈1 + 2 * Cph + 2 * Csmall + 3 * Cdiv⌉₊, ?_⟩
  intro n hn t ht phaseW smallW divW E hph hsm hdiv hE
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := le_trans hnr hn3
  have hsize : ∀ v : DivTree (Fin n), (v.size : ℝ) ≤ (n : ℝ) := fun v => by
    have := card_le_univ v.pop
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  -- The closed comparisons contribute at most `C_div n^3`.
  have hEsum : (t.nodes.map (fun v => Cdiv * ((v.size : ℝ) * ((E v).card : ℝ)))).sum ≤
      Cdiv * (n : ℝ) ^ 3 := by
    rw [List.sum_map_mul_left]
    have h := sum_nodes_size_mul_card_le t E hE
    have hr : (t.nodes.map (fun v => (v.size : ℝ) * ((E v).card : ℝ))).sum ≤ (n : ℝ) ^ 3 := by
      have h1 : ((t.nodes.map (fun v => v.size * (E v).card)).sum : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast h
      have h2 : ((t.nodes.map (fun v => v.size * (E v).card)).sum : ℝ) =
          (t.nodes.map (fun v => (v.size : ℝ) * ((E v).card : ℝ))).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        congr 1
        apply List.map_congr_left
        intro v _
        simp
      rw [h2] at h1
      simpa using h1
    exact mul_le_mul_of_nonneg_left hr hCdiv
  have hcast : (totalQueries K0 phaseW smallW divW t : ℝ) =
      (n : ℝ) + if K0 ≤ t.size then (phaseW t : ℝ) +
        phaseFold K0 (fun v => (phaseW v : ℝ)) (fun v => (smallW v : ℝ)) (fun v => (divW v : ℝ))
          t.size t
      else (smallW t : ℝ) := by
    unfold totalQueries
    push_cast
    have hmap := map_phaseFold (Nat.castAddMonoidHom ℝ) K0 phaseW smallW divW t t.size
    simp only [Nat.coe_castAddMonoidHom] at hmap
    split_ifs
    · rw [hmap]
      rfl
    · rfl
  have hC : (1 + 2 * Cph + 2 * Csmall + 3 * Cdiv) * (n : ℝ) ^ 3 ≤
      (⌈1 + 2 * Cph + 2 * Csmall + 3 * Cdiv⌉₊ : ℝ) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hreal : (totalQueries K0 phaseW smallW divW t : ℝ) ≤
      (1 + 2 * Cph + 2 * Csmall + 3 * Cdiv) * (n : ℝ) ^ 3 := by
    rw [hcast]
    split_ifs with hbig
    · have hfold := phaseFold_le (K0 := K0) (fph := fun v => (phaseW v : ℝ))
        (fsm := fun v => (smallW v : ℝ)) (fnd := fun v => (divW v : ℝ))
        (g := fun v => Cdiv * ((v.size : ℝ) * ((E v).card : ℝ))) hCph hCsmall hCdiv t t.size ht
        le_rfl hph hsm (fun v hv => by have := hdiv v hv; linarith)
        (fun v _ => by positivity)
      have hroot := hph t (mem_nodes_self t) hbig
      have hu := hsize t
      have hu0 : (0 : ℝ) ≤ (t.size : ℝ) := Nat.cast_nonneg _
      have hu3 : (t.size : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu 3
      have hcube : Cph * (t.size : ℝ) ^ 3 + Cph * (t.size : ℝ) * (t.size : ℝ) ^ 2 / 3 ≤
          2 * Cph * (n : ℝ) ^ 3 := by
        have : Cph * (t.size : ℝ) * (t.size : ℝ) ^ 2 = Cph * (t.size : ℝ) ^ 3 := by ring
        have h3 : Cph * (t.size : ℝ) ^ 3 ≤ Cph * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hu3 hCph
        nlinarith
      have hsmall : Csmall * (t.size : ℝ) ≤ Csmall * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans hu hn3) hCsmall
      have hdivp : Cdiv * (2 * (t.size : ℝ) ^ 3) ≤ 2 * Cdiv * (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hu3 hCdiv
        linarith
      have hCs : 0 ≤ Csmall * (n : ℝ) ^ 3 := by positivity
      nlinarith
    · have hroot := hsm t (mem_nodes_self t) (by omega)
      have hCs : Csmall ≤ Csmall * (n : ℝ) ^ 3 := by nlinarith
      have h0 : 0 ≤ Cph * (n : ℝ) ^ 3 := by positivity
      have h1 : 0 ≤ Cdiv * (n : ℝ) ^ 3 := by positivity
      nlinarith
  have hfinal : (totalQueries K0 phaseW smallW divW t : ℝ) ≤
      ((⌈1 + 2 * Cph + 2 * Csmall + 3 * Cdiv⌉₊ * n ^ 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hfinal

open GlobalComplexity GlobalComplexity.DivTree in
/-- **Lemma 3.5.1, with the per-phase constant made explicit** (Section 3.5, pp. 18–20). Let the
population cutoff `K0 ≥ 1` be large enough that `T_H ≤ K` for every `K ≥ K0` (such a cutoff exists
by `exists_scaleT_levelsH_le`). If the work of every phase of entrance size `K ≥ K0` is covered by
the charges of a `PhaseLedger` (the event counts of Parts 2–5), every maximal subtree below `K0`
costs at most `C_small(K0)`, and every division costs at most `C_div (u^2 (1 + s) + u e_+)` with
pairwise disjoint closed comparison sets, then the total number of queries is at most
`C_cubic n^3` for a constant `C_cubic` independent of `n`, the profile and the replies. -/
theorem lemma_3_5_1_total_queries_cubic_of_ledgers {Cw c_ord CΦ c_sp Csmall Cdiv : ℝ}
    (hCw : 0 ≤ Cw) (hc_ord : 0 < c_ord) (hCΦ : 0 ≤ CΦ) (hc_sp : 0 < c_sp) (hCsmall : 0 ≤ Csmall)
    (hCdiv : 0 ≤ Cdiv) {K0 : ℕ} (hK0 : 1 ≤ K0) (hTH : ∀ K, K0 ≤ K → scaleT (levelsH K) ≤ K) :
    ∃ C_cubic : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (t : DivTree (Fin n)), t.WF →
      ∀ (phaseW smallW divW : DivTree (Fin n) → ℕ)
        (E : DivTree (Fin n) → Finset (Fin n × Fin n)),
      (∀ v ∈ t.nodes, K0 ≤ v.size →
        ∃ L : PhaseLedger c_ord CΦ c_sp v.size, (phaseW v : ℝ) ≤ L.charge Cw) →
      (∀ v ∈ t.nodes, v.size < K0 → (smallW v : ℝ) ≤ Csmall) →
      (∀ v ∈ t.nodes, (divW v : ℝ) ≤
        Cdiv * ((v.size : ℝ) ^ 2 * (1 + (v.outside : ℝ)) + (v.size : ℝ) * ((E v).card : ℝ))) →
      t.nodes.Pairwise (fun v w => Disjoint (E v) (E w)) →
      totalQueries K0 phaseW smallW divW t ≤ C_cubic * n ^ 3 := by
  have hph0 : 0 ≤ phaseConst Cw c_ord CΦ c_sp := by
    unfold phaseConst ordCountConst
    positivity
  obtain ⟨C, hC⟩ := lemma_3_5_1_total_queries_cubic (phaseConst Cw c_ord CΦ c_sp) Csmall Cdiv
    hph0 hCsmall hCdiv K0
  refine ⟨C, fun n hn t ht phaseW smallW divW E hph hsm hdiv hE =>
    hC n hn t ht phaseW smallW divW E ?_ hsm hdiv hE⟩
  intro v hv hbig
  obtain ⟨L, hL⟩ := hph v hv hbig
  exact le_trans hL (L.charge_le hCw hc_ord hc_sp (by omega) (hTH _ hbig))

end LeanCubic.UpperBound
