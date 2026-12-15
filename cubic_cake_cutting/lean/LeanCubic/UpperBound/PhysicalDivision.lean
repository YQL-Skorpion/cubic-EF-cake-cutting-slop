import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Appendices B.1, B.4 and B.5: Turning a Fractional Division into Physical Pieces

This module formalizes the physical division compiler of Appendix B of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*: Section B.1 (`sec:B.1`, lines
1390–1458), Section B.4 (`sec:B.4`, lines 1683–1835), and Section B.5 (`sec:B.5`, lines
1836–1891). Two results of the paper enter as interfaces, as Section B.4 uses them: Lemma A.5
(`res:A.5`, rounding with prescribed moments) for one binary color decision (`RoundingSpec`), and the
measured-gap division of Section B.3 (`B3Spec`).

## Main Results

1. **Within-part rematching at the start of Section B.4** (lines 1689–1714):
   `FracDivPlan.rematch_spec` optimizes the planned matching inside each positive part with the
   null buyers frozen (`Subsidies.lean`); each buyer loses at most `k τ_k β`, the supporting
   subsidies total less than `β / 8`, within-part comparisons are supported, and every open outside
   title, including a formerly within-part null title, trails by at least `β / (20k)`.
   `twenty_gamma0_lt_trail`, `spare_after_banks_gt` and `rates_sum_to_one` give the bank rate
   `γ₀ = β / P₀³`, a positive remaining spare after the option reserve, and cross margins above
   `20 γ₀` before rounding.

2. **Section B.1 in `RWTree`** (lines 1398–1458): a recorded chart (`ChartOK`), refinement at new
   public ends read in all `k` rows (`spec_refineRec`), the sequential grant loop `b1Loop` with tests
   of every reader, summation by parts over logical atoms (`exists_atom_prefix`), an empty gap among
   the positive buyers' prefix readings, class splitting (`splitRep`), and retries on the same
   remaining cake. `spec_b1Loop` proves via `RWTree.Spec` that every attempt issues only valid
   queries, uses at most `b1Cost` queries (each failure strictly increases the number `r ≤ k` of
   ordinary classes), and keeps the invariant `B1Inv`. `b1_done_spec` and `b1_done_accuracy` show
   that a completed attempt partitions the chart into disjoint `IsCakeBundle` grants within `η` of
   `∫_U f_c dv_i` for ordinary readers and within `δ` for designated readers. `cramerSel` with
   `selOKOn_cramerSel_of_dim` supplies the bounded-coefficient basis of size `d₀ + h + 2`, and
   `d₀ + 2` after the exceptional colors.

3. **Section B.4 in `RWTree`** (lines 1724–1835): the controller `divLoop` doubles the budget from
   `8(s + 1)`, designates one member of `C` per class meeting it (`designate`, `restart_arith`),
   builds the separating statistic from the recorded prefixes (`goodCoef_exists`,
   `integral_statQ`), centers the option rates at the median score, and at the large-rank stop hands
   a central gap of width at least `d / (k + 1)` to Section B.3 (`b3_ready`). `spec_division`
   (outcome-dependent query counts, `SpecN`) and `spec_division_worst` (`RWTree.Spec`) prove the
   controller. After a successful restart, `optionData_valid`, `option_pieces_disjoint` and
   `child_prescribed_division` carry out the maximum-weight family assignments, the median-centered
   block, the second-piece attachment with within-part rematching, the primary attachment with
   adjusted prices, and the change to the child's bank units: physical disjointness, outside margins
   above `18 γ₀` covering any one outside bank, child shortfalls at most `R / (γ₀ - η)`, and a
   prescribed division of parameter `Λ^{15} ≥ Λ_C^{30}`. `small_population_rounding` and
   `all_null_division` / `frozen_bank_guard` cover the bounded-population and null-row branches.

4. **Section B.5** (lines 1836–1891): `divCost_charge` bounds a division by
   `C₁ k² (1 + min{p, s}) + c₃ k e₊ + 14 σ₀ κ₀ k² t`, where the last term is the restart work charged
   to the prescribed division of the largest child; `rpow_mul_log_sq_le` gives
   `k^{45/16} log²(2k) ≤ 1024 k^{2.95}`, and `amortized_division_cost` adds the work inherited from an
   immediate parent (`inherited_paid_prescribed`, `inherited_paid_measured`) to obtain the
   amortized bound `O(k² (1 + min{p, s}) + k e₊)`.
-/


namespace LeanCubic.UpperBound

namespace PhysicalDivision

open scoped BigOperators
open Set MeasureTheory

/-! ### Shared parameters (Appendix A, line 1082, and Section B.4, lines 1699–1705) -/

/-- `N = 1000 k`. -/
def bigN (k : ℕ) : ℕ := 1000 * k

/-- The entrance shortfall tolerance `τ_k = N^{-12}`. -/
noncomputable def tauK (k : ℕ) : ℝ := ((bigN k : ℝ)⁻¹) ^ 12

/-- `P₀ = L₀ (k + 2)`. -/
noncomputable def P0 (L₀ k : ℕ) : ℝ := (L₀ : ℝ) * ((k : ℝ) + 2)

/-- `Λ = P₀^{-D₀}`. -/
noncomputable def Lam (L₀ D₀ k : ℕ) : ℝ := ((P0 L₀ k)⁻¹) ^ D₀

/-- `γ₀ = β / P₀³`. -/
noncomputable def gamma0 (L₀ k : ℕ) (β : ℝ) : ℝ := β / (P0 L₀ k) ^ 3

/-- `η = Λ^{10} γ₀`. -/
noncomputable def etaTol (L₀ D₀ k : ℕ) (β : ℝ) : ℝ := (Lam L₀ D₀ k) ^ 10 * gamma0 L₀ k β

/-- `δ = Λ^5 η`. -/
noncomputable def deltaTol (L₀ D₀ k : ℕ) (β : ℝ) : ℝ := (Lam L₀ D₀ k) ^ 5 * etaTol L₀ D₀ k β

/-! ## Within-part rematching at the start of Section B.4 (lines 1689–1714)

A fractional division plan on a bank `U` of parameter `β` and spare `S ≥ β` (Appendix A,
lines 1098–1108) gives a matching `M₀` whose matched pairs are partitioned into parts. Each positive
buyer has shortfall at most `τ_k β` within her part and leads every open outside title by `4β`.
Section B.4 freezes the null buyers at their assigned titles, optimizes the planned matching inside
each positive part with the supporting subsidies of Section A.1, adds `β / (8k)` at every positive
title, and checks the margins before rounding (lines 1689–1714). -/

section WithinPartRematch

/-- A fractional division plan on a bank (Appendix A, lines 1098–1108), in bank units:
`A i l` is buyer `i`'s value of title `l`'s rate, `G` the open comparisons, `M₀` the planned matching,
`pos` the positive buyers (`v_i(U) > 0`), `part` the part of each matched pair (a title belongs to
the part of its holder), `β` the parameter and `S` the spare. -/
structure FracDivPlan (Buyer Title ι : Type*) where
  A : Buyer → Title → ℝ
  G : BipOpenGraph Buyer Title
  M₀ : Buyer ≃ Title
  pos : Buyer → Bool
  part : Buyer → ι
  β : ℝ
  S : ℝ

namespace FracDivPlan

variable {Buyer Title ι : Type*}

/-- The part of title `l`, namely the part of its planned holder `M₀⁻¹ l`. -/
def titlePart (P : FracDivPlan Buyer Title ι) (l : Title) : ι :=
  P.part (P.M₀.symm l)

/-- Title `l` is positive when its planned holder is a positive buyer; otherwise it is frozen. -/
def posTitle (P : FracDivPlan Buyer Title ι) (l : Title) : Bool :=
  P.pos (P.M₀.symm l)

/-- The planned title of buyer `i` lies in her part. -/
@[simp]
lemma titlePart_M₀ (P : FracDivPlan Buyer Title ι) (i : Buyer) :
    P.titlePart (P.M₀ i) = P.part i := by
  simp [titlePart]

/-- The planned title of buyer `i` is positive exactly when `i` is. -/
@[simp]
lemma posTitle_M₀ (P : FracDivPlan Buyer Title ι) (i : Buyer) :
    P.posTitle (P.M₀ i) = P.pos i := by
  simp [posTitle]

/-- Validity of a fractional division plan of parameter `β` and spare `S ≥ β` (Appendix A,
lines 1101–1104, and Section B.4, line 1689): every matched pair is open, each positive buyer has
shortfall at most `τ_k β` within her part and a lead of at least `4β` over each open outside
title, all in her bank units. -/
structure Valid [Fintype Buyer] (P : FracDivPlan Buyer Title ι) : Prop where
  β_pos : 0 < P.β
  β_le_S : P.β ≤ P.S
  matched_open : ∀ i, (i, P.M₀ i) ∈ P.G.edges
  within : ∀ i, P.pos i = true → ∀ l, (i, l) ∈ P.G.edges → P.titlePart l = P.part i →
    P.A i l - P.A i (P.M₀ i) ≤ tauK (Fintype.card Buyer) * P.β
  lead : ∀ i, P.pos i = true → ∀ l, (i, l) ∈ P.G.edges → P.titlePart l ≠ P.part i →
    P.A i l + 4 * P.β ≤ P.A i (P.M₀ i)

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [DecidableEq ι]

/-- The graph on which the planned matching is optimized (Section B.4, lines 1689–1690): the open
comparisons between a positive buyer and a positive title of her own part, together with the
frozen pair `(i, M₀ i)` of every null buyer. Its perfect matchings keep the null buyers at their
assigned titles and match each positive part within itself. -/
def frozenPartGraph (P : FracDivPlan Buyer Title ι) : BipOpenGraph Buyer Title :=
  ⟨P.G.edges.filter (fun e => P.pos e.1 = true ∧ P.posTitle e.2 = true ∧
      P.titlePart e.2 = P.part e.1) ∪
    (Finset.univ.filter (fun i => P.pos i = false)).image (fun i => (i, P.M₀ i))⟩

omit [Fintype Title] in
/-- Membership in the optimization graph: a within-part comparison between a positive buyer and a
positive title, or the frozen pair of a null buyer. -/
lemma mem_frozenPartGraph_edges {P : FracDivPlan Buyer Title ι} {i : Buyer} {l : Title} :
    (i, l) ∈ P.frozenPartGraph.edges ↔
      ((i, l) ∈ P.G.edges ∧ P.pos i = true ∧ P.posTitle l = true ∧ P.titlePart l = P.part i) ∨
      (P.pos i = false ∧ l = P.M₀ i) := by
  simp only [frozenPartGraph, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨a, ha, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, rfl⟩
  · rintro (h | ⟨ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, ha, rfl, rfl⟩

omit [Fintype Title] in
/-- Every comparison of the optimization graph stays inside one part and preserves positivity. -/
lemma pd1_edge_part_pos {P : FracDivPlan Buyer Title ι} {i : Buyer} {l : Title}
    (h : (i, l) ∈ P.frozenPartGraph.edges) :
    P.titlePart l = P.part i ∧ P.posTitle l = P.pos i := by
  rcases mem_frozenPartGraph_edges.mp h with ⟨_, hi, hl, hpart⟩ | ⟨_, rfl⟩
  · exact ⟨hpart, by rw [hl, hi]⟩
  · simp

/-- The planned matching is a perfect matching of the optimization graph. -/
lemma M₀_mem_perfectMatchings (P : FracDivPlan Buyer Title ι) (hP : P.Valid) :
    P.M₀ ∈ P.frozenPartGraph.perfectMatchings := by
  rw [BipOpenGraph.mem_perfectMatchings]
  intro i
  rw [mem_frozenPartGraph_edges]
  cases hi : P.pos i
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨hP.matched_open i, rfl, by simp [hi], by simp⟩

/-- The optimized matching (Section B.4, lines 1690–1691): a maximum-weight perfect matching of
the optimization graph for the plan's values, which exists since `M₀` is one of its perfect
matchings (when there is none we keep `M₀`). -/
noncomputable def rematch (P : FracDivPlan Buyer Title ι) : Buyer ≃ Title :=
  if h : P.frozenPartGraph.perfectMatchings.Nonempty then
    Classical.choose (P.frozenPartGraph.exists_max_matching h P.A)
  else P.M₀

/-- The chosen matching is a maximum-weight perfect matching of the optimization graph. -/
lemma pd1_rematch_spec (P : FracDivPlan Buyer Title ι)
    (h : P.frozenPartGraph.perfectMatchings.Nonempty) :
    P.rematch ∈ P.frozenPartGraph.perfectMatchings ∧
      BipOpenGraph.matchingScore P.A P.rematch = P.frozenPartGraph.maxMatchingScore h P.A := by
  have hs := Classical.choose_spec (P.frozenPartGraph.exists_max_matching h P.A)
  simp only [rematch, h, ↓reduceDIte]
  exact hs

/-- The minimum supporting subsidies of the optimized matching on the optimization graph
(Section A.1, used in Section B.4, lines 1691–1692). -/
noncomputable def rematchSubsidy (P : FracDivPlan Buyer Title ι) : Title → ℝ :=
  P.frozenPartGraph.minSubsidy P.A P.rematch

/-- The bonus `β / (8k)` added at every positive title (Section B.4, line 1692); frozen titles
receive no bonus. -/
noncomputable def titleBonus (P : FracDivPlan Buyer Title ι) (l : Title) : ℝ :=
  if P.posTitle l = true then P.β / (8 * Fintype.card Buyer) else 0

/-- The table after adding the supporting subsidies and the positive-title bonus
(Section B.4, lines 1692–1696). Both are constant rates on the bank, so a null row, whose bank
value is zero, sees no change. -/
noncomputable def supportedTable (P : FracDivPlan Buyer Title ι) (i : Buyer) (l : Title) : ℝ :=
  P.A i l + (if P.pos i = true then P.rematchSubsidy l + P.titleBonus l else 0)

end FracDivPlan

/-! ### Numerical facts about `τ_k` -/

/-- `τ_k ≥ 0`. -/
lemma tauK_nonneg (k : ℕ) : 0 ≤ tauK k := by
  unfold tauK
  positivity

/-- For `k ≥ 1`, `τ_k = (1000k)^{-12} ≤ 1 / (10^9 k^3)`. -/
lemma tauK_le (k : ℕ) (hk : 1 ≤ k) : tauK k ≤ 1 / (10 ^ 9 * (k : ℝ) ^ 3) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 ≤ ((1000 : ℝ) * k)⁻¹ := by positivity
  have hx1 : ((1000 : ℝ) * k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hpow : (((1000 : ℝ) * k)⁻¹) ^ 12 ≤ (((1000 : ℝ) * k)⁻¹) ^ 3 :=
    pow_le_pow_of_le_one hx0 hx1 (by norm_num)
  have heq : (((1000 : ℝ) * k)⁻¹) ^ 3 = 1 / (10 ^ 9 * (k : ℝ) ^ 3) := by
    field_simp
    norm_num
  unfold tauK bigN
  push_cast
  linarith

/-- `k² τ_k < 1/8` for `k ≥ 1`: the subsidies supporting the optimized matchings total less than
`β / 8` (Section B.4, lines 1691–1692). -/
lemma sq_mul_tauK_lt (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ 2 * tauK k < 1 / 8 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := tauK_le k hk
  have h1 : (k : ℝ) ^ 2 * tauK k ≤ (k : ℝ) ^ 2 * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (k : ℝ) ^ 2 * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) = 1 / (10 ^ 9 * k) := by
    field_simp
  have h3 : (1 : ℝ) / (10 ^ 9 * k) ≤ 1 / 10 ^ 9 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h4 : (1 : ℝ) / 10 ^ 9 < 1 / 8 := by norm_num
  linarith

/-- `(2k + 1) τ_k ≤ 3 / (40 k)` for `k ≥ 1`: a formerly within-part null title is covered by the
positive-title bonus (Section B.4, line 1695). -/
lemma two_mul_add_one_mul_tauK_le (k : ℕ) (hk : 1 ≤ k) :
    (2 * (k : ℝ) + 1) * tauK k ≤ 3 / (40 * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := tauK_le k hk
  have h1 : (2 * (k : ℝ) + 1) * tauK k ≤ (2 * (k : ℝ) + 1) * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (2 * (k : ℝ) + 1) * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) ≤ 3 / (40 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  linarith

/-- `k τ_k ≤ 1 / 10^9` for `k ≥ 1`. -/
lemma mul_tauK_le (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * tauK k ≤ 1 / 10 ^ 9 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := tauK_le k hk
  have h1 : (k : ℝ) * tauK k ≤ (k : ℝ) * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (k : ℝ) * (1 / (10 ^ 9 * (k : ℝ) ^ 3)) ≤ 1 / 10 ^ 9 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

namespace FracDivPlan

variable {Buyer Title ι : Type*}
variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [DecidableEq ι]

omit [Fintype Buyer] in
/-- A row shortfall is at most `t ≥ 0` when every open rival beats the assigned title by at most `t`. -/
lemma pd1_rowShortfall_le {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (i : Buyer) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ t) :
    G.rowShortfall A M i ≤ t := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun l hl => h l ?_
    exact BipOpenGraph.mem_neighbors.mp hl
  · exact ht

/-- At entry every row of the optimization graph has shortfall at most `τ_k β` under `M₀`:
positive buyers by the within-part bound, null buyers because their only comparison is the frozen
title. -/
lemma pd1_entrance_rowShortfall_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (u : Buyer) :
    P.frozenPartGraph.rowShortfall P.A P.M₀ u ≤ tauK (Fintype.card Buyer) * P.β := by
  have ht : 0 ≤ tauK (Fintype.card Buyer) * P.β :=
    mul_nonneg (tauK_nonneg _) hP.β_pos.le
  refine pd1_rowShortfall_le P.A P.M₀ u ht fun l hl => ?_
  rcases mem_frozenPartGraph_edges.mp hl with ⟨hG, hu, _, hpart⟩ | ⟨_, rfl⟩
  · exact hP.within u hu l hG hpart
  · simpa using ht

/-- The optimization graph has a perfect matching, namely `M₀`. -/
lemma pd1_nonempty (P : FracDivPlan Buyer Title ι) (hP : P.Valid) :
    P.frozenPartGraph.perfectMatchings.Nonempty :=
  ⟨P.M₀, P.M₀_mem_perfectMatchings hP⟩

/-- The optimized matching is a perfect matching of the optimization graph. -/
lemma rematch_mem_perfectMatchings (P : FracDivPlan Buyer Title ι) (hP : P.Valid) :
    P.rematch ∈ P.frozenPartGraph.perfectMatchings :=
  (P.pd1_rematch_spec (P.pd1_nonempty hP)).1

/-- The optimized matching keeps every buyer in her part (Section B.4, line 1690: the matching is
optimized inside each positive part separately). -/
lemma titlePart_rematch (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (i : Buyer) :
    P.titlePart (P.rematch i) = P.part i :=
  (pd1_edge_part_pos ((BipOpenGraph.mem_perfectMatchings.mp
    (P.rematch_mem_perfectMatchings hP)) i)).1

/-- The optimized matching gives positive buyers positive titles and null buyers frozen titles. -/
lemma posTitle_rematch (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (i : Buyer) :
    P.posTitle (P.rematch i) = P.pos i :=
  (pd1_edge_part_pos ((BipOpenGraph.mem_perfectMatchings.mp
    (P.rematch_mem_perfectMatchings hP)) i)).2

/-- Null buyers stay frozen at their assigned titles (Section B.4, line 1689). -/
lemma rematch_of_null (P : FracDivPlan Buyer Title ι) (hP : P.Valid) {i : Buyer}
    (hi : P.pos i = false) : P.rematch i = P.M₀ i := by
  have h := (BipOpenGraph.mem_perfectMatchings.mp (P.rematch_mem_perfectMatchings hP)) i
  rcases mem_frozenPartGraph_edges.mp h with ⟨_, hpos, _, _⟩ | ⟨_, heq⟩
  · rw [hi] at hpos
    exact absurd hpos (by decide)
  · exact heq

/-- By Section A.1 a buyer loses at most `k τ_k β` against her previous title
(Section B.4, lines 1690–1691). -/
lemma rematch_loss_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (i : Buyer) :
    P.A i (P.M₀ i) - P.A i (P.rematch i) ≤
      (Fintype.card Buyer : ℝ) * tauK (Fintype.card Buyer) * P.β := by
  have hne := P.pd1_nonempty hP
  obtain ⟨hmem, hopt⟩ := P.pd1_rematch_spec hne
  have h1 := BipOpenGraph.rematch_loss_le_sum_rowShortfall hne P.A
    (P.M₀_mem_perfectMatchings hP) hmem hopt i
  have h2 : ∑ u : Buyer, P.frozenPartGraph.rowShortfall P.A P.M₀ u ≤
      ∑ _u : Buyer, tauK (Fintype.card Buyer) * P.β :=
    Finset.sum_le_sum fun u _ => P.pd1_entrance_rowShortfall_le hP u
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

/-- The supporting subsidies are nonnegative. -/
lemma rematchSubsidy_nonneg (P : FracDivPlan Buyer Title ι) (l : Title) :
    0 ≤ P.rematchSubsidy l :=
  BipOpenGraph.minSubsidy_nonneg _ _ _ _

/-- Each supporting subsidy is at most `k τ_k β` (Section A.1). -/
lemma rematchSubsidy_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (l : Title) :
    P.rematchSubsidy l ≤ (Fintype.card Buyer : ℝ) * tauK (Fintype.card Buyer) * P.β := by
  have hne := P.pd1_nonempty hP
  obtain ⟨hmem, hopt⟩ := P.pd1_rematch_spec hne
  have h := BipOpenGraph.minSubsidy_le_card_mul hne P.A (P.M₀_mem_perfectMatchings hP) hmem hopt
    (P.pd1_entrance_rowShortfall_le hP) l
  rw [rematchSubsidy]
  linarith

/-- The supporting subsidies total at most `k² τ_k β` (Section A.1). -/
lemma sum_rematchSubsidy_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) :
    ∑ l : Title, P.rematchSubsidy l ≤
      (Fintype.card Buyer : ℝ) ^ 2 * tauK (Fintype.card Buyer) * P.β := by
  have hne := P.pd1_nonempty hP
  obtain ⟨hmem, hopt⟩ := P.pd1_rematch_spec hne
  have h := BipOpenGraph.sum_minSubsidy_le_sq_mul hne P.A (P.M₀_mem_perfectMatchings hP) hmem
    hopt (P.pd1_entrance_rowShortfall_le hP)
  simp only [rematchSubsidy]
  linarith

/-- The subsidies supporting the new matchings total less than `β / 8` over all parts
(Section B.4, lines 1691–1692). -/
lemma sum_rematchSubsidy_lt (P : FracDivPlan Buyer Title ι) (hP : P.Valid)
    (hk : 1 ≤ Fintype.card Buyer) :
    ∑ l : Title, P.rematchSubsidy l < P.β / 8 := by
  have h1 := P.sum_rematchSubsidy_le hP
  have h2 := sq_mul_tauK_lt (Fintype.card Buyer) hk
  have h3 : (Fintype.card Buyer : ℝ) ^ 2 * tauK (Fintype.card Buyer) * P.β < 1 / 8 * P.β :=
    mul_lt_mul_of_pos_right h2 hP.β_pos
  linarith

omit [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [DecidableEq ι] in
/-- The positive-title bonus never exceeds `β / (8k)`. -/
lemma titleBonus_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) (l : Title) :
    P.titleBonus l ≤ P.β / (8 * Fintype.card Buyer) := by
  have hβ := hP.β_pos
  unfold titleBonus
  split_ifs
  · exact le_rfl
  · positivity

/-- All within-part comparisons are supported after adding the subsidies and the bonus
(Section B.4, lines 1692–1693). -/
lemma supportedTable_within_le (P : FracDivPlan Buyer Title ι) (hP : P.Valid) {i : Buyer}
    (hi : P.pos i = true) {l : Title} (hl : (i, l) ∈ P.G.edges) (hlpos : P.posTitle l = true)
    (hpart : P.titlePart l = P.part i) :
    P.supportedTable i l ≤ P.supportedTable i (P.rematch i) := by
  have hne := P.pd1_nonempty hP
  obtain ⟨hmem, hopt⟩ := P.pd1_rematch_spec hne
  have hsupp := BipOpenGraph.isSupportingSubsidy_minSubsidy hne P.A hmem hopt
  have hedge : (i, l) ∈ P.frozenPartGraph.edges :=
    mem_frozenPartGraph_edges.mpr (Or.inl ⟨hl, hi, hlpos, hpart⟩)
  have h := hsupp.2 i l hedge
  have hb : P.titleBonus (P.rematch i) = P.titleBonus l := by
    simp [titleBonus, P.posTitle_rematch hP i, hi, hlpos]
  simp only [supportedTable, hi, ↓reduceIte, hb]
  simp only [rematchSubsidy] at h ⊢
  linarith

/-- Every open outside title trails by at least `β / (20k)` in a positive row
(Section B.4, lines 1693–1696). This covers titles of other parts, which lose at most
`O(k τ_k β)` of their `4β` lead in rematching and supporting, and frozen titles, including a
formerly within-part null title, which is covered by the positive-title bonus. -/
lemma supportedTable_outside_trail (P : FracDivPlan Buyer Title ι) (hP : P.Valid)
    (hk : 1 ≤ Fintype.card Buyer) {i : Buyer} (hi : P.pos i = true) {l : Title}
    (hl : (i, l) ∈ P.G.edges) (hout : ¬ (P.posTitle l = true ∧ P.titlePart l = P.part i)) :
    P.supportedTable i l + P.β / (20 * Fintype.card Buyer) ≤
      P.supportedTable i (P.rematch i) := by
  have hkr : (1 : ℝ) ≤ (Fintype.card Buyer : ℝ) := by exact_mod_cast hk
  have hβ := hP.β_pos
  have hτ0 := tauK_nonneg (Fintype.card Buyer)
  have hτβ : 0 ≤ tauK (Fintype.card Buyer) * P.β := mul_nonneg hτ0 hβ.le
  have hloss := P.rematch_loss_le hP i
  have hpl := P.rematchSubsidy_le hP l
  have hpM := P.rematchSubsidy_nonneg (P.rematch i)
  have hbM : P.titleBonus (P.rematch i) = P.β / (8 * Fintype.card Buyer) := by
    simp [titleBonus, P.posTitle_rematch hP i, hi]
  have h2 := two_mul_add_one_mul_tauK_le (Fintype.card Buyer) hk
  have key : (2 * (Fintype.card Buyer : ℝ) + 1) * tauK (Fintype.card Buyer) * P.β ≤
      3 / (40 * (Fintype.card Buyer : ℝ)) * P.β :=
    mul_le_mul_of_nonneg_right h2 hβ.le
  simp only [supportedTable, hi, ↓reduceIte]
  rw [hbM]
  by_cases hpart : P.titlePart l = P.part i
  · have hnotpos : P.posTitle l = false := by
      cases h : P.posTitle l
      · rfl
      · exact absurd ⟨h, hpart⟩ hout
    have hbl : P.titleBonus l = 0 := by simp [titleBonus, hnotpos]
    rw [hbl]
    have hw := hP.within i hi l hl hpart
    have hid : P.β / (8 * (Fintype.card Buyer : ℝ)) =
        P.β / (20 * (Fintype.card Buyer : ℝ)) + 3 / (40 * (Fintype.card Buyer : ℝ)) * P.β := by
      field_simp
      ring
    nlinarith
  · have hlead := hP.lead i hi l hl hpart
    have hbl := P.titleBonus_le hP l
    have h3 : 3 / (40 * (Fintype.card Buyer : ℝ)) * P.β ≤ 3 / 40 * P.β := by
      apply mul_le_mul_of_nonneg_right _ hβ.le
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h4 : P.β / (20 * (Fintype.card Buyer : ℝ)) ≤ P.β / 20 :=
      div_le_div_of_nonneg_left hβ.le (by norm_num) (by nlinarith)
    nlinarith

/-- Null rows see no change (Section B.4, line 1696). -/
lemma supportedTable_null (P : FracDivPlan Buyer Title ι) {i : Buyer} (hi : P.pos i = false)
    (l : Title) : P.supportedTable i l = P.A i l := by
  simp [supportedTable, hi]

/-- **Within-part rematching and subsidy addition** (Section B.4, lines 1689–1696).
Freeze the null buyers at their assigned titles and optimize the planned matching inside each
positive part. Then
1. the new matching keeps parts, gives positive buyers positive titles and leaves null buyers at
   their assigned titles;
2. a positive buyer loses at most `k τ_k β` against her previous title;
3. the supporting subsidies are nonnegative, at most `k τ_k β` each, and total at most
   `k² τ_k β < β / 8`;
4. after adding the subsidies and `β / (8k)` at each positive title, all within-part comparisons
   are supported;
5. every open outside title, including a frozen one, trails by at least `β / (20k)` in a positive
   row;
6. null rows see no change. -/
theorem rematch_spec (P : FracDivPlan Buyer Title ι) (hP : P.Valid)
    (hk : 1 ≤ Fintype.card Buyer) :
    (P.rematch ∈ P.frozenPartGraph.perfectMatchings ∧
      (∀ i, P.titlePart (P.rematch i) = P.part i) ∧
      (∀ i, P.posTitle (P.rematch i) = P.pos i) ∧
      (∀ i, P.pos i = false → P.rematch i = P.M₀ i)) ∧
    (∀ i, P.pos i = true → P.A i (P.M₀ i) - P.A i (P.rematch i) ≤
      (Fintype.card Buyer : ℝ) * tauK (Fintype.card Buyer) * P.β) ∧
    ((∀ l, 0 ≤ P.rematchSubsidy l) ∧
      (∀ l, P.rematchSubsidy l ≤ (Fintype.card Buyer : ℝ) * tauK (Fintype.card Buyer) * P.β) ∧
      (∑ l : Title, P.rematchSubsidy l ≤
        (Fintype.card Buyer : ℝ) ^ 2 * tauK (Fintype.card Buyer) * P.β) ∧
      ∑ l : Title, P.rematchSubsidy l < P.β / 8) ∧
    (∀ i, P.pos i = true → ∀ l, (i, l) ∈ P.G.edges → P.posTitle l = true →
      P.titlePart l = P.part i → P.supportedTable i l ≤ P.supportedTable i (P.rematch i)) ∧
    (∀ i, P.pos i = true → ∀ l, (i, l) ∈ P.G.edges →
      ¬ (P.posTitle l = true ∧ P.titlePart l = P.part i) →
      P.supportedTable i l + P.β / (20 * Fintype.card Buyer) ≤
        P.supportedTable i (P.rematch i)) ∧
    (∀ i, P.pos i = false → ∀ l, P.supportedTable i l = P.A i l) :=
  ⟨⟨P.rematch_mem_perfectMatchings hP, P.titlePart_rematch hP, P.posTitle_rematch hP,
      fun _ hi => P.rematch_of_null hP hi⟩,
    fun i _ => P.rematch_loss_le hP i,
    ⟨P.rematchSubsidy_nonneg, P.rematchSubsidy_le hP, P.sum_rematchSubsidy_le hP,
      P.sum_rematchSubsidy_lt hP hk⟩,
    fun _ hi _ hl hlpos hpart => P.supportedTable_within_le hP hi hl hlpos hpart,
    fun _ hi _ hl hout => P.supportedTable_outside_trail hP hk hi hl hout,
    fun _ hi l => P.supportedTable_null hi l⟩

end FracDivPlan


/-! ### Banks, balancing grants and the pre-rounding cross margin (lines 1698–1714) -/

/-- The cubic `P₀³` dominates `2048 k` when `L₀ ≥ 8`. -/
lemma pd1_P0_cube_ge {L₀ k : ℕ} (hL : 8 ≤ L₀) :
    2048 * (k : ℝ) ≤ (P0 L₀ k) ^ 3 ∧ 0 < P0 L₀ k := by
  have hLr : (8 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP : 8 * ((k : ℝ) + 2) ≤ P0 L₀ k := by
    unfold P0
    nlinarith
  have hP16 : (16 : ℝ) ≤ P0 L₀ k := by nlinarith
  have hsq : (256 : ℝ) ≤ (P0 L₀ k) ^ 2 := by nlinarith
  refine ⟨?_, by linarith⟩
  have h3 : (P0 L₀ k) ^ 3 = (P0 L₀ k) ^ 2 * P0 L₀ k := by ring
  rw [h3]
  nlinarith

/-- Pre-rounding cross margins exceed `20 γ₀` (Section B.4, lines 1698–1714): with
`P₀ = L₀ (k + 2)`, `L₀ ≥ 8` and `γ₀ = β / P₀³`, the trailing margin `β / (20k)` of every open
outside title is larger than `20 γ₀`. -/
theorem twenty_gamma0_lt_trail {L₀ k : ℕ} (hL : 8 ≤ L₀) (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    20 * gamma0 L₀ k β < β / (20 * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hcube, hP⟩ := pd1_P0_cube_ge (k := k) hL
  have hP3 : 0 < (P0 L₀ k) ^ 3 := by positivity
  unfold gamma0
  rw [mul_div_assoc', div_lt_div_iff₀ hP3 (by positivity)]
  nlinarith

/-- The spare left after the subsidies, the positive-title bonuses, the banks at rate `γ₀`, and
the option reserve (Section B.4, lines 1700–1714): if the subsidies total less than `β / 8`, at
most `k` positive titles receive `β / (8k)`, at most `k` parts receive a bank, and the options
cost less than `S / 4`, then more than `3S/8` of the spare remains. Dividing it equally among the
titles gives every title a nonnegative balancing grant. -/
theorem spare_after_banks_gt {L₀ k nparts nposTitles : ℕ} (hL : 8 ≤ L₀) (hk : 1 ≤ k)
    (hparts : nparts ≤ k) (hpt : nposTitles ≤ k) {β S subs opt : ℝ} (hβ : 0 < β)
    (hβS : β ≤ S) (hsubs : subs < β / 8) (hopt : opt < S / 4) :
    3 * S / 8 <
      S - subs - nposTitles * (β / (8 * k)) - nparts * gamma0 L₀ k β - opt := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpartsr : (nparts : ℝ) ≤ k := by exact_mod_cast hparts
  have hptr : (nposTitles : ℝ) ≤ k := by exact_mod_cast hpt
  obtain ⟨hcube, hP⟩ := pd1_P0_cube_ge (k := k) hL
  have hP3 : 0 < (P0 L₀ k) ^ 3 := by positivity
  have hbonus : (nposTitles : ℝ) * (β / (8 * k)) ≤ β / 8 := by
    have h1 : (nposTitles : ℝ) * (β / (8 * k)) ≤ (k : ℝ) * (β / (8 * k)) :=
      mul_le_mul_of_nonneg_right hptr (by positivity)
    have h2 : (k : ℝ) * (β / (8 * k)) = β / 8 := by
      field_simp
    linarith
  have hbanks : (nparts : ℝ) * gamma0 L₀ k β ≤ β / 8 := by
    have hg0 : 0 ≤ gamma0 L₀ k β := by
      unfold gamma0
      positivity
    have h1 : (nparts : ℝ) * gamma0 L₀ k β ≤ (k : ℝ) * gamma0 L₀ k β :=
      mul_le_mul_of_nonneg_right hpartsr hg0
    have h2 : (k : ℝ) * gamma0 L₀ k β ≤ β / 8 := by
      unfold gamma0
      rw [mul_div_assoc', div_le_div_iff₀ hP3 (by norm_num)]
      nlinarith
    linarith
  linarith

/-- Rate accounting for the equal balancing grants (Section B.4, lines 1700–1714): if the plan's
title rates and its spare sum to one, then the new title rates (old rate, subsidy, bonus and an
equal share of the remaining spare), the `nparts` banks at rate `γ` and the option reserve again
sum to one. -/
theorem rates_sum_to_one {Title : Type*} [Fintype Title] [Nonempty Title]
    (f subsidy bonus : Title → ℝ) (S γ opt : ℝ) (nparts : ℕ) (hsum : ∑ l, f l + S = 1) :
    ∑ l, (f l + subsidy l + bonus l +
        (S - ∑ l, subsidy l - ∑ l, bonus l - nparts * γ - opt) / Fintype.card Title) +
      nparts * γ + opt = 1 := by
  have hcard : (Fintype.card Title : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  linarith

/-- The equal balancing grants add the same constant to every title, so they preserve every
comparison (Section B.4, lines 1712–1714). -/
theorem const_shift_preserves_margin {Buyer Title : Type*} (T : Buyer → Title → ℝ) (c : ℝ)
    (i : Buyer) (l l' : Title) :
    (T i l + c) - (T i l' + c) = T i l - T i l' := by
  ring

namespace FracDivPlan

variable {Buyer Title ι : Type*}
variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [DecidableEq ι]

omit [DecidableEq Buyer] [DecidableEq Title] [DecidableEq ι] in
/-- There are at most `k` positive titles: the planned matching is a bijection. -/
lemma card_posTitle_le (P : FracDivPlan Buyer Title ι) :
    (Finset.univ.filter (fun l : Title => P.posTitle l = true)).card ≤ Fintype.card Buyer := by
  calc (Finset.univ.filter (fun l : Title => P.posTitle l = true)).card
      ≤ (Finset.univ : Finset Title).card := Finset.card_filter_le _ _
    _ = Fintype.card Buyer := by rw [Finset.card_univ, Fintype.card_congr P.M₀]

omit [DecidableEq Buyer] [DecidableEq Title] [DecidableEq ι] in
/-- The positive-title bonuses total `(#positive titles) · β / (8k)`. -/
lemma sum_titleBonus (P : FracDivPlan Buyer Title ι) :
    ∑ l : Title, P.titleBonus l =
      (Finset.univ.filter (fun l : Title => P.posTitle l = true)).card *
        (P.β / (8 * Fintype.card Buyer)) := by
  unfold titleBonus
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Pre-rounding cross margin** (Section B.4, lines 1693–1714): with `L₀ ≥ 8`, every open
outside title, frozen or in another part, trails a positive buyer's optimized title by more than
`20 γ₀` in the supported table. The equal balancing grants preserve this margin
(`const_shift_preserves_margin`). -/
theorem outside_margin_gt_twenty_gamma0 (P : FracDivPlan Buyer Title ι) (hP : P.Valid)
    (hk : 1 ≤ Fintype.card Buyer) {L₀ : ℕ} (hL : 8 ≤ L₀) {i : Buyer} (hi : P.pos i = true)
    {l : Title} (hl : (i, l) ∈ P.G.edges)
    (hout : ¬ (P.posTitle l = true ∧ P.titlePart l = P.part i)) :
    P.supportedTable i l + 20 * gamma0 L₀ (Fintype.card Buyer) P.β <
      P.supportedTable i (P.rematch i) := by
  have h1 := P.supportedTable_outside_trail hP hk hi hl hout
  have h2 := twenty_gamma0_lt_trail (L₀ := L₀) hL hk hP.β_pos
  linarith

/-- The spare after subsidies, bonuses, banks and an option reserve `opt < S / 4` exceeds
`3S/8` for the actual plan (Section B.4, lines 1700–1714). -/
theorem plan_spare_after_banks_gt (P : FracDivPlan Buyer Title ι) (hP : P.Valid)
    (hk : 1 ≤ Fintype.card Buyer) {L₀ nparts : ℕ} (hL : 8 ≤ L₀)
    (hparts : nparts ≤ Fintype.card Buyer) {opt : ℝ} (hopt : opt < P.S / 4) :
    3 * P.S / 8 <
      P.S - ∑ l : Title, P.rematchSubsidy l - ∑ l : Title, P.titleBonus l -
        nparts * gamma0 L₀ (Fintype.card Buyer) P.β - opt := by
  rw [P.sum_titleBonus]
  exact spare_after_banks_gt hL hk hparts P.card_posTitle_le hP.β_pos hP.β_le_S
    (P.sum_rematchSubsidy_lt hP hk) hopt

end FracDivPlan

end WithinPartRematch


/-! ### Section B.4: the separating statistic built from recorded prefixes (lines 1753–1762) -/

section GridStatistic

/-- The `g`-th of `G` equally spaced grid values in `[0, 1]`, namely `g / (G - 1)`
(Section B.4, lines 1754–1755). -/
noncomputable def gridVal (G : ℕ) (g : Fin G) : ℝ := ((g : ℕ) : ℝ) / ((G : ℝ) - 1)

/-- Every grid value lies in `[0, 1]`. -/
lemma gridVal_mem_Icc {G : ℕ} (g : Fin G) : gridVal G g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gridVal
  have hg : (g : ℕ) + 1 ≤ G := g.isLt
  rcases Nat.lt_or_ge G 2 with hG | hG
  · have h0 : (g : ℕ) = 0 := by omega
    simp [h0]
  · have hpos : (0 : ℝ) < (G : ℝ) - 1 := by
      have : (2 : ℝ) ≤ G := by exact_mod_cast hG
      linarith
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
    have : ((g : ℕ) : ℝ) + 1 ≤ G := by exact_mod_cast hg
    linarith

/-- The normalized mean `(1 / m₀) ∑_j c_j P_j` of the averaged statistic
`Q = (1 / m₀) ∑_j c_j 1_{prefix_j}`, for a buyer whose normalized prefix readings are `P`
(Section B.4, lines 1754–1758). -/
noncomputable def gridMean {m₀ G : ℕ} (c : Fin m₀ → Fin G) (P : Fin m₀ → ℝ) : ℝ :=
  (∑ j, gridVal G (c j) * P j) / m₀

/-- When the prefix readings lie in `[0, 1]`, so does the grid mean (Section B.4, line 1758). -/
lemma gridMean_mem_Icc {m₀ G : ℕ} (hm : 1 ≤ m₀) (c : Fin m₀ → Fin G) {P : Fin m₀ → ℝ}
    (hP : ∀ j, P j ∈ Set.Icc (0 : ℝ) 1) : gridMean c P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gridMean
  have hm_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have hterm : ∀ j, gridVal G (c j) * P j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    obtain ⟨hg0, hg1⟩ := gridVal_mem_Icc (c j)
    obtain ⟨hp0, hp1⟩ := hP j
    exact ⟨mul_nonneg hg0 hp0, by nlinarith⟩
  have hsum0 : 0 ≤ ∑ j, gridVal G (c j) * P j := Finset.sum_nonneg fun j _ => (hterm j).1
  have hsum1 : ∑ j, gridVal G (c j) * P j ≤ m₀ := by
    calc ∑ j, gridVal G (c j) * P j ≤ ∑ _j : Fin m₀, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hterm j).2
      _ = m₀ := by simp
  exact ⟨div_nonneg hsum0 hm_pos.le, (div_le_one hm_pos).mpr hsum1⟩

/-- The difference of two grid means is the grid mean of the difference. -/
lemma pd2_gridMean_sub {m₀ G : ℕ} (c : Fin m₀ → Fin G) (P₁ P₂ : Fin m₀ → ℝ) :
    gridMean c P₁ - gridMean c P₂ = (∑ l, gridVal G (c l) * (P₁ l - P₂ l)) / m₀ := by
  unfold gridMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Bad tuples for one pair** (Section B.4, lines 1756–1758): if two buyers differ by at least
`w` on the recorded prefix `j`, then among the `G^{m₀}` coefficient tuples at most
`G^{m₀} (2 m₀ d / w + 2 / G)` give grid means closer than `d`. With all other coefficients fixed,
the difference is affine in `c_j` with slope at least `w / (m₀ (G - 1))` per grid step, so at most
`2 d m₀ (G - 1) / w + 1` values of `c_j` are bad. -/
lemma pd2_card_bad_le {m₀ G : ℕ} (hm : 1 ≤ m₀) (hG : 2 ≤ G) (P₁ P₂ : Fin m₀ → ℝ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) (j : Fin m₀) (hj : w ≤ |P₁ j - P₂ j|) :
    (((Finset.univ : Finset (Fin m₀ → Fin G)).filter
        (fun c => |gridMean c P₁ - gridMean c P₂| < d)).card : ℝ) ≤
      (G : ℝ) ^ m₀ * (2 * m₀ * d / w + 2 / G) := by
  classical
  set bad := (Finset.univ : Finset (Fin m₀ → Fin G)).filter
    (fun c => |gridMean c P₁ - gridMean c P₂| < d) with hbad_def
  have hG_pos_nat : 0 < G := by omega
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos_nat
  have hG1_pos : (0 : ℝ) < (G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ G := by exact_mod_cast hG
    linarith
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm
  let Rest := {l : Fin m₀ // l ≠ j}
  let eFib : (Rest → Fin G) × Fin G ≃ (Fin m₀ → Fin G) :=
    { toFun := fun p l => if h : l = j then p.2 else p.1 ⟨l, h⟩
      invFun := fun α => (fun r => α r.1, α j)
      left_inv := fun ⟨β, g⟩ => by
        ext r
        · simp [r.2]
        · simp
      right_inv := fun α => by
        ext l
        by_cases h : l = j
        · subst h; simp
        · simp [h] }
  let Δ : Fin m₀ → ℝ := fun l => P₁ l - P₂ l
  let D : (Fin m₀ → Fin G) → ℝ := fun c => (∑ l, gridVal G (c l) * Δ l) / m₀
  have hbad_iff : ∀ c, c ∈ bad ↔ |D c| < d := by
    intro c
    simp [hbad_def, D, Δ, pd2_gridMean_sub]
  have hD_diff : ∀ (β : Rest → Fin G) (g₁ g₂ : Fin G),
      D (eFib (β, g₂)) - D (eFib (β, g₁)) = (gridVal G g₂ - gridVal G g₁) * Δ j / m₀ := by
    intro β g₁ g₂
    simp only [D]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [eFib]; ring
    · intro l _ hl
      simp [eFib, hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  let W : ℝ := 2 * m₀ * d * ((G : ℝ) - 1) / w
  have hW_nn : 0 ≤ W := by
    dsimp [W]; exact div_nonneg (by positivity) hw.le
  let slice : (Rest → Fin G) → Finset (Fin G) := fun β =>
    Finset.univ.filter (fun g : Fin G => eFib (β, g) ∈ bad)
  have hslice_le : ∀ β, ((slice β).card : ℝ) ≤ W + 1 := by
    intro β
    by_cases hne : (slice β).Nonempty
    · let gmin : Fin G := (slice β).min' hne
      let gmax : Fin G := (slice β).max' hne
      have hmin_mem : gmin ∈ slice β := Finset.min'_mem _ hne
      have hmax_mem : gmax ∈ slice β := Finset.max'_mem _ hne
      have hbmin : |D (eFib (β, gmin))| < d :=
        (hbad_iff _).mp (Finset.mem_filter.mp hmin_mem).2
      have hbmax : |D (eFib (β, gmax))| < d :=
        (hbad_iff _).mp (Finset.mem_filter.mp hmax_mem).2
      have hle_val : (gmin : ℕ) ≤ (gmax : ℕ) :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ hmax_mem)
      have hspan : |(gridVal G gmax - gridVal G gmin) * Δ j / m₀| < 2 * d := by
        rw [← hD_diff β gmin gmax]
        calc |D (eFib (β, gmax)) - D (eFib (β, gmin))|
            ≤ |D (eFib (β, gmax))| + |D (eFib (β, gmin))| := abs_sub _ _
          _ < d + d := add_lt_add hbmax hbmin
          _ = 2 * d := by ring
      have hgv : gridVal G gmax - gridVal G gmin =
          (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) / ((G : ℝ) - 1) := by
        unfold gridVal
        rw [Nat.cast_sub hle_val, sub_div]
      have hdiff_nn : (0 : ℝ) ≤ (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hΔ_pos : 0 < |Δ j| := lt_of_lt_of_le hw hj
      have hkey : (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) ≤ W := by
        rw [hgv, abs_div, abs_mul, abs_of_nonneg (div_nonneg hdiff_nn hG1_pos.le),
          abs_of_pos hm_pos] at hspan
        have h1 : (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) * |Δ j| < 2 * d * m₀ * ((G : ℝ) - 1) := by
          have h2 := (div_lt_iff₀ hm_pos).mp hspan
          rw [div_mul_eq_mul_div, div_lt_iff₀ hG1_pos] at h2
          nlinarith
        have h3 : (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) * w ≤ 2 * d * m₀ * ((G : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_left hj hdiff_nn
          linarith
        dsimp [W]
        rw [le_div_iff₀ hw]
        linarith
      let box : Finset (Fin G) := Finset.univ.filter
        (fun g : Fin G => (gmin : ℕ) ≤ g ∧ (g : ℕ) ≤ gmax)
      have hsub : slice β ⊆ box := by
        intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ g,
          Fin.le_iff_val_le_val.mp (Finset.min'_le _ g hg),
          Fin.le_iff_val_le_val.mp (Finset.le_max' _ g hg)⟩
      have hbox : box.card ≤ (gmax : ℕ) - gmin + 1 := by
        have himg : box.image (fun g : Fin G => (g : ℕ) - gmin) ⊆
            Finset.range ((gmax : ℕ) - gmin + 1) := by
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          have := (Finset.mem_filter.mp hg).2
          rw [Finset.mem_range]; omega
        have hinj : Set.InjOn (fun g : Fin G => (g : ℕ) - gmin) (box : Set (Fin G)) := by
          intro g₁ h₁ g₂ h₂ he
          have a1 := (Finset.mem_filter.mp h₁).2
          have a2 := (Finset.mem_filter.mp h₂).2
          exact Fin.ext (by simp only at he; omega)
        calc box.card = (box.image (fun g : Fin G => (g : ℕ) - gmin)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card himg
          _ = _ := Finset.card_range _
      have hc : (slice β).card ≤ (gmax : ℕ) - gmin + 1 := (Finset.card_le_card hsub).trans hbox
      have hc' : ((slice β).card : ℝ) ≤ (((gmax : ℕ) - (gmin : ℕ) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp; linarith
  have hbad_card : bad.card = ∑ β : Rest → Fin G, (slice β).card := by
    let pre : Finset ((Rest → Fin G) × Fin G) := Finset.univ.filter (fun p => eFib p ∈ bad)
    have hmap : pre.map eFib.toEmbedding = bad := by
      ext α
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, pre, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hα => ⟨eFib.symm α, by simpa using hα, by simp⟩⟩
    rw [← hmap, Finset.card_map]
    have hprod : pre = Finset.univ.biUnion (fun β : Rest → Fin G =>
        (slice β).image (fun g => (β, g))) := by
      ext ⟨β, g⟩
      simp [pre, slice]
    rw [hprod, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun β _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro β₁ _ β₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨g₂, _, he⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj he).1.symm
  have hRest : Fintype.card (Rest → Fin G) * G = G ^ m₀ := by
    have h1 : Fintype.card ((Rest → Fin G) × Fin G) = Fintype.card (Fin m₀ → Fin G) :=
      Fintype.card_congr eFib
    simpa [Fintype.card_prod] using h1
  have hRest_r : (Fintype.card (Rest → Fin G) : ℝ) * G = (G : ℝ) ^ m₀ := by
    exact_mod_cast hRest
  have htot : (bad.card : ℝ) ≤ (Fintype.card (Rest → Fin G) : ℝ) * (W + 1) := by
    rw [hbad_card, Nat.cast_sum]
    calc ∑ β : Rest → Fin G, ((slice β).card : ℝ) ≤ ∑ _β : Rest → Fin G, (W + 1) :=
          Finset.sum_le_sum fun β _ => hslice_le β
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcR_nn : (0 : ℝ) ≤ (Fintype.card (Rest → Fin G) : ℝ) := Nat.cast_nonneg _
  have hW1 : W + 1 ≤ (G : ℝ) * (2 * m₀ * d / w + 2 / G) := by
    have hWle : W ≤ (G : ℝ) * (2 * m₀ * d / w) := by
      dsimp [W]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hw]
      have : 0 ≤ 2 * (m₀ : ℝ) * d := by positivity
      nlinarith
    have h2 : (G : ℝ) * (2 / G) = 2 := by field_simp
    nlinarith
  calc (bad.card : ℝ) ≤ (Fintype.card (Rest → Fin G) : ℝ) * (W + 1) := htot
    _ ≤ (Fintype.card (Rest → Fin G) : ℝ) * ((G : ℝ) * (2 * m₀ * d / w + 2 / G)) :=
        mul_le_mul_of_nonneg_left hW1 hcR_nn
    _ = (G : ℝ) ^ m₀ * (2 * m₀ * d / w + 2 / G) := by rw [← hRest_r]; ring

/-- **The averaged statistic separates every required pair** (Section B.4, lines 1754–1762):
if each listed pair of buyers differs by at least `w` on some recorded prefix, and the union bound
`#pairs · (2 m₀ d / w + 2 / G) < 1` holds, then some choice of grid coefficients
`c : Fin m₀ → Fin G` makes the normalized means of `Q = (1 / m₀) ∑_j c_j 1_{prefix_j}` differ by
at least `d` on every listed pair. -/
theorem exists_grid_separating_coeffs {Buyer : Type*} [Fintype Buyer] [DecidableEq Buyer]
    {m₀ G : ℕ} (hm : 1 ≤ m₀) (hG : 2 ≤ G) (P : Buyer → Fin m₀ → ℝ)
    (pairs : Finset (Buyer × Buyer)) {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ pairs, ∃ j, w ≤ |P x.1 j - P x.2 j|)
    (hunion : (pairs.card : ℝ) * (2 * m₀ * d / w + 2 / G) < 1) :
    ∃ c : Fin m₀ → Fin G, ∀ x ∈ pairs, d ≤ |gridMean c (P x.1) - gridMean c (P x.2)| := by
  classical
  let badOf : Buyer × Buyer → Finset (Fin m₀ → Fin G) := fun x =>
    (Finset.univ : Finset (Fin m₀ → Fin G)).filter
      (fun c => |gridMean c (P x.1) - gridMean c (P x.2)| < d)
  let allBad := pairs.biUnion badOf
  have hG_pos : (0 : ℝ) < (G : ℝ) := by
    have : 0 < G := by omega
    exact_mod_cast this
  have hGm_pos : (0 : ℝ) < (G : ℝ) ^ m₀ := pow_pos hG_pos m₀
  have hlt : (allBad.card : ℝ) < (G : ℝ) ^ m₀ := by
    have h1 : (allBad.card : ℝ) ≤ ∑ x ∈ pairs, ((badOf x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ x ∈ pairs, ((badOf x).card : ℝ) ≤ (G : ℝ) ^ m₀ * (2 * m₀ * d / w + 2 / G) := by
      intro x hx
      obtain ⟨j, hj⟩ := hsep x hx
      exact pd2_card_bad_le hm hG (P x.1) (P x.2) hw hd j hj
    calc (allBad.card : ℝ) ≤ ∑ x ∈ pairs, ((badOf x).card : ℝ) := h1
      _ ≤ ∑ _x ∈ pairs, (G : ℝ) ^ m₀ * (2 * m₀ * d / w + 2 / G) := Finset.sum_le_sum h2
      _ = (G : ℝ) ^ m₀ * ((pairs.card : ℝ) * (2 * m₀ * d / w + 2 / G)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < (G : ℝ) ^ m₀ * 1 := mul_lt_mul_of_pos_left hunion hGm_pos
      _ = (G : ℝ) ^ m₀ := mul_one _
  have hlt' : allBad.card < (Finset.univ : Finset (Fin m₀ → Fin G)).card := by
    have huniv : ((Finset.univ : Finset (Fin m₀ → Fin G)).card : ℝ) = (G : ℝ) ^ m₀ := by simp
    rw [← huniv] at hlt
    exact_mod_cast hlt
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  refine ⟨c, fun x hx => ?_⟩
  by_contra hneg
  push Not at hneg
  exact hc (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hneg⟩⟩)


/-- **The separating statistic at the parameters of Section B.4** (lines 1754–1762): with
`P₀ = L₀ (k + 2)`, a grid of `P₀^6` values, at most `k` recorded prefixes, at most `k²` pairs,
pairs separated by `η / P₀^{a₀}` on some prefix, the averaged statistic separates every pair by
`d = η / P₀^{a₀ + 7}` in normalized means. -/
theorem exists_grid_separating_coeffs_P0 {Buyer : Type*} [Fintype Buyer] [DecidableEq Buyer]
    {k L₀ a₀ m₀ : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L₀) (hm : 1 ≤ m₀) (hmk : m₀ ≤ k)
    (P : Buyer → Fin m₀ → ℝ) (pairs : Finset (Buyer × Buyer)) (hpairs : pairs.card ≤ k ^ 2)
    {η : ℝ} (hη : 0 < η)
    (hsep : ∀ x ∈ pairs, ∃ j, η / P0 L₀ k ^ a₀ ≤ |P x.1 j - P x.2 j|) :
    ∃ c : Fin m₀ → Fin ((L₀ * (k + 2)) ^ 6), ∀ x ∈ pairs,
      η / P0 L₀ k ^ (a₀ + 7) ≤ |gridMean c (P x.1) - gridMean c (P x.2)| := by
  set Q := P0 L₀ k with hQ
  have hL_r : (2 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ_ge : 2 * ((k : ℝ) + 2) ≤ Q := by
    rw [hQ, P0]; nlinarith
  have hQ_pos : (0 : ℝ) < Q := by linarith
  have hkQ : (k : ℝ) ≤ Q := by linarith
  have hG2 : 2 ≤ (L₀ * (k + 2)) ^ 6 := by
    have h1 : 2 ≤ L₀ * (k + 2) := by nlinarith
    calc 2 ≤ L₀ * (k + 2) := h1
      _ ≤ (L₀ * (k + 2)) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hGcast : (((L₀ * (k + 2)) ^ 6 : ℕ) : ℝ) = Q ^ 6 := by
    rw [hQ, P0]; push_cast; ring
  have hw : 0 < η / Q ^ a₀ := div_pos hη (pow_pos hQ_pos _)
  have hd : 0 ≤ η / Q ^ (a₀ + 7) := (div_pos hη (pow_pos hQ_pos _)).le
  refine exists_grid_separating_coeffs hm hG2 P pairs hw hd hsep ?_
  rw [hGcast]
  have hfirst : 2 * (m₀ : ℝ) * (η / Q ^ (a₀ + 7)) / (η / Q ^ a₀) = 2 * m₀ / Q ^ 7 := by
    rw [pow_add]
    field_simp
  rw [hfirst]
  have hm_r : (m₀ : ℝ) ≤ Q := le_trans (by exact_mod_cast hmk) hkQ
  have hQ6 : (0 : ℝ) < Q ^ 6 := pow_pos hQ_pos 6
  have hterm : 2 * (m₀ : ℝ) / Q ^ 7 + 2 / Q ^ 6 ≤ 4 / Q ^ 6 := by
    have h7 : 2 * (m₀ : ℝ) / Q ^ 7 ≤ 2 / Q ^ 6 := by
      rw [div_le_div_iff₀ (pow_pos hQ_pos 7) hQ6]
      have : Q ^ 7 = Q * Q ^ 6 := by ring
      rw [this]; nlinarith
    have h44 : (4 : ℝ) / Q ^ 6 = 2 / Q ^ 6 + 2 / Q ^ 6 := by ring
    linarith
  have hp_r : (pairs.card : ℝ) ≤ Q ^ 2 := by
    have : (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hpairs
    nlinarith
  calc (pairs.card : ℝ) * (2 * m₀ / Q ^ 7 + 2 / Q ^ 6) ≤ Q ^ 2 * (4 / Q ^ 6) :=
        mul_le_mul hp_r hterm (by positivity) (by positivity)
    _ = 4 / Q ^ 4 := by field_simp
    _ < 1 := by
        rw [div_lt_one (pow_pos hQ_pos 4)]
        have h6 : (6 : ℝ) ≤ Q := by linarith
        have : (6 : ℝ) ^ 4 ≤ Q ^ 4 := by gcongr
        nlinarith

end GridStatistic


/-! ### Section B.4: a central empty gap among all buyers (lines 1764–1768) -/

section CentralSubgap

/-- **An empty consecutive gap** (pigeonhole): if `a < b` both belong to a finite set `T` of reals,
then two elements `lo < hi` of `T` between them leave no element of `T` strictly between, and
`b - a ≤ (|T| - 1)(hi - lo)`. -/
lemma pd2_exists_empty_gap (n : ℕ) : ∀ (T : Finset ℝ), T.card = n → ∀ {a b : ℝ},
    a ∈ T → b ∈ T → a < b →
    ∃ lo hi : ℝ, lo ∈ T ∧ hi ∈ T ∧ a ≤ lo ∧ lo < hi ∧ hi ≤ b ∧
      b - a ≤ ((T.card : ℝ) - 1) * (hi - lo) ∧ ∀ t ∈ T, ¬ (lo < t ∧ t < hi) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn a b ha hb hab
  classical
  let L := T.filter (· < b)
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, hab⟩
  have hLne : L.Nonempty := ⟨a, haL⟩
  set a' := L.max' hLne with ha'_def
  have ha'L : a' ∈ L := Finset.max'_mem _ _
  have ha'T : a' ∈ T := (Finset.mem_filter.mp ha'L).1
  have ha'b : a' < b := (Finset.mem_filter.mp ha'L).2
  have haa' : a ≤ a' := Finset.le_max' _ a haL
  have hempty : ∀ t ∈ T, ¬ (a' < t ∧ t < b) := by
    rintro t ht ⟨h1, h2⟩
    have : t ≤ a' := Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht, h2⟩)
    linarith
  have hcard2 : 2 ≤ T.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact hb
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hab.ne] at this
  have hN : (1 : ℝ) ≤ (T.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T.card := by exact_mod_cast hcard2
    linarith
  by_cases hcase : b - a ≤ ((T.card : ℝ) - 1) * (b - a')
  · exact ⟨a', b, ha'T, hb, haa', ha'b, le_rfl, hcase, hempty⟩
  · push Not at hcase
    have haa'_lt : a < a' := by
      rcases eq_or_lt_of_le haa' with h | h
      · exfalso
        rw [← h] at hcase
        have hba : 0 < b - a := by linarith
        nlinarith
      · exact h
    have hT' : (T.erase b).card = n - 1 := by rw [Finset.card_erase_of_mem hb, hn]
    have hlt : n - 1 < n := by omega
    obtain ⟨lo, hi, hlo, hhi, hal, hlh, hha', hgap, hemp⟩ :=
      ih (n - 1) hlt (T.erase b) hT' (Finset.mem_erase.mpr ⟨hab.ne, ha⟩)
        (Finset.mem_erase.mpr ⟨ha'b.ne, ha'T⟩) haa'_lt
    refine ⟨lo, hi, Finset.mem_of_mem_erase hlo, Finset.mem_of_mem_erase hhi, hal, hlh,
      hha'.trans ha'b.le, ?_, ?_⟩
    · have hcard' : (((T.erase b).card : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hb, Nat.cast_sub (by omega)]
        simp
      rw [hcard'] at hgap
      by_contra hcon
      push Not at hcon
      set N : ℝ := (T.card : ℝ) - 1
      set w : ℝ := hi - lo
      have hw : 0 < w := by simp only [w]; linarith
      have h1 : N * (a' - a) ≤ N * ((N - 1) * w) :=
        mul_le_mul_of_nonneg_left hgap (by linarith)
      have h2 : N * ((N - 1) * w) ≤ (N - 1) * (b - a) := by
        have : (N - 1) * (N * w) ≤ (N - 1) * (b - a) :=
          mul_le_mul_of_nonneg_left hcon.le (by linarith)
        nlinarith
      nlinarith
    · rintro t ht ⟨h1, h2⟩
      by_cases htb : t = b
      · subst htb; linarith
      · exact hemp t (Finset.mem_erase.mpr ⟨htb, ht⟩) ⟨h1, h2⟩

/-- **A central empty gap among all buyers** (Section B.4, lines 1764–1768): if at least two
representatives have pairwise `Q`-means at least `d` apart, then the gap between the two middle
representatives contains an interval `(lo, hi)` of width at least `d / (p + 1)` that contains no
buyer's `Q`-mean (`p` the number of buyers), and each side keeps at least a third of the
representatives. -/
theorem exists_central_subgap {Buyer : Type*} [Fintype Buyer] [DecidableEq Buyer]
    (q : Buyer → ℝ) (Rep : Finset Buyer) (hr : 2 ≤ Rep.card) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a ∈ Rep, ∀ b ∈ Rep, a ≠ b → d ≤ |q a - q b|) :
    ∃ lo hi : ℝ, lo < hi ∧ d / ((Fintype.card Buyer : ℝ) + 1) ≤ hi - lo ∧
      (∀ i, q i ≤ lo ∨ hi ≤ q i) ∧
      Rep.card ≤ 3 * (Rep.filter (fun a => q a ≤ lo)).card ∧
      Rep.card ≤ 3 * (Rep.filter (fun a => hi ≤ q a)).card := by
  classical
  have hinj : Set.InjOn q Rep := by
    intro x hx y hy hxy
    by_contra hne
    have := hsep x hx y hy hne
    rw [hxy, sub_self, abs_zero] at this
    linarith
  set r := Rep.card with hr_def
  let S := Rep.image q
  have hS : S.card = r := Finset.card_image_of_injOn hinj
  let e := S.orderEmbOfFin hS
  let j0 : Fin r := ⟨r / 2 - 1, by omega⟩
  let j1 : Fin r := ⟨r / 2, by omega⟩
  have hj01 : j0 < j1 := by
    rw [Fin.lt_def]; simp only [j0, j1]; omega
  set a := e j0 with ha_def
  set b := e j1 with hb_def
  have hab : a < b := e.strictMono hj01
  have haS : a ∈ S := Finset.orderEmbOfFin_mem S hS j0
  have hbS : b ∈ S := Finset.orderEmbOfFin_mem S hS j1
  have hdab : d ≤ b - a := by
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp haS
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hbS
    have hxy : y ≠ x := by
      intro h; rw [h] at hyb; rw [← hxa, ← hyb] at hab; exact lt_irrefl _ hab
    have := hsep y hy x hx hxy
    rw [hxa, hyb, abs_of_pos (by linarith)] at this
    exact this
  let T : Finset ℝ := Finset.univ.image q
  have haT : a ∈ T := by
    obtain ⟨x, _, hxa⟩ := Finset.mem_image.mp haS
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hxa⟩
  have hbT : b ∈ T := by
    obtain ⟨x, _, hxb⟩ := Finset.mem_image.mp hbS
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hxb⟩
  obtain ⟨lo, hi, -, -, hal, hlh, hhb, hgap, hemp⟩ :=
    pd2_exists_empty_gap T.card T rfl haT hbT hab
  have hTcard : (T.card : ℝ) ≤ Fintype.card Buyer := by
    have : T.card ≤ Fintype.card Buyer := by
      calc T.card ≤ (Finset.univ : Finset Buyer).card := Finset.card_image_le
        _ = Fintype.card Buyer := Finset.card_univ
    exact_mod_cast this
  have hw : 0 < hi - lo := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card Buyer : ℝ) + 1 := by positivity
  refine ⟨lo, hi, hlh, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hk1]
    have h1 : ((T.card : ℝ) - 1) * (hi - lo) ≤ ((Fintype.card Buyer : ℝ) + 1) * (hi - lo) :=
      mul_le_mul_of_nonneg_right (by linarith) hw.le
    linarith
  · intro i
    by_contra h
    push Not at h
    exact hemp (q i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) ⟨h.1, h.2⟩
  · -- at least `r / 2` representatives lie at or below `a ≤ lo`
    have hsub : (Finset.Iic j0).map e.toEmbedding ⊆ (Rep.filter (fun x => q x ≤ lo)).image q := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S hS j
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hjS
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, hxe⟩
      have : e j ≤ a := e.monotone (Finset.mem_Iic.mp hj)
      have h' : q x = e j := hxe
      linarith
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Iic] at hc
    have hc2 : ((Rep.filter (fun x => q x ≤ lo)).image q).card ≤
        (Rep.filter (fun x => q x ≤ lo)).card := Finset.card_image_le
    simp only [j0] at hc
    omega
  · have hsub : (Finset.Ici j1).map e.toEmbedding ⊆ (Rep.filter (fun x => hi ≤ q x)).image q := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S hS j
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hjS
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, hxe⟩
      have : b ≤ e j := e.monotone (Finset.mem_Ici.mp hj)
      have h' : q x = e j := hxe
      linarith
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Ici] at hc
    have hc2 : ((Rep.filter (fun x => hi ≤ q x)).image q).card ≤
        (Rep.filter (fun x => hi ≤ q x)).card := Finset.card_image_le
    simp only [j1] at hc
    omega

end CentralSubgap


/-! ### Section B.1: a basis with coefficients bounded by one (lines 1416–1420) -/

section BoundedBasis

/-- The span of the columns of a matrix `A : Row → Col → ℝ`, as functions on the rows. -/
def pd2_colSpace {Row Col : Type*} (A : Row → Col → ℝ) : Submodule ℝ (Row → ℝ) :=
  Submodule.span ℝ (Set.range (fun j : Col => fun i : Row => A i j))

/-- If `r` vectors on `Row` are linearly independent, their rows span `Fin r → ℝ`. -/
private lemma pd2_span_transpose_eq_top
    {Row : Type*} [Fintype Row] {r : ℕ} {v : Fin r → Row → ℝ}
    (hli : LinearIndependent ℝ v) :
    Submodule.span ℝ (Set.range (fun i : Row => fun b : Fin r => v b i)) = ⊤ := by
  classical
  let S := Submodule.span ℝ (Set.range (fun i : Row => fun b : Fin r => v b i))
  by_contra hne
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ0, hφS⟩ := Submodule.exists_le_ker_of_lt_top S hlt
  let c : Fin r → ℝ := fun b => φ (Pi.single b 1)
  have hc_comb : ∑ b : Fin r, c b • v b = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    let w : Fin r → ℝ := fun b => v b i
    have hw_mem : w ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hφw : φ w = 0 := hφS hw_mem
    have hw_eq : w = ∑ b : Fin r, w b • Pi.single b (1 : ℝ) := by
      ext b'; simp [w, Finset.sum_apply, Pi.single_apply]
    rw [hw_eq, map_sum] at hφw
    simpa [c, map_smul, smul_eq_mul, mul_comm] using hφw
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp hli c hc_comb)
  apply hφ0
  ext b
  simpa using congrFun hc0 b

/-- A square matrix with linearly independent rows has nonzero determinant. -/
private lemma pd2_det_ne_zero_of_rows
    {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hli : LinearIndependent ℝ (fun a : Fin r => fun b : Fin r => M a b)) :
    M.det ≠ 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    let bM : Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let L : Matrix (Fin r) (Fin r) ℝ := fun b₁ a => bM.repr (Pi.single b₁ 1) a
    have hLM : L * M = 1 := by
      ext b₁ b₂
      have hrepr : (∑ a : Fin r, (bM.repr (Pi.single b₁ 1) a) • M a) = Pi.single b₁ (1 : ℝ) := by
        simpa [bM] using bM.sum_repr (Pi.single b₁ (1 : ℝ))
      have hb₂ := congrFun hrepr b₂
      simp only [Matrix.mul_apply, Matrix.one_apply]
      simpa [L, Pi.single_apply, eq_comm] using hb₂
    have hdet : L.det * M.det = 1 := by
      rw [← Matrix.det_mul, hLM, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet

/-- Some `r × r` submatrix is nonsingular, where `r` is the dimension of the column span. -/
private lemma pd2_exists_nonsingular_submatrix
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) :
    ∃ (eI : Fin (Module.finrank ℝ (pd2_colSpace A)) → Row)
      (eK : Fin (Module.finrank ℝ (pd2_colSpace A)) → Col),
      Matrix.det (fun a b => A (eI a) (eK b)) ≠ 0 := by
  classical
  set r := Module.finrank ℝ (pd2_colSpace A)
  let colSet : Set (Row → ℝ) := Set.range (fun j : Col => fun i : Row => A i j)
  obtain ⟨B_cols, hB_sub, hB_span_eq, hB_li⟩ := exists_linearIndependent ℝ colSet
  have hB_fin : B_cols.Finite := (Set.finite_range _).subset hB_sub
  let _instB : Fintype B_cols := hB_fin.fintype
  let bCol : Module.Basis B_cols ℝ
      (Submodule.span ℝ (Set.range (Subtype.val : B_cols → Row → ℝ))) :=
    Module.Basis.span hB_li
  have hcardK : Fintype.card B_cols = r := by
    have h1 := Module.finrank_eq_card_basis bCol
    rw [Subtype.range_coe, hB_span_eq] at h1
    exact h1.symm
  let equivK : Fin r ≃ B_cols := (Fintype.equivFinOfCardEq hcardK).symm
  have heK_ex : ∀ b : Fin r, ∃ j : Col, (fun i : Row => A i j) = (equivK b).1 :=
    fun b => hB_sub (equivK b).2
  let eK : Fin r → Col := fun b => Classical.choose (heK_ex b)
  have heK_spec : ∀ b : Fin r, (fun i : Row => A i (eK b)) = (equivK b).1 :=
    fun b => Classical.choose_spec (heK_ex b)
  have hli_v : LinearIndependent ℝ (fun b : Fin r => fun i : Row => A i (eK b)) := by
    have hcomp : (fun b : Fin r => fun i : Row => A i (eK b)) =
        ((↑) : B_cols → Row → ℝ) ∘ equivK := by
      ext b i; exact congrFun (heK_spec b) i
    rw [hcomp]
    exact hB_li.comp equivK equivK.injective
  have htop := pd2_span_transpose_eq_top hli_v
  let rowSet : Set (Fin r → ℝ) := Set.range (fun i : Row => fun b : Fin r => A i (eK b))
  obtain ⟨B_rows, hR_sub, hR_span_eq, hR_li⟩ := exists_linearIndependent ℝ rowSet
  have hR_top : Submodule.span ℝ (Set.range (Subtype.val : B_rows → Fin r → ℝ)) = ⊤ := by
    rw [Subtype.range_coe, hR_span_eq]
    exact htop
  have hR_fin : B_rows.Finite := (Set.finite_range _).subset hR_sub
  let _instR : Fintype B_rows := hR_fin.fintype
  let bRow : Module.Basis B_rows ℝ (Fin r → ℝ) :=
    Module.Basis.mk hR_li (by rw [hR_top])
  have hcardI : Fintype.card B_rows = r := by
    have h1 := Module.finrank_eq_card_basis bRow
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let equivI : Fin r ≃ B_rows := (Fintype.equivFinOfCardEq hcardI).symm
  have heI_ex : ∀ a : Fin r, ∃ i : Row, (fun b : Fin r => A i (eK b)) = (equivI a).1 :=
    fun a => hR_sub (equivI a).2
  let eI : Fin r → Row := fun a => Classical.choose (heI_ex a)
  have heI_spec : ∀ a : Fin r, (fun b : Fin r => A (eI a) (eK b)) = (equivI a).1 :=
    fun a => Classical.choose_spec (heI_ex a)
  have hli_rows : LinearIndependent ℝ (fun a : Fin r => fun b : Fin r => A (eI a) (eK b)) := by
    have hcomp : (fun a : Fin r => fun b : Fin r => A (eI a) (eK b)) =
        ((↑) : B_rows → Fin r → ℝ) ∘ equivI := by
      ext a b; exact congrFun (heI_spec a) b
    rw [hcomp]
    exact hR_li.comp equivI equivI.injective
  exact ⟨eI, eK, pd2_det_ne_zero_of_rows hli_rows⟩

/-- **Maximal-determinant basis** (Section B.1, lines 1416–1420): choosing `r` rows and `r`
columns that maximize the absolute determinant, Cramer's rule expresses every column of `A` as a
combination of the chosen columns with coefficients of absolute value at most one. -/
private lemma pd2_exists_cramer_basis
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) :
    ∃ (eK : Fin (Module.finrank ℝ (pd2_colSpace A)) ↪ Col)
      (coeff : Col → Fin (Module.finrank ℝ (pd2_colSpace A)) → ℝ),
      (∀ (j : Col) b, |coeff j b| ≤ 1) ∧
      (∀ (j : Col) (i : Row), A i j = ∑ b, coeff j b * A i (eK b)) := by
  classical
  set r := Module.finrank ℝ (pd2_colSpace A) with hr_def
  obtain ⟨eI₀, eK₀, hdet₀⟩ := pd2_exists_nonsingular_submatrix A
  let score : (Fin r → Row) × (Fin r → Col) → ℝ :=
    fun p => |Matrix.det (fun a b : Fin r => A (p.1 a) (p.2 b))|
  obtain ⟨⟨eI, eK⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ score ⟨(eI₀, eK₀), Finset.mem_univ _⟩
  let M : Matrix (Fin r) (Fin r) ℝ := fun a b => A (eI a) (eK b)
  have hdet_pos : 0 < |M.det| :=
    lt_of_lt_of_le (abs_pos.mpr hdet₀) (hmax (eI₀, eK₀) (Finset.mem_univ _))
  have hdet_ne : M.det ≠ 0 := abs_pos.mp hdet_pos
  have hinjK : Function.Injective eK := by
    intro b₁ b₂ hEq
    by_contra hne
    have hz : M.det = 0 := Matrix.det_zero_of_column_eq hne (fun a => by simp [M, hEq])
    exact hdet_ne hz
  let coeff : Col → Fin r → ℝ :=
    fun j b => (M.cramer (fun a => A (eI a) j) b) / M.det
  have hcoeff_le : ∀ (j : Col) (b : Fin r), |coeff j b| ≤ 1 := by
    intro j b
    let eK' : Fin r → Col := Function.update eK b j
    have hupd : (fun a b' : Fin r => A (eI a) (eK' b')) =
        M.updateCol b (fun a => A (eI a) j) := by
      ext a b'
      by_cases hb : b' = b
      · subst hb; simp [eK', M, Matrix.updateCol]
      · simp [eK', M, Matrix.updateCol, hb]
    have hle : |M.cramer (fun a => A (eI a) j) b| ≤ |M.det| := by
      rw [Matrix.cramer_apply, ← hupd]
      exact hmax (eI, eK') (Finset.mem_univ _)
    dsimp [coeff]
    rw [abs_div]
    exact (div_le_one hdet_pos).mpr hle
  have hmul_zero : ∀ c : Fin r → ℝ, M.mulVec c = 0 → c = 0 := by
    intro c hc
    have h1 := congrArg M.adjugate.mulVec hc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdet_ne
  have hcomb : ∀ (j : Col) (i : Row), A i j = ∑ b : Fin r, coeff j b * A i (eK b) := by
    by_cases hr0 : r = 0
    · intro j i
      have hbot : pd2_colSpace A = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : (fun i' : Row => A i' j) ∈ pd2_colSpace A :=
        Submodule.subset_span ⟨j, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hA0 : A i j = 0 := congrFun hmem i
      have hsum0 : (∑ b : Fin r, coeff j b * A i (eK b)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        exact False.elim (by have := b.isLt; omega)
      rw [hA0, hsum0]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
      let u : Fin r → pd2_colSpace A :=
        fun b => ⟨fun i => A i (eK b), Submodule.subset_span ⟨eK b, rfl⟩⟩
      let res : pd2_colSpace A →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun w a => w.1 (eI a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hli_u : LinearIndependent ℝ u := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hres : res (∑ b : Fin r, c b • u b) = 0 := by rw [hc, map_zero]
        have hmv : M.mulVec c = 0 := by
          ext a
          have ha := congrFun hres a
          simpa [res, u, M, Matrix.mulVec, dotProduct, mul_comm] using ha
        exact fun b => congrFun (hmul_zero c hmv) b
      let bCol : Module.Basis (Fin r) ℝ (pd2_colSpace A) :=
        basisOfLinearIndependentOfCardEqFinrank hli_u (by simp [r])
      intro j i
      let col_j : pd2_colSpace A := ⟨fun i' => A i' j, Submodule.subset_span ⟨j, rfl⟩⟩
      let approx_j : pd2_colSpace A := ∑ b : Fin r, coeff j b • u b
      have hres_eq : res approx_j = res col_j := by
        have hcram := Matrix.mulVec_cramer M (fun a => A (eI a) j)
        ext a
        have ha := congrFun hcram a
        dsimp [Matrix.mulVec, dotProduct] at ha
        have hdiv : (∑ b : Fin r, M a b * M.cramer (fun a' => A (eI a') j) b) / M.det =
            A (eI a) j := by
          rw [ha, mul_div_cancel_left₀ _ hdet_ne]
        rw [Finset.sum_div] at hdiv
        simpa [res, approx_j, col_j, u, coeff, M, mul_div_assoc, mul_comm] using hdiv
      let diff : pd2_colSpace A := approx_j - col_j
      have hdiff_repr : diff = ∑ b : Fin r, (bCol.repr diff b) • u b := by
        simpa [bCol] using (bCol.sum_repr diff).symm
      have hres_diff : res diff = 0 := by
        simp [diff, hres_eq]
      rw [hdiff_repr] at hres_diff
      have hmv : M.mulVec (bCol.repr diff) = 0 := by
        ext a
        have ha := congrFun hres_diff a
        simpa [res, u, M, Matrix.mulVec, dotProduct, mul_comm] using ha
      have hrepr0 : (bCol.repr diff : Fin r → ℝ) = 0 := hmul_zero _ hmv
      have hdiff0 : diff = 0 := by
        rw [hdiff_repr]
        simp [show ∀ b, bCol.repr diff b = 0 from fun b => congrFun hrepr0 b]
      have hEq : col_j = approx_j := (sub_eq_zero.mp hdiff0).symm
      have hval : (pd2_colSpace A).subtype col_j =
          (pd2_colSpace A).subtype (∑ b : Fin r, coeff j b • u b) :=
        congrArg (pd2_colSpace A).subtype hEq
      rw [map_sum] at hval
      have hi := congrFun hval i
      simpa [col_j, u] using hi
  exact ⟨⟨eK, hinjK⟩, coeff, hcoeff_le, hcomb⟩

/-- **A basis of the column span with coefficients bounded by one** (Section B.1,
lines 1416–1420): if the columns of `A` span a space of dimension at most `B`, some set `K` of at
most `B` columns expresses every column of `A` with coefficients of absolute value at most one
(choose `K` and a set of rows maximizing the absolute determinant and apply Cramer's rule). -/
theorem exists_bounded_coeff_basis {Row Col : Type*} [Fintype Row] [Fintype Col] [DecidableEq Col]
    (A : Row → Col → ℝ) {B : ℕ}
    (hB : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Col => fun i : Row => A i j)) ≤ B) :
    ∃ (K : Finset Col) (c : Col → Col → ℝ), K.card ≤ B ∧ (∀ j l, |c j l| ≤ 1) ∧
      ∀ j i, A i j = ∑ l ∈ K, c j l * A i l := by
  classical
  obtain ⟨eK, coeff, hcoeff, hcomb⟩ := pd2_exists_cramer_basis A
  let K : Finset Col := Finset.univ.map eK
  let c : Col → Col → ℝ := fun j l =>
    if hl : ∃ b, eK b = l then coeff j (Classical.choose hl) else 0
  refine ⟨K, c, ?_, ?_, ?_⟩
  · have : K.card = Module.finrank ℝ (pd2_colSpace A) := by simp [K]
    rw [this]; exact hB
  · intro j l
    dsimp [c]
    split_ifs with hl
    · exact hcoeff j _
    · simp
  · intro j i
    rw [hcomb j i]
    dsimp [K]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hk : ∃ b', eK b' = eK b := ⟨b, rfl⟩
    have hchoose : Classical.choose hk = b := eK.injective (Classical.choose_spec hk)
    dsimp [c]
    simp only [hk, ↓reduceDIte, hchoose]

end BoundedBasis


/-! ### Section B.1: the dimension of the targets on the remaining cake (lines 1420–1423) -/

section TargetDimension

/-- The span of a finite set of vectors has dimension at most its cardinality. -/
private lemma pd2_finrank_span_finset_le
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (S : Finset V) :
    Module.finrank ℝ (Submodule.span ℝ (S : Set V)) ≤ S.card := by
  classical
  let T : (S → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ x : S, c x • x.1
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp [Finset.smul_sum, mul_smul] }
  have hsub : Submodule.span ℝ (S : Set V) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    intro v hv
    refine ⟨Pi.single ⟨v, hv⟩ (1 : ℝ), ?_⟩
    simp [T, Pi.single_apply]
  calc
    Module.finrank ℝ (Submodule.span ℝ (S : Set V))
      ≤ Module.finrank ℝ (LinearMap.range T) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (S → ℝ) := LinearMap.finrank_range_le T
    _ = S.card := by simp

/-- **The targets and the constant span at most `d₀ + h + 2` dimensions** (Section B.1,
lines 1420–1423): divide the waiting rates `f_j` (`j ∈ J'`) by their common positive denominator
`F = ∑_{l ∈ J'} f_l`, using the equal fraction `1 / |J'|` where `F` vanishes. If the
non-exceptional rates lie in a space `W` of dimension at most `d₀` and at most `h` exceptional
colors wait, then these targets together with the constant `1` span at most `d₀ + h + 2`
dimensions. Indeed, division by the common denominator preserves dimension, while the values on
the zero set of `F` and the constant add at most two. -/
theorem finrank_span_one_and_targets_le {Color Row : Type*} [Fintype Row] [DecidableEq Color]
    (J' Exc : Finset Color) (f : Color → Row → ℝ) (W : Submodule ℝ (Row → ℝ)) (d₀ h : ℕ)
    (hW : Module.finrank ℝ W ≤ d₀) (hfW : ∀ j ∈ J', j ∉ Exc → f j ∈ W)
    (hExc : (J' ∩ Exc).card ≤ h) :
    Module.finrank ℝ (Submodule.span ℝ (insert (fun _ : Row => (1:ℝ))
      ((fun j r => if (∑ l ∈ J', f l r) = 0 then 1 / (J'.card : ℝ) else
        f j r / ∑ l ∈ J', f l r) '' (J' : Set Color)))) ≤ d₀ + h + 2 := by
  classical
  let F : Row → ℝ := fun r => ∑ l ∈ J', f l r
  let c₀ : ℝ := 1 / (J'.card : ℝ)
  let φ : Color → Row → ℝ := fun j r => if F r = 0 then c₀ else f j r / F r
  change Module.finrank ℝ (Submodule.span ℝ (insert (fun _ : Row => (1:ℝ))
    (φ '' (J' : Set Color)))) ≤ d₀ + h + 2
  let scalePos : (Row → ℝ) →ₗ[ℝ] (Row → ℝ) :=
    { toFun := fun u r => if F r = 0 then 0 else u r / F r
      map_add' := fun u v => by
        ext r; by_cases hF : F r = 0 <;> simp [hF, add_div]
      map_smul' := fun a u => by
        ext r; by_cases hF : F r = 0 <;> simp [hF, mul_div_assoc] }
  let constOne : Row → ℝ := fun _ => 1
  let indZero : Row → ℝ := fun r => if F r = 0 then 1 else 0
  let bW := Module.finBasis ℝ W
  let G_base : Finset (Row → ℝ) := {constOne, indZero}
  let G_W : Finset (Row → ℝ) := Finset.univ.image (fun i => scalePos (bW i).1)
  let G_exc : Finset (Row → ℝ) := (J' ∩ Exc).image (fun j => scalePos (f j))
  let G_all : Finset (Row → ℝ) := (G_base ∪ G_W) ∪ G_exc
  have hsub : Submodule.span ℝ (insert constOne (φ '' (↑J' : Set Color))) ≤
      Submodule.span ℝ (G_all : Set (Row → ℝ)) := by
    rw [Submodule.span_le]
    rintro g (rfl | ⟨j, hjJ, rfl⟩)
    · refine Submodule.subset_span ?_
      simp [G_all, G_base]
    · have hdecomp : φ j = c₀ • indZero + scalePos (f j) := by
        ext r
        by_cases hF : F r = 0 <;> simp [φ, indZero, scalePos, hF]
      rw [hdecomp]
      have hind : c₀ • indZero ∈ Submodule.span ℝ (G_all : Set (Row → ℝ)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G_all, G_base]))
      refine add_mem hind ?_
      by_cases hjE : j ∈ Exc
      · refine Submodule.subset_span ?_
        have hmem : scalePos (f j) ∈ G_exc :=
          Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr ⟨hjJ, hjE⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ hmem)
      · let w : W := ⟨f j, hfW j hjJ hjE⟩
        have hw : (w : Row → ℝ) = ∑ i, (bW.repr w i) • (bW i).1 := by
          have h1 : (∑ i, (bW.repr w i) • bW i) = w := bW.sum_repr w
          have h2 := congrArg (W.subtype) h1.symm
          rw [map_sum] at h2
          simpa using h2
        have hsw : scalePos (f j) = ∑ i, (bW.repr w i) • scalePos (bW i).1 := by
          change scalePos (w : Row → ℝ) = _
          rw [hw, map_sum]
          simp [map_smul]
        rw [hsw]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hmem : scalePos (bW i).1 ∈ G_W := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have hcard : G_all.card ≤ d₀ + h + 2 := by
    have hc1 : G_base.card ≤ 2 := Finset.card_le_two
    have hc2 : G_W.card ≤ d₀ := by
      calc
        G_W.card ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ W))).card := Finset.card_image_le
        _ = Module.finrank ℝ W := by simp
        _ ≤ d₀ := hW
    have hc3 : G_exc.card ≤ h := Finset.card_image_le.trans hExc
    calc
      G_all.card ≤ (G_base ∪ G_W).card + G_exc.card := Finset.card_union_le _ _
      _ ≤ (G_base.card + G_W.card) + G_exc.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (2 + d₀) + h := by omega
      _ = d₀ + h + 2 := by omega
  exact (Submodule.finrank_mono hsub).trans ((pd2_finrank_span_finset_le G_all).trans hcard)

end TargetDimension


/-! ## Section B.4: The two option families after a restart (lines 1771–1800)

After a restart the rounding of Section B.1 also produces `p` copies of each of two option
families `X` and `Y`, with rates `Λ (1 ± (Q - c₀) / 4)`. This part records how one piece of each
buyer's pair separates the buyers. In each family we take a maximum-weight assignment with
supporting subtractive prices, form the premium `θ_i` of the best net `X` value over the best
net `Y` value, cut the sorted premiums around the median rank into a block, and choose the
primary family of every buyer. The remaining copies become second pieces whose raw shortfall is
at most `7 η`. -/

section OptionFamilies

variable {PB : Type*} [Fintype PB] [DecidableEq PB]

/-! ### Maximum-weight assignment and subtractive prices within one family -/

/-- The complete bipartite graph between the buyers and the `p` copies of one option family
(Section B.4, line 1785: "take a maximum-weight assignment to the `p` buyers"). -/
def famGraph (PB : Type*) [Fintype PB] : BipOpenGraph PB (Fin (Fintype.card PB)) :=
  ⟨Finset.univ⟩

omit [DecidableEq PB] in
lemma pd3_mem_famGraph (i : PB) (a : Fin (Fintype.card PB)) : (i, a) ∈ (famGraph PB).edges :=
  Finset.mem_univ _

lemma pd3_famGraph_nonempty : (famGraph PB).perfectMatchings.Nonempty :=
  ⟨Fintype.equivFin PB, BipOpenGraph.mem_perfectMatchings.mpr fun i => pd3_mem_famGraph i _⟩

/-- A maximum-weight assignment of the `p` copies of a family with raw values `T` to the `p`
buyers (Section B.4, line 1785). -/
noncomputable def famAssign (T : PB → Fin (Fintype.card PB) → ℝ) : PB ≃ Fin (Fintype.card PB) :=
  Classical.choose ((famGraph PB).exists_max_matching pd3_famGraph_nonempty T)

lemma famAssign_mem (T : PB → Fin (Fintype.card PB) → ℝ) :
    famAssign T ∈ (famGraph PB).perfectMatchings :=
  (Classical.choose_spec ((famGraph PB).exists_max_matching pd3_famGraph_nonempty T)).1

/-- `famAssign T` is a maximum-weight assignment. -/
lemma famAssign_opt (T : PB → Fin (Fintype.card PB) → ℝ) :
    BipOpenGraph.matchingScore T (famAssign T) =
      (famGraph PB).maxMatchingScore pd3_famGraph_nonempty T :=
  (Classical.choose_spec ((famGraph PB).exists_max_matching pd3_famGraph_nonempty T)).2

/-- The minimum additive subsidies supporting `famAssign T` (Section A.1). -/
noncomputable def famSubsidy (T : PB → Fin (Fintype.card PB) → ℝ) :
    Fin (Fintype.card PB) → ℝ :=
  (famGraph PB).minSubsidy T (famAssign T)

/-- The largest supporting subsidy of the family (`0` when there are no copies). -/
noncomputable def famSubsidyMax (T : PB → Fin (Fintype.card PB) → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Fintype.card PB))).Nonempty then
    Finset.univ.sup' h (famSubsidy T)
  else 0

/-- Supporting subtractive prices of minimum zero, `π_a = max_b s_b - s_a` for the minimum
supporting subsidies `s` (Section B.4, lines 1785–1786). -/
noncomputable def famPrice (T : PB → Fin (Fintype.card PB) → ℝ)
    (a : Fin (Fintype.card PB)) : ℝ :=
  famSubsidyMax T - famSubsidy T a

/-- A buyer's best net value in a family: the raw value of her assigned copy minus its price
(Section B.4, line 1787). -/
noncomputable def famNet (T : PB → Fin (Fintype.card PB) → ℝ) (i : PB) : ℝ :=
  T i (famAssign T i) - famPrice T (famAssign T i)

lemma pd3_famSubsidyMax_eq (T : PB → Fin (Fintype.card PB) → ℝ) (a : Fin (Fintype.card PB)) :
    famSubsidyMax T = Finset.univ.sup' ⟨a, Finset.mem_univ a⟩ (famSubsidy T) := by
  simp [famSubsidyMax, show (Finset.univ : Finset (Fin (Fintype.card PB))).Nonempty from
    ⟨a, Finset.mem_univ a⟩]

/-- Subtractive prices are nonnegative. -/
theorem famPrice_nonneg (T : PB → Fin (Fintype.card PB) → ℝ) (a : Fin (Fintype.card PB)) :
    0 ≤ famPrice T a := by
  rw [famPrice, pd3_famSubsidyMax_eq T a, sub_nonneg]
  exact Finset.le_sup' (famSubsidy T) (Finset.mem_univ a)

/-- Some copy has price zero (a free copy), as soon as there is a copy. -/
theorem exists_famPrice_eq_zero (T : PB → Fin (Fintype.card PB) → ℝ)
    (a : Fin (Fintype.card PB)) : ∃ a₀, famPrice T a₀ = 0 := by
  obtain ⟨a₀, -, ha₀⟩ :=
    Finset.exists_mem_eq_sup' (⟨a, Finset.mem_univ a⟩ : (Finset.univ : Finset _).Nonempty)
      (famSubsidy T)
  refine ⟨a₀, ?_⟩
  rw [famPrice, pd3_famSubsidyMax_eq T a, ha₀, sub_self]

/-- The prices support the assignment: every buyer's assigned copy maximizes raw value minus
price in its family (Section B.4, lines 1785–1786). -/
theorem famPrice_supporting (T : PB → Fin (Fintype.card PB) → ℝ) (i : PB)
    (a : Fin (Fintype.card PB)) :
    T i a - famPrice T a ≤ T i (famAssign T i) - famPrice T (famAssign T i) := by
  have hsupp := (famGraph PB).isSupportingSubsidy_minSubsidy pd3_famGraph_nonempty T
    (famAssign_mem T) (famAssign_opt T)
  have h := hsupp.2 i a (pd3_mem_famGraph i a)
  simp only [famPrice, famSubsidy] at h ⊢
  linarith

lemma pd3_le_famNet (T : PB → Fin (Fintype.card PB) → ℝ) (i : PB)
    (a : Fin (Fintype.card PB)) : T i a - famPrice T a ≤ famNet T i :=
  famPrice_supporting T i a

/-- Every price is at most `2E` when every raw value lies within `e i ≤ E` of a common
target of its reader (Section B.4, line 1786: "by comparison with a free copy"). -/
theorem famPrice_le (T : PB → Fin (Fintype.card PB) → ℝ) (t e : PB → ℝ) {E : ℝ}
    (hT : ∀ i a, |T i a - t i| ≤ e i) (he : ∀ i, e i ≤ E) (a : Fin (Fintype.card PB)) :
    famPrice T a ≤ 2 * E := by
  obtain ⟨a₀, ha₀⟩ := exists_famPrice_eq_zero T a
  set i := (famAssign T).symm a
  have hsup := famPrice_supporting T i a₀
  have hia : famAssign T i = a := (famAssign T).apply_symm_apply a
  rw [hia, ha₀] at hsup
  have h1 := hT i a
  have h2 := hT i a₀
  have h3 := he i
  rw [abs_le] at h1 h2
  linarith

/-- A family's net maximum lies between the smallest and largest raw values, so it is within
`e i` of the common target (Section B.4, lines 1788–1789). -/
theorem abs_famNet_sub_le (T : PB → Fin (Fintype.card PB) → ℝ) (t e : PB → ℝ)
    (hT : ∀ i a, |T i a - t i| ≤ e i) (i : PB) : |famNet T i - t i| ≤ e i := by
  obtain ⟨a₀, ha₀⟩ := exists_famPrice_eq_zero T (famAssign T i)
  have hlow := pd3_le_famNet T i a₀
  rw [ha₀, sub_zero] at hlow
  have hpr := famPrice_nonneg T (famAssign T i)
  have h1 := hT i a₀
  have h2 := hT i (famAssign T i)
  rw [abs_le] at h1 h2 ⊢
  unfold famNet at hlow ⊢
  constructor <;> linarith

/-! ### The option data and the premiums -/

/-- The values produced by rounding the two option families after a restart, in parent bank
units (Section B.4, lines 1771–1784). There are `p = |PB|` positive buyers and `p` copies of
each family; `X i a` and `Y i a` are buyer `i`'s raw values of the copies, `q i` her normalized
`Q`-mean, `c₀` the score at rank `⌈p/2⌉`, `Λ` the option scale, `η` and `δ` the ordinary and
designated rounding accuracies, `d` the separation of the statistic `Q`, and `Des` the
designated buyers. -/
structure OptionData (PB : Type*) [Fintype PB] where
  X : PB → Fin (Fintype.card PB) → ℝ
  Y : PB → Fin (Fintype.card PB) → ℝ
  q : PB → ℝ
  c₀ : ℝ
  Λ : ℝ
  η : ℝ
  δ : ℝ
  d : ℝ
  Des : Finset PB

namespace OptionData

variable (D : OptionData PB)

/-- The rounding accuracy of buyer `i`: `δ` for designated buyers and `η` otherwise. -/
def err (i : PB) : ℝ := if i ∈ D.Des then D.δ else D.η

/-- The block threshold `g = Λ d / (8 p)` (Section B.4, line 1793). -/
noncomputable def g : ℝ := D.Λ * D.d / (8 * (Fintype.card PB : ℝ))

/-- The hypotheses on the rounded options (Section B.4, lines 1771–1793). The accuracies come
from the rounding of Section B.1, the median condition says that `c₀` is the score at rank
`⌈p/2⌉ = (p + 1) / 2`, the separation of designated buyers comes from the statistic `Q`, and the
last two conditions are the parameter inequalities `Λd/2 - 4δ > pg` and `pg ≤ η`. -/
structure Valid : Prop where
  card_pos : 1 ≤ Fintype.card PB
  δ_nonneg : 0 ≤ D.δ
  δ_le_η : D.δ ≤ D.η
  Λ_pos : 0 < D.Λ
  d_pos : 0 < D.d
  accX : ∀ i a, |D.X i a - D.Λ * (1 + (D.q i - D.c₀) / 4)| ≤ D.err i
  accY : ∀ i a, |D.Y i a - D.Λ * (1 - (D.q i - D.c₀) / 4)| ≤ D.err i
  median_lt : (Finset.univ.filter (fun i => D.q i < D.c₀)).card < (Fintype.card PB + 1) / 2
  median_le : (Fintype.card PB + 1) / 2 ≤ (Finset.univ.filter (fun i => D.q i ≤ D.c₀)).card
  sepDes : ∀ i ∈ D.Des, ∀ j ∈ D.Des, i ≠ j → D.d ≤ |D.q i - D.q j|
  param_sep : 4 * D.δ < 3 * D.Λ * D.d / 8
  param_g : D.Λ * D.d / 8 ≤ D.η

/-- The best net value of buyer `i` in the `X` family. -/
noncomputable def netX (i : PB) : ℝ := famNet D.X i

/-- The best net value of buyer `i` in the `Y` family. -/
noncomputable def netY (i : PB) : ℝ := famNet D.Y i

/-- The premium `θ_i`: buyer `i`'s best net value in `X` minus her best net value in `Y`
(Section B.4, line 1787). -/
noncomputable def premium (i : PB) : ℝ := D.netX i - D.netY i

variable {D}

lemma pd3_err_le (hD : D.Valid) (i : PB) : D.err i ≤ D.η := by
  unfold err; split_ifs
  · exact hD.δ_le_η
  · exact le_rfl

lemma pd3_err_nonneg (hD : D.Valid) (i : PB) : 0 ≤ D.err i := by
  unfold err; split_ifs
  · exact hD.δ_nonneg
  · exact hD.δ_nonneg.trans hD.δ_le_η

lemma pd3_η_nonneg (hD : D.Valid) : 0 ≤ D.η := hD.δ_nonneg.trans hD.δ_le_η

lemma pd3_g_pos (hD : D.Valid) : 0 < D.g := by
  have hp : (0 : ℝ) < Fintype.card PB := by exact_mod_cast hD.card_pos
  unfold g
  have := mul_pos hD.Λ_pos hD.d_pos
  positivity

lemma pd3_card_mul_g (hD : D.Valid) : (Fintype.card PB : ℝ) * D.g = D.Λ * D.d / 8 := by
  have hp : (Fintype.card PB : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card PB := by exact_mod_cast hD.card_pos
    exact this.ne'
  unfold g
  field_simp

lemma pd3_g_le_η (hD : D.Valid) : D.g ≤ D.η := by
  have hp : (1 : ℝ) ≤ Fintype.card PB := by exact_mod_cast hD.card_pos
  have h1 := pd3_card_mul_g hD
  have h2 := hD.param_g
  have hg := (pd3_g_pos hD).le
  nlinarith

/-- **Prices (a).** In each family the subtractive prices are nonnegative, some copy is free,
the prices support the maximum-weight assignment, and every price is at most `2η` by comparison
with a free copy (Section B.4, lines 1785–1786). -/
theorem option_prices (hD : D.Valid) :
    (∀ a, 0 ≤ famPrice D.X a ∧ famPrice D.X a ≤ 2 * D.η) ∧
    (∀ a, 0 ≤ famPrice D.Y a ∧ famPrice D.Y a ≤ 2 * D.η) ∧
    ((∃ a₀, famPrice D.X a₀ = 0) ∧ (∃ a₀, famPrice D.Y a₀ = 0)) ∧
    (∀ i a, D.X i a - famPrice D.X a ≤ D.X i (famAssign D.X i) - famPrice D.X (famAssign D.X i)) ∧
    (∀ i a, D.Y i a - famPrice D.Y a ≤ D.Y i (famAssign D.Y i) - famPrice D.Y (famAssign D.Y i)) :=
  ⟨fun a => ⟨famPrice_nonneg _ a, famPrice_le _ _ _ hD.accX (pd3_err_le hD) a⟩,
   fun a => ⟨famPrice_nonneg _ a, famPrice_le _ _ _ hD.accY (pd3_err_le hD) a⟩,
   ⟨exists_famPrice_eq_zero _ ⟨0, hD.card_pos⟩, exists_famPrice_eq_zero _ ⟨0, hD.card_pos⟩⟩,
   famPrice_supporting _, famPrice_supporting _⟩

/-- **Net values (b).** Each family's best net value is within the buyer's accuracy of the
family's rate integral (Section B.4, lines 1788–1789). -/
theorem abs_netX_sub_le (hD : D.Valid) (i : PB) :
    |D.netX i - D.Λ * (1 + (D.q i - D.c₀) / 4)| ≤ D.err i :=
  abs_famNet_sub_le D.X _ D.err hD.accX i

/-- **Net values (b)** for the `Y` family. -/
theorem abs_netY_sub_le (hD : D.Valid) (i : PB) :
    |D.netY i - D.Λ * (1 - (D.q i - D.c₀) / 4)| ≤ D.err i :=
  abs_famNet_sub_le D.Y _ D.err hD.accY i

/-- **Premiums (c).** `|θ_i - Λ (q_i - c₀) / 2| ≤ 2 err_i`, i.e. `2η`, and `2δ` for designated
buyers (Section B.4, lines 1789–1792). -/
theorem abs_premium_sub_le (hD : D.Valid) (i : PB) :
    |D.premium i - D.Λ * (D.q i - D.c₀) / 2| ≤ 2 * D.err i := by
  have h1 := abs_netX_sub_le hD i
  have h2 := abs_netY_sub_le hD i
  rw [abs_le] at h1 h2 ⊢
  unfold premium
  constructor <;> nlinarith

lemma pd3_premium_le (hD : D.Valid) (i : PB) :
    D.premium i ≤ D.Λ * (D.q i - D.c₀) / 2 + 2 * D.η := by
  have h := (abs_le.mp (abs_premium_sub_le hD i)).2
  have := pd3_err_le hD i
  linarith

lemma pd3_premium_ge (hD : D.Valid) (i : PB) :
    D.Λ * (D.q i - D.c₀) / 2 - 2 * D.η ≤ D.premium i := by
  have h := (abs_le.mp (abs_premium_sub_le hD i)).1
  have := pd3_err_le hD i
  linarith

/-- **Designated premiums (d).** Two designated premiums differ by more than `pg = Λd/8`,
since `Λd/2 - 4δ > pg` (Section B.4, line 1793). -/
theorem card_mul_g_lt_abs_premium_sub (hD : D.Valid) {i j : PB} (hi : i ∈ D.Des)
    (hj : j ∈ D.Des) (hij : i ≠ j) :
    (Fintype.card PB : ℝ) * D.g < |D.premium i - D.premium j| := by
  rw [pd3_card_mul_g hD]
  have hsep := hD.sepDes i hi j hj hij
  have h1 := abs_premium_sub_le hD i
  have h2 := abs_premium_sub_le hD j
  have hei : D.err i = D.δ := by simp [err, hi]
  have hej : D.err j = D.δ := by simp [err, hj]
  rw [hei] at h1
  rw [hej] at h2
  have hΛ := hD.Λ_pos
  have hkey : D.Λ * D.d / 2 ≤
      |D.Λ * (D.q i - D.c₀) / 2 - D.Λ * (D.q j - D.c₀) / 2| := by
    have : D.Λ * (D.q i - D.c₀) / 2 - D.Λ * (D.q j - D.c₀) / 2 =
        D.Λ / 2 * (D.q i - D.q j) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < D.Λ / 2)]
    nlinarith
  have htri : |D.Λ * (D.q i - D.c₀) / 2 - D.Λ * (D.q j - D.c₀) / 2| ≤
      |D.premium i - D.premium j| + 2 * D.δ + 2 * D.δ := by
    calc |D.Λ * (D.q i - D.c₀) / 2 - D.Λ * (D.q j - D.c₀) / 2|
        = |(D.premium i - D.premium j) - (D.premium i - D.Λ * (D.q i - D.c₀) / 2) +
            (D.premium j - D.Λ * (D.q j - D.c₀) / 2)| := by ring_nf
      _ ≤ |(D.premium i - D.premium j) - (D.premium i - D.Λ * (D.q i - D.c₀) / 2)| +
            |D.premium j - D.Λ * (D.q j - D.c₀) / 2| := abs_add_le _ _
      _ ≤ |D.premium i - D.premium j| + |D.premium i - D.Λ * (D.q i - D.c₀) / 2| +
            |D.premium j - D.Λ * (D.q j - D.c₀) / 2| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  have := hD.param_sep
  linarith

/-! ### The median rank -/

omit [DecidableEq PB] in
/-- Over any `K` with `1 ≤ K ≤ |PB|` some buyer has rank `K` in the order of `f`:
`#{f < f m} < K ≤ #{f ≤ f m}`. -/
lemma pd3_exists_rank (f : PB → ℝ) {K : ℕ} (hK1 : 1 ≤ K) (hKp : K ≤ Fintype.card PB) :
    ∃ m, (Finset.univ.filter (fun i => f i < f m)).card < K ∧
      K ≤ (Finset.univ.filter (fun i => f i ≤ f m)).card := by
  have hne : (Finset.univ : Finset PB).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  set S := Finset.univ.filter (fun i => K ≤ (Finset.univ.filter (fun j => f j ≤ f i)).card)
  have hS : S.Nonempty := by
    obtain ⟨m₁, -, hm₁⟩ := Finset.exists_max_image Finset.univ f hne
    refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : Finset.univ.filter (fun j => f j ≤ f m₁) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hm₁ j (Finset.mem_univ j)
    rw [this, Finset.card_univ]; exact hKp
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S f hS
  refine ⟨m, ?_, (Finset.mem_filter.mp hmS).2⟩
  by_contra hcon
  rw [not_lt] at hcon
  set T := Finset.univ.filter (fun i => f i < f m)
  have hT : T.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨j₀, hj₀T, hj₀max⟩ := Finset.exists_max_image T f hT
  have hsub : T ⊆ Finset.univ.filter (fun j => f j ≤ f j₀) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀max j hj⟩
  have hj₀S : j₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon.trans (Finset.card_le_card hsub)⟩
  have h1 := hmin j₀ hj₀S
  have h2 := (Finset.mem_filter.mp hj₀T).2
  linarith

variable (D) in
/-- Buyer `m` has rank `⌈p/2⌉ = (p + 1) / 2` among the premiums. -/
def IsMedianRank (m : PB) : Prop :=
  (Finset.univ.filter (fun i => D.premium i < D.premium m)).card < (Fintype.card PB + 1) / 2 ∧
    (Fintype.card PB + 1) / 2 ≤ (Finset.univ.filter (fun i => D.premium i ≤ D.premium m)).card

variable (D) in
open Classical in
/-- The premium at rank `⌈p/2⌉` (Section B.4, line 1794). -/
noncomputable def medVal : ℝ :=
  if h : ∃ m, D.IsMedianRank m then D.premium (Classical.choose h) else 0

lemma pd3_exists_isMedianRank (hD : D.Valid) : ∃ m, D.IsMedianRank m :=
  pd3_exists_rank D.premium (by have := hD.card_pos; omega) (by omega)

lemma pd3_medVal_spec (hD : D.Valid) : ∃ m, D.IsMedianRank m ∧ D.premium m = D.medVal := by
  have h := pd3_exists_isMedianRank hD
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  simp [medVal, h]

/-- The premium at rank `⌈p/2⌉` is within `2η` of zero, since every order statistic changes by
at most the largest perturbation (Section B.4, lines 1794–1795). The proof only counts. -/
theorem abs_medVal_le (hD : D.Valid) : |D.medVal| ≤ 2 * D.η := by
  obtain ⟨m, ⟨hlt, hle⟩, hm⟩ := pd3_medVal_spec hD
  rw [← hm]
  have hΛ := hD.Λ_pos
  rw [abs_le]
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    have hsub : Finset.univ.filter (fun i => D.premium i ≤ D.premium m) ⊆
        Finset.univ.filter (fun i => D.q i < D.c₀) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hq
      rw [not_lt] at hq
      have := pd3_premium_ge hD i
      have : 0 ≤ D.Λ * (D.q i - D.c₀) / 2 := by
        have : 0 ≤ D.q i - D.c₀ := by linarith
        positivity
      linarith
    have := Finset.card_le_card hsub
    have := hD.median_lt
    omega
  · by_contra hcon
    rw [not_le] at hcon
    have hsub : Finset.univ.filter (fun i => D.q i ≤ D.c₀) ⊆
        Finset.univ.filter (fun i => D.premium i < D.premium m) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := pd3_premium_le hD i
      have : D.Λ * (D.q i - D.c₀) / 2 ≤ 0 := by
        have : D.q i - D.c₀ ≤ 0 := by linarith
        have : D.Λ * (D.q i - D.c₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΛ.le this
        linarith
      linarith
    have := Finset.card_le_card hsub
    have := hD.median_le
    omega

end OptionData

/-! ### The block around the median rank -/

/-- A chain of values whose successive gaps are at most `g` climbs at most `g` per buyer it
passes: if every value of `f` in `[a, b)` has a next value of `f` within `g` above it, then
`b - a ≤ n g` with `n` the number of buyers with values in `(a, b]`. -/
lemma pd3_chain_up (f : PB → ℝ) {g b : ℝ} (hg : 0 ≤ g) (hb : ∃ i, f i = b) :
    ∀ n : ℕ, ∀ a : ℝ, (∃ i, f i = a) → a ≤ b →
      (∀ v, (∃ i, f i = v) → a ≤ v → v < b → ∃ j, v < f j ∧ f j ≤ v + g) →
      (Finset.univ.filter (fun i => a < f i ∧ f i ≤ b)).card ≤ n → b - a ≤ n * g := by
  obtain ⟨ib, hib⟩ := hb
  intro n
  induction n with
  | zero =>
    intro a _ hab _ hcard
    rcases hab.lt_or_eq with hlt | heq
    · exfalso
      have hmem : ib ∈ Finset.univ.filter (fun i => a < f i ∧ f i ≤ b) := by
        simp [hib, hlt]
      have := Finset.card_pos.mpr ⟨ib, hmem⟩
      omega
    · simp [heq]
  | succ n ih =>
    intro a ha hab hchain hcard
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨j, hj1, hj2⟩ := hchain a ha le_rfl hlt
      set T := Finset.univ.filter (fun i => a < f i) with hTdef
      have hjT : j ∈ T := by simp [T, hj1]
      have hT : T.Nonempty := ⟨j, hjT⟩
      obtain ⟨iw, hiwT, hiw⟩ := Finset.exists_mem_eq_inf' hT f
      have hmin : ∀ i ∈ T, f iw ≤ f i := fun i hi => hiw ▸ Finset.inf'_le f hi
      have hibT : ib ∈ T := by simp [T, hib, hlt]
      have hwb : f iw ≤ b := hib ▸ hmin ib hibT
      have hwj : f iw ≤ f j := hmin j hjT
      have haw : a < f iw := (Finset.mem_filter.mp hiwT).2
      have hiw_mem : iw ∈ Finset.univ.filter (fun i => a < f i ∧ f i ≤ b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨haw, hwb⟩
      have hsub : Finset.univ.filter (fun i => f iw < f i ∧ f i ≤ b) ⊆
          (Finset.univ.filter (fun i => a < f i ∧ f i ≤ b)).erase iw := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl; exact lt_irrefl _ hi.1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨haw.trans hi.1, hi.2⟩
      have hcard' : (Finset.univ.filter (fun i => f iw < f i ∧ f i ≤ b)).card ≤ n := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hiw_mem] at this
        omega
      have hrec := ih (f iw) ⟨iw, rfl⟩ hwb
        (fun v hv hwv hvb => hchain v hv (haw.le.trans hwv) hvb) hcard'
      push_cast
      linarith
    · rw [heq, sub_self]; positivity

namespace OptionData

variable (D : OptionData PB)

/-- Candidates for the upper end of the block: premiums at least the median premium with no
premium in `(θ_i, θ_i + g]` (Section B.4, lines 1795–1796). -/
noncomputable def hiSet : Finset PB :=
  Finset.univ.filter (fun i => D.medVal ≤ D.premium i ∧
    ∀ j, ¬ (D.premium i < D.premium j ∧ D.premium j ≤ D.premium i + D.g))

/-- The upper end of the block: the smallest candidate. Together with `blockLo` it bounds the
maximal block of sorted premiums containing rank `⌈p/2⌉` whose successive gaps are at most `g`
(Section B.4, lines 1795–1796). -/
noncomputable def blockHi : ℝ :=
  if h : D.hiSet.Nonempty then D.hiSet.inf' h D.premium else D.medVal

/-- Candidates for the lower end of the block: premiums at most the median premium with no
premium in `[θ_i - g, θ_i)`. -/
noncomputable def loSet : Finset PB :=
  Finset.univ.filter (fun i => D.premium i ≤ D.medVal ∧
    ∀ j, ¬ (D.premium i - D.g ≤ D.premium j ∧ D.premium j < D.premium i))

/-- The lower end of the block: the largest candidate (Section B.4, lines 1795–1796). -/
noncomputable def blockLo : ℝ :=
  if h : D.loSet.Nonempty then D.loSet.sup' h D.premium else D.medVal

variable {D}

lemma pd3_hiSet_nonempty (hD : D.Valid) : D.hiSet.Nonempty := by
  have hne : (Finset.univ : Finset PB).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact hD.card_pos
  obtain ⟨m₁, -, hm₁⟩ := Finset.exists_max_image Finset.univ D.premium hne
  obtain ⟨m, -, hm⟩ := pd3_medVal_spec hD
  refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · rw [← hm]; exact hm₁ m (Finset.mem_univ _)
  · intro j hj
    have := hm₁ j (Finset.mem_univ _)
    linarith [hj.1]

lemma pd3_loSet_nonempty (hD : D.Valid) : D.loSet.Nonempty := by
  have hne : (Finset.univ : Finset PB).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact hD.card_pos
  obtain ⟨m₁, -, hm₁⟩ := Finset.exists_min_image Finset.univ D.premium hne
  obtain ⟨m, -, hm⟩ := pd3_medVal_spec hD
  refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · rw [← hm]; exact hm₁ m (Finset.mem_univ _)
  · intro j hj
    have := hm₁ j (Finset.mem_univ _)
    linarith [hj.2]

lemma pd3_blockHi_spec (hD : D.Valid) :
    (∃ i ∈ D.hiSet, D.premium i = D.blockHi) ∧ ∀ i ∈ D.hiSet, D.blockHi ≤ D.premium i := by
  have hne := pd3_hiSet_nonempty hD
  have hdef : D.blockHi = D.hiSet.inf' hne D.premium := by simp [blockHi, hne]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne D.premium
  exact ⟨⟨i, hi, by rw [hdef, heq]⟩, fun j hj => hdef ▸ Finset.inf'_le _ hj⟩

lemma pd3_blockLo_spec (hD : D.Valid) :
    (∃ i ∈ D.loSet, D.premium i = D.blockLo) ∧ ∀ i ∈ D.loSet, D.premium i ≤ D.blockLo := by
  have hne := pd3_loSet_nonempty hD
  have hdef : D.blockLo = D.loSet.sup' hne D.premium := by simp [blockLo, hne]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne D.premium
  exact ⟨⟨i, hi, by rw [hdef, heq]⟩, fun j hj => hdef ▸ Finset.le_sup' _ hj⟩

lemma pd3_medVal_le_blockHi (hD : D.Valid) : D.medVal ≤ D.blockHi := by
  obtain ⟨⟨i, hi, heq⟩, -⟩ := pd3_blockHi_spec hD
  rw [← heq]; exact (Finset.mem_filter.mp hi).2.1

lemma pd3_blockLo_le_medVal (hD : D.Valid) : D.blockLo ≤ D.medVal := by
  obtain ⟨⟨i, hi, heq⟩, -⟩ := pd3_blockLo_spec hD
  rw [← heq]; exact (Finset.mem_filter.mp hi).2.1

/-- Above the block the next premium is more than `g` higher. -/
theorem gap_above_block (hD : D.Valid) {i : PB} (hi : D.blockHi < D.premium i) :
    D.blockHi + D.g < D.premium i := by
  obtain ⟨⟨h, hh, heq⟩, -⟩ := pd3_blockHi_spec hD
  have hcond := (Finset.mem_filter.mp hh).2.2 i
  rw [heq] at hcond
  by_contra hcon
  exact hcond ⟨hi, not_lt.mp hcon⟩

/-- Below the block the next premium is more than `g` lower. -/
theorem gap_below_block (hD : D.Valid) {i : PB} (hi : D.premium i < D.blockLo) :
    D.premium i < D.blockLo - D.g := by
  obtain ⟨⟨h, hh, heq⟩, -⟩ := pd3_blockLo_spec hD
  have hcond := (Finset.mem_filter.mp hh).2.2 i
  rw [heq] at hcond
  by_contra hcon
  exact hcond ⟨not_lt.mp hcon, hi⟩

lemma pd3_chain_hi (hD : D.Valid) (v : ℝ) (hv : ∃ i, D.premium i = v) (hmv : D.medVal ≤ v)
    (hvb : v < D.blockHi) : ∃ j, v < D.premium j ∧ D.premium j ≤ v + D.g := by
  obtain ⟨i, rfl⟩ := hv
  by_contra hcon
  have hmem : i ∈ D.hiSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv,
    fun j hj => hcon ⟨j, hj⟩⟩
  have := (pd3_blockHi_spec hD).2 i hmem
  linarith

lemma pd3_chain_lo (hD : D.Valid) (v : ℝ) (hv : ∃ i, D.premium i = v) (hvm : v ≤ D.medVal)
    (hbv : D.blockLo < v) : ∃ j, v - D.g ≤ D.premium j ∧ D.premium j < v := by
  obtain ⟨i, rfl⟩ := hv
  by_contra hcon
  have hmem : i ∈ D.loSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm,
    fun j hj => hcon ⟨j, hj⟩⟩
  have := (pd3_blockLo_spec hD).2 i hmem
  linarith

/-- The block has width at most `(p - 1) g`, as each of its other premiums is within `g` of the
next one (Section B.4, line 1796). -/
theorem blockHi_sub_blockLo_le (hD : D.Valid) :
    D.blockHi - D.blockLo ≤ ((Fintype.card PB : ℝ) - 1) * D.g := by
  have hg := (pd3_g_pos hD).le
  obtain ⟨m, -, hm⟩ := pd3_medVal_spec hD
  set S₁ := Finset.univ.filter (fun i => D.medVal < D.premium i ∧ D.premium i ≤ D.blockHi)
  set S₂ := Finset.univ.filter (fun i => D.blockLo ≤ D.premium i ∧ D.premium i < D.medVal)
  have hup : D.blockHi - D.medVal ≤ (S₁.card : ℝ) * D.g := by
    obtain ⟨⟨h, -, hh⟩, -⟩ := pd3_blockHi_spec hD
    exact pd3_chain_up D.premium hg ⟨h, hh⟩ S₁.card D.medVal ⟨m, hm⟩
      (pd3_medVal_le_blockHi hD) (fun v hv hmv hvb => pd3_chain_hi hD v hv hmv hvb) le_rfl
  have hdown : D.medVal - D.blockLo ≤ (S₂.card : ℝ) * D.g := by
    obtain ⟨⟨l, -, hl⟩, -⟩ := pd3_blockLo_spec hD
    have hS : Finset.univ.filter (fun i => -D.medVal < -D.premium i ∧ -D.premium i ≤ -D.blockLo)
        = S₂ := by
      apply Finset.filter_congr
      intro i _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have := pd3_chain_up (fun i => -D.premium i) (b := -D.blockLo) hg ⟨l, by simp [hl]⟩
      S₂.card (-D.medVal)
      ⟨m, by simp [hm]⟩ (by linarith [pd3_blockLo_le_medVal hD])
      (fun v hv hmv hvb => by
        obtain ⟨j, hj1, hj2⟩ := pd3_chain_lo hD (-v) (by obtain ⟨i, hi⟩ := hv; exact ⟨i, by linarith⟩)
          (by linarith) (by linarith)
        exact ⟨j, by linarith, by linarith⟩) (by rw [hS])
    linarith
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.2
    linarith
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.erase m := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hi with h | h
    · have := (Finset.mem_filter.mp h).2.1; linarith
    · have := (Finset.mem_filter.mp h).2.2; linarith
  have hcard : S₁.card + S₂.card ≤ Fintype.card PB - 1 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at this
    exact this
  have hp := hD.card_pos
  have hcardR : (S₁.card : ℝ) + S₂.card ≤ (Fintype.card PB : ℝ) - 1 := by
    have : ((S₁.card + S₂.card : ℕ) : ℝ) ≤ ((Fintype.card PB - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub hp] at this
    push_cast at this
    exact this
  nlinarith

/-- **Block (f): width.** The block is narrower than `pg` (Section B.4, line 1796). -/
theorem blockHi_sub_blockLo_lt (hD : D.Valid) :
    D.blockHi - D.blockLo < (Fintype.card PB : ℝ) * D.g := by
  have := blockHi_sub_blockLo_le hD
  have := pd3_g_pos hD
  nlinarith

/-- **Block (f): position.** The block contains the median premium. -/
theorem blockLo_le_medVal_le_blockHi (hD : D.Valid) :
    D.blockLo ≤ D.medVal ∧ D.medVal ≤ D.blockHi :=
  ⟨pd3_blockLo_le_medVal hD, pd3_medVal_le_blockHi hD⟩

/-- **Block (f): magnitude.** Every premium in the block has magnitude at most `3η`
(Section B.4, lines 1796–1797). -/
theorem abs_premium_le_of_mem_block (hD : D.Valid) {i : PB} (h1 : D.blockLo ≤ D.premium i)
    (h2 : D.premium i ≤ D.blockHi) : |D.premium i| ≤ 3 * D.η := by
  have hw := blockHi_sub_blockLo_lt hD
  rw [pd3_card_mul_g hD] at hw
  have := hD.param_g
  have hm := abs_le.mp (abs_medVal_le hD)
  have := pd3_blockLo_le_medVal hD
  have := pd3_medVal_le_blockHi hD
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

lemma pd3_abs_blockHi_le (hD : D.Valid) : |D.blockHi| ≤ 3 * D.η := by
  obtain ⟨⟨h, -, hh⟩, -⟩ := pd3_blockHi_spec hD
  have hlh : D.blockLo ≤ D.blockHi := (pd3_blockLo_le_medVal hD).trans (pd3_medVal_le_blockHi hD)
  rw [← hh]
  exact abs_premium_le_of_mem_block hD (by rw [hh]; exact hlh) (by rw [hh])

lemma pd3_abs_blockLo_le (hD : D.Valid) : |D.blockLo| ≤ 3 * D.η := by
  obtain ⟨⟨l, -, hl⟩, -⟩ := pd3_blockLo_spec hD
  have hlh : D.blockLo ≤ D.blockHi := (pd3_blockLo_le_medVal hD).trans (pd3_medVal_le_blockHi hD)
  rw [← hl]
  exact abs_premium_le_of_mem_block hD (by rw [hl]) (by rw [hl]; exact hlh)

/-- **Block (f): designated buyers.** The block contains at most one designated buyer, since two
designated premiums differ by more than `pg` (Section B.4, lines 1796–1797). -/
theorem card_des_block_le_one (hD : D.Valid) :
    (D.Des.filter (fun i => D.blockLo ≤ D.premium i ∧ D.premium i ≤ D.blockHi)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  obtain ⟨hiD, hi1, hi2⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjD, hj1, hj2⟩ := Finset.mem_filter.mp hj
  have h1 := card_mul_g_lt_abs_premium_sub hD hiD hjD hij
  have h2 := blockHi_sub_blockLo_lt hD
  have : |D.premium i - D.premium j| ≤ D.blockHi - D.blockLo := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ### Counting the buyers above and below the block -/

variable (D) in
/-- The number `a` of buyers above the block (Section B.4, line 1798). -/
noncomputable def aboveCount : ℕ := (Finset.univ.filter (fun i => D.blockHi < D.premium i)).card

variable (D) in
/-- The number `b` of buyers below the block (Section B.4, line 1798). -/
noncomputable def belowCount : ℕ := (Finset.univ.filter (fun i => D.premium i < D.blockLo)).card

/-- **Counts (g).** At most half of the buyers lie above the block, at most half below, and all
but at most one designated buyer lie outside it (Section B.4, lines 1798–1799). -/
theorem block_counts (hD : D.Valid) :
    2 * D.aboveCount ≤ Fintype.card PB ∧ 2 * D.belowCount ≤ Fintype.card PB ∧
      D.Des.card ≤ D.aboveCount + D.belowCount + 1 := by
  obtain ⟨m, ⟨hlt, hle⟩, hm⟩ := pd3_medVal_spec hD
  refine ⟨?_, ?_, ?_⟩
  · have hsub : Finset.univ.filter (fun i => D.blockHi < D.premium i) ⊆
        Finset.univ.filter (fun i => ¬ (D.premium i ≤ D.premium m)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi ⊢
      linarith [pd3_medVal_le_blockHi hD]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => D.premium i ≤ D.premium m)
    rw [Finset.card_univ] at h2
    unfold aboveCount
    omega
  · have hsub : Finset.univ.filter (fun i => D.premium i < D.blockLo) ⊆
        Finset.univ.filter (fun i => D.premium i < D.premium m) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith [pd3_blockLo_le_medVal hD]
    have h1 := Finset.card_le_card hsub
    unfold belowCount
    omega
  · have hsub : D.Des ⊆ Finset.univ.filter (fun i => D.blockHi < D.premium i) ∪
        Finset.univ.filter (fun i => D.premium i < D.blockLo) ∪
        D.Des.filter (fun i => D.blockLo ≤ D.premium i ∧ D.premium i ≤ D.blockHi) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : D.blockHi < D.premium i
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : D.premium i < D.blockLo
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hi, not_lt.mp h2, not_lt.mp h1⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.univ.filter (fun i => D.blockHi < D.premium i) ∪
        Finset.univ.filter (fun i => D.premium i < D.blockLo))
      (D.Des.filter (fun i => D.blockLo ≤ D.premium i ∧ D.premium i ≤ D.blockHi))
    have h3 := Finset.card_union_le (Finset.univ.filter (fun i => D.blockHi < D.premium i))
      (Finset.univ.filter (fun i => D.premium i < D.blockLo))
    have h4 := card_des_block_le_one hD
    unfold aboveCount belowCount
    omega

/-! ### The price shift and the primary family -/

variable (D) in
/-- The shift `x` added to all `X` prices: `max_block θ + g/2` when `a ≥ b` and
`min_block θ - g/2` when `b > a` (Section B.4, lines 1799–1802). -/
noncomputable def shift : ℝ :=
  if D.belowCount ≤ D.aboveCount then D.blockHi + D.g / 2 else D.blockLo - D.g / 2

variable (D) in
/-- Whether buyer `i`'s primary piece is from the `X` family: when `a ≥ b` the buyers above the
block take `X`, and when `b > a` all buyers except those below the block take `X`
(Section B.4, lines 1800–1802). -/
noncomputable def primX (i : PB) : Bool :=
  if D.belowCount ≤ D.aboveCount then decide (D.blockHi < D.premium i)
  else !decide (D.premium i < D.blockLo)

/-- **Shift (h).** The adjustment can have either sign and `|x| ≤ 4η` (Section B.4,
line 1802). -/
theorem abs_shift_le (hD : D.Valid) : |D.shift| ≤ 4 * D.η := by
  have hg := (pd3_g_pos hD).le
  have hgη := pd3_g_le_η hD
  have hhi := abs_le.mp (pd3_abs_blockHi_le hD)
  have hlo := abs_le.mp (pd3_abs_blockLo_le hD)
  unfold shift
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hhi.1, hhi.2, hlo.1, hlo.2]

/-- **Primary advantage (h), `X` side.** A buyer with primary `X` prefers it by at least `g/2`
after the shift (Section B.4, lines 1802–1803). -/
theorem half_g_le_premium_sub_shift (hD : D.Valid) {i : PB} (hi : D.primX i = true) :
    D.g / 2 ≤ D.premium i - D.shift := by
  have hg := (pd3_g_pos hD).le
  unfold primX at hi
  unfold shift
  split_ifs at hi ⊢ with hab
  · have h1 : D.blockHi < D.premium i := by simpa using hi
    have := gap_above_block hD h1
    linarith
  · have h1 : ¬ (D.premium i < D.blockLo) := by simpa using hi
    linarith [not_lt.mp h1]

/-- **Primary advantage (h), `Y` side.** A buyer with primary `Y` prefers it by at least `g/2`
after the shift (Section B.4, lines 1802–1803). -/
theorem half_g_le_shift_sub_premium (hD : D.Valid) {i : PB} (hi : D.primX i = false) :
    D.g / 2 ≤ D.shift - D.premium i := by
  have hg := (pd3_g_pos hD).le
  unfold primX at hi
  unfold shift
  split_ifs at hi ⊢ with hab
  · have h1 : ¬ (D.blockHi < D.premium i) := by simpa using hi
    linarith [not_lt.mp h1]
  · have h1 : D.premium i < D.blockLo := by simpa using hi
    have := gap_below_block hD h1
    linarith

/-! ### Each side contains many members of the largest part -/

lemma pd3_card_filter_le_add (C : Finset PB) (P : PB → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card ≤ (C.filter P).card + (Finset.univ \ C).card := by
  have hsub : Finset.univ.filter P ⊆ C.filter P ∪ (Finset.univ \ C) := by
    intro i hi
    by_cases hC : i ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, (Finset.mem_filter.mp hi).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hC⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- **Sides (i).** If the largest part `C` misses at most `s` positive buyers and there are
`t > 7s + 8` designated buyers, each primary family contains more than `t/3` members of `C`:
the smaller side has `max(a, b) ≥ (t - 1)/2` buyers (Section B.4, lines 1803–1805). -/
theorem des_card_lt_three_mul_sides (hD : D.Valid) (C : Finset PB) (s : ℕ)
    (hC : (Finset.univ \ C).card ≤ s) (ht : 7 * s + 8 < D.Des.card) :
    D.Des.card < 3 * (C.filter (fun i => D.primX i = true)).card ∧
      D.Des.card < 3 * (C.filter (fun i => D.primX i = false)).card := by
  obtain ⟨ha, hb, hab⟩ := block_counts hD
  have hX := pd3_card_filter_le_add C (fun i => D.primX i = true)
  have hY := pd3_card_filter_le_add C (fun i => D.primX i = false)
  have hXY := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => D.primX i = true)
  rw [Finset.card_univ] at hXY
  have hnot : Finset.univ.filter (fun i => ¬ D.primX i = true) =
      Finset.univ.filter (fun i => D.primX i = false) := by
    apply Finset.filter_congr; intro i _; simp
  rw [hnot] at hXY
  by_cases hcase : D.belowCount ≤ D.aboveCount
  · have hXa : (Finset.univ.filter (fun i => D.primX i = true)).card = D.aboveCount := by
      unfold aboveCount
      congr 1
      apply Finset.filter_congr; intro i _; simp [primX, hcase]
    omega
  · have hYb : (Finset.univ.filter (fun i => D.primX i = false)).card = D.belowCount := by
      unfold belowCount
      congr 1
      apply Finset.filter_congr; intro i _; simp [primX, hcase]
    omega

end OptionData

/-! ### Second pieces and adjusted prices -/

/-- Injections into a finite set of slots with two kinds of slot: if `A` fits into the slots of
kind `P`, `B` fits into the other slots, and there are exactly as many slots as elements, then
there is an injection of all elements into the slots sending `A` to kind `P` and `B` to the other
kind. -/
lemma pd3_exists_constrained_injection {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq γ] (U : Finset γ) (P : γ → Prop) [DecidablePred P] (A B : Finset ι)
    (hAB : Disjoint A B) (hA : A.card ≤ (U.filter P).card)
    (hB : B.card ≤ (U.filter (fun c => ¬ P c)).card) (hcard : Fintype.card ι = U.card) :
    ∃ f : ι → γ, Function.Injective f ∧ (∀ i, f i ∈ U) ∧ (∀ i ∈ A, P (f i)) ∧
      (∀ i ∈ B, ¬ P (f i)) := by
  set UP := U.filter P
  set UN := U.filter (fun c => ¬ P c)
  have hsum : UP.card + UN.card = U.card := Finset.card_filter_add_card_filter_not P
  have hAsub : A ⊆ Finset.univ \ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hAB hi⟩
  have hcompl : (Finset.univ \ B).card = Fintype.card ι - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hBle : B.card ≤ Fintype.card ι := by
    have := Finset.card_le_univ B; exact this
  obtain ⟨A', hAA', hA'B, hA'card⟩ :=
    Finset.exists_subsuperset_card_eq hAsub hA (by rw [hcompl]; omega)
  set B' := Finset.univ \ A'
  have hB'card : B'.card = UN.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA'card]; omega
  have hBB' : B ⊆ B' := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiA' => ?_⟩
    exact (Finset.mem_sdiff.mp (hA'B hiA')).2 hi
  let eA : {x // x ∈ A'} ≃ {c // c ∈ UP} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hA'card)
  let eB : {x // x ∈ B'} ≃ {c // c ∈ UN} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hB'card)
  let f : ι → γ := fun i =>
    if h : i ∈ A' then (eA ⟨i, h⟩ : γ)
    else (eB ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ : γ)
  have hfA : ∀ i (h : i ∈ A'), f i = (eA ⟨i, h⟩ : γ) := fun i h => by simp [f, h]
  have hfB : ∀ i (h : i ∉ A'), f i =
      (eB ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ : γ) := fun i h => by
    simp [f, h]
  have hUP : ∀ c ∈ UP, c ∈ U ∧ P c := fun c hc => Finset.mem_filter.mp hc
  have hUN : ∀ c ∈ UN, c ∈ U ∧ ¬ P c := fun c hc => Finset.mem_filter.mp hc
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ A' <;> by_cases hj : j ∈ A'
    · rw [hfA i hi, hfA j hj] at hij
      have := eA.injective (Subtype.ext hij)
      exact congrArg Subtype.val this
    · rw [hfA i hi, hfB j hj] at hij
      exact absurd (hij ▸ (hUP _ (eA ⟨i, hi⟩).2).2) (hUN _ (eB _).2).2
    · rw [hfB i hi, hfA j hj] at hij
      exact absurd (hij ▸ (hUN _ (eB _).2).2) (not_not.mpr (hUP _ (eA ⟨j, hj⟩).2).2)
    · rw [hfB i hi, hfB j hj] at hij
      have := eB.injective (Subtype.ext hij)
      exact congrArg Subtype.val this
  · intro i
    by_cases hi : i ∈ A'
    · rw [hfA i hi]; exact (hUP _ (eA ⟨i, hi⟩).2).1
    · rw [hfB i hi]; exact (hUN _ (eB _).2).1
  · intro i hi
    rw [hfA i (hAA' hi)]; exact (hUP _ (eA _).2).2
  · intro i hi
    have hi' : i ∉ A' := (Finset.mem_sdiff.mp (hBB' hi)).2
    rw [hfB i hi']; exact (hUN _ (eB _).2).2

namespace OptionData

variable (D : OptionData PB)

/-- Buyer `i`'s raw value of a copy: `(true, a)` is the `X` copy `a` and `(false, a)` the `Y`
copy `a`. -/
def raw (i : PB) (c : Bool × Fin (Fintype.card PB)) : ℝ :=
  if c.1 then D.X i c.2 else D.Y i c.2

/-- Buyer `i`'s primary piece: her assigned copy in her primary family (Section B.4,
lines 1800–1802). -/
noncomputable def prim (i : PB) : Bool × Fin (Fintype.card PB) :=
  if D.primX i then (true, famAssign D.X i) else (false, famAssign D.Y i)

/-- The adjusted prices: the `X` prices shifted by `x`, and the `Y` prices unchanged
(Section B.4, lines 1799–1802). -/
noncomputable def adjPrice (c : Bool × Fin (Fintype.card PB)) : ℝ :=
  if c.1 then famPrice D.X c.2 + D.shift else famPrice D.Y c.2

/-- The properties required of the second pieces: they are distinct, avoid the primary
pieces, and give a second `X` above the block and a second `Y` below it (Section B.4,
lines 1807–1808). -/
def SecondSpec (f : PB → Bool × Fin (Fintype.card PB)) : Prop :=
  Function.Injective f ∧ (∀ i, f i ∉ Finset.univ.image D.prim) ∧
    (∀ i, D.blockHi < D.premium i → (f i).1 = true) ∧
    (∀ i, D.premium i < D.blockLo → (f i).1 = false)

open Classical in
/-- The second pieces: everyone above the block gets a second `X`, everyone below a second `Y`,
and the block whatever remains, one each (Section B.4, lines 1807–1808). -/
noncomputable def second (i : PB) : Bool × Fin (Fintype.card PB) :=
  if h : ∃ f, D.SecondSpec f then Classical.choose h i else D.prim i

variable {D}

lemma pd3_prim_fst (i : PB) : (D.prim i).1 = D.primX i := by
  unfold prim; cases h : D.primX i <;> simp

lemma pd3_prim_injective : Function.Injective D.prim := by
  intro i j hij
  have h1 := congrArg Prod.fst hij
  rw [pd3_prim_fst, pd3_prim_fst] at h1
  unfold prim at hij
  cases hi : D.primX i <;> rw [hi] at h1 <;> rw [hi, ← h1] at hij <;> simp at hij
  · exact hij
  · exact hij

omit [DecidableEq PB] in
lemma pd3_card_copies_fst (b : Bool) :
    (Finset.univ.filter (fun c : Bool × Fin (Fintype.card PB) => c.1 = b)).card =
      Fintype.card PB := by
  have : Finset.univ.filter (fun c : Bool × Fin (Fintype.card PB) => c.1 = b) =
      Finset.univ.image (fun a : Fin (Fintype.card PB) => (b, a)) := by
    ext ⟨b', a⟩; simp [eq_comm]
  rw [this, Finset.card_image_of_injective _ (fun a a' h => by simpa using h)]
  simp

lemma pd3_exists_second (hD : D.Valid) : ∃ f, D.SecondSpec f := by
  set U := (Finset.univ : Finset (Bool × Fin (Fintype.card PB))) \ Finset.univ.image D.prim
  set nX := (Finset.univ.filter (fun i => D.primX i = true)).card with hnXdef
  have himg : (Finset.univ.image D.prim).card = Fintype.card PB := by
    rw [Finset.card_image_of_injective _ pd3_prim_injective, Finset.card_univ]
  have hUcard : U.card = Fintype.card PB := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), himg, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have hUX : (U.filter (fun c => c.1 = true)).card = Fintype.card PB - nX := by
    have hset : U.filter (fun c => c.1 = true) =
        Finset.univ.filter (fun c : Bool × Fin (Fintype.card PB) => c.1 = true) \
          (Finset.univ.image D.prim).filter (fun c => c.1 = true) := by
      ext c; simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hsub : (Finset.univ.image D.prim).filter (fun c => c.1 = true) ⊆
        Finset.univ.filter (fun c : Bool × Fin (Fintype.card PB) => c.1 = true) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have himgX : ((Finset.univ.image D.prim).filter (fun c => c.1 = true)).card = nX := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ pd3_prim_injective]
      congr 1
      apply Finset.filter_congr; intro i _; rw [pd3_prim_fst]
    rw [hset, Finset.card_sdiff_of_subset hsub, himgX, pd3_card_copies_fst]
  have hUY : (U.filter (fun c => ¬ c.1 = true)).card = nX := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun c => c.1 = true)
    have hnX : nX ≤ Fintype.card PB := by
      have := Finset.card_le_univ (Finset.univ.filter (fun i => D.primX i = true)); exact this
    omega
  have hXY := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => D.primX i = true)
  rw [Finset.card_univ] at hXY
  have hnot : Finset.univ.filter (fun i => ¬ D.primX i = true) =
      Finset.univ.filter (fun i => D.primX i = false) := by
    apply Finset.filter_congr; intro i _; simp
  rw [hnot] at hXY
  obtain ⟨ha, hb, -⟩ := block_counts hD
  have hcards : (Finset.univ.filter (fun i => D.blockHi < D.premium i)).card ≤
        (U.filter (fun c => c.1 = true)).card ∧
      (Finset.univ.filter (fun i => D.premium i < D.blockLo)).card ≤
        (U.filter (fun c => ¬ c.1 = true)).card := by
    rw [hUX, hUY]
    change D.aboveCount ≤ _ ∧ D.belowCount ≤ _
    by_cases hcase : D.belowCount ≤ D.aboveCount
    · have hXa : nX = D.aboveCount := by
        rw [hnXdef]; unfold aboveCount
        congr 1
        apply Finset.filter_congr; intro i _; simp [primX, hcase]
      omega
    · have hYb : (Finset.univ.filter (fun i => D.primX i = false)).card = D.belowCount := by
        unfold belowCount
        congr 1
        apply Finset.filter_congr; intro i _; simp [primX, hcase]
      omega
  have hdisj : Disjoint (Finset.univ.filter (fun i => D.blockHi < D.premium i))
      (Finset.univ.filter (fun i => D.premium i < D.blockLo)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    have := (pd3_blockLo_le_medVal hD).trans (pd3_medVal_le_blockHi hD)
    linarith
  obtain ⟨f, hfinj, hfU, hfA, hfB⟩ := pd3_exists_constrained_injection U (fun c => c.1 = true)
    _ _ hdisj hcards.1 hcards.2 hUcard.symm
  refine ⟨f, hfinj, fun i => (Finset.mem_sdiff.mp (hfU i)).2, fun i hi => ?_, fun i hi => ?_⟩
  · exact hfA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · have := hfB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    simpa using this

lemma pd3_second_spec (hD : D.Valid) : D.SecondSpec D.second := by
  have h := pd3_exists_second hD
  have heq : D.second = Classical.choose h := by
    funext i; simp [second, h]
  rw [heq]; exact Classical.choose_spec h

/-- **Second pieces (j).** The primary and second pieces use every one of the `2p` copies
exactly once; everyone above the block gets a second `X` and everyone below a second `Y`
(Section B.4, lines 1807–1810). -/
theorem second_pieces_spec (hD : D.Valid) :
    Function.Bijective (Sum.elim D.prim D.second) ∧
      (∀ i, D.blockHi < D.premium i → (D.second i).1 = true) ∧
      (∀ i, D.premium i < D.blockLo → (D.second i).1 = false) := by
  obtain ⟨hinj, hnot, hA, hB⟩ := pd3_second_spec hD
  refine ⟨?_, hA, hB⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · simp only [Sum.elim_inl] at hij; rw [pd3_prim_injective hij]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩) (hnot j)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hij.symm⟩) (hnot i)
    · simp only [Sum.elim_inr] at hij; rw [hinj hij]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega

lemma pd3_raw_bounds (hD : D.Valid) (i : PB) (c : Bool × Fin (Fintype.card PB)) :
    |D.raw i c - (if c.1 then D.Λ * (1 + (D.q i - D.c₀) / 4)
      else D.Λ * (1 - (D.q i - D.c₀) / 4))| ≤ D.err i := by
  obtain ⟨b, a⟩ := c
  cases b
  · simpa [raw] using hD.accY i a
  · simpa [raw] using hD.accX i a

/-- Any copy whose family agrees with the side of the block that buyer `i` is on has raw
shortfall at most `7η` for `i`. -/
lemma pd3_raw_sub_le (hD : D.Valid) (i : PB) (c c' : Bool × Fin (Fintype.card PB))
    (h1 : c'.1 = true → D.blockLo ≤ D.premium i) (h2 : c'.1 = false → D.premium i ≤ D.blockHi) :
    D.raw i c - D.raw i c' ≤ 7 * D.η := by
  have hc := abs_le.mp (pd3_raw_bounds hD i c)
  have hc' := abs_le.mp (pd3_raw_bounds hD i c')
  have hθ := abs_le.mp (abs_premium_sub_le hD i)
  have he := pd3_err_le hD i
  have he0 := pd3_err_nonneg hD i
  have hlo := abs_le.mp (pd3_abs_blockLo_le hD)
  have hhi := abs_le.mp (pd3_abs_blockHi_le hD)
  obtain ⟨b, a⟩ := c
  obtain ⟨b', a'⟩ := c'
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc hc' h1 h2
  · linarith [hc.1, hc.2, hc'.1, hc'.2]
  · have := h1 trivial
    linarith [hc.1, hc.2, hc'.1, hc'.2, hθ.1, hθ.2, hlo.1, hlo.2]
  · have := h2 trivial
    linarith [hc.1, hc.2, hc'.1, hc'.2, hθ.1, hθ.2, hhi.1, hhi.2]
  · linarith [hc.1, hc.2, hc'.1, hc'.2]

/-- **Second pieces (j): shortfall.** The raw shortfall of every buyer on her second piece is
at most `7η`: her assigned family loses at most `3η` in net value at the original prices, and any
copy is within `2η` of its family's net maximum in raw value (Section B.4, lines 1809–1813). -/
theorem raw_sub_raw_second_le (hD : D.Valid) (i : PB) (c : Bool × Fin (Fintype.card PB)) :
    D.raw i c - D.raw i (D.second i) ≤ 7 * D.η := by
  obtain ⟨-, hA, hB⟩ := second_pieces_spec hD
  refine pd3_raw_sub_le hD i c _ (fun h => ?_) (fun h => ?_)
  · by_contra hcon
    have := hB i (not_le.mp hcon)
    rw [h] at this; exact Bool.noConfusion this
  · by_contra hcon
    have := hA i (not_le.mp hcon)
    rw [h] at this; exact Bool.noConfusion this

/-- **Adjusted prices (k): range.** The adjusted prices have range at most `2η + |x| ≤ 6η`
(Section B.4, lines 1817–1818). -/
theorem adjPrice_sub_le (hD : D.Valid) (c c' : Bool × Fin (Fintype.card PB)) :
    D.adjPrice c - D.adjPrice c' ≤ 6 * D.η := by
  have hx := abs_le.mp (abs_shift_le hD)
  have hX := fun a => (option_prices hD).1 a
  have hY := fun a => (option_prices hD).2.1 a
  obtain ⟨b, a⟩ := c
  obtain ⟨b', a'⟩ := c'
  cases b <;> cases b' <;> simp only [adjPrice, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [(hX a).1, (hX a).2, (hY a).1, (hY a).2, (hX a').1, (hX a').2, (hY a').1,
      (hY a').2, hx.1, hx.2]

/-- **Adjusted prices (k): primary favorite.** Each buyer's primary piece is a net favorite at
the adjusted prices, with an advantage of at least `g/2` over every copy of the opposite family
(Section B.4, lines 1802–1803). -/
theorem raw_sub_adjPrice_le_prim (hD : D.Valid) (i : PB) (c : Bool × Fin (Fintype.card PB)) :
    D.raw i c - D.adjPrice c + (if c.1 ≠ (D.prim i).1 then D.g / 2 else 0) ≤
      D.raw i (D.prim i) - D.adjPrice (D.prim i) := by
  obtain ⟨b, a⟩ := c
  have hsX := famPrice_supporting D.X i a
  have hsY := famPrice_supporting D.Y i a
  have hnX := pd3_le_famNet D.Y i a
  have hnY := pd3_le_famNet D.X i a
  cases hp : D.primX i
  · have hadv := half_g_le_shift_sub_premium hD hp
    have hprim : D.prim i = (false, famAssign D.Y i) := by simp [prim, hp]
    rw [hprim]
    unfold premium netX netY famNet at hadv
    cases b <;> simp only [raw, adjPrice, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false, not_false_eq_true, Bool.true_eq_false] <;> unfold famNet at hnX hnY <;>
      linarith
  · have hadv := half_g_le_premium_sub_shift hD hp
    have hprim : D.prim i = (true, famAssign D.X i) := by simp [prim, hp]
    rw [hprim]
    unfold premium netX netY famNet at hadv
    cases b <;> simp only [raw, adjPrice, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false, not_false_eq_true] <;> unfold famNet at hnX hnY <;>
      linarith

end OptionData

/-! ### Summary -/

namespace OptionData

variable {D : OptionData PB}

/-- **Option families after a restart (Section B.4, lines 1771–1813).** With
`p = |PB|`, `g = Λd/(8p)`, the block `[blockLo, blockHi]`, the counts `a = aboveCount` and
`b = belowCount`, and the shift `x = shift`:
the premiums are within `2 err_i` of `Λ (q_i - c₀) / 2`; two designated premiums differ by more
than `pg`; the median premium has magnitude at most `2η`; the block contains it, is narrower than
`pg`, is separated by more than `g` from all other premiums, has premiums of magnitude at most
`3η` and at most one designated buyer; `2a ≤ p`, `2b ≤ p` and `t ≤ a + b + 1`; `|x| ≤ 4η` and
every buyer prefers her primary family by at least `g/2` after the shift; the primary and second
pieces use the `2p` copies exactly once, with a second `X` above the block and a second `Y` below
it, and the second piece has raw shortfall at most `7η`; the adjusted prices have range at most
`6η` and the primary piece is a net favorite with margin `g/2` across families. -/
theorem option_families_spec (hD : D.Valid) :
    (∀ i, |D.premium i - D.Λ * (D.q i - D.c₀) / 2| ≤ 2 * D.err i) ∧
    (∀ i ∈ D.Des, ∀ j ∈ D.Des, i ≠ j →
      (Fintype.card PB : ℝ) * D.g < |D.premium i - D.premium j|) ∧
    ((∃ m, D.IsMedianRank m ∧ D.premium m = D.medVal) ∧ |D.medVal| ≤ 2 * D.η) ∧
    (D.blockLo ≤ D.medVal ∧ D.medVal ≤ D.blockHi ∧
      D.blockHi - D.blockLo < (Fintype.card PB : ℝ) * D.g ∧
      (∀ i, D.premium i < D.blockLo → D.premium i < D.blockLo - D.g) ∧
      (∀ i, D.blockHi < D.premium i → D.blockHi + D.g < D.premium i) ∧
      (∀ i, D.blockLo ≤ D.premium i → D.premium i ≤ D.blockHi → |D.premium i| ≤ 3 * D.η) ∧
      (D.Des.filter (fun i => D.blockLo ≤ D.premium i ∧ D.premium i ≤ D.blockHi)).card ≤ 1) ∧
    (2 * D.aboveCount ≤ Fintype.card PB ∧ 2 * D.belowCount ≤ Fintype.card PB ∧
      D.Des.card ≤ D.aboveCount + D.belowCount + 1) ∧
    (|D.shift| ≤ 4 * D.η ∧
      (∀ i, D.primX i = true → D.g / 2 ≤ D.premium i - D.shift) ∧
      (∀ i, D.primX i = false → D.g / 2 ≤ D.shift - D.premium i)) ∧
    (Function.Bijective (Sum.elim D.prim D.second) ∧
      (∀ i, D.blockHi < D.premium i → (D.second i).1 = true) ∧
      (∀ i, D.premium i < D.blockLo → (D.second i).1 = false) ∧
      (∀ i c, D.raw i c - D.raw i (D.second i) ≤ 7 * D.η)) ∧
    ((∀ c c', D.adjPrice c - D.adjPrice c' ≤ 6 * D.η) ∧
      (∀ i c, D.raw i c - D.adjPrice c + (if c.1 ≠ (D.prim i).1 then D.g / 2 else 0) ≤
        D.raw i (D.prim i) - D.adjPrice (D.prim i))) :=
  ⟨abs_premium_sub_le hD,
   fun _ hi _ hj hij => card_mul_g_lt_abs_premium_sub hD hi hj hij,
   ⟨pd3_medVal_spec hD, abs_medVal_le hD⟩,
   ⟨pd3_blockLo_le_medVal hD, pd3_medVal_le_blockHi hD, blockHi_sub_blockLo_lt hD,
    fun _ h => gap_below_block hD h, fun _ h => gap_above_block hD h,
    fun _ h1 h2 => abs_premium_le_of_mem_block hD h1 h2, card_des_block_le_one hD⟩,
   block_counts hD,
   ⟨abs_shift_le hD, fun _ h => half_g_le_premium_sub_shift hD h,
    fun _ h => half_g_le_shift_sub_premium hD h⟩,
   ⟨(second_pieces_spec hD).1, (second_pieces_spec hD).2.1, (second_pieces_spec hD).2.2,
    raw_sub_raw_second_le hD⟩,
   ⟨adjPrice_sub_le hD, raw_sub_adjPrice_le_prim hD⟩⟩

end OptionData

end OptionFamilies

/-! ## Section B.4: the second pieces move with the base (lines 1801–1816) -/

section AugmentedRematch

/-- Data of the augmented-base rematch of Section B.4 (lines 1801–1816), in parent bank units.
Positive buyers `PB` hold positive titles `PT` through the current matching `M`, and the part of a
title `l` is the part of its holder `M.symm l`. Frozen titles `Fr` carry no options. Each positive
buyer `j` holds one *second* piece and one *primary* piece of the option families, whose raw values
to buyer `i` are `Sec i j` and `Pri i j`; the primary piece of `j` carries the adjusted price
`adj j` and belongs to the family `fam j`. -/
structure AugmentData (PB PT ι Fr : Type*) where
  /-- Open comparisons among positive buyers and positive titles. -/
  G : BipOpenGraph PB PT
  /-- The current matching. -/
  M : PB ≃ PT
  /-- The part of each positive buyer. -/
  part : PB → ι
  /-- Rounded base values `Bas i l` of the titles' base grants. -/
  Bas : PB → PT → ℝ
  /-- Values of the frozen titles' bundles. -/
  FrV : PB → Fr → ℝ
  /-- Which frozen titles are open comparisons of a buyer. -/
  FrOpen : PB → Fr → Prop
  /-- `Sec i j`: buyer `i`'s raw value of buyer `j`'s second piece. -/
  Sec : PB → PB → ℝ
  /-- `Pri i j`: buyer `i`'s raw value of buyer `j`'s primary piece. -/
  Pri : PB → PB → ℝ
  /-- Adjusted price of buyer `j`'s primary piece. -/
  adj : PB → ℝ
  /-- Family (`X` or `Y`) of buyer `j`'s primary piece. -/
  fam : PB → Bool
  /-- Rounding accuracy `η`. -/
  η : ℝ
  /-- Bank rate `γ₀`. -/
  γ₀ : ℝ
  /-- Separating gap `g` of the premiums. -/
  g : ℝ

namespace AugmentData

variable {PB PT ι Fr : Type*}

/-- Hypotheses of Section B.4 (lines 1795–1806) on the augmented-base data: the rounded bases have
within-part shortfalls at most `2η` and outside margins above `20γ₀ - 2η`, a second piece falls
short of any other copy by at most `7η`, every buyer's primary piece is her net favorite at the
adjusted prices (with advantage `g/2` over the opposite family), and the adjusted prices have range
at most `6η`. -/
structure Valid (D : AugmentData PB PT ι Fr) : Prop where
  eta_nonneg : 0 ≤ D.η
  g_nonneg : 0 ≤ D.g
  matched_open : ∀ i, (i, D.M i) ∈ D.G.edges
  base_within : ∀ i l, (i, l) ∈ D.G.edges → D.part (D.M.symm l) = D.part i →
    D.Bas i l - D.Bas i (D.M i) ≤ 2 * D.η
  base_out : ∀ i l, (i, l) ∈ D.G.edges → D.part (D.M.symm l) ≠ D.part i →
    D.Bas i l + 20 * D.γ₀ - 2 * D.η ≤ D.Bas i (D.M i)
  frozen_out : ∀ i f, D.FrOpen i f → D.FrV i f + 20 * D.γ₀ - 2 * D.η ≤ D.Bas i (D.M i)
  sec_nonneg : ∀ i j, 0 ≤ D.Sec i j
  pri_nonneg : ∀ i j, 0 ≤ D.Pri i j
  sec_short : ∀ i j, D.Sec i j - D.Sec i i ≤ 7 * D.η
  pri_support : ∀ i j,
    D.Pri i j - D.adj j + (if D.fam j ≠ D.fam i then D.g / 2 else 0) ≤ D.Pri i i - D.adj i
  adj_range : ∀ j j', D.adj j - D.adj j' ≤ 6 * D.η

variable [DecidableEq ι]

/-- The within-part open graph: the open comparisons whose title lies in the buyer's own part
(Section B.4, line 1809, "rematch these augmented bases within each positive part"). -/
def withinGraph (D : AugmentData PB PT ι Fr) : BipOpenGraph PB PT :=
  ⟨D.G.edges.filter (fun e => D.part (D.M.symm e.2) = D.part e.1)⟩

lemma mem_withinGraph_edges (D : AugmentData PB PT ι Fr) {i : PB} {l : PT} :
    (i, l) ∈ D.withinGraph.edges ↔ (i, l) ∈ D.G.edges ∧ D.part (D.M.symm l) = D.part i := by
  simp [withinGraph]

/-- Augmented base value (Section B.4, line 1808): the second piece of the current holder
`M.symm l` is attached to the base of title `l`. -/
def aug (D : AugmentData PB PT ι Fr) (i : PB) (l : PT) : ℝ :=
  D.Bas i l + D.Sec i (D.M.symm l)

variable [Fintype PB] [DecidableEq PB] [Fintype PT] [DecidableEq PT]

/-- A maximum-weight perfect matching of the within-part graph for the augmented bases
(Section B.4, lines 1809–1811). -/
noncomputable def augRematch (D : AugmentData PB PT ι Fr) : PB ≃ PT :=
  if h : D.withinGraph.perfectMatchings.Nonempty then
    Classical.choose (D.withinGraph.exists_max_matching h D.aug)
  else D.M

/-- Minimum supporting subsidies of the augmented rematch (Section A.1 via `Subsidies.lean`). -/
noncomputable def augSubsidy (D : AugmentData PB PT ι Fr) : PT → ℝ :=
  D.withinGraph.minSubsidy D.aug D.augRematch

/-- Final value (Section B.4, line 1812): the primary piece of the new holder
`augRematch.symm l` is attached to the augmented base of title `l`. -/
noncomputable def finVal (D : AugmentData PB PT ι Fr) (i : PB) (l : PT) : ℝ :=
  D.aug i l + D.Pri i (D.augRematch.symm l)

/-- Combined subsidy (Section B.4, lines 1812–1813): the supporting subsidy minus the adjusted
price of the primary piece attached to the title. -/
noncomputable def combinedSubsidy (D : AugmentData PB PT ι Fr) (l : PT) : ℝ :=
  D.augSubsidy l - D.adj (D.augRematch.symm l)

lemma pd4_M_mem (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    D.M ∈ D.withinGraph.perfectMatchings :=
  BipOpenGraph.mem_perfectMatchings.mpr fun i =>
    D.mem_withinGraph_edges.mpr ⟨hD.matched_open i, by simp⟩

lemma pd4_ne (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    D.withinGraph.perfectMatchings.Nonempty :=
  ⟨D.M, D.pd4_M_mem hD⟩

lemma pd4_augRematch_spec (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    D.augRematch ∈ D.withinGraph.perfectMatchings ∧
      BipOpenGraph.matchingScore D.aug D.augRematch =
        D.withinGraph.maxMatchingScore (D.pd4_ne hD) D.aug := by
  unfold augRematch
  split_ifs with h
  · exact Classical.choose_spec (D.withinGraph.exists_max_matching h D.aug)
  · exact absurd (D.pd4_ne hD) h

lemma pd4_rowShortfall_le {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (i : Buyer) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ t) : G.rowShortfall A M i ≤ t := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun l hl => h l (G.mem_neighbors.mp hl)
  · exact ht

omit [Fintype PB] in
/-- Before rematching, the augmented bases have within-part shortfalls at most `9η`
(Section B.4, lines 1809–1810). -/
lemma aug_shortfall_le (D : AugmentData PB PT ι Fr) (hD : D.Valid) (i : PB) :
    D.withinGraph.rowShortfall D.aug D.M i ≤ 9 * D.η := by
  refine pd4_rowShortfall_le _ _ _ _ (by linarith [hD.eta_nonneg]) fun l hl => ?_
  obtain ⟨hG, hpart⟩ := D.mem_withinGraph_edges.mp hl
  have h1 := hD.base_within i l hG hpart
  have h2 := hD.sec_short i (D.M.symm l)
  simp only [aug, Equiv.symm_apply_apply]
  linarith

lemma pd4_sum_shortfall_le (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    ∑ u : PB, D.withinGraph.rowShortfall D.aug D.M u ≤ (Fintype.card PB : ℝ) * (9 * D.η) := by
  have h := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset PB)) => D.aug_shortfall_le hD u
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- Rematch loss (Section A.1): each buyer loses at most `9kη` of augmented value against her
previous title. -/
lemma aug_rematch_loss_le (D : AugmentData PB PT ι Fr) (hD : D.Valid) (i : PB) :
    D.aug i (D.M i) - D.aug i (D.augRematch i) ≤ 9 * (Fintype.card PB : ℝ) * D.η := by
  obtain ⟨hmem, hopt⟩ := D.pd4_augRematch_spec hD
  have h := BipOpenGraph.rematch_loss_le_sum_rowShortfall (G := D.withinGraph) (D.pd4_ne hD)
    D.aug (D.pd4_M_mem hD) hmem hopt i
  have h2 := D.pd4_sum_shortfall_le hD
  linarith

/-- The augmented rematch is a perfect matching of the within-part graph, so it keeps every buyer
in her part (Section B.4, line 1809). -/
theorem augRematch_mem_and_part (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    D.augRematch ∈ D.withinGraph.perfectMatchings ∧
      ∀ i, D.part (D.M.symm (D.augRematch i)) = D.part i := by
  obtain ⟨hmem, _⟩ := D.pd4_augRematch_spec hD
  refine ⟨hmem, fun i => ?_⟩
  exact (D.mem_withinGraph_edges.mp (BipOpenGraph.mem_perfectMatchings.mp hmem i)).2

/-- The supporting subsidies of the augmented rematch lie in `[0, 9kη]` (Section B.4,
lines 1810–1811, via `minSubsidy_le_card_mul`). -/
theorem augSubsidy_bounds (D : AugmentData PB PT ι Fr) (hD : D.Valid) (l : PT) :
    0 ≤ D.augSubsidy l ∧ D.augSubsidy l ≤ 9 * (Fintype.card PB : ℝ) * D.η := by
  obtain ⟨hmem, hopt⟩ := D.pd4_augRematch_spec hD
  refine ⟨D.withinGraph.minSubsidy_nonneg D.aug D.augRematch l, ?_⟩
  have h := BipOpenGraph.minSubsidy_le_card_mul (G := D.withinGraph) (D.pd4_ne hD) D.aug
    (D.pd4_M_mem hD) hmem hopt (t := 9 * D.η) (D.aug_shortfall_le hD) l
  unfold augSubsidy
  linarith

/-- The supports add (Section B.4, lines 1812–1814): at the combined subsidies every buyer weakly
prefers her new title to any within-part rival, and by at least `g/2` when the rival's primary
piece belongs to the opposite family. -/
theorem combined_supported (D : AugmentData PB PT ι Fr) (hD : D.Valid) {i : PB} {l : PT}
    (hil : (i, l) ∈ D.withinGraph.edges) :
    D.finVal i l + D.combinedSubsidy l +
        (if D.fam (D.augRematch.symm l) ≠ D.fam i then D.g / 2 else 0) ≤
      D.finVal i (D.augRematch i) + D.combinedSubsidy (D.augRematch i) := by
  obtain ⟨hmem, hopt⟩ := D.pd4_augRematch_spec hD
  have hsupp := BipOpenGraph.isSupportingSubsidy_minSubsidy (G := D.withinGraph) (D.pd4_ne hD)
    D.aug hmem hopt
  have h1 := hsupp.2 i l hil
  have h2 := hD.pri_support i (D.augRematch.symm l)
  simp only [finVal, combinedSubsidy, augSubsidy, Equiv.symm_apply_apply]
  linarith

/-- The combined subsidies have range at most `R = (9k + 6)η` (Section B.4, line 1815). -/
theorem combinedSubsidy_range (D : AugmentData PB PT ι Fr) (hD : D.Valid) (l l' : PT) :
    D.combinedSubsidy l - D.combinedSubsidy l' ≤ (9 * (Fintype.card PB : ℝ) + 6) * D.η := by
  have h1 := (D.augSubsidy_bounds hD l).2
  have h2 := (D.augSubsidy_bounds hD l').1
  have h3 := hD.adj_range (D.augRematch.symm l') (D.augRematch.symm l)
  unfold combinedSubsidy
  linarith

/-- Actual within-part shortfalls are at most `R = (9k + 6)η` (Section B.4, lines 1814–1815). -/
theorem finVal_within_shortfall (D : AugmentData PB PT ι Fr) (hD : D.Valid) {i : PB} {l : PT}
    (hil : (i, l) ∈ D.withinGraph.edges) :
    D.finVal i l - D.finVal i (D.augRematch i) ≤ (9 * (Fintype.card PB : ℝ) + 6) * D.η := by
  have h1 := D.combined_supported hD hil
  have h2 := D.combinedSubsidy_range hD (D.augRematch i) l
  have h3 : (0 : ℝ) ≤ (if D.fam (D.augRematch.symm l) ≠ D.fam i then D.g / 2 else 0) := by
    split_ifs
    · linarith [hD.g_nonneg]
    · exact le_rfl
  linarith

/-- Physical outside margins after the rematch exceed `20γ₀ - (9k + 15)η`, against positive titles
of other parts and against open frozen titles (Section B.4, lines 1815–1816). -/
theorem finVal_outside_margin (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    (∀ i l, (i, l) ∈ D.G.edges → D.part (D.M.symm l) ≠ D.part i →
        D.finVal i l + 20 * D.γ₀ - (9 * (Fintype.card PB : ℝ) + 15) * D.η ≤
          D.finVal i (D.augRematch i)) ∧
      ∀ i f, D.FrOpen i f →
        D.FrV i f + 20 * D.γ₀ - (9 * (Fintype.card PB : ℝ) + 15) * D.η ≤
          D.finVal i (D.augRematch i) := by
  constructor
  · intro i l hil hpart
    have h1 := hD.base_out i l hil hpart
    have h2 := hD.sec_short i (D.M.symm l)
    have h3 := hD.pri_support i (D.augRematch.symm l)
    have h4 := hD.adj_range (D.augRematch.symm l) i
    have h5 := D.aug_rematch_loss_le hD i
    have h6 : (0 : ℝ) ≤
        (if D.fam (D.augRematch.symm l) ≠ D.fam i then D.g / 2 else 0) := by
      split_ifs
      · linarith [hD.g_nonneg]
      · exact le_rfl
    simp only [finVal, aug, Equiv.symm_apply_apply] at h5 ⊢
    linarith
  · intro i f hf
    have h1 := hD.frozen_out i f hf
    have h2 := hD.sec_nonneg i i
    have h3 := hD.pri_nonneg i i
    have h5 := D.aug_rematch_loss_le hD i
    have h6 := hD.eta_nonneg
    simp only [finVal, aug, Equiv.symm_apply_apply] at h5 ⊢
    have hk : (0 : ℝ) ≤ Fintype.card PB := Nat.cast_nonneg _
    nlinarith

/-- **Augmented rematch (Section B.4, lines 1801–1816).** Attaching the second pieces to the current
base titles, rematching within each positive part by maximum weight, attaching each buyer's primary
piece to her new title and subtracting its adjusted price from the supporting subsidy gives, with
`k = |PB|` and `R = (9k + 6)η`:
(a) a perfect matching of the within-part graph that keeps every buyer in her part;
(b) supports that add, preserving the full `g/2` advantage across families;
(c) supporting subsidies in `[0, 9kη]` and combined subsidies of range at most `R`;
(d) actual within-part shortfalls at most `R`;
(e) outside margins above `20γ₀ - (9k + 15)η` against positive titles of other parts and frozen
titles. -/
theorem augment_rematch_spec (D : AugmentData PB PT ι Fr) (hD : D.Valid) :
    (D.augRematch ∈ D.withinGraph.perfectMatchings ∧
      ∀ i, D.part (D.M.symm (D.augRematch i)) = D.part i) ∧
    (∀ i l, (i, l) ∈ D.withinGraph.edges →
      D.finVal i l + D.combinedSubsidy l +
          (if D.fam (D.augRematch.symm l) ≠ D.fam i then D.g / 2 else 0) ≤
        D.finVal i (D.augRematch i) + D.combinedSubsidy (D.augRematch i)) ∧
    ((∀ l, 0 ≤ D.augSubsidy l ∧ D.augSubsidy l ≤ 9 * (Fintype.card PB : ℝ) * D.η) ∧
      ∀ l l', D.combinedSubsidy l - D.combinedSubsidy l' ≤
        (9 * (Fintype.card PB : ℝ) + 6) * D.η) ∧
    (∀ i l, (i, l) ∈ D.withinGraph.edges →
      D.finVal i l - D.finVal i (D.augRematch i) ≤ (9 * (Fintype.card PB : ℝ) + 6) * D.η) ∧
    ((∀ i l, (i, l) ∈ D.G.edges → D.part (D.M.symm l) ≠ D.part i →
        D.finVal i l + 20 * D.γ₀ - (9 * (Fintype.card PB : ℝ) + 15) * D.η ≤
          D.finVal i (D.augRematch i)) ∧
      ∀ i f, D.FrOpen i f →
        D.FrV i f + 20 * D.γ₀ - (9 * (Fintype.card PB : ℝ) + 15) * D.η ≤
          D.finVal i (D.augRematch i)) :=
  ⟨D.augRematch_mem_and_part hD, fun _ _ hil => D.combined_supported hD hil,
    ⟨D.augSubsidy_bounds hD, D.combinedSubsidy_range hD⟩,
    fun _ _ hil => D.finVal_within_shortfall hD hil, D.finVal_outside_margin hD⟩

end AugmentData

end AugmentedRematch

/-! ## Section B.4: passing the division to the child (lines 1817–1835) -/

section UnitConversion

/-- Shifting subsidies to minimum zero (Section B.4, line 1818): if the combined subsidies `cs` have
range at most `R` on a nonempty set `s` of titles, the shifted subsidies lie in `[0, R]`, and as
constant rates on a bank at rate `γ₀ > 0` they spend at most `|s| R / γ₀`. -/
theorem shifted_subsidy_bounds {T : Type*} (s : Finset T) (hs : s.Nonempty) (cs : T → ℝ)
    {R γ₀ : ℝ} (hγ : 0 < γ₀) (hrange : ∀ l ∈ s, ∀ l' ∈ s, cs l - cs l' ≤ R) :
    (∀ l ∈ s, 0 ≤ cs l - s.inf' hs cs ∧ cs l - s.inf' hs cs ≤ R) ∧
      ∑ l ∈ s, (cs l - s.inf' hs cs) / γ₀ ≤ (s.card : ℝ) * R / γ₀ := by
  have hb : ∀ l ∈ s, 0 ≤ cs l - s.inf' hs cs ∧ cs l - s.inf' hs cs ≤ R := by
    intro l hl
    obtain ⟨l₀, hl₀, heq⟩ := Finset.exists_mem_eq_inf' hs cs
    refine ⟨sub_nonneg.mpr (Finset.inf'_le cs hl), ?_⟩
    rw [heq]
    exact hrange l hl l₀ hl₀
  refine ⟨hb, ?_⟩
  calc ∑ l ∈ s, (cs l - s.inf' hs cs) / γ₀ ≤ ∑ _l ∈ s, R / γ₀ :=
        Finset.sum_le_sum fun l hl => div_le_div_of_nonneg_right (hb l hl).2 hγ.le
    _ = (s.card : ℝ) * R / γ₀ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- With `R = (9k + 6)η`, `η = Λ^{10} γ₀` and at most `k` titles, the shifted subsidy rates spend
at most `kR/γ₀ = k(9k + 6)Λ^{10}`, which is less than `1/4` (Section B.4, line 1819). -/
theorem shifted_subsidy_rates_lt {T : Type*} (s : Finset T) (hs : s.Nonempty) (cs : T → ℝ)
    {k : ℕ} {Λ γ₀ : ℝ} (hγ : 0 < γ₀) (hcard : s.card ≤ k)
    (hrange : ∀ l ∈ s, ∀ l' ∈ s, cs l - cs l' ≤ (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀))
    (hsmall : (k : ℝ) * (9 * k + 6) * Λ ^ 10 < 1 / 4) :
    ∑ l ∈ s, (cs l - s.inf' hs cs) / γ₀ ≤ (k : ℝ) * (9 * k + 6) * Λ ^ 10 ∧
      ∑ l ∈ s, (cs l - s.inf' hs cs) / γ₀ < 1 / 4 := by
  obtain ⟨_, hsum⟩ := shifted_subsidy_bounds s hs cs hγ hrange
  obtain ⟨l₀, hl₀⟩ := id hs
  have hR : 0 ≤ (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀) := by simpa using hrange l₀ hl₀ l₀ hl₀
  have hc : (s.card : ℝ) ≤ k := by exact_mod_cast hcard
  have h1 : (s.card : ℝ) * ((9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀)) / γ₀ ≤
      (k : ℝ) * (9 * k + 6) * Λ ^ 10 := by
    rw [div_le_iff₀ hγ]
    calc (s.card : ℝ) * ((9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀))
        ≤ (k : ℝ) * ((9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀)) := mul_le_mul_of_nonneg_right hc hR
      _ = (k : ℝ) * (9 * k + 6) * Λ ^ 10 * γ₀ := by ring
  exact ⟨hsum.trans h1, (hsum.trans h1).trans_lt hsmall⟩

lemma pd4_pow_ten_le {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 1 / 2) : Λ ^ 10 ≤ 1 / 1024 := by
  have h := pow_le_pow_left₀ hΛ0 hΛ 10
  norm_num at h
  linarith

/-- Change of units (Section B.4, lines 1819–1823): a subsidy `σ ∈ [0, R]` in parent units becomes
the constant rate `σ/γ₀`, while a buyer valuing the child bank at `z ∈ [γ₀ - η, γ₀ + η]` would need
`σ/z` in child units. The error is at most `Rη/(γ₀(γ₀ - η)) ≤ 20k²Λ^{20}`, where `R = (9k + 6)η`
and `η = Λ^{10} γ₀`. -/
theorem unit_change_error_le {k : ℕ} (hk : 1 ≤ k) {Λ γ₀ σ z : ℝ} (hγ : 0 < γ₀) (hΛ0 : 0 < Λ)
    (hΛ : Λ ≤ 1 / 2) (hσ0 : 0 ≤ σ) (hσR : σ ≤ (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀))
    (hz1 : γ₀ - Λ ^ 10 * γ₀ ≤ z) (hz2 : z ≤ γ₀ + Λ ^ 10 * γ₀) :
    |σ / γ₀ - σ / z| ≤ (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀) * (Λ ^ 10 * γ₀) /
        (γ₀ * (γ₀ - Λ ^ 10 * γ₀)) ∧
      (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀) * (Λ ^ 10 * γ₀) / (γ₀ * (γ₀ - Λ ^ 10 * γ₀)) ≤
        20 * (k : ℝ) ^ 2 * Λ ^ 20 := by
  set a : ℝ := Λ ^ 10 with ha_def
  have ha0 : 0 < a := pow_pos hΛ0 10
  have ha : a ≤ 1 / 1024 := pd4_pow_ten_le hΛ0.le hΛ
  have hgap : 0 < γ₀ - a * γ₀ := by nlinarith
  have hz0 : 0 < z := lt_of_lt_of_le hgap hz1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR0 : 0 ≤ (9 * (k : ℝ) + 6) * (a * γ₀) := by positivity
  constructor
  · have hid : σ / γ₀ - σ / z = σ * (z - γ₀) / (γ₀ * z) := by
      field_simp
    have habs : |z - γ₀| ≤ a * γ₀ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hid, abs_div, abs_mul, abs_of_nonneg hσ0, abs_of_pos (mul_pos hγ hz0)]
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul hσR habs (abs_nonneg _) hR0
    · exact mul_pos hγ hgap
    · exact mul_le_mul_of_nonneg_left hz1 hγ.le
  · rw [div_le_iff₀ (mul_pos hγ hgap)]
    have h20 : Λ ^ 20 = a ^ 2 := by rw [ha_def, ← pow_mul]
    rw [h20]
    have hkey : 9 * (k : ℝ) + 6 ≤ 20 * (k : ℝ) ^ 2 * (1 - a) := by nlinarith
    have hpos : 0 ≤ a ^ 2 * γ₀ ^ 2 := by positivity
    calc (9 * (k : ℝ) + 6) * (a * γ₀) * (a * γ₀) = a ^ 2 * γ₀ ^ 2 * (9 * (k : ℝ) + 6) := by ring
      _ ≤ a ^ 2 * γ₀ ^ 2 * (20 * (k : ℝ) ^ 2 * (1 - a)) := mul_le_mul_of_nonneg_left hkey hpos
      _ = 20 * (k : ℝ) ^ 2 * a ^ 2 * (γ₀ * (γ₀ - a * γ₀)) := by ring

/-- A buyer's within-part shortfall `x ∈ [0, R]` in parent units is at most `R/(γ₀ - η)` in child
units, for any child-bank value `z ≥ γ₀ - η > 0` (Section B.4, lines 1827–1828). -/
theorem child_units_shortfall_le {x R z γ₀ η : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R)
    (hgap : 0 < γ₀ - η) (hz : γ₀ - η ≤ z) : x / z ≤ R / (γ₀ - η) :=
  div_le_div₀ (hx0.trans hxR) hxR hgap hz

/-- The pre-grant shortfall in child units, `R/(γ₀ - η)` with `R = (9k + 6)η` and
`η = Λ^{10} γ₀`, is at most `2(9k + 6)Λ^{10}` (Section B.4, lines 1827–1828). -/
theorem child_pregrant_shortfall_le {k : ℕ} {Λ γ₀ : ℝ} (hγ : 0 < γ₀) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 1 / 2) :
    (9 * (k : ℝ) + 6) * (Λ ^ 10 * γ₀) / (γ₀ - Λ ^ 10 * γ₀) ≤ 2 * (9 * (k : ℝ) + 6) * Λ ^ 10 := by
  have ha : Λ ^ 10 ≤ 1 / 1024 := pd4_pow_ten_le hΛ0 hΛ
  have ha0 : 0 ≤ Λ ^ 10 := pow_nonneg hΛ0 10
  have hgap : 0 < γ₀ - Λ ^ 10 * γ₀ := by nlinarith
  rw [div_le_iff₀ hgap]
  have h : 0 ≤ (9 * (k : ℝ) + 6) * Λ ^ 10 * γ₀ := by positivity
  nlinarith [mul_nonneg h (by linarith : (0 : ℝ) ≤ 1 - 2 * Λ ^ 10)]

/-- The separating advantage in child units (Section B.4, lines 1824–1825): with `g = Λd/(8p)`,
`d > Λη`, `η = Λ^{10} γ₀` and a child-bank value `0 < z ≤ γ₀ + η`, we have
`g/(2z) > Λ^{12}/(32p)`. -/
theorem advantage_gt {p : ℕ} (hp : 1 ≤ p) {Λ γ₀ d z : ℝ} (hγ : 0 < γ₀) (hΛ0 : 0 < Λ)
    (hΛ : Λ ≤ 1 / 2) (hd : Λ * (Λ ^ 10 * γ₀) < d) (hz0 : 0 < z)
    (hz : z ≤ γ₀ + Λ ^ 10 * γ₀) :
    Λ ^ 12 / (32 * p) < Λ * d / (8 * p) / (2 * z) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : Λ ^ 10 ≤ 1 / 1024 := pd4_pow_ten_le hΛ0.le hΛ
  rw [lt_div_iff₀ (by positivity)]
  have hz2 : 2 * z ≤ 4 * γ₀ := by nlinarith
  have hnum : Λ ^ 12 * γ₀ < Λ * d := by
    have h := mul_lt_mul_of_pos_left hd hΛ0
    calc Λ ^ 12 * γ₀ = Λ * (Λ * (Λ ^ 10 * γ₀)) := by ring
      _ < Λ * d := h
  calc Λ ^ 12 / (32 * p) * (2 * z) ≤ Λ ^ 12 / (32 * p) * (4 * γ₀) :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
    _ = Λ ^ 12 * γ₀ / (8 * p) := by field_simp; ring
    _ < Λ * d / (8 * p) := div_lt_div_of_pos_right hnum (by positivity)

/-- After subtracting the change-of-units error on both sides of a comparison, the advantage
`Λ^{12}/(32p)` still exceeds `4Λ^{15}` (Section B.4, lines 1824–1826), under the smallness
condition `32k(4Λ³ + 40k²Λ⁸) < 1`. -/
theorem prescribed_advantage_gt {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) {Λ : ℝ} (hΛ0 : 0 < Λ)
    (hsmall : 32 * (k : ℝ) * (4 * Λ ^ 3 + 40 * (k : ℝ) ^ 2 * Λ ^ 8) < 1) :
    4 * Λ ^ 15 < Λ ^ 12 / (32 * p) - 2 * (20 * (k : ℝ) ^ 2 * Λ ^ 20) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast hpk
  have hq : 32 * (p : ℝ) * (4 * Λ ^ 3 + 40 * (k : ℝ) ^ 2 * Λ ^ 8) < 1 := by
    refine lt_of_le_of_lt ?_ hsmall
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  calc (4 * Λ ^ 15 + 2 * (20 * (k : ℝ) ^ 2 * Λ ^ 20)) * (32 * p)
      = Λ ^ 12 * (32 * (p : ℝ) * (4 * Λ ^ 3 + 40 * (k : ℝ) ^ 2 * Λ ^ 8)) := by ring
    _ < Λ ^ 12 * 1 := mul_lt_mul_of_pos_left hq (by positivity)
    _ = Λ ^ 12 := mul_one _

/-- `τ_k` is antitone in `k ≥ 1`. -/
lemma pd4_tauK_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : tauK b ≤ tauK a := by
  unfold tauK bigN
  have ha' : (0 : ℝ) < ((1000 * a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ ha' (by exact_mod_cast Nat.mul_le_mul_left 1000 hab)

/-- The change-of-units error `20k²Λ^{20}` fits the child's entrance tolerance:
`20k²Λ^{20} ≤ τ_{|C|} Λ^{15}` for `1 ≤ |C| ≤ k` (Section B.4, line 1822), under the smallness
condition `Λ^5 ≤ τ_k/(20k²)`. -/
theorem unit_error_le_tauK_mul {k kC : ℕ} (hkC : 1 ≤ kC) (hkCk : kC ≤ k) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ5 : Λ ^ 5 ≤ tauK k / (20 * (k : ℝ) ^ 2)) :
    20 * (k : ℝ) ^ 2 * Λ ^ 20 ≤ tauK kC * Λ ^ 15 := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 20 * (k : ℝ) ^ 2 * Λ ^ 5 ≤ tauK k := by
    rw [le_div_iff₀ (by positivity)] at hΛ5
    linarith
  have h2 := pd4_tauK_anti hkC hkCk
  have h15 : 0 ≤ Λ ^ 15 := pow_nonneg hΛ0 15
  calc 20 * (k : ℝ) ^ 2 * Λ ^ 20 = (20 * (k : ℝ) ^ 2 * Λ ^ 5) * Λ ^ 15 := by ring
    _ ≤ tauK k * Λ ^ 15 := mul_le_mul_of_nonneg_right h1 h15
    _ ≤ tauK kC * Λ ^ 15 := mul_le_mul_of_nonneg_right h2 h15

/-- The physical outside margins exceed `18γ₀` (Section B.4, line 1815):
`20γ₀ - (9k + 15)η > 18γ₀` when `(9k + 15)Λ^{10} < 2`. -/
theorem margin_after_rematch_gt {k : ℕ} {Λ γ₀ : ℝ} (hγ : 0 < γ₀)
    (hsmall : (9 * (k : ℝ) + 15) * Λ ^ 10 < 2) :
    18 * γ₀ < 20 * γ₀ - (9 * (k : ℝ) + 15) * (Λ ^ 10 * γ₀) := by
  have h := mul_lt_mul_of_pos_right hsmall hγ
  nlinarith

/-- A margin of `18γ₀` covers any one outside bank, worth at most `γ₀ + η` (Section B.4,
line 1816). -/
theorem outside_bank_lt_margin {Λ γ₀ : ℝ} (hγ : 0 < γ₀) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 1 / 2) :
    γ₀ + Λ ^ 10 * γ₀ < 18 * γ₀ := by
  have ha : Λ ^ 10 ≤ 1 / 1024 := pd4_pow_ten_le hΛ0 hΛ
  nlinarith

/-- The child parameter (Section B.4, lines 1825–1826): `Λ^{15} ≥ Λ_C^{30}`, where `Λ_C` is
evaluated at the child size `|C| > k/2`. -/
theorem Lam_pow_thirty_child_le {L₀ D₀ k kC : ℕ} (hL : 1 ≤ L₀) (hkC : 1 ≤ kC)
    (hkCk : k < 2 * kC) :
    Lam L₀ D₀ kC ^ 30 ≤ Lam L₀ D₀ k ^ 15 := by
  have hL' : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hk2 : (k : ℝ) < 2 * kC := by exact_mod_cast hkCk
  have hkC' : (1 : ℝ) ≤ kC := by exact_mod_cast hkC
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP0 : 0 < P0 L₀ k := by unfold P0; positivity
  have hP0C : 0 < P0 L₀ kC := by unfold P0; positivity
  have hsq : P0 L₀ k ≤ P0 L₀ kC ^ 2 := by
    unfold P0
    have h1 : (k : ℝ) + 2 ≤ ((kC : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : (L₀ : ℝ) ≤ (L₀ : ℝ) ^ 2 := by nlinarith
    calc (L₀ : ℝ) * ((k : ℝ) + 2) ≤ (L₀ : ℝ) * ((kC : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (L₀ : ℝ) ^ 2 * ((kC : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((L₀ : ℝ) * ((kC : ℝ) + 2)) ^ 2 := by ring
  unfold Lam
  rw [← pow_mul, ← pow_mul, inv_pow, inv_pow]
  apply inv_anti₀ (pow_pos hP0 _)
  calc P0 L₀ k ^ (D₀ * 15) ≤ (P0 L₀ kC ^ 2) ^ (D₀ * 15) := pow_le_pow_left₀ hP0.le hsq _
    _ = P0 L₀ kC ^ (D₀ * 30) := by rw [← pow_mul]; ring_nf

lemma pd4_P0_ge {L₀ k : ℕ} (hL : 1000 ≤ L₀) :
    1000 * ((k : ℝ) + 2) ≤ P0 L₀ k := by
  unfold P0
  have hL' : (1000 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **Concrete smallness of `Λ` (Section B.4, lines 1699–1708).** For `L₀ ≥ 1000`, `D₀ ≥ 8` and
`k ≥ 1`, the parameter `Λ = P₀^{-D₀}` satisfies every smallness condition used in passing the
division to the child: `0 < Λ ≤ 1/2`, `k(9k + 6)Λ^{10} < 1/4` (the subsidy rates spend less than
`1/4`), `32k(4Λ³ + 40k²Λ⁸) < 1` (the advantage survives the unit change), `Λ^5 ≤ τ_k/(20k²)`
(the unit change fits the child tolerance), and `(9k + 15)Λ^{10} < 2` (outside margins above
`18γ₀`). -/
theorem Lam_small {L₀ D₀ k : ℕ} (hL : 1000 ≤ L₀) (hD : 8 ≤ D₀) (hk : 1 ≤ k) :
    0 < Lam L₀ D₀ k ∧ Lam L₀ D₀ k ≤ 1 / 2 ∧
    (k : ℝ) * (9 * k + 6) * Lam L₀ D₀ k ^ 10 < 1 / 4 ∧
    32 * (k : ℝ) * (4 * Lam L₀ D₀ k ^ 3 + 40 * (k : ℝ) ^ 2 * Lam L₀ D₀ k ^ 8) < 1 ∧
    Lam L₀ D₀ k ^ 5 ≤ tauK k / (20 * (k : ℝ) ^ 2) ∧
    (9 * (k : ℝ) + 15) * Lam L₀ D₀ k ^ 10 < 2 := by
  set K : ℝ := (k : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hk
  have hPge := pd4_P0_ge (k := k) hL
  have hP0 : 0 < P0 L₀ k := by linarith
  set u : ℝ := (P0 L₀ k)⁻¹ with hu_def
  have hu0 : 0 < u := inv_pos.mpr hP0
  have huP : u * P0 L₀ k = 1 := inv_mul_cancel₀ hP0.ne'
  have hu1 : u * (1000 * (K + 2)) ≤ 1 := by
    calc u * (1000 * (K + 2)) ≤ u * P0 L₀ k := mul_le_mul_of_nonneg_left hPge hu0.le
      _ = 1 := huP
  have hKu : K * u ≤ 1 / 1000 := by nlinarith
  have hu : u ≤ 1 / 2000 := by nlinarith
  have hule1 : u ≤ 1 := by linarith
  set Λ : ℝ := Lam L₀ D₀ k with hΛ_def
  have hΛu8 : Λ ≤ u ^ 8 := by
    rw [hΛ_def, Lam, ← hu_def]
    exact pow_le_pow_of_le_one hu0.le hule1 hD
  have hΛ0 : 0 < Λ := by rw [hΛ_def, Lam]; exact pow_pos hu0 _
  have hu8 : u ^ 8 ≤ u := by
    have := pow_le_pow_of_le_one hu0.le hule1 (show 1 ≤ 8 by norm_num)
    simpa using this
  have hΛu : Λ ≤ u := hΛu8.trans hu8
  have hΛ1 : Λ ≤ 1 := hΛu.trans hule1
  have hΛn : ∀ {m n : ℕ}, m ≤ n → Λ ^ n ≤ Λ ^ m := fun h => pow_le_pow_of_le_one hΛ0.le hΛ1 h
  refine ⟨hΛ0, by linarith, ?_, ?_, ?_, ?_⟩
  · -- `k(9k + 6)Λ^{10} ≤ k(9k + 6)u² < 1/4`
    have h2 : Λ ^ 10 ≤ u ^ 2 :=
      (hΛn (show 2 ≤ 10 by norm_num)).trans (pow_le_pow_left₀ hΛ0.le hΛu 2)
    have hA : 0 ≤ K * (9 * K + 6) := by positivity
    calc K * (9 * K + 6) * Λ ^ 10 ≤ K * (9 * K + 6) * u ^ 2 := mul_le_mul_of_nonneg_left h2 hA
      _ = 9 * (K * u) ^ 2 + 6 * (K * u) * u := by ring
      _ < 1 / 4 := by
          have hKu0 : 0 ≤ K * u := by positivity
          have e1 : (K * u) ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hKu0 hKu 2
          have e2 : (K * u) * u ≤ (1 / 1000) * (1 / 2000) :=
            mul_le_mul hKu hu hu0.le (by norm_num)
          nlinarith
  · -- `32k(4Λ³ + 40k²Λ⁸) ≤ 32k(4u³ + 40k²u³) < 1`
    have h3 : Λ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hΛ0.le hΛu 3
    have h8 : Λ ^ 8 ≤ u ^ 3 := (hΛn (show 3 ≤ 8 by norm_num)).trans h3
    have hB : 32 * K * (4 * Λ ^ 3 + 40 * K ^ 2 * Λ ^ 8) ≤ 32 * K * (4 * u ^ 3 + 40 * K ^ 2 * u ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 40 * K ^ 2 * Λ ^ 8 ≤ 40 * K ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_left h8 (by positivity)
      linarith
    have hKu0 : 0 ≤ K * u := by positivity
    have hC : 32 * K * (4 * u ^ 3 + 40 * K ^ 2 * u ^ 3) = 128 * (K * u) * u ^ 2 + 1280 * (K * u) ^ 3 := by
      ring
    have hu2 : u ^ 2 ≤ 1 / 2000 ^ 2 := by
      have := pow_le_pow_left₀ hu0.le hu 2
      simpa [div_pow] using this
    have hKu3 : (K * u) ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hKu0 hKu 3
    have hD1 : 128 * (K * u) * u ^ 2 ≤ 128 * (1 / 1000) * (1 / 2000 ^ 2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hKu (by norm_num)) hu2 (by positivity)
        (by norm_num)
    linarith [hB, hC, hD1, hKu3]
  · -- `Λ^5 ≤ u^{40} ≤ τ_k/(20k²)`
    set v : ℝ := ((bigN k : ℕ) : ℝ)⁻¹ with hv_def
    have hbig : ((bigN k : ℕ) : ℝ) = 1000 * K := by rw [hK]; unfold bigN; push_cast; ring
    have hv0 : 0 < v := by rw [hv_def, hbig]; positivity
    have hvK : v * (1000 * K) = 1 := by rw [hv_def, hbig]; field_simp
    have huv : u ≤ v := by
      have h1 : u * (1000 * K) ≤ 1 := by nlinarith
      nlinarith
    have h5 : Λ ^ 5 ≤ u ^ 40 := by
      calc Λ ^ 5 ≤ (u ^ 8) ^ 5 := pow_le_pow_left₀ hΛ0.le hΛu8 5
        _ = u ^ 40 := by rw [← pow_mul]
    have h12 : u ^ 12 ≤ v ^ 12 := pow_le_pow_left₀ hu0.le huv 12
    have h28 : u ^ 28 ≤ v ^ 2 :=
      (pow_le_pow_of_le_one hu0.le hule1 (show 2 ≤ 28 by norm_num)).trans
        (pow_le_pow_left₀ hu0.le huv 2)
    have hv2 : v ^ 2 * (20 * K ^ 2) ≤ 1 := by
      have : v ^ 2 * (20 * K ^ 2) = 20 / 1000 ^ 2 * (v * (1000 * K)) ^ 2 := by ring
      rw [this, hvK]
      norm_num
    have htau : tauK k = v ^ 12 := by rw [tauK, hv_def]
    rw [htau, le_div_iff₀ (by positivity)]
    calc Λ ^ 5 * (20 * K ^ 2) ≤ u ^ 40 * (20 * K ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = u ^ 12 * (u ^ 28 * (20 * K ^ 2)) := by ring
      _ ≤ v ^ 12 * (v ^ 2 * (20 * K ^ 2)) := by
          apply mul_le_mul h12 (mul_le_mul_of_nonneg_right h28 (by positivity)) (by positivity)
            (by positivity)
      _ ≤ v ^ 12 * 1 := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = v ^ 12 := mul_one _
  · -- `(9k + 15)Λ^{10} ≤ 9(k + 2)u < 2`
    have h10 : Λ ^ 10 ≤ u := (hΛn (show 1 ≤ 10 by norm_num)).trans (by simpa using hΛu)
    calc (9 * K + 15) * Λ ^ 10 ≤ (9 * K + 15) * u := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ < 2 := by nlinarith

lemma pd4_P0_gt_one {L₀ k : ℕ} (hL : 1 ≤ L₀) : 2 ≤ P0 L₀ k := by
  unfold P0
  have hL' : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma pd4_etaTol_pos {L₀ D₀ k : ℕ} {β : ℝ} (hβ : 0 < β) (hL : 1 ≤ L₀) :
    0 < etaTol L₀ D₀ k β := by
  have hP := pd4_P0_gt_one (k := k) hL
  unfold etaTol gamma0 Lam
  have : 0 < P0 L₀ k := by linarith
  positivity

/-- The separating distance `d = η/P₀^{a₀+7}` of Section B.4 exceeds `Λη` once `D₀ > a₀ + 7`
(used at line 1824, "Since `d > Λη`"). -/
theorem Lam_mul_eta_lt_d {L₀ D₀ k a₀ : ℕ} {β : ℝ} (hβ : 0 < β) (hL : 1 ≤ L₀)
    (hD : a₀ + 7 < D₀) :
    Lam L₀ D₀ k * etaTol L₀ D₀ k β < etaTol L₀ D₀ k β / P0 L₀ k ^ (a₀ + 7) := by
  have hP := pd4_P0_gt_one (k := k) hL
  have hP0 : 0 < P0 L₀ k := by linarith
  have hη := pd4_etaTol_pos (D₀ := D₀) (k := k) hβ hL
  have hw0 : 0 < (P0 L₀ k)⁻¹ := inv_pos.mpr hP0
  have hw1 : (P0 L₀ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlt : Lam L₀ D₀ k < ((P0 L₀ k)⁻¹) ^ (a₀ + 7) := by
    unfold Lam
    exact pow_lt_pow_right_of_lt_one₀ hw0 hw1 hD
  rw [div_eq_mul_inv, ← inv_pow, mul_comm (etaTol L₀ D₀ k β)]
  exact mul_lt_mul_of_pos_right hlt hη

/-- Two designated premiums stay apart (Section B.4, line 1776): with `δ = Λ^5 η` and
`d = η/P₀^{a₀+7}`, we have `4δ < 3Λd/8` once `D₀ > a₀ + 12`, i.e. `Λd/2 - 4δ > pg` for
`g = Λd/(8p)`. -/
theorem four_delta_lt {L₀ D₀ k a₀ : ℕ} {β : ℝ} (hβ : 0 < β) (hL : 1 ≤ L₀)
    (hD : a₀ + 12 < D₀) :
    4 * deltaTol L₀ D₀ k β < 3 * Lam L₀ D₀ k * (etaTol L₀ D₀ k β / P0 L₀ k ^ (a₀ + 7)) / 8 := by
  have hP := pd4_P0_gt_one (k := k) hL
  have hP0 : 0 < P0 L₀ k := by linarith
  have hη := pd4_etaTol_pos (D₀ := D₀) (k := k) hβ hL
  set w : ℝ := (P0 L₀ k)⁻¹ with hw_def
  have hw0 : 0 < w := inv_pos.mpr hP0
  have hw : w ≤ 1 / 2 := by
    rw [hw_def]
    rw [inv_le_comm₀ hP0 (by norm_num)]
    norm_num
    linarith
  have hw1 : w ≤ 1 := by linarith
  have hΛ : Lam L₀ D₀ k = w ^ D₀ := rfl
  have hΛ0 : 0 < Lam L₀ D₀ k := by rw [hΛ]; positivity
  have hdiv : etaTol L₀ D₀ k β / P0 L₀ k ^ (a₀ + 7) = etaTol L₀ D₀ k β * w ^ (a₀ + 7) := by
    rw [div_eq_mul_inv, hw_def, inv_pow]
  have hw5 : w ^ 5 ≤ 1 / 32 := by
    have := pow_le_pow_left₀ hw0.le hw 5
    norm_num at this ⊢
    linarith
  have hsplit : (Lam L₀ D₀ k) ^ 4 ≤ w ^ (a₀ + 7) * w ^ 5 := by
    rw [hΛ, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hw0.le hw1 (by omega)
  have hkey : 4 * Lam L₀ D₀ k ^ 4 < 3 * w ^ (a₀ + 7) / 8 := by
    have hwn : 0 < w ^ (a₀ + 7) := pow_pos hw0 _
    have : w ^ (a₀ + 7) * w ^ 5 ≤ w ^ (a₀ + 7) * (1 / 32) :=
      mul_le_mul_of_nonneg_left hw5 hwn.le
    nlinarith
  rw [hdiv]
  unfold deltaTol
  have hpos : 0 < Lam L₀ D₀ k * etaTol L₀ D₀ k β := mul_pos hΛ0 hη
  calc 4 * (Lam L₀ D₀ k ^ 5 * etaTol L₀ D₀ k β)
      = (Lam L₀ D₀ k * etaTol L₀ D₀ k β) * (4 * Lam L₀ D₀ k ^ 4) := by ring
    _ < (Lam L₀ D₀ k * etaTol L₀ D₀ k β) * (3 * w ^ (a₀ + 7) / 8) :=
        mul_lt_mul_of_pos_left hkey hpos
    _ = 3 * Lam L₀ D₀ k * (etaTol L₀ D₀ k β * w ^ (a₀ + 7)) / 8 := by ring

end UnitConversion


/-! ## Section B.1: recorded charts, public readings, and refinement in `RWTree` -/

section Chart

variable {Color : Type}

/-- A chart piece: the physical interval `[lo, hi)` and its owner (`none` while the piece is still
part of the remaining cake `C`, `some c` once it has been granted to color `c`). -/
structure Piece (Color : Type) where
  lo : ℝ
  hi : ℝ
  own : Option Color

/-- The physical set `[lo, hi)` of a piece. -/
def Piece.set (s : Piece Color) : Set ℝ := Ico s.lo s.hi

/-- A piece is physically valid if `0 ≤ lo < hi ≤ 1`. -/
def Piece.Valid (s : Piece Color) : Prop := 0 ≤ s.lo ∧ s.lo < s.hi ∧ s.hi ≤ 1

lemma Piece.measurableSet (s : Piece Color) : MeasurableSet s.set := measurableSet_Ico

lemma Piece.lo_mem {s : Piece Color} (hs : s.Valid) : s.lo ∈ s.set := ⟨le_rfl, hs.2.1⟩

lemma Piece.set_subset_cake {s : Piece Color} (hs : s.Valid) : s.set ⊆ Cake := fun _ hx =>
  ⟨hs.1.trans hx.1, hx.2.le.trans hs.2.2⟩

lemma Piece.isCakeInterval {s : Piece Color} (hs : s.Valid) : IsCakeInterval s.set :=
  ⟨Piece.set_subset_cake hs, s.lo, s.hi, Or.inr (Or.inl rfl)⟩

/-- A geometric chart: a list of valid, pairwise disjoint pieces, in chart order. -/
def GeoOK (L : List (Piece Color)) : Prop :=
  (∀ s ∈ L, s.Valid) ∧ L.Pairwise (fun s t => Disjoint s.set t.set)

/-- The physical set covered by a chart. -/
def chartSet (L : List (Piece Color)) : Set ℝ := ⋃ s ∈ L, s.set

@[simp] lemma chartSet_nil : chartSet ([] : List (Piece Color)) = ∅ := by simp [chartSet]

@[simp] lemma chartSet_cons (s : Piece Color) (L : List (Piece Color)) :
    chartSet (s :: L) = s.set ∪ chartSet L := by
  simp [chartSet]

lemma chartSet_append (L₁ L₂ : List (Piece Color)) :
    chartSet (L₁ ++ L₂) = chartSet L₁ ∪ chartSet L₂ := by
  induction L₁ with
  | nil => simp
  | cons s L ih => simp [ih, Set.union_assoc]

lemma measurableSet_chartSet (L : List (Piece Color)) : MeasurableSet (chartSet L) := by
  induction L with
  | nil => simp
  | cons s L ih => rw [chartSet_cons]; exact s.measurableSet.union ih

lemma GeoOK.tail {s : Piece Color} {L : List (Piece Color)} (h : GeoOK (s :: L)) : GeoOK L :=
  ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), (List.pairwise_cons.mp h.2).2⟩

lemma GeoOK.head {s : Piece Color} {L : List (Piece Color)} (h : GeoOK (s :: L)) : s.Valid :=
  h.1 s (List.mem_cons_self)

lemma GeoOK.disjoint_head {s : Piece Color} {L : List (Piece Color)} (h : GeoOK (s :: L)) :
    Disjoint s.set (chartSet L) := by
  rw [chartSet, Set.disjoint_iUnion₂_right]
  intro t ht
  exact (List.pairwise_cons.mp h.2).1 t ht

/-- Distinct pieces of a chart are disjoint. -/
lemma GeoOK.disjoint_of_ne {L : List (Piece Color)} (h : GeoOK L) {s t : Piece Color}
    (hs : s ∈ L) (ht : t ∈ L) (hst : s ≠ t) : Disjoint s.set t.set := by
  induction L with
  | nil => simp at hs
  | cons a L ih =>
      have hp := List.pairwise_cons.mp h.2
      rcases List.mem_cons.mp hs with rfl | hs'
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact absurd rfl hst
        · exact hp.1 t ht'
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact (hp.1 s hs').symm
        · exact ih h.tail hs' ht'

/-- A chart lies inside the cake. -/
lemma GeoOK.chartSet_subset_cake {L : List (Piece Color)} (h : GeoOK L) : chartSet L ⊆ Cake := by
  intro x hx
  simp only [chartSet, Set.mem_iUnion] at hx
  obtain ⟨s, hs, hx⟩ := hx
  exact Piece.set_subset_cake (h.1 s hs) hx

end Chart

/-! ### Measures of charts and step sums -/

section StepSums

variable {k : ℕ} {Color : Type}

/-- A recorded piece: a piece together with its readings in all `k` measures. -/
abbrev RPiece (k : ℕ) (Color : Type) := Piece Color × (Fin k → ℝ)

/-- The readings of a recorded piece are correct: `rd i = v_i([lo, hi))`. -/
def RecOK (V : Fin k → CakeValuation) (s : RPiece k Color) : Prop :=
  ∀ i, s.2 i = (V i).val s.1.set

/-- The geometry of a recorded chart. -/
def geo (L : List (RPiece k Color)) : List (Piece Color) := L.map Prod.fst

@[simp] lemma geo_nil : geo ([] : List (RPiece k Color)) = [] := rfl

@[simp] lemma geo_cons (s : RPiece k Color) (L : List (RPiece k Color)) :
    geo (s :: L) = s.1 :: geo L := rfl

@[simp] lemma geo_append (L₁ L₂ : List (RPiece k Color)) : geo (L₁ ++ L₂) = geo L₁ ++ geo L₂ := by
  simp [geo]

/-- A recorded chart is correct for the profile `V`: valid disjoint pieces with correct readings. -/
def ChartOK (V : Fin k → CakeValuation) (L : List (RPiece k Color)) : Prop :=
  GeoOK (geo L) ∧ ∀ s ∈ L, RecOK V s

/-- Additivity: the value of a chart is the sum of the values of its pieces. -/
lemma val_chartSet (V : Fin k → CakeValuation) (i : Fin k) :
    ∀ {L : List (Piece Color)}, GeoOK L →
      (V i).val (chartSet L) = (L.map fun s => (V i).val s.set).sum
  | [], _ => by simp
  | s :: L, h => by
      rw [chartSet_cons, (V i).val_union_disjoint h.disjoint_head (measurableSet_chartSet L),
        val_chartSet V i h.tail]
      simp

/-- The integral `∑_{s ∈ L} F(own s, lo s) · v_i(s)` of a step function over a chart. -/
noncomputable def stepSum (V : Fin k → CakeValuation) (i : Fin k)
    (F : Option Color → ℝ → ℝ) (L : List (Piece Color)) : ℝ :=
  (L.map fun s => F s.own s.lo * (V i).val s.set).sum

/-- The same sum computed from the recorded readings. -/
def rdSum (i : Fin k) (F : Option Color → ℝ → ℝ) (L : List (RPiece k Color)) : ℝ :=
  (L.map fun s => F s.1.own s.1.lo * s.2 i).sum

@[simp] lemma stepSum_nil (V : Fin k → CakeValuation) (i : Fin k) (F : Option Color → ℝ → ℝ) :
    stepSum V i F [] = 0 := rfl

@[simp] lemma stepSum_cons (V : Fin k → CakeValuation) (i : Fin k) (F : Option Color → ℝ → ℝ)
    (s : Piece Color) (L : List (Piece Color)) :
    stepSum V i F (s :: L) = F s.own s.lo * (V i).val s.set + stepSum V i F L := by
  simp [stepSum]

lemma stepSum_append (V : Fin k → CakeValuation) (i : Fin k) (F : Option Color → ℝ → ℝ)
    (L₁ L₂ : List (Piece Color)) :
    stepSum V i F (L₁ ++ L₂) = stepSum V i F L₁ + stepSum V i F L₂ := by
  simp [stepSum]

lemma rdSum_eq_stepSum {V : Fin k → CakeValuation} (i : Fin k) (F : Option Color → ℝ → ℝ) :
    ∀ {L : List (RPiece k Color)}, (∀ s ∈ L, RecOK V s) → rdSum i F L = stepSum V i F (geo L)
  | [], _ => rfl
  | s :: L, h => by
      have h1 := h s List.mem_cons_self
      have h2 := rdSum_eq_stepSum i F (L := L) (fun t ht => h t (List.mem_cons_of_mem s ht))
      simp only [rdSum, List.map_cons, List.sum_cons] at h2 ⊢
      rw [h2, h1 i]
      simp [stepSum]

lemma stepSum_add (V : Fin k → CakeValuation) (i : Fin k) (F G : Option Color → ℝ → ℝ)
    (L : List (Piece Color)) :
    stepSum V i (fun o y => F o y + G o y) L = stepSum V i F L + stepSum V i G L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [stepSum_cons, ih]; ring

lemma stepSum_smul (V : Fin k → CakeValuation) (i : Fin k) (c : ℝ) (F : Option Color → ℝ → ℝ)
    (L : List (Piece Color)) :
    stepSum V i (fun o y => c * F o y) L = c * stepSum V i F L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [stepSum_cons, ih]; ring

lemma stepSum_sub (V : Fin k → CakeValuation) (i : Fin k) (F G : Option Color → ℝ → ℝ)
    (L : List (Piece Color)) :
    stepSum V i (fun o y => F o y - G o y) L = stepSum V i F L - stepSum V i G L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [stepSum_cons, ih]; ring

lemma stepSum_finset_sum {ι : Type*} (V : Fin k → CakeValuation) (i : Fin k) (T : Finset ι)
    (F : ι → Option Color → ℝ → ℝ) (L : List (Piece Color)) :
    stepSum V i (fun o y => ∑ b ∈ T, F b o y) L = ∑ b ∈ T, stepSum V i (F b) L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [stepSum_cons, ih, Finset.sum_mul, Finset.sum_add_distrib]

lemma stepSum_congr (V : Fin k → CakeValuation) (i : Fin k) {F G : Option Color → ℝ → ℝ}
    {L : List (Piece Color)} (h : ∀ s ∈ L, F s.own s.lo = G s.own s.lo) :
    stepSum V i F L = stepSum V i G L := by
  induction L with
  | nil => simp
  | cons s L ih =>
      simp only [stepSum_cons]
      rw [h s List.mem_cons_self, ih (fun t ht => h t (List.mem_cons_of_mem s ht))]

lemma abs_stepSum_le (V : Fin k → CakeValuation) (i : Fin k) {F : Option Color → ℝ → ℝ}
    {L : List (Piece Color)} {c : ℝ} (h : ∀ s ∈ L, |F s.own s.lo| ≤ c) :
    |stepSum V i F L| ≤ c * (L.map fun s => (V i).val s.set).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
      simp only [stepSum_cons, List.map_cons, List.sum_cons]
      have h1 := h s List.mem_cons_self
      have h2 := ih (fun t ht => h t (List.mem_cons_of_mem s ht))
      have hv := (V i).val_nonneg s.set
      calc |F s.own s.lo * (V i).val s.set + stepSum V i F L|
          ≤ |F s.own s.lo * (V i).val s.set| + |stepSum V i F L| := abs_add_le _ _
        _ ≤ c * (V i).val s.set + c * (L.map fun s => (V i).val s.set).sum := by
            rw [abs_mul, abs_of_nonneg hv]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 hv) h2
        _ = _ := by ring

end StepSums

/-! ### Public readings in all rows -/

section Reading

variable {k : ℕ}

/-- Read the chart interval `[a, b]` in the measures of the listed buyers, one evaluation query
per buyer. -/
def readList (a b : ℝ) : List (Fin k) → RWTree k (Fin k → ℝ)
  | [] => .pure (fun _ => 0)
  | i :: is => .eval i a b (fun r =>
      RWTree.bind (readList a b is) (fun f => .pure (Function.update f i r)))

/-- `readList a b is` uses `|is|` queries and returns `v_i([a, b])` for every listed buyer. -/
lemma spec_readList (V : Fin k → CakeValuation) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : ∀ is : List (Fin k),
      RWTree.Spec V (fun f => ∀ i ∈ is, f i = (V i).val (Icc a b)) is.length (readList a b is)
  | [] => .pure (by simp)
  | i :: is => by
      refine RWTree.Spec.eval ha hab hb ?_
      have h := RWTree.Spec.bind (q₂ := 0) (spec_readList V ha hab hb is)
        (t₂ := fun f => (RWTree.pure (Function.update f i ((V i).val (Icc a b))) :
          RWTree k (Fin k → ℝ)))
        (postB := fun f => ∀ j ∈ i :: is, f j = (V j).val (Icc a b))
        (fun f hf => RWTree.Spec.pure (by
          intro j hj
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]
            exact hf j ((List.mem_cons.mp hj).resolve_left hji)))
      simpa [readList] using h

/-- Reading `[a, b]` in all `k` rows costs `k` queries. -/
lemma spec_readAll (V : Fin k → CakeValuation) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    RWTree.Spec V (fun f => ∀ i, f i = (V i).val (Icc a b)) k
      (readList a b (List.finRange k)) := by
  have h := spec_readList V ha hab hb (List.finRange k)
  rw [List.length_finRange] at h
  exact h.mono_post (fun f hf i => hf i (List.mem_finRange i))

end Reading

/-! ### Refining the remaining cake at new public ends -/

section Refine

variable {k : ℕ} {Color : Type}

/-- A remaining piece is split at `x` when `x` lies strictly inside it. -/
def SplitCond (x : ℝ) (s : Piece Color) : Prop := s.own = none ∧ s.lo < x ∧ x < s.hi

open Classical in
/-- Geometric split of one piece at `x`. -/
noncomputable def splitGeo (x : ℝ) (s : Piece Color) : List (Piece Color) :=
  if SplitCond x s then [⟨s.lo, x, none⟩, ⟨x, s.hi, none⟩] else [s]

/-- Geometric refinement of a chart at one new end `x`. -/
noncomputable def cutGeo (L : List (Piece Color)) (x : ℝ) : List (Piece Color) :=
  L.flatMap (splitGeo x)

/-- Geometric refinement of a chart at a list of new ends, in order. -/
noncomputable def refineGeo (L : List (Piece Color)) (cuts : List ℝ) : List (Piece Color) :=
  cuts.foldl cutGeo L

lemma splitGeo_subset {x : ℝ} {s t : Piece Color} (ht : t ∈ splitGeo x s) : t.set ⊆ s.set := by
  unfold splitGeo at ht
  split_ifs at ht with h
  · rcases List.mem_pair.mp ht with rfl | rfl
    · exact Ico_subset_Ico le_rfl h.2.2.le
    · exact Ico_subset_Ico h.2.1.le le_rfl
  · rw [List.mem_singleton.mp ht]

lemma splitGeo_lo_mem {x : ℝ} {s t : Piece Color} (hs : s.Valid) (ht : t ∈ splitGeo x s) :
    t.lo ∈ s.set := by
  unfold splitGeo at ht
  split_ifs at ht with h
  · rcases List.mem_pair.mp ht with rfl | rfl
    · exact Piece.lo_mem hs
    · exact ⟨h.2.1.le, h.2.2⟩
  · rw [List.mem_singleton.mp ht]; exact Piece.lo_mem hs

lemma splitGeo_valid {x : ℝ} {s t : Piece Color} (hs : s.Valid) (ht : t ∈ splitGeo x s) :
    t.Valid := by
  unfold splitGeo at ht
  split_ifs at ht with h
  · rcases List.mem_pair.mp ht with rfl | rfl
    · exact ⟨hs.1, h.2.1, h.2.2.le.trans hs.2.2⟩
    · exact ⟨hs.1.trans h.2.1.le, h.2.2, hs.2.2⟩
  · rw [List.mem_singleton.mp ht]; exact hs

lemma splitGeo_own {x : ℝ} {s t : Piece Color} (ht : t ∈ splitGeo x s) : t.own = s.own := by
  unfold splitGeo at ht
  split_ifs at ht with h
  · rcases List.mem_pair.mp ht with rfl | rfl <;> exact h.1.symm
  · rw [List.mem_singleton.mp ht]

lemma splitGeo_pairwise (x : ℝ) (s : Piece Color) :
    (splitGeo x s).Pairwise (fun a b => Disjoint a.set b.set) := by
  unfold splitGeo
  split_ifs
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact Ico_disjoint_Ico_same
  · simp

lemma chartSet_splitGeo {x : ℝ} (s : Piece Color) : chartSet (splitGeo x s) = s.set := by
  unfold splitGeo
  split_ifs with h
  · simp only [chartSet_cons, chartSet_nil, union_empty, Piece.set]
    exact Ico_union_Ico_eq_Ico h.2.1.le h.2.2.le
  · simp

lemma geoOK_cutGeo {L : List (Piece Color)} (hL : GeoOK L) (x : ℝ) : GeoOK (cutGeo L x) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
    exact splitGeo_valid (hL.1 s hs) hts
  · rw [cutGeo, List.pairwise_flatMap]
    refine ⟨fun s _ => splitGeo_pairwise x s, ?_⟩
    refine hL.2.imp fun {a b} hab => ?_
    intro u hu w hw
    exact (hab.mono_left (splitGeo_subset hu)).mono_right (splitGeo_subset hw)

lemma chartSet_cutGeo (L : List (Piece Color)) (x : ℝ) : chartSet (cutGeo L x) = chartSet L := by
  induction L with
  | nil => simp [cutGeo]
  | cons s L ih =>
      simp only [cutGeo, List.flatMap_cons, chartSet_append, chartSet_splitGeo, chartSet_cons] at ih ⊢
      rw [ih]

open Classical in
/-- The number of pieces that a new end `x` splits. -/
noncomputable def splitCount (x : ℝ) : List (Piece Color) → ℕ
  | [] => 0
  | s :: L => (if SplitCond x s then 1 else 0) + splitCount x L

lemma splitCount_eq_zero {x : ℝ} :
    ∀ {L : List (Piece Color)}, (∀ t ∈ L, x ∉ t.set) → splitCount x L = 0
  | [], _ => rfl
  | s :: L, h => by
      have hs : ¬ SplitCond x s := fun hc => h s List.mem_cons_self ⟨hc.2.1.le, hc.2.2⟩
      simp only [splitCount, hs, ite_false, zero_add]
      exact splitCount_eq_zero (fun t ht => h t (List.mem_cons_of_mem s ht))

/-- Since pieces are disjoint, a new end splits at most one piece. -/
lemma splitCount_le_one {x : ℝ} : ∀ {L : List (Piece Color)}, GeoOK L → splitCount x L ≤ 1
  | [], _ => by simp [splitCount]
  | s :: L, h => by
      by_cases hs : SplitCond x s
      · have hx : x ∈ s.set := ⟨hs.2.1.le, hs.2.2⟩
        have h0 : splitCount x L = 0 := splitCount_eq_zero fun t ht hxt =>
          Set.disjoint_left.mp ((List.pairwise_cons.mp h.2).1 t ht) hx hxt
        simp [splitCount, hs, h0]
      · simpa [splitCount, hs] using splitCount_le_one (x := x) h.tail

lemma length_cutGeo (L : List (Piece Color)) (x : ℝ) :
    (cutGeo L x).length = L.length + splitCount x L := by
  induction L with
  | nil => simp [cutGeo, splitCount]
  | cons s L ih =>
      simp only [cutGeo, List.flatMap_cons, List.length_append, List.length_cons, splitCount] at ih ⊢
      rw [ih]
      unfold splitGeo
      split_ifs <;> simp <;> ring

lemma length_cutGeo_le {L : List (Piece Color)} (hL : GeoOK L) (x : ℝ) :
    (cutGeo L x).length ≤ L.length + 1 := by
  rw [length_cutGeo]; exact Nat.add_le_add_left (splitCount_le_one hL) _

/-- The part of a chart owned by `o` (`o = none`: the remaining cake). -/
def ownSet (o : Option Color) (L : List (Piece Color)) : Set ℝ :=
  ⋃ s ∈ L, ⋃ (_ : s.own = o), s.set

@[simp] lemma ownSet_nil (o : Option Color) : ownSet o ([] : List (Piece Color)) = ∅ := by
  simp [ownSet]

lemma ownSet_cons (o : Option Color) (s : Piece Color) (L : List (Piece Color)) :
    ownSet o (s :: L) = (⋃ (_ : s.own = o), s.set) ∪ ownSet o L := by
  simp [ownSet]

lemma ownSet_append (o : Option Color) (L₁ L₂ : List (Piece Color)) :
    ownSet o (L₁ ++ L₂) = ownSet o L₁ ∪ ownSet o L₂ := by
  induction L₁ with
  | nil => simp
  | cons s L ih => simp only [List.cons_append, ownSet_cons, ih, Set.union_assoc]

lemma ownSet_splitGeo (o : Option Color) (x : ℝ) (s : Piece Color) :
    ownSet o (splitGeo x s) = ⋃ (_ : s.own = o), s.set := by
  unfold splitGeo
  split_ifs with h
  · simp only [ownSet_cons, ownSet_nil, union_empty, h.1]
    by_cases ho : (none : Option Color) = o
    · simp only [ho, iUnion_true, Piece.set]
      exact Ico_union_Ico_eq_Ico h.2.1.le h.2.2.le
    · simp [ho]
  · simp [ownSet_cons]

lemma ownSet_cutGeo (o : Option Color) (L : List (Piece Color)) (x : ℝ) :
    ownSet o (cutGeo L x) = ownSet o L := by
  induction L with
  | nil => simp [cutGeo]
  | cons s L ih =>
      simp only [cutGeo, List.flatMap_cons, ownSet_append, ownSet_cons] at ih ⊢
      rw [ih, ownSet_splitGeo]

/-- A function is constant on each piece of a chart. -/
def StepOn (L : List (Piece Color)) (f : ℝ → ℝ) : Prop :=
  ∀ s ∈ L, ∀ y ∈ s.set, f y = f s.lo

lemma stepOn_cutGeo {L : List (Piece Color)} (hL : GeoOK L) {f : ℝ → ℝ} (hf : StepOn L f)
    (x : ℝ) : StepOn (cutGeo L x) f := by
  intro t ht y hy
  obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
  rw [hf s hs y (splitGeo_subset hts hy), hf s hs t.lo (splitGeo_lo_mem (hL.1 s hs) hts)]

/-- A set is aligned with a chart if every piece lies inside it or is disjoint from it. -/
def Aligned (L : List (Piece Color)) (A : Set ℝ) : Prop :=
  ∀ s ∈ L, s.set ⊆ A ∨ Disjoint s.set A

lemma aligned_cutGeo {L : List (Piece Color)} {A : Set ℝ} (h : Aligned L A) (x : ℝ) :
    Aligned (cutGeo L x) A := by
  intro t ht
  obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
  rcases h s hs with h1 | h1
  · exact Or.inl ((splitGeo_subset hts).trans h1)
  · exact Or.inr (h1.mono_left (splitGeo_subset hts))

/-- Splitting preserves the integral of a step function. -/
lemma stepSum_cutGeo (V : Fin k → CakeValuation) (i : Fin k) {L : List (Piece Color)}
    (hL : GeoOK L) {F : Option Color → ℝ → ℝ} (hF : StepOn L (F none)) (x : ℝ) :
    stepSum V i F (cutGeo L x) = stepSum V i F L := by
  induction L with
  | nil => simp [cutGeo]
  | cons s L ih =>
      have ih' := ih hL.tail (fun t ht => hF t (List.mem_cons_of_mem s ht))
      simp only [cutGeo, List.flatMap_cons, stepSum_append, stepSum_cons] at ih' ⊢
      rw [ih']
      congr 1
      unfold splitGeo
      split_ifs with h
      · have hx : x ∈ s.set := ⟨h.2.1.le, h.2.2⟩
        have hFx : F none x = F none s.lo := hF s List.mem_cons_self x hx
        have hadd : (V i).val (Ico s.lo s.hi) = (V i).val (Ico s.lo x) + (V i).val (Ico x s.hi) := by
          rw [← Ico_union_Ico_eq_Ico h.2.1.le h.2.2.le]
          exact (V i).val_union_disjoint Ico_disjoint_Ico_same measurableSet_Ico
        simp only [stepSum_cons, stepSum_nil, Piece.set, h.1, hFx]
        rw [hadd]; ring
      · simp

end Refine

/-! ### Refinement at a list of ends -/

section RefineList

variable {k : ℕ} {Color : Type}

@[simp] lemma refineGeo_nil (L : List (Piece Color)) : refineGeo L [] = L := rfl

@[simp] lemma refineGeo_cons (L : List (Piece Color)) (x : ℝ) (xs : List ℝ) :
    refineGeo L (x :: xs) = refineGeo (cutGeo L x) xs := rfl

lemma geoOK_refineGeo : ∀ {L : List (Piece Color)} (cuts : List ℝ), GeoOK L →
    GeoOK (refineGeo L cuts)
  | _, [], h => h
  | _, _ :: xs, h => geoOK_refineGeo xs (geoOK_cutGeo h _)

lemma chartSet_refineGeo : ∀ (L : List (Piece Color)) (cuts : List ℝ),
    chartSet (refineGeo L cuts) = chartSet L
  | _, [] => rfl
  | L, x :: xs => by rw [refineGeo_cons, chartSet_refineGeo, chartSet_cutGeo]

lemma ownSet_refineGeo (o : Option Color) : ∀ (L : List (Piece Color)) (cuts : List ℝ),
    ownSet o (refineGeo L cuts) = ownSet o L
  | _, [] => rfl
  | L, x :: xs => by rw [refineGeo_cons, ownSet_refineGeo, ownSet_cutGeo]

lemma length_refineGeo_le : ∀ {L : List (Piece Color)} (cuts : List ℝ), GeoOK L →
    (refineGeo L cuts).length ≤ L.length + cuts.length
  | _, [], _ => by simp
  | L, x :: xs, h => by
      have h1 := length_refineGeo_le xs (geoOK_cutGeo h x)
      have h2 := length_cutGeo_le h x
      simp only [refineGeo_cons, List.length_cons]
      omega

lemma stepOn_refineGeo {f : ℝ → ℝ} : ∀ {L : List (Piece Color)} (cuts : List ℝ), GeoOK L →
    StepOn L f → StepOn (refineGeo L cuts) f
  | _, [], _, hf => hf
  | _, x :: xs, h, hf => stepOn_refineGeo xs (geoOK_cutGeo h x) (stepOn_cutGeo h hf x)

lemma aligned_refineGeo {A : Set ℝ} : ∀ {L : List (Piece Color)} (cuts : List ℝ),
    Aligned L A → Aligned (refineGeo L cuts) A
  | _, [], h => h
  | _, x :: xs, h => aligned_refineGeo xs (aligned_cutGeo h x)

lemma stepSum_refineGeo (V : Fin k → CakeValuation) (i : Fin k) {F : Option Color → ℝ → ℝ} :
    ∀ {L : List (Piece Color)} (cuts : List ℝ), GeoOK L → StepOn L (F none) →
      stepSum V i F (refineGeo L cuts) = stepSum V i F L
  | _, [], _, _ => rfl
  | L, x :: xs, h, hF => by
      rw [refineGeo_cons, stepSum_refineGeo V i xs (geoOK_cutGeo h x) (stepOn_cutGeo h hF x),
        stepSum_cutGeo V i h hF x]

/-- Every piece of a refinement lies inside a piece of the original chart. -/
lemma refineGeo_sub : ∀ {L : List (Piece Color)} (cuts : List ℝ), GeoOK L →
    ∀ t ∈ refineGeo L cuts, ∃ s ∈ L, t.set ⊆ s.set ∧ t.lo ∈ s.set ∧ t.own = s.own
  | L, [], h => fun t ht => ⟨t, ht, le_rfl, Piece.lo_mem (h.1 t ht), rfl⟩
  | L, x :: xs, h => by
      intro t ht
      obtain ⟨u, hu, htu, hlo, hown⟩ := refineGeo_sub xs (geoOK_cutGeo h x) t ht
      obtain ⟨s, hs, hus⟩ := List.mem_flatMap.mp hu
      exact ⟨s, hs, htu.trans (splitGeo_subset hus), splitGeo_subset hus hlo,
        hown.trans (splitGeo_own hus)⟩

/-! ### Refinement in `RWTree`, reading every new end in all `k` rows -/

open Classical in
/-- Split a recorded piece at `x`, reading the new end in all `k` rows (`k` queries). -/
noncomputable def splitRec (x : ℝ) (s : RPiece k Color) : RWTree k (List (RPiece k Color)) :=
  if SplitCond x s.1 then
    RWTree.bind (readList s.1.lo x (List.finRange k)) fun r =>
      .pure [(⟨s.1.lo, x, none⟩, r), (⟨x, s.1.hi, none⟩, fun i => s.2 i - r i)]
  else .pure [s]

/-- Split a recorded chart at `x`. -/
noncomputable def cutRec (x : ℝ) : List (RPiece k Color) → RWTree k (List (RPiece k Color))
  | [] => .pure []
  | s :: L => RWTree.bind (splitRec x s) fun A => RWTree.bind (cutRec x L) fun B => .pure (A ++ B)

/-- Refine a recorded chart at a list of new ends, reading each new end in all rows. -/
noncomputable def refineRec : List (RPiece k Color) → List ℝ → RWTree k (List (RPiece k Color))
  | L, [] => .pure L
  | L, x :: xs => RWTree.bind (cutRec x L) fun L' => refineRec L' xs

open Classical in
lemma spec_splitRec (V : Fin k → CakeValuation) (x : ℝ) (s : RPiece k Color)
    (hs : s.1.Valid) (hrec : RecOK V s) :
    RWTree.Spec V (fun A => geo A = splitGeo x s.1 ∧ ∀ t ∈ A, RecOK V t)
      (if SplitCond x s.1 then k else 0) (splitRec x s) := by
  unfold splitRec
  by_cases h : SplitCond x s.1
  · simp only [h, ite_true]
    have hr := spec_readAll V hs.1 h.2.1.le (h.2.2.le.trans hs.2.2)
    have := RWTree.Spec.bind (q₂ := 0) hr
      (postB := fun A => geo A = splitGeo x s.1 ∧ ∀ t ∈ A, RecOK V t)
      (t₂ := fun r => (RWTree.pure [(⟨s.1.lo, x, none⟩, r), (⟨x, s.1.hi, none⟩, fun i => s.2 i - r i)] :
        RWTree k (List (RPiece k Color))))
      (fun r hr => RWTree.Spec.pure ⟨by simp [geo, splitGeo, h], by
        have hIcc : ∀ i, (V i).val (Icc s.1.lo x) = (V i).val (Ico s.1.lo x) := by
          intro i
          rw [← Ico_union_right h.2.1.le, (V i).val_union_disjoint
            (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton x),
            (V i).val_singleton, add_zero]
        have hadd : ∀ i, (V i).val (Ico s.1.lo s.1.hi) =
            (V i).val (Ico s.1.lo x) + (V i).val (Ico x s.1.hi) := by
          intro i
          rw [← Ico_union_Ico_eq_Ico h.2.1.le h.2.2.le]
          exact (V i).val_union_disjoint Ico_disjoint_Ico_same measurableSet_Ico
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · intro i; simp only [Piece.set]; rw [hr i, hIcc i]
        · intro i
          simp only [Piece.set]
          rw [hr i, hIcc i, hrec i, Piece.set, hadd i]; ring⟩)
    simpa using this
  · simp only [h, ite_false]
    exact RWTree.Spec.pure ⟨by simp [geo, splitGeo, h], by
      intro t ht; rw [List.mem_singleton.mp ht]; exact hrec⟩

lemma spec_cutRec (V : Fin k → CakeValuation) (x : ℝ) :
    ∀ (L : List (RPiece k Color)), GeoOK (geo L) → (∀ s ∈ L, RecOK V s) →
      RWTree.Spec V (fun A => geo A = cutGeo (geo L) x ∧ ∀ t ∈ A, RecOK V t)
        (k * splitCount x (geo L)) (cutRec x L)
  | [], _, _ => RWTree.Spec.pure ⟨by simp [cutGeo], by simp⟩
  | s :: L, hg, hr => by
      have h1 := spec_splitRec V x s hg.head (hr s List.mem_cons_self)
      have h2 := spec_cutRec V x L hg.tail (fun t ht => hr t (List.mem_cons_of_mem s ht))
      have h3 := RWTree.Spec.bind h1 (q₂ := k * splitCount x (geo L) + 0)
        (postB := fun A => geo A = cutGeo (geo (s :: L)) x ∧ ∀ t ∈ A, RecOK V t)
        (t₂ := fun A => RWTree.bind (cutRec x L) fun B => (RWTree.pure (A ++ B) :
          RWTree k (List (RPiece k Color))))
        (fun A hA => RWTree.Spec.bind h2 (fun B hB => RWTree.Spec.pure
          ⟨by simp [hA.1, hB.1, cutGeo], by
            intro t ht
            rcases List.mem_append.mp ht with ht | ht
            · exact hA.2 t ht
            · exact hB.2 t ht⟩))
      refine h3.mono_budget (le_of_eq ?_)
      simp only [geo_cons, splitCount]
      split_ifs <;> ring

/-- Refining at `cuts` costs at most `k` queries per new end. -/
lemma spec_refineRec (V : Fin k → CakeValuation) :
    ∀ (cuts : List ℝ) (L : List (RPiece k Color)), GeoOK (geo L) → (∀ s ∈ L, RecOK V s) →
      RWTree.Spec V (fun A => geo A = refineGeo (geo L) cuts ∧ ∀ t ∈ A, RecOK V t)
        (k * cuts.length) (refineRec L cuts)
  | [], L, _, hr => RWTree.Spec.pure ⟨rfl, hr⟩
  | x :: xs, L, hg, hr => by
      have h1 := spec_cutRec V x L hg hr
      have h3 := RWTree.Spec.bind h1 (q₂ := k * xs.length)
        (postB := fun A => geo A = refineGeo (geo L) (x :: xs) ∧ ∀ t ∈ A, RecOK V t)
        (t₂ := fun L' => refineRec L' xs)
        (fun L' hL' => by
          have hg' : GeoOK (geo L') := hL'.1 ▸ geoOK_cutGeo hg x
          have := spec_refineRec V xs L' hg' hL'.2
          rw [hL'.1] at this
          exact this)
      refine h3.mono_budget ?_
      have := splitCount_le_one (x := x) hg
      simp only [List.length_cons]
      nlinarith

end RefineList

/-! ### Sequential color targets (Section B.1, lines 1406–1415) -/

section SeqTargets

variable {Color : Type}

/-- The fraction `f_j / F_J` of the remaining cake intended for color `j` while the colors of `J`
wait, with equal fractions `1 / |J|` at a zero denominator. -/
noncomputable def seqTarget (J : List Color) (a : Color → ℝ) (j : Color) : ℝ :=
  if (J.map a).sum = 0 then 1 / (J.length : ℝ) else a j / (J.map a).sum

lemma sum_map_nonneg_of {J : List Color} {a : Color → ℝ} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ (J.map a).sum :=
  List.sum_nonneg (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact ha j)

lemma le_sum_map_of_mem {J : List Color} {a : Color → ℝ} (ha : ∀ j, 0 ≤ a j) {j : Color}
    (hj : j ∈ J) : a j ≤ (J.map a).sum := by
  induction J with
  | nil => simp at hj
  | cons c J ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · linarith [sum_map_nonneg_of (J := J) ha]
      · linarith [ih hj, ha c]

lemma seqTarget_nonneg {J : List Color} {a : Color → ℝ} (ha : ∀ j, 0 ≤ a j) (j : Color) :
    0 ≤ seqTarget J a j := by
  unfold seqTarget
  split_ifs
  · positivity
  · exact div_nonneg (ha j) (sum_map_nonneg_of ha)

lemma seqTarget_le_one {J : List Color} {a : Color → ℝ} (ha : ∀ j, 0 ≤ a j) {j : Color}
    (hj : j ∈ J) : seqTarget J a j ≤ 1 := by
  unfold seqTarget
  split_ifs with h
  · have : (1 : ℝ) ≤ J.length := by
      have := List.length_pos_of_mem hj
      exact_mod_cast this
    rw [div_le_one (by linarith)]; exact this
  · have hpos : 0 < (J.map a).sum := lt_of_le_of_ne (sum_map_nonneg_of ha) (Ne.symm h)
    rw [div_le_one hpos]; exact le_sum_map_of_mem ha hj

/-- The last waiting color takes the whole remainder: `f_c / F_{{c}} = 1`. -/
lemma seqTarget_singleton (c : Color) (a : Color → ℝ) : seqTarget [c] a c = 1 := by
  unfold seqTarget
  split_ifs with h
  · simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
    exact div_self h

/-- The identity `(1 - p) φ_j = f_j / F_J` of Section B.1 (lines 1412–1414), with
`p = f_c / F_J` and `φ_j = f_j / F_{J \ {c}}`, including both zero-denominator conventions. -/
lemma one_sub_seqTarget_mul {c : Color} {rest : List Color} {a : Color → ℝ} (ha : ∀ j, 0 ≤ a j)
    {j : Color} (hj : j ∈ rest) :
    (1 - seqTarget (c :: rest) a c) * seqTarget rest a j = seqTarget (c :: rest) a j := by
  have hFr := sum_map_nonneg_of (J := rest) ha
  have hlen : (1 : ℝ) ≤ rest.length := by exact_mod_cast List.length_pos_of_mem hj
  unfold seqTarget
  simp only [List.map_cons, List.sum_cons, List.length_cons]
  by_cases hJ : a c + (rest.map a).sum = 0
  · have hr : (rest.map a).sum = 0 := by linarith [ha c]
    rw [ite_eq_left hJ, ite_eq_left hJ, ite_eq_left hr]
    have hl : (0 : ℝ) < rest.length := by linarith
    push_cast
    field_simp
    ring
  · by_cases hr : (rest.map a).sum = 0
    · have haj : a j = 0 := le_antisymm (hr ▸ le_sum_map_of_mem ha hj) (ha j)
      have hc : a c ≠ 0 := by rw [hr, add_zero] at hJ; exact hJ
      rw [ite_eq_right hJ, ite_eq_right hJ, ite_eq_left hr, haj, hr, add_zero, div_self hc]
      ring
    · rw [ite_eq_right hJ, ite_eq_right hJ, ite_eq_right hr]
      field_simp
      ring

end SeqTargets

/-! ### Granting picked pieces, and the grant tests -/

section Grants

variable {k : ℕ} {Color : Type}

/-- The owner of a point after granting the picked remaining cake to `c`. -/
def newOwn (c : Color) (pick : ℝ → Bool) (o : Option Color) (y : ℝ) : Option Color :=
  if (o.isNone && pick y) = true then some c else o

/-- Grant a piece to `c` if it is remaining and picked. -/
def grantPiece (c : Color) (pick : ℝ → Bool) (s : Piece Color) : Piece Color :=
  ⟨s.lo, s.hi, newOwn c pick s.own s.lo⟩

/-- Grant the picked remaining pieces of a recorded chart to `c`. -/
def grantRec (c : Color) (pick : ℝ → Bool) (L : List (RPiece k Color)) : List (RPiece k Color) :=
  L.map fun s => (grantPiece c pick s.1, s.2)

@[simp] lemma grantPiece_set (c : Color) (pick : ℝ → Bool) (s : Piece Color) :
    (grantPiece c pick s).set = s.set := rfl

@[simp] lemma grantPiece_lo (c : Color) (pick : ℝ → Bool) (s : Piece Color) :
    (grantPiece c pick s).lo = s.lo := rfl

lemma geo_grantRec (c : Color) (pick : ℝ → Bool) (L : List (RPiece k Color)) :
    geo (grantRec c pick L) = (geo L).map (grantPiece c pick) := by
  simp [geo, grantRec]

lemma geoOK_map_grant (c : Color) (pick : ℝ → Bool) {L : List (Piece Color)} (h : GeoOK L) :
    GeoOK (L.map (grantPiece c pick)) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact h.1 s hs
  · rw [List.pairwise_map]
    exact h.2.imp fun hab => hab

lemma chartSet_map_grant (c : Color) (pick : ℝ → Bool) (L : List (Piece Color)) :
    chartSet (L.map (grantPiece c pick)) = chartSet L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [List.map_cons, chartSet_cons, grantPiece_set, ih]

lemma recOK_grantRec {V : Fin k → CakeValuation} (c : Color) (pick : ℝ → Bool)
    {L : List (RPiece k Color)} (h : ∀ s ∈ L, RecOK V s) :
    ∀ s ∈ grantRec c pick L, RecOK V s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact h t ht

lemma chartOK_grantRec {V : Fin k → CakeValuation} (c : Color) (pick : ℝ → Bool)
    {L : List (RPiece k Color)} (h : ChartOK V L) : ChartOK V (grantRec c pick L) :=
  ⟨by rw [geo_grantRec]; exact geoOK_map_grant c pick h.1, recOK_grantRec c pick h.2⟩

lemma stepOn_map_grant (c : Color) (pick : ℝ → Bool) {L : List (Piece Color)} {f : ℝ → ℝ}
    (h : StepOn L f) : StepOn (L.map (grantPiece c pick)) f := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h s hs

lemma aligned_map_grant (c : Color) (pick : ℝ → Bool) {L : List (Piece Color)} {A : Set ℝ}
    (h : Aligned L A) : Aligned (L.map (grantPiece c pick)) A := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h s hs

/-- Granting re-evaluates a step integrand at the new owners. -/
lemma stepSum_map_grant (V : Fin k → CakeValuation) (i : Fin k) (c : Color) (pick : ℝ → Bool)
    (F : Option Color → ℝ → ℝ) (L : List (Piece Color)) :
    stepSum V i F (L.map (grantPiece c pick)) =
      stepSum V i (fun o y => F (newOwn c pick o y) y) L := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [List.map_cons, stepSum_cons, ih]; rfl

/-- The test integrand `g (1_Y - p)` on the remaining cake, extended by zero to the chart
(Section B.1, lines 1431 and 1438–1440). -/
def testFun (g p : ℝ → ℝ) (pick : ℝ → Bool) (o : Option Color) (y : ℝ) : ℝ :=
  if o.isNone then g y * ((if pick y then 1 else 0) - p y) else 0

lemma abs_testFun_le {g p : ℝ → ℝ} (hg : ∀ y, |g y| ≤ 1) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (pick : ℝ → Bool) (o : Option Color) (y : ℝ) : |testFun g p pick o y| ≤ 1 := by
  unfold testFun
  by_cases hn : o.isNone = true
  · simp only [hn, ↓reduceIte]
    rw [abs_mul]
    have h1 : |((if pick y = true then (1 : ℝ) else 0) - p y)| ≤ 1 := by
      by_cases hq : pick y = true
      · simp only [hq, ↓reduceIte]
        rw [abs_le]; constructor <;> linarith [(hp y).1, (hp y).2]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]; constructor <;> linarith [(hp y).1, (hp y).2]
    calc |g y| * |((if pick y = true then (1 : ℝ) else 0) - p y)| ≤ 1 * 1 :=
          mul_le_mul (hg y) h1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp [hn]

/-- The test integrand is linear in the basis function. -/
lemma testFun_sum {ι : Type*} (T : Finset ι) (coef : ι → ℝ) (g : ι → ℝ → ℝ) (p : ℝ → ℝ)
    (pick : ℝ → Bool) (o : Option Color) (y : ℝ) :
    testFun (fun z => ∑ b ∈ T, coef b * g b z) p pick o y =
      ∑ b ∈ T, coef b * testFun (g b) p pick o y := by
  unfold testFun
  by_cases hn : o.isNone = true
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  · simp [hn]

/-- Test error of a `[-1, 1]` combination of basis functions (Section B.1, lines 1424–1426):
if every basis test is at most `e`, the combination's test is at most `B e`. -/
lemma abs_test_comb_le (V : Fin k → CakeValuation) (i : Fin k) {L : List (Piece Color)}
    {B : ℕ} (bs : Fin B → ℝ → ℝ) (coef : Fin B → ℝ) (hcoef : ∀ b, |coef b| ≤ 1)
    {ψ p : ℝ → ℝ} (pick : ℝ → Bool)
    (hrep : ∀ s ∈ L, s.own = none → ψ s.lo = ∑ b, coef b * bs b s.lo) {e : ℝ}
    (htest : ∀ b, |stepSum V i (testFun (bs b) p pick) L| ≤ e) :
    |stepSum V i (testFun ψ p pick) L| ≤ B * e := by
  have hcongr : stepSum V i (testFun ψ p pick) L =
      stepSum V i (fun o y => ∑ b, coef b * testFun (bs b) p pick o y) L := by
    refine stepSum_congr V i fun s hs => ?_
    rw [← testFun_sum]
    unfold testFun
    by_cases hn : s.own.isNone = true
    · rw [ite_eq_left hn, ite_eq_left hn, hrep s hs (Option.isNone_iff_eq_none.mp hn)]
    · rw [ite_eq_right hn, ite_eq_right hn]
  rw [hcongr, stepSum_finset_sum]
  calc |∑ b, stepSum V i (fun o y => coef b * testFun (bs b) p pick o y) L|
      ≤ ∑ b, |stepSum V i (fun o y => coef b * testFun (bs b) p pick o y) L| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin B, e := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [stepSum_smul, abs_mul]
        calc |coef b| * |stepSum V i (testFun (bs b) p pick) L| ≤ 1 * e :=
              mul_le_mul (hcoef b) (htest b) (abs_nonneg _) zero_le_one
          _ = e := one_mul e
    _ = B * e := by simp

end Grants

/-! ### How a successful grant moves the intended totals (Section B.1, lines 1424–1428) -/

section Accuracy

variable {k : ℕ} {Color : Type} [DecidableEq Color]

/-- The remaining target of color `j` while the colors of `J` wait: `f_j / F_J` on the remaining
cake, zero on granted pieces. -/
noncomputable def tgtF (f : Color → ℝ → ℝ) (J : List Color) (j : Color) (o : Option Color)
    (y : ℝ) : ℝ :=
  if o.isNone then seqTarget J (fun l => f l y) j else 0

/-- The indicator of the pieces granted to `c`. -/
def grF (c : Color) (o : Option Color) (_y : ℝ) : ℝ := if o = some c then 1 else 0

omit [DecidableEq Color] in
/-- After granting the picked cake to `c`, a waiting color `j` has new target
`∫_{C \ Y} φ_j = ∫_C f_j / F_J - ∫_C φ_j (1_Y - p)`. -/
lemma stepSum_tgt_after_grant (V : Fin k → CakeValuation) (i : Fin k) (f : Color → ℝ → ℝ)
    (hf : ∀ l y, 0 ≤ f l y) {c j : Color} {rest : List Color} (hj : j ∈ rest)
    (pick : ℝ → Bool) (L : List (Piece Color)) :
    stepSum V i (tgtF f rest j) (L.map (grantPiece c pick)) =
      stepSum V i (tgtF f (c :: rest) j) L -
        stepSum V i (testFun (fun y => seqTarget rest (fun l => f l y) j)
          (fun y => seqTarget (c :: rest) (fun l => f l y) c) pick) L := by
  rw [stepSum_map_grant, ← stepSum_sub]
  refine stepSum_congr V i fun s _ => ?_
  have hid := one_sub_seqTarget_mul (c := c) (a := fun l => f l s.lo) (fun l => hf l s.lo) hj
  unfold tgtF testFun newOwn
  by_cases hn : s.own.isNone = true
  · by_cases hq : pick s.lo = true
    · simp only [hn, hq, Bool.and_self, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
      rw [← hid]; ring
    · simp only [hn, hq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hid]; ring
  · simp [hn]

/-- After granting the picked cake to `c`, the value granted to `c` grows by
`∫_C 1_Y = ∫_C p + ∫_C (1_Y - p)`. -/
lemma stepSum_grF_after_grant (V : Fin k → CakeValuation) (i : Fin k) (f : Color → ℝ → ℝ)
    (c : Color) (rest : List Color) (pick : ℝ → Bool) (L : List (Piece Color)) :
    stepSum V i (grF c) (L.map (grantPiece c pick)) =
      stepSum V i (grF c) L + stepSum V i (tgtF f (c :: rest) c) L +
        stepSum V i (testFun (fun _ => 1)
          (fun y => seqTarget (c :: rest) (fun l => f l y) c) pick) L := by
  rw [stepSum_map_grant, ← stepSum_add, ← stepSum_add]
  refine stepSum_congr V i fun s _ => ?_
  unfold tgtF testFun newOwn grF
  by_cases hn : s.own.isNone = true
  · have hs : s.own = none := Option.isNone_iff_eq_none.mp hn
    by_cases hq : pick s.lo = true
    · simp [hs, hq]
    · simp [hs, hq]
  · simp [hn]

/-- Granting to `c` does not change what other colors hold. -/
lemma stepSum_grF_after_grant_ne (V : Fin k → CakeValuation) (i : Fin k) {c d : Color}
    (hdc : d ≠ c) (pick : ℝ → Bool) (L : List (Piece Color)) :
    stepSum V i (grF d) (L.map (grantPiece c pick)) = stepSum V i (grF d) L := by
  rw [stepSum_map_grant]
  refine stepSum_congr V i fun s _ => ?_
  unfold newOwn grF
  by_cases hn : s.own.isNone = true
  · have hs : s.own = none := Option.isNone_iff_eq_none.mp hn
    by_cases hq : pick s.lo = true
    · simp [hs, hq, Ne.symm hdc]
    · simp [hs, hq]
  · simp [hn]

/-- The last waiting color takes all of the remaining cake. -/
lemma stepSum_grF_after_grant_last (V : Fin k → CakeValuation) (i : Fin k) (f : Color → ℝ → ℝ)
    (c : Color) (L : List (Piece Color)) :
    stepSum V i (grF c) (L.map (grantPiece c fun _ => true)) =
      stepSum V i (grF c) L + stepSum V i (tgtF f [c] c) L := by
  rw [stepSum_map_grant, ← stepSum_add]
  refine stepSum_congr V i fun s _ => ?_
  unfold tgtF newOwn grF
  rw [seqTarget_singleton]
  by_cases hn : s.own.isNone = true
  · have hs : s.own = none := Option.isNone_iff_eq_none.mp hn
    simp [hs]
  · simp [hn]

/-- The owned part of a chart, as a list of intervals. -/
lemma ownSet_eq_biUnion (o : Option Color) (L : List (Piece Color)) :
    ownSet o L = ⋃ I ∈ (L.filter fun s => decide (s.own = o)).map Piece.set, I := by
  induction L with
  | nil => simp
  | cons s L ih =>
      rw [ownSet_cons, ih]
      by_cases hs : s.own = o
      · simp [hs]
      · simp [hs]

/-- Each grant is a finite union of intervals in the cake. -/
lemma isCakeBundle_ownSet (o : Option Color) {L : List (Piece Color)} (hL : GeoOK L) :
    IsCakeBundle (ownSet o L) := by
  refine ⟨(L.filter fun s : Piece Color => decide (s.own = o)).map Piece.set, fun I hI => ?_,
    ownSet_eq_biUnion o L⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
  exact Piece.isCakeInterval (hL.1 s (List.mem_of_mem_filter hs))

omit [DecidableEq Color] in
lemma ownSet_subset_chartSet (o : Option Color) (L : List (Piece Color)) :
    ownSet o L ⊆ chartSet L := by
  intro x hx
  simp only [ownSet, Set.mem_iUnion] at hx
  obtain ⟨s, hs, -, hx⟩ := hx
  simp only [chartSet, Set.mem_iUnion]
  exact ⟨s, hs, hx⟩

omit [DecidableEq Color] in
lemma measurableSet_ownSet (o : Option Color) (L : List (Piece Color)) :
    MeasurableSet (ownSet o L) := by
  induction L with
  | nil => simp
  | cons s L ih =>
      rw [ownSet_cons]
      exact (MeasurableSet.iUnion fun _ => s.measurableSet).union ih

/-- The value of a grant is the integral of its indicator. -/
lemma stepSum_grF_eq_val (V : Fin k → CakeValuation) (i : Fin k) (c : Color) :
    ∀ {L : List (Piece Color)}, GeoOK L → stepSum V i (grF c) L = (V i).val (ownSet (some c) L)
  | [], _ => by simp
  | s :: L, h => by
      rw [stepSum_cons, ownSet_cons, stepSum_grF_eq_val V i c h.tail]
      have hdisj : Disjoint (⋃ (_ : s.own = some c), s.set) (ownSet (some c) L) :=
        (h.disjoint_head.mono_right (ownSet_subset_chartSet _ L)).mono_left
          (Set.iUnion_subset fun _ => le_rfl)
      rw [(V i).val_union_disjoint hdisj (measurableSet_ownSet _ L)]
      by_cases hs : s.own = some c
      · simp [grF, hs]
      · simp [grF, hs]

omit [DecidableEq Color] in
/-- Grants of distinct colors are disjoint. -/
lemma disjoint_ownSet {L : List (Piece Color)} (hL : GeoOK L) {c d : Color} (hcd : c ≠ d) :
    Disjoint (ownSet (some c) L) (ownSet (some d) L) := by
  rw [Set.disjoint_left]
  intro x hxc hxd
  simp only [ownSet, Set.mem_iUnion] at hxc hxd
  obtain ⟨s, hs, hsc, hxs⟩ := hxc
  obtain ⟨t, ht, htd, hxt⟩ := hxd
  have hst : s ≠ t := by rintro rfl; exact hcd (Option.some.inj (hsc.symm.trans htd))
  exact Set.disjoint_left.mp (hL.disjoint_of_ne hs ht hst) hxs hxt

omit [DecidableEq Color] in
/-- When every piece is granted, the grants cover the chart. -/
lemma iUnion_ownSet_eq {L : List (Piece Color)} (order : List Color)
    (hown : ∀ s ∈ L, ∃ c ∈ order, s.own = some c) :
    (⋃ c ∈ order, ownSet (some c) L) = chartSet L := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun c _ => ownSet_subset_chartSet _ L
  · intro x hx
    simp only [chartSet, Set.mem_iUnion] at hx
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨c, hc, hsc⟩ := hown s hs
    simp only [ownSet, Set.mem_iUnion]
    exact ⟨c, hc, s, hs, hsc, hx⟩

end Accuracy

/-! ### Summation by parts over logical atoms (Section B.1, lines 1438–1444) -/

section AbelAtoms

/-- The positions `t + 1` (`t < N - 1`) where the integrand changes value: the ends of all
logical atoms except the last. -/
noncomputable def atomChanges (N : ℕ) (h : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (N - 1)).filter (fun t => h (t + 1) ≠ h t)

/-- The number `M` of logical atoms (maximal runs of constant value) of an integrand on `N ≥ 1`
consecutive chart pieces. -/
noncomputable def atomCount (N : ℕ) (h : ℕ → ℝ) : ℕ := 1 + (atomChanges N h).card

lemma atomCount_le {N : ℕ} (hN : 1 ≤ N) (h : ℕ → ℝ) : atomCount N h ≤ N := by
  unfold atomCount atomChanges
  have := Finset.card_filter_le (Finset.range (N - 1)) (fun t => h (t + 1) ≠ h t)
  simp only [Finset.card_range] at this
  omega

/-- Summation by parts over logical atoms: with an integrand `|h| ≤ 1` taking `M` constant values
along `N` consecutive pieces, the test difference is at most `2M` times the largest difference of
prefix readings at the end of an atom. -/
lemma exists_atom_prefix {N : ℕ} (hN : 1 ≤ N) (h d : ℕ → ℝ) (hh : ∀ t < N, |h t| ≤ 1) :
    ∃ u, 1 ≤ u ∧ u ≤ N ∧ (u = N ∨ h (u - 1) ≠ h u) ∧
      |∑ t ∈ Finset.range N, h t * d t| ≤
        2 * (atomCount N h : ℝ) * |∑ t ∈ Finset.range u, d t| := by
  classical
  set D : ℕ → ℝ := fun n => ∑ t ∈ Finset.range n, d t with hD
  set chg := atomChanges N h with hchg
  set E : Finset ℕ := insert N (chg.image (· + 1)) with hE
  obtain ⟨u, huE, hmax⟩ := Finset.exists_max_image E (fun u => |D u|) ⟨N, Finset.mem_insert_self _ _⟩
  have hmem : ∀ t ∈ chg, t + 1 < N ∧ h (t + 1) ≠ h t := by
    intro t ht
    simp only [hchg, atomChanges, Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨by omega, ht.2⟩
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp huE with rfl | hu
    · exact hN
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu; omega
  · rcases Finset.mem_insert.mp huE with rfl | hu
    · exact le_rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu; exact (hmem t ht).1.le
  · rcases Finset.mem_insert.mp huE with rfl | hu
    · exact Or.inl rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      right; simpa using (hmem t ht).2.symm
  · have hparts := Finset.sum_range_by_parts h d N
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    have hN1 : |h (N - 1)| ≤ 1 := hh (N - 1) (by omega)
    have hDN : |D N| ≤ |D u| := hmax N (Finset.mem_insert_self _ _)
    have hterm : ∀ t ∈ Finset.range (N - 1),
        |(h (t + 1) - h t) * ∑ i ∈ Finset.range (t + 1), d i| ≤ if t ∈ chg then 2 * |D u| else 0 := by
      intro t ht
      have htN : t + 1 < N := by simp at ht; omega
      by_cases htc : t ∈ chg
      · rw [ite_eq_left htc, abs_mul]
        have h1 : |h (t + 1) - h t| ≤ 2 := by
          have a1 := hh (t + 1) htN
          have a2 := hh t (by omega)
          rw [abs_le] at a1 a2 ⊢; constructor <;> linarith
        have h2 : |∑ i ∈ Finset.range (t + 1), d i| ≤ |D u| :=
          hmax (t + 1) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htc))
        calc |h (t + 1) - h t| * |∑ i ∈ Finset.range (t + 1), d i| ≤ 2 * |D u| :=
              mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 2 * |D u| := rfl
      · rw [ite_eq_right htc]
        have heq : h (t + 1) = h t := by
          by_contra hne
          exact htc (by simp [hchg, atomChanges, ht, hne])
        simp [heq]
    have hsum : |∑ t ∈ Finset.range (N - 1), (h (t + 1) - h t) * ∑ i ∈ Finset.range (t + 1), d i|
        ≤ 2 * (chg.card : ℝ) * |D u| := by
      calc _ ≤ ∑ t ∈ Finset.range (N - 1),
              |(h (t + 1) - h t) * ∑ i ∈ Finset.range (t + 1), d i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range (N - 1), (if t ∈ chg then 2 * |D u| else 0) :=
            Finset.sum_le_sum hterm
        _ = 2 * (chg.card : ℝ) * |D u| := by
            rw [← Finset.sum_filter]
            have : (Finset.range (N - 1)).filter (fun t => t ∈ chg) = chg := by
              ext t; constructor
              · intro ht; exact (Finset.mem_filter.mp ht).2
              · intro ht
                refine Finset.mem_filter.mpr ⟨?_, ht⟩
                simp only [hchg, atomChanges, Finset.mem_filter] at ht; exact ht.1
            rw [this, Finset.sum_const, nsmul_eq_mul]; ring
    have hfirst : |h (N - 1) * D N| ≤ |D u| := by
      rw [abs_mul]
      calc |h (N - 1)| * |D N| ≤ 1 * |D u| := mul_le_mul hN1 hDN (abs_nonneg _) zero_le_one
        _ = |D u| := one_mul _
    have hDu : 0 ≤ |D u| := abs_nonneg _
    calc |h (N - 1) * ∑ i ∈ Finset.range N, d i -
          ∑ t ∈ Finset.range (N - 1), (h (t + 1) - h t) * ∑ i ∈ Finset.range (t + 1), d i|
        ≤ |h (N - 1) * D N| + 2 * (chg.card : ℝ) * |D u| :=
          (abs_sub _ _).trans (add_le_add le_rfl hsum)
        _ ≤ |D u| + 2 * (chg.card : ℝ) * |D u| := by linarith
        _ ≤ 2 * (atomCount N h : ℝ) * |D u| := by
          unfold atomCount; push_cast; nlinarith

end AbelAtoms

/-! ### Chart sums as sums over positions -/

section Positions

variable {α : Type*}

lemma sum_take_eq_sum_range (F : α → ℝ) (dflt : α) :
    ∀ (L : List α) (u : ℕ), u ≤ L.length →
      ((L.take u).map F).sum = ∑ t ∈ Finset.range u, F (L.getD t dflt)
  | _, 0, _ => by simp
  | [], u + 1, h => by simp at h
  | a :: L, u + 1, h => by
      rw [Finset.sum_range_succ', List.take_succ_cons, List.map_cons, List.sum_cons,
        sum_take_eq_sum_range F dflt L u (by simpa using h)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

lemma sum_map_eq_sum_range (F : α → ℝ) (dflt : α) (L : List α) :
    (L.map F).sum = ∑ t ∈ Finset.range L.length, F (L.getD t dflt) := by
  rw [← sum_take_eq_sum_range F dflt L L.length le_rfl, List.take_length]

lemma getD_mem {L : List α} {t : ℕ} (ht : t < L.length) (dflt : α) : L.getD t dflt ∈ L := by
  rw [List.getD_eq_getElem L dflt ht]; exact List.getElem_mem ht

end Positions

/-! ### Refining the partition of ordinary readers (Section B.1, lines 1444–1446) -/

section Classes

variable {k : ℕ}

/-- The number `r` of ordinary representative classes. -/
def numClasses (pos : Finset (Fin k)) (rep : Fin k → Fin k) : ℕ := (pos.image rep).card

/-- A representative map: every positive buyer has a positive representative of her class, and a
representative represents herself. -/
structure RepOK (pos : Finset (Fin k)) (rep : Fin k → Fin k) : Prop where
  mem : ∀ j ∈ pos, rep j ∈ pos
  idem : ∀ j ∈ pos, rep (rep j) = rep j

open Classical in
/-- The new representative of the part of class `r` on side `σ`. -/
noncomputable def newRep (pos : Finset (Fin k)) (rep : Fin k → Fin k) (side : Fin k → Bool)
    (r : Fin k) (σ : Bool) : Fin k :=
  if h : ∃ j, j ∈ pos ∧ rep j = r ∧ side j = σ then Classical.choose h else r

/-- Split every class at a gap: buyers on the side of their old representative keep it, the
others get a new common representative for their side. -/
noncomputable def splitRep (pos : Finset (Fin k)) (rep : Fin k → Fin k) (side : Fin k → Bool) :
    Fin k → Fin k := fun j =>
  if side j = side (rep j) then rep j else newRep pos rep side (rep j) (side j)

lemma newRep_spec {pos : Finset (Fin k)} {rep : Fin k → Fin k} {side : Fin k → Bool} {j : Fin k}
    (hj : j ∈ pos) :
    newRep pos rep side (rep j) (side j) ∈ pos ∧
      rep (newRep pos rep side (rep j) (side j)) = rep j ∧
      side (newRep pos rep side (rep j) (side j)) = side j := by
  have h : ∃ j', j' ∈ pos ∧ rep j' = rep j ∧ side j' = side j := ⟨j, hj, rfl, rfl⟩
  unfold newRep
  rw [dite_eq_left h]
  exact Classical.choose_spec h

lemma splitRep_eq (pos : Finset (Fin k)) (rep : Fin k → Fin k) (side : Fin k → Bool) (j : Fin k) :
    splitRep pos rep side j =
      (fun x : Fin k × Bool => if x.2 = side x.1 then x.1 else newRep pos rep side x.1 x.2)
        (rep j, side j) := rfl

lemma splitRep_spec {pos : Finset (Fin k)} {rep : Fin k → Fin k} (hrep : RepOK pos rep)
    (side : Fin k → Bool) {j : Fin k} (hj : j ∈ pos) :
    splitRep pos rep side j ∈ pos ∧ rep (splitRep pos rep side j) = rep j ∧
      side (splitRep pos rep side j) = side j := by
  unfold splitRep
  split_ifs with h
  · exact ⟨hrep.mem j hj, hrep.idem j hj, h.symm⟩
  · exact newRep_spec hj

/-- Splitting keeps a valid representative map. -/
lemma repOK_splitRep {pos : Finset (Fin k)} {rep : Fin k → Fin k} (hrep : RepOK pos rep)
    (side : Fin k → Bool) : RepOK pos (splitRep pos rep side) := by
  refine ⟨fun j hj => (splitRep_spec hrep side hj).1, fun j hj => ?_⟩
  obtain ⟨-, hr, hs⟩ := splitRep_spec hrep side hj
  have e1 := splitRep_eq pos rep side (splitRep pos rep side j)
  rw [hr, hs] at e1
  rw [e1, ← splitRep_eq]

/-- Classes only refine: buyers sharing a new representative shared the old one and lie on the
same side. -/
lemma splitRep_eq_imp {pos : Finset (Fin k)} {rep : Fin k → Fin k} (hrep : RepOK pos rep)
    (side : Fin k → Bool) {j j' : Fin k} (hj : j ∈ pos) (hj' : j' ∈ pos)
    (h : splitRep pos rep side j = splitRep pos rep side j') :
    rep j = rep j' ∧ side j = side j' := by
  obtain ⟨-, hr, hs⟩ := splitRep_spec hrep side hj
  obtain ⟨-, hr', hs'⟩ := splitRep_spec hrep side hj'
  rw [h] at hr hs
  exact ⟨hr.symm.trans hr', hs.symm.trans hs'⟩

/-- A split separating some buyer from her representative creates at least one new class. -/
lemma numClasses_splitRep_ge {pos : Finset (Fin k)} {rep : Fin k → Fin k} (hrep : RepOK pos rep)
    (side : Fin k → Bool) {i : Fin k} (hi : i ∈ pos) (hside : side i ≠ side (rep i)) :
    numClasses pos rep + 1 ≤ numClasses pos (splitRep pos rep side) := by
  classical
  unfold numClasses
  have hsub : insert (splitRep pos rep side i) (pos.image rep) ⊆ pos.image (splitRep pos rep side) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image_of_mem _ hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨rep j, hrep.mem j hj, ?_⟩
      unfold splitRep
      rw [ite_eq_left (by rw [hrep.idem j hj])]
      exact hrep.idem j hj
  have hnot : splitRep pos rep side i ∉ pos.image rep := by
    intro hx
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx
    obtain ⟨-, hr, hs⟩ := splitRep_spec hrep side hi
    have h1 : rep (splitRep pos rep side i) = splitRep pos rep side i := by
      rw [← hji, hrep.idem j hj]
    have h2 : splitRep pos rep side i = rep i := h1.symm.trans hr
    rw [h2] at hs
    exact hside hs.symm
  calc (pos.image rep).card + 1 = (insert (splitRep pos rep side i) (pos.image rep)).card :=
        (Finset.card_insert_of_notMem hnot).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- A prefix test splits each class into at most two. -/
lemma numClasses_splitRep_le (pos : Finset (Fin k)) (rep : Fin k → Fin k)
    (side : Fin k → Bool) :
    numClasses pos (splitRep pos rep side) ≤ 2 * numClasses pos rep := by
  classical
  unfold numClasses
  have hsub : pos.image (splitRep pos rep side) ⊆
      ((pos.image rep) ×ˢ (Finset.univ : Finset Bool)).image
        (fun x : Fin k × Bool => if x.2 = side x.1 then x.1 else newRep pos rep side x.1 x.2) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [splitRep_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((pos.image rep) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2 * (pos.image rep).card := by rw [Finset.card_product]; simp [mul_comm]

lemma numClasses_le_card (pos : Finset (Fin k)) (rep : Fin k → Fin k) :
    numClasses pos rep ≤ pos.card := Finset.card_image_le

end Classes

/-! ### The B.1 attempt: grant colors one at a time, test every reader, split classes on a
failure -/

section B1Loop

variable {k : ℕ} {Color : Type} [DecidableEq Color]

/-- A recorded separating prefix: a prefix of the chart, the normalized readings
`v_j(prefix) / v_j(U)` of all buyers, and the width of the empty gap that split the classes. -/
structure PrefixRec (k : ℕ) where
  set : Set ℝ
  val : Fin k → ℝ
  width : ℝ

/-- The state of an attempt: the recorded chart of `U` (with owners), the waiting colors in
processing order, the representative map of the ordinary classes, and the separating prefixes
recorded so far. -/
structure B1State (k : ℕ) (Color : Type) where
  chart : List (RPiece k Color)
  waiting : List Color
  rep : Fin k → Fin k
  recs : List (PrefixRec k)

/-- How an attempt ends: all colors granted, the rank threshold `r + t ≥ k^{0.95}` reached, or the
budget for ordinary classes exceeded (`fuelOut` never happens with enough fuel). -/
inductive B1Result (k : ℕ) (Color : Type)
  | done (st : B1State k Color)
  | stopThr (st : B1State k Color)
  | stopBud (st : B1State k Color)
  | fuelOut (st : B1State k Color)

/-- Input of the single-color binary rounding subroutine: the chart, the target fraction `p` of
the next color, the basis functions `g`, and the listed readers (representatives and designated
readers). -/
structure RoundIn (k : ℕ) (Color : Type) where
  chart : List (RPiece k Color)
  p : ℝ → ℝ
  basis : List (ℝ → ℝ)
  readers : Finset (Fin k)

/-- Output of the rounding subroutine: the new ends (cut points) and the pieces of the refined
remaining cake that go to the color. -/
structure RoundOut where
  cuts : List ℝ
  pick : ℝ → Bool

/-- **Interface of Lemma A.5 for one binary decision** (`res:A.5`, lines 1314–1320, used at
lines 1433–1436): on a correct chart, for admissible reader counts, the subroutine returns at most
`ends B R` new ends and a grant `Y ⊆ C` with `|∫_C g (1_Y - p) dv_ρ| ≤ (e_f / 4) v_ρ(U)` for every
listed reader `ρ` and basis function `g`, using at most `cost B R` queries. -/
def RoundingSpec (V : Fin k → CakeValuation) (oracle : RoundIn k Color → RWTree k RoundOut)
    (Adm : ℕ → Prop) (cost ends : ℕ → ℕ → ℕ) (eF : ℝ) : Prop :=
  ∀ inp : RoundIn k Color, ChartOK V inp.chart → Adm inp.readers.card →
    (∀ y, 0 ≤ inp.p y ∧ inp.p y ≤ 1) → (∀ g ∈ inp.basis, ∀ y, |g y| ≤ 1) →
    RWTree.Spec V (fun out => out.cuts.length ≤ ends inp.basis.length inp.readers.card ∧
        ∀ ρ ∈ inp.readers, ∀ g ∈ inp.basis,
          |stepSum V ρ (testFun g inp.p out.pick) (refineGeo (geo inp.chart) out.cuts)| ≤
            eF / 4 * (V ρ).val (chartSet (geo inp.chart)))
      (cost inp.basis.length inp.readers.card) (oracle inp)

/-- Parameters of an attempt: positive (ordinary) readers, designated readers, step rates of the
colors, recorded totals `v_j(U)`, test thresholds `e_o, e_f`, the class budget, and the rank
threshold. -/
structure B1Params (k : ℕ) (Color : Type) where
  pos : Finset (Fin k)
  des : Finset (Fin k)
  f : Color → ℝ → ℝ
  tot : Fin k → ℝ
  eO : ℝ
  eF : ℝ
  bud : ℕ
  thr : ℕ

namespace B1Params

/-- The test threshold of a reader: `e_f` for designated readers, `e_o` otherwise. -/
def tol (P : B1Params k Color) (j : Fin k) : ℝ := if j ∈ P.des then P.eF else P.eO

/-- The listed readers passed to the rounding subroutine. -/
def readers (P : B1Params k Color) (rep : Fin k → Fin k) : Finset (Fin k) :=
  P.pos.image rep ∪ P.des

/-- The target fraction `p = f_c / F_J` of the next color `c`. -/
noncomputable def target (P : B1Params k Color) (J : List Color) (c : Color) : ℝ → ℝ :=
  fun y => seqTarget J (fun l => P.f l y) c

/-- Buyer `j` passes the test with basis function number `b`. -/
def Passes (P : B1Params k Color) (bs : List (ℝ → ℝ)) (p : ℝ → ℝ) (pick : ℝ → Bool)
    (L : List (RPiece k Color)) (j : Fin k) (b : Fin bs.length) : Prop :=
  |rdSum j (testFun (bs.get b) p pick) L| ≤ P.tol j * P.tot j

/-- Every positive buyer passes every test. -/
def AllPass (P : B1Params k Color) (bs : List (ℝ → ℝ)) (p : ℝ → ℝ) (pick : ℝ → Bool)
    (L : List (RPiece k Color)) : Prop :=
  ∀ j ∈ P.pos, ∀ b : Fin bs.length, P.Passes bs p pick L j b

/-- The normalized prefix reading `v_j(first u pieces) / v_j(U)`. -/
noncomputable def prefVal (P : B1Params k Color) (L : List (RPiece k Color)) (j : Fin k)
    (u : ℕ) : ℝ :=
  (∑ t ∈ Finset.range u, (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).2 j) / P.tot j

end B1Params

/-- The test integrand at chart position `t`. -/
noncomputable def hseq (g p : ℝ → ℝ) (pick : ℝ → Bool) (L : List (RPiece k Color)) (t : ℕ) : ℝ :=
  testFun g p pick (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).1.own
    (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).1.lo

/-- The ends of logical atoms of the test integrand along the chart. -/
def IsAtomEnd (N : ℕ) (h : ℕ → ℝ) (u : ℕ) : Prop := 1 ≤ u ∧ u ≤ N ∧ (u = N ∨ h (u - 1) ≠ h u)

/-- The empty-gap condition among the prefix values of the positive buyers. -/
def IsEmptyGap (vals : Finset ℝ) (x y : ℝ) (lh : ℝ × ℝ) : Prop :=
  lh.1 ∈ vals ∧ lh.2 ∈ vals ∧ x ≤ lh.1 ∧ lh.1 < lh.2 ∧ lh.2 ≤ y ∧
    y - x ≤ ((vals.card : ℝ) - 1) * (lh.2 - lh.1) ∧ ∀ t ∈ vals, ¬(lh.1 < t ∧ t < lh.2)

open Classical in
/-- **A failed test** (Section B.1, lines 1436–1447): pick a failing ordinary reader `i` and basis
function, take an atom end `u` of the test integrand maximizing the difference of normalized
prefix readings of `i` and her representative, find an empty consecutive gap between their two
prefix values among all positive buyers, record the prefix, and split every class at the gap
midpoint. The refined chart is kept and the color is retried on the same remaining cake. -/
noncomputable def failStep (P : B1Params k Color) (bs : List (ℝ → ℝ)) (p : ℝ → ℝ)
    (pick : ℝ → Bool) (L : List (RPiece k Color)) (st : B1State k Color) : B1State k Color :=
  if h : ∃ x : Fin k × Fin bs.length, x.1 ∈ P.pos ∧ ¬ P.Passes bs p pick L x.1 x.2 then
    let i := (Classical.choose h).1
    let g := bs.get (Classical.choose h).2
    let r := st.rep i
    let D : ℕ → ℝ := fun u => P.prefVal L i u - P.prefVal L r u
    let u := Classical.epsilon (fun u : ℕ => IsAtomEnd L.length (hseq g p pick L) u ∧
      ∀ u', IsAtomEnd L.length (hseq g p pick L) u' → |D u'| ≤ |D u|)
    let vals := P.pos.image (fun j => P.prefVal L j u)
    let gap := Classical.epsilon (IsEmptyGap vals (min (P.prefVal L i u) (P.prefVal L r u))
      (max (P.prefVal L i u) (P.prefVal L r u)))
    let side : Fin k → Bool := fun j => decide (P.prefVal L j u < (gap.1 + gap.2) / 2)
    { chart := L, waiting := st.waiting, rep := splitRep P.pos st.rep side,
      recs := ⟨chartSet (geo (L.take u)), fun j => P.prefVal L j u, gap.2 - gap.1⟩ :: st.recs }
  else { st with chart := L }

open Classical in
/-- One iteration of an attempt, given the continuation `cont` and the waiting colors. -/
noncomputable def b1Body (P : B1Params k Color) (oracle : RoundIn k Color → RWTree k RoundOut)
    (sel : List Color → List (Piece Color) → List (ℝ → ℝ))
    (cont : B1State k Color → RWTree k (B1Result k Color)) (st : B1State k Color) :
    List Color → RWTree k (B1Result k Color)
  | [] => .pure (.done st)
  | [c] => .pure (.done { st with chart := grantRec c (fun _ => true) st.chart, waiting := [] })
  | c :: c' :: rest =>
      if P.thr ≤ numClasses P.pos st.rep + P.des.card then .pure (.stopThr st)
      else if P.bud < numClasses P.pos st.rep then .pure (.stopBud st)
      else
        RWTree.bind (oracle ⟨st.chart, P.target (c :: c' :: rest) c,
            sel (c :: c' :: rest) (geo st.chart), P.readers st.rep⟩) fun out =>
          RWTree.bind (refineRec st.chart out.cuts) fun L =>
            if P.AllPass (sel (c :: c' :: rest) (geo st.chart)) (P.target (c :: c' :: rest) c)
                out.pick L then
              cont { st with chart := grantRec c out.pick L, waiting := c' :: rest }
            else
              cont (failStep P (sel (c :: c' :: rest) (geo st.chart))
                (P.target (c :: c' :: rest) c) out.pick L st)

/-- **The B.1 attempt in `RWTree`** (Section B.1, lines 1406–1447), run on `fuel` iterations. -/
noncomputable def b1Loop (P : B1Params k Color) (oracle : RoundIn k Color → RWTree k RoundOut)
    (sel : List Color → List (Piece Color) → List (ℝ → ℝ)) :
    ℕ → B1State k Color → RWTree k (B1Result k Color)
  | 0, st => .pure (.fuelOut st)
  | fuel + 1, st => b1Body P oracle sel (b1Loop P oracle sel fuel) st st.waiting

end B1Loop

/-! ### The invariant of an attempt -/

section B1Inv

variable {k : ℕ} {Color : Type} [DecidableEq Color]

/-- The basis-selection contract of Section B.1 (lines 1416–1423): the basis for the step granting
`c` while `c :: c' :: rest` wait has at most `Bc c` functions of absolute value at most one, and
the constant `1` and every `φ_j` (`j` waiting after `c`) are `[-1, 1]` combinations of them on the
remaining cake. `exists_bounded_coeff_basis` and `finrank_span_one_and_targets_le` construct such a
basis of size `d₀ + h + 2`. -/
def SelOK (f : Color → ℝ → ℝ) (sel : List Color → List (Piece Color) → List (ℝ → ℝ))
    (Bc : Color → ℕ) : Prop :=
  ∀ (c c' : Color) (rest : List Color) (L : List (Piece Color)), GeoOK L →
    (∀ l, StepOn L (f l)) →
    (sel (c :: c' :: rest) L).length ≤ Bc c ∧
    (∀ g ∈ sel (c :: c' :: rest) L, ∀ y, |g y| ≤ 1) ∧
    ∀ ψ ∈ ((fun _ : ℝ => (1 : ℝ)) ::
        (c' :: rest).map (fun j y => seqTarget (c' :: rest) (fun l => f l y) j)),
      ∃ coef : Fin (sel (c :: c' :: rest) L).length → ℝ, (∀ b, |coef b| ≤ 1) ∧
        ∀ s ∈ L, s.own = none → ∀ y ∈ s.set,
          ψ y = ∑ b, coef b * (sel (c :: c' :: rest) L).get b y

/-- The basis-selection contract restricted to the steps that occur: the waiting colors are a
suffix of the processing order. Processing the exceptional colors first, the basis then has at
most `d₀ + 2` functions once they are gone (Section B.1, lines 1416–1423). -/
def SelOKOn (order : List Color) (f : Color → ℝ → ℝ)
    (sel : List Color → List (Piece Color) → List (ℝ → ℝ)) (Bc : Color → ℕ) : Prop :=
  ∀ (c c' : Color) (rest : List Color) (L : List (Piece Color)), (c :: c' :: rest) <:+ order →
    GeoOK L → (∀ l, StepOn L (f l)) →
    (sel (c :: c' :: rest) L).length ≤ Bc c ∧
    (∀ g ∈ sel (c :: c' :: rest) L, ∀ y, |g y| ≤ 1) ∧
    ∀ ψ ∈ ((fun _ : ℝ => (1 : ℝ)) ::
        (c' :: rest).map (fun j y => seqTarget (c' :: rest) (fun l => f l y) j)),
      ∃ coef : Fin (sel (c :: c' :: rest) L).length → ℝ, (∀ b, |coef b| ≤ 1) ∧
        ∀ s ∈ L, s.own = none → ∀ y ∈ s.set,
          ψ y = ∑ b, coef b * (sel (c :: c' :: rest) L).get b y

omit [DecidableEq Color] in
lemma SelOK.selOKOn {f : Color → ℝ → ℝ} {sel : List Color → List (Piece Color) → List (ℝ → ℝ)}
    {Bc : Color → ℕ} (h : SelOK f sel Bc) (order : List Color) : SelOKOn order f sel Bc :=
  fun c c' rest L _ hL hf => h c c' rest L hL hf

/-- Fixed data of an attempt: the bank `U`, the processing order of the colors, the intended
totals `O j c = ∫_U f_c dv_j`, the basis sizes, the cost and new-end bounds of the rounding
subroutine, and a bound on the chart length. -/
structure B1Ctx (k : ℕ) (Color : Type) where
  U : Set ℝ
  order : List Color
  O : Fin k → Color → ℝ
  Bc : Color → ℕ
  Bmax : ℕ
  cost : ℕ → ℕ → ℕ
  ends : ℕ → ℕ → ℕ
  Nmax : ℕ
  rep₀ : Fin k → Fin k

/-- The largest number `min(budget, p, threshold)` of ordinary classes before another cut. -/
def B1Params.cap (P : B1Params k Color) : ℕ := min P.bud (min P.pos.card P.thr)

/-- The largest number of listed readers before another cut. -/
def B1Params.Rmax (P : B1Params k Color) : ℕ := P.cap + P.des.card

/-- The potential `|waiting| + (budget + 1 - r)`: every iteration lowers it. -/
def pot (P : B1Params k Color) (st : B1State k Color) : ℕ :=
  st.waiting.length + (P.cap + 1 - numClasses P.pos st.rep)

/-- The cost of one iteration with a basis of size `B`: rounding plus reading the new ends. -/
def iterCost (P : B1Params k Color) (X : B1Ctx k Color) (B : ℕ) : ℕ :=
  X.cost B P.Rmax + k * X.ends B P.Rmax

/-- The remaining query budget: each waiting color pays for its successful grant, and each
possible failure pays for one more try at the largest basis. -/
def b1Cost (P : B1Params k Color) (X : B1Ctx k Color) (st : B1State k Color) : ℕ :=
  (st.waiting.map fun c => iterCost P X (X.Bc c)).sum +
    (P.cap + 1 - numClasses P.pos st.rep) * iterCost P X X.Bmax

/-- **The invariant of an attempt.** -/
structure B1Inv (V : Fin k → CakeValuation) (P : B1Params k Color) (X : B1Ctx k Color)
    (st : B1State k Color) : Prop where
  chartOK : ChartOK V st.chart
  cover : chartSet (geo st.chart) = X.U
  step : ∀ l, StepOn (geo st.chart) (P.f l)
  orig : ∀ j l, stepSum V j (fun _ y => P.f l y) (geo st.chart) = X.O j l
  own : ∀ s ∈ geo st.chart, ∀ c, s.own = some c → c ∈ X.order ∧ c ∉ st.waiting
  doneOwned : st.waiting = [] → ∀ s ∈ geo st.chart, s.own ≠ none
  acc : ∃ pre, X.order = pre ++ st.waiting ∧
    (∀ j ∈ P.pos, ∀ c ∈ st.waiting,
      |stepSum V j (tgtF P.f st.waiting c) (geo st.chart) - X.O j c| ≤
        ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j) ∧
    (∀ j ∈ P.pos, ∀ c ∈ pre,
      |stepSum V j (grF c) (geo st.chart) - X.O j c| ≤
        ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j)
  rep : RepOK P.pos st.rep
  cls : numClasses P.pos st.rep ≤ 2 * P.bud
  recCount : st.recs.length + 1 ≤ numClasses P.pos st.rep
  recs : ∀ rec ∈ st.recs, Aligned (geo st.chart) rec.set ∧ rec.set ⊆ X.U ∧
    MeasurableSet rec.set ∧
    (∀ j ∈ P.pos, rec.val j = (V j).val rec.set / P.tot j) ∧ 0 < rec.width ∧
    3 * P.eO ≤ 8 * k * ((geo st.chart).length : ℝ) * rec.width
  sep : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, st.rep j ≠ st.rep j' →
    ∃ rec ∈ st.recs, rec.width ≤ |rec.val j - rec.val j'|
  refinesRep : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, st.rep j = st.rep j' → X.rep₀ j = X.rep₀ j'
  len : (geo st.chart).length + pot P st * X.ends X.Bmax P.Rmax ≤ X.Nmax

/-- The fixed hypotheses of an attempt. -/
structure B1Hyp (V : Fin k → CakeValuation) (P : B1Params k Color) (X : B1Ctx k Color)
    (oracle : RoundIn k Color → RWTree k RoundOut)
    (sel : List Color → List (Piece Color) → List (ℝ → ℝ)) (Adm : ℕ → Prop) : Prop where
  nodup : X.order.Nodup
  f_nonneg : ∀ l y, 0 ≤ P.f l y
  tot_eq : ∀ j, P.tot j = (V j).val X.U
  tot_pos : ∀ j ∈ P.pos, 0 < P.tot j
  des_sub : P.des ⊆ P.pos
  eF_nonneg : 0 ≤ P.eF
  eF_le : P.eF ≤ P.eO
  eO_pos : 0 < P.eO
  Bc_le : ∀ c, X.Bc c ≤ X.Bmax
  cost_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → X.cost B R ≤ X.cost B' R'
  ends_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → X.ends B R ≤ X.ends B' R'
  adm : ∀ R : ℕ, R < P.thr → Adm R
  oracle : RoundingSpec V oracle Adm X.cost X.ends P.eF
  sel : SelOKOn X.order P.f sel X.Bc

/-- What an attempt guarantees when it ends. -/
def B1Post (V : Fin k → CakeValuation) (P : B1Params k Color) (X : B1Ctx k Color) :
    B1Result k Color → Prop
  | .done st => B1Inv V P X st ∧ st.waiting = []
  | .stopThr st => B1Inv V P X st ∧ P.thr ≤ numClasses P.pos st.rep + P.des.card
  | .stopBud st => B1Inv V P X st ∧ P.bud < numClasses P.pos st.rep ∧
      numClasses P.pos st.rep + P.des.card < P.thr
  | .fuelOut _ => False

omit [DecidableEq Color] in
lemma B1Params.tol_nonneg {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
    {oracle : RoundIn k Color → RWTree k RoundOut}
    {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}
    (H : B1Hyp V P X oracle sel Adm) (j : Fin k) : 0 ≤ P.tol j := by
  unfold B1Params.tol; split_ifs
  · exact H.eF_nonneg
  · exact H.eO_pos.le

omit [DecidableEq Color] in
lemma length_le_refineGeo : ∀ (L : List (Piece Color)) (cuts : List ℝ),
    L.length ≤ (refineGeo L cuts).length
  | _, [] => le_rfl
  | L, x :: xs => by
      rw [refineGeo_cons]
      exact (by rw [length_cutGeo]; exact Nat.le_add_right _ _ :
        L.length ≤ (cutGeo L x).length).trans (length_le_refineGeo _ xs)

omit [DecidableEq Color] in
/-- A chart prefix is aligned with the chart. -/
lemma aligned_take {L : List (Piece Color)} (hL : GeoOK L) (u : ℕ) :
    Aligned L (chartSet (L.take u)) := by
  intro s hs
  have hsplit := List.take_append_drop u L
  rw [← hsplit] at hs
  rcases List.mem_append.mp hs with hs | hs
  · left
    intro x hx
    simp only [chartSet, Set.mem_iUnion]
    exact ⟨s, hs, hx⟩
  · right
    rw [chartSet, Set.disjoint_iUnion₂_right]
    intro t ht
    have hp := hL.2
    rw [← hsplit, List.pairwise_append] at hp
    exact (hp.2.2 t ht s hs).symm

omit [DecidableEq Color] in
lemma geoOK_take {L : List (Piece Color)} (hL : GeoOK L) (u : ℕ) : GeoOK (L.take u) :=
  ⟨fun s hs => hL.1 s (List.mem_of_mem_take hs), hL.2.sublist (List.take_sublist u L)⟩

/-- Refinement preserves the chart facts of the invariant. -/
lemma refine_facts {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
    {st : B1State k Color} (hI : B1Inv V P X st) {cuts : List ℝ} {L : List (RPiece k Color)}
    (hgeo : geo L = refineGeo (geo st.chart) cuts) (hrec : ∀ s ∈ L, RecOK V s) :
    ChartOK V L ∧ chartSet (geo L) = X.U ∧ (∀ l, StepOn (geo L) (P.f l)) ∧
    (∀ j l, stepSum V j (fun _ y => P.f l y) (geo L) = X.O j l) ∧
    (∀ s ∈ geo L, ∀ c, s.own = some c → c ∈ X.order ∧ c ∉ st.waiting) ∧
    (∀ j J c, stepSum V j (tgtF P.f J c) (geo L) = stepSum V j (tgtF P.f J c) (geo st.chart)) ∧
    (∀ j c, stepSum V j (grF c) (geo L) = stepSum V j (grF c) (geo st.chart)) ∧
    (∀ rec ∈ st.recs, Aligned (geo L) rec.set) ∧
    (geo st.chart).length ≤ (geo L).length ∧
    (geo L).length ≤ (geo st.chart).length + cuts.length := by
  have hg := hI.chartOK.1
  refine ⟨⟨hgeo ▸ geoOK_refineGeo cuts hg, hrec⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgeo, chartSet_refineGeo, hI.cover]
  · intro l; rw [hgeo]; exact stepOn_refineGeo cuts hg (hI.step l)
  · intro j l
    rw [hgeo, stepSum_refineGeo V j cuts hg (hI.step l), hI.orig]
  · intro s hs c hc
    rw [hgeo] at hs
    obtain ⟨t, ht, -, -, hown⟩ := refineGeo_sub cuts hg s hs
    exact hI.own t ht c (hown ▸ hc)
  · intro j J c
    rw [hgeo]
    refine stepSum_refineGeo V j cuts hg fun s hs y hy => ?_
    have : (fun l => P.f l y) = fun l => P.f l s.lo := funext fun l => hI.step l s hs y hy
    simp only [tgtF, Option.isNone_none, ↓reduceIte, this]
  · intro j c
    rw [hgeo]
    refine stepSum_refineGeo V j cuts hg fun s _ y _ => ?_
    simp [grF]
  · intro rec hrec'
    rw [hgeo]; exact aligned_refineGeo cuts (hI.recs rec hrec').1
  · rw [hgeo]; exact length_le_refineGeo _ cuts
  · rw [hgeo]; exact length_refineGeo_le cuts hg

/-- The waiting colors are a suffix of the processing order. -/
lemma waiting_suffix {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
    {st : B1State k Color} (hI : B1Inv V P X st) : st.waiting <:+ X.order := by
  obtain ⟨pre, hord, -, -⟩ := hI.acc
  exact ⟨pre, hord.symm⟩

end B1Inv

/-! ### The invariant after granting the last color and after a successful grant -/

section B1Steps

variable {k : ℕ} {Color : Type} [DecidableEq Color]
variable {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
  {oracle : RoundIn k Color → RWTree k RoundOut}
  {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}

lemma stepSum_grF_eq_zero (i : Fin k) {c : Color} :
    ∀ {L : List (Piece Color)}, (∀ s ∈ L, s.own ≠ some c) → stepSum V i (grF c) L = 0
  | [], _ => rfl
  | s :: L, h => by
      rw [stepSum_cons, stepSum_grF_eq_zero i (fun t ht => h t (List.mem_cons_of_mem s ht))]
      simp [grF, h s List.mem_cons_self]

omit [DecidableEq Color] in
lemma b1_le_mul_of_le {a S S' t : ℝ} (ha : a ≤ S * t) (hS : S ≤ S') (ht : 0 ≤ t) :
    a ≤ S' * t := ha.trans (mul_le_mul_of_nonneg_right hS ht)

omit [DecidableEq Color] in
lemma sum_map_append_singleton (pre : List Color) (c : Color) (F : Color → ℕ) :
    (((pre ++ [c]).map F).sum : ℝ) = ((pre.map F).sum : ℝ) + (F c : ℝ) := by
  simp [List.map_append, List.sum_append]

lemma recs_after_longer {st : B1State k Color} (hI : B1Inv V P X st) {L : List (Piece Color)}
    (hlen : (geo st.chart).length ≤ L.length) (hal : ∀ rec ∈ st.recs, Aligned L rec.set) :
    ∀ rec ∈ st.recs, Aligned L rec.set ∧ rec.set ⊆ X.U ∧ MeasurableSet rec.set ∧
      (∀ j ∈ P.pos, rec.val j = (V j).val rec.set / P.tot j) ∧ 0 < rec.width ∧
      3 * P.eO ≤ 8 * k * (L.length : ℝ) * rec.width := by
  intro rec hrec
  obtain ⟨-, hsub, hmeas, hv, hw, hb⟩ := hI.recs rec hrec
  refine ⟨hal rec hrec, hsub, hmeas, hv, hw, hb.trans ?_⟩
  have : ((geo st.chart).length : ℝ) ≤ L.length := by exact_mod_cast hlen
  have hk : (0 : ℝ) ≤ 8 * k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hk]

/-- Granting the last waiting color all of the remaining cake keeps the invariant. -/
lemma inv_last (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color} (hI : B1Inv V P X st)
    {c : Color} (hw : st.waiting = [c]) :
    B1Inv V P X { st with chart := grantRec c (fun _ => true) st.chart, waiting := [] } := by
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  rw [hw] at hord h1
  have hcpre : c ∉ pre := by
    have := H.nodup; rw [hord] at this
    exact fun hc => (List.nodup_append.mp this).2.2 c hc c List.mem_cons_self rfl
  have hnoc : ∀ s ∈ geo st.chart, s.own ≠ some c := fun s hs hsc =>
    (hI.own s hs c hsc).2 (by rw [hw]; exact List.mem_cons_self)
  refine ⟨chartOK_grantRec c _ hI.chartOK, ?_, ?_, ?_, ?_, ?_, ?_, hI.rep, hI.cls, hI.recCount,
    ?_, hI.sep, hI.refinesRep, ?_⟩
  · show chartSet (geo (grantRec c _ st.chart)) = X.U
    rw [geo_grantRec, chartSet_map_grant, hI.cover]
  · intro l; show StepOn (geo (grantRec c _ st.chart)) (P.f l)
    rw [geo_grantRec]; exact stepOn_map_grant c _ (hI.step l)
  · intro j l; show stepSum V j _ (geo (grantRec c _ st.chart)) = _
    rw [geo_grantRec, stepSum_map_grant, ← hI.orig j l]
  · intro s hs d hd
    change s ∈ geo (grantRec c _ st.chart) at hs
    rw [geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [grantPiece, newOwn, Bool.and_true] at hd
    split_ifs at hd with hn
    · cases hd; exact ⟨by rw [hord]; simp, by simp⟩
    · exact ⟨(hI.own s₀ hs₀ d hd).1, by simp⟩
  · intro _ s hs
    change s ∈ geo (grantRec c _ st.chart) at hs
    rw [geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [grantPiece, newOwn, Bool.and_true]
    split_ifs with hn
    · simp
    · simpa using hn
  · refine ⟨pre ++ [c], by rw [hord]; simp, by simp, ?_⟩
    intro j hj d hd
    show |stepSum V j (grF d) (geo (grantRec c _ st.chart)) - X.O j d| ≤ _
    rw [geo_grantRec, sum_map_append_singleton]
    have htol : 0 ≤ P.tol j * P.tot j :=
      mul_nonneg (B1Params.tol_nonneg H j) (H.tot_pos j hj).le
    have hS : ((pre.map X.Bc).sum : ℝ) ≤ ((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ) := by
      have : (0 : ℝ) ≤ X.Bc c := Nat.cast_nonneg _
      linarith
    rw [mul_assoc]
    rcases List.mem_append.mp hd with hd | hd
    · have hdc : d ≠ c := fun h => hcpre (h ▸ hd)
      rw [stepSum_grF_after_grant_ne V j hdc]
      have := h2 j hj d hd
      rw [mul_assoc] at this
      exact b1_le_mul_of_le this hS htol
    · rw [List.mem_singleton.mp hd, stepSum_grF_after_grant_last V j P.f c,
        stepSum_grF_eq_zero j hnoc, zero_add]
      have := h1 j hj c List.mem_cons_self
      rw [mul_assoc] at this
      exact b1_le_mul_of_le this hS htol
  · show ∀ rec ∈ st.recs, Aligned (geo (grantRec c _ st.chart)) rec.set ∧ _
    rw [geo_grantRec]
    exact recs_after_longer hI (by simp)
      (fun rec hrec => aligned_map_grant c _ (hI.recs rec hrec).1)
  · show (geo (grantRec c _ st.chart)).length + pot P { st with waiting := [] } * _ ≤ _
    have := hI.len
    rw [geo_grantRec, List.length_map]
    unfold pot at this ⊢
    rw [hw] at this
    simp only [List.length_nil, zero_add, List.length_cons] at this ⊢
    nlinarith

omit [DecidableEq Color] in
lemma readers_card_le (P : B1Params k Color) (rep : Fin k → Fin k) :
    (P.readers rep).card ≤ numClasses P.pos rep + P.des.card :=
  Finset.card_union_le _ _

omit [DecidableEq Color] in
/-- Tests on the refined chart, computed from the recorded readings, are the true tests. -/
lemma tests_of_pass {L : List (RPiece k Color)}
    (hrec : ∀ s ∈ L, RecOK V s) {bs : List (ℝ → ℝ)} {p : ℝ → ℝ} {pick : ℝ → Bool}
    (hpass : P.AllPass bs p pick L) {j : Fin k} (hj : j ∈ P.pos) (b : Fin bs.length) :
    |stepSum V j (testFun (bs.get b) p pick) (geo L)| ≤ P.tol j * P.tot j := by
  have := hpass j hj b
  unfold B1Params.Passes at this
  rwa [rdSum_eq_stepSum j _ hrec] at this

/-- The representation of the selected basis on the remaining cake passes to a refinement. -/
lemma rep_on_refine {st : B1State k Color} (hI : B1Inv V P X st) {cuts : List ℝ}
    {bs : List (ℝ → ℝ)} {ψ : ℝ → ℝ} {coef : Fin bs.length → ℝ}
    (hrep : ∀ s ∈ geo st.chart, s.own = none → ∀ y ∈ s.set, ψ y = ∑ b, coef b * bs.get b y) :
    ∀ t ∈ refineGeo (geo st.chart) cuts, t.own = none →
      ψ t.lo = ∑ b, coef b * bs.get b t.lo := by
  intro t ht hto
  obtain ⟨s, hs, -, hlo, hown⟩ := refineGeo_sub cuts hI.chartOK.1 t ht
  exact hrep s hs (hown ▸ hto) t.lo hlo

/-- **A successful grant keeps the invariant** (Section B.1, lines 1424–1428): every waiting
color's intended total moves by at most `B e`, and the granted color's value is within the
accumulated error of its target. -/
lemma inv_success (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color} (hI : B1Inv V P X st)
    {c c' : Color} {rest : List Color} (hw : st.waiting = c :: c' :: rest)
    (hcap : numClasses P.pos st.rep ≤ P.cap) {out : RoundOut} {L : List (RPiece k Color)}
    (hcuts : out.cuts.length ≤
      X.ends (sel (c :: c' :: rest) (geo st.chart)).length (P.readers st.rep).card)
    (hgeo : geo L = refineGeo (geo st.chart) out.cuts) (hrec : ∀ s ∈ L, RecOK V s)
    (hpass : P.AllPass (sel (c :: c' :: rest) (geo st.chart)) (P.target (c :: c' :: rest) c)
      out.pick L) :
    B1Inv V P X { st with chart := grantRec c out.pick L, waiting := c' :: rest } ∧
      b1Cost P X { st with chart := grantRec c out.pick L, waiting := c' :: rest } +
        iterCost P X (X.Bc c) = b1Cost P X st ∧
      pot P { st with chart := grantRec c out.pick L, waiting := c' :: rest } + 1 = pot P st := by
  obtain ⟨hOK, hcov, hstep, horig, hown, htgt, hgr, hal, hlen1, hlen2⟩ := refine_facts hI hgeo hrec
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  rw [hw] at hord h1
  have hnd := H.nodup
  rw [hord] at hnd
  have hnd' := (List.nodup_append.mp hnd)
  have hcpre : c ∉ pre := fun hc => hnd'.2.2 c hc c List.mem_cons_self rfl
  have hcrest : c ∉ c' :: rest := (List.nodup_cons.mp hnd'.2.1).1
  have hnoc : ∀ s ∈ geo st.chart, s.own ≠ some c := fun s hs hsc =>
    (hI.own s hs c hsc).2 (by rw [hw]; exact List.mem_cons_self)
  obtain ⟨hlenB, hgB, hrepB⟩ := H.sel c c' rest (geo st.chart) (hw ▸ waiting_suffix hI) hI.chartOK.1 hI.step
  set bs := sel (c :: c' :: rest) (geo st.chart) with hbs
  set p := P.target (c :: c' :: rest) c with hp
  have hBc : (bs.length : ℝ) ≤ X.Bc c := by exact_mod_cast hlenB
  -- the test of any represented function is at most `Bc c · tol · tot`
  have hcomb : ∀ ψ ∈ ((fun _ : ℝ => (1 : ℝ)) ::
      (c' :: rest).map (fun j y => seqTarget (c' :: rest) (fun l => P.f l y) j)),
      ∀ j ∈ P.pos, |stepSum V j (testFun ψ p out.pick) (geo L)| ≤
        (X.Bc c : ℝ) * (P.tol j * P.tot j) := by
    intro ψ hψ j hj
    obtain ⟨coef, hcoef, hrep⟩ := hrepB ψ hψ
    have hrep' := rep_on_refine hI (cuts := out.cuts) hrep
    rw [← hgeo] at hrep'
    have := abs_test_comb_le V j (fun b => bs.get b) coef hcoef out.pick hrep'
      (fun b => tests_of_pass hrec hpass hj b)
    have htol : 0 ≤ P.tol j * P.tot j :=
      mul_nonneg (B1Params.tol_nonneg H j) (H.tot_pos j hj).le
    exact this.trans (mul_le_mul_of_nonneg_right hBc htol)
  refine ⟨⟨chartOK_grantRec c _ hOK, ?_, ?_, ?_, ?_, ?_, ?_, hI.rep, hI.cls, hI.recCount, ?_,
    hI.sep, hI.refinesRep, ?_⟩, ?_, ?_⟩
  · show chartSet (geo (grantRec c _ L)) = X.U
    rw [geo_grantRec, chartSet_map_grant, hcov]
  · intro l; show StepOn (geo (grantRec c _ L)) (P.f l)
    rw [geo_grantRec]; exact stepOn_map_grant c _ (hstep l)
  · intro j l; show stepSum V j _ (geo (grantRec c _ L)) = _
    rw [geo_grantRec, stepSum_map_grant, ← horig j l]
  · intro s hs d hd
    change s ∈ geo (grantRec c _ L) at hs
    rw [geo_grantRec] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    simp only [grantPiece, newOwn] at hd
    split_ifs at hd with hn
    · cases hd; exact ⟨by rw [hord]; simp, hcrest⟩
    · obtain ⟨h1', h2'⟩ := hown s₀ hs₀ d hd
      exact ⟨h1', fun hm => h2' (by rw [hw]; exact List.mem_cons_of_mem c hm)⟩
  · intro h; exact absurd h (List.cons_ne_nil _ _)
  · refine ⟨pre ++ [c], by rw [hord]; simp, ?_, ?_⟩
    · intro j hj d hd
      show |stepSum V j (tgtF P.f (c' :: rest) d) (geo (grantRec c _ L)) - X.O j d| ≤ _
      rw [geo_grantRec, stepSum_tgt_after_grant V j P.f H.f_nonneg hd, htgt, sum_map_append_singleton]
      have hold := h1 j hj d (List.mem_cons_of_mem c hd)
      have htest := hcomb (fun y => seqTarget (c' :: rest) (fun l => P.f l y) d)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, hd, rfl⟩)) j hj
      calc |stepSum V j (tgtF P.f (c :: c' :: rest) d) (geo st.chart) -
            stepSum V j (testFun (fun y => seqTarget (c' :: rest) (fun l => P.f l y) d)
              (fun y => seqTarget (c :: c' :: rest) (fun l => P.f l y) c) out.pick) (geo L) -
            X.O j d|
          ≤ |stepSum V j (tgtF P.f (c :: c' :: rest) d) (geo st.chart) - X.O j d| +
            |stepSum V j (testFun (fun y => seqTarget (c' :: rest) (fun l => P.f l y) d)
              (fun y => seqTarget (c :: c' :: rest) (fun l => P.f l y) c) out.pick) (geo L)| := by
            rw [show ∀ a b o : ℝ, a - b - o = (a - o) - b from fun a b o => by ring]
            exact abs_sub _ _
        _ ≤ ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j + (X.Bc c : ℝ) * (P.tol j * P.tot j) :=
            add_le_add hold htest
        _ = (((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ)) * P.tol j * P.tot j := by ring
    · intro j hj d hd
      show |stepSum V j (grF d) (geo (grantRec c _ L)) - X.O j d| ≤ _
      rw [geo_grantRec, sum_map_append_singleton]
      have htol : 0 ≤ P.tol j * P.tot j :=
        mul_nonneg (B1Params.tol_nonneg H j) (H.tot_pos j hj).le
      have hS : ((pre.map X.Bc).sum : ℝ) ≤ ((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ) := by
        have : (0 : ℝ) ≤ X.Bc c := Nat.cast_nonneg _
        linarith
      rcases List.mem_append.mp hd with hd | hd
      · have hdc : d ≠ c := fun h => hcpre (h ▸ hd)
        rw [stepSum_grF_after_grant_ne V j hdc, hgr]
        have := h2 j hj d hd
        rw [mul_assoc] at this ⊢
        exact b1_le_mul_of_le this hS htol
      · rw [List.mem_singleton.mp hd, stepSum_grF_after_grant V j P.f c (c' :: rest), hgr,
          stepSum_grF_eq_zero j hnoc, zero_add, htgt]
        have hold := h1 j hj c List.mem_cons_self
        have htest := hcomb (fun _ => 1) List.mem_cons_self j hj
        calc |stepSum V j (tgtF P.f (c :: c' :: rest) c) (geo st.chart) +
              stepSum V j (testFun (fun _ => 1)
                (fun y => seqTarget (c :: c' :: rest) (fun l => P.f l y) c) out.pick) (geo L) -
              X.O j c|
            ≤ |stepSum V j (tgtF P.f (c :: c' :: rest) c) (geo st.chart) - X.O j c| +
              |stepSum V j (testFun (fun _ => 1)
                (fun y => seqTarget (c :: c' :: rest) (fun l => P.f l y) c) out.pick) (geo L)| := by
              rw [show ∀ a b o : ℝ, a + b - o = (a - o) + b from fun a b o => by ring]
              exact abs_add_le _ _
          _ ≤ ((pre.map X.Bc).sum : ℝ) * P.tol j * P.tot j + (X.Bc c : ℝ) * (P.tol j * P.tot j) :=
              add_le_add hold htest
          _ = (((pre.map X.Bc).sum : ℝ) + (X.Bc c : ℝ)) * P.tol j * P.tot j := by ring
  · show ∀ rec ∈ st.recs, Aligned (geo (grantRec c _ L)) rec.set ∧ _
    rw [geo_grantRec]
    exact recs_after_longer hI (by simpa using hlen1)
      (fun rec hrec' => aligned_map_grant c _ (hal rec hrec'))
  · show (geo (grantRec c _ L)).length + pot P { st with waiting := c' :: rest } * _ ≤ _
    have hl := hI.len
    rw [geo_grantRec, List.length_map]
    have hE : out.cuts.length ≤ X.ends X.Bmax P.Rmax := hcuts.trans (H.ends_mono _ _ _ _
      (hlenB.trans (H.Bc_le c)) ((readers_card_le P st.rep).trans
        (by unfold B1Params.Rmax; omega)))
    unfold pot at hl ⊢
    rw [hw] at hl
    simp only [List.length_cons] at hl ⊢
    nlinarith
  · unfold b1Cost; rw [hw]; simp only [List.map_cons, List.sum_cons]; ring
  · unfold pot; rw [hw]; simp only [List.length_cons]; omega

end B1Steps

/-! ### A failed test -/

section B1Fail

variable {k : ℕ} {Color : Type} [DecidableEq Color]
variable {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
  {oracle : RoundIn k Color → RWTree k RoundOut}
  {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}

omit [DecidableEq Color] in
/-- A recorded test is a sum over chart positions. -/
lemma rdSum_eq_sum_range (j : Fin k) (F : Option Color → ℝ → ℝ) (L : List (RPiece k Color)) :
    rdSum j F L = ∑ t ∈ Finset.range L.length,
      F (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).1.own
        (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).1.lo *
      (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).2 j :=
  sum_map_eq_sum_range (fun s : RPiece k Color => F s.1.own s.1.lo * s.2 j) _ L

omit [DecidableEq Color] in
/-- A prefix reading is the value of the prefix set. -/
lemma prefVal_eq_val {L : List (RPiece k Color)} (hL : ChartOK V L) {u : ℕ} (hu : u ≤ L.length)
    (j : Fin k) :
    P.prefVal L j u = (V j).val (chartSet (geo (L.take u))) / P.tot j := by
  unfold B1Params.prefVal
  congr 1
  rw [← sum_take_eq_sum_range (fun s : RPiece k Color => s.2 j) _ L u hu]
  have hg : GeoOK (geo (L.take u)) := by
    rw [geo, List.map_take]; exact geoOK_take hL.1 u
  rw [val_chartSet V j hg]
  simp only [geo, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  exact hL.2 s (List.mem_of_mem_take hs) j

omit [DecidableEq Color] in
lemma exists_isAtomEnd_max {N : ℕ} (hN : 1 ≤ N) (h : ℕ → ℝ) (D : ℕ → ℝ) :
    ∃ u, IsAtomEnd N h u ∧ ∀ u', IsAtomEnd N h u' → |D u'| ≤ |D u| := by
  classical
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image
    ((Finset.range (N + 1)).filter (IsAtomEnd N h)) (fun u => |D u|)
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hN, le_rfl, Or.inl rfl⟩⟩
  refine ⟨u, (Finset.mem_filter.mp hu).2, fun u' hu' => hmax u' ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hu'.2.1; omega), hu'⟩

/-- **A failed test keeps the invariant and creates a new class** (Section B.1, lines
1436–1447): the failing reader is not listed, her test and her representative's differ by more than
`3 e_o / 4`, summation by parts over the logical atoms finds a prefix whose normalized readings
differ by more than `3 e_o / (8 M)`, and an empty gap of width at least that over `k` separates
them; splitting every class at its midpoint creates a class and records a separating prefix. -/
lemma inv_fail (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color} (hI : B1Inv V P X st)
    {c c' : Color} {rest : List Color} (hw : st.waiting = c :: c' :: rest)
    (hcap : numClasses P.pos st.rep ≤ P.cap) {out : RoundOut} {L : List (RPiece k Color)}
    (hcuts : out.cuts.length ≤
      X.ends (sel (c :: c' :: rest) (geo st.chart)).length (P.readers st.rep).card)
    (hacc : ∀ ρ ∈ P.readers st.rep, ∀ g ∈ sel (c :: c' :: rest) (geo st.chart),
      |stepSum V ρ (testFun g (P.target (c :: c' :: rest) c) out.pick)
        (refineGeo (geo st.chart) out.cuts)| ≤ P.eF / 4 * (V ρ).val (chartSet (geo st.chart)))
    (hgeo : geo L = refineGeo (geo st.chart) out.cuts) (hrec : ∀ s ∈ L, RecOK V s)
    (hfail : ¬ P.AllPass (sel (c :: c' :: rest) (geo st.chart)) (P.target (c :: c' :: rest) c)
      out.pick L) :
    B1Inv V P X (failStep P (sel (c :: c' :: rest) (geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) ∧
      b1Cost P X (failStep P (sel (c :: c' :: rest) (geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) + iterCost P X X.Bmax ≤ b1Cost P X st ∧
      pot P (failStep P (sel (c :: c' :: rest) (geo st.chart))
        (P.target (c :: c' :: rest) c) out.pick L st) + 1 ≤ pot P st := by
  classical
  obtain ⟨hOK, hcov, hstep, horig, hown, htgt, hgr, hal, hlen1, hlen2⟩ := refine_facts hI hgeo hrec
  obtain ⟨hlenB, hgB, -⟩ := H.sel c c' rest (geo st.chart) (hw ▸ waiting_suffix hI) hI.chartOK.1 hI.step
  set bs := sel (c :: c' :: rest) (geo st.chart) with hbs
  set p := P.target (c :: c' :: rest) c with hp
  have hex : ∃ x : Fin k × Fin bs.length, x.1 ∈ P.pos ∧ ¬ P.Passes bs p out.pick L x.1 x.2 := by
    by_contra hne
    exact hfail fun j hj b => by_contra fun hb => hne ⟨(j, b), hj, hb⟩
  have hbud : numClasses P.pos st.rep ≤ P.bud := hcap.trans (min_le_left _ _)
  -- the failing reader and basis function
  set i := (Classical.choose hex).1 with hi
  set b := (Classical.choose hex).2 with hb
  obtain ⟨hipos, hifail⟩ : i ∈ P.pos ∧ ¬ P.Passes bs p out.pick L i b := Classical.choose_spec hex
  set g := bs.get b with hg
  set r := st.rep i with hrdef
  have hrpos : r ∈ P.pos := hI.rep.mem i hipos
  have hgmem : g ∈ bs := List.get_mem bs b
  have htotU : ∀ j, (V j).val (chartSet (geo st.chart)) = P.tot j := fun j => by
    rw [hI.cover, H.tot_eq]
  have hTstep : ∀ j, rdSum j (testFun g p out.pick) L = stepSum V j (testFun g p out.pick) (geo L) :=
    fun j => rdSum_eq_stepSum j _ hrec
  have hti := H.tot_pos i hipos
  have htr := H.tot_pos r hrpos
  -- the failing reader is not listed; her representative is
  have hrd : r ∈ P.readers st.rep := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hipos)
  have hTr : |rdSum r (testFun g p out.pick) L| ≤ P.eF / 4 * P.tot r := by
    rw [hTstep, hgeo, ← htotU]; exact hacc r hrd g hgmem
  have hinot : i ∉ P.readers st.rep := by
    intro hmem
    apply hifail
    unfold B1Params.Passes
    have h1 := hacc i hmem g hgmem
    rw [← hgeo, htotU, ← hTstep] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hti.le)
    unfold B1Params.tol
    split_ifs <;> linarith [H.eF_nonneg, H.eF_le]
  have hides : i ∉ P.des := fun h => hinot (Finset.mem_union_right _ h)
  have hTi : P.eO * P.tot i < |rdSum i (testFun g p out.pick) L| := by
    have := hifail; unfold B1Params.Passes B1Params.tol at this
    rw [ite_eq_right hides] at this; exact not_le.mp this
  -- normalized tests
  set A := rdSum i (testFun g p out.pick) L / P.tot i with hA
  set B := rdSum r (testFun g p out.pick) L / P.tot r with hB
  have hAB : 3 * P.eO / 4 < |A - B| := by
    have h1 : P.eO < |A| := by
      rw [hA, abs_div, abs_of_pos hti, lt_div_iff₀ hti]; exact hTi
    have h2 : |B| ≤ P.eO / 4 := by
      rw [hB, abs_div, abs_of_pos htr, div_le_iff₀ htr]
      exact hTr.trans (mul_le_mul_of_nonneg_right (by linarith [H.eF_le]) htr.le)
    have := abs_sub_abs_le_abs_sub A B
    linarith
  -- the chart is nonempty
  set N := L.length with hN
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero h0
      have : rdSum i (testFun g p out.pick) L = 0 := by rw [hL0]; rfl
      rw [this, abs_zero] at hTi
      exact absurd hTi (not_lt.mpr (mul_nonneg H.eO_pos.le hti.le))
    · exact h0
  -- summation by parts
  set hs := hseq g p out.pick L with hhs
  set d : ℕ → ℝ := fun t =>
    (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).2 i / P.tot i -
      (L.getD t ((⟨0, 0, none⟩ : Piece Color), fun _ => 0)).2 r / P.tot r with hd
  have hsumAB : ∑ t ∈ Finset.range N, hs t * d t = A - B := by
    rw [hA, hB, rdSum_eq_sum_range, rdSum_eq_sum_range, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hhs, hseq, hd]; ring
  have hD : ∀ u, ∑ t ∈ Finset.range u, d t = P.prefVal L i u - P.prefVal L r u := by
    intro u
    simp only [hd, B1Params.prefVal]
    rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
  have hhs1 : ∀ t < N, |hs t| ≤ 1 := fun t _ =>
    abs_testFun_le (fun y => hgB g hgmem y)
      (fun y => ⟨seqTarget_nonneg (fun l => H.f_nonneg l y) _,
        seqTarget_le_one (fun l => H.f_nonneg l y) List.mem_cons_self⟩)
      out.pick _ _
  obtain ⟨u₀, hu₀1, hu₀N, hu₀e, hbound⟩ := exists_atom_prefix hN1 hs d hhs1
  rw [hsumAB, hD] at hbound
  -- the chosen atom end maximizes the prefix difference
  set Dfun : ℕ → ℝ := fun u => P.prefVal L i u - P.prefVal L r u with hDfun
  have hQ := Classical.epsilon_spec (exists_isAtomEnd_max hN1 hs Dfun)
  set u := Classical.epsilon (fun u : ℕ => IsAtomEnd N hs u ∧
    ∀ u', IsAtomEnd N hs u' → |Dfun u'| ≤ |Dfun u|) with hu
  have huN : u ≤ N := hQ.1.2.1
  have hDu : |Dfun u₀| ≤ |Dfun u| := hQ.2 u₀ ⟨hu₀1, hu₀N, hu₀e⟩
  have hM : (atomCount N hs : ℝ) ≤ N := by exact_mod_cast atomCount_le hN1 hs
  have hbig : 3 * P.eO < 8 * (N : ℝ) * |Dfun u| := by
    have h1 : |A - B| ≤ 2 * (N : ℝ) * |Dfun u| :=
      hbound.trans (mul_le_mul (by linarith) hDu (abs_nonneg _) (by positivity))
    linarith
  -- the empty gap
  set Pi := P.prefVal L i u with hPi
  set Pr := P.prefVal L r u with hPr
  set vals := P.pos.image (fun j => P.prefVal L j u) with hvals
  have hPi_mem : Pi ∈ vals := Finset.mem_image_of_mem _ hipos
  have hPr_mem : Pr ∈ vals := Finset.mem_image_of_mem _ hrpos
  have hne : Pi ≠ Pr := by
    intro h; rw [hDfun] at hbig; simp only [← hPi, ← hPr, h, sub_self, abs_zero, mul_zero] at hbig
    linarith [H.eO_pos]
  have hxy : min Pi Pr < max Pi Pr := min_lt_max.mpr hne
  have hgapex : ∃ lh : ℝ × ℝ, IsEmptyGap vals (min Pi Pr) (max Pi Pr) lh := by
    obtain ⟨lo, hi', h⟩ := pd2_exists_empty_gap vals.card vals rfl
      (min_rec' (· ∈ vals) hPi_mem hPr_mem) (max_rec' (· ∈ vals) hPi_mem hPr_mem) hxy
    exact ⟨(lo, hi'), h⟩
  have hgap := Classical.epsilon_spec hgapex
  set gap := Classical.epsilon (IsEmptyGap vals (min Pi Pr) (max Pi Pr)) with hgapdef
  obtain ⟨hlo_mem, hhi_mem, hxlo, hlohi, hhiy, hwidth, hempty⟩ := hgap
  set w := gap.2 - gap.1 with hwdef
  have hw0 : 0 < w := by rw [hwdef]; linarith
  have hcardk : (vals.card : ℝ) ≤ k := by
    have h1 : vals.card ≤ P.pos.card := Finset.card_image_le
    have h2 : P.pos.card ≤ k := by
      simpa using Finset.card_le_univ P.pos
    exact_mod_cast h1.trans h2
  have hrecw : 3 * P.eO ≤ 8 * k * (N : ℝ) * w := by
    have h1 : max Pi Pr - min Pi Pr = |Dfun u| := by
      rw [hDfun]; simp only [← hPi, ← hPr]; rw [max_sub_min_eq_abs]; exact abs_sub_comm _ _
    have h2 : ((vals.card : ℝ) - 1) * w ≤ k * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  -- sides
  set mid := (gap.1 + gap.2) / 2 with hmid
  set side : Fin k → Bool := fun j => decide (P.prefVal L j u < mid) with hside
  have hsplit : ∀ j ∈ P.pos, P.prefVal L j u ≤ gap.1 ∨ gap.2 ≤ P.prefVal L j u := by
    intro j hj
    have := hempty _ (Finset.mem_image_of_mem _ hj)
    by_contra hcon; push Not at hcon; exact this ⟨hcon.1, hcon.2⟩
  have hside_true : ∀ j ∈ P.pos, side j = true ↔ P.prefVal L j u ≤ gap.1 := by
    intro j hj
    simp only [hside, decide_eq_true_eq]
    constructor
    · intro h; rcases hsplit j hj with h' | h'
      · exact h'
      · exfalso; rw [hmid] at h; linarith
    · intro h; rw [hmid]; linarith
  have hsep_new : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, side j ≠ side j' →
      w ≤ |P.prefVal L j u - P.prefVal L j' u| := by
    intro j hj j' hj' hjj
    have hc : ∀ a ∈ P.pos, side a = false → gap.2 ≤ P.prefVal L a u := by
      intro a ha hfa
      rcases hsplit a ha with h' | h'
      · exact absurd ((hside_true a ha).mpr h') (by rw [hfa]; decide)
      · exact h'
    cases hsj : side j
    · have hj'1 : side j' = true := by
        cases hsj' : side j'
        · exact absurd (hsj.trans hsj'.symm) hjj
        · rfl
      have a1 := hc j hj hsj
      have a2 := (hside_true j' hj').mp hj'1
      rw [abs_of_nonneg (by linarith), hwdef]; linarith
    · have hj'0 : side j' = false := by
        cases hsj' : side j'
        · rfl
        · exact absurd (hsj.trans hsj'.symm) hjj
      have a1 := (hside_true j hj).mp hsj
      have a2 := hc j' hj' hj'0
      rw [abs_of_nonpos (by linarith), hwdef]; linarith
  have hside_ir : side i ≠ side r := by
    intro heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : side i = true := (hside_true i hipos).mpr (by
        have : min Pi Pr = Pi := min_eq_left hlt.le
        rw [this] at hxlo; exact hxlo)
      have h2 : side r = true := heq ▸ h1
      have h3 := (hside_true r hrpos).mp h2
      have : max Pi Pr = Pr := max_eq_right hlt.le
      rw [this] at hhiy; linarith
    · have h1 : side r = true := (hside_true r hrpos).mpr (by
        have : min Pi Pr = Pr := min_eq_right hgt.le
        rw [this] at hxlo; exact hxlo)
      have h2 : side i = true := heq.symm ▸ h1
      have h3 := (hside_true i hipos).mp h2
      have : max Pi Pr = Pi := max_eq_left hgt.le
      rw [this] at hhiy; linarith
  -- the new state
  have hfs : failStep P bs p out.pick L st =
      { chart := L, waiting := st.waiting, rep := splitRep P.pos st.rep side,
        recs := ⟨chartSet (geo (L.take u)), fun j => P.prefVal L j u, w⟩ :: st.recs } := by
    unfold failStep
    rw [dite_eq_left hex]
  rw [hfs]
  have hcls1 := numClasses_splitRep_ge hI.rep side hipos hside_ir
  have hcls2 := numClasses_splitRep_le P.pos st.rep side
  obtain ⟨pre, hord, h1, h2⟩ := hI.acc
  have hE : out.cuts.length ≤ X.ends X.Bmax P.Rmax := hcuts.trans (H.ends_mono _ _ _ _
    (hlenB.trans (H.Bc_le c)) ((readers_card_le P st.rep).trans
      (by unfold B1Params.Rmax; omega)))
  refine ⟨⟨hOK, hcov, hstep, horig, hown, fun h => absurd (hw.symm.trans h) (List.cons_ne_nil _ _),
    ?_, repOK_splitRep hI.rep side, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨pre, hord, fun j hj c hc => (htgt j _ c).symm ▸ h1 j hj c hc,
      fun j hj c hc => (hgr j c).symm ▸ h2 j hj c hc⟩
  · show numClasses P.pos (splitRep P.pos st.rep side) ≤ 2 * P.bud
    omega
  · show (_ :: st.recs).length + 1 ≤ numClasses P.pos (splitRep P.pos st.rep side)
    simp only [List.length_cons]; have := hI.recCount; omega
  · intro rec hrec'
    rcases List.mem_cons.mp hrec' with rfl | hrec'
    · have hgt : geo (L.take u) = (geo L).take u := by simp [geo, List.map_take]
      refine ⟨?_, ?_, measurableSet_chartSet _, fun j hj => prefVal_eq_val hOK huN j, hw0, ?_⟩
      · show Aligned (geo L) (chartSet (geo (L.take u)))
        rw [hgt]; exact aligned_take hOK.1 u
      · show chartSet (geo (L.take u)) ⊆ X.U
        rw [hgt, ← hcov]
        intro x hx
        simp only [chartSet, Set.mem_iUnion] at hx ⊢
        obtain ⟨t, ht, hx⟩ := hx
        exact ⟨t, List.mem_of_mem_take ht, hx⟩
      · simpa [geo] using hrecw
    · exact recs_after_longer hI hlen1 hal rec hrec'
  · intro j hj j' hj' hne'
    change splitRep P.pos st.rep side j ≠ splitRep P.pos st.rep side j' at hne'
    by_cases hrj : st.rep j = st.rep j'
    · have hsd : side j ≠ side j' := by
        intro hsd
        apply hne'
        rw [splitRep_eq, splitRep_eq P.pos st.rep side j', hrj, hsd]
      exact ⟨_, List.mem_cons_self, hsep_new j hj j' hj' hsd⟩
    · obtain ⟨rec, hrec', hrw⟩ := hI.sep j hj j' hj' hrj
      exact ⟨rec, List.mem_cons_of_mem _ hrec', hrw⟩
  · intro j hj j' hj' heq
    exact hI.refinesRep j hj j' hj' (splitRep_eq_imp hI.rep side hj hj' heq).1
  · have hl := hI.len
    unfold pot at hl ⊢
    simp only at hl ⊢
    have hp1 : P.cap + 1 - numClasses P.pos (splitRep P.pos st.rep side) + 1 ≤
        P.cap + 1 - numClasses P.pos st.rep := by omega
    nlinarith
  · unfold b1Cost
    simp only
    have hp1 : P.cap + 1 - numClasses P.pos (splitRep P.pos st.rep side) + 1 ≤
        P.cap + 1 - numClasses P.pos st.rep := by omega
    nlinarith
  · unfold pot; simp only; omega

end B1Fail

/-! ### The attempt satisfies `RWTree.Spec` -/

section B1Spec

variable {k : ℕ} {Color : Type} [DecidableEq Color]
variable {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
  {oracle : RoundIn k Color → RWTree k RoundOut}
  {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}

/-- **Section B.1 in `RWTree`.** Starting from the invariant with more fuel than the potential
`|waiting| + (budget + 1 - r)`, an attempt issues only valid queries, uses at most
`b1Cost` queries along every legal reply sequence, and ends with all colors granted, at the rank
threshold, or with the budget exceeded, keeping the invariant. Every failure strictly increases
the number `r ≤ k` of ordinary classes. -/
theorem spec_b1Loop (H : B1Hyp V P X oracle sel Adm) :
    ∀ (fuel : ℕ) (st : B1State k Color), B1Inv V P X st → pot P st < fuel →
      RWTree.Spec V (B1Post V P X) (b1Cost P X st) (b1Loop P oracle sel fuel st)
  | 0, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, st, hI, hfuel => by
      show RWTree.Spec V (B1Post V P X) (b1Cost P X st) (b1Body P oracle sel
        (b1Loop P oracle sel fuel) st st.waiting)
      match hw : st.waiting with
      | [] =>
          simp only [b1Body]
          exact RWTree.Spec.pure ⟨hI, hw⟩
      | [c] =>
          simp only [b1Body]
          exact RWTree.Spec.pure ⟨inv_last H hI hw, rfl⟩
      | c :: c' :: rest =>
          simp only [b1Body]
          split_ifs with hthr hbud
          · exact RWTree.Spec.pure ⟨hI, hthr⟩
          · exact RWTree.Spec.pure ⟨hI, hbud, not_le.mp hthr⟩
          · obtain ⟨hlenB, hgB, -⟩ := H.sel c c' rest (geo st.chart) (hw ▸ waiting_suffix hI)
              hI.chartOK.1 hI.step
            set J := c :: c' :: rest with hJ
            set bs := sel J (geo st.chart) with hbs
            have hcap : numClasses P.pos st.rep ≤ P.cap := by
              have h1 := not_lt.mp hbud
              have h2 := numClasses_le_card P.pos st.rep
              have h3 := not_le.mp hthr
              unfold B1Params.cap; omega
            have hRle : (P.readers st.rep).card ≤ P.Rmax :=
              (readers_card_le P st.rep).trans (by unfold B1Params.Rmax; omega)
            have hadm : Adm (P.readers st.rep).card :=
              H.adm _ (lt_of_le_of_lt (readers_card_le P st.rep) (not_le.mp hthr))
            have hp01 : ∀ y, 0 ≤ P.target J c y ∧ P.target J c y ≤ 1 := fun y =>
              ⟨seqTarget_nonneg (fun l => H.f_nonneg l y) _,
                seqTarget_le_one (fun l => H.f_nonneg l y) List.mem_cons_self⟩
            have hor := H.oracle ⟨st.chart, P.target J c, bs, P.readers st.rep⟩ hI.chartOK hadm
              hp01 hgB
            have hcostc : X.cost bs.length (P.readers st.rep).card +
                k * X.ends bs.length (P.readers st.rep).card ≤ iterCost P X (X.Bc c) :=
              add_le_add (H.cost_mono _ _ _ _ hlenB hRle)
                (Nat.mul_le_mul_left _ (H.ends_mono _ _ _ _ hlenB hRle))
            have hpot : pot P st = st.waiting.length + (P.cap + 1 - numClasses P.pos st.rep) := rfl
            have hcost_split : b1Cost P X st = iterCost P X (X.Bc c) +
                (((c' :: rest).map fun c => iterCost P X (X.Bc c)).sum +
                  (P.cap + 1 - numClasses P.pos st.rep) * iterCost P X X.Bmax) := by
              unfold b1Cost; rw [hw]; simp only [hJ, List.map_cons, List.sum_cons]; ring
            have hIC : iterCost P X (X.Bc c) ≤ iterCost P X X.Bmax :=
              add_le_add (H.cost_mono _ _ _ _ (H.Bc_le c) le_rfl)
                (Nat.mul_le_mul_left _ (H.ends_mono _ _ _ _ (H.Bc_le c) le_rfl))
            refine (RWTree.Spec.bind hor (q₂ := k * X.ends bs.length (P.readers st.rep).card +
                (b1Cost P X st - iterCost P X (X.Bc c))) fun out hout => ?_).mono_budget ?_
            · obtain ⟨hcuts, hacc⟩ := hout
              refine (RWTree.Spec.bind (spec_refineRec V out.cuts st.chart hI.chartOK.1
                hI.chartOK.2) (q₂ := b1Cost P X st - iterCost P X (X.Bc c))
                fun L hL => ?_).mono_budget
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcuts) _)
              obtain ⟨hgeo, hrec⟩ := hL
              split_ifs with hpass
              · obtain ⟨hI', hcost', hpot'⟩ := inv_success H hI hw hcap
                  hcuts hgeo hrec hpass
                refine (spec_b1Loop H fuel _ hI' (by omega)).mono_budget ?_
                omega
              · obtain ⟨hI', hcost', hpot'⟩ := inv_fail H hI hw hcap
                  hcuts hacc hgeo hrec hpass
                refine (spec_b1Loop H fuel _ hI' (by omega)).mono_budget ?_
                omega
            · show X.cost bs.length (P.readers st.rep).card +
                  (k * X.ends bs.length (P.readers st.rep).card +
                    (b1Cost P X st - iterCost P X (X.Bc c))) ≤ b1Cost P X st
              have : iterCost P X (X.Bc c) ≤ b1Cost P X st := by rw [hcost_split]; omega
              omega

end B1Spec

/-! ### Step sums are integrals; the outcome of a completed attempt -/

section B1Outcome

variable {k : ℕ} {Color : Type}

/-- The integral of a step function over a chart is its step sum. -/
lemma integral_eq_stepSum (V : Fin k → CakeValuation) (i : Fin k) {F : ℝ → ℝ} :
    ∀ {L : List (Piece Color)}, GeoOK L → StepOn L F →
      IntegrableOn F (chartSet L) (V i).measure ∧
        ∫ x in chartSet L, F x ∂(V i).measure = stepSum V i (fun _ y => F y) L
  | [], _, _ => by simp
  | s :: L, h, hF => by
      obtain ⟨ihI, ihE⟩ := integral_eq_stepSum V i h.tail (fun t ht => hF t (List.mem_cons_of_mem s ht))
      have heq : Set.EqOn F (fun _ => F s.lo) s.set := fun y hy => hF s List.mem_cons_self y hy
      have hsI : IntegrableOn F s.set (V i).measure :=
        (integrableOn_const (C := F s.lo) (measure_ne_top _ _)).congr_fun heq.symm s.measurableSet
      rw [chartSet_cons]
      refine ⟨hsI.union ihI, ?_⟩
      rw [setIntegral_union h.disjoint_head (measurableSet_chartSet L) hsI ihI, ihE,
        setIntegral_congr_fun s.measurableSet heq, setIntegral_const, stepSum_cons]
      simp [CakeValuation.val, smul_eq_mul, mul_comm]

variable [DecidableEq Color]
variable {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
  {oracle : RoundIn k Color → RWTree k RoundOut}
  {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}

/-- The grant of color `c` in a state. -/
def grantOf (st : B1State k Color) (c : Color) : Set ℝ := ownSet (some c) (geo st.chart)

/-- The partition persists, so there are at most `k - 1` recorded failures on the bank. -/
lemma recs_length_le {st : B1State k Color} (hI : B1Inv V P X st) : st.recs.length + 1 ≤ k := by
  have h1 := hI.recCount
  have h2 := numClasses_le_card P.pos st.rep
  have h3 : P.pos.card ≤ k := by simpa using Finset.card_le_univ P.pos
  omega

/-- **The outcome of a completed attempt** (Section B.1): the grants partition the chart `U` into
disjoint finite unions of intervals, and every positive buyer `j` values each color `c` within
`(∑_c B_c) e_j v_j(U)` of `∫_U f_c dv_j`, where `e_j` is `e_f` for designated readers and `e_o`
otherwise. -/
theorem b1_done_spec (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color}
    (hI : B1Inv V P X st) (hw : st.waiting = []) :
    (∀ c, IsCakeBundle (grantOf st c)) ∧
    (∀ c d, c ≠ d → Disjoint (grantOf st c) (grantOf st d)) ∧
    (⋃ c ∈ X.order, grantOf st c) = X.U ∧
    (∀ j ∈ P.pos, ∀ c ∈ X.order, |(V j).val (grantOf st c) - X.O j c| ≤
      ((X.order.map X.Bc).sum : ℝ) * P.tol j * (V j).val X.U) := by
  refine ⟨fun c => isCakeBundle_ownSet _ hI.chartOK.1, fun c d hcd => disjoint_ownSet hI.chartOK.1 hcd,
    ?_, ?_⟩
  · rw [← hI.cover]
    refine iUnion_ownSet_eq X.order fun s hs => ?_
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hI.doneOwned hw s hs)
    exact ⟨c, (hI.own s hs c hc).1, hc⟩
  · obtain ⟨pre, hord, -, h2⟩ := hI.acc
    rw [hw, List.append_nil] at hord
    intro j hj c hc
    have := h2 j hj c (hord ▸ hc)
    rw [stepSum_grF_eq_val V j c hI.chartOK.1, ← hord, H.tot_eq] at this
    exact this

/-- **Accuracy `η` for ordinary readers and `δ` for designated readers** (Section B.1,
lines 1427–1428): with thresholds satisfying `(∑_c B_c) e_o ≤ η` and `(∑_c B_c) e_f ≤ δ`. -/
theorem b1_done_accuracy (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color}
    (hI : B1Inv V P X st) (hw : st.waiting = []) {η δ : ℝ}
    (hη : ((X.order.map X.Bc).sum : ℝ) * P.eO ≤ η) (hδ : ((X.order.map X.Bc).sum : ℝ) * P.eF ≤ δ) :
    (∀ j ∈ P.pos, ∀ c ∈ X.order, |(V j).val (grantOf st c) - X.O j c| ≤ η * (V j).val X.U) ∧
    (∀ j ∈ P.des, ∀ c ∈ X.order, |(V j).val (grantOf st c) - X.O j c| ≤ δ * (V j).val X.U) := by
  obtain ⟨-, -, -, hacc⟩ := b1_done_spec H hI hw
  have hU : ∀ j, 0 ≤ (V j).val X.U := fun j => (V j).val_nonneg _
  refine ⟨fun j hj c hc => (hacc j hj c hc).trans ?_, fun j hj c hc => (hacc j (H.des_sub hj) c hc).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (hU j)
    unfold B1Params.tol; split_ifs
    · exact (mul_le_mul_of_nonneg_left H.eF_le (Nat.cast_nonneg _)).trans hη
    · exact hη
  · refine mul_le_mul_of_nonneg_right ?_ (hU j)
    unfold B1Params.tol; rw [ite_eq_left hj]; exact hδ

/-- **The initial state of an attempt** satisfies the invariant: the whole chart `U` is
remaining, the rates sum to one, and the intended totals are `∫_U f_c dv_j`. The representative map
and the separating prefixes may come from earlier attempts on the same bank. -/
theorem b1Inv_init {chart : List (RPiece k Color)}
    (hOK : ChartOK V chart) (hnone : ∀ s ∈ geo chart, s.own = none)
    (hU : chartSet (geo chart) = X.U) (hstep : ∀ l, StepOn (geo chart) (P.f l))
    (hsum : ∀ s ∈ geo chart, (X.order.map fun l => P.f l s.lo).sum = 1)
    (hO : ∀ j l, X.O j l = ∫ x in X.U, P.f l x ∂(V j).measure)
    {rep : Fin k → Fin k} (hrep : RepOK P.pos rep) (hbud : numClasses P.pos rep ≤ P.bud)
    {recs : List (PrefixRec k)} (hrecCount : recs.length + 1 ≤ numClasses P.pos rep)
    (hrecs : ∀ rec ∈ recs, Aligned (geo chart) rec.set ∧ rec.set ⊆ X.U ∧ MeasurableSet rec.set ∧
      (∀ j ∈ P.pos, rec.val j = (V j).val rec.set / P.tot j) ∧ 0 < rec.width ∧
      3 * P.eO ≤ 8 * k * ((geo chart).length : ℝ) * rec.width)
    (hsep : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, rep j ≠ rep j' →
      ∃ rec ∈ recs, rec.width ≤ |rec.val j - rec.val j'|)
    (hrep₀ : ∀ j ∈ P.pos, ∀ j' ∈ P.pos, rep j = rep j' → X.rep₀ j = X.rep₀ j')
    (hN : (geo chart).length + (X.order.length + (P.cap + 1 - numClasses P.pos rep)) *
      X.ends X.Bmax P.Rmax ≤ X.Nmax)
    (hne : X.order ≠ []) :
    B1Inv V P X ⟨chart, X.order, rep, recs⟩ := by
  have horig : ∀ j l, stepSum V j (fun _ y => P.f l y) (geo chart) = X.O j l := by
    intro j l
    rw [hO, ← hU, (integral_eq_stepSum V j hOK.1 (hstep l)).2]
  refine ⟨hOK, hU, hstep, horig, fun s hs c hc => by simp [hnone s hs] at hc,
    fun h => absurd h hne, ⟨[], by simp, ?_, by simp⟩, hrep,
    (by show numClasses P.pos rep ≤ 2 * P.bud; omega), hrecCount, hrecs, hsep, hrep₀, hN⟩
  intro j _ c _
  have : stepSum V j (tgtF P.f X.order c) (geo chart) = X.O j c := by
    rw [← horig j c]
    refine stepSum_congr V j fun s hs => ?_
    simp only [tgtF, hnone s hs, Option.isNone_none, ↓reduceIte, seqTarget, hsum s hs, one_ne_zero,
      div_one]
  simp [this]

/-- **The attempt in `RWTree`, from its initial state**: it uses at most
`∑_c iterCost(B_c) + (budget + 1 - r) iterCost(B_max)` queries. -/
theorem spec_b1Attempt (H : B1Hyp V P X oracle sel Adm) {st : B1State k Color}
    (hI : B1Inv V P X st) :
    RWTree.Spec V (B1Post V P X) (b1Cost P X st) (b1Loop P oracle sel (pot P st + 1) st) :=
  spec_b1Loop H _ st hI (Nat.lt_succ_self _)

end B1Outcome

/-! ### The basis of the sequential tests (Section B.1, lines 1416–1423) -/

section CramerSelector

variable {Color : Type}

/-- The remaining pieces of a chart, the rows of the basis selection. -/
def pdC_rem (L : List (Piece Color)) : List (Piece Color) := L.filter fun s => s.own.isNone

/-- The functions to be represented while the colors of `cs` wait: the constant `1` (column
`none`) and the targets `φ_j = f_j / F_{cs}` (column `some t` for `j = cs[t]`). -/
noncomputable def cramerCol (f : Color → ℝ → ℝ) (cs : List Color) :
    Option (Fin cs.length) → ℝ → ℝ
  | none => fun _ => 1
  | some t => fun y => seqTarget cs (fun l => f l y) (cs.get t)

/-- The matrix of these functions on the remaining pieces: one row per remaining piece, evaluated
at its left end (Section B.1, line 1417). -/
noncomputable def cramerMat (f : Color → ℝ → ℝ) (cs : List Color) (L : List (Piece Color)) :
    Fin (pdC_rem L).length → Option (Fin cs.length) → ℝ :=
  fun i j => cramerCol f cs j ((pdC_rem L).get i).lo

/-- The selected columns: a set of columns maximizing the absolute determinant, so that every
column is a combination of them with coefficients of magnitude at most one (Cramer's rule,
`exists_bounded_coeff_basis`). -/
noncomputable def cramerCols (f : Color → ℝ → ℝ) (cs : List Color) (L : List (Piece Color)) :
    Finset (Option (Fin cs.length)) :=
  Classical.choose (exists_bounded_coeff_basis (cramerMat f cs L) le_rfl)

/-- The coefficients of the columns in the selected ones. -/
noncomputable def cramerCoef (f : Color → ℝ → ℝ) (cs : List Color) (L : List (Piece Color)) :
    Option (Fin cs.length) → Option (Fin cs.length) → ℝ :=
  Classical.choose (Classical.choose_spec (exists_bounded_coeff_basis (cramerMat f cs L) le_rfl))

lemma pdC_cramer_spec (f : Color → ℝ → ℝ) (cs : List Color) (L : List (Piece Color)) :
    (cramerCols f cs L).card ≤ Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : Option (Fin cs.length) => fun i => cramerMat f cs L i j)) ∧
      (∀ j l, |cramerCoef f cs L j l| ≤ 1) ∧
      ∀ j i, cramerMat f cs L i j =
        ∑ l ∈ cramerCols f cs L, cramerCoef f cs L j l * cramerMat f cs L i l :=
  Classical.choose_spec (Classical.choose_spec (exists_bounded_coeff_basis (cramerMat f cs L) le_rfl))

/-- **The basis selector of Section B.1** (lines 1416–1420): for the step granting `c` while
`c :: c' :: rest` wait, the selected columns among the constant `1` and the targets `φ_j`
(`j ∈ c' :: rest`) on the remaining pieces. -/
noncomputable def cramerSel (f : Color → ℝ → ℝ) : List Color → List (Piece Color) → List (ℝ → ℝ)
  | _ :: c' :: rest, L => (cramerCols f (c' :: rest) L).toList.map (cramerCol f (c' :: rest))
  | _, _ => []

/-- The columns are step functions on a chart where all rates are. -/
lemma pdC_cramerCol_step {f : Color → ℝ → ℝ} {L : List (Piece Color)} (hf : ∀ l, StepOn L (f l))
    (cs : List Color) (j : Option (Fin cs.length)) : StepOn L (cramerCol f cs j) := by
  intro s hs y hy
  cases j with
  | none => rfl
  | some t =>
      have : (fun l => f l y) = fun l => f l s.lo := funext fun l => hf l s hs y hy
      simp only [cramerCol, this]

lemma pdC_abs_cramerCol_le {f : Color → ℝ → ℝ} (hf : ∀ l y, 0 ≤ f l y) (cs : List Color)
    (j : Option (Fin cs.length)) (y : ℝ) : |cramerCol f cs j y| ≤ 1 := by
  cases j with
  | none => simp [cramerCol]
  | some t =>
      simp only [cramerCol]
      rw [abs_of_nonneg (seqTarget_nonneg (fun l => hf l y) _)]
      exact seqTarget_le_one (fun l => hf l y) (List.get_mem cs t)

lemma pdC_sum_get_map {α : Type} (l : List α) (col : α → ℝ → ℝ) (w : α → ℝ) (y : ℝ) :
    ∑ b : Fin (l.map col).length, w (l.get (Fin.cast (List.length_map col) b)) *
        (l.map col).get b y = (l.map fun a => w a * col a y).sum := by
  have h1 : ∀ b : Fin (l.map col).length,
      (l.map col).get b = col (l.get (Fin.cast (List.length_map col) b)) := by
    intro b; simp [List.get_eq_getElem]
  simp only [h1]
  rw [← Fin.sum_univ_fun_getElem l (fun a => w a * col a y)]
  exact Fintype.sum_equiv (finCongr (List.length_map col)) _ _ fun b => by
    simp [List.get_eq_getElem]

/-- **The selected basis meets the contract of the loop** (Section B.1, lines 1416–1420): if the
constant and the targets span at most `Bc c` dimensions on the remaining pieces, at most `Bc c`
functions are selected, each of absolute value at most one, and the constant and every target are
combinations of them with coefficients in `[-1, 1]` on the whole remaining cake (the columns are
step functions on the chart). -/
theorem selOK_cramerSel {f : Color → ℝ → ℝ} (hf : ∀ l y, 0 ≤ f l y) {Bc : Color → ℕ}
    (hdim : ∀ (c c' : Color) (rest : List Color) (L : List (Piece Color)), GeoOK L →
      (∀ l, StepOn L (f l)) →
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Option (Fin (c' :: rest).length) =>
        fun i => cramerMat f (c' :: rest) L i j)) ≤ Bc c) :
    SelOK f (cramerSel f) Bc := by
  intro c c' rest L hL hstep
  set cs := c' :: rest with hcs
  obtain ⟨hcard, hcoef, hrep⟩ := pdC_cramer_spec f cs L
  refine ⟨?_, ?_, ?_⟩
  · show ((cramerCols f cs L).toList.map (cramerCol f cs)).length ≤ Bc c
    rw [List.length_map, Finset.length_toList]
    exact hcard.trans (hdim c c' rest L hL hstep)
  · intro g hg y
    change g ∈ (cramerCols f cs L).toList.map (cramerCol f cs) at hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact pdC_abs_cramerCol_le hf cs j y
  · intro ψ hψ
    -- every function to represent is a column
    obtain ⟨j₀, rfl⟩ : ∃ j₀, ψ = cramerCol f cs j₀ := by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact ⟨none, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
        obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hj
        exact ⟨some t, rfl⟩
    set K := cramerCols f cs L with hK
    set lst := K.toList with hlst
    refine ⟨fun b => cramerCoef f cs L j₀ (lst.get (Fin.cast (List.length_map _) b)),
      fun b => hcoef _ _, ?_⟩
    intro s hs hsn y hy
    change cramerCol f cs j₀ y = ∑ b : Fin (lst.map (cramerCol f cs)).length,
      cramerCoef f cs L j₀ (lst.get (Fin.cast (List.length_map _) b)) *
        (lst.map (cramerCol f cs)).get b y
    rw [pdC_sum_get_map lst (cramerCol f cs) (cramerCoef f cs L j₀) y, Finset.sum_map_toList]
    have hsrem : s ∈ pdC_rem L := List.mem_filter.mpr ⟨hs, by simp [hsn]⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hsrem
    have hcolstep : ∀ j, cramerCol f cs j y = cramerCol f cs j s.lo := fun j =>
      pdC_cramerCol_step hstep cs j s hs y hy
    have := hrep j₀ i
    simp only [cramerMat, hi] at this
    rw [hcolstep, this]
    exact Finset.sum_congr rfl fun l _ => by rw [hcolstep]

/-- **The constant and the targets span at most `d₀ + h + 2` dimensions on the remaining pieces**
(Section B.1, lines 1420–1423), for a waiting list `cs` containing `h` distinct exceptional
colors: off the zero set of the common denominator `F = ∑_{l ∈ cs} f_l` a target is `f_j / F`, and
division by `F` preserves the dimension `d₀` of the non-exceptional rates; on the zero set every
target is the constant `1 / |cs|`; so the zero-set indicator and the constant add at most two. -/
lemma pdC_finrank_cramer_le [DecidableEq Color] {f : Color → ℝ → ℝ} (Exc : Finset Color)
    {d₀ : ℕ} (w : Fin d₀ → ℝ → ℝ)
    (hw : ∀ l, l ∉ Exc → ∃ a : Fin d₀ → ℝ, ∀ y, f l y = ∑ t, a t * w t y)
    (cs : List Color) (L : List (Piece Color)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Option (Fin cs.length) =>
      fun i => cramerMat f cs L i j)) ≤ d₀ + (cs.toFinset ∩ Exc).card + 2 := by
  classical
  set n := (pdC_rem L).length
  let lo : Fin n → ℝ := fun i => ((pdC_rem L).get i).lo
  let F : Fin n → ℝ := fun i => (cs.map fun l => f l (lo i)).sum
  let scalePos : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i => if F i = 0 then 0 else u i / F i
      map_add' := fun u v => by
        ext i; by_cases hF : F i = 0 <;> simp [hF, add_div]
      map_smul' := fun a u => by
        ext i; by_cases hF : F i = 0 <;> simp [hF, mul_div_assoc] }
  let constOne : Fin n → ℝ := fun _ => 1
  let indZero : Fin n → ℝ := fun i => if F i = 0 then 1 else 0
  let fR : Color → Fin n → ℝ := fun l i => f l (lo i)
  let wR : Fin d₀ → Fin n → ℝ := fun t i => w t (lo i)
  let G_base : Finset (Fin n → ℝ) := {constOne, indZero}
  let G_W : Finset (Fin n → ℝ) := Finset.univ.image fun t => scalePos (wR t)
  let G_exc : Finset (Fin n → ℝ) := (cs.toFinset ∩ Exc).image fun j => scalePos (fR j)
  let G_all : Finset (Fin n → ℝ) := (G_base ∪ G_W) ∪ G_exc
  have hsub : Submodule.span ℝ (Set.range fun j : Option (Fin cs.length) =>
      fun i => cramerMat f cs L i j) ≤ Submodule.span ℝ (G_all : Set (Fin n → ℝ)) := by
    rw [Submodule.span_le]
    rintro g ⟨j, rfl⟩
    cases j with
    | none =>
        refine Submodule.subset_span ?_
        change constOne ∈ (G_all : Set (Fin n → ℝ))
        simp [G_all, G_base]
    | some t =>
        have hdecomp : (fun i => cramerMat f cs L i (some t)) =
            (1 / (cs.length : ℝ)) • indZero + scalePos (fR (cs.get t)) := by
          ext i
          simp only [cramerMat, cramerCol, seqTarget, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            indZero, scalePos, F, lo, fR, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> simp
        change (fun i => cramerMat f cs L i (some t)) ∈ Submodule.span ℝ (G_all : Set (Fin n → ℝ))
        rw [hdecomp]
        refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G_all, G_base])))
          ?_
        by_cases hjE : cs.get t ∈ Exc
        · refine Submodule.subset_span ?_
          have hmem : scalePos (fR (cs.get t)) ∈ G_exc :=
            Finset.mem_image.mpr ⟨cs.get t, Finset.mem_inter.mpr
              ⟨List.mem_toFinset.mpr (List.get_mem cs t), hjE⟩, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_right _ hmem)
        · obtain ⟨a, ha⟩ := hw _ hjE
          have hfR : fR (cs.get t) = ∑ s, a s • wR s := by
            ext i
            simp only [fR, wR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact ha _
          rw [hfR, map_sum]
          refine Submodule.sum_mem _ fun s _ => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          have hmem : scalePos (wR s) ∈ G_W := Finset.mem_image_of_mem _ (Finset.mem_univ s)
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have hcard : G_all.card ≤ d₀ + (cs.toFinset ∩ Exc).card + 2 := by
    change ((G_base ∪ G_W) ∪ G_exc).card ≤ _
    have hc1 : G_base.card ≤ 2 := Finset.card_le_two
    have hc2 : G_W.card ≤ d₀ := Finset.card_image_le.trans (by simp)
    have hc3 : G_exc.card ≤ (cs.toFinset ∩ Exc).card := Finset.card_image_le
    have := Finset.card_union_le (G_base ∪ G_W) G_exc
    have := Finset.card_union_le G_base G_W
    omega
  exact (Submodule.finrank_mono hsub).trans ((pd2_finrank_span_finset_le G_all).trans hcard)

/-- **The selector with the dimension bound of Section B.1** (lines 1420–1423): if every
non-exceptional rate is a combination of `d₀` fixed functions and `Exc` lists the `h` exceptional
colors, the selector meets the contract of the loop with `B_c = d₀ + h + 2`. -/
theorem selOK_cramerSel_of_dim [DecidableEq Color] {f : Color → ℝ → ℝ} (hf : ∀ l y, 0 ≤ f l y)
    (Exc : Finset Color) {d₀ : ℕ} (w : Fin d₀ → ℝ → ℝ)
    (hw : ∀ l, l ∉ Exc → ∃ a : Fin d₀ → ℝ, ∀ y, f l y = ∑ t, a t * w t y) :
    SelOK f (cramerSel f) (fun _ => d₀ + Exc.card + 2) :=
  selOK_cramerSel hf fun _ c' rest L _ _ =>
    (pdC_finrank_cramer_le Exc w hw (c' :: rest) L).trans
      (by have := Finset.card_le_card (Finset.inter_subset_right (s₁ := (c' :: rest).toFinset)
            (s₂ := Exc)); omega)

/-- **At most `d₀ + 2` basis functions after the exceptional colors** (line 1423): the selector
picks at most `d₀ + h' + 2` functions when `h'` exceptional colors still wait, in particular
`d₀ + 2` once all exceptional colors have been granted. -/
theorem cramerSel_length_le_of_dim [DecidableEq Color] {f : Color → ℝ → ℝ}
    (Exc : Finset Color) {d₀ : ℕ} (w : Fin d₀ → ℝ → ℝ)
    (hw : ∀ l, l ∉ Exc → ∃ a : Fin d₀ → ℝ, ∀ y, f l y = ∑ t, a t * w t y)
    (c c' : Color) (rest : List Color) (L : List (Piece Color)) :
    (cramerSel f (c :: c' :: rest) L).length ≤ d₀ + ((c' :: rest).toFinset ∩ Exc).card + 2 := by
  show ((cramerCols f (c' :: rest) L).toList.map (cramerCol f (c' :: rest))).length ≤ _
  rw [List.length_map, Finset.length_toList]
  exact (pdC_cramer_spec f (c' :: rest) L).1.trans (pdC_finrank_cramer_le Exc w hw (c' :: rest) L)

end CramerSelector

/-- An order lists the exceptional colors first. -/
def ExcFirst {Color : Type} (Exc : Finset Color) (order : List Color) : Prop :=
  ∃ l₁ l₂, order = l₁ ++ l₂ ∧ (∀ c ∈ l₁, c ∈ Exc) ∧ ∀ c ∈ l₂, c ∉ Exc

lemma pdC_tail_not_exc {Color : Type} {Exc : Finset Color} {order : List Color}
    (h : ExcFirst Exc order) {c : Color} {tl : List Color} (hsuf : (c :: tl) <:+ order)
    (hc : c ∉ Exc) : ∀ d ∈ tl, d ∉ Exc := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h
  obtain ⟨t, ht⟩ := hsuf
  rcases List.append_eq_append_iff.mp ht with ⟨a', rfl, h'⟩ | ⟨c', rfl, h'⟩
  · cases a' with
    | nil =>
        simp only [List.nil_append] at h'
        subst h'
        exact fun d hd => h₂ d (List.mem_cons_of_mem _ hd)
    | cons a a'' =>
        simp only [List.cons_append, List.cons.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        exact absurd (h₁ c (List.mem_append_right _ List.mem_cons_self)) hc
  · subst h'
    exact fun d hd => h₂ d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))

/-- **The selector with the paper's per-step sizes** (Section B.1, lines 1416–1423): with the
exceptional colors processed first, the basis has at most `d₀ + h + 2` functions while an
exceptional color is granted and at most `d₀ + 2` afterwards. -/
theorem selOKOn_cramerSel_of_dim {Color : Type} [DecidableEq Color] {f : Color → ℝ → ℝ}
    (hf : ∀ l y, 0 ≤ f l y) (Exc : Finset Color) {d₀ : ℕ} (w : Fin d₀ → ℝ → ℝ)
    (hw : ∀ l, l ∉ Exc → ∃ a : Fin d₀ → ℝ, ∀ y, f l y = ∑ t, a t * w t y)
    {order : List Color} (hord : ExcFirst Exc order) :
    SelOKOn order f (cramerSel f) (fun c => if c ∈ Exc then d₀ + Exc.card + 2 else d₀ + 2) := by
  intro c c' rest L hsuf hL hstep
  obtain ⟨-, hg, hrep⟩ := selOK_cramerSel_of_dim hf Exc w hw c c' rest L hL hstep
  refine ⟨?_, hg, hrep⟩
  have hlen := cramerSel_length_le_of_dim Exc w hw c c' rest L
  dsimp only
  split_ifs with hc
  · have := Finset.card_le_card (Finset.inter_subset_right (s₁ := (c' :: rest).toFinset) (s₂ := Exc))
    omega
  · have h0 : ((c' :: rest).toFinset ∩ Exc).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_inter.mp hd
      exact pdC_tail_not_exc hord hsuf hc d (List.mem_toFinset.mp hd1) hd2
    omega

/-! ## Query counts that depend on the outcome -/

section SpecN

variable {n : ℕ} (V : Fin n → CakeValuation)

/-- `SpecN V P t`: the subroutine `t` issues only valid queries and, along every legal reply
sequence (every legal cut point included), terminates with a value `x` such that `P x m` holds,
where `m` is the number of queries it used. This refines `RWTree.Spec`, whose budget is the same
for every outcome; Section B.5 charges a division by quantities known only at its end. -/
inductive SpecN {α : Type} : (α → ℕ → Prop) → RWTree n α → Prop
  | pure {P : α → ℕ → Prop} {x : α} : P x 0 → SpecN P (.pure x)
  | eval {P : α → ℕ → Prop} {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ b → b ≤ 1 →
      SpecN (fun x m => P x (m + 1)) (k ((V i).val (Set.Icc a b))) →
      SpecN P (.eval i a b k)
  | cut {P : α → ℕ → Prop} {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      0 ≤ a → a ≤ 1 → 0 ≤ t → t ≤ (V i).val (Set.Icc a 1) →
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t →
        SpecN (fun x m => P x (m + 1)) (k b)) →
      SpecN P (.cut i a t k)

variable {V}

lemma SpecN.mono {α : Type} {P Q : α → ℕ → Prop} (h : ∀ x m, P x m → Q x m) {t : RWTree n α}
    (hs : SpecN V P t) : SpecN V Q t := by
  induction hs generalizing Q with
  | pure hp => exact .pure (h _ _ hp)
  | eval ha hab hb _ ih => exact .eval ha hab hb (ih fun x m hx => h x (m + 1) hx)
  | cut ha ha1 ht ht1 _ ih =>
      exact .cut ha ha1 ht ht1 (fun b h1 h2 h3 => ih b h1 h2 h3 (fun x m hx => h x (m + 1) hx))

/-- Every `SpecN` subroutine has at least one legal halting run. -/
lemma SpecN.exists {α : Type} {P : α → ℕ → Prop} {t : RWTree n α} (hs : SpecN V P t) :
    ∃ x m, P x m := by
  induction hs with
  | pure hp => exact ⟨_, 0, hp⟩
  | eval _ _ _ _ ih => obtain ⟨x, m, h⟩ := ih; exact ⟨x, m + 1, h⟩
  | @cut P i a t k ha ha1 ht ht1 _ ih =>
      obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha ha1 ht ht1
      obtain ⟨x, m, h⟩ := ih b hab hb1 hval
      exact ⟨x, m + 1, h⟩

/-- A uniform budget gives an outcome-dependent one. -/
lemma SpecN.of_spec {α : Type} {post : α → Prop} {q : ℕ} {t : RWTree n α}
    (hs : RWTree.Spec V post q t) : SpecN V (fun x m => post x ∧ m ≤ q) t := by
  induction hs with
  | pure hp => exact .pure ⟨hp, Nat.zero_le _⟩
  | eval ha hab hb _ ih => exact .eval ha hab hb (ih.mono fun x m h => ⟨h.1, by omega⟩)
  | cut ha ha1 ht ht1 _ ih =>
      exact .cut ha ha1 ht ht1 (fun b h1 h2 h3 => (ih b h1 h2 h3).mono (fun x m h => ⟨h.1, by omega⟩))

/-- An outcome-dependent budget bounded uniformly gives `RWTree.Spec`. -/
lemma SpecN.to_spec {α : Type} {P : α → ℕ → Prop} {t : RWTree n α} (hs : SpecN V P t) :
    ∀ {post : α → Prop} {q : ℕ}, (∀ x m, P x m → post x ∧ m ≤ q) → RWTree.Spec V post q t := by
  induction hs with
  | pure hp => intro post q h; exact .pure (h _ _ hp).1
  | @eval P i a b k ha hab hb hk ih =>
      intro post q h
      obtain ⟨x, m, hx⟩ := hk.exists
      have hq : 1 ≤ q := by have := (h x (m + 1) hx).2; omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact .eval ha hab hb (ih fun x m hxm => ⟨(h x (m + 1) hxm).1, by have := (h x (m + 1) hxm).2; omega⟩)
  | @cut P i a t k ha ha1 ht ht1 hk ih =>
      intro post q h
      obtain ⟨b, ⟨hab, hb1⟩, hval⟩ := (V i).exists_cut_point ha ha1 ht ht1
      obtain ⟨x, m, hx⟩ := (hk b hab hb1 hval).exists
      have hq : 1 ≤ q := by have := (h x (m + 1) hx).2; omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact .cut ha ha1 ht ht1 fun b h1 h2 h3 =>
        ih b h1 h2 h3 fun x m hxm => ⟨(h x (m + 1) hxm).1, by have := (h x (m + 1) hxm).2; omega⟩

/-- Sequential composition: query counts add. -/
lemma SpecN.bind {α β : Type} {P₁ : α → ℕ → Prop} {P₂ : β → ℕ → Prop} {t₁ : RWTree n α}
    {t₂ : α → RWTree n β} (h₁ : SpecN V P₁ t₁)
    (h₂ : ∀ x m₁, P₁ x m₁ → SpecN V (fun y m₂ => P₂ y (m₁ + m₂)) (t₂ x)) :
    SpecN V P₂ (t₁.bind t₂) := by
  induction h₁ generalizing P₂ with
  | pure hp => exact (h₂ _ 0 hp).mono fun y m h => by simpa using h
  | eval ha hab hb _ ih =>
      exact .eval ha hab hb (ih fun x m₁ hx => (h₂ x (m₁ + 1) hx).mono fun y m₂ h => by
        rwa [Nat.add_right_comm] at h)
  | cut ha ha1 ht ht1 _ ih =>
      exact .cut ha ha1 ht ht1 fun b h1 h2 h3 =>
        ih b h1 h2 h3 fun x m₁ hx => (h₂ x (m₁ + 1) hx).mono fun y m₂ h => by
          rwa [Nat.add_right_comm] at h

end SpecN

/-! ## Section B.4: the budget-doubling controller -/

section DivisionData

variable {k : ℕ} {Base : Type}

/-- The colors of a division: base colors (titles, banks, crop refunds) and the `2p` option
copies, `(true, a)` for the `X` copies and `(false, a)` for the `Y` copies. -/
abbrev DColor (Base : Type) (p : ℕ) := Base ⊕ (Bool × Fin p)

/-- The fixed data of a division (Section B.4): the positive buyers, a largest positive part `C`,
the base colors in processing order (crop refunds first), the base rates of a first attempt and
after setting aside the options, the option rate `Λ`, the recorded totals `v_j(U)`, the test
thresholds, the rank threshold `⌈k^{0.95}⌉`, the grid size `P₀^6` and the separation `d`. -/
structure DivData (k : ℕ) (Base : Type) where
  pos : Finset (Fin k)
  C : Finset (Fin k)
  ordB : List Base
  f₀ : Base → ℝ → ℝ
  f₁ : Base → ℝ → ℝ
  Λ : ℝ
  tot : Fin k → ℝ
  eO : ℝ
  eF : ℝ
  thr : ℕ
  G : ℕ
  d : ℝ

namespace DivData

variable (D : DivData k Base)

/-- `s = k - |C|`, the buyers outside the largest positive part. -/
def s : ℕ := k - D.C.card

/-- The number `p` of positive buyers. -/
def p : ℕ := D.pos.card

/-- The option copies, `X` copies first. -/
def optList : List (Bool × Fin D.p) :=
  (List.finRange D.p).map (fun a => (true, a)) ++ (List.finRange D.p).map (fun a => (false, a))

/-- The option rates `Λ (1 + (Q - c₀)/4)` for `X` and `Λ (1 - (Q - c₀)/4)` for `Y`
(Section B.4, lines 1780–1781). -/
noncomputable def optRate (Q : ℝ → ℝ) (c₀ : ℝ) (x : Bool) (y : ℝ) : ℝ :=
  D.Λ * (1 + (if x then 1 else -1) * (Q y - c₀) / 4)

/-- The rates of an attempt: base rates alone on a first attempt, base rates after the option
reserve together with the options after a restart. -/
noncomputable def rates : Option ((ℝ → ℝ) × ℝ) → DColor Base D.p → ℝ → ℝ
  | none, .inl b => D.f₀ b
  | none, .inr _ => fun _ => 0
  | some _, .inl b => D.f₁ b
  | some (Q, c₀), .inr (x, _) => D.optRate Q c₀ x

/-- The processing order: crop refunds and other base colors, then the options. -/
def order : Option ((ℝ → ℝ) × ℝ) → List (DColor Base D.p)
  | none => D.ordB.map .inl
  | some _ => D.ordB.map .inl ++ D.optList.map .inr

end DivData

end DivisionData

section DivisionRates

variable {k : ℕ} {Base : Type} (D : DivData k Base)

namespace DivData

lemma optRate_nonneg {Q : ℝ → ℝ} {c₀ : ℝ} (hΛ : 0 ≤ D.Λ) (hQ : ∀ y, Q y ∈ Icc (0 : ℝ) 1)
    (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) (x : Bool) (y : ℝ) : 0 ≤ D.optRate Q c₀ x y := by
  unfold optRate
  have h1 := hQ y
  refine mul_nonneg hΛ ?_
  cases x <;> simp <;> linarith [h1.1, h1.2, hc₀.1, hc₀.2]

/-- The two option rates add up to `2Λ` (they "add to a constant", line 1772). -/
lemma optRate_add (Q : ℝ → ℝ) (c₀ y : ℝ) : D.optRate Q c₀ true y + D.optRate Q c₀ false y = 2 * D.Λ := by
  unfold optRate; simp; ring

lemma optList_nodup : D.optList.Nodup := by
  unfold optList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun a b h => by simpa using h),
    (List.nodup_finRange _).map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb hab
  simp only [List.mem_map] at ha hb
  obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, rfl⟩ := hb
  simp at hab

lemma order_nodup (hB : D.ordB.Nodup) (opt : Option ((ℝ → ℝ) × ℝ)) : (D.order opt).Nodup := by
  have h1 : (D.ordB.map (Sum.inl : Base → DColor Base D.p)).Nodup :=
    hB.map Sum.inl_injective
  cases opt with
  | none => exact h1
  | some _ =>
      unfold order
      rw [List.nodup_append]
      refine ⟨h1, D.optList_nodup.map Sum.inr_injective, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, rfl⟩ := hb
      simp at hab

lemma sum_optList (F : Bool × Fin D.p → ℝ) :
    (D.optList.map F).sum = ∑ a : Fin D.p, (F (true, a) + F (false, a)) := by
  unfold optList
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, Finset.sum_add_distrib]
  congr 1

/-- The rates of every attempt sum to one: `∑ f₀ = 1`, and `∑ f₁ + 2pΛ = 1` after the option
reserve (Section B.4, lines 1781–1782). -/
lemma sum_rates {y : ℝ} (h₀ : (D.ordB.map fun b => D.f₀ b y).sum = 1)
    (h₁ : (D.ordB.map fun b => D.f₁ b y).sum + 2 * D.p * D.Λ = 1) (opt : Option ((ℝ → ℝ) × ℝ)) :
    ((D.order opt).map fun c => D.rates opt c y).sum = 1 := by
  cases opt with
  | none => simpa [order, rates, List.map_map, Function.comp_def] using h₀
  | some qc =>
      obtain ⟨Q, c₀⟩ := qc
      simp only [order, List.map_append, List.map_map, List.sum_append]
      have hopt : (D.optList.map ((fun c => D.rates (some (Q, c₀)) c y) ∘ Sum.inr)).sum =
          2 * D.p * D.Λ := by
        rw [sum_optList]
        simp only [Function.comp_apply, rates, optRate_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hopt]
      simpa [rates, Function.comp_def] using h₁

lemma rates_nonneg (h₀ : ∀ b y, 0 ≤ D.f₀ b y) (h₁ : ∀ b y, 0 ≤ D.f₁ b y) (hΛ : 0 ≤ D.Λ)
    {opt : Option ((ℝ → ℝ) × ℝ)}
    (hopt : ∀ Q c₀, opt = some (Q, c₀) → (∀ y, Q y ∈ Icc (0 : ℝ) 1) ∧ c₀ ∈ Icc (0 : ℝ) 1) :
    ∀ c y, 0 ≤ D.rates opt c y := by
  intro c y
  cases opt with
  | none => cases c with
    | inl b => exact h₀ b y
    | inr _ => exact le_rfl
  | some qc =>
      obtain ⟨Q, c₀⟩ := qc
      obtain ⟨hQ, hc⟩ := hopt Q c₀ rfl
      cases c with
      | inl b => exact h₁ b y
      | inr xa => exact D.optRate_nonneg hΛ hQ hc xa.1 y

lemma rates_step {L : List (Piece (DColor Base D.p))} (h₀ : ∀ b, StepOn L (D.f₀ b))
    (h₁ : ∀ b, StepOn L (D.f₁ b)) {opt : Option ((ℝ → ℝ) × ℝ)}
    (hopt : ∀ Q c₀, opt = some (Q, c₀) → StepOn L Q) : ∀ c, StepOn L (D.rates opt c) := by
  intro c
  cases opt with
  | none => cases c with
    | inl b => exact h₀ b
    | inr _ => exact fun _ _ _ _ => rfl
  | some qc =>
      obtain ⟨Q, c₀⟩ := qc
      cases c with
      | inl b => exact h₁ b
      | inr xa =>
          intro s hs y hy
          simp only [rates, optRate, hopt Q c₀ rfl s hs y hy]

end DivData

end DivisionRates

/-! ### The separating statistic built from the recorded prefixes (lines 1753–1762) -/

section Statistic

variable {k : ℕ}

/-- The matrix of normalized prefix readings: buyer `j`, recorded prefix `m`. -/
def recMat (recs : List (PrefixRec k)) (j : Fin k) (m : Fin recs.length) : ℝ := (recs.get m).val j

open Classical in
/-- The statistic `Q = (1/m₀) ∑_m c_m 1_{prefix m}` with grid coefficients `c_m`. -/
noncomputable def statQ (G : ℕ) (recs : List (PrefixRec k)) (c : Fin recs.length → Fin G)
    (y : ℝ) : ℝ :=
  (∑ m, gridVal G (c m) * (if y ∈ (recs.get m).set then 1 else 0)) / recs.length

lemma statQ_mem_Icc (G : ℕ) (recs : List (PrefixRec k)) (c : Fin recs.length → Fin G) (y : ℝ) :
    statQ G recs c y ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold statQ
  rcases Nat.eq_zero_or_pos recs.length with h0 | hpos
  · simp [h0]
  · have hm : (0 : ℝ) < recs.length := by exact_mod_cast hpos
    have hterm : ∀ m : Fin recs.length,
        gridVal G (c m) * (if y ∈ (recs.get m).set then 1 else 0) ∈ Icc (0 : ℝ) 1 := by
      intro m
      have hg := gridVal_mem_Icc (c m)
      split_ifs <;> simp [hg.1, hg.2]
    refine ⟨div_nonneg (Finset.sum_nonneg fun m _ => (hterm m).1) hm.le, ?_⟩
    rw [div_le_one hm]
    calc ∑ m, gridVal G (c m) * (if y ∈ (recs.get m).set then (1 : ℝ) else 0)
        ≤ ∑ _m : Fin recs.length, (1 : ℝ) := Finset.sum_le_sum fun m _ => (hterm m).2
      _ = recs.length := by simp

/-- The statistic is a step function on every chart aligned with the recorded prefixes. -/
lemma stepOn_statQ {Color : Type} {L : List (Piece Color)} (hL : GeoOK L) (G : ℕ)
    (recs : List (PrefixRec k)) (c : Fin recs.length → Fin G)
    (hal : ∀ rec ∈ recs, Aligned L rec.set) : StepOn L (statQ G recs c) := by
  classical
  intro s hs y hy
  unfold statQ
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hlo := Piece.lo_mem (hL.1 s hs)
  rcases hal (recs.get m) (List.get_mem recs m) s hs with h | h
  · rw [ite_eq_left (h hy), ite_eq_left (h hlo)]
  · rw [ite_eq_right (Set.disjoint_left.mp h hy), ite_eq_right (Set.disjoint_left.mp h hlo)]

open Classical in
/-- The normalized mean of the statistic is the grid mean of the recorded prefix readings:
`∫_U Q dv_j = v_j(U) · (1/m₀) ∑_m c_m v_j(prefix m) / v_j(U)` (lines 1758–1760). -/
lemma integral_statQ (V : Fin k → CakeValuation) (j : Fin k) {U : Set ℝ} (G : ℕ)
    (recs : List (PrefixRec k)) (c : Fin recs.length → Fin G) {tot : ℝ} (htot : tot ≠ 0)
    (hrec : ∀ rec ∈ recs, rec.set ⊆ U ∧ MeasurableSet rec.set ∧
      rec.val j = (V j).val rec.set / tot) :
    ∫ x in U, statQ G recs c x ∂(V j).measure = tot * gridMean c (recMat recs j) := by
  unfold statQ gridMean recMat
  rw [integral_div]
  have hint : ∀ m : Fin recs.length, Integrable
      (fun x => gridVal G (c m) * (if x ∈ (recs.get m).set then (1 : ℝ) else 0))
      ((V j).measure.restrict U) := by
    intro m
    refine (Integrable.const_mul ?_ _)
    have : (fun x => if x ∈ (recs.get m).set then (1 : ℝ) else 0) =
        (recs.get m).set.indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [Set.indicator]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator (hrec _ (List.get_mem recs m)).2.1
  rw [integral_finsetSum _ fun m _ => hint m]
  have hterm : ∀ m : Fin recs.length,
      ∫ x in U, gridVal G (c m) * (if x ∈ (recs.get m).set then (1 : ℝ) else 0) ∂(V j).measure =
        tot * (gridVal G (c m) * (recs.get m).val j) := by
    intro m
    obtain ⟨hsub, hmeas, hval⟩ := hrec _ (List.get_mem recs m)
    rw [integral_const_mul]
    have : (fun x => if x ∈ (recs.get m).set then (1 : ℝ) else 0) =
        (recs.get m).set.indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [Set.indicator]
    rw [this, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hmeas, Set.inter_eq_left.mpr hsub, hval]
    simp only [CakeValuation.val]
    field_simp
  simp only [hterm, ← Finset.mul_sum]
  ring

end Statistic

/-! ### Designating one member of `C` per class at a restart (lines 1741–1745) -/

section Designation

variable {k : ℕ}

open Classical in
/-- At a restart, keep the designated buyers and designate one member of `C` from every class that
meets `C` and has no designated buyer yet ("retaining an existing designated buyer when
possible"). -/
noncomputable def designate (pos C : Finset (Fin k)) (rep : Fin k → Fin k)
    (des : Finset (Fin k)) : Finset (Fin k) :=
  des ∪ ((pos.image rep).filter (fun r => (∃ j ∈ C, rep j = r) ∧ ¬ ∃ j ∈ des, rep j = r)).image
    (fun r => if h : ∃ j ∈ C, rep j = r then Classical.choose h else r)

lemma designate_pick {C : Finset (Fin k)} {rep : Fin k → Fin k} {r : Fin k}
    (h : ∃ j ∈ C, rep j = r) :
    (if h : ∃ j ∈ C, rep j = r then Classical.choose h else r) ∈ C ∧
      rep (if h : ∃ j ∈ C, rep j = r then Classical.choose h else r) = r := by
  rw [dite_eq_left h]; exact Classical.choose_spec h

lemma designate_subset {pos C : Finset (Fin k)} {rep : Fin k → Fin k} {des : Finset (Fin k)}
    (hdes : des ⊆ C) : designate pos C rep des ⊆ C := by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hdes hi
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact (designate_pick (Finset.mem_filter.mp hr).2.1).1

/-- Designated buyers lie in distinct classes. -/
lemma designate_injOn {pos C : Finset (Fin k)} {rep : Fin k → Fin k} {des : Finset (Fin k)}
    (hinj : Set.InjOn rep des) : Set.InjOn rep (designate pos C rep des) := by
  classical
  have hnew : ∀ i ∈ designate pos C rep des, i ∉ des → ∃ r, (∃ j ∈ C, rep j = r) ∧
      (¬ ∃ j ∈ des, rep j = r) ∧ i = (if h : ∃ j ∈ C, rep j = r then Classical.choose h else r) := by
    intro i hi hid
    rcases Finset.mem_union.mp hi with hi | hi
    · exact absurd hi hid
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨r, (Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2, rfl⟩
  intro i hi j hj hij
  by_cases hid : i ∈ des <;> by_cases hjd : j ∈ des
  · exact hinj hid hjd hij
  · obtain ⟨r, hrC, hrd, rfl⟩ := hnew j hj hjd
    exact absurd ⟨i, hid, hij.trans (designate_pick hrC).2⟩ hrd
  · obtain ⟨r, hrC, hrd, rfl⟩ := hnew i hi hid
    exact absurd ⟨j, hjd, hij.symm.trans (designate_pick hrC).2⟩ hrd
  · obtain ⟨r, hrC, -, rfl⟩ := hnew i hi hid
    obtain ⟨r', hrC', -, rfl⟩ := hnew j hj hjd
    have h1 := (designate_pick hrC).2
    have h2 := (designate_pick hrC').2
    have : r = r' := h1.symm.trans (hij.trans h2)
    subst this; rfl

/-- **There are `t ≥ r - s` designated buyers** (line 1744): every class meeting `C` has one, and
at most `|pos \ C| ≤ s` classes miss `C`. -/
lemma designate_card_ge {pos C : Finset (Fin k)} {rep : Fin k → Fin k} {des : Finset (Fin k)}
    (hrep : RepOK pos rep) :
    numClasses pos rep ≤ (designate pos C rep des).card + (k - C.card) := by
  classical
  set M := (pos.image rep).filter (fun r => ∃ j ∈ C, rep j = r) with hM
  set N := (pos.image rep).filter (fun r => ¬ ∃ j ∈ C, rep j = r) with hN
  have hsplit : numClasses pos rep = M.card + N.card := by
    unfold numClasses; rw [hM, hN, Finset.card_filter_add_card_filter_not]
  have hMle : M.card ≤ (designate pos C rep des).card := by
    have hsub : M ⊆ (designate pos C rep des).image rep := by
      intro r hr
      obtain ⟨hr1, hrC⟩ := Finset.mem_filter.mp hr
      by_cases hd : ∃ j ∈ des, rep j = r
      · obtain ⟨j, hj, rfl⟩ := hd
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hj)
      · refine Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨hr1, hrC, hd⟩, rfl⟩), (designate_pick hrC).2⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hNle : N.card ≤ k - C.card := by
    have hsub : N ⊆ Finset.univ \ C := by
      intro r hr
      obtain ⟨hr1, hrC⟩ := Finset.mem_filter.mp hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC => hrC ⟨rep j, hC, hrep.idem j hj⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

/-- Designated buyers are at most one per class. -/
lemma designate_card_le {pos C : Finset (Fin k)} {rep : Fin k → Fin k} {des : Finset (Fin k)}
    (hCpos : C ⊆ pos) (hdes : des ⊆ C) (hinj : Set.InjOn rep des) :
    (designate pos C rep des).card ≤ numClasses pos rep := by
  classical
  unfold numClasses
  rw [← Finset.card_image_of_injOn (designate_injOn hinj)]
  refine Finset.card_le_card fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.mem_image_of_mem _ (hCpos (designate_subset hdes hi))

/-- **The restart arithmetic** (lines 1745–1746): when `r > 8(s + 1)` with `r ≤ k`, we have
`s < k / 8`, hence `|C| > k / 2`, and `t ≥ r - s > 7s + 8`. -/
lemma restart_arith {r s t kC : ℕ} (hr : 8 * (s + 1) < r) (hrk : r ≤ kC + s) (ht : r ≤ t + s) :
    8 * s < kC + s ∧ kC + s < 2 * kC ∧ 7 * s + 8 < t := by
  omega

end Designation

/-! ### The controller in `RWTree` (lines 1723–1769) -/

section Controller

variable {k : ℕ}

/-- The state of the controller before an attempt: the recorded chart of the saved bank `U`
(all owners reset), the partition of ordinary readers, the recorded separating prefixes, the
designated readers, the class budget, and, after a restart, the statistic `Q` and the median
score `c₀` of the option rates. -/
structure DivState (k : ℕ) (Color : Type) where
  chart : List (RPiece k Color)
  rep : Fin k → Fin k
  recs : List (PrefixRec k)
  des : Finset (Fin k)
  bud : ℕ
  opt : Option ((ℝ → ℝ) × ℝ)

/-- Input of the measured-gap division of Section B.3: the restored bank, the statistic, the
normalized means `q_j` of the statistic, and an empty consecutive gap `(lo, hi)` among them. -/
structure B3In (k : ℕ) (Color : Type) where
  chart : List (RPiece k Color)
  Q : ℝ → ℝ
  q : Fin k → ℝ
  lo : ℝ
  hi : ℝ

/-- How a division ends: rounded (possibly after restarts), or replaced by a measured division. -/
inductive DivOutcome (k : ℕ) (Color : Type) (Out : Type)
  | rounded (st : DivState k Color) (s1 : B1State k Color)
  | measured (st : DivState k Color) (s1 : B1State k Color) (inp : B3In k Color) (out : Out)
  | fuelOut

/-- **Interface of the measured-gap division of Section B.3** (lines 1588–1682): on a correct
restored chart with an empty gap `(lo, hi)` among the normalized means `q_j = ∫_U Q dv_j / v_j(U)`
of the positive buyers, the subroutine returns a division with `e₊ out` charged comparisons using at
most `c₃ k e₊ + L₃` queries, where `L₃` bounds `c₃ k^{45/16} log²(2k)`. -/
def B3Spec {Color Out : Type} (V : Fin k → CakeValuation) (pos : Finset (Fin k))
    (b3 : B3In k Color → RWTree k Out) (Post : B3In k Color → Out → Prop) (ePlus : Out → ℕ)
    (c₃ L₃ : ℕ) : Prop :=
  ∀ inp : B3In k Color, ChartOK V inp.chart → (∀ s ∈ geo inp.chart, s.own = none) →
    (∀ j ∈ pos, inp.q j * (V j).val (chartSet (geo inp.chart)) =
      ∫ x in chartSet (geo inp.chart), inp.Q x ∂(V j).measure) →
    inp.lo < inp.hi → (∀ j ∈ pos, inp.q j ≤ inp.lo ∨ inp.hi ≤ inp.q j) →
    SpecN V (fun out m => Post inp out ∧ m ≤ c₃ * (k * ePlus out) + L₃) (b3 inp)

/-- Forget all grants: restore the saved bank `U` on the refined chart. -/
def resetChart {Color : Type} (L : List (RPiece k Color)) : List (RPiece k Color) :=
  L.map fun s => (⟨s.1.lo, s.1.hi, none⟩, s.2)

/-- Coefficients separating every pair of buyers from distinct classes by `d` in the means. -/
def GoodCoef (pos : Finset (Fin k)) (rep : Fin k → Fin k) (recs : List (PrefixRec k)) (d : ℝ)
    (G : ℕ) (c : Fin recs.length → Fin G) : Prop :=
  ∀ j ∈ pos, ∀ j' ∈ pos, rep j ≠ rep j' →
    d ≤ |gridMean c (recMat recs j) - gridMean c (recMat recs j')|

/-- Buyer `m` has rank `⌈p/2⌉` among the positive buyers in the order of `q`. -/
def IsRankMedian (pos : Finset (Fin k)) (q : Fin k → ℝ) (m : pos) : Prop :=
  (Finset.univ.filter (fun i : pos => q i < q m)).card < (Fintype.card pos + 1) / 2 ∧
    (Fintype.card pos + 1) / 2 ≤ (Finset.univ.filter (fun i : pos => q i ≤ q m)).card

namespace DivData

variable {Base : Type} (D : DivData k Base)

open Classical in
/-- The statistic `Q` and its normalized means `q_j`, with grid coefficients separating every
pair of distinct classes (lines 1753–1762). -/
noncomputable def statOf (rep : Fin k → Fin k) (recs : List (PrefixRec k)) :
    (ℝ → ℝ) × (Fin k → ℝ) :=
  if h : ∃ c, GoodCoef D.pos rep recs D.d D.G c then
    (statQ D.G recs (Classical.choose h), fun j => gridMean (Classical.choose h) (recMat recs j))
  else (fun _ => 0, fun _ => 0)

open Classical in
/-- The score `c₀` at rank `⌈p/2⌉` among all `p` positive buyers (line 1779). -/
noncomputable def medianOf (q : Fin k → ℝ) : ℝ :=
  if h : ∃ m, IsRankMedian D.pos q m then q (Classical.choose h).1 else 0

/-- **A restart** (lines 1739–1746, 1778–1781): restore `U`, keep the partition and the separating
prefixes, designate one member of `C` per class meeting `C`, double the budget to `2r`, and fix
the statistic and its median for the options of the next attempt. -/
noncomputable def restart (st : DivState k (DColor Base D.p)) (s1 : B1State k (DColor Base D.p)) :
    DivState k (DColor Base D.p) :=
  ⟨resetChart s1.chart, s1.rep, s1.recs, designate D.pos D.C s1.rep st.des,
    2 * numClasses D.pos s1.rep,
    some ((D.statOf s1.rep s1.recs).1, D.medianOf (D.statOf s1.rep s1.recs).2)⟩

/-- A central empty gap among the means, with at least a third of the representatives on each
side (lines 1764–1767). -/
def GapOK (rep : Fin k → Fin k) (q : Fin k → ℝ) (lh : ℝ × ℝ) : Prop :=
  lh.1 < lh.2 ∧ D.d / ((k : ℝ) + 1) ≤ lh.2 - lh.1 ∧ (∀ i, q i ≤ lh.1 ∨ lh.2 ≤ q i) ∧
    (D.pos.image rep).card ≤ 3 * ((D.pos.image rep).filter (fun a => q a ≤ lh.1)).card ∧
    (D.pos.image rep).card ≤ 3 * ((D.pos.image rep).filter (fun a => lh.2 ≤ q a)).card

/-- **The large-rank stop** (lines 1764–1767): restore `U`, compute `Q` afresh from all separating
prefixes, and take a central consecutive gap for Section B.3. -/
noncomputable def b3In (s1 : B1State k (DColor Base D.p)) : B3In k (DColor Base D.p) :=
  ⟨resetChart s1.chart, (D.statOf s1.rep s1.recs).1, (D.statOf s1.rep s1.recs).2,
    (Classical.epsilon (D.GapOK s1.rep (D.statOf s1.rep s1.recs).2)).1,
    (Classical.epsilon (D.GapOK s1.rep (D.statOf s1.rep s1.recs).2)).2⟩

/-- The parameters of the attempt run from a controller state. -/
noncomputable def attP (st : DivState k (DColor Base D.p)) : B1Params k (DColor Base D.p) :=
  ⟨D.pos, st.des, D.rates st.opt, D.tot, D.eO, D.eF, st.bud, D.thr⟩

/-- The initial state of the attempt run from a controller state. -/
def attSt (st : DivState k (DColor Base D.p)) : B1State k (DColor Base D.p) :=
  ⟨st.chart, D.order st.opt, st.rep, st.recs⟩

end DivData

/-- **The controller** (Section B.4, "How disagreements change the budget"): run an attempt of
Section B.1; on success return the rounded division; when the budget is exceeded restart with
doubled budget, designated readers and options; at the large-rank stop hand the restored bank and
a central gap of the statistic to Section B.3. -/
noncomputable def divLoop {Base Out : Type} [DecidableEq Base] (D : DivData k Base)
    (oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut)
    (sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ))
    (b3 : B3In k (DColor Base D.p) → RWTree k Out) :
    ℕ → DivState k (DColor Base D.p) → RWTree k (DivOutcome k (DColor Base D.p) Out)
  | 0, _ => .pure .fuelOut
  | fuel + 1, st =>
      RWTree.bind (b1Loop (D.attP st) oracle (sel (D.rates st.opt))
          (pot (D.attP st) (D.attSt st) + 1) (D.attSt st)) fun res =>
        match res with
        | .done s1 => .pure (.rounded st s1)
        | .stopBud s1 => divLoop D oracle sel b3 fuel (D.restart st s1)
        | .stopThr s1 => RWTree.bind (b3 (D.b3In s1)) fun out =>
            .pure (.measured st s1 (D.b3In s1) out)
        | .fuelOut _ => .pure .fuelOut

end Controller

/-! ### Restoring the bank between attempts -/

section Reset

variable {k : ℕ} {Color : Type}

lemma geo_resetChart (L : List (RPiece k Color)) :
    geo (resetChart L) = (geo L).map fun s => (⟨s.lo, s.hi, none⟩ : Piece Color) := by
  simp [geo, resetChart]

lemma resetChart_facts {V : Fin k → CakeValuation} {L : List (RPiece k Color)} (h : ChartOK V L) :
    ChartOK V (resetChart L) ∧ (∀ s ∈ geo (resetChart L), s.own = none) ∧
      chartSet (geo (resetChart L)) = chartSet (geo L) ∧
      (geo (resetChart L)).length = (geo L).length ∧
      (∀ f : ℝ → ℝ, StepOn (geo L) f → StepOn (geo (resetChart L)) f) ∧
      (∀ A : Set ℝ, Aligned (geo L) A → Aligned (geo (resetChart L)) A) := by
  have hg := geo_resetChart L
  refine ⟨⟨?_, fun t ht => ?_⟩, ?_, ?_, by rw [hg, List.length_map], ?_, ?_⟩
  · rw [hg]
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact h.1.1 s hs
    · rw [List.pairwise_map]; exact h.1.2.imp fun hab => hab
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact h.2 s hs
  · rw [hg]; intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht; rfl
  · rw [hg]
    induction geo L with
    | nil => simp
    | cons s L ih => simp only [List.map_cons, chartSet_cons, ih]; rfl
  · intro f hf; rw [hg]; intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hf s hs
  · intro A hA; rw [hg]; intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hA s hs

end Reset

/-! ### Hypotheses of a division and the cost of one attempt -/

section DivHyp

variable {k : ℕ} {Base : Type} [DecidableEq Base]

/-- The cost environment of a division: the bank, basis sizes, the cost and new-end bounds of the
rounding subroutine with `cost B R + k · ends B R ≤ κ B R` (Lemma A.5 gives `κ = O(k)`), the bound
`σ = O(k)` on the total basis size of all colors (line 1455), a global bound on chart lengths, the
parameters `L₀, a₀, η` of the separating gaps, and the cost bound `c₃ k e₊ + L₃` of Section B.3. -/
structure DivEnv (k : ℕ) (Color : Type) where
  U : Set ℝ
  Bc : Color → ℕ
  Bmax : ℕ
  cost : ℕ → ℕ → ℕ
  ends : ℕ → ℕ → ℕ
  κ : ℕ
  σ : ℕ
  Nglob : ℕ
  L₀ : ℕ
  a₀ : ℕ
  η : ℝ
  c₃ : ℕ
  L₃ : ℕ

/-- **The hypotheses of a division** (Sections B.1 and B.4). -/
structure DivHyp {Out : Type} (V : Fin k → CakeValuation) (D : DivData k Base)
    (E : DivEnv k (DColor Base D.p)) (oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut)
    (sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ))
    (b3 : B3In k (DColor Base D.p) → RWTree k Out) (Post3 : B3In k (DColor Base D.p) → Out → Prop)
    (ePlus : Out → ℕ) (Adm : ℕ → Prop) : Prop where
  k_pos : 1 ≤ k
  tot_eq : ∀ j, D.tot j = (V j).val E.U
  tot_pos : ∀ j ∈ D.pos, 0 < D.tot j
  C_sub : D.C ⊆ D.pos
  ordB_nodup : D.ordB.Nodup
  ordB_ne : D.ordB ≠ []
  f₀_nonneg : ∀ b y, 0 ≤ D.f₀ b y
  f₁_nonneg : ∀ b y, 0 ≤ D.f₁ b y
  Λ_nonneg : 0 ≤ D.Λ
  f₁_shift : ∃ κ' : Base → ℝ, ∀ b y, D.f₁ b y = D.f₀ b y - κ' b
  sum₀ : ∀ y, (D.ordB.map fun b => D.f₀ b y).sum = 1
  sum₁ : ∀ y, (D.ordB.map fun b => D.f₁ b y).sum + 2 * D.p * D.Λ = 1
  eF_nonneg : 0 ≤ D.eF
  eF_le : D.eF ≤ D.eO
  eO_pos : 0 < D.eO
  Bc_le : ∀ c, E.Bc c ≤ E.Bmax
  cost_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → E.cost B R ≤ E.cost B' R'
  ends_mono : ∀ B B' R R', B ≤ B' → R ≤ R' → E.ends B R ≤ E.ends B' R'
  adm : ∀ R : ℕ, R < D.thr → Adm R
  oracle : RoundingSpec V oracle Adm E.cost E.ends D.eF
  sel : ∀ opt, SelOKOn (D.order opt) (D.rates opt) (sel (D.rates opt)) E.Bc
  iter : ∀ B R, E.cost B R + k * E.ends B R ≤ E.κ * B * R
  sumBc : ∀ opt, ((D.order opt).map E.Bc).sum ≤ E.σ
  Bmax_thr : E.Bmax * (D.thr + 1) ≤ E.σ
  L₀_ge : 2 ≤ E.L₀
  η_pos : 0 < E.η
  G_eq : D.G = (E.L₀ * (k + 2)) ^ 6
  d_eq : D.d = E.η / P0 E.L₀ k ^ (E.a₀ + 7)
  width : E.η / P0 E.L₀ k ^ E.a₀ ≤ 3 * D.eO / (8 * k * E.Nglob)
  thr_ge : 4 ≤ D.thr
  b3 : B3Spec V D.pos b3 Post3 ePlus E.c₃ E.L₃

namespace DivData

variable (D : DivData k Base)

/-- The fixed data of the attempt run from a controller state. -/
noncomputable def attX (V : Fin k → CakeValuation) (E : DivEnv k (DColor Base D.p))
    (st : DivState k (DColor Base D.p)) : B1Ctx k (DColor Base D.p) :=
  ⟨E.U, D.order st.opt, fun j c => ∫ x in E.U, D.rates st.opt c x ∂(V j).measure, E.Bc, E.Bmax,
    E.cost, E.ends,
    (geo st.chart).length + pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax, st.rep⟩

end DivData

variable {Out : Type} {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

omit [DecidableEq Base] in
/-- The hypotheses of an attempt follow from those of the division. -/
lemma b1Hyp_of_div (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : DivState k (DColor Base D.p)) (hdes : st.des ⊆ D.pos)
    (hopt : ∀ Q c₀, st.opt = some (Q, c₀) → (∀ y, Q y ∈ Icc (0 : ℝ) 1) ∧ c₀ ∈ Icc (0 : ℝ) 1) :
    B1Hyp V (D.attP st) (D.attX V E st) oracle (sel (D.rates st.opt)) Adm where
  nodup := D.order_nodup H.ordB_nodup st.opt
  f_nonneg := D.rates_nonneg H.f₀_nonneg H.f₁_nonneg H.Λ_nonneg hopt
  tot_eq := H.tot_eq
  tot_pos := H.tot_pos
  des_sub := hdes
  eF_nonneg := H.eF_nonneg
  eF_le := H.eF_le
  eO_pos := H.eO_pos
  Bc_le := H.Bc_le
  cost_mono := H.cost_mono
  ends_mono := H.ends_mono
  adm := H.adm
  oracle := H.oracle
  sel := H.sel st.opt

omit [DecidableEq Base] in
lemma sum_map_le_mul {α : Type} (L : List α) (F : α → ℕ) (B : α → ℕ) (κ R : ℕ)
    (h : ∀ a, F a ≤ κ * B a * R) : (L.map F).sum ≤ κ * (L.map B).sum * R := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      have := h a
      nlinarith

omit [DecidableEq Base] in
/-- **The cost of one attempt** (Section B.1, lines 1454–1458): at most `2 σ κ (cap + t)`
queries, where `cap = min(budget, p, threshold)` bounds the ordinary classes and `t` counts the
designated readers. -/
lemma attempt_cost_le (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : DivState k (DColor Base D.p)) :
    b1Cost (D.attP st) (D.attX V E st) (D.attSt st) ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := by
  unfold b1Cost iterCost
  set R := (D.attP st).Rmax
  have h1 : ((D.attSt st).waiting.map fun c =>
      (D.attX V E st).cost ((D.attX V E st).Bc c) R + k * (D.attX V E st).ends ((D.attX V E st).Bc c) R).sum
      ≤ E.κ * E.σ * R := by
    refine (sum_map_le_mul _ _ E.Bc E.κ R fun c => H.iter _ _).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H.sumBc st.opt))
  have h2 : ((D.attP st).cap + 1 - numClasses (D.attP st).pos (D.attSt st).rep) *
      ((D.attX V E st).cost (D.attX V E st).Bmax R + k * (D.attX V E st).ends (D.attX V E st).Bmax R)
      ≤ E.σ * E.κ * R := by
    have hcap : (D.attP st).cap + 1 - numClasses (D.attP st).pos (D.attSt st).rep ≤ D.thr + 1 := by
      have : (D.attP st).cap ≤ D.thr :=
        (min_le_right _ _).trans (min_le_right _ _)
      omega
    have hit := H.iter E.Bmax R
    calc _ ≤ (D.thr + 1) * (E.κ * E.Bmax * R) := Nat.mul_le_mul hcap hit
      _ = E.κ * (E.Bmax * (D.thr + 1)) * R := by ring
      _ ≤ E.κ * E.σ * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ H.Bmax_thr)
      _ = E.σ * E.κ * R := by ring
  calc _ ≤ E.κ * E.σ * R + E.σ * E.κ * R := add_le_add h1 h2
    _ = 2 * E.σ * E.κ * R := by ring

end DivHyp

/-! ### The statistic and the median chosen by the controller -/

section StatChoice

variable {k : ℕ} {Base : Type}

/-- If separating coefficients exist, the controller's statistic takes values in `[0, 1]`, its
normalized means are the grid means, and distinct classes are separated by `d`. -/
lemma statOf_spec (D : DivData k Base) {V : Fin k → CakeValuation} {U : Set ℝ}
    {rep : Fin k → Fin k} {recs : List (PrefixRec k)}
    (hex : ∃ c, GoodCoef D.pos rep recs D.d D.G c)
    (hrecs : ∀ rec ∈ recs, rec.set ⊆ U ∧ MeasurableSet rec.set ∧
      ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j)
    (htot : ∀ j ∈ D.pos, 0 < D.tot j) :
    (∀ y, (D.statOf rep recs).1 y ∈ Icc (0 : ℝ) 1) ∧
    (∀ j ∈ D.pos, (D.statOf rep recs).2 j * D.tot j =
      ∫ x in U, (D.statOf rep recs).1 x ∂(V j).measure) ∧
    (∀ j ∈ D.pos, ∀ j' ∈ D.pos, rep j ≠ rep j' →
      D.d ≤ |(D.statOf rep recs).2 j - (D.statOf rep recs).2 j'|) := by
  classical
  unfold DivData.statOf
  rw [dite_eq_left hex]
  refine ⟨fun y => statQ_mem_Icc _ _ _ y, fun j hj => ?_, Classical.choose_spec hex⟩
  rw [integral_statQ V j D.G recs _ (htot j hj).ne' fun rec hrec =>
    ⟨(hrecs rec hrec).1, (hrecs rec hrec).2.1, (hrecs rec hrec).2.2 j hj⟩]
  ring

/-- The normalized means of the controller's statistic lie in `[0, 1]` for positive buyers. -/
lemma statOf_mean_mem (D : DivData k Base) {V : Fin k → CakeValuation} {U : Set ℝ}
    {rep : Fin k → Fin k} {recs : List (PrefixRec k)}
    (hrecs : ∀ rec ∈ recs, rec.set ⊆ U ∧ ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j)
    (htot : ∀ j ∈ D.pos, 0 < D.tot j) (hU : ∀ j, D.tot j = (V j).val U)
    {j : Fin k} (hj : j ∈ D.pos) : (D.statOf rep recs).2 j ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold DivData.statOf
  split_ifs with hex
  · rcases Nat.eq_zero_or_pos recs.length with h0 | hpos
    · simp [gridMean, h0]
    · refine gridMean_mem_Icc (by omega) _ fun m => ?_
      obtain ⟨hsub, hval⟩ := hrecs _ (List.get_mem recs m)
      unfold recMat
      rw [hval j hj]
      have ht := htot j hj
      refine ⟨div_nonneg ((V j).val_nonneg _) ht.le, ?_⟩
      rw [div_le_one ht, hU]
      exact (V j).val_mono hsub
  · simp

/-- A buyer at rank `⌈p/2⌉` exists among the positive buyers. -/
lemma medianOf_spec (D : DivData k Base) (q : Fin k → ℝ) (hp : 1 ≤ D.pos.card) :
    ∃ m, IsRankMedian D.pos q m ∧ D.medianOf q = q m := by
  classical
  have hex : ∃ m, IsRankMedian D.pos q m := by
    have hcard : Fintype.card D.pos = D.pos.card := Fintype.card_coe D.pos
    obtain ⟨m, h1, h2⟩ := OptionData.pd3_exists_rank (PB := D.pos) (fun i => q i)
      (K := (Fintype.card D.pos + 1) / 2) (by omega) (by omega)
    exact ⟨m, h1, h2⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  unfold DivData.medianOf
  rw [dite_eq_left hex]

end StatChoice

/-! ### The invariant of the controller -/

section ControllerInv

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}

/-- **The facts recorded at a restart** (lines 1741–1781): many designated buyers in `C`, a
largest part of more than half the buyers, a budget comparable to the number of designated buyers,
and the statistic with its median score, which separates every two designated buyers by `d`. -/
structure RestartFacts (V : Fin k → CakeValuation) (D : DivData k Base) (U : Set ℝ)
    (st : DivState k (DColor Base D.p)) (Q : ℝ → ℝ) (c₀ : ℝ) : Prop where
  many : 7 * D.s + 8 < st.des.card
  half : k < 2 * D.C.card
  des_le : 2 * st.des.card ≤ st.bud
  bud_le : 7 * st.bud < 16 * st.des.card
  bud_thr : st.bud ≤ 2 * D.thr
  des_thr : st.des.card < D.thr
  Q01 : ∀ y, Q y ∈ Icc (0 : ℝ) 1
  c01 : c₀ ∈ Icc (0 : ℝ) 1
  stat : ∃ q : Fin k → ℝ, (∀ j ∈ D.pos, q j * D.tot j = ∫ x in U, Q x ∂(V j).measure) ∧
    (∃ m, IsRankMedian D.pos q m ∧ q m = c₀) ∧
    (∀ i ∈ st.des, ∀ j ∈ st.des, i ≠ j → D.d ≤ |q i - q j|) ∧
    (∀ j ∈ D.pos, q j ∈ Icc (0 : ℝ) 1)

/-- The chart growth allowed per attempt. -/
def DivData.W (D : DivData k Base) (E : DivEnv k (DColor Base D.p)) : ℕ :=
  (D.ordB.length + 2 * D.p + D.thr + 1) * E.ends E.Bmax (D.thr + k)

/-- **The invariant of the controller** before an attempt. -/
structure InvC (V : Fin k → CakeValuation) (D : DivData k Base) (E : DivEnv k (DColor Base D.p))
    (st : DivState k (DColor Base D.p)) (fuel : ℕ) : Prop where
  b1 : B1Inv V (D.attP st) (D.attX V E st) (D.attSt st)
  none_own : ∀ s ∈ geo st.chart, s.own = none
  des_C : st.des ⊆ D.C
  des_inj : Set.InjOn st.rep st.des
  bud_ge : 8 * (D.s + 1) ≤ st.bud
  first : st.opt = none → st.des = ∅ ∧ st.bud = 8 * (D.s + 1)
  restart : ∀ Q c₀, st.opt = some (Q, c₀) → RestartFacts V D E.U st Q c₀
  fuel_pos : 1 ≤ fuel
  fuel_bud : k + 2 ≤ fuel + st.bud
  len : (geo st.chart).length + fuel * D.W E ≤ E.Nglob

/-- What a division guarantees (Section B.4). -/
def DivPost (V : Fin k → CakeValuation) (D : DivData k Base) (E : DivEnv k (DColor Base D.p))
    (Post3 : B3In k (DColor Base D.p) → Out → Prop) :
    DivOutcome k (DColor Base D.p) Out → Prop
  | .rounded st s1 => B1Inv V (D.attP st) (D.attX V E st) s1 ∧ s1.waiting = [] ∧
      st.des ⊆ D.C ∧ Set.InjOn s1.rep st.des ∧
      (st.opt = none → st.des = ∅ ∧ st.bud = 8 * (D.s + 1)) ∧
      (∀ Q c₀, st.opt = some (Q, c₀) → RestartFacts V D E.U st Q c₀)
  | .measured st s1 inp out => Post3 inp out ∧ inp = D.b3In s1 ∧ RepOK D.pos s1.rep ∧
      D.GapOK s1.rep inp.q (inp.lo, inp.hi) ∧
      D.thr ≤ numClasses D.pos s1.rep + st.des.card ∧ st.des.card ≤ numClasses D.pos s1.rep ∧
      (st.opt = none → st.des = ∅ ∧ st.bud = 8 * (D.s + 1)) ∧
      (st.opt.isSome → st.bud ≤ 2 * D.thr)
  | .fuelOut => False

/-- The budget used by the first attempt. -/
def DivData.firstCost (D : DivData k Base) (E : DivEnv k (DColor Base D.p)) : ℕ :=
  16 * E.σ * E.κ * min (1 + min D.p D.s) D.thr

/-- **The query count charged to a division** (Section B.5): the first attempt, the restarts
(geometric in the doubled budgets), and the call of Section B.3. -/
def DivCost (D : DivData k Base) (E : DivEnv k (DColor Base D.p)) (ePlus : Out → ℕ) :
    DivOutcome k (DColor Base D.p) Out → ℕ
  | .rounded st _ => D.firstCost E + 6 * E.σ * E.κ * (if st.opt.isSome then st.bud else 0)
  | .measured st _ _ out => D.firstCost E + 6 * E.σ * E.κ * (if st.opt.isSome then st.bud else 0) +
      (E.c₃ * (k * ePlus out) + E.L₃)
  | .fuelOut => 0

end ControllerInv

/-! ### Separating coefficients exist at every restart and at the large-rank stop -/

section ControllerLemmas

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

omit [DecidableEq Base] in
lemma gridMean_cast {G₁ G₂ m₀ : ℕ} (h : G₁ = G₂) (c : Fin m₀ → Fin G₁) (P : Fin m₀ → ℝ) :
    gridMean (fun m => Fin.cast h (c m)) P = gridMean c P := by
  subst h; rfl

omit [DecidableEq Base] in
lemma order_length_le (D : DivData k Base) (opt : Option ((ℝ → ℝ) × ℝ)) :
    (D.order opt).length ≤ D.ordB.length + 2 * D.p := by
  cases opt with
  | none => simp [DivData.order]
  | some _ => simp [DivData.order, DivData.optList]; omega

omit [DecidableEq Base] in
/-- One attempt grows the chart by at most `W` pieces. -/
lemma pot_mul_ends_le (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : DivState k (DColor Base D.p)) :
    pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax ≤ D.W E := by
  unfold pot DivData.W
  have h1 := order_length_le D st.opt
  have h2 : (D.attP st).cap ≤ D.thr := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : st.des.card ≤ k := by simpa using Finset.card_le_univ st.des
  have h4 : (D.attP st).Rmax ≤ D.thr + k := by
    unfold B1Params.Rmax; exact Nat.add_le_add h2 h3
  refine Nat.mul_le_mul ?_ (H.ends_mono _ _ _ _ le_rfl h4)
  show (D.order st.opt).length + ((D.attP st).cap + 1 - numClasses D.pos st.rep) ≤ _
  omega

/-- **Separating coefficients exist** (lines 1753–1762): every two classes were split at a recorded
prefix whose empty gap is at least `η / P₀^{a₀}`, so the union bound over the grid of `P₀^6`
coefficients gives a statistic separating all pairs of classes by `d = η / P₀^{a₀ + 7}`. -/
lemma goodCoef_exists (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hI : B1Inv V (D.attP st) (D.attX V E st) s1) (hlen : (geo s1.chart).length ≤ E.Nglob)
    (hr : 2 ≤ numClasses D.pos s1.rep) :
    ∃ c, GoodCoef D.pos s1.rep s1.recs D.d D.G c := by
  classical
  -- at least one recorded prefix
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (D.pos.image s1.rep).card by
    unfold numClasses at hr; omega)
  obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨rec₀, hrec₀, -⟩ := hI.sep j₁ hj₁ j₂ hj₂ hab
  have hm : 1 ≤ s1.recs.length := List.length_pos_of_mem hrec₀
  have hmk : s1.recs.length ≤ k := by
    have h1 := hI.recCount
    have h2 := numClasses_le_card D.pos s1.rep
    have h3 : D.pos.card ≤ k := by simpa using Finset.card_le_univ D.pos
    unfold DivData.attP at h1 h2
    simp only at h1 h2
    omega
  -- every recorded gap is at least `η / P₀^{a₀}`
  have hwidth : ∀ rec ∈ s1.recs, E.η / P0 E.L₀ k ^ E.a₀ ≤ rec.width := by
    intro rec hrec
    obtain ⟨-, -, -, -, hw0, hwb⟩ := hI.recs rec hrec
    refine H.width.trans ?_
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast H.k_pos
    have hlenR : ((geo s1.chart).length : ℝ) ≤ E.Nglob := by exact_mod_cast hlen
    have heO := H.eO_pos
    have hN : (0 : ℝ) < E.Nglob := by
      by_contra hN
      push Not at hN
      have : ((geo s1.chart).length : ℝ) ≤ 0 := hlenR.trans hN
      have : (8 * k * ((geo s1.chart).length : ℝ)) * rec.width ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) hw0.le
      have : 3 * (D.attP st).eO ≤ 0 := hwb.trans (by linarith)
      simp [DivData.attP] at this; linarith
    rw [div_le_iff₀ (by positivity)]
    have : 8 * k * ((geo s1.chart).length : ℝ) * rec.width ≤ rec.width * (8 * k * E.Nglob) := by
      have := mul_le_mul_of_nonneg_left hlenR (show (0 : ℝ) ≤ 8 * k * rec.width by positivity)
      nlinarith
    exact (show 3 * D.eO ≤ 8 * k * ((geo s1.chart).length : ℝ) * rec.width from hwb).trans this
  set pairs := (D.pos ×ˢ D.pos).filter (fun x : Fin k × Fin k => s1.rep x.1 ≠ s1.rep x.2)
  have hpairs : pairs.card ≤ k ^ 2 := by
    calc pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = k ^ 2 := by simp [sq]
  have hsep : ∀ x ∈ pairs, ∃ m, E.η / P0 E.L₀ k ^ E.a₀ ≤
      |recMat s1.recs x.1 m - recMat s1.recs x.2 m| := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨rec, hrec, hrw⟩ := hI.sep x.1 hp1 x.2 hp2 hx2
    obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hrec
    exact ⟨n, (hwidth _ hrec).trans hrw⟩
  obtain ⟨c, hc⟩ := exists_grid_separating_coeffs_P0 (Buyer := Fin k) H.k_pos H.L₀_ge hm hmk
    (recMat s1.recs) pairs hpairs H.η_pos hsep
  refine ⟨fun m => Fin.cast H.G_eq.symm (c m), fun j hj j' hj' hne => ?_⟩
  rw [gridMean_cast, gridMean_cast, H.d_eq]
  exact hc (j, j') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj'⟩, hne⟩)

end ControllerLemmas

/-! ### A restart keeps the invariant -/

section RestartStep

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

/-- The chart at the end of an attempt stays within the global bound. -/
lemma len_after_attempt (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {fuel : ℕ} (hC : InvC V D E st (fuel + 1))
    {s1 : B1State k (DColor Base D.p)} (hI : B1Inv V (D.attP st) (D.attX V E st) s1) :
    (geo s1.chart).length + fuel * D.W E ≤ E.Nglob := by
  have h1 := hI.len
  have h2 := hC.len
  have h3 := pot_mul_ends_le H st
  change (geo s1.chart).length + _ ≤ (geo st.chart).length +
    pot (D.attP st) (D.attSt st) * E.ends E.Bmax (D.attP st).Rmax at h1
  nlinarith

omit [DecidableEq Base] in
/-- Base rates are step functions on every chart where the first-attempt rates are. -/
lemma f_step_of (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm) {L : List (Piece (DColor Base D.p))}
    {opt : Option ((ℝ → ℝ) × ℝ)} (hst : ∀ c, StepOn L (D.rates opt c)) :
    (∀ b, StepOn L (D.f₀ b)) ∧ (∀ b, StepOn L (D.f₁ b)) := by
  obtain ⟨κ', hκ⟩ := H.f₁_shift
  have h0 : ∀ b, StepOn L (D.f₀ b) := by
    intro b
    cases opt with
    | none => exact hst (.inl b)
    | some qc =>
        intro s hs y hy
        have := hst (.inl b) s hs y hy
        simp only [DivData.rates, hκ] at this
        linarith
  refine ⟨h0, fun b s hs y hy => ?_⟩
  rw [hκ, hκ, h0 b s hs y hy]

/-- **A restart keeps the invariant of the controller** (lines 1739–1746 and 1778–1781). -/
lemma inv_restart (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {fuel : ℕ} (hC : InvC V D E st (fuel + 1))
    {s1 : B1State k (DColor Base D.p)} (hI : B1Inv V (D.attP st) (D.attX V E st) s1)
    (hbud : st.bud < numClasses D.pos s1.rep)
    (hthr : numClasses D.pos s1.rep + st.des.card < D.thr) :
    InvC V D E (D.restart st s1) fuel := by
  classical
  set r := numClasses D.pos s1.rep with hrdef
  have hlen := len_after_attempt H hC hI
  have hr8 : 8 * (D.s + 1) < r := lt_of_le_of_lt hC.bud_ge hbud
  have hrpos : r ≤ D.pos.card := numClasses_le_card _ _
  have hposk : D.pos.card ≤ k := by simpa using Finset.card_le_univ D.pos
  have hCk : D.C.card ≤ k := by simpa using Finset.card_le_univ D.C
  have hs : D.s = k - D.C.card := rfl
  have hgood := goodCoef_exists H hI (by nlinarith [Nat.zero_le (fuel * D.W E)]) (by omega)
  have hrecs1 : ∀ rec ∈ s1.recs, rec.set ⊆ E.U ∧ MeasurableSet rec.set ∧
      ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j := fun rec hrec =>
    ⟨(hI.recs rec hrec).2.1, (hI.recs rec hrec).2.2.1, (hI.recs rec hrec).2.2.2.1⟩
  obtain ⟨hQ01, hQint, hQsep⟩ := statOf_spec D hgood hrecs1 H.tot_pos
  have hqmem : ∀ j ∈ D.pos, (D.statOf s1.rep s1.recs).2 j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    statOf_mean_mem D (fun rec hrec => ⟨(hrecs1 rec hrec).1, (hrecs1 rec hrec).2.2⟩) H.tot_pos
      H.tot_eq hj
  obtain ⟨m, hmed, hmeq⟩ := medianOf_spec D (D.statOf s1.rep s1.recs).2 (by omega)
  have hdes_inj : Set.InjOn s1.rep st.des := by
    intro i hi j hj hij
    have hipos := H.C_sub (hC.des_C hi)
    have hjpos := H.C_sub (hC.des_C hj)
    exact hC.des_inj hi hj (hI.refinesRep i hipos j hjpos hij)
  have hcard_ge := designate_card_ge (pos := D.pos) (C := D.C) (des := st.des) hI.rep
  have hcard_le := designate_card_le (pos := D.pos) (rep := s1.rep) H.C_sub hC.des_C hdes_inj
  set des' := designate D.pos D.C s1.rep st.des with hdes'
  have hstepQ : StepOn (geo s1.chart) (D.statOf s1.rep s1.recs).1 := by
    unfold DivData.statOf; rw [dite_eq_left hgood]
    exact stepOn_statQ hI.chartOK.1 _ _ _ fun rec hrec => (hI.recs rec hrec).1
  obtain ⟨hOKr, hnoner, hsetr, hlenr, hstepr, halr⟩ := resetChart_facts hI.chartOK
  obtain ⟨hf0, hf1⟩ := f_step_of H hI.step
  set st' := D.restart st s1 with hst'
  have hopt' : st'.opt = some ((D.statOf s1.rep s1.recs).1, D.medianOf (D.statOf s1.rep s1.recs).2) :=
    rfl
  have hrates_step : ∀ c, StepOn (geo (resetChart s1.chart)) (D.rates st'.opt c) :=
    D.rates_step (fun b => hstepr _ (hf0 b)) (fun b => hstepr _ (hf1 b)) (by
      intro Q c₀ h
      rw [hopt'] at h
      cases h
      exact hstepr _ hstepQ)
  refine ⟨?_, hnoner, designate_subset hC.des_C, designate_injOn hdes_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the invariant of the next attempt
    refine b1Inv_init (P := D.attP st') (X := D.attX V E st') hOKr hnoner
      (hsetr.trans hI.cover) hrates_step ?_ (fun j l => rfl) hI.rep
      ?_ hI.recCount ?_ hI.sep (fun j _ j' _ h => h) le_rfl ?_
    · intro s _
      exact D.sum_rates (H.sum₀ s.lo) (H.sum₁ s.lo) st'.opt
    · show r ≤ 2 * r; omega
    · intro rec hrec
      obtain ⟨hal, hsub, hmeas, hv, hw, hb⟩ := hI.recs rec hrec
      refine ⟨halr _ hal, hsub, hmeas, hv, hw, ?_⟩
      rw [hlenr]; exact hb
    · show D.order st'.opt ≠ []
      rw [hopt']
      simp [DivData.order, H.ordB_ne]
  · show 8 * (D.s + 1) ≤ 2 * r; omega
  · intro h; exact absurd h (by rw [hopt']; simp)
  · intro Q c₀ h
    rw [hopt'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hQ01, ?_, ?_⟩
    · show 7 * D.s + 8 < des'.card; omega
    · omega
    · show 2 * des'.card ≤ 2 * r; omega
    · show 7 * (2 * r) < 16 * des'.card; omega
    · show 2 * r ≤ 2 * D.thr; omega
    · show des'.card < D.thr; omega
    · rw [hmeq]; exact hqmem m.1 m.2
    · refine ⟨(D.statOf s1.rep s1.recs).2, fun j hj => ?_, ⟨m, hmed, hmeq.symm⟩, ?_, hqmem⟩
      · rw [hQint j hj]
      · intro i hi j hj hij
        have hiC := designate_subset hC.des_C hi
        have hjC := designate_subset hC.des_C hj
        exact hQsep i (H.C_sub hiC) j (H.C_sub hjC)
          (fun h => hij (designate_injOn hdes_inj hi hj h))
  · have := hC.fuel_bud; show 1 ≤ fuel; omega
  · have := hC.fuel_bud; show k + 2 ≤ fuel + 2 * r; omega
  · show (geo (resetChart s1.chart)).length + fuel * D.W E ≤ E.Nglob
    rw [hlenr]; exact hlen

end RestartStep

/-! ### The large-rank stop and the controller's specification -/

section ControllerSpec

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

/-- **At the large-rank stop** (lines 1764–1767) there are `r ≥ t` ordinary classes, the restored
bank meets the preconditions of Section B.3, and the statistic has a central empty gap of width at
least `d / (k + 1)` with at least a third of the representatives on each side. -/
lemma b3_ready (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {fuel : ℕ} (hC : InvC V D E st (fuel + 1))
    {s1 : B1State k (DColor Base D.p)} (hI : B1Inv V (D.attP st) (D.attX V E st) s1)
    (hthr : D.thr ≤ numClasses D.pos s1.rep + st.des.card) :
    st.des.card ≤ numClasses D.pos s1.rep ∧
    D.GapOK s1.rep (D.b3In s1).q ((D.b3In s1).lo, (D.b3In s1).hi) ∧
    ChartOK V (D.b3In s1).chart ∧ (∀ s ∈ geo (D.b3In s1).chart, s.own = none) ∧
    (∀ j ∈ D.pos, (D.b3In s1).q j * (V j).val (chartSet (geo (D.b3In s1).chart)) =
      ∫ x in chartSet (geo (D.b3In s1).chart), (D.b3In s1).Q x ∂(V j).measure) := by
  classical
  have hdes_inj : Set.InjOn s1.rep st.des := by
    intro i hi j hj hij
    exact hC.des_inj hi hj (hI.refinesRep i (H.C_sub (hC.des_C hi)) j (H.C_sub (hC.des_C hj)) hij)
  have ht : st.des.card ≤ numClasses D.pos s1.rep := by
    unfold numClasses
    rw [← Finset.card_image_of_injOn hdes_inj]
    exact Finset.card_le_card (Finset.image_subset_image (hC.des_C.trans H.C_sub))
  have hr2 : 2 ≤ numClasses D.pos s1.rep := by have := H.thr_ge; omega
  have hlen := len_after_attempt H hC hI
  have hgood := goodCoef_exists H hI (by nlinarith [Nat.zero_le (fuel * D.W E)]) hr2
  have hrecs1 : ∀ rec ∈ s1.recs, rec.set ⊆ E.U ∧ MeasurableSet rec.set ∧
      ∀ j ∈ D.pos, rec.val j = (V j).val rec.set / D.tot j := fun rec hrec =>
    ⟨(hI.recs rec hrec).2.1, (hI.recs rec hrec).2.2.1, (hI.recs rec hrec).2.2.2.1⟩
  obtain ⟨-, hQint, hQsep⟩ := statOf_spec D hgood hrecs1 H.tot_pos
  have hd : 0 < D.d := by
    rw [H.d_eq]
    have : (0 : ℝ) < P0 E.L₀ k := by
      unfold P0; have : (2 : ℝ) ≤ E.L₀ := by exact_mod_cast H.L₀_ge
      positivity
    exact div_pos H.η_pos (pow_pos this _)
  have hgap : ∃ lh, D.GapOK s1.rep (D.statOf s1.rep s1.recs).2 lh := by
    obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := exists_central_subgap (Buyer := Fin k)
      (D.statOf s1.rep s1.recs).2 (D.pos.image s1.rep) (by unfold numClasses at hr2; exact hr2) hd
      (by
        intro a ha b hb hab
        obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.mp hb
        refine hQsep _ (hI.rep.mem ja hja) _ (hI.rep.mem jb hjb) ?_
        rw [hI.rep.idem ja hja, hI.rep.idem jb hjb]; exact hab)
    refine ⟨(lo, hi), h1, ?_, h3, h4, h5⟩
    simpa using h2
  obtain ⟨hOKr, hnoner, hsetr, -, -, -⟩ := resetChart_facts hI.chartOK
  refine ⟨ht, Classical.epsilon_spec hgap, hOKr, hnoner, fun j hj => ?_⟩
  show (D.statOf s1.rep s1.recs).2 j * (V j).val (chartSet (geo (resetChart s1.chart))) =
    ∫ x in chartSet (geo (resetChart s1.chart)), (D.statOf s1.rep s1.recs).1 x ∂(V j).measure
  rw [hsetr, hI.cover]
  show _ * (V j).val E.U = ∫ x in E.U, _ ∂(V j).measure
  rw [← H.tot_eq, hQint j hj]

/-- The query count spent before the current attempt. -/
def AccOK (D : DivData k Base) (E : DivEnv k (DColor Base D.p)) (st : DivState k (DColor Base D.p))
    (acc : ℕ) : Prop :=
  (st.opt = none → acc = 0) ∧ (st.opt.isSome → acc ≤ D.firstCost E + 3 * E.σ * E.κ * st.bud)

/-- The attempt run from a controller state costs at most the first-attempt budget, or `3 σ κ`
times the budget after a restart. -/
lemma attempt_cost_cases (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {fuel : ℕ} (hC : InvC V D E st fuel) {acc m : ℕ}
    (hacc : AccOK D E st acc) (hm : m ≤ b1Cost (D.attP st) (D.attX V E st) (D.attSt st)) :
    acc + m ≤ D.firstCost E + 6 * E.σ * E.κ * (if st.opt.isSome then st.bud else 0) ∧
      (st.opt.isSome → acc + m ≤ D.firstCost E + 6 * E.σ * E.κ * st.bud) ∧
      (st.opt = none → acc + m ≤ D.firstCost E) := by
  have hc := (le_trans hm (attempt_cost_le H st))
  have hR : (D.attP st).Rmax = (D.attP st).cap + st.des.card := rfl
  have hcap : (D.attP st).cap ≤ st.bud := min_le_left _ _
  have hcapp : (D.attP st).cap ≤ D.p := (min_le_right _ _).trans (min_le_left _ _)
  cases hopt : st.opt with
  | none =>
      obtain ⟨hdes, hbud⟩ := hC.first hopt
      have hacc0 := hacc.1 hopt
      have hRle : (D.attP st).Rmax ≤ 8 * min (1 + min D.p D.s) D.thr := by
        rw [hR, hdes, Finset.card_empty]
        have : (D.attP st).cap ≤ 8 * (D.s + 1) := hbud ▸ hcap
        have hct : (D.attP st).cap ≤ D.thr := (min_le_right _ _).trans (min_le_right _ _)
        omega
      have hm' : m ≤ D.firstCost E := by
        unfold DivData.firstCost
        calc m ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := hc
          _ ≤ 2 * E.σ * E.κ * (8 * min (1 + min D.p D.s) D.thr) := Nat.mul_le_mul_left _ hRle
          _ = 16 * E.σ * E.κ * min (1 + min D.p D.s) D.thr := by ring
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
        IsEmpty.forall_iff, forall_const, true_and]
      constructor <;> omega
  | some qc =>
      obtain ⟨Q, c₀⟩ := qc
      have hRF := hC.restart Q c₀ hopt
      have hacc1 := hacc.2 (by simp [hopt])
      have hm' : m ≤ 3 * E.σ * E.κ * st.bud := by
        calc m ≤ 2 * E.σ * E.κ * (D.attP st).Rmax := hc
          _ ≤ 2 * E.σ * E.κ * (st.bud + st.des.card) := by
              rw [hR]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hcap _)
          _ ≤ 3 * E.σ * E.κ * st.bud := by
              have := hRF.des_le
              have h2 : 2 * (st.bud + st.des.card) ≤ 3 * st.bud := by omega
              nlinarith [Nat.mul_le_mul_left (E.σ * E.κ) h2]
      simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, IsEmpty.forall_iff, and_true,
        forall_const]
      constructor <;> nlinarith

/-- **Section B.4 in `RWTree`** (the controller): from its invariant, the controller issues only
valid queries and, along every legal reply sequence, ends with a rounded division (all colors
granted by the last attempt, with the restart facts after a restart) or with the measured division
of Section B.3 on a central gap, using at most `DivCost` queries in total, counting the queries
`acc` already spent on this bank. -/
theorem spec_divLoop (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm) :
    ∀ (fuel : ℕ) (st : DivState k (DColor Base D.p)) (acc : ℕ), InvC V D E st fuel →
      AccOK D E st acc →
      SpecN V (fun out m => DivPost V D E Post3 out ∧ acc + m ≤ DivCost D E ePlus out)
        (divLoop D oracle sel b3 fuel st)
  | 0, _, _, hC, _ => absurd hC.fuel_pos (by omega)
  | fuel + 1, st, acc, hC, hacc => by
      have hopt01 : ∀ Q c₀, st.opt = some (Q, c₀) →
          (∀ y, Q y ∈ Icc (0 : ℝ) 1) ∧ c₀ ∈ Icc (0 : ℝ) 1 :=
        fun Q c₀ h => ⟨(hC.restart Q c₀ h).Q01, (hC.restart Q c₀ h).c01⟩
      have hH := b1Hyp_of_div H st (hC.des_C.trans H.C_sub) hopt01
      have hspec := SpecN.of_spec (spec_b1Attempt hH hC.b1)
      unfold divLoop
      refine SpecN.bind hspec fun res m₁ hres => ?_
      obtain ⟨hpost, hm₁⟩ := hres
      obtain ⟨hcost, hcost_some, hcost_none⟩ := attempt_cost_cases H hC hacc hm₁
      cases res with
      | done s1 =>
          obtain ⟨hI, hw⟩ := hpost
          refine SpecN.pure ⟨⟨hI, hw, hC.des_C, ?_, hC.first, hC.restart⟩, by
            simp only [DivCost]; omega⟩
          intro i hi j hj hij
          exact hC.des_inj hi hj (hI.refinesRep i (H.C_sub (hC.des_C hi)) j
            (H.C_sub (hC.des_C hj)) hij)
      | stopBud s1 =>
          obtain ⟨hI, hbud, hthr⟩ := hpost
          have hC' := inv_restart H hC hI hbud hthr
          have hacc' : AccOK D E (D.restart st s1) (acc + m₁) := by
            refine ⟨fun h => absurd h (by simp [DivData.restart]), fun _ => ?_⟩
            show acc + m₁ ≤ D.firstCost E + 3 * E.σ * E.κ * (2 * numClasses D.pos s1.rep)
            cases hopt : st.opt with
            | none =>
                have := hcost_none hopt
                nlinarith [Nat.zero_le (3 * E.σ * E.κ * (2 * numClasses D.pos s1.rep))]
            | some qc =>
                have h1 := hcost_some (by simp [hopt])
                have h2 : st.bud ≤ numClasses D.pos s1.rep := hbud.le
                nlinarith [Nat.mul_le_mul_left (6 * E.σ * E.κ) h2]
          exact (spec_divLoop H fuel _ _ hC' hacc').mono fun out m h =>
            ⟨h.1, by rw [← Nat.add_assoc]; exact h.2⟩
      | stopThr s1 =>
          obtain ⟨hI, hthr⟩ := hpost
          obtain ⟨ht, hgap, hOK, hnone, hint⟩ := b3_ready H hC hI hthr
          refine SpecN.bind (H.b3 (D.b3In s1) hOK hnone hint hgap.1
            fun j _ => hgap.2.2.1 j) fun out m₂ hout => SpecN.pure ⟨⟨hout.1, rfl, hI.rep, hgap, hthr, ht,
              hC.first, fun h => ?_⟩, ?_⟩
          · obtain ⟨⟨Q, c₀⟩, hqc⟩ := Option.isSome_iff_exists.mp h
            exact (hC.restart Q c₀ hqc).bud_thr
          · simp only [DivCost]
            have := hout.2
            omega
      | fuelOut s1 => exact absurd hpost id

end ControllerSpec

/-! ### The division from its first attempt -/

section DivisionTheorem

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

/-- The first state of a division: the bank `U` as recorded, all positive buyers in one class
represented by `r₀`, no designated readers, budget `8(s + 1)`, and no options (line 1735). -/
def DivData.initState (D : DivData k Base) (L : List (RPiece k (DColor Base D.p))) (r₀ : Fin k) :
    DivState k (DColor Base D.p) :=
  ⟨L, fun _ => r₀, [], ∅, 8 * (D.s + 1), none⟩

/-- The first state satisfies the invariant of the controller. -/
theorem invC_init (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {L : List (RPiece k (DColor Base D.p))} (hOK : ChartOK V L)
    (hnone : ∀ s ∈ geo L, s.own = none) (hU : chartSet (geo L) = E.U)
    (hstep : ∀ b, StepOn (geo L) (D.f₀ b)) {r₀ : Fin k} (hr₀ : r₀ ∈ D.pos)
    (hN : (geo L).length + (k + 2) * D.W E ≤ E.Nglob) :
    InvC V D E (D.initState L r₀) (k + 2) := by
  classical
  have hcls : numClasses D.pos (fun _ : Fin k => r₀) = 1 := by
    unfold numClasses
    rw [Finset.image_const ⟨r₀, hr₀⟩, Finset.card_singleton]
  obtain ⟨κ', hκ⟩ := H.f₁_shift
  have hf1 : ∀ b, StepOn (geo L) (D.f₁ b) := fun b s hs y hy => by
    rw [hκ, hκ, hstep b s hs y hy]
  refine ⟨?_, hnone, by simp [DivData.initState], by simp [DivData.initState],
    by simp [DivData.initState], fun _ => ⟨rfl, rfl⟩, fun Q c₀ h => absurd h (by simp [DivData.initState]),
    by omega, by simp [DivData.initState], hN⟩
  refine b1Inv_init (P := D.attP (D.initState L r₀)) (X := D.attX V E (D.initState L r₀)) hOK hnone
    hU (D.rates_step hstep hf1 (by simp [DivData.initState])) ?_ (fun j l => rfl)
    ⟨fun _ _ => hr₀, fun _ _ => rfl⟩ ?_ ?_ (by simp [DivData.initState])
    (fun j _ j' _ h => absurd rfl h) (fun j _ j' _ h => h) le_rfl ?_
  · intro s _; exact D.sum_rates (H.sum₀ s.lo) (H.sum₁ s.lo) none
  · show numClasses D.pos (fun _ : Fin k => r₀) ≤ 8 * (D.s + 1); omega
  · show 0 + 1 ≤ numClasses D.pos (fun _ : Fin k => r₀); omega
  · show D.order none ≠ []
    simp [DivData.order, H.ordB_ne]

/-- **Section B.4: a division in `RWTree`** with outcome-dependent query counts: from the recorded
bank, the controller ends with a rounded division or with the measured division of Section B.3,
using at most `DivCost` queries. -/
theorem spec_division (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {L : List (RPiece k (DColor Base D.p))} (hOK : ChartOK V L)
    (hnone : ∀ s ∈ geo L, s.own = none) (hU : chartSet (geo L) = E.U)
    (hstep : ∀ b, StepOn (geo L) (D.f₀ b)) {r₀ : Fin k} (hr₀ : r₀ ∈ D.pos)
    (hN : (geo L).length + (k + 2) * D.W E ≤ E.Nglob) :
    SpecN V (fun out m => DivPost V D E Post3 out ∧ m ≤ DivCost D E ePlus out)
      (divLoop D oracle sel b3 (k + 2) (D.initState L r₀)) :=
  (spec_divLoop H (k + 2) _ 0 (invC_init H hOK hnone hU hstep hr₀ hN)
    ⟨fun _ => rfl, fun h => absurd h (by simp [DivData.initState])⟩).mono
    fun out m h => ⟨h.1, by simpa using h.2⟩

/-- The charge of a division is at most the worst case when Section B.3 settles at most `k²`
comparisons. -/
lemma divCost_le_worst (hePlus : ∀ out, ePlus out ≤ k ^ 2) :
    ∀ out, DivPost V D E Post3 out → DivCost D E ePlus out ≤
      D.firstCost E + 12 * E.σ * E.κ * D.thr + (E.c₃ * (k * k ^ 2) + E.L₃) := by
  intro out hpost
  have hσκ : ∀ b, b ≤ 2 * D.thr → 6 * E.σ * E.κ * b ≤ 12 * E.σ * E.κ * D.thr := fun b hb => by
    nlinarith [Nat.mul_le_mul_left (6 * E.σ * E.κ) hb]
  cases out with
  | rounded st s1 =>
      simp only [DivCost]
      split_ifs with h
      · obtain ⟨⟨Q, c₀⟩, hqc⟩ := Option.isSome_iff_exists.mp h
        have := hσκ _ (hpost.2.2.2.2.2 Q c₀ hqc).bud_thr
        omega
      · omega
  | measured st s1 inp out =>
      simp only [DivCost]
      have h3 : E.c₃ * (k * ePlus out) ≤ E.c₃ * (k * k ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hePlus out))
      split_ifs with h
      · have := hσκ _ (hpost.2.2.2.2.2.2.2 h)
        omega
      · omega
  | fuelOut => exact absurd hpost id

/-- **Section B.4 via `RWTree.Spec`**: a division is a correct Robertson–Webb subroutine with the
worst-case query bound `16 σ κ (1 + min{p, s}) + 12 σ κ ⌈k^{0.95}⌉ + c₃ k³ + L₃`. -/
theorem spec_division_worst (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (hePlus : ∀ out, ePlus out ≤ k ^ 2)
    {L : List (RPiece k (DColor Base D.p))} (hOK : ChartOK V L)
    (hnone : ∀ s ∈ geo L, s.own = none) (hU : chartSet (geo L) = E.U)
    (hstep : ∀ b, StepOn (geo L) (D.f₀ b)) {r₀ : Fin k} (hr₀ : r₀ ∈ D.pos)
    (hN : (geo L).length + (k + 2) * D.W E ≤ E.Nglob) :
    RWTree.Spec V (DivPost V D E Post3)
      (D.firstCost E + 12 * E.σ * E.κ * D.thr + (E.c₃ * (k * k ^ 2) + E.L₃))
      (divLoop D oracle sel b3 (k + 2) (D.initState L r₀)) :=
  (spec_division H hOK hnone hU hstep hr₀ hN).to_spec fun out _m h =>
    ⟨h.1, h.2.trans (divCost_le_worst (V := V) (E := E) hePlus out h.1)⟩

end DivisionTheorem

/-! ## Section B.5: what each division costs -/

section B5Numerics

/-- `k^{45/16} log²(2k) ≤ 1024 k^{2.95}` for `k ≥ 1`, so the measured split's
`O(k^{45/16} log²(2k))` term is `o(k^{2.95})` (Section B.5, lines 1873–1876). -/
theorem rpow_mul_log_sq_le {x : ℝ} (hx : 1 ≤ x) :
    x ^ ((45 : ℝ) / 16) * (Real.log (2 * x)) ^ 2 ≤ 1024 * x ^ ((2.95 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h2x : 0 ≤ 2 * x := by linarith
  have hlog := Real.log_le_rpow_div h2x (by norm_num : (0 : ℝ) < 1 / 16)
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hpow : (2 * x) ^ ((1 : ℝ) / 16) ≤ 2 * x ^ ((1 : ℝ) / 16) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have : (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le _)
  have hlog' : Real.log (2 * x) ≤ 32 * x ^ ((1 : ℝ) / 16) := by
    calc Real.log (2 * x) ≤ (2 * x) ^ ((1 : ℝ) / 16) / (1 / 16) := hlog
      _ = 16 * (2 * x) ^ ((1 : ℝ) / 16) := by ring
      _ ≤ 16 * (2 * x ^ ((1 : ℝ) / 16)) := by linarith
      _ = 32 * x ^ ((1 : ℝ) / 16) := by ring
  have hsq : (Real.log (2 * x)) ^ 2 ≤ 1024 * x ^ ((1 : ℝ) / 8) := by
    have h1 : (Real.log (2 * x)) ^ 2 ≤ (32 * x ^ ((1 : ℝ) / 16)) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlog' 2
    have h2 : (32 * x ^ ((1 : ℝ) / 16)) ^ 2 = 1024 * x ^ ((1 : ℝ) / 8) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 16)) 2, ← Real.rpow_mul hx0.le]
      norm_num
    linarith
  have hx1 : x ^ ((45 : ℝ) / 16) * x ^ ((1 : ℝ) / 8) ≤ x ^ ((2.95 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpos : 0 ≤ x ^ ((45 : ℝ) / 16) := Real.rpow_nonneg hx0.le _
  calc x ^ ((45 : ℝ) / 16) * (Real.log (2 * x)) ^ 2
      ≤ x ^ ((45 : ℝ) / 16) * (1024 * x ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hsq hpos
    _ = 1024 * (x ^ ((45 : ℝ) / 16) * x ^ ((1 : ℝ) / 8)) := by ring
    _ ≤ 1024 * x ^ ((2.95 : ℝ)) := by linarith



/-- `k^{2.95} ≤ k² ⌈k^{0.95}⌉`. -/
lemma rpow_295_le (k : ℕ) : (k : ℝ) ^ ((2.95 : ℝ)) ≤ (k : ℝ) ^ 2 * (⌈(k : ℝ) ^ ((0.95 : ℝ))⌉₊ : ℝ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) ^ ((2.95 : ℝ)) = (k : ℝ) ^ 2 * (k : ℝ) ^ ((0.95 : ℝ)) := by
    rw [show (2.95 : ℝ) = (2 : ℕ) + 0.95 by norm_num]
    rcases hk.lt_or_eq with hk' | hk'
    · rw [Real.rpow_add hk', Real.rpow_natCast]
    · rw [← hk', Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- **Inherited parent work is paid by a child that keeps its prescribed parts** (lines
1884–1888): the child has `k > v/2` buyers and more than `t/3` of them on each side. -/
lemma inherited_paid_prescribed {v kc sc t : ℕ} (hv : v < 2 * kc) (hs : t < 3 * sc) :
    v ^ 2 * t ≤ 12 * kc ^ 2 * sc := by
  have h1 : v ^ 2 ≤ 4 * kc ^ 2 := by nlinarith
  have h2 : t ≤ 3 * sc := hs.le
  nlinarith [Nat.mul_le_mul h1 h2]

/-- **Inherited parent work is paid by a child whose plan a large-rank stop replaces** (lines
1888–1890): then `t < v^{0.95}` and the actual smaller side has at least `k^{0.95}/6` buyers. -/
lemma inherited_paid_measured {v kc t sm : ℕ} (hv : v < 2 * kc) (ht : (t : ℝ) < (v : ℝ) ^ ((0.95 : ℝ)))
    (hsm : (kc : ℝ) ^ ((0.95 : ℝ)) ≤ 6 * sm) : v ^ 2 * t ≤ 48 * kc ^ 2 * sm := by
  have hvR : (v : ℝ) ≤ 2 * kc := by exact_mod_cast hv.le
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hpow : (v : ℝ) ^ ((0.95 : ℝ)) ≤ 2 * (kc : ℝ) ^ ((0.95 : ℝ)) := by
    calc (v : ℝ) ^ ((0.95 : ℝ)) ≤ (2 * (kc : ℝ)) ^ ((0.95 : ℝ)) :=
          Real.rpow_le_rpow hv0 hvR (by norm_num)
      _ = (2 : ℝ) ^ ((0.95 : ℝ)) * (kc : ℝ) ^ ((0.95 : ℝ)) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ 2 * (kc : ℝ) ^ ((0.95 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          calc (2 : ℝ) ^ ((0.95 : ℝ)) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have htR : (t : ℝ) ≤ 12 * sm := by linarith
  have hv2 : (v : ℝ) ^ 2 ≤ 4 * (kc : ℝ) ^ 2 := by nlinarith
  have : (v : ℝ) ^ 2 * t ≤ 48 * (kc : ℝ) ^ 2 * sm := by
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc (v : ℝ) ^ 2 * t ≤ 4 * (kc : ℝ) ^ 2 * (12 * sm) :=
          mul_le_mul hv2 htR h0 (by positivity)
      _ = 48 * (kc : ℝ) ^ 2 * sm := by ring
  exact_mod_cast this

end B5Numerics

/-! ### The charge of a division (Section B.5, lines 1855–1880) -/

section B5Costs

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ}

/-- The smaller side of a measured split, among the positive buyers. -/
noncomputable def sMeas (D : DivData k Base) (inp : B3In k (DColor Base D.p)) : ℕ :=
  min (D.pos.filter (fun j => inp.q j ≤ inp.lo)).card (D.pos.filter (fun j => inp.hi ≤ inp.q j)).card

/-- The `s` of the actual division: the planned one for a rounded division, the smaller measured
side for a measured one. -/
noncomputable def sEff (D : DivData k Base) : DivOutcome k (DColor Base D.p) Out → ℕ
  | .rounded _ _ => D.s
  | .measured _ _ inp _ => sMeas D inp
  | .fuelOut => 0

/-- The charges `e₊` of Section B.3 (zero on a rounded return). -/
def ePlusOf (ePlus : Out → ℕ) : DivOutcome k (DColor Base D.p) Out → ℕ
  | .measured _ _ _ out => ePlus out
  | _ => 0

/-- The restart work passed to the prescribed division of the largest child: the number `t` of
designated buyers after a restart. -/
def tCharge : DivOutcome k (DColor Base D.p) Out → ℕ
  | .rounded st _ => if st.opt.isSome then st.des.card else 0
  | _ => 0

/-- **Both sides of a measured split are large** (lines 1876–1878): at the large-rank stop there
are at least `⌈k^{0.95}⌉ / 2` classes, and each side of the central gap holds a third of their
representatives. -/
lemma thr_le_six_sMeas {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    {inp : B3In k (DColor Base D.p)} {out : Out}
    (hpost : DivPost V D E Post3 (.measured st s1 inp out)) : D.thr ≤ 6 * sMeas D inp := by
  classical
  obtain ⟨-, rfl, hrep, hgap, hthr, ht, -, -⟩ := hpost
  obtain ⟨-, -, -, hlo, hhi⟩ := hgap
  have hsub : ∀ P : Fin k → Prop, [DecidablePred P] →
      ((D.pos.image s1.rep).filter P).card ≤ (D.pos.filter P).card := by
    intro P _
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha1
    exact Finset.mem_filter.mpr ⟨hrep.mem j hj, ha2⟩
  have h1 := hsub (fun a => (D.b3In s1).q a ≤ (D.b3In s1).lo)
  have h2 := hsub (fun a => (D.b3In s1).hi ≤ (D.b3In s1).q a)
  unfold numClasses at hthr ht
  unfold sMeas
  simp only at hlo hhi h1 h2 ⊢
  omega

/-- **The charge of a division** (Section B.5): with `σ ≤ σ₀ k`, `κ ≤ κ₀ k` (Lemma A.5 and the
`O(k)` colors), and `L₃ ≤ c_L k² ⌈k^{0.95}⌉` (by `rpow_mul_log_sq_le` and `rpow_295_le`), a
division costs at most `C₁ k² (1 + min{p, s}) + c₃ k e₊ + 14 σ₀ κ₀ k² t`, where `s` is the actual
smaller side and the last term is the restart work charged to the prescribed division of the
largest child. -/
theorem divCost_charge {σ₀ κ₀ cL : ℕ} (hσ : E.σ ≤ σ₀ * k) (hκ : E.κ ≤ κ₀ * k)
    (hL₃ : E.L₃ ≤ cL * k ^ 2 * D.thr) {out : DivOutcome k (DColor Base D.p) Out}
    (hpost : DivPost V D E Post3 out) :
    DivCost D E ePlus out ≤ (6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀) * k ^ 2 * (1 + min D.p (sEff D out)) +
      E.c₃ * (k * ePlusOf ePlus out) + 14 * σ₀ * κ₀ * k ^ 2 * tCharge out := by
  have hσκ : E.σ * E.κ ≤ σ₀ * κ₀ * k ^ 2 := by
    calc E.σ * E.κ ≤ (σ₀ * k) * (κ₀ * k) := Nat.mul_le_mul hσ hκ
      _ = σ₀ * κ₀ * k ^ 2 := by ring
  set A := σ₀ * κ₀ * k ^ 2 with hA
  cases out with
  | rounded st s1 =>
      simp only [DivCost, sEff, ePlusOf, tCharge, mul_zero, add_zero]
      have hF : D.firstCost E ≤ 16 * A * (1 + min D.p D.s) := by
        unfold DivData.firstCost
        have : min (1 + min D.p D.s) D.thr ≤ 1 + min D.p D.s := min_le_left _ _
        rw [show 16 * E.σ * E.κ = 16 * (E.σ * E.κ) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hσκ) this
      split_ifs with h
      · obtain ⟨⟨Q, c₀⟩, hqc⟩ := Option.isSome_iff_exists.mp h
        have hRF := hpost.2.2.2.2.2 Q c₀ hqc
        have h1 := hRF.bud_le
        have h2 : 6 * E.σ * E.κ * st.bud ≤ 14 * A * st.des.card := by
          have : 6 * st.bud ≤ 14 * st.des.card := by omega
          calc 6 * E.σ * E.κ * st.bud = (E.σ * E.κ) * (6 * st.bud) := by ring
            _ ≤ A * (14 * st.des.card) := Nat.mul_le_mul hσκ this
            _ = 14 * A * st.des.card := by ring
        have h3 : 16 * A * (1 + min D.p D.s) ≤
            (6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀) * k ^ 2 * (1 + min D.p D.s) := by
          rw [hA]; apply Nat.mul_le_mul_right; nlinarith
        have h4 : 14 * A * st.des.card = 14 * σ₀ * κ₀ * k ^ 2 * st.des.card := by rw [hA]; ring
        omega
      · have h3 : 16 * A * (1 + min D.p D.s) ≤
            (6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀) * k ^ 2 * (1 + min D.p D.s) := by
          rw [hA]; apply Nat.mul_le_mul_right; nlinarith
        omega
  | measured st s1 inp out =>
      have hsm := thr_le_six_sMeas hpost
      have hsp : sMeas D inp ≤ D.p := by
        unfold sMeas DivData.p
        exact (min_le_left _ _).trans (Finset.card_filter_le _ _)
      simp only [DivCost, sEff, ePlusOf, tCharge, mul_zero, add_zero]
      have hmin : min D.p (sMeas D inp) = sMeas D inp := min_eq_right hsp
      rw [hmin]
      have hF : D.firstCost E ≤ 16 * (A * D.thr) := by
        unfold DivData.firstCost
        rw [show 16 * E.σ * E.κ = 16 * (E.σ * E.κ) by ring, show 16 * (A * D.thr) = 16 * A * D.thr by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hσκ) (min_le_right _ _)
      have hB : 6 * E.σ * E.κ * (if st.opt.isSome then st.bud else 0) ≤ 12 * (A * D.thr) := by
        split_ifs with h
        · have := hpost.2.2.2.2.2.2.2 h
          calc 6 * E.σ * E.κ * st.bud = (E.σ * E.κ) * (6 * st.bud) := by ring
            _ ≤ A * (12 * D.thr) := Nat.mul_le_mul hσκ (by omega)
            _ = 12 * (A * D.thr) := by ring
        · simp
      have hL : E.L₃ ≤ cL * k ^ 2 * D.thr := hL₃
      have htot : 28 * (A * D.thr) + cL * k ^ 2 * D.thr ≤
          (6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀) * k ^ 2 * (1 + sMeas D inp) := by
        have : D.thr ≤ 6 * (1 + sMeas D inp) := by omega
        calc 28 * (A * D.thr) + cL * k ^ 2 * D.thr = (28 * σ₀ * κ₀ + cL) * k ^ 2 * D.thr := by
              rw [hA]; ring
          _ ≤ (28 * σ₀ * κ₀ + cL) * k ^ 2 * (6 * (1 + sMeas D inp)) := Nat.mul_le_mul_left _ this
          _ ≤ _ := by nlinarith
      omega
  | fuelOut => exact absurd hpost id

/-- **Section B.5: the amortized cost of a division, including inherited parent work** (lines
1847–1891). A receiving child with `k > v/2` buyers divides its positive bank immediately
(`p = k`). If it keeps its prescribed parts, each has more than `t/3` buyers; if a large-rank stop
replaces the plan, then `t < v^{0.95}`. Either way, the parent's restart work `14 σ₀ κ₀ v² t` plus
the division's own queries are at most `C (k² (1 + min{p, s}) ) + c₃ k e₊`, up to the restart work
`14 σ₀ κ₀ k² t'` that this division passes on to its own largest child. -/
theorem amortized_division_cost {σ₀ κ₀ cL : ℕ} (hσ : E.σ ≤ σ₀ * k) (hκ : E.κ ≤ κ₀ * k)
    (hL₃ : E.L₃ ≤ cL * k ^ 2 * D.thr) (hthrk : (k : ℝ) ^ ((0.95 : ℝ)) ≤ D.thr)
    {out : DivOutcome k (DColor Base D.p) Out} (hpost : DivPost V D E Post3 out)
    {m : ℕ} (hm : m ≤ DivCost D E ePlus out) {v t : ℕ} (hv : v < 2 * k) (hpk : D.p = k)
    (hpaid : (∀ st s1, out = .rounded st s1 → t < 3 * D.s) ∧
      (∀ st s1 inp o, out = .measured st s1 inp o → (t : ℝ) < (v : ℝ) ^ ((0.95 : ℝ)))) :
    m + 14 * σ₀ * κ₀ * (v ^ 2 * t) ≤
      (6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀ + 672 * σ₀ * κ₀) * k ^ 2 *
          (1 + min D.p (sEff D out)) +
        E.c₃ * (k * ePlusOf ePlus out) + 14 * σ₀ * κ₀ * k ^ 2 * tCharge out := by
  have hcharge := divCost_charge (ePlus := ePlus) hσ hκ hL₃ hpost
  set C₁ := 6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀
  have hinh : v ^ 2 * t ≤ 48 * k ^ 2 * min D.p (sEff D out) := by
    cases out with
    | rounded st s1 =>
        have ht := hpaid.1 st s1 rfl
        have h1 := inherited_paid_prescribed (kc := k) hv ht
        have hsk : D.s ≤ D.p := by rw [hpk]; exact Nat.sub_le _ _
        simp only [sEff]
        rw [min_eq_right hsk]; nlinarith
    | measured st s1 inp o =>
        have ht := hpaid.2 st s1 inp o rfl
        have hsm := thr_le_six_sMeas hpost
        have hsmR : (k : ℝ) ^ ((0.95 : ℝ)) ≤ 6 * (sMeas D inp : ℝ) :=
          hthrk.trans (by exact_mod_cast hsm)
        have h1 := inherited_paid_measured hv ht hsmR
        have hsp : sMeas D inp ≤ D.p := by
          unfold sMeas DivData.p
          exact (min_le_left _ _).trans (Finset.card_filter_le _ _)
        simp only [sEff]
        rw [min_eq_right hsp]; exact h1
    | fuelOut => exact absurd hpost id
  have h2 : 14 * σ₀ * κ₀ * (v ^ 2 * t) ≤ 672 * σ₀ * κ₀ * k ^ 2 * (1 + min D.p (sEff D out)) := by
    calc 14 * σ₀ * κ₀ * (v ^ 2 * t) ≤ 14 * σ₀ * κ₀ * (48 * k ^ 2 * min D.p (sEff D out)) :=
          Nat.mul_le_mul_left _ hinh
      _ ≤ 672 * σ₀ * κ₀ * k ^ 2 * (1 + min D.p (sEff D out)) := by nlinarith
  have h3 : (C₁ + 672 * σ₀ * κ₀) * k ^ 2 * (1 + min D.p (sEff D out)) =
      C₁ * k ^ 2 * (1 + min D.p (sEff D out)) + 672 * σ₀ * κ₀ * k ^ 2 * (1 + min D.p (sEff D out)) := by
    ring
  omega

end B5Costs

/-! ## Section B.4: from a successful restart to the child's prescribed division -/

section OptionsToChild

variable {PB PT ι Fr : Type*} [Fintype PB] [DecidableEq PB] [Fintype PT] [DecidableEq PT]
  [DecidableEq ι]

/-- **The attached pieces from the option families** (lines 1803–1813): buyer `i` values buyer
`j`'s second piece at `raw i (second j)` and primary piece at `raw i (prim j)`; the primary's
adjusted price is `adjPrice (prim j)` and its family is `primX j`. -/
noncomputable def AugmentData.ofOptions (O : OptionData PB) (G : BipOpenGraph PB PT) (M : PB ≃ PT)
    (part : PB → ι) (Bas : PB → PT → ℝ) (FrV : PB → Fr → ℝ) (FrOpen : PB → Fr → Prop)
    (γ₀ : ℝ) : AugmentData PB PT ι Fr :=
  ⟨G, M, part, Bas, FrV, FrOpen, fun i j => O.raw i (O.second j), fun i j => O.raw i (O.prim j),
    fun j => O.adjPrice (O.prim j), O.primX, O.η, γ₀, O.g⟩

omit [Fintype PT] [DecidableEq PT] [DecidableEq ι] in
/-- **The second piece moves with the base; the primary piece with the buyer** (lines 1801–1816):
the option families of Section B.4 supply every hypothesis of the augmented rematch on the
attached pieces, and rounded bases within `η` of supported targets with outside margins above
`20 γ₀` supply the base hypotheses. -/
theorem AugmentData.ofOptions_valid {O : OptionData PB} (hO : O.Valid)
    (hX0 : ∀ i a, 0 ≤ O.X i a) (hY0 : ∀ i a, 0 ≤ O.Y i a) {G : BipOpenGraph PB PT}
    {M : PB ≃ PT} {part : PB → ι} {Bas T : PB → PT → ℝ} {FrV : PB → Fr → ℝ}
    {FrOpen : PB → Fr → Prop} {γ₀ : ℝ} (hM : ∀ i, (i, M i) ∈ G.edges)
    (hBas : ∀ i l, |Bas i l - T i l| ≤ O.η)
    (hT_within : ∀ i l, (i, l) ∈ G.edges → part (M.symm l) = part i → T i l ≤ T i (M i))
    (hT_out : ∀ i l, (i, l) ∈ G.edges → part (M.symm l) ≠ part i → T i l + 20 * γ₀ ≤ T i (M i))
    (hFr : ∀ i f, FrOpen i f → FrV i f + 20 * γ₀ ≤ T i (M i)) :
    (AugmentData.ofOptions O G M part Bas FrV FrOpen γ₀).Valid := by
  have hraw0 : ∀ i c, 0 ≤ O.raw i c := fun i c => by
    unfold OptionData.raw; split_ifs
    · exact hX0 i c.2
    · exact hY0 i c.2
  have hη : 0 ≤ O.η := hO.δ_nonneg.trans hO.δ_le_η
  have hb : ∀ i l, Bas i l ≤ T i l + O.η ∧ T i l - O.η ≤ Bas i l := fun i l => by
    have := abs_le.mp (hBas i l); constructor <;> linarith
  refine ⟨hη, ?_, hM, ?_, ?_, ?_, fun i j => hraw0 i _, fun i j => hraw0 i _,
    fun i j => OptionData.raw_sub_raw_second_le hO i _, fun i j => ?_,
    fun j j' => OptionData.adjPrice_sub_le hO _ _⟩
  · have : 0 < O.g := by
      unfold OptionData.g
      have := hO.card_pos
      have : (0 : ℝ) < Fintype.card PB := by exact_mod_cast this
      exact div_pos (mul_pos hO.Λ_pos hO.d_pos) (by positivity)
    exact this.le
  · intro i l hil hp
    have h1 := hT_within i l hil hp
    have h2 := hb i l; have h3 := hb i (M i)
    show Bas i l - Bas i (M i) ≤ 2 * O.η
    linarith
  · intro i l hil hp
    have h1 := hT_out i l hil hp
    have h2 := hb i l; have h3 := hb i (M i)
    show Bas i l + 20 * γ₀ - 2 * O.η ≤ Bas i (M i)
    linarith
  · intro i f hf
    have h1 := hFr i f hf
    have h3 := hb i (M i)
    show FrV i f + 20 * γ₀ - 2 * O.η ≤ Bas i (M i)
    linarith
  · show O.raw i (O.prim j) - O.adjPrice (O.prim j) +
        (if O.primX j ≠ O.primX i then O.g / 2 else 0) ≤ O.raw i (O.prim i) - O.adjPrice (O.prim i)
    have := OptionData.raw_sub_adjPrice_le_prim hO i (O.prim j)
    rwa [OptionData.pd3_prim_fst, OptionData.pd3_prim_fst] at this

/-- **Passing the division to the child** (Section B.4, lines 1771–1835): after a successful
restart, all `2p` option copies are used once; each primary side contains more than `t/3` members
of the largest part `C`; after the second pieces are attached and the bases rematched within each
part, the combined subsidies support the new matching with the full `g/2` advantage across
families, have range and actual within-part shortfalls at most `R = (9k + 6)η`, and every open
outside comparison trails by more than `18 γ₀`, which covers any one outside bank worth
`γ₀ + η`; the child parameter satisfies `Λ^{15} ≥ Λ_C^{30}`, the change of units costs at most
`τ_{|C|} Λ^{15}`, the advantage left exceeds `4 Λ^{15}`, the shifted subsidies spend less than
`1/4` of the child's bank, and the pre-grant shortfall in child units is at most
`2 (9k + 6) Λ^{10}`. -/
theorem child_prescribed_division {O : OptionData PB} (hO : O.Valid)
    (hX0 : ∀ i a, 0 ≤ O.X i a) (hY0 : ∀ i a, 0 ≤ O.Y i a) {G : BipOpenGraph PB PT}
    {M : PB ≃ PT} {part : PB → ι} {Bas T : PB → PT → ℝ} {FrV : PB → Fr → ℝ}
    {FrOpen : PB → Fr → Prop} {L₀ D₀ k kC : ℕ} {γ₀ : ℝ} (hγ : 0 < γ₀) (hL : 1000 ≤ L₀)
    (hD : 8 ≤ D₀) (hk : 1 ≤ k) (hpk : Fintype.card PB ≤ k) (hΛ : O.Λ = Lam L₀ D₀ k)
    (hη : O.η = O.Λ ^ 10 * γ₀) (hM : ∀ i, (i, M i) ∈ G.edges)
    (hBas : ∀ i l, |Bas i l - T i l| ≤ O.η)
    (hT_within : ∀ i l, (i, l) ∈ G.edges → part (M.symm l) = part i → T i l ≤ T i (M i))
    (hT_out : ∀ i l, (i, l) ∈ G.edges → part (M.symm l) ≠ part i → T i l + 20 * γ₀ ≤ T i (M i))
    (hFr : ∀ i f, FrOpen i f → FrV i f + 20 * γ₀ ≤ T i (M i))
    (C : Finset PB) (s : ℕ) (hC : (Finset.univ \ C).card ≤ s) (ht : 7 * s + 8 < O.Des.card)
    (hkC1 : 1 ≤ kC) (hkCk : k < 2 * kC) (hkCle : kC ≤ k) :
    let A := AugmentData.ofOptions O G M part Bas FrV FrOpen γ₀
    Function.Bijective (Sum.elim O.prim O.second) ∧
    (O.Des.card < 3 * (C.filter (fun i => O.primX i = true)).card ∧
      O.Des.card < 3 * (C.filter (fun i => O.primX i = false)).card) ∧
    (∀ i l, (i, l) ∈ A.withinGraph.edges →
      A.finVal i l + A.combinedSubsidy l +
          (if A.fam (A.augRematch.symm l) ≠ A.fam i then A.g / 2 else 0) ≤
        A.finVal i (A.augRematch i) + A.combinedSubsidy (A.augRematch i)) ∧
    (∀ l l', A.combinedSubsidy l - A.combinedSubsidy l' ≤ (9 * (k : ℝ) + 6) * O.η) ∧
    (∀ i l, (i, l) ∈ A.withinGraph.edges →
      A.finVal i l - A.finVal i (A.augRematch i) ≤ (9 * (k : ℝ) + 6) * O.η) ∧
    (∀ i l, (i, l) ∈ G.edges → part (M.symm l) ≠ part i →
      A.finVal i l + 18 * γ₀ < A.finVal i (A.augRematch i)) ∧
    (∀ i f, FrOpen i f → FrV i f + 18 * γ₀ < A.finVal i (A.augRematch i)) ∧
    γ₀ + O.η < 18 * γ₀ ∧
    Lam L₀ D₀ kC ^ 30 ≤ Lam L₀ D₀ k ^ 15 ∧
    20 * (k : ℝ) ^ 2 * O.Λ ^ 20 ≤ tauK kC * O.Λ ^ 15 ∧
    4 * O.Λ ^ 15 < O.Λ ^ 12 / (32 * Fintype.card PB) - 2 * (20 * (k : ℝ) ^ 2 * O.Λ ^ 20) ∧
    (k : ℝ) * (9 * k + 6) * O.Λ ^ 10 < 1 / 4 ∧
    (9 * (k : ℝ) + 6) * O.η / (γ₀ - O.η) ≤ 2 * (9 * (k : ℝ) + 6) * O.Λ ^ 10 := by
  intro A
  obtain ⟨hΛpos, hΛhalf, hsm1, hsm2, hsm3, hsm4⟩ := Lam_small hL hD hk
  rw [← hΛ] at hΛpos hΛhalf hsm1 hsm2 hsm3 hsm4
  have hA := AugmentData.ofOptions_valid (Fr := Fr) hO hX0 hY0 hM hBas hT_within hT_out hFr
  obtain ⟨-, hsupp, ⟨-, hrange⟩, hshort, hout, hfr⟩ := AugmentData.augment_rematch_spec A hA
  have hη0 : 0 ≤ O.η := hO.δ_nonneg.trans hO.δ_le_η
  have hcardR : (Fintype.card PB : ℝ) ≤ k := by exact_mod_cast hpk
  have hRle : (9 * (Fintype.card PB : ℝ) + 6) * O.η ≤ (9 * (k : ℝ) + 6) * O.η :=
    mul_le_mul_of_nonneg_right (by linarith) hη0
  have hRle' : (9 * (Fintype.card PB : ℝ) + 15) * O.η ≤ (9 * (k : ℝ) + 15) * O.η :=
    mul_le_mul_of_nonneg_right (by linarith) hη0
  have hmargin := margin_after_rematch_gt (k := k) hγ hsm4
  rw [← hη] at hmargin
  have hAη : A.η = O.η := rfl
  have hAγ : A.γ₀ = γ₀ := rfl
  refine ⟨(OptionData.second_pieces_spec hO).1,
    OptionData.des_card_lt_three_mul_sides hO C s hC ht, hsupp,
    fun l l' => (hrange l l').trans (by rw [hAη]; exact hRle),
    fun i l hil => (hshort i l hil).trans (by rw [hAη]; exact hRle),
    fun i l hil hp => ?_, fun i f hf => ?_, ?_, Lam_pow_thirty_child_le (by omega) hkC1 hkCk,
    unit_error_le_tauK_mul hkC1 hkCle hΛpos.le hsm3, ?_, hsm1, ?_⟩
  · have := hout i l hil hp
    rw [hAη, hAγ] at this
    linarith
  · have := hfr i f hf
    rw [hAη, hAγ] at this
    change FrV i f + 20 * γ₀ - (9 * (Fintype.card PB : ℝ) + 15) * O.η ≤ _ at this
    linarith
  · rw [hη]; exact outside_bank_lt_margin hγ hΛpos.le hΛhalf
  · exact prescribed_advantage_gt hO.card_pos hpk hΛpos (by
      have := hsm2; exact this)
  · rw [hη]; exact child_pregrant_shortfall_le hγ hΛpos.le hΛhalf

end OptionsToChild

/-! ## Section B.4: the rounded options after a restart -/

section RoundedOptions

variable {k : ℕ} {Base : Type} [DecidableEq Base] {Out : Type}
variable {V : Fin k → CakeValuation} {D : DivData k Base}
  {E : DivEnv k (DColor Base D.p)} {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
  {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
    List (ℝ → ℝ)}
  {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
  {ePlus : Out → ℕ} {Adm : ℕ → Prop}

/-- The option copy of `Fin (card pos)` as a color of the division. -/
def DivData.optColor (D : DivData k Base) (x : Bool) (a : Fin (Fintype.card D.pos)) :
    DColor Base D.p :=
  .inr (x, Fin.cast (Fintype.card_coe D.pos) a)

/-- **The rounded options** (lines 1773–1786): the normalized values `v_i(copy) / v_i(U)` of the
`X` and `Y` copies granted by the last attempt, the means `q_i` of the statistic, the median score
`c₀`, and the designated buyers. -/
noncomputable def DivData.optionData (V : Fin k → CakeValuation) (D : DivData k Base)
    (s1 : B1State k (DColor Base D.p)) (q : Fin k → ℝ) (c₀ η δ : ℝ) (des : Finset (Fin k)) :
    OptionData D.pos where
  X := fun i a => (V i).val (grantOf s1 (D.optColor true a)) / D.tot i
  Y := fun i a => (V i).val (grantOf s1 (D.optColor false a)) / D.tot i
  q := fun i => q i
  c₀ := c₀
  Λ := D.Λ
  η := η
  δ := δ
  d := D.d
  Des := des.subtype (· ∈ D.pos)

omit [DecidableEq Base] in
lemma optColor_mem_order (D : DivData k Base) (Q : ℝ → ℝ) (c₀ : ℝ) (x : Bool)
    (a : Fin (Fintype.card D.pos)) : D.optColor x a ∈ D.order (some (Q, c₀)) := by
  unfold DivData.optColor DivData.order DivData.optList
  cases x <;> simp

omit [DecidableEq Base] in
/-- The intended total of an option copy: `∫_U Λ (1 ± (Q - c₀)/4) dv_j = Λ v_j(U) (1 ± (q_j - c₀)/4)`. -/
lemma integral_optRate (D : DivData k Base) {Q : ℝ → ℝ} {c₀ : ℝ} {U : Set ℝ} (j : Fin k)
    (hQ : IntegrableOn Q U (V j).measure) (x : Bool) {q tot : ℝ}
    (hq : q * tot = ∫ y in U, Q y ∂(V j).measure) (htot : tot = (V j).val U) :
    ∫ y in U, D.optRate Q c₀ x y ∂(V j).measure =
      D.Λ * tot * (1 + (if x then 1 else -1) * (q - c₀) / 4) := by
  have hc : IntegrableOn (fun _ : ℝ => D.Λ * (1 - (if x then 1 else -1) * c₀ / 4)) U (V j).measure :=
    integrableOn_const (measure_ne_top _ _)
  have heq : (fun y => D.optRate Q c₀ x y) = fun y =>
      D.Λ * (1 - (if x then 1 else -1) * c₀ / 4) + (D.Λ * (if x then 1 else -1) / 4) * Q y := by
    ext y; unfold DivData.optRate; ring
  rw [heq, integral_add hc (hQ.const_mul _), setIntegral_const,
    integral_const_mul (D.Λ * (if x then 1 else -1) / 4) Q, ← hq, smul_eq_mul]
  simp only [CakeValuation.val] at htot
  rw [← htot]
  ring

/-- **The rounded options are valid** (lines 1773–1793): with thresholds `(∑ B_c) e_o ≤ η` and
`(∑ B_c) e_f ≤ δ`, every positive buyer values each `X` copy within `η` (`δ` if designated) of
`Λ(1 + (q_i - c₀)/4)` and each `Y` copy of `Λ(1 - (q_i - c₀)/4)`; `c₀` is the median score and
the designated buyers are separated by `d`. -/
theorem optionData_valid (H : DivHyp V D E oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost V D E Post3 (.rounded st s1)) {Q : ℝ → ℝ} {c₀ : ℝ}
    (hopt : st.opt = some (Q, c₀)) {q : Fin k → ℝ}
    (hq : ∀ j ∈ D.pos, q j * D.tot j = ∫ x in E.U, Q x ∂(V j).measure)
    (hmed : ∃ m, IsRankMedian D.pos q m ∧ q m = c₀)
    (hsep : ∀ i ∈ st.des, ∀ j ∈ st.des, i ≠ j → D.d ≤ |q i - q j|)
    {η δ : ℝ} (hδ0 : 0 ≤ δ) (hδη : δ ≤ η) (hΛ : 0 < D.Λ)
    (hηacc : (((D.order st.opt).map E.Bc).sum : ℝ) * D.eO ≤ η)
    (hδacc : (((D.order st.opt).map E.Bc).sum : ℝ) * D.eF ≤ δ)
    (hpsep : 4 * δ < 3 * D.Λ * D.d / 8) (hpg : D.Λ * D.d / 8 ≤ η) :
    (D.optionData V s1 q c₀ η δ st.des).Valid := by
  classical
  obtain ⟨hI, hw, hdesC, -, -, hRF⟩ := hpost
  have hRF' := hRF Q c₀ hopt
  have hopt01 : ∀ Q' c₀', st.opt = some (Q', c₀') →
      (∀ y, Q' y ∈ Icc (0 : ℝ) 1) ∧ c₀' ∈ Icc (0 : ℝ) 1 := by
    intro Q' c₀' h
    rw [hopt] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hRF'.Q01, hRF'.c01⟩
  have H1 := b1Hyp_of_div H st (hdesC.trans H.C_sub) hopt01
  obtain ⟨hacc, haccD⟩ := b1_done_accuracy H1 hI hw hηacc hδacc
  have hdes_pos : st.des ⊆ D.pos := hdesC.trans H.C_sub
  -- the statistic is integrable on `U`
  have hQint : ∀ j, IntegrableOn Q E.U (V j).measure := by
    intro j
    have hst := hI.step (D.optColor true ⟨0, by
      have := hRF'.many
      have hc : 0 < st.des.card := by omega
      have : st.des.card ≤ Fintype.card D.pos := by
        rw [Fintype.card_coe]; exact Finset.card_le_card hdes_pos
      omega⟩)
    have hst' : StepOn (geo s1.chart) (D.rates (some (Q, c₀)) (D.optColor true ⟨0, by
        have := hRF'.many
        have hc : 0 < st.des.card := by omega
        have : st.des.card ≤ Fintype.card D.pos := by
          rw [Fintype.card_coe]; exact Finset.card_le_card hdes_pos
        omega⟩)) := by
      have := hst; simp only [DivData.attP] at this; rwa [hopt] at this
    have hQstep : StepOn (geo s1.chart) Q := by
      intro s hs y hy
      have h : D.optRate Q c₀ true y = D.optRate Q c₀ true s.lo := hst' s hs y hy
      simp only [DivData.optRate, ↓reduceIte, one_mul] at h
      have h' := mul_left_cancel₀ hΛ.ne' h
      linarith
    have := (integral_eq_stepSum (F := Q) V j hI.chartOK.1 hQstep).1
    rwa [hI.cover] at this
  have hcard : 1 ≤ Fintype.card D.pos := by
    have := hRF'.many
    rw [Fintype.card_coe]
    have := Finset.card_le_card hdes_pos
    omega
  have hval : ∀ (x : Bool) (i : D.pos) (a : Fin (Fintype.card D.pos)),
      |(V i).val (grantOf s1 (D.optColor x a)) / D.tot i -
          D.Λ * (1 + (if x then 1 else -1) * (q i - c₀) / 4)| ≤
        (D.optionData V s1 q c₀ η δ st.des).err i := by
    intro x i a
    have hi := i.2
    have ht := H.tot_pos i hi
    have hO : (D.attX V E st).O i (D.optColor x a) =
        D.Λ * D.tot i * (1 + (if x then 1 else -1) * (q i - c₀) / 4) := by
      show ∫ y in E.U, D.rates st.opt (D.optColor x a) y ∂(V i).measure = _
      rw [hopt]
      exact integral_optRate D i (hQint i) x (hq i hi) (H.tot_eq i)
    have hbound : |(V i).val (grantOf s1 (D.optColor x a)) - (D.attX V E st).O i (D.optColor x a)| ≤
        (D.optionData V s1 q c₀ η δ st.des).err i * D.tot i := by
      unfold OptionData.err DivData.optionData
      simp only [Finset.mem_subtype]
      rw [H.tot_eq]
      split_ifs with hid
      · exact haccD i hid _ (by
          show D.optColor x a ∈ D.order st.opt; rw [hopt]; exact optColor_mem_order D Q c₀ x a)
      · exact hacc i hi _ (by
          show D.optColor x a ∈ D.order st.opt; rw [hopt]; exact optColor_mem_order D Q c₀ x a)
    rw [hO] at hbound
    rw [show (V i).val (grantOf s1 (D.optColor x a)) / D.tot i -
        D.Λ * (1 + (if x then 1 else -1) * (q i - c₀) / 4) =
        ((V i).val (grantOf s1 (D.optColor x a)) -
          D.Λ * D.tot i * (1 + (if x then 1 else -1) * (q i - c₀) / 4)) / D.tot i by
      field_simp, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hbound
  obtain ⟨m, hm, hmq⟩ := hmed
  refine ⟨hcard, hδ0, hδη, hΛ, ?_, fun i a => ?_, fun i a => ?_, ?_, ?_, ?_, hpsep, hpg⟩
  · show 0 < D.d
    rw [H.d_eq]
    have : (0 : ℝ) < P0 E.L₀ k := by
      unfold P0; have : (2 : ℝ) ≤ E.L₀ := by exact_mod_cast H.L₀_ge
      positivity
    exact div_pos H.η_pos (pow_pos this _)
  · have := hval true i a
    simp only [↓reduceIte, one_mul] at this
    exact this
  · have := hval false i a
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    show |(V i).val (grantOf s1 (D.optColor false a)) / D.tot i -
      D.Λ * (1 - (q i - c₀) / 4)| ≤ _
    rw [show D.Λ * (1 - (q i - c₀) / 4) = D.Λ * (1 + -1 * (q i - c₀) / 4) by ring]
    exact this
  · show (Finset.univ.filter (fun i : D.pos => q i < c₀)).card < (Fintype.card D.pos + 1) / 2
    rw [← hmq]; exact hm.1
  · show (Fintype.card D.pos + 1) / 2 ≤ (Finset.univ.filter (fun i : D.pos => q i ≤ c₀)).card
    rw [← hmq]; exact hm.2
  · intro i hi j hj hij
    simp only [DivData.optionData, Finset.mem_subtype] at hi hj
    exact hsep i hi j hj (fun h => hij (Subtype.ext h))

/-- **The option pieces handed to distinct buyers are disjoint** (line 1816): all `2p` copies are
used once, and the grants of distinct colors are disjoint. -/
theorem option_pieces_disjoint {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost V D E Post3 (.rounded st s1)) {O : OptionData D.pos} (hO : O.Valid) :
    ∀ u w : D.pos ⊕ D.pos, u ≠ w →
      Disjoint (grantOf s1 (D.optColor (Sum.elim O.prim O.second u).1 (Sum.elim O.prim O.second u).2))
        (grantOf s1 (D.optColor (Sum.elim O.prim O.second w).1 (Sum.elim O.prim O.second w).2)) := by
  intro u w huw
  refine disjoint_ownSet hpost.1.chartOK.1 ?_
  intro h
  apply huw
  apply (OptionData.second_pieces_spec hO).1.1
  simp only [DivData.optColor, Sum.inr.injEq, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.cast_injective _ h.2)

end RoundedOptions

/-! ## Section B.4: the bounded-population branch and the null rows -/

section SmallAndNull

variable {k : ℕ} {Color : Type} [DecidableEq Color]
variable {V : Fin k → CakeValuation} {P : B1Params k Color} {X : B1Ctx k Color}
  {oracle : RoundIn k Color → RWTree k RoundOut}
  {sel : List Color → List (Piece Color) → List (ℝ → ℝ)} {Adm : ℕ → Prop}

/-- **Below the absolute size cutoff** (lines 1832–1834) the rounding is applied directly with every
positive buyer as a listed reader: all positive buyers are designated (one class, budget `k`,
threshold `2k + 2`), so no test can fail, no stop can occur, and the attempt grants all colors with
accuracy `η = (∑_c B_c) e_o` for every positive buyer, using at most `b1Cost` queries, a quantity
bounded in terms of the cutoff. -/
theorem small_population_rounding (H : B1Hyp V P X oracle sel Adm) (hdes : P.des = P.pos)
    (hbud : P.bud = k) (hthr : P.thr = 2 * k + 2) {st : B1State k Color} (hI : B1Inv V P X st) :
    RWTree.Spec V (fun res => ∃ st', res = .done st' ∧ B1Inv V P X st' ∧ st'.waiting = [])
      (b1Cost P X st) (b1Loop P oracle sel (pot P st + 1) st) := by
  have hposk : P.pos.card ≤ k := by simpa using Finset.card_le_univ P.pos
  refine (spec_b1Attempt H hI).mono_post fun res hres => ?_
  cases res with
  | done st' => exact ⟨st', rfl, hres⟩
  | stopThr st' =>
      exfalso
      have h1 := hres.2
      have h2 := numClasses_le_card P.pos st'.rep
      rw [hthr, hdes] at h1
      omega
  | stopBud st' =>
      exfalso
      have h1 := hres.2.1
      have h2 := numClasses_le_card P.pos st'.rep
      rw [hbud] at h1
      omega
  | fuelOut _ => exact absurd hres id

omit [DecidableEq Color] in
/-- The query bound of the bounded-population branch depends only on the cutoff `K₀`. -/
lemma b1Cost_le_of_small {K₀ : ℕ} (hk : k < K₀) (hdes : P.des = P.pos) (hbud : P.bud = k)
    (hcost : ∀ B B' R R', B ≤ B' → R ≤ R' → X.cost B R ≤ X.cost B' R')
    (hends : ∀ B B' R R', B ≤ B' → R ≤ R' → X.ends B R ≤ X.ends B' R')
    (hBc : ∀ c, X.Bc c ≤ X.Bmax) (st : B1State k Color) :
    b1Cost P X st ≤ (st.waiting.length + K₀ + 1) *
      (X.cost X.Bmax (2 * K₀) + K₀ * X.ends X.Bmax (2 * K₀)) := by
  have hposk : P.pos.card ≤ k := by simpa using Finset.card_le_univ P.pos
  have hR : P.Rmax ≤ 2 * K₀ := by
    unfold B1Params.Rmax B1Params.cap
    rw [hdes, hbud]
    have : min k (min P.pos.card P.thr) ≤ k := min_le_left _ _
    omega
  have hIC : ∀ B, B ≤ X.Bmax → iterCost P X B ≤ X.cost X.Bmax (2 * K₀) + K₀ * X.ends X.Bmax (2 * K₀) :=
    fun B hB => add_le_add (hcost _ _ _ _ hB hR)
      (Nat.mul_le_mul hk.le (hends _ _ _ _ hB hR))
  unfold b1Cost
  have h1 : (st.waiting.map fun c => iterCost P X (X.Bc c)).sum ≤
      st.waiting.length * (X.cost X.Bmax (2 * K₀) + K₀ * X.ends X.Bmax (2 * K₀)) := by
    have := List.sum_le_length_nsmul (st.waiting.map fun c => iterCost P X (X.Bc c))
      (X.cost X.Bmax (2 * K₀) + K₀ * X.ends X.Bmax (2 * K₀))
      (fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        exact hIC _ (hBc c))
    simpa using this
  have h2 : (P.cap + 1 - numClasses P.pos st.rep) ≤ K₀ + 1 := by
    have : P.cap ≤ k := by unfold B1Params.cap; rw [hbud]; exact min_le_left _ _
    omega
  have h3 := Nat.mul_le_mul h2 (hIC X.Bmax le_rfl)
  nlinarith

/-- **All rows null** (line 1837): every buyer values the bank at zero, so the whole bank can be
handed to any title without queries and without changing any comparison. -/
theorem all_null_division {U : Set ℝ} (hnull : ∀ i, (V i).val U = 0) :
    RWTree.Spec V (fun Y : Set ℝ => Y = U ∧ ∀ i, ∀ Z ⊆ Y, (V i).val Z = 0) 0
      (.pure U : RWTree k (Set ℝ)) :=
  .pure ⟨rfl, fun i Z hZ => le_antisymm ((hnull i) ▸ (V i).val_mono hZ) ((V i).val_nonneg Z)⟩

/-- **A frozen part's bank** (lines 1837–1838): the outside guards of more than `18 γ₀` let one
frozen title take the whole bank of its part, which a positive buyer values at most `γ₀ + η`,
while every null buyer values it at zero. -/
theorem frozen_bank_guard {own frozen bank γ₀ η : ℝ} (hguard : frozen + 18 * γ₀ < own)
    (hbank : bank ≤ γ₀ + η) (hη : γ₀ + η < 18 * γ₀) : frozen + bank < own := by
  linarith

end SmallAndNull

end PhysicalDivision

end LeanCubic.UpperBound
