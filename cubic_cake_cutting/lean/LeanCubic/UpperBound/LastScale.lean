import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import LeanCubic.UpperBound.CyclePacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Appendix C.4: Return and Degree Halving at the Last Scale (Lemma C.5)

This module formalizes Appendix C.4 ("Completing the two trial allocations at the last scale",
Lemma C.5, `res:C.5`, PDF pp. 41–43, lines 2135–2262) of *Optimal Query Complexity of Exact
Envy-Free Cake Cutting*, together with the parts of Sections F.5 and G.4 that it specializes.

At the last scale the reference reader measures all new cake, so supporting subsidies and an equal
share of the surplus give an exact modeled allocation. The audit then checks that allocation in the
incoming measures.

## Main results

1. **Completing the working slots** (Section 1):
   `boosted_slot_completion` raises the nominated scores by `ℓ = u H_Z / N⁴` (`N = 1000k`), keeps the
   optimum, pays with total subsidy at most `k³ (τ₀ v_r(W₁) + ℓ) < v_r(W₁)`, and cuts `W₁` with the
   `RWTree` subroutine `cutGrants` (`k - 1` cut queries) so that the matched title is an exact modeled
   favorite leading every nominated rival by `ℓ`. `plain_slot_completion` completes `W₂` with zero
   modeled shortfall. `normalized_slot_completion` identifies the grants with Section 3.1's
   `commonReaderGrant`.
2. **Ordinary placements** (Section 2): `comparable_stock_placement` (Lemma C.2 sites, losses at
   least `η / (1000k²)`, reorientation error `mq`, affordable payment on `C`),
   `fine_stock_window_checks` and `fine_stock_marks_payable` (`u = q / N⁶`, `h = u / (32N⁴)`, marks
   paid on `C` at threshold `h / 2`), `wrongBit_title_public` and
   `surviving_monochromatic_separates` (grouped calls), and `private_depot_placement` (Lemma C.1 with
   a common depot: `m` public incidences or a split).
3. **The decision table with `E = ∅`** (Section 3): `empty_bank_completion`,
   `failed_rebalancing_crop_share`, `successful_rebalancing_bank`, `empty_chart_share_ranges`,
   `funded_signal_range`,
   `unfunded_reserve_share`, and `private_price_payment` (the weighted deletions of Lemma D.1).
4. **Degree halving** (Section 4): `funded_exchange_degree_halving`, with the two-column comparison
   `exchange_score_comparison`, `pay_pruned_edges` and `pay_low_readers`.
5. **Cost** (Section 5): `minDegree_depot_mul_le`, `genuine_entrance_cost`,
   `enclosed_entrance_cost` and `last_scale_cost`.

`lemma_C_5_last_scale_return` packages all of these as the statement of Lemma C.5.

## Imports

`Subsidies` and `PrivateFit` both declare `BipOpenGraph.rowMax`, so no module can import both. This
module imports `Subsidies` (raised tables, minimum subsidies, common-reader allocation) and takes the
output of Lemma D.1 (`PrivateFit.lean`, `OptimalPrivateFit.exists_payable_subset`) as the hypothesis
of `private_price_payment`: a set of incidences of reciprocal-degree weight greater than `1/8` and
forcing loss at least `b_H`.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

namespace LastScale

open BipOpenGraph

/-! ## The graph that survives a payment -/

section SurvivingGraph

variable {Buyer Title : Type*}

open scoped Classical in
/-- The candidate successor graph of a funded exchange (lines 2226–2228): the entry graph `G` with
every edge of baseline forcing loss at least `ζ` omitted. -/
noncomputable def survivingGraph [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (ζ : ℝ) : BipOpenGraph Buyer Title :=
  G.filterEdges (fun e => ¬ G.HasForcingLossAtLeast hM A ζ e.1 e.2)

lemma mem_survivingGraph_edges [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {ζ : ℝ} {e : Buyer × Title} :
    e ∈ (survivingGraph G hM A ζ).edges ↔
      e ∈ G.edges ∧ ¬ G.HasForcingLossAtLeast hM A ζ e.1 e.2 := by
  simp [survivingGraph, BipOpenGraph.filterEdges]

lemma survivingGraph_readers_subset [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {ζ : ℝ} (l : Title) :
    (survivingGraph G hM A ζ).readers l ⊆ G.readers l := by
  intro i hi
  rw [mem_readers, mem_survivingGraph_edges] at hi
  exact G.mem_readers.mpr hi.1

lemma survivingGraph_perfectMatchings_subset [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {ζ : ℝ} :
    (survivingGraph G hM A ζ).perfectMatchings ⊆ G.perfectMatchings := by
  intro M hMs
  rw [mem_perfectMatchings] at hMs ⊢
  intro i
  exact (mem_survivingGraph_edges.mp (hMs i)).1

/-- Each surviving edge has a matching of baseline loss less than `ζ`, and all edges of that
matching survive (lines 2229–2230). -/
lemma exists_low_loss_matching_of_mem_surviving [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) {ζ : ℝ} {e : Buyer × Title}
    (he : e ∈ (survivingGraph G hM A ζ).edges) :
    ∃ M₀ ∈ (survivingGraph G hM A ζ).perfectMatchings,
      M₀ e.1 = e.2 ∧ G.maxMatchingScore hM A - ζ < matchingScore A M₀ := by
  rw [mem_survivingGraph_edges] at he
  obtain ⟨_, hnot⟩ := he
  unfold HasForcingLossAtLeast at hnot
  push Not at hnot
  obtain ⟨M₀, hM₀, hlt⟩ := hnot
  obtain ⟨hM₀G, hM₀e⟩ := G.mem_matchingsThrough.mp hM₀
  refine ⟨M₀, ?_, hM₀e, by linarith⟩
  rw [mem_perfectMatchings]
  intro i
  rw [mem_survivingGraph_edges]
  refine ⟨(G.mem_perfectMatchings.mp hM₀G) i, fun hloss => ?_⟩
  have hle := hloss M₀ (G.mem_matchingsThrough.mpr ⟨hM₀G, rfl⟩)
  linarith

/-- A maximum-weight matching survives the omission of all edges of forcing loss at least `ζ > 0`. -/
lemma max_matching_mem_surviving [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hMmem : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A) {ζ : ℝ} (hζ : 0 < ζ) :
    M ∈ (survivingGraph G hM A ζ).perfectMatchings := by
  rw [mem_perfectMatchings]
  intro i
  rw [mem_survivingGraph_edges]
  exact ⟨(G.mem_perfectMatchings.mp hMmem) i, G.max_matching_not_hasForcingLoss hM hMmem hopt hζ i⟩

/-- A graph with a perfect matching that is not connected splits into a balanced division along
its components. -/
theorem hasDivision_of_not_connected [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] {G' : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    (hM : M ∈ G'.perfectMatchings) (hnc : ¬ G'.toSimpleGraph.Connected) :
    G'.HasDivision := by
  classical
  have hMe : ∀ i, (i, M i) ∈ G'.edges := G'.mem_perfectMatchings.mp hM
  let bv : Buyer ⊕ Title → Buyer := fun v => Sum.elim id M.symm v
  have hbv : ∀ v, G'.toSimpleGraph.Reachable v (Sum.inl (bv v)) := by
    intro v
    cases v with
    | inl i => exact SimpleGraph.Reachable.refl _
    | inr l =>
        apply SimpleGraph.Adj.reachable
        show (M.symm l, l) ∈ G'.edges
        simpa using hMe (M.symm l)
  have hnotpre : ¬ G'.toSimpleGraph.Preconnected := by
    intro hpre
    exact hnc ((SimpleGraph.connected_iff _).mpr ⟨hpre, inferInstance⟩)
  simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
  obtain ⟨u, v, huv⟩ := hnotpre
  let b : Buyer → Bool := fun i => decide (G'.toSimpleGraph.Reachable (Sum.inl (bv u)) (Sum.inl i))
  refine G'.hasDivision_of_monochromatic hM (b := b) ⟨bv u, bv v, ?_⟩ ?_
  · have h1 : b (bv u) = true := by simp [b]
    have h2 : b (bv v) = false := by
      simp only [b, decide_eq_false_iff_not]
      intro hr
      exact huv ((hbv u).trans (hr.trans (hbv v).symm))
    rw [h1, h2]
    decide
  · intro l i₁ hi₁ i₂ hi₂
    have hr₁ : G'.toSimpleGraph.Reachable (Sum.inl i₁) (Sum.inr l) :=
      SimpleGraph.Adj.reachable (show (i₁, l) ∈ G'.edges from G'.mem_readers.mp hi₁)
    have hr₂ : G'.toSimpleGraph.Reachable (Sum.inl i₂) (Sum.inr l) :=
      SimpleGraph.Adj.reachable (show (i₂, l) ∈ G'.edges from G'.mem_readers.mp hi₂)
    simp only [b]
    rw [decide_eq_decide]
    exact ⟨fun h => h.trans (hr₁.trans hr₂.symm), fun h => h.trans (hr₂.trans hr₁.symm)⟩

/-- In the surviving graph every edge lies on a perfect matching, so it is elementary exactly when
it is connected (line 2230: "If the successor is disconnected, pay for these deletions and divide"). -/
theorem survivingGraph_isElementary_iff [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (ζ : ℝ) :
    (survivingGraph G hM A ζ).IsElementary ↔ (survivingGraph G hM A ζ).toSimpleGraph.Connected := by
  refine ⟨fun h => h.1, fun hconn => ⟨hconn, fun e he => ?_⟩⟩
  obtain ⟨M₀, hM₀, hM₀e, -⟩ := exists_low_loss_matching_of_mem_surviving G hM A he
  exact ⟨M₀, hM₀, hM₀e⟩

open scoped Classical in
/-- **Paying for the pruned edges** (lines 2226–2230): every omitted edge has forcing loss at least
`ζ > 0`, so the raised-table minimum subsidies of an optimal matching support it with slack at least
`ζ / |Buyer|` at every omitted edge, and the optimal matching lies in the surviving graph. -/
theorem pay_pruned_edges [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    [Nonempty Buyer] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ M ∈ (survivingGraph G hM A ζ).perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      G.IsSupportingSubsidy A M
        (G.minSubsidy (raisedTable A (G.edges.filter (fun e =>
          G.HasForcingLossAtLeast hM A ζ e.1 e.2)) ζ) M) ∧
      ∀ e ∈ G.edges.filter (fun e => G.HasForcingLossAtLeast hM A ζ e.1 e.2),
        ζ / (Fintype.card Buyer : ℝ) ≤ supportSlack A M
          (G.minSubsidy (raisedTable A (G.edges.filter (fun e =>
            G.HasForcingLossAtLeast hM A ζ e.1 e.2)) ζ) M) e.1 e.2 := by
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A
  have hloss : ∀ i l, (i, l) ∈ G.edges.filter (fun e => G.HasForcingLossAtLeast hM A ζ e.1 e.2) →
      G.HasForcingLossAtLeast hM A ζ i l := fun i l h => (Finset.mem_filter.mp h).2
  refine ⟨M, max_matching_mem_surviving G hM A hMm hopt hζ, hopt,
    G.isSupportingSubsidy_raisedTable_minSubsidy hM A hMm hopt hζ hloss, fun e he => ?_⟩
  exact G.supportSlack_raisedTable_minSubsidy hM A hMm hopt hζ (Finset.filter_subset _ _) hloss he

end SurvivingGraph

/-! ## Section 1: Completing the working slots at the last scale -/

section SlotCompletion

/-! ### Raising the nominated scores -/

variable {Buyer Title : Type*}

/-- Raising by `k ℓ` in `raisedTable` (`k = |Buyer|`) raises each designated score by exactly `ℓ`. -/
lemma raisedTable_card_mul [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    [Nonempty Buyer] (A : Buyer → Title → ℝ) (D : Finset (Buyer × Title)) (ℓ : ℝ)
    (i : Buyer) (l : Title) :
    raisedTable A D ((Fintype.card Buyer : ℝ) * ℓ) i l = A i l + if (i, l) ∈ D then ℓ else 0 := by
  have hk : (Fintype.card Buyer : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [raisedTable]
  split_ifs
  · rw [mul_div_cancel_left₀ ℓ hk]
  · rfl

/-- A matching gains at most `k ℓ` from raising designated scores by `ℓ`. -/
lemma matchingScore_raisedTable_le [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    [Nonempty Buyer] (A : Buyer → Title → ℝ) (D : Finset (Buyer × Title)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (M : Buyer ≃ Title) :
    matchingScore (raisedTable A D ((Fintype.card Buyer : ℝ) * ℓ)) M ≤
      matchingScore A M + (Fintype.card Buyer : ℝ) * ℓ := by
  unfold matchingScore
  simp only [raisedTable_card_mul, Finset.sum_add_distrib]
  have h : (∑ i : Buyer, (if (i, M i) ∈ D then ℓ else 0)) ≤ ∑ _i : Buyer, ℓ :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- A forcing loss of at least `h₂` is a forcing loss of at least any `h₁ ≤ h₂`. (A copy of
`BipOpenGraph.hasForcingLossAtLeast_mono` from `PrivateFit.lean`, which cannot be imported here.) -/
lemma hasForcingLossAtLeast_mono' [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) {i : Buyer} {l : Title}
    (hloss : G.HasForcingLossAtLeast hM A h₂ i l) :
    G.HasForcingLossAtLeast hM A h₁ i l := by
  intro M' hM'
  have h := hloss M' hM'
  linarith

/-! ### Supporting subsidies plus an equal share of the surplus -/

/-- The grant of title `l` in a working slot of reference value `vW` (Section 3.1, lines 310–315):
its supporting subsidy plus an equal share of what the subsidies leave. -/
noncomputable def slotGrant [Fintype Title] (k : ℕ) (vW : ℝ) (p : Title → ℝ) (l : Title) : ℝ :=
  p l + (vW - ∑ l' : Title, p l') / (k : ℝ)

/-- Supporting subsidies of total at most `vW` and an equal share of the surplus give nonnegative
grants of total `vW`, under which the matched title is an exact modeled favorite and leads every
rival of slack at least `ℓ` by at least `ℓ`. -/
theorem slotGrant_properties [Fintype Buyer] [Fintype Title] {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} {p : Title → ℝ} {k : ℕ}
    (hk : Fintype.card Buyer = k) (hk1 : 1 ≤ k) {vW : ℝ}
    (hp : G.IsSupportingSubsidy A M p) (hP : ∑ l : Title, p l ≤ vW) :
    (∀ l, 0 ≤ slotGrant k vW p l) ∧
    (∑ l : Title, slotGrant k vW p l = vW) ∧
    (∀ i l, (i, l) ∈ G.edges → A i l + slotGrant k vW p l ≤ A i (M i) + slotGrant k vW p (M i)) ∧
    (∀ i l {ℓ : ℝ}, ℓ ≤ supportSlack A M p i l →
      A i l + slotGrant k vW p l + ℓ ≤ A i (M i) + slotGrant k vW p (M i)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcard : (Fintype.card Title : ℝ) = k := by
    rw [← hk]; exact_mod_cast (Fintype.card_congr M).symm
  refine ⟨fun l => ?_, ?_, fun i l hil => ?_, fun i l ℓ hℓ => ?_⟩
  · have := hp.1 l
    have : 0 ≤ (vW - ∑ l' : Title, p l') / (k : ℝ) := div_nonneg (by linarith) hkpos.le
    unfold slotGrant
    linarith
  · simp only [slotGrant, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    rw [mul_div_cancel₀ _ hkpos.ne']
    ring
  · have := hp.2 i l hil
    unfold slotGrant
    linarith
  · unfold supportSlack at hℓ
    unfold slotGrant
    linarith

/-- In units of the slot (`vW = 1` after normalization) the slot grants are the common-reader
grants of Section 3.1: `slotGrant k vW p l / vW` is `commonReaderGrant (p / vW) l`. So
`commonReader_exact_allocation` applies to the normalized table `A / vW`. -/
theorem slotGrant_div_eq_commonReaderGrant [Fintype Buyer] [Fintype Title] {k : ℕ}
    (hk : Fintype.card Buyer = k) {vW : ℝ} (hvW : 0 < vW) (p : Title → ℝ) (l : Title) :
    slotGrant k vW p l / vW = commonReaderGrant (Buyer := Buyer) (fun l' => p l' / vW) l := by
  subst hk
  unfold slotGrant commonReaderGrant
  rw [← Finset.sum_div]
  field_simp

/-- The normalized form of the slot completion: dividing the scores and the subsidies by `vW`, the
common-reader allocation of Section 3.1 gives the matched title an exact favorite in every row. -/
theorem normalized_slot_completion [Fintype Buyer] [Fintype Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} {p : Title → ℝ}
    {vW : ℝ} (hvW : 0 < vW) (hp : G.IsSupportingSubsidy A M p) (hP : ∑ l : Title, p l ≤ vW) :
    (∀ l : Title, 0 ≤ commonReaderGrant (Buyer := Buyer) (fun l' => p l' / vW) l) ∧
    (∑ l : Title, commonReaderGrant (Buyer := Buyer) (fun l' => p l' / vW) l = 1) ∧
    (∀ i l, (i, l) ∈ G.edges →
      A i l / vW + commonReaderGrant (Buyer := Buyer) (fun l' => p l' / vW) l ≤
        A i (M i) / vW + commonReaderGrant (Buyer := Buyer) (fun l' => p l' / vW) (M i)) := by
  have hpn : G.IsSupportingSubsidy (fun i l => A i l / vW) M (fun l => p l / vW) := by
    refine ⟨fun l => div_nonneg (hp.1 l) hvW.le, fun i l hil => ?_⟩
    have h := hp.2 i l hil
    have h' := div_le_div_of_nonneg_right h hvW.le
    rw [add_div, add_div] at h'
    exact h'
  have hPn : ∑ l : Title, p l / vW ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hvW]
    exact hP
  exact commonReader_exact_allocation hpn hPn

/-! ### Cutting the grants on the working slot -/

/-- Cut the slot `(x, b]` into consecutive grants for the titles of `ls`, in order, in the measure
of the reference reader `r`. Each title but the last receives the prefix of value `grant l` (with the
cut point clipped at `b`), and the last title receives the rest of the slot. -/
noncomputable def cutGrants {n : ℕ} {T : Type} [DecidableEq T] (r : Fin n) (grant : T → ℝ)
    (b : ℝ) : ℝ → List T → RWTree n (T → Set ℝ)
  | _, [] => .pure (fun _ => ∅)
  | x, [l] => .pure (fun l' => if l' = l then Set.Ioc x b else ∅)
  | x, l :: l₂ :: ls => .cut r x (grant l) (fun y =>
      (cutGrants r grant b (min y b) (l₂ :: ls)).bind
        (fun f => .pure (fun l' => if l' = l then Set.Ioc x (min y b) else f l')))

lemma val_Ioc_add_val_Ioc (v : CakeValuation) {x c b : ℝ} (hxc : x ≤ c) (hcb : c ≤ b) :
    v.val (Set.Ioc x c) + v.val (Set.Ioc c b) = v.val (Set.Ioc x b) := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hxc hcb, v.val_union_disjoint _ measurableSet_Ioc]
  exact Set.Ioc_disjoint_Ioc.mpr (by rw [min_eq_left hcb, max_eq_right hxc])

lemma val_Ioc_eq_val_Icc (v : CakeValuation) {x y : ℝ} (hxy : x ≤ y) :
    v.val (Set.Ioc x y) = v.val (Set.Icc x y) := by
  apply le_antisymm (v.val_mono Set.Ioc_subset_Icc_self)
  have hU : Set.Icc x y = {x} ∪ Set.Ioc x y := by
    rw [Set.singleton_union, Set.insert_left_Ioc hxy]
  calc v.val (Set.Icc x y) = v.val ({x} ∪ Set.Ioc x y) := by rw [hU]
    _ ≤ v.val {x} + v.val (Set.Ioc x y) := MeasureTheory.measureReal_union_le _ _
    _ = v.val (Set.Ioc x y) := by rw [v.val_singleton, zero_add]

lemma isCakeInterval_Ioc {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : IsCakeInterval (Set.Ioc x y) :=
  ⟨fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, y, Or.inr (Or.inr (Or.inl rfl))⟩

/-- The grants that `cutGrants` produces in a slot `(x, b]`: each title of `ls` receives an interval
of the slot worth its grant to the reference reader, other titles receive nothing, different titles
receive disjoint pieces, and the pieces cover the slot. -/
def IsSlotDivision {T : Type} (v : CakeValuation) (grant : T → ℝ) (x b : ℝ) (ls : List T)
    (f : T → Set ℝ) : Prop :=
  (∀ l ∈ ls, v.val (f l) = grant l ∧ IsCakeInterval (f l) ∧ f l ⊆ Set.Ioc x b) ∧
  (∀ l ∉ ls, f l = ∅) ∧
  (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (f l₁) (f l₂)) ∧
  (∀ t ∈ Set.Ioc x b, ∃ l ∈ ls, t ∈ f l)

/-- `cutGrants` is a valid Robertson–Webb subroutine that uses `|ls| - 1` cut queries and divides
the slot `(x, b]` into the prescribed grants, whenever the grants are nonnegative and add up to the
reference value of the slot. -/
theorem cutGrants_spec {n : ℕ} {T : Type} [DecidableEq T] (V : Fin n → CakeValuation)
    (r : Fin n) (grant : T → ℝ) (hgrant : ∀ l, 0 ≤ grant l) {b : ℝ} (hb1 : b ≤ 1) :
    ∀ (ls : List T) (x : ℝ), 0 ≤ x → x ≤ b → ls ≠ [] → ls.Nodup →
      (ls.map grant).sum = (V r).val (Set.Ioc x b) →
      RWTree.Spec V (IsSlotDivision (V r) grant x b ls) (ls.length - 1)
        (cutGrants r grant b x ls)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [l], x, hx0, hxb, _, _, hsum => by
      refine RWTree.Spec.pure ⟨?_, ?_, ?_, ?_⟩
      · intro l' hl'
        rw [List.mem_singleton] at hl'
        subst hl'
        simp only [ite_true]
        refine ⟨?_, isCakeInterval_Ioc hx0 hb1, le_rfl⟩
        simpa using hsum.symm
      · intro l' hl'
        rw [List.mem_singleton] at hl'
        simp [hl']
      · intro l₁ l₂ h12
        by_cases h1 : l₁ = l
        · subst h1
          have h2 : l₂ ≠ l₁ := fun h => h12 h.symm
          simp [h2]
        · simp [h1]
      · intro t ht
        exact ⟨l, List.mem_singleton_self l, by simpa using ht⟩
  | l :: l₂ :: ls, x, hx0, hxb, _, hnd, hsum => by
      have hnd' : (l₂ :: ls).Nodup := hnd.of_cons
      have hl_notin : l ∉ l₂ :: ls := (List.nodup_cons.mp hnd).1
      have hrest_nonneg : 0 ≤ ((l₂ :: ls).map grant).sum :=
        List.sum_nonneg (fun a ha => by
          obtain ⟨l', _, rfl⟩ := List.mem_map.mp ha
          exact hgrant l')
      have hsum' : grant l + ((l₂ :: ls).map grant).sum = (V r).val (Set.Ioc x b) := by
        rw [← hsum]
        simp
      have hle_slot : grant l ≤ (V r).val (Set.Ioc x b) := by linarith
      have hx1 : x ≤ 1 := hxb.trans hb1
      have hslot_le : (V r).val (Set.Ioc x b) ≤ (V r).val (Set.Icc x 1) :=
        (V r).val_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hb1))
      have hlen : (l :: l₂ :: ls).length - 1 = ((l₂ :: ls).length - 1) + 1 := by simp
      rw [hlen]
      refine RWTree.Spec.cut hx0 hx1 (hgrant l) (hle_slot.trans hslot_le) ?_
      intro y hxy hy1 hval
      set c := min y b with hc
      have hxc : x ≤ c := le_min hxy hxb
      have hcb : c ≤ b := min_le_right y b
      have hc_val : (V r).val (Set.Ioc x c) = grant l := by
        by_cases hyb : y ≤ b
        · rw [hc, min_eq_left hyb, val_Ioc_eq_val_Icc _ hxy, hval]
        · have hcb' : c = b := by rw [hc]; exact min_eq_right (le_of_lt (not_le.mp hyb))
          rw [hcb']
          apply le_antisymm
          · rw [← hval, ← val_Ioc_eq_val_Icc _ hxy]
            exact (V r).val_mono (Set.Ioc_subset_Ioc le_rfl (le_of_lt (not_le.mp hyb)))
          · exact hle_slot
      have hsplit := val_Ioc_add_val_Ioc (V r) hxc hcb
      have hrest : ((l₂ :: ls).map grant).sum = (V r).val (Set.Ioc c b) := by linarith
      have hsub := cutGrants_spec V r grant hgrant hb1 (l₂ :: ls) c (le_trans hx0 hxc) hcb
        (List.cons_ne_nil _ _) hnd' hrest
      have hbind := RWTree.Spec.bind (q₂ := 0) hsub
        (postB := IsSlotDivision (V r) grant x b (l :: l₂ :: ls))
        (t₂ := fun f => RWTree.pure (fun l' => if l' = l then Set.Ioc x c else f l'))
        (fun f hf => RWTree.Spec.pure ?_)
      · simpa [cutGrants, hc] using hbind
      obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro l' hl'
        by_cases h : l' = l
        · subst h
          simp only [ite_true]
          exact ⟨hc_val, isCakeInterval_Ioc hx0 (hcb.trans hb1), Set.Ioc_subset_Ioc le_rfl hcb⟩
        · simp only [h, ite_false]
          have hl'' : l' ∈ l₂ :: ls := by
            rcases List.mem_cons.mp hl' with h' | h'
            · exact absurd h' h
            · exact h'
          obtain ⟨hv, hI, hsubset⟩ := hf1 l' hl''
          exact ⟨hv, hI, hsubset.trans (Set.Ioc_subset_Ioc hxc le_rfl)⟩
      · intro l' hl'
        have h : l' ≠ l := fun h => hl' (h ▸ List.mem_cons_self)
        have h' : l' ∉ l₂ :: ls := fun h' => hl' (List.mem_cons_of_mem _ h')
        simp only [h, ite_false]
        exact hf2 l' h'
      · have hdisj_first : ∀ l', l' ≠ l → Disjoint (Set.Ioc x c) (f l') := by
          intro l' hl'
          by_cases hin : l' ∈ l₂ :: ls
          · refine Set.disjoint_of_subset_right (hf1 l' hin).2.2 ?_
            exact Set.Ioc_disjoint_Ioc.mpr (by rw [min_eq_left hcb, max_eq_right hxc])
          · rw [hf2 l' hin]
            exact disjoint_bot_right
        intro l₁ l₂' h12
        by_cases h1 : l₁ = l
        · subst h1
          have h2 : l₂' ≠ l₁ := fun h => h12 h.symm
          simp only [ite_true, h2, ite_false]
          exact hdisj_first l₂' h2
        · by_cases h2 : l₂' = l
          · subst h2
            simp only [h1, ite_false, ite_true]
            exact (hdisj_first l₁ h1).symm
          · simp only [h1, h2, ite_false]
            exact hf3 l₁ l₂' h12
      · intro t ht
        by_cases htc : t ≤ c
        · exact ⟨l, List.mem_cons_self, by simp only [ite_true]; exact ⟨ht.1, htc⟩⟩
        · obtain ⟨l', hl', htl'⟩ := hf4 t ⟨not_le.mp htc, ht.2⟩
          have h : l' ≠ l := fun h => hl_notin (h ▸ hl')
          exact ⟨l', List.mem_cons_of_mem _ hl', by simp only [h, ite_false]; exact htl'⟩

/-! ### The two completed slots -/

/-- With the entrance tolerance `τ₀ = (1000k)^{-T}` and `T ≥ 3`, `k³ τ₀ ≤ 1000^{-3}`. -/
lemma cube_mul_tau0_le {k T : ℕ} (hk : 1 ≤ k) (hT : 3 ≤ T) :
    (k : ℝ) ^ 3 * (1 / (1000 * (k : ℝ)) ^ T) ≤ 1 / 1000 ^ 3 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ 1000 * k := by linarith
  have hpow : (1000 * (k : ℝ)) ^ 3 ≤ (1000 * (k : ℝ)) ^ T := pow_le_pow_right₀ hN1 hT
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (k : ℝ) ^ 3 * 1000 ^ 3 = (1000 * (k : ℝ)) ^ 3 := by ring
    _ ≤ (1000 * (k : ℝ)) ^ T := hpow
    _ = 1 * (1000 * (k : ℝ)) ^ T := by ring

/-- The boost `ℓ = u H_Z / N⁴` with `N = 1000k`, `u ≤ 1` and `H_Z ≤ v_r(W₁)` is tiny:
`k³ ℓ ≤ v_r(W₁) / 1000⁴`, and `k ℓ` is below the nominal loss `u H_Z / (1000k²)`. -/
lemma boost_bounds {k : ℕ} (hk : 1 ≤ k) {u H_Z vW : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hHZ : 0 < H_Z) (hHZW : H_Z ≤ vW) :
    (k : ℝ) ^ 3 * (u * H_Z / (1000 * (k : ℝ)) ^ 4) ≤ vW / 1000 ^ 4 ∧
    (k : ℝ) * (u * H_Z / (1000 * (k : ℝ)) ^ 4) ≤ u * H_Z / (1000 * (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hK34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
  have hK23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
  have huH : 0 < u * H_Z := mul_pos hu hHZ
  have huHle : u * H_Z ≤ vW := by nlinarith
  have hK3pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  constructor
  · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
    have h1 : (k : ℝ) ^ 3 * (u * H_Z) ≤ (k : ℝ) ^ 4 * vW :=
      mul_le_mul hK34 huHle huH.le (by positivity)
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
    have h1 : (k : ℝ) ^ 2 * (u * H_Z) ≤ (k : ℝ) ^ 3 * (u * H_Z) :=
      mul_le_mul_of_nonneg_right hK23 huH.le
    have h2 : 0 ≤ (k : ℝ) ^ 3 * (u * H_Z) := by positivity
    nlinarith

/-- A row whose matched title weakly beats every open rival has zero shortfall. -/
lemma rowShortfall_eq_zero_of_favorite {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {i : Buyer} (hi : (i, M i) ∈ G.edges)
    (hfav : ∀ l, (i, l) ∈ G.edges → A i l ≤ A i (M i)) :
    G.rowShortfall A M i = 0 := by
  apply le_antisymm _ (G.rowShortfall_nonneg_of_mem A hi)
  have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi⟩
  simp only [rowShortfall, hne, ↓reduceDIte]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have := hfav l (G.mem_neighbors.mp hl)
  linarith

/-- **Completing the first working slot with a score boost** (Lemma C.5, lines 2150–2198).
At the last scale the reference reader `r` measures all new cake. The working slot is
`W₁ = (a, b]`, with `vW = v_r(W₁) > 0`, and `A` holds the modeled scores of the old holdings in
unnormalized reference units. The shifted entrance matching `M₀` has shortfall at most `τ₀ vW` with
`τ₀ = (1000k)^{-T}`, `T ≥ 3`, and the nominated edges `D` have nominal forcing loss at least
`u H_Z / (1000k²)` with `0 < u ≤ 1` and `0 < H_Z ≤ vW`. Raise every nominated score by
`ℓ = u H_Z / N⁴` with `N = 1000k`. Then an optimal matching `M` of `A` stays optimal (a matching
through a nominated edge gains at most `kℓ`), its raised-table minimum subsidies support it on `A`
with total at most `k³ (τ₀ vW + ℓ) < vW`, and the reference reader's `k - 1` cuts complete `W₁`
(with empty held chart and no refunds) so that the matched title is an exact modeled favorite in
every row and leads every nominated rival by at least `ℓ`. -/
theorem boosted_slot_completion {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {k : ℕ} (hk : Fintype.card Buyer = k)
    (V : Fin n → CakeValuation) (r : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hvW : 0 < (V r).val (Set.Ioc a b))
    {T : ℕ} (hT : 3 ≤ T) {u H_Z : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hHZ : 0 < H_Z)
    (hHZW : H_Z ≤ (V r).val (Set.Ioc a b))
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    (hshort : ∀ i, G.rowShortfall A M₀ i ≤
      (1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b))
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hnom : ∀ i l, (i, l) ∈ D →
      G.HasForcingLossAtLeast hM A (u * H_Z / (1000 * (k : ℝ) ^ 2)) i l)
    {ℓ : ℝ} (hℓ : ℓ = u * H_Z / (1000 * (k : ℝ)) ^ 4) :
    ∃ M ∈ G.perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      matchingScore (raisedTable A D ((k : ℝ) * ℓ)) M =
        G.maxMatchingScore hM (raisedTable A D ((k : ℝ) * ℓ)) ∧
      (∀ M' ∈ G.perfectMatchings,
        matchingScore (raisedTable A D ((k : ℝ) * ℓ)) M' ≤ matchingScore A M' + (k : ℝ) * ℓ) ∧
      G.IsSupportingSubsidy A M (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M) ∧
      (∑ l : Title, G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M l ≤
        (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b) + ℓ)) ∧
      (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b) + ℓ) <
        (V r).val (Set.Ioc a b) ∧
      RWTree.Spec V
        (fun f => IsSlotDivision (V r)
            (slotGrant k ((V r).val (Set.Ioc a b))
              (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M)) a b
            (Finset.univ : Finset Title).toList f ∧
          (∀ i l, (i, l) ∈ G.edges →
            A i l + (V r).val (f l) ≤ A i (M i) + (V r).val (f (M i))) ∧
          (∀ i l, (i, l) ∈ D →
            A i l + (V r).val (f l) + ℓ ≤ A i (M i) + (V r).val (f (M i))))
        (k - 1)
        (cutGrants r (slotGrant k ((V r).val (Set.Ioc a b))
          (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M)) b a (Finset.univ : Finset Title).toList) := by
  subst hk
  set vW := (V r).val (Set.Ioc a b) with hvW_def
  set τ₀ : ℝ := 1 / (1000 * (Fintype.card Buyer : ℝ)) ^ T with hτ₀
  have hk1 : 1 ≤ Fintype.card Buyer := Fintype.card_pos
  have hKpos : (0 : ℝ) < Fintype.card Buyer := by exact_mod_cast hk1
  have hℓpos : 0 < ℓ := by rw [hℓ]; positivity
  have hτ₀nn : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  have hh : 0 < (Fintype.card Buyer : ℝ) * ℓ := mul_pos hKpos hℓpos
  obtain ⟨hbig, hthr⟩ := boost_bounds hk1 hu hu1 hHZ hHZW
  rw [← hℓ] at hbig hthr
  have hloss : ∀ i l, (i, l) ∈ D →
      G.HasForcingLossAtLeast hM A ((Fintype.card Buyer : ℝ) * ℓ) i l :=
    fun i l h => hasForcingLossAtLeast_mono' hthr (hnom i l h)
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A
  obtain ⟨_, hopt', hsupp, hslack, _, hcube⟩ :=
    G.raisedTable_minSubsidy_properties hM A hM₀ hMm hopt (t := τ₀ * vW)
      (mul_nonneg hτ₀nn hvW.le) hshort hh hD hloss
  have hdivK : (Fintype.card Buyer : ℝ) * ℓ / (Fintype.card Buyer : ℝ) = ℓ := by
    field_simp
  rw [hdivK] at hcube
  have hfit : (Fintype.card Buyer : ℝ) ^ 3 * (τ₀ * vW + ℓ) < vW := by
    have h1 := cube_mul_tau0_le hk1 hT
    rw [← hτ₀] at h1
    have h2 : (Fintype.card Buyer : ℝ) ^ 3 * τ₀ * vW ≤ 1 / 1000 ^ 3 * vW :=
      mul_le_mul_of_nonneg_right h1 hvW.le
    nlinarith
  refine ⟨M, hMm, hopt, hopt', fun M' _ => matchingScore_raisedTable_le A D hℓpos.le M', hsupp,
    hcube, hfit, ?_⟩
  set p := G.minSubsidy (raisedTable A D ((Fintype.card Buyer : ℝ) * ℓ)) M with hp
  obtain ⟨hg0, hgsum, hfav, hlead⟩ := slotGrant_properties rfl hk1 hsupp (hcube.trans hfit.le)
  have hcardT : Fintype.card Title = Fintype.card Buyer := (Fintype.card_congr M).symm
  have hlen : (Finset.univ : Finset Title).toList.length - 1 = Fintype.card Buyer - 1 := by
    rw [Finset.length_toList, Finset.card_univ, hcardT]
  have hne : (Finset.univ : Finset Title).toList ≠ [] := by
    intro h
    have hlen0 := congrArg List.length h
    rw [Finset.length_toList, Finset.card_univ, hcardT] at hlen0
    simp at hlen0
  have hspec := cutGrants_spec V r (slotGrant (Fintype.card Buyer) vW p) hg0 hb
    (Finset.univ : Finset Title).toList a ha hab hne (Finset.nodup_toList _)
    (by rw [Finset.sum_map_toList, hgsum])
  rw [hlen] at hspec
  refine hspec.mono_post ?_
  intro f hf
  have hval : ∀ l, (V r).val (f l) = slotGrant (Fintype.card Buyer) vW p l :=
    fun l => (hf.1 l (Finset.mem_toList.mpr (Finset.mem_univ l))).1
  refine ⟨hf, fun i l hil => ?_, fun i l hilD => ?_⟩
  · rw [hval, hval]
    exact hfav i l hil
  · rw [hval, hval]
    have hs := hslack i l hilD
    rw [hdivK] at hs
    exact hlead i l hs

/-- **Completing the second working slot without score increases** (Lemma C.5, line 2198):
the minimum subsidies of an optimal matching total at most `k³ τ₀ vW < vW`, and the reference
reader's `k - 1` cuts complete `W₂ = (a, b]` with zero modeled shortfall in every row. -/
theorem plain_slot_completion {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {k : ℕ} (hk : Fintype.card Buyer = k)
    (V : Fin n → CakeValuation) (r : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hvW : 0 < (V r).val (Set.Ioc a b)) {T : ℕ} (hT : 3 ≤ T)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    (hshort : ∀ i, G.rowShortfall A M₀ i ≤
      (1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b)) :
    ∃ M ∈ G.perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      G.IsSupportingSubsidy A M (G.minSubsidy A M) ∧
      (∑ l : Title, G.minSubsidy A M l ≤
        (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b))) ∧
      (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b)) <
        (V r).val (Set.Ioc a b) ∧
      RWTree.Spec V
        (fun f => IsSlotDivision (V r) (slotGrant k ((V r).val (Set.Ioc a b)) (G.minSubsidy A M))
            a b (Finset.univ : Finset Title).toList f ∧
          ∀ i, G.rowShortfall (fun i' l => A i' l + (V r).val (f l)) M i = 0)
        (k - 1)
        (cutGrants r (slotGrant k ((V r).val (Set.Ioc a b)) (G.minSubsidy A M)) b a
          (Finset.univ : Finset Title).toList) := by
  subst hk
  set vW := (V r).val (Set.Ioc a b) with hvW_def
  set τ₀ : ℝ := 1 / (1000 * (Fintype.card Buyer : ℝ)) ^ T with hτ₀
  have hk1 : 1 ≤ Fintype.card Buyer := Fintype.card_pos
  have hτ₀nn : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A
  have hsupp := G.isSupportingSubsidy_minSubsidy hM A hMm hopt
  have hcube := G.sum_minSubsidy_le_cube_mul hM A hM₀ hMm hopt hk1 (mul_nonneg hτ₀nn hvW.le) hshort
  have hfit : (Fintype.card Buyer : ℝ) ^ 3 * (τ₀ * vW) < vW := by
    have h1 := cube_mul_tau0_le hk1 hT
    rw [← hτ₀] at h1
    have h2 : (Fintype.card Buyer : ℝ) ^ 3 * τ₀ * vW ≤ 1 / 1000 ^ 3 * vW :=
      mul_le_mul_of_nonneg_right h1 hvW.le
    nlinarith
  refine ⟨M, hMm, hopt, hsupp, hcube, hfit, ?_⟩
  obtain ⟨hg0, hgsum, hfav, -⟩ := slotGrant_properties rfl hk1 hsupp (hcube.trans hfit.le)
  have hcardT : Fintype.card Title = Fintype.card Buyer := (Fintype.card_congr M).symm
  have hlen : (Finset.univ : Finset Title).toList.length - 1 = Fintype.card Buyer - 1 := by
    rw [Finset.length_toList, Finset.card_univ, hcardT]
  have hne : (Finset.univ : Finset Title).toList ≠ [] := by
    intro h
    have hlen0 := congrArg List.length h
    rw [Finset.length_toList, Finset.card_univ, hcardT] at hlen0
    simp at hlen0
  have hspec := cutGrants_spec V r (slotGrant (Fintype.card Buyer) vW (G.minSubsidy A M)) hg0 hb
    (Finset.univ : Finset Title).toList a ha hab hne (Finset.nodup_toList _)
    (by rw [Finset.sum_map_toList, hgsum])
  rw [hlen] at hspec
  refine hspec.mono_post ?_
  intro f hf
  have hval : ∀ l, (V r).val (f l) = slotGrant (Fintype.card Buyer) vW (G.minSubsidy A M) l :=
    fun l => (hf.1 l (Finset.mem_toList.mpr (Finset.mem_univ l))).1
  refine ⟨hf, fun i => rowShortfall_eq_zero_of_favorite ((G.mem_perfectMatchings.mp hMm) i) ?_⟩
  intro l hil
  simp only [hval]
  exact hfav i l hil

end SlotCompletion

/-! ## Section 2: Choosing and checking the ordinary placements -/

section OrdinaryPlacements

variable {Buyer Title : Type*}

/-! ### Comparable stock -/

lemma abs_pairTerm_le [DecidableEq Title] (x : ℝ) (l s₁ s₂ : Title) :
    |(if l = s₁ then x else 0) - (if l = s₂ then x else 0)| ≤ |x| := by
  split_ifs <;> simp

/-- Reorienting pairs moves each entry of the placement table by at most the summed sizes of the
pair differences in that row (line 2165: reorientation changes entries by `O(mq) c_i`). -/
lemma abs_pairTable_sub_le [DecidableEq Title] {m : ℕ} (base : Buyer → Title → ℝ)
    (z : Fin m → Buyer → ℝ) (site₁ site₂ : Fin m → Title) (e e' : Fin m → Bool)
    (i : Buyer) (l : Title) :
    |pairTable base z site₁ site₂ e i l - pairTable base z site₁ site₂ e' i l| ≤
      ∑ s : Fin m, |z s i| := by
  unfold pairTable
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hX := abs_pairTerm_le (z s i) l (site₁ s) (site₂ s)
  cases e s <;> cases e' s <;> simp only [Bool.false_eq_true, ite_false, ite_true, sub_self,
    abs_zero, sub_zero, zero_sub, abs_neg] <;> first | exact abs_nonneg _ | exact hX

lemma abs_pairTable_sub_le_mul [DecidableEq Title] {m : ℕ} (base : Buyer → Title → ℝ)
    (z : Fin m → Buyer → ℝ) (site₁ site₂ : Fin m → Title) (e e' : Fin m → Bool)
    {q : ℝ} (hzq : ∀ s i, |z s i| ≤ q) (i : Buyer) (l : Title) :
    |pairTable base z site₁ site₂ e i l - pairTable base z site₁ site₂ e' i l| ≤ (m : ℝ) * q := by
  refine (abs_pairTable_sub_le base z site₁ site₂ e e' i l).trans ?_
  calc ∑ s : Fin m, |z s i| ≤ ∑ _s : Fin m, q := Finset.sum_le_sum fun s _ => hzq s i
    _ = (m : ℝ) * q := by simp

/-- A perturbation of at most `δ` in each entry of a row raises the row's shortfall by at most `2δ`. -/
lemma rowShortfall_le_of_perturb [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A A' : Buyer → Title → ℝ} {M : Buyer ≃ Title} {i : Buyer}
    {δ : ℝ} (hδ : ∀ l, |A' i l - A i l| ≤ δ) :
    G.rowShortfall A' M i ≤ G.rowShortfall A M i + 2 * δ := by
  by_cases hne : (G.neighbors i).Nonempty
  · have hbase : ∀ l ∈ G.neighbors i, A i l - A i (M i) ≤ G.rowShortfall A M i :=
      fun l hl => G.sub_le_rowShortfall A M (G.mem_neighbors.mp hl)
    simp only [rowShortfall, hne, ↓reduceDIte] at hbase ⊢
    refine Finset.sup'_le hne _ fun l hl => ?_
    have h1 := (abs_le.mp (hδ l)).2
    have h2 := (abs_le.mp (hδ (M i))).1
    have h3 := hbase l hl
    linarith
  · have h0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (M i))
    simp only [rowShortfall, hne, ↓reduceDIte]
    linarith

/-- **Supporting the optimum on the reserve** (Section F.5, lines 2906–2907, with `E = ∅`): if the
designated edges `D` have forcing loss at least `h > 0` and the trial matching `M₀` has summed row
shortfall at most `S`, the minimum subsidies of the raised table support an optimal matching with
slack at least `h / k` at every designated edge and total at most `k (S + h)`. -/
theorem raised_payment_total_le [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) {k : ℕ}
    (hk : Fintype.card Buyer = k) {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges) {h : ℝ}
    (hh : 0 < h) (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM A h i l)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) {S : ℝ}
    (hS : ∑ i : Buyer, G.rowShortfall A M₀ i ≤ S) :
    ∃ M ∈ G.perfectMatchings, matchingScore A M = G.maxMatchingScore hM A ∧
      G.IsSupportingSubsidy A M (G.minSubsidy (raisedTable A D h) M) ∧
      (∀ i l, (i, l) ∈ D → h / (k : ℝ) ≤ supportSlack A M (G.minSubsidy (raisedTable A D h) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤ (k : ℝ) * (S + h) := by
  subst hk
  have hKpos : (0 : ℝ) < Fintype.card Buyer := by exact_mod_cast Fintype.card_pos
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A
  have hopt' := G.matchingScore_raisedTable_eq_maxMatchingScore hM A hh hloss hMm hopt
  refine ⟨M, hMm, hopt, G.isSupportingSubsidy_raisedTable_minSubsidy hM A hMm hopt hh hloss,
    fun i l hil => G.supportSlack_raisedTable_minSubsidy hM A hMm hopt hh hD hloss hil, ?_⟩
  have hrow : ∑ i : Buyer, G.rowShortfall (raisedTable A D h) M₀ i ≤ S + h := by
    have h1 : ∑ i : Buyer, G.rowShortfall (raisedTable A D h) M₀ i ≤
        ∑ i : Buyer, (G.rowShortfall A M₀ i + h / (Fintype.card Buyer : ℝ)) :=
      Finset.sum_le_sum fun i _ => G.rowShortfall_raisedTable_le A D hh.le hM₀ i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hKpos.ne'] at h1
    linarith
  have heach : ∀ l, G.minSubsidy (raisedTable A D h) M l ≤ S + h := fun l =>
    (G.minSubsidy_le_sum_entrance_rowShortfall hM (raisedTable A D h) hM₀ hMm hopt' l).trans hrow
  have hcardT : (Fintype.card Title : ℝ) = Fintype.card Buyer := by
    exact_mod_cast (Fintype.card_congr M).symm
  calc ∑ l : Title, G.minSubsidy (raisedTable A D h) M l ≤ ∑ _l : Title, (S + h) :=
        Finset.sum_le_sum fun l _ => heach l
    _ = (Fintype.card Buyer : ℝ) * (S + h) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT]

/-- The comparable-stock subsidy fits in a quarter of the reserve (line 2907):
`k (N^{-14} + η / (1000k²)) < 1/4` for `N = 1000k` and `η ≤ 1`. -/
lemma comparable_payment_fits {k : ℕ} (hk : 1 ≤ k) {S η : ℝ} (hS : S ≤ 1 / (1000 * (k : ℝ)) ^ 14)
    (hη : η ≤ 1) :
    (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) < 1 / 4 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hN : (1000 * (k : ℝ)) ≤ (1000 * (k : ℝ)) ^ 14 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have h1 : (k : ℝ) * S ≤ 1 / 1000 := by
    calc (k : ℝ) * S ≤ (k : ℝ) * (1 / (1000 * (k : ℝ)) ^ 14) :=
          mul_le_mul_of_nonneg_left hS hkpos.le
      _ ≤ (k : ℝ) * (1 / (1000 * (k : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hkpos.le
          exact one_div_le_one_div_of_le (by positivity) hN
      _ = 1 / 1000 := by field_simp
  have h2 : (k : ℝ) * (η / (1000 * (k : ℝ) ^ 2)) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

open scoped Classical in
/-- **Comparable-stock placement at the calibrated exit** (Lemma C.5, lines 2160–2168).
Let `G` be elementary on `k` buyers and `k` titles, and let the `m` pairs have differences `z`
(in `C` units) of range at least `η ∈ (0, 1]` and size at most `q`. Lemma C.2 fixes the sites
without knowing the background. For any actual background `base` and arm readings realizing `z`,
some orientation designates the edges of forcing loss at least `η / (1000k²)` on the actual table:
either `Ω(min{m, max_i deg(i)})` of them, or deleting them divides the graph. Reorientation moves
each entry by at most `mq`, so it raises the summed shortfall of any matching by at most `2kmq`, and
for any trial matching `M₀` whose summed shortfall on the actual table
is at most `S`, the reserve pays all designated edges with slack `η / (1000k³)` at total cost at most
`k (S + η / (1000k²))`, which is below `1/4` once `S ≤ N^{-14}`. -/
theorem comparable_stock_placement [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary) {k : ℕ}
    (hB : Fintype.card Buyer = k) (hT : Fintype.card Title = k) {m : ℕ} (z : Fin m → Buyer → ℝ)
    {η q : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hRange : ∀ s : Fin m, ∃ i₁ i₂ : Buyer, η ≤ z s i₂ - z s i₁)
    (hzq : ∀ s i, |z s i| ≤ q) :
    ∃ (site₁ site₂ : Fin m → Title),
      ∀ (base : Buyer → Title → ℝ) (valP valQ : Fin m → Buyer → ℝ),
        (∀ s i, valP s i - valQ s i = z s i) →
        ∃ (e : Fin m → Bool) (hM : G.perfectMatchings.Nonempty),
          (min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (G.edges.filter (fun p : Buyer × Title =>
              G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).card ∨
            (G.filterEdges (fun p : Buyer × Title => ¬ G.HasForcingLossAtLeast hM
              (physPairTable base valP valQ site₁ site₂ e)
                (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).HasDivision) ∧
          (∀ i l, |physPairTable base valP valQ site₁ site₂ e i l -
              physPairTable base valP valQ site₁ site₂ (fun _ => false) i l| ≤ (m : ℝ) * q) ∧
          (∀ M₀ : Buyer ≃ Title,
            ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤
              ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
                M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q)) ∧
          (∀ M₀ ∈ G.perfectMatchings, ∀ S : ℝ,
            ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤ S →
            ∃ M ∈ G.perfectMatchings,
              G.IsSupportingSubsidy (physPairTable base valP valQ site₁ site₂ e) M
                (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                  (G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) ∧
              (∀ i l, (i, l) ∈ G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2) →
                η / (1000 * (k : ℝ) ^ 2) / (k : ℝ) ≤
                  supportSlack (physPairTable base valP valQ site₁ site₂ e) M
                    (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                      (G.edges.filter (fun p : Buyer × Title =>
                        G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                          (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) i l) ∧
              ∑ l : Title, G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                  (G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M l ≤
                (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) ∧
              (S ≤ 1 / (1000 * (k : ℝ)) ^ 14 → (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) < 1 / 4)) := by
  classical
  obtain ⟨site₁, site₂, hC2⟩ := lemma_C2_phys G hElem hB hT z hη hRange
  refine ⟨site₁, site₂, fun base valP valQ hdiff => ?_⟩
  obtain ⟨e, he⟩ := hC2 base valP valQ hdiff
  have hM : G.perfectMatchings.Nonempty := (hElem.nonempty_of_card_eq (hB.trans hT.symm)).2.2
  obtain ⟨hBne, _, _⟩ := hElem.nonempty_of_card_eq (hB.trans hT.symm)
  have hk1 : 1 ≤ k := by rw [← hB]; exact Fintype.card_pos
  have hfun : (fun s i => valP s i - valQ s i) = z := by funext s i; exact hdiff s i
  have hflip : ∀ i l, |physPairTable base valP valQ site₁ site₂ e i l -
      physPairTable base valP valQ site₁ site₂ (fun _ => false) i l| ≤ (m : ℝ) * q := by
    intro i l
    have h0 := abs_pairTable_sub_le_mul
      (physPairTable base valP valQ site₁ site₂ (fun _ => false)) z site₁ site₂ e (fun _ => false)
      hzq i l
    have hE : ∀ e', physPairTable base valP valQ site₁ site₂ e' =
        pairTable (physPairTable base valP valQ site₁ site₂ (fun _ => false)) z site₁ site₂ e' := by
      intro e'
      rw [physPairTable_eq_pairTable, hfun]
    have hfalse : pairTable (physPairTable base valP valQ site₁ site₂ (fun _ => false)) z site₁
        site₂ (fun _ => false) i l = physPairTable base valP valQ site₁ site₂ (fun _ => false) i l := by
      simp [pairTable]
    rw [hfalse] at h0
    rw [hE e]
    exact h0
  have hsumflip : ∀ M₀ : Buyer ≃ Title,
      ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤
        ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
          M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q) := by
    intro M₀
    calc ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤
        ∑ i : Buyer, (G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
          M₀ i + 2 * ((m : ℝ) * q)) :=
          Finset.sum_le_sum fun i _ => rowShortfall_le_of_perturb (fun l => hflip i l)
      _ = ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
          M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
          ring
  refine ⟨e, hM, he, hflip, hsumflip, fun M₀ hM₀ S hS => ?_⟩
  have hηpos : 0 < η / (1000 * (k : ℝ) ^ 2) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  obtain ⟨M, hMm, _, hsupp, hslack, htot⟩ :=
    raised_payment_total_le (k := k) G hM (physPairTable base valP valQ site₁ site₂ e) hB
      (D := G.edges.filter (fun p : Buyer × Title =>
        G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
          (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2))
      (Finset.filter_subset _ _) hηpos (fun i l hil => (Finset.mem_filter.mp hil).2) hM₀ hS
  exact ⟨M, hMm, hsupp, hslack, htot, fun hS' => comparable_payment_fits hk1 hS' hη1⟩

/-! ### Fine stock -/

/-- The fine-stock thresholds `u = q / N⁶` and `h = u / (32 N⁴)` satisfy `h ≤ q / 8`. -/
lemma fine_threshold_le {q N : ℝ} (hq : 0 ≤ q) (hN : 1 ≤ N) :
    q / N ^ 6 / (32 * N ^ 4) ≤ q / 8 := by
  have h6 : 1 ≤ N ^ 6 := one_le_pow₀ hN
  have h4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (8 : ℝ) ≤ N ^ 6 * (32 * N ^ 4) := by nlinarith
  nlinarith

/-- **Neither window check could have failed** (line 2205): at the calibrated outcome the row's
discrepancy satisfies `D_i ≤ D̂_i ≤ K t c_i` with `K t P < h ≤ q / 8` (`P ≥ 1`), while a failed
low-window check would give a discrepancy at least `q c_i / 8` and a failed high-window check one at
least `h c_i / P`. -/
theorem fine_window_checks_pass {q h P K t c D Dhat : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hD : D ≤ Dhat) (hDhat : Dhat ≤ K * t * c) (hP1 : 1 ≤ P) (hKtP : K * t * P < h)
    (hhq : h ≤ q / 8) :
    D < q * c / 8 ∧ D < h * c / P := by
  have hPpos : 0 < P := by linarith
  have hKt : K * t < h / P := by rw [lt_div_iff₀ hPpos]; linarith
  have hh0 : 0 ≤ h := by have := mul_nonneg (mul_nonneg hK ht) hPpos.le; linarith
  have hhP : h / P ≤ h := div_le_self hh0 hP1
  constructor
  · have : K * t * c < q / 8 * c := mul_lt_mul_of_pos_right (by linarith) hc
    calc D ≤ K * t * c := hD.trans hDhat
      _ < q / 8 * c := this
      _ = q * c / 8 := by ring
  · have : K * t * c < h / P * c := mul_lt_mul_of_pos_right hKt hc
    calc D ≤ K * t * c := hD.trans hDhat
      _ < h / P * c := this
      _ = h * c / P := by ring

/-- The window checks with the fine-stock thresholds `u = q / N⁶` and `h = u / (32 N⁴)` (lines
2181 and 2200–2205): at the calibrated outcome `D_i ≤ D̂_i ≤ K t c_i` with `K t P < h`, neither the
low-window check (discrepancy `≥ q c_i / 8`) nor the high-window check (discrepancy `≥ h c_i / P`)
could have failed. -/
theorem fine_stock_window_checks {q N u h P K t c D Dhat : ℝ} (hq : 0 ≤ q) (hN : 1 ≤ N)
    (hu : u = q / N ^ 6) (hh : h = u / (32 * N ^ 4)) (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hD : D ≤ Dhat) (hDhat : Dhat ≤ K * t * c) (hP1 : 1 ≤ P) (hKtP : K * t * P < h) :
    D < q * c / 8 ∧ D < h * c / P := by
  have hhq : h ≤ q / 8 := by rw [hh, hu]; exact fine_threshold_le hq hN
  exact fine_window_checks_pass hc hK ht hD hDhat hP1 hKtP hhq

/-- A matching through an edge whose actual row gap below the trial matching `M₀` is at least
`γ` trails `M₀` by at least `γ` minus the other rows' shortfalls (line 2928). -/
lemma matchingScore_through_le [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} (A : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    {i : Buyer} {γ : ℝ} (hgap : γ ≤ A i (M₀ i) - A i (M i)) :
    matchingScore A M ≤ matchingScore A M₀ - γ + ∑ j : Buyer, G.rowShortfall A M₀ j := by
  have hMe := G.mem_perfectMatchings.mp hM
  have hM₀e := G.mem_perfectMatchings.mp hM₀
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => A j (M j) - A j (M₀ j))
    (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, (A j (M j) - A j (M₀ j)) ≤
      ∑ j : Buyer, G.rowShortfall A M₀ j := by
    calc ∑ j ∈ Finset.univ.erase i, (A j (M j) - A j (M₀ j)) ≤
          ∑ j ∈ Finset.univ.erase i, G.rowShortfall A M₀ j :=
            Finset.sum_le_sum fun j _ => G.sub_le_rowShortfall A M₀ (hMe j)
      _ ≤ ∑ j : Buyer, G.rowShortfall A M₀ j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => G.rowShortfall_nonneg_of_mem A (hM₀e j)
  have hdiff : matchingScore A M - matchingScore A M₀ =
      ∑ j : Buyer, (A j (M j) - A j (M₀ j)) := by
    unfold matchingScore
    rw [Finset.sum_sub_distrib]
  linarith

/-- **Paying for the fine-stock marks on `C`** (Lemma C.5, lines 2199–2209, with Section F.5's
signed-list bound). Work in `C` units. The modeled table `Amodel` has the indicated matching `M₀` as
an exact favorite, and each marked edge of `D` trails it by a modeled gap of at least `h`. The actual
table differs from the modeled one by at most `ε` in every entry, where `ε` stands for the signed-list
error `P_list D̂_i / c_i = O(t)`, and `ε ≤ h / (8k)` is the requirement `t ≪ h / (kP)`. Then every
marked edge keeps an actual gap of at least `h - 2ε ≥ h / 2`, the raw shortfall of `M₀` totals at
most `2kε ≤ h / 4`, every marked edge has forcing loss at least `h / 2` on the actual table, and the
payment on `C` at threshold `h / 2` (raising each mark by `h / (2k)`) supports an optimal matching
with slack at least `h / (2k)` at every mark, at total cost at most `k² (2ε + h / (2k)) ≤ 3kh / 4`. -/
theorem fine_stock_marks_payable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {k : ℕ} (hk : Fintype.card Buyer = k)
    (Amodel Aact : Buyer → Title → ℝ) {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    (hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M₀ i))
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges) {h ε : ℝ} (hh : 0 < h)
    (hgap : ∀ i l, (i, l) ∈ D → h ≤ Amodel i (M₀ i) - Amodel i l)
    (herr : ∀ i l, |Aact i l - Amodel i l| ≤ ε) (hεh : ε ≤ h / (8 * (k : ℝ))) :
    (∀ i l, (i, l) ∈ D → h - 2 * ε ≤ Aact i (M₀ i) - Aact i l) ∧
    h / 2 ≤ h - 2 * ε ∧
    (∀ i, G.rowShortfall Aact M₀ i ≤ 2 * ε) ∧
    ∑ i : Buyer, G.rowShortfall Aact M₀ i ≤ h / 4 ∧
    (∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM Aact (h / 2) i l) ∧
    ∃ M ∈ G.perfectMatchings, matchingScore Aact M = G.maxMatchingScore hM Aact ∧
      G.IsSupportingSubsidy Aact M (G.minSubsidy (raisedTable Aact D (h / 2)) M) ∧
      (∀ i l, (i, l) ∈ D →
        h / (2 * (k : ℝ)) ≤ supportSlack Aact M (G.minSubsidy (raisedTable Aact D (h / 2)) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable Aact D (h / 2)) M l ≤
        (k : ℝ) ^ 2 * (2 * ε + h / (2 * (k : ℝ))) ∧
      (k : ℝ) ^ 2 * (2 * ε + h / (2 * (k : ℝ))) ≤ 3 * (k : ℝ) * h / 4 := by
  subst hk
  have hk1 : 1 ≤ Fintype.card Buyer := Fintype.card_pos
  have hKpos : (0 : ℝ) < Fintype.card Buyer := by exact_mod_cast hk1
  have hK1 : (1 : ℝ) ≤ Fintype.card Buyer := by exact_mod_cast hk1
  set K : ℝ := (Fintype.card Buyer : ℝ) with hKdef
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr (Classical.arbitrary Buyer) (M₀ (Classical.arbitrary Buyer)))
  have hKε : K * ε ≤ h / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have := hεh
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hε8 : ε ≤ h / 8 := by nlinarith
  have hgapA : ∀ i l, (i, l) ∈ D → h - 2 * ε ≤ Aact i (M₀ i) - Aact i l := by
    intro i l hil
    have h1 := (abs_le.mp (herr i l)).2
    have h2 := (abs_le.mp (herr i (M₀ i))).1
    have h3 := hgap i l hil
    linarith
  have hrow : ∀ i, G.rowShortfall Aact M₀ i ≤ 2 * ε := by
    intro i
    have hi := (G.mem_perfectMatchings.mp hM₀) i
    have hne : (G.neighbors i).Nonempty := ⟨M₀ i, G.mem_neighbors.mpr hi⟩
    simp only [rowShortfall, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun l hl => ?_
    have h1 := (abs_le.mp (herr i l)).2
    have h2 := (abs_le.mp (herr i (M₀ i))).1
    have h3 := hfav i l (G.mem_neighbors.mp hl)
    linarith
  have hsum : ∑ i : Buyer, G.rowShortfall Aact M₀ i ≤ 2 * K * ε := by
    calc ∑ i : Buyer, G.rowShortfall Aact M₀ i ≤ ∑ _i : Buyer, 2 * ε :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = 2 * K * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum4 : ∑ i : Buyer, G.rowShortfall Aact M₀ i ≤ h / 4 := by linarith
  have hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM Aact (h / 2) i l := by
    intro i l hil M hMth
    obtain ⟨hMm, hMi⟩ := G.mem_matchingsThrough.mp hMth
    have hg := hgapA i l hil
    rw [← hMi] at hg
    have hle := matchingScore_through_le Aact hM₀ hMm hg
    have hW := G.matchingScore_le_maxMatchingScore hM Aact hM₀
    linarith
  have hh2 : 0 < h / 2 := by positivity
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM Aact
  obtain ⟨_, _, hsupp, hslack, hsq, _⟩ :=
    G.raisedTable_minSubsidy_properties hM Aact hM₀ hMm hopt (t := 2 * ε) (by linarith) hrow hh2
      hD hloss
  have hdiv : h / 2 / K = h / (2 * K) := by rw [div_div]
  rw [← hKdef, hdiv] at hsq
  refine ⟨hgapA, by linarith, hrow, hsum4, hloss, M, hMm, hopt, hsupp, fun i l hil => ?_, hsq, ?_⟩
  · have := hslack i l hil
    rwa [hdiv] at this
  · have hKh : K ^ 2 * (h / (2 * K)) = K * h / 2 := by field_simp
    have hK2ε : K ^ 2 * (2 * ε) ≤ K * h / 4 := by
      have : K ^ 2 * (2 * ε) = 2 * K * (K * ε) := by ring
      rw [this]
      nlinarith
    rw [mul_add, hKh]
    linarith

/-! ### Grouped calls: wrong-bit edges and monochromatic titles -/

/-- **Wrong-bit edges occur at public titles** (lines 2210–2211). Suppose every reader of `l` whose
bit `decide (y₀ < z x)` is the losing bit `β` has forcing loss at least `h > 0` at `l`. Then an edge
`(i, l)` with the losing bit has a second reader at `l`, the matched reader `M⁻¹(l)` of an optimal
matching, whose `z`-value differs. Since buyers sharing an incoming measure share `z`, the title is
public: its readers do not share one incoming measure. -/
theorem wrongBit_title_public [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} (hMm : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM A) {h : ℝ} (hh : 0 < h)
    (z : Buyer → ℝ) (y₀ : ℝ) {l : Title} (β : Bool)
    (hdesig : ∀ x ∈ G.readers l, decide (y₀ < z x) = β → G.HasForcingLossAtLeast hM A h x l)
    {i : Buyer} (hi : decide (y₀ < z i) = β) :
    M.symm l ∈ G.readers l ∧ z i ≠ z (M.symm l) ∧
      ∀ sameClass : Buyer → Buyer → Prop, (∀ a b, sameClass a b → z a = z b) →
        ¬ sameClass i (M.symm l) := by
  have hread : M.symm l ∈ G.readers l := by
    rw [mem_readers]
    simpa using (G.mem_perfectMatchings.mp hMm) (M.symm l)
  have hbit : decide (y₀ < z (M.symm l)) ≠ β := by
    intro hb
    have hloss := hdesig (M.symm l) hread hb
    have hno := G.max_matching_not_hasForcingLoss hM hMm hopt hh (M.symm l)
    rw [Equiv.apply_symm_apply] at hno
    exact hno hloss
  have hz : z i ≠ z (M.symm l) := by
    intro heq
    apply hbit
    rw [← heq, hi]
  exact ⟨hread, hz, fun sameClass hclass hsame => hz (hclass _ _ hsame)⟩

/-- **Monochromatic surviving titles separate the graph** (line 2212): if every title of the graph
that survives the payment is monochromatic for a nonconstant bit, its two buyer sets give a balanced
division, so the surviving graph is disconnected. -/
theorem surviving_monochromatic_separates [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {h : ℝ} (hh : 0 < h) {b : Buyer → Bool}
    (hnc : ∃ i₀ i₁ : Buyer, b i₀ ≠ b i₁)
    (hmono : ∀ l : Title, ∀ i₁ ∈ (survivingGraph G hM A h).readers l,
      ∀ i₂ ∈ (survivingGraph G hM A h).readers l, b i₁ = b i₂) :
    (survivingGraph G hM A h).HasDivision ∧
      ¬ (survivingGraph G hM A h).toSimpleGraph.Connected := by
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A
  have hdiv := (survivingGraph G hM A h).hasDivision_of_monochromatic
    (max_matching_mem_surviving G hM A hMm hopt hh) hnc hmono
  exact ⟨hdiv, hdiv.not_connected⟩

/-! ### A placement with an incoming private depot -/

/-- The threshold bits `decide (y_s < z_s(i))` of the pairs. -/
noncomputable def thresholdBits {m : ℕ} (z : Fin m → Buyer → ℝ) (y : Fin m → ℝ) : Fin m → Buyer → Bool :=
  fun s i => decide (y s < z s i)

/-- **Ordinary placement with an incoming private depot** (Lemma C.5, line 2145, and lines
2172–2174). Place the pairs at the fronts of Lemma C.1 with the common depot as mate, and choose
the orientation that pays the losing bit. Every deleted front incidence has forcing loss at least
`α - a > 0`, and it is public: its buyer and the matched reader of its title have different values
of the pair's difference, so they do not share an incoming measure. Moreover, either at least `m`
incidences are deleted, or deleting them divides the graph. -/
theorem private_depot_placement [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {m : ℕ} (base : Buyer → Title → ℝ)
    (z : Fin m → Buyer → ℝ) (y v : Fin m → ℝ) (depot : Title) {α a : ℝ}
    (hGap : ∀ s i, α ≤ |z s i - y s|)
    (hDepot : ∀ s u, u ∈ G.readers depot → |z s u - v s| ≤ a) (haα : a < α)
    (hNonconst : ∀ s, ∃ i₁ i₂ : Buyer, thresholdBits z y s i₁ ≠ thresholdBits z y s i₂) :
    ∃ (e : Fin m → Bool) (M : Buyer ≃ Title), M ∈ G.perfectMatchings ∧
      matchingScore (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) M =
        G.maxMatchingScore hM
          (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) ∧
      (∀ x ∈ deletedFrontEdges G (thresholdBits z y) (chooseFronts G (thresholdBits z y))
          (fun s => !e s),
        G.HasForcingLossAtLeast hM
          (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) (α - a) x.1 x.2 ∧
        M.symm x.2 ∈ G.readers x.2 ∧
        ∀ sameClass : Buyer → Buyer → Prop, (∀ b₁ b₂, sameClass b₁ b₂ → ∀ s, z s b₁ = z s b₂) →
          ¬ sameClass x.1 (M.symm x.2)) ∧
      (m ≤ (deletedFrontEdges G (thresholdBits z y) (chooseFronts G (thresholdBits z y))
          (fun s => !e s)).card ∨
        (G.filterEdges (fun x => x ∉ deletedFrontEdges G (thresholdBits z y)
          (chooseFronts G (thresholdBits z y)) (fun s => !e s))).HasDivision) := by
  classical
  set bits := thresholdBits z y with hbits
  set front := chooseFronts G bits with hfront
  obtain ⟨e, M, hMm, hopt, hlose⟩ := exists_losingBit_orientation G hM base z y v front
    (fun _ => depot) hGap (fun s u hu => hDepot s u hu)
  set A := pairTable base z front (fun _ => depot) e with hA
  set deleted := deletedFrontEdges G bits front (fun s => !e s) with hdel
  have hαa : 0 < α - a := by linarith
  have hdel_loss : ∀ x ∈ deleted, G.HasForcingLossAtLeast hM A (α - a) x.1 x.2 := by
    intro x hx
    rw [hdel, deletedFrontEdges, Finset.mem_filter] at hx
    obtain ⟨hxG, s, hs, hbit⟩ := hx
    have hne : decide (y s < z s x.1) ≠ e s := by
      intro h
      change bits s x.1 = !e s at hbit
      rw [hbits] at hbit
      change decide (y s < z s x.1) = !e s at hbit
      rw [hbit] at h
      cases he : e s <;> simp [he] at h
    have h := hlose s x.1 (by rw [hs]; exact hxG) hne
    rw [hs] at h
    exact h
  have hM_not_del : ∀ i, (i, M i) ∉ deleted := by
    intro i hi
    exact G.max_matching_not_hasForcingLoss hM hMm hopt hαa i (hdel_loss (i, M i) hi)
  refine ⟨e, M, hMm, hopt, fun x hx => ⟨hdel_loss x hx, ?_, ?_⟩, ?_⟩
  · rw [mem_readers]
    simpa using (G.mem_perfectMatchings.mp hMm) (M.symm x.2)
  · intro sameClass hclass hsame
    have hx' := hx
    simp only [deletedFrontEdges, Finset.mem_filter] at hx'
    obtain ⟨_, s, hs, hbit⟩ := hx'
    have hmatched : (M.symm x.2, x.2) ∉ deleted := by
      have := hM_not_del (M.symm x.2)
      rwa [Equiv.apply_symm_apply] at this
    apply hmatched
    rw [hdel, deletedFrontEdges, Finset.mem_filter]
    refine ⟨by simpa using (G.mem_perfectMatchings.mp hMm) (M.symm x.2), s, hs, ?_⟩
    have hz := hclass _ _ hsame s
    change bits s (M.symm x.2) = !e s
    change bits s x.1 = !e s at hbit
    rw [← hbit, hbits]
    simp only [thresholdBits]
    rw [hz]
  · have hC1 := lemma_C1 G bits hNonconst (fun s => !e s)
    rcases hC1 with hcard | ⟨s, hs⟩
    · exact Or.inl hcard
    · right
      have hMsurv : M ∈ (G.filterEdges (fun x => x ∉ deleted)).perfectMatchings := by
        rw [mem_perfectMatchings]
        intro i
        simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
        exact ⟨(G.mem_perfectMatchings.mp hMm) i, hM_not_del i⟩
      refine (G.filterEdges (fun x => x ∉ deleted)).hasDivision_of_monochromatic hMsurv
        (hNonconst s) ?_
      intro l i₁ hi₁ i₂ hi₂
      rw [mem_readers] at hi₁ hi₂
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter] at hi₁ hi₂
      exact hs l i₁ (G.mem_readers.mpr hi₁.1) hi₁.2 i₂ (G.mem_readers.mpr hi₂.1) hi₂.2

end OrdinaryPlacements

/-! ## Section 3: The audit decision table with an empty held chart -/

section EmptyHeldChart

variable {Buyer Title : Type*}

/-- **Completion when `C = R = ∅`** (line 2216). With `E = ∅`, the anchor reaches every demand
(`R_i ≥ K_tax D̂_i`, Section F.5 (F.2)), so an empty anchor forces every `D̂_i` to vanish, and the bank
`E ⊔ C ⊔ R` is empty. The signed-list bound of Section F.5 lowers a matched-minus-rival gap by at most
`β s_i + ν E_i + P_list D̂_i`, which is now zero, so the completed matching, an exact modeled favorite,
is an exact true favorite in every entry row. -/
theorem empty_bank_completion [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] {n : ℕ}
    (V : Fin n → CakeValuation) (reader : Buyer → Fin n) {G : BipOpenGraph Buyer Title}
    {M : Buyer ≃ Title} (hMe : ∀ i, (i, M i) ∈ G.edges) (Amodel Atrue : Buyer → Title → ℝ)
    (hfav : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M i))
    {E C R : Set ℝ} (hE : E = ∅) (hC : C = ∅) (hR : R = ∅)
    {K P β ν : ℝ} (hK : 0 < K) (Dhat s : Buyer → ℝ) (hDhat0 : ∀ i, 0 ≤ Dhat i)
    (hanchor : ∀ i, K * Dhat i ≤ (V (reader i)).val R)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (V (reader i)).val E)
    (hlist : ∀ i l, (i, l) ∈ G.edges →
      (Amodel i (M i) - Amodel i l) - (β * s i + ν * (V (reader i)).val E + P * Dhat i) ≤
        Atrue i (M i) - Atrue i l) :
    (∀ i, (V (reader i)).val (E ∪ C ∪ R) = 0) ∧ (∀ i, Dhat i = 0) ∧
      (∀ i, G.rowShortfall Atrue M i = 0) := by
  subst hE hC hR
  have hD0 : ∀ i, Dhat i = 0 := by
    intro i
    have h := hanchor i
    rw [CakeValuation.val_empty] at h
    have h0 := hDhat0 i
    nlinarith
  have hs0 : ∀ i, s i = 0 := by
    intro i
    have h := hs i
    rw [CakeValuation.val_empty] at h
    linarith [h.1, h.2]
  refine ⟨fun i => by simp, hD0, fun i => rowShortfall_eq_zero_of_favorite (hMe i) ?_⟩
  intro l hil
  have h := hlist i l hil
  rw [hD0 i, hs0 i, CakeValuation.val_empty] at h
  have := hfav i l hil
  linarith

/-- **A failed rebalancing measures the two crops** (lines 2217–2218). With `E = ∅` the inherited
tail value `s_i = ∫_E r dv_i` vanishes, so the effective unspent value is `U_i = Δ D*_i` and
`Δ D*_i / U_i = 1` in every positive row. In particular the crops are significant for every
threshold `d_* ≤ 1`, and Lemma A.2 supplies the two-crop measurement. -/
theorem failed_rebalancing_crop_share (v : CakeValuation) {E : Set ℝ} (hE : E = ∅) {s Δ Dstar U : ℝ}
    (hs : 0 ≤ s ∧ s ≤ v.val E) (hU : U = s + Δ * Dstar) (hUpos : 0 < U) {dstar : ℝ}
    (hd : dstar ≤ 1) :
    Δ * Dstar / U = 1 ∧ dstar ≤ Δ * Dstar / U := by
  subst hE
  have hs0 : s = 0 := by rw [CakeValuation.val_empty] at hs; linarith [hs.1, hs.2]
  have hU' : U = Δ * Dstar := by rw [hU, hs0, zero_add]
  have h1 : Δ * Dstar / U = 1 := by rw [← hU']; exact div_self hUpos.ne'
  exact ⟨h1, h1 ▸ hd⟩

/-- **The bank after a successful rebalancing** (lines 2218–2219). With `E = ∅` the restored bank is
`C ⊔ R`, so its value is `c_i + R_i`, and the held chart has share `0`, so the significance test
`E_i / B_i ≥ e_*` fails for every `e_* > 0`: a significant held tail is impossible. -/
theorem successful_rebalancing_bank (v : CakeValuation) {E C R : Set ℝ} (hE : E = ∅)
    (hCR : Disjoint C R) (hRm : MeasurableSet R) {estar : ℝ} (hestar : 0 < estar) :
    v.val (E ∪ C ∪ R) = v.val C + v.val R ∧ ¬ estar ≤ v.val E / v.val (E ∪ C ∪ R) := by
  subst hE
  rw [Set.empty_union, CakeValuation.val_empty, zero_div]
  exact ⟨v.val_union_disjoint hCR hRm, not_le.mpr hestar⟩

/-- **The share tests with `E = ∅`** (line 2219 and Section F.5, lines 2878–2880): the restored bank
is `C ⊔ R`, so in every positive row the shares of `C` and of `R` add up to one. Consequently the
two share tests coincide: two positive rows differ in their `C`-share exactly as much as in their
`R`-share, and the held chart has share `0` in every row. -/
theorem empty_chart_share_ranges (c R : Buyer → ℝ) {i j : Buyer} (hi : 0 < c i + R i)
    (hj : 0 < c j + R j) :
    c i / (c i + R i) + R i / (c i + R i) = 1 ∧
    |c i / (c i + R i) - c j / (c j + R j)| = |R i / (c i + R i) - R j / (c j + R j)| := by
  have hsi : c i / (c i + R i) + R i / (c i + R i) = 1 := by
    rw [← add_div, div_self hi.ne']
  have hsj : c j / (c j + R j) + R j / (c j + R j) = 1 := by
    rw [← add_div, div_self hj.ne']
  refine ⟨hsi, ?_⟩
  have : c i / (c i + R i) - c j / (c j + R j) = -(R i / (c i + R i) - R j / (c j + R j)) := by
    linarith
  rw [this, abs_neg]

/-- **A funded signal has inverse-polynomial range** ((F.3) with `E = ∅`, line 2220). In the
attaining row the shares of `C` and of the anchor `R` sum to one, the anchor share is at most
`C₃ K_tax g`, and a funded signal has `g ≥ t c₀`. Then `g ≥ 1 / (t⁻¹ + C₃ K_tax)`. -/
theorem funded_signal_range {c₀ ρ g t CK : ℝ} (hsum : c₀ + ρ = 1) (hρ : ρ ≤ CK * g)
    (hfund : t * c₀ ≤ g) (ht : 0 < t) (hCK : 0 ≤ CK) :
    1 / (1 / t + CK) ≤ g := by
  have hc₀ : c₀ ≤ g / t := by rw [le_div_iff₀ ht]; linarith
  have hpos : 0 < 1 / t + CK := by positivity
  rw [div_le_iff₀ hpos]
  have : g * (1 / t + CK) = g / t + CK * g := by ring
  linarith

/-- **A signal below its trigger leaves a calibrated reserve** (Section F.5, lines 2892–2893, with
`E = ∅`): if `g < t c₀`, the reserve share satisfies `c₀ ≥ 1 / (1 + C₃ K_tax t)`. -/
theorem unfunded_reserve_share {c₀ ρ g t CK : ℝ} (hsum : c₀ + ρ = 1) (hρ : ρ ≤ CK * g)
    (hunf : g < t * c₀) (hCK : 0 ≤ CK) (ht : 0 ≤ t) :
    1 / (1 + CK * t) ≤ c₀ := by
  have hpos : 0 < 1 + CK * t := by positivity
  rw [div_le_iff₀ hpos]
  have : CK * g ≤ CK * (t * c₀) := mul_le_mul_of_nonneg_left hunf.le hCK
  nlinarith

/-- Rescaling a table by the paying-bank value `B > 0` rescales forcing losses by `1 / B`. -/
lemma hasForcingLossAtLeast_div [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {hM : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {h B : ℝ} (hB : 0 < B) {i : Buyer} {l : Title}
    (hloss : G.HasForcingLossAtLeast hM A h i l) :
    G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B) (h / B) i l := by
  have hscore : ∀ M' : Buyer ≃ Title,
      matchingScore (fun i' l' => A i' l' / B) M' = matchingScore A M' / B := by
    intro M'
    unfold matchingScore
    exact (Finset.sum_div Finset.univ (fun j => A j (M' j)) B).symm
  have hmax : G.maxMatchingScore hM (fun i' l' => A i' l' / B) = G.maxMatchingScore hM A / B := by
    obtain ⟨M₀, hM₀, heq₀⟩ := G.exists_max_matching hM A
    apply le_antisymm
    · unfold BipOpenGraph.maxMatchingScore
      rw [Finset.sup'_le_iff]
      intro M' hM'
      rw [hscore M']
      exact div_le_div_of_nonneg_right (G.matchingScore_le_maxMatchingScore hM A hM') hB.le
    · rw [← heq₀, ← hscore M₀]
      exact G.matchingScore_le_maxMatchingScore hM _ hM₀
  intro M' hM'
  rw [hscore M', hmax]
  have hdiv := div_le_div_of_nonneg_right (hloss M' hM') hB.le
  rwa [sub_div] at hdiv

/-- **A private-price error pays the weighted deletions of Lemma D.1** (line 2146 and
Section F.5, lines 2848–2849). Lemma D.1 supplies incidences `E_sel` of total reciprocal-degree weight
greater than `1/8` and forcing loss at least `b` in entrance units. In paying-bank units `B > 0`
their forcing loss is at least `b / B`. For any payment threshold `0 < h ≤ b / B` and a trial matching
of row shortfall at most `t` (the matched row error `b_i / B_i`), the raised-table subsidies support
an optimal matching with slack at least `h / k` at every selected incidence and total at most
`k³ (t + h / k)`. -/
theorem private_price_payment [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) {k : ℕ}
    (hk : Fintype.card Buyer = k) {Esel : Finset (Buyer × Title)} (hEsel : Esel ⊆ G.edges)
    (hweight : (1 : ℝ) / 8 < ∑ e ∈ Esel, 1 / (G.titleDeg e.2 : ℝ))
    {b B : ℝ} (hB : 0 < B) (hloss : ∀ e ∈ Esel, G.HasForcingLossAtLeast hM A b e.1 e.2)
    {h : ℝ} (hh : 0 < h) (hhb : h ≤ b / B)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) {t : ℝ} (ht0 : 0 ≤ t)
    (hshort : ∀ i, G.rowShortfall (fun i' l' => A i' l' / B) M₀ i ≤ t) :
    (∀ e ∈ Esel, G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B) (b / B) e.1 e.2) ∧
    (1 : ℝ) / 8 < ∑ e ∈ Esel, 1 / (G.titleDeg e.2 : ℝ) ∧
    ∃ M ∈ G.perfectMatchings,
      matchingScore (fun i' l' => A i' l' / B) M = G.maxMatchingScore hM (fun i' l' => A i' l' / B) ∧
      G.IsSupportingSubsidy (fun i' l' => A i' l' / B) M
        (G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M) ∧
      (∀ e ∈ Esel, h / (k : ℝ) ≤ supportSlack (fun i' l' => A i' l' / B) M
        (G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M) e.1 e.2) ∧
      ∑ l : Title, G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M l ≤
        (k : ℝ) ^ 3 * (t + h / (k : ℝ)) := by
  subst hk
  have hlossB : ∀ e ∈ Esel, G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B) (b / B) e.1 e.2 :=
    fun e he => hasForcingLossAtLeast_div hB (hloss e he)
  have hlossH : ∀ i l, (i, l) ∈ Esel →
      G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B) h i l :=
    fun i l hil => hasForcingLossAtLeast_mono' hhb (hlossB (i, l) hil)
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM (fun i' l' => A i' l' / B)
  obtain ⟨_, _, hsupp, hslack, _, hcube⟩ :=
    G.raisedTable_minSubsidy_properties hM _ hM₀ hMm hopt ht0 hshort hh hEsel hlossH
  exact ⟨hlossB, hweight, M, hMm, hopt, hsupp, fun e he => hslack e.1 e.2 he, hcube⟩

end EmptyHeldChart

/-! ## Section 4: The funded exchange halves a degree -/

section FundedExchange

variable {Buyer Title : Type*}

/-- In a connected graph with a perfect matching, a signed vector of range at least `g` has a
threshold `y₀` at distance at least `g / (2k)` from every value, and some title has one reader
above `y₀` and one reader below it. -/
theorem exists_title_readers_apart_of_connected [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G' : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    (hM : M ∈ G'.perfectMatchings) (hconn : G'.toSimpleGraph.Connected)
    {z : Buyer → ℝ} {g : ℝ} (hg : 0 < g) {k : ℕ} (hk : Fintype.card Buyer ≤ k)
    (hrange : ∃ i₁ i₂ : Buyer, g ≤ z i₂ - z i₁) :
    ∃ y₀ : ℝ, (∀ i, g / (2 * (k : ℝ)) ≤ |z i - y₀|) ∧
      ∃ j : Title, ∃ w ∈ G'.readers j, ∃ u ∈ G'.readers j, y₀ < z w ∧ z u ≤ y₀ := by
  obtain ⟨y₀, hnc, hgap⟩ := exists_widest_gap_midpoint hg hk hrange
  refine ⟨y₀, hgap, ?_⟩
  by_contra hno
  refine (G'.hasDivision_of_monochromatic hM (b := fun i => decide (y₀ < z i)) hnc ?_).not_connected
    hconn
  intro l i₁ hi₁ i₂ hi₂
  by_contra hne
  apply hno
  refine ⟨l, ?_⟩
  by_cases h1 : y₀ < z i₁
  · have h2 : ¬ y₀ < z i₂ := by
      intro h2
      apply hne
      simp [h1, h2]
    exact ⟨i₁, hi₁, i₂, hi₂, h1, not_lt.mp h2⟩
  · have h2 : y₀ < z i₂ := by
      by_contra h2
      apply hne
      simp [h1, h2]
    exact ⟨i₂, hi₂, i₁, hi₁, h2, not_lt.mp h1⟩

/-- The exchanged table of a signed exchange installed at titles `j` and `l` (lines 2235–2240):
title `j` gains the bonus `κ y_i`, title `l` the opposite bonus, and `E` is the installation error. -/
def exchTable [DecidableEq Title] (A : Buyer → Title → ℝ) (y : Buyer → ℝ) (κ : ℝ) (j l : Title)
    (E : Buyer → Title → ℝ) (i : Buyer) (t : Title) : ℝ :=
  A i t + κ * ((if t = j then y i else 0) - (if t = l then y i else 0)) + E i t

lemma sum_ite_apply_eq_symm [Fintype Buyer] [DecidableEq Title] (M : Buyer ≃ Title)
    (y : Buyer → ℝ) (j : Title) :
    (∑ i : Buyer, if M i = j then y i else 0) = y (M.symm j) := by
  rw [Finset.sum_eq_single (M.symm j)]
  · simp
  · intro i _ hne
    have hMi : M i ≠ j := fun h => hne (by rw [← h]; simp)
    simp [hMi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matching-weight formula of a signed exchange: the matching collects `κ y` from the reader
it places at `j` and pays `κ y` for the reader it places at `l`. -/
lemma matchingScore_exchTable [Fintype Buyer] [DecidableEq Title] (A : Buyer → Title → ℝ)
    (y : Buyer → ℝ) (κ : ℝ) (j l : Title) (E : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    matchingScore (exchTable A y κ j l E) M =
      matchingScore A M + κ * (y (M.symm j) - y (M.symm l)) + matchingScore E M := by
  unfold matchingScore exchTable
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_ite_apply_eq_symm M y j, sum_ite_apply_eq_symm M y l]

/-- Two-column comparison of a competing matching `M` with the witnessing matching `M₀`
(lines 2236–2242): `M₀` started within `ζ` of the optimum and holds a globally lowest `y`-reader
at `l`, so its lead over `M` is at least the high reader's advantage at `j`, less `ζ` and the
whole-host error. -/
theorem exchange_score_comparison [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (y : Buyer → ℝ) (κ : ℝ) (j l : Title) (E : Buyer → Title → ℝ)
    {M₀ M : Buyer ≃ Title} (hMm : M ∈ G.perfectMatchings) {ζ ε : ℝ}
    (hM₀loss : G.maxMatchingScore hM A - ζ < matchingScore A M₀)
    (herr : |matchingScore E M - matchingScore E M₀| ≤ ε) :
    -ζ + κ * (y (M₀.symm j) - y (M.symm j)) + κ * (y (M.symm l) - y (M₀.symm l)) - ε ≤
      matchingScore (exchTable A y κ j l E) M₀ - matchingScore (exchTable A y κ j l E) M := by
  have hA : matchingScore A M ≤ G.maxMatchingScore hM A :=
    G.matchingScore_le_maxMatchingScore hM A hMm
  have hE := (abs_le.mp herr).2
  rw [matchingScore_exchTable, matchingScore_exchTable]
  rw [mul_sub, mul_sub, mul_sub, mul_sub]
  linarith

/-- Forcing loss of a low reader at `j` on the exchanged table. -/
theorem exchange_forcingLoss [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (y : Buyer → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {j l : Title}
    (E : Buyer → Title → ℝ) {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings) {ζ ε D : ℝ}
    (hM₀loss : G.maxMatchingScore hM A - ζ < matchingScore A M₀)
    {uMin : Buyer} (hmin : ∀ i, y uMin ≤ y i) (hl : M₀ uMin = l)
    (herr : ∀ M ∈ G.perfectMatchings, |matchingScore E M - matchingScore E M₀| ≤ ε)
    {u : Buyer} (hD : D ≤ κ * (y (M₀.symm j) - y u) - ζ - ε) :
    G.HasForcingLossAtLeast hM (exchTable A y κ j l E) D u j := by
  intro M hMth
  obtain ⟨hMm, hMu⟩ := G.mem_matchingsThrough.mp hMth
  have hsj : M.symm j = u := by rw [← hMu]; simp
  have hsl : M₀.symm l = uMin := by rw [← hl]; simp
  have hcmp := exchange_score_comparison G hM A y κ j l E hMm hM₀loss (herr M hMm)
  have hW : matchingScore (exchTable A y κ j l E) M₀ ≤
      G.maxMatchingScore hM (exchTable A y κ j l E) :=
    G.matchingScore_le_maxMatchingScore hM _ hM₀
  rw [hsj, hsl] at hcmp
  have hκy : 0 ≤ κ * (y (M.symm l) - y uMin) :=
    mul_nonneg hκ (sub_nonneg.mpr (hmin _))
  linarith

/-- **Why a funded exchange can halve a degree** (Lemma C.5, lines 2224–2243).
Let `z` be a signed vector of range at least `g > 0` in paying-bank units, `k ≥ |Buyer|` and
`ζ = g / (100 k²)`. Omit from the entry graph `G` every edge of baseline forcing loss at least `ζ`,
giving `survivingGraph G hM A ζ`.
1. Each surviving edge lies on a matching of baseline loss below `ζ`, all of whose edges survive.
2. The surviving graph keeps a perfect matching, so if it is disconnected, paying for the omitted
   edges divides the graph.
3. Otherwise some title `j` has two surviving readers whose `z`-values differ by at least `g / k`.
   For `y = z` or `y = -z`, a surviving reader `iHigh` of `j` exceeds a set `S` of at least half of
   the original readers of `j` by `g / (2k)`. A witnessing matching `M₀` of `(iHigh, j)` with loss
   below `ζ` places a globally lowest `y`-reader at a title `l ≠ j`. For any installation of the
   exchange at `j, l` with bonus factor `κ ≥ 1/2` and whole-host error at most `g / (8k)` between
   matchings, every edge from `S` to `j` has forcing loss at least `g / (10k) > ζ`. Deleting these
   edges at least halves the degree of `j`. Finally, `j` has two readers with different `z`-values.
   Buyers sharing an incoming measure share their `z`-values, so these two readers lie in different
   classes, and in an enclosed call `j` was public at the preceding entrance. -/
theorem funded_exchange_degree_halving [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {k : ℕ} (hk : Fintype.card Buyer ≤ k)
    (A : Buyer → Title → ℝ) (z : Buyer → ℝ) {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ i₂ : Buyer, g ≤ z i₂ - z i₁)
    {ζ : ℝ} (hζ : ζ = g / (100 * (k : ℝ) ^ 2)) :
    (∀ e ∈ (survivingGraph G hM A ζ).edges,
      ∃ M₀ ∈ (survivingGraph G hM A ζ).perfectMatchings,
        M₀ e.1 = e.2 ∧ G.maxMatchingScore hM A - ζ < matchingScore A M₀) ∧
    (survivingGraph G hM A ζ).perfectMatchings.Nonempty ∧
    (¬ (survivingGraph G hM A ζ).toSimpleGraph.Connected →
      (survivingGraph G hM A ζ).HasDivision) ∧
    ζ < g / (10 * (k : ℝ)) ∧
    ((survivingGraph G hM A ζ).toSimpleGraph.Connected →
      ∃ (j l : Title) (y : Buyer → ℝ) (iHigh uMin : Buyer) (S : Finset Buyer)
        (M₀ : Buyer ≃ Title),
        (∃ w ∈ (survivingGraph G hM A ζ).readers j, ∃ u ∈ (survivingGraph G hM A ζ).readers j,
          g / (k : ℝ) ≤ z w - z u) ∧
        (y = z ∨ y = -z) ∧
        iHigh ∈ (survivingGraph G hM A ζ).readers j ∧
        S ⊆ G.readers j ∧ (G.titleDeg j + 1) / 2 ≤ S.card ∧
        (∀ u ∈ S, g / (2 * (k : ℝ)) ≤ y iHigh - y u) ∧
        M₀ ∈ (survivingGraph G hM A ζ).perfectMatchings ∧ M₀ iHigh = j ∧
        G.maxMatchingScore hM A - ζ < matchingScore A M₀ ∧
        (∀ i, y uMin ≤ y i) ∧ M₀ uMin = l ∧ l ≠ j ∧
        (∀ (κ ε : ℝ) (E : Buyer → Title → ℝ), 1 / 2 ≤ κ → ε ≤ g / (8 * (k : ℝ)) →
          (∀ M ∈ G.perfectMatchings, ∀ M' ∈ G.perfectMatchings,
            |matchingScore E M - matchingScore E M'| ≤ ε) →
          ∀ u ∈ S, G.HasForcingLossAtLeast hM (exchTable A y κ j l E) (g / (10 * (k : ℝ))) u j) ∧
        2 * (G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤ G.titleDeg j ∧
        ∀ sameClass : Buyer → Buyer → Prop, (∀ a b, sameClass a b → z a = z b) →
          ∃ a ∈ G.readers j, ∃ b ∈ G.readers j, ¬ sameClass a b) := by
  classical
  have hk1 : 1 ≤ k := le_trans Fintype.card_pos hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hζpos : 0 < ζ := by rw [hζ]; positivity
  -- All thresholds as multiples of `c = g / k`.
  set c : ℝ := g / (k : ℝ) with hc
  have hcpos : 0 < c := by positivity
  have e2 : g / (2 * (k : ℝ)) = c / 2 := by rw [hc, div_div, mul_comm]
  have e8 : g / (8 * (k : ℝ)) = c / 8 := by rw [hc, div_div, mul_comm]
  have e10 : g / (10 * (k : ℝ)) = c / 10 := by rw [hc, div_div, mul_comm]
  have hζle : ζ ≤ c / 100 := by
    rw [hζ, hc, div_div]
    apply div_le_div_of_nonneg_left hg.le (by positivity)
    nlinarith
  obtain ⟨Mstar, hMstar, hopt⟩ := G.exists_max_matching hM A
  have hMstarS : Mstar ∈ (survivingGraph G hM A ζ).perfectMatchings :=
    max_matching_mem_surviving G hM A hMstar hopt hζpos
  refine ⟨fun e he => exists_low_loss_matching_of_mem_surviving G hM A he, ⟨Mstar, hMstarS⟩,
    fun hnc => hasDivision_of_not_connected hMstarS hnc, by rw [e10]; linarith, ?_⟩
  intro hconn
  obtain ⟨y₀, hgap, j, w, hw, u, hu, hwy, huy⟩ :=
    exists_title_readers_apart_of_connected hMstarS hconn hg hk hrange
  have hw_gap : y₀ + c / 2 ≤ z w := by
    have h := hgap w
    rw [abs_of_pos (by linarith), e2] at h
    linarith
  have hu_gap : z u ≤ y₀ - c / 2 := by
    have h := hgap u
    rw [abs_of_nonpos (by linarith), e2] at h
    linarith
  have hSG : ∀ {x}, x ∈ (survivingGraph G hM A ζ).readers j → x ∈ G.readers j :=
    fun hx => survivingGraph_readers_subset j hx
  -- Split the original readers of `j` at the threshold `y₀`.
  set R := G.readers j with hR
  have hcard : (R.filter (fun x => z x ≤ y₀)).card + (R.filter (fun x => ¬ z x ≤ y₀)).card =
      R.card := Finset.card_filter_add_card_filter_not _
  have key : ∃ (y : Buyer → ℝ) (iHigh : Buyer) (S : Finset Buyer),
      (y = z ∨ y = -z) ∧ iHigh ∈ (survivingGraph G hM A ζ).readers j ∧ S ⊆ R ∧
      (R.card + 1) / 2 ≤ S.card ∧ ∀ x ∈ S, c / 2 ≤ y iHigh - y x := by
    by_cases hLo : R.card ≤ 2 * (R.filter (fun x => z x ≤ y₀)).card
    · refine ⟨z, w, R.filter (fun x => z x ≤ y₀), Or.inl rfl, hw, Finset.filter_subset _ _,
        by omega, ?_⟩
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      linarith
    · refine ⟨-z, u, R.filter (fun x => ¬ z x ≤ y₀), Or.inr rfl, hu, Finset.filter_subset _ _,
        by omega, ?_⟩
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      push Not at hx'
      simp only [Pi.neg_apply]
      linarith
  obtain ⟨y, iHigh, S, hy, hiHigh, hSR, hScard, hSgap⟩ := key
  obtain ⟨M₀, hM₀S, hM₀i, hM₀loss⟩ := exists_low_loss_matching_of_mem_surviving G hM A
    (e := (iHigh, j)) ((survivingGraph G hM A ζ).mem_readers.mp hiHigh)
  replace hM₀i : M₀ iHigh = j := hM₀i
  have hM₀G : M₀ ∈ G.perfectMatchings := survivingGraph_perfectMatchings_subset hM₀S
  obtain ⟨uMin, -, huMin⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have hmin : ∀ i, y uMin ≤ y i := fun i => huMin i (Finset.mem_univ i)
  have hdeg : 1 ≤ R.card := Finset.card_pos.mpr ⟨iHigh, hSG hiHigh⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlj : M₀ uMin ≠ j := by
    intro h
    have hsame : uMin = iHigh := M₀.injective (h.trans hM₀i.symm)
    obtain ⟨x, hx⟩ := hSne
    have h1 := hSgap x hx
    have h2 := hmin x
    rw [hsame] at h2
    linarith
  have hsymm : M₀.symm j = iHigh := by rw [← hM₀i]; simp
  refine ⟨j, M₀ uMin, y, iHigh, uMin, S, M₀, ⟨w, hw, u, hu, by linarith⟩, hy, hiHigh, hSR,
    hScard, fun x hx => by rw [e2]; exact hSgap x hx, hM₀S, hM₀i, hM₀loss, hmin, rfl, hlj,
    ?_, ?_, fun sameClass hclass => ⟨w, hSG hw, u, hSG hu, fun h => by
      have := hclass w u h
      linarith⟩⟩
  · intro κ ε E hκ hε herr x hx
    refine exchange_forcingLoss G hM A y (by linarith : (0 : ℝ) ≤ κ) E hM₀G hM₀loss hmin rfl
      (fun M hMm => herr M hMm M₀ hM₀G) ?_
    rw [hsymm, e10]
    rw [e8] at hε
    have h1 := hSgap x hx
    have h2 : (1 / 2) * (c / 2) ≤ κ * (y iHigh - y x) :=
      mul_le_mul hκ h1 (by positivity) (by linarith)
    linarith
  · -- Paying for `S` at `j` leaves at most half of the readers of `j`.
    have hsub : (G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).readers j ⊆ R \ S := by
      intro x hx
      rw [mem_readers] at hx
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter, true_and] at hx
      rw [Finset.mem_sdiff, hR, mem_readers]
      exact ⟨hx.1, hx.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hSR] at hle
    unfold titleDeg
    rw [← hR]
    omega

/-- A title with two readers of different `z`-values is public with respect to any grouping of the
buyers in which buyers of one group share their `z`-values (lines 2241–2243). -/
theorem not_private_of_readers_differ [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {z : Buyer → ℝ} {j : Title}
    (hdiff : ∃ a ∈ G.readers j, ∃ b ∈ G.readers j, z a ≠ z b)
    (sameClass : Buyer → Buyer → Prop) (hclass : ∀ a b, sameClass a b → z a = z b) :
    ∃ a ∈ G.readers j, ∃ b ∈ G.readers j, ¬ sameClass a b := by
  obtain ⟨a, ha, b, hb, hab⟩ := hdiff
  exact ⟨a, ha, b, hb, fun h => hab (hclass a b h)⟩

/-- Paying for the low readers of `j` (line 2240): if every edge from `S` to `j` has forcing loss at
least `h > 0` on the exchanged table `A'`, the raised-table minimum subsidies of an optimal matching
support it on `A'` and leave slack at least `h / |Buyer|` at every such edge. -/
theorem pay_low_readers [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    [Nonempty Buyer] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A' : Buyer → Title → ℝ) {S : Finset Buyer} {j : Title} (hS : S ⊆ G.readers j)
    {h : ℝ} (hh : 0 < h) (hloss : ∀ u ∈ S, G.HasForcingLossAtLeast hM A' h u j) :
    ∃ M ∈ G.perfectMatchings, matchingScore A' M = G.maxMatchingScore hM A' ∧
      G.IsSupportingSubsidy A' M (G.minSubsidy (raisedTable A' (S.image (fun u => (u, j))) h) M) ∧
      ∀ u ∈ S, h / (Fintype.card Buyer : ℝ) ≤
        supportSlack A' M (G.minSubsidy (raisedTable A' (S.image (fun u => (u, j))) h) M) u j := by
  obtain ⟨M, hMm, hopt⟩ := G.exists_max_matching hM A'
  have hD : S.image (fun u => (u, j)) ⊆ G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_readers.mp (hS hu)
  have hlossD : ∀ i l, (i, l) ∈ S.image (fun u => (u, j)) → G.HasForcingLossAtLeast hM A' h i l := by
    intro i l hil
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hloss u hu
  refine ⟨M, hMm, hopt, G.isSupportingSubsidy_raisedTable_minSubsidy hM A' hMm hopt hh hlossD, ?_⟩
  intro u hu
  exact G.supportSlack_raisedTable_minSubsidy hM A' hMm hopt hh hD hlossD
    (Finset.mem_image.mpr ⟨u, hu, rfl⟩)

end FundedExchange

/-! ## Section 5: The cost of the last scale -/

section Cost

variable {Buyer Title : Type*}

/-- A genuine entrance can choose a minimum-degree depot. -/
theorem exists_minDegree_depot [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Title] (G : BipOpenGraph Buyer Title) :
    ∃ d : Title, ∀ l, G.titleDeg d ≤ G.titleDeg l := by
  obtain ⟨d, -, hd⟩ := Finset.exists_min_image Finset.univ G.titleDeg Finset.univ_nonempty
  exact ⟨d, fun l => hd l (Finset.mem_univ l)⟩

/-- **The minimum-degree depot** (line 2253): `k deg(d_dep) ≤ |G|`. -/
theorem minDegree_depot_mul_le [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {d : Title}
    (hmin : ∀ l, G.titleDeg d ≤ G.titleDeg l) :
    Fintype.card Title * G.titleDeg d ≤ G.edges.card := by
  have h := G.sum_titleDeg
  unfold numEdges at h
  rw [← h]
  calc Fintype.card Title * G.titleDeg d = ∑ _l : Title, G.titleDeg d := by simp
    _ ≤ ∑ l : Title, G.titleDeg l := Finset.sum_le_sum fun l _ => hmin l

/-- A graph with a perfect matching has at least `k` open incidences. -/
theorem card_le_numEdges [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty) :
    Fintype.card Buyer ≤ G.edges.card := by
  obtain ⟨M, hMm⟩ := hM
  have hMe := G.mem_perfectMatchings.mp hMm
  have h := G.sum_buyerDeg
  unfold numEdges at h
  rw [← h]
  calc Fintype.card Buyer = ∑ _i : Buyer, 1 := by simp
    _ ≤ ∑ i : Buyer, G.buyerDeg i := Finset.sum_le_sum fun i _ =>
        Finset.card_pos.mpr ⟨M i, G.mem_neighbors.mpr (hMe i)⟩

/-- **Readings at a genuine entrance** (lines 2252–2255): home, depot, shell, quota and individual
old-price readings cost `O(|G| + k deg(d_dep) + km)`, and a genuine rebalancing test costs
`O(|G| + k deg(d_dep))`. With a minimum-degree depot both together cost `O(|G| + km)`. -/
theorem genuine_entrance_cost [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {k m : ℕ} (hT : Fintype.card Title = k)
    {d : Title} (hmin : ∀ l, G.titleDeg d ≤ G.titleDeg l) {C : ℝ} (hC : 0 ≤ C)
    {qRead qRebal : ℝ}
    (hRead : qRead ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d + (k : ℝ) * m))
    (hRebal : qRebal ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d)) :
    qRead + qRebal ≤ 4 * C * ((G.edges.card : ℝ) + (k : ℝ) * m) := by
  have hdep : (k : ℝ) * G.titleDeg d ≤ G.edges.card := by
    rw [← hT]; exact_mod_cast minDegree_depot_mul_le G hmin
  have hkm : 0 ≤ (k : ℝ) * m := by positivity
  have h1 : C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d + (k : ℝ) * m) ≤
      C * (2 * (G.edges.card : ℝ) + (k : ℝ) * m) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d) ≤ C * (2 * (G.edges.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hE : (0 : ℝ) ≤ G.edges.card := by positivity
  nlinarith

open scoped Classical in
/-- **Readings at an enclosed entrance** (lines 2255–2257): every title private to one incoming
measure class needs one incoming reading, and Appendix D costs `O(e_pub + k (d_H + 1))`, where
`e_pub` counts the public incidences. The private readings fit in the same bound, since there are at
most `k` titles. -/
theorem enclosed_entrance_cost [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {ι : Type*} (cls : Buyer → ι)
    {k dH : ℕ} (hT : Fintype.card Title = k) {C : ℝ} {qPriv qFit : ℝ}
    (hPriv : qPriv ≤
      ((Finset.univ.filter (fun l : Title => ∃ c, ∀ x ∈ G.readers l, cls x = c)).card : ℝ))
    (hFit : qFit ≤ C * (((G.edges.filter
      (fun e : Buyer × Title => ¬ ∃ c, ∀ x ∈ G.readers e.2, cls x = c)).card : ℝ) +
        (k : ℝ) * (dH + 1))) :
    qPriv + qFit ≤ (C + 1) * (((G.edges.filter
      (fun e : Buyer × Title => ¬ ∃ c, ∀ x ∈ G.readers e.2, cls x = c)).card : ℝ) +
        (k : ℝ) * (dH + 1)) := by
  have hpriv_le : ((Finset.univ.filter (fun l : Title => ∃ c, ∀ x ∈ G.readers l, cls x = c)).card
      : ℝ) ≤ k := by
    rw [← hT]; exact_mod_cast Finset.card_filter_le _ _
  have hk : (k : ℝ) ≤ (k : ℝ) * (dH + 1) := by
    have : (1 : ℝ) ≤ (dH : ℝ) + 1 := by have := (Nat.cast_nonneg dH : (0 : ℝ) ≤ dH); linarith
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have he : (0 : ℝ) ≤ ((G.edges.filter
      (fun e : Buyer × Title => ¬ ∃ c, ∀ x ∈ G.readers e.2, cls x = c)).card : ℝ) := by positivity
  nlinarith

/-- **Cost of the last scale at a genuine entrance** (lines 2249–2261): the entrance readings and
the rebalancing test cost `O(|G| + k deg(d_dep) + km)`, the public face marks and readings `O(km)`,
and the terms and window probes of the selected signed tests `O(k (m + 1) + k log N)`. With a
minimum-degree depot the total is `O(|G| + km + k log N)`. -/
theorem last_scale_cost [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty) {k m : ℕ}
    (hk : Fintype.card Buyer = k) (hT : Fintype.card Title = k) {d : Title}
    (hmin : ∀ l, G.titleDeg d ≤ G.titleDeg l) {C N : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N)
    {qRead qRebal qFace qSigned : ℝ}
    (hRead : qRead ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d + (k : ℝ) * m))
    (hRebal : qRebal ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d))
    (hFace : qFace ≤ C * ((k : ℝ) * m))
    (hSigned : qSigned ≤ C * ((k : ℝ) * (m + 1) + (k : ℝ) * Real.log N)) :
    qRead + qRebal + qFace + qSigned ≤
      6 * C * ((G.edges.card : ℝ) + (k : ℝ) * m + (k : ℝ) * Real.log N) := by
  have hent := genuine_entrance_cost G hT hmin hC hRead hRebal
  have hkE : (k : ℝ) ≤ G.edges.card := by rw [← hk]; exact_mod_cast card_le_numEdges G hM
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hklog : 0 ≤ (k : ℝ) * Real.log N := by positivity
  have hkm : 0 ≤ (k : ℝ) * m := by positivity
  have hS : C * ((k : ℝ) * (m + 1) + (k : ℝ) * Real.log N) ≤
      C * ((G.edges.card : ℝ) + (k : ℝ) * m + (k : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hC
  have hF : C * ((k : ℝ) * m) ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * m + (k : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hC
  have hE4 : 4 * C * ((G.edges.card : ℝ) + (k : ℝ) * m) ≤
      4 * C * ((G.edges.card : ℝ) + (k : ℝ) * m + (k : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end Cost

end LastScale

open LastScale BipOpenGraph in
open scoped Classical in
/-- **Lemma C.5 (Return at the last scale)** (`res:C.5`, PDF pp. 41–43, lines 2135–2262),
packaged as the conjunction of its parts, each proved above in `LeanCubic.UpperBound.LastScale`.

* *Completion.* The reference reader's cuts complete the first working slot with supporting
  subsidies, an equal share of the surplus and the score boost `ℓ = u H_Z / N⁴`, so the matched
  title is an exact modeled favorite that leads every nominated rival by `ℓ`; the second slot is
  completed without boosts and with zero modeled shortfall; and with `E = C = R = ∅` the completed
  matching is an exact true favorite.
* *The decision table with `E = ∅`.* A failed rebalancing has crop share `1`, so it measures the two
  crops; after a successful rebalancing the bank is `C ⊔ R`, no held tail is significant and the
  two share tests coincide; a funded
  signal has range at least `1 / (t⁻¹ + C₃ K_tax)`, and an unfunded one leaves a reserve share at
  least `1 / (1 + C₃ K_tax t)`.
* *A funded exchange halves a degree* unless the surviving graph divides after paying for the
  pruned edges.
* *Ordinary placements.* At a genuine entrance a comparable-stock placement deletes
  `Ω(min{m, max_i deg(i)})` edges or splits the graph, and the reserve can pay for it; the fine-stock
  window checks cannot fail at the calibrated outcome, and the marks are paid on `C`; with an
  incoming private depot the placement deletes `m` distinct public incidences or splits.
* *Private prices.* The weighted deletions of Lemma D.1 are paid.
* *Cost.* The minimum-degree depot satisfies `k deg(d_dep) ≤ |G|`, so the genuine-entrance
  readings cost `O(|G| + km)`, an enclosed entrance costs `O(e_pub + k (d_H + 1))`, and the last scale
  costs `O(|G| + km + k log N)` in all. -/
theorem lemma_C_5_last_scale_return :
    -- `boosted_slot_completion`
    (∀ {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {k : ℕ} (_ : Fintype.card Buyer = k)
    (V : Fin n → CakeValuation) (r : Fin n) {a b : ℝ} (_ : 0 ≤ a) (_ : a ≤ b) (_ : b ≤ 1)
    (_ : 0 < (V r).val (Set.Ioc a b))
    {T : ℕ} (_ : 3 ≤ T) {u H_Z : ℝ} (_ : 0 < u) (_ : u ≤ 1) (_ : 0 < H_Z)
    (_ : H_Z ≤ (V r).val (Set.Ioc a b))
    {M₀ : Buyer ≃ Title} (_ : M₀ ∈ G.perfectMatchings)
    (_ : ∀ i, G.rowShortfall A M₀ i ≤
      (1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b))
    {D : Finset (Buyer × Title)} (_ : D ⊆ G.edges)
    (_ : ∀ i l, (i, l) ∈ D →
      G.HasForcingLossAtLeast hM A (u * H_Z / (1000 * (k : ℝ) ^ 2)) i l)
    {ℓ : ℝ} (_ : ℓ = u * H_Z / (1000 * (k : ℝ)) ^ 4),
      ∃ M ∈ G.perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      matchingScore (raisedTable A D ((k : ℝ) * ℓ)) M =
        G.maxMatchingScore hM (raisedTable A D ((k : ℝ) * ℓ)) ∧
      (∀ M' ∈ G.perfectMatchings,
        matchingScore (raisedTable A D ((k : ℝ) * ℓ)) M' ≤ matchingScore A M' + (k : ℝ) * ℓ) ∧
      G.IsSupportingSubsidy A M (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M) ∧
      (∑ l : Title, G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M l ≤
        (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b) + ℓ)) ∧
      (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b) + ℓ) <
        (V r).val (Set.Ioc a b) ∧
      RWTree.Spec V
        (fun f => IsSlotDivision (V r)
            (slotGrant k ((V r).val (Set.Ioc a b))
              (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M)) a b
            (Finset.univ : Finset Title).toList f ∧
          (∀ i l, (i, l) ∈ G.edges →
            A i l + (V r).val (f l) ≤ A i (M i) + (V r).val (f (M i))) ∧
          (∀ i l, (i, l) ∈ D →
            A i l + (V r).val (f l) + ℓ ≤ A i (M i) + (V r).val (f (M i))))
        (k - 1)
        (cutGrants r (slotGrant k ((V r).val (Set.Ioc a b))
          (G.minSubsidy (raisedTable A D ((k : ℝ) * ℓ)) M)) b a (Finset.univ : Finset Title).toList)) ∧
    -- `plain_slot_completion`
    (∀ {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {k : ℕ} (_ : Fintype.card Buyer = k)
    (V : Fin n → CakeValuation) (r : Fin n) {a b : ℝ} (_ : 0 ≤ a) (_ : a ≤ b) (_ : b ≤ 1)
    (_ : 0 < (V r).val (Set.Ioc a b)) {T : ℕ} (_ : 3 ≤ T)
    {M₀ : Buyer ≃ Title} (_ : M₀ ∈ G.perfectMatchings)
    (_ : ∀ i, G.rowShortfall A M₀ i ≤
      (1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b)),
      ∃ M ∈ G.perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      G.IsSupportingSubsidy A M (G.minSubsidy A M) ∧
      (∑ l : Title, G.minSubsidy A M l ≤
        (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b))) ∧
      (k : ℝ) ^ 3 * ((1 / (1000 * (k : ℝ)) ^ T) * (V r).val (Set.Ioc a b)) <
        (V r).val (Set.Ioc a b) ∧
      RWTree.Spec V
        (fun f => IsSlotDivision (V r) (slotGrant k ((V r).val (Set.Ioc a b)) (G.minSubsidy A M))
            a b (Finset.univ : Finset Title).toList f ∧
          ∀ i, G.rowShortfall (fun i' l => A i' l + (V r).val (f l)) M i = 0)
        (k - 1)
        (cutGrants r (slotGrant k ((V r).val (Set.Ioc a b)) (G.minSubsidy A M)) b a
          (Finset.univ : Finset Title).toList)) ∧
    -- `empty_bank_completion`
    (∀ {Buyer Title : Type} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title] {n : ℕ}
    (V : Fin n → CakeValuation) (reader : Buyer → Fin n) {G : BipOpenGraph Buyer Title}
    {M : Buyer ≃ Title} (_ : ∀ i, (i, M i) ∈ G.edges) (Amodel Atrue : Buyer → Title → ℝ)
    (_ : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M i))
    {E C R : Set ℝ} (_ : E = ∅) (_ : C = ∅) (_ : R = ∅)
    {K P β ν : ℝ} (_ : 0 < K) (Dhat s : Buyer → ℝ) (_ : ∀ i, 0 ≤ Dhat i)
    (_ : ∀ i, K * Dhat i ≤ (V (reader i)).val R)
    (_ : ∀ i, 0 ≤ s i ∧ s i ≤ (V (reader i)).val E)
    (_ : ∀ i l, (i, l) ∈ G.edges →
      (Amodel i (M i) - Amodel i l) - (β * s i + ν * (V (reader i)).val E + P * Dhat i) ≤
        Atrue i (M i) - Atrue i l),
      (∀ i, (V (reader i)).val (E ∪ C ∪ R) = 0) ∧ (∀ i, Dhat i = 0) ∧
      (∀ i, G.rowShortfall Atrue M i = 0)) ∧
    -- `failed_rebalancing_crop_share`
    (∀ (v : CakeValuation) {E : Set ℝ} (_ : E = ∅) {s Δ Dstar U : ℝ}
    (_ : 0 ≤ s ∧ s ≤ v.val E) (_ : U = s + Δ * Dstar) (_ : 0 < U) {dstar : ℝ}
    (_ : dstar ≤ 1),
      Δ * Dstar / U = 1 ∧ dstar ≤ Δ * Dstar / U) ∧
    -- `successful_rebalancing_bank`
    (∀ (v : CakeValuation) {E C R : Set ℝ} (_ : E = ∅)
    (_ : Disjoint C R) (_ : MeasurableSet R) {estar : ℝ} (_ : 0 < estar),
      v.val (E ∪ C ∪ R) = v.val C + v.val R ∧ ¬ estar ≤ v.val E / v.val (E ∪ C ∪ R)) ∧
    -- `empty_chart_share_ranges`
    (∀ {Buyer : Type} (c R : Buyer → ℝ) {i j : Buyer} (_ : 0 < c i + R i)
    (_ : 0 < c j + R j),
      c i / (c i + R i) + R i / (c i + R i) = 1 ∧
    |c i / (c i + R i) - c j / (c j + R j)| = |R i / (c i + R i) - R j / (c j + R j)|) ∧
    -- `funded_signal_range`
    (∀ {c₀ ρ g t CK : ℝ} (_ : c₀ + ρ = 1) (_ : ρ ≤ CK * g)
    (_ : t * c₀ ≤ g) (_ : 0 < t) (_ : 0 ≤ CK),
      1 / (1 / t + CK) ≤ g) ∧
    -- `unfunded_reserve_share`
    (∀ {c₀ ρ g t CK : ℝ} (_ : c₀ + ρ = 1) (_ : ρ ≤ CK * g)
    (_ : g < t * c₀) (_ : 0 ≤ CK) (_ : 0 ≤ t),
      1 / (1 + CK * t) ≤ c₀) ∧
    -- `survivingGraph_isElementary_iff`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) (ζ : ℝ),
      (survivingGraph G hM A ζ).IsElementary ↔ (survivingGraph G hM A ζ).toSimpleGraph.Connected) ∧
    -- `pay_pruned_edges`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    [Nonempty Buyer] (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {ζ : ℝ} (_ : 0 < ζ),
      ∃ M ∈ (survivingGraph G hM A ζ).perfectMatchings,
      matchingScore A M = G.maxMatchingScore hM A ∧
      G.IsSupportingSubsidy A M
        (G.minSubsidy (raisedTable A (G.edges.filter (fun e =>
          G.HasForcingLossAtLeast hM A ζ e.1 e.2)) ζ) M) ∧
      ∀ e ∈ G.edges.filter (fun e => G.HasForcingLossAtLeast hM A ζ e.1 e.2),
        ζ / (Fintype.card Buyer : ℝ) ≤ supportSlack A M
          (G.minSubsidy (raisedTable A (G.edges.filter (fun e =>
            G.HasForcingLossAtLeast hM A ζ e.1 e.2)) ζ) M) e.1 e.2) ∧
    -- `funded_exchange_degree_halving`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {k : ℕ} (_ : Fintype.card Buyer ≤ k)
    (A : Buyer → Title → ℝ) (z : Buyer → ℝ) {g : ℝ} (_ : 0 < g)
    (_ : ∃ i₁ i₂ : Buyer, g ≤ z i₂ - z i₁)
    {ζ : ℝ} (_ : ζ = g / (100 * (k : ℝ) ^ 2)),
      (∀ e ∈ (survivingGraph G hM A ζ).edges,
      ∃ M₀ ∈ (survivingGraph G hM A ζ).perfectMatchings,
        M₀ e.1 = e.2 ∧ G.maxMatchingScore hM A - ζ < matchingScore A M₀) ∧
    (survivingGraph G hM A ζ).perfectMatchings.Nonempty ∧
    (¬ (survivingGraph G hM A ζ).toSimpleGraph.Connected →
      (survivingGraph G hM A ζ).HasDivision) ∧
    ζ < g / (10 * (k : ℝ)) ∧
    ((survivingGraph G hM A ζ).toSimpleGraph.Connected →
      ∃ (j l : Title) (y : Buyer → ℝ) (iHigh uMin : Buyer) (S : Finset Buyer)
        (M₀ : Buyer ≃ Title),
        (∃ w ∈ (survivingGraph G hM A ζ).readers j, ∃ u ∈ (survivingGraph G hM A ζ).readers j,
          g / (k : ℝ) ≤ z w - z u) ∧
        (y = z ∨ y = -z) ∧
        iHigh ∈ (survivingGraph G hM A ζ).readers j ∧
        S ⊆ G.readers j ∧ (G.titleDeg j + 1) / 2 ≤ S.card ∧
        (∀ u ∈ S, g / (2 * (k : ℝ)) ≤ y iHigh - y u) ∧
        M₀ ∈ (survivingGraph G hM A ζ).perfectMatchings ∧ M₀ iHigh = j ∧
        G.maxMatchingScore hM A - ζ < matchingScore A M₀ ∧
        (∀ i, y uMin ≤ y i) ∧ M₀ uMin = l ∧ l ≠ j ∧
        (∀ (κ ε : ℝ) (E : Buyer → Title → ℝ), 1 / 2 ≤ κ → ε ≤ g / (8 * (k : ℝ)) →
          (∀ M ∈ G.perfectMatchings, ∀ M' ∈ G.perfectMatchings,
            |matchingScore E M - matchingScore E M'| ≤ ε) →
          ∀ u ∈ S, G.HasForcingLossAtLeast hM (exchTable A y κ j l E) (g / (10 * (k : ℝ))) u j) ∧
        2 * (G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤ G.titleDeg j ∧
        ∀ sameClass : Buyer → Buyer → Prop, (∀ a b, sameClass a b → z a = z b) →
          ∃ a ∈ G.readers j, ∃ b ∈ G.readers j, ¬ sameClass a b)) ∧
    -- `comparable_stock_placement`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) (_ : G.IsElementary) {k : ℕ}
    (_ : Fintype.card Buyer = k) (_ : Fintype.card Title = k) {m : ℕ} (z : Fin m → Buyer → ℝ)
    {η q : ℝ} (_ : 0 < η) (_ : η ≤ 1) (_ : ∀ s : Fin m, ∃ i₁ i₂ : Buyer, η ≤ z s i₂ - z s i₁)
    (_ : ∀ s i, |z s i| ≤ q),
      ∃ (site₁ site₂ : Fin m → Title),
      ∀ (base : Buyer → Title → ℝ) (valP valQ : Fin m → Buyer → ℝ),
        (∀ s i, valP s i - valQ s i = z s i) →
        ∃ (e : Fin m → Bool) (hM : G.perfectMatchings.Nonempty),
          (min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (G.edges.filter (fun p : Buyer × Title =>
              G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).card ∨
            (G.filterEdges (fun p : Buyer × Title => ¬ G.HasForcingLossAtLeast hM
              (physPairTable base valP valQ site₁ site₂ e)
                (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).HasDivision) ∧
          (∀ i l, |physPairTable base valP valQ site₁ site₂ e i l -
              physPairTable base valP valQ site₁ site₂ (fun _ => false) i l| ≤ (m : ℝ) * q) ∧
          (∀ M₀ : Buyer ≃ Title,
            ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤
              ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ (fun _ => false))
                M₀ i + 2 * (k : ℝ) * ((m : ℝ) * q)) ∧
          (∀ M₀ ∈ G.perfectMatchings, ∀ S : ℝ,
            ∑ i : Buyer, G.rowShortfall (physPairTable base valP valQ site₁ site₂ e) M₀ i ≤ S →
            ∃ M ∈ G.perfectMatchings,
              G.IsSupportingSubsidy (physPairTable base valP valQ site₁ site₂ e) M
                (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                  (G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) ∧
              (∀ i l, (i, l) ∈ G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2) →
                η / (1000 * (k : ℝ) ^ 2) / (k : ℝ) ≤
                  supportSlack (physPairTable base valP valQ site₁ site₂ e) M
                    (G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                      (G.edges.filter (fun p : Buyer × Title =>
                        G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                          (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M) i l) ∧
              ∑ l : Title, G.minSubsidy (raisedTable (physPairTable base valP valQ site₁ site₂ e)
                  (G.edges.filter (fun p : Buyer × Title =>
                    G.HasForcingLossAtLeast hM (physPairTable base valP valQ site₁ site₂ e)
                      (η / (1000 * (k : ℝ) ^ 2)) p.1 p.2)) (η / (1000 * (k : ℝ) ^ 2))) M l ≤
                (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) ∧
              (S ≤ 1 / (1000 * (k : ℝ)) ^ 14 → (k : ℝ) * (S + η / (1000 * (k : ℝ) ^ 2)) < 1 / 4))) ∧
    -- `fine_stock_window_checks`
    (∀ {q N u h P K t c D Dhat : ℝ} (_ : 0 ≤ q) (_ : 1 ≤ N)
    (_ : u = q / N ^ 6) (_ : h = u / (32 * N ^ 4)) (_ : 0 < c) (_ : 0 ≤ K) (_ : 0 ≤ t)
    (_ : D ≤ Dhat) (_ : Dhat ≤ K * t * c) (_ : 1 ≤ P) (_ : K * t * P < h),
      D < q * c / 8 ∧ D < h * c / P) ∧
    -- `fine_stock_marks_payable`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {k : ℕ} (_ : Fintype.card Buyer = k)
    (Amodel Aact : Buyer → Title → ℝ) {M₀ : Buyer ≃ Title} (_ : M₀ ∈ G.perfectMatchings)
    (_ : ∀ i l, (i, l) ∈ G.edges → Amodel i l ≤ Amodel i (M₀ i))
    {D : Finset (Buyer × Title)} (_ : D ⊆ G.edges) {h ε : ℝ} (_ : 0 < h)
    (_ : ∀ i l, (i, l) ∈ D → h ≤ Amodel i (M₀ i) - Amodel i l)
    (_ : ∀ i l, |Aact i l - Amodel i l| ≤ ε) (_ : ε ≤ h / (8 * (k : ℝ))),
      (∀ i l, (i, l) ∈ D → h - 2 * ε ≤ Aact i (M₀ i) - Aact i l) ∧
    h / 2 ≤ h - 2 * ε ∧
    (∀ i, G.rowShortfall Aact M₀ i ≤ 2 * ε) ∧
    ∑ i : Buyer, G.rowShortfall Aact M₀ i ≤ h / 4 ∧
    (∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM Aact (h / 2) i l) ∧
    ∃ M ∈ G.perfectMatchings, matchingScore Aact M = G.maxMatchingScore hM Aact ∧
      G.IsSupportingSubsidy Aact M (G.minSubsidy (raisedTable Aact D (h / 2)) M) ∧
      (∀ i l, (i, l) ∈ D →
        h / (2 * (k : ℝ)) ≤ supportSlack Aact M (G.minSubsidy (raisedTable Aact D (h / 2)) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable Aact D (h / 2)) M l ≤
        (k : ℝ) ^ 2 * (2 * ε + h / (2 * (k : ℝ))) ∧
      (k : ℝ) ^ 2 * (2 * ε + h / (2 * (k : ℝ))) ≤ 3 * (k : ℝ) * h / 4) ∧
    -- `private_depot_placement`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Title] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) {m : ℕ} (base : Buyer → Title → ℝ)
    (z : Fin m → Buyer → ℝ) (y v : Fin m → ℝ) (depot : Title) {α a : ℝ}
    (_ : ∀ s i, α ≤ |z s i - y s|)
    (_ : ∀ s u, u ∈ G.readers depot → |z s u - v s| ≤ a) (_ : a < α)
    (_ : ∀ s, ∃ i₁ i₂ : Buyer, thresholdBits z y s i₁ ≠ thresholdBits z y s i₂),
      ∃ (e : Fin m → Bool) (M : Buyer ≃ Title), M ∈ G.perfectMatchings ∧
      matchingScore (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) M =
        G.maxMatchingScore hM
          (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) ∧
      (∀ x ∈ deletedFrontEdges G (thresholdBits z y) (chooseFronts G (thresholdBits z y))
          (fun s => !e s),
        G.HasForcingLossAtLeast hM
          (pairTable base z (chooseFronts G (thresholdBits z y)) (fun _ => depot) e) (α - a) x.1 x.2 ∧
        M.symm x.2 ∈ G.readers x.2 ∧
        ∀ sameClass : Buyer → Buyer → Prop, (∀ b₁ b₂, sameClass b₁ b₂ → ∀ s, z s b₁ = z s b₂) →
          ¬ sameClass x.1 (M.symm x.2)) ∧
      (m ≤ (deletedFrontEdges G (thresholdBits z y) (chooseFronts G (thresholdBits z y))
          (fun s => !e s)).card ∨
        (G.filterEdges (fun x => x ∉ deletedFrontEdges G (thresholdBits z y)
          (chooseFronts G (thresholdBits z y)) (fun s => !e s))).HasDivision)) ∧
    -- `private_price_payment`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] [Nonempty Buyer] (G : BipOpenGraph Buyer Title)
    (hM : G.perfectMatchings.Nonempty) (A : Buyer → Title → ℝ) {k : ℕ}
    (_ : Fintype.card Buyer = k) {Esel : Finset (Buyer × Title)} (_ : Esel ⊆ G.edges)
    (_ : (1 : ℝ) / 8 < ∑ e ∈ Esel, 1 / (G.titleDeg e.2 : ℝ))
    {b B : ℝ} (_ : 0 < B) (_ : ∀ e ∈ Esel, G.HasForcingLossAtLeast hM A b e.1 e.2)
    {h : ℝ} (_ : 0 < h) (_ : h ≤ b / B)
    {M₀ : Buyer ≃ Title} (_ : M₀ ∈ G.perfectMatchings) {t : ℝ} (_ : 0 ≤ t)
    (_ : ∀ i, G.rowShortfall (fun i' l' => A i' l' / B) M₀ i ≤ t),
      (∀ e ∈ Esel, G.HasForcingLossAtLeast hM (fun i' l' => A i' l' / B) (b / B) e.1 e.2) ∧
    (1 : ℝ) / 8 < ∑ e ∈ Esel, 1 / (G.titleDeg e.2 : ℝ) ∧
    ∃ M ∈ G.perfectMatchings,
      matchingScore (fun i' l' => A i' l' / B) M = G.maxMatchingScore hM (fun i' l' => A i' l' / B) ∧
      G.IsSupportingSubsidy (fun i' l' => A i' l' / B) M
        (G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M) ∧
      (∀ e ∈ Esel, h / (k : ℝ) ≤ supportSlack (fun i' l' => A i' l' / B) M
        (G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M) e.1 e.2) ∧
      ∑ l : Title, G.minSubsidy (raisedTable (fun i' l' => A i' l' / B) Esel h) M l ≤
        (k : ℝ) ^ 3 * (t + h / (k : ℝ))) ∧
    -- `minDegree_depot_mul_le`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {d : Title}
    (_ : ∀ l, G.titleDeg d ≤ G.titleDeg l),
      Fintype.card Title * G.titleDeg d ≤ G.edges.card) ∧
    -- `genuine_entrance_cost`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {k m : ℕ} (_ : Fintype.card Title = k)
    {d : Title} (_ : ∀ l, G.titleDeg d ≤ G.titleDeg l) {C : ℝ} (_ : 0 ≤ C)
    {qRead qRebal : ℝ}
    (_ : qRead ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d + (k : ℝ) * m))
    (_ : qRebal ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d)),
      qRead + qRebal ≤ 4 * C * ((G.edges.card : ℝ) + (k : ℝ) * m)) ∧
    -- `enclosed_entrance_cost`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {ι : Type*} (cls : Buyer → ι)
    {k dH : ℕ} (_ : Fintype.card Title = k) {C : ℝ} {qPriv qFit : ℝ}
    (_ : qPriv ≤
      ((Finset.univ.filter (fun l : Title => ∃ c, ∀ x ∈ G.readers l, cls x = c)).card : ℝ))
    (_ : qFit ≤ C * (((G.edges.filter
      (fun e : Buyer × Title => ¬ ∃ c, ∀ x ∈ G.readers e.2, cls x = c)).card : ℝ) +
        (k : ℝ) * (dH + 1))),
      qPriv + qFit ≤ (C + 1) * (((G.edges.filter
      (fun e : Buyer × Title => ¬ ∃ c, ∀ x ∈ G.readers e.2, cls x = c)).card : ℝ) +
        (k : ℝ) * (dH + 1))) ∧
    -- `last_scale_cost`
    (∀ {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (_ : G.perfectMatchings.Nonempty) {k m : ℕ}
    (_ : Fintype.card Buyer = k) (_ : Fintype.card Title = k) {d : Title}
    (_ : ∀ l, G.titleDeg d ≤ G.titleDeg l) {C N : ℝ} (_ : 0 ≤ C) (_ : 1 ≤ N)
    {qRead qRebal qFace qSigned : ℝ}
    (_ : qRead ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d + (k : ℝ) * m))
    (_ : qRebal ≤ C * ((G.edges.card : ℝ) + (k : ℝ) * G.titleDeg d))
    (_ : qFace ≤ C * ((k : ℝ) * m))
    (_ : qSigned ≤ C * ((k : ℝ) * (m + 1) + (k : ℝ) * Real.log N)),
      qRead + qRebal + qFace + qSigned ≤
      6 * C * ((G.edges.card : ℝ) + (k : ℝ) * m + (k : ℝ) * Real.log N))
 :=
  ⟨@boosted_slot_completion, @plain_slot_completion, @empty_bank_completion,
    @failed_rebalancing_crop_share, @successful_rebalancing_bank, @empty_chart_share_ranges,
    @funded_signal_range, @unfunded_reserve_share, @survivingGraph_isElementary_iff,
    @pay_pruned_edges, @funded_exchange_degree_halving, @comparable_stock_placement,
    @fine_stock_window_checks, @fine_stock_marks_payable, @private_depot_placement,
    @private_price_payment, @minDegree_depot_mul_le, @genuine_entrance_cost,
    @enclosed_entrance_cost, @last_scale_cost⟩

end LeanCubic.UpperBound
