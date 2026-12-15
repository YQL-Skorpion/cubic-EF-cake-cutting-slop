import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.PrivateFit
import LeanCubic.UpperBound.CyclePacking

/-!
# Appendices E.2–E.4: Dense Call Placements

This module formalizes the heavy-component bookkeeping of Section 3.3 (PDF p. 11,
lines 540–554) and Appendices E.2, E.3 and E.4 (PDF pp. 46–49, lines 2356–2377 and
2426–2562) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*.

## Main results

1. **Heavy components and nested reader classes** (Section 3.3):
   * `BipOpenGraph.retainedHeavyEdges_card_gt`: if `|G| > 500 K² / t` and `k ≤ K`, more than
     `399 K² / t` incidences lie in retained heavy components at cutoff `d = ⌊K / t⌋`.
   * `BipOpenGraph.exists_retained_reference_buyer`: hence a retained component `𝓡` and a
     reference buyer `r ∈ 𝓡` with more than `100 K / t` heavy neighbors, all inside `𝓡`.
   * `BipOpenGraph.nested_reader_classes` and `BipOpenGraph.nested_reader_classes_of_class`:
     lowering the cutoff from the parent's to the child's keeps an inherited retained class heavy,
     inside one heavy component, and retained.
2. **Pendant readers and candidate heads** (Section E.2):
   * `BipOpenGraph.heavyBuyerDeg_antitone_of_chain`, `BipOpenGraph.reaches_pendant_at_most_once`,
     `BipOpenGraph.card_protectedEdges_chain_le_K`: the phase protection bound.
   * `BipOpenGraph.card_crowdedHeads_le` and `BipOpenGraph.exists_candHeads`: at most `2 K / d`
     heads have more than `d / 2` pendant readers, and `12 d` candidate heads each have at least
     `⌈d / 2⌉` nonpendant readers, all inside `𝓡`.
3. **The private depot and the two kinds of stock** (Section E.2):
   `BipOpenGraph.depot_private_zero_difference`, `BipOpenGraph.mixed_front_not_private`,
   `BipOpenGraph.depot_isNeutralBack`, `BipOpenGraph.exists_buyerDeg_gt_of_dense`,
   `BipOpenGraph.flips_abs_rowShortfall_sub_le`, and `BipOpenGraph.neutral_back_split`.
4. **The fine nonneutral dichotomy** (Section E.3): `BipOpenGraph.fine_nonneutral_dichotomy`,
   with `BipOpenGraph.matched_angles_pack_cycles` feeding a large matching into Lemma E.1.
5. **One-piece placement** (Section E.4): `candidate_score_approx`,
   `candidate_score_approx_physical`, and `onePiece_conditions`, which verifies the score and
   incidence conditions of Proposition 3.3.5.

`LeanCubic.UpperBound.Subsidies` is not imported, since it redeclares `BipOpenGraph.rowMax`,
which `LeanCubic.UpperBound.PrivateFit` also declares.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-! ## Section 3.3: Heavy Titles, Retained Components, and Nested Reader Classes -/

section Heavy

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

/-- Titles of degree at least `d` (heavy titles at cutoff `d`). -/
def heavyTitleSet (G : BipOpenGraph Buyer Title) (d : ℕ) : Finset Title :=
  Finset.univ.filter (fun l => d ≤ G.titleDeg l)

@[simp]
lemma mem_heavyTitleSet {G : BipOpenGraph Buyer Title} {d : ℕ} {l : Title} :
    l ∈ G.heavyTitleSet d ↔ d ≤ G.titleDeg l := by
  simp [heavyTitleSet]

/-- Heavy incidences at cutoff `d`, i.e., open edges whose title is heavy. -/
def heavyEdges (G : BipOpenGraph Buyer Title) (d : ℕ) : Finset (Buyer × Title) :=
  G.edges.filter (fun e => d ≤ G.titleDeg e.2)

omit [Fintype Title] in
@[simp]
lemma mem_heavyEdges {G : BipOpenGraph Buyer Title} {d : ℕ} {e : Buyer × Title} :
    e ∈ G.heavyEdges d ↔ e ∈ G.edges ∧ d ≤ G.titleDeg e.2 := by
  simp [heavyEdges]

/-- Incidences at light titles (titles of degree below `d`). -/
def lightEdges (G : BipOpenGraph Buyer Title) (d : ℕ) : Finset (Buyer × Title) :=
  G.edges.filter (fun e => ¬ d ≤ G.titleDeg e.2)

/-- The heavy bipartite subgraph, formed by all heavy incidences. -/
def heavyGraph (G : BipOpenGraph Buyer Title) (d : ℕ) : BipOpenGraph Buyer Title :=
  ⟨G.heavyEdges d⟩

/-- Heavy neighbors of buyer `i`, i.e., the heavy titles she reads. -/
def heavyNbrs (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) : Finset Title :=
  (G.neighbors i).filter (fun l => d ≤ G.titleDeg l)

@[simp]
lemma mem_heavyNbrs {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title} :
    l ∈ G.heavyNbrs d i ↔ (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l := by
  simp [heavyNbrs]

/-- Heavy degree of buyer `i`, i.e., the number of her heavy neighbors. -/
def heavyBuyerDeg (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) : ℕ :=
  (G.heavyNbrs d i).card

/-- Connected components of the heavy subgraph (on `Buyer ⊕ Title`). -/
abbrev HeavyComponent (G : BipOpenGraph Buyer Title) (d : ℕ) : Type _ :=
  (G.heavyGraph d).toSimpleGraph.ConnectedComponent

/-- The heavy component containing the vertex `v`. -/
def heavyCompOf (G : BipOpenGraph Buyer Title) (d : ℕ) (v : Buyer ⊕ Title) :
    G.HeavyComponent d :=
  (G.heavyGraph d).toSimpleGraph.connectedComponentMk v

/-- The buyer set `𝓡` of a heavy component `C`. -/
noncomputable def compBuyers (G : BipOpenGraph Buyer Title) (d : ℕ) (C : G.HeavyComponent d) :
    Finset Buyer := by
  classical
  exact Finset.univ.filter (fun i => G.heavyCompOf d (Sum.inl i) = C)

omit [Fintype Title] in
@[simp]
lemma mem_compBuyers {G : BipOpenGraph Buyer Title} {d : ℕ} {C : G.HeavyComponent d}
    {i : Buyer} : i ∈ G.compBuyers d C ↔ G.heavyCompOf d (Sum.inl i) = C := by
  simp [compBuyers]

/-- A heavy component `C` is retained at cutoff `cut` (namely `cut = 100 K / t`) if one of its
buyers has more than `cut` heavy neighbors. -/
def IsRetainedComp (G : BipOpenGraph Buyer Title) (d : ℕ) (cut : ℝ) (C : G.HeavyComponent d) :
    Prop :=
  ∃ i : Buyer, G.heavyCompOf d (Sum.inl i) = C ∧ cut < (G.heavyBuyerDeg d i : ℝ)

/-- Buyers lying in retained heavy components. -/
noncomputable def retainedBuyers (G : BipOpenGraph Buyer Title) (d : ℕ) (cut : ℝ) :
    Finset Buyer := by
  classical
  exact Finset.univ.filter (fun i => G.IsRetainedComp d cut (G.heavyCompOf d (Sum.inl i)))

@[simp]
lemma mem_retainedBuyers {G : BipOpenGraph Buyer Title} {d : ℕ} {cut : ℝ} {i : Buyer} :
    i ∈ G.retainedBuyers d cut ↔ G.IsRetainedComp d cut (G.heavyCompOf d (Sum.inl i)) := by
  simp [retainedBuyers]

/-- Heavy incidences inside retained heavy components. -/
noncomputable def retainedHeavyEdges (G : BipOpenGraph Buyer Title) (d : ℕ) (cut : ℝ) :
    Finset (Buyer × Title) :=
  (G.heavyEdges d).filter (fun e => e.1 ∈ G.retainedBuyers d cut)

/-- Heavy incidences inside unretained heavy components. -/
noncomputable def unretainedHeavyEdges (G : BipOpenGraph Buyer Title) (d : ℕ) (cut : ℝ) :
    Finset (Buyer × Title) :=
  (G.heavyEdges d).filter (fun e => e.1 ∉ G.retainedBuyers d cut)

omit [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] in
lemma toSimpleGraph_mono {G G' : BipOpenGraph Buyer Title} (h : G.edges ⊆ G'.edges) :
    G.toSimpleGraph ≤ G'.toSimpleGraph := by
  intro u v huv
  cases u <;> cases v <;> simp_all [toSimpleGraph] <;> exact h huv

omit [Fintype Title] in
lemma heavyGraph_adj_iff {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title} :
    (G.heavyGraph d).toSimpleGraph.Adj (Sum.inl i) (Sum.inr l) ↔
      (i, l) ∈ G.edges ∧ d ≤ G.titleDeg l := by
  simp [heavyGraph, toSimpleGraph]

omit [Fintype Title] in
/-- A buyer and a heavy title she reads lie in the same heavy component. -/
lemma heavyCompOf_inl_eq_inr {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer} {l : Title}
    (hil : (i, l) ∈ G.edges) (hl : d ≤ G.titleDeg l) :
    G.heavyCompOf d (Sum.inl i) = G.heavyCompOf d (Sum.inr l) :=
  SimpleGraph.ConnectedComponent.eq.mpr (heavyGraph_adj_iff.mpr ⟨hil, hl⟩).reachable

/-- Every reader of a heavy neighbor of `r` lies in the heavy component of `r`. -/
lemma readers_subset_compBuyers {G : BipOpenGraph Buyer Title} {d : ℕ} {r : Buyer} {h : Title}
    (hh : h ∈ G.heavyNbrs d r) :
    G.readers h ⊆ G.compBuyers d (G.heavyCompOf d (Sum.inl r)) := by
  rw [mem_heavyNbrs] at hh
  intro i hi
  rw [mem_readers] at hi
  rw [mem_compBuyers, heavyCompOf_inl_eq_inr hi hh.2, heavyCompOf_inl_eq_inr hh.1 hh.2]

/-- Every heavy neighbor of `r` lies in the heavy component of `r`. -/
lemma heavyCompOf_inr_eq_of_mem_heavyNbrs {G : BipOpenGraph Buyer Title} {d : ℕ} {r : Buyer}
    {h : Title} (hh : h ∈ G.heavyNbrs d r) :
    G.heavyCompOf d (Sum.inr h) = G.heavyCompOf d (Sum.inl r) := by
  rw [mem_heavyNbrs] at hh
  exact (heavyCompOf_inl_eq_inr hh.1 hh.2).symm

/-! ### Counting incidences -/

omit [Fintype Buyer] in
lemma card_filter_fst_le_buyerDeg (G : BipOpenGraph Buyer Title) {S : Finset (Buyer × Title)}
    (hS : S ⊆ G.edges) (i : Buyer) :
    (S.filter (fun e => e.1 = i)).card ≤ G.buyerDeg i := by
  refine Finset.card_le_card_of_injOn (fun e => e.2) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    rw [Finset.mem_coe, mem_neighbors, ← he.2]
    exact hS he.1
  · intro e₁ he₁ e₂ he₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    exact Prod.ext (he₁.2.trans he₂.2.symm) h

omit [Fintype Title] in
lemma card_filter_snd_le_titleDeg (G : BipOpenGraph Buyer Title) {S : Finset (Buyer × Title)}
    (hS : S ⊆ G.edges) (l : Title) :
    (S.filter (fun e => e.2 = l)).card ≤ G.titleDeg l := by
  refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    rw [Finset.mem_coe, mem_readers, ← he.2]
    exact hS he.1
  · intro e₁ he₁ e₂ he₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    exact Prod.ext h (he₁.2.trans he₂.2.symm)

lemma filter_fst_heavyEdges (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) :
    (G.heavyEdges d).filter (fun e => e.1 = i) = (G.heavyNbrs d i).image (fun l => (i, l)) := by
  ext ⟨j, l⟩
  simp only [Finset.mem_filter, mem_heavyEdges, Finset.mem_image, mem_heavyNbrs, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hjl, hl⟩, rfl⟩
    exact ⟨l, ⟨hjl, hl⟩, rfl, rfl⟩
  · rintro ⟨l', ⟨hjl, hl⟩, rfl, rfl⟩
    exact ⟨⟨hjl, hl⟩, rfl⟩

lemma card_filter_fst_heavyEdges (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) :
    ((G.heavyEdges d).filter (fun e => e.1 = i)).card = G.heavyBuyerDeg d i := by
  rw [filter_fst_heavyEdges, Finset.card_image_of_injective]
  · rfl
  · intro l₁ l₂ h
    simpa using h

/-- The heavy degrees of the buyers sum to the number of heavy incidences. -/
lemma sum_heavyBuyerDeg (G : BipOpenGraph Buyer Title) (d : ℕ) :
    ∑ i : Buyer, G.heavyBuyerDeg d i = (G.heavyEdges d).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  exact Finset.sum_congr rfl fun i _ => (G.card_filter_fst_heavyEdges d i).symm

/-- Light titles carry at most `|Title| * d` incidences. -/
lemma card_lightEdges_le (G : BipOpenGraph Buyer Title) (d : ℕ) :
    (G.lightEdges d).card ≤ Fintype.card Title * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  calc
    ∑ l : Title, ((G.lightEdges d).filter (fun e => e.2 = l)).card ≤ ∑ _l : Title, d := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : d ≤ G.titleDeg l
      · have hempty : (G.lightEdges d).filter (fun e => e.2 = l) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he hel
          rw [lightEdges, Finset.mem_filter] at he
          exact he.2 (hel ▸ hl)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le d
      · have hsub : G.lightEdges d ⊆ G.edges := Finset.filter_subset _ _
        exact (G.card_filter_snd_le_titleDeg hsub l).trans (by omega)
    _ = Fintype.card Title * d := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [Fintype Title] in
lemma card_edges_eq_light_add_heavy (G : BipOpenGraph Buyer Title) (d : ℕ) :
    G.edges.card = (G.lightEdges d).card + (G.heavyEdges d).card := by
  rw [lightEdges, heavyEdges, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

lemma card_heavyEdges_eq_retained_add_unretained (G : BipOpenGraph Buyer Title) (d : ℕ)
    (cut : ℝ) :
    (G.heavyEdges d).card =
      (G.retainedHeavyEdges d cut).card + (G.unretainedHeavyEdges d cut).card := by
  rw [retainedHeavyEdges, unretainedHeavyEdges]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- In unretained components each buyer has at most `cut` heavy neighbors, so unretained heavy
components carry at most `|Buyer| * cut` incidences. -/
lemma card_unretainedHeavyEdges_le (G : BipOpenGraph Buyer Title) (d : ℕ) {cut : ℝ}
    (hcut : 0 ≤ cut) :
    ((G.unretainedHeavyEdges d cut).card : ℝ) ≤ (Fintype.card Buyer : ℝ) * cut := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), Nat.cast_sum]
  calc
    ∑ i : Buyer, ((((G.unretainedHeavyEdges d cut).filter (fun e => e.1 = i)).card : ℕ) : ℝ)
        ≤ ∑ _i : Buyer, cut := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ G.retainedBuyers d cut
      · have hempty : (G.unretainedHeavyEdges d cut).filter (fun e => e.1 = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he hei
          rw [unretainedHeavyEdges, Finset.mem_filter] at he
          exact he.2 (hei ▸ hi)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact hcut
      · have hdeg : (G.heavyBuyerDeg d i : ℝ) ≤ cut := by
          by_contra hlt
          exact hi (mem_retainedBuyers.mpr ⟨i, rfl, lt_of_not_ge hlt⟩)
        have hsub : (G.unretainedHeavyEdges d cut).filter (fun e => e.1 = i) ⊆
            (G.heavyEdges d).filter (fun e => e.1 = i) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hcard := Finset.card_le_card hsub
        rw [card_filter_fst_heavyEdges] at hcard
        exact le_trans (by exact_mod_cast hcard) hdeg
    _ = (Fintype.card Buyer : ℝ) * cut := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Retained components at a dense entrance** (Section 3.3, lines 540–545). With `k ≤ K` buyers
and titles and `d = ⌊K / t⌋`, light titles carry at most `K d ≤ K² / t` incidences and unretained
heavy components at most `100 K² / t`. So if `|G| > 500 K² / t`, more than `399 K² / t`
incidences lie in retained heavy components. -/
theorem retainedHeavyEdges_card_gt (G : BipOpenGraph Buyer Title) {K t : ℕ}
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K)
    (hdense : 500 * (K : ℝ) ^ 2 / t < (G.edges.card : ℝ)) :
    399 * (K : ℝ) ^ 2 / t <
      ((G.retainedHeavyEdges (K / t) (100 * (K : ℝ) / t)).card : ℝ) := by
  set d := K / t
  set cut : ℝ := 100 * (K : ℝ) / t
  have hcut : 0 ≤ cut := by positivity
  have hd : (d : ℝ) ≤ (K : ℝ) / t := Nat.cast_div_le
  have hlight : ((G.lightEdges d).card : ℝ) ≤ (K : ℝ) ^ 2 / t := by
    have h1 : ((G.lightEdges d).card : ℝ) ≤ (Fintype.card Title : ℝ) * d := by
      exact_mod_cast G.card_lightEdges_le d
    have h2 : (Fintype.card Title : ℝ) * d ≤ (K : ℝ) * ((K : ℝ) / t) :=
      mul_le_mul (by exact_mod_cast hT) hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 : (K : ℝ) * ((K : ℝ) / t) = (K : ℝ) ^ 2 / t := by ring
    linarith
  have hunret : ((G.unretainedHeavyEdges d cut).card : ℝ) ≤ 100 * (K : ℝ) ^ 2 / t := by
    have h1 := G.card_unretainedHeavyEdges_le d hcut
    have h2 : (Fintype.card Buyer : ℝ) * cut ≤ (K : ℝ) * cut :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hcut
    have h3 : (K : ℝ) * cut = 100 * (K : ℝ) ^ 2 / t := by simp only [cut]; ring
    linarith
  have htot : (G.edges.card : ℝ) = ((G.lightEdges d).card : ℝ) +
      ((G.retainedHeavyEdges d cut).card : ℝ) + ((G.unretainedHeavyEdges d cut).card : ℝ) := by
    rw [G.card_edges_eq_light_add_heavy d, G.card_heavyEdges_eq_retained_add_unretained d cut]
    push_cast
    ring
  have hsplit : 500 * (K : ℝ) ^ 2 / t =
      (K : ℝ) ^ 2 / t + 100 * (K : ℝ) ^ 2 / t + 399 * (K : ℝ) ^ 2 / t := by ring
  linarith

/-- **Choosing the reference buyer** (Section 3.3, lines 540–545, and Section E.2,
lines 2428–2431). At a genuine dense entrance there is a retained heavy component `C`, and a
buyer `r` in it with more than `100 K / t` heavy neighbors. All her heavy neighbors lie in `C`,
and so do all their readers. -/
theorem exists_retained_reference_buyer (G : BipOpenGraph Buyer Title) {K t : ℕ}
    (hB : Fintype.card Buyer ≤ K) (hT : Fintype.card Title ≤ K)
    (hdense : 500 * (K : ℝ) ^ 2 / t < (G.edges.card : ℝ)) :
    ∃ (C : G.HeavyComponent (K / t)) (r : Buyer),
      G.IsRetainedComp (K / t) (100 * (K : ℝ) / t) C ∧
      r ∈ G.compBuyers (K / t) C ∧
      100 * (K : ℝ) / t < (G.heavyBuyerDeg (K / t) r : ℝ) ∧
      (∀ h ∈ G.heavyNbrs (K / t) r, G.heavyCompOf (K / t) (Sum.inr h) = C ∧
        G.readers h ⊆ G.compBuyers (K / t) C) := by
  have hgt := G.retainedHeavyEdges_card_gt hB hT hdense
  have hpos : 0 < (G.retainedHeavyEdges (K / t) (100 * (K : ℝ) / t)).card := by
    have : (0 : ℝ) < ((G.retainedHeavyEdges (K / t) (100 * (K : ℝ) / t)).card : ℝ) :=
      lt_of_le_of_lt (by positivity) hgt
    exact_mod_cast this
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have hret : G.IsRetainedComp (K / t) (100 * (K : ℝ) / t)
      (G.heavyCompOf (K / t) (Sum.inl e.1)) := by
    simp only [retainedHeavyEdges, Finset.mem_filter, mem_retainedBuyers] at he
    exact he.2
  obtain ⟨r, hrC, hr⟩ := hret
  refine ⟨G.heavyCompOf (K / t) (Sum.inl e.1), r, ⟨r, hrC, hr⟩, mem_compBuyers.mpr hrC, hr,
    fun h hh => ⟨?_, ?_⟩⟩
  · rw [heavyCompOf_inr_eq_of_mem_heavyNbrs hh, hrC]
  · rw [← hrC]
    exact readers_subset_compBuyers hh

omit [Fintype Title] in
/-- Lowering the cutoff keeps every heavy incidence heavy. -/
lemma heavyEdges_subset_of_le (G : BipOpenGraph Buyer Title) {d' d : ℕ} (hd : d' ≤ d) :
    G.heavyEdges d ⊆ G.heavyEdges d' := by
  intro e he
  rw [mem_heavyEdges] at he ⊢
  exact ⟨he.1, hd.trans he.2⟩

lemma heavyNbrs_subset_of_le (G : BipOpenGraph Buyer Title) {d' d : ℕ} (hd : d' ≤ d)
    (i : Buyer) : G.heavyNbrs d i ⊆ G.heavyNbrs d' i := by
  intro l hl
  rw [mem_heavyNbrs] at hl ⊢
  exact ⟨hl.1, hd.trans hl.2⟩

lemma heavyBuyerDeg_le_of_le (G : BipOpenGraph Buyer Title) {d' d : ℕ} (hd : d' ≤ d)
    (i : Buyer) : G.heavyBuyerDeg d i ≤ G.heavyBuyerDeg d' i :=
  Finset.card_le_card (G.heavyNbrs_subset_of_le hd i)

omit [Fintype Title] in
/-- Two vertices in one heavy component at cutoff `d` stay in one heavy component at any lower
cutoff `d' ≤ d`. -/
lemma heavyCompOf_eq_of_le (G : BipOpenGraph Buyer Title) {d' d : ℕ} (hd : d' ≤ d)
    {u v : Buyer ⊕ Title} (huv : G.heavyCompOf d u = G.heavyCompOf d v) :
    G.heavyCompOf d' u = G.heavyCompOf d' v := by
  have hle : (G.heavyGraph d).toSimpleGraph ≤ (G.heavyGraph d').toSimpleGraph :=
    toSimpleGraph_mono (G.heavyEdges_subset_of_le hd)
  exact SimpleGraph.ConnectedComponent.eq.mpr
    ((SimpleGraph.ConnectedComponent.eq.mp huv).mono hle)

/-- **Nested reader classes across a parent and its child** (Section 3.3, lines 547–554).
Let `G` be the child's entrance graph, and let `C` be a heavy component of `G` at the parent's
cutoff `K / t_par` that is still retained at the parent's degree test `100 K / t_par`. At the
child's lower cutoff `K / t_ch` (with `t_par ≤ t_ch`), every heavy title of `C` is still heavy,
all vertices of `C` lie in a single heavy component `C'`, and `C'` is retained at the child's
weaker test `100 K / t_ch`. -/
theorem nested_reader_classes (G : BipOpenGraph Buyer Title) {K t_par t_ch : ℕ}
    (ht_par : 0 < t_par) (ht : t_par ≤ t_ch) (C : G.HeavyComponent (K / t_par))
    (hret : G.IsRetainedComp (K / t_par) (100 * (K : ℝ) / t_par) C) :
    K / t_ch ≤ K / t_par ∧
    (∀ l : Title, K / t_par ≤ G.titleDeg l → K / t_ch ≤ G.titleDeg l) ∧
    ∃ C' : G.HeavyComponent (K / t_ch),
      (∀ v : Buyer ⊕ Title, G.heavyCompOf (K / t_par) v = C → G.heavyCompOf (K / t_ch) v = C') ∧
      G.compBuyers (K / t_par) C ⊆ G.compBuyers (K / t_ch) C' ∧
      G.IsRetainedComp (K / t_ch) (100 * (K : ℝ) / t_ch) C' := by
  have hd : K / t_ch ≤ K / t_par := Nat.div_le_div_left ht ht_par
  obtain ⟨r, hrC, hr⟩ := hret
  refine ⟨hd, fun l hl => hd.trans hl, G.heavyCompOf (K / t_ch) (Sum.inl r), ?_, ?_, ?_⟩
  · intro v hv
    exact G.heavyCompOf_eq_of_le hd (hv.trans hrC.symm)
  · intro i hi
    rw [mem_compBuyers] at hi ⊢
    exact G.heavyCompOf_eq_of_le hd (hi.trans hrC.symm)
  · refine ⟨r, rfl, ?_⟩
    have hcut : 100 * (K : ℝ) / t_ch ≤ 100 * (K : ℝ) / t_par :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast ht_par)
        (by exact_mod_cast ht)
    have hdeg : (G.heavyBuyerDeg (K / t_par) r : ℝ) ≤ (G.heavyBuyerDeg (K / t_ch) r : ℝ) := by
      exact_mod_cast G.heavyBuyerDeg_le_of_le hd r
    linarith

/-- **Nested reader classes, stated for the inherited class** (Section 3.3, lines 547–554).
Let `(R_B, R_T)` be the buyers and titles of a retained component of the parent. Suppose that at
the child's entrance `G` the class is still intact at the parent's cutoff, i.e., its titles are
heavy and all of it lies in one heavy component, and that some buyer of `R_B` still has more than
`100 K / t_par` heavy neighbors. Then at the child's cutoff the titles of `R_T` are heavy, the
whole class lies in one heavy component, and that component is retained at the child's test. -/
theorem nested_reader_classes_of_class (G : BipOpenGraph Buyer Title) {K t_par t_ch : ℕ}
    (ht_par : 0 < t_par) (ht : t_par ≤ t_ch) (R_B : Finset Buyer) (R_T : Finset Title)
    (hintact : ∃ C : G.HeavyComponent (K / t_par),
      (∀ i ∈ R_B, G.heavyCompOf (K / t_par) (Sum.inl i) = C) ∧
      ∀ l ∈ R_T, K / t_par ≤ G.titleDeg l ∧ G.heavyCompOf (K / t_par) (Sum.inr l) = C)
    (hret : ∃ i ∈ R_B, 100 * (K : ℝ) / t_par < (G.heavyBuyerDeg (K / t_par) i : ℝ)) :
    ∃ C' : G.HeavyComponent (K / t_ch),
      (∀ i ∈ R_B, G.heavyCompOf (K / t_ch) (Sum.inl i) = C') ∧
      (∀ l ∈ R_T, K / t_ch ≤ G.titleDeg l ∧ G.heavyCompOf (K / t_ch) (Sum.inr l) = C') ∧
      G.IsRetainedComp (K / t_ch) (100 * (K : ℝ) / t_ch) C' := by
  obtain ⟨C, hB, hT⟩ := hintact
  obtain ⟨i₀, hi₀, hdeg⟩ := hret
  obtain ⟨hd, hheavy, C', hmap, -, hret'⟩ :=
    G.nested_reader_classes ht_par ht C ⟨i₀, hB i₀ hi₀, hdeg⟩
  exact ⟨C', fun i hi => hmap _ (hB i hi),
    fun l hl => ⟨hheavy l (hT l hl).1, hmap _ (hT l hl).2⟩, hret'⟩

end Heavy

/-! ## Section E.2: Pendant Readers, Protected Incidences, and Candidate Heads -/

section Pendant

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

/-- A buyer is pendant at cutoff `d` if she has exactly one heavy neighbor (Section E.2,
line 2432). -/
abbrev IsPendant (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) : Prop :=
  G.heavyBuyerDeg d i = 1

/-- Protected incidences at cutoff `d`, i.e., the unique heavy incidence of each pendant buyer. -/
def protectedEdges (G : BipOpenGraph Buyer Title) (d : ℕ) : Finset (Buyer × Title) :=
  (G.heavyEdges d).filter (fun e => G.heavyBuyerDeg d e.1 = 1)

lemma mem_protectedEdges {G : BipOpenGraph Buyer Title} {d : ℕ} {e : Buyer × Title} :
    e ∈ G.protectedEdges d ↔ e ∈ G.edges ∧ d ≤ G.titleDeg e.2 ∧ G.heavyBuyerDeg d e.1 = 1 := by
  simp [protectedEdges, and_assoc]

/-- A pendant buyer's heavy neighbors consist of her protected title alone. -/
lemma heavyNbrs_eq_singleton_of_pendant {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer}
    {l : Title} (hp : G.IsPendant d i) (hl : l ∈ G.heavyNbrs d i) :
    G.heavyNbrs d i = {l} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hp
  rw [ha, Finset.mem_singleton] at hl
  rw [ha, hl]

/-- A pendant buyer has a unique protected heavy incidence. -/
lemma existsUnique_protected_of_pendant {G : BipOpenGraph Buyer Title} {d : ℕ} {i : Buyer}
    (hp : G.IsPendant d i) : ∃! l : Title, l ∈ G.heavyNbrs d i := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hp
  refine ⟨a, by rw [ha]; exact Finset.mem_singleton_self a, fun l hl => ?_⟩
  rw [ha, Finset.mem_singleton] at hl
  exact hl

omit [Fintype Title] in
lemma titleDeg_le_of_subset {G G' : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (l : Title) : G'.titleDeg l ≤ G.titleDeg l := by
  refine Finset.card_le_card fun i hi => ?_
  rw [mem_readers] at hi ⊢
  exact h hi

/-- Deleting edges at a fixed cutoff can only shrink a buyer's heavy neighbors. -/
lemma heavyNbrs_subset_of_subset {G G' : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (d : ℕ) (i : Buyer) : G'.heavyNbrs d i ⊆ G.heavyNbrs d i := by
  intro l hl
  rw [mem_heavyNbrs] at hl ⊢
  exact ⟨h hl.1, hl.2.trans (titleDeg_le_of_subset h l)⟩

lemma heavyBuyerDeg_le_of_subset {G G' : BipOpenGraph Buyer Title} (h : G'.edges ⊆ G.edges)
    (d : ℕ) (i : Buyer) : G'.heavyBuyerDeg d i ≤ G.heavyBuyerDeg d i :=
  Finset.card_le_card (heavyNbrs_subset_of_subset h d i)

/-! ### The phase protection bound -/

section Chain

variable (Gs : ℕ → BipOpenGraph Buyer Title) (hchain : ∀ n, (Gs (n + 1)).edges ⊆ (Gs n).edges)
include hchain

omit [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] in
lemma edges_subset_of_chain {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : (Gs n₂).edges ⊆ (Gs n₁).edges :=
  (antitone_nat_of_succ_le (f := fun n => (Gs n).edges) hchain) hn

/-- Along a shrinking chain `G₀ ⊇ G₁ ⊇ ⋯` at a fixed cutoff, every buyer's heavy degree is
nonincreasing (Section E.2, lines 2433–2434). -/
theorem heavyBuyerDeg_antitone_of_chain (d : ℕ) (i : Buyer) :
    Antitone (fun n => (Gs n).heavyBuyerDeg d i) :=
  fun _ _ hn => heavyBuyerDeg_le_of_subset (edges_subset_of_chain Gs hchain hn) d i

/-- Along a shrinking chain, a buyer reaches heavy degree one at most once, counting a buyer of
heavy degree one when the scale is first used (Section E.2, lines 2433–2435). -/
theorem reaches_pendant_at_most_once (d : ℕ) (i : Buyer) :
    {n : ℕ | (Gs n).heavyBuyerDeg d i = 1 ∧
      (n = 0 ∨ (Gs (n - 1)).heavyBuyerDeg d i ≠ 1)}.Subsingleton := by
  have hanti := heavyBuyerDeg_antitone_of_chain Gs hchain d i
  have key : ∀ n₁ n₂ : ℕ, n₁ < n₂ → (Gs n₁).heavyBuyerDeg d i = 1 →
      (Gs n₂).heavyBuyerDeg d i = 1 → (Gs (n₂ - 1)).heavyBuyerDeg d i = 1 := by
    intro n₁ n₂ h12 h1 h2
    have ha : (Gs (n₂ - 1)).heavyBuyerDeg d i ≤ (Gs n₁).heavyBuyerDeg d i :=
      hanti (Nat.le_sub_one_of_lt h12)
    have hb : (Gs n₂).heavyBuyerDeg d i ≤ (Gs (n₂ - 1)).heavyBuyerDeg d i :=
      hanti (Nat.sub_le n₂ 1)
    omega
  intro n₁ h₁ n₂ h₂
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · rcases h₂.2 with h0 | hne
    · omega
    · exact absurd (key n₁ n₂ hlt h₁.1 h₂.1) hne
  · exact heq
  · rcases h₁.2 with h0 | hne
    · omega
    · exact absurd (key n₂ n₁ hgt h₂.1 h₁.1) hne

/-- Along a shrinking chain, a buyer is protected through one title at most. -/
theorem protected_title_unique_of_chain (d : ℕ) {i : Buyer} {n₁ n₂ : ℕ} {l₁ l₂ : Title}
    (h₁ : (i, l₁) ∈ (Gs n₁).protectedEdges d)
    (h₂ : (i, l₂) ∈ (Gs n₂).protectedEdges d) : l₁ = l₂ := by
  have key : ∀ (a b : ℕ) (la lb : Title), a ≤ b → (i, la) ∈ (Gs a).protectedEdges d →
      (i, lb) ∈ (Gs b).protectedEdges d → la = lb := by
    intro a b la lb hab ha hb
    rw [mem_protectedEdges] at ha hb
    have hla : la ∈ (Gs a).heavyNbrs d i := mem_heavyNbrs.mpr ⟨ha.1, ha.2.1⟩
    have hlb : lb ∈ (Gs a).heavyNbrs d i :=
      heavyNbrs_subset_of_subset (edges_subset_of_chain Gs hchain hab) d i
        (mem_heavyNbrs.mpr ⟨hb.1, hb.2.1⟩)
    rw [heavyNbrs_eq_singleton_of_pendant ha.2.2 hla, Finset.mem_singleton] at hlb
    exact hlb.symm
  rcases le_total n₁ n₂ with h | h
  · exact key n₁ n₂ l₁ l₂ h h₁ h₂
  · exact (key n₂ n₁ l₂ l₁ h h₂ h₁).symm

/-- **Phase protection bound** (Section E.2, lines 2433–2436). Along a shrinking chain
`G₀ ⊇ ⋯ ⊇ G_m` at a fixed cutoff, all protected incidences that ever occur are distinct for
distinct buyers, so there are at most `|Buyer|` of them. -/
theorem card_protectedEdges_chain_le (d m : ℕ) :
    ((Finset.range (m + 1)).biUnion (fun n => (Gs n).protectedEdges d)).card ≤
      Fintype.card Buyer := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr
    (Finset.mem_univ _)) ?_
  rintro ⟨i₁, l₁⟩ he₁ ⟨i₂, l₂⟩ he₂ hfst
  simp only at hfst
  subst hfst
  rw [Finset.mem_coe, Finset.mem_biUnion] at he₁ he₂
  obtain ⟨n₁, -, h₁⟩ := he₁
  obtain ⟨n₂, -, h₂⟩ := he₂
  rw [protected_title_unique_of_chain Gs hchain d h₁ h₂]

/-- With at most `K` buyers, a phase at one scale creates at most `K` protected incidences. -/
theorem card_protectedEdges_chain_le_K (d m : ℕ) {K : ℕ} (hB : Fintype.card Buyer ≤ K) :
    ((Finset.range (m + 1)).biUnion (fun n => (Gs n).protectedEdges d)).card ≤ K :=
  (card_protectedEdges_chain_le Gs hchain d m).trans hB

end Chain

/-! ### Candidate heads -/

/-- Pendant readers of title `h`. -/
def pendantReaders (G : BipOpenGraph Buyer Title) (d : ℕ) (h : Title) : Finset Buyer :=
  (G.readers h).filter (fun i => G.heavyBuyerDeg d i = 1)

/-- Nonpendant readers of title `h`. -/
def nonpendantReaders (G : BipOpenGraph Buyer Title) (d : ℕ) (h : Title) : Finset Buyer :=
  (G.readers h).filter (fun i => G.heavyBuyerDeg d i ≠ 1)

@[simp]
lemma mem_pendantReaders {G : BipOpenGraph Buyer Title} {d : ℕ} {h : Title} {i : Buyer} :
    i ∈ G.pendantReaders d h ↔ (i, h) ∈ G.edges ∧ G.heavyBuyerDeg d i = 1 := by
  simp [pendantReaders]

@[simp]
lemma mem_nonpendantReaders {G : BipOpenGraph Buyer Title} {d : ℕ} {h : Title} {i : Buyer} :
    i ∈ G.nonpendantReaders d h ↔ (i, h) ∈ G.edges ∧ G.heavyBuyerDeg d i ≠ 1 := by
  simp [nonpendantReaders]

lemma card_pendant_add_nonpendant (G : BipOpenGraph Buyer Title) (d : ℕ) (h : Title) :
    (G.pendantReaders d h).card + (G.nonpendantReaders d h).card = G.titleDeg h :=
  Finset.card_filter_add_card_filter_not _

/-- A nonpendant reader of a heavy title `h` has heavy degree at least two, hence a second
heavy incidence. -/
lemma second_heavy_of_nonpendant {G : BipOpenGraph Buyer Title} {d : ℕ} {h : Title}
    {i : Buyer} (hh : d ≤ G.titleDeg h) (hi : i ∈ G.nonpendantReaders d h) :
    2 ≤ G.heavyBuyerDeg d i ∧ ∃ l₂ ∈ G.heavyNbrs d i, l₂ ≠ h := by
  rw [mem_nonpendantReaders] at hi
  have hmem : h ∈ G.heavyNbrs d i := mem_heavyNbrs.mpr ⟨hi.1, hh⟩
  have hpos : 0 < G.heavyBuyerDeg d i := Finset.card_pos.mpr ⟨h, hmem⟩
  have h2 : 2 ≤ G.heavyBuyerDeg d i := by omega
  exact ⟨h2, Finset.exists_mem_ne (by unfold heavyBuyerDeg at h2; omega) h⟩

/-- Each pendant reader accounts for one heavy title only, so the pendant readers of any set of
heavy titles number at most `|Buyer|`. -/
lemma sum_card_pendantReaders_le (G : BipOpenGraph Buyer Title) (d : ℕ) (T : Finset Title)
    (hT : ∀ h ∈ T, d ≤ G.titleDeg h) :
    ∑ h ∈ T, (G.pendantReaders d h).card ≤ Fintype.card Buyer := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro h₁ hh₁ h₂ hh₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_pendantReaders] at hi₁ hi₂
    have hm₁ : h₁ ∈ G.heavyNbrs d i := mem_heavyNbrs.mpr ⟨hi₁.1, hT h₁ hh₁⟩
    have hm₂ : h₂ ∈ G.heavyNbrs d i := mem_heavyNbrs.mpr ⟨hi₂.1, hT h₂ hh₂⟩
    rw [heavyNbrs_eq_singleton_of_pendant hi₁.2 hm₁, Finset.mem_singleton] at hm₂
    exact hne hm₂.symm

/-- Heads of `r` with more than `d / 2` pendant readers. -/
def crowdedHeads (G : BipOpenGraph Buyer Title) (d : ℕ) (r : Buyer) : Finset Title :=
  (G.heavyNbrs d r).filter (fun h => d < 2 * (G.pendantReaders d h).card)

/-- Double counting the pendant readers: `|crowded heads| * (d + 1) ≤ 2 |Buyer|`. -/
lemma card_crowdedHeads_mul_le (G : BipOpenGraph Buyer Title) (d : ℕ) (r : Buyer) :
    (G.crowdedHeads d r).card * (d + 1) ≤ 2 * Fintype.card Buyer := by
  have hheavy : ∀ h ∈ G.crowdedHeads d r, d ≤ G.titleDeg h := fun h hh =>
    (mem_heavyNbrs.mp (Finset.mem_filter.mp hh).1).2
  calc
    (G.crowdedHeads d r).card * (d + 1) = ∑ _h ∈ G.crowdedHeads d r, (d + 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ h ∈ G.crowdedHeads d r, 2 * (G.pendantReaders d h).card :=
      Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2
    _ = 2 * ∑ h ∈ G.crowdedHeads d r, (G.pendantReaders d h).card := by
      rw [Finset.mul_sum]
    _ ≤ 2 * Fintype.card Buyer :=
      Nat.mul_le_mul_left 2 (G.sum_card_pendantReaders_le d _ hheavy)

/-- At most `2 K / d` heads have more than `d / 2` pendant readers (Section E.2,
lines 2436–2437). -/
lemma card_crowdedHeads_le (G : BipOpenGraph Buyer Title) {d K : ℕ} (hd : 0 < d)
    (hB : Fintype.card Buyer ≤ K) (r : Buyer) :
    (G.crowdedHeads d r).card ≤ 2 * K / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h := G.card_crowdedHeads_mul_le d r
  nlinarith

/-- **Choosing the `12 d` candidate heads** (Section E.2, lines 2436–2441). If `r` has at least
`12 d + 2 K / d` heavy neighbors, then she has `12 d` distinct heavy neighbors, none with more
than `d / 2` pendant readers. Every reader of such a head lies in the heavy component of `r`, and
at least `⌈d / 2⌉` of them are nonpendant, each with a second heavy incidence. -/
theorem exists_candHeads (G : BipOpenGraph Buyer Title) {d K : ℕ}
    (hB : Fintype.card Buyer ≤ K) (r : Buyer)
    (hdeg : 12 * d + 2 * K / d ≤ G.heavyBuyerDeg d r) :
    ∃ candHeads : Finset Title,
      candHeads.card = 12 * d ∧ candHeads ⊆ G.heavyNbrs d r ∧
      Disjoint candHeads (G.crowdedHeads d r) ∧
      ∀ h ∈ candHeads,
        (r, h) ∈ G.edges ∧ d ≤ G.titleDeg h ∧
        G.readers h ⊆ G.compBuyers d (G.heavyCompOf d (Sum.inl r)) ∧
        2 * (G.pendantReaders d h).card ≤ d ∧
        d ≤ 2 * (G.nonpendantReaders d h).card ∧
        ⌈(d : ℝ) / 2⌉₊ ≤ (G.nonpendantReaders d h).card ∧
        ∀ i ∈ G.nonpendantReaders d h,
          2 ≤ G.heavyBuyerDeg d i ∧ ∃ l₂ ∈ G.heavyNbrs d i, l₂ ≠ h := by
  have hgood : 12 * d ≤ (G.heavyNbrs d r \ G.crowdedHeads d r).card := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0]
      exact Nat.zero_le _
    · have h1 := Finset.card_le_card_sdiff_add_card (s := G.heavyNbrs d r)
        (t := G.crowdedHeads d r)
      have h2 := G.card_crowdedHeads_le hd hB r
      unfold heavyBuyerDeg at hdeg
      omega
  obtain ⟨cand, hsub, hcard⟩ := Finset.exists_subset_card_eq hgood
  refine ⟨cand, hcard, hsub.trans Finset.sdiff_subset,
    Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint, fun h hh => ?_⟩
  have hh' := Finset.mem_sdiff.mp (hsub hh)
  have hnbr := mem_heavyNbrs.mp hh'.1
  have hpend : 2 * (G.pendantReaders d h).card ≤ d := by
    have : ¬ d < 2 * (G.pendantReaders d h).card := fun hlt =>
      hh'.2 (Finset.mem_filter.mpr ⟨hh'.1, hlt⟩)
    omega
  have hsum := G.card_pendant_add_nonpendant d h
  have hnonp : d ≤ 2 * (G.nonpendantReaders d h).card := by omega
  refine ⟨hnbr.1, hnbr.2, readers_subset_compBuyers hh'.1, hpend, hnonp, ?_,
    fun i hi => second_heavy_of_nonpendant hnbr.2 hi⟩
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : (d : ℝ) ≤ 2 * ((G.nonpendantReaders d h).card : ℝ) := by exact_mod_cast hnonp
  linarith

/-- Above the scale cutoff the degree hypothesis of `exists_candHeads` holds (Section E.2,
lines 2440–2441): a buyer with more than `100 K / t` heavy neighbors has more than `100 d` of
them, and `2 K / d + 1 ≤ 88 d` once `K / d = o(d)`. -/
lemma candHeads_degree_of_scale {K t d deg : ℕ} (hd : d = K / t)
    (hdeg : 100 * (K : ℝ) / t < (deg : ℝ)) (hsmall : 2 * K / d + 1 ≤ 88 * d) :
    12 * d + 2 * K / d + 1 ≤ deg := by
  have hdK : (d : ℝ) ≤ (K : ℝ) / t := by rw [hd]; exact Nat.cast_div_le
  have h100 : 100 * (d : ℝ) < deg := by
    have : 100 * (d : ℝ) ≤ 100 * (K : ℝ) / t := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdK (by norm_num)
    linarith
  have h100' : 100 * d < deg := by exact_mod_cast h100
  omega

end Pendant

/-! ## Section E.2: The Enclosed Private Depot and the Two Kinds of Stock -/

section Depot

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

omit [Fintype Title] in
/-- A title private to a class stays private to it when edges are deleted. -/
lemma isPrivateTo_of_subset {G G' : BipOpenGraph Buyer Title} (hsub : G'.edges ⊆ G.edges)
    {H : Finset Buyer} {l : Title} (hpriv : G.IsPrivateTo H l) : G'.IsPrivateTo H l :=
  fun _i hi => hpriv (mem_readers.mpr (hsub (mem_readers.mp hi)))

omit [Fintype Title] in
/-- **The enclosed private depot** (Section E.2, lines 2447–2452). Let the depot `l_dep` be private
to a class `H` whose rows all read the measure of the reference buyer `r` (row `i` reads the
measure `μ (reader i)`). In every graph `G'` obtained from `G` by deleting edges, the depot is
still private to `H`, and every open reader of the depot sees zero difference between two arms
`X, Y` of equal value to `r`. -/
theorem depot_private_zero_difference {α : Type*} {G G' : BipOpenGraph Buyer Title}
    (hsub : G'.edges ⊆ G.edges) {H : Finset Buyer} {l_dep : Title}
    (hpriv : G.IsPrivateTo H l_dep) (reader : Buyer → Buyer) (r : Buyer)
    (hclass : ∀ i ∈ H, reader i = r) (μ : Buyer → α → ℝ) {X Y : α} (hXY : μ r X = μ r Y) :
    G'.IsPrivateTo H l_dep ∧ ∀ i ∈ G'.readers l_dep, μ (reader i) X - μ (reader i) Y = 0 := by
  have hpriv' := isPrivateTo_of_subset hsub hpriv
  refine ⟨hpriv', fun i hi => ?_⟩
  rw [hclass i (hpriv' hi), hXY, sub_self]

omit [Fintype Title] in
/-- **A mixed front was public at the preceding cutoff** (Section E.2, lines 2456–2458 and
2480–2481). If two surviving readers `i, j` of a title `l` read measures that tell them apart
(`f (reader i) ≠ f (reader j)`, e.g. different bits or different differences on an actual pair),
then in the preceding graph `l` was private to no class whose rows all use one reader. -/
theorem mixed_front_not_private {β : Type*} {G_prev G_cur : BipOpenGraph Buyer Title}
    (hsub : G_cur.edges ⊆ G_prev.edges) (reader : Buyer → Buyer) (f : Buyer → β) {l : Title}
    {i j : Buyer} (hi : i ∈ G_cur.readers l) (hj : j ∈ G_cur.readers l)
    (hdiff : f (reader i) ≠ f (reader j)) (H : Finset Buyer)
    (hclass : ∀ a ∈ H, ∀ b ∈ H, reader a = reader b) :
    ¬ G_prev.IsPrivateTo H l := by
  intro hpriv
  have hpriv' := isPrivateTo_of_subset hsub hpriv
  exact hdiff (by rw [hclass i (hpriv' hi) j (hpriv' hj)])

/-- Title `l` is a neutral back for pair `s` if every open reader `i` of `l` sees difference at
most `e c_i` between the two whole slots of the pair (Section E.2, lines 2472–2474). -/
def IsNeutralBack {σ : Type*} (G : BipOpenGraph Buyer Title) (Δ : σ → Buyer → ℝ)
    (c : Buyer → ℝ) (e : ℝ) (s : σ) (l : Title) : Prop :=
  ∀ i ∈ G.readers l, |Δ s i| ≤ e * c i

omit [Fintype Title] in
/-- In an enclosed call, the private depot is a neutral back for every pair of equal reference
value, in every graph obtained by deleting edges (Section E.2, lines 2459–2460 and 2481–2482). -/
theorem depot_isNeutralBack {α σ : Type*} {G G' : BipOpenGraph Buyer Title}
    (hsub : G'.edges ⊆ G.edges) {H : Finset Buyer} {l_dep : Title}
    (hpriv : G.IsPrivateTo H l_dep) (reader : Buyer → Buyer) (r : Buyer)
    (hclass : ∀ i ∈ H, reader i = r) (μ : Buyer → α → ℝ) (P Q : σ → α)
    (hPQ : ∀ s, μ r (P s) = μ r (Q s)) {c : Buyer → ℝ} (hc : ∀ i, 0 ≤ c i) {e : ℝ}
    (he : 0 ≤ e) (s : σ) :
    G'.IsNeutralBack (fun s i => μ (reader i) (P s) - μ (reader i) (Q s)) c e s l_dep := by
  intro i hi
  show |μ (reader i) (P s) - μ (reader i) (Q s)| ≤ e * c i
  rw [(depot_private_zero_difference hsub hpriv reader r hclass μ (hPQ s)).2 i hi, abs_zero]
  exact mul_nonneg he (hc i)

/-- **Comparable stock at a genuine entrance** (Section E.2, lines 2461–2463). If
`|G| > 500 K² / t` and `k ≤ K`, then some buyer has degree more than `500 d`, where
`d = ⌊K / t⌋`. -/
theorem exists_buyerDeg_gt_of_dense (G : BipOpenGraph Buyer Title) {K t : ℕ}
    (hB : Fintype.card Buyer ≤ K) (hdense : 500 * (K : ℝ) ^ 2 / t < (G.edges.card : ℝ)) :
    ∃ i : Buyer, 500 * (K / t) < G.buyerDeg i := by
  by_contra hnone
  push Not at hnone
  have hd : ((K / t : ℕ) : ℝ) ≤ (K : ℝ) / t := Nat.cast_div_le
  have hsum : (G.edges.card : ℝ) ≤ (Fintype.card Buyer : ℝ) * (500 * ((K / t : ℕ) : ℝ)) := by
    have h1 : G.edges.card ≤ Fintype.card Buyer * (500 * (K / t)) := by
      have hsum := G.sum_buyerDeg
      unfold numEdges at hsum
      rw [← hsum, ← Finset.card_univ, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hnone i
    exact_mod_cast h1
  have h2 : (Fintype.card Buyer : ℝ) * (500 * ((K / t : ℕ) : ℝ)) ≤
      (K : ℝ) * (500 * ((K : ℝ) / t)) :=
    mul_le_mul (by exact_mod_cast hB) (by linarith) (by positivity) (Nat.cast_nonneg _)
  have h3 : (K : ℝ) * (500 * ((K : ℝ) / t)) = 500 * (K : ℝ) ^ 2 / t := by ring
  linarith

omit [Fintype Buyer] in
/-- Changing every entry of row `i` by at most `ε` changes her shortfall by at most `2 ε`. -/
theorem abs_rowShortfall_sub_le (G : BipOpenGraph Buyer Title) (A A' : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (i : Buyer) {ε : ℝ} (h : ∀ l, |A' i l - A i l| ≤ ε) :
    |G.rowShortfall A' M i - G.rowShortfall A M i| ≤ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h (M i))
  by_cases hne : (G.neighbors i).Nonempty
  · have hM := abs_le.mp (h (M i))
    rw [abs_le]
    constructor
    · have hle : G.rowShortfall A M i ≤ G.rowShortfall A' M i + 2 * ε := by
        refine rowShortfall_le_of_forall hne fun l hl => ?_
        have h1 := G.sub_le_rowShortfall A' M hl
        have h2 := abs_le.mp (h l)
        linarith
      linarith
    · have hle : G.rowShortfall A' M i ≤ G.rowShortfall A M i + 2 * ε := by
        refine rowShortfall_le_of_forall hne fun l hl => ?_
        have h1 := G.sub_le_rowShortfall A M hl
        have h2 := abs_le.mp (h l)
        linarith
      linarith
  · simp only [rowShortfall, hne, ↓reduceDIte, sub_self, abs_zero]
    linarith

omit [Fintype Buyer] in
/-- **Flips perturb a shortfall only slightly** (Section E.2, lines 2467–2469). If each of `m`
flips changes a row-`i` entry by at most `2 q c_i`, all the flips together change her shortfall
by at most `4 m q c_i`. -/
theorem flips_abs_rowShortfall_sub_le (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (i : Buyer) {m : ℕ} (flip : Fin m → Buyer → Title → ℝ) {q c_i : ℝ}
    (hflip : ∀ s l, |flip s i l| ≤ 2 * q * c_i) :
    |G.rowShortfall (fun i' l => A i' l + ∑ s, flip s i' l) M i - G.rowShortfall A M i| ≤
      4 * m * q * c_i := by
  have hrow : ∀ l, |(A i l + ∑ s, flip s i l) - A i l| ≤ m * (2 * q * c_i) := by
    intro l
    rw [add_sub_cancel_left]
    calc
      |∑ s, flip s i l| ≤ ∑ s, |flip s i l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card • (2 * q * c_i) :=
        Finset.sum_le_card_nsmul _ _ _ fun s _ => hflip s l
      _ = m * (2 * q * c_i) := by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := G.abs_rowShortfall_sub_le A (fun i' l => A i' l + ∑ s, flip s i' l) M i hrow
  calc _ ≤ 2 * (m * (2 * q * c_i)) := this
    _ = 4 * m * q * c_i := by ring

/-- Pairs admitting a neutral back among the titles `backs`. -/
noncomputable def neutralBackPairs {σ : Type*} (G : BipOpenGraph Buyer Title)
    (Δ : σ → Buyer → ℝ) (c : Buyer → ℝ) (e : ℝ) (backs : Finset Title) (pairs : Finset σ) :
    Finset σ := by
  classical
  exact pairs.filter (fun s => ∃ l ∈ backs, G.IsNeutralBack Δ c e s l)

omit [Fintype Title] in
lemma mem_neutralBackPairs {σ : Type*} {G : BipOpenGraph Buyer Title} {Δ : σ → Buyer → ℝ}
    {c : Buyer → ℝ} {e : ℝ} {backs : Finset Title} {pairs : Finset σ} {s : σ} :
    s ∈ G.neutralBackPairs Δ c e backs pairs ↔
      s ∈ pairs ∧ ∃ l ∈ backs, G.IsNeutralBack Δ c e s l := by
  classical
  simp [neutralBackPairs]

omit [Fintype Title] in
/-- **Fine stock: the neutral-back split** (Section E.2, lines 2474–2476, and Section E.3,
line 2489). Either at least `m / 4` of the `m` fine pairs admit a neutral back, or more than
`3 m / 4` of them admit none. -/
theorem neutral_back_split {σ : Type*} [DecidableEq σ] (G : BipOpenGraph Buyer Title)
    (Δ : σ → Buyer → ℝ) (c : Buyer → ℝ) (e : ℝ) (backs : Finset Title) (pairs : Finset σ) :
    (G.neutralBackPairs Δ c e backs pairs).card +
        (pairs \ G.neutralBackPairs Δ c e backs pairs).card = pairs.card ∧
      (∀ s ∈ pairs \ G.neutralBackPairs Δ c e backs pairs,
        ∀ l ∈ backs, ¬ G.IsNeutralBack Δ c e s l) ∧
      (pairs.card ≤ 4 * (G.neutralBackPairs Δ c e backs pairs).card ∨
        3 * pairs.card < 4 * (pairs \ G.neutralBackPairs Δ c e backs pairs).card) := by
  have hsub : G.neutralBackPairs Δ c e backs pairs ⊆ pairs := fun s hs =>
    (mem_neutralBackPairs.mp hs).1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  refine ⟨by omega, fun s hs l hl hnb => ?_, by omega⟩
  rw [Finset.mem_sdiff] at hs
  exact hs.2 (mem_neutralBackPairs.mpr ⟨hs.1, l, hl, hnb⟩)

end Depot

end BipOpenGraph

/-! ## Section E.3: Fine Pairs Whose Two Destinations Matter -/

section BipMatching

variable {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]

/-- `Mb` is a matching of the relation `E` between the pairs in `S` and the heads in `T`. -/
structure IsBipMatching (S : Finset σ) (T : Finset τ) (E : σ → τ → Prop)
    (Mb : Finset (σ × τ)) : Prop where
  mem : ∀ p ∈ Mb, p.1 ∈ S ∧ p.2 ∈ T ∧ E p.1 p.2
  injOn_fst : Set.InjOn Prod.fst (Mb : Set (σ × τ))
  injOn_snd : Set.InjOn Prod.snd (Mb : Set (σ × τ))

/-- A maximum-cardinality matching of `E` between `S` and `T`. -/
def IsMaxBipMatching (S : Finset σ) (T : Finset τ) (E : σ → τ → Prop)
    (Mb : Finset (σ × τ)) : Prop :=
  IsBipMatching S T E Mb ∧ ∀ Mb' : Finset (σ × τ), IsBipMatching S T E Mb' → Mb'.card ≤ Mb.card

omit [DecidableEq σ] [DecidableEq τ] in
theorem exists_isMaxBipMatching (S : Finset σ) (T : Finset τ) (E : σ → τ → Prop) :
    ∃ Mb : Finset (σ × τ), IsMaxBipMatching S T E Mb := by
  classical
  have hempty : (∅ : Finset (σ × τ)) ∈ (S ×ˢ T).powerset.filter (IsBipMatching S T E) := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩
    refine ⟨fun p hp => absurd hp (Finset.notMem_empty p), ?_, ?_⟩ <;> simp
  obtain ⟨Mb, hMb, hmax⟩ :=
    Finset.exists_max_image ((S ×ˢ T).powerset.filter (IsBipMatching S T E)) Finset.card
      ⟨∅, hempty⟩
  refine ⟨Mb, (Finset.mem_filter.mp hMb).2, fun Mb' hMb' => hmax Mb' ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, hMb'⟩
  obtain ⟨h1, h2, -⟩ := hMb'.mem p hp
  exact Finset.mem_product.mpr ⟨h1, h2⟩

/-- In a maximum matching, the endpoints of the matching edges cover every edge, since an
uncovered edge could be added to the matching (Section E.3, lines 2505–2506). -/
theorem IsMaxBipMatching.cover {S : Finset σ} {T : Finset τ} {E : σ → τ → Prop}
    {Mb : Finset (σ × τ)} (hM : IsMaxBipMatching S T E Mb) {s : σ} {h : τ} (hs : s ∈ S)
    (hh : h ∈ T) (hE : E s h) :
    s ∈ Mb.image Prod.fst ∨ h ∈ Mb.image Prod.snd := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hs', hh'⟩ := hcon
  have hnot : (s, h) ∉ Mb := fun hmem => hs' (Finset.mem_image_of_mem Prod.fst hmem)
  have hnotC : (s, h) ∉ (Mb : Set (σ × τ)) := fun hmem => hnot (Finset.mem_coe.mp hmem)
  have hmatch : IsBipMatching S T E (insert (s, h) Mb) := by
    refine ⟨fun p hp => ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hs, hh, hE⟩
      · exact hM.1.mem p hp
    · rw [Finset.coe_insert, Set.injOn_insert hnotC]
      refine ⟨hM.1.injOn_fst, ?_⟩
      rw [← Finset.coe_image]
      exact hs'
    · rw [Finset.coe_insert, Set.injOn_insert hnotC]
      refine ⟨hM.1.injOn_snd, ?_⟩
      rw [← Finset.coe_image]
      exact hh'
  have hle := hM.2 _ hmatch
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

end BipMatching

namespace BipOpenGraph

variable {Buyer Title : Type*}

section FineNonneutral

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

/-- The relation of Section E.3 (lines 2493–2494): pair `s` is joined to head `h` if some
nonpendant reader `i` of `h` sees absolute difference greater than `e_in c_i`. -/
def NpRel {σ : Type*} (G : BipOpenGraph Buyer Title) (d : ℕ) (Δ : σ → Buyer → ℝ)
    (c : Buyer → ℝ) (e_in : ℝ) (s : σ) (h : Title) : Prop :=
  ∃ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 ∧ e_in * c i < |Δ s i|

/-- **The fine nonneutral dichotomy** (Section E.3, lines 2483–2515). Let `Pnon` contain at least
`3 m / 4` fine pairs (`d ≤ m`), none with a neutral back among the `12 d` candidate heads of `r`,
and let `r` see difference zero on each of them. Take a maximum matching `Mb` of the relation
`NpRel` between these pairs and the heads.

* If `8 |Mb| ≥ d`, the matching assigns distinct pairs to distinct heads of `r`, and each head
  carries a nonpendant witness `i_h ≠ r` with a second heavy incidence and
  `|Δ_s(i_h)| > e_in c_{i_h}`.
* If `8 |Mb| < d`, the matched pairs and heads cover every edge of `NpRel`, more than `5 m / 8`
  pairs remain, and we find a remaining pair `s₀ = (P, Q)` and a set `J` of `10 d` remaining heads.
  At each `h ∈ J`, every nonpendant reader sees difference at most `e_in c_i`, every reader who sees
  more is pendant with protected incidence `(i, h)`, and some reader `w_h` sees more than
  `e_out c_{w_h}` (so she is pendant when `e_in ≤ e_out`). -/
theorem fine_nonneutral_dichotomy {σ : Type*} [DecidableEq σ] (G : BipOpenGraph Buyer Title)
    {d m : ℕ} (r : Buyer) (Pnon : Finset σ) (candHeads : Finset Title)
    (Δ : σ → Buyer → ℝ) (c : Buyer → ℝ) {e_in e_out : ℝ}
    (hdm : d ≤ m) (hPnon : 3 * m ≤ 4 * Pnon.card) (hcard : candHeads.card = 12 * d)
    (hheads : candHeads ⊆ G.heavyNbrs d r)
    (hnonp : ∀ h ∈ candHeads, d ≤ 2 * (G.nonpendantReaders d h).card)
    (hc : ∀ i, 0 ≤ c i) (he_in : 0 ≤ e_in) (hr : ∀ s ∈ Pnon, Δ s r = 0)
    (hnoNeutral : ∀ s ∈ Pnon, ∀ h ∈ candHeads, ∃ i ∈ G.readers h, e_out * c i < |Δ s i|) :
    ∃ Mb : Finset (σ × Title), IsMaxBipMatching Pnon candHeads (G.NpRel d Δ c e_in) Mb ∧
      ((d ≤ 8 * Mb.card ∧ ⌈(d : ℝ) / 8⌉₊ ≤ Mb.card ∧
        ∃ (pairOf : Fin Mb.card → σ) (head : Fin Mb.card → Title) (wit : Fin Mb.card → Buyer),
          Function.Injective pairOf ∧ Function.Injective head ∧
          ∀ q, (pairOf q, head q) ∈ Mb ∧ pairOf q ∈ Pnon ∧ head q ∈ candHeads ∧
            (r, head q) ∈ G.edges ∧ (wit q, head q) ∈ G.edges ∧ wit q ≠ r ∧
            2 ≤ G.heavyBuyerDeg d (wit q) ∧ (∃ l₂ ∈ G.heavyNbrs d (wit q), l₂ ≠ head q) ∧
            e_in * c (wit q) < |Δ (pairOf q) (wit q)|) ∨
       (8 * Mb.card < d ∧
        (∀ s ∈ Pnon, ∀ h ∈ candHeads, G.NpRel d Δ c e_in s h →
          s ∈ Mb.image Prod.fst ∨ h ∈ Mb.image Prod.snd) ∧
        5 * m < 8 * (Pnon \ Mb.image Prod.fst).card ∧
        ⌈(5 * m : ℝ) / 8⌉₊ ≤ (Pnon \ Mb.image Prod.fst).card ∧
        ∃ s₀ ∈ Pnon \ Mb.image Prod.fst, ∃ J ⊆ candHeads \ Mb.image Prod.snd,
          J.card = 10 * d ∧
          ∀ h ∈ J, d ≤ 2 * (G.nonpendantReaders d h).card ∧
            (∀ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 → |Δ s₀ i| ≤ e_in * c i) ∧
            (∀ i ∈ G.readers h, e_in * c i < |Δ s₀ i| →
              (i, h) ∈ G.protectedEdges d ∧ G.heavyNbrs d i = {h}) ∧
            (∃ w ∈ G.readers h, e_out * c w < |Δ s₀ w| ∧
              (e_in ≤ e_out → (w, h) ∈ G.protectedEdges d ∧ G.heavyNbrs d w = {h})))) := by
  obtain ⟨Mb, hM⟩ := exists_isMaxBipMatching Pnon candHeads (G.NpRel d Δ c e_in)
  refine ⟨Mb, hM, ?_⟩
  rcases le_or_gt d (8 * Mb.card) with h8 | h8
  · -- Case 1: a large matching.
    left
    refine ⟨h8, ?_, ?_⟩
    · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have : (d : ℝ) ≤ 8 * (Mb.card : ℝ) := by exact_mod_cast h8
      linarith
    · let e := Mb.equivFin.symm
      let pairOf : Fin Mb.card → σ := fun q => (e q).1.1
      let head : Fin Mb.card → Title := fun q => (e q).1.2
      have hmemq : ∀ q, (pairOf q, head q) ∈ Mb := fun q => (e q).2
      have hrel : ∀ q, ∃ i, i ∈ G.readers (head q) ∧ G.heavyBuyerDeg d i ≠ 1 ∧
          e_in * c i < |Δ (pairOf q) i| := by
        intro q
        obtain ⟨-, -, i, hi, hnp, hgt⟩ := hM.1.mem _ (hmemq q)
        exact ⟨i, hi, hnp, hgt⟩
      choose wit hwit using hrel
      refine ⟨pairOf, head, wit, fun q₁ q₂ hq => ?_, fun q₁ q₂ hq => ?_, fun q => ?_⟩
      · exact e.injective (Subtype.ext (hM.1.injOn_fst (Finset.mem_coe.mpr (hmemq q₁))
          (Finset.mem_coe.mpr (hmemq q₂)) hq))
      · exact e.injective (Subtype.ext (hM.1.injOn_snd (Finset.mem_coe.mpr (hmemq q₁))
          (Finset.mem_coe.mpr (hmemq q₂)) hq))
      · obtain ⟨hs, hh, -⟩ := hM.1.mem _ (hmemq q)
        obtain ⟨hi, hnp, hgt⟩ := hwit q
        have hnbr := mem_heavyNbrs.mp (hheads hh)
        have hne : wit q ≠ r := by
          intro heq
          rw [heq, hr _ hs, abs_zero] at hgt
          linarith [mul_nonneg he_in (hc r)]
        have hsecond := second_heavy_of_nonpendant hnbr.2
          (mem_nonpendantReaders.mpr ⟨mem_readers.mp hi, hnp⟩)
        exact ⟨hmemq q, hs, hh, hnbr.1, mem_readers.mp hi, hne, hsecond.1, hsecond.2, hgt⟩
  · -- Case 2: a small matching.
    right
    have hfst : (Mb.image Prod.fst).card ≤ Mb.card := Finset.card_image_le
    have hsnd : (Mb.image Prod.snd).card ≤ Mb.card := Finset.card_image_le
    have hR := Finset.card_le_card_sdiff_add_card (s := Pnon) (t := Mb.image Prod.fst)
    have hRm : 5 * m < 8 * (Pnon \ Mb.image Prod.fst).card := by omega
    obtain ⟨s₀, hs₀⟩ : (Pnon \ Mb.image Prod.fst).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hH := Finset.card_le_card_sdiff_add_card (s := candHeads) (t := Mb.image Prod.snd)
    have hHcard : 10 * d ≤ (candHeads \ Mb.image Prod.snd).card := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hHcard
    have hceil : ⌈(5 * m : ℝ) / 8⌉₊ ≤ (Pnon \ Mb.image Prod.fst).card := by
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have : ((5 * m : ℕ) : ℝ) ≤ ((8 * (Pnon \ Mb.image Prod.fst).card : ℕ) : ℝ) := by
        exact_mod_cast hRm.le
      push_cast at this
      linarith
    refine ⟨h8, fun s hs h hh hE => hM.cover hs hh hE, hRm, hceil, s₀, hs₀, J, hJsub, hJcard,
      fun h hJ => ?_⟩
    have hs₀' := Finset.mem_sdiff.mp hs₀
    have hh' := Finset.mem_sdiff.mp (hJsub hJ)
    have hnotE : ¬ G.NpRel d Δ c e_in s₀ h := fun hE => by
      rcases hM.cover hs₀'.1 hh'.1 hE with h1 | h1
      · exact hs₀'.2 h1
      · exact hh'.2 h1
    have hheavy : d ≤ G.titleDeg h := (mem_heavyNbrs.mp (hheads hh'.1)).2
    have hsmall : ∀ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 → |Δ s₀ i| ≤ e_in * c i := by
      intro i hi hnp
      by_contra hlt
      exact hnotE ⟨i, hi, hnp, lt_of_not_ge hlt⟩
    have hprot : ∀ i ∈ G.readers h, e_in * c i < |Δ s₀ i| →
        (i, h) ∈ G.protectedEdges d ∧ G.heavyNbrs d i = {h} := by
      intro i hi hgt
      have hp : G.heavyBuyerDeg d i = 1 := by
        by_contra hnp
        exact absurd (hsmall i hi hnp) (not_le.mpr hgt)
      have hil := mem_readers.mp hi
      exact ⟨mem_protectedEdges.mpr ⟨hil, hheavy, hp⟩,
        heavyNbrs_eq_singleton_of_pendant hp (mem_heavyNbrs.mpr ⟨hil, hheavy⟩)⟩
    obtain ⟨w, hw, hwgt⟩ := hnoNeutral s₀ hs₀'.1 h hh'.1
    refine ⟨hnonp h hh'.1, hsmall, hprot, w, hw, hwgt, fun hle => hprot w hw ?_⟩
    calc e_in * c w ≤ e_out * c w := mul_le_mul_of_nonneg_right hle (hc w)
      _ < |Δ s₀ w| := hwgt

/-- The subgraph of the heavy component of `r` and its neighboring titles, i.e., all open edges
at buyers of that component. -/
noncomputable def compSubgraph (G : BipOpenGraph Buyer Title) (d : ℕ) (r : Buyer) :
    BipOpenGraph Buyer Title :=
  G.filterEdges (fun e => e.1 ∈ G.compBuyers d (G.heavyCompOf d (Sum.inl r)))

omit [Fintype Title] in
lemma mem_compSubgraph_edges {G : BipOpenGraph Buyer Title} {d : ℕ} {r : Buyer}
    {e : Buyer × Title} :
    e ∈ (G.compSubgraph d r).edges ↔
      e ∈ G.edges ∧ e.1 ∈ G.compBuyers d (G.heavyCompOf d (Sum.inl r)) := by
  simp [compSubgraph, filterEdges]

/-- **The angles of a large matching pack into cycles** (Section E.3, lines 2496–2499). Designate
angles at distinct heads `head q` of `r`, each with a reader `wit q ≠ r` of `head q` who has a
second heavy incidence, as Case 1 of `fine_nonneutral_dichotomy` supplies. Then Lemma E.1, in
the subgraph of the heavy component of `r` and its neighboring titles, gives `c` edge-disjoint
cycles through distinct designated angles with `n - K / d ≤ 8 c`, of total length at most
`|𝓡| + 2 |titles|`. -/
theorem matched_angles_pack_cycles (G : BipOpenGraph Buyer Title) {d K : ℕ} (hd : 0 < d)
    (hB : Fintype.card Buyer ≤ K) (r : Buyer) {n : ℕ} (head : Fin n → Title)
    (hHeadInj : Function.Injective head) (hHead : ∀ q, head q ∈ G.heavyNbrs d r)
    (wit : Fin n → Buyer) (hWitNe : ∀ q, wit q ≠ r) (hWitMem : ∀ q, (wit q, head q) ∈ G.edges)
    (hSecond : ∀ q, ∃ l₂ ∈ G.heavyNbrs d (wit q), l₂ ≠ head q) :
    ∃ (c : ℕ) (cycles : Fin c → AltCycle (G.compSubgraph d r)) (whichAngle : Fin c ↪ Fin n),
      n - K / d ≤ 8 * c ∧
      (∀ q : Fin c, ∃ h2 : 2 ≤ (cycles q).len,
        (cycles q).buyer ⟨0, by omega⟩ = r ∧
        (cycles q).title ⟨0, by omega⟩ = head (whichAngle q) ∧
        (cycles q).buyer ((cycles q).next ⟨0, by omega⟩) = wit (whichAngle q)) ∧
      Pairwise (fun q₁ q₂ : Fin c => Disjoint (cycles q₁).edgeSet (cycles q₂).edgeSet) ∧
      (∑ q : Fin c, 2 * (cycles q).len) ≤
        (G.compBuyers d (G.heavyCompOf d (Sum.inl r))).card +
          2 * ((G.compSubgraph d r).edges.image Prod.snd).card := by
  set R := G.compBuyers d (G.heavyCompOf d (Sum.inl r)) with hR
  have hrR : r ∈ R := mem_compBuyers.mpr rfl
  have hreadR : ∀ {i : Buyer} {l : Title}, (i, l) ∈ G.edges → d ≤ G.titleDeg l →
      G.heavyCompOf d (Sum.inl i) = G.heavyCompOf d (Sum.inl r) →
      G.readers l ⊆ R := by
    intro i l hil hl hi j hj
    rw [mem_compBuyers, heavyCompOf_inl_eq_inr (mem_readers.mp hj) hl,
      ← heavyCompOf_inl_eq_inr hil hl, hi]
  have hwitR : ∀ q, wit q ∈ R := fun q =>
    readers_subset_compBuyers (hHead q) (mem_readers.mpr (hWitMem q))
  let heavyT : Finset Title :=
    (G.heavyTitleSet d).filter (fun l => G.readers l ⊆ R)
  have hreaders_eq : ∀ l ∈ heavyT, (G.compSubgraph d r).readers l = G.readers l := by
    intro l hl
    have hsub := (Finset.mem_filter.mp hl).2
    ext j
    simp only [mem_readers, mem_compSubgraph_edges]
    exact ⟨fun h => h.1, fun h => ⟨h, hsub (mem_readers.mpr h)⟩⟩
  have hSupp : ∀ e ∈ (G.compSubgraph d r).edges,
      e.1 ∈ R ∧ e.2 ∈ (G.compSubgraph d r).edges.image Prod.snd := fun e he =>
    ⟨(mem_compSubgraph_edges.mp he).2, Finset.mem_image_of_mem Prod.snd he⟩
  have hHeavyDeg : ∀ l ∈ heavyT, d ≤ ((G.compSubgraph d r).readers l).card := by
    intro l hl
    rw [hreaders_eq l hl]
    exact mem_heavyTitleSet.mp (Finset.mem_filter.mp hl).1
  have hHeadMem : ∀ q, (r, head q) ∈ (G.compSubgraph d r).edges := fun q =>
    mem_compSubgraph_edges.mpr ⟨(mem_heavyNbrs.mp (hHead q)).1, hrR⟩
  have hWitMem' : ∀ q, (wit q, head q) ∈ (G.compSubgraph d r).edges := fun q =>
    mem_compSubgraph_edges.mpr ⟨hWitMem q, hwitR q⟩
  have hSecond' : ∀ q, ∃ l₂ ∈ heavyT, l₂ ≠ head q ∧ (wit q, l₂) ∈ (G.compSubgraph d r).edges := by
    intro q
    obtain ⟨l₂, hl₂, hne⟩ := hSecond q
    have hl₂' := mem_heavyNbrs.mp hl₂
    refine ⟨l₂, Finset.mem_filter.mpr ⟨mem_heavyTitleSet.mpr hl₂'.2,
      hreadR hl₂'.1 hl₂'.2 (mem_compBuyers.mp (hwitR q))⟩, hne,
      mem_compSubgraph_edges.mpr ⟨hl₂'.1, hwitR q⟩⟩
  exact lemma_E1_heavy (G.compSubgraph d r) r R _ hSupp ((Finset.card_le_univ R).trans hB) hd
    heavyT hHeavyDeg head hHeadInj hHeadMem wit hWitNe hWitMem' hSecond'

end FineNonneutral

end BipOpenGraph

/-! ## Section E.4: Paying for the Placement of One Piece -/

section OnePiece

variable {Buyer Title : Type*}

/-- The normalized table of a placement. Row `i`, column `l` holds buyer `i`'s value for the
fixed faces at `l` (`base i l`) plus her value for the piece placed at `l` (`place l i`), in units
of `B_i = v_i(B)`. -/
noncomputable def placementTable (base : Buyer → Title → ℝ) (B : Buyer → ℝ)
    (place : Title → Buyer → ℝ) : Buyer → Title → ℝ :=
  fun i l => (base i l + place l i) / B i

variable [DecidableEq Title]

/-- The numerical baseline: `Q` at `h₀` and the backup `D_h` at every other `h ∈ J`
(Section E.4, lines 2546–2547). -/
def baselinePlace (J : Finset Title) (h₀ : Title) (vQ : Buyer → ℝ) (vD : Title → Buyer → ℝ) :
    Title → Buyer → ℝ :=
  fun l => if l = h₀ then vQ else if l ∈ J then vD l else 0

/-- Candidate `h` exchanges the whole pieces `P` and `D_h`, i.e., it places `P` at `h` and `D_h`
at `h₀`, and leaves the other backups in place (Section E.4, lines 2544–2546). Candidate `h₀`
is the physical placement, with `P` at `h₀` (lines 2518–2519). -/
def candidatePlace (J : Finset Title) (h₀ : Title) (vP vQ : Buyer → ℝ)
    (vD : Title → Buyer → ℝ) (h : Title) : Title → Buyer → ℝ :=
  fun l => if l = h then vP else if l = h₀ then vD h else baselinePlace J h₀ vQ vD l

/-- The piece physically placed at title `l` by candidate `h`: `P` at `h`, `D_h` at `h₀`, and
`D_{l}` at every other `l ∈ J`. -/
def candidatePiece (J : Finset Title) (h₀ : Title) (P : Set ℝ) (D : Title → Set ℝ)
    (h l : Title) : Set ℝ :=
  if l = h then P else if l = h₀ then D h else if l ∈ J then D l else ∅

/-- The numerical baseline is read on whole pieces: `Q` at `h₀` and `D_l` at every other
`l ∈ J`. -/
def baselinePiece (J : Finset Title) (h₀ : Title) (Q : Set ℝ) (D : Title → Set ℝ)
    (l : Title) : Set ℝ :=
  if l = h₀ then Q else if l ∈ J then D l else ∅

/-- The values of the physical pieces give the numerical candidate placements. -/
lemma val_candidatePiece (V : Buyer → CakeValuation) (J : Finset Title) (h₀ : Title)
    (P Q : Set ℝ) (D : Title → Set ℝ) (h l : Title) (i : Buyer) :
    (V i).val (candidatePiece J h₀ P D h l) =
      candidatePlace J h₀ (fun i => (V i).val P) (fun i => (V i).val Q)
        (fun l i => (V i).val (D l)) h l i := by
  unfold candidatePiece candidatePlace baselinePlace
  split_ifs <;> simp_all

lemma val_baselinePiece (V : Buyer → CakeValuation) (J : Finset Title) (h₀ : Title)
    (Q : Set ℝ) (D : Title → Set ℝ) (l : Title) (i : Buyer) :
    (V i).val (baselinePiece J h₀ Q D l) =
      baselinePlace J h₀ (fun i => (V i).val Q) (fun l i => (V i).val (D l)) l i := by
  unfold baselinePiece baselinePlace
  split_ifs <;> simp_all

variable [Fintype Buyer] [Fintype Title]

omit [DecidableEq Title] in
/-- Two placement tables differ, on a matching `M`, by the changed pieces read by the holders
`M[l]` of the titles. -/
lemma matchingScore_placementTable_sub (base : Buyer → Title → ℝ) (B : Buyer → ℝ)
    (place place' : Title → Buyer → ℝ) (M : Buyer ≃ Title) :
    BipOpenGraph.matchingScore (placementTable base B place) M -
        BipOpenGraph.matchingScore (placementTable base B place') M =
      ∑ l, (place l (M.symm l) - place' l (M.symm l)) / B (M.symm l) := by
  unfold BipOpenGraph.matchingScore placementTable
  rw [← Finset.sum_sub_distrib,
    ← Equiv.sum_comp M (fun l => (place l (M.symm l) - place' l (M.symm l)) / B (M.symm l))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- A backup error of at most `η c_i` in value is at most `η` in units of `B_i ≥ c_i`
(Section E.4, lines 2548–2549). -/
lemma abs_div_le_of_abs_le_mul {x c B η : ℝ} (hB : 0 < B) (hcB : c ≤ B) (hη : 0 ≤ η)
    (hx : |x| ≤ η * c) : |x / B| ≤ η := by
  rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
  exact hx.trans (mul_le_mul_of_nonneg_left hcB hη)

/-- At `h₀` the candidate is the physical placement, whose weight is exactly the baseline weight
plus the gain `z` of the holder of `h₀`. -/
theorem candidate_score_h₀ (J : Finset Title) (h₀ : Title) (base : Buyer → Title → ℝ)
    (B vP vQ : Buyer → ℝ) (vD : Title → Buyer → ℝ) (M : Buyer ≃ Title) :
    BipOpenGraph.matchingScore (placementTable base B (candidatePlace J h₀ vP vQ vD h₀)) M =
      BipOpenGraph.matchingScore (placementTable base B (baselinePlace J h₀ vQ vD)) M +
        (vP (M.symm h₀) - vQ (M.symm h₀)) / B (M.symm h₀) := by
  rw [← sub_eq_iff_eq_add', matchingScore_placementTable_sub,
    Finset.sum_eq_single h₀ (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ h₀) h)]
  · simp [candidatePlace, baselinePlace]
  · simp [candidatePlace, hl]

/-- **One-piece score perturbation** (Section E.4, lines 2544–2550). For every candidate `h ∈ J`
and every perfect matching `M`, the weight of `M` on the candidate-`h` table is
`a(M) + z_{M[h]}` up to `2 η`, where `a(M)` is the weight of `M` on the baseline table and
`z_i = (v_i(P) - v_i(Q)) / B_i`. Only the two changed columns contribute backup errors. -/
theorem candidate_score_approx (G : BipOpenGraph Buyer Title) [DecidableEq Buyer]
    (J : Finset Title) {h₀ : Title} (hh₀ : h₀ ∈ J) (base : Buyer → Title → ℝ)
    (B vP vQ c : Buyer → ℝ) (vD : Title → Buyer → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hB : ∀ l ∈ J, ∀ i ∈ G.readers l, 0 < B i ∧ c i ≤ B i)
    (hD : ∀ h ∈ J, h ≠ h₀ → ∀ l ∈ J, ∀ i ∈ G.readers l, |vD h i - vQ i| ≤ η * c i)
    {h : Title} (hh : h ∈ J) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) :
    |BipOpenGraph.matchingScore (placementTable base B (candidatePlace J h₀ vP vQ vD h)) M -
      (BipOpenGraph.matchingScore (placementTable base B (baselinePlace J h₀ vQ vD)) M +
        (vP (M.symm h) - vQ (M.symm h)) / B (M.symm h))| ≤ 2 * η := by
  have hread : ∀ l, M.symm l ∈ G.readers l := fun l => by
    rw [BipOpenGraph.mem_readers]
    simpa using (BipOpenGraph.mem_perfectMatchings.mp hM) (M.symm l)
  by_cases hh0 : h = h₀
  · subst hh0
    rw [candidate_score_h₀, sub_self, abs_zero]
    linarith
  · set i₁ := M.symm h
    set i₀ := M.symm h₀
    have hsum : BipOpenGraph.matchingScore
          (placementTable base B (candidatePlace J h₀ vP vQ vD h)) M -
        BipOpenGraph.matchingScore (placementTable base B (baselinePlace J h₀ vQ vD)) M =
        (vP i₁ - vD h i₁) / B i₁ + (vD h i₀ - vQ i₀) / B i₀ := by
      rw [matchingScore_placementTable_sub, Fintype.sum_eq_add h h₀ hh0 (fun l hl => ?_)]
      · simp [candidatePlace, baselinePlace, hh0, Ne.symm hh0, hh, i₁, i₀]
      · simp [candidatePlace, hl.1, hl.2]
    have e₁ : |(vD h i₁ - vQ i₁) / B i₁| ≤ η :=
      abs_div_le_of_abs_le_mul (hB h hh i₁ (hread h)).1 (hB h hh i₁ (hread h)).2 hη
        (hD h hh hh0 h hh i₁ (hread h))
    have e₀ : |(vD h i₀ - vQ i₀) / B i₀| ≤ η :=
      abs_div_le_of_abs_le_mul (hB h₀ hh₀ i₀ (hread h₀)).1 (hB h₀ hh₀ i₀ (hread h₀)).2 hη
        (hD h hh hh0 h₀ hh₀ i₀ (hread h₀))
    have hrw : BipOpenGraph.matchingScore
          (placementTable base B (candidatePlace J h₀ vP vQ vD h)) M -
        (BipOpenGraph.matchingScore (placementTable base B (baselinePlace J h₀ vQ vD)) M +
          (vP i₁ - vQ i₁) / B i₁) =
        (vD h i₀ - vQ i₀) / B i₀ - (vD h i₁ - vQ i₁) / B i₁ := by
      rw [← sub_sub, hsum]
      ring
    rw [hrw]
    calc |(vD h i₀ - vQ i₀) / B i₀ - (vD h i₁ - vQ i₁) / B i₁|
        ≤ |(vD h i₀ - vQ i₀) / B i₀| + |(vD h i₁ - vQ i₁) / B i₁| := abs_sub _ _
      _ ≤ 2 * η := by linarith

/-- **One-piece score perturbation on physical pieces** (Section E.4, lines 2516–2550). The
bound of `candidate_score_approx`, stated for the actual pieces `P`, `Q` and backups `D_h` read in
the incoming measures `V i`, with `|v_i(D_h) - v_i(Q)| ≤ η c_i` and `c_i ≤ B_i`. -/
theorem candidate_score_approx_physical (G : BipOpenGraph Buyer Title) [DecidableEq Buyer]
    (V : Buyer → CakeValuation) (J : Finset Title) {h₀ : Title} (hh₀ : h₀ ∈ J)
    (base : Buyer → Title → ℝ) (B c : Buyer → ℝ) (P Q : Set ℝ) (D : Title → Set ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hB : ∀ l ∈ J, ∀ i ∈ G.readers l, 0 < B i ∧ c i ≤ B i)
    (hD : ∀ h ∈ J, h ≠ h₀ → ∀ l ∈ J, ∀ i ∈ G.readers l,
      |(V i).val (D h) - (V i).val Q| ≤ η * c i)
    {h : Title} (hh : h ∈ J) {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings) :
    |BipOpenGraph.matchingScore
        (fun i l => (base i l + (V i).val (candidatePiece J h₀ P D h l)) / B i) M -
      (BipOpenGraph.matchingScore
          (fun i l => (base i l + (V i).val (baselinePiece J h₀ Q D l)) / B i) M +
        ((V (M.symm h)).val P - (V (M.symm h)).val Q) / B (M.symm h))| ≤ 2 * η := by
  have e₁ : (fun i l => (base i l + (V i).val (candidatePiece J h₀ P D h l)) / B i) =
      placementTable base B (candidatePlace J h₀ (fun i => (V i).val P) (fun i => (V i).val Q)
        (fun l i => (V i).val (D l)) h) := by
    funext i l
    simp only [placementTable]
    rw [val_candidatePiece]
  have e₂ : (fun i l => (base i l + (V i).val (baselinePiece J h₀ Q D l)) / B i) =
      placementTable base B (baselinePlace J h₀ (fun i => (V i).val Q)
        (fun l i => (V i).val (D l))) := by
    funext i l
    simp only [placementTable]
    rw [val_baselinePiece]
  rw [e₁, e₂]
  exact candidate_score_approx G J hh₀ base B _ _ c _ hη hB hD hh hM

/-- The score and incidence conditions under which Proposition 3.3.5 selects the destination of
a single piece (Section 3.3, lines 783–789). There are `10 d` candidate titles adjacent to `r`.
On every perfect matching, candidate `h` has weight `a(M) + z_{M[h]}` up to `ρ ≤ λ / 100`, where
`λ = g₀ / (10⁴ k)`. Some reader has `|z_i| ≥ g₀ > 0`, and all have `|z_i| ≤ 2 g₀`. Each candidate
has at least `d / 2` neutral readers (`|z_i| ≤ e`, with `e ≤ g₀ / 1000`), and each other reader of
a candidate has that title as her only heavy neighbor (a protected incidence). -/
structure OnePieceConditions [DecidableEq Buyer] (G : BipOpenGraph Buyer Title) (d : ℕ)
    (r : Buyer) (J : Finset Title) (score : Title → (Buyer ≃ Title) → ℝ)
    (a : (Buyer ≃ Title) → ℝ) (z : Buyer → ℝ) (ρ g₀ e : ℝ) : Prop where
  card_eq : J.card = 10 * d
  adjacent : ∀ h ∈ J, (r, h) ∈ G.edges
  score_approx : ∀ h ∈ J, ∀ M ∈ G.perfectMatchings, |score h M - (a M + z (M.symm h))| ≤ ρ
  g₀_pos : 0 < g₀
  rho_le : ρ ≤ g₀ / (10 ^ 4 * Fintype.card Buyer) / 100
  e_le : e ≤ g₀ / 1000
  exists_large : ∃ h ∈ J, ∃ i ∈ G.readers h, g₀ ≤ |z i|
  bounded : ∀ h ∈ J, ∀ i ∈ G.readers h, |z i| ≤ 2 * g₀
  neutral : ∀ h ∈ J, d ≤ 2 * ((G.readers h).filter (fun i => |z i| ≤ e)).card
  protected_of_large : ∀ h ∈ J, ∀ i ∈ G.readers h, e < |z i| →
    (i, h) ∈ G.protectedEdges d ∧ G.heavyNbrs d i = {h}

/-- The bound of Section E.3 gives the second guarantee of Section E.4: a nonpendant reader who
sees difference at most `e_in c_i` has `|z_i| ≤ g₀ / 1000` once `e_in ≤ g₀ / 1000` and
`c_i ≤ B_i`. -/
lemma abs_gain_le_of_abs_le {x c B e_in g₀ : ℝ} (hB : 0 < B) (hcB : c ≤ B) (he_in : 0 ≤ e_in)
    (hx : |x| ≤ e_in * c) (hle : e_in ≤ g₀ / 1000) : |x / B| ≤ g₀ / 1000 :=
  (abs_div_le_of_abs_le_mul hB hcB he_in hx).trans hle

/-- **Reduction to Proposition 3.3.5** (Section E.4, lines 2526–2554). Place `P` at `h₀ ∈ J`, the
backups `D_h` at the other heads of `J`, and compare all candidates with the baseline table that
replaces `P` by `Q` at `h₀`. Assume the three guarantees that Section F.5 supplies for this
outcome, with `g₀ = 1 / (2 K_tax)`: some candidate reader has `|z_i| ≥ g₀` and all have
`|z_i| ≤ K_tax⁻¹`, every nonpendant reader at a candidate head has `|z_i| ≤ g₀ / 1000`, and
`2 η ≤ λ / 100`. Then all score and incidence conditions of Proposition 3.3.5 hold. -/
theorem onePiece_conditions [DecidableEq Buyer] (G : BipOpenGraph Buyer Title) {d : ℕ}
    (r : Buyer) (J : Finset Title) {h₀ : Title} (hh₀ : h₀ ∈ J)
    (hJcard : J.card = 10 * d) (hJ : J ⊆ G.heavyNbrs d r)
    (hnonp : ∀ h ∈ J, d ≤ 2 * (G.nonpendantReaders d h).card)
    (base : Buyer → Title → ℝ) (B vP vQ c : Buyer → ℝ) (vD : Title → Buyer → ℝ)
    {η K_tax : ℝ} (hη : 0 ≤ η) (hK : 0 < K_tax)
    (hB : ∀ l ∈ J, ∀ i ∈ G.readers l, 0 < B i ∧ c i ≤ B i)
    (hD : ∀ h ∈ J, h ≠ h₀ → ∀ l ∈ J, ∀ i ∈ G.readers l, |vD h i - vQ i| ≤ η * c i)
    (hlarge : ∃ h ∈ J, ∃ i ∈ G.readers h, 1 / (2 * K_tax) ≤ |(vP i - vQ i) / B i|)
    (hbounded : ∀ h ∈ J, ∀ i ∈ G.readers h, |(vP i - vQ i) / B i| ≤ K_tax⁻¹)
    (hnonpendant : ∀ h ∈ J, ∀ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 →
      |(vP i - vQ i) / B i| ≤ 1 / (2 * K_tax) / 1000)
    (hpay : 2 * η ≤ 1 / (2 * K_tax) / (10 ^ 4 * Fintype.card Buyer) / 100) :
    OnePieceConditions G d r J
      (fun h M =>
        BipOpenGraph.matchingScore (placementTable base B (candidatePlace J h₀ vP vQ vD h)) M)
      (fun M => BipOpenGraph.matchingScore (placementTable base B (baselinePlace J h₀ vQ vD)) M)
      (fun i => (vP i - vQ i) / B i) (2 * η) (1 / (2 * K_tax)) (1 / (2 * K_tax) / 1000) := by
  have hheavy : ∀ h ∈ J, (r, h) ∈ G.edges ∧ d ≤ G.titleDeg h := fun h hh =>
    BipOpenGraph.mem_heavyNbrs.mp (hJ hh)
  refine ⟨hJcard, fun h hh => (hheavy h hh).1, fun h hh M hM => ?_, by positivity, hpay,
    le_refl _, hlarge, fun h hh i hi => ?_, fun h hh => ?_, fun h hh i hi hgt => ?_⟩
  · exact candidate_score_approx G J hh₀ base B vP vQ c vD hη hB hD hh hM
  · have h2 : K_tax⁻¹ = 2 * (1 / (2 * K_tax)) := by field_simp
    rw [← h2]
    exact hbounded h hh i hi
  · refine (hnonp h hh).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_))
    rw [BipOpenGraph.mem_nonpendantReaders] at hi
    exact Finset.mem_filter.mpr ⟨BipOpenGraph.mem_readers.mpr hi.1,
      hnonpendant h hh i (BipOpenGraph.mem_readers.mpr hi.1) hi.2⟩
  · have hp : G.heavyBuyerDeg d i = 1 := by
      by_contra hnp
      exact absurd (hnonpendant h hh i hi hnp) (not_le.mpr hgt)
    have hil := BipOpenGraph.mem_readers.mp hi
    exact ⟨BipOpenGraph.mem_protectedEdges.mpr ⟨hil, (hheavy h hh).2, hp⟩,
      BipOpenGraph.heavyNbrs_eq_singleton_of_pendant hp
        (BipOpenGraph.mem_heavyNbrs.mpr ⟨hil, (hheavy h hh).2⟩)⟩

end OnePiece

end LeanCubic.UpperBound
