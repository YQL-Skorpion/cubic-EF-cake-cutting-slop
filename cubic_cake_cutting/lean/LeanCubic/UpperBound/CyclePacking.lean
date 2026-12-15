import LeanCubic.UpperBound.GraphDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendices C.1 and E.1: Threshold Destinations, Cycle Orientation, and Cycle Packing

This module formalizes:
* Single-vertex deletion connectivity in elementary bipartite open graphs (Lemma 3.3.2, first
  paragraph, p. 13, lines 597–600).
* Supporting-subsidy existence for maximum-score perfect matchings via Bellman–Ford potentials
  and cycle augmentation, together with balanced graph divisions.
* Appendix C.1 ("Selecting destinations before the background grants are known", pp. 36–37,
  lines 1883–1966): Lemma C.1 (`chooseFronts`), losing-bit forcing loss, alternating cycle
  orientation averaging, forcing-loss and pre-subsidy nomination bounds, and Lemma C.2.
* Appendix E.1 ("Packing cycles through designated titles", pp. 45–46, lines 2378–2425):
  Lemma E.1 (full elementary graph and heavy-component subgraph cases) and packed-cycle
  certification.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators

/-! ## Elementary Graph Connectivity, Graph Divisions, and Supporting Subsidies -/

namespace BipOpenGraph

variable {Buyer Title : Type*}

/-- If `G` is elementary and both `Buyer` and `Title` are nonempty, `G` has at least one edge. -/
lemma IsElementary.edges_nonempty [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer] [Nonempty Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary) :
    G.edges.Nonempty := by
  inhabit Buyer
  inhabit Title
  obtain ⟨w⟩ := hElem.1.preconnected (Sum.inl default) (Sum.inr default)
  cases w with
  | @cons _ b _ hadj _ =>
      cases b with
      | inl _ => simp [toSimpleGraph] at hadj
      | inr l => exact ⟨(default, l), hadj⟩

/-- If `G` is elementary and both `Buyer` and `Title` are nonempty, `G.perfectMatchings` is
nonempty. -/
lemma IsElementary.perfectMatchings_nonempty [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer] [Nonempty Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary) :
    G.perfectMatchings.Nonempty := by
  obtain ⟨e, he⟩ := hElem.edges_nonempty
  obtain ⟨M, hM, _⟩ := hElem.2 e he
  exact ⟨M, hM⟩

/-- If `G` is elementary and `Fintype.card Buyer = Fintype.card Title`, then both `Buyer` and
`Title` are nonempty and `G.perfectMatchings` is nonempty. -/
lemma IsElementary.nonempty_of_card_eq [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary)
    (hcard : Fintype.card Buyer = Fintype.card Title) :
    Nonempty Buyer ∧ Nonempty Title ∧ G.perfectMatchings.Nonempty := by
  have hsum : 0 < Fintype.card (Buyer ⊕ Title) :=
    @Fintype.card_pos _ _ hElem.1.nonempty
  rw [Fintype.card_sum, hcard] at hsum
  have hT : 0 < Fintype.card Title := by omega
  have hB : 0 < Fintype.card Buyer := by omega
  have : Nonempty Buyer := Fintype.card_pos_iff.mp hB
  have : Nonempty Title := Fintype.card_pos_iff.mp hT
  exact ⟨inferInstance, inferInstance, hElem.perfectMatchings_nonempty⟩

/-- Helper: walking in `G.toSimpleGraph` from `x ≠ Sum.inr l₀` to `Sum.inr l₀` hits a buyer
`i` with `(i, l₀) ∈ G.edges` before reaching `Sum.inr l₀`. -/
private lemma walk_to_title_hits_reader
    {G : BipOpenGraph Buyer Title} {l₀ : Title}
    {x y : Buyer ⊕ Title} (w : G.toSimpleGraph.Walk x y)
    (hy : y = Sum.inr l₀) (hx : x ≠ Sum.inr l₀) :
    ∃ i : Buyer, (i, l₀) ∈ G.edges ∧
      (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }).Reachable
        ⟨x, hx⟩ ⟨Sum.inl i, by simp⟩ := by
  induction w with
  | nil => exact False.elim (hx hy)
  | @cons a b c hadj w' ih =>
      subst hy
      by_cases hb : b = Sum.inr l₀
      · subst hb
        cases a with
        | inl i =>
            exact ⟨i, hadj, SimpleGraph.Reachable.refl _⟩
        | inr l =>
            simp [toSimpleGraph] at hadj
      · obtain ⟨i, hi, hreach⟩ := ih rfl hb
        have hadj' :
            (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }).Adj
              ⟨a, hx⟩ ⟨b, hb⟩ := hadj
        exact ⟨i, hi, hadj'.reachable.trans hreach⟩

/-- Deleting a single title `l₀` from an elementary graph leaves the remaining vertices
preconnected (and connected whenever at least one remaining vertex exists; Lemma 3.3.2, first
paragraph, p. 13, lines 597–600). -/
lemma IsElementary.preconnected_delete_title [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary) (l₀ : Title) :
    (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }).Preconnected := by
  let H := G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }
  intro u v
  by_contra hnot
  obtain ⟨w_u⟩ := hElem.1.preconnected u.1 (Sum.inr l₀)
  obtain ⟨i₁, hi₁_edge, hi₁_reach⟩ := walk_to_title_hits_reader w_u rfl u.2
  obtain ⟨M₁, hM₁_mem, hM₁_eq⟩ := hElem.2 (i₁, l₀) hi₁_edge
  have hM₁ : G.IsPerfectMatching M₁ := G.mem_perfectMatchings.mp hM₁_mem
  obtain ⟨w_v⟩ := hElem.1.preconnected v.1 (Sum.inr l₀)
  obtain ⟨i₂, hi₂_edge, hi₂_reach⟩ := walk_to_title_hits_reader w_v rfl v.2
  obtain ⟨M₂, hM₂_mem, hM₂_eq⟩ := hElem.2 (i₂, l₀) hi₂_edge
  have hM₂ : G.IsPerfectMatching M₂ := G.mem_perfectMatchings.mp hM₂_mem
  classical
  let Bv : Finset Buyer :=
    Finset.univ.filter (fun i : Buyer => H.Reachable v ⟨Sum.inl i, by simp⟩)
  let Tv : Finset Title :=
    Finset.univ.filter (fun l : Title =>
      ∃ h : l ≠ l₀, H.Reachable v ⟨Sum.inr l, fun heq => h (Sum.inr.inj heq)⟩)
  have hi₁_not_Bv : i₁ ∉ Bv := by
    intro hmem
    simp only [Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hnot (hi₁_reach.trans hmem.symm)
  have hi₂_mem_Bv : i₂ ∈ Bv := by
    simp only [Bv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi₂_reach
  -- Under M₁ (with M₁ i₁ = l₀ and i₁ ∉ Bv), M₁ maps Bv bijectively onto Tv.
  have himg₁ : Bv.image M₁ = Tv := by
    ext l
    simp only [Finset.mem_image, Bv, Tv, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi_reach, rfl⟩
      have hi_ne : i ≠ i₁ := fun h => hi₁_not_Bv (by simp [Bv, h ▸ hi_reach])
      have hl_ne : M₁ i ≠ l₀ := fun h => hi_ne (M₁.injective (h.trans hM₁_eq.symm))
      refine ⟨hl_ne, ?_⟩
      have hadj : H.Adj ⟨Sum.inl i, by simp⟩
          ⟨Sum.inr (M₁ i), fun heq => hl_ne (Sum.inr.inj heq)⟩ := hM₁ i
      exact hi_reach.trans hadj.reachable
    · rintro ⟨hl_ne, hreach⟩
      refine ⟨M₁.symm l, ?_, M₁.apply_symm_apply l⟩
      have hedge : (M₁.symm l, l) ∈ G.edges := by
        simpa [M₁.apply_symm_apply] using hM₁ (M₁.symm l)
      have hadj : H.Adj ⟨Sum.inr l, fun heq => hl_ne (Sum.inr.inj heq)⟩
          ⟨Sum.inl (M₁.symm l), by simp⟩ := hedge
      exact hreach.trans hadj.reachable
  -- Under M₂ (with M₂ i₂ = l₀ and i₂ ∈ Bv), M₂ maps Bv.erase i₂ bijectively onto Tv.
  have himg₂ : (Bv.erase i₂).image M₂ = Tv := by
    ext l
    simp only [Finset.mem_image, Bv, Tv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨i, ⟨hi_ne, hi_reach⟩, rfl⟩
      have hl_ne : M₂ i ≠ l₀ := fun h => hi_ne (M₂.injective (h.trans hM₂_eq.symm))
      refine ⟨hl_ne, ?_⟩
      have hadj : H.Adj ⟨Sum.inl i, by simp⟩
          ⟨Sum.inr (M₂ i), fun heq => hl_ne (Sum.inr.inj heq)⟩ := hM₂ i
      exact hi_reach.trans hadj.reachable
    · rintro ⟨hl_ne, hreach⟩
      refine ⟨M₂.symm l, ⟨?_, ?_⟩, M₂.apply_symm_apply l⟩
      · intro h
        apply hl_ne
        calc l = M₂ (M₂.symm l) := (M₂.apply_symm_apply l).symm
          _ = M₂ i₂ := by rw [h]
          _ = l₀ := hM₂_eq
      · have hedge : (M₂.symm l, l) ∈ G.edges := by
          simpa [M₂.apply_symm_apply] using hM₂ (M₂.symm l)
        have hadj : H.Adj ⟨Sum.inr l, fun heq => hl_ne (Sum.inr.inj heq)⟩
            ⟨Sum.inl (M₂.symm l), by simp⟩ := hedge
        exact hreach.trans hadj.reachable
  have hcard₁ : Bv.card = Tv.card := by
    rw [← himg₁, Finset.card_image_of_injective _ M₁.injective]
  have hcard₂ : (Bv.erase i₂).card = Tv.card := by
    rw [← himg₂, Finset.card_image_of_injective _ M₂.injective]
  have hcard_erase : (Bv.erase i₂).card + 1 = Bv.card :=
    Finset.card_erase_add_one hi₂_mem_Bv
  omega

/-- Deleting a single title `l₀` from an elementary graph with `[Nonempty Buyer]` leaves a
connected graph. -/
lemma IsElementary.connected_delete_title [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary) (l₀ : Title) :
    (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }).Connected := by
  inhabit Buyer
  exact
    { preconnected := hElem.preconnected_delete_title l₀
      nonempty := ⟨⟨Sum.inl default, by simp⟩⟩ }

/-- Transpose of a bipartite open graph (exchanging buyers and titles). -/
def swap (G : BipOpenGraph Buyer Title) : BipOpenGraph Title Buyer :=
  ⟨G.edges.map ⟨Prod.swap, Prod.swap_injective⟩⟩

/-- Deleting a single buyer `i₀` from an elementary graph leaves the remaining vertices
preconnected (lines 599–600: "The same proof works with the sides exchanged"). -/
lemma IsElementary.preconnected_delete_buyer [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary) (i₀ : Buyer) :
    (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inl i₀ }).Preconnected := by
  have hSwapElem : G.swap.IsElementary := by
    constructor
    · obtain ⟨x₀⟩ := hElem.1.nonempty
      refine { preconnected := ?_, nonempty := ⟨Sum.swap x₀⟩ }
      intro u v
      have hreach := hElem.1.preconnected (Sum.swap u) (Sum.swap v)
      obtain ⟨w⟩ := hreach
      have hw : ∀ {a b : Buyer ⊕ Title}, G.toSimpleGraph.Walk a b →
          G.swap.toSimpleGraph.Reachable (Sum.swap a) (Sum.swap b) := by
        intro a b wk
        induction wk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj _ ih =>
            have hadj' : G.swap.toSimpleGraph.Adj (Sum.swap x) (Sum.swap y) := by
              cases x <;> cases y <;> simp [toSimpleGraph, swap] at hadj ⊢ <;> exact hadj
            exact hadj'.reachable.trans ih
      simpa using hw w
    · intro e he
      simp only [swap, Finset.mem_map, Function.Embedding.coeFn_mk] at he
      rcases he with ⟨⟨i, l⟩, hil, rfl⟩
      obtain ⟨M, hM, hMi⟩ := hElem.2 (i, l) hil
      refine ⟨M.symm, ?_, ?_⟩
      · rw [mem_perfectMatchings] at hM ⊢
        intro l'
        simp only [swap, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨(M.symm l', l'), by simpa using hM (M.symm l'), rfl⟩
      · exact M.symm_apply_apply i ▸ congrArg M.symm hMi.symm
  have hswap_inr : ∀ {z : Buyer ⊕ Title}, z ≠ Sum.inl i₀ → Sum.swap z ≠ Sum.inr i₀ := by
    intro z hz
    cases z with
    | inl i => exact fun h => hz (congrArg Sum.inl (Sum.inr.inj h))
    | inr l => exact fun h => by cases h
  have hswap_inl : ∀ {z : Title ⊕ Buyer}, z ≠ Sum.inr i₀ → Sum.swap z ≠ Sum.inl i₀ := by
    intro z hz
    cases z with
    | inl l => exact fun h => by cases h
    | inr i => exact fun h => hz (congrArg Sum.inr (Sum.inl.inj h))
  have hpre := hSwapElem.preconnected_delete_title i₀
  intro u v
  let u' : { z : Title ⊕ Buyer | z ≠ Sum.inr i₀ } := ⟨Sum.swap u.1, hswap_inr u.2⟩
  let v' : { z : Title ⊕ Buyer | z ≠ Sum.inr i₀ } := ⟨Sum.swap v.1, hswap_inr v.2⟩
  obtain ⟨w⟩ := hpre u' v'
  have hw : ∀ {a b : { z : Title ⊕ Buyer | z ≠ Sum.inr i₀ }},
      (G.swap.toSimpleGraph.induce { z : Title ⊕ Buyer | z ≠ Sum.inr i₀ }).Walk a b →
      (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inl i₀ }).Reachable
        ⟨Sum.swap a.1, hswap_inl a.2⟩ ⟨Sum.swap b.1, hswap_inl b.2⟩ := by
    intro a b wk
    induction wk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
        have hadj' :
            (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inl i₀ }).Adj
              ⟨Sum.swap x.1, hswap_inl x.2⟩ ⟨Sum.swap y.1, hswap_inl y.2⟩ := by
          rcases x with ⟨xval, hx⟩
          rcases y with ⟨yval, hy⟩
          cases xval <;> cases yval <;>
            simp [SimpleGraph.induce, toSimpleGraph, swap] at hadj ⊢ <;> exact hadj
        exact hadj'.reachable.trans ih
  have hres := hw w
  have hu_eq : (⟨Sum.swap u'.1, hswap_inl u'.2⟩ : { z : Buyer ⊕ Title | z ≠ Sum.inl i₀ }) = u := by
    ext; simp [u']
  have hv_eq : (⟨Sum.swap v'.1, hswap_inl v'.2⟩ : { z : Buyer ⊕ Title | z ≠ Sum.inl i₀ }) = v := by
    ext; simp [v']
  rwa [hu_eq, hv_eq] at hres

/-! ### Balanced Graph Divisions and Surviving Maximum Matchings -/

/-- `G` admits a balanced division into two nonempty buyer/title parts `(B₀, T₀)` and `(B₁, T₁)`
with `|B₀| = |T₀| > 0`, `|B₁| = |T₁| > 0`, partitioning `Buyer` and `Title` with no crossing
open edges in `G`. -/
def HasDivision [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) : Prop :=
  ∃ (B₀ B₁ : Finset Buyer) (T₀ T₁ : Finset Title),
    B₀.Nonempty ∧ B₁.Nonempty ∧
    Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧
    Disjoint T₀ T₁ ∧ T₀ ∪ T₁ = Finset.univ ∧
    B₀.card = T₀.card ∧ B₁.card = T₁.card ∧
    ∀ i l, (i, l) ∈ G.edges → (i ∈ B₀ ∧ l ∈ T₀) ∨ (i ∈ B₁ ∧ l ∈ T₁)

/-- Any balanced division disconnects `G.toSimpleGraph`. -/
lemma HasDivision.not_connected [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title}
    (hdiv : G.HasDivision) : ¬ G.toSimpleGraph.Connected := by
  rcases hdiv with ⟨B₀, B₁, T₀, T₁, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hdisjB, _, hdisjT, _, _, _, hnoCross⟩
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected (Sum.inl i₀) (Sum.inl i₁)
  let inPart0 : Buyer ⊕ Title → Prop
    | Sum.inl i => i ∈ B₀
    | Sum.inr l => l ∈ T₀
  have hwalk : ∀ {u v : Buyer ⊕ Title}, G.toSimpleGraph.Walk u v → inPart0 u → inPart0 v := by
    intro u v wk
    induction wk with
    | nil => exact id
    | @cons a b c hadj _ ih =>
        intro ha
        apply ih
        cases a with
        | inl i =>
            cases b with
            | inl _ => simp [toSimpleGraph] at hadj
            | inr l =>
                rcases hnoCross i l hadj with ⟨_, hl⟩ | ⟨hiB₁, _⟩
                · exact hl
                · exact False.elim (Finset.disjoint_left.mp hdisjB ha hiB₁)
        | inr l =>
            cases b with
            | inl i =>
                rcases hnoCross i l hadj with ⟨hi, _⟩ | ⟨_, hlT₁⟩
                · exact hi
                · exact False.elim (Finset.disjoint_left.mp hdisjT ha hlT₁)
            | inr _ => simp [toSimpleGraph] at hadj
  have hi₁_in_B₀ : i₁ ∈ B₀ := hwalk w hi₀
  exact Finset.disjoint_left.mp hdisjB hi₁_in_B₀ hi₁

/-- No edge used by a maximum-score perfect matching `M` can have strictly positive forcing loss
`h > 0`. Consequently, `M` survives the deletion of all edges of forcing loss at least `h`. -/
lemma max_matching_not_hasForcingLoss [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hM_max : matchingScore A M = G.maxMatchingScore hM A)
    {h : ℝ} (hh : 0 < h) (i : Buyer) :
    ¬ G.HasForcingLossAtLeast hM A h i (M i) := by
  intro hloss
  have hthrough : M ∈ G.matchingsThrough i (M i) :=
    G.mem_matchingsThrough.mpr ⟨hM_mem, rfl⟩
  have hle := hloss M hthrough
  linarith

/-- If a graph `G'` contains a perfect matching `M` and every title's readers in `G'` are
monochromatic on some nonconstant buyer-bit vector `b : Buyer → Bool`, then `G'` admits a
balanced division (`G'.HasDivision`, lines 1922–1924). -/
lemma hasDivision_of_monochromatic [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G' : BipOpenGraph Buyer Title} {M : Buyer ≃ Title}
    (hM : M ∈ G'.perfectMatchings)
    {b : Buyer → Bool}
    (hNonconst : ∃ i₀ i₁ : Buyer, b i₀ ≠ b i₁)
    (hMono : ∀ l : Title, ∀ i₁ ∈ G'.readers l, ∀ i₂ ∈ G'.readers l, b i₁ = b i₂) :
    G'.HasDivision := by
  rcases hNonconst with ⟨i_a, i_b, hab⟩
  let B₀ : Finset Buyer := Finset.univ.filter (fun i => b i = false)
  let B₁ : Finset Buyer := Finset.univ.filter (fun i => b i = true)
  let T₀ : Finset Title := B₀.image M
  let T₁ : Finset Title := B₁.image M
  have hB₀_ne : B₀.Nonempty := by
    cases hba : b i_a
    · exact ⟨i_a, by simp [B₀, hba]⟩
    · have hbb : b i_b = false := by cases h : b i_b <;> simp_all
      exact ⟨i_b, by simp [B₀, hbb]⟩
  have hB₁_ne : B₁.Nonempty := by
    cases hba : b i_a
    · have hbb : b i_b = true := by cases h : b i_b <;> simp_all
      exact ⟨i_b, by simp [B₁, hbb]⟩
    · exact ⟨i_a, by simp [B₁, hba]⟩
  have hdisjB : Disjoint B₀ B₁ := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    simp [B₀, B₁] at h0 h1
    rw [h0] at h1
    cases h1
  have hunionB : B₀ ∪ B₁ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, B₀, B₁, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b i <;> simp
  have hdisjT : Disjoint T₀ T₁ := by
    rw [Finset.disjoint_left]
    intro l hl0 hl1
    rcases Finset.mem_image.mp hl0 with ⟨i0, hi0, rfl⟩
    rcases Finset.mem_image.mp hl1 with ⟨i1, hi1, hEq⟩
    exact Finset.disjoint_left.mp hdisjB hi0 (M.injective hEq ▸ hi1)
  have hunionT : T₀ ∪ T₁ = Finset.univ := by
    ext l
    simp only [Finset.mem_union, T₀, T₁, Finset.mem_image, Finset.mem_univ, iff_true]
    have hmem : M.symm l ∈ B₀ ∪ B₁ := by rw [hunionB]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h0 | h1
    · exact Or.inl ⟨M.symm l, h0, M.apply_symm_apply l⟩
    · exact Or.inr ⟨M.symm l, h1, M.apply_symm_apply l⟩
  have hM_edges : G'.IsPerfectMatching M := G'.mem_perfectMatchings.mp hM
  refine ⟨B₀, B₁, T₀, T₁, hB₀_ne, hB₁_ne, hdisjB, hunionB, hdisjT, hunionT,
    (Finset.card_image_of_injective B₀ M.injective).symm,
    (Finset.card_image_of_injective B₁ M.injective).symm, ?_⟩
  intro i l hil
  have hm_reader : M.symm l ∈ G'.readers l := by
    rw [mem_readers]
    simpa [M.apply_symm_apply] using hM_edges (M.symm l)
  have hi_reader : i ∈ G'.readers l := G'.mem_readers.mpr hil
  have hbeq : b i = b (M.symm l) := hMono l i hi_reader (M.symm l) hm_reader
  cases hb : b (M.symm l)
  · left
    refine ⟨by simp [B₀, hbeq, hb], ?_⟩
    exact Finset.mem_image.mpr ⟨M.symm l, by simp [B₀, hb], M.apply_symm_apply l⟩
  · right
    refine ⟨by simp [B₁, hbeq, hb], ?_⟩
    exact Finset.mem_image.mpr ⟨M.symm l, by simp [B₁, hb], M.apply_symm_apply l⟩

/-! ### Bellman–Ford Existence of Supporting Subsidies -/

/-- Cyclic successor permutation `u ↦ (u + 1) mod n` on `Fin n` for `1 ≤ n`. -/
def cyclicNextPerm {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun u := ⟨(u.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)⟩
  invFun u := ⟨(u.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)⟩
  left_inv u := by
    ext
    dsimp
    by_cases h : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have h1 : u.val + 1 + n - 1 = u.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    · have heq : u.val + 1 = n := by omega
      rw [heq, Nat.mod_self]
      have h1 : 0 + n - 1 = u.val := by omega
      rw [h1, Nat.mod_eq_of_lt u.isLt]
  right_inv u := by
    ext
    dsimp
    by_cases h : u.val = 0
    · rw [h]
      have h1 : (0 + n - 1) % n = n - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : u.val + n - 1 = (u.val - 1) + n := by omega
      have hlt : u.val - 1 < n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : u.val - 1 + 1 = u.val := by omega
      rw [h2, Nat.mod_eq_of_lt u.isLt]

/-- Permutation on a type `α` cyclically shifting the elements of a `Nodup`
nonempty list `L : List α` (`L[t] ↦ L[(t + 1) % L.length]`) and fixing elements outside `L`. -/
noncomputable def cyclicListPerm {α : Type*}
    (L : List α) (hne : L ≠ []) (hnodup : L.Nodup) : Equiv.Perm α := by
  classical
  have hlen : 1 ≤ L.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
  let eSub : Fin L.length ≃ Set.range (fun t : Fin L.length => L.get t) :=
    Equiv.ofInjective (fun t : Fin L.length => L.get t)
      (fun t₁ t₂ h => (List.Nodup.get_inj_iff hnodup).mp h)
  exact (cyclicNextPerm hlen).extendDomain eSub

private lemma cyclicListPerm_get {α : Type*}
    (L : List α) (hne : L ≠ []) (hnodup : L.Nodup) (t : Fin L.length) :
    have hlen : 1 ≤ L.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
    cyclicListPerm L hne hnodup (L.get t) = L.get (cyclicNextPerm hlen t) := by
  classical
  intro hlen
  let eSub : Fin L.length ≃ Set.range (fun t : Fin L.length => L.get t) :=
    Equiv.ofInjective (fun t : Fin L.length => L.get t)
      (fun t₁ t₂ h => (List.Nodup.get_inj_iff hnodup).mp h)
  exact Equiv.Perm.extendDomain_apply_image (cyclicNextPerm hlen) eSub t

private lemma cyclicListPerm_of_not_mem {α : Type*}
    (L : List α) (hne : L ≠ []) (hnodup : L.Nodup) {x : α} (hx : x ∉ L) :
    cyclicListPerm L hne hnodup x = x := by
  classical
  have hlen : 1 ≤ L.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
  let eSub : Fin L.length ≃ Set.range (fun t : Fin L.length => L.get t) :=
    Equiv.ofInjective (fun t : Fin L.length => L.get t)
      (fun t₁ t₂ h => (List.Nodup.get_inj_iff hnodup).mp h)
  have hnot : x ∉ Set.range (fun t : Fin L.length => L.get t) := by
    rintro ⟨t, rfl⟩
    exact hx (List.get_mem L t)
  simpa [cyclicListPerm, eSub] using
    Equiv.Perm.extendDomain_apply_not_subtype (cyclicNextPerm hlen) eSub hnot

/-- Directed walk in the residual graph of a perfect matching `M`: `IsAugWalk G M ls l₀` means
`ls = [l_1, ..., l_n]` represents a directed path ending at `l₀` (`l_n → ... → l_1 → l₀`) where
each step `u → v` satisfies `(M.symm v, u) ∈ G.edges`. -/
private inductive IsAugWalk (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    List Title → Title → Prop
  | nil (l : Title) : IsAugWalk G M [] l
  | cons {ls : List Title} {l₁ l₂ : Title} :
      IsAugWalk G M ls l₁ → (M.symm l₂, l₁) ∈ G.edges → IsAugWalk G M (l₁ :: ls) l₂

private def augWalkWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    List Title → Title → ℝ
  | [], _ => 0
  | l₁ :: ls, l₂ =>
      augWalkWeight A M ls l₁ + (A (M.symm l₂) l₁ - A (M.symm l₂) l₂)

private def segValid (G : BipOpenGraph Buyer Title) (M : Buyer ≃ Title) :
    Title → List Title → Title → Prop
  | dest, [], mid => (M.symm dest, mid) ∈ G.edges
  | dest, a :: pre, mid => (M.symm dest, a) ∈ G.edges ∧ segValid G M a pre mid

private def segWeight (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) :
    Title → List Title → Title → ℝ
  | dest, [], mid => A (M.symm dest) mid - A (M.symm dest) dest
  | dest, a :: pre, mid =>
      segWeight A M a pre mid + (A (M.symm dest) a - A (M.symm dest) dest)

private lemma isAugWalk_append_split {G : BipOpenGraph Buyer Title}
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} :
    ∀ (pre : List Title) {mid : Title} {tail : List Title} {dest : Title},
      IsAugWalk G M (pre ++ (mid :: tail)) dest →
      IsAugWalk G M tail mid ∧
      segValid G M dest pre mid ∧
      augWalkWeight A M (pre ++ (mid :: tail)) dest =
        augWalkWeight A M tail mid + segWeight A M dest pre mid := by
  intro pre
  induction pre with
  | nil =>
      intro mid tail dest h
      cases h with
      | cons htail hedge =>
          exact ⟨htail, hedge, rfl⟩
  | cons a pre' ih =>
      intro mid tail dest h
      cases h with
      | cons hrest hedge =>
          obtain ⟨htail, hseg, hw⟩ := ih hrest
          refine ⟨htail, ⟨hedge, hseg⟩, ?_⟩
          simp only [List.cons_append, augWalkWeight, segWeight, hw]
          ring

private lemma segValid_get_next {G : BipOpenGraph Buyer Title} {M : Buyer ≃ Title} :
    ∀ (pre : List Title) (start mid : Title),
      segValid G M start pre mid →
      ∀ (t : Fin (start :: pre).length),
        (M.symm ((start :: pre).get t),
          if h : t.val + 1 < (start :: pre).length then
            (start :: pre).get ⟨t.val + 1, h⟩
          else mid) ∈ G.edges := by
  intro pre
  induction pre with
  | nil =>
      intro start mid hseg t
      have ht0 : t.val = 0 := by
        have hlt := t.isLt
        simp only [List.length_singleton] at hlt
        omega
      have ht : t = ⟨0, by simp⟩ := Fin.ext ht0
      subst ht
      have hnot : ¬ ((0 : ℕ) + 1 < [start].length) := by simp
      simp only [List.get_eq_getElem, List.getElem_cons_zero, hnot, ↓reduceDIte]
      exact hseg
  | cons a pre' ih =>
      intro start mid ⟨hedge, hseg⟩ t
      by_cases ht0 : t.val = 0
      · have ht : t = ⟨0, by simp⟩ := Fin.ext ht0
        subst ht
        have hlt0 : (0 : ℕ) + 1 < (start :: a :: pre').length := by simp
        simp only [List.get_eq_getElem, List.getElem_cons_zero, hlt0, ↓reduceDIte,
          List.getElem_cons_succ]
        exact hedge
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        have hk_lt : k < (a :: pre').length := by
          have := t.isLt; simp at this ⊢; omega
        let t' : Fin (a :: pre').length := ⟨k, hk_lt⟩
        have hteq : t = t'.succ := Fin.ext hk
        have hedge' := ih a mid hseg t'
        rw [hteq]
        by_cases hlt : k + 1 < (a :: pre').length
        · have hlt2 : (t'.succ).val + 1 < (start :: a :: pre').length := by
            simp [t']; simp at hlt; omega
          simp only [List.get_eq_getElem, t', hlt, hlt2, ↓reduceDIte]
            at hedge' ⊢
          exact hedge'
        · have hlt2 : ¬ ((t'.succ).val + 1 < (start :: a :: pre').length) := by
            simp [t']; simp at hlt; omega
          simp only [List.get_eq_getElem, t', hlt, hlt2, ↓reduceDIte]
            at hedge' ⊢
          exact hedge'

private lemma segWeight_eq_sum {A : Buyer → Title → ℝ} {M : Buyer ≃ Title} :
    ∀ (pre : List Title) (start mid : Title),
      segWeight A M start pre mid =
        ∑ t : Fin (start :: pre).length,
          (A (M.symm ((start :: pre).get t))
            (if h : t.val + 1 < (start :: pre).length then
              (start :: pre).get ⟨t.val + 1, h⟩
            else mid) -
           A (M.symm ((start :: pre).get t)) ((start :: pre).get t)) := by
  intro pre
  induction pre with
  | nil =>
      intro start mid
      simp [segWeight]
  | cons a pre' ih =>
      intro start mid
      rw [segWeight, ih a mid]
      symm
      let f : Fin ((a :: pre').length + 1) → ℝ := fun t =>
        A (M.symm ((start :: a :: pre').get t))
          (if h : t.val + 1 < (start :: a :: pre').length then
            (start :: a :: pre').get ⟨t.val + 1, h⟩
          else mid) -
        A (M.symm ((start :: a :: pre').get t)) ((start :: a :: pre').get t)
      change (∑ t : Fin ((a :: pre').length + 1), f t) = _
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro t _
      simp [f]

/-- On a maximum-score perfect matching `M`, any simple closed augmenting cycle `(dest :: pre)` has
nonpositive total augmenting weight `segWeight A M dest pre dest ≤ 0`. -/
private lemma segWeight_cycle_nonpos [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hM_max : matchingScore A M = G.maxMatchingScore hM A)
    {dest : Title} {pre : List Title}
    (hnodup : (dest :: pre).Nodup)
    (hseg : segValid G M dest pre dest) :
    segWeight A M dest pre dest ≤ 0 := by
  let L : List Title := dest :: pre
  have hne : L ≠ [] := List.cons_ne_nil _ _
  have hlen : 1 ≤ L.length := by simp [L]
  let π : Equiv.Perm Title := cyclicListPerm L hne hnodup
  have hπ_get : ∀ t : Fin L.length,
      π (L.get t) =
        if h : t.val + 1 < L.length then L.get ⟨t.val + 1, h⟩ else dest := by
    intro t
    rw [cyclicListPerm_get L hne hnodup t]
    by_cases h : t.val + 1 < L.length
    · have hfin : cyclicNextPerm hlen t = ⟨t.val + 1, h⟩ := by
        ext; dsimp [cyclicNextPerm]; exact Nat.mod_eq_of_lt h
      simp only [h, ↓reduceDIte, hfin]
    · have heq : t.val + 1 = L.length := by omega
      have hfin : cyclicNextPerm hlen t = ⟨0, by simp [L]⟩ := by
        ext; dsimp [cyclicNextPerm]; rw [heq, Nat.mod_self]
      simp only [h, ↓reduceDIte, hfin]
      rfl
  let M' : Buyer ≃ Title := M.trans π
  have hM'_mem : M' ∈ G.perfectMatchings := by
    rw [mem_perfectMatchings]
    intro i
    by_cases hmemL : M i ∈ L
    · obtain ⟨t, ht⟩ := List.mem_iff_get.mp hmemL
      change (i, π (M i)) ∈ G.edges
      rw [← ht, hπ_get t]
      have hedge := segValid_get_next pre dest dest hseg t
      have hi_eq : M.symm (L.get t) = i := by rw [ht, M.symm_apply_apply]
      rwa [hi_eq] at hedge
    · change (i, π (M i)) ∈ G.edges
      rw [cyclicListPerm_of_not_mem L hne hnodup hmemL]
      exact (G.mem_perfectMatchings.mp hM_mem) i
  have hscore_le : matchingScore A M' ≤ matchingScore A M := by
    rw [hM_max]
    exact G.matchingScore_le_maxMatchingScore hM A hM'_mem
  have hdiff : matchingScore A M' - matchingScore A M = segWeight A M dest pre dest := by
    unfold matchingScore
    rw [← Finset.sum_sub_distrib]
    have hreindex :
        (∑ i : Buyer, (A i (M' i) - A i (M i))) =
        (∑ l : Title, (A (M.symm l) (π l) - A (M.symm l) l)) := by
      rw [← Equiv.sum_comp M.symm (fun i => A i (M' i) - A i (M i))]
      refine Finset.sum_congr rfl ?_
      intro l _
      simp [M']
    rw [hreindex]
    let emb : Fin L.length ↪ Title :=
      ⟨fun t => L.get t, fun t₁ t₂ h => (List.Nodup.get_inj_iff hnodup).mp h⟩
    have hsub : Finset.univ.map emb = L.toFinset := by
      ext l
      simp [emb, List.mem_iff_get]
    rw [← Finset.sum_subset (Finset.subset_univ L.toFinset)]
    · rw [← hsub, Finset.sum_map, segWeight_eq_sum]
      refine Finset.sum_congr rfl ?_
      intro t _
      change A (M.symm (L.get t)) (π (L.get t)) - A (M.symm (L.get t)) (L.get t) = _
      rw [hπ_get t]
    · intro l _ hl_not
      have hl : l ∉ L := by simpa using hl_not
      rw [cyclicListPerm_of_not_mem L hne hnodup hl, sub_self]
  linarith

/-- Any non-simple `IsAugWalk` can be shortened to a strictly shorter `IsAugWalk` with at least as
large augmenting weight when `M` is a maximum-score perfect matching. -/
private lemma shorten_augWalk_of_not_nodup [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM : G.perfectMatchings.Nonempty)
    {A : Buyer → Title → ℝ} {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hM_max : matchingScore A M = G.maxMatchingScore hM A) :
    ∀ {ls : List Title} {l₀ : Title},
      IsAugWalk G M ls l₀ →
      ¬ (l₀ :: ls).Nodup →
      ∃ ls' : List Title,
        ls'.length < ls.length ∧
        IsAugWalk G M ls' l₀ ∧
        augWalkWeight A M ls l₀ ≤ augWalkWeight A M ls' l₀ := by
  intro ls
  induction ls with
  | nil =>
      intro l₀ _ hnot
      exact False.elim (hnot (List.nodup_singleton l₀))
  | cons l₁ ls₁ ih =>
      intro l₀ hwalk hnot
      cases hwalk with
      | cons hwalk₁ hedge =>
          by_cases hnodup₁ : (l₁ :: ls₁).Nodup
          · have hmem : l₀ ∈ (l₁ :: ls₁) := by
              by_contra hnotmem
              exact hnot (List.nodup_cons.mpr ⟨hnotmem, hnodup₁⟩)
            obtain ⟨pre, tail, hsplit⟩ := List.append_of_mem hmem
            have hwalk_full : IsAugWalk G M (pre ++ (l₀ :: tail)) l₀ := by
              rw [← hsplit]
              exact IsAugWalk.cons hwalk₁ hedge
            have hnodup_cyc : (l₀ :: pre).Nodup := by
              have hnodup_app : (pre ++ (l₀ :: tail)).Nodup := hsplit ▸ hnodup₁
              have hnodup_pre : pre.Nodup := (List.nodup_append.mp hnodup_app).1
              have hdisj := (List.nodup_append.mp hnodup_app).2.2
              have hl₀_not_pre : l₀ ∉ pre := fun hp =>
                hdisj l₀ hp l₀ List.mem_cons_self rfl
              exact List.nodup_cons.mpr ⟨hl₀_not_pre, hnodup_pre⟩
            obtain ⟨htail, hseg, hw_eq⟩ :=
              isAugWalk_append_split (A := A) pre hwalk_full
            have hcyc_le : segWeight A M l₀ pre l₀ ≤ 0 :=
              segWeight_cycle_nonpos hM hM_mem hM_max hnodup_cyc hseg
            refine ⟨tail, ?_, htail, ?_⟩
            · have hlen_eq := congrArg List.length hsplit
              simp at hlen_eq ⊢
              omega
            · have hw_full : augWalkWeight A M (l₁ :: ls₁) l₀ =
                  augWalkWeight A M (pre ++ (l₀ :: tail)) l₀ := by
                rw [← hsplit]
              linarith
          · obtain ⟨ls', hlt, hwalk', hw'⟩ := ih hwalk₁ hnodup₁
            refine ⟨l₁ :: ls', by simp [hlt], IsAugWalk.cons hwalk' hedge, ?_⟩
            simp only [augWalkWeight]
            linarith

/-- Every maximum-score perfect matching `M` admits nonnegative supporting subsidies
`p : Title → ℝ` (`G.IsSupportingSubsidy A M p`), constructed via Bellman–Ford maximum-weight
residual walks of length at most `Fintype.card Title`. -/
lemma exists_supportingSubsidy_of_maxMatching [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title}
    (hM_mem : M ∈ G.perfectMatchings)
    (hM_max : matchingScore A M = G.maxMatchingScore hM A) :
    ∃ p : Title → ℝ, G.IsSupportingSubsidy A M p := by
  have hM_edges : G.IsPerfectMatching M := G.mem_perfectMatchings.mp hM_mem
  have hself_mem : ∀ l₀ : Title, l₀ ∈ G.neighbors (M.symm l₀) := by
    intro l₀
    rw [mem_neighbors]
    simpa [M.apply_symm_apply] using hM_edges (M.symm l₀)
  have hne : ∀ l₀ : Title, (G.neighbors (M.symm l₀)).Nonempty :=
    fun l₀ => ⟨l₀, hself_mem l₀⟩
  let dp : ℕ → Title → ℝ := fun n =>
    Nat.recOn n (fun _ => 0) (fun _ prev l₀ =>
      (G.neighbors (M.symm l₀)).sup' (hne l₀)
        (fun l => prev l + (A (M.symm l₀) l - A (M.symm l₀) l₀)))
  have hdp_step : ∀ (n : ℕ) (l₀ l : Title), l ∈ G.neighbors (M.symm l₀) →
      dp n l + (A (M.symm l₀) l - A (M.symm l₀) l₀) ≤ dp (n + 1) l₀ := by
    intro n l₀ l hl
    exact Finset.le_sup'
      (fun l' => dp n l' + (A (M.symm l₀) l' - A (M.symm l₀) l₀)) hl
  have hdp_mono_one : ∀ (n : ℕ) (l₀ : Title), dp n l₀ ≤ dp (n + 1) l₀ := by
    intro n l₀
    have h := hdp_step n l₀ l₀ (hself_mem l₀)
    linarith
  have hdp_mono : ∀ {m n : ℕ}, m ≤ n → ∀ l₀ : Title, dp m l₀ ≤ dp n l₀ := by
    intro m n hmn
    induction hmn with
    | refl => intro l₀; exact le_rfl
    | @step k _ ih => intro l₀; exact (ih l₀).trans (hdp_mono_one k l₀)
  have hwalk_le_dp : ∀ {ls : List Title} {l₀ : Title},
      IsAugWalk G M ls l₀ → augWalkWeight A M ls l₀ ≤ dp ls.length l₀ := by
    intro ls
    induction ls with
    | nil => intro l₀ _; simp [augWalkWeight, dp]
    | cons l₁ ls₁ ih =>
        intro l₀ hw
        cases hw with
        | cons hw₁ hedge =>
            have h1 := ih hw₁
            have h2 := hdp_step ls₁.length l₀ l₁ (G.mem_neighbors.mpr hedge)
            simp only [augWalkWeight, List.length_cons]
            linarith
  have hexists_walk : ∀ (n : ℕ) (l₀ : Title),
      ∃ ls : List Title, ls.length = n ∧ IsAugWalk G M ls l₀ ∧ augWalkWeight A M ls l₀ = dp n l₀ := by
    intro n
    induction n with
    | zero =>
        intro l₀
        exact ⟨[], rfl, IsAugWalk.nil l₀, rfl⟩
    | succ n ih =>
        intro l₀
        obtain ⟨l₁, hl₁_mem, hl₁_eq⟩ :=
          Finset.exists_mem_eq_sup' (hne l₀)
            (fun l => dp n l + (A (M.symm l₀) l - A (M.symm l₀) l₀))
        obtain ⟨ls₁, hlen₁, hw₁, hval₁⟩ := ih l₁
        refine ⟨l₁ :: ls₁, by simp [hlen₁], IsAugWalk.cons hw₁ (G.mem_neighbors.mp hl₁_mem), ?_⟩
        simp only [augWalkWeight, hval₁]
        exact hl₁_eq.symm
  -- Any augmenting walk can be reduced to a simple (`(l₀ :: ls).Nodup`) augmenting walk.
  have hreduce_to_nodup : ∀ (n : ℕ), ∀ {ls : List Title} {l₀ : Title},
      ls.length ≤ n → IsAugWalk G M ls l₀ →
      ∃ ls' : List Title, (l₀ :: ls').Nodup ∧ IsAugWalk G M ls' l₀ ∧
        augWalkWeight A M ls l₀ ≤ augWalkWeight A M ls' l₀ := by
    intro n
    induction n with
    | zero =>
        intro ls l₀ hlen hw
        have hnil : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact ⟨[], List.nodup_singleton l₀, hw, le_rfl⟩
    | succ n ih =>
        intro ls l₀ hlen hw
        by_cases hnodup : (l₀ :: ls).Nodup
        · exact ⟨ls, hnodup, hw, le_rfl⟩
        · obtain ⟨ls₁, hlt, hw₁, hle₁⟩ :=
            shorten_augWalk_of_not_nodup hM hM_mem hM_max hw hnodup
          obtain ⟨ls', hnodup', hw', hle'⟩ := ih (by omega) hw₁
          exact ⟨ls', hnodup', hw', hle₁.trans hle'⟩
  let k : ℕ := Fintype.card Title
  refine ⟨dp k, ?_, ?_⟩
  · intro l₀
    exact hdp_mono (Nat.zero_le k) l₀
  · intro i l hil
    let l₀ := M i
    have hi_eq : M.symm l₀ = i := M.symm_apply_apply i
    have hl_mem : l ∈ G.neighbors (M.symm l₀) := by
      rw [hi_eq]; exact G.mem_neighbors.mpr hil
    have hstep := hdp_step k l₀ l hl_mem
    -- Show dp (k + 1) l₀ ≤ dp k l₀
    obtain ⟨ls, hlen, hw, hval⟩ := hexists_walk (k + 1) l₀
    obtain ⟨ls', hnodup', hw', hle'⟩ := hreduce_to_nodup (k + 1) hlen.le hw
    have hlen'_le : ls'.length ≤ k := by
      have hcard := hnodup'.length_le_card
      simp only [List.length_cons] at hcard
      omega
    have hdp_le : dp (k + 1) l₀ ≤ dp k l₀ := by
      calc dp (k + 1) l₀ = augWalkWeight A M ls l₀ := hval.symm
        _ ≤ augWalkWeight A M ls' l₀ := hle'
        _ ≤ dp ls'.length l₀ := hwalk_le_dp hw'
        _ ≤ dp k l₀ := hdp_mono hlen'_le l₀
    rw [hi_eq] at hstep
    dsimp [l₀] at hstep hdp_le
    linarith

/-- If `M` is a maximum-score perfect matching supported by subsidies `p`, then the supporting
slack at any edge `(i, l)` lower-bounds `(i, l)`'s forcing loss on `A` (lines 1933–1934). -/
lemma hasForcingLossAtLeast_of_supportSlack [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} {p : Title → ℝ}
    (hM_max : matchingScore A M = G.maxMatchingScore hM A)
    (hsupp : G.IsSupportingSubsidy A M p)
    {h : ℝ} {i : Buyer} {l : Title}
    (hslack : h ≤ supportSlack A M p i l) :
    G.HasForcingLossAtLeast hM A h i l := by
  intro M' hM'
  obtain ⟨hM'_mem, hM'_eq⟩ := G.mem_matchingsThrough.mp hM'
  have hM'_edges : G.IsPerfectMatching M' := G.mem_perfectMatchings.mp hM'_mem
  have hsum := sum_supportSlack_matching A M M' p
  have hnonneg : ∀ j ∈ (Finset.univ : Finset Buyer), 0 ≤ supportSlack A M p j (M' j) := by
    intro j _
    unfold supportSlack
    have hle := hsupp.2 j (M' j) (hM'_edges j)
    linarith
  have hsingle : supportSlack A M p i (M' i) ≤ ∑ j : Buyer, supportSlack A M p j (M' j) :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i)
  rw [hM'_eq] at hsingle
  rw [hsum, hM_max] at hsingle
  linarith

end BipOpenGraph

/-! ## Appendix C.1: Placing Threshold Comparisons (Lemma C.1) & Losing-Bit Forcing Loss -/

section LemmaC1

variable {Buyer Title : Type*}

/-- Recursive prefix construction for Lemma C.1 (`res:C.1`, p. 36, lines 1888–1902):
at each step `k < m`, pick a title where two readers in the same existing cell disagree on
`bits ⟨k, hk⟩`, or fall back to `fallback ⟨k, hk⟩` if no such title exists. -/
noncomputable def chooseFrontsPrefix [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) :
    (k : ℕ) → k ≤ m → Fin k → Title
  | 0, _, r => Fin.elim0 r
  | k + 1, hk, r =>
      let prev := chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk)
      let s : Fin m := ⟨k, hk⟩
      let splits (l : Title) : Prop :=
        ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
          (∀ q : Fin k, prev q = l →
            bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
              bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
          bits s i₁ ≠ bits s i₂
      let cur : Title := by
        classical
        exact if h : ∃ l : Title, splits l then Classical.choose h else fallback s
      if hr : r.val < k then prev ⟨r.val, hr⟩ else cur

private lemma chooseFrontsPrefix_castLE [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) :
    ∀ {k n : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) (r : Fin k),
      chooseFrontsPrefix G bits fallback k (hkn.trans hnm) r =
        chooseFrontsPrefix G bits fallback n hnm (r.castLE hkn) := by
  intro k n hkn
  induction hkn with
  | refl =>
      intro hnm r
      rfl
  | @step n' hkn' ih =>
      intro hnm r
      rw [ih (Nat.le_of_succ_le hnm) r]
      have hlt : (r.castLE (Nat.le_succ_of_le hkn')).val < n' := r.isLt.trans_le hkn'
      conv_rhs => unfold chooseFrontsPrefix
      simp only [hlt, ↓reduceDIte]
      rfl

/-- Deterministic front assignment for `m` buyer-bit vectors with explicit fallback titles
(Lemma C.1, p. 36, lines 1888–1902). -/
noncomputable def chooseFrontsWithFallback [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) : Fin m → Title :=
  chooseFrontsPrefix G bits fallback m le_rfl

/-- Deterministic front assignment for `m` buyer-bit vectors when `[Nonempty Title]`
(Lemma C.1, p. 36, lines 1888–1902). -/
noncomputable def chooseFronts [Fintype Buyer] [DecidableEq Buyer]
    [DecidableEq Title] [Nonempty Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool) : Fin m → Title :=
  chooseFrontsWithFallback G bits (fun _ => Classical.arbitrary Title)

/-- Set of open edges deleted at the designated fronts for a given choice of losing bits
`lose : Fin m → Bool`. -/
def deletedFrontEdges [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (front : Fin m → Title) (lose : Fin m → Bool) : Finset (Buyer × Title) :=
  G.edges.filter (fun e => ∃ s : Fin m, front s = e.2 ∧ bits s e.1 = lose s)

private lemma chooseFrontsWithFallback_spec [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) (s : Fin m) :
    let front := chooseFrontsWithFallback G bits fallback
    let splits (l : Title) : Prop :=
      ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin m, q.val < s.val → front q = l → bits q i₁ = bits q i₂) ∧
        bits s i₁ ≠ bits s i₂
    (∃ l : Title, splits l) → splits (front s) := by
  rcases s with ⟨k, hk⟩
  intro front splits hex
  have hfront_eq :
      front ⟨k, hk⟩ =
        chooseFrontsPrefix G bits fallback (k + 1) hk (Fin.last k) := by
    dsimp [front, chooseFrontsWithFallback]
    have h := chooseFrontsPrefix_castLE G bits fallback hk le_rfl (Fin.last k)
    exact h.symm
  have hprev_eq : ∀ q : Fin k,
      chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q =
        front (q.castLE (Nat.le_of_succ_le hk)) := by
    intro q
    exact chooseFrontsPrefix_castLE G bits fallback (Nat.le_of_succ_le hk) le_rfl q
  have hiff : ∀ l : Title,
      (∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin k,
          chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q = l →
          bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
            bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
        bits ⟨k, hk⟩ i₁ ≠ bits ⟨k, hk⟩ i₂) ↔ splits l := by
    intro l
    dsimp [splits]
    refine exists_congr fun i₁ => and_congr_right fun _ =>
      exists_congr fun i₂ => and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h q hq hfl
      let q' : Fin k := ⟨q.val, hq⟩
      have hq_eq : q'.castLE (Nat.le_of_succ_le hk) = q := Fin.ext rfl
      have hprev_l : chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q' = l := by
        rw [hprev_eq q', hq_eq, hfl]
      simpa [hq_eq] using h q' hprev_l
    · intro h q hprev_l
      rw [hprev_eq q] at hprev_l
      exact h (q.castLE (Nat.le_of_succ_le hk)) q.isLt hprev_l
  have hex' : ∃ l : Title,
      ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin k,
          chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q = l →
          bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
            bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
        bits ⟨k, hk⟩ i₁ ≠ bits ⟨k, hk⟩ i₂ := by
    rcases hex with ⟨l, hl⟩
    exact ⟨l, (hiff l).mpr hl⟩
  rw [hfront_eq]
  unfold chooseFrontsPrefix
  classical
  simp only [Fin.val_last, lt_self_iff_false, hex', ↓reduceDIte]
  exact (hiff _).mp (Classical.choose_spec hex')

/-- If step `s` in `chooseFrontsWithFallback` does not split any cell, `front s = fallback s`;
if it splits a cell, `front s` has two readers with opposite values of `bits s`. Consequently, if
`mate s` is monochromatic on `bits s` and `fallback s ≠ mate s`, then `front s ≠ mate s`. -/
lemma chooseFrontsWithFallback_ne_mate [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback mate : Fin m → Title) (s : Fin m)
    (hfb : fallback s ≠ mate s)
    (hmono : ∀ u₁ ∈ G.readers (mate s), ∀ u₂ ∈ G.readers (mate s), bits s u₁ = bits s u₂) :
    chooseFrontsWithFallback G bits fallback s ≠ mate s := by
  let front := chooseFrontsWithFallback G bits fallback
  let splits (l : Title) : Prop :=
    ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
      (∀ q : Fin m, q.val < s.val → front q = l → bits q i₁ = bits q i₂) ∧
      bits s i₁ ≠ bits s i₂
  by_cases hex : ∃ l : Title, splits l
  · have hsp : splits (front s) := chooseFrontsWithFallback_spec G bits fallback s hex
    rcases hsp with ⟨i₁, hi₁, i₂, hi₂, _, hne⟩
    intro heq
    change front s = mate s at heq
    rw [heq] at hi₁ hi₂
    exact hne (hmono i₁ hi₁ i₂ hi₂)
  · rcases s with ⟨k, hk⟩
    have hfront_eq :
        chooseFrontsWithFallback G bits fallback ⟨k, hk⟩ =
          chooseFrontsPrefix G bits fallback (k + 1) hk (Fin.last k) := by
      unfold chooseFrontsWithFallback
      exact (chooseFrontsPrefix_castLE G bits fallback hk le_rfl (Fin.last k)).symm
    have hprev_eq : ∀ q : Fin k,
        chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q =
          front (q.castLE (Nat.le_of_succ_le hk)) :=
      fun q => chooseFrontsPrefix_castLE G bits fallback (Nat.le_of_succ_le hk) le_rfl q
    have hnot' : ¬ ∃ l : Title,
        ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
          (∀ q : Fin k,
            chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q = l →
            bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
              bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
          bits ⟨k, hk⟩ i₁ ≠ bits ⟨k, hk⟩ i₂ := by
      rintro ⟨l, i₁, hi₁, i₂, hi₂, hsame, hne⟩
      apply hex
      refine ⟨l, i₁, hi₁, i₂, hi₂, ?_, hne⟩
      intro q hq hfl
      let q' : Fin k := ⟨q.val, hq⟩
      have hq_eq : q'.castLE (Nat.le_of_succ_le hk) = q := Fin.ext rfl
      have hprev_l : chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q' = l := by
        rw [hprev_eq q', hq_eq, hfl]
      simpa [hq_eq] using hsame q' hprev_l
    rw [hfront_eq]
    unfold chooseFrontsPrefix
    classical
    simp only [Fin.val_last, lt_self_iff_false, hnot', ↓reduceDIte]
    exact hfb

/-- **Lemma C.1 (Placing threshold comparisons)** (`res:C.1`, p. 36, lines 1888–1902), with an
arbitrary fallback title vector `fallback : Fin m → Title`:
letting `front := chooseFrontsWithFallback G bits fallback`, for every choice of losing bits
`lose : Fin m → Bool`, letting `deleted := deletedFrontEdges G bits front lose`, either
`m ≤ deleted.card`, or there exists `s : Fin m` such that on every title `l : Title`, `bits s`
is constant among the surviving readers `{ i ∈ G.readers l | (i, l) ∉ deleted }`. -/
theorem lemma_C1_withFallback [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) (lose : Fin m → Bool) :
    let front := chooseFrontsWithFallback G bits fallback
    let deleted := deletedFrontEdges G bits front lose
    m ≤ deleted.card ∨
      ∃ s : Fin m, ∀ l : Title,
        ∀ i₁ ∈ G.readers l, (i₁, l) ∉ deleted →
        ∀ i₂ ∈ G.readers l, (i₂, l) ∉ deleted →
          bits s i₁ = bits s i₂ := by
  intro front deleted
  let splitsAt (s : Fin m) (l : Title) : Prop :=
    ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
      (∀ q : Fin m, q.val < s.val → front q = l → bits q i₁ = bits q i₂) ∧
      bits s i₁ ≠ bits s i₂
  by_cases hall : ∀ s : Fin m, ∃ l : Title, splitsAt s l
  · left
    let sig (k : ℕ) (hk : k ≤ m) (l : Title) (i : Buyer) : Fin k → Option Bool :=
      fun r => if front (r.castLE hk) = l then some (bits (r.castLE hk) i) else none
    let cells (k : ℕ) (hk : k ≤ m) (l : Title) : Finset (Fin k → Option Bool) :=
      (G.readers l).image (sig k hk l)
    have hcells_zero : ∑ l : Title, ((cells 0 (Nat.zero_le m) l).card - 1) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hsub : (cells 0 (Nat.zero_le m) l).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro f₁ _ f₂ _
        funext r
        exact Fin.elim0 r
      omega
    have hcells_step : ∀ (k : ℕ) (hk' : k + 1 ≤ m),
        let hk := Nat.le_of_succ_le hk'
        (∑ l : Title, ((cells k hk l).card - 1)) + 1 ≤
          ∑ l : Title, ((cells (k + 1) hk' l).card - 1) := by
      intro k hk' hk
      let proj : (Fin (k + 1) → Option Bool) → (Fin k → Option Bool) :=
        fun f r => f r.castSucc
      have hproj_sig : ∀ (l : Title) (i : Buyer),
          proj (sig (k + 1) hk' l i) = sig k hk l i := by
        intro l i
        funext r
        rfl
      have hcells_proj : ∀ l : Title,
          cells k hk l = (cells (k + 1) hk' l).image proj := by
        intro l
        dsimp [cells]
        rw [Finset.image_image]
        refine Finset.image_congr fun i _ => (hproj_sig l i).symm
      have hle_all : ∀ l : Title,
          (cells k hk l).card - 1 ≤ (cells (k + 1) hk' l).card - 1 := by
        intro l
        have hc : (cells k hk l).card ≤ (cells (k + 1) hk' l).card := by
          rw [hcells_proj l]
          exact Finset.card_image_le
        omega
      let s : Fin m := ⟨k, hk'⟩
      have hsp : splitsAt s (front s) :=
        chooseFrontsWithFallback_spec G bits fallback s (hall s)
      let l₀ : Title := front s
      rcases hsp with ⟨i₁, hi₁, i₂, hi₂, hsame, hne_bit⟩
      let x₁ := sig (k + 1) hk' l₀ i₁
      let x₂ := sig (k + 1) hk' l₀ i₂
      have hx₁_mem : x₁ ∈ cells (k + 1) hk' l₀ := Finset.mem_image_of_mem _ hi₁
      have hx₂_mem : x₂ ∈ cells (k + 1) hk' l₀ := Finset.mem_image_of_mem _ hi₂
      have hx_ne : x₁ ≠ x₂ := by
        intro heq
        have hlast := congrFun heq (Fin.last k)
        have hcast_last : (Fin.last k).castLE hk' = s := Fin.ext rfl
        dsimp [x₁, x₂, sig] at hlast
        rw [hcast_last] at hlast
        simp only [l₀, ↓reduceIte, Option.some.injEq] at hlast
        exact hne_bit hlast
      have hproj_eq : proj x₁ = proj x₂ := by
        rw [hproj_sig, hproj_sig]
        funext r
        dsimp [sig]
        by_cases hfl : front (r.castLE hk) = l₀
        · simp only [hfl, ↓reduceIte, Option.some.injEq]
          exact hsame (r.castLE hk) r.isLt hfl
        · simp only [hfl, ↓reduceIte]
      have hsub_erase : cells k hk l₀ ⊆ ((cells (k + 1) hk' l₀).erase x₂).image proj := by
        rw [hcells_proj l₀]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        by_cases hxx₂ : x = x₂
        · subst hxx₂
          exact Finset.mem_image.mpr
            ⟨x₁, Finset.mem_erase.mpr ⟨hx_ne, hx₁_mem⟩, hproj_eq⟩
        · exact Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hxx₂, hx⟩, rfl⟩
      have hcard_lt : (cells k hk l₀).card + 1 ≤ (cells (k + 1) hk' l₀).card := by
        have h1 : (cells k hk l₀).card ≤ (((cells (k + 1) hk' l₀).erase x₂).image proj).card :=
          Finset.card_le_card hsub_erase
        have h2 : (((cells (k + 1) hk' l₀).erase x₂).image proj).card ≤
            ((cells (k + 1) hk' l₀).erase x₂).card := Finset.card_image_le
        have h3 : ((cells (k + 1) hk' l₀).erase x₂).card + 1 = (cells (k + 1) hk' l₀).card :=
          Finset.card_erase_add_one hx₂_mem
        omega
      have hcard_pos : 1 ≤ (cells k hk l₀).card :=
        Finset.card_pos.mpr ⟨sig k hk l₀ i₁, Finset.mem_image_of_mem _ hi₁⟩
      have hstrict_l₀ : ((cells k hk l₀).card - 1) + 1 ≤ (cells (k + 1) hk' l₀).card - 1 := by
        omega
      have hsum_rest :
          ∑ l ∈ Finset.univ.erase l₀, ((cells k hk l).card - 1) ≤
            ∑ l ∈ Finset.univ.erase l₀, ((cells (k + 1) hk' l).card - 1) :=
        Finset.sum_le_sum fun l _ => hle_all l
      have hsplit₁ := Finset.add_sum_erase Finset.univ
        (fun l => (cells k hk l).card - 1) (Finset.mem_univ l₀)
      have hsplit₂ := Finset.add_sum_erase Finset.univ
        (fun l => (cells (k + 1) hk' l).card - 1) (Finset.mem_univ l₀)
      omega
    have hm_le_cells : ∀ (k : ℕ) (hk : k ≤ m),
        k ≤ ∑ l : Title, ((cells k hk l).card - 1) := by
      intro k
      induction k with
      | zero =>
          intro hk
          rw [hcells_zero]
      | succ k ih =>
          intro hk'
          have h1 := ih (Nat.le_of_succ_le hk')
          have h2 := hcells_step k hk'
          omega
    have hm_le := hm_le_cells m le_rfl
    -- Bound `(cells m le_rfl l).card - 1` by the number of deleted readers at `l`.
    let lost (l : Title) : Finset Buyer :=
      (G.readers l).filter (fun i => (i, l) ∈ deleted)
    let surv (l : Title) : Finset Buyer :=
      (G.readers l).filter (fun i => (i, l) ∉ deleted)
    have hcell_le_lost : ∀ l : Title, (cells m le_rfl l).card - 1 ≤ (lost l).card := by
      intro l
      have hunion : G.readers l = surv l ∪ lost l := by
        ext i
        simp only [surv, lost, Finset.mem_union, Finset.mem_filter]
        by_cases hd : (i, l) ∈ deleted <;> simp [hd]
      have hsurv_one : ((surv l).image (sig m le_rfl l)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro f₁ hf₁ f₂ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨i₂, hi₂, rfl⟩
        simp only [surv, Finset.mem_filter] at hi₁ hi₂
        funext r
        dsimp [sig]
        by_cases hfl : front r = l
        · simp only [hfl, ↓reduceIte, Option.some.injEq]
          have hnot₁ : bits r i₁ ≠ lose r := by
            intro heq
            apply hi₁.2
            simp only [deleted, deletedFrontEdges, Finset.mem_filter]
            exact ⟨G.mem_readers.mp hi₁.1, r, hfl, heq⟩
          have hnot₂ : bits r i₂ ≠ lose r := by
            intro heq
            apply hi₂.2
            simp only [deleted, deletedFrontEdges, Finset.mem_filter]
            exact ⟨G.mem_readers.mp hi₂.1, r, hfl, heq⟩
          cases hb1 : bits r i₁ <;> cases hb2 : bits r i₂ <;> cases hl : lose r <;> simp_all
        · simp only [hfl, ↓reduceIte]
      have hcard_cells :
          (cells m le_rfl l).card ≤ 1 + (lost l).card := by
        dsimp [cells]
        rw [hunion, Finset.image_union]
        calc ((surv l).image (sig m le_rfl l) ∪ (lost l).image (sig m le_rfl l)).card
            ≤ ((surv l).image (sig m le_rfl l)).card +
                ((lost l).image (sig m le_rfl l)).card := Finset.card_union_le _ _
          _ ≤ 1 + (lost l).card := Nat.add_le_add hsurv_one Finset.card_image_le
      omega
    have hsum_lost : ∑ l : Title, (lost l).card = deleted.card := by
      have hdel_sub : deleted ⊆ Finset.univ ×ˢ Finset.univ := fun e _ =>
        Finset.mem_product.mpr ⟨Finset.mem_univ e.1, Finset.mem_univ e.2⟩
      have hper_l : ∀ l : Title,
          (lost l).card = ∑ i : Buyer, (if (i, l) ∈ deleted then (1 : ℕ) else 0) := by
        intro l
        dsimp [lost, BipOpenGraph.readers]
        rw [Finset.filter_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hd : (i, l) ∈ deleted
        · have hedge : (i, l) ∈ G.edges := (Finset.mem_filter.mp hd).1
          simp [hd, hedge]
        · simp [hd]
      simp_rw [hper_l]
      rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Buyer × Title)).filter (· ∈ deleted) = deleted := by
        ext e; simp
      simp [hfilt]
    calc m ≤ ∑ l : Title, ((cells m le_rfl l).card - 1) := hm_le
      _ ≤ ∑ l : Title, (lost l).card := Finset.sum_le_sum fun l _ => hcell_le_lost l
      _ = deleted.card := hsum_lost
  · right
    push Not at hall
    rcases hall with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    intro l i₁ hi₁ hnd₁ i₂ hi₂ hnd₂
    by_contra hne
    apply hs l
    refine ⟨i₁, hi₁, i₂, hi₂, ?_, hne⟩
    intro q _ hfl
    have hnot₁ : bits q i₁ ≠ lose q := by
      intro heq
      apply hnd₁
      simp only [deleted, deletedFrontEdges, Finset.mem_filter]
      exact ⟨G.mem_readers.mp hi₁, q, hfl, heq⟩
    have hnot₂ : bits q i₂ ≠ lose q := by
      intro heq
      apply hnd₂
      simp only [deleted, deletedFrontEdges, Finset.mem_filter]
      exact ⟨G.mem_readers.mp hi₂, q, hfl, heq⟩
    cases hb1 : bits q i₁ <;> cases hb2 : bits q i₂ <;> cases hl : lose q <;> simp_all

/-- **Lemma C.1 (Placing threshold comparisons)** (`res:C.1`, p. 36, lines 1888–1902):
for `m` nonconstant buyer-bit vectors `bits : Fin m → Buyer → Bool` and `[Nonempty Title]`,
`front := chooseFronts G bits` ensures that for every choice of `lose : Fin m → Bool`, either at
least `m` distinct open incidences disappear (`m ≤ (deletedFrontEdges G bits front lose).card`),
or one of the nonconstant vectors `bits s` is constant among the remaining readers at every
title. -/
theorem lemma_C1 [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (_hNonconst : ∀ s : Fin m, ∃ i₁ i₂ : Buyer, bits s i₁ ≠ bits s i₂)
    (lose : Fin m → Bool) :
    let front := chooseFronts G bits
    let deleted := deletedFrontEdges G bits front lose
    m ≤ deleted.card ∨
      ∃ s : Fin m, ∀ l : Title,
        ∀ i₁ ∈ G.readers l, (i₁, l) ∉ deleted →
        ∀ i₂ ∈ G.readers l, (i₂, l) ∉ deleted →
          bits s i₁ = bits s i₂ :=
  lemma_C1_withFallback G bits (fun _ => Classical.arbitrary Title) lose

/-! ### Widest Consecutive Gap Midpoint and Paying the Losing Bit -/

private lemma pairwise_le_get {L : List ℝ} (hp : L.Pairwise (· ≤ ·)) :
    ∀ {a b : Fin L.length}, a.val ≤ b.val → L.get a ≤ L.get b := by
  induction L with
  | nil => intro a; exact Fin.elim0 a
  | cons x xs ih =>
      rw [List.pairwise_cons] at hp
      intro a b hab
      by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, by simp⟩ := Fin.ext ha
        subst ha0
        by_cases hb : b.val = 0
        · have hb0 : b = ⟨0, by simp⟩ := Fin.ext hb
          subst hb0
          exact le_rfl
        · obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb
          have hb'_lt : b' < xs.length := by have := b.isLt; simp at this; omega
          have hbeq : b = (⟨b', hb'_lt⟩ : Fin xs.length).succ := Fin.ext hb'
          rw [hbeq]
          exact hp.1 _ (List.get_mem xs ⟨b', hb'_lt⟩)
      · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha
        have hb : b.val ≠ 0 := by omega
        obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb
        have ha'_lt : a' < xs.length := by have := a.isLt; simp at this; omega
        have hb'_lt : b' < xs.length := by have := b.isLt; simp at this; omega
        have haeq : a = (⟨a', ha'_lt⟩ : Fin xs.length).succ := Fin.ext ha'
        have hbeq : b = (⟨b', hb'_lt⟩ : Fin xs.length).succ := Fin.ext hb'
        rw [haeq, hbeq]
        exact ih hp.2 (by dsimp; omega)

private lemma sum_consecutive_sub_list (f : ℕ → ℝ) :
    ∀ m : ℕ, (∑ j : Fin m, (f (j.val + 1) - f j.val)) = f m - f 0
  | 0 => by simp
  | m + 1 => by
      rw [Fin.sum_univ_castSucc]
      dsimp
      rw [sum_consecutive_sub_list f m]
      ring

/-- **Midpoint of a widest consecutive buyer-score gap** (lines 1919–1920 & 1950):
if `z : Buyer → ℝ` has range at least `g > 0` among at most `k` buyers (`Fintype.card Buyer ≤ k`),
there exists a threshold `y : ℝ` such that `i ↦ decide (y < z i)` takes both boolean values and
`|z i - y| ≥ g / (2 * k)` for every buyer `i`. -/
lemma exists_widest_gap_midpoint [Fintype Buyer]
    {z : Buyer → ℝ} {g : ℝ} (hg : 0 < g) {k : ℕ} (hk : Fintype.card Buyer ≤ k)
    (hRange : ∃ i₁ i₂ : Buyer, g ≤ z i₂ - z i₁) :
    ∃ y : ℝ,
      (∃ i₀ i₁ : Buyer, decide (y < z i₀) ≠ decide (y < z i₁)) ∧
      ∀ i : Buyer, g / (2 * (k : ℝ)) ≤ |z i - y| := by
  classical
  rcases hRange with ⟨i_min, i_max, hgap⟩
  let S : Finset ℝ := Finset.univ.image z
  let L : List ℝ := S.sort (· ≤ ·)
  have hmem_L : ∀ x : ℝ, x ∈ L ↔ x ∈ S := fun _ => S.mem_sort (· ≤ ·)
  have hlen_L : L.length = S.card := S.length_sort (· ≤ ·)
  have hpair_L : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hz_ne : z i_min ≠ z i_max := by intro h; linarith
  have hS_two : 2 ≤ S.card := by
    have hsub : ({z i_min, z i_max} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem z (Finset.mem_univ _)
    have hpair_card : ({z i_min, z i_max} : Finset ℝ).card = 2 := Finset.card_pair hz_ne
    linarith [Finset.card_le_card hsub]
  have hS_le_k : S.card ≤ k := Finset.card_image_le.trans (by simpa using hk)
  let n : ℕ := L.length
  have hn_two : 2 ≤ n := by dsimp [n]; omega
  have hn_le_k : n ≤ k := by dsimp [n]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨r_min, hr_min⟩ := List.mem_iff_get.mp ((hmem_L (z i_min)).mpr
    (Finset.mem_image_of_mem z (Finset.mem_univ i_min)))
  obtain ⟨r_max, hr_max⟩ := List.mem_iff_get.mp ((hmem_L (z i_max)).mpr
    (Finset.mem_image_of_mem z (Finset.mem_univ i_max)))
  have h0_le : L.get ⟨0, by omega⟩ ≤ z i_min := by
    rw [← hr_min]; exact pairwise_le_get hpair_L (Nat.zero_le _)
  have hmax_le : z i_max ≤ L.get ⟨n - 1, by omega⟩ := by
    rw [← hr_max]
    apply pairwise_le_get hpair_L
    have hrm : r_max.val < n := r_max.isLt
    dsimp; omega
  have htotal_gap : g ≤ L.get ⟨n - 1, by omega⟩ - L.get ⟨0, by omega⟩ := by linarith
  -- Sum of consecutive differences telescopes to `L[n - 1] - L[0]`.
  let f : ℕ → ℝ := fun idx => if h : idx < n then L.get ⟨idx, h⟩ else 0
  have htele := sum_consecutive_sub_list f (n - 1)
  have hf_zero : f 0 = L.get ⟨0, by omega⟩ := by
    have h0 : 0 < n := by omega
    simp [f, h0]
  have hf_last : f (n - 1) = L.get ⟨n - 1, by omega⟩ := by
    have hlast : n - 1 < n := by omega
    simp [f, hlast]
  have hsum_ge : g ≤ ∑ j : Fin (n - 1),
      (L.get ⟨j.val + 1, by omega⟩ - L.get ⟨j.val, by omega⟩) := by
    have heq : (∑ j : Fin (n - 1),
        (L.get ⟨j.val + 1, by omega⟩ - L.get ⟨j.val, by omega⟩)) =
        ∑ j : Fin (n - 1), (f (j.val + 1) - f j.val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.val + 1 < n := by omega
      have h2 : j.val < n := by omega
      simp [f, h1, h2]
    rw [heq, htele, hf_last, hf_zero]
    exact htotal_gap
  -- Some consecutive gap is at least `g / k`.
  have hex_gap : ∃ j : Fin (n - 1),
      g / (k : ℝ) ≤ L.get ⟨j.val + 1, by omega⟩ - L.get ⟨j.val, by omega⟩ := by
    by_contra hnot
    push Not at hnot
    have hne_fin : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt :
        (∑ j : Fin (n - 1), (L.get ⟨j.val + 1, by omega⟩ - L.get ⟨j.val, by omega⟩)) <
          ∑ _j : Fin (n - 1), (g / (k : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne_fin (fun j _ => hnot j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hle_mul : ((n - 1 : ℕ) : ℝ) * (g / (k : ℝ)) ≤ (k : ℝ) * (g / (k : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast (by omega : n - 1 ≤ k)
      · exact div_nonneg hg.le hk_pos.le
    have hmul_eq : (k : ℝ) * (g / (k : ℝ)) = g := mul_div_cancel₀ g (ne_of_gt hk_pos)
    linarith
  rcases hex_gap with ⟨j, hj⟩
  let a_val := L.get ⟨j.val, by omega⟩
  let b_val := L.get ⟨j.val + 1, by omega⟩
  have hab_gap : g / (k : ℝ) ≤ b_val - a_val := hj
  let y : ℝ := (a_val + b_val) / 2
  refine ⟨y, ?_, ?_⟩
  · have ha_mem : L.get ⟨0, by omega⟩ ∈ S :=
      (hmem_L _).mp (List.get_mem L ⟨0, by omega⟩)
    have hb_mem : L.get ⟨n - 1, by omega⟩ ∈ S :=
      (hmem_L _).mp (List.get_mem L ⟨n - 1, by omega⟩)
    rcases Finset.mem_image.mp ha_mem with ⟨i₀, _, hi₀⟩
    rcases Finset.mem_image.mp hb_mem with ⟨i₁, _, hi₁⟩
    have hgap_pos : 0 < g / (k : ℝ) := div_pos hg hk_pos
    have hi₀_lt : z i₀ < y := by
      have hle : z i₀ ≤ a_val := by
        rw [hi₀]; exact pairwise_le_get hpair_L (Nat.zero_le _)
      dsimp [y]; linarith
    have hi₁_gt : y < z i₁ := by
      have hge : b_val ≤ z i₁ := by
        rw [hi₁]
        apply pairwise_le_get hpair_L
        have hj_lt : j.val < n - 1 := j.isLt
        dsimp; omega
      dsimp [y]; linarith
    refine ⟨i₀, i₁, ?_⟩
    have hd0 : decide (y < z i₀) = false := decide_eq_false (not_lt.mpr hi₀_lt.le)
    have hd1 : decide (y < z i₁) = true := decide_eq_true hi₁_gt
    rw [hd0, hd1]
    decide
  · intro i
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp ((hmem_L (z i)).mpr
      (Finset.mem_image_of_mem z (Finset.mem_univ i)))
    have hhalf : g / (2 * (k : ℝ)) = (g / (k : ℝ)) / 2 := by ring
    by_cases hrj : r.val ≤ j.val
    · have hle : z i ≤ a_val := by
        rw [← hr]; exact pairwise_le_get hpair_L hrj
      have hy_sub : g / (2 * (k : ℝ)) ≤ y - z i := by
        rw [hhalf]; dsimp [y]; linarith
      exact hy_sub.trans (by rw [← abs_neg (z i - y), neg_sub]; exact le_abs_self _)
    · have hj1 : j.val + 1 ≤ r.val := by omega
      have hge : b_val ≤ z i := by
        rw [← hr]; exact pairwise_le_get hpair_L hj1
      have hsub_y : g / (2 * (k : ℝ)) ≤ z i - y := by
        rw [hhalf]; dsimp [y]; linarith
      exact hsub_y.trans (le_abs_self _)

/-- Placement score table generated by a background table `base : Buyer → Title → ℝ` and `m` pairs
with difference scores `z : Fin m → Buyer → ℝ` placed at destinations `(site₁ s, site₂ s)` under
orientations `e : Fin m → Bool`. -/
def pairTable [DecidableEq Title] {m : ℕ}
    (base : Buyer → Title → ℝ) (z : Fin m → Buyer → ℝ)
    (site₁ site₂ : Fin m → Title) (e : Fin m → Bool)
    (i : Buyer) (l : Title) : ℝ :=
  base i l + ∑ s : Fin m,
    if e s then
      (if l = site₁ s then z s i else 0) - (if l = site₂ s then z s i else 0)
    else 0

/-- Physical placement score table when pair `s` has explicit arm valuations `valP s, valQ s`
(`e s = true` places `P_s` at `site₁ s` and `Q_s` at `site₂ s`; `e s = false` reverses them). -/
def physPairTable [DecidableEq Title] {m : ℕ}
    (base : Buyer → Title → ℝ) (valP valQ : Fin m → Buyer → ℝ)
    (site₁ site₂ : Fin m → Title) (e : Fin m → Bool)
    (i : Buyer) (l : Title) : ℝ :=
  base i l + ∑ s : Fin m,
    ((if l = site₁ s then (if e s then valP s i else valQ s i) else 0) +
     (if l = site₂ s then (if e s then valQ s i else valP s i) else 0))

/-- `physPairTable` equals `pairTable` on the `e = false` baseline table with `z = valP - valQ`. -/
lemma physPairTable_eq_pairTable [DecidableEq Title] {m : ℕ}
    (base : Buyer → Title → ℝ) (valP valQ : Fin m → Buyer → ℝ)
    (site₁ site₂ : Fin m → Title) (e : Fin m → Bool) :
    physPairTable base valP valQ site₁ site₂ e =
      pairTable
        (physPairTable base valP valQ site₁ site₂ (fun _ => false))
        (fun s i => valP s i - valQ s i) site₁ site₂ e := by
  funext i l
  unfold physPairTable pairTable
  simp only [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases e s <;> split_ifs <;> first | contradiction | ring

/-- Orientation fee `∑_s e_s (y_s - v_s)` subtracted during joint matching/orientation maximization
(p. 36, line 1914). Once `e` is fixed, this fee is constant across all matchings. -/
def orientationFee {m : ℕ} (y v : Fin m → ℝ) (e : Fin m → Bool) : ℝ :=
  ∑ s : Fin m, (if e s then (1 : ℝ) else 0) * (y s - v s)

/-- Effect of flipping a single pair `s` (`e' = Function.update e s (!e s)`) on `matchingScore`:
for any bijection `M : Buyer ≃ Title`, the matching score changes by
`± (z s (M.symm (site₁ s)) - z s (M.symm (site₂ s)))`. -/
lemma matchingScore_pairTable_flip [Fintype Buyer] [DecidableEq Title] {m : ℕ}
    (base : Buyer → Title → ℝ) (z : Fin m → Buyer → ℝ)
    (site₁ site₂ : Fin m → Title) (e : Fin m → Bool) (s : Fin m)
    (M : Buyer ≃ Title) :
    BipOpenGraph.matchingScore (pairTable base z site₁ site₂ (Function.update e s (!e s))) M -
      BipOpenGraph.matchingScore (pairTable base z site₁ site₂ e) M =
    (if e s then -1 else 1) * (z s (M.symm (site₁ s)) - z s (M.symm (site₂ s))) := by
  classical
  unfold BipOpenGraph.matchingScore pairTable
  rw [← Finset.sum_sub_distrib]
  have hpoint : ∀ i : Buyer,
      (base i (M i) + ∑ r : Fin m,
        if Function.update e s (!e s) r then
          (if M i = site₁ r then z r i else 0) - (if M i = site₂ r then z r i else 0)
        else 0) -
      (base i (M i) + ∑ r : Fin m,
        if e r then
          (if M i = site₁ r then z r i else 0) - (if M i = site₂ r then z r i else 0)
        else 0) =
      (if e s then -1 else 1) *
        ((if M i = site₁ s then z s i else 0) - (if M i = site₂ s then z s i else 0)) := by
    intro i
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single s]
    · simp only [Function.update_self]
      cases e s <;> simp
    · intro r _ hrs
      simp [Function.update_of_ne hrs]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  simp_rw [hpoint, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have hsum_site : ∀ l : Title,
      (∑ i : Buyer, if M i = l then z s i else 0) = z s (M.symm l) := by
    intro l
    rw [Finset.sum_eq_single (M.symm l)]
    · simp [M.apply_symm_apply]
    · intro i _ hne
      have hMl : M i ≠ l := fun h => hne (M.symm_apply_apply i ▸ congrArg M.symm h)
      simp [hMl]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum_site (site₁ s), hsum_site (site₂ s)]

/-- **Paying the losing bit** (Appendix C.1, p. 36, lines 1904–1925):
Jointly choosing a perfect matching `M ∈ G.perfectMatchings` and orientations `e : Fin m → Bool`
maximizing `matchingScore (pairTable base z front mate e) M - orientationFee y v e` ensures:
1. `M` attains `G.maxMatchingScore hM (pairTable base z front mate e)`.
2. Every front incidence `(i, front s) ∈ G.edges` with the losing bit
   (`decide (y s < z s i) ≠ e s`) has forcing loss at least `α - a` on the physical table
   `pairTable base z front mate e`.
3. When `a < α`, `M` survives the deletion of all edges of forcing loss at least `h` (for any
   `0 < h ≤ α - a`), and if every surviving title is monochromatic on some nonconstant buyer-bit
   vector, the surviving graph divides (`HasDivision`). -/
theorem exists_losingBit_orientation [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hM : G.perfectMatchings.Nonempty)
    {m : ℕ} (base : Buyer → Title → ℝ)
    (z : Fin m → Buyer → ℝ) (y v : Fin m → ℝ)
    (front mate : Fin m → Title)
    {α a : ℝ}
    (hGap : ∀ (s : Fin m) (i : Buyer), α ≤ |z s i - y s|)
    (hMate : ∀ (s : Fin m) (u : Buyer), u ∈ G.readers (mate s) → |z s u - v s| ≤ a) :
    ∃ (e : Fin m → Bool) (M : Buyer ≃ Title),
      M ∈ G.perfectMatchings ∧
      BipOpenGraph.matchingScore (pairTable base z front mate e) M =
        G.maxMatchingScore hM (pairTable base z front mate e) ∧
      (∀ (s : Fin m) (i : Buyer),
        (i, front s) ∈ G.edges →
        decide (y s < z s i) ≠ e s →
        G.HasForcingLossAtLeast hM (pairTable base z front mate e) (α - a) i (front s)) := by
  classical
  let adjScore (p : (Fin m → Bool) × (Buyer ≃ Title)) : ℝ :=
    BipOpenGraph.matchingScore (pairTable base z front mate p.1) p.2 - orientationFee y v p.1
  let domain : Finset ((Fin m → Bool) × (Buyer ≃ Title)) :=
    Finset.univ ×ˢ G.perfectMatchings
  have hdom_ne : domain.Nonempty := by
    obtain ⟨M₀, hM₀⟩ := hM
    exact ⟨(fun _ => false, M₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hM₀⟩⟩
  obtain ⟨⟨e_opt, M_opt⟩, hmem_opt, hmax_opt⟩ := Finset.exists_mem_eq_sup' hdom_ne adjScore
  have hM_opt : M_opt ∈ G.perfectMatchings := (Finset.mem_product.mp hmem_opt).2
  have hopt_ge : ∀ (e' : Fin m → Bool) (M' : Buyer ≃ Title),
      M' ∈ G.perfectMatchings → adjScore (e', M') ≤ adjScore (e_opt, M_opt) := by
    intro e' M' hM'
    rw [← hmax_opt]
    exact Finset.le_sup' adjScore (Finset.mem_product.mpr ⟨Finset.mem_univ e', hM'⟩)
  -- 1. For fixed `e_opt`, `M_opt` maximizes `matchingScore`.
  have hM_max : BipOpenGraph.matchingScore (pairTable base z front mate e_opt) M_opt =
      G.maxMatchingScore hM (pairTable base z front mate e_opt) := by
    apply le_antisymm
    · exact G.matchingScore_le_maxMatchingScore hM _ hM_opt
    · obtain ⟨M₁, hM₁_mem, hM₁_eq⟩ :=
        G.exists_max_matching hM (pairTable base z front mate e_opt)
      rw [← hM₁_eq]
      have hle := hopt_ge e_opt M₁ hM₁_mem
      dsimp [adjScore] at hle
      linarith
  refine ⟨e_opt, M_opt, hM_opt, hM_max, ?_⟩
  -- 2. Reversing `e_opt s` on any matching `M'` through `(i, front s)` gains at least `α - a`.
  intro s i _hil hbit M' hM'_through
  obtain ⟨hM'_mem, hM'_i⟩ := G.mem_matchingsThrough.mp hM'_through
  let e' : Fin m → Bool := Function.update e_opt s (!e_opt s)
  have hscore_diff := matchingScore_pairTable_flip base z front mate e_opt s M'
  have hfee_diff : orientationFee y v e' - orientationFee y v e_opt =
      (if e_opt s then -1 else 1) * (y s - v s) := by
    unfold orientationFee
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · simp only [e', Function.update_self]
      cases e_opt s <;> simp
    · intro r _ hrs
      simp [e', Function.update_of_ne hrs]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  have hsymm_front : M'.symm (front s) = i := by
    rw [← hM'_i, M'.symm_apply_apply]
  let u : Buyer := M'.symm (mate s)
  have hu_reader : u ∈ G.readers (mate s) := by
    rw [BipOpenGraph.mem_readers]
    have hM'_edges := G.mem_perfectMatchings.mp hM'_mem
    simpa [u, M'.apply_symm_apply] using hM'_edges u
  have hu_bound : |z s u - v s| ≤ a := hMate s u hu_reader
  have hi_gap : α ≤ |z s i - y s| := hGap s i
  have hadj_gain : α - a ≤ adjScore (e', M') - adjScore (e_opt, M') := by
    have hdiff_eq : adjScore (e', M') - adjScore (e_opt, M') =
        (if e_opt s then -1 else 1) * ((z s i - y s) - (z s u - v s)) := by
      dsimp [adjScore]
      have h1 : (BipOpenGraph.matchingScore (pairTable base z front mate e') M' - orientationFee y v e') -
          (BipOpenGraph.matchingScore (pairTable base z front mate e_opt) M' - orientationFee y v e_opt) =
          (BipOpenGraph.matchingScore (pairTable base z front mate e') M' -
            BipOpenGraph.matchingScore (pairTable base z front mate e_opt) M') -
          (orientationFee y v e' - orientationFee y v e_opt) := by ring
      rw [h1, hscore_diff, hfee_diff, hsymm_front]
      dsimp [u]
      ring
    rw [hdiff_eq]
    have habs_u := abs_le.mp hu_bound
    cases he : e_opt s
    · rw [he] at hbit
      have hgt : y s < z s i := of_decide_eq_true (by cases hd : decide (y s < z s i) <;> simp_all)
      have hzi : α ≤ z s i - y s := by
        rwa [abs_of_pos (sub_pos.mpr hgt)] at hi_gap
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      linarith [habs_u.2]
    · rw [he] at hbit
      have hle : z s i ≤ y s := not_lt.mp (of_decide_eq_false
        (by cases hd : decide (y s < z s i) <;> simp_all))
      have hzi : α ≤ y s - z s i := by
        have hnonpos : z s i - y s ≤ 0 := sub_nonpos.mpr hle
        rw [abs_of_nonpos hnonpos, neg_sub] at hi_gap
        exact hi_gap
      simp only [↓reduceIte, neg_one_mul]
      linarith [habs_u.1]
  have hopt_cmp : adjScore (e', M') ≤ adjScore (e_opt, M_opt) := hopt_ge e' M' hM'_mem
  dsimp [adjScore] at hadj_gain hopt_cmp
  rw [← hM_max]
  linarith

end LemmaC1

/-! ## Alternating Cycles, Orientation Averaging, Forcing Loss, and Pre-Subsidy Nomination -/

/-- An alternating cycle of `len ≥ 1` distinct buyers and `len` distinct titles in `G`:
`buyer 0 - title 0 - buyer 1 - title 1 - ... - buyer (len - 1) - title (len - 1) - buyer 0`. -/
structure AltCycle {Buyer Title : Type*} (G : BipOpenGraph Buyer Title) where
  len : ℕ
  hlen : 1 ≤ len
  buyer : Fin len → Buyer
  title : Fin len → Title
  buyer_injective : Function.Injective buyer
  title_injective : Function.Injective title
  mem_fwd : ∀ u : Fin len, (buyer u, title u) ∈ G.edges
  mem_bwd : ∀ u : Fin len, (buyer (BipOpenGraph.cyclicNextPerm hlen u), title u) ∈ G.edges

namespace AltCycle

variable {Buyer Title : Type*} {G : BipOpenGraph Buyer Title}

/-- Cyclic next index `(u + 1) mod C.len` on `C`. -/
def next (C : AltCycle G) : Equiv.Perm (Fin C.len) :=
  BipOpenGraph.cyclicNextPerm C.hlen

/-- Finset of all open edges traversed by `C`. -/
def edgeSet [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) :
    Finset (Buyer × Title) :=
  (Finset.univ.image (fun u : Fin C.len => (C.buyer u, C.title u))) ∪
  (Finset.univ.image (fun u : Fin C.len => (C.buyer (C.next u), C.title u)))

lemma edgeSet_subset [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) :
    C.edgeSet ⊆ G.edges := by
  intro e he
  rcases Finset.mem_union.mp he with hf | hb
  · rcases Finset.mem_image.mp hf with ⟨u, _, rfl⟩
    exact C.mem_fwd u
  · rcases Finset.mem_image.mp hb with ⟨u, _, rfl⟩
    exact C.mem_bwd u

lemma mem_edgeSet_fwd [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) (u : Fin C.len) :
    (C.buyer u, C.title u) ∈ C.edgeSet :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

lemma mem_edgeSet_bwd [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) (u : Fin C.len) :
    (C.buyer (C.next u), C.title u) ∈ C.edgeSet :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

lemma edgeSet_card_le [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) :
    C.edgeSet.card ≤ 2 * C.len := by
  unfold edgeSet
  calc ((Finset.univ.image (fun u : Fin C.len => (C.buyer u, C.title u))) ∪
        (Finset.univ.image (fun u : Fin C.len => (C.buyer (C.next u), C.title u)))).card
      ≤ (Finset.univ.image (fun u : Fin C.len => (C.buyer u, C.title u))).card +
        (Finset.univ.image (fun u : Fin C.len => (C.buyer (C.next u), C.title u))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin C.len)).card + (Finset.univ : Finset (Fin C.len)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * C.len := by simp [two_mul]

lemma edgeSet_card_eq [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G)
    (h2 : 2 ≤ C.len) :
    C.edgeSet.card = 2 * C.len := by
  unfold edgeSet
  have hinj_fwd : Function.Injective (fun u : Fin C.len => (C.buyer u, C.title u)) :=
    fun u₁ u₂ h => C.title_injective (Prod.mk.inj h).2
  have hinj_bwd : Function.Injective (fun u : Fin C.len => (C.buyer (C.next u), C.title u)) :=
    fun u₁ u₂ h => C.title_injective (Prod.mk.inj h).2
  have hdisj : Disjoint
      (Finset.univ.image (fun u : Fin C.len => (C.buyer u, C.title u)))
      (Finset.univ.image (fun u : Fin C.len => (C.buyer (C.next u), C.title u))) := by
    rw [Finset.disjoint_left]
    intro e hf hb
    rcases Finset.mem_image.mp hf with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨u₂, _, heq⟩
    have hu : u₂ = u₁ := C.title_injective (Prod.mk.inj heq).2
    subst hu
    have hbu : C.next u₂ = u₂ := C.buyer_injective (Prod.mk.inj heq).1
    have hval : (u₂.val + 1) % C.len = u₂.val := congrArg Fin.val hbu
    by_cases hlt : u₂.val + 1 < C.len
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq_len : u₂.val + 1 = C.len := by omega
      rw [heq_len, Nat.mod_self] at hval; omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj_fwd,
    Finset.card_image_of_injective _ hinj_bwd]
  simp [two_mul]

lemma len_le_card_buyer [Fintype Buyer] (C : AltCycle G) :
    C.len ≤ Fintype.card Buyer := by
  simpa using Fintype.card_le_of_injective C.buyer C.buyer_injective

lemma len_le_card_title [Fintype Title] (C : AltCycle G) :
    C.len ≤ Fintype.card Title := by
  simpa using Fintype.card_le_of_injective C.title C.title_injective

/-- Alternating sum of scores `∑_u (A (buyer u) (title u) - A (buyer (next u)) (title u))` around
cycle `C` (p. 36, lines 1927–1931). -/
def altSum (C : AltCycle G) (A : Buyer → Title → ℝ) : ℝ :=
  ∑ u : Fin C.len, (A (C.buyer u) (C.title u) - A (C.buyer (C.next u)) (C.title u))

/-- Adding arbitrary row constants `row : Buyer → ℝ` and column constants `col : Title → ℝ` leaves
`C.altSum` unchanged (p. 36, line 1930; p. 46, lines 2421–2422). -/
lemma altSum_add_row_col (C : AltCycle G) (A : Buyer → Title → ℝ)
    (row : Buyer → ℝ) (col : Title → ℝ) :
    C.altSum (fun i l => A i l + row i + col l) = C.altSum A := by
  unfold altSum
  have hpoint : ∀ u : Fin C.len,
      (A (C.buyer u) (C.title u) + row (C.buyer u) + col (C.title u)) -
        (A (C.buyer (C.next u)) (C.title u) + row (C.buyer (C.next u)) + col (C.title u)) =
      (A (C.buyer u) (C.title u) - A (C.buyer (C.next u)) (C.title u)) +
        (row (C.buyer u) - row (C.buyer (C.next u))) := by
    intro u; ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hrow : (∑ u : Fin C.len, row (C.buyer (C.next u))) =
      ∑ u : Fin C.len, row (C.buyer u) :=
    Equiv.sum_comp C.next (fun u => row (C.buyer u))
  rw [hrow, sub_self, add_zero]

/-- Replacing entries of `A` by supporting slacks `supportSlack A M p` changes only the sign of
`C.altSum` (p. 36, lines 1932–1933). -/
lemma altSum_supportSlack (C : AltCycle G) (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (p : Title → ℝ) :
    C.altSum (BipOpenGraph.supportSlack A M p) = - C.altSum A := by
  have heq : BipOpenGraph.supportSlack A M p =
      fun i l => (- A i l) + (A i (M i) + p (M i)) + (- p l) := by
    funext i l
    unfold BipOpenGraph.supportSlack
    ring
  rw [heq, C.altSum_add_row_col (fun i l => - A i l)]
  unfold altSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- **Cycle orientation averaging** (p. 36, lines 1927–1930):
if flipping orientation `s` (with all other orientations fixed) changes `(C s).altSum` by at least
`g` in magnitude, then averaging over `{0, 1}^c` (`Fin c → Bool`) yields an orientation
`e : Fin c → Bool` under which at least `(c + 1) / 2` cycles satisfy
`g / 2 ≤ |(C s).altSum (table e)|`. -/
theorem exists_orientation_half_cycles_pass {c : ℕ}
    (C : Fin c → AltCycle G)
    (table : (Fin c → Bool) → Buyer → Title → ℝ)
    {g : ℝ}
    (hFlip : ∀ (s : Fin c) (e : Fin c → Bool),
      g ≤ |(C s).altSum (table (Function.update e s (!e s))) - (C s).altSum (table e)|) :
    ∃ e : Fin c → Bool,
      c ≤ 2 * ((Finset.univ : Finset (Fin c)).filter
        (fun s => g / 2 ≤ |(C s).altSum (table e)|)).card ∧
      (c + 1) / 2 ≤ ((Finset.univ : Finset (Fin c)).filter
        (fun s => g / 2 ≤ |(C s).altSum (table e)|)).card := by
  classical
  let pass (e : Fin c → Bool) (s : Fin c) : Prop :=
    g / 2 ≤ |(C s).altSum (table e)|
  let flipPerm (s : Fin c) : Equiv.Perm (Fin c → Bool) :=
    { toFun := fun e => Function.update e s (!e s)
      invFun := fun e => Function.update e s (!e s)
      left_inv := fun e => by
        funext r
        by_cases hr : r = s
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      right_inv := fun e => by
        funext r
        by_cases hr : r = s
        · subst hr; simp
        · simp [Function.update_of_ne hr] }
  have hpair_one : ∀ (s : Fin c) (e : Fin c → Bool),
      1 ≤ (if pass e s then (1 : ℕ) else 0) +
          (if pass (flipPerm s e) s then (1 : ℕ) else 0) := by
    intro s e
    have htri : g ≤ |(C s).altSum (table (flipPerm s e))| + |(C s).altSum (table e)| := by
      have h1 := hFlip s e
      have h2 := abs_sub ((C s).altSum (table (flipPerm s e))) ((C s).altSum (table e))
      exact h1.trans h2
    have hor : pass e s ∨ pass (flipPerm s e) s := by
      by_contra hneither
      push Not at hneither
      have hlt1 : |(C s).altSum (table e)| < g / 2 := not_le.mp hneither.1
      have hlt2 : |(C s).altSum (table (flipPerm s e))| < g / 2 := not_le.mp hneither.2
      linarith
    rcases hor with h1 | h2
    · simp [h1]
    · simp [h2]
  have hper_s : ∀ s : Fin c,
      Fintype.card (Fin c → Bool) ≤
        2 * ∑ e : Fin c → Bool, (if pass e s then (1 : ℕ) else 0) := by
    intro s
    have hinv : (∑ e : Fin c → Bool, if pass (flipPerm s e) s then (1 : ℕ) else 0) =
        ∑ e : Fin c → Bool, if pass e s then (1 : ℕ) else 0 :=
      Equiv.sum_comp (flipPerm s) (fun e => if pass e s then (1 : ℕ) else 0)
    calc Fintype.card (Fin c → Bool)
        = ∑ _e : Fin c → Bool, (1 : ℕ) := by simp
      _ ≤ ∑ e : Fin c → Bool,
            ((if pass e s then (1 : ℕ) else 0) +
             (if pass (flipPerm s e) s then (1 : ℕ) else 0)) :=
          Finset.sum_le_sum fun e _ => hpair_one s e
      _ = (∑ e : Fin c → Bool, if pass e s then (1 : ℕ) else 0) +
          (∑ e : Fin c → Bool, if pass (flipPerm s e) s then (1 : ℕ) else 0) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ e : Fin c → Bool, if pass e s then (1 : ℕ) else 0 := by
          rw [hinv, two_mul]
  have htotal :
      c * Fintype.card (Fin c → Bool) ≤
        ∑ e : Fin c → Bool,
          2 * ((Finset.univ : Finset (Fin c)).filter (pass e)).card := by
    calc c * Fintype.card (Fin c → Bool)
        = ∑ _s : Fin c, Fintype.card (Fin c → Bool) := by simp
      _ ≤ ∑ s : Fin c, 2 * ∑ e : Fin c → Bool, (if pass e s then (1 : ℕ) else 0) :=
          Finset.sum_le_sum fun s _ => hper_s s
      _ = ∑ s : Fin c, ∑ e : Fin c → Bool, 2 * (if pass e s then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      _ = ∑ e : Fin c → Bool, ∑ s : Fin c, 2 * (if pass e s then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = ∑ e : Fin c → Bool,
            2 * ((Finset.univ : Finset (Fin c)).filter (pass e)).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum, Finset.card_filter]
  have hne_bool : (Finset.univ : Finset (Fin c → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨e_max, _, he_max⟩ := Finset.exists_mem_eq_sup' hne_bool
    (fun e => ((Finset.univ : Finset (Fin c)).filter (pass e)).card)
  have hle_max : ∀ e : Fin c → Bool,
      2 * ((Finset.univ : Finset (Fin c)).filter (pass e)).card ≤
        2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card := by
    intro e
    apply Nat.mul_le_mul_left
    rw [← he_max]
    exact Finset.le_sup' (fun e' => ((Finset.univ : Finset (Fin c)).filter (pass e')).card)
      (Finset.mem_univ e)
  have hsum_le :
      (∑ e : Fin c → Bool, 2 * ((Finset.univ : Finset (Fin c)).filter (pass e)).card) ≤
        Fintype.card (Fin c → Bool) *
          (2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card) := by
    calc (∑ e : Fin c → Bool, 2 * ((Finset.univ : Finset (Fin c)).filter (pass e)).card)
        ≤ ∑ _e : Fin c → Bool,
            2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card :=
          Finset.sum_le_sum fun e _ => hle_max e
      _ = Fintype.card (Fin c → Bool) *
            (2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card) := by simp
  have hcard_pos : 0 < Fintype.card (Fin c → Bool) :=
    @Fintype.card_pos _ _ ⟨fun _ => false⟩
  have hmul : c * Fintype.card (Fin c → Bool) ≤
      (2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card) *
        Fintype.card (Fin c → Bool) := by
    rw [mul_comm (2 * _) _]
    exact htotal.trans hsum_le
  have hc_le : c ≤ 2 * ((Finset.univ : Finset (Fin c)).filter (pass e_max)).card :=
    Nat.le_of_mul_le_mul_right hmul hcard_pos
  dsimp [pass] at hc_le
  exact ⟨e_max, hc_le, by omega⟩

/-- **Forcing loss on a passing cycle (with explicit supporting subsidies)** (p. 36, lines
1932–1934): if `g / 2 ≤ |C.altSum A|` (`g > 0`, `C.len ≤ k`), and `M` is a maximum-score perfect
matching supported by `p`, then some edge `(i, l) ∈ C.edgeSet` has supporting slack — and hence
forcing loss — at least `g / (4 * k)`. -/
theorem exists_edge_supportSlack_ge_of_passing [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (C : AltCycle G) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M : Buyer ≃ Title} {p : Title → ℝ}
    (hM_max : BipOpenGraph.matchingScore A M = G.maxMatchingScore hM A)
    (hsupp : G.IsSupportingSubsidy A M p)
    {g : ℝ} (hg : 0 < g) {k : ℕ} (hk : C.len ≤ k)
    (hpass : g / 2 ≤ |C.altSum A|) :
    ∃ e ∈ C.edgeSet,
      g / (4 * (k : ℝ)) ≤ BipOpenGraph.supportSlack A M p e.1 e.2 ∧
      G.HasForcingLossAtLeast hM A (g / (4 * (k : ℝ))) e.1 e.2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have := C.hlen; exact_mod_cast (by omega : 0 < k)
  let S := BipOpenGraph.supportSlack A M p
  suffices hex : ∃ e ∈ C.edgeSet, g / (4 * (k : ℝ)) ≤ S e.1 e.2 by
    rcases hex with ⟨e, he, hsl⟩
    exact ⟨e, he, hsl, G.hasForcingLossAtLeast_of_supportSlack hM A hM_max hsupp hsl⟩
  by_contra hnot
  push Not at hnot
  have hnonneg : ∀ e ∈ C.edgeSet, 0 ≤ S e.1 e.2 := by
    intro e he
    have hedge : e ∈ G.edges := C.edgeSet_subset he
    have hle := hsupp.2 e.1 e.2 hedge
    dsimp [S, BipOpenGraph.supportSlack]
    linarith
  have hterm_lt : ∀ u : Fin C.len,
      |S (C.buyer u) (C.title u) - S (C.buyer (C.next u)) (C.title u)| <
        g / (2 * (k : ℝ)) := by
    intro u
    have hf_mem := C.mem_edgeSet_fwd u
    have hb_mem := C.mem_edgeSet_bwd u
    have hf0 := hnonneg _ hf_mem
    have hb0 := hnonneg _ hb_mem
    have hf1 := hnot _ hf_mem
    have hb1 := hnot _ hb_mem
    have htwo : g / (2 * (k : ℝ)) = g / (4 * (k : ℝ)) + g / (4 * (k : ℝ)) := by ring
    rw [abs_lt]
    constructor <;> linarith
  have hne_fin : (Finset.univ : Finset (Fin C.len)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one C.hlen⟩, Finset.mem_univ _⟩
  have hsum_lt :
      |C.altSum S| < g / 2 := by
    calc |C.altSum S|
        ≤ ∑ u : Fin C.len,
            |S (C.buyer u) (C.title u) - S (C.buyer (C.next u)) (C.title u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _u : Fin C.len, (g / (2 * (k : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne_fin fun u _ => hterm_lt u
      _ = (C.len : ℝ) * (g / (2 * (k : ℝ))) := by simp
      _ ≤ (k : ℝ) * (g / (2 * (k : ℝ))) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hk
          · positivity
      _ = g / 2 := by
          field_simp [ne_of_gt hk_pos]
  have habs_eq : |C.altSum S| = |C.altSum A| := by
    rw [C.altSum_supportSlack A M p, abs_neg]
  linarith

/-- **Forcing loss on a passing cycle (subsidy-free form)** (p. 36, lines 1932–1934):
for any table `A` on `G` with `hM : G.perfectMatchings.Nonempty`, if `g / 2 ≤ |C.altSum A|`
(`g > 0`, `C.len ≤ k`), then some edge `(i, l) ∈ C.edgeSet` has forcing loss at least
`g / (4 * k)`. -/
theorem exists_edge_forcingLoss_ge_of_passing [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (C : AltCycle G) (hM : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ)
    {g : ℝ} (hg : 0 < g) {k : ℕ} (hk : C.len ≤ k)
    (hpass : g / 2 ≤ |C.altSum A|) :
    ∃ e ∈ C.edgeSet, G.HasForcingLossAtLeast hM A (g / (4 * (k : ℝ))) e.1 e.2 := by
  obtain ⟨M, hM_mem, hM_max⟩ := G.exists_max_matching hM A
  obtain ⟨p, hsupp⟩ := G.exists_supportingSubsidy_of_maxMatching hM A hM_mem hM_max
  obtain ⟨e, he, _, hfl⟩ :=
    C.exists_edge_supportSlack_ge_of_passing hM A hM_max hsupp hg hk hpass
  exact ⟨e, he, hfl⟩

/-- **Pre-subsidy nomination on a passing cycle** (p. 36, lines 1934–1938; p. 46, lines 2422–2424):
if `g / 2 ≤ |C.altSum A|` (`g > 0`, `C.len ≤ k`) and matching `M` has row shortfall at most
`err ≤ g / (16 * k)` in every row, then some open edge `(i, l) ∈ C.edgeSet` trails `i`'s matched
title by at least `g / (8 * k)` (`g / (8 * k) ≤ A i (M i) - A i l`). -/
theorem exists_edge_nomination_of_passing [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (C : AltCycle G) (A : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    {g err : ℝ} (hg : 0 < g) {k : ℕ} (hk : C.len ≤ k)
    (hShortfall : ∀ i : Buyer, G.rowShortfall A M i ≤ err)
    (herr : err ≤ g / (16 * (k : ℝ)))
    (hpass : g / 2 ≤ |C.altSum A|) :
    ∃ e ∈ C.edgeSet, g / (8 * (k : ℝ)) ≤ A e.1 (M e.1) - A e.1 e.2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have := C.hlen; exact_mod_cast (by omega : 0 < k)
  by_contra hnot
  push Not at hnot
  let B : Buyer → Title → ℝ := fun i l => A i l - A i (M i)
  have halt_eq : C.altSum B = C.altSum A := by
    have hfun : B = fun i l => A i l + (- A i (M i)) + 0 := by
      funext i l; dsimp [B]; ring
    rw [hfun]
    exact C.altSum_add_row_col A (fun i => - A i (M i)) (fun _ => 0)
  have hB_upper : ∀ e ∈ C.edgeSet, B e.1 e.2 ≤ err := by
    intro e he
    exact (G.sub_le_rowShortfall A M (C.edgeSet_subset he)).trans (hShortfall e.1)
  have hB_lower : ∀ e ∈ C.edgeSet, - (g / (8 * (k : ℝ))) < B e.1 e.2 := by
    intro e he
    have hlt := hnot e he
    dsimp [B]
    linarith
  have hterm_lt : ∀ u : Fin C.len,
      |B (C.buyer u) (C.title u) - B (C.buyer (C.next u)) (C.title u)| <
        g / (8 * (k : ℝ)) + err := by
    intro u
    have hf_mem := C.mem_edgeSet_fwd u
    have hb_mem := C.mem_edgeSet_bwd u
    have hfu := hB_upper _ hf_mem
    have hbu := hB_upper _ hb_mem
    have hfl := hB_lower _ hf_mem
    have hbl := hB_lower _ hb_mem
    rw [abs_lt]
    constructor <;> linarith
  have hne_fin : (Finset.univ : Finset (Fin C.len)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one C.hlen⟩, Finset.mem_univ _⟩
  have hsum_lt : |C.altSum B| < g / 2 := by
    calc |C.altSum B|
        ≤ ∑ u : Fin C.len,
            |B (C.buyer u) (C.title u) - B (C.buyer (C.next u)) (C.title u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _u : Fin C.len, (g / (8 * (k : ℝ)) + err) :=
          Finset.sum_lt_sum_of_nonempty hne_fin fun u _ => hterm_lt u
      _ = (C.len : ℝ) * (g / (8 * (k : ℝ)) + err) := by simp; ring
      _ ≤ (C.len : ℝ) * (g / (8 * (k : ℝ)) + g / (16 * (k : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * (g / (8 * (k : ℝ)) + g / (16 * (k : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = 3 * g / 16 := by
          field_simp [ne_of_gt hk_pos]
          ring
      _ < g / 2 := by linarith
  rw [halt_eq] at hsum_lt
  linarith

/-- Edge-disjoint cycles nominating one edge each produce pairwise distinct open edges
(p. 36, lines 1937–1938: "Different passing cycles always give different incidences"). -/
lemma distinct_nominated_edges [DecidableEq Buyer] [DecidableEq Title] {c : ℕ}
    (C : Fin c → AltCycle G)
    (hDisj : Pairwise (fun s₁ s₂ : Fin c => Disjoint (C s₁).edgeSet (C s₂).edgeSet))
    (S : Finset (Fin c))
    (P : Buyer × Title → Prop)
    (hNom : ∀ s ∈ S, ∃ e ∈ (C s).edgeSet, P e) :
    ∃ E : Finset (Buyer × Title),
      E ⊆ G.edges ∧
      S.card = E.card ∧
      ∀ e ∈ E, P e := by
  classical
  let pick : { s : Fin c // s ∈ S } → Buyer × Title :=
    fun s => Classical.choose (hNom s.1 s.2)
  have hpick_spec : ∀ s : { s : Fin c // s ∈ S },
      pick s ∈ (C s.1).edgeSet ∧ P (pick s) :=
    fun s => Classical.choose_spec (hNom s.1 s.2)
  have hinj : Function.Injective pick := by
    intro s₁ s₂ heq
    by_contra hne
    have hne_val : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    have hm₁ := (hpick_spec s₁).1
    have hm₂ := (hpick_spec s₂).1
    rw [← heq] at hm₂
    exact Finset.disjoint_left.mp (hDisj hne_val) hm₁ hm₂
  refine ⟨S.attach.image pick, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact (C s.1).edgeSet_subset (hpick_spec s).1
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  · intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact (hpick_spec s).2

end AltCycle

/-! ## Appendix E.1: Packing Cycles Through Designated Titles (Lemma E.1) -/

section LemmaE1

/-! ### Simple Paths, Leaf-Attachment Spanning Trees, and Forest Terminal Pairing -/

/-- Consecutive vertices in `L` satisfy `adj`. -/
def isAdjChain {V : Type*} (adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => adj a b ∧ isAdjChain adj (b :: rest)

/-- Set of undirected edges `s(a, b)` traversed by consecutive vertices of `L`. -/
def pathEdges {V : Type*} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert s(a, b) (pathEdges (b :: rest))

private lemma mem_list_of_mem_pathEdges {V : Type*} [DecidableEq V] :
    ∀ {L : List V} {e : Sym2 V} {x : V}, e ∈ pathEdges L → x ∈ e → x ∈ L
  | [], _, _, he, _ => by simp [pathEdges] at he
  | [_], _, _, he, _ => by simp [pathEdges] at he
  | a :: b :: rest, e, x, he, hxe => by
      simp only [pathEdges, Finset.mem_insert] at he
      rcases he with rfl | hrest
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_list_of_mem_pathEdges hrest hxe)

private lemma isAdjChain_append_pair {V : Type*} {adj : V → V → Prop} :
    ∀ (L : List V) {b a : V}, isAdjChain adj (L ++ [b]) → adj b a → isAdjChain adj (L ++ [b, a])
  | [], _, _, _, hba => ⟨hba, trivial⟩
  | [_], _, _, hxb, hba => ⟨hxb.1, hba, trivial⟩
  | _ :: y :: rest, _, _, hchain, hba =>
      ⟨hchain.1, isAdjChain_append_pair (y :: rest) hchain.2 hba⟩

private lemma isAdjChain_reverse {V : Type*} {adj : V → V → Prop}
    (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    ∀ {L : List V}, isAdjChain adj L → isAdjChain adj L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => by
      have ih := isAdjChain_reverse hsym hrest
      simp only [List.reverse_cons, List.append_assoc] at ih ⊢
      exact isAdjChain_append_pair rest.reverse ih (hsym hab)

private lemma pathEdges_append_pair {V : Type*} [DecidableEq V] :
    ∀ (L : List V) (b a : V),
      pathEdges (L ++ [b, a]) = insert s(b, a) (pathEdges (L ++ [b]))
  | [], b, a => by simp [pathEdges]
  | [x], b, a => by
      simp only [List.cons_append, List.nil_append, pathEdges]
      ext e
      simp [or_comm]
  | x :: y :: rest, b, a => by
      have ih := pathEdges_append_pair (y :: rest) b a
      simp only [List.cons_append] at ih
      simp only [List.cons_append, pathEdges, ih]
      ext e
      simp [or_left_comm]

private lemma pathEdges_reverse {V : Type*} [DecidableEq V] :
    ∀ (L : List V), pathEdges L.reverse = pathEdges L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      have ih := pathEdges_reverse (b :: rest)
      simp only [List.reverse_cons, List.append_assoc] at ih ⊢
      change pathEdges (rest.reverse ++ [b, a]) = insert s(a, b) (pathEdges (b :: rest))
      rw [pathEdges_append_pair rest.reverse b a, ih, Sym2.eq_swap]

/-- A vertex-simple (`Nodup`) nonempty path with respect to `adj`. -/
structure SimplePath {V : Type*} [DecidableEq V] (adj : V → V → Prop) where
  verts : List V
  hne : verts ≠ []
  nodup : verts.Nodup
  chain : isAdjChain adj verts

namespace SimplePath

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop}

def start (P : SimplePath adj) : V := P.verts.head P.hne

def finish (P : SimplePath adj) : V := P.verts.getLast P.hne

def edges (P : SimplePath adj) : Finset (Sym2 V) := pathEdges P.verts

/-- Reverse a `SimplePath` under a symmetric adjacency relation, swapping `start` and `finish`
while preserving `edges` and vertex membership. -/
def reverse (P : SimplePath adj) (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) : SimplePath adj where
  verts := P.verts.reverse
  hne := List.reverse_ne_nil_iff.mpr P.hne
  nodup := List.nodup_reverse.mpr P.nodup
  chain := isAdjChain_reverse hsym P.chain

@[simp]
lemma reverse_start (P : SimplePath adj) (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    (P.reverse hsym).start = P.finish := by
  dsimp [reverse, start, finish]
  exact List.head_reverse (List.reverse_ne_nil_iff.mpr P.hne)

@[simp]
lemma reverse_finish (P : SimplePath adj) (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    (P.reverse hsym).finish = P.start := by
  dsimp [reverse, start, finish]
  exact List.getLast_reverse (List.reverse_ne_nil_iff.mpr P.hne)

@[simp]
lemma reverse_edges (P : SimplePath adj) (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    (P.reverse hsym).edges = P.edges :=
  pathEdges_reverse P.verts

@[simp]
lemma mem_reverse_verts (P : SimplePath adj) (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) {x : V} :
    x ∈ (P.reverse hsym).verts ↔ x ∈ P.verts :=
  List.mem_reverse

/-- Prepend a fresh vertex `v ∉ P.verts` with `adj v P.start` to `P`. -/
def cons (P : SimplePath adj) (v : V) (hv : v ∉ P.verts) (hadj : adj v P.start) :
    SimplePath adj where
  verts := v :: P.verts
  hne := List.cons_ne_nil _ _
  nodup := List.nodup_cons.mpr ⟨hv, P.nodup⟩
  chain := by
    rcases hp : P.verts with _ | ⟨u, rest⟩
    · exact False.elim (P.hne hp)
    · have hst : P.start = u := by dsimp [start]; simp [hp]
      rw [hst] at hadj
      have hch : isAdjChain adj (u :: rest) := hp ▸ P.chain
      exact ⟨hadj, hch⟩

@[simp]
lemma cons_start (P : SimplePath adj) (v : V) (hv : v ∉ P.verts) (hadj : adj v P.start) :
    (P.cons v hv hadj).start = v := rfl

@[simp]
lemma cons_finish (P : SimplePath adj) (v : V) (hv : v ∉ P.verts) (hadj : adj v P.start) :
    (P.cons v hv hadj).finish = P.finish := by
  dsimp [cons, finish]
  exact List.getLast_cons P.hne

lemma cons_edges (P : SimplePath adj) (v : V) (hv : v ∉ P.verts) (hadj : adj v P.start) :
    (P.cons v hv hadj).edges = insert s(v, P.start) P.edges := by
  rcases P with ⟨_ | ⟨u, rest⟩, hne, hnd, hch⟩
  · exact False.elim (hne rfl)
  · simp [cons, edges, start, pathEdges]

end SimplePath

/-- A tree on `S : Finset V` built inductively from a single root by repeatedly attaching a fresh
leaf `v ∉ S` to an existing vertex `u ∈ S` with `adj u v`. -/
inductive LeafTree {V : Type*} [DecidableEq V] (adj : V → V → Prop) : Finset V → Type _
  | single (r : V) : LeafTree adj {r}
  | attach {S : Finset V} (T : LeafTree adj S) (u v : V)
      (hu : u ∈ S) (hv : v ∉ S) (hadj : adj u v) : LeafTree adj (insert v S)

namespace LeafTree

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop}

/-- Undirected edges of a `LeafTree`. -/
def treeEdges : {S : Finset V} → LeafTree adj S → Finset (Sym2 V)
  | _, single _ => ∅
  | _, attach T u v _ _ _ => insert s(u, v) T.treeEdges

lemma mem_verts_of_mem_treeEdges :
    ∀ {S : Finset V} (T : LeafTree adj S) {e : Sym2 V} {x : V},
      e ∈ T.treeEdges → x ∈ e → x ∈ S
  | _, single _, _, _, he, _ => by simp [treeEdges] at he
  | _, attach (S := S') T u v hu _ _, e, x, he, hxe => by
      simp only [treeEdges, Finset.mem_insert] at he
      rcases he with rfl | hrest
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact Finset.mem_insert_of_mem hu
        · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (T.mem_verts_of_mem_treeEdges hrest hxe)

lemma not_mem_treeEdges_of_not_mem {S : Finset V} (T : LeafTree adj S)
    {u v : V} (hv : v ∉ S) :
    s(u, v) ∉ T.treeEdges := by
  intro hmem
  exact hv (T.mem_verts_of_mem_treeEdges hmem (Sym2.mem_mk_right u v))

lemma card_treeEdges_add_one :
    ∀ {S : Finset V} (T : LeafTree adj S), T.treeEdges.card + 1 = S.card
  | _, single _ => by simp [treeEdges]
  | _, attach T u v _ hv _ => by
      have hnot : s(u, v) ∉ T.treeEdges := T.not_mem_treeEdges_of_not_mem hv
      dsimp [treeEdges]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hv,
        T.card_treeEdges_add_one]

/-- Every connected component inside an `adj`-closed finite set `U : Finset V` admits a spanning
`LeafTree`. -/
lemma exists_spanning {U : Finset V}
    (hClosed : ∀ ⦃x y : V⦄, adj x y → x ∈ U → y ∈ U)
    {root : V} (hroot : root ∈ U) [DecidablePred (Relation.ReflTransGen adj root)] :
    Nonempty (LeafTree adj (U.filter (Relation.ReflTransGen adj root))) := by
  let comp := U.filter (Relation.ReflTransGen adj root)
  have hroot_comp : root ∈ comp :=
    Finset.mem_filter.mpr ⟨hroot, Relation.ReflTransGen.refl⟩
  have hcross : ∀ {S : Finset V} {a b : V},
      Relation.ReflTransGen adj a b → a ∈ S → b ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, adj u v := by
    intro S a b hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro ha hna
        exact False.elim (hna ha)
    | @head x y hxy _ ih =>
        intro hx hnb
        by_cases hy : y ∈ S
        · exact ih hy hnb
        · exact ⟨x, hx, y, hy, hxy⟩
  have hgrow' : ∀ (n : ℕ) {S : Finset V},
      root ∈ S → S ⊆ comp → (comp \ S).card ≤ n → Nonempty (LeafTree adj S) →
      Nonempty (LeafTree adj comp) := by
    intro n
    induction n with
    | zero =>
        intro S _ hsub hcard ⟨T⟩
        have hdiff_empty : comp \ S = ∅ := Finset.card_eq_zero.mp (by omega)
        have heq : S = comp := by
          apply Finset.Subset.antisymm hsub
          intro x hx
          by_contra hxS
          have hmem : x ∈ comp \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hdiff_empty] at hmem
          exact Finset.notMem_empty x hmem
        subst heq
        exact ⟨T⟩
    | succ n ih =>
        intro S hrootS hsub hcard ⟨T⟩
        by_cases hne : (comp \ S).Nonempty
        · obtain ⟨w, hw⟩ := hne
          obtain ⟨hw_comp, hw_notS⟩ := Finset.mem_sdiff.mp hw
          have hw_reach : Relation.ReflTransGen adj root w := (Finset.mem_filter.mp hw_comp).2
          obtain ⟨u, huS, v, hv_notS, huv⟩ := hcross hw_reach hrootS hw_notS
          have hu_comp : u ∈ comp := hsub huS
          obtain ⟨hu_U, hu_reach⟩ := Finset.mem_filter.mp hu_comp
          have hv_comp : v ∈ comp :=
            Finset.mem_filter.mpr ⟨hClosed huv hu_U, Relation.ReflTransGen.tail hu_reach huv⟩
          have hsub' : insert v S ⊆ comp := Finset.insert_subset_iff.mpr ⟨hv_comp, hsub⟩
          have hsdiff_eq : comp \ insert v S = (comp \ S).erase v := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          have hv_sdiff : v ∈ comp \ S := Finset.mem_sdiff.mpr ⟨hv_comp, hv_notS⟩
          have hcard' : (comp \ insert v S).card ≤ n := by
            rw [hsdiff_eq]
            have h1 := Finset.card_erase_add_one hv_sdiff
            omega
          exact ih (Finset.mem_insert_of_mem hrootS) hsub' hcard' ⟨T.attach u v huS hv_notS huv⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ih hrootS hsub (by simp [hne]) ⟨T⟩
  exact hgrow' (comp \ {root}).card (Finset.mem_singleton_self root)
    (Finset.singleton_subset_iff.mpr hroot_comp) le_rfl ⟨LeafTree.single root⟩

/-- **Spanning-tree terminal pairing** (Appendix E.1, p. 45, lines 2408–2410):
given any `LeafTree adj S` (`adj` symmetric) and an even subset `Terms ⊆ S` (`Terms.card = 2 * k`),
`Terms` can be partitioned into `k` pairs connected by pairwise edge-disjoint vertex-simple paths
in `T`. -/
lemma pairTerminals (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    ∀ {S : Finset V} (T : LeafTree adj S) {Terms : Finset V} {k : ℕ},
      Terms ⊆ S → Terms.card = 2 * k →
      ∃ paths : Fin k → SimplePath adj,
        (∀ q : Fin k, ∀ x ∈ (paths q).verts, x ∈ S) ∧
        (∀ q : Fin k, (paths q).edges ⊆ T.treeEdges) ∧
        Pairwise (fun q₁ q₂ : Fin k => Disjoint (paths q₁).edges (paths q₂).edges) ∧
        (∀ p : Fin k × Bool,
          (if p.2 then (paths p.1).finish else (paths p.1).start) ∈ Terms) ∧
        Function.Injective
          (fun p : Fin k × Bool => if p.2 then (paths p.1).finish else (paths p.1).start)
  | _, single _, Terms, k, hSub, hCard => by
      have hle : Terms.card ≤ 1 :=
        (Finset.card_le_card hSub).trans (by simp)
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨Fin.elim0, fun q => Fin.elim0 q, fun q => Fin.elim0 q,
        fun q₁ => Fin.elim0 q₁, fun p => Fin.elim0 p.1, fun p₁ => Fin.elim0 p₁.1⟩
  | _, attach (S := S') T u v hu hv hadj, Terms, k, hSub, hCard => by
      by_cases hvT : v ∈ Terms
      · by_cases huT : u ∈ Terms
        · -- Case 2: Both leaf `v` and parent `u` are terminals; pair `v` with `u` directly.
          have hvu : v ≠ u := fun h => hv (h ▸ hu)
          have hu_erase : u ∈ Terms.erase v :=
            Finset.mem_erase.mpr ⟨hvu.symm, huT⟩
          have htwo : 2 ≤ Terms.card := by
            have h1 := Finset.card_erase_add_one hvT
            have h2 := Finset.card_erase_add_one hu_erase
            omega
          have hk_pos : 1 ≤ k := by omega
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
          let Terms' : Finset V := (Terms.erase v).erase u
          have hSub' : Terms' ⊆ S' := by
            intro x hx
            simp only [Terms', Finset.mem_erase] at hx
            rcases Finset.mem_insert.mp (hSub hx.2.2) with rfl | hxS'
            · exact False.elim (hx.2.1 rfl)
            · exact hxS'
          have hCard' : Terms'.card = 2 * k' := by
            have h1 := Finset.card_erase_add_one hvT
            have h2 := Finset.card_erase_add_one hu_erase
            dsimp [Terms']
            omega
          obtain ⟨paths', hverts', hedges', hdisj', hend_mem', hend_inj'⟩ :=
            T.pairTerminals hsym hSub' hCard'
          let P₀ : SimplePath adj :=
            { verts := [v, u]
              hne := List.cons_ne_nil _ _
              nodup := by simp [hvu]
              chain := ⟨hsym hadj, trivial⟩ }
          let paths : Fin (k' + 1) → SimplePath adj :=
            Fin.cases P₀ paths'
          have hP₀_edges : P₀.edges = {s(u, v)} := by
            dsimp [P₀, SimplePath.edges, pathEdges]
            rw [Sym2.eq_swap]
          have hnot_uv : s(u, v) ∉ T.treeEdges := T.not_mem_treeEdges_of_not_mem hv
          refine ⟨paths, ?_, ?_, ?_, ?_, ?_⟩
          · intro q
            refine Fin.cases ?_ ?_ q
            · intro x hx
              simp only [paths, Fin.cases_zero, P₀, List.mem_cons] at hx
              rcases hx with rfl | rfl | hx
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hu
              · cases hx
            · intro j x hx
              exact Finset.mem_insert_of_mem (hverts' j x hx)
          · intro q
            refine Fin.cases ?_ ?_ q
            · dsimp [paths, treeEdges]
              rw [hP₀_edges]
              exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
            · intro j
              dsimp [paths, treeEdges]
              exact (hedges' j).trans (Finset.subset_insert _ _)
          · intro q₁ q₂ hne
            induction q₁ using Fin.cases with
            | zero =>
                induction q₂ using Fin.cases with
                | zero => exact False.elim (hne rfl)
                | succ j₂ =>
                    dsimp [paths]
                    rw [hP₀_edges, Finset.disjoint_singleton_left]
                    exact fun hm => hnot_uv (hedges' j₂ hm)
            | succ j₁ =>
                induction q₂ using Fin.cases with
                | zero =>
                    dsimp [paths]
                    rw [hP₀_edges, Finset.disjoint_singleton_right]
                    exact fun hm => hnot_uv (hedges' j₁ hm)
                | succ j₂ =>
                    dsimp [paths]
                    exact hdisj' (fun h => hne (congrArg Fin.succ h))
          · rintro ⟨q, b⟩
            induction q using Fin.cases with
            | zero =>
                cases b
                · dsimp [paths, P₀, SimplePath.start]; exact hvT
                · dsimp [paths, P₀, SimplePath.finish]; exact huT
            | succ j =>
                dsimp [paths]
                have hm := hend_mem' (j, b)
                simp only [Terms', Finset.mem_erase] at hm
                exact hm.2.2
          · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
            have hnot_vu : ∀ (j : Fin k') (b : Bool),
                (if b then (paths' j).finish else (paths' j).start) ≠ v ∧
                (if b then (paths' j).finish else (paths' j).start) ≠ u := by
              intro j b
              have hm := hend_mem' (j, b)
              simp only [Terms', Finset.mem_erase] at hm
              exact ⟨hm.2.1, hm.1⟩
            induction q₁ using Fin.cases with
            | zero =>
                induction q₂ using Fin.cases with
                | zero =>
                    cases b₁ <;> cases b₂
                    · rfl
                    · dsimp [paths, P₀, SimplePath.start, SimplePath.finish] at heq
                      exact False.elim (hvu heq)
                    · dsimp [paths, P₀, SimplePath.start, SimplePath.finish] at heq
                      exact False.elim (hvu heq.symm)
                    · rfl
                | succ j₂ =>
                    exfalso
                    cases b₁
                    · dsimp [paths, P₀, SimplePath.start] at heq
                      exact (hnot_vu j₂ b₂).1 heq.symm
                    · dsimp [paths, P₀, SimplePath.finish] at heq
                      exact (hnot_vu j₂ b₂).2 heq.symm
            | succ j₁ =>
                induction q₂ using Fin.cases with
                | zero =>
                    exfalso
                    cases b₂
                    · dsimp [paths, P₀, SimplePath.start] at heq
                      exact (hnot_vu j₁ b₁).1 heq
                    · dsimp [paths, P₀, SimplePath.finish] at heq
                      exact (hnot_vu j₁ b₁).2 heq
                | succ j₂ =>
                    dsimp [paths] at heq
                    have hinj := hend_inj' (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) heq
                    rcases Prod.mk.inj hinj with ⟨rfl, rfl⟩
                    rfl
        · -- Case 3: `v ∈ Terms` and `u ∉ Terms`; move terminal `v` to parent `u`.
          have hvu : v ≠ u := fun h => hv (h ▸ hu)
          let Terms' : Finset V := insert u (Terms.erase v)
          have hu_not_erase : u ∉ Terms.erase v := by
            simp [Finset.mem_erase, huT]
          have hSub' : Terms' ⊆ S' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · obtain ⟨hne_xv, hxT⟩ := Finset.mem_erase.mp hx'
              rcases Finset.mem_insert.mp (hSub hxT) with rfl | hxS'
              · exact False.elim (hne_xv rfl)
              · exact hxS'
          have hCard' : Terms'.card = 2 * k := by
            dsimp [Terms']
            rw [Finset.card_insert_of_notMem hu_not_erase]
            have h1 := Finset.card_erase_add_one hvT
            omega
          obtain ⟨paths', hverts', hedges', hdisj', hend_mem', hend_inj'⟩ :=
            T.pairTerminals hsym hSub' hCard'
          let endpt' (p : Fin k × Bool) : V :=
            if p.2 then (paths' p.1).finish else (paths' p.1).start
          have himg_eq : Finset.univ.image endpt' = Terms' := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
              exact hend_mem' p
            · rw [hCard', Finset.card_image_of_injective _ hend_inj']
              simp [mul_comm]
          have hu_mem_img : u ∈ Finset.univ.image endpt' := by
            rw [himg_eq]; exact Finset.mem_insert_self u _
          obtain ⟨⟨q₀, b₀⟩, _, hqb₀⟩ := Finset.mem_image.mp hu_mem_img
          -- Orient `paths' q₀` so that `u` is its `start`, then prepend `v`.
          let P_base : SimplePath adj :=
            if b₀ then (paths' q₀).reverse hsym else paths' q₀
          have hP_base_start : P_base.start = u := by
            dsimp [P_base]
            dsimp [endpt'] at hqb₀
            cases b₀ <;> simp_all
          have hP_base_finish : P_base.finish = endpt' (q₀, !b₀) := by
            dsimp [P_base, endpt']
            cases b₀ <;> simp
          have hP_base_verts : ∀ x ∈ P_base.verts, x ∈ S' := by
            intro x hx
            dsimp [P_base] at hx
            cases b₀
            · exact hverts' q₀ x hx
            · exact hverts' q₀ x ((paths' q₀).mem_reverse_verts hsym |>.mp hx)
          have hP_base_edges : P_base.edges = (paths' q₀).edges := by
            dsimp [P_base]
            cases b₀ <;> simp
          have hv_not_P : v ∉ P_base.verts := fun h => hv (hP_base_verts v h)
          have hadj_vp : adj v P_base.start := by
            rw [hP_base_start]; exact hsym hadj
          let P_ext : SimplePath adj := P_base.cons v hv_not_P hadj_vp
          let paths : Fin k → SimplePath adj :=
            fun q => if q = q₀ then P_ext else paths' q
          have hnot_uv : s(u, v) ∉ T.treeEdges := T.not_mem_treeEdges_of_not_mem hv
          have hP_ext_edges : P_ext.edges = insert s(u, v) (paths' q₀).edges := by
            dsimp [P_ext]
            rw [P_base.cons_edges v hv_not_P hadj_vp, hP_base_start, hP_base_edges, Sym2.eq_swap]
          refine ⟨paths, ?_, ?_, ?_, ?_, ?_⟩
          · intro q x hx
            dsimp [paths] at hx
            by_cases hq : q = q₀
            · simp only [hq, ↓reduceIte] at hx
              dsimp [P_ext, SimplePath.cons] at hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hP_base_verts x hx')
            · simp only [hq, ↓reduceIte] at hx
              exact Finset.mem_insert_of_mem (hverts' q x hx)
          · intro q
            dsimp [paths, treeEdges]
            by_cases hq : q = q₀
            · simp only [hq, ↓reduceIte, hP_ext_edges]
              exact Finset.insert_subset_insert _ (hedges' q₀)
            · simp only [hq, ↓reduceIte]
              exact (hedges' q).trans (Finset.subset_insert _ _)
          · intro q₁ q₂ hne
            dsimp [paths]
            by_cases h1 : q₁ = q₀
            · subst h1
              simp only [↓reduceIte, hne.symm, hP_ext_edges, Finset.disjoint_insert_left]
              exact ⟨fun hm => hnot_uv (hedges' q₂ hm), hdisj' hne⟩
            · by_cases h2 : q₂ = q₀
              · subst h2
                simp only [h1, ↓reduceIte, hP_ext_edges, Finset.disjoint_insert_right]
                exact ⟨fun hm => hnot_uv (hedges' q₁ hm), hdisj' hne⟩
              · simp only [h1, h2, ↓reduceIte]
                exact hdisj' hne
          · rintro ⟨q, b⟩
            dsimp [paths]
            by_cases hq : q = q₀
            · subst hq
              simp only [↓reduceIte]
              cases b
              · dsimp [P_ext]; exact hvT
              · dsimp [P_ext]
                rw [P_base.cons_finish, hP_base_finish]
                have hne_pair : (q, !b₀) ≠ (q, b₀) := by intro h; cases b₀ <;> simp at h
                have hne_u : endpt' (q, !b₀) ≠ u := by
                  intro h
                  exact hne_pair (hend_inj' (h.trans hqb₀.symm))
                have hm := hend_mem' (q, !b₀)
                rcases Finset.mem_insert.mp hm with heq_u | hm_er
                · exact False.elim (hne_u heq_u)
                · exact (Finset.mem_erase.mp hm_er).2
            · simp only [hq, ↓reduceIte]
              have hne_pair : (q, b) ≠ (q₀, b₀) := fun h => hq (Prod.mk.inj h).1
              have hne_u : endpt' (q, b) ≠ u := fun h =>
                hne_pair (hend_inj' (h.trans hqb₀.symm))
              have hm := hend_mem' (q, b)
              rcases Finset.mem_insert.mp hm with heq_u | hm_er
              · exact False.elim (hne_u heq_u)
              · exact (Finset.mem_erase.mp hm_er).2
          · let remap (p : Fin k × Bool) : Fin k × Bool :=
              if p.1 = q₀ then (q₀, if p.2 then !b₀ else b₀) else p
            have hremap_inj : Function.Injective remap := by
              rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
              dsimp [remap] at heq
              by_cases h1 : q₁ = q₀ <;> by_cases h2 : q₂ = q₀
              · subst h1; subst h2
                simp only [↓reduceIte, Prod.mk.injEq, true_and] at heq
                cases b₁ <;> cases b₂ <;> cases b₀ <;> simp at heq ⊢
              · subst h1
                simp only [↓reduceIte, h2, Prod.mk.injEq] at heq
                exact False.elim (h2 heq.1.symm)
              · subst h2
                simp only [↓reduceIte, h1, Prod.mk.injEq] at heq
                exact False.elim heq.1
              · simpa [h1, h2] using heq
            have hval_remap : ∀ p : Fin k × Bool,
                (if p.2 then (paths p.1).finish else (paths p.1).start) =
                  if remap p = (q₀, b₀) then v else endpt' (remap p) := by
              rintro ⟨q, b⟩
              dsimp [paths, remap]
              by_cases hq : q = q₀
              · subst hq
                simp only [↓reduceIte]
                cases b
                · simp [P_ext]
                · simp [P_ext, hP_base_finish]
              · have hne_p : (q, b) ≠ (q₀, b₀) := fun h => hq (Prod.mk.inj h).1
                simp [hq, hne_p, endpt']
            intro p₁ p₂ heq
            dsimp only [] at heq
            rw [hval_remap p₁, hval_remap p₂] at heq
            have hnot_v : ∀ p : Fin k × Bool, endpt' p ≠ v := by
              intro p hpv
              exact hv (hSub' (hpv ▸ hend_mem' p))
            apply hremap_inj
            by_cases hr₁ : remap p₁ = (q₀, b₀) <;> by_cases hr₂ : remap p₂ = (q₀, b₀)
            · rw [hr₁, hr₂]
            · simp only [hr₁, hr₂, ↓reduceIte] at heq
              exact False.elim (hnot_v (remap p₂) heq.symm)
            · simp only [hr₁, hr₂, ↓reduceIte] at heq
              exact False.elim (hnot_v (remap p₁) heq)
            · simp only [hr₁, hr₂, ↓reduceIte] at heq
              exact hend_inj' heq
      · -- Case 1: `v ∉ Terms`, so `Terms ⊆ S'` directly.
        have hSub' : Terms ⊆ S' := by
          intro x hx
          rcases Finset.mem_insert.mp (hSub hx) with rfl | hxS'
          · exact False.elim (hvT hx)
          · exact hxS'
        obtain ⟨paths', hverts', hedges', hdisj', hend_mem', hend_inj'⟩ :=
          T.pairTerminals hsym hSub' hCard
        refine ⟨paths', ?_, ?_, hdisj', hend_mem', hend_inj'⟩
        · intro q x hx
          exact Finset.mem_insert_of_mem (hverts' q x hx)
        · intro q
          dsimp [treeEdges]
          exact (hedges' q).trans (Finset.subset_insert _ _)

end LeafTree

/-- **Forest terminal pairing across components** (Appendix E.1, p. 45, lines 2406–2414):
given an `adj`-closed finite vertex set `U`, disjoint subsets `redLeaves, blueVerts ⊆ U` such that
every `x ∈ redLeaves` reaches some `b ∈ blueVerts` via `adj`, we can construct `c` pairwise
edge-disjoint simple paths in `U` with `redLeaves.card ≤ 2 * c`, total edge count at most `U.card`,
every `start` in `redLeaves` (all distinct), every `finish` in `redLeaves ∪ blueVerts`, and all
`2 * c` endpoints pairwise distinct. -/
private lemma forest_pair_red_blue {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} (hsym : ∀ ⦃x y : V⦄, adj x y → adj y x) :
    ∀ (n : ℕ) {U redLeaves blueVerts : Finset V},
      redLeaves.card ≤ n →
      (∀ ⦃x y : V⦄, adj x y → x ∈ U → y ∈ U) →
      redLeaves ⊆ U →
      blueVerts ⊆ U →
      Disjoint redLeaves blueVerts →
      (∀ x ∈ redLeaves, ∃ b ∈ blueVerts, Relation.ReflTransGen adj x b) →
      ∃ (c : ℕ) (paths : Fin c → SimplePath adj),
        redLeaves.card ≤ 2 * c ∧
        (∀ q : Fin c, ∀ x ∈ (paths q).verts, x ∈ U) ∧
        (∀ q : Fin c, (paths q).start ∈ redLeaves) ∧
        (∀ q : Fin c, (paths q).finish ∈ redLeaves ∪ blueVerts) ∧
        Pairwise (fun q₁ q₂ : Fin c => Disjoint (paths q₁).edges (paths q₂).edges) ∧
        Function.Injective
          (fun p : Fin c × Bool => if p.2 then (paths p.1).finish else (paths p.1).start) ∧
        (∑ q : Fin c, (paths q).edges.card) ≤ U.card := by
  classical
  intro n
  induction n with
  | zero =>
      intro U redLeaves blueVerts hcard _ _ _ _ _
      have hempty : redLeaves = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hempty
      exact ⟨0, Fin.elim0, by simp, fun q => Fin.elim0 q, fun q => Fin.elim0 q,
        fun q => Fin.elim0 q, fun q₁ => Fin.elim0 q₁, fun p₁ => Fin.elim0 p₁.1, by simp⟩
  | succ n ih =>
      intro U redLeaves blueVerts hcard hClosed hRedU hBlueU hDisjRB hReachBlue
      by_cases hne : redLeaves.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀_U : x₀ ∈ U := hRedU hx₀
        let comp : Finset V := U.filter (Relation.ReflTransGen adj x₀)
        have hcomp_sub : comp ⊆ U := Finset.filter_subset _ _
        have hx₀_comp : x₀ ∈ comp :=
          Finset.mem_filter.mpr ⟨hx₀_U, Relation.ReflTransGen.refl⟩
        have hrefl_symm : ∀ {a b : V},
            Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
          intro a b hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hyz ihp =>
              exact (Relation.ReflTransGen.single (hsym hyz)).trans ihp
        have ⟨T⟩ := LeafTree.exists_spanning hClosed hx₀_U
        let R₁ : Finset V := redLeaves ∩ comp
        have hx₀_R₁ : x₀ ∈ R₁ := Finset.mem_inter.mpr ⟨hx₀, hx₀_comp⟩
        obtain ⟨b₀, hb₀_blue, hb₀_reach⟩ := hReachBlue x₀ hx₀
        have hb₀_comp : b₀ ∈ comp :=
          Finset.mem_filter.mpr ⟨hBlueU hb₀_blue, hb₀_reach⟩
        have hb₀_not_R₁ : b₀ ∉ R₁ := fun hm =>
          Finset.disjoint_left.mp hDisjRB (Finset.mem_inter.mp hm).1 hb₀_blue
        -- Build an even terminal set `Terms₁` in `comp` with `(Terms₁ \ R₁).card ≤ 1`.
        let k₁ : ℕ := (R₁.card + 1) / 2
        let Terms₁ : Finset V := if R₁.card % 2 = 0 then R₁ else insert b₀ R₁
        have hTerms₁_sub : Terms₁ ⊆ comp := by
          dsimp [Terms₁]
          split_ifs
          · exact Finset.inter_subset_right
          · exact Finset.insert_subset_iff.mpr ⟨hb₀_comp, Finset.inter_subset_right⟩
        have hTerms₁_card : Terms₁.card = 2 * k₁ := by
          dsimp [Terms₁, k₁]
          by_cases hmod : R₁.card % 2 = 0
          · simp only [hmod, ↓reduceIte]; omega
          · simp only [hmod, ↓reduceIte, Finset.card_insert_of_notMem hb₀_not_R₁]; omega
        have hR₁_le_2k₁ : R₁.card ≤ 2 * k₁ := by dsimp [k₁]; omega
        obtain ⟨paths_raw, hverts₁, hedges₁, hdisj₁, hend_mem₁, hend_inj₁⟩ :=
          T.pairTerminals hsym hTerms₁_sub hTerms₁_card
        have horient : ∀ q : Fin k₁,
            (paths_raw q).start ∈ R₁ ∨ (paths_raw q).finish ∈ R₁ := by
          intro q
          have hs := hend_mem₁ (q, false)
          have hf := hend_mem₁ (q, true)
          dsimp at hs hf
          have hne_sf : (paths_raw q).start ≠ (paths_raw q).finish := fun heq => by
            have hinj := hend_inj₁ (a₁ := (q, false)) (a₂ := (q, true)) heq
            simp at hinj
          dsimp [Terms₁] at hs hf
          by_cases hmod : R₁.card % 2 = 0
          · simp only [hmod, ↓reduceIte] at hs
            exact Or.inl hs
          · simp only [hmod, ↓reduceIte] at hs hf
            rcases Finset.mem_insert.mp hs with hs_b | hs_R
            · rcases Finset.mem_insert.mp hf with hf_b | hf_R
              · exact False.elim (hne_sf (hs_b.trans hf_b.symm))
              · exact Or.inr hf_R
            · exact Or.inl hs_R
        let paths₁ (q : Fin k₁) : SimplePath adj :=
          if (paths_raw q).start ∈ R₁ then paths_raw q else (paths_raw q).reverse hsym
        have hpaths₁_start : ∀ q : Fin k₁, (paths₁ q).start ∈ R₁ := by
          intro q
          dsimp [paths₁]
          by_cases hs : (paths_raw q).start ∈ R₁
          · simp only [hs, ↓reduceIte]
          · simp only [hs, ↓reduceIte, SimplePath.reverse_start]
            rcases horient q with h1 | h2
            · exact False.elim (hs h1)
            · exact h2
        have hpaths₁_finish : ∀ q : Fin k₁,
            (paths₁ q).finish ∈ (redLeaves ∪ blueVerts) ∩ comp := by
          intro q
          have hmem_T : (paths₁ q).finish ∈ Terms₁ := by
            dsimp [paths₁]
            by_cases hs : (paths_raw q).start ∈ R₁
            · simp only [hs, ↓reduceIte]; exact hend_mem₁ (q, true)
            · simp only [hs, ↓reduceIte, SimplePath.reverse_finish]; exact hend_mem₁ (q, false)
          refine Finset.mem_inter.mpr ⟨?_, hTerms₁_sub hmem_T⟩
          dsimp [Terms₁] at hmem_T
          split_ifs at hmem_T
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp hmem_T).1
          · rcases Finset.mem_insert.mp hmem_T with rfl | hR
            · exact Finset.mem_union_right _ hb₀_blue
            · exact Finset.mem_union_left _ (Finset.mem_inter.mp hR).1
        have hpaths₁_verts : ∀ q : Fin k₁, ∀ x ∈ (paths₁ q).verts, x ∈ comp := by
          intro q x hx
          dsimp [paths₁] at hx
          split_ifs at hx
          · exact hverts₁ q x hx
          · exact hverts₁ q x (((paths_raw q).mem_reverse_verts hsym).mp hx)
        have hpaths₁_edges : ∀ q : Fin k₁, (paths₁ q).edges = (paths_raw q).edges := by
          intro q
          dsimp [paths₁]
          split_ifs <;> simp
        have hpaths₁_end_inj : Function.Injective
            (fun p : Fin k₁ × Bool => if p.2 then (paths₁ p.1).finish else (paths₁ p.1).start) := by
          rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
          dsimp only [] at heq
          let flipB (q : Fin k₁) (b : Bool) : Bool :=
            if (paths_raw q).start ∈ R₁ then b else !b
          have hconv : ∀ (q : Fin k₁) (b : Bool),
              (if b then (paths₁ q).finish else (paths₁ q).start) =
              (if flipB q b then (paths_raw q).finish else (paths_raw q).start) := by
            intro q b
            dsimp [paths₁, flipB]
            by_cases hs : (paths_raw q).start ∈ R₁
            · simp [hs]
            · cases b <;> simp [hs]
          rw [hconv q₁ b₁, hconv q₂ b₂] at heq
          have hinj := hend_inj₁ (a₁ := (q₁, flipB q₁ b₁)) (a₂ := (q₂, flipB q₂ b₂)) heq
          rcases Prod.mk.inj hinj with ⟨rfl, hfb⟩
          dsimp [flipB] at hfb
          by_cases hs : (paths_raw q₁).start ∈ R₁ <;> cases b₁ <;> cases b₂ <;> simp_all
        have hsum_edges₁ : (∑ q : Fin k₁, (paths₁ q).edges.card) ≤ comp.card := by
          have hbiU_sub : Finset.univ.biUnion (fun q : Fin k₁ => (paths₁ q).edges) ⊆ T.treeEdges := by
            intro e he
            rcases Finset.mem_biUnion.mp he with ⟨q, _, hqe⟩
            rw [hpaths₁_edges q] at hqe
            exact hedges₁ q hqe
          have hbiU_card :
              (Finset.univ.biUnion (fun q : Fin k₁ => (paths₁ q).edges)).card =
                ∑ q : Fin k₁, (paths₁ q).edges.card := by
            apply Finset.card_biUnion
            intro q₁ _ q₂ _ hne_q
            change Disjoint (paths₁ q₁).edges (paths₁ q₂).edges
            rw [hpaths₁_edges q₁, hpaths₁_edges q₂]
            exact hdisj₁ hne_q
          rw [← hbiU_card]
          have h1 := Finset.card_le_card hbiU_sub
          have h2 : T.treeEdges.card + 1 = comp.card := T.card_treeEdges_add_one
          omega
        -- Recurse on `U \ comp`.
        let U₂ := U \ comp
        let R₂ := redLeaves \ comp
        let B₂ := blueVerts \ comp
        have hR_split : R₁.card + R₂.card = redLeaves.card :=
          Finset.card_inter_add_card_sdiff redLeaves comp
        have hR₁_pos : 1 ≤ R₁.card := Finset.card_pos.mpr ⟨x₀, hx₀_R₁⟩
        have hR₂_le : R₂.card ≤ n := by omega
        have hU₂_closed : ∀ ⦃x y : V⦄, adj x y → x ∈ U₂ → y ∈ U₂ := by
          intro x y hxy hx
          obtain ⟨hxU, hx_nc⟩ := Finset.mem_sdiff.mp hx
          refine Finset.mem_sdiff.mpr ⟨hClosed hxy hxU, ?_⟩
          intro hy_c
          have hy_reach := (Finset.mem_filter.mp hy_c).2
          exact hx_nc (Finset.mem_filter.mpr ⟨hxU, hy_reach.tail (hsym hxy)⟩)
        have hR₂_sub : R₂ ⊆ U₂ := Finset.sdiff_subset_sdiff hRedU (Finset.Subset.refl _)
        have hB₂_sub : B₂ ⊆ U₂ := Finset.sdiff_subset_sdiff hBlueU (Finset.Subset.refl _)
        have hDisj₂ : Disjoint R₂ B₂ :=
          hDisjRB.mono Finset.sdiff_subset Finset.sdiff_subset
        have hReach₂ : ∀ x ∈ R₂, ∃ b ∈ B₂, Relation.ReflTransGen adj x b := by
          intro x hx
          obtain ⟨hxR, hx_nc⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨b, hbB, hxb⟩ := hReachBlue x hxR
          refine ⟨b, Finset.mem_sdiff.mpr ⟨hbB, ?_⟩, hxb⟩
          intro hb_c
          have hb_reach := (Finset.mem_filter.mp hb_c).2
          exact hx_nc (Finset.mem_filter.mpr ⟨hRedU hxR, hb_reach.trans (hrefl_symm hxb)⟩)
        obtain ⟨k₂, paths₂, h2k₂, hverts₂, hstart₂, hfinish₂, hdisj₂, hend_inj₂, hsum_edges₂⟩ :=
          ih hR₂_le hU₂_closed hR₂_sub hB₂_sub hDisj₂ hReach₂
        let paths : Fin (k₁ + k₂) → SimplePath adj := Fin.addCases paths₁ paths₂
        have hcomp_disj_U₂ : ∀ {z : V}, z ∈ comp → z ∈ U₂ → False :=
          fun hz₁ hz₂ => (Finset.mem_sdiff.mp hz₂).2 hz₁
        refine ⟨k₁ + k₂, paths, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q x hx
          induction q using Fin.addCases with
          | left i =>
              simp only [paths, Fin.addCases_left] at hx
              exact hcomp_sub (hpaths₁_verts i x hx)
          | right j =>
              simp only [paths, Fin.addCases_right] at hx
              exact Finset.sdiff_subset (hverts₂ j x hx)
        · intro q
          induction q using Fin.addCases with
          | left i =>
              simp only [paths, Fin.addCases_left]
              exact (Finset.mem_inter.mp (hpaths₁_start i)).1
          | right j =>
              simp only [paths, Fin.addCases_right]
              exact Finset.sdiff_subset (hstart₂ j)
        · intro q
          induction q using Fin.addCases with
          | left i =>
              simp only [paths, Fin.addCases_left]
              exact (Finset.mem_inter.mp (hpaths₁_finish i)).1
          | right j =>
              simp only [paths, Fin.addCases_right]
              rcases Finset.mem_union.mp (hfinish₂ j) with hR | hB
              · exact Finset.mem_union_left _ (Finset.sdiff_subset hR)
              · exact Finset.mem_union_right _ (Finset.sdiff_subset hB)
        · intro q₁ q₂ hne_q
          induction q₁ using Fin.addCases with
          | left i₁ =>
              induction q₂ using Fin.addCases with
              | left i₂ =>
                  simp only [paths, Fin.addCases_left]
                  rw [hpaths₁_edges i₁, hpaths₁_edges i₂]
                  exact hdisj₁ (fun h => hne_q (congrArg (Fin.castAdd k₂) h))
              | right j₂ =>
                  simp only [paths, Fin.addCases_left, Fin.addCases_right]
                  rw [Finset.disjoint_left]
                  intro e he₁ he₂
                  obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
                  -- Every `Sym2 V` is `s(a, b)` by `Sym2.ind`!
                  exact False.elim (hcomp_disj_U₂
                    (hpaths₁_verts i₁ a (mem_list_of_mem_pathEdges he₁ (Sym2.mem_mk_left a b)))
                    (hverts₂ j₂ a (mem_list_of_mem_pathEdges he₂ (Sym2.mem_mk_left a b))))
          | right j₁ =>
              induction q₂ using Fin.addCases with
              | left i₂ =>
                  simp only [paths, Fin.addCases_left, Fin.addCases_right]
                  rw [Finset.disjoint_left]
                  intro e he₁ he₂
                  induction e using Sym2.ind with
                  | _ a b =>
                      exact hcomp_disj_U₂
                        (hpaths₁_verts i₂ a (mem_list_of_mem_pathEdges he₂ (Sym2.mem_mk_left a b)))
                        (hverts₂ j₁ a (mem_list_of_mem_pathEdges he₁ (Sym2.mem_mk_left a b)))
              | right j₂ =>
                  simp only [paths, Fin.addCases_right]
                  exact hdisj₂ (fun h => hne_q (congrArg (Fin.natAdd k₁) h))
        · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
          have h1_in_comp : ∀ (i : Fin k₁) (b : Bool),
              (if b then (paths₁ i).finish else (paths₁ i).start) ∈ comp := by
            intro i b
            cases b
            · exact (Finset.mem_inter.mp (hpaths₁_start i)).2
            · exact (Finset.mem_inter.mp (hpaths₁_finish i)).2
          have h2_in_U₂ : ∀ (j : Fin k₂) (b : Bool),
              (if b then (paths₂ j).finish else (paths₂ j).start) ∈ U₂ := by
            intro j b
            cases b
            · exact hR₂_sub (hstart₂ j)
            · rcases Finset.mem_union.mp (hfinish₂ j) with hR | hB
              · exact hR₂_sub hR
              · exact hB₂_sub hB
          induction q₁ using Fin.addCases with
          | left i₁ =>
              induction q₂ using Fin.addCases with
              | left i₂ =>
                  simp only [paths, Fin.addCases_left] at heq
                  have hinj := hpaths₁_end_inj (a₁ := (i₁, b₁)) (a₂ := (i₂, b₂)) heq
                  rcases Prod.mk.inj hinj with ⟨rfl, rfl⟩
                  rfl
              | right j₂ =>
                  simp only [paths, Fin.addCases_left, Fin.addCases_right] at heq
                  exact False.elim (hcomp_disj_U₂ (h1_in_comp i₁ b₁) (heq ▸ h2_in_U₂ j₂ b₂))
          | right j₁ =>
              induction q₂ using Fin.addCases with
              | left i₂ =>
                  simp only [paths, Fin.addCases_left, Fin.addCases_right] at heq
                  exact False.elim (hcomp_disj_U₂ (heq ▸ h1_in_comp i₂ b₂) (h2_in_U₂ j₁ b₁))
              | right j₂ =>
                  simp only [paths, Fin.addCases_right] at heq
                  have hinj := hend_inj₂ (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) heq
                  rcases Prod.mk.inj hinj with ⟨rfl, rfl⟩
                  rfl
        · rw [Fin.sum_univ_add]
          simp only [paths, Fin.addCases_left, Fin.addCases_right]
          have hU_split : comp.card + U₂.card = U.card := by
            have hinter : U ∩ comp = comp := Finset.inter_eq_right.mpr hcomp_sub
            have hs := Finset.card_inter_add_card_sdiff U comp
            rw [hinter] at hs
            exact hs
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨0, Fin.elim0, by simp, fun q => Fin.elim0 q, fun q => Fin.elim0 q,
          fun q => Fin.elim0 q, fun q₁ => Fin.elim0 q₁, fun p₁ => Fin.elim0 p₁.1, by simp⟩

/-! ### Red/Blue Head Coloring, Exit Usability, and Cycle Closing -/

/-- **Red/blue coloring averaging** (Appendix E.1, p. 45, lines 2401–2403):
given `H : Finset Title` and `usable : Finset (Fin m)` where each `s ∈ usable` has
`head s ∈ H`, `exitHead s ∈ H`, and `exitHead s ≠ head s`, there exists a coloring
`color : Title → Bool` (`true` = red, `false` = blue) such that at least `1/4` of `usable`
satisfies `color (head s) = true ∧ color (exitHead s) = false`. -/
lemma exists_redBlue_coloring {Title : Type*} [DecidableEq Title]
    (H : Finset Title) {m : ℕ} (usable : Finset (Fin m))
    (head exitHead : Fin m → Title)
    (hHead : ∀ s ∈ usable, head s ∈ H)
    (hExit : ∀ s ∈ usable, exitHead s ∈ H ∧ exitHead s ≠ head s) :
    ∃ color : Title → Bool,
      usable.card ≤ 4 * (usable.filter
        (fun s => color (head s) = true ∧ color (exitHead s) = false)).card := by
  classical
  let Coloring := { l : Title // l ∈ H } → Bool
  let flipAt (a : { l : Title // l ∈ H }) : Equiv.Perm Coloring :=
    { toFun := fun c => Function.update c a (!c a)
      invFun := fun c => Function.update c a (!c a)
      left_inv := fun c => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update_of_ne hx]
      right_inv := fun c => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update_of_ne hx] }
  let good (c : Coloring) (s : Fin m) : Prop :=
    ∃ (hh : head s ∈ H) (he : exitHead s ∈ H),
      c ⟨head s, hh⟩ = true ∧ c ⟨exitHead s, he⟩ = false
  have hper_s : ∀ s ∈ usable,
      Fintype.card Coloring =
        4 * ∑ c : Coloring, (if good c s then (1 : ℕ) else 0) := by
    intro s hs
    let a : { l : Title // l ∈ H } := ⟨head s, hHead s hs⟩
    let b : { l : Title // l ∈ H } := ⟨exitHead s, (hExit s hs).1⟩
    have hab : b ≠ a := fun h => (hExit s hs).2 (congrArg Subtype.val h)
    let p0 : Equiv.Perm Coloring := Equiv.refl _
    let p1 : Equiv.Perm Coloring := flipAt a
    let p2 : Equiv.Perm Coloring := flipAt b
    let p3 : Equiv.Perm Coloring := (flipAt a).trans (flipAt b)
    have hfour : ∀ c : Coloring,
        (if good (p0 c) s then (1 : ℕ) else 0) +
        (if good (p1 c) s then (1 : ℕ) else 0) +
        (if good (p2 c) s then (1 : ℕ) else 0) +
        (if good (p3 c) s then (1 : ℕ) else 0) = 1 := by
      intro c
      have hiff : ∀ c' : Coloring, good c' s ↔ (c' a = true ∧ c' b = false) := by
        intro c'
        dsimp [good, a, b]
        exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hHead s hs, (hExit s hs).1, h1, h2⟩⟩
      simp only [hiff]
      have hp1a : p1 c a = !c a := by simp [p1, flipAt]
      have hp1b : p1 c b = c b := by simp [p1, flipAt, Function.update_of_ne hab]
      have hp2a : p2 c a = c a := by simp [p2, flipAt, Function.update_of_ne hab.symm]
      have hp2b : p2 c b = !c b := by simp [p2, flipAt]
      have hp3a : p3 c a = !c a := by
        dsimp [p3, flipAt]; simp [Function.update_of_ne hab.symm]
      have hp3b : p3 c b = !c b := by
        dsimp [p3, flipAt]; simp [Function.update_of_ne hab]
      have hp0a : p0 c a = c a := rfl
      have hp0b : p0 c b = c b := rfl
      rw [hp0a, hp0b, hp1a, hp1b, hp2a, hp2b, hp3a, hp3b]
      cases c a <;> cases c b <;> decide
    have hsum1 := Equiv.sum_comp p1 (fun c => if good c s then (1 : ℕ) else 0)
    have hsum2 := Equiv.sum_comp p2 (fun c => if good c s then (1 : ℕ) else 0)
    have hsum3 := Equiv.sum_comp p3 (fun c => if good c s then (1 : ℕ) else 0)
    calc Fintype.card Coloring
        = ∑ _c : Coloring, (1 : ℕ) := by simp
      _ = ∑ c : Coloring,
            ((if good (p0 c) s then (1 : ℕ) else 0) +
             (if good (p1 c) s then (1 : ℕ) else 0) +
             (if good (p2 c) s then (1 : ℕ) else 0) +
             (if good (p3 c) s then (1 : ℕ) else 0)) :=
          Finset.sum_congr rfl fun c _ => (hfour c).symm
      _ = 4 * ∑ c : Coloring, (if good c s then (1 : ℕ) else 0) := by
          have hs0 : (∑ c : Coloring, if good (p0 c) s then (1 : ℕ) else 0) =
              ∑ c : Coloring, if good c s then (1 : ℕ) else 0 := rfl
          have hs1 : (∑ c : Coloring, if good (p1 c) s then (1 : ℕ) else 0) =
              ∑ c : Coloring, if good c s then (1 : ℕ) else 0 := hsum1
          have hs2 : (∑ c : Coloring, if good (p2 c) s then (1 : ℕ) else 0) =
              ∑ c : Coloring, if good c s then (1 : ℕ) else 0 := hsum2
          have hs3 : (∑ c : Coloring, if good (p3 c) s then (1 : ℕ) else 0) =
              ∑ c : Coloring, if good c s then (1 : ℕ) else 0 := hsum3
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hs0, hs1, hs2, hs3]
          omega
  have htotal :
      usable.card * Fintype.card Coloring =
        ∑ c : Coloring, 4 * (usable.filter (good c)).card := by
    calc usable.card * Fintype.card Coloring
        = ∑ _s ∈ usable, Fintype.card Coloring := by simp
      _ = ∑ s ∈ usable, 4 * ∑ c : Coloring, (if good c s then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun s hs => hper_s s hs
      _ = ∑ s ∈ usable, ∑ c : Coloring, 4 * (if good c s then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      _ = ∑ c : Coloring, ∑ s ∈ usable, 4 * (if good c s then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = ∑ c : Coloring, 4 * (usable.filter (good c)).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.mul_sum, Finset.card_filter]
  have hne_col : (Finset.univ : Finset Coloring).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c_max, _, hc_max⟩ := Finset.exists_mem_eq_sup' hne_col
    (fun c => (usable.filter (good c)).card)
  have hsum_le :
      (∑ c : Coloring, 4 * (usable.filter (good c)).card) ≤
        Fintype.card Coloring * (4 * (usable.filter (good c_max)).card) := by
    calc (∑ c : Coloring, 4 * (usable.filter (good c)).card)
        ≤ ∑ _c : Coloring, 4 * (usable.filter (good c_max)).card := by
          refine Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left 4 ?_
          rw [← hc_max]
          exact Finset.le_sup' (fun c' => (usable.filter (good c')).card) (Finset.mem_univ c)
      _ = Fintype.card Coloring * (4 * (usable.filter (good c_max)).card) := by simp
  have hcard_pos : 0 < Fintype.card Coloring := @Fintype.card_pos _ _ ⟨fun _ => false⟩
  have hmul : usable.card * Fintype.card Coloring ≤
      (4 * (usable.filter (good c_max)).card) * Fintype.card Coloring := by
    rw [mul_comm (4 * _) _]
    exact htotal.le.trans hsum_le
  have husable_le : usable.card ≤ 4 * (usable.filter (good c_max)).card :=
    Nat.le_of_mul_le_mul_right hmul hcard_pos
  let color (l : Title) : Bool := if hl : l ∈ H then c_max ⟨l, hl⟩ else false
  refine ⟨color, ?_⟩
  have hfilt_eq : usable.filter (good c_max) =
      usable.filter (fun s => color (head s) = true ∧ color (exitHead s) = false) := by
    ext s
    simp only [Finset.mem_filter]
    refine and_congr_right fun hs => ?_
    dsimp [good, color]
    have hh := hHead s hs
    have he := (hExit s hs).1
    simp [hh, he]
  rwa [← hfilt_eq]

/-- Interior adjacency in `G` after deleting reference buyer `r` and all heads `G.neighbors r`
(Appendix E.1, p. 45, lines 2393–2397). -/
def interiorAdj {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (r : Buyer) (x y : Buyer ⊕ Title) : Prop :=
  G.toSimpleGraph.Adj x y ∧
  x ≠ Sum.inl r ∧ y ≠ Sum.inl r ∧
  (∀ l ∈ G.neighbors r, x ≠ Sum.inr l ∧ y ≠ Sum.inr l)

lemma interiorAdj_symm {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (r : Buyer) :
    ∀ ⦃x y : Buyer ⊕ Title⦄, interiorAdj G r x y → interiorAdj G r y x := by
  intro x y ⟨hadj, hxr, hyr, hheads⟩
  exact ⟨hadj.symm, hyr, hxr, fun l hl => ⟨(hheads l hl).2, (hheads l hl).1⟩⟩

/-- Designated angle `s : Fin m` `(r - head s - witness s)` is **usable** in `G` if `witness s`
can reach some buyer `i_exit ≠ r` in `interiorAdj G r` that has an open edge to another head
`h_exit ∈ G.neighbors r` with `h_exit ≠ head s` (Appendix E.1, p. 45, lines 2393–2394). -/
def IsUsableAngle {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (r : Buyer) {m : ℕ}
    (head : Fin m → Title) (witness : Fin m → Buyer) (s : Fin m) : Prop :=
  ∃ (i_exit : Buyer) (h_exit : Title),
    i_exit ≠ r ∧
    Relation.ReflTransGen (interiorAdj G r) (Sum.inl (witness s)) (Sum.inl i_exit) ∧
    (i_exit, h_exit) ∈ G.edges ∧
    h_exit ∈ G.neighbors r ∧
    h_exit ≠ head s

/-- Extract alternating title and buyer lists from a `SimplePath` between two titles `h₁` and `h₂`
in a bipartite graph `H : BipOpenGraph Buyer Title`. -/
private lemma extract_bip_title_path {Buyer Title : Type*}
    [DecidableEq Buyer] [DecidableEq Title] {H : BipOpenGraph Buyer Title} :
    ∀ (n : ℕ) {L : List (Buyer ⊕ Title)} {h₁ h₂ : Title},
      L.length ≤ n →
      (hne : L ≠ []) →
      L.Nodup →
      isAdjChain H.toSimpleGraph.Adj L →
      L.head hne = Sum.inr h₁ →
      L.getLast hne = Sum.inr h₂ →
      ∃ (titles : List Title) (buyers : List Buyer)
        (htne : titles ≠ []) (hlen_bt : buyers.length + 1 = titles.length),
        titles.Nodup ∧
        buyers.Nodup ∧
        titles.head htne = h₁ ∧
        titles.getLast htne = h₂ ∧
        (∀ l ∈ titles, Sum.inr l ∈ L) ∧
        (∀ i ∈ buyers, Sum.inl i ∈ L) ∧
        (∀ u : Fin buyers.length,
          (buyers.get u, titles.get ⟨u.val, by omega⟩) ∈ H.edges ∧
          (buyers.get u, titles.get ⟨u.val + 1, by omega⟩) ∈ H.edges ∧
          s(Sum.inl (buyers.get u), Sum.inr (titles.get ⟨u.val, by omega⟩)) ∈ pathEdges L ∧
          s(Sum.inl (buyers.get u), Sum.inr (titles.get ⟨u.val + 1, by omega⟩)) ∈ pathEdges L) := by
  intro n
  induction n with
  | zero =>
      intro L _ _ hlen hne
      exact False.elim (hne (List.eq_nil_of_length_eq_zero (by omega)))
  | succ n ih =>
      intro L h₁ h₂ hlen hne hnodup hchain hhead hlast
      rcases L with _ | ⟨x, rest⟩
      · exact False.elim (hne rfl)
      · simp only [List.head_cons] at hhead
        subst hhead
        rcases rest with _ | ⟨y, rest₂⟩
        · simp only [List.getLast_singleton, Sum.inr.injEq] at hlast
          subst hlast
          refine ⟨[h₁], [], List.cons_ne_nil _ _, rfl, List.nodup_singleton _, List.nodup_nil,
            rfl, rfl, ?_, by simp, fun u => Fin.elim0 u⟩
          intro l hl
          simp at hl
          subst hl
          exact List.mem_cons_self
        · have hadj_xy : H.toSimpleGraph.Adj (Sum.inr h₁) y := hchain.1
          cases y with
          | inr _ => simp [BipOpenGraph.toSimpleGraph] at hadj_xy
          | inl b₁ =>
              have hb₁_h₁ : (b₁, h₁) ∈ H.edges := hadj_xy
              rcases rest₂ with _ | ⟨z, rest₃⟩
              · simp at hlast
              · have hadj_yz : H.toSimpleGraph.Adj (Sum.inl b₁) z := hchain.2.1
                cases z with
                | inl _ => simp [BipOpenGraph.toSimpleGraph] at hadj_yz
                | inr t₁ =>
                    have hb₁_t₁ : (b₁, t₁) ∈ H.edges := hadj_yz
                    let L' : List (Buyer ⊕ Title) := Sum.inr t₁ :: rest₃
                    have hne' : L' ≠ [] := List.cons_ne_nil _ _
                    have hlen' : L'.length ≤ n := by
                      dsimp [L']; simp at hlen; omega
                    have hnot_h₁ : Sum.inr h₁ ∉ Sum.inl b₁ :: L' := (List.nodup_cons.mp hnodup).1
                    have hnodup₁ : (Sum.inl b₁ :: L').Nodup := (List.nodup_cons.mp hnodup).2
                    have hnot_b₁ : Sum.inl b₁ ∉ L' := (List.nodup_cons.mp hnodup₁).1
                    have hnodup' : L'.Nodup := (List.nodup_cons.mp hnodup₁).2
                    have hchain' : isAdjChain H.toSimpleGraph.Adj L' := hchain.2.2
                    have hlast' : L'.getLast hne' = Sum.inr h₂ := by
                      simpa [L'] using hlast
                    obtain ⟨ts', bs', hts_ne, hlen_bt, hts_nd, hbs_nd, hts_hd, hts_lst,
                        hts_mem, hbs_mem, hsteps'⟩ :=
                      ih hlen' hne' hnodup' hchain' rfl hlast'
                    have hh₁_not_ts' : h₁ ∉ ts' := fun hm =>
                      hnot_h₁ (List.mem_cons_of_mem _ (hts_mem h₁ hm))
                    have hb₁_not_bs' : b₁ ∉ bs' := fun hm =>
                      hnot_b₁ (hbs_mem b₁ hm)
                    refine ⟨h₁ :: ts', b₁ :: bs', List.cons_ne_nil _ _, by simp [hlen_bt],
                      List.nodup_cons.mpr ⟨hh₁_not_ts', hts_nd⟩,
                      List.nodup_cons.mpr ⟨hb₁_not_bs', hbs_nd⟩,
                      rfl, ?_, ?_, ?_, ?_⟩
                    · rw [List.getLast_cons hts_ne]; exact hts_lst
                    · intro l hl
                      rcases List.mem_cons.mp hl with rfl | hl'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hts_mem l hl'))
                    · intro i hi
                      rcases List.mem_cons.mp hi with rfl | hi'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hbs_mem i hi'))
                    · intro u
                      by_cases hu0 : u.val = 0
                      · have hueq : u = ⟨0, by simp⟩ := Fin.ext hu0
                        subst hueq
                        have hb0 : (b₁ :: bs').get ⟨0, by simp⟩ = b₁ := rfl
                        have ht0 : (h₁ :: ts').get ⟨0, by simp⟩ = h₁ := rfl
                        have ht1 : (h₁ :: ts').get ⟨1, by simp [List.length_pos_iff.mpr hts_ne]⟩ = t₁ := by
                          rcases ts' with _ | ⟨t_hd, _⟩
                          · exact False.elim (hts_ne rfl)
                          · simp at hts_hd; subst hts_hd; rfl
                        rw [hb0, ht0, ht1]
                        refine ⟨hb₁_h₁, hb₁_t₁, ?_, ?_⟩
                        · dsimp [pathEdges, L']
                          rw [Sym2.eq_swap]
                          exact Finset.mem_insert_self _ _
                        · dsimp [pathEdges, L']
                          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu0
                        have hk_lt : k < bs'.length := by have := u.isLt; simp at this; omega
                        let u' : Fin bs'.length := ⟨k, hk_lt⟩
                        have hueq : u = u'.succ := Fin.ext hk
                        have hst := hsteps' u'
                        have hsub_pe : pathEdges L' ⊆ pathEdges (Sum.inr h₁ :: Sum.inl b₁ :: L') := by
                          dsimp [pathEdges, L']
                          exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
                        subst hueq
                        refine ⟨?_, ?_, ?_, ?_⟩
                        · simpa [u'] using hst.1
                        · simpa [u'] using hst.2.1
                        · exact hsub_pe (by simpa [u'] using hst.2.2.1)
                        · exact hsub_pe (by simpa [u'] using hst.2.2.2)

/-- Close a vertex-simple path `P` in `H` (`H.edges ⊆ G.edges`, `∀ e ∈ H.edges, e.1 ≠ r`) between
two distinct heads `h₁ ≠ h₂` (`(r, h₁) ∈ G.edges`, `(r, h₂) ∈ G.edges`) through reference buyer
`r` to obtain an `AltCycle G` of length `≥ 2`. -/
private lemma close_path_through_ref {Buyer Title : Type*}
    [DecidableEq Buyer] [DecidableEq Title]
    {G H : BipOpenGraph Buyer Title}
    (hSubG : H.edges ⊆ G.edges)
    {r : Buyer} (hNoR : ∀ e ∈ H.edges, e.1 ≠ r)
    (P : SimplePath H.toSimpleGraph.Adj)
    {h₁ h₂ : Title} (hh_ne : h₁ ≠ h₂)
    (hstart : P.start = Sum.inr h₁)
    (hfinish : P.finish = Sum.inr h₂)
    (hr₁ : (r, h₁) ∈ G.edges) (hr₂ : (r, h₂) ∈ G.edges) :
    ∃ C : AltCycle G,
      ∃ h2 : 2 ≤ C.len,
      C.buyer ⟨0, by omega⟩ = r ∧
      C.title ⟨0, by omega⟩ = h₁ ∧
      (C.buyer (C.next ⟨0, by omega⟩), h₁) ∈ H.edges ∧
      (∀ e ∈ C.edgeSet,
        (e = (r, h₁) ∨ e = (r, h₂)) ∨
        (e.1 ≠ r ∧ s(Sum.inl e.1, Sum.inr e.2) ∈ P.edges)) ∧
      2 * C.len ≤ P.edges.card + 2 := by
  obtain ⟨titles, buyers, htne, hlen_bt, hts_nd, hbs_nd, hts_hd, hts_lst,
      _, _, hsteps⟩ :=
    extract_bip_title_path (H := H) P.verts.length le_rfl P.hne P.nodup P.chain hstart hfinish
  let d : ℕ := titles.length
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (List.length_pos_iff.mpr htne)
  have hd_two : 2 ≤ d := by
    by_contra hlt2
    have hd1 : d = 1 := by omega
    rcases titles with _ | ⟨t₀, _ | _⟩
    · exact htne rfl
    · simp at hts_hd hts_lst
      exact hh_ne (hts_hd.symm.trans hts_lst)
    · simp [d] at hd1
  have hr_not_buyers : r ∉ buyers := by
    intro hmem
    obtain ⟨u, hu_eq⟩ := List.mem_iff_get.mp hmem
    exact hNoR _ (hsteps u).1 hu_eq
  have ht_first : titles.get ⟨0, by omega⟩ = h₁ := by
    rcases titles with _ | ⟨t₀, _⟩
    · exact False.elim (htne rfl)
    · simp at hts_hd ⊢; exact hts_hd
  have ht_last : titles.get ⟨d - 1, by omega⟩ = h₂ := by
    rw [← hts_lst, List.getLast_eq_getElem]
    rfl
  let rBuyers : List Buyer := r :: buyers
  have hrBuyers_len : rBuyers.length = d := by
    simp [rBuyers, d, hlen_bt]
  have hrBuyers_nd : rBuyers.Nodup :=
    List.nodup_cons.mpr ⟨hr_not_buyers, hbs_nd⟩
  let buyerFn (u : Fin d) : Buyer := rBuyers.get ⟨u.val, by rw [hrBuyers_len]; exact u.isLt⟩
  let titleFn (u : Fin d) : Title := titles.get u
  have htitle_inj : Function.Injective titleFn :=
    fun u₁ u₂ h => (List.Nodup.get_inj_iff hts_nd).mp h
  have hbuyer_inj : Function.Injective buyerFn := by
    intro u₁ u₂ h
    have hidx := (List.Nodup.get_inj_iff hrBuyers_nd).mp h
    exact Fin.ext (congrArg (fun x => x.val) hidx)
  have hbuyer_zero : ∀ {u : Fin d}, u.val = 0 → buyerFn u = r := by
    intro u hu
    simp [buyerFn, rBuyers, hu]
  have hbuyer_succ : ∀ {u : Fin d} (k : ℕ) (hk : u.val = k + 1),
      buyerFn u = buyers.get ⟨k, by have := u.isLt; omega⟩ := by
    intro u k hk
    simp [buyerFn, rBuyers, hk]
  have htitle_zero : ∀ {u : Fin d}, u.val = 0 → titleFn u = h₁ := by
    intro u hu
    have h1 : titles[0] = h₁ := ht_first
    simp [titleFn, hu, h1]
  have htitle_succ : ∀ {u : Fin d} (k : ℕ) (hk : u.val = k + 1),
      titleFn u = titles.get ⟨k + 1, by have := u.isLt; omega⟩ := by
    intro u k hk
    simp [titleFn, hk]
  have htitle_last : ∀ {u : Fin d}, u.val = d - 1 → titleFn u = h₂ := by
    intro u hu
    have h1 : titles[d - 1] = h₂ := ht_last
    simp [titleFn, hu, h1]
  have hmem_fwd : ∀ u : Fin d, (buyerFn u, titleFn u) ∈ G.edges := by
    intro u
    by_cases hu : u.val = 0
    · rw [hbuyer_zero hu, htitle_zero hu]
      exact hr₁
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu
      rw [hbuyer_succ k hk, htitle_succ k hk]
      exact hSubG (hsteps ⟨k, by have := u.isLt; omega⟩).2.1
  have hmem_bwd : ∀ u : Fin d,
      (buyerFn (BipOpenGraph.cyclicNextPerm hd_pos u), titleFn u) ∈ G.edges := by
    intro u
    by_cases hlast : u.val + 1 < d
    · have hnext_val : (BipOpenGraph.cyclicNextPerm hd_pos u).val = u.val + 1 := by
        dsimp [BipOpenGraph.cyclicNextPerm]
        exact Nat.mod_eq_of_lt hlast
      rw [hbuyer_succ u.val hnext_val]
      exact hSubG (hsteps ⟨u.val, by omega⟩).1
    · have heq_d : u.val + 1 = d := by omega
      have hnext0 : (BipOpenGraph.cyclicNextPerm hd_pos u).val = 0 := by
        dsimp [BipOpenGraph.cyclicNextPerm]
        rw [heq_d, Nat.mod_self]
      rw [hbuyer_zero hnext0, htitle_last (by omega)]
      exact hr₂
  let C : AltCycle G :=
    { len := d
      hlen := hd_pos
      buyer := buyerFn
      title := titleFn
      buyer_injective := hbuyer_inj
      title_injective := htitle_inj
      mem_fwd := hmem_fwd
      mem_bwd := hmem_bwd }
  have hnext0_val : (C.next ⟨0, by dsimp [C]; omega⟩).val = 0 + 1 := by
    dsimp [AltCycle.next, BipOpenGraph.cyclicNextPerm, C]
    exact Nat.mod_eq_of_lt hd_two
  have hfirst_H : (C.buyer (C.next ⟨0, by dsimp [C]; omega⟩), h₁) ∈ H.edges := by
    change (buyerFn (C.next ⟨0, by dsimp [C]; omega⟩), h₁) ∈ H.edges
    rw [hbuyer_succ 0 hnext0_val, ← ht_first]
    exact (hsteps ⟨0, by omega⟩).1
  have hedge_char : ∀ e ∈ C.edgeSet,
      (e = (r, h₁) ∨ e = (r, h₂)) ∨
      (e.1 ≠ r ∧ s(Sum.inl e.1, Sum.inr e.2) ∈ P.edges) := by
    intro e he
    rcases Finset.mem_union.mp he with hf | hb
    · rcases Finset.mem_image.mp hf with ⟨u, _, rfl⟩
      by_cases hu : u.val = 0
      · left; left
        change (buyerFn u, titleFn u) = (r, h₁)
        rw [hbuyer_zero hu, htitle_zero hu]
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu
        have hu_d : u.val < d := u.isLt
        have hk_lt : k < buyers.length := by omega
        change buyerFn u ≠ r ∧ s(Sum.inl (buyerFn u), Sum.inr (titleFn u)) ∈ P.edges
        rw [hbuyer_succ k hk, htitle_succ k hk]
        exact ⟨fun hr => hr_not_buyers (hr ▸ List.get_mem buyers ⟨k, hk_lt⟩),
          (hsteps ⟨k, hk_lt⟩).2.2.2⟩
    · rcases Finset.mem_image.mp hb with ⟨u, _, rfl⟩
      by_cases hlast : u.val + 1 < d
      · right
        have hnext_val : (C.next u).val = u.val + 1 := by
          dsimp [AltCycle.next, BipOpenGraph.cyclicNextPerm, C]
          exact Nat.mod_eq_of_lt hlast
        have hu_lt : u.val < buyers.length := by omega
        change buyerFn (C.next u) ≠ r ∧
          s(Sum.inl (buyerFn (C.next u)), Sum.inr (titleFn u)) ∈ P.edges
        rw [hbuyer_succ u.val hnext_val]
        exact ⟨fun hr => hr_not_buyers (hr ▸ List.get_mem buyers ⟨u.val, hu_lt⟩),
          (hsteps ⟨u.val, hu_lt⟩).2.2.1⟩
      · left; right
        have hu_d : u.val < d := u.isLt
        have heq_d : u.val + 1 = d := by omega
        have hnext0 : (C.next u).val = 0 := by
          dsimp [AltCycle.next, BipOpenGraph.cyclicNextPerm, C]
          rw [heq_d, Nat.mod_self]
        change (buyerFn (C.next u), titleFn u) = (r, h₂)
        rw [hbuyer_zero hnext0, htitle_last (by omega)]
  have hlen_bound : 2 * C.len ≤ P.edges.card + 2 := by
    have hcard_eq : C.edgeSet.card = 2 * C.len := C.edgeSet_card_eq hd_two
    rw [← hcard_eq]
    let nonR := C.edgeSet.filter (fun e => e.1 ≠ r)
    let isR := C.edgeSet.filter (fun e => e.1 = r)
    have hunion : C.edgeSet = nonR ∪ isR := by
      ext e
      simp only [nonR, isR, Finset.mem_union, Finset.mem_filter]
      by_cases h : e.1 = r <;> simp [h]
    have hisR_sub : isR ⊆ {(r, h₁), (r, h₂)} := by
      intro e he
      obtain ⟨heC, her⟩ := Finset.mem_filter.mp he
      rcases hedge_char e heC with (rfl | rfl) | ⟨hne, _⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hne her)
    have hisR_card : isR.card ≤ 2 :=
      (Finset.card_le_card hisR_sub).trans (Finset.card_le_two)
    let toSym (e : Buyer × Title) : Sym2 (Buyer ⊕ Title) :=
      s(Sum.inl e.1, Sum.inr e.2)
    have htoSym_inj : Function.Injective toSym := by
      rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq
      dsimp [toSym] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    have hnonR_img : nonR.image toSym ⊆ P.edges := by
      intro s_e hs
      rcases Finset.mem_image.mp hs with ⟨e, he_f, rfl⟩
      obtain ⟨heC, her⟩ := Finset.mem_filter.mp he_f
      rcases hedge_char e heC with (rfl | rfl) | ⟨_, hpe⟩
      · exact False.elim (her rfl)
      · exact False.elim (her rfl)
      · exact hpe
    have hnonR_card : nonR.card ≤ P.edges.card := by
      rw [← Finset.card_image_of_injective nonR htoSym_inj]
      exact Finset.card_le_card hnonR_img
    calc C.edgeSet.card
        = (nonR ∪ isR).card := by rw [← hunion]
      _ ≤ nonR.card + isR.card := Finset.card_union_le _ _
      _ ≤ P.edges.card + 2 := Nat.add_le_add hnonR_card hisR_card
  exact ⟨C, hd_two, rfl, ht_first, hfirst_H, hedge_char, hlen_bound⟩

/-- **Core cycle-packing theorem from usable designated angles** (Appendix E.1, p. 45,
lines 2401–2415):
given `G` with all edges supported on `R_buyers × R_titles`, reference buyer `r`, injective
designated heads `head : Fin m → Title` (`(r, head s) ∈ G.edges`), witnesses `witness s ≠ r`
(`(witness s, head s) ∈ G.edges`), and a set `usable : Finset (Fin m)` of usable angles, there
exist `c` pairwise edge-disjoint simple cycles `cycles : Fin c → AltCycle G` and an injection
`whichAngle : Fin c ↪ Fin m` such that `usable.card ≤ 8 * c`, each cycle `q` starts with the
designated angle `r - head (whichAngle q) - witness (whichAngle q)`, and the total edge count
satisfies `(∑ q, 2 * (cycles q).len) ≤ R_buyers.card + 2 * R_titles.card`. -/
theorem packCyclesOfUsable {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (r : Buyer)
    (R_buyers : Finset Buyer) (R_titles : Finset Title)
    (hSupp : ∀ e ∈ G.edges, e.1 ∈ R_buyers ∧ e.2 ∈ R_titles)
    {m : ℕ} (head : Fin m → Title) (hHeadInj : Function.Injective head)
    (hHeadMem : ∀ s : Fin m, (r, head s) ∈ G.edges)
    (witness : Fin m → Buyer)
    (hWitNe : ∀ s : Fin m, witness s ≠ r)
    (hWitMem : ∀ s : Fin m, (witness s, head s) ∈ G.edges)
    (usable : Finset (Fin m))
    (hUsable : ∀ s ∈ usable, IsUsableAngle G r head witness s) :
    ∃ (c : ℕ) (cycles : Fin c → AltCycle G) (whichAngle : Fin c ↪ Fin m),
      usable.card ≤ 8 * c ∧
      (usable.card + 7) / 8 ≤ c ∧
      (∀ q : Fin c, ∃ h2 : 2 ≤ (cycles q).len,
        (cycles q).buyer ⟨0, by omega⟩ = r ∧
        (cycles q).title ⟨0, by omega⟩ = head (whichAngle q) ∧
        (cycles q).buyer ((cycles q).next ⟨0, by omega⟩) = witness (whichAngle q)) ∧
      Pairwise (fun q₁ q₂ : Fin c => Disjoint (cycles q₁).edgeSet (cycles q₂).edgeSet) ∧
      (∑ q : Fin c, 2 * (cycles q).len) ≤ R_buyers.card + 2 * R_titles.card := by
  classical
  let exitBuyer (s : Fin m) : Buyer :=
    if hs : s ∈ usable then Classical.choose (hUsable s hs) else r
  let exitHead (s : Fin m) : Title :=
    if hs : s ∈ usable then
      Classical.choose (Classical.choose_spec (hUsable s hs))
    else head s
  have hexit_spec : ∀ s ∈ usable,
      exitBuyer s ≠ r ∧
      Relation.ReflTransGen (interiorAdj G r) (Sum.inl (witness s)) (Sum.inl (exitBuyer s)) ∧
      (exitBuyer s, exitHead s) ∈ G.edges ∧
      exitHead s ∈ G.neighbors r ∧
      exitHead s ≠ head s := by
    intro s hs
    simp only [exitBuyer, exitHead, hs, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hUsable s hs))
  have hHeadInN : ∀ s ∈ usable, head s ∈ G.neighbors r :=
    fun s _ => G.mem_neighbors.mpr (hHeadMem s)
  have hExitInN : ∀ s ∈ usable, exitHead s ∈ G.neighbors r ∧ exitHead s ≠ head s :=
    fun s hs => ⟨(hexit_spec s hs).2.2.2.1, (hexit_spec s hs).2.2.2.2⟩
  obtain ⟨color, hcol_bound⟩ :=
    exists_redBlue_coloring (G.neighbors r) usable head exitHead hHeadInN hExitInN
  let selected : Finset (Fin m) :=
    usable.filter (fun s => color (head s) = true ∧ color (exitHead s) = false)
  have husable_le_4sel : usable.card ≤ 4 * selected.card := hcol_bound
  -- Construct the modified bipartite graph `G_mod` (p. 45, lines 2403–2405).
  let modKeep (e : Buyer × Title) : Prop :=
    e.1 ≠ r ∧
    ((e.2 ∉ G.neighbors r) ∨
     (e.2 ∈ G.neighbors r ∧ color e.2 = false) ∨
     (∃ s ∈ selected, e.2 = head s ∧ e.1 = witness s))
  let G_mod : BipOpenGraph Buyer Title := G.filterEdges modKeep
  have hGmod_sub : G_mod.edges ⊆ G.edges := Finset.filter_subset _ _
  have hGmod_no_r : ∀ e ∈ G_mod.edges, e.1 ≠ r :=
    fun _ he => (Finset.mem_filter.mp he).2.1
  have hGmod_leaf : ∀ s ∈ selected, ∀ i : Buyer, (i, head s) ∈ G_mod.edges → i = witness s := by
    intro s hs i hmem
    have hkeep := (Finset.mem_filter.mp hmem).2.2
    have hheadN : head s ∈ G.neighbors r := G.mem_neighbors.mpr (hHeadMem s)
    have hred : color (head s) = true := (Finset.mem_filter.mp hs).2.1
    rcases hkeep with hnotN | ⟨_, hblue⟩ | ⟨s', _, hhead_eq, hi_eq⟩
    · exact False.elim (hnotN hheadN)
    · rw [hred] at hblue; cases hblue
    · have hs_eq : s' = s := hHeadInj hhead_eq.symm
      rw [← hs_eq]; exact hi_eq
  have hint_to_mod : ∀ {x y : Buyer ⊕ Title},
      interiorAdj G r x y → G_mod.toSimpleGraph.Adj x y := by
    intro x y ⟨hadj, hxr, hyr, hheads⟩
    cases x with
    | inl i =>
        cases y with
        | inl _ => simp [BipOpenGraph.toSimpleGraph] at hadj
        | inr l =>
            have hir : i ≠ r := fun h => hxr (congrArg Sum.inl h)
            have hlN : l ∉ G.neighbors r := fun hl => (hheads l hl).2 rfl
            show (i, l) ∈ G_mod.edges
            exact Finset.mem_filter.mpr ⟨hadj, hir, Or.inl hlN⟩
    | inr l =>
        cases y with
        | inl i =>
            have hir : i ≠ r := fun h => hyr (congrArg Sum.inl h)
            have hlN : l ∉ G.neighbors r := fun hl => (hheads l hl).1 rfl
            show (i, l) ∈ G_mod.edges
            exact Finset.mem_filter.mpr ⟨hadj, hir, Or.inl hlN⟩
        | inr _ => simp [BipOpenGraph.toSimpleGraph] at hadj
  have hint_refl_to_mod : ∀ {x y : Buyer ⊕ Title},
      Relation.ReflTransGen (interiorAdj G r) x y →
      Relation.ReflTransGen G_mod.toSimpleGraph.Adj x y := by
    intro x y hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih => exact ih.tail (hint_to_mod hab)
  -- Active vertex universe `U` for `G_mod`.
  let U : Finset (Buyer ⊕ Title) :=
    ((R_buyers.erase r).image Sum.inl) ∪ (R_titles.image Sum.inr)
  have hU_card : U.card ≤ R_buyers.card + R_titles.card := by
    calc U.card
        ≤ ((R_buyers.erase r).image (Sum.inl : Buyer → Buyer ⊕ Title)).card +
            (R_titles.image (Sum.inr : Title → Buyer ⊕ Title)).card :=
          Finset.card_union_le _ _
      _ ≤ (R_buyers.erase r).card + R_titles.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ R_buyers.card + R_titles.card :=
          Nat.add_le_add (Finset.card_erase_le) le_rfl
  have hU_closed : ∀ ⦃x y : Buyer ⊕ Title⦄,
      G_mod.toSimpleGraph.Adj x y → x ∈ U → y ∈ U := by
    intro x y hadj _
    cases x with
    | inl i =>
        cases y with
        | inl _ => simp [BipOpenGraph.toSimpleGraph] at hadj
        | inr l =>
            have hlR : l ∈ R_titles := (hSupp (i, l) (hGmod_sub hadj)).2
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlR)
    | inr l =>
        cases y with
        | inl i =>
            have hiR : i ∈ R_buyers := (hSupp (i, l) (hGmod_sub hadj)).1
            have hir : i ≠ r := hGmod_no_r (i, l) hadj
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hir, hiR⟩))
        | inr _ => simp [BipOpenGraph.toSimpleGraph] at hadj
  let redLeaves : Finset (Buyer ⊕ Title) :=
    selected.image (fun s => Sum.inr (head s))
  let blueHeads : Finset Title :=
    (G.neighbors r).filter (fun l => color l = false)
  let blueVerts : Finset (Buyer ⊕ Title) :=
    blueHeads.image Sum.inr
  have hred_card : redLeaves.card = selected.card := by
    apply Finset.card_image_of_injective
    intro s₁ s₂ h
    exact hHeadInj (Sum.inr.inj h)
  have hred_sub_U : redLeaves ⊆ U := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
    have hlR : head s ∈ R_titles := (hSupp (r, head s) (hHeadMem s)).2
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlR)
  have hblue_sub_U : blueVerts ⊆ U := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
    have hl_edge : (r, l) ∈ G.edges := G.mem_neighbors.mp (Finset.mem_filter.mp hl).1
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hSupp (r, l) hl_edge).2)
  have hdisj_rb : Disjoint redLeaves blueVerts := by
    rw [Finset.disjoint_left]
    intro v hvr hvb
    rcases Finset.mem_image.mp hvr with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hvb with ⟨l, hl, heq⟩
    have hle : l = head s := Sum.inr.inj heq
    subst hle
    have hred : color (head s) = true := (Finset.mem_filter.mp hs).2.1
    have hblue : color (head s) = false := (Finset.mem_filter.mp hl).2
    rw [hred] at hblue; cases hblue
  have hreach_blue : ∀ x ∈ redLeaves,
      ∃ b ∈ blueVerts, Relation.ReflTransGen G_mod.toSimpleGraph.Adj x b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    obtain ⟨hs_usable, _, hcol_exit⟩ := Finset.mem_filter.mp hs
    obtain ⟨hex_ne_r, hex_path, hex_edge, hex_inN, _⟩ := hexit_spec s hs_usable
    refine ⟨Sum.inr (exitHead s),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hex_inN, hcol_exit⟩), ?_⟩
    have hstep1 : G_mod.toSimpleGraph.Adj (Sum.inr (head s)) (Sum.inl (witness s)) := by
      show (witness s, head s) ∈ G_mod.edges
      exact Finset.mem_filter.mpr
        ⟨hWitMem s, hWitNe s, Or.inr (Or.inr ⟨s, hs, rfl, rfl⟩)⟩
    have hstep2 := hint_refl_to_mod hex_path
    have hstep3 : G_mod.toSimpleGraph.Adj (Sum.inl (exitBuyer s)) (Sum.inr (exitHead s)) := by
      show (exitBuyer s, exitHead s) ∈ G_mod.edges
      exact Finset.mem_filter.mpr
        ⟨hex_edge, hex_ne_r, Or.inr (Or.inl ⟨hex_inN, hcol_exit⟩)⟩
    exact ((Relation.ReflTransGen.single hstep1).trans hstep2).tail hstep3
  have hadj_symm : ∀ ⦃x y : Buyer ⊕ Title⦄,
      G_mod.toSimpleGraph.Adj x y → G_mod.toSimpleGraph.Adj y x :=
    fun _ _ h => h.symm
  obtain ⟨c, paths, h2c, _, hstart_red, hfinish_rb, hpaths_disj, hend_inj, hsum_pedges⟩ :=
    forest_pair_red_blue hadj_symm redLeaves.card le_rfl hU_closed hred_sub_U hblue_sub_U
      hdisj_rb hreach_blue
  have husable_le_8c : usable.card ≤ 8 * c := by
    rw [hred_card] at h2c; omega
  -- Extract the designated angle `s_q ∈ selected` and terminal head `h₂_q ∈ G.neighbors r`
  -- for each paired path `q : Fin c`.
  have hstart_angle : ∀ q : Fin c,
      ∃ s ∈ selected, (paths q).start = Sum.inr (head s) := by
    intro q
    rcases Finset.mem_image.mp (hstart_red q) with ⟨s, hs, heq⟩
    exact ⟨s, hs, heq.symm⟩
  let angleFn (q : Fin c) : Fin m := Classical.choose (hstart_angle q)
  have hangle_sel : ∀ q : Fin c, angleFn q ∈ selected :=
    fun q => (Classical.choose_spec (hstart_angle q)).1
  have hangle_start : ∀ q : Fin c, (paths q).start = Sum.inr (head (angleFn q)) :=
    fun q => (Classical.choose_spec (hstart_angle q)).2
  have hangle_inj : Function.Injective angleFn := by
    intro q₁ q₂ heq
    have hst : (paths q₁).start = (paths q₂).start := by
      rw [hangle_start q₁, hangle_start q₂, heq]
    have hinj := hend_inj (a₁ := (q₁, false)) (a₂ := (q₂, false)) hst
    exact (Prod.mk.inj hinj).1
  let whichAngle : Fin c ↪ Fin m := ⟨angleFn, hangle_inj⟩
  have hfinish_head : ∀ q : Fin c,
      ∃ h₂ ∈ G.neighbors r, (paths q).finish = Sum.inr h₂ := by
    intro q
    rcases Finset.mem_union.mp (hfinish_rb q) with hr_mem | hb_mem
    · rcases Finset.mem_image.mp hr_mem with ⟨s, _, heq⟩
      exact ⟨head s, G.mem_neighbors.mpr (hHeadMem s), heq.symm⟩
    · rcases Finset.mem_image.mp hb_mem with ⟨l, hl, heq⟩
      exact ⟨l, (Finset.mem_filter.mp hl).1, heq.symm⟩
  let term₂ (q : Fin c) : Title := Classical.choose (hfinish_head q)
  have hterm₂_inN : ∀ q : Fin c, term₂ q ∈ G.neighbors r :=
    fun q => (Classical.choose_spec (hfinish_head q)).1
  have hterm₂_finish : ∀ q : Fin c, (paths q).finish = Sum.inr (term₂ q) :=
    fun q => (Classical.choose_spec (hfinish_head q)).2
  let termTitle (p : Fin c × Bool) : Title :=
    if p.2 then term₂ p.1 else head (angleFn p.1)
  have htermTitle_inj : Function.Injective termTitle := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
    have hend_eq : (if b₁ then (paths q₁).finish else (paths q₁).start) =
        (if b₂ then (paths q₂).finish else (paths q₂).start) := by
      cases b₁ <;> cases b₂ <;>
        simp [hangle_start, hterm₂_finish, termTitle] at heq ⊢ <;> exact heq
    exact hend_inj hend_eq
  have htermTitle_inR : ∀ p : Fin c × Bool, termTitle p ∈ R_titles := by
    rintro ⟨q, b⟩
    cases b
    · exact (hSupp (r, head (angleFn q)) (hHeadMem (angleFn q))).2
    · exact (hSupp (r, term₂ q) (G.mem_neighbors.mp (hterm₂_inN q))).2
  have h2c_le_Rtitles : 2 * c ≤ R_titles.card := by
    have himg_sub : Finset.univ.image termTitle ⊆ R_titles := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨p, _, rfl⟩
      exact htermTitle_inR p
    have himg_card : (Finset.univ.image termTitle).card = 2 * c := by
      rw [Finset.card_image_of_injective _ htermTitle_inj]
      simp [mul_comm]
    rw [← himg_card]
    exact Finset.card_le_card himg_sub
  -- Close each `paths q` through `r`.
  have hclose_all : ∀ q : Fin c,
      ∃ C : AltCycle G,
        ∃ h2 : 2 ≤ C.len,
        C.buyer ⟨0, by omega⟩ = r ∧
        C.title ⟨0, by omega⟩ = head (whichAngle q) ∧
        C.buyer (C.next ⟨0, by omega⟩) = witness (whichAngle q) ∧
        (∀ e ∈ C.edgeSet,
          (e = (r, head (angleFn q)) ∨ e = (r, term₂ q)) ∨
          (e.1 ≠ r ∧ s(Sum.inl e.1, Sum.inr e.2) ∈ (paths q).edges)) ∧
        2 * C.len ≤ (paths q).edges.card + 2 := by
    intro q
    have hh_ne : head (angleFn q) ≠ term₂ q := by
      intro heq
      have hinj := htermTitle_inj (a₁ := (q, false)) (a₂ := (q, true)) heq
      simp at hinj
    obtain ⟨C, h2, hb0, ht0, hfirst_mod, hedge_c, hlen_b⟩ :=
      close_path_through_ref hGmod_sub hGmod_no_r (paths q) hh_ne
        (hangle_start q) (hterm₂_finish q) (hHeadMem (angleFn q))
        (G.mem_neighbors.mp (hterm₂_inN q))
    have hwit : C.buyer (C.next ⟨0, by omega⟩) = witness (whichAngle q) :=
      hGmod_leaf (angleFn q) (hangle_sel q) _ hfirst_mod
    exact ⟨C, h2, hb0, ht0, hwit, hedge_c, hlen_b⟩
  let cycles (q : Fin c) : AltCycle G := Classical.choose (hclose_all q)
  have hcycles_spec : ∀ q : Fin c,
      ∃ h2 : 2 ≤ (cycles q).len,
        (cycles q).buyer ⟨0, by omega⟩ = r ∧
        (cycles q).title ⟨0, by omega⟩ = head (whichAngle q) ∧
        (cycles q).buyer ((cycles q).next ⟨0, by omega⟩) = witness (whichAngle q) ∧
        (∀ e ∈ (cycles q).edgeSet,
          (e = (r, head (angleFn q)) ∨ e = (r, term₂ q)) ∨
          (e.1 ≠ r ∧ s(Sum.inl e.1, Sum.inr e.2) ∈ (paths q).edges)) ∧
        2 * (cycles q).len ≤ (paths q).edges.card + 2 :=
    fun q => Classical.choose_spec (hclose_all q)
  refine ⟨c, cycles, whichAngle, husable_le_8c, by omega, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨h2, hb0, ht0, hwit, _, _⟩ := hcycles_spec q
    exact ⟨h2, hb0, ht0, hwit⟩
  · intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, _, _, _, hc₁, _⟩ := hcycles_spec q₁
    obtain ⟨_, _, _, _, hc₂, _⟩ := hcycles_spec q₂
    rcases hc₁ e he₁ with (rfl | rfl) | ⟨her₁, hpe₁⟩
    · rcases hc₂ _ he₂ with (heq | heq) | ⟨her₂, _⟩
      · have hinj := htermTitle_inj (a₁ := (q₁, false)) (a₂ := (q₂, false)) (Prod.mk.inj heq).2
        exact hne (Prod.mk.inj hinj).1
      · have hinj := htermTitle_inj (a₁ := (q₁, false)) (a₂ := (q₂, true)) (Prod.mk.inj heq).2
        exact hne (Prod.mk.inj hinj).1
      · exact her₂ rfl
    · rcases hc₂ _ he₂ with (heq | heq) | ⟨her₂, _⟩
      · have hinj := htermTitle_inj (a₁ := (q₁, true)) (a₂ := (q₂, false)) (Prod.mk.inj heq).2
        exact hne (Prod.mk.inj hinj).1
      · have hinj := htermTitle_inj (a₁ := (q₁, true)) (a₂ := (q₂, true)) (Prod.mk.inj heq).2
        exact hne (Prod.mk.inj hinj).1
      · exact her₂ rfl
    · rcases hc₂ e he₂ with (rfl | rfl) | ⟨_, hpe₂⟩
      · exact her₁ rfl
      · exact her₁ rfl
      · exact Finset.disjoint_left.mp (hpaths_disj hne) hpe₁ hpe₂
  · calc (∑ q : Fin c, 2 * (cycles q).len)
        ≤ ∑ q : Fin c, ((paths q).edges.card + 2) :=
          Finset.sum_le_sum fun q _ => (hcycles_spec q).2.2.2.2.2
      _ = (∑ q : Fin c, (paths q).edges.card) + 2 * c := by
          rw [Finset.sum_add_distrib]
          simp [mul_comm]
      _ ≤ U.card + 2 * c := Nat.add_le_add hsum_pedges le_rfl
      _ ≤ (R_buyers.card + R_titles.card) + R_titles.card :=
          Nat.add_le_add hU_card h2c_le_Rtitles
      _ = R_buyers.card + 2 * R_titles.card := by omega

/-- Helper: walking in `G - {head s}` from a non-head vertex `x ≠ Sum.inl r` to `Sum.inl r`
hits a first head `h_exit ∈ G.neighbors r` (`h_exit ≠ head s`) via an `interiorAdj G r` prefix. -/
private lemma walk_to_ref_hits_head {Buyer Title : Type*}
    [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {r : Buyer} {l₀ : Title}
    {x y : { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }}
    (w : (G.toSimpleGraph.induce { z : Buyer ⊕ Title | z ≠ Sum.inr l₀ }).Walk x y)
    (hy : y.1 = Sum.inl r)
    (hxr : x.1 ≠ Sum.inl r)
    (hxN : ∀ l ∈ G.neighbors r, x.1 ≠ Sum.inr l) :
    ∃ (i_exit : Buyer) (h_exit : Title),
      i_exit ≠ r ∧
      Relation.ReflTransGen (interiorAdj G r) x.1 (Sum.inl i_exit) ∧
      (i_exit, h_exit) ∈ G.edges ∧
      h_exit ∈ G.neighbors r ∧
      h_exit ≠ l₀ := by
  induction w with
  | nil => exact False.elim (hxr hy)
  | @cons a b c hadj w' ih =>
      have hadjG : G.toSimpleGraph.Adj a.1 b.1 := hadj
      by_cases hbr : b.1 = Sum.inl r
      · exfalso
        rw [hbr] at hadjG
        cases ha : a.1 with
        | inl _ => rw [ha] at hadjG; simp [BipOpenGraph.toSimpleGraph] at hadjG
        | inr l =>
            rw [ha] at hadjG
            exact hxN l (G.mem_neighbors.mpr hadjG) ha
      · by_cases hbN : ∃ h_exit ∈ G.neighbors r, b.1 = Sum.inr h_exit
        · rcases hbN with ⟨h_exit, hh_mem, hb_eq⟩
          have hh_ne : h_exit ≠ l₀ := fun heq => b.2 (hb_eq.trans (congrArg Sum.inr heq))
          rw [hb_eq] at hadjG
          cases ha : a.1 with
          | inr _ => rw [ha] at hadjG; simp [BipOpenGraph.toSimpleGraph] at hadjG
          | inl i_exit =>
              rw [ha] at hadjG hxr
              have hi_ne : i_exit ≠ r := fun h => hxr (congrArg Sum.inl h)
              exact ⟨i_exit, h_exit, hi_ne, Relation.ReflTransGen.refl, hadjG, hh_mem, hh_ne⟩
        · push Not at hbN
          have hint : interiorAdj G r a.1 b.1 :=
            ⟨hadjG, hxr, hbr, fun l hl => ⟨hxN l hl, hbN l hl⟩⟩
          obtain ⟨i_exit, h_exit, hi_ne, hpath, hedge, hh_mem, hh_ne⟩ :=
            ih hy hbr hbN
          exact ⟨i_exit, h_exit, hi_ne, Relation.ReflTransGen.head hint hpath,
            hedge, hh_mem, hh_ne⟩

/-- In an elementary open graph `G`, **every** designated angle `s : Fin m` at a neighbor of `r`
is usable (Appendix E.1, p. 45, lines 2394–2396). -/
lemma isUsableAngle_of_isElementary {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hElem : G.IsElementary)
    (r : Buyer) {m : ℕ} (head : Fin m → Title)
    (witness : Fin m → Buyer) (hWitNe : ∀ s : Fin m, witness s ≠ r) (s : Fin m) :
    IsUsableAngle G r head witness s := by
  let u : { z : Buyer ⊕ Title | z ≠ Sum.inr (head s) } := ⟨Sum.inl (witness s), by simp⟩
  let v : { z : Buyer ⊕ Title | z ≠ Sum.inr (head s) } := ⟨Sum.inl r, by simp⟩
  obtain ⟨w⟩ := (hElem.preconnected_delete_title (head s)) u v
  exact walk_to_ref_hits_head w rfl
    (fun h => hWitNe s (Sum.inl.inj h))
    (fun _ _ h => by cases h)

/-- **Lemma E.1 — Full Elementary Graph Case** (`res:E.1`, p. 45, lines 2385–2388 & 2394–2396):
Given `m` designated angles `(r - head s - witness s)` at distinct heads of `r` (`witness s ≠ r`)
in an elementary open graph `G`, there exist `c` pairwise edge-disjoint simple cycles
`cycles : Fin c → AltCycle G` and `whichAngle : Fin c ↪ Fin m` such that `m ≤ 8 * c`
(`(m + 7) / 8 ≤ c`), each cycle uses its designated angle, and the total number of cycle edges is
at most `Fintype.card Buyer + 2 * Fintype.card Title` (`= 3 * k` when `|Buyer| = |Title| = k`). -/
theorem lemma_E1_full {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary) (r : Buyer)
    {m : ℕ} (head : Fin m → Title) (hHeadInj : Function.Injective head)
    (hHeadMem : ∀ s : Fin m, (r, head s) ∈ G.edges)
    (witness : Fin m → Buyer)
    (hWitNe : ∀ s : Fin m, witness s ≠ r)
    (hWitMem : ∀ s : Fin m, (witness s, head s) ∈ G.edges) :
    ∃ (c : ℕ) (cycles : Fin c → AltCycle G) (whichAngle : Fin c ↪ Fin m),
      m ≤ 8 * c ∧
      (m + 7) / 8 ≤ c ∧
      (∀ q : Fin c, ∃ h2 : 2 ≤ (cycles q).len,
        (cycles q).buyer ⟨0, by omega⟩ = r ∧
        (cycles q).title ⟨0, by omega⟩ = head (whichAngle q) ∧
        (cycles q).buyer ((cycles q).next ⟨0, by omega⟩) = witness (whichAngle q)) ∧
      Pairwise (fun q₁ q₂ : Fin c => Disjoint (cycles q₁).edgeSet (cycles q₂).edgeSet) ∧
      (∑ q : Fin c, 2 * (cycles q).len) ≤ Fintype.card Buyer + 2 * Fintype.card Title := by
  have hUsable : ∀ s ∈ (Finset.univ : Finset (Fin m)), IsUsableAngle G r head witness s :=
    fun s _ => isUsableAngle_of_isElementary hElem r head witness hWitNe s
  obtain ⟨c, cycles, whichAngle, h8, hceil, hangle, hdisj, hlen⟩ :=
    packCyclesOfUsable G r Finset.univ Finset.univ
      (fun e _ => ⟨Finset.mem_univ e.1, Finset.mem_univ e.2⟩)
      head hHeadInj hHeadMem witness hWitNe hWitMem Finset.univ hUsable
  refine ⟨c, cycles, whichAngle, by simpa using h8, by simpa using hceil, hangle, hdisj,
    by simpa using hlen⟩

/-- **Lemma E.1 — Heavy-Component Subgraph Case** (`res:E.1`, p. 45, lines 1011–1017, 2388–2391,
and 2396–2400):
In the subgraph `G` of a heavy component on `R_buyers` (`R_buyers.card ≤ K`) and its neighboring
titles `R_titles`, where every heavy title `l ∈ heavyTitles` has at least `d > 0` readers in `G`
and every designated reader `witness s` has a second heavy incidence `(witness s, l₂) ∈ G.edges`
(`l₂ ∈ heavyTitles`, `l₂ ≠ head s`), at most `K / d` designated angles fail usability, yielding
`c` pairwise edge-disjoint simple cycles with `m - K / d ≤ 8 * c` and total edge count at most
`R_buyers.card + 2 * R_titles.card`. -/
theorem lemma_E1_heavy {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (r : Buyer)
    (R_buyers : Finset Buyer) (R_titles : Finset Title)
    (hSupp : ∀ e ∈ G.edges, e.1 ∈ R_buyers ∧ e.2 ∈ R_titles)
    {K d : ℕ} (hK : R_buyers.card ≤ K) (hd : 0 < d)
    (heavyTitles : Finset Title)
    (hHeavyDeg : ∀ l ∈ heavyTitles, d ≤ (G.readers l).card)
    {m : ℕ} (head : Fin m → Title) (hHeadInj : Function.Injective head)
    (hHeadMem : ∀ s : Fin m, (r, head s) ∈ G.edges)
    (witness : Fin m → Buyer)
    (hWitNe : ∀ s : Fin m, witness s ≠ r)
    (hWitMem : ∀ s : Fin m, (witness s, head s) ∈ G.edges)
    (hSecondHeavy : ∀ s : Fin m,
      ∃ l₂ ∈ heavyTitles, l₂ ≠ head s ∧ (witness s, l₂) ∈ G.edges) :
    ∃ (c : ℕ) (cycles : Fin c → AltCycle G) (whichAngle : Fin c ↪ Fin m),
      m - K / d ≤ 8 * c ∧
      (∀ q : Fin c, ∃ h2 : 2 ≤ (cycles q).len,
        (cycles q).buyer ⟨0, by omega⟩ = r ∧
        (cycles q).title ⟨0, by omega⟩ = head (whichAngle q) ∧
        (cycles q).buyer ((cycles q).next ⟨0, by omega⟩) = witness (whichAngle q)) ∧
      Pairwise (fun q₁ q₂ : Fin c => Disjoint (cycles q₁).edgeSet (cycles q₂).edgeSet) ∧
      (∑ q : Fin c, 2 * (cycles q).len) ≤ R_buyers.card + 2 * R_titles.card := by
  classical
  let usable : Finset (Fin m) :=
    Finset.univ.filter (fun s => IsUsableAngle G r head witness s)
  let failed : Finset (Fin m) :=
    Finset.univ.filter (fun s => ¬ IsUsableAngle G r head witness s)
  have hpart_card : usable.card + failed.card = m := by
    have hunion : usable ∪ failed = (Finset.univ : Finset (Fin m)) := by
      ext s; simp only [usable, failed, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    have hdisj_uf : Disjoint usable failed := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj_uf, hunion, Finset.card_univ, Fintype.card_fin]
  -- Each failed angle `s ∈ failed` identifies an `interiorAdj G r`-reachable buyer component of
  -- size at least `d` inside `R_buyers`.
  let comp (s : Fin m) : Finset Buyer :=
    R_buyers.filter (fun u =>
      Relation.ReflTransGen (interiorAdj G r) (Sum.inl (witness s)) (Sum.inl u))
  have hcomp_size : ∀ s ∈ failed, d ≤ (comp s).card := by
    intro s hs
    have hnot_use : ¬ IsUsableAngle G r head witness s := (Finset.mem_filter.mp hs).2
    obtain ⟨l₂, hl₂_heavy, hl₂_ne, hwit_l₂⟩ := hSecondHeavy s
    have hl₂_notN : l₂ ∉ G.neighbors r := by
      intro hl₂N
      exact hnot_use ⟨witness s, l₂, hWitNe s, Relation.ReflTransGen.refl, hwit_l₂, hl₂N, hl₂_ne⟩
    have hreaders_sub : G.readers l₂ ⊆ comp s := by
      intro u hu
      have hu_edge : (u, l₂) ∈ G.edges := G.mem_readers.mp hu
      have hu_R : u ∈ R_buyers := (hSupp (u, l₂) hu_edge).1
      have hu_ne_r : u ≠ r := fun heq =>
        hl₂_notN (G.mem_neighbors.mpr (heq ▸ hu_edge))
      have hint1 : interiorAdj G r (Sum.inl (witness s)) (Sum.inr l₂) :=
        ⟨hwit_l₂, fun h => hWitNe s (Sum.inl.inj h), by simp,
          fun l hl => ⟨by simp, fun h => hl₂_notN (Sum.inr.inj h ▸ hl)⟩⟩
      have hint2 : interiorAdj G r (Sum.inr l₂) (Sum.inl u) :=
        ⟨hu_edge, by simp, fun h => hu_ne_r (Sum.inl.inj h),
          fun l hl => ⟨fun h => hl₂_notN (Sum.inr.inj h ▸ hl), by simp⟩⟩
      exact Finset.mem_filter.mpr
        ⟨hu_R, (Relation.ReflTransGen.single hint1).tail hint2⟩
    exact (hHeavyDeg l₂ hl₂_heavy).trans (Finset.card_le_card hreaders_sub)
  have hrefl_symm : ∀ {x y : Buyer ⊕ Title},
      Relation.ReflTransGen (interiorAdj G r) x y →
      Relation.ReflTransGen (interiorAdj G r) y x := by
    intro x y hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
        exact (Relation.ReflTransGen.single (interiorAdj_symm G r hab)).trans ih
  have hcomp_disj : ∀ s₁ ∈ failed, ∀ s₂ ∈ failed, s₁ ≠ s₂ → Disjoint (comp s₁) (comp s₂) := by
    intro s₁ hs₁ s₂ _ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hnot₁ : ¬ IsUsableAngle G r head witness s₁ := (Finset.mem_filter.mp hs₁).2
    have hp₁ := (Finset.mem_filter.mp hu₁).2
    have hp₂ := (Finset.mem_filter.mp hu₂).2
    have hp₁₂ : Relation.ReflTransGen (interiorAdj G r)
        (Sum.inl (witness s₁)) (Sum.inl (witness s₂)) :=
      hp₁.trans (hrefl_symm hp₂)
    exact hnot₁ ⟨witness s₂, head s₂, hWitNe s₂, hp₁₂, hWitMem s₂,
      G.mem_neighbors.mpr (hHeadMem s₂), fun heq => hne (hHeadInj heq.symm)⟩
  have hfailed_mul : failed.card * d ≤ K := by
    have hbiU_sub : failed.biUnion comp ⊆ R_buyers := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨s, _, hus⟩
      exact (Finset.mem_filter.mp hus).1
    have hbiU_card : (failed.biUnion comp).card = ∑ s ∈ failed, (comp s).card :=
      Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne => hcomp_disj s₁ hs₁ s₂ hs₂ hne
    calc failed.card * d
        = ∑ _s ∈ failed, d := by simp
      _ ≤ ∑ s ∈ failed, (comp s).card := Finset.sum_le_sum hcomp_size
      _ = (failed.biUnion comp).card := hbiU_card.symm
      _ ≤ R_buyers.card := Finset.card_le_card hbiU_sub
      _ ≤ K := hK
  have hfailed_le : failed.card ≤ K / d := (Nat.le_div_iff_mul_le hd).mpr hfailed_mul
  obtain ⟨c, cycles, whichAngle, husable_le, _, hangle, hdisj, hlen⟩ :=
    packCyclesOfUsable G r R_buyers R_titles hSupp head hHeadInj hHeadMem witness hWitNe hWitMem
      usable (fun s hs => (Finset.mem_filter.mp hs).2)
  exact ⟨c, cycles, whichAngle, by omega, hangle, hdisj, hlen⟩

/-! ### What a Packed Cycle Can Certify (Appendix E.1, p. 46, lines 2417–2424) -/

/-- Effect of flipping a single pair `s` (`e' = Function.update e s (!e s)`) on `C.altSum` for
`pairTable base z site₁ site₂`:
if `site₁` and `site₂` are arbitrary, flipping `s` changes `C.altSum` by `±` the net alternating
score of `z s` at `site₁ s` minus `site₂ s` along `C`. -/
lemma altSum_pairTable_flip {Buyer Title : Type*} [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (C : AltCycle G)
    {m : ℕ} (base : Buyer → Title → ℝ) (z : Fin m → Buyer → ℝ)
    (site₁ site₂ : Fin m → Title) (e : Fin m → Bool) (s : Fin m) :
    C.altSum (pairTable base z site₁ site₂ (Function.update e s (!e s))) -
      C.altSum (pairTable base z site₁ site₂ e) =
    (if e s then -1 else 1) *
      ∑ u : Fin C.len,
        ((if C.title u = site₁ s then z s (C.buyer u) - z s (C.buyer (C.next u)) else 0) -
         (if C.title u = site₂ s then z s (C.buyer u) - z s (C.buyer (C.next u)) else 0)) := by
  classical
  unfold AltCycle.altSum pairTable
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdiff : ∀ i : Buyer,
      (base i (C.title u) + ∑ r : Fin m,
        if Function.update e s (!e s) r then
          (if C.title u = site₁ r then z r i else 0) -
            (if C.title u = site₂ r then z r i else 0)
        else 0) -
      (base i (C.title u) + ∑ r : Fin m,
        if e r then
          (if C.title u = site₁ r then z r i else 0) -
            (if C.title u = site₂ r then z r i else 0)
        else 0) =
      (if e s then -1 else 1) *
        ((if C.title u = site₁ s then z s i else 0) -
         (if C.title u = site₂ s then z s i else 0)) := by
    intro i
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · simp only [Function.update_self]
      cases e s <;> simp
    · intro r _ hrs
      simp [Function.update_of_ne hrs]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  have h1 := hdiff (C.buyer u)
  have h2 := hdiff (C.buyer (C.next u))
  have hrearr :
      ((base (C.buyer u) (C.title u) + ∑ r : Fin m,
          if Function.update e s (!e s) r then
            (if C.title u = site₁ r then z r (C.buyer u) else 0) -
              (if C.title u = site₂ r then z r (C.buyer u) else 0)
          else 0) -
        (base (C.buyer (C.next u)) (C.title u) + ∑ r : Fin m,
          if Function.update e s (!e s) r then
            (if C.title u = site₁ r then z r (C.buyer (C.next u)) else 0) -
              (if C.title u = site₂ r then z r (C.buyer (C.next u)) else 0)
          else 0)) -
      ((base (C.buyer u) (C.title u) + ∑ r : Fin m,
          if e r then
            (if C.title u = site₁ r then z r (C.buyer u) else 0) -
              (if C.title u = site₂ r then z r (C.buyer u) else 0)
          else 0) -
        (base (C.buyer (C.next u)) (C.title u) + ∑ r : Fin m,
          if e r then
            (if C.title u = site₁ r then z r (C.buyer (C.next u)) else 0) -
              (if C.title u = site₂ r then z r (C.buyer (C.next u)) else 0)
          else 0)) =
      (if e s then -1 else 1) *
        (((if C.title u = site₁ s then z s (C.buyer u) else 0) -
          (if C.title u = site₂ s then z s (C.buyer u) else 0)) -
         ((if C.title u = site₁ s then z s (C.buyer (C.next u)) else 0) -
          (if C.title u = site₂ s then z s (C.buyer (C.next u)) else 0))) := by
    linarith
  rw [hrearr]
  congr 1
  split_ifs <;> ring

/-- **What a packed cycle can certify** (Appendix E.1, p. 46, lines 2417–2424):
Given `c` pairwise edge-disjoint cycles `cycles : Fin c → AltCycle G` of total edge count at most
`B` on `k = Fintype.card Title` titles (`[Nonempty Title]`) and `c` piece pairs `z` with
disagreement at least `g > 0` at each cycle's `u = 0` angle:
1. Discarding the at most `B / (2 * k)` cycles that meet every title leaves at least
   `c - B / (2 * k)` cycles, for each of which we place arm 1 at `(cycles q).title 0` and arm 2 at
   a title outside `cycles q` (parking discarded pairs at `depot`), **before** `base` or later
   common-reader grants `grant : Title → ℝ` are known.
2. For any `base` and `grant`, there exists an orientation `e : Fin c → Bool` such that for any
   matching `M` of row shortfall at most `err ≤ g / (16 * k)` on
   `A i l := pairTable base z site₁ site₂ e i l + grant l`, there is a set `E ⊆ G.edges` of
   pairwise distinct open incidences with `c - B / (2 * k) ≤ 2 * E.card` such that
   `g / (8 * k) ≤ A i (M i) - A i l` for every `(i, l) ∈ E`. -/
theorem certify_packed_cycles {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] [Nonempty Title]
    (G : BipOpenGraph Buyer Title)
    {c B : ℕ} (cycles : Fin c → AltCycle G)
    (hDisj : Pairwise (fun q₁ q₂ : Fin c => Disjoint (cycles q₁).edgeSet (cycles q₂).edgeSet))
    (hTotal : (∑ q : Fin c, 2 * (cycles q).len) ≤ B)
    (depot : Title)
    (z : Fin c → Buyer → ℝ) {g : ℝ} (hg : 0 < g)
    (hAngleGap : ∀ q : Fin c,
      g ≤ |z q ((cycles q).buyer ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cycles q).hlen⟩) -
           z q ((cycles q).buyer
             ((cycles q).next ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cycles q).hlen⟩))|) :
    let k := Fintype.card Title
    ∃ (site₁ site₂ : Fin c → Title),
      ∀ (base : Buyer → Title → ℝ) (grant : Title → ℝ),
        ∃ e : Fin c → Bool,
          ∀ (M : Buyer ≃ Title) {err : ℝ},
            (∀ i : Buyer,
              G.rowShortfall (fun i' l' => pairTable base z site₁ site₂ e i' l' + grant l')
                M i ≤ err) →
            err ≤ g / (16 * (k : ℝ)) →
            ∃ E : Finset (Buyer × Title),
              E ⊆ G.edges ∧
              c - B / (2 * k) ≤ 2 * E.card ∧
              ∀ p ∈ E,
                g / (8 * (k : ℝ)) ≤
                  (pairTable base z site₁ site₂ e p.1 (M p.1) + grant (M p.1)) -
                  (pairTable base z site₁ site₂ e p.1 p.2 + grant p.2) := by
  classical
  intro k
  have hk_pos : 0 < k := Fintype.card_pos
  let kept : Finset (Fin c) :=
    Finset.univ.filter (fun q => (cycles q).len < k)
  let full : Finset (Fin c) :=
    Finset.univ.filter (fun q => ¬ ((cycles q).len < k))
  have hpart : kept.card + full.card = c := by
    have hunion : kept ∪ full = (Finset.univ : Finset (Fin c)) := by
      ext q; simp only [kept, full, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    have hdisj_kf : Disjoint kept full := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj_kf, hunion, Finset.card_univ, Fintype.card_fin]
  have hfull_le : full.card ≤ B / (2 * k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr
    calc full.card * (2 * k)
        = ∑ _q ∈ full, 2 * k := by simp
      _ ≤ ∑ q ∈ full, 2 * (cycles q).len := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hnot_lt : ¬ ((cycles q).len < k) := (Finset.mem_filter.mp hq).2
          omega
      _ ≤ ∑ q : Fin c, 2 * (cycles q).len :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ B := hTotal
  have hkept_ge : c - B / (2 * k) ≤ kept.card := by omega
  -- For each `q ∈ kept`, choose a title `mate q` outside `(cycles q).title`.
  have hex_outside : ∀ q ∈ kept, ∃ l : Title, ∀ u : Fin (cycles q).len, (cycles q).title u ≠ l := by
    intro q hq
    have hlt_k : (cycles q).len < k := (Finset.mem_filter.mp hq).2
    have hnot_univ : Finset.univ.image (cycles q).title ≠ (Finset.univ : Finset Title) := by
      intro heq
      have hc := congrArg Finset.card heq
      have hle : (Finset.univ.image (cycles q).title).card ≤ (cycles q).len := by
        simpa using (Finset.card_image_le (f := (cycles q).title) (s := Finset.univ))
      simp only [Finset.card_univ] at hc
      dsimp [k] at hlt_k
      omega
    have hex_not : ∃ l : Title, l ∉ Finset.univ.image (cycles q).title := by
      by_contra hall
      push Not at hall
      apply hnot_univ
      exact Finset.eq_univ_iff_forall.mpr hall
    rcases hex_not with ⟨l, hl⟩
    refine ⟨l, fun u heq => hl (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)⟩
  let site₁ (q : Fin c) : Title :=
    if q ∈ kept then
      (cycles q).title ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cycles q).hlen⟩
    else depot
  let site₂ (q : Fin c) : Title :=
    if hq : q ∈ kept then Classical.choose (hex_outside q hq) else depot
  refine ⟨site₁, site₂, ?_⟩
  intro base grant
  let tableFull (e : Fin c → Bool) (i : Buyer) (l : Title) : ℝ :=
    pairTable base z site₁ site₂ e i l + grant l
  let m' : ℕ := kept.card
  let emb : Fin m' ≃ { q : Fin c // q ∈ kept } := kept.equivFin.symm
  let liftE (e' : Fin m' → Bool) (q : Fin c) : Bool :=
    if hq : q ∈ kept then e' (emb.symm ⟨q, hq⟩) else false
  let cycSub (r : Fin m') : AltCycle G := cycles (emb r).1
  let tableSub (e' : Fin m' → Bool) : Buyer → Title → ℝ := tableFull (liftE e')
  have hlift_update : ∀ (e' : Fin m' → Bool) (r : Fin m'),
      liftE (Function.update e' r (!e' r)) =
        Function.update (liftE e') (emb r).1 (!(liftE e' (emb r).1)) := by
    intro e' r
    funext q
    by_cases hq : q = (emb r).1
    · subst hq
      have hmem := (emb r).2
      simp [liftE, hmem]
    · by_cases hmem : q ∈ kept
      · have hne_r : emb.symm ⟨q, hmem⟩ ≠ r := by
          intro heq
          apply hq
          have := congrArg (fun x => (emb x).1) heq
          simpa using this
        simp [liftE, hmem, hq, Function.update_of_ne hne_r]
      · simp [liftE, hmem, hq]
  have hflip_sub : ∀ (r : Fin m') (e' : Fin m' → Bool),
      g ≤ |(cycSub r).altSum (tableSub (Function.update e' r (!e' r))) -
           (cycSub r).altSum (tableSub e')| := by
    intro r e'
    let q : Fin c := (emb r).1
    have hq : q ∈ kept := (emb r).2
    have halt_grant : ∀ e : Fin c → Bool,
        (cycles q).altSum (tableFull e) =
          (cycles q).altSum (pairTable base z site₁ site₂ e) := by
      intro e
      have hfun : tableFull e = fun i l => pairTable base z site₁ site₂ e i l + 0 + grant l := by
        funext i l; dsimp [tableFull]; ring
      rw [hfun]
      exact (cycles q).altSum_add_row_col _ _ _
    dsimp [cycSub, tableSub]
    rw [halt_grant, halt_grant, hlift_update]
    change g ≤ |(cycles q).altSum
        (pairTable base z site₁ site₂ (Function.update (liftE e') q (!(liftE e' q)))) -
      (cycles q).altSum (pairTable base z site₁ site₂ (liftE e'))|
    rw [altSum_pairTable_flip]
    let u₀ : Fin (cycles q).len := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cycles q).hlen⟩
    have hsite₁_q : site₁ q = (cycles q).title u₀ := by simp [site₁, hq, u₀]
    have hsite₂_out : ∀ u : Fin (cycles q).len, (cycles q).title u ≠ site₂ q := by
      simp only [site₂, hq, ↓reduceDIte]
      exact Classical.choose_spec (hex_outside q hq)
    have hsum_single :
        (∑ u : Fin (cycles q).len,
          ((if (cycles q).title u = site₁ q then
              z q ((cycles q).buyer u) - z q ((cycles q).buyer ((cycles q).next u)) else 0) -
           (if (cycles q).title u = site₂ q then
              z q ((cycles q).buyer u) - z q ((cycles q).buyer ((cycles q).next u)) else 0))) =
        z q ((cycles q).buyer u₀) - z q ((cycles q).buyer ((cycles q).next u₀)) := by
      rw [Finset.sum_eq_single u₀]
      · simp [hsite₁_q, hsite₂_out u₀]
      · intro u _ hne_u
        have hne_t₁ : (cycles q).title u ≠ site₁ q := by
          rw [hsite₁_q]; exact fun h => hne_u ((cycles q).title_injective h)
        simp [hne_t₁, hsite₂_out u]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u₀))
    rw [hsum_single, abs_mul]
    have hsign : |(if liftE e' q then (-1 : ℝ) else 1)| = 1 := by
      cases liftE e' q <;> simp
    rw [hsign, one_mul]
    exact hAngleGap q
  obtain ⟨e'_opt, h2pass, _⟩ :=
    AltCycle.exists_orientation_half_cycles_pass cycSub tableSub hflip_sub
  let e_opt : Fin c → Bool := liftE e'_opt
  refine ⟨e_opt, ?_⟩
  intro M err hShort herr
  let passSub : Finset (Fin m') :=
    Finset.univ.filter (fun r => g / 2 ≤ |(cycSub r).altSum (tableSub e'_opt)|)
  have hDisjSub : Pairwise (fun r₁ r₂ : Fin m' => Disjoint (cycSub r₁).edgeSet (cycSub r₂).edgeSet) := by
    intro r₁ r₂ hne
    exact hDisj (fun h => hne (emb.injective (Subtype.ext h)))
  have hNomSub : ∀ r ∈ passSub, ∃ p ∈ (cycSub r).edgeSet,
      g / (8 * (k : ℝ)) ≤ tableFull e_opt p.1 (M p.1) - tableFull e_opt p.1 p.2 := by
    intro r hr
    have hpass_r : g / 2 ≤ |(cycSub r).altSum (tableFull e_opt)| :=
      (Finset.mem_filter.mp hr).2
    have hlen_le_k : (cycSub r).len ≤ k := (cycSub r).len_le_card_title
    exact (cycSub r).exists_edge_nomination_of_passing (tableFull e_opt) M hg hlen_le_k
      hShort herr hpass_r
  obtain ⟨E, hE_sub, hE_card, hE_prop⟩ :=
    AltCycle.distinct_nominated_edges cycSub hDisjSub passSub
      (fun p => g / (8 * (k : ℝ)) ≤ tableFull e_opt p.1 (M p.1) - tableFull e_opt p.1 p.2)
      hNomSub
  refine ⟨E, hE_sub, ?_, hE_prop⟩
  rw [← hE_card]
  dsimp [passSub] at hE_card ⊢
  dsimp [m'] at h2pass
  omega

end LemmaE1

/-! ## Appendix C.1: Placing Disagreements (Lemma C.2) -/

section LemmaC2

open scoped Classical

/-- Helper: restricting `pairTable` along an injective pair selection `sel : Fin r ↪ Fin m`
when all unselected pairs `s ∉ Set.range sel` are parked at `depot` (`site₁ s = site₂ s = depot`). -/
private lemma pairTable_eq_selected_subtable {Buyer Title : Type*} [DecidableEq Title]
    {m r : ℕ} (base : Buyer → Title → ℝ) (z : Fin m → Buyer → ℝ)
    (sel : Fin r ↪ Fin m) (frontSub mateSub : Fin r → Title) (depot : Title)
    (site₁ site₂ : Fin m → Title)
    (hsite₁_sel : ∀ p : Fin r, site₁ (sel p) = frontSub p)
    (hsite₂_sel : ∀ p : Fin r, site₂ (sel p) = mateSub p)
    (hparked : ∀ s : Fin m, (∀ p : Fin r, sel p ≠ s) → site₁ s = depot ∧ site₂ s = depot)
    (eSub : Fin r → Bool) (e : Fin m → Bool)
    (he_sel : ∀ p : Fin r, e (sel p) = eSub p) :
    pairTable base z site₁ site₂ e =
      pairTable base (fun p => z (sel p)) frontSub mateSub eSub := by
  classical
  funext i l
  unfold pairTable
  congr 1
  have hsub : Finset.univ.map sel ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [he_sel p, hsite₁_sel p, hsite₂_sel p]
  · intro s _ hs_not
    have hno : ∀ p : Fin r, sel p ≠ s := by
      intro p hp
      apply hs_not
      exact Finset.mem_map.mpr ⟨p, Finset.mem_univ p, hp⟩
    obtain ⟨h1, h2⟩ := hparked s hno
    rw [h1, h2, sub_self, ite_self]

/-- Helper: around a cycle of length `len ≥ 2`, buyer differences `δ u = f (buyer u) - f (buyer (next u))`
sum to zero, so there exists `u* ≠ 0` such that `|δ 0| ≤ |δ 0 - δ u*|`. -/
private lemma exists_opposing_cycle_title {Buyer Title : Type*}
    {G : BipOpenGraph Buyer Title} (C : AltCycle G) (h2 : 2 ≤ C.len) (f : Buyer → ℝ) :
    let u₀ : Fin C.len := ⟨0, by omega⟩
    ∃ u : Fin C.len, u ≠ u₀ ∧
      |f (C.buyer u₀) - f (C.buyer (C.next u₀))| ≤
        |(f (C.buyer u₀) - f (C.buyer (C.next u₀))) -
         (f (C.buyer u) - f (C.buyer (C.next u)))| := by
  intro u₀
  let δ (u : Fin C.len) : ℝ := f (C.buyer u) - f (C.buyer (C.next u))
  have hsum_zero : (∑ u : Fin C.len, δ u) = 0 := by
    dsimp [δ]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp C.next (fun u => f (C.buyer u)), sub_self]
  let rest : Finset (Fin C.len) := Finset.univ.erase u₀
  have hrest_ne : rest.Nonempty := by
    refine ⟨⟨1, h2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hv := congrArg Fin.val h
    simp [u₀] at hv
  have hrest_sum : (∑ u ∈ rest, (- δ u)) = δ u₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ δ (Finset.mem_univ u₀)
    rw [hsum_zero] at hsplit
    rw [Finset.sum_neg_distrib]
    dsimp [rest]
    linarith
  by_cases hnonneg : 0 ≤ δ u₀
  · have hex : ∃ u ∈ rest, 0 ≤ - δ u := by
      by_contra hnot
      push Not at hnot
      have hlt : (∑ u ∈ rest, (- δ u)) < ∑ _u ∈ rest, (0 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hrest_ne hnot
      rw [hrest_sum, Finset.sum_const_zero] at hlt
      linarith
    rcases hex with ⟨u, hu_mem, hu_ge⟩
    refine ⟨u, (Finset.mem_erase.mp hu_mem).1, ?_⟩
    change |δ u₀| ≤ |δ u₀ - δ u|
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith)]
    linarith
  · have hneg : δ u₀ < 0 := not_le.mp hnonneg
    have hex : ∃ u ∈ rest, - δ u ≤ 0 := by
      by_contra hnot
      push Not at hnot
      have hgt : (∑ _u ∈ rest, (0 : ℝ)) < ∑ u ∈ rest, (- δ u) :=
        Finset.sum_lt_sum_of_nonempty hrest_ne hnot
      rw [hrest_sum, Finset.sum_const_zero] at hgt
      linarith
    rcases hex with ⟨u, hu_mem, hu_le⟩
    refine ⟨u, (Finset.mem_erase.mp hu_mem).1, ?_⟩
    change |δ u₀| ≤ |δ u₀ - δ u|
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]
    linarith

/-- **Lemma C.2 (Placing disagreements)** (`res:C.2`, p. 37, lines 1940–1965):
Suppose `G` is elementary on `k` buyers and `k` titles (`Fintype.card Buyer = k`,
`Fintype.card Title = k`), and each of `m` pair differences `z : Fin m → Buyer → ℝ` has range at
least `g > 0` among the buyers. Put `t = min m (max_i deg(i))`.
Then destination sites `site₁ site₂ : Fin m → Title` can be fixed **without** knowing the
remaining entries `base : Buyer → Title → ℝ` of the placement table, such that for every `base`,
there exists an orientation `e : Fin m → Bool` for which, on `A := pairTable base z site₁ site₂ e`
with loss threshold `h_loss := g / (1000 * k^2)`:
* **either** at least `(t + 31) / 32` (`t ≤ 32 * lossEdges.card`, i.e., `Ω(t)`) distinct open
  incidences in `G.edges` have forcing loss at least `g / (1000 * k^2)`,
* **or** deleting all open edges of forcing loss at least `g / (1000 * k^2)` splits `G` into a
  balanced division (`HasDivision`, hence disconnecting the graph). -/
theorem lemma_C2 {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary)
    {k : ℕ} (hB : Fintype.card Buyer = k) (hT : Fintype.card Title = k)
    {m : ℕ} (z : Fin m → Buyer → ℝ) {g : ℝ} (hg : 0 < g)
    (hRange : ∀ s : Fin m, ∃ i₁ i₂ : Buyer, g ≤ z s i₂ - z s i₁) :
    let hM : G.perfectMatchings.Nonempty :=
      (hElem.nonempty_of_card_eq (hB.trans hT.symm)).2.2
    let t : ℕ := min m (Finset.univ.sup G.buyerDeg)
    let h_loss : ℝ := g / (1000 * (k : ℝ) ^ 2)
    ∃ (site₁ site₂ : Fin m → Title),
      ∀ base : Buyer → Title → ℝ,
        ∃ e : Fin m → Bool,
          let A := pairTable base z site₁ site₂ e
          t ≤ 32 * (G.edges.filter
              (fun p : Buyer × Title => G.HasForcingLossAtLeast hM A h_loss p.1 p.2)).card ∨
            (G.filterEdges
              (fun p : Buyer × Title => ¬ G.HasForcingLossAtLeast hM A h_loss p.1 p.2)).HasDivision := by
  classical
  intro hM t h_loss
  obtain ⟨hBuyerNe, hTitleNe, _⟩ := hElem.nonempty_of_card_eq (hB.trans hT.symm)
  have hk_pos_nat : 1 ≤ k := by
    have := @Fintype.card_pos _ _ hTitleNe; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hh_loss_pos : 0 < h_loss := by
    dsimp [h_loss]; positivity
  let depot : Title := @Classical.arbitrary Title hTitleNe
  by_cases ht0 : t = 0
  · refine ⟨fun _ => depot, fun _ => depot, fun _ => ⟨fun _ => false, Or.inl (by omega)⟩⟩
  · have ht_pos : 1 ≤ t := by omega
    have hm_pos : 1 ≤ m := le_trans ht_pos (Nat.min_le_left _ _)
    -- Range `≥ g > 0` on pair `0` implies at least 2 distinct buyers, hence `2 ≤ k`.
    have hk_two : 2 ≤ k := by
      rcases hRange ⟨0, by omega⟩ with ⟨i₁, i₂, hgap⟩
      have hne : i₁ ≠ i₂ := fun heq => by subst heq; linarith
      have hcard2 : 2 ≤ Fintype.card Buyer := by
        have hsub : ({i₁, i₂} : Finset Buyer) ⊆ Finset.univ := Finset.subset_univ _
        have hp := Finset.card_pair hne
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_univ] at hle
        omega
      omega
    let a : ℝ := g / (20 * (k : ℝ))
    have ha_pos : 0 < a := by dsimp [a]; positivity
    let isFlat (s : Fin m) (l : Title) : Prop :=
      ∀ u₁ ∈ G.readers l, ∀ u₂ ∈ G.readers l, |z s u₁ - z s u₂| ≤ a
    let idx (p : Fin t) : Fin m := p.castLE (Nat.min_le_left m _)
    have hidx_inj : Function.Injective idx :=
      fun _ _ h => Fin.ext (congrArg (fun x => x.val) h)
    let flatSet : Finset (Fin t) :=
      Finset.univ.filter (fun p => ∃ l : Title, isFlat (idx p) l)
    let nonFlatSet : Finset (Fin t) :=
      Finset.univ.filter (fun p => ¬ ∃ l : Title, isFlat (idx p) l)
    have hsplit_t : flatSet.card + nonFlatSet.card = t := by
      have hunion : flatSet ∪ nonFlatSet = (Finset.univ : Finset (Fin t)) := by
        ext p; simp only [flatSet, nonFlatSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint flatSet nonFlatSet := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    by_cases hcase1 : t ≤ 2 * flatSet.card
    · -- Case 1: At least half the pairs (`m₁ = flatSet.card`) have a flat mate (lines 1949–1955).
      let m₁ : ℕ := flatSet.card
      let emb₁ : Fin m₁ ≃ { p : Fin t // p ∈ flatSet } := flatSet.equivFin.symm
      let sel₁ : Fin m₁ ↪ Fin m :=
        ⟨fun r => idx (emb₁ r).1,
          fun r₁ r₂ h => emb₁.injective (Subtype.ext (hidx_inj h))⟩
      have hex_mate : ∀ r : Fin m₁, ∃ l : Title, isFlat (sel₁ r) l :=
        fun r => (Finset.mem_filter.mp (emb₁ r).2).2
      let mate₁ (r : Fin m₁) : Title := Classical.choose (hex_mate r)
      have hmate₁_flat : ∀ r : Fin m₁, isFlat (sel₁ r) (mate₁ r) :=
        fun r => Classical.choose_spec (hex_mate r)
      let M₀ : Buyer ≃ Title := Classical.choose hM
      have hM₀_mem : M₀ ∈ G.perfectMatchings := Classical.choose_spec hM
      have hM₀_edges : G.IsPerfectMatching M₀ := G.mem_perfectMatchings.mp hM₀_mem
      let v₁ (r : Fin m₁) : ℝ := z (sel₁ r) (M₀.symm (mate₁ r))
      have hv₁_bound : ∀ (r : Fin m₁), ∀ u ∈ G.readers (mate₁ r),
          |z (sel₁ r) u - v₁ r| ≤ a := by
        intro r u hu
        have hm_reader : M₀.symm (mate₁ r) ∈ G.readers (mate₁ r) := by
          rw [BipOpenGraph.mem_readers]
          simpa [M₀.apply_symm_apply] using hM₀_edges (M₀.symm (mate₁ r))
        exact hmate₁_flat r u hu (M₀.symm (mate₁ r)) hm_reader
      have hex_y : ∀ r : Fin m₁,
          ∃ y : ℝ,
            (∃ i₀ i₁ : Buyer, decide (y < z (sel₁ r) i₀) ≠ decide (y < z (sel₁ r) i₁)) ∧
            ∀ i : Buyer, g / (2 * (k : ℝ)) ≤ |z (sel₁ r) i - y| :=
        fun r => exists_widest_gap_midpoint hg hB.le (hRange (sel₁ r))
      let y₁ (r : Fin m₁) : ℝ := Classical.choose (hex_y r)
      have hy₁_nonconst : ∀ r : Fin m₁,
          ∃ i₀ i₁ : Buyer, decide (y₁ r < z (sel₁ r) i₀) ≠ decide (y₁ r < z (sel₁ r) i₁) :=
        fun r => (Classical.choose_spec (hex_y r)).1
      have hy₁_gap : ∀ (r : Fin m₁) (i : Buyer),
          g / (2 * (k : ℝ)) ≤ |z (sel₁ r) i - y₁ r| :=
        fun r i => (Classical.choose_spec (hex_y r)).2 i
      let bits₁ (r : Fin m₁) (i : Buyer) : Bool := decide (y₁ r < z (sel₁ r) i)
      -- Choose fallback titles distinct from `mate₁ r` (possible since `2 ≤ k = |Title|`).
      have hex_ne_title : ∀ l : Title, ∃ l' : Title, l' ≠ l := by
        intro l
        have hpos_er : 0 < ((Finset.univ : Finset Title).erase l).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hT]
          omega
        obtain ⟨l', hl'⟩ := Finset.card_pos.mp hpos_er
        exact ⟨l', (Finset.mem_erase.mp hl').1⟩
      let fb₁ (r : Fin m₁) : Title := Classical.choose (hex_ne_title (mate₁ r))
      let front₁ : Fin m₁ → Title := chooseFrontsWithFallback G bits₁ fb₁
      let site₁ (s : Fin m) : Title :=
        if hs : ∃ r : Fin m₁, sel₁ r = s then front₁ (Classical.choose hs) else depot
      let site₂ (s : Fin m) : Title :=
        if hs : ∃ r : Fin m₁, sel₁ r = s then mate₁ (Classical.choose hs) else depot
      have hsite₁_sel : ∀ r : Fin m₁, site₁ (sel₁ r) = front₁ r := by
        intro r
        have hex : ∃ r' : Fin m₁, sel₁ r' = sel₁ r := ⟨r, rfl⟩
        simp only [site₁, hex, ↓reduceDIte]
        rw [sel₁.injective (Classical.choose_spec hex)]
      have hsite₂_sel : ∀ r : Fin m₁, site₂ (sel₁ r) = mate₁ r := by
        intro r
        have hex : ∃ r' : Fin m₁, sel₁ r' = sel₁ r := ⟨r, rfl⟩
        simp only [site₂, hex, ↓reduceDIte]
        rw [sel₁.injective (Classical.choose_spec hex)]
      have hparked : ∀ s : Fin m, (∀ r : Fin m₁, sel₁ r ≠ s) →
          site₁ s = depot ∧ site₂ s = depot := by
        intro s hno
        have hnot : ¬ ∃ r : Fin m₁, sel₁ r = s := fun ⟨r, hr⟩ => hno r hr
        simp [site₁, site₂, hnot]
      refine ⟨site₁, site₂, ?_⟩
      intro base
      obtain ⟨e₁, M_opt, hM_opt_mem, hM_opt_max, hloss_front⟩ :=
        exists_losingBit_orientation G hM base (fun r => z (sel₁ r)) y₁ v₁ front₁ mate₁
          hy₁_gap hv₁_bound
      let e (s : Fin m) : Bool :=
        if hs : ∃ r : Fin m₁, sel₁ r = s then e₁ (Classical.choose hs) else false
      have he_sel : ∀ r : Fin m₁, e (sel₁ r) = e₁ r := by
        intro r
        have hex : ∃ r' : Fin m₁, sel₁ r' = sel₁ r := ⟨r, rfl⟩
        simp only [e, hex, ↓reduceDIte]
        rw [sel₁.injective (Classical.choose_spec hex)]
      have htable_eq : pairTable base z site₁ site₂ e =
          pairTable base (fun r => z (sel₁ r)) front₁ mate₁ e₁ :=
        pairTable_eq_selected_subtable base z sel₁ front₁ mate₁ depot site₁ site₂
          hsite₁_sel hsite₂_sel hparked e₁ e he_sel
      let A := pairTable base z site₁ site₂ e
      -- Note `h_loss = g / (1000 * k^2) ≤ g / (2 * k) - a = 9 * g / (20 * k)`.
      have hloss_le_gap : h_loss ≤ g / (2 * (k : ℝ)) - a := by
        have h1 : h_loss ≤ g / (1000 * (k : ℝ)) := by
          dsimp [h_loss]
          apply div_le_div_of_nonneg_left hg.le (by positivity)
          have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          linarith
        have h2 : g / (1000 * (k : ℝ)) ≤ g / (2 * (k : ℝ)) - a := by
          dsimp [a]
          have hdiff : g / (2 * (k : ℝ)) - g / (20 * (k : ℝ)) = 9 * g / (20 * (k : ℝ)) := by
            field_simp [ne_of_gt hk_pos]; ring
          rw [hdiff]
          have hcmp : g / (1000 * (k : ℝ)) = (1 / 1000) * (g / (k : ℝ)) := by ring
          have hcmp2 : 9 * g / (20 * (k : ℝ)) = (9 / 20) * (g / (k : ℝ)) := by ring
          rw [hcmp, hcmp2]
          have hg_k : 0 ≤ g / (k : ℝ) := div_nonneg hg.le hk_pos.le
          linarith
        exact h1.trans h2
      let lose₁ (r : Fin m₁) : Bool := !e₁ r
      let deleted := deletedFrontEdges G bits₁ front₁ lose₁
      let lossEdges := G.edges.filter (fun p => G.HasForcingLossAtLeast hM A h_loss p.1 p.2)
      have hdel_sub_loss : deleted ⊆ lossEdges := by
        intro ⟨i, l⟩ hd
        simp only [deleted, deletedFrontEdges, Finset.mem_filter] at hd
        rcases hd with ⟨hil, r, rfl, hbit_eq⟩
        refine Finset.mem_filter.mpr ⟨hil, ?_⟩
        have hne_bit : decide (y₁ r < z (sel₁ r) i) ≠ e₁ r := by
          dsimp [bits₁, lose₁] at hbit_eq
          cases hb : decide (y₁ r < z (sel₁ r) i) <;> cases he1 : e₁ r <;> simp_all
        have hfl := hloss_front r i hil hne_bit
        rw [← htable_eq] at hfl
        intro M' hM'
        have hle := hfl M' hM'
        dsimp [A]
        linarith
      refine ⟨e, ?_⟩
      rcases lemma_C1_withFallback G bits₁ fb₁ lose₁ with hm₁_le | ⟨r₀, hr₀_mono⟩
      · left
        have hcard_le : deleted.card ≤ lossEdges.card := Finset.card_le_card hdel_sub_loss
        dsimp [m₁, front₁, deleted, lossEdges, A] at hm₁_le hcard_le ⊢
        omega
      · right
        let G' := G.filterEdges (fun p => ¬ G.HasForcingLossAtLeast hM A h_loss p.1 p.2)
        have hM_opt_A : BipOpenGraph.matchingScore A M_opt = G.maxMatchingScore hM A := by
          dsimp [A]; rwa [htable_eq]
        have hM_opt_G' : M_opt ∈ G'.perfectMatchings := by
          rw [BipOpenGraph.mem_perfectMatchings]
          intro i
          dsimp [G', BipOpenGraph.filterEdges]
          exact Finset.mem_filter.mpr
            ⟨(G.mem_perfectMatchings.mp hM_opt_mem) i,
             G.max_matching_not_hasForcingLoss hM hM_opt_mem hM_opt_A hh_loss_pos i⟩
        have hmono_G' : ∀ l : Title,
            ∀ i₁ ∈ G'.readers l, ∀ i₂ ∈ G'.readers l, bits₁ r₀ i₁ = bits₁ r₀ i₂ := by
          intro l i₁ hi₁ i₂ hi₂
          have h1_edge : (i₁, l) ∈ G'.edges := G'.mem_readers.mp hi₁
          have h2_edge : (i₂, l) ∈ G'.edges := G'.mem_readers.mp hi₂
          obtain ⟨h1G, h1_nl⟩ := Finset.mem_filter.mp h1_edge
          obtain ⟨h2G, h2_nl⟩ := Finset.mem_filter.mp h2_edge
          have h1_nd : (i₁, l) ∉ deleted := fun hd =>
            h1_nl (Finset.mem_filter.mp (hdel_sub_loss hd)).2
          have h2_nd : (i₂, l) ∉ deleted := fun hd =>
            h2_nl (Finset.mem_filter.mp (hdel_sub_loss hd)).2
          exact hr₀_mono l i₁ (G.mem_readers.mpr h1G) h1_nd i₂ (G.mem_readers.mpr h2G) h2_nd
        exact BipOpenGraph.hasDivision_of_monochromatic hM_opt_G' (hy₁_nonconst r₀) hmono_G'
    · -- Case 2: At least half the pairs (`m₂ = nonFlatSet.card`) have no flat mate (lines 1957–1964).
      have hcase2 : t ≤ 2 * nonFlatSet.card := by omega
      let m₂ : ℕ := nonFlatSet.card
      let emb₂ : Fin m₂ ≃ { p : Fin t // p ∈ nonFlatSet } := nonFlatSet.equivFin.symm
      let sel₂ : Fin m₂ ↪ Fin m :=
        ⟨fun q => idx (emb₂ q).1,
          fun q₁ q₂ h => emb₂.injective (Subtype.ext (hidx_inj h))⟩
      -- Pick a buyer `r_ref` of maximum degree `≥ t ≥ m₂`.
      have hne_buyers : (Finset.univ : Finset Buyer).Nonempty :=
        @Finset.univ_nonempty _ _ hBuyerNe
      obtain ⟨r_ref, _, hr_max⟩ := Finset.exists_mem_eq_sup' hne_buyers G.buyerDeg
      have hsup_eq : Finset.univ.sup G.buyerDeg = G.buyerDeg r_ref := by
        rw [← Finset.sup'_eq_sup hne_buyers, hr_max]
      have hm₂_le_deg : m₂ ≤ (G.neighbors r_ref).card := by
        have ht_le : t ≤ G.buyerDeg r_ref := by
          rw [← hsup_eq]; exact Nat.min_le_right _ _
        have hm₂_le_t : m₂ ≤ t := by dsimp [m₂]; omega
        exact hm₂_le_t.trans ht_le
      let embN : Fin (G.neighbors r_ref).card ≃ { l : Title // l ∈ G.neighbors r_ref } :=
        (G.neighbors r_ref).equivFin.symm
      let head (q : Fin m₂) : Title := (embN (q.castLE hm₂_le_deg)).1
      have hHeadInj : Function.Injective head := by
        intro q₁ q₂ h
        have hinj := embN.injective (Subtype.ext h)
        exact Fin.ext (congrArg (fun x => x.val) hinj)
      have hHeadMem : ∀ q : Fin m₂, (r_ref, head q) ∈ G.edges :=
        fun q => G.mem_neighbors.mp (embN (q.castLE hm₂_le_deg)).2
      -- At each `head q`, `sel₂ q` is not flat, so some reader differs from `r_ref` by `> a / 2`.
      have hex_wit : ∀ q : Fin m₂,
          ∃ w : Buyer, w ≠ r_ref ∧ (w, head q) ∈ G.edges ∧
            a / 2 ≤ |z (sel₂ q) r_ref - z (sel₂ q) w| := by
        intro q
        have hnot_flat : ¬ isFlat (sel₂ q) (head q) := by
          intro hfl
          exact (Finset.mem_filter.mp (emb₂ q).2).2 ⟨head q, hfl⟩
        dsimp [isFlat] at hnot_flat
        push Not at hnot_flat
        rcases hnot_flat with ⟨u₁, hu₁, u₂, hu₂, hgt⟩
        have htri : |z (sel₂ q) u₁ - z (sel₂ q) u₂| ≤
            |z (sel₂ q) r_ref - z (sel₂ q) u₁| + |z (sel₂ q) r_ref - z (sel₂ q) u₂| := by
          have h1 : z (sel₂ q) u₁ - z (sel₂ q) u₂ =
              (z (sel₂ q) u₁ - z (sel₂ q) r_ref) + (z (sel₂ q) r_ref - z (sel₂ q) u₂) := by ring
          rw [h1, abs_sub_comm (z (sel₂ q) r_ref) (z (sel₂ q) u₁)]
          exact abs_add_le _ _
        by_cases h1 : a / 2 ≤ |z (sel₂ q) r_ref - z (sel₂ q) u₁|
        · refine ⟨u₁, ?_, G.mem_readers.mp hu₁, h1⟩
          intro heq; subst heq; simp at h1; linarith
        · have h2 : a / 2 ≤ |z (sel₂ q) r_ref - z (sel₂ q) u₂| := by linarith
          refine ⟨u₂, ?_, G.mem_readers.mp hu₂, h2⟩
          intro heq; subst heq; simp at h2; linarith
      let witness (q : Fin m₂) : Buyer := Classical.choose (hex_wit q)
      have hWitNe : ∀ q : Fin m₂, witness q ≠ r_ref :=
        fun q => (Classical.choose_spec (hex_wit q)).1
      have hWitMem : ∀ q : Fin m₂, (witness q, head q) ∈ G.edges :=
        fun q => (Classical.choose_spec (hex_wit q)).2.1
      have hWitGap : ∀ q : Fin m₂, a / 2 ≤ |z (sel₂ q) r_ref - z (sel₂ q) (witness q)| :=
        fun q => (Classical.choose_spec (hex_wit q)).2.2
      -- Apply the full-graph conclusion of Lemma E.1.
      obtain ⟨c, cycles, whichAngle, hm₂_le_8c, _, hangle_spec, hcyc_disj, _⟩ :=
        lemma_E1_full G hElem r_ref head hHeadInj hHeadMem witness hWitNe hWitMem
      let selC : Fin c ↪ Fin m := whichAngle.trans sel₂
      -- On each packed cycle `p : Fin c`, pick arm 1 at `title 0` and arm 2 at an opposing title.
      have hopp_all : ∀ p : Fin c,
          let C := cycles p
          let u₀ : Fin C.len := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one C.hlen⟩
          ∃ u : Fin C.len, u ≠ u₀ ∧
            a / 2 ≤ |(z (selC p) (C.buyer u₀) - z (selC p) (C.buyer (C.next u₀))) -
                     (z (selC p) (C.buyer u) - z (selC p) (C.buyer (C.next u)))| := by
        intro p
        obtain ⟨h2, hb0, _, hwit⟩ := hangle_spec p
        obtain ⟨u, hu_ne, hle_opp⟩ := exists_opposing_cycle_title (cycles p) h2 (z (selC p))
        refine ⟨u, hu_ne, ?_⟩
        have hgap0 : a / 2 ≤
            |z (selC p) ((cycles p).buyer ⟨0, by omega⟩) -
             z (selC p) ((cycles p).buyer ((cycles p).next ⟨0, by omega⟩))| := by
          rw [hb0, hwit]
          exact hWitGap (whichAngle p)
        exact hgap0.trans hle_opp
      let frontC (p : Fin c) : Title :=
        (cycles p).title ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cycles p).hlen⟩
      let oppIdx (p : Fin c) : Fin (cycles p).len := Classical.choose (hopp_all p)
      let mateC (p : Fin c) : Title := (cycles p).title (oppIdx p)
      let site₁ (s : Fin m) : Title :=
        if hs : ∃ p : Fin c, selC p = s then frontC (Classical.choose hs) else depot
      let site₂ (s : Fin m) : Title :=
        if hs : ∃ p : Fin c, selC p = s then mateC (Classical.choose hs) else depot
      have hsite₁_sel : ∀ p : Fin c, site₁ (selC p) = frontC p := by
        intro p
        have hex : ∃ p' : Fin c, selC p' = selC p := ⟨p, rfl⟩
        simp only [site₁, hex, ↓reduceDIte]
        rw [selC.injective (Classical.choose_spec hex)]
      have hsite₂_sel : ∀ p : Fin c, site₂ (selC p) = mateC p := by
        intro p
        have hex : ∃ p' : Fin c, selC p' = selC p := ⟨p, rfl⟩
        simp only [site₂, hex, ↓reduceDIte]
        rw [selC.injective (Classical.choose_spec hex)]
      have hparked : ∀ s : Fin m, (∀ p : Fin c, selC p ≠ s) →
          site₁ s = depot ∧ site₂ s = depot := by
        intro s hno
        have hnot : ¬ ∃ p : Fin c, selC p = s := fun ⟨p, hp⟩ => hno p hp
        simp [site₁, site₂, hnot]
      refine ⟨site₁, site₂, ?_⟩
      intro base
      let tableC (eC : Fin c → Bool) : Buyer → Title → ℝ :=
        pairTable base (fun p => z (selC p)) frontC mateC eC
      have hflipC : ∀ (p : Fin c) (eC : Fin c → Bool),
          a / 2 ≤ |(cycles p).altSum (tableC (Function.update eC p (!eC p))) -
                   (cycles p).altSum (tableC eC)| := by
        intro p eC
        dsimp [tableC]
        rw [altSum_pairTable_flip]
        let C := cycles p
        let u₀ : Fin C.len := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one C.hlen⟩
        let u₁ : Fin C.len := oppIdx p
        have hu₁_ne : u₁ ≠ u₀ := (Classical.choose_spec (hopp_all p)).1
        have hu₁_gap := (Classical.choose_spec (hopp_all p)).2
        have hsum_two :
            (∑ u : Fin C.len,
              ((if C.title u = frontC p then
                  z (selC p) (C.buyer u) - z (selC p) (C.buyer (C.next u)) else 0) -
               (if C.title u = mateC p then
                  z (selC p) (C.buyer u) - z (selC p) (C.buyer (C.next u)) else 0))) =
            (z (selC p) (C.buyer u₀) - z (selC p) (C.buyer (C.next u₀))) -
            (z (selC p) (C.buyer u₁) - z (selC p) (C.buyer (C.next u₁))) := by
          rw [Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single u₀]
            · simp [frontC, C, u₀]
            · intro u _ hne_u
              have hne_t : C.title u ≠ frontC p := fun h => hne_u (C.title_injective h)
              simp [hne_t]
            · intro hm; exact False.elim (hm (Finset.mem_univ u₀))
          · rw [Finset.sum_eq_single u₁]
            · simp [mateC, C, u₁]
            · intro u _ hne_u
              have hne_t : C.title u ≠ mateC p := fun h => hne_u (C.title_injective h)
              simp [hne_t]
            · intro hm; exact False.elim (hm (Finset.mem_univ u₁))
        rw [hsum_two, abs_mul]
        have hsign : |(if eC p then (-1 : ℝ) else 1)| = 1 := by cases eC p <;> simp
        rw [hsign, one_mul]
        exact hu₁_gap
      obtain ⟨eC_opt, h2passC, _⟩ :=
        AltCycle.exists_orientation_half_cycles_pass cycles tableC hflipC
      let e (s : Fin m) : Bool :=
        if hs : ∃ p : Fin c, selC p = s then eC_opt (Classical.choose hs) else false
      have he_sel : ∀ p : Fin c, e (selC p) = eC_opt p := by
        intro p
        have hex : ∃ p' : Fin c, selC p' = selC p := ⟨p, rfl⟩
        simp only [e, hex, ↓reduceDIte]
        rw [selC.injective (Classical.choose_spec hex)]
      have htable_eq : pairTable base z site₁ site₂ e = tableC eC_opt :=
        pairTable_eq_selected_subtable base z selC frontC mateC depot site₁ site₂
          hsite₁_sel hsite₂_sel hparked eC_opt e he_sel
      refine ⟨e, Or.inl ?_⟩
      let A := pairTable base z site₁ site₂ e
      let passSet : Finset (Fin c) :=
        Finset.univ.filter (fun p => (a / 2) / 2 ≤ |(cycles p).altSum (tableC eC_opt)|)
      have hloss_le_cyc : h_loss ≤ (a / 2) / (4 * (k : ℝ)) := by
        dsimp [h_loss, a]
        have heq1 : (g / (20 * (k : ℝ)) / 2) / (4 * (k : ℝ)) =
            (1 / 160) * (g / ((k : ℝ) ^ 2)) := by
          field_simp [ne_of_gt hk_pos]; ring
        have heq2 : g / (1000 * (k : ℝ) ^ 2) =
            (1 / 1000) * (g / ((k : ℝ) ^ 2)) := by ring
        rw [heq1, heq2]
        have hgk2 : 0 ≤ g / ((k : ℝ) ^ 2) := by positivity
        linarith
      have hNomC : ∀ p ∈ passSet,
          ∃ edge ∈ (cycles p).edgeSet, G.HasForcingLossAtLeast hM A h_loss edge.1 edge.2 := by
        intro p hp
        have hpass_p : (a / 2) / 2 ≤ |(cycles p).altSum A| := by
          dsimp [A]; rw [htable_eq]; exact (Finset.mem_filter.mp hp).2
        have hlen_k : (cycles p).len ≤ k := (cycles p).len_le_card_title.trans hT.le
        have ha2_pos : 0 < a / 2 := by positivity
        obtain ⟨edge, hedge_mem, hfl⟩ :=
          (cycles p).exists_edge_forcingLoss_ge_of_passing hM A ha2_pos hlen_k hpass_p
        refine ⟨edge, hedge_mem, ?_⟩
        intro M' hM'
        have hle := hfl M' hM'
        linarith
      obtain ⟨E, hE_subG, hE_card, hE_loss⟩ :=
        AltCycle.distinct_nominated_edges cycles hcyc_disj passSet
          (fun edge => G.HasForcingLossAtLeast hM A h_loss edge.1 edge.2) hNomC
      have hE_sub_filter :
          E ⊆ G.edges.filter (fun edge => G.HasForcingLossAtLeast hM A h_loss edge.1 edge.2) := by
        intro edge hedge
        exact Finset.mem_filter.mpr ⟨hE_subG hedge, hE_loss edge hedge⟩
      have hcard_filter : E.card ≤
          (G.edges.filter (fun edge => G.HasForcingLossAtLeast hM A h_loss edge.1 edge.2)).card :=
        Finset.card_le_card hE_sub_filter
      dsimp [passSet] at hE_card
      dsimp [m₂] at hm₂_le_8c
      dsimp [A] at hcard_filter ⊢
      omega

/-- Physical-table corollary of **Lemma C.2** (`physPairTable`):
destination sites `site₁, site₂` depend only on `(G, z, g)` (where `z s i = valP s i - valQ s i`),
and for any explicit arm valuations `valP, valQ` realizing `z` and any background table `base`,
some orientation `e` yields at least `(t + 31) / 32` distinct open edges of forcing loss at least
`g / (1000 * k^2)` on `physPairTable base valP valQ site₁ site₂ e`, or deleting those edges
divides `G`. -/
theorem lemma_C2_phys {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (hElem : G.IsElementary)
    {k : ℕ} (hB : Fintype.card Buyer = k) (hT : Fintype.card Title = k)
    {m : ℕ} (z : Fin m → Buyer → ℝ) {g : ℝ} (hg : 0 < g)
    (hRange : ∀ s : Fin m, ∃ i₁ i₂ : Buyer, g ≤ z s i₂ - z s i₁) :
    let hM : G.perfectMatchings.Nonempty :=
      (hElem.nonempty_of_card_eq (hB.trans hT.symm)).2.2
    let t : ℕ := min m (Finset.univ.sup G.buyerDeg)
    let h_loss : ℝ := g / (1000 * (k : ℝ) ^ 2)
    ∃ (site₁ site₂ : Fin m → Title),
      ∀ (base : Buyer → Title → ℝ) (valP valQ : Fin m → Buyer → ℝ),
        (∀ s i, valP s i - valQ s i = z s i) →
        ∃ e : Fin m → Bool,
          let A := physPairTable base valP valQ site₁ site₂ e
          t ≤ 32 * (G.edges.filter
              (fun p : Buyer × Title => G.HasForcingLossAtLeast hM A h_loss p.1 p.2)).card ∨
            (G.filterEdges
              (fun p : Buyer × Title => ¬ G.HasForcingLossAtLeast hM A h_loss p.1 p.2)).HasDivision := by
  intro hM t h_loss
  obtain ⟨site₁, site₂, hC2⟩ := lemma_C2 G hElem hB hT z hg hRange
  refine ⟨site₁, site₂, ?_⟩
  intro base valP valQ hdiff
  let base₀ := physPairTable base valP valQ site₁ site₂ (fun _ => false)
  obtain ⟨e, hres⟩ := hC2 base₀
  have hfun : (fun s i => valP s i - valQ s i) = z := by
    funext s i; exact hdiff s i
  have heq : physPairTable base valP valQ site₁ site₂ e = pairTable base₀ z site₁ site₂ e := by
    rw [physPairTable_eq_pairTable, hfun]
  refine ⟨e, ?_⟩
  dsimp only []
  rw [heq]
  exact hres

end LemmaC2

end LeanCubic.UpperBound


