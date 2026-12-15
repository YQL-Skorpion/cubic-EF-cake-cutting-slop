import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.OracleEncBotFull
import LeanCubic.UpperBound.OracleDenseC2Prelim
import LeanCubic.UpperBound.TrialDenseScale

/-!
# The charging bridges of Propositions 3.3.4 and 3.3.5 at every dense level

`OracleDenseProp334` proves that the exchange of Proposition 3.3.4 and the one-piece placement of
Proposition 3.3.5 pay, given the bridges `Bridge334` and `Bridge335`, which turn the structural
alternatives of the propositions into charged leaf events. This module proves those bridges at
every dense level `1 ≤ j ≤ H`, and it removes `Bridge334` from Proposition 3.3.4 at both root
entrances and enclosed calls.

1. `retCutNat K j = ⌊100 K / T_j⌋` is the retention cutoff that `IsLevelStopStep` monitors.
   `hundred_mul_cutoffD_le_retCutNat` gives `100 d_j ≤ ⌊100 K / T_j⌋`, the hypothesis `hret_cut`
   of Proposition 3.3.4, and `exists_retainedHeavyComponent_of_valid` gives a retained heavy
   component at this cutoff at every dense entrance.
2. `sameHeavyStructure_to_levelStop`: a smaller graph that changes the monitored heavy structure is
   the leaf event `levelStop` at level `j`. A lost heavy title is the first alternative of
   `IsLevelStopStep`, a split heavy component the third, and a component that stops being retained
   the fourth (`sameHeavyStructure_of_preserved` proves that nothing else can change).
3. `protected_to_levelStop`: deleting a protected incidence leaves its buyer with no heavy
   neighbor, the second alternative of `IsLevelStopStep`. `ordinaryBatch_dense_any` charges a batch
   of `⌊d_j / q⌋` deletions (`q ≤ 1000`) at level `j`: at level `1`, at a level `j ≥ 2` when the
   graph is sparse at the level above, or when the batch is active and the call carries
   `OracleEncBotFull.ActivePublicNotRetained`. Together they give `bridge335_root`, and with
   item 2 they give `bridge334_of_route` and `bridge334_root`.
4. `exchange_pays_any` is Proposition 3.3.4 without `Bridge334`, at a root entrance or an enclosed
   call with `ActivePublicNotRetained`. The scores `z = exZ` are read in the incoming measures, so
   they are constant on classes (`exZ_cls`), and a title with two readers of different scores is
   public (`mem_activeEdges_of_score_ne`).
   * If every title of `R_T` has reader range at least `R₀ = g / (1600 (k + 1))`, all incidences at
     `R_T` are active, `bridge334_of_route` supplies the bridge, and `exchange_pays` applies.
   * Otherwise, either the base payment splits the graph or changes the heavy structure, or, by
     `narrowCase_single_title` (Case 1 of the proof of Proposition 3.3.4), an exchange deletes
     `⌊d_j / 1000⌋` incidences at the title that straddles the score gap. That title has readers
     of different scores, so the batch is active. `exchange_pays_of_sel` pays the selected
     candidate.
5. `onePiece_pays_root`, `runProp334Exchange_done_any` and `runProp335Calibrated_done_root` state
   that the runs of `OracleDenseProp334` return `.done` under the hypotheses of the propositions.

What the module leaves to its callers.
* Proposition 3.3.5 is bridged only at root entrances. At an enclosed call, a batch of
  `⌊d_j / 100⌋` deletions anywhere in the graph need not be active, so `ordinaryBatch_dense_any`
  does not charge it.
* The failed reading of `OracleDenseProp334.payLayout` still measures the whole discrepant grant.
  Narrowing it to one slot with `TK.singleSlotOfDiscrepantPiece_spec` divides the gap by the length
  of the grant, and `TK.payClosedComparisonsSlot_spec` does not bound that length.
-/

namespace LeanCubic.UpperBound.OracleDensePropBridge

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseAuditF5
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The integer retention cutoff -/

/-- The retention cutoff `⌊100 K / T_j⌋` of `IsLevelStopStep`, as a real number. -/
noncomputable def retCutNat (K j : ℕ) : ℝ := ((100 * K / GlobalComplexity.scaleT j : ℕ) : ℝ)

lemma hundred_mul_cutoffD_le_retCutNat (K j : ℕ) :
    100 * (GlobalComplexity.cutoffD K j : ℝ) ≤ retCutNat K j := by
  unfold retCutNat GlobalComplexity.cutoffD
  have h : 100 * (K / GlobalComplexity.scaleT j) ≤ 100 * K / GlobalComplexity.scaleT j :=
    Nat.mul_div_le_mul_div_assoc 100 K _
  exact_mod_cast h

section Retained

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Every dense entrance has a retained heavy component** at the integer retention cutoff. -/
theorem exists_retainedHeavyComponent_of_valid (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ∃ R_B R_T : Finset (Fin k), inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (retCutNat K inp.j) R_B R_T := by
  have ht : 1 ≤ GlobalComplexity.scaleT inp.j := GlobalComplexity.one_le_scaleT _
  have htpos : (0 : ℝ) < GlobalComplexity.scaleT inp.j := by exact_mod_cast ht
  have hden := hinp.dense hdense
  have hden' : (500 * (K : ℝ) ^ 2) / (GlobalComplexity.scaleT inp.j : ℝ) <
      (inp.G.numEdges : ℝ) := by
    unfold GlobalComplexity.budgetA at hden
    rw [mul_div_assoc]; exact hden
  obtain ⟨R_B, R_T, hcomp, i, hi, hlt⟩ := BipOpenGraph.exists_retained_heavy_component inp.G ht
    (by rw [Fintype.card_fin]; exact hinp.k_le) (by rw [Fintype.card_fin]; exact hinp.k_le) hden'
  refine ⟨R_B, R_T, hcomp, i, hi, lt_of_le_of_lt ?_ hlt⟩
  unfold retCutNat
  have := Nat.cast_div_le (α := ℝ) (m := 100 * K) (n := GlobalComplexity.scaleT inp.j)
  push_cast at this ⊢
  exact this

end Retained

/-! ## Part 2: A change of the monitored heavy structure is a level stop -/

section HeavyStructure

variable {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

omit [Fintype Title] in
lemma heavySubgraph_toSimpleGraph (G : BipOpenGraph Buyer Title) (d : ℕ) :
    (G.heavySubgraph d).toSimpleGraph = GlobalComplexity.heavyGraph G d := rfl

/-- The heavy neighbors of a buyer, as counted in `IsRetainedHeavyComponent`, are counted by
`heavyDeg`. -/
lemma card_heavyFilter_eq (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) :
    ((G.neighbors i).filter fun l => d ≤ G.titleDeg l).card =
      GlobalComplexity.heavyDeg G d i := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs BipOpenGraph.neighbors
  rw [Finset.filter_filter]

/-- A heavy component, described by reachability from one of its vertices. -/
lemma isHeavyComponent_iff_reach (G : BipOpenGraph Buyer Title) (d : ℕ) (R_B : Finset Buyer)
    (R_T : Finset Title) :
    G.IsHeavyComponent d R_B R_T ↔
      R_T.Nonempty ∧ R_T ⊆ G.heavyTitles d ∧ ∃ v : Buyer ⊕ Title,
        (∀ i, i ∈ R_B ↔ (GlobalComplexity.heavyGraph G d).Reachable (Sum.inl i) v) ∧
        (∀ l, l ∈ R_T ↔ l ∈ G.heavyTitles d ∧
          (GlobalComplexity.heavyGraph G d).Reachable (Sum.inr l) v) := by
  unfold BipOpenGraph.IsHeavyComponent
  rw [heavySubgraph_toSimpleGraph]
  constructor
  · rintro ⟨h1, h2, c, hB, hT⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      exact ⟨h1, h2, v, fun i => (hB i).trans SimpleGraph.ConnectedComponent.eq,
        fun l => (hT l).trans (and_congr_right' SimpleGraph.ConnectedComponent.eq)⟩
  · rintro ⟨h1, h2, v, hB, hT⟩
    exact ⟨h1, h2, (GlobalComplexity.heavyGraph G d).connectedComponentMk v,
      fun i => (hB i).trans SimpleGraph.ConnectedComponent.eq.symm,
      fun l => (hT l).trans (and_congr_right' SimpleGraph.ConnectedComponent.eq.symm)⟩

/-- **When nothing that `IsLevelStopStep` monitors changes, the heavy structure is the same.**
Deleting incidences keeps the heavy titles, keeps every heavy component connected, and keeps
every retained component retained. Then the heavy components and the retained heavy components
of the two graphs coincide. -/
theorem sameHeavyStructure_of_preserved {G G'' : BipOpenGraph Buyer Title}
    (hsub : G''.edges ⊆ G.edges) {d θ : ℕ} (hT : G''.heavyTitles d = G.heavyTitles d)
    (hR : ∀ u v, (GlobalComplexity.heavyGraph G d).Reachable u v →
      (GlobalComplexity.heavyGraph G'' d).Reachable u v)
    (hret : ∀ v, GlobalComplexity.IsRetainedComp G d θ v →
      GlobalComplexity.IsRetainedComp G'' d θ v) :
    BipOpenGraph.SameHeavyStructure d (θ : ℝ) G G'' := by
  have hReach : ∀ u v, (GlobalComplexity.heavyGraph G'' d).Reachable u v ↔
      (GlobalComplexity.heavyGraph G d).Reachable u v :=
    fun u v => ⟨fun h => h.mono (GlobalComplexity.heavyGraph_mono hsub d), hR u v⟩
  have hcomp : ∀ R_B R_T, G''.IsHeavyComponent d R_B R_T ↔ G.IsHeavyComponent d R_B R_T := by
    intro R_B R_T
    rw [isHeavyComponent_iff_reach, isHeavyComponent_iff_reach, hT]
    simp only [hReach]
  refine ⟨hT, hcomp, fun R_B R_T => ⟨?_, ?_⟩⟩
  · rintro ⟨hc, i, hi, hlt⟩
    refine ⟨(hcomp R_B R_T).mp hc, i, hi, lt_of_lt_of_le hlt ?_⟩
    rw [card_heavyFilter_eq, card_heavyFilter_eq]
    exact_mod_cast GlobalComplexity.heavyDeg_le_of_subset hsub d i
  · rintro ⟨hc, i, hi, hlt⟩
    have hc'' := (hcomp R_B R_T).mpr hc
    rw [card_heavyFilter_eq] at hlt
    have hlt' : θ < GlobalComplexity.heavyDeg G d i := by exact_mod_cast hlt
    obtain ⟨i', hreach, hθ⟩ := hret (Sum.inl i) ⟨i, SimpleGraph.Reachable.refl _, hlt'⟩
    obtain ⟨-, -, v, hB, -⟩ := (isHeavyComponent_iff_reach G'' d R_B R_T).mp hc''
    refine ⟨hc'', i', (hB i').mpr (hreach.symm.trans ((hB i).mp hi)), ?_⟩
    rw [card_heavyFilter_eq]
    exact_mod_cast hθ

end HeavyStructure

section LevelStop

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- **A change of the monitored heavy structure is a level stop** at a dense level `j`. A lost
heavy title is the first alternative of `IsLevelStopStep`, a split heavy component the third, and
a component that stops being retained the fourth. -/
theorem sameHeavyStructure_to_levelStop (hj1 : 1 ≤ inp.j)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {G'' : BipOpenGraph (Fin k) (Fin k)}
    (hsub : G''.edges ⊆ inp.G.edges)
    (hnot : ¬ BipOpenGraph.SameHeavyStructure (GlobalComplexity.cutoffD K inp.j)
      (retCutNat K inp.j) inp.G G'') :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  refine PhaseLeafEvent.levelStop hj1 (by omega) ?_
  dsimp only [IsLevelStopStep]
  set d := GlobalComplexity.cutoffD K inp.j with hd
  set θ := 100 * K / GlobalComplexity.scaleT inp.j with hθ
  by_cases hT : G''.heavyTitles d = inp.G.heavyTitles d
  · by_cases hR : ∀ u v, (GlobalComplexity.heavyGraph inp.G d).Reachable u v →
        (GlobalComplexity.heavyGraph G'' d).Reachable u v
    · by_cases hret : ∀ v, GlobalComplexity.IsRetainedComp inp.G d θ v →
          GlobalComplexity.IsRetainedComp G'' d θ v
      · exact absurd (sameHeavyStructure_of_preserved hsub hT hR hret) hnot
      · push Not at hret
        obtain ⟨v, h1, h2⟩ := hret
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨OracleEncBotFull.sumEmb inp.inPB inp.inPT v, ?_, ?_⟩)))
        · exact (OracleEncBotFull.embed_isRetainedComp_iff inp.inPB inp.inPT inp.G d θ v).mpr h1
        · rwa [OracleEncBotFull.embed_isRetainedComp_iff inp.inPB inp.inPT G'' d θ v]
    · push Not at hR
      obtain ⟨u, v, h1, h2⟩ := hR
      refine Or.inr (Or.inr (Or.inl ⟨OracleEncBotFull.sumEmb inp.inPB inp.inPT u,
        OracleEncBotFull.sumEmb inp.inPB inp.inPT v, ?_, ?_⟩))
      · exact (OracleEncBotFull.embed_reachable_iff inp.inPB inp.inPT inp.G d u v).mpr h1
      · rwa [OracleEncBotFull.embed_reachable_iff inp.inPB inp.inPT G'' d u v]
  · have hss : G''.heavyTitles d ⊆ inp.G.heavyTitles d := by
      intro l hl
      rw [BipOpenGraph.mem_heavyTitles] at hl ⊢
      exact hl.trans (GlobalComplexity.titleDeg_le_of_subset hsub l)
    obtain ⟨l, hlG, hlG''⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hss, hT⟩)
    rw [BipOpenGraph.mem_heavyTitles] at hlG hlG''
    refine Or.inl ⟨inp.inPT l, ?_, ?_⟩
    · rw [OracleDenseLoop.embedToPhase_titleDeg]; exact hlG
    · rw [OracleDenseLoop.embedToPhase_titleDeg]; exact not_le.mp hlG''

/-- **A deleted protected incidence is a level stop.** Its buyer loses her only heavy neighbor,
which is the second alternative of `IsLevelStopStep`. -/
theorem protected_to_levelStop (hj1 : 1 ≤ inp.j) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {G'' : BipOpenGraph (Fin k) (Fin k)} (hsub : G''.edges ⊆ inp.G.edges)
    (hprot : ∃ i l, inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i l ∧
      (i, l) ∉ G''.edges) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  obtain ⟨i, l, ⟨-, hfilt⟩, hdel⟩ := hprot
  have h1 : GlobalComplexity.heavyDeg inp.G (GlobalComplexity.cutoffD K inp.j) i = 1 := by
    rw [← card_heavyFilter_eq, hfilt, Finset.card_singleton]
  have h0 : GlobalComplexity.heavyDeg G'' (GlobalComplexity.cutoffD K inp.j) i = 0 := by
    unfold GlobalComplexity.heavyDeg
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l' hl'
    have hG := GlobalComplexity.heavyNbrs_subset_of_subset hsub _ i hl'
    rw [GlobalComplexity.mem_heavyNbrs] at hG hl'
    have hl'f : l' ∈ (inp.G.neighbors i).filter
        fun l => GlobalComplexity.cutoffD K inp.j ≤ inp.G.titleDeg l :=
      Finset.mem_filter.mpr ⟨BipOpenGraph.mem_neighbors.mpr hG.1, hG.2⟩
    rw [hfilt, Finset.mem_singleton] at hl'f
    subst hl'f
    exact hdel hl'.1
  refine PhaseLeafEvent.levelStop hj1 (by omega) ?_
  dsimp only [IsLevelStopStep]
  refine Or.inr (Or.inl ⟨inp.inPB i, Or.inr ⟨?_, ?_⟩⟩)
  · rw [OracleEncBotFull.embed_heavyDeg]; omega
  · rw [OracleEncBotFull.embed_heavyDeg]; exact h0

end LevelStop

/-! ## Part 3: Ordinary batches at every dense level, and the bridge of Proposition 3.3.5 -/

section Batch

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

lemma c_ord_le_of_div {d q c : ℕ} (hq0 : 0 < q) (hqle : q ≤ 1000) (hqd : q ≤ d)
    (hdq : d / q ≤ c) : TK.c_ord_trial * (d : ℝ) ≤ (c : ℝ) := by
  have h2 : (d : ℝ) ≤ 2 * q * (d / q : ℕ) := by
    have hmod := Nat.div_add_mod d q
    have hlt := Nat.mod_lt d hq0
    have hdq1 : 1 ≤ d / q := Nat.div_pos hqd hq0
    have : d ≤ 2 * q * (d / q) := by nlinarith
    exact_mod_cast this
  have h3 : ((d / q : ℕ) : ℝ) ≤ c := by exact_mod_cast hdq
  have hq1 : (q : ℝ) ≤ 1000 := by exact_mod_cast hqle
  have hdq0 : (0 : ℝ) ≤ ((d / q : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold TK.c_ord_trial
  nlinarith

lemma levelCutoff_dense (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    levelCutoff K inp.j = GlobalComplexity.cutoffD K inp.j := by
  unfold levelCutoff
  exact ite_eq_left_iff.mpr fun h => absurd hdense h

/-- **An ordinary batch at any dense level.** Deleting at least `⌊d_j / q⌋` incidences
(`q ≤ min(1000, d_j)`) is a leaf event at level `j`: at level `1` by `ordinaryBatch1`, and at a
level `j ≥ 2` by `ordinaryBatchDense`, through its first disjunct when the graph is sparse at the
level above, and through its second when the batch is active and the call carries
`ActivePublicNotRetained`. -/
theorem ordinaryBatch_dense_any (hj1 : 1 ≤ inp.j) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {G'' : BipOpenGraph (Fin k) (Fin k)} {S : Finset (Fin k × Fin k)}
    (hS : S ⊆ inp.G.edges \ G''.edges) {q : ℕ} (hq0 : 0 < q) (hqle : q ≤ 1000)
    (hqd : q ≤ GlobalComplexity.cutoffD K inp.j)
    (hcard : GlobalComplexity.cutoffD K inp.j / q ≤ S.card)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      (S ⊆ inp.activeEdges ∧ OracleEncBotFull.ActivePublicNotRetained K inp)) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  by_cases hj : inp.j = 1
  · rw [hj]
    exact batch_level_one hS (by rw [hj]) hqd hcard hq0 hqle
  · refine PhaseLeafEvent.ordinaryBatchDense (S.map (Function.Embedding.prodMap inp.inPB inp.inPT))
      (by omega) (by omega) (embed_sdiff_sub inp.G G'' S hS) ?_ ?_
    · rw [levelCutoff_dense hdense, Finset.card_map]
      exact c_ord_le_of_div hq0 hqle hqd hcard
    · rcases hroute with h | h | ⟨hact, hpub⟩
      · exact absurd h hj
      · left
        rw [embedToPhase_numEdges]
        exact h
      · right
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
        exact hpub e (hact he)

/-- **The bridge of Proposition 3.3.5 at a root entrance.** At level `1`, or when the graph is
sparse at the level above, a deleted protected incidence is a level stop and `⌊d_j / 100⌋`
deletions are an ordinary batch. -/
theorem bridge335_root (hj1 : 1 ≤ inp.j) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hd : 1000 ≤ GlobalComplexity.cutoffD K inp.j)
    (hroot : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    Bridge335 inp (GlobalComplexity.cutoffD K inp.j) := by
  intro G'' hsub _ h
  refine ⟨inp.j, le_rfl, ?_⟩
  rcases h with h | h
  · exact protected_to_levelStop hj1 hdense hsub h
  · exact ordinaryBatch_dense_any hj1 hdense subset_rfl (q := 100) (by norm_num) (by norm_num)
      (by omega) (h.trans (Finset.le_card_sdiff _ _)) (hroot.elim Or.inl fun h => Or.inr (Or.inl h))

end Batch

/-! ## Part 4: Proposition 3.3.4 at every dense level -/

/-! ### The narrow-title case of Proposition 3.3.4 deletes at one public title

The two helpers below are the score gap and the straddling heavy title of the proof of
Proposition 3.3.4 in `PathCertificates` (where they are private). -/

section NarrowCase

open BipOpenGraph

lemma scoreGap_exists {Buyer : Type*} [DecidableEq Buyer]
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

variable {Buyer Title : Type*}

lemma straddlingHeavyTitle_exists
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

/-- **The narrow-title case of Proposition 3.3.4** (Case 1 of its proof, lines 714–725). Suppose
the base payment keeps an elementary graph `G₀` in which `(R_B, R_T)` is still a heavy component,
and some heavy title `h ∈ R_T` has reader range below `R₀ = g / (1600 (k + 1))` already in `G`.
Then some ordered pair of distinct titles of `R_T` has an exchange that deletes at least
`⌊d / 1000⌋` incidences, and every deleted incidence sits at a title with two readers of
different scores `z`, namely the title that straddles the score gap. -/
theorem narrowCase_single_title [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] (G : BipOpenGraph Buyer Title) {K k d : ℕ}
    (hkB : Fintype.card Buyer = k) (hk_le : k ≤ K)
    {R_B : Finset Buyer} {R_T : Finset Title} (hcomp : G.IsHeavyComponent d R_B R_T)
    (hM : G.perfectMatchings.Nonempty)
    (a : Buyer → Title → ℝ) (z : Buyer → ℝ)
    (c : Title → Title → ℝ) (phys : Title → Title → (Buyer ≃ Title) → ℝ)
    {g eta rho lam : ℝ} (hg : 0 < g)
    (hrange : ∃ i_min ∈ R_B, ∃ i_max ∈ R_B, g ≤ z i_max - z i_min)
    (heta_pos : 0 < eta)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (heta_lam : eta ≤ lam / (100 * ((K : ℝ) + 1)))
    (hrho_lam : rho ≤ lam / 100)
    (herr : ∀ j ∈ R_T, ∀ h ∈ R_T, j ≠ h → ∀ P ∈ G.perfectMatchings,
      |phys j h P - (matchingScore a P + z (P.symm j) - z (P.symm h) + c j h)| ≤ rho)
    (hG₀_elem : (G.retainedGraph hM (matchingScore a) eta).IsElementary)
    (hcomp_G₀ : (G.retainedGraph hM (matchingScore a) eta).IsHeavyComponent d R_B R_T)
    (hsmall_range : ∃ h ∈ R_T, ∀ i₁ ∈ G.readers h, ∀ i₂ ∈ G.readers h,
      z i₁ - z i₂ < g / (1600 * ((k : ℝ) + 1))) :
    ∃ j ∈ R_T, ∃ h ∈ R_T, j ≠ h ∧ ∃ S : Finset (Buyer × Title),
      S ⊆ G.edges \ (G.retainedGraph hM (phys j h) lam).edges ∧ d / 1000 ≤ S.card ∧
      ∀ e ∈ S, ∃ u₁ ∈ G.readers e.2, ∃ u₂ ∈ G.readers e.2, z u₁ ≠ z u₂ := by
  classical
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = g / (1600 * ((k : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hR₀] at hsmall_range hlam
  have hR₀_pos : 0 < R₀ := by rw [hR₀]; positivity
  set G₀ := G.retainedGraph hM (matchingScore a) eta with hG₀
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
  obtain ⟨h, hh_RT, hh_narrow⟩ := hsmall_range
  obtain ⟨i_min, hmin_RB, i_max, hmax_RB, hrange_g⟩ := hrange
  obtain ⟨tau, hlow_ne, hhigh_ne, hRB_split⟩ :=
    scoreGap_exists R_B z hg hmin_RB hmax_RB hrange_g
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
    rw [hR₀]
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
  obtain ⟨i_low₀, hi_low₀⟩ := hlow_ne
  obtain ⟨i_high₀, hi_high₀⟩ := hhigh_ne
  obtain ⟨j, hj_RT, ⟨u_low, hu_low_G₀, hu_low_R⟩, ⟨u_high, hu_high_G₀, hu_high_R⟩⟩ :=
    straddlingHeavyTitle_exists G₀ d hcomp_G₀ hdisj_lh hcov_lh
      (Finset.mem_filter.mp hi_low₀).1 hi_low₀
      (Finset.mem_filter.mp hi_high₀).1 hi_high₀
  have hu_low_G : u_low ∈ G.readers j :=
    G.mem_readers.mpr ((G.retainedGraph_edges_subset hM _ eta) (G₀.mem_readers.mp hu_low_G₀))
  have hu_high_G : u_high ∈ G.readers j :=
    G.mem_readers.mpr ((G.retainedGraph_edges_subset hM _ eta) (G₀.mem_readers.mp hu_high_G₀))
  have hj_ne_h : j ≠ h := by
    intro hEq
    subst hEq
    have hlt_R₀ := hh_narrow u_high hu_high_G u_low hu_low_G
    rw [Finset.mem_filter] at hu_low_R hu_high_R
    linarith
  -- the straddling title `j` has two readers of different scores
  have hj_pub : ∃ u₁ ∈ G.readers j, ∃ u₂ ∈ G.readers j, z u₁ ≠ z u₂ := by
    refine ⟨u_high, hu_high_G, u_low, hu_low_G, fun hEq => ?_⟩
    rw [Finset.mem_filter] at hu_low_R hu_high_R
    linarith
  have hj_readers_RB : G.readers j ⊆ R_B :=
    G.readers_subset_of_isHeavyComponent hcomp hj_RT
  have hj_deg : d ≤ (G.readers j).card :=
    mem_heavyTitles.mp (hcomp.2.1 hj_RT)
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
      rw [hlam]
      refine div_le_self hR₀_pos.le ?_
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
      exact one_le_mul_of_one_le_of_one_le h10 h1
    have hlam_pos : 0 < lam := by rw [hlam]; positivity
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
  have hs₀_le_half : 2 * (d / 1000) ≤ d := by omega
  have hinj : Function.Injective (fun i : Buyer => (i, j)) := fun _ _ he => (Prod.mk.inj he).1
  by_cases hJ_side : d / 1000 ≤ J_low.card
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
    refine ⟨j, hj_RT, h, hh_RT, hj_ne_h, J_low.image (fun i => (i, j)), ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      obtain ⟨heG, he_not⟩ := hall_del i hi
      exact Finset.mem_sdiff.mpr ⟨heG, he_not⟩
    · rw [Finset.card_image_of_injective _ hinj]; exact hJ_side
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      exact hj_pub
  · have hJ_high_ge : d / 1000 ≤ J_high.card := by omega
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
    refine ⟨h, hh_RT, j, hj_RT, hj_ne_h.symm, J_high.image (fun i => (i, j)), ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      obtain ⟨heG, he_not⟩ := hall_del i hi
      exact Finset.mem_sdiff.mpr ⟨heG, he_not⟩
    · rw [Finset.card_image_of_injective _ hinj]; exact hJ_high_ge
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      exact hj_pub

end NarrowCase

/-! ### Charging the structural alternatives, and paying the exchange -/

section Exchange

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The bridge of Proposition 3.3.4 at a dense level** with heavy cutoff `d_j` and the integer
retention cutoff. A change of the monitored heavy structure is a level stop. The deletion of
`⌊d_j / 1000⌋` incidences at titles of `R_T` is an ordinary batch: at level `1`, when the graph is
sparse at the level above, or when every incidence at a title of `R_T` is active and the call
carries `ActivePublicNotRetained`. -/
theorem bridge334_of_route (hj1 : 1 ≤ inp.j) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hd : 1000 ≤ GlobalComplexity.cutoffD K inp.j) {R_T : Finset (Fin k)}
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      ((∀ e ∈ inp.G.edges, e.2 ∈ R_T → e ∈ inp.activeEdges) ∧
        OracleEncBotFull.ActivePublicNotRetained K inp)) :
    Bridge334 inp (GlobalComplexity.cutoffD K inp.j) (retCutNat K inp.j) R_T := by
  classical
  intro G'' hsub _ h
  refine ⟨inp.j, le_rfl, ?_⟩
  rcases h with h | h
  · exact sameHeavyStructure_to_levelStop hj1 hdense hsub h
  · set S := (inp.G.edges.filter fun e => e.2 ∈ R_T) \ G''.edges with hSdef
    have hS : S ⊆ inp.G.edges \ G''.edges := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    have hcard : (inp.G.edges.filter fun e => e.2 ∈ R_T).card -
        (G''.edges.filter fun e => e.2 ∈ R_T).card ≤ S.card := by
      have h1 : (inp.G.edges.filter fun e => e.2 ∈ R_T) \
          (G''.edges.filter fun e => e.2 ∈ R_T) ⊆ S := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_sdiff.mpr ⟨h1, fun h3 => h2 ?_⟩
        exact Finset.mem_filter.mpr ⟨h3, (Finset.mem_filter.mp h1).2⟩
      exact (Finset.le_card_sdiff _ _).trans (Finset.card_le_card h1)
    refine ordinaryBatch_dense_any hj1 hdense hS (q := 1000) (by norm_num) le_rfl hd
      (h.trans hcard) ?_
    rcases hroute with h1 | h1 | ⟨hact, hpub⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨fun e he => ?_, hpub⟩)
      obtain ⟨h1, -⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hG, hR⟩ := Finset.mem_filter.mp h1
      exact hact e hG hR

/-- **The bridge of Proposition 3.3.4 at a root entrance** (level `1`, or a graph that is sparse
at the level above). -/
theorem bridge334_root (hj1 : 1 ≤ inp.j) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hd : 1000 ≤ GlobalComplexity.cutoffD K inp.j) (R_T : Finset (Fin k))
    (hroot : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    Bridge334 inp (GlobalComplexity.cutoffD K inp.j) (retCutNat K inp.j) R_T :=
  bridge334_of_route hj1 hdense hd (hroot.elim Or.inl fun h => Or.inr (Or.inl h))

/-- Scores read in the incoming measures are constant on each incoming class. -/
lemma exZ_cls (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (pool : List CakeSlot)
    (Hs : OracleLastStep2.ExchangeHosts k) (a b : Fin k) (h : inp.cls a = inp.cls b) :
    exZ V inp pool Hs a = exZ V inp pool Hs b := by
  unfold exZ EnclosedLevelInput.mval EnclosedLevelInput.reader
  rw [h]

/-- **An incidence at a title with two readers of different class-constant scores is active.** -/
lemma mem_activeEdges_of_score_ne {z : Fin k → ℝ}
    (hz : ∀ a b, inp.cls a = inp.cls b → z a = z b) {e : Fin k × Fin k} (he : e ∈ inp.G.edges)
    {u₁ u₂ : Fin k} (hu₁ : u₁ ∈ inp.G.readers e.2) (hu₂ : u₂ ∈ inp.G.readers e.2)
    (hne : z u₁ ≠ z u₂) : e ∈ inp.activeEdges := by
  classical
  unfold EnclosedLevelInput.activeEdges
  exact Finset.mem_filter.mpr ⟨he, fun hpriv => hne (hz _ _
    (hpriv u₁ u₂ (BipOpenGraph.mem_readers.mp hu₁) (BipOpenGraph.mem_readers.mp hu₂)))⟩

/-- **The exchange pays once a candidate is selected.** This is the payment half of
`OracleDenseProp334.exchange_pays`: given a candidate whose model predicts progress, the
installation of Section C.3 keeps every actual table within `e_h` of its model, and the
placement pays. -/
theorem exchange_pays_of_sel (hinp : inp.Valid j₀ V) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    (hsel : ∃ c, ModelOK inp hM ((exchangePlacement hk acct run others Hs η lam).model V inp c)
      ((exchangePlacement hk acct run others Hs η lam).thr c))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    (exchangePlacement hk acct run others Hs η lam).Pays V inp hM := by
  classical
  set P := exchangePlacement hk acct run others Hs η lam with hPdef
  set z := exZ V inp (run :: others) Hs with hz_def
  set T₀ := exBase V inp (run :: others) Hs with hT₀
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hzmax : 0 ≤ zmax := le_trans (abs_nonneg _) (hz ⟨0, hk⟩)
  have hmodel : ∀ c, P.model V inp c = fun a t => T₀ a t + exShift z c a t := fun c =>
    exchange_model hk acct run others Hs η lam c
  have hm0 : P.model V inp none = T₀ := by
    rw [hmodel]; funext a t; simp [exShift]
  -- the installation of Section C.3
  obtain ⟨hv0, hv1, hinst⟩ := OracleLastStep2.exchangeHosts_install V inp.reader
    (inp.W_slot.toSet \ TK.slotListSet P.pool) Hs hP.pieces
    (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
    (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
    (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
    (fun a => (V (inp.reader a)).val Hs.X.toSet)
    (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
    (fun a => (V (inp.reader a)).val Hs.Y.toSet)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => inp.mval V a (TK.slotListSet (run :: others))) hbank hint₁ hint₂
  set ε : Option (Fin k × Fin k) → ℝ := fun c => match c with
    | none => 0
    | some jh => if jh.1 = jh.2 then 0 else e_h with hε
  have hε0 : ∀ c, 0 ≤ ε c := by
    intro c; rcases c with _ | ⟨j, h⟩
    · exact le_rfl
    · show 0 ≤ (if j = h then (0 : ℝ) else e_h); split_ifs <;> linarith
  have hεle : ∀ c, ε c ≤ e_h := by
    intro c; rcases c with _ | ⟨j, h⟩
    · exact he_h
    · show (if j = h then (0 : ℝ) else e_h) ≤ e_h; split_ifs <;> linarith
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · -- each actual table is within `ε c` of its model
    intro c a l hal
    have hhold0 : P.hold none = OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ := rfl
    rcases c with _ | ⟨j, h⟩
    · rw [hm0]
      show |T₀ a l - gTable V inp (P.hold none) a l / inp.mval V a (TK.slotListSet (run :: others))|
        ≤ 0
      rw [hhold0, hT₀, exBase, sub_self, abs_zero]
    · by_cases hjh : j = h
      · subst hjh
        have hhold : P.hold (some (j, j)) = P.hold none := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece (exOwn Hs (some (j, j))) = _
          simp [exOwn]; rfl
        have hεc : ε (some (j, j)) = 0 := by simp [hε]
        rw [hεc, hmodel, hhold, hhold0]
        simp [exShift, hT₀, exBase]
        exact sub_self _
      · have hεc : ε (some (j, h)) = e_h := by simp [hε, hjh]
        rw [hεc, hmodel]
        have hhold : P.hold (some (j, h)) =
            (Hs.layout (Hs.own₁ j h) (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
              (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
              (fun a => (V (inp.reader a)).val Hs.X.toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
              (fun a => (V (inp.reader a)).val Hs.Y.toSet)).hold := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece (exOwn Hs (some (j, h))) = _
          simp only [exOwn, hjh, ↓reduceIte]
          rfl
        have hhold0' : P.hold none =
            (Hs.layout Hs.own₀ (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
              (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
              (fun a => (V (inp.reader a)).val Hs.X.toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
              (fun a => (V (inp.reader a)).val Hs.Y.toSet)).hold := rfl
        have e1 := hinst j h hjh a l
        have t1 := (hv1 j h hjh).2.2.2 a l
        have t0 := hv0.2.2.2 a l
        rw [← hhold] at t1
        rw [← hhold0'] at t0
        rw [t1, t0] at e1
        have hg1 : gTable V inp (P.hold (some (j, h))) a l =
            inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold (some (j, h)) l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        have hg0 : gTable V inp (P.hold none) a l =
            inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold none l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        show |T₀ a l + exShift z (some (j, h)) a l -
          gTable V inp (P.hold (some (j, h))) a l / inp.mval V a (TK.slotListSet (run :: others))|
          ≤ e_h
        rw [hT₀, exBase, ← hhold0, hg0, hg1, abs_sub_comm]
        have hsh : exShift z (some (j, h)) a l =
            (if l = j then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) -
            (if l = h then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) := rfl
        rw [hsh]
        have hB := hbank a
        convert e1 using 2
        unfold EnclosedLevelInput.mval
        field_simp
        ring
  · -- thresholds
    intro c
    rcases c with _ | ⟨j, h⟩
    · show (k : ℝ) * ypow k 2000 ≤ η - 2 * k * 0
      linarith
    · show (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * ε (some (j, h))
      have := hεle (some (j, h))
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  · -- shortfalls
    intro c
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp c a l| ≤ zmax := by
      intro a l _
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      exact (abs_exShift_le z c a l).trans (hz a)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro c
    have := hε0 c
    linarith
  · intro c
    have h1 := hεle c
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε c) ≤ 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith

/-- **Proposition 3.3.4 makes the exchange pay at every dense level, with no bridge.** The
hypotheses are those of `OracleDenseProp334.exchange_pays` at the heavy cutoff `d_j` and the
integer retention cutoff, without `Bridge334`. The call is a root entrance (level `1`, or a graph
that is sparse at the level above), or it carries `ActivePublicNotRetained`.
* If every title of `R_T` has reader range at least `R₀ = g / (1600 (k + 1))`, then readers of
  each such title lie in different classes (the scores `z` are constant on classes), so every
  incidence at `R_T` is active and `bridge334_of_route` supplies the bridge.
* Otherwise the base payment splits the graph or changes the heavy structure, or the exchange at
  the title that straddles the score gap deletes `⌊d_j / 1000⌋` incidences at that title
  (`narrowCase_single_title`). This title has readers of different scores, so the deletions are
  active and they are an ordinary batch. -/
theorem exchange_pays_any (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {R_B R_T : Finset (Fin k)} (hret : inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (retCutNat K inp.j) R_B R_T)
    {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
      g ≤ exZ V inp (run :: others) Hs i₂ - exZ V inp (run :: others) Hs i₁)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (hη0 : 0 < η) (hηle : η ≤ lam / (100 * ((K : ℝ) + 1)))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    (exchangePlacement hk acct run others Hs η lam).Pays V inp hM := by
  classical
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hd : 1000 ≤ GlobalComplexity.cutoffD K inp.j := hscale.2.1
  have hzcls : ∀ a b, inp.cls a = inp.cls b →
      exZ V inp (run :: others) Hs a = exZ V inp (run :: others) Hs b :=
    exZ_cls V inp (run :: others) Hs
  by_cases hsmall : ∃ h ∈ R_T, ∀ i₁ ∈ inp.G.readers h, ∀ i₂ ∈ inp.G.readers h,
      exZ V inp (run :: others) Hs i₁ - exZ V inp (run :: others) Hs i₂ <
        g / (1600 * ((k : ℝ) + 1))
  · -- a narrow title: select the candidate ourselves
    refine exchange_pays_of_sel hinp hk hP hM hrun ?_ he_h hint₁ hint₂ hηfl hlamfl hM₀ ht₀ hz ht0
      haff
    set P := exchangePlacement hk acct run others Hs η lam with hPdef
    set z := exZ V inp (run :: others) Hs with hz_def
    set T₀ := exBase V inp (run :: others) Hs with hT₀
    have hlam_pos : 0 < lam := by rw [hlam]; positivity
    have hmodel : ∀ c, P.model V inp c = fun a t => T₀ a t + exShift z c a t := fun c =>
      exchange_model hk acct run others Hs η lam c
    have hm0 : P.model V inp none = T₀ := by
      rw [hmodel]; funext a t; simp [exShift]
    have herr : ∀ j ∈ R_T, ∀ h ∈ R_T, j ≠ h → ∀ Q ∈ inp.G.perfectMatchings,
        |BipOpenGraph.matchingScore (P.model V inp (some (j, h))) Q -
          (BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm h) +
            (fun _ _ => (0 : ℝ)) j h)| ≤ 0 := by
      intro j _ h _ _ Q _
      rw [hmodel, matchingScore_exShift]
      simp
    have hk0 : keptGraph inp hM (P.model V inp none) (P.thr none) =
        inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η := by
      rw [hm0]; rfl
    by_cases hel : (inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η).IsElementary
    · by_cases hst : BipOpenGraph.SameHeavyStructure (GlobalComplexity.cutoffD K inp.j)
          (retCutNat K inp.j) inp.G (inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η)
      · -- the exchange at the straddling title deletes a batch of active incidences
        obtain ⟨j, hj, h, hh, hjh, S, hS, hScard, hSpub⟩ :=
          narrowCase_single_title inp.G (Fintype.card_fin k) hinp.k_le hret.1 hM T₀ z
            (fun _ _ => 0) (fun j h => BipOpenGraph.matchingScore (P.model V inp (some (j, h))))
            hg hrange hη0 hlam hηle (by positivity) herr hel ((hst.2.1 R_B R_T).mpr hret.1)
            hsmall
        refine ⟨some (j, h), ?_⟩
        have hthr : P.thr (some (j, h)) = lam := rfl
        rw [hthr]
        have hS' : S ⊆ inp.G.edges \ (keptGraph inp hM (P.model V inp (some (j, h))) lam).edges :=
          hS
        have hne : (keptGraph inp hM (P.model V inp (some (j, h))) lam).edges ≠ inp.G.edges := by
          intro he
          have h1 : 1 ≤ S.card := le_trans ((Nat.one_le_div_iff (by norm_num)).mpr hd) hScard
          obtain ⟨e, heS⟩ := Finset.card_pos.mp h1
          have := Finset.mem_sdiff.mp (hS' heS)
          rw [he] at this
          exact this.2 this.1
        refine modelOK_of_event hM hne ⟨inp.j, le_rfl, ?_⟩
        refine ordinaryBatch_dense_any hj1 hdense hS' (q := 1000) (by norm_num) le_rfl hd hScard ?_
        rcases hroute with h1 | h1 | hpub
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨fun e he => ?_, hpub⟩)
          obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hSpub e he
          exact mem_activeEdges_of_score_ne hzcls (Finset.mem_sdiff.mp (hS he)).1 hu₁ hu₂ hne
      · -- the base payment changes the monitored heavy structure
        refine ⟨none, ?_⟩
        have hne : (keptGraph inp hM (P.model V inp none) (P.thr none)).edges ≠ inp.G.edges := by
          intro he
          rw [hk0] at he
          rw [bip_eq he] at hst
          exact hst (sameHeavy_refl _ _ _)
        refine modelOK_of_event hM hne ⟨inp.j, le_rfl, ?_⟩
        refine sameHeavyStructure_to_levelStop hj1 hdense (keptGraph_sub hM _ _) ?_
        rw [hk0]; exact hst
    · -- the base payment splits the graph
      refine ⟨none, modelOK_of_split hinp hM ?_⟩
      rw [hk0]; exact hel
  · -- every title of `R_T` is wide, hence public
    push Not at hsmall
    have hact : ∀ e ∈ inp.G.edges, e.2 ∈ R_T → e ∈ inp.activeEdges := by
      intro e he hR
      obtain ⟨i₁, hi₁, i₂, hi₂, hge⟩ := hsmall e.2 hR
      have hR₀ : 0 < g / (1600 * ((k : ℝ) + 1)) := by positivity
      exact mem_activeEdges_of_score_ne hzcls he hi₁ hi₂ (fun hEq => by linarith)
    have hbridge := bridge334_of_route hj1 hdense hd (R_T := R_T)
      (hroute.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr ⟨hact, h⟩))
    exact exchange_pays hinp hk hP hM hrun hC_star hscale
      (hundred_mul_cutoffD_le_retCutNat K inp.j) hret hg hrange hlam hη0 hηle hbridge he_h hint₁
      hint₂ hηfl hlamfl hM₀ ht₀ hz ht0 haff

end Exchange

/-! ## Part 5: The placements of Propositions 3.3.4 and 3.3.5 return verified outcomes -/

section Runs

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Proposition 3.3.5 makes the one-piece placement pay at a root entrance, with no bridge.**
The hypotheses are those of `OracleDenseProp334.onePiece_pays` at the heavy cutoff `d_j`, without
`Bridge335`, at level `1` or when the graph is sparse at the level above. -/
theorem onePiece_pays_root (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, (((GlobalComplexity.cutoffD K inp.j : ℕ) : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨
        inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    (onePiecePlacement hk acct run others O lam).Pays V inp hM :=
  onePiece_pays hinp hk hP hM hrun hC_star hscale hJ hJcard hg₀ he he_le hlam hmax hneutral
    hprotected (bridge335_root (hinp.j₀_pos.trans hinp.j₀_le) hdense hscale.2.1 hroot) he_D hDQ
    hlamfl hM₀ ht₀ hz ht0 haff

/-- **The exchange run of Proposition 3.3.4 returns a verified outcome at every dense level.**
It asks at most `3/64` of the level budget (`runProp334Exchange_spec`), and by
`exchange_pays_any` the placement pays, so the outcome is `.done`. -/
theorem runProp334Exchange_done_any {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp)
    (h2 : Hs.rest₂.length ≤ Lp) (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 7 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {R_B R_T : Finset (Fin k)} (hret : inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (retCutNat K inp.j) R_B R_T)
    {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
      g ≤ exZ V inp (run :: others) Hs i₂ - exZ V inp (run :: others) Hs i₁)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (hη0 : 0 < η) (hηle : η ≤ lam / (100 * ((K : ℝ) + 1)))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧ ∃ out, o = .done out)
      (runProp334Exchange inp hk acct run others Hs η lam) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays := exchange_pays_any hinp hdense hroute hk hP hM hrun hC_star hscale hret hg hrange
    hlam hη0 hηle he_h hint₁ hint₂ hηfl hlamfl hM₀ ht₀ hz ht0 haff
  exact (runProp334Exchange_spec hinp hdense hk hP hB₀ h1 h2 hLp hL hCw).mono
    fun _ _ ⟨hq, hsem, hdone⟩ => ⟨hq, hsem, hdone hM hpays⟩

/-- **The one-piece run of Proposition 3.3.5 returns a verified outcome at a root entrance.** -/
theorem runProp335Calibrated_done_root {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (O.base t).length ≤ B₀) (hD : ∀ s, (O.D s).length ≤ Lp)
    (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 3 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, (((GlobalComplexity.cutoffD K inp.j : ℕ) : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨
        inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧ ∃ out, o = .done out)
      (runProp335Calibrated inp hk acct run others O lam) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays := onePiece_pays_root hinp hdense hroot hk hP hM hrun hC_star hscale hJ hJcard hg₀ he
    he_le hlam hmax hneutral hprotected he_D hDQ hlamfl hM₀ ht₀ hz ht0 haff
  exact (runProp335Calibrated_spec hinp hdense hk hP hB₀ hD hLp hL hCw).mono
    fun _ _ ⟨hq, hsem, hdone⟩ => ⟨hq, hsem, hdone hM hpays⟩

end Runs

end LeanCubic.UpperBound.OracleDensePropBridge
