import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleEncBotStep1
import LeanCubic.UpperBound.OracleEncBotStep2
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The enclosed last scale: charging public deletions, and the stock on the working slot

This module prepares the enclosed last-scale call (`inp.j = H + 1`, Lemma C.5 at an enclosed
entrance). It resolves the charging gap for ordinary placements at such a call, and it provides
the first stage of the call, the stock of Section C.2 prepared directly on the working slot. It
does **not** contain the runner `runEnclosedBottom` (see the last section of this docstring).

## Active incidences lie outside the retained components above (Parts 1–2)

`ActivePublicNotRetained K inp` says that every active incidence of `inp` (an incidence at a title
whose open readers do not share one incoming class) sits at a title outside the retained heavy
components of level `inp.j - 1`, read in the phase frame. Every enclosed last-scale call satisfies
it:

* `activeEdges_not_retained_step1` and `activePublicNotRetained_childInput`: the children that
  the preliminary stage `OracleDensePrelim.childInput` creates. Their classes are the merged
  classes of `OracleDensePrelim.root`, in which every title of a retained heavy component is
  private (`OracleDensePrelim.root_eq_of_retained_title`).
* `activePublicNotRetained_nextInput`: the next child of a list (`OracleDenseLoop.nextInput`).
  A continuation keeps the frame and the classes and shrinks the graph, and retention only
  disappears when edges are deleted (`GlobalComplexity.not_isRetainedComp_of_subset`).

`embed_isRetainedComp_iff` identifies retention in the phase frame with retention in the call's
own frame.

## Charging (Part 3)

* `ordinaryBatch_of_active`: under the invariant, deleting at least `c_ord d_H` active incidences
  is the leaf event `PhaseLeafEvent.ordinaryBatchDense` at level `H + 1`, through its second
  disjunct, whatever the size of the graph. `continued_charge_of_active` gives the continuation
  charge.
* `active_of_separated` and `privateDepot_batch_event`: the deletions of
  `LastScale.private_depot_placement` are active, because the deleted incidence and the matched
  reader of its title are separated by the class-constant pair scores. With `m_H` deletions the
  placement is therefore a leaf event (`d_H ≤ m_H`, `cutoffD_le_stockM`).

## The stock on the working slot (Parts 4–5)

* `runEncStock` and `runEncStock_spec`: every incoming reader reads `W_slot`, and
  `TK.prepareStockMemo` prepares the stock with `m = m_H` and the precision table of Appendix G.4
  (`OracleLastStep1.lastStockParams`) in the entrance bank of the working slot. A failed `F`-test
  is returned as a verified `.discrepancy` (its gap `δ_raw = (1000k)^{-8300}` exceeds
  `(1000k)^{-18000}`). The stage asks at most `k + 4000 k m_H + 6 (k + |active|) + 6 k` queries,
  which is at most half of `levelWorkBudget C_w K (H + 1)` once `C_w ≥ 24000`
  (`encStock_queries_le`).
* `stock_pairScore_eq_of_cls_eq`: pair scores of this stock in reserve units are constant on
  incoming classes, which is the hypothesis `hz` of `privateDepot_batch_event`.

## What is not here

The runner `runEnclosedBottom` with `runEnclosedBottom_spec` is not in this module. After the
stock, Lemma C.5 needs the two layouts of Section F.2 with all model errors confined to the working
slots, the transfer-list audit of Lemma F.1 (which no module implements), the anchor marks of
(F.2), and the decision table of Section F.5 at `E = ∅`. `OracleEncBotStep2.runEncFineDecision`
implements a version of that table, but its input cannot be built from this stock in all cases:
* comparable stock cannot meet its calibration field `calib` (the pair range is `η b_i`, the
  calibration asks for `x^{100} c_i`, and shrinking the reserve breaks `host_bk`), so it needs the
  ordinary-placement payment of Section F.4 that Part 3 charges;
* its `k` shell slots must be adjacent, pairwise interchangeable whole stock slots, while the stock
  panel has `1000 m_H + 100 < k` slots in general and `PreparedStockValid` records no adjacency.
-/

namespace LeanCubic.UpperBound.OracleEncBotFull

open LeanCubic LeanCubic.UpperBound
open OracleDenseTypes
open TrialToolkit
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Retained components in the phase frame -/

section Embed

variable {K u : ℕ} (inPB inPT : Fin u ↪ Fin K) (G : BipOpenGraph (Fin u) (Fin u))

lemma embed_mem_edges_iff (a b : Fin u) :
    (inPB a, inPT b) ∈ (embedToPhase inPB inPT G).edges ↔ (a, b) ∈ G.edges := by
  unfold embedToPhase
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨⟨a', b'⟩, hmem, hpair⟩
    have ha : inPB a' = inPB a := (Prod.mk.inj hpair).1
    have hb : inPT b' = inPT b := (Prod.mk.inj hpair).2
    rwa [← inPB.injective ha, ← inPT.injective hb]
  · intro hmem
    exact ⟨(a, b), hmem, rfl⟩

lemma embed_heavyDeg (d : ℕ) (a : Fin u) :
    GlobalComplexity.heavyDeg (embedToPhase inPB inPT G) d (inPB a) =
      GlobalComplexity.heavyDeg G d a := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  have hmap :
      Finset.univ.filter
          (fun l : Fin K => (inPB a, l) ∈ (embedToPhase inPB inPT G).edges ∧
            d ≤ (embedToPhase inPB inPT G).titleDeg l) =
        (Finset.univ.filter (fun b : Fin u => (a, b) ∈ G.edges ∧ d ≤ G.titleDeg b)).map inPT := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨he, hdeg⟩
      rcases Finset.mem_map.mp he with ⟨⟨a', b⟩, hab, hpair⟩
      have ha : a' = a := inPB.injective (Prod.mk.inj hpair).1
      have hl : inPT b = l := (Prod.mk.inj hpair).2
      subst ha hl
      rw [OracleDenseLoop.embedToPhase_titleDeg] at hdeg
      exact ⟨b, ⟨hab, hdeg⟩, rfl⟩
    · rintro ⟨b, ⟨hab, hdeg⟩, rfl⟩
      rw [embed_mem_edges_iff, OracleDenseLoop.embedToPhase_titleDeg]
      exact ⟨hab, hdeg⟩
  rw [hmap, Finset.card_map]

lemma embed_heavyDeg_eq_zero_of_notMem (d : ℕ) {i : Fin K} (hi : ∀ a : Fin u, inPB a ≠ i) :
    GlobalComplexity.heavyDeg (embedToPhase inPB inPT G) d i = 0 := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l _ ⟨he, _⟩
  rcases Finset.mem_map.mp he with ⟨⟨a, _⟩, _, hpair⟩
  exact hi a (Prod.mk.inj hpair).1

/-- The vertex embedding of a subproblem into the phase frame. -/
def sumEmb : (Fin u ⊕ Fin u) ↪ (Fin K ⊕ Fin K) where
  toFun := Sum.map inPB inPT
  inj' := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (inPB.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (inPT.injective (Sum.inr.inj h))

lemma embed_heavyGraph_adj_iff (x y : Fin K ⊕ Fin K) (d : ℕ) :
    (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Adj x y ↔
      ∃ x₀ y₀ : Fin u ⊕ Fin u, sumEmb inPB inPT x₀ = x ∧ sumEmb inPB inPT y₀ = y ∧
        (GlobalComplexity.heavyGraph G d).Adj x₀ y₀ := by
  cases x with
  | inl i =>
      cases y with
      | inl i' =>
          constructor
          · intro h; exact False.elim (GlobalComplexity.heavyGraph_not_adj_inl_inl h)
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inr _ => cases hx
            | inl _ =>
                cases y₀ with
                | inr _ => cases hy
                | inl _ => exact False.elim (GlobalComplexity.heavyGraph_not_adj_inl_inl hadj)
      | inr l =>
          rw [GlobalComplexity.heavyGraph_adj_inl_inr]
          constructor
          · rintro ⟨he, hdeg⟩
            rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, hab, hpair⟩
            have hi : inPB a = i := (Prod.mk.inj hpair).1
            have hl : inPT b = l := (Prod.mk.inj hpair).2
            subst hi hl
            rw [OracleDenseLoop.embedToPhase_titleDeg] at hdeg
            exact ⟨Sum.inl a, Sum.inr b, rfl, rfl,
              GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hab, hdeg⟩⟩
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inr _ => cases hx
            | inl a =>
                cases y₀ with
                | inl _ => cases hy
                | inr b =>
                    obtain rfl := Sum.inl.inj hx
                    obtain rfl := Sum.inr.inj hy
                    rw [GlobalComplexity.heavyGraph_adj_inl_inr] at hadj
                    rw [embed_mem_edges_iff, OracleDenseLoop.embedToPhase_titleDeg]
                    exact hadj
  | inr l =>
      cases y with
      | inr l' =>
          constructor
          · intro h; exact False.elim (GlobalComplexity.heavyGraph_not_adj_inr_inr h)
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inl _ => cases hx
            | inr _ =>
                cases y₀ with
                | inl _ => cases hy
                | inr _ => exact False.elim (GlobalComplexity.heavyGraph_not_adj_inr_inr hadj)
      | inl i =>
          rw [GlobalComplexity.heavyGraph_adj_inr_inl]
          constructor
          · rintro ⟨he, hdeg⟩
            rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, hab, hpair⟩
            have hi : inPB a = i := (Prod.mk.inj hpair).1
            have hl : inPT b = l := (Prod.mk.inj hpair).2
            subst hi hl
            rw [OracleDenseLoop.embedToPhase_titleDeg] at hdeg
            exact ⟨Sum.inr b, Sum.inl a, rfl, rfl,
              GlobalComplexity.heavyGraph_adj_inr_inl.mpr ⟨hab, hdeg⟩⟩
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inl _ => cases hx
            | inr b =>
                cases y₀ with
                | inr _ => cases hy
                | inl a =>
                    obtain rfl := Sum.inr.inj hx
                    obtain rfl := Sum.inl.inj hy
                    rw [GlobalComplexity.heavyGraph_adj_inr_inl] at hadj
                    rw [embed_mem_edges_iff, OracleDenseLoop.embedToPhase_titleDeg]
                    exact hadj

lemma embed_reachable_iff (d : ℕ) (x₀ y₀ : Fin u ⊕ Fin u) :
    (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Reachable
        (sumEmb inPB inPT x₀) (sumEmb inPB inPT y₀) ↔
      (GlobalComplexity.heavyGraph G d).Reachable x₀ y₀ := by
  constructor
  · rintro ⟨W⟩
    suffices hwalk : ∀ (p q : Fin K ⊕ Fin K)
        (_ : (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Walk p q),
        ∀ (p₀ q₀ : Fin u ⊕ Fin u),
          sumEmb inPB inPT p₀ = p → sumEmb inPB inPT q₀ = q →
          (GlobalComplexity.heavyGraph G d).Reachable p₀ q₀ from
      hwalk _ _ W x₀ y₀ rfl rfl
    intro p q W'
    induction W' with
    | nil =>
        intro p₀ q₀ hp hq
        obtain rfl := (sumEmb inPB inPT).injective (hp.trans hq.symm)
        exact SimpleGraph.Reachable.refl _
    | @cons p r q hadj _ ih =>
        intro p₀ q₀ hp hq
        obtain ⟨x₁, r₀, hx₁, hr₀, hadj₀⟩ := (embed_heavyGraph_adj_iff inPB inPT G p r d).mp hadj
        obtain rfl := (sumEmb inPB inPT).injective (hx₁.trans hp.symm)
        exact hadj₀.reachable.trans (ih r₀ q₀ hr₀ hq)
  · rintro ⟨W⟩
    induction W with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p₀ r₀ q₀ hadj _ ih =>
        have hadj' : (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Adj
            (sumEmb inPB inPT p₀) (sumEmb inPB inPT r₀) :=
          (embed_heavyGraph_adj_iff inPB inPT G _ _ d).mpr ⟨p₀, r₀, rfl, rfl, hadj⟩
        exact hadj'.reachable.trans ih

/-- Retention is the same in the subproblem and in the phase frame. -/
theorem embed_isRetainedComp_iff (d θ : ℕ) (v₀ : Fin u ⊕ Fin u) :
    GlobalComplexity.IsRetainedComp (embedToPhase inPB inPT G) d θ (sumEmb inPB inPT v₀) ↔
      GlobalComplexity.IsRetainedComp G d θ v₀ := by
  unfold GlobalComplexity.IsRetainedComp
  constructor
  · rintro ⟨i, hr, hlt⟩
    by_cases hi : ∃ a : Fin u, inPB a = i
    · rcases hi with ⟨a, rfl⟩
      rw [embed_heavyDeg inPB inPT G d a] at hlt
      exact ⟨a, (embed_reachable_iff inPB inPT G d v₀ (Sum.inl a)).mp hr, hlt⟩
    · push Not at hi
      rw [embed_heavyDeg_eq_zero_of_notMem inPB inPT G d hi] at hlt
      omega
  · rintro ⟨a, hr, hlt⟩
    refine ⟨inPB a, (embed_reachable_iff inPB inPT G d v₀ (Sum.inl a)).mpr hr, ?_⟩
    rwa [embed_heavyDeg inPB inPT G d a]

/-- The title version of `embed_isRetainedComp_iff`. -/
theorem embed_isRetainedComp_title_iff (d θ : ℕ) (l : Fin u) :
    GlobalComplexity.IsRetainedComp (embedToPhase inPB inPT G) d θ (Sum.inr (inPT l)) ↔
      GlobalComplexity.IsRetainedComp G d θ (Sum.inr l) :=
  embed_isRetainedComp_iff inPB inPT G d θ (Sum.inr l)

end Embed

/-- A title in a retained heavy component is heavy. -/
lemma heavy_of_isRetainedComp {u : ℕ} {G : BipOpenGraph (Fin u) (Fin u)} {d θ : ℕ} {l : Fin u}
    (h : GlobalComplexity.IsRetainedComp G d θ (Sum.inr l)) : d ≤ G.titleDeg l := by
  by_contra hlt
  exact GlobalComplexity.not_isRetainedComp_of_light (not_le.mp hlt) h

/-! ## Part 2: Active incidences lie outside the retained components above -/

section Invariant

variable {n K k : ℕ}

/-- Every active incidence of the call `inp` (an incidence at a title whose open readers do not
share one incoming class) sits at a title outside the retained heavy components of level
`inp.j - 1`, read in the phase frame. At an enclosed call at the last scale this is the second
disjunct of `PhaseLeafEvent.ordinaryBatchDense` at level `H + 1`. -/
def ActivePublicNotRetained (K : ℕ) {n k : ℕ} (inp : EnclosedLevelInput n K k) : Prop :=
  ∀ e ∈ inp.activeEdges,
    ¬ GlobalComplexity.IsRetainedComp (embedToPhase inp.inPB inp.inPT inp.G)
      (GlobalComplexity.cutoffD K (inp.j - 1))
      (100 * K / GlobalComplexity.scaleT (inp.j - 1)) (Sum.inr (inp.inPT e.2))

/-- The invariant read in the call's own frame. -/
theorem activePublicNotRetained_iff (inp : EnclosedLevelInput n K k) :
    ActivePublicNotRetained K inp ↔
      ∀ e ∈ inp.activeEdges,
        ¬ GlobalComplexity.IsRetainedComp inp.G (GlobalComplexity.cutoffD K (inp.j - 1))
          (100 * K / GlobalComplexity.scaleT (inp.j - 1)) (Sum.inr e.2) := by
  unfold ActivePublicNotRetained
  simp only [embed_isRetainedComp_title_iff]

/-- The invariant passes to a call on the same frame whose graph and active incidences are
smaller. -/
theorem ActivePublicNotRetained.of_subset {inp inp' : EnclosedLevelInput n K k}
    (h : ActivePublicNotRetained K inp) (hj : inp'.j = inp.j) (hB : inp'.inPB = inp.inPB)
    (hT : inp'.inPT = inp.inPT) (hsub : inp'.G.edges ⊆ inp.G.edges)
    (hact : inp'.activeEdges ⊆ inp.activeEdges) : ActivePublicNotRetained K inp' := by
  intro e he
  rw [hj, hB, hT]
  exact GlobalComplexity.not_isRetainedComp_of_subset
    (embedToPhase_mono inp.inPB inp.inPT hsub) (h e (hact he))

/-- **Preservation along a list.** A continuation hands the next child the same frame and classes
with a smaller graph, so the invariant passes to `OracleDenseLoop.nextInput`. -/
theorem activePublicNotRetained_nextInput (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
    {G' : BipOpenGraph (Fin k) (Fin k)} (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
    (vW' : ℝ) (hsub : G'.edges ⊆ cur.G.edges) (h : ActivePublicNotRetained K cur) :
    ActivePublicNotRetained K (OracleDenseLoop.nextInput cur tail G' M' newA vW') :=
  h.of_subset rfl rfl rfl hsub
    (OracleDenseLoop.activeEdges_nextInput_subset cur tail M' newA vW' hsub)

/-- **The first child of a list.** The preliminary stage of a level-`j` call gives its children
the merged classes of `OracleDensePrelim.root`, in which every title of a retained heavy component
of level `j` is private. So every active incidence of a child sits at a title outside those
components. -/
theorem activeEdges_not_retained_step1 {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (sv : Fin k → ℝ)
    (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (Wa : CakeSlot) (vWa : ℝ) :
    ∀ e ∈ (OracleDensePrelim.childInput inp sv A M p Wa vWa).activeEdges,
      ¬ GlobalComplexity.IsRetainedComp
        (embedToPhase (OracleDensePrelim.childInput inp sv A M p Wa vWa).inPB
          (OracleDensePrelim.childInput inp sv A M p Wa vWa).inPT
          (OracleDensePrelim.childInput inp sv A M p Wa vWa).G)
        (GlobalComplexity.cutoffD K inp.j) (100 * K / GlobalComplexity.scaleT inp.j)
        (Sum.inr ((OracleDensePrelim.childInput inp sv A M p Wa vWa).inPT e.2)) := by
  classical
  intro e he hret
  have hret' : GlobalComplexity.IsRetainedComp inp.G (OracleDensePrelim.dLev inp)
      (OracleDensePrelim.θLev inp) (Sum.inr e.2) :=
    (embed_isRetainedComp_title_iff inp.inPB inp.inPT inp.G _ _ e.2).mp hret
  have hheavy := heavy_of_isRetainedComp hret'
  unfold EnclosedLevelInput.activeEdges at he
  have he' := Finset.mem_filter.mp he
  apply he'.2
  intro a b ha hb
  exact (OracleDensePrelim.rootCls_eq_iff (OracleDensePrelim.root inp)).mpr
    (OracleDensePrelim.root_eq_of_retained_title hinp.rep_cls ha hb hheavy hret')

/-- The same statement as `activeEdges_not_retained_step1`, packaged as the invariant of the
child (whose level is `inp.j + 1`). -/
theorem activePublicNotRetained_childInput {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (sv : Fin k → ℝ)
    (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (Wa : CakeSlot) (vWa : ℝ) :
    ActivePublicNotRetained K (OracleDensePrelim.childInput inp sv A M p Wa vWa) := by
  intro e he
  have h := activeEdges_not_retained_step1 hinp sv A M p Wa vWa e he
  have hj : (OracleDensePrelim.childInput inp sv A M p Wa vWa).j - 1 = inp.j := by
    simp only [OracleDensePrelim.childInput]; omega
  rw [hj]
  exact h

end Invariant

/-! ## Part 3: Charging a batch of active deletions at the last scale -/

section Charging

variable {n K k : ℕ}

lemma one_le_levelsH (K : ℕ) : 1 ≤ GlobalComplexity.levelsH K := le_max_left _ _

/-- At the last scale the heavy cutoff of `ordinaryBatchDense` is `d_H`. -/
lemma levelCutoff_last (K : ℕ) :
    levelCutoff K (GlobalComplexity.levelsH K + 1) =
      GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) := by
  unfold levelCutoff
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

/-- `d_j ≤ m_j`: the stock size is at least the heavy cutoff. -/
lemma cutoffD_le_stockM (K j : ℕ) :
    GlobalComplexity.cutoffD K j ≤ GlobalComplexity.stockM K j := by
  unfold GlobalComplexity.cutoffD GlobalComplexity.stockM
  exact Nat.div_le_div_right (by have := GlobalComplexity.one_le_scaleT j; omega)

/-- A batch of `m_H` deletions meets the ordinary-batch threshold `c_ord d_H`. -/
lemma c_ord_cutoff_le_of_stockM_le {K c : ℕ}
    (h : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ c) :
    TK.c_ord_trial * (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) : ℝ) ≤ (c : ℝ) := by
  have h1 : (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) : ℝ) ≤ c := by
    exact_mod_cast (cutoffD_le_stockM K _).trans h
  have h0 : (0 : ℝ) ≤ GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) := Nat.cast_nonneg _
  unfold TK.c_ord_trial
  nlinarith

/-- An incidence whose title has an open reader of another class is active. -/
lemma mem_activeEdges_of_reader_cls_ne (inp : EnclosedLevelInput n K k) {x : Fin k × Fin k}
    (hx : x ∈ inp.G.edges) {w : Fin k} (hw : (w, x.2) ∈ inp.G.edges)
    (hne : inp.cls x.1 ≠ inp.cls w) : x ∈ inp.activeEdges := by
  classical
  unfold EnclosedLevelInput.activeEdges
  exact Finset.mem_filter.mpr ⟨hx, fun hpriv => hne (hpriv x.1 w hx hw)⟩

/-- **Deleted front incidences are active.** In `LastScale.private_depot_placement` the deleted
incidence `x` and the matched reader `M⁻¹(x.2)` of its title are separated by every relation under
which the pair scores `z` are constant. Scores read in the incoming measures are constant on each
class, so the two readers lie in different classes and the title of `x` is public. -/
theorem active_of_separated (inp : EnclosedLevelInput n K k) {m : ℕ} {z : Fin m → Fin k → ℝ}
    (hz : ∀ a b, inp.cls a = inp.cls b → ∀ s, z s a = z s b) {x : Fin k × Fin k}
    (hx : x ∈ inp.G.edges) {w : Fin k} (hw : w ∈ inp.G.readers x.2)
    (hsep : ∀ sameClass : Fin k → Fin k → Prop,
      (∀ b₁ b₂, sameClass b₁ b₂ → ∀ s, z s b₁ = z s b₂) → ¬ sameClass x.1 w) :
    x ∈ inp.activeEdges :=
  mem_activeEdges_of_reader_cls_ne inp hx (BipOpenGraph.mem_readers.mp hw)
    (hsep (fun a b => inp.cls a = inp.cls b) hz)

/-- **Charging an ordinary batch at an enclosed last-scale call.** Under the invariant
`ActivePublicNotRetained`, deleting at least `c_ord d_H` active incidences is the leaf event
`ordinaryBatchDense` at level `H + 1`, whatever the size of the graph. -/
theorem ordinaryBatch_of_active (c_sp : ℝ) {inp : EnclosedLevelInput n K k}
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hpub : ActivePublicNotRetained K inp)
    {G' : BipOpenGraph (Fin k) (Fin k)} {B : Finset (Fin k × Fin k)}
    (hB : B ⊆ inp.activeEdges) (hBG' : ∀ e ∈ B, e ∉ G'.edges)
    (hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) : ℝ) ≤
      (B.card : ℝ)) :
    PhaseLeafEvent TK.c_ord_trial c_sp inp.inPB inp.inPT inp.G G'
      (GlobalComplexity.levelsH K + 1) := by
  classical
  have hH := one_le_levelsH K
  refine PhaseLeafEvent.ordinaryBatchDense (B.map (Function.Embedding.prodMap inp.inPB inp.inPT))
    (by omega) le_rfl ?_ ?_ (Or.inr ?_)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_sdiff]
    have hG : e ∈ inp.G.edges := EnclosedLevelInput.activeEdges_subset inp (hB he)
    refine ⟨(embed_mem_edges_iff inp.inPB inp.inPT inp.G e.1 e.2).mpr hG, fun hG' => hBG' e he ?_⟩
    exact (embed_mem_edges_iff inp.inPB inp.inPT G' e.1 e.2).mp hG'
  · rw [levelCutoff_last, Finset.card_map]
    exact hcard
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    have h := hpub e (hB he)
    rw [hj, Nat.add_sub_cancel] at h
    rw [Nat.add_sub_cancel]
    exact h

/-- The continuation charge of an ordinary batch: a one-step chain of charge at least
`w_{H+1}`. -/
theorem continued_charge_of_active {C_w : ℝ} (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hpub : ActivePublicNotRetained K inp)
    {G' : BipOpenGraph (Fin k) (Fin k)} (hsub : G'.edges ⊆ inp.G.edges)
    {B : Finset (Fin k × Fin k)} (hB : B ⊆ inp.activeEdges) (hBG' : ∀ e ∈ B, e ∉ G'.edges)
    (hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) : ℝ) ≤
      (B.card : ℝ)) :
    ∃ charge, GlobalComplexity.trialW C_w K inp.j ≤ charge ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' charge :=
  continued_charge_of_event hCw (le_of_eq hj.symm) hsub
    (ordinaryBatch_of_active TK.c_sp_trial hj hpub hB hBG' hcard)

/-- **The private-depot placement is chargeable.** If the placement deletes a set `D` of
incidences, each separated from a reader of its title by the class-constant pair scores, and
`m_H ≤ |D|`, then passing to any graph that omits `D` is a leaf event at level `H + 1`. -/
theorem privateDepot_batch_event (c_sp : ℝ) {inp : EnclosedLevelInput n K k}
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hpub : ActivePublicNotRetained K inp)
    {m : ℕ} {z : Fin m → Fin k → ℝ} (hz : ∀ a b, inp.cls a = inp.cls b → ∀ s, z s a = z s b)
    (M : Fin k ≃ Fin k) {D : Finset (Fin k × Fin k)} (hDG : D ⊆ inp.G.edges)
    (hsep : ∀ x ∈ D, M.symm x.2 ∈ inp.G.readers x.2 ∧
      ∀ sameClass : Fin k → Fin k → Prop,
        (∀ b₁ b₂, sameClass b₁ b₂ → ∀ s, z s b₁ = z s b₂) → ¬ sameClass x.1 (M.symm x.2))
    (hcard : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ D.card)
    {G' : BipOpenGraph (Fin k) (Fin k)} (hDG' : ∀ e ∈ D, e ∉ G'.edges) :
    PhaseLeafEvent TK.c_ord_trial c_sp inp.inPB inp.inPT inp.G G'
      (GlobalComplexity.levelsH K + 1) :=
  ordinaryBatch_of_active c_sp hj hpub
    (fun x hx => active_of_separated inp hz (hDG hx) (hsep x hx).1 (hsep x hx).2) hDG'
    (c_ord_cutoff_le_of_stockM_le hcard)

end Charging

/-! ## Part 4: Stock on the working slot -/

section Stock

variable {n K k : ℕ}

/-- The stock size `m_H = ⌈K / T_H⌉` of the last scale. -/
noncomputable def mH (K : ℕ) : ℕ := GlobalComplexity.stockM K (GlobalComplexity.levelsH K)

lemma one_le_mH {K : ℕ} (hK : 1 ≤ K) : 1 ≤ mH K := by
  unfold mH GlobalComplexity.stockM
  have hT := GlobalComplexity.one_le_scaleT (GlobalComplexity.levelsH K)
  exact (Nat.one_le_div_iff (by omega)).mpr (by omega)

lemma two_le_scaleT_levelsH (K : ℕ) : 2 ≤ GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by
  unfold GlobalComplexity.scaleT
  have hH := one_le_levelsH K
  calc 2 ≤ 128 ^ 1 := by norm_num
    _ ≤ 128 ^ (5 * GlobalComplexity.levelsH K) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma mH_le_k {K k : ℕ} (hK : K < 2 * k) : mH K ≤ k := by
  unfold mH GlobalComplexity.stockM
  set T := GlobalComplexity.scaleT (GlobalComplexity.levelsH K) with hTdef
  have hT2 : 2 ≤ T := two_le_scaleT_levelsH K
  have hkT : 2 * k ≤ k * T := by nlinarith
  have hlt : K + T - 1 < (k + 1) * T := by
    rw [add_mul, one_mul]; omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)

/-- Stock parameters on the working slot: `m = m_H`, the precision table of Appendix G.4
(`q = x^6`, `η = x^17`, `δ_raw = x^100`, `x = (1000k)^{-83}`), the call's reference buyer and
its private depot. -/
noncomputable def encStockP (inp : EnclosedLevelInput n K k) (hm1 : 1 ≤ mH K) (hmk : mH K ≤ k) :
    StockParams (Fin k) (Fin k) :=
  OracleLastStep1.lastStockParams k (mH K) hm1 hmk inp.G inp.r_ref inp.depot

/-- The result of the stock stage: an outcome already verified, or the slot readings and the
prepared stock. -/
abbrev EncStockOut (inp : EnclosedLevelInput n K k) (hm1 : 1 ≤ mH K) (hmk : mH K ≤ k) : Type :=
  EnclosedLevelOutcome k ⊕ ((Fin k → ℝ) × PreparedStock (encStockP inp hm1 hmk))

/-- A failed `F`-test becomes a discrepancy between the failing row and the reference buyer. -/
noncomputable def stockConvert (inp : EnclosedLevelInput n K k) (hm1 : 1 ≤ mH K) (hmk : mH K ≤ k)
    (sv : Fin k → ℝ) :
    DiscrepantSlotWitness (Fin k) ⊕ PreparedStock (encStockP inp hm1 hmk) →
      EncStockOut inp hm1 hmk
  | Sum.inl Wd => Sum.inl (.discrepancy Wd.slot Wd.discrepantBuyer inp.r_ref)
  | Sum.inr S => Sum.inr (sv, S)

/-- **The stock stage.** Every row's incoming reader reads the working slot, and
`TK.prepareStockMemo` prepares the stock of Section C.2 on it, with `m = m_H`, in the entrance
bank whose buyer `a` is the incoming reader of row `a`. -/
noncomputable def runEncStock (inp : EnclosedLevelInput n K k) (hm1 : 1 ≤ mH K)
    (hmk : mH K ≤ k) : RWTree n (EncStockOut inp hm1 hmk) :=
  (OracleDensePrelim.readW inp).bind fun sv =>
    (TK.prepareStockMemo (OracleEncBotStep1.stockBank inp inp.W_slot sv)
      (encStockP inp hm1 hmk)).map (stockConvert inp hm1 hmk sv)

/-- What the stock stage guarantees. -/
def EncStockPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hm1 : 1 ≤ mH K) (hmk : mH K ≤ k) : EncStockOut inp hm1 hmk → Prop
  | Sum.inl o => o.Sem C_w V inp ∧ ∃ D i₁ i₂, o = .discrepancy D i₁ i₂
  | Sum.inr p => (∀ a, p.1 a = inp.mval V a inp.W_slot.toSet) ∧
      PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot p.1) V
        (encStockP inp hm1 hmk) p.2

/-- The power `(N_prec k)⁻¹ ^ a` is `ypow k a`. -/
lemma inv_N_pow_eq_ypow (k a : ℕ) : (N_prec k)⁻¹ ^ a = OracleLastStep2b.ypow k a := by
  rw [OracleLastStep2b.ypow_def]
  rfl

/-- The discrepancy gap is below the stock tolerance `δ_raw = (1000k)^{-8300}`. -/
lemma discGap_le_lastDelta {k : ℕ} (hk : 1 ≤ k) :
    (N_prec k)⁻¹ ^ c_disc ≤ OracleLastStep1.lastDelta k := by
  rw [inv_N_pow_eq_ypow, OracleLastStep2b.lastDelta_eq_ypow]
  exact OracleLastStep2b.ypow_anti hk (by unfold c_disc; norm_num)

/-- The depot of an enclosed call is read by one incoming reader. -/
lemma depot_readers_card_le_one {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (hencl : j₀ < inp.j) :
    ((inp.G.readers inp.depot).image inp.reader).card ≤ 1 := by
  apply OracleEncBotStep1.card_image_le_one_of_private
  intro a b ha hb
  rw [(hinp.depot_private hencl).1 a ha, (hinp.depot_private hencl).1 b hb]

/-- **Specification of the stock stage.** A failed `F`-test is returned as a verified
discrepancy on the working slot (its gap `δ_raw` exceeds `(1000k)^{-18000}`). Otherwise the stock
is valid in the entrance bank of the working slot, normalized by each row's recorded value of
`W_slot`. The stage asks at most `k + 4000 k m_H + 6 (k + |active|) + 6 k` queries. -/
theorem runEncStock_spec (C_w : ℝ) {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (hencl : j₀ < inp.j)
    (hm1 : 1 ≤ mH K) (hmk : mH K ≤ k) :
    SpecDep V (fun out q => q ≤ k + 4000 * k * mH K + 6 * (k + inp.activeEdges.card) + 6 * k ∧
      EncStockPost C_w V inp hm1 hmk out) (runEncStock inp hm1 hmk) := by
  have hk : 1 ≤ k := hm1.trans hmk
  refine (OracleDensePrelim.readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  have hpos : ∀ a, 0 < sv a := fun a => by rw [hsv a]; exact hinp.mval_pos a
  have hV := OracleEncBotStep1.stockBank_validFor (inp := inp) hsv hpos
  have hspec := TK.prepareStockMemo_spec (OracleEncBotStep1.stockBank inp inp.W_slot sv) hV
    (encStockP inp hm1 hmk)
  have hsum := OracleEncBotStep2.sum_image_readers_le inp
  have hdep := depot_readers_card_le_one hinp hencl
  refine (SpecDep.of_spec hspec).map fun out q ⟨hout, hq⟩ => ⟨?_, ?_⟩
  · have hq' : q ≤ 4000 * k * mH K + 6 * (k + inp.activeEdges.card) + 6 * k * 1 := by
      refine hq.trans ?_
      change 4000 * k * mH K + 6 * ∑ j, ((inp.G.readers j).image inp.reader).card +
        6 * k * ((inp.G.readers inp.depot).image inp.reader).card ≤ _
      gcongr
    omega
  · rcases out with Wd | S
    · obtain ⟨hsub, -, -, -, hgap⟩ := hout
      refine ⟨⟨hsub, ?_⟩, _, _, _, rfl⟩
      have hnv := OracleEncBotStep1.stockBank_normVal (V := V) (inp := inp)
        (stk := inp.W_slot) hpos
      rw [hnv, hnv] at hgap
      change OracleLastStep1.lastDelta k < _ at hgap
      change (N_prec k)⁻¹ ^ c_disc ≤
        |inp.mval V Wd.discrepantBuyer Wd.slot.toSet /
            inp.mval V Wd.discrepantBuyer inp.W_slot.toSet -
          inp.mval V inp.r_ref Wd.slot.toSet / inp.mval V inp.r_ref inp.W_slot.toSet|
      rw [← hsv, ← hsv]
      exact (discGap_le_lastDelta hk).trans hgap.le
    · exact ⟨hsv, hout⟩

/-! ### The stock stage fits in the last-scale budget -/

/-- At the last scale `K ≤ A_H`, since `T_H ≤ K`. -/
lemma K_le_budgetA_last {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (K : ℝ) ≤ GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by
  have hT := scaleT_levelsH_le_of_cutoff hK
  have hTpos := GlobalComplexity.scaleT_pos (GlobalComplexity.levelsH K)
  have hTr : (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ≤ K := by exact_mod_cast hT
  have hTr0 : (0 : ℝ) < GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by
    exact_mod_cast hTpos
  unfold GlobalComplexity.budgetA
  rw [le_div_iff₀ hTr0]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- `k m_H ≤ 2 A_H`. -/
lemma k_mul_mH_le {K k : ℕ} (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) :
    ((k * mH K : ℕ) : ℝ) ≤ 2 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by
  set T := GlobalComplexity.scaleT (GlobalComplexity.levelsH K) with hTdef
  have hTpos : 0 < T := GlobalComplexity.scaleT_pos _
  have hTr0 : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hm : (mH K : ℝ) ≤ (K : ℝ) / T + 1 := by
    unfold mH GlobalComplexity.stockM
    rw [← hTdef]
    have h1 : (((K + T - 1) / T : ℕ) : ℝ) ≤ ((K + T - 1 : ℕ) : ℝ) / T := Nat.cast_div_le
    have h2 : ((K + T - 1 : ℕ) : ℝ) ≤ (K : ℝ) + T := by
      have : K + T - 1 ≤ K + T := Nat.sub_le _ _
      exact_mod_cast this
    calc (((K + T - 1) / T : ℕ) : ℝ) ≤ ((K + T - 1 : ℕ) : ℝ) / T := h1
      _ ≤ ((K : ℝ) + T) / T := div_le_div_of_nonneg_right h2 hTr0.le
      _ = (K : ℝ) / T + 1 := by field_simp
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hKA := K_le_budgetA_last hK
  have hA : GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) = (K : ℝ) ^ 2 / T := rfl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ mH K := Nat.cast_nonneg _
  push_cast
  calc (k : ℝ) * mH K ≤ (K : ℝ) * ((K : ℝ) / T + 1) :=
        mul_le_mul hkK' hm hm0 (Nat.cast_nonneg K)
    _ = (K : ℝ) ^ 2 / T + K := by ring
    _ ≤ 2 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by rw [hA] at hKA ⊢; linarith

/-- The last-scale budget is at least `C_w A_H`. -/
lemma C_w_mul_budgetA_le {C_w : ℝ} (hCw : 0 ≤ C_w) (K : ℕ) :
    C_w * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
      levelWorkBudget C_w K (GlobalComplexity.levelsH K + 1) := by
  rw [levelWorkBudget_eq_budgetA, Nat.add_sub_cancel]
  have hA : 0 ≤ GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by
    unfold GlobalComplexity.budgetA; positivity
  have h128 : (1 : ℝ) ≤ 128 ^ GlobalComplexity.levelsH K := one_le_pow₀ (by norm_num)
  calc C_w * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
      = C_w * 1 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by ring
    _ ≤ C_w * 128 ^ GlobalComplexity.levelsH K *
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) := by gcongr

/-- **The stock stage uses at most half of the last-scale budget** once `C_w ≥ 24000`. -/
theorem encStock_queries_le {C_w : ℝ} (hCw : 24000 ≤ C_w) {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    ((k + 4000 * k * mH K + 6 * (k + inp.activeEdges.card) + 6 * k : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hK : 25600 ^ 50 ≤ K := TK.cutoff_25600_le_K_0_trial.trans hinp.K_cutoff
  set A := GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) with hAdef
  have hKA : (K : ℝ) ≤ A := K_le_budgetA_last hK
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hkm := k_mul_mH_le hK hinp.k_le
  have haud := hinp.audience
  rw [hj, Nat.add_sub_cancel] at haud
  unfold C_aud at haud
  have hbud := C_w_mul_budgetA_le (by linarith : (0 : ℝ) ≤ C_w) K
  rw [hj]
  have hA0 : 0 ≤ A := by rw [hAdef]; unfold GlobalComplexity.budgetA; positivity
  have hcast : ((k + 4000 * k * mH K + 6 * (k + inp.activeEdges.card) + 6 * k : ℕ) : ℝ) =
      13 * (k : ℝ) + 4000 * ((k * mH K : ℕ) : ℝ) + 6 * (inp.activeEdges.card : ℝ) := by
    push_cast; ring
  rw [hcast]
  nlinarith

end Stock

/-! ## Part 5: Stock readings are constant on incoming classes -/

section ClassConstant

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- Rows of one class read new cake in one measure. -/
lemma mval_eq_of_cls_eq {a b : Fin k} (h : inp.cls a = inp.cls b) (S : Set ℝ) :
    inp.mval V a S = inp.mval V b S := by
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, h]

/-- Normalized stock readings on the working slot are constant on classes. -/
lemma stock_normVal_eq_of_cls_eq {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a) {a b : Fin k}
    (h : inp.cls a = inp.cls b) (S : Set ℝ) :
    (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V a S =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V b S := by
  rw [OracleEncBotStep1.stockBank_normVal hpos, OracleEncBotStep1.stockBank_normVal hpos, hsv a,
    hsv b, mval_eq_of_cls_eq h, mval_eq_of_cls_eq (V := V) h]

/-- **Pair scores in reserve units are class-constant.** For any two lists of slots, the score
`(v_a(L) - v_a(R)) / b_a` of a prepared stock on the working slot, with `b_a` the cutoff reserve
value, depends only on the class of `a`. This is the hypothesis `hz` of
`privateDepot_batch_event` for the foreground pairs of the stock. -/
lemma stock_pairScore_eq_of_cls_eq {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {hm1 : 1 ≤ mH K} {hmk : mH K ≤ k} {S : PreparedStock (encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (encStockP inp hm1 hmk) S)
    {m : ℕ} (P Q : Fin m → Set ℝ) {a b : Fin k} (h : inp.cls a = inp.cls b) (s : Fin m) :
    ((OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V a (P s) -
        (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V a (Q s)) / S.bVal a =
      ((OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V b (P s) -
        (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V b (Q s)) / S.bVal b := by
  rw [hS.hbVal a, hS.hbVal b, stock_normVal_eq_of_cls_eq hsv hpos h,
    stock_normVal_eq_of_cls_eq hsv hpos h, stock_normVal_eq_of_cls_eq hsv hpos h]

end ClassConstant

end LeanCubic.UpperBound.OracleEncBotFull
