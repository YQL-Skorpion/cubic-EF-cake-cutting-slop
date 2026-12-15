import LeanCubic.UpperBound.OracleEncBotComplete
import LeanCubic.UpperBound.OracleDenseMaster

/-!
# The enclosed last scale: the block-run bound of the decision table

This module gives the decision table of `OracleEncBotAuditV2` the block-run bound of Appendix H.1
(`DenseOutFrag2`) at the last scale. We want every leaf of the table to grant only a bounded
number of runs per joint block. This holds once every family of pieces is cut in one order in which
the joint blocks are intervals. A stock-ordered layout stage cuts its families in the stock's order
`stockOrder k`, while the table pays its pools in the order of `Fin k`. So we rename the titles by
`σ = (stockOrder k).symm`. On the renamed titles both orders are the order of `Fin k`, and the
joint blocks `blk ∘ σ` are its intervals.

## What the module proves

1. *The precondition of the table survives the renaming* (Part 1). `relabelEncL σ L` renames the
   owners of every piece (`relabelLay`, `relabelEncWitness`), reindexes the home backups and the
   open-edge tables, and renames the returns of the calibrated exit. The private-price fit does not
   see the names of the titles (`optFit_g_le`, `fitL_relabel_b_eq`), so the private-price errors
   agree (`b_err_relabel`). Since the views of the renamed layouts are the renamed views up to order
   (`srcLay_relabel_perm`, `witLay_relabel_perm`), `relabelEncL_validP` transports
   `EncTwoLayoutsV2.ValidP` to `relabelTitlesInp σ inp`.
2. *A pool recut has one run per pool slot on every interval of titles* (Part 2).
   `TK.recutSlotPool` hands the pool out from left to right, so the titles of an interval
   `[lo, hi]` hold what was left before `lo` minus what is left after `hi`, and this difference has
   at most one run per pool slot (`FillReach.diff`), whatever the replies
   (`leaves_recutSlotPool_runs`). Together with the extra pieces counted in
   `OracleDenseNarrowPay`, this is `recutSlotPool_runs_and_extra`. Every verified payment of
   Lemma A.3 in the order of `Fin k` inherits both bounds (`leaves_payClosedSlot`), and every passed
   boundary shift of Lemma C.4 is a consecutive partition of the shell (`leaves_withdrawAnchor`).
3. *Counting the pieces of a leaf* (Part 3). A leaf grants, to every title outside a set `Δ` of at
   most three titles, its static pieces, its shell grant and its payment. We count the static
   pieces by consecutive families with exceptions (`FamDecomp`, `ViewShape`), the shell grants as
   one family that skips the depot (`shell_offD_runs`), the payment by its runs on intervals, and
   the titles of `Δ` piece by piece (`blockRuns_le_offD`). `frag_assemble` turns these counts into
   `DenseGrantsFrag2` at level `H + 1`.
4. *Every leaf of the table* (Part 4). `runEncBotAuditV2_frag_leaves` follows the table through
   every branch, namely the zero branch and the two-crop divisions on a source view, and the saved
   accounts, the exchanges, the graph divisions, the private-price payments and the failed
   calibrations on a destination view. It asks for the shape `AuditShape` of the layouts in the
   order of `Fin k`.
5. *The shape in the stock's order* (Part 5). `StockLayoutShape` asks that the shells are cut
   depot-first in the stock's order and that the static pieces of every view are at most three
   consecutive families cut in the stock's order. By `auditShape_of_stock`, the renamed layouts then
   have `AuditShape`.
6. *The decision table on stock-ordered layouts* (Part 6). `runEncBotAuditV2_complete_spec` runs
   the table on the renamed entrance and layouts and renames the return back. Within half of the
   level budget, it returns a verified outcome whose early divisions hold at most `10` entries and
   whose grants satisfy `DenseOutFrag2` for `blk` at the last scale, as soon as the calibrated exit
   does the same. `runEncBotAuditV2_complete_spec'` states the chart bound as `divSlotCap`.

## Choices that differ from the prompt

* *The runs of a pool recut.* We prove at most `|pool|` runs per block (as the prompt's own
  argument for `|pool| ≤ 2` gives), not `#blocks + 2 |pool| + 2`, and we need no disjointness of
  the grants for it. For the table's pools of at most two slots, this is `2 B_*` runs.
* *The stock-ordered shape.* `StockLayoutShape` takes no block map, and it states the decomposition
  on the static grants of each view, that is the core together with the home backups at home,
  since the two backups of a title form one consecutive family only together (`pairSlot_consec`).
  It does not mention `PreparedStock`. The home pairs are one of the three families, and the link
  from a stock with `LocAdj` to `homeBk` is left to the layout stage.
* *The calibrated exit.* Its hypothesis is split into `ExitShape` leaves and leaves with the
  invariant. The weights of the invariant come from `inp.Valid` (`sum_wt_le_budget`), so
  `ClassSizeInv` is not needed.

## What remains open

No module builds stock-ordered layouts yet. `OracleEncBotDebitLay` cuts its bases with
`cutGrantSlots` in the order of `Fin k` and its home backups in the opaque order `stockPos`. So
`StockLayoutShape`, the precondition `ValidP` of such layouts, and a calibrated exit with the
invariant remain hypotheses of `runEncBotAuditV2_complete_spec`.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotAuditFrag

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Renaming the titles of the two layouts -/

section RelabelLay

variable {k : ℕ}

/-- Rename the owners of a layout: an entry owned by `t` becomes owned by `σ.symm t`. Held entries
do not change. -/
def relabelLay (σ : Fin k ≃ Fin k) (X : Lay k) : Lay k :=
  X.map fun p => (p.1, Sum.map σ.symm id p.2)

variable (σ : Fin k ≃ Fin k)

lemma relabelLay_slots (X : Lay k) : (relabelLay σ X).slots = X.slots := by
  unfold relabelLay Lay.slots
  rw [List.map_map]
  rfl

lemma owns_relabel (t : Fin k) (p : CakeSlot × (Fin k ⊕ ℝ)) :
    Lay.owns t (p.1, Sum.map σ.symm id p.2) = Lay.owns (σ t) p := by
  rcases p with ⟨S, t' | s⟩
  · simp only [Lay.owns, Sum.map_inl, decide_eq_decide]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  · rfl

lemma relabelLay_grantsOf (X : Lay k) (t : Fin k) :
    (relabelLay σ X).grantsOf t = X.grantsOf (σ t) := by
  unfold relabelLay Lay.grantsOf
  rw [List.filter_map, List.map_map]
  have h : (Lay.owns t ∘ fun p : CakeSlot × (Fin k ⊕ ℝ) => (p.1, Sum.map σ.symm id p.2)) =
      Lay.owns (σ t) := by
    funext p; exact owns_relabel σ t p
  rw [h]
  rfl

lemma relabelLay_append (X Y : Lay k) :
    relabelLay σ (X ++ Y) = relabelLay σ X ++ relabelLay σ Y := List.map_append

/-- The slots of a layout, up to order, determine its physical validity. -/
lemma phys_of_slots_perm {W : Set ℝ} {X Y : Lay k} (hXY : X.slots.Perm Y.slots)
    (h : Lay.Phys W X) : Lay.Phys W Y where
  pw := h.pw.perm hXY (by intro S T hST; exact hST.symm)
  cover := by rw [← OracleDenseAuditG3.slotListSet_perm hXY]; exact h.cover

lemma slots_perm_of_perm {X Y : Lay k} (h : X.Perm Y) : X.slots.Perm Y.slots := h.map _

lemma grantsOf_perm_of_perm {X Y : Lay k} (h : X.Perm Y) (t : Fin k) :
    (X.grantsOf t).Perm (Y.grantsOf t) := (h.filter _).map _

lemma finRange_map_perm (τ : Fin k ≃ Fin k) : ((List.finRange k).map τ).Perm (List.finRange k) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map τ.injective)
    (List.nodup_finRange k)).mpr fun a => ?_
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨τ.symm a, by simp⟩

/-- Reindexing a shell layout by a permutation of its positions. -/
lemma shLay_reindex_perm (τ : Fin k ≃ Fin k) (S : Fin k → CakeSlot) (o : Fin k → Fin k) :
    (shLay (fun s => S (τ s)) (fun s => o (τ s))).Perm (shLay S o) := by
  unfold shLay
  have : ((List.finRange k).map fun s => (S (τ s), (Sum.inl (o (τ s)) : Fin k ⊕ ℝ))) =
      ((List.finRange k).map τ).map fun s => (S s, (Sum.inl (o s) : Fin k ⊕ ℝ)) := by
    rw [List.map_map]; rfl
  rw [this]
  exact (finRange_map_perm τ).map _

lemma relabelLay_shLay (S : Fin k → CakeSlot) (o : Fin k → Fin k) :
    relabelLay σ (shLay S o) = shLay S (fun s => σ.symm (o s)) := by
  unfold relabelLay shLay
  rw [List.map_map]
  rfl

/-- The home-backup layout of the renamed titles is the renamed home-backup layout, up to order. -/
lemma shLay_comp_perm (S : Fin k → CakeSlot) :
    (shLay (fun t => S (σ t)) id).Perm (relabelLay σ (shLay S id)) := by
  rw [relabelLay_shLay]
  have h := shLay_reindex_perm σ S (fun s => σ.symm s)
  simp only [Equiv.symm_apply_apply] at h
  exact h

end RelabelLay

/-! ### The private fit does not see the names of the titles -/

section FitRelabel

variable {k : ℕ}

open BipOpenGraph in
lemma fitMaxError_map_equiv (φ : Fin k × Fin k ≃ Fin k × Fin k) (F : Finset (Fin k × Fin k))
    (A : Fin k → Fin k → ℝ) (u : Fin k → ℝ) (p : Fin k → ℝ) (A' : Fin k → Fin k → ℝ)
    (u' : Fin k → ℝ) (p' : Fin k → ℝ)
    (h : ∀ e ∈ F, |A (φ e).1 (φ e).2 - u (φ e).1 - p (φ e).2| = |A' e.1 e.2 - u' e.1 - p' e.2|) :
    fitMaxError (F.map φ.toEmbedding) A u p = fitMaxError F A' u' p' := by
  unfold fitMaxError
  by_cases hF : F.Nonempty
  · have hF' : (F.map φ.toEmbedding).Nonempty := hF.map
    simp only [hF', hF, ↓reduceDIte]
    rw [Finset.sup'_map]
    exact Finset.sup'_congr hF rfl fun e he => h e he
  · have hF' : ¬ (F.map φ.toEmbedding).Nonempty := by rwa [Finset.map_nonempty]
    simp only [hF', hF, ↓reduceDIte]

/-- **Renaming titles does not change the optimal private fit error.** If `G'` is `G` with title
`t` renamed `τ t`, and `A'` is `A` renamed the same way, every optimal fit of `(G, A)` has error at
most that of any optimal fit of `(G', A')`. -/
theorem optFit_g_le {G G' : BipOpenGraph (Fin k) (Fin k)} {H : Finset (Fin k)} {d : ℕ}
    {A A' : Fin k → Fin k → ℝ} (τ : Fin k ≃ Fin k)
    (hG : ∀ i t, (i, t) ∈ G'.edges ↔ (i, τ.symm t) ∈ G.edges)
    (hA : ∀ i t, A' i t = A i (τ.symm t))
    (f1 : OptimalPrivateFit G H d A) (f2 : OptimalPrivateFit G' H d A') : f1.g ≤ f2.g := by
  classical
  -- `φ` sends an incidence of `G'` to the incidence of `G` it renames
  let φ : Fin k × Fin k ≃ Fin k × Fin k := (Equiv.refl (Fin k)).prodCongr τ.symm
  have hφ : ∀ e : Fin k × Fin k, φ e = (e.1, τ.symm e.2) := fun _ => rfl
  have hread : ∀ t, G'.readers t = G.readers (τ.symm t) := by
    intro t; ext i; simp only [BipOpenGraph.mem_readers, hG]
  have hdeg : ∀ t, G'.titleDeg t = G.titleDeg (τ.symm t) := by
    intro t; unfold BipOpenGraph.titleDeg; rw [hread]
  have hpriv : ∀ t, G'.IsPrivateTo H t ↔ G.IsPrivateTo H (τ.symm t) := by
    intro t; unfold BipOpenGraph.IsPrivateTo; rw [hread]
  have hheavy : G.heavyPrivateEdges H d = (G'.heavyPrivateEdges H d).map φ.toEmbedding := by
    ext ⟨i, t⟩
    simp only [Finset.mem_map_equiv, BipOpenGraph.mem_heavyPrivateEdges]
    have e1 : φ.symm (i, t) = (i, τ t) := by
      apply φ.injective; rw [Equiv.apply_symm_apply, hφ]; simp
    rw [e1]
    simp only [hG, hdeg, hpriv, Equiv.symm_apply_apply]
  have hw : ∀ e, G.edgeWeight (φ e) = G'.edgeWeight e := by
    intro e; unfold BipOpenGraph.edgeWeight; rw [hdeg, hφ]
  let S' := f2.S.map φ.toEmbedding
  have hS'sub : S' ⊆ G.heavyPrivateEdges H d := by
    rw [hheavy]; exact Finset.map_subset_map.mpr f2.S_subset
  have hS'wt : ∑ e ∈ S', G.edgeWeight e ≤ (1 : ℝ) / 8 := by
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, hw]
    exact f2.S_weight_le
  have hmin := f1.is_min S' hS'sub hS'wt f2.u (fun t => f2.p (τ t))
  have heq : fitMaxError (G.heavyPrivateEdges H d \ S') A f2.u (fun t => f2.p (τ t)) = f2.g := by
    unfold OptimalPrivateFit.g
    rw [hheavy, ← Finset.map_sdiff]
    refine fitMaxError_map_equiv φ _ A _ _ A' _ _ fun e _ => ?_
    rw [hφ, hA]
    simp
  unfold OptimalPrivateFit.g at hmin ⊢
  rw [heq] at hmin
  exact hmin

end FitRelabel

/-! ### The relabelled layouts -/

section RelabelL

variable {n K k : ℕ}

/-- A witness whose core is owned by the renamed titles: the title `t` becomes `σ.symm t`. -/
def relabelEncWitness (σ : Fin k ≃ Fin k) (w : EncWitness k) : EncWitness k :=
  { w with core := w.core.map fun p => (p.1, σ.symm p.2) }

/-- **The two layouts on the renamed titles.** The new title `t` is the old title `σ t`, as in
`relabelTitlesInp σ`. The owners of every piece are renamed, the home backups and the open-edge
tables are reindexed, and the calibrated exit renames its returns. The rows, the slots and the
recorded values do not change. -/
def relabelEncL (σ : Fin k ≃ Fin k) (L : EncTwoLayoutsV2 n K k) : EncTwoLayoutsV2 n K k where
  toEncTwoLayouts :=
    { L.toEncTwoLayouts with
      ord := fun a => (L.ord a).trans σ.symm
      homeBk := fun t b => L.homeBk (σ t) b
      srcCore := fun a => (L.srcCore a).map fun p => (p.1, σ.symm p.2)
      A_open := fun a i t => L.A_open a i (σ t)
      M_open := fun a => (L.M_open a).trans σ.symm
      wit := fun i => relabelEncWitness σ (L.wit i)
      wit0 := relabelEncWitness σ L.wit0
      runCalibrated := L.runCalibrated.map (relabelTitlesOut σ.symm) }
  sv := L.sv

variable (σ : Fin k ≃ Fin k) (L : EncTwoLayoutsV2 n K k)

lemma ownedLay_relabel (core : List (CakeSlot × Fin k)) :
    EncTwoLayouts.ownedLay (core.map fun p => (p.1, σ.symm p.2)) =
      relabelLay σ (EncTwoLayouts.ownedLay core) := by
  unfold EncTwoLayouts.ownedLay relabelLay
  simp only [List.map_map]
  rfl

lemma cHeld_relabel (s : ℝ) :
    relabelLay σ (L.cHeld s) = (relabelEncL σ L).cHeld s := by
  unfold EncTwoLayouts.cHeld
  change relabelLay σ (match L.C_opt with | some C => [(C, Sum.inr s)] | none => []) =
    (match L.C_opt with | some C => [(C, Sum.inr s)] | none => [])
  cases L.C_opt <;> rfl

lemma cHeldI_relabel (I : EncFineDecisionInput n K k) (s : ℝ) :
    relabelLay σ (I.cHeld s) = I.cHeld s := by
  unfold EncFineDecisionInput.cHeld
  cases I.C_opt <;> rfl

/-- The source view of the renamed layouts is the renamed source view, up to order. -/
lemma srcLay_relabel_perm (d : Fin k) (a : Fin 2) :
    ((relabelEncL σ L).srcLay (σ.symm d) a).Perm (relabelLay σ (L.srcLay d a)) := by
  unfold EncTwoLayouts.srcLay EncTwoLayouts.bk2Lay
  simp only [relabelLay_append]
  refine List.Perm.append (List.Perm.append (List.Perm.append ?_
    (List.Perm.append ?_ ?_)) ?_) ?_
  · exact (ownedLay_relabel σ (L.srcCore a)) ▸ List.Perm.refl _
  · exact shLay_comp_perm σ (fun t => L.homeBk t 0)
  · exact shLay_comp_perm σ (fun t => L.homeBk t 1)
  · exact List.Perm.refl _
  · rw [cHeld_relabel]

/-- The destination view of a renamed witness is the renamed destination view, up to order. -/
lemma witLay_relabel_perm (d : Fin k) (w : EncWitness k) :
    ((relabelEncL σ L).witLay (σ.symm d) (relabelEncWitness σ w)).Perm
      (relabelLay σ (L.witLay d w)) := by
  unfold EncTwoLayouts.witLay EncFineDecisionInput.layout₀ EncFineDecisionInput.hostLay
  simp only [relabelLay_append]
  refine List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.append ?_ ?_) ?_) ?_) ?_
  · unfold EncFineDecisionInput.coreLay relabelLay
    simp only [EncTwoLayouts.passIn, relabelEncWitness, List.map_map]
    exact List.Perm.refl _
  · refine List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.append ?_ ?_) ?_) ?_) ?_
    · have h := shLay_comp_perm σ (fun t => L.homeBk t 0)
      unfold shLay at h
      exact h
    · unfold relabelLay; simp only [List.map_map]; exact List.Perm.refl _
    · exact List.Perm.refl _
    · unfold relabelLay; simp only [List.map_map]; exact List.Perm.refl _
    · exact List.Perm.refl _
  · rw [relabelLay_shLay]; exact List.Perm.refl _
  · exact List.Perm.refl _
  · rw [cHeldI_relabel]; exact List.Perm.refl _

lemma isWit_relabel {w : EncWitness k} (hw : (relabelEncL σ L).IsWit w) :
    ∃ w₀, L.IsWit w₀ ∧ w = relabelEncWitness σ w₀ := by
  rcases hw with rfl | ⟨a, rfl⟩
  · exact ⟨L.wit0, Or.inl rfl, rfl⟩
  · exact ⟨L.wit a, Or.inr ⟨a, rfl⟩, rfl⟩

end RelabelL

section ValidTransport

variable {n K k : ℕ}

/-- **The private-price fit of the renamed entrance has the same error bound.** -/
theorem fitL_relabel_b_eq (σ : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (c : Fin inp.numCls) :
    (fitL (relabelTitlesInp σ inp) sv c).b = (fitL inp sv c).b := by
  unfold OptimalPrivateFit.b
  congr 1
  refine le_antisymm ?_ ?_
  · refine optFit_g_le σ (G := relG σ.symm inp.G) (G' := inp.G) ?_ ?_ _ _
    · intro i t; rw [mem_relG]; simp
    · intro i t
      simp only [OracleDensePrelim.normTable, rel_A, Equiv.apply_symm_apply]
  · refine optFit_g_le σ.symm (G := inp.G) (G' := relG σ.symm inp.G) ?_ ?_ _ _
    · intro i t; rw [mem_relG]
    · intro i t
      simp only [OracleDensePrelim.normTable, rel_A, Equiv.symm_symm]

lemma b_err_relabel (σ : Fin k ≃ Fin k) (L : EncTwoLayoutsV2 n K k)
    (inp : EnclosedLevelInput n K k) (i : Fin k) :
    (relabelEncL σ L).b_err (relabelTitlesInp σ inp) i = L.b_err inp i := by
  unfold EncTwoLayoutsV2.b_err
  show (fitL (relabelTitlesInp σ inp) L.sv (inp.cls i)).b * L.sv i = _
  rw [fitL_relabel_b_eq]

lemma relabel_edge_iff (σ : Fin k ≃ Fin k) {G : BipOpenGraph (Fin k) (Fin k)} {i t : Fin k} :
    (i, t) ∈ (relG σ.symm G).edges ↔ (i, σ t) ∈ G.edges := by
  rw [mem_relG, Equiv.symm_symm]

lemma relabel_depot_iff (σ : Fin k ≃ Fin k) {G : BipOpenGraph (Fin k) (Fin k)} {i d : Fin k} :
    (i, σ.symm d) ∈ (relG σ.symm G).edges ↔ (i, d) ∈ G.edges := by
  rw [relabel_edge_iff, Equiv.apply_symm_apply]

lemma score_congr_perm {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {g g' : Fin k → List CakeSlot} (h : ∀ b, (g b).Perm (g' b)) (a b : Fin k) :
    inp.score V g a b = inp.score V g' a b := by
  unfold EnclosedLevelInput.score
  rw [OracleDenseAuditG3.slotListSet_perm (h b)]

/-- The score of a renamed layout on the renamed entrance. -/
lemma score_relabelLay {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (σ : Fin k ≃ Fin k) {X Y : Lay k} (hXY : Y.Perm (relabelLay σ X)) (a t : Fin k) :
    (relabelTitlesInp σ inp).score V Y.grantsOf a t = inp.score V X.grantsOf a (σ t) := by
  rw [rel_score]
  refine score_congr_perm (fun l => ?_) a (σ t)
  refine (grantsOf_perm_of_perm hXY _).trans ?_
  rw [relabelLay_grantsOf, Equiv.apply_symm_apply]

/-- **The precondition of the decision table survives the renaming of titles.** -/
theorem relabelEncL_validP {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (σ : Fin k ≃ Fin k) {L : EncTwoLayoutsV2 n K k} (hL : L.ValidP C_w V inp) :
    (relabelEncL σ L).ValidP C_w V (relabelTitlesInp σ inp) where
  ord_zero a hk := by
    show σ.symm (L.ord a ⟨0, hk⟩) = σ.symm inp.depot
    rw [hL.ord_zero a hk]
  shell_part a hk := hL.shell_part a hk
  src_phys a := by
    refine phys_of_slots_perm ?_ (hL.src_phys a)
    have h := slots_perm_of_perm (srcLay_relabel_perm σ L inp.depot a)
    rw [relabelLay_slots] at h
    exact h.symm
  src_score a i t hit := by
    show L.A_open a i (σ t) = _
    rw [hL.src_score a i (σ t) ((relabel_edge_iff σ).mp hit)]
    exact (score_relabelLay σ (srcLay_relabel_perm σ L inp.depot a) i t).symm
  wit_phys w hw := by
    obtain ⟨w₀, hw₀, rfl⟩ := isWit_relabel σ L hw
    refine phys_of_slots_perm ?_ (hL.wit_phys w₀ hw₀)
    have h := slots_perm_of_perm (witLay_relabel_perm σ L inp.depot w₀)
    rw [relabelLay_slots] at h
    exact h.symm
  wit_score w hw i t hit := by
    obtain ⟨w₀, hw₀, rfl⟩ := isWit_relabel σ L hw
    show L.A_open w₀.dst i (σ t) = _
    rw [hL.wit_score w₀ hw₀ i (σ t) ((relabel_edge_iff σ).mp hit)]
    exact (score_relabelLay σ (witLay_relabel_perm σ L inp.depot w₀) i t).symm
  wit_sub w hw := by
    obtain ⟨w₀, hw₀, rfl⟩ := isWit_relabel σ L hw
    exact hL.wit_sub w₀ hw₀
  wit_ref a := hL.wit_ref a
  M_perfect a := (relG_matching (L.M_open a)).mpr (hL.M_perfect a)
  sv_eq i := hL.sv_eq i
  D_ge a i := by
    show (relG σ.symm inp.G).rowShortfall (fun i t => L.A_open a i (σ.symm.symm t))
      ((L.M_open a).trans σ.symm) i ≤ L.D_err i + _
    rw [relG_rowShortfall, b_err_relabel]
    exact hL.D_ge a i
  c_eq i := hL.c_eq i
  c_pos C hC := hL.c_pos C hC
  Fsh_ge := hL.Fsh_ge
  anchor_share := hL.anchor_share
  shell_share a s hs := hL.shell_share a s hs
  dem_fit i := by
    rw [b_err_relabel]
    exact hL.dem_fit i
  anchor_bk i t h := by
    have h' : (i, σ t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges :=
      h.imp (relabel_edge_iff σ).mp (relabel_depot_iff σ).mp
    exact hL.anchor_bk i (σ t) h'
  T_bk a i t h := by
    have h' : (i, σ t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges :=
      h.imp (relabel_edge_iff σ).mp (relabel_depot_iff σ).mp
    exact hL.T_bk a i (σ t) h'
  wit_cover a h1 h2 := by
    rw [b_err_relabel] at h1
    exact hL.wit_cover a h1 h2
  wit_bk a h1 := by
    rw [b_err_relabel] at h1
    rcases hL.wit_bk a h1 with h | h
    · exact Or.inl h
    · refine Or.inr fun i t ht => ?_
      have h' : (i, σ t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges :=
        ht.imp (relabel_edge_iff σ).mp (relabel_depot_iff σ).mp
      exact h i (σ t) h'
  zVal_eq Z a h i := hL.zVal_eq Z a h i
  cal_fail h := by
    obtain ⟨Z, a, C, hZ, hC, hZd, haZ, hcpos, w, hw⟩ := hL.cal_fail h
    exact ⟨Z, a, C, hZ, hC, List.mem_map.mpr ⟨(Z, inp.depot), hZd, rfl⟩, haZ, hcpos, w, hw⟩
  calibrated C hC hpos hcal hD hb := by
    have hb' : ∀ i, L.b_err inp i ≤ 100 * L.mode.t_trig k * L.cVal i := by
      intro i; rw [← b_err_relabel σ L inp i]; exact hb i
    refine (hL.calibrated C hC hpos hcal hD hb').map fun out q h => ⟨h.1, ?_⟩
    rw [sem_relabelTitlesOut_iff, relabelTitlesInp_symm]
    exact h.2

end ValidTransport

/-! ## Part 2: The runs of a pool recut

`TK.recutSlotPool` hands out the pool from left to right in the order of `Fin m`: every title
takes a prefix of what is left, and the last title also takes the final remainder. So the titles
of an interval `[lo, hi]` together hold what was left before `lo` minus what is left after `hi`,
and this difference has at most one run per pool slot, whatever the replies. -/

section PoolRecut

open OracleDenseNarrowPay

variable {n : ℕ}

/-- The cake still in a weighted pool. -/
abbrev wset (A : List (CakeSlot × ℝ)) : Set ℝ := slotListSet (A.map Prod.fst)

/-- `B` is what is left of the pool `A` after some steps of `TK.fillOneSlotQuota`: a prefix of the
first slot is cut off, or the first slot is used up. -/
inductive FillReach : List (CakeSlot × ℝ) → List (CakeSlot × ℝ) → Prop
  | refl (A : List (CakeSlot × ℝ)) : FillReach A A
  | suffix {S S' : CakeSlot} {v v' : ℝ} {rest : List (CakeSlot × ℝ)} :
      S.leftEnd ≤ S'.leftEnd → S'.rightEnd = S.rightEnd →
      FillReach ((S, v) :: rest) ((S', v') :: rest)
  | drop {S : CakeSlot} {v : ℝ} {rest B : List (CakeSlot × ℝ)} :
      FillReach rest B → FillReach ((S, v) :: rest) B

lemma suffix_subset {S S' : CakeSlot} (hl : S.leftEnd ≤ S'.leftEnd)
    (hr : S'.rightEnd = S.rightEnd) : S'.toSet ⊆ S.toSet :=
  Set.Ioc_subset_Ioc hl hr.le

/-- Cutting a prefix off the first slot of a disjoint pool removes exactly that prefix. -/
lemma suffix_diff {S S' : CakeSlot} {R : Set ℝ} (_hl : S.leftEnd ≤ S'.leftEnd)
    (hr : S'.rightEnd = S.rightEnd) (hd : Disjoint S.toSet R) :
    Set.Ioc S.leftEnd S'.leftEnd = (S.toSet ∪ R) \ (S'.toSet ∪ R) := by
  have h1 : S'.leftEnd ≤ S.rightEnd := hr ▸ S'.hLe
  ext x
  simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_union, CakeSlot.toSet, not_or]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hxS : x ∈ S.toSet := ⟨hx1, hx2.trans h1⟩
    exact ⟨Or.inl ⟨hx1, hx2.trans h1⟩, fun h => by linarith [h.1],
      fun hR => Set.disjoint_left.mp hd hxS hR⟩
  · rintro ⟨hx | hx, hn1, hn2⟩
    · refine ⟨hx.1, ?_⟩
      by_contra hc
      exact hn1 ⟨lt_of_not_ge hc, hr ▸ hx.2⟩
    · exact absurd hx hn2

lemma drop_diff {S R B : Set ℝ} (hB : B ⊆ R) (hd : Disjoint S R) :
    S ∪ (R \ B) = (S ∪ R) \ B := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (hx | ⟨hx, hxB⟩)
    · exact ⟨Or.inl hx, fun h => Set.disjoint_left.mp hd hx (hB h)⟩
    · exact ⟨Or.inr hx, hxB⟩
  · rintro ⟨hx | hx, hxB⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hxB⟩

namespace FillReach

lemma trans {A B C : List (CakeSlot × ℝ)} (h1 : FillReach A B) (h2 : FillReach B C) :
    FillReach A C := by
  induction h1 generalizing C with
  | refl => exact h2
  | suffix hl hr =>
      cases h2 with
      | refl => exact .suffix hl hr
      | suffix hl' hr' => exact .suffix (hl.trans hl') (hr'.trans hr)
      | drop h => exact .drop h
  | drop _ ih => exact .drop (ih h2)

lemma to_nil : ∀ A : List (CakeSlot × ℝ), FillReach A []
  | [] => .refl []
  | (_, _) :: rest => .drop (to_nil rest)

lemma length_le {A B : List (CakeSlot × ℝ)} (h : FillReach A B) : B.length ≤ A.length := by
  induction h with
  | refl => exact le_rfl
  | suffix => simp
  | drop _ ih => simp only [List.length_cons]; omega

lemma subset {A B : List (CakeSlot × ℝ)} (h : FillReach A B) : wset B ⊆ wset A := by
  induction h with
  | refl => exact subset_rfl
  | suffix hl hr =>
      simp only [wset, List.map_cons, slotListSet_cons]
      exact Set.union_subset_union (suffix_subset hl hr) subset_rfl
  | drop _ ih =>
      simp only [wset, List.map_cons, slotListSet_cons] at ih ⊢
      exact ih.trans Set.subset_union_right

lemma pw {A B : List (CakeSlot × ℝ)} (h : FillReach A B) (hA : SlotsPW (A.map Prod.fst)) :
    SlotsPW (B.map Prod.fst) := by
  induction h with
  | refl => exact hA
  | suffix hl hr =>
      simp only [List.map_cons, SlotsPW, List.pairwise_cons] at hA ⊢
      exact ⟨fun T hT => (hA.1 T hT).mono_left (suffix_subset hl hr), hA.2⟩
  | drop _ ih =>
      simp only [List.map_cons, SlotsPW, List.pairwise_cons] at hA
      exact ih hA.2

lemma disj_head {S : CakeSlot} {v : ℝ} {rest : List (CakeSlot × ℝ)}
    (hA : SlotsPW (((S, v) :: rest).map Prod.fst)) : Disjoint S.toSet (wset rest) := by
  simp only [List.map_cons, SlotsPW, List.pairwise_cons] at hA
  rw [wset, disjoint_comm, OracleDenseAuditG3.disjoint_slotListSet_left]
  intro T hT
  exact (hA.1 T hT).symm

/-- **What a fill step removes has at most one run per slot of the pool.** -/
lemma diff {A B : List (CakeSlot × ℝ)} (h : FillReach A B) (hA : SlotsPW (A.map Prod.fst)) :
    ∃ D : List CakeSlot, SlotsPW D ∧ D.length ≤ A.length ∧
      slotListSet D = wset A \ wset B := by
  induction h with
  | refl A => exact ⟨[], List.Pairwise.nil, Nat.zero_le _, by simp [slotListSet_nil]⟩
  | @suffix S S' v v' rest hl hr =>
      have hle : S'.leftEnd ≤ 1 := S'.hLe.trans S'.hRight
      refine ⟨[⟨S.leftEnd, S'.leftEnd, S.hLeft, hl, hle⟩], List.pairwise_singleton _ _,
        by simp, ?_⟩
      rw [slotListSet_singleton]
      simp only [wset, List.map_cons, slotListSet_cons]
      exact suffix_diff hl hr (disj_head hA)
  | @drop S v rest B h' ih =>
      have hd := disj_head hA
      have hA' : SlotsPW (rest.map Prod.fst) := by
        simp only [List.map_cons, SlotsPW, List.pairwise_cons] at hA; exact hA.2
      obtain ⟨D, hD, hlen, hset⟩ := ih hA'
      refine ⟨S :: D, List.pairwise_cons.mpr ⟨fun T hT => ?_, hD⟩, by
        simp only [List.length_cons]; omega, ?_⟩
      · have hT : T.toSet ⊆ wset rest := by
          intro x hx
          have : x ∈ slotListSet D := OracleDenseAuditG3.subset_slotListSet hT hx
          rw [hset] at this
          exact this.1
        exact hd.mono_right hT
      · rw [slotListSet_cons, hset]
        simp only [wset, List.map_cons, slotListSet_cons]
        exact drop_diff h'.subset hd

end FillReach

lemma leaves_and {α : Type} {P Q : α → Prop} {t : RWTree n α} (hP : Leaves P t)
    (hQ : Leaves Q t) : Leaves (fun x => P x ∧ Q x) t := by
  induction hP with
  | pure hp => cases hQ with | pure hq => exact .pure ⟨hp, hq⟩
  | eval _ ih => cases hQ with | eval hk => exact .eval fun r => ih r (hk r)
  | cut _ ih => cases hQ with | cut hk => exact .cut fun r => ih r (hk r)

lemma leaves_fillOne (r : Fin n) :
    ∀ (wpool : List (CakeSlot × ℝ)) (q : ℝ),
      Leaves (fun res : List CakeSlot × List (CakeSlot × ℝ) => FillReach wpool res.2 ∧
        (SlotsPW (wpool.map Prod.fst) → slotListSet res.1 = wset wpool \ wset res.2))
        (TK.fillOneSlotQuota r q wpool)
  | [], q => by
    simp only [TK.fillOneSlotQuota]
    exact .pure ⟨.refl _, fun _ => by simp [slotListSet_nil]⟩
  | (S, vS) :: rest, q => by
    simp only [TK.fillOneSlotQuota]
    split_ifs with h1 h2
    · exact .pure ⟨.refl _, fun _ => by simp [slotListSet_nil]⟩
    · refine .cut fun x => .pure ⟨.suffix (S.leftEnd_le_clamp x) rfl, fun hpw => ?_⟩
      show slotListSet [S.prefixAt x] = wset ((S, vS) :: rest) \ wset ((S.suffixAt x, vS - q) :: rest)
      rw [slotListSet_singleton]
      show Set.Ioc S.leftEnd (S.clamp x) = _
      simp only [wset, List.map_cons, slotListSet_cons]
      exact suffix_diff (S' := S.suffixAt x) (S.leftEnd_le_clamp x) rfl
        (FillReach.disj_head hpw)
    · refine (leaves_fillOne r rest (q - vS)).map fun res ⟨h1, h2⟩ => ⟨.drop h1, fun hpw => ?_⟩
      have hA' : SlotsPW (rest.map Prod.fst) := by
        simp only [List.map_cons, SlotsPW, List.pairwise_cons] at hpw; exact hpw.2
      simp only [slotListSet_cons, h2 hA', wset, List.map_cons]
      exact drop_diff h1.subset (FillReach.disj_head hpw)

lemma leaves_fillQuotas (r : Fin n) :
    ∀ (qs : List ℝ) (wpool : List (CakeSlot × ℝ)), SlotsPW (wpool.map Prod.fst) →
      Leaves (fun res : List (List CakeSlot) × List (CakeSlot × ℝ) =>
        ∃ R : ℕ → List (CakeSlot × ℝ), R 0 = wpool ∧ R res.1.length = res.2 ∧
          ∀ t (ht : t < res.1.length), FillReach (R t) (R (t + 1)) ∧
            slotListSet (res.1[t]) = wset (R t) \ wset (R (t + 1)))
        (TK.fillSlotQuotas r qs wpool)
  | [], wpool, _ => by
    simp only [TK.fillSlotQuotas]
    exact .pure ⟨fun _ => wpool, rfl, rfl, fun t ht => absurd ht (by simp)⟩
  | q :: qs, wpool, hpw => by
    simp only [TK.fillSlotQuotas]
    refine (leaves_fillOne r wpool q).bind fun ⟨taken, rem⟩ ⟨h1, h2⟩ => ?_
    refine (leaves_fillQuotas r qs rem (h1.pw hpw)).map fun ⟨rg, fr⟩ ⟨R', h0, hlast, hstep⟩ => ?_
    dsimp only at h1 h2 h0 hlast hstep ⊢
    refine ⟨fun t => if t = 0 then wpool else R' (t - 1), by simp, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hlast
    · intro t ht
      cases t with
      | zero =>
          simp only [↓reduceIte, Nat.zero_add, Nat.one_ne_zero, Nat.sub_self, h0,
            List.getElem_cons_zero]
          exact ⟨h1, h2 hpw⟩
      | succ t =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getElem_cons_succ]
          simp only [List.length_cons] at ht
          exact hstep t (by omega)

lemma leaves_evalSlotsWithVals_fst (r : Fin n) :
    ∀ pool : List CakeSlot,
      Leaves (fun w : List (CakeSlot × ℝ) => w.map Prod.fst = pool) (TK.evalSlotsWithVals r pool)
  | [] => .pure rfl
  | S :: rest => by
    simp only [TK.evalSlotsWithVals]
    exact .eval fun vS => (leaves_evalSlotsWithVals_fst r rest).map fun w hw => by simp [hw]

end PoolRecut

section PoolRecutRuns

open OracleDenseNarrowPay

variable {n : ℕ}

/-- **Interval runs.** The titles of every interval `[lo, hi]` of `Fin k` together hold at most
`p` runs. -/
def IntervalRuns {k : ℕ} (g : Fin k → List CakeSlot) (p : ℕ) : Prop :=
  ∀ lo hi : Fin k, runCount (grantUnion g (Finset.univ.filter fun t => lo ≤ t ∧ t ≤ hi)) ≤ p

lemma fillReach_chain {R : ℕ → List (CakeSlot × ℝ)} {len : ℕ}
    (h : ∀ t, t < len → FillReach (R t) (R (t + 1))) :
    ∀ a d, a + d ≤ len → FillReach (R a) (R (a + d))
  | _, 0, _ => .refl _
  | a, d + 1, hd => (fillReach_chain h a d (by omega)).trans (h (a + d) (by omega))

/-- What the titles `a, …, b - 1` take is what was left before `a` minus what is left after
`b - 1`. -/
lemma mem_union_steps {G : ℕ → Set ℝ} {R : ℕ → Set ℝ} {len : ℕ}
    (hstep : ∀ t, t < len → G t = R t \ R (t + 1))
    (hmono : ∀ a d, a + d ≤ len → R (a + d) ⊆ R a) (x : ℝ) (a : ℕ) :
    ∀ d, a + d ≤ len → ((∃ t, a ≤ t ∧ t < a + d ∧ x ∈ G t) ↔ x ∈ R a ∧ x ∉ R (a + d))
  | 0, _ => by
      simp only [Nat.add_zero]
      constructor
      · rintro ⟨t, h1, h2, -⟩; omega
      · rintro ⟨h1, h2⟩; exact absurd h1 h2
  | d + 1, hd => by
      have ih := mem_union_steps hstep hmono x a d (by omega)
      have hs := hstep (a + d) (by omega)
      have hm1 := hmono a d (by omega)
      have hm2 := hmono (a + d) 1 (by omega)
      rw [show a + (d + 1) = a + d + 1 by omega]
      constructor
      · rintro ⟨t, h1, h2, hx⟩
        rcases Nat.lt_or_ge t (a + d) with ht | ht
        · obtain ⟨hxa, hxd⟩ := ih.mp ⟨t, h1, ht, hx⟩
          exact ⟨hxa, fun h => hxd (hm2 h)⟩
        · have : t = a + d := by omega
          subst this
          rw [hs] at hx
          exact ⟨hm1 hx.1, hx.2⟩
      · rintro ⟨hxa, hxd⟩
        by_cases hx : x ∈ R (a + d)
        · exact ⟨a + d, by omega, by omega, by rw [hs]; exact ⟨hx, hxd⟩⟩
        · obtain ⟨t, h1, h2, hxt⟩ := ih.mpr ⟨hxa, hx⟩
          exact ⟨t, h1, by omega, hxt⟩

/-- **The pool recut has at most one run per pool slot on every interval of titles**, whatever
the replies. -/
theorem leaves_recutSlotPool_runs (r : Fin n) (pool : List CakeSlot) (hpw : SlotsPW pool)
    {m : ℕ} (hm : 0 < m) (quota : Fin m → ℝ) :
    Leaves (fun out : Fin m → List CakeSlot => IntervalRuns out pool.length)
      (TK.recutSlotPool r pool hm quota) := by
  unfold TK.recutSlotPool
  refine (leaves_evalSlotsWithVals_fst r pool).bind fun wpool hw => ?_
  have hwpw : SlotsPW (wpool.map Prod.fst) := hw ▸ hpw
  have hwlen : wpool.length = pool.length := by rw [← hw, List.length_map]
  refine (leaves_and (leaves_fillQuotas r (List.ofFn quota) wpool hwpw)
    (leaves_fillSlotQuotas r (List.ofFn quota) wpool)).map
      fun ⟨gs, fr⟩ ⟨⟨R, h0, hlast, hstep⟩, hlen, _⟩ => ?_
  dsimp only at h0 hlast hstep hlen ⊢
  rw [List.length_ofFn] at hlen
  intro lo hi
  -- the chain of remainders
  have hchain := fillReach_chain (R := R) (len := m) (fun t ht => (hstep t (by omega)).1)
  have hmono : ∀ a d, a + d ≤ m → wset (R (a + d)) ⊆ wset (R a) :=
    fun a d h => (hchain a d h).subset
  have hG : ∀ t, t < m → slotListSet ((gs[t]?).getD []) = wset (R t) \ wset (R (t + 1)) := by
    intro t ht
    have hlt : t < gs.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (hstep t hlt).2
  have hR0lo : FillReach wpool (R lo.val) := by
    have := hchain 0 lo.val (by omega); rwa [Nat.zero_add, h0] at this
  have hRlo_pw : SlotsPW ((R lo.val).map Prod.fst) := hR0lo.pw hwpw
  have hRlo_len : (R lo.val).length ≤ pool.length := hwlen ▸ hR0lo.length_le
  -- the interval holds what was left before `lo` minus what is left after `hi`
  obtain ⟨B, hB, hU⟩ : ∃ B, FillReach (R lo.val) B ∧
      grantUnion (fun t : Fin m => if t.val = m - 1 then (gs[t.val]?).getD [] ++ fr.map Prod.fst
        else (gs[t.val]?).getD []) (Finset.univ.filter fun t => lo ≤ t ∧ t ≤ hi) =
        wset (R lo.val) \ wset B := by
    by_cases hlohi : lo ≤ hi
    · have hiff := mem_union_steps (G := fun t => slotListSet ((gs[t]?).getD []))
        (R := fun t => wset (R t)) hG hmono
      have hmem : ∀ x, x ∈ grantUnion (fun t : Fin m => if t.val = m - 1 then
          (gs[t.val]?).getD [] ++ fr.map Prod.fst else (gs[t.val]?).getD [])
          (Finset.univ.filter fun t => lo ≤ t ∧ t ≤ hi) ↔
          (∃ t, lo.val ≤ t ∧ t < hi.val + 1 ∧ x ∈ slotListSet ((gs[t]?).getD [])) ∨
            (hi.val = m - 1 ∧ x ∈ wset fr) := by
        intro x
        rw [mem_grantUnion]
        constructor
        · rintro ⟨t, ht, hx⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          split_ifs at hx with htm
          · rw [slotListSet_append] at hx
            rcases hx with hx | hx
            · exact Or.inl ⟨t.val, ht.1, by have := Fin.le_def.mp ht.2; omega, hx⟩
            · refine Or.inr ⟨?_, hx⟩
              have h1 := Fin.le_def.mp ht.2; have h2 := hi.isLt; omega
          · exact Or.inl ⟨t.val, ht.1, by have := Fin.le_def.mp ht.2; omega, hx⟩
        · rintro (⟨t, h1, h2, hx⟩ | ⟨hhi, hx⟩)
          · have htm : t < m := by have := hi.isLt; omega
            refine ⟨⟨t, htm⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Fin.le_def.mpr h1, Fin.le_def.mpr (by simp only; omega)⟩
            · simp only
              split_ifs
              · rw [slotListSet_append]; exact Or.inl hx
              · exact hx
          · refine ⟨hi, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlohi, le_rfl⟩
            · simp only [hhi, ↓reduceIte, slotListSet_append]; exact Or.inr hx
      by_cases hhi : hi.val = m - 1
      · refine ⟨[], FillReach.to_nil _, ?_⟩
        ext x
        rw [hmem x]
        have h := hiff x lo.val (m - lo.val) (by have := lo.isLt; omega)
        rw [show lo.val + (m - lo.val) = m by have := lo.isLt; omega] at h
        have hRm : wset (R m) ⊆ wset (R lo.val) := by
          have := hmono lo.val (m - lo.val) (by have := lo.isLt; omega)
          rwa [show lo.val + (m - lo.val) = m by have := lo.isLt; omega] at this
        simp only [wset, List.map_nil, slotListSet_nil, Set.mem_sdiff, Set.mem_empty_iff_false,
          not_false_eq_true, and_true]
        rw [show hi.val + 1 = m by omega, ← hlast, hlen]
        constructor
        · rintro (hx | ⟨-, hx⟩)
          · exact (h.mp hx).1
          · exact hRm hx
        · intro hx
          by_cases hxm : x ∈ wset (R m)
          · exact Or.inr ⟨hhi, hxm⟩
          · exact Or.inl (h.mpr ⟨hx, hxm⟩)
      · refine ⟨R (hi.val + 1), ?_, ?_⟩
        · have := hchain lo.val (hi.val + 1 - lo.val) (by have := hi.isLt; omega)
          rwa [show lo.val + (hi.val + 1 - lo.val) = hi.val + 1 by
            have := Fin.le_def.mp hlohi; omega] at this
        · ext x
          rw [hmem x]
          have h := hiff x lo.val (hi.val + 1 - lo.val) (by have := hi.isLt; omega)
          rw [show lo.val + (hi.val + 1 - lo.val) = hi.val + 1 by
            have := Fin.le_def.mp hlohi; omega] at h
          rw [Set.mem_sdiff]
          constructor
          · rintro (hx | ⟨hh, -⟩)
            · exact h.mp hx
            · exact absurd hh hhi
          · intro hx; exact Or.inl (h.mpr hx)
    · refine ⟨R lo.val, .refl _, ?_⟩
      rw [Set.sdiff_self]
      ext x
      simp only [mem_grantUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t h1
      exact absurd (h1.1.trans h1.2) hlohi
  obtain ⟨D, hD, hDlen, hDset⟩ := hB.diff hRlo_pw
  calc runCount _ = runCount (wset (R lo.val) \ wset B) := by rw [hU]
    _ ≤ D.length := runCount_le hD hDset
    _ ≤ pool.length := hDlen.trans hRlo_len

end PoolRecutRuns

section PayLeaves

open OracleDenseNarrowPay

variable {n : ℕ}

lemma allLeaves_of_leaves {α : Type} {P : α → Prop} {t : RWTree n α} (h : Leaves P t) :
    OracleEncBotAuditV2.AllLeaves P t := by
  induction h with
  | pure hp => exact .pure hp
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

lemma leaves_of_allLeaves {α : Type} {P : α → Prop} {t : RWTree n α} (h : OracleEncBotAuditV2.AllLeaves P t) :
    Leaves P t := by
  induction h with
  | pure hp => exact .pure hp
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

variable {k : ℕ}

/-- **Interval runs give block runs.** If the blocks of `blk` are intervals of `Fin k`, grants
with at most `p` runs on every interval of titles have at most `p` runs per block. -/
theorem blockRuns_le_of_intervalRuns {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hc : ContigBlk blk) {g : Fin k → List CakeSlot} {p : ℕ} (hg : IntervalRuns g p) :
    blockRuns blk g ≤ p * (Finset.univ.image blk).card := by
  classical
  unfold blockRuns
  calc ∑ b ∈ Finset.univ.image blk,
        runCount (grantUnion g (Finset.univ.filter fun l => blk l = b))
      ≤ ∑ _b ∈ Finset.univ.image blk, p := by
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨lo, hi, -, hblk⟩ := contig_block_interval hc ⟨t, rfl⟩
        have hS : (Finset.univ.filter fun l => blk l = blk t) =
            Finset.univ.filter fun l => lo ≤ l ∧ l ≤ hi := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk]
        rw [hS]
        exact hg lo hi
    _ = p * (Finset.univ.image blk).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The runs and the extra pieces of a pool recut.** Along every leaf of
`TK.recutSlotPool r pool hk quota`, whatever the replies, the titles hold at most `pool.length`
pieces beyond one each, and if the blocks of `blk` are intervals of `Fin k`, the grants have at
most `pool.length` runs per block. -/
theorem recutSlotPool_runs_and_extra (r : Fin n) (pool : List CakeSlot)
    (hpw : pool.Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) (hk : 0 < k)
    (quota : Fin k → ℝ) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hc : ContigBlk blk) :
    OracleEncBotAuditV2.AllLeaves (fun out : Fin k → List CakeSlot =>
      ∑ t, ((out t).length - 1) ≤ pool.length ∧
        blockRuns blk out ≤ pool.length * (Finset.univ.image blk).card)
      (TK.recutSlotPool r pool hk quota) :=
  allLeaves_of_leaves ((leaves_and (leaves_recutSlotPool r pool hk quota)
    (leaves_recutSlotPool_runs r pool hpw hk quota)).mono fun _ h =>
      ⟨h.1, blockRuns_le_of_intervalRuns hc h.2⟩)

/-- What a verified slot payment grants: at most one run per pool slot on every interval of
titles, and at most `|pool|` pieces beyond one per title. -/
def PayGood (p : ℕ) (grs : Fin k → List CakeSlot) : Prop :=
  IntervalRuns grs p ∧ ∑ t, ((grs t).length - 1) ≤ p

/-- **The grants of every verified payment of Lemma A.3, paid in the order of `Fin k`.** -/
theorem leaves_payClosedSlot (hk : 0 < k) (rd : Fin k → Fin n) (runSlot : CakeSlot)
    (otherSlots : List CakeSlot) (hpw : SlotsPW (runSlot :: otherSlots)) (bankVal : Fin k → ℝ)
    (runRefVal : ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (p : Fin k → ℝ) (i_ref : Fin k)
    (h τ' : ℝ) :
    Leaves (fun out : SlotPaymentOutcome (Fin k) (Fin k) => ∀ grs tail ogv tv,
        out = .verified grs tail ogv tv → PayGood (otherSlots.length + 1) grs)
      (TK.payClosedComparisonsSlot hk rd runSlot otherSlots bankVal runRefVal G p i_ref
        (Equiv.refl _) h τ') := by
  unfold TK.payClosedComparisonsSlot
  dsimp only
  refine (Leaves.triv _).bind fun x _ => ?_
  have hpw' : SlotsPW (runSlot.suffixAt x :: otherSlots) := by
    simp only [SlotsPW, List.pairwise_cons] at hpw ⊢
    exact ⟨fun T hT => (hpw.1 T hT).mono_left (runSlot.suffixAt_subset x), hpw.2⟩
  refine (leaves_and (leaves_recutSlotPool_runs _ _ hpw' hk _)
    (leaves_recutSlotPool _ _ hk _)).bind fun outSlots hout => ?_
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ => ?_
  split_ifs
  · exact .pure fun _ _ _ _ he => by cases he
  · exact (Leaves.triv _).map fun _ _ _ _ _ _ he => by cases he
  · refine .pure fun grs _ _ _ he => ?_
    cases he
    exact ⟨hout.1, hout.2⟩

/-- **Every passed boundary shift of Lemma C.4 is a consecutive partition of the shell.** -/
theorem leaves_withdrawAnchor {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (hk : 1 ≤ k) (B : EntranceBank n Buyer)
    (G : BipOpenGraph Buyer Title) (ord : Fin k ≃ Title) (shell : CakeSlot)
    (sh : Fin k → CakeSlot) (hP : IsConsecutiveShellPartition hk shell sh) (u : Buyer)
    (valR c0 : Buyer → ℝ) (θ : ℝ) :
    Leaves (fun res : ShellShiftOutcome Buyer k => ∀ G', res = .passed G' →
        IsConsecutiveShellPartition hk shell G')
      (TK.withdrawAnchorMemo hk B G ord shell sh hP u valR c0 θ) := by
  unfold TK.withdrawAnchorMemo
  refine leaves_memoizeRW _ _ _ ?_
  unfold withdrawAnchorShiftShellTree
  refine (Leaves.triv _).map fun stepOut _ => ?_
  dsimp only
  split_ifs
  · intro G' he; cases he
  · intro G' he
    cases he
    exact buildShiftedShellGrants_partition hk shell sh hP _

end PayLeaves

/-! ## Part 3: Counting the pieces and runs of a grant

A leaf of the decision table grants, to every title outside a set `Δ` of at most three titles
(the depot and the titles an exchange or a two-crop division touches), exactly what the layout
it ends on gives that title: its static pieces, its shell grant and its payment. We count the
static pieces by consecutive families, the shell grants and the payments by their own run bounds,
and the titles of `Δ` piece by piece. -/

section Restrict

variable {k : ℕ}

/-- The grants of the titles outside `Δ`. -/
def offD (Δ : Finset (Fin k)) (g : Fin k → List CakeSlot) : Fin k → List CakeSlot :=
  fun t => if t ∈ Δ then [] else g t

/-- The grants of the titles in `Δ`. -/
def onD (Δ : Finset (Fin k)) (g : Fin k → List CakeSlot) : Fin k → List CakeSlot :=
  fun t => if t ∈ Δ then g t else []

lemma grantsPW_of_sub {g g' : Fin k → List CakeSlot} (hg : GrantsPW g)
    (h : ∀ t, g' t = g t ∨ g' t = []) : GrantsPW g' := by
  refine ⟨fun t => ?_, fun t₁ t₂ hne => ?_⟩
  · rcases h t with e | e <;> rw [e]
    · exact hg.pw t
    · exact List.Pairwise.nil
  · rcases h t₁ with e₁ | e₁ <;> rcases h t₂ with e₂ | e₂ <;> rw [e₁, e₂]
    · exact hg.disj hne
    all_goals simp [slotListSet_nil]

lemma grantsPW_offD {g : Fin k → List CakeSlot} (hg : GrantsPW g) (Δ : Finset (Fin k)) :
    GrantsPW (offD Δ g) :=
  grantsPW_of_sub hg fun t => by unfold offD; split_ifs <;> simp

lemma grantsPW_onD {g : Fin k → List CakeSlot} (hg : GrantsPW g) (Δ : Finset (Fin k)) :
    GrantsPW (onD Δ g) :=
  grantsPW_of_sub hg fun t => by unfold onD; split_ifs <;> simp

/-- **Runs off a small set.** The runs of `g` are at most the runs of its grants outside `Δ`,
plus the pieces of the titles in `Δ`. -/
theorem blockRuns_le_offD {β : Type*} [DecidableEq β] (blk : Fin k → β) {g : Fin k → List CakeSlot}
    (hg : GrantsPW g) (Δ : Finset (Fin k)) :
    blockRuns blk g ≤ blockRuns blk (offD Δ g) + ∑ t ∈ Δ, (g t).length := by
  classical
  have h1 := blockRuns_le_of_union blk (g := g) (g₁ := offD Δ g) (g₂ := onD Δ g)
    (fun l => by unfold offD onD; split_ifs <;> simp [slotListSet_nil])
    (grantsPW_offD hg Δ) (grantsPW_onD hg Δ) (fun l l' => by
      unfold offD onD
      split_ifs with h h' h'
      · simp [slotListSet_nil]
      · simp [slotListSet_nil]
      · exact hg.disj (fun e => h (e ▸ h'))
      · simp [slotListSet_nil])
  have h2 := blockRuns_le_length blk (grantsPW_onD hg Δ)
  have h3 : ∑ t, (onD Δ g t).length = ∑ t ∈ Δ, (g t).length := by
    unfold onD
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => t ∈ Δ)]
    have e1 : (Finset.univ.filter fun t => t ∈ Δ) = Δ := by ext; simp
    rw [e1]
    have e2 : ∑ x ∈ Finset.univ.filter (fun t => t ∉ Δ),
        (if x ∈ Δ then g x else []).length = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.mem_filter] at hx; simp [hx.2]
    rw [e2, Nat.add_zero]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  omega

lemma flatMap_nil_fun {α β : Type*} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

end Restrict

section Families

variable {k : ℕ}

/-- A family of pieces cut consecutively, one per position, with exceptions. -/
structure Fam (k : ℕ) where
  F : Fin k → CakeSlot
  E : Finset (Fin k)

/-- What a title holds from a list of families handed out in the position order `pos`. -/
noncomputable def famPieces (pos : Fin k ≃ Fin k) (fams : List (Fam k)) (t : Fin k) :
    List CakeSlot :=
  fams.flatMap fun f => famGrants f.F pos f.E t

/-- **A decomposition of grants into consecutive families.** Every title holds, as a set, its
pieces of the families `fams` (cut consecutively and handed out in the order `pos`) together with
further pieces `X t`, and these pieces are pairwise disjoint. -/
structure FamDecomp (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (g : Fin k → List CakeSlot) where
  fams : List (Fam k)
  X : Fin k → List CakeSlot
  consec : ∀ f ∈ fams, ∃ slab, IsConsecutiveShellPartition hk slab f.F
  pw : GrantsPW fun t => famPieces pos fams t ++ X t
  set_eq : ∀ t, slotListSet (g t) = slotListSet (famPieces pos fams t ++ X t)

lemma blockRuns_famPieces_le {hk : 1 ≤ k} {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (pos : Fin k ≃ Fin k) (hc : ContigBlk (blk ∘ pos.symm)) :
    ∀ (fams : List (Fam k)), (∀ f ∈ fams, ∃ slab, IsConsecutiveShellPartition hk slab f.F) →
      GrantsPW (famPieces pos fams) →
      blockRuns blk (famPieces pos fams) ≤
        fams.length * (Finset.univ.image blk).card + (fams.map fun f => f.E.card).sum
  | [], _, _ => by
      have : famPieces pos ([] : List (Fam k)) = fun _ => [] := rfl
      rw [this]
      have := blockRuns_le_length blk (g := fun _ : Fin k => ([] : List CakeSlot))
        ⟨fun _ => List.Pairwise.nil, fun _ _ _ => by simp [slotListSet_nil]⟩
      simpa using this
  | f :: fs, hcons, hpw => by
      have hsplit : famPieces pos (f :: fs) =
          fun t => famGrants f.F pos f.E t ++ famPieces pos fs t := by
        funext t; simp [famPieces, List.flatMap_cons]
      rw [hsplit] at hpw ⊢
      have h1 := blockRuns_append_le blk hpw
      obtain ⟨-, hpw2, -⟩ := hpw.split
      obtain ⟨slab, hslab⟩ := hcons f List.mem_cons_self
      have h2 := blockRuns_famGrants_le hslab blk pos hc f.E
      have h3 := blockRuns_famPieces_le blk pos hc fs
        (fun f' hf' => hcons f' (List.mem_cons_of_mem _ hf')) hpw2
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith

/-- **Runs of a decomposition into consecutive families.** -/
theorem FamDecomp.blockRuns_le {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {g : Fin k → List CakeSlot}
    (D : FamDecomp hk pos g) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hc : ContigBlk (blk ∘ pos.symm)) :
    blockRuns blk g ≤ D.fams.length * (Finset.univ.image blk).card +
      (D.fams.map fun f => f.E.card).sum + ∑ t, (D.X t).length := by
  have hcongr : blockRuns blk g = blockRuns blk (fun t => famPieces pos D.fams t ++ D.X t) :=
    blockRuns_congr blk fun b => by
      ext x; simp only [mem_grantUnion, D.set_eq]
  rw [hcongr]
  have h1 := blockRuns_append_le blk D.pw
  obtain ⟨hpw1, hpw2, -⟩ := D.pw.split
  have h2 := blockRuns_famPieces_le blk pos hc D.fams D.consec hpw1
  have h3 := blockRuns_le_length blk hpw2
  omega

lemma famGrants_union_image (F : Fin k → CakeSlot) (pos : Fin k ≃ Fin k) (E Δ : Finset (Fin k))
    (t : Fin k) :
    famGrants F pos (E ∪ Δ.image pos) t = if t ∈ Δ then [] else famGrants F pos E t := by
  unfold famGrants
  have hmem : pos t ∈ Δ.image pos ↔ t ∈ Δ := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, he⟩ => pos.injective he ▸ ha, fun h => ⟨t, h, rfl⟩⟩
  by_cases ht : t ∈ Δ
  · have : pos t ∈ E ∪ Δ.image pos := Finset.mem_union_right _ (hmem.mpr ht)
    simp [this, ht]
  · simp only [Finset.mem_union, hmem, ht, or_false, ↓reduceIte]

/-- **Restricting a decomposition off `Δ`.** The positions of `Δ` become exceptions of every
family. -/
noncomputable def FamDecomp.restrict {hk : 1 ≤ k} {pos : Fin k ≃ Fin k}
    {g : Fin k → List CakeSlot} (D : FamDecomp hk pos g) (Δ : Finset (Fin k)) :
    FamDecomp hk pos (offD Δ g) where
  fams := D.fams.map fun f => ⟨f.F, f.E ∪ Δ.image pos⟩
  X := offD Δ D.X
  consec := by
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    exact D.consec f₀ hf₀
  pw := by
    refine grantsPW_of_sub D.pw fun t => ?_
    unfold offD famPieces
    by_cases ht : t ∈ Δ
    · right
      simp only [ht, ↓reduceIte, List.append_nil, List.flatMap_map, famGrants_union_image,
        flatMap_nil_fun]
    · left
      simp only [ht, ↓reduceIte, List.flatMap_map, famGrants_union_image]
  set_eq := by
    intro t
    unfold offD famPieces
    by_cases ht : t ∈ Δ
    · simp only [ht, ↓reduceIte, List.flatMap_map, famGrants_union_image, flatMap_nil_fun,
        List.append_nil, slotListSet_nil]
    · simp only [ht, ↓reduceIte, List.flatMap_map, famGrants_union_image]
      exact D.set_eq t

lemma FamDecomp.restrict_fams_length {hk : 1 ≤ k} {pos : Fin k ≃ Fin k}
    {g : Fin k → List CakeSlot} (D : FamDecomp hk pos g) (Δ : Finset (Fin k)) :
    (D.restrict Δ).fams.length = D.fams.length := List.length_map _

lemma sum_card_union_le (Δ : Finset (Fin k)) (pos : Fin k ≃ Fin k) :
    ∀ fams : List (Fam k),
      ((fams.map fun f => (⟨f.F, f.E ∪ Δ.image pos⟩ : Fam k)).map fun f => f.E.card).sum ≤
        (fams.map fun f => f.E.card).sum + fams.length * Δ.card
  | [] => by simp
  | f :: fs => by
      have ih := sum_card_union_le Δ pos fs
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have h1 := Finset.card_union_le f.E (Δ.image pos)
      have h2 : (Δ.image pos).card ≤ Δ.card := Finset.card_image_le
      nlinarith

lemma sum_offD_le (Δ : Finset (Fin k)) (X : Fin k → List CakeSlot) :
    ∑ t, (offD Δ X t).length ≤ ∑ t, (X t).length :=
  Finset.sum_le_sum fun t _ => by unfold offD; split_ifs <;> simp

end Families

section Assemble

variable {n k : ℕ}

/-- The stock size `m_H` at the last scale. -/
noncomputable abbrev mH (K : ℕ) : ℕ := GlobalComplexity.stockM K (GlobalComplexity.levelsH K)

/-- **The shape of the static part of a view**, cut in the order `pos`: at most three consecutive
families (in the paper, the bases, the working-slot grants and the home pairs), at most
`300 m + 30` exceptions, at most `700 m + 60` further pieces, and at most six pieces per title
beyond its further pieces. -/
structure ViewShape (K : ℕ) (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (g : Fin k → List CakeSlot) :
    Prop where
  ex : ∃ D : FamDecomp hk pos g, D.fams.length ≤ 3 ∧
    (D.fams.map fun f => f.E.card).sum ≤ 300 * mH K + 30 ∧
    ∑ t, (D.X t).length ≤ 700 * mH K + 60 ∧
    ∀ t, (g t).length ≤ 6 + (D.X t).length

lemma sum_mem_le_univ (Δ : Finset (Fin k)) (f : Fin k → ℕ) : ∑ t ∈ Δ, f t ≤ ∑ t, f t :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- **The extended invariant at the last scale from a split of the grants.** Suppose every title
outside `Δ` (at most three titles) holds its static pieces, of shape `ViewShape`, its shell piece
and its payment, the titles of `Δ` hold at most `100` pieces beyond their static ones and their
payment, and the payment has at most `p ≤ 2` runs on every interval of titles. Then the grants
satisfy `DenseGrantsFrag2` at level `H + 1` for any block map whose blocks are intervals. -/
theorem frag_assemble {K : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n}
    {β : Type*} [DecidableEq β] {blk : Fin k → β} (hc : ContigBlk blk)
    (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {hk : 1 ≤ k} {static : Fin k → List CakeSlot} (hS : ViewShape K hk (Equiv.refl _) static)
    (Δ : Finset (Fin k)) (hΔ : Δ.card ≤ 3)
    (sh : Fin k → List CakeSlot) (hsh_len : ∀ t, (sh t).length ≤ 1)
    (hsh_runs : GrantsPW (offD Δ sh) →
      blockRuns blk (offD Δ sh) ≤ (Finset.univ.image blk).card + 3)
    (pay : Fin k → List CakeSlot) {p : ℕ} (hp : p ≤ 2) (hpay : PayGood p pay)
    (nonpay : Fin k → List CakeSlot)
    (hoff : ∀ t, t ∉ Δ → nonpay t = static t ++ sh t)
    (hon : ∀ t, t ∈ Δ → (nonpay t).length ≤ (static t).length + 100)
    (g : Fin k → List CakeSlot) (hg : ∀ t, g t = nonpay t ++ pay t) (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) G rd blk g := by
  classical
  obtain ⟨D, hfl, hE, hX, hlen⟩ := hS.ex
  have hg' : g = fun t => nonpay t ++ pay t := funext hg
  rw [hg'] at hpw
  obtain ⟨hpwN, -, -⟩ := hpw.split
  -- runs
  have r1 : blockRuns blk g ≤ blockRuns blk nonpay + blockRuns blk pay := by
    rw [hg']; exact blockRuns_append_le blk hpw
  have r2 : blockRuns blk pay ≤ p * (Finset.univ.image blk).card := blockRuns_le_of_intervalRuns hc hpay.1
  have r3 := blockRuns_le_offD blk hpwN Δ
  have hoffeq : offD Δ nonpay = fun t => offD Δ static t ++ offD Δ sh t := by
    funext t; unfold offD
    split_ifs with ht
    · rfl
    · exact hoff t ht
  have hpwO : GrantsPW (fun t => offD Δ static t ++ offD Δ sh t) :=
    hoffeq ▸ grantsPW_offD hpwN Δ
  have r4 : blockRuns blk (offD Δ nonpay) ≤
      blockRuns blk (offD Δ static) + blockRuns blk (offD Δ sh) := by
    rw [hoffeq]; exact blockRuns_append_le blk hpwO
  obtain ⟨-, hpwSh, -⟩ := hpwO.split
  have hcr : ContigBlk (blk ∘ (Equiv.refl (Fin k)).symm) := hc
  have r5 := (D.restrict Δ).blockRuns_le blk hcr
  rw [FamDecomp.restrict_fams_length] at r5
  have r5a := sum_card_union_le Δ (Equiv.refl _) D.fams
  have r5b := sum_offD_le Δ D.X
  have r5c : (D.restrict Δ).X = offD Δ D.X := rfl
  have r5d : ((D.restrict Δ).fams.map fun f => f.E.card) =
      ((D.fams.map fun f => (⟨f.F, f.E ∪ Δ.image (Equiv.refl _)⟩ : Fam k)).map
        fun f => f.E.card) := rfl
  rw [r5c, r5d] at r5
  have r6 := hsh_runs hpwSh
  -- the titles of `Δ`
  have hΔn : ∑ t ∈ Δ, (nonpay t).length ≤ 318 + ∑ t, (D.X t).length := by
    calc ∑ t ∈ Δ, (nonpay t).length ≤ ∑ t ∈ Δ, (106 + (D.X t).length) :=
          Finset.sum_le_sum fun t ht => by have := hon t ht; have := hlen t; omega
      _ = 106 * Δ.card + ∑ t ∈ Δ, (D.X t).length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 318 + ∑ t, (D.X t).length := by
          have := sum_mem_le_univ Δ fun t => (D.X t).length
          nlinarith
  have hΔp : ∑ t ∈ Δ, (pay t).length ≤ 3 + p := by
    calc ∑ t ∈ Δ, (pay t).length ≤ ∑ t ∈ Δ, (1 + ((pay t).length - 1)) :=
          Finset.sum_le_sum fun t _ => by omega
      _ = Δ.card + ∑ t ∈ Δ, ((pay t).length - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 + p := by
          have := sum_mem_le_univ Δ fun t => (pay t).length - 1
          have := hpay.2
          omega
  -- the further pieces of each title
  let eo : Fin k → ℕ := fun t =>
    if t ∈ Δ then (g t).length else (D.X t).length + ((pay t).length - 1)
  have hP : ∀ t, (g t).length ≤ 16 + eo t := by
    intro t
    simp only [eo]
    split_ifs with ht
    · omega
    · rw [hg t, hoff t ht]
      simp only [List.length_append]
      have := hlen t; have := hsh_len t
      omega
  have heo : ∑ t, eo t ≤ 2000 * mH K + 500 := by
    have hpt : ∀ t, eo t ≤ (if t ∈ Δ then (g t).length else 0) +
        ((D.X t).length + ((pay t).length - 1)) := by
      intro t; simp only [eo]; split_ifs <;> omega
    have h1 : ∑ t, eo t ≤ ∑ t, ((if t ∈ Δ then (g t).length else 0) +
        ((D.X t).length + ((pay t).length - 1))) := Finset.sum_le_sum fun t _ => hpt t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      at h1
    have h2 : ∑ t ∈ Δ, (g t).length = ∑ t ∈ Δ, (nonpay t).length + ∑ t ∈ Δ, (pay t).length := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [hg t, List.length_append]
    have := hpay.2
    omega
  have hruns : blockRuns blk g ≤
      16 * (Bmax K + 1) + 2000 * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + 500 := by
    have hpB : p * (Finset.univ.image blk).card ≤ 2 * (Finset.univ.image blk).card :=
      Nat.mul_le_mul_right _ hp
    have hfB : D.fams.length * (Finset.univ.image blk).card ≤ 3 * (Finset.univ.image blk).card :=
      Nat.mul_le_mul_right _ hfl
    have hfΔ : D.fams.length * Δ.card ≤ 9 := by nlinarith
    have hmH : mH K = GlobalComplexity.stockM K (GlobalComplexity.levelsH K) := rfl
    omega
  exact denseGrantsFrag2_last eo hP heo hwt hruns

end Assemble

/-! ## Part 4: What the leaves of the decision table grant -/

section LayGrants

variable {n K k : ℕ}

lemma grantsOf_append' (X Y : Lay k) (t : Fin k) :
    (X ++ Y).grantsOf t = X.grantsOf t ++ Y.grantsOf t := by
  simp [Lay.grantsOf, List.filter_append]

lemma grantsOf_map_inl {α : Type*} (l : List α) (f : α → CakeSlot) (o : α → Fin k) (t : Fin k) :
    Lay.grantsOf (l.map fun x => (f x, (Sum.inl (o x) : Fin k ⊕ ℝ))) t =
      (l.filter fun x => decide (o x = t)).map f := by
  unfold Lay.grantsOf
  rw [List.filter_map, List.map_map]
  rfl

lemma grantsOf_held {X : Lay k} (h : ∀ p ∈ X, Lay.isHeld p = true) (t : Fin k) :
    X.grantsOf t = [] := by
  unfold Lay.grantsOf
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro p hp hown
    exact Lay.owns_isHeld t p hown (h p hp)

lemma shLay_grantsOf (S : Fin k → CakeSlot) (o : Fin k → Fin k) (t : Fin k) :
    (shLay S o).grantsOf t = ((List.finRange k).filter fun s => decide (o s = t)).map S :=
  grantsOf_map_inl _ _ _ t

lemma filter_finRange_singleton (p : Fin k → Bool) (t : Fin k) (h : ∀ s, p s = true ↔ s = t) :
    (List.finRange k).filter p = [t] := by
  have hnd : ((List.finRange k).filter p).Nodup := (List.nodup_finRange k).filter p
  have hperm : ((List.finRange k).filter p).Perm [t] := by
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton t)).mpr fun s => ?_
    simp [List.mem_filter, h]
  exact List.perm_singleton.mp hperm

lemma filter_finRange_length_le (p : Fin k → Bool) (S : List (Fin k))
    (h : ∀ s, p s = true → s ∈ S) : ((List.finRange k).filter p).length ≤ S.length := by
  have hnd : ((List.finRange k).filter p).Nodup := (List.nodup_finRange k).filter p
  refine (List.subperm_of_subset hnd fun s hs => ?_).length_le
  exact h s (List.mem_filter.mp hs).2

lemma shLay_grantsOf_single (S : Fin k → CakeSlot) (o : Fin k → Fin k) (t : Fin k)
    (h : ∀ s, o s = t ↔ s = t) : (shLay S o).grantsOf t = [S t] := by
  rw [shLay_grantsOf, filter_finRange_singleton _ t (fun s => by simp [h])]
  rfl

lemma shLay_grantsOf_equiv (S : Fin k → CakeSlot) (o : Fin k ≃ Fin k) (t : Fin k) :
    (shLay S o).grantsOf t = [S (o.symm t)] := by
  rw [shLay_grantsOf, filter_finRange_singleton _ (o.symm t) (fun s => by
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩)]
  rfl

lemma grantsOf_map_const_inl (l : List CakeSlot) (o t : Fin k) :
    Lay.grantsOf (l.map fun S => (S, (Sum.inl o : Fin k ⊕ ℝ))) t = if o = t then l else [] := by
  have h := grantsOf_map_inl l id (fun _ => o) t
  rw [List.map_id] at h
  rw [show (l.map fun S => (S, (Sum.inl o : Fin k ⊕ ℝ))) =
    l.map fun x => (id x, (Sum.inl ((fun _ => o) x) : Fin k ⊕ ℝ)) from rfl, h]
  by_cases ho : o = t
  · simp [ho]
  · simp [ho]

lemma length_grantsOf_map_const_inl (l : List CakeSlot) (o t : Fin k) :
    (Lay.grantsOf (l.map fun S => (S, (Sum.inl o : Fin k ⊕ ℝ))) t).length ≤ l.length := by
  rw [grantsOf_map_const_inl]; split_ifs <;> simp

lemma payLay_grantsOf (grs : Fin k → List CakeSlot) (tail : CakeSlot) (t : Fin k) :
    (payLay grs tail).grantsOf t = grs t := by
  unfold payLay
  rw [grantsOf_append', grantsOf_held (X := [(tail, (Sum.inr 0 : Fin k ⊕ ℝ))])
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl) t, List.append_nil]
  unfold Lay.grantsOf
  rw [List.filter_flatMap, List.map_flatMap]
  have h : ∀ t', ((List.filter (Lay.owns t) ((grs t').map fun S => (S, (Sum.inl t' : Fin k ⊕ ℝ)))).map
      Prod.fst) = if t' = t then grs t' else [] := by
    intro t'
    exact grantsOf_map_const_inl (grs t') t' t
  simp only [h]
  have h2 : ∀ l : List (Fin k), l.flatMap (fun t' => if t' = t then grs t' else []) =
      (l.filter fun t' => decide (t' = t)).flatMap grs := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        by_cases ha : a = t
        · simp [List.flatMap_cons, ha, ih]
        · simp [List.flatMap_cons, ha, ih]
  rw [h2, filter_finRange_singleton _ t (fun s => by simp)]
  simp

lemma length_minus (T P : CakeSlot) : (SlotCut.minus T P).length = 2 := by
  simp [SlotCut.minus]

end LayGrants

/-! ### The non-pool part of a layout after a withdrawal -/

section NpGrants

variable {n K k : ℕ}

/-- The static pieces of a destination view: the core and the home backups `homeBk t 0`. -/
def npStatic (I : EncFineDecisionInput n K k) : Fin k → List CakeSlot :=
  (EncTwoLayouts.ownedLay I.core ++ shLay I.bk id).grantsOf

lemma hostLay_grantsOf (I : EncFineDecisionInput n K k) (own : Fin k ⊕ Fin 4 → Fin k)
    (t : Fin k) :
    (I.hostLay own).grantsOf t =
      (shLay I.bk fun s => own (.inl s)).grantsOf t ++
        Lay.grantsOf (I.rest₁.map fun S => (S, (Sum.inl (own (.inr 0)) : Fin k ⊕ ℝ))) t ++
        Lay.grantsOf [(I.X, (Sum.inl (own (.inr 1)) : Fin k ⊕ ℝ))] t ++
        Lay.grantsOf (I.rest₂.map fun S => (S, (Sum.inl (own (.inr 2)) : Fin k ⊕ ℝ))) t ++
        Lay.grantsOf [(I.Y, (Sum.inl (own (.inr 3)) : Fin k ⊕ ℝ))] t := by
  unfold EncFineDecisionInput.hostLay
  simp only [grantsOf_append']
  rfl

lemma grantsOf_single_inl (S : CakeSlot) (o t : Fin k) :
    Lay.grantsOf [(S, (Sum.inl o : Fin k ⊕ ℝ))] t = if o = t then [S] else [] :=
  grantsOf_map_const_inl [S] o t

/-- **Outside the depot and the titles that an exchange touches, a title holds its static
pieces and its shell grant.** -/
lemma npLay_grantsOf_off (I : EncFineDecisionInput n K k) (own : Fin k ⊕ Fin 4 → Fin k)
    (G' : Fin k → CakeSlot) (t : Fin k) (hbk : ∀ s, own (.inl s) = t ↔ s = t)
    (hh : ∀ i, own (.inr i) ≠ t) (hd : I.d ≠ t) :
    (I.npLay own G').grantsOf t = npStatic I t ++ [G' (I.ord.symm t)] := by
  unfold EncFineDecisionInput.npLay npStatic
  simp only [grantsOf_append', hostLay_grantsOf, grantsOf_map_const_inl, grantsOf_single_inl,
    hh, ↓reduceIte, shLay_grantsOf_single I.bk _ t hbk, shLay_grantsOf_single I.bk id t
      (fun s => Iff.rfl), shLay_grantsOf_equiv, EncFineDecisionInput.ancRest, hd,
    List.append_nil]
  rfl

/-- **At any title, the non-pool part holds at most `20` pieces beyond the static ones**, if at
most three backups go to that title and the host remainders have two slots each. -/
lemma npLay_grantsOf_len (I : EncFineDecisionInput n K k) (own : Fin k ⊕ Fin 4 → Fin k)
    (G' : Fin k → CakeSlot) (t : Fin k)
    (hfib : ((List.finRange k).filter fun s => decide (own (.inl s) = t)).length ≤ 3)
    (hr₁ : I.rest₁.length ≤ 2) (hr₂ : I.rest₂.length ≤ 2) :
    ((I.npLay own G').grantsOf t).length ≤ (npStatic I t).length + 20 := by
  have e0 : I.coreLay = EncTwoLayouts.ownedLay I.core := rfl
  unfold EncFineDecisionInput.npLay npStatic
  rw [e0]
  simp only [grantsOf_append', hostLay_grantsOf, List.length_append, shLay_grantsOf_equiv,
    List.length_singleton, shLay_grantsOf_single I.bk id t (fun s => Iff.rfl)]
  rw [shLay_grantsOf, List.length_map]
  have h1 := length_grantsOf_map_const_inl I.rest₁ (own (.inr 0)) t
  have h2 := length_grantsOf_map_const_inl [I.X] (own (.inr 1)) t
  have h3 := length_grantsOf_map_const_inl I.rest₂ (own (.inr 2)) t
  have h4 := length_grantsOf_map_const_inl [I.Y] (own (.inr 3)) t
  have h5 : (Lay.grantsOf (I.ancRest I.d) t).length ≤ 2 := by
    unfold EncFineDecisionInput.ancRest
    have := length_grantsOf_map_const_inl (SlotCut.minus I.anchorHost I.R) I.d t
    rw [length_minus] at this
    exact this
  simp only [List.length_singleton] at h2 h4
  have e2 : Lay.grantsOf [(I.X, (Sum.inl (own (.inr 1)) : Fin k ⊕ ℝ))] t =
      Lay.grantsOf ([I.X].map fun S => (S, (Sum.inl (own (.inr 1)) : Fin k ⊕ ℝ))) t := rfl
  have e4 : Lay.grantsOf [(I.Y, (Sum.inl (own (.inr 3)) : Fin k ⊕ ℝ))] t =
      Lay.grantsOf ([I.Y].map fun S => (S, (Sum.inl (own (.inr 3)) : Fin k ⊕ ℝ))) t := rfl
  rw [e2, e4]
  omega

end NpGrants

/-! ### The static views and the shape in the order of `Fin k` -/

section ShapeDefs

variable {n K k : ℕ}

/-- The static pieces of the source view `a`: the source core and both home backups of every
title. -/
def srcStatic (L : EncTwoLayouts n K k) (a : Fin 2) : Fin k → List CakeSlot :=
  (EncTwoLayouts.ownedLay (L.srcCore a) ++ L.bk2Lay id id).grantsOf

/-- The static pieces of the destination view of a witness: its core and the home backups
`homeBk t 0`. -/
def witStatic (L : EncTwoLayouts n K k) (w : EncWitness k) : Fin k → List CakeSlot :=
  (EncTwoLayouts.ownedLay w.core ++ shLay (fun t => L.homeBk t 0) id).grantsOf

/-- **The shape of the two layouts when the titles are numbered in the stock's order.** The
shell order is depot-first and otherwise the order of `Fin k`, the static pieces of every view are
consecutive families in the order of `Fin k` with few exceptions and further pieces
(`ViewShape`), and the reserve is disjoint from the anchor host. -/
structure AuditShape (K : ℕ) (L : EncTwoLayoutsV2 n K k) (d : Fin k) : Prop where
  hk : 1 ≤ k
  ord_eq : ∀ a, L.ord a = (Fin.cycleRange d).symm
  src : ∀ a, ViewShape K hk (Equiv.refl _) (srcStatic L.toEncTwoLayouts a)
  wit : ∀ w, L.IsWit w → ViewShape K hk (Equiv.refl _) (witStatic L.toEncTwoLayouts w)
  C_disj : ∀ C, L.C_opt = some C → Disjoint C.toSet L.anchorHost.toSet

/-- The extended invariant of a returned outcome whose grants are pairwise disjoint. -/
def FragOut (K : ℕ) (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (out : EnclosedLevelOutcome k) : Prop :=
  GrantsPW (OracleDenseAuditG3.outGrants out) →
    DenseOutFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk out

/-- The data the leaves need: contiguous blocks, at most `B_*` of them, the weight bound of the
entrance, and the shape of the layouts. -/
structure FragCtx (K : ℕ) (L : EncTwoLayoutsV2 n K k) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) : Prop where
  hc : ContigBlk blk
  hB : (Finset.univ.image blk).card ≤ Bmax K
  hwt : ((∑ l, wt inp.G inp.reader l : ℕ) : ℝ) ≤
    603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
  hS : AuditShape K L inp.depot

lemma fragOut_disc (K : ℕ) (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (D : CakeSlot) (i₁ i₂ : Fin k) : FragOut K inp blk (.discrepancy D i₁ i₂) :=
  fun _ => denseOutFrag2_discrepancy _ _ _ _ _ D i₁ i₂

lemma fragOut_dummy (K : ℕ) (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) : FragOut K inp blk (dummyOut : EnclosedLevelOutcome k) :=
  fun _ => denseGrantsFrag2_of_frag (denseGrantsFrag_nil _ _ _ _ _)

lemma payGood_nil : PayGood (k := k) 0 fun _ => [] := by
  refine ⟨fun lo hi => ?_, by simp⟩
  have : grantUnion (fun _ : Fin k => ([] : List CakeSlot))
      (Finset.univ.filter fun t => lo ≤ t ∧ t ≤ hi) = ∅ := by
    ext x; simp [mem_grantUnion, slotListSet_nil]
  rw [this]
  exact runCount_le (L := []) List.Pairwise.nil (by simp [slotListSet_nil])

/-- **The shell grants outside `Δ` are one consecutive family in the order of `Fin k`**, once the
depot is in `Δ`. -/
lemma shell_offD_runs {β : Type*} [DecidableEq β] {blk : Fin k → β} (hc : ContigBlk blk)
    {hk : 1 ≤ k} {X : CakeSlot} {G' : Fin k → CakeSlot} (hP : IsConsecutiveShellPartition hk X G')
    (d : Fin k) (Δ : Finset (Fin k)) (hd : d ∈ Δ) :
    blockRuns blk (offD Δ fun t => [G' (Fin.cycleRange d t)]) ≤
      (Finset.univ.image blk).card + Δ.card := by
  have : NeZero k := ⟨by omega⟩
  have heq : (offD Δ fun t => [G' (Fin.cycleRange d t)]) =
      famGrants (OracleDensePrelimV2.skipFam G' d) (Equiv.refl _) Δ := by
    funext t
    unfold offD famGrants
    simp only [Equiv.refl_apply]
    by_cases ht : t ∈ Δ
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte]
      have htd : t ≠ d := fun h => ht (h ▸ hd)
      rcases lt_or_gt_of_ne htd with hlt | hgt
      · rw [Fin.cycleRange_of_lt hlt, OracleDensePrelimV2.skipFam_lt G' (show t.val < d.val from hlt)]
        congr 2
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt]
        have := d.isLt; have : t.val < d.val := hlt; omega
      · rw [Fin.cycleRange_of_gt hgt, OracleDensePrelimV2.skipFam_gt G' (show d.val < t.val from hgt)]
  rw [heq]
  exact blockRuns_famGrants_le (OracleDensePrelimV2.skipFam_consec hP d) blk (Equiv.refl _) hc Δ

end ShapeDefs

/-! ### The extended invariant at the two kinds of leaves -/

section LeafKinds

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **A leaf on the non-pool part of a destination view.** The leaf grants, outside the depot and
the titles of an exchange, what `I.npLay own G'` grants, plus a payment of at most two runs per
interval. -/
lemma np_frag (hX : FragCtx K L inp blk) {w : EncWitness k} (hw : L.IsWit w)
    (I : EncFineDecisionInput n K k) (hcore : I.core = w.core)
    (hbk : I.bk = fun t => L.homeBk t 0) (hord : I.ord = L.ord w.dst) (hd : I.d = inp.depot)
    (hr₁ : I.rest₁.length ≤ 2) (hr₂ : I.rest₂.length ≤ 2)
    (own : Fin k ⊕ Fin 4 → Fin k) (Δ : Finset (Fin k)) (hΔ : Δ.card ≤ 3) (hdΔ : inp.depot ∈ Δ)
    (hown_inl : ∀ t, t ∉ Δ → ∀ s, own (.inl s) = t ↔ s = t) (hown_inr : ∀ i, own (.inr i) ∈ Δ)
    (hfib : ∀ t, ((List.finRange k).filter fun s => decide (own (.inl s) = t)).length ≤ 3)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (nonpay pay g : Fin k → List CakeSlot)
    (hoff : ∀ t, t ∉ Δ → nonpay t = (I.npLay own G').grantsOf t)
    (hon : ∀ t, t ∈ Δ → (nonpay t).length ≤ ((I.npLay own G').grantsOf t).length)
    {p : ℕ} (hp : p ≤ 2) (hpay : PayGood p pay) (hg : ∀ t, g t = nonpay t ++ pay t)
    (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk g := by
  have hstat : npStatic I = witStatic L.toEncTwoLayouts w := by
    unfold npStatic witStatic; rw [hcore, hbk]
  have hordI : ∀ t, I.ord.symm t = Fin.cycleRange inp.depot t := by
    intro t; rw [hord, hX.hS.ord_eq]; simp
  refine frag_assemble hX.hc hX.hB hX.hwt (hX.hS.wit w hw) Δ hΔ
    (fun t => [G' (Fin.cycleRange inp.depot t)]) (fun t => by simp) (fun _ => ?_) pay hp hpay
    nonpay (fun t ht => ?_) (fun t ht => ?_) g hg hpw
  · exact (shell_offD_runs hX.hc hG' inp.depot Δ hdΔ).trans (by omega)
  · rw [hoff t ht, npLay_grantsOf_off I own G' t (hown_inl t ht)
      (fun i h => ht (h ▸ hown_inr i)) (fun h => ht (by rw [← h, hd]; exact hdΔ)), hstat, hordI]
  · have h1 := hon t ht
    have h2 := npLay_grantsOf_len I own G' t (hfib t) hr₁ hr₂
    rw [hstat] at h2
    omega

/-- **A leaf on a source view.** Outside `Δ`, the leaf grants the static pieces of the view. -/
lemma src_frag (hX : FragCtx K L inp blk) (a : Fin 2) (Δ : Finset (Fin k)) (hΔ : Δ.card ≤ 3)
    (g : Fin k → List CakeSlot) (hoff : ∀ t, t ∉ Δ → g t = srcStatic L.toEncTwoLayouts a t)
    (hon : ∀ t, t ∈ Δ → (g t).length ≤ (srcStatic L.toEncTwoLayouts a t).length + 100)
    (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk g := by
  refine frag_assemble hX.hc hX.hB hX.hwt (hX.hS.src a) Δ hΔ (fun _ => []) (fun _ => by simp)
    (fun hpw' => ?_) (fun _ => []) (Nat.zero_le 2) payGood_nil g (fun t ht => ?_) hon g
    (fun t => by simp) hpw
  · have h := blockRuns_le_length blk hpw'
    have : ∑ t, (offD Δ (fun _ : Fin k => ([] : List CakeSlot)) t).length = 0 :=
      Finset.sum_eq_zero fun t _ => by unfold offD; split_ifs <;> rfl
    omega
  · rw [hoff t ht, List.append_nil]

end LeafKinds

/-! ### The grants of the source views -/

section SrcGrants

variable {n K k : ℕ}

lemma cHeld_held (L : EncTwoLayouts n K k) (s : ℝ) : ∀ p ∈ L.cHeld s, Lay.isHeld p = true := by
  intro p hp
  unfold EncTwoLayouts.cHeld at hp
  cases h : L.C_opt with
  | none => rw [h] at hp; simp at hp
  | some C => rw [h] at hp; simp only [List.mem_singleton] at hp; subst hp; rfl

lemma srcLay_grantsOf_eq (L : EncTwoLayouts n K k) (d : Fin k) (a : Fin 2) (t : Fin k) :
    (L.srcLay d a).grantsOf t =
      srcStatic L a t ++ (if d = t then [L.T (oth a), L.anchorHost] else []) := by
  unfold EncTwoLayouts.srcLay srcStatic
  rw [grantsOf_append', grantsOf_append', grantsOf_held (cHeld_held L 0) t, List.append_nil,
    show [(L.T (oth a), (Sum.inl d : Fin k ⊕ ℝ)), (L.anchorHost, (Sum.inl d : Fin k ⊕ ℝ))] =
      [L.T (oth a), L.anchorHost].map fun S => (S, (Sum.inl d : Fin k ⊕ ℝ)) from rfl,
    grantsOf_map_const_inl]

lemma swapTo_iff {d tR t : Fin k} (h1 : d ≠ t) (h2 : tR ≠ t) (s : Fin k) :
    swapTo d tR s = t ↔ s = t := by
  unfold swapTo
  split_ifs with hs
  · exact ⟨fun h => absurd h h1, fun h => absurd (hs ▸ h) (fun e => h2 e)⟩
  · exact Iff.rfl

lemma swapTo_fib (d tR t : Fin k) :
    ((List.finRange k).filter fun s => decide (swapTo d tR s = t)).length ≤ 2 := by
  have := filter_finRange_length_le (fun s => decide (swapTo d tR s = t)) [t, tR] (by
    intro s hs
    have hs' : swapTo d tR s = t := of_decide_eq_true hs
    unfold swapTo at hs'
    split_ifs at hs' with h
    · simp [h]
    · simp [hs'])
  simpa using this

lemma a2LayS_grantsOf_eq (L : EncTwoLayouts n K k) (d : Fin k) (s : Fin 2) (R Q : CakeSlot)
    (tR tQ : Fin k) (sR sQ : ℝ) (t : Fin k) :
    (L.a2LayS d s R Q tR tQ sR sQ).grantsOf t =
      (EncTwoLayouts.ownedLay (L.srcCore s)).grantsOf t ++
        ((shLay (fun t => L.homeBk t 0) (swapTo d tR)).grantsOf t ++
          (shLay (fun t => L.homeBk t 1) (swapTo d tQ)).grantsOf t) ++
        (if tQ = t then SlotCut.minus (L.T (oth s)) Q else []) ++
        (if tR = t then SlotCut.minus L.anchorHost R else []) := by
  unfold EncTwoLayouts.a2LayS EncTwoLayouts.bk2Lay
  simp only [grantsOf_append', grantsOf_map_const_inl]
  rw [grantsOf_held (X := [(R, (Sum.inr sR : Fin k ⊕ ℝ)), (Q, (Sum.inr sQ : Fin k ⊕ ℝ))])
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> rfl) t,
    grantsOf_held (cHeld_held L 0) t]
  simp

lemma srcStatic_eq (L : EncTwoLayouts n K k) (a : Fin 2) (t : Fin k) :
    srcStatic L a t = (EncTwoLayouts.ownedLay (L.srcCore a)).grantsOf t ++
      ([L.homeBk t 0] ++ [L.homeBk t 1]) := by
  unfold srcStatic EncTwoLayouts.bk2Lay
  simp only [grantsOf_append']
  rw [shLay_grantsOf_single _ id t (fun _ => Iff.rfl), shLay_grantsOf_single _ id t (fun _ => Iff.rfl)]

end SrcGrants

/-! ### The leaves, stage by stage -/

section Stages

open OracleDenseNarrowPay

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma own₀_inl (I : EncFineDecisionInput n K k) (s : Fin k) : I.hosts.own₀ (.inl s) = s := rfl
lemma own₀_inr (I : EncFineDecisionInput n K k) (i : Fin 4) : I.hosts.own₀ (.inr i) = I.d := rfl

lemma own₀_fib (I : EncFineDecisionInput n K k) (t : Fin k) :
    ((List.finRange k).filter fun s => decide (I.hosts.own₀ (.inl s) = t)).length ≤ 3 := by
  have := filter_finRange_length_le (fun s => decide (I.hosts.own₀ (.inl s) = t)) [t]
    (by intro s hs; have hs' : s = t := of_decide_eq_true hs; simp [hs'])
  simp at this; omega

lemma own₁_inl (I : EncFineDecisionInput n K k) (a b s : Fin k) :
    I.hosts.own₁ a b (.inl s) = if s = a ∨ s = b then I.d else s := rfl

lemma own₁_inr_mem (I : EncFineDecisionInput n K k) (a b : Fin k) (Δ : Finset (Fin k))
    (ha : a ∈ Δ) (hb : b ∈ Δ) (i : Fin 4) : I.hosts.own₁ a b (.inr i) ∈ Δ := by
  show ![a, b, b, a] i ∈ Δ
  fin_cases i <;> simp [ha, hb]

lemma own₁_fib (I : EncFineDecisionInput n K k) (a b t : Fin k) :
    ((List.finRange k).filter fun s => decide (I.hosts.own₁ a b (.inl s) = t)).length ≤ 3 := by
  have := filter_finRange_length_le (fun s => decide (I.hosts.own₁ a b (.inl s) = t)) [t, a, b]
    (by
      intro s hs
      have hs' : I.hosts.own₁ a b (.inl s) = t := of_decide_eq_true hs
      rw [own₁_inl] at hs'
      split_ifs at hs' with h
      · rcases h with rfl | rfl <;> simp
      · simp [hs'])
  simpa using this

lemma own₁_inl_iff (I : EncFineDecisionInput n K k) (a b t : Fin k) (hd : I.d ≠ t) (ha : a ≠ t)
    (hb : b ≠ t) (s : Fin k) : I.hosts.own₁ a b (.inl s) = t ↔ s = t := by
  rw [own₁_inl]
  split_ifs with h
  · refine ⟨fun e => absurd e hd, fun e => ?_⟩
    rcases h with rfl | rfl
    · exact absurd e ha
    · exact absurd e hb
  · exact Iff.rfl

lemma passIn_rest₁ (L : EncTwoLayouts n K k) (d : Fin k) (w : EncWitness k) (R : CakeSlot)
    (u : Fin k) (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) :
    (L.passIn d w R u RVal shVal bkVal r₁ x r₂ y : EncFineDecisionInput n K k).rest₁.length ≤ 2 ∧
      (L.passIn d w R u RVal shVal bkVal r₁ x r₂ y : EncFineDecisionInput n K k).rest₂.length ≤ 2 :=
  ⟨by simp [EncTwoLayouts.passIn, length_minus], by simp [EncTwoLayouts.passIn, length_minus]⟩

/-- The pool of a payment is disjoint when the anchor lies in the anchor host. -/
lemma payPool_pw' (I : EncFineDecisionInput n K k)
    (hRC : ∀ C, I.C_opt = some C → Disjoint I.R.toSet C.toSet) :
    SlotsPW ((I.payPool).1 :: (I.payPool).2) := by
  unfold EncFineDecisionInput.payPool
  cases hC : I.C_opt with
  | none => exact List.pairwise_singleton _ _
  | some C =>
      have h := hRC C hC
      simp only
      split_ifs
      · exact List.pairwise_pair.mpr h
      · exact List.pairwise_pair.mpr h.symm

/-- The leaves of a payment with narrowed readings. -/
lemma payV2_frag (I : EncFineDecisionInput n K k)
    (hpool : SlotsPW ((I.payPool).1 :: (I.payPool).2)) (hk : 0 < k) (G' : Fin k → CakeSlot)
    (p : Fin k → ℝ) (hh τ' : ℝ)
    (onVer : (Fin k → List CakeSlot) → CakeSlot → (Fin k → Fin k → ℝ) → EnclosedLevelOutcome k)
    {P : EnclosedLevelOutcome k → Prop}
    (hver : ∀ grs tail ogv, PayGood ((I.payPool).2.length + 1) grs → P (onVer grs tail ogv))
    (hdisc : ∀ S i₁ i₂, P (.earlyDivision (I.savedAcct inp G' (I.pieceHeld [S])) (.measured i₁ i₂))) :
    Leaves P (I.payV2 inp hk G' p hh τ' onVer) := by
  unfold EncFineDecisionInput.payV2
  refine (leaves_payClosedSlot hk inp.reader _ _ hpool _ _ _ _ _ _ _).bind fun out hout => ?_
  cases out with
  | verified grs tail ogv tv => exact .pure (hver grs tail ogv (hout grs tail ogv tv rfl))
  | discrepant piece pv i₁ i₂ =>
      unfold EncFineDecisionInput.narrowDiscV2
      exact (Leaves.triv _).map fun res _ => hdisc res.1 i₁ i₂

variable (hX : FragCtx K L inp blk)
include hX

/-- **A leaf on the saved account of a destination view.** -/
lemma saved_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (H : Lay k) (hH : ∀ p ∈ H, Lay.isHeld p = true) (kind : EnclosedDivKind k) :
    FragOut K inp blk (.earlyDivision ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).savedAcct inp G' H) kind) := by
  intro hpw
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hr := passIn_rest₁ L.toEncTwoLayouts inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  exact np_frag hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib I) G' hG'
    (I.npLay I.hosts.own₀ G').grantsOf (fun _ => []) _ (fun _ _ => rfl) (fun _ _ => le_rfl)
    (Nat.zero_le 2) payGood_nil
    (fun t => by
      show (I.npLay I.hosts.own₀ G' ++ H).grantsOf t = _
      rw [grantsOf_append', grantsOf_held hH]) hpw

/-- **A leaf of a verified payment on a destination view**, with the hosts owned by `own`. -/
lemma pay_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (own : Fin k ⊕ Fin 4 → Fin k) (Δ : Finset (Fin k)) (hΔ : Δ.card ≤ 3) (hdΔ : inp.depot ∈ Δ)
    (hown_inl : ∀ t, t ∉ Δ → ∀ s, own (.inl s) = t ↔ s = t) (hown_inr : ∀ i, own (.inr i) ∈ Δ)
    (hfib : ∀ t, ((List.finRange k).filter fun s => decide (own (.inl s) = t)).length ≤ 3)
    (grs : Fin k → List CakeSlot) (tail : CakeSlot) {p : ℕ} (hp : p ≤ 2) (hpay : PayGood p grs)
    (hpw : GrantsPW ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).npLay own G' ++ payLay grs tail).grantsOf) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk
      ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
        EncFineDecisionInput n K k).npLay own G' ++ payLay grs tail).grantsOf := by
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hr := passIn_rest₁ L.toEncTwoLayouts inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  exact np_frag hX hw I rfl rfl rfl rfl hr.1 hr.2 own Δ hΔ hdΔ hown_inl hown_inr hfib G' hG'
    (I.npLay own G').grantsOf grs _ (fun _ _ => rfl) (fun _ _ => le_rfl) hp hpay
    (fun t => by rw [grantsOf_append', payLay_grantsOf]) hpw

end Stages

section Traverse

open OracleDenseNarrowPay

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma card_three_le (a b c : Fin k) : ({a, b, c} : Finset (Fin k)).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin k))
  have h2 := Finset.card_insert_le b ({c} : Finset (Fin k))
  simp only [Finset.card_singleton] at h2
  omega

variable (hX : FragCtx K L inp blk)
include hX

/-- A leaf that completes the non-pool part of a destination view. -/
lemma comp_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (M : Fin k ≃ Fin k) :
    FragOut K inp blk (.completed ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).npLay
        (L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
          EncFineDecisionInput n K k).hosts.own₀ G').grantsOf M) := by
  intro hpw
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hr := passIn_rest₁ L.toEncTwoLayouts inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  exact np_frag hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib I) G' hG'
    (I.npLay I.hosts.own₀ G').grantsOf (fun _ => []) _ (fun _ _ => rfl) (fun _ _ => le_rfl)
    (Nat.zero_le 2) payGood_nil (fun t => (List.append_nil _).symm) hpw

/-- A verified exchange payment: the hosts move to `j` and `l`, their backups to the depot. -/
lemma exch_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (j l : Fin k) (y' : Fin k → ℝ) (grs : Fin k → List CakeSlot) (tail : CakeSlot) {p : ℕ}
    (hp : p ≤ 2) (hpay : PayGood p grs) (Gc : BipOpenGraph (Fin k) (Fin k)) (Mc : Fin k ≃ Fin k)
    (Ac : Fin k → Fin k → ℝ) :
    FragOut K inp blk (.continued
      (((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y : EncFineDecisionInput n K k).npLay
        ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
          EncFineDecisionInput n K k).exchOwn j l y') G' ++ payLay grs tail).grantsOf)
      tail Gc Mc Ac) := by
  intro hpw
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hd : I.d = inp.depot := rfl
  have hΔd : inp.depot ∈ ({inp.depot, j, l} : Finset (Fin k)) := by simp
  have hΔj : j ∈ ({inp.depot, j, l} : Finset (Fin k)) := by simp
  have hΔl : l ∈ ({inp.depot, j, l} : Finset (Fin k)) := by simp
  have hne : ∀ t, t ∉ ({inp.depot, j, l} : Finset (Fin k)) →
      inp.depot ≠ t ∧ j ≠ t ∧ l ≠ t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨fun h => ht.1 h.symm, fun h => ht.2.1 h.symm, fun h => ht.2.2 h.symm⟩
  rcases (show I.exchOwn j l y' = I.hosts.own₁ j l ∨ I.exchOwn j l y' = I.hosts.own₁ l j by
    unfold EncFineDecisionInput.exchOwn; split_ifs <;> simp) with h | h <;>
    change GrantsPW ((I.npLay (I.exchOwn j l y') G' ++ payLay grs tail).grantsOf) at hpw <;>
    change DenseGrantsFrag2 K _ inp.G inp.reader blk
      ((I.npLay (I.exchOwn j l y') G' ++ payLay grs tail).grantsOf) <;>
    rw [h] at hpw ⊢
  · exact pay_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ (card_three_le _ _ _) hΔd
      (fun t ht s => own₁_inl_iff I j l t (hd ▸ (hne t ht).1) (hne t ht).2.1 (hne t ht).2.2 s)
      (own₁_inr_mem I j l _ hΔj hΔl) (own₁_fib I j l) grs tail hp hpay hpw
  · exact pay_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ (card_three_le _ _ _) hΔd
      (fun t ht s => own₁_inl_iff I l j t (hd ▸ (hne t ht).1) (hne t ht).2.2 (hne t ht).2.1 s)
      (own₁_inr_mem I l j _ hΔl hΔj) (own₁_fib I l j) grs tail hp hpay hpw

lemma own₀_pay_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (grs : Fin k → List CakeSlot) (tail : CakeSlot) {p : ℕ} (hp : p ≤ 2) (hpay : PayGood p grs)
    (hpw : GrantsPW ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).npLay (L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
        EncFineDecisionInput n K k).hosts.own₀ G' ++ payLay grs tail).grantsOf) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk
      ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y : EncFineDecisionInput n K k).npLay
        (L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
          EncFineDecisionInput n K k).hosts.own₀ G' ++ payLay grs tail).grantsOf :=
  pay_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib _) grs tail hp hpay
    hpw

/-- **The exchange stage.** -/
lemma exchStage_frag {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
    (hR : R.toSet ⊆ L.anchorHost.toSet) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) (G' : Fin k → CakeSlot)
    (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') (g : ℝ)
    (shNew : Fin k → Fin k → ℝ) :
    Leaves (FragOut K inp blk) ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).exchStageV2 inp g G' shNew) := by
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hpool : SlotsPW ((I.payPool).1 :: (I.payPool).2) :=
    payPool_pw' I fun C hC => ((hX.hS.C_disj C hC).mono_right hR).symm
  have hp2 : (I.payPool).2.length + 1 ≤ 2 := by have := I.payPool_other_len; omega
  have hsaved : ∀ S i₁ i₂, FragOut K inp blk
      (.earlyDivision (I.savedAcct inp G' (I.pieceHeld [S])) (.measured i₁ i₂)) :=
    fun S i₁ i₂ => saved_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _
      (I.pieceHeld_held [S]) _
  have hcomp := comp_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' I.M₁
  unfold EncFineDecisionInput.exchStageV2
  split_ifs with hk hMne hconn hex
  · unfold EncFineDecisionInput.exchBranchV2 EncFineDecisionInput.exchPayV2
    exact payV2_frag I hpool hk G' _ _ _ _ (fun grs tail ogv hgood =>
      exch_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ _ grs tail hp2 hgood _ _ _) hsaved
  · exact .pure hcomp
  · unfold EncFineDecisionInput.graphBranchV2 EncFineDecisionInput.graphPayV2
    exact payV2_frag I hpool hk G' _ _ _ _ (fun grs tail ogv hgood hpw =>
      own₀_pay_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' grs tail hp2 hgood hpw) hsaved
  · exact .pure hcomp
  · exact absurd (show 0 < k by have := hX.hS.hk; omega) hk

/-- **The private-price stage.** -/
lemma priceStage_frag {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
    (hR : R.toSet ⊆ L.anchorHost.toSet) (u : Fin k) (RVal : Fin k → ℝ)
    (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) (G' : Fin k → CakeSlot)
    (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') (c : Fin inp.numCls) (g : ℝ)
    (shNew : Fin k → Fin k → ℝ) :
    Leaves (FragOut K inp blk) ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).priceStageV2 inp c g G' shNew) := by
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hpool : SlotsPW ((I.payPool).1 :: (I.payPool).2) :=
    payPool_pw' I fun C hC => ((hX.hS.C_disj C hC).mono_right hR).symm
  have hp2 : (I.payPool).2.length + 1 ≤ 2 := by have := I.payPool_other_len; omega
  unfold EncFineDecisionInput.priceStageV2
  split_ifs with hk hMne hD
  · unfold EncFineDecisionInput.pricePayV2
    exact payV2_frag I hpool hk G' _ _ _ _ (fun grs tail ogv hgood hpw =>
      own₀_pay_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' grs tail hp2 hgood hpw)
      (fun S i₁ i₂ => saved_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _
        (I.pieceHeld_held [S]) _)
  · exact .pure (fragOut_dummy _ _ _)
  · exact .pure (fragOut_dummy _ _ _)
  · exact .pure (fragOut_dummy _ _ _)

/-- A failed-calibration division withdraws a slot from the depot. -/
lemma c3Div_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (Z : CakeSlot) (Xs : List CakeSlot) (xV sv : Fin k → ℝ) (a u' : Fin k) :
    FragOut K inp blk (OracleDenseProp334.c3Div ((L.passIn inp.depot w R u RVal shVal bkVal
      r₁ x r₂ y : EncFineDecisionInput n K k).savedAcct inp G'
        ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
          EncFineDecisionInput n K k).poolHeld 0 0)) inp.depot Z Xs xV sv a u') := by
  intro hpw
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hr := passIn_rest₁ L.toEncTwoLayouts inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hgr : ∀ t, (I.savedAcct inp G' (I.poolHeld 0 0)).grants t =
      (I.npLay I.hosts.own₀ G').grantsOf t := by
    intro t
    show (I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 0).grantsOf t = _
    rw [grantsOf_append', grantsOf_held (I.poolHeld_held 0 0), List.append_nil]
  exact np_frag hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib I) G' hG'
    (OracleDenseProp334.withdrawGrants (I.savedAcct inp G' (I.poolHeld 0 0)).grants inp.depot Z)
    (fun _ => []) _
    (fun t ht => by
      unfold OracleDenseProp334.withdrawGrants
      rw [ite_eq_right (show ¬ (t = inp.depot) from fun h => ht (h ▸ Finset.mem_singleton_self _)), hgr])
    (fun t ht => by
      unfold OracleDenseProp334.withdrawGrants
      rw [Finset.mem_singleton.mp ht, ite_eq_left rfl, ← hgr]
      classical
      exact List.length_erase_le)
    (Nat.zero_le 2) payGood_nil (fun t => (List.append_nil _).symm) hpw

/-- **The failed-calibration stage.** -/
lemma c3Stage_frag {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') :
    Leaves (FragOut K inp blk) (L.c3Stage inp (L.passIn inp.depot w R u RVal shVal bkVal
      r₁ x r₂ y) G') := by
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
    with hI
  have hc3 : ∀ Z Xs xV sv a u', FragOut K inp blk (plOut (.done (OracleDenseProp334.c3Div
      (I.savedAcct inp G' (I.poolHeld 0 0)) inp.depot Z Xs xV sv a u'))) :=
    fun Z Xs xV sv a u' => c3Div_frag hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' Z Xs xV sv a u'
  have hdec : FragOut K inp blk (plOut .declined) := fragOut_dummy _ _ _
  clear_value I
  unfold EncTwoLayouts.c3Stage
  split
  · refine Leaves.map (P := fun o => FragOut K inp blk (plOut o)) ?_ fun o ho => ho
    unfold OracleDenseProp334.runPropC3Failed
    refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      (Leaves.triv _).bind fun _ _ => ?_
    split_ifs
    · exact .pure (hc3 _ _ _ _ _ _)
    · exact .pure (hc3 _ _ _ _ _ _)
    · exact .pure hdec
  · exact .pure (fragOut_dummy _ _ _)

/-- A two-crop division on a source view. -/
lemma a2Acct_frag (s : Fin 2) (R Q : CakeSlot) (res : TwoCropsRefundResult (Fin k)) (sR sQ : ℝ)
    (kind : EnclosedDivKind k) :
    FragOut K inp blk (.earlyDivision (L.a2Acct inp s R Q res sR sQ) kind) := by
  intro hpw
  set tR := res.titleR
  set tQ := res.titleQ
  have hne : ∀ t, t ∉ ({inp.depot, tR, tQ} : Finset (Fin k)) →
      inp.depot ≠ t ∧ tR ≠ t ∧ tQ ≠ t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨fun h => ht.1 h.symm, fun h => ht.2.1 h.symm, fun h => ht.2.2 h.symm⟩
  refine src_frag hX s {inp.depot, tR, tQ} (card_three_le _ _ _)
    (L.a2LayS inp.depot s R Q tR tQ sR sQ).grantsOf (fun t ht => ?_) (fun t _ => ?_) hpw
  · obtain ⟨h1, h2, h3⟩ := hne t ht
    rw [a2LayS_grantsOf_eq, srcStatic_eq, ite_eq_right h3, ite_eq_right h2,
      shLay_grantsOf_single _ _ t (swapTo_iff h1 h2), shLay_grantsOf_single _ _ t (swapTo_iff h1 h3)]
    simp
  · rw [a2LayS_grantsOf_eq, srcStatic_eq]
    simp only [List.length_append, shLay_grantsOf, List.length_map, List.length_singleton]
    have h1 := swapTo_fib inp.depot tR t
    have h2 := swapTo_fib inp.depot tQ t
    have h3 : (if tQ = t then SlotCut.minus (L.T (oth s)) Q else []).length ≤ 2 := by
      split_ifs <;> simp [length_minus]
    have h4 : (if tR = t then SlotCut.minus L.anchorHost R else []).length ≤ 2 := by
      split_ifs <;> simp [length_minus]
    omega

/-- **The two-crop exit.** -/
lemma a2Outcome_frag (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) :
    FragOut K inp blk (L.a2Outcome inp s R Q Rv Qv) := by
  unfold EncTwoLayouts.a2Outcome
  split_ifs
  · exact a2Acct_frag hX s R Q _ 0 0 _
  · exact a2Acct_frag hX s R Q _ 1 0 _
  · exact a2Acct_frag hX s R Q _ 0 1 _
  · exact fragOut_dummy _ _ _
  · exact fragOut_dummy _ _ _

/-- A division on the source view `0`. -/
lemma srcLay_frag (g : Fin k → List CakeSlot) (hg : g = (L.srcLay inp.depot 0).grantsOf)
    (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk g := by
  subst hg
  refine src_frag hX 0 {inp.depot} (by simp) _ (fun t ht => ?_) (fun t _ => ?_) hpw
  · rw [srcLay_grantsOf_eq, ite_eq_right (show ¬ (inp.depot = t) from
      fun h => ht (h ▸ Finset.mem_singleton_self _)),
      List.append_nil]
  · rw [srcLay_grantsOf_eq]
    simp only [List.length_append]
    split_ifs <;> simp

variable (hcal : Leaves (FragOut K inp blk) L.runCalibrated)
include hcal

/-- **After a successful boundary shift.** -/
lemma passStage_frag {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
    (hR : R.toSet ⊆ L.anchorHost.toSet) (u : Fin k) (RVal : Fin k → ℝ) (kind : AttKind)
    (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot)
    (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') :
    Leaves (FragOut K inp blk) (L.passStage inp w R u RVal kind xf yf G') := by
  unfold EncTwoLayoutsV2.passStage
  refine (Leaves.triv _).bind fun of _ => (Leaves.triv _).bind fun nf _ => ?_
  split_ifs
  · exact .pure (saved_frag hX hw R u RVal _ _ _ _ _ _ G' hG' _
      (EncFineDecisionInput.poolHeld_held _ 0 0) _)
  · exact .pure (saved_frag hX hw R u RVal _ _ _ _ _ _ G' hG' _
      (EncFineDecisionInput.poolHeld_held _ 0 1) _)
  · cases kind with
    | signed =>
        unfold EncTwoLayoutsV2.exchRead
        exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
            exchStage_frag hX hw hR _ _ _ _ _ _ _ _ G' hG' _ _
    | calib => exact c3Stage_frag hX hw R u RVal _ _ _ _ _ _ G' hG'
    | price => exact priceStage_frag hX hw hR _ _ _ _ _ _ _ _ G' hG' _ _ _
  · exact hcal

/-- **The anchor is marked.** -/
lemma afterMark_frag (hk : 1 ≤ k) {w : EncWitness k} (hw : L.IsWit w) (xR : ℝ) (u : Fin k)
    (kind : AttKind) (xf yf : Fin n → ℝ) :
    Leaves (FragOut K inp blk) (L.afterMark inp hk w xR u kind xf yf) := by
  unfold EncTwoLayoutsV2.afterMark
  refine (Leaves.triv _).bind fun rf _ => (Leaves.triv _).bind fun sf _ => ?_
  split_ifs with hs hP'
  · exact .pure (fragOut_disc _ _ _ _ _ _)
  · refine (leaves_withdrawAnchor hk _ _ _ _ _ hP' _ _ _ _).bind fun res hres => ?_
    cases res with
    | failed t Q wgt i => exact (Leaves.triv _).map fun qf _ => a2Outcome_frag hX _ _ _ _ _
    | passed G' =>
        exact passStage_frag hX hcal hw (L.anchorHost.prefixAt_subset xR) _ _ _ _ _ G'
          (hres G' rfl)
  · exact .pure (fragOut_dummy _ _ _)

/-- **Marking the anchor.** -/
lemma markStage_frag (hk : 1 ≤ k) (wf af : Fin n → ℝ) :
    Leaves (FragOut K inp blk) (L.markStage inp hk wf af) := by
  unfold EncTwoLayoutsV2.markStage
  split_ifs with h1
  · exact .pure (fragOut_disc _ _ _ _ _ _)
  · refine (Leaves.triv _).bind fun x _ => ?_
    split_ifs with hD hbp
    · refine (Leaves.triv _).bind fun xf _ => (Leaves.triv _).bind fun yf _ => ?_
      split_ifs with h2 h3
      · refine .pure ?_
        unfold zDisc
        split_ifs
        · exact fragOut_disc _ _ _ _ _ _
        · exact fragOut_disc _ _ _ _ _ _
      · exact .pure (fragOut_disc _ _ _ _ _ _)
      · refine (Leaves.triv _).bind fun y _ => ?_
        split_ifs
        · exact afterMark_frag hX hcal hk (Or.inr ⟨_, rfl⟩) _ _ _ _ _
        · exact afterMark_frag hX hcal hk (Or.inr ⟨_, rfl⟩) _ _ _ _ _
    · exact afterMark_frag hX hcal hk (Or.inl rfl) _ _ _ _ _
    · exact afterMark_frag hX hcal hk (Or.inl rfl) _ _ _ _ _

/-- **Every leaf of the decision table, in the stock's numbering of the titles, satisfies the
extended invariant at the last scale.** -/
theorem runEncBotAuditV2_frag_leaves :
    Leaves (FragOut K inp blk) (runEncBotAuditV2 inp L) := by
  unfold runEncBotAuditV2
  split_ifs with hzero hk
  · unfold EncTwoLayouts.zeroBranch
    split
    · exact .pure fun hpw => srcLay_frag hX _ rfl hpw
    · split_ifs
      · exact .pure fun hpw => srcLay_frag hX _ rfl hpw
      · exact hcal
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      markStage_frag hX hcal hk _ _
  · exact .pure (fragOut_dummy _ _ _)

end Traverse

/-! ## Part 5: The shape in the stock's order, and its transport

A stock-ordered layout stage cuts every family in the stock's order `stockOrder k` and the shells
depot-first in that order (`shellTitle`). We state this shape (`StockLayoutShape`) and show that
renaming the titles by `σ = (stockOrder k).symm` turns it into `AuditShape`, the shape in the
order of `Fin k` that the leaves need. On the renamed titles the decision table pays its pools in
the order of `Fin k`, which is now the stock's order. -/

section Transport

variable {n K k : ℕ}

/-- **The shape of a stock-ordered pair of layouts.** The shells are cut depot-first in the
stock's order, the static pieces of every view (source and destination) are at most three
consecutive families cut in the stock's order (the bases, the working-slot grants and the home
pairs) with few exceptions and further pieces, and the reserve is disjoint from the anchor host.
-/
structure StockLayoutShape (K : ℕ) (depot : Fin k) (L : EncTwoLayoutsV2 n K k) : Prop where
  hk : 1 ≤ k
  ord_eq : ∀ a, L.ord a = OracleDensePrelimV2.shellTitle depot
  src : ∀ a, ViewShape K hk (OracleDensePrelimV2.stockOrder k) (srcStatic L.toEncTwoLayouts a)
  wit : ∀ w, L.IsWit w →
    ViewShape K hk (OracleDensePrelimV2.stockOrder k) (witStatic L.toEncTwoLayouts w)
  C_disj : ∀ C, L.C_opt = some C → Disjoint C.toSet L.anchorHost.toSet

/-- Renaming the titles of a decomposition into consecutive families. -/
noncomputable def FamDecomp.relabel {hk : 1 ≤ k} {pos : Fin k ≃ Fin k}
    {g : Fin k → List CakeSlot} (D : FamDecomp hk pos g) (σ : Fin k ≃ Fin k) :
    FamDecomp hk (σ.trans pos) (fun t => g (σ t)) where
  fams := D.fams
  X := fun t => D.X (σ t)
  consec := D.consec
  pw := ⟨fun t => D.pw.pw (σ t), fun _ _ hne => D.pw.disj (fun h => hne (σ.injective h))⟩
  set_eq := fun t => D.set_eq (σ t)

lemma ViewShape.relabel {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {g : Fin k → List CakeSlot}
    (h : ViewShape K hk pos g) (σ : Fin k ≃ Fin k) :
    ViewShape K hk (σ.trans pos) (fun t => g (σ t)) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h.ex
  refine ⟨D.relabel σ, h1, h2, ?_, fun t => h4 (σ t)⟩
  show ∑ t, (D.X (σ t)).length ≤ _
  rw [Equiv.sum_comp σ (fun t => (D.X t).length)]
  exact h3

lemma srcStatic_relabel (σ : Fin k ≃ Fin k) (L : EncTwoLayoutsV2 n K k) (a : Fin 2) (t : Fin k) :
    srcStatic (relabelEncL σ L).toEncTwoLayouts a t = srcStatic L.toEncTwoLayouts a (σ t) := by
  rw [srcStatic_eq, srcStatic_eq]
  show (EncTwoLayouts.ownedLay ((L.srcCore a).map fun p => (p.1, σ.symm p.2))).grantsOf t ++ _ = _
  rw [ownedLay_relabel, relabelLay_grantsOf]
  rfl

lemma witStatic_relabel (σ : Fin k ≃ Fin k) (L : EncTwoLayoutsV2 n K k) (w : EncWitness k)
    (t : Fin k) :
    witStatic (relabelEncL σ L).toEncTwoLayouts (relabelEncWitness σ w) t =
      witStatic L.toEncTwoLayouts w (σ t) := by
  unfold witStatic
  rw [grantsOf_append', grantsOf_append',
    shLay_grantsOf_single _ id t (fun _ => Iff.rfl),
    shLay_grantsOf_single _ id (σ t) (fun _ => Iff.rfl)]
  show (EncTwoLayouts.ownedLay (w.core.map fun p => (p.1, σ.symm p.2))).grantsOf t ++ _ = _
  rw [ownedLay_relabel, relabelLay_grantsOf]
  rfl

lemma shellTitle_trans_stockOrder (d : Fin k) :
    (OracleDensePrelimV2.shellTitle d).trans (OracleDensePrelimV2.stockOrder k) =
      (Fin.cycleRange (OracleDensePrelimV2.stockOrder k d)).symm := by
  ext s
  simp only [OracleDensePrelimV2.shellTitle, OracleDensePrelimV2.shellPos, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.apply_symm_apply]

/-- **The stock-ordered shape becomes the shape in the order of `Fin k` on the renamed titles.** -/
theorem auditShape_of_stock {inp : EnclosedLevelInput n K k} {L : EncTwoLayoutsV2 n K k}
    (h : StockLayoutShape K inp.depot L) :
    AuditShape K (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L)
      (relabelTitlesInp (OracleDensePrelimV2.stockOrder k).symm inp).depot where
  hk := h.hk
  ord_eq a := by
    show (L.ord a).trans (OracleDensePrelimV2.stockOrder k).symm.symm = _
    rw [h.ord_eq, Equiv.symm_symm, shellTitle_trans_stockOrder]
    rfl
  src a := by
    have hv := (h.src a).relabel (OracleDensePrelimV2.stockOrder k).symm
    rw [Equiv.symm_trans_self] at hv
    have e : srcStatic (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L).toEncTwoLayouts a =
        fun t => srcStatic L.toEncTwoLayouts a ((OracleDensePrelimV2.stockOrder k).symm t) :=
      funext fun t => srcStatic_relabel _ L a t
    rw [e]; exact hv
  wit w hw := by
    obtain ⟨w₀, hw₀, rfl⟩ := isWit_relabel _ L hw
    have hv := (h.wit w₀ hw₀).relabel (OracleDensePrelimV2.stockOrder k).symm
    rw [Equiv.symm_trans_self] at hv
    have e : witStatic (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L).toEncTwoLayouts
        (relabelEncWitness (OracleDensePrelimV2.stockOrder k).symm w₀) =
        fun t => witStatic L.toEncTwoLayouts w₀ ((OracleDensePrelimV2.stockOrder k).symm t) :=
      funext fun t => witStatic_relabel _ L w₀ t
    rw [e]; exact hv
  C_disj C hC := h.C_disj C hC

end Transport

/-! ## Part 6: The decision table on stock-ordered layouts -/

section Final

variable {n K k : ℕ}

lemma grantsPW_relGr {g : Fin k → List CakeSlot} (τ : Fin k ≃ Fin k) (h : GrantsPW (relGr τ g)) :
    GrantsPW g := by
  refine ⟨fun t => ?_, fun t₁ t₂ hne => ?_⟩
  · have := h.pw (τ t); simpa [relGr] using this
  · have := h.disj (show τ t₁ ≠ τ t₂ from fun e => hne (τ.injective e))
    simpa [relGr] using this

lemma exitShape_relabel {π : Fin k ≃ Fin k} {out : EnclosedLevelOutcome k} (h : ExitShape out) :
    ExitShape (relabelTitlesOut π out) := by
  intro acct kind he
  obtain ⟨acct', hout, hlen⟩ := OracleDenseMaster.relabelTitlesOut_earlyDivision he
  rw [hlen]
  exact h acct' kind hout

lemma card_image_comp_equiv {β : Type*} [DecidableEq β] (blk : Fin k → β) (σ : Fin k ≃ Fin k) :
    (Finset.univ.image (blk ∘ σ)).card = (Finset.univ.image blk).card := by
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨t, ht⟩ => ⟨σ t, ht⟩, fun ⟨t, ht⟩ => ⟨σ.symm t, by simp [ht]⟩⟩

/-- The invariant of a renamed return, for the renamed block map. -/
lemma fragOut_relabel {inp : EnclosedLevelInput n K k} {β : Type*} [DecidableEq β]
    {blk : Fin k → β} (σ : Fin k ≃ Fin k) {out : EnclosedLevelOutcome k}
    (h : GrantsPW (OracleDenseAuditG3.outGrants out) →
      DenseOutFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk out) :
    FragOut K (relabelTitlesInp σ inp) (blk ∘ σ) (relabelTitlesOut σ.symm out) := by
  intro hpw
  have hpw' : GrantsPW (OracleDenseAuditG3.outGrants out) := by
    unfold relabelTitlesOut at hpw
    rw [outGrants_relOut] at hpw
    exact grantsPW_relGr _ hpw
  have h1 := h hpw'
  have e1 : relG σ.symm.symm (relG σ.symm inp.G) = inp.G := by
    rw [Equiv.symm_symm, relG_relG_symm]
  have e2 : (blk ∘ σ) ∘ σ.symm = blk := by funext t; simp
  have h2 : DenseOutFrag2 K (GlobalComplexity.levelsH K + 1) (relG σ.symm.symm (relG σ.symm inp.G))
      inp.reader ((blk ∘ σ) ∘ σ.symm) out := by rw [e1, e2]; exact h1
  exact OracleDenseMaster.denseOutFrag2_relabelTitlesOut σ.symm h2

/-- **The decision table on stock-ordered layouts, with the block-run bound (Appendix H.1).**
Run `runEncBotAuditV2` on the titles renamed into the stock's order, with the renamed layouts,
and rename the return back. If the layouts satisfy the table's precondition `ValidP` and have the
stock-ordered shape, the joint blocks are intervals of the stock's order, and the calibrated exit
returns short charts with the extended invariant, then every run asks at most half of the level
budget and returns a verified outcome whose early divisions hold at most `10` entries and whose
grants satisfy `DenseOutFrag2` at the last scale. -/
theorem runEncBotAuditV2_complete_spec {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.ValidP C_w V inp)
    (hshape : StockLayoutShape K inp.depot L)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hc : ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hcalShape : OracleEncBotAuditV2.AllLeaves ExitShape L.runCalibrated)
    (hcalFrag : OracleEncBotAuditV2.AllLeaves (fun out =>
      GrantsPW (OracleDenseAuditG3.outGrants out) →
        DenseOutFrag2 K inp.j inp.G inp.reader blk out) L.runCalibrated) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp ∧
        ExitShape out ∧ DenseOutFrag2 K inp.j inp.G inp.reader blk out)
      ((runEncBotAuditV2 (relabelTitlesInp (OracleDensePrelimV2.stockOrder k).symm inp)
        (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L)).map
          (relabelTitlesOut (OracleDensePrelimV2.stockOrder k).symm)) := by
  set σ := (OracleDensePrelimV2.stockOrder k).symm with hσ
  have hinp' : (relabelTitlesInp σ inp).Valid j₀ V := valid_relabel hinp
  have hj' : (relabelTitlesInp σ inp).j = GlobalComplexity.levelsH K + 1 := hj
  have hL' := relabelEncL_validP σ hL
  -- the calibrated exit of the renamed layouts
  have hcalShape' : OracleEncBotAuditV2.AllLeaves ExitShape (relabelEncL σ L).runCalibrated :=
    OracleEncBotAuditV2.AllLeaves.map hcalShape fun _ h => exitShape_relabel h
  have hcalFrag' : OracleDenseNarrowPay.Leaves (FragOut K (relabelTitlesInp σ inp) (blk ∘ σ))
      (relabelEncL σ L).runCalibrated := by
    refine leaves_of_allLeaves (OracleEncBotAuditV2.AllLeaves.map hcalFrag fun out h => ?_)
    rw [hj] at h
    exact fragOut_relabel σ h
  -- the leaves of the table
  have hwt := sum_wt_le_budget hinp'
  rw [hj', Nat.add_sub_cancel] at hwt
  have hX : FragCtx K (relabelEncL σ L) (relabelTitlesInp σ inp) (blk ∘ σ) :=
    ⟨hc, by rw [card_image_comp_equiv]; exact hB, hwt, auditShape_of_stock hshape⟩
  have hleaves := allLeaves_of_leaves (runEncBotAuditV2_frag_leaves hX hcalFrag')
  have hspec := OracleEncBotAuditV2.specDep_and_leaves
    (OracleEncBotComplete.runEncBotAuditV2_specP hCw V j₀ (relabelTitlesInp σ inp) hj' hj₀ hinp'
      (relabelEncL σ L) hL' ExitShape (fun _ h => h) hcalShape') hleaves
  refine hspec.map fun out q ⟨⟨hq, hsem, hshp⟩, hfrag⟩ => ⟨hq, ?_, exitShape_relabel hshp, ?_⟩
  · exact sem_relabelTitlesOut_iff.mpr hsem
  · have h1 := hfrag (OracleDenseF1Complete.grantsPW_outGrants hsem)
    rw [hj]
    exact OracleDenseMaster.denseOutFrag2_relabelTitlesOut σ h1

/-- The same, with the chart bound `divSlotCap` of the caller. -/
theorem runEncBotAuditV2_complete_spec' {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.ValidP C_w V inp)
    (hshape : StockLayoutShape K inp.depot L)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hc : ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hcalShape : OracleEncBotAuditV2.AllLeaves ExitShape L.runCalibrated)
    (hcalFrag : OracleEncBotAuditV2.AllLeaves (fun out =>
      GrantsPW (OracleDenseAuditG3.outGrants out) →
        DenseOutFrag2 K inp.j inp.G inp.reader blk out) L.runCalibrated) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp ∧
        (∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j) ∧
        DenseOutFrag2 K inp.j inp.G inp.reader blk out)
      ((runEncBotAuditV2 (relabelTitlesInp (OracleDensePrelimV2.stockOrder k).symm inp)
        (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L)).map
          (relabelTitlesOut (OracleDensePrelimV2.stockOrder k).symm)) :=
  (runEncBotAuditV2_complete_spec hCw V j₀ inp hj hj₀ hinp L hL hshape blk hc hB hcalShape
    hcalFrag).mono fun _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, OracleEncBotComplete.exitShape_le_divSlotCap h3 K inp.j, h4⟩

end Final

end LeanCubic.UpperBound.OracleEncBotAuditFrag
