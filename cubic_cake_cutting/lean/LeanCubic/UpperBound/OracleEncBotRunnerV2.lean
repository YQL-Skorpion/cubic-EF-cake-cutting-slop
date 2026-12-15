import LeanCubic.UpperBound.OracleEncBotLayV2
import LeanCubic.UpperBound.OracleEncBotAuditFrag

/-!
# The enclosed last scale: the complete runner

This module builds `encBotCompleteRunner : OracleDenseMaster.EncBotCompleteRunner`, the enclosed
call at the last scale `j = H + 1` (Lemma C.5), with the block-run bound of Appendix H.1 for the
block map it is given. We want to run the stock-ordered layout stage of `OracleEncBotLayV2`, and to
hand its two layouts to the decision table of `OracleEncBotAuditV2` on the stock's numbering of the
titles, as in `OracleEncBotAuditFrag`. For the block-run bound, the joint blocks must be intervals
of the stock's order, so the runner first numbers the titles by `π_blk blk`, and renames the return
back at the end.

## What the module proves

1. *Four families* (Part 1). The source views of the layouts hold pieces of four consecutive
   families, namely the bases, the shell grants of `T_a`, the grants of `W_a` and the home pairs. So
   we relax `ViewShape` to `ViewShape4`, with at most four families and `1200 m + 100` further
   pieces. Then `frag_assemble4` still fits the budget of `denseGrantsFrag2_last`, since it counts
   the further pieces of the titles of `Δ` only once.
2. *The leaves of the decision table* (Parts 2 and 3). `runEncBotAuditV2_frag_leaves4` and
   `runEncBotAuditV2_complete_spec4` are the results of `OracleEncBotAuditFrag` for the shape
   `StockLayoutShape4`.
3. *The hand-off* (Part 4). Every hand-off `.inr r` of `runEncDebitLayV2` is built by `mkReadyV2`,
   whatever the replies (`runEncDebitLayV2_isMk`). So the layouts of `r` are those of its physical
   data `r.D` (`ReadyStruct`, `runEncDebitLayV2_ready_shape`).
4. *The shape of a hand-off* (Part 5). Away from the depot, a title holds in every view its pieces
   of the families, its arms and its two home backups, and the two backups of an unpromoted title
   fill its pair slot. Everything else is a further piece (`viewShape4_of`). Together with
   `EncLayV2Ready.Valid`, this gives `StockLayoutShape4` (`stockLayoutShape4_of_ready`).
5. *The runner* (Part 6). On sorted titles, the layout stage and the decision table each ask at most
   half of the level budget, and every return meets `OracleDenseMaster.MasterPost`
   (`runSorted_spec`). `encBotCompleteRunner` brings this back to the original titles with
   `OracleDenseMaster.masterPost_relabel`.

## Choices that differ from the prompt

* *The destination views do not fit `ViewShape` either.* The prompt counts at most `4 m_H` promoted
  titles, but the stock only guarantees at most `200 m_H` of them (`card_promTitles_le`). Their
  backups and the leftover at the depot (up to `604 m_H + 24` slots) then make about `1006 m_H`
  further pieces, more than the `700 m_H + 60` that `ViewShape` allows. So both kinds of views use
  `ViewShape4`, and Part 2 restates the traversal of `OracleEncBotAuditFrag` for `FragCtx4`.
* *The depot is an exception of every family*, and all of its static pieces are further pieces.
  This keeps the argument title by title uniform.
* *`ReadyStruct` does not record the reserve.* A held reserve is disjoint from the anchor host since
  both lie in a source view, whose slots are pairwise disjoint (`C_disj_of_phys`).
* The class-size invariant of the caller is not needed.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotRunnerV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open LeanCubic.UpperBound.OracleEncBotStep2
open LeanCubic.UpperBound.OracleEncBotAudit
open LeanCubic.UpperBound.OracleEncBotAuditV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleEncBotAuditFrag
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Four families, and the count of a leaf -/

section Assemble4

variable {n k : ℕ}

/-- **The shape of the static part of a view, with four families.** As
`OracleEncBotAuditFrag.ViewShape`, but with at most four consecutive families (the bases, the
shell grants, the working-slot grants and the home pairs), at most `1200 m + 100` further pieces,
and at most eight pieces per title beyond its further pieces. -/
structure ViewShape4 (K : ℕ) (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (g : Fin k → List CakeSlot) :
    Prop where
  ex : ∃ D : FamDecomp hk pos g, D.fams.length ≤ 4 ∧
    (D.fams.map fun f => f.E.card).sum ≤ 300 * mH K + 30 ∧
    ∑ t, (D.X t).length ≤ 1200 * mH K + 100 ∧
    ∀ t, (g t).length ≤ 8 + (D.X t).length

/-- The pieces outside `Δ` and the pieces of `Δ` add up to all pieces. -/
lemma sum_offD_add (Δ : Finset (Fin k)) (X : Fin k → List CakeSlot) :
    ∑ t, (offD Δ X t).length + ∑ t ∈ Δ, (X t).length = ∑ t, (X t).length := by
  have h1 : ∑ t ∈ Δ, (X t).length = ∑ t, if t ∈ Δ then (X t).length else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold offD
  split_ifs <;> simp

/-- **The extended invariant at the last scale from a split of the grants, with four families.**
As `OracleEncBotAuditFrag.frag_assemble`, for static pieces of shape `ViewShape4`. We count the
further pieces of the titles of `Δ` only once, which leaves room for `1200 m + 100` of them. -/
theorem frag_assemble4 {K : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n}
    {β : Type*} [DecidableEq β] {blk : Fin k → β} (hc : ContigBlk blk)
    (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {hk : 1 ≤ k} {static : Fin k → List CakeSlot} (hS : ViewShape4 K hk (Equiv.refl _) static)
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
  have r2 : blockRuns blk pay ≤ p * (Finset.univ.image blk).card :=
    blockRuns_le_of_intervalRuns hc hpay.1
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
  have r5b := sum_offD_add Δ D.X
  have r5c : (D.restrict Δ).X = offD Δ D.X := rfl
  have r5d : ((D.restrict Δ).fams.map fun f => f.E.card) =
      ((D.fams.map fun f => (⟨f.F, f.E ∪ Δ.image (Equiv.refl _)⟩ : Fam k)).map
        fun f => f.E.card) := rfl
  rw [r5c, r5d] at r5
  have r6 := hsh_runs hpwSh
  -- the titles of `Δ`
  have hΔn : ∑ t ∈ Δ, (nonpay t).length ≤ 324 + ∑ t ∈ Δ, (D.X t).length := by
    calc ∑ t ∈ Δ, (nonpay t).length ≤ ∑ t ∈ Δ, (108 + (D.X t).length) :=
          Finset.sum_le_sum fun t ht => by have := hon t ht; have := hlen t; omega
      _ = 108 * Δ.card + ∑ t ∈ Δ, (D.X t).length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 324 + ∑ t ∈ Δ, (D.X t).length := by omega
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
        ((offD Δ D.X t).length + ((pay t).length - 1)) := by
      intro t; simp only [eo, offD]; split_ifs <;> simp
    have h1 : ∑ t, eo t ≤ ∑ t, ((if t ∈ Δ then (g t).length else 0) +
        ((offD Δ D.X t).length + ((pay t).length - 1))) := Finset.sum_le_sum fun t _ => hpt t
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
    have hfB : D.fams.length * (Finset.univ.image blk).card ≤ 4 * (Finset.univ.image blk).card :=
      Nat.mul_le_mul_right _ hfl
    have hfΔ : D.fams.length * Δ.card ≤ 12 := by nlinarith
    have hmH : mH K = GlobalComplexity.stockM K (GlobalComplexity.levelsH K) := rfl
    omega
  exact denseGrantsFrag2_last eo hP heo hwt hruns

end Assemble4

/-! ## Part 2: The leaves of the decision table, with four families

The leaves of `runEncBotAuditV2` are those of `OracleEncBotAuditFrag`, and so is their count, once
the static pieces of every view have shape `ViewShape4`. The lemmas below are those of Part 4 of
`OracleEncBotAuditFrag`, with `FragCtx4` and `frag_assemble4` in place of `FragCtx` and
`frag_assemble`. -/

section ShapeDefs4

variable {n K k : ℕ}

/-- **The shape of the two layouts in the order of `Fin k`, with four families**: as
`OracleEncBotAuditFrag.AuditShape`, with `ViewShape4` for every view. -/
structure AuditShape4 (K : ℕ) (L : EncTwoLayoutsV2 n K k) (d : Fin k) : Prop where
  hk : 1 ≤ k
  ord_eq : ∀ a, L.ord a = (Fin.cycleRange d).symm
  src : ∀ a, ViewShape4 K hk (Equiv.refl _) (srcStatic L.toEncTwoLayouts a)
  wit : ∀ w, L.IsWit w → ViewShape4 K hk (Equiv.refl _) (witStatic L.toEncTwoLayouts w)
  C_disj : ∀ C, L.C_opt = some C → Disjoint C.toSet L.anchorHost.toSet

/-- The data the leaves need, with `AuditShape4`. -/
structure FragCtx4 (K : ℕ) (L : EncTwoLayoutsV2 n K k) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) : Prop where
  hc : ContigBlk blk
  hB : (Finset.univ.image blk).card ≤ Bmax K
  hwt : ((∑ l, wt inp.G inp.reader l : ℕ) : ℝ) ≤
    603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
  hS : AuditShape4 K L inp.depot

end ShapeDefs4

section LeafKinds4

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **A leaf on the non-pool part of a destination view.** The leaf grants, outside the depot and
the titles of an exchange, what `I.npLay own G'` grants, plus a payment of at most two runs per
interval. -/
lemma np_frag4 (hX : FragCtx4 K L inp blk) {w : EncWitness k} (hw : L.IsWit w)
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
  refine frag_assemble4 hX.hc hX.hB hX.hwt (hX.hS.wit w hw) Δ hΔ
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
lemma src_frag4 (hX : FragCtx4 K L inp blk) (a : Fin 2) (Δ : Finset (Fin k)) (hΔ : Δ.card ≤ 3)
    (g : Fin k → List CakeSlot) (hoff : ∀ t, t ∉ Δ → g t = srcStatic L.toEncTwoLayouts a t)
    (hon : ∀ t, t ∈ Δ → (g t).length ≤ (srcStatic L.toEncTwoLayouts a t).length + 100)
    (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk g := by
  refine frag_assemble4 hX.hc hX.hB hX.hwt (hX.hS.src a) Δ hΔ (fun _ => []) (fun _ => by simp)
    (fun hpw' => ?_) (fun _ => []) (Nat.zero_le 2) payGood_nil g (fun t ht => ?_) hon g
    (fun t => by simp) hpw
  · have h := blockRuns_le_length blk hpw'
    have : ∑ t, (offD Δ (fun _ : Fin k => ([] : List CakeSlot)) t).length = 0 :=
      Finset.sum_eq_zero fun t _ => by unfold offD; split_ifs <;> rfl
    omega
  · rw [hoff t ht, List.append_nil]

end LeafKinds4

section Stages4

open OracleDenseNarrowPay

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

variable (hX : FragCtx4 K L inp blk)
include hX

/-- **A leaf on the saved account of a destination view.** -/
lemma saved_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G')
    (H : Lay k) (hH : ∀ p ∈ H, Lay.isHeld p = true) (kind : EnclosedDivKind k) :
    FragOut K inp blk (.earlyDivision ((L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y :
      EncFineDecisionInput n K k).savedAcct inp G' H) kind) := by
  intro hpw
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  have hr := passIn_rest₁ L.toEncTwoLayouts inp.depot w R u RVal shVal bkVal r₁ x r₂ y
  exact np_frag4 hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib I) G' hG'
    (I.npLay I.hosts.own₀ G').grantsOf (fun _ => []) _ (fun _ _ => rfl) (fun _ _ => le_rfl)
    (Nat.zero_le 2) payGood_nil
    (fun t => by
      show (I.npLay I.hosts.own₀ G' ++ H).grantsOf t = _
      rw [grantsOf_append', grantsOf_held hH]) hpw

/-- **A leaf of a verified payment on a destination view**, with the hosts owned by `own`. -/
lemma pay_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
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
  exact np_frag4 hX hw I rfl rfl rfl rfl hr.1 hr.2 own Δ hΔ hdΔ hown_inl hown_inr hfib G' hG'
    (I.npLay own G').grantsOf grs _ (fun _ _ => rfl) (fun _ _ => le_rfl) hp hpay
    (fun t => by rw [grantsOf_append', payLay_grantsOf]) hpw

end Stages4

section Traverse4

open OracleDenseNarrowPay

variable {n K k : ℕ} {L : EncTwoLayoutsV2 n K k} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

variable (hX : FragCtx4 K L inp blk)
include hX

/-- A leaf that completes the non-pool part of a destination view. -/
lemma comp_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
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
  exact np_frag4 hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib I) G' hG'
    (I.npLay I.hosts.own₀ G').grantsOf (fun _ => []) _ (fun _ _ => rfl) (fun _ _ => le_rfl)
    (Nat.zero_le 2) payGood_nil (fun t => (List.append_nil _).symm) hpw

/-- A verified exchange payment: the hosts move to `j` and `l`, their backups to the depot. -/
lemma exch_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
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
  · exact pay_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ (card_three_le _ _ _) hΔd
      (fun t ht s => own₁_inl_iff I j l t (hd ▸ (hne t ht).1) (hne t ht).2.1 (hne t ht).2.2 s)
      (own₁_inr_mem I j l _ hΔj hΔl) (own₁_fib I j l) grs tail hp hpay hpw
  · exact pay_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ (card_three_le _ _ _) hΔd
      (fun t ht s => own₁_inl_iff I l j t (hd ▸ (hne t ht).1) (hne t ht).2.2 (hne t ht).2.1 s)
      (own₁_inr_mem I l j _ hΔl hΔj) (own₁_fib I l j) grs tail hp hpay hpw

lemma own₀_pay_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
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
  pay_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ {inp.depot} (by simp) (by simp)
    (fun t ht s => by simp only [own₀_inl])
    (fun i => by rw [own₀_inr]; exact Finset.mem_singleton_self _) (own₀_fib _) grs tail hp hpay
    hpw

/-- **The exchange stage.** -/
lemma exchStage_frag4 {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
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
    fun S i₁ i₂ => saved_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _
      (I.pieceHeld_held [S]) _
  have hcomp := comp_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' I.M₁
  unfold EncFineDecisionInput.exchStageV2
  split_ifs with hk hMne hconn hex
  · unfold EncFineDecisionInput.exchBranchV2 EncFineDecisionInput.exchPayV2
    exact payV2_frag I hpool hk G' _ _ _ _ (fun grs tail ogv hgood =>
      exch_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _ _ _ grs tail hp2 hgood _ _ _) hsaved
  · exact .pure hcomp
  · unfold EncFineDecisionInput.graphBranchV2 EncFineDecisionInput.graphPayV2
    exact payV2_frag I hpool hk G' _ _ _ _ (fun grs tail ogv hgood hpw =>
      own₀_pay_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' grs tail hp2 hgood hpw) hsaved
  · exact .pure hcomp
  · exact absurd (show 0 < k by have := hX.hS.hk; omega) hk

/-- **The private-price stage.** -/
lemma priceStage_frag4 {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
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
      own₀_pay_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' grs tail hp2 hgood hpw)
      (fun S i₁ i₂ => saved_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' _
        (I.pieceHeld_held [S]) _)
  · exact .pure (fragOut_dummy _ _ _)
  · exact .pure (fragOut_dummy _ _ _)
  · exact .pure (fragOut_dummy _ _ _)

/-- A failed-calibration division withdraws a slot from the depot. -/
lemma c3Div_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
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
  exact np_frag4 hX hw I rfl rfl rfl rfl hr.1 hr.2 I.hosts.own₀ {inp.depot} (by simp) (by simp)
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
lemma c3Stage_frag4 {w : EncWitness k} (hw : L.IsWit w) (R : CakeSlot) (u : Fin k)
    (RVal : Fin k → ℝ) (shVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (G' : Fin k → CakeSlot) (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') :
    Leaves (FragOut K inp blk) (L.c3Stage inp (L.passIn inp.depot w R u RVal shVal bkVal
      r₁ x r₂ y) G') := by
  set I : EncFineDecisionInput n K k := L.passIn inp.depot w R u RVal shVal bkVal r₁ x r₂ y
    with hI
  have hc3 : ∀ Z Xs xV sv a u', FragOut K inp blk (plOut (.done (OracleDenseProp334.c3Div
      (I.savedAcct inp G' (I.poolHeld 0 0)) inp.depot Z Xs xV sv a u'))) :=
    fun Z Xs xV sv a u' => c3Div_frag4 hX hw R u RVal shVal bkVal r₁ x r₂ y G' hG' Z Xs xV sv a u'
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
lemma a2Acct_frag4 (s : Fin 2) (R Q : CakeSlot) (res : TwoCropsRefundResult (Fin k)) (sR sQ : ℝ)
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
  refine src_frag4 hX s {inp.depot, tR, tQ} (card_three_le _ _ _)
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
lemma a2Outcome_frag4 (s : Fin 2) (R Q : CakeSlot) (Rv Qv : Fin k → ℝ) :
    FragOut K inp blk (L.a2Outcome inp s R Q Rv Qv) := by
  unfold EncTwoLayouts.a2Outcome
  split_ifs
  · exact a2Acct_frag4 hX s R Q _ 0 0 _
  · exact a2Acct_frag4 hX s R Q _ 1 0 _
  · exact a2Acct_frag4 hX s R Q _ 0 1 _
  · exact fragOut_dummy _ _ _
  · exact fragOut_dummy _ _ _

/-- A division on the source view `0`. -/
lemma srcLay_frag4 (g : Fin k → List CakeSlot) (hg : g = (L.srcLay inp.depot 0).grantsOf)
    (hpw : GrantsPW g) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) inp.G inp.reader blk g := by
  subst hg
  refine src_frag4 hX 0 {inp.depot} (by simp) _ (fun t ht => ?_) (fun t _ => ?_) hpw
  · rw [srcLay_grantsOf_eq, ite_eq_right (show ¬ (inp.depot = t) from
      fun h => ht (h ▸ Finset.mem_singleton_self _)),
      List.append_nil]
  · rw [srcLay_grantsOf_eq]
    simp only [List.length_append]
    split_ifs <;> simp

variable (hcal : Leaves (FragOut K inp blk) L.runCalibrated)
include hcal

/-- **After a successful boundary shift.** -/
lemma passStage_frag4 {w : EncWitness k} (hw : L.IsWit w) {R : CakeSlot}
    (hR : R.toSet ⊆ L.anchorHost.toSet) (u : Fin k) (RVal : Fin k → ℝ) (kind : AttKind)
    (xf yf : Fin n → ℝ) (G' : Fin k → CakeSlot)
    (hG' : IsConsecutiveShellPartition hX.hS.hk (L.T w.dst) G') :
    Leaves (FragOut K inp blk) (L.passStage inp w R u RVal kind xf yf G') := by
  unfold EncTwoLayoutsV2.passStage
  refine (Leaves.triv _).bind fun of _ => (Leaves.triv _).bind fun nf _ => ?_
  split_ifs
  · exact .pure (saved_frag4 hX hw R u RVal _ _ _ _ _ _ G' hG' _
      (EncFineDecisionInput.poolHeld_held _ 0 0) _)
  · exact .pure (saved_frag4 hX hw R u RVal _ _ _ _ _ _ G' hG' _
      (EncFineDecisionInput.poolHeld_held _ 0 1) _)
  · cases kind with
    | signed =>
        unfold EncTwoLayoutsV2.exchRead
        exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
            exchStage_frag4 hX hw hR _ _ _ _ _ _ _ _ G' hG' _ _
    | calib => exact c3Stage_frag4 hX hw R u RVal _ _ _ _ _ _ G' hG'
    | price => exact priceStage_frag4 hX hw hR _ _ _ _ _ _ _ _ G' hG' _ _ _
  · exact hcal

/-- **The anchor is marked.** -/
lemma afterMark_frag4 (hk : 1 ≤ k) {w : EncWitness k} (hw : L.IsWit w) (xR : ℝ) (u : Fin k)
    (kind : AttKind) (xf yf : Fin n → ℝ) :
    Leaves (FragOut K inp blk) (L.afterMark inp hk w xR u kind xf yf) := by
  unfold EncTwoLayoutsV2.afterMark
  refine (Leaves.triv _).bind fun rf _ => (Leaves.triv _).bind fun sf _ => ?_
  split_ifs with hs hP'
  · exact .pure (fragOut_disc _ _ _ _ _ _)
  · refine (leaves_withdrawAnchor hk _ _ _ _ _ hP' _ _ _ _).bind fun res hres => ?_
    cases res with
    | failed t Q wgt i => exact (Leaves.triv _).map fun qf _ => a2Outcome_frag4 hX _ _ _ _ _
    | passed G' =>
        exact passStage_frag4 hX hcal hw (L.anchorHost.prefixAt_subset xR) _ _ _ _ _ G'
          (hres G' rfl)
  · exact .pure (fragOut_dummy _ _ _)

/-- **Marking the anchor.** -/
lemma markStage_frag4 (hk : 1 ≤ k) (wf af : Fin n → ℝ) :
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
        · exact afterMark_frag4 hX hcal hk (Or.inr ⟨_, rfl⟩) _ _ _ _ _
        · exact afterMark_frag4 hX hcal hk (Or.inr ⟨_, rfl⟩) _ _ _ _ _
    · exact afterMark_frag4 hX hcal hk (Or.inl rfl) _ _ _ _ _
    · exact afterMark_frag4 hX hcal hk (Or.inl rfl) _ _ _ _ _

/-- **Every leaf of the decision table, in the stock's numbering of the titles, satisfies the
extended invariant at the last scale.** -/
theorem runEncBotAuditV2_frag_leaves4 :
    Leaves (FragOut K inp blk) (runEncBotAuditV2 inp L) := by
  unfold runEncBotAuditV2
  split_ifs with hzero hk
  · unfold EncTwoLayouts.zeroBranch
    split
    · exact .pure fun hpw => srcLay_frag4 hX _ rfl hpw
    · split_ifs
      · exact .pure fun hpw => srcLay_frag4 hX _ rfl hpw
      · exact hcal
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      markStage_frag4 hX hcal hk _ _
  · exact .pure (fragOut_dummy _ _ _)

end Traverse4

/-! ## Part 3: The shape in the stock's order, and the decision table on it -/

section Transport4

variable {n K k : ℕ}

/-- **The shape of a stock-ordered pair of layouts, with four families.** As
`OracleEncBotAuditFrag.StockLayoutShape`, with `ViewShape4` for every view. -/
structure StockLayoutShape4 (K : ℕ) (depot : Fin k) (L : EncTwoLayoutsV2 n K k) : Prop where
  hk : 1 ≤ k
  ord_eq : ∀ a, L.ord a = OracleDensePrelimV2.shellTitle depot
  src : ∀ a, ViewShape4 K hk (OracleDensePrelimV2.stockOrder k) (srcStatic L.toEncTwoLayouts a)
  wit : ∀ w, L.IsWit w →
    ViewShape4 K hk (OracleDensePrelimV2.stockOrder k) (witStatic L.toEncTwoLayouts w)
  C_disj : ∀ C, L.C_opt = some C → Disjoint C.toSet L.anchorHost.toSet

lemma ViewShape4.relabel {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {g : Fin k → List CakeSlot}
    (h : ViewShape4 K hk pos g) (σ : Fin k ≃ Fin k) :
    ViewShape4 K hk (σ.trans pos) (fun t => g (σ t)) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h.ex
  refine ⟨D.relabel σ, h1, h2, ?_, fun t => h4 (σ t)⟩
  show ∑ t, (D.X (σ t)).length ≤ _
  rw [Equiv.sum_comp σ (fun t => (D.X t).length)]
  exact h3

/-- **The stock-ordered shape becomes the shape in the order of `Fin k` on the renamed titles**
(as `OracleEncBotAuditFrag.auditShape_of_stock`). -/
theorem auditShape4_of_stock {inp : EnclosedLevelInput n K k} {L : EncTwoLayoutsV2 n K k}
    (h : StockLayoutShape4 K inp.depot L) :
    AuditShape4 K (relabelEncL (OracleDensePrelimV2.stockOrder k).symm L)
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

/-- **The decision table on stock-ordered layouts with four families** (as
`OracleEncBotAuditFrag.runEncBotAuditV2_complete_spec'`). Run `runEncBotAuditV2` on the titles
renamed into the stock's order, with the renamed layouts, and rename the return back. Every run
asks at most half of the level budget, and returns a verified outcome whose early divisions hold at
most `divSlotCap K j` entries and whose grants satisfy `DenseOutFrag2` at the last scale. -/
theorem runEncBotAuditV2_complete_spec4 {C_w : ℝ} (hCw : C_w_enc_aud_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j) (hinp : inp.Valid j₀ V)
    (L : EncTwoLayoutsV2 n K k) (hL : L.ValidP C_w V inp)
    (hshape : StockLayoutShape4 K inp.depot L)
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
  have hX : FragCtx4 K (relabelEncL σ L) (relabelTitlesInp σ inp) (blk ∘ σ) :=
    ⟨hc, by rw [card_image_comp_equiv]; exact hB, hwt, auditShape4_of_stock hshape⟩
  have hleaves := allLeaves_of_leaves (runEncBotAuditV2_frag_leaves4 hX hcalFrag')
  have hspec := OracleEncBotAuditV2.specDep_and_leaves
    (OracleEncBotComplete.runEncBotAuditV2_specP hCw V j₀ (relabelTitlesInp σ inp) hj' hj₀ hinp'
      (relabelEncL σ L) hL' ExitShape (fun _ h => h) hcalShape') hleaves
  refine hspec.map fun out q ⟨⟨hq, hsem, hshp⟩, hfrag⟩ => ⟨hq, ?_, ?_, ?_⟩
  · exact sem_relabelTitlesOut_iff.mpr hsem
  · exact OracleEncBotComplete.exitShape_le_divSlotCap (exitShape_relabel hshp) K inp.j
  · have h1 := hfrag (OracleDenseF1Complete.grantsPW_outGrants hsem)
    rw [hj]
    exact OracleDenseMaster.denseOutFrag2_relabelTitlesOut σ h1

end Transport4

/-! ## Part 4: What the layout stage hands off

Every hand-off `.inr r` of `runEncDebitLayV2` is built by `mkReadyV2`, whatever the replies
(`runEncDebitLayV2_isMk`). So the layouts of `r` are those of the physical data `r.D`
(`ReadyStruct`): the shells are cut in the order `r.D.σ`, the home backups are the stock's, the
source cores are the layouts' own pieces, and every witness lives on the default core `witCore` or
on a core `witCoreH` with two parked hosts. -/

section Ready

open OracleEncBotLayV2 OracleEncBotDebitLay OracleEncBotLay OracleDenseC2Prelim

variable {n K k : ℕ}

/-- The hand-off is built by `mkReadyV2`. -/
def IsMk (inp : EnclosedLevelInput n K k) (r : EncLayV2Ready n K k) : Prop :=
  ∃ (sv : Fin k → ℝ) (P : StockParams (Fin k) (Fin k)) (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) (D : LD2 k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (pv : Fin k × CakeSlot → ℝ)
    (tw : Fin 2 → Fin k → Fin k → ℝ) (wits : Fin k → CakeSlot × CakeSlot)
    (win : Option (WinW k)) (front : Fin D.S.numForeground → Fin k)
    (Dset1 : Finset (Fin k × Fin k)),
    r = mkReadyV2 inp sv S zc D fg R FR pv tw wits win front Dset1

/-- **The structure of a hand-off**: its layouts are those of its physical data. -/
structure ReadyStruct (r : EncLayV2Ready n K k) : Prop where
  ord : r.L.ord = fun _ => r.D.σ
  homeBk : r.L.homeBk = fun t b => r.D.S.homeBackup (t, b)
  anchorHost : r.L.anchorHost = atom r.D.S (.sp 6)
  srcCore : r.L.srcCore = fun a => r.D.coreF a ++ grantLay (r.D.wg a)
  wit : ∀ w, r.L.IsWit w →
    (∃ cal, w.core = r.D.witCore w.dst cal) ∨ (∃ x y, w.core = r.D.witCoreH w.dst x y)

lemma IsMk.struct {inp : EnclosedLevelInput n K k} {r : EncLayV2Ready n K k} (h : IsMk inp r) :
    ReadyStruct r := by
  obtain ⟨sv, P, S, zc, D, fg, R, FR, pv, tw, wits, win, front, Dset1, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, rfl, fun w hw => ?_⟩
  rcases hw with rfl | ⟨i, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · unfold mkReadyV2
    dsimp only
    split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩

/-- The leaves of a stage that may return early. -/
lemma allLeaves_bindD {α β : Type} {Q : Except (EnclosedLevelOutcome k) β → Prop}
    (hQ : ∀ o, Q (.error o)) (t : ExD n k α) {f : α → ExD n k β}
    (hf : ∀ a, OracleEncBotAuditV2.AllLeaves Q (f a)) : OracleEncBotAuditV2.AllLeaves Q (bindD t f) := by
  unfold bindD
  refine OracleEncBotAuditV2.AllLeaves.bind t fun r => ?_
  cases r with
  | error o => exact .pure (hQ o)
  | ok a => exact hf a

variable (inp : EnclosedLevelInput n K k)

lemma layStageV2_isMk (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR : Fin 2 → FaceRec S.numForeground k) (wlow : Option (WinW k)) :
    OracleEncBotAuditV2.AllLeaves (fun out => ∀ r, out = .inr r → IsMk inp r)
      (layStageV2 inp hk sv S fg zc FR wlow) := by
  unfold layStageV2
  refine OracleEncBotAuditV2.AllLeaves.map (Q := fun e => ∀ r, e = .ok r → IsMk inp r) ?_ ?_
  · have hQ : ∀ o, (fun e : Except (EnclosedLevelOutcome k) (EncLayV2Ready n K k) =>
        ∀ r, e = .ok r → IsMk inp r) (.error o) := fun o r h => by cases h
    repeat (refine allLeaves_bindD hQ _ fun _ => ?_)
    refine .pure fun r h => ?_
    injection h with h
    subst h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · intro e he r hr
    cases e with
    | error o => cases hr
    | ok a =>
        injection hr with hr
        exact hr ▸ he a rfl

lemma afterStockV2_isMk (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) :
    OracleEncBotAuditV2.AllLeaves (fun out => ∀ r, out = .inr r → IsMk inp r) (afterStockV2 inp hk sv S) := by
  have hl : OracleEncBotAuditV2.AllLeaves
      (fun out : EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k => ∀ r, out = .inr r → IsMk inp r)
      ((readArms inp S).bind fun fgC =>
        (armTest inp sv S (fun i s => fgC (inp.cls i) s)).bind fun ra =>
          match ra with
          | .error o => .pure (.inl o)
          | .ok _ =>
            (calStage inp sv S).bind fun zc =>
            (faceStage inp sv S (fun i s => fgC (inp.cls i) s)).bind fun FR =>
            (lowStage inp sv S zc (FR 1)).bind fun wlow =>
            layStageV2 inp hk sv S (fun i s => fgC (inp.cls i) s) zc FR wlow) := by
    refine OracleEncBotAuditV2.AllLeaves.bind _ fun fgC =>
      OracleEncBotAuditV2.AllLeaves.bind _ fun ra => ?_
    cases ra with
    | error o => exact .pure fun r h => by cases h
    | ok _ =>
        exact OracleEncBotAuditV2.AllLeaves.bind _ fun zc =>
          OracleEncBotAuditV2.AllLeaves.bind _ fun FR =>
            OracleEncBotAuditV2.AllLeaves.bind _ fun wlow =>
              layStageV2_isMk inp hk sv S _ zc FR wlow
  unfold afterStockV2
  split_ifs
  all_goals first
    | exact hl
    | exact .pure fun r h => by cases h
    | exact OracleEncBotAuditV2.AllLeaves.map'
        (P := fun out : EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k =>
          ∀ r, out = .inr r → IsMk inp r) _ fun o r h => by cases h

/-- **Every hand-off of the layout stage is built by `mkReadyV2`**, whatever the replies. -/
theorem runEncDebitLayV2_isMk :
    OracleEncBotAuditV2.AllLeaves (fun out => ∀ r, out = .inr r → IsMk inp r) (runEncDebitLayV2 inp) := by
  unfold runEncDebitLayV2
  split
  · refine OracleEncBotAuditV2.AllLeaves.bind _ fun out => ?_
    cases out with
    | inl o => exact .pure fun r h => by cases h
    | inr q => exact afterStockV2_isMk inp _ q.1 q.2
  · exact .pure fun r h => by cases h

/-- **The structure of every hand-off of the layout stage.** -/
theorem runEncDebitLayV2_ready_shape :
    OracleEncBotAuditV2.AllLeaves (fun out => ∀ r, out = .inr r → ReadyStruct r) (runEncDebitLayV2 inp) :=
  (runEncDebitLayV2_isMk inp).mono fun _ h r hr => (h r hr).struct

end Ready

/-! ## Part 5: The views of a hand-off have four families

Away from the depot, a title holds in every view the same kind of pieces: one piece of each of at
most three families cut in the stock's order (the bases, possibly the shell grants, and the
working-slot grants), its arms, and its two home backups. The two backups of an unpromoted title
fill its pair slot (`homes_pairSlot`), so the backups of the unpromoted titles are a fourth
family. Everything else is a further piece: the whole depot, the arms, and the backups of the
promoted titles (`viewShape4_of`). -/

section ViewShape

open OracleEncBotLay OracleDenseC2Prelim OracleDensePrelimV2

variable {n K k : ℕ}

/-- The grants of a layout whose slots are pairwise disjoint are pairwise disjoint. -/
lemma grantsPW_of_pw {X : Lay k} (h : X.slots.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    GrantsPW X.grantsOf := by
  refine ⟨fun t => h.sublist (List.filter_sublist.map _), fun t₁ t₂ hne => ?_⟩
  have hp : X.slots.Perm ((X.filter (Lay.owns t₁)).map Prod.fst ++
      (X.filter fun p => !Lay.owns t₁ p).map Prod.fst) := by
    unfold Lay.slots
    rw [← List.map_append]
    exact ((List.filter_append_perm _ _).symm).map _
  have h2 := (List.pairwise_append.mp (hp.pairwise h (fun hd => hd.symm))).2.2
  show Disjoint (slotListSet (X.grantsOf t₁)) (slotListSet (X.grantsOf t₂))
  rw [OracleDenseAuditG3.disjoint_slotListSet_left]
  intro S hS
  rw [disjoint_comm, OracleDenseAuditG3.disjoint_slotListSet_left]
  intro T hT
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
  have hpX := List.mem_filter.mp hp
  have hT' : p.1 ∈ (X.filter fun p => !Lay.owns t₁ p).map Prod.fst := by
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpX.1, ?_⟩, rfl⟩
    cases h1 : Lay.owns t₁ p
    · rfl
    · exact (Lay.owns_owns hne p h1 hpX.2).elim
  exact (h2 S hS p.1 hT').symm

lemma grantsPW_of_sublist {W : Set ℝ} {X Y : Lay k} (hXY : X.Sublist Y) (hY : Lay.Phys W Y) :
    GrantsPW X.grantsOf :=
  grantsPW_of_pw (hY.pw.sublist (hXY.map _))

/-- The static pieces of a source view are pairwise disjoint. -/
lemma grantsPW_srcStatic {L : EncTwoLayouts n K k} {W : Set ℝ} {d : Fin k} {a : Fin 2}
    (h : Lay.Phys W (L.srcLay d a)) : GrantsPW (srcStatic L a) := by
  refine grantsPW_of_sublist (X := EncTwoLayouts.ownedLay (L.srcCore a) ++ L.bk2Lay id id) ?_ h
  unfold EncTwoLayouts.srcLay
  exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)

/-- The static pieces of a destination view are pairwise disjoint. -/
lemma grantsPW_witStatic {L : EncTwoLayouts n K k} {W : Set ℝ} {d : Fin k} {w : EncWitness k}
    (h : Lay.Phys W (L.witLay d w)) : GrantsPW (witStatic L w) := by
  refine grantsPW_of_sublist
    (X := EncTwoLayouts.ownedLay w.core ++ shLay (fun t => L.homeBk t 0) id) ?_ h
  unfold EncTwoLayouts.witLay EncFineDecisionInput.layout₀ EncFineDecisionInput.hostLay
  simp only [List.append_assoc]
  exact (List.sublist_append_left _ _).append_left _

/-- Replacing the last pieces of a title by pieces with the same set keeps them disjoint. -/
lemma slotsPW_replace {A B C : List CakeSlot} (h : SlotsPW (A ++ B)) (hC : SlotsPW C)
    (hset : slotListSet C = slotListSet B) : SlotsPW (A ++ C) := by
  obtain ⟨hA, -, hAB⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hA, hC, fun S hS T hT => ?_⟩
  have h1 : Disjoint S.toSet (slotListSet B) := by
    rw [disjoint_comm, OracleDenseAuditG3.disjoint_slotListSet_left]
    exact fun U hU => (hAB S hS U hU).symm
  rw [← hset] at h1
  exact h1.mono_right (OracleDenseAuditG3.subset_slotListSet hT)

/-- Grants with the same sets as disjoint grants, and disjoint within each title, are disjoint. -/
lemma grantsPW_of_set_eq {g g' : Fin k → List CakeSlot} (hg : GrantsPW g)
    (hset : ∀ t, slotListSet (g' t) = slotListSet (g t)) (hpw : ∀ t, SlotsPW (g' t)) :
    GrantsPW g' :=
  ⟨hpw, fun t₁ t₂ hne => by
    show Disjoint (slotListSet (g' t₁)) (slotListSet (g' t₂))
    rw [hset, hset]; exact hg.disj hne⟩

/-- A family of title pieces, cut in the stock's order, with the depot as its exception. -/
lemma famGrants_title (F : Fin k → CakeSlot) (d t : Fin k) :
    famGrants (fun p => F ((stockOrder k).symm p)) (stockOrder k) {stockOrder k d} t =
      if t = d then [] else [F t] := by
  unfold famGrants
  by_cases h : t = d
  · subst h; simp
  · have : stockOrder k t ∉ ({stockOrder k d} : Finset (Fin k)) := by
      simpa using (stockOrder k).injective.ne h
    rw [ite_eq_right this, ite_eq_right h]
    simp

lemma sum_ite_eq_len (d : Fin k) (l : List CakeSlot) :
    ∑ t, (if t = d then l.length else 0) = l.length := by
  rw [Finset.sum_ite_eq' Finset.univ d (fun _ => l.length)]
  simp

/-- **The shape of a view.** Let the grants `g` be pairwise disjoint, and let every title `t`
other than the depot `d` hold, up to order, its pieces `A t` of at most three families cut in the
stock's order (with the depot as an exception), its arms, and its two home backups. If the depot's
pieces and all arms are few, the view has shape `ViewShape4`. -/
theorem viewShape4_of {K : ℕ} (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}
    (hS : PreparedStockValid B V P S) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ)) (hadj : LocAdj S)
    (hm : P.m = mH K) (d : Fin k) (g : Fin k → List CakeSlot) (hg : GrantsPW g)
    (fams₀ : List (Fam k)) (hfl : fams₀.length ≤ 3)
    (hcons : ∀ f ∈ fams₀, ∃ slab, IsConsecutiveShellPartition hk slab f.F)
    (hE : (fams₀.map fun f => f.E.card).sum ≤ 3)
    (A arms : Fin k → List CakeSlot) (hAlen : ∀ t, (A t).length ≤ 3)
    (hA : ∀ t, famPieces (stockOrder k) fams₀ t = if t = d then [] else A t)
    (hgt : ∀ t, t ≠ d →
      (g t).Perm ((A t ++ arms t) ++ [S.homeBackup (t, 0), S.homeBackup (t, 1)]))
    (hsum : (g d).length + ∑ t, (arms t).length ≤ 620 * mH K + 40) :
    ViewShape4 K hk (stockOrder k) g := by
  classical
  set σ := stockOrder k with hσ
  set E' : Finset (Fin k) := insert (σ d) ((promTitles S).image σ) with hE'
  set pf : Fam k := ⟨pairSlot S hPk, E'⟩ with hpf_def
  set hb : Fin k → List CakeSlot := fun t => [S.homeBackup (t, 0), S.homeBackup (t, 1)] with hhb
  set X : Fin k → List CakeSlot := fun t =>
    if t = d then g t else arms t ++ (if UnpromT S t then [] else hb t) with hX
  have hmem : ∀ t, σ t ∈ E' ↔ (t = d ∨ ¬ UnpromT S t) := by
    intro t
    simp only [hE', Finset.mem_insert, Finset.mem_image, promTitles, Finset.mem_filter,
      Finset.mem_univ, true_and, σ, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  have hpf : ∀ t, famGrants pf.F σ pf.E t =
      if t = d ∨ ¬ UnpromT S t then [] else [pairSlot S hPk (σ t)] := by
    intro t
    unfold famGrants
    by_cases h : t = d ∨ ¬ UnpromT S t
    · rw [ite_eq_left ((hmem t).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hmem t).mp h')), ite_eq_right h]
  have hfp : ∀ t, famPieces σ (fams₀ ++ [pf]) t =
      famPieces σ fams₀ t ++ famGrants pf.F σ pf.E t := by
    intro t
    simp [famPieces, List.flatMap_append]
  have hpair : ∀ t, UnpromT S t →
      slotListSet [pairSlot S hPk (σ t)] = slotListSet (hb t) := by
    intro t hu
    rw [TK.slotListSet_singleton, ← homes_pairSlot hadj hPk hpos t, hhb,
      TK.slotListSet_cons, TK.slotListSet_singleton, hS.hUnpromotedEq _ hu.1,
      hS.hUnpromotedEq _ hu.2]
  -- the pieces at the depot, and at the other titles
  have hd : famPieces σ (fams₀ ++ [pf]) d ++ X d = g d := by
    rw [hfp, hA, ite_eq_left rfl, hpf, ite_eq_left (Or.inl rfl)]
    simp [hX]
  have hoffU : ∀ t, t ≠ d → UnpromT S t →
      (famPieces σ (fams₀ ++ [pf]) t ++ X t).Perm ((A t ++ arms t) ++ [pairSlot S hPk (σ t)]) := by
    intro t ht hu
    rw [hfp, hA, ite_eq_right ht, hpf, ite_eq_right (by tauto)]
    simp only [hX, ite_eq_right ht, ite_eq_left hu, List.append_nil, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hoffP : ∀ t, t ≠ d → ¬ UnpromT S t →
      famPieces σ (fams₀ ++ [pf]) t ++ X t = (A t ++ arms t) ++ hb t := by
    intro t ht hu
    rw [hfp, hA, ite_eq_right ht, hpf, ite_eq_left (Or.inr hu)]
    simp only [hX, ite_eq_right ht, ite_eq_right hu, List.append_nil, List.append_assoc]
  have hset : ∀ t, slotListSet (famPieces σ (fams₀ ++ [pf]) t ++ X t) = slotListSet (g t) := by
    intro t
    by_cases ht : t = d
    · rw [ht, hd]
    · rw [OracleDenseAuditG3.slotListSet_perm (hgt t ht)]
      by_cases hu : UnpromT S t
      · rw [OracleDenseAuditG3.slotListSet_perm (hoffU t ht hu), TK.slotListSet_append,
          TK.slotListSet_append, hpair t hu, TK.slotListSet_append, TK.slotListSet_append]
      · rw [hoffP t ht hu]
  have hpwt : ∀ t, SlotsPW (famPieces σ (fams₀ ++ [pf]) t ++ X t) := by
    intro t
    by_cases ht : t = d
    · rw [ht, hd]; exact hg.pw _
    · have h0 : SlotsPW ((A t ++ arms t) ++ hb t) :=
        (hgt t ht).pairwise (hg.pw t) (fun hd => hd.symm)
      by_cases hu : UnpromT S t
      · exact (hoffU t ht hu).symm.pairwise
          (slotsPW_replace h0 (List.pairwise_singleton _ _) (hpair t hu)) (fun hd => hd.symm)
      · rw [hoffP t ht hu]; exact h0
  have hpw : GrantsPW fun t => famPieces σ (fams₀ ++ [pf]) t ++ X t :=
    grantsPW_of_set_eq hg hset hpwt
  -- the counts
  have hprom := card_promTitles_le hS
  have hE'c : E'.card ≤ 1 + (promTitles S).card := by
    have h1 := Finset.card_insert_le (σ d) ((promTitles S).image σ)
    have h2 : ((promTitles S).image σ).card ≤ (promTitles S).card := Finset.card_image_le
    show (insert (σ d) ((promTitles S).image σ)).card ≤ _
    omega
  have hXt : ∀ t, (X t).length ≤ (if t = d then (g d).length else 0) + (arms t).length +
      (if UnpromT S t then 0 else 2) := by
    intro t
    by_cases ht : t = d
    · have e : X t = g d := by rw [hX]; dsimp only; rw [ite_eq_left ht, ht]
      rw [e, ite_eq_left ht]; omega
    · by_cases hu : UnpromT S t <;> simp [hX, ht, hu, hhb]
  have hXs : ∑ t, (X t).length ≤ (g d).length + ∑ t, (arms t).length +
      2 * (promTitles S).card := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hXt t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_eq_len d (g d)] at h1
    have hp : ∑ t, (if UnpromT S t then 0 else 2) = 2 * (promTitles S).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
        mul_comm]
      rfl
    omega
  refine ⟨⟨⟨fams₀ ++ [pf], X, ?_, hpw, fun t => (hset t).symm⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hcons f hf
    · rw [List.mem_singleton.mp hf]; exact ⟨_, pairSlot_consec hadj hPk hk⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · show ((fams₀ ++ [pf]).map fun f => f.E.card).sum ≤ _
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have : pf.E.card = E'.card := rfl
    rw [this]
    rw [hm] at hprom
    omega
  · show ∑ t, (X t).length ≤ _
    rw [hm] at hprom
    omega
  · intro t
    show (g t).length ≤ 8 + (X t).length
    by_cases ht : t = d
    · have e : X t = g t := by rw [hX]; dsimp only; rw [ite_eq_left ht]
      rw [e]; omega
    · have := (hgt t ht).length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have h3 := hAlen t
      by_cases hu : UnpromT S t <;> simp [hX, ht, hu, hhb] <;> omega

end ViewShape

/-! ### The views of a hand-off, title by title -/

section ReadyViews

open OracleEncBotLayV2 OracleEncBotDebitLay OracleEncBotLay OracleDenseC2Prelim OracleDensePrelimV2

variable {n K k : ℕ}

/-- The holding of a list whose entries all sit at `d`. -/
lemma hold_const {l : OLay k} {d : Fin k} (hl : ∀ p ∈ l, p.2 = d) (t : Fin k) :
    OLay.hold l t = if d = t then l.map Prod.fst else [] := by
  unfold OLay.hold
  by_cases h : d = t
  · rw [ite_eq_left h, List.filter_eq_self.mpr]
    intro p hp; simp [hl p hp, h]
  · rw [ite_eq_right h, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro p hp; simp [hl p hp, h]

lemma hold_const_len {l : OLay k} {d : Fin k} (hl : ∀ p ∈ l, p.2 = d) (t : Fin k) :
    (OLay.hold l t).length ≤ l.length := by
  rw [hold_const hl t]; split_ifs <;> simp

lemma hold_const_off {l : OLay k} {d : Fin k} (hl : ∀ p ∈ l, p.2 = d) {t : Fin k} (ht : t ≠ d) :
    OLay.hold l t = [] := by
  rw [hold_const hl t, ite_eq_right (fun h => ht h.symm)]

lemma loL_at (D : LD2 k) : ∀ p ∈ D.loL, p.2 = D.d := by
  intro p hp
  unfold LD2.loL at hp
  obtain ⟨X, -, rfl⟩ := List.mem_map.mp hp
  rfl

lemma parkL_at (D : LD2 k) (a : Fin 2) : ∀ p ∈ D.parkL a, p.2 = D.d := by
  intro p hp
  unfold LD2.parkL at hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

lemma calE_at (D : LD2 k) (cal : Option CakeSlot) : ∀ p ∈ D.calE cal, p.2 = D.d := by
  intro p hp
  cases cal with
  | none =>
      simp only [LD2.calE, List.mem_singleton] at hp
      rw [hp]
  | some Z =>
      simp only [LD2.calE, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨S, -, rfl⟩ | rfl <;> rfl

lemma calE_len (D : LD2 k) (cal : Option CakeSlot) : (D.calE cal).length ≤ 3 := by
  cases cal with
  | none => simp [LD2.calE]
  | some Z => simp [LD2.calE, length_minus]

lemma homes1_eq (D : LD2 k) : D.homes1 = grantLay fun t => D.S.homeBackup (t, 1) := rfl

/-- The static pieces of a title in a source view of a hand-off. -/
lemma srcStatic_ready {r : EncLayV2Ready n K k} (hr : ReadyStruct r) (a : Fin 2) (t : Fin k) :
    srcStatic r.L.toEncTwoLayouts a t =
      [r.D.base t] ++ [r.D.sg a t] ++ OLay.hold (r.D.parkL a) t ++ OLay.hold r.D.loL t ++
        r.D.armsAt t ++ [r.D.wg a t] ++
          ([r.D.S.homeBackup (t, 0)] ++ [r.D.S.homeBackup (t, 1)]) := by
  rw [srcStatic_eq, hr.srcCore, hr.homeBk, grantsOf_ownedLay]
  unfold LD2.coreF LD2.coreN
  rw [OLay.hold_append, OLay.hold_append, OLay.hold_append, OLay.hold_append, OLay.hold_append,
    hold_grantLay, hold_shellL, hold_grantLay]
  rfl

/-- The static pieces of a title in a destination view. -/
lemma witStatic_hold (L : EncTwoLayouts n K k) (w : EncWitness k) (t : Fin k) :
    witStatic L w t = OLay.hold w.core t ++ [L.homeBk t 0] := by
  unfold witStatic
  rw [grantsOf_append', grantsOf_ownedLay, shLay_grantsOf_single _ id t (fun _ => Iff.rfl)]

/-- The holding of a destination core, with depot entries `E₁` and `E₂`. -/
lemma hold_witForm (D : LD2 k) (b : Fin 2) (E₁ E₂ : OLay k) (t : Fin k) :
    OLay.hold (grantLay D.base ++ grantLay (D.wg b) ++ E₁ ++ armLay D.S D.sP D.sQ ++ D.loL ++
      D.homes1 ++ E₂) t =
      [D.base t] ++ [D.wg b t] ++ OLay.hold E₁ t ++ D.armsAt t ++ OLay.hold D.loL t ++
        [D.S.homeBackup (t, 1)] ++ OLay.hold E₂ t := by
  rw [OLay.hold_append, OLay.hold_append, OLay.hold_append, OLay.hold_append, OLay.hold_append,
    OLay.hold_append, hold_grantLay, hold_grantLay, homes1_eq, hold_grantLay]
  rfl

/-- **Every destination core of a hand-off has the form of `hold_witForm`**, with at most four
depot entries before the arms and one after the home backups. -/
lemma witCore_form (D : LD2 k) (w : EncWitness k)
    (h : (∃ cal, w.core = D.witCore w.dst cal) ∨ (∃ x y, w.core = D.witCoreH w.dst x y)) :
    ∃ E₁ E₂ : OLay k, (∀ p ∈ E₁, p.2 = D.d) ∧ (∀ p ∈ E₂, p.2 = D.d) ∧ E₁.length ≤ 4 ∧
      E₂.length ≤ 1 ∧ w.core = grantLay D.base ++ grantLay (D.wg w.dst) ++ E₁ ++
        armLay D.S D.sP D.sQ ++ D.loL ++ D.homes1 ++ E₂ := by
  rcases h with ⟨cal, hc⟩ | ⟨x, y, hc⟩
  · refine ⟨[(atom D.S (.sp (LD.spI w.dst)), D.d)] ++ D.calE cal,
      [(atom D.S (.sp (tI (oth w.dst))), D.d)], ?_, ?_, ?_, by simp, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.mem_singleton.mp hp]
      · exact calE_at D cal p hp
    · intro p hp; rw [List.mem_singleton.mp hp]
    · have := calE_len D cal
      simp only [List.length_append, List.length_singleton]; omega
    · rw [hc]; unfold LD2.witCore; simp only [List.append_assoc]
  · refine ⟨((LD2.parkI w.dst).filter (fun z => z ≠ x ∧ z ≠ y)).map
        (fun z => (atom D.S (.sp z), D.d)),
      [(atom D.S (.sp (tI (oth w.dst))), D.d)], ?_, ?_, ?_, by simp, ?_⟩
    · intro p hp
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hp
      rfl
    · intro p hp; rw [List.mem_singleton.mp hp]
    · rw [List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      simp [LD2.parkI]
    · rw [hc]; unfold LD2.witCoreH; simp only [List.append_assoc]

/-- A held reserve is disjoint from the anchor host, since both lie in a source view. -/
lemma C_disj_of_phys {L : EncTwoLayouts n K k} {W : Set ℝ} {d : Fin k} {a : Fin 2}
    (h : Lay.Phys W (L.srcLay d a)) (C : CakeSlot) (hC : L.C_opt = some C) :
    Disjoint C.toSet L.anchorHost.toSet := by
  have hc : L.cHeld 0 = [(C, Sum.inr 0)] := by unfold EncTwoLayouts.cHeld; rw [hC]
  have hpw := h.pw
  unfold EncTwoLayouts.srcLay Lay.slots at hpw
  rw [hc] at hpw
  simp only [List.map_append, List.map_cons, List.map_nil] at hpw
  have := (List.pairwise_append.mp hpw).2.2 L.anchorHost (by simp) C (by simp)
  exact this.symm

end ReadyViews

/-! ### The shape of a hand-off -/

section ShapeOfReady

open OracleEncBotLayV2 OracleEncBotDebitLay OracleEncBotLay OracleDenseC2Prelim OracleDensePrelimV2

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma armsAt_le_sum (D : LD2 k) (t : Fin k) : (D.armsAt t).length ≤ 2 * D.S.numForeground := by
  rw [← D.sum_armsAt]
  exact Finset.single_le_sum (f := fun t => (D.armsAt t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)

/-- **The source views of a hand-off have four families**: the bases, the shell grants of `T_a`,
the grants of `W_a`, and the home pairs. -/
theorem srcShape_of_ready {r : EncLayV2Ready n K k} (hV : r.Valid C_w V inp) (hr : ReadyStruct r)
    (a : Fin 2) : ViewShape4 K hV.hk (stockOrder k) (srcStatic r.L.toEncTwoLayouts a) := by
  have hk := hV.hk
  have hS := hV.stock
  have hR := hV.run a
  have hnf := nf_le_m hS
  have hm : r.D.P.m = mH K := hV.P_m
  refine viewShape4_of hk hS hR.Pk hR.pos hR.adj hV.P_m r.D.d _
    (grantsPW_srcStatic (hV.validP.src_phys a))
    [⟨fun p => r.D.base ((stockOrder k).symm p), {stockOrder k r.D.d}⟩,
      ⟨skipFam (fun i => r.D.sg a (shellTitle r.D.d i)) (stockOrder k r.D.d),
        {stockOrder k r.D.d}⟩,
      ⟨fun p => r.D.wg a ((stockOrder k).symm p), {stockOrder k r.D.d}⟩]
    (by simp) ?_ (by simp) (fun t => [r.D.base t, r.D.sg a t, r.D.wg a t]) r.D.armsAt
    (fun t => by simp) ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, hR.base⟩
    · exact ⟨_, skipFam_consec hR.sg _⟩
    · exact ⟨_, hR.wg⟩
  · intro t
    simp only [famPieces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [famGrants_title, famGrants_shell (hk := hk), famGrants_title]
    by_cases ht : t = r.D.d <;> simp [ht]
  · intro t ht
    rw [srcStatic_ready hr, hold_const_off (parkL_at r.D a) ht, hold_const_off (loL_at r.D) ht]
    simp only [List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    exact List.Perm.cons _ (List.Perm.cons _ List.perm_middle)
  · rw [srcStatic_ready hr]
    have h1 := hold_const_len (parkL_at r.D a) r.D.d
    have h2 := hold_const_len (loL_at r.D) r.D.d
    have h3 := armsAt_le_sum r.D r.D.d
    have h4 := r.D.sum_armsAt
    have h5 := hR.lo
    have h6 : (r.D.parkL a).length = 4 := rfl
    have h7 : r.D.loL.length = r.D.lo.length := List.length_map _
    simp only [List.length_append, List.length_singleton]
    omega

/-- **The destination views of a hand-off have three families**: the bases, the grants of the
working slot, and the home pairs. -/
theorem witShape_of_ready {r : EncLayV2Ready n K k} (hV : r.Valid C_w V inp) (hr : ReadyStruct r)
    {w : EncWitness k} (hw : r.L.IsWit w) :
    ViewShape4 K hV.hk (stockOrder k) (witStatic r.L.toEncTwoLayouts w) := by
  have hk := hV.hk
  have hS := hV.stock
  have hR := hV.run w.dst
  have hnf := nf_le_m hS
  have hm : r.D.P.m = mH K := hV.P_m
  obtain ⟨E₁, E₂, h1, h2, hl1, hl2, hc⟩ := witCore_form r.D w (hr.wit w hw)
  have hst : ∀ t, witStatic r.L.toEncTwoLayouts w t =
      [r.D.base t] ++ [r.D.wg w.dst t] ++ OLay.hold E₁ t ++ r.D.armsAt t ++
        OLay.hold r.D.loL t ++ [r.D.S.homeBackup (t, 1)] ++ OLay.hold E₂ t ++
          [r.D.S.homeBackup (t, 0)] := by
    intro t
    rw [witStatic_hold, hc, hold_witForm, hr.homeBk]
  refine viewShape4_of hk hS hR.Pk hR.pos hR.adj hV.P_m r.D.d _
    (grantsPW_witStatic (hV.validP.wit_phys w hw))
    [⟨fun p => r.D.base ((stockOrder k).symm p), {stockOrder k r.D.d}⟩,
      ⟨fun p => r.D.wg w.dst ((stockOrder k).symm p), {stockOrder k r.D.d}⟩]
    (by simp) ?_ (by simp) (fun t => [r.D.base t, r.D.wg w.dst t]) r.D.armsAt
    (fun t => by simp) ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨_, hR.base⟩
    · exact ⟨_, hR.wg⟩
  · intro t
    simp only [famPieces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [famGrants_title, famGrants_title]
    by_cases ht : t = r.D.d <;> simp [ht]
  · intro t ht
    rw [hst, hold_const_off h1 ht, hold_const_off (loL_at r.D) ht, hold_const_off h2 ht]
    simp only [List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left _ (List.Perm.swap _ _ _)))
  · rw [hst]
    have h3 := hold_const_len h1 r.D.d
    have h4 := hold_const_len h2 r.D.d
    have h5 := hold_const_len (loL_at r.D) r.D.d
    have h6 := armsAt_le_sum r.D r.D.d
    have h7 := r.D.sum_armsAt
    have h8 := hR.lo
    have h9 : r.D.loL.length = r.D.lo.length := List.length_map _
    simp only [List.length_append, List.length_singleton]
    omega

/-- **Every hand-off of the layout stage has the stock-ordered shape with four families.** -/
theorem stockLayoutShape4_of_ready {r : EncLayV2Ready n K k} (hV : r.Valid C_w V inp)
    (hr : ReadyStruct r) : StockLayoutShape4 K inp.depot r.L where
  hk := hV.hk
  ord_eq a := by
    rw [hr.ord]
    exact hV.σ_eq
  src a := srcShape_of_ready hV hr a
  wit _ hw := witShape_of_ready hV hr hw
  C_disj C hC := C_disj_of_phys (hV.validP.src_phys 0) C hC

end ShapeOfReady

/-! ## Part 6: The enclosed last-scale runner

On titles numbered so that the joint blocks are intervals of the stock's order, we run the layout
stage `runEncDebitLayV2`. An early outcome is returned as it is. A hand-off goes to the decision
table of `OracleEncBotAuditV2` on the stock's numbering, which has the shape it needs by Part 5
(`runSorted`). The runner of `OracleDenseMaster` numbers the titles by `π_blk blk` first, and
renames the return back (`runBot`). -/

section Runner

open OracleEncBotLayV2 OracleDensePrelimV2

/-- The constant of the runner. -/
noncomputable def C_w_bot : ℝ := max (max C_w_enc_lay_v2 C_w_enc_aud_v2) (128 ^ 4)

lemma C_w_bot_pos : 0 < C_w_bot :=
  lt_of_lt_of_le C_w_enc_lay_v2_pos (le_trans (le_max_left _ _) (le_max_left _ _))

variable {n K k : ℕ}

/-- **The last-scale call on titles numbered in the stock's order**: the layout stage, then the
decision table on the stock's numbering. -/
noncomputable def runSorted (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runEncDebitLayV2 inp).bind fun res =>
    match res with
    | .inl out => .pure out
    | .inr r =>
        (runEncBotAuditV2 (relabelTitlesInp (stockOrder k).symm inp)
          (relabelEncL (stockOrder k).symm r.L)).map (relabelTitlesOut (stockOrder k).symm)

/-- **The last-scale call**: number the titles by `π_blk blk`, run `runSorted`, and rename the
return back. -/
noncomputable def runBot {β : Type} [DecidableEq β] (blk : Fin k → β)
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runSorted (relabelTitlesInp (π_blk blk) inp)).map (relabelTitlesOut (π_blk blk))

/-- **Specification on sorted titles.** If the joint blocks are intervals of the stock's order,
every run asks at most the level budget and returns a verified outcome with the extended invariant
and at most `divSlotCap K j` held slots in an account. -/
theorem runSorted_spec {C_w : ℝ} (hCw : C_w_bot ≤ C_w) (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    {β : Type} [DecidableEq β] (blk : Fin k → β)
    (hc : ContigBlk (blk ∘ (stockOrder k).symm)) (hB : (Finset.univ.image blk).card ≤ Bmax K) :
    SpecDep V (OracleDenseMaster.MasterPost C_w V inp blk) (runSorted inp) := by
  have hC1 : C_w_enc_lay_v2 ≤ C_w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCw
  have hC2 : C_w_enc_aud_v2 ≤ C_w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCw
  have hst := OracleEncBotAuditV2.specDep_and_leaves
    (runEncDebitLayV2_spec hC1 V j₀ inp hinp hj hj₀ hpub) (runEncDebitLayV2_ready_shape inp)
  unfold runSorted
  refine hst.bind fun res q₁ ⟨⟨hq₁, hpost⟩, hshape⟩ => ?_
  have hq₁0 : (0 : ℝ) ≤ q₁ := Nat.cast_nonneg _
  cases res with
  | inl out =>
      obtain ⟨hsem, hexit, hfrag⟩ := hpost
      refine .pure ⟨⟨?_, hsem⟩, hfrag blk (OracleDenseF1Complete.grantsPW_outGrants hsem) hc hB,
        OracleEncBotComplete.exitShape_le_divSlotCap hexit K inp.j⟩
      push_cast
      linarith
  | inr r =>
      have hV : r.Valid C_w V inp := hpost
      refine (runEncBotAuditV2_complete_spec4 hC2 V j₀ inp hj hj₀ hinp r.L hV.validP
        (stockLayoutShape4_of_ready hV (hshape r rfl)) blk hc hB
        (hV.leaves.mono fun _ h => h.1) (hV.leaves.mono fun _ h hpw => h.2 blk hpw hc hB)).mono
        fun out q₂ ⟨hq₂, hsem, hE, hfrag⟩ => ⟨⟨?_, hsem⟩, hfrag, hE⟩
      push_cast
      linarith

/-- **The complete enclosed last-scale runner** (Lemma C.5 at `j = H + 1`), with the extended
fragmentation invariant of Appendix H.1 for the block map it is given. -/
noncomputable def encBotCompleteRunner : OracleDenseMaster.EncBotCompleteRunner where
  C_w_bot := C_w_bot
  C_w_bot_pos := C_w_bot_pos
  run := fun blk inp => runBot blk inp
  spec := by
    intro C_w hCw n K k V j₀ inp hinp hj hj₀ hpub _hcs β _ blk hB
    exact (runSorted_spec hCw V j₀ (relabelTitlesInp (π_blk blk) inp) (valid_relabel hinp) hj
      hj₀ (activePublicNotRetained_relabel_iff.mpr hpub) (blk ∘ π_blk blk) (contigBlk_π_blk blk)
      (by rw [card_image_comp_equiv]; exact hB)).map fun out q h =>
        OracleDenseMaster.masterPost_relabel (π_blk blk) h

end Runner

end LeanCubic.UpperBound.OracleEncBotRunnerV2
