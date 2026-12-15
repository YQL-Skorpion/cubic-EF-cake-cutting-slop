import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# Oracle bridge: logical atoms, phase charging, and the entrance shortfall tightener

This module connects the trial toolkit (`TrialToolkit.lean`) to the interfaces of the outer
protocol driver (`ProtocolDriver.lean`).

1. **Logical-atom lifting** (`numLogicalAtoms_liftStepFn_le`): lifting step functions from a
   unit-interval chart `C_unit` onto `TK.restrictChart bank C_unit` creates at most
   `max 1 C_unit.segs.length` logical atoms, independently of `bank.segs.length`, with the
   `(1000 (k + 2))^{C_atom}` corollaries for refunds and measured families.
2. **Charging bridge** (`phaseLeafEvent_of_trialProgressEvent`, `PhaseProgressChain.trans`,
   `SubproblemProgressTree.exists_phaseProgressChain`): chargeable trial progress events read on
   the phase embeddings are `PhaseLeafEvent`s, and a subproblem progress tree rooted at level `j`
   yields a `PhaseProgressChain` charged at least `w_j`.
3. **Prefix grants and the tightener** (`prependOutcome_semValid`, `prependOutcome_valid`,
   `tightenEntranceShortfall_spec`, `tightenThenTrial_spec`): trial outcomes on the bank left after
   prefix grants map back to outcomes on the whole bank, and a `12 |G|`-query protocol tightens the
   entrance shortfall from `tauParam k = (1000 k)^{-12}` to
   `tau_0_tol TK.T_trial k = (1000 k)^{-35}` or returns a measured division.
-/

namespace LeanCubic.UpperBound.OracleBridge

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open scoped BigOperators

/-! ## Part 1: Logical atoms of lifted step functions -/

/-- A family of step functions on `B` that factors through a monotone block map
`blk : Fin B.segs.length → Fin n` has at most `max 1 n` logical atoms. -/
theorem numLogicalAtoms_le_of_blocks {m n : ℕ} (B : Chart) (f : Fin m → StepFn B)
    (blk : Fin B.segs.length → Fin n)
    (hmono : ∀ i j : Fin B.segs.length, i ≤ j → blk i ≤ blk j)
    (hfac : ∀ (c : Fin m) (i j : Fin B.segs.length), blk i = blk j → f c i = f c j) :
    numLogicalAtoms B f ≤ max 1 n := by
  unfold numLogicalAtoms
  set S := Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
    ∃ b : Fin m, f b ⟨i.1, by omega⟩ ≠ f b ⟨i.1 + 1, by omega⟩ with hS
  have hstep : ∀ i ∈ S, blk ⟨i.1, by omega⟩ < blk ⟨i.1 + 1, by omega⟩ := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    obtain ⟨c, hc⟩ := hi.2
    refine lt_of_le_of_ne (hmono _ _ (Fin.mk_le_mk.mpr (Nat.le_succ _))) ?_
    intro heq
    exact hc (hfac c _ _ heq)
  have hcard : S.card ≤ (Finset.Ico 1 n).card := by
    refine Finset.card_le_card_of_injOn
      (fun i : Fin (B.segs.length - 1) => (blk ⟨i.1 + 1, by omega⟩).1) ?_ ?_
    · intro i hi
      have h := hstep i hi
      simp only [Finset.coe_Ico, Set.mem_Ico]
      refine ⟨?_, (blk _).2⟩
      have : (blk ⟨i.1, by omega⟩).1 < (blk ⟨i.1 + 1, by omega⟩).1 := h
      omega
    · intro i hi i' hi' heq
      simp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : i.1 = i'.1 => hne (Fin.ext h)) with hlt | hlt
      · have h1 : blk ⟨i.1 + 1, by omega⟩ ≤ blk ⟨i'.1, by omega⟩ :=
          hmono _ _ (Fin.mk_le_mk.mpr hlt)
        have h2 := hstep i' hi'
        have h3 : (blk ⟨i.1 + 1, by omega⟩).1 < (blk ⟨i'.1 + 1, by omega⟩).1 :=
          lt_of_le_of_lt h1 h2
        omega
      · have h1 : blk ⟨i'.1 + 1, by omega⟩ ≤ blk ⟨i.1, by omega⟩ :=
          hmono _ _ (Fin.mk_le_mk.mpr hlt)
        have h2 := hstep i hi
        have h3 : (blk ⟨i'.1 + 1, by omega⟩).1 < (blk ⟨i.1 + 1, by omega⟩).1 :=
          lt_of_le_of_lt h1 h2
        omega
  rw [Nat.card_Ico] at hcard
  omega

/-- Block indices of `TK.liftStepWeights bank segs`: entry `r` repeated
`(bank.restrict (segs.get r)).segs.length` times. -/
noncomputable def liftBlockIdx (bank : Chart) : (segs : List ChartSeg) → List (Fin segs.length)
  | [] => []
  | s :: ss =>
      List.replicate (bank.restrict s).segs.length (⟨0, Nat.zero_lt_succ _⟩ : Fin (ss.length + 1)) ++
        (liftBlockIdx bank ss).map Fin.succ

lemma liftStepWeights_eq_map (bank : Chart) :
    ∀ (segs : List ChartSeg) (g : Fin segs.length → ℝ),
      TK.liftStepWeights bank segs g = (liftBlockIdx bank segs).map g
  | [], _ => rfl
  | s :: ss, g => by
      simp only [TK.liftStepWeights, liftBlockIdx, List.map_append, List.map_replicate, List.map_map]
      rw [liftStepWeights_eq_map bank ss]
      rfl

lemma liftBlockIdx_length (bank : Chart) (segs : List ChartSeg) :
    (liftBlockIdx bank segs).length = (segs.flatMap fun s => (bank.restrict s).segs).length := by
  have h := TK.liftStepWeights_length bank segs (fun _ => 0)
  rw [liftStepWeights_eq_map, List.length_map] at h
  exact h

lemma liftBlockIdx_sorted (bank : Chart) :
    ∀ segs : List ChartSeg, (liftBlockIdx bank segs).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | s :: ss => by
      simp only [liftBlockIdx]
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · rw [List.pairwise_map]
        exact (liftBlockIdx_sorted bank ss).imp fun h => Fin.succ_le_succ_iff.mpr h
      · intro a ha b _
        rw [List.eq_of_mem_replicate ha]
        exact Fin.zero_le _

/-- The block map of `restrictChart bank C`. -/
noncomputable def liftBlock (bank C : Chart) (idx : Fin (TK.restrictChart bank C).segs.length) :
    Fin C.segs.length :=
  (liftBlockIdx bank C.segs)[idx.1]'(by
    rw [liftBlockIdx_length]
    exact idx.2)

lemma liftStepFn_eq_liftBlock (bank C : Chart) (g : StepFn C)
    (idx : Fin (TK.restrictChart bank C).segs.length) :
    TK.liftStepFn bank C g idx = g (liftBlock bank C idx) := by
  show (TK.liftStepWeights bank C.segs g)[idx.1]'(by
      rw [TK.liftStepWeights_length]; exact idx.2) =
    g ((liftBlockIdx bank C.segs)[idx.1]'(by rw [liftBlockIdx_length]; exact idx.2))
  rw [List.getElem_of_eq (liftStepWeights_eq_map bank C.segs g), List.getElem_map]

lemma liftBlock_mono (bank C : Chart) (i j : Fin (TK.restrictChart bank C).segs.length)
    (hij : i ≤ j) : liftBlock bank C i ≤ liftBlock bank C j := by
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · unfold liftBlock
    exact (List.pairwise_iff_getElem.mp (liftBlockIdx_sorted bank C.segs)) i.1 j.1 _ _ h

/-- **Logical-atom lifting** (`C_atom` bridge): lifting any family of unit-interval step functions
on `C_unit` onto `restrictChart bank C_unit` creates at most `max 1 C_unit.segs.length` logical
atoms, independently of `bank.segs.length`. -/
theorem numLogicalAtoms_liftStepFn_le {m : ℕ} (bank C_unit : Chart)
    (f : Fin m → StepFn C_unit) :
    numLogicalAtoms (TK.restrictChart bank C_unit)
      (fun c => TK.liftStepFn bank C_unit (f c)) ≤
      max 1 C_unit.segs.length := by
  refine numLogicalAtoms_le_of_blocks _ _ (liftBlock bank C_unit) (liftBlock_mono bank C_unit) ?_
  intro c i j hij
  simp only [liftStepFn_eq_liftBlock, hij]

/-- Lifting commutes with prepending a step function at index `0`. -/
lemma consStepFn_liftStepFn {k : ℕ} (bank C : Chart) (Q : StepFn C) (refund : Fin k → StepFn C) :
    consStepFn (TK.liftStepFn bank C Q) (fun b => TK.liftStepFn bank C (refund b)) =
      fun c => TK.liftStepFn bank C (consStepFn Q refund c) := by
  funext c
  refine Fin.cases ?_ (fun b => ?_) c <;> rfl

/-- Lifted refunds stay within the polynomial atom bound `(1000 (k + 2))^{C_atom}` whenever the
unit-interval chart has at most that many segments. -/
theorem numLogicalAtoms_liftStepFn_refund_le {k C_atom : ℕ} (bank C_unit : Chart)
    (refund : Fin k → StepFn C_unit)
    (hC : C_unit.segs.length ≤ (1000 * (k + 2)) ^ C_atom) :
    numLogicalAtoms (TK.restrictChart bank C_unit)
      (fun b => TK.liftStepFn bank C_unit (refund b)) ≤
      (1000 * (k + 2)) ^ C_atom :=
  (numLogicalAtoms_liftStepFn_le bank C_unit refund).trans
    (max_le (one_le_atomBound k C_atom) hC)

/-- Lifted measured-division families `consStepFn (lift Q) (lift ∘ refund)` stay within the
polynomial atom bound `(1000 (k + 2))^{C_atom}`. -/
theorem numLogicalAtoms_consStepFn_liftStepFn_le {k C_atom : ℕ} (bank C_unit : Chart)
    (Q : StepFn C_unit) (refund : Fin k → StepFn C_unit)
    (hC : C_unit.segs.length ≤ (1000 * (k + 2)) ^ C_atom) :
    numLogicalAtoms (TK.restrictChart bank C_unit)
      (consStepFn (TK.liftStepFn bank C_unit Q)
        (fun b => TK.liftStepFn bank C_unit (refund b))) ≤
      (1000 * (k + 2)) ^ C_atom := by
  rw [consStepFn_liftStepFn]
  exact (numLogicalAtoms_liftStepFn_le bank C_unit (consStepFn Q refund)).trans
    (max_le (one_le_atomBound k C_atom) hC)

/-- The `C_atom = 10` specializations used by the trial oracle. -/
theorem numLogicalAtoms_liftStepFn_refund_le_ten {k : ℕ} (bank C_unit : Chart)
    (refund : Fin k → StepFn C_unit)
    (hC : C_unit.segs.length ≤ (1000 * (k + 2)) ^ 10) :
    numLogicalAtoms (TK.restrictChart bank C_unit)
      (fun b => TK.liftStepFn bank C_unit (refund b)) ≤ (1000 * (k + 2)) ^ 10 :=
  numLogicalAtoms_liftStepFn_refund_le bank C_unit refund hC

theorem numLogicalAtoms_consStepFn_liftStepFn_le_ten {k : ℕ} (bank C_unit : Chart)
    (Q : StepFn C_unit) (refund : Fin k → StepFn C_unit)
    (hC : C_unit.segs.length ≤ (1000 * (k + 2)) ^ 10) :
    numLogicalAtoms (TK.restrictChart bank C_unit)
      (consStepFn (TK.liftStepFn bank C_unit Q)
        (fun b => TK.liftStepFn bank C_unit (refund b))) ≤ (1000 * (k + 2)) ^ 10 :=
  numLogicalAtoms_consStepFn_liftStepFn_le bank C_unit Q refund hC


/-! ## Part 2: `TrialProgressTree`-style charging bridge into `PhaseProgressChain` -/

section ProgressBridge

/-- Trial progress events that are charged through a `PhaseLeafEvent` at their own level, namely
every event except `.divOrComp` (charged by the division or completion itself) and `.certDrop`
(whose certificate potential must be read on the subproblem graphs, see
`SubproblemProgressTree.certLeaf`). -/
def TrialEventChargeable {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title] {K H j₀ : ℕ} :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title}, TrialProgressEvent K H j₀ j G G' → Prop
  | _, _, _, .divOrComp _ => False
  | _, _, _, .certDrop .. => False
  | _, _, _, _ => True

lemma d_heavy_min_eq_levelCutoff {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    d_heavy K (min j (GlobalComplexity.levelsH K)) = levelCutoff K j := by
  unfold levelCutoff
  split_ifs with h
  · rw [min_eq_left h]; rfl
  · rw [min_eq_right (by omega)]; rfl

lemma d_heavy_min_one_eq_cutoffD (K : ℕ) :
    d_heavy K (min 1 (GlobalComplexity.levelsH K)) = GlobalComplexity.cutoffD K 1 := by
  rw [min_eq_left (show 1 ≤ GlobalComplexity.levelsH K from le_max_left 1 _)]
  rfl

private lemma verifiedHeavyDeg_eq {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (d : ℕ) (i : Buyer) :
    VerifiedReturns.heavyDeg G d i = GlobalComplexity.heavyDeg G d i := by
  unfold VerifiedReturns.heavyDeg GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  congr 1
  ext l
  simp [BipOpenGraph.mem_neighbors]

private lemma isRetainedAt_iff_isRetainedComp' {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (K j d : ℕ) (v : Buyer ⊕ Title) :
    VerifiedReturns.IsRetainedAt G d (100 * (K : ℝ) / (T_scale j : ℝ)) v ↔
      GlobalComplexity.IsRetainedComp G d (100 * K / GlobalComplexity.scaleT j) v := by
  unfold VerifiedReturns.IsRetainedAt GlobalComplexity.IsRetainedComp
  have hT_pos : 0 < T_scale j := T_scale_pos j
  have hTr_pos : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_eq : GlobalComplexity.scaleT j = T_scale j := rfl
  have hG_eq : VerifiedReturns.heavyGraph G d = GlobalComplexity.heavyGraph G d := rfl
  constructor
  · rintro ⟨i, hr, hlt⟩
    rw [hG_eq] at hr
    rw [verifiedHeavyDeg_eq, div_lt_iff₀ hTr_pos] at hlt
    have hnat : 100 * K < GlobalComplexity.heavyDeg G d i * T_scale j := by
      exact_mod_cast hlt
    exact ⟨i, hr, hT_eq ▸ (Nat.div_lt_iff_lt_mul hT_pos).mpr hnat⟩
  · rintro ⟨i, hr, hlt⟩
    refine ⟨i, hG_eq.symm ▸ hr, ?_⟩
    rw [verifiedHeavyDeg_eq, div_lt_iff₀ hTr_pos]
    rw [hT_eq, Nat.div_lt_iff_lt_mul hT_pos] at hlt
    exact_mod_cast hlt

/-- A change of the heavy structure along a deletion step is a single-step level stop. -/
lemma isLevelStopStep_of_heavyStructure_ne {K j : ℕ} {E₁ E₂ : BipOpenGraph (Fin K) (Fin K)}
    (hsub : E₂.edges ⊆ E₁.edges)
    (hne : VerifiedReturns.heavyStructure E₂ (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ)) ≠
      VerifiedReturns.heavyStructure E₁ (d_heavy K j) (100 * (K : ℝ) / (T_scale j : ℝ))) :
    IsLevelStopStep K j E₁ E₂ := by
  classical
  unfold IsLevelStopStep
  dsimp only
  let d := d_heavy K j
  let θ_r : ℝ := 100 * (K : ℝ) / (T_scale j : ℝ)
  let hs1 := VerifiedReturns.heavyStructure E₂ d θ_r
  let hs0 := VerifiedReturns.heavyStructure E₁ d θ_r
  have hd : GlobalComplexity.cutoffD K j = d := rfl
  rw [hd]
  by_cases h1 : hs1.heavy ≠ hs0.heavy
  · left
    have hsub_h : hs1.heavy ⊆ hs0.heavy := by
      intro l hl
      simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
        Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact le_trans hl (GlobalComplexity.titleDeg_le_of_subset hsub l)
    have hnot : ¬ hs0.heavy ⊆ hs1.heavy := fun h => h1 (Finset.Subset.antisymm hsub_h h)
    rw [Finset.not_subset] at hnot
    obtain ⟨l, hl0, hl1⟩ := hnot
    simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
      Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl0 hl1
    exact ⟨l, hl0, hl1⟩
  · push Not at h1
    by_cases h2 : hs1.comp ≠ hs0.comp
    · right; right; left
      have hnot_all : ∃ u v : Fin K ⊕ Fin K, (v ∈ hs1.comp u) ≠ (v ∈ hs0.comp u) := by
        by_contra hall
        push Not at hall
        apply h2
        funext u
        exact Set.ext fun v => eq_iff_iff.mp (hall u v)
      obtain ⟨u, v, huv⟩ := hnot_all
      have himp : (GlobalComplexity.heavyGraph E₂ d).Reachable u v →
          (GlobalComplexity.heavyGraph E₁ d).Reachable u v :=
        fun hr => hr.mono (GlobalComplexity.heavyGraph_mono hsub d)
      have h0 : (GlobalComplexity.heavyGraph E₁ d).Reachable u v := by
        by_contra hn0
        have hn1 : ¬ (GlobalComplexity.heavyGraph E₂ d).Reachable u v :=
          fun hr => hn0 (himp hr)
        apply huv
        change ((GlobalComplexity.heavyGraph E₂ d).Reachable u v) =
          ((GlobalComplexity.heavyGraph E₁ d).Reachable u v)
        simp [hn1, hn0]
      have hn1 : ¬ (GlobalComplexity.heavyGraph E₂ d).Reachable u v := by
        intro hr1
        apply huv
        change ((GlobalComplexity.heavyGraph E₂ d).Reachable u v) =
          ((GlobalComplexity.heavyGraph E₁ d).Reachable u v)
        simp [hr1, h0]
      exact ⟨u, v, h0, hn1⟩
    · push Not at h2
      have h_ext : ∀ (a b : VerifiedReturns.HeavyStructure (Fin K) (Fin K)),
          a.heavy = b.heavy → a.comp = b.comp → a.retained = b.retained → a = b := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e1 e2 e3
        simp only at e1 e2 e3
        subst e1 e2 e3
        rfl
      have h3 : hs1.retained ≠ hs0.retained := fun h3 => hne (h_ext hs1 hs0 h1 h2 h3)
      right; right; right; left
      have hnot_all : ∃ v : Fin K ⊕ Fin K, (v ∈ hs1.retained) ≠ (v ∈ hs0.retained) := by
        by_contra hall
        push Not at hall
        apply h3
        exact Set.ext fun v => eq_iff_iff.mp (hall v)
      obtain ⟨v, hv⟩ := hnot_all
      have hiff1 := isRetainedAt_iff_isRetainedComp' E₂ K j d v
      have hiff0 := isRetainedAt_iff_isRetainedComp' E₁ K j d v
      have himp : GlobalComplexity.IsRetainedComp E₂ d
            (100 * K / GlobalComplexity.scaleT j) v →
          GlobalComplexity.IsRetainedComp E₁ d
            (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        by_contra hn0
        exact GlobalComplexity.not_isRetainedComp_of_subset hsub hn0 hr1
      have h0 : GlobalComplexity.IsRetainedComp E₁ d
          (100 * K / GlobalComplexity.scaleT j) v := by
        by_contra hn0
        have hn1 : ¬ GlobalComplexity.IsRetainedComp E₂ d
            (100 * K / GlobalComplexity.scaleT j) v := fun hr1 => hn0 (himp hr1)
        apply hv
        change VerifiedReturns.IsRetainedAt E₂ d θ_r v =
          VerifiedReturns.IsRetainedAt E₁ d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      have hn1 : ¬ GlobalComplexity.IsRetainedComp E₂ d
          (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        apply hv
        change VerifiedReturns.IsRetainedAt E₂ d θ_r v =
          VerifiedReturns.IsRetainedAt E₁ d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      exact ⟨v, h0, hn1⟩

private lemma phaseLeafEvent_of_event_aux {K k j₀ j : ℕ} (inPB inPT : Fin k ↪ Fin K)
    {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)} {E₁ E₂ : BipOpenGraph (Fin K) (Fin K)}
    (ev : TrialProgressEvent K (GlobalComplexity.levelsH K) j₀ j E₁ E₂)
    (hev : TrialEventChargeable ev)
    (h₁ : E₁ = embedToPhase inPB inPT G₁) (h₂ : E₂ = embedToPhase inPB inPT G₂) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inPB inPT G₁ G₂ j := by
  cases ev with
  | divOrComp _ => exact (hev : False).elim
  | ordinaryBatch j _ _ S hj1 hjH1 _ hS hcard helig =>
      subst h₁ h₂
      by_cases hj : j = 1
      · subst hj
        refine .ordinaryBatch1 S hS ?_
        rw [← d_heavy_min_one_eq_cutoffD]
        exact hcard
      · refine .ordinaryBatchDense S (by omega) hjH1 hS ?_ ?_
        · rw [← d_heavy_min_eq_levelCutoff hjH1]
          exact hcard
        · rcases helig with h | ⟨_, h⟩ | h
          · exact absurd h hj
          · exact Or.inl h
          · exact Or.inr h
  | certDrop => exact (hev : False).elim
  | privatePrice j _ _ S hj1 hjH1 _ hS hheavy hwt =>
      subst h₁ h₂
      refine .privatePrice S hj1 hjH1 hS (fun e he => ?_) hwt.le
      rw [← d_heavy_min_eq_levelCutoff hjH1]
      exact hheavy e he
  | localStop j _ _ hj1 hjH hssub hev' =>
      subst h₁ h₂
      refine .levelStop hj1 (by omega) ?_
      rcases hev' with hcross | hne | hdeg
      · unfold IsLevelStopStep
        dsimp only
        right; right; right; right
        exact ⟨hcross.2, hcross.1⟩
      · exact isLevelStopStep_of_heavyStructure_ne hssub.1 hne
      · unfold IsLevelStopStep
        dsimp only
        right; left
        exact hdeg
  | cumLossStop j _ _ hj1 hjH _ hloss =>
      subst h₁ h₂
      exact .cumLossStop hj1 (by omega) hloss
  | sparseHalving _ _ l _ hpos hhalf =>
      subst h₁ h₂
      exact .degreeHalving l hpos hhalf
  | sparseLargeBatch _ _ S hsub hS he0 hlarge =>
      subst h₁ h₂
      refine .sparseLargeBatch he0 ?_
      have hcard : S.card ≤ (embedToPhase inPB inPT G₁).numEdges -
          (embedToPhase inPB inPT G₂).numEdges := by
        unfold BipOpenGraph.numEdges
        rw [← Finset.card_sdiff_of_subset hsub]
        exact Finset.card_le_card hS
      have hle : (embedToPhase inPB inPT G₂).numEdges ≤ (embedToPhase inPB inPT G₁).numEdges :=
        Finset.card_le_card hsub
      have hcard_r : (S.card : ℝ) ≤ ((embedToPhase inPB inPT G₁).numEdges : ℝ) -
          ((embedToPhase inPB inPT G₂).numEdges : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast hcard
      exact hlarge.trans hcard_r
  | sparseSmallBatch _ _ S _ _ _ h1 hcontract =>
      subst h₁ h₂
      exact .sparseSmallBatch h1 hcontract

/-- **Leaf bridge**: every chargeable trial progress event (all but `.divOrComp` and `.certDrop`)
at level `j`, read on the phase embeddings of `(G₁, G₂)`, is a `PhaseLeafEvent` at level `j`. -/
theorem phaseLeafEvent_of_trialProgressEvent {K k j₀ j : ℕ} (inPB inPT : Fin k ↪ Fin K)
    {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)}
    (ev : TrialProgressEvent K (GlobalComplexity.levelsH K) j₀ j
      (embedToPhase inPB inPT G₁) (embedToPhase inPB inPT G₂))
    (hev : TrialEventChargeable ev) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inPB inPT G₁ G₂ j :=
  phaseLeafEvent_of_event_aux inPB inPT ev hev rfl rfl

/-- **Certificate-drop leaf bridge**: a factor-`K^{1/2}` drop of the certificate potential of the
subproblem graphs, ending at a graph with a perfect matching, is a level-`1` `PhaseLeafEvent`. -/
theorem phaseLeafEvent_certDrop {K k : ℕ} (inPB inPT : Fin k ↪ Fin K) (hK : 1 ≤ K)
    {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)}
    (hmatch : G₂.perfectMatchings.Nonempty)
    (hdrop : certPotential K G₂ ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * certPotential K G₁) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inPB inPT G₁ G₂ 1 := by
  refine .certDrop (one_le_certPotential hK G₂ hmatch) ?_
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hpow : (K : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ := by
    rw [Real.rpow_neg hKpos.le, Real.sqrt_eq_rpow]
  rw [hpow] at hdrop
  calc Real.sqrt (K : ℝ) * certPotential K G₂
      ≤ Real.sqrt (K : ℝ) * ((Real.sqrt (K : ℝ))⁻¹ * certPotential K G₁) :=
        mul_le_mul_of_nonneg_left hdrop hsq_pos.le
    _ = certPotential K G₁ := by
        rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]

/-- **Concatenation of phase progress chains**: charges add up. -/
theorem PhaseProgressChain.trans {C_w c_ord c_sp : ℝ} {K u : ℕ} {inPB inPT : Fin u ↪ Fin K}
    {G₁ G₂ G₃ : BipOpenGraph (Fin u) (Fin u)} {c₁ c₂ : ℝ}
    (h₁ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₂ c₁)
    (h₂ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₂ G₃ c₂) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₃ (c₁ + c₂) := by
  induction h₁ with
  | refl G =>
      rw [zero_add]
      exact h₂
  | step hsub hev _ ih =>
      rw [add_assoc]
      exact .step hsub hev (ih h₂)

/-- Chains along a `Fin`-indexed sequence of graphs, each charged at least `w`, concatenate into a
chain charged at least `N * w`. -/
theorem phaseProgressChain_of_fin_steps {C_w c_ord c_sp : ℝ} {K u : ℕ}
    {inPB inPT : Fin u ↪ Fin K} {N : ℕ} (Gs : Fin (N + 1) → BipOpenGraph (Fin u) (Fin u))
    (w : ℝ)
    (h : ∀ p : Fin N, ∃ c : ℝ, w ≤ c ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs p.castSucc) (Gs p.succ) c) :
    ∃ c : ℝ, (N : ℝ) * w ≤ c ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs 0) (Gs (Fin.last N)) c := by
  have hpre : ∀ m (hm : m ≤ N), ∃ c : ℝ, (m : ℝ) * w ≤ c ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs 0) (Gs ⟨m, by omega⟩) c := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨0, by simp, .refl _⟩
    | succ m ih =>
        intro hm
        obtain ⟨c, hc, hchain⟩ := ih (by omega)
        obtain ⟨c', hc', hchain'⟩ := h ⟨m, by omega⟩
        refine ⟨c + c', ?_, PhaseProgressChain.trans hchain hchain'⟩
        push_cast
        linarith
  exact hpre N le_rfl

/-- Retained-list charge tree of a subproblem trial on `Fin k`, read in the phase frame `Fin K`
through `embedToPhase inPB inPT`. Leaves are chargeable trial progress events on the embedded
graphs (`.leaf`), or certificate drops read on the subproblem graphs themselves (`.certLeaf`);
`.divOrComp` is excluded. A `.full` node lists `128^3` sequential children at level `j + 1`. -/
inductive SubproblemProgressTree {K k : ℕ} (inPB inPT : Fin k ↪ Fin K) (j₀ : ℕ) :
    ℕ → BipOpenGraph (Fin k) (Fin k) → BipOpenGraph (Fin k) (Fin k) → Type
  | leaf {j : ℕ} {G G' : BipOpenGraph (Fin k) (Fin k)}
      (ev : TrialProgressEvent K (GlobalComplexity.levelsH K) j₀ j
        (embedToPhase inPB inPT G) (embedToPhase inPB inPT G'))
      (hev : TrialEventChargeable ev) :
      SubproblemProgressTree inPB inPT j₀ j G G'
  | certLeaf {j : ℕ} {G G' : BipOpenGraph (Fin k) (Fin k)}
      (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K)
      (hssub : G'.edges ⊂ G.edges)
      (hmatch : G'.perfectMatchings.Nonempty)
      (hdrop : certPotential K G' ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * certPotential K G) :
      SubproblemProgressTree inPB inPT j₀ j G G'
  | full {j : ℕ} (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K)
      (Gs : Fin (128 ^ 3 + 1) → BipOpenGraph (Fin k) (Fin k))
      (children : ∀ p : Fin (128 ^ 3),
        SubproblemProgressTree inPB inPT j₀ (j + 1) (Gs p.castSucc) (Gs p.succ)) :
      SubproblemProgressTree inPB inPT j₀ j (Gs 0) (Gs (Fin.last (128 ^ 3)))

/-- **Full charging bridge**: a subproblem progress tree rooted at level `j ≥ 1` yields a
`PhaseProgressChain` from `G` to `G'` whose total charge is at least `w_j = trialW C_w K j`. -/
theorem SubproblemProgressTree.exists_phaseProgressChain {K k j₀ : ℕ}
    {inPB inPT : Fin k ↪ Fin K} {C_w : ℝ} (hCw : 0 ≤ C_w)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) :
    ∀ {j : ℕ} {G G' : BipOpenGraph (Fin k) (Fin k)}
      (_T : SubproblemProgressTree inPB inPT j₀ j G G'), 1 ≤ j →
      ∃ totalCharge : ℝ, GlobalComplexity.trialW C_w K j ≤ totalCharge ∧
        PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G' totalCharge
  | j, G, G', .leaf ev hev, _ => by
      have hsub : G'.edges ⊆ G.edges := Finset.map_subset_map.mp ev.edges_subset
      refine ⟨GlobalComplexity.trialW C_w K j + 0, by simp, ?_⟩
      exact .step hsub (phaseLeafEvent_of_trialProgressEvent inPB inPT ev hev) (.refl G')
  | j, G, G', .certLeaf _ _ hssub hmatch hdrop, _ => by
      have hK1 : 1 ≤ K := le_trans (by norm_num) (le_trans (two_le_K_0_cutoff _) hK)
      refine ⟨GlobalComplexity.trialW C_w K 1 + 0, ?_, ?_⟩
      · rw [add_zero]
        exact GlobalComplexity.trialW_le_trialW_one hCw K j
      · exact .step hssub.1 (phaseLeafEvent_certDrop inPB inPT hK1 hmatch hdrop) (.refl G')
  | j, _, _, .full hj1 _ Gs children, _ => by
      have ih : ∀ p : Fin (128 ^ 3), ∃ c : ℝ, GlobalComplexity.trialW C_w K (j + 1) ≤ c ∧
          PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT
            (Gs p.castSucc) (Gs p.succ) c :=
        fun p => SubproblemProgressTree.exists_phaseProgressChain hCw hK (children p) (by omega)
      obtain ⟨c, hc, hchain⟩ := phaseProgressChain_of_fin_steps Gs _ ih
      refine ⟨c, ?_, hchain⟩
      calc GlobalComplexity.trialW C_w K j
          = ((128 ^ 3 : ℕ) : ℝ) * GlobalComplexity.trialW C_w K (j + 1) := by
            rw [GlobalComplexity.trialW_succ C_w K hj1]
            push_cast
            field_simp
            norm_num
        _ ≤ c := hc

end ProgressBridge

/-! ## Part 3a: Splitting `TrialOutcome.Valid` and prepending prefix grants -/

section Prepend

/-- The semantic invariants of `TrialOutcome.Valid` (everything except the two query-charging
conjuncts), which do not depend on the phase frame or on the query count. -/
def TrialOutcome.SemValid (c_r c_gap C_ref C_atom : ℕ) {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) : TrialOutcome k → Prop
  | .completion grants M_fin =>
      (∀ b : Fin k, (grants b).Valid) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) = bank.toSet ∧
      G.IsPerfectMatching M_fin ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + (V (buyers a)).val (grants b).toSet ≤
          scores a (M_fin a) + (V (buyers a)).val (grants (M_fin a)).toSet)
  | .continuation grants tail tailVals G' newScores M' =>
      (∀ b : Fin k, (grants b).Valid) ∧
      tail.Valid ∧
      (∀ a : Fin k, 0 < (V (buyers a)).val tail.toSet) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (grants b).toSet tail.toSet) ∧
      (⋃ b : Fin k, (grants b).toSet) ∪ tail.toSet = bank.toSet ∧
      (∀ a : Fin k, tailVals a =
        tail.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G'.edges →
        newScores a b = scores a b + (V (buyers a)).val (grants b).toSet) ∧
      G'.edges ⊆ G.edges ∧
      G'.numEdges < G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a : Fin k, G'.rowShortfall newScores M' a ≤
        tauParam k * (V (buyers a)).val tail.toSet) ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
        12 * (V (buyers a)).val tail.toSet <
          (scores a (M' a) + (V (buyers a)).val (grants (M' a)).toSet) -
            (scores a b + (V (buyers a)).val (grants b).toSet))
  | .division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
      (∀ b : Fin k, (preGrants b).Valid) ∧
      remBank.Valid ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (preGrants b₁).toSet (preGrants b₂).toSet) ∧
      (∀ b : Fin k, Disjoint (preGrants b).toSet remBank.toSet) ∧
      (⋃ b : Fin k, (preGrants b).toSet) ∪ remBank.toSet = bank.toSet ∧
      (∀ a : Fin k, remBankVals a =
        remBank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      (∀ a b : Fin k, (a, b) ∈ G_div.edges →
        preScores a b = scores a b + (V (buyers a)).val (preGrants b).toSet) ∧
      G_div.edges ⊆ G.edges ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
        ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
          (V (buyers a)).val remBank.toSet ≤
            (scores a w + (V (buyers a)).val (preGrants w).toSet) -
              (scores a b + (V (buyers a)).val (preGrants b).toSet)) ∧
      (∀ b r, 0 ≤ refund b r) ∧
      (1000 * (k : ℝ)) ^ (-(c_r : ℤ)) ≤ w_star ∧
      (∀ r, w_star ≤ 1 - ∑ b : Fin k, refund b r) ∧
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund b r ≠ 0)).card ≤
        2 * H_levels k + C_ref ∧
      G_div.IsPerfectMatching M_acct ∧
      (∀ a : Fin k,
        G_div.rowShortfall
          (fun a' b' => preScores a' b' + stepIntegral remBank (refund b') (V (buyers a')))
          M_acct a ≤
          tauParam k *
            stepIntegral remBank (fun r => 1 - ∑ b : Fin k, refund b r) (V (buyers a))) ∧
      ev.Valid c_gap C_atom refund G_div (fun a => V (buyers a))

/-- The two query-charging conjuncts of `TrialOutcome.Valid`. -/
def TrialOutcome.QueryValid (C_star C_w c_ord c_sp : ℝ) (q_small : ℕ) {K k : ℕ}
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) : TrialOutcome k → ℕ → Prop
  | .completion _ _, m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)
  | .continuation _ _ _ G' _ _, m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K →
        ∃ totalCharge : ℝ,
          (m : ℝ) ≤ totalCharge ∧
          PhaseProgressChain C_w c_ord c_sp inPB inPT G G' totalCharge)
  | .division .., m =>
      (K < K_0_cutoff C_star → m ≤ q_small) ∧
      (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1)

/-- `TrialOutcome.Valid` is exactly its semantic part plus its query-charging part. -/
theorem TrialOutcome.valid_iff (C_star C_w c_ord c_sp : ℝ) (q_small c_r c_gap C_ref C_atom : ℕ)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (o : TrialOutcome k) (m : ℕ) :
    o.Valid C_star C_w c_ord c_sp q_small c_r c_gap C_ref C_atom V buyers inPB inPT G bank
        scores m ↔
      TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G bank scores o ∧
        TrialOutcome.QueryValid C_star C_w c_ord c_sp q_small inPB inPT G o m := by
  cases o <;>
    simp only [TrialOutcome.Valid, TrialOutcome.SemValid, TrialOutcome.QueryValid, and_assoc]

/-- Query validity of a completion or division only needs the query count `m` to fit the small
budget below the cutoff and the level-`1` trial weight above it. -/
theorem TrialOutcome.queryValid_of_le (C_star C_w c_ord c_sp : ℝ) (q_small : ℕ) {K k : ℕ}
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (o : TrialOutcome k)
    (ho : ∀ G' newScores, ∀ (M' : Fin k ≃ Fin k) grants tail tailVals,
      o ≠ .continuation grants tail tailVals G' newScores M')
    {m : ℕ} (hsmall : K < K_0_cutoff C_star → m ≤ q_small)
    (hlarge : K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1) :
    TrialOutcome.QueryValid C_star C_w c_ord c_sp q_small inPB inPT G o m := by
  cases o with
  | completion => exact ⟨hsmall, hlarge⟩
  | continuation grants tail tailVals G' newScores M' =>
      exact absurd rfl (ho G' newScores M' grants tail tailVals)
  | division => exact ⟨hsmall, hlarge⟩

/-! ### Prepending prefix grants to charts inside `[x₀, 1]` -/

/-- Prepend the prefix chart `P` (lying left of `x₀`) to the chart `C`, clipped to `[x₀, 1]`. -/
noncomputable def prependChart (x₀ : ℝ) (P C : Chart) : Chart :=
  ⟨P.segs ++ (C.restrict ⟨x₀, 1, true⟩).segs⟩

lemma restrict_seg_bounds {W : Chart} {box u : ChartSeg} (hu : u ∈ (W.restrict box).segs) :
    box.a ≤ u.a ∧ u.b ≤ box.b ∧ (u.b = box.b → u.rc = true → box.rc = true) := by
  rcases List.mem_filterMap.mp hu with ⟨s, _, hopt⟩
  rcases (ChartSeg.interOpt_some_iff.mp hopt) with ⟨_, rfl⟩
  refine ⟨le_max_right _ _, min_le_right _ _, ?_⟩
  intro heq hrc
  dsimp only at heq hrc
  unfold ChartSeg.interRC at hrc
  rw [heq] at hrc
  simp only [lt_self_iff_false, ↓reduceIte, Bool.and_eq_true] at hrc
  exact hrc.2

lemma restrict_precedes_right {W : Chart} {box s u : ChartSeg}
    (hp : ChartSeg.Precedes s box) (hu : u ∈ (W.restrict box).segs) :
    ChartSeg.Precedes s u :=
  hp.mono_right (restrict_seg_bounds hu).1

lemma restrict_precedes_left {W : Chart} {box s u : ChartSeg}
    (hp : ChartSeg.Precedes box s) (hu : u ∈ (W.restrict box).segs) :
    ChartSeg.Precedes u s :=
  hp.mono_left (restrict_seg_bounds hu).2.1 (restrict_seg_bounds hu).2.2

lemma lt_of_mem_of_precedes {s : ChartSeg} {x₀ y : ℝ} (hp : ChartSeg.Precedes s ⟨x₀, 1, true⟩)
    (hy : y ∈ s.toSet) : y < x₀ := by
  rcases hp with hlt | ⟨heq, hrc⟩
  · exact lt_of_le_of_lt (ChartSeg.mem_toSet_bounds hy).2 hlt
  · have := ChartSeg.mem_toSet_lt_of_rc_false hrc hy
    rw [heq] at this
    exact this

lemma toSet_subset_Iio_of_precedes {P : Chart} {x₀ : ℝ}
    (hP : ∀ s ∈ P.segs, ChartSeg.Precedes s ⟨x₀, 1, true⟩) : P.toSet ⊆ Set.Iio x₀ := by
  intro y hy
  simp only [Chart.toSet, Set.mem_iUnion] at hy
  obtain ⟨s, hs, hys⟩ := hy
  exact lt_of_mem_of_precedes (hP s hs) hys

lemma prependChart_valid {x₀ : ℝ} {P C : Chart} (hP : P.Valid)
    (hleft : ∀ s ∈ P.segs, ChartSeg.Precedes s ⟨x₀, 1, true⟩) (hC : C.Valid) :
    (prependChart x₀ P C).Valid :=
  Chart.Valid.append hP (C.restrict_valid hC _)
    (fun s hs _ hu => restrict_precedes_right (hleft s hs) hu)

lemma prependChart_toSet {x₀ : ℝ} {P C : Chart} (hC : C.toSet ⊆ Set.Icc x₀ 1) :
    (prependChart x₀ P C).toSet = P.toSet ∪ C.toSet := by
  unfold prependChart
  rw [Chart.toSet_append]
  change P.toSet ∪ (C.restrict ⟨x₀, 1, true⟩).toSet = P.toSet ∪ C.toSet
  rw [Chart.restrict_toSet]
  have hbox : (⟨x₀, 1, true⟩ : ChartSeg).toSet = Set.Icc x₀ 1 := by simp [ChartSeg.toSet]
  rw [hbox, Set.inter_eq_left.mpr hC]

/-- Hypotheses of the prefix-grant prepending lemma: `bank` is split at `x₀` into prefix grants
`preGrants₀ b` left of `x₀` and the remaining bank `remBank₀ ⊆ [x₀, 1]`, and `scores₀` records the
prefix grants on every open edge. -/
structure PrefixSplit {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (scores : Fin k → Fin k → ℝ) (x₀ : ℝ)
    (preGrants₀ : Fin k → Chart) (remBank₀ : Chart) (scores₀ : Fin k → Fin k → ℝ) : Prop where
  pre_valid : ∀ b, (preGrants₀ b).Valid
  pre_left : ∀ b, ∀ s ∈ (preGrants₀ b).segs, ChartSeg.Precedes s ⟨x₀, 1, true⟩
  pre_disjoint : Pairwise fun b₁ b₂ : Fin k => Disjoint (preGrants₀ b₁).toSet (preGrants₀ b₂).toSet
  rem_valid : remBank₀.Valid
  rem_right : remBank₀.toSet ⊆ Set.Icc x₀ 1
  cover : (⋃ b : Fin k, (preGrants₀ b).toSet) ∪ remBank₀.toSet = bank.toSet
  scores_eq : ∀ a b : Fin k, (a, b) ∈ G.edges →
    scores₀ a b = scores a b + (V (buyers a)).val (preGrants₀ b).toSet

/-- Prepend the prefix grants `preGrants₀` to the grants (or pre-grants) of a trial outcome on the
remaining bank. This map is `V`-free. -/
noncomputable def prependOutcome {k : ℕ} (x₀ : ℝ) (preGrants₀ : Fin k → Chart) :
    TrialOutcome k → TrialOutcome k
  | .completion grants M_fin =>
      .completion (fun b => prependChart x₀ (preGrants₀ b) (grants b)) M_fin
  | .continuation grants tail tailVals G' newScores M' =>
      .continuation (fun b => prependChart x₀ (preGrants₀ b) (grants b)) tail tailVals G'
        newScores M'
  | .division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
      .division (fun b => prependChart x₀ (preGrants₀ b) (preGrants b)) remBank remBankVals
        preScores G_div M_acct refund w_star ev

/-- The partition facts behind the prepending lemma. -/
lemma PrefixSplit.prepend_facts {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {scores : Fin k → Fin k → ℝ} {x₀ : ℝ}
    {preGrants₀ : Fin k → Chart} {remBank₀ : Chart} {scores₀ : Fin k → Fin k → ℝ}
    (hS : PrefixSplit V buyers G bank scores x₀ preGrants₀ remBank₀ scores₀)
    {g : Fin k → Chart} {R : Set ℝ}
    (hg_valid : ∀ b, (g b).Valid)
    (hg_disj : Pairwise fun b₁ b₂ : Fin k => Disjoint (g b₁).toSet (g b₂).toSet)
    (hcov : (⋃ b : Fin k, (g b).toSet) ∪ R = remBank₀.toSet) :
    (∀ b, (prependChart x₀ (preGrants₀ b) (g b)).Valid) ∧
    (Pairwise fun b₁ b₂ : Fin k => Disjoint (prependChart x₀ (preGrants₀ b₁) (g b₁)).toSet
      (prependChart x₀ (preGrants₀ b₂) (g b₂)).toSet) ∧
    (∀ b, Disjoint (preGrants₀ b).toSet R) ∧
    (⋃ b : Fin k, (prependChart x₀ (preGrants₀ b) (g b)).toSet) ∪ R = bank.toSet ∧
    (∀ (v : CakeValuation) b, v.val (prependChart x₀ (preGrants₀ b) (g b)).toSet =
      v.val (preGrants₀ b).toSet + v.val (g b).toSet) := by
  have hg_sub : ∀ b, (g b).toSet ⊆ Set.Icc x₀ 1 := fun b =>
    (Set.subset_iUnion (fun b => (g b).toSet) b |>.trans Set.subset_union_left |>.trans
      hcov.subset).trans hS.rem_right
  have hR_sub : R ⊆ Set.Icc x₀ 1 :=
    (Set.subset_union_right.trans hcov.subset).trans hS.rem_right
  have hpre_left : ∀ b, (preGrants₀ b).toSet ⊆ Set.Iio x₀ := fun b =>
    toSet_subset_Iio_of_precedes (hS.pre_left b)
  have hdisj_LR : ∀ {A B : Set ℝ}, A ⊆ Set.Iio x₀ → B ⊆ Set.Icc x₀ 1 → Disjoint A B := by
    intro A B hA hB
    rw [Set.disjoint_left]
    intro y hyA hyB
    exact absurd (hB hyB).1 (not_le.mpr (hA hyA))
  have htoSet : ∀ b, (prependChart x₀ (preGrants₀ b) (g b)).toSet =
      (preGrants₀ b).toSet ∪ (g b).toSet := fun b => prependChart_toSet (hg_sub b)
  refine ⟨fun b => prependChart_valid (hS.pre_valid b) (hS.pre_left b) (hg_valid b), ?_,
    fun b => hdisj_LR (hpre_left b) hR_sub, ?_, ?_⟩
  · intro b₁ b₂ hne
    rw [htoSet, htoSet]
    refine Disjoint.union_left (Disjoint.union_right (hS.pre_disjoint hne) ?_)
      (Disjoint.union_right ?_ (hg_disj hne))
    · exact hdisj_LR (hpre_left b₁) (hg_sub b₂)
    · exact (hdisj_LR (hpre_left b₂) (hg_sub b₁)).symm
  · simp_rw [htoSet]
    rw [Set.iUnion_union_distrib, Set.union_assoc, hcov, hS.cover]
  · intro v b
    rw [htoSet]
    exact v.val_union_disjoint (hdisj_LR (hpre_left b) (hg_sub b)) (Chart.measurableSet_toSet _)

/-- **Prefix-grant prepending lemma**: prepending the prefix grants maps every outcome that is
semantically valid on `(G, remBank₀, scores₀)` to one that is semantically valid on
`(G, bank, scores)`. -/
theorem prependOutcome_semValid {c_r c_gap C_ref C_atom n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores : Fin k → Fin k → ℝ} {x₀ : ℝ} {preGrants₀ : Fin k → Chart} {remBank₀ : Chart}
    {scores₀ : Fin k → Fin k → ℝ}
    (hS : PrefixSplit V buyers G bank scores x₀ preGrants₀ remBank₀ scores₀)
    {o : TrialOutcome k}
    (ho : TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G remBank₀ scores₀ o) :
    TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G bank scores
      (prependOutcome x₀ preGrants₀ o) := by
  have key : ∀ (g : Fin k → Chart) (hval : ∀ (v : CakeValuation) b,
      v.val (prependChart x₀ (preGrants₀ b) (g b)).toSet =
        v.val (preGrants₀ b).toSet + v.val (g b).toSet) (a b : Fin k), (a, b) ∈ G.edges →
      scores a b + (V (buyers a)).val (prependChart x₀ (preGrants₀ b) (g b)).toSet =
        scores₀ a b + (V (buyers a)).val (g b).toSet := by
    intro g hval a b hab
    rw [hval, hS.scores_eq a b hab]
    ring
  cases o with
  | completion grants M_fin =>
      obtain ⟨hv, hd, hu, hM, hfav⟩ := ho
      obtain ⟨hv', hd', -, hu', hval⟩ := hS.prepend_facts (R := ∅) hv hd
        (by rw [Set.union_empty, hu])
      rw [Set.union_empty] at hu'
      refine ⟨hv', hd', hu', hM, fun a b hab => ?_⟩
      rw [key grants hval a b hab, key grants hval a (M_fin a) (hM a)]
      exact hfav a b hab
  | continuation grants tail tailVals G' newScores M' =>
      obtain ⟨hv, htail, hpos, hd, hdt, hu, htv, hns, hsub, hlt, hM', hshort, hgap⟩ := ho
      obtain ⟨hv', hd', hpt, hu', hval⟩ := hS.prepend_facts hv hd hu
      refine ⟨hv', htail, hpos, hd', fun b => ?_, hu', htv, fun a b hab => ?_, hsub, hlt, hM',
        hshort, fun a b hab hnot => ?_⟩
      · have hdt' : Disjoint (preGrants₀ b).toSet tail.toSet := hpt b
        rw [prependChart_toSet]
        · exact Disjoint.union_left hdt' (hdt b)
        · intro y hy
          have : y ∈ remBank₀.toSet := by
            rw [← hu]
            exact Or.inl (Set.mem_iUnion.mpr ⟨b, hy⟩)
          exact hS.rem_right this
      · rw [hns a b hab, ← key grants hval a b (hsub hab)]
      · rw [key grants hval a b hab, key grants hval a (M' a) (hsub (hM' a))]
        exact hgap a b hab hnot
  | division preGrants remBank remBankVals preScores G_div M_acct refund w_star ev =>
      obtain ⟨hv, hrem, hd, hdr, hu, hrv, hps, hsub, hout, hrefund, hwstar, hw, hcard, hM,
        hshort, hev⟩ := ho
      obtain ⟨hv', hd', hpt, hu', hval⟩ := hS.prepend_facts hv hd hu
      refine ⟨hv', hrem, hd', fun b => ?_, hu', hrv, fun a b hab => ?_, hsub,
        fun a b hab hnot => ?_, hrefund, hwstar, hw, hcard, hM, hshort, hev⟩
      · rw [prependChart_toSet]
        · exact Disjoint.union_left (hpt b) (hdr b)
        · intro y hy
          have : y ∈ remBank₀.toSet := by
            rw [← hu]
            exact Or.inl (Set.mem_iUnion.mpr ⟨b, hy⟩)
          exact hS.rem_right this
      · rw [hps a b hab, ← key preGrants hval a b (hsub hab)]
      · obtain ⟨w, hw', hle⟩ := hout a b hab hnot
        refine ⟨w, hw', ?_⟩
        rw [key preGrants hval a b hab, key preGrants hval a w (hsub hw')]
        exact hle

/-- Prepending never changes the query-charging part. -/
theorem prependOutcome_queryValid_iff {C_star C_w c_ord c_sp : ℝ} {q_small K k : ℕ}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} (x₀ : ℝ)
    (preGrants₀ : Fin k → Chart) (o : TrialOutcome k) (m : ℕ) :
    TrialOutcome.QueryValid C_star C_w c_ord c_sp q_small inPB inPT G
        (prependOutcome x₀ preGrants₀ o) m ↔
      TrialOutcome.QueryValid C_star C_w c_ord c_sp q_small inPB inPT G o m := by
  cases o <;> rfl

/-- **Prefix-grant prepending, full validity**: an outcome valid on `(G, remBank₀, scores₀)` after
`m₁` queries maps to an outcome valid on `(G, bank, scores)` after `m₀ + m₁` queries, as soon as
the query-charging part is met for the total count `m₀ + m₁`. -/
theorem prependOutcome_valid {C_star C_w c_ord c_sp : ℝ} {q_small c_r c_gap C_ref C_atom : ℕ}
    {n K k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores : Fin k → Fin k → ℝ} {x₀ : ℝ} {preGrants₀ : Fin k → Chart} {remBank₀ : Chart}
    {scores₀ : Fin k → Fin k → ℝ}
    (hS : PrefixSplit V buyers G bank scores x₀ preGrants₀ remBank₀ scores₀)
    {o : TrialOutcome k} {m₀ m₁ : ℕ}
    (ho : o.Valid C_star C_w c_ord c_sp q_small c_r c_gap C_ref C_atom V buyers inPB inPT G
      remBank₀ scores₀ m₁)
    (hq : TrialOutcome.QueryValid C_star C_w c_ord c_sp q_small inPB inPT G o (m₀ + m₁)) :
    (prependOutcome x₀ preGrants₀ o).Valid C_star C_w c_ord c_sp q_small c_r c_gap C_ref C_atom
      V buyers inPB inPT G bank scores (m₀ + m₁) := by
  rw [TrialOutcome.valid_iff] at ho ⊢
  exact ⟨prependOutcome_semValid hS ho.1, (prependOutcome_queryValid_iff x₀ preGrants₀ o _).mpr hq⟩

end Prepend

/-! ## Part 3b: Building blocks of the entrance shortfall tightener -/

section TightenTools

open scoped Classical

/-- Map rule for `RWTree.Spec`. -/
lemma spec_map' {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q : ℕ} {t : RWTree n α} {f : α → β}
    (ht : RWTree.Spec V postA q t) (hf : ∀ x, postA x → postB (f x)) :
    RWTree.Spec V postB q (t.map f) := by
  have h := ht.bind (q₂ := 0) (postB := postB) (fun x hx => .pure (hf x hx))
  simpa [RWTree.map] using h

/-- Non-dependent `RWTree.Spec` rule for `seqFinDep`: `m` subroutines of at most `q` queries each
use at most `m * q` queries. -/
theorem seqFinDep_spec {n m : ℕ} {V : Fin n → CakeValuation} {α : Type} {P : Fin m → α → Prop}
    {q : ℕ} {ts : Fin m → RWTree n α} (h : ∀ c, RWTree.Spec V (P c) q (ts c)) :
    RWTree.Spec V (fun xs : Fin m → α => ∀ c, P c (xs c)) (m * q)
      (seqFinDep (α := fun _ => α) ts) := by
  refine (seqFinDep_specDep (post := fun c x q' => P c x ∧ q' ≤ q)
    (fun c => SpecDep.of_spec (h c))).to_spec ?_
  rintro xs Q ⟨qs, rfl, hqs⟩
  refine ⟨fun c => (hqs c).1, ?_⟩
  calc ∑ c : Fin m, qs c ≤ ∑ _c : Fin m, q := Finset.sum_le_sum fun c _ => (hqs c).2
    _ = m * q := by simp

/-! ### Measure facts on a bank -/

lemma val_inter_Icc_eq_Ico (v : CakeValuation) (S : Set ℝ) (a b : ℝ) :
    v.val (S ∩ Set.Icc a b) = v.val (S ∩ Set.Ico a b) := by
  apply le_antisymm
  · calc v.val (S ∩ Set.Icc a b) ≤ v.val (S ∩ Set.Ico a b ∪ {b}) := by
          apply v.val_mono
          rintro y ⟨hyS, hy1, hy2⟩
          rcases lt_or_eq_of_le hy2 with h | h
          · exact Or.inl ⟨hyS, hy1, h⟩
          · exact Or.inr h
      _ ≤ v.val (S ∩ Set.Ico a b) + v.val {b} := MeasureTheory.measureReal_union_le _ _
      _ = v.val (S ∩ Set.Ico a b) := by rw [v.val_singleton, add_zero]
  · exact v.val_mono (Set.inter_subset_inter_right S Set.Ico_subset_Icc_self)

lemma val_inter_Ico_add (v : CakeValuation) {S : Set ℝ} (hS : MeasurableSet S) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    v.val (S ∩ Set.Ico a c) = v.val (S ∩ Set.Ico a b) + v.val (S ∩ Set.Ico b c) := by
  rw [← Set.Ico_union_Ico_eq_Ico hab hbc, Set.inter_union_distrib_left]
  exact v.val_union_disjoint
    (Set.Ico_disjoint_Ico_same.mono Set.inter_subset_right Set.inter_subset_right)
    (hS.inter measurableSet_Ico)

lemma bank_split_toSet {bank : Chart} (hbank : bank.Valid) {x₀ : ℝ} (hx0 : 0 ≤ x₀)
    (hx1 : x₀ ≤ 1) :
    bank.toSet ∩ Set.Ico 0 x₀ ∪ bank.toSet ∩ Set.Icc x₀ 1 = bank.toSet := by
  rw [← Set.inter_union_distrib_left, Set.Ico_union_Icc_eq_Icc hx0 hx1]
  exact Set.inter_eq_left.mpr hbank.subset_cake

lemma val_bank_split (v : CakeValuation) {bank : Chart} (hbank : bank.Valid) {x₀ : ℝ}
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) :
    v.val bank.toSet = v.val (bank.toSet ∩ Set.Ico 0 x₀) + v.val (bank.toSet ∩ Set.Icc x₀ 1) := by
  conv_lhs => rw [← bank_split_toSet hbank hx0 hx1]
  refine v.val_union_disjoint ?_ ((Chart.measurableSet_toSet bank).inter measurableSet_Icc)
  rw [Set.disjoint_left]
  rintro y ⟨_, hy⟩ ⟨_, hy'⟩
  exact absurd hy'.1 (not_le.mpr hy.2)

lemma restrict_Ico_toSet (bank : Chart) (a b : ℝ) :
    (bank.restrict ⟨a, b, false⟩).toSet = bank.toSet ∩ Set.Ico a b := by
  rw [Chart.restrict_toSet]
  simp [ChartSeg.toSet]

lemma restrict_Icc_toSet (bank : Chart) (a b : ℝ) :
    (bank.restrict ⟨a, b, true⟩).toSet = bank.toSet ∩ Set.Icc a b := by
  rw [Chart.restrict_toSet]
  simp [ChartSeg.toSet]

/-- Rows whose every open rival trails the matched title by at most `t ≥ 0` have shortfall at most
`t`. -/
lemma rowShortfall_le_of_forall {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {i : Buyer} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ t) :
    G.rowShortfall A M i ≤ t := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun l hl => h l (G.mem_neighbors.mp hl)
  · exact ht

/-! ### Sequential cuts in the reference buyer's measure -/

/-- Sequential cut points `ys 0 = 0 ≤ ys 1 ≤ … ≤ ys m ≤ x₀` (and `ys b = x₀` for `b > m`) in
buyer `i`'s measure restricted to `bank`, with `bank ∩ [ys b, ys (b + 1))` worth `g b`. -/
noncomputable def seqCuts {n : ℕ} (bank : Chart) (i : Fin n) (wvals : List ℝ) (x₀ : ℝ)
    (g : ℕ → ℝ) : ℕ → RWTree n (ℕ → ℝ)
  | 0 => .pure fun b => if b = 0 then 0 else x₀
  | m + 1 => (seqCuts bank i wvals x₀ g m).bind fun ys =>
      (TK.cutChartIntervalPoint bank (ys m) i wvals (g m)).map fun z b =>
        if b ≤ m then ys b else if b = m + 1 then min z x₀ else x₀

/-- Invariant of `seqCuts` after `m` cuts. -/
def SeqCutsInv (v : CakeValuation) (bank : Chart) (x₀ : ℝ) (g : ℕ → ℝ) (m : ℕ)
    (ys : ℕ → ℝ) : Prop :=
  ys 0 = 0 ∧ (∀ b, ys b ≤ ys (b + 1)) ∧ (∀ b, ys b ≤ x₀) ∧ (∀ b, m < b → ys b = x₀) ∧
    ∀ b ≤ m, v.val (bank.toSet ∩ Set.Ico 0 (ys b)) = ∑ j ∈ Finset.range b, g j

theorem seqCuts_spec {n : ℕ} (V : Fin n → CakeValuation) {bank : Chart} (i : Fin n)
    {wvals : List ℝ} {x₀ : ℝ} {g : ℕ → ℝ} (hbank : bank.Valid)
    (hw : wvals = bank.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) (hg : ∀ j, 0 ≤ g j) :
    ∀ m, ∑ j ∈ Finset.range m, g j ≤ (V i).val (bank.toSet ∩ Set.Ico 0 x₀) →
      RWTree.Spec V (SeqCutsInv (V i) bank x₀ g m) (3 * m) (seqCuts bank i wvals x₀ g m)
  | 0, _ => by
      refine .pure ⟨by simp, fun b => ?_, fun b => ?_, fun b hb => ?_, fun b hb => ?_⟩
      · by_cases hb : b = 0
        · simp [hb, hx0]
        · simp [hb]
      · by_cases hb : b = 0
        · simp [hb, hx0]
        · simp [hb]
      · simp [show b ≠ 0 by omega]
      · obtain rfl : b = 0 := by omega
        simp
  | m + 1, hsum => by
      have hBm : MeasurableSet bank.toSet := Chart.measurableSet_toSet bank
      have hsum' : ∑ j ∈ Finset.range m, g j ≤ (V i).val (bank.toSet ∩ Set.Ico 0 x₀) := by
        rw [Finset.sum_range_succ] at hsum
        linarith [hg m]
      rw [show 3 * (m + 1) = 3 * m + 3 by ring]
      refine (seqCuts_spec V i hbank hw hx0 hx1 hg m hsum').bind fun ys hys => ?_
      obtain ⟨h0, hstep, hle, hfar, hF⟩ := hys
      have hmono : Monotone ys := monotone_nat_of_le_succ hstep
      have hy0 : 0 ≤ ys m := h0 ▸ hmono (Nat.zero_le m)
      have hyx : ys m ≤ x₀ := hle m
      have hFm := hF m le_rfl
      have hsplit := val_inter_Ico_add (V i) hBm hy0 hyx
      rw [Finset.sum_range_succ] at hsum
      have hrest : g m ≤ (V i).val (bank.toSet ∩ Set.Ico (ys m) x₀) := by
        have : (V i).val (bank.toSet ∩ Set.Ico 0 (ys m)) = ∑ j ∈ Finset.range m, g j := hFm
        linarith
      have ht1 : g m ≤ (TK.restrictValuation (V i) bank).val (Set.Icc (ys m) 1) := by
        rw [TK.restrictValuation_val (V i) bank measurableSet_Icc]
        refine hrest.trans ((V i).val_mono (Set.inter_subset_inter_right _ ?_))
        intro y hy
        exact ⟨hy.1, hy.2.le.trans hx1⟩
      refine spec_map' (TK.cutChartIntervalPoint_spec V bank (ys m) i wvals (g m) hbank hy0
        (hyx.trans hx1) hw (hg m) ht1) ?_
      rintro z ⟨hyz, _, hzval⟩
      rw [TK.restrictValuation_val (V i) bank measurableSet_Icc, val_inter_Icc_eq_Ico] at hzval
      have hz' : ys m ≤ min z x₀ := le_min hyz hyx
      have hnew : (V i).val (bank.toSet ∩ Set.Ico (ys m) (min z x₀)) = g m := by
        by_cases hzx : z ≤ x₀
        · rw [min_eq_left hzx]
          exact hzval
        · have hxz : x₀ < z := not_le.mp hzx
          rw [min_eq_right hxz.le]
          refine le_antisymm ?_ hrest
          rw [← hzval]
          exact (V i).val_mono (Set.inter_subset_inter_right _
            (Set.Ico_subset_Ico le_rfl hxz.le))
      refine ⟨by simp [h0], fun b => ?_, fun b => ?_, fun b hb => ?_, fun b hb => ?_⟩
      · dsimp only
        split_ifs <;>
          first
          | exact hstep b
          | (obtain rfl : b = m := by omega
             exact hz')
          | exact min_le_right _ _
          | exact le_rfl
          | (exfalso; omega)
      · dsimp only
        split_ifs
        · exact hle b
        · exact min_le_right _ _
        · exact le_rfl
      · dsimp only
        simp only [show ¬ (b ≤ m) by omega, show ¬ (b = m + 1) by omega, ↓reduceIte]
      · dsimp only
        by_cases hbm : b ≤ m
        · simp only [hbm, ↓reduceIte]
          exact hF b hbm
        · obtain rfl : b = m + 1 := by omega
          simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
          rw [val_inter_Ico_add (V i) hBm hy0 hz', hFm, hnew, Finset.sum_range_succ]

lemma iUnion_Ico_telescope (ys : ℕ → ℝ) (hmono : Monotone ys) :
    ∀ m, (⋃ b ∈ Finset.range m, Set.Ico (ys b) (ys (b + 1))) = Set.Ico (ys 0) (ys m)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, iUnion_Ico_telescope ys hmono m,
        Set.union_comm, Set.Ico_union_Ico_eq_Ico (hmono (Nat.zero_le m)) (hmono (Nat.le_succ m))]

lemma iUnion_fin_eq_biUnion_range {α : Type*} (k : ℕ) (f : ℕ → Set α) :
    (⋃ b : Fin k, f b.1) = ⋃ b ∈ Finset.range k, f b := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b.1, b.2, hb⟩
  · rintro ⟨b, hb, hy⟩
    exact ⟨⟨b, hb⟩, hy⟩

/-! ### Three-block charts and the measured division they carry -/

lemma hitsOpenSeg_eq_zero_of_ge {x : ℝ} :
    ∀ {segs : List ChartSeg}, (∀ s ∈ segs, s.b ≤ x) → hitsOpenSeg x segs = 0
  | [], _ => rfl
  | s :: ss, h => by
      have hnot : ¬ (s.a < x ∧ x < s.b) := fun hh =>
        absurd (h s List.mem_cons_self) (not_le.mpr hh.2)
      simp only [hitsOpenSeg, hnot, ↓reduceIte, zero_add]
      exact hitsOpenSeg_eq_zero_of_ge fun s' hs' => h s' (List.mem_cons_of_mem _ hs')

/-- The bank re-cut at `lo ≤ hi` into the three blocks `[0, lo)`, `[lo, hi)` and `[hi, 1]`. -/
noncomputable def threeBlock (bank : Chart) (lo hi : ℝ) : Chart :=
  ⟨(bank.restrict ⟨0, lo, false⟩).segs ++ (bank.restrict ⟨lo, hi, false⟩).segs ++
    (bank.restrict ⟨hi, 1, true⟩).segs⟩

lemma threeBlock_valid {bank : Chart} (hbank : bank.Valid) {lo hi : ℝ} (hlh : lo ≤ hi) :
    (threeBlock bank lo hi).Valid := by
  have h12 : ChartSeg.Precedes ⟨0, lo, false⟩ ⟨lo, hi, false⟩ := Or.inr ⟨rfl, rfl⟩
  have h23 : ChartSeg.Precedes ⟨lo, hi, false⟩ ⟨hi, 1, true⟩ := Or.inr ⟨rfl, rfl⟩
  have h13 : ChartSeg.Precedes ⟨0, lo, false⟩ ⟨hi, 1, true⟩ := by
    rcases eq_or_lt_of_le hlh with h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl h
  unfold threeBlock
  refine Chart.Valid.append (Chart.Valid.append (bank.restrict_valid hbank _)
    (bank.restrict_valid hbank _) (TK.restrict_precedes_of_precedes bank h12))
    (bank.restrict_valid hbank _) ?_
  intro s hs u hu
  rcases List.mem_append.mp hs with hs | hs
  · exact TK.restrict_precedes_of_precedes bank h13 s hs u hu
  · exact TK.restrict_precedes_of_precedes bank h23 s hs u hu

lemma threeBlock_toSet {bank : Chart} (hbank : bank.Valid) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hlh : lo ≤ hi) (hhi : hi ≤ 1) :
    (threeBlock bank lo hi).toSet = bank.toSet := by
  unfold threeBlock
  rw [Chart.toSet_append, Chart.toSet_append]
  change (bank.restrict _).toSet ∪ (bank.restrict _).toSet ∪ (bank.restrict _).toSet = _
  rw [restrict_Ico_toSet, restrict_Ico_toSet, restrict_Icc_toSet,
    ← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
    Set.Ico_union_Ico_eq_Ico hlo hlh, Set.Ico_union_Icc_eq_Icc (hlo.trans hlh) hhi]
  exact Set.inter_eq_left.mpr hbank.subset_cake

/-- Evaluate the three blocks of `threeBlock bank lo hi` for buyer `j` in at most `4` queries. -/
noncomputable def evalThreeBlock {n : ℕ} (bank : Chart) (lo hi : ℝ) (j : Fin n)
    (wvals : List ℝ) : RWTree n (List ℝ) :=
  (evalRestrictSegs j ⟨0, lo, false⟩ bank.segs wvals).bind fun l₁ =>
    (evalRestrictSegs j ⟨lo, hi, false⟩ bank.segs wvals).bind fun l₂ =>
      (evalRestrictSegs j ⟨hi, 1, true⟩ bank.segs wvals).map fun l₃ => l₁ ++ l₂ ++ l₃

theorem evalThreeBlock_spec {n : ℕ} (V : Fin n → CakeValuation) {bank : Chart}
    (hbank : bank.Valid) {lo hi : ℝ} (hlh : lo ≤ hi) (j : Fin n) {wvals : List ℝ}
    (hw : wvals = bank.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    RWTree.Spec V
      (fun l => l = (threeBlock bank lo hi).segs.map (fun s => (V j).val (Set.Icc s.a s.b))) 4
      (evalThreeBlock bank lo hi j wvals) := by
  have hw' : wvals = bank.segs.map (fun s => (V j).val s.toSet) := by
    rw [hw]
    exact List.map_congr_left fun s hs => (s.val_toSet (V j) (hbank.1 s hs).2.1).symm
  have hz0 : hitsOpenSeg 0 bank.segs = 0 :=
    hitsOpenSeg_eq_zero_of_le hbank.1 hbank.2 fun s hs => (hbank.1 s hs).1
  have hz1 : hitsOpenSeg 1 bank.segs = 0 :=
    hitsOpenSeg_eq_zero_of_ge fun s hs => (hbank.1 s hs).2.2
  have hlo1 : hitsOpenSeg lo bank.segs ≤ 1 := hitsOpenSeg_le_one hbank.1 hbank.2
  have hhi1 : hitsOpenSeg hi bank.segs ≤ 1 := hitsOpenSeg_le_one hbank.1 hbank.2
  have e1 := evalRestrictSegs_spec V j ⟨0, lo, false⟩ bank.segs wvals hbank hw'
  have e2 := evalRestrictSegs_spec V j ⟨lo, hi, false⟩ bank.segs wvals hbank hw'
  have e3 := evalRestrictSegs_spec V j ⟨hi, 1, true⟩ bank.segs wvals hbank hw'
  have hconv : (threeBlock bank lo hi).segs.map (fun s => (V j).val (Set.Icc s.a s.b)) =
      (threeBlock bank lo hi).segs.map (fun s => (V j).val s.toSet) :=
    List.map_congr_left fun s hs =>
      (s.val_toSet (V j) ((threeBlock_valid hbank hlh).1 s hs).2.1).symm
  unfold evalThreeBlock
  refine (e1.bind fun l₁ hl₁ => e2.bind fun l₂ hl₂ => spec_map' e3 fun l₃ hl₃ => ?_).mono_budget ?_
  · rw [hconv, hl₁, hl₂, hl₃]
    simp only [threeBlock, Chart.restrict, List.map_append]
  · dsimp only
    omega

/-- Block index (`0`, `1`, `2`) of each segment of `threeBlock bank lo hi`. -/
noncomputable def threeBlockIdx (bank : Chart) (lo hi : ℝ) : List (Fin 3) :=
  List.replicate (bank.restrict ⟨0, lo, false⟩).segs.length 0 ++
    List.replicate (bank.restrict ⟨lo, hi, false⟩).segs.length 1 ++
    List.replicate (bank.restrict ⟨hi, 1, true⟩).segs.length 2

lemma threeBlockIdx_length (bank : Chart) (lo hi : ℝ) :
    (threeBlockIdx bank lo hi).length = (threeBlock bank lo hi).segs.length := by
  simp [threeBlockIdx, threeBlock]

/-- Weight `1` on the middle block and `0` elsewhere. -/
def midWeight (c : Fin 3) : ℝ := if c = 1 then 1 else 0

lemma midWeight_mem (c : Fin 3) : 0 ≤ midWeight c ∧ midWeight c ≤ 1 := by
  unfold midWeight
  split_ifs <;> norm_num

/-- Indicator of the middle block `[lo, hi)` of `threeBlock bank lo hi`. -/
noncomputable def midIndicator (bank : Chart) (lo hi : ℝ) : StepFn (threeBlock bank lo hi) :=
  fun r => ((threeBlockIdx bank lo hi).map midWeight).get
    (r.cast (by rw [List.length_map, threeBlockIdx_length]))

/-- Block map of `threeBlock bank lo hi`. -/
noncomputable def threeBlockBlk (bank : Chart) (lo hi : ℝ)
    (r : Fin (threeBlock bank lo hi).segs.length) : Fin 3 :=
  (threeBlockIdx bank lo hi)[r.1]'(by rw [threeBlockIdx_length]; exact r.2)

lemma midIndicator_eq (bank : Chart) (lo hi : ℝ) (r : Fin (threeBlock bank lo hi).segs.length) :
    midIndicator bank lo hi r = midWeight (threeBlockBlk bank lo hi r) := by
  show ((threeBlockIdx bank lo hi).map midWeight)[r.1]'(by
      rw [List.length_map, threeBlockIdx_length]; exact r.2) = _
  rw [List.getElem_map]
  rfl

lemma threeBlockIdx_sorted (bank : Chart) (lo hi : ℝ) :
    (threeBlockIdx bank lo hi).Pairwise (· ≤ ·) := by
  unfold threeBlockIdx
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · intro a ha b hb
    rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
    decide
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · intro a ha b hb
    rw [List.eq_of_mem_replicate hb]
    rcases List.mem_append.mp ha with ha | ha <;> rw [List.eq_of_mem_replicate ha] <;> decide

lemma threeBlockBlk_mono (bank : Chart) (lo hi : ℝ)
    (i j : Fin (threeBlock bank lo hi).segs.length) (hij : i ≤ j) :
    threeBlockBlk bank lo hi i ≤ threeBlockBlk bank lo hi j := by
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · unfold threeBlockBlk
    exact (List.pairwise_iff_getElem.mp (threeBlockIdx_sorted bank lo hi)) i.1 j.1 _ _ h

/-- The measured family `consStepFn Q 0` on `threeBlock` has at most `3` logical atoms. -/
lemma numLogicalAtoms_midIndicator_le {k : ℕ} (bank : Chart) (lo hi : ℝ) :
    numLogicalAtoms (threeBlock bank lo hi)
      (consStepFn (midIndicator bank lo hi) (fun (_ : Fin k) _ => 0)) ≤ 3 := by
  have h := numLogicalAtoms_le_of_blocks (threeBlock bank lo hi)
    (consStepFn (midIndicator bank lo hi) (fun (_ : Fin k) _ => 0)) (threeBlockBlk bank lo hi)
    (threeBlockBlk_mono bank lo hi) (fun c i j hij => by
      refine Fin.cases ?_ (fun b => ?_) c
      · change midIndicator bank lo hi i = midIndicator bank lo hi j
        rw [midIndicator_eq, midIndicator_eq, hij]
      · rfl)
  simpa using h

lemma sum_zipWith_replicate (c : ℝ) :
    ∀ (n : ℕ) (xs : List ℝ), xs.length = n →
      (List.zipWith (· * ·) (List.replicate n c) xs).sum = c * xs.sum
  | 0, [], _ => by simp
  | n + 1, x :: xs, h => by
      simp only [List.replicate_succ, List.zipWith_cons_cons, List.sum_cons]
      rw [sum_zipWith_replicate c n xs (by simpa using h)]
      ring

/-- The integral of the middle-block indicator is the value of the middle block. -/
lemma stepIntegral_midIndicator (v : CakeValuation) {bank : Chart} (hbank : bank.Valid)
    (lo hi : ℝ) :
    stepIntegral (threeBlock bank lo hi) (midIndicator bank lo hi) v =
      v.val (bank.restrict ⟨lo, hi, false⟩).toSet := by
  have hlen : ((threeBlockIdx bank lo hi).map midWeight).length =
      (threeBlock bank lo hi).segs.length := by rw [List.length_map, threeBlockIdx_length]
  have h := zipWith_mul_eq_stepIntegral (threeBlock bank lo hi) _ hlen v
  change _ = stepIntegral (threeBlock bank lo hi) (midIndicator bank lo hi) v at h
  rw [← h]
  set L₁ := (bank.restrict ⟨0, lo, false⟩).segs
  set L₂ := (bank.restrict ⟨lo, hi, false⟩).segs
  set L₃ := (bank.restrict ⟨hi, 1, true⟩).segs
  have hm : (threeBlockIdx bank lo hi).map midWeight =
      List.replicate L₁.length 0 ++ List.replicate L₂.length 1 ++
        List.replicate L₃.length 0 := by
    simp only [threeBlockIdx, List.map_append, List.map_replicate, midWeight]
    rfl
  have hs : (threeBlock bank lo hi).segs.map (fun s => v.val s.toSet) =
      L₁.map (fun s => v.val s.toSet) ++ L₂.map (fun s => v.val s.toSet) ++
        L₃.map (fun s => v.val s.toSet) := by
    simp only [threeBlock, List.map_append, L₁, L₂, L₃]
  rw [hm, hs, List.zipWith_append (by simp), List.zipWith_append (by simp), List.sum_append,
    List.sum_append, sum_zipWith_replicate 0 _ _ (by simp),
    sum_zipWith_replicate 1 _ _ (by simp), sum_zipWith_replicate 0 _ _ (by simp),
    (bank.restrict_valid hbank _).val_toSet v]
  ring

/-- Audit tolerance `(1000 k)^{-40}` of the tightener. -/
noncomputable def auditTol (k : ℕ) : ℝ := ((1000 * (k : ℝ))⁻¹) ^ 40

/-- A measured division on `threeBlock bank lo hi` between buyers `i₁` and `i₂`, with empty
pre-grants, zero refunds, `w_star = 1`, and the middle-block indicator as measured statistic. -/
noncomputable def measuredDivision {k : ℕ} (c_gap : ℕ) (G : BipOpenGraph (Fin k) (Fin k))
    (M₀ : Fin k ≃ Fin k) (bank : Chart) (lo hi : ℝ) (vals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (i₁ i₂ : Fin k) : TrialOutcome k :=
  .division (fun _ => Chart.empty) (threeBlock bank lo hi) vals scores G M₀ (fun _ _ => 0) 1
    (.measured (midIndicator bank lo hi) ((1000 * (k : ℝ)) ^ (-(c_gap : ℤ))) i₁ i₂)

/-- Semantic validity of `measuredDivision`: it only needs the entrance shortfall bound on the
whole bank and a measured gap of at least `(1000 k)^{-c_gap}` on the middle block. -/
theorem measuredDivision_semValid {c_r c_gap C_ref C_atom n k : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {lo hi : ℝ} {vals : Fin k → List ℝ}
    {i₁ i₂ : Fin k} (hatom : 1 ≤ C_atom) (hbank : bank.Valid) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 1)
    (hvals : ∀ a, vals a =
      (threeBlock bank lo hi).segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a, G.rowShortfall scores M₀ a ≤ tauParam k * (V (buyers a)).val bank.toSet)
    (hgap : (1000 * (k : ℝ)) ^ (-(c_gap : ℤ)) ≤
      |(V (buyers i₁)).val (bank.restrict ⟨lo, hi, false⟩).toSet /
          (V (buyers i₁)).val bank.toSet -
        (V (buyers i₂)).val (bank.restrict ⟨lo, hi, false⟩).toSet /
          (V (buyers i₂)).val bank.toSet|) :
    TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G bank scores
      (measuredDivision c_gap G M₀ bank lo hi vals scores i₁ i₂) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i₁.elim0
  have hTB := threeBlock_valid hbank hlh
  have hTBset := threeBlock_toSet hbank hlo hlh hhi
  have hzero : ∀ v : CakeValuation, stepIntegral (threeBlock bank lo hi) (fun _ => 0) v = 0 :=
    fun v => by rw [stepIntegral_const hTB, zero_mul]
  have hone : ∀ v : CakeValuation, stepIntegral (threeBlock bank lo hi) (fun _ => 1) v =
      v.val bank.toSet := fun v => by rw [stepIntegral_const hTB, one_mul, hTBset]
  have hN : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  unfold measuredDivision
  refine ⟨fun _ => Chart.empty_valid, hTB, fun _ _ _ => by simp, fun _ => by simp,
    by simp [hTBset], hvals, fun a b _ => by simp, subset_rfl,
    fun a b hab hnot => absurd hab hnot, fun _ _ => le_rfl,
    zpow_le_one_of_nonpos₀ hN (by simp), fun _ => by simp, by simp, hM₀, fun a => ?_, ?_⟩
  · simp only [hzero, add_zero, Finset.sum_const_zero, sub_zero, hone]
    exact hshort a
  · simp only [TrialDivisionEvidence.Valid, Finset.sum_const_zero, sub_zero, one_mul, hone]
    refine ⟨hpos, fun r => ?_, le_rfl, ?_, ?_⟩
    · rw [midIndicator_eq]
      exact midWeight_mem _
    · rw [stepIntegral_midIndicator _ hbank, stepIntegral_midIndicator _ hbank]
      exact hgap
    · exact (numLogicalAtoms_midIndicator_le bank lo hi).trans
        (le_trans (by omega : 3 ≤ 1000 * (k + 2))
          (Nat.le_self_pow (by omega : C_atom ≠ 0) (1000 * (k + 2))))

end TightenTools

/-! ## Part 3c: The entrance shortfall tightener `tauParam k → tau_0_tol TK.T_trial k` -/

section Tighten

open scoped Classical

/-! ### Tolerances -/

lemma auditTol_nonneg (k : ℕ) : 0 ≤ auditTol k := by
  unfold auditTol
  positivity

private lemma invN_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < (1000 * (k : ℝ))⁻¹ ∧ (1000 * (k : ℝ))⁻¹ ≤ 1 / 1000 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

lemma auditTol_le_quarter {k : ℕ} (hk : 1 ≤ k) : auditTol k ≤ 1 / 4 := by
  obtain ⟨hx0, hx1⟩ := invN_bounds hk
  unfold auditTol
  calc ((1000 * (k : ℝ))⁻¹) ^ 40 ≤ (1000 * (k : ℝ))⁻¹ :=
        pow_le_of_le_one hx0.le (hx1.trans (by norm_num)) (by norm_num)
    _ ≤ 1 / 4 := hx1.trans (by norm_num)

lemma four_mul_auditTol_le {k : ℕ} (hk : 1 ≤ k) :
    4 * auditTol k ≤ tau_0_tol TK.T_trial k := by
  obtain ⟨hx0, hx1⟩ := invN_bounds hk
  show 4 * ((1000 * (k : ℝ))⁻¹) ^ 40 ≤ ((1000 * (k : ℝ))⁻¹) ^ 35
  set x := (1000 * (k : ℝ))⁻¹
  have h5 : x ^ 5 ≤ (1 / 1000) ^ 5 := pow_le_pow_left₀ hx0.le hx1 5
  have h45 : 4 * x ^ 5 ≤ 1 := by
    have : (4 : ℝ) * (1 / 1000) ^ 5 ≤ 1 := by norm_num
    linarith
  calc 4 * x ^ 40 = x ^ 35 * (4 * x ^ 5) := by ring
    _ ≤ x ^ 35 * 1 := mul_le_mul_of_nonneg_left h45 (by positivity)
    _ = x ^ 35 := mul_one _

lemma tau_0_tol_le_tauParam {k : ℕ} (hk : 1 ≤ k) : tau_0_tol TK.T_trial k ≤ tauParam k := by
  obtain ⟨hx0, hx1⟩ := invN_bounds hk
  show ((1000 * (k : ℝ))⁻¹) ^ 35 ≤ ((1000 * (k : ℝ)) ^ (12 : ℕ))⁻¹
  rw [← inv_pow]
  exact pow_le_pow_of_le_one hx0.le (hx1.trans (by norm_num)) (by norm_num)

lemma gap_le_auditTol {k c_gap : ℕ} (hk : 1 ≤ k) (hc : 40 ≤ c_gap) :
    (1000 * (k : ℝ)) ^ (-(c_gap : ℤ)) ≤ auditTol k := by
  obtain ⟨hx0, hx1⟩ := invN_bounds hk
  unfold auditTol
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one hx0.le (hx1.trans (by norm_num)) hc

lemma half_le_of_audit {U R ε : ℝ} (hU : 0 < U) (hε : ε ≤ 1 / 4)
    (h : |(U - R) / U - 1 / 4| ≤ ε) : U / 2 ≤ R := by
  have h2 := (abs_le.mp h).2
  have h3 : (U - R) / U ≤ 1 / 2 := by linarith
  rw [div_le_iff₀ hU] at h3
  linarith

lemma card_le_numEdges_of_perfectMatching {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {M : Fin k ≃ Fin k} (hM : G.IsPerfectMatching M) : k ≤ G.numEdges := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k))) (t := G.edges)
    (fun a => (a, M a)) (fun a _ => hM a) (fun a _ b _ hab => (Prod.ext_iff.mp hab).1)
  have h' : k ≤ G.edges.card := by simpa using h
  exact h'

/-- **Shortfall after the audited grants**: with supporting subsidies `p` of the normalized table
`A = scores / U`, grant shares `s` differing like `p`, and audited grant values within `ε U_a` of
`s U_a`, every row of `scores + val` has shortfall at most `2 ε U_a` under `M`. -/
lemma rowShortfall_tightened_le {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    {A scores : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p s U : Fin k → ℝ}
    {val : Fin k → Fin k → ℝ} {ε : ℝ}
    (hM : G.IsPerfectMatching M) (hp : G.IsSupportingSubsidy A M p)
    (hs : ∀ b b', s b - s b' = p b - p b')
    (hA : ∀ a b, scores a b = U a * A a b) (hU : ∀ a, 0 < U a)
    (haudit : ∀ a b, (a, b) ∈ G.edges → |val a b / U a - s b| ≤ ε) (hε : 0 ≤ ε) (a : Fin k) :
    G.rowShortfall (fun a b => scores a b + val a b) M a ≤ 2 * ε * U a := by
  have hUa := hU a
  refine rowShortfall_le_of_forall (by positivity) fun l hl => ?_
  show scores a l + val a l - (scores a (M a) + val a (M a)) ≤ 2 * ε * U a
  have h1 := abs_le.mp (haudit a l hl)
  have h2 := abs_le.mp (haudit a (M a) (hM a))
  have hsupp := hp.2 a l hl
  have hsl := hs l (M a)
  have key : (A a l + val a l / U a) - (A a (M a) + val a (M a) / U a) ≤ 2 * ε := by
    linarith [h1.1, h1.2, h2.1, h2.2]
  have e : scores a l + val a l - (scores a (M a) + val a (M a)) =
      U a * ((A a l + val a l / U a) - (A a (M a) + val a (M a) / U a)) := by
    rw [hA a l, hA a (M a)]
    field_simp
  rw [e]
  calc U a * ((A a l + val a l / U a) - (A a (M a) + val a (M a) / U a))
      ≤ U a * (2 * ε) := mul_le_mul_of_nonneg_left key hUa.le
    _ = 2 * ε * U a := by ring

/-! ### The protocol -/

/-- Outcome of the tightener: an early measured division, or a tightened entrance on the remaining
bank `remBank₀` after the prefix grants `preGrants₀`. -/
inductive TightenResult (k : ℕ)
  | early (o : TrialOutcome k)
  | tightened (x₀ : ℝ) (preGrants₀ : Fin k → Chart) (remBank₀ : Chart)
      (remBankVals₀ : Fin k → List ℝ) (scores₀ : Fin k → Fin k → ℝ) (M_opt : Fin k ≃ Fin k)

/-- Validity of a `TightenResult` on `(G, bank, scores)`. -/
def TightenResult.Valid (c_r c_gap C_ref C_atom : ℕ) {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) : TightenResult k → Prop
  | .early o =>
      TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G bank scores o ∧
      ∀ (G' : BipOpenGraph (Fin k) (Fin k)) newScores (M' : Fin k ≃ Fin k) grants tail tailVals,
        o ≠ .continuation grants tail tailVals G' newScores M'
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      PrefixSplit V buyers G bank scores x₀ preGrants₀ remBank₀ scores₀ ∧
      (∀ a : Fin k, remBankVals₀ a =
        remBank₀.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) ∧
      G.IsPerfectMatching M_opt ∧
      (∀ a : Fin k, 0 < (V (buyers a)).val remBank₀.toSet) ∧
      (∀ a : Fin k, G.rowShortfall scores₀ M_opt a ≤
        tau_0_tol TK.T_trial k * (V (buyers a)).val remBank₀.toSet)

/-- Scores normalized by the recorded bank values. -/
noncomputable def normTable {k : ℕ} (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) :
    Fin k → Fin k → ℝ :=
  fun a b => scores a b / (bankVals a).sum

/-- A maximum-score perfect matching of `G` on table `A` (identity if there is none). -/
noncomputable def optMatching {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (A : Fin k → Fin k → ℝ) : Fin k ≃ Fin k :=
  if h : G.perfectMatchings.Nonempty then Classical.choose (G.exists_max_matching h A)
  else Equiv.refl _

lemma optMatching_spec {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {A : Fin k → Fin k → ℝ}
    (h : G.perfectMatchings.Nonempty) :
    optMatching G A ∈ G.perfectMatchings ∧
      BipOpenGraph.matchingScore A (optMatching G A) = G.maxMatchingScore h A := by
  have hc := Classical.choose_spec (G.exists_max_matching h A)
  simp only [optMatching, h, ↓reduceDIte]
  exact hc

/-- Normalized grant shares: minimum supporting subsidies of an optimal matching plus an equal
share of the rest of the quarter. -/
noncomputable def tightShare {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) : Fin k → ℝ :=
  LastScale.slotGrant k (1 / 4)
    (G.minSubsidy (normTable bankVals scores) (optMatching G (normTable bankVals scores)))

/-- Cut targets in the reference buyer's units. -/
noncomputable def tightTargets {k : ℕ} (r₀ : Fin k) (G : BipOpenGraph (Fin k) (Fin k))
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) : ℕ → ℝ :=
  fun i => if h : i < k then tightShare G bankVals scores ⟨i, h⟩ * (bankVals r₀).sum else 0

/-- Recorded value of grant `b` for buyer `a` on an open edge. -/
noncomputable def edgeVal {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (evs : Fin G.edges.card → ℝ)
    (a b : Fin k) : ℝ :=
  if h : (a, b) ∈ G.edges then evs (G.edges.equivFin ⟨(a, b), h⟩) else 0

/-- **Entrance shortfall tightener**. Reference buyer `r₀` cuts the bank at a quarter of its value
(`x₀`); every buyer records the right part `[x₀, 1]`. If some buyer's left quarter is off by more
than `(1000 k)^{-40}`, a measured division between `r₀` and that buyer is returned. Otherwise
`r₀` cuts the left quarter into `k` grants (supporting subsidies plus an equal share) and the
open edges record their grants; a failed grant audit again returns a measured division, and
otherwise the tightened entrance on `[x₀, 1]` is returned. -/
noncomputable def tightenEntranceShortfall {n k : ℕ} (c_gap : ℕ) (r₀ : Fin k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TightenResult k) :=
  (TK.cutChartIntervalPoint bank 0 (buyers r₀) (bankVals r₀) ((bankVals r₀).sum / 4)).bind
    fun x₀ =>
  (seqFinDep (α := fun _ : Fin k => ℝ × List ℝ) fun a =>
      evalChartIntervalWithSegs bank ⟨x₀, 1, true⟩ (buyers a) (bankVals a)).bind fun rem =>
  if h₁ : ∃ a : Fin k,
      ¬ |((bankVals a).sum - (rem a).1) / (bankVals a).sum - 1 / 4| ≤ auditTol k then
    (seqFinDep (α := fun _ : Fin k => List ℝ) fun a =>
        evalThreeBlock bank 0 x₀ (buyers a) (bankVals a)).map fun vals =>
      .early (measuredDivision c_gap G M₀ bank 0 x₀ vals scores r₀ (Classical.choose h₁))
  else
    (seqCuts bank (buyers r₀) (bankVals r₀) x₀ (tightTargets r₀ G bankVals scores)
      (k - 1)).bind fun ys =>
    (seqFinDep (α := fun _ : Fin G.edges.card => ℝ) fun e =>
        evalChartInterval bank
          ⟨ys (G.edges.equivFin.symm e).1.2.1, ys ((G.edges.equivFin.symm e).1.2.1 + 1), false⟩
          (buyers (G.edges.equivFin.symm e).1.1)
          (bankVals (G.edges.equivFin.symm e).1.1)).bind fun evs =>
    if h₂ : ∃ ab : Fin k × Fin k, ab ∈ G.edges ∧
        ¬ |edgeVal G evs ab.1 ab.2 / (bankVals ab.1).sum -
            tightShare G bankVals scores ab.2| ≤ auditTol k then
      (seqFinDep (α := fun _ : Fin k => List ℝ) fun a =>
          evalThreeBlock bank (ys (Classical.choose h₂).2.1)
            (ys ((Classical.choose h₂).2.1 + 1)) (buyers a) (bankVals a)).map fun vals =>
        .early (measuredDivision c_gap G M₀ bank (ys (Classical.choose h₂).2.1)
          (ys ((Classical.choose h₂).2.1 + 1)) vals scores r₀ (Classical.choose h₂).1)
    else
      .pure (.tightened x₀ (fun b => bank.restrict ⟨ys b.1, ys (b.1 + 1), false⟩)
        (bank.restrict ⟨x₀, 1, true⟩) (fun a => (rem a).2)
        (fun a b => scores a b + edgeVal G evs a b)
        (optMatching G (normTable bankVals scores)))

/-- **Specification of the entrance shortfall tightener**: within `12 |G|` queries, it returns
either a semantically valid measured division on `(G, bank, scores)`, or prefix grants on the left
quarter, the remaining bank `[x₀, 1]` with its recorded values, and new scores whose shortfall
under an optimal matching is at most `tau_0_tol TK.T_trial k = (1000 k)^{-35}` times the
remaining bank. -/
theorem tightenEntranceShortfall_spec {c_r c_gap C_ref C_atom n k : ℕ}
    (V : Fin n → CakeValuation) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (hgap : 40 ≤ c_gap) (hatom : 1 ≤ C_atom) (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bankVals a =
      bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet) :
    RWTree.Spec V (TightenResult.Valid c_r c_gap C_ref C_atom V buyers G bank scores)
      (12 * G.numEdges) (tightenEntranceShortfall c_gap r₀ buyers G bank bankVals scores M₀) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact r₀.elim0
  have hkE : k ≤ G.edges.card := card_le_numEdges_of_perfectMatching hM₀
  have hU : ∀ a, (bankVals a).sum = (V (buyers a)).val bank.toSet := fun a => by
    rw [hbvals a, hbank.val_toSet_Icc]
  have hε0 := auditTol_nonneg k
  have hBm : MeasurableSet bank.toSet := Chart.measurableSet_toSet bank
  suffices hmain : RWTree.Spec V (TightenResult.Valid c_r c_gap C_ref C_atom V buyers G bank scores)
      (3 + (k * 2 + (3 * (k - 1) + (G.edges.card * 2 + k * 4))))
      (tightenEntranceShortfall c_gap r₀ buyers G bank bankVals scores M₀) by
    refine hmain.mono_budget ?_
    unfold BipOpenGraph.numEdges
    omega
  unfold tightenEntranceShortfall
  have hcut_t0 : 0 ≤ (bankVals r₀).sum / 4 := by rw [hU]; linarith [hpos r₀]
  have hcut_t1 : (bankVals r₀).sum / 4 ≤
      (TK.restrictValuation (V (buyers r₀)) bank).val (Set.Icc 0 1) := by
    have hsub : bank.toSet ⊆ Set.Icc 0 1 := hbank.subset_cake
    rw [TK.restrictValuation_val _ bank measurableSet_Icc, hU, Set.inter_eq_left.mpr hsub]
    linarith [hpos r₀]
  refine (TK.cutChartIntervalPoint_spec V bank 0 (buyers r₀) (bankVals r₀) _ hbank le_rfl
    zero_le_one (hbvals r₀) hcut_t0 hcut_t1).bind ?_
  rintro x₀ ⟨hx0, hx1, hxval⟩
  rw [TK.restrictValuation_val _ bank measurableSet_Icc, val_inter_Icc_eq_Ico, hU] at hxval
  refine (seqFinDep_spec (fun a => evalChartIntervalWithSegs_spec V bank ⟨x₀, 1, true⟩
    (buyers a) (bankVals a) hbank (hbvals a))).bind ?_
  intro rem hrem
  have hremv : ∀ a, (rem a).1 = (V (buyers a)).val (bank.toSet ∩ Set.Icc x₀ 1) := fun a => by
    rw [(hrem a).1, restrict_Icc_toSet]
  have hleft : ∀ a, (bankVals a).sum - (rem a).1 =
      (V (buyers a)).val (bank.toSet ∩ Set.Ico 0 x₀) := fun a => by
    rw [hU, hremv, val_bank_split _ hbank hx0 hx1]
    ring
  split_ifs with h₁
  · -- First audit fails: a measured division on `[0, x₀)`.
    refine (spec_map' (seqFinDep_spec fun a =>
      evalThreeBlock_spec V hbank hx0 (buyers a) (hbvals a)) fun vals hvals => ?_).mono_budget
        (by omega)
    refine ⟨measuredDivision_semValid hatom hbank le_rfl hx0 hx1 hvals hpos hM₀ hshort ?_,
      fun _ _ _ _ _ _ h => by cases h⟩
    have ha := Classical.choose_spec h₁
    rw [hleft, hU] at ha
    rw [restrict_Ico_toSet, hxval]
    have h14 : (V (buyers r₀)).val bank.toSet / 4 / (V (buyers r₀)).val bank.toSet = 1 / 4 := by
      field_simp [(hpos r₀).ne']
    rw [h14, abs_sub_comm]
    exact (gap_le_auditTol hk hgap).trans (not_le.mp ha).le
  · push Not at h₁
    set A := normTable bankVals scores with hA_def
    have hne : G.perfectMatchings.Nonempty := ⟨M₀, G.mem_perfectMatchings.mpr hM₀⟩
    obtain ⟨hMmem, hopt⟩ := optMatching_spec (A := A) hne
    have hAshort : ∀ a, G.rowShortfall A M₀ a ≤ tauParam k := fun a =>
      rowShortfall_le_of_forall (tauParam_nonneg k) fun l hl => by
        have h1 := G.sub_le_rowShortfall scores M₀ hl
        have h2 := hshort a
        have hUa := hpos a
        simp only [hA_def, normTable, hU a]
        rw [← sub_div, div_le_iff₀ hUa]
        linarith
    have hsupp := G.isSupportingSubsidy_minSubsidy hne A hMmem hopt
    have hsum_p : ∑ l, G.minSubsidy A (optMatching G A) l ≤ 1 / 4 := by
      have h := G.sum_minSubsidy_le_sq_mul hne A (G.mem_perfectMatchings.mpr hM₀) hMmem hopt
        hAshort
      rw [Fintype.card_fin] at h
      exact h.trans (card_sq_mul_tauParam_le_quarter hk)
    obtain ⟨hs_nonneg, hs_sum, -, -⟩ :=
      LastScale.slotGrant_properties (Fintype.card_fin k) hk hsupp hsum_p
    have hshare : ∀ b, tightShare G bankVals scores b =
        LastScale.slotGrant k (1 / 4) (G.minSubsidy A (optMatching G A)) b := fun _ => rfl
    set g := tightTargets r₀ G bankVals scores with hg_def
    have hg_fin : ∀ b : Fin k, g b.1 = tightShare G bankVals scores b * (bankVals r₀).sum :=
      fun b => by simp only [hg_def, tightTargets, b.2, ↓reduceDIte, Fin.eta]
    have hg_nonneg : ∀ j, 0 ≤ g j := fun j => by
      simp only [hg_def, tightTargets]
      split_ifs with hj
      · rw [hshare, hU]
        exact mul_nonneg (hs_nonneg _) (hpos r₀).le
      · exact le_rfl
    have hg_sum : ∑ j ∈ Finset.range k, g j = (V (buyers r₀)).val bank.toSet / 4 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [hg_fin, hshare, ← Finset.sum_mul, hs_sum, hU]
      ring
    have hcut_pre : ∑ j ∈ Finset.range (k - 1), g j ≤
        (V (buyers r₀)).val (bank.toSet ∩ Set.Ico 0 x₀) := by
      rw [hxval, ← hg_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hg_nonneg j
      simp only [Finset.mem_range] at hj ⊢
      omega
    refine (seqCuts_spec V (buyers r₀) hbank (hbvals r₀) hx0 hx1 hg_nonneg (k - 1)
      hcut_pre).bind ?_
    rintro ys ⟨hy0, hystep, hyle, hyfar, hyF⟩
    have hymono : Monotone ys := monotone_nat_of_le_succ hystep
    have hy_nonneg : ∀ b, 0 ≤ ys b := fun b => by
      have := hymono (Nat.zero_le b)
      rwa [hy0] at this
    have hyk : ys k = x₀ := hyfar k (by omega)
    have hyF' : ∀ b ≤ k, (V (buyers r₀)).val (bank.toSet ∩ Set.Ico 0 (ys b)) =
        ∑ j ∈ Finset.range b, g j := fun b hb => by
      rcases (show b ≤ k - 1 ∨ b = k by omega) with h | rfl
      · exact hyF b h
      · rw [hyk, hxval, hg_sum]
    have hgrant : ∀ b : Fin k, (V (buyers r₀)).val
        (bank.restrict ⟨ys b.1, ys (b.1 + 1), false⟩).toSet /
          (V (buyers r₀)).val bank.toSet = tightShare G bankVals scores b := fun b => by
      have h1 := hyF' (b.1 + 1) b.2
      have h2 := hyF' b.1 b.2.le
      have hsplit := val_inter_Ico_add (V (buyers r₀)) hBm (hy_nonneg b.1) (hystep b.1)
      rw [h1, h2, Finset.sum_range_succ] at hsplit
      rw [restrict_Ico_toSet, show (V (buyers r₀)).val (bank.toSet ∩ Set.Ico (ys b.1)
        (ys (b.1 + 1))) = g b.1 by linarith, hg_fin, hU]
      field_simp [(hpos r₀).ne']
    refine (seqFinDep_spec (fun e => evalChartInterval_spec V bank
      ⟨ys (G.edges.equivFin.symm e).1.2.1, ys ((G.edges.equivFin.symm e).1.2.1 + 1), false⟩
      (buyers (G.edges.equivFin.symm e).1.1) (bankVals (G.edges.equivFin.symm e).1.1) hbank
      (hbvals _))).bind ?_
    intro evs hevs
    have hedge : ∀ a b, (a, b) ∈ G.edges → edgeVal G evs a b =
        (V (buyers a)).val (bank.restrict ⟨ys b.1, ys (b.1 + 1), false⟩).toSet := by
      intro a b hab
      simp only [edgeVal, hab, ↓reduceDIte]
      rw [hevs]
      simp only [Equiv.symm_apply_apply]
    split_ifs with h₂
    · -- Grant audit fails: a measured division on the failed grant.
      set ab := Classical.choose h₂ with hab_def
      obtain ⟨hab_mem, hab_gap⟩ : ab ∈ G.edges ∧ _ := Classical.choose_spec h₂
      refine (spec_map' (seqFinDep_spec fun a =>
        evalThreeBlock_spec V hbank (hystep _) (buyers a) (hbvals a)) fun vals hvals => ?_).mono_budget
          le_rfl
      refine ⟨measuredDivision_semValid hatom hbank (hy_nonneg _) (hystep _)
        ((hyle _).trans hx1) hvals hpos hM₀ hshort ?_, fun _ _ _ _ _ _ h => by cases h⟩
      rw [hedge ab.1 ab.2 hab_mem, hU] at hab_gap
      rw [hgrant, abs_sub_comm]
      exact (gap_le_auditTol hk hgap).trans (not_le.mp hab_gap).le
    · push Not at h₂
      have hrem_pos : ∀ a, (V (buyers a)).val bank.toSet / 2 ≤
          (V (buyers a)).val (bank.restrict ⟨x₀, 1, true⟩).toSet := fun a => by
        have h := h₁ a
        rw [hU] at h
        rw [← (hrem a).1]
        exact half_le_of_audit (hpos a) (auditTol_le_quarter hk) h
      refine .pure ⟨⟨fun _ => bank.restrict_valid hbank _, fun b u hu => ?_, ?_,
        bank.restrict_valid hbank _, ?_, ?_, fun a b hab => ?_⟩, fun a => ?_,
        G.mem_perfectMatchings.mp hMmem, fun a => ?_, fun a => ?_⟩
      · refine restrict_precedes_left ?_ hu
        rcases eq_or_lt_of_le (hyle (b.1 + 1)) with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h
      · intro b₁ b₂ hne
        rw [restrict_Ico_toSet, restrict_Ico_toSet, Set.disjoint_left]
        rintro y ⟨_, hy1⟩ ⟨_, hy2⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have : ys (b₁.1 + 1) ≤ ys b₂.1 := hymono (by omega)
          linarith [hy1.2, hy2.1]
        · have : ys (b₂.1 + 1) ≤ ys b₁.1 := hymono (by omega)
          linarith [hy2.2, hy1.1]
      · rw [restrict_Icc_toSet]
        exact Set.inter_subset_right
      · simp_rw [restrict_Ico_toSet]
        rw [restrict_Icc_toSet, ← Set.inter_iUnion,
          iUnion_fin_eq_biUnion_range k (fun b => Set.Ico (ys b) (ys (b + 1))),
          iUnion_Ico_telescope ys hymono k, hy0, hyk]
        exact bank_split_toSet hbank hx0 hx1
      · rw [hedge a b hab]
      · show (rem a).2 = _
        rw [(hrem a).2]
        exact List.map_congr_left fun s hs =>
          s.val_toSet _ ((bank.restrict_valid hbank _).1 s hs).2.1
      · linarith [hrem_pos a, hpos a]
      · have hsf := rowShortfall_tightened_le (scores := scores) (val := edgeVal G evs)
          (U := fun a => (V (buyers a)).val bank.toSet) (G := G)
          (p := G.minSubsidy A (optMatching G A)) (s := tightShare G bankVals scores)
          (G.mem_perfectMatchings.mp hMmem) hsupp
          (fun b b' => by simp only [hshare, LastScale.slotGrant]; ring)
          (fun a b => by
            simp only [hA_def, normTable, hU a]
            field_simp [(hpos a).ne'])
          hpos (fun a b hab => by
            have h := h₂ (a, b) hab
            rwa [hU] at h) hε0 a
        have hR := hrem_pos a
        calc G.rowShortfall (fun a b => scores a b + edgeVal G evs a b)
              (optMatching G A) a
            ≤ 2 * auditTol k * (V (buyers a)).val bank.toSet := hsf
          _ ≤ 2 * auditTol k * (2 * (V (buyers a)).val
                (bank.restrict ⟨x₀, 1, true⟩).toSet) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (4 * auditTol k) * (V (buyers a)).val (bank.restrict ⟨x₀, 1, true⟩).toSet := by
              ring
          _ ≤ tau_0_tol TK.T_trial k *
                (V (buyers a)).val (bank.restrict ⟨x₀, 1, true⟩).toSet :=
              mul_le_mul_of_nonneg_right (four_mul_auditTol_le hk)
                ((V (buyers a)).val_nonneg _)

/-- The tightened shortfall also meets the trial entrance tolerance `tauParam k`. -/
theorem TightenResult.rowShortfall_le_tauParam {c_r c_gap C_ref C_atom n k : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {G : BipOpenGraph (Fin k) (Fin k)}
    {bank : Chart} {scores : Fin k → Fin k → ℝ} (hk : 1 ≤ k) {x₀ : ℝ}
    {preGrants₀ : Fin k → Chart} {remBank₀ : Chart} {remBankVals₀ : Fin k → List ℝ}
    {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k}
    (h : TightenResult.Valid c_r c_gap C_ref C_atom V buyers G bank scores
      (.tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt)) (a : Fin k) :
    G.rowShortfall scores₀ M_opt a ≤ tauParam k * (V (buyers a)).val remBank₀.toSet :=
  (h.2.2.2.2 a).trans (mul_le_mul_of_nonneg_right (tau_0_tol_le_tauParam hk)
    ((V (buyers a)).val_nonneg _))

end Tighten

/-! ## Part 3d: Tightening, then trialling on the remaining bank -/

section Combinator

/-- Run the tightener; on a tightened entrance, run `trial` on the remaining bank with the tightened
scores and matching, and prepend the prefix grants to its outcome. -/
noncomputable def tightenThenTrial {n k : ℕ} (c_gap : ℕ) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (trial : Chart → (Fin k → List ℝ) → (Fin k → Fin k → ℝ) → (Fin k ≃ Fin k) →
      RWTree n (TrialOutcome k)) :
    RWTree n (TrialOutcome k) :=
  (tightenEntranceShortfall c_gap r₀ buyers G bank bankVals scores M₀).bind fun r =>
    match r with
    | .early o => .pure o
    | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
        (trial remBank₀ remBankVals₀ scores₀ M_opt).map (prependOutcome x₀ preGrants₀)

/-- **Prefix-grant prepending combinator**: if `trial` returns semantically valid outcomes on every
tightened entrance within `Q` queries, then `tightenThenTrial` returns semantically valid outcomes
on `(G, bank, scores)` within `12 |G| + Q` queries. -/
theorem tightenThenTrial_spec {c_r c_gap C_ref C_atom n k : ℕ}
    (V : Fin n → CakeValuation) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (trial : Chart → (Fin k → List ℝ) → (Fin k → Fin k → ℝ) → (Fin k ≃ Fin k) →
      RWTree n (TrialOutcome k)) (Q : ℕ)
    (hgap : 40 ≤ c_gap) (hatom : 1 ≤ C_atom) (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bankVals a =
      bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hpos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤
      tauParam k * (V (buyers a)).val bank.toSet)
    (htrial : ∀ x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt,
      TightenResult.Valid c_r c_gap C_ref C_atom V buyers G bank scores
        (.tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt) →
      SpecDep V (fun o m =>
          TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G remBank₀ scores₀ o ∧ m ≤ Q)
        (trial remBank₀ remBankVals₀ scores₀ M_opt)) :
    SpecDep V (fun o m =>
        TrialOutcome.SemValid c_r c_gap C_ref C_atom V buyers G bank scores o ∧
          m ≤ 12 * G.numEdges + Q)
      (tightenThenTrial c_gap r₀ buyers G bank bankVals scores M₀ trial) := by
  unfold tightenThenTrial
  refine (SpecDep.of_spec (tightenEntranceShortfall_spec (c_r := c_r) (C_ref := C_ref) V r₀
    buyers G bank bankVals scores M₀ hgap hatom hbank hbvals hpos hM₀ hshort)).bind ?_
  rintro r m₁ ⟨hr, hm₁⟩
  cases r with
  | early o =>
      exact .pure ⟨hr.1, by omega⟩
  | tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      exact (htrial x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt hr).map
        fun o m₂ ⟨ho, hm₂⟩ => ⟨prependOutcome_semValid hr.1 ho, by omega⟩

end Combinator
end LeanCubic.UpperBound.OracleBridge
