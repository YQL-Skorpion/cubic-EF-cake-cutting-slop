import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# Shared types for the dense trial at levels `1 ≤ j ≤ H`

The dense trial is split into a preliminary stage (`OracleDensePrelim`), the retained-list loop of
child calls (`OracleDenseLoop`) and the stopping-time audit (`OracleDenseAudit`). This module fixes
what passes between them.

1. `EnclosedLevelInput` is the entrance of a level-`j` call on a working slot `W_slot ⊆ (0, 1]`,
   and `EnclosedLevelInput.Valid` is its precondition. Row `a` reads new cake in the measure of
   its class representative (`reader`), as in Section 3.2.
2. `EnclosedLevelOutcome` and `EnclosedLevelOutcome.Valid` are the call's return and its
   postcondition, in those modeled measures (Proposition 3.2.1). Every outcome carries the
   worst-case query bound `levelWorkBudget`, so a discarded layout is always paid for
   (Section 3.4(b)). A continuation also carries a `PhaseProgressChain` of charge at least `w_j`.
3. `DensePrelimState` is the record of the two layouts that the preliminary stage hands to the
   loop and the audit (Section F.2), and `LayoutRecord.Valid` is the loop's record of one layout
   at its stopping time (Section F.1).
4. The charging lemmas shared by the three modules: `chain_trans`, `chain_concat_range`,
   `full_list_charge_ge_parent`, `full_list_chain`, `continued_charge_of_event`, and the refund
   count `H_levels_K_le_H_levels_k_add_one`.

Amounts of cake are raw (unnormalized) values in each row's modeled measure, so a row's bound is
scaled by that row's own value of the slot. At the root, and in the reference buyer's class, this
is the reference value `vW`.
-/

namespace LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Level constants and query budgets -/

/-- An enclosed level-`j` call sees at most `601 A_{j-1}` incidences at titles that are public in
its enclosing partition (Section 3.2(a) and Appendix H.2). -/
noncomputable def C_aud : ℝ := 601

/-- Exponent of the normalized gap of a discrepancy found on the working slot itself. -/
def c_disc : ℕ := 18000

/-- Titles that may carry refunds in an account returned at level `j`. Each level from `j` down
to the last scale `H + 1` adds at most the two crop refunds of Lemma A.2 (Appendix H.2). -/
noncomputable def refundCap (K j : ℕ) : ℕ :=
  2 * (GlobalComplexity.levelsH K + 2 - j)

/-- Worst-case number of queries of an enclosed level-`j` call, over every outcome, both layouts
and all descendants: `C_w K^2 / 128^{4(j-1)}` (Section 3.4(b)). -/
noncomputable def levelWorkBudget (C_w : ℝ) (K j : ℕ) : ℝ :=
  C_w * (K : ℝ) ^ 2 / (128 : ℝ) ^ (4 * (j - 1))

lemma levelWorkBudget_nonneg {C_w : ℝ} (hCw : 0 ≤ C_w) (K j : ℕ) :
    0 ≤ levelWorkBudget C_w K j := by
  unfold levelWorkBudget; positivity

/-- The level-`j` budget fits inside the charge `w_j` of the verified result. -/
lemma levelWorkBudget_le_trialW {C_w : ℝ} (hCw : 0 ≤ C_w) (K j : ℕ) :
    levelWorkBudget C_w K j ≤ GlobalComplexity.trialW C_w K j := by
  unfold levelWorkBudget GlobalComplexity.trialW
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The budget is `C_w 128^{j-1}` times the incidence budget `A_{j-1}` of Lemma 3.4.1, so it
absorbs the local cost `B_0 (j+2)^r A_{j-1}` once `C_w` is a large enough constant. -/
lemma levelWorkBudget_eq_budgetA (C_w : ℝ) (K j : ℕ) :
    levelWorkBudget C_w K j =
      C_w * (128 : ℝ) ^ (j - 1) * GlobalComplexity.budgetA K (j - 1) := by
  unfold levelWorkBudget GlobalComplexity.budgetA GlobalComplexity.scaleT
  have h5 : (128 : ℝ) ^ (5 * (j - 1)) = (128 : ℝ) ^ (j - 1) * (128 : ℝ) ^ (4 * (j - 1)) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [h5]
  field_simp

/-- Two layouts of `128^3` children at level `j + 1` use `1/64` of the level-`j` budget, which
leaves `63/64` of it for the call's own preliminary stage and audit. -/
lemma levelWorkBudget_split (C_w : ℝ) (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    2 * 128 ^ 3 * levelWorkBudget C_w K (j + 1) + 63 / 64 * levelWorkBudget C_w K j =
      levelWorkBudget C_w K j := by
  unfold levelWorkBudget
  have h : (128 : ℝ) ^ (4 * (j + 1 - 1)) = (128 : ℝ) ^ (4 * (j - 1)) * 128 ^ 4 := by
    rw [← pow_add]; congr 1; omega
  rw [h]
  field_simp
  ring

/-- Deeper levels carry smaller charges: `w_j ≤ w_{j'}` for `j' ≤ j`. -/
lemma trialW_anti {C_w : ℝ} (hCw : 0 ≤ C_w) (K : ℕ) {j j' : ℕ} (h : j' ≤ j) :
    GlobalComplexity.trialW C_w K j ≤ GlobalComplexity.trialW C_w K j' := by
  unfold GlobalComplexity.trialW
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ## Part 2: Counting refund titles across levels -/

/-- For `K < 2k`, the phase has at most one more dense level than a population of size `k`. -/
theorem H_levels_K_le_H_levels_k_add_one {K k : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) :
    H_levels K ≤ H_levels k + 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have h0 : H_levels 0 = 1 := by simp [H_levels]
    rw [h0]; omega
  unfold H_levels
  set y : ℝ := Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 with hy
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hKk : (K : ℝ) < 2 * k := by exact_mod_cast hK
  have hl128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log (2 * (K : ℝ)) := Real.log_pos (by linarith)
  have hlogk : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by linarith)
  have h1 : Real.log (2 * (K : ℝ)) ≤ Real.log 2 + Real.log (2 * (k : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log 2 ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h3 : Real.log (Real.log (2 * (K : ℝ))) ≤
      Real.log 2 + Real.log (Real.log (2 * (k : ℝ))) := by
    rw [← Real.log_mul (by norm_num) hlogk.ne']
    exact Real.log_le_log hlogK (by linarith)
  have h4 : Real.log 2 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
  have hx : Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 ≤ y + 1 := by
    rw [div_le_iff₀ hl128, hy, add_mul, div_mul_cancel₀ _ hl128.ne', one_mul]
    linarith
  have hceil : ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊ ≤ ⌈y⌉₊ + 1 :=
    calc _ ≤ ⌈y + 1⌉₊ := Nat.ceil_mono hx
      _ ≤ ⌈y⌉₊ + ⌈(1 : ℝ)⌉₊ := Nat.ceil_add_le y 1
      _ = ⌈y⌉₊ + 1 := by rw [Nat.ceil_one]
  exact max_le (Nat.le_add_left 1 _)
    (hceil.trans (Nat.add_le_add_right (le_max_right _ _) 1))

/-- Two refund titles per level `1, ..., H` plus two at the last scale fit the genuine bound
`2 H_levels k + C_ref` with `C_ref = 4`. -/
theorem two_H_levels_K_add_two_le {K k : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) :
    2 * H_levels K + 2 ≤ 2 * H_levels k + TK.C_ref_trial := by
  have h := H_levels_K_le_H_levels_k_add_one hk hK
  unfold TK.C_ref_trial
  omega

/-- An account returned at level `j + 1` leaves room for the two refunds of level `j`. -/
lemma refundCap_succ_add_two (K : ℕ) {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    refundCap K (j + 1) + 2 = refundCap K j := by
  unfold refundCap; omega

/-- An account returned at any dense level meets the genuine refund bound. -/
theorem refundCap_le_genuine {K k j : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) (hj : 1 ≤ j) :
    refundCap K j ≤ 2 * H_levels k + TK.C_ref_trial := by
  have h := two_H_levels_K_add_two_le hk hK
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  unfold refundCap
  rw [hH]
  omega

/-! ## Part 3: Tolerances between consecutive calls -/

/-- A continuation's tail meets the entrance tolerance `τ_0` of the next call (Appendix G.2). -/
theorem u_cont_le_tau_0 {K k j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k)
    (hk : k ≤ K) (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K + 1) :
    u_cont_tol TK.T_trial K k j ≤ tau_0_tol TK.T_trial k :=
  (TK.precision_valid_large hK (by omega) hk hj1 hjH).depth.u_cont_lt_tau_0.le

/-- A witness lead of `γ_j` times a positive tail exceeds `12` times it. -/
lemma twelve_mul_lt_of_gamma {K j : ℕ} (hj : 1 ≤ j) {s x : ℝ} (hs : 0 < s)
    (h : gamma_margin K j * s ≤ x) : 12 * s < x := by
  have hγ : 12 < gamma_margin K j := by
    unfold gamma_margin
    have : (0 : ℝ) < (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr hj) (by positivity)
    linarith
  calc 12 * s < gamma_margin K j * s := mul_lt_mul_of_pos_right hγ hs
    _ ≤ x := h

/-! ## Part 4: Charging chains -/

section Chains

variable {C_w c_ord c_sp : ℝ} {K u : ℕ} {inPB inPT : Fin u ↪ Fin K}

/-- Concatenating two progress chains adds their charges. (`TrialDenseScale.lean` has the same
statement as `PhaseProgressChain.trans`; this name avoids an ambiguous reference.) -/
theorem chain_trans {G₁ G₂ G₃ : BipOpenGraph (Fin u) (Fin u)} {c₁ c₂ : ℝ}
    (h₁ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₂ c₁)
    (h₂ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₂ G₃ c₂) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₃ (c₁ + c₂) := by
  induction h₁ with
  | refl G => simpa using h₂
  | step hsub hev _ ih =>
      rw [add_assoc]
      exact .step hsub hev (ih h₂)

/-- A chain only deletes edges. -/
theorem chain_edges_subset {G G' : BipOpenGraph (Fin u) (Fin u)} {c : ℝ}
    (h : PhaseProgressChain C_w c_ord c_sp inPB inPT G G' c) : G'.edges ⊆ G.edges := by
  induction h with
  | refl => exact subset_rfl
  | step hsub _ _ ih => exact ih.trans hsub

/-- One certified event is a chain of charge `w_j`. -/
theorem chain_single {G G' : BipOpenGraph (Fin u) (Fin u)} {j : ℕ}
    (hsub : G'.edges ⊆ G.edges) (hev : PhaseLeafEvent c_ord c_sp inPB inPT G G' j) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT G G' (GlobalComplexity.trialW C_w K j) := by
  have h := PhaseProgressChain.step (C_w := C_w) hsub hev (.refl G')
  rwa [add_zero] at h

/-- The chains of consecutive children concatenate, and their charges add up. -/
theorem chain_concat_range (Gs : ℕ → BipOpenGraph (Fin u) (Fin u)) (c : ℕ → ℝ) :
    ∀ m : ℕ,
      (∀ i < m, PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs i) (Gs (i + 1)) (c i)) →
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs 0) (Gs m) (∑ i ∈ Finset.range m, c i)
  | 0, _ => by
      rw [Finset.sum_range_zero]
      exact .refl _
  | m + 1, h => by
      rw [Finset.sum_range_succ]
      exact chain_trans (chain_concat_range Gs c m fun i hi => h i (by omega)) (h m (by omega))

/-- A list that stops early, or a local payment at level `j' ≤ j`, is one event of charge at
least `w_j` from the entrance graph to the final graph (Section 3.4(b)). -/
theorem continued_charge_of_event (hCw : 0 ≤ C_w) {j j' : ℕ}
    {G G' : BipOpenGraph (Fin u) (Fin u)} (hjj : j' ≤ j) (hsub : G'.edges ⊆ G.edges)
    (hev : PhaseLeafEvent c_ord c_sp inPB inPT G G' j') :
    ∃ charge, GlobalComplexity.trialW C_w K j ≤ charge ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT G G' charge :=
  ⟨_, trialW_anti hCw K hjj, chain_single hsub hev⟩

end Chains

/-- A full list of `128^3` children, each charged at least `w_{j+1}`, is charged at least `w_j`. -/
theorem full_list_charge_ge_parent {C_w : ℝ} (hCw : 0 ≤ C_w) {K j m : ℕ} (hj : 1 ≤ j)
    (hm : 128 ^ 3 ≤ m) (c : ℕ → ℝ)
    (hc : ∀ i < m, GlobalComplexity.trialW C_w K (j + 1) ≤ c i) :
    GlobalComplexity.trialW C_w K j ≤ ∑ i ∈ Finset.range m, c i := by
  have hw := GlobalComplexity.trialW_succ C_w K hj
  have hnn := GlobalComplexity.trialW_nonneg hCw K (j + 1)
  have hm' : ((128 ^ 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc GlobalComplexity.trialW C_w K j
      = ((128 ^ 3 : ℕ) : ℝ) * GlobalComplexity.trialW C_w K (j + 1) := by
        rw [hw]; push_cast; ring
    _ ≤ (m : ℝ) * GlobalComplexity.trialW C_w K (j + 1) := mul_le_mul_of_nonneg_right hm' hnn
    _ = ∑ _i ∈ Finset.range m, GlobalComplexity.trialW C_w K (j + 1) := by simp
    _ ≤ ∑ i ∈ Finset.range m, c i :=
        Finset.sum_le_sum fun i hi => hc i (Finset.mem_range.mp hi)

/-- The retained list of a full layout is a chain of charge at least `w_j` from the entrance
graph to the graph of the last child. -/
theorem full_list_chain {C_w c_ord c_sp : ℝ} (hCw : 0 ≤ C_w) {K u j m : ℕ}
    {inPB inPT : Fin u ↪ Fin K} (hj : 1 ≤ j) (hm : 128 ^ 3 ≤ m)
    (Gs : ℕ → BipOpenGraph (Fin u) (Fin u))
    (hstep : ∀ i < m, ∃ c, GlobalComplexity.trialW C_w K (j + 1) ≤ c ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs i) (Gs (i + 1)) c) :
    ∃ charge, GlobalComplexity.trialW C_w K j ≤ charge ∧
      PhaseProgressChain C_w c_ord c_sp inPB inPT (Gs 0) (Gs m) charge := by
  choose! c hc hchain using hstep
  exact ⟨_, full_list_charge_ge_parent hCw hj hm c hc, chain_concat_range Gs c m hchain⟩

/-! ## Part 5: Pieces of a working slot -/

/-- The grants and the remaining slots `rest` partition the slot `W`. -/
structure SlotCover {k : ℕ} (W : CakeSlot) (grants : Fin k → List CakeSlot)
    (rest : List CakeSlot) : Prop where
  grants_pw : ∀ b, (grants b).Pairwise fun S T => Disjoint S.toSet T.toSet
  rest_pw : rest.Pairwise fun S T => Disjoint S.toSet T.toSet
  grants_disj : Pairwise fun b₁ b₂ =>
    Disjoint (TK.slotListSet (grants b₁)) (TK.slotListSet (grants b₂))
  grants_rest_disj : ∀ b, Disjoint (TK.slotListSet (grants b)) (TK.slotListSet rest)
  cover : (⋃ b, TK.slotListSet (grants b)) ∪ TK.slotListSet rest = W.toSet

lemma SlotCover.grant_subset {k : ℕ} {W : CakeSlot} {grants : Fin k → List CakeSlot}
    {rest : List CakeSlot} (h : SlotCover W grants rest) (b : Fin k) :
    TK.slotListSet (grants b) ⊆ W.toSet := by
  rw [← h.cover]
  exact Set.subset_union_of_subset_left
    (Set.subset_iUnion (fun b => TK.slotListSet (grants b)) b) _

lemma SlotCover.rest_subset {k : ℕ} {W : CakeSlot} {grants : Fin k → List CakeSlot}
    {rest : List CakeSlot} (h : SlotCover W grants rest) :
    TK.slotListSet rest ⊆ W.toSet := by
  rw [← h.cover]
  exact Set.subset_union_right

/-! ## Part 6: The entrance of an enclosed level-`j` call -/

/-- Entrance of a level-`j` call (`1 ≤ j ≤ H + 1`) on the working slot `W_slot`. Row `a` keeps
its buyer, its fixed scores and its open comparisons, and reads new cake in the measure of its
class representative `clsRep (cls a)` (Section 3.2). -/
structure EnclosedLevelInput (n K k : ℕ) where
  j : ℕ
  buyers : Fin k ↪ Fin n
  inPB : Fin k ↪ Fin K
  inPT : Fin k ↪ Fin K
  G : BipOpenGraph (Fin k) (Fin k)
  M₀ : Fin k ≃ Fin k
  W_slot : CakeSlot
  /-- Reference buyer, whose marks cut the slot (Section E.2). -/
  r_ref : Fin k
  /-- Recorded value `v_{r_ref}(W_slot)`. -/
  vW : ℝ
  /-- Private depot of an enclosed call: a heavy title of the reference class (Section E.2). -/
  depot : Fin k
  numCls : ℕ
  cls : Fin k → Fin numCls
  clsRep : Fin numCls → Fin k
  /-- Bound on the open deficits `A_mod a (M₀ a) - A_mod a b` of row `a`. Section F.2 clips
  them at `4 σ_a(W)` when it opens a slot. Later children of a list inherit the spread that
  their predecessors' grants have added. -/
  c0_bound : Fin k → ℝ
  /-- Fixed scores in the rows' modeled working-slot units, known on the open edges. -/
  A_mod : Fin k → Fin k → ℝ

namespace EnclosedLevelInput

variable {n K k : ℕ}

/-- The buyer whose measure supplies row `a` on the working slot. -/
def reader (inp : EnclosedLevelInput n K k) (a : Fin k) : Fin n :=
  inp.buyers (inp.clsRep (inp.cls a))

/-- Row `a`'s modeled value `σ_a(S)`. -/
noncomputable def mval (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (a : Fin k) (S : Set ℝ) : ℝ :=
  (V (inp.reader a)).val S

/-- All open readers of title `l` lie in one class. -/
def IsPrivateTitle (inp : EnclosedLevelInput n K k) (l : Fin k) : Prop :=
  ∀ a b, (a, l) ∈ inp.G.edges → (b, l) ∈ inp.G.edges → inp.cls a = inp.cls b

open Classical in
/-- Open incidences at titles that are public in the enclosing partition. -/
noncomputable def activeEdges (inp : EnclosedLevelInput n K k) : Finset (Fin k × Fin k) :=
  inp.G.edges.filter fun e => ¬ inp.IsPrivateTitle e.2

/-- Score `A_mod a b + σ_a(grants b)` of title `b` in row `a` after the grants. -/
noncomputable def score (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (grants : Fin k → List CakeSlot) (a b : Fin k) : ℝ :=
  inp.A_mod a b + inp.mval V a (TK.slotListSet (grants b))

/-- Precondition of a level-`j` call inside a phase of entrance size `K`, whose genuine root
entrance is at level `j₀`. -/
structure Valid (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    Prop where
  K_cutoff : K_0_cutoff TK.C_star_trial ≤ K
  K_lt : K < 2 * k
  k_le : k ≤ K
  j₀_pos : 1 ≤ j₀
  j₀_le : j₀ ≤ inp.j
  j_le : inp.j ≤ GlobalComplexity.levelsH K + 1
  /-- A dense level starts with more than `500 A_j` edges (Section 3.2(a)). -/
  dense : inp.j ≤ GlobalComplexity.levelsH K →
    500 * GlobalComplexity.budgetA K inp.j < (inp.G.numEdges : ℝ)
  elementary : inp.G.IsElementary
  matching : inp.G.IsPerfectMatching inp.M₀
  rep_cls : ∀ c, inp.cls (inp.clsRep c) = c
  ref_rep : inp.clsRep (inp.cls inp.r_ref) = inp.r_ref
  vW_pos : 0 < inp.vW
  vW_eq : inp.vW = (V (inp.buyers inp.r_ref)).val inp.W_slot.toSet
  mval_pos : ∀ a, 0 < inp.mval V a inp.W_slot.toSet
  c0_nonneg : ∀ a, 0 ≤ inp.c0_bound a
  c0_deficit : ∀ a b, (a, b) ∈ inp.G.edges → inp.A_mod a (inp.M₀ a) - inp.A_mod a b ≤ inp.c0_bound a
  /-- Entrance tolerance `τ_0` of Section G.1. A continued tail meets it by `u_cont_le_tau_0`. -/
  entrance_shortfall : ∀ a,
    inp.G.rowShortfall inp.A_mod inp.M₀ a ≤ tau_0_tol TK.T_trial k * inp.mval V a inp.W_slot.toSet
  /-- At the genuine root every row reads its own measure. -/
  root_identity : inp.j = j₀ → ∀ a, inp.clsRep (inp.cls a) = a
  /-- An enclosed call inherits a private heavy depot of the reference class (Section E.2). -/
  depot_private : j₀ < inp.j →
    (∀ a, (a, inp.depot) ∈ inp.G.edges → inp.cls a = inp.cls inp.r_ref) ∧
      GlobalComplexity.cutoffD K (inp.j - 1) ≤ inp.G.titleDeg inp.depot
  /-- Audience bound of Lemma 3.4.1 and Appendix H.2. At the root it follows from the choice of
  `j₀` by `audience_of_numEdges_le`. -/
  audience : (inp.activeEdges.card : ℝ) ≤ C_aud * GlobalComplexity.budgetA K (inp.j - 1)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma Valid.two_le_k (h : inp.Valid j₀ V) : 2 ≤ k := by
  have h2 := two_le_K_0_cutoff TK.C_star_trial
  have := h.K_cutoff; have := h.K_lt
  omega

lemma Valid.reader_rep (h : inp.Valid j₀ V) (c : Fin inp.numCls) :
    inp.reader (inp.clsRep c) = inp.buyers (inp.clsRep c) := by
  simp [reader, h.rep_cls]

lemma Valid.vW_eq_mval (h : inp.Valid j₀ V) : inp.vW = inp.mval V inp.r_ref inp.W_slot.toSet := by
  rw [h.vW_eq]
  simp only [mval, reader, h.ref_rep]

lemma Valid.root_reader (h : inp.Valid j₀ V) (hj : inp.j = j₀) (a : Fin k) :
    inp.reader a = inp.buyers a := by
  simp [reader, h.root_identity hj a]

lemma activeEdges_subset (inp : EnclosedLevelInput n K k) : inp.activeEdges ⊆ inp.G.edges := by
  classical
  intro e he
  unfold activeEdges at he
  exact (Finset.mem_filter.mp he).1

lemma audience_of_numEdges_le
    (h : (inp.G.numEdges : ℝ) ≤ C_aud * GlobalComplexity.budgetA K (inp.j - 1)) :
    (inp.activeEdges.card : ℝ) ≤ C_aud * GlobalComplexity.budgetA K (inp.j - 1) :=
  le_trans (by exact_mod_cast Finset.card_le_card (activeEdges_subset inp)) h

end EnclosedLevelInput

/-! ## Part 7: The verified return of an enclosed call -/

/-- An unspent account on the working slot (Section 3.2(b)): provisional grants, the held chart
`E` with refund rates and statistic, the pruned graph and the account matching. -/
structure EnclosedAccount (k : ℕ) where
  grants : Fin k → List CakeSlot
  E : List (TK.WeightedSlot (Fin k))
  G_div : BipOpenGraph (Fin k) (Fin k)
  M_acct : Fin k ≃ Fin k

/-- Kind of division carried by an account. A measured account keeps its statistic in
`WeightedSlot.stat`, and `i₁, i₂` are the separated rows. -/
inductive EnclosedDivKind (k : ℕ)
  | graph
  | null
  | measured (i₁ i₂ : Fin k)

/-- Return of an enclosed level-`j` call. All pieces are sub-slots of `W_slot`.
* `completed`: the grants exhaust `W_slot` and `M_fin` is an exact modeled open favorite.
* `continued`: grants and a positive tail, a smaller graph `G'`, a renewed matching and table, and
  a progress chain of charge at least `w_j`.
* `earlyDivision`: a graph, null or measured division on an unspent account.
* `discrepancy`: a sub-slot `D_slot` on which two rows' normalized modeled values differ. -/
inductive EnclosedLevelOutcome (k : ℕ)
  | completed (grants : Fin k → List CakeSlot) (M_fin : Fin k ≃ Fin k)
  | continued (grants : Fin k → List CakeSlot) (tailSlot : CakeSlot)
      (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
      (newA_mod : Fin k → Fin k → ℝ)
  | earlyDivision (acct : EnclosedAccount k) (kind : EnclosedDivKind k)
  | discrepancy (D_slot : CakeSlot) (i₁ i₂ : Fin k)

namespace EnclosedAccount

variable {n K k : ℕ}

/-- Effective bank `U_a = ∫_E r dσ_a`. -/
noncomputable def effVal (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (a : Fin k) : ℝ :=
  TK.wslotEffVal (V (inp.reader a)) acct.E

/-- Effective score: score after the grants plus the promised refund `∫_E g_l dσ_a`. -/
noncomputable def effScore (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (a l : Fin k) : ℝ :=
  inp.score V acct.grants a l + TK.wslotRefundVal (V (inp.reader a)) acct.E l

/-- Mean of the statistic in effective units, `∫_E r Q dσ_a / U_a`. -/
noncomputable def effMean (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (a : Fin k) : ℝ :=
  TK.wslotStatInt (V (inp.reader a)) acct.E / acct.effVal V inp a

open Classical in
/-- Titles with a nonzero refund somewhere on `E`. -/
noncomputable def refundTitles (acct : EnclosedAccount k) : Finset (Fin k) :=
  Finset.univ.filter fun l => ∃ e ∈ acct.E, e.refund l ≠ 0

/-- Proposition 3.2.1(3) at level `j`, in the call's modeled measures. A null row has
`effVal = 0`, so the shortfall bound makes its matched title an exact favorite. -/
structure Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) : Prop where
  cover : SlotCover inp.W_slot acct.grants (acct.E.map TK.WeightedSlot.slot)
  refund_nonneg : ∀ e ∈ acct.E, ∀ l, 0 ≤ e.refund l
  residual_floor : ∀ e ∈ acct.E, (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e
  stat_mem : ∀ e ∈ acct.E, 0 ≤ e.stat ∧ e.stat ≤ 1
  refund_titles : acct.refundTitles.card ≤ refundCap K inp.j
  G_div_sub : acct.G_div.edges ⊆ inp.G.edges
  matching : acct.G_div.IsPerfectMatching acct.M_acct
  /-- Every pruned rival is guarded against the whole held chart (Section F.1). -/
  guarded : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ acct.G_div.edges →
    ∃ w, (a, w) ∈ acct.G_div.edges ∧
      gamma_margin K inp.j * inp.mval V a (TK.wslotSet acct.E) ≤
        inp.score V acct.grants a w - inp.score V acct.grants a b
  shortfall : ∀ a, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a ≤
    a_tol TK.A_trial k inp.j / k * acct.effVal V inp a

end EnclosedAccount

/-- Evidence that the account can be divided (Section 3.2(b)). -/
def EnclosedDivKind.Valid {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (acct : EnclosedAccount k) : EnclosedDivKind k → Prop
  | .graph => (∀ a, 0 < acct.effVal V inp a) ∧ ¬ acct.G_div.IsElementary
  | .null => (∃ a, acct.effVal V inp a = 0) ∧ ∃ a, 0 < acct.effVal V inp a
  | .measured i₁ i₂ =>
      (∀ a, 0 < acct.effVal V inp a) ∧
        (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ |acct.effMean V inp i₁ - acct.effMean V inp i₂|

namespace EnclosedLevelOutcome

variable {n K k : ℕ}

/-- Semantic and charging guarantees of a return (Proposition 3.2.1 and Section 3.4(b)). -/
def Sem (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelOutcome k → Prop
  | .completed grants M_fin =>
      SlotCover inp.W_slot grants [] ∧
      inp.G.IsPerfectMatching M_fin ∧
      ∀ a b, (a, b) ∈ inp.G.edges → inp.score V grants a b ≤ inp.score V grants a (M_fin a)
  | .continued grants tail G' M' newA =>
      SlotCover inp.W_slot grants [tail] ∧
      (∀ a, 0 < inp.mval V a tail.toSet) ∧
      G'.edges ⊆ inp.G.edges ∧
      G'.numEdges < inp.G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a b, (a, b) ∈ G'.edges → newA a b = inp.score V grants a b) ∧
      (∀ a, G'.rowShortfall newA M' a ≤
        u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet) ∧
      (∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ G'.edges →
        gamma_margin K inp.j * inp.mval V a tail.toSet ≤
          inp.score V grants a (M' a) - inp.score V grants a b) ∧
      ∃ charge, GlobalComplexity.trialW C_w K inp.j ≤ charge ∧
        PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' charge
  | .earlyDivision acct kind => acct.Valid V inp ∧ kind.Valid V inp acct
  | .discrepancy D i₁ i₂ =>
      D.toSet ⊆ inp.W_slot.toSet ∧
      (N_prec k)⁻¹ ^ c_disc ≤
        |inp.mval V i₁ D.toSet / inp.mval V i₁ inp.W_slot.toSet -
          inp.mval V i₂ D.toSet / inp.mval V i₂ inp.W_slot.toSet|

/-- Postcondition of a call that used `q_used` queries. The query bound holds for every
outcome, so the layout that the parent discards is paid for as well. -/
def Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (out : EnclosedLevelOutcome k) (q_used : ℕ) : Prop :=
  (q_used : ℝ) ≤ levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp

lemma Valid.queries_le_trialW {C_w : ℝ} (hCw : 0 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {out : EnclosedLevelOutcome k} {q : ℕ}
    (h : out.Valid C_w V inp q) : (q : ℝ) ≤ GlobalComplexity.trialW C_w K inp.j :=
  h.1.trans (levelWorkBudget_le_trialW hCw K inp.j)

/-- The tail of a continuation meets the entrance tolerance of the next child in the list. -/
lemma continued_next_entrance {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    {grants : Fin k → List CakeSlot} {tail : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (h : (continued grants tail G' M' newA).Sem C_w V inp) (a : Fin k) :
    G'.rowShortfall newA M' a ≤ tau_0_tol TK.T_trial k * inp.mval V a tail.toSet := by
  obtain ⟨-, hpos, -, -, -, -, hshort, -⟩ := h
  have hu := u_cont_le_tau_0 hinp.K_cutoff hinp.K_lt hinp.k_le
    (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  exact (hshort a).trans (mul_le_mul_of_nonneg_right hu (hpos a).le)

end EnclosedLevelOutcome

/-- A level-`j` call as an `RWTree` with its specification, for the loop of the level above. -/
structure EnclosedLevelRunner (C_w : ℝ) (j : ℕ) where
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
    inp.j = j → inp.Valid j₀ V →
    SpecDep V (fun out q => out.Valid C_w V inp q) (run inp)

/-! ## Part 8: The two layouts after the preliminary stage -/

/-- One layout of a dense level-`j` call after the preliminary stage (Section F.2). -/
structure DenseLayout (n K k : ℕ) where
  /-- Pieces placed at each title before the children run: the base, the shell grant, faces,
  and the whole slots parked at the depot, including the other layout's working slot. -/
  placed : Fin k → List CakeSlot
  /-- The consecutive payment-shell grants of `T_a`, depot first (Lemma C.4). -/
  shellGrants : Fin k → CakeSlot
  /-- The cutoff reserve `C` of this layout (Section C.2). -/
  reserve : List CakeSlot
  /-- The level-`(j + 1)` entrance on this layout's working slot `W_a`. -/
  child : EnclosedLevelInput n K k

/-- What the preliminary stage hands to the loop and the audit. -/
structure DensePrelimState (n K k : ℕ) where
  layout : Fin 2 → DenseLayout n K k
  /-- Host of the anchor `R`, whole in both layouts (Section F.5). -/
  anchorHost : CakeSlot
  /-- One-sided error `b_i` from compressing old scores (Appendix D). -/
  bErr : Fin k → ℝ
  /-- Original reserve value `c_i^0` of Lemma C.4. -/
  c0 : Fin k → ℝ

/-- Postcondition of the preliminary stage of a dense level-`j` call on `inp`. -/
structure DensePrelimState.Valid {n K k : ℕ} (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k) : Prop where
  dense_level : inp.j ≤ GlobalComplexity.levelsH K
  child_j : ∀ a, (st.layout a).child.j = inp.j + 1
  child_frame : ∀ a, (st.layout a).child.buyers = inp.buyers ∧
    (st.layout a).child.inPB = inp.inPB ∧ (st.layout a).child.inPT = inp.inPT ∧
    (st.layout a).child.G = inp.G
  child_valid : ∀ a, (st.layout a).child.Valid j₀ V
  /-- The child's readers are readers of this call, so its measures are incoming ones. -/
  child_reps : ∀ a c, inp.clsRep (inp.cls ((st.layout a).child.clsRep c)) =
    (st.layout a).child.clsRep c
  cover : ∀ a, SlotCover inp.W_slot (st.layout a).placed
    ((st.layout a).child.W_slot :: (st.layout a).reserve)
  slots_disjoint : Disjoint (st.layout 0).child.W_slot.toSet (st.layout 1).child.W_slot.toSet
  /-- Each working slot is whole in the other layout (Section F.2). -/
  other_whole : ∀ a, ∃ l, (st.layout a).child.W_slot ∈ (st.layout a.rev).placed l
  shell_placed : ∀ a b, (st.layout a).shellGrants b ∈ (st.layout a).placed b
  anchor_whole : ∀ a, ∃ l, st.anchorHost ∈ (st.layout a).placed l
  bErr_nonneg : ∀ i, 0 ≤ st.bErr i
  reserve_le_c0 : ∀ a i, inp.mval V i (TK.slotListSet (st.layout a).reserve) ≤ st.c0 i

/-- Result of the preliminary stage: the two layouts, or an outcome that a preliminary test
already verified (a private-price payment, a placement, or a measurement on the intact slot). -/
inductive PrelimOutcome (n K k : ℕ)
  | ready (st : DensePrelimState n K k)
  | done (out : EnclosedLevelOutcome k)

def PrelimOutcome.Valid {n K k : ℕ} (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : PrelimOutcome n K k → Prop
  | .ready st => st.Valid j₀ V inp
  | .done out => out.Sem C_w V inp

/-! ## Part 9: The record of one layout at its stopping time -/

/-- One child call of a layout: its entrance, its return and its query count. -/
structure ChildStep (n K k : ℕ) where
  input : EnclosedLevelInput n K k
  out : EnclosedLevelOutcome k
  queries : ℕ

namespace ChildStep

variable {n K k : ℕ}

/-- Graph that the step hands back: `G'` after a continuation, else its entrance graph. -/
def retGraph (s : ChildStep n K k) : BipOpenGraph (Fin k) (Fin k) :=
  match s.out with
  | .continued _ _ G' _ _ => G'
  | _ => s.input.G

def IsContinued (s : ChildStep n K k) : Prop :=
  match s.out with
  | .continued .. => True
  | _ => False

/-- `s₂` starts on the tail, graph, matching and table that the continuation `s₁` returned,
with the same readers. -/
def Feeds (s₁ s₂ : ChildStep n K k) : Prop :=
  match s₁.out with
  | .continued _ tail G' M' newA =>
      s₂.input.j = s₁.input.j ∧ s₂.input.buyers = s₁.input.buyers ∧
      s₂.input.inPB = s₁.input.inPB ∧ s₂.input.inPT = s₁.input.inPT ∧
      (∀ a, s₂.input.reader a = s₁.input.reader a) ∧
      s₂.input.W_slot = tail ∧ s₂.input.G = G' ∧ s₂.input.M₀ = M' ∧ s₂.input.A_mod = newA
  | _ => False

end ChildStep

/-- The loop's record of one layout of the level-`j` call `inp`, started at `start`
(Sections 3.2(a), step 4, and F.1). -/
structure LayoutRecord.Valid {n K k : ℕ} (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp start : EnclosedLevelInput n K k) (steps : List (ChildStep n K k)) : Prop where
  head : ∃ s rest, steps = s :: rest ∧ s.input = start
  chained : ∀ i (h : i + 1 < steps.length), steps[i].Feeds steps[i + 1]
  valid : ∀ s ∈ steps, s.input.Valid j₀ V ∧ s.out.Valid C_w V s.input s.queries
  length_le : steps.length ≤ 128 ^ 3
  /-- Why the layout stopped: a child did not continue, the list is full, the final graph
  failed to be elementary, or the local stopping rule of level `j` fired. -/
  stopped : steps.length = 128 ^ 3 ∨ ∃ s ∈ steps.getLast?,
    ¬ s.IsContinued ∨ ¬ s.retGraph.IsElementary ∨
      IsLevelStopStep K inp.j (embedToPhase inp.inPB inp.inPT inp.G)
        (embedToPhase inp.inPB inp.inPT s.retGraph) ∨
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
        (inp.G.numEdges : ℝ) - (s.retGraph.numEdges : ℝ)

end LeanCubic.UpperBound.OracleDenseTypes
