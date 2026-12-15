import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates

/-!
# The enriched preliminary stage of a dense level-`j` call

`runDensePrelimFull` runs the preliminary stage of `OracleDensePrelim` and records what the loop
and the audit of a dense call need in order to read a child's result in the parent's measures.

1. Before cutting, we prune the entrance graph. An open edge whose forcing loss in the normalized
   entrance table is at least `ζ = 14 k F` is pruned, which leaves `LastScale.survivingGraph`.
   We shift the bases by the subsidies of the raised table (Section A.1). They support the optimal
   matching, leave slack `14 F` on every pruned edge, and total at most `10^{-7}`.
2. The cuts and tests are those of `OracleDensePrelim`. A failed test is a discrepancy on the
   intact slot.
3. When the tests pass, every open score in either layout is its normalized entrance score plus
   the title's subsidy and a common share, up to `5 δ` (`ExtCore.score_transfer`). From this we
   prove three things.
   * (a) Holding `W_a` unspent beside the placed pieces of layout `a` is a valid account, and its
     shortfall is a hundredth of its allowance (`entry_valid`, `entry_shortfall`).
   * (b) The parent's normalized deficit agrees with the child's table up to `10 δ`
     (`child_transfer`).
   * A discrepancy that the first child on `W_a` reports is a measured division of the parent on
     that account, at no cost (`lift_child_discrepancy`, and `lift_measured` for any sub-slot of
     `W_a`).
4. If the surviving graph is not elementary, the pruned edges are guarded on the entry account of
   layout `0`, and we return it as a graph division. Otherwise we hand on the layouts.

`intact_measured` turns any partition of the working slot with a discrepant part into a measured
division that grants nothing.

The stage asks exactly the queries of `runDensePrelim`, at most `22 k + 6 |activeEdges|`, which
fits `(30/64) levelWorkBudget C_w K j` for `C_w ≥ C_w_prelim_full` (`runDensePrelimFull_spec`).

Two parts of the preliminary stage are left out.
* The private-price exit of Appendix D.2 applies when the compressed old scores of a class have
  error `b_i` above the cap. This stage prices every child entry individually, so `b_i = 0`
  (`ExtCore.bErr_zero`) and that exit cannot fire.
* The stock of Section C.2 cuts the working slots, the shells and the anchor host from its own
  bank (`PreparedStockValid.hSpecialFromPublic`), and Appendix E places its pairs before the
  layouts are cut. Adding it means replacing the layout cut of `OracleDensePrelim` rather than
  extending it. The reserve therefore stays empty, and no placement record is attached.
-/

namespace LeanCubic.UpperBound.OracleDensePrelimFull

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Constants -/

/-- Constant of the query bound. The enriched stage asks exactly the queries of the stage in
`OracleDensePrelim`, since its pruning check and its accounts are computed from recorded values. -/
noncomputable def C_w_prelim_full : ℝ := 8000

lemma C_w_prelim_le_full : C_w_prelim ≤ C_w_prelim_full := by
  unfold C_w_prelim C_w_prelim_full; norm_num

/-- Pruning threshold `ζ = 14 k F` on forcing losses, in normalized entrance units. -/
noncomputable def ζp (k : ℕ) : ℝ := 14 * k * Fm k

section Constants

variable {k : ℕ}

lemma ζp_pos (hk : 1 ≤ k) : 0 < ζp k := by
  unfold ζp
  have := Fm_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma ζp_div (hk : 1 ≤ k) : ζp k / (k : ℝ) = 14 * Fm k := by
  unfold ζp
  have : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                           exact this.ne'
  field_simp

lemma δt_le_pow (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ 18000) : δt k ≤ (N_prec k)⁻¹ ^ m := by
  rw [δt_eq]
  have hm' : m ≤ c_disc := by unfold c_disc; exact hm
  generalize c_disc = c at hm' ⊢
  exact pow_le_pow_of_le_one (inv_N_pos hk).le (le_trans (inv_N_le hk) (by norm_num)) hm'

/-- The tolerance of an entrance test is tiny next to the reference mass `F`. -/
lemma thousand_δt_le_Fm (hk : 1 ≤ k) : 1000 * δt k ≤ Fm k := by
  have h4 := δt_le_pow hk (m := 4) (by norm_num)
  have hx := inv_N_le hk
  have h3 : 0 ≤ (N_prec k)⁻¹ ^ 3 := (inv_N_pow_pos hk 3).le
  have h43 : (N_prec k)⁻¹ ^ 4 = (N_prec k)⁻¹ * (N_prec k)⁻¹ ^ 3 := by ring
  have hmul : (N_prec k)⁻¹ * (N_prec k)⁻¹ ^ 3 ≤ 1 / 1000 * (N_prec k)⁻¹ ^ 3 :=
    mul_le_mul_of_nonneg_right hx h3
  unfold Fm
  linarith

/-- `8^j ≤ N` at every level `j ≤ H + 1` of a phase of size `K < 2k`. -/
lemma eight_pow_le {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) : (8 : ℝ) ^ j ≤ N_prec k := by
  have hT := scaleT_levelsH_le_of_cutoff hK
  set H := GlobalComplexity.levelsH K
  have h1 : 8 ^ j ≤ 8 * 8 ^ H := by
    calc 8 ^ j ≤ 8 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) hj
      _ = 8 * 8 ^ H := by ring
  have h2 : 8 ^ H ≤ 128 ^ (5 * H) :=
    calc 8 ^ H ≤ 128 ^ H := Nat.pow_le_pow_left (by norm_num) H
      _ ≤ 128 ^ (5 * H) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : GlobalComplexity.scaleT H = 128 ^ (5 * H) := rfl
  have hN : 8 ^ j ≤ 16 * k :=
    calc 8 ^ j ≤ 8 * 8 ^ H := h1
      _ ≤ 8 * 128 ^ (5 * H) := Nat.mul_le_mul_left 8 h2
      _ ≤ 8 * K := Nat.mul_le_mul_left 8 (h3 ▸ hT)
      _ ≤ 16 * k := by omega
  have hR : ((8 ^ j : ℕ) : ℝ) ≤ ((16 * k : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast at hR
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold N_prec
  linarith

/-- The division tolerance per buyer is at least `N^{-22}`. -/
lemma a_tol_div_ge (hk : 1 ≤ k) {j : ℕ} (h8 : (8 : ℝ) ^ j ≤ N_prec k) :
    (N_prec k)⁻¹ ^ 22 ≤ a_tol TK.A_trial k j / k := by
  unfold a_tol TK.A_trial
  have hx0 : 0 < (N_prec k)⁻¹ := inv_N_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h8' : (N_prec k)⁻¹ ≤ (8 : ℝ)⁻¹ ^ j := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) h8
  have hkx : (N_prec k)⁻¹ ≤ 1 / (k : ℝ) := by
    rw [one_div]
    refine inv_anti₀ hk0 ?_
    unfold N_prec
    linarith
  have h20 : 0 ≤ (N_prec k)⁻¹ ^ 20 := (inv_N_pow_pos hk 20).le
  calc (N_prec k)⁻¹ ^ 22 = (N_prec k)⁻¹ * (N_prec k)⁻¹ ^ 20 * (N_prec k)⁻¹ := by ring
    _ ≤ (8 : ℝ)⁻¹ ^ j * (N_prec k)⁻¹ ^ 20 * (1 / (k : ℝ)) := by
        gcongr
    _ = (8 : ℝ)⁻¹ ^ j * (N_prec k)⁻¹ ^ 20 / k := by ring

/-- The bound that makes the entry account's shortfall a hundredth of its allowance:
`2000 δ ≤ N^{-22} F`. -/
lemma two_thousand_δt_le (hk : 1 ≤ k) : 2000 * δt k ≤ (N_prec k)⁻¹ ^ 22 * Fm k := by
  have h28 := δt_le_pow hk (m := 28) (by norm_num)
  have hx := inv_N_le hk
  have hx0 := (inv_N_pos hk).le
  have h3 : (N_prec k)⁻¹ ^ 3 ≤ 1 / 10 ^ 9 :=
    calc (N_prec k)⁻¹ ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hx0 hx 3
      _ = 1 / 10 ^ 9 := by norm_num
  have h25 : 0 ≤ (N_prec k)⁻¹ ^ 25 := (inv_N_pow_pos hk 25).le
  have hsplit : (N_prec k)⁻¹ ^ 28 = (N_prec k)⁻¹ ^ 3 * (N_prec k)⁻¹ ^ 25 := by ring
  have hFm : (N_prec k)⁻¹ ^ 22 * Fm k = (N_prec k)⁻¹ ^ 25 := by unfold Fm; ring
  have hmul : (N_prec k)⁻¹ ^ 3 * (N_prec k)⁻¹ ^ 25 ≤ 1 / 10 ^ 9 * (N_prec k)⁻¹ ^ 25 :=
    mul_le_mul_of_nonneg_right h3 h25
  rw [hFm]
  linarith

/-- A measured division needs a gap of `N^{-c_gap}`, and a discrepancy carries `N^{-c_disc}`,
which is larger. -/
lemma gap_le_disc (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ (N_prec k)⁻¹ ^ c_disc := by
  have h : c_disc ≤ TK.c_gap_trial := by unfold c_disc TK.c_gap_trial; norm_num
  generalize c_disc = a at h ⊢
  generalize TK.c_gap_trial = b at h ⊢
  exact pow_le_pow_of_le_one (inv_N_pos hk).le (le_trans (inv_N_le hk) (by norm_num)) h

lemma residual_floor_le_one (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ TK.c_r_trial ≤ 1 := by
  generalize TK.c_r_trial = c
  exact pow_le_one₀ (inv_N_pos hk).le (le_trans (inv_N_le hk) (by norm_num))

lemma k_sq_mul_Fm_le (hk : 1 ≤ k) : (k : ℝ) ^ 2 * Fm k ≤ 1 / 10 ^ 9 := by
  have h := k_mul_Fm_le hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hF := Fm_pos hk
  have hk3 : (k : ℝ) ^ 3 * Fm k = 1 / 10 ^ 9 := by
    unfold Fm N_prec
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  nlinarith

/-- The pruning subsidies total at most `10^{-7}`. -/
lemma subsidy_budget (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * (tau_0_tol TK.T_trial k + ζp k / k) ≤ 1 / 10 ^ 7 := by
  have h1 := cube_mul_tau_0_le hk
  have h2 := k_sq_mul_Fm_le hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol; exact (inv_N_pow_pos hk _).le
  have hsq : (k : ℝ) ^ 2 * tau_0_tol TK.T_trial k ≤ (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k := by
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this hτ
  rw [ζp_div hk, mul_add]
  nlinarith

end Constants

/-! ## Part 2: Accounts that hold slots with zero refunds -/

section ZeroRefund

variable {Title : Type}

/-- A held slot with zero refunds and statistic `s`. -/
def held (s : ℝ) (S : CakeSlot) : TK.WeightedSlot Title := ⟨S, fun _ => 0, s⟩

@[simp] lemma held_slot (s : ℝ) (S : CakeSlot) : (held (Title := Title) s S).slot = S := rfl
@[simp] lemma held_refund (s : ℝ) (S : CakeSlot) :
    (held (Title := Title) s S).refund = fun _ => 0 := rfl
@[simp] lemma held_stat (s : ℝ) (S : CakeSlot) : (held (Title := Title) s S).stat = s := rfl

lemma residual_of_zero [Fintype Title] {e : TK.WeightedSlot Title} (h : e.refund = fun _ => 0) :
    TK.wslotResidual e = 1 := by
  unfold TK.wslotResidual; rw [h]; simp

lemma effVal_of_zero [Fintype Title] (v : CakeValuation) {E : List (TK.WeightedSlot Title)}
    (hz : ∀ e ∈ E, e.refund = fun _ => 0)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    TK.wslotEffVal v E = v.val (TK.wslotSet E) := by
  unfold TK.wslotEffVal TK.wslotSet
  rw [TK.val_slotListSet_eq_sum v _ hpw, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp [residual_of_zero (hz e he)]

lemma statInt_of_zero [Fintype Title] (v : CakeValuation) {E : List (TK.WeightedSlot Title)}
    (hz : ∀ e ∈ E, e.refund = fun _ => 0) :
    TK.wslotStatInt v E = (E.map fun e => e.stat * v.val e.slot.toSet).sum := by
  unfold TK.wslotStatInt
  congr 1
  apply List.map_congr_left
  intro e he
  simp [residual_of_zero (hz e he)]

lemma refundVal_of_zero (v : CakeValuation) {E : List (TK.WeightedSlot Title)}
    (hz : ∀ e ∈ E, e.refund = fun _ => 0) (l : Title) : TK.wslotRefundVal v E l = 0 := by
  unfold TK.wslotRefundVal
  rw [List.map_congr_left (g := fun _ => (0 : ℝ)) (fun e he => by rw [hz e he]; simp)]
  simp

end ZeroRefund

section HeldAccount

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- With zero refunds the effective score is the score after the grants. -/
lemma effScore_of_zero {acct : EnclosedAccount k} (hz : ∀ e ∈ acct.E, e.refund = fun _ => 0) :
    acct.effScore V inp = inp.score V acct.grants := by
  funext a l
  unfold EnclosedAccount.effScore
  rw [refundVal_of_zero _ hz, add_zero]

/-- With zero refunds the effective bank is the value of the held slots. -/
lemma effVal_eq_of_zero {acct : EnclosedAccount k} (hz : ∀ e ∈ acct.E, e.refund = fun _ => 0)
    (hpw : (acct.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (a : Fin k) : acct.effVal V inp a = inp.mval V a (TK.wslotSet acct.E) :=
  effVal_of_zero _ hz hpw

lemma refundTitles_of_zero {acct : EnclosedAccount k}
    (hz : ∀ e ∈ acct.E, e.refund = fun _ => 0) : acct.refundTitles = ∅ := by
  classical
  unfold EnclosedAccount.refundTitles
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨e, he, hne⟩
  rw [hz e he] at hne
  exact hne rfl

/-- An account whose held slots carry no refunds is valid once its pruned rivals are guarded and
its shortfall is within the allowance `a_j / k` of the held value. -/
theorem account_valid_of_zero {j₀ : ℕ} (hinp : inp.Valid j₀ V) {acct : EnclosedAccount k}
    (hcover : SlotCover inp.W_slot acct.grants (acct.E.map TK.WeightedSlot.slot))
    (hz : ∀ e ∈ acct.E, e.refund = fun _ => 0)
    (hstat : ∀ e ∈ acct.E, 0 ≤ e.stat ∧ e.stat ≤ 1)
    (hsub : acct.G_div.edges ⊆ inp.G.edges)
    (hM : acct.G_div.IsPerfectMatching acct.M_acct)
    (hguard : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ acct.G_div.edges →
      ∃ w, (a, w) ∈ acct.G_div.edges ∧
        gamma_margin K inp.j * inp.mval V a (TK.wslotSet acct.E) ≤
          inp.score V acct.grants a w - inp.score V acct.grants a b)
    (hshort : ∀ a, acct.G_div.rowShortfall (inp.score V acct.grants) acct.M_acct a ≤
      a_tol TK.A_trial k inp.j / k * inp.mval V a (TK.wslotSet acct.E)) :
    acct.Valid V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  refine
    { cover := hcover
      refund_nonneg := fun e he l => by rw [hz e he]
      residual_floor := fun e he => by
        rw [residual_of_zero (hz e he)]; exact residual_floor_le_one hk1
      stat_mem := hstat
      refund_titles := by rw [refundTitles_of_zero hz, Finset.card_empty]; exact Nat.zero_le _
      G_div_sub := hsub
      matching := hM
      guarded := hguard
      shortfall := fun a => ?_ }
  rw [effScore_of_zero hz, effVal_eq_of_zero hz hcover.rest_pw]
  exact hshort a

/-- A slot cover survives replacing the rest by another list of disjoint slots with the same
union. -/
lemma SlotCover.replace_rest {W : CakeSlot} {grants : Fin k → List CakeSlot}
    {L L' : List CakeSlot} (h : SlotCover W grants L)
    (hpw : L'.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hset : TK.slotListSet L' = TK.slotListSet L) : SlotCover W grants L' where
  grants_pw := h.grants_pw
  rest_pw := hpw
  grants_disj := h.grants_disj
  grants_rest_disj := fun b => by rw [hset]; exact h.grants_rest_disj b
  cover := by rw [hset]; exact h.cover

end HeldAccount

/-! ## Part 3: What the passed tests say about the scores -/

section Transfer

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- A row reads in the measure of its incoming representative. -/
lemma mval_rep (hinp : inp.Valid j₀ V) (row : Fin k) (S : Set ℝ) :
    inp.mval V (inp.clsRep (inp.cls row)) S = inp.mval V row S := by
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hinp.rep_cls]

/-- A passed test bounds the row's normalized value of the piece. -/
lemma pass_le (hinp : inp.Valid j₀ V) {ts : List (Test k)}
    (hpass : ∀ t ∈ ts, ¬ TestFails V inp t) {row : Fin k} {S : CakeSlot} {f : ℝ}
    (hmem : (⟨inp.clsRep (inp.cls row), S, f⟩ : Test k) ∈ ts) :
    |inp.mval V row S.toSet / inp.mval V row inp.W_slot.toSet - f| ≤ δt k := by
  have h := hpass _ hmem
  unfold TestFails at h
  simp only at h
  rw [mval_rep hinp, mval_rep hinp] at h
  exact not_lt.mp h

lemma mem_titleTests_base {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {p : Fin k → ℝ} {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    (⟨inp.clsRep (inp.cls row), base b, baseFrac inp p b⟩ : Test k) ∈
      titleTests inp sg base p := by
  refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
  refine List.mem_flatMap.mpr ⟨inp.clsRep (inp.cls row), ?_, by simp⟩
  rw [Finset.mem_toList]
  exact Finset.mem_image.mpr ⟨row, BipOpenGraph.mem_readers.mpr hrb, rfl⟩

lemma mem_titleTests_sg {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {p : Fin k → ℝ} {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) (a : Fin 2) :
    (⟨inp.clsRep (inp.cls row), sg a b, Fm k / k⟩ : Test k) ∈ titleTests inp sg base p := by
  refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
  refine List.mem_flatMap.mpr ⟨inp.clsRep (inp.cls row), ?_, ?_⟩
  · rw [Finset.mem_toList]
    exact Finset.mem_image.mpr ⟨row, BipOpenGraph.mem_readers.mpr hrb, rfl⟩
  · fin_cases a
    · simp
    · simp

lemma mem_specialTests_top (top : Fin 6 → CakeSlot) (r : Fin k) {i : Fin 6} (hi : i ≠ 5) :
    (⟨r, top i, Fm k⟩ : Test k) ∈ specialTests top := by
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
  fin_cases i <;> simp_all

lemma wIdx_ne_five (a : Fin 2) : wIdx a ≠ 5 := by fin_cases a <;> decide
lemma tIdx_ne_five (a : Fin 2) : tIdx a ≠ 5 := by fin_cases a <;> decide

/-- Value of the pieces placed at a title. -/
lemma val_placed (v : CakeValuation) {top : Fin 6 → CakeSlot} {sg : Fin 2 → Fin k → CakeSlot}
    {base : Fin k → CakeSlot} (h : CutFacts inp top sg base) (a : Fin 2) (b : Fin k) :
    v.val (TK.slotListSet (placed inp top sg base a b)) =
      v.val (base b).toSet + v.val (sg a b).toSet +
        (if b = inp.depot then
          v.val (top (wIdx a.rev)).toSet + v.val (top (tIdx a.rev)).toSet + v.val (top 2).toSet
        else 0) := by
  rw [TK.val_slotListSet_eq_sum v _ (placed_pairwise h a b)]
  unfold placed
  split_ifs
  · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  · simp

lemma mval_placed {top : Fin 6 → CakeSlot} {sg : Fin 2 → Fin k → CakeSlot}
    {base : Fin k → CakeSlot} (h : CutFacts inp top sg base) (a : Fin 2) (row b : Fin k) :
    inp.mval V row (TK.slotListSet (placed inp top sg base a b)) =
      inp.mval V row (base b).toSet + inp.mval V row (sg a b).toSet +
        (if b = inp.depot then
          inp.mval V row (top (wIdx a.rev)).toSet + inp.mval V row (top (tIdx a.rev)).toSet +
            inp.mval V row (top 2).toSet
        else 0) :=
  val_placed _ h a b

/-- The constant share of every title in either layout, in normalized entrance units. -/
noncomputable def cst (k : ℕ) (p : Fin k → ℝ) : ℝ := (1 - 2 * Fm k - ∑ l, p l) / k + Fm k / k

/-- A row's normalized value of the pieces placed at an open title is its share
`p_b + cst` up to `5 δ` (Section G.1). -/
theorem placed_transfer (hinp : inp.Valid j₀ V) {top : Fin 6 → CakeSlot}
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    (h : CutFacts inp top sg base)
    (hpass : ∀ t ∈ specialTests top ++ titleTests inp sg base p, ¬ TestFails V inp t)
    (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |inp.mval V row (TK.slotListSet (placed inp top sg base a b)) /
        inp.mval V row inp.W_slot.toSet - (p b + cst k p)| ≤ 5 * δt k := by
  have hs := hinp.mval_pos row
  have hδ := (δt_pos (k := k) (by have := hinp.two_le_k; omega)).le
  have hb := abs_le.mp (pass_le hinp hpass
    (List.mem_append_right _ (mem_titleTests_base (sg := sg) (base := base) (p := p) hrb)))
  have hg := abs_le.mp (pass_le hinp hpass
    (List.mem_append_right _ (mem_titleTests_sg (sg := sg) (base := base) (p := p) hrb a)))
  have hw := abs_le.mp (pass_le hinp hpass
    (List.mem_append_left _ (mem_specialTests_top top (inp.clsRep (inp.cls row))
      (wIdx_ne_five a.rev))))
  have ht := abs_le.mp (pass_le hinp hpass
    (List.mem_append_left _ (mem_specialTests_top top (inp.clsRep (inp.cls row))
      (tIdx_ne_five a.rev))))
  have hh := abs_le.mp (pass_le hinp hpass
    (List.mem_append_left _ (mem_specialTests_top top (inp.clsRep (inp.cls row))
      (i := 2) (by decide))))
  rw [mval_placed h a row b]
  set s := inp.mval V row inp.W_slot.toSet
  unfold baseFrac at hb
  unfold cst
  rw [abs_le]
  split_ifs at hb ⊢ with hdep
  · rw [add_div, add_div, add_div, add_div]
    constructor <;> linarith [hb.1, hb.2, hg.1, hg.2, hw.1, hw.2, ht.1, ht.2, hh.1, hh.2]
  · rw [add_zero, add_div]
    constructor <;> linarith [hb.1, hb.2, hg.1, hg.2]

/-- The normalized score of an open title after the layout's placements. -/
theorem score_transfer (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {top : Fin 6 → CakeSlot}
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    (h : CutFacts inp top sg base)
    (hpass : ∀ t ∈ specialTests top ++ titleTests inp sg base p, ¬ TestFails V inp t)
    (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |inp.score V (placed inp top sg base a) row b / inp.mval V row inp.W_slot.toSet -
        (normTable inp sv row b + p b + cst k p)| ≤ 5 * δt k := by
  have h1 := placed_transfer hinp h hpass a hrb
  unfold EnclosedLevelInput.score normTable
  rw [hsv, add_div]
  have : inp.A_mod row b / inp.mval V row inp.W_slot.toSet +
      inp.mval V row (TK.slotListSet (placed inp top sg base a b)) /
        inp.mval V row inp.W_slot.toSet -
      (inp.A_mod row b / inp.mval V row inp.W_slot.toSet + p b + cst k p) =
      inp.mval V row (TK.slotListSet (placed inp top sg base a b)) /
        inp.mval V row inp.W_slot.toSet - (p b + cst k p) := by ring
  rw [this]
  exact h1

/-- The row's normalized value of a working slot is `F` up to `δ`. -/
theorem W_transfer (hinp : inp.Valid j₀ V) {top : Fin 6 → CakeSlot}
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    (hpass : ∀ t ∈ specialTests top ++ titleTests inp sg base p, ¬ TestFails V inp t)
    (a : Fin 2) (row : Fin k) :
    |inp.mval V row (top (wIdx a)).toSet / inp.mval V row inp.W_slot.toSet - Fm k| ≤ δt k :=
  pass_le hinp hpass (List.mem_append_left _
    (mem_specialTests_top top (inp.clsRep (inp.cls row)) (wIdx_ne_five a)))

end Transfer

/-! ## Part 4: Shortfalls and leads after the placements -/

section Leads

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- If every open score is its normalized share up to `5 δ` and the subsidies support `M`, then
every row's open scores exceed its matched score by at most `10 δ` of the slot. -/
lemma score_sub_le_of_transfer {g : Fin k → List CakeSlot} {A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} {c δ : ℝ} {row l : Fin k}
    (hs : 0 < inp.mval V row inp.W_slot.toSet)
    (hT : ∀ b, (row, b) ∈ inp.G.edges →
      |inp.score V g row b / inp.mval V row inp.W_slot.toSet - (A row b + p b + c)| ≤ 5 * δ)
    (hsupp : inp.G.IsSupportingSubsidy A M p) (hM : inp.G.IsPerfectMatching M)
    (hrl : (row, l) ∈ inp.G.edges) :
    inp.score V g row l - inp.score V g row (M row) ≤ 10 * δ * inp.mval V row inp.W_slot.toSet := by
  have h1 := abs_le.mp (hT l hrl)
  have h2 := abs_le.mp (hT (M row) (hM row))
  have h3 := hsupp.2 row l hrl
  have hq : (inp.score V g row l - inp.score V g row (M row)) / inp.mval V row inp.W_slot.toSet ≤
      10 * δ := by
    rw [sub_div]; linarith [h1.1, h1.2, h2.1, h2.2]
  rwa [div_le_iff₀ hs] at hq

/-- A row's lead of its matched title over an open title is its supporting slack, up to `10 δ` of
the slot. -/
lemma lead_ge_of_transfer {g : Fin k → List CakeSlot} {A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} {c δ : ℝ} {row b : Fin k}
    (hs : 0 < inp.mval V row inp.W_slot.toSet)
    (hT : ∀ l, (row, l) ∈ inp.G.edges →
      |inp.score V g row l / inp.mval V row inp.W_slot.toSet - (A row l + p l + c)| ≤ 5 * δ)
    (hM : inp.G.IsPerfectMatching M) (hrb : (row, b) ∈ inp.G.edges) :
    (BipOpenGraph.supportSlack A M p row b - 10 * δ) * inp.mval V row inp.W_slot.toSet ≤
      inp.score V g row (M row) - inp.score V g row b := by
  have h1 := abs_le.mp (hT b hrb)
  have h2 := abs_le.mp (hT (M row) (hM row))
  have hq : BipOpenGraph.supportSlack A M p row b - 10 * δ ≤
      (inp.score V g row (M row) - inp.score V g row b) / inp.mval V row inp.W_slot.toSet := by
    unfold BipOpenGraph.supportSlack
    rw [sub_div]; linarith [h1.1, h1.2, h2.1, h2.2]
  rwa [le_div_iff₀ hs] at hq

/-- The guarded-deletion margin `γ_j` is below `13` at every level `j ≤ H + 1`. -/
lemma gamma_margin_le_13 {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    gamma_margin K j ≤ 13 := by
  unfold gamma_margin
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  rw [hH] at hj
  have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
  have hle : (j : ℝ) ≤ ((H_levels K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ H_levels K + 2)
  have : (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr hle
  linarith

end Leads

/-! ## Part 5: The enriched state and its accounts -/

/-- What the enriched preliminary stage hands to the loop and the audit: the two layouts of
`OracleDensePrelim`, together with the recorded slot values, the optimal matching, the subsidies
that shift the bases, and the graph that survives the forcing-loss pruning. -/
structure FullPrelimState (n K k : ℕ) where
  st : DensePrelimState n K k
  /-- Each row's recorded value `σ_a(W)` of the working slot. -/
  sv : Fin k → ℝ
  /-- The optimal matching of the normalized entrance table, which every child starts from. -/
  M : Fin k ≃ Fin k
  /-- Subsidies that support `M` and leave slack `14 F` on every pruned edge. -/
  p : Fin k → ℝ
  /-- The edges of forcing loss below `ζ = 14 k F` (`LastScale.survivingGraph`). -/
  G_surv : BipOpenGraph (Fin k) (Fin k)

namespace FullPrelimState

variable {n K k : ℕ}

/-- The entry account of layout `a`. The placed pieces are its grants, and the working slot `W_a`
and the reserve are held unspent with zero refunds. -/
def entryAccount (fs : FullPrelimState n K k) (a : Fin 2)
    (G_div : BipOpenGraph (Fin k) (Fin k)) : EnclosedAccount k where
  grants := (fs.st.layout a).placed
  E := ((fs.st.layout a).child.W_slot :: (fs.st.layout a).reserve).map (held 0)
  G_div := G_div
  M_acct := fs.M

/-- The account that measures a sub-slot `D` of `W_a`: the statistic is `1` on `D` and `0` on the
rest of `W_a`, so its effective mean in row `i` is `σ_i(D) / σ_i(W_a)`. -/
def measuredAccount (fs : FullPrelimState n K k) (a : Fin 2)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (D : CakeSlot) : EnclosedAccount k where
  grants := (fs.st.layout a).placed
  E := [held 0 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).1,
    held 1 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).2.1,
    held 0 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).2.2]
  G_div := G_div
  M_acct := fs.M

/-- The facts that the enriched stage proves about a state, except that the surviving graph is
elementary. A failed pruning check returns the entry account with these facts. -/
structure ExtCore (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) : Prop where
  base_valid : fs.st.Valid j₀ V inp
  sv_eq : ∀ a, fs.sv a = inp.mval V a inp.W_slot.toSet
  matching : inp.G.IsPerfectMatching fs.M
  optimal : ∀ M' : Fin k ≃ Fin k, inp.G.IsPerfectMatching M' →
    BipOpenGraph.matchingScore (normTable inp fs.sv) M' ≤
      BipOpenGraph.matchingScore (normTable inp fs.sv) fs.M
  supp : inp.G.IsSupportingSubsidy (normTable inp fs.sv) fs.M fs.p
  p_sum : ∑ l, fs.p l ≤ 1 / 10 ^ 7
  child_M : ∀ a, (fs.st.layout a).child.M₀ = fs.M
  child_table : ∀ a, (fs.st.layout a).child.A_mod =
    childTable inp fs.sv (normTable inp fs.sv) fs.M fs.p
  reserve_nil : ∀ a, (fs.st.layout a).reserve = []
  bErr_zero : ∀ i, fs.st.bErr i = 0
  surv_eq : ∀ hM : inp.G.perfectMatchings.Nonempty,
    fs.G_surv = LastScale.survivingGraph inp.G hM (normTable inp fs.sv) (ζp k)
  surv_matching : fs.G_surv.IsPerfectMatching fs.M
  /-- Every pruned edge has supporting slack at least `14 F`. -/
  pruned_slack : ∀ e ∈ inp.G.edges, e ∉ fs.G_surv.edges →
    14 * Fm k ≤ BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p e.1 e.2
  /-- Every row values each working slot at `F` of the slot, up to `δ`. -/
  W_frac : ∀ a row, |inp.mval V row (fs.st.layout a).child.W_slot.toSet /
    inp.mval V row inp.W_slot.toSet - Fm k| ≤ δt k
  /-- Every row values the anchor host at `F` of the slot, up to `δ`. -/
  anchor_frac : ∀ row, |inp.mval V row fs.st.anchorHost.toSet /
    inp.mval V row inp.W_slot.toSet - Fm k| ≤ δt k
  /-- **Score transfer.** In either layout, every open score is the normalized entrance score plus
  the title's subsidy and a common share, up to `5 δ`. -/
  score_transfer : ∀ a row b, (row, b) ∈ inp.G.edges →
    |inp.score V (fs.st.layout a).placed row b / inp.mval V row inp.W_slot.toSet -
      (normTable inp fs.sv row b + fs.p b + cst k fs.p)| ≤ 5 * δt k

/-- Postcondition of the enriched preliminary stage when it hands the layouts on. -/
structure ExtValid (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) : Prop extends ExtCore j₀ V inp fs where
  surv_elementary : fs.G_surv.IsElementary

end FullPrelimState

/-! ## Part 6: The accounts of a passed layout are valid -/

section Bounds

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma a_tol_div_ge_of_valid (hinp : inp.Valid j₀ V) :
    (N_prec k)⁻¹ ^ 22 ≤ a_tol TK.A_trial k inp.j / k := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  exact a_tol_div_ge hk1 (eight_pow_le (le_trans (le_max_left _ _) hinp.K_cutoff) hinp.K_lt
    hinp.j_le)

/-- A shortfall of `10 δ` of the slot is a hundredth of the division allowance on a held slot of
value about `F` of the slot. -/
lemma ten_δt_le (hinp : inp.Valid j₀ V) {s w : ℝ} (hs : 0 < s) (hw : |w / s - Fm k| ≤ δt k) :
    10 * δt k * s ≤ 1 / 100 * (a_tol TK.A_trial k inp.j / k) * w := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hX := a_tol_div_ge_of_valid hinp
  have hx22 : 0 ≤ (N_prec k)⁻¹ ^ 22 := (inv_N_pow_pos hk1 22).le
  have h2000 := two_thousand_δt_le hk1
  have h1000 := thousand_δt_le_Fm hk1
  have hδ := (δt_pos hk1).le
  have hwlo : Fm k / 2 * s ≤ w := by
    have h1 := (abs_le.mp hw).1
    have h2 : Fm k / 2 ≤ w / s := by linarith
    rwa [le_div_iff₀ hs] at h2
  have hFs : 0 ≤ Fm k / 2 * s := by have := (Fm_pos hk1).le; positivity
  have hmul : (N_prec k)⁻¹ ^ 22 * (Fm k / 2 * s) ≤ a_tol TK.A_trial k inp.j / k * w :=
    mul_le_mul hX hwlo hFs (hx22.trans hX)
  have hmul2 : 2000 * δt k * s ≤ (N_prec k)⁻¹ ^ 22 * Fm k * s :=
    mul_le_mul_of_nonneg_right h2000 hs.le
  nlinarith

end Bounds

namespace FullPrelimState

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {fs : FullPrelimState n K k}

section Core

variable (hinp : inp.Valid j₀ V) (h : fs.ExtCore j₀ V inp)
include hinp h

/-- An account on layout `a` that holds exactly `W_a` with zero refunds is valid for any graph
between the surviving graph and the entrance graph. -/
theorem account_valid (a : Fin 2) (acct : EnclosedAccount k)
    (hgr : acct.grants = (fs.st.layout a).placed) (hMa : acct.M_acct = fs.M)
    (hz : ∀ e ∈ acct.E, e.refund = fun _ => 0)
    (hstat : ∀ e ∈ acct.E, 0 ≤ e.stat ∧ e.stat ≤ 1)
    (hpw : (acct.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hset : TK.wslotSet acct.E = (fs.st.layout a).child.W_slot.toSet)
    (hsub : acct.G_div.edges ⊆ inp.G.edges) (hmatch : acct.G_div.IsPerfectMatching fs.M)
    (hpr : ∀ e ∈ inp.G.edges, e ∉ acct.G_div.edges →
      14 * Fm k ≤ BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p e.1 e.2) :
    acct.Valid V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hδ := (δt_pos hk1).le
  have h23 := thousand_δt_le_Fm hk1
  have hcover : SlotCover inp.W_slot acct.grants (acct.E.map TK.WeightedSlot.slot) := by
    have hc := h.base_valid.cover a
    rw [h.reserve_nil a] at hc
    rw [hgr]
    exact SlotCover.replace_rest hc hpw (by rw [TK.slotListSet_singleton]; exact hset)
  have hT : ∀ row b, (row, b) ∈ inp.G.edges →
      |inp.score V acct.grants row b / inp.mval V row inp.W_slot.toSet -
        (normTable inp fs.sv row b + fs.p b + cst k fs.p)| ≤ 5 * δt k := by
    rw [hgr]; exact h.score_transfer a
  refine account_valid_of_zero hinp hcover hz hstat hsub (hMa ▸ hmatch) ?_ ?_
  · intro row b hrb hnot
    refine ⟨fs.M row, hmatch row, ?_⟩
    have hs := hinp.mval_pos row
    have hlead := lead_ge_of_transfer hs (hT row) h.matching hrb
    have hsl := hpr (row, b) hrb hnot
    have hw := (abs_le.mp (h.W_frac a row)).2
    have hwhi : inp.mval V row (fs.st.layout a).child.W_slot.toSet ≤
        (Fm k + δt k) * inp.mval V row inp.W_slot.toSet := by
      have : inp.mval V row (fs.st.layout a).child.W_slot.toSet / inp.mval V row inp.W_slot.toSet ≤
          Fm k + δt k := by linarith
      rwa [div_le_iff₀ hs] at this
    have hγ := gamma_margin_le_13 (K := K) hinp.j_le
    have hγ0 : 0 ≤ gamma_margin K inp.j := by
      unfold gamma_margin; positivity
    rw [hset]
    have hmono : (BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p row b - 10 * δt k) *
        inp.mval V row inp.W_slot.toSet ≥ (14 * Fm k - 10 * δt k) * inp.mval V row inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    have hw0 : 0 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet :=
      (V (inp.reader row)).val_nonneg _
    have hγw : gamma_margin K inp.j * inp.mval V row (fs.st.layout a).child.W_slot.toSet ≤
        13 * ((Fm k + δt k) * inp.mval V row inp.W_slot.toSet) :=
      mul_le_mul hγ hwhi hw0 (by norm_num)
    nlinarith
  · intro row
    have hs := hinp.mval_pos row
    rw [hMa]
    refine BipOpenGraph.rowShortfall_le_of_forall ⟨fs.M row,
      BipOpenGraph.mem_neighbors.mpr (hmatch row)⟩ fun l hl => ?_
    have h1 := score_sub_le_of_transfer hs (hT row) h.supp h.matching (hsub hl)
    have h2 := ten_δt_le hinp hs (h.W_frac a row)
    have hX : 0 ≤ a_tol TK.A_trial k inp.j / k := by
      have := a_tol_div_ge_of_valid hinp
      exact le_trans (inv_N_pow_pos hk1 22).le this
    have hw0 : 0 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet :=
      (V (inp.reader row)).val_nonneg _
    rw [hset]
    nlinarith

omit hinp in
lemma surv_sub : fs.G_surv.edges ⊆ inp.G.edges := by
  intro e he
  have hMne : inp.G.perfectMatchings.Nonempty :=
    ⟨fs.M, BipOpenGraph.mem_perfectMatchings.mpr h.matching⟩
  rw [h.surv_eq hMne, LastScale.mem_survivingGraph_edges] at he
  exact he.1

omit hinp in
lemma entry_E (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) :
    (fs.entryAccount a G_div).E = [held 0 (fs.st.layout a).child.W_slot] := by
  simp [entryAccount, h.reserve_nil a]

/-- **Entry account (a).** Holding `W_a` unspent beside the placed pieces of layout `a` is a
valid account on the entrance graph. -/
theorem entry_valid (a : Fin 2) : (fs.entryAccount a inp.G).Valid V inp := by
  have hE := entry_E h a inp.G
  refine account_valid hinp h a _ rfl rfl ?_ ?_ ?_ ?_ subset_rfl h.matching ?_
  · intro e he; rw [hE, List.mem_singleton] at he; subst he; rfl
  · intro e he; rw [hE, List.mem_singleton] at he; subst he; norm_num
  · rw [hE]; exact List.pairwise_singleton _ _
  · rw [hE]; exact TK.slotListSet_singleton _
  · intro e he hne; exact absurd he hne

/-- The entry account on the surviving graph is valid as well: every pruned edge is guarded by the
matched title. -/
theorem entry_surv_valid (a : Fin 2) : (fs.entryAccount a fs.G_surv).Valid V inp := by
  have hE := entry_E h a fs.G_surv
  refine account_valid hinp h a _ rfl rfl ?_ ?_ ?_ ?_ (surv_sub h) h.surv_matching ?_
  · intro e he; rw [hE, List.mem_singleton] at he; subst he; rfl
  · intro e he; rw [hE, List.mem_singleton] at he; subst he; norm_num
  · rw [hE]; exact List.pairwise_singleton _ _
  · rw [hE]; exact TK.slotListSet_singleton _
  · exact h.pruned_slack

omit hinp in
lemma entry_effVal (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) (row : Fin k) :
    (fs.entryAccount a G_div).effVal V inp row =
      inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  have hE := entry_E h a G_div
  rw [effVal_eq_of_zero (fun e he => by rw [hE, List.mem_singleton] at he; subst he; rfl)
    (by rw [hE]; exact List.pairwise_singleton _ _), TK.wslotSet, hE]
  simp

lemma W_pos (a : Fin 2) (row : Fin k) :
    0 < inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hs := hinp.mval_pos row
  have h1 := (abs_le.mp (h.W_frac a row)).1
  have hF := thousand_δt_le_Fm hk1
  have hδ := (δt_pos hk1).le
  have hF0 := Fm_pos hk1
  have h2 : 0 < inp.mval V row (fs.st.layout a).child.W_slot.toSet /
      inp.mval V row inp.W_slot.toSet := by linarith
  exact (div_pos_iff_of_pos_right hs).mp h2

/-- **Entry account (a), quantitative.** The entry account's shortfall is at most a hundredth of
its allowance `a_j / k` of the held value. -/
theorem entry_shortfall (a : Fin 2) (row : Fin k) :
    inp.G.rowShortfall ((fs.entryAccount a inp.G).effScore V inp) fs.M row ≤
      1 / 100 * (a_tol TK.A_trial k inp.j / k) * (fs.entryAccount a inp.G).effVal V inp row := by
  have hE := entry_E h a inp.G
  have hz : ∀ e ∈ (fs.entryAccount a inp.G).E, e.refund = fun _ => 0 := by
    intro e he; rw [hE, List.mem_singleton] at he; subst he; rfl
  rw [effScore_of_zero hz, entry_effVal h]
  have hs := hinp.mval_pos row
  refine BipOpenGraph.rowShortfall_le_of_forall ⟨fs.M row,
    BipOpenGraph.mem_neighbors.mpr (h.matching row)⟩ fun l hl => ?_
  have h1 := score_sub_le_of_transfer hs (h.score_transfer a row) h.supp h.matching hl
  exact h1.trans (ten_δt_le hinp hs (h.W_frac a row))

/-- **Child-table transfer (b).** On every open edge, the parent's normalized deficit after the
placements of layout `a` is the child's table entry in the child reader's units, up to `10 δ`. -/
theorem child_transfer (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |(inp.score V (fs.st.layout a).placed row (fs.M row) -
        inp.score V (fs.st.layout a).placed row b) / inp.mval V row inp.W_slot.toSet +
      (fs.st.layout a).child.A_mod row b / inp.mval V (root inp row) inp.W_slot.toSet| ≤
      10 * δt k := by
  have hr := hinp.mval_pos (root inp row)
  have hc : (fs.st.layout a).child.A_mod row b / inp.mval V (root inp row) inp.W_slot.toSet =
      (normTable inp fs.sv row b + fs.p b) -
        (normTable inp fs.sv row (fs.M row) + fs.p (fs.M row)) := by
    rw [h.child_table a]
    unfold childTable
    rw [h.sv_eq, mul_div_assoc, mul_div_cancel₀ _ hr.ne']
  rw [hc, sub_div]
  have h1 := abs_le.mp (h.score_transfer a row b hrb)
  have h2 := abs_le.mp (h.score_transfer a row (fs.M row) (h.matching row))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Core

end FullPrelimState

/-! ## Part 7: Lifting a discrepancy on a working slot to a measured division -/

namespace FullPrelimState

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {fs : FullPrelimState n K k}

section Lift

variable (hinp : inp.Valid j₀ V) (h : fs.ExtCore j₀ V inp)
include hinp h

/-- The parent row whose measure a child row reads on `W_a`. -/
def parentRow (fs : FullPrelimState n K k) (a : Fin 2) (i : Fin k) : Fin k :=
  (fs.st.layout a).child.clsRep ((fs.st.layout a).child.cls i)

omit hinp in
/-- A child row reads in the measure of its parent row. -/
lemma child_mval (a : Fin 2) (i : Fin k) (S : Set ℝ) :
    (fs.st.layout a).child.mval V i S = inp.mval V (parentRow fs a i) S := by
  have hfr := (h.base_valid.child_frame a).1
  have hrep := h.base_valid.child_reps a ((fs.st.layout a).child.cls i)
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, parentRow, hfr, hrep]

omit hinp h in
lemma measured_E (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) (D : CakeSlot) :
    (fs.measuredAccount a G_div D).E =
      [held 0 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).1,
        held 1 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).2.1,
        held 0 (TK.splitSlotBy (fs.st.layout a).child.W_slot D).2.2] := rfl

omit hinp h in
lemma measured_facts (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) (D : CakeSlot) :
    (∀ e ∈ (fs.measuredAccount a G_div D).E, e.refund = fun _ => 0) ∧
    (∀ e ∈ (fs.measuredAccount a G_div D).E, 0 ≤ e.stat ∧ e.stat ≤ 1) ∧
    ((fs.measuredAccount a G_div D).E.map TK.WeightedSlot.slot).Pairwise
      (fun S T => Disjoint S.toSet T.toSet) ∧
    TK.wslotSet (fs.measuredAccount a G_div D).E = (fs.st.layout a).child.W_slot.toSet := by
  have hsp := TK.splitSlotBy_spec (fs.st.layout a).child.W_slot D
  obtain ⟨d12, d13, d23, hU, -, -⟩ := hsp
  rw [measured_E]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  · simp only [List.map_cons, List.map_nil, held_slot, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true]
    exact ⟨⟨d12, d13⟩, d23⟩
  · rw [TK.wslotSet]
    simp only [List.map_cons, List.map_nil, held_slot, TK.slotListSet_cons, TK.slotListSet_nil,
      Set.union_empty]
    rw [← Set.union_assoc]
    exact hU

/-- The measured account on layout `a` is valid for any graph between the surviving graph and the
entrance graph. -/
theorem measured_valid (a : Fin 2) (D : CakeSlot) :
    (fs.measuredAccount a inp.G D).Valid V inp := by
  obtain ⟨hz, hstat, hpw, hset⟩ := measured_facts (fs := fs) a inp.G D
  exact account_valid hinp h a _ rfl rfl hz hstat hpw hset subset_rfl h.matching
    (fun e he hne => absurd he hne)

omit hinp h in
lemma measured_effVal (a : Fin 2) (D : CakeSlot) (row : Fin k) :
    (fs.measuredAccount a inp.G D).effVal V inp row =
      inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  obtain ⟨hz, -, hpw, hset⟩ := measured_facts (fs := fs) a inp.G D
  rw [effVal_eq_of_zero hz hpw, hset]

omit hinp h in
lemma measured_effMean (a : Fin 2) {D : CakeSlot}
    (hD : D.toSet ⊆ (fs.st.layout a).child.W_slot.toSet) (row : Fin k) :
    (fs.measuredAccount a inp.G D).effMean V inp row =
      inp.mval V row D.toSet / inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  obtain ⟨hz, -, -, -⟩ := measured_facts (fs := fs) a inp.G D
  have hmid : (TK.splitSlotBy (fs.st.layout a).child.W_slot D).2.1.toSet =
      (fs.st.layout a).child.W_slot.toSet ∩ D.toSet := by
    have := TK.splitSlotBy_spec (fs.st.layout a).child.W_slot D
    exact this.2.2.2.2.1
  unfold EnclosedAccount.effMean
  rw [measured_effVal a D row, statInt_of_zero _ hz, measured_E]
  simp only [List.map_cons, List.map_nil, held_stat, held_slot, List.sum_cons, List.sum_nil,
    zero_mul, one_mul, zero_add, add_zero]
  rw [hmid, Set.inter_eq_right.mpr hD]
  rfl

/-- **Lifting a measurement.** A sub-slot `D ⊆ W_a` on which two rows' values, normalized on
`W_a`, differ by at least `N^{-c_gap}` gives a measured division of the parent on the entry
account of layout `a`. It costs no queries. -/
theorem lift_measured {C_w : ℝ} (a : Fin 2) {D : CakeSlot}
    (hD : D.toSet ⊆ (fs.st.layout a).child.W_slot.toSet) {i₁ i₂ : Fin k}
    (hgap : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤
      |inp.mval V i₁ D.toSet / inp.mval V i₁ (fs.st.layout a).child.W_slot.toSet -
        inp.mval V i₂ D.toSet / inp.mval V i₂ (fs.st.layout a).child.W_slot.toSet|) :
    (EnclosedLevelOutcome.earlyDivision (fs.measuredAccount a inp.G D)
      (.measured i₁ i₂)).Sem C_w V inp := by
  refine ⟨measured_valid hinp h a D, fun row => ?_, ?_⟩
  · rw [measured_effVal a D row]; exact W_pos hinp h a row
  · rw [measured_effMean a hD, measured_effMean a hD]; exact hgap

/-- **Lifting a child's discrepancy.** If the child on `W_a` reports a discrepancy, the parent
divides its entry account of layout `a` at once, measured between the two parent rows whose
measures the child rows read. -/
theorem lift_child_discrepancy {C_w C_w' : ℝ} (a : Fin 2) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hdisc : (EnclosedLevelOutcome.discrepancy D i₁ i₂).Sem C_w' V (fs.st.layout a).child) :
    (EnclosedLevelOutcome.earlyDivision (fs.measuredAccount a inp.G D)
      (.measured (parentRow fs a i₁) (parentRow fs a i₂))).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hD, hgap⟩ := hdisc
  refine lift_measured hinp h a hD ?_
  rw [child_mval h, child_mval h, child_mval h, child_mval h] at hgap
  exact (gap_le_disc hk1).trans hgap

end Lift

end FullPrelimState

/-! ## Part 8: The query tree -/

section Tree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The graph that survives the forcing-loss pruning at `ζ` (`LastScale.survivingGraph`). -/
noncomputable def survG (A : Fin k → Fin k → ℝ) : BipOpenGraph (Fin k) (Fin k) :=
  if h : inp.G.perfectMatchings.Nonempty then LastScale.survivingGraph inp.G h A (ζp k) else inp.G

/-- The pruned edges: the open edges of forcing loss at least `ζ`. -/
noncomputable def prunedSet (A : Fin k → Fin k → ℝ) : Finset (Fin k × Fin k) :=
  inp.G.edges \ (survG inp A).edges

/-- Subsidies of the raised table (Section A.1). They support `M` and leave slack `ζ / k = 14 F`
on every pruned edge. -/
noncomputable def prunedSubsidy (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) : Fin k → ℝ :=
  inp.G.minSubsidy (BipOpenGraph.raisedTable A (prunedSet inp A) (ζp k)) M

/-- The subsidies of the enriched stage, computed from the recorded slot values. -/
noncomputable def subs (sv : Fin k → ℝ) : Fin k → ℝ :=
  prunedSubsidy inp (normTable inp sv) (optMatch inp (normTable inp sv))

/-- The state built from the cuts and the recorded values. -/
noncomputable def mkFull (top : Fin 6 → CakeSlot) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (sv : Fin k → ℝ) (vWs : Fin 2 → ℝ) : FullPrelimState n K k where
  st := mkState inp top sg base sv (normTable inp sv) (optMatch inp (normTable inp sv))
    (subs inp sv) vWs
  sv := sv
  M := optMatch inp (normTable inp sv)
  p := subs inp sv
  G_surv := survG inp (normTable inp sv)

end Tree

/-- Result of the enriched preliminary stage: the two layouts with their accounts, or an outcome
that a preliminary check already verified (a discrepancy on the intact slot, or a graph division
on the entry account). -/
inductive FullPrelimOutcome (n K k : ℕ)
  | ready (fs : FullPrelimState n K k)
  | done (out : EnclosedLevelOutcome k)

namespace FullPrelimOutcome

variable {n K k : ℕ}

def Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    FullPrelimOutcome n K k → Prop
  | .ready fs => fs.ExtValid j₀ V inp
  | .done out => out.Sem C_w V inp

/-- The outcome seen by the interface of `OracleDenseTypes`. -/
def toPrelim : FullPrelimOutcome n K k → PrelimOutcome n K k
  | .ready fs => .ready fs.st
  | .done out => .done out

theorem Valid.toPrelim {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {out : FullPrelimOutcome n K k}
    (h : out.Valid C_w j₀ V inp) : out.toPrelim.Valid C_w j₀ V inp := by
  cases out with
  | ready fs => exact h.base_valid
  | done out => exact h

end FullPrelimOutcome

section Tree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

open Classical in
/-- The pruning check after the tests pass: if the surviving graph is not elementary, divide the
entry account of layout `0` on it. -/
noncomputable def finish (fs : FullPrelimState n K k) : FullPrelimOutcome n K k :=
  if fs.G_surv.IsElementary then .ready fs
  else .done (.earlyDivision (fs.entryAccount 0 fs.G_surv) .graph)

/-- **The enriched preliminary stage** of a dense level-`j` call. It asks the queries of
`runDensePrelim`, with bases shifted by the subsidies of the forcing-loss pruning, and ends with
the pruning check. -/
noncomputable def runDensePrelimFull : RWTree n (FullPrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      (TK.cutConsecutiveSubslots (refBuyer inp) 6 (by norm_num) inp.W_slot
          (fun i => topFrac k i * inp.vW)).bind fun top =>
        (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 3)
            (fun _ => Fm k / k * inp.vW)).bind fun sg0 =>
          (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 4)
              (fun _ => Fm k / k * inp.vW)).bind fun sg1 =>
            (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 5)
                (fun b => baseFrac inp (subs inp sv) b * inp.vW)).bind fun base =>
              (runTests inp (specialTests top ++
                  titleTests inp ![sg0, sg1] base (subs inp sv))).bind fun res =>
                match res with
                | some t => .pure (.done (.discrepancy t.slot t.row inp.r_ref))
                | none =>
                    (readChildVW inp top).map fun vWs =>
                      finish (mkFull inp top ![sg0, sg1] base sv vWs)
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end Tree

/-! ## Part 9: The forcing-loss pruning -/

section Pruning

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma survG_eq (A : Fin k → Fin k → ℝ) (hM : inp.G.perfectMatchings.Nonempty) :
    survG inp A = LastScale.survivingGraph inp.G hM A (ζp k) := by
  unfold survG
  exact dite_eq_left hM

lemma prunedSet_loss (A : Fin k → Fin k → ℝ) (hM : inp.G.perfectMatchings.Nonempty) :
    ∀ i l, (i, l) ∈ prunedSet inp A → inp.G.HasForcingLossAtLeast hM A (ζp k) i l := by
  intro i l hil
  unfold prunedSet at hil
  rw [Finset.mem_sdiff, survG_eq A hM, LastScale.mem_survivingGraph_edges] at hil
  by_contra hno
  exact hil.2 ⟨hil.1, hno⟩

lemma prunedSet_sub (A : Fin k → Fin k → ℝ) : prunedSet inp A ⊆ inp.G.edges :=
  Finset.sdiff_subset

/-- What the pruning subsidies give, for the optimal matching of the normalized table. -/
theorem pruning_facts (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) :
    let A := normTable inp sv
    let M := optMatch inp A
    inp.G.IsPerfectMatching M ∧
    (∀ M' : Fin k ≃ Fin k, inp.G.IsPerfectMatching M' →
      BipOpenGraph.matchingScore A M' ≤ BipOpenGraph.matchingScore A M) ∧
    inp.G.IsSupportingSubsidy A M (subs inp sv) ∧
    ∑ l, subs inp sv l ≤ 1 / 10 ^ 7 ∧
    (survG inp A).IsPerfectMatching M ∧
    (∀ e ∈ inp.G.edges, e ∉ (survG inp A).edges →
      14 * Fm k ≤ BipOpenGraph.supportSlack A M (subs inp sv) e.1 e.2) := by
  intro A M
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hM := BipOpenGraph.mem_perfectMatchings.mp hMmem
  have hζ := ζp_pos hk1
  have hloss := prunedSet_loss (inp := inp) A hMne
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro M' hM'
    rw [hopt]
    exact inp.G.matchingScore_le_maxMatchingScore hMne A
      (BipOpenGraph.mem_perfectMatchings.mpr hM')
  · exact BipOpenGraph.isSupportingSubsidy_raisedTable_minSubsidy hMne A hMmem hopt hζ hloss
  · have h := BipOpenGraph.sum_raisedTable_minSubsidy_le_sq hMne A
      (BipOpenGraph.mem_perfectMatchings.mpr hinp.matching) hMmem hopt
      (rowShortfall_normTable_le hinp hsv) hζ hloss
    rw [hcard] at h
    exact h.trans (subsidy_budget hk1)
  · intro i
    rw [survG_eq A hMne, LastScale.mem_survivingGraph_edges]
    refine ⟨hM i, fun hhas => ?_⟩
    have hle := hhas M (inp.G.mem_matchingsThrough.mpr ⟨hMmem, rfl⟩)
    rw [hopt] at hle
    linarith
  · rintro ⟨i, l⟩ he hne
    have hpr : (i, l) ∈ prunedSet inp A := Finset.mem_sdiff.mpr ⟨he, hne⟩
    have h := BipOpenGraph.supportSlack_raisedTable_minSubsidy hMne A hMmem hopt hζ
      (prunedSet_sub A) hloss hpr
    rw [hcard, ζp_div hk1] at h
    exact h

/-- Bases stay nonnegative under subsidies of total at most `10^{-7}`. -/
lemma baseFrac_nonneg_of_small (hk : 1 ≤ k) {p : Fin k → ℝ} (hp : ∀ l, 0 ≤ p l)
    (hP : ∑ l, p l ≤ 1 / 10 ^ 7) (b : Fin k) : 0 ≤ baseFrac inp p b := by
  have hkF := k_mul_Fm_le hk
  have hF := Fm_le hk
  have hF0 := (Fm_pos hk).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hshare : 3 * Fm k ≤ (1 - 2 * Fm k - ∑ l, p l) / k := by
    rw [le_div_iff₀ hk0]
    nlinarith
  unfold baseFrac
  have := hp b
  split_ifs <;> linarith

end Pruning

/-! ## Part 10: The specification -/

section Main

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The facts of a state whose tests passed. -/
theorem mkFull_core {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {top : Fin 6 → CakeSlot} {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    (hcut : CutFacts inp top sg base)
    (hpass : ∀ t ∈ specialTests top ++ titleTests inp sg base (subs inp sv),
      ¬ TestFails V inp t)
    {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (top (wIdx a)).toSet) :
    (mkFull inp top sg base sv vWs).ExtCore j₀ V inp := by
  obtain ⟨hM, hopt, hsupp, hP, hsM, hslack⟩ := pruning_facts hinp hsv
  have hposW : ∀ (a : Fin 2) r, inp.clsRep (inp.cls r) = r →
      0 < inp.mval V r (top (wIdx a)).toSet := fun a r _ =>
    pos_of_pass hinp (hpass _ (List.mem_append_left _ (mem_specialTests top r a)))
  exact
    { base_valid := mkState_valid hinp hdense hsv hsupp hM hcut hposW hvWs
      sv_eq := hsv
      matching := hM
      optimal := hopt
      supp := hsupp
      p_sum := hP
      child_M := fun _ => rfl
      child_table := fun _ => rfl
      reserve_nil := fun _ => rfl
      bErr_zero := fun _ => rfl
      surv_eq := fun hM' => survG_eq _ hM'
      surv_matching := hsM
      pruned_slack := hslack
      W_frac := fun a row => W_transfer hinp hpass a row
      anchor_frac := fun row => pass_le hinp hpass (List.mem_append_left _
        (mem_specialTests_top top (inp.clsRep (inp.cls row)) (i := 2) (by decide)))
      score_transfer := fun a row b hrb => score_transfer hinp hsv hcut hpass a hrb }

/-- The pruning check returns a valid outcome. -/
theorem finish_valid {C_w : ℝ} {j₀ : ℕ} (hinp : inp.Valid j₀ V) {fs : FullPrelimState n K k}
    (h : fs.ExtCore j₀ V inp) : (finish fs).Valid C_w j₀ V inp := by
  classical
  unfold finish
  split_ifs with helem
  · exact { h with surv_elementary := helem }
  · refine ⟨FullPrelimState.entry_surv_valid hinp h 0, fun row => ?_, helem⟩
    rw [FullPrelimState.entry_effVal h]
    exact FullPrelimState.W_pos hinp h 0 row

/-- **The enriched preliminary stage.** For a valid dense entrance, `runDensePrelimFull` returns a
discrepancy on the intact working slot, a graph division on the entry account of layout `0`, or two
layouts with valid entry accounts and the score and child-table transfers. It asks at most
`(30/64) levelWorkBudget C_w K j` queries. -/
theorem runDensePrelimFull_spec {j₀ : ℕ} {C_w : ℝ} (hCw : C_w_prelim_full ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp)
      (runDensePrelimFull inp) := by
  have hCw' : C_w_prelim ≤ C_w := C_w_prelim_le_full.trans hCw
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold runDensePrelimFull
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  obtain ⟨hM, -, hsupp, hP, -, -⟩ := pruning_facts hinp hsv
  have hp0 : ∀ l, 0 ≤ subs inp sv l := fun l => inp.G.minSubsidy_nonneg _ _ l
  have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
    mul_nonneg (div_nonneg (Fm_pos hk1).le (Nat.cast_nonneg k)) hvW0.le
  refine (cut_spec V inp 6 (by norm_num) inp.W_slot (fun i => topFrac k i * inp.vW)
    (fun i => mul_nonneg (topFrac_nonneg hk1 i) hvW0.le) ?_).bind
    fun top q₂ ⟨⟨htopP, htopU, htopV⟩, hq₂⟩ => ?_
  · rw [← Finset.sum_mul, sum_topFrac, one_mul]
    exact hinp.vW_eq
  refine (cut_spec V inp k hk1 (top 3) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg0 q₃ ⟨⟨h0P, h0U, h0V⟩, hq₃⟩ => ?_
  · rw [htopV 3, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 4) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg1 q₄ ⟨⟨h1P, h1U, h1V⟩, hq₄⟩ => ?_
  · rw [htopV 4, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 5) (fun b => baseFrac inp (subs inp sv) b * inp.vW)
    (fun b => mul_nonneg (baseFrac_nonneg_of_small hk1 hp0 hP b) hvW0.le) ?_).bind
    fun base q₅ ⟨⟨hbP, hbU, hbV⟩, hq₅⟩ => ?_
  · rw [← Finset.sum_mul, sum_baseFrac hk1, htopV 5]
    simp [topFrac]
  have hcut : CutFacts inp top ![sg0, sg1] base :=
    { topD := htopP.pairwise_disjoint
      topU := htopU
      sgT := fun a t => by
        fin_cases a
        · exact h0P.subset_shell t
        · exact h1P.subset_shell t
      sgD := fun a => by
        fin_cases a
        · exact h0P.pairwise_disjoint
        · exact h1P.pairwise_disjoint
      sgU := fun a => by
        fin_cases a
        · exact h0U
        · exact h1U
      baseT := hbP.subset_shell
      baseD := hbP.pairwise_disjoint
      baseU := hbU }
  have hsgV : ∀ a t, (V (refBuyer inp)).val ((![sg0, sg1] : Fin 2 → Fin k → CakeSlot) a t).toSet =
      Fm k / k * inp.vW := by
    intro a t
    fin_cases a
    · exact h0V t
    · exact h1V t
  have hlen : (specialTests top ++ titleTests inp ![sg0, sg1] base (subs inp sv)).length =
      5 * k + 3 * ∑ b, (readerReps inp b).card := by
    rw [List.length_append, length_specialTests, length_titleTests]
  refine (runTests_spec V inp _).bind fun res q₆ ⟨hq₆, hres⟩ => ?_
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := tests_ok hcut htopV hsgV hbV hmem
      refine .pure ⟨prelim_queries_le hCw' hinp hdense (by omega), ?_⟩
      exact discrepancy_sem (C_w := C_w) hinp hsub hval hfail
  | none =>
      refine (readChildVW_spec V inp top).map fun vWs q₇ ⟨hvWs, hq₇⟩ => ⟨?_, ?_⟩
      · exact prelim_queries_le hCw' hinp hdense (by omega)
      · exact finish_valid hinp (mkFull_core hinp hdense hsv hcut hres hvWs)

end Main

/-! ## Part 11: A measured division on the intact slot -/

section Intact

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The account that grants nothing and holds a partition `L` of the working slot, with
statistic `1` on the flagged slots and `0` on the others, on the entrance graph and matching. -/
def intactAccount (inp : EnclosedLevelInput n K k) (L : List (CakeSlot × Bool)) :
    EnclosedAccount k where
  grants := fun _ => []
  E := L.map fun x => held (if x.2 then 1 else 0) x.1
  G_div := inp.G
  M_acct := inp.M₀

/-- The flagged part of a partition. -/
def flaggedSet (L : List (CakeSlot × Bool)) : Set ℝ :=
  TK.slotListSet ((L.filter fun x => x.2).map Prod.fst)

lemma intact_E_slots (L : List (CakeSlot × Bool)) :
    (intactAccount inp L).E.map TK.WeightedSlot.slot = L.map Prod.fst := by
  simp [intactAccount, List.map_map, Function.comp_def]

lemma intact_zero (L : List (CakeSlot × Bool)) :
    ∀ e ∈ (intactAccount inp L).E, e.refund = fun _ => 0 := by
  intro e he
  simp only [intactAccount, List.mem_map] at he
  obtain ⟨x, -, rfl⟩ := he
  rfl

lemma statInt_flagged (v : CakeValuation) :
    ∀ L : List (CakeSlot × Bool),
      (L.map Prod.fst).Pairwise (fun S T => Disjoint S.toSet T.toSet) →
      ((L.map fun x => held (Title := Fin k) (if x.2 then 1 else 0) x.1).map
          fun e => e.stat * v.val e.slot.toSet).sum = v.val (flaggedSet L)
  | [], _ => by simp [flaggedSet]
  | x :: L, hpw => by
      rw [List.map_cons, List.pairwise_cons] at hpw
      obtain ⟨hhead, hpw'⟩ := hpw
      have ih := statInt_flagged v L hpw'
      simp only [List.map_cons, List.sum_cons, held_stat, held_slot]
      rw [ih]
      unfold flaggedSet
      cases hx : x.2
      · simp [hx]
      · simp only [hx, ite_true, one_mul, List.filter_cons_of_pos, List.map_cons,
          TK.slotListSet_cons]
        have hdisj : Disjoint x.1.toSet (TK.slotListSet ((L.filter fun x => x.2).map Prod.fst)) := by
          rw [Set.disjoint_left]
          intro y hy hy'
          simp only [TK.slotListSet, Set.mem_iUnion, List.mem_map, List.mem_filter] at hy'
          obtain ⟨S, ⟨z, ⟨hz, -⟩, rfl⟩, hyS⟩ := hy'
          exact Set.disjoint_left.mp (hhead z.1 (List.mem_map_of_mem hz)) hy hyS
        rw [v.val_union_disjoint hdisj (TK.measurableSet_slotListSet _)]

/-- **A measured division on the intact slot.** A partition `L` of `W` into disjoint slots whose
flagged part `X` has `σ_{i₁}(X)/σ_{i₁}(W)` and `σ_{i₂}(X)/σ_{i₂}(W)` at least `N^{-c_gap}` apart
gives a measured division of the call that grants nothing. It costs no queries, so a failed
payment or test on the unspent bank (Lemma A.3, Appendix D.2) ends the call at once. -/
theorem intact_measured {C_w : ℝ} (hinp : inp.Valid j₀ V) {L : List (CakeSlot × Bool)}
    (hpw : (L.map Prod.fst).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hU : TK.slotListSet (L.map Prod.fst) = inp.W_slot.toSet) {i₁ i₂ : Fin k}
    (hgap : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤
      |inp.mval V i₁ (flaggedSet L) / inp.mval V i₁ inp.W_slot.toSet -
        inp.mval V i₂ (flaggedSet L) / inp.mval V i₂ inp.W_slot.toSet|) :
    (EnclosedLevelOutcome.earlyDivision (intactAccount inp L) (.measured i₁ i₂)).Sem
      C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hz := intact_zero (inp := inp) L
  have hslots := intact_E_slots (inp := inp) L
  have hpwE : ((intactAccount inp L).E.map TK.WeightedSlot.slot).Pairwise
      (fun S T => Disjoint S.toSet T.toSet) := by rw [hslots]; exact hpw
  have hset : TK.wslotSet (intactAccount inp L).E = inp.W_slot.toSet := by
    rw [TK.wslotSet, hslots, hU]
  have hcover : SlotCover inp.W_slot (intactAccount inp L).grants
      ((intactAccount inp L).E.map TK.WeightedSlot.slot) :=
    { grants_pw := fun _ => List.Pairwise.nil
      rest_pw := hpwE
      grants_disj := fun _ _ _ => by simp [intactAccount]
      grants_rest_disj := fun _ => by simp [intactAccount]
      cover := by
        show (⋃ _b : Fin k, TK.slotListSet []) ∪ _ = _
        rw [TK.slotListSet_nil, Set.iUnion_empty, Set.empty_union]
        exact hset }
  have hscore : inp.score V (intactAccount inp L).grants = inp.A_mod := by
    funext a l
    simp [EnclosedLevelInput.score, intactAccount, EnclosedLevelInput.mval]
  have heff : ∀ a, (intactAccount inp L).effVal V inp a = inp.mval V a inp.W_slot.toSet := by
    intro a; rw [effVal_eq_of_zero hz hpwE, hset]
  have hvalid : (intactAccount inp L).Valid V inp := by
    refine account_valid_of_zero hinp hcover hz ?_ subset_rfl hinp.matching
      (fun _ _ he hne => absurd he hne) ?_
    · intro e he
      simp only [intactAccount, List.mem_map] at he
      obtain ⟨x, -, rfl⟩ := he
      split_ifs <;> norm_num
    · intro a
      rw [hscore, hset]
      have h1 := hinp.entrance_shortfall a
      have hX := a_tol_div_ge_of_valid hinp
      have hτ : tau_0_tol TK.T_trial k ≤ (N_prec k)⁻¹ ^ 22 := by
        unfold tau_0_tol TK.T_trial
        exact pow_le_pow_of_le_one (inv_N_pos hk1).le
          (le_trans (inv_N_le hk1) (by norm_num)) (by norm_num)
      have hs := (hinp.mval_pos a).le
      exact h1.trans (mul_le_mul_of_nonneg_right (hτ.trans hX) hs)
  refine ⟨hvalid, fun a => by rw [heff]; exact hinp.mval_pos a, ?_⟩
  have hmean : ∀ a, (intactAccount inp L).effMean V inp a =
      inp.mval V a (flaggedSet L) / inp.mval V a inp.W_slot.toSet := by
    intro a
    unfold EnclosedAccount.effMean
    rw [heff, statInt_of_zero _ hz]
    simp only [intactAccount]
    rw [statInt_flagged _ L hpw]
    rfl
  rw [hmean, hmean]
  exact hgap

end Intact

/-- The enriched stage meets the interface of `OracleDenseTypes` after forgetting the records. -/
theorem runDensePrelimFull_spec_toPrelim {n K k j₀ : ℕ} {C_w : ℝ}
    (hCw : C_w_prelim_full ≤ C_w) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.toPrelim.Valid C_w j₀ V inp)
      (runDensePrelimFull inp) :=
  (runDensePrelimFull_spec hCw V inp hinp hdense).mono fun _ _ ⟨hq, hv⟩ => ⟨hq, hv.toPrelim⟩

end LeanCubic.UpperBound.OracleDensePrelimFull
