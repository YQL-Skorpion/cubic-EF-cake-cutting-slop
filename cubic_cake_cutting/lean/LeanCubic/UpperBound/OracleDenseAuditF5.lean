import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.AuditAndSettlement
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates

/-!
# Section F.5 at a dense level: anchor funding, the two-crop measurement and the payment

A dense level-`j` call has stopped both layouts, and the transfer-list tests of Appendix G.3 have
recorded each row's demand `D̂_a` (Section F.5). `runF5SettleOrDivide` spends these demands, and
`runF5SettleOrDivide_spec` proves that it asks at most `(15/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_f5`, with a guarantee for every outcome. The stage runs in four steps.

1. We fund the demands. `markAnchor` marks, in each row with a positive demand, the prefix of the
   anchor host of value `K_tax D̂_a`, and we end the anchor `R` at the latest mark. Every row reads
   `R`, and the attaining row `u` reads the working slot and the payment shell. An insufficient
   shell grant is a discrepancy on the working slot. Otherwise Lemma C.4
   (`TK.withdrawAnchorMemo`) shifts the shell boundaries.
2. If a shift fails, `cropStage` restores the source layout, swaps the two hosts to the titles
   that Lemma A.2 chooses, withdraws the crops `R` and `Q`, and refunds them. A null row gives a
   null division, and a range in the effective shares of the crops gives a measured division.
   Otherwise the crops are small, and the valid account goes to the reserve settlement of
   Appendix G (`F5Outcome.smallCrops`).
3. If every shift passes, `shareStage` keeps the retained layout and frees `R`. If every row is
   null on `E ⊔ C ⊔ R`, the matching completes. A null row gives a null division, and a range in
   the effective shares of `E`, `C` or `R` gives a measured division.
4. When the shares agree and `E` is empty, `payStage` pays a certified plan from `C ⊔ R` by
   Lemma A.3 (`TK.payClosedComparisonsSlot`). A verified payment is a continuation, charged by
   `continued_charge_of_event`. A failed reading is measured on the saved account by Lemma F.2
   (`TK.wslot_lemma_F2_full_bank`). Without a plan, the valid account goes to Appendix G
   (`F5Outcome.sharesClose`).

The hypotheses are what this stage receives from the rest of the audit. `F5Hyp` holds the covers
of the two layouts and their inherited shortfall bounds in units of their unspent accounts, the
relocation of the two hosts (whose cost the stock diameter bounds), the recorded demands, and the
reserve values of Lemma C.4. `PlanSound` says that the payment plans, which the stock placements
of Appendices C–E choose, are certified. The planner `fun _ => none` is always sound.
-/

namespace LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Constants -/

/-- Inverse powers `N^{-m}` of `N = 1000 k`. The wrapper is irreducible, so that unification never
expands a large power such as `N^{-19000}`. -/
@[irreducible] noncomputable def ypow (k m : ℕ) : ℝ := (N_prec k)⁻¹ ^ m

lemma ypow_def (k m : ℕ) : (N_prec k)⁻¹ ^ m = ypow k m := by unfold ypow; rfl

/-- Tolerance `θ = x = N^{-83}` of the boundary-shift tests (Appendix G.4). -/
noncomputable def θf (k : ℕ) : ℝ := ypow k 83

/-- Significance threshold `d_* = x^3` of the two crops (Appendix G.4). -/
noncomputable def dStar (k : ℕ) : ℝ := ypow k 249

/-- Gap `N^{-c_gap}` of a measured division. -/
noncomputable def gGap (k : ℕ) : ℝ := ypow k 19000

/-- Reference mass `F = N^{-3}` of the payment shell, in units of the working slot. -/
noncomputable def Fm (k : ℕ) : ℝ := ypow k 3

/-- Query constant of the stage: `(15/64) C_w_f5` covers `4856 A_{j-1}` queries. -/
noncomputable def C_w_f5 : ℝ := 24000

lemma C_w_f5_pos : 0 < C_w_f5 := by unfold C_w_f5; norm_num

lemma c_gap_eq : TK.c_gap_trial = 19000 := by unfold TK.c_gap_trial; rfl

lemma c_r_eq : TK.c_r_trial = 84 := by unfold TK.c_r_trial; rfl

lemma gGap_eq (k : ℕ) : (N_prec k)⁻¹ ^ TK.c_gap_trial = gGap k := by
  rw [ypow_def, c_gap_eq]; rfl

lemma floor_eq (k : ℕ) : (N_prec k)⁻¹ ^ TK.c_r_trial = ypow k 84 := by
  rw [ypow_def, c_r_eq]

lemma disc_eq (k : ℕ) : (N_prec k)⁻¹ ^ c_disc = ypow k 18000 := by
  rw [ypow_def]; rfl

section Constants

variable {k : ℕ}

lemma N_prec_ge (hk : 1 ≤ k) : (1000 : ℝ) ≤ N_prec k := by
  unfold N_prec
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma y_pos (hk : 1 ≤ k) : 0 < (N_prec k)⁻¹ :=
  inv_pos.mpr (lt_of_lt_of_le (by norm_num) (N_prec_ge hk))

lemma y_le (hk : 1 ≤ k) : (N_prec k)⁻¹ ≤ 1 / 1000 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (N_prec_ge hk)

/-- `k N^{-1} = 1/1000`. -/
lemma k_mul_y (hk : 1 ≤ k) : (k : ℝ) * (N_prec k)⁻¹ = 1 / 1000 := by
  unfold N_prec
  have : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp

lemma ypow_pos (hk : 1 ≤ k) (m : ℕ) : 0 < ypow k m := by
  rw [← ypow_def]; exact pow_pos (y_pos hk) m

lemma ypow_le_one (hk : 1 ≤ k) (m : ℕ) : ypow k m ≤ 1 := by
  rw [← ypow_def]; exact pow_le_one₀ (y_pos hk).le ((y_le hk).trans (by norm_num))

lemma ypow_add' (k : ℕ) {a b m : ℕ} (h : a + b = m) : ypow k m = ypow k a * ypow k b := by
  rw [← ypow_def, ← ypow_def, ← ypow_def, ← h, pow_add]

lemma ypow_one (k : ℕ) : ypow k 1 = (N_prec k)⁻¹ := by rw [← ypow_def, pow_one]

lemma ypow_mul_le (hk : 1 ≤ k) (a m : ℕ) : ypow k a * ypow k m ≤ ypow k a :=
  mul_le_of_le_one_right (ypow_pos hk a).le (ypow_le_one hk m)

lemma ypow_anti (hk : 1 ≤ k) {a b : ℕ} (h : a ≤ b) : ypow k b ≤ ypow k a := by
  rw [ypow_add' k (Nat.add_sub_cancel' h)]
  exact ypow_mul_le hk a (b - a)

lemma ypow_one_le (hk : 1 ≤ k) : ypow k 1 ≤ 1 / 1000 := by
  rw [ypow_one]; exact y_le hk

/-- `N^{-(m+1)} ≤ N^{-m} / 1000`. -/
lemma ypow_succ_le (hk : 1 ≤ k) (m : ℕ) : ypow k (m + 1) ≤ ypow k m / 1000 := by
  rw [ypow_add' k (rfl : m + 1 = m + 1)]
  have h1 := ypow_one_le hk
  have h0 := (ypow_pos hk m).le
  nlinarith

lemma θf_pos (hk : 1 ≤ k) : 0 < θf k := ypow_pos hk 83

lemma θf_le_third (hk : 1 ≤ k) : θf k ≤ 1 / 3 := by
  unfold θf
  have := ypow_anti hk (show 1 ≤ 83 by norm_num)
  linarith [ypow_one_le hk]

lemma θf_le_one (hk : 1 ≤ k) : θf k ≤ 1 := (θf_le_third hk).trans (by norm_num)

lemma dStar_pos (hk : 1 ≤ k) : 0 < dStar k := ypow_pos hk 249

lemma dStar_le_half (hk : 1 ≤ k) : dStar k ≤ 1 / 2 := by
  unfold dStar
  have := ypow_anti hk (show 1 ≤ 249 by norm_num)
  linarith [ypow_one_le hk]

lemma gGap_pos (hk : 1 ≤ k) : 0 < gGap k := ypow_pos hk 19000

lemma Fm_pos (hk : 1 ≤ k) : 0 < Fm k := ypow_pos hk 3

/-- The residual floor `N^{-c_r}` is at most `θ / 2`, the density that Lemma A.2 leaves. -/
lemma floor_le_half_θ (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ TK.c_r_trial ≤ θf k / 2 := by
  rw [floor_eq]
  unfold θf
  have := ypow_succ_le hk 83
  have h0 := (ypow_pos hk 83).le
  linarith

lemma floor_le_one (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ TK.c_r_trial ≤ 1 := by
  rw [floor_eq]; exact ypow_le_one hk 84

lemma floor_pos (hk : 1 ≤ k) : 0 < (N_prec k)⁻¹ ^ TK.c_r_trial := by
  rw [floor_eq]; exact ypow_pos hk 84

/-- A crop range of `d_* θ / 8` is a measured gap. -/
lemma gGap_le_crop (hk : 1 ≤ k) : gGap k ≤ dStar k * θf k / 8 := by
  unfold gGap dStar θf
  rw [← ypow_add' k (rfl : 249 + 83 = 332), ypow_add' k (show 332 + 1 + 18667 = 19000 by norm_num),
    ypow_add' k (rfl : 332 + 1 = 333)]
  have h1 := ypow_one_le hk
  have h2 := ypow_le_one hk 18667
  have h3 := (ypow_pos hk 18667).le
  have h4 := ypow_pos hk 332
  have h5 := (ypow_pos hk 1).le
  generalize ypow k 332 = A at *
  generalize ypow k 1 = B at *
  generalize ypow k 18667 = C at *
  have hBC : B * C ≤ 1 / 1000 := by nlinarith
  have hABC : A * (B * C) ≤ A * (1 / 1000) := mul_le_mul_of_nonneg_left hBC h4.le
  have : A * B * C = A * (B * C) := by ring
  rw [this]
  linarith

/-- A share range of the reference shell grant is a discrepancy on the working slot:
`N^{-c_disc} ≤ (3/4) F / k`. -/
lemma disc_le_shell (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ c_disc ≤ 3 / 4 * (Fm k / k) := by
  rw [disc_eq]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hky := k_mul_y hk
  have hFk : Fm k / k = 1000 * ypow k 4 := by
    unfold Fm
    rw [div_eq_iff hk0.ne', ypow_add' k (rfl : 3 + 1 = 4), ypow_one]
    linear_combination (-(1000 : ℝ) * ypow k 3) * hky
  rw [hFk, ypow_add' k (show 4 + 17996 = 18000 by norm_num)]
  have h1 := ypow_le_one hk 17996
  have h2 := (ypow_pos hk 4).le
  nlinarith

end Constants

/-- At a dense level `8^j ≤ K`, so the tolerance `a_j / k` dominates `48 k θ`. -/
lemma θ_le_atol {K k j : ℕ} (hk : 1 ≤ k) (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k)
    (hj : j ≤ GlobalComplexity.levelsH K) :
    48 * (k : ℝ) * θf k ≤ a_tol TK.A_trial k j := by
  have hTH := scaleT_levelsH_le_of_cutoff hK
  have hT : GlobalComplexity.scaleT j ≤ K := le_trans (T_scale_mono hj) hTH
  have h8 : (8 : ℝ) ^ j ≤ K := by
    have h1 : (8 : ℝ) ^ j ≤ (128 : ℝ) ^ (5 * j) := by
      calc (8 : ℝ) ^ j ≤ (128 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        _ ≤ (128 : ℝ) ^ (5 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((128 : ℝ) ^ (5 * j)) ≤ (K : ℝ) := by
      have : ((GlobalComplexity.scaleT j : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hT
      unfold GlobalComplexity.scaleT at this
      push_cast at this
      exact this
    linarith
  have hKr : (K : ℝ) ≤ 2 * k := by
    have : K ≤ 2 * k := hKk.le
    exact_mod_cast this
  have h8k : (8 : ℝ) ^ j ≤ 2 * k := h8.trans hKr
  have hky := k_mul_y hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h8pos : (0 : ℝ) < 8 ^ j := by positivity
  unfold θf a_tol TK.A_trial
  rw [ypow_def, ypow_add' k (show 20 + 2 + 61 = 83 by norm_num), ypow_add' k (rfl : 20 + 2 = 22),
    ypow_add' k (rfl : 1 + 1 = 2), ypow_one]
  have hinv8 : (8 : ℝ)⁻¹ ^ j = 1 / 8 ^ j := by rw [inv_pow, one_div]
  rw [hinv8, div_mul_eq_mul_div, one_mul, le_div_iff₀ h8pos]
  have hA : 0 < ypow k 20 := ypow_pos hk 20
  have hB : ypow k 61 ≤ 1 := ypow_le_one hk 61
  have hB0 : 0 ≤ ypow k 61 := (ypow_pos hk 61).le
  have hsq : (k : ℝ) * (N_prec k)⁻¹ * ((k : ℝ) * (N_prec k)⁻¹) = 1 / 1000000 := by
    rw [hky]; norm_num
  generalize ypow k 20 = A at *
  generalize ypow k 61 = B at *
  generalize (N_prec k)⁻¹ = y at *
  have hkey : 48 * (k : ℝ) * (y * y * B) * 8 ^ j ≤ 1 := by
    have : 48 * (k : ℝ) * (y * y * B) * 8 ^ j ≤ 48 * (k : ℝ) * (y * y * B) * (2 * k) :=
      mul_le_mul_of_nonneg_left h8k (by
        have hy0 : 0 ≤ y := by nlinarith
        positivity)
    have h2 : 48 * (k : ℝ) * (y * y * B) * (2 * k) = 96 * ((k : ℝ) * y * ((k : ℝ) * y)) * B := by
      ring
    rw [h2, hsq] at this
    nlinarith
  calc 48 * (k : ℝ) * (A * (y * y) * B) * 8 ^ j
      = A * (48 * (k : ℝ) * (y * y * B) * 8 ^ j) := by ring
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hkey hA.le
    _ = A := by ring

/-! ## Part 2: The query budget -/

section Budget

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The incidence budget `A_{j-1}` is at least `K`. -/
lemma K_le_budgetA (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (K : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
  have h25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hTH := scaleT_levelsH_le_of_cutoff h25
  have hT : GlobalComplexity.scaleT (inp.j - 1) ≤ K :=
    le_trans (T_scale_mono (by omega)) hTH
  have hTpos : (0 : ℝ) < GlobalComplexity.scaleT (inp.j - 1) := by
    exact_mod_cast GlobalComplexity.scaleT_pos _
  have hTR : (GlobalComplexity.scaleT (inp.j - 1) : ℝ) ≤ K := by exact_mod_cast hT
  have hK0 : (0 : ℝ) ≤ K := by positivity
  unfold GlobalComplexity.budgetA
  rw [le_div_iff₀ hTpos]
  nlinarith

/-- `40 k + 8 |activeEdges| + 8` queries fit `(15/64)` of the level budget. -/
theorem f5_queries_le {C_w : ℝ} (hCw : C_w_f5 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ}
    (hq : q ≤ 40 * k + 8 * inp.activeEdges.card + 8) :
    (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ K := le_trans (by have := two_le_K_0_cutoff TK.C_star_trial; omega) hinp.K_cutoff
    exact_mod_cast this
  have hqR : (q : ℝ) ≤ 40 * (k : ℝ) + 8 * (inp.activeEdges.card : ℝ) + 8 := by exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (24000 : ℝ) ≤ C_w := by unfold C_w_f5 at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 24000 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (24000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end Budget


/-! ## Part 3: Moving pieces between the grants and the unspent remainder -/

section Pieces

/-- Pieces of a list are pairwise disjoint. -/
def PwDisj (L : List CakeSlot) : Prop := L.Pairwise fun S T => Disjoint S.toSet T.toSet

lemma disjoint_slotListSet_iff {L₁ L₂ : List CakeSlot} :
    Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂) ↔
      ∀ S ∈ L₁, ∀ T ∈ L₂, Disjoint S.toSet T.toSet := by
  simp only [TK.slotListSet, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  exact ⟨fun h S hS T hT => h T hT S hS, fun h T hT S hS => h S hS T hT⟩

lemma pwDisj_append_iff {L₁ L₂ : List CakeSlot} :
    PwDisj (L₁ ++ L₂) ↔
      PwDisj L₁ ∧ PwDisj L₂ ∧ Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂) := by
  rw [PwDisj, List.pairwise_append, disjoint_slotListSet_iff]; rfl

lemma pwDisj_nil : PwDisj [] := List.Pairwise.nil

lemma pwDisj_singleton (S : CakeSlot) : PwDisj [S] := List.pairwise_singleton _ _

lemma pwDisj_pair {S T : CakeSlot} (h : Disjoint S.toSet T.toSet) : PwDisj [S, T] := by
  simp [PwDisj, h]

lemma pwDisj_option (C : Option CakeSlot) : PwDisj C.toList := by
  cases C <;> simp [PwDisj]

lemma slotListSet_option (C : Option CakeSlot) :
    TK.slotListSet C.toList = (match C with | some S => S.toSet | none => ∅) := by
  cases C <;> simp

lemma val_append (v : CakeValuation) {L₁ L₂ : List CakeSlot}
    (h : Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂)) :
    v.val (TK.slotListSet (L₁ ++ L₂)) = v.val (TK.slotListSet L₁) + v.val (TK.slotListSet L₂) := by
  rw [TK.slotListSet_append, v.val_union_disjoint h (TK.measurableSet_slotListSet _)]

variable {k : ℕ} {W : CakeSlot}

/-- A cover only depends on the set and the disjointness of its remainder. -/
lemma SlotCover.congr_rest {g : Fin k → List CakeSlot} {rest rest' : List CakeSlot}
    (h : SlotCover W g rest) (hpw : PwDisj rest')
    (hset : TK.slotListSet rest' = TK.slotListSet rest) : SlotCover W g rest' where
  grants_pw := h.grants_pw
  rest_pw := hpw
  grants_disj := h.grants_disj
  grants_rest_disj := fun b => hset ▸ h.grants_rest_disj b
  cover := hset ▸ h.cover

/-- Replace the leading pieces `P l` of every grant by pieces `P' l` cut from them, and move the
remaining cut pieces `X` to the unspent remainder. -/
theorem SlotCover.replace {P P' B : Fin k → List CakeSlot} {rest X : List CakeSlot}
    (h : SlotCover W (fun l => P l ++ B l) rest)
    (hP'pw : ∀ l, PwDisj (P' l))
    (hP'sub : ∀ l, TK.slotListSet (P' l) ⊆ ⋃ l', TK.slotListSet (P l'))
    (hP'disj : Pairwise fun l₁ l₂ => Disjoint (TK.slotListSet (P' l₁)) (TK.slotListSet (P' l₂)))
    (hXpw : PwDisj X)
    (hXdisj : ∀ l, Disjoint (TK.slotListSet X) (TK.slotListSet (P' l)))
    (hcov : (⋃ l, TK.slotListSet (P' l)) ∪ TK.slotListSet X = ⋃ l, TK.slotListSet (P l)) :
    SlotCover W (fun l => P' l ++ B l) (rest ++ X) := by
  set PU := ⋃ l, TK.slotListSet (P l) with hPU
  have hgpw : ∀ l, PwDisj (P l) ∧ PwDisj (B l) ∧
      Disjoint (TK.slotListSet (P l)) (TK.slotListSet (B l)) :=
    fun l => pwDisj_append_iff.mp (h.grants_pw l)
  have F1 : ∀ l, Disjoint PU (TK.slotListSet (B l)) := by
    intro l
    rw [hPU, Set.disjoint_iUnion_left]
    intro l'
    by_cases hl : l' = l
    · subst hl; exact (hgpw l').2.2
    · have := h.grants_disj hl
      simp only [TK.slotListSet_append] at this
      exact this.mono Set.subset_union_left Set.subset_union_right
  have F2 : Disjoint PU (TK.slotListSet rest) := by
    rw [hPU, Set.disjoint_iUnion_left]
    intro l
    have := h.grants_rest_disj l
    simp only [TK.slotListSet_append] at this
    exact this.mono_left Set.subset_union_left
  have F5 : ∀ l, Disjoint (TK.slotListSet (B l)) (TK.slotListSet rest) := by
    intro l
    have := h.grants_rest_disj l
    simp only [TK.slotListSet_append] at this
    exact this.mono_left Set.subset_union_right
  have hXsub : TK.slotListSet X ⊆ PU := by rw [← hcov]; exact Set.subset_union_right
  have hP'U : ∀ l, TK.slotListSet (P' l) ⊆ PU := hP'sub
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact pwDisj_append_iff.mpr ⟨hP'pw l, (hgpw l).2.1, (F1 l).mono_left (hP'U l)⟩
  · exact pwDisj_append_iff.mpr ⟨h.rest_pw, hXpw, (F2.mono_left hXsub).symm⟩
  · intro l₁ l₂ hne
    simp only [TK.slotListSet_append]
    have hB := h.grants_disj hne
    simp only [TK.slotListSet_append] at hB
    refine Disjoint.union_left (Disjoint.union_right (hP'disj hne) ?_)
      (Disjoint.union_right ?_ (hB.mono Set.subset_union_right Set.subset_union_right))
    · exact (F1 l₂).mono_left (hP'U l₁)
    · exact ((F1 l₁).mono_left (hP'U l₂)).symm
  · intro l
    simp only [TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right ?_ (hXdisj l).symm)
      (Disjoint.union_right (F5 l) ?_)
    · exact F2.mono_left (hP'U l)
    · exact ((F1 l).mono_left hXsub).symm
  · have hc := h.cover
    have hcov' : (⋃ l, TK.slotListSet (P' l)) ∪ TK.slotListSet X =
        ⋃ l, TK.slotListSet (P l) := hcov
    simp only [TK.slotListSet_append, Set.iUnion_union_distrib] at hc ⊢
    rw [← hc, ← hcov']
    ext x
    simp only [Set.mem_union]
    tauto

/-- Pay out the unspent remainder as grants `pg` and a tail. -/
theorem SlotCover.payOut {g pg : Fin k → List CakeSlot} {rest : List CakeSlot} {tail : CakeSlot}
    (h : SlotCover W g rest)
    (hpw : ∀ l, PwDisj (pg l))
    (hdisj : Pairwise fun l₁ l₂ => Disjoint (TK.slotListSet (pg l₁)) (TK.slotListSet (pg l₂)))
    (htail : ∀ l, Disjoint (TK.slotListSet (pg l)) tail.toSet)
    (hcov : (⋃ l, TK.slotListSet (pg l)) ∪ tail.toSet = TK.slotListSet rest) :
    SlotCover W (fun l => g l ++ pg l) [tail] := by
  have hpgsub : ∀ l, TK.slotListSet (pg l) ⊆ TK.slotListSet rest := by
    intro l; rw [← hcov]
    exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun l => TK.slotListSet (pg l)) l) _
  have htsub : tail.toSet ⊆ TK.slotListSet rest := by rw [← hcov]; exact Set.subset_union_right
  refine ⟨?_, pwDisj_singleton tail, ?_, ?_, ?_⟩
  · intro l
    exact pwDisj_append_iff.mpr ⟨h.grants_pw l, hpw l,
      (h.grants_rest_disj l).mono_right (hpgsub l)⟩
  · intro l₁ l₂ hne
    simp only [TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (h.grants_disj hne) ?_)
      (Disjoint.union_right ?_ (hdisj hne))
    · exact (h.grants_rest_disj l₁).mono_right (hpgsub l₂)
    · exact ((h.grants_rest_disj l₂).mono_right (hpgsub l₁)).symm
  · intro l
    simp only [TK.slotListSet_append, TK.slotListSet_singleton]
    exact Disjoint.union_left ((h.grants_rest_disj l).mono_right htsub) (htail l)
  · have hc := h.cover
    simp only [TK.slotListSet_append, TK.slotListSet_singleton, Set.iUnion_union_distrib]
    rw [← hc, ← hcov]
    ext x
    simp only [Set.mem_union]
    tauto

/-- Hand the whole remainder to one title. -/
theorem SlotCover.complete {g : Fin k → List CakeSlot} {rest : List CakeSlot} (l₀ : Fin k)
    (h : SlotCover W g rest) :
    SlotCover W (fun l => g l ++ if l = l₀ then rest else []) [] := by
  have hsub : ∀ l, TK.slotListSet (if l = l₀ then rest else []) ⊆ TK.slotListSet rest := by
    intro l; split_ifs <;> simp
  refine ⟨?_, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro l
    refine pwDisj_append_iff.mpr ⟨h.grants_pw l, ?_, (h.grants_rest_disj l).mono_right (hsub l)⟩
    split_ifs
    · exact h.rest_pw
    · exact pwDisj_nil
  · intro l₁ l₂ hne
    simp only [TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (h.grants_disj hne) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact (h.grants_rest_disj l₁).mono_right (hsub l₂)
    · exact ((h.grants_rest_disj l₂).mono_right (hsub l₁)).symm
    · by_cases h1 : l₁ = l₀
      · have h2 : l₂ ≠ l₀ := fun h2 => hne (h1.trans h2.symm)
        simp [h2]
      · simp [h1]
  · intro l; simp
  · have hc := h.cover
    simp only [TK.slotListSet_append, Set.iUnion_union_distrib, TK.slotListSet_nil,
      Set.union_empty]
    rw [← hc]
    have : (⋃ l, TK.slotListSet (if l = l₀ then rest else [])) = TK.slotListSet rest := by
      apply Set.Subset.antisymm (Set.iUnion_subset hsub)
      intro x hx
      exact Set.mem_iUnion.mpr ⟨l₀, by simpa using hx⟩
    rw [this]

/-- The consecutive grants of a shell cover the shell. -/
lemma shell_iUnion {hk : 1 ≤ k} {shell : CakeSlot} {G : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk shell G) :
    (⋃ t, (G t).toSet) = shell.toSet := by
  apply Set.Subset.antisymm (Set.iUnion_subset hP.subset_shell)
  -- every point of the shell lies in the first grant whose right end reaches it
  have key : ∀ m (hm : m < k), Set.Ioc shell.leftEnd (G ⟨m, hm⟩).rightEnd ⊆ ⋃ t, (G t).toSet := by
    intro m
    induction m with
    | zero =>
        intro hm x hx
        refine Set.mem_iUnion.mpr ⟨⟨0, hm⟩, ?_⟩
        have := hP.hFirstLeft
        simp only [CakeSlot.toSet]
        rw [this]; exact hx
    | succ m ih =>
        intro hm x hx
        rcases le_or_gt x (G ⟨m, by omega⟩).rightEnd with hle | hgt
        · exact ih (by omega) ⟨hx.1, hle⟩
        · refine Set.mem_iUnion.mpr ⟨⟨m + 1, hm⟩, ?_⟩
          have hadj := hP.hAdj m hm
          refine ⟨?_, hx.2⟩
          rw [← hadj]; exact hgt
  intro x hx
  have hlast := hP.hLastRight
  have h := key (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
  rw [hlast] at h
  exact h hx

end Pieces

/-! ## Part 4: The audit data and its hypotheses -/

/-- Runtime data of the audit of a stopped dense pair (Section F.5). The retained layout holds the
payment shell `T` in consecutive grants, depot first, and the anchor host whole at the depot. In
the source layout, `T` and the anchor host are whole slots, and `srcRest lR lQ` are the remaining
grants after the hosts have been swapped to titles `lR` and `lQ` (Lemma A.2). -/
structure F5Data (k : ℕ) where
  hk : 1 ≤ k
  titleOrder : Fin k ≃ Fin k
  shell : CakeSlot
  shellGrants : Fin k → CakeSlot
  hPart : IsConsecutiveShellPartition hk shell shellGrants
  anchorHost : CakeSlot
  /-- Retained layout: grants other than the shell grant and the anchor host. -/
  base : Fin k → List CakeSlot
  /-- Retained layout: the child's held chart, its recorded effective values, the reserve and the
  account matching. -/
  E : List (TK.WeightedSlot (Fin k))
  sRec : Fin k → ℝ
  C : Option CakeSlot
  M : Fin k ≃ Fin k
  /-- Source layout, with the two hosts swapped to titles `lR` and `lQ`. -/
  srcRest : Fin k → Fin k → Fin k → List CakeSlot
  srcE : List (TK.WeightedSlot (Fin k))
  srcSRec : Fin k → ℝ
  srcC : Option CakeSlot
  srcM : Fin k ≃ Fin k
  /-- Recorded demands `D̂_a` (Section F.5) and the multiplier `K_tax`. -/
  demand : Fin k → ℝ
  Ktax : ℝ
  /-- Common original reserve value `c_a^0` of Lemma C.4. -/
  c0 : Fin k → ℝ

/-- Set of an optional slot. -/
def optSet (C : Option CakeSlot) : Set ℝ := TK.slotListSet C.toList

lemma measurableSet_optSet (C : Option CakeSlot) : MeasurableSet (optSet C) :=
  TK.measurableSet_slotListSet _

namespace F5Data

variable {k : ℕ} (d : F5Data k)

/-- The leading pieces at title `l` of the retained layout: the shell grant of `l`, and at the
depot also `host`. -/
def shellPart (S : Fin k → CakeSlot) (host : List CakeSlot) (l : Fin k) : List CakeSlot :=
  S (d.titleOrder.symm l) :: (if (d.titleOrder.symm l).val = 0 then host else [])

/-- Grants of the retained layout. -/
def retGrants (S : Fin k → CakeSlot) (host : List CakeSlot) : Fin k → List CakeSlot :=
  fun l => d.shellPart S host l ++ d.base l

/-- Remainder of the retained layout: the held chart and the reserve. -/
def retRest : List CakeSlot := d.E.map TK.WeightedSlot.slot ++ d.C.toList

/-- Remainder of the source layout. -/
def srcRestList : List CakeSlot := d.srcE.map TK.WeightedSlot.slot ++ d.srcC.toList

end F5Data

/-- The two movable hosts, at titles `lR` and `lQ`. -/
def hostPart {k : ℕ} (A T : List CakeSlot) (lR lQ l : Fin k) : List CakeSlot :=
  (if l = lR then A else []) ++ (if l = lQ then T else [])

namespace F5Data

variable {k : ℕ} (d : F5Data k)

/-- Grants of the source layout with the hosts at `lR` and `lQ`. -/
def srcGrants (lR lQ : Fin k) : Fin k → List CakeSlot :=
  fun l => hostPart [d.anchorHost] [d.shell] lR lQ l ++ d.srcRest lR lQ l

end F5Data

/-- Titles with a nonzero refund on a held chart. -/
noncomputable def titlesOf {k : ℕ} (E : List (TK.WeightedSlot (Fin k))) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun l => ∃ e ∈ E, e.refund l ≠ 0

lemma refundTitles_eq {k : ℕ} (acct : EnclosedAccount k) :
    acct.refundTitles = titlesOf acct.E := by
  classical
  unfold EnclosedAccount.refundTitles titlesOf
  congr

/-- A held chart inherited from a child (Proposition 3.2.1(3) at level `j + 1`). -/
structure HeldOK (K j : ℕ) {k : ℕ} (E : List (TK.WeightedSlot (Fin k))) : Prop where
  refund_nonneg : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l
  residual_floor : ∀ e ∈ E, (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e
  stat_mem : ∀ e ∈ E, 0 ≤ e.stat ∧ e.stat ≤ 1
  titles : (titlesOf E).card ≤ refundCap K (j + 1)

/-- Effective score of a provisional account: score after the grants plus the promised refunds. -/
noncomputable def effScoreOf {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (g : Fin k → List CakeSlot)
    (E : List (TK.WeightedSlot (Fin k))) (a l : Fin k) : ℝ :=
  inp.score V g a l + TK.wslotRefundVal (V (inp.reader a)) E l

/-- What the audit of Appendix G.3 and the stock placements hand to Section F.5. -/
structure F5Hyp {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) : Prop where
  /-- Retained layout: a cover of the working slot, with the anchor host off the shell. -/
  cover : SlotCover inp.W_slot (d.retGrants d.shellGrants [d.anchorHost]) d.retRest
  anchor_shell : Disjoint d.anchorHost.toSet d.shell.toSet
  held : HeldOK K inp.j d.E
  sRec : ∀ a, d.sRec a = TK.wslotEffVal (V (inp.reader a)) d.E
  match_ret : inp.G.IsPerfectMatching d.M
  /-- Inherited shortfall of the retained account before the anchor is withdrawn, in units of
  its unspent account with the anchor (Section F.5, "The retained layout"). -/
  short_ret : ∀ a, inp.G.rowShortfall (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E)
      d.M a ≤ a_tol TK.A_trial k inp.j / k / 2 *
        (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) + d.Ktax * d.demand a)
  c0_le : ∀ a, d.c0 a ≤ 2 * inp.mval V a (optSet d.C)
  /-- Source layout, for every placement of the two hosts. -/
  src_cover : ∀ lR lQ, SlotCover inp.W_slot (d.srcGrants lR lQ) d.srcRestList
  src_held : HeldOK K inp.j d.srcE
  src_sRec : ∀ a, d.srcSRec a = TK.wslotEffVal (V (inp.reader a)) d.srcE
  match_src : inp.G.IsPerfectMatching d.srcM
  /-- Inherited shortfall of the source account, including the cost of the host swaps
  (Section F.5, "Choosing the unspent layout after a failed rebalancing test"). -/
  short_src : ∀ lR lQ a, inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) d.srcE) d.srcM a ≤
      a_tol TK.A_trial k inp.j / k *
        (TK.wslotEffVal (V (inp.reader a)) d.srcE +
          θf k / 2 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a))
  src_c0 : ∀ a, inp.mval V a (optSet d.srcC) ≤ d.c0 a
  /-- The anchor: every demand fits the anchor parent and the threshold `F / (100 k)`. -/
  Ktax_pos : 0 < d.Ktax
  demand_nonneg : ∀ a, 0 ≤ d.demand a
  demand_fit : ∀ a, d.Ktax * d.demand a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (100 * k)
  demand_host : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a d.anchorHost.toSet
  /-- The shell grants have reference value `F / k` (Section F.2). -/
  shell_ref : ∀ t, inp.mval V inp.r_ref (d.shellGrants t).toSet = Fm k / k * inp.vW
  c0_nonneg : ∀ a, 0 ≤ d.c0 a

/-! ### Values of assembled grants -/

section Values

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma mval_append (a : Fin k) {L₁ L₂ : List CakeSlot}
    (h : Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂)) :
    inp.mval V a (TK.slotListSet (L₁ ++ L₂)) =
      inp.mval V a (TK.slotListSet L₁) + inp.mval V a (TK.slotListSet L₂) :=
  val_append _ h

lemma mval_union (a : Fin k) {S T : Set ℝ} (h : Disjoint S T) (hT : MeasurableSet T) :
    inp.mval V a (S ∪ T) = inp.mval V a S + inp.mval V a T :=
  (V (inp.reader a)).val_union_disjoint h hT

lemma mval_nonneg (a : Fin k) (S : Set ℝ) : 0 ≤ inp.mval V a S := (V (inp.reader a)).val_nonneg S

lemma mval_mono (a : Fin k) {S T : Set ℝ} (h : S ⊆ T) : inp.mval V a S ≤ inp.mval V a T :=
  (V (inp.reader a)).val_mono h

/-- The score of a grant split into leading pieces and the rest. -/
lemma score_append {P B : Fin k → List CakeSlot} (a l : Fin k)
    (h : Disjoint (TK.slotListSet (P l)) (TK.slotListSet (B l))) :
    inp.score V (fun l => P l ++ B l) a l =
      inp.A_mod a l + inp.mval V a (TK.slotListSet (P l)) + inp.mval V a (TK.slotListSet (B l)) := by
  unfold EnclosedLevelInput.score
  rw [mval_append a h]; ring

lemma slotListSet_ite {p : Prop} [Decidable p] (L : List CakeSlot) :
    TK.slotListSet (if p then L else []) = if p then TK.slotListSet L else ∅ := by
  split_ifs <;> simp

lemma slotListSet_hostPart (A T : List CakeSlot) (lR lQ l : Fin k) :
    TK.slotListSet (hostPart A T lR lQ l) =
      (if l = lR then TK.slotListSet A else ∅) ∪ (if l = lQ then TK.slotListSet T else ∅) := by
  unfold hostPart
  rw [TK.slotListSet_append, slotListSet_ite, slotListSet_ite]

end Values

/-! ### Carving a piece out of a slot -/

section Carve

/-- A sub-slot `X` of `T` cuts `T` into the part before `X`, `X`, and the part after `X`. -/
structure Carved (T X : CakeSlot) : Prop where
  left : T.leftEnd ≤ X.leftEnd
  right : X.rightEnd ≤ T.rightEnd

lemma Carved.of_subset {T X : CakeSlot} (h : X.toSet ⊆ T.toSet) (hne : X.toSet.Nonempty) :
    Carved T X := by
  have hlt : X.leftEnd < X.rightEnd := X.toSet_nonempty_iff.mp hne
  have := (Set.Ioc_subset_Ioc_iff hlt).mp h
  exact ⟨this.2, this.1⟩

namespace Carved

variable {T X : CakeSlot} (h : Carved T X)
include h

lemma pre_eq : (T.prefixAt X.leftEnd).toSet = Set.Ioc T.leftEnd X.leftEnd := by
  have h1 : X.leftEnd ≤ T.rightEnd := X.hLe.trans h.right
  simp [CakeSlot.prefixAt, CakeSlot.toSet, T.clamp_eq_of_mem h.left h1]

lemma post_eq : (T.suffixAt X.rightEnd).toSet = Set.Ioc X.rightEnd T.rightEnd := by
  have h1 : T.leftEnd ≤ X.rightEnd := h.left.trans X.hLe
  simp [CakeSlot.suffixAt, CakeSlot.toSet, T.clamp_eq_of_mem h1 h.right]

lemma disj_pre : Disjoint (T.prefixAt X.leftEnd).toSet X.toSet := by
  rw [h.pre_eq]
  exact Set.Ioc_disjoint_Ioc_of_le le_rfl

lemma disj_post : Disjoint X.toSet (T.suffixAt X.rightEnd).toSet := by
  rw [h.post_eq]
  exact Set.Ioc_disjoint_Ioc_of_le le_rfl

lemma disj_pre_post : Disjoint (T.prefixAt X.leftEnd).toSet (T.suffixAt X.rightEnd).toSet := by
  rw [h.pre_eq, h.post_eq]
  exact Set.Ioc_disjoint_Ioc_of_le X.hLe

lemma union_eq : (T.prefixAt X.leftEnd).toSet ∪ X.toSet ∪ (T.suffixAt X.rightEnd).toSet =
    T.toSet := by
  rw [h.pre_eq, h.post_eq]
  simp only [CakeSlot.toSet]
  rw [Set.Ioc_union_Ioc_eq_Ioc h.left X.hLe, Set.Ioc_union_Ioc_eq_Ioc (h.left.trans X.hLe) h.right]

lemma sub : X.toSet ⊆ T.toSet := by
  rw [← h.union_eq]; exact Set.subset_union_of_subset_left Set.subset_union_right _

end Carved

end Carve

/-! ## Part 5: The retained layout after the boundary shifts -/

/-- The entrance bank of Lemma C.4 in raw units: every row reads the working slot in its modeled
measure, with unit `1`, so normalized values are raw modeled values. -/
def rawBank {n K k : ℕ} (inp : EnclosedLevelInput n K k) : EntranceBank n (Fin k) :=
  ⟨inp.W_slot, inp.reader, fun _ => 1, fun _ => one_pos⟩

lemma rawBank_normVal {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (a : Fin k) (S : Set ℝ) : (rawBank inp).normVal V a S = inp.mval V a S := by
  simp [EntranceBank.normVal, rawBank, EnclosedLevelInput.mval]

namespace F5Data

variable {k : ℕ} (d : F5Data k)

/-- The depot, first in the title order. -/
def depot : Fin k := d.titleOrder ⟨0, d.hk⟩

lemma pos_zero_iff (l : Fin k) : (d.titleOrder.symm l).val = 0 ↔ l = d.depot := by
  constructor
  · intro h
    rw [← Equiv.apply_symm_apply d.titleOrder l]
    exact congrArg d.titleOrder (Fin.ext h)
  · rintro rfl; simp [depot]

lemma slotListSet_shellPart (S : Fin k → CakeSlot) (host : List CakeSlot) (l : Fin k) :
    TK.slotListSet (d.shellPart S host l) =
      (S (d.titleOrder.symm l)).toSet ∪ (if l = d.depot then TK.slotListSet host else ∅) := by
  unfold shellPart
  rw [TK.slotListSet_cons]
  congr 1
  by_cases h : l = d.depot
  · rw [ite_eq_left ((d.pos_zero_iff l).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((d.pos_zero_iff l).mp h')), ite_eq_right h]; simp

lemma iUnion_ite_depot (X : Set ℝ) : (⋃ l : Fin k, if l = d.depot then X else ∅) = X := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : l = d.depot
    · rw [ite_eq_left h] at hl; exact hl
    · rw [ite_eq_right h] at hl; exact hl.elim
  · intro hx; exact ⟨d.depot, by simpa using hx⟩

lemma iUnion_shellPart (S : Fin k → CakeSlot) (host : List CakeSlot) :
    (⋃ l, TK.slotListSet (d.shellPart S host l)) = (⋃ t, (S t).toSet) ∪ TK.slotListSet host := by
  simp only [d.slotListSet_shellPart, Set.iUnion_union_distrib, d.iUnion_ite_depot]
  congr 1
  exact d.titleOrder.symm.surjective.iUnion_comp (fun t => (S t).toSet)

end F5Data

section Retained

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}

lemma F5Hyp.grant_pw (h : F5Hyp V inp d) (l : Fin k) :
    Disjoint (TK.slotListSet (d.shellPart d.shellGrants [d.anchorHost] l))
      (TK.slotListSet (d.base l)) :=
  (pwDisj_append_iff.mp (h.cover.grants_pw l)).2.2

lemma F5Hyp.leading_disj (h : F5Hyp V inp d) {l₁ l₂ : Fin k} (hne : l₁ ≠ l₂) :
    Disjoint (TK.slotListSet (d.shellPart d.shellGrants [d.anchorHost] l₁))
      (TK.slotListSet (d.base l₂)) := by
  have := h.cover.grants_disj hne
  simp only [F5Data.retGrants, TK.slotListSet_append] at this
  exact this.mono Set.subset_union_left Set.subset_union_right

/-- Every base is disjoint from the leading pieces of every title. -/
lemma F5Hyp.base_disj_leading (h : F5Hyp V inp d) (l l' : Fin k) :
    Disjoint (TK.slotListSet (d.shellPart d.shellGrants [d.anchorHost] l'))
      (TK.slotListSet (d.base l)) := by
  by_cases hl : l' = l
  · subst hl; exact h.grant_pw l'
  · exact h.leading_disj hl

lemma F5Hyp.base_disj_shell (h : F5Hyp V inp d) (l : Fin k) :
    Disjoint (TK.slotListSet (d.base l)) d.shell.toSet := by
  rw [← shell_iUnion d.hPart, Set.disjoint_iUnion_right]
  intro t
  have h1 := h.base_disj_leading l (d.titleOrder t)
  rw [d.slotListSet_shellPart] at h1
  simp only [Equiv.symm_apply_apply] at h1
  exact (h1.mono_left Set.subset_union_left).symm

lemma F5Hyp.base_disj_host (h : F5Hyp V inp d) (l : Fin k) :
    Disjoint (TK.slotListSet (d.base l)) d.anchorHost.toSet := by
  have h1 := h.base_disj_leading l d.depot
  rw [d.slotListSet_shellPart, ite_eq_left rfl] at h1
  simpa using (h1.mono_left Set.subset_union_right).symm

/-- After the boundary shifts and the withdrawal of `R = host.prefixAt x`, the retained grants
and the remainder with `R` still cover the working slot. -/
theorem F5Hyp.rebalanced_cover (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (x : ℝ) :
    SlotCover inp.W_slot (d.retGrants G' [d.anchorHost.suffixAt x])
      (d.retRest ++ [d.anchorHost.prefixAt x]) := by
  set suf := d.anchorHost.suffixAt x
  set R := d.anchorHost.prefixAt x
  have hsuf : suf.toSet ⊆ d.anchorHost.toSet := d.anchorHost.suffixAt_subset x
  have hR : R.toSet ⊆ d.anchorHost.toSet := d.anchorHost.prefixAt_subset x
  have hG'sub : ∀ t, (G' t).toSet ⊆ d.shell.toSet := hG'.subset_shell
  have hpwG' := hG'.pairwise_disjoint
  have hHS := h.anchor_shell
  have hcov0 := h.cover
  refine SlotCover.replace (P := d.shellPart d.shellGrants [d.anchorHost])
    (P' := d.shellPart G' [suf]) (B := d.base) hcov0 ?_ ?_ ?_ (pwDisj_singleton _) ?_ ?_
  · intro l
    unfold F5Data.shellPart
    by_cases hl : (d.titleOrder.symm l).val = 0
    · rw [ite_eq_left hl]
      exact pwDisj_pair (((hHS.mono hsuf (hG'sub _))).symm)
    · rw [ite_eq_right hl]; exact pwDisj_singleton _
  · intro l
    rw [d.iUnion_shellPart, shell_iUnion d.hPart, TK.slotListSet_singleton,
      d.slotListSet_shellPart]
    refine Set.union_subset (Set.subset_union_of_subset_left (hG'sub _) _) ?_
    split_ifs
    · simpa using Set.subset_union_of_subset_right hsuf _
    · exact Set.empty_subset _
  · intro l₁ l₂ hne
    rw [d.slotListSet_shellPart, d.slotListSet_shellPart]
    have hpos : d.titleOrder.symm l₁ ≠ d.titleOrder.symm l₂ := d.titleOrder.symm.injective.ne hne
    refine Disjoint.union_left (Disjoint.union_right (hpwG' hpos) ?_) (Disjoint.union_right ?_ ?_)
    · split_ifs
      · simpa using (hHS.mono hsuf (hG'sub _)).symm
      · exact Set.disjoint_empty _
    · split_ifs
      · simpa using hHS.mono hsuf (hG'sub _)
      · exact Set.empty_disjoint _
    · by_cases h1 : l₁ = d.depot
      · have h2 : l₂ ≠ d.depot := fun h2 => hne (h1.trans h2.symm)
        rw [ite_eq_right h2]; exact Set.disjoint_empty _
      · rw [ite_eq_right h1]; exact Set.empty_disjoint _
  · intro l
    rw [TK.slotListSet_singleton, d.slotListSet_shellPart]
    refine Disjoint.union_right (hHS.mono hR (hG'sub _)) ?_
    split_ifs
    · simpa using d.anchorHost.disjoint_prefixAt_suffixAt x
    · exact Set.disjoint_empty _
  · rw [d.iUnion_shellPart, d.iUnion_shellPart, shell_iUnion hG', shell_iUnion d.hPart,
      TK.slotListSet_singleton, TK.slotListSet_singleton, TK.slotListSet_singleton,
      ← d.anchorHost.prefixAt_union_suffixAt x, Set.union_assoc]
    congr 1
    rw [Set.union_comm]

/-- The value of the leading pieces at title `l`. -/
lemma F5Hyp.mval_shellPart (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') {host : CakeSlot}
    (hhost : host.toSet ⊆ d.anchorHost.toSet) (a l : Fin k) :
    inp.mval V a (TK.slotListSet (d.shellPart G' [host] l)) =
      inp.mval V a (G' (d.titleOrder.symm l)).toSet +
        (if l = d.depot then inp.mval V a host.toSet else 0) := by
  rw [d.slotListSet_shellPart]
  by_cases hl : l = d.depot
  · rw [ite_eq_left hl, ite_eq_left hl, TK.slotListSet_singleton,
      mval_union a ((h.anchor_shell.mono hhost (hG'.subset_shell _)).symm) host.measurableSet]
  · rw [ite_eq_right hl, ite_eq_right hl, Set.union_empty, add_zero]

/-- The score of a retained grant splits into its leading pieces and its base. -/
lemma F5Hyp.score_ret (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') {host : CakeSlot}
    (hhost : host.toSet ⊆ d.anchorHost.toSet) (a l : Fin k) :
    inp.score V (d.retGrants G' [host]) a l =
      inp.A_mod a l + (inp.mval V a (G' (d.titleOrder.symm l)).toSet +
        (if l = d.depot then inp.mval V a host.toSet else 0)) +
        inp.mval V a (TK.slotListSet (d.base l)) := by
  have hdisj : Disjoint (TK.slotListSet (d.shellPart G' [host] l)) (TK.slotListSet (d.base l)) := by
    rw [d.slotListSet_shellPart]
    refine Disjoint.union_left ((h.base_disj_shell l).symm.mono_left (hG'.subset_shell _)) ?_
    split_ifs
    · simpa using ((h.base_disj_host l).symm.mono_left hhost)
    · exact Set.empty_disjoint _
  rw [show d.retGrants G' [host] = fun l => d.shellPart G' [host] l ++ d.base l from rfl,
    score_append a l hdisj, h.mval_shellPart hG' hhost]

/-- Shifting the shell and withdrawing `R` lowers each score by the net loss of Lemma C.4. -/
theorem F5Hyp.score_rebalanced (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (x : ℝ) (a l : Fin k) :
    inp.score V (d.retGrants G' [d.anchorHost.suffixAt x]) a l =
      inp.score V (d.retGrants d.shellGrants [d.anchorHost]) a l -
        anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchorHost.prefixAt x).toSet
          d.shellGrants G' a l := by
  rw [h.score_ret hG' (d.anchorHost.suffixAt_subset x), h.score_ret d.hPart subset_rfl]
  unfold anchorShiftNetLoss
  simp only [rawBank_normVal]
  have hsplit : inp.mval V a d.anchorHost.toSet =
      inp.mval V a (d.anchorHost.prefixAt x).toSet + inp.mval V a (d.anchorHost.suffixAt x).toSet := by
    rw [← d.anchorHost.prefixAt_union_suffixAt x,
      mval_union a (d.anchorHost.disjoint_prefixAt_suffixAt x) (CakeSlot.measurableSet _)]
  have hdep : d.titleOrder ⟨0, d.hk⟩ = d.depot := rfl
  rw [hdep]
  by_cases hl : l = d.depot
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl, hsplit]; ring
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl]; ring

end Retained

/-! ## Part 6: The outcome of the stage -/

/-- Outcome of the Section F.5 stage. `done` is a verified return of the level-`j` call. The two
other constructors hand a valid unspent account to the reserve settlement of Appendix G:
`smallCrops` after a failed boundary shift whose crops are small (the small-crop case of
Section F.5), and `sharesClose` after passed shifts whose shares of `E`, `C` and `R` agree. -/
inductive F5Outcome (k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | smallCrops (acct : EnclosedAccount k) (held crops : List (TK.WeightedSlot (Fin k)))
  | sharesClose (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k)))
      (C : Option CakeSlot) (R : CakeSlot)

/-- A held entry with its statistic reset. -/
def zeroStat {k : ℕ} (E : List (TK.WeightedSlot (Fin k))) : List (TK.WeightedSlot (Fin k)) :=
  E.map fun e => ⟨e.slot, e.refund, 0⟩

/-- Entries without refunds, with statistic `s`. -/
def plainEntries {k : ℕ} (L : List CakeSlot) (s : ℝ) : List (TK.WeightedSlot (Fin k)) :=
  L.map fun S => ⟨S, fun _ => 0, s⟩

/-- Guarantees of an outcome of the stage. -/
def F5Outcome.Sem {n K k : ℕ} (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : F5Outcome k → Prop
  | .done out => out.Sem C_w V inp
  | .smallCrops acct held crops =>
      acct.E = held ++ crops ∧ acct.Valid V inp ∧ (∀ a, 0 < acct.effVal V inp a) ∧
      ∀ a, TK.wslotEffVal (V (inp.reader a)) crops ≤
        2 * dStar k * TK.wslotEffVal (V (inp.reader a)) held
  | .sharesClose acct held C R =>
      acct.E = held ++ plainEntries (C.toList ++ [R]) 0 ∧ acct.Valid V inp ∧
      (∀ a, 0 < acct.effVal V inp a) ∧
      ∀ a b,
        |TK.wslotEffVal (V (inp.reader a)) held / acct.effVal V inp a -
            TK.wslotEffVal (V (inp.reader b)) held / acct.effVal V inp b| < gGap k ∧
        |inp.mval V a (optSet C) / acct.effVal V inp a -
            inp.mval V b (optSet C) / acct.effVal V inp b| < gGap k ∧
        |inp.mval V a R.toSet / acct.effVal V inp a -
            inp.mval V b R.toSet / acct.effVal V inp b| < gGap k

/-! ## Part 7: Calculus of held charts -/

section Charts

variable {k : ℕ}

lemma map_slot_zeroStat (E : List (TK.WeightedSlot (Fin k))) :
    (zeroStat E).map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot := by
  simp [zeroStat]

lemma residual_zeroStat {E : List (TK.WeightedSlot (Fin k))} {e : TK.WeightedSlot (Fin k)}
    (he : e ∈ zeroStat E) : ∃ e₀ ∈ E, e.slot = e₀.slot ∧ e.refund = e₀.refund ∧ e.stat = 0 := by
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact ⟨e₀, he₀, rfl, rfl, rfl⟩

lemma effVal_zeroStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    TK.wslotEffVal v (zeroStat E) = TK.wslotEffVal v E := by
  simp [TK.wslotEffVal, zeroStat, TK.wslotResidual, Function.comp_def]

lemma refundVal_zeroStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) (l : Fin k) :
    TK.wslotRefundVal v (zeroStat E) l = TK.wslotRefundVal v E l := by
  simp [TK.wslotRefundVal, zeroStat, Function.comp_def]

lemma statInt_zeroStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    TK.wslotStatInt v (zeroStat E) = 0 := by
  simp [TK.wslotStatInt, zeroStat, Function.comp_def]

lemma titlesOf_append (E₁ E₂ : List (TK.WeightedSlot (Fin k))) :
    titlesOf (E₁ ++ E₂) = titlesOf E₁ ∪ titlesOf E₂ := by
  classical
  ext l
  simp only [titlesOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_append]
  constructor
  · rintro ⟨e, he | he, hne⟩
    · exact Or.inl ⟨e, he, hne⟩
    · exact Or.inr ⟨e, he, hne⟩
  · rintro (⟨e, he, hne⟩ | ⟨e, he, hne⟩)
    · exact ⟨e, Or.inl he, hne⟩
    · exact ⟨e, Or.inr he, hne⟩

lemma titlesOf_zeroStat (E : List (TK.WeightedSlot (Fin k))) : titlesOf (zeroStat E) = titlesOf E := by
  classical
  ext l
  simp [titlesOf, zeroStat]

lemma titlesOf_plain (L : List CakeSlot) (s : ℝ) : titlesOf (plainEntries (k := k) L s) = ∅ := by
  classical
  ext l
  simp [titlesOf, plainEntries]

lemma sum_map_optSet (v : CakeValuation) (C : Option CakeSlot) :
    (C.toList.map fun S => v.val S.toSet).sum = v.val (optSet C) := by
  cases C <;> simp [optSet]

/-- Entries with common refund rates `rate` and statistic `s` on a list of slots. -/
def rateEntries (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ) : List (TK.WeightedSlot (Fin k)) :=
  L.map fun S => ⟨S, rate, s⟩

lemma map_slot_rateEntries (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ) :
    (rateEntries L rate s).map TK.WeightedSlot.slot = L := by
  simp [rateEntries, Function.comp_def]

lemma effVal_rateEntries (v : CakeValuation) (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ) :
    TK.wslotEffVal v (rateEntries L rate s) = (1 - ∑ l, rate l) * (L.map fun S => v.val S.toSet).sum := by
  induction L with
  | nil => simp [TK.wslotEffVal, rateEntries]
  | cons S L ih =>
      simp only [TK.wslotEffVal, rateEntries, List.map_cons, List.sum_cons, TK.wslotResidual] at ih ⊢
      rw [ih]; ring

lemma refundVal_rateEntries (v : CakeValuation) (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ)
    (l : Fin k) :
    TK.wslotRefundVal v (rateEntries L rate s) l = rate l * (L.map fun S => v.val S.toSet).sum := by
  induction L with
  | nil => simp [TK.wslotRefundVal, rateEntries]
  | cons S L ih =>
      simp only [TK.wslotRefundVal, rateEntries, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

lemma statInt_rateEntries (v : CakeValuation) (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ) :
    TK.wslotStatInt v (rateEntries L rate s) =
      (1 - ∑ l, rate l) * s * (L.map fun S => v.val S.toSet).sum := by
  induction L with
  | nil => simp [TK.wslotStatInt, rateEntries]
  | cons S L ih =>
      simp only [TK.wslotStatInt, rateEntries, List.map_cons, List.sum_cons, TK.wslotResidual] at ih ⊢
      rw [ih]; ring

lemma plainEntries_eq (L : List CakeSlot) (s : ℝ) :
    plainEntries (k := k) L s = rateEntries L (fun _ => 0) s := rfl

lemma titlesOf_rateEntries_sub (L : List CakeSlot) (rate : Fin k → ℝ) (s : ℝ) :
    titlesOf (rateEntries L rate s) ⊆ Finset.univ.filter fun l => rate l ≠ 0 := by
  classical
  intro l hl
  simp only [titlesOf, rateEntries, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
    at hl ⊢
  obtain ⟨e, ⟨S, _, rfl⟩, hne⟩ := hl
  exact hne

end Charts

/-! ## Part 8: The two-crop account (Lemma A.2 on the source layout) -/

namespace F5Data

variable {k : ℕ} (d : F5Data k)

/-- Grants of the source layout, hosts at `lR` and `lQ`, after both crops are withdrawn. -/
def cropGrants (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) : Fin k → List CakeSlot :=
  fun l => hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
    lR lQ l ++ d.srcRest lR lQ l

/-- New entries of the crop account: the source reserve, `R` and `Q`, refunded at the common
rates of Lemma A.2, with statistics `sC, sR, sQ`. -/
def cropNew (xR : ℝ) (Q : CakeSlot) (rate : Fin k → ℝ) (sC sR sQ : ℝ) :
    List (TK.WeightedSlot (Fin k)) :=
  rateEntries d.srcC.toList rate sC ++ rateEntries [d.anchorHost.prefixAt xR] rate sR ++
    rateEntries [Q] rate sQ

/-- The two-crop account on the source layout. -/
def cropAcct (G : BipOpenGraph (Fin k) (Fin k)) (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot)
    (rate : Fin k → ℝ) (sC sR sQ : ℝ) : EnclosedAccount k :=
  ⟨d.cropGrants lR lQ xR Q, zeroStat d.srcE ++ d.cropNew xR Q rate sC sR sQ, G, d.srcM⟩

end F5Data

section Crops

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}

lemma pwDisj_ite {p : Prop} [Decidable p] {L : List CakeSlot} (h : PwDisj L) :
    PwDisj (if p then L else []) := by
  split_ifs
  · exact h
  · exact pwDisj_nil

lemma iUnion_ite_eq_self (l₀ : Fin k) (X : Set ℝ) : (⋃ l : Fin k, if l = l₀ then X else ∅) = X := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : l = l₀
    · rw [ite_eq_left h] at hl; exact hl
    · rw [ite_eq_right h] at hl; exact hl.elim
  · intro hx; exact ⟨l₀, by simpa using hx⟩

lemma iUnion_hostPart (A T : List CakeSlot) (lR lQ : Fin k) :
    (⋃ l, TK.slotListSet (hostPart A T lR lQ l)) = TK.slotListSet A ∪ TK.slotListSet T := by
  simp only [slotListSet_hostPart, Set.iUnion_union_distrib, iUnion_ite_eq_self]

lemma hostPart_mono {A A' T T' : List CakeSlot} (hA : TK.slotListSet A' ⊆ TK.slotListSet A)
    (hT : TK.slotListSet T' ⊆ TK.slotListSet T) (lR lQ l : Fin k) :
    TK.slotListSet (hostPart A' T' lR lQ l) ⊆ TK.slotListSet (hostPart A T lR lQ l) := by
  rw [slotListSet_hostPart, slotListSet_hostPart]
  apply Set.union_subset_union <;> split_ifs <;> first | exact hA | exact hT | exact subset_rfl

lemma hostPart_sub_union (A T : List CakeSlot) (lR lQ l : Fin k) :
    TK.slotListSet (hostPart A T lR lQ l) ⊆ TK.slotListSet A ∪ TK.slotListSet T := by
  rw [slotListSet_hostPart]
  apply Set.union_subset_union <;> split_ifs <;> first | exact subset_rfl | exact Set.empty_subset _

lemma mval_hostPart (a : Fin k) {A T : List CakeSlot}
    (hAT : Disjoint (TK.slotListSet A) (TK.slotListSet T)) (lR lQ l : Fin k) :
    inp.mval V a (TK.slotListSet (hostPart A T lR lQ l)) =
      (if l = lR then inp.mval V a (TK.slotListSet A) else 0) +
        (if l = lQ then inp.mval V a (TK.slotListSet T) else 0) := by
  rw [slotListSet_hostPart]
  by_cases h1 : l = lR <;> by_cases h2 : l = lQ
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2,
      mval_union a hAT (TK.measurableSet_slotListSet _)]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, Set.union_empty, add_zero]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, Set.empty_union, zero_add]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, Set.empty_union]
    simp [EnclosedLevelInput.mval]

/-- Withdrawing both crops keeps a cover of the working slot, with `R` and `Q` unspent. -/
theorem F5Hyp.crop_cover (h : F5Hyp V inp d) (lR lQ : Fin k) (xR : ℝ) {Q : CakeSlot}
    (hQ : Carved d.shell Q) :
    SlotCover inp.W_slot (d.cropGrants lR lQ xR Q)
      (d.srcRestList ++ [d.anchorHost.prefixAt xR, Q]) := by
  set suf := d.anchorHost.suffixAt xR
  set R := d.anchorHost.prefixAt xR
  set Tpre := d.shell.prefixAt Q.leftEnd
  set Tpost := d.shell.suffixAt Q.rightEnd
  have hHS := h.anchor_shell
  have hsuf : suf.toSet ⊆ d.anchorHost.toSet := d.anchorHost.suffixAt_subset xR
  have hR : R.toSet ⊆ d.anchorHost.toSet := d.anchorHost.prefixAt_subset xR
  have hpre : Tpre.toSet ⊆ d.shell.toSet := d.shell.prefixAt_subset _
  have hpost : Tpost.toSet ⊆ d.shell.toSet := d.shell.suffixAt_subset _
  have hTT : TK.slotListSet [Tpre, Tpost] = Tpre.toSet ∪ Tpost.toSet := by
    rw [TK.slotListSet_cons, TK.slotListSet_singleton]
  have h0 := h.src_cover lR lQ
  have hsub : ∀ l, TK.slotListSet (hostPart [suf] [Tpre, Tpost] lR lQ l) ⊆
      TK.slotListSet (hostPart [d.anchorHost] [d.shell] lR lQ l) := by
    intro l
    refine hostPart_mono ?_ ?_ lR lQ l
    · simpa using hsuf
    · rw [hTT, TK.slotListSet_singleton]; exact Set.union_subset hpre hpost
  have hPdisj : Pairwise fun l₁ l₂ : Fin k =>
      Disjoint (TK.slotListSet (hostPart [d.anchorHost] [d.shell] lR lQ l₁))
        (TK.slotListSet (hostPart [d.anchorHost] [d.shell] lR lQ l₂)) := by
    intro l₁ l₂ hne
    have := h0.grants_disj hne
    simp only [F5Data.srcGrants, TK.slotListSet_append] at this
    exact this.mono Set.subset_union_left Set.subset_union_left
  refine SlotCover.replace (P := fun l => hostPart [d.anchorHost] [d.shell] lR lQ l)
    (P' := fun l => hostPart [suf] [Tpre, Tpost] lR lQ l) (B := d.srcRest lR lQ) h0
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro l
    refine pwDisj_append_iff.mpr ⟨pwDisj_ite (pwDisj_singleton _),
      pwDisj_ite (pwDisj_pair hQ.disj_pre_post), ?_⟩
    rw [slotListSet_ite, slotListSet_ite, TK.slotListSet_singleton, hTT]
    split_ifs
    · exact Disjoint.union_right (hHS.mono hsuf hpre) (hHS.mono hsuf hpost)
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  · intro l
    exact (hsub l).trans (Set.subset_iUnion
      (fun l' => TK.slotListSet (hostPart [d.anchorHost] [d.shell] lR lQ l')) l)
  · intro l₁ l₂ hne
    exact (hPdisj hne).mono (hsub l₁) (hsub l₂)
  · exact pwDisj_pair (hHS.mono hR hQ.sub)
  · intro l
    refine Disjoint.mono_right (hostPart_sub_union _ _ lR lQ l) ?_
    rw [TK.slotListSet_cons, TK.slotListSet_singleton, TK.slotListSet_singleton, hTT]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact d.anchorHost.disjoint_prefixAt_suffixAt xR
    · exact Disjoint.union_right (hHS.mono hR hpre) (hHS.mono hR hpost)
    · exact (hHS.mono hsuf hQ.sub).symm
    · exact Disjoint.union_right hQ.disj_pre.symm hQ.disj_post
  · have hU : Tpre.toSet ∪ Q.toSet ∪ Tpost.toSet = d.shell.toSet := hQ.union_eq
    have hH : R.toSet ∪ suf.toSet = d.anchorHost.toSet := d.anchorHost.prefixAt_union_suffixAt xR
    rw [iUnion_hostPart, iUnion_hostPart]
    simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty]
    rw [← hU, ← hH]
    ext x
    simp only [Set.mem_union]
    tauto

lemma F5Data.map_slot_cropE (xR : ℝ) (Q : CakeSlot) (rate : Fin k → ℝ) (sC sR sQ : ℝ) :
    (zeroStat d.srcE ++ d.cropNew xR Q rate sC sR sQ).map TK.WeightedSlot.slot =
      d.srcRestList ++ [d.anchorHost.prefixAt xR, Q] := by
  simp only [List.map_append, map_slot_zeroStat, F5Data.cropNew, map_slot_rateEntries,
    F5Data.srcRestList, List.append_assoc]
  rfl

lemma F5Data.effVal_cropNew (v : CakeValuation) (xR : ℝ) (Q : CakeSlot) (rate : Fin k → ℝ)
    (sC sR sQ : ℝ) :
    TK.wslotEffVal v (d.cropNew xR Q rate sC sR sQ) =
      (1 - ∑ l, rate l) * (v.val (optSet d.srcC) + v.val (d.anchorHost.prefixAt xR).toSet +
        v.val Q.toSet) := by
  simp only [F5Data.cropNew, TK.wslotEffVal_append, effVal_rateEntries, sum_map_optSet,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

lemma F5Data.refundVal_cropNew (v : CakeValuation) (xR : ℝ) (Q : CakeSlot) (rate : Fin k → ℝ)
    (sC sR sQ : ℝ) (l : Fin k) :
    TK.wslotRefundVal v (d.cropNew xR Q rate sC sR sQ) l =
      rate l * (v.val (optSet d.srcC) + v.val (d.anchorHost.prefixAt xR).toSet + v.val Q.toSet) := by
  simp only [F5Data.cropNew, TK.wslotRefundVal_append, refundVal_rateEntries, sum_map_optSet,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

lemma F5Data.statInt_cropNew (v : CakeValuation) (xR : ℝ) (Q : CakeSlot) (rate : Fin k → ℝ)
    (sC sR sQ : ℝ) :
    TK.wslotStatInt v (d.cropNew xR Q rate sC sR sQ) =
      (1 - ∑ l, rate l) * (sC * v.val (optSet d.srcC) + sR * v.val (d.anchorHost.prefixAt xR).toSet +
        sQ * v.val Q.toSet) := by
  simp only [F5Data.cropNew, TK.wslotStatInt_append, statInt_rateEntries, sum_map_optSet,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- The effective score after the crops are withdrawn and refunded is the score with the hosts
moved, plus the net change of Lemma A.2. -/
theorem F5Hyp.crop_effScore (h : F5Hyp V inp d) (lR lQ : Fin k) (xR : ℝ) {Q : CakeSlot}
    (hQ : Carved d.shell Q) (rate : Fin k → ℝ) (sC sR sQ : ℝ) (a l : Fin k) :
    effScoreOf V inp (d.cropGrants lR lQ xR Q) (zeroStat d.srcE ++ d.cropNew xR Q rate sC sR sQ) a l =
      effScoreOf V inp (d.srcGrants lR lQ) d.srcE a l +
        (rate l * (inp.mval V a (optSet d.srcC) + inp.mval V a (d.anchorHost.prefixAt xR).toSet +
            inp.mval V a Q.toSet) -
          ((if l = lR then inp.mval V a (d.anchorHost.prefixAt xR).toSet else 0) +
            (if l = lQ then inp.mval V a Q.toSet else 0))) := by
  set suf := d.anchorHost.suffixAt xR
  set R := d.anchorHost.prefixAt xR
  set Tpre := d.shell.prefixAt Q.leftEnd
  set Tpost := d.shell.suffixAt Q.rightEnd
  have hHS := h.anchor_shell
  have hsuf : suf.toSet ⊆ d.anchorHost.toSet := d.anchorHost.suffixAt_subset xR
  have hpre : Tpre.toSet ⊆ d.shell.toSet := d.shell.prefixAt_subset _
  have hpost : Tpost.toSet ⊆ d.shell.toSet := d.shell.suffixAt_subset _
  have hTT : TK.slotListSet [Tpre, Tpost] = Tpre.toSet ∪ Tpost.toSet := by
    rw [TK.slotListSet_cons, TK.slotListSet_singleton]
  have hc1 := h.crop_cover lR lQ xR hQ
  have hc0 := h.src_cover lR lQ
  have hd1 := (pwDisj_append_iff.mp (hc1.grants_pw l)).2.2
  have hd0 := (pwDisj_append_iff.mp (hc0.grants_pw l)).2.2
  unfold effScoreOf
  rw [show d.cropGrants lR lQ xR Q = fun l =>
      hostPart [suf] [Tpre, Tpost] lR lQ l ++ d.srcRest lR lQ l from rfl,
    show d.srcGrants lR lQ = fun l =>
      hostPart [d.anchorHost] [d.shell] lR lQ l ++ d.srcRest lR lQ l from rfl,
    score_append a l hd1, score_append a l hd0]
  rw [TK.wslotRefundVal_append, refundVal_zeroStat, d.refundVal_cropNew]
  have hsufT : Disjoint (TK.slotListSet [suf]) (TK.slotListSet [Tpre, Tpost]) := by
    rw [TK.slotListSet_singleton, hTT]
    exact Disjoint.union_right (hHS.mono hsuf hpre) (hHS.mono hsuf hpost)
  have hHT : Disjoint (TK.slotListSet [d.anchorHost]) (TK.slotListSet [d.shell]) := by
    simpa using hHS
  rw [mval_hostPart a hsufT, mval_hostPart a hHT]
  have hhost : inp.mval V a d.anchorHost.toSet = inp.mval V a R.toSet + inp.mval V a suf.toSet := by
    rw [← d.anchorHost.prefixAt_union_suffixAt xR,
      mval_union a (d.anchorHost.disjoint_prefixAt_suffixAt xR) (CakeSlot.measurableSet _)]
  have hshell : inp.mval V a d.shell.toSet =
      inp.mval V a Tpre.toSet + inp.mval V a Q.toSet + inp.mval V a Tpost.toSet := by
    rw [← hQ.union_eq, mval_union a (Disjoint.union_left (hQ.disj_pre_post) hQ.disj_post)
      (CakeSlot.measurableSet _), mval_union a hQ.disj_pre (CakeSlot.measurableSet _)]
  have hTTv : inp.mval V a (TK.slotListSet [Tpre, Tpost]) =
      inp.mval V a Tpre.toSet + inp.mval V a Tpost.toSet := by
    rw [hTT, mval_union a hQ.disj_pre_post (CakeSlot.measurableSet _)]
  simp only [TK.slotListSet_singleton]
  rw [hTTv]
  have hV : TK.wslotRefundVal (V (inp.reader a)) d.srcE l = TK.wslotRefundVal (V (inp.reader a)) d.srcE l := rfl
  by_cases h1 : l = lR <;> by_cases h2 : l = lQ
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, ite_eq_left h1,
      ite_eq_left h2, hhost, hshell]
    simp only [EnclosedLevelInput.mval]; ring
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, ite_eq_left h1,
      ite_eq_right h2, hhost]
    simp only [EnclosedLevelInput.mval]; ring
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right h1,
      ite_eq_left h2, hshell]
    simp only [EnclosedLevelInput.mval]; ring
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h1,
      ite_eq_right h2]
    simp only [EnclosedLevelInput.mval]; ring

end Crops

/-! ## Part 9: Lemma A.2 on recorded values, and the crop account's validity -/

/-- Hypotheses of Lemma A.2 on the recorded values of `R`, `Q` and `C`: the failed shift of Lemma
C.4 gives `Q_u = w R_u > 0` in the attaining row and a discrepancy in row `i`. -/
def A2Hyp {k : ℕ} (R Q c : Fin k → ℝ) (w θ : ℝ) (u i : Fin k) : Prop :=
  (∀ a, 0 ≤ R a) ∧ (∀ a, 0 ≤ Q a) ∧ (∀ a, 0 ≤ c a) ∧ (0 < w ∧ w ≤ 1) ∧ (0 < θ ∧ θ ≤ 1) ∧
    Q u = w * R u ∧ 0 < Q u ∧ θ * (c i + R i + Q i) < |Q i - w * R i|

/-- The refund of Lemma A.2, chosen from recorded values. -/
noncomputable def a2Res {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (R Q c : Fin k → ℝ) (w θ : ℝ) (u i : Fin k) (h : A2Hyp R Q c w θ u i) :
    TwoCropsRefundResult (Fin k) :=
  Classical.choose (lemma_A2_refund_two_crops G M R Q c h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

/-- Net change of Lemma A.2 at `(i, l)`. -/
noncomputable def a2Net {k : ℕ} (R Q c : Fin k → ℝ) (res : TwoCropsRefundResult (Fin k))
    (i l : Fin k) : ℝ :=
  res.refundRate l * (c i + R i + Q i) -
    ((if l = res.titleR then R i else 0) + (if l = res.titleQ then Q i else 0))

/-- Share range of Lemma A.2 at threshold `g`, over the whole crop bank, `R`, or `Q`. -/
def a2Range {k : ℕ} (R Q c s : Fin k → ℝ) (Δ g : ℝ) : Prop :=
  ∃ a b, 0 < s a + Δ * (c a + R a + Q a) ∧ 0 < s b + Δ * (c b + R b + Q b) ∧
    (g ≤ |Δ * (c a + R a + Q a) / (s a + Δ * (c a + R a + Q a)) -
        Δ * (c b + R b + Q b) / (s b + Δ * (c b + R b + Q b))| ∨
      g ≤ |Δ * R a / (s a + Δ * (c a + R a + Q a)) - Δ * R b / (s b + Δ * (c b + R b + Q b))| ∨
      g ≤ |Δ * Q a / (s a + Δ * (c a + R a + Q a)) - Δ * Q b / (s b + Δ * (c b + R b + Q b))|)

/-- What Lemma A.2 guarantees about its refund. -/
structure A2Out {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (R Q c : Fin k → ℝ) (θ : ℝ) (res : TwoCropsRefundResult (Fin k)) : Prop where
  rate_nn : ∀ l, 0 ≤ res.refundRate l
  delta : 1 - ∑ l, res.refundRate l = res.Delta
  delta_ge : θ / 2 ≤ res.Delta
  net_le : ∀ i l, a2Net R Q c res i l ≤ 0
  short : ∀ (A : Fin k → Fin k → ℝ) i,
    G.rowShortfall (fun i' l' => A i' l' + a2Net R Q c res i' l') M i ≤ G.rowShortfall A M i
  share : ∀ (s : Fin k → ℝ) (dst : ℝ), (∀ i, 0 ≤ s i) → 0 < dst → dst ≤ 1 / 2 →
    (∀ i, 0 < s i + res.Delta * (c i + R i + Q i) →
      c i + R i + Q i ≤ 2 * dst * s i / res.Delta) ∨ a2Range R Q c s res.Delta (dst * θ / 8)

lemma a2Res_out {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (R Q c : Fin k → ℝ) (w θ : ℝ) (u i : Fin k) (h : A2Hyp R Q c w θ u i) :
    A2Out G M R Q c θ (a2Res G M R Q c w θ u i h) := by
  have hs := Classical.choose_spec (lemma_A2_refund_two_crops G M R Q c h.1 h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hs
  refine ⟨h1, h2, h3, fun i l => (h5 (fun _ _ => 0)).2.1 i l, fun A i => (h5 A).2.2.2 i, ?_⟩
  intro s dst hs0 hd0 hd1
  rcases (h6 s dst hs0 hd0 hd1).2 with hl | hr
  · exact Or.inl hl
  · exact Or.inr hr

section CropValid

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

lemma a_tol_nonneg (hk : 1 ≤ k) (A j : ℕ) : 0 ≤ a_tol A k j := by
  unfold a_tol
  exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (y_pos hk).le _)

lemma mem_rateEntries {L : List CakeSlot} {rate : Fin k → ℝ} {s : ℝ} {e : TK.WeightedSlot (Fin k)}
    (he : e ∈ rateEntries L rate s) : e.refund = rate ∧ e.stat = s := by
  obtain ⟨S, -, rfl⟩ := List.mem_map.mp he
  exact ⟨rfl, rfl⟩

lemma mem_cropNew {xR : ℝ} {Q : CakeSlot} {rate : Fin k → ℝ} {sC sR sQ : ℝ}
    {e : TK.WeightedSlot (Fin k)} (he : e ∈ d.cropNew xR Q rate sC sR sQ) :
    e.refund = rate ∧ (e.stat = sC ∨ e.stat = sR ∨ e.stat = sQ) := by
  simp only [F5Data.cropNew, List.mem_append] at he
  rcases he with (he | he) | he
  · exact ⟨(mem_rateEntries he).1, Or.inl (mem_rateEntries he).2⟩
  · exact ⟨(mem_rateEntries he).1, Or.inr (Or.inl (mem_rateEntries he).2)⟩
  · exact ⟨(mem_rateEntries he).1, Or.inr (Or.inr (mem_rateEntries he).2)⟩

lemma residual_of_refund {e e₀ : TK.WeightedSlot (Fin k)} (h : e.refund = e₀.refund) :
    TK.wslotResidual e = TK.wslotResidual e₀ := by
  unfold TK.wslotResidual; rw [h]

lemma card_pair_le (a b : Fin k) : ({a, b} : Finset (Fin k)).card ≤ 2 := by
  classical
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- Effective value of a row on the crop account. -/
lemma F5Data.effVal_cropAcct (xR : ℝ) (Q : CakeSlot) (lR lQ : Fin k) (rate : Fin k → ℝ)
    (sC sR sQ : ℝ) (a : Fin k) :
    (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.srcE + (1 - ∑ l, rate l) *
        (inp.mval V a (optSet d.srcC) + inp.mval V a (d.anchorHost.prefixAt xR).toSet +
          inp.mval V a Q.toSet) := by
  simp only [EnclosedAccount.effVal, F5Data.cropAcct, TK.wslotEffVal_append, effVal_zeroStat,
    d.effVal_cropNew, EnclosedLevelInput.mval]

/-- Effective mean of a row on the crop account. -/
lemma F5Data.effMean_cropAcct (xR : ℝ) (Q : CakeSlot) (lR lQ : Fin k) (rate : Fin k → ℝ)
    (sC sR sQ : ℝ) (a : Fin k) :
    (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).effMean V inp a =
      (1 - ∑ l, rate l) * (sC * inp.mval V a (optSet d.srcC) +
          sR * inp.mval V a (d.anchorHost.prefixAt xR).toSet + sQ * inp.mval V a Q.toSet) /
        (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).effVal V inp a := by
  unfold EnclosedAccount.effMean
  congr 1
  simp only [F5Data.cropAcct, TK.wslotStatInt_append, statInt_zeroStat, d.statInt_cropNew,
    EnclosedLevelInput.mval, zero_add]

/-- The two-crop account is valid: it covers the working slot, its new refunds sit on the two
titles of Lemma A.2 with residual density `Δ ≥ θ/2`, and its shortfall fits `a_j/k` of the new
effective bank, since Lemma A.2 raises no shortfall and the inherited shortfall is paid in `U`
units. -/
theorem F5Hyp.crop_valid (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    {lR lQ : Fin k} {xR : ℝ} {Q : CakeSlot} (hQ : Carved d.shell Q)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    {rate : Fin k → ℝ} (hrate : ∀ l, 0 ≤ rate l) (hθΔ : θf k / 2 ≤ 1 - ∑ l, rate l)
    (hsupp : ∀ l, rate l ≠ 0 → l = lR ∨ l = lQ)
    (hshort : ∀ a, inp.G.rowShortfall (fun a' l' => effScoreOf V inp (d.srcGrants lR lQ) d.srcE a' l' +
        (rate l' * (inp.mval V a' (optSet d.srcC) + inp.mval V a' (d.anchorHost.prefixAt xR).toSet +
            inp.mval V a' Q.toSet) -
          ((if l' = lR then inp.mval V a' (d.anchorHost.prefixAt xR).toSet else 0) +
            (if l' = lQ then inp.mval V a' Q.toSet else 0)))) d.srcM a ≤
      inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) d.srcE) d.srcM a)
    {sC sR sQ : ℝ} (hsC : 0 ≤ sC ∧ sC ≤ 1) (hsR : 0 ≤ sR ∧ sR ≤ 1) (hsQ : 0 ≤ sQ ∧ sQ ≤ 1) :
    (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).Valid V inp := by
  have hk := d.hk
  have hfloor := floor_le_half_θ hk
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.match_src, ?_, ?_⟩
  · -- cover
    have hc := h.crop_cover lR lQ xR hQ
    rw [← d.map_slot_cropE xR Q rate sC sR sQ] at hc
    exact hc
  · -- refunds are nonnegative
    intro e he l
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e₀, he₀, -, hr, -⟩ := residual_zeroStat he
      rw [hr]; exact h.src_held.refund_nonneg e₀ he₀ l
    · rw [(mem_cropNew he).1]; exact hrate l
  · -- residual floor
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e₀, he₀, -, hr, -⟩ := residual_zeroStat he
      rw [residual_of_refund hr]; exact h.src_held.residual_floor e₀ he₀
    · unfold TK.wslotResidual
      rw [(mem_cropNew he).1]
      linarith
  · -- statistics
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e₀, -, -, -, hs⟩ := residual_zeroStat he
      rw [hs]; exact ⟨le_rfl, zero_le_one⟩
    · rcases (mem_cropNew he).2 with hs | hs | hs <;> rw [hs]
      · exact hsC
      · exact hsR
      · exact hsQ
  · -- refund titles: at most two new ones
    classical
    rw [refundTitles_eq]
    change (titlesOf (zeroStat d.srcE ++ d.cropNew xR Q rate sC sR sQ)).card ≤ _
    have hnew : titlesOf (d.cropNew xR Q rate sC sR sQ) ⊆ {lR, lQ} := by
      intro l hl
      simp only [titlesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨e, he, hne⟩ := hl
      rw [(mem_cropNew he).1] at hne
      rcases hsupp l hne with rfl | rfl <;> simp
    rw [titlesOf_append, titlesOf_zeroStat]
    have h1 := Finset.card_union_le (titlesOf d.srcE) (titlesOf (d.cropNew xR Q rate sC sR sQ))
    have h2 := (Finset.card_le_card hnew).trans (card_pair_le lR lQ)
    have h3 := h.src_held.titles
    have h4 := refundCap_succ_add_two K hinp.j_le
    omega
  · -- guards are vacuous: the division keeps the entry graph
    intro a b hab hnot
    exact absurd hab hnot
  · -- shortfall
    intro a
    have hfun : (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).effScore V inp =
        fun a' l' => effScoreOf V inp (d.srcGrants lR lQ) d.srcE a' l' +
          (rate l' * (inp.mval V a' (optSet d.srcC) +
              inp.mval V a' (d.anchorHost.prefixAt xR).toSet + inp.mval V a' Q.toSet) -
            ((if l' = lR then inp.mval V a' (d.anchorHost.prefixAt xR).toSet else 0) +
              (if l' = lQ then inp.mval V a' Q.toSet else 0))) := by
      funext a' l'
      exact h.crop_effScore lR lQ xR hQ rate sC sR sQ a' l'
    change inp.G.rowShortfall ((d.cropAcct inp.G lR lQ xR Q rate sC sR sQ).effScore V inp)
      d.srcM a ≤ _
    rw [hfun, d.effVal_cropAcct]
    refine (hshort a).trans ((h.short_src lR lQ a).trans ?_)
    have hatol : 0 ≤ a_tol TK.A_trial k inp.j / k := div_nonneg (a_tol_nonneg hk _ _) (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hatol
    have hc0 : 0 ≤ inp.mval V a (optSet d.srcC) := mval_nonneg a _
    have hQ0 : 0 ≤ inp.mval V a Q.toSet := mval_nonneg a _
    have hKD : 0 ≤ d.Ktax * d.demand a := mul_nonneg h.Ktax_pos.le (h.demand_nonneg a)
    have hθ0 : 0 ≤ θf k / 2 := by have := θf_pos hk; linarith
    have hin : inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a ≤
        inp.mval V a (optSet d.srcC) + inp.mval V a (d.anchorHost.prefixAt xR).toSet +
          inp.mval V a Q.toSet := by linarith [hRdem a]
    have := mul_le_mul hθΔ hin (by linarith) (by linarith)
    linarith

end CropValid

/-! ## Part 10: The crop stage -/

/-- The distinct readers of the call. Reading a piece once per reader gives every row's value. -/
def readerSet {n K k : ℕ} (inp : EnclosedLevelInput n K k) : Finset (Fin n) :=
  Finset.univ.image inp.reader

lemma readerSet_card {n K k : ℕ} (inp : EnclosedLevelInput n K k) : (readerSet inp).card ≤ k := by
  unfold readerSet
  exact Finset.card_image_le.trans (by simp)

lemma mem_readerSet {n K k : ℕ} (inp : EnclosedLevelInput n K k) (a : Fin k) :
    inp.reader a ∈ readerSet inp :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)

lemma effVal_nonneg {k : ℕ} (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hres : ∀ e ∈ E, 0 ≤ TK.wslotResidual e) : 0 ≤ TK.wslotEffVal v E := by
  unfold TK.wslotEffVal
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hres e he) (v.val_nonneg _)

lemma HeldOK.effVal_nonneg {K j k : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation) : 0 ≤ TK.wslotEffVal v E :=
  OracleDenseAuditF5.effVal_nonneg v fun e he => (floor_pos hk).le.trans (h.residual_floor e he)

open Classical in
/-- The decision of Section F.5 on the two-crop account (null rows first, then the three share
tests of Lemma A.2, else the small-crop case). -/
noncomputable def cropDecide {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (xR : ℝ) (Q : CakeSlot) (RV QV cV : Fin k → ℝ) (res : TwoCropsRefundResult (Fin k)) :
    F5Outcome k :=
  let Δ := 1 - ∑ l, res.refundRate l
  let U : Fin k → ℝ := fun a => d.srcSRec a + Δ * (cV a + RV a + QV a)
  let acct := fun sC sR sQ => d.cropAcct inp.G res.titleR res.titleQ xR Q res.refundRate sC sR sQ
  if ∃ a, U a = 0 then .done (.earlyDivision (acct 0 0 0) .null)
  else if hD : ∃ a b, gGap k ≤ |Δ * (cV a + RV a + QV a) / U a - Δ * (cV b + RV b + QV b) / U b| then
    .done (.earlyDivision (acct 1 1 1) (.measured hD.choose hD.choose_spec.choose))
  else if hR : ∃ a b, gGap k ≤ |Δ * RV a / U a - Δ * RV b / U b| then
    .done (.earlyDivision (acct 0 1 0) (.measured hR.choose hR.choose_spec.choose))
  else if hQ : ∃ a b, gGap k ≤ |Δ * QV a / U a - Δ * QV b / U b| then
    .done (.earlyDivision (acct 0 0 1) (.measured hQ.choose hQ.choose_spec.choose))
  else .smallCrops (acct 0 0 0) (zeroStat d.srcE) (d.cropNew xR Q res.refundRate 0 0 0)

section CropDecide

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

theorem cropDecide_sem (C_w : ℝ) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    {xR : ℝ} {Q : CakeSlot} (hQ : Carved d.shell Q)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    {RV QV cV : Fin k → ℝ}
    (hRV : ∀ a, RV a = inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    (hQV : ∀ a, QV a = inp.mval V a Q.toSet) (hcV : ∀ a, cV a = inp.mval V a (optSet d.srcC))
    {res : TwoCropsRefundResult (Fin k)} (hout : A2Out inp.G d.srcM RV QV cV (θf k) res)
    {u : Fin k} (hupos : 0 < QV u) :
    (cropDecide inp d xR Q RV QV cV res).Sem C_w V inp := by
  have hk := d.hk
  obtain rfl : RV = fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet := funext hRV
  obtain rfl : QV = fun a => inp.mval V a Q.toSet := funext hQV
  obtain rfl : cV = fun a => inp.mval V a (optSet d.srcC) := funext hcV
  set rate := res.refundRate with hrate_def
  set Δ := 1 - ∑ l, rate l with hΔ_def
  have hΔeq : Δ = res.Delta := hout.delta
  have hθΔ : θf k / 2 ≤ Δ := hΔeq ▸ hout.delta_ge
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by have := θf_pos hk; linarith) hθΔ
  set c := fun a => inp.mval V a (optSet d.srcC)
  set R := fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet
  set Qv := fun a => inp.mval V a Q.toSet
  have hc0 : ∀ a, 0 ≤ c a := fun a => mval_nonneg a _
  have hR0 : ∀ a, 0 ≤ R a := fun a => mval_nonneg a _
  have hQ0 : ∀ a, 0 ≤ Qv a := fun a => mval_nonneg a _
  have hs0 : ∀ a, 0 ≤ TK.wslotEffVal (V (inp.reader a)) d.srcE :=
    fun a => h.src_held.effVal_nonneg hk _
  -- the refunds sit on the two titles of Lemma A.2
  have hsupp : ∀ l, rate l ≠ 0 → l = res.titleR ∨ l = res.titleQ := by
    intro l hl
    by_contra hcon
    push Not at hcon
    have hn := hout.net_le u l
    unfold a2Net at hn
    rw [ite_eq_right hcon.1, ite_eq_right hcon.2] at hn
    have hD : 0 < c u + R u + Qv u := by linarith [hc0 u, hR0 u]
    have : rate l ≤ 0 := by
      by_contra hpos; push Not at hpos
      have := mul_pos hpos hD
      linarith
    exact hl (le_antisymm this (hout.rate_nn l))
  have hvalid : ∀ sC sR sQ : ℝ, (0 ≤ sC ∧ sC ≤ 1) → (0 ≤ sR ∧ sR ≤ 1) → (0 ≤ sQ ∧ sQ ≤ 1) →
      (d.cropAcct inp.G res.titleR res.titleQ xR Q rate sC sR sQ).Valid V inp :=
    fun sC sR sQ hsC hsR hsQ => h.crop_valid hinp hQ hRdem hout.rate_nn hθΔ hsupp
      (fun a => hout.short _ a) hsC hsR hsQ
  have hU : ∀ sC sR sQ a, (d.cropAcct inp.G res.titleR res.titleQ xR Q rate sC sR sQ).effVal V inp a =
      d.srcSRec a + Δ * (c a + R a + Qv a) := by
    intro sC sR sQ a
    rw [d.effVal_cropAcct, h.src_sRec a]
  have hMean : ∀ sC sR sQ a,
      (d.cropAcct inp.G res.titleR res.titleQ xR Q rate sC sR sQ).effMean V inp a =
        Δ * (sC * c a + sR * R a + sQ * Qv a) / (d.srcSRec a + Δ * (c a + R a + Qv a)) := by
    intro sC sR sQ a
    rw [d.effMean_cropAcct, hU]
  have hUnn : ∀ a, 0 ≤ d.srcSRec a + Δ * (c a + R a + Qv a) := by
    intro a
    rw [h.src_sRec a]
    have := mul_nonneg hΔpos.le (by linarith [hc0 a, hR0 a, hQ0 a] : 0 ≤ c a + R a + Qv a)
    linarith [hs0 a]
  have hupU : 0 < d.srcSRec u + Δ * (c u + R u + Qv u) := by
    rw [h.src_sRec u]
    have := mul_pos hΔpos (by linarith [hc0 u, hR0 u] : 0 < c u + R u + Qv u)
    linarith [hs0 u]
  have hmeasured : ∀ sC sR sQ (hsC : 0 ≤ sC ∧ sC ≤ 1) (hsR : 0 ≤ sR ∧ sR ≤ 1)
      (hsQ : 0 ≤ sQ ∧ sQ ≤ 1) (hnull : ¬ ∃ a, d.srcSRec a + Δ * (c a + R a + Qv a) = 0) (a b : Fin k),
      gGap k ≤ |Δ * (sC * c a + sR * R a + sQ * Qv a) / (d.srcSRec a + Δ * (c a + R a + Qv a)) -
        Δ * (sC * c b + sR * R b + sQ * Qv b) / (d.srcSRec b + Δ * (c b + R b + Qv b))| →
      (EnclosedLevelOutcome.earlyDivision
        (d.cropAcct inp.G res.titleR res.titleQ xR Q rate sC sR sQ) (.measured a b)).Sem C_w V inp := by
    intro sC sR sQ hsC hsR hsQ hnull a b hgap
    refine ⟨hvalid sC sR sQ hsC hsR hsQ, ?_, ?_⟩
    · intro a'
      rw [hU]
      rcases (hUnn a').lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a', heq.symm⟩ hnull
    · rw [gGap_eq, hMean, hMean]; exact hgap
  unfold cropDecide
  simp only []
  split_ifs with hnull hD hR hQd
  · -- a null row on the crop account
    refine ⟨hvalid 0 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hnull
      exact ⟨a, by rw [hU]; exact ha⟩
    · exact ⟨u, by rw [hU]; exact hupU⟩
  · refine hmeasured 1 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hnull _ _ ?_
    have := hD.choose_spec.choose_spec
    simpa only [one_mul] using this
  · refine hmeasured 0 1 0 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hnull _ _ ?_
    have := hR.choose_spec.choose_spec
    simpa only [zero_mul, one_mul, zero_add, add_zero] using this
  · refine hmeasured 0 0 1 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hnull _ _ ?_
    have := hQd.choose_spec.choose_spec
    simpa only [zero_mul, one_mul, zero_add] using this
  · -- the small-crop case: no share range, so the crops are small
    have hpos : ∀ a, 0 < d.srcSRec a + Δ * (c a + R a + Qv a) := by
      intro a
      rcases (hUnn a).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a, heq.symm⟩ hnull
    refine ⟨rfl, hvalid 0 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩,
      fun a => by rw [hU]; exact hpos a, ?_⟩
    intro a
    have hcrop : TK.wslotEffVal (V (inp.reader a)) (d.cropNew xR Q rate 0 0 0) =
        Δ * (c a + R a + Qv a) := d.effVal_cropNew _ _ _ _ _ _ _
    rw [hcrop, effVal_zeroStat]
    have hdst := dStar_pos hk
    rcases hout.share (fun a => TK.wslotEffVal (V (inp.reader a)) d.srcE) (dStar k) hs0 hdst
        (dStar_le_half hk) with hsmall | hrange
    · have hpa : 0 < TK.wslotEffVal (V (inp.reader a)) d.srcE + res.Delta * (c a + R a + Qv a) := by
        rw [← hΔeq, ← h.src_sRec a]; exact hpos a
      have hb := hsmall a hpa
      rw [← hΔeq] at hb
      rw [le_div_iff₀ hΔpos] at hb
      linarith
    · exfalso
      obtain ⟨a₁, b₁, -, -, hr⟩ := hrange
      have hg := gGap_le_crop hk
      simp only [← hΔeq, ← h.src_sRec] at hr
      rcases hr with hr | hr | hr
      · exact hD ⟨a₁, b₁, hg.trans hr⟩
      · exact hR ⟨a₁, b₁, hg.trans hr⟩
      · exact hQd ⟨a₁, b₁, hg.trans hr⟩

end CropDecide

open Classical in
/-- The crop stage: read `Q` and the source reserve in every reader, then refund the two crops by
Lemma A.2 and decide. -/
noncomputable def cropStage {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (xR : ℝ) (RV : Fin k → ℝ) (u i : Fin k) (Q : CakeSlot) (w : ℝ) : RWTree n (F5Outcome k) :=
  (TK.evalSlotListOnFinset [Q] (readerSet inp)).bind fun fQ =>
    (TK.evalSlotListOnFinset d.srcC.toList (readerSet inp)).map fun fC =>
      if hA : A2Hyp RV (fun a => fQ (inp.reader a)) (fun a => fC (inp.reader a)) w (θf k) u i then
        cropDecide inp d xR Q RV (fun a => fQ (inp.reader a)) (fun a => fC (inp.reader a))
          (a2Res inp.G d.srcM RV _ _ w (θf k) u i hA)
      else .done (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

section CropStage

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- Reading one slot in every reader. -/
lemma readSlot_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (S : CakeSlot) :
    RWTree.Spec V (fun f => ∀ a, f (inp.reader a) = inp.mval V a S.toSet) k
      (TK.evalSlotListOnFinset [S] (readerSet inp)) := by
  refine ((TK.evalSlotListOnFinset_spec V [S] (readerSet inp)).mono_post ?_).mono_budget ?_
  · intro f hf a
    rw [hf _ (mem_readerSet inp a)]
    simp [EnclosedLevelInput.mval]
  · simpa using readerSet_card inp

lemma readOpt_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (C : Option CakeSlot) :
    RWTree.Spec V (fun f => ∀ a, f (inp.reader a) = inp.mval V a (optSet C)) k
      (TK.evalSlotListOnFinset C.toList (readerSet inp)) := by
  refine ((TK.evalSlotListOnFinset_spec V C.toList (readerSet inp)).mono_post ?_).mono_budget ?_
  · intro f hf a
    rw [hf _ (mem_readerSet inp a), sum_map_optSet]; rfl
  · have h1 : C.toList.length ≤ 1 := by cases C <;> simp
    have h2 := readerSet_card inp
    calc C.toList.length * (readerSet inp).card ≤ 1 * k := Nat.mul_le_mul h1 h2
      _ = k := one_mul k

/-- **The crop stage.** After a failed boundary shift in row `i` at weight `w`, it asks at most
`2k` queries and returns a null or measured division on the two-crop account, or that account in
the small-crop case. -/
theorem cropStage_spec (C_w : ℝ) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    {xR : ℝ} {RV : Fin k → ℝ}
    (hRV : ∀ a, RV a = inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    {u i : Fin k} {Q : CakeSlot} {w : ℝ} (hQsub : Q.toSet ⊆ d.shell.toSet)
    (hw : 0 < w ∧ w ≤ 1)
    (hu : inp.mval V u Q.toSet = w * inp.mval V u (d.anchorHost.prefixAt xR).toSet)
    (hupos : 0 < inp.mval V u Q.toSet)
    (hi : θf k * (inp.mval V i (optSet d.srcC) + inp.mval V i (d.anchorHost.prefixAt xR).toSet +
        inp.mval V i Q.toSet) <
      |inp.mval V i Q.toSet - w * inp.mval V i (d.anchorHost.prefixAt xR).toSet|) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp) (k + k) (cropStage inp d xR RV u i Q w) := by
  have hk := d.hk
  have hQne : Q.toSet.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hupos
    simp [EnclosedLevelInput.mval] at hupos
  have hQ : Carved d.shell Q := Carved.of_subset hQsub hQne
  unfold cropStage
  refine (readSlot_spec V inp Q).bind fun fQ hfQ => ?_
  refine (readOpt_spec V inp d.srcC).map fun fC hfC => ?_
  obtain rfl : RV = fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet := funext hRV
  have hA : A2Hyp (fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet)
      (fun a => fQ (inp.reader a)) (fun a => fC (inp.reader a)) w (θf k) u i := by
    unfold A2Hyp
    simp only [hfQ, hfC]
    exact ⟨fun a => mval_nonneg a _, fun a => mval_nonneg a _, fun a => mval_nonneg a _, hw,
      ⟨θf_pos hk, θf_le_one hk⟩, hu, hupos, hi⟩
  rw [dite_eq_left hA]
  exact cropDecide_sem C_w h hinp hQ hRdem hRV hfQ hfC (a2Res_out _ _ _ _ _ _ _ _ _ hA)
    (u := u) (by rw [hfQ]; exact hupos)

end CropStage

/-! ## Part 11: The retained account after the boundary shifts -/

/-- Held entries with statistic `s`. -/
def setStat {k : ℕ} (E : List (TK.WeightedSlot (Fin k))) (s : ℝ) : List (TK.WeightedSlot (Fin k)) :=
  E.map fun e => ⟨e.slot, e.refund, s⟩

section SetStat

variable {k : ℕ}

lemma setStat_zero (E : List (TK.WeightedSlot (Fin k))) : setStat E 0 = zeroStat E := rfl

lemma map_slot_setStat (E : List (TK.WeightedSlot (Fin k))) (s : ℝ) :
    (setStat E s).map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot := by
  simp [setStat]

lemma mem_setStat {E : List (TK.WeightedSlot (Fin k))} {s : ℝ} {e : TK.WeightedSlot (Fin k)}
    (he : e ∈ setStat E s) : ∃ e₀ ∈ E, e.refund = e₀.refund ∧ e.stat = s := by
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact ⟨e₀, he₀, rfl, rfl⟩

lemma effVal_setStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) (s : ℝ) :
    TK.wslotEffVal v (setStat E s) = TK.wslotEffVal v E := by
  simp [TK.wslotEffVal, setStat, TK.wslotResidual, Function.comp_def]

lemma refundVal_setStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) (s : ℝ)
    (l : Fin k) : TK.wslotRefundVal v (setStat E s) l = TK.wslotRefundVal v E l := by
  simp [TK.wslotRefundVal, setStat, Function.comp_def]

lemma statInt_setStat (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) (s : ℝ) :
    TK.wslotStatInt v (setStat E s) = s * TK.wslotEffVal v E := by
  unfold TK.wslotStatInt TK.wslotEffVal setStat
  induction E with
  | nil => simp
  | cons e E ih =>
      simp only [List.map_cons, List.sum_cons, List.map_map] at ih ⊢
      rw [ih]; simp only [TK.wslotResidual]; ring

lemma titlesOf_setStat (E : List (TK.WeightedSlot (Fin k))) (s : ℝ) :
    titlesOf (setStat E s) = titlesOf E := by
  classical
  ext l
  simp [titlesOf, setStat]

lemma effVal_plain (v : CakeValuation) (L : List CakeSlot) (s : ℝ) :
    TK.wslotEffVal v (plainEntries (k := k) L s) = (L.map fun S => v.val S.toSet).sum := by
  rw [plainEntries_eq, effVal_rateEntries]; simp

lemma refundVal_plain (v : CakeValuation) (L : List CakeSlot) (s : ℝ) (l : Fin k) :
    TK.wslotRefundVal v (plainEntries (k := k) L s) l = 0 := by
  rw [plainEntries_eq, refundVal_rateEntries]; simp

lemma statInt_plain (v : CakeValuation) (L : List CakeSlot) (s : ℝ) :
    TK.wslotStatInt v (plainEntries (k := k) L s) = s * (L.map fun S => v.val S.toSet).sum := by
  rw [plainEntries_eq, statInt_rateEntries]; simp

lemma map_slot_plain (L : List CakeSlot) (s : ℝ) :
    (plainEntries (k := k) L s).map TK.WeightedSlot.slot = L := by
  rw [plainEntries_eq, map_slot_rateEntries]

lemma mem_plain {L : List CakeSlot} {s : ℝ} {e : TK.WeightedSlot (Fin k)}
    (he : e ∈ plainEntries (k := k) L s) : e.refund = (fun _ => 0) ∧ e.stat = s := by
  rw [plainEntries_eq] at he; exact mem_rateEntries he

end SetStat

namespace F5Data

variable {k : ℕ} (d : F5Data k)

/-- Grants of the retained layout after the shifts `G'` and the withdrawal of the anchor. -/
def rebGrants (G' : Fin k → CakeSlot) (xR : ℝ) : Fin k → List CakeSlot :=
  d.retGrants G' [d.anchorHost.suffixAt xR]

/-- The freed anchor. -/
def anchor (xR : ℝ) : CakeSlot := d.anchorHost.prefixAt xR

/-- Held chart of the retained account: `E`, `C` and `R`, with statistics `sE, sC, sR`. -/
def retE (xR : ℝ) (sE sC sR : ℝ) : List (TK.WeightedSlot (Fin k)) :=
  setStat d.E sE ++ plainEntries d.C.toList sC ++ plainEntries [d.anchor xR] sR

/-- The retained account (Section F.5, "The retained layout after successful rebalancing"). -/
def retAcct (G : BipOpenGraph (Fin k) (Fin k)) (G' : Fin k → CakeSlot) (xR : ℝ)
    (sE sC sR : ℝ) : EnclosedAccount k :=
  ⟨d.rebGrants G' xR, d.retE xR sE sC sR, G, d.M⟩

lemma map_slot_retE (xR sE sC sR : ℝ) :
    (d.retE xR sE sC sR).map TK.WeightedSlot.slot = d.retRest ++ [d.anchor xR] := by
  simp only [retE, List.map_append, map_slot_setStat, map_slot_plain, retRest]

end F5Data

/-- The boundary shifts passed: the new shell grants and the net losses of Lemma C.4 at
pairs of incidences of the frozen entrance graph. -/
structure RebalOK {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (G' : Fin k → CakeSlot) (xR : ℝ) : Prop where
  part : IsConsecutiveShellPartition d.hk d.shell G'
  pair : ∀ a l₁ l₂, (a, l₁) ∈ inp.G.edges → (a, l₂) ∈ inp.G.edges →
    |anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants G' a l₁ -
        anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants G' a l₂| ≤
      12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet)

section RetValid

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

lemma F5Data.effVal_retAcct (G' : Fin k → CakeSlot) (xR sE sC sR : ℝ) (a : Fin k) :
    (d.retAcct inp.G G' xR sE sC sR).effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        inp.mval V a (d.anchor xR).toSet := by
  simp only [EnclosedAccount.effVal, F5Data.retAcct, F5Data.retE, TK.wslotEffVal_append,
    effVal_setStat, effVal_plain, sum_map_optSet, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, EnclosedLevelInput.mval]

lemma F5Data.effMean_retAcct (G' : Fin k → CakeSlot) (xR sE sC sR : ℝ) (a : Fin k) :
    (d.retAcct inp.G G' xR sE sC sR).effMean V inp a =
      (sE * TK.wslotEffVal (V (inp.reader a)) d.E + sC * inp.mval V a (optSet d.C) +
        sR * inp.mval V a (d.anchor xR).toSet) /
      (d.retAcct inp.G G' xR sE sC sR).effVal V inp a := by
  unfold EnclosedAccount.effMean
  congr 1
  simp only [F5Data.retAcct, F5Data.retE, TK.wslotStatInt_append, statInt_setStat, statInt_plain,
    sum_map_optSet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EnclosedLevelInput.mval]

/-- The retained account is valid: the inherited shortfall and the rebalancing error `12 θ`
fit `a_j/k` of its effective bank `E ⊔ C ⊔ R`. -/
theorem F5Hyp.ret_valid (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {G' : Fin k → CakeSlot} {xR : ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet)
    {sE sC sR : ℝ} (hsE : 0 ≤ sE ∧ sE ≤ 1) (hsC : 0 ≤ sC ∧ sC ≤ 1) (hsR : 0 ≤ sR ∧ sR ≤ 1) :
    (d.retAcct inp.G G' xR sE sC sR).Valid V inp := by
  have hk := d.hk
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.match_ret, ?_, ?_⟩
  · -- cover
    have hc := h.rebalanced_cover hreb.part xR
    change SlotCover inp.W_slot (d.rebGrants G' xR) ((d.retE xR sE sC sR).map TK.WeightedSlot.slot)
    rw [d.map_slot_retE]; exact hc
  · intro e he l
    simp only [F5Data.retAcct, F5Data.retE, List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨e₀, he₀, hr, -⟩ := mem_setStat he
      rw [hr]; exact h.held.refund_nonneg e₀ he₀ l
    · rw [(mem_plain he).1]
    · rw [(mem_plain he).1]
  · intro e he
    simp only [F5Data.retAcct, F5Data.retE, List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨e₀, he₀, hr, -⟩ := mem_setStat he
      rw [residual_of_refund hr]; exact h.held.residual_floor e₀ he₀
    · unfold TK.wslotResidual; rw [(mem_plain he).1]; simpa using floor_le_one hk
    · unfold TK.wslotResidual; rw [(mem_plain he).1]; simpa using floor_le_one hk
  · intro e he
    simp only [F5Data.retAcct, F5Data.retE, List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨-, -, -, hs⟩ := mem_setStat he; rw [hs]; exact hsE
    · rw [(mem_plain he).2]; exact hsC
    · rw [(mem_plain he).2]; exact hsR
  · rw [refundTitles_eq]
    change (titlesOf (d.retE xR sE sC sR)).card ≤ _
    simp only [F5Data.retE, titlesOf_append, titlesOf_setStat, titlesOf_plain, Finset.union_empty]
    have h3 := h.held.titles
    have h4 := refundCap_succ_add_two K hinp.j_le
    omega
  · intro a b hab hnot; exact absurd hab hnot
  · -- shortfall
    intro a
    have hscore : ∀ a' l', (d.retAcct inp.G G' xR sE sC sR).effScore V inp a' l' =
        effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E a' l' -
          anchorShiftNetLoss (rawBank inp) V d.titleOrder d.hk (d.anchor xR).toSet d.shellGrants
            G' a' l' := by
      intro a' l'
      simp only [EnclosedAccount.effScore, effScoreOf, F5Data.retAcct, F5Data.retE,
        TK.wslotRefundVal_append, refundVal_setStat, refundVal_plain, add_zero]
      rw [show d.rebGrants G' xR = d.retGrants G' [d.anchorHost.suffixAt xR] from rfl,
        h.score_rebalanced hreb.part xR a' l']
      unfold F5Data.anchor; ring
    have hM := h.match_ret a
    have hbound : inp.G.rowShortfall ((d.retAcct inp.G G' xR sE sC sR).effScore V inp) d.M a ≤
        inp.G.rowShortfall (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M a +
          12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) := by
      have hne : (inp.G.neighbors a).Nonempty := ⟨d.M a, inp.G.mem_neighbors.mpr hM⟩
      conv_lhs => unfold BipOpenGraph.rowShortfall
      rw [dite_eq_left hne]
      refine Finset.sup'_le hne _ fun l hl => ?_
      have hl' := inp.G.mem_neighbors.mp hl
      rw [hscore, hscore]
      have h1 := inp.G.sub_le_rowShortfall
        (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M hl'
      have h2 := (abs_le.mp (hreb.pair a l (d.M a) hl' hM)).1
      linarith
    refine hbound.trans ?_
    rw [d.effVal_retAcct]
    have hshort := h.short_ret a
    have hθ := θ_le_atol hk (le_trans (le_max_left _ _) hinp.K_cutoff) hinp.K_lt hdense
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hs0 := h.held.effVal_nonneg hk (V (inp.reader a))
    have hc0 : 0 ≤ inp.mval V a (optSet d.C) := mval_nonneg a _
    have hR0 : 0 ≤ inp.mval V a (d.anchor xR).toSet := mval_nonneg a _
    have hc0le := h.c0_le a
    have hRd := hRdem a
    set α := a_tol TK.A_trial k inp.j with hα
    have hθ' : 24 * θf k ≤ α / k / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]; linarith
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have hα0 : 0 ≤ α / k / 2 := by have := a_tol_nonneg hk TK.A_trial inp.j; positivity
    have e1 : 12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) ≤
        α / k / 2 * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
      have : 12 * θf k * (d.c0 a + inp.mval V a (d.anchor xR).toSet) ≤
          24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hθ' (by linarith))
    have e2 : α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        d.Ktax * d.demand a) ≤ α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E +
          inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    have e3 : α / k / 2 * (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        inp.mval V a (d.anchor xR).toSet) + α / k / 2 * (inp.mval V a (optSet d.C) +
          inp.mval V a (d.anchor xR).toSet) ≤ α / k * (TK.wslotEffVal (V (inp.reader a)) d.E +
            inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := by
      have : 0 ≤ α / k / 2 * TK.wslotEffVal (V (inp.reader a)) d.E := mul_nonneg hα0 hs0
      have hsplit : α / k = α / k / 2 + α / k / 2 := by ring
      rw [hsplit]
      nlinarith
    linarith

end RetValid

/-! ## Part 12: The dense payment from `C ⊔ R` (Lemma A.3) -/

/-- Distinct readers at a title: a private title has one, a public title at most its active
incidences. -/
lemma image_readers_le {n K k : ℕ} (inp : EnclosedLevelInput n K k)
    {G : BipOpenGraph (Fin k) (Fin k)} (hG : G.edges ⊆ inp.G.edges) (l : Fin k) :
    ((G.readers l).image inp.reader).card ≤ 1 + (inp.activeEdges.filter fun e => e.2 = l).card := by
  classical
  by_cases hp : inp.IsPrivateTitle l
  · have : ((G.readers l).image inp.reader).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hab := hp a b (hG (BipOpenGraph.mem_readers.mp ha)) (hG (BipOpenGraph.mem_readers.mp hb))
      simp [EnclosedLevelInput.reader, hab]
    omega
  · have hsub : G.readers l ⊆ (inp.activeEdges.filter fun e => e.2 = l).image Prod.fst := by
      intro a ha
      refine Finset.mem_image.mpr ⟨(a, l), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      unfold EnclosedLevelInput.activeEdges
      exact Finset.mem_filter.mpr ⟨hG (BipOpenGraph.mem_readers.mp ha), hp⟩
    calc ((G.readers l).image inp.reader).card ≤ (G.readers l).card := Finset.card_image_le
      _ ≤ ((inp.activeEdges.filter fun e => e.2 = l).image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ (inp.activeEdges.filter fun e => e.2 = l).card := Finset.card_image_le
      _ ≤ _ := Nat.le_add_left _ _

/-- Summed over titles, the distinct readers are at most `k + |activeEdges|`. -/
lemma sum_image_readers_le {n K k : ℕ} (inp : EnclosedLevelInput n K k)
    {G : BipOpenGraph (Fin k) (Fin k)} (hG : G.edges ⊆ inp.G.edges) :
    ∑ l, ((G.readers l).image inp.reader).card ≤ k + inp.activeEdges.card := by
  classical
  calc ∑ l, ((G.readers l).image inp.reader).card
      ≤ ∑ l : Fin k, (1 + (inp.activeEdges.filter fun e => e.2 = l).card) :=
        Finset.sum_le_sum fun l _ => image_readers_le inp hG l
    _ = k + ∑ l : Fin k, (inp.activeEdges.filter fun e => e.2 = l).card := by
        rw [Finset.sum_add_distrib]; simp
    _ = k + inp.activeEdges.card := by
        congr 1
        exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm

/-- The state after the boundary shifts have passed, with the recorded values of the freed anchor,
the reserve and the new shell grants. -/
structure Rebalanced (k : ℕ) where
  G' : Fin k → CakeSlot
  xR : ℝ
  RV : Fin k → ℝ
  cV : Fin k → ℝ
  shellVal : Fin k → Fin k → ℝ

/-- A certified payment of the calibrated reserve (Section F.5, "The calibrated reserve"): the
comparisons it secures (`Gpay`), the graph after its certified batch (`G''`, matching `M''`),
supporting subsidies `p` with slack `h` at the deleted incidences, the batch's level `j'`, the
grant order, and the recorded scores before the payment. -/
structure PayPlan (k : ℕ) where
  Gpay : BipOpenGraph (Fin k) (Fin k)
  G'' : BipOpenGraph (Fin k) (Fin k)
  M'' : Fin k ≃ Fin k
  p : Fin k → ℝ
  j' : ℕ
  h : ℝ
  titleEquiv : Fin k ≃ Fin k
  scoreRec : Fin k → Fin k → ℝ

/-- The paying bank `C ⊔ R`. -/
def F5Data.bankSet {k : ℕ} (d : F5Data k) (xR : ℝ) : Set ℝ := optSet d.C ∪ (d.anchor xR).toSet

/-- What the stock placements of Appendices C–E certify about a payment plan. -/
structure PayPlan.Valid {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (st : Rebalanced k) (pl : PayPlan k) : Prop where
  G''_sub : pl.G''.edges ⊆ pl.Gpay.edges
  Gpay_sub : pl.Gpay.edges ⊆ inp.G.edges
  fewer : pl.G''.numEdges < inp.G.numEdges
  matching : pl.G''.IsPerfectMatching pl.M''
  event : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G pl.G'' pl.j'
  j'_le : pl.j' ≤ inp.j
  supp : pl.Gpay.IsSupportingSubsidy
    (fun a l => inp.score V (d.rebGrants st.G' st.xR) a l / inp.mval V a (d.bankSet st.xR)) pl.M'' pl.p
  p_sum : ∑ l, pl.p l ≤ 1 / 4
  slack : ∀ a l, (a, l) ∈ pl.Gpay.edges \ pl.G''.edges → pl.h ≤ BipOpenGraph.supportSlack
    (fun a l => inp.score V (d.rebGrants st.G' st.xR) a l / inp.mval V a (d.bankSet st.xR))
      pl.M'' pl.p a l
  h_floor : ypow k 2000 ≤ pl.h
  scoreRec : ∀ a b, (a, b) ∈ pl.G''.edges →
    pl.scoreRec a b = inp.score V (d.rebGrants st.G' st.xR) a b
  guard : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ pl.Gpay.edges → ∃ w, (a, w) ∈ pl.Gpay.edges ∧
    (gamma_margin K inp.j + 2) * inp.mval V a (d.bankSet st.xR) ≤
      inp.score V (d.rebGrants st.G' st.xR) a w - inp.score V (d.rebGrants st.G' st.xR) a b

/-- The run slot and the other slots of the paying bank: the larger of `C` and `R` in the
reference row comes first. -/
def payRun (C : Option CakeSlot) (R : CakeSlot) (useC : Bool) : CakeSlot × List CakeSlot :=
  match C, useC with
  | some S, true => (S, [R])
  | _, _ => (R, C.toList)

lemma payRun_set (C : Option CakeSlot) (R : CakeSlot) (useC : Bool) :
    TK.slotListSet ((payRun C R useC).1 :: (payRun C R useC).2) = optSet C ∪ R.toSet := by
  rcases C with _ | S <;> cases useC <;>
    simp [payRun, optSet, TK.slotListSet_cons, Set.union_comm]

lemma payRun_length (C : Option CakeSlot) (R : CakeSlot) (useC : Bool) :
    (payRun C R useC).2.length ≤ 1 := by
  rcases C with _ | S <;> cases useC <;> simp [payRun]

lemma payRun_pw {C : Option CakeSlot} {R : CakeSlot} (useC : Bool)
    (h : ∀ S, C = some S → Disjoint S.toSet R.toSet) :
    PwDisj ((payRun C R useC).1 :: (payRun C R useC).2) := by
  rcases C with _ | S <;> cases useC
  · exact pwDisj_singleton _
  · exact pwDisj_singleton _
  · exact pwDisj_pair (h S rfl).symm
  · exact pwDisj_pair (h S rfl)

/-- Lemma F.2 keeps validity: replacing the held chart by a refinement with the same set, the same
effective values and the same refunds gives a valid account. -/
theorem valid_of_chart {n K k : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {acct : EnclosedAccount k} (h : acct.Valid V inp)
    {E' : List (TK.WeightedSlot (Fin k))} (hpw : PwDisj (E'.map TK.WeightedSlot.slot))
    (hset : TK.wslotSet E' = TK.wslotSet acct.E)
    (heff : ∀ v, TK.wslotEffVal v E' = TK.wslotEffVal v acct.E)
    (hrf : ∀ v l, TK.wslotRefundVal v E' l = TK.wslotRefundVal v acct.E l)
    (hsrc : ∀ e' ∈ E', ∃ e ∈ acct.E, e'.refund = e.refund)
    (hres : ∀ e' ∈ E', (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e')
    (hstat : ∀ e' ∈ E', 0 ≤ e'.stat ∧ e'.stat ≤ 1) :
    (⟨acct.grants, E', acct.G_div, acct.M_acct⟩ : EnclosedAccount k).Valid V inp := by
  classical
  refine ⟨SlotCover.congr_rest h.cover hpw hset, ?_, hres, hstat, ?_, h.G_div_sub, h.matching, ?_, ?_⟩
  · intro e' he' l
    obtain ⟨e, he, hr⟩ := hsrc e' he'
    rw [hr]; exact h.refund_nonneg e he l
  · rw [refundTitles_eq]
    have h1 : (titlesOf acct.E).card ≤ refundCap K inp.j := by
      rw [← refundTitles_eq]; exact h.refund_titles
    refine le_trans (Finset.card_le_card ?_) h1
    intro l hl
    simp only [titlesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨e', he', hne⟩ := hl
    obtain ⟨e, he, hr⟩ := hsrc e' he'
    exact ⟨e, he, by rwa [hr] at hne⟩
  · intro a b hab hnot
    obtain ⟨w, hw, hlead⟩ := h.guarded a b hab hnot
    exact ⟨w, hw, by simpa [hset] using hlead⟩
  · intro a
    have hsc : (⟨acct.grants, E', acct.G_div, acct.M_acct⟩ : EnclosedAccount k).effScore V inp =
        acct.effScore V inp := by
      funext a' l'; simp only [EnclosedAccount.effScore, hrf]
    have hev : (⟨acct.grants, E', acct.G_div, acct.M_acct⟩ : EnclosedAccount k).effVal V inp a =
        acct.effVal V inp a := by simp only [EnclosedAccount.effVal, heff]
    rw [hsc, hev]; exact h.shortfall a

section PayGap

variable {k : ℕ}

lemma eps_g_eq (hk : 1 ≤ k) : eps_g_tol TK.T_trial k = 10 * ypow k 36 := by
  unfold eps_g_tol tau_0_tol
  rw [ypow_def, show TK.T_trial = 35 from rfl, ypow_add' k (rfl : 35 + 1 = 36), ypow_one]
  have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  have hky := k_mul_y hk
  rw [div_eq_iff (by positivity)]
  linear_combination (-(1000 : ℝ) * ypow k 35) * hky

/-- The reading tolerance of a payment is a measured gap: `N^{-c_gap} ≤ e / 2`. -/
lemma pay_gap {K j : ℕ} (hk : 1 ≤ k) (hjH : j ≤ H_levels K + 1) {h run bank : ℝ}
    (hh : ypow k 2000 ≤ h) (hbank : 0 < bank) (hrun : bank / 2 ≤ run) :
    gGap k ≤ paymentReadTol (u_cont_tol TK.T_trial K k j) (paymentRefTailFrac h run bank) / 2 := by
  have h36 : ypow k 36 ≤ 1 / 1000 := by
    have := ypow_anti hk (show 1 ≤ 36 by norm_num)
    linarith [ypow_one_le hk]
  have hτ : 10 * ypow k 36 ≤ u_cont_tol TK.T_trial K k j := by
    unfold u_cont_tol
    rw [eps_g_eq hk]
    have hm : (1 : ℝ) ≤ ((H_levels K + 2 - j : ℕ) : ℝ) := by
      have : 1 ≤ H_levels K + 2 - j := by omega
      exact_mod_cast this
    have := (ypow_pos hk 36).le
    nlinarith
  have hb : ypow k 2000 / 40 ≤ paymentRefTailFrac h run bank := by
    unfold paymentRefTailFrac
    have h1 := ypow_le_one hk 2000
    have hr : 1 / 2 ≤ run / bank := by rw [le_div_iff₀ hbank]; linarith
    refine le_min (le_min (by linarith) (by linarith)) (by linarith)
  have hmin : 10 * ypow k 36 ≤ min (u_cont_tol TK.T_trial K k j) 1 :=
    le_min hτ (by linarith)
  have hb0 : 0 ≤ ypow k 2000 / 40 := by have := (ypow_pos hk 2000).le; positivity
  have he : ypow k 2036 / 40 ≤ paymentReadTol (u_cont_tol TK.T_trial K k j)
      (paymentRefTailFrac h run bank) := by
    unfold paymentReadTol
    rw [ypow_add' k (rfl : 36 + 2000 = 2036)]
    have h36p := (ypow_pos hk 36).le
    have := mul_le_mul hmin hb hb0 (by linarith)
    linarith
  unfold gGap
  rw [ypow_add' k (show 2036 + 16964 = 19000 by norm_num)]
  have h1 : ypow k 16964 ≤ 1 / 1000 := by
    have := ypow_anti hk (show 1 ≤ 16964 by norm_num)
    linarith [ypow_one_le hk]
  have h2 := (ypow_pos hk 2036).le
  nlinarith

end PayGap

open Classical in
/-- The payment stage: pay the certified batch from `C ⊔ R` by Lemma A.3. A verified payment is
a continuation, and a failed reading is measured on the saved account by Lemma F.2. -/
noncomputable def payStage {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (st : Rebalanced k) (pl : PayPlan k) : RWTree n (F5Outcome k) :=
  let run := payRun d.C (d.anchor st.xR) (decide (st.RV inp.r_ref < st.cV inp.r_ref))
  let bankVal : Fin k → ℝ := fun a => st.cV a + st.RV a
  (TK.payClosedComparisonsSlot (Nat.lt_of_lt_of_le zero_lt_one d.hk) inp.reader run.1 run.2
      bankVal (max (st.RV inp.r_ref) (st.cV inp.r_ref)) pl.Gpay pl.p inp.r_ref pl.titleEquiv pl.h
      (u_cont_tol TK.T_trial K k inp.j)).map fun out =>
    match out with
    | .verified grants tail openGrantVal _ =>
        .done (.continued (fun l => d.rebGrants st.G' st.xR l ++ grants l) tail pl.G'' pl.M''
          (fun a b => pl.scoreRec a b + openGrantVal a b))
    | .discrepant piece pieceVal i₁ i₂ =>
        .done (.earlyDivision ⟨d.rebGrants st.G' st.xR,
          TK.buildIndicatorUnspent (d.retE st.xR 0 0 0) piece 1
            ((pieceVal i₁ / bankVal i₁ + pieceVal i₂ / bankVal i₂) / 2), inp.G, d.M⟩
          (.measured i₁ i₂))

/-! ## Part 13: The payment stage is a continuation or a measurement -/

section PayStage

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

lemma u_cont_pos {K j : ℕ} (hk : 1 ≤ k) (hjH : j ≤ H_levels K + 1) :
    0 < u_cont_tol TK.T_trial K k j := by
  unfold u_cont_tol
  rw [eps_g_eq hk]
  have hm : (0 : ℝ) < ((H_levels K + 2 - j : ℕ) : ℝ) := by
    have : 0 < H_levels K + 2 - j := by omega
    exact_mod_cast this
  have := ypow_pos hk 36
  positivity

lemma u_cont_le_one (hinp : inp.Valid j₀ V) : u_cont_tol TK.T_trial K k inp.j ≤ 1 := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  refine (u_cont_le_tau_0 hinp.K_cutoff hinp.K_lt hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le)
    hinp.j_le).trans ?_
  unfold tau_0_tol
  rw [ypow_def]; exact ypow_le_one hk _

lemma gamma_le_13 {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) : gamma_margin K j ≤ 13 := by
  unfold gamma_margin
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
  have : (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos]
    have : j ≤ H_levels K + 2 := by omega
    exact_mod_cast this
  linarith

lemma gamma_nonneg (K j : ℕ) : 0 ≤ gamma_margin K j := by
  unfold gamma_margin; positivity

/-- **The payment stage.** With an empty held chart and positive rows, paying a certified plan
from `C ⊔ R` asks at most `8k + |activeEdges| + 3` queries. A verified payment is a continuation
of charge at least `w_j`, and a failed reading is a measured division of the saved account. -/
theorem payStage_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = [])
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hcV : ∀ a, st.cV a = inp.mval V a (optSet d.C))
    (hpos : ∀ a, 0 < inp.mval V a (optSet d.C) + inp.mval V a (d.anchor st.xR).toSet)
    {pl : PayPlan k} (hpl : pl.Valid V inp d st) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp) (8 * k + inp.activeEdges.card + 3)
      (payStage inp d st pl) := by
  classical
  have hk := d.hk
  have hk0 : 0 < k := Nat.lt_of_lt_of_le zero_lt_one hk
  have hjH : inp.j ≤ H_levels K + 1 := hinp.j_le
  set R := d.anchor st.xR with hR_def
  set useC := decide (st.RV inp.r_ref < st.cV inp.r_ref) with huseC
  set run := payRun d.C R useC with hrun_def
  set bankVal : Fin k → ℝ := fun a => st.cV a + st.RV a with hbankVal_def
  set g₁ := d.rebGrants st.G' st.xR with hg₁
  set A : Fin k → Fin k → ℝ := fun a l => inp.score V g₁ a l with hA_def
  set τ' := u_cont_tol TK.T_trial K k inp.j with hτ'
  -- the rebalanced cover, with remainder `C ⊔ R`
  have hcov : SlotCover inp.W_slot g₁ (d.retRest ++ [R]) := h.rebalanced_cover hreb.part st.xR
  have hrest_set : TK.slotListSet (d.retRest ++ [R]) = d.bankSet st.xR := by
    simp [F5Data.retRest, hE, F5Data.bankSet, optSet, TK.slotListSet_append, hR_def]
  have hCR : ∀ S, d.C = some S → Disjoint S.toSet R.toSet := by
    intro S hS
    have hpw := hcov.rest_pw
    simp only [F5Data.retRest, hE, List.map_nil, List.nil_append, hS, Option.toList_some] at hpw
    exact (pwDisj_append_iff.mp hpw).2.2 |>.mono (by simp) (by simp)
  have hpool_pw := payRun_pw (C := d.C) (R := R) useC hCR
  have hpool_set : TK.slotListSet (run.1 :: run.2) = d.bankSet st.xR := payRun_set _ _ _
  have hbank_meas : MeasurableSet R.toSet := R.measurableSet
  have hbankV : ∀ a, bankVal a = inp.mval V a (d.bankSet st.xR) := by
    intro a
    have hd : Disjoint (optSet d.C) R.toSet := by
      rcases hC : d.C with _ | S
      · simp [optSet]
      · simpa [optSet] using hCR S hC
    simp only [hbankVal_def, F5Data.bankSet, hcV, hRV, ← hR_def]
    rw [mval_union a hd hbank_meas]
  have hbank : ∀ a, bankVal a = (V (inp.reader a)).val (TK.slotListSet (run.1 :: run.2)) := by
    intro a; rw [hbankV, hpool_set]; rfl
  have hbank_pos : ∀ a, 0 < bankVal a := by
    intro a; simp only [hbankVal_def, hcV, hRV]; linarith [hpos a]
  have hrunRef : max (st.RV inp.r_ref) (st.cV inp.r_ref) =
      (V (inp.reader inp.r_ref)).val run.1.toSet := by
    rcases hC : d.C with _ | S
    · have hc0 : st.cV inp.r_ref = 0 := by rw [hcV, hC]; simp [optSet, EnclosedLevelInput.mval]
      rw [hc0, max_eq_left (by rw [hRV]; exact mval_nonneg _ _)]
      simp only [hrun_def, hC, payRun, hRV]; rfl
    · by_cases hlt : st.RV inp.r_ref < st.cV inp.r_ref
      · have : useC = true := by simp [huseC, hlt]
        rw [max_eq_right hlt.le]
        simp only [hrun_def, hC, this, payRun, hcV, optSet, Option.toList_some,
          TK.slotListSet_singleton]; rfl
      · have : useC = false := by simp [huseC, hlt]
        rw [max_eq_left (not_lt.mp hlt)]
        simp only [hrun_def, hC, this, payRun, hRV]; rfl
  have hrun_pos : 0 < max (st.RV inp.r_ref) (st.cV inp.r_ref) := by
    have := hbank_pos inp.r_ref
    simp only [hbankVal_def] at this
    rcases le_total (st.RV inp.r_ref) (st.cV inp.r_ref) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hMpay : pl.Gpay.IsPerfectMatching pl.M'' := fun a => hpl.G''_sub (hpl.matching a)
  have hbv : (fun a l => A a l / bankVal a) =
      fun a l => inp.score V (d.rebGrants st.G' st.xR) a l / inp.mval V a (d.bankSet st.xR) := by
    funext a l; rw [hbankV]
  have hsupp : pl.Gpay.IsSupportingSubsidy (fun a l => A a l / bankVal a) pl.M'' pl.p := by
    rw [hbv]; exact hpl.supp
  have hslack : ∀ a l, (a, l) ∈ pl.Gpay.edges \ pl.G''.edges →
      pl.h ≤ BipOpenGraph.supportSlack (fun a' l' => A a' l' / bankVal a') pl.M'' pl.p a l := by
    rw [hbv]; exact hpl.slack
  have hh_pos : 0 < pl.h := lt_of_lt_of_le (ypow_pos hk 2000) hpl.h_floor
  have hτ_pos : 0 < τ' := u_cont_pos hk hjH
  obtain ⟨-, -, hspec⟩ := TK.payClosedComparisonsSlot_spec V hk0 (Fintype.card_fin k) inp.reader
    inp.r_ref run.1 run.2 hpool_pw bankVal (max (st.RV inp.r_ref) (st.cV inp.r_ref)) hbank hbank_pos
    hrunRef hrun_pos pl.Gpay A pl.M'' pl.p (pl.Gpay.edges \ pl.G''.edges) pl.titleEquiv hMpay hsupp
    hpl.p_sum Finset.sdiff_subset hslack hh_pos hτ_pos
  have hbudget : 1 + (run.2.length + 1) + 3 * k + 2 * k * (run.2.length + 1) +
      ∑ l, ((pl.Gpay.readers l).image inp.reader).card ≤ 8 * k + inp.activeEdges.card + 3 := by
    have h1 : run.2.length ≤ 1 := payRun_length d.C R useC
    have h2 := sum_image_readers_le inp hpl.Gpay_sub
    have h3 : 2 * k * (run.2.length + 1) ≤ 2 * k * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  unfold payStage
  refine (hspec.mono_budget hbudget).map fun out hout => ?_
  cases out with
  | verified grants tail ogv tv =>
    obtain ⟨hv1, hv2, hv3, hv4, hv5, -, hv7, hv8, hv9, hv10⟩ := hout
    have hfin : SlotCover inp.W_slot (fun l => g₁ l ++ grants l) [tail] :=
      SlotCover.payOut hcov hv1 hv3 hv4 (by rw [hv5, hpool_set, hrest_set])
    have hscore : ∀ a b, inp.score V (fun l => g₁ l ++ grants l) a b =
        A a b + inp.mval V a (TK.slotListSet (grants b)) := by
      intro a b
      have hd := (pwDisj_append_iff.mp (hfin.grants_pw b)).2.2
      unfold EnclosedLevelInput.score
      simp only [hA_def, EnclosedLevelInput.score]
      rw [mval_append a hd]; ring
    have hpay_le : ∀ a b, inp.mval V a (TK.slotListSet (grants b)) ≤ inp.mval V a (d.bankSet st.xR) := by
      intro a b
      apply mval_mono
      rw [← hpool_set, ← hv5]
      exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun l => TK.slotListSet (grants l)) b) _
    have htail_le : ∀ a, inp.mval V a tail.toSet ≤ inp.mval V a (d.bankSet st.xR) := by
      intro a
      apply mval_mono
      rw [← hpool_set, ← hv5]; exact Set.subset_union_right
    have hτ1 := u_cont_le_one hinp
    have hG''G : pl.G''.edges ⊆ inp.G.edges := hpl.G''_sub.trans hpl.Gpay_sub
    refine ⟨hfin, hv8, hG''G, hpl.fewer, hpl.matching, ?_, ?_, ?_,
      continued_charge_of_event hCw hpl.j'_le hG''G hpl.event⟩
    · intro a b hab
      show pl.scoreRec a b + ogv a b = _
      rw [hscore, hpl.scoreRec a b hab, hv7 a b (hpl.G''_sub hab)]
      rfl
    · intro a
      have hM := hpl.matching a
      have hne : (pl.G''.neighbors a).Nonempty := ⟨pl.M'' a, pl.G''.mem_neighbors.mpr hM⟩
      unfold BipOpenGraph.rowShortfall
      rw [dite_eq_left hne]
      refine Finset.sup'_le hne _ fun l hl => ?_
      have hl' := pl.G''.mem_neighbors.mp hl
      have e1 := hv9 a l (hpl.G''_sub hl')
      beta_reduce
      rw [hpl.scoreRec a l hl', hpl.scoreRec a (pl.M'' a) hM, hv7 a l (hpl.G''_sub hl'),
        hv7 a (pl.M'' a) (hpl.G''_sub hM)]
      simp only [hA_def, EnclosedLevelInput.mval] at e1 ⊢
      linarith
    · intro a b hab hnot
      have hγ := gamma_le_13 (K := K) hdense
      have hγ0 := gamma_nonneg K inp.j
      have ht0 : 0 ≤ inp.mval V a tail.toSet := mval_nonneg a _
      rw [hscore, hscore]
      by_cases hbG : (a, b) ∈ pl.Gpay.edges
      · have hdes : (a, b) ∈ pl.Gpay.edges \ pl.G''.edges := Finset.mem_sdiff.mpr ⟨hbG, hnot⟩
        have e1 := hv10 a b hdes
        have e2 : gamma_margin K inp.j * inp.mval V a tail.toSet ≤ 30 * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right (by linarith) ht0
        simp only [hA_def, EnclosedLevelInput.mval] at e1 e2 ⊢
        linarith
      · obtain ⟨w, hw, hlead⟩ := hpl.guard a b hab hbG
        have e1 := hv9 a w hw
        have e2 := hpay_le a b
        have e3 : 0 ≤ inp.mval V a (TK.slotListSet (grants w)) := mval_nonneg a _
        have e4 := htail_le a
        have e5 : gamma_margin K inp.j * inp.mval V a tail.toSet ≤
            gamma_margin K inp.j * inp.mval V a (d.bankSet st.xR) :=
          mul_le_mul_of_nonneg_left e4 hγ0
        have e6 : τ' * inp.mval V a tail.toSet ≤ 1 * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right hτ1 ht0
        simp only [hA_def, EnclosedLevelInput.mval] at e1 e2 e3 e4 e5 e6 hlead ⊢
        nlinarith
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hout
    have hret := h.ret_valid hinp hdense hreb hRdem ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩
    set E₁ := d.retE st.xR 0 0 0 with hE₁
    have hE₁set : TK.wslotSet E₁ = d.bankSet st.xR := by
      unfold TK.wslotSet; rw [d.map_slot_retE, hrest_set]
    have hE₁plain : ∀ e ∈ E₁, e.refund = fun _ => 0 := by
      intro e he
      simp only [hE₁, F5Data.retE, hE, setStat, List.map_nil, List.nil_append, List.mem_append]
        at he
      rcases he with he | he <;> exact (mem_plain he).1
    have hres1 : ∀ e ∈ E₁, TK.wslotResidual e = 1 := by
      intro e he; unfold TK.wslotResidual; rw [hE₁plain e he]; simp
    have hpwE : (E₁.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet :=
      hret.cover.rest_pw
    have hsub : TK.slotListSet piece ⊆ TK.wslotSet E₁ := by rw [hE₁set, ← hpool_set]; exact hd2
    have hva : 0 < (V (inp.reader i₁)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₁; rw [hbankV] at this; rw [hE₁set]; exact this
    have hvb : 0 < (V (inp.reader i₂)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₂; rw [hbankV] at this; rw [hE₁set]; exact this
    obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, -, -, f11⟩ := TK.wslot_lemma_F2_full_bank piece one_pos
      hpwE hsub (fun e he => (hres1 e he).ge) (fun e he => (hres1 e he).le)
      (fun e he l => by rw [hE₁plain e he]) (V (inp.reader i₁)) (V (inp.reader i₂)) hva hvb
    have hm : (pv i₁ / bankVal i₁ + pv i₂ / bankVal i₂) / 2 =
        ((V (inp.reader i₁)).val (TK.slotListSet piece) / (V (inp.reader i₁)).val (TK.wslotSet E₁) +
          (V (inp.reader i₂)).val (TK.slotListSet piece) / (V (inp.reader i₂)).val (TK.wslotSet E₁)) / 2 := by
      rw [hd3, hd3, hbankV, hbankV, ← hE₁set]; rfl
    simp only [F5Outcome.Sem, EnclosedLevelOutcome.Sem]
    rw [hm]
    set E' := TK.buildIndicatorUnspent E₁ piece 1
      (((V (inp.reader i₁)).val (TK.slotListSet piece) / (V (inp.reader i₁)).val (TK.wslotSet E₁) +
        (V (inp.reader i₂)).val (TK.slotListSet piece) / (V (inp.reader i₂)).val (TK.wslotSet E₁)) / 2)
    have hvalid : (⟨g₁, E', inp.G, d.M⟩ : EnclosedAccount k).Valid V inp :=
      valid_of_chart hret f1 f2 f3 f4 f5
        (fun e he => (floor_le_one hk).trans (f7 e he).1) f8
    refine ⟨hvalid, ?_, ?_⟩
    · intro a
      simp only [EnclosedAccount.effVal, f3]
      have := (d.effVal_retAcct (V := V) (inp := inp) st.G' st.xR 0 0 0 a)
      simp only [EnclosedAccount.effVal, F5Data.retAcct] at this
      rw [this, hE]
      simp only [TK.wslotEffVal, List.map_nil, List.sum_nil, zero_add]
      exact hpos a
    · rw [gGap_eq]
      unfold EnclosedAccount.effMean EnclosedAccount.effVal
      refine le_trans ?_ f11
      have hgap := pay_gap (K := K) (j := inp.j) hk hjH hpl.h_floor (hbank_pos inp.r_ref)
        (show bankVal inp.r_ref / 2 ≤ max (st.RV inp.r_ref) (st.cV inp.r_ref) by
          simp only [hbankVal_def]
          rcases le_total (st.RV inp.r_ref) (st.cV inp.r_ref) with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle]; linarith)
      have hq : |pv i₂ / bankVal i₂ - pv i₁ / bankVal i₁| =
          |(V (inp.reader i₁)).val (TK.slotListSet piece) / (V (inp.reader i₁)).val (TK.wslotSet E₁) -
            (V (inp.reader i₂)).val (TK.slotListSet piece) / (V (inp.reader i₂)).val (TK.wslotSet E₁)| := by
        rw [abs_sub_comm, hd3, hd3, hbankV, hbankV, ← hE₁set]; rfl
      rw [hq] at hd4
      linarith

end PayStage

/-! ## Part 14: The share stage -/

lemma list_eq_zero_of_sum {L : List ℝ} (hnn : ∀ x ∈ L, 0 ≤ x) (h0 : L.sum = 0) :
    ∀ x ∈ L, x = 0 := by
  induction L with
  | nil => simp
  | cons y L ih =>
      simp only [List.sum_cons] at h0
      have hy := hnn y List.mem_cons_self
      have hL : 0 ≤ L.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem _ hx)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · linarith
      · exact ih (fun z hz => hnn z (List.mem_cons_of_mem _ hz)) (by linarith) x hx

/-- A row with zero effective value values every piece of the held chart at zero. -/
lemma null_chart {k : ℕ} (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hres : ∀ e ∈ E, 0 < TK.wslotResidual e)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (h0 : TK.wslotEffVal v E = 0) :
    v.val (TK.wslotSet E) = 0 ∧ ∀ l, TK.wslotRefundVal v E l = 0 := by
  have hterm : ∀ e ∈ E, v.val e.slot.toSet = 0 := by
    have hnn : ∀ x ∈ E.map (fun e => TK.wslotResidual e * v.val e.slot.toSet), 0 ≤ x := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hres e he).le (v.val_nonneg _)
    have hall := list_eq_zero_of_sum hnn h0
    intro e he
    have := hall _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hres e he).ne'
    · exact h
  refine ⟨?_, fun l => ?_⟩
  · unfold TK.wslotSet
    rw [TK.val_slotListSet_eq_sum v _ hpw, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hterm e he
  · unfold TK.wslotRefundVal
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [hterm e he, mul_zero]

/-- Read each new shell grant in the distinct readers of its title. -/
noncomputable def readShell {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (G' : Fin k → CakeSlot) : RWTree n (Fin k → Fin k → ℝ) :=
  (runFin k fun t => TK.evalSlotListOnFinset [G' t]
    ((inp.G.readers (d.titleOrder t)).image inp.reader)).map fun obs a l =>
      obs (d.titleOrder.symm l) (inp.reader a)

lemma readShell_spec {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (G' : Fin k → CakeSlot) :
    RWTree.Spec V (fun sv => ∀ a l, (a, l) ∈ inp.G.edges →
        sv a l = inp.mval V a (G' (d.titleOrder.symm l)).toSet)
      (k + inp.activeEdges.card) (readShell inp d G') := by
  classical
  have hrun := spec_runFin (V := V) k
    (fun t f => ∀ r ∈ (inp.G.readers (d.titleOrder t)).image inp.reader,
      f r = (V r).val (G' t).toSet)
    (fun t => ((inp.G.readers (d.titleOrder t)).image inp.reader).card)
    (fun t => TK.evalSlotListOnFinset [G' t] ((inp.G.readers (d.titleOrder t)).image inp.reader))
    (fun t => by
      have hs := TK.evalSlotListOnFinset_spec V [G' t] ((inp.G.readers (d.titleOrder t)).image inp.reader)
      simpa using hs)
  have hsum : ∑ t : Fin k, ((inp.G.readers (d.titleOrder t)).image inp.reader).card =
      ∑ l : Fin k, ((inp.G.readers l).image inp.reader).card :=
    Equiv.sum_comp d.titleOrder (fun l => ((inp.G.readers l).image inp.reader).card)
  unfold readShell
  refine (hrun.mono_budget ?_).map fun obs hobs a l hal => ?_
  · rw [hsum]; exact sum_image_readers_le inp subset_rfl
  · have hmem : inp.reader a ∈ (inp.G.readers (d.titleOrder (d.titleOrder.symm l))).image inp.reader := by
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_image_of_mem _ (BipOpenGraph.mem_readers.mpr hal)
    exact hobs _ _ hmem

/-- Soundness of a payment planner: a plan computed from correct readings after passed shifts is
valid. -/
def PlanSound {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (plan : Rebalanced k → Option (PayPlan k)) : Prop :=
  ∀ st : Rebalanced k, RebalOK V inp d st.G' st.xR →
    (∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet) →
    (∀ a, st.cV a = inp.mval V a (optSet d.C)) →
    (∀ a l, (a, l) ∈ inp.G.edges → st.shellVal a l = inp.mval V a (st.G' (d.titleOrder.symm l)).toSet) →
    ∀ pl, plan st = some pl → pl.Valid V inp d st

open Classical in
/-- The share stage (Section F.5, "The retained layout after successful rebalancing"): read `C`,
resolve the null rows, compare the effective shares of `E`, `C` and `R`, and pay a certified plan
when `E` is empty. -/
noncomputable def shareStage {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (plan : Rebalanced k → Option (PayPlan k)) (G' : Fin k → CakeSlot) (xR : ℝ)
    (RV : Fin k → ℝ) : RWTree n (F5Outcome k) :=
  (TK.evalSlotListOnFinset d.C.toList (readerSet inp)).bind fun fC =>
    let cV : Fin k → ℝ := fun a => fC (inp.reader a)
    let U : Fin k → ℝ := fun a => d.sRec a + cV a + RV a
    let acct := fun sE sC sR => d.retAcct inp.G G' xR sE sC sR
    if ∀ a, U a = 0 then
      .pure (.done (.completed (fun l => d.rebGrants G' xR l ++
        if l = d.depot then d.retRest ++ [d.anchor xR] else []) d.M))
    else if ∃ a, U a = 0 then .pure (.done (.earlyDivision (acct 0 0 0) .null))
    else if hE : ∃ a b, gGap k ≤ |d.sRec a / U a - d.sRec b / U b| then
      .pure (.done (.earlyDivision (acct 1 0 0) (.measured hE.choose hE.choose_spec.choose)))
    else if hC : ∃ a b, gGap k ≤ |cV a / U a - cV b / U b| then
      .pure (.done (.earlyDivision (acct 0 1 0) (.measured hC.choose hC.choose_spec.choose)))
    else if hR : ∃ a b, gGap k ≤ |RV a / U a - RV b / U b| then
      .pure (.done (.earlyDivision (acct 0 0 1) (.measured hR.choose hR.choose_spec.choose)))
    else if d.E = [] then
      (readShell inp d G').bind fun sv =>
        match plan ⟨G', xR, RV, cV, sv⟩ with
        | some pl => payStage inp d ⟨G', xR, RV, cV, sv⟩ pl
        | none => .pure (.sharesClose (acct 0 0 0) (zeroStat d.E) d.C (d.anchor xR))
    else .pure (.sharesClose (acct 0 0 0) (zeroStat d.E) d.C (d.anchor xR))

section ShareStage

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- **The share stage.** After passed shifts, it asks at most `10k + 2|activeEdges| + 3` queries,
and returns a completion, a null or measured division of the retained account, a verified
payment, or the retained account with agreeing shares. -/
theorem shareStage_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {plan : Rebalanced k → Option (PayPlan k)}
    (hplan : PlanSound V inp d plan) {G' : Fin k → CakeSlot} {xR : ℝ} {RV : Fin k → ℝ}
    (hreb : RebalOK V inp d G' xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet)
    (hRV : ∀ a, RV a = inp.mval V a (d.anchor xR).toSet) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp)
      (k + ((k + inp.activeEdges.card) + (8 * k + inp.activeEdges.card + 3)))
      (shareStage inp d plan G' xR RV) := by
  classical
  have hk := d.hk
  unfold shareStage
  refine (readOpt_spec V inp d.C).bind fun fC hfC => ?_
  dsimp only
  set cV : Fin k → ℝ := fun a => fC (inp.reader a) with hcV_def
  have hcV : ∀ a, cV a = inp.mval V a (optSet d.C) := hfC
  have hU : ∀ sE sC sR a, (d.retAcct inp.G G' xR sE sC sR).effVal V inp a = d.sRec a + cV a + RV a := by
    intro sE sC sR a
    rw [d.effVal_retAcct, h.sRec a, hcV, hRV]
  have hMean : ∀ sE sC sR a, (d.retAcct inp.G G' xR sE sC sR).effMean V inp a =
      (sE * d.sRec a + sC * cV a + sR * RV a) / (d.sRec a + cV a + RV a) := by
    intro sE sC sR a
    rw [d.effMean_retAcct, hU, h.sRec a, hcV, hRV]
  have hUnn : ∀ a, 0 ≤ d.sRec a + cV a + RV a := by
    intro a
    rw [h.sRec a, hcV, hRV]
    have := h.held.effVal_nonneg hk (V (inp.reader a))
    have := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    linarith
  have hvalid : ∀ sE sC sR : ℝ, (0 ≤ sE ∧ sE ≤ 1) → (0 ≤ sC ∧ sC ≤ 1) → (0 ≤ sR ∧ sR ≤ 1) →
      (d.retAcct inp.G G' xR sE sC sR).Valid V inp :=
    fun sE sC sR hE hC hR => h.ret_valid hinp hdense hreb hRdem hE hC hR
  have h01 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  have hmeasured : ∀ sE sC sR (hsE : 0 ≤ sE ∧ sE ≤ 1) (hsC : 0 ≤ sC ∧ sC ≤ 1)
      (hsR : 0 ≤ sR ∧ sR ≤ 1) (hnull : ¬ ∃ a, d.sRec a + cV a + RV a = 0) (a b : Fin k),
      gGap k ≤ |(sE * d.sRec a + sC * cV a + sR * RV a) / (d.sRec a + cV a + RV a) -
        (sE * d.sRec b + sC * cV b + sR * RV b) / (d.sRec b + cV b + RV b)| →
      F5Outcome.Sem C_w V inp (.done (.earlyDivision (d.retAcct inp.G G' xR sE sC sR) (.measured a b))) := by
    intro sE sC sR hsE hsC hsR hnull a b hgap
    refine ⟨hvalid sE sC sR hsE hsC hsR, ?_, ?_⟩
    · intro a'
      rw [hU]
      rcases (hUnn a').lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a', heq.symm⟩ hnull
    · rw [gGap_eq, hMean, hMean]; exact hgap
  split_ifs with hall hnull hEs hCs hRs hE0
  · -- every row is null on `E ⊔ C ⊔ R`: the matching completes
    refine .pure ?_
    have hv := hvalid 0 0 0 h01 h01 h01
    have hcov := h.rebalanced_cover hreb.part xR
    refine ⟨SlotCover.complete d.depot hcov, h.match_ret, ?_⟩
    intro a b hab
    have h0 : (d.retAcct inp.G G' xR 0 0 0).effVal V inp a = 0 := by rw [hU]; exact hall a
    have hres : ∀ e ∈ (d.retAcct inp.G G' xR 0 0 0).E, 0 < TK.wslotResidual e :=
      fun e he => lt_of_lt_of_le (floor_pos hk) (hv.residual_floor e he)
    obtain ⟨hset0, hrf0⟩ := null_chart (V (inp.reader a)) hres hv.cover.rest_pw h0
    have hshort := hv.shortfall a
    rw [h0, mul_zero] at hshort
    have hle := inp.G.sub_le_rowShortfall ((d.retAcct inp.G G' xR 0 0 0).effScore V inp) d.M hab
    have hsc : ∀ l, (d.retAcct inp.G G' xR 0 0 0).effScore V inp a l =
        inp.score V (d.rebGrants G' xR) a l := by
      intro l
      simp only [EnclosedAccount.effScore, hrf0, add_zero]; rfl
    have hrest0 : inp.mval V a (TK.slotListSet (d.retRest ++ [d.anchor xR])) = 0 := by
      have := hset0
      unfold TK.wslotSet at this
      rw [show (d.retAcct inp.G G' xR 0 0 0).E = d.retE xR 0 0 0 from rfl, d.map_slot_retE] at this
      exact this
    have hfin : ∀ l, inp.score V (fun l => d.rebGrants G' xR l ++
        if l = d.depot then d.retRest ++ [d.anchor xR] else []) a l =
          inp.score V (d.rebGrants G' xR) a l := by
      intro l
      have hd : Disjoint (TK.slotListSet (d.rebGrants G' xR l))
          (TK.slotListSet (if l = d.depot then d.retRest ++ [d.anchor xR] else [])) :=
        (pwDisj_append_iff.mp ((SlotCover.complete d.depot hcov).grants_pw l)).2.2
      show inp.A_mod a l + inp.mval V a (TK.slotListSet (d.rebGrants G' xR l ++
        if l = d.depot then d.retRest ++ [d.anchor xR] else [])) = _
      rw [mval_append a hd]
      have : inp.mval V a (TK.slotListSet (if l = d.depot then d.retRest ++ [d.anchor xR] else [])) = 0 := by
        split_ifs
        · exact hrest0
        · simp [EnclosedLevelInput.mval]
      rw [this, add_zero]; rfl
    have hfinal := hle.trans hshort
    rw [hsc, hsc] at hfinal
    rw [hfin, hfin]
    linarith
  · -- a null row: a null division
    refine .pure ⟨hvalid 0 0 0 h01 h01 h01, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hnull
      exact ⟨a, by rw [hU]; exact ha⟩
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      exact ⟨a, by rw [hU]; exact lt_of_le_of_ne (hUnn a) (Ne.symm ha)⟩
  · refine .pure (hmeasured 1 0 0 h11 h01 h01 hnull _ _ ?_)
    have := hEs.choose_spec.choose_spec
    simpa only [one_mul, zero_mul, add_zero] using this
  · refine .pure (hmeasured 0 1 0 h01 h11 h01 hnull _ _ ?_)
    have := hCs.choose_spec.choose_spec
    simpa only [one_mul, zero_mul, add_zero, zero_add] using this
  · refine .pure (hmeasured 0 0 1 h01 h01 h11 hnull _ _ ?_)
    have := hRs.choose_spec.choose_spec
    simpa only [one_mul, zero_mul, zero_add] using this
  · -- shares agree and `E` is empty: pay a certified plan
    have hpos : ∀ a, 0 < d.sRec a + cV a + RV a := by
      intro a
      rcases (hUnn a).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a, heq.symm⟩ hnull
    have hclose : F5Outcome.Sem C_w V inp
        (.sharesClose (d.retAcct inp.G G' xR 0 0 0) (zeroStat d.E) d.C (d.anchor xR)) := by
      refine ⟨?_, hvalid 0 0 0 h01 h01 h01, fun a => by rw [hU]; exact hpos a, ?_⟩
      · simp only [F5Data.retAcct, F5Data.retE, plainEntries, List.map_append, List.append_assoc]
        rfl
      · intro a b
        simp only [effVal_zeroStat, hU, ← h.sRec, ← hcV, ← hRV]
        push Not at hEs hCs hRs
        exact ⟨hEs a b, hCs a b, hRs a b⟩
    refine (readShell_spec V inp d G').bind fun sv hsv => ?_
    rcases hpl : plan ⟨G', xR, RV, cV, sv⟩ with _ | pl
    · exact .pure hclose
    · have hplv := hplan ⟨G', xR, RV, cV, sv⟩ hreb hRV hcV hsv pl hpl
      have hpos' : ∀ a, 0 < inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
        intro a
        have := hpos a
        rw [h.sRec a, hE0, hcV, hRV] at this
        simpa [TK.wslotEffVal] using this
      exact payStage_spec C_w hCw h hinp hdense hE0 (st := ⟨G', xR, RV, cV, sv⟩) hreb hRdem hRV hcV
        hpos' hplv
  · have hpos : ∀ a, 0 < d.sRec a + cV a + RV a := by
      intro a
      rcases (hUnn a).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a, heq.symm⟩ hnull
    refine .pure ⟨?_, hvalid 0 0 0 h01 h01 h01, fun a => by rw [hU]; exact hpos a, ?_⟩
    · simp only [F5Data.retAcct, F5Data.retE, plainEntries, List.map_append, List.append_assoc]
      rfl
    · intro a b
      simp only [effVal_zeroStat, hU, ← h.sRec, ← hcV, ← hRV]
      push Not at hEs hCs hRs
      exact ⟨hEs a b, hCs a b, hRs a b⟩

end ShareStage

/-! ## Part 15: Funding the anchor, and the whole stage -/

/-- One evaluation query: the value of a slot in buyer `r`. -/
def readSlotIn {n : ℕ} (r : Fin n) (S : CakeSlot) : RWTree n ℝ :=
  RWTree.askEval r S.leftEnd S.rightEnd

lemma readSlotIn_spec {n : ℕ} (V : Fin n → CakeValuation) (r : Fin n) (S : CakeSlot) :
    RWTree.Spec V (fun x => x = (V r).val S.toSet) 1 (readSlotIn r S) := by
  refine (RWTree.Spec.askEval r S.hLeft S.hLe S.hRight).mono_post fun x hx => ?_
  rw [hx, CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc _ S.hLe]

open Classical in
/-- Mark, in each row with a positive demand, the prefix of the anchor host of value `K_tax D̂_a`
in its reader (Section F.5, "Funding the discrepancy"). -/
noncomputable def markAnchor {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    RWTree n (Fin k → ℝ) :=
  runFin k fun a => if 0 < d.demand a then
    RWTree.askCut (inp.reader a) d.anchorHost.leftEnd (d.Ktax * d.demand a)
  else .pure d.anchorHost.leftEnd

/-- What a mark records. -/
def MarkOK {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (a : Fin k) (x : ℝ) : Prop :=
  (0 < d.demand a → d.anchorHost.leftEnd ≤ x ∧ x ≤ 1 ∧
      (V (inp.reader a)).val (Set.Icc d.anchorHost.leftEnd x) = d.Ktax * d.demand a) ∧
    (¬ 0 < d.demand a → x = d.anchorHost.leftEnd)

open Classical in
/-- The attaining row: the row with a positive demand whose mark is latest. -/
noncomputable def anchorTop {k : ℕ} (d : F5Data k) (marks : Fin k → ℝ) : Fin k :=
  if hne : (Finset.univ.filter fun a => 0 < d.demand a).Nonempty then
    (Finset.exists_max_image _ marks hne).choose
  else ⟨0, d.hk⟩

section Anchor

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

lemma markAnchor_spec (h : F5Hyp V inp d) :
    RWTree.Spec V (fun marks => ∀ a, MarkOK V inp d a (marks a)) k (markAnchor inp d) := by
  classical
  have hrun := spec_runFin (V := V) k (fun a x => MarkOK V inp d a x) (fun _ => 1)
    (fun a => if 0 < d.demand a then
      RWTree.askCut (inp.reader a) d.anchorHost.leftEnd (d.Ktax * d.demand a)
    else .pure d.anchorHost.leftEnd) (fun a => by
      by_cases hd : 0 < d.demand a
      · rw [ite_eq_left hd]
        have hle : d.Ktax * d.demand a ≤ (V (inp.reader a)).val (Set.Icc d.anchorHost.leftEnd 1) :=
          (h.demand_host a).trans ((V (inp.reader a)).val_mono fun x hx =>
            ⟨hx.1.le, hx.2.trans d.anchorHost.hRight⟩)
        refine (RWTree.Spec.askCut (inp.reader a) d.anchorHost.hLeft
          (d.anchorHost.hLe.trans d.anchorHost.hRight)
          (mul_nonneg h.Ktax_pos.le (h.demand_nonneg a)) hle).mono_post fun x hx => ?_
        exact ⟨fun _ => hx, fun hn => absurd hd hn⟩
      · rw [ite_eq_right hd]
        exact .pure ⟨fun hp => absurd hp hd, fun _ => rfl⟩)
  unfold markAnchor
  simpa using hrun

/-- The value of a mark's prefix is its target. -/
lemma prefix_val (v : CakeValuation) (S : CakeSlot) {x t : ℝ} (hx : S.leftEnd ≤ x)
    (hval : v.val (Set.Icc S.leftEnd x) = t) (ht : t ≤ v.val S.toSet) :
    v.val (S.prefixAt x).toSet = t := by
  rcases le_total x S.rightEnd with hxr | hxr
  · have hc : S.clamp x = x := S.clamp_eq_of_mem hx hxr
    simp only [CakeSlot.prefixAt, CakeSlot.toSet, hc]
    rw [LastScale.val_Ioc_eq_val_Icc _ hx, hval]
  · have hc : S.clamp x = S.rightEnd := by
      simp [CakeSlot.clamp, min_eq_right hxr, max_eq_right S.hLe]
    have hsub : (S.prefixAt x).toSet = S.toSet := by
      simp only [CakeSlot.prefixAt, CakeSlot.toSet, hc]
    rw [hsub]
    refine le_antisymm ?_ ht
    rw [← hval]
    exact v.val_mono fun y hy => ⟨hy.1.le, hy.2.trans hxr⟩

lemma anchor_val_ge (h : F5Hyp V inp d) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOK V inp d a (marks a)) {a : Fin k} (ha : 0 < d.demand a) {y : ℝ}
    (hy : marks a ≤ y) : d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt y).toSet := by
  obtain ⟨h1, -, h3⟩ := (hm a).1 ha
  have := prefix_val (V (inp.reader a)) d.anchorHost h1 h3 (h.demand_host a)
  rw [← this]
  exact (V (inp.reader a)).val_mono (d.anchorHost.prefixAt_mono hy)

/-- The anchor reaches every demand, with equality in the attaining row. -/
theorem anchor_facts (h : F5Hyp V inp d) {marks : Fin k → ℝ} (hm : ∀ a, MarkOK V inp d a (marks a)) :
    (∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor (marks (anchorTop d marks))).toSet) ∧
    ((∃ a, 0 < d.demand a) → 0 < d.demand (anchorTop d marks) ∧
      inp.mval V (anchorTop d marks) (d.anchor (marks (anchorTop d marks))).toSet =
        d.Ktax * d.demand (anchorTop d marks)) ∧
    ((¬ ∃ a, 0 < d.demand a) → marks (anchorTop d marks) = d.anchorHost.leftEnd) := by
  classical
  by_cases hex : ∃ a, 0 < d.demand a
  · have hne : (Finset.univ.filter fun a => 0 < d.demand a).Nonempty := by
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hu : anchorTop d marks = (Finset.exists_max_image _ marks hne).choose := by
      unfold anchorTop; rw [dite_eq_left hne]
    obtain ⟨hmem, hmax⟩ := (Finset.exists_max_image _ marks hne).choose_spec
    rw [← hu] at hmem hmax
    have hupos : 0 < d.demand (anchorTop d marks) := (Finset.mem_filter.mp hmem).2
    refine ⟨fun a => ?_, fun _ => ⟨hupos, ?_⟩, fun hn => absurd hex hn⟩
    · by_cases ha : 0 < d.demand a
      · exact anchor_val_ge h hm ha (hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
      · have : d.demand a = 0 := le_antisymm (not_lt.mp ha) (h.demand_nonneg a)
        rw [this, mul_zero]; exact mval_nonneg a _
    · obtain ⟨h1, -, h3⟩ := (hm _).1 hupos
      exact prefix_val _ d.anchorHost h1 h3 (h.demand_host _)
  · refine ⟨fun a => ?_, fun he => absurd he hex, fun _ => ?_⟩
    · have ha : ¬ 0 < d.demand a := fun ha => hex ⟨a, ha⟩
      have : d.demand a = 0 := le_antisymm (not_lt.mp ha) (h.demand_nonneg a)
      rw [this, mul_zero]; exact mval_nonneg a _
    · exact (hm _).2 fun ha => hex ⟨_, ha⟩

/-- Without demand the anchor is empty and the shells stay: a trivially passed rebalancing. -/
lemma rebal_empty (h : F5Hyp V inp d) :
    RebalOK V inp d d.shellGrants d.anchorHost.leftEnd := by
  have hR : (d.anchor d.anchorHost.leftEnd).toSet = ∅ := by
    unfold F5Data.anchor
    rw [CakeSlot.toSet_eq_empty_iff]
    simp [CakeSlot.prefixAt, d.anchorHost.clamp_eq_of_mem le_rfl d.anchorHost.hLe]
  refine ⟨d.hPart, fun a l₁ l₂ _ _ => ?_⟩
  unfold anchorShiftNetLoss
  simp only [rawBank_normVal, hR, sub_self, add_zero]
  have h0 : inp.mval V a ∅ = 0 := by simp [EnclosedLevelInput.mval]
  rw [h0]
  simp only [ite_self, sub_self, abs_zero, add_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (θf_pos d.hk).le) (h.c0_nonneg a)

end Anchor

open Classical in
/-- **The Section F.5 stage.** Fund the demands with the anchor, check the payment shell in the
attaining row, and shift the shell boundaries by Lemma C.4. A failed shift continues with the
two-crop account of the source layout, and passed shifts with the shares of the retained
account, followed by the payment of a certified plan. -/
noncomputable def runF5SettleOrDivide {n K k : ℕ} (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (plan : Rebalanced k → Option (PayPlan k)) : RWTree n (F5Outcome k) :=
  (markAnchor inp d).bind fun marks =>
    (TK.evalSlotListOnFinset [d.anchor (marks (anchorTop d marks))] (readerSet inp)).bind fun fR =>
      if ∃ a, 0 < d.demand a then
        (readSlotIn (inp.reader (anchorTop d marks)) inp.W_slot).bind fun Wu =>
          (runFin k fun t => readSlotIn (inp.reader (anchorTop d marks)) (d.shellGrants t)).bind
            fun sh =>
              if hbad : ∃ t : Fin k, 0 < t.val ∧ sh t < Fm k * Wu / (4 * k) then
                .pure (.done (.discrepancy (d.shellGrants hbad.choose) (anchorTop d marks) inp.r_ref))
              else
                (TK.withdrawAnchorMemo d.hk (rawBank inp) inp.G d.titleOrder d.shell d.shellGrants
                    d.hPart (anchorTop d marks) (fun a => fR (inp.reader a)) d.c0 (θf k)).bind fun o =>
                  match o with
                  | .failed _ Q w i =>
                      cropStage inp d (marks (anchorTop d marks)) (fun a => fR (inp.reader a))
                        (anchorTop d marks) i Q w
                  | .passed G' =>
                      shareStage inp d plan G' (marks (anchorTop d marks)) (fun a => fR (inp.reader a))
      else shareStage inp d plan d.shellGrants (marks (anchorTop d marks)) (fun a => fR (inp.reader a))

section Main

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- The stage asks at most `17 k + 4 |activeEdges| + 4` queries, and every outcome meets its
guarantees. -/
theorem runF5SettleOrDivide_spec' (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {plan : Rebalanced k → Option (PayPlan k)} (hplan : PlanSound V inp d plan) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp) (17 * k + 4 * inp.activeEdges.card + 4)
      (runF5SettleOrDivide inp d plan) := by
  classical
  have hk := d.hk
  set act := inp.activeEdges.card
  set Bshare := k + ((k + act) + (8 * k + act + 3)) with hBshare
  set Bc4 := 2 * (k + act) + 2 * k with hBc4
  have hfinal : k + (k + (1 + (k + (Bc4 + Bshare)))) ≤ 17 * k + 4 * act + 4 := by omega
  refine RWTree.Spec.mono_budget ?_ hfinal
  unfold runF5SettleOrDivide
  refine (markAnchor_spec h).bind fun marks hm => ?_
  obtain ⟨hdem, hupos, hnone⟩ := anchor_facts h hm
  set u := anchorTop d marks with hu_def
  set xR := marks u with hxR_def
  refine (readSlot_spec V inp (d.anchor xR)).bind fun fR hfR => ?_
  have hRV : ∀ a, (fun a => fR (inp.reader a)) a = inp.mval V a (d.anchor xR).toSet := hfR
  split_ifs with hex
  · obtain ⟨hdu, hRu⟩ := hupos hex
    refine (readSlotIn_spec V (inp.reader u) inp.W_slot).bind fun Wu hWu => ?_
    have hrun := spec_runFin (V := V) k
      (fun t x => x = (V (inp.reader u)).val (d.shellGrants t).toSet) (fun _ => 1)
      (fun t => readSlotIn (inp.reader u) (d.shellGrants t))
      (fun t => readSlotIn_spec V (inp.reader u) (d.shellGrants t))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrun
    refine hrun.bind fun sh hsh => ?_
    have hWpos : 0 < Wu := by rw [hWu]; exact hinp.mval_pos u
    split_ifs with hbad
    · -- an insufficient shell grant separates `u` from the reference buyer
      refine RWTree.Spec.pure ?_
      set t := hbad.choose
      obtain ⟨htpos, htlt⟩ := hbad.choose_spec
      have hsub : (d.shellGrants t).toSet ⊆ inp.W_slot.toSet := by
        have h1 := h.cover.grant_subset (d.titleOrder t)
        refine Set.Subset.trans ?_ h1
        simp only [F5Data.retGrants, TK.slotListSet_append, F5Data.shellPart,
          Equiv.symm_apply_apply, TK.slotListSet_cons]
        exact Set.subset_union_of_subset_left Set.subset_union_left _
      refine ⟨hsub, ?_⟩
      have hvW := hinp.vW_pos
      have href : inp.mval V inp.r_ref (d.shellGrants t).toSet / inp.mval V inp.r_ref inp.W_slot.toSet =
          Fm k / k := by
        rw [h.shell_ref t, ← hinp.vW_eq_mval]; field_simp
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hush : inp.mval V u (d.shellGrants t).toSet / inp.mval V u inp.W_slot.toSet < Fm k / (4 * k) := by
        have e1 : inp.mval V u (d.shellGrants t).toSet = sh t := (hsh t).symm
        have e2 : inp.mval V u inp.W_slot.toSet = Wu := hWu.symm
        rw [e1, e2, div_lt_iff₀ hWpos]
        calc sh t < Fm k * Wu / (4 * k) := htlt
          _ = Fm k / (4 * k) * Wu := by ring
      have hush0 : 0 ≤ inp.mval V u (d.shellGrants t).toSet / inp.mval V u inp.W_slot.toSet :=
        div_nonneg (mval_nonneg _ _) (hinp.mval_pos u).le
      have hFk : 0 < Fm k / k := div_pos (Fm_pos hk) hk0
      have hd := disc_le_shell hk
      rw [href, abs_sub_comm, abs_of_pos (by
        have : Fm k / (4 * k) ≤ Fm k / k := by
          apply div_le_div_of_nonneg_left (Fm_pos hk).le hk0 (by linarith)
        linarith)]
      have : Fm k / (4 * k) = 1 / 4 * (Fm k / k) := by field_simp
      linarith
    · -- Lemma C.4 on the frozen entrance graph
      push Not at hbad
      have hF : 0 < Fm k * Wu := mul_pos (Fm_pos hk) hWpos
      have hvalR : ∀ i, (fun a => fR (inp.reader a)) i =
          (rawBank inp).normVal V i (d.anchor xR).toSet := by
        intro i; rw [rawBank_normVal]; exact hRV i
      have hRu_pos : 0 < (rawBank inp).normVal V u (d.anchor xR).toSet := by
        rw [rawBank_normVal, hRu]; exact mul_pos h.Ktax_pos hdu
      have hRu_le : (rawBank inp).normVal V u (d.anchor xR).toSet ≤ Fm k * Wu / (100 * k) := by
        rw [rawBank_normVal, hRu, hWu]; exact h.demand_fit u
      have hShell : ∀ t : Fin k, 0 < t.val →
          Fm k * Wu / (4 * k) ≤ (rawBank inp).normVal V u (d.shellGrants t).toSet := by
        intro t ht
        rw [rawBank_normVal]
        have := hbad t ht
        rw [hsh t] at this
        exact this
      have hDisj : Disjoint (d.anchor xR).toSet d.shell.toSet :=
        h.anchor_shell.mono_left (d.anchorHost.prefixAt_subset _)
      have hc4 := TK.withdrawAnchorMemo_spec d.hk (rawBank inp) V inp.G d.titleOrder d.shell
        d.shellGrants d.hPart hDisj hF hvalR hRu_pos hRu_le hShell h.c0_nonneg (θf_pos hk)
        (θf_le_third hk)
      have hbudget : 2 * (∑ l, ((inp.G.readers l).image (rawBank inp).buyerIdx).card) + 2 * k ≤ Bc4 := by
        have := sum_image_readers_le inp (G := inp.G) subset_rfl
        change 2 * (∑ l, ((inp.G.readers l).image inp.reader).card) + 2 * k ≤ _
        omega
      refine (hc4.mono_budget hbudget).bind fun o ho => ?_
      cases o with
      | failed t Q w i =>
          obtain ⟨-, hQt, -, -, hw0, hw1, -, hQu, hQpos, -, hCact⟩ := ho
          have hQsub : Q.toSet ⊆ d.shell.toSet := hQt.trans (d.hPart.subset_shell t)
          have hci : (rawBank inp).normVal V i (optSet d.srcC) ≤ d.c0 i := by
            rw [rawBank_normVal]; exact h.src_c0 i
          obtain ⟨-, -, -, -, -, -, -, hi⟩ := hCact _ hci
          simp only [rawBank_normVal] at hQu hQpos hi
          exact (cropStage_spec C_w h hinp hRV hdem hQsub ⟨hw0, hw1⟩ hQu hQpos hi).mono_budget
            (by omega)
      | passed G' =>
          obtain ⟨hpart, -, hpair⟩ := ho
          have hreb : RebalOK V inp d G' xR := by
            refine ⟨hpart, fun a l₁ l₂ h1 h2 => ?_⟩
            have := hpair (fun _ _ => 0) a l₁ l₂ h1 h2
            simp only [rawBank_normVal] at this
            rw [abs_le] at this ⊢
            constructor <;> linarith [this.1, this.2]
          exact shareStage_spec C_w hCw h hinp hdense hplan hreb hdem hRV
  · -- no demand: the anchor is empty and the shells stay
    have hx : xR = d.anchorHost.leftEnd := hnone hex
    have hreb : RebalOK V inp d d.shellGrants xR := by rw [hx]; exact rebal_empty h
    exact (shareStage_spec C_w hCw h hinp hdense hplan hreb hdem hRV).mono_budget (by omega)

/-- **Section F.5 at a dense level.** For a valid dense entrance and the audit's hypotheses,
`runF5SettleOrDivide` asks at most `(15/64) levelWorkBudget C_w K j` queries for every
`C_w ≥ C_w_f5`, and every outcome meets its guarantees: a verified level-`j` return
(discrepancy, completion, null or measured division, or a paid continuation charged at least
`w_j`), or a valid unspent account for the reserve settlement of Appendix G. -/
theorem runF5SettleOrDivide_spec {C_w : ℝ} (hCw : C_w_f5 ≤ C_w) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (d : F5Data k) (h : F5Hyp V inp d)
    (plan : Rebalanced k → Option (PayPlan k)) (hplan : PlanSound V inp d plan) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runF5SettleOrDivide inp d plan) := by
  have hCw0 : 0 ≤ C_w := C_w_f5_pos.le.trans hCw
  refine (SpecDep.of_spec (runF5SettleOrDivide_spec' C_w hCw0 h hinp hdense hplan)).mono ?_
  intro out q ⟨hsem, hq⟩
  exact ⟨f5_queries_le hCw hinp hdense (by omega), hsem⟩

end Main

end LeanCubic.UpperBound.OracleDenseAuditF5
