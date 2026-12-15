import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleDenseStockPrelim
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.OracleDenseAuditF5
import LeanCubic.UpperBound.OracleDensePayPlan
import LeanCubic.UpperBound.OracleLastStep2

/-!
# Appendix G.3 at a dense level: the transfer probe and the reserve settlement

A dense level-`j` call keeps its child's outcome in two regimes of Section F.5, namely after passed
boundary shifts with a significant held tail, and after a failed shift whose crops are small. This
module formalizes the two steps of Appendix G.3 around that choice.

1. **The transfer probe** (`probeDemand`, `probeDemand_spec`). Before Section F.5 spends the
   demands, we want every row's transfer error to be small enough for the anchor to fund it. The
   probe compares each funded error `K_tax te_i` with `F σ_i(W) / (200 k)`. When a row exceeds it,
   Lemma F.1 (the hypothesis `ProbeOK.transfer`) says that one of the row's two signed lists is
   discrepant between the row's incoming reader and the child's reader, and `TK.bestDiscrepantSlot`
   narrows that list to one slot, which is a verified `.discrepancy`. Otherwise the errors become
   the demands, and `F5Hyp` holds. The probe asks at most `6 Lp` queries (`probe_queries_le`).
2. **The reserve settlement** (`settleReserveOnHeld`, `settleReserveOnHeld_spec`). After the
   restoration the bank is `B_0 = E ⊔ C`, and we want to pay out `C` without disturbing the
   child's outcome. A positive row cuts `C` into `k` grants of equal value to it, and every
   incidence of the entrance graph tests its grant against `δ v_i(B_0)` with `δ = N^{-16600}`.
   * If every grant passes, equal shares cancel in every comparison, so a row's comparisons move
     by at most `2 δ v_i(B_0)`. Since `v_i(B_0) ≤ N^{2000} U_i` (`RestoredOK.bank`), this fits half
     of the continuation allowance `ε_g` and a quarter of the division tolerance. We lift a
     continuation (`u_{j+1} + ε_g = u_j` and `γ_{j+1} - a_{j+1} / k - ε_g ≥ γ_j`), a graph or null
     division of the tail, a completion of a tail that every row values at zero, or the child's
     account with its kind.
   * If a grant fails, we keep the account from before the settlement on `B_0`, with the entrance
     graph. Either `C` itself or the failed grant separates the failing row from the cutting row
     by `δ / 2` in physical shares of `B_0`, and Lemma F.2 measures it (`bank_measured_sem`). A row
     null on `B_0` gives a null division instead.
   The settlement asks at most `4k + 2 |activeEdges| + 1` queries, within `15/64` of the level
   budget.

`bank_of_significant` and `bank_of_smallCrops` check the bank bound in the two regimes.

The hypotheses mark where this module stops. `RestoredOK` takes the restored layout's shortfall
and leads after the transfer analysis of Section F.1. `ProbeOK` takes Lemma F.1's bound on the
transfer errors, and the facts of Section F.5 that do not involve the demands (`F5Base`), including
the source layouts of the host swaps. The restoration itself (undoing the anchor withdrawal or the
crops) and the transfer analysis are not formalized here.
-/

namespace LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The settlement tolerance and the level tolerances -/

section Constants

variable {k : ℕ}

/-- Settlement tolerance `δ = x^{200} = N^{-16600}` (Appendix G.4). -/
noncomputable def δs (k : ℕ) : ℝ := ypow k 16600

lemma δs_pos (hk : 1 ≤ k) : 0 < δs k := ypow_pos hk 16600

lemma δs_split (k : ℕ) : δs k = ypow k 14600 * ypow k 2000 :=
  ypow_add' k (by norm_num)

/-- On a bank worth at most `N^{2000} U`, the settlement error `2 δ v(B_0)` is at most
`2 N^{-14600} U`. -/
lemma settle_err_le (hk : 1 ≤ k) {B U : ℝ} (hB : ypow k 2000 * B ≤ U) :
    2 * δs k * B ≤ 2 * ypow k 14600 * U := by
  rw [δs_split]
  have h0 := (ypow_pos hk 14600).le
  calc 2 * (ypow k 14600 * ypow k 2000) * B = 2 * ypow k 14600 * (ypow k 2000 * B) := by ring
    _ ≤ 2 * ypow k 14600 * U := mul_le_mul_of_nonneg_left hB (by linarith)

lemma small_le_eps (hk : 1 ≤ k) : 2 * ypow k 14600 ≤ eps_g_tol TK.T_trial k / 2 := by
  rw [eps_g_eq hk]
  have h1 := ypow_anti hk (show 36 ≤ 14600 by norm_num)
  have h2 := (ypow_pos hk 36).le
  linarith

/-- A physical range of `δ / 2` on the restored bank is a measured gap after Lemma F.2, which
loses the density floor `N^{-c_r}` and a factor `2`. -/
lemma gap_ok (hk : 1 ≤ k) :
    (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ (N_prec k)⁻¹ ^ TK.c_r_trial * (δs k / 2) / 2 := by
  rw [gGap_eq, floor_eq]
  unfold gGap δs
  rw [show ypow k 84 * (ypow k 16600 / 2) / 2 = ypow k 84 * ypow k 16600 / 4 by ring,
    ← ypow_add' k (show 84 + 16600 = 16684 by norm_num)]
  have h1 : ypow k 16685 ≤ ypow k 16684 / 1000 := ypow_succ_le hk 16684
  have h2 := ypow_anti hk (show 16685 ≤ 19000 by norm_num)
  have h3 := (ypow_pos hk 16684).le
  linarith

end Constants

/-- The tolerances of level `j` and `j + 1` that the settlement uses (Appendix G.2). -/
structure LevelFacts (K k j : ℕ) : Prop where
  hk : 1 ≤ k
  u_step : u_cont_tol TK.T_trial K k (j + 1) + eps_g_tol TK.T_trial k = u_cont_tol TK.T_trial K k j
  u_le_a : u_cont_tol TK.T_trial K k j ≤ a_tol TK.A_trial k j / k
  γ_step : gamma_margin K j ≤
    gamma_margin K (j + 1) - a_tol TK.A_trial k (j + 1) / k - eps_g_tol TK.T_trial k
  γ_gt : 12 < gamma_margin K j
  eps_nonneg : 0 ≤ eps_g_tol TK.T_trial k
  a_nonneg : 0 ≤ a_tol TK.A_trial k j / k
  u_nonneg : 0 ≤ u_cont_tol TK.T_trial K k (j + 1)
  small_eps : 2 * ypow k 14600 ≤ eps_g_tol TK.T_trial k / 2
  small_a : 2 * ypow k 14600 ≤ a_tol TK.A_trial k j / k / 4

lemma levelFacts {n K k j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    LevelFacts K k inp.j := by
  have hP := TK.precision_valid_large (K := K) (k := k) (j := inp.j) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have heps : 0 ≤ eps_g_tol TK.T_trial k := by unfold eps_g_tol tau_0_tol N_prec; positivity
  have hstep := hP.depth.u_cont_step
  change u_cont_tol _ K k (inp.j + 1) + eps_g_tol TK.T_trial k = _ at hstep
  have hγ := hP.depth.gamma_step
  change gamma_margin K inp.j ≤ gamma_margin K (inp.j + 1) -
    a_tol TK.A_trial k (inp.j + 1) / (k : ℝ) - eps_g_tol TK.T_trial k at hγ
  have h25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hθ := θ_le_atol hk h25 hinp.K_lt hdense
  have hsa : 2 * ypow k 14600 ≤ a_tol TK.A_trial k inp.j / k / 4 := by
    have h1 : 48 * θf k ≤ a_tol TK.A_trial k inp.j / k := by
      rw [le_div_iff₀ hk0]; linarith
    have h2 := ypow_anti hk (show 83 ≤ 14600 by norm_num)
    have h3 := (ypow_pos hk 14600).le
    unfold θf at h1
    linarith
  refine ⟨hk, hstep, (hP.depth.u_cont_lt_tau_0.trans hP.depth.tau_0_lt_a_div_k).le, hγ,
    hP.depth.twelve_lt_gamma, heps, ?_, ?_, small_le_eps hk, hsa⟩
  · have : 0 ≤ a_tol TK.A_trial k inp.j := by unfold a_tol N_prec; positivity
    positivity
  · unfold u_cont_tol eps_g_tol tau_0_tol N_prec; positivity

/-- Lead coefficient that a restored child record keeps: `γ_{j+1} - a_{j+1} / k - ε_g / 2`. -/
noncomputable def leadCoef (K k j : ℕ) : ℝ :=
  gamma_margin K (j + 1) - a_tol TK.A_trial k (j + 1) / k - eps_g_tol TK.T_trial k / 2

lemma LevelFacts.lead_sub {K k j : ℕ} (h : LevelFacts K k j) :
    gamma_margin K j ≤ leadCoef K k j - eps_g_tol TK.T_trial k / 2 := by
  unfold leadCoef; linarith [h.γ_step]

lemma LevelFacts.lead_ge_one {K k j : ℕ} (h : LevelFacts K k j) : 1 ≤ leadCoef K k j := by
  have := h.lead_sub; linarith [h.γ_gt, h.eps_nonneg]

/-! ## Part 2: The restored layout -/

section Record

variable {n K k : ℕ}

/-- The child outcome that a restored layout keeps (Appendix G.3). -/
inductive Proposal (k : ℕ)
  /-- A list of continuations whose last tail `T` is held, with the child's graph and matching. -/
  | cont (T : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
  /-- An unspent account of the child on the held chart `E`, of the given kind. -/
  | div (E : List (TK.WeightedSlot (Fin k))) (G_div : BipOpenGraph (Fin k) (Fin k))
      (M : Fin k ≃ Fin k) (kind : EnclosedDivKind k)

namespace Proposal

/-- The held chart: the tail with no refunds, or the child's chart. -/
def held : Proposal k → List (TK.WeightedSlot (Fin k))
  | cont T _ _ => [plainSlot T]
  | div E _ _ _ => E

/-- The graph that the child hands back. -/
def graph : Proposal k → BipOpenGraph (Fin k) (Fin k)
  | cont _ G' _ => G'
  | div _ G _ _ => G

/-- The matching that the child hands back. -/
def matching : Proposal k → Fin k ≃ Fin k
  | cont _ _ M' => M'
  | div _ _ M _ => M

end Proposal

/-- A restored layout (Appendix G.3): the grants `fg` before the settlement, the reserve `C`, the
child outcome that we keep, and the recorded values of the held pieces and of the scores. -/
structure Restored (k : ℕ) where
  fg : Fin k → List CakeSlot
  C : Option CakeSlot
  prop : Proposal k
  /-- Recorded values `v_i(E)` of the held pieces. -/
  sE : Fin k → ℝ
  /-- Recorded scores `A_mod i l + v_i(fg l)` on the open edges. -/
  sc : Fin k → Fin k → ℝ

/-- What the transfer analysis of Section F.1 gives about the kept child outcome, in the call's
measures and before the settlement. A continuation keeps its shortfall within `u_{j+1} + ε_g / 2`
and its leads within `γ_{j+1} - a_{j+1} / k - ε_g / 2`. An unspent account keeps three quarters of
the division tolerance, the same leads, and its kind. -/
def Proposal.OK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fg : Fin k → List CakeSlot) : Proposal k → Prop
  | .cont T G' M' =>
      G'.numEdges < inp.G.numEdges ∧
      (∀ i l, (i, l) ∈ G'.edges → inp.score V fg i l - inp.score V fg i (M' i) ≤
        (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) *
          inp.mval V i T.toSet) ∧
      (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
        leadCoef K k inp.j * inp.mval V i T.toSet ≤ inp.score V fg i (M' i) - inp.score V fg i b) ∧
      (¬ G'.IsElementary ∨ ∃ c, GlobalComplexity.trialW C_w K inp.j ≤ c ∧
        PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' c)
  | .div E G_div M kind =>
      (∀ i, G_div.rowShortfall (effScoreOf V inp fg E) M i ≤
        3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E) ∧
      (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G_div.edges → ∃ w, (i, w) ∈ G_div.edges ∧
        leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) ≤
          inp.score V fg i w - inp.score V fg i b) ∧
      kind.Valid V inp ⟨fg, E, G_div, M⟩

/-- Hypotheses on a restored layout: it covers the working slot, the held chart is inherited, the
recorded values are exact, the bank `B_0 = E ⊔ C` is worth at most `N^{2000}` times the effective
value of `E` in every row, and the kept outcome meets `Proposal.OK`. -/
structure RestoredOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (R : Restored k) : Prop where
  cover : SlotCover inp.W_slot R.fg (R.prop.held.map TK.WeightedSlot.slot ++ R.C.toList)
  held : HeldOK K inp.j R.prop.held
  graph_sub : R.prop.graph.edges ⊆ inp.G.edges
  matching : R.prop.graph.IsPerfectMatching R.prop.matching
  sE_eq : ∀ i, R.sE i = inp.mval V i (TK.wslotSet R.prop.held)
  sc_eq : ∀ i l, (i, l) ∈ inp.G.edges → R.sc i l = inp.score V R.fg i l
  bank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet R.prop.held) + inp.mval V i (optSet R.C)) ≤
    TK.wslotEffVal (V (inp.reader i)) R.prop.held
  prop_ok : R.prop.OK C_w V inp R.fg

end Record

/-! ### Held charts -/

section Charts

variable {k : ℕ}

lemma wslotSet_plain (T : CakeSlot) : TK.wslotSet [plainSlot (k := k) T] = T.toSet := by
  simp [TK.wslotSet, plainSlot]

lemma effVal_plain (v : CakeValuation) (T : CakeSlot) :
    TK.wslotEffVal v [plainSlot (k := k) T] = v.val T.toSet := by
  simp [TK.wslotEffVal, TK.wslotResidual, plainSlot]

lemma refundVal_plain (v : CakeValuation) (T : CakeSlot) (l : Fin k) :
    TK.wslotRefundVal v [plainSlot (k := k) T] l = 0 := by
  simp [TK.wslotRefundVal, plainSlot]

/-- A tail held whole is an inherited chart. -/
lemma heldOK_plain {K j : ℕ} (hk : 1 ≤ k) (T : CakeSlot) : HeldOK K j [plainSlot (k := k) T] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he l; simp only [List.mem_singleton] at he; subst he; simp [plainSlot]
  · intro e he; simp only [List.mem_singleton] at he; subst he
    rw [plainSlot_residual]; exact floor_le_one hk
  · intro e he; simp only [List.mem_singleton] at he; subst he; simp [plainSlot]
  · have : titlesOf [plainSlot (k := k) T] = ∅ := titlesOf_plain [T] 0
    rw [this]; simp

lemma residual_le_one {e : TK.WeightedSlot (Fin k)} (h : ∀ l, 0 ≤ e.refund l) :
    TK.wslotResidual e ≤ 1 := by
  unfold TK.wslotResidual
  have : 0 ≤ ∑ l, e.refund l := Finset.sum_nonneg fun l _ => h l
  linarith

lemma held_residual_pos {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (hk : 1 ≤ k) : ∀ e ∈ E, 0 < TK.wslotResidual e :=
  fun e he => lt_of_lt_of_le (floor_pos hk) (h.residual_floor e he)

/-- The effective value of a held chart is at most its physical value. -/
lemma held_effVal_le {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) :
    TK.wslotEffVal v E ≤ v.val (TK.wslotSet E) :=
  (TK.wslotEffVal_bounds v hpw (r_star := 0) (fun e he => (held_residual_pos h hk e he).le)
    (fun e he => residual_le_one (h.refund_nonneg e he))).2

lemma held_effVal_nonneg {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation) : 0 ≤ TK.wslotEffVal v E :=
  effVal_nonneg v fun e he => (held_residual_pos h hk e he).le

/-- A promised refund is at most the physical value of the chart. -/
lemma held_refundVal_le {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) (l : Fin k) :
    TK.wslotRefundVal v E l ≤ v.val (TK.wslotSet E) := by
  have hset : v.val (TK.wslotSet E) = (E.map fun e => v.val e.slot.toSet).sum := by
    unfold TK.wslotSet
    rw [val_slotListSet_of_pw v hpw, List.map_map]; rfl
  rw [hset]
  unfold TK.wslotRefundVal
  apply List.sum_le_sum
  intro e he
  have hnn := h.refund_nonneg e he
  have hle : e.refund l ≤ 1 := by
    have h1 : e.refund l ≤ ∑ l', e.refund l' :=
      Finset.single_le_sum (fun l' _ => hnn l') (Finset.mem_univ l)
    have h2 := held_residual_pos h hk e he
    unfold TK.wslotResidual at h2
    linarith
  have hv := v.val_nonneg e.slot.toSet
  nlinarith [hnn l]

lemma held_refundVal_nonneg {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (v : CakeValuation) (l : Fin k) : 0 ≤ TK.wslotRefundVal v E l := by
  unfold TK.wslotRefundVal
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (h.refund_nonneg e he l) (v.val_nonneg _)

end Charts

/-! ## Part 3: Settling the reserve -/

section Settle

variable {n K k : ℕ}

/-- Result of settling the reserve: the reserve grants of the titles, or a failed incidence
`(ib, lb)` of the settlement that the positive row `r` cut, with the readings `cC` of `C`. -/
inductive SettleRes (k : ℕ)
  | ok (gr : Fin k → List CakeSlot)
  | failed (Cs : CakeSlot) (cC : Fin k → ℝ) (ib lb r : Fin k) (g : Fin k → CakeSlot)

open Classical in
/-- Settle the reserve `C` (Appendix G.3). We read `C` in every class reader. If every row is null
on `C`, the depot takes it. Otherwise a positive row cuts `k` grants of equal value to it, and every
incidence `(i, l)` of the entrance graph tests `|v_i(L_l) - v_i(C) / k| ≤ δ v_i(B_0)`, where
`v_i(B_0) = sE i + v_i(C)`. -/
noncomputable def settleC (inp : EnclosedLevelInput n K k) (sE : Fin k → ℝ) :
    Option CakeSlot → RWTree n (SettleRes k)
  | none => .pure (.ok fun _ => [])
  | some Cs =>
      (TK.evalSlotListOnFinset [Cs] (readerSet inp)).bind fun fC =>
        if h : (∃ r, 0 < fC (inp.reader r)) ∧ 1 ≤ k then
          (TK.settleSingleReserveSlot h.2 inp.G inp.reader (Equiv.refl (Fin k)) h.1.choose Cs
              (fun i => fC (inp.reader i)) (fun i => sE i + fC (inp.reader i)) (δs k)).map
            fun out => match out with
              | .passed g => .ok fun l => [g l]
              | .failed ib lb g => .failed Cs (fun i => fC (inp.reader i)) ib lb h.1.choose g
        else .pure (.ok fun l => if l = inp.depot then [Cs] else [])

/-- What a settlement guarantees, where `B i` is row `i`'s value of the bank `E ⊔ C`. Passed
grants cover `C`, and on the entrance graph two of them differ by at most `2 δ B i` in row `i`.
A failed grant exceeds its tolerance in the row `ib`, while the cutting row `r` values it at
exactly `v_r(C) / k`. -/
def SettleOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fg : Fin k → List CakeSlot) (held : List CakeSlot) (C : Option CakeSlot) (B : Fin k → ℝ) :
    SettleRes k → Prop
  | .ok gr =>
      SlotCover inp.W_slot (fun l => fg l ++ gr l) held ∧ (∀ l, (gr l).length ≤ 1) ∧
      ∀ i l l', (i, l) ∈ inp.G.edges → (i, l') ∈ inp.G.edges →
        inp.mval V i (TK.slotListSet (gr l)) - inp.mval V i (TK.slotListSet (gr l')) ≤
          2 * δs k * B i
  | .failed Cs cC ib lb r g =>
      C = some Cs ∧ (∀ i, cC i = inp.mval V i Cs.toSet) ∧ 0 < cC r ∧
      (g lb).toSet ⊆ Cs.toSet ∧ inp.mval V r (g lb).toSet = cC r / k ∧ 0 < B ib ∧
      δs k * B ib < |inp.mval V ib (g lb).toSet - cC ib / k|

lemma optSet_some (Cs : CakeSlot) : optSet (some Cs) = Cs.toSet := by
  simp [optSet, TK.slotListSet_singleton]

lemma optSet_none : optSet none = ∅ := by simp [optSet]

/-- The depot takes a null reserve whole. -/
lemma depotCover (Cs : CakeSlot) (l₀ : Fin k) :
    SetCover (TK.slotListSet [Cs]) (fun l => if l = l₀ then [Cs] else []) [] := by
  refine ⟨fun l => ?_, List.Pairwise.nil, fun l₁ l₂ hne => ?_, fun l => by simp, ?_⟩
  · split_ifs <;> simp
  · dsimp only
    by_cases h₁ : l₁ = l₀
    · have h₂ : l₂ ≠ l₀ := fun h₂ => hne (h₁.trans h₂.symm)
      simp [h₂]
    · simp [h₁]
  · simp only [TK.slotListSet_nil, Set.union_empty]
    have : ∀ l, TK.slotListSet (if l = l₀ then [Cs] else []) =
        if l = l₀ then TK.slotListSet [Cs] else ∅ := fun l => slotListSet_ite _
    simp only [this]
    exact iUnion_ite_eq_self l₀ _

theorem settleC_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {fg : Fin k → List CakeSlot} {held : List CakeSlot} {C : Option CakeSlot}
    (hcov : SlotCover inp.W_slot fg (held ++ C.toList)) {sE : Fin k → ℝ}
    (hsE : ∀ i, sE i = inp.mval V i (TK.slotListSet held)) :
    RWTree.Spec V (SettleOK V inp fg held C
        (fun i => inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet C)))
      (3 * k + inp.activeEdges.card) (settleC inp sE C) := by
  classical
  have hδ := δs_pos hk
  cases C with
  | none =>
      refine .pure ⟨?_, fun _ => by simp, fun i l l' _ _ => ?_⟩
      · simpa using hcov
      · have h1 : 0 ≤ inp.mval V i (TK.slotListSet held) := mval_nonneg i _
        simp only [TK.slotListSet_nil, optSet_none, EnclosedLevelInput.mval,
          CakeValuation.val_empty, sub_self, add_zero]
        have : 0 ≤ (V (inp.reader i)).val (TK.slotListSet held) := h1
        positivity
  | some Cs =>
      have hcov' : SetCover inp.W_slot.toSet fg ([Cs] ++ held) :=
        (SetCover.ofSlotCover hcov).perm List.perm_append_comm
      have key : RWTree.Spec V (SettleOK V inp fg held (some Cs)
          (fun i => inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet (some Cs))))
          (k + (2 * k + inp.activeEdges.card)) (settleC inp sE (some Cs)) := by
        dsimp only [settleC]
        refine (readSlot_spec V inp Cs).bind fun fC hfC => ?_
        split
        · rename_i h
          set r := h.1.choose with hr
          have hrpos : 0 < fC (inp.reader r) := h.1.choose_spec
          have hc_val : ∀ i, fC (inp.reader i) = (V (inp.reader i)).val Cs.toSet := hfC
          have hc_le : ∀ i, fC (inp.reader i) ≤ sE i + fC (inp.reader i) := by
            intro i
            have : 0 ≤ sE i := by rw [hsE]; exact mval_nonneg i _
            linarith
          have hspec := TK.settleSingleReserveSlot_spec V h.2 inp.G inp.reader (Equiv.refl (Fin k))
            r Cs (fun i => fC (inp.reader i)) (fun i => sE i + fC (inp.reader i)) hc_val hc_le hδ
          have hbud : (k - 1) + ∑ l : Fin k, ((inp.G.readers l).image inp.reader).card ≤
              2 * k + inp.activeEdges.card := by
            have := sum_titleReaders_card_le inp
            unfold titleReaders at this
            omega
          refine (RWTree.Spec.map hspec fun out hout => ?_).mono_budget hbud
          have hB : ∀ i, sE i + fC (inp.reader i) =
              inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet (some Cs)) := by
            intro i; rw [hsE, hc_val, optSet_some]; rfl
          rcases out with g | ⟨ib, lb, g⟩
          · obtain ⟨hpw, hunion, -, -, hall, -⟩ := hout
            refine ⟨?_, fun _ => by simp, fun i l l' hil hil' => ?_⟩
            · have h2 := SetCover.ofPartition Cs g hpw hunion
              rw [← TK.slotListSet_singleton] at h2
              have h3 := hcov'.refine h2
              simpa using h3.toSlotCover
            · have h1 := (abs_le.mp (hall i l hil)).2
              have h2 := (abs_le.mp (hall i l' hil')).1
              simp only [TK.slotListSet_singleton]
              rw [← hB i]
              change (V (inp.reader i)).val (g l).toSet - (V (inp.reader i)).val (g l').toSet ≤ _
              linarith
          · obtain ⟨-, -, hsub, href, -, hBpos, hgt⟩ := hout
            refine ⟨rfl, fun i => hc_val i, hrpos, hsub lb, ?_, ?_, ?_⟩
            · change (V (inp.reader r)).val (g lb).toSet = _
              rw [href lb]
              exact congrArg (· / (k : ℝ)) (hc_val r).symm
            · show 0 < _ + _
              rw [← hB ib]; exact hBpos
            · show δs k * (_ + _) < _
              rw [← hB ib]
              change δs k * (sE ib + fC (inp.reader ib)) <
                |(V (inp.reader ib)).val (g lb).toSet - fC (inp.reader ib) / k|
              rw [hc_val ib]
              rw [hc_val ib] at hgt
              exact hgt
        · rename_i h
          have hnull : ∀ i, (V (inp.reader i)).val Cs.toSet = 0 := by
            intro i
            have h1 : ¬ ∃ r, 0 < fC (inp.reader r) := fun h' => h ⟨h', hk⟩
            push Not at h1
            have := h1 i
            rw [hfC i] at this
            exact le_antisymm this ((V _).val_nonneg _)
          refine .pure ⟨?_, fun l => by dsimp only; split_ifs <;> simp, fun i l l' _ _ => ?_⟩
          · have h3 := hcov'.refine (depotCover Cs inp.depot)
            simpa using h3.toSlotCover
          · have hz : ∀ l, inp.mval V i (TK.slotListSet (if l = inp.depot then [Cs] else [])) = 0 := by
              intro l
              rw [slotListSet_ite]
              split_ifs
              · rw [TK.slotListSet_singleton]; exact hnull i
              · exact CakeValuation.val_empty _
            rw [hz, hz, sub_self]
            have h0 : 0 ≤ inp.mval V i (TK.slotListSet held) := mval_nonneg i _
            have h1 : 0 ≤ inp.mval V i (optSet (some Cs)) := mval_nonneg i _
            positivity
      exact key.mono_budget (by omega)

end Settle

/-! ## Part 4: Lifting the kept outcome after a passed settlement -/

section Pass

variable {n K k : ℕ}

open Classical in
/-- The outcome that a passed settlement keeps (Appendix G.3). A held tail on which every row is
positive gives a continuation, or a graph division when the child's graph is not elementary. A
tail that some rows value at zero gives a null division, and one that every row values at zero is
handed to the depot as a completion. A child account keeps its kind. -/
noncomputable def passOutcome (inp : EnclosedLevelInput n K k) (fg' : Fin k → List CakeSlot)
    (sE : Fin k → ℝ) (newA : Fin k → Fin k → ℝ) : Proposal k → EnclosedLevelOutcome k
  | .cont T G' M' =>
      if ∀ i, 0 < sE i then
        if G'.IsElementary then .continued fg' T G' M' newA
        else .earlyDivision (tailAccount fg' T G' M') .graph
      else if ∃ i, 0 < sE i then .earlyDivision (tailAccount fg' T G' M') .null
      else .completed (fun l => fg' l ++ if l = inp.depot then [T] else []) M'
  | .div E G_div M kind => .earlyDivision ⟨fg', E, G_div, M⟩ kind

/-- Scores after the reserve grants. -/
lemma score_settled {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {fg gr : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover inp.W_slot (fun l => fg l ++ gr l) rest) (i l : Fin k) :
    inp.score V (fun l => fg l ++ gr l) i l =
      inp.score V fg i l + inp.mval V i (TK.slotListSet (gr l)) := by
  have hd := (pwDisj_append_iff.mp (h.grants_pw l)).2.2
  rw [score_append i l hd]
  unfold EnclosedLevelInput.score; ring

/-- A passed settlement keeps the child's outcome, lifted to level `j`. -/
theorem passOutcome_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R)
    {gr : Fin k → List CakeSlot}
    (hgr : SettleOK V inp R.fg (R.prop.held.map TK.WeightedSlot.slot) R.C
      (fun i => inp.mval V i (TK.wslotSet R.prop.held) + inp.mval V i (optSet R.C)) (.ok gr))
    {newA : Fin k → Fin k → ℝ}
    (hnewA : ∀ i l, (i, l) ∈ inp.G.edges →
      newA i l = inp.score V (fun l => R.fg l ++ gr l) i l) :
    (passOutcome inp (fun l => R.fg l ++ gr l) R.sE newA R.prop).Sem C_w V inp := by
  classical
  have hk := hlev.hk
  obtain ⟨hcov', -, hdiff⟩ := hgr
  have hpwE : (R.prop.held.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hR.cover.rest_pw).1
  have hsc : ∀ i l, inp.score V (fun l => R.fg l ++ gr l) i l =
      inp.score V R.fg i l + inp.mval V i (TK.slotListSet (gr l)) := score_settled hcov'
  have hd : ∀ i l l', (i, l) ∈ inp.G.edges → (i, l') ∈ inp.G.edges →
      inp.mval V i (TK.slotListSet (gr l)) - inp.mval V i (TK.slotListSet (gr l')) ≤
        2 * ypow k 14600 * TK.wslotEffVal (V (inp.reader i)) R.prop.held :=
    fun i l l' hl hl' => (hdiff i l l' hl hl').trans (settle_err_le hk (hR.bank i))
  have hU : ∀ i, 0 ≤ TK.wslotEffVal (V (inp.reader i)) R.prop.held :=
    fun i => held_effVal_nonneg hR.held hk _
  have hUP : ∀ i, TK.wslotEffVal (V (inp.reader i)) R.prop.held ≤
      inp.mval V i (TK.wslotSet R.prop.held) := fun i => held_effVal_le hR.held hk _ hpwE
  have hdε : ∀ i l l', (i, l) ∈ inp.G.edges → (i, l') ∈ inp.G.edges →
      inp.mval V i (TK.slotListSet (gr l)) - inp.mval V i (TK.slotListSet (gr l')) ≤
        eps_g_tol TK.T_trial k / 2 * TK.wslotEffVal (V (inp.reader i)) R.prop.held :=
    fun i l l' hl hl' => (hd i l l' hl hl').trans (mul_le_mul_of_nonneg_right hlev.small_eps (hU i))
  have hda : ∀ i l l', (i, l) ∈ inp.G.edges → (i, l') ∈ inp.G.edges →
      inp.mval V i (TK.slotListSet (gr l)) - inp.mval V i (TK.slotListSet (gr l')) ≤
        a_tol TK.A_trial k inp.j / k / 4 * TK.wslotEffVal (V (inp.reader i)) R.prop.held :=
    fun i l l' hl hl' => (hd i l l' hl hl').trans (mul_le_mul_of_nonneg_right hlev.small_a (hU i))
  have hsE := hR.sE_eq
  have hok := hR.prop_ok
  have hsub := hR.graph_sub
  have hM := hR.matching
  have hheld := hR.held
  obtain ⟨fg, C, prop, sE, sc⟩ := R
  dsimp only at *
  cases prop with
  | cont T G' M' =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      have hcovT : SlotCover inp.W_slot (fun l => fg l ++ gr l) [T] := hcov'
      have hsub' : G'.edges ⊆ inp.G.edges := hsub
      have hM' : G'.IsPerfectMatching M' := hM
      obtain ⟨hnum, hshort, hlead, hstop⟩ := hok
      have hx : ∀ i, 0 ≤ inp.mval V i T.toSet := fun i => mval_nonneg i _
      have hsEx : ∀ i, sE i = inp.mval V i T.toSet := fun i => by
        rw [hsE i, wslotSet_plain]
      have heff : ∀ i, TK.wslotEffVal (V (inp.reader i)) [plainSlot (k := k) T] =
          inp.mval V i T.toSet := fun i => effVal_plain _ T
      have hdx : ∀ i l l', (i, l) ∈ inp.G.edges → (i, l') ∈ inp.G.edges →
          inp.mval V i (TK.slotListSet (gr l)) - inp.mval V i (TK.slotListSet (gr l')) ≤
            eps_g_tol TK.T_trial k / 2 * inp.mval V i T.toSet := fun i l l' hl hl' => by
        have := hdε i l l' hl hl'
        rwa [heff] at this
      have hu_j : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
        rw [← hlev.u_step]; linarith [hlev.u_nonneg, hlev.eps_nonneg]
      have short' : ∀ i l, (i, l) ∈ G'.edges →
          inp.score V (fun l => fg l ++ gr l) i l - inp.score V (fun l => fg l ++ gr l) i (M' i) ≤
            u_cont_tol TK.T_trial K k inp.j * inp.mval V i T.toSet := by
        intro i l hl
        rw [hsc, hsc]
        have h1 := hshort i l hl
        have h2 := hdx i l (M' i) (hsub' hl) (hsub' (hM' i))
        have e : (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) *
            inp.mval V i T.toSet + eps_g_tol TK.T_trial k / 2 * inp.mval V i T.toSet =
            u_cont_tol TK.T_trial K k inp.j * inp.mval V i T.toSet := by
          rw [← hlev.u_step]; ring
        linarith
      have lead' : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
          gamma_margin K inp.j * inp.mval V i T.toSet ≤
            inp.score V (fun l => fg l ++ gr l) i (M' i) -
              inp.score V (fun l => fg l ++ gr l) i b := by
        intro i b hb hb'
        rw [hsc, hsc]
        have h1 := hlead i b hb hb'
        have h2 := hdx i b (M' i) hb (hsub' (hM' i))
        have h3 := mul_le_mul_of_nonneg_right hlev.lead_sub (hx i)
        rw [sub_mul] at h3
        linarith
      have shortA : ∀ i l, (i, l) ∈ G'.edges →
          inp.score V (fun l => fg l ++ gr l) i l - inp.score V (fun l => fg l ++ gr l) i (M' i) ≤
            a_tol TK.A_trial k inp.j / k * inp.mval V i T.toSet := fun i l hl =>
        (short' i l hl).trans (mul_le_mul_of_nonneg_right hlev.u_le_a (hx i))
      have hv := tailAccount_valid (V := V) hk hcovT hsub' hM' lead' shortA
      dsimp only [passOutcome]
      split_ifs with hall helem hex
      · refine ⟨hcovT, fun i => ?_, hsub', hnum, hM', fun i l hl => hnewA i l (hsub' hl),
          fun i => ?_, lead', hstop.resolve_left (not_not.mpr helem)⟩
        · rw [← hsEx]; exact hall i
        · refine rowShortfall_le_of_forall (mul_nonneg hu_j (hx i)) fun l hl => ?_
          rw [hnewA i l (hsub' hl), hnewA i (M' i) (hsub' (hM' i))]
          exact short' i l hl
      · refine ⟨hv.1, fun i => ?_, helem⟩
        rw [hv.2, ← hsEx]; exact hall i
      · refine ⟨hv.1, ?_, ?_⟩
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          refine ⟨i, ?_⟩
          rw [hv.2]; rw [hsEx] at hi; exact le_antisymm hi (hx i)
        · obtain ⟨i, hi⟩ := hex
          exact ⟨i, by rw [hv.2, ← hsEx]; exact hi⟩
      · push Not at hex
        have hz : ∀ i, inp.mval V i T.toSet = 0 := fun i =>
          le_antisymm (by rw [← hsEx]; exact hex i) (hx i)
        have hcomp := SlotCover.complete inp.depot hcovT
        have hsc2 : ∀ i l, inp.score V (fun l => (fg l ++ gr l) ++
            if l = inp.depot then [T] else []) i l =
            inp.score V (fun l => fg l ++ gr l) i l := by
          intro i l
          rw [score_settled (fg := fun l => fg l ++ gr l) hcomp i l, slotListSet_ite]
          split_ifs
          · rw [TK.slotListSet_singleton, hz i, add_zero]
          · simp [EnclosedLevelInput.mval]
        refine ⟨hcomp, fun i => hsub' (hM' i), fun a b hab => ?_⟩
        rw [hsc2, hsc2]
        by_cases hb' : (a, b) ∈ G'.edges
        · have := short' a b hb'
          rw [hz a, mul_zero] at this
          linarith
        · have := lead' a b hab hb'
          rw [hz a, mul_zero] at this
          linarith
  | div E G_div M kind =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      have hcovE : SlotCover inp.W_slot (fun l => fg l ++ gr l) (E.map TK.WeightedSlot.slot) :=
        hcov'
      have hheldE : HeldOK K inp.j E := hheld
      have hsubE : G_div.edges ⊆ inp.G.edges := hsub
      have hME : G_div.IsPerfectMatching M := hM
      obtain ⟨hshort, hlead, hkind⟩ := hok
      refine ⟨⟨hcovE, hheldE.refund_nonneg, hheldE.residual_floor, hheldE.stat_mem, ?_, hsubE,
        hME, ?_, ?_⟩, ?_⟩
      · rw [refundTitles_eq]
        exact hheldE.titles.trans (by unfold refundCap; omega)
      · intro i b hb hb'
        obtain ⟨w, hw, hl⟩ := hlead i b hb hb'
        refine ⟨w, hw, ?_⟩
        rw [hsc, hsc]
        have h2 := hdε i b w hb (hsubE hw)
        have h3 := hUP i
        have h4 := mul_le_mul_of_nonneg_right hlev.lead_sub
          (mval_nonneg (V := V) (inp := inp) i (TK.wslotSet E))
        have h5 := mul_le_mul_of_nonneg_left h3 (by linarith [hlev.eps_nonneg] :
          (0 : ℝ) ≤ eps_g_tol TK.T_trial k / 2)
        rw [sub_mul] at h4
        change gamma_margin K inp.j * inp.mval V i (TK.wslotSet E) ≤ _
        linarith
      · intro i
        refine rowShortfall_le_of_forall (mul_nonneg hlev.a_nonneg (hU i)) fun l hl => ?_
        show inp.score V (fun l => fg l ++ gr l) i l + TK.wslotRefundVal _ E l -
          (inp.score V (fun l => fg l ++ gr l) i (M i) + TK.wslotRefundVal _ E (M i)) ≤
            a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) E
        rw [hsc, hsc]
        have h1 := (G_div.sub_le_rowShortfall (effScoreOf V inp fg E) M hl).trans (hshort i)
        unfold effScoreOf at h1
        have h2 := hda i l (M i) (hsubE hl) (hsubE (hME i))
        linarith
      · cases kind <;> exact hkind

end Pass

/-! ## Part 5: A failed reserve grant is a division on the restored bank -/

section Fail

variable {n K k : ℕ}

/-- Before the settlement, the kept account is within the division tolerance on the whole entrance
graph. A pruned rival trails its witness by more than the held chart can refund. -/
lemma pre_full {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R) :
    ∀ i l, (i, l) ∈ inp.G.edges →
      effScoreOf V inp R.fg R.prop.held i l -
          effScoreOf V inp R.fg R.prop.held i (R.prop.matching i) ≤
        a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) R.prop.held := by
  have hk := hlev.hk
  have hpwE : (R.prop.held.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hR.cover.rest_pw).1
  have hU := fun i => held_effVal_nonneg hR.held hk (V (inp.reader i))
  have href_le := fun i l => held_refundVal_le hR.held hk (V (inp.reader i)) hpwE l
  have href_nn := fun i l => held_refundVal_nonneg hR.held (V (inp.reader i)) l
  have hok := hR.prop_ok
  have ha := hlev.a_nonneg
  have hL := hlev.lead_ge_one
  obtain ⟨fg, C, prop, sE, sc⟩ := R
  dsimp only at *
  cases prop with
  | cont T G' M' =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      obtain ⟨-, hshort, hlead, -⟩ := hok
      intro i l hl
      unfold effScoreOf
      rw [refundVal_plain, refundVal_plain, effVal_plain]
      have hx : 0 ≤ inp.mval V i T.toSet := mval_nonneg i _
      change _ ≤ a_tol TK.A_trial k inp.j / k * inp.mval V i T.toSet
      by_cases hl' : (i, l) ∈ G'.edges
      · have h1 := hshort i l hl'
        have h2 : u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2 ≤
            a_tol TK.A_trial k inp.j / k := by
          have := hlev.u_step; have := hlev.u_le_a; linarith [hlev.eps_nonneg]
        have h3 := mul_le_mul_of_nonneg_right h2 hx
        linarith
      · have h1 := hlead i l hl hl'
        have h2 : 0 ≤ leadCoef K k inp.j * inp.mval V i T.toSet :=
          mul_nonneg (by linarith) hx
        have h3 : 0 ≤ a_tol TK.A_trial k inp.j / k * inp.mval V i T.toSet := mul_nonneg ha hx
        linarith
  | div E G_div M kind =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      obtain ⟨hshort, hlead, -⟩ := hok
      intro i l hl
      have hsh : ∀ l, (i, l) ∈ G_div.edges →
          effScoreOf V inp fg E i l - effScoreOf V inp fg E i (M i) ≤
            3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E :=
        fun l hl => (G_div.sub_le_rowShortfall _ M hl).trans (hshort i)
      have hU' := hU i
      have h34 : 3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E ≤
          a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) E := by
        have := mul_nonneg ha hU'; nlinarith
      by_cases hl' : (i, l) ∈ G_div.edges
      · exact (hsh l hl').trans h34
      · obtain ⟨w, hw, hlw⟩ := hlead i l hl hl'
        have h1 := hsh w hw
        unfold effScoreOf at h1 ⊢
        have h2 : TK.wslotRefundVal (V (inp.reader i)) E l ≤ inp.mval V i (TK.wslotSet E) :=
          href_le i l
        have h3 := href_nn i w
        have h4 : inp.mval V i (TK.wslotSet E) ≤
            leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) :=
          le_mul_of_one_le_left (mval_nonneg i _) hL
        linarith

/-- An account on the bank `E ⊔ C` that keeps the entrance graph is valid. Its chart `E'` may refine
`E ⊔ C` and carry a statistic, as long as it keeps the set, the effective values and the refunds. -/
lemma failAcct_valid {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R) {Cs : CakeSlot}
    (hC : R.C = some Cs) {E' : List (TK.WeightedSlot (Fin k))}
    (hpw : (E'.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    (hset : TK.wslotSet E' = TK.wslotSet (R.prop.held ++ [plainSlot Cs]))
    (heff : ∀ v : CakeValuation,
      TK.wslotEffVal v E' = TK.wslotEffVal v (R.prop.held ++ [plainSlot Cs]))
    (href : ∀ (v : CakeValuation) (l : Fin k),
      TK.wslotRefundVal v E' l = TK.wslotRefundVal v (R.prop.held ++ [plainSlot Cs]) l)
    (hrefE : ∀ e' ∈ E', ∃ e ∈ R.prop.held ++ [plainSlot Cs], e'.refund = e.refund)
    (hres : ∀ e' ∈ E', (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e')
    (hstat : ∀ e' ∈ E', 0 ≤ e'.stat ∧ e'.stat ≤ 1) :
    (⟨R.fg, E', inp.G, R.prop.matching⟩ : EnclosedAccount k).Valid V inp := by
  have hk := hlev.hk
  have hcov := hR.cover
  rw [hC] at hcov
  have hrefnn : ∀ e' ∈ E', ∀ l, 0 ≤ e'.refund l := by
    intro e' he' l
    obtain ⟨e, he, hEq⟩ := hrefE e' he'
    rw [hEq]
    rcases List.mem_append.mp he with he | he
    · exact hR.held.refund_nonneg e he l
    · simp only [List.mem_singleton] at he; subst he; simp [plainSlot]
  refine ⟨?_, hrefnn, hres, hstat, ?_, subset_rfl, fun i => hR.graph_sub (hR.matching i),
    fun a b hb hb' => absurd hb hb', fun i => ?_⟩
  · refine SlotCover.congr_rest hcov hpw ?_
    change TK.wslotSet E' = _
    rw [hset]
    simp [TK.wslotSet, plainSlot]
  · rw [refundTitles_eq]
    have hsubT : titlesOf E' ⊆ titlesOf R.prop.held := by
      intro l hl
      classical
      unfold titlesOf at hl ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      obtain ⟨e', he', hne⟩ := hl
      obtain ⟨e, he, hEq⟩ := hrefE e' he'
      rw [hEq] at hne
      rcases List.mem_append.mp he with he | he
      · exact ⟨e, he, hne⟩
      · simp only [List.mem_singleton] at he; subst he; exact absurd rfl hne
    exact (Finset.card_le_card hsubT).trans (hR.held.titles.trans (by unfold refundCap; omega))
  · have hU := held_effVal_nonneg hR.held hk (V (inp.reader i))
    have hCnn : 0 ≤ inp.mval V i Cs.toSet := mval_nonneg i _
    have heffE : TK.wslotEffVal (V (inp.reader i)) E' =
        TK.wslotEffVal (V (inp.reader i)) R.prop.held + inp.mval V i Cs.toSet := by
      rw [heff, TK.wslotEffVal_append, effVal_plain]; rfl
    have hpos : 0 ≤ TK.wslotEffVal (V (inp.reader i)) E' := by rw [heffE]; linarith
    refine rowShortfall_le_of_forall (mul_nonneg hlev.a_nonneg hpos) fun l hl => ?_
    show inp.score V R.fg i l + TK.wslotRefundVal _ E' l -
        (inp.score V R.fg i (R.prop.matching i) + TK.wslotRefundVal _ E' (R.prop.matching i)) ≤
      a_tol TK.A_trial k inp.j / k * TK.wslotEffVal _ E'
    rw [href, href, TK.wslotRefundVal_append, TK.wslotRefundVal_append, refundVal_plain,
      refundVal_plain, heffE]
    have h1 := pre_full hlev hR i l hl
    unfold effScoreOf at h1
    have h2 := mul_le_mul_of_nonneg_left hCnn hlev.a_nonneg
    linarith

/-- The value of the bank `E ⊔ C`. -/
lemma val_bank (v : CakeValuation) {held : List (TK.WeightedSlot (Fin k))} {Cs : CakeSlot}
    (hpw : (held.map TK.WeightedSlot.slot ++ [Cs]).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) :
    v.val (TK.wslotSet (held ++ [plainSlot Cs])) = v.val (TK.wslotSet held) + v.val Cs.toSet := by
  have e : TK.wslotSet (held ++ [plainSlot Cs]) =
      TK.slotListSet (held.map TK.WeightedSlot.slot ++ [Cs]) := by
    simp [TK.wslotSet, plainSlot]
  rw [e, val_slotListSet_append v hpw]
  simp [TK.wslotSet]

/-- The account of a failed settlement on the bank `E ⊔ C`, with the Lemma F.2 statistic of the
indicator of `X` at midpoint `m`. It keeps the entrance graph. -/
noncomputable def bankAcct (inp : EnclosedLevelInput n K k) (fg : Fin k → List CakeSlot)
    (held : List (TK.WeightedSlot (Fin k))) (Cs : CakeSlot) (M : Fin k ≃ Fin k) (X : CakeSlot)
    (m : ℝ) : EnclosedAccount k :=
  ⟨fg, TK.buildIndicatorUnspent (held ++ [plainSlot Cs]) [X] ((N_prec k)⁻¹ ^ TK.c_r_trial) m,
    inp.G, M⟩

/-- A sub-slot `X` of `C` whose physical shares of the bank differ by `δ / 2` in two rows gives a
measured division on the bank (Lemma F.2). -/
theorem bank_measured_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R) {Cs : CakeSlot}
    (hC : R.C = some Cs) (X : CakeSlot) (hX : X.toSet ⊆ Cs.toSet) (ib r : Fin k)
    (hpos : ∀ a, 0 < inp.mval V a (TK.wslotSet R.prop.held) + inp.mval V a Cs.toSet)
    (hgap : δs k / 2 ≤
      |inp.mval V ib X.toSet / (inp.mval V ib (TK.wslotSet R.prop.held) + inp.mval V ib Cs.toSet) -
        inp.mval V r X.toSet / (inp.mval V r (TK.wslotSet R.prop.held) + inp.mval V r Cs.toSet)|) :
    (EnclosedLevelOutcome.earlyDivision (bankAcct inp R.fg R.prop.held Cs R.prop.matching X
      ((inp.mval V ib X.toSet /
          (inp.mval V ib (TK.wslotSet R.prop.held) + inp.mval V ib Cs.toSet) +
        inp.mval V r X.toSet /
          (inp.mval V r (TK.wslotSet R.prop.held) + inp.mval V r Cs.toSet)) / 2))
      (.measured ib r)).Sem C_w V inp := by
  have hk := hlev.hk
  have hcov := hR.cover
  rw [hC] at hcov
  have hpwL : (R.prop.held.map TK.WeightedSlot.slot ++ [Cs]).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by simpa using hcov.rest_pw
  have hpw0 : ((R.prop.held ++ [plainSlot Cs]).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by simpa [plainSlot] using hpwL
  have hval : ∀ a, (V (inp.reader a)).val (TK.wslotSet (R.prop.held ++ [plainSlot Cs])) =
      inp.mval V a (TK.wslotSet R.prop.held) + inp.mval V a Cs.toSet := fun a => val_bank _ hpwL
  have hXsub : TK.slotListSet [X] ⊆ TK.wslotSet (R.prop.held ++ [plainSlot Cs]) := by
    rw [TK.slotListSet_singleton]
    refine hX.trans ?_
    intro x hx
    simp only [TK.wslotSet, List.map_append, List.map_cons, List.map_nil, TK.slotListSet_append,
      TK.slotListSet_singleton]
    exact Or.inr (by simpa [plainSlot] using hx)
  have hmem : ∀ e ∈ R.prop.held ++ [plainSlot Cs],
      (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e ∧ ∀ l, 0 ≤ e.refund l := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨hR.held.residual_floor e he, hR.held.refund_nonneg e he⟩
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨by rw [plainSlot_residual]; exact floor_le_one hk, fun l => by simp [plainSlot]⟩
  have hF2 := TK.wslot_lemma_F2_full_bank (E := R.prop.held ++ [plainSlot Cs]) [X] (floor_pos hk)
    hpw0 hXsub (fun e he => (hmem e he).1) (fun e he => residual_le_one (hmem e he).2)
    (fun e he => (hmem e he).2) (V (inp.reader ib)) (V (inp.reader r))
    (by rw [hval]; exact hpos ib) (by rw [hval]; exact hpos r)
  dsimp only at hF2
  have hXv : ∀ a, (V (inp.reader a)).val X.toSet = inp.mval V a X.toSet := fun _ => rfl
  rw [TK.slotListSet_singleton, hval, hval, hXv ib, hXv r] at hF2
  obtain ⟨hpw', hset', heff', hrefv', hrefE', -, hresid', hstat', -, -, hgapF2⟩ := hF2
  refine ⟨failAcct_valid hlev hR hC hpw' hset' heff' hrefv' hrefE'
    (fun e he => (hresid' e he).1) hstat', fun a => ?_, ?_⟩
  · change 0 < TK.wslotEffVal _ (TK.buildIndicatorUnspent _ _ _ _)
    rw [heff', TK.wslotEffVal_append, effVal_plain]
    have hb := hR.bank a
    rw [hC, optSet_some] at hb
    have hp := hpos a
    have h1 : 0 < ypow k 2000 * (inp.mval V a (TK.wslotSet R.prop.held) + inp.mval V a Cs.toSet) :=
      mul_pos (ypow_pos hk 2000) hp
    have h2 : 0 ≤ inp.mval V a Cs.toSet := mval_nonneg a _
    change 0 < _ + inp.mval V a Cs.toSet
    linarith
  · refine (gap_ok hk).trans (le_trans ?_ hgapF2)
    have h0 := (floor_pos hk).le
    have := mul_le_mul_of_nonneg_left hgap h0
    change (N_prec k)⁻¹ ^ TK.c_r_trial * (δs k / 2) / 2 ≤
      (N_prec k)⁻¹ ^ TK.c_r_trial * |_ - _| / 2
    linarith

/-- A row null on the bank `E ⊔ C`, next to a row positive on `C`, gives a null division on the
bank. -/
theorem bank_null_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R) {Cs : CakeSlot}
    (hC : R.C = some Cs)
    (hz : ∃ i, inp.mval V i (TK.wslotSet R.prop.held) + inp.mval V i Cs.toSet = 0)
    (hp : ∃ i, 0 < inp.mval V i Cs.toSet) :
    (EnclosedLevelOutcome.earlyDivision
      ⟨R.fg, R.prop.held ++ [plainSlot Cs], inp.G, R.prop.matching⟩ .null).Sem C_w V inp := by
  have hk := hlev.hk
  have hcov := hR.cover
  rw [hC] at hcov
  have hpwL : (R.prop.held.map TK.WeightedSlot.slot ++ [Cs]).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by simpa using hcov.rest_pw
  have hpw0 : ((R.prop.held ++ [plainSlot Cs]).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by simpa [plainSlot] using hpwL
  have hpwE := (List.pairwise_append.mp hpwL).1
  have hstat : ∀ e ∈ R.prop.held ++ [plainSlot Cs], 0 ≤ e.stat ∧ e.stat ≤ 1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hR.held.stat_mem e he
    · simp only [List.mem_singleton] at he; subst he; simp [plainSlot]
  have hres : ∀ e ∈ R.prop.held ++ [plainSlot Cs],
      (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hR.held.residual_floor e he
    · simp only [List.mem_singleton] at he; subst he
      rw [plainSlot_residual]; exact floor_le_one hk
  have heff : ∀ a, TK.wslotEffVal (V (inp.reader a)) (R.prop.held ++ [plainSlot Cs]) =
      TK.wslotEffVal (V (inp.reader a)) R.prop.held + inp.mval V a Cs.toSet := fun a => by
    rw [TK.wslotEffVal_append, effVal_plain]; rfl
  refine ⟨failAcct_valid hlev hR hC hpw0 rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun e he => ⟨e, he, rfl⟩) hres hstat, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hz
    refine ⟨i, ?_⟩
    change TK.wslotEffVal _ _ = 0
    have h1 : 0 ≤ inp.mval V i (TK.wslotSet R.prop.held) := mval_nonneg i _
    have h2 : 0 ≤ inp.mval V i Cs.toSet := mval_nonneg i _
    have hE0 : inp.mval V i (TK.wslotSet R.prop.held) = 0 := by linarith
    have hC0 : inp.mval V i Cs.toSet = 0 := by linarith
    have h3 : TK.wslotEffVal (V (inp.reader i)) R.prop.held ≤ inp.mval V i (TK.wslotSet R.prop.held) :=
      held_effVal_le hR.held hk _ hpwE
    have h4 := held_effVal_nonneg hR.held hk (V (inp.reader i))
    rw [heff, hC0]
    linarith
  · obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    change 0 < TK.wslotEffVal _ _
    rw [heff]
    have := held_effVal_nonneg hR.held hk (V (inp.reader i))
    linarith

end Fail

/-! ## Part 6: The settlement of a restored layout -/

section Main

variable {n K k : ℕ}

open Classical in
/-- After a failed grant, keep the account from before the settlement, on the bank `B_0 = E ⊔ C`
(Appendix G.3). A row null on `B_0` gives a null division. Otherwise we read the failed grant in
the failing row. Either `C` itself or the failed grant separates the failing row from the cutting
row by `δ / 2` in physical shares of `B_0`, and Lemma F.2 measures that slot. -/
noncomputable def failTree (inp : EnclosedLevelInput n K k) (fg : Fin k → List CakeSlot)
    (held : List (TK.WeightedSlot (Fin k))) (M : Fin k ≃ Fin k) (sE : Fin k → ℝ) (Cs : CakeSlot)
    (cC : Fin k → ℝ) (ib lb r : Fin k) (g : Fin k → CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∃ i, sE i + cC i = 0 then
    .pure (.earlyDivision ⟨fg, held ++ [plainSlot Cs], inp.G, M⟩ .null)
  else
    RWTree.eval (inp.reader ib) (g lb).leftEnd (g lb).rightEnd fun gv =>
      if δs k / 2 ≤ |cC ib / (sE ib + cC ib) - cC r / (sE r + cC r)| then
        .pure (.earlyDivision (bankAcct inp fg held Cs M Cs
          ((cC ib / (sE ib + cC ib) + cC r / (sE r + cC r)) / 2)) (.measured ib r))
      else
        .pure (.earlyDivision (bankAcct inp fg held Cs M (g lb)
          ((gv / (sE ib + cC ib) + cC r / k / (sE r + cC r)) / 2)) (.measured ib r))

/-- The triangle inequality behind the choice of the separating slot: if `C` itself does not
separate the two rows by `δ / 2`, the failed grant does. -/
lemma grant_gap {δ Bi Br ci cr x : ℝ} {k : ℕ} (hk : 1 ≤ k) (hBi : 0 < Bi)
    (hfail : δ * Bi < |x - ci / k|) (hC : ¬ δ / 2 ≤ |ci / Bi - cr / Br|) :
    δ / 2 ≤ |x / Bi - cr / k / Br| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push Not at hC
  have h1 : δ < |(x - ci / k) / Bi| := by
    rw [abs_div, abs_of_pos hBi, lt_div_iff₀ hBi]; exact hfail
  have h2 : |(ci / Bi - cr / Br) / k| < δ / 2 := by
    rw [abs_div, abs_of_pos hk0]
    refine lt_of_le_of_lt (div_le_self (abs_nonneg _) hk1) hC
  have e : x / Bi - cr / k / Br = (x - ci / k) / Bi + (ci / Bi - cr / Br) / k := by
    field_simp; ring
  rw [e]
  have := abs_sub_abs_le_abs_sub ((x - ci / k) / Bi) (-((ci / Bi - cr / Br) / k))
  rw [sub_neg_eq_add, abs_neg] at this
  linarith

/-- Every outcome of the failure branch is verified. -/
theorem failTree_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hlev : LevelFacts K k inp.j) {R : Restored k} (hR : RestoredOK C_w V inp R)
    {Cs : CakeSlot} {cC : Fin k → ℝ} {ib lb r : Fin k} {g : Fin k → CakeSlot}
    (hf : SettleOK V inp R.fg (R.prop.held.map TK.WeightedSlot.slot) R.C
      (fun i => inp.mval V i (TK.wslotSet R.prop.held) + inp.mval V i (optSet R.C))
      (.failed Cs cC ib lb r g)) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) 1
      (failTree inp R.fg R.prop.held R.prop.matching R.sE Cs cC ib lb r g) := by
  classical
  have hk := hlev.hk
  obtain ⟨hC, hcC, hrpos, hsubg, hgr, hBpos, hgt⟩ := hf
  have hB : ∀ i, R.sE i + cC i =
      inp.mval V i (TK.wslotSet R.prop.held) + inp.mval V i Cs.toSet := fun i => by
    rw [hR.sE_eq, hcC]
  have hBnn : ∀ i, 0 ≤ R.sE i + cC i := fun i => by
    rw [hB]; exact add_nonneg (mval_nonneg i _) (mval_nonneg i _)
  rw [hC, optSet_some] at hBpos hgt
  have hposOf : (¬ ∃ i, R.sE i + cC i = 0) →
      ∀ a, 0 < inp.mval V a (TK.wslotSet R.prop.held) + inp.mval V a Cs.toSet := by
    intro hz a
    push Not at hz
    rw [← hB]; exact lt_of_le_of_ne (hBnn a) (hz a).symm
  have hgv : (V (inp.reader ib)).val (Set.Icc (g lb).leftEnd (g lb).rightEnd) =
      inp.mval V ib (g lb).toSet :=
    (LastScale.val_Ioc_eq_val_Icc (V (inp.reader ib)) (g lb).hLe).symm
  unfold failTree
  split_ifs with hz huse
  · refine .pure (bank_null_sem hlev hR hC ?_ ⟨r, by rw [← hcC]; exact hrpos⟩)
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, by rw [← hB]; exact hi⟩
  · have hpos := hposOf hz
    refine .eval (g lb).hLeft (g lb).hLe (g lb).hRight (.pure ?_)
    have h := bank_measured_sem hlev hR hC Cs subset_rfl ib r hpos
      (by rw [← hB, ← hB, ← hcC, ← hcC]; exact huse)
    rw [← hB, ← hB, ← hcC, ← hcC] at h
    exact h
  · have hpos := hposOf hz
    refine .eval (g lb).hLeft (g lb).hLe (g lb).hRight (.pure ?_)
    have hgap : δs k / 2 ≤
        |inp.mval V ib (g lb).toSet /
            (inp.mval V ib (TK.wslotSet R.prop.held) + inp.mval V ib Cs.toSet) -
          inp.mval V r (g lb).toSet /
            (inp.mval V r (TK.wslotSet R.prop.held) + inp.mval V r Cs.toSet)| := by
      rw [hgr, ← hB, ← hB]
      refine grant_gap hk (by rw [hB]; exact hpos ib) ?_ huse
      rw [hB]; exact hgt
    have h := bank_measured_sem hlev hR hC (g lb) (hsubg) ib r hpos hgap
    rw [hgr, ← hB, ← hB] at h
    rw [hgv]
    exact h

/-- Read the reserve grants of every title in the title's class readers. -/
noncomputable def readGrants (inp : EnclosedLevelInput n K k) (gr : Fin k → List CakeSlot) :
    RWTree n (Fin k → Fin n → ℝ) :=
  runFin k fun l => TK.evalSlotListOnFinset (gr l) (titleReaders inp l)

lemma readGrants_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {gr : Fin k → List CakeSlot} (hlen : ∀ l, (gr l).length ≤ 1) :
    RWTree.Spec V (fun obs => ∀ l, ∀ r ∈ titleReaders inp l,
        obs l r = ((gr l).map fun S => (V r).val S.toSet).sum)
      (k + inp.activeEdges.card) (readGrants inp gr) := by
  have h := spec_runFin (V := V) k
    (fun l f => ∀ r ∈ titleReaders inp l, f r = ((gr l).map fun S => (V r).val S.toSet).sum)
    (fun l => (titleReaders inp l).card)
    (fun l => TK.evalSlotListOnFinset (gr l) (titleReaders inp l))
    (fun l => (TK.evalSlotListOnFinset_spec V (gr l) _).mono_budget (by
      calc (gr l).length * (titleReaders inp l).card ≤ 1 * (titleReaders inp l).card :=
            Nat.mul_le_mul_right _ (hlen l)
        _ = _ := one_mul _))
  exact h.mono_budget (sum_titleReaders_card_le inp)

/-- **The reserve settlement of Appendix G.3.** Settle the reserve of a restored layout, and lift
the kept child outcome to level `j`, or measure a failed grant on the bank `E ⊔ C`. -/
noncomputable def settleReserveOnHeld (inp : EnclosedLevelInput n K k) (R : Restored k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (settleC inp R.sE R.C).bind fun res =>
    match res with
    | .ok gr => (readGrants inp gr).map fun obs =>
        passOutcome inp (fun l => R.fg l ++ gr l) R.sE
          (fun i l => R.sc i l + obs l (inp.reader i)) R.prop
    | .failed Cs cC ib lb r g => failTree inp R.fg R.prop.held R.prop.matching R.sE Cs cC ib lb r g

/-- Every outcome of the settlement is verified, within `4k + 2 |activeEdges| + 1` queries. -/
theorem settleReserveOnHeld_sem {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hlev : LevelFacts K k inp.j) (R : Restored k)
    (hR : RestoredOK C_w V inp R) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (4 * k + 2 * inp.activeEdges.card + 1)
      (settleReserveOnHeld inp R) := by
  have hk := hlev.hk
  have hcov : SlotCover inp.W_slot R.fg
      (R.prop.held.map TK.WeightedSlot.slot ++ R.C.toList) := hR.cover
  have hsE : ∀ i, R.sE i =
      inp.mval V i (TK.slotListSet (R.prop.held.map TK.WeightedSlot.slot)) := hR.sE_eq
  have key : RWTree.Spec V (fun out => out.Sem C_w V inp)
      ((3 * k + inp.activeEdges.card) + (k + inp.activeEdges.card + 1))
      (settleReserveOnHeld inp R) := by
    refine (settleC_spec V inp hk hcov hsE).bind fun res hres => ?_
    cases res with
    | ok gr =>
        have hres' := hres
        obtain ⟨hcov', hlen, -⟩ := hres
        refine ((readGrants_spec V inp hlen).map fun obs hobs => ?_).mono_budget (by omega)
        refine passOutcome_sem hlev hR hres' fun i l hil => ?_
        have hmem : inp.reader i ∈ titleReaders inp l :=
          Finset.mem_image_of_mem _ (inp.G.mem_readers.mpr hil)
        rw [hobs l _ hmem, score_settled hcov', ← hR.sc_eq i l hil]
        congr 1
        have hpw := (pwDisj_append_iff.mp (hcov'.grants_pw l)).2.1
        exact (val_slotListSet_of_pw _ hpw).symm
    | failed Cs cC ib lb r g =>
        exact (failTree_sem hlev hR hres).mono_budget (by omega)
  exact key.mono_budget (by omega)

/-- **Appendix G.3, the reserve settlement.** For `C_w ≥ C_w_f5`, the settlement of a restored
layout at a dense level asks at most `4k + 2 |activeEdges| + 1 ≤ (15/64) levelWorkBudget C_w K j`
queries, and every outcome meets the call's postcondition. -/
theorem settleReserveOnHeld_spec {C_w : ℝ} (hCw : C_w_f5 ≤ C_w) {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (R : Restored k) (hR : RestoredOK C_w V inp R) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (4 * k + 2 * inp.activeEdges.card + 1)
        (settleReserveOnHeld inp R) ∧
      ((4 * k + 2 * inp.activeEdges.card + 1 : ℕ) : ℝ) ≤
        (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
  ⟨settleReserveOnHeld_sem (levelFacts hinp hdense) R hR,
    f5_queries_le hCw hinp hdense (by omega)⟩

end Main

/-! ## Part 7: The bank bound in the two regimes of Section F.5

`RestoredOK.bank` asks `v_i(E ⊔ C) ≤ N^{2000} U_i`, where `U_i` is the effective value of the held
chart. We check that it holds in both regimes in which Section F.5 keeps the child's outcome
(Appendix G.3). -/

section BankBounds

variable {k : ℕ}

/-- A significant held tail: `E_i ≥ e_* (E_i + c_i^C + R_i)` with `e_* ≥ x^{12} = N^{-996}`, on a
chart of density at least `N^{-84}`. -/
lemma bank_of_significant (hk : 1 ≤ k) {Ev c Rv U e : ℝ} (he : ypow k 996 ≤ e)
    (hE : 0 ≤ Ev) (hc : 0 ≤ c) (hRv : 0 ≤ Rv) (hsig : e * (Ev + c + Rv) ≤ Ev)
    (hU : ypow k 84 * Ev ≤ U) :
    ypow k 2000 * (Ev + c) ≤ U := by
  have hS : 0 ≤ Ev + c + Rv := by linarith
  have h1 : ypow k 996 * (Ev + c + Rv) ≤ Ev :=
    le_trans (mul_le_mul_of_nonneg_right he hS) hsig
  have e2 : ypow k 2000 = ypow k 1004 * ypow k 996 := ypow_add' k (by norm_num)
  have h3 : ypow k 1004 ≤ ypow k 84 := ypow_anti hk (by norm_num)
  have h4 := (ypow_pos hk 1004).le
  have h5 := (ypow_pos hk 996).le
  calc ypow k 2000 * (Ev + c) ≤ ypow k 2000 * (Ev + c + Rv) :=
        mul_le_mul_of_nonneg_left (by linarith) (by rw [e2]; exact mul_nonneg h4 h5)
    _ = ypow k 1004 * (ypow k 996 * (Ev + c + Rv)) := by rw [e2]; ring
    _ ≤ ypow k 1004 * Ev := mul_le_mul_of_nonneg_left h1 h4
    _ ≤ ypow k 84 * Ev := mul_le_mul_of_nonneg_right h3 hE
    _ ≤ U := hU

/-- A failed rebalancing test with small crops: the reserve is at most twice the crop demand
`D^*`, which the two-crop test bounds by `2 d_* s_i / Δ` with `Δ ≥ θ / 2`, on a chart of density at
least `N^{-84}`. -/
lemma bank_of_smallCrops (hk : 1 ≤ k) {Ev c D Δ U : ℝ} (hU0 : 0 ≤ U) (hD : 0 ≤ D)
    (hcD : c ≤ 2 * D) (hDΔ : D * Δ ≤ 2 * dStar k * U) (hΔ : θf k / 2 ≤ Δ)
    (hEU : ypow k 84 * Ev ≤ U) :
    ypow k 2000 * (Ev + c) ≤ U := by
  have hθ := θf_pos hk
  unfold θf dStar at *
  have hd : ypow k 249 = ypow k 166 * ypow k 83 := ypow_add' k (by norm_num)
  have h1 : D * ypow k 83 ≤ 4 * ypow k 249 * U := by
    have := mul_le_mul_of_nonneg_left hΔ hD
    linarith
  have h2 : c * ypow k 83 ≤ (8 * ypow k 166 * U) * ypow k 83 := by
    have := mul_le_mul_of_nonneg_right hcD hθ.le
    rw [hd] at h1
    nlinarith
  have h3 : c ≤ 8 * ypow k 166 * U := le_of_mul_le_mul_right h2 hθ
  have e1 : ypow k 2166 = ypow k 2000 * ypow k 166 := ypow_add' k (by norm_num)
  have e2 : ypow k 2000 = ypow k 1916 * ypow k 84 := ypow_add' k (by norm_num)
  have h4 : ypow k 2166 ≤ 1 / 1000 := (ypow_anti hk (show 1 ≤ 2166 by norm_num)).trans
    (ypow_one_le hk)
  have h5 : ypow k 1916 ≤ 1 / 1000 := (ypow_anti hk (show 1 ≤ 1916 by norm_num)).trans
    (ypow_one_le hk)
  have h6 := (ypow_pos hk 2000).le
  have h7 := (ypow_pos hk 1916).le
  have h8 : ypow k 2000 * c ≤ 8 * ypow k 2166 * U := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left h3 h6
    linarith
  have h9 : ypow k 2000 * Ev ≤ ypow k 1916 * U := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left hEU h7
    linarith
  have h10 : 8 * ypow k 2166 * U ≤ 8 / 1000 * U := by nlinarith
  have h11 : ypow k 1916 * U ≤ 1 / 1000 * U := mul_le_mul_of_nonneg_right h5 hU0
  nlinarith

end BankBounds

/-! ## Part 8: The transfer probe and the demands of Section F.5

Before Section F.5 spends the demands `D̂_i`, the transfer tests of Appendix G.3 record them. Row
`i`'s transfer error `te i` is the excess of the incoming change of its open comparisons over the
child's modeled change (Section F.1). Lemma F.1 bounds it by the normalized discrepancy between the
row's incoming reader and the child's reader on the two signed lists of pieces of the offending
comparison: the working slot, the debit intervals, the recut grants, the held chart and the
packets. If the funded error `K_tax te i` exceeds `F σ_i(W) / (200 k)`, one of the two lists is
discrepant, and `TK.bestDiscrepantSlot` narrows it to one slot. Otherwise the errors are the
demands, and `F5Hyp` holds. -/

section Probe

variable {n K k : ℕ}

/-- The data of Section F.5 with the demands `D`. -/
def withDemand (d : F5Data k) (D : Fin k → ℝ) : F5Data k := { d with demand := D }

/-- `F5Hyp` without the three demand bounds, which the probe establishes, and with the anchor host
worth at least `F / 2` of the working slot in every row (Section F.2). -/
structure F5Base (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    Prop where
  cover : SlotCover inp.W_slot (d.retGrants d.shellGrants [d.anchorHost]) d.retRest
  anchor_shell : Disjoint d.anchorHost.toSet d.shell.toSet
  held : HeldOK K inp.j d.E
  sRec : ∀ a, d.sRec a = TK.wslotEffVal (V (inp.reader a)) d.E
  match_ret : inp.G.IsPerfectMatching d.M
  short_ret : ∀ a, inp.G.rowShortfall
      (effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E) d.M a ≤
    a_tol TK.A_trial k inp.j / k / 2 *
      (TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) + d.Ktax * d.demand a)
  c0_le : ∀ a, d.c0 a ≤ 2 * inp.mval V a (optSet d.C)
  src_cover : ∀ lR lQ, SlotCover inp.W_slot (d.srcGrants lR lQ) d.srcRestList
  src_held : HeldOK K inp.j d.srcE
  src_sRec : ∀ a, d.srcSRec a = TK.wslotEffVal (V (inp.reader a)) d.srcE
  match_src : inp.G.IsPerfectMatching d.srcM
  short_src : ∀ lR lQ a,
    inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) d.srcE) d.srcM a ≤
      a_tol TK.A_trial k inp.j / k *
        (TK.wslotEffVal (V (inp.reader a)) d.srcE +
          θf k / 2 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a))
  src_c0 : ∀ a, inp.mval V a (optSet d.srcC) ≤ d.c0 a
  Ktax_pos : 0 < d.Ktax
  shell_ref : ∀ t, inp.mval V inp.r_ref (d.shellGrants t).toSet = Fm k / k * inp.vW
  c0_nonneg : ∀ a, 0 ≤ d.c0 a
  anchor_value : ∀ a,
    Fm k / 2 * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a d.anchorHost.toSet

/-- Nonnegative demands that pass the funding threshold complete `F5Base` to `F5Hyp`. The anchor
host is worth `F / 2` of the slot, so it covers every funded demand. -/
theorem F5Base.toHyp {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
    (hk : 1 ≤ k) (h : F5Base V inp d) (hnn : ∀ a, 0 ≤ d.demand a)
    (hfit : ∀ a, d.Ktax * d.demand a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (100 * k)) :
    F5Hyp V inp d := by
  refine ⟨h.cover, h.anchor_shell, h.held, h.sRec, h.match_ret, h.short_ret, h.c0_le, h.src_cover,
    h.src_held, h.src_sRec, h.match_src, h.short_src, h.src_c0, h.Ktax_pos, hnn, hfit,
    fun a => ?_, h.shell_ref, h.c0_nonneg⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hF := (Fm_pos hk).le
  have hW := mval_nonneg (V := V) (inp := inp) a inp.W_slot.toSet
  have h1 : Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) ≤
      Fm k / 2 * inp.mval V a inp.W_slot.toSet := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_nonneg hF hW
    nlinarith
  exact (hfit a).trans (h1.trans (h.anchor_value a))

/-- The transfer-list data of the rows (Section F.1): the recorded transfer errors `te`, the two
signed lists `plus i` and `minus i` of slots of the working slot that row `i`'s offending
comparison transfers, the row `rch i` whose incoming reader is the child's reader of row `i`, and
the recorded values `wv i = σ_i(W)` of the working slot. -/
structure Probe (k : ℕ) where
  te : Fin k → ℝ
  plus : Fin k → List CakeSlot
  minus : Fin k → List CakeSlot
  rch : Fin k → Fin k
  wv : Fin k → ℝ

/-- Normalized discrepancy of a list of slots between rows `r` and `i` of the call. -/
noncomputable def disc (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r i : Fin k)
    (L : List CakeSlot) : ℝ :=
  inp.mval V r (TK.slotListSet L) / inp.mval V r inp.W_slot.toSet -
    inp.mval V i (TK.slotListSet L) / inp.mval V i inp.W_slot.toSet

/-- The demands recorded from the transfer errors. -/
noncomputable def Probe.demand (P : Probe k) : Fin k → ℝ := fun i => max 0 (P.te i)

/-- Hypotheses of the probe. `transfer` is Lemma F.1 for row `i`'s offending comparison, with the
signed-list coefficient `Plist`. The lists have at most `Lp` slots, and `const` makes the funding
threshold a discrepancy of `N^{-c_disc}` on one slot. `base` is everything else that Section F.5
needs, for the demands that the probe records. -/
structure ProbeOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d₀ : F5Data k)
    (P : Probe k) (Plist : ℝ) (Lp : ℕ) : Prop where
  base : F5Base V inp (withDemand d₀ P.demand)
  wv_eq : ∀ i, P.wv i = inp.mval V i inp.W_slot.toSet
  plus_pw : ∀ i, (P.plus i).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet
  minus_pw : ∀ i, (P.minus i).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet
  plus_sub : ∀ i, ∀ S ∈ P.plus i, S.toSet ⊆ inp.W_slot.toSet
  minus_sub : ∀ i, ∀ S ∈ P.minus i, S.toSet ⊆ inp.W_slot.toSet
  plus_len : ∀ i, (P.plus i).length ≤ Lp
  minus_len : ∀ i, (P.minus i).length ≤ Lp
  transfer : ∀ i, P.te i ≤ Plist * inp.mval V i inp.W_slot.toSet *
    (|disc V inp (P.rch i) i (P.plus i)| + |disc V inp (P.rch i) i (P.minus i)|)
  Plist_pos : 0 < Plist
  const : 400 * (k : ℝ) * d₀.Ktax * Plist * Lp * ypow k 18000 ≤ Fm k

/-- Result of the probe: the data of Section F.5, or a verified discrepancy. -/
inductive ProbeResult (k : ℕ)
  | data (d : F5Data k)
  | done (out : EnclosedLevelOutcome k)

/-- Guarantee of a probe result. -/
def ProbeResult.Sem (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    ProbeResult k → Prop
  | .data d => F5Hyp V inp d
  | .done out => out.Sem C_w V inp

/-- The two readers of row `i`'s comparison. -/
def pairReaders (inp : EnclosedLevelInput n K k) (P : Probe k) (i : Fin k) : Finset (Fin n) :=
  {inp.reader i, inp.reader (P.rch i)}

lemma pairReaders_card (inp : EnclosedLevelInput n K k) (P : Probe k) (i : Fin k) :
    (pairReaders inp P i).card ≤ 2 := Finset.card_le_two

open Classical in
/-- Narrow row `i`'s funded transfer error to one discrepant slot. We read the two signed lists
in the two readers, keep the list with the larger normalized discrepancy, and narrow it with
`TK.bestDiscrepantSlot` (Appendix G.3). -/
noncomputable def probeSearch (inp : EnclosedLevelInput n K k) (P : Probe k) (i : Fin k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset (P.plus i) (pairReaders inp P i)).bind fun fp =>
    (TK.evalSlotListOnFinset (P.minus i) (pairReaders inp P i)).bind fun fm =>
      (TK.bestDiscrepantSlot (inp.reader i) (inp.reader (P.rch i)) (P.wv i) (P.wv (P.rch i))
          (if |fm (inp.reader (P.rch i)) / P.wv (P.rch i) - fm (inp.reader i) / P.wv i| ≤
              |fp (inp.reader (P.rch i)) / P.wv (P.rch i) - fp (inp.reader i) / P.wv i|
            then P.plus i else P.minus i)).map
        fun res => .discrepancy res.1 (P.rch i) i

/-- A funded transfer error over the threshold is a discrepancy of `N^{-c_disc}` on one slot. -/
theorem probeSearch_spec {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {d₀ : F5Data k} {P : Probe k} {Plist : ℝ} {Lp : ℕ}
    (hP : ProbeOK V inp d₀ P Plist Lp) (i : Fin k)
    (hfail : Fm k * P.wv i / (200 * k) < d₀.Ktax * P.demand i) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (6 * Lp) (probeSearch inp P i) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKt : 0 < d₀.Ktax := hP.base.Ktax_pos
  have hF := Fm_pos hk
  have hq2 : 0 < 200 * (k : ℝ) * d₀.Ktax * Plist :=
    mul_pos (mul_pos (by positivity) hKt) hP.Plist_pos
  have hq4 : 0 < 400 * (k : ℝ) * d₀.Ktax * Plist :=
    mul_pos (mul_pos (by positivity) hKt) hP.Plist_pos
  set r := P.rch i with hr
  have hwi : 0 < inp.mval V i inp.W_slot.toSet := hinp.mval_pos i
  have hwr : 0 < inp.mval V r inp.W_slot.toSet := hinp.mval_pos r
  -- the transfer error is positive, so it exceeds the threshold itself
  have hte : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) < d₀.Ktax * P.te i := by
    rw [← hP.wv_eq i]
    have h0 : 0 < Fm k * P.wv i / (200 * k) := by
      rw [hP.wv_eq i]; exact div_pos (mul_pos hF hwi) (by positivity)
    unfold Probe.demand at hfail
    rcases le_total (P.te i) 0 with h | h
    · rw [max_eq_left h] at hfail; linarith
    · rw [max_eq_right h] at hfail; exact hfail
  -- one of the two lists carries half of the discrepancy
  set dp := disc V inp r i (P.plus i) with hdp
  set dm := disc V inp r i (P.minus i) with hdm
  have hsum : Fm k / (200 * k * d₀.Ktax * Plist) < |dp| + |dm| := by
    have ht := hP.transfer i
    have hPl := hP.Plist_pos
    rw [div_lt_iff₀ hq2]
    have h1 : Fm k * inp.mval V i inp.W_slot.toSet <
        200 * k * d₀.Ktax * (Plist * inp.mval V i inp.W_slot.toSet * (|dp| + |dm|)) := by
      have h2 := mul_le_mul_of_nonneg_left ht hKt.le
      rw [div_lt_iff₀ (by positivity)] at hte
      nlinarith
    have h3 : Fm k * inp.mval V i inp.W_slot.toSet <
        (200 * k * d₀.Ktax * Plist * (|dp| + |dm|)) * inp.mval V i inp.W_slot.toSet := by
      linarith
    nlinarith
  have hpair : ∀ q : Fin k, inp.reader q ∈ pairReaders inp P i → ∀ L : List CakeSlot,
      (L.Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) →
      ∀ f : Fin n → ℝ, (∀ x ∈ pairReaders inp P i, f x = (L.map fun S => (V x).val S.toSet).sum) →
        f (inp.reader q) = inp.mval V q (TK.slotListSet L) := by
    intro q hq L hL f hf
    rw [hf _ hq]; exact (val_slotListSet_of_pw _ hL).symm
  have hmi : inp.reader i ∈ pairReaders inp P i := by simp [pairReaders]
  have hmr : inp.reader r ∈ pairReaders inp P i := by simp [pairReaders, hr]
  refine RWTree.Spec.mono_budget (q₁ := (P.plus i).length * 2 + ((P.minus i).length * 2 + 2 * Lp))
    ?_ (by have := hP.plus_len i; have := hP.minus_len i; omega)
  unfold probeSearch
  refine ((TK.evalSlotListOnFinset_spec V (P.plus i) (pairReaders inp P i)).mono_budget
    (Nat.mul_le_mul_left _ (pairReaders_card inp P i))).bind fun fp hfp => ?_
  refine ((TK.evalSlotListOnFinset_spec V (P.minus i) (pairReaders inp P i)).mono_budget
    (Nat.mul_le_mul_left _ (pairReaders_card inp P i))).bind fun fm hfm => ?_
  have hfpi := hpair i hmi _ (hP.plus_pw i) fp hfp
  have hfpr := hpair r hmr _ (hP.plus_pw i) fp hfp
  have hfmi := hpair i hmi _ (hP.minus_pw i) fm hfm
  have hfmr := hpair r hmr _ (hP.minus_pw i) fm hfm
  -- the chosen list and its discrepancy
  have hchoice : ∀ (L : List CakeSlot), (L = P.plus i ∨ L = P.minus i) →
      Fm k / (400 * k * d₀.Ktax * Plist) < |disc V inp r i L| →
      RWTree.Spec V (fun out => out.Sem C_w V inp) (2 * Lp)
        ((TK.bestDiscrepantSlot (inp.reader i) (inp.reader r) (P.wv i) (P.wv r) L).map
          fun res => EnclosedLevelOutcome.discrepancy res.1 r i) := by
    intro L hL hgap
    have hpw : L.Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by
      rcases hL with rfl | rfl
      · exact hP.plus_pw i
      · exact hP.minus_pw i
    have hsub : ∀ S ∈ L, S.toSet ⊆ inp.W_slot.toSet := by
      rcases hL with rfl | rfl
      · exact hP.plus_sub i
      · exact hP.minus_sub i
    have hlen : L.length ≤ Lp := by
      rcases hL with rfl | rfl
      · exact hP.plus_len i
      · exact hP.minus_len i
    have he : 0 < |disc V inp r i L| := lt_of_le_of_lt (div_nonneg hF.le hq4.le) hgap
    have hs := TK.singleSlotOfDiscrepantPiece_spec V (inp.reader i) (inp.reader r) (P.wv i)
      (P.wv r) L hpw he (by rw [hP.wv_eq i, hP.wv_eq r]; exact le_of_eq rfl)
    refine (RWTree.Spec.map hs fun res hres => ?_).mono_budget (Nat.mul_le_mul_left 2 hlen)
    obtain ⟨hmem, -, -, -, hres⟩ := hres
    refine ⟨hsub _ hmem, ?_⟩
    rw [hP.wv_eq i, hP.wv_eq r] at hres
    have hne : L ≠ [] := by
      rintro rfl
      simp only [disc, TK.slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty,
        zero_div, sub_self, abs_zero, lt_self_iff_false] at he
    have hlen0 : (0 : ℝ) < L.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
    have hlenR : (L.length : ℝ) ≤ Lp := by exact_mod_cast hlen
    rw [disc_eq]
    refine le_trans ?_ hres
    rw [le_div_iff₀ hlen0]
    have hc := hP.const
    have hPl := hP.Plist_pos
    have hy := (ypow_pos hk 18000).le
    have h1 : ypow k 18000 * L.length ≤ ypow k 18000 * Lp := mul_le_mul_of_nonneg_left hlenR hy
    have hq : 0 < 400 * k * d₀.Ktax * Plist := hq4
    rw [div_lt_iff₀ hq] at hgap
    have h2 : (400 * k * d₀.Ktax * Plist) * (ypow k 18000 * Lp) ≤
        (400 * k * d₀.Ktax * Plist) * |disc V inp r i L| := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hq
    have e : |disc V inp r i L| = |inp.mval V r (TK.slotListSet L) / inp.mval V r inp.W_slot.toSet -
        inp.mval V i (TK.slotListSet L) / inp.mval V i inp.W_slot.toSet| := rfl
    linarith
  split_ifs with hcmp
  · rw [hfpi, hfpr, hfmi, hfmr, hP.wv_eq i, hP.wv_eq r] at hcmp
    refine hchoice (P.plus i) (Or.inl rfl) ?_
    have : |dm| ≤ |dp| := hcmp
    rw [div_lt_iff₀ hq4]
    rw [div_lt_iff₀ hq2] at hsum
    nlinarith
  · rw [hfpi, hfpr, hfmi, hfmr, hP.wv_eq i, hP.wv_eq r] at hcmp
    refine hchoice (P.minus i) (Or.inr rfl) ?_
    have : |dp| < |dm| := lt_of_not_ge hcmp
    rw [div_lt_iff₀ hq4]
    rw [div_lt_iff₀ hq2] at hsum
    nlinarith

open Classical in
/-- **The transfer probe.** If some row's funded transfer error exceeds `F σ_i(W) / (200 k)`, narrow
it to a discrepancy. Otherwise record the transfer errors as the demands of Section F.5. -/
noncomputable def probeDemand (inp : EnclosedLevelInput n K k) (d₀ : F5Data k) (P : Probe k) :
    RWTree n (ProbeResult k) :=
  if h : ∃ i, Fm k * P.wv i / (200 * k) < d₀.Ktax * P.demand i then
    (probeSearch inp P h.choose).map .done
  else .pure (.data (withDemand d₀ P.demand))

/-- **Part 1 of Appendix G.3.** The probe asks at most `6 Lp` queries. It returns a verified
discrepancy, or data that meet `F5Hyp`. -/
theorem probeDemand_spec {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {d₀ : F5Data k} {P : Probe k} {Plist : ℝ} {Lp : ℕ}
    (hP : ProbeOK V inp d₀ P Plist Lp) :
    RWTree.Spec V (fun res => res.Sem C_w V inp) (6 * Lp) (probeDemand inp d₀ P) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold probeDemand
  split_ifs with h
  · exact RWTree.Spec.map (probeSearch_spec hinp hP h.choose h.choose_spec) fun out hout => hout
  · push Not at h
    refine .pure (hP.base.toHyp hk (fun a => le_max_left _ _) fun a => ?_)
    have h1 := h a
    rw [hP.wv_eq a] at h1
    have hF := (Fm_pos hk).le
    have hW := mval_nonneg (V := V) (inp := inp) a inp.W_slot.toSet
    have h2 : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (mul_nonneg hF hW) (by positivity) (by linarith)
    exact h1.trans h2

/-- The probe's queries fit `1/16` of the level budget when the lists have at most
`250000 A_{j-1}` slots, the size of four recut grants, the debits, the chart and the packets
(Section H.1). -/
theorem probe_queries_le {C_w : ℝ} (hCw : 24000000 ≤ C_w) {inp : EnclosedLevelInput n K k}
    {Lp : ℕ} (hLp : (Lp : ℝ) ≤ 250000 * GlobalComplexity.budgetA K (inp.j - 1)) :
    ((6 * Lp : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have h1 : (24000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 hA0
  push_cast
  nlinarith

end Probe

end LeanCubic.UpperBound.OracleDenseG3Restore
