import LeanCubic.UpperBound.OracleEncBotLay
import LeanCubic.UpperBound.OracleEncBotAudit
import LeanCubic.UpperBound.OracleDenseStockPrelim
import LeanCubic.UpperBound.OracleDenseNarrowPay
import LeanCubic.UpperBound.OracleLastFineLayout

/-!
# The enclosed last scale: Appendix D, debit marks on the working slots, and signed witnesses

This module prepares the two layouts of an enclosed call at the last scale
(`inp.j = H + 1`, `j₀ < inp.j`, Lemma C.5 with Appendix D and Sections F.2–F.4 of
`cubic_cake_cutting.tex`) so that every open shortfall of either layout beyond the old-price error
`b_i` is witnessed by two pieces of equal reference value. The decision table of Section F.5 then
acts on these witnesses (`OracleEncBotAudit`).

`OracleEncBotLay` cut each working slot `W_a` into equal reference shares and kept the old scores
exact (`b_i = 0`). A shortfall could then sit in a base grant, where no piece of `W_a` and its spare
witnesses it. Here every incoming class marks on `W_a` the deficit of each open entry from its row's
largest score after the fixed placements (Section F.2), the reference buyer reads the marks, and the
grants of `W_a` carry the subsidies of an optimal matching of the reference model.

## The protocol (`runEncDebitLay`)

1. *The stock* (Section C.2, `OracleEncBotFull.runEncStock`). A failed `F`-test is a discrepancy.
2. *Appendix D.* Every class is fitted on the heavy private titles of degree at least
   `d_H = levelCutoff K (H + 1)` (`fitL`). A fit error above `δ_L = N^{-1600}` pays the batch of
   Lemma D.1 at once (`payTreeL`, Section D.2). Otherwise `b_i = fit error · σ_i(W)` (`bErr`).
3. *The reserve* (Section F.2). A reserve share above `τ = N^{-7000}` is a discrepancy with the cutoff
   attainer.
4. *Arms and calibration.* Every class reads both arms of every pair, and fine stock runs Lemma C.3.
5. *The cuts* (`cutBS`). The reference buyer reads the leftover and cuts the base remainder so that
   every title's fixed holding has the same reference value (`baseFracD`, `refFix_eq`), and each
   shell into consecutive grants of `F / k`, the depot's first.
6. *Piece tests* (`fixStage`). Every class of every title, and the reference, read each fixed piece
   of the title. A piece valued differently by at least `N^{-18000}` is a discrepancy. Afterwards the
   entrance matching `M₀` is within `τ₀ + O(k δ)` of every row's favorite (`mErr_le`).
7. *Debit marks* (`debTree`, Appendix D and Section F.2). On each `W_a` every class cuts the row,
   title and residual prefixes of its entries, matched entries included, and the reference buyer
   reads `W_a` and every prefix. Its model of an entry is minus its value of the debit intervals.
8. *The model check* (`modelStage`). If the least subsidies of an optimal matching of the model
   exceed `1/4`, or a matched debit holds four copies of `W_a`, a matched debit of `M₀` is large in the
   reference measure, and one of its pieces is a discrepancy (`debit_disc`).
9. *The grants of the working slots* (`wgStage`). The reference buyer cuts `W_a` into consecutive
   grants of reference value `(psub l + (1 - Σ psub) / k) v_r(W_a)`; the audiences read them.
10. *Witnesses* (`witStage`). For every row, the comparison of its larger excess against its rival is
   two lists of at most twelve sub-slots of `W_a` that the reference values in the opposite order
   (`lists_compare`). Lemma A.4 aligns them and separates the pair onto `W_a` and its spare
   (`auditE`), with list multiplier `152 ≤ (1000 k)^4`.
11. *The excessive-demand test* (`demStage`). A demand `D_i` or calibration demand `p_i` whose tax
   exceeds the anchor's share is a discrepancy on an arm of the row's witness or on the calibration
   prefix.

## Main results

* `runEncDebitLay_spec`: within `½ levelWorkBudget C_w K inp.j` queries for `C_w ≥ C_w_enc_debit`,
  every run returns a verified `EnclosedLevelOutcome` or a hand-off `r : EncDebitReady` with
  `r.Valid C_w V inp`.
* `EncDebitReady.Valid`: the two layouts in the format of `OracleEncBotAudit.EncTwoLayouts`
  (`src_phys`, `src_score`, `wit_phys`, `wit_score`), the demand bound
  `rowShortfall ≤ D_i + b_i` (`D_ge`), the excessive-demand test (`dem_fit`), host
  interchangeability at `5 e₀ c_i` (`anchor_bk`, `T_bk`, `wit_bk`), witness coverage
  `D_i ≤ (1000 k)^4 |z_i|` (`wit_cover`), the calibration (`zVal_eq`, `cal_fail`), and the calibrated
  exit for every case but fine stock (`calibrated`).

## Where this departs from the prompt

* *The fine calibrated exit is not covered.* The clause `calibrated` assumes `r.case ≠ .fine`. Fine
  stock keeps its arms at the depot, so its calibrated exit has no batch to pay. The paper's fine
  branch (face-debit marks on `W_0`, the low-window test, Lemma C.1 on nominal scores, the boosted
  first layout and the high-window test) is not implemented.
* *`c_ref` is weakened to `c_pos`.* A held reserve has some positive row, but the reference buyer's
  reserve value can be zero when the reserve has a null row.
* *The fit uses the cutoff `d_H`.* `OracleDenseStockPrelim.fitC` fits titles of degree at least
  `cutoffD K (H + 1)`, while the private-price event at `H + 1` needs degree at least
  `levelCutoff K (H + 1) = cutoffD K H`. So `b_err` is defined from `fitL`, not from `fitC`.
* *No subsidies in the base targets.* The entrance matching `M₀` already has shortfall `τ₀`, which is
  small against the working slot, so the base grants are balanced without subsidies; the model's
  subsidies are paid on `W_a`.
* *No bound on `acct.E.length` and no block-run decomposition.* The module's own exits are
  discrepancies, continuations and the private-price continuation, never early divisions. The
  calibrated exits are those of `OracleEncBotLay` (`compCallback`, `nullCallback`), re-proved
  under `CoreD` with the bound `200 t c_i`; their measured divisions are not narrowed.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotDebitLay

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open OracleDenseTypes OracleDenseAuditF5 OracleDenseC2Prelim OracleDenseProp334
open OracleEncBotLay
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Appendix D at the last scale

At `j = H + 1` the heavy titles of the private-price event have degree at least
`levelCutoff K (H + 1) = d_H`. We fit every incoming class on these titles and compare the fit
error with the cap `δ_L = N^{-1600}` (Section D.2). -/

section AppendixD

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The heavy cutoff of the last scale, `d_H = ⌊K / T_H⌋`. -/
noncomputable def dH (K : ℕ) : ℕ := GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K)

lemma levelCutoff_last : levelCutoff K (GlobalComplexity.levelsH K + 1) = dH K := by
  unfold levelCutoff dH
  simp

/-- The optimal private fit of class `c` on the normalized entrance table, on the titles of
degree at least `d_H`. -/
noncomputable def fitL (sv : Fin k → ℝ) (c : Fin inp.numCls) :
    OptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp c) (dH K)
      (OracleDensePrelim.normTable inp sv) :=
  chooseOptimalPrivateFit _ _ _ _

/-- The cap on the fit error at the last scale, `δ_L = N^{-1600}`. -/
noncomputable def δL (k : ℕ) : ℝ := ypow k 1600

/-- Every class fits within the cap. -/
def FitOKL (sv : Fin k → ℝ) : Prop := ∀ c, (fitL inp sv c).b ≤ δL k

/-- The old-price error `b_i` of row `i` in raw units: the fit error of its class times
`σ_i(W)`. -/
noncomputable def bErr (sv : Fin k → ℝ) (i : Fin k) : ℝ := (fitL inp sv (inp.cls i)).b * sv i

/-- A heavy private incidence of the row's class that is not an exception of its fit. -/
def IsFitE (sv : Fin k → ℝ) (i l : Fin k) : Prop :=
  (i, l) ∈ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp (inp.cls i)) (dH K) \
    (fitL inp sv (inp.cls i)).S

open Classical in
/-- The incidences whose deficit is cut individually: every open incidence that is not fitted,
matched ones included. -/
noncomputable def exactL (sv : Fin k → ℝ) : List (Fin k × Fin k) :=
  (inp.G.edges.filter fun e => ¬ IsFitE inp sv e.1 e.2).toList

lemma mem_exactL {sv : Fin k → ℝ} {e : Fin k × Fin k} :
    e ∈ exactL inp sv ↔ e ∈ inp.G.edges ∧ ¬ IsFitE inp sv e.1 e.2 := by
  classical
  unfold exactL
  rw [Finset.mem_toList, Finset.mem_filter]

lemma bErr_nonneg {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (i : Fin k) : 0 ≤ bErr inp sv i := by
  unfold bErr
  have h1 := (fitL inp sv (inp.cls i)).b_nonneg
  have h2 : 0 ≤ sv i := by rw [hsv]; exact (hinp.mval_pos i).le
  positivity

/-- Exceptions of the fits number at most `k`. -/
lemma card_exceptionsL_le (sv : Fin k → ℝ) :
    (inp.G.edges.filter fun e => e ∈ (fitL inp sv (inp.cls e.1)).S).card ≤ k := by
  classical
  have hsub : (inp.G.edges.filter fun e => e ∈ (fitL inp sv (inp.cls e.1)).S) ⊆
      Finset.univ.biUnion fun c => (fitL inp sv c).S := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_biUnion.mpr ⟨inp.cls e.1, Finset.mem_univ _, he.2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h1 : ∀ c, (fitL inp sv c).S.card ≤ (OracleDenseStockPrelim.clsSet inp c).card := fun c =>
    ((fitL inp sv c).card_S_le).trans (Nat.div_le_self _ _)
  have h2 : ∑ c, (OracleDenseStockPrelim.clsSet inp c).card = k := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin inp.numCls))) (f := inp.cls)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  calc ∑ c, (fitL inp sv c).S.card ≤ ∑ c, (OracleDenseStockPrelim.clsSet inp c).card :=
        Finset.sum_le_sum fun c _ => h1 c
    _ = k := h2

/-- **The individually cut incidences are public, light, or exceptions of the fits.** -/
lemma exactL_length_le (sv : Fin k → ℝ) :
    (exactL inp sv).length ≤ inp.activeEdges.card + k * dH K + k := by
  classical
  unfold exactL
  rw [Finset.length_toList]
  set L := inp.G.edges.filter fun e => inp.G.titleDeg e.2 < dH K
  set X := inp.G.edges.filter fun e => e ∈ (fitL inp sv (inp.cls e.1)).S
  have hsub : inp.G.edges.filter (fun e => ¬ IsFitE inp sv e.1 e.2) ⊆
      inp.activeEdges ∪ L ∪ X := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hG, hnf⟩ := he
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hX : e ∈ (fitL inp sv (inp.cls e.1)).S
    · exact Or.inr (Finset.mem_filter.mpr ⟨hG, hX⟩)
    by_cases hL : inp.G.titleDeg e.2 < dH K
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hG, hL⟩))
    refine Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hG, fun hpriv => hnf ?_⟩))
    refine Finset.mem_sdiff.mpr ⟨BipOpenGraph.mem_heavyPrivateEdges.mpr ⟨hG, ?_, ?_,
      le_of_not_gt hL⟩, hX⟩
    · simp [OracleDenseStockPrelim.clsSet]
    · intro a ha
      have := hpriv a e.1 (BipOpenGraph.mem_readers.mp ha) hG
      simpa [OracleDenseStockPrelim.clsSet] using this
  have hL : L.card ≤ k * dH K := OracleDensePrelim.card_light_le (G := inp.G) (dH K)
  have hX : X.card ≤ k := card_exceptionsL_le inp sv
  calc (inp.G.edges.filter (fun e => ¬ IsFitE inp sv e.1 e.2)).card ≤
        (inp.activeEdges ∪ L ∪ X).card := Finset.card_le_card hsub
    _ ≤ (inp.activeEdges ∪ L).card + X.card := Finset.card_union_le _ _
    _ ≤ inp.activeEdges.card + L.card + X.card := by
        have := Finset.card_union_le inp.activeEdges L; omega
    _ ≤ _ := by omega

end AppendixD

/-! ## Part 2: The private-price exit at the last scale (Section D.2)

This is `OracleDenseStockPrelim.payTree` with the cap `δ_L` and the cutoff `d_H`: the reference
buyer cuts the working slot into a grant per title, shifted by the subsidies of the raised table,
and a tail of reference fraction `δ_L / (40 k)`. The audiences test the pieces. A failed test is a
discrepancy on the intact slot; otherwise the batch of Lemma D.1 is deleted and guarded. -/

section PayConstants

variable {k : ℕ}

/-- Reference fraction of the tail of a private-price payment. -/
noncomputable def bTL (k : ℕ) : ℝ := δL k / (40 * k)

lemma δL_pos (hk : 1 ≤ k) : 0 < δL k := ypow_pos hk 1600

lemma bTL_pos (hk : 1 ≤ k) : 0 < bTL k := by
  unfold bTL
  have := δL_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma δt_eq_ypow (k : ℕ) : OracleDensePrelim.δt k = ypow k 18000 := by
  rw [OracleDensePrelim.δt_eq, disc_eq]

/-- `k · N^{-(a+1)} ≤ N^{-a} / 1000`. -/
lemma k_mul_ypow_succ (hk : 1 ≤ k) (a : ℕ) {b : ℕ} (hb : a + 1 = b) :
    (k : ℝ) * ypow k b ≤ ypow k a / 1000 := by
  rw [ypow_add' k hb, ypow_one]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (N_prec k)⁻¹ = 1 / (1000 * k) := by unfold N_prec; rw [one_div]
  rw [hN]
  have hy := (ypow_pos hk a).le
  have : (k : ℝ) * (ypow k a * (1 / (1000 * k))) = ypow k a / 1000 := by field_simp
  linarith

lemma two_δt_lt_bTL (hk : 1 ≤ k) : 2 * OracleDensePrelim.δt k ≤ bTL k := by
  rw [δt_eq_ypow]
  unfold bTL δL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  have h1 := k_mul_ypow_succ hk 1600 (b := 1601) rfl
  have h2 := ypow_anti hk (show 1601 ≤ 18000 by norm_num)
  have h3 := (ypow_pos hk 1601).le
  have h4 : (k : ℝ) * ypow k 18000 ≤ (k : ℝ) * ypow k 1601 :=
    mul_le_mul_of_nonneg_left h2 hk0.le
  nlinarith

/-- The witness margin of a payment: `13 (b + δ) + 2 δ ≤ δ_L / k`. -/
lemma pay_guardL (hk : 1 ≤ k) :
    13 * (bTL k + OracleDensePrelim.δt k) + 2 * OracleDensePrelim.δt k ≤ δL k / k := by
  have hb := two_δt_lt_bTL hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ := (OracleDensePrelim.δt_pos hk).le
  have hc : bTL k = δL k / k / 40 := by unfold bTL; field_simp
  rw [hc] at hb ⊢
  have hX : 0 < δL k / k := div_pos (δL_pos hk) hk0
  linarith

/-- The shortfall of a payment: `2 δ ≤ u_j (b - δ)`. -/
lemma pay_shortL (hk : 1 ≤ k) {K j : ℕ} (hj : j ≤ H_levels K + 1) :
    2 * OracleDensePrelim.δt k ≤ u_cont_tol TK.T_trial K k j * (bTL k - OracleDensePrelim.δt k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : ypow k 36 ≤ u_cont_tol TK.T_trial K k j := by
    have hx := OracleDensePrelim.inv_N_pos hk
    set x := (N_prec k)⁻¹ with hxdef
    have hNi : x = 1 / (1000 * k) := by rw [hxdef]; unfold N_prec; rw [one_div]
    have hu' : x ^ 35 / (100 * k) ≤ u_cont_tol TK.T_trial K k j := by
      unfold u_cont_tol eps_g_tol tau_0_tol TK.T_trial
      have h1 : (1 : ℝ) ≤ ((H_levels K + 2 - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ H_levels K + 2 - j)
      have h0 : 0 ≤ x ^ 35 / (100 * k) := by positivity
      rw [← hxdef]
      nlinarith
    have hk100 : x ^ 36 ≤ x ^ 35 / (100 * k) := by
      rw [le_div_iff₀ (by positivity)]
      have : x * (100 * k) ≤ 1 := by rw [hNi]; field_simp; norm_num
      have h35 : 0 < x ^ 35 := by positivity
      calc x ^ 36 * (100 * k) = x ^ 35 * (x * (100 * k)) := by ring
        _ ≤ x ^ 35 * 1 := mul_le_mul_of_nonneg_left this h35.le
        _ = x ^ 35 := by ring
    rw [← ypow_def]
    exact hk100.trans hu'
  have hb := two_δt_lt_bTL hk
  have hδ0 := (OracleDensePrelim.δt_pos hk).le
  have hbd : bTL k / 2 ≤ bTL k - OracleDensePrelim.δt k := by linarith
  -- `bTL ≥ N^{-1602}` and `δt = N^{-18000}`.
  have hbT : ypow k 1602 ≤ bTL k := by
    unfold bTL δL
    rw [le_div_iff₀ (by positivity)]
    have h1 := k_mul_ypow_succ hk 1601 (b := 1602) rfl
    have h2 := ypow_succ_le hk 1600
    have hy1 := (ypow_pos hk 1601).le
    have hy2 := (ypow_pos hk 1602).le
    nlinarith
  have hmul : ypow k 36 * (ypow k 1602 / 2) ≤ u_cont_tol TK.T_trial K k j *
      (bTL k - OracleDensePrelim.δt k) := by
    apply mul_le_mul hu (by linarith) (by have := (ypow_pos hk 1602).le; positivity)
      (le_trans (ypow_pos hk 36).le hu)
  have he : ypow k 36 * ypow k 1602 = ypow k 1638 := (ypow_add' k (by norm_num)).symm
  have hlt : 2 * OracleDensePrelim.δt k ≤ ypow k 36 * (ypow k 1602 / 2) := by
    rw [δt_eq_ypow, mul_div_assoc', he]
    have := ypow_anti hk (show 1639 ≤ 18000 by norm_num)
    have h2 := ypow_succ_le hk 1638
    have := (ypow_pos hk 1639).le
    linarith
  linarith

end PayConstants

section PrivatePriceL

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The supporting subsidy of the optimal matching of the normalized entrance table. -/
noncomputable def qStarL (sv : Fin k → ℝ) : Fin k → ℝ :=
  inp.G.minSubsidy (OracleDensePrelim.normTable inp sv)
    (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))

/-- A heavy private batch of one class (cutoff `d_H`), of reciprocal-degree weight above `1/8`,
whose supporting slack is at least the cap (Lemma D.1). -/
def IsPayBatchL (sv : Fin k → ℝ) (E : Finset (Fin k × Fin k)) : Prop :=
  (∃ c, E ⊆ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c) (dH K)) ∧
    (1 : ℝ) / 8 < ∑ e ∈ E, inp.G.edgeWeight e ∧
    ∀ e ∈ E, δL k ≤ BipOpenGraph.supportSlack (OracleDensePrelim.normTable inp sv)
      (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv)) (qStarL inp sv) e.1 e.2

open Classical in
/-- The batch that the private-price exit pays. -/
noncomputable def payBatchL (sv : Fin k → ℝ) : Finset (Fin k × Fin k) :=
  if h : ∃ E, IsPayBatchL inp sv E then h.choose else ∅

/-- Subsidies of the payment: the raised table of the batch (Section A.1). -/
noncomputable def pPayL (sv : Fin k → ℝ) : Fin k → ℝ :=
  inp.G.minSubsidy (BipOpenGraph.raisedTable (OracleDensePrelim.normTable inp sv)
    (payBatchL inp sv) (δL k)) (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))

/-- Reference fraction of the grant of title `l`. -/
noncomputable def fTL (sv : Fin k → ℝ) (l : Fin k) : ℝ :=
  pPayL inp sv l + (1 - bTL k - ∑ l', pPayL inp sv l') / k

/-- Reference fractions of the `k` grants and the tail. -/
noncomputable def payFracL (sv : Fin k → ℝ) (t : Fin (k + 1)) : ℝ :=
  if h : t.val < k then fTL inp sv ⟨t.val, h⟩ else bTL k

/-- Tests of the payment: every row tests the tail, and the audience of each title tests its
grant. -/
noncomputable def payTestsL (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) :
    List (OracleDensePrelim.Test k) :=
  (List.finRange k).map (fun r => ⟨r, pcs (Fin.last k), bTL k⟩) ++
    (List.finRange k).flatMap fun l =>
      (OracleDensePrelim.readerReps inp l).toList.map fun r => ⟨r, pcs (Fin.castSucc l), fTL inp sv l⟩

/-- The graph after the payment: the batch is deleted. -/
noncomputable def payGraphL (sv : Fin k → ℝ) : BipOpenGraph (Fin k) (Fin k) :=
  ⟨inp.G.edges \ payBatchL inp sv⟩

/-- **The private-price exit at the last scale.** -/
noncomputable def payTreeL (sv : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.cutConsecutiveSubslots (OracleDensePrelim.refBuyer inp) (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)) inp.W_slot (fun t => payFracL inp sv t * inp.vW)).bind
    fun pcs =>
    (OracleDensePrelim.runTests inp (payTestsL inp pcs sv)).bind fun res =>
      match res with
      | some t => .pure (.discrepancy t.slot t.row inp.r_ref)
      | none =>
          (OracleDenseStockPrelim.readGrid inp.reader (fun l => [pcs (Fin.castSucc l)])
              (OracleDenseStockPrelim.auditPairs inp)).map fun tbl =>
            .continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k)) (payGraphL inp sv)
              (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))
              (fun a b => inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b)

end PrivatePriceL

section PaySpecL

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

open OracleDensePrelim in
/-- **Lemma D.1 at the last scale.** If some class misses the cap, the payable batch exists. -/
lemma payBatchL_spec (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} (hfit : ¬ FitOKL inp sv) :
    IsPayBatchL inp sv (payBatchL inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold FitOKL at hfit
  push Not at hfit
  obtain ⟨c, hc⟩ := hfit
  set A := normTable inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStarL inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hb : 0 < (fitL inp sv c).b := lt_of_le_of_lt (δL_pos hk1).le hc
  obtain ⟨E, hsub, -, hwt, hslack, -, -⟩ := (fitL inp sv c).exists_payable_subset hb
    (A_true := A) (r := fun _ => 0) (c := fun _ => 0) (by intro e _; simp only [add_zero]; rfl)
    hMmem hsupp
  have hex : ∃ E, IsPayBatchL inp sv E :=
    ⟨E, ⟨c, hsub.trans ((fitL inp sv c).payableEdges_subset _ _ _)⟩, hwt,
      fun e he => hc.le.trans (hslack e he)⟩
  unfold payBatchL
  rw [dite_eq_left hex]
  exact hex.choose_spec

open OracleDensePrelim in
/-- What the payment subsidies give. -/
lemma pay_factsL (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv) :
    inp.G.IsPerfectMatching (optMatch inp (normTable inp sv)) ∧
      inp.G.IsSupportingSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))
        (pPayL inp sv) ∧
      (∀ e ∈ payBatchL inp sv, δL k / k ≤ BipOpenGraph.supportSlack (normTable inp sv)
        (optMatch inp (normTable inp sv)) (pPayL inp sv) e.1 e.2) ∧
      ∑ l, pPayL inp sv l ≤ 1 / 10 ^ 7 ∧
      payBatchL inp sv ⊆ inp.G.edges ∧ (payBatchL inp sv).Nonempty ∧
      (∀ e ∈ payBatchL inp sv, dH K ≤ inp.G.titleDeg e.2) ∧
      (1 : ℝ) / 8 ≤ ∑ e ∈ payBatchL inp sv, inp.G.edgeWeight e := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  obtain ⟨⟨c, hEsub⟩, hwt, hslack⟩ := payBatchL_spec hinp hfit
  set A := normTable inp sv
  set E := payBatchL inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStarL inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hEG : E ⊆ inp.G.edges := fun e he =>
    (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).1
  have hloss : ∀ i l, (i, l) ∈ E → inp.G.HasForcingLossAtLeast hMne A (δL k) i l :=
    fun i l hil => BipOpenGraph.hasForcingLossAtLeast_mono (hslack (i, l) hil)
      (inp.G.hasForcingLossAtLeast_supportSlack hMne hMmem hsupp i l)
  have hδ := δL_pos hk1
  refine ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem, ?_, ?_, ?_, hEG, ?_, ?_, hwt.le⟩
  · exact BipOpenGraph.isSupportingSubsidy_raisedTable_minSubsidy hMne A hMmem hopt hδ hloss
  · intro e he
    have h := BipOpenGraph.supportSlack_raisedTable_minSubsidy hMne A hMmem hopt hδ hEG hloss
      (i := e.1) (l := e.2) he
    rw [hcard] at h
    exact h
  · have h := BipOpenGraph.sum_raisedTable_minSubsidy_le_sq hMne A
      (BipOpenGraph.mem_perfectMatchings.mpr hinp.matching) hMmem hopt
      (rowShortfall_normTable_le hinp hsv) hδ hloss
    rw [hcard] at h
    refine h.trans ?_
    have h1 := cube_mul_tau_0_le hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
      unfold tau_0_tol; exact (inv_N_pow_pos hk1 _).le
    have hsq : (k : ℝ) ^ 2 * tau_0_tol TK.T_trial k ≤ (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1' (by norm_num)) hτ
    have hcap : (k : ℝ) ^ 2 * (δL k / k) = k * δL k := by field_simp
    have hkδ : (k : ℝ) * δL k ≤ 1 / 10 ^ 8 := by
      unfold δL
      have h1' := k_mul_ypow_succ hk1 1599 (b := 1600) rfl
      have h2 := ypow_le_one hk1 1599
      have h3 := ypow_anti hk1 (show 2 ≤ 1599 by norm_num)
      have h4 := ypow_succ_le hk1 1
      have h5 := ypow_one_le hk1
      have h6 : ypow k 2 = ypow k (1 + 1) := rfl
      linarith
    rw [mul_add, hcap]
    nlinarith
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  · intro e he
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).2.2.2

lemma bTL_le (hk : 1 ≤ k) : bTL k ≤ 1 / 10 := by
  unfold bTL δL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  have := ypow_le_one hk 1600
  nlinarith

lemma fTL_nonneg (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv) (l : Fin k) :
    0 ≤ fTL inp sv l := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨-, hsupp, -, hsum, -⟩ := pay_factsL hinp hsv hfit
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb := bTL_le hk1
  unfold fTL
  have := hsupp.1 l
  have : 0 ≤ (1 - bTL k - ∑ l', pPayL inp sv l') / k := div_nonneg (by linarith) hk0.le
  linarith

lemma sum_payFracL (hk : 1 ≤ k) (sv : Fin k → ℝ) : ∑ t, payFracL inp sv t = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ l : Fin k, payFracL inp sv (Fin.castSucc l) = fTL inp sv l := by
    intro l
    unfold payFracL
    rw [dite_eq_left (by simp)]
    rfl
  have h2 : payFracL inp sv (Fin.last k) = bTL k := by
    unfold payFracL
    rw [dite_eq_right (by simp)]
  simp only [h1, h2, fTL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma payFracL_castSucc (sv : Fin k → ℝ) (l : Fin k) :
    payFracL inp sv (Fin.castSucc l) = fTL inp sv l := by
  unfold payFracL; rw [dite_eq_left (by simp)]; rfl

lemma payFracL_last (sv : Fin k → ℝ) : payFracL inp sv (Fin.last k) = bTL k := by
  unfold payFracL; rw [dite_eq_right (by simp)]

lemma mem_payTestsL_tail (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) (r : Fin k) :
    (⟨r, pcs (Fin.last k), bTL k⟩ : OracleDensePrelim.Test k) ∈ payTestsL inp pcs sv :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

lemma mem_payTestsL_grant (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    (⟨inp.clsRep (inp.cls a), pcs (Fin.castSucc l), fTL inp sv l⟩ : OracleDensePrelim.Test k) ∈
      payTestsL inp pcs sv := by
  classical
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
  refine List.mem_map.mpr ⟨inp.clsRep (inp.cls a), ?_, rfl⟩
  rw [Finset.mem_toList]
  exact OracleDenseStockPrelim.rep_mem_readerReps inp hal

lemma payTestsL_ok (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ)
    (hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet)
    (hval : ∀ t, (V (OracleDensePrelim.refBuyer inp)).val (pcs t).toSet = payFracL inp sv t * inp.vW)
    {t : OracleDensePrelim.Test k} (ht : t ∈ payTestsL inp pcs sv) :
    t.slot.toSet ⊆ inp.W_slot.toSet ∧
      (V (OracleDensePrelim.refBuyer inp)).val t.slot.toSet = t.frac * inp.vW := by
  classical
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp h
    exact ⟨hsub _, by rw [hval, payFracL_last]⟩
  · obtain ⟨l, -, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp h'
    exact ⟨hsub _, by rw [hval, payFracL_castSucc]⟩

lemma length_payTestsL (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) :
    (payTestsL inp pcs sv).length = k + ∑ l, (OracleDensePrelim.readerReps inp l).card := by
  classical
  unfold payTestsL
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap,
    Finset.length_toList]
  rw [← Fin.sum_univ_def]

open OracleDensePrelim OracleDensePrelimFull in
/-- **The payment is a continuation.** If the tests pass, the grants and the tail cover the
working slot, every row keeps a positive tail, the batch is guarded and deleted, and the deletion
is a private-price event at the last scale. -/
theorem payL_sem {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv)
    {pcs : Fin (k + 1) → CakeSlot}
    (hpart : IsConsecutiveShellPartition (Nat.succ_le_succ (Nat.zero_le k)) inp.W_slot pcs)
    (hU : (⋃ t, (pcs t).toSet) = inp.W_slot.toSet)
    (hpass : ∀ t ∈ payTestsL inp pcs sv, ¬ TestFails V inp t)
    {tbl : Fin k → Fin k → ℝ}
    (htbl : ∀ p ∈ OracleDenseStockPrelim.auditPairs inp, tbl p.1 p.2 =
      OracleDenseAuditG3.listVal (V (inp.reader p.1)) [pcs (Fin.castSucc p.2)]) :
    (EnclosedLevelOutcome.continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k))
      (payGraphL inp sv) (optMatch inp (normTable inp sv))
      (fun a b => inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b)).Sem C_w V inp := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hM, hsupp, hslack, -, hEG, hEne, hheavy, hwt⟩ := pay_factsL hinp hsv hfit
  set A := normTable inp sv
  set M := optMatch inp A
  set E := payBatchL inp sv
  set grants : Fin k → List CakeSlot := fun l => [pcs (Fin.castSucc l)]
  set tail := pcs (Fin.last k)
  have hδ0 := (δt_pos hk1).le
  have hpd := hpart.pairwise_disjoint
  have htail : ∀ a, |inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet - bTL k| ≤ δt k := by
    intro a
    have h := hpass _ (mem_payTestsL_tail (inp := inp) pcs sv a)
    unfold TestFails at h
    exact not_lt.mp h
  have htail_lo : ∀ a, (bTL k - δt k) * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a tail.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).1
    have : bTL k - δt k ≤ inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet := by linarith
    rwa [le_div_iff₀ hs] at this
  have htail_hi : ∀ a, inp.mval V a tail.toSet ≤ (bTL k + δt k) * inp.mval V a inp.W_slot.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).2
    have : inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet ≤ bTL k + δt k := by linarith
    rwa [div_le_iff₀ hs] at this
  have hscore : ∀ a l, inp.score V grants a l =
      inp.A_mod a l + inp.mval V a (pcs (Fin.castSucc l)).toSet := by
    intro a l
    simp only [EnclosedLevelInput.score, grants, TK.slotListSet_singleton]
  have hT : ∀ a l, (a, l) ∈ inp.G.edges →
      |inp.score V grants a l / inp.mval V a inp.W_slot.toSet -
        (A a l + pPayL inp sv l + (1 - bTL k - ∑ l', pPayL inp sv l') / k)| ≤ 5 * (δt k / 5) := by
    intro a l hal
    have h := pass_le hinp hpass (mem_payTestsL_grant (inp := inp) pcs sv hal)
    rw [hscore, add_div]
    have hA : A a l = inp.A_mod a l / inp.mval V a inp.W_slot.toSet := by
      simp only [A, normTable, hsv]
    rw [hA]
    unfold fTL at h
    have : 5 * (δt k / 5) = δt k := by ring
    rw [this]
    have : inp.A_mod a l / inp.mval V a inp.W_slot.toSet +
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
        (inp.A_mod a l / inp.mval V a inp.W_slot.toSet + pPayL inp sv l +
          (1 - bTL k - ∑ l', pPayL inp sv l') / k) =
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
          (pPayL inp sv l + (1 - bTL k - ∑ l', pPayL inp sv l') / k) := by ring
    rw [this]
    exact h
  have hγ := gamma_margin_le_13 (K := K) hinp.j_le
  have hEM : ∀ a, (a, M a) ∉ E := by
    intro a ha
    have h := hslack _ ha
    have h0 : BipOpenGraph.supportSlack A M (pPayL inp sv) a (M a) = 0 := by
      unfold BipOpenGraph.supportSlack; ring
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have := div_pos (δL_pos hk1) hk0
    simp only at h
    linarith
  have hG'M : (payGraphL inp sv).IsPerfectMatching M := fun a =>
    Finset.mem_sdiff.mpr ⟨hM a, hEM a⟩
  have hnewA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b = inp.score V grants a b := by
    intro a b hab
    rw [htbl (OracleDenseStockPrelim.rep inp a, b)
      ((OracleDenseStockPrelim.mem_auditPairs inp).mpr
        (OracleDenseStockPrelim.rep_mem_readerReps inp hab)),
      OracleDenseStockPrelim.listVal_singleton, OracleDenseStockPrelim.reader_rep hinp, hscore]
    rfl
  refine ⟨?_, fun a => ?_, Finset.sdiff_subset, ?_, hG'M, ?_, fun a => ?_, ?_, ?_⟩
  · refine ⟨fun _ => List.pairwise_singleton _ _, List.pairwise_singleton _ _,
      fun b₁ b₂ hne => ?_, fun b => ?_, ?_⟩
    · simp only [grants, TK.slotListSet_singleton]
      exact hpd (fun h => hne (Fin.castSucc_injective _ h))
    · simp only [grants, tail, TK.slotListSet_singleton]
      exact hpd (Fin.castSucc_lt_last b).ne
    · simp only [grants, tail, TK.slotListSet_singleton]
      rw [← hU]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨b, hb⟩ | hb)
        · exact ⟨_, hb⟩
        · exact ⟨_, hb⟩
      · rintro ⟨t, ht⟩
        rcases Fin.eq_castSucc_or_eq_last t with ⟨b, rfl⟩ | rfl
        · exact Or.inl ⟨b, ht⟩
        · exact Or.inr ht
  · have hs := hinp.mval_pos a
    have hb := two_δt_lt_bTL hk1
    have hδp := δt_pos hk1
    have h1 := htail_lo a
    have h2 : 0 < (bTL k - δt k) * inp.mval V a inp.W_slot.toSet := mul_pos (by linarith) hs
    linarith
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hEG hEne)
  · intro a b hab
    exact hnewA a b (Finset.mem_sdiff.mp hab).1
  · have hs := hinp.mval_pos a
    have hne : ((payGraphL inp sv).neighbors a).Nonempty :=
      ⟨M a, BipOpenGraph.mem_neighbors.mpr (hG'M a)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    rw [hnewA a l hl', hnewA a (M a) (hM a)]
    have h1 := score_sub_le_of_transfer hs (hT a) hsupp hM hl'
    have h2 := pay_shortL hk1 (K := K) (j := inp.j) hinp.j_le
    have h3 := htail_lo a
    have hu : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
      unfold u_cont_tol eps_g_tol tau_0_tol
      have := (inv_N_pow_pos hk1 TK.T_trial).le
      positivity
    have h4 : u_cont_tol TK.T_trial K k inp.j * ((bTL k - δt k) * inp.mval V a inp.W_slot.toSet) ≤
        u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet :=
      mul_le_mul_of_nonneg_left h3 hu
    have h5 : 10 * (δt k / 5) * inp.mval V a inp.W_slot.toSet =
        2 * δt k * inp.mval V a inp.W_slot.toSet := by ring
    rw [h5] at h1
    have h6 : 2 * δt k * inp.mval V a inp.W_slot.toSet ≤
        u_cont_tol TK.T_trial K k inp.j * (bTL k - δt k) * inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right h2 hs.le
    nlinarith
  · intro a b hab hab'
    have hE : (a, b) ∈ E := by
      by_contra hn
      exact hab' (Finset.mem_sdiff.mpr ⟨hab, hn⟩)
    have hs := hinp.mval_pos a
    have hlead := lead_ge_of_transfer hs (hT a) hM hab
    have hsl := hslack _ hE
    have hg := pay_guardL hk1
    have h1 := htail_hi a
    have h5 : 10 * (δt k / 5) = 2 * δt k := by ring
    rw [h5] at hlead
    have hγt : gamma_margin K inp.j * inp.mval V a tail.toSet ≤
        13 * ((bTL k + δt k) * inp.mval V a inp.W_slot.toSet) :=
      mul_le_mul hγ h1 ((V (inp.reader a)).val_nonneg _) (by norm_num)
    have hm : (δL k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet ≤
        (BipOpenGraph.supportSlack A M (pPayL inp sv) a b - 2 * δt k) *
          inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by simp only at hsl; linarith) hs.le
    have hm2 : 13 * ((bTL k + δt k) * inp.mval V a inp.W_slot.toSet) ≤
        (δL k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet := by
      have := mul_le_mul_of_nonneg_right hg hs.le
      nlinarith
    linarith
  · have hcut : levelCutoff K inp.j = dH K := by rw [hj]; exact levelCutoff_last
    refine ⟨_, le_rfl, chain_single Finset.sdiff_subset ?_⟩
    refine OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hEG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt
    rw [hcut]; exact hheavy e he

open OracleDensePrelim in
/-- **The private-price exit at the last scale** returns a valid outcome within
`6 k + 3 |activeEdges|` queries. -/
theorem payTreeL_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv) :
    SpecDep V (fun out q => q ≤ 6 * k + 3 * inp.activeEdges.card ∧ out.Sem C_w V inp)
      (payTreeL inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold payTreeL
  refine (cut_spec V inp (k + 1) _ inp.W_slot (fun t => payFracL inp sv t * inp.vW)
    (fun t => mul_nonneg ?_ hvW0.le) ?_).bind fun pcs q₁ ⟨⟨hpart, hU, hval⟩, hq₁⟩ => ?_
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨l, rfl⟩ | rfl
    · rw [payFracL_castSucc]; exact fTL_nonneg hinp hsv hfit l
    · rw [payFracL_last]; exact (bTL_pos hk1).le
  · rw [← Finset.sum_mul, sum_payFracL (inp := inp) hk1 sv, one_mul]
    exact hinp.vW_eq
  have hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) t
  refine (runTests_spec V inp (payTestsL inp pcs sv)).bind fun res q₂ ⟨hq₂, hres⟩ => ?_
  rw [length_payTestsL (inp := inp) pcs sv] at hq₂
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hs, hv⟩ := payTestsL_ok (inp := inp) pcs sv hsub hval hmem
      refine .pure ⟨by omega, discrepancy_sem hinp hs hv hfail⟩
  | none =>
      have hrd := SpecDep.of_spec (OracleDenseStockPrelim.readGrid_spec V inp.reader
        (fun l => [pcs (Fin.castSucc l)]) (OracleDenseStockPrelim.auditPairs inp))
      refine hrd.map fun tbl q₃ ⟨htbl, hq₃⟩ => ⟨?_, payL_sem hinp hj hsv hfit hpart hU hres htbl⟩
      have hlen : ((OracleDenseStockPrelim.auditPairs inp).map fun p =>
          ([pcs (Fin.castSucc p.2)] : List CakeSlot).length).sum =
          (OracleDenseStockPrelim.auditPairs inp).length := by
        simp
      rw [hlen, OracleDenseStockPrelim.length_auditPairs] at hq₃
      omega

end PaySpecL

/-! ## Part 3: The debit record of one layout (Section F.2 and Appendix D)

On layout `a`, every incoming class marks on the working slot `W_a` the deficit of each open entry
from its row's largest score after the fixed placements: whole copies of `W_a` and one residual
prefix for an individually cut entry (matched entries included), and the row prefix `P_r`, the
title prefix `P_s` and whole copies for a fitted heavy private entry. The reference buyer reads
`W_a` and all the marks. Its model of an entry is minus its value of the debit intervals. -/

/-- What one layout records: the placed readings, the working slot in the rows, the marks, and the
reference buyer's readings of the working slot and the marks. -/
structure DRec (k : ℕ) where
  PV : Fin k → Fin k → ℝ
  wA : Fin k → ℝ
  Pr : Fin k → CakeSlot
  Ps : Fin k → CakeSlot
  Pe : Fin k × Fin k → CakeSlot
  rW : ℝ
  rPr : Fin k → ℝ
  rPs : Fin k → ℝ
  rPe : Fin k × Fin k → ℝ

namespace DRec

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (W : CakeSlot)
  (R : DRec k)

/-- The call's score of title `l` in row `i` after the fixed placements of the layout. -/
def sc (i l : Fin k) : ℝ := inp.A_mod i l + R.PV (rep inp i) l

/-- The common cap of row `i`: its largest open score after the placements. -/
noncomputable def cap (i : Fin k) : ℝ := inp.G.openRowMax (sc inp R) i

/-- Deficit of an individually cut entry. -/
noncomputable def dEx (i l : Fin k) : ℝ := cap inp R i - sc inp R i l

/-- Whole copies of `W_a` in an individually cut entry, clipped at `4`. -/
noncomputable def qEx (i l : Fin k) : ℕ := min 4 ⌊dEx inp R i l / R.wA i⌋₊

/-- Target of the residual prefix of an individually cut entry. -/
noncomputable def tEx (p : Fin k × Fin k) : ℝ :=
  min (dEx inp R p.1 p.2) (4 * R.wA p.1) - (qEx inp R p.1 p.2 : ℝ) * R.wA p.1

/-- Row term `α_i` of the fitted deficit. -/
noncomputable def α (i : Fin k) : ℝ :=
  cap inp R i - ((fitL inp sv (inp.cls i)).u i + (fitL inp sv (inp.cls i)).g) * sv i

/-- Title term `β_l` of the fitted deficit. -/
noncomputable def β (l : Fin k) : ℝ :=
  (fitL inp sv (inp.cls (titleRow inp l))).p l * sv (titleRow inp l) +
    R.PV (rep inp (titleRow inp l)) l

/-- Fitted deficit `α_i - β_l` of a heavy private incidence. -/
noncomputable def dFit (i l : Fin k) : ℝ := α inp sv R i - β inp sv R l

open Classical in
/-- **The debit intervals of an entry**: the five-piece representation of the fitted deficit on a
fitted entry, whole copies plus a residual prefix on every other open entry. -/
noncomputable def debits (i l : Fin k) : List CakeSlot :=
  if (i, l) ∉ inp.G.edges then []
  else if IsFitE inp sv i l then
    if dFit inp sv R i l ≤ 0 then []
    else if 4 * R.wA i ≤ dFit inp sv R i l then List.replicate 4 W
    else wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (α inp sv R i))
      (slotQuot (R.wA i) (β inp sv R l))
  else exactPieces W (R.Pe (i, l)) (qEx inp R i l)

open Classical in
/-- **The reference buyer's value of the debit intervals**, computed from its readings. -/
noncomputable def refDeb (i l : Fin k) : ℝ :=
  if (i, l) ∉ inp.G.edges then 0
  else if IsFitE inp sv i l then
    if dFit inp sv R i l ≤ 0 then 0
    else if 4 * R.wA i ≤ dFit inp sv R i l then 4 * R.rW
    else ((slotQuot (R.wA i) (α inp sv R i) - slotQuot (R.wA i) (β inp sv R l) : ℤ) : ℝ) *
      R.rW + R.rPr i - R.rPs l
  else (qEx inp R i l : ℝ) * R.rW + R.rPe (i, l)

/-- The reference model of layout `a` in `W_a` units: minus the debits. -/
noncomputable def model (i l : Fin k) : ℝ := -(refDeb inp sv R i l / R.rW)

end DRec

section DebTree

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The record before the cuts. -/
def preD (PV : Fin k → Fin k → ℝ) (wA : Fin k → ℝ) (W : CakeSlot) : DRec k :=
  ⟨PV, wA, fun _ => W, fun _ => W, fun _ => W, 0, 0, 0, 0⟩

/-- The queries of the debit marks of one layout with working slot `W`, given the placed readings
`PV`: every row reads `W`, the rows cut the row, title and residual prefixes of `W`, and the
reference buyer reads `W` and every prefix. -/
noncomputable def debTree (sv : Fin k → ℝ) (W : CakeSlot) (PV : Fin k → Fin k → ℝ) :
    RWTree n (DRec k) :=
  (readRows inp.reader (fun _ => W)).bind fun wA =>
  (cutGrid inp.reader W
      (fun i => slotRem (wA i) (DRec.α inp sv (preD PV wA W) i)) (List.finRange k)).bind fun Pr =>
  (cutGrid (fun l => inp.reader (titleRow inp l)) W
      (fun l => slotRem (wA (titleRow inp l)) (DRec.β inp sv (preD PV wA W) l))
      (List.finRange k)).bind fun Ps =>
  (cutGrid (fun p => inp.reader p.1) W (DRec.tEx inp (preD PV wA W)) (exactL inp sv)).bind
    fun Pe =>
  (readRows (fun _ => refR inp) (fun _ => W)).bind fun rWs =>
  (readRows (fun _ => refR inp) Pr).bind fun rPr =>
  (readRows (fun _ => refR inp) Ps).bind fun rPs =>
  (readKeys (fun _ => refR inp) Pe (exactL inp sv)).map fun rPe =>
  ⟨PV, wA, Pr, Ps, Pe, rWs inp.r_ref, rPr, rPs, rPe⟩

/-- What the queries of the debit marks record. -/
structure DRec.Valid (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (W : CakeSlot)
    (fixOf : Fin k → List CakeSlot) (R : DRec k) : Prop where
  PV_eq : ∀ l, ∀ r ∈ OracleDensePrelim.readerReps inp l, R.PV r l = listVal (V (inp.reader r)) (fixOf l)
  wA_eq : ∀ i, R.wA i = (V (inp.reader i)).val W.toSet
  Pr_pre : ∀ i, IsPrefix W (R.Pr i)
  Pr_val : ∀ i, (V (inp.reader i)).val (R.Pr i).toSet = slotRem (R.wA i) (DRec.α inp sv R i)
  Ps_pre : ∀ l, IsPrefix W (R.Ps l)
  Ps_val : ∀ l, (V (inp.reader (titleRow inp l))).val (R.Ps l).toSet =
    slotRem (R.wA (titleRow inp l)) (DRec.β inp sv R l)
  Pe_pre : ∀ p, IsPrefix W (R.Pe p)
  Pe_val : ∀ p ∈ exactL inp sv, (V (inp.reader p.1)).val (R.Pe p).toSet = DRec.tEx inp R p
  rW_eq : R.rW = (V (refR inp)).val W.toSet
  rPr_eq : ∀ i, R.rPr i = (V (refR inp)).val (R.Pr i).toSet
  rPs_eq : ∀ l, R.rPs l = (V (refR inp)).val (R.Ps l).toSet
  rPe_eq : ∀ p ∈ exactL inp sv, R.rPe p = (V (refR inp)).val (R.Pe p).toSet

/-- Budget of the debit marks of one layout. -/
noncomputable def debBudget (sv : Fin k → ℝ) : ℕ :=
  k + (k + (k + ((exactL inp sv).length + (k + (k + (k + (exactL inp sv).length))))))

theorem debTree_spec (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (W : CakeSlot)
    (fixOf : Fin k → List CakeSlot) (PV : Fin k → Fin k → ℝ)
    (hPV : ∀ l, ∀ r ∈ OracleDensePrelim.readerReps inp l,
      PV r l = listVal (V (inp.reader r)) (fixOf l))
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) :
    RWTree.Spec V (fun R => DRec.Valid inp V sv W fixOf R) (debBudget inp sv)
      (debTree inp sv W PV) := by
  unfold debTree debBudget
  refine (readRows_spec V inp.reader (fun _ => W)).bind fun wA hwA => ?_
  have hwpos : ∀ i, 0 < wA i := fun i => by rw [hwA i]; exact hW i
  have hPrS := cutGrid_spec V inp.reader W
    (fun i => slotRem (wA i) (DRec.α inp sv (preD PV wA W) i)) (List.finRange k) fun i _ =>
      ⟨slotRem_nonneg (hwpos i) _, by rw [← hwA i]; exact (slotRem_lt (hwpos i) _).le⟩
  rw [List.length_finRange] at hPrS
  refine hPrS.bind fun Pr ⟨hPr, hPrv⟩ => ?_
  have hPsS := cutGrid_spec V (fun l => inp.reader (titleRow inp l)) W
    (fun l => slotRem (wA (titleRow inp l)) (DRec.β inp sv (preD PV wA W) l))
    (List.finRange k) fun l _ =>
      ⟨slotRem_nonneg (hwpos _) _, by rw [← hwA _]; exact (slotRem_lt (hwpos _) _).le⟩
  rw [List.length_finRange] at hPsS
  refine hPsS.bind fun Ps ⟨hPs, hPsv⟩ => ?_
  have hPeS := cutGrid_spec V (fun p => inp.reader p.1) W (DRec.tEx inp (preD PV wA W))
    (exactL inp sv) fun p hp => by
      have hp' := (mem_exactL inp).mp hp
      have hD : 0 ≤ DRec.dEx inp (preD PV wA W) p.1 p.2 := by
        unfold DRec.dEx DRec.cap
        linarith [BipOpenGraph.le_openRowMax (DRec.sc inp (preD PV wA W)) hp'.1]
      set D := DRec.dEx inp (preD PV wA W) p.1 p.2 with hDdef
      set w := wA p.1
      have hw := hwpos p.1
      have hq : DRec.qEx inp (preD PV wA W) p.1 p.2 = min 4 ⌊D / w⌋₊ := rfl
      have ht : DRec.tEx inp (preD PV wA W) p =
          min D (4 * w) - (DRec.qEx inp (preD PV wA W) p.1 p.2 : ℝ) * w := rfl
      refine ⟨?_, ?_⟩
      · rw [ht, hq]
        rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
        · rw [min_eq_left h4]
          have h4' : (4 : ℝ) ≤ D / w := by
            have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
            exact_mod_cast this
          have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
          rw [min_eq_right this]; push_cast; linarith
        · rw [min_eq_right h4]
          have hfl : (⌊D / w⌋₊ : ℝ) * w ≤ D := by
            have := Nat.floor_le (div_nonneg hD hw.le)
            rwa [le_div_iff₀ hw] at this
          have hfl4 : (⌊D / w⌋₊ : ℝ) ≤ 4 := by exact_mod_cast h4
          rcases le_total D (4 * w) with hD4 | hD4
          · rw [min_eq_left hD4]; linarith
          · rw [min_eq_right hD4]; nlinarith
      · rw [← hwA p.1]
        rw [ht, hq]
        rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
        · rw [min_eq_left h4]
          have h4' : (4 : ℝ) ≤ D / w := by
            have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
            exact_mod_cast this
          have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
          rw [min_eq_right this]; push_cast; linarith
        · rw [min_eq_right h4]
          have hlt : D / w < (⌊D / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt' : D < ((⌊D / w⌋₊ : ℝ) + 1) * w := by rwa [div_lt_iff₀ hw] at hlt
          have := min_le_left D (4 * w)
          nlinarith
  refine hPeS.bind fun Pe ⟨hPe, hPev⟩ => ?_
  refine (readRows_spec V (fun _ => refR inp) (fun _ => W)).bind fun rWs hrW => ?_
  refine (readRows_spec V (fun _ => refR inp) Pr).bind fun rPr hrPr => ?_
  refine (readRows_spec V (fun _ => refR inp) Ps).bind fun rPs hrPs => ?_
  refine (readKeys_spec V (fun _ => refR inp) Pe (exactL inp sv)).map fun rPe hrPe => ?_
  exact
    { PV_eq := hPV
      wA_eq := hwA
      Pr_pre := hPr
      Pr_val := fun i => hPrv i (List.mem_finRange i)
      Ps_pre := hPs
      Ps_val := fun l => hPsv l (List.mem_finRange l)
      Pe_pre := hPe
      Pe_val := hPev
      rW_eq := hrW inp.r_ref
      rPr_eq := hrPr
      rPs_eq := hrPs
      rPe_eq := hrPe }

end DebTree

/-! ## Part 4: The debit intervals convert the table -/

section DebFacts

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {W : CakeSlot} {fixOf : Fin k → List CakeSlot} {R : DRec k}

/-- The recorded score is the call's score after the fixed placements. -/
lemma DRec.sc_eq (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hpw : ∀ l, (fixOf l).Pairwise fun S T => Disjoint S.toSet T.toSet) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l = inp.score V fixOf i l := by
  unfold DRec.sc EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [hR.PV_eq l _ (rep_mem_readerReps inp hil), reader_rep hinp, val_slotListSet_of_pw _ (hpw l)]
  rfl

lemma DRec.sc_le_cap (R : DRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l ≤ DRec.cap inp R i :=
  BipOpenGraph.le_openRowMax _ h

lemma DRec.dEx_nonneg (R : DRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    0 ≤ DRec.dEx inp R i l := by
  unfold DRec.dEx; linarith [DRec.sc_le_cap (inp := inp) R h]

lemma DRec.wA_pos (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i : Fin k) : 0 < R.wA i := by
  rw [hR.wA_eq]; exact hW i

/-- The whole copies and the residual of an individually cut entry. -/
lemma DRec.tEx_bounds (R : DRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges)
    (hw : 0 < R.wA i) :
    0 ≤ DRec.tEx inp R (i, l) ∧ DRec.tEx inp R (i, l) < R.wA i ∧
      (DRec.qEx inp R i l : ℝ) * R.wA i + DRec.tEx inp R (i, l) =
        min (DRec.dEx inp R i l) (4 * R.wA i) ∧
      DRec.qEx inp R i l ≤ 4 := by
  have hD := DRec.dEx_nonneg (inp := inp) R h
  set D := DRec.dEx inp R i l with hDdef
  set w := R.wA i
  have hq : DRec.qEx inp R i l = min 4 ⌊D / w⌋₊ := rfl
  have ht : DRec.tEx inp R (i, l) = min D (4 * w) - (DRec.qEx inp R i l : ℝ) * w := rfl
  refine ⟨?_, ?_, by rw [ht]; ring, by rw [hq]; exact min_le_left _ _⟩
  · rw [ht, hq]
    rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
    · rw [min_eq_left h4]
      have h4' : (4 : ℝ) ≤ D / w := by
        have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
        exact_mod_cast this
      have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
      rw [min_eq_right this]; push_cast; linarith
    · rw [min_eq_right h4]
      have hfl : (⌊D / w⌋₊ : ℝ) * w ≤ D := by
        have := Nat.floor_le (div_nonneg hD hw.le)
        rwa [le_div_iff₀ hw] at this
      have hfl4 : (⌊D / w⌋₊ : ℝ) ≤ 4 := by exact_mod_cast h4
      rcases le_total D (4 * w) with hD4 | hD4
      · rw [min_eq_left hD4]; linarith
      · rw [min_eq_right hD4]; nlinarith
  · rw [ht, hq]
    rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
    · rw [min_eq_left h4]
      have h4' : (4 : ℝ) ≤ D / w := by
        have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
        exact_mod_cast this
      have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
      rw [min_eq_right this]; push_cast; linarith
    · rw [min_eq_right h4]
      have hlt : D / w < (⌊D / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt' : D < ((⌊D / w⌋₊ : ℝ) + 1) * w := by rwa [div_lt_iff₀ hw] at hlt
      have := min_le_left D (4 * w)
      nlinarith

/-- If the deficit reaches `4 w`, the whole-copy count is `4`. -/
lemma DRec.qEx_eq_four (R : DRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges)
    (hw : 0 < R.wA i) (h4 : 4 * R.wA i ≤ DRec.dEx inp R i l) : DRec.qEx inp R i l = 4 := by
  have hD := DRec.dEx_nonneg (inp := inp) R h
  have hq : DRec.qEx inp R i l = min 4 ⌊DRec.dEx inp R i l / R.wA i⌋₊ := rfl
  rw [hq]
  refine min_eq_left ?_
  rw [Nat.le_floor_iff (div_nonneg hD hw.le)]
  rw [le_div_iff₀ hw]
  push_cast; linarith

/-- A fitted incidence and the matched reader of its title lie in one class. -/
lemma cls_titleRow_of_fitE (hinp : inp.Valid j₀ V) {i l : Fin k}
    (h : IsFitE inp sv i l) : inp.cls (titleRow inp l) = inp.cls i := by
  have h1 := (Finset.mem_sdiff.mp h).1
  rw [BipOpenGraph.mem_heavyPrivateEdges] at h1
  have hr := h1.2.2.1 (BipOpenGraph.mem_readers.mpr (titleRow_edge hinp l))
  simpa [clsSet] using hr

lemma fitE_edge {i l : Fin k} (h : IsFitE inp sv i l) : (i, l) ∈ inp.G.edges := by
  have h1 := (Finset.mem_sdiff.mp h).1
  rw [BipOpenGraph.mem_heavyPrivateEdges] at h1
  exact h1.1

/-- The fit of a class bounds the normalized old score of a fitted incidence. -/
lemma fitE_bound {i l : Fin k} (h : IsFitE inp sv i l) :
    |OracleDensePrelim.normTable inp sv i l - (fitL inp sv (inp.cls i)).u i -
        (fitL inp sv (inp.cls i)).p l| ≤ (fitL inp sv (inp.cls i)).g :=
  (fitL inp sv (inp.cls i)).abs_sub_le_g (e := (i, l)) h

/-- On a fitted incidence, `α_i - β_l` is the cap minus the fitted score. -/
lemma DRec.fitted_bounds (hinp : inp.Valid j₀ V) (R : DRec k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i l : Fin k}
    (h : IsFitE inp sv i l) :
    DRec.cap inp R i - bErr inp sv i ≤ DRec.sc inp R i l + DRec.dFit inp sv R i l ∧
      DRec.sc inp R i l + DRec.dFit inp sv R i l ≤ DRec.cap inp R i := by
  have hc := cls_titleRow_of_fitE hinp h
  have hs : 0 < sv i := by rw [hsv]; exact hinp.mval_pos i
  have hsvt : sv (titleRow inp l) = sv i := by
    rw [hsv, hsv]
    simp only [EnclosedLevelInput.mval, reader_eq_of_cls hc]
  have hfit := abs_le.mp (fitE_bound h)
  set f := fitL inp sv (inp.cls i)
  have hb : f.b = 2 * f.g := rfl
  have hβ : DRec.β inp sv R l = f.p l * sv i + R.PV (rep inp i) l := by
    unfold DRec.β
    rw [hc, hsvt, rep_eq_of_cls hc]
  have hA : OracleDensePrelim.normTable inp sv i l * sv i = inp.A_mod i l := by
    unfold OracleDensePrelim.normTable; field_simp
  have h1 : (f.u i + f.p l - f.g) * sv i ≤ inp.A_mod i l := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.1]) hs.le
  have h2 : inp.A_mod i l ≤ (f.u i + f.p l + f.g) * sv i := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.2]) hs.le
  unfold DRec.dFit DRec.α bErr
  rw [hβ]
  unfold DRec.sc
  constructor <;> nlinarith

/-- The value of the pieces of a fitted incidence in a measure `v`. -/
lemma DRec.listVal_fitted (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFitE inp sv i l) (hpos : 0 < DRec.dFit inp sv R i l)
    (hlt : DRec.dFit inp sv R i l < 4 * R.wA i) (v : CakeValuation) :
    listVal v (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (DRec.α inp sv R i))
        (slotQuot (R.wA i) (DRec.β inp sv R l))) =
      (((slotQuot (R.wA i) (DRec.α inp sv R i) - slotQuot (R.wA i) (DRec.β inp sv R l) : ℤ) :
        ℝ)) * v.val W.toSet + v.val (R.Pr i).toSet - v.val (R.Ps l).toSet := by
  have hw := DRec.wA_pos hR hW i
  have hc := cls_titleRow_of_fitE hinp h
  obtain ⟨h0, -⟩ := slotQuot_sub_bounds hw hpos hlt
  refine listVal_wsp v (hR.Pr_pre i) (hR.Ps_pre l) (by omega) fun hle => ?_
  have heq : slotQuot (R.wA i) (DRec.α inp sv R i) - slotQuot (R.wA i) (DRec.β inp sv R l) = 0 := by
    omega
  have hgt := slotRem_gt_of_slotQuot_sub_eq_zero hpos heq
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  have hvs : (V (inp.reader i)).val (R.Ps l).toSet < (V (inp.reader i)).val (R.Pr i).toSet := by
    rw [hR.Pr_val i, ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
    exact hgt
  exact (hR.Ps_pre l).rightEnd_le_of_val_lt _ (hR.Pr_pre i) hvs

/-- In the row's own reader, the pieces of a fitted incidence are worth `α_i - β_l`. -/
lemma DRec.listVal_fitted_self (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFitE inp sv i l) (hpos : 0 < DRec.dFit inp sv R i l)
    (hlt : DRec.dFit inp sv R i l < 4 * R.wA i) :
    listVal (V (inp.reader i)) (wsp W (R.Pr i) (R.Ps l)
        (slotQuot (R.wA i) (DRec.α inp sv R i)) (slotQuot (R.wA i) (DRec.β inp sv R l))) =
      DRec.dFit inp sv R i l := by
  have hc := cls_titleRow_of_fitE hinp h
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  rw [DRec.listVal_fitted hinp hR hW h hpos hlt, ← hR.wA_eq, hR.Pr_val i,
    ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
  have := modeledDeficitVal_exact (R.wA i) (DRec.α inp sv R i) (DRec.β inp sv R l)
  unfold modeledDeficitVal at this
  unfold DRec.dFit
  linarith

section Cases

variable (inp sv W R)

lemma DRec.debits_not_edge {i l : Fin k} (h1 : (i, l) ∉ inp.G.edges) :
    DRec.debits inp sv W R i l = [] := by
  unfold DRec.debits; rw [ite_eq_left h1]

lemma DRec.debits_fit_nonpos {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : DRec.dFit inp sv R i l ≤ 0) : DRec.debits inp sv W R i l = [] := by
  classical
  unfold DRec.debits; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_left h3]

lemma DRec.debits_fit_big {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : ¬ DRec.dFit inp sv R i l ≤ 0) (h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l) :
    DRec.debits inp sv W R i l = List.replicate 4 W := by
  classical
  unfold DRec.debits; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]

lemma DRec.debits_fit_mid {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : ¬ DRec.dFit inp sv R i l ≤ 0) (h4 : ¬ 4 * R.wA i ≤ DRec.dFit inp sv R i l) :
    DRec.debits inp sv W R i l = wsp W (R.Pr i) (R.Ps l)
      (slotQuot (R.wA i) (DRec.α inp sv R i)) (slotQuot (R.wA i) (DRec.β inp sv R l)) := by
  classical
  unfold DRec.debits; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_right h3, ite_eq_right h4]

lemma DRec.debits_exact {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : ¬ IsFitE inp sv i l) :
    DRec.debits inp sv W R i l = exactPieces W (R.Pe (i, l)) (DRec.qEx inp R i l) := by
  classical
  unfold DRec.debits; rw [ite_eq_right (not_not.mpr h1), ite_eq_right h2]

lemma DRec.refDeb_not_edge {i l : Fin k} (h1 : (i, l) ∉ inp.G.edges) :
    DRec.refDeb inp sv R i l = 0 := by
  unfold DRec.refDeb; rw [ite_eq_left h1]

lemma DRec.refDeb_fit_nonpos {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : DRec.dFit inp sv R i l ≤ 0) : DRec.refDeb inp sv R i l = 0 := by
  classical
  unfold DRec.refDeb; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_left h3]

lemma DRec.refDeb_fit_big {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : ¬ DRec.dFit inp sv R i l ≤ 0) (h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l) :
    DRec.refDeb inp sv R i l = 4 * R.rW := by
  classical
  unfold DRec.refDeb; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]

lemma DRec.refDeb_fit_mid {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : IsFitE inp sv i l)
    (h3 : ¬ DRec.dFit inp sv R i l ≤ 0) (h4 : ¬ 4 * R.wA i ≤ DRec.dFit inp sv R i l) :
    DRec.refDeb inp sv R i l =
      ((slotQuot (R.wA i) (DRec.α inp sv R i) - slotQuot (R.wA i) (DRec.β inp sv R l) : ℤ) : ℝ) *
        R.rW + R.rPr i - R.rPs l := by
  classical
  unfold DRec.refDeb; rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, ite_eq_right h3, ite_eq_right h4]

lemma DRec.refDeb_exact {i l : Fin k} (h1 : (i, l) ∈ inp.G.edges) (h2 : ¬ IsFitE inp sv i l) :
    DRec.refDeb inp sv R i l = (DRec.qEx inp R i l : ℝ) * R.rW + R.rPe (i, l) := by
  classical
  unfold DRec.refDeb; rw [ite_eq_right (not_not.mpr h1), ite_eq_right h2]

end Cases

/-- The debit intervals of an entry are at most five sub-slots of `W_a`. -/
lemma DRec.debits_length (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    (DRec.debits inp sv W R i l).length ≤ 5 := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · rw [DRec.debits_exact inp sv W R h1 h2, exactPieces_length]
    have : DRec.qEx inp R i l ≤ 4 := min_le_left _ _
    omega
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3]; simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4]; simp
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4]
  have hw := DRec.wA_pos hR hW i
  obtain ⟨-, h4'⟩ := slotQuot_sub_bounds hw (lt_of_not_ge h3) (lt_of_not_ge h4)
  exact wsp_length_le h4'

lemma DRec.debits_sub (hR : DRec.Valid inp V sv W fixOf R) (i l : Fin k) :
    ∀ S ∈ DRec.debits inp sv W R i l, S.toSet ⊆ W.toSet := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · rw [DRec.debits_exact inp sv W R h1 h2]; exact exactPieces_sub (hR.Pe_pre _) _
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3]; simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4]
    intro S hS
    rw [List.mem_replicate] at hS
    rw [hS.2]
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4]
  exact wsp_sub (hR.Pr_pre i)

/-- **The reference model.** The reference buyer's value of the debit intervals is computed from
its readings. -/
lemma DRec.refDeb_eq (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    DRec.refDeb inp sv R i l = listVal (V (refR inp)) (DRec.debits inp sv W R i l) := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1, DRec.refDeb_not_edge inp sv R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨h1, h2⟩
    rw [DRec.debits_exact inp sv W R h1 h2, DRec.refDeb_exact inp sv R h1 h2,
      listVal_exactPieces, hR.rW_eq, hR.rPe_eq _ hex]
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3, DRec.refDeb_fit_nonpos inp sv R h1 h2 h3]
    simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4, DRec.refDeb_fit_big inp sv R h1 h2 h3 h4,
      listVal_replicate, hR.rW_eq]
    push_cast; ring
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4, DRec.refDeb_fit_mid inp sv R h1 h2 h3 h4,
    DRec.listVal_fitted hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4), hR.rW_eq,
    hR.rPr_eq, hR.rPs_eq]

/-- **Row table.** The call's score plus the debit intervals is at most the cap, and when the
entry is not clipped it is at least the cap minus the old-price error `b_i`. -/
lemma DRec.parent_table (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l + listVal (V (inp.reader i)) (DRec.debits inp sv W R i l) ≤
        DRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (DRec.debits inp sv W R i l) <
          4 * (V (inp.reader i)).val W.toSet →
        DRec.cap inp R i - bErr inp sv i ≤
          DRec.sc inp R i l + listVal (V (inp.reader i)) (DRec.debits inp sv W R i l)) := by
  have hle := DRec.sc_le_cap (inp := inp) R hil
  have hw := DRec.wA_pos hR hW i
  have hb0 := bErr_nonneg inp hinp hsv i
  rw [← hR.wA_eq]
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨hil, h2⟩
    obtain ⟨-, -, hsum, -⟩ := DRec.tEx_bounds (inp := inp) R hil hw
    rw [DRec.debits_exact inp sv W R hil h2, listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex,
      hsum]
    have hD : DRec.sc inp R i l + DRec.dEx inp R i l = DRec.cap inp R i := by
      unfold DRec.dEx; ring
    refine ⟨by linarith [min_le_left (DRec.dEx inp R i l) (4 * R.wA i)], fun hlt => ?_⟩
    have : min (DRec.dEx inp R i l) (4 * R.wA i) = DRec.dEx inp R i l := by
      rcases le_total (DRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith
  obtain ⟨hlo, hhi⟩ := DRec.fitted_bounds hinp R hsv h2
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R hil h2 h3]
    refine ⟨by simpa using hle, fun _ => ?_⟩
    simp only [listVal_nil, add_zero]
    linarith
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R hil h2 h3 h4, listVal_replicate, ← hR.wA_eq]
    refine ⟨by push_cast; linarith, fun hlt => ?_⟩
    push_cast at hlt; linarith
  rw [DRec.debits_fit_mid inp sv W R hil h2 h3 h4,
    DRec.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
  exact ⟨hhi, fun _ => hlo⟩

/-- **A clipped entry holds four whole copies of `W_a`**: if the row's value of the debit
intervals reaches `4 σ_i(W_a)`, the reference values them at least `4 v_r(W_a)`. -/
lemma DRec.clipped_ref (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges)
    (hclip : 4 * (V (inp.reader i)).val W.toSet ≤
      listVal (V (inp.reader i)) (DRec.debits inp sv W R i l)) :
    4 * (V (refR inp)).val W.toSet ≤ listVal (V (refR inp)) (DRec.debits inp sv W R i l) := by
  have hw := DRec.wA_pos hR hW i
  rw [← hR.wA_eq] at hclip
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨hil, h2⟩
    obtain ⟨-, -, hsum, -⟩ := DRec.tEx_bounds (inp := inp) R hil hw
    rw [DRec.debits_exact inp sv W R hil h2] at hclip ⊢
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum] at hclip
    have h4' : 4 * R.wA i ≤ DRec.dEx inp R i l := by
      by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at hclip
      linarith
    rw [listVal_exactPieces, DRec.qEx_eq_four (inp := inp) R hil hw h4']
    have := (V (refR inp)).val_nonneg (R.Pe (i, l)).toSet
    push_cast; linarith
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R hil h2 h3] at hclip
    simp only [listVal_nil] at hclip; linarith
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R hil h2 h3 h4, listVal_replicate]; push_cast; linarith
  rw [DRec.debits_fit_mid inp sv W R hil h2 h3 h4,
    DRec.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)] at hclip
  exact absurd hclip (not_le.mpr (lt_of_not_ge h4))

end DebFacts

/-! ## Part 5: The reference model, its matching and the working-slot grants

The reference buyer knows its model `model R i l = -refDeb R i l / v_r(W_a)` of layout `a`
numerically. It takes an optimal matching `Mopt R` of the model with its least supporting
subsidies `psub R`, and cuts `W_a` into consecutive grants of reference value
`(psub l + (1 - Σ psub) / k) v_r(W_a)`. In its measure the matching is then an exact favorite.
Section F.2's entrance bound makes the subsidies small: if every row's debit at the base matching
`M*` is small in the reference measure, `Σ psub ≤ k² τ`. -/

section Model

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (R : DRec k)

/-- The optimal matching of the reference model. -/
noncomputable def Mopt : Fin k ≃ Fin k := OracleDensePrelim.optMatch inp (DRec.model inp sv R)

/-- The least supporting subsidies of `Mopt` in the reference model. -/
noncomputable def psub : Fin k → ℝ := inp.G.minSubsidy (DRec.model inp sv R) (Mopt inp sv R)

/-- The reference fraction of title `l`'s grant of `W_a`. -/
noncomputable def wFrac (l : Fin k) : ℝ := psub inp sv R l + (1 - ∑ t, psub inp sv R t) / k

/-- The model passes the check of Section F.2: the subsidies total at most `1/4`, and no matched
debit holds four whole copies of the working slot in the reference measure. -/
def ModelOK : Prop :=
  ∑ l, psub inp sv R l ≤ 1 / 4 ∧ ∀ i, DRec.refDeb inp sv R i (Mopt inp sv R i) < 4 * R.rW

lemma sum_wFrac (hk : 1 ≤ k) : ∑ l, wFrac inp sv R l = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold wFrac
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Model

section ModelFacts

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {W : CakeSlot} {fixOf : Fin k → List CakeSlot} {R : DRec k}

lemma Mopt_spec (hinp : inp.Valid j₀ V) :
    inp.G.IsPerfectMatching (Mopt inp sv R) ∧
      inp.G.IsSupportingSubsidy (DRec.model inp sv R) (Mopt inp sv R) (psub inp sv R) := by
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp (DRec.model inp sv R)
  exact ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem,
    inp.G.isSupportingSubsidy_minSubsidy hMne _ hMmem hopt⟩

lemma psub_nonneg (l : Fin k) : 0 ≤ psub inp sv R l :=
  inp.G.minSubsidy_nonneg _ _ l

lemma wFrac_nonneg (hk : 1 ≤ k) (hOK : ModelOK inp sv R) (l : Fin k) : 0 ≤ wFrac inp sv R l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold wFrac
  have := psub_nonneg (inp := inp) (sv := sv) (R := R) l
  have : 0 ≤ (1 - ∑ t, psub inp sv R t) / k := div_nonneg (by linarith [hOK.1]) hk0.le
  linarith

/-- The reference value of the debits is nonnegative. -/
lemma refDeb_nonneg (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    0 ≤ DRec.refDeb inp sv R i l := by
  rw [DRec.refDeb_eq hinp hR hW]; exact OracleDenseAuditG3.listVal_nonneg _ _

/-- **The reference favorite.** With grants of reference value `wFrac l · v_r(W_a)`, the matching
`Mopt` is an exact favorite of the reference model. -/
lemma ref_favorite (hinp : inp.Valid j₀ V) (hrW : 0 < R.rW) {i t : Fin k}
    (hit : (i, t) ∈ inp.G.edges) :
    -DRec.refDeb inp sv R i t + wFrac inp sv R t * R.rW ≤
      -DRec.refDeb inp sv R i (Mopt inp sv R i) + wFrac inp sv R (Mopt inp sv R i) * R.rW := by
  have h := (Mopt_spec (sv := sv) (R := R) hinp).2.2 i t hit
  unfold DRec.model at h
  have h' : (-(DRec.refDeb inp sv R i t / R.rW) + psub inp sv R t) * R.rW ≤
      (-(DRec.refDeb inp sv R i (Mopt inp sv R i) / R.rW) + psub inp sv R (Mopt inp sv R i)) * R.rW :=
    mul_le_mul_of_nonneg_right h hrW.le
  unfold wFrac
  have e1 : (-(DRec.refDeb inp sv R i t / R.rW) + psub inp sv R t) * R.rW =
      -DRec.refDeb inp sv R i t + psub inp sv R t * R.rW := by field_simp
  have e2 : (-(DRec.refDeb inp sv R i (Mopt inp sv R i) / R.rW) +
      psub inp sv R (Mopt inp sv R i)) * R.rW =
      -DRec.refDeb inp sv R i (Mopt inp sv R i) + psub inp sv R (Mopt inp sv R i) * R.rW := by
    field_simp
  rw [e1, e2] at h'
  nlinarith

/-- **Section F.2's subsidy bound.** If a perfect matching `M'` has every row's debit at most
`τ v_r(W_a)` in the reference measure, the subsidies total at most `k² τ`, and every matched debit
of `Mopt` is at most `(k + 1) τ v_r(W_a)`. -/
lemma model_small (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (hrW : 0 < R.rW)
    {M' : Fin k ≃ Fin k} (hM' : inp.G.IsPerfectMatching M') {τ : ℝ}
    (hτ : ∀ i, DRec.refDeb inp sv R i (M' i) ≤ τ * R.rW) :
    ∑ l, psub inp sv R l ≤ (k : ℝ) ^ 2 * τ ∧
      ∀ i, DRec.refDeb inp sv R i (Mopt inp sv R i) ≤ ((k : ℝ) + 1) * τ * R.rW := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp (DRec.model inp sv R)
  have hM'mem : M' ∈ inp.G.perfectMatchings := BipOpenGraph.mem_perfectMatchings.mpr hM'
  set T := DRec.model inp sv R
  have hTle : ∀ i l, T i l ≤ 0 := fun i l => by
    unfold T DRec.model
    have := refDeb_nonneg hinp hR hW i l
    have : 0 ≤ DRec.refDeb inp sv R i l / R.rW := div_nonneg this hrW.le
    linarith
  have hTM' : ∀ i, -T i (M' i) ≤ τ := fun i => by
    unfold T DRec.model
    rw [neg_neg, div_le_iff₀ hrW]; exact hτ i
  have hshort : ∀ i, inp.G.rowShortfall T M' i ≤ τ := by
    intro i
    have hne : (inp.G.neighbors i).Nonempty := ⟨M' i, BipOpenGraph.mem_neighbors.mpr (hM' i)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l _ => ?_
    linarith [hTle i l, hTM' i]
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  refine ⟨?_, fun i => ?_⟩
  · have h := inp.G.sum_minSubsidy_le_sq_mul hMne T hM'mem hMmem hopt hshort
    rw [hcard] at h
    exact h
  · have hsc : BipOpenGraph.matchingScore T M' ≤ BipOpenGraph.matchingScore T (Mopt inp sv R) := by
      rw [show Mopt inp sv R = OracleDensePrelim.optMatch inp T from rfl, hopt]
      exact inp.G.matchingScore_le_maxMatchingScore hMne T hM'mem
    have h : T i (M' i) - T i (Mopt inp sv R i) ≤ ∑ u, inp.G.rowShortfall T M' u :=
      inp.G.rematch_loss_le_sum_rowShortfall_of_le T hM'mem hMmem hsc i
    have hsum : ∑ u, inp.G.rowShortfall T M' u ≤ k * τ := by
      have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hshort u
      simpa using this
    have h1 : -T i (Mopt inp sv R i) ≤ ((k : ℝ) + 1) * τ := by linarith [hTM' i]
    unfold T DRec.model at h1
    rw [neg_neg, div_le_iff₀ hrW] at h1
    exact h1

/-- **The signed comparison of a row** (Section F.5, transfer lists). With the working-slot grants
`g` of reference values `wFrac l · v_r(W_a)` and an unclipped matched debit, the open gap of row
`i` against title `t`, beyond the old-price error `b_i`, is the difference in the row's measure
of two lists of sub-slots of `W_a`, which the reference values in the opposite order. -/
lemma lists_compare (hinp : inp.Valid j₀ V) (hR : DRec.Valid inp V sv W fixOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hrW : 0 < R.rW)
    {g : Fin k → CakeSlot} (hg : ∀ l, (V (refR inp)).val (g l).toSet = wFrac inp sv R l * R.rW)
    {i t : Fin k} (hit : (i, t) ∈ inp.G.edges)
    (hunc : DRec.refDeb inp sv R i (Mopt inp sv R i) < 4 * R.rW) :
    (DRec.sc inp R i t + (V (inp.reader i)).val (g t).toSet) -
        (DRec.sc inp R i (Mopt inp sv R i) + (V (inp.reader i)).val (g (Mopt inp sv R i)).toSet) ≤
      bErr inp sv i +
        (listVal (V (inp.reader i)) (DRec.debits inp sv W R i (Mopt inp sv R i) ++ [g t]) -
          listVal (V (inp.reader i)) (DRec.debits inp sv W R i t ++ [g (Mopt inp sv R i)])) ∧
    listVal (V (refR inp)) (DRec.debits inp sv W R i (Mopt inp sv R i) ++ [g t]) ≤
      listVal (V (refR inp)) (DRec.debits inp sv W R i t ++ [g (Mopt inp sv R i)]) := by
  set M := Mopt inp sv R
  have hM := (Mopt_spec (sv := sv) (R := R) hinp).1 i
  have hfav := ref_favorite (sv := sv) hinp hrW hit
  have hrt := DRec.refDeb_eq hinp hR hW i t
  have hrM := DRec.refDeb_eq hinp hR hW i (M i)
  -- the matched debit is not clipped
  have hunc' : listVal (V (inp.reader i)) (DRec.debits inp sv W R i (M i)) <
      4 * (V (inp.reader i)).val W.toSet := by
    by_contra hc
    push Not at hc
    have := DRec.clipped_ref hinp hR hW hM hc
    rw [← hrM, ← hR.rW_eq] at this
    linarith
  obtain ⟨ht1, -⟩ := DRec.parent_table hinp hR hW hsv hit
  obtain ⟨-, hM2⟩ := DRec.parent_table hinp hR hW hsv hM
  have hM2' := hM2 hunc'
  refine ⟨?_, ?_⟩
  · rw [OracleDenseAuditG3.listVal_append, OracleDenseAuditG3.listVal_append,
      OracleDenseStockPrelim.listVal_singleton, OracleDenseStockPrelim.listVal_singleton]
    linarith
  · rw [OracleDenseAuditG3.listVal_append, OracleDenseAuditG3.listVal_append,
      OracleDenseStockPrelim.listVal_singleton, OracleDenseStockPrelim.listVal_singleton, ← hrt, ← hrM,
      hg, hg]
    linarith

end ModelFacts

/-! ## Part 6: Extracting a signed witness (Lemma A.4)

Two lists of sub-slots of the working slot `W_a`, valued in the opposite order by the reference
buyer and by a row, give two slots `X ⊆ W_a` and `Y ⊆ spare_a` of equal reference value whose
values in the row differ by a fixed fraction of the row's excess (`intervalListTest` and
`separateSameHostPair` on the unit chart). -/

section Witness

open OracleLastFineLayout

variable {n : ℕ}

/-- Read the whole cake in a buyer's measure (the recorded value of the unit chart). -/
noncomputable def readCake (b : Fin n) : RWTree n ℝ := .eval b 0 1 .pure

/-- **The witness extraction.** Align the two lists inside `Wa` in the measures of `μb` and `vb`,
then separate the pair onto `Wa` and the spare. -/
noncomputable def auditE (μb vb : Fin n) (_Wa spare : CakeSlot) (Lr Rr : List CakeSlot) :
    RWTree n (CakeSlot × CakeSlot) :=
  (readCake μb).bind fun wμ =>
  (readCake vb).bind fun wv =>
  (intervalListTest Chart.cake μb vb [wμ] [wv]
      (Lr.map OracleLastStep2c.slotSeg) (Rr.map OracleLastStep2c.slotSeg)).bind fun LR =>
    (separateSameHostPair Chart.cake μb vb [wμ] [wv] LR.1 LR.2
        (OracleLastStep2c.slotSeg spare)).map fun LR' =>
      (segSlot LR'.1, segSlot LR'.2)

lemma pure_bind' {α β : Type} (x : α) (f : α → RWTree n β) : (RWTree.pure x).bind f = f x := rfl

/-- Cost of `auditE`. -/
def auditECost (t : ℕ) : ℕ := 9 * t + 22

lemma readCake_vals (V : Fin n → CakeValuation) (b : Fin n) :
    [(V b).val (Set.Icc 0 1)] = Chart.cake.segs.map (fun s => (V b).val (Set.Icc s.a s.b)) := by
  simp [Chart.cake, ChartSeg.fullCake]

theorem auditE_spec (V : Fin n → CakeValuation) (μb vb : Fin n) (Wa spare : CakeSlot)
    (hdisj : Disjoint Wa.toSet spare.toSet)
    (hfit : (V μb).val Wa.toSet / 2 ≤ (V μb).val spare.toSet)
    (Lr Rr : List CakeSlot)
    (hL : ∀ S ∈ Lr, S.toSet ⊆ Wa.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ Wa.toSet)
    (hμ : (Rr.map fun S => (V μb).val S.toSet).sum ≤ (Lr.map fun S => (V μb).val S.toSet).sum)
    (hv : (Lr.map fun S => (V vb).val S.toSet).sum < (Rr.map fun S => (V vb).val S.toSet).sum) :
    RWTree.Spec V (fun XY => XY.1.toSet ⊆ Wa.toSet ∧ XY.2.toSet ⊆ spare.toSet ∧
        (V μb).val XY.1.toSet = (V μb).val XY.2.toSet ∧
        ((Rr.map fun S => (V vb).val S.toSet).sum - (Lr.map fun S => (V vb).val S.toSet).sum) /
            (2 * (6 * ((Lr.length + Rr.length : ℕ) : ℝ) + 4)) ≤
          |(V vb).val XY.1.toSet - (V vb).val XY.2.toSet|)
      (auditECost (Lr.length + Rr.length)) (auditE μb vb Wa spare Lr Rr) := by
  unfold auditE auditECost readCake
  have hbud : 9 * (Lr.length + Rr.length) + 22 =
      (9 * (Lr.length + Rr.length) + 9 + 11) + 1 + 1 := by ring
  rw [hbud]
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  have hW := Chart.cake_valid
  have hwr := readCake_vals V μb
  have hwi := readCake_vals V vb
  set Ls := Lr.map OracleLastStep2c.slotSeg
  set Rs := Rr.map OracleLastStep2c.slotSeg
  have hLv : ∀ b ∈ Ls, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hRv : ∀ b ∈ Rs, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hμ' : (Rs.map (fun b => (V μb).val (Chart.cake.restrict b).toSet)).sum ≤
      (Ls.map (fun b => (V μb).val (Chart.cake.restrict b).toSet)).sum := by
    rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hμ
  have hv' : (Ls.map (fun b => (V vb).val (Chart.cake.restrict b).toSet)).sum <
      (Rs.map (fun b => (V vb).val (Chart.cake.restrict b).toSet)).sum := by
    rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hv
  have hlen : Ls.length + Rs.length = Lr.length + Rr.length := by simp [Ls, Rs]
  have hA := lemma_A4_part1_list_alignment V Chart.cake hW μb vb _ _
    Ls Rs hwr hwi hLv hRv hμ' hv'
  dsimp only at hA
  rw [hlen] at hA
  refine RWTree.Spec.mono_budget (q₁ := 9 * (Lr.length + Rr.length) + 9 + 11)
    (hA.bind fun LR hLR => ?_) (by omega)
  obtain ⟨hv1, hv2, -, -, hs1, hs2, -, hd12, hμeq, hgap⟩ := hLR
  have hhost : ∀ {b : ChartSeg}, (∃ b₀ ∈ ChartSeg.empty :: (Ls ++ Rs), b.toSet ⊆ b₀.toSet) →
      b.toSet ⊆ (OracleLastStep2c.slotSeg Wa).toSet := by
    rintro b ⟨b₀, hb₀, hsub⟩
    refine hsub.trans ?_
    rcases List.mem_cons.mp hb₀ with rfl | hmem
    · simp
    · rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hm; exact slotSeg_mono (hL S hS)
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hm; exact slotSeg_mono (hR S hS)
  have hdh : Disjoint (Chart.cake.restrict (OracleLastStep2c.slotSeg Wa)).toSet
      (Chart.cake.restrict (OracleLastStep2c.slotSeg spare)).toSet := by
    rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _),
      cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _)]
    exact OracleLastStep2c.slotSeg_disjoint hdisj
  have hfit' : (V μb).val (Chart.cake.restrict (OracleLastStep2c.slotSeg Wa)).toSet / 2 ≤
      (V μb).val (Chart.cake.restrict (OracleLastStep2c.slotSeg spare)).toSet := by
    rw [val_cake_slotSeg, val_cake_slotSeg]; exact hfit
  have hSep := lemma_A4_spare_host_separation V Chart.cake hW μb vb _ _
    LR.1 LR.2 (OracleLastStep2c.slotSeg Wa) (OracleLastStep2c.slotSeg spare) hwr hwi hv1 hv2
    (OracleLastStep2c.slotSeg_valid _) (hhost hs1) (hhost hs2) hd12 hdh hμeq hfit'
  refine hSep.map fun LR' hLR' => ?_
  obtain ⟨hv1', hv2', hsub1, hsub2, -, hμ', hhalf⟩ := hLR'
  refine ⟨segSlot_subset_slot hv1' hsub1, segSlot_subset_slot hv2' hsub2, ?_, ?_⟩
  · rw [segSlot_val_cake _ hv1', segSlot_val_cake _ hv2', hμ']
  · rw [segSlot_val_cake _ hv1', segSlot_val_cake _ hv2']
    set t := Lr.length + Rr.length
    set gapv := (Rr.map fun S => (V vb).val S.toSet).sum - (Lr.map fun S => (V vb).val S.toSet).sum
    have hden : (0 : ℝ) < 6 * (t : ℝ) + 4 := by positivity
    have hg1 : gapv / (6 * (t : ℝ) + 4) ≤
        |(V vb).val (Chart.cake.restrict LR.1).toSet - (V vb).val (Chart.cake.restrict LR.2).toSet| := by
      have := hgap
      rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg] at this
      exact this
    have h2 : gapv / (6 * (t : ℝ) + 4) / 2 ≤
        |(V vb).val (Chart.cake.restrict LR'.1).toSet - (V vb).val (Chart.cake.restrict LR'.2).toSet| :=
      (div_le_div_of_nonneg_right hg1 (by norm_num)).trans hhalf
    have he : gapv / (2 * (6 * (t : ℝ) + 4)) = gapv / (6 * (t : ℝ) + 4) / 2 := by
      rw [div_div, mul_comm]
    rw [he]; exact h2

end Witness

/-! ## Part 7: Rearranging and splitting a physical layout

The decision table reads each layout in two descriptions: as a source, and as the destination of
a witness, where the witness hosts are split into the arm and its complement. Both descriptions
are rearrangements of one physical layout, with some entries split into pieces. -/

section LayTools

open OracleEncBotStep2

variable {k : ℕ}

lemma slotListSet_perm {L L' : List CakeSlot} (h : L.Perm L') :
    TK.slotListSet L = TK.slotListSet L' := by
  ext z
  simp only [TK.slotListSet, Set.mem_iUnion]
  constructor
  · rintro ⟨S, hS, hz⟩; exact ⟨S, h.mem_iff.mp hS, hz⟩
  · rintro ⟨S, hS, hz⟩; exact ⟨S, h.mem_iff.mpr hS, hz⟩

lemma pw_perm {L L' : List CakeSlot} (h : L.Perm L')
    (hL : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    L'.Pairwise fun S T => Disjoint S.toSet T.toSet :=
  hL.perm h (by intro x y hxy; exact hxy.symm)

/-- A physical layout stays physical under a rearrangement of its entries. -/
lemma phys_perm {W : Set ℝ} {L L' : Lay k} (h : L.Perm L') (hL : Lay.Phys W L) :
    Lay.Phys W L' :=
  ⟨pw_perm (h.map Prod.fst) hL.pw, by
    have := slotListSet_perm (h.map Prod.fst)
    unfold Lay.slots; rw [← this]; exact hL.cover⟩

/-- A rearrangement does not change any title's grant set. -/
lemma grantsOf_perm_set {L L' : Lay k} (h : L.Perm L') (t : Fin k) :
    TK.slotListSet (L.grantsOf t) = TK.slotListSet (L'.grantsOf t) :=
  slotListSet_perm ((h.filter _).map _)

/-- An entry split into `H \ X` (two slots) and `X`, with the same owner. -/
def splitE (H X : CakeSlot) (o : Fin k ⊕ ℝ) : Lay k :=
  ((SlotCut.minus H X).map fun S => (S, o)) ++ [(X, o)]

lemma splitE_slots (H X : CakeSlot) (o : Fin k ⊕ ℝ) :
    Lay.slots (splitE H X o) = SlotCut.minus H X ++ [X] := by
  simp [splitE, Lay.slots, List.map_map, Function.comp_def]

lemma splitE_set {H X : CakeSlot} (hX : X.toSet ⊆ H.toSet) :
    TK.slotListSet (SlotCut.minus H X ++ [X]) = H.toSet := by
  rw [TK.slotListSet_append, SlotCut.minus_set, TK.slotListSet_singleton,
    Set.sdiff_union_of_subset hX]

lemma splitE_pw (H X : CakeSlot) :
    (SlotCut.minus H X ++ [X]).Pairwise (fun S T : CakeSlot => Disjoint S.toSet T.toSet) := by
  refine List.pairwise_append.mpr ⟨SlotCut.minus_pw H X, List.pairwise_singleton _ _, ?_⟩
  intro S hS T hT
  rw [List.mem_singleton] at hT
  rw [hT]
  have h1 : S.toSet ⊆ TK.slotListSet (SlotCut.minus H X) := by
    intro z hz
    simp only [TK.slotListSet, Set.mem_iUnion]
    exact ⟨S, hS, hz⟩
  rw [SlotCut.minus_set] at h1
  exact Set.disjoint_of_subset_left h1 Set.disjoint_sdiff_left

/-- A list whose members lie in `H`, disjoint from a slot disjoint from `H`. -/
lemma pw_replace {L₁ L₂ P : List CakeSlot} {H : CakeSlot}
    (hP : P.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hPH : TK.slotListSet P = H.toSet)
    (h : (L₁ ++ H :: L₂).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    (L₁ ++ P ++ L₂).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  have hsub : ∀ S ∈ P, S.toSet ⊆ H.toSet := fun S hS => by
    rw [← hPH]; intro z hz
    simp only [TK.slotListSet, Set.mem_iUnion]; exact ⟨S, hS, hz⟩
  rw [List.pairwise_append] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.pairwise_cons] at h2
  obtain ⟨h2a, h2b⟩ := h2
  refine ⟨List.pairwise_append.mpr ⟨h1, hP, ?_⟩, h2b, ?_⟩
  · intro S hS T hT
    exact (h3 S hS H List.mem_cons_self).mono_right (hsub T hT)
  · intro S hS T hT
    rcases List.mem_append.mp hS with hS | hS
    · exact h3 S hS T (List.mem_cons_of_mem _ hT)
    · exact (h2a T hT).mono_left (hsub S hS)

lemma slotListSet_replace {L₁ L₂ P : List CakeSlot} {H : CakeSlot}
    (hPH : TK.slotListSet P = H.toSet) :
    TK.slotListSet (L₁ ++ P ++ L₂) = TK.slotListSet (L₁ ++ H :: L₂) := by
  rw [TK.slotListSet_append, TK.slotListSet_append, hPH, TK.slotListSet_append,
    TK.slotListSet_cons]
  ext z
  simp only [Set.mem_union]
  tauto

/-- **Splitting an entry keeps a layout physical.** -/
lemma phys_split {W : Set ℝ} {L₁ L₂ : Lay k} {H X : CakeSlot} {o : Fin k ⊕ ℝ}
    (hX : X.toSet ⊆ H.toSet) (h : Lay.Phys W (L₁ ++ (H, o) :: L₂)) :
    Lay.Phys W (L₁ ++ splitE H X o ++ L₂) := by
  have hs : Lay.slots (L₁ ++ splitE H X o ++ L₂) =
      Lay.slots L₁ ++ (SlotCut.minus H X ++ [X]) ++ Lay.slots L₂ := by
    simp only [Lay.slots, List.map_append]
    simp [splitE, List.map_map, Function.comp_def]
  have hs0 : Lay.slots (L₁ ++ (H, o) :: L₂) = Lay.slots L₁ ++ H :: Lay.slots L₂ := by
    simp [Lay.slots]
  obtain ⟨hpw, hcov⟩ := h
  rw [hs0] at hpw hcov
  refine ⟨?_, ?_⟩
  · rw [hs]; exact pw_replace (splitE_pw H X) (splitE_set hX) hpw
  · rw [hs, slotListSet_replace (splitE_set hX)]; exact hcov

/-- **Splitting an entry keeps every title's grant set.** -/
lemma grantsOf_split_set {L₁ L₂ : Lay k} {H X : CakeSlot} {o : Fin k ⊕ ℝ}
    (hX : X.toSet ⊆ H.toSet) (t : Fin k) :
    TK.slotListSet ((L₁ ++ splitE H X o ++ L₂).grantsOf t) =
      TK.slotListSet ((L₁ ++ (H, o) :: L₂).grantsOf t) := by
  simp only [Lay.grantsOf, List.filter_append, List.map_append, TK.slotListSet_append,
    List.filter_cons]
  have hsp : TK.slotListSet (((splitE H X o).filter (Lay.owns t)).map Prod.fst) =
      if Lay.owns t (H, o) = true then H.toSet else ∅ := by
    unfold splitE
    simp only [List.filter_append, List.filter_map, List.map_append, List.map_map,
      List.filter_cons, List.filter_nil, Function.comp_def]
    by_cases ho : Lay.owns t (H, o) = true
    · have ho' : ∀ S : CakeSlot, Lay.owns t (S, o) = true := fun S => by
        unfold Lay.owns at ho ⊢; exact ho
      simp only [ho', ite_true, List.filter_true, List.map_cons, List.map_nil]
      rw [← splitE_set hX]
      simp [TK.slotListSet_append]
    · have ho' : ∀ S : CakeSlot, Lay.owns t (S, o) = false := fun S => by
        unfold Lay.owns at ho ⊢; simpa using ho
      simp [ho', TK.slotListSet]
  rw [hsp]
  by_cases ho : Lay.owns t (H, o) = true
  · simp only [ho, ite_true, List.map_cons, TK.slotListSet_cons]
    ext z; simp only [Set.mem_union]; tauto
  · simp only [ho, Bool.false_eq_true, ite_false]
    simp [TK.slotListSet]

/-- Two grant families with the same sets give the same scores. -/
lemma score_congr_sets {n K : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {g g' : Fin k → List CakeSlot} {i t : Fin k}
    (h : TK.slotListSet (g t) = TK.slotListSet (g' t)) :
    inp.score V g i t = inp.score V g' i t := by
  unfold EnclosedLevelInput.score; rw [h]

end LayTools

/-! ## Part 8: The two layouts and their descriptions

Layout `a` holds, at every title `t`, its base grant, its grant of the shell `T_a` (consecutive,
the depot's first), its grant of the working slot `W_a`, its two home backups, and the arms sited
at `t`. The depot also holds `W_{1-a}`, both spares, the calibration host, the leftover stock,
`T_{1-a}` and the anchor host. The reserve is held unspent unless the stock is equal.

We describe layout `a` as a source (`srcLay`, the description of `OracleEncBotAudit`), and its
fixed part `fixLay` (everything but the grants of `W_a`). -/

/-- The physical data of the two layouts. -/
structure LD (k : ℕ) where
  P : StockParams (Fin k) (Fin k)
  S : PreparedStock P
  W : CakeSlot
  d : Fin k
  σ : Fin k ≃ Fin k
  base : Fin k → CakeSlot
  sg : Fin 2 → Fin k → CakeSlot
  wg : Fin 2 → Fin k → CakeSlot
  sP : Fin S.numForeground → Fin k
  sQ : Fin S.numForeground → Fin k

namespace LD

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ} (D : LD k)

/-- The spare of layout `a`: `spare_1` for `W_0` and `spare_2` for `W_1`. -/
def spI (a : Fin 2) : Fin 8 := ![2, 3] a

/-- The grants of a shell in consecutive order `σ`. -/
def shellL (g : Fin k → CakeSlot) : List (CakeSlot × Fin k) :=
  (List.finRange k).map fun s => (g (D.σ s), D.σ s)

/-- The owned entries of layout `a` other than the home backups, `T_{1-a}`, the anchor host and
the grants of `W_a`. -/
noncomputable def coreF (a : Fin 2) : List (CakeSlot × Fin k) :=
  grantLay D.base ++ D.shellL (D.sg a) ++
    [(atom D.S (.sp (wO a)), D.d), (atom D.S (.sp (spI a)), D.d),
      (atom D.S (.sp (spI (oth a))), D.d), (atom D.S (.sp 7), D.d)] ++
    armLay D.S D.sP D.sQ ++ loLay D.S D.W D.d

/-- The home backups `b` of every title, at home. -/
def homeB (b : Fin 2) : Lay k := shLay (fun t => D.S.homeBackup (t, b)) id

/-- The depot's two whole slots after the backups: `T_{1-a}` and the anchor host. -/
def tailB (a : Fin 2) : Lay k :=
  [(atom D.S (.sp (tI (oth a))), (Sum.inl D.d : Fin k ⊕ ℝ)),
    (atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))]

/-- The reserve, held unspent when the stock is not equal. -/
def heldC : Lay k := if D.S.kind = .equal then [] else [(D.S.C0, (Sum.inr 0 : Fin k ⊕ ℝ))]

/-- **The fixed part of layout `a`**: everything but the grants of `W_a` and the reserve. -/
noncomputable def fixLay (a : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (D.coreF a) ++ D.homeB 0 ++ D.homeB 1 ++ D.tailB a

/-- **Layout `a` as a source**, in the format of `EncTwoLayouts.srcLay`. -/
noncomputable def srcL (a : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (D.coreF a ++ grantLay (D.wg a)) ++ (D.homeB 0 ++ D.homeB 1) ++
    D.tailB a ++ D.heldC

/-- The fixed holding of title `t` in layout `a`. -/
noncomputable def fixG (a : Fin 2) (t : Fin k) : List CakeSlot := (D.fixLay a).grantsOf t

end LD

section LDFacts

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ}

lemma coe_cons_eq {α : Type} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = {a} + (l : Multiset α) := by
  rw [← Multiset.cons_coe, Multiset.singleton_add]

lemma perm_shell {α : Type} (σ : Fin k ≃ Fin k) (g : Fin k → α) :
    ((List.finRange k).map fun s => g (σ s)).Perm ((List.finRange k).map g) := by
  have h := (Equiv.Perm.map_finRange_perm σ).map g
  simpa [List.map_map, Function.comp_def] using h

lemma perm_flatMap_pair {α β : Type} (l : List β) (f g : β → α) :
    (l.flatMap fun t => [f t, g t]).Perm (l.map f ++ l.map g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    exact (List.Perm.cons _ ih).trans List.perm_middle.symm

lemma ownedLay_slots (L : List (CakeSlot × Fin k)) :
    Lay.slots (EncTwoLayouts.ownedLay L) = L.map Prod.fst := by
  simp [Lay.slots, EncTwoLayouts.ownedLay, List.map_map, Function.comp_def]

lemma shLay_slots (g : Fin k → CakeSlot) (o : Fin k → Fin k) :
    Lay.slots (shLay g o) = (List.finRange k).map g := by
  simp [Lay.slots, shLay, List.map_map, Function.comp_def]

lemma spI_pair (a : Fin 2) : [LD.spI a, LD.spI (oth a)] = [2, 3] ∨
    [LD.spI a, LD.spI (oth a)] = [3, 2] := by
  fin_cases a <;> simp [LD.spI, oth]

lemma tI_oth (a : Fin 2) : tI (oth a) = tO a := by fin_cases a <;> rfl

lemma wO_oth (a : Fin 2) : wO a = wI (oth a) := by fin_cases a <;> rfl

/-- **The slots of a source description are the stock pieces of `layOf` and the reserve.** -/
lemma srcL_slots_perm (D : LD k) (a : Fin 2) :
    (Lay.slots (D.srcL a) ++ (if D.S.kind = .equal then [D.S.C0] else [])).Perm
      ((layOf D.S D.W D.d D.base (D.sg a) (D.wg a) a D.sP D.sQ).pieces ++ [D.S.C0]) := by
  rw [layOf_pieces]
  have hsh : ((D.shellL (D.sg a)).map Prod.fst).Perm ((List.finRange k).map (D.sg a)) := by
    unfold LD.shellL
    rw [List.map_map]
    exact perm_shell D.σ (D.sg a)
  have hhome : ((homeIdx k D.S.numForeground).map (atom D.S)).Perm
      ((List.finRange k).map (fun t => D.S.homeBackup (t, 0)) ++
        (List.finRange k).map (fun t => D.S.homeBackup (t, 1))) := by
    unfold homeIdx
    rw [List.map_flatMap]
    simp only [List.map_cons, List.map_nil]
    exact perm_flatMap_pair _ (fun t => D.S.homeBackup (t, 0)) (fun t => D.S.homeBackup (t, 1))
  have hsp : ([atom D.S (.sp (LD.spI a)), atom D.S (.sp (LD.spI (oth a)))]).Perm
      [atom D.S (.sp 2), atom D.S (.sp 3)] := by
    rcases spI_pair a with h | h
    · have h1 : LD.spI a = 2 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 3 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
    · have h1 : LD.spI a = 3 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 2 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
      exact List.Perm.swap _ _ []
  have hheld : Lay.slots D.heldC ++ (if D.S.kind = .equal then [D.S.C0] else []) = [D.S.C0] := by
    unfold LD.heldC
    split_ifs <;> simp [Lay.slots]
  unfold LD.srcL
  simp only [Lay.slots_append, ownedLay_slots, List.map_append, LD.coreF, LD.homeB, shLay_slots,
    LD.tailB, List.append_assoc]
  rw [hheld]
  simp only [Lay.slots, List.map_cons, List.map_nil]
  rw [← Multiset.coe_eq_coe] at hsh hhome hsp ⊢
  simp only [← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero] at hsh hhome hsp ⊢
  have hg : ∀ g : Fin k → CakeSlot, ((grantLay g).map Prod.fst : List CakeSlot) =
      (List.finRange k).map g := fun g => by
    simp [grantLay, List.map_map, Function.comp_def]
  have hpark : ((parkIdx k D.S.numForeground a).map (atom D.S) : Multiset CakeSlot) =
      {atom D.S (.sp (wO a))} + {atom D.S (.sp (tO a))} + {atom D.S (.sp 6)} +
        ({atom D.S (.sp 2)} + {atom D.S (.sp 3)}) + {atom D.S (.sp 7)} := by
    simp only [parkIdx, List.map_cons, List.map_nil, coe_cons_eq, Multiset.coe_nil, add_zero]
    abel
  have harm : (((armLay D.S D.sP D.sQ).map Prod.fst : List CakeSlot) : Multiset CakeSlot) =
      ((armIdx k D.S.numForeground).map (atom D.S) : List CakeSlot) := by
    have := pieces_armLay D.S D.sP D.sQ
    unfold OLay.pieces at this
    rw [this]
  have hlo : (((loLay D.S D.W D.d).map Prod.fst : List CakeSlot) : Multiset CakeSlot) =
      (lo D.S D.W : List CakeSlot) := by
    have := pieces_loLay D.S D.W D.d
    unfold OLay.pieces at this
    rw [this]
  rw [hg, hg, hsh, hpark, harm, hlo, hhome, ← hsp, tI_oth]
  abel

end LDFacts

section LDPhys

open OracleEncBotStep2 OracleEncBotAudit

variable {n k : ℕ} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}

/-- What the cuts of the layouts guarantee physically. -/
structure LD.CutOK (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation) (D : LD k) : Prop where
  stock : PreparedStockValid B V D.P D.S
  W_eq : D.W = B.bank
  base : OracleLastEnclosed.IsGrantPartition (atom D.S .baseR) D.base
  sg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom D.S (.sp (tI a))) (D.sg a)
  wg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom D.S (.sp (wI a))) (D.wg a)

/-- **A source description is a physical layout of the working slot.** -/
theorem LD.srcL_phys {D : LD k} (h : D.CutOK B V) (a : Fin 2) :
    Lay.Phys D.W.toSet (D.srcL a) := by
  obtain ⟨hpw, hcov⟩ := layOf_cover h.stock h.base (h.sg a) (h.wg a) (d := D.d) D.sP D.sQ
  rw [← h.W_eq] at hpw hcov
  have hp := srcL_slots_perm D a
  have hpw' := pw_perm hp.symm hpw
  have hcov' : TK.slotListSet (Lay.slots (D.srcL a) ++
      (if D.S.kind = .equal then [D.S.C0] else [])) = D.W.toSet := by
    rw [slotListSet_perm hp]; exact hcov
  refine ⟨(List.pairwise_append.mp hpw').1, ?_⟩
  by_cases he : D.S.kind = .equal
  · rw [ite_eq_left he] at hcov'
    rw [TK.slotListSet_append, TK.slotListSet_singleton, (h.stock.hEqual he).2.1,
      Set.union_empty] at hcov'
    exact hcov'
  · rw [ite_eq_right he, List.append_nil] at hcov'
    exact hcov'

/-- The grant of title `t` in a source description: its fixed holding and its grant of `W_a`. -/
lemma LD.srcL_grantsOf (D : LD k) (a : Fin 2) (t : Fin k) :
    ((D.srcL a).grantsOf t).Perm (D.fixG a t ++ [D.wg a t]) := by
  have hheld : D.heldC.grantsOf t = [] := by
    unfold LD.heldC Lay.grantsOf
    split_ifs <;> simp [Lay.owns]
  have hgl : (EncTwoLayouts.ownedLay (grantLay (D.wg a))).grantsOf t = [D.wg a t] := by
    unfold EncTwoLayouts.ownedLay grantLay Lay.grantsOf
    rw [List.map_map, List.filter_map, List.map_map]
    have : ((List.finRange k).filter ((Lay.owns t) ∘ ((fun p : CakeSlot × Fin k =>
        (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) ∘ fun t' => (D.wg a t', t')))) = [t] := by
      have he : ((Lay.owns t) ∘ ((fun p : CakeSlot × Fin k => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) ∘
          fun t' => (D.wg a t', t'))) = fun t' => decide (t' = t) := by
        funext t'; simp [Lay.owns]
      rw [he, List.filter_eq, List.count_finRange]
      rfl
    rw [this]
    simp
  unfold LD.srcL LD.fixG LD.fixLay
  simp only [Lay.grantsOf, List.filter_append, List.map_append, EncTwoLayouts.ownedLay,
    List.map_append] at hheld hgl ⊢
  rw [hheld, hgl, List.append_nil]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine List.perm_append_comm.trans ?_
  simp only [List.append_assoc]
  exact List.Perm.refl _

end LDPhys

/-! ### The destination description of a witness

A witness of layout `a` lives on `W_a` and its spare, which layout `b = oth a` keeps whole at the
depot. Its destination description is layout `b` with these two hosts split into the arms and
their complements (and, for the default witness, the calibration host split at the calibration
prefix). -/

namespace LD

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ} (D : LD k)

/-- The first witness host of destination `b`: `W_{1-b}`. -/
def hX (b : Fin 2) : CakeSlot := atom D.S (.sp (wO b))

/-- The second witness host of destination `b`: the spare of `W_{1-b}`. -/
def hY (b : Fin 2) : CakeSlot := atom D.S (.sp (spI (oth b)))

/-- The calibration host, whole or split at the prefix `Z`. -/
def calE : Option CakeSlot → List (CakeSlot × Fin k)
  | none => [(atom D.S (.sp 7), D.d)]
  | some Z => ((SlotCut.minus (atom D.S (.sp 7)) Z).map fun S => (S, D.d)) ++ [(Z, D.d)]

/-- The core of the destination description of layout `b`. -/
noncomputable def witCore (b : Fin 2) (cal : Option CakeSlot) : List (CakeSlot × Fin k) :=
  grantLay D.base ++ grantLay (D.wg b) ++ [(atom D.S (.sp (spI b)), D.d)] ++ D.calE cal ++
    armLay D.S D.sP D.sQ ++ loLay D.S D.W D.d ++
    (List.finRange k).map (fun t => (D.S.homeBackup (t, 1), t)) ++
    [(atom D.S (.sp (tI (oth b))), D.d)]

/-- **The destination description of layout `b`** with arms `X ⊆ hX b` and `Y ⊆ hY b`. -/
noncomputable def witV (b : Fin 2) (X Y : CakeSlot) (cal : Option CakeSlot) : Lay k :=
  EncTwoLayouts.ownedLay (D.witCore b cal) ++ D.homeB 0 ++ splitE (D.hX b) X (Sum.inl D.d) ++
    splitE (D.hY b) Y (Sum.inl D.d) ++ shLay (fun s => D.sg b (D.σ s)) D.σ ++
    [(atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))] ++ D.heldC

/-- The entries of layout `b` other than the two hosts and the calibration host. -/
noncomputable def restR (b : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (grantLay D.base ++ D.shellL (D.sg b) ++ [(atom D.S (.sp (spI b)), D.d)] ++
    armLay D.S D.sP D.sQ ++ loLay D.S D.W D.d ++ grantLay (D.wg b)) ++ (D.homeB 0 ++ D.homeB 1) ++
    D.tailB b ++ D.heldC

end LD

section WitPhys

open OracleEncBotStep2 OracleEncBotAudit

variable {n k : ℕ} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}

lemma LD.srcL_perm_hosts (D : LD k) (b : Fin 2) :
    (D.srcL b).Perm ((D.hX b, (Sum.inl D.d : Fin k ⊕ ℝ)) :: (D.hY b, (Sum.inl D.d : Fin k ⊕ ℝ)) ::
      (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: D.restR b) := by
  unfold LD.srcL LD.restR LD.coreF LD.hX LD.hY
  rw [← Multiset.coe_eq_coe]
  simp only [EncTwoLayouts.ownedLay, List.map_append, List.map_cons, List.map_nil,
    ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
  abel

lemma calE_ok (D : LD k) (cal : Option CakeSlot)
    (hcal : ∀ Z, cal = some Z → Z.toSet ⊆ (atom D.S (.sp 7)).toSet) :
    ∀ {W : Set ℝ} {L₁ L₂ : Lay k},
      Lay.Phys W (L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂) →
        Lay.Phys W (L₁ ++ EncTwoLayouts.ownedLay (D.calE cal) ++ L₂) ∧
        ∀ t, TK.slotListSet ((L₁ ++ EncTwoLayouts.ownedLay (D.calE cal) ++ L₂).grantsOf t) =
          TK.slotListSet ((L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂).grantsOf t) := by
  intro W L₁ L₂ h
  cases cal with
  | none =>
    have e : L₁ ++ EncTwoLayouts.ownedLay (D.calE none) ++ L₂ =
        L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂ := by
      simp [LD.calE, EncTwoLayouts.ownedLay]
    rw [e]; exact ⟨h, fun _ => rfl⟩
  | some Z =>
    have e : EncTwoLayouts.ownedLay (D.calE (some Z)) =
        splitE (atom D.S (.sp 7)) Z (Sum.inl D.d) := by
      simp [LD.calE, EncTwoLayouts.ownedLay, splitE, List.map_map, Function.comp_def]
    rw [e]
    exact ⟨phys_split (hcal Z rfl) h, fun t => grantsOf_split_set (hcal Z rfl) t⟩

/-- **A destination description is a physical layout with the grant sets of the source.** -/
theorem LD.witV_phys {D : LD k} (h : D.CutOK B V) (b : Fin 2) {X Y : CakeSlot}
    (hX : X.toSet ⊆ (D.hX b).toSet) (hY : Y.toSet ⊆ (D.hY b).toSet) (cal : Option CakeSlot)
    (hcal : ∀ Z, cal = some Z → Z.toSet ⊆ (atom D.S (.sp 7)).toSet) :
    Lay.Phys D.W.toSet (D.witV b X Y cal) ∧
      ∀ t, TK.slotListSet ((D.witV b X Y cal).grantsOf t) =
        TK.slotListSet ((D.srcL b).grantsOf t) := by
  have hp0 := LD.srcL_perm_hosts D b
  have h0 := phys_perm hp0 (D.srcL_phys h b)
  set o : Fin k ⊕ ℝ := Sum.inl D.d
  set R := D.restR b
  -- split the first host
  have h1 := phys_split (L₁ := []) (L₂ := (D.hY b, o) :: (atom D.S (.sp 7), o) :: R) hX h0
  have g1 := fun t => grantsOf_split_set (L₁ := []) (L₂ := (D.hY b, o) ::
    (atom D.S (.sp 7), o) :: R) (o := o) hX t
  simp only [List.nil_append] at h1 g1
  -- split the second host
  have h2 := phys_split (L₁ := splitE (D.hX b) X o) (L₂ := (atom D.S (.sp 7), o) :: R) hY h1
  have g2 := fun t => grantsOf_split_set (L₁ := splitE (D.hX b) X o)
    (L₂ := (atom D.S (.sp 7), o) :: R) (o := o) hY t
  -- the calibration host
  obtain ⟨h3, g3⟩ := calE_ok D cal hcal (L₁ := splitE (D.hX b) X o ++ splitE (D.hY b) Y o)
    (L₂ := R) h2
  have hfin : (splitE (D.hX b) X o ++ splitE (D.hY b) Y o ++
      EncTwoLayouts.ownedLay (D.calE cal) ++ R).Perm (D.witV b X Y cal) := by
    unfold LD.witV LD.witCore
    simp only [R, LD.restR, o]
    rw [← Multiset.coe_eq_coe]
    simp only [EncTwoLayouts.ownedLay, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
    have hsh : (((D.shellL (D.sg b)).map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) :
        Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((shLay (fun s => D.sg b (D.σ s)) D.σ : List (CakeSlot × (Fin k ⊕ ℝ))) :
          Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD.shellL, shLay, List.map_map, Function.comp_def]
    have hh1 : (((List.finRange k).map (fun t => (D.S.homeBackup (t, 1), t))).map
        (fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((D.homeB 1 : List (CakeSlot × (Fin k ⊕ ℝ))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD.homeB, shLay, List.map_map, Function.comp_def]
    rw [hsh, hh1]
    simp only [LD.tailB, coe_cons_eq, Multiset.coe_nil, add_zero]
    abel
  refine ⟨phys_perm hfin h3, fun t => ?_⟩
  rw [← grantsOf_perm_set hfin t, g3 t, g2 t, g1 t, ← grantsOf_perm_set hp0 t]

end WitPhys

/-! ## Part 9: The reference values of the fixed holdings

The reference buyer cuts the base remainder so that every title's fixed holding has the same
reference value `C_ref σ_r(W)` (Section F.2 with the entrance matching `M₀`, whose shortfall is
already within `τ₀`). -/

section RefVals

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {k : ℕ}

lemma grantsOf_app (L₁ L₂ : Lay k) (t : Fin k) :
    (L₁ ++ L₂).grantsOf t = L₁.grantsOf t ++ L₂.grantsOf t := by
  simp [Lay.grantsOf]

lemma grantsOf_ownedLay (L : List (CakeSlot × Fin k)) (t : Fin k) :
    (EncTwoLayouts.ownedLay L).grantsOf t = OLay.hold L t := by
  unfold EncTwoLayouts.ownedLay Lay.grantsOf OLay.hold
  rw [List.filter_map, List.map_map]
  have h1 : (Lay.owns t ∘ fun p : CakeSlot × Fin k => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) =
      fun x => decide (x.2 = t) := by
    funext p; simp [Lay.owns]
  rw [h1]
  rfl

/-- The value of a holding of an owner list, entry by entry. -/
lemma listVal_hold (v : CakeValuation) (L : List (CakeSlot × Fin k)) (t : Fin k) :
    listVal v (OLay.hold L t) = (L.map fun x => if x.2 = t then v.val x.1.toSet else 0).sum := by
  induction L with
  | nil => simp [OLay.hold_nil, listVal]
  | cons x L ih =>
      rw [OLay.hold_cons]
      by_cases hx : x.2 = t
      · simp only [hx, ite_true, List.map_cons, List.sum_cons]
        rw [← ih]; simp [listVal]
      · simp only [hx, ite_false, List.map_cons, List.sum_cons, zero_add]
        exact ih

lemma sum_grantLay (v : CakeValuation) (g : Fin k → CakeSlot) (t : Fin k) :
    ((grantLay g).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum = v.val (g t).toSet := by
  unfold grantLay
  rw [List.map_map, ← Fin.sum_univ_def]
  simp [Finset.sum_ite_eq']

lemma sum_shellL (D : LD k) (v : CakeValuation) (g : Fin k → CakeSlot) (t : Fin k) :
    ((D.shellL g).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum = v.val (g t).toSet := by
  unfold LD.shellL
  rw [List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_def]
  rw [show (∑ s, if D.σ s = t then v.val (g (D.σ s)).toSet else 0) =
      ∑ s, (fun u => if u = t then v.val (g u).toSet else 0) (D.σ s) from rfl,
    Equiv.sum_comp D.σ (fun u => if u = t then v.val (g u).toSet else 0)]
  simp [Finset.sum_ite_eq']

lemma sum_atDepot (v : CakeValuation) (L : List CakeSlot) (d t : Fin k) :
    ((L.map fun X => (X, d)).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      if d = t then listVal v L else 0 := by
  rw [List.map_map]
  by_cases h : d = t
  · simp [h, listVal, Function.comp_def]
  · simp [h, Function.comp_def]

lemma sum_flatMap' {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma sum_armLay {P : StockParams (Fin k) (Fin k)} (v : CakeValuation) (S : PreparedStock P)
    (sP sQ : Fin S.numForeground → Fin k) (t : Fin k) :
    ((armLay S sP sQ).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      ∑ s, ((if sP s = t then v.val (S.fgLeft s).toSet else 0) +
        (if sQ s = t then v.val (S.fgRight s).toSet else 0)) := by
  unfold armLay
  rw [sum_flatMap', ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [atom]

lemma homeB_grantsOf (D : LD k) (b : Fin 2) (t : Fin k) :
    (D.homeB b).grantsOf t = [D.S.homeBackup (t, b)] := by
  unfold LD.homeB shLay Lay.grantsOf
  rw [List.filter_map, List.map_map]
  have he : (Lay.owns t ∘ fun s => (D.S.homeBackup (s, b), (Sum.inl (id s) : Fin k ⊕ ℝ))) =
      fun s => decide (s = t) := by
    funext s; simp [Lay.owns]
  rw [he, List.filter_eq, List.count_finRange]
  rfl

lemma tailB_grantsOf (D : LD k) (a : Fin 2) (t : Fin k) :
    (D.tailB a).grantsOf t =
      if D.d = t then [atom D.S (.sp (tI (oth a))), atom D.S (.sp 6)] else [] := by
  unfold LD.tailB Lay.grantsOf
  by_cases h : D.d = t
  · simp [h, Lay.owns]
  · simp [h, Lay.owns]

/-- **The value of a fixed holding, block by block.** -/
lemma listVal_fixG (D : LD k) (v : CakeValuation) (a : Fin 2) (t : Fin k) :
    listVal v (D.fixG a t) =
      v.val (D.base t).toSet + v.val (D.sg a t).toSet +
        (if D.d = t then v.val (atom D.S (.sp (wO a))).toSet +
          v.val (atom D.S (.sp (LD.spI a))).toSet +
          v.val (atom D.S (.sp (LD.spI (oth a)))).toSet + v.val (atom D.S (.sp 7)).toSet else 0) +
        ∑ s, ((if D.sP s = t then v.val (D.S.fgLeft s).toSet else 0) +
          (if D.sQ s = t then v.val (D.S.fgRight s).toSet else 0)) +
        (if D.d = t then listVal v (lo D.S D.W) else 0) +
        v.val (D.S.homeBackup (t, 0)).toSet + v.val (D.S.homeBackup (t, 1)).toSet +
        (if D.d = t then v.val (atom D.S (.sp (tI (oth a)))).toSet +
          v.val (atom D.S (.sp 6)).toSet else 0) := by
  unfold LD.fixG LD.fixLay
  rw [grantsOf_app, grantsOf_app, grantsOf_app, grantsOf_ownedLay, homeB_grantsOf, homeB_grantsOf,
    tailB_grantsOf, listVal_append, listVal_append, listVal_append, listVal_hold]
  unfold LD.coreF
  simp only [List.map_append, List.sum_append, sum_grantLay, sum_shellL, sum_armLay]
  have hlo : ((loLay D.S D.W D.d).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      if D.d = t then listVal v (lo D.S D.W) else 0 := sum_atDepot v _ D.d t
  rw [hlo]
  have hpark : (([(atom D.S (.sp (wO a)), D.d), (atom D.S (.sp (LD.spI a)), D.d),
      (atom D.S (.sp (LD.spI (oth a))), D.d), (atom D.S (.sp 7), D.d)] :
        List (CakeSlot × Fin k)).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      if D.d = t then v.val (atom D.S (.sp (wO a))).toSet +
        v.val (atom D.S (.sp (LD.spI a))).toSet +
        v.val (atom D.S (.sp (LD.spI (oth a)))).toSet + v.val (atom D.S (.sp 7)).toSet else 0 := by
    by_cases h : D.d = t
    · simp [h]; ring
    · simp [h]
  rw [hpark]
  have hs : listVal v [D.S.homeBackup (t, 0)] = v.val (D.S.homeBackup (t, 0)).toSet := by
    simp [listVal]
  have hs1 : listVal v [D.S.homeBackup (t, 1)] = v.val (D.S.homeBackup (t, 1)).toSet := by
    simp [listVal]
  rw [hs, hs1]
  have ht : listVal v (if D.d = t then [atom D.S (.sp (tI (oth a))), atom D.S (.sp 6)] else []) =
      if D.d = t then v.val (atom D.S (.sp (tI (oth a)))).toSet + v.val (atom D.S (.sp 6)).toSet
        else 0 := by
    by_cases h : D.d = t
    · simp [h, listVal]
    · simp [h, listVal]
  rw [ht]

end RefVals

section BaseTargets

variable {k : ℕ}

/-- The reference fraction of everything title `t` holds besides its base grant: its shell and
working-slot grants, its two home backups, the arms sited there and, at the depot, the six whole
special slots and the leftover of reference fraction `φ`. -/
noncomputable def oMass (F φ : ℝ) {nf : ℕ} (sP sQ : Fin nf → Fin k) (d t : Fin k) : ℝ :=
  2 * F / k + 2 * F +
    (((Finset.univ.filter fun s => sP s = t).card : ℝ) +
      ((Finset.univ.filter fun s => sQ s = t).card : ℝ)) * F +
    (if d = t then 6 * F + φ else 0)

/-- The balanced base fractions: every title receives the same reference value. -/
noncomputable def baseFracD (F φ vR : ℝ) {nf : ℕ} (sP sQ : Fin nf → Fin k) (d t : Fin k) : ℝ :=
  (vR + ∑ l, oMass F φ sP sQ d l) / k - oMass F φ sP sQ d t

open Classical in
/-- The base targets: the balanced fractions, or equal shares if one is negative (which does not
happen at a valid entrance). -/
noncomputable def baseTgtD (F φ vR : ℝ) {nf : ℕ} (sP sQ : Fin nf → Fin k) (d t : Fin k) : ℝ :=
  if ∀ l, 0 ≤ baseFracD F φ vR sP sQ d l then baseFracD F φ vR sP sQ d t else vR / k

lemma sum_baseFracD (hk : 1 ≤ k) (F φ vR : ℝ) {nf : ℕ} (sP sQ : Fin nf → Fin k) (d : Fin k) :
    ∑ t, baseFracD F φ vR sP sQ d t = vR := by
  have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  unfold baseFracD
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hk0]
  ring

lemma baseTgtD_props (hk : 1 ≤ k) (F φ : ℝ) {vR : ℝ} (hvR : 0 ≤ vR) {nf : ℕ}
    (sP sQ : Fin nf → Fin k) (d : Fin k) :
    (∀ t, 0 ≤ baseTgtD F φ vR sP sQ d t) ∧ ∑ t, baseTgtD F φ vR sP sQ d t = vR := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold baseTgtD
  split_ifs with hall
  · exact ⟨hall, sum_baseFracD hk F φ vR sP sQ d⟩
  · refine ⟨fun _ => div_nonneg hvR hk0.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma card_filter_le_nf {nf : ℕ} (f : Fin nf → Fin k) (t : Fin k) :
    ((Finset.univ.filter fun s => f s = t).card : ℝ) ≤ nf := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin nf)) (fun s => f s = t)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- **The balanced base fractions are nonnegative** when the stock is small: `F ≤ N^{-3}`, the
leftover is at most `T F` with `T ≤ 1200 k`, and at most `k` pairs. -/
lemma baseFracD_nonneg (hk : 1 ≤ k) {F φ vR : ℝ} {nf T : ℕ} (sP sQ : Fin nf → Fin k) (d : Fin k)
    (hF : 0 ≤ F) (hFk : (k : ℝ) ^ 3 * F ≤ 1 / 10 ^ 9) (hφ0 : 0 ≤ φ) (hφ : φ ≤ T * F)
    (hT : (T : ℝ) ≤ 1200 * k) (hnf : nf ≤ k) (hvR : vR = 1 - T * F) (t : Fin k) :
    0 ≤ baseFracD F φ vR sP sQ d t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnf' : (nf : ℝ) ≤ k := by exact_mod_cast hnf
  have hoM0 : ∀ l, 0 ≤ oMass F φ sP sQ d l := fun l => by
    unfold oMass
    have : (0 : ℝ) ≤ 2 * F / k := by positivity
    have h6 : (0 : ℝ) ≤ if d = l then 6 * F + φ else 0 := by split_ifs <;> positivity
    positivity
  have hoMt : oMass F φ sP sQ d t ≤ 2 * F + 2 * F + 2 * k * F + 6 * F + T * F := by
    unfold oMass
    have h1 := card_filter_le_nf sP t
    have h2 := card_filter_le_nf sQ t
    have h3 : (((Finset.univ.filter fun s => sP s = t).card : ℝ) +
        ((Finset.univ.filter fun s => sQ s = t).card : ℝ)) * F ≤ 2 * k * F := by
      have : (((Finset.univ.filter fun s => sP s = t).card : ℝ) +
          ((Finset.univ.filter fun s => sQ s = t).card : ℝ)) ≤ 2 * k := by linarith
      nlinarith
    have h4 : 2 * F / k ≤ 2 * F := by
      rw [div_le_iff₀ hk0]; nlinarith
    have h5 : (if d = t then 6 * F + φ else 0) ≤ 6 * F + T * F := by
      split_ifs
      · linarith
      · positivity
    linarith
  have hsum0 : 0 ≤ ∑ l, oMass F φ sP sQ d l := Finset.sum_nonneg fun l _ => hoM0 l
  unfold baseFracD
  have hTF : (T : ℝ) * F ≤ 1200 * k * F := mul_le_mul_of_nonneg_right hT hF
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hk3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
    have : (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * k := by ring
    rw [this]; nlinarith
  have hk2F : (k : ℝ) ^ 2 * F ≤ 1 / 10 ^ 9 := by
    have : (k : ℝ) ^ 2 * F ≤ (k : ℝ) ^ 3 * F := mul_le_mul_of_nonneg_right hk3 hF
    linarith
  -- `oMass t ≤ 1300 k F` and `vR ≥ 1 - 1200 k F`, so `(vR / k) - oMass t ≥ 0`.
  have hbig : oMass F φ sP sQ d t ≤ 1300 * k * F := by
    have : 10 * F + 2 * k * F + 1200 * k * F ≤ 1300 * k * F := by nlinarith
    linarith
  rw [sub_nonneg, le_div_iff₀ hk0]
  have : oMass F φ sP sQ d t * k ≤ 1300 * (k : ℝ) ^ 2 * F := by
    have := mul_le_mul_of_nonneg_right hbig hk0.le
    nlinarith
  nlinarith

end BaseTargets

section RefFix

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The reference buyer values every stock slot at `F σ_r(W)`. -/
lemma ref_atom {D : LD k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) :
    (∀ i : Fin 8, (V (refR inp)).val (atom D.S (.sp i)).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ t b, (V (refR inp)).val (D.S.homeBackup (t, b)).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ s, (V (refR inp)).val (D.S.fgLeft s).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ s, (V (refR inp)).val (D.S.fgRight s).toSet = D.P.F * sv inp.r_ref) := by
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * sv inp.r_ref := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  refine ⟨fun i => ?_, fun t b => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨r, -, hr⟩ := sp_eq_pub h i
    rw [hraw]
    show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      (D.S.specialSlots.slotAt i).toSet * sv inp.r_ref = _
    rw [hr, ← hPr, h.hPubRef r]
  · rw [hraw, ← hPr, h.hHomeRef (t, b)]
  · rw [hraw, ← hPr, (h.hFgRef s).1]
  · rw [hraw, ← hPr, (h.hFgRef s).2]

lemma sum_ite_card {nf : ℕ} (f : Fin nf → Fin k) (t : Fin k) (c : ℝ) :
    ∑ s, (if f s = t then c else 0) = ((Finset.univ.filter fun s => f s = t).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Every fixed holding has the same reference value** `C_ref σ_r(W)`, when the reference buyer
cuts the base remainder by the balanced fractions. -/
theorem refFix_eq {D : LD k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) (lo D.S D.W) = φ * sv inp.r_ref) (a : Fin 2) (t : Fin k) :
    listVal (V (refR inp)) (D.fixG a t) =
      ((vR + ∑ l, oMass D.P.F φ D.sP D.sQ D.d l) / k - D.P.F / k) * sv inp.r_ref := by
  obtain ⟨hsp, hhome, hL, hR⟩ := ref_atom hpos h hPr
  rw [listVal_fixG, hbase, hsg, hhome, hhome, hlo]
  simp only [hsp, hL, hR]
  rw [Finset.sum_add_distrib, sum_ite_card, sum_ite_card]
  unfold baseFracD oMass
  by_cases hd : D.d = t
  · simp only [hd, ite_true]; ring
  · simp only [hd, ite_false]; ring

/-- The reference value of `W_a` is `F σ_r(W)`. -/
lemma ref_W {D : LD k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) (a : Fin 2) :
    (V (refR inp)).val (atom D.S (.sp (wI a))).toSet = D.P.F * sv inp.r_ref :=
  (ref_atom hpos h hPr).1 _

end RefFix

section PieceTests

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The piece tests of layout `a` pass: every incoming class of each title values every fixed
piece of the title within `δ` of the reference, in units of the working slot. -/
def PassFix (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD k) (a : Fin 2) : Prop :=
  ∀ t, ∀ r ∈ OracleDensePrelim.readerReps inp t, ∀ S ∈ D.fixG a t,
    |(V (inp.reader r)).val S.toSet / sv r - (V (refR inp)).val S.toSet / sv inp.r_ref| ≤
      OracleDensePrelim.δt k

lemma listVal_div (v : CakeValuation) (L : List CakeSlot) (c : ℝ) :
    listVal v L / c = (L.map fun S => v.val S.toSet / c).sum := by
  unfold listVal
  induction L with
  | nil => simp
  | cons S L ih => simp [List.map_cons, List.sum_cons, add_div, ih]

lemma abs_sum_sub_le {L : List CakeSlot} (f g : CakeSlot → ℝ) {δ : ℝ}
    (h : ∀ S ∈ L, |f S - g S| ≤ δ) :
    |(L.map f).sum - (L.map g).sum| ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons S L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h S List.mem_cons_self
      have h2 := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
      have : |f S + (L.map f).sum - (g S + (L.map g).sum)| ≤
          |f S - g S| + |(L.map f).sum - (L.map g).sum| := by
        rw [show f S + (L.map f).sum - (g S + (L.map g).sum) =
          (f S - g S) + ((L.map f).sum - (L.map g).sum) by ring]
        exact abs_add_le _ _
      push_cast
      linarith

/-- **After the piece tests, a row values each fixed holding close to the reference.** -/
lemma fix_close (hinp : inp.Valid j₀ V) {D : LD k} {a : Fin 2}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpass : PassFix V inp sv D a) {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) :
    |listVal (V (inp.reader i)) (D.fixG a t) / sv i -
        listVal (V (refR inp)) (D.fixG a t) / sv inp.r_ref| ≤
      (D.fixG a t).length * OracleDensePrelim.δt k := by
  have hrep := OracleDenseStockPrelim.rep_mem_readerReps inp hit
  have hrd : inp.reader (OracleDenseStockPrelim.rep inp i) = inp.reader i :=
    OracleDenseStockPrelim.reader_rep hinp i
  have hsvr : sv (OracleDenseStockPrelim.rep inp i) = sv i := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  rw [listVal_div, listVal_div]
  refine abs_sum_sub_le _ _ fun S hS => ?_
  have := hpass t _ hrep S hS
  rw [hrd, hsvr] at this
  exact this

end PieceTests

section MErr

lemma sum_map_sub' {α : Type} (L : List α) (f g : α → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun x => f x - g x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons]; linarith

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma fixG_length_le (D : LD k) (a : Fin 2) (t : Fin k) :
    (D.fixG a t).length ≤ (D.fixLay a).length := by
  unfold LD.fixG Lay.grantsOf
  rw [List.length_map]
  exact List.length_filter_le _ _

lemma fixLay_length (D : LD k) (a : Fin 2) :
    (D.fixLay a).length ≤ 6 * k + 4 * D.S.numForeground + 17 := by
  unfold LD.fixLay LD.coreF LD.homeB LD.tailB EncTwoLayouts.ownedLay shLay
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange]
  have h1 : (grantLay D.base).length = k := by simp [grantLay]
  have h2 : (D.shellL (D.sg a)).length = k := by simp [LD.shellL]
  have h3 : (armLay D.S D.sP D.sQ).length = 2 * D.S.numForeground := by
    simp [armLay, List.length_flatMap]
    ring
  have h4 : (loLay D.S D.W D.d).length = (lo D.S D.W).length := by simp [loLay]
  have h5 := lo_length D.S D.W
  rw [h1, h2, h3, h4]
  omega

/-- **The base matching is within `τ₀` of every row's favorite** once the piece tests pass. -/
theorem mErr_le (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpos : ∀ a, 0 < sv a) {D : LD k}
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) (lo D.S D.W) = φ * sv inp.r_ref) {a : Fin 2}
    (hpass : PassFix V inp sv D a) {W : CakeSlot} {R : DRec k}
    (hR : DRec.Valid inp V sv W (D.fixG a) R) (i : Fin k) :
    DRec.cap inp R i - DRec.sc inp R i (inp.M₀ i) ≤
      (tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k) * sv i := by
  have hs := hpos i
  have hM := hinp.matching i
  have hne : (inp.G.neighbors i).Nonempty := ⟨inp.M₀ i, BipOpenGraph.mem_neighbors.mpr hM⟩
  have hscv : ∀ l, (i, l) ∈ inp.G.edges →
      DRec.sc inp R i l = inp.A_mod i l + listVal (V (inp.reader i)) (D.fixG a l) := by
    intro l hl
    unfold DRec.sc
    rw [hR.PV_eq l _ (OracleDenseStockPrelim.rep_mem_readerReps inp hl),
      OracleDenseStockPrelim.reader_rep hinp]
  set Cst := (vR + ∑ l, oMass D.P.F φ D.sP D.sQ D.d l) / k - D.P.F / k
  have hfix : ∀ l, listVal (V (refR inp)) (D.fixG a l) / sv inp.r_ref = Cst := by
    intro l
    rw [refFix_eq hpos h hPr hbase hsg hlo a l, mul_div_assoc, div_self (hpos _).ne', mul_one]
  have hδ := (OracleDensePrelim.δt_pos (show 1 ≤ k by have := hinp.two_le_k; omega)).le
  unfold DRec.cap
  refine sub_le_iff_le_add.mpr (BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_)
  have hl' := hl
  rw [hscv l hl', hscv _ hM]
  have h1 := abs_le.mp (fix_close hinp hsv hpass hl')
  have h2 := abs_le.mp (fix_close hinp hsv hpass hM)
  rw [hfix] at h1 h2
  have hl1 := fixG_length_le D a l
  have hl2 := fixG_length_le D a (inp.M₀ i)
  have hA : inp.A_mod i l - inp.A_mod i (inp.M₀ i) ≤ tau_0_tol TK.T_trial k * sv i := by
    have := inp.G.sub_le_rowShortfall inp.A_mod inp.M₀ hl'
    have := hinp.entrance_shortfall i
    rw [hsv]; linarith
  generalize hm : ((D.fixLay a).length : ℝ) = m at *
  generalize hδd : OracleDensePrelim.δt k = δ at *
  generalize hx : listVal (V (inp.reader i)) (D.fixG a l) = x at *
  generalize hy : listVal (V (inp.reader i)) (D.fixG a (inp.M₀ i)) = y at *
  have hl1' : ((D.fixG a l).length : ℝ) ≤ m := by rw [← hm]; exact_mod_cast hl1
  have hl2' : ((D.fixG a (inp.M₀ i)).length : ℝ) ≤ m := by rw [← hm]; exact_mod_cast hl2
  have e1 : x / sv i ≤ Cst + m * δ := by
    have : ((D.fixG a l).length : ℝ) * δ ≤ m * δ := mul_le_mul_of_nonneg_right hl1' hδ
    linarith
  have e2 : Cst - m * δ ≤ y / sv i := by
    have : ((D.fixG a (inp.M₀ i)).length : ℝ) * δ ≤ m * δ := mul_le_mul_of_nonneg_right hl2' hδ
    linarith
  rw [div_le_iff₀ hs] at e1
  rw [le_div_iff₀ hs] at e2
  have e3 : (Cst + m * δ) * sv i = Cst * sv i + m * δ * sv i := by ring
  have e4 : (Cst - m * δ) * sv i = Cst * sv i - m * δ * sv i := by ring
  have e5 : (tau_0_tol TK.T_trial k + 2 * m * δ) * sv i =
      tau_0_tol TK.T_trial k * sv i + 2 * (m * δ * sv i) := by ring
  rw [e5]
  linarith

/-- The numbers of the matched-debit test: `τ₀ + (2n + 5) δ < F / (8 k²)` for `n ≤ 27 k`. -/
lemma disc_num (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ 27 * k) :
    tau_0_tol TK.T_trial k + 2 * m * OracleDensePrelim.δt k + 5 * OracleDensePrelim.δt k <
      OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hτ : tau_0_tol TK.T_trial k = ypow k 35 := by
    unfold tau_0_tol TK.T_trial; rw [ypow_def]
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  rw [hτ, hF, δt_eq_ypow]
  have hm' : (m : ℝ) ≤ 27 * k := by exact_mod_cast hm
  -- `k² N^{-5} = N^{-3} / 10^6`
  have h5 : (k : ℝ) ^ 2 * ypow k 5 ≤ ypow k 3 / 10 ^ 6 := by
    have a1 := k_mul_ypow_succ hk 4 (b := 5) rfl
    have a2 := k_mul_ypow_succ hk 3 (b := 4) rfl
    have : (k : ℝ) ^ 2 * ypow k 5 = (k : ℝ) * ((k : ℝ) * ypow k 5) := by ring
    rw [this]
    have a3 : (k : ℝ) * ((k : ℝ) * ypow k 5) ≤ (k : ℝ) * (ypow k 4 / 1000) :=
      mul_le_mul_of_nonneg_left a1 hk0.le
    have a4 : (k : ℝ) * (ypow k 4 / 1000) = (k * ypow k 4) / 1000 := by ring
    linarith
  have hk18 : (k : ℝ) * ypow k 18000 ≤ ypow k 17999 / 1000 := k_mul_ypow_succ hk 17999 rfl
  have h1 : ypow k 35 ≤ ypow k 5 / 1000 := by
    have := ypow_succ_le hk 5
    have := ypow_anti hk (show 6 ≤ 35 by norm_num)
    linarith
  have h2 : ypow k 17999 ≤ ypow k 5 := ypow_anti hk (by norm_num)
  have h3 : ypow k 18000 ≤ ypow k 5 / 1000 := by
    have := ypow_succ_le hk 5
    have := ypow_anti hk (show 6 ≤ 18000 by norm_num)
    linarith
  have hy5 := ypow_pos hk 5
  have hgoal : ypow k 5 ≤ ypow k 3 / (8 * (k : ℝ) ^ 2) / 1000 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have e1 : (2 : ℝ) * m * ypow k 18000 ≤ 54 * (ypow k 17999 / 1000) := by
    have : (2 : ℝ) * m * ypow k 18000 ≤ 54 * ((k : ℝ) * ypow k 18000) := by
      have := (ypow_pos hk 18000).le
      nlinarith
    linarith
  nlinarith

/-- **A large reference debit at the matched entry exposes a discrepant piece.** -/
theorem debit_disc (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpos : ∀ a, 0 < sv a) {D : LD k}
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) (hFk : D.P.F = OracleDensePrelim.Fm k) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) (lo D.S D.W) = φ * sv inp.r_ref) {a : Fin 2}
    (hpass : PassFix V inp sv D a) (hnf : D.S.numForeground ≤ k) {R : DRec k}
    (hR : DRec.Valid inp V sv (atom D.S (.sp (wI a))) (D.fixG a) R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val (atom D.S (.sp (wI a))).toSet) (i : Fin k)
    (hbig : R.rW / (8 * (k : ℝ) ^ 2) < DRec.refDeb inp sv R i (inp.M₀ i)) :
    ∃ S ∈ DRec.debits inp sv (atom D.S (.sp (wI a))) R i (inp.M₀ i),
      OracleDensePrelim.δt k <
        (V (refR inp)).val S.toSet / sv inp.r_ref - (V (inp.reader i)).val S.toSet / sv i := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  by_contra hno
  push Not at hno
  set L := DRec.debits inp sv (atom D.S (.sp (wI a))) R i (inp.M₀ i)
  have hM := hinp.matching i
  obtain ⟨hpt, -⟩ := DRec.parent_table hinp hR hW hsv hM
  have hm := mErr_le hinp hsv hpos h hPr hbase hsg hlo hpass hR i
  have hrW : R.rW = D.P.F * sv inp.r_ref := by rw [hR.rW_eq]; exact ref_W hpos h hPr a
  have hrd := DRec.refDeb_eq hinp hR hW i (inp.M₀ i)
  -- the row's value of the debits is small
  have hrow : listVal (V (inp.reader i)) L ≤
      (tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k) * sv i := by
    linarith
  -- the sum of the normalized differences is at most `5 δ`
  have hsum : listVal (V (refR inp)) L / sv inp.r_ref - listVal (V (inp.reader i)) L / sv i ≤
      5 * OracleDensePrelim.δt k := by
    rw [listVal_div, listVal_div, sum_map_sub']
    have hlen := DRec.debits_length hR hW i (inp.M₀ i)
    have h1 : (L.map fun S => (V (refR inp)).val S.toSet / sv inp.r_ref -
        (V (inp.reader i)).val S.toSet / sv i).sum ≤ L.length * OracleDensePrelim.δt k := by
      have := List.sum_le_length_nsmul _ (OracleDensePrelim.δt k) (by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
        exact hno S hS)
      simpa [nsmul_eq_mul] using this
    have hδ := (OracleDensePrelim.δt_pos hk).le
    have : (L.length : ℝ) * OracleDensePrelim.δt k ≤ 5 * OracleDensePrelim.δt k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδ
    linarith
  have hlen := fixLay_length D a
  have hnum := disc_num hk (m := (D.fixLay a).length) (by omega)
  have hsi := hpos i
  have hsr := hpos inp.r_ref
  have hrowN : listVal (V (inp.reader i)) L / sv i ≤
      tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k := by
    rw [div_le_iff₀ hsi]; exact hrow
  have hrefN : OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) < listVal (V (refR inp)) L / sv inp.r_ref := by
    rw [lt_div_iff₀ hsr, ← hrd]
    rw [hrW, hFk] at hbig
    have e : OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) * sv inp.r_ref =
        OracleDensePrelim.Fm k * sv inp.r_ref / (8 * (k : ℝ) ^ 2) := by ring
    rw [e]; exact hbig
  linarith

end MErr

/-! ## Part 10: Stages with early returns -/

section Stages

variable {n k : ℕ}

/-- A stage that may return a verified outcome early. -/
abbrev ExD (n k : ℕ) (α : Type) := RWTree n (Except (EnclosedLevelOutcome k) α)

/-- Postcondition of a stage: `Q` on an early outcome, `P` on a continuation value. -/
def PostD {α : Type} (Q : EnclosedLevelOutcome k → Prop) (P : α → Prop) :
    Except (EnclosedLevelOutcome k) α → Prop
  | .error o => Q o
  | .ok a => P a

/-- Run the next stage unless the first returned early. -/
def bindD {α β : Type} (t : ExD n k α) (f : α → ExD n k β) : ExD n k β :=
  t.bind fun r => match r with
    | .error o => .pure (.error o)
    | .ok a => f a

/-- A stage without early outcomes. -/
def okD {α : Type} (t : RWTree n α) : ExD n k α := t.map .ok

theorem specD_bind {V : Fin n → CakeValuation} {α β : Type} {Q : EnclosedLevelOutcome k → Prop}
    {PA : α → Prop} {PB : β → Prop} {q₁ q₂ : ℕ} {t : ExD n k α} {f : α → ExD n k β}
    (h₁ : SpecDep V (fun r q => q ≤ q₁ ∧ PostD Q PA r) t)
    (h₂ : ∀ a, PA a → SpecDep V (fun r q => q ≤ q₂ ∧ PostD Q PB r) (f a)) :
    SpecDep V (fun r q => q ≤ q₁ + q₂ ∧ PostD Q PB r) (bindD t f) := by
  refine h₁.bind fun r m₁ ⟨hm₁, hr⟩ => ?_
  rcases r with o | a
  · exact .pure ⟨by omega, hr⟩
  · exact (h₂ a hr).mono fun y m₂ ⟨hm₂, hy⟩ => ⟨by omega, hy⟩

theorem specD_ok {V : Fin n → CakeValuation} {α : Type} {Q : EnclosedLevelOutcome k → Prop}
    {PA : α → Prop} {q : ℕ} {t : RWTree n α} (h : RWTree.Spec V PA q t) :
    SpecDep V (fun r m => m ≤ q ∧ PostD Q PA r) (okD (k := k) t) :=
  (SpecDep.of_spec h).map fun _ _ ⟨ha, hm⟩ => ⟨hm, ha⟩

theorem specD_pure {V : Fin n → CakeValuation} {α : Type} {Q : EnclosedLevelOutcome k → Prop}
    {PA : α → Prop} {q : ℕ} {a : α} (h : PA a) :
    SpecDep V (fun r m => m ≤ q ∧ PostD Q PA r) (.pure (.ok a) : ExD n k α) :=
  .pure ⟨Nat.zero_le _, h⟩

theorem specD_exit {V : Fin n → CakeValuation} {α : Type} {Q : EnclosedLevelOutcome k → Prop}
    {PA : α → Prop} {q : ℕ} {o : EnclosedLevelOutcome k} (h : Q o) :
    SpecDep V (fun r m => m ≤ q ∧ PostD Q PA r) (.pure (.error o) : ExD n k α) :=
  .pure ⟨Nat.zero_le _, h⟩

theorem specD_mono {V : Fin n → CakeValuation} {α : Type} {Q : EnclosedLevelOutcome k → Prop}
    {PA : α → Prop} {q q' : ℕ} {t : ExD n k α}
    (h : SpecDep V (fun r m => m ≤ q ∧ PostD Q PA r) t) (hq : q ≤ q') :
    SpecDep V (fun r m => m ≤ q' ∧ PostD Q PA r) t :=
  h.mono fun _ _ ⟨h1, h2⟩ => ⟨h1.trans hq, h2⟩

end Stages

/-! ## Part 11: Reading and testing the fixed holdings -/

section FixRead

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

open Classical in
/-- The readings of the fixed pieces of layout `a`: every piece of title `t` in every incoming
class of `t`, and in the reference. -/
noncomputable def fixKeys (D : LD k) (a : Fin 2) : List (Fin k × CakeSlot) :=
  (List.finRange k).flatMap fun t =>
    ((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).flatMap fun r =>
      (D.fixG a t).map fun S => (r, S)

lemma mem_fixKeys {D : LD k} {a : Fin 2} {t : Fin k} {S : CakeSlot} (hS : S ∈ D.fixG a t)
    {r : Fin k} (hr : r ∈ OracleDensePrelim.readerReps inp t ∨ r = inp.r_ref) :
    (r, S) ∈ fixKeys inp D a := by
  classical
  unfold fixKeys
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_flatMap.mpr ⟨r, ?_, ?_⟩⟩
  · rcases hr with hr | hr
    · exact List.mem_append_left _ (Finset.mem_toList.mpr hr)
    · exact List.mem_append_right _ (by simp [hr])
  · exact List.mem_map.mpr ⟨S, hS, rfl⟩

open Classical in
/-- **Read the fixed pieces of both layouts.** -/
noncomputable def fixRead (D : LD k) : RWTree n (Fin k × CakeSlot → ℝ) :=
  OracleDenseStockPrelim.readKeys (fun x => inp.reader x.1) (fun x => x.2)
    (fixKeys inp D 0 ++ fixKeys inp D 1)

open Classical in
/-- The placed readings of layout `a` computed from the piece readings. -/
noncomputable def pvOf (D : LD k) (pv : Fin k × CakeSlot → ℝ) (a : Fin 2) (r t : Fin k) : ℝ :=
  ((D.fixG a t).map fun S => pv (r, S)).sum

/-- A failed piece test: an incoming class and the reference value a fixed piece differently. -/
def FixBad (sv : Fin k → ℝ) (D : LD k) (pv : Fin k × CakeSlot → ℝ) (x : Fin 2 × Fin k × Fin k × CakeSlot) :
    Prop :=
  x.2.2.1 ∈ OracleDensePrelim.readerReps inp x.2.1 ∧ x.2.2.2 ∈ D.fixG x.1 x.2.1 ∧
    OracleDensePrelim.δt k < |pv (x.2.2.1, x.2.2.2) / sv x.2.2.1 - pv (inp.r_ref, x.2.2.2) / sv inp.r_ref|

open Classical in
/-- **The piece tests**: a failed test is a discrepancy on the piece between the class and the
reference; otherwise the stage continues with the readings. -/
noncomputable def fixStage (sv : Fin k → ℝ) (D : LD k) : ExD n k (Fin k × CakeSlot → ℝ) :=
  (fixRead inp D).map fun pv =>
    if h : ∃ x, FixBad inp sv D pv x then
      .error (.discrepancy h.choose.2.2.2 h.choose.2.2.1 inp.r_ref)
    else .ok pv

variable {inp}

lemma fixKeys_length (D : LD k) (a : Fin 2) :
    (fixKeys inp D a).length ≤ ∑ t, ((OracleDensePrelim.readerReps inp t).card + 1) *
      (D.fixLay a).length := by
  classical
  unfold fixKeys
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [List.length_flatMap]
  have : ∀ r ∈ (OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref],
      ((D.fixG a t).map fun S => (r, S)).length ≤ (D.fixLay a).length := by
    intro r _
    rw [List.length_map]; exact fixG_length_le D a t
  calc (((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).map
        fun r => ((D.fixG a t).map fun S => (r, S)).length).sum ≤
      (((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).map
        fun _ => (D.fixLay a).length).sum := by
        apply List.sum_le_sum
        intro r hr
        exact this r hr
    _ = ((OracleDensePrelim.readerReps inp t).card + 1) * (D.fixLay a).length := by
        simp [List.sum_replicate, Finset.length_toList]
        ring

/-- What the piece stage guarantees: the readings, and every test passed. -/
def FixPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD k) (pv : Fin k × CakeSlot → ℝ) : Prop :=
  (∀ a, ∀ x ∈ fixKeys inp D a, pv x = (V (inp.reader x.1)).val x.2.toSet) ∧
    ∀ x, ¬ FixBad inp sv D pv x

theorem fixStage_spec {V : Fin n → CakeValuation} {j₀ : ℕ} {C_w : ℝ} (_hinp : inp.Valid j₀ V)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (D : LD k)
    (hsub : ∀ a t, ∀ S ∈ D.fixG a t, S.toSet ⊆ inp.W_slot.toSet) :
    SpecDep V (fun r q => q ≤ (fixKeys inp D 0).length + (fixKeys inp D 1).length ∧
      PostD (fun o => o.Sem C_w V inp) (FixPost V inp sv D) r) (fixStage inp sv D) := by
  classical
  unfold fixStage fixRead
  have h := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
    (fun x => x.2) (fixKeys inp D 0 ++ fixKeys inp D 1)
  rw [List.length_append] at h
  refine (SpecDep.of_spec h).map fun pv q ⟨hpv, hq⟩ => ⟨hq, ?_⟩
  split_ifs with hbad
  · obtain ⟨hr, hS, hgap⟩ := hbad.choose_spec
    set x := hbad.choose
    have hkey1 : (x.2.2.1, x.2.2.2) ∈ fixKeys inp D 0 ++ fixKeys inp D 1 := by
      rcases fin2_cases x.1 with h0 | h1
      · exact List.mem_append_left _ (mem_fixKeys inp (h0 ▸ hS) (Or.inl hr))
      · exact List.mem_append_right _ (mem_fixKeys inp (h1 ▸ hS) (Or.inl hr))
    have hkey2 : (inp.r_ref, x.2.2.2) ∈ fixKeys inp D 0 ++ fixKeys inp D 1 := by
      rcases fin2_cases x.1 with h0 | h1
      · exact List.mem_append_left _ (mem_fixKeys inp (h0 ▸ hS) (Or.inr rfl))
      · exact List.mem_append_right _ (mem_fixKeys inp (h1 ▸ hS) (Or.inr rfl))
    rw [hpv _ hkey1, hpv _ hkey2] at hgap
    refine ⟨hsub _ _ _ hS, ?_⟩
    rw [disc_eq, ← δt_eq_ypow]
    have e1 : inp.mval V x.2.2.1 inp.W_slot.toSet = sv x.2.2.1 := (hsv _).symm
    have e2 : inp.mval V inp.r_ref inp.W_slot.toSet = sv inp.r_ref := (hsv _).symm
    rw [e1, e2]
    exact hgap.le
  · push Not at hbad
    refine ⟨fun a x hx => ?_, fun x hx => ?_⟩
    · rcases fin2_cases a with rfl | rfl
      · exact hpv x (List.mem_append_left _ hx)
      · exact hpv x (List.mem_append_right _ hx)
    · exact hbad x hx

/-- After the piece stage, the tests of each layout pass and the placed readings are exact. -/
lemma FixPost.pass {V : Fin n → CakeValuation} {sv : Fin k → ℝ} {D : LD k}
    {pv : Fin k × CakeSlot → ℝ} (h : FixPost V inp sv D pv) (a : Fin 2) :
    PassFix V inp sv D a := by
  intro t r hr S hS
  have h1 := h.1 a (r, S) (mem_fixKeys inp hS (Or.inl hr))
  have h2 := h.1 a (inp.r_ref, S) (mem_fixKeys inp hS (Or.inr rfl))
  have h3 := h.2 (a, t, r, S)
  simp only [FixBad, not_and, not_lt] at h3
  have := h3 hr hS
  rw [h1, h2] at this
  exact this

lemma FixPost.pv_eq {V : Fin n → CakeValuation} {sv : Fin k → ℝ} {D : LD k}
    {pv : Fin k × CakeSlot → ℝ} (h : FixPost V inp sv D pv) (a : Fin 2) (t : Fin k) :
    ∀ r ∈ OracleDensePrelim.readerReps inp t,
      pvOf D pv a r t = listVal (V (inp.reader r)) (D.fixG a t) := by
  intro r hr
  unfold pvOf listVal
  congr 1
  refine List.map_congr_left fun S hS => ?_
  exact h.1 a (r, S) (mem_fixKeys inp hS (Or.inl hr))

end FixRead

/-! ## Part 12: The debit marks, the model check and the working-slot grants -/

section DebStages

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The working slot `W_a` of the layout data. -/
def LD.Wa (D : LD k) (a : Fin 2) : CakeSlot := atom D.S (.sp (wI a))

/-- The spare of `W_a`. -/
def LD.spare (D : LD k) (a : Fin 2) : CakeSlot := atom D.S (.sp (LD.spI a))

/-- **The debit marks of both layouts.** -/
noncomputable def debStage (sv : Fin k → ℝ) (D : LD k) (pv : Fin k × CakeSlot → ℝ) :
    RWTree n (Fin 2 → DRec k) :=
  (debTree inp sv (D.Wa 0) (pvOf D pv 0)).bind fun R0 =>
    (debTree inp sv (D.Wa 1) (pvOf D pv 1)).map fun R1 => ![R0, R1]

open Classical in
/-- **The model check of Section F.2.** If the reference model of some layout fails `ModelOK`,
the matched debit of some row is large in the reference measure. Its row and the reference read
the debit pieces, and a piece where they disagree is a discrepancy. -/
noncomputable def modelStage (sv : Fin k → ℝ) (D : LD k) (R : Fin 2 → DRec k) : ExD n k Unit :=
  if h : ∃ a, ¬ ModelOK inp sv (R a) then
    if h2 : ∃ i, (R h.choose).rW / (8 * (k : ℝ) ^ 2) <
        DRec.refDeb inp sv (R h.choose) i (inp.M₀ i) then
      (OracleDenseStockPrelim.readKeys (fun x : Fin k × CakeSlot => inp.reader x.1) (fun x => x.2)
        ((DRec.debits inp sv (D.Wa h.choose) (R h.choose) h2.choose (inp.M₀ h2.choose)).map
            (fun S => (h2.choose, S)) ++
          (DRec.debits inp sv (D.Wa h.choose) (R h.choose) h2.choose (inp.M₀ h2.choose)).map
            (fun S => (inp.r_ref, S)))).map fun vals =>
        if h3 : ∃ S ∈ DRec.debits inp sv (D.Wa h.choose) (R h.choose) h2.choose
            (inp.M₀ h2.choose), OracleDensePrelim.δt k <
              vals (inp.r_ref, S) / sv inp.r_ref - vals (h2.choose, S) / sv h2.choose then
          .error (.discrepancy h3.choose h2.choose inp.r_ref)
        else .error (.completed (fun _ => []) (Equiv.refl _))
    else .pure (.error (.completed (fun _ => []) (Equiv.refl _)))
  else .pure (.ok ())

/-- **The working-slot grants.** The reference buyer cuts each `W_a` into consecutive grants of
reference value `wFrac l · v_r(W_a)`. -/
noncomputable def wgStage (sv : Fin k → ℝ) (D : LD k) (R : Fin 2 → DRec k) :
    RWTree n (Fin 2 → Fin k → CakeSlot) :=
  (OracleLastEnclosed.cutGrantSlots (refR inp) (fun l => wFrac inp sv (R 0) l * (R 0).rW)
      (D.Wa 0)).bind fun g0 =>
    (OracleLastEnclosed.cutGrantSlots (refR inp) (fun l => wFrac inp sv (R 1) l * (R 1).rW)
      (D.Wa 1)).map fun g1 => ![g0, g1]

/-- **The audiences read the working-slot grants.** -/
noncomputable def wReadStage (g : Fin 2 → Fin k → CakeSlot) :
    RWTree n (Fin 2 → Fin k → Fin k → ℝ) :=
  (OracleDenseStockPrelim.readGrid inp.reader (fun l => [g 0 l])
      (OracleDenseStockPrelim.auditPairs inp)).bind fun t0 =>
    (OracleDenseStockPrelim.readGrid inp.reader (fun l => [g 1 l])
      (OracleDenseStockPrelim.auditPairs inp)).map fun t1 => ![t0, t1]

/-- The open tables of the two layouts. -/
noncomputable def openTbl (D : LD k) (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (a : Fin 2) (i t : Fin k) : ℝ :=
  inp.A_mod i t + pvOf D pv a (OracleDenseStockPrelim.rep inp i) t +
    tw a (OracleDenseStockPrelim.rep inp i) t

end DebStages

section DebStageSpecs

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

theorem debStage_spec (_hinp : inp.Valid j₀ V) {D : LD k} {pv : Fin k × CakeSlot → ℝ}
    (hfix : FixPost V inp sv D pv)
    (hW : ∀ a i, 0 < (V (inp.reader i)).val (D.Wa a).toSet) :
    RWTree.Spec V (fun R => ∀ a, DRec.Valid inp V sv (D.Wa a) (D.fixG a) (R a))
      (debBudget inp sv + debBudget inp sv) (debStage inp sv D pv) := by
  unfold debStage
  refine (debTree_spec inp V sv (D.Wa 0) (D.fixG 0) (pvOf D pv 0) (hfix.pv_eq 0)
    (hW 0)).bind fun R0 h0 => ?_
  refine (debTree_spec inp V sv (D.Wa 1) (D.fixG 1) (pvOf D pv 1) (hfix.pv_eq 1)
    (hW 1)).map fun R1 h1 => ?_
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact h0
  · exact h1

/-- The data under which the model check is analyzed. -/
structure ModelCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD k) (R : Fin 2 → DRec k) (φ vR : ℝ) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S
  hPr : D.P.r_ref = inp.r_ref
  hFk : D.P.F = OracleDensePrelim.Fm k
  hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
    baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref
  hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref
  hlo : listVal (V (refR inp)) (lo D.S D.W) = φ * sv inp.r_ref
  pass : ∀ a, PassFix V inp sv D a
  hnf : D.S.numForeground ≤ k
  hR : ∀ a, DRec.Valid inp V sv (D.Wa a) (D.fixG a) (R a)
  hW : ∀ a i, 0 < (V (inp.reader i)).val (D.Wa a).toSet
  W_eq : D.W = inp.W_slot

lemma ModelCtx.rW_eq {D : LD k} {R : Fin 2 → DRec k} {φ vR : ℝ} (hc : ModelCtx V inp sv D R φ vR) (a : Fin 2) :
    (R a).rW = D.P.F * sv inp.r_ref := by
  rw [(hc.hR a).rW_eq]; exact ref_W hc.hpos hc.stock hc.hPr a

lemma ModelCtx.rW_pos (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {φ vR : ℝ}
    (hc : ModelCtx V inp sv D R φ vR) (a : Fin 2) : 0 < (R a).rW := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  rw [hc.rW_eq, hc.hFk]
  exact mul_pos (OracleDensePrelim.Fm_pos hk) (hc.hpos _)

/-- **Section F.2's check never fails silently**: if a model fails `ModelOK`, some matched debit
of `M₀` is large in the reference measure. -/
theorem big_debit_of_not_ok (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {φ vR : ℝ}
    (hc : ModelCtx V inp sv D R φ vR) {a : Fin 2} (hbad : ¬ ModelOK inp sv (R a)) :
    ∃ i, (R a).rW / (8 * (k : ℝ) ^ 2) < DRec.refDeb inp sv (R a) i (inp.M₀ i) := by
  by_contra hno
  push Not at hno
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hrW := hc.rW_pos hinp a
  have hτ : ∀ i, DRec.refDeb inp sv (R a) i (inp.M₀ i) ≤ (1 / (8 * (k : ℝ) ^ 2)) * (R a).rW := by
    intro i; have := hno i; rw [one_div_mul_eq_div]; exact this
  obtain ⟨hs, hm⟩ := model_small hinp (hc.hR a) (hc.hW a) hrW hinp.matching hτ
  apply hbad
  refine ⟨?_, fun i => ?_⟩
  · have : (k : ℝ) ^ 2 * (1 / (8 * (k : ℝ) ^ 2)) = 1 / 8 := by field_simp
    linarith
  · have h1 := hm i
    have : ((k : ℝ) + 1) * (1 / (8 * (k : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 : ((k : ℝ) + 1) * (1 / (8 * (k : ℝ) ^ 2)) * (R a).rW ≤ (R a).rW := by
      nlinarith
    linarith

/-- The model stage either returns a discrepancy or certifies `ModelOK` in both layouts. -/
theorem modelStage_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {φ vR : ℝ}
    (hc : ModelCtx V inp sv D R φ vR) :
    SpecDep V (fun r q => q ≤ 10 ∧ PostD (fun o => o.Sem C_w V inp)
      (fun _ => ∀ a, ModelOK inp sv (R a)) r) (modelStage inp sv D R) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold modelStage
  split_ifs with h h2
  · set a := h.choose
    set i := h2.choose
    have hi := h2.choose_spec
    set L := DRec.debits inp sv (D.Wa a) (R a) i (inp.M₀ i)
    have hlen : L.length ≤ 5 := DRec.debits_length (hc.hR a) (hc.hW a) i (inp.M₀ i)
    have hspec := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
      (fun x => x.2) (L.map (fun S => (i, S)) ++ L.map (fun S => (inp.r_ref, S)))
    refine (SpecDep.of_spec hspec).map fun vals q ⟨hv, hq⟩ => ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_map] at hq; omega
    · have hex := debit_disc hinp hc.hsv hc.hpos hc.stock hc.hPr hc.hFk hc.hbase hc.hsg hc.hlo
        (hc.pass a) hc.hnf (hc.hR a) (hc.hW a) i hi
      have hval : ∀ S ∈ L, vals (inp.r_ref, S) = (V (refR inp)).val S.toSet ∧
          vals (i, S) = (V (inp.reader i)).val S.toSet := by
        intro S hS
        exact ⟨hv _ (List.mem_append_right _ (List.mem_map.mpr ⟨S, hS, rfl⟩)),
          hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨S, hS, rfl⟩))⟩
      have h3 : ∃ S ∈ L, OracleDensePrelim.δt k <
          vals (inp.r_ref, S) / sv inp.r_ref - vals (i, S) / sv i := by
        obtain ⟨S, hS, hgap⟩ := hex
        exact ⟨S, hS, by rw [(hval S hS).1, (hval S hS).2]; exact hgap⟩
      simp only [L] at h3
      rw [dite_eq_left h3]
      obtain ⟨hS, hgap⟩ := h3.choose_spec
      set S := h3.choose
      rw [(hval S hS).1, (hval S hS).2] at hgap
      refine ⟨?_, ?_⟩
      · have := DRec.debits_sub (hc.hR a) i (inp.M₀ i) S hS
        refine this.trans ?_
        have hsub := (hc.stock).hPubSub
        obtain ⟨r, -, hr⟩ := sp_eq_pub hc.stock (wI a)
        show (D.S.specialSlots.slotAt (wI a)).toSet ⊆ _
        rw [hr]; exact hsub r
      · rw [disc_eq, ← δt_eq_ypow]
        have e1 : inp.mval V i inp.W_slot.toSet = sv i := (hc.hsv _).symm
        have e2 : inp.mval V inp.r_ref inp.W_slot.toSet = sv inp.r_ref := (hc.hsv _).symm
        rw [e1, e2, abs_sub_comm]
        refine hgap.le.trans (le_abs_self _)
  · exact absurd (big_debit_of_not_ok hinp hc h.choose_spec) h2
  · push Not at h
    exact .pure ⟨Nat.zero_le _, h⟩

theorem wgStage_spec (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {φ vR : ℝ}
    (hc : ModelCtx V inp sv D R φ vR) (hok : ∀ a, ModelOK inp sv (R a)) :
    RWTree.Spec V (fun g => ∀ a, OracleLastEnclosed.IsGrantPartition (D.Wa a) (g a) ∧
      ∀ l, (V (refR inp)).val (g a l).toSet = wFrac inp sv (R a) l * (R a).rW)
      ((k - 1) + (k - 1)) (wgStage inp sv D R) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hsum : ∀ a, ∑ l, wFrac inp sv (R a) l * (R a).rW = (V (refR inp)).val (D.Wa a).toSet := by
    intro a
    rw [← Finset.sum_mul, sum_wFrac inp sv (R a) hk, one_mul, (hc.hR a).rW_eq]
  have hnn : ∀ a l, 0 ≤ wFrac inp sv (R a) l * (R a).rW := fun a l =>
    mul_nonneg (wFrac_nonneg hk (hok a) l) (hc.rW_pos hinp a).le
  unfold wgStage
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk (hnn 0) (hsum 0)).bind
    fun g0 h0 => ?_
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk (hnn 1) (hsum 1)).map
    fun g1 h1 => ?_
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact h0
  · exact h1

theorem wReadStage_spec (g : Fin 2 → Fin k → CakeSlot) :
    RWTree.Spec V (fun tw => ∀ a, ∀ p ∈ OracleDenseStockPrelim.auditPairs inp,
      tw a p.1 p.2 = listVal (V (inp.reader p.1)) [g a p.2])
      ((OracleDenseStockPrelim.auditPairs inp).length +
        (OracleDenseStockPrelim.auditPairs inp).length) (wReadStage inp g) := by
  have hlen : ∀ a : Fin 2, ((OracleDenseStockPrelim.auditPairs inp).map fun p =>
      ([g a p.2] : List CakeSlot).length).sum = (OracleDenseStockPrelim.auditPairs inp).length := by
    intro a; simp
  unfold wReadStage
  have h0 := OracleDenseStockPrelim.readGrid_spec V inp.reader (fun l => [g 0 l])
    (OracleDenseStockPrelim.auditPairs inp)
  have h1 := OracleDenseStockPrelim.readGrid_spec V inp.reader (fun l => [g 1 l])
    (OracleDenseStockPrelim.auditPairs inp)
  rw [hlen 0] at h0
  rw [hlen 1] at h1
  refine h0.bind fun t0 ht0 => ?_
  refine h1.map fun t1 ht1 => ?_
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact ht0
  · exact ht1

end DebStageSpecs

/-! ## Part 13: The open tables and the signed witnesses -/

section Tables

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma listVal_perm' {v : CakeValuation} {L L' : List CakeSlot} (h : L.Perm L') :
    listVal v L = listVal v L' := by
  unfold listVal; exact (h.map _).sum_eq

lemma grantsOf_sublist (L : Lay k) (t : Fin k) : (L.grantsOf t).Sublist L.slots := by
  unfold Lay.grantsOf Lay.slots
  exact (List.filter_sublist).map _

/-- In a physical layout, the grant of a title has the value of its pieces. -/
lemma mval_grantsOf {W : Set ℝ} {L : Lay k} (hL : Lay.Phys W L) (v : CakeValuation) (t : Fin k) :
    v.val (TK.slotListSet (L.grantsOf t)) = listVal v (L.grantsOf t) :=
  TK.val_slotListSet_eq_sum v _ (hL.pw.sublist (grantsOf_sublist L t))

/-- **The tables are the scores of the source layouts** on the open edges. -/
theorem openTbl_eq (hinp : inp.Valid j₀ V) {D : LD k}
    (hcut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V)
    {pv : Fin k × CakeSlot → ℝ} (hfix : FixPost V inp sv D pv) {tw : Fin 2 → Fin k → Fin k → ℝ}
    (htw : ∀ a, ∀ p ∈ OracleDenseStockPrelim.auditPairs inp,
      tw a p.1 p.2 = listVal (V (inp.reader p.1)) [D.wg a p.2])
    (a : Fin 2) {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) :
    openTbl inp D pv tw a i t = inp.score V (D.srcL a).grantsOf i t ∧
      openTbl inp D pv tw a i t = inp.A_mod i t + listVal (V (inp.reader i)) (D.fixG a t) +
        (V (inp.reader i)).val (D.wg a t).toSet := by
  have hph := D.srcL_phys hcut a
  have hW : D.W = inp.W_slot := hcut.W_eq
  have hrep := OracleDenseStockPrelim.rep_mem_readerReps inp hit
  have hrd := OracleDenseStockPrelim.reader_rep hinp i
  have h1 : pvOf D pv a (OracleDenseStockPrelim.rep inp i) t =
      listVal (V (inp.reader i)) (D.fixG a t) := by
    rw [hfix.pv_eq a t _ hrep, hrd]
  have h2 : tw a (OracleDenseStockPrelim.rep inp i) t = (V (inp.reader i)).val (D.wg a t).toSet := by
    rw [htw a (OracleDenseStockPrelim.rep inp i, t)
      ((OracleDenseStockPrelim.mem_auditPairs inp).mpr hrep), hrd]
    simp [listVal]
  have hval : openTbl inp D pv tw a i t = inp.A_mod i t +
      listVal (V (inp.reader i)) (D.fixG a t) + (V (inp.reader i)).val (D.wg a t).toSet := by
    unfold openTbl; rw [h1, h2]
  refine ⟨?_, hval⟩
  rw [hval]
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [mval_grantsOf hph, listVal_perm' (D.srcL_grantsOf a t), listVal_append]
  simp [listVal]
  ring

end Tables

section WitStage

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The excess of row `i` in layout `a` beyond its old-price error. -/
noncomputable def excess (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k)
    (b : Fin k → ℝ) (a : Fin 2) (i : Fin k) : ℝ :=
  inp.G.rowShortfall (A a) (M a) i - b i

/-- The layout of the larger excess. -/
noncomputable def bestA (E : Fin 2 → Fin k → ℝ) (i : Fin k) : Fin 2 := if E 1 i ≤ E 0 i then 0 else 1

lemma le_bestA (E : Fin 2 → Fin k → ℝ) (a : Fin 2) (i : Fin k) : E a i ≤ E (bestA E i) i := by
  unfold bestA
  split_ifs with h
  · rcases fin2_cases a with rfl | rfl
    · exact le_rfl
    · exact h
  · push Not at h
    rcases fin2_cases a with rfl | rfl
    · exact h.le
    · exact le_rfl

open Classical in
/-- A rival attaining the shortfall of row `i`. -/
noncomputable def rival (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (i : Fin k) : Fin k :=
  if h : (inp.G.neighbors i).Nonempty then
    (Finset.exists_mem_eq_sup' h (fun l => A i l - A i (M i))).choose
  else M i

lemma rival_spec (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (i : Fin k)
    (h : (inp.G.neighbors i).Nonempty) :
    (i, rival inp A M i) ∈ inp.G.edges ∧
      inp.G.rowShortfall A M i = A i (rival inp A M i) - A i (M i) := by
  classical
  unfold rival
  rw [dite_eq_left h]
  obtain ⟨hmem, heq⟩ := (Finset.exists_mem_eq_sup' h (fun l => A i l - A i (M i))).choose_spec
  refine ⟨BipOpenGraph.mem_neighbors.mp hmem, ?_⟩
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left h]
  exact heq

/-- The two lists of a row's comparison in layout `a` against the rival `t`. -/
noncomputable def lstL (sv : Fin k → ℝ) (D : LD k) (R : DRec k) (a : Fin 2) (i t : Fin k) :
    List CakeSlot :=
  DRec.debits inp sv (D.Wa a) R i t ++ [D.wg a (Mopt inp sv R i)]

noncomputable def lstR (sv : Fin k → ℝ) (D : LD k) (R : DRec k) (a : Fin 2) (i t : Fin k) :
    List CakeSlot :=
  DRec.debits inp sv (D.Wa a) R i (Mopt inp sv R i) ++ [D.wg a t]

/-- The empty slot at the left end of a host. -/
def emptyAt (H : CakeSlot) : CakeSlot := H.prefixAt H.leftEnd

/-- **The witness of a row**: if the larger excess is positive, align the two lists of its
comparison against the rival inside `W_a` and separate the pair onto the spare. -/
noncomputable def witStep (sv : Fin k → ℝ) (D : LD k) (R : Fin 2 → DRec k)
    (A : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k) : RWTree n (CakeSlot × CakeSlot) :=
  let E := excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv)
  let a := bestA E i
  let t := rival inp (A a) (Mopt inp sv (R a)) i
  if 0 < E a i then
    auditE (refR inp) (inp.reader i) (D.Wa a) (D.spare a) (lstL inp sv D (R a) a i t)
      (lstR inp sv D (R a) a i t)
  else .pure (emptyAt (D.Wa a), emptyAt (D.spare a))

/-- **The witness stage**: one witness per row. -/
noncomputable def witStage (sv : Fin k → ℝ) (D : LD k) (R : Fin 2 → DRec k)
    (A : Fin 2 → Fin k → Fin k → ℝ) : RWTree n (Fin k → CakeSlot × CakeSlot) :=
  runFin k (witStep inp sv D R A)

end WitStage

section WitSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- Everything the layout stage records before the witnesses. -/
structure TblCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD k) (R : Fin 2 → DRec k) (pv : Fin k × CakeSlot → ℝ)
    (tw : Fin 2 → Fin k → Fin k → ℝ) (φ vR : ℝ) : Prop where
  model : ModelCtx V inp sv D R φ vR
  ok : ∀ a, ModelOK inp sv (R a)
  cut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
  wg_ref : ∀ a l, (V (refR inp)).val (D.wg a l).toSet = wFrac inp sv (R a) l * (R a).rW
  fix : FixPost V inp sv D pv
  tw_eq : ∀ a, ∀ p ∈ OracleDenseStockPrelim.auditPairs inp,
    tw a p.1 p.2 = listVal (V (inp.reader p.1)) [D.wg a p.2]

lemma wI_ne_spI (a : Fin 2) : AIdx.sp (k := k) (nf := 0) (wI a) ≠ AIdx.sp (LD.spI a) := by
  fin_cases a <;> simp [wI, LD.spI]

lemma Wa_spare_disj {B : EntranceBank n (Fin k)} {D : LD k}
    (hS : PreparedStockValid B V D.P D.S) (a : Fin 2) :
    Disjoint (D.Wa a).toSet (D.spare a).toSet := by
  refine atom_disj hS ?_
  intro h
  have := AIdx.sp.inj h
  fin_cases a <;> simp [wI, LD.spI] at this

/-- The tables of a recorded layout: score after the fixed placements plus the grant of `W_a`. -/
lemma tbl_sc (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {pv tw} {φ vR : ℝ}
    (hc : TblCtx V inp sv D R pv tw φ vR) (a : Fin 2) {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) :
    openTbl inp D pv tw a i t =
      DRec.sc inp (R a) i t + (V (inp.reader i)).val (D.wg a t).toSet := by
  rw [(openTbl_eq hinp hc.cut hc.fix hc.tw_eq a hit).2]
  unfold DRec.sc
  rw [(hc.model.hR a).PV_eq t _ (OracleDenseStockPrelim.rep_mem_readerReps inp hit),
    OracleDenseStockPrelim.reader_rep hinp]

/-- What the witness of row `i` guarantees. -/
def WitPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD k) (R : Fin 2 → DRec k) (A : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k)
    (XY : CakeSlot × CakeSlot) : Prop :=
  XY.1.toSet ⊆ (D.Wa (bestA (excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv)) i)).toSet ∧
  XY.2.toSet ⊆ (D.spare (bestA (excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv)) i)).toSet ∧
  (V (refR inp)).val XY.1.toSet = (V (refR inp)).val XY.2.toSet ∧
  max 0 (excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv)
      (bestA (excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv)) i) i) ≤
    152 * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet|

lemma emptyAt_toSet (H : CakeSlot) : (emptyAt H).toSet = ∅ :=
  OracleLastFineLayout.prefixAt_left_toSet H

lemma emptyAt_sub (H : CakeSlot) : (emptyAt H).toSet ⊆ H.toSet := by
  rw [emptyAt_toSet]; exact Set.empty_subset _

theorem witStep_spec (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {pv tw} {φ vR : ℝ}
    (hc : TblCtx V inp sv D R pv tw φ vR) (i : Fin k) :
    RWTree.Spec V (WitPost V inp sv D R (openTbl inp D pv tw) i) 130
      (witStep inp sv D R (openTbl inp D pv tw) i) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  dsimp only [witStep, WitPost]
  generalize hA : openTbl inp D pv tw = A
  generalize hE : excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv) = E
  generalize ha : bestA E i = a
  have hMi : (i, Mopt inp sv (R a) i) ∈ inp.G.edges := (Mopt_spec (sv := sv) (R := R a) hinp).1 i
  have hne : (inp.G.neighbors i).Nonempty :=
    ⟨Mopt inp sv (R a) i, BipOpenGraph.mem_neighbors.mpr hMi⟩
  obtain ⟨ht, hsh⟩ := rival_spec inp (A a) (Mopt inp sv (R a)) i hne
  generalize htd : rival inp (A a) (Mopt inp sv (R a)) i = t at ht hsh ⊢
  split_ifs with hpos
  · have hm := hc.model
    obtain ⟨hcmp, hμ⟩ := lists_compare hinp (hm.hR a) (hm.hW a) hm.hsv (hm.rW_pos hinp a)
      (hc.wg_ref a) ht ((hc.ok a).2 i)
    have hAt := tbl_sc hinp hc a ht
    have hAM := tbl_sc hinp hc a hMi
    rw [hA] at hAt hAM
    have hEeq : E a i = A a i t - A a i (Mopt inp sv (R a) i) - bErr inp sv i := by
      rw [← hE]
      show inp.G.rowShortfall (A a) (Mopt inp sv (R a)) i - bErr inp sv i = _
      rw [hsh]
    have hgap : E a i ≤ listVal (V (inp.reader i)) (lstR inp sv D (R a) a i t) -
        listVal (V (inp.reader i)) (lstL inp sv D (R a) a i t) := by
      rw [hEeq, hAt, hAM]
      unfold lstR lstL
      linarith
    have hlenL : (lstL inp sv D (R a) a i t).length ≤ 6 := by
      unfold lstL
      rw [List.length_append, List.length_singleton]
      have := DRec.debits_length (hm.hR a) (hm.hW a) i t
      omega
    have hlenR : (lstR inp sv D (R a) a i t).length ≤ 6 := by
      unfold lstR
      rw [List.length_append, List.length_singleton]
      have := DRec.debits_length (hm.hR a) (hm.hW a) i (Mopt inp sv (R a) i)
      omega
    have hsubW : ∀ l, (D.wg a l).toSet ⊆ (D.Wa a).toSet := fun l => (hc.cut.wg a).1 l
    have hL : ∀ S ∈ lstL inp sv D (R a) a i t, S.toSet ⊆ (D.Wa a).toSet := by
      intro S hS
      unfold lstL at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact DRec.debits_sub (hm.hR a) i t S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hR' : ∀ S ∈ lstR inp sv D (R a) a i t, S.toSet ⊆ (D.Wa a).toSet := by
      intro S hS
      unfold lstR at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact DRec.debits_sub (hm.hR a) i (Mopt inp sv (R a) i) S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hdisj := Wa_spare_disj hm.stock a
    have hfit : (V (refR inp)).val (D.Wa a).toSet / 2 ≤ (V (refR inp)).val (D.spare a).toSet := by
      obtain ⟨hsp, -⟩ := ref_atom hm.hpos hm.stock hm.hPr
      unfold LD.Wa LD.spare
      rw [hsp, hsp]
      have : 0 ≤ D.P.F * sv inp.r_ref := by
        rw [hm.hFk]; exact mul_nonneg (OracleDensePrelim.Fm_pos hk).le (hm.hpos _).le
      linarith
    have hv : ((lstL inp sv D (R a) a i t).map fun S => (V (inp.reader i)).val S.toSet).sum <
        ((lstR inp sv D (R a) a i t).map fun S => (V (inp.reader i)).val S.toSet).sum := by
      have := hgap; unfold listVal at this; linarith
    have hspec := auditE_spec V (refR inp) (inp.reader i) (D.Wa a) (D.spare a) hdisj hfit
      (lstL inp sv D (R a) a i t) (lstR inp sv D (R a) a i t) hL hR' hμ hv
    have hcost : auditECost ((lstL inp sv D (R a) a i t).length +
        (lstR inp sv D (R a) a i t).length) ≤ 130 := by
      unfold auditECost; omega
    refine (hspec.mono_budget hcost).mono_post fun XY ⟨h1, h2, h3, h4⟩ => ?_
    unfold WitPost
    rw [hE, ha]
    refine ⟨h1, h2, h3, ?_⟩
    rw [max_eq_right hpos.le]
    have hlen : (((lstL inp sv D (R a) a i t).length + (lstR inp sv D (R a) a i t).length : ℕ) :
        ℝ) ≤ 12 := by
      have : (lstL inp sv D (R a) a i t).length + (lstR inp sv D (R a) a i t).length ≤ 12 := by
        omega
      exact_mod_cast this
    generalize ((lstL inp sv D (R a) a i t).length + (lstR inp sv D (R a) a i t).length : ℕ) = len
      at hlen h4
    have hden : (0 : ℝ) < 2 * (6 * (len : ℝ) + 4) := by positivity
    have hden' : 2 * (6 * (len : ℝ) + 4) ≤ 152 := by linarith
    have hgap' : E a i ≤ ((lstR inp sv D (R a) a i t).map fun S => (V (inp.reader i)).val S.toSet).sum -
        ((lstL inp sv D (R a) a i t).map fun S => (V (inp.reader i)).val S.toSet).sum := by
      unfold listVal at hgap; exact hgap
    rw [div_le_iff₀ hden] at h4
    have habs := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
    nlinarith
  · refine .pure ?_
    unfold WitPost
    rw [hE, ha]
    refine ⟨emptyAt_sub _, emptyAt_sub _, ?_, ?_⟩
    · show (V (refR inp)).val (emptyAt (D.Wa a)).toSet = (V (refR inp)).val (emptyAt (D.spare a)).toSet
      rw [emptyAt_toSet, emptyAt_toSet]
    · push Not at hpos
      rw [max_eq_left hpos]
      positivity

theorem witStage_spec (hinp : inp.Valid j₀ V) {D : LD k} {R : Fin 2 → DRec k} {pv tw} {φ vR : ℝ}
    (hc : TblCtx V inp sv D R pv tw φ vR) :
    RWTree.Spec V (fun res => ∀ i, WitPost V inp sv D R (openTbl inp D pv tw) i (res i))
      (130 * k) (witStage inp sv D R (openTbl inp D pv tw)) := by
  have h := spec_runFin (V := V) k (fun i => WitPost V inp sv D R (openTbl inp D pv tw) i)
    (fun _ => 130) (witStep inp sv D R (openTbl inp D pv tw)) (fun i => witStep_spec hinp hc i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold witStage
  rw [mul_comm]
  exact h

end WitSpec

/-! ## Part 14: The calibrated exits of comparable stock and of a null reserve

These are the exits of `OracleEncBotLay` (`compCallback`, `nullCallback`) on the new layouts. The
recorded facts they need (`CoreD`) are those of `EncLayReady.Core` except the fixed matching and
the equal working-slot grants: here each layout has its own matching and its grants carry the
model's subsidies. At the calibrated outcome the row shortfall of layout `0` is at most
`D_i + b_i ≤ 200 t c_i`. -/

/-- The recorded facts of a hand-off that the calibrated exits use. -/
structure CoreD {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : EncLayReady n K k) : Prop where
  W_eq : st.W = inp.W_slot
  d_eq : st.d = inp.depot
  sv_eq : ∀ i, st.sv i = inp.mval V i inp.W_slot.toSet
  P_k : st.P.k = k
  P_m : st.P.m = OracleEncBotFull.mH K
  P_frame : st.P.G = inp.G ∧ st.P.r_ref = inp.r_ref ∧ st.P.d_dep = inp.depot
  P_prec : st.P.q = OracleLastStep1.lastQ k ∧ st.P.η = OracleLastStep1.lastEta k ∧
    st.P.δ_raw = OracleLastStep1.lastDelta k
  stock_valid : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot st.sv) V st.P st.stock
  case_eq : st.case = layCase st.stock
  mode_eq : st.mode = modeOf st.case
  C_opt_eq : st.C_opt = if st.stock.kind = .equal then none else some st.stock.C0
  cVal_eq : ∀ i, st.cVal i = inp.mval V i st.stock.C0.toSet
  base_part : OracleLastEnclosed.IsGrantPartition (atom st.stock .baseR) st.base
  sg_part : ∀ a, OracleLastEnclosed.IsGrantPartition (atom st.stock (.sp (tI a))) (st.sg a)
  wg_part : ∀ a, OracleLastEnclosed.IsGrantPartition (atom st.stock (.sp (wI a))) (st.wg a)
  cmp_iff : st.cmp = true ↔ st.case = .comparable
  front_eq : ∀ hk : 1 ≤ k, st.front = @compFront k ⟨⟨0, hk⟩⟩ inp.G _
    (fun s i => st.PC s i - st.QC s i) st.P.η
  matching : inp.G.IsPerfectMatching st.M
  tables : ∀ a i t, (i, t) ∈ inp.G.edges → st.A a i t = inp.score V (st.hold a) i t
  fg_eq : ∀ i s, st.fg i s =
    (inp.mval V i (st.stock.fgLeft s).toSet, inp.mval V i (st.stock.fgRight s).toSet)

/-- The constant of the calibrated outcome on the new layouts: `D_i + b_i ≤ 200 t c_i`. -/
noncomputable def C_cal2 : ℝ := 200

section Numerics2

variable {k : ℕ}

lemma ccal2_comp_le (hk : 1 ≤ k) : C_cal2 * ypow k 415 ≤ ypow k 22 := by
  unfold C_cal2
  rw [ypow_add' k (show 22 + 393 = 415 by norm_num)]
  have h1 : ypow k 393 ≤ ypow k 1 := ypow_anti hk (by norm_num)
  have h2 := ypow_one_le hk
  have h3 := (ypow_pos hk 22).le
  have h4 : 200 * ypow k 393 ≤ 1 := by linarith
  nlinarith

lemma comp_num2 (hk : 1 ≤ k) {nf : ℕ} (hnf : nf ≤ k) :
    (k : ℝ) * ((k : ℝ) * (C_cal2 * ypow k 415 + 2 * nf * (2 * ypow k 498)) +
      ypow k 1411 / (2 * k)) ≤ 1 / 4 := by
  have h := comp_num hk hnf
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (k : ℝ) * ((k : ℝ) * (C_cal2 * ypow k 415 + 2 * nf * (2 * ypow k 498)) +
      ypow k 1411 / (2 * k)) = (k : ℝ) * ((k : ℝ) * (C_cal * ypow k 415 +
        2 * nf * (2 * ypow k 498)) + ypow k 1411 / (2 * k)) + (k : ℝ) ^ 2 * (100 * ypow k 415) := by
    unfold C_cal2 C_cal; ring
  rw [e1]
  have h2 : (k : ℝ) ^ 2 * ypow k 415 ≤ 1 / 10000 := by
    rw [kpow_ypow hk (show 2 ≤ 415 by norm_num)]
    have := ypow_le_one hk (415 - 2)
    have h0 := (ypow_pos hk (415 - 2)).le
    nlinarith
  -- `comp_num` leaves room: redo it with the larger constant
  have hnfR : (nf : ℝ) ≤ k := by exact_mod_cast hnf
  have e2 : (k : ℝ) * ((k : ℝ) * (C_cal * ypow k 415 + 2 * nf * (2 * ypow k 498)) +
      ypow k 1411 / (2 * k)) =
      C_cal * ((k : ℝ) ^ 2 * ypow k 415) + 4 * nf * ((k : ℝ) ^ 2 * ypow k 498) +
        ypow k 1411 / 2 := by
    field_simp; ring
  rw [e2]
  have h3 : (nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) ≤ 1 / 1000 := by
    have e : (k : ℝ) ^ 3 * ypow k 498 = (1 / 1000) ^ 3 * ypow k 495 := kpow_ypow hk (by norm_num)
    have h5 := ypow_le_one hk 495
    have h6 : (nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) ≤ (k : ℝ) ^ 3 * ypow k 498 := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ypow k 498 := by have := (ypow_pos hk 498).le; positivity
      calc (nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) ≤ (k : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) :=
            mul_le_mul_of_nonneg_right hnfR this
        _ = (k : ℝ) ^ 3 * ypow k 498 := by ring
    rw [e] at h6
    have h7 := (ypow_pos hk 495).le
    nlinarith
  have h5 : ypow k 1411 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  unfold C_cal
  nlinarith

end Numerics2

section CoreFactsD

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

lemma CoreD.sv_pos (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (i : Fin k) : 0 < st.sv i := by
  rw [h.sv_eq]; exact hinp.mval_pos i

lemma CoreD.normVal (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (i : Fin k) (X : Set ℝ) :
    (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i X = inp.mval V i X / st.sv i :=
  OracleEncBotStep1.stockBank_normVal (fun a => h.sv_pos hinp a) i X

/-- A raw value is the normalized value times the recorded slot value. -/
lemma CoreD.mval_eq (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (i : Fin k) (X : Set ℝ) :
    inp.mval V i X = (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i X * st.sv i := by
  rw [h.normVal hinp, div_mul_cancel₀ _ (h.sv_pos hinp i).ne']

lemma CoreD.cVal_eq_b (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (i : Fin k) :
    st.cVal i = st.stock.bVal i * st.sv i := by
  rw [h.cVal_eq, h.mval_eq hinp, ← h.stock_valid.hbVal]

lemma CoreD.bVal_nonneg (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (i : Fin k) :
    0 ≤ st.stock.bVal i := by
  rw [h.stock_valid.hbVal, h.normVal hinp]
  exact div_nonneg ((V _).val_nonneg _) (h.sv_pos hinp i).le

lemma CoreD.cVal_nonneg (h : CoreD V inp st) (i : Fin k) : 0 ≤ st.cVal i := by
  rw [h.cVal_eq]; exact (V _).val_nonneg _

/-- Layout `a` and the reserve partition the working slot. -/
lemma CoreD.layOf_cover (h : CoreD V inp st) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    PwDisj ((layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces ++
        [st.stock.C0]) ∧
      TK.slotListSet ((layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces ++
        [st.stock.C0]) = inp.W_slot.toSet :=
  OracleEncBotLay.layOf_cover h.stock_valid h.base_part (h.sg_part a) (h.wg_part a) sP sQ

lemma CoreD.pieces_pw (h : CoreD V inp st) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    PwDisj (layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces :=
  (pwDisj_append_iff.mp (h.layOf_cover a sP sQ).1).1

/-- Any layout of the stock, with any arm sites, and the reserve form a `SlotCover`. -/
lemma CoreD.slotCover_C0 (h : CoreD V inp st) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    SlotCover inp.W_slot
      (layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).hold [st.stock.C0] :=
  OLay.slotCover (h.layOf_cover a sP sQ).1 (h.layOf_cover a sP sQ).2

lemma CoreD.lay_eq (h : CoreD V inp st) (a : Fin 2) :
    st.lay a = layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a (fun _ => st.d)
      st.siteQ := by
  unfold EncLayReady.lay; rw [h.W_eq]

lemma CoreD.layE_eq (h : CoreD V inp st) (e : Fin st.stock.numForeground → Bool) :
    st.layE e = layOf st.stock inp.W_slot st.d st.base (st.sg 0) (st.wg 0) 0
      (fun s => if e s then st.front s else st.d) (fun s => if e s then st.d else st.front s) := by
  unfold EncLayReady.layE; rw [h.W_eq]

/-- **Each layout and the held reserve partition the working slot.** -/
theorem CoreD.cover (h : CoreD V inp st) (a : Fin 2) :
    SlotCover inp.W_slot (st.hold a) st.rest := by
  have hc := h.slotCover_C0 a (fun _ => st.d) st.siteQ
  unfold EncLayReady.hold
  rw [h.lay_eq]
  unfold EncLayReady.rest
  rw [h.C_opt_eq]
  split_ifs with heq
  · have hC0 : st.stock.C0.toSet = ∅ := (h.stock_valid.hEqual heq).2.1
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    have hnil : TK.slotListSet (none : Option CakeSlot).toList = ∅ := by
      simp [TK.slotListSet]
    refine ⟨h1, List.Pairwise.nil, h3, fun _ => by rw [hnil]; exact Set.disjoint_empty _, ?_⟩
    rw [hnil, ← h5]
    simp [TK.slotListSet_singleton, hC0]
  · exact hc

end CoreFactsD
section CompSpecD

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- **The recorded scores of a comparable plan are the actual scores of the oriented layout.** -/
theorem comp_scOKD (h : CoreD V inp st) (hcmp : st.cmp = true) (hc : ∀ i, 0 < st.cVal i)
    {e : Fin st.stock.numForeground → Bool} {pl : LPlan k} (hpl : CompPlan inp st e pl)
    (hk : 0 < k) : ScOK V inp (compPayLay inp st hk e) pl := by
  intro a b hab
  rw [hpl.1 a b, c_mul_physPair hc, h.tables 0 a b hab]
  show _ = inp.score V (st.layE e).hold a b
  unfold EncLayReady.hold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [h.lay_eq, h.layE_eq]
  rw [val_hold_layOf_swap (V (inp.reader a)) st.stock inp.W_slot st.d st.base (st.sg 0) (st.wg 0) 0
    (fun _ => st.d) st.siteQ (fun s => if e s then st.front s else st.d)
    (fun s => if e s then st.d else st.front s) (h.pieces_pw 0 _ _) (h.pieces_pw 0 _ _) b]
  simp only [ownSum_armLay]
  have hfix : st.armsFixed a b = ∑ s, ((if st.d = b then
      (V (inp.reader a)).val (st.stock.fgLeft s).toSet else 0) +
      (if st.siteQ s = b then (V (inp.reader a)).val (st.stock.fgRight s).toSet else 0)) := by
    unfold EncLayReady.armsFixed
    refine Finset.sum_congr rfl fun s _ => ?_
    have hq : st.siteQ s = st.front s := by unfold EncLayReady.siteQ; rw [hcmp]; rfl
    rw [hq, h.fg_eq a s]
    dsimp only [EnclosedLevelInput.mval]
    rw [ite_comm_eq st.d b, ite_comm_eq (st.front s) b]
    ring
  have hE : ∑ s, ((if b = st.front s then (if e s then (st.fg a s).1 else (st.fg a s).2) else 0) +
      (if b = st.d then (if e s then (st.fg a s).2 else (st.fg a s).1) else 0)) =
      ∑ s, ((if (if e s then st.front s else st.d) = b then
        (V (inp.reader a)).val (st.stock.fgLeft s).toSet else 0) +
        (if (if e s then st.d else st.front s) = b then
          (V (inp.reader a)).val (st.stock.fgRight s).toSet else 0)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h.fg_eq a s]
    dsimp only [EnclosedLevelInput.mval]
    cases e s
    · simp only [Bool.false_eq_true, ite_false]
      rw [ite_comm_eq st.d b, ite_comm_eq (st.front s) b]
      ring
    · simp only [ite_true]
      rw [ite_comm_eq st.d b, ite_comm_eq (st.front s) b]
  rw [hfix, hE]
  ring

end CompSpecD

section CalSpecD

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- The shortfall of layout `0` in the recorded table is its actual shortfall. -/
lemma CoreD.rowShortfall_score (h : CoreD V inp st) (a : Fin 2) (i : Fin k) :
    inp.G.rowShortfall (inp.score V (st.hold a)) st.M i = st.D inp.G a i := by
  unfold EncLayReady.D
  exact OracleLastOpenPay.rowShortfall_congr_open (h.matching i)
    fun t ht => (h.tables a i t ht).symm

/-- **The saved account of a calibrated exit is valid**: layout `0` and the held reserve, whose
row shortfalls fit the division tolerance. -/
theorem savedAcct_validD (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (hne : st.stock.kind ≠ .equal)
    (hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i) :
    (savedAcct inp st).Valid V inp := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hrest : st.rest = [st.stock.C0] := by
    unfold EncLayReady.rest; rw [h.C_opt_eq, ite_eq_right hne]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.matching, ?_, ?_⟩
  · have hc := h.cover 0
    rw [hrest] at hc
    simpa [savedAcct, tailEntry] using hc
  · intro e he l
    simp only [savedAcct, List.mem_singleton] at he
    subst he; simp [tailEntry]
  · intro e he
    simp only [savedAcct, List.mem_singleton] at he
    subst he; rw [tailEntry_residual]; exact floor_le_one hk
  · intro e he
    simp only [savedAcct, List.mem_singleton] at he
    subst he; simp [tailEntry]
  · unfold savedAcct; rw [refundTitles_tail]; simp
  · intro a b hab hnot
    exact absurd hab hnot
  · intro a
    have hev : (savedAcct inp st).effVal V inp a = st.cVal a := by
      simp only [savedAcct, EnclosedAccount.effVal, effVal_tail]
      rw [h.cVal_eq]; rfl
    rw [hev]
    have hes : (savedAcct inp st).effScore V inp = inp.score V (st.hold 0) := by
      funext a l
      simp only [savedAcct, EnclosedAccount.effScore, refundVal_tail, add_zero]
    show inp.G.rowShortfall ((savedAcct inp st).effScore V inp) st.M a ≤ _
    rw [hes, h.rowShortfall_score 0 a]
    exact hD a

/-- **The payment layout of the comparable exit is valid.** -/
theorem compPayLay_validD (hinp : inp.Valid j₀ V) (h : CoreD V inp st)
    (hne : st.stock.kind ≠ .equal) (hc : ∀ i, 0 < st.cVal i)
    (hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i) (hk : 0 < k)
    (e : Fin st.stock.numForeground → Bool) : (compPayLay inp st hk e).Valid V inp := by
  have hk1 : 1 ≤ k := hk
  have hC0 : ∀ a, inp.mval V a (TK.slotListSet [st.stock.C0]) = st.cVal a := by
    intro a; rw [TK.slotListSet_singleton, h.cVal_eq]
  refine ⟨savedAcct_validD hinp h hne hD, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [compPayLay, savedAcct, EnclosedAccount.effVal, effVal_tail]
    have := hc a
    rw [h.cVal_eq] at this
    exact this
  · simp [compPayLay, savedAcct, TK.wslotSet, tailEntry]
  · show SlotCover inp.W_slot (st.layE e).hold [st.stock.C0]
    rw [h.layE_eq]
    exact h.slotCover_C0 0 _ _
  · intro a; exact (hC0 a).symm
  · show st.cVal inp.r_ref = inp.mval V inp.r_ref st.stock.C0.toSet
    exact h.cVal_eq _
  · show ypow k 40 * st.cVal inp.r_ref ≤ st.cVal inp.r_ref
    have := ypow_le_one hk1 40
    have := hc inp.r_ref
    nlinarith

/-- Pair scores in reserve units are normalized arm differences over the reserve share. -/
lemma CoreD.pairScore_eq (hinp : inp.Valid j₀ V) (h : CoreD V inp st) (hb : ∀ i, 0 < st.stock.bVal i)
    (s : Fin st.stock.numForeground) (i : Fin k) :
    st.PC s i - st.QC s i =
      ((OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i (st.stock.fgLeft s).toSet -
        (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i (st.stock.fgRight s).toSet) /
        st.stock.bVal i := by
  have hsv := h.sv_pos hinp i
  have hbi := hb i
  unfold EncLayReady.PC EncLayReady.QC
  rw [h.fg_eq i s, h.cVal_eq_b hinp i]
  dsimp only
  rw [h.mval_eq hinp i, h.mval_eq hinp i]
  field_simp

/-- In the comparable case the reserve values are positive. -/
lemma CoreD.cVal_pos_of_comparable (hinp : inp.Valid j₀ V) (h : CoreD V inp st)
    (hcase : st.case = .comparable) (i : Fin k) : 0 < st.cVal i := by
  rw [h.cVal_eq_b hinp i]
  have := (kind_of_layCase_comparable (h.case_eq ▸ hcase)).2 i
  exact mul_pos this (h.sv_pos hinp i)

/-- **A certified plan exists at the comparable calibrated exit.** -/
theorem compPlan_existsD (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    (h : CoreD V inp st) (hcase : st.case = .comparable)
    (hcal : ∀ i, st.D inp.G 0 i ≤ C_cal2 * st.mode.t_trig k * st.cVal i) :
    ∃ e pl, CompPlan inp st e pl := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hkind, hb⟩ := kind_of_layCase_comparable (h.case_eq ▸ hcase)
  have hS := h.stock_valid
  have hne : st.stock.kind ≠ .equal := by rw [hkind]; simp
  have hc := h.cVal_pos_of_comparable hinp hcase
  have hmode : st.mode.t_trig k = ypow k 415 := by rw [h.mode_eq, hcase]; rfl
  have hnfm : st.stock.numForeground = st.P.m := (hS.hNonemptyCutoff hne).2.2.1
  have hnf : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ st.stock.numForeground := by
    rw [hnfm, h.P_m]; exact le_rfl
  have hnfk : st.stock.numForeground ≤ k := by
    rw [hnfm]; have := st.P.hmk; rw [h.P_k] at this; exact this
  have hcomp := hS.hComparable hkind
  obtain ⟨hPq, hPη, -⟩ := h.P_prec
  -- the reference buyer reads both arms at `F`
  have href : ∀ s, st.PC s inp.r_ref - st.QC s inp.r_ref = 0 := by
    intro s
    rw [h.pairScore_eq hinp hb s]
    have h1 := (hS.hFgRef s).1
    have h2 := (hS.hFgRef s).2
    rw [h.P_frame.2.1] at h1 h2
    rw [h1, h2, sub_self, zero_div]
  have hrange : ∀ s, ∃ i₁ i₂ : Fin k,
      st.P.η ≤ (st.PC s i₂ - st.QC s i₂) - (st.PC s i₁ - st.QC s i₁) := by
    intro s
    have hw := (hcomp.2 s).2.1
    set w := st.stock.fgWitness s
    have hzw : st.P.η ≤ |st.PC s w - st.QC s w| := by
      rw [h.pairScore_eq hinp hb s, abs_div, abs_of_pos (hb w), le_div_iff₀ (hb w)]
      exact hw
    rcases le_or_gt 0 (st.PC s w - st.QC s w) with hpos | hneg
    · refine ⟨inp.r_ref, w, ?_⟩
      rw [href s, sub_zero]
      rwa [abs_of_nonneg hpos] at hzw
    · refine ⟨w, inp.r_ref, ?_⟩
      rw [href s, zero_sub]
      rwa [abs_of_neg hneg] at hzw
  have hzq : ∀ s i, |st.PC s i - st.QC s i| ≤ 2 * st.P.q := by
    intro s i
    rw [h.pairScore_eq hinp hb s, abs_div, abs_of_pos (hb i), div_le_iff₀ (hb i)]
    obtain ⟨h1, h2⟩ := (hcomp.2 s).1 i
    calc _ ≤ |(OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i
              (st.stock.fgLeft s).toSet - st.stock.wMedian i| +
            |st.stock.wMedian i - (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i
              (st.stock.fgRight s).toSet| := abs_sub_le _ _ _
      _ ≤ st.P.q * st.stock.bVal i + st.P.q * st.stock.bVal i := by
          rw [abs_sub_comm (st.stock.wMedian i)]; exact add_le_add h1 h2
      _ = 2 * st.P.q * st.stock.bVal i := by ring
  have hcls : ∀ a b, inp.cls a = inp.cls b → ∀ s,
      st.PC s a - st.QC s a = st.PC s b - st.QC s b := by
    intro a b hab s
    unfold EncLayReady.PC EncLayReady.QC
    rw [h.fg_eq a s, h.fg_eq b s, h.cVal_eq a, h.cVal_eq b]
    dsimp only
    rw [OracleEncBotFull.mval_eq_of_cls_eq hab, OracleEncBotFull.mval_eq_of_cls_eq (V := V) hab,
      OracleEncBotFull.mval_eq_of_cls_eq (V := V) hab]
  -- the fixed orientation is the recorded table in reserve units
  have hphys0 : physPairTable st.baseC st.PC st.QC st.front (fun _ => st.d) (fun _ => false) =
      fun i l => st.A 0 i l / st.cVal i := by
    funext i l
    have e1 := c_mul_physPair hc (fun _ => false) i l
    have e2 : st.armsFixed i l = ∑ s, ((if l = st.front s then
        (if (fun _ => false) s = true then (st.fg i s).1 else (st.fg i s).2) else 0) +
        (if l = st.d then (if (fun _ => false) s = true then (st.fg i s).2 else (st.fg i s).1)
          else 0)) := by
      unfold EncLayReady.armsFixed; simp
    rw [← e2, sub_add_cancel] at e1
    rw [eq_div_iff (hc i).ne', mul_comm]
    exact e1
  have hshort : ∀ i, inp.G.rowShortfall (physPairTable st.baseC st.PC st.QC
      (compFront inp.G (fun s i => st.PC s i - st.QC s i) st.P.η) (fun _ => inp.depot)
      (fun _ => false)) st.M i ≤ C_cal2 * ypow k 415 := by
    intro i
    rw [← h.front_eq hk, ← h.d_eq, hphys0, rowShortfall_div _ _ hc, div_le_iff₀ (hc i)]
    have := hcal i
    rw [hmode] at this
    exact this
  have hnum := comp_num2 hk hnfk
  rw [← lastQ_eq, ← lastEta_eq, ← hPq, ← hPη] at hnum
  have hfloor := comp_floor (k := k) hk
  rw [← lastEta_eq, ← hPη] at hfloor
  have hη : 0 < st.P.η := st.P.hη_pos
  obtain ⟨e, pl, hsc, hcert⟩ := comp_cert hinp hj hj₀ hpub hnf st.cVal hc st.baseC st.PC st.QC
    hcls hη hrange hzq h.matching hshort hnum hfloor
  refine ⟨e, pl, fun a l => ?_, hcert⟩
  rw [hsc a l, ← h.front_eq hk, ← h.d_eq]

end CalSpecD
section ExitsD

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- **The comparable calibrated exit returns a verified outcome** within a quarter of the
budget. -/
theorem compCallback_specD {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (h : CoreD V inp st)
    (hcase : st.case = .comparable)
    (hcal : ∀ i, st.D inp.G 0 i ≤ C_cal2 * st.mode.t_trig k * st.cVal i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (compCallback inp st) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  have hex := compPlan_existsD hinp hj hj₀ hpub h hcase hcal
  have hcond : 0 < k ∧ ∃ e pl, CompPlan inp st e pl := ⟨hk, hex⟩
  obtain ⟨hkind, -⟩ := kind_of_layCase_comparable (h.case_eq ▸ hcase)
  have hne : st.stock.kind ≠ .equal := by rw [hkind]; simp
  have hc := h.cVal_pos_of_comparable hinp hcase
  have hcmp : st.cmp = true := h.cmp_iff.mpr hcase
  have hmode : st.mode.t_trig k = ypow k 415 := by rw [h.mode_eq, hcase]; rfl
  have hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i := by
    intro i
    have h1 := hcal i
    rw [hmode] at h1
    have h2 := ccal2_comp_le hk
    have h3 := a_tol_last hinp hj
    have h4 := (hc i).le
    have : C_cal2 * ypow k 415 * st.cVal i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i :=
      mul_le_mul_of_nonneg_right (h2.trans h3) h4
    exact h1.trans this
  unfold compCallback
  rw [dite_eq_left hcond]
  set e := hcond.2.choose with he
  set pl := hcond.2.choose_spec.choose with hpl_def
  have hpl : CompPlan inp st e pl := hcond.2.choose_spec.choose_spec
  have hspec := payLast_spec C_w hCw0 hinp hj (compPayLay_validD hinp h hne hc hD hcond.1 e)
    (comp_scOKD h hcmp hc hpl hcond.1) hpl.2
  refine (SpecDep.of_spec hspec).mono fun out q ⟨hsem, hq⟩ => ⟨?_, hsem⟩
  have hcost : (payCost inp (compPayLay inp st hcond.1 e) : ℝ) ≤ 609 * AH K := by
    unfold payCost compPayLay
    simp only [List.length_nil, zero_add, mul_one]
    push_cast
    have h1 := k_le_AH hinp
    have h2 := act_le_AH hinp hj
    have h3 := one_le_AH hinp
    linarith
  have hqR : (q : ℝ) ≤ payCost inp (compPayLay inp st hcond.1 e) := by exact_mod_cast hq
  exact fits_budget hinp hj hCw0 (by norm_num) (hqR.trans hcost)
    (by unfold C_w_enc_lay at hCw; linarith)

/-- **The null-reserve calibrated exit returns a verified outcome** (no queries). -/
theorem nullCallback_specD {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (h : CoreD V inp st)
    (hcase : st.case = .nullRes) (hCw0 : 0 ≤ C_w)
    (hcal : ∀ i, st.D inp.G 0 i ≤ C_cal2 * st.mode.t_trig k * st.cVal i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (nullCallback inp st) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hne, i₀, hi₀⟩ := null_of_layCase_nullRes (h.case_eq ▸ hcase)
  have hmode : st.mode.t_trig k = ypow k 415 := by rw [h.mode_eq, hcase]; rfl
  have hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i := by
    intro i
    have h1 := hcal i
    rw [hmode] at h1
    have h2 := ccal2_comp_le hk
    have h3 := a_tol_last hinp hj
    have h4 := h.cVal_nonneg i
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) h4)
  have hbud : (0 : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j :=
    mul_nonneg (by norm_num) (levelWorkBudget_nonneg hCw0 K inp.j)
  have hrest : st.rest = [st.stock.C0] := by
    unfold EncLayReady.rest; rw [h.C_opt_eq, ite_eq_right hne]; rfl
  unfold nullCallback
  split_ifs with hall
  · refine .pure ⟨by simpa using hbud, ?_, h.matching, ?_⟩
    · have hc := h.cover 0
      rw [hrest] at hc
      exact SlotCover.merge hc st.d
    · intro a b hab
      have hzero : ∀ t, inp.score V (fun t => st.hold 0 t ++ if t = st.d then [st.stock.C0] else [])
          a t = inp.score V (st.hold 0) a t := by
        intro t
        have hc := h.cover 0
        rw [hrest] at hc
        have hdj : Disjoint (TK.slotListSet (st.hold 0 t))
            (TK.slotListSet (if t = st.d then [st.stock.C0] else [])) := by
          split_ifs
          · exact hc.grants_rest_disj t
          · simp [TK.slotListSet]
        unfold EnclosedLevelInput.score
        rw [mval_append a hdj]
        have hC0 : inp.mval V a (TK.slotListSet (if t = st.d then [st.stock.C0] else [])) = 0 := by
          split_ifs
          · rw [TK.slotListSet_singleton, ← h.cVal_eq]; exact hall a
          · simp [TK.slotListSet, EnclosedLevelInput.mval]
        rw [hC0, add_zero]
      rw [hzero, hzero]
      have h1 : st.D inp.G 0 a ≤ 0 := by
        have := hD a; rw [hall a, mul_zero] at this; exact this
      have h2 := inp.G.sub_le_rowShortfall (inp.score V (st.hold 0)) st.M hab
      rw [h.rowShortfall_score 0 a] at h2
      linarith
  · refine .pure ⟨by simpa using hbud, savedAcct_validD hinp h hne hD, ?_, ?_⟩
    · refine ⟨i₀, ?_⟩
      simp only [savedAcct, EnclosedAccount.effVal, effVal_tail]
      have h0 : st.stock.bVal i₀ = 0 := le_antisymm hi₀ (h.bVal_nonneg hinp i₀)
      have := h.cVal_eq_b hinp i₀
      rw [h0, zero_mul, h.cVal_eq] at this
      exact this
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨i, ?_⟩
      simp only [savedAcct, EnclosedAccount.effVal, effVal_tail]
      have := lt_of_le_of_ne (h.cVal_nonneg i) (Ne.symm hi)
      rw [h.cVal_eq] at this
      exact this

end ExitsD

/-! ## Part 15: The source layouts and `layOf` hold the same pieces -/

section SrcLayOf

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ}

/-- **The entries of a source layout are those of `layOf` and the held reserve.** -/
lemma srcL_perm_layOf (D : LD k) (a : Fin 2) :
    (D.srcL a).Perm (EncTwoLayouts.ownedLay
      (layOf D.S D.W D.d D.base (D.sg a) (D.wg a) a D.sP D.sQ) ++ D.heldC) := by
  have hsh : (EncTwoLayouts.ownedLay (D.shellL (D.sg a))).Perm
      (EncTwoLayouts.ownedLay (grantLay (D.sg a))) := by
    unfold EncTwoLayouts.ownedLay LD.shellL grantLay
    simp only [List.map_map]
    exact perm_shell D.σ (fun t => (D.sg a t, (Sum.inl t : Fin k ⊕ ℝ)))
  have hhome : (EncTwoLayouts.ownedLay (homeLay D.S)).Perm (D.homeB 0 ++ D.homeB 1) := by
    unfold EncTwoLayouts.ownedLay homeLay LD.homeB shLay
    rw [List.map_flatMap]
    simp only [List.map_cons, List.map_nil, atom, id]
    exact perm_flatMap_pair _ (fun t => (D.S.homeBackup (t, 0), (Sum.inl t : Fin k ⊕ ℝ)))
      (fun t => (D.S.homeBackup (t, 1), (Sum.inl t : Fin k ⊕ ℝ)))
  have hsp : ([(atom D.S (.sp (LD.spI a)), (Sum.inl D.d : Fin k ⊕ ℝ)),
      (atom D.S (.sp (LD.spI (oth a))), (Sum.inl D.d : Fin k ⊕ ℝ))]).Perm
      [(atom D.S (.sp 2), (Sum.inl D.d : Fin k ⊕ ℝ)), (atom D.S (.sp 3), (Sum.inl D.d : Fin k ⊕ ℝ))] := by
    rcases spI_pair a with h | h
    · have h1 : LD.spI a = 2 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 3 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
    · have h1 : LD.spI a = 3 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 2 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
      exact List.Perm.swap _ _ []
  unfold LD.srcL layOf LD.coreF LD.tailB
  rw [← Multiset.coe_eq_coe] at hsh hhome hsp ⊢
  simp only [EncTwoLayouts.ownedLay, List.map_append, ← Multiset.coe_add, coe_cons_eq,
    Multiset.coe_nil, add_zero] at hsh hhome hsp ⊢
  have hpark : (((parkLay D.S D.d a).map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) :
      Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
      {(atom D.S (.sp (wO a)), (Sum.inl D.d : Fin k ⊕ ℝ))} +
        {(atom D.S (.sp (tO a)), (Sum.inl D.d : Fin k ⊕ ℝ))} +
        {(atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))} +
        ({(atom D.S (.sp 2), (Sum.inl D.d : Fin k ⊕ ℝ))} +
          {(atom D.S (.sp 3), (Sum.inl D.d : Fin k ⊕ ℝ))}) +
        {(atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ))} := by
    simp only [parkLay, parkIdx, List.map_cons, List.map_nil, coe_cons_eq, Multiset.coe_nil,
      add_zero]
    abel
  simp only [List.map_cons, List.map_nil, coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [hsh, hpark, ← hhome, ← hsp, tI_oth]
  abel

/-- The holdings of `layOf` are the grants of the source layout, as sets. -/
lemma hold_layOf_set (D : LD k) (a : Fin 2) (t : Fin k) :
    TK.slotListSet ((layOf D.S D.W D.d D.base (D.sg a) (D.wg a) a D.sP D.sQ).hold t) =
      TK.slotListSet ((D.srcL a).grantsOf t) := by
  rw [grantsOf_perm_set (srcL_perm_layOf D a) t, grantsOf_app, grantsOf_ownedLay]
  have : D.heldC.grantsOf t = [] := by
    unfold LD.heldC Lay.grantsOf
    split_ifs <;> simp [Lay.owns]
  rw [this, List.append_nil]

end SrcLayOf

/-! ## Part 16: The hand-off -/

section HandOff

open OracleEncBotStep2 OracleEncBotAudit

variable {n K k : ℕ}

/-- **The hand-off of the debit layout stage**: the two layouts in the format of the decision
table of `OracleEncBotAudit` (`L`), the slot readings `sv`, the old-price errors `b_err`, and the
stock case. -/
structure EncDebitReady (n K k : ℕ) where
  L : EncTwoLayouts n K k
  sv : Fin k → ℝ
  b_err : Fin k → ℝ
  case : LayCase

namespace EncDebitReady

variable (r : EncDebitReady n K k)

/-- The precision mode. -/
def mode : EncAuditMode := r.L.mode
def D_err : Fin k → ℝ := r.L.D_err
def wit0 : EncWitness k := r.L.wit0
def wit : Fin k → EncWitness k := r.L.wit
def anchorHost : CakeSlot := r.L.anchorHost
def T : Fin 2 → CakeSlot := r.L.T
def shG : Fin 2 → Fin k → CakeSlot := r.L.shG
def ord : Fin 2 → Fin k ≃ Fin k := r.L.ord
def homeBk : Fin k → Fin 2 → CakeSlot := r.L.homeBk
def C_opt : Option CakeSlot := r.L.C_opt
def cVal : Fin k → ℝ := r.L.cVal
def calPassed : Bool := r.L.calPassed
def cal_opt : Option (CakeSlot × Fin k) := r.L.cal_opt
def zVal : Fin k → ℝ := r.L.zVal
def M_open : Fin 2 → Fin k ≃ Fin k := r.L.M_open
def A_open : Fin 2 → Fin k → Fin k → ℝ := r.L.A_open
def Fsh : ℝ := r.L.Fsh
def runCalibrated : RWTree n (EnclosedLevelOutcome k) := r.L.runCalibrated

end EncDebitReady

/-- The list multiplier of the witnesses, `P_wit = (1000 k)^4`. -/
noncomputable def P_wit (k : ℕ) : ℝ := (1000 * (k : ℝ)) ^ 4

/-- **What the hand-off guarantees**, in the form the decision table needs (Sections F.2 and
F.5): the recorded layouts (`src_*`, `wit_*`), their exact open tables, the demand covering the
open shortfalls beyond the old-price errors (`D_ge`), the excessive-demand test (`dem_fit`), the
interchangeability of the whole slots with the home backups at `5 e₀ c_i`, the signed witnesses
with list multiplier `P_wit k`, the calibration, and the calibrated exit for every case but fine
stock. -/
structure EncDebitReady.Valid (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : EncDebitReady n K k) : Prop where
  sv_eq : ∀ i, r.sv i = inp.mval V i inp.W_slot.toSet
  b_eq : ∀ i, r.b_err i = bErr inp r.sv i
  fit_ok : FitOKL inp r.sv
  ord_zero : ∀ a (hk : 1 ≤ k), r.L.ord a ⟨0, hk⟩ = inp.depot
  shell_part : ∀ a (hk : 1 ≤ k), IsConsecutiveShellPartition hk (r.L.T a) (r.L.shG a)
  src_phys : ∀ a, Lay.Phys inp.W_slot.toSet (r.L.srcLay inp.depot a)
  src_score : ∀ a i t, (i, t) ∈ inp.G.edges →
    r.L.A_open a i t = inp.score V (r.L.srcLay inp.depot a).grantsOf i t
  wit_phys : ∀ w, r.L.IsWit w → Lay.Phys inp.W_slot.toSet (r.L.witLay inp.depot w)
  wit_score : ∀ w, r.L.IsWit w → ∀ i t, (i, t) ∈ inp.G.edges →
    r.L.A_open w.dst i t = inp.score V (r.L.witLay inp.depot w).grantsOf i t
  wit_sub : ∀ w, r.L.IsWit w → w.X.toSet ⊆ w.hostX.toSet ∧ w.Y.toSet ⊆ w.hostY.toSet
  wit_ref : ∀ a, inp.mval V inp.r_ref (r.L.wit a).X.toSet = inp.mval V inp.r_ref (r.L.wit a).Y.toSet
  M_perfect : ∀ a, inp.G.IsPerfectMatching (r.L.M_open a)
  /-- The demand covers the open shortfall of both layouts beyond the old-price error. -/
  D_ge : ∀ a i, inp.G.rowShortfall (r.L.A_open a) (r.L.M_open a) i ≤ r.L.D_err i + r.b_err i
  D_nonneg : ∀ i, 0 ≤ r.L.D_err i
  c_eq : ∀ i, r.L.cVal i = inp.mval V i (TK.slotListSet r.L.cSlots)
  /-- A held reserve has a positive row. -/
  c_pos : ∀ C, r.L.C_opt = some C → ∃ i, 0 < r.L.cVal i
  Fsh_ge : ypow k 16000 ≤ r.L.Fsh
  anchor_share : r.L.Fsh * inp.mval V inp.r_ref inp.W_slot.toSet ≤
    inp.mval V inp.r_ref r.L.anchorHost.toSet
  shell_share : ∀ a (s : Fin k), 1 ≤ s.val →
    r.L.Fsh / k * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref (r.L.shG a s).toSet
  /-- The demands passed the excessive-discrepancy test. -/
  dem_fit : ∀ i, 2 * r.L.mode.Ktax k * max (r.L.D_err i) (max (r.b_err i) (r.L.p i)) ≤
    r.L.Fsh / (200 * k) * inp.mval V i inp.W_slot.toSet
  /-- Whole slots are interchangeable with the home backups at `5 e₀ c_i` (Section C.2). -/
  anchor_bk : ∀ i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i r.L.anchorHost.toSet - inp.mval V i (r.L.homeBk t 0).toSet| ≤
      5 * r.L.mode.e0_bound k * r.L.cVal i
  T_bk : ∀ a i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (r.L.T a).toSet - inp.mval V i (r.L.homeBk t 1).toSet| ≤
      5 * r.L.mode.e0_bound k * r.L.cVal i
  /-- The witness of a row retains its demand up to the list multiplier. -/
  wit_cover : ∀ a, r.L.D_err a ≤ P_wit k * |EncTwoLayouts.zOf V inp (r.L.wit a) a|
  /-- Every witness host is a whole stock slot, interchangeable with the home backups. -/
  wit_bk : ∀ a i t, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
    |inp.mval V i (r.L.wit a).hostX.toSet - inp.mval V i (r.L.homeBk t 0).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i ∧
      |inp.mval V i (r.L.wit a).hostY.toSet - inp.mval V i (r.L.homeBk t 0).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i
  zVal_eq : ∀ Z a, r.L.cal_opt = some (Z, a) → ∀ i, r.L.zVal i = inp.mval V i Z.toSet
  /-- A failed calibration (Lemma C.3) on a prefix `Z` whole at the depot of `wit0`. -/
  cal_fail : r.L.calPassed = false → ∃ Z a C, r.L.cal_opt = some (Z, a) ∧ r.L.C_opt = some C ∧
    (Z, inp.depot) ∈ r.L.wit0.core ∧ inp.mval V a Z.toSet = r.L.cVal a ∧ (∀ i, 0 < r.L.cVal i) ∧
    ∃ w, 2 * r.L.cVal w < inp.mval V w Z.toSet
  /-- The fine case is the only case with a fine mode. -/
  mode_eq : r.L.mode = if r.case = .fine then .fineMode else .compOrFixed
  /-- The calibrated exit pays within a quarter of the budget (every case but fine stock). -/
  calibrated : ∀ C, r.L.C_opt = some C → (∀ i, 0 < r.L.cVal i) → r.L.calPassed = true →
    r.case ≠ .fine →
    (∀ i, r.L.D_err i ≤ 100 * r.L.mode.t_trig k * r.L.cVal i) →
    (∀ i, r.b_err i ≤ 100 * r.L.mode.t_trig k * r.L.cVal i) →
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) r.L.runCalibrated

end HandOff

/-! ## Part 17: The protocol -/

section Protocol

open OracleEncBotStep2 OracleEncBotAudit

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- **The base and shell cuts** (Section F.2): the reference buyer cuts the base remainder into the
base grants and each shell `T_a` into `k` consecutive grants of `F / k`, the depot's first. -/
noncomputable def cutBS (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (tgtB : Fin k → ℝ) (svR : ℝ) : RWTree n ((Fin k → CakeSlot) × (Fin 2 → Fin k → CakeSlot)) :=
  (OracleLastEnclosed.cutGrantSlots (refR inp) (fun t => tgtB t * svR) (atom S .baseR)).bind
    fun base =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 4)) (fun _ => P.F / k * svR)).bind
    fun sh0 =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 5)) (fun _ => P.F / k * svR)).map
    fun sh1 =>
  (base, ![fun t => sh0 (shOrd hk inp.depot t), fun t => sh1 (shOrd hk inp.depot t)])

/-- The arm sites: `P_s` at the depot, `Q_s` at its front for comparable stock. -/
noncomputable def sQOf {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (s : Fin S.numForeground) : Fin k :=
  if layCase S = .comparable then front s else inp.depot

/-- The layout data. -/
noncomputable def layD (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg : Fin 2 → Fin k → CakeSlot) : LD k :=
  ⟨P, S, inp.W_slot, inp.depot, shOrd hk inp.depot, base, sg, wg, fun _ => inp.depot,
    sQOf inp S front⟩

/-- The reference fraction of the base remainder. -/
noncomputable def vRef {P : StockParams (Fin k) (Fin k)} (_S : PreparedStock P) : ℝ :=
  1 - (P.totalCutCount : ℝ) * P.F

/-- The calibration prefix of a failed calibration, split in the default view. -/
def calZ : Option (CalibrationPrefixResult (Fin k)) → Option CakeSlot
  | some res => if res.passed then none else some res.Z
  | none => none

/-- **The packaged hand-off.** -/
noncomputable def mkDebitReady (_hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (D : LD k) (R : Fin 2 → DRec k)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) : EncDebitReady n K k :=
  let A := openTbl inp D pv tw
  let M : Fin 2 → Fin k ≃ Fin k := fun a => Mopt inp sv (R a)
  let E := excess inp A M (bErr inp sv)
  let st : EncLayReady n K k :=
    { case := layCase S
      mode := modeOf (layCase S)
      W := inp.W_slot
      sv := sv
      P := P
      stock := S
      C_opt := if S.kind = .equal then none else some S.C0
      cVal := fun i => S.bVal i * sv i
      d := inp.depot
      base := D.base
      sg := D.sg
      wg := D.wg
      front := front
      cmp := decide (layCase S = .comparable)
      M := M 0
      A := ![A 0, A 1]
      fg := fg
      zHost := zc.1
      cal := zc.2
      calPassed := calPassedOf zc.2
      runCalibrated := .pure (.completed (fun _ => []) (Equiv.refl _)) }
  { L :=
      { mode := if layCase S = .fine then .fineMode else .compOrFixed
        C_opt := if S.kind = .equal then none else some S.C0
        cVal := fun i => S.bVal i * sv i
        ord := fun _ => D.σ
        T := fun a => atom S (.sp (tI a))
        shG := fun a s => D.sg a (D.σ s)
        anchorHost := atom S (.sp 6)
        homeBk := fun t b => S.homeBackup (t, b)
        srcCore := fun a => D.coreF a ++ grantLay (D.wg a)
        A_open := A
        M_open := M
        D_err := fun i => max 0 (E (bestA E i) i)
        wit := fun i =>
          ⟨oth (bestA E i), D.witCore (oth (bestA E i)) none, D.hX (oth (bestA E i)), (wits i).1,
            D.hY (oth (bestA E i)), (wits i).2⟩
        wit0 := ⟨0, D.witCore 0 (calZ zc.2), D.hX 0, emptyAt (D.hX 0), D.hY 0, emptyAt (D.hY 0)⟩
        cal_opt := zc.2.map fun res => (res.Z, res.attainer)
        zVal := fun i => match zc.2 with
          | some res => res.zVal i * sv i
          | none => 0
        calPassed := calPassedOf zc.2
        Fsh := P.F
        runCalibrated := calibratedOf inp st }
    sv := sv
    b_err := bErr inp sv
    case := layCase S }

open Classical in
/-- **The excessive-demand test** (Section F.5): a demand whose tax exceeds the anchor's share is
a discrepancy, on an arm of the row's witness, or on the calibration prefix. -/
noncomputable def demStage (sv : Fin k → ℝ) (r : EncDebitReady n K k) : ExD n k Unit :=
  if h : ∃ i, r.L.Fsh / (200 * k) * sv i < 2 * r.L.mode.Ktax k * r.L.D_err i then
    (OracleDenseStockPrelim.readKeys (fun x : Fin k × CakeSlot => inp.reader x.1) (fun x => x.2)
        [(h.choose, (r.L.wit h.choose).X), (h.choose, (r.L.wit h.choose).Y),
          (inp.r_ref, (r.L.wit h.choose).X)]).map fun vals =>
      if OracleDensePrelim.δt k < |vals (h.choose, (r.L.wit h.choose).X) / sv h.choose -
          vals (inp.r_ref, (r.L.wit h.choose).X) / sv inp.r_ref| then
        .error (.discrepancy (r.L.wit h.choose).X h.choose inp.r_ref)
      else .error (.discrepancy (r.L.wit h.choose).Y h.choose inp.r_ref)
  else if h2 : ∃ i, r.L.Fsh / (200 * k) * sv i < 2 * r.L.mode.Ktax k * r.L.p i then
    match r.L.cal_opt with
    | some Za => .pure (.error (.discrepancy Za.1 h2.choose Za.2))
    | none => .pure (.error (.completed (fun _ => []) (Equiv.refl _)))
  else .pure (.ok ())

/-- From a stage result to the outcome of the module. -/
def toSum {α : Type} : Except (EnclosedLevelOutcome k) α → EnclosedLevelOutcome k ⊕ α
  | .error o => .inl o
  | .ok a => .inr a

/-- **The layout stage** (Sections F.2 and F.4 with Appendix D). -/
noncomputable def layStageD (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    RWTree n (EnclosedLevelOutcome k ⊕ EncDebitReady n K k) :=
  (bindD (okD (TK.evalSlotListOnFinset (lo S inp.W_slot) {refR inp})) fun fLo =>
  bindD (okD (cutBS inp hk S
      (baseTgtD P.F (fLo (refR inp) / sv inp.r_ref) (vRef S) (fun _ => inp.depot)
        (sQOf inp S (frontOf inp hk sv S fg)) inp.depot) (sv inp.r_ref))) fun cu =>
  bindD (fixStage inp sv (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a))))) fun pv =>
  bindD (okD (debStage inp sv (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a)))) pv)) fun R =>
  bindD (modelStage inp sv (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a)))) R) fun _ =>
  bindD (okD (wgStage inp sv (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a)))) R)) fun g =>
  bindD (okD (wReadStage inp g)) fun tw =>
  bindD (okD (witStage inp sv (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2 g) R
      (openTbl inp (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2 g) pv tw))) fun wits =>
  bindD (demStage inp sv (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
      (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2 g) R pv tw wits)) fun _ =>
  .pure (.ok (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
      (layD inp hk S (frontOf inp hk sv S fg) cu.1 cu.2 g) R pv tw wits))).map toSum

open Classical in
/-- **After the stock**: the Appendix D check (Section D.2), the reserve check (Section F.2), the
arm readings and Lemma C.3, then the layouts. -/
noncomputable def afterStockD (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : RWTree n (EnclosedLevelOutcome k ⊕ EncDebitReady n K k) :=
  if ¬ FitOKL inp sv then (payTreeL inp sv).map .inl
  else if hx : ∃ i, τR k < S.bVal i then
    .pure (.inl (.discrepancy S.C0 (Classical.choose hx) (attainer hk S)))
  else
    (readArms inp S).bind fun fgC =>
    (calStage inp sv S).bind fun zc =>
    layStageD inp hk sv S (fun i s => fgC (inp.cls i) s) zc

/-- **The enclosed last-scale debit layout stage** (Lemma C.5 at `j = H + 1`, Appendix D and
Sections F.2–F.4). -/
noncomputable def runEncDebitLay : RWTree n (EnclosedLevelOutcome k ⊕ EncDebitReady n K k) :=
  if hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k then
    (OracleEncBotFull.runEncStock inp hm.1 hm.2).bind fun out =>
      match out with
      | .inl o => .pure (.inl o)
      | .inr q => afterStockD inp (hm.1.trans hm.2) q.1 q.2
  else .pure (.inl (.completed (fun _ => []) (Equiv.refl _)))

end Protocol

/-! ## Part 18: The specification of the cuts -/

section CutBSSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- What the base and shell cuts guarantee. -/
def CutBSOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (tgtB : Fin k → ℝ) (svR : ℝ)
    (cu : (Fin k → CakeSlot) × (Fin 2 → Fin k → CakeSlot)) : Prop :=
  OracleLastEnclosed.IsGrantPartition (atom S .baseR) cu.1 ∧
    (∀ t, (V (refR inp)).val (cu.1 t).toSet = tgtB t * svR) ∧
    (∀ a, OracleLastEnclosed.IsGrantPartition (atom S (.sp (tI a))) (cu.2 a)) ∧
    (∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
      fun i => cu.2 a (shOrd hk inp.depot i)) ∧
    (∀ a t, (V (refR inp)).val (cu.2 a t).toSet = P.F / k * svR)

theorem cutBS_spec (hk : 1 ≤ k) {sv : Fin k → ℝ}
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (tgtB : Fin k → ℝ) (htgt0 : ∀ t, 0 ≤ tgtB t)
    (htgtS : ∑ t, tgtB t = 1 - (P.totalCutCount : ℝ) * P.F) :
    RWTree.Spec V (CutBSOK V inp hk S tgtB (sv inp.r_ref)) (3 * (k - 1))
      (cutBS inp hk S tgtB (sv inp.r_ref)) := by
  have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  set svR := sv inp.r_ref
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * svR := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  have hsp : ∀ i : Fin 8, (V (refR inp)).val (atom S (.sp i)).toSet = P.F * svR := by
    intro i
    obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
    rw [hraw]
    show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      (S.specialSlots.slotAt i).toSet * svR = _
    rw [hr, ← hPr, hS.hPubRef r]
  have hqF : ∀ i : Fin 8, ∑ _t : Fin k, P.F / k * svR = (V (refR inp)).val (atom S (.sp i)).toSet := by
    intro i
    rw [hsp i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hF0 : 0 ≤ P.F := by unfold StockParams.F; unfold stockSlotValF; positivity
  have hq0 : ∀ _t : Fin k, 0 ≤ P.F / k * svR := fun _ => by
    have := (hpos inp.r_ref).le; positivity
  have hbaseS : ∑ t, tgtB t * svR = (V (refR inp)).val (atom S .baseR).toSet := by
    rw [← Finset.sum_mul, htgtS, hraw]
    show _ = (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      S.baseRemainder.toSet * svR
    rw [← hPr, hS.hBaseRemRef]
  have hb0 : ∀ t, 0 ≤ tgtB t * svR := fun t => mul_nonneg (htgt0 t) (hpos _).le
  have hbud : (k - 1) + ((k - 1) + (k - 1)) = 3 * (k - 1) := by ring
  rw [← hbud]
  unfold cutBS
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk hb0 hbaseS).bind
    fun base ⟨hbP, hbV⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 4)).bind
    fun sh0 ⟨h0P, h0U, h0V⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 5)).map
    fun sh1 ⟨h1P, h1U, h1V⟩ => ?_
  have hinv : ∀ (out : Fin k → CakeSlot),
      (fun i => out (shOrd hk inp.depot (shOrd hk inp.depot i))) = out := by
    intro out; funext i; unfold shOrd; rw [Equiv.swap_apply_self]
  refine ⟨hbP, hbV, fun a => ?_, fun a => ?_, fun a t => ?_⟩
  · fin_cases a
    · exact grantPart_of_cons h0P h0U _
    · exact grantPart_of_cons h1P h1U _
  · fin_cases a
    · show IsConsecutiveShellPartition hk _ fun i => sh0 (shOrd hk inp.depot (shOrd hk inp.depot i))
      rw [hinv]; exact h0P
    · show IsConsecutiveShellPartition hk _ fun i => sh1 (shOrd hk inp.depot (shOrd hk inp.depot i))
      rw [hinv]; exact h1P
  · fin_cases a
    · exact h0V _
    · exact h1V _

end CutBSSpec

section AuxFacts

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The leftover is worth at most `T F` of the slot to the reference buyer. -/
lemma lo_ref_le {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) :
    listVal (V (refR inp)) (lo S inp.W_slot) ≤ (P.totalCutCount : ℝ) * P.F * sv inp.r_ref := by
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * sv inp.r_ref := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  have hlo := lo_pw S inp.W_slot
  have e1 : listVal (V (refR inp)) (lo S inp.W_slot) =
      (V (refR inp)).val (TK.slotListSet (lo S inp.W_slot)) :=
    (TK.val_slotListSet_eq_sum _ _ hlo).symm
  have hdisj : Disjoint (TK.slotListSet (lo S inp.W_slot)) (atom S .baseR).toSet :=
    lo_disj S inp.W_slot .baseR
  have hsub1 : TK.slotListSet (lo S inp.W_slot) ⊆ inp.W_slot.toSet := lo_sub S inp.W_slot
  have hsub2 : (atom S .baseR).toSet ⊆ inp.W_slot.toSet := hS.hBaseRemSub
  have hU := (V (refR inp)).val_mono (Set.union_subset hsub1 hsub2)
  rw [(V (refR inp)).val_union_disjoint hdisj (by unfold CakeSlot.toSet; exact measurableSet_Ioc)] at hU
  have hW : (V (refR inp)).val inp.W_slot.toSet = sv inp.r_ref := by
    rw [hsv]; rfl
  have hB : (V (refR inp)).val (atom S .baseR).toSet =
      (1 - (P.totalCutCount : ℝ) * P.F) * sv inp.r_ref := by
    rw [hraw]
    show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      S.baseRemainder.toSet * sv inp.r_ref = _
    rw [← hPr, hS.hBaseRemRef]
  rw [e1]
  rw [hW, hB] at hU
  linarith

/-- Every row values each working slot positively (the F-test of the stock). -/
lemma Wa_pos {sv : Fin k → ℝ} (hk : 1 ≤ k) (hpos : ∀ a, 0 < sv a)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPk : P.k = k) (hδ : P.δ_raw = OracleLastStep1.lastDelta k) (i : Fin 8) (a : Fin k) :
    0 < (V (inp.reader a)).val (atom S (.sp i)).toSet := by
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
  have h1 := hS.hPubFTest r a
  have hF : P.F = OracleDensePrelim.Fm k := by unfold StockParams.F; rw [hPk, stockF_eq]
  have hFpos := OracleDensePrelim.Fm_pos hk
  have hδ' : P.δ_raw = OracleDensePrelim.δt k ∨ P.δ_raw ≤ OracleDensePrelim.Fm k / 2 := by
    right
    rw [hδ, lastDelta_eq]
    have := ypow_anti hk (show 4 ≤ 8300 by norm_num)
    have h4 := ypow_succ_le hk 3
    have hF3 : OracleDensePrelim.Fm k = ypow k 3 := by
      unfold OracleDensePrelim.Fm; rw [ypow_def]
    rw [hF3]
    have := (ypow_pos hk 3).le
    linarith
  rcases hδ' with h | h
  · have := OracleDensePrelim.δt_lt_Fm hk
    have hn : 0 < (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V a
        (S.publicStock r).toSet := by
      have := (abs_le.mp h1).1; linarith
    rw [OracleEncBotStep1.stockBank_normVal hpos] at hn
    show 0 < (V (inp.reader a)).val (S.specialSlots.slotAt i).toSet
    rw [hr]
    exact (div_pos_iff_of_pos_right (hpos a)).mp hn
  · have hn : 0 < (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V a
        (S.publicStock r).toSet := by
      have := (abs_le.mp h1).1; linarith
    rw [OracleEncBotStep1.stockBank_normVal hpos] at hn
    show 0 < (V (inp.reader a)).val (S.specialSlots.slotAt i).toSet
    rw [hr]
    exact (div_pos_iff_of_pos_right (hpos a)).mp hn

end AuxFacts

/-! ## Part 19: The excessive-demand test -/

section DemSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The numbers of the demand test: `F κ / (60800 k) ≥ 2 δ` and `F κ / (400 k) ≥ τ_R + δ`. -/
lemma dem_num (hk : 1 ≤ k) (m : EncAuditMode) :
    2 * OracleDensePrelim.δt k ≤ OracleDensePrelim.Fm k / (200 * k) / (2 * m.Ktax k) / 152 ∧
      τR k + OracleDensePrelim.δt k ≤ OracleDensePrelim.Fm k / (200 * k) / (2 * m.Ktax k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hκ := m.κ_pos hk
  have hK : m.Ktax k = (m.κ k)⁻¹ := rfl
  have hκge := m.κ_ge hk
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  have hτ : τR k = ypow k 7000 := by
    unfold τR; rw [yp_def, ypow_def]
  rw [hF, δt_eq_ypow, hτ]
  have e : ypow k 3 / (200 * k) / (2 * m.Ktax k) = ypow k 3 * m.κ k / (400 * k) := by
    rw [hK]; field_simp; ring
  rw [e]
  have h1 : ypow k 3 * ypow k 1245 ≤ ypow k 3 * m.κ k :=
    mul_le_mul_of_nonneg_left hκge (ypow_pos hk 3).le
  have h2 : ypow k 3 * ypow k 1245 = ypow k 1248 := (ypow_add' k (by norm_num)).symm
  rw [h2] at h1
  have hk1 := k_mul_ypow_succ hk 1248 (b := 1249) rfl
  have h3 : ypow k 1250 ≤ ypow k 1249 / 1000 := ypow_succ_le hk 1249
  have h4 : ypow k 7000 ≤ ypow k 1250 := ypow_anti hk (by norm_num)
  have h5 : ypow k 18000 ≤ ypow k 1250 := ypow_anti hk (by norm_num)
  have hpos1249 := (ypow_pos hk 1249).le
  have hpos1250 := (ypow_pos hk 1250).le
  -- `ypow 1248 / (400 k) ≥ 2.5 ypow 1249 ≥ 2500 ypow 1250`
  have hkey : ypow k 1250 * 1000 ≤ ypow k 1248 / (400 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have : (k : ℝ) * ypow k 1249 ≤ ypow k 1248 / 1000 := hk1
    nlinarith
  constructor
  · have hX : ypow k 3 * m.κ k / (400 * k) ≥ 1000 * ypow k 1250 := by
      have : ypow k 1248 / (400 * k) ≤ ypow k 3 * m.κ k / (400 * k) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith
    have h6 : 2 * ypow k 18000 * 152 ≤ 1000 * ypow k 1250 := by nlinarith
    have h7 : 2 * ypow k 18000 ≤ ypow k 3 * m.κ k / (400 * k) / 152 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    exact h7
  · have : ypow k 1248 / (400 * k) ≤ ypow k 3 * m.κ k / (400 * k) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    nlinarith

/-- What the demand test needs about a hand-off. -/
structure DemCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (r : EncDebitReady n K k) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  Fsh_eq : r.L.Fsh = OracleDensePrelim.Fm k
  wit_ref : ∀ i, inp.mval V inp.r_ref (r.L.wit i).X.toSet = inp.mval V inp.r_ref (r.L.wit i).Y.toSet
  wit_sub : ∀ i, (r.L.wit i).X.toSet ⊆ inp.W_slot.toSet ∧ (r.L.wit i).Y.toSet ⊆ inp.W_slot.toSet
  wit_cov : ∀ i, r.L.D_err i ≤ 152 * |inp.mval V i (r.L.wit i).X.toSet -
    inp.mval V i (r.L.wit i).Y.toSet|
  cal : ∀ Z a, r.L.cal_opt = some (Z, a) → Z.toSet ⊆ inp.W_slot.toSet ∧
    (∀ i, r.L.zVal i = inp.mval V i Z.toSet) ∧ inp.mval V a Z.toSet = r.L.cVal a
  cVal : ∀ i, 0 ≤ r.L.cVal i ∧ r.L.cVal i ≤ τR k * sv i

lemma p_cases (L : EncTwoLayouts n K k) (i : Fin k) :
    L.p i = 0 ∨ ∃ Z a, L.calPassed = false ∧ L.cal_opt = some (Z, a) ∧
      L.p i = |L.zVal i - L.cVal i| := by
  unfold EncTwoLayouts.p
  rcases hpass : L.calPassed with _ | _ <;> rcases hopt : L.cal_opt with _ | ⟨Z, a⟩
  · left; rfl
  · right; exact ⟨Z, a, rfl, rfl, rfl⟩
  · left; rfl
  · left; rfl

theorem demStage_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) {r : EncDebitReady n K k}
    (hc : DemCtx V inp sv r) :
    SpecDep V (fun x q => q ≤ 3 ∧ PostD (fun o => o.Sem C_w V inp)
      (fun _ => (∀ i, 2 * r.L.mode.Ktax k * r.L.D_err i ≤ r.L.Fsh / (200 * k) * sv i) ∧
        ∀ i, 2 * r.L.mode.Ktax k * r.L.p i ≤ r.L.Fsh / (200 * k) * sv i) x)
      (demStage inp sv r) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKt := r.L.mode.Ktax_pos hk
  obtain ⟨hn1, hn2⟩ := dem_num hk r.L.mode
  rw [← hc.Fsh_eq] at hn1 hn2
  have hδ := OracleDensePrelim.δt_pos hk
  unfold demStage
  split_ifs with h h2
  · set i := h.choose
    have hi := h.choose_spec
    set X := (r.L.wit i).X
    set Y := (r.L.wit i).Y
    have hspec := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
      (fun x => x.2) [(i, X), (i, Y), (inp.r_ref, X)]
    refine (SpecDep.of_spec hspec).map fun vals q ⟨hv, hq⟩ => ⟨by simpa using hq, ?_⟩
    have vX : vals (i, X) = inp.mval V i X.toSet := hv _ (by simp)
    have vY : vals (i, Y) = inp.mval V i Y.toSet := hv _ (by simp)
    have vR : vals (inp.r_ref, X) = inp.mval V inp.r_ref X.toSet := hv _ (by simp)
    have hsi : sv i = inp.mval V i inp.W_slot.toSet := hc.hsv i
    have hsr : sv inp.r_ref = inp.mval V inp.r_ref inp.W_slot.toSet := hc.hsv inp.r_ref
    have hpi := hc.hpos i
    have hpr := hc.hpos inp.r_ref
    rw [vX, vR]
    split_ifs with hX
    · refine ⟨(hc.wit_sub i).1, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hsi, ← hsr]
      exact hX.le
    · refine ⟨(hc.wit_sub i).2, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hsi, ← hsr]
      push Not at hX
      -- the witness gap is large in the row's units
      have hcov := hc.wit_cov i
      have hbig : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i < r.L.D_err i := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have hz : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / 152 <
          |inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i| := by
        rw [← sub_div, abs_div, abs_of_pos hpi, lt_div_iff₀ hpi]
        have : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / 152 * sv i * 152 < 152 *
            |inp.mval V i X.toSet - inp.mval V i Y.toSet| := by
          have e : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / 152 * sv i * 152 =
              r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i := by ring
          rw [e]; linarith
        linarith
      have href := hc.wit_ref i
      have htri : |inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i| ≤
          |inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref X.toSet / sv inp.r_ref| +
            |inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref| := by
        rw [href]
        have := abs_sub (inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref)
          (inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref)
        have e : inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref -
            (inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref) =
            inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i := by ring
        rw [e] at this
        exact this
      linarith
  · set i := h2.choose
    have hi : r.L.Fsh / (200 * k) * sv i < 2 * r.L.mode.Ktax k * r.L.p i := h2.choose_spec
    rcases p_cases r.L i with hp | ⟨Z, a, -, hopt, hpe⟩
    · exfalso
      rw [hp, mul_zero] at hi
      have : 0 ≤ r.L.Fsh / (200 * k) * sv i := by
        rw [hc.Fsh_eq]; have := OracleDensePrelim.Fm_pos hk; have := hc.hpos i; positivity
      linarith
    · rw [hopt]
      refine .pure ⟨Nat.zero_le _, ?_⟩
      rw [hpe] at hi
      obtain ⟨hZW, hzv, hZa⟩ := hc.cal Z a hopt
      refine ⟨hZW, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hc.hsv i, ← hc.hsv a, ← hzv i, hZa]
      have hpi := hc.hpos i
      have hpa := hc.hpos a
      obtain ⟨hci0, hci⟩ := hc.cVal i
      obtain ⟨hca0, hca⟩ := hc.cVal a
      have hbig : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i <
          |r.L.zVal i - r.L.cVal i| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have h1 : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) <
          |r.L.zVal i / sv i - r.L.cVal i / sv i| := by
        rw [← sub_div, abs_div, abs_of_pos hpi, lt_div_iff₀ hpi]; exact hbig
      have h2' : r.L.cVal i / sv i ≤ τR k := by rw [div_le_iff₀ hpi]; exact hci
      have h3 : r.L.cVal a / sv a ≤ τR k := by rw [div_le_iff₀ hpa]; exact hca
      have h4 : 0 ≤ r.L.cVal i / sv i := div_nonneg hci0 hpi.le
      have h5 : 0 ≤ r.L.cVal a / sv a := div_nonneg hca0 hpa.le
      have htri : |r.L.zVal i / sv i - r.L.cVal i / sv i| ≤
          |r.L.zVal i / sv i - r.L.cVal a / sv a| + |r.L.cVal a / sv a - r.L.cVal i / sv i| :=
        abs_sub_le _ _ _
      have h6 : |r.L.cVal a / sv a - r.L.cVal i / sv i| ≤ τR k := by
        rw [abs_le]; constructor <;> linarith
      linarith
  · push Not at h h2
    exact .pure ⟨Nat.zero_le _, fun i => h i, fun i => h2 i⟩

end DemSpec

/-! ## Part 20: The descriptions of the hand-off are the layouts -/

section Views

open OracleEncBotStep2 OracleEncBotAudit

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

lemma cHeld_eq_heldC (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot)
    (R : Fin 2 → DRec k) (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) (s : ℝ) (hs : s = 0) :
    (mkDebitReady inp hk sv S fg zc front (layD inp hk S front base sg g) R pv tw wits).L.cHeld s =
      (layD inp hk S front base sg g).heldC := by
  subst hs
  unfold EncTwoLayouts.cHeld LD.heldC
  by_cases h : S.kind = .equal
  · simp [mkDebitReady, layD, h]
  · simp [mkDebitReady, layD, h]

lemma srcLay_eq (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot)
    (R : Fin 2 → DRec k) (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) (a : Fin 2) :
    (mkDebitReady inp hk sv S fg zc front (layD inp hk S front base sg g) R pv tw wits).L.srcLay
      inp.depot a = (layD inp hk S front base sg g).srcL a := by
  unfold EncTwoLayouts.srcLay LD.srcL
  rw [cHeld_eq_heldC inp hk sv S fg zc front base sg g R pv tw wits 0 rfl]
  rfl

lemma witLay_eq (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot)
    (R : Fin 2 → DRec k) (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) (b : Fin 2) (X Y : CakeSlot) (cal : Option CakeSlot) :
    (mkDebitReady inp hk sv S fg zc front (layD inp hk S front base sg g) R pv tw wits).L.witLay
      inp.depot ⟨b, (layD inp hk S front base sg g).witCore b cal,
        (layD inp hk S front base sg g).hX b, X, (layD inp hk S front base sg g).hY b, Y⟩ =
      (layD inp hk S front base sg g).witV b X Y cal := by
  unfold EncTwoLayouts.witLay EncFineDecisionInput.layout₀ LD.witV
  by_cases h : S.kind = .equal
  · simp only [EncFineDecisionInput.coreLay, EncFineDecisionInput.hostLay, EncTwoLayouts.passIn,
      EncFineDecisionInput.hosts, OracleLastStep2.ExchangeHosts.own₀, EncTwoLayouts.ownedLay,
      splitE, LD.homeB, shLay, List.append_assoc, mkDebitReady, layD, id,
      EncFineDecisionInput.cHeld, LD.heldC, h, ite_true]
  · simp only [EncFineDecisionInput.coreLay, EncFineDecisionInput.hostLay, EncTwoLayouts.passIn,
      EncFineDecisionInput.hosts, OracleLastStep2.ExchangeHosts.own₀, EncTwoLayouts.ownedLay,
      splitE, LD.homeB, shLay, List.append_assoc, mkDebitReady, layD, id,
      EncFineDecisionInput.cHeld, LD.heldC, h, ite_false]

end Views

/-! ## Part 21: The hand-off is valid -/

section ReadyValid

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The hand-off of `OracleEncBotLay` inside `mkDebitReady`, for the calibrated exits. -/
noncomputable def mkSt (_hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (D : LD k) (R : Fin 2 → DRec k)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ) : EncLayReady n K k :=
  { case := layCase S
    mode := modeOf (layCase S)
    W := inp.W_slot
    sv := sv
    P := P
    stock := S
    C_opt := if S.kind = .equal then none else some S.C0
    cVal := fun i => S.bVal i * sv i
    d := inp.depot
    base := D.base
    sg := D.sg
    wg := D.wg
    front := front
    cmp := decide (layCase S = .comparable)
    M := Mopt inp sv (R 0)
    A := ![openTbl inp D pv tw 0, openTbl inp D pv tw 1]
    fg := fg
    zHost := zc.1
    cal := zc.2
    calPassed := calPassedOf zc.2
    runCalibrated := .pure (.completed (fun _ => []) (Equiv.refl _)) }

lemma runCal_eq (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (D : LD k) (R : Fin 2 → DRec k)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) :
    (mkDebitReady inp hk sv S fg zc front D R pv tw wits).L.runCalibrated =
      calibratedOf inp (mkSt inp hk sv S fg zc front D R pv tw) := rfl

variable {V : Fin n → CakeValuation} {inp} {j₀ : ℕ}

/-- **The facts the layout stage establishes before packaging.** -/
structure ReadyHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot) (R : Fin 2 → DRec k)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) (φ vR : ℝ) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S
  Pk : P.k = k
  Pm : P.m = OracleEncBotFull.mH K
  Pframe : P.G = inp.G ∧ P.r_ref = inp.r_ref ∧ P.d_dep = inp.depot
  Pprec : P.q = OracleLastStep1.lastQ k ∧ P.η = OracleLastStep1.lastEta k ∧
    P.δ_raw = OracleLastStep1.lastDelta k
  res : ∀ i, S.bVal i ≤ τR k
  fit : FitOKL inp sv
  hfg : ∀ i s, fg i s = (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet)
  hzc : CalPost V inp sv S zc
  tbl : TblCtx V inp sv (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw φ vR
  sgc : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => sg a (shOrd hk inp.depot i)
  sgr : ∀ a t, (V (refR inp)).val (sg a t).toSet = P.F / k * sv inp.r_ref
  wit : ∀ i, WitPost V inp sv (layD inp hk S (frontOf inp hk sv S fg) base sg g) R
    (openTbl inp (layD inp hk S (frontOf inp hk sv S fg) base sg g) pv tw) i (wits i)

/-- **The calibrated-exit facts of the hand-off.** -/
theorem coreD_mkSt (hinp : inp.Valid j₀ V) {hk : 1 ≤ k} {sv : Fin k → ℝ}
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {base : Fin k → CakeSlot} {sg g : Fin 2 → Fin k → CakeSlot} {R : Fin 2 → DRec k}
    {pv : Fin k × CakeSlot → ℝ} {tw : Fin 2 → Fin k → Fin k → ℝ}
    {wits : Fin k → CakeSlot × CakeSlot} {φ vR : ℝ}
    (h : ReadyHyp V inp hk sv S fg zc base sg g R pv tw wits φ vR) :
    CoreD V inp (mkSt inp hk sv S fg zc (frontOf inp hk sv S fg)
      (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw) := by
  set D := layD inp hk S (frontOf inp hk sv S fg) base sg g with hD
  have hcut := h.tbl.cut
  have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
      inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal h.hpos i X
  refine ⟨rfl, rfl, h.hsv, h.Pk, h.Pm, h.Pframe, h.Pprec, h.stock, rfl, rfl, rfl,
    fun i => ?_, hcut.base, hcut.sg, hcut.wg, decide_eq_true_iff, fun _ => rfl,
    (Mopt_spec (sv := sv) (R := R 0) hinp).1, fun a i t hit => ?_, h.hfg⟩
  · show S.bVal i * sv i = inp.mval V i S.C0.toSet
    rw [h.stock.hbVal i, hnv, div_mul_cancel₀ _ (h.hpos i).ne']
  · have hA : (mkSt inp hk sv S fg zc (frontOf inp hk sv S fg) D R pv tw).A a i t =
        openTbl inp D pv tw a i t := by
      fin_cases a <;> rfl
    rw [hA, (openTbl_eq hinp hcut h.tbl.fix h.tbl.tw_eq a hit).1]
    refine score_congr_sets V inp ?_
    unfold EncLayReady.hold EncLayReady.lay
    have hsQ : (mkSt inp hk sv S fg zc (frontOf inp hk sv S fg) D R pv tw).siteQ = D.sQ := by
      funext s
      unfold EncLayReady.siteQ
      simp only [mkSt, D, layD, sQOf]
      by_cases hc : layCase S = .comparable
      · simp [hc]
      · simp [hc]
    rw [hsQ]
    exact (hold_layOf_set D a t).symm

end ReadyValid

section ReadyValid2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma hX_oth (D : LD k) (a : Fin 2) : D.hX (oth a) = D.Wa a := by
  unfold LD.hX LD.Wa; fin_cases a <;> rfl

lemma hY_oth (D : LD k) (a : Fin 2) : D.hY (oth a) = D.spare a := by
  unfold LD.hY LD.spare; rw [oth_oth]

/-- The stock tolerance is at most the mode's host tolerance. -/
lemma e0_le_mode (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (hq : P.q = OracleLastStep1.lastQ k) (hη : P.η = OracleLastStep1.lastEta k) :
    P.e0 S.kind ≤ (if layCase S = .fine then EncAuditMode.fineMode else
      EncAuditMode.compOrFixed).e0_bound k := by
  have hq' : P.q = ypow k 498 := by rw [hq, lastQ_eq]
  have hη' : P.η = ypow k 1411 := by rw [hη, lastEta_eq]
  have hc : EncAuditMode.compOrFixed.e0_bound k = ypow k 498 := rfl
  have hf : EncAuditMode.fineMode.e0_bound k = ypow k 1411 := rfl
  by_cases hfine : layCase S = .fine
  · rw [ite_eq_left hfine, hf]
    obtain ⟨hkind, -⟩ := kind_of_layCase_fine hfine
    rw [hkind]; show P.η ≤ _; rw [hη']
  · rw [ite_eq_right hfine, hc]
    cases hkind : S.kind
    · show (0 : ℝ) ≤ _; exact (ypow_pos hk 498).le
    · show P.q ≤ _; rw [hq']
    · show P.η ≤ _; rw [hη']; exact ypow_anti hk (by norm_num)

/-- **A special slot and a home backup are interchangeable** at `5 e₀ c_i` in every row that
reads the backup's title or the depot (Sections C.2 and F.2). -/
lemma special_bk {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPG : P.G = inp.G) (hPd : P.d_dep = inp.depot) (j : Fin 8) (t : Fin k) (b : Fin 2) {i : Fin k}
    (hi : (i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) :
    |inp.mval V i (atom S (.sp j)).toSet - inp.mval V i (S.homeBackup (t, b)).toSet| ≤
      5 * P.e0 S.kind * (S.bVal i * sv i) := by
  have hnv : ∀ X, inp.mval V i X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X * sv i := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos i).ne']
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS j
  have hi' : i ∈ P.G.readers (t, b).1 ∪ P.G.readers P.d_dep := by
    rw [hPG, hPd, Finset.mem_union, BipOpenGraph.mem_readers, BipOpenGraph.mem_readers]
    exact hi
  have hb := (hS.hHomeBackupBound (t, b) i hi').2 r
  rw [hnv, hnv, ← sub_mul, abs_mul, abs_of_pos (hpos i), abs_sub_comm]
  show |(OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i (S.homeBackup (t, b)).toSet -
    (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i
      (S.specialSlots.slotAt j).toSet| * sv i ≤ _
  rw [hr]
  calc _ ≤ 5 * P.e0 S.kind * S.bVal i * sv i := mul_le_mul_of_nonneg_right hb (hpos i).le
    _ = _ := by ring

/-- The old-price error passes the demand test (Section D.2 cap `δ_L`). -/
lemma b_fit (hk : 1 ≤ k) {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) (hfit : FitOKL inp sv)
    (m : EncAuditMode) (i : Fin k) :
    2 * m.Ktax k * bErr inp sv i ≤ OracleDensePrelim.Fm k / (200 * k) * sv i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb := hfit (inp.cls i)
  have hb0 := (fitL inp sv (inp.cls i)).b_nonneg
  unfold bErr
  have hpi := hpos i
  have hK : m.Ktax k = (m.κ k)⁻¹ := rfl
  have hκ := m.κ_pos hk
  have hκge := m.κ_ge hk
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  rw [hF]
  -- `2 δ_L / κ ≤ 2 N^{355} ≤ N^{3} / (200 k)`
  have h1 : 2 * m.Ktax k * (fitL inp sv (inp.cls i)).b ≤ 2 * m.Ktax k * δL k :=
    mul_le_mul_of_nonneg_left hb (by have := m.Ktax_pos hk; positivity)
  have h2 : 2 * m.Ktax k * δL k ≤ ypow k 3 / (200 * k) := by
    have e0 : 2 * (m.κ k)⁻¹ * δL k = 2 * δL k / m.κ k := by field_simp
    rw [hK, e0, div_le_div_iff₀ hκ (by positivity)]
    unfold δL
    have e1 : ypow k 1600 = ypow k 1248 * ypow k 352 := ypow_add' k (by norm_num)
    have e2 : ypow k 3 * ypow k 1245 = ypow k 1248 := (ypow_add' k (by norm_num)).symm
    have h3 : ypow k 3 * ypow k 1245 ≤ ypow k 3 * m.κ k :=
      mul_le_mul_of_nonneg_left hκge (ypow_pos hk 3).le
    have h4 : (k : ℝ) * ypow k 352 ≤ ypow k 351 / 1000 := k_mul_ypow_succ hk 351 rfl
    have h5 := ypow_le_one hk 351
    have h6 := (ypow_pos hk 1248).le
    have h7 := (ypow_pos hk 352).le
    have : 2 * ypow k 1600 * (200 * k) ≤ ypow k 1248 := by
      rw [e1]
      have : (k : ℝ) * ypow k 352 ≤ 1 / 1000 := by linarith
      nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_right (h1.trans h2) hpi.le
  calc 2 * m.Ktax k * ((fitL inp sv (inp.cls i)).b * sv i) =
      2 * m.Ktax k * (fitL inp sv (inp.cls i)).b * sv i := by ring
    _ ≤ _ := this

/-- A calibration result exists only for fine stock, and then it is that of Lemma C.3. -/
lemma calPost_some {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (h : CalPost V inp sv S zc)
    {res : CalibrationPrefixResult (Fin k)} (hres : zc.2 = some res) :
    layCase S = .fine ∧
      CalOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V Finset.univ
        S.specialSlots.calHostZ S.bVal zc := by
  by_cases hf : layCase S = .fine
  · exact ⟨hf, (h.1 hf).1⟩
  · have := h.2 hf; rw [this] at hres; cases hres

end ReadyValid2

section ReadyValid3

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `152 ≤ (1000 k)^4`. -/
lemma P_wit_ge (hk : 1 ≤ k) : (152 : ℝ) ≤ P_wit k := by
  unfold P_wit
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (1000 : ℝ) ≤ 1000 * k := by linarith
  have h2 : (1000 : ℝ) ^ 4 ≤ (1000 * k) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
  nlinarith

/-- **The packaged hand-off is valid.** -/
theorem mkDebitReady_valid {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    {hk : 1 ≤ k} {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {base : Fin k → CakeSlot} {sg g : Fin 2 → Fin k → CakeSlot} {R : Fin 2 → DRec k}
    {pv : Fin k × CakeSlot → ℝ} {tw : Fin 2 → Fin k → Fin k → ℝ}
    {wits : Fin k → CakeSlot × CakeSlot} {φ vR : ℝ}
    (h : ReadyHyp V inp hk sv S fg zc base sg g R pv tw wits φ vR)
    (hdD : ∀ i, 2 * (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
        (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.mode.Ktax k *
        (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
          (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.D_err i ≤
      (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
        (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.Fsh / (200 * k) * sv i)
    (hdP : ∀ i, 2 * (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
        (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.mode.Ktax k *
        (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
          (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.p i ≤
      (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
        (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).L.Fsh / (200 * k) * sv i) :
    (mkDebitReady inp hk sv S fg zc (frontOf inp hk sv S fg)
      (layD inp hk S (frontOf inp hk sv S fg) base sg g) R pv tw wits).Valid C_w V inp := by
  classical
  set front := frontOf inp hk sv S fg with hfront
  set D := layD inp hk S front base sg g with hD
  set r := mkDebitReady inp hk sv S fg zc front D R pv tw wits with hr
  set A := openTbl inp D pv tw with hA
  set E := excess inp A (fun a => Mopt inp sv (R a)) (bErr inp sv) with hE
  have hcut := h.tbl.cut
  have hS := h.stock
  have hpos := h.hpos
  have hsv := h.hsv
  have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
      inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal hpos i X
  have hraw : ∀ i X, inp.mval V i X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X * sv i := by
    intro i X; rw [hnv, div_mul_cancel₀ _ (hpos i).ne']
  have hFk : P.F = OracleDensePrelim.Fm k := by
    unfold StockParams.F; rw [h.Pk, stockF_eq]
  obtain ⟨hsp, -, -, -⟩ := ref_atom (D := D) hpos hS h.Pframe.2.1
  -- the witnesses of the hand-off
  have hwitE : ∀ i, r.L.wit i = ⟨oth (bestA E i), D.witCore (oth (bestA E i)) none,
      D.hX (oth (bestA E i)), (wits i).1, D.hY (oth (bestA E i)), (wits i).2⟩ := fun i => rfl
  have hwit0 : r.L.wit0 = ⟨0, D.witCore 0 (calZ zc.2), D.hX 0, emptyAt (D.hX 0), D.hY 0,
      emptyAt (D.hY 0)⟩ := rfl
  have hDerr : ∀ i, r.L.D_err i = max 0 (E (bestA E i) i) := fun i => rfl
  -- calibration
  have hcalZ : ∀ Z, calZ zc.2 = some Z → Z.toSet ⊆ (atom S (.sp 7)).toSet := by
    intro Z hZ
    rcases hz : zc.2 with _ | res
    · rw [hz] at hZ; simp [calZ] at hZ
    · rw [hz] at hZ
      obtain ⟨-, hok⟩ := calPost_some h.hzc hz
      have := (hok.2.2 res (by rw [hz]; rfl)).1
      by_cases hp : res.passed
      · simp [calZ, hp] at hZ
      · simp [calZ, hp] at hZ; rw [← hZ]; exact this
  -- views
  have hview : ∀ w, r.L.IsWit w → ∃ b X Y cal, w = ⟨b, D.witCore b cal, D.hX b, X, D.hY b, Y⟩ ∧
      X.toSet ⊆ (D.hX b).toSet ∧ Y.toSet ⊆ (D.hY b).toSet ∧
      ∀ Z, cal = some Z → Z.toSet ⊆ (atom S (.sp 7)).toSet := by
    rintro w (rfl | ⟨a, rfl⟩)
    · exact ⟨0, _, _, calZ zc.2, hwit0, emptyAt_sub _, emptyAt_sub _, hcalZ⟩
    · obtain ⟨h1, h2, -, -⟩ := h.wit a
      refine ⟨oth (bestA E a), (wits a).1, (wits a).2, none, hwitE a, ?_, ?_, fun Z hZ => by cases hZ⟩
      · rw [hX_oth]; exact h1
      · rw [hY_oth]; exact h2
  have hmode : r.L.mode = if layCase S = .fine then .fineMode else .compOrFixed := rfl
  have he0 := e0_le_mode hk S h.Pprec.1 h.Pprec.2.1
  rw [← hmode] at he0
  have hcv : ∀ i, r.L.cVal i = S.bVal i * sv i := fun i => rfl
  have hbv0 : ∀ i, 0 ≤ S.bVal i := fun i => by
    rw [hS.hbVal i, hnv]; exact div_nonneg ((V _).val_nonneg _) (hpos i).le
  have hcv0 : ∀ i, 0 ≤ r.L.cVal i := fun i => by rw [hcv]; exact mul_nonneg (hbv0 i) (hpos i).le
  have hbk : ∀ (j : Fin 8) t i, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (atom S (.sp j)).toSet - inp.mval V i (S.homeBackup (t, 0)).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i ∧
      |inp.mval V i (atom S (.sp j)).toSet - inp.mval V i (S.homeBackup (t, 1)).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i := by
    intro j t i hi
    have h0 := special_bk hpos hS h.Pframe.1 h.Pframe.2.2 j t 0 hi
    have h1 := special_bk hpos hS h.Pframe.1 h.Pframe.2.2 j t 1 hi
    have hm : 5 * P.e0 S.kind * (S.bVal i * sv i) ≤ 5 * r.L.mode.e0_bound k * r.L.cVal i := by
      rw [hcv]
      have := mul_nonneg (hbv0 i) (hpos i).le
      nlinarith
    exact ⟨h0.trans hm, h1.trans hm⟩
  refine
    { sv_eq := hsv
      b_eq := fun _ => rfl
      fit_ok := h.fit
      ord_zero := fun a hk' => ?_
      shell_part := fun a hk' => h.sgc a
      src_phys := fun a => ?_
      src_score := fun a i t hit => ?_
      wit_phys := fun w hw => ?_
      wit_score := fun w hw i t hit => ?_
      wit_sub := fun w hw => ?_
      wit_ref := fun a => (h.wit a).2.2.1
      M_perfect := fun a => (Mopt_spec (sv := sv) (R := R a) hinp).1
      D_ge := fun a i => ?_
      D_nonneg := fun i => le_max_left _ _
      c_eq := fun i => ?_
      c_pos := fun C hC => ?_
      Fsh_ge := ?_
      anchor_share := ?_
      shell_share := fun a s _ => ?_
      dem_fit := fun i => ?_
      anchor_bk := fun i t hi => (hbk 6 t i hi).1
      T_bk := fun a i t hi => (hbk (tI a) t i hi).2
      wit_cover := fun a => ?_
      wit_bk := fun a i t hi => ⟨(hbk _ t i hi).1, (hbk _ t i hi).1⟩
      zVal_eq := fun Z a hZ i => ?_
      cal_fail := fun hfail => ?_
      mode_eq := rfl
      calibrated := fun C hC hcpos hpass hnf hDc hbc => ?_ }
  · -- ord_zero
    show shOrd hk inp.depot ⟨0, hk'⟩ = inp.depot
    unfold shOrd; exact Equiv.swap_apply_left _ _
  · -- src_phys
    rw [srcLay_eq]; exact D.srcL_phys hcut a
  · -- src_score
    rw [srcLay_eq]; exact (openTbl_eq hinp hcut h.tbl.fix h.tbl.tw_eq a hit).1
  · -- wit_phys
    obtain ⟨b, X, Y, cal, rfl, hXs, hYs, hcal⟩ := hview w hw
    rw [witLay_eq]
    exact (D.witV_phys hcut b hXs hYs cal hcal).1
  · -- wit_score
    obtain ⟨b, X, Y, cal, rfl, hXs, hYs, hcal⟩ := hview w hw
    rw [witLay_eq]
    refine (openTbl_eq hinp hcut h.tbl.fix h.tbl.tw_eq b hit).1.trans ?_
    exact score_congr_sets V inp ((D.witV_phys hcut b hXs hYs cal hcal).2 t).symm
  · -- wit_sub
    obtain ⟨b, X, Y, cal, rfl, hXs, hYs, -⟩ := hview w hw
    exact ⟨hXs, hYs⟩
  · -- D_ge
    show inp.G.rowShortfall (A a) (Mopt inp sv (R a)) i ≤ max 0 (E (bestA E i) i) + bErr inp sv i
    have h1 := le_bestA E a i
    have h2 : E a i = inp.G.rowShortfall (A a) (Mopt inp sv (R a)) i - bErr inp sv i := rfl
    have h3 := le_max_right 0 (E (bestA E i) i)
    linarith
  · -- c_eq
    rw [hcv]
    by_cases he : S.kind = .equal
    · have hC0 := (hS.hEqual he).2.1
      have hb0 : S.bVal i = 0 := by
        rw [hS.hbVal i, hC0, EntranceBank.normVal_empty]
      have hcs : r.L.cSlots = [] := by
        unfold EncTwoLayouts.cSlots; simp [hr, mkDebitReady, he]
      rw [hcs, hb0, zero_mul]
      simp [TK.slotListSet, EnclosedLevelInput.mval]
    · have hcs : r.L.cSlots = [S.C0] := by
        unfold EncTwoLayouts.cSlots; simp [hr, mkDebitReady, he]
      rw [hcs, TK.slotListSet_singleton, hraw, hS.hbVal i]
  · -- c_pos
    have he : S.kind ≠ .equal := by
      intro he
      have : r.L.C_opt = none := by simp [hr, mkDebitReady, he]
      rw [this] at hC; cases hC
    obtain ⟨-, -, -, ⟨iat, hiat, -⟩⟩ := hS.hNonemptyCutoff he
    exact ⟨iat, by rw [hcv]; exact mul_pos hiat (hpos iat)⟩
  · -- Fsh_ge
    show ypow k 16000 ≤ P.F
    rw [hFk]
    have hF3 : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
    rw [hF3]; exact ypow_anti hk (by norm_num)
  · -- anchor_share
    show P.F * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref (atom S (.sp 6)).toSet
    rw [← hsv]
    show P.F * sv inp.r_ref ≤ (V (refR inp)).val (atom D.S (.sp 6)).toSet
    rw [hsp 6]
    exact le_rfl
  · -- shell_share
    show P.F / k * inp.mval V inp.r_ref inp.W_slot.toSet ≤
      inp.mval V inp.r_ref (sg a (shOrd hk inp.depot s)).toSet
    rw [← hsv]
    show P.F / k * sv inp.r_ref ≤ (V (refR inp)).val (sg a (shOrd hk inp.depot s)).toSet
    rw [h.sgr a (shOrd hk inp.depot s)]
  · -- dem_fit
    have hb := b_fit hk hpos h.fit r.L.mode i
    have hFsh : r.L.Fsh = OracleDensePrelim.Fm k := hFk
    rw [← hFsh] at hb
    rw [← hsv]
    have hK := r.L.mode.Ktax_pos hk
    rcases le_total (r.L.D_err i) (max (r.b_err i) (r.L.p i)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (r.b_err i) (r.L.p i) with h2 | h2
      · rw [max_eq_right h2]; exact hdP i
      · rw [max_eq_left h2]; exact hb
    · rw [max_eq_left h1]; exact hdD i
  · -- wit_cover
    rw [hDerr]
    have hcov : max 0 (E (bestA E a) a) ≤ 152 *
        |(V (inp.reader a)).val (wits a).1.toSet - (V (inp.reader a)).val (wits a).2.toSet| :=
      (h.wit a).2.2.2
    unfold EncTwoLayouts.zOf
    rw [hwitE a]
    show max 0 (E (bestA E a) a) ≤ P_wit k * |inp.mval V a (wits a).2.toSet -
      inp.mval V a (wits a).1.toSet|
    have hP := P_wit_ge hk
    have habs := abs_nonneg (inp.mval V a (wits a).2.toSet - inp.mval V a (wits a).1.toSet)
    rw [abs_sub_comm] at habs
    have e : |inp.mval V a (wits a).2.toSet - inp.mval V a (wits a).1.toSet| =
        |(V (inp.reader a)).val (wits a).1.toSet - (V (inp.reader a)).val (wits a).2.toSet| := by
      rw [abs_sub_comm]; rfl
    rw [e]
    have := mul_le_mul_of_nonneg_right hP (abs_nonneg
      ((V (inp.reader a)).val (wits a).1.toSet - (V (inp.reader a)).val (wits a).2.toSet))
    linarith
  · -- zVal_eq
    rcases hz : zc.2 with _ | res
    · have : r.L.cal_opt = none := by simp [hr, mkDebitReady, hz]
      rw [this] at hZ; cases hZ
    · have hco : r.L.cal_opt = some (res.Z, res.attainer) := by simp [hr, mkDebitReady, hz]
      rw [hco] at hZ
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hZ)
      obtain ⟨-, hok⟩ := calPost_some h.hzc hz
      have hzv := (hok.2.2 res (by rw [hz]; rfl)).2.1 i
      show (match zc.2 with | some res => res.zVal i * sv i | none => 0) = _
      rw [hz]
      show res.zVal i * sv i = _
      rw [hzv, hraw]
  · -- cal_fail
    have hfail' : calPassedOf zc.2 = false := hfail
    rcases hz : zc.2 with _ | res
    · rw [hz] at hfail'; cases hfail'
    · rw [hz] at hfail'
      have hpf : res.passed = false := hfail'
      obtain ⟨hfine, hok⟩ := calPost_some h.hzc hz
      obtain ⟨hZsub, hzv, -, hatt, -, -, hw⟩ := hok.2.2 res (by rw [hz]; rfl)
      obtain ⟨hkind, hbpos⟩ := kind_of_layCase_fine hfine
      have hne : S.kind ≠ .equal := by rw [hkind]; simp
      refine ⟨res.Z, res.attainer, S.C0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hr, mkDebitReady, hz]
      · simp [hr, mkDebitReady, hne]
      · rw [hwit0]
        show (res.Z, inp.depot) ∈ D.witCore 0 (calZ zc.2)
        have hcz : calZ zc.2 = some res.Z := by rw [hz]; simp [calZ, hpf]
        rw [hcz]
        unfold LD.witCore LD.calE
        simp [D, layD]
      · rw [hraw, hatt, hcv]
      · intro i; rw [hcv]; exact mul_pos (hbpos i) (hpos i)
      · obtain ⟨w, -, hw'⟩ := hw hpf
        refine ⟨w, ?_⟩
        rw [hcv, hraw]
        have := hpos w
        nlinarith
  · -- calibrated
    have hcd := coreD_mkSt hinp h
    rw [runCal_eq]
    have hne : S.kind ≠ .equal := by
      intro he
      have : r.L.C_opt = none := by simp [hr, mkDebitReady, he]
      rw [this] at hC; cases hC
    have hcase : layCase S = .comparable ∨ layCase S = .nullRes := by
      have := hnf
      show layCase S = .comparable ∨ layCase S = .nullRes
      cases hcs : layCase S
      · exact absurd ((layCase_equal_iff S).mp hcs) hne
      · right; rfl
      · left; rfl
      · exact absurd hcs this
    have hnf' : layCase S ≠ .fine := hnf
    have hmode' : r.L.mode = .compOrFixed := by
      show (if layCase S = .fine then EncAuditMode.fineMode else .compOrFixed) = _
      rw [ite_eq_right hnf']
    have htt : r.L.mode.t_trig k = ypow k 415 := by rw [hmode']; rfl
    have hst_t : (mkSt inp hk sv S fg zc front D R pv tw).mode.t_trig k = ypow k 415 := by
      show (modeOf (layCase S)).t_trig k = _
      rcases hcase with hc | hc <;> rw [hc] <;> rfl
    have hcal : ∀ i, (mkSt inp hk sv S fg zc front D R pv tw).D inp.G 0 i ≤
        C_cal2 * (mkSt inp hk sv S fg zc front D R pv tw).mode.t_trig k *
          (mkSt inp hk sv S fg zc front D R pv tw).cVal i := by
      intro i
      rw [hst_t]
      show inp.G.rowShortfall (A 0) (Mopt inp sv (R 0)) i ≤ C_cal2 * ypow k 415 * r.L.cVal i
      have h1 : inp.G.rowShortfall (A 0) (Mopt inp sv (R 0)) i ≤
          max 0 (E (bestA E i) i) + bErr inp sv i := by
        have h1 := le_bestA E 0 i
        have h2 : E 0 i = inp.G.rowShortfall (A 0) (Mopt inp sv (R 0)) i - bErr inp sv i := rfl
        have h3 := le_max_right 0 (E (bestA E i) i)
        linarith
      have h2 := hDc i
      have h3 := hbc i
      rw [htt] at h2 h3
      rw [hDerr] at h2
      have : bErr inp sv i = r.b_err i := rfl
      rw [this] at h1
      unfold C_cal2
      linarith
    have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
    unfold calibratedOf
    rcases hcase with hc | hc
    · have hc' : (mkSt inp hk sv S fg zc front D R pv tw).case = .comparable := hc
      rw [hc']
      exact compCallback_specD hCw hinp hj hj₀ hpub hcd hc' hcal
    · have hc' : (mkSt inp hk sv S fg zc front D R pv tw).case = .nullRes := hc
      rw [hc']
      exact nullCallback_specD hinp hj hcd hc' hCw0 hcal

end ReadyValid3

/-! ## Part 22: Counting the fixed pieces -/

section FixCount

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma length_hold (L : List (CakeSlot × Fin k)) (t : Fin k) :
    (OLay.hold L t).length = (L.map fun x => if x.2 = t then 1 else 0).sum := by
  induction L with
  | nil => simp [OLay.hold_nil]
  | cons x L ih =>
      rw [OLay.hold_cons]
      by_cases hx : x.2 = t
      · simp only [hx, ite_true, List.length_cons, List.map_cons, List.sum_cons]; omega
      · simp only [hx, ite_false, List.map_cons, List.sum_cons, zero_add]; exact ih

lemma count_grantLay (g : Fin k → CakeSlot) (t : Fin k) :
    ((grantLay g).map fun x => if x.2 = t then 1 else 0).sum = 1 := by
  unfold grantLay
  rw [List.map_map, ← Fin.sum_univ_def]
  simp [Finset.sum_ite_eq']

lemma count_shellL (D : LD k) (g : Fin k → CakeSlot) (t : Fin k) :
    ((D.shellL g).map fun x => if x.2 = t then 1 else 0).sum = 1 := by
  unfold LD.shellL
  rw [List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_def]
  rw [show (∑ s, if D.σ s = t then 1 else 0) = ∑ s, (fun u => if u = t then 1 else 0) (D.σ s) from rfl,
    Equiv.sum_comp D.σ (fun u => if u = t then 1 else 0)]
  simp [Finset.sum_ite_eq']

lemma sum_flatMap'' {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma count_armLay {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (sP sQ : Fin S.numForeground → Fin k) (t : Fin k) :
    ((armLay S sP sQ).map fun x => if x.2 = t then 1 else 0).sum =
      (Finset.univ.filter fun s => sP s = t).card + (Finset.univ.filter fun s => sQ s = t).card := by
  unfold armLay
  rw [sum_flatMap'' , ← Fin.sum_univ_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

/-- **The number of fixed pieces of a title.** -/
lemma length_fixG (D : LD k) (a : Fin 2) (t : Fin k) :
    (D.fixG a t).length = 4 + (Finset.univ.filter fun s => D.sP s = t).card +
      (Finset.univ.filter fun s => D.sQ s = t).card +
      (if D.d = t then 6 + (lo D.S D.W).length else 0) := by
  unfold LD.fixG LD.fixLay
  rw [grantsOf_app, grantsOf_app, grantsOf_app, grantsOf_ownedLay, homeB_grantsOf, homeB_grantsOf,
    tailB_grantsOf]
  simp only [List.length_append, List.length_singleton, length_hold]
  unfold LD.coreF
  simp only [List.map_append, List.sum_append, count_grantLay, count_shellL, count_armLay]
  have hlo : ((loLay D.S D.W D.d).map fun x => if x.2 = t then 1 else 0).sum =
      if D.d = t then (lo D.S D.W).length else 0 := by
    unfold loLay
    rw [List.map_map]
    by_cases h : D.d = t
    · simp [h, Function.comp_def]
    · simp [h, Function.comp_def]
  rw [hlo]
  by_cases h : D.d = t
  · simp [h]; omega
  · simp [h]; omega

end FixCount

section FixBound

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma fixKeys_length_eq (D : LD k) (a : Fin 2) :
    (fixKeys inp D a).length =
      ∑ t, ((OracleDensePrelim.readerReps inp t).card + 1) * (D.fixG a t).length := by
  classical
  unfold fixKeys
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [List.length_flatMap]
  simp [List.sum_replicate, Finset.length_toList]
  ring

lemma readerReps_depot_le (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) :
    (OracleDensePrelim.readerReps inp inp.depot).card ≤ 1 := by
  classical
  unfold OracleDensePrelim.readerReps
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rw [(hinp.depot_private hj₀).1 a (BipOpenGraph.mem_readers.mp ha),
    (hinp.depot_private hj₀).1 b (BipOpenGraph.mem_readers.mp hb)]

lemma readerReps_card_le (t : Fin k) : (OracleDensePrelim.readerReps inp t).card ≤ k := by
  unfold OracleDensePrelim.readerReps
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)

lemma sum_card_fiber {nf : ℕ} (f : Fin nf → Fin k) :
    ∑ t, (Finset.univ.filter fun s => f s = t).card = nf := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin nf)))
    (t := (Finset.univ : Finset (Fin k))) (f := f) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-- **The reading cost of the fixed pieces of a layout**: `O(k + |active| + k m)`, since the
depot has one incoming class. -/
theorem fixKeys_le (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (front : Fin S.numForeground → Fin k)
    (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot) (a : Fin 2) :
    (fixKeys inp (layD inp hk S front base sg g) a).length ≤
      12 * k + 4 * inp.activeEdges.card + (k + 1) * S.numForeground +
        2 * (6 + S.numForeground + (lo S inp.W_slot).length) := by
  classical
  set D := layD inp hk S front base sg g
  rw [fixKeys_length_eq]
  have hlen : ∀ t, (D.fixG a t).length = 4 + (if inp.depot = t then S.numForeground else 0) +
      (Finset.univ.filter fun s => sQOf inp S front s = t).card +
      (if inp.depot = t then 6 + (lo S inp.W_slot).length else 0) := by
    intro t
    rw [length_fixG]
    have hP : (Finset.univ.filter fun s => D.sP s = t).card =
        if inp.depot = t then S.numForeground else 0 := by
      show (Finset.univ.filter fun s : Fin S.numForeground => inp.depot = t).card = _
      by_cases h : inp.depot = t
      · simp [h]
      · simp [h]
    rw [hP]
    rfl
  simp only [hlen]
  have hsum := OracleDensePrelim.sum_readerReps_le (inp := inp)
  have hdep := readerReps_depot_le hinp hj₀
  have hQ := sum_card_fiber (sQOf inp S front)
  -- split the sum into its three parts
  have e : ∀ t, ((OracleDensePrelim.readerReps inp t).card + 1) *
      (4 + (if inp.depot = t then S.numForeground else 0) +
        (Finset.univ.filter fun s => sQOf inp S front s = t).card +
        (if inp.depot = t then 6 + (lo S inp.W_slot).length else 0)) =
      4 * ((OracleDensePrelim.readerReps inp t).card + 1) +
        ((OracleDensePrelim.readerReps inp t).card + 1) *
          (Finset.univ.filter fun s => sQOf inp S front s = t).card +
        (if inp.depot = t then ((OracleDensePrelim.readerReps inp t).card + 1) *
          (6 + S.numForeground + (lo S inp.W_slot).length) else 0) := by
    intro t
    by_cases h : inp.depot = t
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∑ t, 4 * ((OracleDensePrelim.readerReps inp t).card + 1) ≤
      4 * (2 * k + inp.activeEdges.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have h2 : ∑ t, ((OracleDensePrelim.readerReps inp t).card + 1) *
      (Finset.univ.filter fun s => sQOf inp S front s = t).card ≤
      (k + 1) * S.numForeground := by
    calc _ ≤ ∑ t, (k + 1) * (Finset.univ.filter fun s => sQOf inp S front s = t).card :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by
            have := readerReps_card_le (inp := inp) t; omega)
      _ = (k + 1) * S.numForeground := by rw [← Finset.mul_sum, hQ]
  have h3 : ((OracleDensePrelim.readerReps inp inp.depot).card + 1) *
      (6 + S.numForeground + (lo S inp.W_slot).length) ≤
      2 * (6 + S.numForeground + (lo S inp.W_slot).length) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The trivial partition of `W_a`: the whole slot at the first title. -/
def trivWg {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (hk : 1 ≤ k) :
    Fin 2 → Fin k → CakeSlot :=
  fun a t => if t = ⟨0, hk⟩ then atom S (.sp (wI a)) else emptyAt (atom S (.sp (wI a)))

lemma trivWg_part {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (hk : 1 ≤ k)
    (a : Fin 2) : OracleLastEnclosed.IsGrantPartition (atom S (.sp (wI a))) (trivWg S hk a) := by
  refine ⟨fun t => ?_, fun t t' htt => ?_, ?_⟩
  · unfold trivWg; split_ifs
    · exact le_rfl
    · exact emptyAt_sub _
  · show Disjoint (trivWg S hk a t).toSet (trivWg S hk a t').toSet
    unfold trivWg
    by_cases h : t = ⟨0, hk⟩
    · have h' : ¬ t' = ⟨0, hk⟩ := fun h' => htt (h.trans h'.symm)
      simp only [h, h', ite_true, ite_false, emptyAt_toSet]; exact Set.disjoint_empty _
    · simp only [h, ite_false, emptyAt_toSet]; exact Set.empty_disjoint _
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      unfold trivWg at ht
      split_ifs at ht
      · exact ht
      · rw [emptyAt_toSet] at ht; exact absurd ht (Set.notMem_empty z)
    · intro hz
      exact ⟨⟨0, hk⟩, by unfold trivWg; simp only [ite_true]; exact hz⟩

lemma fixLay_mem_srcL (D : LD k) (a : Fin 2) {S : CakeSlot} (hS : S ∈ Lay.slots (D.fixLay a)) :
    S ∈ Lay.slots (D.srcL a) := by
  unfold LD.fixLay at hS
  unfold LD.srcL
  rw [Lay.slots_append, Lay.slots_append, Lay.slots_append, List.mem_append, List.mem_append,
    List.mem_append] at hS
  rw [Lay.slots_append, Lay.slots_append, Lay.slots_append, Lay.slots_append, List.mem_append,
    List.mem_append, List.mem_append, List.mem_append]
  have hown : ∀ L₁ L₂ : List (CakeSlot × Fin k), S ∈ Lay.slots (EncTwoLayouts.ownedLay L₁) →
      S ∈ Lay.slots (EncTwoLayouts.ownedLay (L₁ ++ L₂)) := by
    intro L₁ L₂ h
    unfold EncTwoLayouts.ownedLay at h ⊢
    rw [List.map_append, Lay.slots_append, List.mem_append]
    exact Or.inl h
  rcases hS with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (hown _ _ h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
  · exact Or.inl (Or.inr h)

/-- The fixed pieces lie in the working slot. -/
lemma fixG_sub {B : EntranceBank n (Fin k)} (hk : 1 ≤ k) {D : LD k}
    (hS : PreparedStockValid B V D.P D.S) (hW : D.W = B.bank)
    (hbase : OracleLastEnclosed.IsGrantPartition (atom D.S .baseR) D.base)
    (hsg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom D.S (.sp (tI a))) (D.sg a))
    (a : Fin 2) (t : Fin k) : ∀ S ∈ D.fixG a t, S.toSet ⊆ D.W.toSet := by
  intro S hS'
  set D' : LD k := { D with wg := trivWg D.S hk }
  have hcut : D'.CutOK B V := ⟨hS, hW, hbase, hsg, fun a => trivWg_part D.S hk a⟩
  have hph := LD.srcL_phys hcut a
  have h1 : S ∈ Lay.slots (D'.fixLay a) := (grantsOf_sublist (D.fixLay a) t).subset hS'
  have hmem := fixLay_mem_srcL D' a h1
  rw [show D.W = D'.W from rfl, ← hph.cover]
  intro z hz
  simp only [TK.slotListSet, Set.mem_iUnion]
  exact ⟨S, hmem, hz⟩

end FixBound

/-! ## Part 23: The specification of the layout stage -/

section LayStageSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The postcondition of the module: a verified outcome, or a valid hand-off. -/
def OutPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelOutcome k ⊕ EncDebitReady n K k → Prop
  | .inl o => o.Sem C_w V inp
  | .inr r => r.Valid C_w V inp

/-- The query bound of the layout stage. -/
noncomputable def layBound (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : ℕ :=
  (lo S inp.W_slot).length + (3 * (k - 1) +
    (2 * (12 * k + 4 * inp.activeEdges.card + (k + 1) * S.numForeground +
        2 * (6 + S.numForeground + (lo S inp.W_slot).length)) +
      (2 * (6 * k + 2 * (inp.activeEdges.card + k * dH K + k)) +
        (10 + ((k - 1 + (k - 1)) + (2 * (k + inp.activeEdges.card) + (130 * k + (3 + 0))))))))

lemma stockF_eq' (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) (G : BipOpenGraph (Fin k) (Fin k))
    (r d : Fin k) :
    (OracleLastStep1.lastStockParams k m hm1 hmk G r d).F = OracleDensePrelim.Fm k := by
  unfold StockParams.F; rw [stockF_eq]; rfl

theorem layStageD_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S)
    (hres : ∀ i, S.bVal i ≤ τR k) (hfit : FitOKL inp sv)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s = (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc) :
    SpecDep V (fun out q => q ≤ layBound inp S ∧ OutPost C_w V inp out)
      (layStageD inp hk sv S fg zc) := by
  classical
  have hPk : (OracleEncBotFull.encStockP inp hm1 hmk).k = k := rfl
  have hPm : (OracleEncBotFull.encStockP inp hm1 hmk).m = OracleEncBotFull.mH K := rfl
  have hPframe : (OracleEncBotFull.encStockP inp hm1 hmk).G = inp.G ∧
      (OracleEncBotFull.encStockP inp hm1 hmk).r_ref = inp.r_ref ∧
      (OracleEncBotFull.encStockP inp hm1 hmk).d_dep = inp.depot := ⟨rfl, rfl, rfl⟩
  have hPprec : (OracleEncBotFull.encStockP inp hm1 hmk).q = OracleLastStep1.lastQ k ∧
      (OracleEncBotFull.encStockP inp hm1 hmk).η = OracleLastStep1.lastEta k ∧
      (OracleEncBotFull.encStockP inp hm1 hmk).δ_raw = OracleLastStep1.lastDelta k :=
    ⟨rfl, rfl, rfl⟩
  have hFk : (OracleEncBotFull.encStockP inp hm1 hmk).F = OracleDensePrelim.Fm k :=
    stockF_eq' _ _ _ _ _ _ _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnfm : S.numForeground ≤ OracleEncBotFull.mH K := by
    by_cases heq : S.kind = .equal
    · rw [(hS.hEqual heq).2.2.1]; exact Nat.zero_le _
    · rw [(hS.hNonemptyCutoff heq).2.2.1]; exact le_rfl
  have hnfk : S.numForeground ≤ k := hnfm.trans hmk
  set front := frontOf inp hk sv S fg with hfront
  set B := layBound inp S
  unfold layStageD
  refine SpecDep.map (postA := fun x q => q ≤ B ∧ PostD (fun o => o.Sem C_w V inp)
    (fun r => r.Valid C_w V inp) x) ?_ (fun x q ⟨hq, hx⟩ => ?_)
  rotate_left
  · cases x with
    | error o => exact ⟨hq, hx⟩
    | ok r => exact ⟨hq, hx⟩
  -- stage 1: the leftover
  have h1 := TK.evalSlotListOnFinset_spec V (lo S inp.W_slot) {refR inp}
  rw [Finset.card_singleton, mul_one] at h1
  refine specD_bind (specD_ok h1) fun fLo hfLo => ?_
  have hfLo : fLo (refR inp) = listVal (V (refR inp)) (lo S inp.W_slot) :=
    hfLo _ (Finset.mem_singleton_self _)
  set φ := fLo (refR inp) / sv inp.r_ref with hφ
  set vR := vRef S with hvR
  have hlo : listVal (V (refR inp)) (lo S inp.W_slot) = φ * sv inp.r_ref := by
    rw [hφ, hfLo, div_mul_cancel₀ _ (hpos _).ne']
  have hvR0 : 0 ≤ vR := by
    have h1 := hS.hBaseRemRef
    have h2 := hS.hBaseRemPos
    rw [h1] at h2
    exact h2.le
  -- the base fractions are nonnegative
  have hF0 : 0 ≤ (OracleEncBotFull.encStockP inp hm1 hmk).F := by
    rw [hFk]; exact (OracleDensePrelim.Fm_pos hk).le
  have hbf : ∀ t, 0 ≤ baseFracD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR
      (fun _ => inp.depot) (sQOf inp S front) inp.depot t := by
    intro t
    refine baseFracD_nonneg hk _ _ inp.depot
      (T := (OracleEncBotFull.encStockP inp hm1 hmk).totalCutCount) hF0 ?_ ?_ ?_ ?_ hnfk rfl t
    · rw [hFk]; unfold OracleDensePrelim.Fm N_prec
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      ring_nf; nlinarith [pow_pos hk0 3]
    · rw [hφ, hfLo]
      exact div_nonneg (listVal_nonneg _ _) (hpos _).le
    · rw [hφ, hfLo, div_le_iff₀ (hpos _)]
      exact lo_ref_le hpos hS rfl hsv
    · rw [StockParams.totalCutCount_eq]
      have : (OracleEncBotFull.mH K : ℝ) ≤ k := by exact_mod_cast hmk
      rw [hPm, hPk]; push_cast
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  have htgt := baseTgtD_props hk (OracleEncBotFull.encStockP inp hm1 hmk).F φ hvR0
    (fun _ => inp.depot) (sQOf inp S front) inp.depot
  have htgtEq : ∀ t, baseTgtD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR (fun _ => inp.depot)
      (sQOf inp S front) inp.depot t = baseFracD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR
        (fun _ => inp.depot) (sQOf inp S front) inp.depot t := by
    intro t; unfold baseTgtD; rw [ite_eq_left hbf]
  -- stage 2: the base and shell cuts
  refine specD_bind (specD_ok (cutBS_spec hk hpos hS rfl _ htgt.1 htgt.2)) fun cu hcu => ?_
  obtain ⟨hbaseP, hbaseV, hsgP, hsgC, hsgV⟩ := hcu
  set D₀ := layD inp hk S front cu.1 cu.2 (fun a _ => atom S (.sp (wI a))) with hD₀
  have hsub : ∀ a t, ∀ X ∈ D₀.fixG a t, X.toSet ⊆ inp.W_slot.toSet :=
    fun a t => fixG_sub (B := OracleEncBotStep1.stockBank inp inp.W_slot sv) hk (D := D₀) hS rfl
      hbaseP hsgP a t
  -- stage 3: the fixed pieces
  have hfk0 : (fixKeys inp D₀ 0).length ≤ 12 * k + 4 * inp.activeEdges.card +
      (k + 1) * S.numForeground + 2 * (6 + S.numForeground + (lo S inp.W_slot).length) :=
    fixKeys_le hinp hj₀ hk S front cu.1 cu.2 (fun a _ => atom S (.sp (wI a))) 0
  have hfk1 : (fixKeys inp D₀ 1).length ≤ 12 * k + 4 * inp.activeEdges.card +
      (k + 1) * S.numForeground + 2 * (6 + S.numForeground + (lo S inp.W_slot).length) :=
    fixKeys_le hinp hj₀ hk S front cu.1 cu.2 (fun a _ => atom S (.sp (wI a))) 1
  refine specD_bind (q₁ := 2 * (12 * k + 4 * inp.activeEdges.card + (k + 1) * S.numForeground +
      2 * (6 + S.numForeground + (lo S inp.W_slot).length)))
    (specD_mono (fixStage_spec (C_w := C_w) hinp hsv D₀ hsub) (by omega)) fun pv hfix => ?_
  -- stage 4: the debit marks
  have hWpos : ∀ a i, 0 < (V (inp.reader i)).val (D₀.Wa a).toSet := fun a i =>
    Wa_pos hk hpos hS rfl rfl (wI a) i
  have hdb : debBudget inp sv ≤ 6 * k + 2 * (inp.activeEdges.card + k * dH K + k) := by
    unfold debBudget
    have := exactL_length_le inp sv
    omega
  refine specD_bind (q₁ := 2 * (6 * k + 2 * (inp.activeEdges.card + k * dH K + k)))
    (specD_mono (specD_ok (debStage_spec hinp hfix hWpos)) (by omega)) fun R hR => ?_
  -- stage 5: the model check
  have hc : ModelCtx V inp sv D₀ R φ vR :=
    { hsv := hsv
      hpos := hpos
      stock := hS
      hPr := rfl
      hFk := hFk
      hbase := fun t => (hbaseV t).trans (by rw [htgtEq t]; rfl)
      hsg := hsgV
      hlo := hlo
      pass := hfix.pass
      hnf := hnfk
      hR := hR
      hW := hWpos
      W_eq := rfl }
  refine specD_bind (modelStage_spec hinp hc) fun _ hok => ?_
  -- stage 6: the grants of the working slots
  refine specD_bind (specD_ok (wgStage_spec hinp hc hok)) fun g hg => ?_
  set D := layD inp hk S front cu.1 cu.2 g with hD
  -- stage 7: the audiences read the grants
  have hap : (OracleDenseStockPrelim.auditPairs inp).length ≤ k + inp.activeEdges.card := by
    rw [OracleDenseStockPrelim.length_auditPairs]; exact OracleDensePrelim.sum_readerReps_le
  refine specD_bind (q₁ := 2 * (k + inp.activeEdges.card))
    (specD_mono (specD_ok (wReadStage_spec (V := V) (inp := inp) g)) (by omega)) fun tw htw => ?_
  -- stage 8: the witnesses
  have htbl : TblCtx V inp sv D R pv tw φ vR :=
    { model := ⟨hc.hsv, hc.hpos, hc.stock, hc.hPr, hc.hFk, hc.hbase, hc.hsg, hc.hlo, hc.pass,
        hc.hnf, hc.hR, hc.hW, hc.W_eq⟩
      ok := hok
      cut := ⟨hS, rfl, hbaseP, hsgP, fun a => (hg a).1⟩
      wg_ref := fun a l => (hg a).2 l
      fix := hfix
      tw_eq := htw }
  refine specD_bind (specD_ok (witStage_spec hinp htbl)) fun wits hwits => ?_
  -- stage 9: the demand test
  set r := mkDebitReady inp hk sv S fg zc front D R pv tw wits with hr
  have hhyp : ReadyHyp V inp hk sv S fg zc cu.1 cu.2 g R pv tw wits φ vR :=
    { hsv := hsv
      hpos := hpos
      stock := hS
      Pk := hPk
      Pm := hPm
      Pframe := hPframe
      Pprec := hPprec
      res := hres
      fit := hfit
      hfg := hfg
      hzc := hzc
      tbl := htbl
      sgc := hsgC
      sgr := hsgV
      wit := hwits }
  have hdc : DemCtx V inp sv r :=
    { hsv := hsv
      hpos := hpos
      Fsh_eq := hFk
      wit_ref := fun i => (hwits i).2.2.1
      wit_sub := fun i => by
        obtain ⟨h1, h2, -, -⟩ := hwits i
        refine ⟨h1.trans ?_, h2.trans ?_⟩
        · exact atom_sub hS _
        · exact atom_sub hS _
      wit_cov := fun i => by
        have := (hwits i).2.2.2
        show max 0 _ ≤ 152 * |(V (inp.reader i)).val (wits i).1.toSet -
          (V (inp.reader i)).val (wits i).2.toSet|
        exact this
      cal := fun Z a hZ => by
        rcases hz : zc.2 with _ | res
        · have : r.L.cal_opt = none := by simp [hr, mkDebitReady, hz]
          rw [this] at hZ; cases hZ
        · have hco : r.L.cal_opt = some (res.Z, res.attainer) := by simp [hr, mkDebitReady, hz]
          rw [hco] at hZ
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hZ)
          obtain ⟨-, hok'⟩ := calPost_some hzc hz
          obtain ⟨hZs, hzv, -, hatt, -⟩ := hok'.2.2 res (by rw [hz]; rfl)
          have hraw : ∀ i X, inp.mval V i X =
              (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X * sv i := by
            intro i X
            rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos i).ne']
          refine ⟨hZs.trans (atom_sub hS (.sp 7)), fun i => ?_, ?_⟩
          · show (match zc.2 with | some res => res.zVal i * sv i | none => 0) = _
            rw [hz]
            show res.zVal i * sv i = _
            rw [hzv, hraw]
          · rw [hraw, hatt]; rfl
      cVal := fun i => by
        have hb0 : 0 ≤ S.bVal i := by
          rw [hS.hbVal i, OracleEncBotStep1.stockBank_normVal hpos]
          exact div_nonneg ((V _).val_nonneg _) (hpos i).le
        refine ⟨mul_nonneg hb0 (hpos i).le, ?_⟩
        show S.bVal i * sv i ≤ τR k * sv i
        exact mul_le_mul_of_nonneg_right (hres i) (hpos i).le }
  refine specD_bind (demStage_spec hinp hdc) fun _ ⟨hdD, hdP⟩ => ?_
  exact specD_pure (mkDebitReady_valid hCw hinp hj hj₀ hpub hhyp hdD hdP)

end LayStageSpec

/-! ## Part 24: The specification of the module -/

/-- Constant of the query bound of the debit layout stage. -/
noncomputable def C_w_enc_debit : ℝ := 10 ^ 6

section MainSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma kdH_le (hkK : k ≤ K) : ((k * dH K : ℕ) : ℝ) ≤ AH K := by
  unfold dH GlobalComplexity.cutoffD AH GlobalComplexity.budgetA
  have hd : ((K / GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℕ) : ℝ) ≤
      (K : ℝ) / GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := Nat.cast_div_le
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  push_cast
  calc (k : ℝ) * ((K / GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℕ) : ℝ)
      ≤ (K : ℝ) * ((K : ℝ) / GlobalComplexity.scaleT (GlobalComplexity.levelsH K)) :=
        mul_le_mul hkK' hd (by positivity) (by positivity)
    _ = (K : ℝ) ^ 2 / GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by ring

/-- The query bound after the stock. -/
noncomputable def afterBound (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : ℕ :=
  6 * k + 3 * inp.activeEdges.card + (inp.numCls * (S.numForeground * 2) + (3 * k + layBound inp S))

theorem afterStockD_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) :
    SpecDep V (fun out q => q ≤ afterBound inp S ∧ OutPost C_w V inp out)
      (afterStockD inp hk sv S) := by
  classical
  have hpos : ∀ a, 0 < sv a := fun a => by rw [hsv]; exact hinp.mval_pos a
  unfold afterStockD
  by_cases hfit : FitOKL inp sv
  swap
  · rw [ite_eq_left hfit]
    refine (payTreeL_spec (C_w := C_w) hinp hj hsv hfit).map fun out q ⟨hq, hsem⟩ => ⟨?_, hsem⟩
    unfold afterBound; omega
  rw [ite_eq_right (not_not.mpr hfit)]
  by_cases hx : ∃ i, τR k < S.bVal i
  · rw [dite_eq_left hx]
    exact .pure ⟨Nat.zero_le _, reserve_disc_sem' (C_w := C_w) hk hsv hpos hS rfl rfl
      (Classical.choose_spec hx)⟩
  · rw [dite_eq_right hx]
    have hres : ∀ i, S.bVal i ≤ τR k := fun i => by
      push Not at hx; exact hx i
    have hfit' : FitOKL inp sv := hfit
    refine (SpecDep.of_spec (readArms_spec V inp S)).bind fun fgC q₁ ⟨hfgC, hq₁⟩ => ?_
    refine (SpecDep.of_spec (calStage_spec hpos hS rfl rfl hk hres)).bind
      fun zc q₂ ⟨hzc, hq₂⟩ => ?_
    refine (layStageD_spec hCw hinp hj hj₀ hpub hk hsv hpos hS hres hfit' (fun i s => ?_) hzc).mono
      fun out q₃ ⟨hq₃, hout⟩ => ⟨?_, hout⟩
    · rw [hfgC]; rfl
    · unfold afterBound; omega

/-- **The query count of the module** fits half of the level budget. -/
lemma debit_queries_le {C_w : ℝ} (hCw : C_w_enc_debit ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ k + 4000 * k * OracleEncBotFull.mH K + 6 * (k + inp.activeEdges.card) + 6 * k)
    (hq₂ : q₂ ≤ afterBound inp S) :
    ((q₁ + q₂ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_debit; norm_num) hCw
  have hnc : inp.numCls ≤ k := OracleDenseC2Prelim.numCls_le hinp
  have hnf := nf_le_mH hS
  have hlo := lo_length S inp.W_slot
  have hnfk : S.numForeground ≤ k := hnf.trans hmk
  unfold afterBound layBound at hq₂
  -- a natural-number bound in terms of `k m_H`, `k`, `|active|` and `k d_H`
  have h1 : inp.numCls * (S.numForeground * 2) ≤ 2 * (k * OracleEncBotFull.mH K) := by
    have := Nat.mul_le_mul hnc (Nat.mul_le_mul_right 2 hnf); linarith
  have h2 : (k + 1) * S.numForeground ≤ 2 * (k * OracleEncBotFull.mH K) := by
    have : (k + 1) * S.numForeground ≤ (k + k) * OracleEncBotFull.mH K :=
      Nat.mul_le_mul (by omega) hnf
    linarith
  have hkm : k ≤ k * OracleEncBotFull.mH K := Nat.le_mul_of_pos_right _ hm1
  have e1 : 4000 * k * OracleEncBotFull.mH K = 4000 * (k * OracleEncBotFull.mH K) := by ring
  rw [e1] at hq₁
  have hN : q₁ + q₂ ≤ 4100 * (k * OracleEncBotFull.mH K) + 300 * k +
      30 * inp.activeEdges.card + 4 * (k * dH K) + 300 := by
    omega
  have hNR : ((q₁ + q₂ : ℕ) : ℝ) ≤ 4100 * ((k * OracleEncBotFull.mH K : ℕ) : ℝ) + 300 * k +
      30 * (inp.activeEdges.card : ℝ) + 4 * ((k * dH K : ℕ) : ℝ) + 300 := by
    exact_mod_cast hN
  refine fits_budget hinp hj hCw0 (by norm_num) (c := 30000) ?_ ?_
  · have a1 := kmH_le_AH hinp
    have a2 := k_le_AH hinp
    have a3 := act_le_AH hinp hj
    have a4 := kdH_le (k := k) hinp.k_le
    have a5 := one_le_AH hinp
    linarith
  · unfold C_w_enc_debit at hCw; linarith

/-- **Specification of the enclosed last-scale debit layout stage** (Lemma C.5 at `j = H + 1`,
Appendix D and Sections F.2–F.4). Every run returns a verified outcome, or a valid hand-off
(`EncDebitReady.Valid`), within half of `levelWorkBudget C_w K inp.j` queries, for
`C_w ≥ C_w_enc_debit`. -/
theorem runEncDebitLay_spec {C_w : ℝ} (hCw : C_w_enc_debit ≤ C_w) (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧
      OutPost C_w V inp out) (runEncDebitLay inp) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw' : C_w_enc_lay ≤ C_w := by
    unfold C_w_enc_lay; unfold C_w_enc_debit at hCw; linarith
  have hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k :=
    ⟨OracleEncBotFull.one_le_mH (hk.trans hinp.k_le), OracleEncBotFull.mH_le_k hinp.K_lt⟩
  unfold runEncDebitLay
  rw [dite_eq_left hm]
  refine (OracleEncBotFull.runEncStock_spec C_w hinp hj₀ hm.1 hm.2).bind
    fun out q₁ ⟨hq₁, hpost⟩ => ?_
  cases out with
  | inl o =>
      refine .pure ⟨?_, hpost.1⟩
      have hCw24 : (24000 : ℝ) ≤ C_w := by unfold C_w_enc_debit at hCw; linarith
      have := OracleEncBotFull.encStock_queries_le hCw24 hinp hj
      have hq : ((q₁ + 0 : ℕ) : ℝ) ≤ ((k + 4000 * k * OracleEncBotFull.mH K +
          6 * (k + inp.activeEdges.card) + 6 * k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : q₁ + 0 ≤ _)
      linarith
  | inr p =>
      obtain ⟨hsv, hS⟩ := hpost
      refine (afterStockD_spec hCw' hinp hj hj₀ hpub (hm.1.trans hm.2) hsv hS).mono
        fun out q₂ ⟨hq₂, hv⟩ => ⟨debit_queries_le hCw hinp hj hk hS hq₁ hq₂, hv⟩

end MainSpec

end LeanCubic.UpperBound.OracleEncBotDebitLay
