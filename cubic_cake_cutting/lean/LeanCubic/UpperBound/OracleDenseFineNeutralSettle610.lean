import LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
import LeanCubic.UpperBound.OracleDenseFineNeutralPayF5
import LeanCubic.UpperBound.OracleDenseMasterV4

/-!
# The settlement on the awarded holdings, and the complete neutral fine-stock step

`OracleDenseFineNeutralRestore610` builds the front of the neutral fine-stock step and leaves the
settlement of its restoration as an input (`SettleValid`). `OracleDenseFineNeutralPayF5` builds
Section F.5 on the awarded holdings. This module builds the settlement and joins the two, so that
the neutral `.fine` step runs with no callback (`runNeutralFineComplete`). We want every outcome to
have the guarantee of the audit within `33/64` of the level budget, and to hold no refunds on a
graph division (`runNeutralFineComplete_spec`), so that the step fits the recursion of
`OracleDenseMasterV4`.

## The idea

After the checks of the restoration pass, the kept outcome lives on the posted table, but we must
return it on the awarded holdings, with the reserve `remSlotsNb = untakenNb ++ [pk.rem]` paid out.
We cut `pk.rem` along the stock order so that, in the cutting row, every title's reserve grant is
worth exactly `1/k` of the reserve, with the untaken packets at the depot. Then every open
incidence tests its grant at `δ = N^{-750}` of the row's bank.

* *If every grant passes*, a row's grants differ by at most `2 δ` of its bank. The bank bound at
  `N^{-610}` turns this into `N^{-140}` of the held chart's effective value, and the awarded
  holdings fall below the posted table by at most `N^{-136}` of it and reach it at the matched
  title (`cmp`). So a continuation keeps its shortfall and its leads, a measured account keeps the
  whole entrance graph, and a graph account keeps its guards, with the matched title as the
  witness. This last step needs the held chart to have no refunds, which the children guarantee
  (`GraphNoRefund`).
* *If a grant fails*, we keep the account on the bank `E ⊔ pk.rem`, with the untaken packets at the
  depot and the entrance graph. Every packet passed its test at `N^{-900}`, so the untaken packets
  are a common multiple of `pk.rem` in every row, up to `N^{-890}` of it (`exists_rho`). Then the
  failing row and the cutting row differ by `δ / 2` in shares of the bank, on `pk.rem` itself or on
  the failed piece (`fail_gap`), and Lemma F.2 measures this (`bank_sem`).

## The protocol

1. *The front* of `OracleDenseFineNeutralRestore610` (`runNeutralFront610`), with the children run
   through `recG`, the restoration `restore610 stl610`, and Section F.5 on the awarded holdings
   (`kF5c`).
2. *The settlement* (`stl610`). Read the untaken packets, `pk.rem` and the held chart in every
   reader, cut `pk.rem` in the cutting row (`k - 1` cuts), read each piece in the readers of its
   title, and test every open incidence. After a failed test, read the failed piece in every
   reader and measure (`failOut`). After a passed one, read the settled grants in the readers of
   their titles, which gives the continuation's table, and lift the kept outcome (`passOut`).

## What the module proves

* *The arithmetic* (Part 2): the errors at `N^{-610}` (`settle_err`, `back_err`), the lead of a
  graph return (`lead_gap`), and the separation of a failed grant (`fail_gap`, `exists_rho`).
* *The fragmentation* of the settled grants (`fragS`).
* *The settlement* (Parts 3 to 6): from the facts `StlHyp`, every outcome has the guarantee of the
  audit and holds no refunds on a graph division (`pass_sem`, `fail_out_sem`, `stl610_spec`), within
  `30000 A_{j-1}` queries (`stlQ_le`). The restoration provides these facts (`stlHyp_of`).
* *No refunds at every exit* (Part 7): the hand-off of a missed packet (`leaves_missHandOff`), the
  unfunded exit and Section F.5 on the awarded holdings (`leaves_payF5`).
* *The step* (Parts 8 and 9): the restoration within `1/64` (`restore610_validG`), the audit and the
  probe, the branch of passed packets and the front with no refunds on a graph division, and
  `runNeutralFineComplete_spec`.

## Where this departs from the prompt

* *`GraphNoRefund` is the one of `OracleDenseMasterV4`.* That module appeared alongside this one,
  with the same definition and `MasterPostV4 = MasterPost ∧ GraphNoRefund`, and with the leaf
  lemmas of the F.1 core, of the fine runner and of Section F.5. We import it and export its
  `GraphNoRefund` under this namespace, so that the step plugs into `DenseLevelStepRunnerV4`
  without a translation.
* *`SettleValid` is not met as stated*, since the guards of a graph return need the children's
  `GraphNoRefund`, and the fragmentation needs `ChildrenOK`. We restate the restoration's guarantee
  with both (`Restore610ValidG`), and repeat the proofs of the audit and the probe, of the branch
  of passed packets and of the front of `OracleDenseFineNeutralRestore610` with it. The trees are
  those of that module.
* *The children run through `recG`*, which keeps a return with no refunds on a graph division and
  empties any other. On children meeting `MasterPostV4` it changes nothing, and it lets the
  hand-off of a missed packet, which restores the children's accounts, keep the invariant leaf by
  leaf.
* *The smaller piece of the cut sits at the depot's position*, not at the first position of the
  stock order. So the holdings are those of Section F.5 (`holdF5`) in both outcomes, and the cut is
  one family in the stock order.
* *The continuation's table is read*, since a protocol cannot compute `inp.score V fg'`. The read
  costs at most `21002 A_{j-1}` by the fragmentation of the holdings.
* *The two witness structures differ.* The probe's `SignedRecutWit` and the one of Section F.5 have
  the same fields, and `kF5c` converts one into the other (`cvtWit`).
-/


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/- No refunds on a graph return (Paper line 3060): the invariant `GraphNoRefund` of
`OracleDenseMasterV4`, exported under this namespace. -/
export LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 1: The settlement -/

section Defs

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb layX)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow readerSet)
open LeanCubic.UpperBound.OracleDenseAuditG3 (titleReaders tailAccount)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal bankAcct)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseFinePayExits (nilF)
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610 (SettleFam)

variable {n K k : ℕ}

/-- The tolerance of the settlement on the awarded holdings, `δ = N^{-750}`. -/
noncomputable def δst (k : ℕ) : ℝ := ypow k 750

/-- The quotas of the cut of `pk.rem`: every title gets `(u + c) / k` in the cutting row, less the
untaken packets `u` at the position `t₀` of the depot. -/
noncomputable def qCut (k : ℕ) (u c : ℝ) (t₀ : Fin k) : Fin k → ℝ :=
  fun t => (u + c) / k - if t = t₀ then u else 0

variable (inp : EnclosedLevelInput n K k)

/-- The holdings of the settlement: the awarded holdings of layout `a` with the untaken packets
at the depot. -/
noncomputable def holdS (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) : Fin k → List CakeSlot :=
  holdF5 inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps)

open Classical in
/-- **The outcome of a passed settlement**: a continuation, or the graph division of its tail when
the child's graph is not elementary; a measured account on the entrance graph; or the child's
account of another kind. -/
noncomputable def passOut (fg : Fin k → List CakeSlot) (newA : Fin k → Fin k → ℝ) :
    Proposal k → EnclosedLevelOutcome k
  | .cont T G' M' =>
      if G'.IsElementary then .continued fg T G' M' newA
      else .earlyDivision (tailAccount fg T G' M') .graph
  | .div E G_div M kind =>
      match kind with
      | .measured i₁ i₂ => .earlyDivision ⟨fg, E, inp.G, M⟩ (.measured i₁ i₂)
      | .graph => .earlyDivision ⟨fg, E, G_div, M⟩ .graph
      | .null => .earlyDivision ⟨fg, E, G_div, M⟩ .null

open Classical in
/-- **The outcome of a failed settlement**: the account on the bank `E ⊔ pk.rem`, measured on
`pk.rem` itself or on the failed piece `X`, whichever separates the failing row from the cutting
row by `δ / 2` in physical shares of the bank. -/
noncomputable def failOut (hold : Fin k → List CakeSlot) (E : List (TK.WeightedSlot (Fin k)))
    (C : CakeSlot) (M : Fin k ≃ Fin k) (fE fC : Fin n → ℝ) (i₀ : Fin k) (X : CakeSlot)
    (fX : Fin n → ℝ) : EnclosedLevelOutcome k :=
  if δst k / 2 ≤ |fC (inp.reader i₀) / (fE (inp.reader i₀) + fC (inp.reader i₀)) -
      fC (inp.reader inp.r_ref) / (fE (inp.reader inp.r_ref) + fC (inp.reader inp.r_ref))| then
    .earlyDivision (bankAcct inp hold E C M C
      ((fC (inp.reader i₀) / (fE (inp.reader i₀) + fC (inp.reader i₀)) +
        fC (inp.reader inp.r_ref) / (fE (inp.reader inp.r_ref) + fC (inp.reader inp.r_ref))) / 2))
      (.measured i₀ inp.r_ref)
  else
    .earlyDivision (bankAcct inp hold E C M X
      ((fX (inp.reader i₀) / (fE (inp.reader i₀) + fC (inp.reader i₀)) +
        fX (inp.reader inp.r_ref) / (fE (inp.reader inp.r_ref) + fC (inp.reader inp.r_ref))) / 2))
      (.measured i₀ inp.r_ref)

/-- Row `x`'s reading of the reserve grant of title `l`: the untaken packets at the depot, and the
piece of `pk.rem`. -/
noncomputable def obsL (fU : Fin n → ℝ) (fP : Fin k → Fin n → ℝ) (l : Fin k) (x : Fin n) : ℝ :=
  (if l = depot₀ inp then fU x else 0) + fP l x

open Classical in
/-- An incidence `(i, l)` whose reserve grant misses `(u_i + c_i) / k` by more than `δ` times the
bank `E ⊔ remSlotsNb`. -/
def StlBad (fU fC fE : Fin n → ℝ) (fP : Fin k → Fin n → ℝ) (e : Fin k × Fin k) : Prop :=
  e ∈ inp.G.edges ∧
    δst k * (fE (inp.reader e.1) + fU (inp.reader e.1) + fC (inp.reader e.1)) <
      |obsL inp fU fP e.2 (inp.reader e.1) -
        (fU (inp.reader e.1) + fC (inp.reader e.1)) / k|

open Classical in
/-- **The test of the reserve grants.** A failed incidence reads its piece of `pk.rem` in every
reader and keeps the account on the bank. Otherwise the settled grants are read in the readers of
their titles, and the kept outcome is lifted. -/
noncomputable def stlTest (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (p : Proposal k) (fU fC fE : Fin n → ℝ)
    (P : Fin k → CakeSlot) (fP : Fin k → Fin n → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  if hf : ∃ e, StlBad inp fU fC fE fP e then
    (TK.evalSlotListOnFinset [P (stockOrder k hf.choose.2)] (readerSet inp)).map fun fX =>
      failOut inp (holdS inp hk r pk a steps recut) p.held pk.rem (recMatch inp.M₀ steps) fE fC
        hf.choose.1 (P (stockOrder k hf.choose.2)) fX
  else
    (runFin k fun l => TK.evalSlotListOnFinset (holdS inp hk r pk a steps recut l ++
        [P (stockOrder k l)]) (titleReaders inp l)).map fun fG =>
      passOut inp (fun l => holdS inp hk r pk a steps recut l ++ [P (stockOrder k l)])
        (fun i l => inp.A_mod i l + fG l (inp.reader i)) p

open Classical in
/-- **The cut of `pk.rem`** in the cutting row along the stock order, so that every title's reserve
grant is worth `(u + c) / k` to it, and the readings of the pieces in the readers of their
titles. -/
noncomputable def stlCut (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (p : Proposal k) (fU fC fE : Fin n → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∀ t, 0 ≤ qCut k (fU (inp.reader inp.r_ref)) (fC (inp.reader inp.r_ref))
      (stockOrder k (depot₀ inp)) t then
    (TK.cutConsecutiveSubslots (inp.reader inp.r_ref) k hk pk.rem
        (qCut k (fU (inp.reader inp.r_ref)) (fC (inp.reader inp.r_ref))
          (stockOrder k (depot₀ inp)))).bind fun P =>
      (runFin k fun l => TK.evalSlotListOnFinset [P (stockOrder k l)] (titleReaders inp l)).bind
        fun fP => stlTest inp hk r pk a steps recut p fU fC fE P fP
  else .pure (nilF inp)

/-- **The settlement on the awarded holdings** (Appendix G.3). Read the untaken packets, the
remainder `pk.rem` and the held chart in every reader, cut `pk.rem`, test every open incidence,
and lift the kept outcome or measure the failed grant on the bank. -/
noncomputable def stl610 : SettleFam n K k :=
  fun inp r pk _st _extP a steps recut p =>
    if hk : 1 ≤ k then
      (TK.evalSlotListOnFinset (untakenNb inp hk r pk (recMatch inp.M₀ steps))
          (readerSet inp)).bind fun fU =>
      (TK.evalSlotListOnFinset [pk.rem] (readerSet inp)).bind fun fC =>
      (TK.evalSlotListOnFinset (p.held.map TK.WeightedSlot.slot) (readerSet inp)).bind fun fE =>
        stlCut inp hk r pk a steps recut p fU fC fE
    else .pure (nilF inp)

end Defs

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 2: The arithmetic of the settlement -/

section Arith

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_le_one ypow_one_le ypow_succ_le ypow_one k_mul_y θf)
open LeanCubic.UpperBound.OracleDenseG3Restore (leadCoef levelFacts LevelFacts)

variable {k : ℕ}

lemma δst_pos (hk : 1 ≤ k) : 0 < δst k := ypow_pos hk 750

lemma eBack_eq (k : ℕ) : OracleDenseFineNeutral.eBack k = ypow k 747 := by
  unfold OracleDenseFineNeutral.eBack
  rw [OracleDenseC2Prelim.yp_def, ypow_def]

/-- `k N^{-(m+1)} ≤ N^{-m}`. -/
lemma k_ypow_succ_le (hk : 1 ≤ k) (m : ℕ) : (k : ℝ) * ypow k (m + 1) ≤ ypow k m := by
  rw [ypow_add' k (rfl : m + 1 = m + 1), ypow_one]
  have h := k_mul_y hk
  have h0 := (ypow_pos hk m).le
  have e : (k : ℝ) * (ypow k m * (N_prec k)⁻¹) = ypow k m * ((k : ℝ) * (N_prec k)⁻¹) := by ring
  rw [e, h]
  linarith

/-- **The settlement error at `N^{-610}`**: two grants that pass the test differ by at most
`2 δ B ≤ N^{-140} U` in a row whose bank `B` is at most `N^{610} U / 2`. -/
lemma settle_err (hk : 1 ≤ k) {B U : ℝ} (hB : 2 * ypow k 610 * B ≤ U) :
    2 * δst k * B ≤ ypow k 140 * U := by
  unfold δst
  rw [ypow_add' k (show 140 + 610 = 750 by norm_num)]
  have h0 := (ypow_pos hk 140).le
  calc 2 * (ypow k 140 * ypow k 610) * B = ypow k 140 * (2 * ypow k 610 * B) := by ring
    _ ≤ ypow k 140 * U := mul_le_mul_of_nonneg_left hB h0

/-- **The back error at `N^{-610}`**: `k e_back c ≤ N^{-136} U` when `c ≤ 2 B`. -/
lemma back_err (hk : 1 ≤ k) {c B U : ℝ} (hc : c ≤ 2 * B) (hB : 2 * ypow k 610 * B ≤ U)
    (hU : 0 ≤ U) : (k : ℝ) * OracleDenseFineNeutral.eBack k * c ≤ ypow k 136 * U := by
  rw [eBack_eq]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h747 : ypow k 747 = ypow k 137 * ypow k 610 := ypow_add' k (by norm_num)
  have h1 : (k : ℝ) * ypow k 137 ≤ ypow k 136 := k_ypow_succ_le hk 136
  have hp := (ypow_pos hk 137).le
  have hp6 := (ypow_pos hk 610).le
  have h2 : (k : ℝ) * ypow k 747 * c ≤ (k : ℝ) * ypow k 747 * (2 * B) :=
    mul_le_mul_of_nonneg_left hc (by rw [h747]; positivity)
  have h3 : (k : ℝ) * ypow k 747 * (2 * B) = ((k : ℝ) * ypow k 137) * (2 * ypow k 610 * B) := by
    rw [h747]; ring
  have h4 : ((k : ℝ) * ypow k 137) * (2 * ypow k 610 * B) ≤ ((k : ℝ) * ypow k 137) * U :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h5 : ((k : ℝ) * ypow k 137) * U ≤ ypow k 136 * U := mul_le_mul_of_nonneg_right h1 hU
  linarith

lemma small_eps (hk : 1 ≤ k) : ypow k 136 + ypow k 140 ≤ eps_g_tol TK.T_trial k / 2 := by
  rw [OracleDenseAuditF5.eps_g_eq hk]
  have h1 := ypow_anti hk (show 36 ≤ 136 by norm_num)
  have h2 := ypow_anti hk (show 36 ≤ 140 by norm_num)
  have h3 := (ypow_pos hk 36).le
  linarith

/-- At a dense level, `a_j / k ≥ 48 N^{-83}`. -/
lemma atol_ge {K j : ℕ} (hk : 1 ≤ k) (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k)
    (hj : j ≤ GlobalComplexity.levelsH K) : 48 * ypow k 83 ≤ a_tol TK.A_trial k j / k := by
  have h := OracleDenseAuditF5.θ_le_atol hk hK hKk hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk0]
  unfold θf at h
  linarith

lemma small_a {K j : ℕ} (hk : 1 ≤ k) (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k)
    (hj : j ≤ GlobalComplexity.levelsH K) :
    ypow k 136 + ypow k 140 ≤ a_tol TK.A_trial k j / k / 4 := by
  have h := atol_ge hk hK hKk hj
  have h1 := ypow_anti hk (show 83 ≤ 136 by norm_num)
  have h2 := ypow_anti hk (show 83 ≤ 140 by norm_num)
  have h3 := (ypow_pos hk 83).le
  linarith

lemma atol_le (hk : 1 ≤ k) (j : ℕ) : a_tol TK.A_trial k j / k ≤ ypow k 20 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h8 : (8 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy : 0 ≤ (N_prec k)⁻¹ ^ TK.A_trial := by unfold N_prec; positivity
  have ha : a_tol TK.A_trial k j ≤ ypow k 20 := by
    unfold a_tol
    rw [show TK.A_trial = 20 from rfl] at hy ⊢
    rw [ypow_def]
    exact mul_le_of_le_one_left (ypow_pos hk 20).le h8
  have ha0 : 0 ≤ a_tol TK.A_trial k j := by unfold a_tol N_prec; positivity
  calc a_tol TK.A_trial k j / k ≤ a_tol TK.A_trial k j := div_le_self ha0 hk1
    _ ≤ ypow k 20 := ha

/-- The number of dense levels is small: `H + 2 ≤ 3 k`. -/
lemma H_add_two_le {K : ℕ} (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k) :
    ((H_levels K + 2 : ℕ) : ℝ) ≤ 3 * k := by
  have hT := scaleT_levelsH_le_of_cutoff hK
  have hH : H_levels K ≤ GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by
    unfold GlobalComplexity.scaleT
    have h1 : H_levels K < 128 ^ H_levels K := Nat.lt_pow_self (by norm_num)
    have h2 : 128 ^ H_levels K ≤ 128 ^ (5 * H_levels K) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have : GlobalComplexity.levelsH K = H_levels K := rfl
    rw [this]
    omega
  have : H_levels K + 2 ≤ 3 * k := by omega
  exact_mod_cast this

/-- **The lead of a graph return**: the leads of the kept account, less three quarters of the
division tolerance and the settlement's errors, still exceed `γ_j`. -/
lemma lead_gap {K j : ℕ} (hk : 1 ≤ k) (hK : 25600 ^ 50 ≤ K) (hKk : K < 2 * k) :
    gamma_margin K j + 3 / 4 * (a_tol TK.A_trial k j / k) + ypow k 136 + ypow k 140 ≤
      leadCoef K k j := by
  unfold leadCoef gamma_margin
  have hH := H_add_two_le (k := k) hK hKk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hHpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
  have e : 12 + ((j + 1 : ℕ) : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) =
      12 + (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) + 1 / ((H_levels K + 2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e]
  have h1 : 1 / (3 * (k : ℝ)) ≤ 1 / ((H_levels K + 2 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hHpos hH
  have h2 := atol_le hk j
  have h3 := atol_le hk (j + 1)
  rw [OracleDenseAuditF5.eps_g_eq hk]
  have h4 := ypow_anti hk (show 20 ≤ 36 by norm_num)
  have h5 := ypow_anti hk (show 20 ≤ 136 by norm_num)
  have h6 := ypow_anti hk (show 20 ≤ 140 by norm_num)
  have h20 := (ypow_pos hk 20).le
  have h7 : 20 * ypow k 20 ≤ 1 / (3 * (k : ℝ)) := by
    have h8 : (k : ℝ) * ypow k 20 ≤ ypow k 19 := k_ypow_succ_le hk 19
    have h9 : ypow k 19 ≤ ypow k 1 := ypow_anti hk (by norm_num)
    have h10 := ypow_one_le hk
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The quotas of the cut are nonnegative once the untaken packets are worth at most
`(u + c) / k`. -/
lemma qCut_nonneg (hk : 1 ≤ k) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (h : (k : ℝ) * u ≤ u + c)
    (t₀ t : Fin k) : 0 ≤ qCut k u c t₀ t := by
  unfold qCut
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : u ≤ (u + c) / k := by rw [le_div_iff₀ hk0]; linarith
  have h2 : 0 ≤ (u + c) / k := div_nonneg (by linarith) hk0.le
  split_ifs <;> linarith

/-- The quotas of the cut sum to `c`. -/
lemma sum_qCut (hk : 1 ≤ k) (u c : ℝ) (t₀ : Fin k) : ∑ t, qCut k u c t₀ t = c := by
  unfold qCut
  have hk0 : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.mem_univ, ite_true]
  field_simp
  ring

/-- **A failed grant separates two rows.** Suppose that the untaken packets are worth a common
multiple `ρ` of the remainder `c` in both rows, up to `ε c`, that the cutting row's grant
`b u + x` is exactly `(u + c) / k`, and that the failing row's grant misses it by more than `δ`
times the bank `e + u + c`. Then the remainder or the piece `x` of the remainder differs by `δ / 2`
between the two rows, in shares of the bank `e + c`. -/
lemma fail_gap (hk : 2 ≤ k) {δ ε ρ : ℝ} (hδ : 0 < δ) (hε : 24 * ε ≤ δ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1 / 10) {e₁ c₁ u₁ x₁ e₂ c₂ u₂ x₂ b : ℝ} (he₁ : 0 ≤ e₁) (hc₁ : 0 < c₁)
    (he₂ : 0 ≤ e₂) (hc₂ : 0 < c₂) (hu₁ : 0 ≤ u₁) (hu₁ρ : |u₁ - ρ * c₁| ≤ ε * c₁)
    (hu₂ρ : |u₂ - ρ * c₂| ≤ ε * c₂) (hb : b = 0 ∨ b = 1)
    (h₂ : b * u₂ + x₂ = (u₂ + c₂) / k)
    (h₁ : δ * (e₁ + u₁ + c₁) < |b * u₁ + x₁ - (u₁ + c₁) / k|) :
    δ / 2 ≤ |c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂)| ∨ δ / 2 ≤ |x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂)| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hx⟩ := hcon
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hB₁p : 0 < e₁ + c₁ := by linarith
  have hB₂p : 0 < e₂ + c₂ := by linarith
  have hε0 : 0 ≤ ε := (mul_nonneg_iff_of_pos_right hc₁).mp ((abs_nonneg _).trans hu₁ρ)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + ρ) / k - b * ρ := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T : ℝ, T = b * u₁ + x₁ - (u₁ + c₁) / k := ⟨_, rfl⟩
  obtain ⟨η₁, hη₁⟩ : ∃ η : ℝ, η = (u₁ - ρ * c₁) * (1 / k - b) := ⟨_, rfl⟩
  obtain ⟨η₂, hη₂⟩ : ∃ η : ℝ, η = (u₂ - ρ * c₂) * (1 / k - b) := ⟨_, rfl⟩
  have hfac : |1 / (k : ℝ) - b| ≤ 1 := by
    have h1 : 1 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hkp (by norm_num)]; linarith
    have h2 : 0 < 1 / (k : ℝ) := by positivity
    rcases hb with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hη₁le : |η₁| ≤ ε * c₁ := by
    rw [hη₁, abs_mul]
    have := mul_le_mul_of_nonneg_left hfac (abs_nonneg (u₁ - ρ * c₁))
    linarith
  have hη₂le : |η₂| ≤ ε * c₂ := by
    rw [hη₂, abs_mul]
    have := mul_le_mul_of_nonneg_left hfac (abs_nonneg (u₂ - ρ * c₂))
    linarith
  have hx₁ : x₁ = T₁ + κ * c₁ + η₁ := by
    rw [hT₁, hκ, hη₁]; ring
  have hx₂ : x₂ = κ * c₂ + η₂ := by
    have : x₂ = (u₂ + c₂) / k - b * u₂ := by linarith
    rw [this, hκ, hη₂]; ring
  have hid : x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂) = T₁ / (e₁ + c₁) +
      κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂)) + (η₁ / (e₁ + c₁) - η₂ / (e₂ + c₂)) := by
    rw [hx₁, hx₂]; ring
  have hT : δ < |T₁ / (e₁ + c₁)| := by
    rw [abs_div, abs_of_pos hB₁p, lt_div_iff₀ hB₁p, hT₁]
    have : δ * (e₁ + c₁) ≤ δ * (e₁ + u₁ + c₁) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith
  have hκle : |κ| ≤ 11 / 20 := by
    have h1 : (1 + ρ) / k ≤ 11 / 20 := by
      rw [div_le_iff₀ hkp]; linarith
    have h2 : 0 ≤ (1 + ρ) / k := div_nonneg (by linarith) hkp.le
    rw [abs_le, hκ]
    rcases hb with rfl | rfl
    · simp only [zero_mul, sub_zero]; constructor <;> linarith
    · simp only [one_mul]; constructor <;> linarith
  have he1 : |η₁ / (e₁ + c₁)| ≤ ε := by
    rw [abs_div, abs_of_pos hB₁p, div_le_iff₀ hB₁p]
    have := mul_le_mul_of_nonneg_left (show c₁ ≤ e₁ + c₁ by linarith) hε0
    linarith
  have he2 : |η₂ / (e₂ + c₂)| ≤ ε := by
    rw [abs_div, abs_of_pos hB₂p, div_le_iff₀ hB₂p]
    have := mul_le_mul_of_nonneg_left (show c₂ ≤ e₂ + c₂ by linarith) hε0
    linarith
  have hκa : |κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂))| ≤ 11 / 20 * (δ / 2) := by
    rw [abs_mul]
    exact mul_le_mul hκle ha.le (abs_nonneg _) (by norm_num)
  have htri : |T₁ / (e₁ + c₁)| ≤ |x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂)| +
      |κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂))| +
      (|η₁ / (e₁ + c₁)| + |η₂ / (e₂ + c₂)|) := by
    have e : T₁ / (e₁ + c₁) = (x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂)) -
        κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂)) - (η₁ / (e₁ + c₁) - η₂ / (e₂ + c₂)) := by
      rw [hid]; ring
    rw [e]
    have h1 := abs_sub ((x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂)) -
      κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂))) (η₁ / (e₁ + c₁) - η₂ / (e₂ + c₂))
    have h2 := abs_sub (x₁ / (e₁ + c₁) - x₂ / (e₂ + c₂)) (κ * (c₁ / (e₁ + c₁) - c₂ / (e₂ + c₂)))
    have h3 := abs_sub (η₁ / (e₁ + c₁)) (η₂ / (e₂ + c₂))
    linarith
  linarith

end Arith

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ### The untaken packets are a common multiple of the remainder -/

section Rho

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (cR_nonneg' vals_nonneg)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (Taken)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (untakenNb)
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610 (StrictPass900)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_anti ypow_le_one)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- Every row values the reserve `C_0` at its packets and its remainder. -/
lemma cR_split (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk)
    (i : Fin k) : cR r i = ∑ s, pk.vals i s + inp.mval V i pk.rem.toSet := by
  have hdisj := hpk.consec.pairwise_disjoint
  have hadd : inp.mval V i r.v2.lay.S.C0.toSet =
      ∑ t, inp.mval V i (pkSlots pk.I pk.rem t).toSet := by
    rw [← hpk.union]
    exact measureReal_iUnion_fintype (μ := (V (inp.reader i)).measure) hdisj
      (fun t => CakeSlot.measurableSet _)
  rw [Fin.sum_univ_castSucc] at hadd
  simp only [pkSlots, Fin.lastCases_castSucc, Fin.lastCases_last] at hadd
  rw [← cR_eq hinp hr] at hadd
  rw [hadd]
  congr 1
  exact Finset.sum_congr rfl fun s _ => (hpk.vals i s).symm

/-- `4 k N^{-900} ≤ N^{-890}`. -/
lemma four_k_ypow900_le (hk : 1 ≤ k) : 4 * ((k : ℝ) * ypow k 900) ≤ ypow k 890 := by
  have h1 : (k : ℝ) * ypow k 900 ≤ ypow k 899 := k_ypow_succ_le hk 899
  have h2 : ypow k 899 ≤ ypow k 891 := ypow_anti hk (by norm_num)
  have h3 : ypow k 891 ≤ ypow k 890 / 1000 := OracleDenseAuditF5.ypow_succ_le hk 890
  have h4 := (ypow_pos hk 890).le
  linarith

/-- **The untaken packets are worth a common multiple `ρ` of the remainder in every row**, up to
`N^{-890}` of the remainder, once every packet passes the test at `N^{-900}`. -/
theorem exists_rho (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (h9 : StrictPass900 r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 / 10 ∧ ∀ i,
      |listVal (V (inp.reader i)) (untakenNb inp hk r pk M) - ρ * inp.mval V i pk.rem.toSet| ≤
        ypow k 890 * inp.mval V i pk.rem.toSet := by
  classical
  set F := Finset.univ.filter (fun s => s ∈ nbR inp r ∧ ¬ Taken inp hk r pk M s) with hF
  set Yu := ∑ s ∈ F, yR r s with hYu
  set Y := ∑ s, yR r s with hY
  have hy0 : ∀ s, 0 ≤ yR r s := fun s => yR_nonneg hk s
  have hYu0 : 0 ≤ Yu := Finset.sum_nonneg fun s _ => hy0 s
  have hYuY : Yu ≤ Y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun s _ _ => hy0 s
  have hYle : Y ≤ 1 / 4000 := by
    have h1 := sum_yR_le hr hreg.1 hk
    have h2 := k_qS_le hk
    linarith
  have hY1 : 0 < 1 - Y := by linarith
  refine ⟨Yu / (1 - Y), div_nonneg hYu0 hY1.le, ?_, fun i => ?_⟩
  · rw [div_le_iff₀ hY1]; linarith
  set ρ := Yu / (1 - Y) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hYu0 hY1.le
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_iff₀ hY1]; linarith
  have hρY : ρ * (1 - Y) = Yu := by rw [hρ]; field_simp
  have hc := cR_nonneg' hinp hr i
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have hy9 := (ypow_pos hk 900).le
  -- the untaken packets
  have eU : listVal (V (inp.reader i)) (untakenNb inp hk r pk M) = ∑ s ∈ F, pk.vals i s := by
    unfold untakenNb listVal
    rw [List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (hpk.vals i s).symm
  have hdev : ∀ s, |pk.vals i s - yR r s * cR r i| ≤ ypow k 900 * cR r i := fun s => h9 i s
  have hU : |∑ s ∈ F, pk.vals i s - Yu * cR r i| ≤ k * (ypow k 900 * cR r i) := by
    have e : ∑ s ∈ F, pk.vals i s - Yu * cR r i = ∑ s ∈ F, (pk.vals i s - yR r s * cR r i) := by
      rw [Finset.sum_sub_distrib, hYu, Finset.sum_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hdev s).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hFc : (F.card : ℝ) ≤ k := by
      have : F.card ≤ r.v2.lay.S.numForeground :=
        (Finset.card_filter_le _ _).trans (by simp)
      have : (F.card : ℝ) ≤ r.v2.lay.S.numForeground := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_right hFc (by positivity)
  -- the remainder
  have hsplit := cR_split hinp hr hpk.toValid i
  have hC : |inp.mval V i pk.rem.toSet - (1 - Y) * cR r i| ≤ k * (ypow k 900 * cR r i) := by
    have e : inp.mval V i pk.rem.toSet - (1 - Y) * cR r i =
        -∑ s, (pk.vals i s - yR r s * cR r i) := by
      rw [Finset.sum_sub_distrib, hY, ← Finset.sum_mul]
      linarith
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hdev s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  -- combine
  obtain ⟨-, hcR2, -⟩ := OracleDenseFineNeutralPay.rem_facts hinp hr hreg hpk i
  have hcomb : listVal (V (inp.reader i)) (untakenNb inp hk r pk M) -
      ρ * inp.mval V i pk.rem.toSet = (∑ s ∈ F, pk.vals i s - Yu * cR r i) -
        ρ * (inp.mval V i pk.rem.toSet - (1 - Y) * cR r i) := by
    rw [eU]
    have : ρ * ((1 - Y) * cR r i) = Yu * cR r i := by rw [← mul_assoc, hρY]
    linarith
  rw [hcomb]
  have h1 : |(∑ s ∈ F, pk.vals i s - Yu * cR r i) -
      ρ * (inp.mval V i pk.rem.toSet - (1 - Y) * cR r i)| ≤
      k * (ypow k 900 * cR r i) + ρ * (k * (ypow k 900 * cR r i)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hρ0]
    exact add_le_add hU (mul_le_mul_of_nonneg_left hC hρ0)
  have hkc : (0 : ℝ) ≤ k * (ypow k 900 * cR r i) := by positivity
  have h2 : k * (ypow k 900 * cR r i) + ρ * (k * (ypow k 900 * cR r i)) ≤
      2 * (k * (ypow k 900 * cR r i)) := by nlinarith
  have h3 : 2 * (k * (ypow k 900 * cR r i)) ≤
      4 * ((k : ℝ) * ypow k 900) * inp.mval V i pk.rem.toSet := by
    have : (0 : ℝ) ≤ k * ypow k 900 := by positivity
    nlinarith
  have h4 := four_k_ypow900_le hk
  have h5 : 4 * ((k : ℝ) * ypow k 900) * inp.mval V i pk.rem.toSet ≤
      ypow k 890 * inp.mval V i pk.rem.toSet :=
    mul_le_mul_of_nonneg_right h4 (CakeValuation.val_nonneg _ _)
  linarith

end Rho

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ### The fragmentation of the settled grants

Both outcomes of the settlement hold the holdings `holdS` of layout `a`: with one piece of `pk.rem`
per title, cut in the stock order, after a passed test, and alone after a failed one. Up to order,
the holdings contain the family of layout `a` and its recut grants, and exceed them by `O(m)`
pieces (`OracleDenseFineNeutralPayF5.sum_holdNB_le`). A consecutive cut in the stock order adds one
run per block. So both grants keep the extended invariant (`fragS`). -/

section FragS

open Classical
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf)
open LeanCubic.UpperBound.OracleDenseF1Complete (RecutOK)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {β : Type*} [DecidableEq β] {blk : Fin k → β}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k}

/-- The family of layout `a` is among its pieces without the arms. -/
lemma famOf_le_pNA {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) (l : Fin k) :
    (famOf L (L.sg a) ∅ l : Multiset CakeSlot) ≤ (placedNoArms L a l : Multiset CakeSlot) := by
  have h1 := OracleDenseFineNeutralPayF5.famOf_EH_le L (L.sg a) ∅ l
  have h2 := OracleDenseFineNeutralPayF5.pNA_ge L a l 0 (fun _ => Multiset.zero_le _)
  simp only [Finset.notMem_empty, ite_false, add_zero, ite_self] at h1 h2
  refine h1.trans (le_trans ?_ h2)
  have hsg : (if l = L.d then 0 else {L.sg a l} : Multiset CakeSlot) ≤ {L.sg a l} := by
    split_ifs <;> simp
  exact add_le_add (add_le_add le_rfl hsg) le_rfl

/-- The holdings of the settlement contain the family of layout `a` and its recut grants. -/
lemma famOf_le_holdS (hk : 1 ≤ k) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (l : Fin k) :
    (famOf r.v2.lay (r.v2.lay.sg a) ∅ l : Multiset CakeSlot) + (recut l : Multiset CakeSlot) ≤
      (holdS inp hk r pk a steps recut l : Multiset CakeSlot) := by
  have e := OracleDenseFineNeutralPayF5.holdNB_coe (inp := inp) (hk := hk) (r := r) (pk := pk)
    (steps := fun _ => steps) (recut := fun _ => recut) a l
  have e' : (holdS inp hk r pk a steps recut l : Multiset CakeSlot) =
      (placedNoArms r.v2.lay a l : Multiset CakeSlot) + (recut l : Multiset CakeSlot) +
        (OracleDenseFineNeutralPayF5.ZNB inp hk r pk
          (OracleDenseF5Recut.recMatch inp.M₀ steps) l : Multiset CakeSlot) := e
  rw [e']
  refine le_trans ?_ (Multiset.le_add_right _ _)
  exact add_le_add (famOf_le_pNA r.v2.lay a l) le_rfl

/-- The holdings of the settlement exceed the family and the recut grants by `O(m)` pieces. -/
lemma sum_holdS_le (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (a : Fin 2)
    (steps : List (ChildStep n K k)) (recut : Fin k → List CakeSlot) :
    ∑ l, (holdS inp hk r pk a steps recut l).length ≤
      ∑ l, (famOf r.v2.lay (r.v2.lay.sg a) ∅ l).length + ∑ l, (recut l).length +
        (1009 * r.v2.P.m + 31) := by
  have h := OracleDenseFineNeutralPayF5.sum_holdNB_le (pk := pk) (steps := fun _ => steps)
    (recut := fun _ => recut) (hk := hk) hr a (r.v2.lay.sg a) ∅
  simp only [Finset.card_empty, mul_zero, add_zero] at h
  exact h

/-- **The settled grants keep the extended invariant**: the holdings of layout `a` with a payment
of at most two runs per block and at most four pieces per title. -/
theorem fragS (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hst : st.Valid j₀ V inp)
    (hco : OracleDenseFineRootTail.Coarse inp st)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) (a : Fin 2) {steps : List (ChildStep n K k)} {recut : Fin k → List CakeSlot}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hshrink : ∀ t ∈ steps, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hfr : ∀ t ∈ steps, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hok : RecutOK V st blk a steps recut)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => holdS inp hk r pk a steps recut l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      fun l => holdS inp hk r pk a steps recut l ++ pay l := by
  have hrv := hr.v2
  set g := holdS inp hk r pk a steps recut with hg
  set Fs := r.v2.lay.sg a with hFs_def
  set X : Fin k → List CakeSlot := fun l => (((g l : Multiset CakeSlot) -
    ((famOf r.v2.lay Fs ∅ l : Multiset CakeSlot) + (recut l : Multiset CakeSlot))).toList)
    with hXdef
  have hperm0 : ∀ l, (g l).Perm (famOf r.v2.lay Fs ∅ l ++ X l ++ recut l) :=
    fun l => OracleDenseF5Recut.perm_of_le (famOf_le_holdS hk a steps recut l)
  have hsp : ∑ l, (g l).length = ∑ l, (famOf r.v2.lay Fs ∅ l).length +
      ∑ l, (X l).length + ∑ l, (recut l).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hperm0 l).length_eq
    simpa only [List.length_append] using this
  have hsum : ∑ l, (g l).length ≤ ∑ l, (famOf r.v2.lay Fs ∅ l).length + ∑ l, (recut l).length +
      (1009 * r.v2.P.m + 31) := sum_holdS_le (pk := pk) hr hk a steps recut
  have hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
    have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hrv.P_m
    rw [hm] at hsum
    omega
  have hFsP : IsConsecutiveShellPartition hk (OracleDenseC2Prelim.atom r.v2.lay.S
      (.sp (OracleDenseC2Prelim.tI a))) fun i => Fs (shellTitle r.v2.lay.d i) := by
    rw [hrv.lay_d]; exact (hrv.shells a).2 hk
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  set pl : Fin k → List CakeSlot := fun l => famOf r.v2.lay Fs ∅ l ++ X l with hpl
  have hperm : ∀ l, (g l ++ pay l).Perm (pl l ++ (recut l ++ pay l)) := by
    intro l
    refine ((hperm0 l).append_right _).trans ?_
    simp only [hpl, List.append_assoc]
    exact List.Perm.refl _
  have hpw' : GrantsPW fun l => pl l ++ (recut l ++ pay l) := hpw.perm hperm
  have hpwpl : GrantsPW pl := hpw'.split.1
  have hpwpp : GrantsPW fun l => pl l ++ pay l :=
    OracleDenseF1Complete.grantsPW_drop_mid (A := pl) (B := recut) (C := pay) hpw'
  obtain ⟨hpwpl', hpwpay, hdpp⟩ := hpwpp.split
  obtain ⟨hruns, hlen⟩ := OracleDenseF5Recut.shapeRuns (blk := blk) hk hrv.lay_ok hrv.P_k
    hrv.pos_eq (hrv.base_raw hk) hFsP hc ∅ X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hrunsU : blockRuns blk (fun l => pl l ++ pay l) ≤ blockRuns blk pl + blockRuns blk pay :=
    blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) hpwpl' hpwpay hdpp
  have hm := hrv.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hshr := hshrink
  have hfr' := hfr
  have hpost := hok.2.2
  have hrec' := hrec
  rw [hsteps] at hrec' hshr hfr' hpost
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 (hco a) hrec' hshr blk hfr' hpost pl pay hpw'
    (fun l => (X l).length) (fun l => by
      have h1 := hlen l
      have h2 := hpaylen l
      unfold P0; omega)
    (by rw [hX']; simp only [Finset.card_empty] at hruns ⊢; omega)
    (by
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 5 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      simp only [Finset.card_empty] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact OracleDenseF5Recut.frag2_perm hfrag hperm

end FragS

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 3: What the settlement knows

We gather in `StlHyp` what the settlement of layout `a` uses about the kept outcome `p`: the cover
of the holdings around the held chart and `pk.rem`, the held chart, the matching, the bank bound
at `N^{-610}`, the remainder and the untaken packets, the awarded scores against the posted table,
the checks of `p` on the posted table, no refunds on a graph return, and the fragmentation of the
holdings. -/

section Hyp

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos HeldOK effScoreOf mval_nonneg)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW blockRuns)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (DenseGrantsFrag2 ContigBlk)

variable {n K k : ℕ}

/-- **What the settlement of layout `a` knows about the kept outcome `p`.** -/
structure StlHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k) (a : Fin 2)
    (steps : List (ChildStep n K k)) (recut : Fin k → List CakeSlot) (p : Proposal k) : Prop where
  hinp : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  cover : SlotCover inp.W_slot (holdS inp hk r pk a steps recut)
    (p.held.map TK.WeightedSlot.slot ++ [pk.rem])
  held : HeldOK K inp.j p.held
  matchEq : p.matching = recMatch inp.M₀ steps
  graph_sub : p.graph.edges ⊆ inp.G.edges
  matching : p.graph.IsPerfectMatching p.matching
  bank : ∀ i, 2 * ypow k 610 * (inp.mval V i (TK.wslotSet p.held) +
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
      inp.mval V i pk.rem.toSet) ≤ TK.wslotEffVal (V (inp.reader i)) p.held
  rem_pos : ∀ i, 0 < inp.mval V i pk.rem.toSet
  rem_cR : ∀ i, cR r i ≤ 2 * inp.mval V i pk.rem.toSet
  untaken : ∀ i, listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) ≤
    (k : ℝ) * (qS k / 2) * cR r i
  rho : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 / 10 ∧ ∀ i,
    |listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) -
      ρ * inp.mval V i pk.rem.toSet| ≤ ypow k 890 * inp.mval V i pk.rem.toSet
  score_le : ∀ i l, (i, l) ∈ inp.G.edges →
    inp.score V (awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps))
      i l ≤ postT V inp hk r pk a recut (fun _ => []) i l + k * eBack k * cR r i
  score_ge : ∀ i, postT V inp hk r pk a recut (fun _ => []) i (recMatch inp.M₀ steps i) ≤
    inp.score V (awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps))
      i (recMatch inp.M₀ steps i)
  ok : p.OK C_w V (postInp inp hk r pk) (intactGrants st a recut)
  postEff : ∀ (E : List (TK.WeightedSlot (Fin k))) i l,
    effScoreOf V (postInp inp hk r pk) (intactGrants st a recut) E i l =
      postT V inp hk r pk a recut (fun _ => []) i l + TK.wslotRefundVal (V (inp.reader i)) E l
  gnr : ¬ p.graph.IsElementary → ∀ e ∈ p.held, ∀ l, e.refund l = 0
  len : p.held.length ≤ divSlotCap K (inp.j + 1)
  frag : ∀ pay : Fin k → List CakeSlot, blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card →
    (∀ l, (pay l).length ≤ 4) → GrantsPW (fun l => holdS inp hk r pk a steps recut l ++ pay l) →
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => holdS inp hk r pk a steps recut l ++ pay l)
  contig : ContigBlk (blk ∘ (stockOrder k).symm)

end Hyp

/-! ### Charts without refunds, and the shortfall on the posted table -/

section Basics

open LeanCubic.UpperBound.OracleDenseAuditF5 (HeldOK effScoreOf mval_nonneg)
open LeanCubic.UpperBound.OracleDenseAuditG3 (val_slotListSet_of_pw)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal leadCoef LevelFacts held_refundVal_le
  held_refundVal_nonneg held_effVal_nonneg)

variable {n K k : ℕ}

/-- A chart without refunds is worth its physical value, and promises nothing. -/
lemma effVal_zero (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hz : ∀ e ∈ E, ∀ l, e.refund l = 0)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) :
    TK.wslotEffVal v E = v.val (TK.wslotSet E) := by
  unfold TK.wslotSet
  rw [val_slotListSet_of_pw v hpw, List.map_map]
  unfold TK.wslotEffVal
  congr 1
  refine List.map_congr_left fun e he => ?_
  unfold TK.wslotResidual
  simp [hz e he]

lemma refundVal_zero (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hz : ∀ e ∈ E, ∀ l, e.refund l = 0) (l : Fin k) : TK.wslotRefundVal v E l = 0 := by
  unfold TK.wslotRefundVal
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  simp [hz e he]

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **A kept outcome is within the division tolerance on the whole entrance graph**, on the posted
table `T` of the grants `fg`: a pruned rival trails its witness by more than the held chart can
refund. -/
lemma post_full (hlev : LevelFacts K k inp.j) {P : EnclosedLevelInput n K k}
    (hPG : P.G = inp.G) (hPj : P.j = inp.j) (hPr : ∀ i, P.reader i = inp.reader i)
    {fg : Fin k → List CakeSlot} {p : Proposal k} (hok : p.OK C_w V P fg)
    (hheld : HeldOK K inp.j p.held)
    (hpwE : (p.held.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {T : Fin k → Fin k → ℝ}
    (hT : ∀ i l, effScoreOf V P fg p.held i l = T i l + TK.wslotRefundVal (V (inp.reader i)) p.held l)
    (hsc : ∀ i l, P.score V fg i l = T i l)
    (hmv : ∀ i S, P.mval V i S = inp.mval V i S) :
    ∀ i l, (i, l) ∈ inp.G.edges →
      (T i l + TK.wslotRefundVal (V (inp.reader i)) p.held l) -
          (T i (p.matching i) + TK.wslotRefundVal (V (inp.reader i)) p.held (p.matching i)) ≤
        a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) p.held := by
  have hk := hlev.hk
  have hU := fun i => held_effVal_nonneg hheld hk (V (inp.reader i))
  have href_le := fun i l => held_refundVal_le hheld hk (V (inp.reader i)) hpwE l
  have href_nn := fun i l => held_refundVal_nonneg hheld (V (inp.reader i)) l
  have ha := hlev.a_nonneg
  have hL := hlev.lead_ge_one
  cases p with
  | cont T' G' M' =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      obtain ⟨-, hshort, hlead, -⟩ := hok
      intro i l hl
      have h0 : ∀ l, TK.wslotRefundVal (V (inp.reader i))
          [OracleDenseAuditG3.plainSlot (k := k) T'] l = 0 := fun l =>
        OracleDenseG3Restore.refundVal_plain _ T' l
      rw [h0, h0]
      have heff : TK.wslotEffVal (V (inp.reader i)) [OracleDenseAuditG3.plainSlot (k := k) T'] =
          inp.mval V i T'.toSet := OracleDenseG3Restore.effVal_plain _ T'
      rw [heff]
      have hx : 0 ≤ inp.mval V i T'.toSet := mval_nonneg i _
      show T i l + 0 - (T i (M' i) + 0) ≤ _
      by_cases hl' : (i, l) ∈ G'.edges
      · have h1 := hshort i l hl'
        rw [hsc, hsc, hmv] at h1
        have h2 : u_cont_tol TK.T_trial K k (P.j + 1) + eps_g_tol TK.T_trial k / 2 ≤
            a_tol TK.A_trial k inp.j / k := by
          rw [hPj]
          have := hlev.u_step; have := hlev.u_le_a; linarith [hlev.eps_nonneg]
        have h3 := mul_le_mul_of_nonneg_right h2 hx
        linarith
      · have h1 := hlead i l (by rw [hPG]; exact hl) hl'
        rw [hsc, hsc, hmv, hPj] at h1
        have h2 : 0 ≤ leadCoef K k inp.j * inp.mval V i T'.toSet :=
          mul_nonneg (by linarith) hx
        have h3 : 0 ≤ a_tol TK.A_trial k inp.j / k * inp.mval V i T'.toSet := mul_nonneg ha hx
        linarith
  | div E G_div M kind =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      obtain ⟨hshort, hlead, -⟩ := hok
      intro i l hl
      have hsh : ∀ l, (i, l) ∈ G_div.edges →
          (T i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
            (T i (M i) + TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤
            3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E := by
        intro l hl
        have h1 := (G_div.sub_le_rowShortfall _ M hl).trans (hshort i)
        rw [hT, hT, hPr, hPj] at h1
        exact h1
      have hU' := hU i
      have h34 : 3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E ≤
          a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) E := by
        have := mul_nonneg ha hU'; nlinarith
      show (T i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
          (T i (M i) + TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤ _
      by_cases hl' : (i, l) ∈ G_div.edges
      · exact (hsh l hl').trans h34
      · obtain ⟨w, hw, hlw⟩ := hlead i l (by rw [hPG]; exact hl) hl'
        rw [hsc, hsc, hmv, hPj] at hlw
        have h1 := hsh w hw
        have h2 : TK.wslotRefundVal (V (inp.reader i)) E l ≤ inp.mval V i (TK.wslotSet E) :=
          href_le i l
        have h3 := href_nn i w
        have h4 : inp.mval V i (TK.wslotSet E) ≤
            leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) :=
          le_mul_of_one_le_left (mval_nonneg i _) hL
        linarith

end Basics

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 4: A passed settlement

After a passed test, every row's reserve grants differ by at most `2 δ` times its bank, which the
bank bound at `N^{-610}` turns into `N^{-140}` of the held chart's effective value. The awarded
holdings fall below the posted table by at most `k e_back c_i ≤ N^{-136}` of it, and reach it at
the matched title. So every comparison of the kept outcome with the matched title moves by at most
`(N^{-136} + N^{-140})` of the held chart (`cmp`), and the kept outcome lifts to level `j`
(`pass_sem`). -/

section Pass

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos HeldOK effScoreOf mval_nonneg
  score_append mval_append pwDisj_append_iff PwDisj refundTitles_eq)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal tailAccount tailAccount_valid
  rowShortfall_le_of_forall val_slotListSet_of_pw SetCover plainSlot)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal leadCoef levelFacts LevelFacts
  held_effVal_le held_effVal_nonneg held_refundVal_le held_refundVal_nonneg)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)

variable {n K k : ℕ}

variable (inp : EnclosedLevelInput n K k) in
/-- **The settled grants**: the holdings with the piece `P (σ l)` of the remainder at title `l`,
where `σ` is the stock order. -/
noncomputable def fgS (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (P : Fin k → CakeSlot) : Fin k → List CakeSlot :=
  fun l => holdS inp hk r pk a steps recut l ++ [P (stockOrder k l)]

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k} {a : Fin 2}
  {steps : List (ChildStep n K k)} {recut : Fin k → List CakeSlot} {p : Proposal k}

/-- **The settled grants cover the working slot around the held chart.** -/
lemma settled_cover (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    {P : Fin k → CakeSlot} (hPd : Pairwise fun t₁ t₂ => Disjoint (P t₁).toSet (P t₂).toSet)
    (hPu : (⋃ t, (P t).toSet) = pk.rem.toSet) :
    SlotCover inp.W_slot (fgS inp hk r pk a steps recut P)
      (p.held.map TK.WeightedSlot.slot) := by
  have h1 : SetCover inp.W_slot.toSet (holdS inp hk r pk a steps recut)
      ([pk.rem] ++ p.held.map TK.WeightedSlot.slot) :=
    (SetCover.ofSlotCover H.cover).perm List.perm_append_comm
  have h2 : SetCover (TK.slotListSet [pk.rem]) (fun l => [P (stockOrder k l)]) [] := by
    rw [TK.slotListSet_singleton]
    refine SetCover.ofPartition pk.rem (fun l => P (stockOrder k l))
      (fun l₁ l₂ hne => hPd ((stockOrder k).injective.ne hne)) ?_
    rw [← hPu]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨l, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨(stockOrder k).symm t, by simpa using h⟩⟩
  have h3 := h1.refine h2
  have h4 := h3.toSlotCover
  simp only [List.nil_append] at h4
  exact h4

/-- Row `i`'s value of the reserve grant of title `l`. -/
noncomputable def vL (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (u : Fin k → ℝ)
    (P : Fin k → CakeSlot) (i l : Fin k) : ℝ :=
  (if l = depot₀ inp then u i else 0) + inp.mval V i (P (stockOrder k l)).toSet

/-- **The score of the settled grants** is the awarded score plus the reserve grant. -/
lemma score_fgS {P : Fin k → CakeSlot}
    (hpw : ∀ l, PwDisj (fgS inp hk r pk a steps recut P l)) (i l : Fin k) :
    inp.score V (fgS inp hk r pk a steps recut P) i l =
      inp.score V (awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps))
        i l + vL V inp (fun i => listVal (V (inp.reader i))
          (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i l := by
  classical
  have h := hpw l
  unfold fgS holdS holdF5 at h
  obtain ⟨h1, -, h3⟩ := pwDisj_append_iff.mp h
  obtain ⟨h4, h5, h6⟩ := pwDisj_append_iff.mp h1
  have e1 : inp.score V (fgS inp hk r pk a steps recut P) i l =
      inp.A_mod i l + inp.mval V i (TK.slotListSet (holdS inp hk r pk a steps recut l)) +
        inp.mval V i (TK.slotListSet [P (stockOrder k l)]) :=
    score_append (P := holdS inp hk r pk a steps recut) (B := fun l => [P (stockOrder k l)]) i l h3
  rw [e1]
  have e2 : inp.mval V i (TK.slotListSet (holdS inp hk r pk a steps recut l)) =
      inp.mval V i (TK.slotListSet (awHold_nb inp hk r pk (layX inp a recut (fun _ => []))
        (recMatch inp.M₀ steps) l)) +
      inp.mval V i (TK.slotListSet (if l = depot₀ inp then
        untakenNb inp hk r pk (recMatch inp.M₀ steps) else [])) := mval_append i h6
  rw [e2, TK.slotListSet_singleton]
  unfold vL EnclosedLevelInput.score
  split_ifs with hl
  · rw [hl] at h5
    have e3 : inp.mval V i (TK.slotListSet (untakenNb inp hk r pk (recMatch inp.M₀ steps))) =
        listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) := by
      rw [ite_eq_left rfl] at h5
      exact val_slotListSet_of_pw _ h5
    rw [e3]; ring
  · simp [EnclosedLevelInput.mval]

/-- **The comparisons after a passed settlement.** Every comparison with the matched title moves by
at most `(N^{-136} + N^{-140})` of the held chart's effective value. -/
lemma cmp (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) {P : Fin k → CakeSlot}
    (hpw : ∀ l, PwDisj (fgS inp hk r pk a steps recut P l))
    (htest : ∀ i l, (i, l) ∈ inp.G.edges →
      |vL V inp (fun i => listVal (V (inp.reader i))
          (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i l -
        (listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
          inp.mval V i pk.rem.toSet) / k| ≤
      δst k * (inp.mval V i (TK.wslotSet p.held) +
        listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
        inp.mval V i pk.rem.toSet))
    {i l : Fin k} (hl : (i, l) ∈ inp.G.edges) :
    inp.score V (fgS inp hk r pk a steps recut P) i l -
        inp.score V (fgS inp hk r pk a steps recut P) i (recMatch inp.M₀ steps i) ≤
      postT V inp hk r pk a recut (fun _ => []) i l -
        postT V inp hk r pk a recut (fun _ => []) i (recMatch inp.M₀ steps i) +
      (ypow k 136 + ypow k 140) * TK.wslotEffVal (V (inp.reader i)) p.held := by
  set M := recMatch inp.M₀ steps with hMdef
  set u := fun i => listVal (V (inp.reader i)) (untakenNb inp hk r pk M) with hu
  have hMi : (i, M i) ∈ inp.G.edges := by
    have := H.matching i
    rw [H.matchEq] at this
    exact H.graph_sub this
  rw [score_fgS hpw, score_fgS hpw]
  have hle := H.score_le i l hl
  have hge := H.score_ge i
  have hU : 0 ≤ TK.wslotEffVal (V (inp.reader i)) p.held :=
    held_effVal_nonneg H.held hk (V (inp.reader i))
  set B := inp.mval V i (TK.wslotSet p.held) + u i + inp.mval V i pk.rem.toSet with hB
  have hbank : 2 * ypow k 610 * B ≤ TK.wslotEffVal (V (inp.reader i)) p.held := H.bank i
  have hE0 : 0 ≤ inp.mval V i (TK.wslotSet p.held) := mval_nonneg i _
  have hu0 : 0 ≤ u i := OracleDenseAuditG3.listVal_nonneg _ _
  have hc2 : cR r i ≤ 2 * B := by have := H.rem_cR i; linarith
  have hback := back_err hk hc2 hbank hU
  have hset := settle_err hk hbank
  have ht1 := (abs_le.mp (htest i l hl)).2
  have ht2 := (abs_le.mp (htest i (M i) hMi)).1
  have e : (ypow k 136 + ypow k 140) * TK.wslotEffVal (V (inp.reader i)) p.held =
      ypow k 136 * TK.wslotEffVal (V (inp.reader i)) p.held +
        ypow k 140 * TK.wslotEffVal (V (inp.reader i)) p.held := by ring
  rw [e]
  linarith

end Pass

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

section PassSem

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos HeldOK effScoreOf mval_nonneg
  PwDisj refundTitles_eq)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal tailAccount tailAccount_valid
  rowShortfall_le_of_forall plainSlot)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal leadCoef levelFacts LevelFacts
  held_effVal_le held_effVal_nonneg held_refundVal_le held_refundVal_nonneg)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {a : Fin 2} {steps : List (ChildStep n K k)}
  {recut : Fin k → List CakeSlot} {p : Proposal k}

/-- The held chart's effective value is positive in every row. -/
lemma StlHyp.U_pos (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) (i : Fin k) :
    0 < TK.wslotEffVal (V (inp.reader i)) p.held := by
  have h1 := H.bank i
  have h2 := H.rem_pos i
  have h3 : 0 ≤ inp.mval V i (TK.wslotSet p.held) := mval_nonneg i _
  have h4 := OracleDenseAuditG3.listVal_nonneg (V (inp.reader i))
    (untakenNb inp hk r pk (recMatch inp.M₀ steps))
  have h5 := ypow_pos hk 610
  have : 0 < 2 * ypow k 610 * (inp.mval V i (TK.wslotSet p.held) +
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
      inp.mval V i pk.rem.toSet) := by positivity
  linarith

/-- On the posted input, the score of the recut grants is the posted table. -/
lemma StlHyp.postScore (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) (i l : Fin k) :
    (postInp inp hk r pk).score V (intactGrants st a recut) i l =
      postT V inp hk r pk a recut (fun _ => []) i l := by
  have h := H.postEff [] i l
  unfold effScoreOf at h
  simpa [TK.wslotRefundVal] using h

lemma StlHyp.pwE (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) :
    PwDisj (p.held.map TK.WeightedSlot.slot) :=
  (List.pairwise_append.mp H.cover.rest_pw).1

lemma StlHyp.len_le (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) :
    p.held.length ≤ divSlotCap K inp.j := by
  have h := divSlotCap_step (K := K) (j := inp.j) H.dense
  have := H.len
  omega

/-- **The lift of a kept outcome**, for abstract settled grants `fg`, posted table `T` and matching
`M`: once every comparison with the matched title moves by at most `(N^{-136} + N^{-140})` of the
held chart, the kept outcome is verified at level `j`, a graph return holds no refunds, and an
account holds at most `divSlotCap K j` slots. -/
theorem pass_core (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {fg : Fin k → List CakeSlot} {T : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (hcov : SlotCover inp.W_slot fg (p.held.map TK.WeightedSlot.slot))
    (hheld : HeldOK K inp.j p.held) (hME : p.matching = M)
    (hsub : p.graph.edges ⊆ inp.G.edges) (hmat : p.graph.IsPerfectMatching p.matching)
    (hUpos : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) p.held)
    (hok : p.OK C_w V (postInp inp hk r pk) (intactGrants st a recut))
    (hsc : ∀ i l, (postInp inp hk r pk).score V (intactGrants st a recut) i l = T i l)
    (hPE : ∀ (E : List (TK.WeightedSlot (Fin k))) i l,
      effScoreOf V (postInp inp hk r pk) (intactGrants st a recut) E i l =
        T i l + TK.wslotRefundVal (V (inp.reader i)) E l)
    (hgnr : ¬ p.graph.IsElementary → ∀ e ∈ p.held, ∀ l, e.refund l = 0)
    (hlenE : p.held.length ≤ divSlotCap K inp.j)
    (hcmp : ∀ i l, (i, l) ∈ inp.G.edges → inp.score V fg i l - inp.score V fg i (M i) ≤
      T i l - T i (M i) + (ypow k 136 + ypow k 140) * TK.wslotEffVal (V (inp.reader i)) p.held)
    {newA : Fin k → Fin k → ℝ}
    (hnewA : ∀ i l, (i, l) ∈ inp.G.edges → newA i l = inp.score V fg i l) :
    (passOut inp fg newA p).Sem C_w V inp ∧ GraphNoRefund (passOut inp fg newA p) ∧
      ∀ acct kind, passOut inp fg newA p = .earlyDivision acct kind →
        acct.E.length ≤ divSlotCap K inp.j := by
  classical
  have hlev := levelFacts hinp hdense
  have hK25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hse := small_eps hk
  have hsa := small_a hk hK25 hinp.K_lt hdense
  have hlg := lead_gap (j := inp.j) hk hK25 hinp.K_lt
  have hpwE : PwDisj (p.held.map TK.WeightedSlot.slot) := hcov.rest_pw
  cases p with
  | cont T' G' M' =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      subst M'
      obtain ⟨hnum, hshort, hlead, hstop⟩ := hok
      have heff : ∀ i, TK.wslotEffVal (V (inp.reader i)) [plainSlot (k := k) T'] =
          inp.mval V i T'.toSet := fun i => OracleDenseG3Restore.effVal_plain _ T'
      have hx : ∀ i, 0 ≤ inp.mval V i T'.toSet := fun i => mval_nonneg i _
      have hcovT : SlotCover inp.W_slot fg [T'] := hcov
      have hpos : ∀ i, 0 < inp.mval V i T'.toSet := fun i => by rw [← heff]; exact hUpos i
      have hu_j : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
        rw [← hlev.u_step]; linarith [hlev.u_nonneg, hlev.eps_nonneg]
      have short' : ∀ i l, (i, l) ∈ G'.edges →
          inp.score V fg i l - inp.score V fg i (M i) ≤
            u_cont_tol TK.T_trial K k inp.j * inp.mval V i T'.toSet := by
        intro i l hl
        have h1 : T i l - T i (M i) ≤
            (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) *
              inp.mval V i T'.toSet := by
          have := hshort i l hl
          rwa [hsc, hsc] at this
        have h2 := hcmp i l (hsub hl)
        rw [heff] at h2
        have h3 := mul_le_mul_of_nonneg_right hse (hx i)
        have e : (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) *
            inp.mval V i T'.toSet + eps_g_tol TK.T_trial k / 2 * inp.mval V i T'.toSet =
            u_cont_tol TK.T_trial K k inp.j * inp.mval V i T'.toSet := by
          rw [← hlev.u_step]; ring
        linarith
      have lead' : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
          gamma_margin K inp.j * inp.mval V i T'.toSet ≤
            inp.score V fg i (M i) - inp.score V fg i b := by
        intro i b hb hb'
        have h1 : leadCoef K k inp.j * inp.mval V i T'.toSet ≤
            T i (M i) - T i b := by
          have := hlead i b hb hb'
          rwa [hsc, hsc] at this
        have h2 := hcmp i b hb
        rw [heff] at h2
        have h3 := mul_le_mul_of_nonneg_right hlev.lead_sub (hx i)
        rw [sub_mul] at h3
        have h4 := mul_le_mul_of_nonneg_right hse (hx i)
        linarith
      have shortA : ∀ i l, (i, l) ∈ G'.edges →
          inp.score V fg i l - inp.score V fg i (M i) ≤
            a_tol TK.A_trial k inp.j / k * inp.mval V i T'.toSet := fun i l hl =>
        (short' i l hl).trans (mul_le_mul_of_nonneg_right hlev.u_le_a (hx i))
      by_cases helem : G'.IsElementary
      · have e : passOut inp fg newA (.cont T' G' M) = .continued fg T' G' M newA := by
          simp [passOut, helem]
        rw [e]
        refine ⟨⟨hcovT, hpos, hsub, hnum, hmat, fun i l hl => hnewA i l (hsub hl),
          fun i => ?_, lead', hstop.resolve_left (not_not.mpr helem)⟩, trivial,
          fun acct kind h => by cases h⟩
        refine rowShortfall_le_of_forall (mul_nonneg hu_j (hx i)) fun l hl => ?_
        rw [hnewA i l (hsub hl), hnewA i (M i) (hsub (hmat i))]
        exact short' i l hl
      · have e : passOut inp fg newA (.cont T' G' M) =
            .earlyDivision (tailAccount fg T' G' M) .graph := by
          simp [passOut, helem]
        rw [e]
        have hv := tailAccount_valid (V := V) hk hcovT hsub hmat lead' shortA
        refine ⟨⟨hv.1, fun i => by rw [hv.2]; exact hpos i, helem⟩, ?_, ?_⟩
        · intro _ e he l
          simp only [tailAccount, List.mem_singleton] at he
          subst he
          rfl
        · intro acct kind h
          cases h
          have := OracleDenseF1Complete.hundred_le_divSlotCap K inp.j
          simp [tailAccount]
          omega
  | div E G_div M' kind =>
      dsimp only [Proposal.held, Proposal.graph, Proposal.matching] at *
      subst M'
      obtain ⟨hshortD, hleadD, hkind⟩ := hok
      have hU := fun i => held_effVal_nonneg hheld hk (V (inp.reader i))
      have href_le := fun i l => held_refundVal_le hheld hk (V (inp.reader i)) hpwE l
      have href_nn := fun i l => held_refundVal_nonneg hheld (V (inp.reader i)) l
      have hL := hlev.lead_ge_one
      have ha := hlev.a_nonneg
      -- the posted shortfall of the account on its graph
      have hshG : ∀ i l, (i, l) ∈ G_div.edges →
          (T i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
            (T i (M i) +
              TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E := by
        intro i l hl
        have h1 := (G_div.sub_le_rowShortfall _ M hl).trans (hshortD i)
        rw [hPE, hPE] at h1
        exact h1
      -- and on the whole entrance graph
      have hfull : ∀ i l, (i, l) ∈ inp.G.edges →
          (T i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
            (T i (M i) +
              TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E := by
        intro i l hl
        by_cases hl' : (i, l) ∈ G_div.edges
        · exact hshG i l hl'
        · obtain ⟨w, hw, hlw⟩ := hleadD i l hl hl'
          rw [hsc, hsc] at hlw
          have h1 := hshG i w hw
          have h2 : TK.wslotRefundVal (V (inp.reader i)) E l ≤ inp.mval V i (TK.wslotSet E) :=
            href_le i l
          have h3 := href_nn i w
          have h4 : inp.mval V i (TK.wslotSet E) ≤
              leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) :=
            le_mul_of_one_le_left (mval_nonneg i _) hL
          change leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) ≤ T i w - T i l at hlw
          linarith
      have hsm : ∀ i, (ypow k 136 + ypow k 140) * TK.wslotEffVal (V (inp.reader i)) E ≤
          a_tol TK.A_trial k inp.j / k / 4 * TK.wslotEffVal (V (inp.reader i)) E :=
        fun i => mul_le_mul_of_nonneg_right hsa (hU i)
      have hsh_all : ∀ i l, (i, l) ∈ inp.G.edges →
          (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
            (inp.score V fg i (M i) +
              TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤
          a_tol TK.A_trial k inp.j / k * TK.wslotEffVal (V (inp.reader i)) E := by
        intro i l hl
        have h1 := hcmp i l hl
        have h2 := hfull i l hl
        have h3 := hsm i
        have h4 := hU i
        nlinarith
      have hval : ∀ G₀ : BipOpenGraph (Fin k) (Fin k), G₀.edges ⊆ inp.G.edges →
          G₀.IsPerfectMatching M →
          (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G₀.edges → ∃ w, (i, w) ∈ G₀.edges ∧
            gamma_margin K inp.j * inp.mval V i (TK.wslotSet E) ≤
              inp.score V fg i w - inp.score V fg i b) →
          (⟨fg, E, G₀, M⟩ : EnclosedAccount k).Valid V inp := by
        intro G₀ hG₀ hM₀ hguard
        refine ⟨hcov, hheld.refund_nonneg, hheld.residual_floor, hheld.stat_mem, ?_, hG₀, hM₀,
          hguard, fun i => ?_⟩
        · rw [refundTitles_eq]
          exact hheld.titles.trans (by unfold refundCap; omega)
        · refine rowShortfall_le_of_forall (mul_nonneg ha (hU i)) fun l hl => ?_
          exact hsh_all i l (hG₀ hl)
      cases kind with
      | measured i₁ i₂ =>
          refine ⟨⟨hval inp.G subset_rfl (fun i => hsub (hmat i))
            (fun i b hb hb' => absurd hb hb'), hkind⟩, fun h => absurd hinp.elementary h,
            fun acct kind h => ?_⟩
          cases h
          exact hlenE
      | graph =>
          have hz := hgnr hkind.2
          have hrf : ∀ i l, TK.wslotRefundVal (V (inp.reader i)) E l = 0 :=
            fun i l => refundVal_zero _ hz l
          have hUE : ∀ i, TK.wslotEffVal (V (inp.reader i)) E = inp.mval V i (TK.wslotSet E) :=
            fun i => effVal_zero _ hz hpwE
          refine ⟨⟨hval G_div hsub hmat (fun i b hb hb' => ⟨M i, hmat i, ?_⟩),
            hkind⟩, fun _ => hz, fun acct kind h => ?_⟩
          · obtain ⟨w, hw, hlw⟩ := hleadD i b hb hb'
            rw [hsc, hsc] at hlw
            change leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) ≤ T i w - T i b at hlw
            have h1 := hshG i w hw
            rw [hrf, hrf, hUE] at h1
            have h2 := hcmp i b hb
            rw [hUE] at h2
            have hv0 : 0 ≤ inp.mval V i (TK.wslotSet E) := mval_nonneg i _
            have h3 := mul_le_mul_of_nonneg_right hlg hv0
            nlinarith
          · cases h
            exact hlenE
      | null =>
          exfalso
          obtain ⟨⟨i, hi⟩, -⟩ := hkind
          have := hUpos i
          change TK.wslotEffVal (V (inp.reader i)) E = 0 at hi
          linarith


/-- **A passed settlement lifts the kept outcome**: the outcome is verified, a graph return holds
no refunds, and an account holds at most `divSlotCap K j` slots. -/
theorem pass_sem (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) {P : Fin k → CakeSlot}
    (hPd : Pairwise fun t₁ t₂ => Disjoint (P t₁).toSet (P t₂).toSet)
    (hPu : (⋃ t, (P t).toSet) = pk.rem.toSet)
    (htest : ∀ i l, (i, l) ∈ inp.G.edges →
      |vL V inp (fun i => listVal (V (inp.reader i))
          (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i l -
        (listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
          inp.mval V i pk.rem.toSet) / k| ≤
      δst k * (inp.mval V i (TK.wslotSet p.held) +
        listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
        inp.mval V i pk.rem.toSet))
    {newA : Fin k → Fin k → ℝ}
    (hnewA : ∀ i l, (i, l) ∈ inp.G.edges →
      newA i l = inp.score V (fgS inp hk r pk a steps recut P) i l) :
    (passOut inp (fgS inp hk r pk a steps recut P) newA p).Sem C_w V inp ∧
      GraphNoRefund (passOut inp (fgS inp hk r pk a steps recut P) newA p) ∧
      ∀ acct kind, passOut inp (fgS inp hk r pk a steps recut P) newA p = .earlyDivision acct kind →
        acct.E.length ≤ divSlotCap K inp.j := by
  have hcov := settled_cover H hPd hPu
  have hpw : ∀ l, PwDisj (fgS inp hk r pk a steps recut P l) := hcov.grants_pw
  exact pass_core H.hinp H.dense hcov H.held H.matchEq H.graph_sub H.matching H.U_pos H.ok
    H.postScore H.postEff H.gnr H.len_le (fun i l hl => cmp H hpw htest hl) hnewA

end PassSem

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 5: A failed settlement

A failed grant keeps the account on the bank `E ⊔ pk.rem`, with the untaken packets at the depot
and the entrance graph. Its shortfall is the posted one, the awarded error and the untaken packets,
and the last two are tiny against `pk.rem` (`fail_short`). The untaken packets are a common
multiple of the remainder in every row, so either the remainder or the failed piece separates the
failing row from the cutting row by `δ / 2` in physical shares of the bank (`fail_gap`), and
Lemma F.2 measures it (`bank_sem`). -/

section Fail

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_anti HeldOK effScoreOf
  mval_nonneg PwDisj refundTitles_eq titlesOf floor_pos floor_eq gGap gGap_eq score_append
  mval_append pwDisj_append_iff)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal rowShortfall_le_of_forall plainSlot
  val_slotListSet_of_pw plainSlot_residual)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal leadCoef levelFacts LevelFacts bankAcct
  val_bank held_effVal_nonneg residual_le_one)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- A physical range of `δ / 2` on the bank is a measured gap after Lemma F.2. -/
lemma gap_ok610 (hk : 1 ≤ k) :
    (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ (N_prec k)⁻¹ ^ TK.c_r_trial * (δst k / 2) / 2 := by
  rw [gGap_eq, floor_eq]
  unfold gGap δst
  rw [show ypow k 84 * (ypow k 750 / 2) / 2 = ypow k 84 * ypow k 750 / 4 by ring,
    ← ypow_add' k (show 84 + 750 = 834 by norm_num)]
  have h1 : ypow k 835 ≤ ypow k 834 / 1000 := OracleDenseAuditF5.ypow_succ_le hk 834
  have h2 := ypow_anti hk (show 835 ≤ 19000 by norm_num)
  have h3 := (ypow_pos hk 834).le
  linarith

/-- **The measured account on the bank `E ⊔ C`**: a sub-slot `X` of `C` whose physical shares of
the bank differ by `δ / 2` between two rows gives a verified measured division, once the account
on the bank is within the division tolerance on the entrance graph. -/
theorem bank_sem {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {fg : Fin k → List CakeSlot}
    {held : List (TK.WeightedSlot (Fin k))} {Cs X : CakeSlot} {M : Fin k ≃ Fin k}
    (hcov : SlotCover inp.W_slot fg (held.map TK.WeightedSlot.slot ++ [Cs]))
    (hheld : HeldOK K inp.j held) (hM : inp.G.IsPerfectMatching M)
    (hX : X.toSet ⊆ Cs.toSet) (ib r : Fin k)
    (hCpos : ∀ a, 0 < inp.mval V a Cs.toSet)
    (hgap : δst k / 2 ≤
      |inp.mval V ib X.toSet / (inp.mval V ib (TK.wslotSet held) + inp.mval V ib Cs.toSet) -
        inp.mval V r X.toSet / (inp.mval V r (TK.wslotSet held) + inp.mval V r Cs.toSet)|)
    (hshort : ∀ i l, (i, l) ∈ inp.G.edges →
      (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) held l) -
          (inp.score V fg i (M i) + TK.wslotRefundVal (V (inp.reader i)) held (M i)) ≤
        a_tol TK.A_trial k inp.j / k *
          (TK.wslotEffVal (V (inp.reader i)) held + inp.mval V i Cs.toSet))
    (hlen : 3 * (held.length + 1) ≤ divSlotCap K inp.j) :
    (EnclosedLevelOutcome.earlyDivision (bankAcct inp fg held Cs M X
      ((inp.mval V ib X.toSet /
          (inp.mval V ib (TK.wslotSet held) + inp.mval V ib Cs.toSet) +
        inp.mval V r X.toSet /
          (inp.mval V r (TK.wslotSet held) + inp.mval V r Cs.toSet)) / 2))
      (.measured ib r)).Sem C_w V inp ∧
    GraphNoRefund (EnclosedLevelOutcome.earlyDivision (bankAcct inp fg held Cs M X
      ((inp.mval V ib X.toSet /
          (inp.mval V ib (TK.wslotSet held) + inp.mval V ib Cs.toSet) +
        inp.mval V r X.toSet /
          (inp.mval V r (TK.wslotSet held) + inp.mval V r Cs.toSet)) / 2))
      (.measured ib r)) ∧
    (bankAcct inp fg held Cs M X
      ((inp.mval V ib X.toSet /
          (inp.mval V ib (TK.wslotSet held) + inp.mval V ib Cs.toSet) +
        inp.mval V r X.toSet /
          (inp.mval V r (TK.wslotSet held) + inp.mval V r Cs.toSet)) / 2)).E.length ≤
      divSlotCap K inp.j := by
  have hpwL : (held.map TK.WeightedSlot.slot ++ [Cs]).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := hcov.rest_pw
  have hpw0 : ((held ++ [plainSlot Cs]).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by simpa [plainSlot] using hpwL
  have hval : ∀ a, (V (inp.reader a)).val (TK.wslotSet (held ++ [plainSlot Cs])) =
      inp.mval V a (TK.wslotSet held) + inp.mval V a Cs.toSet := fun a => val_bank _ hpwL
  have hpos : ∀ a, 0 < inp.mval V a (TK.wslotSet held) + inp.mval V a Cs.toSet := fun a => by
    have := mval_nonneg (V := V) (inp := inp) a (TK.wslotSet held)
    have := hCpos a
    linarith
  have hXsub : TK.slotListSet [X] ⊆ TK.wslotSet (held ++ [plainSlot Cs]) := by
    rw [TK.slotListSet_singleton]
    refine hX.trans ?_
    intro x hx
    simp only [TK.wslotSet, List.map_append, List.map_cons, List.map_nil, TK.slotListSet_append,
      TK.slotListSet_singleton]
    exact Or.inr (by simpa [plainSlot] using hx)
  have hmem : ∀ e ∈ held ++ [plainSlot Cs],
      (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e ∧ ∀ l, 0 ≤ e.refund l := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨hheld.residual_floor e he, hheld.refund_nonneg e he⟩
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨by rw [plainSlot_residual]; exact OracleDenseAuditF5.floor_le_one hk,
        fun l => by simp [plainSlot]⟩
  have hF2 := TK.wslot_lemma_F2_full_bank (E := held ++ [plainSlot Cs]) [X] (floor_pos hk)
    hpw0 hXsub (fun e he => (hmem e he).1) (fun e he => residual_le_one (hmem e he).2)
    (fun e he => (hmem e he).2) (V (inp.reader ib)) (V (inp.reader r))
    (by rw [hval]; exact hpos ib) (by rw [hval]; exact hpos r)
  dsimp only at hF2
  have hXv : ∀ a, (V (inp.reader a)).val X.toSet = inp.mval V a X.toSet := fun _ => rfl
  rw [TK.slotListSet_singleton, hval, hval, hXv ib, hXv r] at hF2
  obtain ⟨hpw', hset', heff', hrefv', hrefE', hrefnn', hresid', hstat', -, -, hgapF2⟩ := hF2
  set m := (inp.mval V ib X.toSet / (inp.mval V ib (TK.wslotSet held) + inp.mval V ib Cs.toSet) +
    inp.mval V r X.toSet / (inp.mval V r (TK.wslotSet held) + inp.mval V r Cs.toSet)) / 2 with hm
  set E' := TK.buildIndicatorUnspent (held ++ [plainSlot Cs]) [X] ((N_prec k)⁻¹ ^ TK.c_r_trial) m
    with hE'
  have heffE : ∀ a, TK.wslotEffVal (V (inp.reader a)) E' =
      TK.wslotEffVal (V (inp.reader a)) held + inp.mval V a Cs.toSet := fun a => by
    rw [heff', TK.wslotEffVal_append, OracleDenseG3Restore.effVal_plain]; rfl
  have hrefE : ∀ a l, TK.wslotRefundVal (V (inp.reader a)) E' l =
      TK.wslotRefundVal (V (inp.reader a)) held l := fun a l => by
    rw [hrefv', TK.wslotRefundVal_append, OracleDenseG3Restore.refundVal_plain, add_zero]
  have hU := fun a => held_effVal_nonneg hheld hk (V (inp.reader a))
  have ha : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have : 0 ≤ a_tol TK.A_trial k inp.j := by unfold a_tol N_prec; positivity
    positivity
  refine ⟨⟨⟨?_, hrefnn', fun e he => (hresid' e he).1, hstat', ?_, subset_rfl, hM,
    fun a b hb hb' => absurd hb hb', fun i => ?_⟩, fun a => ?_, ?_⟩,
    fun h => absurd hinp.elementary h, ?_⟩
  · -- the cover
    refine OracleDenseAuditF5.SlotCover.congr_rest hcov hpw' ?_
    change TK.wslotSet E' = _
    rw [hset']
    simp [TK.wslotSet, plainSlot]
  · -- the refund titles
    rw [refundTitles_eq]
    have hsubT : titlesOf E' ⊆ titlesOf held := by
      intro l hl
      classical
      unfold titlesOf at hl ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      obtain ⟨e', he', hne⟩ := hl
      obtain ⟨e, he, hEq⟩ := hrefE' e' he'
      rw [hEq] at hne
      rcases List.mem_append.mp he with he | he
      · exact ⟨e, he, hne⟩
      · simp only [List.mem_singleton] at he; subst he; exact absurd rfl hne
    exact (Finset.card_le_card hsubT).trans (hheld.titles.trans (by unfold refundCap; omega))
  · -- the shortfall on the entrance graph
    have hpos' : 0 ≤ TK.wslotEffVal (V (inp.reader i)) E' := by
      rw [heffE]; have := mval_nonneg (V := V) (inp := inp) i Cs.toSet; linarith [hU i]
    refine rowShortfall_le_of_forall (mul_nonneg ha hpos') fun l hl => ?_
    show inp.score V fg i l + TK.wslotRefundVal _ E' l -
        (inp.score V fg i (M i) + TK.wslotRefundVal _ E' (M i)) ≤
      a_tol TK.A_trial k inp.j / k * TK.wslotEffVal _ E'
    rw [hrefE, hrefE, heffE]
    exact hshort i l hl
  · -- every row is positive on the bank
    change 0 < TK.wslotEffVal _ E'
    rw [heffE]
    have := hCpos a
    linarith [hU a]
  · -- the measured gap
    refine (gap_ok610 hk).trans (le_trans ?_ hgapF2)
    have h0 := (floor_pos hk).le
    have := mul_le_mul_of_nonneg_left hgap h0
    change (N_prec k)⁻¹ ^ TK.c_r_trial * (δst k / 2) / 2 ≤
      (N_prec k)⁻¹ ^ TK.c_r_trial * |_ - _| / 2
    linarith
  · -- the length of the chart
    show (TK.buildIndicatorUnspent (held ++ [plainSlot Cs]) [X] _ _).length ≤ _
    rw [OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton]
    simp only [List.length_append, List.length_singleton]
    exact hlen

end Fail

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

section FailSem

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_anti HeldOK effScoreOf
  mval_nonneg PwDisj score_append mval_append pwDisj_append_iff)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal val_slotListSet_of_pw)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal levelFacts LevelFacts bankAcct
  held_effVal_nonneg)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {a : Fin 2} {steps : List (ChildStep n K k)}
  {recut : Fin k → List CakeSlot} {p : Proposal k}

/-- The score of the holdings is the awarded score plus the untaken packets at the depot. -/
lemma score_holdS (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) (i l : Fin k) :
    inp.score V (holdS inp hk r pk a steps recut) i l =
      inp.score V (awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps))
        i l + (if l = depot₀ inp then
          listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) else 0) := by
  classical
  have h := H.cover.grants_pw l
  change PwDisj (awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps) l ++
    if l = depot₀ inp then untakenNb inp hk r pk (recMatch inp.M₀ steps) else []) at h
  obtain ⟨-, h5, h6⟩ := pwDisj_append_iff.mp h
  have e1 := score_append (V := V) (inp := inp)
    (P := awHold_nb inp hk r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ steps))
    (B := fun l => if l = depot₀ inp then untakenNb inp hk r pk (recMatch inp.M₀ steps) else [])
    i l h6
  change inp.score V (fun l => awHold_nb inp hk r pk (layX inp a recut (fun _ => []))
    (recMatch inp.M₀ steps) l ++ if l = depot₀ inp then
      untakenNb inp hk r pk (recMatch inp.M₀ steps) else []) i l = _
  rw [e1]
  unfold EnclosedLevelInput.score
  split_ifs with hl
  · rw [hl, ite_eq_left rfl] at h5
    unfold EnclosedLevelInput.mval
    rw [val_slotListSet_of_pw _ h5]
    unfold listVal
    ring
  · simp [EnclosedLevelInput.mval]

/-- **The shortfall of the account on the bank**: the posted shortfall, the awarded error and the
untaken packets at the depot, which fit the division tolerance of the remainder. -/
lemma fail_short (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) :
    ∀ i l, (i, l) ∈ inp.G.edges →
      (inp.score V (holdS inp hk r pk a steps recut) i l +
          TK.wslotRefundVal (V (inp.reader i)) p.held l) -
        (inp.score V (holdS inp hk r pk a steps recut) i (recMatch inp.M₀ steps i) +
          TK.wslotRefundVal (V (inp.reader i)) p.held (recMatch inp.M₀ steps i)) ≤
      a_tol TK.A_trial k inp.j / k *
        (TK.wslotEffVal (V (inp.reader i)) p.held + inp.mval V i pk.rem.toSet) := by
  intro i l hl
  have hinp := H.hinp
  have hlev := levelFacts hinp H.dense
  have hK25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hfull := post_full hlev (P := postInp inp hk r pk) rfl rfl (fun _ => rfl) H.ok H.held H.pwE
    (T := postT V inp hk r pk a recut (fun _ => [])) (H.postEff p.held) H.postScore (fun _ _ => rfl) i l hl
  rw [H.matchEq] at hfull
  rw [score_holdS H, score_holdS H]
  have hle := H.score_le i l hl
  have hge := H.score_ge i
  have hu0 := OracleDenseAuditG3.listVal_nonneg (V (inp.reader i))
    (untakenNb inp hk r pk (recMatch inp.M₀ steps))
  have hun := H.untaken i
  have hcR := H.rem_cR i
  have hd1 : (if l = depot₀ inp then
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) else 0) ≤
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) := by
    split_ifs <;> linarith
  have hd2 : 0 ≤ (if recMatch inp.M₀ steps i = depot₀ inp then
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) else 0) := by
    split_ifs <;> linarith
  -- the errors against the remainder
  have hA := atol_ge hk hK25 hinp.K_lt H.dense
  have hq : qS k = ypow k 498 := by
    unfold qS; rw [OracleDenseC2Prelim.yp_def, OracleDenseAuditF5.ypow_def]
  have hk1 : (k : ℝ) * ypow k 747 ≤ ypow k 746 := k_ypow_succ_le hk 746
  have hk2 : (k : ℝ) * ypow k 498 ≤ ypow k 497 := k_ypow_succ_le hk 497
  have h83a := ypow_anti hk (show 83 ≤ 746 by norm_num)
  have h83b := ypow_anti hk (show 83 ≤ 497 by norm_num)
  have hc := mval_nonneg (V := V) (inp := inp) i pk.rem.toSet
  have herr : (k : ℝ) * eBack k * cR r i +
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) ≤
      a_tol TK.A_trial k inp.j / k * inp.mval V i pk.rem.toSet := by
    rw [eBack_eq]
    rw [hq] at hun
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * ypow k 747 * cR r i ≤ (k : ℝ) * ypow k 747 * (2 * inp.mval V i pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left hcR (by have := (ypow_pos hk 747).le; positivity)
    have e2 : (k : ℝ) * (ypow k 498 / 2) * cR r i ≤
        (k : ℝ) * (ypow k 498 / 2) * (2 * inp.mval V i pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left hcR (by have := (ypow_pos hk 498).le; positivity)
    have e3 : (2 * ((k : ℝ) * ypow k 747) + (k : ℝ) * ypow k 498) * inp.mval V i pk.rem.toSet ≤
        a_tol TK.A_trial k inp.j / k * inp.mval V i pk.rem.toSet := by
      apply mul_le_mul_of_nonneg_right _ hc
      have := (ypow_pos hk 83).le
      linarith
    nlinarith
  have hU := held_effVal_nonneg H.held hk (V (inp.reader i))
  rw [mul_add]
  linarith

end FailSem

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 6: The settlement tree -/

section SettleTree

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti HeldOK mval_nonneg PwDisj
  readerSet mem_readerSet)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal val_slotListSet_of_pw titleReaders outGrants
  SetCover)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal bankAcct)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (GrantsPW)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (DenseOutFrag2 famGrants blockRuns_famGrants_le)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {a : Fin 2} {steps : List (ChildStep n K k)}
  {recut : Fin k → List CakeSlot} {p : Proposal k}

/-- `24 N^{-890} ≤ δ`. -/
lemma eps_le_δst (hk : 1 ≤ k) : 24 * ypow k 890 ≤ δst k := by
  unfold δst
  have h1 : ypow k 751 ≤ ypow k 750 / 1000 := OracleDenseAuditF5.ypow_succ_le hk 750
  have h2 := ypow_anti hk (show 751 ≤ 890 by norm_num)
  have h3 := (ypow_pos hk 750).le
  linarith

/-- **A failed settlement is a measured division on the bank `E ⊔ pk.rem`.** -/
theorem fail_out_sem (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    {P : Fin k → CakeSlot} (hPu : (⋃ t, (P t).toSet) = pk.rem.toSet)
    (hPref : ∀ t, inp.mval V inp.r_ref (P t).toSet =
      qCut k (listVal (V (inp.reader inp.r_ref)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)))
        (inp.mval V inp.r_ref pk.rem.toSet) (stockOrder k (depot₀ inp)) t)
    {i₀ lf : Fin k}
    (hbad : δst k * (inp.mval V i₀ (TK.wslotSet p.held) +
        listVal (V (inp.reader i₀)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
        inp.mval V i₀ pk.rem.toSet) <
      |vL V inp (fun i => listVal (V (inp.reader i))
          (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i₀ lf -
        (listVal (V (inp.reader i₀)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
          inp.mval V i₀ pk.rem.toSet) / k|)
    {fE fC fX : Fin n → ℝ} (hfE : ∀ i, fE (inp.reader i) = inp.mval V i (TK.wslotSet p.held))
    (hfC : ∀ i, fC (inp.reader i) = inp.mval V i pk.rem.toSet)
    (hfX : ∀ i, fX (inp.reader i) = inp.mval V i (P (stockOrder k lf)).toSet) :
    (failOut inp (holdS inp hk r pk a steps recut) p.held pk.rem (recMatch inp.M₀ steps) fE fC i₀
        (P (stockOrder k lf)) fX).Sem C_w V inp ∧
      GraphNoRefund (failOut inp (holdS inp hk r pk a steps recut) p.held pk.rem
        (recMatch inp.M₀ steps) fE fC i₀ (P (stockOrder k lf)) fX) ∧
      ∀ acct kind, failOut inp (holdS inp hk r pk a steps recut) p.held pk.rem
          (recMatch inp.M₀ steps) fE fC i₀ (P (stockOrder k lf)) fX = .earlyDivision acct kind →
        acct.E.length ≤ divSlotCap K inp.j := by
  classical
  have hinp := H.hinp
  have hk2 : 2 ≤ k := hinp.two_le_k
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := H.rho
  set u : Fin k → ℝ := fun i => listVal (V (inp.reader i))
    (untakenNb inp hk r pk (recMatch inp.M₀ steps)) with hu
  set b : ℝ := if lf = depot₀ inp then 1 else 0 with hb_def
  have hb : b = 0 ∨ b = 1 := by rw [hb_def]; split_ifs <;> simp
  have hσ : (stockOrder k lf = stockOrder k (depot₀ inp)) ↔ lf = depot₀ inp :=
    (stockOrder k).injective.eq_iff
  have h₂ : b * u inp.r_ref + inp.mval V inp.r_ref (P (stockOrder k lf)).toSet =
      (u inp.r_ref + inp.mval V inp.r_ref pk.rem.toSet) / k := by
    rw [hPref]
    unfold qCut
    rw [hb_def]
    by_cases h : lf = depot₀ inp
    · rw [ite_eq_left h, ite_eq_left (hσ.mpr h)]; ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hσ.mp h'))]; ring
  have h₁ : δst k * (inp.mval V i₀ (TK.wslotSet p.held) + u i₀ + inp.mval V i₀ pk.rem.toSet) <
      |b * u i₀ + inp.mval V i₀ (P (stockOrder k lf)).toSet -
        (u i₀ + inp.mval V i₀ pk.rem.toSet) / k| := by
    have e : vL V inp u P i₀ lf = b * u i₀ + inp.mval V i₀ (P (stockOrder k lf)).toSet := by
      unfold vL
      rw [hb_def]
      split_ifs <;> ring
    rw [← e]
    exact hbad
  have hg := fail_gap hk2 (δst_pos hk) (eps_le_δst hk) hρ0 hρ1
    (mval_nonneg (V := V) (inp := inp) i₀ (TK.wslotSet p.held)) (H.rem_pos i₀)
    (mval_nonneg (V := V) (inp := inp) inp.r_ref (TK.wslotSet p.held)) (H.rem_pos inp.r_ref)
    (OracleDenseAuditG3.listVal_nonneg _ _) (hρ i₀) (hρ inp.r_ref) hb h₂ h₁
  have hM : inp.G.IsPerfectMatching (recMatch inp.M₀ steps) := fun i => by
    have := H.matching i
    rw [H.matchEq] at this
    exact H.graph_sub this
  have hlen : 3 * (p.held.length + 1) ≤ divSlotCap K inp.j := by
    have h1 := divSlotCap_step (K := K) (j := inp.j) H.dense
    have h2 := H.len
    have h3 := OracleDenseF1Complete.hundred_le_divSlotCap K (inp.j + 1)
    omega
  have hsub : (P (stockOrder k lf)).toSet ⊆ pk.rem.toSet := by
    rw [← hPu]; exact Set.subset_iUnion (fun t => (P t).toSet) _
  unfold failOut
  simp only [hfE, hfC, hfX]
  split_ifs with hsep
  · obtain ⟨h1, h2, h3⟩ := bank_sem (C_w := C_w) hinp hk H.cover H.held hM subset_rfl i₀ inp.r_ref
      H.rem_pos hsep (fail_short H) hlen
    exact ⟨h1, h2, fun acct kind h => by cases h; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ := bank_sem (C_w := C_w) hinp hk H.cover H.held hM hsub i₀ inp.r_ref
      H.rem_pos (hg.resolve_left hsep) (fail_short H) hlen
    exact ⟨h1, h2, fun acct kind h => by cases h; exact h3⟩

lemma outGrants_passOut (fg : Fin k → List CakeSlot) (newA : Fin k → Fin k → ℝ)
    (p : Proposal k) : outGrants (passOut inp fg newA p) = fg := by
  classical
  cases p with
  | cont T G' M' =>
      by_cases h : G'.IsElementary
      · simp [passOut, h, outGrants]
      · simp [passOut, h, outGrants, OracleDenseAuditG3.tailAccount]
  | div E G M kind =>
      cases kind <;> rfl

lemma outGrants_failOut (hold : Fin k → List CakeSlot) (E : List (TK.WeightedSlot (Fin k)))
    (C : CakeSlot) (M : Fin k ≃ Fin k) (fE fC : Fin n → ℝ) (i₀ : Fin k) (X : CakeSlot)
    (fX : Fin n → ℝ) : outGrants (failOut inp hold E C M fE fC i₀ X fX) = hold := by
  classical
  unfold failOut
  split_ifs <;> rfl

lemma mem_titleReaders {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    inp.reader i ∈ titleReaders inp l :=
  Finset.mem_image_of_mem _ ((inp.G.mem_readers).mpr h)

/-- **The test stage of the settlement**: every outcome has the guarantee of the audit and holds
no refunds on a graph return. -/
theorem stlTest_spec (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    {fU fC fE : Fin n → ℝ}
    (hfU : ∀ i, fU (inp.reader i) =
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)))
    (hfC : ∀ i, fC (inp.reader i) = inp.mval V i pk.rem.toSet)
    (hfE : ∀ i, fE (inp.reader i) = inp.mval V i (TK.wslotSet p.held))
    {P : Fin k → CakeSlot} (hpart : IsConsecutiveShellPartition hk pk.rem P)
    (hPu : (⋃ t, (P t).toSet) = pk.rem.toSet)
    (hPref : ∀ t, inp.mval V inp.r_ref (P t).toSet =
      qCut k (listVal (V (inp.reader inp.r_ref)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)))
        (inp.mval V inp.r_ref pk.rem.toSet) (stockOrder k (depot₀ inp)) t)
    {fP : Fin k → Fin n → ℝ}
    (hfP : ∀ l, ∀ x ∈ titleReaders inp l, fP l x = (V x).val (P (stockOrder k l)).toSet) :
    RWTree.Spec V (fun out => AuditPost C_w V inp blk out ∧ GraphNoRefund out)
      ((readerSet inp).card +
        ∑ l, ((holdS inp hk r pk a steps recut l).length + 1) * (titleReaders inp l).card)
      (stlTest inp hk r pk a steps recut p fU fC fE P fP) := by
  classical
  have hPd : Pairwise fun t₁ t₂ => Disjoint (P t₁).toSet (P t₂).toSet := hpart.pairwise_disjoint
  unfold stlTest
  split_ifs with hf
  · -- a failed grant
    have hspec := hf.choose_spec
    generalize hf.choose = e at hspec ⊢
    obtain ⟨i₀, lf⟩ := e
    obtain ⟨hedge, hlt⟩ := hspec
    refine ((TK.evalSlotListOnFinset_spec V [P (stockOrder k lf)] (readerSet inp)).map
      fun fX hfX => ?_).mono_budget (by simp)
    have hfX' : ∀ i, fX (inp.reader i) = inp.mval V i (P (stockOrder k lf)).toSet := fun i => by
      rw [hfX _ (mem_readerSet inp i)]; simp [EnclosedLevelInput.mval]
    have hbad : δst k * (inp.mval V i₀ (TK.wslotSet p.held) +
        listVal (V (inp.reader i₀)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
        inp.mval V i₀ pk.rem.toSet) <
      |vL V inp (fun i => listVal (V (inp.reader i))
          (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i₀ lf -
        (listVal (V (inp.reader i₀)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
          inp.mval V i₀ pk.rem.toSet) / k| := by
      have h := hlt
      unfold obsL at h
      rw [hfE, hfU, hfC, hfP lf _ (mem_titleReaders hedge)] at h
      unfold vL
      exact h
    obtain ⟨h1, h2, h3⟩ := fail_out_sem H hPu hPref hbad hfE hfC hfX'
    refine ⟨⟨h1, ?_, h3⟩, h2⟩
    unfold DenseOutFrag2
    rw [outGrants_failOut]
    have hpw : GrantsPW (fun l => holdS inp hk r pk a steps recut l ++ ([] : List CakeSlot)) := by
      simpa using GrantsPW.ofSetCover (SetCover.ofSlotCover H.cover)
    have hf := H.frag (fun _ => []) (OracleDenseFinePayExits.blockRuns_nil_le blk hk H.contig)
      (fun _ => by simp) hpw
    simpa using hf
  · -- every grant passes
    push Not at hf
    have hcov := settled_cover H hPd hPu
    have htest : ∀ i l, (i, l) ∈ inp.G.edges →
        |vL V inp (fun i => listVal (V (inp.reader i))
            (untakenNb inp hk r pk (recMatch inp.M₀ steps))) P i l -
          (listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
            inp.mval V i pk.rem.toSet) / k| ≤
        δst k * (inp.mval V i (TK.wslotSet p.held) +
          listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
          inp.mval V i pk.rem.toSet) := by
      intro i l hl
      have h := hf (i, l)
      unfold StlBad at h
      simp only [not_and, not_lt] at h
      have h' := h hl
      unfold obsL at h'
      rw [hfE, hfU, hfC, hfP l _ (mem_titleReaders hl)] at h'
      unfold vL
      exact h'
    have hlenS : ∀ l, (holdS inp hk r pk a steps recut l ++ [P (stockOrder k l)]).length =
        (holdS inp hk r pk a steps recut l).length + 1 := fun l => by simp
    have hspec := spec_runFin (V := V) k
      (fun l f => ∀ x ∈ titleReaders inp l,
        f x = ((holdS inp hk r pk a steps recut l ++ [P (stockOrder k l)]).map
          fun S => (V x).val S.toSet).sum)
      (fun l => ((holdS inp hk r pk a steps recut l).length + 1) * (titleReaders inp l).card)
      (fun l => TK.evalSlotListOnFinset (holdS inp hk r pk a steps recut l ++
        [P (stockOrder k l)]) (titleReaders inp l))
      (fun l => by
        have := TK.evalSlotListOnFinset_spec V (holdS inp hk r pk a steps recut l ++
          [P (stockOrder k l)]) (titleReaders inp l)
        rw [hlenS] at this
        exact this)
    refine (hspec.map fun fG hfG => ?_).mono_budget (by omega)
    have hnewA : ∀ i l, (i, l) ∈ inp.G.edges →
        inp.A_mod i l + fG l (inp.reader i) =
          inp.score V (fgS inp hk r pk a steps recut P) i l := by
      intro i l hl
      rw [hfG l _ (mem_titleReaders hl)]
      unfold EnclosedLevelInput.score EnclosedLevelInput.mval
      rw [val_slotListSet_of_pw _ (hcov.grants_pw l)]
      rfl
    obtain ⟨h1, h2, h3⟩ := pass_sem H hPd hPu htest hnewA
    refine ⟨⟨h1, ?_, h3⟩, h2⟩
    unfold DenseOutFrag2
    rw [outGrants_passOut]
    have hruns : OracleDenseH1Recut.blockRuns blk (fun l => [P (stockOrder k l)]) ≤
        2 * (Finset.univ.image blk).card := by
      have h := blockRuns_famGrants_le hpart blk (stockOrder k) H.contig ∅
      have e : famGrants P (stockOrder k) ∅ = fun l => [P (stockOrder k l)] := by
        funext l; unfold famGrants; simp
      rw [e] at h
      simp only [Finset.card_empty, add_zero] at h
      omega
    exact H.frag (fun l => [P (stockOrder k l)]) hruns (fun _ => by simp)
      (GrantsPW.ofSetCover (SetCover.ofSlotCover hcov))

end SettleTree

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

section SettleTree2

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack RegimeR)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ qS)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti mval_nonneg readerSet
  mem_readerSet readerSet_card)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal val_slotListSet_of_pw titleReaders)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {a : Fin 2} {steps : List (ChildStep n K k)}
  {recut : Fin k → List CakeSlot} {p : Proposal k}

/-- The untaken packets are worth at most `(u + c) / k` in every row, so every quota of the cut is
nonnegative. -/
lemma StlHyp.k_untaken_le (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p) (i : Fin k) :
    (k : ℝ) * listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) ≤
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) +
        inp.mval V i pk.rem.toSet := by
  have hun := H.untaken i
  have hcR := H.rem_cR i
  have hc := (H.rem_pos i).le
  have hu0 := OracleDenseAuditG3.listVal_nonneg (V (inp.reader i))
    (untakenNb inp hk r pk (recMatch inp.M₀ steps))
  have hq : qS k = ypow k 498 := by
    unfold qS; rw [OracleDenseC2Prelim.yp_def, OracleDenseAuditF5.ypow_def]
  rw [hq] at hun
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) * ypow k 498 ≤ ypow k 497 := k_ypow_succ_le hk 497
  have h2 : (k : ℝ) * ypow k 497 ≤ ypow k 496 := k_ypow_succ_le hk 496
  have h3 := OracleDenseAuditF5.ypow_le_one hk 496
  have hy := (ypow_pos hk 498).le
  -- `u ≤ k y c`, so `k u ≤ k^2 y c ≤ c`
  have h4 : listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) ≤
      (k : ℝ) * ypow k 498 * inp.mval V i pk.rem.toSet := by
    have : (k : ℝ) * (ypow k 498 / 2) * cR r i ≤
        (k : ℝ) * (ypow k 498 / 2) * (2 * inp.mval V i pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left hcR (by positivity)
    nlinarith
  have h5 : (k : ℝ) * ((k : ℝ) * ypow k 498) ≤ 1 := by nlinarith
  have h6 : (k : ℝ) * listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)) ≤
      (k : ℝ) * ((k : ℝ) * ypow k 498 * inp.mval V i pk.rem.toSet) :=
    mul_le_mul_of_nonneg_left h4 hk0
  nlinarith

/-- **The cut stage of the settlement.** -/
theorem stlCut_spec (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    {fU fC fE : Fin n → ℝ}
    (hfU : ∀ i, fU (inp.reader i) =
      listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)))
    (hfC : ∀ i, fC (inp.reader i) = inp.mval V i pk.rem.toSet)
    (hfE : ∀ i, fE (inp.reader i) = inp.mval V i (TK.wslotSet p.held)) :
    RWTree.Spec V (fun out => AuditPost C_w V inp blk out ∧ GraphNoRefund out)
      ((k - 1) + (∑ l, (titleReaders inp l).card + ((readerSet inp).card +
        ∑ l, ((holdS inp hk r pk a steps recut l).length + 1) * (titleReaders inp l).card)))
      (stlCut inp hk r pk a steps recut p fU fC fE) := by
  classical
  have hu0 := OracleDenseAuditG3.listVal_nonneg (V (inp.reader inp.r_ref))
    (untakenNb inp hk r pk (recMatch inp.M₀ steps))
  have hq : ∀ t, 0 ≤ qCut k (fU (inp.reader inp.r_ref)) (fC (inp.reader inp.r_ref))
      (stockOrder k (depot₀ inp)) t := by
    rw [hfU, hfC]
    exact qCut_nonneg hk hu0 (H.rem_pos _).le (H.k_untaken_le _) _
  have hsum : ∑ t, qCut k (fU (inp.reader inp.r_ref)) (fC (inp.reader inp.r_ref))
      (stockOrder k (depot₀ inp)) t = (V (inp.reader inp.r_ref)).val pk.rem.toSet := by
    rw [sum_qCut hk, hfC]; rfl
  unfold stlCut
  rw [ite_eq_left hq]
  refine (TK.cutConsecutiveSubslots_spec V (inp.reader inp.r_ref) k hk pk.rem _ hq hsum).bind
    fun P ⟨hpart, hunion, hvals⟩ => ?_
  have hspec := spec_runFin (V := V) k
    (fun l f => ∀ x ∈ titleReaders inp l, f x = (V x).val (P (stockOrder k l)).toSet)
    (fun l => (titleReaders inp l).card)
    (fun l => TK.evalSlotListOnFinset [P (stockOrder k l)] (titleReaders inp l))
    (fun l => by
      have := TK.evalSlotListOnFinset_spec V [P (stockOrder k l)] (titleReaders inp l)
      simpa using this)
  refine hspec.bind fun fP hfP => ?_
  have hPref : ∀ t, inp.mval V inp.r_ref (P t).toSet =
      qCut k (listVal (V (inp.reader inp.r_ref)) (untakenNb inp hk r pk (recMatch inp.M₀ steps)))
        (inp.mval V inp.r_ref pk.rem.toSet) (stockOrder k (depot₀ inp)) t := by
    intro t
    have h := hvals t
    rw [hfU, hfC] at h
    exact h
  exact stlTest_spec H hfU hfC hfE hpart hunion hPref hfP

variable (inp) in
/-- The queries of the settlement. -/
noncomputable def stlQ (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (p : Proposal k) : ℕ :=
  (untakenNb inp hk r pk (recMatch inp.M₀ steps)).length * (readerSet inp).card +
    ([pk.rem].length * (readerSet inp).card +
    ((p.held.map TK.WeightedSlot.slot).length * (readerSet inp).card +
    ((k - 1) + (∑ l, (titleReaders inp l).card + ((readerSet inp).card +
      ∑ l, ((holdS inp hk r pk a steps recut l).length + 1) * (titleReaders inp l).card)))))

/-- **The settlement tree**: every outcome has the guarantee of the audit and holds no refunds on a
graph return, within `stlQ` queries. -/
theorem stl610_spec (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    (extP : OracleDenseFineNeutralPost.PostedExt n K k) :
    RWTree.Spec V (fun out => AuditPost C_w V inp blk out ∧ GraphNoRefund out)
      (stlQ inp hk r pk a steps recut p) (stl610 inp r pk st extP a steps recut p) := by
  unfold stl610 stlQ
  rw [dite_eq_left hk]
  refine (TK.evalSlotListOnFinset_spec V (untakenNb inp hk r pk (recMatch inp.M₀ steps))
    (readerSet inp)).bind fun fU hfU => ?_
  refine (TK.evalSlotListOnFinset_spec V [pk.rem] (readerSet inp)).bind fun fC hfC => ?_
  refine (TK.evalSlotListOnFinset_spec V (p.held.map TK.WeightedSlot.slot)
    (readerSet inp)).bind fun fE hfE => ?_
  refine stlCut_spec H (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [hfU _ (mem_readerSet inp i)]; rfl
  · rw [hfC _ (mem_readerSet inp i)]; simp [EnclosedLevelInput.mval]
  · rw [hfE _ (mem_readerSet inp i)]
    unfold EnclosedLevelInput.mval TK.wslotSet
    rw [val_slotListSet_of_pw _ H.pwE]

/-- **The settlement costs at most `30000 A_{j-1}` queries.** -/
lemma stlQ_le (H : StlHyp C_w j₀ V inp blk hk r pk st a steps recut p)
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) :
    ((stlQ inp hk r pk a steps recut p : ℕ) : ℝ) ≤
      30000 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hinp := H.hinp
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hA
  have hkA : (k : ℝ) ≤ A := OracleDenseF1Complete.k_le_A hinp
  have hA1 : (1 : ℝ) ≤ A := OracleDenseF1Complete.one_le_A hinp
  have hcard : (readerSet inp).card ≤ k := readerSet_card inp
  have hcardR : ((readerSet inp).card : ℝ) ≤ k := by exact_mod_cast hcard
  -- the untaken packets
  have hun : (untakenNb inp hk r pk (recMatch inp.M₀ steps)).length ≤
      OracleDenseC2Prelim.mS inp := by
    have h1 := OracleDenseFineNeutralPayF5.untakenNb_length_le (inp := inp) (hk := hk) (r := r)
      (pk := pk) (recMatch inp.M₀ steps)
    rw [OracleDenseFineNeutral.nf_eq hr hreg.1] at h1
    exact h1
  have hkm := OracleDenseC2Prelim.k_mul_mS_le hinp H.dense
  have h1 : (((untakenNb inp hk r pk (recMatch inp.M₀ steps)).length * (readerSet inp).card : ℕ) :
      ℝ) ≤ 2 * A := by
    have : (untakenNb inp hk r pk (recMatch inp.M₀ steps)).length * (readerSet inp).card ≤
        k * OracleDenseC2Prelim.mS inp := by
      have := Nat.mul_le_mul hun hcard
      linarith
    have : (((untakenNb inp hk r pk (recMatch inp.M₀ steps)).length * (readerSet inp).card : ℕ) :
        ℝ) ≤ ((k * OracleDenseC2Prelim.mS inp : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- the held chart
  have hE : p.held.length ≤ divSlotCap K inp.j := H.len_le
  have hdc := OracleDenseH1Recut.k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
    (le_trans H.dense (Nat.le_succ _))
  have h3 : (((p.held.map TK.WeightedSlot.slot).length * (readerSet inp).card : ℕ) : ℝ) ≤ A := by
    have : (p.held.map TK.WeightedSlot.slot).length * (readerSet inp).card ≤
        2 * k * (divSlotCap K inp.j + 1) := by
      rw [List.length_map]
      have := Nat.mul_le_mul hE hcard
      nlinarith
    have : (((p.held.map TK.WeightedSlot.slot).length * (readerSet inp).card : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- the readers of the titles
  have hTR := OracleDenseAuditG3.sum_titleReaders_card_le inp
  have haud := hinp.audience
  have hTRR : ((∑ l, (titleReaders inp l).card : ℕ) : ℝ) ≤ 602 * A := by
    have : ((∑ l, (titleReaders inp l).card : ℕ) : ℝ) ≤ (k : ℝ) + inp.activeEdges.card := by
      exact_mod_cast hTR
    unfold C_aud at haud
    linarith
  -- the settled grants
  have hfr := H.frag (fun _ => []) (OracleDenseFinePayExits.blockRuns_nil_le blk hk H.contig)
    (fun _ => by simp) (by simpa using
      OracleDenseH1Recut.GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover H.cover))
  simp only [List.append_nil] at hfr
  have hsumH := OracleDenseBlockPrelim.sum_titleReaders_le_of_frag2 hinp hfr
  have hD : (OracleDenseH1Recut.Dcoef + 10002) * A = 21002 * A := by
    unfold OracleDenseH1Recut.Dcoef; ring
  have e : ∑ l, ((holdS inp hk r pk a steps recut l).length + 1) * (titleReaders inp l).card =
      ∑ l, (holdS inp hk r pk a steps recut l).length * (titleReaders inp l).card +
        ∑ l, (titleReaders inp l).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hQ : stlQ inp hk r pk a steps recut p =
      (untakenNb inp hk r pk (recMatch inp.M₀ steps)).length * (readerSet inp).card +
        (readerSet inp).card +
        (p.held.map TK.WeightedSlot.slot).length * (readerSet inp).card + (k - 1) +
        ∑ l, (titleReaders inp l).card + (readerSet inp).card +
        ∑ l, (holdS inp hk r pk a steps recut l).length * (titleReaders inp l).card +
        ∑ l, (titleReaders inp l).card := by
    unfold stlQ
    rw [e]
    simp only [List.length_singleton, one_mul]
    ring
  rw [hQ]
  have hk1 : ((k - 1 : ℕ) : ℝ) ≤ k := by
    have : k - 1 ≤ k := Nat.sub_le k 1
    exact_mod_cast this
  push_cast
  push_cast at h1 h3 hTRR hsumH
  rw [hD] at hsumH
  linarith

end SettleTree2

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ### What the restoration hands to the settlement -/

section Mk

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder placedL)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady calPieces_of_acct)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets cR eBack RegimeR FineSiteFact)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (holdF5 untakenNb awHold_nb layX awCoverNB
  holdF5_cover remSlots_nb_eq)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (postT c0Acct parkE)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postInp PostedExt awPiecesNb awNb_score_le
  awNb_score_ge stopped_covers postInp_effScore layoutRecord_post st_valid_postInp)
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610 (PostedExtW StrictPass900 Bank610
  recut_restoreHypW last_child_factsW lastHeld_len_le)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow HeldOK)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (RestoreHyp layReserve)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch recMatch_of)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (keptProp ChildrenOK RecutOK)
open LeanCubic.UpperBound.OracleDenseH1Recut (Bmax)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (ContigBlk)

variable {n K k : ℕ}

/-- The kept outcome has the matching of the last child's account. -/
lemma keptProp_matching {t : ChildStep n K k} {p : Proposal k} (hp : keptProp t = some p) :
    p.matching = lastMatch t := by
  unfold keptProp at hp
  unfold lastMatch
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩ <;>
    rw [hto] at hp <;> cases hp <;> rfl

/-- **A kept outcome holds no refunds when its graph is not elementary**, if the last child's
return holds none on a graph return. -/
lemma keptProp_gnr {t : ChildStep n K k} {p : Proposal k} (hp : keptProp t = some p)
    (hg : GraphNoRefund t.out) : ¬ p.graph.IsElementary → ∀ e ∈ p.held, ∀ l, e.refund l = 0 := by
  unfold keptProp at hp
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩ <;>
    rw [hto] at hp
  · cases hp
  · cases hp
    intro _ e he l
    simp only [Proposal.held, List.mem_singleton] at he
    subst he
    rfl
  · cases hp
    rw [hto] at hg
    exact hg
  · cases hp
    intro _ e he l
    simp only [OracleDenseF1Transfer.tailProp, Proposal.held, OracleDenseF1Transfer.carveE,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The settlement's hypotheses hold** for a kept outcome that passed the checks of the
restoration, when the last child's return holds no refunds on a graph return. -/
theorem stlHyp_of (hCw0 : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (h9 : StrictPass900 r pk) (hk : 1 ≤ k) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hE : PostedExtW j₀ V inp hk r pk st extP) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {steps2 : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps2)
    {a : Fin 2} {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps2 a) recut)
    {t : ChildStep n K k} {p p' : Proposal k} (ht : (steps2 a).getLast? = some t)
    (hp : keptProp t = some p) (hg : ∀ s ∈ steps2 a, GraphNoRefund s.out)
    (hB610 : Bank610 V inp hk r pk (steps2 a) t)
    (e1 : p'.held = p.held) (e2 : p'.graph = p.graph) (e3 : p'.matching = p.matching)
    (hOK : p'.OK C_w V (postInp inp hk r pk) (intactGrants st a recut)) :
    StlHyp C_w j₀ V inp blk hk r pk st a (steps2 a) recut p' := by
  classical
  have hP := hE.inp_valid
  have hstP := st_valid_postInp (r := r) (pk := pk) hk hE.st_valid
  have hres1 : (st.layout a).reserve.length ≤ 1 := hE.same.reserve_le hr.v2 a
  have hheldp : p.held = lastHeld t := OracleDenseF5Probe.keptProp_held hp
  have hMt : recMatch inp.M₀ (steps2 a) = lastMatch t := recMatch_of ht
  -- the last child's account on the recut grants
  obtain ⟨hcv, hheld, -⟩ := last_child_factsW hCw0 hP hstP hE.ext_valid a hres1
    (layoutRecord_post hk (hch.record a)) ht (hok.1 t ht)
  have hRH : RestoreHyp C_w V (postInp inp hk r pk) (steps2 a).length (intactGrants st a recut)
      (fun l => (st.layout a).placed l) (extP.ext.placedVal a) recut (layReserve st a) p :=
    recut_restoreHypW hCw0 hP hstP hE.ext_valid a hres1 (layoutRecord_post hk (hch.record a)) ht
      hp (hok.1 t ht)
  obtain ⟨hpark, hX, hpw, hW, hH⟩ := stopped_covers hr hreg hE.same a hcv
  -- the pieces around `C_0`
  have hX0 : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet)
      (OracleDenseFinePrelim.calBase r
        (layX inp a recut (parkE inp (fun _ => []) (lastHeld t))))
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 =>
        [OracleDenseC2Prelim.atom r.v2.lay.S (.arm x.1 x.2)]) := by
    have hcovX : SlotCover inp.W_slot
        (c0Acct inp r (layX inp a recut (parkE inp (fun _ => []) (lastHeld t)))).grants
        ((c0Acct inp r (layX inp a recut
          (parkE inp (fun _ => []) (lastHeld t)))).E.map TK.WeightedSlot.slot) := by
      show SlotCover inp.W_slot _ [r.v2.lay.S.C0]
      exact hpark
    exact calPieces_of_acct (X := ⟨a, recut, parkE inp (fun _ => []) (lastHeld t),
      c0Acct inp r (layX inp a recut (parkE inp (fun _ => []) (lastHeld t))), 0⟩)
      hcovX (OracleDenseG3Restore.wslotSet_plain _) rfl
  have hcovA := awCoverNB hr hpk.toValid hk hX0 (recMatch inp.M₀ (steps2 a))
  have hcovH := holdF5_cover hk hcovA
  -- the awarded holdings against the posted table
  have hPV := awPiecesNb hr hpk.toValid hk hH hX (recMatch inp.M₀ (steps2 a))
  have hsls : ∀ i l, inp.score V (awHold_nb inp hk r pk (layX inp a recut (fun _ => []))
      (recMatch inp.M₀ (steps2 a))) i l = inp.score V (OracleDenseFineNeutralPost.awHoldNb inp hk
        r pk (layX inp a recut (fun _ => [])) (recMatch inp.M₀ (steps2 a))) i l := by
    intro i l
    unfold EnclosedLevelInput.score
    rw [OracleDenseFineNeutralStep.sls_aw_eq hk]
  -- the posted table of the recut grants
  have hpwI : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ recut l) :=
    fun l => hcv.grants_pw l
  refine
    { hinp := hinp
      dense := hdense
      cover := ?_
      held := by rw [e1, hheldp]; exact hheld
      matchEq := by rw [e3, keptProp_matching hp, hMt]
      graph_sub := by rw [e2]; exact hRH.graph_sub
      matching := by rw [e2, e3]; exact hRH.matching
      bank := fun i => ?_
      rem_pos := fun i => (OracleDenseFineNeutralPay.rem_facts hinp hr hreg hpk i).1
      rem_cR := fun i => (OracleDenseFineNeutralPay.rem_facts hinp hr hreg hpk i).2.1
      untaken := fun i => OracleDenseFineNeutralRest.untakenNb_le hinp hr hreg hpk hk _ i
      rho := exists_rho hinp hr hreg hpk h9 hk _
      score_le := fun i l hl => by
        rw [hsls]
        exact awNb_score_le hinp hr hsite hreg hpk.toValid hk hPV hl
      score_ge := fun i => by
        rw [hsls]
        exact awNb_score_ge hr hsite hreg hpk.toValid hk hPV i
      ok := hOK
      postEff := fun E i l => postInp_effScore hr hk hE.same a recut hpwI E i l
      gnr := by
        rw [e1, e2]
        exact keptProp_gnr hp (hg t (List.mem_of_getLast? ht))
      len := by
        rw [e1, hheldp]
        exact lastHeld_len_le ht (hch.Elen a)
      frag := fun pay hruns hlen hpwp => fragS hinp hdense hr hE.st_valid hE.coarse hB hc hk a
        (hch.record a) (hch.shrink a) (hch.frag a) hok hruns hlen hpwp
      contig := hc }
  · rw [e1, hheldp]
    exact hcovH
  · -- the bank bound at `N^{-610}`
    have h := hB610 i
    rw [← OracleDenseFineNeutralStep.remSlots_eq, remSlots_nb_eq] at h
    have hlv : listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps2 a)) ++
        [pk.rem]) = listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps2 a))) +
          inp.mval V i pk.rem.toSet := by
      simp [listVal, EnclosedLevelInput.mval]
    rw [hlv, ← hheldp, ← add_assoc] at h
    rw [e1]
    exact h

end Mk

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 7: No refunds on a graph division, at every exit

We run the children through `recG`, which keeps a return with no refunds on a graph division and
replaces any other return by an empty completion. On children meeting `MasterPostV4` this changes
nothing (`recG_spec`), and every leaf of `recG` holds no refunds on a graph division
(`leaves_recG`). So the hand-off of a missed packet, which restores the children's accounts, holds
none either (`leaves_missHandOff`). The other exits divide on the call's graph or hold plain
charts. -/

section Wrap

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV4 (MasterPostV4)

variable {n K k : ℕ}

open Classical in
/-- A return with no refunds on a graph division, and an empty completion otherwise. -/
noncomputable def gnrFix (out : EnclosedLevelOutcome k) : EnclosedLevelOutcome k :=
  if GraphNoRefund out then out else .completed (fun _ => []) (Equiv.refl _)

lemma gnrFix_gnr (out : EnclosedLevelOutcome k) : GraphNoRefund (gnrFix out) := by
  classical
  unfold gnrFix
  split_ifs with h
  · exact h
  · trivial

lemma gnrFix_of {out : EnclosedLevelOutcome k} (h : GraphNoRefund out) : gnrFix out = out := by
  classical
  unfold gnrFix
  rw [ite_eq_left h]

/-- **The children's runner with no refunds on a graph division.** -/
noncomputable def recG {β : Type}
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) :
    (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k) :=
  fun blk' c => (rec blk' c).map gnrFix

lemma leaves_recG {β : Type}
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) (blk' : Fin k → β × Option (Fin n))
    (c : EnclosedLevelInput n K k) : Leaves GraphNoRefund (recG rec blk' c) :=
  (Leaves.triv _).map fun out _ => gnrFix_gnr out

lemma recG_spec {C_w : ℝ} {V : Fin n → CakeValuation} {β : Type} [DecidableEq β]
    {rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)} {blk' : Fin k → β × Option (Fin n)}
    {c : EnclosedLevelInput n K k} (h : SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c)) :
    SpecDep V (MasterPostV4 C_w V c blk') (recG rec blk' c) :=
  h.map fun out q hq => by rw [gnrFix_of hq.2]; exact hq

lemma leaves_withCount {α : Type} {P : α → Prop} {t : RWTree n α} (h : Leaves P t) :
    ∀ c, Leaves (fun p : α × ℕ => P p.1) (OracleDenseLoop.withCount c t) := by
  induction h with
  | pure hp => intro c; exact .pure hp
  | eval _ ih => intro c; exact .eval fun r => ih r (c + 1)
  | cut _ ih => intro c; exact .cut fun r => ih r (c + 1)

/-- **The children of a layout loop hold no refunds on a graph division**, when every leaf of the
child runner holds none. -/
lemma leaves_loopFrom (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (hc : ∀ c, Leaves GraphNoRefund (child c)) (inp : EnclosedLevelInput n K k) :
    ∀ f cur, Leaves (fun L : List (ChildStep n K k) => ∀ s ∈ L, GraphNoRefund s.out)
      (OracleDenseLoop.loopFrom child inp f cur)
  | 0, cur => by
      simp only [OracleDenseLoop.loopFrom]
      exact .pure (by simp)
  | f + 1, cur => by
      classical
      simp only [OracleDenseLoop.loopFrom]
      refine (leaves_withCount (hc cur) 0).bind fun p hp => ?_
      split_ifs
      · refine .pure ?_
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact hp
      · split
        · refine (Leaves.triv _).bind fun vW' _ => (leaves_loopFrom child hc inp f _).map
            fun L hL => ?_
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hp
          · exact hL s hs
        · refine .pure ?_
          intro s hs
          simp only [List.mem_singleton] at hs
          subst hs
          exact hp

lemma leaves_runChildLoops {β : Type}
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) (hc : ∀ blk' c, Leaves GraphNoRefund (rec blk' c))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k) :
    Leaves (fun L : List (ChildStep n K k) × List (ChildStep n K k) =>
        ∀ a, ∀ s ∈ OracleDenseMaster.pairSteps L.1 L.2 a, GraphNoRefund s.out)
      (OracleDenseMasterV2.runChildLoops rec blk inp st) := by
  unfold OracleDenseMasterV2.runChildLoops OracleDenseLoop.runOneLayoutLoop
  refine (leaves_loopFrom _ (hc _) inp _ _).bind fun L₀ h₀ =>
    (leaves_loopFrom _ (hc _) inp _ _).bind fun L₁ h₁ => .pure ?_
  exact OracleDenseMaster.forall_pairSteps (Q := fun _ L => ∀ s ∈ L, GraphNoRefund s.out) h₀ h₁

end Wrap

section ExitLeaves

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV4 (CbNRF graphNoRefund_of_G acctNR_of_zero)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets)
open LeanCubic.UpperBound.OracleDenseFinePayExits (nilF)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- The exits of a missed packet measure on the close-shares account, which divides on the call's
graph. -/
lemma cbNRF_missCbF (hel : inp.G.IsElementary) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    CbNRF inp (OracleDenseFinePayExits.missCbF inp r pk i s) := by
  classical
  refine ⟨fun D hD => ?_, fun D u _ => .pure trivial⟩
  show Leaves GraphNoRefund (OracleDenseFineNeutralPosted.missMeas inp r pk i s D (.pure (nilF inp)))
  unfold OracleDenseFineNeutralPosted.missMeas OracleDenseFineNeutralPosted.measExit
  refine (Leaves.triv _).bind fun f _ => ?_
  split_ifs
  · exact .pure (graphNoRefund_of_G hel hD)
  · exact .pure trivial

/-- **The hand-off of a missed packet holds no refunds on a graph division**, on children that
hold none. -/
theorem leaves_missHandOff (hel : inp.G.IsElementary) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) (hc : ∀ blk' c, Leaves GraphNoRefund (rec blk' c))
    (blk : Fin k → β) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    Leaves GraphNoRefund (OracleDenseFinePayExits.runMissHandOffComplete rec blk inp r pk i s) := by
  unfold OracleDenseFinePayExits.runMissHandOffComplete
  refine (OracleDenseMasterV4.leaves_zeroMErrStage inp r.v2).bind fun z hz => ?_
  cases z with
  | inl out => exact .pure (hz out rfl)
  | inr p =>
      refine (leaves_runChildLoops rec hc blk inp p.1).bind fun L hL => ?_
      refine (OracleDenseMasterV4.runDenseF1Core_graphNoRefund hel _ blk hL).bind fun o ho => ?_
      cases o with
      | inl out => exact .pure (ho out rfl)
      | inr recut =>
          exact OracleDenseMasterV4.leaves_runProbeAndF5Fine hel r.v2 p.1 p.2 _ recut
            (cbNRF_missCbF hel r pk i s)

/-- **The unfunded exit pays from the remainder, held whole on the call's graph.** -/
lemma leaves_unfundedExit (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (u : OracleDenseFineNeutralPass.UnfundedIn n K k) :
    Leaves GraphNoRefund (OracleDenseFineNeutralPass.unfundedExit inp r pk u) := by
  classical
  unfold OracleDenseFineNeutralPass.unfundedExit
  split_ifs with hk
  · unfold OracleDenseFineNeutralPay.runPacketExit
    rw [dite_eq_left hk]
    refine (OracleDenseMasterV4.leaves_runPlacementOrd_gnr (inp := inp) _ ?_ _).map
      fun o ho => ?_
    · refine acctNR_of_zero fun e he l => ?_
      change e ∈ [OracleDenseAuditG3.plainSlot (k := k) pk.rem] at he
      rw [List.mem_singleton] at he
      subst he
      rfl
    · cases o with
      | done out => exact ho out rfl
      | declined => trivial
  · exact .pure trivial

/-- The stage after close shares on the awarded holdings. -/
lemma leaves_smallENB (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (dst : Fin 2) (u : Fin k)
    (sig : Option (OracleDenseFinePayExits.ExtraWit k × (Fin k → ℝ)))
    (d : OracleDenseAuditF5.F5Data k) (cV : Fin k → ℝ) (acct : EnclosedAccount k)
    (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot) (R : CakeSlot) :
    Leaves GraphNoRefund (OracleDenseFineNeutralPayF5.smallENB inp r pk st steps recut D_tr dst u
      sig d cV acct held C R) := by
  classical
  unfold OracleDenseFineNeutralPayF5.smallENB
  refine (Leaves.triv _).bind fun fR _ => ?_
  split_ifs
  · exact .pure trivial
  · exact leaves_unfundedExit r pk _
  · split
    · exact OracleDenseMasterV4.leaves_exchExitF r.v2 _ u _ _
    · exact OracleDenseMasterV4.leaves_fitExit _

/-- Section F.5 on the awarded holdings, on the marks. -/
lemma leaves_afterMarksNB (hel : inp.G.IsElementary) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr dem marks : Fin k → ℝ) (dst : Fin 2) (u : Fin k)
    (sig : Option (OracleDenseFinePayExits.ExtraWit k × (Fin k → ℝ))) :
    Leaves GraphNoRefund (OracleDenseFineNeutralPayF5.afterMarksNB inp hk r pk st steps recut D_tr
      dem marks dst u sig) := by
  classical
  unfold OracleDenseFineNeutralPayF5.afterMarksNB
  split_ifs
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      (OracleDenseMasterV4.leaves_f5Rest_gnr hel _ _).bind fun o ho => ?_
    cases o with
    | done out => exact .pure ho
    | smallCrops _ _ _ => exact .pure trivial
    | sharesClose acct held C R =>
        exact leaves_smallENB r pk st steps recut D_tr dst u sig _ _ acct held C R
  · exact .pure trivial

/-- **Section F.5 on the awarded holdings, with its exits, holds no refunds on a graph
division.** -/
theorem leaves_payF5 (hel : inp.G.IsElementary) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (wit : Fin k → Option (OracleDenseF5Recut.SignedRecutWit k)) :
    Leaves GraphNoRefund (OracleDenseFineNeutralPayF5.runNeutralPayF5AndUnfunded inp hk r pk st
      steps recut D_tr wit) := by
  classical
  unfold OracleDenseFineNeutralPayF5.runNeutralPayF5AndUnfunded
  refine (Leaves.triv _).bind fun marks _ => ?_
  split_ifs
  · split
    · unfold OracleDenseFineNeutralPayF5.signedNB
      refine (Leaves.triv _).bind fun fX _ => (Leaves.triv _).bind fun fY _ => ?_
      split_ifs
      · refine .pure ?_
        unfold OracleDenseFinePayExits.excDisc
        split_ifs <;> trivial
      · exact (Leaves.triv _).bind fun _ _ => leaves_afterMarksNB hel hk r pk st steps recut D_tr
          _ _ _ _ _
    · exact .pure trivial
  · exact leaves_afterMarksNB hel hk r pk st steps recut D_tr _ _ _ _ _

end ExitLeaves

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 8: The restoration with the settlement, and the front of the neutral step

The restoration of `OracleDenseFineNeutralRestore610` with the settlement `stl610` meets the
guarantee of `Restore610Valid`, with no refunds on a graph division, when the children hold none
(`restore610_validG`). We restate the audit and the probe on the posted layouts, the branch of
passed packets and the front with this guarantee, and with the representatives of the posted
children, which the funded exchange of `OracleDenseFineNeutralPayF5` needs. -/

section RestoreG

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal evalTable evalTable_spec)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti optSet readerSet readerSet_card
  mem_readerSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore RestoreObs obsSE obsEV keepProp
  keepProp_ok keepProp_isSome keepProp_shape obsSE_eq obsEV_eq layReserve KeepOK RestoreHyp)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift RecutOK keptProp restoreReadSum
  readRestore_spec_sum ChildrenOK)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseFineNeutralStep (neutral_step_consts)
open LeanCubic.UpperBound.OracleDenseH1Recut (Bmax)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (ContigBlk)

variable {n K k : ℕ}

/-- **What we ask of the restoration**, with no refunds on a graph division: as `Restore610Valid`,
for the records of both layouts with `ChildrenOK`, when the children of the layout hold no refunds
on a graph division. -/
def Restore610ValidG (b C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (R : PostRestore n K k) : Prop :=
  ∀ (steps2 : Fin 2 → List (ChildStep n K k)) (a : Fin 2) (recut : Fin k → List CakeSlot),
    ChildrenOK C_w j₀ V inp blk st steps2 → RecutOK V st blk a (steps2 a) recut →
    NoLift V inp (steps2 a) → (∀ t ∈ steps2 a, GraphNoRefund t.out) →
    SpecDep V (fun o q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out ∧ GraphNoRefund out) ∧
      (o = none → KeepFailsX V (postInp inp hk r pk) st a (steps2 a) recut
        (Bank610 V inp hk r pk (steps2 a))))
      (R.run a (steps2 a) recut)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The restoration with the settlement `stl610`** meets `Restore610ValidG` within `1/64` of the
level budget: the checks of the restoration cost at most `21007 A_{j-1}` queries and the settlement
at most `30000 A_{j-1}`. -/
theorem restore610_validG (hCw : C_w_neutral_restore610 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcg : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (h9 : StrictPass900 r pk) (hk : 1 ≤ k)
    {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hE : PostedExtW j₀ V inp hk r pk st extP) :
    Restore610ValidG (1 / 64) C_w j₀ V inp blk hk r pk st (restore610 stl610 inp r pk st extP) := by
  classical
  intro steps2 a recut hch hok hnl hg
  have hrec := hch.record a
  have hfrag := OracleDenseFineRootTail.frag2_intactS hinp hdense hB hcg hr hE.st_valid hE.same
    hE.coarse hch a hok
  have hdiv := hch.Elen a
  obtain ⟨-, -, -, -, -, hCw0⟩ := neutral_step_consts hCw
  have hP := hE.inp_valid
  have hstP : st.Valid j₀ V (postInp inp hk r pk) := st_valid_postInp hk hE.st_valid
  have hres1 : (st.layout a).reserve.length ≤ 1 := hE.same.reserve_le hr.v2 a
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 : (1 : ℝ) ≤ A := OracleDenseF1Complete.one_le_A hinp
  have hbudA : 21007 * A ≤ (1 / 128 : ℝ) * L := by
    rw [hLdef, levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    have hC : (60000000000 : ℝ) ≤ C_w := by
      have := hCw
      unfold C_w_neutral_restore610 OracleDenseFineNeutralStep.C_w_neutral_step at this
      exact this
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  have hbudB : 51007 * A ≤ (1 / 64 : ℝ) * L := by
    rw [hLdef, levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    have hC : (60000000000 : ℝ) ≤ C_w := by
      have := hCw
      unfold C_w_neutral_restore610 OracleDenseFineNeutralStep.C_w_neutral_step at this
      exact this
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  show SpecDep V _ (restoreRun610 stl610 inp r pk st extP a (steps2 a) recut)
  unfold restoreRun610
  rw [dite_eq_left hk]
  rcases ht : (steps2 a).getLast? with _ | t
  · refine .pure ⟨by simp only [CharP.cast_eq_zero]; positivity, (fun out h => by cases h),
      fun _ t p ht' _ _ => ?_⟩
    rw [ht] at ht'; cases ht'
  dsimp only
  rcases hp : keptProp t with _ | p
  · refine .pure ⟨by simp only [CharP.cast_eq_zero]; positivity, (fun out h => by cases h),
      fun _ t' p' ht' hp' _ => ?_⟩
    rw [ht] at ht'; cases ht'
    rw [hp] at hp'; cases hp'
  dsimp only
  -- the kept outcome
  have hRH : RestoreHyp C_w V (postInp inp hk r pk) (steps2 a).length (intactGrants st a recut)
      (fun l => (st.layout a).placed l) (extP.ext.placedVal a) recut (layReserve st a) p :=
    recut_restoreHypW hCw0 hP hstP hE.ext_valid a hres1 (layoutRecord_post hk hrec) ht hp
      (hok.1 t ht)
  have hpw := hRH.held_pw
  have hheld : p.held = lastHeld t := OracleDenseF5Probe.keptProp_held hp
  have hH : (p.held.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) := by
    rw [List.length_map, hheld]; exact lastHeld_len_le ht hdiv
  have hcost := restore_reads_le (pk := pk) hinp hdense hr hreg hpk hk hfrag hH
    (recMatch inp.M₀ (steps2 a))
  set P := postInp inp hk r pk with hPdef
  set Rm := remSlotsNb inp hk r pk (recMatch inp.M₀ (steps2 a)) with hRm
  refine (SpecDep.of_spec (readRestore_spec_sum V P (p.held.map TK.WeightedSlot.slot)
    (layReserve st a) recut)).bind fun o m₁ ⟨ho, hm₁⟩ => ?_
  refine (SpecDep.of_spec (evalTable_spec V (readerSet P) Rm)).bind fun tR m₂ ⟨htR, hm₂⟩ => ?_
  have hm12 : ((m₁ + m₂ : ℕ) : ℝ) ≤ 21007 * A := by
    have : m₁ + m₂ ≤ restoreReadSum P (p.held.map TK.WeightedSlot.slot).length recut +
        Rm.length * (readerSet P).card := by omega
    have hR' : ((m₁ + m₂ : ℕ) : ℝ) ≤ ((restoreReadSum P (p.held.map TK.WeightedSlot.slot).length
        recut + Rm.length * (readerSet P).card : ℕ) : ℝ) := by exact_mod_cast this
    exact hR'.trans hcost
  push_cast at hm12
  -- the readings are exact
  have hSE : ∀ i, obsSE P p.held o i = inp.mval V i (TK.wslotSet p.held) :=
    fun i => obsSE_eq ho hpw i
  have hEV : ∀ i, obsEV P p.held o i = TK.wslotEffVal (V (inp.reader i)) p.held :=
    fun i => obsEV_eq ho i
  have hfC : ∀ i, o.fC (P.reader i) = inp.mval V i (optSet (layReserve st a)) := fun i => ho.2.1 i
  have hTR : ∀ i, tblList tR Rm (P.reader i) = listVal (V (inp.reader i)) Rm :=
    fun i => tblList_eq htR (mem_readerSet P i)
  have hiff : ((∀ i, 2 * ypow k 610 * (obsSE P p.held o i + tblList tR Rm (P.reader i)) ≤
        obsEV P p.held o i) ∧
      (∀ i, ypow k 2000 * (obsSE P p.held o i + o.fC (P.reader i)) ≤ obsEV P p.held o i)) ↔
      (Bank610 V inp hk r pk (steps2 a) t ∧
        ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) +
          inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) p.held) := by
    unfold Bank610
    rw [← hheld]
    simp only [hSE, hEV, hfC, hTR]
    exact Iff.rfl
  by_cases hc : (∀ i, 2 * ypow k 610 * (obsSE P p.held o i + tblList tR Rm (P.reader i)) ≤
        obsEV P p.held o i) ∧
      (∀ i, ypow k 2000 * (obsSE P p.held o i + o.fC (P.reader i)) ≤ obsEV P p.held o i)
  · rw [ite_eq_left hc]
    obtain ⟨hB610, hB2000⟩ := hiff.mp hc
    rcases hkp : keepProp P (steps2 a).length (extP.ext.placedVal a) recut o p with _ | p'
    · refine .pure ⟨?_, (fun out h => by cases h), fun _ t' p'' ht' hp'' _ hboth => ?_⟩
      · push_cast; linarith
      · rw [ht] at ht'; cases ht'
        rw [hp] at hp''; cases hp''
        have := keepProp_isSome hRH ho hboth.2
        rw [hkp] at this
        exact absurd this (by simp)
    · obtain ⟨e1, e2, e3⟩ := keepProp_shape hkp
      have hOK := keepProp_ok hk hRH ho hkp
      have H := stlHyp_of hCw0 hinp hdense hr hsite hreg hpk h9 hk hE hB hcg hch hok ht hp hg hB610
        e1 e2 e3 hOK
      have hQ := stlQ_le H hr hreg
      refine ((SpecDep.of_spec (stl610_spec H extP)).map
        fun out q ⟨⟨hpost, hgnr⟩, hq⟩ => ⟨?_, fun out' h => ?_, fun h => by cases h⟩)
      · have hqR : (q : ℝ) ≤ (stlQ inp hk r pk a (steps2 a) recut p' : ℕ) := by exact_mod_cast hq
        push_cast; linarith
      · cases h; exact ⟨hpost, hgnr⟩
  · rw [ite_eq_right hc]
    refine .pure ⟨?_, (fun out h => by cases h), fun _ t' p'' ht' hp'' hX hboth => ?_⟩
    · push_cast; linarith
    · rw [ht] at ht'; cases ht'
      rw [hp] at hp''; cases hp''
      exact hc (hiff.mpr ⟨hX, hboth.1⟩)

end RestoreG

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

section AuditProbeG

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def HeldOK effScoreOf optSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol BankOK)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift KeepFails RecutOK ChildrenOK
  recutLayout recutLayout_spec recutLayout_cost_le)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF5Probe (runF5RecutProbe runF5RecutProbe_spec SignedRecutWit
  C_probe xiTol ProbeHyp C_w_f5_probe RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch recHeld_of recMatch_of)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The audit and the probe on the posted layouts, with no refunds on a graph division**
(`postAuditAndProbe_spec610` with `Restore610ValidG`): an outcome has the guarantee of the audit
and holds no refunds on a graph division, when the children hold none. -/
theorem postAuditAndProbe_spec610G (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hext : ∀ hk : 1 ≤ k, PostedExtW j₀ V inp hk r pk st extP)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    (hg : ∀ a, ∀ t ∈ steps a, GraphNoRefund t.out)
    {b : ℝ} (hb : 0 ≤ b) {R : PostRestore n K k}
    (hR : ∀ hk : 1 ≤ k, Restore610ValidG b C_w j₀ V inp blk hk r pk st R) :
    SpecDep V (fun o q => (q : ℝ) ≤ (2 * b + 6 / 64) * levelWorkBudget C_w K inp.j ∧
      match o with
      | .inl out => AuditPost C_w V inp blk out ∧ GraphNoRefund out
      | .inr pd => ∀ hk : 1 ≤ k, ProbeData610 C_w j₀ V inp blk hk r pk st steps pd)
      (postAuditAndProbe inp r pk st extP blk steps R) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hE := hext hk
  have hP := hE.inp_valid
  have hst := hE.st_valid
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 : (1 : ℝ) ≤ A := OracleDenseF1Complete.one_le_A hinp
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  have hbudA : 36 * A ≤ (1 / 64 : ℝ) * L := by
    rw [hLdef, levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    unfold C_w_f5_probe at hCw
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  have hbL : 0 ≤ b * L := mul_nonneg hb hL0
  unfold postAuditAndProbe
  rw [dite_eq_left hk]
  refine (OracleDenseFinePrelim.specDep_and_leaves
    (liftP_postW hinp hk hP hst hE.ext_valid blk 0 (hch.record 0))
    (OracleDenseMasterV4.leaves_liftRecordDiscrepancy hinp.elementary (steps 0))).bind
    fun o₀ q₀ ⟨⟨hq₀, hs₀, hn₀⟩, hl₀⟩ => ?_
  cases o₀ with
  | some out =>
      refine .pure ⟨?_, hs₀ out rfl, hl₀ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (OracleDenseFinePrelim.specDep_and_leaves
    (liftP_postW hinp hk hP hst hE.ext_valid blk 1 (hch.record 1))
    (OracleDenseMasterV4.leaves_liftRecordDiscrepancy hinp.elementary (steps 1))).bind
    fun o₁ q₁ ⟨⟨hq₁, hs₁, hn₁⟩, hl₁⟩ => ?_
  cases o₁ with
  | some out =>
      refine .pure ⟨?_, hs₁ out rfl, hl₁ out rfl⟩
      push_cast
      linarith
  | none =>
  have hnl : ∀ a, NoLift V inp (steps a) := fun a => by
    fin_cases a
    · exact hn₀ rfl
    · exact hn₁ rfl
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r' => RecutOK V st blk a (steps a) r')
      (fun a => recutCost (st.layout a).child.G (st.layout a).child.reader blk
        (OracleDenseAuditG3.listGrants (steps a)))
      (fun a => recutLayout st blk a (steps a)) (fun a => recutLayout_spec blk a (hch.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr', hq⟩ => ⟨?_, hr'⟩
    have h0 := recutLayout_cost_le hinp hdense hst 0 blk (hch.record 0) (hch.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst 1 blk (hch.record 1) (hch.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (st.layout a).child.G
        (st.layout a).child.reader blk (OracleDenseAuditG3.listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    rw [← hAdef] at h0 h1
    linarith
  refine hrecut.bind fun recut q₂ ⟨hq₂, hok⟩ => ?_
  refine (hR hk steps 0 (recut 0) hch (hok 0) (hnl 0) (hg 0)).bind
    fun o₂ q₃ ⟨hq₃, hs₃, hn₃⟩ => ?_
  cases o₂ with
  | some out =>
      refine .pure ⟨?_, hs₃ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (hR hk steps 1 (recut 1) hch (hok 1) (hnl 1) (hg 1)).bind
    fun o₃ q₄ ⟨hq₄, hs₄, hn₄⟩ => ?_
  cases o₃ with
  | some out =>
      refine .pure ⟨?_, hs₄ out rfl⟩
      push_cast
      linarith
  | none =>
  have hkf : ∀ a, KeepFailsX V (postInp inp hk r pk) st a (steps a) (recut a)
      (Bank610 V inp hk r pk (steps a)) := fun a => by
    fin_cases a
    · exact hn₃ rfl
    · exact hn₄ rfl
  -- the hypotheses of the probe on the posted input
  obtain ⟨hsp1, hsp2, hsp3⟩ := OracleDenseF5ProbeBridge.v2_spare_hyp hinp hr.v2 hE.same
  have hPH : ProbeHypW C_w j₀ V (postInp inp hk r pk) st extP.ext blk (spareHost r.v2) steps
      recut (fun a => Bank610 V inp hk r pk (steps a)) :=
    { inp_valid := hP
      dense := hdense
      st_valid := st_valid_postInp hk hst
      ext_valid := hE.ext_valid
      free := hE.free
      spare_sub := hsp1
      spare_disj := hsp2
      spare_fit := hsp3
      record := fun a => layoutRecord_post hk (hch.record a)
      div_len := hch.Elen
      recut_ok := hok
      no_lift := hnl
      frag := fun a => OracleDenseFineRootTail.frag2_intactS hinp hdense hB hc hr hst hE.same
        hE.coarse hch a (hok a)
      keep_fails := hkf }
  refine (OracleDenseFinePrelim.specDep_and_leaves (runF5RecutProbe_specW hCw hPH)
    (leaves_probe _ st extP.ext (spareHost r.v2) steps recut)).map
    fun o q₅ ⟨⟨hq₅, hpost⟩, hleaf⟩ => ⟨?_, ?_⟩
  · have hq5 : (q₅ : ℝ) ≤ (5 / 64 : ℝ) * L := hq₅
    push_cast
    linarith
  · cases o with
    | inl out =>
        obtain ⟨D, i₁, i₂, rfl⟩ := hleaf _ rfl
        exact ⟨auditPost_disc_of_post hk hpost, trivial⟩
    | inr res =>
        intro hk'
        exact postedProbe_valid610 hCw0 hinp hr hsite hreg hpk hk hE hch hok hnl hpost

end AuditProbeG

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

section FrontLeaves

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineNeutral (Packets NeutralOutcome runPackets pkPick)
open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PayOutcome)
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610 (stepPackets900 strictPost900)

variable {n K k : ℕ}

/-- **The packet stage returns only discrepancies.** -/
lemma leaves_stepPackets900_done (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    Leaves (fun o : PayOutcome n K k => ∀ out, o = .done out → GraphNoRefund out)
      (stepPackets900 inp r) := by
  classical
  unfold stepPackets900 runPackets
  refine Leaves.map (P := fun o : NeutralOutcome n K k => ∀ out, o = .done out → GraphNoRefund out)
    ((Leaves.triv _).bind fun pcs _ => (Leaves.triv _).map fun vals _ => ?_) fun o ho => ?_
  · split_ifs
    · intro out h
      cases h
      unfold pkPick
      split_ifs <;> trivial
    · intro out h; cases h
    · intro out h; cases h
  · cases o with
    | done out =>
        intro out' h
        cases h
        exact ho out rfl
    | packets r' pk =>
        simp only [strictPost900]
        split_ifs
        · intro out h; cases h
        · intro out h; cases h
    | whole r' f => intro out h; cases h
    | other r' => intro out h; cases h

/-- The arm test returns only discrepancies. -/
lemma armTest_gnr {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
    {out : EnclosedLevelOutcome k} (h : OracleDenseFineNeutralComplete.armTest inp r = some out) :
    GraphNoRefund out := by
  classical
  unfold OracleDenseFineNeutralComplete.armTest at h
  split_ifs at h
  cases h
  trivial

/-- The posting stage returns only discrepancies. -/
lemma leaves_postStage (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) :
    Leaves (fun o => ∀ out, o = .inl out → GraphNoRefund out)
      (OracleDenseFineNeutralPost.postStage inp r pk) := by
  classical
  unfold OracleDenseFineNeutralPost.postStage
  split_ifs
  · refine .pure fun out h => ?_
    cases h
    unfold OracleDenseFineNeutralPost.faceDisc
    split_ifs <;> trivial
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => ?_
    split_ifs
    · intro out h; cases h; trivial
    · intro out h; cases h
  · exact .pure fun out h => by cases h; trivial

end FrontLeaves

section FrontG

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete (armTest armTest_post)
open LeanCubic.UpperBound.OracleDenseFineNeutralStep (PktShape C_w_neutral_step neutral_step_consts)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow HeldOK effScoreOf)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF1Transfer (rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift RecutOK ChildrenOK)
open LeanCubic.UpperBound.OracleDenseF5Probe (SignedRecutWit C_probe xiTol)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost pairSteps)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

theorem passFront610_specG (hCw : C_w_neutral_restore610 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (OracleDenseMasterV4.MasterPostV4 C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) {pk : Packets k r.v2.lay.S.numForeground} (hpk : pk.Valid V inp r)
    (hs900 : StrictPass900 r pk)
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {Rf : RestoreFam n K k}
    (hR : ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (extP : PostedExt n K k),
      PostedExtW j₀ V inp hk r pk st extP →
      Restore610ValidG (1 / 64) C_w j₀ V inp blk hk r pk st (Rf inp r pk st extP))
    {kF5 : F5Cont n K k}
    (hF5 : ∀ (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
      (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ)
      (wit : Fin k → Option (SignedRecutWit k)),
      F5In C_w j₀ V inp blk r pk st steps recut D_tr wit →
      (∀ a i, rch st a i = rch r.v2.st a i) →
      SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out ∧ GraphNoRefund out) (kF5 inp r pk st steps recut D_tr wit)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out ∧ GraphNoRefund out) (passFront610 Rf kF5 rec blk inp r pk) := by
  classical
  obtain ⟨-, hCpost, hCprobe, -, hC4, hCw0⟩ := neutral_step_consts hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hBmax : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K :=
    hBb.trans (OracleDenseH1Recut.pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  unfold passFront610
  refine (OracleDenseFinePrelim.specDep_and_leaves
    (postStageW_spec hCpost hinp hdense blk hr hsite hreg hpk hz.child_M)
    (leaves_postStage inp r pk)).bind fun o q₁ ⟨⟨hq₁, ho⟩, hol⟩ => ?_
  rcases o with out | ⟨st, extP⟩
  · refine .pure ⟨?_, ho, hol out rfl⟩
    push_cast
    linarith
  have hE : PostedExtW j₀ V inp hk r pk st extP := ho hk
  have hloop : ∀ a, LoopI K (st.layout a).child := fun a => hE.loopI hcls a
  refine (OracleDenseMasterV4.childrenOK_graphNoRefund hC4 rec hinp hdense blk hBb hrec
    hE.st_valid (fun a => (hloop a).1) (fun a => (hloop a).2)).bind
    fun Ls q₂ ⟨hq₂, hch, hg⟩ => ?_
  refine (postAuditAndProbe_spec610G hCprobe hinp hdense hBmax hcontig hr hsite hreg hpk ho hch hg
    (by norm_num : (0 : ℝ) ≤ 1 / 64) (fun hk' => hR hk' st extP (ho hk'))).bind
    fun o q₃ ⟨hq₃, ho₃⟩ => ?_
  rcases o with out | pd
  · refine .pure ⟨?_, ho₃⟩
    push_cast
    linarith
  have hpd := ho₃ hk
  have hin : F5In C_w j₀ V inp blk r pk st (pairSteps Ls.1 Ls.2) pd.recut pd.D_tr pd.wit :=
    { hinp := hinp
      hdense := hdense
      hB := hBmax
      hc := hcontig
      hcharge := hcharge
      hlink := hlink
      hr := hr
      hsite := hsite
      hreg := hreg
      hpk := hpk
      hstrict := strictPass_of_900 hinp hr hs900
      hst := hE.st_valid
      hsame := hE.same
      hcoarse := hE.coarse
      hbErr := hE.bErr_eq
      hch := hch
      hok := fun a => (hpd.recut_ok a).1
      hnl := fun a => (hpd.recut_ok a).2
      hlast := hpd.last
      hcover := hpd.cover
      hcover_nb := fun hk' => (ho₃ hk').cover_nb
      hD_nonneg := hpd.D_nonneg
      hD_fit := hpd.D_fit
      hwit := hpd.wit_spec
      hprobe := fun hk' => (ho₃ hk').probe
      hawarded := fun hk' => (ho₃ hk').awarded
      hkeep610 := fun hk' => (ho₃ hk').keep610 }
  have hrch : ∀ a i, rch st a i = rch r.v2.st a i := fun a i => by
    unfold rch
    rw [hE.child_eq a]
  refine (hF5 st _ _ _ _ hin hrch).mono fun out q₄ ⟨hq₄, hpost, hgo⟩ => ⟨?_, hpost, hgo⟩
  have e : (2 * (1 / 64 : ℝ) + 6 / 64) = 8 / 64 := by norm_num
  rw [e] at hq₃
  push_cast
  linarith

end FrontG

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralSettle610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseMasterV4 (GraphNoRefund)

/-! ## Part 9: The complete neutral fine-stock step -/

section Complete

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete (armTest armTest_post)
open LeanCubic.UpperBound.OracleDenseFineNeutralStep (neutral_step_consts fineSite_of_rule)
open LeanCubic.UpperBound.OracleDenseF1Transfer (rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseMasterV4 (MasterPostV4)
open LeanCubic.UpperBound.OracleDenseFinePayExits (nilF)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)

variable {n K k : ℕ}

/-- A witness of the probe, as Section F.5 on the awarded holdings reads it. -/
def cvtWit (w : OracleDenseF5Probe.SignedRecutWit k) : OracleDenseF5Recut.SignedRecutWit k :=
  ⟨w.lay, w.r_other, w.X, w.Y⟩

/-- **The continuation of Section F.5**: Section F.5 on the awarded holdings, with its funded and
unfunded exits (`OracleDenseFineNeutralPayF5.runNeutralPayF5AndUnfunded`). -/
noncomputable def kF5c : F5Cont n K k :=
  fun inp r pk st steps recut D_tr wit =>
    if hk : 1 ≤ k then
      OracleDenseFineNeutralPayF5.runNeutralPayF5AndUnfunded inp hk r pk st steps recut D_tr
        (fun i => (wit i).map cvtWit)
    else .pure (nilF inp)

/-- **The neutral fine-stock step**: the front of `OracleDenseFineNeutralRestore610` with the
restoration and settlement of this module, Section F.5 on the awarded holdings, and the children
run through `recG`. -/
noncomputable def runNeutralFineComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  runNeutralFront610 (restore610 stl610) kF5c (recG rec) blk inp r

/-- The constant of the complete neutral step. -/
noncomputable def C_w_neutral_complete : ℝ :=
  max C_w_neutral_restore610 OracleDenseFineNeutralPayF5.C_w_neutral_pay_f5

lemma C_w_neutral_complete_pos : 0 < C_w_neutral_complete :=
  lt_of_lt_of_le C_w_neutral_restore610_pos (le_max_left _ _)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Section F.5 on the awarded holdings meets the guarantee of the audit within `21/64` of the
level budget, with no refunds on a graph division**, on every `F5In` whose posted children keep the
representatives of the ready hand-off. -/
theorem kF5c_spec (hCw : OracleDenseFineNeutralPayF5.C_w_neutral_pay_f5 ≤ C_w)
    {β : Type} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
    {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {D_tr : Fin k → ℝ} {wit : Fin k → Option (OracleDenseF5Probe.SignedRecutWit k)}
    (hin : F5In C_w j₀ V inp blk r pk st steps recut D_tr wit)
    (hrch : ∀ a i, rch st a i = rch r.v2.st a i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out ∧ GraphNoRefund out) (kF5c inp r pk st steps recut D_tr wit) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hin.hinp.two_le_k
  unfold kF5c
  rw [dite_eq_left hk]
  have hwit : ∀ i, 0 < D_tr i → ∃ w, (wit i).map cvtWit = some w ∧
      w.r_other = rch st w.lay i ∧ inp.reader w.r_other ≠ inp.reader i ∧
      w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧
      w.Y.toSet ⊆ (OracleDenseF5Recut.spareHost r.v2 w.lay).toSet ∧
      Disjoint w.X.toSet w.Y.toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      D_tr i ≤ OracleDenseF5Probe.C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet| := by
    intro i hi
    obtain ⟨w, hw, h1, h2, h3, h4, h5, h6, h7⟩ := hin.hwit i hi
    exact ⟨cvtWit w, by rw [hw]; rfl, h1, h2, h3, h4, h5, h6, h7⟩
  have hs := OracleDenseFineNeutralPayF5.runNeutralPayF5AndUnfunded_spec (hk := hk) hCw hin.hinp
    hin.hdense hin.hB hin.hc hin.hcharge hin.hlink hin.hr hin.hsite hin.hreg hin.hpk hin.hstrict
    hin.hst hin.hsame hin.hcoarse hin.hbErr hin.hch hin.hok hin.hnl hin.hlast hin.hcover
    (hin.hcover_nb hk) hin.hD_nonneg hin.hD_fit hwit (hin.hprobe hk) (hin.hawarded hk)
    (hin.hkeep610 hk) hrch
  exact (OracleDenseFinePrelim.specDep_and_leaves hs
    (leaves_payF5 hin.hinp.elementary hk r pk st steps recut D_tr _)).mono
    fun out q ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩

/-- **The front with the settlement of this module returns an outcome with the guarantee of the
audit within `33/64` of the level budget, with no refunds on a graph division**, for children that
meet `MasterPostV4` and whose every leaf holds no refunds on a graph division. -/
theorem runNeutralFront610_specG (hCw : C_w_neutral_complete ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPostV4 C_w V c blk') (rec blk' c))
    (hlv : ∀ blk' c, Leaves GraphNoRefund (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : FineSiteFact inp (.ready r))
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out ∧ GraphNoRefund out)
      (runNeutralFront610 (restore610 stl610) kF5c rec blk inp r) := by
  classical
  have hCw1 : C_w_neutral_restore610 ≤ C_w := (le_max_left _ _).trans hCw
  have hCw2 : OracleDenseFineNeutralPayF5.C_w_neutral_pay_f5 ≤ C_w := (le_max_right _ _).trans hCw
  obtain ⟨hCfp, -, hCprobe, -, -, hCw0⟩ := neutral_step_consts hCw1
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hBmax : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K :=
    hBb.trans (OracleDenseH1Recut.pow_le_Bmax hb)
  unfold runNeutralFront610
  refine (OracleDenseFinePrelim.specDep_and_leaves (stepPackets900_spec hCfp hinp hdense hr hsite
    hreg blk) (leaves_stepPackets900_done inp r)).bind fun o q₁ ⟨⟨hq₁, hv, hsh⟩, hl⟩ => ?_
  cases o with
  | done out =>
      refine .pure ⟨?_, hv, hl out rfl⟩
      push_cast
      linarith
  | packets r' pk =>
      have e : r' = r := hsh
      subst e
      show SpecDep V _ (match armTest inp r' with
        | some out => RWTree.pure out
        | none => passFront610 (restore610 stl610) kF5c rec blk inp r' pk)
      rcases hat : armTest inp r' with _ | out
      · refine (passFront610_specG hCw1 hinp hdense rec blk hBb hb hcontig hrec hr hsite hreg
          hv.2.2.2.1 hv.2.2.2.2 hz hcls hlink hcharge
          (fun hk st extP hE => restore610_validG hCw1 hinp hdense hBmax hcontig hr hsite hreg
            hv.2.2.2.1 hv.2.2.2.2 hk hE)
          (fun st steps recut D_tr wit hin hrch => kF5c_spec hCw2 hin hrch)).mono
          fun out q₂ ⟨hq₂, hpost⟩ => ⟨?_, hpost⟩
        push_cast
        linarith
      · refine .pure ⟨?_, armTest_post hinp hr blk hat, armTest_gnr hat⟩
        push_cast
        linarith
  | miss r' pk i s =>
      have e : r' = r := hsh
      subst e
      refine (OracleDenseFinePrelim.specDep_and_leaves
        (runMissHandOffComplete_spec900 hCprobe hinp hdense rec blk hBb hb hcontig
          (OracleDenseMasterV4.hrec_masterPost hrec) hr hreg hv.2.2.2 hz hcls hlink hcharge)
        (leaves_missHandOff hinp.elementary rec hlv blk r' pk i s)).mono
        fun out q₂ ⟨⟨hq₂, hpost⟩, hg⟩ => ⟨?_, hpost, hg⟩
      push_cast
      linarith
  | other r' => exact hsh.elim

/-- **The complete neutral fine-stock step returns an outcome with the guarantee of the audit
within `33/64` of the level budget, with no refunds on a graph division**
(`runNeutralFineComplete_spec`), for `C_w ≥ C_w_neutral_complete`, when the children of the level
below meet `MasterPost` and hold no refunds on a graph division. -/
theorem runNeutralFineComplete_spec (hCw : C_w_neutral_complete ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hsp : j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (fun out q => MasterPost C_w V c blk' out q ∧ GraphNoRefund out) (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : RuleSiteFact neutralSites inp r)
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out ∧ GraphNoRefund out) (runNeutralFineComplete rec blk inp r) :=
  runNeutralFront610_specG hCw hinp hdense (recG rec) blk hBb hb hcontig
    (fun blk' c h1 h2 h3 h4 h5 => recG_spec (hrec blk' c h1 h2 h3 h4 h5)) (leaves_recG rec) hr hreg
    (fineSite_of_rule hsite) hz hcls hlink (OracleDenseFineNeutralPass.charge_of hinp hpub hsp)

end Complete

end LeanCubic.UpperBound.OracleDenseFineNeutralSettle610
