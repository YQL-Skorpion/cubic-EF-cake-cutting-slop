import LeanCubic.UpperBound.OracleEncBotFull
import LeanCubic.UpperBound.OracleDenseC2Prelim
import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.OracleLastEnclosed
import LeanCubic.UpperBound.OracleLastOpenPay
import LeanCubic.UpperBound.OracleLastFineCalPay

/-!
# The enclosed last scale: stock, layouts, tables and the calibrated exit

This module is Part 1 of the runner of an enclosed call at the last scale `j = H + 1`
(`OracleDenseTypes.EnclosedLevelInput`, Lemma C.5 at an enclosed entrance, `cubic_cake_cutting.tex`
lines 2150–2213 and 2249–2255). It prepares the stock, builds the two layouts in the reference
buyer's measure, reads their exact tables on the open edges, and packages the calibrated exit of
Section F.5. The decision table of Section F.5 at `E = ∅` is Part 2 (`OracleEncBotAudit`).

## The protocol (`runEncBotLay`)

1. *The stock* (Section C.2). `OracleEncBotFull.runEncStock` prepares the stock with `m = m_H` on
   the working slot. A failed `F`-test is a verified discrepancy.
2. *The reserve* (Section F.2). A reserve share above `τ = N^{-7000}` is a discrepancy with the
   cutoff attainer.
3. *Arms and calibration.* Every incoming class reads both arms of every foreground pair. For fine
   stock with a positive reserve in every row, Lemma C.3 runs on all buyers.
4. *The cases* (`layCase`). Equal stock has no reserve. A reserve on which some row is null, and
   fine stock, keep fixed placements with all arms at the depot. For comparable stock, arm `Q_s`
   of each pair sits at the front that Lemma C.1 chooses for the threshold bits of the pair scores
   in reserve units (`compFront`), and arm `P_s` sits at the private depot.
5. *The cuts* (Section F.2). The reference buyer cuts the base remainder into base grants that give
   every title the same reference value plus its subsidy, each shell `T_a` into `k` consecutive
   grants of `F / k` with the depot's first, and completes each working slot `W_a` into `k` grants
   of `F / k` (`cutTree`).
6. *The layouts* (`layOf`, owner lists `OLay`). In layout `a` every title holds its base grant, its
   grants of `T_a` and `W_a`, and its two home backups. The depot also holds `W_{1-a}`, `T_{1-a}`,
   the anchor host, the two spares, the calibration host, the leftover stock and the arms that
   sit there. The reserve `C_0` is held unspent. `layOf_cover` shows that the pieces and the
   reserve partition the working slot.
7. *The tables.* The audiences read both layouts on the open edges (`OracleDenseProp334.readHold`),
   which gives the exact open tables in `O(k + |active| + k m_H)` queries, since the depot has one
   reader class.

## The calibrated exit (`calibratedOf`)

At the calibrated outcome `D̂_i ≤ C_cal t c_i` of Section F.5, with `D̂_i` the larger row shortfall of
the two layouts:
* *Comparable stock* (`compCallback`, `compCallback_spec`). On the actual table of layout `0` in
  reserve units, `LastScale.private_depot_placement` (the depot readers share the reference's
  class, so the mate error is `0`) chooses an orientation whose losing-bit front incidences have
  forcing loss `η / (2k)`, and `LastScale.raised_payment_total_le` supports an optimal matching with
  slack at them (`comp_cert`). We flip the arms and pay from `C_0` with Lemma A.3
  (`OracleDenseProp334.payLayout`, re-proved at the last scale as `payLast_spec`). The deletion is
  a leaf event at `H + 1` (`OracleEncBotFull.privateDepot_batch_event`) or splits the graph, and a
  failed reading is a measured division on the saved account.
* *A null reserve* (`nullCallback`, `nullCallback_spec`). The matching of layout `0` is exact on
  the null rows. If every row is null, `C_0` completes the slot at the depot; otherwise the account
  on `C_0` is a null division.
* *Equal stock* holds no reserve, so the exit does not arise.

## Main results

* `runEncBotLay_spec`: every run returns a verified `EnclosedLevelOutcome` or a hand-off with
  `EncLayReady.Valid`, within `½ levelWorkBudget C_w K inp.j` queries for `C_w ≥ C_w_enc_lay`.
* `EncLayReady.Valid`: the recorded facts `EncLayReady.Core` (stock, reserve, cuts, exact tables,
  matching, arm readings, calibration), and the calibrated exit within `¼ levelWorkBudget`.
* `EncLayReady.Core.cover`, `wg_mem`, `sg_mem`, `home_mem`, `other_whole`, `arm_mem`,
  `home_special_close`: where the pieces sit, for the audit.

## Where this departs from the prompt and the paper

* *The fine calibrated exit is not covered.* The calibrated clause of `EncLayReady.Valid` excludes
  `st.case = .fine`. With fine stock the late outlier's pair score is not bounded in reserve units,
  so the orientation cannot be chosen on the actual table and flipped at the exit. The paper
  instead transfers each face to the working slot by debit marks, runs the low-window and
  high-window tests of Section A.3, and boosts the nominated edges in the first layout. None of
  this is here; fine stock gets fixed placements and the calibration of Lemma C.3.
* *No Appendix D check.* The old scores `A_mod` of an `EnclosedLevelInput` are exact in each row's
  units, so the old-price error is `b_i = 0` and no private batch needs paying.
* *No per-piece tests.* The tables are read exactly, so the layouts' shortfalls are known exactly,
  and a piece test is not needed for any of the guarantees proved here.
* *No signed witnesses.* The hand-off records the stock and the arm readings, but not the
  equal-reference pairs that the transfer lists of Lemma F.1 would extract from a shortfall.
* *Base targets.* If a balanced base fraction were negative, the reference buyer cuts equal base
  grants instead (`baseTgt`). This keeps the cut well defined; it does not happen on a valid
  entrance.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotLay

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open OracleDenseTypes OracleDenseAuditF5 OracleDenseC2Prelim OracleDenseProp334
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Layouts as owner lists -/

section Owner

variable {k : ℕ}

/-- A layout as a list of pieces, each tagged with the title that holds it. -/
abbrev OLay (k : ℕ) := List (CakeSlot × Fin k)

/-- The pieces of a layout. -/
def OLay.pieces (L : OLay k) : List CakeSlot := L.map Prod.fst

/-- The holding of title `t`: the pieces tagged with `t`, in order. -/
def OLay.hold (L : OLay k) (t : Fin k) : List CakeSlot :=
  (L.filter fun x => decide (x.2 = t)).map Prod.fst

lemma OLay.hold_nil (t : Fin k) : OLay.hold ([] : OLay k) t = [] := rfl

lemma OLay.hold_cons (x : CakeSlot × Fin k) (L : OLay k) (t : Fin k) :
    OLay.hold (x :: L) t = if x.2 = t then x.1 :: OLay.hold L t else OLay.hold L t := by
  unfold OLay.hold
  by_cases h : x.2 = t
  · simp [h]
  · simp [h]

lemma OLay.hold_append (L₁ L₂ : OLay k) (t : Fin k) :
    OLay.hold (L₁ ++ L₂) t = OLay.hold L₁ t ++ OLay.hold L₂ t := by
  unfold OLay.hold
  rw [List.filter_append, List.map_append]

lemma OLay.mem_hold {L : OLay k} {S : CakeSlot} {t : Fin k} (h : (S, t) ∈ L) :
    S ∈ OLay.hold L t := by
  unfold OLay.hold
  exact List.mem_map.mpr ⟨(S, t), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

lemma OLay.mem_of_mem_hold {L : OLay k} {S : CakeSlot} {t : Fin k} (h : S ∈ OLay.hold L t) :
    (S, t) ∈ L := by
  unfold OLay.hold at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨hxL, hxt⟩ := List.mem_filter.mp hx
  have : x.2 = t := by simpa using hxt
  rw [← this]
  exact hxL

lemma OLay.slotListSet_hold_subset (L : OLay k) (t : Fin k) :
    TK.slotListSet (OLay.hold L t) ⊆ TK.slotListSet L.pieces := by
  intro z hz
  simp only [TK.slotListSet, Set.mem_iUnion] at hz ⊢
  obtain ⟨S, hS, hzS⟩ := hz
  exact ⟨S, List.mem_map.mpr ⟨(S, t), OLay.mem_of_mem_hold hS, rfl⟩, hzS⟩

lemma OLay.hold_sublist (L : OLay k) (t : Fin k) : (OLay.hold L t).Sublist L.pieces := by
  unfold OLay.hold OLay.pieces
  exact (List.filter_sublist).map _

lemma OLay.hold_pw {L : OLay k} (h : OracleDenseAuditF5.PwDisj L.pieces) (t : Fin k) :
    OracleDenseAuditF5.PwDisj (OLay.hold L t) :=
  h.sublist (OLay.hold_sublist L t)

/-- Two entries of a pairwise disjoint layout with different titles are disjoint. -/
lemma OLay.disj_of_mem {L : OLay k} (h : OracleDenseAuditF5.PwDisj L.pieces)
    {x y : CakeSlot × Fin k} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    Disjoint x.1.toSet y.1.toSet := by
  have h' : L.Pairwise fun a b => Disjoint a.1.toSet b.1.toSet := by
    have := h
    unfold OracleDenseAuditF5.PwDisj OLay.pieces at this
    exact (List.pairwise_map (R := fun S T : CakeSlot => Disjoint S.toSet T.toSet)
      (f := Prod.fst)).mp this
  have : Std.Symm (fun a b : CakeSlot × Fin k => Disjoint a.1.toSet b.1.toSet) :=
    ⟨fun _ _ hab => hab.symm⟩
  exact h'.forall hx hy hne

lemma OLay.hold_disj {L : OLay k} (h : OracleDenseAuditF5.PwDisj L.pieces) {t t' : Fin k}
    (hne : t ≠ t') :
    Disjoint (TK.slotListSet (OLay.hold L t)) (TK.slotListSet (OLay.hold L t')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  simp only [TK.slotListSet, Set.mem_iUnion] at hz hz'
  obtain ⟨S, hS, hzS⟩ := hz
  obtain ⟨S', hS', hzS'⟩ := hz'
  have hd := OLay.disj_of_mem h (OLay.mem_of_mem_hold hS) (OLay.mem_of_mem_hold hS')
    (fun he => hne (Prod.mk.inj he).2)
  exact Set.disjoint_left.mp hd hzS hzS'

lemma OLay.iUnion_hold (L : OLay k) :
    (⋃ t, TK.slotListSet (OLay.hold L t)) = TK.slotListSet L.pieces := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun t => OLay.slotListSet_hold_subset L t
  · intro z hz
    simp only [TK.slotListSet, Set.mem_iUnion] at hz
    obtain ⟨S, hS, hzS⟩ := hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
    refine Set.mem_iUnion.mpr ⟨x.2, ?_⟩
    simp only [TK.slotListSet, Set.mem_iUnion]
    exact ⟨x.1, OLay.mem_hold hx, hzS⟩

/-- **A layout covers its slot.** If the pieces together with the rest are pairwise disjoint and
cover `W`, the holdings and the rest form a `SlotCover` of `W`. -/
theorem OLay.slotCover {W : CakeSlot} {L : OLay k} {rest : List CakeSlot}
    (hpw : OracleDenseAuditF5.PwDisj (L.pieces ++ rest))
    (hcov : TK.slotListSet (L.pieces ++ rest) = W.toSet) :
    SlotCover W (OLay.hold L) rest := by
  obtain ⟨h1, h2, h3⟩ := OracleDenseAuditF5.pwDisj_append_iff.mp hpw
  refine ⟨fun t => OLay.hold_pw h1 t, h2, fun t t' hne => OLay.hold_disj h1 hne,
    fun t => h3.mono_left (OLay.slotListSet_hold_subset L t), ?_⟩
  rw [OLay.iUnion_hold, ← hcov, TK.slotListSet_append]

/-- The read cost of a layout is a sum over its entries. -/
lemma OLay.sum_hold_length_mul (L : OLay k) (f : Fin k → ℕ) :
    ∑ t, (OLay.hold L t).length * f t = (L.map fun x => f x.2).sum := by
  induction L with
  | nil => simp [OLay.hold_nil]
  | cons x L ih =>
      simp only [OLay.hold_cons, List.map_cons, List.sum_cons]
      rw [← ih]
      have : ∀ t, (if x.2 = t then x.1 :: OLay.hold L t else OLay.hold L t).length * f t =
          (if x.2 = t then f t else 0) + (OLay.hold L t).length * f t := by
        intro t
        split_ifs
        · simp only [List.length_cons]; ring
        · ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The value of a holding is the sum of the values of its pieces. -/
lemma OLay.val_hold (v : CakeValuation) {L : OLay k} (h : OracleDenseAuditF5.PwDisj L.pieces)
    (t : Fin k) :
    v.val (TK.slotListSet (OLay.hold L t)) =
      (L.map fun x => if x.2 = t then v.val x.1.toSet else 0).sum := by
  rw [TK.val_slotListSet_eq_sum v _ (OLay.hold_pw h t)]
  clear h
  induction L with
  | nil => simp [OLay.hold_nil]
  | cons x L ih =>
      rw [OLay.hold_cons]
      by_cases hx : x.2 = t
      · simp [hx, ih]
      · simp [hx, ih]

end Owner

/-! ## Part 2: Paying a certified batch on a layout at the last scale

`OracleDenseProp334.payLayout_spec` proves the guarantees of a layout payment at a dense level.
Only three numerical facts there use the level: the reading tolerance is positive, the guard
margin is at most `13`, and a failed reading is a measured gap. All three hold at `j = H + 1`. -/

section PayLast

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- At the last scale the continuation tolerance is `ε_g = 10 N^{-36}`. -/
lemma u_cont_last (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    u_cont_tol TK.T_trial K k inp.j = 10 * ypow k 36 := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold u_cont_tol
  rw [eps_g_eq hk, hj]
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  rw [hH, show H_levels K + 2 - (H_levels K + 1) = 1 by omega]
  simp

/-- The division tolerance per buyer at the last scale is at least `N^{-22}`. -/
lemma a_tol_last (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
  have h := OracleEncBotStep2.a_tol_div_ge hinp hj
  have e : OracleEncBotStep2.xp k ^ 22 = ypow k 22 := by
    unfold OracleEncBotStep2.xp; rw [ypow_def]
  rwa [e] at h

/-- The reading tolerance of a layout payment at the last scale is at least `N^{-83}`. -/
lemma payTol_ge_last (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    ypow k 83 ≤ payTol K k inp.j := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  refine le_min ?_ ?_
  · rw [u_cont_last hinp hj]
    have h1 := ypow_anti hk (show 36 ≤ 83 by norm_num)
    have h0 := (ypow_pos hk 36).le
    linarith
  · exact (ypow_anti hk (show 22 ≤ 83 by norm_num)).trans (a_tol_last hinp hj)

lemma payTol_pos_last (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    0 < payTol K k inp.j := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  exact lt_of_lt_of_le (ypow_pos hk 83) (payTol_ge_last hinp hj)

/-- The guard margin `γ_{H+1}` is at most `13`. -/
lemma gamma_le_13_last {j : ℕ} (hj : j = GlobalComplexity.levelsH K + 1) :
    gamma_margin K j ≤ 13 := by
  unfold gamma_margin
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
  have : (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos]
    have : j ≤ H_levels K + 2 := by omega
    exact_mod_cast this
  linarith

/-- A failed reading of a layout payment at the last scale is a measured gap. -/
lemma lay_gap_last (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {h run bank : ℝ} (hh : ypow k 2000 ≤ h) (hbank : 0 < bank) (hrun : ypow k 40 * bank ≤ run) :
    gGap k ≤ ypow k 84 *
      paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) / 2 := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hτ := payTol_ge_last hinp hj
  have hτ1 := payTol_le_one hinp
  have hb : ypow k 2000 / 40 ≤ paymentRefTailFrac h run bank := by
    unfold paymentRefTailFrac
    have h1 := ypow_le_one hk 2000
    have h40 := ypow_anti hk (show 40 ≤ 2000 by norm_num)
    have hr : ypow k 40 ≤ run / bank := by rw [le_div_iff₀ hbank]; linarith
    have h40p := ypow_pos hk 40
    refine le_min (le_min (by linarith) (by linarith)) (by linarith)
  have hmin : ypow k 83 ≤ min (payTol K k inp.j) 1 := le_min hτ (by linarith [ypow_le_one hk 83])
  have hb0 : 0 ≤ ypow k 2000 / 40 := by have := (ypow_pos hk 2000).le; positivity
  have he : ypow k 2083 / 400 ≤ paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) := by
    unfold paymentReadTol
    rw [ypow_add' k (rfl : 83 + 2000 = 2083)]
    have h83 := (ypow_pos hk 83).le
    have := mul_le_mul hmin hb hb0 (le_trans h83 hmin)
    linarith
  unfold gGap
  rw [ypow_add' k (show 2167 + 16833 = 19000 by norm_num),
    ypow_add' k (show 84 + 2083 = 2167 by norm_num)]
  have h1 : ypow k 16833 ≤ 1 / 1000 := by
    have := ypow_anti hk (show 1 ≤ 16833 by norm_num)
    linarith [ypow_one_le hk]
  have h84 := (ypow_pos hk 84).le
  have h2 := (ypow_pos hk 2083).le
  have h16 := (ypow_pos hk 16833).le
  have e1 : ypow k 84 * ypow k 2083 * ypow k 16833 ≤ ypow k 84 * ypow k 2083 * (1 / 1000) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg h84 h2)
  have e2 : ypow k 84 * (ypow k 2083 / 400) ≤ ypow k 84 * paymentReadTol (payTol K k inp.j)
      (paymentRefTailFrac h run bank) := mul_le_mul_of_nonneg_left he h84
  nlinarith

/-- **The layout payment meets the outcome guarantees at the last scale** (Lemma A.3 on the pool,
as in `OracleDenseProp334.payLayout_spec`). -/
theorem payLast_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) {L : PayLayout k} {pl : LPlan k}
    (hL : L.Valid V inp) (hsc : ScOK V inp L pl) (hcert : LCert inp L.bankVal pl) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (payCost inp L) (payLayout inp L pl) := by
  classical
  have hk : 1 ≤ k := L.hk
  have hjH : inp.j ≤ H_levels K + 1 := hinp.j_le
  set A : Fin k → Fin k → ℝ := fun a l => inp.score V L.hold a l with hA_def
  set τ' := payTol K k inp.j with hτ'
  have hbank_pos : ∀ a, 0 < L.bankVal a := bank_pos_of hL
  have hbank : ∀ a, L.bankVal a = (V (inp.reader a)).val (TK.slotListSet (L.run :: L.others)) :=
    hL.bank
  have hrun_pos : 0 < L.runRef := by
    have := hbank_pos inp.r_ref
    have h40 := ypow_pos hk 40
    have := hL.run_frac
    nlinarith
  have hMG : inp.G.IsPerfectMatching pl.M := fun a => hcert.G'_sub (hcert.matching a)
  have hbv : ∀ a l, (a, l) ∈ inp.G.edges → A a l / L.bankVal a = pl.sc a l / L.bankVal a := by
    intro a l hal; rw [hsc a l hal]
  have hsupp : inp.G.IsSupportingSubsidy (fun a l => A a l / L.bankVal a) pl.M pl.p := by
    refine ⟨hcert.supp.1, fun a l hal => ?_⟩
    have := hcert.supp.2 a l hal
    simp only at this ⊢
    rw [hbv a l hal, hbv a (pl.M a) (hMG a)]
    exact this
  have hslack : ∀ a l, (a, l) ∈ inp.G.edges \ pl.G'.edges →
      pl.h ≤ BipOpenGraph.supportSlack (fun a' l' => A a' l' / L.bankVal a') pl.M pl.p a l := by
    intro a l hal
    have := hcert.slack a l hal
    unfold BipOpenGraph.supportSlack at this ⊢
    beta_reduce at this ⊢
    rw [hbv a l (Finset.mem_sdiff.mp hal).1, hbv a (pl.M a) (hMG a)]
    exact this
  have hh_pos : 0 < pl.h := lt_of_lt_of_le (ypow_pos hk 2000) hcert.h_floor
  have hτ_pos : 0 < τ' := payTol_pos_last hinp hj
  obtain ⟨-, -, hspec⟩ := TK.payClosedComparisonsSlot_spec V L.hk (Fintype.card_fin k) inp.reader
    inp.r_ref L.run L.others hL.pool_pw L.bankVal L.runRef hbank hbank_pos hL.runRef hrun_pos
    inp.G A pl.M pl.p (inp.G.edges \ pl.G'.edges) pl.titleEquiv hMG hsupp hcert.p_sum
    Finset.sdiff_subset hslack hh_pos hτ_pos
  have hbudget : 1 + (L.others.length + 1) + 3 * k + 2 * k * (L.others.length + 1) +
      ∑ l, ((inp.G.readers l).image inp.reader).card ≤ payCost inp L := by
    have h2 := sum_image_readers_le inp (G := inp.G) subset_rfl
    unfold payCost
    omega
  unfold payLayout
  refine (hspec.mono_budget hbudget).map fun out hout => ?_
  cases out with
  | verified grants tail ogv tv =>
    obtain ⟨hv1, hv2, hv3, hv4, hv5, -, hv7, hv8, hv9, hv10⟩ := hout
    have hfin : SlotCover inp.W_slot (fun l => L.hold l ++ grants l) [tail] :=
      SlotCover.payOut hL.cover hv1 hv3 hv4 hv5
    have hscore : ∀ a b, inp.score V (fun l => L.hold l ++ grants l) a b =
        A a b + inp.mval V a (TK.slotListSet (grants b)) := by
      intro a b
      have hd := (pwDisj_append_iff.mp (hfin.grants_pw b)).2.2
      simp only [hA_def, EnclosedLevelInput.score]
      rw [mval_append a hd]; ring
    have hlead : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ pl.G'.edges →
        30 * inp.mval V a tail.toSet <
          inp.score V (fun l => L.hold l ++ grants l) a (pl.M a) -
            inp.score V (fun l => L.hold l ++ grants l) a b := by
      intro a b hab hnot
      have e1 := hv10 a b (Finset.mem_sdiff.mpr ⟨hab, hnot⟩)
      rw [hscore, hscore]
      simp only [hA_def, EnclosedLevelInput.mval] at e1 ⊢
      linarith
    have hshort : ∀ a l, (a, l) ∈ inp.G.edges →
        inp.score V (fun l => L.hold l ++ grants l) a l -
          inp.score V (fun l => L.hold l ++ grants l) a (pl.M a) ≤
          τ' * inp.mval V a tail.toSet := by
      intro a l hal
      have e1 := hv9 a l hal
      rw [hscore, hscore]
      simp only [hA_def, EnclosedLevelInput.mval] at e1 ⊢
      linarith
    have hγ := gamma_le_13_last (K := K) hj
    have htpos : ∀ a, 0 < inp.mval V a tail.toSet := hv8
    dsimp only
    by_cases helem : pl.G'.IsElementary
    · rw [ite_eq_left helem]
      obtain ⟨j', hj', hev⟩ := Or.resolve_right hcert.progress (not_not.mpr helem)
      refine ⟨hfin, hv8, hcert.G'_sub, hcert.fewer, hcert.matching, ?_, ?_, ?_,
        continued_charge_of_event hCw hj' hcert.G'_sub hev⟩
      · intro a b hab
        show pl.sc a b + ogv a b = _
        rw [hscore, hsc a b (hcert.G'_sub hab), hv7 a b (hcert.G'_sub hab)]
        rfl
      · intro a
        have hM := hcert.matching a
        have hne : (pl.G'.neighbors a).Nonempty := ⟨pl.M a, pl.G'.mem_neighbors.mpr hM⟩
        unfold BipOpenGraph.rowShortfall
        rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ fun l hl => ?_
        have hl' := pl.G'.mem_neighbors.mp hl
        have e1 := hshort a l (hcert.G'_sub hl')
        beta_reduce
        rw [hsc a l (hcert.G'_sub hl'), hsc a (pl.M a) (hcert.G'_sub hM),
          hv7 a l (hcert.G'_sub hl'), hv7 a (pl.M a) (hcert.G'_sub hM)]
        rw [hscore, hscore] at e1
        have e2 : τ' * inp.mval V a tail.toSet ≤
            u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right (payTol_le_u K k inp.j) (htpos a).le
        simp only [hA_def, EnclosedLevelInput.mval] at e1 e2 ⊢
        linarith
      · intro a b hab hnot
        have e1 := hlead a b hab hnot
        have e2 : gamma_margin K inp.j * inp.mval V a tail.toSet ≤ 30 * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right (by linarith) (htpos a).le
        linarith
    · rw [ite_eq_right helem]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, hcert.G'_sub, hcert.matching, ?_, ?_⟩, ?_, helem⟩
      · simpa [tailEntry] using hfin
      · intro e he l
        simp only [List.mem_singleton] at he
        subst he; simp [tailEntry]
      · intro e he
        simp only [List.mem_singleton] at he
        subst he; rw [tailEntry_residual]; exact floor_le_one hk
      · intro e he
        simp only [List.mem_singleton] at he
        subst he; simp [tailEntry]
      · rw [refundTitles_tail]; simp
      · intro a b hab hnot
        refine ⟨pl.M a, hcert.matching a, ?_⟩
        have hset : TK.wslotSet [tailEntry (k := k) tail] = tail.toSet := by
          simp [TK.wslotSet, tailEntry]
        rw [hset]
        have e1 := hlead a b hab hnot
        have e2 : gamma_margin K inp.j * inp.mval V a tail.toSet ≤ 30 * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right (by linarith) (htpos a).le
        linarith
      · intro a
        have hM := hcert.matching a
        have hne : (pl.G'.neighbors a).Nonempty := ⟨pl.M a, pl.G'.mem_neighbors.mpr hM⟩
        have hev : (⟨fun l => L.hold l ++ grants l, [tailEntry tail], pl.G', pl.M⟩ :
            EnclosedAccount k).effVal V inp a = inp.mval V a tail.toSet := by
          simp only [EnclosedAccount.effVal, effVal_tail]; rfl
        rw [hev]
        unfold BipOpenGraph.rowShortfall
        rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ fun l hl => ?_
        have hl' := pl.G'.mem_neighbors.mp hl
        have e1 := hshort a l (hcert.G'_sub hl')
        have e2 : τ' * inp.mval V a tail.toSet ≤
            a_tol TK.A_trial k inp.j / k * inp.mval V a tail.toSet :=
          mul_le_mul_of_nonneg_right (payTol_le_a K k inp.j) (htpos a).le
        simp only [EnclosedAccount.effScore, refundVal_tail, add_zero]
        linarith
      · intro a
        simp only [EnclosedAccount.effVal, effVal_tail]
        exact htpos a
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hout
    have hacct := hL.acct_valid
    set E₁ := L.acct.E with hE₁
    have hE₁set : TK.wslotSet E₁ = TK.slotListSet (L.run :: L.others) := hL.pool_set.symm
    have hpwE : (E₁.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet :=
      hacct.cover.rest_pw
    have hsub : TK.slotListSet piece ⊆ TK.wslotSet E₁ := by rw [hE₁set]; exact hd2
    have hva : 0 < (V (inp.reader i₁)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₁; rw [hbank] at this; rw [hE₁set]; exact this
    have hvb : 0 < (V (inp.reader i₂)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₂; rw [hbank] at this; rw [hE₁set]; exact this
    have hw : (0 : ℝ) < (N_prec k)⁻¹ ^ TK.c_r_trial := floor_pos hk
    obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, -, -, f11⟩ := TK.wslot_lemma_F2_full_bank piece hw
      hpwE hsub (fun e he => hacct.residual_floor e he)
      (fun e he => residual_le_one (hacct.refund_nonneg e he))
      (fun e he l => hacct.refund_nonneg e he l) (V (inp.reader i₁)) (V (inp.reader i₂)) hva hvb
    have hm : (pv i₁ / L.bankVal i₁ + pv i₂ / L.bankVal i₂) / 2 =
        ((V (inp.reader i₁)).val (TK.slotListSet piece) /
            (V (inp.reader i₁)).val (TK.wslotSet E₁) +
          (V (inp.reader i₂)).val (TK.slotListSet piece) /
            (V (inp.reader i₂)).val (TK.wslotSet E₁)) / 2 := by
      rw [hd3, hd3, hbank, hbank, ← hE₁set]
    simp only [EnclosedLevelOutcome.Sem]
    rw [hm]
    refine ⟨valid_of_chart hacct f1 f2 f3 f4 f5 (fun e he => (f7 e he).1) f8, ?_, ?_⟩
    · intro a
      simp only [EnclosedAccount.effVal, f3]
      exact hL.acct_pos a
    · rw [gGap_eq]
      unfold EnclosedAccount.effMean EnclosedAccount.effVal
      refine le_trans ?_ f11
      have hgap := lay_gap_last hinp hj hcert.h_floor (hbank_pos inp.r_ref) hL.run_frac
      have hq : |pv i₂ / L.bankVal i₂ - pv i₁ / L.bankVal i₁| =
          |(V (inp.reader i₁)).val (TK.slotListSet piece) /
              (V (inp.reader i₁)).val (TK.wslotSet E₁) -
            (V (inp.reader i₂)).val (TK.slotListSet piece) /
              (V (inp.reader i₂)).val (TK.wslotSet E₁)| := by
        rw [abs_sub_comm, hd3, hd3, hbank, hbank, ← hE₁set]
      rw [hq] at hd4
      rw [floor_eq]
      have h84 := (ypow_pos hk 84).le
      have := mul_le_mul_of_nonneg_left hd4 h84
      linarith

end PayLast

/-! ## Part 3: The certificate of the comparable-stock calibrated exit

At the calibrated exit the layout's actual table, in units of the reserve `C`, is close to an
exact favorite. Lemma C.1 with the common private depot (`LastScale.private_depot_placement`)
chooses an orientation of the foreground pairs on that actual table whose losing-bit front
incidences have forcing loss `η / (2k)`. Raising them supports an optimal matching with slack at
these incidences (`LastScale.raised_payment_total_le`), and the subsidies fit in `C`. The deletion
is a leaf event (`OracleEncBotFull.privateDepot_batch_event`) or splits the graph. -/

section CompCert

variable {k : ℕ}

/-- Row shortfalls scale with positive row units. -/
lemma rowShortfall_div {G : BipOpenGraph (Fin k) (Fin k)} (A : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) (i : Fin k) :
    G.rowShortfall (fun a l => A a l / c a) M i = G.rowShortfall A M i / c i := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · apply le_antisymm
    · refine Finset.sup'_le hne _ fun l hl => ?_
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (fun l => A i l - A i (M i)) hl) (hc i).le
    · rw [div_le_iff₀ (hc i)]
      refine Finset.sup'_le hne _ fun l hl => ?_
      have h1 := Finset.le_sup' (fun l => A i l / c i - A i (M i) / c i) hl
      have e : A i l - A i (M i) = (A i l / c i - A i (M i) / c i) * c i := by
        rw [div_sub_div_same, div_mul_cancel₀ _ (hc i).ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 (hc i).le
  · simp

/-- With every orientation bit off, the pair table is its base. -/
lemma pairTable_false {m : ℕ} (base : Fin k → Fin k → ℝ) (z : Fin m → Fin k → ℝ)
    (s₁ s₂ : Fin m → Fin k) : pairTable base z s₁ s₂ (fun _ => false) = base := by
  funext i l
  simp [pairTable]

open Classical in
/-- Threshold of pair `s`: a midpoint of a widest gap of its scores (Section F.4). -/
noncomputable def thr {m : ℕ} (z : Fin m → Fin k → ℝ) (g : ℝ) (s : Fin m) : ℝ :=
  if h : ∃ y : ℝ, (∃ i₀ i₁ : Fin k, decide (y < z s i₀) ≠ decide (y < z s i₁)) ∧
      ∀ i, g / (2 * (k : ℝ)) ≤ |z s i - y| then h.choose else 0

lemma thr_spec {m : ℕ} {z : Fin m → Fin k → ℝ} {g : ℝ} (hg : 0 < g) (s : Fin m)
    (hR : ∃ i₁ i₂ : Fin k, g ≤ z s i₂ - z s i₁) :
    (∃ i₀ i₁ : Fin k, LastScale.thresholdBits z (thr z g) s i₀ ≠
        LastScale.thresholdBits z (thr z g) s i₁) ∧
      ∀ i, g / (2 * (k : ℝ)) ≤ |z s i - thr z g s| := by
  have hex := exists_widest_gap_midpoint (Buyer := Fin k) (z := z s) hg (k := k)
    (Fintype.card_fin k).le hR
  have hts : thr z g s = hex.choose := by
    unfold thr
    rw [dite_eq_left hex]
  simp only [LastScale.thresholdBits, hts]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2⟩

/-- The fronts of the comparable pairs: Lemma C.1 on the threshold bits of the pair scores. -/
noncomputable def compFront [Nonempty (Fin k)] (G : BipOpenGraph (Fin k) (Fin k)) {m : ℕ}
    (z : Fin m → Fin k → ℝ) (g : ℝ) : Fin m → Fin k :=
  chooseFronts G (LastScale.thresholdBits z (thr z g))

variable {n K : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The comparable-stock calibrated certificate.** Let `base` be the table, in units of the
positive reserve values `c`, of everything but the arms, and let pair `s` hold its arm `Q_s` at
its front and `P_s` at the depot. Suppose the pair scores `z = P - Q` are class-constant, have
range at least `η` and size at most `q`, and the fixed orientation leaves the matching `M₀` with
row shortfall at most `ε`. If the subsidies fit (`hnum`) and the slack clears the floor
(`hfloor`), some orientation `e` and a certified payment plan exist on the oriented table. -/
theorem comp_cert [Nonempty (Fin k)] (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) {nf : ℕ}
    (hnf : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ nf)
    (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) (base : Fin k → Fin k → ℝ) (P Q : Fin nf → Fin k → ℝ)
    (hcls : ∀ a b, inp.cls a = inp.cls b → ∀ s, P s a - Q s a = P s b - Q s b)
    {η q ε : ℝ} (hη : 0 < η)
    (hRange : ∀ s, ∃ i₁ i₂ : Fin k, η ≤ (P s i₂ - Q s i₂) - (P s i₁ - Q s i₁))
    (hzq : ∀ s i, |P s i - Q s i| ≤ q)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀)
    (hshort : ∀ i, inp.G.rowShortfall (physPairTable base P Q
        (compFront inp.G (fun s i => P s i - Q s i) η) (fun _ => inp.depot) (fun _ => false))
        M₀ i ≤ ε)
    (hnum : (k : ℝ) * ((k : ℝ) * (ε + 2 * nf * q) + η / (2 * k)) ≤ 1 / 4)
    (hfloor : ypow k 2000 ≤ η / (2 * k) / k) :
    ∃ (e : Fin nf → Bool) (pl : LPlan k),
      (∀ a l, pl.sc a l = c a * physPairTable base P Q
        (compFront inp.G (fun s i => P s i - Q s i) η) (fun _ => inp.depot) e a l) ∧
      LCert inp c pl := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set z : Fin nf → Fin k → ℝ := fun s i => P s i - Q s i with hz
  set y := thr z η with hy
  set front := compFront inp.G z η with hfront
  set T0 := physPairTable base P Q front (fun _ => inp.depot) (fun _ => false) with hT0
  have hM : inp.G.perfectMatchings.Nonempty :=
    ⟨M₀, BipOpenGraph.mem_perfectMatchings.mpr hM₀⟩
  set α := η / (2 * (k : ℝ)) with hα
  have hαpos : 0 < α := by rw [hα]; positivity
  have hthr : ∀ s, _ := fun s => thr_spec (z := z) hη s (hRange s)
  -- Lemma C.1 with the common private depot.
  obtain ⟨e, M, hMm, hopt, hdel, hcount⟩ := LastScale.private_depot_placement inp.G hM T0 z y
    (fun s => z s inp.r_ref) inp.depot (α := α) (a := 0)
    (fun s i => (hthr s).2 i)
    (fun s u hu => by
      have hcu : inp.cls u = inp.cls inp.r_ref :=
        (hinp.depot_private hj₀).1 u (BipOpenGraph.mem_readers.mp hu)
      rw [show z s u = z s inp.r_ref from hcls u inp.r_ref hcu s, sub_self, abs_zero])
    hαpos (fun s => (hthr s).1)
  rw [show chooseFronts inp.G (LastScale.thresholdBits z y) = front from rfl] at hdel hcount hopt
  set D := deletedFrontEdges inp.G (LastScale.thresholdBits z y) front (fun s => !e s) with hD
  set Te := pairTable T0 z front (fun _ => inp.depot) e with hTe
  have hTe' : Te = physPairTable base P Q front (fun _ => inp.depot) e := by
    rw [hTe, hT0]
    exact (physPairTable_eq_pairTable base P Q front _ e).symm
  have hDG : D ⊆ inp.G.edges := by
    intro x hx; rw [hD, deletedFrontEdges] at hx; exact (Finset.mem_filter.mp hx).1
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast hM Te α i l := by
    intro i l hil
    have := (hdel (i, l) hil).1
    rwa [sub_zero] at this
  -- The shortfall of `M₀` on the oriented table.
  have hS : ∑ i, inp.G.rowShortfall Te M₀ i ≤ (k : ℝ) * (ε + 2 * nf * q) := by
    have hrow : ∀ i, inp.G.rowShortfall Te M₀ i ≤ ε + 2 * nf * q := by
      intro i
      have hpert : ∀ l, |Te i l - T0 i l| ≤ ∑ s, |z s i| := by
        intro l
        have h := LastScale.abs_pairTable_sub_le T0 z front (fun _ => inp.depot) e
          (fun _ => false) i l
        rwa [pairTable_false] at h
      have hsum : ∑ s, |z s i| ≤ nf * q := by
        calc ∑ s, |z s i| ≤ ∑ _s : Fin nf, q := Finset.sum_le_sum fun s _ => hzq s i
          _ = nf * q := by simp
      have h1 := LastScale.rowShortfall_le_of_perturb (G := inp.G) (M := M₀) hpert
      have h2 := hshort i
      linarith
    calc ∑ i, inp.G.rowShortfall Te M₀ i ≤ ∑ _i : Fin k, (ε + 2 * nf * q) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (k : ℝ) * (ε + 2 * nf * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Raised subsidies (Section F.5 with `E = ∅`).
  obtain ⟨M', hM'm, hopt', hsupp', hslack', hsum'⟩ := LastScale.raised_payment_total_le inp.G hM Te
    (Fintype.card_fin k) hDG hαpos hloss (BipOpenGraph.mem_perfectMatchings.mpr hM₀) hS
  set p := inp.G.minSubsidy (raisedTable Te D α) M' with hp
  set G' := inp.G.filterEdges (fun x => x ∉ D) with hG'
  have hG'sub : G'.edges ⊆ inp.G.edges := Finset.filter_subset _ _
  have hDG' : ∀ x ∈ D, x ∉ G'.edges := by
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2 hx
  have hsc : (fun a l => c a * Te a l / c a) = Te := by
    funext a l
    rw [mul_comm, mul_div_assoc, div_self (hc a).ne', mul_one]
  have hDne : D.Nonempty := by
    rcases hcount with hcard | hdiv
    · have h1 := OracleEncBotFull.one_le_mH (hk.trans hinp.k_le)
      unfold OracleEncBotFull.mH at h1
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le h1 (hnf.trans hcard)
    · by_contra hD0
      rw [Finset.not_nonempty_iff_eq_empty] at hD0
      apply hdiv.not_connected
      have hGeq : (inp.G.filterEdges fun x => x ∉ D) = inp.G := by
        cases hG : inp.G with
        | mk edges =>
          simp only [BipOpenGraph.filterEdges, hD0, Finset.notMem_empty, not_false_eq_true,
            Finset.filter_true_of_mem, implies_true]
      rw [hG', hGeq]
      exact hinp.elementary.1
  have hM'G' : G'.IsPerfectMatching M' := by
    intro a
    refine Finset.mem_filter.mpr ⟨(BipOpenGraph.mem_perfectMatchings.mp hM'm) a, fun hin => ?_⟩
    exact BipOpenGraph.max_matching_not_hasForcingLoss hM hM'm hopt' hαpos a (hloss a (M' a) hin)
  refine ⟨e, ⟨G', M', p, α / k, Equiv.refl _, fun a l => c a * Te a l⟩, fun a l => by rw [hTe'],
    ⟨hG'sub, ?_, hM'G', ?_, ?_, ?_, hfloor, ?_⟩⟩
  · -- fewer edges
    obtain ⟨x, hx⟩ := hDne
    exact Finset.card_lt_card ⟨hG'sub, fun hsub => hDG' x hx (hsub (hDG hx))⟩
  · show inp.G.IsSupportingSubsidy (fun a l => c a * Te a l / c a) M' p
    rw [hsc]; exact hsupp'
  · show ∑ l, p l ≤ 1 / 4
    have h1 : (k : ℝ) * ((∑ i, inp.G.rowShortfall Te M₀ i) + α) ≤
        (k : ℝ) * ((k : ℝ) * (ε + 2 * nf * q) + α) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    linarith
  · intro a l hal
    show α / k ≤ BipOpenGraph.supportSlack (fun a l => c a * Te a l / c a) M' p a l
    rw [hsc]
    obtain ⟨halG, halG'⟩ := Finset.mem_sdiff.mp hal
    have hD' : (a, l) ∈ D := by
      by_contra hn
      exact halG' (Finset.mem_filter.mpr ⟨halG, hn⟩)
    exact hslack' a l hD'
  · rcases hcount with hcard | hdiv
    · left
      refine ⟨GlobalComplexity.levelsH K + 1, hj.ge, ?_⟩
      exact OracleEncBotFull.privateDepot_batch_event TK.c_sp_trial hj hpub
        (z := z) (fun a b hab s => hcls a b hab s) M hDG
        (fun x hx => ⟨(hdel x hx).2.1, (hdel x hx).2.2⟩) (hnf.trans hcard) hDG'
    · right
      intro hel
      exact hdiv.not_connected hel.1

end CompCert

/-! ## Part 4: The two layouts of the working slot

In layout `a` every title `t` holds its base grant, its grant of the shell `T_a`, its grant of the
working slot `W_a`, and its two home backups. The depot also holds the whole slots `W_{1-a}`,
`T_{1-a}`, the anchor host, the two spares, the calibration host and the leftover stock. Arm `P_s`
of pair `s` is held at the depot, and arm `Q_s` at its site (its front for comparable stock, the
depot otherwise). The reserve `C_0` is held unspent. -/

section Layouts

variable {k : ℕ}

lemma slotListSet_map_fin (g : Fin k → CakeSlot) :
    TK.slotListSet ((List.finRange k).map g) = ⋃ t, (g t).toSet := by
  ext z
  simp [TK.slotListSet]

lemma pw_map_fin {g : Fin k → CakeSlot}
    (h : Pairwise fun t t' : Fin k => Disjoint (g t).toSet (g t').toSet) :
    PwDisj ((List.finRange k).map g) := by
  unfold PwDisj
  rw [List.pairwise_map]
  exact (List.nodup_finRange k).imp fun hne => h hne

lemma pieces_map_fin (g : Fin k → CakeSlot) :
    OLay.pieces ((List.finRange k).map fun t => (g t, t)) = (List.finRange k).map g := by
  simp [OLay.pieces, List.map_map, Function.comp_def]

lemma pieces_append (L₁ L₂ : OLay k) : (L₁ ++ L₂).pieces = L₁.pieces ++ L₂.pieces := by
  simp [OLay.pieces]

variable {P : StockParams (Fin k) (Fin k)}

/-- The whole special slots parked at the depot in layout `a`. -/
def parkIdx (k nf : ℕ) (a : Fin 2) : List (AIdx k nf) :=
  [.sp (wO a), .sp (tO a), .sp 6, .sp 2, .sp 3, .sp 7]

/-- Grants of a slot cut into one piece per title. -/
def grantLay (g : Fin k → CakeSlot) : OLay k := (List.finRange k).map fun t => (g t, t)

/-- The two home backups of every title. -/
def homeLay (S : PreparedStock P) : OLay k :=
  (List.finRange k).flatMap fun t => [(atom S (.home t 0), t), (atom S (.home t 1), t)]

/-- The parked special slots at the depot `d`. -/
def parkLay (S : PreparedStock P) (d : Fin k) (a : Fin 2) : OLay k :=
  (parkIdx k S.numForeground a).map fun x => (atom S x, d)

/-- The arms: `P_s` at `sP s` and `Q_s` at `sQ s`. -/
def armLay (S : PreparedStock P) (sP sQ : Fin S.numForeground → Fin k) : OLay k :=
  (List.finRange S.numForeground).flatMap fun s =>
    [(atom S (.arm s 0), sP s), (atom S (.arm s 1), sQ s)]

/-- The leftover stock, parked at the depot. -/
noncomputable def loLay (S : PreparedStock P) (W : CakeSlot) (d : Fin k) : OLay k :=
  (lo S W).map fun X => (X, d)

/-- **Layout `a`**, as an owner list. -/
noncomputable def layOf (S : PreparedStock P) (W : CakeSlot) (d : Fin k)
    (base sg wg : Fin k → CakeSlot) (a : Fin 2) (sP sQ : Fin S.numForeground → Fin k) : OLay k :=
  grantLay base ++ grantLay sg ++ grantLay wg ++ homeLay S ++ parkLay S d a ++ armLay S sP sQ ++
    loLay S W d

lemma pieces_grantLay (g : Fin k → CakeSlot) : (grantLay g).pieces = (List.finRange k).map g :=
  pieces_map_fin g

lemma pieces_homeLay (S : PreparedStock P) :
    (homeLay S).pieces = (homeIdx k S.numForeground).map (atom S) := by
  simp [homeLay, homeIdx, OLay.pieces, List.map_flatMap]

lemma pieces_parkLay (S : PreparedStock P) (d : Fin k) (a : Fin 2) :
    (parkLay S d a).pieces = (parkIdx k S.numForeground a).map (atom S) := by
  simp [parkLay, OLay.pieces, List.map_map, Function.comp_def]

lemma pieces_armLay (S : PreparedStock P) (sP sQ : Fin S.numForeground → Fin k) :
    (armLay S sP sQ).pieces = (armIdx k S.numForeground).map (atom S) := by
  simp [armLay, armIdx, OLay.pieces, List.map_flatMap]

lemma pieces_loLay (S : PreparedStock P) (W : CakeSlot) (d : Fin k) :
    (loLay S W d).pieces = lo S W := by
  simp [loLay, OLay.pieces, List.map_map, Function.comp_def]

/-- The set covered by a list of stock pieces. -/
def aSet (S : PreparedStock P) (I : List (AIdx k S.numForeground)) : Set ℝ :=
  TK.slotListSet (I.map (atom S))

lemma aSet_append (S : PreparedStock P) (I J : List (AIdx k S.numForeground)) :
    aSet S (I ++ J) = aSet S I ∪ aSet S J := by
  unfold aSet; rw [List.map_append, TK.slotListSet_append]

lemma aSet_singleton (S : PreparedStock P) (x : AIdx k S.numForeground) :
    aSet S [x] = (atom S x).toSet := by
  unfold aSet; rw [List.map_singleton, TK.slotListSet_singleton]

variable {n : ℕ} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {S : PreparedStock P}

/-- Two pairwise disjoint lists inside the pieces of disjoint index lists. -/
lemma pw_app (hS : PreparedStockValid B V P S) {L₁ L₂ : List CakeSlot}
    {I₁ I₂ : List (AIdx k S.numForeground)} (h₁ : PwDisj L₁) (h₂ : PwDisj L₂)
    (s₁ : TK.slotListSet L₁ ⊆ aSet S I₁) (s₂ : TK.slotListSet L₂ ⊆ aSet S I₂)
    (hI : ∀ x ∈ I₁, ∀ y ∈ I₂, x ≠ y) :
    PwDisj (L₁ ++ L₂) ∧ TK.slotListSet (L₁ ++ L₂) ⊆ aSet S (I₁ ++ I₂) := by
  refine ⟨pwDisj_append_iff.mpr ⟨h₁, h₂, ?_⟩, ?_⟩
  · exact (disj_atoms hS hI).mono s₁ s₂
  · rw [TK.slotListSet_append, aSet_append]
    exact Set.union_subset_union s₁ s₂

lemma ne_of_homeIdx {nf : ℕ} {x y : AIdx k nf} (hy : y ∈ homeIdx k nf)
    (hx : ∀ t b, x ≠ .home t b) : x ≠ y := by
  obtain ⟨t, b, rfl⟩ := homeIdx_cases hy
  exact hx t b

lemma ne_of_armIdx {nf : ℕ} {x y : AIdx k nf} (hy : y ∈ armIdx k nf)
    (hx : ∀ s b, x ≠ .arm s b) : x ≠ y := by
  obtain ⟨s, b, rfl⟩ := armIdx_cases hy
  exact hx s b

lemma mem_parkIdx {nf : ℕ} {a : Fin 2} {y : AIdx k nf} (hy : y ∈ parkIdx k nf a) :
    ∃ i : Fin 8, y = .sp i ∧ i ≠ wI a ∧ i ≠ tI a := by
  unfold parkIdx at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, by fin_cases a <;> decide, by fin_cases a <;> decide⟩

lemma nodup_parkIdx (nf : ℕ) (a : Fin 2) : (parkIdx k nf a).Nodup := by
  unfold parkIdx
  fin_cases a <;> simp [wO, tO]

lemma tI_ne_wI (a : Fin 2) : tI a ≠ wI a := by fin_cases a <;> decide

/-- Every stock piece is one of the pieces that layout `a` uses or holds unspent. -/
lemma mem_layIdx {nf : ℕ} (a : Fin 2) (x : AIdx k nf) :
    x ∈ [AIdx.baseR, .sp (tI a), .sp (wI a)] ++ homeIdx k nf ++ parkIdx k nf a ++ armIdx k nf ++
      [.c0] := by
  cases x with
  | sp i =>
      fin_cases a <;> fin_cases i <;> simp [parkIdx, wI, tI, wO, tO]
  | home t b => simp [mem_homeIdx t b]
  | arm s b => simp [mem_armIdx s b]
  | baseR => simp
  | c0 => simp

lemma aSet_congr (S : PreparedStock P) {I J : List (AIdx k S.numForeground)}
    (h : ∀ x, x ∈ I ↔ x ∈ J) : aSet S I = aSet S J := by
  unfold aSet
  rw [slotListSet_map_atoms, slotListSet_map_atoms]
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, hz⟩; exact ⟨x, (h x).mp hx, hz⟩
  · rintro ⟨x, hx, hz⟩; exact ⟨x, (h x).mpr hx, hz⟩

lemma grant_sub {W : CakeSlot} {g : Fin k → CakeSlot} (hg : OracleLastEnclosed.IsGrantPartition W g) :
    TK.slotListSet ((List.finRange k).map g) = W.toSet := by
  rw [slotListSet_map_fin]; exact hg.2.2

lemma grant_pw {W : CakeSlot} {g : Fin k → CakeSlot} (hg : OracleLastEnclosed.IsGrantPartition W g) :
    PwDisj ((List.finRange k).map g) := pw_map_fin hg.2.1

/-- The ordered pieces of layout `a`, followed by the reserve. -/
lemma layOf_pieces (S : PreparedStock P) (W : CakeSlot) (d : Fin k) (base sg wg : Fin k → CakeSlot)
    (a : Fin 2) (sP sQ : Fin S.numForeground → Fin k) :
    (layOf S W d base sg wg a sP sQ).pieces =
      (List.finRange k).map base ++ (List.finRange k).map sg ++ (List.finRange k).map wg ++
        (homeIdx k S.numForeground).map (atom S) ++ (parkIdx k S.numForeground a).map (atom S) ++
        (armIdx k S.numForeground).map (atom S) ++ lo S W := by
  simp only [layOf, pieces_append, pieces_grantLay, pieces_homeLay, pieces_parkLay,
    pieces_armLay, pieces_loLay]

/-- **Layout `a` and the reserve partition the working slot.** -/
theorem layOf_cover (hS : PreparedStockValid B V P S) {d : Fin k} {base sg wg : Fin k → CakeSlot}
    {a : Fin 2} (hbase : OracleLastEnclosed.IsGrantPartition (atom S .baseR) base)
    (hsg : OracleLastEnclosed.IsGrantPartition (atom S (.sp (tI a))) sg)
    (hwg : OracleLastEnclosed.IsGrantPartition (atom S (.sp (wI a))) wg)
    (sP sQ : Fin S.numForeground → Fin k) :
    PwDisj ((layOf S B.bank d base sg wg a sP sQ).pieces ++ [S.C0]) ∧
      TK.slotListSet ((layOf S B.bank d base sg wg a sP sQ).pieces ++ [S.C0]) = B.bank.toSet := by
  rw [layOf_pieces]
  set nf := S.numForeground
  have e1 : TK.slotListSet ((List.finRange k).map base) = aSet S [.baseR] := by
    rw [grant_sub hbase, aSet_singleton]
  have e2 : TK.slotListSet ((List.finRange k).map sg) = aSet S [.sp (tI a)] := by
    rw [grant_sub hsg, aSet_singleton]
  have e3 : TK.slotListSet ((List.finRange k).map wg) = aSet S [.sp (wI a)] := by
    rw [grant_sub hwg, aSet_singleton]
  have q2 := pw_app hS (grant_pw hbase) (grant_pw hsg) e1.le e2.le (by
    intro x hx y hy
    simp only [List.mem_singleton] at hx hy
    subst hx hy; simp)
  have q3 := pw_app hS q2.1 (grant_pw hwg) q2.2 e3.le (by
    intro x hx y hy
    simp only [List.mem_singleton, List.mem_append] at hx hy
    subst hy
    rcases hx with rfl | rfl
    · simp
    · intro h; exact tI_ne_wI a (AIdx.sp.inj h))
  have q4 := pw_app hS q3.1 (pw_atoms hS (nodup_homeIdx k nf)) q3.2 (le_refl _) (by
    intro x hx y hy
    refine ne_of_homeIdx hy ?_
    intro t b h
    subst h
    simp at hx)
  have q5 := pw_app hS q4.1 (pw_atoms hS (nodup_parkIdx nf a)) q4.2 (le_refl _) (by
    intro x hx y hy
    obtain ⟨i, rfl, hiw, hit⟩ := mem_parkIdx hy
    intro h
    subst h
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((h | h) | h) | hx
    · cases h
    · exact hit (AIdx.sp.inj h)
    · exact hiw (AIdx.sp.inj h)
    · obtain ⟨t, b, h⟩ := homeIdx_cases hx
      cases h)
  have q6 := pw_app hS q5.1 (pw_atoms hS (nodup_armIdx k nf)) q5.2 (le_refl _) (by
    intro x hx y hy
    refine ne_of_armIdx hy ?_
    intro s b h
    subst h
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((((h | h) | h) | hx) | hx)
    · cases h
    · cases h
    · cases h
    · obtain ⟨t, b', h⟩ := homeIdx_cases hx
      cases h
    · obtain ⟨i, h, -, -⟩ := mem_parkIdx hx
      cases h)
  set I : List (AIdx k nf) := [AIdx.baseR] ++ [AIdx.sp (tI a)] ++ [AIdx.sp (wI a)] ++
    homeIdx k nf ++ parkIdx k nf a ++ armIdx k nf with hI
  set X := (List.finRange k).map base ++ (List.finRange k).map sg ++ (List.finRange k).map wg ++
    (homeIdx k nf).map (atom S) ++ (parkIdx k nf a).map (atom S) ++ (armIdx k nf).map (atom S)
    with hX
  have hXsub : TK.slotListSet X ⊆ aSet S I := q6.2
  have hXeq : TK.slotListSet X = aSet S I := by
    rw [hX, hI]
    simp only [TK.slotListSet_append, e1, e2, e3]
    simp only [aSet, List.map_append, TK.slotListSet_append]
  have hc0I : ∀ x ∈ I, x ≠ AIdx.c0 := by
    intro x hx h
    subst h
    simp only [hI, List.mem_append, List.mem_singleton] at hx
    rcases hx with ((((h | h) | h) | hx) | hx) | hx
    · cases h
    · cases h
    · cases h
    · obtain ⟨t, b, h⟩ := homeIdx_cases hx; cases h
    · obtain ⟨i, h, -, -⟩ := mem_parkIdx hx; cases h
    · obtain ⟨s, b, h⟩ := armIdx_cases hx; cases h
  have hXc0 : Disjoint (TK.slotListSet X) S.C0.toSet := by
    have h := disj_atoms hS (xs := I) (ys := [AIdx.c0]) (fun x hx y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact hc0I x hx)
    have h' : TK.slotListSet ([AIdx.c0].map (atom S)) = S.C0.toSet := by
      rw [List.map_singleton, TK.slotListSet_singleton]; rfl
    rw [h'] at h
    exact h.mono_left hXsub
  have hXlo : Disjoint (TK.slotListSet X) (TK.slotListSet (lo S B.bank)) :=
    ((lo_disj_list S B.bank I).symm).mono_left hXsub
  have hlo0 : Disjoint (TK.slotListSet (lo S B.bank)) S.C0.toSet := lo_disj S B.bank .c0
  refine ⟨?_, ?_⟩
  · refine pwDisj_append_iff.mpr ⟨pwDisj_append_iff.mpr ⟨q6.1, lo_pw S B.bank, hXlo⟩,
      List.pairwise_singleton _ _, ?_⟩
    rw [TK.slotListSet_append, TK.slotListSet_singleton]
    exact Disjoint.union_left hXc0 hlo0
  · rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_singleton, hXeq]
    have hall : aSet S I ∪ S.C0.toSet = TK.slotListSet (Ulist S) := by
      have h1 : aSet S I ∪ S.C0.toSet = aSet S (I ++ [AIdx.c0]) := by
        rw [aSet_append S I [AIdx.c0], aSet_singleton]; rfl
      rw [h1]
      unfold Ulist
      refine aSet_congr S fun x => ⟨fun _ => mem_allIdx x, fun _ => ?_⟩
      have := mem_layIdx (nf := nf) a x
      simpa [hI] using this
    rw [← U_lo_cover hS, ← hall]
    ext z
    simp only [Set.mem_union]
    tauto

end Layouts

/-! ## Part 5: Modes, cases and the hand-off -/

/-- The precision modes of Appendix G.4 (`x = N^{-83}`): the funding trigger is `t = x^5` for
equal, null-reserve and comparable stock, and `t = x^16` for fine stock. -/
inductive EncLayMode
  | compOrFixed
  | fineMode
  deriving DecidableEq

/-- The funding trigger `t` of a mode. -/
noncomputable def EncLayMode.t_trig : EncLayMode → ℕ → ℝ
  | .compOrFixed, k => ypow k 415
  | .fineMode, k => ypow k 1328

/-- The constant of the calibrated outcome `D̂_i ≤ C_cal t c_i`. -/
noncomputable def C_cal : ℝ := 100

/-- The four cases of Lemma C.5 at the last scale: equal stock, a reserve on which some row is
null, comparable stock and fine stock (both with a positive reserve in every row). -/
inductive LayCase
  | equal
  | nullRes
  | comparable
  | fine
  deriving DecidableEq

section Cases

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

open Classical in
/-- The case of a prepared stock. -/
noncomputable def layCase (S : PreparedStock P) : LayCase :=
  match S.kind with
  | .equal => .equal
  | .comparable => if ∀ i, 0 < S.bVal i then .comparable else .nullRes
  | .fine => if ∀ i, 0 < S.bVal i then .fine else .nullRes

lemma layCase_equal_iff (S : PreparedStock P) : layCase S = .equal ↔ S.kind = .equal := by
  unfold layCase
  cases S.kind <;> simp <;> split_ifs <;> simp

lemma kind_of_layCase_comparable {S : PreparedStock P} (h : layCase S = .comparable) :
    S.kind = .comparable ∧ ∀ i, 0 < S.bVal i := by
  unfold layCase at h
  by_cases hpos : ∀ i, 0 < S.bVal i
  · cases hk : S.kind <;> rw [hk] at h <;> simp [hpos] at h
    exact ⟨rfl, hpos⟩
  · cases hk : S.kind <;> rw [hk] at h <;> simp [hpos] at h

lemma kind_of_layCase_fine {S : PreparedStock P} (h : layCase S = .fine) :
    S.kind = .fine ∧ ∀ i, 0 < S.bVal i := by
  unfold layCase at h
  by_cases hpos : ∀ i, 0 < S.bVal i
  · cases hk : S.kind <;> rw [hk] at h <;> simp [hpos] at h
    exact ⟨rfl, hpos⟩
  · cases hk : S.kind <;> rw [hk] at h <;> simp [hpos] at h

lemma null_of_layCase_nullRes {S : PreparedStock P} (h : layCase S = .nullRes) :
    S.kind ≠ .equal ∧ ∃ i, S.bVal i ≤ 0 := by
  unfold layCase at h
  by_cases hpos : ∀ i, 0 < S.bVal i
  · cases hk : S.kind <;> rw [hk] at h <;> simp [hpos] at h
  · push Not at hpos
    cases hk : S.kind <;> rw [hk] at h <;> simp at h
    all_goals exact ⟨by simp, hpos⟩

/-- The mode of a case. -/
def modeOf : LayCase → EncLayMode
  | .fine => .fineMode
  | _ => .compOrFixed

end Cases

/-- **The hand-off of the layout stage.** The working slot `W`, its recorded values `sv`, the
prepared stock with its parameters, the reserve `C_0` (held unspent unless the stock is equal) with
its values `cVal`, the cuts of the two layouts (base grants, shell grants of `T_a` and slot grants
of `W_a`), the depot `d`, the fronts of the foreground pairs and whether the arms `Q_s` sit there,
the common matching `M` of the layouts, their exact open tables `A a`, the arm readings, the
calibration of Lemma C.3, and the calibrated exit `runCalibrated`. -/
structure EncLayReady (n K k : ℕ) where
  case : LayCase
  mode : EncLayMode
  W : CakeSlot
  sv : Fin k → ℝ
  P : StockParams (Fin k) (Fin k)
  stock : PreparedStock P
  C_opt : Option CakeSlot
  cVal : Fin k → ℝ
  d : Fin k
  base : Fin k → CakeSlot
  sg : Fin 2 → Fin k → CakeSlot
  wg : Fin 2 → Fin k → CakeSlot
  front : Fin stock.numForeground → Fin k
  cmp : Bool
  M : Fin k ≃ Fin k
  A : Fin 2 → Fin k → Fin k → ℝ
  /-- Row `i`'s readings `(σ_i(P_s), σ_i(Q_s))` of the foreground arms. -/
  fg : Fin k → Fin stock.numForeground → ℝ × ℝ
  /-- Row `i`'s reading of the calibration host, in entrance-bank units (fine stock only). -/
  zHost : Fin k → ℝ
  cal : Option (CalibrationPrefixResult (Fin k))
  calPassed : Bool
  runCalibrated : RWTree n (EnclosedLevelOutcome k)

namespace EncLayReady

variable {n K k : ℕ} (st : EncLayReady n K k)

/-- The site of arm `Q_s`. -/
def siteQ (s : Fin st.stock.numForeground) : Fin k := if st.cmp then st.front s else st.d

/-- Layout `a` as an owner list. -/
noncomputable def lay (a : Fin 2) : OLay k :=
  layOf st.stock st.W st.d st.base (st.sg a) (st.wg a) a (fun _ => st.d) st.siteQ

/-- The holding of title `t` in layout `a`. -/
noncomputable def hold (a : Fin 2) (t : Fin k) : List CakeSlot := (st.lay a).hold t

/-- Layout `0` with the comparable pairs in orientation `e`: `P_s` at the front and `Q_s` at
the depot when `e s`, and the other way otherwise. -/
noncomputable def layE (e : Fin st.stock.numForeground → Bool) : OLay k :=
  layOf st.stock st.W st.d st.base (st.sg 0) (st.wg 0) 0
    (fun s => if e s then st.front s else st.d) (fun s => if e s then st.d else st.front s)

/-- The reserve `C_0` held unspent, as a list. -/
def rest : List CakeSlot := st.C_opt.toList

/-- Pair scores in reserve units: `P_s / c` and `Q_s / c`. -/
noncomputable def PC (s : Fin st.stock.numForeground) (i : Fin k) : ℝ := (st.fg i s).1 / st.cVal i
noncomputable def QC (s : Fin st.stock.numForeground) (i : Fin k) : ℝ := (st.fg i s).2 / st.cVal i

/-- The arms' raw contribution to title `l` in row `i` in the fixed orientation. -/
noncomputable def armsFixed (i l : Fin k) : ℝ :=
  ∑ s, ((if l = st.front s then (st.fg i s).2 else 0) + (if l = st.d then (st.fg i s).1 else 0))

/-- Layout `0`'s table without the arms, in reserve units. -/
noncomputable def baseC (i l : Fin k) : ℝ := (st.A 0 i l - st.armsFixed i l) / st.cVal i

/-- The open row shortfall of layout `a` in row `i`. -/
noncomputable def D (G : BipOpenGraph (Fin k) (Fin k)) (a : Fin 2) (i : Fin k) : ℝ :=
  G.rowShortfall (st.A a) st.M i

/-- `D̂_i`: the larger shortfall of the two layouts (the old-price error `b_i` is zero here,
since the old scores are known exactly). -/
noncomputable def Dhat (G : BipOpenGraph (Fin k) (Fin k)) (i : Fin k) : ℝ :=
  max (st.D G 0 i) (st.D G 1 i)

end EncLayReady

/-! ## Part 6: The calibrated exits and the protocol -/

/-- The result of the layout stage: an outcome already verified, or the two layouts. -/
inductive EncLayOutcome (n K k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | ready (st : EncLayReady n K k)

section Callbacks

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (st : EncLayReady n K k)

/-- The saved account of a calibrated exit: layout `0` with the reserve `C_0` as its held chart. -/
noncomputable def savedAcct : EnclosedAccount k :=
  ⟨st.hold 0, [tailEntry st.stock.C0], inp.G, st.M⟩

/-- Layout `0` in orientation `e`, paid from the pool `C_0`. -/
noncomputable def compPayLay (hk : 0 < k) (e : Fin st.stock.numForeground → Bool) : PayLayout k :=
  ⟨hk, savedAcct inp st, (st.layE e).hold, st.stock.C0, [], st.cVal, st.cVal inp.r_ref⟩

/-- A certified plan for orientation `e`: its recorded scores are the oriented table in reserve
units, and its deletion is certified (`OracleDenseProp334.LCert`). -/
def CompPlan (e : Fin st.stock.numForeground → Bool) (pl : LPlan k) : Prop :=
  (∀ a l, pl.sc a l = st.cVal a * physPairTable st.baseC st.PC st.QC st.front (fun _ => st.d) e a l) ∧
    LCert inp st.cVal pl

open Classical in
/-- **The comparable calibrated exit** (Lemma C.5, lines 2163–2168). Choose the orientation of
the pairs on the actual table in `C_0` units together with a certified plan, flip the arms of
layout `0`, and pay the plan from `C_0` (Lemma A.3). -/
noncomputable def compCallback : RWTree n (EnclosedLevelOutcome k) :=
  if h : 0 < k ∧ ∃ e pl, CompPlan inp st e pl then
    payLayout inp (compPayLay inp st h.1 h.2.choose) h.2.choose_spec.choose
  else .pure (.completed (st.hold 0) st.M)

open Classical in
/-- **The null-reserve calibrated exit** (Section F.4). The matching of layout `0` is exact on the
null rows. If every row is null, `C_0` completes the slot at the depot, otherwise the account on
`C_0` is a null division. -/
noncomputable def nullCallback : RWTree n (EnclosedLevelOutcome k) :=
  if ∀ i, st.cVal i = 0 then
    .pure (.completed (fun t => st.hold 0 t ++ if t = st.d then [st.stock.C0] else []) st.M)
  else .pure (.earlyDivision (savedAcct inp st) .null)

/-- The calibrated exit of each case. Equal stock has no reserve, and the fine case is not
covered here (see the module docstring). -/
noncomputable def calibratedOf : RWTree n (EnclosedLevelOutcome k) :=
  match st.case with
  | .comparable => compCallback inp st
  | .nullRes => nullCallback inp st
  | _ => .pure (.completed (st.hold 0) st.M)

end Callbacks

section Tree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The reference buyer's measure. -/
abbrev refR : Fin n := inp.reader inp.r_ref

/-- The cuts of the two layouts: base grants, and the grants of the shells and working slots. -/
structure Cuts (k : ℕ) where
  base : Fin k → CakeSlot
  sg : Fin 2 → Fin k → CakeSlot
  wg : Fin 2 → Fin k → CakeSlot

/-- The order of the shell grants: the depot's grant comes first (Lemma C.4). -/
def shOrd (hk : 1 ≤ k) (d : Fin k) : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk⟩ d

/-- The reference fraction of everything title `t` holds besides its base grant: its shell and
working-slot grants, its two home backups, the arms sited there and, at the depot, the parked
special slots and the leftover of reference fraction `φ` (Section F.2). -/
noncomputable def otherMass (F φ : ℝ) {nf : ℕ} (sQ : Fin nf → Fin k) (d : Fin k) (t : Fin k) : ℝ :=
  2 * F / k + 2 * F + ((Finset.univ.filter fun s => sQ s = t).card : ℝ) * F +
    (if t = d then (nf : ℝ) * F + 6 * F + φ else 0)

/-- The balanced base fractions: every title receives the same reference value plus its subsidy
(Section F.2). They sum to the base remainder's fraction `vR`. -/
noncomputable def baseFrac (F φ vR : ℝ) (p : Fin k → ℝ) {nf : ℕ} (sQ : Fin nf → Fin k)
    (d : Fin k) (t : Fin k) : ℝ :=
  (vR + ∑ l, otherMass F φ sQ d l - ∑ l, p l) / k + p t - otherMass F φ sQ d t

open Classical in
/-- The base targets: the balanced fractions, or equal shares if one of them is negative (which
does not happen on a valid entrance, but keeps the cut well defined). -/
noncomputable def baseTgt (F φ vR : ℝ) (p : Fin k → ℝ) {nf : ℕ} (sQ : Fin nf → Fin k)
    (d : Fin k) (t : Fin k) : ℝ :=
  if ∀ l, 0 ≤ baseFrac F φ vR p sQ d l then baseFrac F φ vR p sQ d t else vR / k

/-- **The cuts** (Section F.2 and Lemma C.5): the reference buyer cuts the base remainder into the
base grants, each shell `T_a` into `k` consecutive grants of `F / k`, the depot's first, and
completes each working slot `W_a` into `k` grants of `F / k`. -/
noncomputable def cutTree (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (tgtB : Fin k → ℝ) (svR : ℝ) : RWTree n (Cuts k) :=
  (OracleLastEnclosed.cutGrantSlots (refR inp) (fun t => tgtB t * svR) (atom S .baseR)).bind
    fun base =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 4)) (fun _ => P.F / k * svR)).bind
    fun sh0 =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 5)) (fun _ => P.F / k * svR)).bind
    fun sh1 =>
  (OracleLastEnclosed.cutGrantSlots (refR inp) (fun _ => P.F / k * svR) (atom S (.sp 0))).bind
    fun w0 =>
  (OracleLastEnclosed.cutGrantSlots (refR inp) (fun _ => P.F / k * svR) (atom S (.sp 1))).map
    fun w1 =>
  ⟨base, ![fun t => sh0 (shOrd hk inp.depot t), fun t => sh1 (shOrd hk inp.depot t)], ![w0, w1]⟩

open Classical in
/-- **Lemma C.3 on all buyers** (fine stock with a positive reserve): every row reads the
calibration host, and every row marks its reserve value on it. -/
noncomputable def calStage (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : RWTree n ((Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :=
  if layCase S = .fine then
    (OracleDenseStockPrelim.readRows inp.reader fun _ => S.specialSlots.calHostZ).bind fun zRaw =>
      (cutCalibrationPrefixTree (OracleEncBotStep1.stockBank inp inp.W_slot sv) Finset.univ
          inp.r_ref (Finset.mem_univ _) S.specialSlots.calHostZ (fun i => zRaw i / sv i)
          S.bVal).map fun res =>
        (fun i => zRaw i / sv i, some res)
  else .pure (fun _ => 0, none)

/-- Whether the calibration passed (`true` when there is none). -/
def calPassedOf : Option (CalibrationPrefixResult (Fin k)) → Bool
  | some r => r.passed
  | none => true

/-- The hand-off before the tables are read. -/
noncomputable def mkReady0 (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (front : Fin S.numForeground → Fin k) (cu : Cuts k) : EncLayReady n K k where
  case := layCase S
  mode := modeOf (layCase S)
  W := inp.W_slot
  sv := sv
  P := P
  stock := S
  C_opt := if S.kind = .equal then none else some S.C0
  cVal := fun i => S.bVal i * sv i
  d := inp.depot
  base := cu.base
  sg := cu.sg
  wg := cu.wg
  front := front
  cmp := decide (layCase S = .comparable)
  M := OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv)
  A := fun _ _ _ => 0
  fg := fg
  zHost := zc.1
  cal := zc.2
  calPassed := calPassedOf zc.2
  runCalibrated := .pure (.completed (fun _ => []) (Equiv.refl _))

/-- The hand-off with its tables and its calibrated exit. -/
noncomputable def mkReady (st₀ : EncLayReady n K k) (A0 A1 : Fin k → Fin k → ℝ) :
    EncLayReady n K k :=
  { st₀ with A := ![A0, A1], runCalibrated := calibratedOf inp { st₀ with A := ![A0, A1] } }

/-- The fronts of the comparable pairs (Lemma C.1 on the threshold bits of the pair scores in
reserve units). -/
noncomputable def frontOf (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ) :
    Fin S.numForeground → Fin k :=
  @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground
    (fun s i => (fg i s).1 / (S.bVal i * sv i) - (fg i s).2 / (S.bVal i * sv i)) P.η

/-- **The layout stage.** The reference buyer reads the leftover, cuts the bases, shells and
working slots, and the audiences read both layouts on the open edges. -/
noncomputable def layStage (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    RWTree n (EncLayOutcome n K k) :=
  (TK.evalSlotListOnFinset (lo S inp.W_slot) {refR inp}).bind fun fLo =>
  (cutTree inp hk S
      (baseTgt P.F (fLo (refR inp) / sv inp.r_ref) (1 - (P.totalCutCount : ℝ) * P.F)
        (inp.G.minSubsidy (OracleDensePrelim.normTable inp sv)
          (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv)))
        (fun s => if layCase S = .comparable then frontOf inp hk sv S fg s else inp.depot)
        inp.depot)
      (sv inp.r_ref)).bind fun cu =>
  (readHold inp ((mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu : EncLayReady n K k).hold 0)).bind
    fun A0 =>
  (readHold inp ((mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu : EncLayReady n K k).hold 1)).map
    fun A1 =>
  .ready (mkReady inp (mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu) A0 A1)

open Classical in
/-- **After the stock**: an excessive reserve reading is a discrepancy with the cutoff attainer
(Section F.2). Otherwise every class reads the arms, fine stock is calibrated, and the layouts are
cut and read. -/
noncomputable def afterStock (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : RWTree n (EncLayOutcome n K k) :=
  if hx : ∃ i, τR k < S.bVal i then
    .pure (.done (.discrepancy S.C0 (Classical.choose hx) (attainer hk S)))
  else
    (readArms inp S).bind fun fgC =>
    (calStage inp sv S).bind fun zc =>
    layStage inp hk sv S (fun i s => fgC (inp.cls i) s) zc

/-- **The enclosed last-scale layout stage** (Lemma C.5 at `j = H + 1`, Sections C.2–C.3, F.2 and
F.4). -/
noncomputable def runEncBotLay : RWTree n (EncLayOutcome n K k) :=
  if hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k then
    (OracleEncBotFull.runEncStock inp hm.1 hm.2).bind fun out =>
      match out with
      | .inl o => .pure (.done o)
      | .inr q => afterStock inp (hm.1.trans hm.2) q.1 q.2
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end Tree

/-! ## Part 7: What the hand-off records -/

section Core

variable {n K k : ℕ}

/-- **The recorded facts of the hand-off** (everything but the calibrated exit). -/
structure EncLayReady.Core (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : EncLayReady n K k) : Prop where
  W_eq : st.W = inp.W_slot
  d_eq : st.d = inp.depot
  sv_eq : ∀ i, st.sv i = inp.mval V i inp.W_slot.toSet
  P_k : st.P.k = k
  P_m : st.P.m = OracleEncBotFull.mH K
  P_frame : st.P.G = inp.G ∧ st.P.r_ref = inp.r_ref ∧ st.P.d_dep = inp.depot
  P_prec : st.P.q = OracleLastStep1.lastQ k ∧ st.P.η = OracleLastStep1.lastEta k ∧
    st.P.δ_raw = OracleLastStep1.lastDelta k
  /-- The stock of Section C.2 is valid on the working slot. -/
  stock_valid : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot st.sv) V st.P st.stock
  case_eq : st.case = layCase st.stock
  mode_eq : st.mode = modeOf st.case
  /-- The reserve passed the test against the cutoff attainer (Section F.2). -/
  reserve_small : ∀ i, st.stock.bVal i ≤ τR k
  C_opt_eq : st.C_opt = if st.stock.kind = .equal then none else some st.stock.C0
  cVal_eq : ∀ i, st.cVal i = inp.mval V i st.stock.C0.toSet
  base_part : OracleLastEnclosed.IsGrantPartition (atom st.stock .baseR) st.base
  sg_part : ∀ a, OracleLastEnclosed.IsGrantPartition (atom st.stock (.sp (tI a))) (st.sg a)
  /-- The shell grants of `T_a` are consecutive, the depot's first (Lemma C.4). -/
  sg_cons : ∀ a (hk : 1 ≤ k), IsConsecutiveShellPartition hk (atom st.stock (.sp (tI a)))
    fun i => st.sg a (shOrd hk inp.depot i)
  wg_part : ∀ a, OracleLastEnclosed.IsGrantPartition (atom st.stock (.sp (wI a))) (st.wg a)
  sg_ref : ∀ a t, inp.mval V inp.r_ref (st.sg a t).toSet = st.P.F / k * st.sv inp.r_ref
  wg_ref : ∀ a t, inp.mval V inp.r_ref (st.wg a t).toSet = st.P.F / k * st.sv inp.r_ref
  cmp_iff : st.cmp = true ↔ st.case = .comparable
  front_eq : ∀ hk : 1 ≤ k, st.front = @compFront k ⟨⟨0, hk⟩⟩ inp.G _
    (fun s i => st.PC s i - st.QC s i) st.P.η
  M_eq : st.M = OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp st.sv)
  matching : inp.G.IsPerfectMatching st.M
  /-- The tables are exact on the open edges. -/
  tables : ∀ a i t, (i, t) ∈ inp.G.edges → st.A a i t = inp.score V (st.hold a) i t
  fg_eq : ∀ i s, st.fg i s =
    (inp.mval V i (st.stock.fgLeft s).toSet, inp.mval V i (st.stock.fgRight s).toSet)
  /-- Lemma C.3 on all buyers for fine stock. -/
  cal_fine : st.case = .fine →
    CalOK (OracleEncBotStep1.stockBank inp inp.W_slot st.sv) V Finset.univ
      st.stock.specialSlots.calHostZ st.stock.bVal (st.zHost, st.cal) ∧ st.cal.isSome
  cal_none : st.case ≠ .fine → st.cal = none
  calPassed_eq : st.calPassed = calPassedOf st.cal

/-- **Validity of the hand-off**: the recorded facts, and the calibrated exit. Whenever the reserve
is held, the calibration passed, the stock is not fine, and every `D̂_i ≤ C_cal t c_i`, the
calibrated exit returns a verified outcome within a quarter of the level budget. -/
def EncLayReady.Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : EncLayReady n K k) : Prop :=
  st.Core V inp ∧
    ∀ C0, st.C_opt = some C0 → st.calPassed = true → st.case ≠ .fine →
      (∀ i, st.Dhat inp.G i ≤ C_cal * st.mode.t_trig k * st.cVal i) →
      SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Sem C_w V inp) st.runCalibrated

/-- Validity of the result of the layout stage. -/
def EncLayOutcome.Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    EncLayOutcome n K k → Prop
  | .done out => out.Sem C_w V inp
  | .ready st => st.Valid C_w V inp

end Core

/-! ### Consequences of the recorded facts -/

section CoreFacts

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

lemma EncLayReady.Core.sv_pos (hinp : inp.Valid j₀ V) (h : st.Core V inp) (i : Fin k) : 0 < st.sv i := by
  rw [h.sv_eq]; exact hinp.mval_pos i

lemma EncLayReady.Core.normVal (hinp : inp.Valid j₀ V) (h : st.Core V inp) (i : Fin k) (X : Set ℝ) :
    (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i X = inp.mval V i X / st.sv i :=
  OracleEncBotStep1.stockBank_normVal (fun a => h.sv_pos hinp a) i X

/-- A raw value is the normalized value times the recorded slot value. -/
lemma EncLayReady.Core.mval_eq (hinp : inp.Valid j₀ V) (h : st.Core V inp) (i : Fin k) (X : Set ℝ) :
    inp.mval V i X = (OracleEncBotStep1.stockBank inp inp.W_slot st.sv).normVal V i X * st.sv i := by
  rw [h.normVal hinp, div_mul_cancel₀ _ (h.sv_pos hinp i).ne']

lemma EncLayReady.Core.cVal_eq_b (hinp : inp.Valid j₀ V) (h : st.Core V inp) (i : Fin k) :
    st.cVal i = st.stock.bVal i * st.sv i := by
  rw [h.cVal_eq, h.mval_eq hinp, ← h.stock_valid.hbVal]

lemma EncLayReady.Core.bVal_nonneg (hinp : inp.Valid j₀ V) (h : st.Core V inp) (i : Fin k) :
    0 ≤ st.stock.bVal i := by
  rw [h.stock_valid.hbVal, h.normVal hinp]
  exact div_nonneg ((V _).val_nonneg _) (h.sv_pos hinp i).le

lemma EncLayReady.Core.cVal_nonneg (h : st.Core V inp) (i : Fin k) : 0 ≤ st.cVal i := by
  rw [h.cVal_eq]; exact (V _).val_nonneg _

/-- The bank of the stock is the working slot. -/
lemma stockBank_bank (sv : Fin k → ℝ) :
    (OracleEncBotStep1.stockBank inp inp.W_slot sv).bank = inp.W_slot := rfl

/-- Layout `a` and the reserve partition the working slot. -/
lemma EncLayReady.Core.layOf_cover (h : st.Core V inp) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    PwDisj ((layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces ++
        [st.stock.C0]) ∧
      TK.slotListSet ((layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces ++
        [st.stock.C0]) = inp.W_slot.toSet :=
  OracleEncBotLay.layOf_cover h.stock_valid h.base_part (h.sg_part a) (h.wg_part a) sP sQ

lemma EncLayReady.Core.pieces_pw (h : st.Core V inp) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    PwDisj (layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).pieces :=
  (pwDisj_append_iff.mp (h.layOf_cover a sP sQ).1).1

/-- Any layout of the stock, with any arm sites, and the reserve form a `SlotCover`. -/
lemma EncLayReady.Core.slotCover_C0 (h : st.Core V inp) (a : Fin 2) (sP sQ : Fin st.stock.numForeground → Fin k) :
    SlotCover inp.W_slot
      (layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a sP sQ).hold [st.stock.C0] :=
  OLay.slotCover (h.layOf_cover a sP sQ).1 (h.layOf_cover a sP sQ).2

lemma EncLayReady.Core.lay_eq (h : st.Core V inp) (a : Fin 2) :
    st.lay a = layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a (fun _ => st.d)
      st.siteQ := by
  unfold EncLayReady.lay; rw [h.W_eq]

lemma EncLayReady.Core.layE_eq (h : st.Core V inp) (e : Fin st.stock.numForeground → Bool) :
    st.layE e = layOf st.stock inp.W_slot st.d st.base (st.sg 0) (st.wg 0) 0
      (fun s => if e s then st.front s else st.d) (fun s => if e s then st.d else st.front s) := by
  unfold EncLayReady.layE; rw [h.W_eq]

/-- **Each layout and the held reserve partition the working slot.** -/
theorem EncLayReady.Core.cover (h : st.Core V inp) (a : Fin 2) :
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

end CoreFacts

/-! ## Part 8: The calibrated exits return verified outcomes -/

section Numerics

variable {k : ℕ}

lemma ypow_eq_step2b (k a : ℕ) : OracleLastStep2b.ypow k a = ypow k a := by
  rw [OracleLastStep2b.ypow_def, ← ypow_def]; rfl

lemma lastQ_eq (k : ℕ) : OracleLastStep1.lastQ k = ypow k 498 := by
  rw [OracleLastStep2b.lastQ_eq_ypow, ypow_eq_step2b]

lemma lastEta_eq (k : ℕ) : OracleLastStep1.lastEta k = ypow k 1411 := by
  rw [OracleLastStep2b.lastEta_eq_ypow, ypow_eq_step2b]

lemma lastDelta_eq (k : ℕ) : OracleLastStep1.lastDelta k = ypow k 8300 := by
  rw [OracleLastStep2b.lastDelta_eq_ypow, ypow_eq_step2b]

/-- `k^j N^{-a} = 1000^{-j} N^{-(a-j)}`. -/
lemma kpow_ypow (hk : 1 ≤ k) {j a : ℕ} (h : j ≤ a) :
    (k : ℝ) ^ j * ypow k a = (1 / 1000) ^ j * ypow k (a - j) := by
  have e : ypow k a = ypow k 1 ^ j * ypow k (a - j) := by
    rw [← ypow_def, ← ypow_def, ← ypow_def, ← pow_mul, ← pow_add]
    congr 1; omega
  rw [e, ← mul_assoc, ← mul_pow, ypow_one, k_mul_y hk]

lemma kpow_ypow_le (hk : 1 ≤ k) {j a : ℕ} (h : j ≤ a) : (k : ℝ) ^ j * ypow k a ≤ 1 := by
  rw [kpow_ypow hk h]
  have h1 : (1 / 1000 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 := ypow_le_one hk (a - j)
  have h3 := (ypow_pos hk (a - j)).le
  nlinarith

/-- The calibrated outcome `C_cal x^5 c` fits the division tolerance `N^{-22} c`. -/
lemma ccal_comp_le (hk : 1 ≤ k) : C_cal * ypow k 415 ≤ ypow k 22 := by
  unfold C_cal
  rw [ypow_add' k (show 22 + 393 = 415 by norm_num)]
  have h1 : ypow k 393 ≤ ypow k 1 := ypow_anti hk (by norm_num)
  have h2 := ypow_one_le hk
  have h3 := (ypow_pos hk 22).le
  have h4 : 100 * ypow k 393 ≤ 1 := by linarith
  nlinarith

/-- The comparable subsidies fit in a quarter of the reserve. -/
lemma comp_num (hk : 1 ≤ k) {nf : ℕ} (hnf : nf ≤ k) :
    (k : ℝ) * ((k : ℝ) * (C_cal * ypow k 415 + 2 * nf * (2 * ypow k 498)) +
      ypow k 1411 / (2 * k)) ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnfR : (nf : ℝ) ≤ k := by exact_mod_cast hnf
  have hnf0 : (0 : ℝ) ≤ nf := Nat.cast_nonneg nf
  have e1 : (k : ℝ) * ((k : ℝ) * (C_cal * ypow k 415 + 2 * nf * (2 * ypow k 498)) +
      ypow k 1411 / (2 * k)) =
      C_cal * ((k : ℝ) ^ 2 * ypow k 415) + 4 * nf * ((k : ℝ) ^ 2 * ypow k 498) +
        ypow k 1411 / 2 := by
    field_simp; ring
  rw [e1]
  have h1 := kpow_ypow_le hk (show 2 ≤ 415 by norm_num)
  have h2 : (k : ℝ) ^ 2 * ypow k 415 ≤ 1 / 10000 := by
    rw [kpow_ypow hk (show 2 ≤ 415 by norm_num)]
    have := ypow_le_one hk (415 - 2)
    have h0 := (ypow_pos hk (415 - 2)).le
    nlinarith
  have h3 : (k : ℝ) ^ 3 * ypow k 498 ≤ 1 := kpow_ypow_le hk (by norm_num)
  have h4 : (nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) ≤ 1 / 1000 := by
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
  have e2 : 4 * (nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498) = 4 * ((nf : ℝ) * ((k : ℝ) ^ 2 * ypow k 498)) := by
    ring
  rw [e2]
  unfold C_cal
  linarith

/-- The comparable slack clears the floor `N^{-2000}`. -/
lemma comp_floor (hk : 1 ≤ k) : ypow k 2000 ≤ ypow k 1411 / (2 * k) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_div, le_div_iff₀ (by positivity), ypow_add' k (show 1411 + 589 = 2000 by norm_num)]
  have e : (2 * (k : ℝ) * k) * ypow k 589 = 2 * ((k : ℝ) ^ 2 * ypow k 589) := by ring
  have h1 : (k : ℝ) ^ 2 * ypow k 589 ≤ 1 / 2 := by
    rw [kpow_ypow hk (show 2 ≤ 589 by norm_num)]
    have := ypow_le_one hk (589 - 2)
    have h0 := (ypow_pos hk (589 - 2)).le
    nlinarith
  have h2 := (ypow_pos hk 1411).le
  calc ypow k 1411 * ypow k 589 * (2 * k * k) = ypow k 1411 * ((2 * (k : ℝ) * k) * ypow k 589) := by
        ring
    _ ≤ ypow k 1411 * 1 := by
        apply mul_le_mul_of_nonneg_left _ h2
        rw [e]; linarith
    _ = ypow k 1411 := mul_one _

end Numerics

section Scores

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The values of the pieces of an owner list held by title `b`. -/
noncomputable def ownSum (v : CakeValuation) (L : OLay k) (b : Fin k) : ℝ :=
  (L.map fun x => if x.2 = b then v.val x.1.toSet else 0).sum

lemma ownSum_armLay (v : CakeValuation) (S : PreparedStock P) (sP sQ : Fin S.numForeground → Fin k)
    (b : Fin k) :
    ownSum v (armLay S sP sQ) b = ∑ s, ((if sP s = b then v.val (S.fgLeft s).toSet else 0) +
      (if sQ s = b then v.val (S.fgRight s).toSet else 0)) := by
  unfold ownSum armLay
  rw [Fin.sum_univ_def]
  generalize List.finRange S.numForeground = l
  induction l with
  | nil => simp
  | cons s l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, ih]
      simp [atom]

/-- Moving the arms changes a holding's value only through the arms. -/
lemma val_hold_layOf_swap (v : CakeValuation) (S : PreparedStock P) (W : CakeSlot) (d : Fin k)
    (base sg wg : Fin k → CakeSlot) (a : Fin 2) (sP sQ sP' sQ' : Fin S.numForeground → Fin k)
    (hpw : PwDisj (layOf S W d base sg wg a sP sQ).pieces)
    (hpw' : PwDisj (layOf S W d base sg wg a sP' sQ').pieces) (b : Fin k) :
    v.val (TK.slotListSet ((layOf S W d base sg wg a sP' sQ').hold b)) =
      v.val (TK.slotListSet ((layOf S W d base sg wg a sP sQ).hold b)) -
        ownSum v (armLay S sP sQ) b + ownSum v (armLay S sP' sQ') b := by
  rw [OLay.val_hold v hpw' b, OLay.val_hold v hpw b]
  unfold layOf ownSum
  simp only [List.map_append, List.sum_append]
  ring

end Scores

section CompSpec

lemma ite_comm_eq {k : ℕ} (x y : Fin k) (v : ℝ) :
    (if x = y then v else 0) = (if y = x then v else 0) := by
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ y = x := fun h'' => h h''.symm
    simp [h, h']

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- The oriented table in reserve units, scaled back to raw values. -/
lemma c_mul_physPair (hc : ∀ i, 0 < st.cVal i) (e : Fin st.stock.numForeground → Bool)
    (a b : Fin k) :
    st.cVal a * physPairTable st.baseC st.PC st.QC st.front (fun _ => st.d) e a b =
      st.A 0 a b - st.armsFixed a b + ∑ s, ((if b = st.front s then
        (if e s then (st.fg a s).1 else (st.fg a s).2) else 0) +
        (if b = st.d then (if e s then (st.fg a s).2 else (st.fg a s).1) else 0)) := by
  have hca := (hc a).ne'
  unfold physPairTable EncLayReady.baseC
  rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ hca]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold EncLayReady.PC EncLayReady.QC
  split_ifs <;> field_simp <;> simp

/-- **The recorded scores of a comparable plan are the actual scores of the oriented layout.** -/
theorem comp_scOK (h : st.Core V inp) (hcmp : st.cmp = true) (hc : ∀ i, 0 < st.cVal i)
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

end CompSpec

section CalSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- The shortfall of layout `0` in the recorded table is its actual shortfall. -/
lemma EncLayReady.Core.rowShortfall_score (h : st.Core V inp) (a : Fin 2) (i : Fin k) :
    inp.G.rowShortfall (inp.score V (st.hold a)) st.M i = st.D inp.G a i := by
  unfold EncLayReady.D
  exact OracleLastOpenPay.rowShortfall_congr_open (h.matching i)
    fun t ht => (h.tables a i t ht).symm

/-- **The saved account of a calibrated exit is valid**: layout `0` and the held reserve, whose
row shortfalls fit the division tolerance. -/
theorem savedAcct_valid (hinp : inp.Valid j₀ V) (h : st.Core V inp) (hne : st.stock.kind ≠ .equal)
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
theorem compPayLay_valid (hinp : inp.Valid j₀ V) (h : st.Core V inp)
    (hne : st.stock.kind ≠ .equal) (hc : ∀ i, 0 < st.cVal i)
    (hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i) (hk : 0 < k)
    (e : Fin st.stock.numForeground → Bool) : (compPayLay inp st hk e).Valid V inp := by
  have hk1 : 1 ≤ k := hk
  have hC0 : ∀ a, inp.mval V a (TK.slotListSet [st.stock.C0]) = st.cVal a := by
    intro a; rw [TK.slotListSet_singleton, h.cVal_eq]
  refine ⟨savedAcct_valid hinp h hne hD, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_⟩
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
lemma EncLayReady.Core.pairScore_eq (hinp : inp.Valid j₀ V) (h : st.Core V inp) (hb : ∀ i, 0 < st.stock.bVal i)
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
lemma EncLayReady.Core.cVal_pos_of_comparable (hinp : inp.Valid j₀ V) (h : st.Core V inp)
    (hcase : st.case = .comparable) (i : Fin k) : 0 < st.cVal i := by
  rw [h.cVal_eq_b hinp i]
  have := (kind_of_layCase_comparable (h.case_eq ▸ hcase)).2 i
  exact mul_pos this (h.sv_pos hinp i)

/-- **A certified plan exists at the comparable calibrated exit.** -/
theorem compPlan_exists (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    (h : st.Core V inp) (hcase : st.case = .comparable)
    (hcal : ∀ i, st.Dhat inp.G i ≤ C_cal * st.mode.t_trig k * st.cVal i) :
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
      (fun _ => false)) st.M i ≤ C_cal * ypow k 415 := by
    intro i
    rw [← h.front_eq hk, ← h.d_eq, hphys0, rowShortfall_div _ _ hc, div_le_iff₀ (hc i)]
    have := hcal i
    rw [hmode] at this
    exact (le_max_left _ _).trans this
  have hnum := comp_num hk hnfk
  rw [← lastQ_eq, ← lastEta_eq, ← hPq, ← hPη] at hnum
  have hfloor := comp_floor (k := k) hk
  rw [← lastEta_eq, ← hPη] at hfloor
  have hη : 0 < st.P.η := st.P.hη_pos
  obtain ⟨e, pl, hsc, hcert⟩ := comp_cert hinp hj hj₀ hpub hnf st.cVal hc st.baseC st.PC st.QC
    hcls hη hrange hzq h.matching hshort hnum hfloor
  refine ⟨e, pl, fun a l => ?_, hcert⟩
  rw [hsc a l, ← h.front_eq hk, ← h.d_eq]

end CalSpec

/-! ## Part 9: Budgets and the calibrated exits -/

/-- Constant of the query bound of the layout stage. -/
noncomputable def C_w_enc_lay : ℝ := 10 ^ 6

section Budget

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The incidence budget `A_H` of the last scale. -/
noncomputable abbrev AH (K : ℕ) : ℝ := GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)

lemma K_le_AH (hinp : inp.Valid j₀ V) : (K : ℝ) ≤ AH K :=
  OracleEncBotFull.K_le_budgetA_last (TK.cutoff_25600_le_K_0_trial.trans hinp.K_cutoff)

lemma k_le_AH (hinp : inp.Valid j₀ V) : (k : ℝ) ≤ AH K :=
  le_trans (by exact_mod_cast hinp.k_le) (K_le_AH hinp)

lemma one_le_AH (hinp : inp.Valid j₀ V) : 1 ≤ AH K := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  exact le_trans (by exact_mod_cast hk) (k_le_AH hinp)

lemma act_le_AH (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    (inp.activeEdges.card : ℝ) ≤ 601 * AH K := by
  have h := hinp.audience
  rw [hj, Nat.add_sub_cancel] at h
  unfold C_aud at h
  exact h

lemma kmH_le_AH (hinp : inp.Valid j₀ V) : ((k * OracleEncBotFull.mH K : ℕ) : ℝ) ≤ 2 * AH K :=
  OracleEncBotFull.k_mul_mH_le (TK.cutoff_25600_le_K_0_trial.trans hinp.K_cutoff) hinp.k_le

/-- `C_w A_H` is at most the last-scale budget. -/
lemma CAH_le (hj : inp.j = GlobalComplexity.levelsH K + 1) {C_w : ℝ}
    (hCw : 0 ≤ C_w) : C_w * AH K ≤ levelWorkBudget C_w K inp.j := by
  rw [hj]; exact OracleEncBotFull.C_w_mul_budgetA_le hCw K

/-- A count of at most `c A_H` queries fits a fraction `f` of the budget once `c ≤ f C_w`. -/
lemma fits_budget (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {C_w c f x : ℝ} (hCw : 0 ≤ C_w) (hf : 0 ≤ f) (hx : x ≤ c * AH K) (hc : c ≤ f * C_w) :
    x ≤ f * levelWorkBudget C_w K inp.j := by
  have hA : 0 ≤ AH K := le_trans zero_le_one (one_le_AH hinp)
  have h1 := CAH_le hj hCw
  calc x ≤ c * AH K := hx
    _ ≤ f * C_w * AH K := mul_le_mul_of_nonneg_right hc hA
    _ = f * (C_w * AH K) := by ring
    _ ≤ f * levelWorkBudget C_w K inp.j := mul_le_mul_of_nonneg_left h1 hf

end Budget

section Exits

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

/-- **The comparable calibrated exit returns a verified outcome** within a quarter of the
budget. -/
theorem compCallback_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (h : st.Core V inp)
    (hcase : st.case = .comparable)
    (hcal : ∀ i, st.Dhat inp.G i ≤ C_cal * st.mode.t_trig k * st.cVal i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (compCallback inp st) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  have hex := compPlan_exists hinp hj hj₀ hpub h hcase hcal
  have hcond : 0 < k ∧ ∃ e pl, CompPlan inp st e pl := ⟨hk, hex⟩
  obtain ⟨hkind, -⟩ := kind_of_layCase_comparable (h.case_eq ▸ hcase)
  have hne : st.stock.kind ≠ .equal := by rw [hkind]; simp
  have hc := h.cVal_pos_of_comparable hinp hcase
  have hcmp : st.cmp = true := h.cmp_iff.mpr hcase
  have hmode : st.mode.t_trig k = ypow k 415 := by rw [h.mode_eq, hcase]; rfl
  have hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i := by
    intro i
    have h1 := (le_max_left _ _).trans (hcal i)
    rw [hmode] at h1
    have h2 := ccal_comp_le hk
    have h3 := a_tol_last hinp hj
    have h4 := (hc i).le
    have : C_cal * ypow k 415 * st.cVal i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i :=
      mul_le_mul_of_nonneg_right (h2.trans h3) h4
    exact h1.trans this
  unfold compCallback
  rw [dite_eq_left hcond]
  set e := hcond.2.choose with he
  set pl := hcond.2.choose_spec.choose with hpl_def
  have hpl : CompPlan inp st e pl := hcond.2.choose_spec.choose_spec
  have hspec := payLast_spec C_w hCw0 hinp hj (compPayLay_valid hinp h hne hc hD hcond.1 e)
    (comp_scOK h hcmp hc hpl hcond.1) hpl.2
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

/-- Merging a held slot into the depot's holding. -/
lemma SlotCover.merge {W C : CakeSlot} {g : Fin k → List CakeSlot} (h : SlotCover W g [C])
    (d : Fin k) : SlotCover W (fun t => g t ++ if t = d then [C] else []) [] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [TK.slotListSet_singleton] at h4 h5
  have hset : ∀ t, TK.slotListSet (g t ++ if t = d then [C] else []) =
      TK.slotListSet (g t) ∪ (if t = d then C.toSet else ∅) := by
    intro t
    rw [TK.slotListSet_append]
    split_ifs <;> simp [TK.slotListSet]
  refine ⟨fun t => ?_, List.Pairwise.nil, fun t t' htt => ?_, fun t => ?_, ?_⟩
  · refine pwDisj_append_iff.mpr ⟨h1 t, ?_, ?_⟩
    · split_ifs
      · exact List.pairwise_singleton _ _
      · exact List.Pairwise.nil
    · split_ifs
      · rw [TK.slotListSet_singleton]; exact h4 t
      · simp [TK.slotListSet]
  · show Disjoint (TK.slotListSet _) (TK.slotListSet _)
    rw [hset t, hset t']
    by_cases ht : t = d <;> by_cases ht' : t' = d
    · exact absurd (ht.trans ht'.symm) htt
    · rw [ite_eq_left ht, ite_eq_right ht', Set.union_empty]
      exact Disjoint.union_left (h3 htt) (h4 t').symm
    · rw [ite_eq_right ht, ite_eq_left ht', Set.union_empty]
      exact Disjoint.union_right (h3 htt) (h4 t)
    · rw [ite_eq_right ht, ite_eq_right ht', Set.union_empty, Set.union_empty]
      exact h3 htt
  · simp [TK.slotListSet]
  · simp only [TK.slotListSet_nil, Set.union_empty]
    rw [← h5]
    ext z
    simp only [hset, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨t, hz | hz⟩
      · exact Or.inl ⟨t, hz⟩
      · split_ifs at hz
        · exact Or.inr hz
        · exact absurd hz (Set.notMem_empty z)
    · rintro (⟨t, hz⟩ | hz)
      · exact ⟨t, Or.inl hz⟩
      · exact ⟨d, Or.inr (by simp [hz])⟩

/-- **The null-reserve calibrated exit returns a verified outcome** (no queries). -/
theorem nullCallback_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (h : st.Core V inp)
    (hcase : st.case = .nullRes) (hCw0 : 0 ≤ C_w)
    (hcal : ∀ i, st.Dhat inp.G i ≤ C_cal * st.mode.t_trig k * st.cVal i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (nullCallback inp st) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hne, i₀, hi₀⟩ := null_of_layCase_nullRes (h.case_eq ▸ hcase)
  have hmode : st.mode.t_trig k = ypow k 415 := by rw [h.mode_eq, hcase]; rfl
  have hD : ∀ i, st.D inp.G 0 i ≤ a_tol TK.A_trial k inp.j / k * st.cVal i := by
    intro i
    have h1 := (le_max_left _ _).trans (hcal i)
    rw [hmode] at h1
    have h2 := ccal_comp_le hk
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
  · refine .pure ⟨by simpa using hbud, savedAcct_valid hinp h hne hD, ?_, ?_⟩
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

end Exits

/-! ## Part 10: The cuts and the readings -/

section CutSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- A permuted consecutive partition is a grant partition. -/
lemma grantPart_of_cons {hk : 1 ≤ k} {X : CakeSlot} {out : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X out) (hU : ⋃ t, (out t).toSet = X.toSet)
    (σ : Equiv.Perm (Fin k)) : OracleLastEnclosed.IsGrantPartition X (fun t => out (σ t)) := by
  refine ⟨fun t => hP.subset_shell (σ t), fun t t' htt => hP.pairwise_disjoint
    (σ.injective.ne htt), ?_⟩
  rw [← hU]
  exact Equiv.iSup_comp (g := fun t => (out t).toSet) σ

/-- What the cuts guarantee. -/
def CutsOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (svR : ℝ) (cu : Cuts k) : Prop :=
  OracleLastEnclosed.IsGrantPartition (atom S .baseR) cu.base ∧
    (∀ a, OracleLastEnclosed.IsGrantPartition (atom S (.sp (tI a))) (cu.sg a)) ∧
    (∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
      fun i => cu.sg a (shOrd hk inp.depot i)) ∧
    (∀ a, OracleLastEnclosed.IsGrantPartition (atom S (.sp (wI a))) (cu.wg a)) ∧
    (∀ a t, inp.mval V inp.r_ref (cu.sg a t).toSet = P.F / k * svR) ∧
    (∀ a t, inp.mval V inp.r_ref (cu.wg a t).toSet = P.F / k * svR)

/-- **The cuts.** The reference buyer cuts the base remainder, the two shells and the two working
slots with `5 (k - 1)` cut queries. -/
theorem cutTree_spec (hk : 1 ≤ k) {sv : Fin k → ℝ}
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (tgtB : Fin k → ℝ) (htgt0 : ∀ t, 0 ≤ tgtB t)
    (htgtS : ∑ t, tgtB t = 1 - (P.totalCutCount : ℝ) * P.F) :
    RWTree.Spec V (CutsOK V inp hk S (sv inp.r_ref)) (5 * (k - 1))
      (cutTree inp hk S tgtB (sv inp.r_ref)) := by
  have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  set svR := sv inp.r_ref
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * svR := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  have hF0 : 0 ≤ P.F := by unfold StockParams.F; unfold stockSlotValF; positivity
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
  have hq0 : ∀ _t : Fin k, 0 ≤ P.F / k * svR := fun _ => by
    have := (hpos inp.r_ref).le; positivity
  have hbaseS : ∑ t, tgtB t * svR = (V (refR inp)).val (atom S .baseR).toSet := by
    rw [← Finset.sum_mul, htgtS, hraw]
    show _ = (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      S.baseRemainder.toSet * svR
    rw [← hPr, hS.hBaseRemRef]
  have hb0 : ∀ t, 0 ≤ tgtB t * svR := fun t => mul_nonneg (htgt0 t) (hpos _).le
  have hbud : (k - 1) + ((k - 1) + ((k - 1) + ((k - 1) + (k - 1)))) = 5 * (k - 1) := by ring
  rw [← hbud]
  unfold cutTree
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk hb0 hbaseS).bind
    fun base ⟨hbP, _⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 4)).bind
    fun sh0 ⟨h0P, h0U, h0V⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 5)).bind
    fun sh1 ⟨h1P, h1U, h1V⟩ => ?_
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk hq0 (hqF 0)).bind
    fun w0 ⟨hw0P, hw0V⟩ => ?_
  refine (OracleLastEnclosed.cutGrantSlots_spec V (refR inp) _ _ hk hq0 (hqF 1)).map
    fun w1 ⟨hw1P, hw1V⟩ => ?_
  have hinv : ∀ (out : Fin k → CakeSlot), (fun i => out (shOrd hk inp.depot (shOrd hk inp.depot i))) = out := by
    intro out; funext i; unfold shOrd; rw [Equiv.swap_apply_self]
  refine ⟨hbP, fun a => ?_, fun a => ?_, fun a => ?_, fun a t => ?_, fun a t => ?_⟩
  · fin_cases a
    · exact grantPart_of_cons h0P h0U _
    · exact grantPart_of_cons h1P h1U _
  · fin_cases a
    · show IsConsecutiveShellPartition hk _ fun i => sh0 (shOrd hk inp.depot (shOrd hk inp.depot i))
      rw [hinv]; exact h0P
    · show IsConsecutiveShellPartition hk _ fun i => sh1 (shOrd hk inp.depot (shOrd hk inp.depot i))
      rw [hinv]; exact h1P
  · fin_cases a
    · exact hw0P
    · exact hw1P
  · fin_cases a
    · exact h0V _
    · exact h1V _
  · fin_cases a
    · exact hw0V t
    · exact hw1V t

end CutSpec

section Targets

variable {k : ℕ}

lemma sum_baseFrac (hk : 1 ≤ k) (F φ vR : ℝ) (p : Fin k → ℝ) {nf : ℕ} (sQ : Fin nf → Fin k)
    (d : Fin k) : ∑ t, baseFrac F φ vR p sQ d t = vR := by
  have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  unfold baseFrac
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk0]
  ring

lemma baseTgt_props (hk : 1 ≤ k) (F φ : ℝ) {vR : ℝ} (hvR : 0 ≤ vR) (p : Fin k → ℝ) {nf : ℕ}
    (sQ : Fin nf → Fin k) (d : Fin k) :
    (∀ t, 0 ≤ baseTgt F φ vR p sQ d t) ∧ ∑ t, baseTgt F φ vR p sQ d t = vR := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold baseTgt
  split_ifs with hall
  · exact ⟨hall, sum_baseFrac hk F φ vR p sQ d⟩
  · refine ⟨fun _ => div_nonneg hvR hk0.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Targets

section ReadCost

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma sum_map_flatMap_pair {α : Type} (l : List α) (X Y : α → CakeSlot) (a b : α → Fin k)
    (f : CakeSlot × Fin k → ℕ) :
    ((l.flatMap fun s => [(X s, a s), (Y s, b s)]).map f).sum =
      (l.map fun s => f (X s, a s) + f (Y s, b s)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      ring

/-- The readers of a title are at most `k`. -/
lemma card_R_le (inp : EnclosedLevelInput n K k) (t : Fin k) :
    ((inp.G.readers t).image inp.reader).card ≤ k :=
  Finset.card_image_le.trans ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)

/-- The weighted entry count of a layout, for any weights bounded by `k` and by `1` at the depot. -/
lemma layOf_weight_le {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (W : CakeSlot)
    (d : Fin k) (base sg wg : Fin k → CakeSlot) (a : Fin 2) (sP sQ : Fin S.numForeground → Fin k)
    (R : Fin k → ℕ) (hRd : R d ≤ 1) (hRk : ∀ t, R t ≤ k) {E : ℕ} (hsum : ∑ t, R t ≤ E) :
    ((layOf S W d base sg wg a sP sQ).map fun x => R x.2).sum ≤
      5 * E + 6 + 2 * S.numForeground * k + (lo S W).length := by
  unfold layOf
  simp only [List.map_append, List.sum_append]
  have hg : ∀ g : Fin k → CakeSlot, ((grantLay g).map fun x => R x.2).sum = ∑ t, R t := by
    intro g
    unfold grantLay
    rw [List.map_map, Fin.sum_univ_def]
    rfl
  have hh : ((homeLay S).map fun x => R x.2).sum = 2 * ∑ t, R t := by
    unfold homeLay
    rw [sum_map_flatMap_pair, Finset.mul_sum, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only; ring
  have hp : ((parkLay S d a).map fun x => R x.2).sum = 6 * R d := by
    simp [parkLay, parkIdx]
    ring
  have harm : ((armLay S sP sQ).map fun x => R x.2).sum ≤ 2 * S.numForeground * k := by
    unfold armLay
    rw [sum_map_flatMap_pair, ← Fin.sum_univ_def]
    calc ∑ s, (R (sP s) + R (sQ s)) ≤ ∑ _s : Fin S.numForeground, (k + k) :=
          Finset.sum_le_sum fun s _ => Nat.add_le_add (hRk _) (hRk _)
      _ = 2 * S.numForeground * k := by simp; ring
  have hlo : ((loLay S W d).map fun x => R x.2).sum ≤ (lo S W).length := by
    unfold loLay
    rw [List.map_map]
    have : ((lo S W).map ((fun x : CakeSlot × Fin k => R x.2) ∘ fun X => (X, d))) =
        (lo S W).map fun _ => R d := rfl
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
    nlinarith
  rw [hg, hg, hg, hh, hp]
  omega

/-- **Reading a layout on its open edges.** Each title's holding is read once per distinct reader,
and the depot has one. -/
theorem readCost_layOf_le (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (W : CakeSlot)
    (base sg wg : Fin k → CakeSlot) (a : Fin 2) (sP sQ : Fin S.numForeground → Fin k) :
    readCost inp (layOf S W inp.depot base sg wg a sP sQ).hold ≤
      5 * (k + inp.activeEdges.card) + 6 + 2 * S.numForeground * k + (lo S W).length := by
  unfold readCost
  rw [OLay.sum_hold_length_mul]
  exact layOf_weight_le S W inp.depot base sg wg a sP sQ
    (fun t => ((inp.G.readers t).image inp.reader).card)
    (OracleEncBotFull.depot_readers_card_le_one hinp hj₀) (card_R_le inp)
    (OracleEncBotStep2.sum_image_readers_le inp)

end ReadCost

section CalStage

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- What the calibration stage records. -/
def CalPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : Prop :=
  (layCase S = .fine →
    CalOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V Finset.univ
      S.specialSlots.calHostZ S.bVal zc ∧ zc.2.isSome) ∧
  (layCase S ≠ .fine → zc.2 = none)

lemma δS_eq_lastDelta (k : ℕ) : δS k = OracleLastStep1.lastDelta k := by
  rw [lastDelta_eq]; unfold δS; rw [yp_def, ypow_def]

/-- **Lemma C.3 on all buyers** within `3 k` queries. -/
theorem calStage_spec {sv : Fin k → ℝ}
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPk : P.k = k) (hδ : P.δ_raw = OracleLastStep1.lastDelta k) (hk : 1 ≤ k)
    (hres : ∀ i, S.bVal i ≤ τR k) :
    RWTree.Spec V (CalPost V inp sv S) (3 * k) (calStage inp sv S) := by
  classical
  unfold calStage
  split_ifs with hfine
  · obtain ⟨-, hb⟩ := kind_of_layCase_fine hfine
    have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
        inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal hpos i X
    have hbud : k + 2 * k = 3 * k := by ring
    rw [← hbud]
    refine (OracleDenseStockPrelim.readRows_spec V inp.reader _).bind fun zRaw hz => ?_
    have hfit : ∀ i ∈ (Finset.univ : Finset (Fin k)), zRaw i / sv i =
        (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i
          S.specialSlots.calHostZ.toSet ∧
        S.bVal i ≤ zRaw i / sv i := by
      intro i _
      have e : zRaw i / sv i = (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i
          S.specialSlots.calHostZ.toSet := by
        rw [hz i, hnv]; rfl
      refine ⟨e, ?_⟩
      rw [e]
      obtain ⟨r, -, hr⟩ := sp_eq_pub hS 7
      have hcal : S.specialSlots.calHostZ = S.publicStock r := hr
      rw [hcal]
      have h1 := hS.hPubFTest r i
      have h2 := τR_le_F hk
      have h3 := hres i
      have hF : P.F = OracleDensePrelim.Fm k := by unfold StockParams.F; rw [hPk, stockF_eq]
      rw [hF, hδ, ← δS_eq_lastDelta] at h1
      have hFpos := OracleDensePrelim.Fm_pos hk
      have h4 := (abs_le.mp h1).1
      linarith
    refine (spec_cutCalibrationPrefixTree _ V (Fintype.card_fin k) Finset.univ inp.r_ref
      (Finset.mem_univ _) S.specialSlots.calHostZ (fun i => zRaw i / sv i) S.bVal
      (fun i _ => hb i) hfit).map fun res hres' => ?_
    obtain ⟨r1, r2, r3, r4, r5, -, r7, r8⟩ := hres'
    refine ⟨fun _ => ⟨⟨fun i => (hfit i (Finset.mem_univ _)).1, fun _ => rfl, ?_⟩, rfl⟩,
      fun h => absurd hfine h⟩
    intro res' hres''
    simp only [Option.mem_def, Option.some.injEq] at hres''
    subst hres''
    exact ⟨r1, r2, r3, r4, r5, fun hp i hi => (r7 hp i hi).2, r8⟩
  · exact .pure ⟨fun h => absurd h hfine, fun _ => rfl⟩

end CalStage

/-! ## Part 11: The specification of the layout stage -/

section Assembly

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The calibrated exit of every case but the fine one returns a verified outcome.** -/
theorem calibratedOf_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) {st : EncLayReady n K k}
    (h : st.Core V inp) :
    ∀ C0, st.C_opt = some C0 → st.calPassed = true → st.case ≠ .fine →
      (∀ i, st.Dhat inp.G i ≤ C_cal * st.mode.t_trig k * st.cVal i) →
      SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Sem C_w V inp) (calibratedOf inp st) := by
  intro C0 hC0 _ hnf hcal
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  unfold calibratedOf
  split
  · next hc => exact compCallback_spec hCw hinp hj hj₀ hpub h hc hcal
  · next hc => exact nullCallback_spec hinp hj h hc hCw0 hcal
  · next hc1 hc2 =>
      exfalso
      cases hcs : st.case
      · have hkind := (layCase_equal_iff st.stock).mp (h.case_eq ▸ hcs)
        rw [h.C_opt_eq, ite_eq_left hkind] at hC0
        cases hC0
      · exact hc2 hcs
      · exact hc1 hcs
      · exact hnf hcs

/-- The recorded facts do not depend on the calibrated exit. -/
lemma core_mkReady {st₀ : EncLayReady n K k} {A0 A1 : Fin k → Fin k → ℝ}
    (h : ({ st₀ with A := ![A0, A1] } : EncLayReady n K k).Core V inp) :
    (mkReady inp st₀ A0 A1).Core V inp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩

/-- The hand-off with tables and calibrated exit is valid once its recorded facts are. -/
theorem mkReady_valid {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) {st₀ : EncLayReady n K k}
    {A0 A1 : Fin k → Fin k → ℝ} (h : ({ st₀ with A := ![A0, A1] } : EncLayReady n K k).Core V inp) :
    (mkReady inp st₀ A0 A1).Valid C_w V inp :=
  ⟨core_mkReady h, fun C0 h1 h2 h3 h4 =>
    calibratedOf_spec (st := ({ st₀ with A := ![A0, A1] } : EncLayReady n K k)) hCw hinp hj hj₀
      hpub h C0 h1 h2 h3 h4⟩

end Assembly

section LayStage

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The read bound of one layout. -/
noncomputable def readBound (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : ℕ :=
  5 * (k + inp.activeEdges.card) + 6 + 2 * S.numForeground * k + (lo S inp.W_slot).length

/-- **The recorded facts of the constructed hand-off.** -/
theorem core_of_parts (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {hm1 : 1 ≤ OracleEncBotFull.mH K}
    {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S)
    (hres : ∀ i, S.bVal i ≤ τR k) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    {cu : Cuts k} (hcu : CutsOK V inp hk S (sv inp.r_ref) cu) {A0 A1 : Fin k → Fin k → ℝ}
    (hA0 : A0 = gTable V inp
      ((mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu : EncLayReady n K k).hold 0))
    (hA1 : A1 = gTable V inp
      ((mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu : EncLayReady n K k).hold 1)) :
    ({ (mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu : EncLayReady n K k) with
      A := ![A0, A1] } : EncLayReady n K k).Core V inp := by
  have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
      inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal hpos i X
  refine ⟨rfl, rfl, hsv, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hS, rfl, rfl, hres, rfl,
    fun i => ?_, hcu.1, hcu.2.1, fun a _ => hcu.2.2.1 a, hcu.2.2.2.1, hcu.2.2.2.2.1,
    hcu.2.2.2.2.2, decide_eq_true_iff, fun _ => rfl, rfl,
    BipOpenGraph.mem_perfectMatchings.mp (OracleDensePrelim.optMatch_spec hinp _).1,
    fun a i t hit => ?_, hfg, hzc.1, hzc.2, rfl⟩
  · show S.bVal i * sv i = inp.mval V i S.C0.toSet
    rw [hS.hbVal i, hnv, div_mul_cancel₀ _ (hpos i).ne']
  · fin_cases a
    · show A0 i t = _
      rw [hA0]
      unfold gTable
      rw [ite_eq_left hit]
      rfl
    · show A1 i t = _
      rw [hA1]
      unfold gTable
      rw [ite_eq_left hit]
      rfl

/-- **The layout stage** returns a valid hand-off. -/
theorem layStage_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S)
    (hres : ∀ i, S.bVal i ≤ τR k) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc) :
    RWTree.Spec V (EncLayOutcome.Valid C_w V inp)
      ((lo S inp.W_slot).length * ({refR inp} : Finset (Fin n)).card +
        (5 * (k - 1) + (readBound inp S + readBound inp S)))
      (layStage inp hk sv S fg zc) := by
  have hvR : 0 ≤ 1 - ((OracleEncBotFull.encStockP inp hm1 hmk).totalCutCount : ℝ) *
      (OracleEncBotFull.encStockP inp hm1 hmk).F := by
    have h1 := hS.hBaseRemRef
    have h2 := hS.hBaseRemPos
    rw [h1] at h2
    exact h2.le
  unfold layStage
  refine (TK.evalSlotListOnFinset_spec V (lo S inp.W_slot) {refR inp}).bind fun fLo _ => ?_
  have htgt := baseTgt_props hk (OracleEncBotFull.encStockP inp hm1 hmk).F
    (fLo (refR inp) / sv inp.r_ref) hvR
    (inp.G.minSubsidy (OracleDensePrelim.normTable inp sv)
      (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv)))
    (fun s => if layCase S = .comparable then frontOf inp hk sv S fg s else inp.depot) inp.depot
  refine (cutTree_spec hk hpos hS rfl _ htgt.1 htgt.2).bind fun cu hcu => ?_
  set st₀ : EncLayReady n K k := mkReady0 inp sv S fg zc (frontOf inp hk sv S fg) cu with hst₀
  have hpw : ∀ a t, PwDisj (st₀.hold a t) := by
    intro a t
    have hc := OracleEncBotLay.layOf_cover (d := inp.depot) hS hcu.1 (hcu.2.1 a) (hcu.2.2.2.1 a)
      (fun _ => inp.depot) st₀.siteQ
    exact OLay.hold_pw (pwDisj_append_iff.mp hc.1).1 t
  have hrc : ∀ a, readCost inp (st₀.hold a) ≤ readBound inp S := fun a =>
    readCost_layOf_le hinp hj₀ S inp.W_slot cu.base (cu.sg a) (cu.wg a) a _ _
  refine ((readHold_spec V inp (hpw 0)).mono_budget (hrc 0)).bind fun A0 hA0 => ?_
  refine ((readHold_spec V inp (hpw 1)).mono_budget (hrc 1)).map fun A1 hA1 => ?_
  exact mkReady_valid hCw hinp hj hj₀ hpub
    (core_of_parts hinp hk hsv hpos hS hres hfg hzc hcu hA0 hA1)

end LayStage

section Main

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma qS_eq_lastQ (k : ℕ) : qS k = OracleLastStep1.lastQ k := by
  rw [lastQ_eq]; unfold qS; rw [yp_def, ypow_def]

/-- **An excessive reserve reading is a discrepancy** with the cutoff attainer (Section F.2). -/
theorem reserve_disc_sem' {C_w : ℝ} (hk : 1 ≤ k) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hq : P.q = OracleLastStep1.lastQ k) (hδ : P.δ_raw = OracleLastStep1.lastDelta k)
    {i : Fin k} (hi : τR k < S.bVal i) :
    (EnclosedLevelOutcome.discrepancy S.C0 i (attainer hk S)).Sem C_w V inp := by
  have hbv : ∀ a, S.bVal a = inp.mval V a S.C0.toSet / inp.mval V a inp.W_slot.toSet := by
    intro a; rw [hS.hbVal a, OracleEncBotStep1.stockBank_normVal hpos, hsv]
  have hne : S.kind ≠ .equal := by
    intro heq
    have h0 := (hS.hEqual heq).2.1
    rw [hS.hbVal i, h0, EntranceBank.normVal_empty] at hi
    exact absurd hi (not_lt.mpr (τR_pos hk).le)
  obtain ⟨-, -, -, ⟨iat, -, hiat⟩⟩ := hS.hNonemptyCutoff hne
  have hatt : S.bVal (attainer hk S) ≤ S.bVal iat :=
    (Classical.choose_spec (Finset.exists_min_image Finset.univ S.bVal
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 iat (Finset.mem_univ _)
  have hgap := attainer_gap hk
  rw [hq, hδ, ← qS_eq_lastQ, ← δS_eq_lastDelta] at hiat
  refine ⟨(C0_sub_Wc hS).trans hS.hWcSub, ?_⟩
  rw [← hbv, ← hbv, ← OracleDensePrelim.δt_eq]
  have hδt := OracleDensePrelim.δt_pos hk
  rw [abs_of_pos (by linarith)]
  linarith

/-- The arm count is at most the stock size `m_H`. -/
lemma nf_le_mH {sv : Fin k → ℝ} {hm1 : 1 ≤ OracleEncBotFull.mH K}
    {hmk : OracleEncBotFull.mH K ≤ k} {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) :
    S.numForeground ≤ OracleEncBotFull.mH K := by
  by_cases heq : S.kind = .equal
  · rw [(hS.hEqual heq).2.2.1]; exact Nat.zero_le _
  · rw [(hS.hNonemptyCutoff heq).2.2.1]; exact le_rfl

/-- **After the stock.** -/
theorem afterStock_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) :
    RWTree.Spec V (EncLayOutcome.Valid C_w V inp)
      (inp.numCls * (S.numForeground * 2) + (3 * k +
        ((lo S inp.W_slot).length * ({refR inp} : Finset (Fin n)).card +
          (5 * (k - 1) + (readBound inp S + readBound inp S)))))
      (afterStock inp hk sv S) := by
  classical
  have hpos : ∀ a, 0 < sv a := fun a => by rw [hsv]; exact hinp.mval_pos a
  unfold afterStock
  split_ifs with hx
  · exact .pure (reserve_disc_sem' (C_w := C_w) hk hsv hpos hS rfl rfl (Classical.choose_spec hx))
  · have hres : ∀ i, S.bVal i ≤ τR k := fun i => by
      push Not at hx; exact hx i
    refine (readArms_spec V inp S).bind fun fgC hfgC => ?_
    refine (calStage_spec hpos hS rfl rfl hk hres).bind fun zc hzc => ?_
    refine layStage_spec hCw hinp hj hj₀ hpub hk hsv hpos hS hres (fun i s => ?_) hzc
    rw [hfgC]; rfl

/-- The number of queries of the layout stage. -/
lemma total_queries_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ k + 4000 * k * OracleEncBotFull.mH K + 6 * (k + inp.activeEdges.card) + 6 * k)
    (hq₂ : q₂ ≤ inp.numCls * (S.numForeground * 2) + (3 * k +
        ((lo S inp.W_slot).length * ({refR inp} : Finset (Fin n)).card +
          (5 * (k - 1) + (readBound inp S + readBound inp S))))) :
    q₁ + q₂ ≤ 4012 * (k * OracleEncBotFull.mH K) + 37 * k + 16 * inp.activeEdges.card + 45 := by
  have hnc : inp.numCls ≤ k := OracleDenseC2Prelim.numCls_le hinp
  have hnf := nf_le_mH hS
  have hlo := lo_length S inp.W_slot
  have hcard : ({refR inp} : Finset (Fin n)).card = 1 := Finset.card_singleton _
  rw [hcard] at hq₂
  unfold readBound at hq₂
  have h1 : inp.numCls * (S.numForeground * 2) ≤ k * (OracleEncBotFull.mH K * 2) :=
    Nat.mul_le_mul hnc (Nat.mul_le_mul_right 2 hnf)
  have h2 : S.numForeground * k ≤ OracleEncBotFull.mH K * k := Nat.mul_le_mul_right k hnf
  have h3 : OracleEncBotFull.mH K ≤ k * OracleEncBotFull.mH K := Nat.le_mul_of_pos_left _ hk
  have e1 : 4000 * k * OracleEncBotFull.mH K = 4000 * (k * OracleEncBotFull.mH K) := by ring
  have e2 : 2 * S.numForeground * k = 2 * (S.numForeground * k) := by ring
  have e3 : k * (OracleEncBotFull.mH K * 2) = 2 * (k * OracleEncBotFull.mH K) := by ring
  have e4 : OracleEncBotFull.mH K * k = k * OracleEncBotFull.mH K := by ring
  rw [e1] at hq₁
  rw [e2] at hq₂
  rw [e3] at h1
  rw [e4] at h2
  omega

/-- **Specification of the enclosed last-scale layout stage** (Lemma C.5 at `j = H + 1`). Every
run returns a verified outcome, or a valid hand-off whose calibrated exit is verified, within half
of `levelWorkBudget C_w K inp.j` queries, for `C_w ≥ C_w_enc_lay`. -/
theorem runEncBotLay_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Valid C_w V inp) (runEncBotLay inp) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  have hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k :=
    ⟨OracleEncBotFull.one_le_mH (hk.trans hinp.k_le), OracleEncBotFull.mH_le_k hinp.K_lt⟩
  have hfit : ∀ q : ℕ,
      q ≤ 4012 * (k * OracleEncBotFull.mH K) + 37 * k + 16 * inp.activeEdges.card + 45 →
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro q hq
    have hqR : (q : ℝ) ≤ 4012 * ((k * OracleEncBotFull.mH K : ℕ) : ℝ) + 37 * k +
        16 * (inp.activeEdges.card : ℝ) + 45 := by exact_mod_cast hq
    refine fits_budget hinp hj hCw0 (by norm_num) (c := 18000) ?_
      (by unfold C_w_enc_lay at hCw; linarith)
    have h1 := kmH_le_AH hinp
    have h2 := k_le_AH hinp
    have h3 := act_le_AH hinp hj
    have h4 := one_le_AH hinp
    linarith
  unfold runEncBotLay
  rw [dite_eq_left hm]
  refine (OracleEncBotFull.runEncStock_spec C_w hinp hj₀ hm.1 hm.2).bind
    fun out q₁ ⟨hq₁, hpost⟩ => ?_
  cases out with
  | inl o =>
      refine .pure ⟨hfit _ ?_, hpost.1⟩
      have e1 : 4000 * k * OracleEncBotFull.mH K = 4000 * (k * OracleEncBotFull.mH K) := by ring
      rw [e1] at hq₁
      omega
  | inr p =>
      obtain ⟨hsv, hS⟩ := hpost
      refine (SpecDep.of_spec (afterStock_spec hCw hinp hj hj₀ hpub (hm.1.trans hm.2) hsv hS)).mono
        fun out q₂ ⟨hv, hq₂⟩ => ⟨hfit _ (total_queries_le hinp hk hS hq₁ hq₂), hv⟩

end Main

/-! ## Part 12: Where the pieces sit, for the audit -/

section Placement

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : EncLayReady n K k}

lemma EncLayReady.Core.mem_hold_of (h : st.Core V inp) {a : Fin 2} {x : CakeSlot × Fin k}
    (hx : x ∈ layOf st.stock inp.W_slot st.d st.base (st.sg a) (st.wg a) a (fun _ => st.d)
      st.siteQ) : x.1 ∈ st.hold a x.2 := by
  unfold EncLayReady.hold
  rw [h.lay_eq]
  exact OLay.mem_hold hx

/-- The grant of `W_a` at title `t` sits at `t` in layout `a`. -/
theorem EncLayReady.Core.wg_mem (h : st.Core V inp) (a : Fin 2) (t : Fin k) :
    st.wg a t ∈ st.hold a t :=
  h.mem_hold_of (x := (st.wg a t, t)) (by simp [layOf, grantLay])

/-- The shell grant of `T_a` at title `t` sits at `t` in layout `a`. -/
theorem EncLayReady.Core.sg_mem (h : st.Core V inp) (a : Fin 2) (t : Fin k) :
    st.sg a t ∈ st.hold a t :=
  h.mem_hold_of (x := (st.sg a t, t)) (by simp [layOf, grantLay])

/-- The base grant of title `t` sits at `t` in either layout. -/
theorem EncLayReady.Core.base_mem (h : st.Core V inp) (a : Fin 2) (t : Fin k) :
    st.base t ∈ st.hold a t :=
  h.mem_hold_of (x := (st.base t, t)) (by simp [layOf, grantLay])

/-- Both home backups of title `t` sit at `t` in either layout. -/
theorem EncLayReady.Core.home_mem (h : st.Core V inp) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    st.stock.homeBackup (t, b) ∈ st.hold a t := by
  refine h.mem_hold_of (x := (atom st.stock (.home t b), t)) ?_
  have hm : (atom st.stock (.home t b), t) ∈ homeLay st.stock := by
    refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
    rcases fin2_cases b with rfl | rfl <;> simp
  simp [layOf, hm]

/-- The whole special slots parked at the depot in layout `a`: the other layout's working slot
and shell, the anchor host, the two spares and the calibration host. -/
theorem EncLayReady.Core.parked_mem (h : st.Core V inp) (a : Fin 2) {i : Fin 8}
    (hi : AIdx.sp i ∈ parkIdx k st.stock.numForeground a) :
    st.stock.specialSlots.slotAt i ∈ st.hold a st.d := by
  refine h.mem_hold_of (x := (atom st.stock (.sp i), st.d)) ?_
  have hm : (atom st.stock (.sp i), st.d) ∈ parkLay st.stock st.d a :=
    List.mem_map.mpr ⟨_, hi, rfl⟩
  simp [layOf, hm]

theorem EncLayReady.Core.other_whole (h : st.Core V inp) (a : Fin 2) :
    st.stock.specialSlots.slotAt (wI a.rev) ∈ st.hold a st.d ∧
      st.stock.specialSlots.slotAt (tI a.rev) ∈ st.hold a st.d ∧
      st.stock.specialSlots.anchorHost ∈ st.hold a st.d ∧
      st.stock.specialSlots.spare1 ∈ st.hold a st.d ∧
      st.stock.specialSlots.spare2 ∈ st.hold a st.d ∧
      st.stock.specialSlots.calHostZ ∈ st.hold a st.d := by
  refine ⟨?_, ?_, h.parked_mem a (i := 6) (by simp [parkIdx]),
    h.parked_mem a (i := 2) (by simp [parkIdx]), h.parked_mem a (i := 3) (by simp [parkIdx]),
    h.parked_mem a (i := 7) (by simp [parkIdx])⟩
  · rw [← wO_eq]; exact h.parked_mem a (by simp [parkIdx])
  · rw [← tO_eq]; exact h.parked_mem a (by simp [parkIdx])

/-- Arm `P_s` sits at the depot and arm `Q_s` at its site in either layout. -/
theorem EncLayReady.Core.arm_mem (h : st.Core V inp) (a : Fin 2) (s : Fin st.stock.numForeground) :
    st.stock.fgLeft s ∈ st.hold a st.d ∧ st.stock.fgRight s ∈ st.hold a (st.siteQ s) := by
  have hm0 : (atom st.stock (.arm s 0), st.d) ∈ armLay st.stock (fun _ => st.d) st.siteQ :=
    List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp⟩
  have hm1 : (atom st.stock (.arm s 1), st.siteQ s) ∈ armLay st.stock (fun _ => st.d) st.siteQ :=
    List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp⟩
  refine ⟨?_, ?_⟩
  · have := h.mem_hold_of (a := a) (x := (atom st.stock (.arm s 0), st.d)) (by simp [layOf, hm0])
    simpa [atom] using this
  · have := h.mem_hold_of (a := a) (x := (atom st.stock (.arm s 1), st.siteQ s))
      (by simp [layOf, hm1])
    simpa [atom] using this

/-- **Home backups are interchangeable with the special slots** up to `5 e_0 c_i` in every row
that reads their title or the depot (Sections C.2 and F.2). -/
theorem EncLayReady.Core.home_special_close (hinp : inp.Valid j₀ V) (h : st.Core V inp)
    (t : Fin k) (b : Fin 2) {i : Fin k} (hi : i ∈ inp.G.readers t ∪ inp.G.readers inp.depot)
    (sp : Fin 8) :
    |inp.mval V i (st.stock.homeBackup (t, b)).toSet -
        inp.mval V i (st.stock.specialSlots.slotAt sp).toSet| ≤
      5 * st.P.e0 st.stock.kind * st.cVal i := by
  have hS := h.stock_valid
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS sp
  have hi' : i ∈ st.P.G.readers (t, b).1 ∪ st.P.G.readers st.P.d_dep := by
    rw [h.P_frame.1, h.P_frame.2.2]; exact hi
  have hb := (hS.hHomeBackupBound (t, b) i hi').2 r
  rw [hr, h.mval_eq hinp, h.mval_eq hinp, h.cVal_eq_b hinp, ← sub_mul, abs_mul,
    abs_of_pos (h.sv_pos hinp i)]
  have := (h.sv_pos hinp i).le
  calc _ ≤ 5 * st.P.e0 st.stock.kind * st.stock.bVal i * st.sv i :=
        mul_le_mul_of_nonneg_right hb this
    _ = 5 * st.P.e0 st.stock.kind * (st.stock.bVal i * st.sv i) := by ring

end Placement

end LeanCubic.UpperBound.OracleEncBotLay
