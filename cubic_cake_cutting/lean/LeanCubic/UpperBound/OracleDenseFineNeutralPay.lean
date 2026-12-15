import LeanCubic.UpperBound.OracleDenseFineNeutral

/-!
# The exits of the neutral-site packets (Sections F.4 and F.5)

`OracleDenseFineNeutral` cuts and tests the packets `I_s ⊆ C_0` of a dense level in the neutral
regime. It leaves three exits open: the measurement after a failed packet test, the exit that
installs `P_s` or `Q_s ⊔ I_s` at each front, and the charging of the deletions at the fronts.
This module builds all three, for an enclosed call (`j₀ < j`) and for a root entrance with a
neutral back for at least a quarter of the pairs.

## The protocol

1. *The strict test* (Part 2). The packet stage holds every reading `v_i(I_s)`, so we test every
   packet again at the strict tolerance `κ_S = α / (100 (k + 1))` without a query
   (`runDenseFineNeutralPay`). We need this at the packet exit, where the packets parked at the
   depot must shift every row by nearly the same multiple of its remainder. A packet that misses
   `κ_S` joins the failed packets (`PayOutcome.miss`).
2. *The failed-packet exit* (Parts 1 and 2). After a failed test the layouts keep the whole
   reserve, so the account of the calibrated exit holds `C_0`. The failed packet `I_s` is a slot
   of `C_0` that the reference buyer values at `y_s c_ref`, while row `i` misses `y_s c_i` by more
   than `κ_S c_i`. Lemma F.2 on the indicator of `I_s` is then a measured division between row `i`
   and the reference buyer, without a query (`runMissExit`).
3. *The installed layout* (Parts 3 and 4). Once layout `dst` stops at the matching `M`, the holder
   of the front of a neutral pair takes `P_s` alone if she values it at least as much as
   `Q_s ⊔ I_s`, and `Q_s ⊔ I_s` otherwise. The other face goes to the back, an untaken packet is
   parked at the depot, and the remainder `pk.rem` is the reserve (`instHold`). The children see
   the posted table (`postTable`): the larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)` at a front,
   and the smaller face value at a back.
4. *The packet exit* (Part 5). The exit reads the installed table in units of the remainder and
   pays a plan certified on it from `pk.rem`, in the stock's order (`runPacketExit`).

## What the module proves

* `runDenseFineNeutralPay_spec`: the stage with the strict test asks at most
  `(31/64) levelWorkBudget C_w K j` queries, and every outcome is valid (`PayOutcome.Valid`).
* `measAcct_sem`: a slot of any valid held chart whose shares in two rows differ by `g` with
  `N^{-84} g / 2 ≥ N^{-19000}` gives a verified measured division. `runMissExit_spec`: the
  failed-packet exit returns such a division with the guarantee of the audit (`AuditPost`), at
  most `3 · 33` held slots, and the saved grants.
* *Transfer* (Parts 3 and 4). The matched holder receives at least her posted value, with the
  parked packets on top (`inst_ge_matched`, `post_le_score`). Every row receives at most its
  posted value, up to `e_back c_i` at a back and the parked packets at the depot
  (`inst_le_post`, `score_le_post`). A row whose bit differs from the holder's loses
  `(α - κ) c_i` at the front (`inst_wrong_bit`, `score_wrong_bit`). The installed holdings are
  worth the fixed pieces plus these contributions (`instC_eq`, `mval_instHold`), and the
  decomposition of the working slot follows from the exit's account (`piecesValid_of_cover`).
* `runPacketExit_spec`: every verified outcome of the packet exit satisfies `AuditPost`, within
  `(5/64)` of the budget. The installed holdings are the pieces of the layout with the flipped
  pairs, the recut grants, and at most `m` packets on top of the further pieces (`frag2_pkHold`).
* *The forcing loss* (Parts 7 and 8). Every perfect matching puts exactly one row at the depot,
  so the parked packets cancel up to the spread of `u_a / v_a(pk.rem)`, which the strict test
  keeps below `16 k κ_S ≤ 16 α / 100` (`abstract_loss`, `uR_close`). So every wrong bit at a
  front has forcing loss at least `α / 2` in units of the remainder (`pk_forcing_loss`), and the
  installed matching has shortfall at most `t₀ + 2 k e_back + k q` (`pk_shortfall`).
* *Progress and charging* (Parts 6 and 9). If every neutral pair splits some title, Lemma C.1
  places it at a splitting front, and at least `|nb| ≥ m/4 ≥ c_ord d_j` incidences are deleted
  (`card_le_deleted`, `cord_le_nb`). At a sparse root entrance this is an ordinary batch
  (`rootBatch_event`). In an enclosed call the fronts are public, so the deletions are active and
  `ActivePublicNotRetained` makes them an ordinary batch (`enclosedBatch_event`). If some neutral
  pair splits no title, the surviving readers of every title agree on its bit, while the reference
  buyer has bit `0` and the witness bit `1`, so the kept graph is not connected
  (`bits_const_of_connected`), which is a graph split (`pk_modelOK`).
* `pkPlacement_pays` and `runPacketExit_done`: the packet exit returns a verified outcome with
  the guarantee of the audit. `exitOf_pay_spec` and `exitOf_pay_done` dispatch every outcome of
  the stage to its exit.

## Choices that differ from the prompt

* *Only the near face is pinned to `F`.* The prompt expected `v_i(P_s)` and `v_i(Q_s)` both to be
  `(F ± δ_raw) σ_i(W)`. `PreparedStock.Valid` gives the `F`-test for the public stock and the home
  backups, and fine stock bounds the near arm by the public stock, but nothing bounds the outlier
  `P_s`. The exit does not need this. It posts the maximum and the minimum, which the transfer
  lemmas handle for any face values.
* *Lemma C.1 for the splitting pairs.* `lemma_C1_withFallback` counts `m` deletions only when
  every pair splits, and its alternative holds trivially for the pairs without a neutral back,
  whose bits are constant. Nor does every neutral pair split a title: a title's readers must
  agree on the earlier pairs placed there. So we count the splitting pairs directly
  (`card_le_deleted`), and a neutral pair that splits no title disconnects the kept graph.
* *The spread of the depot shift* is at most `16 α / 100`, not `α / 10`. The wrong bit still
  loses `α / 2`, since `κ = α / 10`.
* *The exit has one candidate*, the installed layout, and its model is the actual table in units
  of the remainder. The holder's choice is fixed by the stopped matching, so there is nothing to
  select.

## What the module does not build

* *Posting into the children.* The children's entry tables and the debit marks on `W_a` are built
  in the preliminary stage, before the packets are cut. Posting the packet maxima and the front
  debits there means rebuilding `PrelimV2Ready` and re-proving `DensePrelimState.Valid`. The exit
  therefore takes the shortfall of the stopped matching on the posted table as a hypothesis of its
  input (`PkExitIn.Valid.posted`), together with the account on the remainder that Section F.5
  supplies on the posted layout.
* *The funded failed packet on `C_0 ⊔ R`.* `measAcct_sem` applies to any held chart, but the
  three-way choice among `R`, `C_0` and `I_s` is not built. The exits here use the unfunded
  account on `C_0`.
* *The charging hypotheses.* A root entrance must be sparse (`G.numEdges ≤ 500 A_{j-1}`), and an
  enclosed call must satisfy `ActivePublicNotRetained`, as in `OracleDensePlacements`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralPay

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le qS ref_mval)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: A measurement on one slot of the held chart

When a slot `I` of the held chart separates two rows, i.e. their shares of `I` in the chart differ,
Lemma F.2 refines the chart on the indicator of `I` and gives a measured division with no further
query (`measAcct_sem`). The grants, the graph and the matching of the account stay as they are. -/

section Measure

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos gGap gGap_eq floor_eq floor_pos
  valid_of_chart ypow_def k_mul_y y_pos)
open LeanCubic.UpperBound.OracleDenseProp334 (residual_le_one effVal_le_val)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The account measured on the indicator of `I`**, with the statistic centred at `mid`. -/
noncomputable def measAcct (acct : EnclosedAccount k) (I : CakeSlot) (mid : ℝ) :
    EnclosedAccount k :=
  ⟨acct.grants, TK.buildIndicatorUnspent acct.E [I] ((N_prec k)⁻¹ ^ TK.c_r_trial) mid,
    acct.G_div, acct.M_acct⟩

/-- Row `a`'s share of `I` in the held chart. -/
noncomputable def chartShare (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (I : CakeSlot) (a : Fin k) : ℝ :=
  inp.mval V a I.toSet / inp.mval V a (TK.wslotSet acct.E)

/-- A row with a positive effective bank values the held chart positively. -/
lemma chart_pos {acct : EnclosedAccount k} (hacct : acct.Valid V inp)
    (hpos : ∀ a, 0 < acct.effVal V inp a) (a : Fin k) :
    0 < inp.mval V a (TK.wslotSet acct.E) :=
  lt_of_lt_of_le (hpos a) (effVal_le_val _ hacct.cover.rest_pw
    fun e he => residual_le_one (hacct.refund_nonneg e he))

/-- **A slot of the held chart that separates two rows gives a measured division** (Lemma F.2).
If the shares of `I` in the held chart differ by `g` with `N^{-84} g / 2 ≥ N^{-19000}`, the
account refined on the indicator of `I` is valid and separates the two rows. -/
theorem measAcct_sem {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a) {I : CakeSlot}
    (hI : I.toSet ⊆ TK.wslotSet acct.E) (i₁ i₂ : Fin k)
    (hgap : gGap k ≤
      ypow k 84 * |chartShare V inp acct I i₁ - chartShare V inp acct I i₂| / 2) :
    (EnclosedLevelOutcome.earlyDivision
      (measAcct acct I ((chartShare V inp acct I i₁ + chartShare V inp acct I i₂) / 2))
      (.measured i₁ i₂)).Sem C_w V inp := by
  have hpwE := hacct.cover.rest_pw
  have hsub : TK.slotListSet [I] ⊆ TK.wslotSet acct.E := by
    rw [TK.slotListSet_singleton]; exact hI
  have hw : (0 : ℝ) < (N_prec k)⁻¹ ^ TK.c_r_trial := floor_pos hk
  obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, -, -, f11⟩ := TK.wslot_lemma_F2_full_bank [I] hw
    hpwE hsub (fun e he => hacct.residual_floor e he)
    (fun e he => residual_le_one (hacct.refund_nonneg e he))
    (fun e he l => hacct.refund_nonneg e he l) (V (inp.reader i₁)) (V (inp.reader i₂))
    (chart_pos hacct hpos i₁) (chart_pos hacct hpos i₂)
  have hsh : ∀ a, chartShare V inp acct I a = (V (inp.reader a)).val (TK.slotListSet [I]) /
      (V (inp.reader a)).val (TK.wslotSet acct.E) := fun a => by
    rw [TK.slotListSet_singleton]; rfl
  simp only [EnclosedLevelOutcome.Sem]
  rw [hsh i₁, hsh i₂]
  refine ⟨valid_of_chart hacct f1 f2 f3 f4 f5 (fun e he => (f7 e he).1) f8, ?_, ?_⟩
  · intro a
    change 0 < TK.wslotEffVal (V (inp.reader a))
      (TK.buildIndicatorUnspent acct.E [I] ((N_prec k)⁻¹ ^ TK.c_r_trial) _)
    rw [f3]
    exact hpos a
  · rw [gGap_eq]
    unfold EnclosedAccount.effMean EnclosedAccount.effVal
    refine le_trans ?_ f11
    rw [hsh i₁, hsh i₂, ← floor_eq] at hgap
    exact hgap

/-- `N^{-84}`-weighted half-gaps above `x / (6000 (k+1)^2)` with `x = N^{-498}` beat
`N^{-19000}`. -/
lemma gGap_le_of (hk : 1 ≤ k) {g : ℝ} (hg : yp k 498 / (6000 * ((k : ℝ) + 1) ^ 2) ≤ g) :
    gGap k ≤ ypow k 84 * g / 2 := by
  have e498 : yp k 498 = ypow k 498 := by rw [OracleDenseC2Prelim.yp_def, ypow_def]
  have hsplit : gGap k = ypow k 84 * ypow k 498 * ypow k 2 * ypow k 18416 := by
    unfold gGap
    rw [← ypow_def, ← ypow_def, ← ypow_def, ← ypow_def, ← ypow_def, ← pow_add, ← pow_add,
      ← pow_add]
  have h2 : ypow k 2 = (N_prec k)⁻¹ ^ 2 := (ypow_def k 2).symm
  have hy := y_pos hk
  have hky := k_mul_y hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy2 : ypow k 2 ≤ 1 / (12000 * ((k : ℝ) + 1) ^ 2) := by
    rw [h2, le_div_iff₀ (by positivity)]
    have : (k : ℝ) ^ 2 * (N_prec k)⁻¹ ^ 2 = 1 / 1000000 := by
      rw [← mul_pow, hky]; norm_num
    nlinarith
  have hr := OracleDenseAuditF5.ypow_le_one hk 18416
  have hr0 := (ypow_pos hk 18416).le
  have h84 := ypow_pos hk 84
  have h498 := ypow_pos hk 498
  have h2p := ypow_pos hk 2
  rw [hsplit]
  rw [e498] at hg
  have hA : ypow k 498 * ypow k 2 ≤ g / 2 := by
    have : ypow k 498 * ypow k 2 ≤ ypow k 498 * (1 / (12000 * ((k : ℝ) + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hy2 h498.le
    have e : ypow k 498 * (1 / (12000 * ((k : ℝ) + 1) ^ 2)) =
        ypow k 498 / (6000 * ((k : ℝ) + 1) ^ 2) / 2 := by
      field_simp; ring
    linarith
  calc ypow k 84 * ypow k 498 * ypow k 2 * ypow k 18416
      ≤ ypow k 84 * ypow k 498 * ypow k 2 * 1 := by
        apply mul_le_mul_of_nonneg_left hr; positivity
    _ = ypow k 84 * (ypow k 498 * ypow k 2) := by ring
    _ ≤ ypow k 84 * (g / 2) := mul_le_mul_of_nonneg_left hA h84.le
    _ = ypow k 84 * g / 2 := by ring

end Measure

/-! ## Part 2: The strict packet test and the failed-packet exit

The packet stage already holds every reading `v_i(I_s)` in memory, so a stricter test costs no
query. We test every packet at the strict tolerance `κ_S = α / (100 (k + 1))`, which makes
`m κ_S ≤ α / 100` (`StrictPass`). We need this at the packet exit, where the packets parked at the
depot must shift every row's value of the depot by the same multiple of its remainder, up to a
small fraction of `α` (Part 5). A packet that misses the strict tolerance joins the failed packets
of the stage (`PayOutcome.miss`), and the stage then keeps the whole reserve `C_0`.

At a calibrated exit with the whole reserve, the held chart is `C_0`. The failed packet `I_s` is a
slot of `C_0` that the reference buyer values at `y_s c_ref`, while row `i` misses `y_s c_i` by more
than `κ_S c_i`. So the indicator of `I_s` separates row `i` from the reference buyer, which is a
measured division without a query (`runMissExit_spec`). -/

section Strict

open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)

variable {n K k : ℕ}

/-- The strict packet tolerance `κ_S = α / (100 (k + 1))`. -/
noncomputable def κS (k : ℕ) : ℝ := αN (qS k) k / (100 * ((k : ℝ) + 1))

/-- Row `x.1` misvalues the packet of pair `x.2` at the strict tolerance. -/
def StrictBad (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (x : Fin k × Fin r.v2.lay.S.numForeground) : Prop :=
  κS k * cR r x.1 < |pk.vals x.1 x.2 - yR r x.2 * cR r x.1|

/-- Every packet passes the strict test. -/
def StrictPass (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) : Prop :=
  ∀ i s, |pk.vals i s - yR r s * cR r i| ≤ κS k * cR r i

/-- **Result of the neutral stage with the strict test.** A verified outcome, packets that pass
the strict test, a packet that some row misvalues (the stage then keeps the whole reserve), or a
ready hand-off outside the neutral regime. -/
inductive PayOutcome (n K k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | packets (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
  | miss (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (i : Fin k)
      (s : Fin r.v2.lay.S.numForeground)
  | other (r : FinePrelimReady n K k)

open Classical in
/-- The strict test on the recorded readings, without a query. -/
noncomputable def strictPost : NeutralOutcome n K k → PayOutcome n K k
  | .done out => .done out
  | .packets r pk =>
      if h : ∃ x, StrictBad r pk x then .miss r pk h.choose.1 h.choose.2 else .packets r pk
  | .whole r f => .miss r f.pk f.i f.s
  | .other r => .other r

/-- **The neutral stage with the strict test**: `runDenseFineNeutral`, followed by the strict test
on its readings. -/
noncomputable def runDenseFineNeutralPay (inp : EnclosedLevelInput n K k) :
    RWTree n (PayOutcome n K k) :=
  (runDenseFineNeutral inp).map strictPost

/-- **What a misvalued packet records**: the cut of the packets is valid, and row `i` misses
`y_s c_i` by more than `κ_S c_i` on the packet of pair `s`. -/
structure PkMiss.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) : Prop where
  cut : PkCut.Valid V inp r pk
  bad : κS k * cR r i < |pk.vals i s - yR r s * cR r i|

/-- **What the stage with the strict test guarantees.** -/
def PayOutcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    PayOutcome n K k → Prop
  | .done out => AuditPost C_w V inp blk out
  | .packets r pk => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      pk.Valid V inp r ∧ StrictPass r pk
  | .miss r pk i s => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      PkMiss.Valid V inp r pk i s
  | .other r => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ ¬ RegimeR inp r

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma κS_pos (hk : 1 ≤ k) : 0 < κS k := by
  have hα : 0 < αN (qS k) k := αN_pos (yp_pos hk 498)
  unfold κS; exact div_pos hα (by positivity)

lemma κS_le_κN (hk : 1 ≤ k) : κS k ≤ κN (qS k) k := by
  have hα : 0 < αN (qS k) k := αN_pos (yp_pos hk 498)
  unfold κS κN
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `m κ_S ≤ α / 100` for at most `k` pairs. -/
lemma m_κS_le (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ k) : (m : ℝ) * κS k ≤ αN (qS k) k / 100 := by
  have hα : 0 < αN (qS k) k := αN_pos (yp_pos hk 498)
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  unfold κS
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The strict test keeps every guarantee of the stage.** -/
theorem strictPost_valid {C_w : ℝ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hinp : inp.Valid j₀ V) {o : NeutralOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) :
    (strictPost o).Valid C_w j₀ V inp blk := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  cases o with
  | done out => exact ho
  | packets r pk =>
      obtain ⟨hr, hsite, hreg, hpk⟩ := ho
      simp only [strictPost]
      split_ifs with h
      · exact ⟨hr, hsite, hreg, hpk.toValid, h.choose_spec⟩
      · push Not at h
        exact ⟨hr, hsite, hreg, hpk, fun i s => not_lt.mp (h (i, s))⟩
  | whole r f =>
      obtain ⟨hr, hsite, hreg, hf⟩ := ho
      refine ⟨hr, hsite, hreg, hf.cut, ?_⟩
      have hc : 0 ≤ cR r f.i := by rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _
      have := mul_le_mul_of_nonneg_right (κS_le_κN hk) hc
      exact lt_of_le_of_lt this hf.bad
  | other r => exact ho

/-- **The specification of the stage with the strict test**: as `runDenseFineNeutral_spec`, within
`(31/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseFineNeutralPay_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Valid C_w j₀ V inp blk)
      (runDenseFineNeutralPay inp) :=
  (runDenseFineNeutral_spec hCw hinp hdense blk hB hc).map fun _ _ ⟨hq, hv⟩ =>
    ⟨hq, strictPost_valid hinp hv⟩

/-- The midpoint of the statistic of the failed-packet measurement, from the recorded readings. -/
noncomputable def missMid (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) : ℝ :=
  (pk.vals i s / cR r i + yR r s) / 2

variable (inp) in
/-- **The failed-packet exit**: the indicator of the misvalued packet on the account of the
calibrated exit, a measured division between row `i` and the reference buyer, without a query. -/
noncomputable def runMissExit (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (i : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (X : CalExitIn n K k) : RWTree n (PlOutcome k) :=
  .pure (.done (.earlyDivision (measAcct X.acct (pk.I s) (missMid r pk i s))
    (.measured i inp.r_ref)))

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow gGap) in
/-- The strict tolerance is far above the measurement gap: `N^{-84} κ_S / 2 ≥ N^{-19000}`. -/
lemma gGap_le_κS (hk : 1 ≤ k) {g : ℝ} (hg : κS k ≤ g) : gGap k ≤ ypow k 84 * g / 2 := by
  refine gGap_le_of hk (le_trans ?_ hg)
  unfold κS αN qS
  have hy := yp_pos hk 498
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The failed-packet exit is a verified measured division** with the guarantee of the audit,
without a query. The account of the calibrated exit holds the whole reserve `C_0`, so its shares
are the reserve fractions, `v_i(I_s) / c_i` for row `i` and exactly `y_s` for the reference
buyer. -/
theorem runMissExit_spec {C_w : ℝ} (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {pk : Packets k r.v2.lay.S.numForeground} {i : Fin k} {s : Fin r.v2.lay.S.numForeground}
    (hmiss : PkMiss.Valid V inp r pk i s) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) :
    SpecDep V (ExitPost C_w V inp blk) (runMissExit inp r pk i s X) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hacct := hX.acct_valid
  have hpos := hX.acct_pos
  have hE : TK.wslotSet X.acct.E = r.v2.lay.S.C0.toSet := hX.acct_E
  have hIsub : (pk.I s).toSet ⊆ r.v2.lay.S.C0.toSet := by
    rw [← hmiss.cut.union]
    exact Set.subset_iUnion_of_subset s.castSucc (by simp [pkSlots])
  have hcpos : ∀ a, 0 < cR r a := fun a => by
    rw [cR_eq hinp hr, ← hE]; exact chart_pos hacct hpos a
  have hsh_i : chartShare V inp X.acct (pk.I s) i = pk.vals i s / cR r i := by
    unfold chartShare; rw [hE, ← hmiss.cut.vals, ← cR_eq hinp hr]
  have hsh_ref : chartShare V inp X.acct (pk.I s) inp.r_ref = yR r s := by
    unfold chartShare
    rw [hE, ref_mval hinp, hmiss.cut.ref_I, ← cR_eq hinp hr]
    field_simp [(hcpos inp.r_ref).ne']
  have hgap : κS k ≤ |pk.vals i s / cR r i - yR r s| := by
    have hb := hmiss.bad
    rw [show pk.vals i s / cR r i - yR r s = (pk.vals i s - yR r s * cR r i) / cR r i by
      field_simp [(hcpos i).ne'], abs_div, abs_of_pos (hcpos i), le_div_iff₀ (hcpos i)]
    exact hb.le
  have hmid : missMid r pk i s = (chartShare V inp X.acct (pk.I s) i +
      chartShare V inp X.acct (pk.I s) inp.r_ref) / 2 := by
    rw [hsh_i, hsh_ref]; rfl
  have hsem := measAcct_sem (C_w := C_w) hk hacct hpos (hIsub.trans hE.symm.le) i inp.r_ref
    (by rw [hsh_i, hsh_ref]; exact gGap_le_κS hk hgap)
  rw [← hmid] at hsem
  refine .pure ⟨?_, fun out hout => ?_⟩
  · have := levelWorkBudget_nonneg hCw K inp.j
    simp only [Nat.cast_zero]
    positivity
  · cases hout
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · show DenseGrantsFrag2 K inp.j inp.G inp.reader blk X.acct.grants
      exact frag2_calSaved hinp hdense hB hc hr hX.toValid hk
        (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hacct.cover))
    · cases h
      show (TK.buildIndicatorUnspent X.acct.E [pk.I s] _ _).length ≤ _
      rw [OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton]
      have := hX.acct_E_len
      exact le_trans (by omega) (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)

end Strict

/-! ## Part 3: The installed layout and the posted table

The children of a stopped layout see the **posted table**: at the front of a neutral pair, the
larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)`, and at its back the smaller face value
(`postC`, `postTable`). The posted table does not depend on how the layout stops. Once layout
`dst` stops at the matching `M`, we install the packets for `M`. The holder `h` of the front of a
neutral pair `s` takes `P_s` alone if she values it at least as much as `Q_s ⊔ I_s` (`TakesR`), and
`Q_s ⊔ I_s` otherwise, and the other face goes to the back. Since `P_s` sits at the front and
`Q_s` at the back in the layout, the second choice flips the pair (`flipE`). A packet that its
holder does not take is parked at the depot (`pkSite`), and the remainder `pk.rem` is the reserve.

We compare the installed table with the posted one pair by pair (`instC`, `postC`).

* The matched holder receives at least her posted value (`inst_ge_matched`), with exactly the
  packets parked at the depot on top (`dshift`).
* Every row receives at most its posted value, up to `e_back c_i` at a back and the parked
  packets at the depot (`inst_le_post`).
* A row whose bit differs from the holder's loses at least `(α - κ) c_i` at the front
  (`inst_wrong_bit`). -/

section Install

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **The data of the packet exit** (Section F.5 on the posted layout): the stopped layout, its
recut grants, further pieces `Xe`, the matching that the layout installed, the account on the
remainder of the reserve, and the shortfall `t₀` of the matching on the posted table. -/
structure PkExitIn (n K k : ℕ) where
  dst : Fin 2
  recut : Fin k → List CakeSlot
  Xe : Fin k → List CakeSlot
  M : Fin k ≃ Fin k
  acct : EnclosedAccount k
  t₀ : ℝ

variable (inp : EnclosedLevelInput n K k)

/-- The holder of the front of pair `s` under the matching `M`. -/
noncomputable def holder (hk : 1 ≤ k) (r : FinePrelimReady n K k) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) : Fin k :=
  M.symm (frontR inp hk r s)

/-- The holder of the front of pair `s` takes the face `P_s` alone. -/
def TakesR (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) : Prop :=
  TakesP (vPR r (holder inp hk r M s) s) (vQR r (holder inp hk r M s) s)
    (pk.vals (holder inp hk r M s) s)

open Classical in
/-- **The flipped pairs**: the neutral pairs whose holder takes `Q_s ⊔ I_s`. -/
noncomputable def flipE (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) :
    Fin r.v2.lay.S.numForeground → Bool :=
  fun s => decide (s ∈ nbR inp r ∧ ¬ TakesR inp hk r pk M s)

open Classical in
/-- **The title of packet `I_s`**: the front when its holder takes `Q_s ⊔ I_s`, and the depot
otherwise. -/
noncomputable def pkSite (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) : Fin k :=
  if s ∈ nbR inp r ∧ ¬ TakesR inp hk r pk M s then frontR inp hk r s else depot₀ inp

open Classical in
/-- The packets installed at title `l`. -/
noncomputable def pkAt (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (l : Fin k) :
    List CakeSlot :=
  (Finset.univ.filter fun s => pkSite inp hk r pk M s = l).toList.map pk.I

/-- The fixed pieces of title `l` in layout `dst`: the layout's pieces without the arms, the
recut grants and the further pieces. -/
noncomputable def fixedB (r : FinePrelimReady n K k) (Y : PkExitIn n K k) (l : Fin k) :
    List CakeSlot :=
  placedNoArms r.v2.lay Y.dst l ++ (Y.recut l ++ Y.Xe l)

/-- The fixed pieces with the installed packets. -/
noncomputable def pkBase (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) (l : Fin k) : List CakeSlot :=
  placedNoArms r.v2.lay Y.dst l ++ (Y.recut l ++ (Y.Xe l ++ pkAt inp hk r pk Y.M l))

/-- **The installed holdings**: the fixed pieces, the installed packets, and the arms with the
pairs of `flipE` flipped. -/
noncomputable def instHold (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) : Fin k → List CakeSlot :=
  OracleLastStep2.ownedHold (pkBase inp hk r pk Y)
    (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)])
    (swapOwn r.v2.lay (flipE inp hk r pk Y.M))

open Classical in
/-- **The posted contribution of pair `s`** to row `a` at title `l`: the larger of `v_a(P_s)` and
`v_a(Q_s) + v_a(I_s)` at its front and the smaller face value at its back for a neutral pair, and
both faces and the packet at the depot otherwise. -/
noncomputable def postC (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    ℝ :=
  if s ∈ nbR inp r then
    (if frontR inp hk r s = l then postFront (vPR r a s) (vQR r a s) (pk.vals a s) else 0) +
      (if backR inp r s = l then postBack (vPR r a s) (vQR r a s) else 0)
  else if depot₀ inp = l then vPR r a s + vQR r a s + pk.vals a s else 0

/-- **The posted table**: the fixed scores, the fixed pieces and the posted contributions. -/
noncomputable def postTable (V : Fin n → CakeValuation) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) (a l : Fin k) : ℝ :=
  inp.A_mod a l + inp.mval V a (TK.slotListSet (fixedB r Y l)) +
    ∑ s, postC inp hk r pk s a l

open Classical in
/-- The installed contribution of pair `s` to row `a` at title `l`. -/
noncomputable def instC (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) : ℝ :=
  if s ∈ nbR inp r then
    (if frontR inp hk r s = l then awardVal r pk (holder inp hk r M s) a s else 0) +
      (if backR inp r s = l then backVal r pk (holder inp hk r M s) a s else 0) +
      (if TakesR inp hk r pk M s ∧ depot₀ inp = l then pk.vals a s else 0)
  else if depot₀ inp = l then vPR r a s + vQR r a s + pk.vals a s else 0

open Classical in
/-- The packet of pair `s` parked at the depot, in row `a` at title `l`. -/
noncomputable def dshift (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k)
    (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) : ℝ :=
  if s ∈ nbR inp r ∧ TakesR inp hk r pk M s ∧ depot₀ inp = l then pk.vals a s else 0

open Classical in
/-- **The depot shift** of row `a`: the packets parked at the depot. -/
noncomputable def uR (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) (a : Fin k) : ℝ :=
  ∑ s, if s ∈ nbR inp r ∧ TakesR inp hk r pk M s then pk.vals a s else 0

variable {inp}
variable {V : Fin n → CakeValuation} {j₀ : ℕ} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground}

lemma sum_dshift (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (a l : Fin k) :
    ∑ s, dshift inp hk r pk M s a l = if depot₀ inp = l then uR inp hk r pk M a else 0 := by
  classical
  unfold dshift uR
  split_ifs with hl
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s ∈ nbR inp r ∧ TakesR inp hk r pk M s
    · rw [ite_eq_left (show s ∈ nbR inp r ∧ TakesR inp hk r pk M s ∧ depot₀ inp = l from
        ⟨h.1, h.2, hl⟩), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), ite_eq_right h]
  · refine Finset.sum_eq_zero fun s _ => ?_
    exact ite_eq_right fun h' => hl h'.2.2

lemma cR_nonneg' (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) : 0 ≤ cR r i := by
  rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _

lemma vals_nonneg (hpk : PkCut.Valid V inp r pk) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    0 ≤ pk.vals i s := by
  rw [hpk.vals]; exact CakeValuation.val_nonneg _ _

/-- **Every row receives at most its posted value**, up to `e_back c_a` at a back and the parked
packet at the depot. -/
theorem inst_le_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    instC inp hk r pk M s a l ≤ postC inp hk r pk s a l + eBack k * cR r a +
      dshift inp hk r pk M s a l := by
  classical
  have hc := cR_nonneg' hinp hr a
  have he := mul_nonneg (eBack_nonneg hk) hc
  unfold instC postC dshift
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true, true_and]
    have h1 : (if frontR inp hk r s = l then awardVal r pk (holder inp hk r M s) a s else 0) ≤
        (if frontR inp hk r s = l then postFront (vPR r a s) (vQR r a s) (pk.vals a s) else 0) := by
      split_ifs
      · exact pk_rival_le _ _ _
      · exact le_rfl
    have h2 : (if backR inp r s = l then backVal r pk (holder inp hk r M s) a s else 0) ≤
        (if backR inp r s = l then postBack (vPR r a s) (vQR r a s) else 0) + eBack k * cR r a := by
      split_ifs with hb
      · have hrd : a ∈ inp.G.readers (backR inp r s) := by
          rw [hb]; exact BipOpenGraph.mem_readers.mpr hal
        have := pk_back_excess (pk := pk) hs (holder inp hk r M s) hrd
        linarith
      · linarith
    linarith
  · simp only [hs, ite_false, false_and]
    linarith

/-- **The matched holder receives at least her posted value**, and the parked packet on top. -/
theorem inst_ge_matched (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground)
    (h : Fin k) :
    postC inp hk r pk s h (M h) + dshift inp hk r pk M s h (M h) ≤
      instC inp hk r pk M s h (M h) := by
  classical
  unfold instC postC dshift
  by_cases hs : s ∈ nbR inp r
  · simp only [hs, ite_true, true_and]
    have h1 : (if frontR inp hk r s = M h then postFront (vPR r h s) (vQR r h s) (pk.vals h s)
        else 0) ≤ (if frontR inp hk r s = M h then awardVal r pk (holder inp hk r M s) h s else 0) := by
      split_ifs with hf
      · have hh : holder inp hk r M s = h := by
          unfold holder; rw [hf, Equiv.symm_apply_apply]
        rw [hh, pk_realized]
      · exact le_rfl
    have h2 : (if backR inp r s = M h then postBack (vPR r h s) (vQR r h s) else 0) ≤
        (if backR inp r s = M h then backVal r pk (holder inp hk r M s) h s else 0) := by
      split_ifs
      · unfold backVal postBack
        split_ifs
        · exact min_le_right _ _
        · exact min_le_left _ _
      · exact le_rfl
    linarith
  · simp only [hs, ite_false, false_and, add_zero, le_refl]

/-- **A row whose bit differs from the holder's loses at least `(α - κ) c_i` at the front.** -/
theorem inst_wrong_bit (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (hpk : pk.Valid V inp r) (hb : ∀ i, 0 < r.v2.lay.S.bVal i) (M : Fin k ≃ Fin k)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) {i : Fin k}
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r M s)) :
    instC inp hk r pk M s i (frontR inp hk r s) ≤
      postC inp hk r pk s i (frontR inp hk r s) -
        (αN (qS k) k - κN (qS k) k) * cR r i + dshift inp hk r pk M s i (frontR inp hk r s) := by
  classical
  have hne := frontR_ne_backR hinp hr hk s
  unfold instC postC dshift
  simp only [hs, ite_true, true_and, Ne.symm hne, ite_false, add_zero]
  have := pk_rival_loss hinp hr hpk hb hbit
  linarith

end Install

/-! ## Part 4: The installed holdings are the installed contributions

We read the installed table off the pieces. The arms of a neutral pair sit at its front and its
back, the flip exchanges them, and the packet sits at the front or at the depot, so each pair
contributes exactly `instC` (`instC_eq`). With the fixed pieces, the installed holdings are worth
the fixed pieces plus the installed contributions (`mval_instHold`). The decomposition of the
working slot outside the remainder into the fixed pieces with the packets and the arms follows from
the account of the exit (`piecesValid_of_cover`). -/

section InstallVal

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

lemma sum_fin2 (p : Fin 2) (g : Fin 2 → ℝ) : ∑ b, g b = g p + g p.rev := by
  rw [Fin.sum_univ_two]
  fin_cases p
  · rfl
  · show g 0 + g 1 = g 1 + g 0
    ring

lemma rev_ne (p : Fin 2) : p.rev ≠ p := by
  fin_cases p <;> decide

/-- **Each pair contributes `instC`** to the installed holdings. -/
theorem instC_eq (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (M : Fin k ≃ Fin k) (s : Fin r.v2.lay.S.numForeground) (a l : Fin k) :
    (∑ b : Fin 2, if swapOwn r.v2.lay (flipE inp hk r pk M) (s, b) = l then
        inp.mval V a (atom r.v2.lay.S (.arm s b)).toSet else 0) +
      (if pkSite inp hk r pk M s = l then pk.vals a s else 0) = instC inp hk r pk M s a l := by
  classical
  set p := pArm r.v2.lay.S r.v2.fgRead s with hp
  have hvP : inp.mval V a (atom r.v2.lay.S (.arm s p)).toSet = vPR r a s := by
    rw [hp, atom_pArm, vPR_eq hr]
  have hvQ : inp.mval V a (atom r.v2.lay.S (.arm s p.rev)).toSet = vQR r a s := by
    rw [atom_qArm s (b := p.rev) (rev_ne p), vQR_eq hr]
  rw [sum_fin2 p]
  simp only [swapOwn]
  rw [hvP, hvQ, Fin.rev_rev]
  unfold instC pkSite
  by_cases hs : s ∈ nbR inp r
  · have hsP : r.v2.lay.site s p = frontR inp hk r s := site_P hk hsite hreg hs
    have hsQ := site_Q hk hsite hreg hs (rev_ne p)
    by_cases ht : TakesR inp hk r pk M s
    · have hf : flipE inp hk r pk M s = false := by
        unfold flipE; exact decide_eq_false fun h => h.2 ht
      have haw : awardVal r pk (holder inp hk r M s) a s = vPR r a s := by
        unfold awardVal; exact ite_eq_left ht
      have hbk : backVal r pk (holder inp hk r M s) a s = vQR r a s := by
        unfold backVal; exact ite_eq_left ht
      simp only [hf, Bool.false_eq_true, ite_false, hsP, hsQ, hs, ite_true, haw, hbk, ht,
        true_and, not_true_eq_false, and_false]
    · have hf : flipE inp hk r pk M s = true := by
        unfold flipE; exact decide_eq_true ⟨hs, ht⟩
      have haw : awardVal r pk (holder inp hk r M s) a s = vQR r a s + pk.vals a s := by
        unfold awardVal; exact ite_eq_right ht
      have hbk : backVal r pk (holder inp hk r M s) a s = vPR r a s := by
        unfold backVal; exact ite_eq_right ht
      simp only [hf, ite_true, hsP, hsQ, hs, haw, hbk, ht, true_and, not_false_eq_true,
        false_and, ite_false]
      split_ifs <;> ring
  · have hf : flipE inp hk r pk M s = false := by
      unfold flipE; exact decide_eq_false fun h => hs h.1
    have h0 := site_park hk hsite hreg hs p
    have h1 := site_park hk hsite hreg hs p.rev
    simp only [hf, Bool.false_eq_true, ite_false, h0, h1, hs, false_and]
    split_ifs <;> ring

/-- **The decomposition of the working slot from an account** whose grants are fixed pieces and
single movable pieces: the pieces cover the working slot outside the held chart. -/
theorem piecesValid_of_cover {ι : Type} [Fintype ι] {W : CakeSlot} {base : Fin k → List CakeSlot}
    {piece : ι → CakeSlot} {own : ι → Fin k} {rest : List CakeSlot}
    (h : SlotCover W (OracleLastStep2.ownedHold base (fun i => [piece i]) own) rest) :
    OracleLastStep2.PiecesValid (W.toSet \ TK.slotListSet rest) base (fun i => [piece i]) := by
  classical
  set L : Fin k → List ι := fun t => (Finset.univ.filter fun i => own i = t).toList with hL
  have hg : ∀ t, OracleLastStep2.ownedHold base (fun i => [piece i]) own t =
      base t ++ (L t).map piece := fun t => by
    unfold OracleLastStep2.ownedHold; rw [flatMap_singleton_eq]
  have hpw : ∀ t, (base t ++ (L t).map piece).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    fun t => by rw [← hg]; exact h.grants_pw t
  have hmem : ∀ i, piece i ∈ OracleLastStep2.ownedHold base (fun i => [piece i]) own (own i) := by
    intro i
    rw [hg]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), rfl⟩)
  have hsubB : ∀ t, TK.slotListSet (base t) ⊆
      TK.slotListSet (OracleLastStep2.ownedHold base (fun i => [piece i]) own t) := fun t => by
    rw [hg, TK.slotListSet_append]; exact Set.subset_union_left
  have hsubP : ∀ i, (piece i).toSet ⊆
      TK.slotListSet (OracleLastStep2.ownedHold base (fun i => [piece i]) own (own i)) :=
    fun i z hz => mem_sls.mpr ⟨piece i, hmem i, hz⟩
  refine ⟨fun t => (List.pairwise_append.mp (hpw t)).1, fun t₁ t₂ hne =>
    (h.grants_disj hne).mono (hsubB t₁) (hsubB t₂), fun i => List.pairwise_singleton _ _,
    fun i₁ i₂ hne => ?_, fun t i => ?_, ?_⟩
  · show Disjoint (TK.slotListSet [piece i₁]) (TK.slotListSet [piece i₂])
    rw [TK.slotListSet_singleton, TK.slotListSet_singleton]
    by_cases ho : own i₁ = own i₂
    · have h1 := (List.pairwise_append.mp (hpw (own i₁))).2.1
      have h2 : (L (own i₁)).Pairwise fun x y => Disjoint (piece x).toSet (piece y).toSet :=
        (List.pairwise_map (f := piece) (R := fun S T : CakeSlot => Disjoint S.toSet T.toSet)).mp h1
      exact pw_forall (fun _ _ h => h.symm) h2
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho.symm⟩)) hne
    · exact (h.grants_disj ho).mono (hsubP i₁) (hsubP i₂)
  · rw [TK.slotListSet_singleton]
    by_cases ho : own i = t
    · have hcross := (List.pairwise_append.mp (hpw t)).2.2
      have hin : piece i ∈ (L t).map piece := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩), rfl⟩
      rw [← TK.slotListSet_singleton (piece i)]
      exact disj_lists fun T₁ hT₁ T₂ hT₂ => by
        rw [List.mem_singleton.mp hT₂]; exact hcross T₁ hT₁ _ hin
    · exact (h.grants_disj (Ne.symm ho)).mono (hsubB t) (hsubP i)
  · have hU : (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold base (fun i => [piece i]) own t)) =
        W.toSet \ TK.slotListSet rest := by
      have hd : Disjoint (⋃ t, TK.slotListSet
          (OracleLastStep2.ownedHold base (fun i => [piece i]) own t)) (TK.slotListSet rest) := by
        rw [Set.disjoint_iUnion_left]; exact h.grants_rest_disj
      rw [← h.cover, Set.union_sdiff_right, hd.sdiff_eq_left]
    rw [← hU]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, OracleLastStep2.slotListSet_ownedHold,
      TK.slotListSet_singleton]
    constructor
    · rintro (⟨t, hz⟩ | ⟨i, hz⟩)
      · exact ⟨t, Or.inl hz⟩
      · exact ⟨own i, Or.inr ⟨i, rfl, hz⟩⟩
    · rintro ⟨t, hz | ⟨i, -, hz⟩⟩
      · exact Or.inl ⟨t, hz⟩
      · exact Or.inr ⟨i, hz⟩

/-- The installed packets of title `l` are worth the packets whose site is `l`. -/
lemma mval_pkAt (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k) (a l : Fin k)
    (hd : OracleLastStep2.SlotsDisjoint (pkAt inp hk r pk M l)) :
    inp.mval V a (TK.slotListSet (pkAt inp hk r pk M l)) =
      ∑ s, if pkSite inp hk r pk M s = l then pk.vals a s else 0 := by
  classical
  unfold EnclosedLevelInput.mval
  rw [TK.val_slotListSet_eq_sum _ _ hd]
  unfold pkAt
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · exact (hpk.vals a s).symm
  · rfl

/-- The value of a list of disjoint slots splits over an append. -/
lemma val_append_split (v : CakeValuation) {A B : List CakeSlot}
    (h : OracleLastStep2.SlotsDisjoint (A ++ B)) :
    v.val (TK.slotListSet (A ++ B)) = v.val (TK.slotListSet A) + v.val (TK.slotListSet B) := by
  obtain ⟨hA, hB, -⟩ := List.pairwise_append.mp h
  rw [TK.val_slotListSet_eq_sum v _ h, TK.val_slotListSet_eq_sum v _ hA,
    TK.val_slotListSet_eq_sum v _ hB, List.map_append, List.sum_append]

/-- **The installed holdings are worth the fixed pieces plus the installed contributions.** -/
theorem mval_instHold (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) {Y : PkExitIn n K k} {X : Set ℝ}
    (hP : OracleLastStep2.PiecesValid X (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]))
    (a l : Fin k) :
    inp.mval V a (TK.slotListSet (instHold inp hk r pk Y l)) =
      inp.mval V a (TK.slotListSet (fixedB r Y l)) + ∑ s, instC inp hk r pk Y.M s a l := by
  classical
  have hbase : pkBase inp hk r pk Y l = fixedB r Y l ++ pkAt inp hk r pk Y.M l := by
    simp [pkBase, fixedB, List.append_assoc]
  have hd := hP.base_disj l
  rw [hbase] at hd
  have hdP : OracleLastStep2.SlotsDisjoint (pkAt inp hk r pk Y.M l) :=
    (List.pairwise_append.mp hd).2.1
  unfold instHold
  unfold EnclosedLevelInput.mval at *
  rw [OracleLastStep2.val_ownedHold hP, hbase, val_append_split _ hd]
  have hpkv := mval_pkAt (V := V) hpk hk Y.M a l hdP
  unfold EnclosedLevelInput.mval at hpkv
  rw [hpkv, add_assoc]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← instC_eq hr hk hsite hreg Y.M s a l, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [TK.slotListSet_singleton]; rfl
  · rfl

end InstallVal

/-! ## Part 5: The packet exit

At a small held tail of the stopped layout `dst`, Section F.5 hands the exit an account on the
remainder `pk.rem` whose grants are the installed holdings (`PkExitIn.Valid`). The exit has one
candidate, the installed layout. Its model is the actual table in units of the remainder, which
the exit reads, and it pays a certified plan from `pk.rem` in the stock's order
(`runPacketExit`). As for the calibrated exit, every verified outcome has the guarantee of the
audit within `(5/64)` of the level budget (`runPacketExit_spec`): the installed holdings are the
pieces of the layout with the flipped pairs, the recut grants, and the further pieces with the
packets, at most `m` of them (`frag2_pkHold`). -/

section PkExit

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

variable (inp) in
/-- **The placement of the packet exit**: the installed layout over the pool `pk.rem`, read in
units of the remainder, at loss threshold `α / 2`. -/
noncomputable def pkPlacement (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) :
    Placement k 0 (Fin r.v2.lay.S.numForeground × Fin 2) Unit where
  hk := hk
  acct := Y.acct
  run := pk.rem
  others := []
  base := pkBase inp hk r pk Y
  piece := fun x => [atom r.v2.lay.S (.arm x.1 x.2)]
  own := fun _ => swapOwn r.v2.lay (flipE inp hk r pk Y.M)
  c₀ := ()
  probes := Fin.elim0
  thr := fun _ => αN (qS k) k / 2
  mdl := fun T₀ bank _ _ a l => T₀ a l / bank a

variable (inp) in
/-- **The packet exit** (Sections F.4 and F.5): read the installed table, and pay a plan
certified on it from the remainder in the stock's order. -/
noncomputable def runPacketExit (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) : RWTree n (PlOutcome k) :=
  if hk : 1 ≤ k then runPlacementOrd inp (pkPlacement inp hk r pk Y) (stockOrder k).symm
  else .pure .declined

/-- **What the packet exit needs** from Section F.5 on the posted layout `dst`: the audit's facts
on the stopped layout, at most `793 m + 466` further pieces, the installed matching, a valid
account on the remainder (with at most `33` slots) whose grants are the installed holdings, and a
shortfall of the matching on the posted table of at most `t₀ ≤ N^{-1000}` in units of the
remainder. -/
structure PkExitIn.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (Y : PkExitIn n K k) :
    Prop where
  ctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout Y.dst).child Y.recut
  Xe_le : ∑ l, (Y.Xe l).length ≤ 793 * GlobalComplexity.stockM K inp.j + 466
  matching : inp.G.IsPerfectMatching Y.M
  acct_valid : Y.acct.Valid V inp
  acct_pos : ∀ a, 0 < Y.acct.effVal V inp a
  acct_E : TK.wslotSet Y.acct.E = pk.rem.toSet
  acct_E_len : Y.acct.E.length ≤ 33
  acct_grants : Y.acct.grants = instHold inp hk r pk Y
  t₀_le : Y.t₀ ≤ yp k 1000
  posted : ∀ a, inp.G.rowShortfall (postTable inp V hk r pk Y) Y.M a ≤
    Y.t₀ * inp.mval V a pk.rem.toSet

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Y : PkExitIn n K k}

lemma pkPlacement_hold (hk : 1 ≤ k) (c : Unit) :
    (pkPlacement inp hk r pk Y).hold c = instHold inp hk r pk Y := rfl

/-- The remainder lies in the reserve. -/
lemma rem_sub_C0 (hpk : PkCut.Valid V inp r pk) : pk.rem.toSet ⊆ r.v2.lay.S.C0.toSet := by
  rw [← hpk.union]
  exact Set.subset_iUnion_of_subset (Fin.last _) (by simp [pkSlots])

/-- **The decomposition of the working slot outside the remainder**, from the account. -/
theorem pkPieces {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [pk.rem])
      (pkBase inp hk r pk Y)
      (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
  have hcov : SlotCover inp.W_slot (instHold inp hk r pk Y)
      (Y.acct.E.map TK.WeightedSlot.slot) := hY.acct_grants ▸ hY.acct_valid.cover
  have h := piecesValid_of_cover (piece := fun x : Fin r.v2.lay.S.numForeground × Fin 2 =>
    atom r.v2.lay.S (.arm x.1 x.2)) hcov
  have e : TK.slotListSet (Y.acct.E.map TK.WeightedSlot.slot) = TK.slotListSet [pk.rem] := by
    rw [TK.slotListSet_singleton]; exact hY.acct_E
  rw [e] at h
  exact h

/-- **The placement of the packet exit is valid.** -/
theorem pkPlacement_valid {β : Type*} [DecidableEq β] {blk : Fin k → β} (hr : r.Valid j₀ V inp)
    (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk) :
    (pkPlacement inp hk r pk Y).Valid V inp := by
  refine ⟨hY.acct_valid, hY.acct_pos, OracleDenseAuditF5.pwDisj_singleton _, ?_, ?_, pkPieces hk hY⟩
  · show TK.slotListSet [pk.rem] = TK.wslotSet Y.acct.E
    rw [TK.slotListSet_singleton, hY.acct_E]
  · show TK.slotListSet [pk.rem] ⊆ inp.W_slot.toSet
    rw [TK.slotListSet_singleton]
    exact (rem_sub_C0 hpk).trans (C0_sub_W hr.v2)

/-- There are `m` packets in all. -/
lemma sum_pkAt_length (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    ∑ l, (pkAt inp hk r pk M l).length = r.v2.lay.S.numForeground := by
  classical
  unfold pkAt
  simp only [List.length_map, Finset.length_toList]
  rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Fine stock has at most `m_j + 1` pairs. -/
lemma nf_le_stockM (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) :
    r.v2.lay.S.numForeground ≤ GlobalComplexity.stockM K inp.j + 1 := by
  rw [nf_eq hr hfine]
  unfold mS
  omega

/-- **The installed holdings, with a payment in the stock's order, satisfy the extended
invariant.** -/
theorem frag2_pkHold (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => instHold inp hk r pk Y l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => instHold inp hk r pk Y l ++ pay l := by
  set e := flipE inp hk r pk Y.M
  have hperm : ∀ l, (instHold inp hk r pk Y l ++ pay l).Perm
      ((placedL (flipLay r.v2.lay e) Y.dst l ++
        (Y.recut l ++ (Y.Xe l ++ pkAt inp hk r pk Y.M l))) ++ pay l) :=
    fun l => (hold_perm r.v2.lay Y.dst
      (fun t => Y.recut t ++ (Y.Xe t ++ pkAt inp hk r pk Y.M t)) e l).append_right _
  have hpw' := hpw.perm hperm
  have hXe : ∑ l, (Y.Xe l ++ pkAt inp hk r pk Y.M l).length ≤
      794 * GlobalComplexity.stockM K inp.j + 467 := by
    have h1 : ∑ l, (Y.Xe l ++ pkAt inp hk r pk Y.M l).length =
        ∑ l, (Y.Xe l).length + ∑ l, (pkAt inp hk r pk Y.M l).length := by
      rw [← Finset.sum_add_distrib]; simp
    rw [h1, sum_pkAt_length]
    have h2 := hY.Xe_le
    have h3 := nf_le_stockM hr hreg.1
    omega
  have hmain := frag2_exit hinp hdense hB hc hr Y.dst hY.ctx hXe e hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

/-- **The installed holdings are cheap to read**: at most `21002 A_{j-1}` readings. -/
theorem readCost_pkHold_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) :
    (readCost inp (instHold inp hk r pk Y) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := pkPlacement_valid hr hpk hk hY
  have hpw : GrantsPW fun l => instHold inp hk r pk Y l ++ [] :=
    grantsPW_append_nil (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover ())))
  have hfrag := frag2_pkHold hinp hdense hB hc hr hreg hk hY (payFam_nil hk) hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp (instHold inp hk r pk Y) =
      ∑ l, (instHold inp hk r pk Y l ++ []).length * (titleReaders inp l).card := by
    unfold readCost titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the packet exit** fit `(5/64)` of the level budget for
`C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_pk_le (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) :
    (costNarrow inp (pkPlacement inp hk r pk Y) : ℝ) ≤
      (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := pkPlacement inp hk r pk Y
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_pkHold_le hinp hdense hB hc hr hreg hpk hk hY
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    have : (Finset.univ : Finset Unit).sup (fun c => readCost inp (P.hold c)) =
        readCost inp (instHold inp hk r pk Y) := by
      rw [Finset.univ_unique, Finset.sup_singleton]; rfl
    rw [this]; exact h0
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (0 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have h0' : (readCost inp (P.hold P.c₀) : ℝ) ≤ 21002 * A := h0
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The packet exit.** Every verified outcome has the guarantee of the audit: it is verified, its
grants satisfy the extended invariant at level `j`, and its account holds at most `divSlotCap K j`
slots. The exit asks at most `(5/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`,
and it returns a verified outcome whenever its placement pays. -/
theorem runPacketExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ hM : inp.G.perfectMatchings.Nonempty,
          (pkPlacement inp hk r pk Y).Pays V inp hM → ∃ out, o = .done out)
      (runPacketExit inp r pk Y) := by
  classical
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runPacketExit
  rw [dite_eq_left hk]
  have hP := pkPlacement_valid hr hpk hk hY
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_pk_le hCw hinp hdense hB hc hr hreg hpk hk hY)
  · intro out hout
    subst hout
    obtain ⟨c, hsh⟩ := hshape
    rw [Equiv.symm_symm] at hsh
    have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    refine ⟨hsem, ?_, fun acct' kind h => ?_⟩
    · unfold DenseOutFrag2
      cases out with
      | completed g M => exact hsh.elim
      | continued g T G' M' A' =>
          obtain ⟨pay, hpay, hg⟩ := hsh
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g
          have hpwg : GrantsPW g := hpwO
          rw [hg] at hpwg ⊢
          exact frag2_pkHold hinp hdense hB hc hr hreg hk hY hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_pkHold hinp hdense hB hc hr hreg hk hY hpay hpwg
          · have e1 : acct.grants = fun l => instHold inp hk r pk Y l ++ [] := by
              rw [hg]; show Y.acct.grants = _; rw [hY.acct_grants]; simp
            rw [e1] at hpwg ⊢
            exact frag2_pkHold hinp hdense hB hc hr hreg hk hY (payFam_nil hk) hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * Y.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hY.acct_E_len; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hM hpay
    exact hpays hM hpay

end PkExit

/-! ## Part 6: Every splitting pair deletes an incidence

Two combinatorial facts drive the charging of the packet exit.

* *A bit that no title splits is constant on a connected graph* (`bits_const_of_connected`). If
  every title's readers agree on a bit, the bit is constant along every walk, so a connected graph
  carries one value of it.
* *Lemma C.1 for the splitting pairs* (`card_le_deleted`). Suppose each pair of a set `S` splits
  its own front, i.e. the front has two readers that agree on the earlier pairs placed there and
  differ on this one. Then for every choice of losing bits, at least `|S|` front incidences are
  deleted. At each title, every splitting pair raises the number of classes of readers by one,
  and the surviving readers of a title form a single class. Unlike `lemma_C1_withFallback`, the
  other pairs may be constant, which is the case for the pairs without a neutral back. -/

section Split

variable {Buyer Title : Type*}

/-- **A bit that every title's readers agree on is constant on a connected graph.** -/
theorem bits_const_of_connected [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} (hc : G.toSimpleGraph.Connected)
    (f : Buyer → Bool) (hf : ∀ l, ∀ i₁ ∈ G.readers l, ∀ i₂ ∈ G.readers l, f i₁ = f i₂)
    (a b : Buyer) : f a = f b := by
  classical
  let g : Buyer ⊕ Title → Bool := fun u =>
    match u with
    | .inl i => f i
    | .inr l => if h : ∃ i, (i, l) ∈ G.edges then f h.choose else false
  have hadj : ∀ u v, G.toSimpleGraph.Adj u v → g u = g v := by
    intro u v huv
    rcases u with i | l <;> rcases v with i' | l'
    · exact absurd huv (by simp [BipOpenGraph.toSimpleGraph])
    · have he : (i, l') ∈ G.edges := huv
      have hex : ∃ i, (i, l') ∈ G.edges := ⟨i, he⟩
      simp only [g, dite_eq_left hex]
      exact hf l' i (BipOpenGraph.mem_readers.mpr he) _
        (BipOpenGraph.mem_readers.mpr hex.choose_spec)
    · have he : (i', l) ∈ G.edges := huv
      have hex : ∃ i, (i, l) ∈ G.edges := ⟨i', he⟩
      simp only [g, dite_eq_left hex]
      exact hf l _ (BipOpenGraph.mem_readers.mpr hex.choose_spec) i'
        (BipOpenGraph.mem_readers.mpr he)
    · exact absurd huv (by simp [BipOpenGraph.toSimpleGraph])
  have hwalk : ∀ {u v : Buyer ⊕ Title}, G.toSimpleGraph.Walk u v → g u = g v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨p⟩ := hc.preconnected (.inl a) (.inl b)
  exact hwalk p

/-- The signature of reader `i` on the pairs before `t` placed at title `l`. -/
def sigT [DecidableEq Title] {m : ℕ} (bits : Fin m → Buyer → Bool) (front : Fin m → Title)
    (l : Title) (t : ℕ) (i : Buyer) : Fin m → Option Bool :=
  fun q => if front q = l ∧ q.val < t then some (bits q i) else none

/-- **The classes of readers of a title grow with its splitting pairs.** -/
lemma cells_ge [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool) (front : Fin m → Title)
    (S : Finset (Fin m))
    (hS : ∀ s ∈ S, ∃ i₁ ∈ G.readers (front s), ∃ i₂ ∈ G.readers (front s),
      (∀ q : Fin m, q.val < s.val → front q = front s → bits q i₁ = bits q i₂) ∧
        bits s i₁ ≠ bits s i₂)
    (l : Title) (hne : (G.readers l).Nonempty) :
    ∀ t : ℕ, (S.filter fun s => front s = l ∧ s.val < t).card + 1 ≤
      ((G.readers l).image (sigT bits front l t)).card := by
  classical
  intro t
  induction t with
  | zero =>
      have h0 : (S.filter fun s => front s = l ∧ s.val < 0) = ∅ :=
        Finset.filter_false_of_mem fun s _ h => Nat.not_lt_zero _ h.2
      rw [h0, Finset.card_empty, zero_add]
      exact Finset.card_pos.mpr (hne.image _)
  | succ t ih =>
      set proj : (Fin m → Option Bool) → (Fin m → Option Bool) :=
        fun g q => if q.val < t then g q else none with hproj
      have hps : ∀ i, proj (sigT bits front l (t + 1) i) = sigT bits front l t i := by
        intro i; funext q
        simp only [hproj, sigT]
        by_cases hq : q.val < t
        · have hq' : q.val < t + 1 := by omega
          simp [hq, hq']
        · simp [hq]
      have himg : (G.readers l).image (sigT bits front l t) =
          ((G.readers l).image (sigT bits front l (t + 1))).image proj := by
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ => (hps i).symm
      have hmono : ((G.readers l).image (sigT bits front l t)).card ≤
          ((G.readers l).image (sigT bits front l (t + 1))).card := by
        rw [himg]; exact Finset.card_image_le
      by_cases hst : ∃ s ∈ S, front s = l ∧ s.val = t
      · obtain ⟨s, hsS, hsl, hsv⟩ := hst
        have hsplit : (S.filter fun s => front s = l ∧ s.val < t + 1) =
            insert s (S.filter fun s => front s = l ∧ s.val < t) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hxl, hxt⟩
            by_cases hxe : x.val = t
            · exact Or.inl (Fin.ext (hxe.trans hsv.symm))
            · exact Or.inr ⟨hx, hxl, by omega⟩
          · rintro (rfl | ⟨hx, hxl, hxt⟩)
            · exact ⟨hsS, hsl, by omega⟩
            · exact ⟨hx, hxl, by omega⟩
        have hnot : s ∉ S.filter fun s => front s = l ∧ s.val < t := by
          simp [hsv]
        rw [hsplit, Finset.card_insert_of_notMem hnot]
        obtain ⟨i₁, hi₁, i₂, hi₂, hsame, hbit⟩ := hS s hsS
        rw [hsl] at hi₁ hi₂
        have hlt : ((G.readers l).image (sigT bits front l t)).card <
            ((G.readers l).image (sigT bits front l (t + 1))).card := by
          rw [himg]
          refine lt_of_le_of_ne Finset.card_image_le fun heq => ?_
          have hinj := Finset.card_image_iff.mp heq
          have hx₁ : sigT bits front l (t + 1) i₁ ∈
              (G.readers l).image (sigT bits front l (t + 1)) := Finset.mem_image_of_mem _ hi₁
          have hx₂ : sigT bits front l (t + 1) i₂ ∈
              (G.readers l).image (sigT bits front l (t + 1)) := Finset.mem_image_of_mem _ hi₂
          have hpeq : proj (sigT bits front l (t + 1) i₁) = proj (sigT bits front l (t + 1) i₂) := by
            rw [hps, hps]
            funext q
            simp only [sigT]
            by_cases hq : front q = l ∧ q.val < t
            · rw [ite_eq_left hq, ite_eq_left hq]
              exact congrArg some (hsame q (by omega) (by rw [hq.1, hsl]))
            · rw [ite_eq_right hq, ite_eq_right hq]
          have := hinj hx₁ hx₂ hpeq
          have h2 := congrFun this s
          simp only [sigT, hsl, true_and, show s.val < t + 1 by omega, ite_true,
            Option.some.injEq] at h2
          exact hbit h2
        omega
      · have hsame : (S.filter fun s => front s = l ∧ s.val < t + 1) =
            (S.filter fun s => front s = l ∧ s.val < t) := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hxl, hxt⟩
            refine ⟨hx, hxl, ?_⟩
            by_contra hxt'
            exact hst ⟨x, hx, hxl, by omega⟩
          · rintro ⟨hx, hxl, hxt⟩
            exact ⟨hx, hxl, by omega⟩
        rw [hsame]
        omega

/-- **Lemma C.1 for the splitting pairs.** If every pair of `S` splits its own front, then for every
choice of losing bits at least `|S|` front incidences are deleted. -/
theorem card_le_deleted [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool) (front : Fin m → Title)
    (lose : Fin m → Bool) (S : Finset (Fin m))
    (hS : ∀ s ∈ S, ∃ i₁ ∈ G.readers (front s), ∃ i₂ ∈ G.readers (front s),
      (∀ q : Fin m, q.val < s.val → front q = front s → bits q i₁ = bits q i₂) ∧
        bits s i₁ ≠ bits s i₂) :
    S.card ≤ (deletedFrontEdges G bits front lose).card := by
  classical
  set D := deletedFrontEdges G bits front lose with hD
  have hper : ∀ l : Title, (S.filter fun s => front s = l).card ≤
      (D.filter fun e => e.2 = l).card := by
    intro l
    by_cases hne : (G.readers l).Nonempty
    · have h1 := cells_ge G bits front S hS l hne m
      have hfm : (S.filter fun s => front s = l ∧ s.val < m) = S.filter fun s => front s = l := by
        ext x; simp
      rw [hfm] at h1
      set del := (D.filter fun e => e.2 = l).image Prod.fst
      set g₀ : Fin m → Option Bool := fun q => if front q = l ∧ q.val < m then some (!lose q) else none
      have hsub : (G.readers l).image (sigT bits front l m) ⊆
          insert g₀ (del.image (sigT bits front l m)) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        by_cases hdel : (i, l) ∈ D
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_image.mpr ⟨(i, l), Finset.mem_filter.mpr ⟨hdel, rfl⟩, rfl⟩))
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          funext q
          simp only [sigT, g₀]
          by_cases hq : front q = l ∧ q.val < m
          · rw [ite_eq_left hq, ite_eq_left hq]
            congr 1
            have hnd : bits q i ≠ lose q := by
              intro h
              apply hdel
              simp only [hD, deletedFrontEdges, Finset.mem_filter]
              exact ⟨BipOpenGraph.mem_readers.mp hi, q, hq.1, h⟩
            cases hb : bits q i <;> cases hl : lose q <;> simp_all
          · rw [ite_eq_right hq, ite_eq_right hq]
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le g₀ (del.image (sigT bits front l m))
      have h4 : (del.image (sigT bits front l m)).card ≤ del.card := Finset.card_image_le
      have h5 : del.card ≤ (D.filter fun e => e.2 = l).card := Finset.card_image_le
      omega
    · have h0 : (S.filter fun s => front s = l) = ∅ := by
        refine Finset.filter_false_of_mem fun s hs hsl => hne ?_
        obtain ⟨i₁, hi₁, -⟩ := hS s hs
        rw [hsl] at hi₁
        exact ⟨i₁, hi₁⟩
      rw [h0, Finset.card_empty]
      exact Nat.zero_le _
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := front)
      (fun _ _ => Finset.mem_univ _),
    Finset.card_eq_sum_card_fiberwise (s := D) (t := Finset.univ) (f := Prod.snd)
      (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_le_sum fun l _ => hper l

end Split

/-! ## Part 7: The installed table loses a definite amount on a wrong bit

We work in units of the remainder, `w_a = v_a(pk.rem)`, as the payment does. Against the installed
matching `M`, a matching `M'` that hands a front to a row with the wrong bit loses `(α - κ)` there
(`inst_wrong_bit`). Elsewhere it gains at most the shortfall `t₀` of `M` on the posted table, the
back excess `k e_back`, and the parked packets at the depot. Every perfect matching puts exactly
one row at the depot, so the parked packets cancel up to the spread of `u_a / w_a` across the rows
(`abstract_loss`). The strict test makes this spread at most `16 k κ_S ≤ 16 α / 100`
(`uR_close`), so the wrong bit loses at least `α / 2` (Part 8). -/

section Loss

/-- One row of every perfect matching sits at title `d`. -/
lemma sum_ite_match {k : ℕ} (M : Fin k ≃ Fin k) (d : Fin k) (w : Fin k → ℝ) :
    ∑ a, (if d = M a then w a else 0) = w (M.symm d) := by
  rw [Finset.sum_eq_single (M.symm d)]
  · rw [ite_eq_left (M.apply_symm_apply d).symm]
  · intro b _ hb
    refine ite_eq_right fun h => hb ?_
    rw [h, M.symm_apply_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The arithmetic of the forcing loss.** If `M'` exceeds the posted table `P` by at most `e c_a`
and the shift `u_a` at title `d`, and loses `γ c_i` in row `i`, while `M` realizes the posted table
with the shift on top and has shortfall `t₀ w_a` on it, then in units of `w_a` the matching `M'`
scores at most `k (t₀ + 2 e) + 2 δ - γ` above `M`, where `δ` bounds the spread of `u_a / w_a`. -/
theorem abstract_loss {k : ℕ} (T P : Fin k → Fin k → ℝ) (bk c u : Fin k → ℝ)
    (M M' : Fin k ≃ Fin k) (d i : Fin k) {t₀ e γ δ U : ℝ}
    (hbk : ∀ a, 0 < bk a) (hcb : ∀ a, c a ≤ 2 * bk a) (hbc : bk i ≤ c i) (hγ : 0 ≤ γ)
    (he : 0 ≤ e)
    (hup : ∀ a, T a (M' a) ≤ P a (M' a) + e * c a + (if d = M' a then u a else 0) -
      (if a = i then γ * c i else 0))
    (hlo : ∀ a, P a (M a) + (if d = M a then u a else 0) ≤ T a (M a))
    (hsf : ∀ a, P a (M' a) ≤ P a (M a) + t₀ * bk a)
    (hw : ∀ a, |u a / bk a - U| ≤ δ) :
    ∑ a, T a (M' a) / bk a ≤ ∑ a, T a (M a) / bk a + k * (t₀ + 2 * e) + 2 * δ - γ := by
  have key : ∀ a, T a (M' a) / bk a ≤ T a (M a) / bk a + (t₀ + 2 * e) +
      (if d = M' a then u a / bk a else 0) - (if d = M a then u a / bk a else 0) -
      (if a = i then γ else 0) := by
    intro a
    have hb := hbk a
    have h1 := hup a
    have h2 := hlo a
    have h3 := hsf a
    have hec : e * c a ≤ 2 * e * bk a := by nlinarith [hcb a]
    have hi' : (if a = i then γ * bk a else 0) ≤ (if a = i then γ * c i else 0) := by
      split_ifs with h
      · subst h; exact mul_le_mul_of_nonneg_left hbc hγ
      · exact le_rfl
    have hmain : T a (M' a) ≤ T a (M a) + (t₀ + 2 * e) * bk a + (if d = M' a then u a else 0) -
        (if d = M a then u a else 0) - (if a = i then γ * bk a else 0) := by
      nlinarith
    have hR : T a (M a) / bk a + (t₀ + 2 * e) + (if d = M' a then u a / bk a else 0) -
        (if d = M a then u a / bk a else 0) - (if a = i then γ else 0) =
        (T a (M a) + (t₀ + 2 * e) * bk a + (if d = M' a then u a else 0) -
          (if d = M a then u a else 0) - (if a = i then γ * bk a else 0)) / bk a := by
      rw [eq_div_iff hb.ne']
      split_ifs <;> field_simp <;> ring
    rw [hR]
    exact div_le_div_of_nonneg_right hmain hb.le
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sum_ite_match M' d (fun a => u a / bk a), sum_ite_match M d (fun a => u a / bk a),
    Finset.sum_ite_eq' Finset.univ i (fun _ => γ)] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have hw1 := abs_le.mp (hw (M'.symm d))
  have hw2 := abs_le.mp (hw (M.symm d))
  linarith [hw1.1, hw1.2, hw2.1, hw2.2]

/-- **A ratio of slightly perturbed sums stays close**: `(Y_S + D_S) / (1 - Y - D)` is within
`8 ε` of `Y_S / (1 - Y)` when `|D_S|, |D| ≤ ε ≤ 1/8` and `0 ≤ Y_S ≤ Y ≤ 1/4`. -/
lemma ratio_close {Ys Y Ds D ε : ℝ} (hY0 : 0 ≤ Ys) (hYs : Ys ≤ Y) (hY : Y ≤ 1 / 4)
    (hDs : |Ds| ≤ ε) (hD : |D| ≤ ε) (hε : ε ≤ 1 / 8) :
    |(Ys + Ds) / (1 - Y - D) - Ys / (1 - Y)| ≤ 8 * ε := by
  have hD' := abs_le.mp hD
  have hε0 : 0 ≤ ε := (abs_nonneg D).trans hD
  have hA0 : 0 < 1 - Y - D := by linarith
  have hB0 : 0 < 1 - Y := by linarith
  have hAB : 3 / 8 ≤ (1 - Y - D) * (1 - Y) := by nlinarith
  rw [div_sub_div _ _ hA0.ne' hB0.ne', abs_div, abs_of_pos (mul_pos hA0 hB0),
    div_le_iff₀ (mul_pos hA0 hB0)]
  have hnum : (Ys + Ds) * (1 - Y) - (1 - Y - D) * Ys = Ds * (1 - Y) + Ys * D := by ring
  rw [hnum]
  have h1 : |Ds * (1 - Y) + Ys * D| ≤ |Ds| * (1 - Y) + Ys * |D| := by
    calc |Ds * (1 - Y) + Ys * D| ≤ |Ds * (1 - Y)| + |Ys * D| := abs_add_le _ _
      _ = |Ds| * (1 - Y) + Ys * |D| := by
        rw [abs_mul, abs_mul, abs_of_pos hB0, abs_of_nonneg hY0]
  have h2 : |Ds| * (1 - Y) ≤ ε := by nlinarith [abs_nonneg Ds]
  have h3 : Ys * |D| ≤ ε / 4 := by nlinarith [abs_nonneg D]
  nlinarith

end Loss

section Concentrate

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The reserve splits into the packets and the remainder** in every row. -/
lemma cR_split (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk)
    (a : Fin k) : cR r a = ∑ s, pk.vals a s + inp.mval V a pk.rem.toSet := by
  have hdisj := hpk.consec.pairwise_disjoint
  have hadd : inp.mval V a r.v2.lay.S.C0.toSet =
      ∑ t, inp.mval V a (pkSlots pk.I pk.rem t).toSet := by
    rw [← hpk.union]
    exact measureReal_iUnion_fintype (μ := (V (inp.reader a)).measure) hdisj
      (fun t => CakeSlot.measurableSet _)
  rw [Fin.sum_univ_castSucc] at hadd
  simp only [pkSlots, Fin.lastCases_castSucc, Fin.lastCases_last] at hadd
  rw [cR_eq hinp hr, hadd]
  congr 1
  exact Finset.sum_congr rfl fun s _ => (hpk.vals a s).symm

/-- The remainder is worth at most the reserve. -/
lemma rem_le_cR (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : PkCut.Valid V inp r pk)
    (a : Fin k) : inp.mval V a pk.rem.toSet ≤ cR r a := by
  rw [cR_eq hinp hr]
  exact CakeValuation.val_mono _ (rem_sub_C0 hpk)

/-- The pairs whose packet is parked at the depot. -/
noncomputable def ySum (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (M : Fin k ≃ Fin k) : ℝ := by
  classical
  exact ∑ s, if s ∈ nbR inp r ∧ TakesR inp hk r pk M s then yR r s else 0

/-- **The parked packets shift every row by nearly the same fraction of its remainder**:
`u_a / v_a(pk.rem)` is within `8 k κ_S` of `Y_S / (1 - Y)` in every row. -/
theorem uR_close (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k) (M : Fin k ≃ Fin k)
    (a : Fin k) :
    |uR inp hk r pk M a / inp.mval V a pk.rem.toSet -
        ySum (inp := inp) hk r pk M / (1 - ∑ s, yR r s)| ≤ 8 * (k * κS k) := by
  classical
  have hc := cR_pos hinp hr hreg.2.2.1 a
  set c := cR r a with hcdef
  set S : Fin r.v2.lay.S.numForeground → Prop := fun s => s ∈ nbR inp r ∧ TakesR inp hk r pk M s
  set dd : Fin r.v2.lay.S.numForeground → ℝ := fun s => (pk.vals a s - yR r s * c) / c with hdd
  have hval : ∀ s, pk.vals a s = (yR r s + dd s) * c := fun s => by
    simp only [hdd]; field_simp; ring
  have hdd_le : ∀ s, |dd s| ≤ κS k := fun s => by
    simp only [hdd]
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    exact hst a s
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have hκ0 := (κS_pos hk).le
  have hsumd : ∀ P : Fin r.v2.lay.S.numForeground → Prop, [DecidablePred P] →
      |∑ s, if P s then dd s else 0| ≤ k * κS k := by
    intro P _
    calc |∑ s, if P s then dd s else 0| ≤ ∑ s, |if P s then dd s else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin r.v2.lay.S.numForeground, κS k := by
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs
          · exact hdd_le s
          · rw [abs_zero]; exact hκ0
      _ = (r.v2.lay.S.numForeground : ℝ) * κS k := by simp
      _ ≤ k * κS k := mul_le_mul_of_nonneg_right hm hκ0
  set Ys := ySum (inp := inp) hk r pk M
  set Y := ∑ s, yR r s
  set Ds := ∑ s, if S s then dd s else 0
  set D := ∑ s, if True then dd s else 0
  have hu : uR inp hk r pk M a = (Ys + Ds) * c := by
    simp only [uR, Ys, ySum, Ds, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [hval]
    · ring
  have hbk : inp.mval V a pk.rem.toSet = (1 - Y - D) * c := by
    have h := cR_split hinp hr hpk.toValid a
    have hsv : ∑ s, pk.vals a s = (Y + D) * c := by
      simp only [Y, D, ite_true, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => hval s
    rw [← hcdef] at h
    linarith
  rw [hu, hbk, mul_div_mul_right _ _ hc.ne']
  have hY : Y ≤ 1 / 4 := by
    have h1 := sum_yR_le hr hreg.1 hk
    have h2 := k_qS_le hk
    linarith
  have hYs : Ys ≤ Y := Finset.sum_le_sum fun s _ => by
    split_ifs
    · exact le_rfl
    · exact yR_nonneg hk s
  have hY0 : 0 ≤ Ys := Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact yR_nonneg hk s
    · exact le_rfl
  have hε : (k : ℝ) * κS k ≤ 1 / 8 := by
    have h1 := m_κS_le hk (le_refl k)
    have h2 : αN (qS k) k ≤ qS k / 30 := αN_le (yp_pos hk 498).le
    have h3 := qS_le_one hk
    linarith
  exact ratio_close hY0 hYs hY (hsumd S) (hsumd fun _ => True) hε

end Concentrate

/-! ## Part 8: The packet exit pays

We now prove that the placement of the packet exit pays (`pkPlacement_pays`), which makes the
packet exit return a verified outcome with the guarantee of the audit (`runPacketExit_done`).

* *The table relations* (`score_le_post`, `post_le_score`, `score_wrong_bit`) sum the per-pair
  comparisons of Part 3 over the pairs.
* *The forcing loss* (`pk_forcing_loss`). In units of the remainder, every incidence at a front
  whose reader has the other bit than the holder loses at least `α / 2`, by `abstract_loss` and
  `uR_close`. So the payment deletes all of them.
* *The shortfall* (`pk_shortfall`). The installed matching has shortfall at most
  `t₀ + 2 k e_back + k q` on the installed table in units of the remainder, small enough for
  `lplan_exists`.
* *Progress* (`pk_modelOK`). Lemma C.1 for the splitting pairs (`card_le_deleted`) gives the
  dichotomy. If every neutral pair splits some title, Lemma C.1 places it at a splitting front,
  so at least `|nb| ≥ m / 4 ≥ c_ord d_j` incidences are deleted. At a sparse root entrance this is
  an ordinary batch (`rootBatch_event`). In an enclosed call the fronts are public, so the
  deletions are active, and `ActivePublicNotRetained` makes them an ordinary batch
  (`enclosedBatch_event`). If some neutral pair splits no title, every title's surviving readers
  agree on its bit, while the reference buyer and the witness disagree, so the kept graph is not
  connected (`bits_const_of_connected`), which is a graph split. -/

section Pays

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_def k_mul_y)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Y : PkExitIn n K k}

/-! ### Constants -/

lemma kyp (hk : 1 ≤ k) (a : ℕ) : (k : ℝ) * yp k (a + 1) = yp k a / 1000 := by
  have h1 : yp k 1 = (N_prec k)⁻¹ := by rw [OracleDenseC2Prelim.yp_def, pow_one]
  rw [yp_add, h1, mul_comm, mul_assoc, mul_comm (N_prec k)⁻¹, k_mul_y hk]
  ring

/-- `k t₀ + 2 k^2 e_back ≤ α / 5` for `t₀ ≤ N^{-1000}`. -/
lemma small_le_α (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 1000) :
    (k : ℝ) * t₀ + 2 * (k * (k * eBack k)) ≤ αN (qS k) k / 5 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : (k : ℝ) * yp k 1000 = yp k 999 / 1000 := kyp hk 999
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * yp k 746 = yp k 745 / 1000 := kyp hk 745
  have e4 : (k : ℝ) * yp k 745 = yp k 744 / 1000 := kyp hk 744
  have h999 := yp_anti hk (show 745 ≤ 999 by norm_num)
  have h744 := yp_anti hk (show 498 ≤ 744 by norm_num)
  have hp745 := yp_pos hk 745
  have hkt : (k : ℝ) * t₀ ≤ yp k 999 / 1000 := by rw [← e1]; nlinarith
  have hkk : (k : ℝ) * (k * eBack k) = yp k 745 / 1000000 := by
    rw [e2, mul_div_assoc', e3]; ring
  have hL : (k : ℝ) * t₀ + 2 * (k * (k * eBack k)) ≤ 2 * yp k 745 := by
    rw [hkk]; linarith
  unfold αN
  rw [show qS k / (30 * ((k : ℝ) + 1)) / 5 = qS k / (150 * ((k : ℝ) + 1)) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  have h2 : 2 * yp k 745 * (150 * ((k : ℝ) + 1)) ≤ yp k 744 * (3 / 5) := by
    have : 2 * yp k 745 * (150 * ((k : ℝ) + 1)) ≤ 600 * ((k : ℝ) * yp k 745) := by nlinarith
    rw [e4] at this; linarith
  have hq : yp k 744 ≤ qS k := h744
  have hp744 := yp_pos hk 744
  nlinarith [mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ 150 * ((k : ℝ) + 1))]

/-- The shortfall constant fits `lplan_exists`: `8 k^2 (t₀ + 2 k e_back + k q) ≤ 1`. -/
lemma short_const (hk : 1 ≤ k) {t₀ : ℝ} (ht : t₀ ≤ yp k 1000) :
    8 * (k : ℝ) ^ 2 * (t₀ + 2 * (k * eBack k) + k * qS k) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * yp k 1000 = yp k 999 / 1000 := kyp hk 999
  have e1' : (k : ℝ) * yp k 999 = yp k 998 / 1000 := kyp hk 998
  have e2 : (k : ℝ) * eBack k = yp k 746 / 1000 := kyp hk 746
  have e3 : (k : ℝ) * yp k 746 = yp k 745 / 1000 := kyp hk 745
  have e4 : (k : ℝ) * yp k 745 = yp k 744 / 1000 := kyp hk 744
  have f1 : (k : ℝ) * qS k = yp k 497 / 1000 := kyp hk 497
  have f2 : (k : ℝ) * yp k 497 = yp k 496 / 1000 := kyp hk 496
  have f3 : (k : ℝ) * yp k 496 = yp k 495 / 1000 := kyp hk 495
  have b1 := yp_le_one hk 998
  have b2 := yp_le_one hk 744
  have b3 := yp_le_one hk 495
  have hpos := yp_pos hk 1000
  have hkt : (k : ℝ) ^ 2 * t₀ ≤ yp k 998 / 1000000 := by
    have : (k : ℝ) ^ 2 * t₀ ≤ (k : ℝ) ^ 2 * yp k 1000 := mul_le_mul_of_nonneg_left ht (by positivity)
    have e : (k : ℝ) ^ 2 * yp k 1000 = yp k 998 / 1000000 :=
      calc (k : ℝ) ^ 2 * yp k 1000 = k * (k * yp k 1000) := by ring
        _ = k * yp k 999 / 1000 := by rw [e1]; ring
        _ = yp k 998 / 1000000 := by rw [e1']; ring
    linarith
  have hke : (k : ℝ) ^ 2 * (k * eBack k) = yp k 744 / 1000000000 :=
    calc (k : ℝ) ^ 2 * (k * eBack k) = k * (k * (k * eBack k)) := by ring
      _ = k * (k * yp k 746) / 1000 := by rw [e2]; ring
      _ = k * yp k 745 / 1000000 := by rw [e3]; ring
      _ = yp k 744 / 1000000000 := by rw [e4]; ring
  have hkq : (k : ℝ) ^ 2 * (k * qS k) = yp k 495 / 1000000000 :=
    calc (k : ℝ) ^ 2 * (k * qS k) = k * (k * (k * qS k)) := by ring
      _ = k * (k * yp k 497) / 1000 := by rw [f1]; ring
      _ = k * yp k 496 / 1000000 := by rw [f2]; ring
      _ = yp k 495 / 1000000000 := by rw [f3]; ring
  have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * (k * eBack k) + k * qS k) =
      8 * ((k : ℝ) ^ 2 * t₀) + 16 * ((k : ℝ) ^ 2 * (k * eBack k)) + 8 * ((k : ℝ) ^ 2 * (k * qS k)) := by
    ring
  rw [this, hke, hkq]
  linarith

/-- The payment threshold `α / 2` is far above the floor `k N^{-2000}`. -/
lemma thr_ge (hk : 1 ≤ k) : (k : ℝ) * ypow k 2000 ≤ αN (qS k) k / 2 := by
  have e0 : ypow k 2000 = yp k 2000 := by rw [← ypow_def, OracleDenseC2Prelim.yp_def]
  have e1 : (k : ℝ) * yp k 2000 = yp k 1999 / 1000 := kyp hk 1999
  have e2 : (k : ℝ) * yp k 1999 = yp k 1998 / 1000 := kyp hk 1998
  have h1 := yp_anti hk (show 498 ≤ 1998 by norm_num)
  have hp := yp_pos hk 1999
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [e0, e1]
  unfold αN
  rw [show qS k / (30 * ((k : ℝ) + 1)) / 2 = qS k / (60 * ((k : ℝ) + 1)) by field_simp; ring,
    le_div_iff₀ (by positivity)]
  have : yp k 1999 / 1000 * (60 * ((k : ℝ) + 1)) ≤ 120 * ((k : ℝ) * yp k 1999) / 1000 := by
    nlinarith
  rw [e2] at this
  have hq : yp k 1998 ≤ qS k := h1
  linarith

/-- The heavy cutoff is at most `500 m`, so `c_ord d_j ≤ m / 4`. -/
lemma cord_le_nb (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) :
    TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ ((nbR inp r).card : ℝ) := by
  have h4 : r.v2.lay.S.numForeground ≤ 4 * (nbR inp r).card := hreg.2.2.2
  have hm := nf_eq hr hreg.1
  have hd : GlobalComplexity.cutoffD K inp.j ≤ 500 * mS inp := by
    unfold mS GlobalComplexity.cutoffD
    have hT := GlobalComplexity.scaleT_pos inp.j
    have h1 : K / GlobalComplexity.scaleT inp.j ≤ K := Nat.div_le_self _ _
    have h2 : K / GlobalComplexity.scaleT inp.j ≤ GlobalComplexity.stockM K inp.j := by
      unfold GlobalComplexity.stockM
      exact Nat.div_le_div_right (by omega)
    have h3 := hinp.K_lt
    rcases le_total k (max 1 (GlobalComplexity.stockM K inp.j)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hd' : (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ 500 * (mS inp : ℝ) := by exact_mod_cast hd
  have h4' : (mS inp : ℝ) ≤ 4 * ((nbR inp r).card : ℝ) := by rw [← hm]; exact_mod_cast h4
  unfold TK.c_ord_trial
  nlinarith

/-! ### The table relations -/

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

lemma score_eq (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r))
    (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) (a l : Fin k) :
    inp.score V (instHold inp hk r pk Y) a l - postTable inp V hk r pk Y a l =
      ∑ s, instC inp hk r pk Y.M s a l - ∑ s, postC inp hk r pk s a l := by
  unfold EnclosedLevelInput.score postTable
  rw [mval_instHold hr hk hsite hreg hpk (pkPieces hk hY) a l]
  ring

/-- **Every row receives at most its posted value**, up to `k e_back c_a` and the parked
packets at the depot. -/
theorem score_le_post (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    inp.score V (instHold inp hk r pk Y) a l ≤ postTable inp V hk r pk Y a l +
      k * eBack k * cR r a + (if depot₀ inp = l then uR inp hk r pk Y.M a else 0) := by
  have h := score_eq hr hsite hreg hpk hk hY a l
  have hsum : ∑ s, instC inp hk r pk Y.M s a l ≤
      ∑ s, (postC inp hk r pk s a l + eBack k * cR r a + dshift inp hk r pk Y.M s a l) :=
    Finset.sum_le_sum fun s _ => inst_le_post hinp hr hk Y.M s hal
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dshift, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have he : 0 ≤ eBack k * cR r a := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr a)
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r a) ≤ k * eBack k * cR r a := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith

/-- **The matched holder receives at least her posted value**, with the parked packets on top. -/
theorem post_le_score (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk) (h : Fin k) :
    postTable inp V hk r pk Y h (Y.M h) +
        (if depot₀ inp = Y.M h then uR inp hk r pk Y.M h else 0) ≤
      inp.score V (instHold inp hk r pk Y) h (Y.M h) := by
  have e := score_eq hr hsite hreg hpk hk hY h (Y.M h)
  have hsum : ∑ s, (postC inp hk r pk s h (Y.M h) + dshift inp hk r pk Y.M s h (Y.M h)) ≤
      ∑ s, instC inp hk r pk Y.M s h (Y.M h) :=
    Finset.sum_le_sum fun s _ => inst_ge_matched hk Y.M s h
  rw [Finset.sum_add_distrib, sum_dshift] at hsum
  linarith

/-- **A wrong bit at a front loses `(α - κ) c_i`** in the installed table. -/
theorem score_wrong_bit (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk) {s : Fin r.v2.lay.S.numForeground}
    (hs : s ∈ nbR inp r) {i : Fin k} (hil : (i, frontR inp hk r s) ∈ inp.G.edges)
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r Y.M s)) :
    inp.score V (instHold inp hk r pk Y) i (frontR inp hk r s) ≤
      postTable inp V hk r pk Y i (frontR inp hk r s) + k * eBack k * cR r i +
        (if depot₀ inp = frontR inp hk r s then uR inp hk r pk Y.M i else 0) -
        (αN (qS k) k - κN (qS k) k) * cR r i := by
  classical
  set f := frontR inp hk r s
  have h := score_eq hr hsite hreg hpk.toValid hk hY i f
  have he : 0 ≤ eBack k * cR r i := mul_nonneg (eBack_nonneg hk) (cR_nonneg' hinp hr i)
  have hsum : ∑ s', instC inp hk r pk Y.M s' i f ≤
      ∑ s', (postC inp hk r pk s' i f + eBack k * cR r i + dshift inp hk r pk Y.M s' i f -
        (if s' = s then (αN (qS k) k - κN (qS k) k) * cR r i else 0)) := by
    refine Finset.sum_le_sum fun s' _ => ?_
    split_ifs with hss
    · subst hss
      have := inst_wrong_bit hinp hr hk hpk hreg.2.2.1 Y.M hs hbit
      linarith
    · have := inst_le_post (pk := pk) hinp hr hk Y.M s' hil
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dshift,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ s] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
  have : (r.v2.lay.S.numForeground : ℝ) * (eBack k * cR r i) ≤ k * eBack k * cR r i := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm he
  linarith

/-! ### The forcing loss and the shortfall -/

/-- The remainder in every row is positive, at least half the reserve and at most the reserve. -/
lemma rem_facts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (a : Fin k) :
    0 < inp.mval V a pk.rem.toSet ∧ cR r a ≤ 2 * inp.mval V a pk.rem.toSet ∧
      inp.mval V a pk.rem.toSet ≤ cR r a := by
  have h1 := rem_ge_half hinp hr hreg.1 hpk a
  have h2 := cR_pos hinp hr hreg.2.2.1 a
  exact ⟨by linarith, by linarith, rem_le_cR hinp hr hpk.toValid a⟩

/-- The installed table on the graph is the score of the installed holdings. -/
lemma gTable_edge (hk : 1 ≤ k) {a l : Fin k} (h : (a, l) ∈ inp.G.edges) :
    gTable V inp (instHold inp hk r pk Y) a l = inp.score V (instHold inp hk r pk Y) a l := by
  unfold gTable; rw [ite_eq_left h]

/-- **Every wrong bit at a front loses `α / 2`** in units of the remainder. -/
theorem pk_forcing_loss (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hst : StrictPass r pk) (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk)
    (hM : inp.G.perfectMatchings.Nonempty) {s : Fin r.v2.lay.S.numForeground}
    (hs : s ∈ nbR inp r) {i : Fin k} (hil : (i, frontR inp hk r s) ∈ inp.G.edges)
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r Y.M s)) :
    inp.G.HasForcingLossAtLeast hM
      (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
      (αN (qS k) k / 2) i (frontR inp hk r s) := by
  classical
  intro M' hM'
  obtain ⟨hM'm, hM'i⟩ := BipOpenGraph.mem_matchingsThrough.mp hM'
  have hM'p := BipOpenGraph.mem_perfectMatchings.mp hM'm
  have hq := yp_pos hk 498
  have hγ : 0 ≤ αN (qS k) k - κN (qS k) k := by
    have : κN (qS k) k < αN (qS k) k := κN_lt_αN hq
    linarith
  have he : 0 ≤ (k : ℝ) * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hloss := abstract_loss (gTable V inp (instHold inp hk r pk Y))
    (postTable inp V hk r pk Y) (fun a => inp.mval V a pk.rem.toSet) (cR r) (uR inp hk r pk Y.M) Y.M M' (depot₀ inp) i
    (t₀ := Y.t₀) (e := k * eBack k) (γ := αN (qS k) k - κN (qS k) k) (δ := 8 * (k * κS k))
    (U := ySum (inp := inp) hk r pk Y.M / (1 - ∑ s, yR r s))
    (fun a => (rem_facts hinp hr hreg hpk a).1) (fun a => (rem_facts hinp hr hreg hpk a).2.1)
    (rem_facts hinp hr hreg hpk i).2.2 hγ he
    (fun a => by
      rw [gTable_edge hk (hM'p a)]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hM'i]
        exact score_wrong_bit hinp hr hsite hreg hpk hk hY hs hil hbit
      · rw [ite_eq_right hai, sub_zero]
        exact score_le_post hinp hr hsite hreg hpk.toValid hk hY (hM'p a))
    (fun a => by
      rw [gTable_edge hk (hY.matching a)]
      exact post_le_score hr hsite hreg hpk.toValid hk hY a)
    (fun a => by
      have h1 := BipOpenGraph.sub_le_rowShortfall (postTable inp V hk r pk Y) Y.M (hM'p a)
      have h2 := hY.posted a
      linarith)
    (fun a => uR_close hinp hr hreg hpk hst hk Y.M a)
  have hmax := BipOpenGraph.matchingScore_le_maxMatchingScore inp.G hM
    (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
    (BipOpenGraph.mem_perfectMatchings.mpr hY.matching)
  have hsmall := small_le_α hk hY.t₀_le
  have hκS : (k : ℝ) * κS k ≤ αN (qS k) k / 100 := m_κS_le hk le_rfl
  have hκ : κN (qS k) k = αN (qS k) k / 10 := rfl
  unfold BipOpenGraph.matchingScore at hmax ⊢
  nlinarith

/-- **The shortfall of the installed matching** on the installed table, in units of the
remainder. -/
theorem pk_shortfall (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r)
    (hk : 1 ≤ k) (hY : Y.Valid C_w j₀ V inp blk hk r pk) (a : Fin k) :
    inp.G.rowShortfall
      (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet) Y.M a ≤
      Y.t₀ + 2 * (k * eBack k) + k * qS k := by
  classical
  obtain ⟨hb, hcb, hbc⟩ := rem_facts hinp hr hreg hpk a
  set bk := inp.mval V a pk.rem.toSet
  have hc := cR_nonneg' hinp hr a
  have ht0 : 0 ≤ Y.t₀ := by
    have h1 := BipOpenGraph.rowShortfall_nonneg_of_mem (postTable inp V hk r pk Y) (hY.matching a)
    have h2 := hY.posted a
    by_contra hneg
    push Not at hneg
    have : Y.t₀ * bk < 0 := mul_neg_of_neg_of_pos hneg hb
    linarith
  -- the parked packets are worth at most `k q c_a / 2`
  have hu : uR inp hk r pk Y.M a ≤ k * qS k * bk := by
    have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hreg.1
    have hq := yp_pos hk 498
    have hκ := κN_le (k := k) hk
    have h1 : uR inp hk r pk Y.M a ≤ ∑ s, pk.vals a s := Finset.sum_le_sum fun s _ => by
      split_ifs
      · exact le_rfl
      · exact vals_nonneg hpk.toValid a s
    have h2 : ∑ s, pk.vals a s ≤ ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 2) * cR r a :=
      Finset.sum_le_sum fun s _ => by
        have := pk_le hk hpk a s hc
        nlinarith
    have hq' : 0 < qS k := hq
    have h3 : ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 2) * cR r a ≤ k * ((qS k / 2) * cR r a) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (mul_nonneg (by linarith) hc)
    have h4 : (k : ℝ) * ((qS k / 2) * cR r a) ≤ k * qS k * bk := by
      have : (0 : ℝ) ≤ k * qS k := mul_nonneg (Nat.cast_nonneg k) hq'.le
      nlinarith
    linarith
  have hu0 : 0 ≤ uR inp hk r pk Y.M a :=
    Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact vals_nonneg hpk.toValid a s
      · exact le_rfl
  have hne : (inp.G.neighbors a).Nonempty := ⟨Y.M a, inp.G.mem_neighbors.mpr (hY.matching a)⟩
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hal := inp.G.mem_neighbors.mp hl
  dsimp only
  rw [gTable_edge hk hal, gTable_edge hk (hY.matching a), ← sub_div, div_le_iff₀ hb]
  have h1 := score_le_post hinp hr hsite hreg hpk.toValid hk hY hal
  have h2 := post_le_score hr hsite hreg hpk.toValid hk hY a
  have h3 := BipOpenGraph.sub_le_rowShortfall (postTable inp V hk r pk Y) Y.M hal
  have h4 := hY.posted a
  have h5 : (if depot₀ inp = l then uR inp hk r pk Y.M a else 0) ≤ uR inp hk r pk Y.M a := by
    split_ifs
    · exact le_rfl
    · exact hu0
  have h6 : 0 ≤ (if depot₀ inp = Y.M a then uR inp hk r pk Y.M a else 0) := by
    split_ifs
    · exact hu0
    · exact le_rfl
  have he : (k : ℝ) * eBack k * cR r a ≤ 2 * (k * eBack k) * bk := by
    have : (0 : ℝ) ≤ k * eBack k := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
    nlinarith
  nlinarith

end Pays

/-! ## Part 9: Progress and completeness of the packet exit -/

section Progress

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {Y : PkExitIn n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

variable (inp) in
/-- The losing bits at the fronts: the bit that the holder of the front does not have. -/
noncomputable def loseR (hk : 1 ≤ k) (r : FinePrelimReady n K k) (M : Fin k ≃ Fin k) :
    Fin r.v2.lay.S.numForeground → Bool :=
  fun s => !fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s (holder inp hk r M s)

variable (inp) in
/-- **The deleted front incidences**: the readers of a front whose bit differs from the holder's. -/
noncomputable def delR (hk : 1 ≤ k) (r : FinePrelimReady n K k) (M : Fin k ≃ Fin k) :
    Finset (Fin k × Fin k) :=
  deletedFrontEdges inp.G (fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead) (frontR inp hk r)
    (loseR inp hk r M)

lemma fBits_nb {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) (x : Fin k) :
    fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s x = LastScale.thresholdBits (zR r) (yR r) s x := by
  classical
  have hs' : s ∈ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead := hs
  unfold fBits
  rw [ite_eq_left hs']
  rfl

lemma fBits_not_nb {s : Fin r.v2.lay.S.numForeground} (hs : s ∉ nbR inp r) (x : Fin k) :
    fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s x = false := by
  classical
  have hs' : s ∉ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead := hs
  unfold fBits
  rw [ite_eq_right hs']

/-- A deleted incidence sits at the front of a neutral pair, and its reader's bit differs from the
holder's. -/
lemma mem_delR (hk : 1 ≤ k) (M : Fin k ≃ Fin k) {e : Fin k × Fin k} (he : e ∈ delR inp hk r M) :
    e ∈ inp.G.edges ∧ ∃ s ∈ nbR inp r, frontR inp hk r s = e.2 ∧
      LastScale.thresholdBits (zR r) (yR r) s e.1 ≠
        LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r M s) := by
  classical
  unfold delR deletedFrontEdges at he
  obtain ⟨hG, s, hfs, hbit⟩ := Finset.mem_filter.mp he
  refine ⟨hG, s, ?_, hfs, ?_⟩
  · by_contra hs
    unfold loseR at hbit
    rw [fBits_not_nb hs, fBits_not_nb hs] at hbit
    exact Bool.noConfusion hbit
  · have hs : s ∈ nbR inp r := by
      by_contra hs
      unfold loseR at hbit
      rw [fBits_not_nb hs, fBits_not_nb hs] at hbit
      exact Bool.noConfusion hbit
    unfold loseR at hbit
    rw [fBits_nb hs, fBits_nb hs] at hbit
    rw [hbit]
    cases LastScale.thresholdBits (zR r) (yR r) s (holder inp hk r M s) <;> decide

/-- The scaled installed table. -/
noncomputable def pkTable (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (Y : PkExitIn n K k) : Fin k → Fin k → ℝ :=
  fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet

lemma model_eq (hk : 1 ≤ k) (c : Unit) :
    (pkPlacement inp hk r pk Y).model V inp c = pkTable V inp hk r pk Y := by
  funext a l
  show gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a (TK.slotListSet [pk.rem]) = _
  rw [TK.slotListSet_singleton]
  rfl

lemma bank_eq (hk : 1 ≤ k) :
    (pkPlacement inp hk r pk Y).bankTrue V inp = fun a => inp.mval V a pk.rem.toSet := by
  funext a
  show inp.mval V a (TK.slotListSet [pk.rem]) = _
  rw [TK.slotListSet_singleton]

lemma bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **The installed table predicts progress**: the payment at loss `α / 2` deletes incidences and
either is a charged ordinary batch or splits the graph. -/
theorem pk_modelOK (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) (hM : inp.G.perfectMatchings.Nonempty)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    ModelOK inp hM (pkTable V inp hk r pk Y) (αN (qS k) k / 2) := by
  classical
  set fB := fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead with hfB
  set kept := keptGraph inp hM (pkTable V inp hk r pk Y) (αN (qS k) k / 2) with hkept
  have hsubK : kept.edges ⊆ inp.G.edges := BipOpenGraph.retainedGraph_edges_subset _ _ _ _
  have hnotK : ∀ e ∈ delR inp hk r Y.M, e ∉ kept.edges := by
    intro e he hek
    obtain ⟨hG, s, hs, hfs, hbit⟩ := mem_delR hk Y.M he
    have hil : (e.1, frontR inp hk r s) ∈ inp.G.edges := by rw [hfs]; exact hG
    have hloss := pk_forcing_loss hinp hr hsite hreg hpk hst hk hY hM hs hil hbit
    rw [hfs] at hloss
    exact ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mp hek).2 hloss
  by_cases hall : ∀ s ∈ nbR inp r, ∃ l, ∃ i₁ ∈ inp.G.readers l, ∃ i₂ ∈ inp.G.readers l,
      (∀ q : Fin r.v2.lay.S.numForeground, q.val < s.val → frontR inp hk r q = l →
        fB q i₁ = fB q i₂) ∧ fB s i₁ ≠ fB s i₂
  · -- every neutral pair splits some title: a charged batch of deletions
    have hsplit : ∀ s ∈ nbR inp r, ∃ i₁ ∈ inp.G.readers (frontR inp hk r s),
        ∃ i₂ ∈ inp.G.readers (frontR inp hk r s),
        (∀ q : Fin r.v2.lay.S.numForeground, q.val < s.val →
          frontR inp hk r q = frontR inp hk r s → fB q i₁ = fB q i₂) ∧ fB s i₁ ≠ fB s i₂ :=
      fun s hs => chooseFronts_splits inp.G fB
        (fun s => otherT hk (backN inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s)) s (hall s hs)
    have hcount := card_le_deleted inp.G fB (frontR inp hk r) (loseR inp hk r Y.M) (nbR inp r)
      hsplit
    have hm1 : 1 ≤ r.v2.lay.S.numForeground := by
      rw [nf_eq hr hreg.1]; unfold mS; omega
    have hnb : 0 < (nbR inp r).card := by
      have h4 : r.v2.lay.S.numForeground ≤ 4 * (nbR inp r).card := hreg.2.2.2
      omega
    have hdne : (delR inp hk r Y.M).Nonempty := by
      have e : (delR inp hk r Y.M).card =
          (deletedFrontEdges inp.G fB (frontR inp hk r) (loseR inp hk r Y.M)).card := rfl
      rw [← Finset.card_pos, e]; omega
    obtain ⟨e₀, he₀⟩ := hdne
    have hlt : kept.numEdges < inp.G.numEdges := by
      unfold BipOpenGraph.numEdges
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubK, fun h => ?_⟩)
      exact hnotK e₀ he₀ (h ▸ (mem_delR hk Y.M he₀).1)
    have hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤
        ((delR inp hk r Y.M).card : ℝ) := by
      have h1 := cord_le_nb hinp hr hreg
      have h2 : ((nbR inp r).card : ℝ) ≤ ((delR inp hk r Y.M).card : ℝ) := by
        exact_mod_cast hcount
      linarith
    refine ⟨hlt, Or.inl ⟨inp.j, le_rfl, ?_⟩⟩
    rcases hcharge with ⟨hencl, hpub⟩ | hroot
    · refine OracleDensePlacements.enclosedBatch_event hinp hdense hencl hpub
        (B := delR inp hk r Y.M) (fun e he => ?_) hnotK hcard
      obtain ⟨hG, s, hs, hfs, -⟩ := mem_delR hk Y.M he
      have hpubF := frontR_public hinp hr hk s (hall s hs)
      unfold EnclosedLevelInput.activeEdges
      refine Finset.mem_filter.mpr ⟨hG, ?_⟩
      rw [← hfs]
      exact hpubF
    · exact OracleDensePlacements.rootBatch_event hinp hdense hroot (B := delR inp hk r Y.M)
        (fun e he => Finset.mem_sdiff.mpr ⟨(mem_delR hk Y.M he).1, hnotK e he⟩) hcard
  · -- some neutral pair splits no title: the kept graph is not connected
    rw [not_forall] at hall
    obtain ⟨s, hs'⟩ := hall
    rw [not_imp] at hs'
    obtain ⟨hs, hno⟩ := hs'
    have hdisc : ¬ kept.toSimpleGraph.Connected := by
      intro hc
      have hconst := bits_const_of_connected hc (fB s) (fun l i₁ h₁ i₂ h₂ => by
        by_contra hne
        have h₁' := BipOpenGraph.mem_readers.mp h₁
        have h₂' := BipOpenGraph.mem_readers.mp h₂
        refine hno ⟨l, i₁, BipOpenGraph.mem_readers.mpr (hsubK h₁'), i₂,
          BipOpenGraph.mem_readers.mpr (hsubK h₂'), fun q _ hql => ?_, hne⟩
        have hn : ∀ i, (i, l) ∈ kept.edges → fB q i ≠ loseR inp hk r Y.M q := by
          intro i hi hb
          apply hnotK (i, l) _ hi
          unfold delR deletedFrontEdges
          exact Finset.mem_filter.mpr ⟨hsubK hi, q, hql, hb⟩
        exact bool_eq_of_ne (hn i₁ h₁') (hn i₂ h₂')) inp.r_ref (r.v2.lay.S.fgWitness s)
      have href : fB s inp.r_ref = false := by
        rw [hfB, fBits_nb hs]
        unfold LastScale.thresholdBits
        have h0 := zR_ref hinp hr s
        have hy := (yR_spec (r := r) hk s).1
        have hq := yp_pos hk 498
        refine decide_eq_false fun h => ?_
        rw [h0] at h
        have : (0 : ℝ) < qS k / 8 := by unfold qS; linarith
        linarith
      have hwit : fB s (r.v2.lay.S.fgWitness s) = true := by
        rw [hfB, fBits_nb hs]
        unfold LastScale.thresholdBits
        have h1 := q_le_zR_wit hinp hr hreg.1 hreg.2.2.1 s
        have hy := (yR_spec (r := r) hk s).2.1
        have hq := yp_pos hk 498
        refine decide_eq_true ?_
        have : qS k / 4 < qS k := by unfold qS; linarith
        linarith
      rw [href, hwit] at hconst
      exact Bool.noConfusion hconst
    refine ⟨?_, Or.inr fun hel => hdisc hel.1⟩
    by_contra hle
    have heq : kept.edges = inp.G.edges := by
      unfold BipOpenGraph.numEdges at hle
      exact Finset.eq_of_subset_of_card_le hsubK (not_lt.mp hle)
    have hkG : kept = inp.G := by
      have e1 : kept = ⟨kept.edges⟩ := rfl
      have e2 : inp.G = ⟨inp.G.edges⟩ := rfl
      rw [e1, e2, heq]
    exact hdisc (hkG ▸ hinp.elementary.1)

/-- **The placement of the packet exit pays.** -/
theorem pkPlacement_pays (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk) (hM : inp.G.perfectMatchings.Nonempty)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (pkPlacement inp hk r pk Y).Pays V inp hM := by
  classical
  refine ⟨?_, ⟨(), ?_⟩, fun c hc => ?_⟩
  · show OracleDenseAuditF5.ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [pk.rem]) ≤
      inp.mval V inp.r_ref pk.rem.toSet
    rw [TK.slotListSet_singleton]
    have h0 : 0 ≤ inp.mval V inp.r_ref pk.rem.toSet := (V _).val_nonneg _
    have h1 := OracleDenseAuditF5.ypow_le_one hk 40
    nlinarith
  · rw [model_eq hk]
    exact pk_modelOK hinp hdense hr hsite hreg hpk hst hk hY hM hcharge
  · rw [model_eq hk] at hc
    obtain ⟨hlt, hprog⟩ := hc
    set kept := keptGraph inp hM (pkTable V inp hk r pk Y) ((pkPlacement inp hk r pk Y).thr c)
    have hsubK : kept.edges ⊆ inp.G.edges := BipOpenGraph.retainedGraph_edges_subset _ _ _ _
    have hDne : (inp.G.edges \ kept.edges).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := Finset.sdiff_eq_empty_iff_subset.mp h
      unfold BipOpenGraph.numEdges at hlt
      exact absurd (Finset.card_le_card this) (not_le.mpr hlt)
    have hloss : ∀ i l, (i, l) ∈ inp.G.edges \ kept.edges →
        inp.G.HasForcingLossAtLeast (OracleDensePrelim.perfectMatchings_nonempty hinp)
          (fun a l => gTable V inp (instHold inp hk r pk Y) a l / inp.mval V a pk.rem.toSet)
          (αN (qS k) k / 2) i l := by
      intro i l hil
      obtain ⟨hG, hnk⟩ := Finset.mem_sdiff.mp hil
      by_contra hno
      exact hnk ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
    have a₀ : Fin k := ⟨0, hk⟩
    have ht0 : 0 ≤ Y.t₀ + 2 * (k * eBack k) + k * qS k :=
      (BipOpenGraph.rowShortfall_nonneg_of_mem (pkTable V inp hk r pk Y) (hY.matching a₀)).trans
        (pk_shortfall hinp hr hsite hreg hpk hk hY a₀)
    have hprog' : Progress inp ⟨inp.G.edges \ (inp.G.edges \ kept.edges)⟩ := by
      rw [Finset.sdiff_sdiff_eq_self hsubK]
      exact hprog
    obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp (sc := gTable V inp (instHold inp hk r pk Y))
      (bk := fun a => inp.mval V a pk.rem.toSet) Finset.sdiff_subset hDne (thr_ge hk) hloss
      hY.matching ht0 (short_const hk hY.t₀_le)
      (fun a => pk_shortfall hinp hr hsite hreg hpk hk hY a) hprog'
    refine ⟨pl, ?_, hsc⟩
    rw [bank_eq hk]
    exact hcert

/-- **The packet exit returns a verified outcome with the guarantee of the audit**, within
`(5/64) levelWorkBudget C_w K j` queries, in the neutral regime with passed packets, at a sparse
root entrance or at an enclosed call with `ActivePublicNotRetained`. -/
theorem runPacketExit_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hst : StrictPass r pk) (hk : 1 ≤ k)
    (hY : Y.Valid C_w j₀ V inp blk hk r pk)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runPacketExit inp r pk Y) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  refine (runPacketExit_spec hCw hinp hdense hB hc hr hreg hpk.toValid hk hY).mono
    fun o q ⟨hq, hpost, hpays⟩ => ⟨hq, ?_⟩
  obtain ⟨out, rfl⟩ := hpays hM (pkPlacement_pays hinp hdense hr hsite hreg hpk hst hk hY hM hcharge)
  exact ⟨out, rfl, hpost out rfl⟩

end Progress

/-! ## Part 10: The exits of the stage

Every outcome of `runDenseFineNeutralPay` has its exit (`PayOutcome.exitOf`): the packet exit with
passed packets, the failed-packet measurement after a misvalued packet, and the calibrated exit of
`OracleDenseFinePrelim` outside the neutral regime. Each returns outcomes with the guarantee of
the audit within `(5/64)` of the budget (`exitOf_pay_spec`). The failed-packet measurement and the
packet exit always return a verified outcome (`exitOf_pay_done`). -/

section Exits

open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {β : Type*} [DecidableEq β] {blk : Fin k → β}

variable (inp) in
/-- **The exit of an outcome of the stage**, with the account `X` on the whole reserve and the
account `Y` on the remainder that Section F.5 supplies. -/
noncomputable def PayOutcome.exitOf (o : PayOutcome n K k) (X : CalExitIn n K k)
    (Y : PkExitIn n K k) : RWTree n (PlOutcome k) :=
  match o with
  | .done _ => .pure .declined
  | .packets r pk => runPacketExit inp r pk Y
  | .miss r pk i s => runMissExit inp r pk i s X
  | .other r => runCalibratedExit inp r X

/-- The ready hand-off of an outcome. -/
def PayOutcome.ready? : PayOutcome n K k → Option (FinePrelimReady n K k)
  | .done _ => none
  | .packets r _ => some r
  | .miss r _ _ _ => some r
  | .other r => some r

/-- **Every exit of a valid outcome meets the guarantee of the audit within budget.** -/
theorem exitOf_pay_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {o : PayOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) {X : CalExitIn n K k}
    {Y : PkExitIn n K k}
    (hX : ∀ r, o.ready? = some r → X.Valid' C_w j₀ V inp blk r)
    (hY : ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → ∀ hk : 1 ≤ k, Y.Valid C_w j₀ V inp blk hk r pk) :
    SpecDep V (ExitPost C_w V inp blk) (o.exitOf inp X Y) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans C_w_fine_prelim_pos.le hCw
  cases o with
  | done out =>
      refine .pure ⟨?_, fun _ h => by cases h⟩
      have := levelWorkBudget_nonneg hCw0 K inp.j
      simp only [Nat.cast_zero]
      positivity
  | packets r pk =>
      obtain ⟨hr, -, hreg, hpk, -⟩ := ho
      exact (runPacketExit_spec hCw hinp hdense hB hc hr hreg hpk.toValid hk
        (hY r pk rfl hk)).mono fun _ _ ⟨hq, hpost, _⟩ => ⟨hq, hpost⟩
  | miss r pk i s =>
      obtain ⟨hr, -, -, hmiss⟩ := ho
      exact runMissExit_spec hCw0 hinp hdense hB hc hr hmiss (hX r rfl)
  | other r =>
      exact (runCalibratedExit_spec' hCw hinp hdense hB hc ho.1 (hX r rfl)).mono
        fun _ _ ⟨hq, hpost, _⟩ => ⟨hq, hpost⟩

/-- **The failed-packet measurement and the packet exit always return a verified outcome** with
the guarantee of the audit, the latter at a sparse root entrance or at an enclosed call with
`ActivePublicNotRetained`. (A verified outcome of the stage needs no exit, and outside the neutral
regime the calibrated exit pays under the conditions of `OracleDenseFinePrelim.calPays_of`.) -/
theorem exitOf_pay_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {o : PayOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) (hnd : ∀ out, o ≠ .done out)
    (hno : ∀ r, o ≠ .other r) {X : CalExitIn n K k} {Y : PkExitIn n K k}
    (hX : ∀ r, o.ready? = some r → X.Valid' C_w j₀ V inp blk r)
    (hY : ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground),
      o = .packets r pk → ∀ hk : 1 ≤ k, Y.Valid C_w j₀ V inp blk hk r pk)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun p q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, p = .done out ∧ AuditPost C_w V inp blk out) (o.exitOf inp X Y) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans C_w_fine_prelim_pos.le hCw
  cases o with
  | done out => exact absurd rfl (hnd out)
  | packets r pk =>
      obtain ⟨hr, hsite, hreg, hpk, hst⟩ := ho
      exact runPacketExit_done hCw hinp hdense hB hc hr hsite hreg hpk hst hk (hY r pk rfl hk)
        hcharge
  | miss r pk i s =>
      obtain ⟨hr, -, -, hmiss⟩ := ho
      have h : SpecDep V (ExitPost C_w V inp blk) (RWTree.pure (PlOutcome.done
          (EnclosedLevelOutcome.earlyDivision (measAcct X.acct (pk.I s) (missMid r pk i s))
            (.measured i inp.r_ref)))) :=
        runMissExit_spec hCw0 hinp hdense hB hc hr hmiss (hX r rfl)
      show SpecDep V _ (RWTree.pure (PlOutcome.done (EnclosedLevelOutcome.earlyDivision
          (measAcct X.acct (pk.I s) (missMid r pk i s)) (.measured i inp.r_ref))))
      cases h with
      | pure hp => exact .pure ⟨hp.1, _, rfl, hp.2 _ rfl⟩
  | other r => exact absurd rfl (hno r)

end Exits

end LeanCubic.UpperBound.OracleDenseFineNeutralPay
