import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.OracleDenseAuditF5
import LeanCubic.UpperBound.OracleDenseAuditGlue
import LeanCubic.UpperBound.OracleDensePayPlan
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.CyclePacking

/-!
# Propositions 3.3.4 and 3.3.5 at a dense level: choosing a placement and paying for it

At the small held tail of Section F.5 the audit has a valid unspent account whose held chart is
the paying pool `R ⊔ C ⊔ E` (`OracleDenseAuditF5.F5Outcome.sharesClose`). The payment plans of
`OracleDensePayPlan` keep the holdings fixed, so they cannot move the hosts of a signed exchange
(Section C.3) or the piece of a one-piece placement (Section E.4). This module runs those moves as
`RWTree` protocols and pays the batch that Proposition 3.3.4 or 3.3.5 selects. It also runs the
failed-calibration exit of Lemma C.3.

1. `payLayout` pays a certified batch from the pool on top of any layout of the holdings
   (Lemma A.3, `TK.payClosedComparisonsSlot`). A verified payment is a continuation charged by the
   batch's leaf event, or a graph division whose unspent account is the tail. A failed reading is
   measured on the saved account by Lemma F.2, which keeps the held refunds and loses only the
   residual floor `N^{-84}`. `payLayout_spec` proves the guarantees of every outcome.
2. `runPlacement` reads the saved table, the pool and a few probe slots. It selects a candidate
   placement whose model table predicts progress, reads the actual table of that candidate only,
   and pays a plan certified on the actual table (`lplan_exists` builds such plans from forcing
   losses). `runPlacement_spec` proves that every outcome meets its guarantees, and that the
   outcome is a verified return whenever the placement pays (`Placement.Pays`). By
   `pays_of_close`, a placement pays when each actual table is close to its model.
3. `exchangePlacement` is the exchange of Proposition 3.3.4 on `OracleLastStep2.ExchangeHosts`:
   the base payment, or host one with arm `Y` at `j` and host two with arm `X` at `h`. Its models
   are exactly the additive tables of Proposition 3.3.4 with `ρ = 0`, and `exchangeHosts_install`
   bounds the installed tables. `exchange_pays` proves that it pays under the hypotheses of
   Proposition 3.3.4.
4. `onePiecePlacement` is the placement of Section E.4, and `onePiece_pays` proves that it pays
   under the hypotheses of Proposition 3.3.5.
5. `runProp334Exchange_spec` and `runProp335Calibrated_spec` add the query bound: at most
   `(2B + 4L + 11)(k + |activeEdges|)` queries for holdings of at most `B` slots and a pool of `L`
   slots, which is `3/64` of the level budget for `C_w ≥ C_w_334 (2B + 4L + 11)`.
6. `runPropC3Failed_spec` returns the measured division of Lemma C.3 after withdrawing `Z` from
   the depot.
7. `sharesClose_pool` turns the audit's hand-off into the pool hypotheses, and
   `bridge334_of_heavy` and `bridge335_of_protected` charge the batch alternatives at level `1`.

What the module leaves to its callers.
* A protocol may decline (`PlOutcome.declined`) when no candidate is certified. The coverage
  theorems `exchange_pays` and `onePiece_pays` show that it does not under the hypotheses of the
  propositions.
* The structural alternatives of the propositions (a change of the monitored heavy structure, a
  batch at a level `j ≥ 2`, a protected deletion) become leaf events through the bridges
  `Bridge334` and `Bridge335`, which are hypotheses. Graph splits and drops of the certificate
  potential are handled here.
* The thresholds `η` and `λ` are inputs, set from the recorded signal `g`. The shortfall of the
  saved table in pool units, which absorbs the forgotten held refunds, enters as the hypothesis
  `t₀` of the coverage theorems.
* The exit of Lemma C.3 needs room in the saved shortfall for the withdrawal of `Z`
  (`C3Hyp.room`). The audit's hand-off is valid at exactly `a_j / k`, so this room is not derived
  from it.
* A measured division refines the held chart by Lemma F.2, so its length is not bounded here.
-/

namespace LeanCubic.UpperBound.OracleDenseProp334

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The reading tolerance of a layout payment -/

/-- Reading tolerance of a layout payment: the continuation tolerance `u_j`, capped by the
account tolerance `a_j / k`, so that a verified payment can also be kept as a graph division. -/
noncomputable def payTol (K k j : ℕ) : ℝ :=
  min (u_cont_tol TK.T_trial K k j) (a_tol TK.A_trial k j / k)

section Tol

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma payTol_le_u (K k j : ℕ) : payTol K k j ≤ u_cont_tol TK.T_trial K k j := min_le_left _ _

lemma payTol_le_a (K k j : ℕ) : payTol K k j ≤ a_tol TK.A_trial k j / k := min_le_right _ _

/-- At a dense level the tolerance is at least `N^{-83}`. -/
lemma payTol_ge (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ypow k 83 ≤ payTol K k inp.j := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hθ := θ_le_atol hk h25 hinp.K_lt hdense
  unfold θf at hθ
  refine le_min ?_ ?_
  · unfold u_cont_tol
    rw [eps_g_eq hk]
    have hm : (1 : ℝ) ≤ ((H_levels K + 2 - inp.j : ℕ) : ℝ) := by
      have : 1 ≤ H_levels K + 2 - inp.j := by
        have := hinp.j_le
        have hH : GlobalComplexity.levelsH K = H_levels K := rfl
        omega
      exact_mod_cast this
    have h36 := ypow_anti hk (show 36 ≤ 83 by norm_num)
    have h0 := (ypow_pos hk 36).le
    nlinarith
  · rw [le_div_iff₀ hk0]
    have h0 := (ypow_pos hk 83).le
    nlinarith

lemma payTol_pos (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    0 < payTol K k inp.j := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  exact lt_of_lt_of_le (ypow_pos hk 83) (payTol_ge hinp hdense)

lemma payTol_le_one (hinp : inp.Valid j₀ V) : payTol K k inp.j ≤ 1 :=
  (payTol_le_u K k inp.j).trans (u_cont_le_one hinp)

/-- A failed reading of a layout payment is a measured gap after Lemma F.2 loses the residual
floor `N^{-84}`. -/
lemma lay_gap (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {h run bank : ℝ} (hh : ypow k 2000 ≤ h) (hbank : 0 < bank) (hrun : ypow k 40 * bank ≤ run) :
    gGap k ≤ ypow k 84 *
      paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) / 2 := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hτ := payTol_ge hinp hdense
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

end Tol

/-! ## Part 2: Paying a certified batch on any layout -/

/-- A layout ready to be paid. The saved account `acct` is what a failed reading measures on. Its
held chart is the paying pool `run :: others`, and `hold` are the holdings outside the pool after
the chosen placement (host swaps of Section C.3 or the one-piece placement of Section E.4). The
pool values `bankVal` and the reference value `runRef` of `run` are recorded. -/
structure PayLayout (k : ℕ) where
  hk : 0 < k
  acct : EnclosedAccount k
  hold : Fin k → List CakeSlot
  run : CakeSlot
  others : List CakeSlot
  bankVal : Fin k → ℝ
  runRef : ℝ

/-- What a layout must satisfy before it is paid. -/
structure PayLayout.Valid {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (L : PayLayout k) : Prop where
  acct_valid : L.acct.Valid V inp
  acct_pos : ∀ a, 0 < L.acct.effVal V inp a
  pool_pw : PwDisj (L.run :: L.others)
  pool_set : TK.slotListSet (L.run :: L.others) = TK.wslotSet L.acct.E
  cover : SlotCover inp.W_slot L.hold (L.run :: L.others)
  bank : ∀ a, L.bankVal a = inp.mval V a (TK.slotListSet (L.run :: L.others))
  runRef : L.runRef = inp.mval V inp.r_ref L.run.toSet
  run_frac : ypow k 40 * L.bankVal inp.r_ref ≤ L.runRef

/-- A payment plan: the graph `G'` after the deletion of the designated batch `G \ G'`, its
matching, supporting subsidies with slack `h` at the batch, the grant order, and the recorded
scores `sc` of the holdings. -/
structure LPlan (k : ℕ) where
  G' : BipOpenGraph (Fin k) (Fin k)
  M : Fin k ≃ Fin k
  p : Fin k → ℝ
  h : ℝ
  titleEquiv : Fin k ≃ Fin k
  sc : Fin k → Fin k → ℝ

/-- The progress of a deletion: a charged leaf event at a level `j' ≤ j`, or a split graph. -/
def Progress {n K k : ℕ} (inp : EnclosedLevelInput n K k) (G' : BipOpenGraph (Fin k) (Fin k)) :
    Prop :=
  (∃ j', j' ≤ inp.j ∧
      PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' j') ∨
    ¬ G'.IsElementary

/-- The certificate of a plan on its recorded table, in units of the recorded pool values `bk`.
The deletion of the batch is a charged leaf event at a level `j' ≤ j`, or it splits the graph. -/
structure LCert {n K k : ℕ} (inp : EnclosedLevelInput n K k) (bk : Fin k → ℝ) (pl : LPlan k) :
    Prop where
  G'_sub : pl.G'.edges ⊆ inp.G.edges
  fewer : pl.G'.numEdges < inp.G.numEdges
  matching : pl.G'.IsPerfectMatching pl.M
  supp : inp.G.IsSupportingSubsidy (fun a l => pl.sc a l / bk a) pl.M pl.p
  p_sum : ∑ l, pl.p l ≤ 1 / 4
  slack : ∀ a l, (a, l) ∈ inp.G.edges \ pl.G'.edges →
    pl.h ≤ BipOpenGraph.supportSlack (fun a l => pl.sc a l / bk a) pl.M pl.p a l
  h_floor : ypow k 2000 ≤ pl.h
  progress : Progress inp pl.G'

/-- The recorded scores are the actual scores of the holdings on the entrance graph. -/
def ScOK {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (L : PayLayout k) (pl : LPlan k) : Prop :=
  ∀ a b, (a, b) ∈ inp.G.edges → pl.sc a b = inp.score V L.hold a b

/-- A plain tail entry. -/
def tailEntry {k : ℕ} (S : CakeSlot) : TK.WeightedSlot (Fin k) := ⟨S, fun _ => 0, 0⟩

open Classical in
/-- **Paying a layout (Lemma A.3 on the pool).** A verified payment is a continuation if the
graph after the batch is elementary, and otherwise a graph division with the tail as its unspent
account. A failed reading is measured on the saved account by Lemma F.2. -/
noncomputable def payLayout {n K k : ℕ} (inp : EnclosedLevelInput n K k) (L : PayLayout k)
    (pl : LPlan k) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.payClosedComparisonsSlot L.hk inp.reader L.run L.others L.bankVal L.runRef inp.G pl.p
      inp.r_ref pl.titleEquiv pl.h (payTol K k inp.j)).map fun out =>
    match out with
    | .verified grants tail ogv _ =>
        if pl.G'.IsElementary then
          .continued (fun l => L.hold l ++ grants l) tail pl.G' pl.M
            (fun a b => pl.sc a b + ogv a b)
        else
          .earlyDivision ⟨fun l => L.hold l ++ grants l, [tailEntry tail], pl.G', pl.M⟩ .graph
    | .discrepant piece pv i₁ i₂ =>
        .earlyDivision ⟨L.acct.grants,
          TK.buildIndicatorUnspent L.acct.E piece ((N_prec k)⁻¹ ^ TK.c_r_trial)
            ((pv i₁ / L.bankVal i₁ + pv i₂ / L.bankVal i₂) / 2), L.acct.G_div, L.acct.M_acct⟩
          (.measured i₁ i₂)

/-- Query count of a layout payment. -/
noncomputable def payCost {n K k : ℕ} (inp : EnclosedLevelInput n K k) (L : PayLayout k) : ℕ :=
  1 + (L.others.length + 1) + 3 * k + 2 * k * (L.others.length + 1) + (k + inp.activeEdges.card)

section PayLayoutSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma residual_le_one {e : TK.WeightedSlot (Fin k)} (h : ∀ l, 0 ≤ e.refund l) :
    TK.wslotResidual e ≤ 1 := by
  unfold TK.wslotResidual
  have : 0 ≤ ∑ l, e.refund l := Finset.sum_nonneg fun l _ => h l
  linarith

/-- The effective value of a chart is at most its raw value. -/
lemma effVal_le_val (v : CakeValuation) {E : List (TK.WeightedSlot (Fin k))}
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hres : ∀ e ∈ E, TK.wslotResidual e ≤ 1) :
    TK.wslotEffVal v E ≤ v.val (TK.wslotSet E) := by
  unfold TK.wslotEffVal TK.wslotSet
  rw [TK.val_slotListSet_eq_sum v _ hpw, List.map_map]
  refine List.sum_le_sum fun e he => ?_
  have h0 : 0 ≤ v.val e.slot.toSet := v.val_nonneg _
  have := hres e he
  simp only [Function.comp]
  nlinarith

lemma tailEntry_residual (S : CakeSlot) : TK.wslotResidual (tailEntry (k := k) S) = 1 := by
  simp [TK.wslotResidual, tailEntry]

lemma effVal_tail (v : CakeValuation) (S : CakeSlot) :
    TK.wslotEffVal v [tailEntry (k := k) S] = v.val S.toSet := by
  simp [TK.wslotEffVal, TK.wslotResidual, tailEntry]

lemma refundVal_tail (v : CakeValuation) (S : CakeSlot) (l : Fin k) :
    TK.wslotRefundVal v [tailEntry (k := k) S] l = 0 := by
  simp [TK.wslotRefundVal, tailEntry]

lemma refundTitles_tail (grants : Fin k → List CakeSlot) (S : CakeSlot)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) :
    (⟨grants, [tailEntry S], G, M⟩ : EnclosedAccount k).refundTitles = ∅ := by
  classical
  unfold EnclosedAccount.refundTitles
  ext l
  simp [tailEntry]

lemma bank_pos_of (hL : PayLayout.Valid V inp L) (a : Fin k) : 0 < L.bankVal a := by
  have hpw := hL.acct_valid.cover.rest_pw
  have hres : ∀ e ∈ L.acct.E, TK.wslotResidual e ≤ 1 :=
    fun e he => residual_le_one (hL.acct_valid.refund_nonneg e he)
  have h1 := effVal_le_val (V (inp.reader a)) hpw hres
  have h2 := hL.acct_pos a
  rw [hL.bank, hL.pool_set]
  unfold EnclosedAccount.effVal at h2
  exact lt_of_lt_of_le h2 h1

/-- **The layout payment meets the outcome guarantees.** -/
theorem payLayout_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {L : PayLayout k} {pl : LPlan k}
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
  have hτ_pos : 0 < τ' := payTol_pos hinp hdense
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
    have hγ := gamma_le_13 (K := K) hdense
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
      have hgap := lay_gap hinp hdense hcert.h_floor (hbank_pos inp.r_ref) hL.run_frac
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

end PayLayoutSpec

/-! ## Part 3: Reading holdings, pools and probes -/

section Read

variable {n K k : ℕ}

/-- The table of a layout on the entrance graph, and `0` off it. -/
noncomputable def gTable (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hold : Fin k → List CakeSlot) (a t : Fin k) : ℝ :=
  if (a, t) ∈ inp.G.edges then inp.score V hold a t else 0

/-- Read every holding in the distinct readers of its title. -/
noncomputable def readHold (inp : EnclosedLevelInput n K k) (hold : Fin k → List CakeSlot) :
    RWTree n (Fin k → Fin k → ℝ) :=
  (runFin k fun t => TK.evalSlotListOnFinset (hold t) ((inp.G.readers t).image inp.reader)).map
    fun obs a t => if (a, t) ∈ inp.G.edges then inp.A_mod a t + obs t (inp.reader a) else 0

/-- Queries of `readHold`: each slot of a holding once per distinct reader of its title. -/
noncomputable def readCost (inp : EnclosedLevelInput n K k) (hold : Fin k → List CakeSlot) : ℕ :=
  ∑ t, (hold t).length * ((inp.G.readers t).image inp.reader).card

lemma readHold_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {hold : Fin k → List CakeSlot} (hpw : ∀ t, PwDisj (hold t)) :
    RWTree.Spec V (fun T => T = gTable V inp hold) (readCost inp hold) (readHold inp hold) := by
  unfold readHold readCost
  refine RWTree.Spec.map (spec_runFin k (fun t obs => ∀ r ∈ (inp.G.readers t).image inp.reader,
      obs r = ((hold t).map fun S => (V r).val S.toSet).sum) _ _
    fun t => TK.evalSlotListOnFinset_spec V (hold t) _) fun obs hobs => ?_
  funext a t
  unfold gTable
  split_ifs with h
  · have hr : inp.reader a ∈ (inp.G.readers t).image inp.reader :=
      Finset.mem_image.mpr ⟨a, BipOpenGraph.mem_readers.mpr h, rfl⟩
    rw [hobs t _ hr, EnclosedLevelInput.score, EnclosedLevelInput.mval,
      TK.val_slotListSet_eq_sum _ _ (hpw t)]
  · rfl

lemma card_image_reader_le (inp : EnclosedLevelInput n K k) :
    (Finset.univ.image inp.reader).card ≤ k :=
  (Finset.card_image_le).trans (Finset.card_fin k).le

/-- Read a list of slots in every row. -/
noncomputable def readBank (inp : EnclosedLevelInput n K k) (L : List CakeSlot) :
    RWTree n (Fin k → ℝ) :=
  (TK.evalSlotListOnFinset L (Finset.univ.image inp.reader)).map fun f a => f (inp.reader a)

lemma readBank_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {L : List CakeSlot} (hpw : PwDisj L) :
    RWTree.Spec V (fun b => ∀ a, b a = inp.mval V a (TK.slotListSet L)) (L.length * k)
      (readBank inp L) := by
  refine RWTree.Spec.map ((TK.evalSlotListOnFinset_spec V L _).mono_budget
    (Nat.mul_le_mul_left _ (card_image_reader_le inp))) fun f hf a => ?_
  rw [hf _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩), EnclosedLevelInput.mval,
    TK.val_slotListSet_eq_sum _ _ hpw]

/-- Read finitely many probe slots in every row. -/
noncomputable def readProbes (inp : EnclosedLevelInput n K k) {m : ℕ} (pr : Fin m → CakeSlot) :
    RWTree n (Fin m → Fin k → ℝ) :=
  runFin m fun i => readBank inp [pr i]

lemma readProbes_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {m : ℕ}
    (pr : Fin m → CakeSlot) :
    RWTree.Spec V (fun pv => ∀ i a, pv i a = inp.mval V a (pr i).toSet) (m * k)
      (readProbes inp pr) := by
  have h := spec_runFin m (fun i b => ∀ a, b a = inp.mval V a (TK.slotListSet [pr i]))
    (fun i => [pr i].length * k) (fun i => readBank inp [pr i])
    fun i => readBank_spec V inp (pwDisj_singleton (pr i))
  have hsum : ∑ i : Fin m, [pr i].length * k = m * k := by simp
  rw [hsum] at h
  refine h.mono_post fun pv hpv i a => ?_
  rw [hpv i a, TK.slotListSet_singleton]

end Read

/-! ## Part 4: Plans from forcing losses -/

section Plans

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Two tables within `ε` on the edges give matching scores within `k ε`. -/
lemma abs_matchingScore_sub_le {G : BipOpenGraph (Fin k) (Fin k)} {A B : Fin k → Fin k → ℝ}
    {ε : ℝ} (hclose : ∀ a l, (a, l) ∈ G.edges → |A a l - B a l| ≤ ε)
    {M : Fin k ≃ Fin k} (hM : M ∈ G.perfectMatchings) :
    |BipOpenGraph.matchingScore A M - BipOpenGraph.matchingScore B M| ≤ k * ε := by
  unfold BipOpenGraph.matchingScore
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |A i (M i) - B i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ε :=
        Finset.sum_le_sum fun i _ => hclose i (M i) ((BipOpenGraph.mem_perfectMatchings.mp hM) i)
    _ = k * ε := by simp

/-- A forcing loss survives a perturbation of the table by `ε` on the edges, less `2 k ε`. -/
lemma loss_transfer {G : BipOpenGraph (Fin k) (Fin k)} (hM : G.perfectMatchings.Nonempty)
    {A B : Fin k → Fin k → ℝ} {ε : ℝ} (hclose : ∀ a l, (a, l) ∈ G.edges → |A a l - B a l| ≤ ε)
    {h : ℝ} {i l : Fin k} (hloss : G.HasForcingLossAtLeast hM A h i l) :
    G.HasForcingLossAtLeast hM B (h - 2 * k * ε) i l := by
  intro M hMt
  have hMm := (BipOpenGraph.mem_matchingsThrough.mp hMt).1
  obtain ⟨M', hM'm, hM'eq⟩ := G.exists_max_matching hM A
  have e1 := hloss M hMt
  have e2 := abs_matchingScore_sub_le hclose hMm
  have e3 := abs_matchingScore_sub_le hclose hM'm
  have e4 := G.matchingScore_le_maxMatchingScore hM B hM'm
  rw [abs_le] at e2 e3
  linarith

/-- A shortfall survives a perturbation of the table by `ε` on the edges, plus `2 ε`. -/
lemma rowShortfall_le_of_close {G : BipOpenGraph (Fin k) (Fin k)} {A B : Fin k → Fin k → ℝ}
    {ε : ℝ} (hclose : ∀ a l, (a, l) ∈ G.edges → |A a l - B a l| ≤ ε) {M₀ : Fin k ≃ Fin k}
    (hM₀ : G.IsPerfectMatching M₀) (a : Fin k) :
    G.rowShortfall B M₀ a ≤ G.rowShortfall A M₀ a + 2 * ε := by
  have hne : (G.neighbors a).Nonempty := ⟨M₀ a, G.mem_neighbors.mpr (hM₀ a)⟩
  conv_lhs => unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hl' := G.mem_neighbors.mp hl
  have e1 := G.sub_le_rowShortfall A M₀ hl'
  have e2 := abs_le.mp (hclose a l hl')
  have e3 := abs_le.mp (hclose a (M₀ a) (hM₀ a))
  linarith [e2.1, e2.2, e3.1, e3.2]

/-- **A batch with forcing losses gives a certified plan.** Every incidence of a nonempty batch
`D` has forcing loss at least `η ≥ k N^{-2000}` on the recorded table in pool units, some perfect
matching has shortfall at most `t` with `8 k² t ≤ 1`, and the deletion of `D` makes progress.
Then the minimum subsidies of the raised table (Section A.1) certify a plan deleting exactly
`D`. -/
theorem lplan_exists (hinp : inp.Valid j₀ V) {sc : Fin k → Fin k → ℝ} {bk : Fin k → ℝ}
    {D : Finset (Fin k × Fin k)} (hD : D ⊆ inp.G.edges) (hDne : D.Nonempty)
    {η : ℝ} (hη : (k : ℝ) * ypow k 2000 ≤ η)
    (hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp) (fun a l => sc a l / bk a) η i l)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 8 * (k : ℝ) ^ 2 * t ≤ 1)
    (hshort : ∀ a, inp.G.rowShortfall (fun a l => sc a l / bk a) M₀ a ≤ t)
    (hprog : Progress inp ⟨inp.G.edges \ D⟩) :
    ∃ pl : LPlan k, LCert inp bk pl ∧ pl.sc = sc ∧ pl.G' = ⟨inp.G.edges \ D⟩ := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  set T : Fin k → Fin k → ℝ := fun a l => sc a l / bk a with hT
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp T
  set M := OracleDensePrelim.optMatch inp T with hM
  set η' := min η (1 / (8 * k)) with hη'
  have hfl := OracleDensePayPlan.floor_small hk
  have hypos := ypow_pos hk 2000
  have hη'lb : (k : ℝ) * ypow k 2000 ≤ η' := le_min hη hfl
  have hη'pos : 0 < η' := lt_of_lt_of_le (mul_pos hk0 hypos) hη'lb
  have hloss' : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast hMne T η' i l :=
    fun i l hil => BipOpenGraph.hasForcingLossAtLeast_mono (min_le_left _ _) (hloss i l hil)
  obtain ⟨hnotD, -, hsupp, hslackD, hsum, -⟩ :=
    BipOpenGraph.raisedTable_minSubsidy_properties hMne T
      (BipOpenGraph.mem_perfectMatchings.mpr hM₀) hMmem hopt ht0 hshort hη'pos hD hloss'
  rw [hcard] at hslackD hsum
  refine ⟨⟨⟨inp.G.edges \ D⟩, M, inp.G.minSubsidy (BipOpenGraph.raisedTable T D η') M, η' / k,
    Equiv.refl _, sc⟩, ⟨Finset.sdiff_subset, ?_, ?_, hsupp, ?_, ?_, ?_, hprog⟩, rfl, rfl⟩
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hD hDne)
  · intro a
    exact Finset.mem_sdiff.mpr ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem a, hnotD a⟩
  · have hη'le : η' ≤ 1 / (8 * k) := min_le_right _ _
    have e1 : (k : ℝ) ^ 2 * (t + η' / k) = k ^ 2 * t + k * η' := by field_simp
    have e2 : (k : ℝ) * η' ≤ 1 / 8 := by
      calc (k : ℝ) * η' ≤ k * (1 / (8 * k)) := mul_le_mul_of_nonneg_left hη'le hk0.le
        _ = 1 / 8 := by field_simp
    calc ∑ l, inp.G.minSubsidy (BipOpenGraph.raisedTable T D η') M l
        ≤ (k : ℝ) ^ 2 * (t + η' / k) := hsum
      _ ≤ 1 / 4 := by rw [e1]; linarith
  · intro a l hal
    have haD : (a, l) ∈ D := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hal
      by_contra hno
      exact h2 (Finset.mem_sdiff.mpr ⟨h1, hno⟩)
    exact hslackD a l haD
  · rw [le_div_iff₀ hk0]
    linarith [mul_comm (ypow k 2000) (k : ℝ)]

end Plans

/-! ## Part 5: Choosing a placement on model tables and paying it on actual cake -/

section Placement

variable {n K k : ℕ}

/-- The graph that a payment at loss threshold `thr` on the table `T` keeps (the retained graph
of Propositions 3.3.4 and 3.3.5). -/
noncomputable def keptGraph (inp : EnclosedLevelInput n K k) (hM : inp.G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (thr : ℝ) : BipOpenGraph (Fin k) (Fin k) :=
  inp.G.retainedGraph hM (BipOpenGraph.matchingScore T) thr

/-- A model table predicts progress at threshold `thr`. -/
def ModelOK (inp : EnclosedLevelInput n K k) (hM : inp.G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (thr : ℝ) : Prop :=
  (keptGraph inp hM T thr).numEdges < inp.G.numEdges ∧ Progress inp (keptGraph inp hM T thr)

end Placement

/-- Movable pieces over fixed bases, with candidate owner maps (Section C.3 and Section E.4). The
pool `run :: others` is the held chart of the saved account `acct`. Candidate `c` holds
`ownedHold base piece (own c)`, and `c₀` is the saved placement. Each candidate has a model
table `mdl T₀ bank pv c`, computed from the saved table `T₀`, the pool values and the readings
`pv` of the probes, and a loss threshold `thr c`. -/
structure Placement (k m : ℕ) (ι C : Type) where
  hk : 0 < k
  acct : EnclosedAccount k
  run : CakeSlot
  others : List CakeSlot
  base : Fin k → List CakeSlot
  piece : ι → List CakeSlot
  own : C → ι → Fin k
  c₀ : C
  probes : Fin m → CakeSlot
  thr : C → ℝ
  mdl : (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin m → Fin k → ℝ) → C → Fin k → Fin k → ℝ

namespace Placement

variable {k m : ℕ} {ι C : Type} [Fintype ι] (P : Placement k m ι C)

/-- Holdings of candidate `c`. -/
noncomputable def hold (c : C) : Fin k → List CakeSlot :=
  OracleLastStep2.ownedHold P.base P.piece (P.own c)

/-- The paying pool. -/
def pool : List CakeSlot := P.run :: P.others

/-- The layout of candidate `c` with recorded pool values. -/
noncomputable def layout (c : C) (bank : Fin k → ℝ) (rr : ℝ) : PayLayout k :=
  ⟨P.hk, P.acct, P.hold c, P.run, P.others, bank, rr⟩

end Placement

/-- Outcome of a placement: a verified return, or a decline when no candidate is certified. -/
inductive PlOutcome (k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | declined

/-- Guarantees of a placement outcome. -/
def PlOutcome.Sem {n K k : ℕ} (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : PlOutcome k → Prop
  | .done out => out.Sem C_w V inp
  | .declined => True

open Classical in
/-- **Choose a placement and pay it.** Read the saved table, the pool and the probes. Select a
candidate whose model table predicts progress, read its actual table, and pay a plan certified
on the actual table. -/
noncomputable def runPlacement {n K k m : ℕ} {ι C : Type} [Fintype ι]
    (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) : RWTree n (PlOutcome k) :=
  (readHold inp (P.hold P.c₀)).bind fun T₀ =>
  (readBank inp P.pool).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) P.run).bind fun rr =>
  (readProbes inp P.probes).bind fun pv =>
    if hM : inp.G.perfectMatchings.Nonempty then
      if hsel : ∃ c, ModelOK inp hM (P.mdl T₀ bank pv c) (P.thr c) then
        (readHold inp (P.hold (Classical.choose hsel))).bind fun T₁ =>
          if hpl : ypow k 40 * bank inp.r_ref ≤ rr ∧
              ∃ pl : LPlan k, LCert inp bank pl ∧ pl.sc = T₁ then
            (payLayout inp (P.layout (Classical.choose hsel) bank rr)
              (Classical.choose hpl.2)).map PlOutcome.done
          else .pure .declined
      else .pure .declined
    else .pure .declined

section PlacementSpec

variable {n K k m : ℕ} {ι C : Type} [Fintype ι] [Fintype C]
  {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Physical validity of a placement. -/
structure Placement.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) : Prop where
  acct_valid : P.acct.Valid V inp
  acct_pos : ∀ a, 0 < P.acct.effVal V inp a
  pool_pw : PwDisj P.pool
  pool_set : TK.slotListSet P.pool = TK.wslotSet P.acct.E
  pool_sub : TK.slotListSet P.pool ⊆ inp.W_slot.toSet
  pieces : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet P.pool) P.base P.piece

omit [Fintype C] in
lemma Placement.Valid.cover {P : Placement k m ι C} (h : P.Valid V inp) (c : C) :
    SlotCover inp.W_slot (P.hold c) P.pool := by
  have hcov := OracleLastStep2.ownedHold_cover h.pieces (P.own c)
  refine ⟨OracleLastStep2.ownedHold_disj h.pieces (P.own c), h.pool_pw,
    OracleLastStep2.ownedHold_cross h.pieces (P.own c), fun t => ?_, ?_⟩
  · have hsub : TK.slotListSet (P.hold c t) ⊆ inp.W_slot.toSet \ TK.slotListSet P.pool := by
      rw [← hcov]
      exact Set.subset_iUnion (fun t => TK.slotListSet (P.hold c t)) t
    exact Set.disjoint_of_subset_left hsub Set.disjoint_sdiff_left
  · change (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold P.base P.piece (P.own c) t)) ∪
      TK.slotListSet P.pool = inp.W_slot.toSet
    rw [hcov]
    exact Set.sdiff_union_of_subset h.pool_sub

/-- The true pool values. -/
noncomputable def Placement.bankTrue (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) : Fin k → ℝ :=
  fun a => inp.mval V a (TK.slotListSet P.pool)

/-- The true probe values. -/
noncomputable def Placement.pvTrue (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) : Fin m → Fin k → ℝ :=
  fun i a => inp.mval V a (P.probes i).toSet

/-- The model table of candidate `c` at the true readings. -/
noncomputable def Placement.model (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) (c : C) : Fin k → Fin k → ℝ :=
  P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp) (P.pvTrue V inp) c

/-- What makes a placement pay: the reference row holds a fraction `N^{-40}` of the pool in
`run`, some candidate's model predicts progress, and every such candidate has a plan certified
on its actual table. -/
structure Placement.Pays (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) (hM : inp.G.perfectMatchings.Nonempty) : Prop where
  run_frac : ypow k 40 * P.bankTrue V inp inp.r_ref ≤ inp.mval V inp.r_ref P.run.toSet
  sel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c)
  plan : ∀ c, ModelOK inp hM (P.model V inp c) (P.thr c) →
    ∃ pl : LPlan k, LCert inp (P.bankTrue V inp) pl ∧ pl.sc = gTable V inp (P.hold c)

/-- The largest reading cost over the candidates. -/
noncomputable def Placement.maxRead (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) : ℕ :=
  Finset.univ.sup fun c => readCost inp (P.hold c)

/-- Queries of a payment from the pool. -/
noncomputable def Placement.payQ (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) : ℕ :=
  1 + (P.others.length + 1) + 3 * k + 2 * k * (P.others.length + 1) + (k + inp.activeEdges.card)

/-- Queries of a placement. -/
noncomputable def Placement.cost (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) : ℕ :=
  readCost inp (P.hold P.c₀) + (P.pool.length * k + (1 + (m * k + (P.maxRead inp + P.payQ inp))))

/-- **A placement returns a valid outcome, and pays when it should.** Every outcome meets its
guarantees. If the placement pays (`Placement.Pays`), the outcome is a verified return. -/
theorem runPlacement_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {P : Placement k m ι C} (hP : P.Valid V inp) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        ∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out)
      (P.cost inp) (runPlacement inp P) := by
  classical
  have hcov0 := hP.cover P.c₀
  unfold runPlacement Placement.cost
  refine (readHold_spec V inp (fun t => hcov0.grants_pw t)).bind fun T₀ hT₀ => ?_
  refine (readBank_spec V inp hP.pool_pw).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ P.run).bind fun rr hrr => ?_
  refine (readProbes_spec V inp P.probes).bind fun pv hpv => ?_
  have hbank' : bank = P.bankTrue V inp := funext hbank
  have hpv' : pv = P.pvTrue V inp := funext fun i => funext fun a => hpv i a
  subst hT₀ hbank' hpv'
  by_cases hM : inp.G.perfectMatchings.Nonempty
  · rw [dite_eq_left hM]
    by_cases hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c)
    · have hsel' : ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_left hsel']
      set c := Classical.choose hsel' with hc
      have hcspec : ModelOK inp hM (P.model V inp c) (P.thr c) := Classical.choose_spec hsel'
      have hcov := hP.cover c
      have hle : readCost inp (P.hold c) ≤ P.maxRead inp :=
        Finset.le_sup (f := fun c => readCost inp (P.hold c)) (Finset.mem_univ c)
      refine ((readHold_spec V inp (fun t => hcov.grants_pw t)).bind (q₂ := P.payQ inp)
        fun T₁ hT₁ => ?_).mono_budget (Nat.add_le_add_right hle _)
      subst hT₁
      by_cases hpl : ypow k 40 * P.bankTrue V inp inp.r_ref ≤ rr ∧
          ∃ pl : LPlan k, LCert inp (P.bankTrue V inp) pl ∧ pl.sc = gTable V inp (P.hold c)
      · rw [dite_eq_left hpl]
        obtain ⟨hcert, hsc⟩ := Classical.choose_spec hpl.2
        have hL : (P.layout c (P.bankTrue V inp) rr).Valid V inp := by
          refine ⟨hP.acct_valid, hP.acct_pos, hP.pool_pw, hP.pool_set, hcov, fun a => rfl, ?_,
            hpl.1⟩
          rw [hrr]; rfl
        have hscOK : ScOK V inp (P.layout c (P.bankTrue V inp) rr) (Classical.choose hpl.2) := by
          intro a b hab
          rw [hsc]
          unfold gTable
          rw [ite_eq_left hab]
          rfl
        refine RWTree.Spec.map (payLayout_spec C_w hCw hinp hdense hL hscOK hcert) fun out hout =>
          ⟨hout, fun _ _ => ⟨out, rfl⟩⟩
      · rw [dite_eq_right hpl]
        refine .pure ⟨trivial, fun hM' hpays => ?_⟩
        exfalso
        apply hpl
        refine ⟨?_, hpays.plan c hcspec⟩
        rw [hrr]; exact hpays.run_frac
    · have hsel' : ¬ ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_right hsel']
      exact .pure ⟨trivial, fun hM' hpays => absurd hpays.sel hsel⟩
  · rw [dite_eq_right hM]
    exact .pure ⟨trivial, fun hM' _ => absurd hM' hM⟩

end PlacementSpec


/-! ## Part 6: When a placement pays -/

section Pays

variable {n K k m : ℕ} {ι C : Type} [Fintype ι] [Fintype C]
  {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma bip_eq {G G' : BipOpenGraph (Fin k) (Fin k)} (h : G.edges = G'.edges) : G = G' := by
  cases G; cases G'; simp_all

lemma keptGraph_sub (hM : inp.G.perfectMatchings.Nonempty) (T : Fin k → Fin k → ℝ) (thr : ℝ) :
    (keptGraph inp hM T thr).edges ⊆ inp.G.edges :=
  inp.G.retainedGraph_edges_subset hM _ thr

lemma fewer_of_ne {G' : BipOpenGraph (Fin k) (Fin k)} (hsub : G'.edges ⊆ inp.G.edges)
    (hne : G'.edges ≠ inp.G.edges) : G'.numEdges < inp.G.numEdges :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

/-- A split kept graph predicts progress. -/
lemma modelOK_of_split (hinp : inp.Valid j₀ V) (hM : inp.G.perfectMatchings.Nonempty)
    {T : Fin k → Fin k → ℝ} {thr : ℝ} (h : ¬ (keptGraph inp hM T thr).IsElementary) :
    ModelOK inp hM T thr := by
  refine ⟨fewer_of_ne (keptGraph_sub hM T thr) fun he => h ?_, Or.inr h⟩
  rw [bip_eq he]; exact hinp.elementary

/-- A drop of the certificate potential by `√K` is a level-`1` event (Section 3.3(b)). -/
lemma modelOK_of_cert (hinp : inp.Valid j₀ V) (hM : inp.G.perfectMatchings.Nonempty)
    {T : Fin k → Fin k → ℝ} {thr : ℝ} (hthr : 0 < thr)
    (h : Real.sqrt (K : ℝ) * certPotential K (keptGraph inp hM T thr) ≤ certPotential K inp.G) :
    ModelOK inp hM T thr := by
  have hK1 : 1 ≤ K := le_trans (by have := two_le_K_0_cutoff TK.C_star_trial; omega)
    hinp.K_cutoff
  have hK2 : 2 ≤ K := le_trans (two_le_K_0_cutoff TK.C_star_trial) hinp.K_cutoff
  have hpm := inp.G.retainedGraph_perfectMatchings_nonempty hM (BipOpenGraph.matchingScore T) hthr
  have h1 : 1 ≤ certPotential K (keptGraph inp hM T thr) := one_le_certPotential hK1 _ hpm
  refine ⟨fewer_of_ne (keptGraph_sub hM T thr) fun he => ?_, Or.inl ⟨1, ?_, ?_⟩⟩
  · rw [bip_eq he] at h h1
    have hs : 1 < Real.sqrt (K : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hK2)
    nlinarith
  · exact hinp.j₀_pos.trans hinp.j₀_le
  · exact PhaseLeafEvent.certDrop h1 h

/-- A charged leaf event of a smaller kept graph predicts progress. -/
lemma modelOK_of_event (hM : inp.G.perfectMatchings.Nonempty) {T : Fin k → Fin k → ℝ} {thr : ℝ}
    (hne : (keptGraph inp hM T thr).edges ≠ inp.G.edges)
    (hev : ∃ j', j' ≤ inp.j ∧ PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      (keptGraph inp hM T thr) j') :
    ModelOK inp hM T thr :=
  ⟨fewer_of_ne (keptGraph_sub hM T thr) hne, Or.inl hev⟩

omit [Fintype ι] [Fintype C] in
/-- The pool has positive value in every row. -/
lemma Placement.Valid.bank_pos {P : Placement k m ι C} (hP : P.Valid V inp) (a : Fin k) :
    0 < P.bankTrue V inp a := by
  have hpw := hP.acct_valid.cover.rest_pw
  have hres : ∀ e ∈ P.acct.E, TK.wslotResidual e ≤ 1 :=
    fun e he => residual_le_one (hP.acct_valid.refund_nonneg e he)
  have h1 := effVal_le_val (V (inp.reader a)) hpw hres
  have h2 := hP.acct_pos a
  unfold Placement.bankTrue
  rw [hP.pool_set]
  unfold EnclosedAccount.effVal at h2
  exact lt_of_lt_of_le h2 h1

omit [Fintype C] in
/-- **A placement pays when its model tables are close to its actual tables.** Suppose some
candidate's model predicts progress, and for every candidate `c` the actual table in pool units is
within `ε c` of the model on the entrance graph, the threshold exceeds `2 k ε c` by
`k N^{-2000}`, and the model has a perfect matching of shortfall at most `t c` with
`8 k² (t c + 2 ε c) ≤ 1`. Then the placement pays. -/
theorem pays_of_close (hinp : inp.Valid j₀ V) {P : Placement k m ι C}
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * P.bankTrue V inp inp.r_ref ≤ inp.mval V inp.r_ref P.run.toSet)
    (hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c)) (ε t : C → ℝ)
    (hclose : ∀ c a l, (a, l) ∈ inp.G.edges →
      |P.model V inp c a l - gTable V inp (P.hold c) a l / P.bankTrue V inp a| ≤ ε c)
    (hthr : ∀ c, (k : ℝ) * ypow k 2000 ≤ P.thr c - 2 * k * ε c)
    (hshort : ∀ c, ∃ M₀, inp.G.IsPerfectMatching M₀ ∧
      ∀ a, inp.G.rowShortfall (P.model V inp c) M₀ a ≤ t c)
    (ht0 : ∀ c, 0 ≤ t c + 2 * ε c) (ht : ∀ c, 8 * (k : ℝ) ^ 2 * (t c + 2 * ε c) ≤ 1) :
    P.Pays V inp hM := by
  refine ⟨hrun, hsel, fun c hc => ?_⟩
  set G'' := keptGraph inp hM (P.model V inp c) (P.thr c) with hG''
  set D := inp.G.edges \ G''.edges with hD
  have hsub : G''.edges ⊆ inp.G.edges := keptGraph_sub hM _ _
  have hDne : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have := Finset.card_le_card hne
    have h2 : G''.numEdges < inp.G.numEdges := hc.1
    unfold BipOpenGraph.numEdges at h2
    omega
  have hGD : (⟨inp.G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)) = G'' :=
    bip_eq (Finset.sdiff_sdiff_eq_self hsub)
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (fun a l => gTable V inp (P.hold c) a l / P.bankTrue V inp a)
      (P.thr c - 2 * k * ε c) i l := by
    intro i l hil
    obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
    have hphys : inp.G.HasForcingLossAtLeast hM (P.model V inp c) (P.thr c) i l := by
      by_contra hno
      exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
    exact loss_transfer hM (hclose c) hphys
  obtain ⟨M₀, hM₀, hM₀s⟩ := hshort c
  have hshort' : ∀ a, inp.G.rowShortfall
      (fun a l => gTable V inp (P.hold c) a l / P.bankTrue V inp a) M₀ a ≤ t c + 2 * ε c := by
    intro a
    have := rowShortfall_le_of_close (hclose c) hM₀ a
    linarith [hM₀s a]
  have hprog : Progress inp ⟨inp.G.edges \ D⟩ := by rw [hGD]; exact hc.2
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp Finset.sdiff_subset hDne (hthr c) hloss hM₀
    (ht0 c) (ht c) hshort' hprog
  exact ⟨pl, hcert, hsc⟩

end Pays

/-! ## Part 7: The signed exchange of Proposition 3.3.4 -/

section Exchange

variable {k : ℕ}

/-- The signed shift of an exchange at the ordered titles `(j, h)`: `+z` at `j` and `-z` at `h`. -/
def exShift (z : Fin k → ℝ) : Option (Fin k × Fin k) → Fin k → Fin k → ℝ
  | none => fun _ _ => 0
  | some jh => fun a t => (if t = jh.1 then z a else 0) - (if t = jh.2 then z a else 0)

/-- Owners of the exchange candidates: `none` and `some (j, j)` keep the saved layout, and
`some (j, h)` with `j ≠ h` installs host one with arm `Y` at `j` and host two with arm `X` at
`h`, with their backups at the depot (Section C.3). -/
def exOwn (Hs : OracleLastStep2.ExchangeHosts k) : Option (Fin k × Fin k) → Fin k ⊕ Fin 4 → Fin k
  | none => Hs.own₀
  | some jh => if jh.1 = jh.2 then Hs.own₀ else Hs.own₁ jh.1 jh.2

/-- **The exchange placement of Proposition 3.3.4.** The saved layout keeps both hosts at the depot
and every backup at home. The probes are the two arms `X` and `Y`, so the model of an exchange is
the saved table in pool units shifted by `z = (v(Y) - v(X)) / B` at its two titles. The base
payment uses the threshold `η`, and the exchanges use `λ`. -/
noncomputable def exchangePlacement (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (η lam : ℝ) :
    Placement k 2 (Fin k ⊕ Fin 4) (Option (Fin k × Fin k)) where
  hk := hk
  acct := acct
  run := run
  others := others
  base := Hs.base
  piece := Hs.piece
  own := exOwn Hs
  c₀ := none
  probes := ![Hs.X, Hs.Y]
  thr := fun c => match c with
    | none => η
    | some _ => lam
  mdl := fun T₀ bank pv c a t => T₀ a t / bank a + exShift (fun a => (pv 1 a - pv 0 a) / bank a) c a t

lemma sum_ite_symm (P : Fin k ≃ Fin k) (z : Fin k → ℝ) (j : Fin k) :
    ∑ i, (if P i = j then z i else 0) = z (P.symm j) := by
  rw [Finset.sum_eq_single (P.symm j)]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb (by rw [← h, Equiv.symm_apply_apply])
  · simp

lemma matchingScore_exShift (A : Fin k → Fin k → ℝ) (z : Fin k → ℝ) (j h : Fin k)
    (P : Fin k ≃ Fin k) :
    BipOpenGraph.matchingScore (fun a t => A a t + exShift z (some (j, h)) a t) P =
      BipOpenGraph.matchingScore A P + z (P.symm j) - z (P.symm h) := by
  unfold BipOpenGraph.matchingScore exShift
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_symm]
  ring

lemma abs_exShift_le (z : Fin k → ℝ) (c : Option (Fin k × Fin k)) (a t : Fin k) :
    |exShift z c a t| ≤ |z a| := by
  rcases c with _ | ⟨j, h⟩
  · simp [exShift]
  · by_cases hjh : j = h
    · subst hjh; simp [exShift]
    · exact OracleLastStep2.ite_sub_ite_abs_le (z a) (Ne.symm hjh) t

end Exchange


/-! ## Part 8: Proposition 3.3.4 makes the exchange pay -/

section Exchange334

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The charging bridge for the structural alternatives of Proposition 3.3.4, at heavy cutoff `d`,
retention cutoff `retCut` and component titles `R_T`: a smaller graph that changes the monitored
heavy structure, or that deletes `⌊d / 1000⌋` incidences at titles of `R_T`, is a charged leaf
event at a level `j' ≤ j`. -/
def Bridge334 (inp : EnclosedLevelInput n K k) (d : ℕ) (retCut : ℝ) (R_T : Finset (Fin k)) :
    Prop :=
  ∀ G'' : BipOpenGraph (Fin k) (Fin k), G''.edges ⊆ inp.G.edges → G''.edges ≠ inp.G.edges →
    (¬ BipOpenGraph.SameHeavyStructure d retCut inp.G G'' ∨
      d / 1000 ≤ (inp.G.edges.filter fun e => e.2 ∈ R_T).card -
        (G''.edges.filter fun e => e.2 ∈ R_T).card) →
    ∃ j', j' ≤ inp.j ∧ PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' j'

lemma sameHeavy_refl (d : ℕ) (retCut : ℝ) (G : BipOpenGraph (Fin k) (Fin k)) :
    BipOpenGraph.SameHeavyStructure d retCut G G :=
  ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- A structural alternative of Proposition 3.3.4 predicts progress through the bridge. -/
lemma modelOK_of_structural (hM : inp.G.perfectMatchings.Nonempty) {T : Fin k → Fin k → ℝ}
    {thr : ℝ} {d : ℕ} {retCut : ℝ} {R_T : Finset (Fin k)} (hd : 1000 ≤ d)
    (hbridge : Bridge334 inp d retCut R_T)
    (h : ¬ BipOpenGraph.SameHeavyStructure d retCut inp.G (keptGraph inp hM T thr) ∨
      d / 1000 ≤ (inp.G.edges.filter fun e => e.2 ∈ R_T).card -
        ((keptGraph inp hM T thr).edges.filter fun e => e.2 ∈ R_T).card) :
    ModelOK inp hM T thr := by
  have hne : (keptGraph inp hM T thr).edges ≠ inp.G.edges := by
    intro he
    rw [bip_eq he] at h
    rcases h with h | h
    · exact h (sameHeavy_refl d retCut inp.G)
    · rw [Nat.sub_self] at h
      have : 1 ≤ d / 1000 := (Nat.one_le_div_iff (by norm_num)).mpr hd
      omega
  exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM T thr) hne h)

/-- The signed difference `z = (v(Y) - v(X)) / B` of the two arms, in pool units. -/
noncomputable def exZ (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (pool : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (a : Fin k) : ℝ :=
  (inp.mval V a Hs.Y.toSet - inp.mval V a Hs.X.toSet) / inp.mval V a (TK.slotListSet pool)

/-- The saved table in pool units. -/
noncomputable def exBase (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (pool : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (a t : Fin k) : ℝ :=
  gTable V inp (OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀) a t /
    inp.mval V a (TK.slotListSet pool)

lemma exchange_model (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (η lam : ℝ)
    (c : Option (Fin k × Fin k)) :
    (exchangePlacement hk acct run others Hs η lam).model V inp c =
      fun a t => exBase V inp (run :: others) Hs a t + exShift (exZ V inp (run :: others) Hs) c a t :=
  rfl

/-- **Proposition 3.3.4 makes the exchange pay.** Take a retained heavy component `(R_B, R_T)`
at a dense level with the scale conditions of Section 3.2(a). Suppose the arms' signed difference
`z` in pool units has range at least `g` on `R_B`, the exchange threshold is
`λ = g / (1600 (k + 1)) / (10^7 (K + 1)^3)` and the base threshold `η ≤ λ / (100 (K + 1))`, and
the bridge charges the structural alternatives. Suppose further that every host is within
`e_h / 4` pool units of every backup (Section C.3), so that each installed table is within `e_h`
of its model, that both thresholds exceed the payment floor, and that the saved table has a
matching whose shortfall, increased by the arms and the installation error, is affordable. Then
the exchange placement pays. -/
theorem exchange_pays (hinp : inp.Valid j₀ V) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star retCut : ℝ} {d : ℕ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K d) (hret_cut : 100 * (d : ℝ) ≤ retCut)
    {R_B R_T : Finset (Fin k)} (hret : inp.G.IsRetainedHeavyComponent d retCut R_B R_T)
    {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
      g ≤ exZ V inp (run :: others) Hs i₂ - exZ V inp (run :: others) Hs i₁)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (hη0 : 0 < η) (hηle : η ≤ lam / (100 * ((K : ℝ) + 1)))
    (hbridge : Bridge334 inp d retCut R_T)
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    (exchangePlacement hk acct run others Hs η lam).Pays V inp hM := by
  classical
  set P := exchangePlacement hk acct run others Hs η lam with hPdef
  set z := exZ V inp (run :: others) Hs with hz_def
  set T₀ := exBase V inp (run :: others) Hs with hT₀
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hzmax : 0 ≤ zmax := le_trans (abs_nonneg _) (hz ⟨0, hk⟩)
  have hmodel : ∀ c, P.model V inp c = fun a t => T₀ a t + exShift z c a t := fun c =>
    exchange_model hk acct run others Hs η lam c
  have hm0 : P.model V inp none = T₀ := by
    rw [hmodel]; funext a t; simp [exShift]
  -- the selection, by Proposition 3.3.4 with zero model error
  have hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c) := by
    have herr : ∀ j ∈ R_T, ∀ h ∈ R_T, j ≠ h → ∀ Q ∈ inp.G.perfectMatchings,
        |BipOpenGraph.matchingScore (P.model V inp (some (j, h))) Q -
          (BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm h) + (0 : ℝ))| ≤ 0 := by
      intro j _ h _ _ Q _
      rw [hmodel, matchingScore_exShift]
      simp
    have h334 := BipOpenGraph.proposition_3_3_4 inp.G hinp.elementary hC_star hscale (Fintype.card_fin k)
      (Fintype.card_fin k) hinp.k_le hinp.K_lt hret_cut hret hM T₀ z (fun _ _ => 0)
      (fun j h => BipOpenGraph.matchingScore (P.model V inp (some (j, h)))) hg hrange hη0
      (by rw [← hlam]; exact hηle) le_rfl (by rw [← hlam]; positivity) herr
    dsimp only at h334
    rw [← hlam] at h334
    have hd : 1000 ≤ d := hscale.2.1
    rcases h334 with hbase | ⟨j, -, h, -, hjh, hex⟩
    · refine ⟨none, ?_⟩
      have hk0 : keptGraph inp hM (P.model V inp none) (P.thr none) =
          inp.G.retainedGraph hM (BipOpenGraph.matchingScore T₀) η := by
        rw [hm0]; rfl
      rw [show P.thr none = η from rfl] at hk0 ⊢
      rcases hbase with h1 | h1
      · exact modelOK_of_split hinp hM (by rw [hk0]; exact h1)
      · exact modelOK_of_structural hM hd hbridge (by rw [hk0]; exact h1)
    · refine ⟨some (j, h), ?_⟩
      have hthr : P.thr (some (j, h)) = lam := rfl
      rw [hthr]
      rcases hex with h1 | h1 | h1 | h1
      · exact modelOK_of_split hinp hM h1
      · exact modelOK_of_structural hM hd hbridge (Or.inl h1)
      · exact modelOK_of_structural hM hd hbridge (Or.inr h1)
      · exact modelOK_of_cert hinp hM hlam_pos h1
  -- the installation of Section C.3
  obtain ⟨hv0, hv1, hinst⟩ := OracleLastStep2.exchangeHosts_install V inp.reader
    (inp.W_slot.toSet \ TK.slotListSet P.pool) Hs hP.pieces
    (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
    (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
    (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
    (fun a => (V (inp.reader a)).val Hs.X.toSet)
    (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
    (fun a => (V (inp.reader a)).val Hs.Y.toSet)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => inp.mval V a (TK.slotListSet (run :: others))) hbank hint₁ hint₂
  set ε : Option (Fin k × Fin k) → ℝ := fun c => match c with
    | none => 0
    | some jh => if jh.1 = jh.2 then 0 else e_h with hε
  have hε0 : ∀ c, 0 ≤ ε c := by
    intro c; rcases c with _ | ⟨j, h⟩
    · exact le_rfl
    · show 0 ≤ (if j = h then (0 : ℝ) else e_h); split_ifs <;> linarith
  have hεle : ∀ c, ε c ≤ e_h := by
    intro c; rcases c with _ | ⟨j, h⟩
    · exact he_h
    · show (if j = h then (0 : ℝ) else e_h) ≤ e_h; split_ifs <;> linarith
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · -- each actual table is within `ε c` of its model
    intro c a l hal
    have hhold0 : P.hold none = OracleLastStep2.ownedHold Hs.base Hs.piece Hs.own₀ := rfl
    rcases c with _ | ⟨j, h⟩
    · rw [hm0]
      show |T₀ a l - gTable V inp (P.hold none) a l / inp.mval V a (TK.slotListSet (run :: others))|
        ≤ 0
      rw [hhold0, hT₀, exBase, sub_self, abs_zero]
    · by_cases hjh : j = h
      · subst hjh
        have hhold : P.hold (some (j, j)) = P.hold none := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece (exOwn Hs (some (j, j))) = _
          simp [exOwn]; rfl
        have hεc : ε (some (j, j)) = 0 := by simp [hε]
        rw [hεc, hmodel, hhold, hhold0]
        simp [exShift, hT₀, exBase]
        exact sub_self _
      · have hεc : ε (some (j, h)) = e_h := by simp [hε, hjh]
        rw [hεc, hmodel]
        have hhold : P.hold (some (j, h)) =
            (Hs.layout (Hs.own₁ j h) (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
              (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
              (fun a => (V (inp.reader a)).val Hs.X.toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
              (fun a => (V (inp.reader a)).val Hs.Y.toSet)).hold := by
          show OracleLastStep2.ownedHold Hs.base Hs.piece (exOwn Hs (some (j, h))) = _
          simp only [exOwn, hjh, ↓reduceIte]
          rfl
        have hhold0' : P.hold none =
            (Hs.layout Hs.own₀ (fun a t => (V (inp.reader a)).val (TK.slotListSet (Hs.base t)))
              (fun a t => (V (inp.reader a)).val (Hs.bk t).toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₁))
              (fun a => (V (inp.reader a)).val Hs.X.toSet)
              (fun a => (V (inp.reader a)).val (TK.slotListSet Hs.rest₂))
              (fun a => (V (inp.reader a)).val Hs.Y.toSet)).hold := rfl
        have e1 := hinst j h hjh a l
        have t1 := (hv1 j h hjh).2.2.2 a l
        have t0 := hv0.2.2.2 a l
        rw [← hhold] at t1
        rw [← hhold0'] at t0
        rw [t1, t0] at e1
        have hg1 : gTable V inp (P.hold (some (j, h))) a l =
            inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold (some (j, h)) l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        have hg0 : gTable V inp (P.hold none) a l =
            inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold none l)) := by
          unfold gTable; rw [ite_eq_left hal]; rfl
        show |T₀ a l + exShift z (some (j, h)) a l -
          gTable V inp (P.hold (some (j, h))) a l / inp.mval V a (TK.slotListSet (run :: others))|
          ≤ e_h
        rw [hT₀, exBase, ← hhold0, hg0, hg1, abs_sub_comm]
        have hsh : exShift z (some (j, h)) a l =
            (if l = j then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) -
            (if l = h then ((V (inp.reader a)).val Hs.Y.toSet - (V (inp.reader a)).val Hs.X.toSet) /
              inp.mval V a (TK.slotListSet (run :: others)) else 0) := rfl
        rw [hsh]
        have hB := hbank a
        convert e1 using 2
        unfold EnclosedLevelInput.mval
        field_simp
        ring
  · -- thresholds
    intro c
    rcases c with _ | ⟨j, h⟩
    · show (k : ℝ) * ypow k 2000 ≤ η - 2 * k * 0
      linarith
    · show (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * ε (some (j, h))
      have := hεle (some (j, h))
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  · -- shortfalls
    intro c
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp c a l| ≤ zmax := by
      intro a l _
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      exact (abs_exShift_le z c a l).trans (hz a)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro c
    have := hε0 c
    linarith
  · intro c
    have h1 := hεle c
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε c) ≤ 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith

end Exchange334


/-! ## Part 9: The one-piece placement of Proposition 3.3.5 -/

section OnePieceDef

variable {k : ℕ}

/-- The pieces of a one-piece placement (Section E.4): fixed bases, the piece `P` that moves, the
comparison piece `Q` (only read), a backup `D l` at each candidate head `l ∈ J`, and the head `h₀`
where `P` physically sits. -/
structure OnePiece (k : ℕ) where
  base : Fin k → List CakeSlot
  Pc : CakeSlot
  Qc : CakeSlot
  D : Fin k → List CakeSlot
  J : Finset (Fin k)
  h₀ : Fin k

namespace OnePiece

variable (O : OnePiece k)

/-- Movable pieces: `none` is `P`, and `some l` is the backup `D l`. -/
def piece : Option (Fin k) → List CakeSlot
  | none => [O.Pc]
  | some s => O.D s

/-- Owners of candidate `h`: a head `h ∈ J` other than `h₀` receives `P` and sends its backup to
`h₀` (Section E.4). Every other candidate keeps the physical placement. -/
def own (h : Fin k) : Option (Fin k) → Fin k
  | none => if h ∈ O.J ∧ h ≠ O.h₀ then h else O.h₀
  | some s => if h ∈ O.J ∧ h ≠ O.h₀ ∧ s = h then O.h₀ else s

/-- The model shift of candidate `h ∈ J`: `+z` at `h` and `-z` at `h₀`, i.e. the baseline table
with `Q` at `h₀` plus the gain `z` of the holder of `h`. -/
def shift (z : Fin k → ℝ) (h : Fin k) (a t : Fin k) : ℝ :=
  if h ∈ O.J then (if t = h then z a else 0) - (if t = O.h₀ then z a else 0) else 0

end OnePiece

/-- **The one-piece placement of Proposition 3.3.5.** The probes are `P` and `Q`, so the model of
candidate `h ∈ J` is the saved table in pool units with `+z` at `h` and `-z` at `h₀`, where
`z = (v(P) - v(Q)) / B`. Every candidate uses the threshold `λ`. -/
noncomputable def onePiecePlacement (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (O : OnePiece k) (lam : ℝ) :
    Placement k 2 (Option (Fin k)) (Fin k) where
  hk := hk
  acct := acct
  run := run
  others := others
  base := O.base
  piece := O.piece
  own := O.own
  c₀ := O.h₀
  probes := ![O.Pc, O.Qc]
  thr := fun _ => lam
  mdl := fun T₀ bank pv h a t => T₀ a t / bank a + O.shift (fun a => (pv 0 a - pv 1 a) / bank a) h a t

lemma val_ownedHold_sub {ι : Type} [Fintype ι] {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : OracleLastStep2.PiecesValid outside base piece)
    (own₀ own₁ : ι → Fin k) (v : CakeValuation) (t : Fin k) :
    v.val (TK.slotListSet (OracleLastStep2.ownedHold base piece own₁ t)) -
        v.val (TK.slotListSet (OracleLastStep2.ownedHold base piece own₀ t)) =
      ∑ i, v.val (TK.slotListSet (piece i)) *
        ((if own₁ i = t then 1 else 0) - (if own₀ i = t then 1 else 0)) := by
  rw [OracleLastStep2.val_ownedHold hv, OracleLastStep2.val_ownedHold hv, Finset.sum_filter,
    Finset.sum_filter, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma OnePiece.own_h₀ (O : OnePiece k) : O.own O.h₀ = fun i => match i with
    | none => O.h₀
    | some s => s := by
  funext i; rcases i with _ | s <;> simp [OnePiece.own]

lemma OnePiece.own_stay (O : OnePiece k) {h : Fin k} (hmv : ¬ (h ∈ O.J ∧ h ≠ O.h₀)) :
    O.own h = O.own O.h₀ := by
  funext i
  rcases i with _ | s
  · simp only [OnePiece.own, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    rw [ite_eq_right hmv]
  · simp only [OnePiece.own, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
    rw [ite_eq_right]
    intro h'; exact hmv ⟨h'.1, h'.2.1⟩

/-- Moving `P` to `h` and the backup `D h` to `h₀` changes the holding at `l` by the difference
of the two pieces, with sign `+` at `h` and `-` at `h₀`. -/
lemma OnePiece.val_diff (O : OnePiece k) {outside : Set ℝ}
    (hv : OracleLastStep2.PiecesValid outside O.base O.piece) (v : CakeValuation) {h : Fin k}
    (hJ : h ∈ O.J) (hne : h ≠ O.h₀) (l : Fin k) :
    v.val (TK.slotListSet (OracleLastStep2.ownedHold O.base O.piece (O.own h) l)) -
        v.val (TK.slotListSet (OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) l)) =
      (v.val O.Pc.toSet - v.val (TK.slotListSet (O.D h))) *
        ((if h = l then 1 else 0) - (if O.h₀ = l then 1 else 0)) := by
  rw [val_ownedHold_sub hv, Fintype.sum_option]
  have hown_none : O.own h none = h := by simp [OnePiece.own, hJ, hne]
  have hown0_none : O.own O.h₀ none = O.h₀ := by simp [OnePiece.own]
  have hown0_some : ∀ s, O.own O.h₀ (some s) = s := by intro s; simp [OnePiece.own]
  have hown_some : ∀ s, O.own h (some s) = if s = h then O.h₀ else s := by
    intro s; simp [OnePiece.own, hJ, hne]
  rw [Finset.sum_eq_single h]
  · rw [hown_none, hown0_none, hown0_some, hown_some, ite_eq_left rfl]
    simp only [OnePiece.piece, TK.slotListSet_singleton]
    ring
  · intro s _ hs
    rw [hown_some, hown0_some, ite_eq_right hs, sub_self, mul_zero]
  · simp

lemma OnePiece.abs_shift_le (O : OnePiece k) (z : Fin k → ℝ) (h a t : Fin k) :
    |O.shift z h a t| ≤ |z a| := by
  unfold OnePiece.shift
  by_cases hJ : h ∈ O.J
  · rw [ite_eq_left hJ]
    by_cases hh : h = O.h₀
    · rw [hh, sub_self, abs_zero]; exact abs_nonneg _
    · exact OracleLastStep2.ite_sub_ite_abs_le (z a) (Ne.symm hh) t
  · rw [ite_eq_right hJ, abs_zero]; exact abs_nonneg _

end OnePieceDef

section OnePiece335

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The charging bridge for the structural alternatives of Proposition 3.3.5 at heavy cutoff `d`:
a smaller graph that deletes a protected incidence, or at least `⌊d / 100⌋` incidences, is a
charged leaf event at a level `j' ≤ j`. -/
def Bridge335 (inp : EnclosedLevelInput n K k) (d : ℕ) : Prop :=
  ∀ G'' : BipOpenGraph (Fin k) (Fin k), G''.edges ⊆ inp.G.edges → G''.edges ≠ inp.G.edges →
    ((∃ i j, inp.G.IsProtectedIncidence d i j ∧ (i, j) ∉ G''.edges) ∨
      d / 100 ≤ inp.G.edges.card - G''.edges.card) →
    ∃ j', j' ≤ inp.j ∧ PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' j'

/-- The gain `z = (v(P) - v(Q)) / B` of the piece in pool units. -/
noncomputable def opZ (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (pool : List CakeSlot) (O : OnePiece k) (a : Fin k) : ℝ :=
  (inp.mval V a O.Pc.toSet - inp.mval V a O.Qc.toSet) / inp.mval V a (TK.slotListSet pool)

/-- The saved table in pool units, with `P` at `h₀`. -/
noncomputable def opBase (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (pool : List CakeSlot) (O : OnePiece k) (a t : Fin k) : ℝ :=
  gTable V inp (OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀)) a t /
    inp.mval V a (TK.slotListSet pool)

lemma onePiece_model (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (O : OnePiece k) (lam : ℝ) (h : Fin k) :
    (onePiecePlacement hk acct run others O lam).model V inp h =
      fun a t => opBase V inp (run :: others) O a t + O.shift (opZ V inp (run :: others) O) h a t :=
  rfl

/-- **Proposition 3.3.5 makes the one-piece placement pay.** Take `10 d` candidate heads `J`
adjacent to one buyer `r`, with the scale conditions of Section 3.2(a). Suppose the gain `z` in
pool units reaches `g₀` at some reader of a candidate, each candidate has `d / 2` neutral readers
(`|z| ≤ e ≤ g₀ / 1000`), every other reader of a candidate is protected, the threshold is
`λ = g₀ / (10^4 k)`, and the bridge charges the structural alternatives. Suppose further that every
backup is within `e_D` pool units of `Q` (Section E.4), that `λ` exceeds the payment floor, and
that the saved table has a matching whose shortfall, increased by the gain and the backup error, is
affordable. Then the one-piece placement pays. -/
theorem onePiece_pays (hinp : inp.Valid j₀ V) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} {d : ℕ} (hC_star : 1 ≤ C_star) (hscale : ScaleConditions C_star K d)
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r) (hJcard : 10 * d ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, ((d : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨ inp.G.IsProtectedIncidence d i j)
    (hbridge : Bridge335 inp d)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    (onePiecePlacement hk acct run others O lam).Pays V inp hM := by
  classical
  set P := onePiecePlacement hk acct run others O lam with hPdef
  set z := opZ V inp (run :: others) O with hz_def
  set T₀ := opBase V inp (run :: others) O with hT₀
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hk1 : 1 ≤ k := hk
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hzmax : 0 ≤ zmax := le_trans (abs_nonneg _) (hz ⟨0, hk⟩)
  have hmodel : ∀ h, P.model V inp h = fun a t => T₀ a t + O.shift z h a t := fun h =>
    onePiece_model hk acct run others O lam h
  -- the selection, by Proposition 3.3.5 with zero model error
  have hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c) := by
    set A : Fin k → Fin k → ℝ := fun a t => T₀ a t - (if t = O.h₀ then z a else 0) with hA
    have herr : ∀ j ∈ O.J, ∀ Q ∈ inp.G.perfectMatchings,
        |BipOpenGraph.matchingScore (P.model V inp j) Q -
          (BipOpenGraph.matchingScore A Q + z (Q.symm j) + (0 : ℝ))| ≤ 0 := by
      intro j hj Q _
      have hsh : P.model V inp j = fun a t => T₀ a t + exShift z (some (j, O.h₀)) a t := by
        rw [hmodel]; funext a t; simp [OnePiece.shift, exShift, hj]
      have hA' : BipOpenGraph.matchingScore A Q =
          BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) := by
        unfold BipOpenGraph.matchingScore
        rw [hA]
        simp only [Finset.sum_sub_distrib, sum_ite_symm]
      rw [hsh, matchingScore_exShift, hA']
      have h0 : BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm O.h₀) -
          (BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) + z (Q.symm j) + 0) = 0 := by ring
      rw [h0, abs_zero]
    have h335 := BipOpenGraph.proposition_3_3_5 inp.G hinp.elementary hC_star hscale
      (Fintype.card_fin k) (Fintype.card_fin k) hk1 hinp.k_le hM r O.J hJ hJcard A z
      (fun _ => 0) (fun j => BipOpenGraph.matchingScore (P.model V inp j)) hg₀ he he_le le_rfl
      (by positivity) herr hmax hneutral hprotected
    dsimp only at h335
    rw [← hlam] at h335
    have hd : 1000 ≤ d := hscale.2.1
    obtain ⟨h, -, halt⟩ := h335
    refine ⟨h, ?_⟩
    have hthr : P.thr h = lam := rfl
    rw [hthr]
    rcases halt with h1 | h1 | h1 | h1
    · exact modelOK_of_split hinp hM h1
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        obtain ⟨i, j, hprot, hnot⟩ := h1
        intro he
        exact hnot (show (i, j) ∈ (keptGraph inp hM (P.model V inp h) lam).edges by
          rw [he]; exact hprot.1)
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inl h1))
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        intro he
        have h2 : d / 100 ≤ inp.G.edges.card - (keptGraph inp hM (P.model V inp h) lam).edges.card :=
          h1
        rw [he, Nat.sub_self] at h2
        have : 1 ≤ d / 100 := (Nat.one_le_div_iff (by norm_num)).mpr (by omega)
        omega
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inr h1))
    · exact modelOK_of_cert hinp hM hlam_pos h1
  -- each actual table is within `ε h` of its model
  set ε : Fin k → ℝ := fun h => if h ∈ O.J ∧ h ≠ O.h₀ then e_D else 0 with hε
  have hε0 : ∀ h, 0 ≤ ε h := by intro h; simp only [hε]; split_ifs <;> linarith
  have hεle : ∀ h, ε h ≤ e_D := by intro h; simp only [hε]; split_ifs <;> linarith
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · intro h a l hal
    have hhold0 : P.hold O.h₀ = OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) := rfl
    have hg : ∀ h', gTable V inp (P.hold h') a l =
        inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold h' l)) := by
      intro h'; unfold gTable; rw [ite_eq_left hal]; rfl
    by_cases hmv : h ∈ O.J ∧ h ≠ O.h₀
    · have hεc : ε h = e_D := by simp only [hε]; rw [ite_eq_left hmv]
      rw [hεc, hmodel]
      set B := (V (inp.reader a)).val (TK.slotListSet (run :: others)) with hBdef
      set A := inp.A_mod a l with hAdef
      set v₀ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) l)) with hv₀
      set v₁ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own h) l)) with hv₁
      set p := (V (inp.reader a)).val O.Pc.toSet with hp
      set q := (V (inp.reader a)).val O.Qc.toSet with hq
      set dh := (V (inp.reader a)).val (TK.slotListSet (O.D h)) with hdh
      set s : ℝ := (if h = l then 1 else 0) - (if O.h₀ = l then 1 else 0) with hs
      have hB : 0 < B := hbank a
      have hQ : |dh - q| ≤ e_D * B := hDQ h hmv.1 hmv.2 a
      have hdiff : v₁ - v₀ = (p - dh) * s := O.val_diff hP.pieces (V (inp.reader a)) hmv.1 hmv.2 l
      have hs1 : |s| ≤ 1 := by
        rw [hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        all_goals simp [h1, h2]
      have hsh' : O.shift z h a l = s * z a := by
        unfold OnePiece.shift
        rw [ite_eq_left hmv.1, hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        · have h1' : l = h := h1.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_left h1', ite_eq_right h2', ite_eq_left h1, ite_eq_right h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : l = O.h₀ := h2.symm
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1, ite_eq_left h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2]; ring
      have hg1 : gTable V inp (P.hold h) a l = A + v₁ := by
        unfold gTable; rw [ite_eq_left hal]; rfl
      have hT : T₀ a l = (A + v₀) / B := by
        rw [hT₀]; unfold opBase gTable; rw [ite_eq_left hal]; rfl
      have hzv : z a = (p - q) / B := rfl
      show |T₀ a l + O.shift z h a l - gTable V inp (P.hold h) a l / B| ≤ e_D
      rw [hT, hsh', hzv, hg1]
      have hX : (A + v₀) / B + s * ((p - q) / B) - (A + v₁) / B = s * ((dh - q) / B) := by
        have : v₁ = v₀ + (p - dh) * s := by linarith
        rw [this]; field_simp; ring
      rw [hX, abs_mul, abs_div, abs_of_pos hB]
      have hQ' : |dh - q| / B ≤ e_D := by rw [div_le_iff₀ hB]; exact hQ
      have hnn : 0 ≤ |dh - q| / B := by positivity
      calc |s| * (|dh - q| / B) ≤ 1 * (|dh - q| / B) := mul_le_mul_of_nonneg_right hs1 hnn
        _ ≤ e_D := by rw [one_mul]; exact hQ'
    · have hεc : ε h = 0 := by simp only [hε]; rw [ite_eq_right hmv]
      have hhold : P.hold h = P.hold O.h₀ := by
        show OracleLastStep2.ownedHold O.base O.piece (O.own h) = _
        rw [O.own_stay hmv]; rfl
      have hsh : O.shift z h a l = 0 := by
        unfold OnePiece.shift
        by_cases hJh : h ∈ O.J
        · rw [ite_eq_left hJh]
          have hh : h = O.h₀ := by by_contra hh; exact hmv ⟨hJh, hh⟩
          rw [hh, sub_self]
        · rw [ite_eq_right hJh]
      rw [hεc, hmodel]
      show |T₀ a l + O.shift z h a l -
        gTable V inp (P.hold h) a l / inp.mval V a (TK.slotListSet (run :: others))| ≤ 0
      rw [hsh, add_zero, hhold, hT₀, opBase, ← hhold0, sub_self, abs_zero]
  · intro h
    show (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * ε h
    have := hεle h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro h
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp h a l| ≤ zmax := by
      intro a l _
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      exact (O.abs_shift_le z h a l).trans (hz a)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro h
    have := hε0 h
    linarith
  · intro h
    have h1 := hεle h
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε h) ≤
        8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith

end OnePiece335


/-! ## Part 10: The query budget -/

section Budget

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma readCost_le {hold : Fin k → List CakeSlot} {B : ℕ} (hB : ∀ t, (hold t).length ≤ B) :
    readCost inp hold ≤ B * (k + inp.activeEdges.card) := by
  unfold readCost
  calc ∑ t, (hold t).length * ((inp.G.readers t).image inp.reader).card
      ≤ ∑ t, B * ((inp.G.readers t).image inp.reader).card :=
        Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (hB t)
    _ = B * ∑ t, ((inp.G.readers t).image inp.reader).card := by rw [Finset.mul_sum]
    _ ≤ B * (k + inp.activeEdges.card) :=
        Nat.mul_le_mul_left _ (sum_image_readers_le inp (G := inp.G) subset_rfl)

/-- **The cost of a placement.** If every holding of every candidate has at most `B` slots and the
pool at most `L`, a placement with `m` probes asks at most `(2B + 4L + m + 9) (k + |activeEdges|)`
queries. -/
theorem Placement.cost_le {m : ℕ} {ι C : Type} [Fintype ι] [Fintype C] (hk : 1 ≤ k)
    {P : Placement k m ι C} {B L : ℕ} (hB : ∀ c t, (P.hold c t).length ≤ B)
    (hL : P.pool.length ≤ L) :
    P.cost inp ≤ (2 * B + 4 * L + m + 9) * (k + inp.activeEdges.card) := by
  have h0 := readCost_le (inp := inp) (hB P.c₀)
  have h1 : P.maxRead inp ≤ B * (k + inp.activeEdges.card) :=
    Finset.sup_le fun c _ => readCost_le (hB c)
  have hpl : P.pool.length = P.others.length + 1 := rfl
  unfold Placement.cost Placement.payQ
  set a := inp.activeEdges.card
  have e1 : P.pool.length * k ≤ L * k := Nat.mul_le_mul_right _ hL
  have e2 : 2 * k * (P.others.length + 1) ≤ 2 * L * k := by
    rw [← hpl]; nlinarith
  have e3 : P.others.length + 1 ≤ L * k := by
    rw [← hpl]; nlinarith
  have e4 : (2 * B + 4 * L + m + 9) * (k + a) =
      2 * (B * (k + a)) + 4 * L * k + 4 * L * a + m * k + m * a + 9 * k + 9 * a := by ring
  rw [e4]
  nlinarith

/-- Query constant: `C_w ≥ C_w_334 · c` lets `c (k + |activeEdges|)` queries fit `3/64` of the
level budget. -/
noncomputable def C_w_334 : ℝ := 13000

theorem queries_le_budget {C_w : ℝ} {c : ℕ} (hCw : C_w_334 * c ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ}
    (hq : q ≤ c * (k + inp.activeEdges.card)) :
    (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hqR : (q : ℝ) ≤ c * ((k : ℝ) + inp.activeEdges.card) := by exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hCw' : 13000 * (c : ℝ) ≤ C_w := by unfold C_w_334 at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : (k : ℝ) + inp.activeEdges.card ≤ 602 * GlobalComplexity.budgetA K (inp.j - 1) := by
    linarith
  have h2 : (q : ℝ) ≤ 602 * c * GlobalComplexity.budgetA K (inp.j - 1) := by
    calc (q : ℝ) ≤ c * ((k : ℝ) + inp.activeEdges.card) := hqR
      _ ≤ c * (602 * GlobalComplexity.budgetA K (inp.j - 1)) := mul_le_mul_of_nonneg_left h1 hc0
      _ = 602 * c * GlobalComplexity.budgetA K (inp.j - 1) := by ring
  have h3 : 13000 * c * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    refine mul_le_mul_of_nonneg_right ?_ hA0
    have hCw0 : 0 ≤ C_w := le_trans (by positivity) hCw'
    nlinarith
  have h4 : 0 ≤ (c : ℝ) * GlobalComplexity.budgetA K (inp.j - 1) := mul_nonneg hc0 hA0
  nlinarith

/-- A holding of an owner map has its base and at most `Cn` pieces of at most `Lp` slots. -/
lemma length_ownedHold_le {ι : Type} [Fintype ι] (base : Fin k → List CakeSlot)
    (piece : ι → List CakeSlot) (own : ι → Fin k) (t : Fin k) {Lp Cn : ℕ}
    (hLp : ∀ i, (piece i).length ≤ Lp)
    (hCn : (Finset.univ.filter fun i => own i = t).card ≤ Cn) :
    (OracleLastStep2.ownedHold base piece own t).length ≤ (base t).length + Cn * Lp := by
  unfold OracleLastStep2.ownedHold
  rw [List.length_append, List.length_flatMap]
  have : ((Finset.univ.filter fun i => own i = t).toList.map fun i => (piece i).length).sum ≤
      Cn * Lp := by
    rw [Finset.sum_map_toList]
    calc ∑ i ∈ Finset.univ.filter (fun i => own i = t), (piece i).length
        ≤ ∑ _i ∈ Finset.univ.filter (fun i => own i = t), Lp := Finset.sum_le_sum fun i _ => hLp i
      _ = (Finset.univ.filter fun i => own i = t).card * Lp := by simp
      _ ≤ Cn * Lp := Nat.mul_le_mul_right _ hCn
  omega

/-- An exchange candidate sends at most three backups and the four host parts to a title. -/
lemma exOwn_card_le (Hs : OracleLastStep2.ExchangeHosts k) (c : Option (Fin k × Fin k))
    (t : Fin k) : (Finset.univ.filter fun i => exOwn Hs c i = t).card ≤ 7 := by
  classical
  set j : Fin k := match c with
    | none => t
    | some jh => jh.1 with hj
  set h : Fin k := match c with
    | none => t
    | some jh => jh.2 with hh
  have hsub : (Finset.univ.filter fun i => exOwn Hs c i = t) ⊆
      (({j, h, t} : Finset (Fin k)).map Function.Embedding.inl) ∪
        (Finset.univ.map Function.Embedding.inr) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases i with s | x
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s, ?_, rfl⟩)
      rcases c with _ | ⟨j', h'⟩
      · have : s = t := hi.2
        simp [this]
      · by_cases hjh : j' = h'
        · have : s = t := by
            have h2 := hi.2
            simp only [exOwn, hjh, ↓reduceIte] at h2
            exact h2
          simp [this]
        · have h2 := hi.2
          simp only [exOwn, hjh, ↓reduceIte, OracleLastStep2.ExchangeHosts.own₁] at h2
          have hj' : j = j' := rfl
          have hh' : h = h' := rfl
          by_cases hs : s = j' ∨ s = h'
          · rcases hs with hs | hs <;> simp [hs, hj', hh']
          · rw [ite_eq_right hs] at h2
            simp [h2]
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (({j, h, t} : Finset (Fin k)).map Function.Embedding.inl).card +
        (Finset.univ.map (Function.Embedding.inr : Fin 4 ↪ Fin k ⊕ Fin 4)).card :=
        Finset.card_union_le _ _
    _ ≤ 3 + 4 := by
        rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact Nat.add_le_add_right Finset.card_le_three 4
    _ = 7 := rfl

/-- A one-piece candidate sends `P` and at most two backups to a title. -/
lemma onePiece_card_le (O : OnePiece k) (h t : Fin k) :
    (Finset.univ.filter fun i => O.own h i = t).card ≤ 3 := by
  classical
  have hsub : (Finset.univ.filter fun i => O.own h i = t) ⊆
      insert none (({t, h} : Finset (Fin k)).map ⟨some, Option.some_injective _⟩) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases i with _ | s
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨s, ?_, rfl⟩)
      have h2 := hi.2
      simp only [OnePiece.own] at h2
      by_cases hs : h ∈ O.J ∧ h ≠ O.h₀ ∧ s = h
      · simp [hs.2.2]
      · rw [ite_eq_right hs] at h2
        simp [h2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (({t, h} : Finset (Fin k)).map ⟨some, Option.some_injective _⟩).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ 2 + 1 := by rw [Finset.card_map]; exact Nat.add_le_add_right Finset.card_le_two 1
    _ = 3 := rfl

end Budget

/-! ## Part 11: The two entry points -/

section Entry

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The funded signed exchange of Proposition 3.3.4** (Section F.5, "The small held tail"):
read the saved table, the pool and the two arms; select the base payment or an ordered exchange
whose model predicts progress; install it (Section C.3), read its actual table and pay a
certified batch from the pool. -/
noncomputable def runProp334Exchange (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run : CakeSlot) (others : List CakeSlot)
    (Hs : OracleLastStep2.ExchangeHosts k) (η lam : ℝ) : RWTree n (PlOutcome k) :=
  runPlacement inp (exchangePlacement hk acct run others Hs η lam)

/-- **The calibrated one-piece placement of Proposition 3.3.5** (Section E.4 and Section F.5):
read the saved table, the pool, `P` and `Q`; select a candidate head whose model predicts
progress; move `P` there and its backup to `h₀`, read the actual table and pay a certified batch
from the pool. -/
noncomputable def runProp335Calibrated (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run : CakeSlot) (others : List CakeSlot) (O : OnePiece k)
    (lam : ℝ) : RWTree n (PlOutcome k) :=
  runPlacement inp (onePiecePlacement hk acct run others O lam)

/-- The slot bound of the exchange: a holding has its base, at most three backups and the four
host parts. -/
lemma exchange_hold_le (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (Hs : OracleLastStep2.ExchangeHosts k) (η lam : ℝ) {B₀ Lp : ℕ}
    (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp) (h2 : Hs.rest₂.length ≤ Lp)
    (hLp : 1 ≤ Lp) (c : Option (Fin k × Fin k)) (t : Fin k) :
    ((exchangePlacement hk acct run others Hs η lam).hold c t).length ≤ B₀ + 7 * Lp := by
  have hpiece : ∀ i, (Hs.piece i).length ≤ Lp := by
    intro i
    rcases i with s | x
    · simpa [OracleLastStep2.ExchangeHosts.piece] using hLp
    · fin_cases x
      · exact h1
      · simpa [OracleLastStep2.ExchangeHosts.piece] using hLp
      · exact h2
      · simpa [OracleLastStep2.ExchangeHosts.piece] using hLp
  have := length_ownedHold_le Hs.base Hs.piece (exOwn Hs c) t hpiece (exOwn_card_le Hs c t)
  have hb := hB₀ t
  change (OracleLastStep2.ownedHold Hs.base Hs.piece (exOwn Hs c) t).length ≤ _
  omega

/-- The slot bound of the one-piece placement. -/
lemma onePiece_hold_le (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (O : OnePiece k) (lam : ℝ) {B₀ Lp : ℕ}
    (hB₀ : ∀ t, (O.base t).length ≤ B₀) (hD : ∀ s, (O.D s).length ≤ Lp) (hLp : 1 ≤ Lp)
    (h t : Fin k) :
    ((onePiecePlacement hk acct run others O lam).hold h t).length ≤ B₀ + 3 * Lp := by
  have hpiece : ∀ i, (O.piece i).length ≤ Lp := by
    intro i
    rcases i with _ | s
    · simpa [OnePiece.piece] using hLp
    · exact hD s
  have := length_ownedHold_le O.base O.piece (O.own h) t hpiece (onePiece_card_le O h t)
  have hb := hB₀ t
  change (OracleLastStep2.ownedHold O.base O.piece (O.own h) t).length ≤ _
  omega

/-- **Specification of the exchange.** Every outcome meets its guarantees, the run asks at most
`3/64` of the level budget when `C_w ≥ C_w_334 (2 B₀ + 14 Lp + 4 L + 11)`, and the outcome is a
verified return whenever the placement pays (as `exchange_pays` shows it does under the
hypotheses of Proposition 3.3.4). -/
theorem runProp334Exchange_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp)
    (h2 : Hs.rest₂.length ≤ Lp) (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 7 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w) :
    SpecDep V (fun o q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧
        ∀ hM : inp.G.perfectMatchings.Nonempty,
          (exchangePlacement hk acct run others Hs η lam).Pays V inp hM → ∃ out, o = .done out)
      (runProp334Exchange inp hk acct run others Hs η lam) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_334; positivity) hCw
  have hspec := runPlacement_spec C_w hCw0 hinp hdense hP
  have hcost := Placement.cost_le (inp := inp) hk
    (exchange_hold_le hk acct run others Hs η lam hB₀ h1 h2 hLp) hL
  refine (SpecDep.of_spec hspec).mono fun o q ⟨⟨hsem, hpay⟩, hq⟩ => ⟨?_, hsem, hpay⟩
  exact queries_le_budget hCw hinp hdense (hq.trans hcost)

/-- **Specification of the one-piece placement**, as for the exchange. -/
theorem runProp335Calibrated_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (O.base t).length ≤ B₀) (hD : ∀ s, (O.D s).length ≤ Lp)
    (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 3 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w) :
    SpecDep V (fun o q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧
        ∀ hM : inp.G.perfectMatchings.Nonempty,
          (onePiecePlacement hk acct run others O lam).Pays V inp hM → ∃ out, o = .done out)
      (runProp335Calibrated inp hk acct run others O lam) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_334; positivity) hCw
  have hspec := runPlacement_spec C_w hCw0 hinp hdense hP
  have hcost := Placement.cost_le (inp := inp) hk
    (onePiece_hold_le hk acct run others O lam hB₀ hD hLp) hL
  refine (SpecDep.of_spec hspec).mono fun o q ⟨⟨hsem, hpay⟩, hq⟩ => ⟨?_, hsem, hpay⟩
  exact queries_le_budget hCw hinp hdense (hq.trans hcost)

end Entry


/-! ## Part 12: The failed calibration of Lemma C.3 -/

section C3

open Classical

variable {k : ℕ}

lemma slotListSet_erase {L : List CakeSlot} {Z : CakeSlot} (hZ : Z ∈ L) :
    TK.slotListSet L = TK.slotListSet (L.erase Z) ∪ Z.toSet := by
  have hp := List.perm_cons_erase hZ
  ext x
  simp only [TK.slotListSet, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨S, hS, hx⟩
    rcases List.mem_cons.mp (hp.subset hS) with rfl | h
    · exact Or.inr hx
    · exact Or.inl ⟨S, h, hx⟩
  · rintro (⟨S, hS, hx⟩ | hx)
    · exact ⟨S, List.mem_of_mem_erase hS, hx⟩
    · exact ⟨Z, hZ, hx⟩

lemma disjoint_erase {L : List CakeSlot} {Z : CakeSlot} (hZ : Z ∈ L) (hpw : PwDisj L) :
    Disjoint (TK.slotListSet (L.erase Z)) Z.toSet := by
  have hpw' : PwDisj (Z :: L.erase Z) :=
    List.Pairwise.perm hpw (List.perm_cons_erase hZ) fun h => h.symm
  unfold PwDisj at hpw'
  rw [List.pairwise_cons] at hpw'
  unfold TK.slotListSet
  rw [Set.disjoint_iUnion₂_left]
  intro S hS
  exact (hpw'.1 S hS).symm

/-- The grants after the withdrawal of `Z` from the depot `d`. -/
noncomputable def withdrawGrants (g : Fin k → List CakeSlot) (d : Fin k) (Z : CakeSlot) :
    Fin k → List CakeSlot :=
  fun l => if l = d then (g d).erase Z else g l

/-- Withdrawing a slot `Z` of the depot grant into the remainder keeps a cover. -/
theorem slotCover_withdraw {W : CakeSlot} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover W g rest) {d : Fin k} {Z : CakeSlot} (hZ : Z ∈ g d) :
    SlotCover W (withdrawGrants g d Z) (rest ++ [Z]) := by
  have hsplit := slotListSet_erase hZ
  have hdZ := disjoint_erase hZ (h.grants_pw d)
  have hsubE : TK.slotListSet ((g d).erase Z) ⊆ TK.slotListSet (g d) := by
    rw [hsplit]; exact Set.subset_union_left
  have hsubZ : Z.toSet ⊆ TK.slotListSet (g d) := by
    rw [hsplit]; exact Set.subset_union_right
  have hset : ∀ l, TK.slotListSet (withdrawGrants g d Z l) ⊆ TK.slotListSet (g l) := by
    intro l; unfold withdrawGrants
    split_ifs with hl
    · subst hl; exact hsubE
    · exact subset_rfl
  have hZrest : Disjoint Z.toSet (TK.slotListSet rest) :=
    (h.grants_rest_disj d).mono_left hsubZ
  refine ⟨fun l => ?_, ?_, fun l₁ l₂ hne => ?_, fun l => ?_, ?_⟩
  · unfold withdrawGrants
    split_ifs with hl
    · exact (h.grants_pw d).sublist List.erase_sublist
    · exact h.grants_pw l
  · refine pwDisj_append_iff.mpr ⟨h.rest_pw, pwDisj_singleton Z, ?_⟩
    rw [TK.slotListSet_singleton]; exact hZrest.symm
  · exact (h.grants_disj hne).mono (hset l₁) (hset l₂)
  · rw [TK.slotListSet_append, TK.slotListSet_singleton]
    refine Disjoint.union_right ((h.grants_rest_disj l).mono_left (hset l)) ?_
    unfold withdrawGrants
    split_ifs with hl
    · exact hdZ
    · exact ((h.grants_disj hl).mono_right hsubZ)
  · rw [TK.slotListSet_append, TK.slotListSet_singleton, ← h.cover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨l, hl⟩ | hx | hx)
      · exact Or.inl ⟨l, hset l hl⟩
      · exact Or.inr hx
      · exact Or.inl ⟨d, hsubZ hx⟩
    · rintro (⟨l, hl⟩ | hx)
      · by_cases hld : l = d
        · subst hld
          rw [hsplit] at hl
          rcases hl with hl | hl
          · exact Or.inl ⟨l, by unfold withdrawGrants; rw [ite_eq_left rfl]; exact hl⟩
          · exact Or.inr (Or.inr hl)
        · exact Or.inl ⟨l, by unfold withdrawGrants; rw [ite_eq_right hld]; exact hl⟩
      · exact Or.inr (Or.inl hx)

end C3

section C3Spec

open Classical

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The account after the withdrawal: `Z` leaves the depot grant and joins the held chart as a
plain entry. -/
noncomputable def c3Acct (acct : EnclosedAccount k) (d : Fin k) (Z : CakeSlot) :
    EnclosedAccount k :=
  ⟨withdrawGrants acct.grants d Z, acct.E ++ [tailEntry Z], acct.G_div, acct.M_acct⟩

/-- The measured division after the withdrawal, on the indicator of `X` with recorded values `xV`
and recorded account values `sv`. -/
noncomputable def c3Div (acct : EnclosedAccount k) (d : Fin k) (Z : CakeSlot) (X : List CakeSlot)
    (xV sv : Fin k → ℝ) (a u : Fin k) : EnclosedLevelOutcome k :=
  .earlyDivision ⟨withdrawGrants acct.grants d Z,
    TK.buildIndicatorUnspent (acct.E ++ [tailEntry Z]) X ((N_prec k)⁻¹ ^ TK.c_r_trial)
      ((xV a / sv a + xV u / sv u) / 2), acct.G_div, acct.M_acct⟩ (.measured a u)

/-- **The failed-calibration exit of Lemma C.3.** Read `Z`, `C` and the pool in every row. If
some row `w` has `2 c_w < v_w(Z)`, withdraw `Z` from the depot into the account and measure the
indicator of `Z` or of `C`, whichever separates the calibrating row `a` from the attaining row `u`
more (Lemma F.2). Otherwise decline. -/
noncomputable def runPropC3Failed (inp : EnclosedLevelInput n K k) (acct : EnclosedAccount k)
    (pool Cs : List CakeSlot) (d : Fin k) (Z : CakeSlot) (a u : Fin k) :
    RWTree n (PlOutcome k) :=
  (readBank inp [Z]).bind fun zV =>
  (readBank inp Cs).bind fun cV =>
  (readBank inp pool).bind fun bV =>
    if ∃ w, 2 * cV w < zV w then
      .pure (.done (if |cV u / (bV u + zV u) - cV a / (bV a + zV a)| ≤
          |zV u / (bV u + zV u) - zV a / (bV a + zV a)|
        then c3Div acct d Z [Z] zV (fun i => bV i + zV i) a u
        else c3Div acct d Z Cs cV (fun i => bV i + zV i) a u))
    else .pure .declined

/-- Hypotheses of the failed-calibration exit: the saved account whose held chart is the pool, the
slot `Z` in the depot grant, the reserve `C` inside the pool, room in the shortfall for the
withdrawal, and the small-tail data of Lemma C.3 (`B' = E + c + R`, the anchor cover, the share
range and the attainer `u`). -/
structure C3Hyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (acct : EnclosedAccount k) (pool Cs : List CakeSlot) (d : Fin k) (Z : CakeSlot)
    (a u : Fin k) (E R : Fin k → ℝ) (Ktax e_star ω : ℝ) : Prop where
  acct_valid : acct.Valid V inp
  acct_pos : ∀ i, 0 < acct.effVal V inp i
  pool_pw : PwDisj pool
  pool_set : TK.slotListSet pool = TK.wslotSet acct.E
  hZ : Z ∈ acct.grants d
  Cs_pw : PwDisj Cs
  Cs_sub : TK.slotListSet Cs ⊆ TK.slotListSet pool
  guard_full : inp.G.edges ⊆ acct.G_div.edges
  room : ∀ i, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct i + inp.mval V i Z.toSet ≤
    a_tol TK.A_trial k inp.j / k * (acct.effVal V inp i + inp.mval V i Z.toSet)
  decomp : ∀ i, inp.mval V i (TK.slotListSet pool) = E i + inp.mval V i (TK.slotListSet Cs) + R i
  E_nn : ∀ i, 0 ≤ E i
  R_nn : ∀ i, 0 ≤ R i
  c_pos : ∀ i, 0 < inp.mval V i (TK.slotListSet Cs)
  a_att : inp.mval V a Z.toSet = inp.mval V a (TK.slotListSet Cs)
  Ktax_pos : 0 < Ktax
  cover : ∀ i, Ktax * |inp.mval V i Z.toSet - inp.mval V i (TK.slotListSet Cs)| ≤ R i
  tail : ∀ i, 0 < inp.mval V i (TK.slotListSet pool) →
    E i / inp.mval V i (TK.slotListSet pool) ≤ 2 * e_star
  share : ∀ i j, 0 < inp.mval V i (TK.slotListSet pool) → 0 < inp.mval V j (TK.slotListSet pool) →
    |inp.mval V i (TK.slotListSet Cs) / inp.mval V i (TK.slotListSet pool) -
      inp.mval V j (TK.slotListSet Cs) / inp.mval V j (TK.slotListSet pool)| ≤ ω
  small_tail : 2 * e_star + Ktax⁻¹ + ω ≤ 1 / 2
  quarter : 2 / Ktax + ω ≤ 1 / 4
  attain_u : R u = Ktax * |inp.mval V u Z.toSet - inp.mval V u (TK.slotListSet Cs)|
  gap : gGap k * (10 * Ktax) ≤ ypow k 84

/-- **The failed-calibration exit returns a measured division.** Every outcome meets its
guarantees, and when some row has `2 c_w < v_w(Z)` the outcome is a measured division on the
account with `Z` withdrawn. It asks at most `(1 + |C| + |pool|) k` queries. -/
theorem runPropC3Failed_spec (C_w : ℝ) {acct : EnclosedAccount k} {pool Cs : List CakeSlot}
    {d : Fin k} {Z : CakeSlot} {a u : Fin k} {E R : Fin k → ℝ} {Ktax e_star ω : ℝ}
    (hk : 1 ≤ k) (h : C3Hyp V inp acct pool Cs d Z a u E R Ktax e_star ω) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        ((∃ w, 2 * inp.mval V w (TK.slotListSet Cs) < inp.mval V w Z.toSet) →
          ∃ out, o = .done out))
      ([Z].length * k + (Cs.length * k + pool.length * k))
      (runPropC3Failed inp acct pool Cs d Z a u) := by
  unfold runPropC3Failed
  refine (readBank_spec V inp (pwDisj_singleton Z)).bind fun zV hzV => ?_
  refine (readBank_spec V inp h.Cs_pw).bind fun cV hcV => ?_
  refine ((readBank_spec V inp h.pool_pw).bind (q₂ := 0) fun bV hbV => ?_).mono_budget
    (by rw [Nat.add_zero])
  simp only [TK.slotListSet_singleton] at hzV
  have hzV' : zV = fun i => inp.mval V i Z.toSet := funext hzV
  have hcV' : cV = fun i => inp.mval V i (TK.slotListSet Cs) := funext hcV
  have hbV' : bV = fun i => inp.mval V i (TK.slotListSet pool) := funext hbV
  subst hzV' hcV' hbV'
  by_cases hfail : ∃ w, 2 * inp.mval V w (TK.slotListSet Cs) < inp.mval V w Z.toSet
  · rw [ite_eq_left hfail]
    refine .pure ⟨?_, fun _ => ⟨_, rfl⟩⟩
    obtain ⟨w, hw⟩ := hfail
    -- the facts of the withdrawal
    have hacct := h.acct_valid
    have hcov : SlotCover inp.W_slot (withdrawGrants acct.grants d Z)
        ((acct.E ++ [tailEntry Z]).map TK.WeightedSlot.slot) := by
      have := slotCover_withdraw hacct.cover h.hZ
      simpa [tailEntry] using this
    have hZpool : Disjoint (TK.slotListSet pool) Z.toSet := by
      rw [h.pool_set]
      have hd := hacct.cover.grants_rest_disj d
      have hsplit := slotListSet_erase h.hZ
      have hsubZ : Z.toSet ⊆ TK.slotListSet (acct.grants d) := by
        rw [hsplit]; exact Set.subset_union_right
      exact (hd.mono_left hsubZ).symm
    set E₁ := acct.E ++ [tailEntry Z] with hE₁
    have hE₁set : TK.wslotSet E₁ = TK.slotListSet pool ∪ Z.toSet := by
      rw [hE₁, h.pool_set]; simp [TK.wslotSet, TK.slotListSet_append, tailEntry]
    have hval_S : ∀ i, (V (inp.reader i)).val (TK.wslotSet E₁) =
        inp.mval V i (TK.slotListSet pool) + inp.mval V i Z.toSet := by
      intro i
      rw [hE₁set]
      exact (V (inp.reader i)).val_union_disjoint hZpool Z.measurableSet
    have heff₁ : ∀ i, TK.wslotEffVal (V (inp.reader i)) E₁ =
        acct.effVal V inp i + inp.mval V i Z.toSet := by
      intro i
      rw [hE₁, TK.wslotEffVal_append, effVal_tail]; rfl
    have href₁ : ∀ i l, TK.wslotRefundVal (V (inp.reader i)) E₁ l =
        TK.wslotRefundVal (V (inp.reader i)) acct.E l := by
      intro i l
      rw [hE₁, TK.wslotRefundVal_append, refundVal_tail, add_zero]
    have hres₁ : ∀ e ∈ E₁, (N_prec k)⁻¹ ^ TK.c_r_trial ≤ TK.wslotResidual e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hacct.residual_floor e he
      · simp only [List.mem_singleton] at he; subst he
        rw [tailEntry_residual]; exact floor_le_one hk
    have hrnn₁ : ∀ e ∈ E₁, ∀ l, 0 ≤ e.refund l := by
      intro e he l
      rcases List.mem_append.mp he with he | he
      · exact hacct.refund_nonneg e he l
      · simp only [List.mem_singleton] at he; subst he; simp [tailEntry]
    -- the withdrawn account is valid
    have hvalid₁ : (c3Acct acct d Z).Valid V inp := by
      refine ⟨hcov, hrnn₁, hres₁, ?_, ?_, hacct.G_div_sub, hacct.matching, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hacct.stat_mem e he
        · simp only [List.mem_singleton] at he; subst he; simp [tailEntry]
      · have h1 : (c3Acct acct d Z).refundTitles ⊆ acct.refundTitles := by
          intro l hl
          unfold EnclosedAccount.refundTitles at hl ⊢
          rw [Finset.mem_filter] at hl ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨e, he, hne⟩ := hl.2
          rcases List.mem_append.mp (show e ∈ acct.E ++ [tailEntry Z] from he) with he | he
          · exact ⟨e, he, hne⟩
          · rw [List.mem_singleton] at he
            rw [he] at hne
            exact absurd rfl hne
        exact (Finset.card_le_card h1).trans hacct.refund_titles
      · intro a' b' hab hnot
        exact absurd (h.guard_full hab) hnot
      · intro i
        have hsc : ∀ l, (c3Acct acct d Z).effScore V inp i l =
            acct.effScore V inp i l - (if l = d then inp.mval V i Z.toSet else 0) := by
          intro l
          simp only [EnclosedAccount.effScore, c3Acct, TK.wslotRefundVal_append, refundVal_tail,
            add_zero]
          unfold EnclosedLevelInput.score withdrawGrants
          by_cases hl : l = d
          · subst hl
            rw [ite_eq_left rfl, ite_eq_left rfl]
            have hsplit := slotListSet_erase h.hZ
            have hdis := disjoint_erase h.hZ (hacct.cover.grants_pw l)
            have : inp.mval V i (TK.slotListSet (acct.grants l)) =
                inp.mval V i (TK.slotListSet ((acct.grants l).erase Z)) + inp.mval V i Z.toSet := by
              rw [hsplit]; exact (V (inp.reader i)).val_union_disjoint hdis Z.measurableSet
            rw [this]; ring
          · rw [ite_eq_right hl, ite_eq_right hl, sub_zero]
        have hev : (c3Acct acct d Z).effVal V inp i = acct.effVal V inp i + inp.mval V i Z.toSet :=
          heff₁ i
        rw [hev]
        refine le_trans ?_ (h.room i)
        show acct.G_div.rowShortfall ((c3Acct acct d Z).effScore V inp) acct.M_acct i ≤ _
        have hM := hacct.matching i
        have hne : (acct.G_div.neighbors i).Nonempty := ⟨acct.M_acct i, acct.G_div.mem_neighbors.mpr hM⟩
        conv_lhs => unfold BipOpenGraph.rowShortfall
        rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ fun l hl => ?_
        have hl' := acct.G_div.mem_neighbors.mp hl
        have e1 := acct.G_div.sub_le_rowShortfall (acct.effScore V inp) acct.M_acct hl'
        rw [hsc, hsc]
        have hz0 : 0 ≤ inp.mval V i Z.toSet := mval_nonneg i _
        split_ifs <;> linarith
    -- Lemma C.3: the means of `Q = (1 + 1_Z - 1_C) / 2` separate `a` and `u`
    have hpool_pos : ∀ i, 0 < inp.mval V i (TK.slotListSet pool) := by
      intro i
      have h1 := effVal_le_val (V (inp.reader i)) hacct.cover.rest_pw
        (fun e he => residual_le_one (hacct.refund_nonneg e he))
      have h2 := h.acct_pos i
      unfold EnclosedAccount.effVal at h2
      unfold EnclosedLevelInput.mval
      rw [h.pool_set]; linarith
    have hB : ∀ i S, (rawBank inp).normVal V i S = inp.mval V i S := rawBank_normVal V inp
    have hC3 := lemma_C3_audit_withdrawal_separation (rawBank inp) V inp.G d (Z := Z)
      (B'_set := TK.slotListSet pool) (C_set := TK.slotListSet Cs)
      (B' := fun i => inp.mval V i (TK.slotListSet pool))
      (c := fun i => inp.mval V i (TK.slotListSet Cs)) (E := E) (R := R) (a := a) (w := w) (u := u)
      (TK.measurableSet_slotListSet _) (TK.measurableSet_slotListSet _) h.Cs_sub hZpool
      (fun i => (hB i _).symm) (fun i => (hB i _).symm) h.decomp h.E_nn h.R_nn (h.c_pos a)
      (h.c_pos w) (by rw [hB]; exact h.a_att) (by rw [hB]; exact hw) h.Ktax_pos
      (fun i => by rw [hB]; exact h.cover i) h.tail h.share h.small_tail h.quarter (hpool_pos u)
      (by rw [hB]; exact h.attain_u)
    obtain ⟨-, -, -, hSa, hSu, -, hsep⟩ := hC3
    have hUmeas : MeasurableSet (TK.slotListSet pool ∪ Z.toSet) :=
      (TK.measurableSet_slotListSet _).union Z.measurableSet
    have hZS : Z.toSet ⊆ TK.slotListSet pool ∪ Z.toSet := Set.subset_union_right
    have hCS : TK.slotListSet Cs ⊆ TK.slotListSet pool ∪ Z.toSet :=
      h.Cs_sub.trans Set.subset_union_left
    rw [statisticMean_calPrefixStatistic (rawBank inp) V u Z.measurableSet
        (TK.measurableSet_slotListSet _) hUmeas hZS hCS hSu,
      statisticMean_calPrefixStatistic (rawBank inp) V a Z.measurableSet
        (TK.measurableSet_slotListSet _) hUmeas hZS hCS hSa, hB, hB, hB, hB, hB, hB] at hsep
    have hSval : ∀ i, inp.mval V i (TK.slotListSet pool ∪ Z.toSet) =
        inp.mval V i (TK.slotListSet pool) + inp.mval V i Z.toSet := by
      intro i
      exact (V (inp.reader i)).val_union_disjoint hZpool Z.measurableSet
    rw [hSval, hSval] at hsep
    set sv : Fin k → ℝ := fun i => inp.mval V i (TK.slotListSet pool) + inp.mval V i Z.toSet
      with hsv
    have hsv_pos : ∀ i, 0 < sv i := by
      intro i; have := hpool_pos i; have := mval_nonneg (V := V) (inp := inp) i Z.toSet
      simp only [hsv]; linarith
    -- the chosen indicator separates `a` and `u` by `1 / (5 K_tax)`
    have hK0 := h.Ktax_pos
    set zs : Fin k → ℝ := fun i => inp.mval V i Z.toSet / sv i with hzs
    set cs : Fin k → ℝ := fun i => inp.mval V i (TK.slotListSet Cs) / sv i with hcs
    have hsep' : 2 / (5 * Ktax) ≤ |zs u - zs a| + |cs u - cs a| := by
      have e1 : (1 / 2 + (inp.mval V u Z.toSet - inp.mval V u (TK.slotListSet Cs)) / (2 * sv u)) -
          (1 / 2 + (inp.mval V a Z.toSet - inp.mval V a (TK.slotListSet Cs)) / (2 * sv a)) =
          ((zs u - zs a) - (cs u - cs a)) / 2 := by
        have := hsv_pos u; have := hsv_pos a
        simp only [hzs, hcs]; field_simp; ring
      rw [e1, abs_div, abs_two] at hsep
      have := abs_sub (zs u - zs a) (cs u - cs a)
      have h5 : 2 / (5 * Ktax) = 2 * (1 / (5 * Ktax)) := by ring
      rw [h5]; linarith
    -- Lemma F.2 on the chosen indicator
    set w_star : ℝ := (N_prec k)⁻¹ ^ TK.c_r_trial with hw_star
    have hw_pos : 0 < w_star := floor_pos hk
    have hpwE₁ : (E₁.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet :=
      hcov.rest_pw
    have hva : ∀ i, 0 < (V (inp.reader i)).val (TK.wslotSet E₁) := by
      intro i; rw [hval_S]; exact hsv_pos i
    have hmeasure : ∀ (X : List CakeSlot) (xV : Fin k → ℝ),
        TK.slotListSet X ⊆ TK.wslotSet E₁ →
        (∀ i, xV i = inp.mval V i (TK.slotListSet X)) →
        1 / (5 * Ktax) ≤ |xV u / sv u - xV a / sv a| →
        (c3Div acct d Z X xV sv a u).Sem C_w V inp := by
      intro X xV hXsub hxV hgap
      obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, -, -, f11⟩ := TK.wslot_lemma_F2_full_bank X hw_pos
        hpwE₁ hXsub (fun e he => hres₁ e he)
        (fun e he => residual_le_one (hrnn₁ e he)) hrnn₁ (V (inp.reader a)) (V (inp.reader u))
        (hva a) (hva u)
      have hm : (xV a / sv a + xV u / sv u) / 2 =
          ((V (inp.reader a)).val (TK.slotListSet X) / (V (inp.reader a)).val (TK.wslotSet E₁) +
            (V (inp.reader u)).val (TK.slotListSet X) /
              (V (inp.reader u)).val (TK.wslotSet E₁)) / 2 := by
        rw [hxV, hxV, hval_S, hval_S]
        rfl
      unfold c3Div
      simp only [EnclosedLevelOutcome.Sem]
      rw [hm]
      refine ⟨valid_of_chart hvalid₁ f1 f2 f3 f4 f5 (fun e he => (f7 e he).1) f8, ?_, ?_⟩
      · intro i
        show 0 < TK.wslotEffVal (V (inp.reader i)) (TK.buildIndicatorUnspent E₁ X w_star
          (((V (inp.reader a)).val (TK.slotListSet X) / (V (inp.reader a)).val (TK.wslotSet E₁) +
            (V (inp.reader u)).val (TK.slotListSet X) /
              (V (inp.reader u)).val (TK.wslotSet E₁)) / 2))
        rw [f3, heff₁]
        have := h.acct_pos i
        have := mval_nonneg (V := V) (inp := inp) i Z.toSet
        linarith
      · rw [gGap_eq]
        unfold EnclosedAccount.effMean EnclosedAccount.effVal
        refine le_trans ?_ f11
        have hq : |xV u / sv u - xV a / sv a| =
            |(V (inp.reader a)).val (TK.slotListSet X) / (V (inp.reader a)).val (TK.wslotSet E₁) -
              (V (inp.reader u)).val (TK.slotListSet X) /
                (V (inp.reader u)).val (TK.wslotSet E₁)| := by
          rw [abs_sub_comm, hxV, hxV, hval_S, hval_S]; rfl
        rw [hq] at hgap
        rw [hw_star, floor_eq]
        have hg := h.gap
        have h84 := (ypow_pos hk 84).le
        have e1 : ypow k 84 * (1 / (5 * Ktax)) ≤ ypow k 84 * |(V (inp.reader a)).val
            (TK.slotListSet X) / (V (inp.reader a)).val (TK.wslotSet E₁) -
              (V (inp.reader u)).val (TK.slotListSet X) /
                (V (inp.reader u)).val (TK.wslotSet E₁)| := mul_le_mul_of_nonneg_left hgap h84
        have e2 : gGap k ≤ ypow k 84 * (1 / (5 * Ktax)) / 2 := by
          rw [show ypow k 84 * (1 / (5 * Ktax)) / 2 = ypow k 84 / (10 * Ktax) by field_simp; ring,
            le_div_iff₀ (by positivity)]
          linarith
        linarith
    have hZsub : TK.slotListSet [Z] ⊆ TK.wslotSet E₁ := by
      rw [hE₁set, TK.slotListSet_singleton]; exact Set.subset_union_right
    have hCsub : TK.slotListSet Cs ⊆ TK.wslotSet E₁ := by rw [hE₁set]; exact hCS
    show (if |cs u - cs a| ≤ |zs u - zs a|
      then c3Div acct d Z [Z] (fun i => inp.mval V i Z.toSet) sv a u
      else c3Div acct d Z Cs (fun i => inp.mval V i (TK.slotListSet Cs)) sv a u).Sem C_w V inp
    split_ifs with huse
    · refine hmeasure [Z] _ hZsub (fun i => by rw [TK.slotListSet_singleton]) ?_
      show 1 / (5 * Ktax) ≤ |zs u - zs a|
      have h5 : 2 / (5 * Ktax) = 2 * (1 / (5 * Ktax)) := by ring
      linarith
    · refine hmeasure Cs _ hCsub (fun i => rfl) ?_
      have : |zs u - zs a| < |cs u - cs a| := lt_of_not_ge huse
      show 1 / (5 * Ktax) ≤ |cs u - cs a|
      have h5 : 2 / (5 * Ktax) = 2 * (1 / (5 * Ktax)) := by ring
      linarith
  · rw [ite_eq_right hfail]
    exact .pure ⟨trivial, fun h' => absurd h' hfail⟩

end C3Spec


/-! ## Part 13: Links to the audit and to the charging -/

section Links

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma slotListSet_perm {L L' : List CakeSlot} (h : L.Perm L') :
    TK.slotListSet L = TK.slotListSet L' := by
  ext x
  simp only [TK.slotListSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨S, hS, hx⟩; exact ⟨S, h.subset hS, hx⟩
  · rintro ⟨S, hS, hx⟩; exact ⟨S, h.symm.subset hS, hx⟩

/-- **The small-held-tail hand-off of Section F.5 supplies the pool.** When the audit returns
`sharesClose acct held C R`, the pool `R :: (C ++ held)` is the held chart of a valid account
with positive rows, as `Placement.Valid` requires. -/
theorem sharesClose_pool {C_w : ℝ} {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    (h : (OracleDenseAuditF5.F5Outcome.sharesClose acct held C R).Sem C_w V inp) :
    acct.Valid V inp ∧ (∀ a, 0 < acct.effVal V inp a) ∧
      PwDisj (R :: (C.toList ++ held.map TK.WeightedSlot.slot)) ∧
      TK.slotListSet (R :: (C.toList ++ held.map TK.WeightedSlot.slot)) = TK.wslotSet acct.E ∧
      TK.slotListSet (R :: (C.toList ++ held.map TK.WeightedSlot.slot)) ⊆ inp.W_slot.toSet := by
  obtain ⟨hE, hval, hpos, -⟩ := h
  have hmap : acct.E.map TK.WeightedSlot.slot =
      held.map TK.WeightedSlot.slot ++ (C.toList ++ [R]) := by
    rw [hE, List.map_append, map_slot_plain]
  have hperm : (acct.E.map TK.WeightedSlot.slot).Perm
      (R :: (C.toList ++ held.map TK.WeightedSlot.slot)) := by
    rw [hmap]
    refine List.perm_append_comm.trans ?_
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  have hset : TK.slotListSet (R :: (C.toList ++ held.map TK.WeightedSlot.slot)) =
      TK.wslotSet acct.E := (slotListSet_perm hperm).symm
  refine ⟨hval, hpos, List.Pairwise.perm hval.cover.rest_pw hperm fun h => h.symm, hset, ?_⟩
  rw [hset]
  exact hval.cover.rest_subset

/-- Deleting incidences of the entrance graph deletes their images in the phase graph. -/
lemma embed_sdiff_sub (G G'' : BipOpenGraph (Fin k) (Fin k)) (S : Finset (Fin k × Fin k))
    (hS : S ⊆ G.edges \ G''.edges) :
    S.map (Function.Embedding.prodMap inp.inPB inp.inPT) ⊆
      (embedToPhase inp.inPB inp.inPT G).edges \ (embedToPhase inp.inPB inp.inPT G'').edges := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨heG, heG''⟩ := Finset.mem_sdiff.mp (hS he)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨e, heG, rfl⟩, fun hmem => heG'' ?_⟩
  obtain ⟨e', he', hee⟩ := Finset.mem_map.mp hmem
  have := (Function.Embedding.prodMap inp.inPB inp.inPT).injective hee
  rw [← this]; exact he'

/-- A batch of at least `⌊d / q⌋` incidences with `q ≤ 1000` and `d_1 ≤ d` is an ordinary
level-`1` batch. -/
lemma batch_level_one {G'' : BipOpenGraph (Fin k) (Fin k)} {S : Finset (Fin k × Fin k)}
    (hS : S ⊆ inp.G.edges \ G''.edges) {d q : ℕ} (hd1 : GlobalComplexity.cutoffD K 1 ≤ d)
    (hqd : q ≤ d) (hdq : d / q ≤ S.card) (hq0 : 0 < q) (hqle : q ≤ 1000) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' 1 := by
  refine PhaseLeafEvent.ordinaryBatch1 _ (embed_sdiff_sub inp.G G'' S hS) ?_
  rw [Finset.card_map]
  have h1 : (GlobalComplexity.cutoffD K 1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h2 : (d : ℝ) ≤ 2 * q * (d / q : ℕ) := by
    have hmod := Nat.div_add_mod d q
    have hlt := Nat.mod_lt d hq0
    have hdq1 : 1 ≤ d / q := Nat.div_pos hqd hq0
    have : d ≤ 2 * q * (d / q) := by nlinarith
    exact_mod_cast this
  have h3 : ((d / q : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hdq
  have hq1 : (q : ℝ) ≤ 1000 := by exact_mod_cast hqle
  unfold TK.c_ord_trial
  have hdq0 : (0 : ℝ) ≤ ((d / q : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **At level `1` the batch alternative of Proposition 3.3.4 is charged.** With heavy cutoff
`d ≥ max(d_1, 1000)`, the bridge of Proposition 3.3.4 needs only the heavy-structure changes. -/
theorem bridge334_of_heavy (hj : inp.j = 1) {d : ℕ} {retCut : ℝ} {R_T : Finset (Fin k)}
    (hd1 : GlobalComplexity.cutoffD K 1 ≤ d) (hd : 1000 ≤ d)
    (hheavy : ∀ G'' : BipOpenGraph (Fin k) (Fin k), G''.edges ⊆ inp.G.edges →
      G''.edges ≠ inp.G.edges → ¬ BipOpenGraph.SameHeavyStructure d retCut inp.G G'' →
      ∃ j', j' ≤ inp.j ∧
        PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' j') :
    Bridge334 inp d retCut R_T := by
  classical
  intro G'' hsub hne h
  rcases h with h | h
  · exact hheavy G'' hsub hne h
  · refine ⟨1, hj.ge, ?_⟩
    set S := (inp.G.edges.filter fun e => e.2 ∈ R_T) \ G''.edges
    have hS : S ⊆ inp.G.edges \ G''.edges := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    have hcard : (inp.G.edges.filter fun e => e.2 ∈ R_T).card -
        (G''.edges.filter fun e => e.2 ∈ R_T).card ≤ S.card := by
      have h1 : (inp.G.edges.filter fun e => e.2 ∈ R_T) \
          (G''.edges.filter fun e => e.2 ∈ R_T) ⊆ S := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_sdiff.mpr ⟨h1, fun h3 => h2 ?_⟩
        exact Finset.mem_filter.mpr ⟨h3, (Finset.mem_filter.mp h1).2⟩
      exact (Finset.le_card_sdiff _ _).trans (Finset.card_le_card h1)
    exact batch_level_one hS hd1 hd (h.trans hcard) (by norm_num) le_rfl

/-- **At level `1` the batch alternative of Proposition 3.3.5 is charged.** With heavy cutoff
`d ≥ max(d_1, 1000)`, the bridge of Proposition 3.3.5 needs only the protected deletions. -/
theorem bridge335_of_protected (hj : inp.j = 1) {d : ℕ}
    (hd1 : GlobalComplexity.cutoffD K 1 ≤ d) (hd : 1000 ≤ d)
    (hprot : ∀ G'' : BipOpenGraph (Fin k) (Fin k), G''.edges ⊆ inp.G.edges →
      G''.edges ≠ inp.G.edges → (∃ i j, inp.G.IsProtectedIncidence d i j ∧ (i, j) ∉ G''.edges) →
      ∃ j', j' ≤ inp.j ∧
        PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' j') :
    Bridge335 inp d := by
  intro G'' hsub hne h
  rcases h with h | h
  · exact hprot G'' hsub hne h
  · refine ⟨1, hj.ge, ?_⟩
    have hcard : inp.G.edges.card - G''.edges.card ≤ (inp.G.edges \ G''.edges).card :=
      Finset.le_card_sdiff _ _
    exact batch_level_one subset_rfl hd1 (by omega) (h.trans hcard) (by norm_num) (by norm_num)

end Links

end LeanCubic.UpperBound.OracleDenseProp334
