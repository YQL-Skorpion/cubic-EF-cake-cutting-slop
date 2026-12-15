import LeanCubic.UpperBound.OracleDenseMasterV2
import LeanCubic.UpperBound.OracleDenseCompCalExit
import LeanCubic.UpperBound.OracleDenseF5Probe
import LeanCubic.UpperBound.OracleDenseF5Recut

/-!
# A dense level after its preliminary stage: equal, comparable, null-reserve and failed-calibration stock

`OracleDenseMasterV2` asks for one dense level `1 ≤ j ≤ H` as a callback. Its preliminary stage
(`OracleDenseFinePrelim`, `OracleDenseCompCalExit.runDenseFinePrelimC`) returns an outcome with
`AuditPost` or a ready hand-off `r`. We want to finish the level from a ready hand-off in four
regimes of the stock: equal stock, comparable stock, fine stock with a row that values the reserve
at `0`, and fine stock whose calibration failed. In each regime we want an outcome with `AuditPost`
within `(32/64)` of the level budget, so that the preliminary stage (`30/64`) and this module fit
the level together.

## The route

The children of both layouts run first (`OracleDenseMasterV2.runChildLoops_spec`). The stages of
the audit then lift the children's discrepancies, recut the stopped layouts and try to restore them
(`runDenseF1CoreV2_spec`). When nothing is returned, the probe of `OracleDenseF5Probe` measures how
far every row's comparisons stray from the children's accounts, and Section F.5 runs on the recut
grants with the probe's demands (`runF5P`). After close shares on a small held chart, an exit pays
a funded demand, or the calibrated exit runs.

## What the module proves

1. *The probe applies to a ready hand-off* (Part 1). The spare hosts of Lemma A.4 are special slots
   of the stock, so they lie in the working slot, avoid the child's slot and are worth at least half
   of it (`spare_facts`). Every row has a free debit at its entry match (`full_M_edge`), and the
   restorations' invariant gives the fragmentation of the intact grants. So both failed lifts and
   both failed restorations give `ProbeHyp` (`probeHyp_ready`).
2. *Section F.5 on the probe's demands* (Part 2). The probe bounds the shortfall with the slack
   `ξ = N^{-40}` and no packet error, and the multiplier of its witnesses is `N^4`, so
   `OracleDenseF5Recut.ProbeInput.Valid` does not hold. What Section F.5 uses of the probe is
   collected in `ProbeFacts`, and the child's tolerance with the slack still fits a quarter of
   `a_j / k` (`lastTol_xi_le`). This gives `F5Hyp` (`mkF5Data_hyp_probe`), and rules out small crops
   (`smallCrops_false_probe`) and close shares on a held chart above `e_* = N^{-500}`
   (`sharesClose_sig_false_probe`).
3. *The anchor ends at a funded demand* (Part 3). Close shares come with an anchor that some row
   values at most at its taxed demand: the attaining row of the marks values it exactly there, and
   without a positive demand the anchor is empty (`runF5_top_spec`). The guarantee
   `OracleDenseF5Recut.F5Extra` records only the lower bound, and the unfunded exit needs this one.
4. *The runner* (Part 4). `runF5P` reads the held charts and the reserve, and runs Section F.5 on
   the probe's demands. After close shares on a small held chart, it reads the anchor and picks a
   row `u` whose demand the anchor funds exactly (Part 3 shows that one exists). If `u`'s demand is
   funded, i.e., taxed at `K_tax = N^{1245}` it reaches `u`'s reserve, the exit of that demand runs:
   the auxiliary exit of Lemma C.3 when the calibration demand attains it, and the payment exit of
   Lemma D.1 or Proposition 3.3.4 otherwise (`FundedExits`). If not, the calibrated exit runs
   (`calTree`). `runF5P_spec` proves `AuditPost` within `(6/64)` of the budget, given the exits'
   specifications.
5. *The calibrated exit when the top demand is not funded* (Part 5). Then `u`'s anchor is at most
   its reserve, and the agreeing shares give `U ≤ 3 c` and `K_tax D̂ ≤ 2 c` in every row
   (`unfunded_facts`).
   * In equal stock, with a row that values the reserve at `0`, and in fine stock whose calibration
     failed, this contradicts the share stage (`unfunded_vacuous`, from `reserve_ne_none`,
     `reserve_null_false` and `calFailed_not_small`).
   * In comparable stock with a positive reserve in every row, we restore the stopped layout, grant
     its held chart to the depot and hold `C_0` alone (`calIn`). Its shortfall is at most `N^{-400}`
     of the reserve (`calIn_facts`), so `runComparableCalExit_spec` returns an outcome with
     `AuditPost` (`calIn_valid`, `calTree_spec`).
   * For the auxiliary exit, `c3_sep_top` proves the separation of Lemma C.3 at the top row when
     the witness gives the reserve a tiny share, the case that `c3_sep` leaves out.
6. *The level* (Part 6). `runEqualCompAfterPrelim_spec`: within `(32/64)` of the level budget for
   `C_w ≥ C_w_eqc = 10^{11}` (in fact `14/64`: `2/64` for the children, `1/64` for the audit's
   stages, `5/64` for the probe and `6/64` for Section F.5), every outcome has `AuditPost`.

## Choices that differ from the prompt

* *No matched-debit refinement.* Changing the children's tables at the matched titles changes the
  children's entrance shortfalls, so the children would have to run on a new state with its own
  `PrelimV2Ready.Valid`. The refined debits violate `matched_free`, and the audit and the probe need
  `r.Valid` of the state the children ran on. So the children, the audit and the probe all run on
  `r.v2.st`, and `st.bErr` keeps its matched-entry error. The payment exit must fund it as it is.
* *The funded exits are callbacks.* The payments of Lemma D.1 and Proposition 3.3.4 need
  affordability and host interchangeability that no interface records. The exit of Lemma C.3
  carves `Z` out of its host, but `PrelimV2Ready.Valid.cal_fine` records only `Z ⊆ host`, not that
  `Z` is a prefix of it, so the split `H = Z ⊔ H'` of `c3Acct` is not available. Its room also
  needs the rebalancing bound `RebalOK` of the close shares, which `F5Extra` does not record (with
  it, `96 θ ≤ a_j / k` gives `3/4` of the allowance). So both exits enter through
  `FundedExits.Valid`, whose specifications receive everything the stages learned (`ExitCtx`), the
  row `u` and which demand attains `D̂_u`.
* *The dispatch is by the top row.* The prompt's exits pay the demand of the row that the anchor
  funds exactly. Dispatching on any funded row, as `OracleDenseF5Recut.smallEStage` does, could
  call the exit of Lemma C.3 on a row whose calibration demand says nothing about the anchor, and
  then the separation fails.
* *The precision mode.* A demand is funded when its tax reaches the reserve (`t = 1`), and a held
  chart is small below `e_* = N^{-500}`. With the prompt's `t = N^{830}` for equal and comparable
  stock, the anchor could be `N^{830}` times the reserve, and the comparable account's shortfall
  would not fit `N^{-400}` of the reserve.
* *The retained layout* is `dstOf pr`, a field of the exits chosen from the probe's result. A
  choice from the anchor's top row would need the stage's guarantees from given marks.
* *The children's invariants.* `FinePrelimReady.Valid` does not record the children's classes, so
  `ClassSizeInv` and `ActivePublicNotRetained` of the children are hypotheses (`hchild`).

## What the module does not build

* The funded exits (`FundedExits.Valid.aux_spec` and `pay_spec`).
* The children's class-size invariant and `ActivePublicNotRetained` for a ready hand-off.
* Fine stock whose calibration passed and whose reserve is positive in every row.
-/

namespace LeanCubic.UpperBound.OracleDenseEqualCompStep

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost ChildrenOK RecutOK NoLift KeepFails
  CorePost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti ypow_add' ypow_one
  ypow_le_one ypow_one_le ypow_succ_le k_mul_y gGap Fm Fm_pos F5Data F5Hyp F5Outcome optSet
  mval_nonneg plainEntries zeroStat)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF intactGrants)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI depot₀ c2Bank)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The probe on a ready hand-off -/

section ProbeHypV2

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- Every special slot of the stock is worth `F ± δ` of the working slot in every row. -/
lemma special_val (hinp : inp.Valid j₀ V) {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp)
    (s : Fin 8) (i : Fin k) :
    (Fm k - OracleDenseC2Prelim.δS k) * inp.mval V i inp.W_slot.toSet ≤
      inp.mval V i (atom r.lay.S (.sp s)).toSet ∧
    inp.mval V i (atom r.lay.S (.sp s)).toSet ≤
      (Fm k + OracleDenseC2Prelim.δS k) * inp.mval V i inp.W_slot.toSet := by
  obtain ⟨h8, hsp⟩ := OracleDenseF5Recut.v2_special hr
  have h := hr.stock_valid.hPubFTest ⟨s.val, Nat.lt_of_lt_of_le s.isLt h8⟩ i
  rw [← hsp s, OracleDenseF5Recut.v2_normVal hinp hr, OracleDenseF5Recut.v2_F hr,
    hr.P_prec.2.2] at h
  have hw := hinp.mval_pos i
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · have h3 : Fm k - OracleDenseC2Prelim.δS k ≤
        inp.mval V i (atom r.lay.S (.sp s)).toSet / inp.mval V i inp.W_slot.toSet := by linarith
    rwa [le_div_iff₀ hw] at h3
  · have h3 : inp.mval V i (atom r.lay.S (.sp s)).toSet / inp.mval V i inp.W_slot.toSet ≤
        Fm k + OracleDenseC2Prelim.δS k := by linarith
    rwa [div_le_iff₀ hw] at h3

lemma wI_ne_spI (a b : Fin 2) : wI a ≠ OracleDenseF5Recut.spI b := by
  fin_cases a <;> fin_cases b <;> decide

/-- **The spare hosts of a ready hand-off** lie in the working slot, are disjoint from the child's
slot, and are worth at least half of it to every row. -/
theorem spare_facts (hinp : inp.Valid j₀ V) {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp) :
    (∀ a, (OracleDenseF5Recut.spareHost r a).toSet ⊆ inp.W_slot.toSet) ∧
    (∀ a, Disjoint (r.st.layout a).child.W_slot.toSet (OracleDenseF5Recut.spareHost r a).toSet) ∧
    (∀ a i, (V (inp.reader i)).val (r.st.layout a).child.W_slot.toSet / 2 ≤
      (V (inp.reader i)).val (OracleDenseF5Recut.spareHost r a).toSet) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨-, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr
  refine ⟨fun a => ?_, fun a => ?_, fun a i => ?_⟩
  · exact OracleDenseC2Prelim.atom_sub hr.stock_valid _
  · rw [hr.W_slot a]
    exact hdisj _ _ (wI_ne_spI a a)
  · rw [hr.W_slot a]
    obtain ⟨-, hW⟩ := special_val hinp hr (wI a) i
    obtain ⟨hS, -⟩ := special_val hinp hr (OracleDenseF5Recut.spI a) i
    have hδ := OracleDenseC2Prelim.δS_τR_le hk
    have hτ := (OracleDenseC2Prelim.τR_pos hk).le
    rw [← OracleDensePrelimV2.AF5_Fm_eq] at hδ
    have hw := (hinp.mval_pos i).le
    have hF := (Fm_pos hk).le
    show inp.mval V i _ / 2 ≤ inp.mval V i (atom r.lay.S (.sp (OracleDenseF5Recut.spI a))).toSet
    have h1 : (Fm k + OracleDenseC2Prelim.δS k) / 2 ≤ Fm k - OracleDenseC2Prelim.δS k := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hw
    linarith

/-- Row `i`'s matched title of the entry matching is an edge. -/
lemma full_M_edge {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp) (i : Fin k) :
    (i, r.full.M i) ∈ inp.G.edges := by
  have hm := (hr.ext_valid.entry_account 0).matching i
  have e : (OracleDenseAuditG3.entryAccount inp r.st r.ext 0).M_acct = r.full.M := by
    show r.ext.entryMatching 0 = r.full.M
    exact hr.entry_matching 0
  rw [e] at hm
  exact hm

end ProbeHypV2

section ProbeHypMain

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **The probe's hypotheses hold on a ready hand-off** once both lifts and both restorations
failed. -/
theorem probeHyp_ready (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (hcore : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp r.v2.st a (steps a) (recut a)) :
    OracleDenseF5Probe.ProbeHyp C_w j₀ V inp r.v2.st r.v2.ext blk
      (OracleDenseF5Recut.spareHost r.v2) steps recut := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hsub, hdisj, hfit⟩ := spare_facts hinp hr.v2
  refine ⟨hinp, hdense, hr.v2.st_valid, hr.v2.ext_valid,
    fun a i => ⟨r.v2.full.M i, full_M_edge hr.v2 i, hr.v2.matched_free a i⟩, hsub, hdisj, hfit,
    hch.record, hch.Elen, fun a => (hcore a).1, fun a => (hcore a).2.1, fun a => ?_,
    fun a => (hcore a).2.2⟩
  have h := OracleDenseFinePrelim.frag2_restore_ready hinp hdense hB hc hr a
    (OracleDenseFinePrelim.recutCtx_of_audit hr hch a (hcore a).1) hk
    (OracleDenseF1Complete.exShape_nil hk (stockOrder k))
    (OracleDenseF1Complete.recut_grantsPW hr.v2.st_valid (hch.record a) (hcore a).1)
  have e : (fun l => (r.v2.st.layout a).placed l ++ (recut a l ++ [])) =
      intactGrants r.v2.st a (recut a) := by
    funext l; simp [intactGrants]
  rwa [e] at h

end ProbeHypMain

/-! ## Part 2: Section F.5 on the probe's demands -/

section ProbeFacts

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of mkF5Data
  demandOf le_demandOf_D le_demandOf_b le_demandOf_aux shellByPos homeB v2_layReserve v2_swapHyp
  v2_interchange_fits v2_special_facts v2_anchor_val retGrants_perm effScoreOf_congr lastTol_le
  tax_facts tI_ne_six F5Extra dStar_div_θ small_arith sig_arith)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **What Section F.5 needs of the probe**: the demands are nonnegative and fit the anchor, every
row's shortfall on the intact grants exceeds the child's tolerance and the slack `ξ` by at most its
compression error and its demand, and the failed restorations rule out the bank bound with small
demands. `RecutProbeRes.Valid` gives all of this (`probeFacts_of`). -/
structure ProbeFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D : Fin k → ℝ) : Prop where
  D_nonneg : ∀ i, 0 ≤ D i
  D_fit : ∀ i, KtaxF k * D i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  short_bound : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants r.st a (recut a))
        (OracleDenseHandOff.lastHeld t)) (OracleDenseHandOff.lastMatch t) i ≤
      (OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k) *
          TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t) + r.st.bErr i + D i
  no_sig_keepFails : ∀ a t, (steps a).getLast? = some t →
    OracleDenseHandOff.BankOK V inp r.st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
    (∀ i, r.st.bErr i + D i ≤
      ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) → False

/-- The probe's result gives `ProbeFacts`. -/
theorem probeFacts_of {spare : Fin 2 → CakeSlot} {res : OracleDenseF5Probe.RecutProbeRes k}
    (h : res.Valid V inp r.st r.ext spare steps recut) :
    ProbeFacts V inp r steps recut res.D_tr :=
  ⟨h.D_nonneg, h.D_fit, h.short_bound, h.no_sig_keepFails⟩

/-- The probe's demands as the interface of `OracleDenseF5Recut`. -/
def pin (D : Fin k → ℝ) : OracleDenseF5Recut.ProbeInput k := ⟨D, fun _ => none⟩

/-- The child's tolerance and the slack `ξ` fit a quarter of `a_j / k`. -/
lemma lastTol_xi_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (t : ChildStep n K k) :
    OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k ≤
      a_tol TK.A_trial k inp.j / k / 4 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h1 := lastTol_le hinp hdense t
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at ha
  have e : ypow k 40 = ypow k 22 * ypow k 18 := ypow_add' k (by norm_num)
  have h18 : ypow k 18 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp22 := (ypow_pos hk 22).le
  have hxi : OracleDenseF5Probe.xiTol k ≤ a_tol TK.A_trial k inp.j / k / 8 := by
    unfold OracleDenseF5Probe.xiTol
    rw [e]
    nlinarith
  linarith

/-- The arithmetic of the retained shortfall bound, with the slack. -/
lemma short_ret_arith' {α τ θ Kt ev c b D dem : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 4)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + 0 + D ≤ α / 2 * (ev + c + Kt * dem) := by
  have h1 : τ * ev ≤ α / 4 * ev := mul_le_mul_of_nonneg_right hτ hev
  have hαθ : α * (θ / 4) ≤ α := by nlinarith
  have hKt0 : 0 ≤ Kt := by
    by_contra hn; push Not at hn
    have : 0 ≤ α * (θ / 4) := by positivity
    nlinarith
  have hKt' : 8 ≤ α * Kt := le_trans hKt (by nlinarith)
  have h5 : 2 * dem ≤ α / 2 * (Kt * dem) := by nlinarith
  nlinarith

/-- The arithmetic of the source shortfall bound, with the slack. -/
lemma short_src_arith' {α τ θ Kt ev c b D dem : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 4)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hθ0 : 0 ≤ θ) (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + 0 + D ≤ α * (ev + θ / 4 * (c + Kt * dem)) := by
  have h1 : τ * ev ≤ α / 4 * ev := mul_le_mul_of_nonneg_right hτ hev
  have hαθ0 : 0 ≤ α * (θ / 4) := by positivity
  have h5 : 2 * dem ≤ α * (θ / 4) * (Kt * dem) := by nlinarith
  nlinarith

end ProbeFacts

section ProbeHypF5

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of mkF5Data
  demandOf le_demandOf_D le_demandOf_b le_demandOf_aux shellByPos homeB v2_layReserve v2_swapHyp
  v2_interchange_fits v2_special_facts v2_anchor_val retGrants_perm effScoreOf_congr lastTol_le
  tax_facts tI_ne_six RecutCtx RecutCtx.last RecutCtx.lastFacts)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **`F5Hyp` on the recut grants, from the probe's demands** (`mkF5Data_hyp` with the slack `ξ`
and no packet error). -/
theorem mkF5Data_hyp_probe (hc : RecutCtx C_w j₀ V inp r steps recut) {D : Fin k → ℝ}
    (hpr : ProbeFacts V inp r steps recut D) {aux : Fin k → ℝ}
    (hauxle : ∀ i, KtaxF k * aux i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst))) :
    F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r (pin D) aux)) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  obtain ⟨hcovS, hheldS, hMS⟩ := hc.lastFacts dst.rev hu
  set dem := demandOf r (pin D) aux with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hE : d.E = OracleDenseHandOff.lastHeld t := recHeld_of ht
  have hM : d.M = OracleDenseHandOff.lastMatch t := recMatch_of ht
  have hEs : d.srcE = OracleDenseHandOff.lastHeld u := recHeld_of hu
  have hMs : d.srcM = OracleDenseHandOff.lastMatch u := recMatch_of hu
  have hCC : layReserve r.st dst.rev = layReserve r.st dst := by
    rw [v2_layReserve hr, v2_layReserve hr dst]
  -- the demands
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hpr.D_nonneg a).trans (le_demandOf_D r (pin D) aux a)
  have hdemfit : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (max (D a) (r.st.bErr a)) (aux a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    refine max_le (max_le (hpr.D_fit a) ?_) (hauxle a)
    have := hr.bErr_strict a
    exact this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hFW : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    fun a => mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  -- the tolerances
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  obtain ⟨hKt, -⟩ := tax_facts hinp
  have hθ1 := θf_le_one hk
  -- the retained layout reorders the intact grants
  have hperm := retGrants_perm (steps := steps) (recut := recut) hinp hr dst hP sR sS c0 dem
  have hsc : effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E =
      effScoreOf V inp (intactGrants r.st dst (recut dst)) (OracleDenseHandOff.lastHeld t) := by
    rw [hE]; exact effScoreOf_congr (fun l => (slotListSet_perm (hperm l)).symm) _
  -- the swaps of the source layout
  obtain ⟨hs, hεA, hεT⟩ := v2_swapHyp hinp hr dst.rev (recut dst.rev)
  rw [Fin.rev_rev] at hs hεT
  have hsrc := src_facts (V := V) (inp := inp) hk d (B₀ := homeB r 0) (B₁ := homeB r 1)
    (dep := depot₀ inp) (g := intactGrants r.st dst.rev (recut dst.rev)) rfl
    (by unfold F5Data.srcRestList; rw [hEs]; exact hcovS) hs (by rw [hMs]; exact hMS)
    (fun i => 5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) hεA hεT
    (fun a => by
      rw [hEs, hMs]
      have h1 := hpr.short_bound dst.rev u hu a
      have h2 := lastTol_xi_le hinp hdense u
      have hev := held_effVal_nonneg hheldS hk (V (inp.reader a))
      have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
      refine h1.trans ?_
      show _ ≤ a_tol TK.A_trial k inp.j / k * (_ + θf k / 4 *
        (inp.mval V a (optSet (layReserve r.st dst.rev)) + KtaxF k * dem a))
      rw [hCC]
      have hDa : D a ≤ dem a := le_demandOf_D r (pin D) aux a
      have hba : r.st.bErr a ≤ dem a := le_demandOf_b r (pin D) aux a
      have := short_src_arith' (τ := OracleDenseHandOff.lastTol K k inp.j u +
        OracleDenseF5Probe.xiTol k) hα (by linarith) hev hc' hba hDa (hdem0 a) (θf_pos hk).le hKt
      linarith)
    (fun a => v2_interchange_fits hinp hr dst.rev a)
    (fun a => mul_nonneg hKpos.le (hdem0 a))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc.1, ?_, ?_, ?_, hsrc.2, ?_, hKpos, hdem0, ?_, ?_, ?_, ?_⟩
  · -- cover
    have h := cover_perm (SetCover.ofSlotCover hcovR) hperm
    unfold F5Data.retRest
    rw [hE]
    exact h.toSlotCover
  · -- the anchor host is off the shell
    obtain ⟨-, hdisj, -⟩ := v2_special_facts hinp hr
    show Disjoint r.st.anchorHost.toSet (atom r.lay.S (.sp (tI dst))).toSet
    rw [hr.anchor]; exact hdisj 6 (tI dst) (fun h => tI_ne_six dst h.symm)
  · rw [hE]; exact hheldR
  · intro a; exact hsR a
  · rw [hM]; exact hMR
  · -- the retained shortfall
    intro a
    rw [hsc, hM]
    have h1 := hpr.short_bound dst t ht a
    have h2 := lastTol_xi_le hinp hdense t
    have hev := held_effVal_nonneg hheldR hk (V (inp.reader a))
    have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    refine h1.trans ?_
    rw [hE]
    have hDa : D a ≤ dem a := le_demandOf_D r (pin D) aux a
    have hba : r.st.bErr a ≤ dem a := le_demandOf_b r (pin D) aux a
    have := short_ret_arith' (τ := OracleDenseHandOff.lastTol K k inp.j t +
      OracleDenseF5Probe.xiTol k) hα (by linarith) hev hc' hba hDa (hdem0 a) (θf_pos hk).le hθ1 hKt
    calc _ ≤ a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a))
          (OracleDenseHandOff.lastHeld t) + inp.mval V a (optSet (layReserve r.st dst)) +
          KtaxF k * dem a) := by linarith
      _ = a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a))
          (OracleDenseHandOff.lastHeld t) + inp.mval V a (optSet d.C) + d.Ktax * d.demand a) := rfl
  · intro a
    show c0 a ≤ 2 * inp.mval V a (optSet (layReserve r.st dst))
    rw [hc0 a]
    have := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    linarith
  · rw [hEs]; exact hheldS
  · intro a; exact hsS a
  · rw [hMs]; exact hMS
  · intro a
    show inp.mval V a (optSet (layReserve r.st dst.rev)) ≤ c0 a
    rw [hc0 a, hCC]
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := hdemfit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := hdemfit a
    have hA := v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      have := hFW a
      nlinarith
    exact h.trans (this.trans hA)
  · intro l
    have := hr.shell_ref hinp dst (shellTitle (depot₀ inp) l)
    rw [← AF5_Fm_eq] at this
    exact this
  · intro a
    show 0 ≤ c0 a
    rw [hc0 a]; exact mval_nonneg _ _

end ProbeHypF5

section ProbeNoSig

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of mkF5Data
  demandOf le_demandOf_D le_demandOf_b le_demandOf_aux shellByPos v2_layReserve F5Extra
  dStar_div_θ small_arith sig_arith small_coef RecutCtx RecutCtx.last RecutCtx.lastFacts)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **Small crops cannot follow failed restorations** (`smallCrops_false` on the probe's
demands). -/
theorem smallCrops_false_probe (hc : RecutCtx C_w j₀ V inp r steps recut) {D : Fin k → ℝ}
    (hpr : ProbeFacts V inp r steps recut D) {aux : Fin k → ℝ} (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r (pin D) aux))
      (.smallCrops acct held crops)) : False := by
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovS, hheldS, -⟩ := hc.lastFacts dst.rev hu
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r (pin D) aux)
  have hEs : d.srcE = OracleDenseHandOff.lastHeld u := recHeld_of hu
  have hpw : ((OracleDenseHandOff.lastHeld u).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovS.rest_pw).1
  have hθ := θf_pos hk
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by linarith) hΔ
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  refine hpr.no_sig_keepFails dst.rev u hu (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    rw [hEs] at hci
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    exact bank_smallCrops (c := inp.mval V i (optSet d.srcC)) (D := inp.mval V i (optSet d.srcC))
      hheldS hk (V (inp.reader i)) hpw hc0' (by linarith) (by rw [mul_comm]; exact hci) hΔ
  · have := (hf i).1; rwa [hEs] at this
  · obtain ⟨hspos, hci, hdi⟩ := hf i
    rw [hEs] at hspos hci hdi
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    have hdem0 : 0 ≤ demandOf r (pin D) aux i :=
      (hpr.D_nonneg i).trans (le_demandOf_D r (pin D) aux i)
    have hcs := dStar_div_θ hk hΔ hc0' hci
    have hds := dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have hDi : D i ≤ demandOf r (pin D) aux i := le_demandOf_D r (pin D) aux i
    have h := small_arith (p := 0) (q := 0) hspos.le hKpos (le_demandOf_b r (pin D) aux i) hDi
      (by simp) le_rfl hcs hds (y := ypow k 100) (by
        have h1 := small_coef hk
        have h2 : (0 : ℝ) ≤ (k : ℝ) * ypow k 498 * (4 * ypow k 166) := by
          have := (ypow_pos hk 498).le; have := (ypow_pos hk 166).le; positivity
        simp only [zero_mul, add_zero]
        linarith)
    linarith

/-- `4 / (e K_tax) ≤ N^{-100}` once `e ≥ N^{-500}`. -/
lemma sig_coef_500 (hk : 1 ≤ k) {e : ℝ} (he : ypow k 500 ≤ e) :
    4 / (e * KtaxF k) + 2 * 0 / e ≤ ypow k 100 := by
  have hp500 := ypow_pos hk 500
  have he0 : 0 < e := lt_of_lt_of_le hp500 he
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have key : 4 / (e * KtaxF k) + 2 * 0 / e = 4 * ypow k 1245 / e := by
    rw [hK]; field_simp; ring
  rw [key, div_le_iff₀ he0]
  have e1 : ypow k 1245 = ypow k 100 * ypow k 500 * ypow k 645 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  rw [e1]
  have h645 : ypow k 645 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp100 := ypow_pos hk 100
  have hxy := mul_pos hp100 hp500
  have h1 : 4 * (ypow k 100 * ypow k 500 * ypow k 645) ≤ ypow k 100 * ypow k 500 := by
    nlinarith [mul_le_mul_of_nonneg_left h645 hxy.le]
  have h2 : ypow k 100 * ypow k 500 ≤ ypow k 100 * e := mul_le_mul_of_nonneg_left he hp100.le
  linarith

/-- **Close shares on a significant held chart cannot follow failed restorations**
(`sharesClose_sig_false` on the probe's demands, for `N^{-500} ≤ e_* ≤ 1`). -/
theorem sharesClose_sig_false_probe (hc : RecutCtx C_w j₀ V inp r steps recut) {D : Fin k → ℝ}
    (hpr : ProbeFacts V inp r steps recut D) {aux : Fin k → ℝ} (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ} (heS : ypow k 500 ≤ eS) (heS1 : eS ≤ 1)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r (pin D) aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i)) (mkF5Data inp r hk dst steps recut hP sR sS c0
        (demandOf r (pin D) aux)).E) : False := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r (pin D) aux)
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, -⟩ := hc.lastFacts dst ht
  have hE : d.E = OracleDenseHandOff.lastHeld t := recHeld_of ht
  have hpw : ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hp500 := ypow_pos hk 500
  have heS0 : 0 < eS := lt_of_lt_of_le hp500 heS
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  set ev : Fin k → ℝ := fun a => TK.wslotEffVal (V (inp.reader a)) d.E with hev_def
  set U : Fin k → ℝ := fun a => acct.effVal V inp a with hU_def
  have hUeq : ∀ a, U a = ev a + inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
    intro a; show acct.effVal V inp a = _; rw [hacct]; exact d.effVal_retAcct G' xR 0 0 0 a
  have hev0 : ∀ a, 0 ≤ ev a := fun a => by
    show 0 ≤ TK.wslotEffVal _ d.E; rw [hE]; exact held_effVal_nonneg hheldR hk _
  have hheldv : ∀ a, TK.wslotEffVal (V (inp.reader a)) held = ev a := by
    intro a; rw [hheld, effVal_zeroStat]
  -- every row keeps a share `e_* / 2` on the chart
  obtain ⟨i, hi⟩ := hsig
  have hUi := hpos i
  have hgap : gGap k ≤ eS / 2 := by
    have : gGap k ≤ ypow k 500 / 2 := by
      unfold gGap
      have e : ypow k 19000 = ypow k 500 * ypow k 18500 := ypow_add' k (by norm_num)
      have h1 : ypow k 18500 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    linarith
  have hshr : ∀ a, eS * U a ≤ 2 * ev a := by
    intro a
    have hUa := hpos a
    have h1 := (hshare a i).1
    rw [hheldv, hheldv] at h1
    have hi' : eS < ev i / U i := by rw [lt_div_iff₀ hUi]; exact hi
    have h2 : ev i / U i - ev a / U a < gGap k := by
      have := (abs_lt.mp h1).1; linarith
    have h3 : eS / 2 ≤ ev a / U a := by linarith
    rw [le_div_iff₀ hUa] at h3
    linarith
  have hevpos : ∀ a, 0 < ev a := by
    intro a
    have := hshr a
    have := mul_pos heS0 (hpos a)
    linarith
  refine hpr.no_sig_keepFails dst t ht (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · -- the bank bound
    have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) := by
      show TK.wslotEffVal _ d.E = _; rw [hE]
    have hphys := held_effVal_le hheldR hk (V (inp.reader a)) hpw
    have h996 : ypow k 996 ≤ eS / 4 := by
      have e : ypow k 996 = ypow k 500 * ypow k 496 := ypow_add' k (by norm_num)
      have h1 : ypow k 496 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    have hsg := hshr a
    rw [hUeq] at hsg
    refine bank_significant hheldR hk (V (inp.reader a)) hpw h996 hc0' ?_
    rw [← hevE] at hphys
    have hP0 : 0 ≤ (V (inp.reader a)).val (TK.wslotSet (OracleDenseHandOff.lastHeld t)) :=
      le_trans (hev0 a) hphys
    have h1 : eS * (V (inp.reader a)).val (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
        (V (inp.reader a)).val (TK.wslotSet (OracleDenseHandOff.lastHeld t)) := by nlinarith
    have h2' : eS * inp.mval V a (optSet d.C) ≤ 2 * ev a := by
      nlinarith [mul_nonneg heS0.le hR0, mul_nonneg heS0.le (hev0 a)]
    have h2 : eS * inp.mval V a (optSet (layReserve r.st dst)) ≤ 2 * ev a := h2'
    have hc1 : 0 ≤ inp.mval V a (optSet (layReserve r.st dst)) := hc0'
    nlinarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ _
    rw [← hE]; exact this
  · have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hKR : KtaxF k * demandOf r (pin D) aux a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have hDa : D a ≤ demandOf r (pin D) aux a := le_demandOf_D r (pin D) aux a
    have := sig_arith (p := 0) (q := 0) heS0 hKpos (le_demandOf_b r (pin D) aux a) hDa hKR
      (by simp) le_rfl hc0' hR0 (hUeq a) (hev0 a) (hshr a) (sig_coef_500 hk heS)
    show _ ≤ ypow k 100 * TK.wslotEffVal _ _
    rw [← hE]
    linarith

end ProbeNoSig

/-! ## Part 3: The anchor ends at the attaining row's funded demand -/

section TopEnd

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (F5Extra cropStage_extra shareStage_extra)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves spec_and_leaves)
open Classical

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- A returned anchor is `R₀`. -/
def ShareEnd (R₀ : CakeSlot) : F5Outcome k → Prop
  | .sharesClose _ _ _ R => R = R₀
  | _ => True

/-- After close shares, the anchor is worth at most the funded demand of some row. -/
def TopEnd (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    F5Outcome k → Prop
  | .sharesClose _ _ _ R => ∃ u, inp.mval V u R.toSet ≤ d.Ktax * d.demand u
  | _ => True

lemma leaves_cropStage_end (R₀ : CakeSlot) (xR : ℝ) (RV : Fin k → ℝ) (u i : Fin k) (Q : CakeSlot)
    (w : ℝ) : Leaves (ShareEnd R₀) (cropStage inp d xR RV u i Q w) := by
  unfold cropStage
  refine (Leaves.triv _).bind fun fQ _ => ?_
  refine (Leaves.triv _).map fun fC _ => ?_
  split_ifs
  · unfold cropDecide
    dsimp only
    split_ifs <;> trivial
  · trivial

lemma leaves_shareStage_end (G' : Fin k → CakeSlot) (xR : ℝ) (RV : Fin k → ℝ) :
    Leaves (ShareEnd (d.anchor xR)) (shareStage inp d (fun _ => none) G' xR RV) := by
  unfold shareStage
  refine (Leaves.triv _).bind fun fC _ => ?_
  dsimp only
  split_ifs
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact (Leaves.triv _).bind fun sv _ => .pure (show d.anchor xR = d.anchor xR from rfl)
  · exact .pure (show d.anchor xR = d.anchor xR from rfl)

/-- **What the Section F.5 stage tells beyond its guarantees, with the anchor's end.** As
`runF5_extra_spec`, and close shares come with an anchor worth at most the funded demand of the
attaining row. -/
theorem runF5_top_spec (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V) :
    RWTree.Spec V (fun o => F5Extra V inp d o ∧ TopEnd V inp d o)
      (17 * k + 4 * inp.activeEdges.card + 4)
      (runF5SettleOrDivide inp d (fun _ => none)) := by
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
  -- the anchor is worth at most the attaining row's funded demand
  have hTop : ∀ o, F5Extra V inp d o ∧ ShareEnd (d.anchor xR) o →
      F5Extra V inp d o ∧ TopEnd V inp d o := by
    rintro o ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    cases o with
    | done out => trivial
    | smallCrops acct held crops => trivial
    | sharesClose acct held C R =>
        show ∃ u, inp.mval V u R.toSet ≤ d.Ktax * d.demand u
        have hR : R = d.anchor xR := he
        rw [hR]
        by_cases hex : ∃ a, 0 < d.demand a
        · exact ⟨u, le_of_eq (hupos hex).2⟩
        · refine ⟨u, ?_⟩
          have hx0 : xR = d.anchorHost.leftEnd := hnone hex
          have hR0 : (d.anchor xR).toSet = ∅ := by
            rw [hx0]
            unfold F5Data.anchor
            rw [CakeSlot.toSet_eq_empty_iff]
            simp [CakeSlot.prefixAt, d.anchorHost.clamp_eq_of_mem le_rfl d.anchorHost.hLe]
          have h0 : inp.mval V u (d.anchor xR).toSet = 0 := by
            rw [hR0]; simp [EnclosedLevelInput.mval]
          rw [h0]
          exact mul_nonneg h.Ktax_pos.le (h.demand_nonneg u)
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
    · exact RWTree.Spec.pure ⟨Or.inl ⟨_, _, _, rfl⟩, trivial⟩
    · push Not at hbad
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
      have hbudget : 2 * (∑ l, ((inp.G.readers l).image (rawBank inp).buyerIdx).card) + 2 * k ≤
          Bc4 := by
        have := sum_image_readers_le inp (G := inp.G) subset_rfl
        change 2 * (∑ l, ((inp.G.readers l).image inp.reader).card) + 2 * k ≤ _
        omega
      refine (hc4.mono_budget hbudget).bind fun o ho => ?_
      cases o with
      | failed t Q w i =>
          obtain ⟨-, hQt, -, -, -, -, -, -, hQpos, -, -⟩ := ho
          have hQsub : Q.toSet ⊆ d.shell.toSet := hQt.trans (d.hPart.subset_shell t)
          simp only [rawBank_normVal] at hQpos
          exact ((spec_and_leaves (cropStage_extra h hRV hdem hQsub hQpos)
            (leaves_cropStage_end (d.anchor xR) _ _ _ _ _ _)).mono_post
              fun o ho => hTop o ho).mono_budget (by omega)
      | passed G' =>
          obtain ⟨hpart, -, -⟩ := ho
          exact (spec_and_leaves (shareStage_extra hpart hdem)
            (leaves_shareStage_end G' xR _)).mono_post fun o ho => hTop o ho
  · exact ((spec_and_leaves (shareStage_extra d.hPart hdem)
      (leaves_shareStage_end d.shellGrants xR _)).mono_post fun o ho => hTop o ho).mono_budget
        (by omega)

end TopEnd

/-! ## Part 4: Section F.5 on the probe's demands, with its exits -/

section Runner

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch mkF5Data demandOf shellByPos
  SmallEData)
open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)
open Classical

variable {n K k : ℕ}

/-- The significance threshold `e_* = N^{-500}` of a held chart. -/
noncomputable def eStarC (k : ℕ) : ℝ := ypow k 500

/-- The calibration demand of row `i` in the call's measure. -/
noncomputable def auxM (r : FinePrelimReady n K k) (i : Fin k) : ℝ :=
  r.v2.aux_p i * r.v2.full.sv i

/-- Row `u`'s demand is funded on the reserve readings `c`: it is positive, and taxed, it reaches
the reserve. -/
def Funded (d : F5Data k) (c : Fin k → ℝ) (u : Fin k) : Prop :=
  0 < d.demand u ∧ c u ≤ d.Ktax * d.demand u

/-- **The funded exits after close shares on a small held chart**: the funded calibration demand
(Lemma C.3), the funded compression error or signed transfer demand (Lemma D.1 and
Proposition 3.3.4), and the choice of the retained layout from the probe's result. -/
structure FundedExits (n K k : ℕ) where
  dstOf : OracleDenseF5Probe.RecutProbeRes k → Fin 2
  runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  runPay : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)

/-- The pieces at the depot of the calibrated exit: the retained layout's held chart. -/
noncomputable def calXe (inp : EnclosedLevelInput n K k) (steps : List (ChildStep n K k))
    (l : Fin k) : List CakeSlot :=
  if l = depot₀ inp then (recHeld steps).map TK.WeightedSlot.slot else []

/-- **The input of the calibrated exit**: the retained layout `dst` with its recut grants, its
held chart granted to the depot, and the reserve `C_0` held without refunds. -/
noncomputable def calIn (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (dst : Fin 2)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    OracleDenseFinePrelim.CalExitIn n K k where
  dst := dst
  recut := recut dst
  Xe := calXe inp (steps dst)
  acct := ⟨fun l => placedL r.v2.lay dst l ++ (recut dst l ++ calXe inp (steps dst) l),
    [plainSlot r.v2.lay.S.C0], inp.G, recMatch inp.M₀ (steps dst)⟩
  thr := OracleDenseCompCalExit.thrC k

/-- **The calibrated exit** in pool units on `calIn`. -/
noncomputable def calTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (dst : Fin 2)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  (OracleDenseCompCalExit.runComparableCalExit inp r (calIn inp r dst steps recut)).map fun o =>
    match o with
    | .done out => out
    | .declined => .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- The stage after close shares: read the anchor, check that the held chart is small, find a
row whose demand the anchor funds exactly, and call the exit of that row's demand. -/
noncomputable def smallStage (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (ex : FundedExits n K k) (dst : Fin 2) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, eStarC k * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then
      .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
    else if htop : ∃ u, fR (inp.reader u) ≤ d.Ktax * d.demand u then
      if Funded d cV htop.choose then
        if d.demand htop.choose = auxM r htop.choose then
          ex.runAux ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩ htop.choose
        else ex.runPay ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩ htop.choose
      else calTree inp r dst steps recut
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **Section F.5 on the probe's demands.** -/
noncomputable def runF5P (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (pr : OracleDenseF5Probe.RecutProbeRes k)
    (ex : FundedExits n K k) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    if hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI (ex.dstOf pr))))
        (shellByPos inp r.v2.st (ex.dstOf pr)) then
      (readRestore inp ((recHeld (steps (ex.dstOf pr))).map TK.WeightedSlot.slot)
          (layReserve r.v2.st (ex.dstOf pr)) (fun _ => [])).bind fun oR =>
      (readRestore inp ((recHeld (steps (ex.dstOf pr).rev)).map TK.WeightedSlot.slot)
          (layReserve r.v2.st (ex.dstOf pr).rev) (fun _ => [])).bind fun oS =>
        (runF5SettleOrDivide inp
            (mkF5Data inp r.v2 hk (ex.dstOf pr) steps recut hP
              (obsEV inp (recHeld (steps (ex.dstOf pr))) oR)
              (obsEV inp (recHeld (steps (ex.dstOf pr).rev)) oS) (fun a => oR.fC (inp.reader a))
              (demandOf r.v2 (pin pr.D_tr) (auxM r))) (fun _ => none)).bind fun o =>
          match o with
          | .done out => .pure out
          | .smallCrops _ _ _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
          | .sharesClose acct held C R =>
              smallStage inp r ex (ex.dstOf pr) steps recut
                (mkF5Data inp r.v2 hk (ex.dstOf pr) steps recut hP
                  (obsEV inp (recHeld (steps (ex.dstOf pr))) oR)
                  (obsEV inp (recHeld (steps (ex.dstOf pr).rev)) oS)
                  (fun a => oR.fC (inp.reader a)) (demandOf r.v2 (pin pr.D_tr) (auxM r)))
                (fun a => oR.fC (inp.reader a)) acct held C R
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

end Runner

section RunnerSpec

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of mkF5Data demandOf
  shellByPos SmallEData F5Extra RecutCtx shellByPos_part recHeld_length_le f5Recut_cost_le
  doneShape_Elen divSlotCap_add_six f5FragOK_of)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **What an exit may use after close shares on a small held chart**: the ready hand-off, the
audit's facts, the probe's guarantees, `F5Hyp` for the audit data, the guarantees of the share
stage with the anchor's end, exact readings of the reserve and the anchor, and that every row
keeps at most `e_*` of the account on the held chart. -/
structure ExitCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (pr : OracleDenseF5Probe.RecutProbeRes k)
    (ex : FundedExits n K k) (D : SmallEData k) : Prop where
  ready : r.Valid j₀ V inp
  ctx : RecutCtx C_w j₀ V inp r.v2 steps recut
  children : ChildrenOK C_w j₀ V inp blk r.v2.st steps
  core : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
    KeepFails V inp r.v2.st a (steps a) (recut a)
  probe : pr.Valid V inp r.v2.st r.v2.ext (OracleDenseF5Recut.spareHost r.v2) steps recut
  hyp : F5Hyp V inp D.d
  data : ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk
      (atom r.v2.lay.S (.sp (tI (ex.dstOf pr)))) (shellByPos inp r.v2.st (ex.dstOf pr)))
      (sR sS : Fin k → ℝ),
    D.d = mkF5Data inp r.v2 hk (ex.dstOf pr) steps recut hP sR sS D.cV
      (demandOf r.v2 (pin pr.D_tr) (auxM r))
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  top : ∃ u, inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ eStarC k * D.acct.effVal V inp i

/-- **The validity of the funded exits.** Each exit is called on a row `u` whose demand the anchor
funds exactly, `σ_u(R) ≤ K_tax D̂_u`, and whose demand is funded. The auxiliary exit is called when
the calibration demand attains `D̂_u`, the payment exit otherwise. Each returns an outcome with
`AuditPost` within `(5/64)` of the level budget. -/
structure FundedExits.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (pr : OracleDenseF5Probe.RecutProbeRes k)
    (ex : FundedExits n K k) : Prop where
  aux_spec : ∀ D u, ExitCtx C_w j₀ V inp blk r steps recut pr ex D →
    inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u → Funded D.d D.cV u →
    D.d.demand u = auxM r u →
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (ex.runAux D u)
  pay_spec : ∀ D u, ExitCtx C_w j₀ V inp blk r steps recut pr ex D →
    inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u → Funded D.d D.cV u →
    D.d.demand u ≠ auxM r u →
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (ex.runPay D u)

/-- The calibration demands fit the anchor. -/
lemma auxM_fit {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (i : Fin k) :
    KtaxF k * auxM r i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have h := hr.aux_fit_mval i
  unfold auxM
  rw [hr.v2.sv_eq i]
  exact h

/-- The budget is linear in `C_w`. -/
lemma levelWorkBudget_div (C_w : ℝ) (K j : ℕ) (c : ℝ) :
    levelWorkBudget (C_w / c) K j = levelWorkBudget C_w K j / c := by
  unfold levelWorkBudget; ring

/-- **Section F.5 on the probe's demands.** For `C_w ≥ 64 C_w_f5_recut`, with the audit's facts,
the probe's guarantees, valid funded exits and a calibrated exit that meets its specification
whenever no demand is funded, `runF5P` returns an outcome with `AuditPost` within `(6/64)` of the
level budget. -/
theorem runF5P_spec (hCw : 64 * OracleDenseF5Recut.C_w_f5_recut ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (hcore : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp r.v2.st a (steps a) (recut a))
    {pr : OracleDenseF5Probe.RecutProbeRes k}
    (hpr : pr.Valid V inp r.v2.st r.v2.ext (OracleDenseF5Recut.spareHost r.v2) steps recut)
    {ex : FundedExits n K k} (hex : ex.Valid C_w j₀ V inp blk r steps recut pr)
    (hcal : ∀ D u, ExitCtx C_w j₀ V inp blk r steps recut pr ex D →
      inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u → ¬ Funded D.d D.cV u →
      SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (calTree inp r (ex.dstOf pr) steps recut)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (6 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runF5P inp r steps pr ex recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw0 : 0 ≤ C_w := le_trans (by unfold OracleDenseF5Recut.C_w_f5_recut; norm_num) hCw
  have hc : RecutCtx C_w j₀ V inp r.v2 steps recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hch.record, fun a t ht => (hcore a).1.1 t ht⟩
  have hpf := probeFacts_of hpr
  have hrok : ∀ a, RecutOK V r.v2.st blk a (steps a) (recut a) := fun a => (hcore a).1
  set dst := ex.dstOf pr with hdst
  have hP := shellByPos_part hr.v2 hk dst
  unfold runF5P
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hP)]
  have hH₁ := recHeld_length_le hc hch.Elen dst
  have hH₂ := recHeld_length_le hc hch.Elen dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (layReserve r.v2.st dst) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.v2.st dst.rev)
    (fun _ => []) (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.v2.st dst)) := fun a => hoR.2.1 a
  set d := mkF5Data inp r.v2 hk dst steps recut hP sR sS c0 (demandOf r.v2 (pin pr.D_tr) (auxM r))
    with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc hpf (auxM_fit hr) hk dst hP hsR hsS hc0
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  have hboth := OracleDenseNarrowPay.spec_and
    (runF5SettleOrDivide_spec' C_w hCw0 hF hinp hdense hplan) (runF5_top_spec hF hinp)
  refine (SpecDep.of_spec hboth).bind fun o m₃ ⟨⟨hosem, hoext, hotop⟩, hm₃⟩ => ?_
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₁
  have hlenEs : d.srcE.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₂
  have hlenC : ∀ a, (layReserve r.v2.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.v2.st a <;> simp
  -- the cost: the readings fit `1/64`, the exit `5/64`
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w / 64 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (6 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := f5Recut_cost_le hCw' hinp hdense (by simpa using hH₁) (by simpa using hH₂)
      hm₁ hm₂ hm₃ h4 (m₅ := 0) (by
        simp only [Nat.cast_zero]
        rw [levelWorkBudget_div]; positivity)
    rw [levelWorkBudget_div] at h
    push_cast at h ⊢
    nlinarith
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, f5FragOK_of hc hch hrok hr.coarse hB hcontig dst hk hP sR sS c0 _
        out hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := doneShape_Elen hoext hlenE hlenEs (hlenC dst) (hlenC dst.rev) acct kind hout
        exact h.trans (divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hpf hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallStage
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          eStarC k * acct.effVal V inp i),
          ExitCtx C_w j₀ V inp blk r steps recut pr ex
            ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ := fun hsmall =>
        { ready := hr
          ctx := hc
          children := hch
          core := hcore
          probe := hpr
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩
          top := hotop
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      have hsmallOf : (¬ ∃ i, eStarC k * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i) →
          ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤ eStarC k * acct.effVal V inp i := by
        intro hsig i
        push Not at hsig
        rw [hU i, ← hF.sRec i]; exact hsig i
      split_ifs with hsig htop hfund haux
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_probe hc hpf hk dst hP (le_refl _) (ypow_le_one hk 500) hosem
          ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ ⟨i, ?_⟩
        rw [hU i, ← hF.sRec i]
        exact hi
      · have hu : inp.mval V htop.choose R.toSet ≤ d.Ktax * d.demand htop.choose := by
          rw [← hfR]; exact htop.choose_spec
        exact (hex.aux_spec _ _ (hctx (hsmallOf hsig)) hu hfund haux).mono
          fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · have hu : inp.mval V htop.choose R.toSet ≤ d.Ktax * d.demand htop.choose := by
          rw [← hfR]; exact htop.choose_spec
        exact (hex.pay_spec _ _ (hctx (hsmallOf hsig)) hu hfund haux).mono
          fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · have hu : inp.mval V htop.choose R.toSet ≤ d.Ktax * d.demand htop.choose := by
          rw [← hfR]; exact htop.choose_spec
        exact (hcal _ _ (hctx (hsmallOf hsig)) hu hfund).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · exfalso
        obtain ⟨u, hu⟩ := hotop
        exact htop ⟨u, by rw [hfR]; exact hu⟩

end RunnerSpec

/-! ## Part 5: The calibrated exit when no demand is funded -/

section CalFacts

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (demandOf)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- All held pieces at one title cover their union. -/
lemma setCover_at (Xs : List CakeSlot) (hpw : Xs.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (dep : Fin k) :
    SetCover (TK.slotListSet Xs) (fun l => if l = dep then Xs else []) [] where
  grants_pw b := by
    split_ifs
    · exact hpw
    · exact List.Pairwise.nil
  rest_pw := List.Pairwise.nil
  grants_disj b₁ b₂ hne := by
    by_cases h1 : b₁ = dep
    · have h2 : b₂ ≠ dep := fun h => hne (h1.trans h.symm)
      simp only [h2, ite_false, TK.slotListSet_nil]
      exact Set.disjoint_empty _
    · simp only [h1, ite_false, TK.slotListSet_nil]
      exact Set.empty_disjoint _
  grants_rest_disj b := by
    simp only [TK.slotListSet_nil]
    exact Set.disjoint_empty _
  cover := by
    simp only [TK.slotListSet_nil, Set.union_empty]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      split_ifs at hb with h
      · exact hb
      · simp [TK.slotListSet_nil] at hb
    · intro hx
      exact ⟨dep, by simp only [ite_true]; exact hx⟩

/-- If the shares of the reserve and the anchor agree up to `g` with a row `u` whose anchor is at
most its reserve, every row's anchor is below its reserve plus `2 g U`. -/
lemma rho_lt {c ρ U cu ρu Uu g : ℝ} (hUpos : 0 < U) (hUu : 0 < Uu) (hρu : ρu ≤ cu)
    (hsc : |c / U - cu / Uu| < g) (hsr : |ρ / U - ρu / Uu| < g) : ρ < c + 2 * g * U := by
  have h1 : ρu / Uu ≤ cu / Uu := div_le_div_of_nonneg_right hρu hUu.le
  have h2 := (abs_lt.mp hsc).1
  have h3 := (abs_lt.mp hsr).2
  have h4 : ρ / U < c / U + 2 * g := by linarith
  have := (div_lt_iff₀ hUpos).mp h4
  have e1 : (c / U + 2 * g) * U = c + 2 * g * U := by field_simp
  linarith

/-- `U ≤ 3 c` when the held chart is small, the anchor of some row `u` is at most its reserve,
and the shares of the reserve and the anchor agree up to `g`. -/
lemma U_le_three {ev c ρ U cu ρu Uu g e : ℝ} (hU : U = ev + c + ρ) (hUpos : 0 < U)
    (hUu : 0 < Uu) (hev : ev ≤ e * U) (hρu : ρu ≤ cu)
    (hsc : |c / U - cu / Uu| < g) (hsr : |ρ / U - ρu / Uu| < g) (he : e + 2 * g ≤ 1 / 3) :
    U ≤ 3 * c := by
  have h5 := rho_lt hUpos hUu hρu hsc hsr
  nlinarith

end CalFacts

section CalVacuous

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (demandOf mkF5Data SmallEData)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {pr : OracleDenseF5Probe.RecutProbeRes k} {ex : FundedExits n K k} {D : SmallEData k}

/-- `e_* + 2 gGap ≤ 1/3`. -/
lemma eStar_gap (hk : 1 ≤ k) : eStarC k + 2 * gGap k ≤ 1 / 3 := by
  have h1 : eStarC k ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h2 : gGap k ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  linarith

/-- **What an unfunded exit learns from the share stage.** Let `u` be a row whose demand the
anchor funds exactly, and suppose its demand is not funded. Then the held chart is at most half of
every account and keeps a nonnegative residual, `u`'s anchor is at most its reserve, and the shares
give `U ≤ 3 c` and `K_tax D̂ ≤ 2 c` in every row. -/
theorem unfunded_facts (hctx : ExitCtx C_w j₀ V inp blk r steps recut pr ex D) {u : Fin k}
    (hu : inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u) (hnf : ¬ Funded D.d D.cV u) :
    (∀ e ∈ D.held, 0 ≤ TK.wslotResidual e) ∧
    (∀ a, TK.wslotEffVal (V (inp.reader a)) D.held ≤ (1 / 2) * D.acct.effVal V inp a) ∧
    D.C = layReserve r.v2.st (ex.dstOf pr) ∧
    inp.mval V u D.R.toSet ≤ inp.mval V u (optSet D.C) ∧
    (∀ a, D.acct.effVal V inp a ≤ 3 * inp.mval V a (optSet D.C)) ∧
    (∀ a, KtaxF k * D.d.demand a ≤ 2 * inp.mval V a (optSet D.C)) := by
  have hinp := hctx.ctx.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hk', hP, sR, sS, hd⟩ := hctx.data
  obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hctx.extra
  have hcV := hctx.cV_eq
  have hKt : D.d.Ktax = KtaxF k := by rw [hd]; rfl
  have hCd : D.d.C = layReserve r.v2.st (ex.dstOf pr) := by rw [hd]; rfl
  have hKpos := hctx.hyp.Ktax_pos
  -- the row `u`
  have hRu : inp.mval V u D.R.toSet ≤ inp.mval V u (optSet D.C) := by
    refine hu.trans ?_
    rw [← hcV]
    unfold Funded at hnf
    by_cases h0 : 0 < D.d.demand u
    · exact (not_le.mp fun h => hnf ⟨h0, h⟩).le
    · push Not at h0
      have := mul_nonpos_of_nonneg_of_nonpos hKpos.le h0
      rw [hcV]
      linarith [mval_nonneg (V := V) (inp := inp) u (optSet D.C)]
  -- the shares
  obtain ⟨hEsem, -, hpos, hshare⟩ := hctx.sem
  have hU := OracleDenseCompCalExit.effVal_sharesClose (V := V) (inp := inp) hEsem
  have hheldv : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.held =
      TK.wslotEffVal (V (inp.reader i)) D.d.E := by
    intro i; rw [hheld, effVal_zeroStat]
  have hsmallE := hctx.smallE
  have hgap := eStar_gap hk
  have hU3 : ∀ a, D.acct.effVal V inp a ≤ 3 * inp.mval V a (optSet D.C) := by
    intro a
    have hsh := hshare a u
    exact U_le_three (by rw [hU a, hheldv a]) (hpos a) (hpos u) (hsmallE a) hRu hsh.2.1 hsh.2.2
      hgap
  refine ⟨fun e he => ?_, fun a => ?_, by rw [hC, hCd], hRu, hU3, fun a => ?_⟩
  · rw [hheld] at he
    obtain ⟨e₀, he₀, -, hrf, -⟩ := residual_zeroStat he
    have : TK.wslotResidual e = TK.wslotResidual e₀ := by
      unfold TK.wslotResidual; rw [hrf]
    rw [this]
    exact (held_residual_pos hctx.hyp.held hk e₀ he₀).le
  · rw [hheldv a]
    have h1 := hsmallE a
    have hUa := hpos a
    have h2 : eStarC k ≤ 1 / 2 := (ypow_anti hk (by norm_num)).trans
      ((ypow_one_le hk).trans (by norm_num))
    nlinarith
  · -- `K_tax D̂_a ≤ σ_a(R) < c_a + 2 g U_a ≤ 2 c_a`
    have h1 : KtaxF k * D.d.demand a ≤ inp.mval V a D.R.toSet := by rw [← hKt]; exact hRdem a
    have hsh := hshare a u
    have h2 := rho_lt (hpos a) (hpos u) hRu hsh.2.1 hsh.2.2
    have h3 := hU3 a
    have hg0 : 0 ≤ gGap k := (ypow_pos hk 19000).le
    have hg : 6 * gGap k ≤ 1 := by
      have : gGap k ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      linarith
    have hc0 := mval_nonneg (V := V) (inp := inp) a (optSet D.C)
    nlinarith

/-- `K_tax ≥ 2`. -/
lemma two_le_KtaxF (hk : 1 ≤ k) : 2 ≤ KtaxF k := by
  have h := (ypow_anti hk (by norm_num : 1 ≤ 1245)).trans (ypow_one_le hk)
  have hp := ypow_pos hk 1245
  unfold KtaxF
  rw [le_inv_comm₀ (by norm_num) hp]
  linarith

/-- **No exit is needed in three regimes.** If the demand of a row that the anchor funds exactly
is not funded, close shares on a small held chart contradict equal stock (no reserve), a reserve
that some row values at `0`, and fine stock whose calibration failed. -/
theorem unfunded_vacuous (hctx : ExitCtx C_w j₀ V inp blk r steps recut pr ex D) {u : Fin k}
    (hu : inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u) (hnf : ¬ Funded D.d D.cV u)
    (hreg : r.v2.lay.S.kind = .equal ∨ (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
      CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) : False := by
  have hinp := hctx.ctx.inp_valid
  have hr := hctx.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hres, hsmall, hCeq, hRu, -, hdem2⟩ := unfunded_facts hctx hu hnf
  have hK1 := KtaxF_ge_one hk
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos hK1
  have ht1 : 1 / KtaxF k ≤ 1 := by rw [div_le_one hKpos]; exact hK1
  have hunf : ∃ u, inp.mval V u D.R.toSet ≤ KtaxF k * (1 / KtaxF k) * inp.mval V u (optSet D.C) :=
    ⟨u, by rw [mul_one_div_cancel hKpos.ne', one_mul]; exact hRu⟩
  have hres' := OracleDenseCompCalExit.layReserve_ready hr (ex.dstOf pr)
  have hsem := hctx.sem
  by_cases heq : r.v2.lay.S.kind = .equal
  · rw [hres', ite_eq_left heq] at hCeq
    rw [hCeq] at hsem hunf
    exact OracleDenseCompCalExit.reserve_ne_none hk hsem hres hsmall ht1 hunf
  · rw [hres', ite_eq_right heq] at hCeq
    rw [hCeq] at hsem hunf hdem2
    rcases hreg with h | ⟨i₀, hi₀⟩ | ⟨hfine, res, hres_mem, hfail⟩
    · exact heq h
    · have hb0 : 0 ≤ r.v2.lay.S.bVal i₀ := by
        rw [hr.v2.stock_valid.hbVal i₀]; exact EntranceBank.normVal_nonneg _ _ _ _
      have hz : r.v2.lay.S.bVal i₀ = 0 := le_antisymm (not_lt.mp hi₀) hb0
      exact OracleDenseCompCalExit.reserve_null_false hk hsem hres hsmall ht1 hunf
        (OracleDenseCompCalExit.mval_C0_null hinp hr hz)
    · -- every calibration demand is below its reserve
      have hcal : r.v2.cal = some res := by
        have : res ∈ r.v2.cal := hres_mem
        rcases hc : r.v2.cal with _ | res'
        · rw [hc] at this; exact absurd this (by simp)
        · rw [hc] at this; rw [Option.mem_def, Option.some_inj] at this; rw [this]
      refine OracleDenseFinePrelim.calFailed_not_small hr hfine hcal hfail fun i => ?_
      have hdi := hdem2 i
      have hai : auxM r i ≤ D.d.demand i := by
        obtain ⟨hk', hP, sR, sS, hd⟩ := hctx.data
        rw [hd]; exact OracleDenseF5Recut.le_demandOf_aux r.v2 (pin pr.D_tr) (auxM r) i
      have hw := hinp.mval_pos i
      have hC0 : inp.mval V i (optSet (some r.v2.lay.S.C0)) =
          r.v2.lay.S.bVal i * inp.mval V i inp.W_slot.toSet := by
        rw [OracleDenseFinePrelim.bVal_eq_r hinp hr.v2]
        simp only [optSet, Option.toList_some, TK.slotListSet_singleton]
        field_simp
      have hb0 : 0 ≤ r.v2.lay.S.bVal i := by
        rw [hr.v2.stock_valid.hbVal i]; exact EntranceBank.normVal_nonneg _ _ _ _
      have h1 : KtaxF k * (r.v2.aux_p i * inp.mval V i inp.W_slot.toSet) ≤
          2 * (r.v2.lay.S.bVal i * inp.mval V i inp.W_slot.toSet) := by
        have : KtaxF k * auxM r i ≤ KtaxF k * D.d.demand i :=
          mul_le_mul_of_nonneg_left hai hKpos.le
        unfold auxM at this
        rw [hr.v2.sv_eq i] at this
        rw [hC0] at hdi
        linarith
      have h2 : KtaxF k * r.v2.aux_p i ≤ 2 * r.v2.lay.S.bVal i := by
        have : (KtaxF k * r.v2.aux_p i) * inp.mval V i inp.W_slot.toSet ≤
            (2 * r.v2.lay.S.bVal i) * inp.mval V i inp.W_slot.toSet := by linarith
        exact le_of_mul_le_mul_right this hw
      have hK2 := two_le_KtaxF hk
      by_cases ha : 0 ≤ r.v2.aux_p i
      · nlinarith
      · push Not at ha; linarith

end CalVacuous

section CalComparable

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (demandOf mkF5Data SmallEData recHeld recMatch
  recHeld_of recMatch_of RecutCtx RecutCtx.last RecutCtx.lastFacts recHeld_length_le)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- A row's shortfall survives a perturbation of its row by `ε`, plus `2 ε`. -/
lemma rowShortfall_le_row {G : BipOpenGraph (Fin k) (Fin k)} {A B : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} (hM : G.IsPerfectMatching M) (a : Fin k) {ε : ℝ}
    (h : ∀ l, |A a l - B a l| ≤ ε) : G.rowShortfall B M a ≤ G.rowShortfall A M a + 2 * ε := by
  have hne : (G.neighbors a).Nonempty := ⟨M a, G.mem_neighbors.mpr (hM a)⟩
  conv_lhs => unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hl' := G.mem_neighbors.mp hl
  have e1 := G.sub_le_rowShortfall A M hl'
  have e2 := abs_le.mp (h l)
  have e3 := abs_le.mp (h (M a))
  linarith [e2.1, e2.2, e3.1, e3.2]

/-- The arithmetic of the comparable exit's shortfall: below `N^{-400}` of the reserve. -/
lemma cal_short_arith (hk : 1 ≤ k) {S τ ev b D dem c U h : ℝ}
    (hS : S ≤ τ * ev + b + D + 2 * h) (hτ : τ ≤ 1) (hev0 : 0 ≤ ev) (hb : b ≤ dem) (hD : D ≤ dem)
    (hdem : KtaxF k * dem ≤ 2 * c) (hev : ev ≤ eStarC k * U) (hU : U ≤ 3 * c)
    (hh : ypow k 84 * h ≤ ev) (hc : 0 ≤ c) : S ≤ ypow k 400 * c := by
  have hp84 := ypow_pos hk 84
  have hp416 := ypow_pos hk 416
  have hp1245 := ypow_pos hk 1245
  have hp400 := ypow_pos hk 400
  have e500 : eStarC k = ypow k 84 * ypow k 416 := by
    unfold eStarC; exact ypow_add' k (by norm_num)
  have he0 : 0 ≤ eStarC k := by rw [e500]; positivity
  -- the held chart
  have hev3 : ev ≤ 3 * (ypow k 84 * ypow k 416) * c := by
    rw [e500] at hev
    have := mul_le_mul_of_nonneg_left hU (show 0 ≤ ypow k 84 * ypow k 416 by positivity)
    nlinarith
  have hh3 : h ≤ 3 * ypow k 416 * c := by
    have h1 : ypow k 84 * h ≤ ypow k 84 * (3 * ypow k 416 * c) := by nlinarith
    exact le_of_mul_le_mul_left h1 hp84
  -- the demands
  have hdem' : dem ≤ ypow k 1245 * (2 * c) := by
    have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp
    have := mul_le_mul_of_nonneg_left hdem hp1245.le
    have e : ypow k 1245 * (KtaxF k * dem) = dem := by
      rw [← mul_assoc, mul_comm (ypow k 1245), hK, one_mul]
    linarith
  have h416 : ypow k 416 ≤ ypow k 400 / 1000 := by
    rw [show ypow k 416 = ypow k 400 * ypow k 16 from ypow_add' k (by norm_num)]
    have := (ypow_anti hk (by norm_num : 1 ≤ 16)).trans (ypow_one_le hk)
    nlinarith
  have h84 : ypow k 84 ≤ 1 := ypow_le_one hk 84
  have h1245 : ypow k 1245 ≤ ypow k 400 / 1000 := by
    rw [show ypow k 1245 = ypow k 400 * ypow k 845 from ypow_add' k (by norm_num)]
    have := (ypow_anti hk (by norm_num : 1 ≤ 845)).trans (ypow_one_le hk)
    nlinarith
  have hτev : τ * ev ≤ ev := by
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · nlinarith
    · nlinarith
  have hev' : ev ≤ 3 * ypow k 416 * c := by
    have : 3 * (ypow k 84 * ypow k 416) * c ≤ 3 * ypow k 416 * c := by
      have := mul_le_mul_of_nonneg_right h84 (show 0 ≤ 3 * ypow k 416 * c by positivity)
      nlinarith
    linarith
  have hc' : ypow k 416 * c ≤ ypow k 400 / 1000 * c := mul_le_mul_of_nonneg_right h416 hc
  have hc'' : ypow k 1245 * c ≤ ypow k 400 / 1000 * c := mul_le_mul_of_nonneg_right h1245 hc
  nlinarith

end CalComparable

section CalComparableMain

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (demandOf mkF5Data SmallEData recHeld recMatch
  recHeld_of recMatch_of RecutCtx RecutCtx.last RecutCtx.lastFacts recHeld_length_le
  le_demandOf_D le_demandOf_b lastTol_le)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {pr : OracleDenseF5Probe.RecutProbeRes k} {ex : FundedExits n K k} {D : SmallEData k}

lemma plainSlot_effVal (v : CakeValuation) (S : CakeSlot) :
    TK.wslotEffVal v [(plainSlot S : TK.WeightedSlot (Fin k))] = v.val S.toSet := by
  simp [TK.wslotEffVal, TK.wslotResidual, plainSlot]

lemma plainSlot_refundVal (v : CakeValuation) (S : CakeSlot) (l : Fin k) :
    TK.wslotRefundVal v [(plainSlot S : TK.WeightedSlot (Fin k))] l = 0 := by
  simp [TK.wslotRefundVal, plainSlot]

/-- **The account of the comparable calibrated exit.** If no demand is funded in comparable stock,
the account of `calIn` covers the working slot with `C_0` held, and every row's shortfall is at
most `N^{-400}` of its value of `C_0`. -/
theorem calIn_facts (hctx : ExitCtx C_w j₀ V inp blk r steps recut pr ex D) {u : Fin k}
    (hu : inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u) (hnf : ¬ Funded D.d D.cV u)
    (hcomp : r.v2.lay.S.kind = .comparable) :
    SlotCover inp.W_slot (calIn inp r (ex.dstOf pr) steps recut).acct.grants
      ((calIn inp r (ex.dstOf pr) steps recut).acct.E.map TK.WeightedSlot.slot) ∧
    inp.G.IsPerfectMatching (calIn inp r (ex.dstOf pr) steps recut).acct.M_acct ∧
    ∀ a, inp.G.rowShortfall ((calIn inp r (ex.dstOf pr) steps recut).acct.effScore V inp)
      (calIn inp r (ex.dstOf pr) steps recut).acct.M_acct a ≤
        ypow k 400 * inp.mval V a r.v2.lay.S.C0.toSet := by
  have hc := hctx.ctx
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hctx.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set dst := ex.dstOf pr with hdst
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  have hlay : layReserve r.v2.st dst = some r.v2.lay.S.C0 := by
    rw [OracleDenseCompCalExit.layReserve_ready hr dst, ite_eq_right (by rw [hcomp]; decide)]
  set E := OracleDenseHandOff.lastHeld t with hEdef
  set Hs := E.map TK.WeightedSlot.slot with hHsdef
  have hrecH : recHeld (steps dst) = E := recHeld_of ht
  have hrecM : recMatch inp.M₀ (steps dst) = OracleDenseHandOff.lastMatch t := recMatch_of ht
  set g₂ : Fin k → List CakeSlot := fun l => if l = depot₀ inp then Hs else [] with hg₂
  have hgr : (calIn inp r dst steps recut).acct.grants =
      fun l => intactGrants r.v2.st dst (recut dst) l ++ g₂ l := by
    funext l
    show placedL r.v2.lay dst l ++ (recut dst l ++ calXe inp (steps dst) l) = _
    unfold calXe
    rw [hrecH, ← hr.v2.placed_eq dst l]
    simp only [intactGrants, List.append_assoc, hg₂, hHsdef]
  have hEacct : (calIn inp r dst steps recut).acct.E = [plainSlot r.v2.lay.S.C0] := rfl
  have hMacct : (calIn inp r dst steps recut).acct.M_acct = OracleDenseHandOff.lastMatch t := by
    show recMatch inp.M₀ (steps dst) = _
    exact hrecM
  -- the cover
  have hcov1 : SetCover inp.W_slot.toSet (intactGrants r.v2.st dst (recut dst))
      (Hs ++ [r.v2.lay.S.C0]) := by
    have := SetCover.ofSlotCover hcovR
    rw [hlay] at this
    simpa using this
  have hpwH : Hs.Pairwise fun S T => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcov1.rest_pw).1
  have hcov2 := hcov1.refine (setCover_at Hs hpwH (depot₀ inp))
  have hcov : SlotCover inp.W_slot (calIn inp r dst steps recut).acct.grants
      ((calIn inp r dst steps recut).acct.E.map TK.WeightedSlot.slot) := by
    rw [hgr, hEacct]
    have e : ([plainSlot r.v2.lay.S.C0] : List (TK.WeightedSlot (Fin k))).map
        TK.WeightedSlot.slot = [] ++ [r.v2.lay.S.C0] := by simp [plainSlot]
    rw [e]
    exact hcov2.toSlotCover
  refine ⟨hcov, by rw [hMacct]; exact hMR, fun a => ?_⟩
  -- the scores move by at most the held chart
  have hdisj : ∀ l, Disjoint (TK.slotListSet (intactGrants r.v2.st dst (recut dst) l))
      (TK.slotListSet (g₂ l)) := by
    intro l
    refine (hcov1.grants_rest_disj l).mono_right ?_
    show TK.slotListSet (if l = depot₀ inp then Hs else []) ⊆ _
    rw [slotListSet_ite, TK.slotListSet_append]
    split_ifs
    · exact Set.subset_union_left
    · exact Set.empty_subset _
  have hpwE : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) =>
      Disjoint S.toSet T.toSet := hpwH
  have hclose : ∀ l, |effScoreOf V inp (intactGrants r.v2.st dst (recut dst)) E a l -
      (calIn inp r dst steps recut).acct.effScore V inp a l| ≤
        inp.mval V a (TK.wslotSet E) := by
    intro l
    have hs1 : (calIn inp r dst steps recut).acct.effScore V inp a l =
        inp.score V (fun l => intactGrants r.v2.st dst (recut dst) l ++ g₂ l) a l := by
      unfold EnclosedAccount.effScore
      rw [hEacct, plainSlot_refundVal, add_zero, hgr]
    rw [hs1, score_append a l (hdisj l)]
    unfold effScoreOf EnclosedLevelInput.score
    have hrf0 := held_refundVal_nonneg hheldR (V (inp.reader a)) l
    have hrf1 := held_refundVal_le hheldR hk (V (inp.reader a)) hpwE l
    have hg : inp.mval V a (TK.slotListSet (g₂ l)) =
        if l = depot₀ inp then inp.mval V a (TK.wslotSet E) else 0 := by
      show inp.mval V a (TK.slotListSet (if l = depot₀ inp then Hs else [])) = _
      rw [slotListSet_ite]
      split_ifs
      · rfl
      · simp [EnclosedLevelInput.mval]
    rw [hg]
    have hW0 := mval_nonneg (V := V) (inp := inp) a (TK.wslotSet E)
    have hrf1' : TK.wslotRefundVal (V (inp.reader a)) E l ≤ inp.mval V a (TK.wslotSet E) := hrf1
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hS := rowShortfall_le_row hMR a hclose
  rw [hMacct]
  -- the probe's shortfall bound
  have hpf := probeFacts_of hctx.probe
  have hsb := hpf.short_bound dst t ht a
  -- the share stage
  obtain ⟨hres, hsmall, hCeq, -, hU3all, hdem2⟩ := unfunded_facts hctx hu hnf
  obtain ⟨hk', hP, sR, sS, hd⟩ := hctx.data
  have hCC : D.C = some r.v2.lay.S.C0 := by rw [hCeq, hlay]
  have hopt : ∀ i, inp.mval V i (optSet D.C) = inp.mval V i r.v2.lay.S.C0.toSet := by
    intro i; rw [hCC]; simp [optSet, TK.slotListSet_singleton]
  have hdE : D.d.E = E := by rw [hd]; exact hrecH
  have hdem : ∀ i, D.d.demand i = demandOf r.v2 (pin pr.D_tr) (auxM r) i := by
    intro i; rw [hd]; rfl
  have hsmallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) E ≤ eStarC k * D.acct.effVal V inp i := by
    intro i; have := hctx.smallE i; rwa [hdE] at this
  have hU3 : D.acct.effVal V inp a ≤ 3 * inp.mval V a r.v2.lay.S.C0.toSet := by
    rw [← hopt a]; exact hU3all a
  -- the arithmetic
  have hτ : OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k ≤ 1 := by
    have h1 := lastTol_xi_le hinp hdense t
    have h2 := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha0 : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    have h3 : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
      div_le_self ha0 hk1
    have h4 : a_tol TK.A_trial k inp.j ≤ 1 := by nlinarith
    linarith
  have hev0 := held_effVal_nonneg hheldR hk (V (inp.reader a))
  have hb : r.v2.st.bErr a ≤ D.d.demand a := by
    rw [hdem a]; exact le_demandOf_b r.v2 (pin pr.D_tr) (auxM r) a
  have hD : pr.D_tr a ≤ D.d.demand a := by
    rw [hdem a]; exact le_demandOf_D r.v2 (pin pr.D_tr) (auxM r) a
  have hdemc : KtaxF k * D.d.demand a ≤ 2 * inp.mval V a r.v2.lay.S.C0.toSet := by
    rw [← hopt a]; exact hdem2 a
  have hh : ypow k 84 * inp.mval V a (TK.wslotSet E) ≤ TK.wslotEffVal (V (inp.reader a)) E :=
    held_effVal_ge hheldR (V (inp.reader a)) hpwE
  exact cal_short_arith hk (by linarith) hτ hev0 hb hD hdemc (hsmallE a) hU3 hh
    (mval_nonneg _ _)

end CalComparableMain

section CalSpec

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData recHeld recHeld_length_le)
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {pr : OracleDenseF5Probe.RecutProbeRes k} {ex : FundedExits n K k} {D : SmallEData k}

/-- **The input of the comparable calibrated exit is valid.** -/
theorem calIn_valid (hctx : ExitCtx C_w j₀ V inp blk r steps recut pr ex D) {u : Fin k}
    (hu : inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u) (hnf : ¬ Funded D.d D.cV u)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i) :
    (calIn inp r (ex.dstOf pr) steps recut).Valid' C_w j₀ V inp blk r := by
  have hc := hctx.ctx
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hctx.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set dst := ex.dstOf pr with hdst
  obtain ⟨hcov, hM, hshort⟩ := calIn_facts hctx hu hnf hcomp
  have hc0pos : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet := by
    intro a
    have h := OracleDenseFinePrelim.bVal_eq_r hinp hr.v2 a
    have hw := hinp.mval_pos a
    have hb := hbpos a
    rw [h] at hb
    exact (div_pos_iff_of_pos_right hw).mp hb
  have heff : ∀ a, (calIn inp r dst steps recut).acct.effVal V inp a =
      inp.mval V a r.v2.lay.S.C0.toSet := fun a => plainSlot_effVal _ _
  refine ⟨OracleDenseFinePrelim.recutCtx_of_audit hr hctx.children dst (hctx.core dst).1, ?_,
    ⟨hcov, ?_, ?_, ?_, ?_, subset_rfl, hM, ?_, fun a => ?_⟩, fun a => by rw [heff]; exact hc0pos a,
    ?_, by simp [calIn], rfl⟩
  · -- the held chart at the depot
    have hH := recHeld_length_le hc hctx.children.Elen dst
    have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
    have e : ∑ l, (calXe inp (steps dst) l).length = (recHeld (steps dst)).length := by
      unfold calXe
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    show ∑ l, (calXe inp (steps dst) l).length ≤ _
    rw [e]
    omega
  · intro e he l
    simp only [calIn, List.mem_singleton] at he
    rw [he]; simp [plainSlot]
  · intro e he
    simp only [calIn, List.mem_singleton] at he
    rw [he, floor_eq]
    have : TK.wslotResidual (plainSlot r.v2.lay.S.C0 : TK.WeightedSlot (Fin k)) = 1 := by
      simp [TK.wslotResidual, plainSlot]
    rw [this]
    exact ypow_le_one hk 84
  · intro e he
    simp only [calIn, List.mem_singleton] at he
    rw [he]; simp [plainSlot]
  · have : (calIn inp r dst steps recut).acct.refundTitles = ∅ := by
      unfold EnclosedAccount.refundTitles
      simp [calIn, plainSlot]
    rw [this]; simp
  · intro a b h1 h2
    exact absurd h1 h2
  · -- the shortfall fits the allowance
    have h1 := hshort a
    have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
    rw [ypow_def] at ha
    have h2 : ypow k 400 ≤ ypow k 22 := ypow_anti hk (by norm_num)
    have hc0 := (hc0pos a).le
    rw [heff]
    show inp.G.rowShortfall _ _ a ≤ _
    nlinarith
  · simp [calIn, TK.wslotSet, plainSlot, TK.slotListSet_singleton]

/-- **The calibrated exit when no demand is funded.** In equal stock, with a null reserve row, or
in fine stock whose calibration failed, this case cannot occur. In comparable stock with a
positive reserve in every row, the comparable calibrated exit returns an outcome with
`AuditPost` within `(5/64)` of the level budget. -/
theorem calTree_spec (hCw : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hreg : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal))
    (hsites : r.v2.lay.S.kind = .comparable → OracleDenseCompCalExit.SitesReady inp r.v2)
    (hctx : ExitCtx C_w j₀ V inp blk r steps recut pr ex D) {u : Fin k}
    (hu : inp.mval V u D.R.toSet ≤ D.d.Ktax * D.d.demand u) (hnf : ¬ Funded D.d D.cV u) :
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (calTree inp r (ex.dstOf pr) steps recut) := by
  have hc := hctx.ctx
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hctx.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  by_cases hv : r.v2.lay.S.kind = .equal ∨ (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
      CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)
  · exact (unfunded_vacuous hctx hu hnf hv).elim
  · push Not at hv
    obtain ⟨hne, hbpos, hnc⟩ := hv
    have hcomp : r.v2.lay.S.kind = .comparable := by
      rcases hreg with h | h | ⟨i, hi⟩ | h
      · exact absurd h hne
      · exact h
      · exact absurd (hbpos i) hi
      · exact absurd h hnc
    have hX := calIn_valid hctx hu hnf hcomp hbpos
    obtain ⟨-, -, hshort⟩ := calIn_facts hctx hu hnf hcomp
    have hE0 : ∀ e ∈ (calIn inp r (ex.dstOf pr) steps recut).acct.E, ∀ l, e.refund l = 0 := by
      intro e he l
      simp only [calIn, List.mem_singleton] at he
      rw [he]; rfl
    unfold calTree
    refine (OracleDenseCompCalExit.runComparableCalExit_spec hCw hinp hdense hB hcontig hr hX
      hcomp hbpos hroute hrootSparse (hsites hcomp) rfl hE0 (ypow_pos hk 400).le
      (OracleDenseCompCalExit.ypow400_ok hk) hshort).map fun o q ⟨hq, out, hout, hpost⟩ => ?_
    subst hout
    exact ⟨hq, hpost⟩

end CalSpec

section C3Sep

open LeanCubic.UpperBound.OracleDenseAuditF5

variable {k : ℕ}

/-- **The separation of Lemma C.3 at the top row.** Let the auxiliary exit be called on a row `u`
whose calibration demand the anchor funds exactly, `σ_u(R) ≤ K_tax |σ_u(Z) - c_u|`, with a small
held chart. If `u` and the attainer `w` of the calibration (`σ_w(Z) = c_w`) both give the reserve
a share below `2 N^{-1300}`, the anchor is most of `u`'s account, so `σ(Z) / U` separates `u` from
`w` by `N^{-1400}`. (When the witness of the failed calibration gives the reserve a share of at
least `N^{-1300}`, `OracleDenseCompCalExit.c3_sep` gives the separation instead.) -/
lemma c3_sep_top (hk : 1 ≤ k) {zu zw cu cw Uu Uw ρu evu : ℝ} (hUu : 0 < Uu) (hUw : 0 < Uw)
    (hU : Uu = evu + cu + ρu) (hev : evu ≤ eStarC k * Uu) (hcu0 : 0 ≤ cu)
    (hcu : cu ≤ 2 * ypow k 1300 * Uu) (hcw : cw ≤ 2 * ypow k 1300 * Uw)
    (hρ : ρu ≤ KtaxF k * |zu - cu|) (hzu0 : 0 ≤ zu) (hatt : zw = cw) :
    ypow k 1400 ≤ zu / Uu - zw / Uw := by
  have hp1245 := ypow_pos hk 1245
  have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp
  have he : eStarC k ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h1300 : ypow k 1300 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  -- the anchor is at least half of `u`'s account
  have hρu : Uu / 2 ≤ ρu := by nlinarith
  -- so the calibration demand of `u` is at least `N^{-1245} U_u / 2`
  have hd : ypow k 1245 * Uu / 2 ≤ |zu - cu| := by
    have h1 : ypow k 1245 * ρu ≤ |zu - cu| := by
      have := mul_le_mul_of_nonneg_left hρ hp1245.le
      have e : ypow k 1245 * (KtaxF k * |zu - cu|) = |zu - cu| := by
        rw [← mul_assoc, mul_comm (ypow k 1245), hK, one_mul]
      linarith
    nlinarith
  have hsmall : 2 * ypow k 1300 ≤ ypow k 1245 / 4 := by
    rw [show ypow k 1300 = ypow k 1245 * ypow k 55 from ypow_add' k (by norm_num)]
    have := (ypow_anti hk (by norm_num : 1 ≤ 55)).trans (ypow_one_le hk)
    nlinarith
  have hzu : ypow k 1245 * Uu / 2 ≤ zu := by
    rcases le_or_gt cu zu with h | h
    · rw [abs_of_nonneg (by linarith)] at hd
      linarith
    · rw [abs_of_neg (by linarith)] at hd
      nlinarith
  have hzuU : ypow k 1245 / 2 ≤ zu / Uu := by
    rw [le_div_iff₀ hUu]; linarith
  have hzwU : zw / Uw ≤ 2 * ypow k 1300 := by
    rw [hatt, div_le_iff₀ hUw]; linarith
  have h1400 : ypow k 1400 ≤ ypow k 1245 / 1000 := by
    rw [show ypow k 1400 = ypow k 1245 * ypow k 155 from ypow_add' k (by norm_num)]
    have := (ypow_anti hk (by norm_num : 1 ≤ 155)).trans (ypow_one_le hk)
    nlinarith
  linarith

end C3Sep

/-! ## Part 6: The dense level after a ready hand-off -/

section Level

open LeanCubic.UpperBound.OracleDenseLoop (runOneLayoutLoop)
open LeanCubic.UpperBound.OracleDenseMaster (pairSteps)
open LeanCubic.UpperBound.OracleDenseF1Complete (runDenseF1Core)
open Classical

variable {n K k : ℕ}

/-- The funded exits, chosen from the two layout records, the recut grants and the probe's
result. -/
abbrev ExitsOf (n K k : ℕ) :=
  (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
    OracleDenseF5Probe.RecutProbeRes k → FundedExits n K k

/-- **After the child loops**: the lifts, the recut and the restorations of the audit, then the
probe and Section F.5 on its demands. -/
noncomputable def afterLoops (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (ex : ExitsOf n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : Fin 2 → List (ChildStep n K k)) : RWTree n (EnclosedLevelOutcome k) :=
  (runDenseF1Core inp (OracleDenseCompCalExit.readyHandOff r 0
      fun _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)) blk steps).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr recut =>
        (OracleDenseF5Probe.runF5RecutProbe inp r.v2.st r.v2.ext
            (OracleDenseF5Recut.spareHost r.v2) steps recut).bind fun p =>
          match p with
          | .inl out => .pure out
          | .inr pr => runF5P inp r steps pr (ex steps recut pr) recut

/-- **A dense level after a ready hand-off of the preliminary stage**: the children of both
layouts, the audit, the probe and Section F.5 with its exits. -/
noncomputable def runEqualCompAfterPrelim {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (ex : ExitsOf n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runOneLayoutLoop (rec (refineBlk inp.G (r.v2.st.layout 0).child.reader blk)) inp
      (r.v2.st.layout 0).child).bind fun L₀ =>
    (runOneLayoutLoop (rec (refineBlk inp.G (r.v2.st.layout 1).child.reader blk)) inp
      (r.v2.st.layout 1).child).bind fun L₁ =>
      afterLoops inp r ex blk (pairSteps L₀ L₁)

/-- The query constant of the dense level after the preliminary stage. -/
noncomputable def C_w_eqc : ℝ := 10 ^ 11

lemma C_w_eqc_pos : 0 < C_w_eqc := by unfold C_w_eqc; norm_num

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The dense level after a ready hand-off, in all four regimes.** Let `r` be a ready hand-off
of the preliminary stage whose stock is equal, comparable (with the sites of Appendix E
recorded), fine with a row that values the reserve at `0`, or fine with a failed calibration, and
whose children keep the class-size invariant and `ActivePublicNotRetained`. Suppose the child
runner `rec` meets `MasterPost` at level `j + 1` and the funded exits are valid. Then
`runEqualCompAfterPrelim` asks at most `(32/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_eqc`, and returns an outcome with `AuditPost`. -/
theorem runEqualCompAfterPrelim_spec (hCw : C_w_eqc ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β] (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (OracleDenseMaster.MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hchild : ∀ a, ClassSizeInv K (r.v2.st.layout a).child ∧
      OracleEncBotFull.ActivePublicNotRetained K (r.v2.st.layout a).child)
    (hsites : r.v2.lay.S.kind = .comparable → OracleDenseCompCalExit.SitesReady inp r.v2)
    (hreg : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal))
    {ex : ExitsOf n K k}
    (hex : ∀ steps recut pr, (ex steps recut pr).Valid C_w j₀ V inp blk r steps recut pr) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runEqualCompAfterPrelim rec blk inp r ex) := by
  have hCw0 : 0 ≤ C_w := le_trans C_w_eqc_pos.le hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hC4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_eqc; norm_num) hCw
  have hCP : OracleDenseF5Probe.C_w_f5_probe ≤ C_w :=
    le_trans (by unfold OracleDenseF5Probe.C_w_f5_probe C_w_eqc; norm_num) hCw
  have hCR : 64 * OracleDenseF5Recut.C_w_f5_recut ≤ C_w :=
    le_trans (by unfold OracleDenseF5Recut.C_w_f5_recut C_w_eqc; norm_num) hCw
  have hCF : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold OracleDenseFinePrelim.C_w_fine_prelim C_w_eqc; norm_num) hCw
  have hB : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) := by
    rcases eq_or_lt_of_le hinp.j₀_le with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hpub h⟩
  -- the audit's stages fit `1/64` of the budget
  have hL := levelWorkBudget_nonneg hCw0 K inp.j
  have hcoreB : 45000 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have hA := budgetA_nonneg' K (inp.j - 1)
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hC : (64 * 45000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by
      have : (64 * 45000 : ℝ) ≤ C_w := le_trans (by unfold C_w_eqc; norm_num) hCw
      nlinarith
    have := mul_le_mul_of_nonneg_right hC hA
    nlinarith
  unfold runEqualCompAfterPrelim
  refine OracleDenseMasterV2.runChildLoops_spec hC4 rec hinp hdense blk hBb hrec hr.v2.st_valid
    (fun a => (hchild a).1) (fun a => (hchild a).2)
    (Q := fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) _ ?_
  intro L₀ L₁ m hm hch
  unfold afterLoops
  refine (OracleDenseCompCalExit.runDenseF1CoreV2_spec hCw0 hinp hdense hB hcontig hr 0 _
    hch).bind fun o m₁ ⟨hm₁, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast
    linarith
  · have hcore : ∀ a, RecutOK V r.v2.st blk a (pairSteps L₀ L₁ a) (recut a) ∧
        NoLift V inp (pairSteps L₀ L₁ a) ∧
        KeepFails V inp r.v2.st a (pairSteps L₀ L₁ a) (recut a) := ho
    have hph := probeHyp_ready hinp hdense hB hcontig hr hch hcore
    refine (OracleDenseF5Probe.runF5RecutProbe_spec hCP hph).bind
      fun p m₂ ⟨hm₂, hp⟩ => ?_
    rcases p with out | pr
    · refine .pure ⟨?_, hp⟩
      push_cast
      linarith
    · have hpr : pr.Valid V inp r.v2.st r.v2.ext (OracleDenseF5Recut.spareHost r.v2)
          (pairSteps L₀ L₁) recut := hp
      refine (runF5P_spec hCR hinp hdense hB hcontig hr hch hcore hpr (hex _ _ _)
        (fun D u hctx hu hnf => calTree_spec hCF hB hcontig hroute hrootSparse hreg hsites hctx
          hu hnf)).mono fun out m₃ ⟨hm₃, hpost⟩ => ⟨?_, hpost⟩
      push_cast
      linarith

end Level

end LeanCubic.UpperBound.OracleDenseEqualCompStep
