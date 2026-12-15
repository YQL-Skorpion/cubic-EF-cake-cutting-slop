import LeanCubic.UpperBound.OracleDenseFineNeutralPost
import LeanCubic.UpperBound.OracleDenseFineNeutralRest
import LeanCubic.UpperBound.OracleDenseFinePayExits
import LeanCubic.UpperBound.OracleDenseEqualCompComplete
import LeanCubic.UpperBound.OracleDenseMasterV3

/-!
# The neutral fine-stock step after the preliminary stage

`OracleDenseFinePrelim.runDenseFinePrelimR` hands a dense level a ready hand-off `r` within `30/64`
of the level budget. In the neutral regime of fine stock we want to finish the level from `r` with
an outcome that has the guarantee of the audit (`AuditPost`) within `33/64` of the level budget, so
that the whole level stays within `63/64`. This module builds this step (`runNeutralFineStep`) from
the stages of `OracleDenseFineNeutralPay`, `OracleDenseFinePayExits`, `OracleDenseFineNeutralPost`,
`OracleDenseFineNeutralRest` and `OracleDenseFineNeutralPass`, and proves its guarantee
(`runNeutralFineStep_spec`). Four guarantees of these stages are not built by any module yet, so
the step takes them as one hypothesis (`PassOpen`). The last section of this docstring says what
they are, and why two of them cannot be met with the interfaces as they stand.

## The protocol

1. *The packet stage* (`stepPackets`, `1/64`). Cut the packets on `C_0`, read them in every row,
   and test them strictly, as `OracleDenseFineNeutralPay.runDenseFineNeutralPay` does after its
   preliminary stage.
2. *A misvalued packet* goes to the complete miss hand-off of `OracleDenseFinePayExits`
   (`runMissHandOffComplete`, `19/64`), which needs no further input.
3. *Passed packets* go through the arm test of `OracleDenseFineNeutralComplete`, which asks no
   query, and then to the branch of passed packets (`passBranch`, `32/64`):
   * posting the packet thresholds into the children's tables
     (`OracleDenseFineNeutralPost.postStage`, `1/64`),
   * both layouts on the posted children (`OracleDenseMasterV2.runChildLoops`, `2/64`),
   * the posted audit and the probe, with a restoration `R` on the awarded holdings of `1/64` per
     layout (`OracleDenseFineNeutralPost.postAuditAndProbe`, `8/64`),
   * Section F.5 on the awarded holdings, with a funded exit `fx`
     (`OracleDenseFineNeutralRest.runMultiReserveF5`, `16/64`),
   * and the packet exit at the unfunded exit (`OracleDenseFineNeutralPass.unfundedExit`, `5/64`).
   The branch carries the posted extension from the posting stage to the probe, which reads it.

## What the module proves

* *The sites* (Part 1). For the neutral rule, the record of `OracleDenseMasterV3.RuleSiteFact` is
  the record of `OracleDenseFineNeutral.FineSiteFact` (`fineSite_of_rule`, `rule_of_fineSite`).
* *The packet stage* (Part 2) fits `1/64`, keeps the guarantees of
  `OracleDenseFineNeutralPay.PayOutcome.Valid`, and returns outcomes on the hand-off it started from
  (`stepPackets_spec`).
* *Twice the bank bound* (Part 2). The two regimes of Section F.5 that rule out a significant chart
  give the bank bound at twice its coefficient (`bank2_of_smallCrops`, `bank2_of_share`).
* *Section F.5 on the awarded holdings* (Part 3). `runMultiReserveF5_specP` is
  `OracleDenseFineNeutralRest.runMultiReserveF5_spec` for the hand-over in the form that the posted
  probe gives (`MultiF5HypP`): the failed restoration at twice the bank's coefficient, and no
  witnesses of the demands, which the stage never reads.
* *The bridge* (Part 4). The awarded holdings of `OracleDenseFineNeutralPost` and of
  `OracleDenseFineNeutralRest` give the same scores, and their reserves are the same list
  (`effScore_aw_eq`, `remSlots_eq`). So the guarantee of the posted audit and the probe
  (`PostedProbeData.Valid`) is the hand-over of Part 3 (`multiF5HypP_of_posted`).
* *The branch of passed packets* (Part 5) returns an outcome with the guarantee of the audit within
  `32/64` of the level budget (`passBranch_spec`).
* *The step* (Part 6) returns an outcome with the guarantee of the audit within `33/64` of the
  level budget for `C_w ≥ C_w_neutral_step` (`runNeutralFineStep_spec`, and
  `runNeutralFineStep_spec_site` with the sites in the form of `FineSiteFact`). The children's
  entrance matchings come from `ZeroMErrHyp.child_M`, and the charging facts from `hpub`, `hsp`.

## What remains open (`PassOpen`)

The step is callback-free except for the child recursion `rec`, the restoration `R` and the funded
exit `fx`. The following four guarantees enter as `hopen`, for every passed cut of packets.

* *The posted entrance* (`OracleDenseFineNeutralPost.PostedEntrance`). The posting stage and the
  probe run on the posted input `postInp`, and they ask for its validity, whose field
  `entrance_shortfall` the posted shift can break. No stage on these paths reads this field. Its
  only reader in the dependency closure of `OracleDenseF5Probe.runF5RecutProbe_spec`,
  `OracleDenseF5Recut.last_child_facts`, `OracleDenseF1Transfer.liftRecordDiscrepancy_or_tinyTail`
  and `OracleDenseFineNeutralPost.pState_valid` is `OracleDenseAuditG3.entrance_measured_sem`,
  reached through `OracleDenseG3F5Bridge.liftRecordDiscrepancy_spec`, which runs on the call
  itself. So weakening `ProbeHyp.inp_valid` and the posted validity of
  `OracleDenseFineNeutralPost.PostedExt.Valid` to the call's validity removes this hypothesis.
  This change lives in modules that this one may not modify, and copying the lemmas that pass the
  posted validity along (about a hundred, a few thousand lines) would duplicate most of
  `OracleDenseF5Probe`.
* *The restoration on the awarded holdings* (`OracleDenseFineNeutralPost.PostRestore.Valid`). When
  it returns nothing, it must give `KeepFails` of the posted input, whose bank bound has the
  coefficient `N^{-2000}` on the left: `N^{-2000} (v_i(E) + c_i) ≤ v_i^eff(E)`. This only says that
  `c_i ≤ N^{2000} v_i^eff(E)`, so the reserve can dwarf the held chart. On the awarded holdings a
  rival back exceeds its posted value by up to `e_back c_i = N^{-747} c_i`, and the untaken packets,
  which a settlement of the single slot `pk.rem` must park somewhere, are worth up to
  `k q c_i / 2` with `q = N^{-498}` (`OracleDenseFineNeutralRest.untakenNb_le`). A kept account may
  lose at most `(a_j / k) v_i^eff(E) ≤ N^{-20} v_i^eff(E)`. So once `c_i` exceeds
  `N^{480} v_i^eff(E)`, a kept outcome that passes its posted checks can fail them on the awarded
  holdings, and the restoration can neither keep it nor return nothing. Asking the probe for a
  failed restoration at a coefficient near `N^{-480}` does not help either. Section F.5 on the
  awarded holdings rules out a significant held chart only above `N^{-600}` of the account
  (`OracleDenseFineNeutralRest.sig_false`), and the unfunded exit needs this threshold
  (`OracleDenseFineNeutralPass.unfunded_const`). Settling the untaken packets as further reserve
  slots instead would add up to `k` pieces per slot to the grants, and no module bounds the
  fragmentation of such grants. This needs a change of design or of constants.
* *The funded exit* (`OracleDenseFineNeutralRest.FundedExit.Valid`): Lemma D.1 and
  Proposition 3.3.4 on the pool `[pk.rem, R]` of the awarded holdings, with the one-step extension
  of the anchor. `OracleDenseFinePayExits` builds these payments on the intact layouts, and its
  exits read the fragmentation of the intact layouts.
* *The fragmentation of the outcomes of Section F.5 on the awarded holdings*
  (`OracleDenseFineNeutralRest.NBFragOK`), the analogue of `OracleDenseF5Recut.f5FragOK_of` for
  holdings with the taken packets at their fronts, the flipped arms and the untaken packets at the
  depot.

## Where this departs from the prompt

* *The step takes `R` and `fx` as parameters, and its guarantee takes `hopen`*, for the reasons
  above. The prompt's restoration parks the reserve at the depot when `c_i` is tiny against
  `v^eff(E)`, but the bank bound of `KeepFails` gives the opposite inequality.
* *The hand-over of Section F.5 is `MultiF5HypP`*, not `MultiF5Hyp`. The posted probe gives the
  failed restoration at twice the bank's coefficient, since the reserve `remSlotsNb` is worth only
  at least half of `C_0`. Its witnesses are linked to their rows in `linkGraph`, which does not
  give `SameRetained`. Since `runMultiReserveF5_spec` never reads the witnesses, Part 3 re-proves it
  without them, with the two bank bounds of Part 2.
* *No `masterSites` exists.* `OracleDenseMasterV3` runs the preliminary stage with the rule
  `neutralSites` itself (`runDenseFinePrelimR_neutralSites`), so `RuleSiteFact neutralSites` is
  the form that it records, and `fineSite_of_rule` converts it.
-/

namespace LeanCubic.UpperBound.OracleDenseFineNeutralStep

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The sites of the neutral rule

`OracleDenseMasterV3` records the sites of a ready hand-off through the rule that chose them
(`RuleSiteFact`), and `OracleDenseFineNeutral` through the neutral rule itself (`FineSiteFact`). For
the neutral rule the two records say the same thing. -/

section Sites

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact ruleExt ruleExt_eq)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- On stock of the call's parameters, the extended neutral rule is the neutral core. -/
lemma ruleExt_neutral {hk : 1 ≤ k} {P : StockParams (Fin k) (Fin k)}
    (hP : P = OracleDenseC2Prelim.stockP inp hk) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    ruleExt neutralSites inp hk S sv fg zc = nsCore inp hk S sv fg zc := by
  subst hP
  rw [ruleExt_eq]
  rfl

/-- **The record of the neutral rule is the record of its sites.** -/
theorem fineSite_of_rule {r : FinePrelimReady n K k} (h : RuleSiteFact neutralSites inp r) :
    FineSiteFact inp (.ready r) := fun hk => by
  obtain ⟨hP, hs⟩ := h hk
  rw [hs]
  exact ruleExt_neutral hP _ _ _ _

/-- **And conversely**, once the stock has the call's parameters. -/
theorem rule_of_fineSite {r : FinePrelimReady n K k}
    (hP : ∀ hk : 1 ≤ k, r.v2.P = OracleDenseC2Prelim.stockP inp hk)
    (h : FineSiteFact inp (.ready r)) : RuleSiteFact neutralSites inp r := fun hk =>
  ⟨hP hk, by rw [ruleExt_neutral (hP hk)]; exact h hk⟩

end Sites

/-! ## Part 2: The packet stage on a ready hand-off

We cut the packets on `C_0` and run the strict test of `OracleDenseFineNeutralPay` on their readings
(`stepPackets`). This is the packet stage of `OracleDenseFineNeutralPay.runDenseFineNeutralPay`
without the preliminary stage, so it fits `1/64` of the level budget. Every outcome carries the
ready hand-off it started from (`leaves_stepPackets`), so the hypotheses on the hand-off apply to
it. -/

section Packets

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

/-- **The packet stage on a ready hand-off**: cut and read the packets, and test them strictly. -/
noncomputable def stepPackets (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (PayOutcome n K k) :=
  (runPackets inp r).map strictPost

/-- The outcomes of the packet stage on `r`: a verified outcome, passed packets on `r`, or a
misvalued packet on `r`. -/
def PktShape (r : FinePrelimReady n K k) : PayOutcome n K k → Prop
  | .done _ => True
  | .packets r' _ => r' = r
  | .miss r' _ _ _ => r' = r
  | .other _ => False

/-- The outcomes of the packet cut on `r`. -/
def NShape (r : FinePrelimReady n K k) : NeutralOutcome n K k → Prop
  | .done _ => True
  | .packets r' _ => r' = r
  | .whole r' _ => r' = r
  | .other _ => False

lemma leaves_stepPackets (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    Leaves (PktShape r) (stepPackets inp r) := by
  classical
  unfold stepPackets runPackets
  refine Leaves.map (P := NShape r) ((Leaves.triv _).bind fun pcs _ =>
    (Leaves.triv _).map fun vals _ => ?_) fun o ho => ?_
  · split_ifs
    · trivial
    · rfl
    · rfl
  · cases o with
    | done out => trivial
    | packets r' pk =>
        simp only [strictPost]
        split_ifs
        · exact ho
        · exact ho
    | whole r' f => exact ho
    | other r' => exact ho.elim

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The packet stage fits `1/64` of the level budget**, and every outcome keeps the guarantees of
`OracleDenseFineNeutralPay.PayOutcome.Valid` and its shape. -/
theorem stepPackets_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      o.Valid C_w j₀ V inp blk ∧ PktShape r o) (stepPackets inp r) := by
  have hcost := pk_cost_le hCw hinp hdense hr hreg.1
  have hs : SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      o.Valid C_w j₀ V inp blk) (stepPackets inp r) := by
    unfold stepPackets
    refine (runPackets_spec (C_w := C_w) hinp hr hsite hreg blk).map
      fun o q ⟨hq, hv⟩ => ⟨?_, strictPost_valid hinp hv⟩
    have : (q : ℝ) ≤ ((r.v2.lay.S.numForeground + k * r.v2.lay.S.numForeground : ℕ) : ℝ) := by
      exact_mod_cast hq
    linarith
  exact (OracleDenseFinePrelim.specDep_and_leaves hs (leaves_stepPackets inp r)).mono
    fun o q ⟨⟨hq, hv⟩, hsh⟩ => ⟨hq, hv, hsh⟩

end Packets

/-! ## Part 2: Twice the bank bound

The posted probe states the failed restoration with the reserve `C_0`, while Section F.5 on the
awarded holdings tests the bank with the reserve `remSlots_nb`, which is worth at least half of
`C_0`. So the hand-over of Part 3 asks for the bank bound at twice its coefficient. The two
regimes of Section F.5 that rule out a significant chart give this bound with room to spare, as
the following two variants of `OracleDenseG3Restore.bank_of_smallCrops` and
`OracleDenseSmallEPay.bank_of_share` show. -/

section Bank2

open LeanCubic.UpperBound.OracleDenseAuditF5

variable {k : ℕ}

/-- **Twice the bank bound after small crops** (`OracleDenseG3Restore.bank_of_smallCrops`). -/
lemma bank2_of_smallCrops (hk : 1 ≤ k) {Ev c D Δ U : ℝ} (hU0 : 0 ≤ U) (hD : 0 ≤ D)
    (hcD : c ≤ 2 * D) (hDΔ : D * Δ ≤ 2 * dStar k * U) (hΔ : θf k / 2 ≤ Δ)
    (hEU : ypow k 84 * Ev ≤ U) :
    2 * ypow k 2000 * (Ev + c) ≤ U := by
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

/-- **Twice the bank bound of a held chart after small crops**
(`OracleDenseG3F5Bridge.bank_smallCrops`). -/
theorem bank2_smallCrops {E : List (TK.WeightedSlot (Fin k))} {K j : ℕ} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {c D Δ : ℝ} (hD : 0 ≤ D) (hcD : c ≤ 2 * D)
    (hDΔ : D * Δ ≤ 2 * dStar k * TK.wslotEffVal v E) (hΔ : θf k / 2 ≤ Δ) :
    2 * ypow k 2000 * (v.val (TK.wslotSet E) + c) ≤ TK.wslotEffVal v E :=
  bank2_of_smallCrops hk (OracleDenseG3Restore.held_effVal_nonneg h hk v) hD hcD hDΔ hΔ
    (OracleDenseG3F5Bridge.held_effVal_ge h v hpw)

/-- `2 N^{-2000} (N^{84} + 2 N^{996}) ≤ 1` (`OracleDenseSmallEPay.bank_coef`). -/
lemma bank2_coef (hk : 1 ≤ k) :
    2 * ypow k 2000 * ((ypow k 84)⁻¹ + 2 * (ypow k 996)⁻¹) ≤ 1 := by
  have h84 := ypow_pos hk 84
  have h996 := ypow_pos hk 996
  have e1 : ypow k 2000 = ypow k 84 * ypow k 1916 := ypow_add' k (by norm_num)
  have e2 : ypow k 2000 = ypow k 996 * ypow k 1004 := ypow_add' k (by norm_num)
  have h1 : ypow k 2000 * (ypow k 84)⁻¹ = ypow k 1916 := by
    rw [e1]; field_simp
  have h2 : ypow k 2000 * (ypow k 996)⁻¹ = ypow k 1004 := by
    rw [e2]; field_simp
  have h3 : ypow k 1916 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h4 : ypow k 1004 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  rw [show 2 * ypow k 2000 * ((ypow k 84)⁻¹ + 2 * (ypow k 996)⁻¹) =
    2 * (ypow k 2000 * (ypow k 84)⁻¹) + 4 * (ypow k 2000 * (ypow k 996)⁻¹) by ring, h1, h2]
  linarith

/-- **Twice the bank bound of a significant chart** (`OracleDenseSmallEPay.bank_of_share`). -/
lemma bank2_of_share (hk : 1 ≤ k) {e ev P c R : ℝ} (he : ypow k 996 ≤ e) (hev : 0 ≤ ev)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hP : ypow k 84 * P ≤ ev) (hsh : e * (ev + c + R) ≤ 2 * ev) :
    2 * ypow k 2000 * (P + c) ≤ ev := by
  have h84 := ypow_pos hk 84
  have h996 := ypow_pos hk 996
  have he0 : 0 < e := lt_of_lt_of_le h996 he
  have hP' : P ≤ (ypow k 84)⁻¹ * ev := by
    rw [inv_mul_eq_div, le_div_iff₀ h84]; linarith
  have hc' : c ≤ 2 * (ypow k 996)⁻¹ * ev := by
    have h1 : e * c ≤ 2 * ev := by nlinarith [mul_nonneg he0.le hev, mul_nonneg he0.le hR]
    have h2 : ypow k 996 * c ≤ 2 * ev := le_trans (mul_le_mul_of_nonneg_right he hc) h1
    have : c ≤ 2 * ev / ypow k 996 := by rw [le_div_iff₀ h996]; linarith
    rw [show 2 * (ypow k 996)⁻¹ * ev = 2 * ev / ypow k 996 by ring]; exact this
  have hcoef := bank2_coef hk
  have h2000 : 0 ≤ 2 * ypow k 2000 := by have := ypow_pos hk 2000; positivity
  calc 2 * ypow k 2000 * (P + c) ≤ 2 * ypow k 2000 * ((ypow k 84)⁻¹ * ev + 2 * (ypow k 996)⁻¹ * ev) :=
        mul_le_mul_of_nonneg_left (by linarith) h2000
    _ = 2 * ypow k 2000 * ((ypow k 84)⁻¹ + 2 * (ypow k 996)⁻¹) * ev := by ring
    _ ≤ 1 * ev := mul_le_mul_of_nonneg_right hcoef hev
    _ = ev := one_mul ev

end Bank2

/-! ## Part 3: Section F.5 on the awarded holdings, with the hand-over of the posted probe

`OracleDenseFineNeutralRest.runMultiReserveF5_specP` asks for its hand-over in the form
`MultiF5Hyp`, and the posted audit and the probe give two of its fields in a slightly different
form. The failed restoration has the bank bound at twice its coefficient, and the witnesses of the
demands are linked to their rows rather than in one retained component. The stage never reads
the witnesses, and its two uses of the failed restoration, small crops and a significant held
chart, give the bank bound at twice its coefficient (Part 2). So we state the hand-over as
`MultiF5HypP` and run the proofs of `OracleDenseFineNeutralRest` on it, with the two bank bounds of
Part 2 in `smallCrops_falseP` and `sig_falseP`. The stage itself and its exits are those of
`OracleDenseFineNeutralRest`. -/

section HypP

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI tO wI wO AIdx)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  homeB)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (srcRestOf SwapHyp swap_cover swap_shortfall_le
  cover_perm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (ChildrenOK RecutOK NoLift)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)

variable {n K k : ℕ}
/-- **What the posted audit and the probe hand to Section F.5 on the awarded holdings**, in the
form that `OracleDenseFineNeutralPost.PostedProbeData.Valid` gives. This is
`OracleDenseFineNeutralRest.MultiF5Hyp` with two changes.
* The failed restoration has the bank bound at twice the bank's coefficient (`keepFails`), since
  the probe's bank bound is stated with the reserve `C_0` and the reserve `remSlots_nb` is worth
  at least half of `C_0`.
* There are no witnesses of the transfer demands. The stage never reads them, and the probe's
  witnesses are linked to their rows (`linkGraph`), not in one retained component. -/
structure MultiF5HypP (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ) : Prop where
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  pass : (PayOutcome.packets r pk).Valid C_w j₀ V inp blk
  same : SamePhys r.v2 st
  st_valid : st.Valid j₀ V inp
  bErr_eq : ∀ i, st.bErr i =
    (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  children : ChildrenOK C_w j₀ V inp blk st steps
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a) ∧ NoLift V inp (steps a)
  last : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  cover : ∀ a, C0CoverP C_w j₀ V inp blk r
    (layX inp a (recut a) (parkE inp (fun _ => []) (recHeld (steps a))))
  D_nonneg : ∀ i, 0 ≤ D_tr i
  D_fit : ∀ i, KtaxF k * D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  probe : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
      TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i
  awarded : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut a) (lastHeld t))
      (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i + 2 * (k * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a)
  keepFails : ∀ a t, (steps a).getLast? = some t →
    (∀ i, 2 * ypow k 2000 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remNB inp hk r pk steps a)) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}

lemma MultiF5HypP.ready (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) :
    r.Valid j₀ V inp := H.pass.1

lemma MultiF5HypP.site (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) :
    FineSiteFact inp (.ready r) := H.pass.2.1

lemma MultiF5HypP.regime (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) :
    RegimeR inp r := H.pass.2.2.1

lemma MultiF5HypP.pk_valid (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) :
    pk.Valid V inp r := H.pass.2.2.2.1

lemma MultiF5HypP.bErr_nonneg (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (i : Fin k) : 0 ≤ st.bErr i := by
  rw [H.bErr_eq i]
  have h1 := (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b_nonneg
  have h2 := (OracleDenseF5Recut.v2_sv_pos H.inp_valid H.ready.v2 i).le
  exact mul_nonneg h1 h2

lemma MultiF5HypP.dem_nonneg (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (i : Fin k) : 0 ≤ demNB st D_tr i := (H.D_nonneg i).trans (le_max_right _ _)

lemma MultiF5HypP.dem_fit (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (i : Fin k) :
    KtaxF k * demNB st D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  unfold demNB
  rw [mul_max_of_nonneg _ _ hKpos.le]
  exact max_le (H.same.bErr_fit' H.ready.v2 i) (H.D_fit i)

/-- The facts of the last child of layout `a`: the covers of the awarded holdings and of the
holdings of Section F.5, the held chart and the matching. -/
lemma MultiF5HypP.lastFacts (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (a : Fin 2) : ∃ t, (steps a).getLast? = some t ∧
      SlotCover inp.W_slot (awNB inp hk r pk steps recut a)
        ((recHeld (steps a)).map TK.WeightedSlot.slot ++ remNB inp hk r pk steps a) ∧
      SlotCover inp.W_slot (holdNB inp hk r pk steps recut a)
        ((recHeld (steps a)).map TK.WeightedSlot.slot ++ [pk.rem]) ∧
      HeldOK K inp.j (recHeld (steps a)) ∧ inp.G.IsPerfectMatching (recMatch inp.M₀ (steps a)) ∧
      recHeld (steps a) = lastHeld t ∧ recMatch inp.M₀ (steps a) = lastMatch t := by
  obtain ⟨t, ht, hheld, hM⟩ := H.last a
  have hE : recHeld (steps a) = lastHeld t := recHeld_of ht
  have hMt : recMatch inp.M₀ (steps a) = lastMatch t := recMatch_of ht
  have hc := awCoverNB H.ready H.pk_valid.toValid hk (calPieces_of_cover (H.cover a))
    (recMatch inp.M₀ (steps a))
  exact ⟨t, ht, hc, holdF5_cover hk hc, by rw [hE]; exact hheld, by rw [hMt]; exact hM, hE, hMt⟩

/-- The packet error of layout `a`: the untaken packets at the depot and the posted packet error
`2 k e_back` of the reserve, at most `k q + 4 k e_back` of the remainder. -/
lemma pkt_leP (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) (a : Fin 2)
    (i : Fin k) :
    2 * ((k : ℝ) * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a) +
        listVal (V (inp.reader i)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps a))) ≤
      ((k : ℝ) * OracleDenseC2Prelim.qS k + 4 * ((k : ℝ) * eBack k)) *
        inp.mval V i (optSet (some pk.rem)) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  rw [optSet_some]
  obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk i
  have h1 := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps a))).2.2.2 i).2.2
  have h2 := untakenNb_le hinp hr hreg hpk hk (recMatch inp.M₀ (steps a)) i
  have he := mul_nonneg (Nat.cast_nonneg k) (eBack_nonneg hk)
  have hq := (OracleDenseC2Prelim.yp_pos hk 498).le
  have hkq : 0 ≤ (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) := by
    unfold OracleDenseC2Prelim.qS; positivity
  have h3 : 2 * ((k : ℝ) * eBack k) * listVal (V (inp.reader i)) (remNB inp hk r pk steps a) ≤
      2 * ((k : ℝ) * eBack k) * cR r i := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * cR r i ≤
      (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) * (2 * inp.mval V i pk.rem.toSet) :=
    mul_le_mul_of_nonneg_left hcb hkq
  have h5 : 2 * ((k : ℝ) * eBack k) * cR r i ≤
      2 * ((k : ℝ) * eBack k) * (2 * inp.mval V i pk.rem.toSet) :=
    mul_le_mul_of_nonneg_left hcb (by linarith)
  have e : ((k : ℝ) * OracleDenseC2Prelim.qS k + 4 * ((k : ℝ) * eBack k)) *
      inp.mval V i pk.rem.toSet = (k : ℝ) * (OracleDenseC2Prelim.qS k / 2) *
        (2 * inp.mval V i pk.rem.toSet) + 2 * ((k : ℝ) * eBack k) *
          (2 * inp.mval V i pk.rem.toSet) := by ring
  rw [e]
  linarith

/-- **The data of Part 2 meet the hypotheses of `OracleDenseAuditF5`**, once the recorded effective
values of the held charts are exact. -/
theorem mkF5NB_hypP (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI dst)))
      (shellByPos inp r.v2.st dst))
    {sR sS : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev))) :
    F5Hyp V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)) := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨t, ht, -, hcovR, hheldR, hMR, hEt, hMt⟩ := H.lastFacts dst
  obtain ⟨u, hu, -, hcovS, hheldS, hMS, hEu, hMu⟩ := H.lastFacts dst.rev
  set dem := demNB st D_tr with hdem_def
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS dem with hd_def
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  obtain ⟨hKt, -⟩ := OracleDenseF5Recut.tax_facts hinp
  have hq := pkt_coef hinp hk
  have hθ1 := θf_le_one hk
  have hFW : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    fun a => mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  have hremv : ∀ i, inp.mval V i (optSet (some pk.rem)) ≤ cR r i := by
    intro i
    rw [optSet_some, cR_eq hinp hr i]
    exact (V (inp.reader i)).val_mono (rem_sub_C0 hpk.toValid)
  have hcb : ∀ i, cR r i ≤ 2 * inp.mval V i (optSet (some pk.rem)) := by
    intro i
    rw [optSet_some]
    exact (rem_facts hinp hr hreg hpk i).2.1
  -- the retained grants reorder the holdings of Section F.5
  have hperm := retGrantsNB_perm (steps := steps) (recut := recut) (pk := pk) hinp hr dst hP
    sR sS dem
  have hsc : effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E =
      effScoreOf V inp (holdNB inp hk r pk steps recut dst) (lastHeld t) := by
    have : d.E = lastHeld t := hEt
    rw [this]
    exact OracleDenseF5Recut.effScoreOf_congr
      (fun l => (OracleDenseAuditG3.slotListSet_perm (hperm l)).symm) _
  -- the swaps of the source layout
  obtain ⟨hs0, hεA, hεT⟩ := OracleDenseF5Recut.v2_swapHyp hinp hr.v2 dst.rev (recut dst.rev)
  rw [Fin.rev_rev] at hs0 hεT
  obtain ⟨hmA, hmT, hmB₀, hmB₁⟩ := holdNB_swap_mem (pk := pk) (steps := steps) (recut := recut)
    (hk := hk) hr dst.rev
  rw [Fin.rev_rev] at hmT
  have hs : SwapHyp r.v2.st.anchorHost (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0)
      (homeB r.v2 1) (depot₀ inp) (holdNB inp hk r pk steps recut dst.rev) :=
    ⟨hmA, hmT, hmB₀, hmB₁, hs0.A_ne_T, hs0.A_ne_B₀, hs0.A_ne_B₁, hs0.T_ne_B₀, hs0.T_ne_B₁,
      hs0.B₀_ne_B₁, hs0.A_ne, hs0.T_ne⟩
  have hsrcG : ∀ lR lQ, d.srcGrants lR lQ = OracleDenseG3F5Bridge.srcGrantsOf r.v2.st.anchorHost
      (atom r.v2.lay.S (.sp (tI dst))) (homeB r.v2 0) (homeB r.v2 1) (depot₀ inp)
      (holdNB inp hk r pk steps recut dst.rev) lR lQ := fun lR lQ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKpos, H.dem_nonneg, ?_, ?_,
    ?_, fun a => OracleDenseFineNeutralPay.cR_nonneg' hinp hr a⟩
  · -- cover
    have h := cover_perm (OracleDenseAuditG3.SetCover.ofSlotCover hcovR) hperm
    exact h.toSlotCover
  · -- the anchor host is off the shell
    obtain ⟨-, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr.v2
    show Disjoint r.v2.st.anchorHost.toSet (atom r.v2.lay.S (.sp (tI dst))).toSet
    rw [hr.v2.anchor]
    exact hdisj 6 (tI dst) (fun h => OracleDenseF5Recut.tI_ne_six dst h.symm)
  · exact hheldR
  · exact hsR
  · exact hMR
  · -- the retained shortfall
    intro a
    rw [hsc]
    show inp.G.rowShortfall _ (recMatch inp.M₀ (steps dst)) a ≤
      a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) +
        inp.mval V a (optSet (some pk.rem)) + KtaxF k * dem a)
    have hsh : inp.G.rowShortfall (effScoreOf V inp (holdNB inp hk r pk steps recut dst) (lastHeld t))
        (recMatch inp.M₀ (steps dst)) a ≤
        inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut dst) (lastHeld t))
          (recMatch inp.M₀ (steps dst)) a +
        listVal (V (inp.reader a)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps dst))) :=
      short_holdF5 (V := V) hk hcovR hMR (lastHeld t) a
    rw [hMt] at hsh ⊢
    have h1 := H.awarded dst t ht a
    have h2 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense t
    have hev := OracleDenseG3Restore.held_effVal_nonneg hheldR hk (V (inp.reader a))
    rw [hEt] at hev ⊢
    have hc' : 0 ≤ inp.mval V a (optSet (some pk.rem)) := mval_nonneg a _
    have hp := pkt_leP H dst a
    rw [hMt] at hp
    have := OracleDenseF5ProbeBridge.short_ret_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) hα h2 hev hc' (le_max_left _ _) (le_max_right _ _) (H.dem_nonneg a) hp hq
      (θf_pos hk).le hθ1 hKt
    linarith
  · intro a; exact hcb a
  · -- the source cover
    intro lR lQ
    rw [hsrcG]
    exact swap_cover hcovS hs lR lQ
  · exact hheldS
  · exact hsS
  · exact hMS
  · -- the source shortfall, with the swaps of the hosts
    intro lR lQ a
    show inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) (recHeld (steps dst.rev)))
        (recMatch inp.M₀ (steps dst.rev)) a ≤ a_tol TK.A_trial k inp.j / k *
      (TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) + θf k / 2 *
        (inp.mval V a (optSet (some pk.rem)) + KtaxF k * dem a))
    rw [hsrcG]
    have hsw := swap_shortfall_le hcovS hs hMS (recHeld (steps dst.rev))
      (fun i => 5 * r.v2.P.e0 r.v2.lay.S.kind * inp.mval V i r.v2.lay.S.C0.toSet)
      hεA hεT lR lQ a
    have hsh : inp.G.rowShortfall (effScoreOf V inp (holdNB inp hk r pk steps recut dst.rev)
        (recHeld (steps dst.rev))) (recMatch inp.M₀ (steps dst.rev)) a ≤
        inp.G.rowShortfall (effScoreOf V inp (awNB inp hk r pk steps recut dst.rev)
          (recHeld (steps dst.rev))) (recMatch inp.M₀ (steps dst.rev)) a +
        listVal (V (inp.reader a)) (untakenNb inp hk r pk (recMatch inp.M₀ (steps dst.rev))) :=
      short_holdF5 (V := V) hk hcovS hMS (recHeld (steps dst.rev)) a
    have h1 := H.awarded dst.rev u hu a
    rw [← hEu, ← hMu] at h1
    have h2 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense u
    have hev := OracleDenseG3Restore.held_effVal_nonneg hheldS hk (V (inp.reader a))
    have hc' : 0 ≤ inp.mval V a (optSet (some pk.rem)) := mval_nonneg a _
    have hp := pkt_leP H dst.rev a
    have hbase := OracleDenseF5ProbeBridge.short_src_arith4 (b := st.bErr a) (D := D_tr a)
      (dem := dem a) (τ := lastTol K k inp.j u + xiTol k) hα h2 hev hc' (le_max_left _ _)
      (le_max_right _ _) (H.dem_nonneg a) hp hq (θf_pos hk).le hKt
    have hcR0 : 0 ≤ inp.mval V a r.v2.lay.S.C0.toSet := mval_nonneg a _
    have hcRe : cR r a = inp.mval V a r.v2.lay.S.C0.toSet := cR_eq hinp hr a
    have hsw' := swap_coef hinp hr hk (hcb a) (OracleDenseFineNeutralPay.cR_nonneg' hinp hr a)
    rw [hcRe] at hsw'
    have hθ0 : 0 ≤ θf k := (θf_pos hk).le
    have hKd : 0 ≤ KtaxF k * dem a := mul_nonneg hKpos.le (H.dem_nonneg a)
    have h3 : a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) ≤
        a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) +
          a_tol TK.A_trial k inp.j / k * (θf k / 4 * (KtaxF k * dem a)) := by
      have := mul_nonneg hα (mul_nonneg (by linarith : 0 ≤ θf k / 4) hKd)
      linarith
    nlinarith
  · intro a; exact hremv a
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := H.dem_fit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := H.dem_fit a
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr.v2 a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      have := hFW a
      nlinarith
    exact h.trans (this.trans hA)
  · intro l
    have := hr.v2.shell_ref hinp dst (shellTitle (depot₀ inp) l)
    rw [← AF5_Fm_eq] at this
    exact this


end HypP

section RunnerP

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  SignedRecutWit F5DoneShape F5Extra)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore readRestore_spec obsEV obsEV_eq
  restoreReadCost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)
open LeanCubic.UpperBound.OracleDenseF5Probe (xiTol)

variable {n K k : ℕ}
variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
  {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {D_tr : Fin k → ℝ}
/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_falseP (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr))
      (.smallCrops acct held crops)) : False := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu, -, hcovS, hheldS, -, hEu, -⟩ := H.lastFacts dst.rev
  have hpw : ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hcovS.rest_pw).1
  have hθ := θf_pos hk
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by linarith) hΔ
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  rw [hEu] at hpw hheldS
  refine H.keepFails dst.rev u hu (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    have hci' : inp.mval V i pk.rem.toSet * Δ ≤ 2 * dStar k *
        TK.wslotEffVal (V (inp.reader i)) (lastHeld u) := by
      have : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
      rw [this] at hci
      have e : inp.mval V i (optSet (some pk.rem)) = inp.mval V i pk.rem.toSet := by
        rw [optSet_some]
      have : inp.mval V i (optSet (mkF5NB inp hk r pk dst steps recut hP sR sS
          (demNB st D_tr)).srcC) = inp.mval V i pk.rem.toSet := e
      rw [this] at hci
      linarith
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst.rev))).2.2.2 i)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk i
    have hcb' : cR r i ≤ 2 * (V (inp.reader i)).val pk.rem.toSet := hcb
    have hle : listVal (V (inp.reader i)) (remNB inp hk r pk steps dst.rev) ≤
        2 * (V (inp.reader i)).val pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    exact bank2_smallCrops hheldS hk (V (inp.reader i)) hpw
      ((V (inp.reader i)).val_nonneg _) hle hci' hΔ
  · have := (hf i).1
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
    rwa [e] at this
  · obtain ⟨hspos, -, hdi⟩ := hf i
    have e : (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr)).srcE = lastHeld u := hEu
    rw [e] at hspos hdi
    have hdem0 := H.dem_nonneg i
    have hds := OracleDenseF5Recut.dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have := OracleDenseF5Recut.small_arith (p := 0) (q := 0) (c := 0) hspos.le hKpos
      (le_max_left (st.bErr i) (D_tr i)) (le_max_right (st.bErr i) (D_tr i)) (by simp) le_rfl
      (by have := ypow_pos hk 166; nlinarith) hds (by simpa using dem_coef hk)
    linarith

/-- **A significant held chart after close shares cannot follow failed restorations.** -/
theorem sig_falseP (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {hP} {sR sS : Fin k → ℝ} {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr))
      (.sharesClose acct held C R))
    (hsig : ∃ i, ypow k 600 * acct.effVal V inp i < sR i) : False := by
  have hinp := H.inp_valid
  have hr := H.ready
  have hreg := H.regime
  have hpk := H.pk_valid
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr) with hd
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht, -, hcovR, hheldR, -, hEt, -⟩ := H.lastFacts dst
  have hpw : ((recHeld (steps dst)).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := (List.pairwise_append.mp hcovR.rest_pw).1
  have hKpos : 0 < KtaxF k := KtaxF_pos hk
  have hp600 := ypow_pos hk 600
  set ev : Fin k → ℝ := fun a => TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) with hev
  set U : Fin k → ℝ := fun a => acct.effVal V inp a with hU_def
  have hUeq : ∀ a, U a = ev a + inp.mval V a pk.rem.toSet + inp.mval V a (d.anchor xR).toSet := by
    intro a
    show acct.effVal V inp a = _
    rw [hacct, d.effVal_retAcct G' xR 0 0 0 a]
    rw [show optSet d.C = pk.rem.toSet from optSet_some pk.rem]
    rfl
  have hev0 : ∀ a, 0 ≤ ev a := fun a => OracleDenseG3Restore.held_effVal_nonneg hheldR hk _
  have hheldv : ∀ a, TK.wslotEffVal (V (inp.reader a)) held = ev a := by
    intro a; rw [hheld, effVal_zeroStat]; rfl
  obtain ⟨i, hi⟩ := hsig
  rw [hsR i] at hi
  have hUi := hpos i
  have hgap : gGap k ≤ ypow k 600 / 2 := by
    unfold gGap
    have e : ypow k 19000 = ypow k 600 * ypow k 18400 := ypow_add' k (by norm_num)
    have h1 : ypow k 18400 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    rw [e]; nlinarith
  have hshr : ∀ a, ypow k 600 * U a ≤ 2 * ev a := by
    intro a
    have hUa := hpos a
    have h1 := (hshare a i).1
    rw [hheldv, hheldv] at h1
    have hi' : ypow k 600 < ev i / U i := by rw [lt_div_iff₀ hUi]; exact hi
    have h2 : ev i / U i - ev a / U a < gGap k := by
      have := (abs_lt.mp h1).1; linarith
    have h3 : ypow k 600 / 2 ≤ ev a / U a := by linarith
    rw [le_div_iff₀ hUa] at h3
    show ypow k 600 * acct.effVal V inp a ≤ 2 * ev a
    linarith
  have hevpos : ∀ a, 0 < ev a := by
    intro a
    have := hshr a
    have := mul_pos hp600 (hpos a)
    linarith
  rw [hEt] at hpw hheldR
  refine H.keepFails dst t ht (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · -- the bank bound, with half the significance
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ (recHeld (steps dst)) = _; rw [hEt]
    have hP84 := OracleDenseG3F5Bridge.held_effVal_ge hheldR (V (inp.reader a)) hpw
    rw [← hevE] at hP84
    have h996 : ypow k 996 ≤ ypow k 600 / 2 := by
      have e : ypow k 996 = ypow k 600 * ypow k 396 := ypow_add' k (by norm_num)
      have h1 : ypow k 396 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    have hsh := hshr a
    rw [hUeq] at hsh
    have hm0 : 0 ≤ 2 * inp.mval V a pk.rem.toSet := mul_nonneg (by norm_num) (mval_nonneg a _)
    have hsh2 : ypow k 600 / 2 * (ev a + 2 * inp.mval V a pk.rem.toSet +
        inp.mval V a (d.anchor xR).toSet) ≤ 2 * ev a := by
      nlinarith [mul_nonneg hp600.le (hev0 a), mul_nonneg hp600.le hR0]
    have hb := bank2_of_share hk h996 (hev0 a) hm0 hR0 hP84 hsh2
    have hrem := ((remNB_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps dst))).2.2.2 a)
    obtain ⟨-, hcb, -⟩ := rem_facts hinp hr hreg hpk a
    have h2000 : 0 ≤ 2 * ypow k 2000 := by have := ypow_pos hk 2000; positivity
    have hle : listVal (V (inp.reader a)) (remNB inp hk r pk steps dst) ≤
        2 * inp.mval V a pk.rem.toSet := by unfold remNB; linarith [hrem.2.2]
    rw [← hevE]
    have : 2 * ypow k 2000 * (inp.mval V a (TK.wslotSet (lastHeld t)) +
        listVal (V (inp.reader a)) (remNB inp hk r pk steps dst)) ≤
        2 * ypow k 2000 * ((V (inp.reader a)).val (TK.wslotSet (lastHeld t)) +
          2 * inp.mval V a pk.rem.toSet) :=
      mul_le_mul_of_nonneg_left (by unfold EnclosedLevelInput.mval at hle ⊢; linarith) h2000
    linarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ (lastHeld t)
    rw [← hEt]; exact this
  · -- the demands are below `N^{-100}` of the chart
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hrem0 := (V (inp.reader a)).val_nonneg pk.rem.toSet
    have hKR : KtaxF k * demNB st D_tr a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have hdem0 := H.dem_nonneg a
    have hsh := hshr a
    rw [hUeq] at hsh
    have hev' : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ (recHeld (steps dst)) = _; rw [hEt]
    rw [← hev']
    -- `K_tax dem ≤ R ≤ U ≤ 2 N^{600} ev`
    have hm0 : 0 ≤ inp.mval V a pk.rem.toSet := mval_nonneg a _
    have hRU : ypow k 600 * inp.mval V a (d.anchor xR).toSet ≤ 2 * ev a := by
      nlinarith [mul_nonneg hp600.le (hev0 a), mul_nonneg hp600.le hm0]
    have hp1245 := ypow_pos hk 1245
    have hdemR : demNB st D_tr a ≤ ypow k 1245 * inp.mval V a (d.anchor xR).toSet := by
      have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
      rw [hK] at hKR
      have := mul_le_mul_of_nonneg_left hKR hp1245.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp1245.ne', one_mul] at this
    have e : ypow k 1245 = ypow k 600 * (ypow k 100 * ypow k 545) := by
      rw [← ypow_add' k rfl, ← ypow_add' k rfl]
    have h545 : ypow k 545 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp100 := ypow_pos hk 100
    have hp545 := (ypow_pos hk 545).le
    have hq : 0 ≤ ypow k 100 * ypow k 545 := by positivity
    have hdem : demNB st D_tr a ≤ (ypow k 100 * ypow k 545) * (2 * ev a) := by
      rw [e] at hdemR
      have := mul_le_mul_of_nonneg_left hRU hq
      nlinarith
    have hb := le_max_left (st.bErr a) (D_tr a)
    have hD := le_max_right (st.bErr a) (D_tr a)
    have h2 : st.bErr a + D_tr a ≤ 2 * demNB st D_tr a := by unfold demNB; linarith
    have h4 : 4 * ev a * (ypow k 100 * ypow k 545) ≤ ypow k 100 * ev a := by
      have := hev0 a
      nlinarith [mul_le_mul_of_nonneg_left h545 (mul_nonneg hp100.le this)]
    nlinarith

/-- **The data of the unfunded exit are valid** once the held chart is at most `N^{-600}` of every
account, every account is the held chart, the remainder and the anchor, the anchor funds every
demand, and every row values the anchor below `N^{-83} c_i`. -/
theorem unfIn_validP (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr)
    (dst : Fin 2) {U RV : Fin k → ℝ}
    (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤ ypow k 600 * U i)
    (hU : ∀ i, U i = TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) +
      inp.mval V i pk.rem.toSet + RV i)
    (hRdem : ∀ i, KtaxF k * demNB st D_tr i ≤ RV i)
    (hunf : ∀ i, RV i < ypow k 83 * cR r i) :
    PassOut.Valid C_w j₀ V inp blk r pk (.unfunded (unfIn inp st steps recut D_tr dst U)) := by
  intro hk'
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  obtain ⟨t, ht, -, -, hheld, hM, hEt, hMt⟩ := H.lastFacts dst
  have htol : tolNB K k inp.j (steps dst) = lastTol K k inp.j t + xiTol k := by
    unfold tolNB; rw [ht]
  have hElen : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEt]
    exact OracleDenseF5Recut.lastHeld_length_le
      (H.children.Elen dst t (List.mem_of_getLast? ht))
  have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  refine ⟨H.cover dst, rfl, ?_, hM, hheld.refund_nonneg, fun e he => ?_, fun a => ?_, fun _ => ?_,
    hsmall, fun a => ?_, H.bErr_nonneg, fun a => le_max_left _ _, fun a => le_max_right _ _,
    fun a => lt_of_le_of_lt (hRdem a) (hunf a)⟩
  · show ∑ l, (parkE inp (fun _ => []) (recHeld (steps dst)) l).length ≤ _
    rw [sum_parkE_length]
    omega
  · rw [← floor_eq]; exact hheld.residual_floor e he
  · -- the posted probe of layout `dst`
    have h := H.probe dst t ht a
    show inp.G.rowShortfall (fun a l => postT V inp hk' r pk dst (recut dst) (fun _ => []) a l +
      TK.wslotRefundVal (V (inp.reader a)) (recHeld (steps dst)) l) (recMatch inp.M₀ (steps dst)) a ≤
        tolNB K k inp.j (steps dst) * TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) +
          st.bErr a + D_tr a
    rw [htol, hEt, hMt]
    exact h
  · show tolNB K k inp.j (steps dst) ≤ 1
    rw [htol]
    have h1 := OracleDenseF5ProbeBridge.lastTol_add_xi_le hinp hdense t
    have h2 := OracleDenseSmallEPayExits.atol_aff hinp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hα := a_tol_nonneg hk TK.A_trial inp.j
    have hα' : 0 ≤ a_tol TK.A_trial k inp.j / k := by positivity
    have : a_tol TK.A_trial k inp.j / k ≤ 1 := by
      have h3 : 8 * (1 : ℝ) * (a_tol TK.A_trial k inp.j / k) ≤
          8 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) := by
        apply mul_le_mul_of_nonneg_right _ hα'
        nlinarith
      linarith
    linarith
  · -- the account is at most `3/2` of the reserve
    show U a ≤ 3 / 2 * cR r a
    have hs := hsmall a
    have hu := hU a
    have hrem : inp.mval V a pk.rem.toSet ≤ cR r a := by
      rw [cR_eq hinp hr a]
      exact (V (inp.reader a)).val_mono (rem_sub_C0 hpk.toValid)
    have hR := hunf a
    have hc := cR_nonneg' hinp hr a
    have h83 : ypow k 83 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have h600 : ypow k 600 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp600 := (ypow_pos hk 600).le
    have hU0 : 0 ≤ U a := by
      have := mval_nonneg (V := V) (inp := inp) a pk.rem.toSet
      have := OracleDenseG3Restore.held_effVal_nonneg hheld hk (V (inp.reader a))
      have hRV : 0 ≤ RV a := le_trans (mul_nonneg (KtaxF_pos hk).le (H.dem_nonneg a)) (hRdem a)
      linarith
    have h1 : U a ≤ ypow k 600 * U a + cR r a + ypow k 83 * cR r a := by linarith
    have h2 : ypow k 600 * U a ≤ 1 / 1000 * U a := mul_le_mul_of_nonneg_right h600 hU0
    have h3 : ypow k 83 * cR r a ≤ 1 / 1000 * cR r a := mul_le_mul_of_nonneg_right h83 hc
    linarith


end RunnerP

section SpecP

open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal plainSlot)

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralRest
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom tI)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of shellByPos
  SignedRecutWit F5DoneShape F5Extra C_w_f5_recut)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore readRestore_spec obsEV obsEV_eq
  restoreReadCost)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {β : Type*} [DecidableEq β] {blk : Fin k → β} {hk : 1 ≤ k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
  {st : DensePrelimState n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {D_tr : Fin k → ℝ}

/-- **Section F.5 on the awarded holdings returns what the branch of passed packets needs.** For
`C_w ≥ C_w_f5_recut`, with the hand-over of the posted audit and the probe (`MultiF5Hyp`), a valid
funded exit, and the fragmentation of the stage's returned outcomes, `runMultiReserveF5` returns,
within `(16/64)` of the level budget, a verified outcome with the guarantee of the audit, or valid
data of the unfunded exit (`PassOut.Valid`). -/
theorem runMultiReserveF5_specP (hCw : C_w_f5_recut ≤ C_w)
    (H : MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr) (dst : Fin 2)
    {fx : FundedExit n K k} (hfx : fx.Valid C_w V inp blk hk r pk st steps recut D_tr dst)
    (hfrag : NBFragOK C_w V inp blk hk r pk st steps recut D_tr dst) :
    SpecDep V (fun o q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      o.Valid C_w j₀ V inp blk r pk) (runMultiReserveF5 inp hk r pk st steps recut D_tr dst fx) := by
  classical
  have hinp := H.inp_valid
  have hr := H.ready
  have hdense := H.dense
  have hreg := H.regime
  have hpk := H.pk_valid
  have hCw0 : 0 ≤ C_w := le_trans OracleDenseF5Recut.C_w_f5_recut_pos.le hCw
  have hP := OracleDenseF5Recut.shellByPos_part hr.v2 hk dst
  unfold runMultiReserveF5
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  obtain ⟨t, ht, -, -, hheldR, -, hEt, -⟩ := H.lastFacts dst
  obtain ⟨u, hu, -, -, -, -, hEu, -⟩ := H.lastFacts dst.rev
  have hH₁ : (recHeld (steps dst)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEt]
    exact OracleDenseF5Recut.lastHeld_length_le (H.children.Elen dst t (List.mem_of_getLast? ht))
  have hH₂ : (recHeld (steps dst.rev)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [hEu]
    exact OracleDenseF5Recut.lastHeld_length_le
      (H.children.Elen dst.rev u (List.mem_of_getLast? hu))
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (some pk.rem) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (some pk.rem) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hcV : ∀ a, oR.fC (inp.reader a) = inp.mval V a pk.rem.toSet := by
    intro a; rw [hoR.2.1 a, optSet_some]
  set d := mkF5NB inp hk r pk dst steps recut hP sR sS (demNB st D_tr) with hd_def
  have hF : F5Hyp V inp d := mkF5NB_hypP H dst hP hsR hsS
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  have hboth := OracleDenseNarrowPay.spec_and
    (runF5SettleOrDivide_spec' C_w hCw0 hF hinp hdense hplan)
    (OracleDenseF5Recut.runF5_extra_spec hF hinp)
  refine (SpecDep.of_spec hboth).bind fun o m₃ ⟨⟨hosem, hoext⟩, hm₃⟩ => ?_
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have := OracleDenseF5Recut.f5Recut_cost_le hCw hinp hdense (by simpa using hH₁)
      (by simpa using hH₂) hm₁ hm₂ hm₃ h4 h5
    linarith
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hfrag hP sR sS out hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (by simp) (by simp) acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_falseP H dst hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i =
          d.sRec i + oR.fC (inp.reader i) + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hcV i]
        show _ + inp.mval V i (optSet (some pk.rem)) + _ = _
        rw [optSet_some]
      unfold smallEStageNB
      split_ifs with hsig hunf
      · -- a significant held chart cannot occur
        exfalso
        obtain ⟨i, hi⟩ := hsig
        exact sig_falseP H dst hsR hosem hext ⟨i, by rw [hU i]; exact hi⟩
      · -- no demand is funded: the unfunded exit
        push Not at hsig
        refine .pure ⟨?_, ?_⟩
        · have := hcost m₄ 0 hm₄ (by simp; positivity)
          simpa using this
        · refine unfIn_validP H dst (RV := fun a => fR (inp.reader a)) (fun i => ?_) (fun i => ?_)
            (fun i => ?_) hunf
          · exact le_trans (le_of_eq (hF.sRec i).symm) (hsig i)
          · show d.sRec i + oR.fC (inp.reader i) + fR (inp.reader i) = _
            rw [hF.sRec i, hcV i]
            rfl
          · show KtaxF k * demNB st D_tr i ≤ fR (inp.reader i)
            rw [hfR i]
            exact hRdem i
      · -- a funded demand: the funded exit
        push Not at hsig hunf
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) (recHeld (steps dst)) ≤
            ypow k 600 * acct.effVal V inp i := by
          intro i
          have := hsig i
          rw [hF.sRec i] at this
          rw [hU i, hF.sRec i]
          exact this
        refine SpecDep.map (hfx hP sR sS acct held C R (fun a => fR (inp.reader a)) hF hosem hext
          hfR hsmall hunf) fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩


end SpecP
/-! ## Part 4: From the posted probe to the hand-over of Section F.5

`OracleDenseFineNeutralPost` and `OracleDenseFineNeutralRest` each define the awarded holdings with
the packets of the pairs without a neutral back at the depot, and the reserve of the untaken
neutral packets with the remainder. The two definitions list the same pieces at every title, in a
different order, so they give the same scores (`effScore_aw_eq`), and the two reserves are the same
list (`remSlots_eq`). With these, the guarantee of the posted audit and the probe
(`PostedProbeData.Valid`) is the hand-over of Part 3 (`multiF5HypP_of_posted`). -/

section Bridge

open LeanCubic.UpperBound.OracleDenseAuditF5 (effScoreOf)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDensePrelimV2 (mem_sls)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ atom)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The two reserves are the same list**: the untaken neutral packets and the remainder. -/
lemma remSlots_eq (hk : 1 ≤ k) (M : Fin k ≃ Fin k) :
    OracleDenseFineNeutralRest.remSlots_nb inp hk r pk M =
      OracleDenseFineNeutralPost.remSlotsNb inp hk r pk M := by
  classical
  unfold OracleDenseFineNeutralRest.remSlots_nb OracleDenseFineNeutralPost.remSlotsNb
    OracleDenseFineNeutralPost.untakenNb
  congr 3
  refine Finset.filter_congr fun s _ => ?_
  simp only [OracleDenseFineNeutralPost.PlacedNb, OracleDenseFineNeutralPass.Taken]
  tauto

/-- **The two awarded holdings have the same pieces at every title.** -/
lemma sls_aw_eq (hk : 1 ≤ k) (X : CalExitIn n K k) (M : Fin k ≃ Fin k) (l : Fin k) :
    TK.slotListSet (OracleDenseFineNeutralRest.awHold_nb inp hk r pk X M l) =
      TK.slotListSet (OracleDenseFineNeutralPost.awHoldNb inp hk r pk X M l) := by
  classical
  unfold OracleDenseFineNeutralRest.awHold_nb OracleDenseFineNeutralPass.awHold
    OracleDenseFineNeutralPost.awHoldNb OracleLastStep2.ownedHold
    OracleDenseFineNeutralPass.awBase OracleDenseFineNeutralPost.awBaseNb
  simp only [TK.slotListSet_append]
  rw [OracleDenseFineNeutralPass.sls_tkAt, OracleDenseFineNeutralPost.sls_pkNbAt]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, OracleDenseFineNeutralPost.SiteNb]
  constructor
  · rintro (((hz | ⟨s, hs, hz⟩) | hz) | hz)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr ⟨s, Or.inl hs, hz⟩)
    · exact Or.inr hz
    · split_ifs at hz with hl
      · obtain ⟨T, hT, hzT⟩ := mem_sls.mp hz
        unfold OracleDenseFineNeutralRest.nonNb at hT
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT
        obtain ⟨s, hs, rfl⟩ := hT
        exact Or.inl (Or.inr ⟨s, Or.inr ⟨hs, hl.symm⟩, hzT⟩)
      · simp at hz
  · rintro ((hz | ⟨s, hs | hs, hz⟩) | hz)
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inl (Or.inl (Or.inr ⟨s, hs, hz⟩))
    · obtain ⟨hnb, hl⟩ := hs
      refine Or.inr ?_
      rw [ite_eq_left hl.symm]
      refine mem_sls.mpr ⟨pk.I s, ?_, hz⟩
      unfold OracleDenseFineNeutralRest.nonNb
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, hnb, rfl⟩
    · exact Or.inl (Or.inr hz)

/-- **The two awarded holdings give the same effective scores.** -/
lemma effScore_aw_eq (hk : 1 ≤ k) (X : CalExitIn n K k) (M : Fin k ≃ Fin k)
    (E : List (TK.WeightedSlot (Fin k))) :
    effScoreOf V inp (OracleDenseFineNeutralRest.awHold_nb inp hk r pk X M) E =
      effScoreOf V inp (OracleDenseFineNeutralPost.awHoldNb inp hk r pk X M) E := by
  funext a l
  unfold effScoreOf EnclosedLevelInput.score
  rw [sls_aw_eq hk X M l]

open LeanCubic.UpperBound.OracleDenseF1Complete (ChildrenOK)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch)

/-- **The posted audit and the probe hand Section F.5 its data.** From the guarantee of the posted
stage (`PostedExt.Valid`), the children's records, and the guarantee of the posted audit and the
probe (`PostedProbeData.Valid`), the hand-over of Part 3 holds for the recut grants and the
transfer demands of the probe. -/
theorem multiF5HypP_of_posted {C_w : ℝ} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hk : 1 ≤ k) (hpass : (PayOutcome.packets r pk).Valid C_w j₀ V inp blk)
    {st : DensePrelimState n K k} {extP : OracleDenseFineNeutralPost.PostedExt n K k}
    (hE : extP.Valid j₀ V inp hk r pk st) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps)
    {pd : OracleDenseFineNeutralPost.PostedProbeData n K k}
    (hpd : pd.Valid C_w j₀ V inp blk hk r pk st steps) :
    MultiF5HypP C_w j₀ V inp blk hk r pk st steps pd.recut pd.D_tr where
  inp_valid := hinp
  dense := hdense
  pass := hpass
  same := hE.same
  st_valid := hE.st_valid
  bErr_eq := hE.bErr_eq
  children := hch
  recut_ok := fun a => ⟨(hpd.recut_ok a).1, (hpd.recut_ok a).2.1⟩
  last := hpd.last
  cover := hpd.cover
  D_nonneg := hpd.D_nonneg
  D_fit := hpd.D_fit
  probe := hpd.probe
  awarded := fun a t ht i => by
    unfold OracleDenseFineNeutralRest.awNB OracleDenseFineNeutralRest.remNB
    rw [effScore_aw_eq, remSlots_eq]
    exact hpd.awarded a t ht i
  keepFails := fun a t ht hb hpos hsm => by
    refine hpd.keepFails_rem a t ht (fun i => ?_) hpos hsm
    have h := hb i
    unfold OracleDenseFineNeutralRest.remNB at h
    rw [remSlots_eq] at h
    exact h

end Bridge

/-! ## Part 5: The branch of passed packets

With passed packets whose arms pass, we post the packet thresholds into the children's tables,
run both layouts on the posted children, run the posted audit and the probe, run Section F.5 on
the awarded holdings, and pay from the remainder at the unfunded exit (`passBranch`). We carry the
posted extension from the posting stage to the probe, which reads it. The stages are those of
`OracleDenseFineNeutralPost`, `OracleDenseFineNeutralRest` (in the form of Part 3) and
`OracleDenseFineNeutralPass`, with the children of `OracleDenseMasterV2.runChildLoops`.

The branch takes `1/64` of the level budget for posting, `2/64` for the children, `8/64` for the
audit and the probe with restorations of `1/64` each, `16/64` for Section F.5 and `5/64` for the
unfunded exit, i.e. `32/64` (`passBranch_spec`).

Four guarantees of the stages are not built by any module yet (see the module docstring), and the
branch takes them as hypotheses (`PassOpen`): the posted entrance, the restoration on the awarded
holdings, the funded exit and the fragmentation of the outcomes of Section F.5. -/

section Branch

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (postStage postStage_spec PostedExt
  PostRestore PostedEntrance postAuditAndProbe postAuditAndProbe_spec8 C_w_post)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (FundedExit NBFragOK runMultiReserveF5)
open LeanCubic.UpperBound.OracleDenseFineNeutralPass (PassOut unfundedExit unfundedExit_spec)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost pairSteps)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)

variable {n K k : ℕ}

/-- **The constant of the level budget** for the neutral step: it covers the packet stage, the
posting stage, the children, the posted audit and probe, Section F.5 and the exits. -/
noncomputable def C_w_neutral_step : ℝ := 60000000000

lemma C_w_neutral_step_pos : 0 < C_w_neutral_step := by unfold C_w_neutral_step; norm_num

/-- The constants of the stages are at most `C_w_neutral_step`. -/
lemma neutral_step_consts {C_w : ℝ} (h : C_w_neutral_step ≤ C_w) :
    C_w_fine_prelim ≤ C_w ∧ C_w_post ≤ C_w ∧
      OracleDenseF5Probe.C_w_f5_probe ≤ C_w ∧ OracleDenseF5Recut.C_w_f5_recut ≤ C_w ∧
      (128 : ℝ) ^ 4 ≤ C_w ∧ 0 ≤ C_w := by
  unfold C_w_neutral_step at h
  refine ⟨le_trans ?_ h, le_trans ?_ h, le_trans ?_ h, le_trans ?_ h, le_trans ?_ h,
    le_trans ?_ h⟩
  · unfold C_w_fine_prelim; norm_num
  · unfold C_w_post; norm_num
  · unfold OracleDenseF5Probe.C_w_f5_probe; norm_num
  · unfold OracleDenseF5Recut.C_w_f5_recut; norm_num
  · norm_num
  · norm_num

/-- **The branch of passed packets** (Sections F.4, F.5 and G.3), with the restoration `R` on the
awarded holdings and the funded exit `fx` of Section F.5. -/
noncomputable def passBranch (R : PostRestore n K k) (fx : FundedExit n K k) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    (postStage inp r pk).bind fun o =>
      match o with
      | .inl out => .pure out
      | .inr (st, extP) =>
          (OracleDenseMasterV2.runChildLoops rec blk inp st).bind fun L =>
            (postAuditAndProbe inp r pk st extP blk (pairSteps L.1 L.2) R).bind fun o =>
              match o with
              | .inl out => .pure out
              | .inr pd =>
                  (runMultiReserveF5 inp hk r pk st (pairSteps L.1 L.2) pd.recut pd.D_tr 0
                      fx).bind fun po =>
                    match po with
                    | .done out => .pure out
                    | .unfunded u => unfundedExit inp r pk u
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **What the branch takes from the stages that no module builds yet.**
* `entrance`: the posted entrance (`OracleDenseFineNeutralPost.PostedEntrance`), which
  `postStage_spec` and the probe read through the validity of the posted input.
* `restore`: the restoration on the awarded holdings within `1/64` of the level budget
  (`OracleDenseFineNeutralPost.PostRestore.Valid`), on every posted state.
* `funded`: the funded exit of Section F.5 on the awarded holdings
  (`OracleDenseFineNeutralRest.FundedExit.Valid`), with retained layout `0`.
* `frag`: the fragmentation of the outcomes of Section F.5 on the awarded holdings
  (`OracleDenseFineNeutralRest.NBFragOK`), with retained layout `0`. -/
structure PassOpen (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (R : PostRestore n K k) (fx : FundedExit n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : Prop where
  entrance : ∀ hk : 1 ≤ k, PostedEntrance inp V hk r pk
  restore : ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (extP : PostedExt n K k),
    extP.Valid j₀ V inp hk r pk st → R.Valid (1 / 64) C_w j₀ V inp blk hk r pk st
  funded : ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ),
    MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr →
    fx.Valid C_w V inp blk hk r pk st steps recut D_tr 0
  frag : ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ),
    MultiF5HypP C_w j₀ V inp blk hk r pk st steps recut D_tr →
    NBFragOK C_w V inp blk hk r pk st steps recut D_tr 0

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The branch of passed packets returns an outcome with the guarantee of the audit** within
`32/64` of the level budget, for `C_w ≥ C_w_neutral_step`, when the children meet `MasterPost` at
level `j + 1` and the stages meet `PassOpen`. -/
theorem passBranch_spec (hCw : C_w_neutral_step ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}
    (hpass : (PayOutcome.packets r pk).Valid C_w j₀ V inp blk)
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {R : PostRestore n K k} {fx : FundedExit n K k}
    (hopen : PassOpen C_w j₀ V inp blk R fx r pk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passBranch R fx rec blk inp r pk) := by
  classical
  obtain ⟨hCfp, hCpost, hCprobe, hCrecut, hC4, hCw0⟩ := neutral_step_consts hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpass' := hpass
  obtain ⟨hr, hsite, hreg, hpk, hst⟩ := hpass
  have hBmax : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K :=
    hBb.trans (OracleDenseH1Recut.pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  unfold passBranch
  rw [dite_eq_left hk]
  refine (postStage_spec hCpost hinp hdense blk hr hsite hreg hpk hopen.entrance
    hz.child_M).bind fun o q₁ ⟨hq₁, ho⟩ => ?_
  rcases o with out | ⟨st, extP⟩
  · refine .pure ⟨?_, ho⟩
    push_cast
    linarith
  have hE : extP.Valid j₀ V inp hk r pk st := ho hk
  have hloop : ∀ a, LoopI K (st.layout a).child := fun a => hE.loopI hcls a
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hC4 rec hinp hdense blk hBb hrec
    hE.st_valid (fun a => (hloop a).1) (fun a => (hloop a).2)).bind
    fun Ls q₂ ⟨hq₂, hch⟩ => ?_
  refine (postAuditAndProbe_spec8 hCprobe hinp hdense hBmax hcontig hr hsite hreg hpk ho hch
    (fun hk' => hopen.restore hk' st extP (ho hk'))).bind fun o q₃ ⟨hq₃, ho₃⟩ => ?_
  rcases o with out | pd
  · refine .pure ⟨?_, ho₃⟩
    push_cast
    linarith
  have hpd := ho₃ hk
  have H := multiF5HypP_of_posted hinp hdense hk hpass' hE hch hpd
  refine (runMultiReserveF5_specP hCrecut H 0 (hopen.funded hk _ _ _ _ H)
    (hopen.frag hk _ _ _ _ H)).bind fun po q₄ ⟨hq₄, hpo⟩ => ?_
  cases po with
  | done out =>
      refine .pure ⟨?_, hpo⟩
      push_cast
      linarith
  | unfunded u =>
      refine (unfundedExit_spec hCfp hinp hdense hBmax hcontig hr hsite hreg hpk hst hpo
        hcharge).mono fun out q₅ ⟨hq₅, hpost⟩ => ⟨?_, hpost⟩
      push_cast
      linarith

end Branch

/-! ## Part 6: The neutral step after the preliminary stage

The step cuts and tests the packets (Part 2). A misvalued packet goes to the complete miss hand-off
of `OracleDenseFinePayExits`, which needs no further input. Passed packets go through the arm test
of `OracleDenseFineNeutralComplete` (no query) and then to the branch of Part 5. The step fits
`1/64 + 32/64 = 33/64` of the level budget, so with the `30/64` of
`OracleDenseFinePrelim.runDenseFinePrelimR` the level stays within `63/64`
(`runNeutralFineStep_spec`). -/

section Step

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralComplete (armTest armTest_post)
open LeanCubic.UpperBound.OracleDenseFineNeutralPost (PostRestore)
open LeanCubic.UpperBound.OracleDenseFineNeutralRest (FundedExit)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)

variable {n K k : ℕ}

/-- **The neutral fine-stock step after the preliminary stage** (Sections E.2, F.4, F.5 and G.3),
with the restoration `R` on the awarded holdings and the funded exit `fx` of Section F.5. -/
noncomputable def runNeutralFineStep (R : PostRestore n K k) (fx : FundedExit n K k) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (stepPackets inp r).bind fun o =>
    match o with
    | .done out => .pure out
    | .packets r' pk =>
        match armTest inp r' with
        | some out => .pure out
        | none => passBranch R fx rec blk inp r' pk
    | .miss r' pk i s => OracleDenseFinePayExits.runMissHandOffComplete rec blk inp r' pk i s
    | .other _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The neutral step returns an outcome with the guarantee of the audit within `33/64` of the
level budget**, with the sites recorded by the neutral rule (`FineSiteFact`). -/
theorem runNeutralFineStep_spec_site (hCw : C_w_neutral_step ≤ C_w) (hinp : inp.Valid j₀ V)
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
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : FineSiteFact inp (.ready r))
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    {R : PostRestore n K k} {fx : FundedExit n K k}
    (hopen : ∀ pk : Packets k r.v2.lay.S.numForeground, pk.Valid V inp r → StrictPass r pk →
      PassOpen C_w j₀ V inp blk R fx r pk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralFineStep R fx rec blk inp r) := by
  classical
  obtain ⟨hCfp, -, hCprobe, -, -, hCw0⟩ := neutral_step_consts hCw
  have hcharge := OracleDenseFineNeutralPass.charge_of hinp hpub hsp
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runNeutralFineStep
  refine (stepPackets_spec hCfp hinp hdense hr hsite hreg blk).bind
    fun o q₁ ⟨hq₁, hv, hsh⟩ => ?_
  cases o with
  | done out =>
      refine .pure ⟨?_, hv⟩
      push_cast
      linarith
  | packets r' pk =>
      have e : r' = r := hsh
      subst e
      show SpecDep V _ (match armTest inp r' with
        | some out => RWTree.pure out
        | none => passBranch R fx rec blk inp r' pk)
      rcases hat : armTest inp r' with _ | out
      · refine (passBranch_spec hCw hinp hdense rec blk hBb hb hcontig hrec hv hz hcls hcharge
          (hopen pk hv.2.2.2.1 hv.2.2.2.2)).mono fun out q₂ ⟨hq₂, hpost⟩ => ⟨?_, hpost⟩
        push_cast
        linarith
      · refine .pure ⟨?_, armTest_post hinp hr blk hat⟩
        push_cast
        linarith
  | miss r' pk i s =>
      have e : r' = r := hsh
      subst e
      refine (OracleDenseFinePayExits.runMissHandOffComplete_spec hCprobe hinp hdense rec blk hBb hb
        hcontig hrec hr hreg hv.2.2.2 hz hcls hlink hcharge).mono
        fun out q₂ ⟨hq₂, hpost⟩ => ⟨?_, hpost⟩
      push_cast
      linarith
  | other r' => exact hsh.elim

/-- **The neutral step returns an outcome with the guarantee of the audit within `33/64` of the
level budget** (`runNeutralFineStep_spec`), with the sites recorded through the neutral rule
(`RuleSiteFact`), as `OracleDenseMasterV3.ReadyExtra` records them. The guarantees of the stages
that no module builds yet enter as `hopen` (`PassOpen`). -/
theorem runNeutralFineStep_spec (hCw : C_w_neutral_step ≤ C_w) (hinp : inp.Valid j₀ V)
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
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : RuleSiteFact neutralSites inp r)
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    {R : PostRestore n K k} {fx : FundedExit n K k}
    (hopen : ∀ pk : Packets k r.v2.lay.S.numForeground, pk.Valid V inp r → StrictPass r pk →
      PassOpen C_w j₀ V inp blk R fx r pk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralFineStep R fx rec blk inp r) :=
  runNeutralFineStep_spec_site hCw hinp hdense hpub hsp rec blk hBb hb hcontig hrec hr hreg
    (fineSite_of_rule hsite) hz hcls hlink hopen

end Step


end LeanCubic.UpperBound.OracleDenseFineNeutralStep
