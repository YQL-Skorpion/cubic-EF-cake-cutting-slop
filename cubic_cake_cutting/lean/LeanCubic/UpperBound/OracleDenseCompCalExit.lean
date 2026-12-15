import LeanCubic.UpperBound.OracleDenseFinePrelim
import LeanCubic.UpperBound.OracleDenseHandOff

/-!
# The audit without `OwnShape`, the comparable calibrated exit, and the funded exit of Lemma C.3

This module closes four pieces of a dense level `1 ≤ j ≤ H` on top of `OracleDenseFinePrelim` and
`OracleDenseHandOff`. We want the audit of a stopped pair to run on a ready hand-off of version 2
without the block-order hypothesis `OwnShape`, the calibrated exit to return an outcome whenever
the stock is comparable, the null-reserve and equal regimes to be excluded at a small unfunded
exit, and the funded demand of Lemma C.3 to give a measured division without a query.

## What the module proves

1. *The audit without `OwnShape`* (Part 1). `frag2_restore_ready` gives the extended invariant of
   every restoration of a ready hand-off whose reserves are settled in the stock's order, which is
   all that the audit asked of `OwnShape`. So the restoration (`settleRecutV2_spec`), the stages
   (`runDenseF1CoreV2_spec`) and the audit with any hand-off meeting `HandOffSpec`
   (`runDenseF1CompleteV2_spec`) hold for `readyHandOff r first handoff` with `pos = stockOrder k`.
2. *A small held chart with an unfunded anchor leaves a positive reserve* (Part 2). If the shares
   of the reserve agree up to `gGap`, the held chart is at most half of every account, and some
   row has `R_u ≤ K_tax t c_u` with `t ≤ 1`, then every row values the reserve positively
   (`pos_reserve_of_unfunded_sharesClose`), in fact at a share of at least `N^{-1246}`
   (`share_lower_of_unfunded`). So such an exit never meets a retained layout without a reserve,
   as in equal stock (`reserve_ne_none`), nor a row with `b_i = 0` (`reserve_null_false`,
   `mval_C0_null`).
3. *The comparable calibrated exit* (Parts 3 to 6). `runComparableCalExit` is the calibrated exit
   with its model in units of the pool `C_0`. In these units the table of an orientation is a
   pair table of Appendix C (`tableP_pairTable`), every comparable pair has a range of `η`
   (`rangeOK_zC`) and moves at most `2 q c_a` of value (`arm_diff_le`). At the sites of
   Appendix E at range `η` (`SiteFacts`), Lemma C.1 (a private depot as common back) or Lemma C.2
   (a public depot, hence a root entrance) gives an orientation that predicts progress at
   `thrC k = η / (1000 k^2)`, charged by `ActivePublicNotRetained` in an enclosed call and as an
   ordinary batch at a root entrance (`calSel`). Every such orientation has a certified plan
   (`calPlan`), so the placement pays (`calPaysP`), and `runComparableCalExit_spec` shows that the
   exit always returns `.done out` with `AuditPost` within `(5/64) levelWorkBudget C_w K j` queries.
   The rule `appESitesC` places the pairs at these sites (`appESitesC_spec`), and the stage
   `runDenseFinePrelimC` with this rule has the guarantees of `runDenseFinePrelim` and records the
   sites of every ready hand-off (`SitesReady`, `runDenseFinePrelimC_spec`).
4. *The funded exit of Lemma C.3* (Part 7). Carving the calibration prefix `Z` out of its host at
   the depot and holding it with a refund `1 - N^{-84}` to the depot and statistic `1` keeps the
   account valid when its shortfall has room for `N^{-84} σ_a(Z)` (`c3Acct_valid`, `c3_room_of`).
   The new effective means separate the witness `u` of the failed calibration from its attainer
   `w` by at least `N^{-84} N^{-1400} / 8 ≥ N^{-19000}` (`effMean_gap`, `c3_sep`, `c3_kind`). So
   `runC3FundedV2` returns a verified measured division without a query (`runC3FundedV2_spec`,
   `c3_of_sharesClose`), and its account holds one more slot than the old one (`c3_len_le`).

## Choices that differ from the prompt

* *The exit in pool units.* `OracleDenseFinePrelim.calPlacement` selects an orientation on a
  model in the call's measures, while `LCert` asks for forcing losses of the table divided row by
  row by the pool values. Dividing rows by different factors changes which matchings are optimal,
  so a forcing loss of the first table need not be one of the second, and `Placement.Pays` cannot
  be shown for `calPlacement`. `calPlacementP` keeps its holdings, pool and account and divides its
  model by the pool values, so `runCalExitP_spec` inherits the guarantees of `runCalibratedExit_spec`
  and the selection and the certificate see the same table.
* *The range of the sites.* `OracleDensePrelimV2.appESites` places the pairs at a range `g` chosen
  by `Classical.choose`, which may be arbitrarily small, and the forcing losses of Lemmas C.1 and
  C.2 are proportional to `g`. No threshold above the floor `k N^{-2000}` of a certified plan is
  then guaranteed to see them, so completeness fails for the stage of `runDenseFinePrelim`. The
  rule `appESitesC` fixes `g = η`, and the completeness theorem asks for `SitesReady`, which
  `runDenseFinePrelimC_spec` provides.
* *A private depot at a root entrance.* `appESites` tests `inp.IsPrivateTitle inp.depot` and not
  `j₀ < j`, so a root entrance whose depot has readers of one class also gets the fronts of
  Lemma C.1. This is fine: `private_depot_placement` needs only that the depot's readers see the
  same differences, which holds for any reader `u₀` of the depot (`r_ref` need not read it), and
  at a root entrance the deleted front incidences are an ordinary batch of the entrance.
* *The account of the calibrated exit.* We ask that it holds `C_0` without refunds, because a
  refund raises the effective score of its title, so the account's shortfall does not bound the
  shortfall of the holdings alone, which is what the certificate needs. The shortfall allowance is
  any `t₀ c_a` with `16 k^2 t₀ ≤ 1`, which `N^{-400}` meets (`ypow400_ok`).
* *The room of Lemma C.3.* The outcome `.sharesClose` of Section F.5 records only `acct.Valid`,
  i.e. a shortfall of at most `(a_j / k) U_a`, and `F5Hyp.ret_valid` proves exactly this bound,
  not `3/4` of it. So the room for `N^{-84} σ_a(Z)` is a hypothesis, and `c3_room_of` derives it
  from a shortfall of at most `3/4` of the allowance and `σ_a(Z) ≤ 2 U_a`.
* *The separation of Lemma C.3.* The calibration gives `σ_u(Z) / U_u - σ_w(Z) / U_w ≥ c_u / U_u -
  gGap`, so the exit needs the witness's share of the reserve, `c_u / U_u ≥ N^{-1300}`, which is
  a hypothesis. The pruned-free graph (`hfull`), the host `H = Z ⊔ H'` at the depot and the room
  for one more refund title are hypotheses as well.

## What the module does not build

* *The inputs of the calibrated exit.* The account on `C_0` (`CalExitIn.Valid'`), its shortfall
  and its threshold come from Section F.5 on the recut grants, which no module builds yet (see
  `OracleDenseHandOff`). So `runComparableCalExit` is not yet the `cal_spec` of a `HandOffPack`.
* *Fine stock.* The fine calibrated exit (whose calibration passed) and the fine dichotomy at a
  root entrance are not covered: fine stock does not bound the difference of its outliers.
* *The extended invariant of the funded exit of Lemma C.3.* Carving `Z` out of its host can split
  one run of a joint block, so `DenseOutFrag2` of the new grants is not derived here.
-/

namespace LeanCubic.UpperBound.OracleDenseCompCalExit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The audit of a stopped pair without `OwnShape`

`OracleDenseF1Complete` asks that the layouts' own pieces are cut in block order (`OwnShape`), but
a title of a layout of version 2 has its two home backups in two separate slots, so the pieces of a
ready hand-off are not a `BlockShape` up to permutation. What the audit needs of `OwnShape` is the
extended invariant of the restored grants, and `OracleDenseFinePrelim.frag2_restore_ready` proves
it directly for a ready hand-off whose reserves are settled in the stock's order. So we restate the
cost of a restoration (`settleRecutV2_cost_le`), its guarantee (`settleRecutV2_spec`) and the audit
(`runDenseF1CoreV2_spec`, `runDenseF1CompleteV2_spec`) for the hand-off of a ready stage
(`readyHandOff`), with no hypothesis on the block order. -/

section F1V2

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)
open LeanCubic.UpperBound.OracleDenseAuditG3 (titleReaders outGrants DenseAuditExtValid listGrants)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete

variable {n K k : ℕ}

/-- **The hand-off of a ready stage to the audit**: its state and audit extension, the reserves
cut in the stock's order, the layout to keep first, and the remaining stages. -/
noncomputable def readyHandOff (r : FinePrelimReady n K k) (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k)) :
    PrelimHandOff n K k :=
  ⟨r.v2.st, r.v2.ext, stockOrder k, first, handoff⟩

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The restoration of a layout of a ready hand-off asks at most `22300 A_{j-1}` queries.** As
`settleRecut_cost_le`, with the extended invariant of `frag2_restore_ready` in place of
`OwnShape`. -/
lemma settleRecutV2_cost_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V r.v2.st blk a (steps a) recut) :
    ((restoreReadSum inp (keptHeld (steps a)).length recut +
      (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
      22300 * GlobalComplexity.budgetA K (inp.j - 1) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hr.v2.st_valid
  have hpw := recut_grantsPW hst (hch.record a) hok
  have hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (r.v2.st.layout a).placed l ++ (recut l ++ [])) :=
    frag2_restore_ready hinp hdense hB hc hr a (recutCtx_of_audit hr hch a hok) hk
      (exShape_nil hk (stockOrder k)) hpw
  have hread := sum_titleReaders_le_of_frag2 hinp hfrag
  have hsum : ∑ l, (recut l).length * (titleReaders inp l).card ≤
      ∑ l, ((r.v2.st.layout a).placed l ++ (recut l ++ [])).length * (titleReaders inp l).card := by
    refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ ?_
    simp
  have hsumR : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, ((r.v2.st.layout a).placed l ++ (recut l ++ [])).length *
          (titleReaders inp l).card : ℕ) : ℝ) := by exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  have hH : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
    keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
  have hHk : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans hdense (Nat.le_succ _))
    have h2 : divSlotCap K (inp.j + 1) ≤ divSlotCap K inp.j := by
      have := divSlotCap_step (K := K) (j := inp.j) hdense
      omega
    have h3 : (keptHeld (steps a)).length * k ≤ 2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k (hH.trans h2)
      nlinarith
    have h3R : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  nlinarith

/-- **A restored layout of a ready hand-off has the guarantee of the audit** (`settle_post` without
`OwnShape`): within `22300 A_{j-1}` queries, every outcome satisfies `AuditPost`, and a failed
restoration tells the hand-off `KeepFails`. -/
theorem settleRecutV2_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V r.v2.st blk a (steps a) recut) :
    SpecDep V (fun o q => (q : ℝ) ≤ 22300 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
      (o = none → KeepFails V inp r.v2.st a (steps a) recut))
      (settleRecut inp r.v2.st r.v2.ext (stockOrder k) a (steps a) recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hr.v2.st_valid
  have hres : ∀ a, (r.v2.st.layout a).reserve.length ≤ 1 := by
    intro a; rw [hr.v2.reserve_eq a]; split_ifs <;> simp
  have hcost := settleRecutV2_cost_le hinp hdense hB hc hr hch a hok
  have hmain := settleRecut_spec hCw hinp hdense hst hr.v2.ext_valid a (hres a) hk
    (stockOrder k) (hch.record a) hok.1
  have hnone : RWTree.Spec V (fun o => o = none → KeepFails V inp r.v2.st a (steps a) recut)
      (restoreReadSum inp (keptHeld (steps a)).length recut +
        (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp r.v2.st r.v2.ext (stockOrder k) a (steps a) recut) := by
    by_cases h : KeepFails V inp r.v2.st a (steps a) recut
    · refine hmain.mono_post ?_
      intro _ _ _
      exact h
    · unfold KeepFails at h
      push Not at h
      obtain ⟨t, p, ht, hp, hbank, hkeep⟩ := h
      have hR := recut_restoreHyp hCw hinp hst hr.v2.ext_valid a (hres a) (hch.record a) ht
        hp (hok.1 t ht)
      have hh : keptHeld (steps a) = p.held := by
        unfold keptHeld; rw [ht]; dsimp only; rw [hp]
      rw [hh]
      unfold settleRecut
      rw [ht]
      dsimp only
      rw [hp]
      exact (restoreAndSettleOrd_isSome hinp hdense (stockOrder k) hR hbank hkeep).mono_post
        fun o ho hn => by rw [hn] at ho; cases ho
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and hmain hnone)).mono
    fun o q ⟨⟨ho, hkf⟩, hq⟩ => ⟨?_, fun out hout => ?_, hkf⟩
  · exact le_trans (by exact_mod_cast hq) hcost
  · obtain ⟨hsem, ⟨ex, hg, hex⟩, hE⟩ := ho out hout
    have hfun : outGrants out = fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l) :=
      funext fun l => by rw [hg l]; simp [intactGrants]
    have hpw := grantsPW_outGrants hsem
    rw [hfun] at hpw
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · unfold DenseOutFrag2
      rw [hfun]
      exact frag2_restore_ready hinp hdense hB hc hr a (recutCtx_of_audit hr hch a hok) hk hex hpw
    · have h1 := hE acct kind h
      have h2 : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
        keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
      have h3 := three_mul_succ_divSlotCap_le (K := K) hdense
      have h4 : 3 * ((keptHeld (steps a)).length + 1) ≤ 3 * (divSlotCap K (inp.j + 1) + 1) := by
        omega
      omega

/-- **The stages of the audit on a ready hand-off** (`runDenseF1Core_spec` without `OwnShape`).
Every outcome has the guarantee of the audit, and a hand-off carries the recut grants of both
layouts with their guarantees, within `45000 A_{j-1}` queries. -/
theorem runDenseF1CoreV2_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 45000 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      CorePost C_w V inp blk (readyHandOff r first handoff) steps o)
      (runDenseF1Core inp (readyHandOff r first handoff) blk steps) := by
  set ho := readyHandOff r first handoff with hho
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hst : ho.st.Valid j₀ V inp := hr.v2.st_valid
  have hext : DenseAuditExtValid j₀ V inp ho.st ho.ext := hr.v2.ext_valid
  have hch' : ChildrenOK C_w j₀ V inp blk ho.st steps := hch
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V ho.st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout ho.st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r => RecutOK V ho.st blk a (steps a) r)
      (fun a => recutCost (ho.st.layout a).child.G (ho.st.layout a).child.reader blk
        (listGrants (steps a)))
      (fun a => recutLayout ho.st blk a (steps a)) (fun a => recutLayout_spec blk a (hch'.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr', hq⟩ => ⟨?_, hr'⟩
    have h0 := recutLayout_cost_le hinp hdense hst 0 blk (hch'.record 0) (hch'.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst 1 blk (hch'.record 1) (hch'.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (ho.st.layout a).child.G
        (ho.st.layout a).child.reader blk (listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    linarith
  have hset : ∀ a {recut : Fin k → List CakeSlot}, RecutOK V ho.st blk a (steps a) recut →
      SpecDep V (fun o q => (q : ℝ) ≤ 22300 * A ∧
        (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
        (o = none → KeepFails V inp ho.st a (steps a) recut))
        (settleRecut inp ho.st ho.ext ho.stockOrd a (steps a) recut) :=
    fun a _ hok => settleRecutV2_spec hCw hinp hdense hB hc hr hch a hok
  unfold runDenseF1Core
  refine (lift_post hinp hst hext blk 0 (hch'.record 0)).bind fun o₀ m₀ ⟨hm₀, ho₀, hn₀⟩ => ?_
  rcases o₀ with _ | out
  · refine (lift_post hinp hst hext blk 1 (hch'.record 1)).bind fun o₁ m₁ ⟨hm₁, ho₁, hn₁⟩ => ?_
    rcases o₁ with _ | out
    · refine hrecut.bind fun recut m₂ ⟨hm₂, hok⟩ => ?_
      refine (hset ho.first (hok ho.first)).bind fun r₁ m₃ ⟨hm₃, hr₁, hf₁⟩ => ?_
      rcases r₁ with _ | out
      · refine (hset ho.first.rev (hok ho.first.rev)).map fun r₂ m₄ ⟨hm₄, hr₂, hf₂⟩ => ?_
        rcases r₂ with _ | out
        · refine ⟨?_, fun a => ⟨hok a, ?_, ?_⟩⟩
          · push_cast
            linarith
          · fin_cases a
            · exact hn₀ rfl
            · exact hn₁ rfl
          · rcases fin2_eq_or_rev a ho.first with rfl | rfl
            · exact hf₁ rfl
            · exact hf₂ rfl
        · refine ⟨?_, hr₂ out rfl⟩
          push_cast
          linarith
      · refine .pure ⟨?_, hr₁ out rfl⟩
        push_cast
        linarith
    · refine .pure ⟨?_, ho₁ out rfl⟩
      push_cast
      linarith
  · refine .pure ⟨?_, ho₀ out rfl⟩
    push_cast
    linarith

/-- **The audit of a stopped pair on the recut grants of a ready hand-off**
(`runDenseF1Complete_spec` without `OwnShape`). For `C_w ≥ C_w_f1c`, every outcome is verified,
its grants satisfy the extended invariant at level `j`, an account holds at most `divSlotCap K j`
slots, and the audit asks at most `(30/64) levelWorkBudget C_w K j` queries, when the records of
both layouts meet `ChildrenOK` and the remaining stages meet `HandOffSpec`. -/
theorem runDenseF1CompleteV2_spec (hCw : C_w_f1c ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps)
    (hhand : HandOffSpec C_w V inp blk (readyHandOff r first handoff) steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (runDenseF1Complete inp (readyHandOff r first handoff) blk steps) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f1c; norm_num) hCw
  have hfit := core_fits hCw K inp.j
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runDenseF1Complete
  refine (runDenseF1CoreV2_spec hCw0 hinp hdense hB hc hr first handoff hch).bind
    fun o m₁ ⟨hm₁, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast
    linarith
  · refine (hhand recut ho).mono fun out m₂ ⟨hm₂, hpost⟩ => ⟨?_, hpost⟩
    push_cast
    linarith

end F1V2

/-! ## Part 2: A small held chart with an unfunded anchor leaves a positive reserve in every row

After the share stage of Section F.5 passes, every row's shares of the held chart, the reserve and
the anchor agree up to `gGap = N^{-19000}`. Suppose the held chart is at most half of the account,
and some row `u` does not fund its anchor, i.e., `R_u ≤ K_tax t c_u` with `t ≤ 1`. Then row `u`
gives the reserve a share of at least `1 / (2 (1 + K_tax))` of its account, which is far above the
gap, so every row gives it a positive share (`pos_reserve_of_unfunded_sharesClose`), in fact a
share of at least `N^{-1246}` (`share_lower_of_unfunded`). In particular
the calibrated exit never meets equal stock, where the retained layout has no reserve, nor a row
that values the reserve at `0` (`sharesClose_reserve_pos`, `reserve_ne_none`, `reserve_null_false`). -/

section Vacuity

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow gGap ypow_pos ypow_anti ypow_add' ypow_one
  ypow_succ_le k_mul_y F5Outcome plainEntries optSet effVal_plain sum_map_optSet mval_nonneg)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {k : ℕ}

/-- The share `1 / (2 (1 + K_tax))` is far above the gap `N^{-19000}`. -/
lemma gGap_lt_share (hk : 1 ≤ k) : gGap k < 1 / (2 * (1 + KtaxF k)) := by
  have hK1 := KtaxF_ge_one hk
  have hy := ypow_pos hk 1245
  have hKy : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp
  -- `1 / (2 (1 + K)) ≥ 1 / (4 K) = N^{-1245} / 4`
  have h1 : ypow k 1245 / 4 ≤ 1 / (2 * (1 + KtaxF k)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : gGap k ≤ ypow k 1246 := ypow_anti hk (by norm_num)
  have h3 : ypow k 1246 = ypow k 1245 * (N_prec k)⁻¹ := by
    rw [ypow_add' k (show 1245 + 1 = 1246 by norm_num), ypow_one]
  have h4 : (N_prec k)⁻¹ ≤ 1 / 1000 := OracleDenseAuditF5.y_le hk
  have h5 : ypow k 1246 < ypow k 1245 / 4 := by
    rw [h3]; nlinarith
  linarith

/-- **A small held chart with an unfunded anchor leaves a positive reserve in every row.** With
`U_a = s_a + c_a + R_a > 0`, shares of the reserve within `gGap` of each other, `s_a ≤ U_a / 2`,
nonnegative reserves, and a row `u` with `R_u ≤ K_tax t c_u` for some `t ≤ 1`, every `c_i` is
positive. -/
theorem pos_reserve_of_unfunded_sharesClose (hk : 1 ≤ k) {sE cV RV : Fin k → ℝ}
    (hU : ∀ a, 0 < sE a + cV a + RV a)
    (hshare : ∀ a b, |cV a / (sE a + cV a + RV a) - cV b / (sE b + cV b + RV b)| < gGap k)
    (hsmall : ∀ a, sE a ≤ (1 / 2) * (sE a + cV a + RV a))
    (hc0 : ∀ a, 0 ≤ cV a) {t : ℝ} (ht1 : t ≤ 1) (hunf : ∃ u, RV u ≤ KtaxF k * t * cV u) :
    ∀ i, 0 < cV i := by
  obtain ⟨u, hu⟩ := hunf
  have hK1 := KtaxF_ge_one hk
  have hUu := hU u
  set Uu := sE u + cV u + RV u with hUudef
  -- row `u` gives the reserve a share of at least `1 / (2 (1 + K_tax))`
  have hRu : RV u ≤ KtaxF k * cV u := by
    have : KtaxF k * t * cV u ≤ KtaxF k * cV u := by
      have := hc0 u
      have h1 : KtaxF k * t ≤ KtaxF k := by nlinarith
      nlinarith
    linarith
  have hhalf : Uu ≤ 2 * (1 + KtaxF k) * cV u := by
    have := hsmall u
    nlinarith
  have hshu : 1 / (2 * (1 + KtaxF k)) ≤ cV u / Uu := by
    rw [div_le_div_iff₀ (by positivity) hUu]
    linarith
  have hgap := gGap_lt_share hk
  intro i
  have hUi := hU i
  have hs := (abs_lt.mp (hshare i u)).1
  rw [← hUudef] at hs
  have hpos : 0 < cV i / (sE i + cV i + RV i) := by linarith
  have := (div_pos_iff_of_pos_right hUi).mp hpos
  exact this

/-- **A small held chart with an unfunded anchor gives the reserve a share of `N^{-1246}`** in
every row (the quantitative form of `pos_reserve_of_unfunded_sharesClose`). -/
lemma share_lower_of_unfunded (hk : 1 ≤ k) {sE cV RV : Fin k → ℝ}
    (hU : ∀ a, 0 < sE a + cV a + RV a)
    (hshare : ∀ a b, |cV a / (sE a + cV a + RV a) - cV b / (sE b + cV b + RV b)| < gGap k)
    (hsmall : ∀ a, sE a ≤ (1 / 2) * (sE a + cV a + RV a))
    (hc0 : ∀ a, 0 ≤ cV a) {t : ℝ} (ht1 : t ≤ 1) (hunf : ∃ u, RV u ≤ KtaxF k * t * cV u) :
    ∀ i, ypow k 1246 ≤ cV i / (sE i + cV i + RV i) := by
  obtain ⟨u, hu⟩ := hunf
  have hK1 := KtaxF_ge_one hk
  have hUu := hU u
  have hRu : RV u ≤ KtaxF k * cV u := by
    have h1 : KtaxF k * t ≤ KtaxF k := by nlinarith
    have := hc0 u
    nlinarith
  have hhalf : sE u + cV u + RV u ≤ 2 * (1 + KtaxF k) * cV u := by
    have := hsmall u
    nlinarith
  have hshu : 1 / (2 * (1 + KtaxF k)) ≤ cV u / (sE u + cV u + RV u) := by
    rw [div_le_div_iff₀ (by positivity) hUu]
    linarith
  -- `1 / (2 (1 + K)) - gGap ≥ N^{-1245} / 8 ≥ N^{-1246}`
  have hy := ypow_pos hk 1245
  have hKy : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp
  have h1 : ypow k 1245 / 4 ≤ 1 / (2 * (1 + KtaxF k)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : gGap k ≤ ypow k 1246 := ypow_anti hk (by norm_num)
  have h3 : ypow k 1246 ≤ ypow k 1245 / 1000 := ypow_succ_le hk 1245
  intro i
  have hs := (abs_lt.mp (hshare i u)).1
  linarith

variable {n K : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The effective value of an account after the share stage: the held chart, the reserve and the
anchor. -/
lemma effVal_sharesClose {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot}
    (hE : acct.E = held ++ plainEntries (C.toList ++ [R]) 0) (a : Fin k) :
    acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) held + inp.mval V a (optSet C) +
      inp.mval V a R.toSet := by
  unfold EnclosedAccount.effVal
  rw [hE, TK.wslotEffVal_append, effVal_plain, List.map_append, List.sum_append, sum_map_optSet]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EnclosedLevelInput.mval]
  ring

/-- **After the share stage, a small held chart with an unfunded anchor leaves a positive reserve
in every row.** For an outcome `.sharesClose acct held C R` of Section F.5 whose held chart is at
most half of every row's account, and a row `u` with `R_u ≤ K_tax t c_u` for some `t ≤ 1`,
every row values the reserve `C` positively. -/
theorem sharesClose_reserve_pos {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    (hsem : (F5Outcome.sharesClose acct held C R).Sem C_w V inp)
    (hres : ∀ e ∈ held, 0 ≤ TK.wslotResidual e)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) held ≤ (1 / 2) * acct.effVal V inp a)
    {t : ℝ} (ht1 : t ≤ 1)
    (hunf : ∃ u, inp.mval V u R.toSet ≤ KtaxF k * t * inp.mval V u (optSet C)) :
    ∀ i, 0 < inp.mval V i (optSet C) := by
  obtain ⟨hE, -, hpos, hsh⟩ := hsem
  have hU := effVal_sharesClose (V := V) (inp := inp) hE
  have hs0 : ∀ a, 0 ≤ TK.wslotEffVal (V (inp.reader a)) held := by
    intro a
    unfold TK.wslotEffVal
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hres e he) ((V _).val_nonneg _)
  refine pos_reserve_of_unfunded_sharesClose hk (sE := fun a => TK.wslotEffVal (V (inp.reader a)) held)
    (RV := fun a => inp.mval V a R.toSet) (fun a => by rw [← hU a]; exact hpos a)
    (fun a b => by rw [← hU a, ← hU b]; exact (hsh a b).2.1) (fun a => by rw [← hU a]; exact hsmall a)
    (fun a => mval_nonneg a _) ht1 hunf

/-- **No reserve, no unfunded small exit.** If the retained layout has no reserve (equal stock),
the hypotheses of `sharesClose_reserve_pos` are contradictory. -/
theorem reserve_ne_none {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {R : CakeSlot}
    (hsem : (F5Outcome.sharesClose acct held none R).Sem C_w V inp)
    (hres : ∀ e ∈ held, 0 ≤ TK.wslotResidual e)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) held ≤ (1 / 2) * acct.effVal V inp a)
    {t : ℝ} (ht1 : t ≤ 1)
    (hunf : ∃ u, inp.mval V u R.toSet ≤ KtaxF k * t * inp.mval V u (optSet none)) : False := by
  have h := sharesClose_reserve_pos hk hsem hres hsmall ht1 hunf
    ⟨0, by omega⟩
  have e : inp.mval V ⟨0, by omega⟩ (optSet (none : Option CakeSlot)) = 0 := by
    simp [optSet, TK.slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty]
  rw [e] at h
  exact lt_irrefl 0 h

/-- **A null reserve row and an unfunded small exit exclude each other.** -/
theorem reserve_null_false {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C₀ R : CakeSlot}
    (hsem : (F5Outcome.sharesClose acct held (some C₀) R).Sem C_w V inp)
    (hres : ∀ e ∈ held, 0 ≤ TK.wslotResidual e)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) held ≤ (1 / 2) * acct.effVal V inp a)
    {t : ℝ} (ht1 : t ≤ 1)
    (hunf : ∃ u, inp.mval V u R.toSet ≤ KtaxF k * t * inp.mval V u (optSet (some C₀)))
    {i₀ : Fin k} (hnull : inp.mval V i₀ C₀.toSet = 0) : False := by
  have h := sharesClose_reserve_pos hk hsem hres hsmall ht1 hunf i₀
  have e : optSet (some C₀) = C₀.toSet := by simp [optSet, TK.slotListSet_singleton]
  rw [e, hnull] at h
  exact lt_irrefl 0 h

/-- The reserve of a layout of a ready hand-off: none for equal stock, and `C_0` otherwise. -/
lemma layReserve_ready {j₀ : ℕ} {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2) :
    OracleDenseG3F5Bridge.layReserve r.v2.st a =
      if r.v2.lay.S.kind = .equal then none else some r.v2.lay.S.C0 := by
  unfold OracleDenseG3F5Bridge.layReserve
  rw [hr.v2.reserve_eq a]
  split_ifs <;> rfl

/-- A row with `b_i = 0` values the reserve `C_0` at `0`. -/
lemma mval_C0_null {j₀ : ℕ} (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) {i₀ : Fin k} (h0 : r.v2.lay.S.bVal i₀ = 0) :
    inp.mval V i₀ r.v2.lay.S.C0.toSet = 0 := by
  have h := bVal_eq_r hinp hr.v2 i₀
  rw [h0] at h
  have hW := hinp.mval_pos i₀
  rcases (eq_comm.mp h |> div_eq_zero_iff.mp) with h1 | h1
  · exact h1
  · exact absurd h1 hW.ne'

end Vacuity

/-! ## Part 3: The calibrated exit in pool units

`OracleDenseFinePrelim.calPlacement` selects an orientation on its model table in the call's
measures, while the certificate `LCert` of a payment asks for forcing losses of the table in
units of the pool `C_0`, row by row. Dividing a row by its pool value changes the matching scores
by a different factor in every row, so a forcing loss of the first table need not be one of the
second, and the exit could select an orientation that it cannot certify. We want the exit to
select on the same table that it certifies, so we divide the model by the pool values
(`calMdlP`, `calPlacementP`). The holdings, the pool and the account are those of `calPlacement`,
so the exit keeps its guarantees (`runCalExitP_spec`): every verified outcome satisfies
`AuditPost`, within `(5/64) levelWorkBudget C_w K j` queries, and the exit pays whenever the
placement pays.

In pool units, the table of an orientation is the pair table of Appendix C (`tableP_pairTable`):
the background is the table of the orientation that flips every pair, the differences are
`z_s(a) = (σ_a(P_s) - σ_a(Q_s)) / σ_a(C_0)`, and the sites of pair `s` are `site s 0` and
`site s 1`. -/

section PoolExit

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow PwDisj)

variable {n K k : ℕ}

/-- **The model of an orientation in pool units**: the model of `calMdl`, divided by the row's
pool value. -/
noncomputable def calMdlP (G : BipOpenGraph (Fin k) (Fin k)) (r : FinePrelimReady n K k) :
    (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) →
      (Fin r.v2.lay.S.numForeground → Bool) → Fin k → Fin k → ℝ :=
  fun T₀ bank pv e a t => calMdl G r T₀ bank pv e a t / bank a

/-- **The placement of the calibrated exit in pool units**: that of `calPlacement`, with the
model `calMdlP`. -/
noncomputable def calPlacementP (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : CalExitIn n K k) (hk : 0 < k) :
    Placement k 0 (Fin r.v2.lay.S.numForeground × Fin 2) (Fin r.v2.lay.S.numForeground → Bool) :=
  directSwap hk X.acct r.v2.lay.S.C0 [] (calBase r X) (fun s b => atom r.v2.lay.S (.arm s b))
    r.v2.lay.site (fun _ => X.thr) (calMdlP inp.G r)

open Classical in
/-- **The calibrated exit in pool units** (Appendix E and Section F.5): choose an orientation whose
table in pool units predicts progress, install it, and pay a certified plan from `C_0` in the
stock's order. -/
noncomputable def runComparableCalExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : CalExitIn n K k) : RWTree n (PlOutcome k) :=
  if hk : 0 < k then runPlacementOrd inp (calPlacementP inp r X hk) (stockOrder k).symm
  else .pure .declined

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The two placements hold the same pieces. -/
lemma hold_calP (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k)
    (e : Fin r.v2.lay.S.numForeground → Bool) :
    (calPlacementP inp r X hk).hold e = (calPlacement inp r X hk).hold e := rfl

/-- **The calibrated exit in pool units.** As `runCalibratedExit_spec`: every verified outcome
satisfies `AuditPost`, the exit asks at most `(5/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_fine_prelim`, and it returns a verified outcome whenever the placement pays. -/
theorem runCalExitP_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (calPlacementP inp r X hk).Pays V inp hM → ∃ out, o = .done out)
      (runComparableCalExit inp r X) := by
  classical
  have hXv := hX.toValid
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runComparableCalExit
  rw [dite_eq_left hk]
  have hP0 := calPlacement_valid hr hXv hk
  have hP : (calPlacementP inp r X hk).Valid V inp :=
    ⟨hP0.acct_valid, hP0.acct_pos, hP0.pool_pw, hP0.pool_set, hP0.pool_sub, hP0.pieces⟩
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_cal_le hCw hinp hdense hB hc hr hXv hk)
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
          exact frag2_calHold hinp hdense hB hc hr hXv hk c hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_calHold hinp hdense hB hc hr hXv hk c hpay hpwg
          · rw [hg] at hpwg ⊢
            exact frag2_calSaved hinp hdense hB hc hr hXv hk hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * X.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hX.acct_E_len; show 3 * X.acct.E.length ≤ 100; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hk' hM hpay
    exact hpays hM hpay

/-- The pool value of row `a` is its value of `C_0`. -/
lemma bankTrue_calP (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k) (a : Fin k) :
    (calPlacementP inp r X hk).bankTrue V inp a = inp.mval V a r.v2.lay.S.C0.toSet := by
  show inp.mval V a (TK.slotListSet [r.v2.lay.S.C0]) = _
  rw [TK.slotListSet_singleton]

/-- **The model of an orientation in pool units is its table in pool units.** -/
theorem calModelP_eq {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (e : Fin r.v2.lay.S.numForeground → Bool) :
    (calPlacementP inp r X hk).model V inp e = fun a t =>
      gTable V inp ((calPlacementP inp r X hk).hold e) a t / inp.mval V a r.v2.lay.S.C0.toSet := by
  funext a t
  have h := congrFun (congrFun (calModel_eq hr hk hP e) a) t
  rw [← bankTrue_calP r X hk a]
  exact congrArg (· / (calPlacementP inp r X hk).bankTrue V inp a) h

/-- The pair differences in pool units. -/
noncomputable def zC (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) (a : Fin k) : ℝ :=
  ((r.v2.fgRead a s).1 - (r.v2.fgRead a s).2) / inp.mval V a r.v2.lay.S.C0.toSet

/-- The table of orientation `e` in pool units. -/
noncomputable def tableP (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k)
    (e : Fin r.v2.lay.S.numForeground → Bool) (a t : Fin k) : ℝ :=
  gTable V inp ((calPlacementP inp r X hk).hold e) a t / inp.mval V a r.v2.lay.S.C0.toSet

/-- On the graph, the table of `e` is the table of the orientation that flips every pair, minus
the arm moves of the pairs that `e` leaves in place. -/
lemma gTable_hold_flip {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (e : Fin r.v2.lay.S.numForeground → Bool) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    gTable V inp ((calPlacement inp r X hk).hold e) a t =
      gTable V inp ((calPlacement inp r X hk).hold fun _ => true) a t -
        ∑ s, if !e s then armShift r s a t else 0 := by
  have h1 := congrFun (congrFun (calModel_eq hr hk hP e) a) t
  have h2 := congrFun (congrFun (calModel_eq hr hk hP fun _ => true) a) t
  rw [← h1, ← h2]
  show calMdl inp.G r (gTable V inp ((calPlacement inp r X hk).hold fun _ => false))
      ((calPlacement inp r X hk).bankTrue V inp) ((calPlacement inp r X hk).pvTrue V inp) e a t =
    calMdl inp.G r (gTable V inp ((calPlacement inp r X hk).hold fun _ => false))
      ((calPlacement inp r X hk).bankTrue V inp) ((calPlacement inp r X hk).pvTrue V inp)
      (fun _ => true) a t - _
  unfold calMdl
  rw [ite_eq_left hat, ite_eq_left hat, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases e s <;> simp

/-- **In pool units, the table of an orientation is a pair table of Appendix C** on the graph:
the background is the table that flips every pair, and orientation `e` places the pairs that it
leaves in place. -/
theorem tableP_pairTable {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {X : CalExitIn n K k} (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (e : Fin r.v2.lay.S.numForeground → Bool) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    tableP V inp r X hk e a t =
      pairTable (tableP V inp r X hk fun _ => true) (zC V inp r) (fun s => r.v2.lay.site s 0)
        (fun s => r.v2.lay.site s 1) (fun s => !e s) a t := by
  unfold tableP pairTable
  rw [hold_calP, hold_calP, gTable_hold_flip hr hk hP e hat, sub_div, sub_eq_add_neg,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold armShift zC
  cases hes : e s
  · simp only [hes, Bool.not_false, ite_true]
    by_cases h0 : t = r.v2.lay.site s 0 <;> by_cases h1 : t = r.v2.lay.site s 1
    · rw [ite_eq_left h0.symm, ite_eq_left h1.symm, ite_eq_left h0, ite_eq_left h1]; ring
    · rw [ite_eq_left h0.symm, ite_eq_right (Ne.symm h1), ite_eq_left h0, ite_eq_right h1]; ring
    · rw [ite_eq_right (Ne.symm h0), ite_eq_left h1.symm, ite_eq_right h0, ite_eq_left h1]; ring
    · rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1), ite_eq_right h0,
        ite_eq_right h1]; ring
  · simp [hes]

end PoolExit

/-! ## Part 4: Comparable stock in pool units, and the progress of Lemmas C.1 and C.2

Comparable stock bounds every arm within `q b_a` of the median in every row, so a pair moves at
most `2 q c_a` of value (`arm_diff_le`), and each pair has a witness row whose difference is at
least `η b_w`, while the reference row sees none. So every pair has a range of at least `η` in pool
units (`rangeOK_zC`). These are the differences that the stage reads before it chooses the sites
(`zPre_eq_zC`).

The sites of Appendix E at the range `η` (`SiteFacts`) give progress. If the depot is private,
the pairs sit at the fronts of Lemma C.1 with the depot as common back, and the losing bits are
oriented on the table: either at least `m_j ≥ d_j` front incidences of forcing loss `η / (2k)` are
deleted, or the deletion divides the graph (`private_depot_placement`). In an enclosed call the
deleted incidences are active, so `ActivePublicNotRetained` charges them; at a root entrance they
are an ordinary batch of the entrance. If the depot is public, the call is a root entrance, and the
sites of Lemma C.2 give `d_j / 32` forcing losses of `η / (1000 k^2)`, or a division. Either way
some orientation predicts progress at the threshold `thrC k = η / (1000 k^2)` (`calSel`). -/

section Sites

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDensePlacements (modelOK_of_batch modelOK_of_division
  hasForcingLoss_congr c_ord_le_of_le cutoffD_le_maxDeg one_le_cutoffD rootBatch_event
  enclosedBatch_event)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)

variable {n K k : ℕ}

/-- The loss threshold of the calibrated exit in pool units, `η / (1000 k^2)`. -/
noncomputable def thrC (k : ℕ) : ℝ := ηS k / (1000 * (k : ℝ) ^ 2)

open Classical in
/-- **What the sites of Appendix E give at range `η`.** With a private depot, the pairs sit at the
fronts of Lemma C.1 for thresholds at distance `η / (2k)` from every difference, with the depot as
common back. With a public depot, they sit at the sites of Lemma C.2 at range `η`. -/
def SiteFacts [Nonempty (Fin k)] (inp : EnclosedLevelInput n K k) {m : ℕ}
    (z : Fin m → Fin k → ℝ) (site : Fin m → Fin 2 → Fin k) : Prop :=
  (inp.IsPrivateTitle inp.depot ∧ ∃ y : Fin m → ℝ, (∀ s i, ηS k / (2 * k) ≤ |z s i - y s|) ∧
      (∀ s, ∃ i₁ i₂, LastScale.thresholdBits z y s i₁ ≠ LastScale.thresholdBits z y s i₂) ∧
      (∀ s, site s 0 = chooseFronts inp.G (LastScale.thresholdBits z y) s) ∧
      ∀ s, site s 1 = inp.depot) ∨
  (¬ inp.IsPrivateTitle inp.depot ∧
    C2SitesOK inp.G z (ηS k) (fun s => site s 0) (fun s => site s 1))

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- Values in the call's measures agree on a class. -/
lemma mval_cls {a b : Fin k} (h : inp.cls a = inp.cls b) (S : Set ℝ) :
    inp.mval V a S = inp.mval V b S := by
  unfold EnclosedLevelInput.mval EnclosedLevelInput.reader
  rw [h]

/-- The stage's differences, in units of the reserve, are the pool-unit differences. -/
lemma zPre_eq_zC (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (s : Fin r.v2.lay.S.numForeground) (a : Fin k) :
    zPre r.v2.lay.S r.v2.full.sv r.v2.fgRead s a = zC V inp r s a := by
  unfold zPre zC
  congr 1
  rw [bVal_eq_r hinp hr.v2 a, hr.v2.sv_eq a]
  have hW := hinp.mval_pos a
  field_simp

/-- Pool-unit differences agree on a class. -/
lemma zC_cls (hr' : ∀ i s, r.v2.fgRead i s =
      (inp.mval V i (r.v2.lay.S.fgLeft s).toSet, inp.mval V i (r.v2.lay.S.fgRight s).toSet))
    {a b : Fin k} (h : inp.cls a = inp.cls b) (s : Fin r.v2.lay.S.numForeground) :
    zC V inp r s a = zC V inp r s b := by
  unfold zC
  rw [hr' a s, hr' b s]
  simp only
  rw [mval_cls h, mval_cls h, mval_cls h]

/-- **A comparable pair moves at most `2 q c_a` of value.** -/
lemma arm_diff_le (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hcomp : r.v2.lay.S.kind = .comparable) (s : Fin r.v2.lay.S.numForeground) (a : Fin k) :
    |(r.v2.fgRead a s).1 - (r.v2.fgRead a s).2| ≤
      2 * qS k * inp.mval V a r.v2.lay.S.C0.toSet := by
  obtain ⟨-, hfg⟩ := hr.v2.stock_valid.hComparable hcomp
  obtain ⟨hlr, -, -⟩ := hfg s
  obtain ⟨h0, h1⟩ := hlr a
  have hpos := sv_pos hinp hr.v2.sv_eq
  rw [c2Bank_normVal hr.v2.sv_eq hpos] at h0 h1
  rw [hr.v2.P_prec.1] at h0 h1
  rw [bVal_eq_r hinp hr.v2 a] at h0 h1
  have hW := hinp.mval_pos a
  have hd : |inp.mval V a (r.v2.lay.S.fgLeft s).toSet / inp.mval V a inp.W_slot.toSet -
      inp.mval V a (r.v2.lay.S.fgRight s).toSet / inp.mval V a inp.W_slot.toSet| ≤
      2 * qS k * (inp.mval V a r.v2.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet) := by
    calc _ ≤ |inp.mval V a (r.v2.lay.S.fgLeft s).toSet / inp.mval V a inp.W_slot.toSet -
            r.v2.lay.S.wMedian a| + |inp.mval V a (r.v2.lay.S.fgRight s).toSet /
              inp.mval V a inp.W_slot.toSet - r.v2.lay.S.wMedian a| := by
          rw [abs_sub_comm (inp.mval V a (r.v2.lay.S.fgRight s).toSet /
            inp.mval V a inp.W_slot.toSet)]
          exact abs_sub_le _ _ _
      _ ≤ _ := by linarith
  rw [hr.v2.fgRead_eq a s]
  simp only
  rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hd
  have e : 2 * qS k * (inp.mval V a r.v2.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet) *
      inp.mval V a inp.W_slot.toSet = 2 * qS k * inp.mval V a r.v2.lay.S.C0.toSet := by
    field_simp
  linarith

/-- **Every comparable pair has a range of at least `η` in pool units.** -/
theorem rangeOK_zC (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i) :
    RangeOK (zC V inp r) (ηS k) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  refine ⟨by rw [ηS]; exact yp_pos hk _, fun s => ?_⟩
  obtain ⟨-, hfg⟩ := hr.v2.stock_valid.hComparable hcomp
  obtain ⟨-, hw, -⟩ := hfg s
  set w := r.v2.lay.S.fgWitness s
  have hpos := sv_pos hinp hr.v2.sv_eq
  rw [c2Bank_normVal hr.v2.sv_eq hpos, c2Bank_normVal hr.v2.sv_eq hpos, hr.v2.P_prec.2.1] at hw
  -- the reference row sees no difference
  obtain ⟨hL, hR⟩ := hr.v2.stock_valid.hFgRef s
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq hpos] at hL
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq hpos] at hR
  have hWr := hinp.mval_pos inp.r_ref
  have hz0 : zC V inp r s inp.r_ref = 0 := by
    unfold zC
    rw [hr.v2.fgRead_eq]
    simp only
    have e0 := (div_eq_iff hWr.ne').mp hL
    have e1 := (div_eq_iff hWr.ne').mp hR
    rw [e0, e1, sub_self, zero_div]
  -- the witness row sees at least `η` reserves
  have hWw := hinp.mval_pos w
  have hb := hbpos w
  have hC0 : 0 < inp.mval V w r.v2.lay.S.C0.toSet := by
    have := bVal_eq_r hinp hr.v2 w
    rw [this] at hb
    exact (div_pos_iff_of_pos_right hWw).mp hb
  have hzw : ηS k ≤ |zC V inp r s w| := by
    unfold zC
    rw [hr.v2.fgRead_eq]
    simp only
    rw [bVal_eq_r hinp hr.v2 w, ← sub_div, abs_div, abs_of_pos hWw] at hw
    rw [abs_div, abs_of_pos hC0, le_div_iff₀ hC0]
    have h2 := (le_div_iff₀ hWw).mp hw
    have e : ηS k * (inp.mval V w r.v2.lay.S.C0.toSet / inp.mval V w inp.W_slot.toSet) *
        inp.mval V w inp.W_slot.toSet = ηS k * inp.mval V w r.v2.lay.S.C0.toSet := by
      field_simp
    linarith
  rcases le_or_gt 0 (zC V inp r s w) with hp | hn
  · refine ⟨inp.r_ref, w, ?_⟩
    rw [hz0, sub_zero]; rwa [abs_of_nonneg hp] at hzw
  · refine ⟨w, inp.r_ref, ?_⟩
    rw [hz0, zero_sub]; rwa [abs_of_neg hn] at hzw

/-- A comparable stock has `m_j ≥ d_j` pairs. -/
lemma cutoffD_le_numFg {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hcomp : r.v2.lay.S.kind = .comparable) :
    GlobalComplexity.cutoffD K inp.j ≤ r.v2.lay.S.numForeground := by
  obtain ⟨-, -, hnf, -⟩ := hr.v2.stock_valid.hNonemptyCutoff (by rw [hcomp]; decide)
  rw [hnf, hr.v2.P_m]
  exact OracleEncBotFull.cutoffD_le_stockM K inp.j

end Sites

section Select

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDensePlacements (modelOK_of_batch modelOK_of_division
  hasForcingLoss_congr c_ord_le_of_le cutoffD_le_maxDeg one_le_cutoffD rootBatch_event
  enclosedBatch_event)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- An enclosed call has a private depot. -/
lemma private_of_encl (hinp : inp.Valid j₀ V) (hencl : j₀ < inp.j) :
    inp.IsPrivateTitle inp.depot := by
  intro a b ha hb
  have h := (hinp.depot_private hencl).1
  rw [h a ha, h b hb]

/-- The thresholds of the two lemmas are above `thrC k`. -/
lemma thrC_le (hk : 1 ≤ k) : thrC k ≤ ηS k / (2 * k) := by
  unfold thrC
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hη : 0 < ηS k := by unfold ηS; exact yp_pos hk _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) * k ≤ 1000 * k ^ 2 := by nlinarith
  nlinarith

/-- **Some orientation predicts progress** (Lemmas C.1 and C.2 at the sites of Appendix E). If the
pairs sit at the sites of Appendix E at range `η`, then at a threshold of at most `η / (1000 k^2)`
some orientation's table in pool units predicts progress: a batch of forcing losses that the
level charges (an ordinary batch of a root entrance, or active deletions of an enclosed call), or
a division. -/
theorem calSel (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k} (hk : 0 < k)
    (hP : (calPlacement inp r X hk).Valid V inp) (hM : inp.G.perfectMatchings.Nonempty)
    (hcomp : r.v2.lay.S.kind = .comparable)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    [Nonempty (Fin k)] (hs : SiteFacts inp (zC V inp r) r.v2.lay.site) (hthr : X.thr ≤ thrC k) :
    ∃ e, ModelOK inp hM (tableP V inp r X hk e) X.thr := by
  classical
  have hk1 : 1 ≤ k := hk
  have hm := cutoffD_le_numFg hr hcomp
  have hd1 := one_le_cutoffD hinp hdense
  set z := zC V inp r with hz
  set base := tableP V inp r X hk fun _ => true with hbase
  have hagree : ∀ (e : Fin r.v2.lay.S.numForeground → Bool) a t, (a, t) ∈ inp.G.edges →
      pairTable base z (fun s => r.v2.lay.site s 0) (fun s => r.v2.lay.site s 1) e a t =
        tableP V inp r X hk (fun s => !e s) a t := by
    intro e a t hat
    rw [tableP_pairTable hr hk hP (fun s => !e s) hat]
    simp only [Bool.not_not]
    rfl
  have hηpos : 0 < ηS k := by unfold ηS; exact yp_pos hk1 _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  rcases hs with ⟨hpriv, y, hGap, hNonconst, hfront, hback⟩ | ⟨hpub, hC2⟩
  · -- Lemma C.1 with the private depot as common back
    set bits := LastScale.thresholdBits z y with hbits
    set front := chooseFronts inp.G bits with hfront'
    have hs0 : (fun s => r.v2.lay.site s 0) = front := funext hfront
    have hs1 : (fun s => r.v2.lay.site s 1) = fun _ => inp.depot := funext hback
    set u₀ := hM.choose.symm inp.depot with hu₀def
    have hu₀ : (u₀, inp.depot) ∈ inp.G.edges := by
      have h := (BipOpenGraph.mem_perfectMatchings.mp hM.choose_spec) u₀
      rw [hu₀def, Equiv.apply_symm_apply] at h
      exact h
    have hDepot : ∀ s u, u ∈ inp.G.readers inp.depot → |z s u - z s u₀| ≤ 0 := by
      intro s u hu
      rw [hz, zC_cls hr.v2.fgRead_eq (hpriv u u₀ (BipOpenGraph.mem_readers.mp hu) hu₀) s,
        sub_self, abs_zero]
    have hα : (0 : ℝ) < ηS k / (2 * k) := by positivity
    obtain ⟨e', M, -, -, hdel, hcount⟩ := LastScale.private_depot_placement inp.G hM base z y
      (fun s => z s u₀) inp.depot hGap hDepot hα hNonconst
    set B := deletedFrontEdges inp.G bits front (fun s => !e' s) with hB
    have hag' : ∀ a t, (a, t) ∈ inp.G.edges →
        pairTable base z front (fun _ => inp.depot) e' a t =
          tableP V inp r X hk (fun s => !e' s) a t := by
      intro a t hat
      rw [← hs0, ← hs1]
      exact hagree e' a t hat
    have hthrα : X.thr ≤ ηS k / (2 * k) := hthr.trans (thrC_le hk1)
    have hloss : ∀ x ∈ B, inp.G.HasForcingLossAtLeast hM
        (tableP V inp r X hk fun s => !e' s) X.thr x.1 x.2 := by
      intro x hx
      have h1 := (hdel x hx).1
      rw [sub_zero] at h1
      exact LastScale.hasForcingLossAtLeast_mono' hthrα
        ((hasForcingLoss_congr hM hag' _ x.1 x.2).mp h1)
    refine ⟨fun s => !e' s, ?_⟩
    rcases hcount with hcard | hdiv
    · have hm0 : 0 < r.v2.lay.S.numForeground := lt_of_lt_of_le hd1 hm
      have hne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hm0 hcard)
      refine modelOK_of_batch hM (Finset.filter_subset _ _) hne hloss fun G'' _ hout => ⟨inp.j,
        le_rfl, ?_⟩
      rcases hroute with hroot | ⟨hencl, hpubR⟩
      · exact rootBatch_event hinp hdense (hrootSparse hroot) (B := B) (fun x hx =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, hout x hx⟩)
          (c_ord_le_of_le (hm.trans hcard))
      · refine enclosedBatch_event hinp hdense hencl hpubR (fun x hx => ?_) hout
          (c_ord_le_of_le (hm.trans hcard))
        have hxG : x ∈ inp.G.edges := (Finset.mem_filter.mp hx).1
        exact OracleEncBotFull.active_of_separated inp
          (fun a b hab s => zC_cls hr.v2.fgRead_eq hab s) hxG (hdel x hx).2.1 (hdel x hx).2.2
    · refine modelOK_of_division hinp hM hdiv fun x hx => ?_
      unfold keptGraph at hx
      rw [BipOpenGraph.mem_retainedGraph_edges] at hx
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
      exact ⟨hx.1, fun hD => hx.2 (hloss x hD)⟩
  · -- Lemma C.2 at a root entrance
    have hroot : j₀ = inp.j := by
      rcases hroute with h | ⟨hencl, -⟩
      · exact h
      · exact absurd (private_of_encl hinp hencl) hpub
    obtain ⟨e', hcase⟩ := hC2 hM base
    set h := ηS k / (1000 * (k : ℝ) ^ 2) with hh
    set B := inp.G.edges.filter fun p => inp.G.HasForcingLossAtLeast hM
      (pairTable base z (fun s => r.v2.lay.site s 0) (fun s => r.v2.lay.site s 1) e') h p.1 p.2
      with hB
    have hloss : ∀ x ∈ B, inp.G.HasForcingLossAtLeast hM
        (tableP V inp r X hk fun s => !e' s) X.thr x.1 x.2 := by
      intro x hx
      exact LastScale.hasForcingLossAtLeast_mono' hthr
        ((hasForcingLoss_congr hM (hagree e') h x.1 x.2).mp (Finset.mem_filter.mp hx).2)
    refine ⟨fun s => !e' s, ?_⟩
    rcases hcase with hcard | hdiv
    · have hmin : GlobalComplexity.cutoffD K inp.j ≤
          min r.v2.lay.S.numForeground (Finset.univ.sup inp.G.buyerDeg) :=
        le_min hm (cutoffD_le_maxDeg hinp hdense)
      have h32 : GlobalComplexity.cutoffD K inp.j ≤ 32 * B.card := hmin.trans hcard
      have hne : B.Nonempty := by rw [← Finset.card_pos]; omega
      refine modelOK_of_batch hM (Finset.filter_subset _ _) hne hloss fun G'' _ hout =>
        ⟨inp.j, le_rfl, rootBatch_event hinp hdense (hrootSparse hroot) (B := B) (fun x hx =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, hout x hx⟩) ?_⟩
      have h1 : (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ 32 * (B.card : ℝ) := by exact_mod_cast h32
      have h0 : (0 : ℝ) ≤ GlobalComplexity.cutoffD K inp.j := Nat.cast_nonneg _
      unfold TK.c_ord_trial
      nlinarith
    · refine modelOK_of_division hinp hM hdiv fun x hx => ?_
      unfold keptGraph at hx
      rw [BipOpenGraph.mem_retainedGraph_edges] at hx
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
      refine ⟨hx.1, fun hl => hx.2 ?_⟩
      exact LastScale.hasForcingLossAtLeast_mono' hthr
        ((hasForcingLoss_congr hM (hagree e') h x.1 x.2).mp hl)

end Select

/-! ## Part 5: Every progress orientation has a certified plan, and the exit pays

Comparable pairs move little: flipping a pair moves at most `2 |σ_a(P_s) - σ_a(Q_s)| ≤ 4 q c_a`
of value at each title (`abs_armShift_le`), so every orientation's table in pool units is within
`4 m q` of the saved table (`tableP_close`). We want the saved table to have a cheap matching, so
we ask that the exit's account holds `C_0` without refunds and has shortfall at most `t₀ c_a` with
`16 k^2 t₀ ≤ 1`. Then every orientation has a matching of shortfall at most `t₀ + 8 m q` in pool
units, and the minimum subsidies of Section A.1 certify a plan for every orientation whose table
predicts progress at `thrC k` (`calPlan`). Together with `calSel` the placement pays
(`calPaysP`), so the exit always returns a verified outcome (`runComparableCalExit_spec`). -/

section Plan

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_le_one ypow_anti
  ypow_def k_mul_y)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- On the graph, the table of `e` is the saved table plus the arm moves of the pairs it flips. -/
lemma gTable_hold_add {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (e : Fin r.v2.lay.S.numForeground → Bool) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    gTable V inp ((calPlacement inp r X hk).hold e) a t =
      gTable V inp ((calPlacement inp r X hk).hold fun _ => false) a t +
        ∑ s, if e s then armShift r s a t else 0 := by
  have h1 := congrFun (congrFun (calModel_eq hr hk hP e) a) t
  rw [← h1]
  show calMdl inp.G r (gTable V inp ((calPlacement inp r X hk).hold fun _ => false))
      ((calPlacement inp r X hk).bankTrue V inp) ((calPlacement inp r X hk).pvTrue V inp) e a t = _
  unfold calMdl
  rw [ite_eq_left hat]

/-- Flipping a pair moves at most twice its difference at each title. -/
lemma abs_armShift_le (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) (a t : Fin k) :
    |armShift r s a t| ≤ 2 * |(r.v2.fgRead a s).1 - (r.v2.fgRead a s).2| := by
  unfold armShift
  have h0 := abs_nonneg ((r.v2.fgRead a s).1 - (r.v2.fgRead a s).2)
  have e : |(r.v2.fgRead a s).2 - (r.v2.fgRead a s).1| =
      |(r.v2.fgRead a s).1 - (r.v2.fgRead a s).2| := abs_sub_comm _ _
  refine (abs_add_le _ _).trans ?_
  split_ifs <;> simp only [abs_zero, e] <;> linarith

/-- The pool value of every row is positive when every row values `C_0` positively. -/
lemma C0_pos (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i) (a : Fin k) : 0 < inp.mval V a r.v2.lay.S.C0.toSet := by
  have hb := hbpos a
  rw [bVal_eq_r hinp hr.v2 a] at hb
  exact (div_pos_iff_of_pos_right (hinp.mval_pos a)).mp hb

/-- **Every orientation stays within `4 m q` of the saved table in pool units.** -/
lemma tableP_close (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {X : CalExitIn n K k} (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (e : Fin r.v2.lay.S.numForeground → Bool) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    |tableP V inp r X hk (fun _ => false) a t - tableP V inp r X hk e a t| ≤
      4 * r.v2.lay.S.numForeground * qS k := by
  have hb := C0_pos hinp hr hbpos a
  set b := inp.mval V a r.v2.lay.S.C0.toSet with hbdef
  unfold tableP
  rw [hold_calP, hold_calP, gTable_hold_add hr hk hP e hat, ← sub_div, abs_div, abs_of_pos hb,
    div_le_iff₀ hb]
  have hsum : |∑ s, (if e s then armShift r s a t else 0)| ≤
      ∑ _s : Fin r.v2.lay.S.numForeground, 4 * qS k * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have h1 := abs_armShift_le r s a t
    have h2 := arm_diff_le hinp hr hcomp s a
    have hq : 0 ≤ qS k := by unfold qS; exact (yp_pos (by omega) _).le
    split_ifs
    · linarith
    · rw [abs_zero]; positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e1 : gTable V inp ((calPlacement inp r X hk).hold fun _ => false) a t -
      (gTable V inp ((calPlacement inp r X hk).hold fun _ => false) a t +
        ∑ s, if e s then armShift r s a t else 0) =
      -∑ s, if e s then armShift r s a t else 0 := by ring
  rw [e1, abs_neg]
  linarith

/-- A row's shortfall is at most `x` once every neighbour trails its match by at most `x`. -/
lemma rowShortfall_le_of {G : BipOpenGraph (Fin k) (Fin k)} {A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} (hM : G.IsPerfectMatching M) {a : Fin k} {x : ℝ}
    (h : ∀ l, (a, l) ∈ G.edges → A a l - A a (M a) ≤ x) : G.rowShortfall A M a ≤ x := by
  have hne : (G.neighbors a).Nonempty := ⟨M a, G.mem_neighbors.mpr (hM a)⟩
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  exact Finset.sup'_le hne _ fun l hl => h l (G.mem_neighbors.mp hl)

/-- The saved table is the account's table on the graph. -/
lemma gTable_saved {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
    {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) (hk : 0 < k) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    gTable V inp ((calPlacement inp r X hk).hold fun _ => false) a t =
      inp.score V X.acct.grants a t := by
  have hperm : ((calPlacement inp r X hk).hold (fun _ => false) t).Perm
      (placedL (flipLay r.v2.lay fun _ => false) X.dst t ++ (X.recut t ++ X.Xe t)) :=
    hold_perm r.v2.lay X.dst (fun t => X.recut t ++ X.Xe t) (fun _ => false) t
  rw [flipLay_false, ← congrFun hX.acct_grants t] at hperm
  unfold gTable EnclosedLevelInput.score
  rw [ite_eq_left hat, OracleDenseAuditG3.slotListSet_perm hperm]

/-- A held chart without refunds promises nothing. -/
lemma refundVal_zero {E : List (TK.WeightedSlot (Fin k))} (hE0 : ∀ e ∈ E, ∀ l, e.refund l = 0)
    (v : CakeValuation) (l : Fin k) : TK.wslotRefundVal v E l = 0 := by
  unfold TK.wslotRefundVal
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [hE0 e he l, zero_mul]

/-- `k^3 N^{-3} = 10^{-9}`. -/
lemma k3_ypow3 (hk : 1 ≤ k) : (k : ℝ) ^ 3 * ypow k 3 = 1 / 10 ^ 9 := by
  rw [← ypow_def, ← mul_pow, k_mul_y hk]; norm_num

/-- The floor of a plan is far below the threshold: `k N^{-2000} ≤ η / (1000 k^2)`. -/
lemma floor_le_thrC (hk : 1 ≤ k) : (k : ℝ) * ypow k 2000 ≤ thrC k := by
  unfold thrC ηS
  rw [← ypow_eq_yp]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  have e1 : ypow k 2000 = ypow k 1411 * (ypow k 3 * ypow k 586) := by
    rw [← ypow_add' k (show 3 + 586 = 589 by norm_num), ← ypow_add' k (show 1411 + 589 = 2000 by norm_num)]
  rw [e1]
  have h3 := k3_ypow3 hk
  have h586 := ypow_le_one hk 586
  have hy := (ypow_pos hk 1411).le
  have h586' := (ypow_pos hk 586).le
  have e2 : (k : ℝ) * (ypow k 1411 * (ypow k 3 * ypow k 586)) * (1000 * (k : ℝ) ^ 2) =
      1000 * ((k : ℝ) ^ 3 * ypow k 3) * ypow k 1411 * ypow k 586 := by ring
  rw [e2, h3]
  nlinarith

/-- `64 k^2 m q ≤ 1/2` for `m ≤ k`. -/
lemma mq_small (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ k) : 64 * (k : ℝ) ^ 2 * (m * qS k) ≤ 1 / 2 := by
  unfold qS
  rw [← ypow_eq_yp]
  have hmR : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h3 := k3_ypow3 hk
  have e1 : ypow k 498 = ypow k 3 * ypow k 495 := ypow_add' k (by norm_num)
  rw [e1]
  have h495 := ypow_le_one hk 495
  have hp3 := (ypow_pos hk 3).le
  have hp495 := (ypow_pos hk 495).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k : ℝ) ^ 2 * (m * (ypow k 3 * ypow k 495)) ≤ (k : ℝ) ^ 3 * ypow k 3 := by
    have : (m : ℝ) * (ypow k 3 * ypow k 495) ≤ k * ypow k 3 := by
      calc (m : ℝ) * (ypow k 3 * ypow k 495) ≤ k * (ypow k 3 * 1) := by
            apply mul_le_mul hmR (mul_le_mul_of_nonneg_left h495 hp3) (by positivity) hk0
        _ = k * ypow k 3 := by ring
    calc (k : ℝ) ^ 2 * (m * (ypow k 3 * ypow k 495)) ≤ (k : ℝ) ^ 2 * (k * ypow k 3) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (k : ℝ) ^ 3 * ypow k 3 := by ring
  rw [h3] at h1
  nlinarith

/-- **Every progress orientation has a certified plan.** If the exit's account holds `C_0`
without refunds and has shortfall at most `t₀ c_a` with `16 k^2 t₀ ≤ 1`, then every orientation
whose table in pool units predicts progress at `thrC k` has a plan certified on its table. -/
theorem calPlan (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) (hk : 0 < k)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hthr : X.thr = thrC k) (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet)
    (hM : inp.G.perfectMatchings.Nonempty) (e : Fin r.v2.lay.S.numForeground → Bool)
    (hmod : ModelOK inp hM (tableP V inp r X hk e) X.thr) :
    ∃ pl : LPlan k, LCert inp ((calPlacementP inp r X hk).bankTrue V inp) pl ∧
      pl.sc = gTable V inp ((calPlacementP inp r X hk).hold e) := by
  classical
  have hk1 : 1 ≤ k := hk
  have hP := calPlacement_valid hr hX.toValid hk
  set T := tableP V inp r X hk e with hT
  obtain ⟨hfew, hprog⟩ := hmod
  set G'' := keptGraph inp hM T X.thr with hG''
  set D := inp.G.edges \ G''.edges with hD
  have hsub : G''.edges ⊆ inp.G.edges := keptGraph_sub hM _ _
  have hDne : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have := Finset.card_le_card hne
    unfold BipOpenGraph.numEdges at hfew
    omega
  have hGD : (⟨inp.G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)) = G'' :=
    bip_eq (Finset.sdiff_sdiff_eq_self hsub)
  have hsc_eq : (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
      (calPlacementP inp r X hk).bankTrue V inp a) = T := by
    funext a l
    rw [bankTrue_calP]
    rfl
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
        (calPlacementP inp r X hk).bankTrue V inp a) X.thr i l := by
    intro i l hil
    rw [hsc_eq]
    obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
    by_contra hno
    exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
  -- the account's matching is a perfect matching of the graph
  have hacct := hX.acct_valid
  have hM₀ : inp.G.IsPerfectMatching X.acct.M_acct := fun a => hacct.G_div_sub (hacct.matching a)
  -- every orientation has a cheap matching in pool units
  have hnf : r.v2.lay.S.numForeground ≤ k := by
    obtain ⟨-, -, hnf, -⟩ := hr.v2.stock_valid.hNonemptyCutoff (by rw [hcomp]; decide)
    rw [hnf]; exact hr.v2.P_m_le.2
  have hshort' : ∀ a, inp.G.rowShortfall
      (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
        (calPlacementP inp r X hk).bankTrue V inp a) X.acct.M_acct a ≤
        t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k) := by
    intro a
    rw [hsc_eq]
    have hsaved : inp.G.rowShortfall (tableP V inp r X hk fun _ => false) X.acct.M_acct a ≤ t₀ := by
      refine rowShortfall_le_of hM₀ fun l hl => ?_
      have hb := C0_pos hinp hr hbpos a
      unfold tableP
      rw [hold_calP, gTable_saved hX hk hl, gTable_saved hX hk (hM₀ a), ← sub_div,
        div_le_iff₀ hb]
      have h1 := inp.G.sub_le_rowShortfall (X.acct.effScore V inp) X.acct.M_acct hl
      unfold EnclosedAccount.effScore at h1
      rw [refundVal_zero hE0, refundVal_zero hE0, add_zero, add_zero] at h1
      exact h1.trans (hshort a)
    have hc := rowShortfall_le_of_close (fun a t hat =>
      tableP_close hinp hr hk hP hcomp hbpos e hat) hM₀ a
    linarith
  have hq0 : 0 ≤ qS k := by unfold qS; exact (yp_pos hk1 _).le
  have ht0 : 0 ≤ t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k) := by positivity
  have ht : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k)) ≤ 1 := by
    have h1 := mq_small hk1 hnf
    nlinarith
  have hη : (k : ℝ) * ypow k 2000 ≤ X.thr := by rw [hthr]; exact floor_le_thrC hk1
  have hprog' : Progress inp ⟨inp.G.edges \ D⟩ := by rw [hGD]; exact hprog
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp Finset.sdiff_subset hDne hη hloss hM₀ ht0 ht
    hshort' hprog'
  exact ⟨pl, hcert, hsc⟩

end Plan

section PaysSpec

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_le_one)

variable {n K k : ℕ}

/-- **What a ready hand-off records of its sites**: whenever the stock is not equal, its
calibration did not fail, and every pair has range `η` in units of the reserve, the pairs sit at
the sites of Appendix E at range `η` (`SiteFacts`). -/
def SitesReady (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) : Prop :=
  ∀ hk : 1 ≤ k, ¬ (r.lay.S.kind = .equal ∨ CalFailed r.lay.S (r.zHost, r.cal)) →
    RangeOK (zPre r.lay.S r.full.sv r.fgRead) (ηS k) →
    @SiteFacts n K k ⟨⟨0, hk⟩⟩ inp _ (zPre r.lay.S r.full.sv r.fgRead) r.lay.site

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- For comparable stock with a positive reserve in every row, the recorded sites are those of
Appendix E for the pool-unit differences. -/
theorem siteFacts_of_ready (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) (hcomp : r.v2.lay.S.kind = .comparable)
    (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i) (hs : SitesReady inp r.v2) (hk : 1 ≤ k) :
    @SiteFacts n K k ⟨⟨0, hk⟩⟩ inp _ (zC V inp r) r.v2.lay.site := by
  have hz : zPre r.v2.lay.S r.v2.full.sv r.v2.fgRead = zC V inp r :=
    funext fun s => funext fun a => zPre_eq_zC hinp hr s a
  have hne : ¬ (r.v2.lay.S.kind = .equal ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) := by
    rintro (h | ⟨h, -⟩) <;> rw [hcomp] at h <;> exact absurd h (by decide)
  have h := hs hk hne (by rw [hz]; exact rangeOK_zC hinp hr hcomp hbpos)
  rw [hz] at h
  exact h

/-- **The comparable calibrated exit pays.** For comparable stock with a positive reserve in every
row, at the sites of Appendix E, at the threshold `thrC k`, and for an account that holds `C_0`
without refunds and has shortfall at most `t₀ c_a` with `16 k^2 t₀ ≤ 1`, the placement in pool
units pays: the reference row holds the pool, some orientation predicts progress (`calSel`), and
every such orientation has a certified plan (`calPlan`). -/
theorem calPaysP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : SitesReady inp r.v2) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet) :
    (calPlacementP inp r X hk).Pays V inp hM := by
  have hk1 : 1 ≤ k := hk
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hP := calPlacement_valid hr hX.toValid hk
  have hmodel : ∀ e, (calPlacementP inp r X hk).model V inp e = tableP V inp r X hk e :=
    fun e => calModelP_eq hr hk hP e
  have hsf := siteFacts_of_ready hinp hr hcomp hbpos hs hk1
  refine ⟨?_, ?_, fun e he => ?_⟩
  · show ypow k 40 * (calPlacementP inp r X hk).bankTrue V inp inp.r_ref ≤
      inp.mval V inp.r_ref r.v2.lay.S.C0.toSet
    rw [bankTrue_calP]
    have h0 : 0 ≤ inp.mval V inp.r_ref r.v2.lay.S.C0.toSet := (V _).val_nonneg _
    have h1 := ypow_le_one hk1 40
    nlinarith
  · obtain ⟨e, he⟩ := calSel hinp hdense hr hk hP hM hcomp hroute hrootSparse hsf (le_of_eq hthr)
    exact ⟨e, by rw [hmodel]; exact he⟩
  · rw [hmodel] at he
    exact calPlan hinp hr hX hk hcomp hbpos hthr hE0 ht₀ ht₀s hshort hM e he

/-- **The comparable calibrated exit always returns a verified outcome.** Under the hypotheses of
`calPaysP`, `runComparableCalExit` asks at most `(5/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_fine_prelim` and returns `.done out` for an outcome `out` with the guarantee of the
audit: verified, its grants satisfy the extended invariant at level `j`, and an account holds at
most `divSlotCap K j` slots. It never declines. -/
theorem runComparableCalExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : SitesReady inp r.v2) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runComparableCalExit inp r X) := by
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  refine (runCalExitP_spec hCw hinp hdense hB hc hr hX).mono fun o q ⟨hq, hpost, hpays⟩ =>
    ⟨hq, ?_⟩
  obtain ⟨out, hout⟩ := hpays hk hM (calPaysP hinp hdense hr hX hk hM hcomp hbpos hroute
    hrootSparse hs hthr hE0 ht₀ ht₀s hshort)
  exact ⟨out, hout, hpost out hout⟩

/-- The shortfall allowance `N^{-400}` of the prompt meets `16 k^2 t₀ ≤ 1`. -/
lemma ypow400_ok (hk : 1 ≤ k) : 16 * (k : ℝ) ^ 2 * ypow k 400 ≤ 1 := by
  have e : ypow k 400 = ypow k 3 * ypow k 397 :=
    OracleDenseAuditF5.ypow_add' k (by norm_num)
  have h3 := k3_ypow3 hk
  have h397 := ypow_le_one hk 397
  have hp3 := (OracleDenseAuditF5.ypow_pos hk 3).le
  have hp397 := (OracleDenseAuditF5.ypow_pos hk 397).le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) ^ 2 * ypow k 3 ≤ (k : ℝ) ^ 3 * ypow k 3 := by
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hp3
  rw [e]
  nlinarith

end PaysSpec

/-! ## Part 6: The sites of Appendix E at a fixed range, and the stage that records them

`OracleDensePrelimV2.appESites` chooses its sites at a range `g` picked by `Classical.choose` among
all ranges that every pair has. That `g` may be arbitrarily small, and the forcing losses of
Lemmas C.1 and C.2 are proportional to it, so no threshold above the floor `k N^{-2000}` of a
certified plan is guaranteed to see them. We want the losses at a known scale, so we fix the range
at `η` (`appESitesC`). Every comparable pair has this range (`rangeOK_zC`), and so does every fine
pair. The rule satisfies `SiteFacts` whenever it applies (`appESitesC_spec`), and the
preliminary stage with this rule (`runDenseFinePrelimC`) has the guarantees of
`runDenseFinePrelim` and records the sites (`SitesReady`) of every ready hand-off
(`runDenseFinePrelimC_spec`). -/

section RuleC

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

open Classical in
/-- **The sites of Appendix E at the range `η`.** -/
noncomputable def appESitesC : SiteRule n K k := fun inp hk S sv fg zc =>
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  if S.kind = .equal ∨ CalFailed S zc then fun _ _ => depot₀ inp
  else if hg : RangeOK (zPre S sv fg) (ηS k) then
    if inp.IsPrivateTitle inp.depot then
      fun s b => if b = 0 then
          chooseFronts inp.G (LastScale.thresholdBits (zPre S sv fg)
            (OracleDensePlacements.exists_threshold hg.1 hg.2).choose) s
        else inp.depot
    else if h2 : ∃ s₁ s₂ : Fin S.numForeground → Fin k,
        C2SitesOK inp.G (zPre S sv fg) (ηS k) s₁ s₂ then
      fun s b => if b = 0 then h2.choose s else h2.choose_spec.choose s
    else fun _ _ => depot₀ inp
  else fun _ _ => depot₀ inp

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The rule places the pairs at the sites of Appendix E at range `η`** whenever the stock is
not equal, its calibration did not fail, and every pair has range `η`. -/
theorem appESitesC_spec (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk))
    (sv : Fin k → ℝ) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (hne : ¬ (S.kind = .equal ∨ CalFailed S zc)) (hg : RangeOK (zPre S sv fg) (ηS k)) :
    @SiteFacts n K k ⟨⟨0, hk⟩⟩ inp _ (zPre S sv fg) (appESitesC inp hk S sv fg zc) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_cases hpriv : inp.IsPrivateTitle inp.depot
  · have hy := OracleDensePlacements.exists_threshold hg.1 hg.2
    have e : appESitesC inp hk S sv fg zc = fun s b => if b = 0 then
        chooseFronts inp.G (LastScale.thresholdBits (zPre S sv fg) hy.choose) s else inp.depot := by
      unfold appESitesC
      dsimp only
      rw [ite_eq_right hne, dite_eq_left hg, ite_eq_left hpriv]
    rw [e]
    exact Or.inl ⟨hpriv, hy.choose, hy.choose_spec.1, hy.choose_spec.2, fun s => rfl,
      fun s => rfl⟩
  · have h2 := exists_C2SitesOK hinp hg
    have e : appESitesC inp hk S sv fg zc = fun s b => if b = 0 then h2.choose s
        else h2.choose_spec.choose s := by
      unfold appESitesC
      dsimp only
      rw [ite_eq_right hne, dite_eq_left hg, ite_eq_right hpriv, dite_eq_left h2]
    rw [e]
    exact Or.inr ⟨hpriv, h2.choose_spec.choose_spec⟩

/-- **Every ready hand-off of the stock stage with the rule `appESitesC` records its sites.** -/
theorem leaves_sitesC (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    Leaves (fun out : V2Outcome n K k => ∀ r, out = .ready r → SitesReady inp r)
      (stockStageV2 inp appESitesC hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure fun r h => by cases h
  | inr S =>
      unfold reserveStageV2
      dsimp only
      split_ifs with hx
      · exact .pure fun r h => by cases h
      · refine (Leaves.triv _).bind fun fgC _ => (Leaves.triv _).bind fun zc _ => ?_
        unfold layoutStageV2
        refine (Leaves.triv _).bind fun sg0 _ => (Leaves.triv _).bind fun sg1 _ =>
          (Leaves.triv _).bind fun depT _ => (Leaves.triv _).bind fun baseC _ =>
            (Leaves.triv _).bind fun res _ => ?_
        cases res with
        | some τ => exact .pure fun r h => by cases h
        | none =>
            refine (Leaves.triv _).bind fun vWs _ => ?_
            unfold afterTestsV2
            split_ifs
            · exact .pure fun r h => by cases h
            · refine (Leaves.triv _).bind fun R0 _ => (Leaves.triv _).map fun R1 _ => ?_
              intro r hr
              cases hr
              intro hk' hne hg
              exact appESitesC_spec hinp hk S sv _ zc hne hg

open Classical in
/-- **The preliminary stage of a dense level with the sites of Appendix E at range `η`**:
`runDenseFinePrelim` with the rule `appESitesC`. -/
noncomputable def runDenseFinePrelimC (inp : EnclosedLevelInput n K k) :
    RWTree n (FinePrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitV2 inp sv then (stockStageV2 inp appESitesC hk sv).map (finePost inp)
      else (payTreeF inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

/-- The two free discrepancies keep the record of the sites. -/
lemma finePost_sites {r : PrelimV2Ready n K k} (h : SitesReady inp r) :
    ∀ r', finePost inp (.ready r) = .ready r' → SitesReady inp r'.v2 := by
  classical
  intro r' hr'
  unfold finePost at hr'
  dsimp only at hr'
  split_ifs at hr'
  cases hr'
  exact h

/-- **The specification of the stage with the rule `appESitesC`.** As `runDenseFinePrelim_spec`:
at most `(30/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`, `AuditPost` on
every verified outcome, `FinePrelimReady.Valid` on a ready hand-off, and in addition a ready
hand-off records the sites of Appendix E at range `η` (`SitesReady`). -/
theorem runDenseFinePrelimC_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp blk ∧ ∀ r, out = .ready r → SitesReady inp r.v2)
      (runDenseFinePrelimC inp) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hCw' : C_w_prelim_v2 ≤ C_w := C_w_v2_le_fine.trans hCw
  have hCw2 : C_w_c2 ≤ C_w := C_w_c2_le_v2.trans hCw'
  suffices hs : SpecDep V (fun out q => q ≤ v2Budget inp ∧ out.Valid C_w j₀ V inp blk ∧
      ∀ r, out = .ready r → SitesReady inp r.v2) (runDenseFinePrelimC inp) by
    exact hs.mono fun out q ⟨hq, hv, hsr⟩ => ⟨v2Budget_le hCw' hinp hdense hq, hv, hsr⟩
  unfold runDenseFinePrelimC
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (OracleDenseFinePrelim.specDep_and_leaves (stockStageV2_spec_frag hCw2 hinp hdense appESitesC hB hc hsv hk1
      hfit) (leaves_sitesC hinp hk1 sv)).map fun out q ⟨⟨⟨hq, hv⟩, hf⟩, hsr⟩ => ⟨?_, ?_, ?_⟩
    · unfold v2Budget layStageBudgetV2 at *
      have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
      omega
    · cases out with
      | ready r => exact finePost_valid hinp blk hv hf
      | done out =>
          obtain ⟨hsem, -⟩ := hv
          obtain ⟨hfrag, hE⟩ := hf hsem
          exact ⟨hsem, hfrag, fun acct kind h =>
            (hE acct kind h).trans (le_trans (by norm_num)
              (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j))⟩
    · cases out with
      | ready r => exact finePost_sites (hsr r rfl)
      | done out => exact fun r' h => by cases h
  · refine (payTreeF_spec hinp hdense hsv hfit hB hc).map fun out q ⟨hq, hpost⟩ =>
      ⟨?_, hpost, fun r h => by cases h⟩
    unfold v2Budget; omega

end RuleC

/-! ## Part 7: The funded exit of Lemma C.3 without a query

In fine stock whose calibration failed, the attainer `w` of the calibration has `σ_w(Z) = c_w`,
while some row `u` has `σ_u(Z) > 2 c_u`. After the share stage of Section F.5, every row gives the
reserve the same share of its account up to `gGap`, so `Z` itself separates `u` from `w` in units
of the account. We want to turn this into a measured division without reading anything, so we
carve `Z` out of its host at the depot and hold it in the account with a refund `1 - N^{-84}` to
the depot and statistic `1` (`c3Entry`, `c3Acct`).
* The depot loses `σ_a(Z)` from its grants and gains `(1 - N^{-84}) σ_a(Z)` of refund, so every
  row's effective score moves by at most `N^{-84} σ_a(Z)` (`c3_effScore`), which fits the room of
  the account's shortfall (`c3Acct_valid`).
* The residual of the new entry is exactly the floor `N^{-c_r} = N^{-84}`, and the account gains
  at most one refund title.
* The effective mean of row `a` is `N^{-84} σ_a(Z) / (U_a + N^{-84} σ_a(Z))`, so a separation
  `Δ ≤ 1` of `σ_a(Z) / U_a` between `u` and `w` becomes a gap of at least `N^{-84} Δ / 8`
  (`effMean_gap`), far above `N^{-19000}` for `Δ = N^{-1400}` (`c3_kind`). The calibration gives
  that separation as soon as the witness gives the reserve a share of at least `N^{-1300}` of its
  account (`c3_sep`).

`runC3FundedV2` returns this division without a query (`runC3FundedV2_spec`). After the share
stage, `c3_of_sharesClose` gives its guarantee from the outcome `.sharesClose` of Section F.5, and
`c3_room_of` reduces the room of the shortfall to a shortfall of at most `3/4` of the allowance and
`σ_a(Z) ≤ 2 U_a`. -/

section C3

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow gGap ypow_pos ypow_anti ypow_add' ypow_le_one
  ypow_succ_le F5Outcome plainEntries optSet mval_nonneg floor_eq gGap_eq)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ}

/-- **The calibration prefix in the held chart**: it refunds `1 - N^{-84}` to the depot `dep` and
carries the statistic `1`. -/
noncomputable def c3Entry (k : ℕ) (Z : CakeSlot) (dep : Fin k) : TK.WeightedSlot (Fin k) :=
  ⟨Z, fun l => if l = dep then 1 - ypow k 84 else 0, 1⟩

/-- **The account of the funded exit of Lemma C.3**: the depot holds the rest `H'` of the host
instead of the host, and the held chart gains the refunded prefix `Z`. -/
noncomputable def c3Acct (acct : EnclosedAccount k) (dep : Fin k) (rest : List CakeSlot)
    (H' Z : CakeSlot) : EnclosedAccount k :=
  ⟨Function.update acct.grants dep (H' :: rest), acct.E ++ [c3Entry k Z dep], acct.G_div,
    acct.M_acct⟩

/-- **The funded exit of Lemma C.3**: a measured division between rows `u` and `w`, without a
query. -/
noncomputable def runC3FundedV2 (acct : EnclosedAccount k) (dep : Fin k) (rest : List CakeSlot)
    (H' Z : CakeSlot) (u w : Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  .pure (.earlyDivision (c3Acct acct dep rest H' Z) (.measured u w))

lemma residual_c3Entry (Z : CakeSlot) (dep : Fin k) :
    TK.wslotResidual (c3Entry k Z dep) = ypow k 84 := by
  unfold TK.wslotResidual c3Entry
  simp only
  rw [Finset.sum_ite_eq']
  simp

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The account gains `N^{-84} σ_a(Z)` of effective value. -/
lemma c3_effVal (acct : EnclosedAccount k) (dep : Fin k) (rest : List CakeSlot) (H' Z : CakeSlot)
    (a : Fin k) :
    (c3Acct acct dep rest H' Z).effVal V inp a =
      acct.effVal V inp a + ypow k 84 * inp.mval V a Z.toSet := by
  unfold EnclosedAccount.effVal c3Acct
  simp only
  rw [TK.wslotEffVal_append]
  simp only [TK.wslotEffVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    residual_c3Entry]
  rfl

/-- The new entry adds `N^{-84} σ_a(Z)` to the statistic. -/
lemma c3_statInt (acct : EnclosedAccount k) (dep : Fin k) (Z : CakeSlot) (v : CakeValuation) :
    TK.wslotStatInt v (acct.E ++ [c3Entry k Z dep]) =
      TK.wslotStatInt v acct.E + ypow k 84 * v.val Z.toSet := by
  rw [TK.wslotStatInt_append]
  simp only [TK.wslotStatInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    residual_c3Entry]
  rw [show (c3Entry k Z dep).stat = 1 from rfl, show (c3Entry k Z dep).slot = Z from rfl]
  ring

/-- The new entry refunds `(1 - N^{-84}) σ_a(Z)` to the depot. -/
lemma c3_refundVal (acct : EnclosedAccount k) (dep : Fin k) (Z : CakeSlot) (v : CakeValuation)
    (l : Fin k) :
    TK.wslotRefundVal v (acct.E ++ [c3Entry k Z dep]) l =
      TK.wslotRefundVal v acct.E l + (if l = dep then 1 - ypow k 84 else 0) * v.val Z.toSet := by
  rw [TK.wslotRefundVal_append]
  simp only [TK.wslotRefundVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- **Every row's effective score at the depot drops by exactly `N^{-84} σ_a(Z)`, and nowhere
else.** -/
lemma c3_effScore {acct : EnclosedAccount k} {dep : Fin k} {rest : List CakeSlot}
    {H H' Z : CakeSlot} (hperm : (acct.grants dep).Perm (H :: rest))
    (hpw : (acct.grants dep).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hsplit : H.toSet = Z.toSet ∪ H'.toSet) (hdisj : Disjoint Z.toSet H'.toSet) (a l : Fin k) :
    (c3Acct acct dep rest H' Z).effScore V inp a l =
      acct.effScore V inp a l - (if l = dep then ypow k 84 * inp.mval V a Z.toSet else 0) := by
  unfold EnclosedAccount.effScore
  rw [show (c3Acct acct dep rest H' Z).E = acct.E ++ [c3Entry k Z dep] from rfl, c3_refundVal]
  by_cases hl : l = dep
  · subst hl
    have hpw' : (H :: rest).Pairwise fun S T => Disjoint S.toSet T.toSet := hperm.pairwise hpw
      (fun h => h.symm)
    have hHr : Disjoint H.toSet (TK.slotListSet rest) := by
      refine Set.disjoint_left.mpr fun x hxH hx => ?_
      obtain ⟨T, hT, hxT⟩ := mem_sls.mp hx
      exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpw').1 T hT) hxH hxT
    have hH'r : Disjoint H'.toSet (TK.slotListSet rest) :=
      hHr.mono_left (by rw [hsplit]; exact Set.subset_union_right)
    have hmeas : MeasurableSet (TK.slotListSet rest) := TK.measurableSet_slotListSet rest
    have hmZ : MeasurableSet H'.toSet := by
      have := TK.measurableSet_slotListSet [H']; rwa [TK.slotListSet_singleton] at this
    have e1 : TK.slotListSet ((c3Acct acct l rest H' Z).grants l) =
        H'.toSet ∪ TK.slotListSet rest := by
      show TK.slotListSet (Function.update acct.grants l (H' :: rest) l) = _
      rw [Function.update_self, TK.slotListSet_cons]
    have e2 : TK.slotListSet (acct.grants l) = H.toSet ∪ TK.slotListSet rest := by
      rw [OracleDenseAuditG3.slotListSet_perm hperm, TK.slotListSet_cons]
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [e1, e2, (V _).val_union_disjoint hHr hmeas, (V _).val_union_disjoint hH'r hmeas, hsplit,
      (V _).val_union_disjoint hdisj hmZ]
    simp only [ite_true]
    ring
  · unfold EnclosedLevelInput.score
    have e : (c3Acct acct dep rest H' Z).grants l = acct.grants l := by
      show Function.update acct.grants dep (H' :: rest) l = _
      rw [Function.update_of_ne hl]
    rw [e, ite_eq_right hl, ite_eq_right hl]
    ring

/-- **The account of Lemma C.3 is valid** when the old one is, its graph has pruned nothing, its
shortfall leaves room for `N^{-84} σ_a(Z)`, it has room for one more refund title, and `Z` and
`H'` split the host `H` at the depot. -/
theorem c3Acct_valid {acct : EnclosedAccount k} (hv : acct.Valid V inp)
    (hfull : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∈ acct.G_div.edges)
    {dep : Fin k} {rest : List CakeSlot} {H H' Z : CakeSlot}
    (hperm : (acct.grants dep).Perm (H :: rest))
    (hsplit : H.toSet = Z.toSet ∪ H'.toSet) (hdisj : Disjoint Z.toSet H'.toSet)
    (htitles : acct.refundTitles.card + 1 ≤ refundCap K inp.j)
    (hroom : ∀ a, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a +
      ypow k 84 * inp.mval V a Z.toSet ≤ a_tol TK.A_trial k inp.j / k * acct.effVal V inp a)
    (hk : 1 ≤ k) : (c3Acct acct dep rest H' Z).Valid V inp := by
  classical
  have hcov := hv.cover
  have hpwd := hcov.grants_pw dep
  have hpw' : (H :: rest).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    hperm.pairwise hpwd (fun h => h.symm)
  have hsetd : TK.slotListSet (acct.grants dep) = H.toSet ∪ TK.slotListSet rest := by
    rw [OracleDenseAuditG3.slotListSet_perm hperm, TK.slotListSet_cons]
  have hZH : Z.toSet ⊆ H.toSet := by rw [hsplit]; exact Set.subset_union_left
  have hH'H : H'.toSet ⊆ H.toSet := by rw [hsplit]; exact Set.subset_union_right
  -- the new grants are inside the old ones
  have hsub : ∀ b, TK.slotListSet ((c3Acct acct dep rest H' Z).grants b) ⊆
      TK.slotListSet (acct.grants b) := by
    intro b
    by_cases hb : b = dep
    · subst hb
      show TK.slotListSet (Function.update acct.grants b (H' :: rest) b) ⊆ _
      rw [Function.update_self, TK.slotListSet_cons, hsetd]
      exact Set.union_subset_union_left _ hH'H
    · show TK.slotListSet (Function.update acct.grants dep (H' :: rest) b) ⊆ _
      rw [Function.update_of_ne hb]
  have hZd : Z.toSet ⊆ TK.slotListSet (acct.grants dep) := by
    rw [hsetd]; exact hZH.trans Set.subset_union_left
  have hgrants' : ∀ b, b ≠ dep → (c3Acct acct dep rest H' Z).grants b = acct.grants b := by
    intro b hb
    show Function.update acct.grants dep (H' :: rest) b = _
    rw [Function.update_of_ne hb]
  have hgrantd : (c3Acct acct dep rest H' Z).grants dep = H' :: rest := by
    show Function.update acct.grants dep (H' :: rest) dep = _
    rw [Function.update_self]
  have hrest_map : ((c3Acct acct dep rest H' Z).E.map TK.WeightedSlot.slot) =
      acct.E.map TK.WeightedSlot.slot ++ [Z] := by
    simp [c3Acct, c3Entry]
  have hHr : Disjoint H.toSet (TK.slotListSet rest) := by
    refine Set.disjoint_left.mpr fun x hxH hx => ?_
    obtain ⟨T, hT, hxT⟩ := mem_sls.mp hx
    exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpw').1 T hT) hxH hxT
  refine ⟨⟨fun b => ?_, ?_, fun b₁ b₂ hne => ?_, fun b => ?_, ?_⟩, ?_, ?_, ?_, ?_, hv.G_div_sub,
    hv.matching, fun a b hab hnot => absurd (hfull a b hab) hnot, fun a => ?_⟩
  · -- the grants of each title are disjoint
    by_cases hb : b = dep
    · subst hb
      rw [hgrantd]
      refine List.pairwise_cons.mpr ⟨fun T hT => ?_, (List.pairwise_cons.mp hpw').2⟩
      exact ((List.pairwise_cons.mp hpw').1 T hT).mono_left hH'H
    · rw [hgrants' b hb]; exact hcov.grants_pw b
  · -- the held chart is disjoint
    rw [hrest_map]
    refine List.pairwise_append.mpr ⟨hcov.rest_pw, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
    rw [List.mem_singleton.mp hT]
    have h1 := hcov.grants_rest_disj dep
    have hSs : S.toSet ⊆ TK.slotListSet (acct.E.map TK.WeightedSlot.slot) := fun x hx =>
      mem_sls.mpr ⟨S, hS, hx⟩
    exact (h1.mono hZd hSs).symm
  · exact (hcov.grants_disj hne).mono (hsub b₁) (hsub b₂)
  · rw [hrest_map, TK.slotListSet_append, TK.slotListSet_singleton, Set.disjoint_union_right]
    refine ⟨(hcov.grants_rest_disj b).mono_left (hsub b), ?_⟩
    by_cases hb : b = dep
    · subst hb
      rw [hgrantd, TK.slotListSet_cons, Set.disjoint_union_left]
      exact ⟨hdisj.symm, (hHr.mono_left hZH).symm⟩
    · rw [hgrants' b hb]
      exact (hcov.grants_disj hb).mono_right hZd
  · -- the cover
    rw [hrest_map, TK.slotListSet_append, TK.slotListSet_singleton, ← hcov.cover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨b, hx⟩ | hx | hx)
      · exact Or.inl ⟨b, hsub b hx⟩
      · exact Or.inr hx
      · exact Or.inl ⟨dep, hZd hx⟩
    · rintro (⟨b, hx⟩ | hx)
      · by_cases hb : b = dep
        · subst hb
          rw [hsetd] at hx
          rcases hx with hx | hx
          · rw [hsplit] at hx
            rcases hx with hx | hx
            · exact Or.inr (Or.inr hx)
            · exact Or.inl ⟨b, by rw [hgrantd, TK.slotListSet_cons]; exact Or.inl hx⟩
          · exact Or.inl ⟨b, by rw [hgrantd, TK.slotListSet_cons]; exact Or.inr hx⟩
        · exact Or.inl ⟨b, by rw [hgrants' b hb]; exact hx⟩
      · exact Or.inr (Or.inl hx)
  · -- refunds are nonnegative
    intro e he l
    rcases List.mem_append.mp he with he | he
    · exact hv.refund_nonneg e he l
    · rw [List.mem_singleton.mp he]
      unfold c3Entry
      simp only
      split_ifs
      · have := ypow_le_one hk 84; linarith
      · exact le_rfl
  · -- the residual floor
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hv.residual_floor e he
    · rw [List.mem_singleton.mp he, residual_c3Entry, floor_eq]
  · -- statistics in `[0, 1]`
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hv.stat_mem e he
    · rw [List.mem_singleton.mp he]; exact ⟨zero_le_one, le_rfl⟩
  · -- one more refund title at most
    have hsubT : (c3Acct acct dep rest H' Z).refundTitles ⊆ insert dep acct.refundTitles := by
      intro l hl
      simp only [EnclosedAccount.refundTitles, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨e, he, hne⟩ := hl
      rcases List.mem_append.mp he with he | he
      · exact Finset.mem_insert_of_mem (by
          simp only [EnclosedAccount.refundTitles, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, he, hne⟩)
      · rw [List.mem_singleton.mp he] at hne
        unfold c3Entry at hne
        simp only at hne
        by_cases hl : l = dep
        · rw [hl]; exact Finset.mem_insert_self _ _
        · exact absurd (ite_eq_right hl) hne
    have := (Finset.card_le_card hsubT).trans (Finset.card_insert_le _ _)
    omega
  · -- the shortfall
    have hM : acct.G_div.IsPerfectMatching acct.M_acct := hv.matching
    have hZ0 : 0 ≤ ypow k 84 * inp.mval V a Z.toSet :=
      mul_nonneg (ypow_pos hk 84).le (mval_nonneg a _)
    have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
      have := OracleDenseAuditF5.a_tol_nonneg hk TK.A_trial inp.j; positivity
    refine (rowShortfall_le_of (x := acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a +
      ypow k 84 * inp.mval V a Z.toSet) hM fun l hl => ?_).trans ?_
    · rw [c3_effScore hperm hpwd hsplit hdisj, c3_effScore hperm hpwd hsplit hdisj]
      have h1 := acct.G_div.sub_le_rowShortfall (acct.effScore V inp) acct.M_acct hl
      split_ifs <;> linarith
    · rw [c3_effVal]
      have := hroom a
      nlinarith

/-- **A separation of `σ(Z)/U` becomes a gap of effective means.** With `0 < ε ≤ 1`, a separation
`Δ ∈ [0, 1]` of `z/U` between two rows, the second of which has `z ≤ U`, the means
`ε z / (U + ε z)` differ by at least `ε Δ / 8`. -/
lemma effMean_gap {ε U₁ U₂ z₁ z₂ Δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hU₁ : 0 < U₁)
    (hU₂ : 0 < U₂) (hz₂ : 0 ≤ z₂) (hz₂U : z₂ ≤ U₂) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hsep : Δ ≤ z₁ / U₁ - z₂ / U₂) :
    ε * Δ / 8 ≤ ε * z₁ / (U₁ + ε * z₁) - ε * z₂ / (U₂ + ε * z₂) := by
  set x₁ := z₁ / U₁ with hx₁
  set x₂ := z₂ / U₂ with hx₂
  have hx₂0 : 0 ≤ x₂ := div_nonneg hz₂ hU₂.le
  have hx₂1 : x₂ ≤ 1 := (div_le_one hU₂).mpr hz₂U
  have hx₁0 : 0 ≤ x₁ := by linarith
  have e₁ : ε * z₁ / (U₁ + ε * z₁) = ε * x₁ / (1 + ε * x₁) := by
    rw [hx₁]; field_simp
  have e₂ : ε * z₂ / (U₂ + ε * z₂) = ε * x₂ / (1 + ε * x₂) := by
    rw [hx₂]; field_simp
  rw [e₁, e₂]
  have hA : 0 < 1 + ε * x₂ := by positivity
  have hB : 0 < 1 + ε * x₁ := by positivity
  rw [div_sub_div _ _ hB.ne' hA.ne', le_div_iff₀ (by positivity)]
  -- `(1 + εx₂) ≤ 2` and `(1 + εx₁) ≤ 2 + ε (x₁ - x₂)`
  have h1 : ε * x₂ ≤ 1 := by nlinarith
  have hd : Δ ≤ x₁ - x₂ := hsep
  have key : ε * x₁ * (1 + ε * x₂) - (1 + ε * x₁) * (ε * x₂) = ε * (x₁ - x₂) := by ring
  rw [key]
  have hεd : 0 ≤ ε * (x₁ - x₂) := by nlinarith
  have hεΔ : ε * Δ ≤ ε * (x₁ - x₂) := mul_le_mul_of_nonneg_left hd hε0.le
  have hεΔ1 : ε * Δ ≤ 1 := by nlinarith
  have hεΔ0 : 0 ≤ ε * Δ := mul_nonneg hε0.le hΔ0
  -- `ε Δ (1 + εx₁)(1 + εx₂) ≤ 2 ε Δ (2 + ε (x₁ - x₂)) ≤ 8 ε (x₁ - x₂)`
  have hprod : (1 + ε * x₁) * (1 + ε * x₂) ≤ 2 * (2 + ε * (x₁ - x₂)) := by nlinarith
  calc ε * Δ / 8 * ((1 + ε * x₁) * (1 + ε * x₂))
      ≤ ε * Δ / 8 * (2 * (2 + ε * (x₁ - x₂))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ε * Δ / 2 + ε * Δ * (ε * (x₁ - x₂)) / 4 := by ring
    _ ≤ ε * (x₁ - x₂) / 2 + 1 * (ε * (x₁ - x₂)) / 4 := by
        have := mul_le_mul_of_nonneg_right hεΔ1 hεd
        linarith
    _ ≤ ε * (x₁ - x₂) := by linarith

/-- `N^{-84} N^{-1400} / 8` is far above the gap `N^{-19000}`. -/
lemma gGap_le_c3 (hk : 1 ≤ k) : gGap k ≤ ypow k 84 * ypow k 1400 / 8 := by
  rw [← ypow_add' k (show 84 + 1400 = 1484 by norm_num)]
  have h1 : gGap k ≤ ypow k 1485 := ypow_anti hk (by norm_num)
  have h2 : ypow k 1485 ≤ ypow k 1484 / 1000 := ypow_succ_le hk 1484
  have h3 := (ypow_pos hk 1484).le
  linarith

/-- **The account of Lemma C.3 carries a measured division.** If every row values the old account
positively, the old statistic vanishes, and `σ(Z)/U` separates `u` from `w` by `N^{-1400}` with
`σ_w(Z) ≤ U_w`, then the new effective means of `u` and `w` differ by at least `N^{-19000}`. -/
theorem c3_kind (hk : 1 ≤ k) {acct : EnclosedAccount k} (hpos : ∀ a, 0 < acct.effVal V inp a)
    (hstat0 : ∀ a, TK.wslotStatInt (V (inp.reader a)) acct.E = 0)
    {dep : Fin k} {rest : List CakeSlot} {H' Z : CakeSlot} {u w : Fin k}
    (hsep : ypow k 1400 ≤ inp.mval V u Z.toSet / acct.effVal V inp u -
      inp.mval V w Z.toSet / acct.effVal V inp w)
    (hzw : inp.mval V w Z.toSet ≤ acct.effVal V inp w) :
    (EnclosedDivKind.measured u w).Valid V inp (c3Acct acct dep rest H' Z) := by
  have hε := ypow_pos hk 84
  have hε1 := ypow_le_one hk 84
  have hpos' : ∀ a, 0 < (c3Acct acct dep rest H' Z).effVal V inp a := fun a => by
    rw [c3_effVal]
    have := mval_nonneg (V := V) (inp := inp) a Z.toSet
    have := hpos a
    positivity
  refine ⟨hpos', ?_⟩
  have hmean : ∀ a, (c3Acct acct dep rest H' Z).effMean V inp a =
      ypow k 84 * inp.mval V a Z.toSet /
        (acct.effVal V inp a + ypow k 84 * inp.mval V a Z.toSet) := by
    intro a
    unfold EnclosedAccount.effMean
    rw [c3_effVal, show (c3Acct acct dep rest H' Z).E = acct.E ++ [c3Entry k Z dep] from rfl,
      c3_statInt, hstat0 a, zero_add]
    rfl
  rw [hmean, hmean, gGap_eq]
  have hgap := effMean_gap hε hε1 (hpos u) (hpos w) (mval_nonneg w _) hzw
    (ypow_pos hk 1400).le (ypow_le_one hk 1400) hsep
  have hg := gGap_le_c3 hk
  have hp : 0 < ypow k 84 * ypow k 1400 / 8 := div_pos (mul_pos hε (ypow_pos hk 1400)) (by norm_num)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **The calibration separates the witness from the attainer.** If the attainer has
`σ_w(Z) = c_w`, the witness has `σ_u(Z) > 2 c_u`, the reserve shares agree up to `gGap`, and the
witness gives the reserve a share of at least `N^{-1300}`, then `σ(Z)/U` separates `u` from `w` by
`N^{-1400}`. -/
lemma c3_sep (hk : 1 ≤ k) {cu cw Uu Uw zu zw : ℝ} (hUu : 0 < Uu)
    (hatt : zw = cw) (hfail : 2 * cu < zu) (hshare : |cu / Uu - cw / Uw| < gGap k)
    (hlow : ypow k 1300 ≤ cu / Uu) : ypow k 1400 ≤ zu / Uu - zw / Uw := by
  rw [hatt]
  have h1 : 2 * (cu / Uu) ≤ zu / Uu := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hfail.le hUu.le
  have h2 := (abs_lt.mp hshare).1
  have hg : gGap k ≤ ypow k 1301 := ypow_anti hk (by norm_num)
  have h3 : ypow k 1400 ≤ ypow k 1301 := ypow_anti hk (by norm_num)
  have h4 : ypow k 1301 ≤ ypow k 1300 / 1000 := ypow_succ_le hk 1300
  have h5 := (ypow_pos hk 1300).le
  linarith

end C3

section C3Spec

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow F5Outcome plainEntries optSet mval_nonneg
  statInt_plain)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The funded exit of Lemma C.3 returns a verified measured division without a query.** Its
account holds one more slot than the old one. -/
theorem runC3FundedV2_spec {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hv : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    (hfull : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∈ acct.G_div.edges)
    {dep : Fin k} {rest : List CakeSlot} {H H' Z : CakeSlot}
    (hperm : (acct.grants dep).Perm (H :: rest))
    (hsplit : H.toSet = Z.toSet ∪ H'.toSet) (hdisj : Disjoint Z.toSet H'.toSet)
    (htitles : acct.refundTitles.card + 1 ≤ refundCap K inp.j)
    (hroom : ∀ a, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a +
      ypow k 84 * inp.mval V a Z.toSet ≤ a_tol TK.A_trial k inp.j / k * acct.effVal V inp a)
    (hstat0 : ∀ a, TK.wslotStatInt (V (inp.reader a)) acct.E = 0) {u w : Fin k}
    (hsep : ypow k 1400 ≤ inp.mval V u Z.toSet / acct.effVal V inp u -
      inp.mval V w Z.toSet / acct.effVal V inp w)
    (hzw : inp.mval V w Z.toSet ≤ acct.effVal V inp w) :
    SpecDep V (fun out q => q = 0 ∧ out.Sem C_w V inp ∧
        ∀ acct' kind, out = .earlyDivision acct' kind → acct'.E.length = acct.E.length + 1)
      (runC3FundedV2 (n := n) acct dep rest H' Z u w) := by
  refine .pure ⟨rfl, ⟨c3Acct_valid hv hfull hperm hsplit hdisj htitles hroom hk,
    c3_kind hk hpos hstat0 hsep hzw⟩, fun acct' kind h => ?_⟩
  cases h
  simp [c3Acct]

/-- **The room of Lemma C.3.** A shortfall of at most `3/4` of the allowance `a_j / k` leaves room
for `N^{-84} σ_a(Z)` once `σ_a(Z) ≤ 2 U_a`, since `8 N^{-84} ≤ N^{-22} ≤ a_j / k`. -/
lemma c3_room_of {j₀ : ℕ} (hinp : inp.Valid j₀ V) {acct : EnclosedAccount k} {Z : CakeSlot}
    (h34 : ∀ a, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a ≤
      (3 / 4) * (a_tol TK.A_trial k inp.j / k) * acct.effVal V inp a)
    (hZ2 : ∀ a, inp.mval V a Z.toSet ≤ 2 * acct.effVal V inp a) (a : Fin k) :
    acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a +
      ypow k 84 * inp.mval V a Z.toSet ≤ a_tol TK.A_trial k inp.j / k * acct.effVal V inp a := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hα : ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
    rw [← OracleDenseAuditF5.ypow_def]
    exact OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  have h84 : ypow k 84 = ypow k 22 * ypow k 62 := OracleDenseAuditF5.ypow_add' k (by norm_num)
  have h62 : ypow k 62 ≤ 1 / 1000 :=
    (OracleDenseAuditF5.ypow_anti hk (by norm_num : 1 ≤ 62)).trans (OracleDenseAuditF5.ypow_one_le hk)
  have h22 := (OracleDenseAuditF5.ypow_pos hk 22).le
  have hz0 := mval_nonneg (V := V) (inp := inp) a Z.toSet
  have hU0 : 0 ≤ acct.effVal V inp a := by have := hZ2 a; linarith
  have h8 : 8 * ypow k 84 ≤ ypow k 22 := by rw [h84]; nlinarith
  have hzU := hZ2 a
  have h1 : ypow k 84 * inp.mval V a Z.toSet ≤ (1 / 4) * ypow k 22 * acct.effVal V inp a := by
    have hy84 := (OracleDenseAuditF5.ypow_pos hk 84).le
    nlinarith
  have h2 : (1 / 4) * ypow k 22 * acct.effVal V inp a ≤
      (1 / 4) * (a_tol TK.A_trial k inp.j / k) * acct.effVal V inp a := by
    have := mul_le_mul_of_nonneg_right hα hU0
    nlinarith
  have := h34 a
  nlinarith

/-- The account of Lemma C.3 fits the call's cap when the old one fits the child's cap with two
more slots (the reserve and the anchor). -/
lemma c3_len_le {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) {E : ℕ}
    (hE : E ≤ divSlotCap K (j + 1) + 2) : E + 1 ≤ divSlotCap K j := by
  have h := OracleDenseF1Complete.three_mul_succ_divSlotCap_le (K := K) hj
  omega

/-- **The funded exit of Lemma C.3 after the share stage of Section F.5.** For an outcome
`.sharesClose acct held C R` whose held chart carries no statistic, the account of Lemma C.3 is a
verified measured division between the witness `u` of the failed calibration and its attainer
`w`, as soon as the account has pruned nothing, has room in its shortfall for `N^{-84} σ_a(Z)` and
for one more refund title, `Z` and `H'` split the host `H` at the depot, and the witness gives the
reserve a share of at least `N^{-1300}`. -/
theorem c3_of_sharesClose {C_w : ℝ} (hk : 1 ≤ k) {acct : EnclosedAccount k}
    {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {R : CakeSlot}
    (hsem : (F5Outcome.sharesClose acct held C R).Sem C_w V inp)
    (hheld0 : ∀ e ∈ held, e.stat = 0) (hres : ∀ e ∈ held, 0 ≤ TK.wslotResidual e)
    (hfull : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∈ acct.G_div.edges)
    {dep : Fin k} {rest : List CakeSlot} {H H' Z : CakeSlot}
    (hperm : (acct.grants dep).Perm (H :: rest))
    (hsplit : H.toSet = Z.toSet ∪ H'.toSet) (hdisj : Disjoint Z.toSet H'.toSet)
    (htitles : acct.refundTitles.card + 1 ≤ refundCap K inp.j)
    (hroom : ∀ a, acct.G_div.rowShortfall (acct.effScore V inp) acct.M_acct a +
      ypow k 84 * inp.mval V a Z.toSet ≤ a_tol TK.A_trial k inp.j / k * acct.effVal V inp a)
    {u w : Fin k} (hatt : inp.mval V w Z.toSet = inp.mval V w (optSet C))
    (hfail : 2 * inp.mval V u (optSet C) < inp.mval V u Z.toSet)
    (hlow : ypow k 1300 ≤ inp.mval V u (optSet C) / acct.effVal V inp u) :
    (EnclosedLevelOutcome.earlyDivision (c3Acct acct dep rest H' Z) (.measured u w)).Sem
      C_w V inp := by
  obtain ⟨hE, hv, hpos, hsh⟩ := hsem
  have hU := effVal_sharesClose (V := V) (inp := inp) hE
  have hstat0 : ∀ a, TK.wslotStatInt (V (inp.reader a)) acct.E = 0 := by
    intro a
    rw [hE, TK.wslotStatInt_append, statInt_plain, zero_mul, add_zero]
    unfold TK.wslotStatInt
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [hheld0 e he, mul_zero, zero_mul]
  have hs0 : 0 ≤ TK.wslotEffVal (V (inp.reader w)) held := by
    unfold TK.wslotEffVal
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hres e he) ((V _).val_nonneg _)
  have hzw : inp.mval V w Z.toSet ≤ acct.effVal V inp w := by
    rw [hatt, hU w]
    have := mval_nonneg (V := V) (inp := inp) w R.toSet
    linarith
  have hsep := c3_sep hk (hpos u) hatt hfail (hsh u w).2.1 hlow
  exact ⟨c3Acct_valid hv hfull hperm hsplit hdisj htitles hroom hk,
    c3_kind hk hpos hstat0 hsep hzw⟩

end C3Spec

end LeanCubic.UpperBound.OracleDenseCompCalExit
