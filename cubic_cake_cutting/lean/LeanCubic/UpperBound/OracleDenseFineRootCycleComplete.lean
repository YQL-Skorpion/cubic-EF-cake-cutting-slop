import LeanCubic.UpperBound.OracleDenseFineRootPassComplete
import LeanCubic.UpperBound.OracleDenseFineRootWit
import LeanCubic.UpperBound.OracleDenseFineRootFinish
import LeanCubic.UpperBound.OracleDenseMasterV3

/-!
# The root nonneutral fine step on cycle sites with a common back title

We wanted to close the passed branch of the root nonneutral fine regime and assemble the whole
step, modulo the one-piece tail. This module builds the common-back cycle sites and the step on
them, with the low-window tail closed by `OracleDenseFineRootWit.runRootWitComplete`. The passed
tail stays a callback (`RootPassTailCB`), because the refined oriented state of the prompt cannot
meet the hypotheses of the runner of Section F.5. We explain this below, prove the two facts that
the explanation rests on, and outline a construction that avoids the problem.

## What the module proves

1. *Common-back cycle sites* (Part 1). A cycle visits as many titles as its length, so the
   visits of the packed cycles add up to at most `3 k / 2 < 2 k` (`sum_visits`). Hence some title
   is visited by at most one cycle (`exists_rare_title`). Dropping that cycle and the long one
   leaves at least `2 c_ord d_j` short cycles that avoid this title (`short_angles_cycles_cb`).
   Their pairs share it as back title, and it is no head (`CycleSites.GoodCB`,
   `exists_goodCB_sites`). The site rule `rootCycleSitesCB` places them, and the layout of a
   ready hand-off follows it (`site_of_ruleCB`).
2. *A title without debit is an exact row maximum* (Part 2). Without compression error, such a
   title attains the row's common cap (`free_attains_cap`).
3. *The orientation survives row constants* (Part 3). If the debit table of the chosen orientation
   agrees with the table that chose it on the cycle edges up to a constant in each row, the
   passing cycles keep alternating sum at least `g / 2` (`altSum_congr_edges`,
   `chooseOrient_rowConst`).
4. *The step* (Part 4). `runRootFineNonNeutralCB` dispatches as
   `OracleDenseFineRootComplete.runRootFineNonNeutral` does, on common-back sites.
   `runRootFineNonNeutralCB_spec` proves `AuditPost` within `32/64` of the level budget: `1/64`
   for the low window, `20/64` for the low-window tail without any callback, and `31/64` for each
   of the passed tail `RootPassTailCB` and the one-piece tail `opTail`. The hypotheses are those of
   the prompt, with `RuleSiteFact rootCycleSitesCB`, and the passed tail's obligation.

## Why the passed tail is a callback

* *The prompt's refined state has no title without debit.* The runner of Section F.5 receives
  `OracleDenseF5ProbeBridge.RunHyp`, whose field `free` asks for a title without debit in every row
  of both layouts. By Part 2, with `b_i = 0` this title attains the cap. The prompt's cap `cap0` is
  a bound that holds for every orientation. A row whose bound is largest at a head or at the back
  title meets it there only in some orientations, if any, since a face debit sits at every head.
  In the other orientations the row has no title without debit.
* *The weakening `small_free` does not stay local.* The probe uses the title without debit to
  bound the matched debit in the child reader (`OracleDenseF5Probe.child_clip` and the lemma after
  it), through `OracleDenseHandOff.last_full_graph`. Moreover, every stage after the probe receives
  `RunHyp` itself and cannot run without its field `free`. So `small_free` means restating the
  probe and the theorems of `OracleDenseF5ProbeBridge`, `OracleDenseFinePayExits` and
  `OracleDenseFineRootWit` that take `RunHyp`, 31 of them, not six inequalities.
* *The oriented hand-off needs the base values of the cuts.* `RunHyp` also asks for a valid ready
  hand-off with the placements of the refined state (`SamePhys`), so the oriented layout needs a
  valid hand-off of its own. Rerunning the layout tests on the existing cuts with the oriented sites
  (`OracleDensePrelimV2.afterTestsV2_spec`) needs `CutsOKV2` for these cuts, but
  `PrelimV2Ready.Valid` does not record the reference values of the base grants
  (`CutsOKV2.baseV`). Cutting again gives other pieces, which the other rows may value differently
  from the pieces that chose the orientation.
* *The nominations and the calibrated exit are stated for `OrientedOK`.* Their proofs in
  `OracleDenseFineRootPass` and `OracleDenseFineRootWit` take the refined state to be the state of
  a valid ready hand-off (`OrientedOK.ready`), which
  `OracleDenseFineRootPassComplete.orientedOK_matched_max` rules out. They need to be restated with
  the refined state apart from the hand-off, as `RunHyp` keeps them.

## A construction that would close the branch

We record the construction that we believe avoids the first obstacle. It is not checked here.

1. Before choosing the orientation, each row `i` with an edge to a cycle title cuts prefixes of
   `W_0` at the values `U_i - sc(i, l)`, where `U_i` bounds the row's scores in every orientation,
   for both orientations of the pair at a head. The reference buyer reads them. This is the table
   `T` of Part 3. At the reference buyer's own heads both orientations give one cut, since her
   readings of the two arms agree (`OracleDenseFineRootNonNeutral.pairD_ref`).
2. At the witness's head, the two cuts differ by an interval worth `|v_w(arm_0) - v_w(arm_1)|` to
   the witness, as the interval between the two marks of the low window is. If the reference buyer
   reads it far below the low window's gap, one of the two intervals separates the witness from the
   reference buyer, which still has to be checked against the threshold of a discrepancy.
3. After the choice, the cap of row `i` is its maximum `c_i` in the chosen orientation, as in
   `PrelimV2Ready.Valid.cap_eq`. Its debit at every title is the cut interval with its first part
   `H_i` removed, where `H_i` is the prefix at the title attaining `c_i`, with up to five slots as
   now. The title attaining `c_i` has no debit, and the reference reading of the debits is `T`
   minus `v_r(H_i)`, so Part 3 applies.
4. The rest follows the prompt: the child of layout `0` reads the reference buyer's class with the
   reference buyer, a matched debit that the child reader values above `τ₀ / 4` of `W_a` is a
   discrepancy, and the nominations and the calibrated exit run on the refined state with
   `RunHyp`.

## Where this departs from the prompt

* `runRootPassCompleteCB` and its specification are not provided. The passed tail is the callback
  `RootPassTailCB`, so `runRootFineNonNeutralCB` takes it beside `opTail`.
* `RootPassTailCB` receives no runner of Section F.5, since `OracleDenseFineRootWit.fineF5RunnerL`
  is one. It receives `ChildLink` and the common back title in addition to the facts of
  `OracleDenseFineRootFinish.RootPassTail`.
* `C_w_root_cycle_complete` is the constant of the probe, `C_w_f5_probe`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootCycleComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (AngleRegime pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites)
open scoped BigOperators

/-! ## Part 1: Cycle sites with a common back title

We want every back arm of the cycle regime on one title that no listed cycle visits. Lemma E.1
packs the angles into edge-disjoint cycles whose doubled lengths sum to at most `3 k`. A cycle
visits as many titles as its length, so, counting the visits title by title, the titles receive
at most `3 k / 2 < 2 k` visits in total. Hence some title `t_back` is visited by at most one
cycle. We drop that cycle and the (at most one) cycle of length `k` or more, and we keep at least
`2 c_ord d_j` short cycles that all avoid `t_back` (`short_angles_cycles_cb`). Their pairs then
have a common back title (`CycleSites.GoodCB`, `exists_goodCB_sites`), and the site rule
`rootCycleSitesCB` places them there. -/

section CommonBack

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Double counting of the visits.** The cycles visit the titles as often in total as their
lengths add up to, since a cycle visits each of its titles once. -/
lemma sum_visits {Buyer : Type*} [DecidableEq Buyer] {G : BipOpenGraph Buyer (Fin k)} {c : ℕ}
    (cyc : Fin c → AltCycle G) :
    ∑ t : Fin k, (Finset.univ.filter fun x : Fin c => ∃ u, (cyc x).title u = t).card =
      ∑ x : Fin c, (cyc x).len := by
  classical
  have e1 : ∀ t : Fin k, (Finset.univ.filter fun x : Fin c => ∃ u, (cyc x).title u = t).card =
      ∑ x : Fin c, if ∃ u, (cyc x).title u = t then 1 else 0 := by
    intro t
    rw [Finset.card_filter]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  have e2 : (Finset.univ.filter fun t : Fin k => ∃ u, (cyc x).title u = t) =
      Finset.univ.image (cyc x).title := by
    ext t; simp
  rw [e2, Finset.card_image_of_injective _ (cyc x).title_injective, Finset.card_univ,
    Fintype.card_fin]

/-- **Some title is visited by at most one cycle**, when the cycles' doubled lengths sum to at most
`3 k`. -/
lemma exists_rare_title {Buyer : Type*} [DecidableEq Buyer] {G : BipOpenGraph Buyer (Fin k)}
    (hk : 1 ≤ k) {c : ℕ} (cyc : Fin c → AltCycle G)
    (hsum : ∑ x : Fin c, 2 * (cyc x).len ≤ 3 * k) :
    ∃ t : Fin k, (Finset.univ.filter fun x : Fin c => ∃ u, (cyc x).title u = t).card ≤ 1 := by
  classical
  by_contra hno
  push Not at hno
  have h1 : ∑ _t : Fin k, 2 ≤
      ∑ t : Fin k, (Finset.univ.filter fun x : Fin c => ∃ u, (cyc x).title u = t).card :=
    Finset.sum_le_sum fun t _ => hno t
  rw [sum_visits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [← Finset.mul_sum] at hsum
  omega

/-- **The short cycles of the angle regime, avoiding a common title** (Lemma E.1 and
Section E.3). As `OracleDenseFineRootComplete.short_angles_cycles`, and in addition every listed
cycle avoids one title `t_back`. -/
theorem short_angles_cycles_cb (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {σ : Type*} {cand : Finset (Fin k)} {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ} {e : ℝ} {q : ℕ}
    {pairOf : Fin q → σ} {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c e q pairOf head
      wit) :
    ∃ (c₂ : ℕ) (cyc : Fin c₂ →
        AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref))
      (which : Fin c₂ ↪ Fin q) (tb : Fin k),
      2 * TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c₂ : ℝ) ∧
      (∀ x, (cyc x).len < k) ∧
      (∀ x : Fin c₂, ∃ h2 : 2 ≤ (cyc x).len,
        (cyc x).buyer ⟨0, by omega⟩ = inp.r_ref ∧
        (cyc x).title ⟨0, by omega⟩ = head (which x) ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = wit (which x)) ∧
      Pairwise (fun x₁ x₂ : Fin c₂ => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) ∧
      (∀ x u, (cyc x).title u ≠ tb) := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j with hd_def
  have hs := OracleDenseFineCycleStage.scaleConditions_inp hinp hdense
  have hd1000 : 1000 ≤ d := hs.2.1
  have hd : 0 < d := by omega
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hinp.k_le
  obtain ⟨c, cycles, whichA, hcount, hstart, hdisj, hsum⟩ := inp.G.matched_angles_pack_cycles hd hB
    inp.r_ref head hA.head_inj hA.head_nbr wit hA.wit_ne hA.wit_edge hA.second
  have hk := hinp.two_le_k
  have hR : (inp.G.compBuyers d (inp.G.heavyCompOf d (Sum.inl inp.r_ref))).card ≤ k := by
    simpa using Finset.card_le_univ (inp.G.compBuyers d (inp.G.heavyCompOf d (Sum.inl inp.r_ref)))
  have hT : ((inp.G.compSubgraph d inp.r_ref).edges.image Prod.snd).card ≤ k := by
    simpa using Finset.card_le_univ ((inp.G.compSubgraph d inp.r_ref).edges.image Prod.snd)
  have hsum3 : ∑ x : Fin c, 2 * (cycles x).len ≤ 3 * k := by omega
  obtain ⟨tb, htb⟩ := exists_rare_title (by omega) cycles hsum3
  set S := Finset.univ.filter (fun x : Fin c => (cycles x).len < k ∧ ∀ u, (cycles x).title u ≠ tb)
    with hS
  set L := Finset.univ.filter (fun x : Fin c => ¬ (cycles x).len < k) with hL
  set Vt := Finset.univ.filter fun x : Fin c => ∃ u, (cycles x).title u = tb with hVt
  have hLcard : L.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin c)))
      (fun x _ _ => Nat.zero_le (2 * (cycles x).len))
    rw [Finset.sum_pair hab] at h1
    omega
  have hcover : Finset.univ ⊆ S ∪ (L ∪ Vt) := by
    intro x _
    by_cases h1 : (cycles x).len < k
    · by_cases h2 : ∀ u, (cycles x).title u ≠ tb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hcard : c ≤ S.card + 2 := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le S (L ∪ Vt)
    have h3 := Finset.card_union_le L Vt
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let eS := S.equivFin
  refine ⟨S.card, fun x => cycles (eS.symm x).1,
    ⟨fun x => whichA (eS.symm x).1, fun x y h => eS.symm.injective (Subtype.ext (whichA.injective h))⟩,
    tb, ?_, fun x => (Finset.mem_filter.mp (eS.symm x).2).2.1, fun x => hstart (eS.symm x).1,
    fun x y hxy => hdisj fun h => hxy (eS.symm.injective (Subtype.ext h)),
    fun x => (Finset.mem_filter.mp (eS.symm x).2).2.2⟩
  have h1 : q ≤ 8 * c + K / d := by omega
  have h1' : (q : ℝ) ≤ 8 * (c : ℝ) + ((K / d : ℕ) : ℝ) := by exact_mod_cast h1
  have hKd : ((K / d : ℕ) : ℝ) ≤ (d : ℝ) / 10000 := Nat.cast_div_le.trans hs.2.2.2.1
  have h2 : (d : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast hA.d_le
  have h3 : (1000 : ℝ) ≤ d := by exact_mod_cast hd1000
  have h4 : (c : ℝ) ≤ (S.card : ℝ) + 2 := by exact_mod_cast hcard
  unfold TK.c_ord_trial
  linarith

/-- **Cycle sites with a common back title**: good cycle sites whose pairs all have one back
title `t_back`, which is no head, and whose heads are distinct. -/
def _root_.LeanCubic.UpperBound.OracleDenseFineRootComplete.CycleSites.GoodCB (inp : EnclosedLevelInput n K k) {nf : ℕ} (Δ : Fin nf → Fin k → ℝ)
    (c : Fin k → ℝ) (D : CycleSites k nf) : Prop :=
  D.Good inp Δ c ∧ ∃ t_back : Fin k,
    (∀ x, D.bk x = t_back) ∧ (∀ x, D.hd x ≠ t_back) ∧ Function.Injective D.hd

/-- **Cycle sites with a common back title exist in the angle regime** at a dense level: take the
short cycles of `short_angles_cycles_cb` and their common avoided title as the back title. -/
theorem exists_goodCB_sites (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {nf : ℕ} {Δ : Fin nf → Fin k → ℝ} {c : Fin k → ℝ} {cand : Finset (Fin k)} {q : ℕ}
    {pairOf : Fin q → Fin nf} {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c
      (OracleDenseFineCycleStage.eIn k) q pairOf head wit) :
    ∃ D : CycleSites k nf, D.GoodCB inp Δ c := by
  classical
  obtain ⟨c₂, cyc, which, tb, hcount, hlen, hstart, hdisj, hav⟩ :=
    short_angles_cycles_cb hinp hdense hA
  set D : CycleSites k nf := ⟨c₂, fun x => pairOf (which x), fun x => head (which x),
    fun _ => tb, fun x => wit (which x), fun x y h => which.injective (hA.pair_inj h)⟩ with hDdef
  have hgood : D.Good inp Δ c :=
    ⟨cand, q, pairOf, head, wit, cyc, which, hA, hcount, hlen, hstart, hdisj,
      fun _ => rfl, fun _ => rfl, hav, fun _ => rfl⟩
  refine ⟨D, hgood, tb, fun _ => rfl, fun x h => ?_,
    OracleDenseFineRootPass.CycleSites.Good.hd_injective hgood⟩
  obtain ⟨h2, -, ht, -⟩ := hstart x
  exact hav x ⟨0, by omega⟩ (ht.trans h)

/-- Common-back cycle sites are good cycle sites. -/
lemma _root_.LeanCubic.UpperBound.OracleDenseFineRootComplete.CycleSites.GoodCB.good {nf : ℕ} {Δ : Fin nf → Fin k → ℝ} {c : Fin k → ℝ}
    {D : CycleSites k nf} (h : D.GoodCB inp Δ c) : D.Good inp Δ c := h.1

end CommonBack

/-! ### The site rule with a common back title

The rule reads the same recorded arm readings and reserve values as
`OracleDenseFineRootComplete.rootCycleSites`, and places the pairs of common-back cycle sites. When
the preliminary stage chose its sites by this rule, the layout places them so (`site_of_ruleCB`). -/

section RuleCB

open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ stockP)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact ruleExt ruleExt_eq)

variable {n K k : ℕ}

open Classical in
/-- **The site rule of the root nonneutral cycle regime, with a common back title.** From the
recorded arm readings `fg` and reserve values `bVal · sv`, it places the pairs of common-back
cycle sites at their heads and their common back title, and every arm at the depot when there are
none. -/
noncomputable def rootCycleSitesCB : OracleDensePrelimV2.SiteRule n K k :=
  fun inp _ S sv fg _ =>
    if h : ∃ D : CycleSites k S.numForeground,
        D.GoodCB inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i) then
      h.choose.site (depot₀ inp)
    else fun _ _ => depot₀ inp

open Classical in
/-- The site rule with a common back title, on a stock with the parameters that it reads. -/
lemma ruleExt_rootCycleSitesCB (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (hP : P = stockP inp hk)
    (sv : Fin k → ℝ) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    ruleExt rootCycleSitesCB inp hk S sv fg zc =
      if h : ∃ D : CycleSites k S.numForeground,
          D.GoodCB inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i) then
        h.choose.site (depot₀ inp)
      else fun _ _ => depot₀ inp := by
  subst hP
  rw [ruleExt_eq]
  rfl

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The layout places the pairs of the regime's cycles at their heads and their common back
title** when the preliminary stage chose its sites by `rootCycleSitesCB`. -/
theorem site_of_ruleCB (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : RuleSiteFact rootCycleSitesCB inp r)
    (h : ∃ D : CycleSites k r.v2.lay.S.numForeground, D.GoodCB inp (pairD r) (resC r)) :
    r.v2.lay.site = h.choose.site (depot₀ inp) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hP, hs⟩ := hsite hk
  rw [hs, ruleExt_rootCycleSitesCB inp hk r.v2.lay.S hP]
  have e : (fun D : CycleSites k r.v2.lay.S.numForeground =>
      D.GoodCB inp (fun s i => (r.v2.fgRead i s).1 - (r.v2.fgRead i s).2)
        (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i)) =
      fun D => D.GoodCB inp (pairD r) (resC r) := by
    have ec : (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i) = resC r := by
      funext i
      show _ = r.v2.st.c0 i
      rw [hr.v2.c0_eq, hr.v2.sv_eq]
    rw [ec]
    rfl
  have h' : ∃ D : CycleSites k r.v2.lay.S.numForeground,
      D.GoodCB inp (fun s i => (r.v2.fgRead i s).1 - (r.v2.fgRead i s).2)
        (fun i => r.v2.lay.S.bVal i * r.v2.full.sv i) := by
    rw [e]; exact h
  rw [dite_eq_left h', OracleDenseFineRootFinish.choose_congr e h' h]

end RuleCB

end LeanCubic.UpperBound.OracleDenseFineRootCycleComplete

namespace LeanCubic.UpperBound.OracleDenseFineRootCycleComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open scoped BigOperators

/-! ## Part 2: A title without debit is an exact row maximum

The runner of Section F.5 asks, through `OracleDenseF5ProbeBridge.RunHyp.free`, that every row of
every layout has an entry title without debit. Without compression error, such a title attains the
row's common cap, and so it is a row maximum of the recorded scores (`free_attains_cap`). This is
why the cap of an oriented layout cannot be a bound that holds for every orientation, as the
prompt's `cap0` is: a row whose largest score sits at a head or at the back title reaches such a
bound only in some orientations, and in the others it has no title without debit. The cap must be
the row maximum of the chosen orientation. Part 3 shows that the orientation can still be chosen
before this cap is known. -/

section FreeCap

open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **A title without debit attains the common cap**, and every recorded score of its row is at
most the cap, when the state has no compression error. -/
theorem free_attains_cap (hinp : inp.Valid j₀ V) (hext : DenseAuditExtValid j₀ V inp st ext)
    (hb0 : ∀ i, st.bErr i = 0) {a : Fin 2} {i x₀ : Fin k} (hx₀ : (i, x₀) ∈ inp.G.edges)
    (hdeb : ext.debits a i x₀ = []) :
    ext.commonCap a i = inp.A_mod i x₀ + ext.placedVal a i x₀ ∧
      ∀ l, (i, l) ∈ inp.G.edges →
        inp.A_mod i l + ext.placedVal a i l ≤ inp.A_mod i x₀ + ext.placedVal a i x₀ := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hW : 0 < inp.mval V i (st.layout a).child.W_slot.toSet := by
    have h1 := hext.slot_share a i
    have h2 := hinp.mval_pos i
    have h3 : (0 : ℝ) < F_slot k := by
      rw [OracleDensePrelimV2.F_slot_eq]; exact OracleDensePrelim.Fm_pos hk
    nlinarith
  have h0 : listVal (V (inp.reader i)) (ext.debits a i x₀) = 0 := by
    rw [hdeb]; simp [listVal]
  have hle := hext.parent_table_le a i x₀ hx₀
  have hge := hext.parent_table_ge a i x₀ hx₀ (by rw [h0]; linarith)
  rw [h0, hb0 i] at hge
  rw [h0] at hle
  have hcap : ext.commonCap a i = inp.A_mod i x₀ + ext.placedVal a i x₀ := by linarith
  refine ⟨hcap, fun l hl => ?_⟩
  have h1 := hext.parent_table_le a i l hl
  have h2 : 0 ≤ listVal (V (inp.reader i)) (ext.debits a i l) :=
    OracleDenseSmallEPay.listVal_nonneg' _ _
  linarith

end FreeCap

/-! ## Part 3: Choosing the orientation up to row constants

The orientation must be chosen from a table that the trial reads before it fixes the orientation
(`OracleDenseFineRootPassComplete.chooseOrient`), while the cap of each row, and so its debits,
are known only after. We show that this is enough as long as the debit table of the chosen
orientation agrees with the chosen table on the edges of each cycle up to a constant in each row.
An alternating sum reads a table only on the edges of its cycle (`altSum_congr_edges`), and it
ignores row constants (`AltCycle.altSum_add_row_col`). So every cycle that the choice passes, kept
or reversed, has alternating sum at least `g / 2` in the actual table too
(`chooseOrient_rowConst`).

In a trial, the reference buyer would read the table `T` on prefixes of `W_0` cut in each row's
measure at a value that does not depend on the cap, for each orientation of the cycle at the
entry's head. After the choice, row `i`'s cap is its maximum `c_i` in the chosen orientation, and
its debit at every title is the reading interval with its first part `H_i` cut off, where `H_i`
is the prefix at the title attaining `c_i`. Then the reference reading of the debits is `T` minus
the row constant `v_r(H_i)`, and the title attaining `c_i` has no debit. -/

section RowConst

open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (chooseOrient chooseOrient_spec)

variable {k : ℕ}

/-- **An alternating sum reads its table only on the edges of its cycle.** -/
lemma altSum_congr_edges {G : BipOpenGraph (Fin k) (Fin k)} (C : AltCycle G)
    {A B : Fin k → Fin k → ℝ} (h : ∀ e ∈ C.edgeSet, A e.1 e.2 = B e.1 e.2) :
    C.altSum A = C.altSum B := by
  unfold AltCycle.altSum
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h _ (C.mem_edgeSet_fwd u), h _ (C.mem_edgeSet_bwd u)]

/-- **The chosen orientation passes half of the cycles in any table that agrees with the chosen
table on the cycle edges up to row constants.** -/
theorem chooseOrient_rowConst {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {nf : ℕ}
    (D : CycleSites k nf) (cyc : Fin D.c₂ → AltCycle G)
    (hstart : ∀ x : Fin D.c₂, ∃ h2 : 2 ≤ (cyc x).len,
      (cyc x).buyer ⟨0, by omega⟩ = r₀ ∧ (cyc x).title ⟨0, by omega⟩ = D.hd x ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = D.wt x)
    (hback : ∀ x u, (cyc x).title u ≠ D.bk x)
    (T : (Fin nf → Bool) → Fin k → Fin k → ℝ) {g : ℝ}
    (hloc : ∀ e x b i l, l ≠ D.hd x → l ≠ D.bk x →
      T (Function.update e (D.pr x) b) i l = T e i l)
    (href : ∀ e x b, T (Function.update e (D.pr x) b) r₀ (D.hd x) = T e r₀ (D.hd x))
    (hwit : ∀ e x, g ≤ |T (Function.update e (D.pr x) (!e (D.pr x))) (D.wt x) (D.hd x) -
      T e (D.wt x) (D.hd x)|)
    (A : Fin k → Fin k → ℝ) (ρ : Fin k → ℝ)
    (hA : ∀ x, ∀ e ∈ (cyc x).edgeSet,
      A e.1 e.2 = T (D.lift (chooseOrient D cyc T g)) e.1 e.2 + ρ e.1) :
    ∃ P : Finset (Fin D.c₂), D.c₂ ≤ 2 * P.card ∧
      ∀ x ∈ P, ∃ C' : AltCycle G, C'.edgeSet = (cyc x).edgeSet ∧ C'.len = (cyc x).len ∧
        g / 2 ≤ C'.altSum A := by
  obtain ⟨P, hP, hpass⟩ := chooseOrient_spec D cyc hstart hback T hloc href hwit
  refine ⟨P, hP, fun x hx => ?_⟩
  obtain ⟨C', hE, hlen, hg⟩ := hpass x hx
  refine ⟨C', hE, hlen, ?_⟩
  have e1 : C'.altSum A = C'.altSum (fun i l =>
      T (D.lift (chooseOrient D cyc T g)) i l + ρ i + (fun _ => (0 : ℝ)) l) :=
    altSum_congr_edges C' fun e he => by
      rw [hA x e (hE ▸ he), add_zero]
  rw [e1, AltCycle.altSum_add_row_col]
  exact hg

end RowConst

end LeanCubic.UpperBound.OracleDenseFineRootCycleComplete

namespace LeanCubic.UpperBound.OracleDenseFineRootCycleComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim auditPost_disc)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open scoped BigOperators

/-! ## Part 4: The root nonneutral fine step on common-back sites

The step dispatches as `OracleDenseFineRootComplete.runRootFineNonNeutral` does, with the cycle
sites of `rootCycleSitesCB`: the low window runs on the common-back sites, a discrepancy is
returned, a signed pair goes to the low-window tail of `OracleDenseFineRootWit`, which needs no
callback (`runRootWitComplete`), and passed marks go to the passed tail. The one-piece regime is
unchanged: its demand check runs here, and its tail enters as `opTail`, so that
`OracleDenseFineRootOPF5.runRootOPComplete` plugs in.

The passed tail enters as a callback, `RootPassTailCB`. Its obligation is that of
`OracleDenseFineRootFinish.RootPassTail` with three more facts that the step knows: the cycle sites
have a common back title (`CycleSites.GoodCB`), the children of the ready hand-off are linked
(`ChildLink`), and the tail may use the runner `OracleDenseFineRootWit.fineF5RunnerL` itself, so it
receives no runner of Section F.5. The module docstring explains why this module does not build the
passed tail. -/

section Assembly

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open LeanCubic.UpperBound.OracleDenseFineRootComplete
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)

/-- **The passed cycle tail on common-back sites** (Sections E.1, E.3, F.4 and F.5): the oriented
trial, the nominations, the high window of a failed nomination, and Section F.5 with its
calibrated exit. Besides the facts of `OracleDenseFineRootFinish.RootPassTail`, it receives that
the cycle sites have a common back title and that the children of the ready hand-off are linked,
and it returns an outcome with the guarantee of the audit within `31/64` of the level budget. -/
structure RootPassTailCB where
  C_w_pass : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    ((Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) →
    (Fin k → β) → EnclosedLevelInput n K k → (r : FinePrelimReady n K k) →
    CalibrationPrefixResult (Fin k) → (D : CycleSites k r.v2.lay.S.numForeground) →
    (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_pass ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ},
    (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b →
    b ≤ GlobalComplexity.levelsH K + 1 →
    OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm) →
    (∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c)) →
    ∀ (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
      (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ),
    ZeroMErrHyp V inp r.v2 → (∀ a, LoopI K (r.v2.st.layout a).child) →
    ChildLink inp r.v2.st →
    PassCtx C_w j₀ V inp r res D mk hZ → D.GoodCB inp (pairD r) (resC r) →
    r.v2.lay.site = D.site (depot₀ inp) →
    SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run rec blk inp r res D mk hZ)

/-- The constant of the step: that of the probe of Section F.5. -/
noncomputable def C_w_root_cycle_complete : ℝ := C_w_f5_probe

lemma C_w_root_cycle_complete_pos : 0 < C_w_root_cycle_complete := by
  unfold C_w_root_cycle_complete C_w_f5_probe; norm_num

variable {n K k : ℕ}

/-- **The cycle tail at the root, on common-back sites.** -/
noncomputable def rootCycCB (Pt : RootPassTailCB) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    LowOut D.c₂ k → RWTree n (EnclosedLevelOutcome k)
  | .disc o => .pure o
  | .wit x XS YS => OracleDenseFineRootWit.runRootWitComplete rec blk inp r (D.wt x) XS YS
  | .pass mk hZ => Pt.run rec blk inp r res D mk hZ

open Classical in
/-- **The root nonneutral fine step on common-back sites** (Sections E.3, E.4, F.4 and F.5): the
choice between the cycle regime on common-back sites and the one-piece regime, the low window and
its two tails, and the demand check of the one-piece regime, whose tail is `opTail`. -/
noncomputable def runRootFineNonNeutralCB (Pt : RootPassTailCB) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k))
    (opTail : Fin r.v2.lay.S.numForeground → Finset (Fin k) → RWTree n (EnclosedLevelOutcome k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  if h : ∃ D : CycleSites k r.v2.lay.S.numForeground, D.GoodCB inp (pairD r) (resC r) then
    (rootLow inp r res.Z h.choose.wt h.choose.pr).bind
      (rootCycCB Pt rec blk inp r res h.choose)
  else if h2 : ∃ s₀ J, OPReg inp r s₀ J then
    if hb : AuxAllBig r h2.choose then .pure (opPick inp r h2.choose hb.choose)
    else opTail h2.choose h2.choose_spec.choose
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The root nonneutral fine step on common-back sites meets its budget** (Sections E.3, E.4,
F.4 and F.5). At the genuine root of a dense level with a sparse entrance, fine stock,
`heavyBuyer inp` as the reference buyer, a passed calibration, positive reserves, fewer than
`m / 4` pairs with a neutral back, and the sites of `rootCycleSitesCB`, suppose that the children
meet `MasterPost` at level `j + 1`, that the refinement of the matched entries, the loop invariant
and the links of the children hold, and that the passed tail and the one-piece tail meet their
obligations within `31/64` of the level budget. Then the step returns an outcome with the
guarantee of the audit within `32/64` of the level budget. The low-window tail needs no
hypothesis. -/
theorem runRootFineNonNeutralCB_spec (hCw : C_w_root_cycle_complete ≤ C_w)
    (Pt : RootPassTailCB) (hCp : Pt.C_w_pass ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) (eOut k) (rootCand inp)
      Finset.univ).card < r.v2.lay.S.numForeground)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st)
    (hsite : RuleSiteFact rootCycleSitesCB inp r)
    {opTail : Fin r.v2.lay.S.numForeground → Finset (Fin k) → RWTree n (EnclosedLevelOutcome k)}
    (hop : ∀ s₀ J, OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
      SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (opTail s₀ J)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootFineNonNeutralCB Pt rec blk inp r res opTail) := by
  classical
  have hCw' : C_w_f5_probe ≤ C_w := hCw
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hCf' : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw'
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  unfold runRootFineNonNeutralCB
  split_ifs with h h2 hbig
  · set D := h.choose with hDdef
    have hDCB : D.GoodCB inp (pairD r) (resC r) := h.choose_spec
    have hD : D.Good inp (pairD r) (resC r) := hDCB.1
    have hsD : r.v2.lay.site = D.site (depot₀ inp) := site_of_ruleCB hinp hr hsite h
    obtain ⟨hc₂, hw, hgap⟩ := hD.facts
    have hlow := rootLow_spec C_w hinp hr hfine hres hpass hpos hcomp hw hgap
    have hcost := rootLow_cost_le hCf' hinp hc₂
    refine (SpecDep.of_spec hlow).bind fun lo m₁ ⟨hpost, hm₁⟩ => ?_
    have hm₁' : (m₁ : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast hm₁) hcost
    cases lo with
    | disc o =>
        refine .pure ⟨?_, rootLow_disc_post blk hpost⟩
        push_cast; linarith
    | wit x X Y =>
        obtain ⟨hX, hY, -, heq, hgap', hfit⟩ := hpost
        refine (OracleDenseFineRootWit.runRootWitComplete_spec hCw' hinp hdense hroot hedges rec
          blk hBb hb hcontig hrec hr hfine hres hpos hret hz hcls hlink (hw x) hX hY heq hgap'
          (hfit (D.wt x))).mono fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
    | pass mk hZ =>
        refine (Pt.spec C_w hCp V j₀ inp rec blk hBb hb hcontig hrec r res D mk hZ hz hcls hlink
          ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩ hDCB hsD).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · exact (hop _ _ h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ =>
      ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_goodCB_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩

end Assembly

end LeanCubic.UpperBound.OracleDenseFineRootCycleComplete
