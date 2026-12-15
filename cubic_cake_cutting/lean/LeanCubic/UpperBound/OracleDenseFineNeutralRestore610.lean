import LeanCubic.UpperBound.OracleDenseFineNeutralStep

/-!
# The front of the neutral fine-stock step, with the restoration at bank exponent `610`

`OracleDenseFineNeutralStep.runNeutralFineStep_spec` closes the neutral step only under `PassOpen`,
whose first two fields cannot be met as they stand. The posting stage and the probe ask for the
validity of the posted input, whose entrance tolerance the posted shift can break
(`PostedEntrance`). And the restoration on the awarded holdings must fail at the bank exponent
`2000`, where the reserve may dwarf the held chart. This module builds the first half of the step
without either: the packet stage, the miss hand-off, the posting stage, both layouts, and the audit
and the probe on the posted layouts, up to a continuation `kF5` of Section F.5
(`runNeutralFront610`, `runNeutralFront610_spec`, within `33/64` of the level budget). We also
build the reads and the checks of the restoration on the awarded holdings (`restore610`). Only its
settlement, once the checks pass, enters as an input (`SettleValid`), and with it the front has its
guarantee (`runNeutralFront610_settle_spec`).

## The idea

No stage on these paths reads the entrance tolerance of the posted input. So we state their
guarantees for an input with every field of `EnclosedLevelInput.Valid` except
`entrance_shortfall` (`ValidW`), which the posted input has with no condition
(`postInp_validW`). A lemma that never reads the fixed scores holds for such an input through the
same input with zero scores (`zeroA`), which is valid (`ValidW.zv`). The lemmas that read the posted
extension are restated with the weak validity, with the proofs of `OracleDenseF5Probe`,
`OracleDenseHandOff`, `OracleDenseF1Transfer`, `OracleDenseG3F5Bridge`, `OracleDenseF1Complete`,
`OracleDenseF5Recut`, `OracleDenseStockPrelim` and `OracleDenseFineNeutralPost` (Parts 0, 2 and 4).

The probe needs to know that the restoration failed, but we want to ask the restoration only for
failures where the held chart and the reserve `remSlotsNb` meet the bank bound at `N^{-610}`
(`Bank610`). There the reserve is worth at most `N^{610}` times the effective value of the held
chart. So the restated probe takes its failed restoration conditional on a predicate of the layout
and its last step (`KeepFailsX`), and rules out a significant failed restoration only where the
predicate holds (`RecutValidX.no_sig_keepFails`).

## The protocol

1. *The packet stage* (`stepPackets900`, `1/64`): the packet cut of
   `OracleDenseFineNeutral.runPackets`, tested at `κ₉ = N^{-900}` (`StrictPass900`).
2. *A missed packet* goes to `OracleDenseFinePayExits.runMissHandOffComplete` (`19/64`).
3. *Passed packets* go through the arm test of `OracleDenseFineNeutralComplete`, and then
   (`passFront610`) to
   * the posting stage `OracleDenseFineNeutralPost.postStage` (`1/64`),
   * both layouts on the posted children (`OracleDenseMasterV2.runChildLoops`, `2/64`),
   * the audit and the probe `OracleDenseFineNeutralPost.postAuditAndProbe`, with the
     restoration `Rf` on the awarded holdings (`8/64`),
   * and the continuation `kF5` on the result of the probe (`21/64`).

## What the module proves

* *The weak validity* (Part 0): `ValidW`, `ValidW.zv`, `postInp_validW`, and the lemmas that do
  not read the fixed scores, through `zeroA`.
* *The packet stage at `N^{-900}`* (Part 1) fits `1/64` (`stepPackets900_spec`). Passing at
  `N^{-900}` passes the strict test of `OracleDenseFineNeutralPay` (`strictPass_of_900`). A packet
  that misses `N^{-900}` still separates its row from the reference buyer at the calibrated exit,
  since `10 (g_gap + 2 N^{-912}) ≤ N^{-900}` (`κ900_ge`, `not_measFails_of_cal900`), so the complete
  miss hand-off fits `19/64` (`runMissHandOffComplete_spec900`).
* *The posting stage* (Part 2) fits `1/64` without the posted entrance (`postStageW_spec`,
  `PostedExtW`).
* *The audit and the probe* (Part 4) fit `8/64` with a restoration that meets `Restore610Valid`
  within `1/64` per layout (`postAuditAndProbe_spec610`). Their result has the guarantee
  `ProbeData610`: the fields of `PostedProbeData.Valid`, and a failed restoration at `N^{-610}`
  (`keep610`).
* *The front* (Part 5) returns an outcome with the guarantee of the audit within `33/64` for
  `C_w ≥ C_w_neutral_restore610`, when the restoration meets `Restore610Valid` and the
  continuation meets its guarantee within `21/64` on every `F5In`, the eleven standard hypotheses
  of Section F.5 (`runNeutralFront610_spec`).
* *The checks of the restoration* (Part 6). For layout `a`, `restore610` reads the kept outcome's
  held chart, the reserve `C_0`, the recut grants and `remSlotsNb`, within `21007 A_{j-1}` queries
  (`restore_reads_le`). It keeps the outcome when the bank bounds at `N^{-610}` and `N^{-2000}`
  and the checks of `OracleDenseG3F5Bridge.keepProp` on the posted table pass, and hands it to the
  settlement. On exact readings, returning nothing is exactly the failure `KeepFailsX` that the
  probe needs, so the restoration meets `Restore610Valid` once the settlement meets `SettleValid`
  (`restore610_valid`, `runNeutralFront610_settle_spec`).

## Where this departs from the prompt

* *The strict tolerance is `N^{-900}`, not `N^{-16700}`.* At the calibrated exit of the miss
  hand-off the held chart is worth up to `N^{-996}` of the account, with residuals as small as
  `N^{-84}`, so the chart's physical and effective values differ by up to `N^{-912}` of the account.
  The two shares of the missed packet are then separated only if the tolerance exceeds
  `10 (g_gap + 2 N^{-912})` (`OracleDenseFineNeutralPosted.share_gap`). At `N^{-16700}` a missed
  packet need not be measurable. At `N^{-900}` it is, and the untaken packets still move a share of
  `pk.rem` by at most `m N^{-900} N^{610} ≤ N^{-289}` of the held chart's effective value.
* *The settlement of the restoration is an input* (`SettleValid`). The settlement of the prompt
  cannot return a verified outcome in general, for two reasons. An unspent account needs a kind, and
  there is no unmeasured kind: on the whole graph `inp.G`, which is elementary, an account with a
  positive effective value in every row is a division only when two rows' means differ by
  `N^{-c_gap}`. And the child's pruned graph needs the guards of the kept account on the awarded
  holdings, while the awarded scores are bounded by the posted ones from above at every title but
  from below only at the matched title (`awNb_score_le`, `awNb_score_ge`). So the checks that
  pass on the posted table need not pass on the awarded holdings, and `SettleValid` asks the
  settlement to return a verified outcome from the posted checks alone.
* *The restoration and the continuation are families* over the call, the ready hand-off, the
  packets and the posted state (`RestoreFam`, `F5Cont`), since a restoration must read the posted
  state's layouts.
* *The hypotheses of the continuation are bundled* in the structure `F5In`. The posted shortfall,
  the awarded shortfall, the cover of the awarded holdings and the failed restoration are stated
  for every `hk : 1 ≤ k`, as in `PostedProbeData.Valid`.
* *The restated probe is a copy.* `OracleDenseF5Probe` cannot be changed, so its proofs are
  repeated here with `ValidW` and `KeepFailsX`. The trees are those of the original modules.
-/


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 0: The validity of an input without its entrance tolerance -/

section Weak

variable {n K k : ℕ}

/-- **The validity of an input without its entrance tolerance**: every field of
`EnclosedLevelInput.Valid` except `entrance_shortfall`. The posted input meets it, and so does the
call itself. -/
structure ValidW (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) : Prop where
  K_cutoff : K_0_cutoff TK.C_star_trial ≤ K
  K_lt : K < 2 * k
  k_le : k ≤ K
  j₀_pos : 1 ≤ j₀
  j₀_le : j₀ ≤ inp.j
  j_le : inp.j ≤ GlobalComplexity.levelsH K + 1
  dense : inp.j ≤ GlobalComplexity.levelsH K →
    500 * GlobalComplexity.budgetA K inp.j < (inp.G.numEdges : ℝ)
  elementary : inp.G.IsElementary
  matching : inp.G.IsPerfectMatching inp.M₀
  rep_cls : ∀ c, inp.cls (inp.clsRep c) = c
  ref_rep : inp.clsRep (inp.cls inp.r_ref) = inp.r_ref
  vW_pos : 0 < inp.vW
  vW_eq : inp.vW = (V (inp.buyers inp.r_ref)).val inp.W_slot.toSet
  mval_pos : ∀ a, 0 < inp.mval V a inp.W_slot.toSet
  c0_nonneg : ∀ a, 0 ≤ inp.c0_bound a
  c0_deficit : ∀ a b, (a, b) ∈ inp.G.edges →
    inp.A_mod a (inp.M₀ a) - inp.A_mod a b ≤ inp.c0_bound a
  root_identity : inp.j = j₀ → ∀ a, inp.clsRep (inp.cls a) = a
  depot_private : j₀ < inp.j →
    (∀ a, (a, inp.depot) ∈ inp.G.edges → inp.cls a = inp.cls inp.r_ref) ∧
      GlobalComplexity.cutoffD K (inp.j - 1) ≤ inp.G.titleDeg inp.depot
  audience : (inp.activeEdges.card : ℝ) ≤ C_aud * GlobalComplexity.budgetA K (inp.j - 1)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- A valid input meets the weak validity. -/
theorem ValidW.ofValid (h : inp.Valid j₀ V) : ValidW j₀ V inp :=
  ⟨h.K_cutoff, h.K_lt, h.k_le, h.j₀_pos, h.j₀_le, h.j_le, h.dense, h.elementary, h.matching,
    h.rep_cls, h.ref_rep, h.vW_pos, h.vW_eq, h.mval_pos, h.c0_nonneg, h.c0_deficit,
    h.root_identity, h.depot_private, h.audience⟩

lemma ValidW.two_le_k (h : ValidW j₀ V inp) : 2 ≤ k := by
  have h2 := two_le_K_0_cutoff TK.C_star_trial
  have := h.K_cutoff; have := h.K_lt
  omega

lemma ValidW.reader_rep (h : ValidW j₀ V inp) (c : Fin inp.numCls) :
    inp.reader (inp.clsRep c) = inp.buyers (inp.clsRep c) := by
  simp [EnclosedLevelInput.reader, h.rep_cls]

lemma ValidW.vW_eq_mval (h : ValidW j₀ V inp) :
    inp.vW = inp.mval V inp.r_ref inp.W_slot.toSet := by
  rw [h.vW_eq]
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, h.ref_rep]

lemma ValidW.root_reader (h : ValidW j₀ V inp) (hj : inp.j = j₀) (a : Fin k) :
    inp.reader a = inp.buyers a := by
  simp [EnclosedLevelInput.reader, h.root_identity hj a]

variable (inp) in
/-- **The input with its fixed scores at zero.** Every lemma whose statement and further hypotheses
do not read the fixed scores holds for an input with the weak validity, through this input,
which is valid. -/
def zeroA : EnclosedLevelInput n K k := { inp with A_mod := fun _ _ => 0 }

lemma tau0_nonneg (k : ℕ) : 0 ≤ tau_0_tol TK.T_trial k := by
  unfold tau_0_tol
  exact pow_nonneg (inv_nonneg.mpr (by unfold N_prec; positivity)) _

/-- **The input with its fixed scores at zero is valid.** -/
theorem ValidW.zv (h : ValidW j₀ V inp) : (zeroA inp).Valid j₀ V :=
  { K_cutoff := h.K_cutoff
    K_lt := h.K_lt
    k_le := h.k_le
    j₀_pos := h.j₀_pos
    j₀_le := h.j₀_le
    j_le := h.j_le
    dense := h.dense
    elementary := h.elementary
    matching := h.matching
    rep_cls := h.rep_cls
    ref_rep := h.ref_rep
    vW_pos := h.vW_pos
    vW_eq := h.vW_eq
    mval_pos := h.mval_pos
    c0_nonneg := h.c0_nonneg
    c0_deficit := fun a _ _ => by
      show (0 : ℝ) - 0 ≤ inp.c0_bound a
      rw [sub_zero]; exact h.c0_nonneg a
    entrance_shortfall := fun a => by
      refine le_trans (OracleDenseAuditG3.rowShortfall_le_of_forall le_rfl fun l _ => ?_)
        (mul_nonneg (tau0_nonneg k) (h.mval_pos a).le)
      show (0 : ℝ) - 0 ≤ 0
      norm_num
    root_identity := h.root_identity
    depot_private := h.depot_private
    audience := h.audience }

/-- A preliminary state of an input is a preliminary state of the input with zero scores. -/
theorem stZ {st : DensePrelimState n K k} (h : st.Valid j₀ V inp) : st.Valid j₀ V (zeroA inp) :=
  ⟨h.dense_level, h.child_j, h.child_frame, h.child_valid, h.child_reps, h.cover,
    h.slots_disjoint, h.other_whole, h.shell_placed, h.anchor_whole, h.bErr_nonneg,
    h.reserve_le_c0⟩

/-- A layout record of an input is a layout record of the input with zero scores. -/
theorem recZ {C_w : ℝ} {c : EnclosedLevelInput n K k} {steps : List (ChildStep n K k)}
    (h : LayoutRecord.Valid C_w j₀ V inp c steps) : LayoutRecord.Valid C_w j₀ V (zeroA inp) c steps :=
  ⟨h.head, h.chained, h.valid, h.length_le, h.stopped⟩

end Weak

/-! ### The posted input meets the weak validity -/

section PostW

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPost

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The posted input meets the weak validity**, with no condition on its entrance. -/
theorem postInp_validW (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) :
    ValidW j₀ V (postInp inp hk r pk) := by
  refine ⟨hinp.K_cutoff, hinp.K_lt, hinp.k_le, hinp.j₀_pos, hinp.j₀_le, hinp.j_le, hinp.dense,
    hinp.elementary, hinp.matching, hinp.rep_cls, hinp.ref_rep, hinp.vW_pos, hinp.vW_eq,
    hinp.mval_pos, fun a => ?_, fun a b hab => ?_, hinp.root_identity, hinp.depot_private,
    hinp.audience⟩
  · have := hinp.c0_nonneg a
    have : 0 ≤ ∑ l, |postShift inp hk r pk a l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    show 0 ≤ inp.c0_bound a + 2 * ∑ l, |postShift inp hk r pk a l|
    linarith
  · show inp.A_mod a (inp.M₀ a) + postShift inp hk r pk a (inp.M₀ a) -
      (inp.A_mod a b + postShift inp hk r pk a b) ≤
        inp.c0_bound a + 2 * ∑ l, |postShift inp hk r pk a l|
    have h1 := hinp.c0_deficit a b hab
    have h2 : |postShift inp hk r pk a (inp.M₀ a)| ≤ ∑ l, |postShift inp hk r pk a l| :=
      Finset.single_le_sum (f := fun l => |postShift inp hk r pk a l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h3 : |postShift inp hk r pk a b| ≤ ∑ l, |postShift inp hk r pk a l| :=
      Finset.single_le_sum (f := fun l => |postShift inp hk r pk a l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h4 := le_abs_self (postShift inp hk r pk a (inp.M₀ a))
    have h5 := neg_abs_le (postShift inp hk r pk a b)
    linarith

end PostW

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open Set MeasureTheory
open scoped BigOperators

/-! ### The lemmas that do not read the fixed scores

Each of these lemmas holds for an input with the weak validity, through the input with zero
fixed scores (`zeroA`), since neither its statement nor its further hypotheses read the fixed
scores. -/

section Wrap

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

lemma childLevelW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    OracleDenseF1Transfer.ChildLevel K k inp.j :=
  OracleDenseF1Transfer.childLevel (inp := zeroA inp) hinp.zv hdense

lemma tail_carvedW {start : EnclosedLevelInput n K k} (hinp : ValidW j₀ V inp)
    {steps : List (ChildStep n K k)} (hrec : LayoutRecord.Valid C_w j₀ V inp start steps)
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) : Carved t.input.W_slot D :=
  OracleDenseF1Transfer.tail_carved (inp := zeroA inp) hinp.zv (recZ hrec) ht hout

lemma u_child_add_leW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2 ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) :=
  OracleDenseF1Transfer.u_child_add_le (inp := zeroA inp) hinp.zv hdense

lemma a_tol_succ_eqW (hinp : ValidW j₀ V inp) :
    a_tol TK.A_trial k (inp.j + 1) = a_tol TK.A_trial k inp.j / 8 :=
  OracleDenseF1Transfer.a_tol_succ_eq (inp := zeroA inp) hinp.zv

lemma k_le_AW (hinp : ValidW j₀ V inp) : (k : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) :=
  OracleDenseF1Complete.k_le_A (inp := zeroA inp) hinp.zv

lemma one_le_AW (hinp : ValidW j₀ V inp) : (1 : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) :=
  OracleDenseF1Complete.one_le_A (inp := zeroA inp) hinp.zv

theorem sum_rival_length_leW (hinp : ValidW j₀ V inp) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) (l : Fin k → Fin k)
    (hl : ∀ i, (i, l i) ∈ inp.G.edges) :
    ((∑ i, (g (l i)).length : ℕ) : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) :=
  OracleDenseF1Complete.sum_rival_length_le (inp := zeroA inp) hinp.zv hfrag l hl

theorem sum_matched_length_leW (hinp : ValidW j₀ V inp) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) (M : Fin k ≃ Fin k) :
    ((∑ i, (g (M i)).length : ℕ) : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) :=
  OracleDenseF1Complete.sum_matched_length_le (inp := zeroA inp) hinp.zv hfrag M

theorem sum_titleReaders_le_of_frag2W (hinp : ValidW j₀ V inp) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) :
    ((∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) ≤
      (OracleDenseH1Recut.Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) :=
  sum_titleReaders_le_of_frag2 (inp := zeroA inp) hinp.zv hfrag

lemma a_tol_div_ge_of_validW (hinp : ValidW j₀ V inp) :
    (N_prec k)⁻¹ ^ 22 ≤ a_tol TK.A_trial k inp.j / k :=
  OracleDensePrelimFull.a_tol_div_ge_of_valid (inp := zeroA inp) hinp.zv

lemma levelFactsW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    LevelFacts K k inp.j :=
  levelFacts (inp := zeroA inp) hinp.zv hdense

theorem gap_or_tinyTailW (hinp : ValidW j₀ V inp)
    {D Wc : CakeSlot} (hDW : D.toSet ⊆ Wc.toSet) (r₁ r₂ : Fin k)
    (hgap : ypow k 18000 ≤
      |inp.mval V r₁ D.toSet / inp.mval V r₁ Wc.toSet -
        inp.mval V r₂ D.toSet / inp.mval V r₂ Wc.toSet|) :
    (∃ p : Fin k × Fin k,
      entranceGapThreshold k ≤ |normShare V inp p.1 D - normShare V inp p.2 D| ∨
      entranceGapThreshold k ≤ |normShare V inp p.1 Wc - normShare V inp p.2 Wc|) ∨
      OracleDenseF1Transfer.TinyTail V inp Wc :=
  OracleDenseF1Transfer.gap_or_tinyTail (inp := zeroA inp) hinp.zv hDW r₁ r₂ hgap

theorem record_chargeW (hCw : 0 ≤ C_w) (hinp : ValidW j₀ V inp)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) (hav : ChargeAvail inp steps.length G') :
    ∃ c, GlobalComplexity.trialW C_w K inp.j ≤ c ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' c :=
  record_charge hCw (inp := zeroA inp) hinp.zv (stZ hst) a (recZ hrec) ht hout hav

lemma reader_repW (hinp : ValidW j₀ V inp) (i : Fin k) :
    inp.reader (OracleDenseStockPrelim.rep inp i) = inp.reader i :=
  OracleDenseStockPrelim.reader_rep (inp := zeroA inp) hinp.zv i

end Wrap

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open Set MeasureTheory
open scoped BigOperators

/-! ### The lemmas that read the posted extension, for the weak validity -/

section

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}


/-- **The record lift or a tiny tail** (Section F.5, "Excessive difference on the entrance bank").
If the last child of a stopped layout returned a discrepancy on its slot `W_c`, then either the
lift returns an outcome in `3k` queries, or `W_c` is a tiny tail. A tiny tail is never the first
child's slot `W_a`, so the layout has at least two children, and the step before the last one
continued with the tail `W_c`, the graph, the matching and the table of the last child's entrance. -/
theorem liftRecordDiscrepancy_or_tinyTailW {inp : EnclosedLevelInput n K k} (hinp : ValidW j₀ V inp)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) ∨
      (TinyTail V inp t.input.W_slot ∧ Penultimate steps t) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hF := lastFacts hrec ht
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  rw [step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem,
    step_mval hst a hrec hF.mem, disc_eq] at hgap
  rcases gap_or_tinyTailW hinp hDW (rch st a i₁) (rch st a i₂) hgap with hg | htiny
  · left
    unfold liftRecordDiscrepancy
    rw [ht]
    dsimp only
    rw [hout]
    exact liftChildDiscrepancy_some_of_gap hg
  · right
    refine ⟨htiny, ?_⟩
    obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
    have hch : FeedsChain steps := by rw [hsteps]; exact feedsChain_of_indexed _ (hsteps ▸ hrec.chained)
    have h2 : 2 ≤ steps.length := by
      by_contra hlt
      push Not at hlt
      rw [hsteps] at hlt ht
      have hrest : rest = [] := by
        rcases rest with _ | ⟨x, rest⟩
        · rfl
        · simp at hlt
      subst hrest
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      have h0 := htiny ⟨0, by omega⟩
      have hsh := hext.slot_share a ⟨0, by omega⟩
      rw [hs0] at h0
      unfold normShare at h0
      have hw := hinp.mval_pos ⟨0, by omega⟩
      rw [div_lt_iff₀ hw] at h0
      have := two_y500_lt_half_F hk
      nlinarith
    refine ⟨h2, ?_⟩
    obtain ⟨pre, s', hsplit, hfeeds⟩ := exists_penultimate steps hch t ht h2
    obtain ⟨g, T, G', M', newA, hout', -, -, -, -, -, hW, hG, hM, hA⟩ := feeds_cont hfeeds
    exact ⟨pre, s', g, G', M', newA, hsplit, by rw [hout', hW], hG, hM, hA⟩

end

section

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}


/-- The structural hypotheses of the restoration of a tiny tail hold. -/
theorem tail_restoreHypW (hinp : ValidW j₀ V inp) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) :
    RestoreHyp C_w V inp steps.length (layGrants st a steps) (fun l => (st.layout a).placed l)
      (ext.placedVal a) (listGrants steps) (layReserve st a) (tailProp t D) ∧
    Carved t.input.W_slot D := by
  have hF := lastFacts hrec ht
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  rw [disc_eq] at hgap
  unfold EnclosedLevelInput.mval at hgap
  have hne : D.toSet.Nonempty := nonempty_of_gap (ypow_pos hk 18000) hgap
  have hcarve : Carved t.input.W_slot D := Carved.of_subset hDW hne
  refine ⟨⟨?_, heldOK_carve hk _ _, ?_, hF.valid.matching, fun l => rfl,
    fun i l hil => hext.placedVal_eq a i l hil, fun T G' M' hp _ => by cases hp⟩, hcarve⟩
  · show SlotCover inp.W_slot (layGrants st a steps)
      ((carveE t.input.W_slot D).map TK.WeightedSlot.slot ++ (layReserve st a).toList)
    rw [carveE_slots]
    have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
        ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) (listGrants steps)
        [t.input.W_slot] := by
      rw [TK.slotListSet_singleton]
      have := hF.cover
      rw [hout] at this
      simpa [outRest] using this
    have h₃ := h₁.refine h₂
    have h₄ : SetCover (TK.slotListSet [t.input.W_slot]) (fun _ : Fin k => [])
        [t.input.W_slot.prefixAt D.leftEnd, D, t.input.W_slot.suffixAt D.rightEnd] := by
      have := SetCover.held (k := k) _ (carve_pw hcarve)
      rw [carve_set hcarve] at this
      rw [TK.slotListSet_singleton]
      exact this
    have h₅ := h₃.refine h₄
    unfold layReserve
    rw [head?_toList hres]
    have e : (fun b => ((st.layout a).placed b ++ listGrants steps b) ++ ([] : List CakeSlot)) =
        layGrants st a steps := by
      funext b; simp [layGrants]
    rw [e] at h₅
    exact h₅.toSlotCover
  · show t.input.G.edges ⊆ inp.G.edges
    have := hF.graph; rw [hGc] at this; exact this

end

section

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}


/-- The structural hypotheses of the restoration of layout `a` hold. -/
theorem layout_restoreHypW (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    (hinp : ValidW j₀ V inp) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {p : Proposal k} (hp : proposalOf t.out = some p) :
    RestoreHyp C_w V inp steps.length (layGrants st a steps) (fun l => (st.layout a).placed l)
      (ext.placedVal a) (listGrants steps) (layReserve st a) p := by
  have hF := lastFacts hrec ht
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hcfr := hst.child_frame a
  have hcj := hst.child_j a
  have hlev : t.input.j = inp.j + 1 := hF.level.trans hcj
  have hGsub : t.input.G.edges ⊆ inp.G.edges := by
    have := hF.graph; rw [hcfr.2.2.2] at this; exact this
  -- the kept outcome's pieces, graph and matching
  have key : outRest t.input.W_slot t.out = p.held.map TK.WeightedSlot.slot ∧
      p.graph.edges ⊆ t.input.G.edges ∧ p.graph.IsPerfectMatching p.matching ∧
      HeldOK K inp.j p.held := by
    have hs := hF.sem
    unfold proposalOf at hp
    split at hp
    · rename_i g T G' M' newA hout
      cases hp
      rw [hout] at hs
      exact ⟨by rw [hout]; rfl, hs.2.2.1, hs.2.2.2.2.1, heldOK_plain hk T⟩
    · rename_i acct kind hout
      cases hp
      rw [hout] at hs
      have hv := hs.1
      refine ⟨by rw [hout]; rfl, hv.G_div_sub, hv.matching, ⟨hv.refund_nonneg, hv.residual_floor, hv.stat_mem,
        ?_⟩⟩
      have := hv.refund_titles
      rw [refundTitles_eq, hlev] at this
      exact this
    · cases hp
  obtain ⟨hrest, hgr, hmat, hheld⟩ := key
  have hcov : SlotCover inp.W_slot (layGrants st a steps)
      (p.held.map TK.WeightedSlot.slot ++ (layReserve st a).toList) := by
    have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
        ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) (listGrants steps)
        (p.held.map TK.WeightedSlot.slot) := by
      rw [TK.slotListSet_singleton, ← hrest]; exact hF.cover
    have h₃ := h₁.refine h₂
    unfold layReserve
    rw [head?_toList hres]
    exact h₃.toSlotCover
  refine ⟨hcov, hheld, hgr.trans hGsub, hmat, fun l => rfl, fun i l hil => hext.placedVal_eq a i l hil,
    ?_⟩
  intro T G' M' hpc hav
  unfold proposalOf at hp
  split at hp
  · rename_i g T₀ G₀ M₀ newA hout
    rw [hpc] at hp
    cases hp
    exact record_chargeW hCw hinp hst a hrec ht hout hav
  · rw [hpc] at hp; cases hp
  · cases hp

end

section

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}


/-- The recut grants of layout `a` and the held pieces of its kept outcome cover the call's slot,
with the layout's reserve. -/
theorem recut_coverW (hinp : ValidW j₀ V inp) (hst : st.Valid j₀ V inp) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {p : Proposal k} (hp : keptProp t = some p)
    {recut : Fin k → List CakeSlot}
    (hcov : SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) :
    SlotCover inp.W_slot (intactGrants st a recut)
      (p.held.map TK.WeightedSlot.slot ++ (layReserve st a).toList) := by
  have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
      ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
  unfold layReserve
  rw [head?_toList hres]
  unfold keptProp at hp
  split at hp
  · rename_i g T G' M' newA hout
    cases hp
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut
        ((Proposal.cont T G' M').held.map TK.WeightedSlot.slot) := by
      rw [TK.slotListSet_singleton]
      rw [hout] at hcov
      exact hcov
    exact (h₁.refine h₂).toSlotCover
  · rename_i acct kind hout
    cases hp
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut
        ((Proposal.div acct.E acct.G_div acct.M_acct kind).held.map TK.WeightedSlot.slot) := by
      rw [TK.slotListSet_singleton]
      rw [hout] at hcov
      exact hcov
    exact (h₁.refine h₂).toSlotCover
  · rename_i D i₁ i₂ hout
    cases hp
    have hcarve := tail_carvedW hinp hrec ht hout
    show SlotCover inp.W_slot (intactGrants st a recut)
      ((carveE t.input.W_slot D).map TK.WeightedSlot.slot ++ (st.layout a).reserve)
    rw [carveE_slots]
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut [t.input.W_slot] := by
      rw [TK.slotListSet_singleton]
      rw [hout] at hcov
      simpa [outRest] using hcov
    have h₃ := h₁.refine h₂
    have h₄ : SetCover (TK.slotListSet [t.input.W_slot]) (fun _ : Fin k => [])
        [t.input.W_slot.prefixAt D.leftEnd, D, t.input.W_slot.suffixAt D.rightEnd] := by
      have := SetCover.held (k := k) _ (carve_pw hcarve)
      rw [carve_set hcarve] at this
      rw [TK.slotListSet_singleton]
      exact this
    have h₅ := h₃.refine h₄
    have e : (fun b => ((st.layout a).placed b ++ recut b) ++ ([] : List CakeSlot)) =
        intactGrants st a recut := by
      funext b; simp [intactGrants]
    rw [e] at h₅
    exact h₅.toSlotCover
  · cases hp

/-- The structural hypotheses of the restoration of layout `a` on its recut grants. -/
theorem recut_restoreHypW (hCw : 0 ≤ C_w) (hinp : ValidW j₀ V inp) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {p : Proposal k} (hp : keptProp t = some p)
    {recut : Fin k → List CakeSlot}
    (hcov : SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) :
    RestoreHyp C_w V inp steps.length (intactGrants st a recut) (fun l => (st.layout a).placed l)
      (ext.placedVal a) recut (layReserve st a) p := by
  have hc := recut_coverW hinp hst a hres hrec ht hp hcov
  by_cases hd : ∃ D i₁ i₂, t.out = .discrepancy D i₁ i₂
  · obtain ⟨D, i₁, i₂, hout⟩ := hd
    have hpe : p = tailProp t D := by
      simp only [keptProp, hout, Option.some.injEq] at hp
      exact hp.symm
    subst hpe
    have h := (tail_restoreHypW hinp hst hext a hres hrec ht hout).1
    exact ⟨hc, h.held, h.graph_sub, h.matching, fun l => rfl, h.pre_eq, h.charge⟩
  · push Not at hd
    have h := layout_restoreHypW hCw hinp hst hext a hres hrec ht (keptProp_cont hp hd)
    exact ⟨hc, h.held, h.graph_sub, h.matching, fun l => rfl, h.pre_eq, h.charge⟩

end

section

open LeanCubic.UpperBound.OracleDenseF5Recut

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k}


/-- **The last child's account on the recut grants.** The recut grants of layout `a`, the last
child's held chart and the layout's reserve cover the call's slot, the chart is inherited, and the
matching is a perfect matching of the call's graph. -/
theorem last_child_factsW (hCw : 0 ≤ C_w) (hinp : ValidW j₀ V inp) (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {recut : Fin k → List CakeSlot}
    (hcov : SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) :
    SlotCover inp.W_slot (intactGrants st a recut)
        ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot ++ (layReserve st a).toList) ∧
      HeldOK K inp.j (OracleDenseHandOff.lastHeld t) ∧
      inp.G.IsPerfectMatching (OracleDenseHandOff.lastMatch t) := by
  cases hp : keptProp t with
  | some p =>
      have hR := recut_restoreHypW hCw hinp hst hext a hres hrec ht hp hcov
      obtain ⟨e1, e2⟩ := keptProp_last hp
      rw [← e1, ← e2]
      exact ⟨hR.cover, hR.held, fun i => hR.graph_sub (hR.matching i)⟩
  | none =>
      -- the last child completed: its slot is granted whole
      have hdone : ∃ g M, t.out = .completed g M := by
        unfold keptProp at hp
        split at hp
        · cases hp
        · cases hp
        · cases hp
        · rename_i g M hout; exact ⟨g, M, hout⟩
      obtain ⟨g, M, hout⟩ := hdone
      have hF := lastFacts hrec ht
      have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
      have hsem := hF.sem
      rw [hout] at hsem
      obtain ⟨hlH, hlM, -⟩ := OracleDenseHandOff.last_of_done (K := K) hout inp.j
      rw [hlH, hlM]
      refine ⟨?_, ⟨fun e he => (List.not_mem_nil he).elim, fun e he => (List.not_mem_nil he).elim,
        fun e he => (List.not_mem_nil he).elim, ?_⟩, fun i => ?_⟩
      · have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
            ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) :=
          SetCover.ofSlotCover (hst.cover a)
        have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut [] := by
          rw [TK.slotListSet_singleton]
          rw [hout] at hcov
          simpa [outRest] using hcov
        have h₃ := (h₁.refine h₂).toSlotCover
        unfold layReserve
        rw [head?_toList hres]
        simp only [List.map_nil, List.nil_append]
        have e : intactGrants st a recut = fun b => (st.layout a).placed b ++ recut b := rfl
        rw [e]
        simpa using h₃
      · have : titlesOf ([] : List (TK.WeightedSlot (Fin k))) = ∅ := by
          unfold titlesOf; simp
        rw [this, Finset.card_empty]; exact Nat.zero_le _
      · have h1 := hsem.2.1 i
        have h2 := hF.graph h1
        rw [hGc] at h2
        exact h2

end

section

open LeanCubic.UpperBound.OracleDenseHandOff

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}


/-- **A continuation on the whole entrance graph.** -/
theorem last_cont_boundW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b -
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M' i) ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * (V ((st.layout a).child.reader i)).val T.toSet := by
  have hlev := childLevelW hinp hdense
  set c := (st.layout a).child with hcdef
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
    exact (Option.some.inj ht).symm
  have hframe := chain_frame s rest hch
  have hrd : ∀ u ∈ s :: rest, ∀ i, u.input.reader i = c.reader i := fun u hu i => by
    rw [(hframe u hu).2.2.2.2 i, hs0]
  have hlevs : ∀ u ∈ s :: rest, gamma_margin K u.input.j = gamma_margin K (inp.j + 1) ∧
      u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
    fun u hu => by rw [(hframe u hu).1, hs0, hcj]; exact ⟨rfl, rfl⟩
  have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by linarith [hlev.γ_ge]
  have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
    rw [← htl]; exact hout
  obtain ⟨hS, hL⟩ := chain_continuation_scores c.reader hγ1 hlev.u_nonneg s rest hch hsems hrd
    hlevs g T G' M' newA hlast'
  rw [hs0] at hS hL
  rw [hGc] at hL
  exact chain_full_bound (inT := fun l => (i, l) ∈ G'.edges)
    (inG := fun l => (i, l) ∈ inp.G.edges)
    (by linarith [hlev.γ_ge, hlev.u_le_a, hlev.a_le_one]) hlev.u_nonneg ((V _).val_nonneg _)
    (fun l hl => hS i l hl) (fun b hb hb' => hL i b hb hb') hb

/-- **A discrepancy on a tiny tail, on the whole entrance graph.** The last child's grants are
nothing, so the scores are those at its entrance, which the continuation before it bounds. -/
theorem last_tail_boundW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    {D : CakeSlot} {i₁ i₂ : Fin k} (hout : t.out = .discrepancy D i₁ i₂)
    (hpen : Penultimate steps t) (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b -
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i
          (t.input.M₀ i) ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) *
        (V ((st.layout a).child.reader i)).val t.input.W_slot.toSet := by
  have hlev := childLevelW hinp hdense
  set c := (st.layout a).child with hcdef
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨-, pre, s, g, G', M', newA, hsplit, -, -, -, -⟩ := hpen
  have hch := entrance_chain hrec hsplit
  rw [hcj] at hch
  have hgr : ∀ x, listGrants steps x = listGrants (pre ++ [s]) x := by
    intro x
    rw [hsplit, show pre ++ [s, t] = (pre ++ [s]) ++ [t] by simp]
    exact listGrants_append_disc _ t hout x
  have hX : ∀ x, chainScore V c.reader c.A_mod steps i x =
      chainScore V c.reader c.A_mod (pre ++ [s]) i x := by
    intro x; unfold chainScore; rw [hgr]
  rw [hX, hX]
  exact chain_full_bound (inT := fun l => (i, l) ∈ t.input.G.edges)
    (inG := fun l => (i, l) ∈ c.G.edges) (by linarith [hlev.γ_ge, hlev.u_le_a, hlev.a_le_one])
    hlev.u_nonneg ((V _).val_nonneg _) (fun l hl => hch.open_le i l hl)
    (fun b hb hb' => hch.closed i b hb hb') (by rw [hGc]; exact hb)

/-- **An unspent account on the whole entrance graph** (Section F.5). Every title of the call's
graph, refunds included, trails the account's matched title by at most `a_{j+1}/k` times the
effective value of the held chart. A title that the account pruned even trails it, since its guard
leads it by `(γ - u)` times the held chart. -/
theorem last_div_boundW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E b) -
      (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (acct.M_acct i) +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E (acct.M_acct i)) ≤
      a_tol TK.A_trial k (inp.j + 1) / k *
        TK.wslotEffVal (V ((st.layout a).child.reader i)) acct.E ∧
    ((i, b) ∉ acct.G_div.edges →
      (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b +
          TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E b) -
        (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (acct.M_acct i) +
          TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E (acct.M_acct i)) ≤ 0) := by
  have hlev := childLevelW hinp hdense
  have hk := hlev.hk
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hV, -⟩ := hs
  set E := acct.E with hEdef
  set G' := acct.G_div with hG'def
  set M := acct.M_acct with hMdef
  have hcovT : SetCover t.input.W_slot.toSet acct.grants (E.map TK.WeightedSlot.slot) :=
    SetCover.ofSlotCover hV.cover
  have hEpw : (E.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := hcovT.rest_pw
  have hlg : ∀ x, (acct.grants x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  set γ := gamma_margin K (inp.j + 1) with hγdef
  set u := u_cont_tol TK.T_trial K k (inp.j + 1) with hudef
  set a' := a_tol TK.A_trial k (inp.j + 1) / k with ha'def
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 1 ≤ γ - u := by have := hlev.γ_ge; linarith
  have hXsplit : ∀ i l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l +
        (V (c.reader i)).val (TK.slotListSet (acct.grants l)) := by
    intro i l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ acct.grants l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (acct.grants l)) =
        listVal (V (c.reader i)) (acct.grants l) := val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ i l, (i, l) ∈ t.input.G.edges →
      t.input.score V acct.grants i l = chainScore V c.reader c.A_mod steps i l := by
    intro i l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hDT : G'.edges ⊆ t.input.G.edges := hV.G_div_sub
  have hMD : ∀ i, (i, M i) ∈ G'.edges := hV.matching
  have hM₀ : ∀ i, (i, t.input.M₀ i) ∈ t.input.G.edges := hF.valid.matching
  have hHeld : HeldOK K inp.j E := by
    refine ⟨hV.refund_nonneg, hV.residual_floor, hV.stat_mem, ?_⟩
    have := hV.refund_titles
    rw [refundTitles_eq, hF.level, hcj] at this
    exact this
  have hC1 : ∀ l, (i, l) ∈ G'.edges →
      (chainScore V c.reader c.A_mod steps i l + TK.wslotRefundVal (V (c.reader i)) E l) -
        (chainScore V c.reader c.A_mod steps i (M i) +
          TK.wslotRefundVal (V (c.reader i)) E (M i)) ≤
        a' * TK.wslotEffVal (V (c.reader i)) E := by
    intro l hl
    have h1 := BipOpenGraph.sub_le_rowShortfall (acct.effScore V t.input) M hl
    have h2 := hV.shortfall i
    unfold EnclosedAccount.effScore at h1
    unfold EnclosedAccount.effVal at h2
    rw [hscore i l (hDT hl), hscore i (M i) (hDT (hMD i)), hF.reader i] at h1
    rw [hF.reader i, hF.level, hcj] at h2
    exact h1.trans h2
  have hC2 : ∀ b, (i, b) ∈ t.input.G.edges → (i, b) ∉ G'.edges →
      ∃ w, (i, w) ∈ G'.edges ∧
      γ * (V (c.reader i)).val (TK.wslotSet E) ≤
        chainScore V c.reader c.A_mod steps i w - chainScore V c.reader c.A_mod steps i b := by
    intro b hb hbD
    obtain ⟨w, hw, hlead⟩ := hV.guarded i b hb hbD
    refine ⟨w, hw, ?_⟩
    rw [hscore i w (hDT hw), hscore i b hb, hF.level, hcj] at hlead
    unfold EnclosedLevelInput.mval at hlead
    rw [hF.reader i] at hlead
    exact hlead
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  have hXp0 : 0 ≤ chainScore V c.reader c.A_mod pre i x₀ := by
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _
  have hmodel := acct_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
      (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
      (g := fun l => (V (c.reader i)).val (TK.slotListSet (acct.grants l)))
      (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
      (ev := TK.wslotEffVal (V (c.reader i)) E) (μE := (V (c.reader i)).val (TK.wslotSet E))
      (μT := (V (c.reader i)).val t.input.W_slot.toSet) (a' := a') (γ := γ) (u := u)
      (inD := fun l => (i, l) ∈ G'.edges) (inT := fun l => (i, l) ∈ t.input.G.edges)
      (inG := fun l => (i, l) ∈ inp.G.edges) (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀)
      (fun l => hXsplit i l) (fun l => (V _).val_nonneg _)
      (fun l => held_refundVal_nonneg hHeld _ l) (held_effVal_nonneg hHeld hk _)
      (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l)
      (fun l => setCover_val_le hcovT _ l) ((V _).val_nonneg _) hlev.a_le_one hγu hlev.u_nonneg
      (hM₀ i) hC1 hC2 (fun b hb hbT => hclosed i b (by rw [hGc]; exact hb) hbT) hx₀ hXp0
  exact div_full_bound (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
    (inD := fun l => (i, l) ∈ G'.edges) (inG := fun l => (i, l) ∈ inp.G.edges)
    (fun l => held_refundVal_nonneg hHeld _ l)
    (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l) (held_effVal_nonneg hHeld hk _)
    hγu ((V _).val_nonneg _) hlev.a_le_one hC1 hmodel.2 hb

/-- **A completion on the whole entrance graph.** The completion's matched title leads every title
of the call's graph in the child's model, and it is worth at least zero, so its debit is never
clipped. -/
theorem last_done_boundW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {M : Fin k ≃ Fin k}
    (hout : t.out = .completed g M)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) (i : Fin k) :
    (∀ b, (i, b) ∈ inp.G.edges →
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M i)) ∧
    0 ≤ chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M i) := by
  have hlev := childLevelW hinp hdense
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hcov, hMt, hfav⟩ := hs
  have hcovT : SetCover t.input.W_slot.toSet g [] := SetCover.ofSlotCover hcov
  have hlg : ∀ x, (g x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  have hγu : 1 ≤ gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1) := by
    have := hlev.γ_ge; have := hlev.u_le_a.trans hlev.a_le_one; linarith
  have hXsplit : ∀ l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l + (V (c.reader i)).val (TK.slotListSet (g l)) := by
    intro l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ g l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (g l)) = listVal (V (c.reader i)) (g l) :=
      val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ l, (i, l) ∈ t.input.G.edges →
      t.input.score V g i l = chainScore V c.reader c.A_mod steps i l := by
    intro l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hgT : ∀ l, (V (c.reader i)).val (TK.slotListSet (g l)) ≤
      (V (c.reader i)).val t.input.W_slot.toSet := fun l => (V _).val_mono (hcovT.grant_subset l)
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  have hXp0 : 0 ≤ chainScore V c.reader c.A_mod pre i x₀ := by
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _
  refine done_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
    (g := fun l => (V (c.reader i)).val (TK.slotListSet (g l)))
    (μT := (V (c.reader i)).val t.input.W_slot.toSet)
    (inT := fun l => (i, l) ∈ t.input.G.edges) (inG := fun l => (i, l) ∈ inp.G.edges)
    (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀) hXsplit (fun l => (V _).val_nonneg _) hgT
    hγu ((V _).val_nonneg _) (fun l hl => ?_) (hF.valid.matching i)
    (fun b hb hbT => hclosed i b (by rw [hGc]; exact hb) hbT) hx₀ hXp0
  have h := hfav i l hl
  rw [hscore l hl, hscore (M i) (hMt i)] at h
  exact h

/-- **The last child's account on the whole entrance graph** (Section F.5, all four outcomes).
For a layout whose last child's discrepancy was not lifted (`NoLift`), and whose rows have an
entry title without debit, `LastBound` holds. -/
theorem last_full_graphW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) :
    LastBound V inp st a steps := by
  intro t ht i b hb
  rcases hto : t.out with
    ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_done (K := K) hto inp.j
    rw [h1, h2, h3]
    have := (last_done_boundW hinp hdense hst hext a hrec ht hto hfree i).1 b hb
    simp only [TK.wslotRefundVal, TK.wslotEffVal, List.map_nil, List.sum_nil, add_zero, zero_mul]
    linarith
  · obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    rw [h1, h2, h3, OracleDenseG3Restore.effVal_plain]
    have := last_cont_boundW hinp hdense hst a hrec ht hto i b hb
    simp only [TK.wslotRefundVal, plainSlot, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_mul, add_zero]
    exact this
  · obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    rw [h1, h2, h3]
    exact (last_div_boundW hinp hdense hst hext a hrec ht hto hfree i b hb).1
  · obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    rw [h1, h2, h3, refundVal_carve, refundVal_carve,
      effVal_carve (tail_carvedW hinp hrec ht hto)]
    have := last_tail_boundW hinp hdense hst a hrec hto (hnl t ht D i₁ i₂ hto).2 i b hb
    simpa using this

end

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseHandOff
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 4: The probe of Section F.5 for an input with the weak validity

`OracleDenseF5Probe.runF5RecutProbe_spec` asks for a valid input, but never reads its entrance
tolerance. We restate its hypotheses with the weak validity (`ProbeHypW`), and with a failed
restoration that may be conditional on a predicate `Xk` of the layout and its last step
(`KeepFailsX`): the probe then rules out a significant failed restoration only where `Xk` holds
(`RecutValidX.no_sig_keepFails`). The proofs are those of `OracleDenseF5Probe`. -/

section ProbeDefs

open LeanCubic.UpperBound.OracleDenseF5Probe

variable {n K k : ℕ}

/-- **A failed restoration where `Xk` holds**: the kept outcome of the last step `t` fails the bank
bound or the checks of the restoration whenever `Xk t` holds. -/
def KeepFailsX (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) (Xk : ChildStep n K k → Prop) : Prop :=
  ∀ t p, steps.getLast? = some t → keptProp t = some p → Xk t →
    ¬ ((∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) +
        inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) p.held) ∧
      KeepOK V inp steps.length (intactGrants st a recut) p)

/-- **The hypotheses of the probe**, with the weak validity and a conditional failed
restoration. -/
structure ProbeHypW (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (spareHost : Fin 2 → CakeSlot) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (Xk : Fin 2 → ChildStep n K k → Prop) : Prop where
  inp_valid : ValidW j₀ V inp
  dense : inp.j ≤ GlobalComplexity.levelsH K
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  spare_sub : ∀ a, (spareHost a).toSet ⊆ inp.W_slot.toSet
  spare_disj : ∀ a, Disjoint (st.layout a).child.W_slot.toSet (spareHost a).toSet
  spare_fit : ∀ a r, (V (inp.reader r)).val (st.layout a).child.W_slot.toSet / 2 ≤
    (V (inp.reader r)).val (spareHost a).toSet
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)
  div_len : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
    acct.E.length ≤ divSlotCap K (inp.j + 1)
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  no_lift : ∀ a, NoLift V inp (steps a)
  frag : ∀ a, DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a (recut a))
  keep_fails : ∀ a, KeepFailsX V inp st a (steps a) (recut a) (Xk a)

/-- **The guarantee of the probe's result**, with a significant demand where `Xk` holds. -/
structure RecutValidX (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (spareHost : Fin 2 → CakeSlot) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (Xk : Fin 2 → ChildStep n K k → Prop)
    (res : RecutProbeRes k) : Prop where
  D_nonneg : ∀ i, 0 ≤ res.D_tr i
  D_fit : ∀ i, KtaxF k * res.D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < res.D_tr i → ∃ w, res.wit i = some w ∧ w.r_other = rch st w.lay i ∧
    inp.reader w.r_other ≠ inp.reader i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost w.lay).toSet ∧
    Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    res.D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  short_bound : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
        (lastMatch t) i ≤
      (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
        st.bErr i + res.D_tr i
  unclipped : ∀ a t, (steps a).getLast? = some t → ∀ i,
    listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet
  no_sig_keepFails : ∀ a t, (steps a).getLast? = some t → Xk a t → BankOK V inp st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + res.D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

/-- What the probe returns: a verified outcome, or a valid result. -/
def ProbePostX (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (Xk : Fin 2 → ChildStep n K k → Prop) :
    EnclosedLevelOutcome k ⊕ RecutProbeRes k → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr res => RecutValidX V inp st ext spareHost steps recut Xk res

end ProbeDefs

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}
variable {Xk : Fin 2 → ChildStep n K k → Prop}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}


/-- **The held chart of the last child, and its matching.** Its slots lie in the child's slot and
are disjoint, its refund rates are nonnegative, its residuals are at least `N^{-84}`, its tolerance
lies in `[0, 1]`, and its matching uses edges of the call's graph. -/
theorem lastHeld_factsW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) :
    HeldFacts (st.layout a).child.W_slot.toSet (lastHeld t) (lastTol K k inp.j t) ∧
      ∀ i, (i, lastMatch t i) ∈ inp.G.edges := by
  have hlev := childLevelW hinp hdense
  have hk := hlev.hk
  have hF := lastFacts hrec ht
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have hgr : t.input.G.edges ⊆ inp.G.edges := by have := hF.graph; rwa [hGc] at this
  have hcov := hF.cover
  have hs := hF.sem
  have ha0 : 0 ≤ a_tol TK.A_trial k (inp.j + 1) / k := by
    have := a_tol_nonneg hk TK.A_trial (inp.j + 1); positivity
  have hu1 : u_cont_tol TK.T_trial K k (inp.j + 1) ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hplain : ∀ S : CakeSlot, ∀ e ∈ [plainSlot (k := k) S], ypow k 84 ≤ TK.wslotResidual e := by
    intro S e he
    rw [List.mem_singleton] at he; subst he
    simp only [TK.wslotResidual, plainSlot, Finset.sum_const_zero, sub_zero]
    exact ypow_le_one hk 84
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_done (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs
    refine ⟨⟨fun e he => (List.not_mem_nil he).elim, List.Pairwise.nil,
      fun e he => (List.not_mem_nil he).elim, fun e he => (List.not_mem_nil he).elim, le_rfl,
      zero_le_one⟩, fun i => hgr (hs.2.1 i)⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    have hT : T.toSet ⊆ (st.layout a).child.W_slot.toSet :=
      (subset_slotListSet List.mem_cons_self).trans hcov.rest_subset
    refine ⟨⟨fun e he => ?_, List.pairwise_singleton _ _, fun e he l => ?_, hplain T,
      hlev.u_nonneg, hu1⟩, fun i => hgr (hs.2.2.1 (hs.2.2.2.2.1 i))⟩
    · rw [List.mem_singleton] at he; subst he; exact hT
    · rw [List.mem_singleton] at he; subst he; simp [plainSlot]
  · obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    obtain ⟨hV, -⟩ := hs
    refine ⟨⟨fun e he => ?_, hcov.rest_pw, hV.refund_nonneg, fun e he => ?_, ha0,
      hlev.a_le_one⟩, fun i => hgr (hV.G_div_sub (hV.matching i))⟩
    · exact (subset_slotListSet (List.mem_map_of_mem he)).trans hcov.rest_subset
    · rw [← floor_eq]; exact hV.residual_floor e he
  · obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    have hcar := tail_carvedW hinp hrec ht hto
    have hWc : t.input.W_slot.toSet ⊆ (st.layout a).child.W_slot.toSet :=
      (subset_slotListSet List.mem_cons_self).trans hcov.rest_subset
    refine ⟨⟨fun e he => ?_, ?_, fun e he l => ?_, fun e he => ?_, hlev.u_nonneg, hu1⟩,
      fun i => hgr (hF.valid.matching i)⟩
    · simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (CakeSlot.prefixAt_subset _ _).trans hWc
      · exact hs.1.trans hWc
      · exact (CakeSlot.suffixAt_subset _ _).trans hWc
    · rw [carveE_slots]; exact carve_pw hcar
    · simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    · have : TK.wslotResidual e = 1 := by
        simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [TK.wslotResidual]
      rw [this]; exact ypow_le_one hk 84

/-- **A row's comparison in the child's model** (Section F.5, `μ`-order). The child reader of
row `i` values the signed comparison of `l` against the matched title at most `0`. -/
theorem child_signedW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {β' : Type*} [DecidableEq β'] {blk : Fin k → β'} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i) ++ recut l) -
        listVal (V (inp.reader (rch st a i))) (ext.debits a i l ++ recut (lastMatch t i)) ≤
      ((lastHeld t).map fun e => cfOf (lastTol K k inp.j t) (lastMatch t i) l e *
        (V (inp.reader (rch st a i))).val e.slot.toSet).sum := by
  obtain ⟨hpw, -, hval⟩ := recut_transfer_facts hst hrec hok
  have hLB := last_full_graphW hinp hdense hst hext a hrec hnl hfree t ht i l hil
  have hm := (lastHeld_factsW hinp hdense hst a hrec ht).2 i
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hil, chain_list hst hext a steps hpw hval hm] at hLB
  rw [hr] at hLB
  rw [sum_cf_split, listVal_append, listVal_append]
  unfold TK.wslotRefundVal TK.wslotEffVal at hLB
  linarith

/-- **A matched debit is worth at most `2 μ(W_a)` to the child reader.** The row has an entry title
without debit, and the child's account bounds its comparison with the matched title. -/
theorem child_clipW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {β' : Type*} [DecidableEq β'] {blk : Fin k → β'} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) (i : Fin k) :
    listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i)) ≤
      2 * (V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet := by
  have hk : 1 ≤ k := (childLevelW hinp hdense).hk
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  obtain ⟨hH, hM⟩ := lastHeld_factsW hinp hdense hst a hrec ht
  have hLB := last_full_graphW hinp hdense hst hext a hrec hnl hfree t ht i x₀ hx₀
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hx₀, chain_list hst hext a steps hpw hval (hM i)] at hLB
  rw [hr, hdeb] at hLB
  set μ := V (inp.reader (rch st a i))
  set E := lastHeld t
  set β := lastTol K k inp.j t
  set m := lastMatch t i
  have hg0 : 0 ≤ listVal μ (recut x₀) := listVal_nonneg _ _
  have hrf0 : 0 ≤ TK.wslotRefundVal μ E x₀ := by
    unfold TK.wslotRefundVal
    exact List.sum_nonneg fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hH.ref e he x₀) (μ.val_nonneg _)
  -- the matched refund and the tolerance fit the physical value of the held chart
  have hfit : β * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤ μ.val (st.layout a).child.W_slot.toSet := by
    have h1 : β * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
        (E.map fun e => μ.val e.slot.toSet).sum := by
      unfold TK.wslotEffVal TK.wslotRefundVal
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      refine List.sum_le_sum fun e he => ?_
      have hr0 := hH.res_nonneg hk he
      have hm' := refund_le_sub_res (hH.ref e he) m
      have hv := μ.val_nonneg e.slot.toSet
      have : β * TK.wslotResidual e ≤ TK.wslotResidual e := mul_le_of_le_one_left hr0 hH.β1
      nlinarith
    exact h1.trans (hH.sum_le_W μ)
  have hgm : listVal μ (recut m) ≤ μ.val (st.layout a).child.W_slot.toSet := by
    have h := hpw m
    unfold intactGrants at h
    unfold listVal
    rw [← val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
    exact μ.val_mono (hcgW m)
  simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add] at hLB
  unfold listVal at hg0 hgm ⊢
  linarith

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
variable {Xk : Fin 2 → ChildStep n K k → Prop}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

variable {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


lemma ProbeHypW.hk (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) : 1 ≤ k :=
  le_trans (by norm_num) h.inp_valid.two_le_k

lemma ProbeHypW.last (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (h.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

/-- The held chart of the last child has at most `divSlotCap K (j + 1)` slots. -/
lemma ProbeHypW.held_len (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2) :
    (heldOf (steps a)).length ≤ divSlotCap K (inp.j + 1) := by
  have h100 := hundred_le_divSlotCap K (inp.j + 1)
  obtain ⟨t, ht⟩ := h.last a
  rw [heldOf_eq ht]
  unfold lastHeld
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · simp
  · simp; omega
  · exact h.div_len a t (List.mem_of_getLast? ht) acct kind hto
  · simp [carveE]; omega

/-- The child's slot is worth at least `F / 2` of the call's slot to every row. -/
lemma ProbeHypW.slot_pos (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2)
    (i : Fin k) : F_slot k / 2 * inp.mval V i inp.W_slot.toSet ≤
      inp.mval V i (st.layout a).child.W_slot.toSet :=
  h.ext_valid.slot_share a i

/-- **A pair with a large gap is a discrepancy.** If two slots of the call's slot have equal value
for row `r` and values for row `i` that differ by more than `2 N^{-18000}` of the row's value of the
call's slot, one of them is a discrepancy between `i` and `r`. -/
lemma pair_discW (hinp : ValidW j₀ V inp) {X Y : CakeSlot} (hX : X.toSet ⊆ inp.W_slot.toSet)
    (hY : Y.toSet ⊆ inp.W_slot.toSet) {i r : Fin k}
    (hμ : inp.mval V r X.toSet = inp.mval V r Y.toSet)
    (hg : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
      |inp.mval V i X.toSet - inp.mval V i Y.toSet|) :
    DiscExact V inp (X, i, r) ∨ DiscExact V inp (Y, i, r) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hwi := hinp.mval_pos i
  have hwr := hinp.mval_pos r
  have hy := ypow_pos hk 18000
  set wi := inp.mval V i inp.W_slot.toSet
  set wr := inp.mval V r inp.W_slot.toSet
  set dX := inp.mval V i X.toSet / wi - inp.mval V r X.toSet / wr
  set dY := inp.mval V i Y.toSet / wi - inp.mval V r Y.toSet / wr
  have hdiff : dX - dY = (inp.mval V i X.toSet - inp.mval V i Y.toSet) / wi := by
    simp only [dX, dY, hμ]; ring
  have hbig : 2 * ypow k 18000 < |dX - dY| := by
    rw [hdiff, abs_div, abs_of_pos hwi, lt_div_iff₀ hwi]
    exact hg
  have hne : ∀ S : CakeSlot, S.toSet ⊆ inp.W_slot.toSet →
      ypow k 18000 ≤ |inp.mval V i S.toSet / wi - inp.mval V r S.toSet / wr| →
      DiscExact V inp (S, i, r) := by
    intro S hS hd
    have hSne : S.toSet.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [EnclosedLevelInput.mval, hne, CakeValuation.val_empty, zero_div, sub_zero,
        abs_zero] at hd
      linarith
    have hc := Carved.of_subset hS hSne
    exact ⟨hc.left, hc.right, hd⟩
  by_cases hXd : ypow k 18000 ≤ |dX|
  · exact Or.inl (hne X hX hXd)
  · refine Or.inr (hne Y hY ?_)
    by_contra hYd
    have := abs_sub dX dY
    linarith [lt_of_not_ge hXd, lt_of_not_ge hYd]

/-- **The clip test of a row finds a clipped matched debit**, within `91` queries. -/
theorem clipStep_specW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2)
    (i : Fin k) :
    RWTree.Spec V (fun cs => cs.length ≤ 2 ∧
        (∀ t, (steps a).getLast? = some t →
          4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
            listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
          ∃ c ∈ cs, DiscExact V inp c))
      91 (clipStep inp st ext spareHost steps a i) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  obtain ⟨t, ht⟩ := h.last a
  set Wa := (st.layout a).child.W_slot with hWa
  set deb := ext.debits a i (matchOf (steps a) i) with hdebdef
  have hdeb : deb = ext.debits a i (lastMatch t i) := by rw [hdebdef, matchOf_eq ht]
  have hlen : deb.length ≤ 5 := h.ext_valid.debits_len a i _
  have hdsub : ∀ S ∈ deb, S.toSet ⊆ Wa.toSet := fun S hS => h.ext_valid.debits_sub a i _ S hS
  have hwpos : 0 < inp.mval V i Wa.toSet := by
    have := h.slot_pos a i
    have := hinp.mval_pos i
    have := Fm_pos hk
    unfold Fm at this
    rw [← Fslot_eq] at this
    nlinarith
  unfold clipStep
  refine RWTree.Spec.mono_budget (q₁ := deb.length + (1 +
    OracleEncBotDebitLay.auditECost ([Wa, Wa].length + deb.length))) ?_ (by
      unfold OracleEncBotDebitLay.auditECost; simp only [List.length_cons, List.length_nil]
      omega)
  refine (readListV_spec V (inp.reader i) deb).bind fun vd hvd => ?_
  refine (readSlot1_spec V (inp.reader i) Wa).bind fun vw hvw => ?_
  split_ifs with hlt
  · have hμ := child_clipW hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
      (h.no_lift a) (h.free a) ht i
    rw [← hdeb] at hμ
    refine (OracleEncBotDebitLay.auditE_spec V (inp.reader (rch st a i)) (inp.reader i) Wa
      (spareHost a) (h.spare_disj a) (h.spare_fit a (rch st a i)) [Wa, Wa] deb
      (fun S hS => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
                      rcases hS with rfl | rfl <;> exact le_rfl)
      hdsub (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                unfold listVal at hμ; linarith)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hvd, hvw] at hlt; unfold listVal at hlt; linarith)).map fun XY hXY => ?_
    obtain ⟨hX, hY, heq, hgap⟩ := hXY
    refine ⟨by simp, fun t' ht' hclip => ?_⟩
    rw [ht'] at ht; cases ht
    rw [← hdeb] at hclip
    -- the witness has a gap of at least `F σ_i(W) / 92`
    have hden : (2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4)) ≤ 92 := by
      have : (([Wa, Wa].length + deb.length : ℕ) : ℝ) ≤ 7 := by
        simp only [List.length_cons, List.length_nil]
        exact_mod_cast (show 0 + 1 + 1 + deb.length ≤ 7 by omega)
      linarith
    have hnum : 2 * inp.mval V i Wa.toSet ≤ (deb.map fun S => (V (inp.reader i)).val S.toSet).sum -
        ([Wa, Wa].map fun S => (V (inp.reader i)).val S.toSet).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      unfold listVal at hclip
      unfold EnclosedLevelInput.mval at hclip ⊢
      linarith
    have hpos : (0 : ℝ) < 2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4) := by positivity
    have hg1 := div_le_of_le_mul_aux hpos hgap
    have hFW := h.slot_pos a i
    have hw0 := hinp.mval_pos i
    have hbig := clip_gap_big hk
    have hgap2 : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
        |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet| := by
      have hab := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
      have h92 : 2 * inp.mval V i Wa.toSet ≤
          92 * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet| := by
        nlinarith
      unfold EnclosedLevelInput.mval
      unfold EnclosedLevelInput.mval at hFW h92 hw0
      nlinarith
    have hXW : XY.1.toSet ⊆ inp.W_slot.toSet := hX.trans (childSlot_sub h.st_valid a)
    have hYW : XY.2.toSet ⊆ inp.W_slot.toSet := hY.trans (h.spare_sub a)
    have hμeq : inp.mval V (rch st a i) XY.1.toSet = inp.mval V (rch st a i) XY.2.toSet := heq
    rcases pair_discW hinp hXW hYW hμeq hgap2 with hd | hd
    · exact ⟨_, List.mem_cons_self, hd⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hd⟩
  · refine .pure ⟨by simp, fun t' ht' hclip => ?_⟩
    rw [ht'] at ht; cases ht
    rw [← hdeb] at hclip
    rw [hvd, hvw] at hlt
    unfold listVal at hclip hlt
    unfold EnclosedLevelInput.mval at hclip hwpos
    linarith

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
variable {Xk : Fin 2 → ChildStep n K k → Prop}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


/-- A title of a row's neighborhood has at most `21100 A_{j-1}` recut grants. -/
lemma ProbeHypW.recut_len (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2)
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    ((recut a x).length : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) := by
  classical
  have hinp := h.inp_valid
  set f : Fin k → Fin k := fun i' => if i' = i then x else inp.M₀ i'
  have hf : ∀ i', (i', f i') ∈ inp.G.edges := by
    intro i'
    by_cases hi : i' = i
    · subst hi; simp [f, hix]
    · simp only [f, hi, ite_false]; exact hinp.matching i'
  have hs := sum_rival_length_leW hinp (h.frag a) f hf
  have h1 : (recut a x).length ≤ ∑ i', (intactGrants st a (recut a) (f i')).length := by
    have h2 : (recut a x).length ≤ (intactGrants st a (recut a) (f i)).length := by
      simp [f, intactGrants]
    exact h2.trans (Finset.single_le_sum
      (f := fun i' => (intactGrants st a (recut a) (f i')).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  exact le_trans (by exact_mod_cast h1) hs

/-- `A_{j-1} ≤ 4 k^2`. -/
lemma budgetA_le_four_k_sqW (hinp : ValidW j₀ V inp) (j : ℕ) :
    GlobalComplexity.budgetA K j ≤ 4 * (k : ℝ) ^ 2 := by
  have hA : GlobalComplexity.budgetA K j ≤ (K : ℝ) ^ 2 := by
    unfold GlobalComplexity.budgetA
    exact div_le_self (by positivity) (by exact_mod_cast GlobalComplexity.one_le_scaleT _)
  have hK : (K : ℝ) < 2 * k := by exact_mod_cast hinp.K_lt
  have hK0 : (0 : ℝ) ≤ K := by positivity
  nlinarith

/-- The child's cap on held slots is at most `2k`. -/
lemma divSlotCap_le_two_kW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (divSlotCap K (inp.j + 1) : ℝ) ≤ 2 * k := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num) hinp.two_le_k
  have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j + 1) (by omega)
  have hA := budgetA_le_four_k_sqW hinp (inp.j + 1 - 1)
  have h2 : ((2 * k * (divSlotCap K (inp.j + 1) + 1) : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := h1.trans hA
  push_cast at h2
  have hD0 : (0 : ℝ) ≤ divSlotCap K (inp.j + 1) := by positivity
  nlinarith

/-- **The multiplier of a row's witness is at most `N^4`.** -/
lemma rowMult_le_CprobeW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {tP tQ e : ℕ} (htP : (tP : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (htQ : (tQ : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (he : e ≤ divSlotCap K (inp.j + 1)) : rowMult tP tQ e (depthS k) ≤ C_probe k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hA := budgetA_le_four_k_sqW hinp (inp.j - 1)
  have he' : (e : ℝ) ≤ 2 * k :=
    le_trans (by exact_mod_cast he) (divSlotCap_le_two_kW hinp hdense)
  have hs : (depthS k : ℝ) ≤ 124 * (1000 * k + 1) := by
    unfold depthS
    have := Nat.log_le_self 2 (1000 * k)
    have h2 : (Nat.log 2 (1000 * k) : ℝ) ≤ 1000 * k := by exact_mod_cast this
    push_cast
    linarith
  have hC : C_probe k = (1000 * (k : ℝ)) ^ 4 := by
    unfold C_probe
    rw [← ypow_def, ← inv_pow, inv_inv]
    rfl
  rw [hC]
  unfold rowMult rowLen
  push_cast
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hs0 : (0 : ℝ) ≤ depthS k := by positivity
  have hes : (e : ℝ) * (depthS k) ≤ 2 * k * (124 * (1000 * k + 1)) :=
    mul_le_mul he' hs hs0 (by positivity)
  have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk
  nlinarith

/-- **The step of a row.** A row with a positive demand gets a witness on the layout that attains
it. Once the matched debits of that layout are not clipped, the witness covers the demand with the
multiplier `N^4`. -/
theorem rowStep_specW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (fW : Fin n → ℝ) (i : Fin k) :
    RWTree.Spec V (RowPost V inp st ext spareHost steps recut obs fW i)
      (rowQ inp st ext steps recut obs i) (rowStep inp st ext spareHost steps recut obs fW i) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  unfold rowStep
  split
  · rename_i hD
    exact .pure ⟨by simp, fun _ => rfl, fun hpos => absurd hD (not_le.mpr hpos)⟩
  rename_i hD
  have hDpos : 0 < Dof inp st ext steps recut obs i := lt_of_not_ge hD
  dsimp only
  set a := astar inp st ext steps recut obs i with ha
  obtain ⟨t, ht⟩ := h.last a
  obtain ⟨hH, hM⟩ := lastHeld_factsW hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hpw, hcgW, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  set m := matchOf (steps a) i with hmdef
  have hm : m = lastMatch t i := by rw [hmdef, matchOf_eq ht]
  have him : (i, m) ∈ inp.G.edges := hm ▸ hM i
  have hne : (inp.G.neighbors i).Nonempty := ⟨m, BipOpenGraph.mem_neighbors.mpr him⟩
  set l := lstar inp ext steps recut obs a i with hldef
  have hl := argmaxN_spec (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i) hne
  have hil : (i, l) ∈ inp.G.edges := hl.1
  rw [heldOf_eq ht, tolOf_eq ht]
  rw [heldOf_eq ht] at hl
  set E := lastHeld t with hEdef
  set βt := lastTol K k inp.j t with hβdef
  set Wa := (st.layout a).child.W_slot with hWa
  set P := ext.debits a i m ++ recut a l with hPdef
  set Q := ext.debits a i l ++ recut a m with hQdef
  have hsubL : ∀ x, ∀ S ∈ recut a x, S.toSet ⊆ Wa.toSet :=
    fun x S hS => (subset_slotListSet hS).trans (hcgW x)
  have hP : ∀ S ∈ P, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i m S hS
    · exact hsubL l S hS
  have hQ : ∀ S ∈ Q, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i l S hS
    · exact hsubL m S hS
  have hmodel := child_signedW hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
    (h.no_lift a) (h.free a) ht hil
  rw [← hm] at hmodel
  have hW := rowWit_spec V (inp.reader (rch st a i)) (inp.reader i) (h.spare_disj a)
    (h.spare_fit a (rch st a i)) (depthS k) (cfOf βt m l) E hH.sub
    (fun e he => hH.cf_abs hk m l he) P Q hP hQ hmodel
  have hlenP : P.length ≤ 5 + (recut a l).length := by
    rw [hPdef, List.length_append]; have := h.ext_valid.debits_len a i m; omega
  have hlenQ : Q.length ≤ 5 + (recut a m).length := by
    rw [hQdef, List.length_append]; have := h.ext_valid.debits_len a i l; omega
  have hlenE : E.length ≤ divSlotCap K (inp.j + 1) := by
    have := h.held_len a; rwa [heldOf_eq ht] at this
  refine (hW.mono_budget (rowCost_mono hlenP hlenQ hlenE)).map fun XY hXY => ?_
  obtain ⟨hX, hY, heq, hcov⟩ := hXY
  refine ⟨by split_ifs <;> simp, fun h0 => absurd h0 hD, fun _ => ⟨_, rfl, rfl, hX, hY, heq,
    fun hunc => ?_, fun hfit => ?_⟩⟩
  · -- the witness covers the demand
    have hunc' := hunc t ht
    rw [← hm] at hunc'
    have hDe := Dof_pos_eq hDpos
    rw [← ha] at hDe
    have hsh : inp.G.rowShortfall (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a))
        (matchOf (steps a)) i =
        effScoreOf V inp (intactGrants st a (recut a)) E i l -
          effScoreOf V inp (intactGrants st a (recut a)) E i m := by
      rw [rowShortfall_eq_argmax _ _ hne]
      have ho := hobs a
      rw [heldOf_eq ht] at ho
      show obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i
          (lstar inp ext steps recut obs a i) -
          obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i m = _
      rw [← hldef, heldOf_eq ht, obsEff_eq h.ext_valid a ho hpw hil,
        obsEff_eq h.ext_valid a ho hpw him]
    have hev : obsEV inp (heldOf (steps a)) (obs a) i = TK.wslotEffVal (V (inp.reader i)) E := by
      have ho := hobs a
      rw [heldOf_eq ht] at ho ⊢
      exact obsEV_eq ho i
    unfold obsExc at hDe
    rw [hsh, hev, tolOf_eq ht] at hDe
    have hcall := call_signed h.ext_valid a hpw E βt hil him hunc'
    have hξ := half_pow_depthS_le_xi hk
    have hsum := hH.sum_le_effVal (V (inp.reader i))
    have hsum0 : 0 ≤ (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum :=
      List.sum_nonneg fun y hy => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy; exact (V _).val_nonneg _
    have hxi0 := (xiTol_pos hk).le
    have h2s : (1 / 2 : ℝ) ^ depthS k * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum ≤
        xiTol k * TK.wslotEffVal (V (inp.reader i)) E := by
      calc (1 / 2 : ℝ) ^ depthS k * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum
          ≤ xiTol k * ypow k 84 * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum :=
            mul_le_mul_of_nonneg_right hξ hsum0
        _ = xiTol k * (ypow k 84 * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum) := by
            ring
        _ ≤ xiTol k * TK.wslotEffVal (V (inp.reader i)) E := mul_le_mul_of_nonneg_left hsum hxi0
    have hmult : rowMult P.length Q.length E.length (depthS k) ≤ C_probe k := by
      refine rowMult_le_CprobeW hinp h.dense ?_ ?_ hlenE
      · have := h.recut_len a hil
        have : (P.length : ℝ) ≤ 5 + (recut a l).length := by exact_mod_cast hlenP
        linarith
      · have := h.recut_len a him
        have : (Q.length : ℝ) ≤ 5 + (recut a m).length := by exact_mod_cast hlenQ
        linarith
    have hg := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
    have hmg := mul_le_mul_of_nonneg_right hmult hg
    show Dof inp st ext steps recut obs i ≤
      C_probe k * |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet|
    unfold EnclosedLevelInput.mval
    rw [hDe]
    linarith
  · simp only [hfit, ↓reduceIte]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}
variable {Xk : Fin 2 → ChildStep n K k → Prop}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}


/-- **An account's pruned comparisons are guarded in the child's model** (from `acct_model`). -/
theorem acct_guardW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    (i : Fin k) :
    ∀ b, (i, b) ∈ inp.G.edges → (i, b) ∉ acct.G_div.edges → ∃ w, (i, w) ∈ acct.G_div.edges ∧
      guardC K k inp.j * (V ((st.layout a).child.reader i)).val (TK.wslotSet acct.E) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i w -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b := by
  have hlev := childLevelW hinp hdense
  have hk := hlev.hk
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hV, -⟩ := hs
  set E := acct.E with hEdef
  set G' := acct.G_div with hG'def
  set M := acct.M_acct with hMdef
  have hcovT : SetCover t.input.W_slot.toSet acct.grants (E.map TK.WeightedSlot.slot) :=
    SetCover.ofSlotCover hV.cover
  have hEpw : (E.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := hcovT.rest_pw
  have hlg : ∀ x, (acct.grants x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  set γ := gamma_margin K (inp.j + 1) with hγdef
  set u := u_cont_tol TK.T_trial K k (inp.j + 1) with hudef
  set a' := a_tol TK.A_trial k (inp.j + 1) / k with ha'def
  have hγu : 1 ≤ γ - u := by have := hlev.γ_ge; have := hlev.u_le_a.trans hlev.a_le_one; linarith
  have hXsplit : ∀ i l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l +
        (V (c.reader i)).val (TK.slotListSet (acct.grants l)) := by
    intro i l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ acct.grants l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (acct.grants l)) =
        listVal (V (c.reader i)) (acct.grants l) := val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ i l, (i, l) ∈ t.input.G.edges →
      t.input.score V acct.grants i l = chainScore V c.reader c.A_mod steps i l := by
    intro i l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hDT : G'.edges ⊆ t.input.G.edges := hV.G_div_sub
  have hMD : ∀ i, (i, M i) ∈ G'.edges := hV.matching
  have hM₀ : ∀ i, (i, t.input.M₀ i) ∈ t.input.G.edges := hF.valid.matching
  have hHeld : HeldOK K inp.j E := by
    refine ⟨hV.refund_nonneg, hV.residual_floor, hV.stat_mem, ?_⟩
    have := hV.refund_titles
    rw [refundTitles_eq, hF.level, hcj] at this
    exact this
  have hC1 : ∀ i l, (i, l) ∈ G'.edges →
      (chainScore V c.reader c.A_mod steps i l + TK.wslotRefundVal (V (c.reader i)) E l) -
        (chainScore V c.reader c.A_mod steps i (M i) +
          TK.wslotRefundVal (V (c.reader i)) E (M i)) ≤
        a' * TK.wslotEffVal (V (c.reader i)) E := by
    intro i l hl
    have h1 := BipOpenGraph.sub_le_rowShortfall (acct.effScore V t.input) M hl
    have h2 := hV.shortfall i
    unfold EnclosedAccount.effScore at h1
    unfold EnclosedAccount.effVal at h2
    rw [hscore i l (hDT hl), hscore i (M i) (hDT (hMD i)), hF.reader i] at h1
    rw [hF.reader i, hF.level, hcj] at h2
    exact h1.trans h2
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  refine (acct_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
    (g := fun l => (V (c.reader i)).val (TK.slotListSet (acct.grants l)))
    (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
    (ev := TK.wslotEffVal (V (c.reader i)) E) (μE := (V (c.reader i)).val (TK.wslotSet E))
    (μT := (V (c.reader i)).val t.input.W_slot.toSet) (a' := a') (γ := γ) (u := u)
    (inD := fun l => (i, l) ∈ G'.edges) (inT := fun l => (i, l) ∈ t.input.G.edges)
    (inG := fun l => (i, l) ∈ inp.G.edges) (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀)
    (fun l => hXsplit i l) (fun l => (V _).val_nonneg _)
    (fun l => held_refundVal_nonneg hHeld _ l) (held_effVal_nonneg hHeld hk _)
    (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l)
    (fun l => setCover_val_le hcovT _ l) ((V _).val_nonneg _) hlev.a_le_one hγu hlev.u_nonneg
    (hM₀ i) (fun l hl => hC1 i l hl) (fun b hb hbD => ?_) (fun b hb hbT => ?_) hx₀ ?_).2
  · obtain ⟨w, hw, hlead⟩ := hV.guarded i b hb hbD
    refine ⟨w, hw, ?_⟩
    rw [hscore i w (hDT hw), hscore i b hb, hF.level, hcj] at hlead
    unfold EnclosedLevelInput.mval at hlead
    rw [hF.reader i] at hlead
    exact hlead
  · exact hclosed i b (by rw [hGc]; exact hb) hbT
  · show 0 ≤ chainScore V c.reader c.A_mod pre i x₀
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _

/-- **The guards of the last child's account in the child's model.** A comparison of the call's
graph that the account pruned trails a title of the kept graph by `γ - u` times the held chart.
After a continuation, this title is the matched title. -/
theorem child_guardW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {i b : Fin k}
    (hb : (i, b) ∈ inp.G.edges) (hbD : (i, b) ∉ (lastGraph t).edges) :
    (contFlag t = true → guardC K k inp.j * heldSum (V ((st.layout a).child.reader i)) (lastHeld t) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (lastMatch t i) -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b) ∧
    ∃ w, (i, w) ∈ (lastGraph t).edges ∧
      guardC K k inp.j * heldSum (V ((st.layout a).child.reader i)) (lastHeld t) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i w -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b := by
  have hlev := childLevelW hinp hdense
  have hHF := (lastHeld_factsW hinp hdense hst a hrec ht).1
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · -- a completion keeps nothing, and its matched title leads every title
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_done (K := K) hto inp.j
    have hs := hF.sem
    rw [hto] at hs
    refine ⟨(fun h => by rw [hcf] at h; cases h), M i, ?_, ?_⟩
    · rw [hG]; exact hs.2.1 i
    · rw [h1]
      have := (last_done_boundW hinp hdense hst hext a hrec ht hto hfree i).1 b hb
      simp only [heldSum, List.map_nil, List.sum_nil, mul_zero]
      linarith
  · -- a continuation: the matched title guards
    have hG : lastGraph t = G' := by unfold lastGraph; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_cont (K := K) hto inp.j
    rw [hG] at hbD ⊢
    obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
    have hch : FeedsChain (s :: rest) := by subst hsteps; exact feedsChain_of_indexed _ hrec.chained
    have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => by
      subst hsteps; exact (hrec.valid u hu).2.2
    have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
      rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
      exact (Option.some.inj ht).symm
    have hframe := chain_frame s rest hch
    have hrd : ∀ u ∈ s :: rest, ∀ i, u.input.reader i = c.reader i := fun u hu i => by
      rw [(hframe u hu).2.2.2.2 i, hs0]
    have hlevs : ∀ u ∈ s :: rest, gamma_margin K u.input.j = gamma_margin K (inp.j + 1) ∧
        u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
      fun u hu => by rw [(hframe u hu).1, hs0, hcj]; exact ⟨rfl, rfl⟩
    have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by linarith [hlev.γ_ge]
    have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
      rw [← htl]; exact hto
    obtain ⟨-, hL⟩ := chain_continuation_scores c.reader hγ1 hlev.u_nonneg s rest hch hsems hrd
      hlevs g T G' M' newA hlast'
    rw [hs0] at hL
    rw [hGc] at hL
    have hlead := hL i b hb hbD
    rw [← hsteps] at hlead
    have hsum : heldSum (V (c.reader i)) (lastHeld t) = (V (c.reader i)).val T.toSet := by
      rw [h1]; simp [heldSum, plainSlot]
    rw [hsum, h2]
    exact ⟨fun _ => hlead, M' i, by
      have hs := hF.sem; rw [hto] at hs; exact hs.2.2.2.2.1 i, hlead⟩
  · -- an account: a title of the account's graph guards
    have hG : lastGraph t = acct.G_div := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, -, -⟩ := last_of_div (K := K) hto inp.j
    rw [hG] at hbD ⊢
    refine ⟨(fun h => by rw [hcf] at h; cases h), ?_⟩
    rw [h1, heldSum_eq_wslotSet (h1 ▸ hHF)]
    exact acct_guardW hinp hdense hst hext a hrec ht hto hfree i b hb hbD
  · -- a tiny tail: the entrance matching of the last child guards
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_disc (K := K) hto inp.j
    rw [hG] at hbD ⊢
    refine ⟨(fun h => by rw [hcf] at h; cases h), t.input.M₀ i, hF.valid.matching i, ?_⟩
    obtain ⟨-, pre, s, g', G', M', newA, hsplit, -, -, -, -⟩ := (hnl t ht D i₁ i₂ hto).2
    have hch := entrance_chain hrec hsplit
    rw [hcj] at hch
    have hgr : ∀ x, listGrants steps x = listGrants (pre ++ [s]) x := by
      intro x
      rw [hsplit, show pre ++ [s, t] = (pre ++ [s]) ++ [t] by simp]
      exact listGrants_append_disc _ t hto x
    have hX : ∀ x, chainScore V c.reader c.A_mod steps i x =
        chainScore V c.reader c.A_mod (pre ++ [s]) i x := by
      intro x; unfold chainScore; rw [hgr]
    rw [hX, hX]
    have hcar := tail_carvedW hinp hrec ht hto
    have hsum : heldSum (V (c.reader i)) (lastHeld t) = (V (c.reader i)).val t.input.W_slot.toSet := by
      rw [h1, heldSum_eq_wslotSet (h1 ▸ hHF), wslotSet_carve hcar]
    rw [hsum]
    exact hch.closed i b (by rw [hGc]; exact hb) hbD

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
variable {Xk : Fin 2 → ChildStep n K k → Prop}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


/-- The guard margin lies in `[11, 13]`. -/
lemma guardC_boundsW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    11 ≤ guardC K k inp.j ∧ guardC K k inp.j ≤ 13 := by
  have hlev := childLevelW hinp hdense
  have hu1 : u_cont_tol TK.T_trial K k (inp.j + 1) ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγ : gamma_margin K (inp.j + 1) ≤ 13 := by
    unfold gamma_margin
    have hH : (GlobalComplexity.levelsH K : ℕ) = H_levels K := rfl
    have hj : ((inp.j + 1 : ℕ) : ℝ) ≤ ((H_levels K + 2 : ℕ) : ℝ) := by
      rw [← hH]; exact_mod_cast (show inp.j + 1 ≤ GlobalComplexity.levelsH K + 2 by omega)
    have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
    have := (div_le_one hpos).mpr hj
    push_cast at this ⊢
    linarith
  unfold guardC
  constructor <;> linarith [hlev.γ_ge, hlev.u_nonneg]

/-- **The matched title is worth at least minus the child's slot** in the child's model. -/
theorem child_matched_lowW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) (i : Fin k) :
    -(V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet ≤
      -listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i)) +
        listVal (V (inp.reader (rch st a i))) (recut (lastMatch t i)) := by
  have hk : 1 ≤ k := (childLevelW hinp hdense).hk
  obtain ⟨hpw, -, hval⟩ := recut_transfer_facts hst hrec hok
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  obtain ⟨hH, hM⟩ := lastHeld_factsW hinp hdense hst a hrec ht
  have hLB := last_full_graphW hinp hdense hst hext a hrec hnl hfree t ht i x₀ hx₀
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hx₀, chain_list hst hext a steps hpw hval (hM i)] at hLB
  rw [hr, hdeb] at hLB
  set μ := V (inp.reader (rch st a i))
  set E := lastHeld t
  set β' := lastTol K k inp.j t
  set m := lastMatch t i
  have hg0 : 0 ≤ listVal μ (recut x₀) := listVal_nonneg _ _
  have hrf0 : 0 ≤ TK.wslotRefundVal μ E x₀ := by
    unfold TK.wslotRefundVal
    exact List.sum_nonneg fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hH.ref e he x₀) (μ.val_nonneg _)
  have hfit : β' * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
      μ.val (st.layout a).child.W_slot.toSet := by
    have h1 : β' * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
        (E.map fun e => μ.val e.slot.toSet).sum := by
      unfold TK.wslotEffVal TK.wslotRefundVal
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      refine List.sum_le_sum fun e he => ?_
      have hr0 := hH.res_nonneg hk he
      have hm' := refund_le_sub_res (hH.ref e he) m
      have hv := μ.val_nonneg e.slot.toSet
      have : β' * TK.wslotResidual e ≤ TK.wslotResidual e := mul_le_of_le_one_left hr0 hH.β1
      nlinarith
    exact h1.trans (hH.sum_le_W μ)
  simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add] at hLB
  unfold listVal at hg0 ⊢
  linarith

theorem clipTitle_specW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2)
    (i w : Fin k)
    (hμ : listVal (V (inp.reader (rch st a i))) (ext.debits a i w) ≤
      2 * (V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet) :
    RWTree.Spec V (fun cs => cs.length ≤ 2 ∧
        (4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
            listVal (V (inp.reader i)) (ext.debits a i w) → ∃ c ∈ cs, DiscExact V inp c))
      91 (clipTitle inp st ext spareHost a i w) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set Wa := (st.layout a).child.W_slot with hWa
  set deb := ext.debits a i w with hdebdef
  have hlen : deb.length ≤ 5 := h.ext_valid.debits_len a i _
  have hdsub : ∀ S ∈ deb, S.toSet ⊆ Wa.toSet := fun S hS => h.ext_valid.debits_sub a i _ S hS
  have hwpos : 0 < inp.mval V i Wa.toSet := by
    have := h.slot_pos a i
    have := hinp.mval_pos i
    have := Fm_pos hk
    unfold Fm at this
    rw [← Fslot_eq] at this
    nlinarith
  unfold clipTitle
  refine RWTree.Spec.mono_budget (q₁ := deb.length + (1 +
    OracleEncBotDebitLay.auditECost ([Wa, Wa].length + deb.length))) ?_ (by
      unfold OracleEncBotDebitLay.auditECost; simp only [List.length_cons, List.length_nil]
      omega)
  refine (readListV_spec V (inp.reader i) deb).bind fun vd hvd => ?_
  refine (readSlot1_spec V (inp.reader i) Wa).bind fun vw hvw => ?_
  split_ifs with hlt
  · refine (OracleEncBotDebitLay.auditE_spec V (inp.reader (rch st a i)) (inp.reader i) Wa
      (spareHost a) (h.spare_disj a) (h.spare_fit a (rch st a i)) [Wa, Wa] deb
      (fun S hS => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
                      rcases hS with rfl | rfl <;> exact le_rfl)
      hdsub (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                unfold listVal at hμ; linarith)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hvd, hvw] at hlt; unfold listVal at hlt; linarith)).map fun XY hXY => ?_
    obtain ⟨hX, hY, heq, hgap⟩ := hXY
    refine ⟨by simp, fun hclip => ?_⟩
    have hden : (2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4)) ≤ 92 := by
      have : (([Wa, Wa].length + deb.length : ℕ) : ℝ) ≤ 7 := by
        simp only [List.length_cons, List.length_nil]
        exact_mod_cast (show 0 + 1 + 1 + deb.length ≤ 7 by omega)
      linarith
    have hnum : 2 * inp.mval V i Wa.toSet ≤ (deb.map fun S => (V (inp.reader i)).val S.toSet).sum -
        ([Wa, Wa].map fun S => (V (inp.reader i)).val S.toSet).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      unfold listVal at hclip
      unfold EnclosedLevelInput.mval at hclip ⊢
      linarith
    have hpos : (0 : ℝ) < 2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4) := by positivity
    have hg1 := div_le_of_le_mul_aux hpos hgap
    have hFW := h.slot_pos a i
    have hw0 := hinp.mval_pos i
    have hbig := clip_gap_big hk
    have hgap2 : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
        |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet| := by
      have hab := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
      have h92 : 2 * inp.mval V i Wa.toSet ≤
          92 * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet| := by
        nlinarith
      unfold EnclosedLevelInput.mval
      unfold EnclosedLevelInput.mval at hFW h92 hw0
      nlinarith
    have hXW : XY.1.toSet ⊆ inp.W_slot.toSet := hX.trans (childSlot_sub h.st_valid a)
    have hYW : XY.2.toSet ⊆ inp.W_slot.toSet := hY.trans (h.spare_sub a)
    have hμeq : inp.mval V (rch st a i) XY.1.toSet = inp.mval V (rch st a i) XY.2.toSet := heq
    rcases pair_discW hinp hXW hYW hμeq hgap2 with hd | hd
    · exact ⟨_, List.mem_cons_self, hd⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hd⟩
  · refine .pure ⟨by simp, fun hclip => ?_⟩
    rw [hvd, hvw] at hlt
    unfold listVal at hclip hlt
    unfold EnclosedLevelInput.mval at hclip hwpos
    linarith

/-- The multiplier of a guard's witness is at most `N^4`. -/
lemma rowMult_le_Cprobe'W (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {tP tQ e : ℕ}
    (htP : (tP : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1) +
      12 * divSlotCap K (inp.j + 1))
    (htQ : (tQ : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (he : e ≤ divSlotCap K (inp.j + 1)) : rowMult tP tQ e (depthS k) ≤ C_probe k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hA := budgetA_le_four_k_sqW hinp (inp.j - 1)
  have hD := divSlotCap_le_two_kW hinp hdense
  have he' : (e : ℝ) ≤ 2 * k := le_trans (by exact_mod_cast he) hD
  have hs : (depthS k : ℝ) ≤ 124 * (1000 * k + 1) := by
    unfold depthS
    have := Nat.log_le_self 2 (1000 * k)
    have h2 : (Nat.log 2 (1000 * k) : ℝ) ≤ 1000 * k := by exact_mod_cast this
    push_cast
    linarith
  have hC : C_probe k = (1000 * (k : ℝ)) ^ 4 := by
    unfold C_probe
    rw [← ypow_def, ← inv_pow, inv_inv]
    rfl
  rw [hC]
  unfold rowMult rowLen
  push_cast
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hs0 : (0 : ℝ) ≤ depthS k := by positivity
  have hes : (e : ℝ) * (depthS k) ≤ 2 * k * (124 * (1000 * k + 1)) :=
    mul_le_mul he' hs hs0 (by positivity)
  have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk
  nlinarith

/-- The grants of distinct titles of a row's neighborhood cost at most the audience readings. -/
lemma ProbeHypW.sum_nbr_len (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) (a : Fin 2)
    (i : Fin k) (ws : List (Fin k)) (hnd : ws.Nodup) (hws : ∀ w ∈ ws, (i, w) ∈ inp.G.edges) :
    (((ws.map fun w => (recut a w).length).sum : ℕ) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  classical
  have hinp := h.inp_valid
  have hread := sum_titleReaders_le_of_frag2W hinp (h.frag a)
  have h1 : (ws.map fun w => (recut a w).length).sum ≤
      ∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card := by
    rw [← List.sum_toFinset _ hnd]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (Finset.sum_le_sum_of_subset
      (Finset.subset_univ _))
    have hw' := hws w (List.mem_toFinset.mp hw)
    have hcard : 1 ≤ (titleReaders inp w).card := Finset.card_pos.mpr
      ⟨inp.reader i, Finset.mem_image_of_mem _ (BipOpenGraph.mem_readers.mpr hw')⟩
    have : (recut a w).length ≤ (intactGrants st a (recut a) w).length := by simp [intactGrants]
    nlinarith
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  have h1R : (((ws.map fun w => (recut a w).length).sum : ℕ) : ℝ) ≤
      ((∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

/-- **The guard stage of a layout** witnesses the guard excess of its first significant row,
unless the lead title is a clipped discrepancy. -/
theorem guardStage_specW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (fW : Fin n → ℝ) (a : Fin 2) :
    SpecDep V (fun res m => GuardPost V inp st ext spareHost steps recut obs fW a res ∧
        (m : ℝ) ≤ 5 * k + 443002 * GlobalComplexity.budgetA K (inp.j - 1) + 257 +
          (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131))
      (guardStage inp st ext spareHost steps recut obs fW a) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA0 : 0 ≤ A := le_trans zero_le_one (one_le_AW hinp)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hRHS0 : (0 : ℝ) ≤ 5 * k + 443002 * A + 257 +
      (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) := by positivity
  obtain ⟨t, ht⟩ := h.last a
  unfold guardStage
  rw [ht]
  dsimp only
  rcases hg : gRow inp st ext a t (recut a) (obs a) with _ | i₀
  · refine .pure ⟨⟨by simp, (fun i₀ w hw => by cases hw), fun t' i₀ ht' hg' => ?_⟩, by
      push_cast; exact hRHS0⟩
    rw [ht] at ht'; cases ht'; rw [hg] at hg'; cases hg'
  -- the row and its pruned rival
  dsimp only
  have hcond := List.find?_some hg
  simp only [decide_eq_true_eq] at hcond
  obtain ⟨hne, -⟩ := hcond
  obtain ⟨hH, hM⟩ := lastHeld_factsW hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hLG, hML⟩ := lastGraph_facts h.st_valid a (h.record a) ht
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  set Wa := (st.layout a).child.W_slot with hWa
  set μ := V (inp.reader (rch st a i₀)) with hμdef
  set m := lastMatch t i₀ with hmdef
  set E := lastHeld t with hEdef
  set fS := obsS inp ext a (recut a) (obs a) i₀ with hfS
  set bs := argmaxP inp.G (lastGraph t) fS i₀ with hbsdef
  obtain ⟨hbsG, hbsD, hbsmax⟩ := argmaxP_spec fS hne
  set F : Fin k → ℝ := fun w => -listVal μ (ext.debits a i₀ w) + listVal μ (recut a w) with hFdef
  set cands := (List.finRange k).filter fun w => (i₀, w) ∈ (lastGraph t).edges with hcands
  have hmc : m ∈ cands := by
    rw [hcands, List.mem_filter]; exact ⟨List.mem_finRange _, by simpa using hML i₀⟩
  have hcandsG : ∀ w ∈ cands, (i₀, w) ∈ (lastGraph t).edges := fun w hw => by
    rw [hcands, List.mem_filter] at hw; simpa using hw.2
  -- the first stage: the lead title
  have hS1 : SpecDep V (fun r m₁ => (∃ w x, r = some (w, x) ∧ (i₀, w) ∈ (lastGraph t).edges ∧
        (contFlag t = true → w = m) ∧ (contFlag t = false → ∀ w' ∈ cands, F w' ≤ F w)) ∧
        (m₁ : ℝ) ≤ 5 * k + 21002 * A)
      (if contFlag t = true then RWTree.pure (some (lastMatch t i₀, (0 : ℝ)))
        else bestTitle (fun w => readChain (inp.reader (rch st a i₀)) (ext.debits a i₀ w)
          (recut a w)) cands) := by
    split_ifs with hc
    · exact .pure ⟨⟨m, 0, rfl, hML i₀, fun _ => rfl, (fun h' => by rw [hc] at h'; cases h')⟩,
        by push_cast; positivity⟩
    · refine (SpecDep.of_spec (bestTitle_spec V _ F
        (fun w => (ext.debits a i₀ w).length + (recut a w).length)
        (fun w => readChain_spec V _ _ _) cands)).mono fun r m₁ ⟨⟨_, hr⟩, hm₁⟩ => ?_
      obtain ⟨w₀, x₀, hr0, hw₀, hx₀, hmax⟩ := hr (List.ne_nil_of_mem hmc)
      refine ⟨⟨w₀, x₀, hr0, hcandsG w₀ hw₀, fun h' => absurd h' hc,
        fun _ w' hw' => hx₀ ▸ hmax w' hw'⟩, ?_⟩
      have hnd : cands.Nodup := (List.nodup_finRange k).filter _
      have hsum := h.sum_nbr_len a i₀ cands hnd fun w hw => hLG (hcandsG w hw)
      have hdeb : (cands.map fun w => (ext.debits a i₀ w).length).sum ≤ cands.length * 5 :=
        List.sum_le_length_nsmul _ 5 (fun x hx => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; exact h.ext_valid.debits_len a i₀ w) |>.trans
          (by simp)
      have hcl : cands.length ≤ k := (List.length_filter_le _ _).trans (by simp)
      have hm₁' : (m₁ : ℝ) ≤ ((cands.map fun w => (ext.debits a i₀ w).length).sum : ℕ) +
          ((cands.map fun w => (recut a w).length).sum : ℕ) := by
        have : m₁ ≤ (cands.map fun w => (ext.debits a i₀ w).length).sum +
            (cands.map fun w => (recut a w).length).sum := by
          rw [← List.sum_map_add]; exact hm₁
        exact_mod_cast this
      have hdebR : (((cands.map fun w => (ext.debits a i₀ w).length).sum : ℕ) : ℝ) ≤ 5 * k := by
        have : (cands.map fun w => (ext.debits a i₀ w).length).sum ≤ 5 * k := by nlinarith
        exact_mod_cast this
      linarith
  refine hS1.bind fun r m₁ ⟨⟨w, x, hr, hwL, hwc, hwmax⟩, hm₁⟩ => ?_
  subst hr
  dsimp only
  have hwG : (i₀, w) ∈ inp.G.edges := hLG hwL
  -- the lead title leads the matched title in the child's model
  have hFw : F m ≤ F w := by
    by_cases hc : contFlag t = true
    · rw [hwc hc]
    · exact hwmax (Bool.eq_false_iff.mpr hc) m hmc
  have hlow := child_matched_lowW hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
    (h.no_lift a) (h.free a) ht i₀
  have hgW : ∀ x, listVal μ (recut a x) ≤ μ.val Wa.toSet := by
    intro x
    have hp := hpw x
    unfold intactGrants at hp
    unfold listVal
    rw [← val_slotListSet_of_pw _ (List.pairwise_append.mp hp).2.1]
    exact μ.val_mono (hcgW x)
  have hμw : listVal μ (ext.debits a i₀ w) ≤ 2 * μ.val Wa.toSet := by
    have := hgW w
    simp only [hFdef] at hFw
    linarith
  refine (SpecDep.of_spec (clipTitle_specW h a i₀ w hμw)).bind fun cc m₂ ⟨⟨hcclen, hccclip⟩, hm₂⟩ => ?_
  -- the guard's witness
  set P := ext.debits a i₀ w ++ recut a bs ++ rep12 (E.map TK.WeightedSlot.slot) with hPdef
  set Q := ext.debits a i₀ bs ++ recut a w with hQdef
  have hsubL : ∀ x, ∀ S ∈ recut a x, S.toSet ⊆ Wa.toSet :=
    fun x S hS => (subset_slotListSet hS).trans (hcgW x)
  have hP : ∀ S ∈ P, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · rcases List.mem_append.mp hS with hS | hS
      · exact h.ext_valid.debits_sub a i₀ w S hS
      · exact hsubL bs S hS
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_rep12 hS)
      exact hH.sub e he
  have hQ : ∀ S ∈ Q, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i₀ bs S hS
    · exact hsubL w S hS
  have hE' : ∀ e ∈ plainHeld E, e.slot.toSet ⊆ Wa.toSet := fun e he => by
    unfold plainHeld at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hH.sub e' he'
  obtain ⟨hC11, hC13⟩ := guardC_boundsW hinp h.dense
  have hcf : ∀ e ∈ plainHeld E, |(fun _ => 12 - guardC K k inp.j) e| ≤ 1 := fun _ _ => by
    rw [abs_le]; constructor <;> linarith
  -- the child's guard
  have hr : V ((st.layout a).child.reader i₀) = μ := by rw [hμdef, reader_rch h.st_valid a i₀]
  have hchain : ∀ x, (i₀, x) ∈ inp.G.edges →
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod (steps a) i₀ x = F x := by
    intro x hx
    rw [chain_list h.st_valid h.ext_valid a (steps a) hpw hval hx]
  have hguard : guardC K k inp.j * heldSum μ E ≤ F w - F bs := by
    have hcg := child_guardW hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.no_lift a)
      (h.free a) ht hbsG hbsD
    rw [hr] at hcg
    by_cases hc : contFlag t = true
    · have := hcg.1 hc
      rw [hchain _ (hM i₀), hchain _ hbsG] at this
      rw [hwc hc]; exact this
    · obtain ⟨wc, hwcL, hlead⟩ := hcg.2
      rw [hchain _ (hLG hwcL), hchain _ hbsG] at hlead
      have := hwmax (Bool.eq_false_iff.mpr hc) wc (by
        rw [hcands, List.mem_filter]; exact ⟨List.mem_finRange _, by simpa using hwcL⟩)
      linarith
  have hmodel : listVal μ P - listVal μ Q ≤
      ((plainHeld E).map fun e => (fun _ => 12 - guardC K k inp.j) e * μ.val e.slot.toSet).sum := by
    rw [sum_plainHeld, hPdef, hQdef, listVal_append, listVal_append, listVal_append, listVal_rep12,
      listVal_slots]
    simp only [hFdef] at hguard
    linarith
  have hW := rowWit_spec V (inp.reader (rch st a i₀)) (inp.reader i₀) (h.spare_disj a)
    (h.spare_fit a (rch st a i₀)) (depthS k) (fun _ => 12 - guardC K k inp.j) (plainHeld E) hE' hcf
    P Q hP hQ hmodel
  have hlenE : E.length ≤ divSlotCap K (inp.j + 1) := by
    have := h.held_len a; rwa [heldOf_eq ht] at this
  have hlenP : (P.length : ℝ) ≤ 5 + 21100 * A + 12 * divSlotCap K (inp.j + 1) := by
    have h1 : P.length ≤ 5 + (recut a bs).length + 12 * divSlotCap K (inp.j + 1) := by
      rw [hPdef, List.length_append, List.length_append, length_rep12, List.length_map]
      have := h.ext_valid.debits_len a i₀ w
      omega
    have h2 := h.recut_len a hbsG
    have : (P.length : ℝ) ≤ 5 + (recut a bs).length + 12 * divSlotCap K (inp.j + 1) := by
      exact_mod_cast h1
    linarith
  have hlenQ : (Q.length : ℝ) ≤ 5 + 21100 * A := by
    have h1 : Q.length ≤ 5 + (recut a w).length := by
      rw [hQdef, List.length_append]; have := h.ext_valid.debits_len a i₀ bs; omega
    have h2 := h.recut_len a hwG
    have : (Q.length : ℝ) ≤ 5 + (recut a w).length := by exact_mod_cast h1
    linarith
  have hlenE' : (plainHeld E).length ≤ divSlotCap K (inp.j + 1) := by
    unfold plainHeld; rw [List.length_map]; exact hlenE
  refine (SpecDep.of_spec hW).map fun XY m₃ ⟨⟨hX, hY, heq, hcov⟩, hm₃⟩ => ?_
  refine ⟨⟨?_, fun i₁ w₁ hw₁ => ⟨t, ht, ?_⟩, fun t' i₁ ht' hg' => ?_⟩, ?_⟩
  · simp only [List.length_append]
    split_ifs <;> simp [candsW] <;> omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw₁
    rw [hg, hw₁.1]
  · rw [ht] at ht'; cases ht'; rw [hg] at hg'; cases hg'
    refine ⟨⟨a, rch st a i₀, XY.1, XY.2⟩, rfl, rfl, rfl, hX, hY, heq, fun hnone => ?_,
      fun hfit => ?_⟩
    · -- the witness covers the guard excess
      have hunc : listVal (V (inp.reader i₀)) (ext.debits a i₀ w) <
          4 * inp.mval V i₀ Wa.toSet := by
        by_contra hc
        obtain ⟨c, hc', hd⟩ := hccclip (le_of_not_gt hc)
        exact hnone c (List.mem_append_left _ hc') hd
      have hcall := call_guard h.ext_valid a hpw hwG hbsG hunc
      have ho := hobs a
      rw [heldOf_eq ht] at ho
      have hsv := obsSE_heldSum ho i₀
      have hsw : fS w = inp.score V (intactGrants st a (recut a)) i₀ w := by
        rw [hfS]; unfold obsS
        exact obsSC_eq ho (fg := intactGrants st a (recut a)) (old := (st.layout a).placed)
          (fun _ => rfl) hpw (fun i l hil => h.ext_valid.placedVal_eq a i l hil) hwG
      have hsb : fS bs = inp.score V (intactGrants st a (recut a)) i₀ bs := by
        rw [hfS]; unfold obsS
        exact obsSC_eq ho (fg := intactGrants st a (recut a)) (old := (st.layout a).placed)
          (fun _ => rfl) hpw (fun i l hil => h.ext_valid.placedVal_eq a i l hil) hbsG
      have hlead : fS w ≤ leadObs inp ext a t (recut a) (obs a) i₀ := by
        unfold leadObs
        split_ifs with hc
        · rw [hwc hc]
        · have hneL : ((lastGraph t).neighbors i₀).Nonempty :=
            ⟨m, BipOpenGraph.mem_neighbors.mpr (hML i₀)⟩
          exact (argmaxN_spec fS hneL).2 w hwL
      have hgx : gExc inp st ext a t (recut a) (obs a) i₀ =
          (guardC K k inp.j - xiTol k) * heldSum (V (inp.reader i₀)) E - st.bErr i₀ -
            (leadObs inp ext a t (recut a) (obs a) i₀ - fS bs) := by
        unfold gExc
        simp only [hne, ↓reduceIte]
        rw [hsv]
      have hξ : (1 / 2 : ℝ) ^ depthS k ≤ xiTol k :=
        (half_pow_depthS_le_xi hk).trans
          (mul_le_of_le_one_right (xiTol_pos hk).le (ypow_le_one hk 84))
      have hH0 : 0 ≤ heldSum (V (inp.reader i₀)) E := List.sum_nonneg fun y hy => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy; exact (V _).val_nonneg _
      have hmult := rowMult_le_Cprobe'W hinp h.dense hlenP hlenQ hlenE'
      have hg := abs_nonneg ((V (inp.reader i₀)).val XY.1.toSet - (V (inp.reader i₀)).val XY.2.toSet)
      have hmg := mul_le_mul_of_nonneg_right hmult hg
      rw [sum_plainHeld, sum_plainHeld_one, hPdef, hQdef, listVal_append, listVal_append,
        listVal_append, listVal_rep12, listVal_slots] at hcov
      rw [listVal_append, listVal_append] at hcall
      have hhξ := mul_le_mul_of_nonneg_right hξ hH0
      generalize (1 / 2 : ℝ) ^ depthS k = q at hcov hhξ
      show gExc inp st ext a t (recut a) (obs a) i₀ ≤
        C_probe k * |inp.mval V i₀ XY.1.toSet - inp.mval V i₀ XY.2.toSet|
      unfold EnclosedLevelInput.mval
      rw [hgx]
      rw [hsw] at hlead
      rw [hsb]
      linarith only [hlead, hcall, hcov, hhξ, hmg]
    · simp only [hfit, ↓reduceIte, candsW]
      exact ⟨List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · -- the cost
    have hm₂R : (m₂ : ℝ) ≤ 91 := by exact_mod_cast hm₂
    have hm₃R : (m₃ : ℝ) ≤ rowCost P.length Q.length (plainHeld E).length (depthS k) := by
      exact_mod_cast hm₃
    rw [rowCost_eq] at hm₃R
    push_cast at hm₃R
    have hE0 : ((plainHeld E).length : ℝ) ≤ divSlotCap K (inp.j + 1) := by exact_mod_cast hlenE'
    have hs0 : (0 : ℝ) ≤ depthS k := by positivity
    have hEs := mul_le_mul_of_nonneg_right hE0 (show (0 : ℝ) ≤ 23 * depthS k + 11 by positivity)
    push_cast
    linarith only [hm₁, hm₂R, hm₃R, hlenP, hlenQ, hEs]

/-- The readings of one layout cost at most `21004 A_{j-1}`. -/
lemma ProbeHypW.restore_cost (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    (a : Fin 2) :
    ((restoreReadSum inp ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a) : ℕ) : ℝ) ≤
      21004 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hkA := k_le_AW hinp
  have hread := sum_titleReaders_le_of_frag2W hinp (h.frag a)
  have hsum : ∑ l, (recut a l).length * (titleReaders inp l).card ≤
      ∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card :=
    Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (by simp [intactGrants])
  have hsumR : ((∑ l, (recut a l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut a l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  have hH : ((heldOf (steps a)).map TK.WeightedSlot.slot).length ≤ divSlotCap K inp.j := by
    rw [List.length_map]
    have := h.held_len a
    have := divSlotCap_step (K := K) (j := inp.j) h.dense
    omega
  have hHk : ((((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans h.dense (Nat.le_succ _))
    have h3 : ((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k ≤
        2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k hH
      nlinarith
    have h3R : ((((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  linarith

/-- The witnesses of the rows cost at most `166 k + 844000 A_{j-1} + 23 k (D + 1) (s + 1)`. -/
lemma ProbeHypW.rows_cost (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    (obs : Fin 2 → RestoreObs n k) :
    ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) ≤
      166 * k + 844000 * GlobalComplexity.budgetA K (inp.j - 1) +
        23 * ((k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ)) := by
  classical
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  -- the rival titles
  have hedge : ∀ a i, (i, lstar inp ext steps recut obs a i) ∈ inp.G.edges := by
    intro a i
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨inp.M₀ i, BipOpenGraph.mem_neighbors.mpr (hinp.matching i)⟩
    exact (argmaxN_spec _ hne).1
  have hriv : ∀ a, ((∑ i, (recut a (lstar inp ext steps recut obs a i)).length : ℕ) : ℝ) ≤
      21100 * A := by
    intro a
    have hs := sum_rival_length_leW hinp (h.frag a) (fun i => lstar inp ext steps recut obs a i)
      (hedge a)
    refine le_trans ?_ hs
    exact_mod_cast Finset.sum_le_sum fun i _ => by simp [intactGrants]
  have hmat : ∀ a, ((∑ i, (recut a (matchOf (steps a) i)).length : ℕ) : ℝ) ≤ 21100 * A := by
    intro a
    have hs := sum_matched_length_leW hinp (h.frag a) (matchOf (steps a))
    refine le_trans ?_ hs
    exact_mod_cast Finset.sum_le_sum fun i _ => by simp [intactGrants]
  have hDs : divSlotCap K (inp.j + 1) * (23 * depthS k + 11) ≤
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1)) := by nlinarith
  have hpt : ∀ i, rowQ inp st ext steps recut obs i ≤
      166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1)) := by
    intro i
    unfold rowQ
    rw [rowCost_eq]
    rcases Fin.exists_fin_two.mp ⟨astar inp st ext steps recut obs i, rfl⟩ with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hsumR : ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) ≤
      ((∑ i, (166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1))) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have e : ((∑ i, (166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1))) : ℕ) : ℝ) =
      166 * k + 10 * (((∑ i, (recut 0 (lstar inp ext steps recut obs 0 i)).length : ℕ) : ℝ) +
        ((∑ i, (recut 1 (lstar inp ext steps recut obs 1 i)).length : ℕ) : ℝ)) +
      10 * (((∑ i, (recut 0 (matchOf (steps 0) i)).length : ℕ) : ℝ) +
        ((∑ i, (recut 1 (matchOf (steps 1) i)).length : ℕ) : ℝ)) +
      23 * ((k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ)) := by
    push_cast
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have := hriv 0; have := hriv 1; have := hmat 0; have := hmat 1
  linarith

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ}
variable {Xk : Fin 2 → ChildStep n K k → Prop}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


/-- The guard margin beats the lead coefficient by half the continuation error. -/
lemma guardC_sub_leadW (hinp : ValidW j₀ V inp) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    eps_g_tol TK.T_trial k / 2 ≤ guardC K k inp.j - leadCoef K k inp.j := by
  have hlev := childLevelW hinp hdense
  unfold guardC leadCoef
  linarith [hlev.u_le_a]

/-- **A failed guard makes a significant demand.** If the call's lead of some row against its
best pruned title falls short of `leadCoef` times the held chart, then some row's compression error
and demand exceed `N^{-100}` times its effective value. -/
theorem guard_sigW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    {fW : Fin n → ℝ}
    {gs : Fin 2 → Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hgs : ∀ a, GuardPost V inp st ext spareHost steps recut obs fW a (gs a)) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) {i : Fin k}
    (hpr : (prunedN inp.G (lastGraph t) i).Nonempty)
    (hfail : leadObs inp ext a t (recut a) (obs a) i -
        obsS inp ext a (recut a) (obs a) i
          (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i) <
      leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i) :
    ∃ i₀, ypow k 100 * TK.wslotEffVal (V (inp.reader i₀)) (lastHeld t) <
      st.bErr i₀ + DtrOf inp st ext steps recut obs gs i₀ := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  obtain ⟨hH, -⟩ := lastHeld_factsW hinp h.dense h.st_valid a (h.record a) ht
  have ho := hobs a
  rw [heldOf_eq ht] at ho
  have hev : ∀ i, obsEV inp (lastHeld t) (obs a) i = TK.wslotEffVal (V (inp.reader i)) (lastHeld t) :=
    fun i => obsEV_eq ho i
  have hsv : ∀ i, obsSE inp (lastHeld t) (obs a) i = heldSum (V (inp.reader i)) (lastHeld t) :=
    fun i => obsSE_heldSum ho i
  -- the guard excess of row `i` is significant
  have hsig : ypow k 100 * obsEV inp (lastHeld t) (obs a) i <
      st.bErr i + gExc inp st ext a t (recut a) (obs a) i := by
    have hgx : gExc inp st ext a t (recut a) (obs a) i =
        (guardC K k inp.j - xiTol k) * obsSE inp (lastHeld t) (obs a) i - st.bErr i -
          (leadObs inp ext a t (recut a) (obs a) i -
            obsS inp ext a (recut a) (obs a) i
              (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i)) := by
      unfold gExc; simp only [hpr, ↓reduceIte]
    rw [hgx, hev]
    have hgl := guardC_sub_leadW hinp h.dense
    have hsl := slack_le hk
    have heps : 0 ≤ eps_g_tol TK.T_trial k := (childLevelW hinp h.dense).eps_nonneg
    have hle := hH.effVal_le_sum (V (inp.reader i))
    have hev0 : 0 ≤ TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := by
      unfold TK.wslotEffVal
      exact List.sum_nonneg fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (hH.res_nonneg hk he) ((V _).val_nonneg _)
    rw [hsv] at hfail ⊢
    have hy0 := (ypow_pos hk 100).le
    have h1 : ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) ≤
        ypow k 100 * heldSum (V (inp.reader i)) (lastHeld t) := mul_le_mul_of_nonneg_left hle hy0
    have hS0 : 0 ≤ heldSum (V (inp.reader i)) (lastHeld t) := le_trans hev0 hle
    have h2 : ypow k 100 * heldSum (V (inp.reader i)) (lastHeld t) ≤
        (guardC K k inp.j - xiTol k - leadCoef K k inp.j) * heldSum (V (inp.reader i)) (lastHeld t) :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    nlinarith
  -- the first significant row
  have hfind : (List.finRange k).find? (fun i =>
      decide ((prunedN inp.G (lastGraph t) i).Nonempty ∧
        ypow k 100 * obsEV inp (lastHeld t) (obs a) i < st.bErr i +
          gExc inp st ext a t (recut a) (obs a) i)) ≠ none := by
    intro hnone
    have := List.find?_eq_none.mp hnone i (List.mem_finRange i)
    simp only [decide_eq_true_eq] at this
    exact this ⟨hpr, hsig⟩
  obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp hfind
  have hp₀ := List.find?_some hi₀
  simp only [decide_eq_true_eq] at hp₀
  have hg : gRow inp st ext a t (recut a) (obs a) = some i₀ := hi₀
  obtain ⟨w, hw, -⟩ := (hgs a).2.2 t i₀ ht hg
  have hge := gVal_ge (inp := inp) (st := st) (ext := ext) (recut := recut) (obs := obs)
    (g := gs a) ht hw
  refine ⟨i₀, ?_⟩
  rw [← hev]
  have : gVal inp st ext steps recut obs (gs a) a i₀ ≤ DtrOf inp st ext steps recut obs gs i₀ := by
    unfold DtrOf
    refine le_trans ?_ (le_max_right _ _)
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  linarith [hp₀.2]

end

section

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDenseHandOff

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
variable {Xk : Fin 2 → ChildStep n K k → Prop}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


/-- **The checks of the restoration hold when every demand is small.** If every row's shortfall
on the intact grants is at most the child's tolerance and the slack `ξ + N^{-100}` times the
effective value of the held chart, and every row's guard excess is below the threshold of the
guard stage, then the kept outcome meets `KeepOK`. -/
theorem keepOK_of_smallW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (a : Fin 2) {t : ChildStep n K k} (ht : (steps a).getLast? = some t)
    (hpos : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t))
    (hopen : ∀ i l, (i, l) ∈ inp.G.edges →
      effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i l -
          effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i (lastMatch t i) ≤
        (lastTol K k inp.j t + xiTol k + ypow k 100) *
          TK.wslotEffVal (V (inp.reader i)) (lastHeld t))
    (hguard : ∀ i, (prunedN inp.G (lastGraph t) i).Nonempty →
      leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i ≤
        leadObs inp ext a t (recut a) (obs a) i -
          obsS inp ext a (recut a) (obs a) i
            (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i))
    {p : Proposal k} (hp : keptProp t = some p) :
    KeepOK V inp (steps a).length (intactGrants st a (recut a)) p := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  have hlev := childLevelW hinp h.dense
  obtain ⟨hH, hM⟩ := lastHeld_factsW hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hLG, hML⟩ := lastGraph_facts h.st_valid a (h.record a) ht
  obtain ⟨hpw, -, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  have ho := hobs a
  rw [heldOf_eq ht] at ho
  have hF := lastFacts (h.record a) ht
  have hGc : (st.layout a).child.G = inp.G := (h.st_valid.child_frame a).2.2.2
  have hsl := slack_le hk
  have heps := hlev.eps_nonneg
  have hev0 : ∀ i, 0 ≤ TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := fun i => (hpos i).le
  have hadd := u_child_add_leW hinp h.dense
  set fg := intactGrants st a (recut a) with hfg
  -- the lead of a guard, in exact values
  have hlead : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ (lastGraph t).edges →
      leadCoef K k inp.j * heldSum (V (inp.reader i)) (lastHeld t) ≤
        (if contFlag t then inp.score V fg i (lastMatch t i)
          else inp.score V fg i (argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i)) -
          inp.score V fg i b := by
    intro i b hb hbD
    have hpr : (prunedN inp.G (lastGraph t) i).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨BipOpenGraph.mem_neighbors.mpr hb, hbD⟩⟩
    have hg := hguard i hpr
    obtain ⟨hbsG, -, hbsmax⟩ := argmaxP_spec (obsS inp ext a (recut a) (obs a) i) hpr
    have hbmax := hbsmax b hb hbD
    rw [obsS_eq h.ext_valid a ho hpw hb, obsS_eq h.ext_valid a ho hpw hbsG] at hbmax
    rw [obsSE_heldSum ho, obsS_eq h.ext_valid a ho hpw hbsG] at hg
    unfold leadObs at hg
    have hneL : ((lastGraph t).neighbors i).Nonempty :=
      ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
    split_ifs at hg ⊢ with hc
    · rw [obsS_eq h.ext_valid a ho hpw (hM i)] at hg
      linarith
    · rw [obsS_eq h.ext_valid a ho hpw (hLG (argmaxN_spec _ hneL).1)] at hg
      linarith
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · -- a completion keeps nothing
    unfold keptProp at hp; rw [hto] at hp; cases hp
  · -- a continuation
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    have hG : lastGraph t = G' := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = true := by unfold contFlag; rw [hto]
    have hs := hF.sem
    rw [hto] at hs
    obtain ⟨-, -, hsubT, hltT, hMT, -, -, -, -⟩ := hs
    have hG'sub : G'.edges ⊆ inp.G.edges := by
      have := hF.graph; rw [hGc] at this; exact hsubT.trans this
    have hrf : ∀ i l, TK.wslotRefundVal (V (inp.reader i)) (lastHeld t) l = 0 := by
      intro i l; rw [h1]; simp [TK.wslotRefundVal, plainSlot]
    have hevT : ∀ i, TK.wslotEffVal (V (inp.reader i)) (lastHeld t) = inp.mval V i T.toSet := by
      intro i; rw [h1, OracleDenseG3Restore.effVal_plain]; rfl
    have hsumT : ∀ i, heldSum (V (inp.reader i)) (lastHeld t) = inp.mval V i T.toSet := by
      intro i; rw [h1]; simp [heldSum, plainSlot, EnclosedLevelInput.mval]
    refine ⟨?_, fun i l hil => ?_, fun i b hb hbD => ?_, ?_⟩
    · have h1' := continued_numEdges_lt hto hF.sem
      have h2' : t.input.G.numEdges ≤ inp.G.numEdges := by
        have := hF.graph; rw [hGc] at this
        exact Finset.card_le_card this
      omega
    · have := hopen i l (hG'sub hil)
      unfold effScoreOf at this
      rw [hrf, hrf, h2, h3, hevT] at this
      have hT0 := mval_nonneg (V := V) (inp := inp) i T.toSet
      have : (xiTol k + ypow k 100) * inp.mval V i T.toSet ≤
          eps_g_tol TK.T_trial k / 2 * inp.mval V i T.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hT0
      show inp.score V fg i l - inp.score V fg i (M' i) ≤
        (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) * inp.mval V i T.toSet
      nlinarith
    · have := hlead i b hb (by rw [hG]; exact hbD)
      simp only [hcf, ↓reduceIte] at this
      rw [h2, hsumT] at this
      exact this
    · -- the charge of the stop
      have hret : t.retGraph = G' := by unfold ChildStep.retGraph; rw [hto]
      rcases (h.record a).stopped with hlen | ⟨t', ht', hrea⟩
      · exact Or.inr (Or.inl hlen)
      · have htt : t' = t := by rw [ht] at ht'; exact (Option.some_inj.mp ht').symm
        subst htt
        rw [hret] at hrea
        rcases hrea with hnc | hne | hls | hcl
        · exact absurd (isContinued_iff.mpr ⟨g, T, G', M', newA, hto⟩) hnc
        · exact Or.inl hne
        · exact Or.inr (Or.inr (Or.inl hls))
        · exact Or.inr (Or.inr (Or.inr hcl))
  · -- an unspent account
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    have hG : lastGraph t = acct.G_div := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    have hs := hF.sem
    rw [hto] at hs
    obtain ⟨hV, -⟩ := hs
    have ha := a_tol_succ_eqW hinp
    refine ⟨⟨fun i l hil => ?_, fun i b hb hbD => ?_⟩, ?_⟩
    · have := hopen i l (hLG (hG ▸ hil))
      unfold effScoreOf at this
      rw [h1, h2, h3] at this
      have hev := hev0 i
      rw [h1] at hev
      have haj : 0 ≤ a_tol TK.A_trial k inp.j / k := by
        have := a_tol_nonneg hk TK.A_trial inp.j; positivity
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hcoef : a_tol TK.A_trial k (inp.j + 1) / k + xiTol k + ypow k 100 ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
        rw [ha]
        have : a_tol TK.A_trial k inp.j / 8 / k = a_tol TK.A_trial k inp.j / k / 8 := by ring
        rw [this]
        linarith [hlev.u_nonneg]
      have := mul_le_mul_of_nonneg_right hcoef hev
      show (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) acct.E l) -
          (inp.score V fg i (acct.M_acct i) + TK.wslotRefundVal (V (inp.reader i)) acct.E
            (acct.M_acct i)) ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) *
              TK.wslotEffVal (V (inp.reader i)) acct.E
      linarith
    · have hneL : ((lastGraph t).neighbors i).Nonempty :=
        ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
      have hw := (argmaxN_spec (obsS inp ext a (recut a) (obs a) i) hneL).1
      refine ⟨argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i, by rw [← hG]; exact hw, ?_⟩
      have := hlead i b hb (by rw [hG]; exact hbD)
      rw [hcf] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [heldSum_eq_wslotSet hH, h1] at this
      exact this
    · have hpos' : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E := fun i => h1 ▸ hpos i
      exact chooseKind_of_child_pos h.st_valid a (h.record a) ht hto hpos'
  · -- a tiny tail
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    have hcar := tail_carvedW hinp (h.record a) ht hto
    refine ⟨⟨fun i l hil => ?_, fun i b hb hbD => ?_⟩, ?_⟩
    · have := hopen i l (hLG (hG ▸ hil))
      unfold effScoreOf at this
      rw [h1, h2, h3] at this
      have hev := hev0 i
      rw [h1] at hev
      have hcoef : u_cont_tol TK.T_trial K k (inp.j + 1) + xiTol k + ypow k 100 ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) := by linarith
      have := mul_le_mul_of_nonneg_right hcoef hev
      show (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) l) -
          (inp.score V fg i (t.input.M₀ i) + TK.wslotRefundVal (V (inp.reader i))
            (carveE t.input.W_slot D) (t.input.M₀ i)) ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) *
              TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
      linarith
    · have hneL : ((lastGraph t).neighbors i).Nonempty :=
        ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
      have hw := (argmaxN_spec (obsS inp ext a (recut a) (obs a) i) hneL).1
      refine ⟨argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i, by rw [← hG]; exact hw, ?_⟩
      have := hlead i b hb (by rw [hG]; exact hbD)
      rw [hcf] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [heldSum_eq_wslotSet hH, h1] at this
      exact this
    · exact chooseKind_carve_isSome h.st_valid a (h.record a) ht hto hcar t.input.G

/-- The extras of a witness: the two readers differ, and the pieces are disjoint. -/
lemma wit_extraW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) {w : SignedRecutWit k}
    {i : Fin k} {D : ℝ} (hD : 0 < D)
    (hX : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet) (hY : w.Y.toSet ⊆ (spareHost w.lay).toSet)
    (heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet)
    (hcov : D ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|) :
    inp.reader w.r_other ≠ inp.reader i ∧ Disjoint w.X.toSet w.Y.toSet := by
  refine ⟨fun hreq => ?_, Set.disjoint_of_subset hX hY (h.spare_disj w.lay)⟩
  unfold EnclosedLevelInput.mval at heq hcov
  rw [hreq] at heq
  rw [heq, sub_self, abs_zero, mul_zero] at hcov
  exact absurd hD (not_lt.mpr hcov)

/-- **The result is valid** once no candidate is a discrepancy. -/
theorem probe_validW (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    {fW : Fin n → ℝ} (hfW : ∀ i, fW (inp.reader i) = inp.mval V i inp.W_slot.toSet)
    {cl : Fin 2 → Fin k → List (CakeSlot × Fin k × Fin k)}
    (hcl : ∀ a i, (cl a i).length ≤ 2 ∧ (∀ t, (steps a).getLast? = some t →
      4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
        listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
      ∃ c ∈ cl a i, DiscExact V inp c))
    {rw : Fin k → Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hrw : ∀ i, RowPost V inp st ext spareHost steps recut obs fW i (rw i))
    {g0 g1 : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hg0 : GuardPost V inp st ext spareHost steps recut obs fW 0 g0)
    (hg1 : GuardPost V inp st ext spareHost steps recut obs fW 1 g1)
    (hnone : ∀ c ∈ allCands cl rw g0 g1, ¬ DiscExact V inp c) :
    RecutValidX V inp st ext spareHost steps recut Xk
      ⟨fun i => DtrOf inp st ext steps recut obs (pick2 g0 g1) i,
        fun i => witOf inp st ext steps recut obs rw (pick2 g0 g1) i⟩ := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set gs := pick2 g0 g1 with hgsdef
  have hgs : ∀ a, GuardPost V inp st ext spareHost steps recut obs fW a (gs a) := by
    intro a
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · simpa [hgsdef, pick2] using hg0
    · simpa [hgsdef, pick2] using hg1
  have hnone_cl : ∀ a i, ∀ c ∈ cl a i, ¬ DiscExact V inp c := fun a i c hc =>
    hnone c (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩⟩)))
  have hnone_rw : ∀ i, ∀ c ∈ (rw i).2, ¬ DiscExact V inp c := fun i c hc =>
    hnone c (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, hc⟩)))
  have hnone_g : ∀ a, ∀ c ∈ (gs a).2, ¬ DiscExact V inp c := by
    intro a c hc
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact hnone c (List.mem_append_right _ (List.mem_append_left _ (by simpa [hgsdef, pick2] using hc)))
    · exact hnone c (List.mem_append_right _ (List.mem_append_right _ (by simpa [hgsdef, pick2] using hc)))
  have hunc : ∀ a t, (steps a).getLast? = some t → ∀ i,
      listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) <
        4 * inp.mval V i (st.layout a).child.W_slot.toSet := by
    intro a t ht i
    by_contra hc
    obtain ⟨c, hc', hd⟩ := (hcl a i).2 t ht (le_of_not_gt hc)
    exact hnone_cl a i c hc' hd
  -- the open witnesses
  have hwitO : ∀ i, 0 < Dof inp st ext steps recut obs i → ∃ w : SignedRecutWit k,
      (rw i).1 = some w ∧ w.r_other = rch st w.lay i ∧
      w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost w.lay).toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      Dof inp st ext steps recut obs i ≤
        C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet| ∧
      (Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) <
          KtaxF k * Dof inp st ext steps recut obs i →
        (w.X, i, w.r_other) ∈ (rw i).2 ∧ (w.Y, i, w.r_other) ∈ (rw i).2) := by
    intro i hD
    obtain ⟨w, hw1, hr, hX, hY, heq, hcov, hcand⟩ := (hrw i).2.2 hD
    refine ⟨w, hw1, hr, hX, hY, heq, hcov (fun t ht => hunc w.lay t ht i), fun hfit => hcand ?_⟩
    rw [hfW]; exact hfit
  -- the guard witnesses
  have hwitG : ∀ a i, 0 < gVal inp st ext steps recut obs (gs a) a i → ∃ w : SignedRecutWit k,
      (gs a).1 = some (i, w) ∧ w.lay = a ∧ w.r_other = rch st a i ∧
      w.X.toSet ⊆ (st.layout a).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost a).toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      gVal inp st ext steps recut obs (gs a) a i ≤
        C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet| ∧
      (Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) <
          KtaxF k * gVal inp st ext steps recut obs (gs a) a i →
        (w.X, i, w.r_other) ∈ (gs a).2 ∧ (w.Y, i, w.r_other) ∈ (gs a).2) := by
    intro a i hpos
    obtain ⟨t, w, ht, hgw, hval⟩ := gVal_pos hpos
    obtain ⟨t', ht', hgr⟩ := (hgs a).2.1 i w hgw
    rw [ht] at ht'; cases ht'
    obtain ⟨w', hw', hlay, hr, hX, hY, heq, hcov, hcand⟩ := (hgs a).2.2 t i ht hgr
    rw [hgw] at hw'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hw'
    subst hw'
    refine ⟨w, hgw, hlay, hr, hX, hY, heq, ?_, fun hfit => hcand ?_⟩
    · rw [hval]; exact hcov (hnone_g a)
    · rw [hfW, ← hval]; exact hfit
  have hDge : ∀ i, Dof inp st ext steps recut obs i ≤ DtrOf inp st ext steps recut obs gs i :=
    fun i => le_max_left _ _
  have hshort : ∀ a t, (steps a).getLast? = some t → ∀ i,
      inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
          (lastMatch t) i ≤
        (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
          st.bErr i + DtrOf inp st ext steps recut obs gs i := by
    intro a t ht i
    have hexc := obsExc_le_Dof (inp := inp) (st := st) (ext := ext) (steps := steps)
      (recut := recut) obs a i
    obtain ⟨hH, hM⟩ := lastHeld_factsW hinp h.dense h.st_valid a (h.record a) ht
    obtain ⟨hpw, -, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
    have ho := hobs a
    rw [heldOf_eq ht] at ho
    have hsh : inp.G.rowShortfall (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a))
        (matchOf (steps a)) i =
        inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
          (lastMatch t) i := by
      rw [heldOf_eq ht, matchOf_eq ht]
      exact rowShortfall_congr _ (fun l hil => obsEff_eq h.ext_valid a ho hpw hil) (hM i)
    have hev : obsEV inp (heldOf (steps a)) (obs a) i = TK.wslotEffVal (V (inp.reader i))
        (lastHeld t) := by
      rw [heldOf_eq ht]; exact obsEV_eq ho i
    unfold obsExc at hexc
    rw [hsh, hev, tolOf_eq ht] at hexc
    linarith [hDge i]
  have hthr0 : ∀ i, 0 ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := fun i => by
    have := Fm_pos hk; have := hinp.mval_pos i; positivity
  -- the fit of each demand
  have hfitO : ∀ i, KtaxF k * Dof inp st ext steps recut obs i ≤
      Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
    intro i
    by_contra hfit
    rw [not_le] at hfit
    have hDpos : 0 < Dof inp st ext steps recut obs i := by
      by_contra hle
      rw [not_lt] at hle
      have := mul_nonpos_of_nonneg_of_nonpos (KtaxF_pos hk).le hle
      linarith [hthr0 i]
    obtain ⟨w, -, -, hX, hY, heq, hcov, hcand⟩ := hwitO i hDpos
    obtain ⟨hcX, hcY⟩ := hcand hfit
    have hgap := fit_gap hk (hinp.mval_pos i) hfit hcov
    rcases pair_discW hinp (hX.trans (childSlot_sub h.st_valid w.lay))
      (hY.trans (h.spare_sub w.lay)) heq hgap with hd | hd
    · exact hnone_rw i _ hcX hd
    · exact hnone_rw i _ hcY hd
  have hfitG : ∀ a i, KtaxF k * gVal inp st ext steps recut obs (gs a) a i ≤
      Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
    intro a i
    rcases (gVal_nonneg (inp := inp) (st := st) (ext := ext) (steps := steps) (recut := recut)
      obs (gs a) a i).lt_or_eq with hpos | hz
    · by_contra hfit
      rw [not_le] at hfit
      obtain ⟨w, -, hlay, -, hX, hY, heq, hcov, hcand⟩ := hwitG a i hpos
      obtain ⟨hcX, hcY⟩ := hcand hfit
      have hgap := fit_gap hk (hinp.mval_pos i) hfit hcov
      rcases pair_discW hinp (hX.trans (childSlot_sub h.st_valid a))
        (hY.trans (h.spare_sub a)) heq hgap with hd | hd
      · exact hnone_g a _ hcX hd
      · exact hnone_g a _ hcY hd
    · rw [← hz, mul_zero]; exact hthr0 i
  refine ⟨fun i => le_trans (Dof_nonneg obs i) (hDge i), fun i => ?_, fun i hD => ?_,
    hshort, hunc, fun a t ht hXk hbank hpos hsmall => ?_⟩
  · -- the fit
    show KtaxF k * DtrOf inp st ext steps recut obs gs i ≤ _
    unfold DtrOf
    have hK := (KtaxF_pos hk).le
    rw [mul_max_of_nonneg _ _ hK, mul_max_of_nonneg _ _ hK]
    exact max_le (hfitO i) (max_le (hfitG 0 i) (hfitG 1 i))
  · -- the witness
    show ∃ w, witOf inp st ext steps recut obs rw gs i = some w ∧ _
    have hD' : 0 < DtrOf inp st ext steps recut obs gs i := hD
    unfold witOf
    unfold DtrOf at hD'
    split_ifs with hle h10
    · rw [max_eq_left hle] at hD'
      obtain ⟨w, hw1, hr, hX, hY, heq, hcov, -⟩ := hwitO i hD'
      obtain ⟨hne, hdj⟩ := wit_extraW h hD' hX hY heq hcov
      refine ⟨w, hw1, hr, hne, hX, hY, hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [max_eq_left hle]; exact hcov
    · have hm : max (Dof inp st ext steps recut obs i)
          (max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i)) =
          gVal inp st ext steps recut obs (gs 0) 0 i := by
        rw [max_eq_left h10, max_eq_right (le_of_lt (lt_of_not_ge (by rwa [max_eq_left h10] at hle)))]
      rw [hm] at hD'
      obtain ⟨w, hw1, hlay, hr, hX, hY, heq, hcov, -⟩ := hwitG 0 i hD'
      have hr' : w.r_other = rch st w.lay i := by rw [hlay]; exact hr
      have hX' : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet := by rw [hlay]; exact hX
      have hY' : w.Y.toSet ⊆ (spareHost w.lay).toSet := by rw [hlay]; exact hY
      obtain ⟨hne, hdj⟩ := wit_extraW h hD' hX' hY' heq hcov
      refine ⟨w, by rw [hw1]; rfl, hr', hne, hX', hY', hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [hm]; exact hcov
    · have h01 : gVal inp st ext steps recut obs (gs 0) 0 i ≤
          gVal inp st ext steps recut obs (gs 1) 1 i := le_of_lt (lt_of_not_ge h10)
      have hm : max (Dof inp st ext steps recut obs i)
          (max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i)) =
          gVal inp st ext steps recut obs (gs 1) 1 i := by
        rw [max_eq_right h01, max_eq_right (le_of_lt (lt_of_not_ge (by rwa [max_eq_right h01] at hle)))]
      rw [hm] at hD'
      obtain ⟨w, hw1, hlay, hr, hX, hY, heq, hcov, -⟩ := hwitG 1 i hD'
      have hr' : w.r_other = rch st w.lay i := by rw [hlay]; exact hr
      have hX' : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet := by rw [hlay]; exact hX
      have hY' : w.Y.toSet ⊆ (spareHost w.lay).toSet := by rw [hlay]; exact hY
      obtain ⟨hne, hdj⟩ := wit_extraW h hD' hX' hY' heq hcov
      refine ⟨w, by rw [hw1]; rfl, hr', hne, hX', hY', hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [hm]; exact hcov
  · -- a failed restoration has a significant demand
    have hne : lastHeld t ≠ [] := by
      intro he
      have := hpos ⟨0, by omega⟩
      rw [he] at this
      simp [TK.wslotEffVal] at this
    obtain ⟨p, hp⟩ := keptProp_isSome hne
    have hopen : ∀ i l, (i, l) ∈ inp.G.edges →
        effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i l -
            effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i (lastMatch t i) ≤
          (lastTol K k inp.j t + xiTol k + ypow k 100) *
            TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := by
      intro i l hil
      have h1 := BipOpenGraph.sub_le_rowShortfall
        (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t)) (lastMatch t) hil
      have h2 := hshort a t ht i
      have h3 := hsmall i
      show _ ≤ _
      linarith
    have hguard : ∀ i, (prunedN inp.G (lastGraph t) i).Nonempty →
        leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i ≤
          leadObs inp ext a t (recut a) (obs a) i -
            obsS inp ext a (recut a) (obs a) i
              (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i) := by
      intro i hpr
      by_contra hc
      obtain ⟨i₀, hi₀⟩ := guard_sigW h hobs hgs a ht hpr (lt_of_not_ge hc)
      have := hsmall i₀
      exact absurd hi₀ (not_lt.mpr this)
    have hkeep := keepOK_of_smallW h hobs a ht hpos hopen hguard hp
    refine h.keep_fails a t p ht hp hXk ⟨fun i => ?_, hkeep⟩
    rw [keptProp_held hp]
    exact hbank i

/-- **The probe of Section F.5 on recut grants** (Lemma F.1 with Lemma A.4). For
`C_w ≥ C_w_f5_probe`, the probe asks at most `(5/64) levelWorkBudget C_w K j` queries, and returns
a verified discrepancy with `AuditPost`, or the rows' demands and witnesses with
`RecutProbeRes.Valid`. -/
theorem runF5RecutProbe_specW (hCw : C_w_f5_probe ≤ C_w)
    (h : ProbeHypW C_w j₀ V inp st ext blk spareHost steps recut Xk) :
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ProbePostX C_w V inp blk st ext spareHost steps recut Xk out)
      (runF5RecutProbe inp st ext spareHost steps recut) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_AW hinp
  have hkA := k_le_AW hinp
  have hX := k_held_depth_le hinp.K_cutoff hk hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) h.dense
  set X := (k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ) with hXdef
  have hDX : (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) ≤ 131 * X := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hD0 : (0 : ℝ) ≤ divSlotCap K (inp.j + 1) := by positivity
    have hs0 : (0 : ℝ) ≤ depthS k := by positivity
    have h1 : (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) ≤
        131 * (((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1)) := by nlinarith
    have h2 : ((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1) ≤ X := by
      rw [hXdef]; push_cast
      have : (0 : ℝ) ≤ ((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1) := by positivity
      nlinarith
    linarith
  -- the budget
  have hbud : 4672000000 * A ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    unfold C_w_f5_probe at hCw
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  have hRA := spec_runFin (V := V) 2
    (fun a o => RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a) o)
    (fun a => restoreReadSum inp ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a))
    _ (fun a => readRestore_spec_sum V inp _ none (recut a))
  unfold runF5RecutProbe
  refine (SpecDep.of_spec hRA).bind fun obs m₁ ⟨hobs, hm₁⟩ => ?_
  have hm₁R : (m₁ : ℝ) ≤ 42008 * A := by
    have h1 : (m₁ : ℝ) ≤ ((∑ a : Fin 2, restoreReadSum inp
        ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a) : ℕ) : ℝ) := by
      exact_mod_cast hm₁
    rw [Fin.sum_univ_two] at h1
    push_cast at h1
    have := h.restore_cost 0; have := h.restore_cost 1
    linarith
  refine (SpecDep.of_spec (readSlot_spec V inp inp.W_slot)).bind fun fW m₂ ⟨hfW, hm₂⟩ => ?_
  have hm₂R : (m₂ : ℝ) ≤ k := by exact_mod_cast hm₂
  have hCL := spec_runFin (V := V) 2
    (fun a (cla : Fin k → List (CakeSlot × Fin k × Fin k)) => ∀ i, (cla i).length ≤ 2 ∧
      (∀ t, (steps a).getLast? = some t →
        4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
          listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
        ∃ c ∈ cla i, DiscExact V inp c))
    (fun _ => ∑ _i : Fin k, 91) _
    (fun a => spec_runFin k _ (fun _ => 91) _ (fun i => clipStep_specW h a i))
  refine (SpecDep.of_spec hCL).bind fun cl m₃ ⟨hcl, hm₃⟩ => ?_
  have hm₃R : (m₃ : ℝ) ≤ 182 * k := by
    have : m₃ ≤ 182 * k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm₃
      omega
    exact_mod_cast this
  have hRW := spec_runFin (V := V) k (fun i => RowPost V inp st ext spareHost steps recut obs fW i)
    (fun i => rowQ inp st ext steps recut obs i) _ (fun i => rowStep_specW h hobs fW i)
  refine (SpecDep.of_spec hRW).bind fun rw m₄ ⟨hrw, hm₄⟩ => ?_
  have hm₄R : (m₄ : ℝ) ≤ 166 * k + 844000 * A + 23 * X := by
    have h1 : (m₄ : ℝ) ≤ ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) := by
      exact_mod_cast hm₄
    have := h.rows_cost obs
    linarith
  refine (guardStage_specW h hobs fW 0).bind fun g0 m₅ ⟨hg0, hm₅⟩ => ?_
  refine (guardStage_specW h hobs fW 1).bind fun g1 m₆ ⟨hg1, hm₆⟩ => ?_
  have hlen : (allCands cl rw g0 g1).length ≤ 6 * k + 8 := by
    unfold allCands
    simp only [List.length_append]
    have h1 := length_flatMap_le (fun a => (List.finRange k).flatMap (cl a)) (k * 2)
      (fun a => by simpa using length_flatMap_le (cl a) 2 (fun i => (hcl a i).1) (List.finRange k))
      (List.finRange 2)
    have h2 := length_flatMap_le (fun i => (rw i).2) 2 (fun i => (hrw i).1) (List.finRange k)
    simp only [List.length_finRange] at h1 h2
    have := hg0.1; have := hg1.1
    omega
  refine (SpecDep.of_spec (firstDisc_spec C_w V inp (allCands cl rw g0 g1))).map
    fun r m₇ ⟨⟨hsome, hnone⟩, hm₇⟩ => ?_
  have hm₇R : (m₇ : ℝ) ≤ 24 * k + 32 := by
    have : m₇ ≤ 24 * k + 32 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · push_cast
    nlinarith
  · rcases r with _ | out
    · exact probe_validW h hobs (fun i => hfW i) hcl hrw hg0 hg1 (hnone rfl)
    · obtain ⟨⟨D, i₁, i₂, rfl⟩, hsem⟩ := hsome _ rfl
      exact ⟨hsem, denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂,
        fun acct kind h => by cases h⟩

end

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseHandOff
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 2: The posting stage for the posted input with the weak validity -/

section

open LeanCubic.UpperBound.OracleDenseStockPrelim

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDensePrelim

open LeanCubic.UpperBound.OracleDensePrelimFull

open LeanCubic.UpperBound.OracleDenseAuditG3

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
  (W : CakeSlot) (R : LayRec k)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}


/-- A fitted incidence and the matched reader of its title lie in one class. -/
lemma cls_titleRow_of_fittedW (hinp : ValidW j₀ V inp) {sv : Fin k → ℝ} {i l : Fin k}
    (h : IsFittedEdge inp sv i l) : inp.cls (titleRow inp l) = inp.cls i := by
  have h1 := (Finset.mem_sdiff.mp h).1
  rw [BipOpenGraph.mem_heavyPrivateEdges] at h1
  have hr := h1.2.2.1 (BipOpenGraph.mem_readers.mpr ((show (titleRow inp l, l) ∈ inp.G.edges from titleRow_edge (inp := zeroA inp) hinp.zv l)))
  simpa [clsSet] using hr

end

section

open LeanCubic.UpperBound.OracleDenseStockPrelim

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDensePrelim

open LeanCubic.UpperBound.OracleDensePrelimFull

open LeanCubic.UpperBound.OracleDenseAuditG3

open Set MeasureTheory

open scoped BigOperators

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
  (W : CakeSlot) (R : LayRec k)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {W : CakeSlot} {placedOf : Fin k → List CakeSlot}
  {R : LayRec k}


/-- On a fitted incidence, the deficit `α_i - β_l` is the cap minus the fitted score. -/
lemma LayRec.fitted_boundsW (hinp : ValidW j₀ V inp) (R : LayRec k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) :
    LayRec.cap inp R i - (fitC inp sv (inp.cls i)).b * sv i ≤
        LayRec.sc inp R i l + LayRec.dFit inp sv R i l ∧
      LayRec.sc inp R i l + LayRec.dFit inp sv R i l ≤ LayRec.cap inp R i := by
  have hc := cls_titleRow_of_fittedW hinp h
  have hs : 0 < sv i := by rw [hsv]; exact hinp.mval_pos i
  have hsvt : sv (titleRow inp l) = sv i := by
    rw [hsv, hsv]
    simp only [EnclosedLevelInput.mval, reader_eq_of_cls hc]
  have hfit := abs_le.mp (fit_bound h)
  set f := fitC inp sv (inp.cls i)
  have hb : f.b = 2 * f.g := rfl
  have hβ : LayRec.β inp sv R l = f.p l * sv i + R.PV (rep inp i) l := by
    unfold LayRec.β
    rw [hc, hsvt, rep_eq_of_cls hc]
  have hA : normTable inp sv i l * sv i = inp.A_mod i l := by
    unfold normTable; field_simp
  have h1 : (f.u i + f.p l - f.g) * sv i ≤ inp.A_mod i l := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.1]) hs.le
  have h2 : inp.A_mod i l ≤ (f.u i + f.p l + f.g) * sv i := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.2]) hs.le
  unfold LayRec.dFit LayRec.α
  rw [hβ]
  unfold LayRec.sc
  constructor <;> nlinarith

/-- The value of the debit intervals of a fitted incidence in a measure `v`, when the deficit lies
in `(0, 4 w)`. -/
lemma LayRec.listVal_fittedW (hinp : ValidW j₀ V inp) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) (hpos : 0 < LayRec.dFit inp sv R i l)
    (hlt : LayRec.dFit inp sv R i l < 4 * R.wA i) (v : CakeValuation) :
    listVal v (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (LayRec.α inp sv R i))
        (slotQuot (R.wA i) (LayRec.β inp sv R l))) =
      (((slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) : ℤ) :
        ℝ)) * v.val W.toSet + v.val (R.Pr i).toSet - v.val (R.Ps l).toSet := by
  have hw := LayRec.wA_pos hR hW i
  have hc := cls_titleRow_of_fittedW hinp h
  obtain ⟨h0, -⟩ := slotQuot_sub_bounds hw hpos hlt
  refine listVal_wsp v (hR.Pr_pre i) (hR.Ps_pre l) (by omega) fun hle => ?_
  have heq : slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) = 0 := by
    omega
  have hgt := slotRem_gt_of_slotQuot_sub_eq_zero hpos heq
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  have hvs : (V (inp.reader i)).val (R.Ps l).toSet < (V (inp.reader i)).val (R.Pr i).toSet := by
    rw [hR.Pr_val i, ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
    exact hgt
  exact (hR.Ps_pre l).rightEnd_le_of_val_lt _ (hR.Pr_pre i) hvs

/-- In the true reader of the row, the pieces of a fitted incidence are worth `α_i - β_l`. -/
lemma LayRec.listVal_fitted_selfW (hinp : ValidW j₀ V inp) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) (hpos : 0 < LayRec.dFit inp sv R i l)
    (hlt : LayRec.dFit inp sv R i l < 4 * R.wA i) :
    listVal (V (inp.reader i)) (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (LayRec.α inp sv R i))
        (slotQuot (R.wA i) (LayRec.β inp sv R l))) = LayRec.dFit inp sv R i l := by
  have hc := cls_titleRow_of_fittedW hinp h
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  rw [LayRec.listVal_fittedW hinp hR hW h hpos hlt, ← hR.wA_eq, hR.Pr_val i,
    ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
  have := modeledDeficitVal_exact (R.wA i) (LayRec.α inp sv R i) (LayRec.β inp sv R l)
  unfold modeledDeficitVal at this
  unfold LayRec.dFit
  linarith

/-- **Parent table.** The call's score plus the debit intervals is at most the cap, and when the
entry is not clipped it is at least the cap minus the one-sided error `b`. -/
lemma LayRec.parent_tableW (hinp : ValidW j₀ V inp) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {b : ℝ}
    (hb1 : (fitC inp sv (inp.cls i)).b * sv i ≤ b) (hb2 : LayRec.mErr inp M R i ≤ b) (hb0 : 0 ≤ b)
    {l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) ≤
        LayRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) < 4 * (V (inp.reader i)).val W.toSet →
        LayRec.cap inp R i - b ≤
          LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l)) := by
  classical
  have hle := LayRec.sc_le_cap inp R hil
  have hw := LayRec.wA_pos hR hW i
  rw [← hR.wA_eq]
  unfold LayRec.debits
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h1 | h1
    · exact absurd hil h1
    · subst h1
      refine ⟨by simpa using hle, fun _ => ?_⟩
      simp only [listVal_nil, add_zero]
      unfold LayRec.mErr at hb2
      linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_boundsW hinp R hsv h2
    have := hb1
    refine ⟨by simpa using hle, fun _ => ?_⟩
    simp only [listVal_nil, add_zero]
    linarith
  · obtain ⟨-, hhi⟩ := LayRec.fitted_boundsW hinp R hsv h2
    rw [listVal_replicate, ← hR.wA_eq]
    refine ⟨by push_cast; linarith, fun hlt => ?_⟩
    push_cast at hlt; linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_boundsW hinp R hsv h2
    rw [LayRec.listVal_fitted_selfW hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
    have := hb1
    exact ⟨hhi, fun _ => by linarith⟩
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨hil, ?_, h2⟩
      intro hn; exact h1 (Or.inr hn)
    obtain ⟨-, -, hsum, -⟩ := LayRec.tEx_bounds inp R hil hw
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum]
    have hD : LayRec.sc inp R i l + LayRec.dEx inp R i l = LayRec.cap inp R i := by
      unfold LayRec.dEx; ring
    refine ⟨by linarith [min_le_left (LayRec.dEx inp R i l) (4 * R.wA i)], fun hlt => ?_⟩
    have : min (LayRec.dEx inp R i l) (4 * R.wA i) = LayRec.dEx inp R i l := by
      rcases le_total (LayRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith

end

section

open LeanCubic.UpperBound.OracleDenseFineNeutralPost

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseFinePrelim

open LeanCubic.UpperBound.OracleDenseFineNeutral

open LeanCubic.UpperBound.OracleDenseFineNeutralPay

open LeanCubic.UpperBound.OracleDenseFineNeutralPass

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le qS ref_mval)

open Set MeasureTheory

open scoped BigOperators

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim

open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ}

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}


/-- **The child's table of a posted record** is minus the child readers' value of its debit
intervals, when the child readers are constant on the call's classes. -/
theorem childA_crdW (hinp : ValidW j₀ V inp) {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {W : CakeSlot}
    {placedOf : Fin k → List CakeSlot} {crd : Fin k → Fin n} {R : LayRec k}
    (hR : LayRec.Valid inp V sv M W placedOf (fakeR V inp W R)) (hC : CrdOK V inp sv M W crd R)
    (hco : ∀ x y, inp.cls x = inp.cls y → crd x = crd y)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    LayRec.childA inp sv M R i l = -listVal (V (crd i)) (LayRec.debits inp sv M W R i l) := by
  classical
  unfold LayRec.childA LayRec.debits
  split_ifs with h1 h2 h3 h4
  · simp
  · simp
  · rw [listVal_replicate, hC.cW_eq]; push_cast; ring
  · have h3' : 0 < LayRec.dFit inp sv (fakeR V inp W R) i l := lt_of_not_ge h3
    have h4' : LayRec.dFit inp sv (fakeR V inp W R) i l < 4 * (fakeR V inp W R).wA i :=
      lt_of_not_ge h4
    have e : listVal (V (crd i)) (wsp W (R.Pr i) (R.Ps l)
        (slotQuot (R.wA i) (LayRec.α inp sv R i)) (slotQuot (R.wA i) (LayRec.β inp sv R l))) =
        (((slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) :
          ℤ) : ℝ)) * (V (crd i)).val W.toSet + (V (crd i)).val (R.Pr i).toSet -
          (V (crd i)).val (R.Ps l).toSet :=
      LayRec.listVal_fittedW hinp hR hW h2 h3' h4' (V (crd i))
    rw [e, hC.cW_eq, hC.cPr_eq, hC.cPs_eq, hco _ _ (cls_titleRow_of_fittedW hinp h2)]
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨?_, ?_, h2⟩
      · by_contra hn; exact h1 (Or.inl hn)
      · intro hn; exact h1 (Or.inr hn)
    rw [listVal_exactPieces, hC.cW_eq, hC.cPe_eq _ hex]

/-- **The parent table off the matched title**, with the fit error alone. -/
theorem parent_table_offW (hinp : ValidW j₀ V inp) {sv : Fin k → ℝ} {M : Fin k ≃ Fin k}
    {W : CakeSlot} {placedOf : Fin k → List CakeSlot} {R : LayRec k}
    (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i : Fin k} {b : ℝ}
    (hb1 : (fitC inp sv (inp.cls i)).b * sv i ≤ b) (hb0 : 0 ≤ b)
    {l : Fin k} (hil : (i, l) ∈ inp.G.edges) (hlM : l ≠ M i) :
    LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) ≤
        LayRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) <
          4 * (V (inp.reader i)).val W.toSet →
        LayRec.cap inp R i - b ≤
          LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l)) := by
  classical
  -- the matched-entry error only enters at the matched title
  have h := LayRec.parent_tableW (b := max b (LayRec.mErr inp M R i)) hinp hR hW hsv
    (hb1.trans (le_max_left _ _)) (le_max_right _ _) (hb0.trans (le_max_left _ _)) hil
  refine ⟨h.1, fun hlt => ?_⟩
  have hle := LayRec.sc_le_cap inp R hil
  have hw := LayRec.wA_pos hR hW i
  rw [← hR.wA_eq] at hlt
  unfold LayRec.debits at hlt ⊢
  split_ifs at hlt ⊢ with h1 h2 h3 h4
  · rcases h1 with h1 | h1
    · exact absurd hil h1
    · exact absurd h1 hlM
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_boundsW hinp R hsv h2
    simp only [listVal_nil, add_zero]
    linarith
  · rw [listVal_replicate, hR.wA_eq] at hlt; push_cast at hlt; linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_boundsW hinp R hsv h2
    rw [LayRec.listVal_fitted_selfW hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
    linarith
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨hil, ?_, h2⟩
      intro hn; exact h1 (Or.inr hn)
    obtain ⟨-, -, hsum, -⟩ := LayRec.tEx_bounds inp R hil hw
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum] at hlt ⊢
    have hD : LayRec.sc inp R i l + LayRec.dEx inp R i l = LayRec.cap inp R i := by
      unfold LayRec.dEx; ring
    have : min (LayRec.dEx inp R i l) (4 * R.wA i) = LayRec.dEx inp R i l := by
      rcases le_total (LayRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith

end

section

open LeanCubic.UpperBound.OracleDenseFineNeutralPost

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseFinePrelim

open LeanCubic.UpperBound.OracleDenseFineNeutral

open LeanCubic.UpperBound.OracleDenseFineNeutralPay

open LeanCubic.UpperBound.OracleDenseFineNeutralPass

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le qS ref_mval)

open Set MeasureTheory

open scoped BigOperators

open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim

open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid
  entryAccount plainSlot)

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_succ_le ypow_le_one prefix_val)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground} {Rp : Fin 2 → LayRec k}
  {rd : Fin 2 → Fin k → ℝ × ℝ × ℝ}


/-- **The posted child table** is minus the child readers' value of the posted debits. -/
lemma pChildA_eqW (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : ValidW j₀ V (postInp inp hk r pk))
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i)) (a : Fin 2)
    (i l : Fin k) :
    pChildA inp hk r pk Rp rd a i l =
      -listVal (V (crdR r a i)) (pDebits inp hk r pk Rp rd a i l) := by
  classical
  have hW : ∀ i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
    fun i => wSl_pos hinp hr a i
  unfold pChildA pDebits
  split_ifs
  · simp
  · rw [OracleDenseSmallEPay.listVal_single, (hrd a i).2.2.2.1]
  · have hco : ∀ x y, (postInp inp hk r pk).cls x = (postInp inp hk r pk).cls y →
        crdR r a x = crdR r a y := fun x y h => crdR_cls hr a h
    exact childA_crdW hP (hR a).1 (hR a).2 hco hW i l

/-- The posted child table is at most `0` on the edges. -/
lemma pChildA_leW (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : ValidW j₀ V (postInp inp hk r pk))
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i)) (a : Fin 2)
    (i l : Fin k) : pChildA inp hk r pk Rp rd a i l ≤ 0 := by
  rw [pChildA_eqW hk hinp hr hP hR hrd a i l]
  have := OracleDenseSmallEPay.listVal_nonneg' (V (crdR r a i)) (pDebits inp hk r pk Rp rd a i l)
  linarith

/-- **The posted children are valid**, with the entrance matching of the preliminary stage. -/
theorem pChild_validW (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hP : ValidW j₀ V (postInp inp hk r pk))
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) (a : Fin 2) :
    ((pState inp hk r pk Rp rd).layout a).child.Valid j₀ V := by
  classical
  have hcv := hr.v2.st_valid.child_valid a
  have hG : (r.v2.st.layout a).child.G = inp.G := (hr.v2.st_valid.child_frame a).2.2.2
  have hM : (r.v2.st.layout a).child.M₀ = r.v2.full.M := hzM a
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol N_prec
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  have hcW : ∀ i, (rd a i).2.2 = (V (crdR r a i)).val (wSl r a).toSet := fun i => (hrd a i).2.2.2.2
  have hcW0 : ∀ i, 0 ≤ (rd a i).2.2 := fun i => by rw [hcW i]; exact (V _).val_nonneg _
  have hle := pChildA_leW hk hinp hr hP hR hrd a
  refine
    { hcv with
      c0_nonneg := fun i => ?_
      c0_deficit := fun i b hb => ?_
      entrance_shortfall := fun i => ?_ }
  · show 0 ≤ 5 * (rd a i).2.2
    linarith [hcW0 i]
  · show pChildA inp hk r pk Rp rd a i ((r.v2.st.layout a).child.M₀ i) -
        pChildA inp hk r pk Rp rd a i b ≤ 5 * (rd a i).2.2
    have h1 := hle i ((r.v2.st.layout a).child.M₀ i)
    rw [pChildA_eqW hk hinp hr hP hR hrd a i b]
    have hf := pDebits_facts (rd := rd) hk hinp hr hR a i b
    have h2 := listVal_le_length_mul (V (crdR r a i)) _ hf.2
    rw [← hcW i] at h2
    have h3 : ((pDebits inp hk r pk Rp rd a i b).length : ℝ) ≤ 5 := by exact_mod_cast hf.1
    have h4 := hcW0 i
    nlinarith
  · show ((r.v2.st.layout a).child.G).rowShortfall (pChildA inp hk r pk Rp rd a)
        ((r.v2.st.layout a).child.M₀) i ≤
          tau_0_tol TK.T_trial k * (V (crdR r a i)).val (wSl r a).toSet
    rw [hG, hM, BipOpenGraph.rowShortfall_eq_openRowMax_sub _ _
      (OracleDenseSmallEPay.full_M_edge hr.v2 i)]
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.v2.full.M i, inp.G.mem_neighbors.mpr (OracleDenseSmallEPay.full_M_edge hr.v2 i)⟩
    have hmax : inp.G.openRowMax (pChildA inp hk r pk Rp rd a) i ≤ 0 :=
      BipOpenGraph.openRowMax_le_of_forall hne fun l _ => hle i l
    have hM' : -pChildA inp hk r pk Rp rd a i (r.v2.full.M i) ≤ (rd a i).2.1 := by
      unfold pChildA
      split_ifs with h1 h2
      · rw [neg_zero]; rw [(hrd a i).2.2.2.1]; exact (V _).val_nonneg _
      · linarith
      · exact absurd rfl h2
    have h5 := hsmall a i
    have h6 : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 ≤ tau_0_tol TK.T_trial k * (rd a i).2.2 := by
      have := mul_nonneg hτ (hcW0 i); linarith
    rw [← hcW i]
    linarith

/-- **The posted state and extension are valid.** -/
theorem pState_validW (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r) (hpk : PkCut.Valid V inp r pk)
    (hF : FacesOK r) (hP : ValidW j₀ V (postInp inp hk r pk))
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M)
    (hR : RecsOK inp V hk r pk Rp) (hrd : ∀ a i, PReadOK inp V hk r pk Rp a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) :
    (pState inp hk r pk Rp rd).Valid j₀ V inp ∧
      DenseAuditExtValid j₀ V (postInp inp hk r pk) (pState inp hk r pk Rp rd)
        (pExt inp hk r pk Rp rd) := by
  classical
  have hst := hr.v2.st_valid
  have hext := hr.v2.ext_valid
  have hfit0 : ∀ i, 0 ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
    fun i => mul_nonneg (OptimalPrivateFit.b_nonneg _)
      (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
  have hW : ∀ a i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
    fun a i => wSl_pos hinp hr a i
  constructor
  · exact
      { dense_level := hst.dense_level
        child_j := hst.child_j
        child_frame := hst.child_frame
        child_valid := pChild_validW hk hinp hr hP hzM hR hrd hsmall
        child_reps := hst.child_reps
        cover := hst.cover
        slots_disjoint := hst.slots_disjoint
        other_whole := hst.other_whole
        shell_placed := hst.shell_placed
        anchor_whole := hst.anchor_whole
        bErr_nonneg := hfit0
        reserve_le_c0 := hst.reserve_le_c0 }
  · -- the facts of the debits
    have hple : ∀ a i l, (i, l) ∈ inp.G.edges →
        LayRec.sc (postInp inp hk r pk) (Rp a) i l ≤
          LayRec.cap (postInp inp hk r pk) (Rp a) i -
            listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) := by
      intro a i l hl
      have hle := LayRec.sc_le_cap (postInp inp hk r pk) (Rp a) hl
      unfold pDebits
      split_ifs with h1 h2
      · simp only [OracleDenseStockPrelim.listVal_nil, sub_zero]; exact hle
      · subst h2
        rw [OracleDenseSmallEPay.listVal_single]
        have := ppe_val hinp hr hk hsite hreg hpk hF hR (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold pMT LayRec.mErr; linarith
      · have hb1 : (fitC (postInp inp hk r pk) r.v2.full.sv ((postInp inp hk r pk).cls i)).b *
            r.v2.full.sv i ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
          mul_le_mul_of_nonneg_right (fitP_b_le hinp hr hk hsite hreg hpk (inp.cls i))
            (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
        have := (parent_table_offW hP (hR a).1 (hW a) hr.v2.sv_eq hb1 (hfit0 i) hl h2).1
        simp only [debits_fakeR, cap_fakeR, sc_fakeR, postInp_reader] at this
        linarith
    have hpge : ∀ a i l, (i, l) ∈ inp.G.edges →
        listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) <
          4 * inp.mval V i (wSl r a).toSet →
        LayRec.cap (postInp inp hk r pk) (Rp a) i -
            listVal (V (inp.reader i)) (pDebits inp hk r pk Rp rd a i l) -
            (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i ≤
          LayRec.sc (postInp inp hk r pk) (Rp a) i l := by
      intro a i l hl hlt
      have hb := hfit0 i
      unfold pDebits at hlt ⊢
      split_ifs with h1 h2 <;> split_ifs at hlt
      · subst h1
        simp only [OracleDenseStockPrelim.listVal_nil, sub_zero]
        have := (pLMax_spec (pk := pk) (Rp := Rp) hr hk a i).2
        linarith
      · subst h2
        rw [OracleDenseSmallEPay.listVal_single]
        have := ppe_val hinp hr hk hsite hreg hpk hF hR (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold pMT LayRec.mErr; linarith
      · have hb1 : (fitC (postInp inp hk r pk) r.v2.full.sv ((postInp inp hk r pk).cls i)).b *
            r.v2.full.sv i ≤ (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i :=
          mul_le_mul_of_nonneg_right (fitP_b_le hinp hr hk hsite hreg hpk (inp.cls i))
            (by rw [hr.v2.sv_eq i]; exact (hinp.mval_pos i).le)
        have := (parent_table_offW hP (hR a).1 (hW a) hr.v2.sv_eq hb1 (hfit0 i) hl h2).2
        simp only [debits_fakeR, cap_fakeR, sc_fakeR, postInp_reader] at this
        unfold EnclosedLevelInput.mval at hlt
        linarith [this hlt]
    have hble : ∀ i, r.v2.ext.K_tax *
        ((fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i) ≤
        F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := by
      intro i
      have hKt : r.v2.ext.K_tax = OracleDenseF1Transfer.KtaxF k := hr.v2.ext_stock.2.2.2.2
      have hfit := hr.v2.fit (inp.cls i)
      have hδ : OracleDensePrelimV2.δcapV k =
          OracleDenseAuditF5.Fm k * ypow k 1245 / (400 * k) := by
        unfold OracleDensePrelimV2.δcapV
        rw [← OracleDensePrelimV2.AF5_Fm_eq, ← OracleDensePrelimV2.ypow_eq_yp]
      rw [hδ] at hfit
      have hsv : r.v2.full.sv i = inp.mval V i inp.W_slot.toSet := hr.v2.sv_eq i
      have hFs : F_slot k = OracleDenseAuditF5.Fm k := by
        rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
      rw [hKt, hsv, hFs]
      have hw := (hinp.mval_pos i).le
      have hK : OracleDenseF1Transfer.KtaxF k * ypow k 1245 = 1 := by
        unfold OracleDenseF1Transfer.KtaxF; exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'
      have hKpos : 0 ≤ OracleDenseF1Transfer.KtaxF k := le_trans zero_le_one (KtaxF_ge_one hk)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hF0 := (OracleDenseAuditF5.Fm_pos hk).le
      calc OracleDenseF1Transfer.KtaxF k * ((fitC inp r.v2.full.sv (inp.cls i)).b *
            inp.mval V i inp.W_slot.toSet)
          ≤ OracleDenseF1Transfer.KtaxF k * (OracleDenseAuditF5.Fm k * ypow k 1245 / (400 * k) *
              inp.mval V i inp.W_slot.toSet) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfit hw) hKpos
        _ = (OracleDenseF1Transfer.KtaxF k * ypow k 1245) * (OracleDenseAuditF5.Fm k / (400 * k)) *
              inp.mval V i inp.W_slot.toSet := by ring
        _ = OracleDenseAuditF5.Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet := by
            rw [hK, one_mul]
        _ ≤ OracleDenseAuditF5.Fm k / (200 * k) * inp.mval V i inp.W_slot.toSet := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            exact div_le_div_of_nonneg_left hF0 (by positivity) (by linarith)
    have hzE : ∀ a, ∀ e ∈ (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
        (pExt inp hk r pk Rp rd) a).E, e.refund = fun _ => 0 := by
      intro a e he
      simp only [entryAccount, List.mem_map] at he
      obtain ⟨S, -, rfl⟩ := he
      rfl
    have hEV : ∀ a i, inp.mval V i (wSl r a).toSet ≤
        (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
          (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i := by
      intro a i
      have hpw := (hst.cover a).rest_pw
      have hid : (TK.WeightedSlot.slot ∘ (plainSlot (k := k)) : CakeSlot → CakeSlot) = id := rfl
      rw [OracleDensePrelimFull.effVal_eq_of_zero (hzE a) (by
        simp only [entryAccount, List.map_map, hid, List.map_id]
        exact hpw)]
      refine (V _).val_mono ?_
      intro z hz
      show z ∈ TK.slotListSet (((((pState inp hk r pk Rp rd).layout a).child.W_slot ::
        ((pState inp hk r pk Rp rd).layout a).reserve).map plainSlot).map TK.WeightedSlot.slot)
      rw [List.map_map, hid, List.map_id, TK.slotListSet_cons]
      exact Or.inl hz
    have hshort : ∀ a i, inp.G.rowShortfall ((entryAccount (postInp inp hk r pk)
        (pState inp hk r pk Rp rd) (pExt inp hk r pk Rp rd) a).effScore V (postInp inp hk r pk))
        r.v2.full.M i ≤ a_tol TK.A_trial k inp.j / k / 4 * (entryAccount (postInp inp hk r pk)
          (pState inp hk r pk Rp rd) (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i := by
      intro a i
      rw [OracleDensePrelimFull.effScore_of_zero (hzE a)]
      refine (pEntry_short hinp hr hk hsite hreg hpk hF hR a i).trans ?_
      have hX := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      have h0 : 0 ≤ a_tol TK.A_trial k inp.j / k / 4 := by
        have : 0 ≤ (N_prec k)⁻¹ ^ 22 := by unfold N_prec; positivity
        linarith
      exact mul_le_mul_of_nonneg_left (hEV a i) h0
    exact
      { entry_account := fun a =>
          { cover := (hext.entry_account a).cover
            refund_nonneg := (hext.entry_account a).refund_nonneg
            residual_floor := (hext.entry_account a).residual_floor
            stat_mem := (hext.entry_account a).stat_mem
            refund_titles := (hext.entry_account a).refund_titles
            G_div_sub := fun e he => he
            matching := by
              have h := (hext.entry_account a).matching
              have e : (entryAccount inp r.v2.st r.v2.ext a).M_acct = r.v2.full.M :=
                hr.v2.entry_matching a
              rw [e] at h
              exact h
            guarded := fun i b hb hb' => absurd hb hb'
            shortfall := fun i => by
              have h := hshort a i
              have hev := le_trans ((V (inp.reader i)).val_nonneg _) (hEV a i)
              have hX := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
              have h0 : 0 ≤ (N_prec k)⁻¹ ^ 22 := by unfold N_prec; positivity
              have hA : 0 ≤ a_tol TK.A_trial k inp.j / k := le_trans h0 hX
              refine h.trans ?_
              generalize (entryAccount (postInp inp hk r pk) (pState inp hk r pk Rp rd)
                (pExt inp hk r pk Rp rd) a).effVal V (postInp inp hk r pk) i = x at hev ⊢
              show a_tol TK.A_trial k inp.j / k / 4 * x ≤ a_tol TK.A_trial k inp.j / k * x
              nlinarith }
        entry_shortfall := fun a i => hshort a i
        debits_len := fun a i l => (pDebits_facts hk hinp hr hR a i l).1
        debits_sub := fun a i l => (pDebits_facts hk hinp hr hR a i l).2
        child_table := fun a i l _ => pChildA_eqW hk hinp hr hP hR hrd a i l
        parent_table_le := fun a i l hl => hple a i l hl
        parent_table_ge := fun a i l hl hlt => hpge a i l hl hlt
        K_tax_ge_one := hext.K_tax_ge_one
        bErr_le := hble
        placedVal_eq := fun a i l hl => by
          have hPV : (Rp a).PV (rep inp i) l =
              listVal (V (inp.reader (rep inp i))) ((r.v2.st.layout a).placed l) :=
            (hR a).1.PV_eq l (rep inp i) (rep_mem_readerReps inp hl)
          rw [reader_rep hinp i] at hPV
          show (Rp a).PV (rep inp i) l = inp.mval V i (TK.slotListSet ((r.v2.st.layout a).placed l))
          rw [hPV]
          unfold EnclosedLevelInput.mval
          rw [OracleDenseAuditG3.val_slotListSet_of_pw _ ((hst.cover a).grants_pw l)]
          rfl
        slot_share := hext.slot_share
        shell_le_cap := hext.shell_le_cap
        anchor_placed := hext.anchor_placed
        anchor_value := hext.anchor_value
        faces_sub := hext.faces_sub
        packets_sub := hext.packets_sub
        calib_sub := hext.calib_sub }

end

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The strict packet stage at `N^{-900}` and the hand-off of a missed packet

The restoration of Part 3 must transfer the untaken packets to a single piece of `pk.rem`, so it
needs every packet to be valued `y_s c_i` up to a tolerance far below the strict tolerance `κ_S`
of `OracleDenseFineNeutralPay`. We test every packet at `κ₉ = N^{-900}` (`StrictPass900`). A
packet that misses `κ₉` still separates its row from the reference buyer at the calibrated exit
of the miss hand-off, since that exit loses only `2 N^{-912}` to the held chart
(`κ900_ge`). So the complete hand-off of `OracleDenseFinePayExits` runs unchanged
(`runMissHandOffComplete_spec900`). -/

section Strict900

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def ypow_add' ypow_anti
  ypow_le_one ypow_one_le)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseFineNeutralStep (PktShape NShape)

variable {n K k : ℕ}

/-- Row `x.1` misvalues the packet of pair `x.2` at the tolerance `N^{-900}`. -/
def StrictBad900 (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (x : Fin k × Fin r.v2.lay.S.numForeground) : Prop :=
  ypow k 900 * cR r x.1 < |pk.vals x.1 x.2 - yR r x.2 * cR r x.1|

/-- **Every packet passes the test at `N^{-900}`.** -/
def StrictPass900 (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) : Prop :=
  ∀ i s, |pk.vals i s - yR r s * cR r i| ≤ ypow k 900 * cR r i

/-- **A packet that row `i` misvalues at `N^{-900}`.** -/
structure PkMiss900 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) (i : Fin k)
    (s : Fin r.v2.lay.S.numForeground) : Prop where
  cut : PkCut.Valid V inp r pk
  bad : ypow k 900 * cR r i < |pk.vals i s - yR r s * cR r i|

open Classical in
/-- The strict test at `N^{-900}` on the readings of the packet cut. -/
noncomputable def strictPost900 : NeutralOutcome n K k → PayOutcome n K k
  | .done out => .done out
  | .packets r pk =>
      if h : ∃ x, StrictBad900 r pk x then .miss r pk h.choose.1 h.choose.2 else .packets r pk
  | .whole r f => .miss r f.pk f.i f.s
  | .other r => .other r

/-- **The packet stage at `N^{-900}`**: the packet cut, read in every row, and the test at
`N^{-900}`. -/
noncomputable def stepPackets900 (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (PayOutcome n K k) :=
  (runPackets inp r).map strictPost900

/-- **What the packet stage at `N^{-900}` guarantees.** -/
def PayValid900 (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    PayOutcome n K k → Prop
  | .done out => AuditPost C_w V inp blk out
  | .packets r pk => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      pk.Valid V inp r ∧ StrictPass900 r pk
  | .miss r pk i s => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      PkMiss900 V inp r pk i s
  | .other r => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ ¬ RegimeR inp r

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `N^{-900} ≤ κ_S`. -/
lemma ypow900_le_κS (hk : 1 ≤ k) : ypow k 900 ≤ κS k := by
  have hq : OracleDenseC2Prelim.qS k = ypow k 498 := by
    unfold OracleDenseC2Prelim.qS; rw [OracleDenseC2Prelim.yp_def, ypow_def]
  have e : ypow k 900 = ypow k 498 * ypow k 2 * ypow k 400 := by
    rw [← ypow_add' k (rfl : 498 + 2 = 500), ← ypow_add' k (rfl : 500 + 400 = 900)]
  have hz : (k : ℝ) ^ 2 * ypow k 2 = 1 / 1000000 := by
    rw [← ypow_def, ← mul_pow, OracleDenseAuditF5.k_mul_y hk]; norm_num
  have hw : ypow k 400 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY := ypow_pos hk 498
  have hz0 := ypow_pos hk 2
  have hw0 := (ypow_pos hk 400).le
  unfold κS αN
  rw [hq, e]
  generalize ypow k 498 = Y at hY ⊢
  generalize ypow k 2 = z at hz hz0 ⊢
  generalize ypow k 400 = w at hw hw0 ⊢
  rw [div_div, le_div_iff₀ (by positivity)]
  have hkk : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hzk : ((k : ℝ) + 1) ^ 2 * z ≤ 4 / 1000000 := by nlinarith
  have e2 : Y * z * w * (30 * ((k : ℝ) + 1) * (100 * ((k : ℝ) + 1))) =
      3000 * Y * w * (((k : ℝ) + 1) ^ 2 * z) := by ring
  rw [e2]
  have h1 : 3000 * Y * w * (((k : ℝ) + 1) ^ 2 * z) ≤ 3000 * Y * w * (4 / 1000000) :=
    mul_le_mul_of_nonneg_left hzk (by positivity)
  have h2 : 3000 * Y * w * (4 / 1000000) ≤ Y := by nlinarith
  linarith

lemma strictPost900_valid {C_w : ℝ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hinp : inp.Valid j₀ V) {o : NeutralOutcome n K k} (ho : o.Valid C_w j₀ V inp blk) :
    PayValid900 C_w j₀ V inp blk (strictPost900 o) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  cases o with
  | done out => exact ho
  | packets r pk =>
      obtain ⟨hr, hsite, hreg, hpk⟩ := ho
      simp only [strictPost900]
      split_ifs with h
      · exact ⟨hr, hsite, hreg, ⟨hpk.toValid, h.choose_spec⟩⟩
      · push Not at h
        exact ⟨hr, hsite, hreg, hpk, fun i s => not_lt.mp (h (i, s))⟩
  | whole r f =>
      obtain ⟨hr, hsite, hreg, hf⟩ := ho
      refine ⟨hr, hsite, hreg, ⟨hf.cut, ?_⟩⟩
      have hc : 0 ≤ cR r f.i := by rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _
      have h1 := mul_le_mul_of_nonneg_right ((ypow900_le_κS hk).trans (κS_le_κN hk)) hc
      exact lt_of_le_of_lt h1 hf.bad
  | other r => exact ho

lemma leaves_stepPackets900 (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    OracleDenseNarrowPay.Leaves (PktShape r) (stepPackets900 inp r) := by
  classical
  unfold stepPackets900 runPackets
  refine OracleDenseNarrowPay.Leaves.map (P := NShape r)
    ((OracleDenseNarrowPay.Leaves.triv _).bind fun pcs _ =>
    (OracleDenseNarrowPay.Leaves.triv _).map fun vals _ => ?_) fun o ho => ?_
  · split_ifs
    · trivial
    · rfl
    · rfl
  · cases o with
    | done out => trivial
    | packets r' pk =>
        simp only [strictPost900]
        split_ifs
        · exact ho
        · exact ho
    | whole r' f => exact ho
    | other r' => exact ho.elim

/-- **The packet stage at `N^{-900}` fits `1/64` of the level budget**, and every outcome keeps
its guarantee and its shape. -/
theorem stepPackets900_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      PayValid900 C_w j₀ V inp blk o ∧ PktShape r o) (stepPackets900 inp r) := by
  have hcost := pk_cost_le hCw hinp hdense hr hreg.1
  have hs : SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      PayValid900 C_w j₀ V inp blk o) (stepPackets900 inp r) := by
    unfold stepPackets900
    refine (runPackets_spec (C_w := C_w) hinp hr hsite hreg blk).map
      fun o q ⟨hq, hv⟩ => ⟨?_, strictPost900_valid hinp hv⟩
    have : (q : ℝ) ≤ ((r.v2.lay.S.numForeground + k * r.v2.lay.S.numForeground : ℕ) : ℝ) := by
      exact_mod_cast hq
    linarith
  exact (OracleDenseFinePrelim.specDep_and_leaves hs (leaves_stepPackets900 inp r)).mono
    fun o q ⟨⟨hq, hv⟩, hsh⟩ => ⟨hq, hv, hsh⟩

/-- **Passing at `N^{-900}` passes the strict test.** -/
lemma strictPass_of_900 (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) {pk : Packets k r.v2.lay.S.numForeground}
    (h : StrictPass900 r pk) : StrictPass r pk := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  intro i s
  have hc : 0 ≤ cR r i := by rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _
  exact (h i s).trans (mul_le_mul_of_nonneg_right (ypow900_le_κS hk) hc)

end Strict900

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open Set MeasureTheory
open scoped BigOperators

/-! ### The miss hand-off at `N^{-900}` -/

section Miss900Arith

variable {n K k : ℕ}

/-- `10 (g_gap + 2 N^{-912}) ≤ N^{-900}`. -/
lemma κ900_ge (hk : 1 ≤ k) : 10 * (gGap k + 2 * ypow k 912) ≤ ypow k 900 := by
  have hg : gGap k ≤ ypow k 912 := by unfold gGap; exact ypow_anti hk (by norm_num)
  have h1 : ypow k 912 ≤ ypow k 911 / 1000 := ypow_succ_le hk 911
  have h2 : ypow k 911 ≤ ypow k 900 := ypow_anti hk (by norm_num)
  have h0 := (ypow_pos hk 912).le
  linarith

/-- **Lemma F.2 needs only half of `N^{-900}`.** -/
lemma gGap_le_of900 (hk : 1 ≤ k) {g : ℝ} (hg : ypow k 900 / 2 ≤ g) :
    gGap k ≤ ypow k 84 * g / 2 := by
  have e : ypow k 19000 = ypow k 84 * ypow k 900 * ypow k 18016 := by
    rw [← ypow_add' k (rfl : 84 + 900 = 984), ← ypow_add' k (rfl : 984 + 18016 = 19000)]
  have h1 := ypow_le_one hk 18016
  have h84 := ypow_pos hk 84
  have h900 := ypow_pos hk 900
  have hs : ypow k 18016 ≤ 1 / 4 := (ypow_anti hk (by norm_num)).trans
    ((ypow_one_le hk).trans (by norm_num))
  unfold gGap
  rw [e]
  have : ypow k 84 * ypow k 900 * ypow k 18016 ≤ ypow k 84 * ypow k 900 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : ypow k 84 * (ypow k 900 / 2) ≤ ypow k 84 * g := mul_le_mul_of_nonneg_left hg h84.le
  nlinarith

/-- A packet lies in the reserve. -/
lemma pk_sub_C0' {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {r : OracleDenseFinePrelim.FinePrelimReady n K k}
    {pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground}
    (hcut : OracleDenseFineNeutral.PkCut.Valid V inp r pk) (s : Fin r.v2.lay.S.numForeground) :
    (pk.I s).toSet ⊆ r.v2.lay.S.C0.toSet := by
  rw [← hcut.union]
  exact Set.subset_iUnion_of_subset s.castSucc (by simp [OracleDenseFineNeutral.pkSlots])

end Miss900Arith

section

open LeanCubic.UpperBound.OracleDenseFineNeutralPosted

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseHandOff

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge

open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)

open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)

open Set MeasureTheory

open scoped BigOperators

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (measAcct chartShare chart_pos measAcct_sem κS
  gGap_le_of)

variable {n K k : ℕ}

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}


/-- **At the calibrated exit, the measurement on the failed packet succeeds.** The account holds a
held chart `E` worth at most `N^{-996}` of the account, the reserve `C_0` and the anchor `R`. Some
row reads the anchor below a quarter of its account, the shares of the reserve and of the anchor
agree up to `g_gap`, and row `i` misses `y c_i` on a piece `I ⊆ C_0` by more than `κ_S c_i`, while
the reference buyer values `I` at `y c_ref`. Then the shares of `I` in rows `i` and `r_ref` are far
enough apart for Lemma F.2. -/
theorem not_measFails_of_cal900 (hk : 1 ≤ k) {acct : EnclosedAccount k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    {E : List (TK.WeightedSlot (Fin k))} {C R I : CakeSlot}
    (hE : acct.E.map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot ++ [C, R])
    (hheld : HeldOK K inp.j E)
    (hU : ∀ a, acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) E + inp.mval V a C.toSet +
      inp.mval V a R.toSet)
    (hsmall : ∀ a, TK.wslotEffVal (V (inp.reader a)) E ≤ ypow k 996 * acct.effVal V inp a)
    {u : Fin k} (hRu : inp.mval V u R.toSet < 1 / 4 * acct.effVal V inp u)
    (hshC : ∀ a b, |inp.mval V a C.toSet / acct.effVal V inp a -
      inp.mval V b C.toSet / acct.effVal V inp b| < gGap k)
    (hshR : ∀ a b, |inp.mval V a R.toSet / acct.effVal V inp a -
      inp.mval V b R.toSet / acct.effVal V inp b| < gGap k)
    (hIC : I.toSet ⊆ C.toSet) {i : Fin k} {y : ℝ}
    (hbad : ypow k 900 * inp.mval V i C.toSet < |inp.mval V i I.toSet - y * inp.mval V i C.toSet|)
    (href : inp.mval V inp.r_ref I.toSet = y * inp.mval V inp.r_ref C.toSet) :
    ¬ OracleDenseFineNeutralPosted.MeasFails V inp acct I i := by
  have hpwE : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have hpw := hacct.cover.rest_pw
    rw [hE] at hpw
    exact (List.pairwise_append.mp hpw).1
  have hres_hi : ∀ e ∈ E, TK.wslotResidual e ≤ 1 :=
    fun e he => OracleDenseProp334.residual_le_one (hheld.refund_nonneg e he)
  have hres_lo : ∀ e ∈ E, ypow k 84 ≤ TK.wslotResidual e := fun e he => by
    rw [← floor_eq]; exact hheld.residual_floor e he
  -- the facts of every row
  have hrow : ∀ a, 2 / 3 * acct.effVal V inp a ≤ inp.mval V a C.toSet ∧
      inp.mval V a C.toSet ≤ acct.effVal V inp a ∧
      acct.effVal V inp a ≤ inp.mval V a (TK.wslotSet acct.E) ∧
      inp.mval V a (TK.wslotSet acct.E) ≤ (1 + ypow k 912) * acct.effVal V inp a := by
    intro a
    have hUa := hpos a
    obtain ⟨hb1, hb2⟩ := TK.wslotEffVal_bounds (V (inp.reader a)) hpwE hres_lo hres_hi
    have hval := chart_val hacct hE a
    have hUeq := hU a
    have hsm := hsmall a
    set U := acct.effVal V inp a
    set c := inp.mval V a C.toSet
    set Rv := inp.mval V a R.toSet
    set h := TK.wslotEffVal (V (inp.reader a)) E
    set hv := inp.mval V a (TK.wslotSet E)
    have hhv : hv = (V (inp.reader a)).val (TK.wslotSet E) := rfl
    rw [← hhv] at hb1 hb2
    have hR0 : 0 ≤ Rv := (V _).val_nonneg _
    have hc0 : 0 ≤ c := (V _).val_nonneg _
    have h0 : 0 ≤ h := le_trans (mul_nonneg (ypow_pos hk 84).le ((V _).val_nonneg _)) hb1
    -- the anchor's share is below `1/4 + g_gap`
    have hRa : Rv < (1 / 4 + gGap k) * U := by
      have hsh := hshR a u
      have hUu := hpos u
      have h1 : inp.mval V u R.toSet / acct.effVal V inp u < 1 / 4 := by
        rw [div_lt_iff₀ hUu]; linarith
      have h2 : Rv / U < 1 / 4 + gGap k := by
        have := (abs_lt.mp hsh).2
        linarith
      rwa [div_lt_iff₀ hUa] at h2
    have hgs : gGap k ≤ 1 / 1000 := by
      unfold gGap; exact (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have he : ypow k 996 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hhU : h ≤ U / 1000 := by nlinarith
    -- the slots of the held chart are worth at most `N^{-912}` of the account
    have e996 : ypow k 996 = ypow k 84 * ypow k 912 := ypow_add' k (by norm_num)
    have hp84 := ypow_pos hk 84
    have hhv' : hv ≤ ypow k 912 * U := by
      have h1 : ypow k 84 * hv ≤ ypow k 84 * (ypow k 912 * U) := by
        calc ypow k 84 * hv ≤ h := hb1
          _ ≤ ypow k 996 * U := hsm
          _ = ypow k 84 * (ypow k 912 * U) := by rw [e996]; ring
      exact le_of_mul_le_mul_left h1 hp84
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · rw [hval]; linarith
    · rw [hval]; nlinarith
  -- the reference buyer's piece
  obtain ⟨hci, hciU, hUSi, hSUi⟩ := hrow i
  obtain ⟨hcr, hcrU, hUSr, hSUr⟩ := hrow inp.r_ref
  have hUi := hpos i
  have hUr := hpos inp.r_ref
  have hcr0 : 0 < inp.mval V inp.r_ref C.toSet := by linarith
  have hy0 : 0 ≤ y := by
    have h := (V (inp.reader inp.r_ref)).val_nonneg I.toSet
    change 0 ≤ inp.mval V inp.r_ref I.toSet at h
    rw [href] at h
    exact nonneg_of_mul_nonneg_left h hcr0
  have hy1 : y ≤ 1 := by
    have h := (V (inp.reader inp.r_ref)).val_mono hIC
    change inp.mval V inp.r_ref I.toSet ≤ inp.mval V inp.r_ref C.toSet at h
    rw [href] at h
    nlinarith
  have hε : ypow k 912 ≤ 1 / 100 :=
    (ypow_anti hk (by norm_num)).trans ((ypow_one_le hk).trans (by norm_num))
  have hgap := share_gap hUi hUr hUSi hSUi hUSr hSUr hci hciU hcr0.le hcrU (hshC i inp.r_ref) hbad
    href hy0 hy1 (ypow_pos hk 912).le hε (κ900_ge hk)
  -- Lemma F.2 needs `κ_S / 2`
  have hF2 := gGap_le_of900 hk
    (g := |chartShare V inp acct I i - chartShare V inp acct I inp.r_ref|) hgap
  unfold OracleDenseFineNeutralPosted.MeasFails
  exact not_lt.mpr hF2

end

section

open LeanCubic.UpperBound.OracleDenseFinePayExits

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseHandOff

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge

open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)

open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)

open Set MeasureTheory

open scoped BigOperators

open Classical

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid κS)

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)

open LeanCubic.UpperBound.OracleDenseFineNeutralPosted (missMeas MeasFails measExit_spec
  not_measFails_of_cal meas_cost three_len_le pk_sub_C0 ypow996_le)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

variable {rr : FinePrelimReady n K k}
  {pk : OracleDenseFineNeutral.Packets k rr.v2.lay.S.numForeground}
  {i : Fin k} {s : Fin rr.v2.lay.S.numForeground}


/-- **The measurement of the failed packet in an exit of the fine runner** has the guarantee of the
audit within `(4/64)` of the level budget, when its fallback has it within `(3/64)` after a failed
measurement. -/
theorem missMeas_specF900 (hCw : 768 ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk rr.v2 st ext steps recut) (hr : rr.Valid j₀ V inp)
    (hfine : rr.v2.lay.S.kind = .fine) (hmiss : PkMiss900 V inp rr pk i s)
    {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp rr.v2 st ext steps recut dem dst D)
    {fb : RWTree n (EnclosedLevelOutcome k)}
    (hfb : MeasFails V inp D.acct (pk.I s) i →
      SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) fb) :
    ExitOK C_w V inp blk (4 / 64) (missMeas inp rr pk i s D fb) := by
  have hinp := hh.inp_valid
  have hdense := hh.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  obtain ⟨hE, -, -⟩ := exit_shapeF hfine hF
  have hacct := hF.sem.2.1
  have hpos := hF.sem.2.2.1
  have hI : (pk.I s).toSet ⊆ TK.wslotSet D.acct.E := by
    unfold TK.wslotSet
    rw [hE, TK.slotListSet_append, TK.slotListSet_cons]
    exact (pk_sub_C0' hmiss.cut s).trans (Set.subset_union_of_subset_right Set.subset_union_left _)
  have hvref : inp.mval V inp.r_ref (pk.I s).toSet =
      OracleDenseFineNeutral.yR rr s * OracleDenseFineNeutral.cR rr inp.r_ref := by
    rw [OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s
  have hlen := three_len_le hdense (exit_lenF hfine hh.children.Elen hF)
  have hcost : 2 * (D.acct.E.length : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    have h1 := exit_lenF hfine hh.children.Elen hF
    have h2 := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
    have h3 : GlobalComplexity.stockM K inp.j ≤ k := hr.v2.P_m ▸ hr.v2.P_m_le.2
    have h4 : D.acct.E.length ≤ 6 * k := by omega
    have h5 : (D.acct.E.length : ℝ) ≤ 6 * k := by exact_mod_cast h4
    have hkA := k_le_A hinp
    have := OracleDenseFineNeutralPosted.twelveA_le hCw hinp
    nlinarith
  unfold missMeas
  refine (measExit_spec hk hacct hpos hI (hmiss.cut.vals i s).symm hvref
    (exit_fragF hh hF) hlen (by positivity) hfb).mono fun out q ⟨hq, hpost⟩ =>
      ⟨by linarith, hpost⟩

/-- **The callbacks of a failed packet test are valid** on any state with the same pieces: the
auxiliary exit never runs, and the calibrated exit's measurement always succeeds. -/
theorem missCbF_valid900 (hCw : 768 ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk rr.v2 st ext steps recut) (hr : rr.Valid j₀ V inp)
    (hreg : OracleDenseFineNeutral.RegimeR inp rr) (hmiss : PkMiss900 V inp rr pk i s) :
    FineCb.Valid C_w j₀ V inp blk rr.v2 st ext steps recut (missCbF inp rr pk i s) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfine : rr.v2.lay.S.kind = .fine := hreg.1
  have hfit : ∀ a, KtaxF k * (0 : ℝ) ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    rw [mul_zero]
    exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le) (by positivity)
  refine ⟨fun _ => le_rfl, hfit, fun _ => le_rfl, hfit, fun i' h => absurd h (lt_irrefl _), ?_, ?_⟩
  · intro res _ u D _ hfund hA
    exfalso
    have h1 := hfund.1
    have h2 : (0 : ℝ) = demF st res (missCbF inp rr pk i s) u := hA
    linarith
  · intro dem dst u D hF _ hRu
    refine missMeas_specF900 hCw hh hr hfine hmiss hF fun hf => ?_
    exfalso
    obtain ⟨hE, hU, hdE⟩ := exit_shapeF hfine hF
    have hDC := (hF.poolFacts hfine).C_eq
    have hoptC : optSet D.C = rr.v2.lay.S.C0.toSet := by
      rw [hDC]; simp [optSet, TK.slotListSet_singleton]
    have hcR : ∀ a, OracleDenseFineNeutral.cR rr a = inp.mval V a rr.v2.lay.S.C0.toSet :=
      fun a => OracleDenseFineNeutral.cR_eq hinp hr a
    have hheld : HeldOK K inp.j D.d.E := hF.hyp.held
    have hsem := hF.sem
    have hRu' : inp.mval V u D.R.toSet < 1 / 4 * D.acct.effVal V inp u := by
      rw [← hF.RV_eq u]; exact hRu
    refine not_measFails_of_cal900 hk hsem.2.1 hsem.2.2.1 hE hheld hU hF.smallE hRu' (fun a b => ?_)
      (fun a b => (hsem.2.2.2 a b).2.2) (pk_sub_C0' hmiss.cut s) (y := OracleDenseFineNeutral.yR rr s)
      ?_ ?_ hf
    · have := (hsem.2.2.2 a b).2.1
      rw [hoptC] at this
      exact this
    · have h := hmiss.bad
      rw [hcR i, hmiss.cut.vals i s] at h
      exact h
    · rw [← hcR, OracleDenseC2Prelim.ref_mval hinp]; exact hmiss.cut.ref_I s

end

section

open LeanCubic.UpperBound.OracleDenseFinePayExits

open LeanCubic.UpperBound

open LeanCubic.UpperBound.TrialToolkit

open LeanCubic.UpperBound.OracleDenseTypes

open LeanCubic.UpperBound.OracleDenseAuditF5

open LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound.OracleDenseG3Restore

open LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound.OracleDenseF1Complete

open LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound.OracleDenseHandOff

open LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound.OracleDenseF5ProbeBridge

open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)

open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)

open Set MeasureTheory

open scoped BigOperators

open Classical

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp ZeroMErrPost
  zeroMErrStage_spec)

open LeanCubic.UpperBound.OracleDenseFineNeutralPay (PkMiss.Valid PayOutcome runDenseFineNeutralPay
  runDenseFineNeutralPay_spec)

open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)

open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse stHandOff runDenseF1CoreS_spec
  frag2_intactS small_stages_le)

open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}


/-- **The complete hand-off of a failed packet test meets its guarantee**: within `(19/64)` of the
level budget, every outcome has the guarantee of the audit. Two facts that `PrelimV2Ready.Valid`
does not record enter as hypotheses: the zero-error refinement's `ZeroMErrHyp`, and that every
child reader is linked to its row (`hlink`, true by the construction of the children from the link
components). -/
theorem runMissHandOffComplete_spec900 (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hreg : OracleDenseFineNeutral.RegimeR inp r)
    {pk : OracleDenseFineNeutral.Packets k r.v2.lay.S.numForeground} {i : Fin k}
    {s : Fin r.v2.lay.S.numForeground} (hmiss : PkMiss900 V inp r pk i s)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch r.v2.st a i))
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (19 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runMissHandOffComplete rec blk inp r pk i s) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have h768 : (768 : ℝ) ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := one_le_A hinp
  unfold runMissHandOffComplete
  refine (SpecDep.of_spec (zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)).bind
    fun z m₀ ⟨hz0, hm₀⟩ => ?_
  have hm₀' : (m₀ : ℝ) ≤ 6 * k := by exact_mod_cast hm₀
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast; linarith
  have hZ := zOKF_of_post hr hz0
  have hloopI : ∀ a, LoopI K (st.layout a).child := fun a => by rw [hZ.child_eq a]; exact hcls a
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec hZ.st_valid
    (fun a => (hloopI a).1) (fun a => (hloopI a).2)).bind fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hZ.st_valid hZ.ext_valid hZ.same
    hZ.co 0 (fun _ => .pure (nilF inp)) hch).bind fun o m₂ ⟨hm₂, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hZ.st_valid hZ.same hZ.co hch a (ho a).1,
      fun a => (ho a).2.2, hZ.co, hBmax, hcontig⟩
  have hfh : FineHyp V inp r.v2 st := by
    refine ⟨hreg.1, fun i => Or.inr (hZ.fitB i), fun a i => ?_, ?_⟩
    · unfold rch
      rw [hZ.child_eq a]
      exact hlink a i
    · rcases hcharge with ⟨-, hpub⟩ | hsp
      · exact Or.inr (Or.inr hpub)
      · exact Or.inr (Or.inl hsp)
  refine (runProbeAndF5Fine_spec hCw hh hfh (missCbF_valid900 h768 hh hr hreg hmiss)).mono
    fun out m₃ ⟨hm₃, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ### The posting stage without the posted entrance -/

section PostStageW

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open OracleDenseC2Prelim OracleDenseStockPrelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def readSlotIn readSlotIn_spec)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)

variable {n K k : ℕ}

/-- **What the posting stage guarantees, without the posted entrance**: as
`OracleDenseFineNeutralPost.PostedExt.Valid`, with the weak validity of the posted input. -/
structure PostedExtW (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hk : 1 ≤ k) (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (extP : PostedExt n K k) : Prop where
  faces : FacesOK r
  inp_valid : ValidW j₀ V (postInp inp hk r pk)
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V (postInp inp hk r pk) st extP.ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ extP.ext.debits a i x₀ = []
  bErr_eq : ∀ i, st.bErr i = (fitC inp r.v2.full.sv (inp.cls i)).b * r.v2.full.sv i
  same : SamePhys r.v2 st
  coarse : Coarse inp st
  child_eq : ∀ a, (st.layout a).child =
    { (r.v2.st.layout a).child with
      A_mod := (st.layout a).child.A_mod
      c0_bound := (st.layout a).child.c0_bound }
  matching : ∀ a, (st.layout a).child.M₀ = r.v2.full.M

lemma PostedExtW.loopI {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {hk : 1 ≤ k} {r : FinePrelimReady n K k}
    {pk : Packets k r.v2.lay.S.numForeground} {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (h : PostedExtW j₀ V inp hk r pk st extP) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (a : Fin 2) : LoopI K (st.layout a).child := by
  rw [h.child_eq a]
  exact hcls a

/-- What the posting stage returns, without the posted entrance. -/
def PostStagePostW (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) :
    EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × PostedExt n K k) → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr (st, extP) => ∀ hk : 1 ≤ k, PostedExtW j₀ V inp hk r pk st extP

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- **The posting stage, without the posted entrance** (`postStageW_spec`). Within `1/64` of the
level budget for `C_w ≥ C_w_post`, `OracleDenseFineNeutralPost.postStage` returns a verified
discrepancy, or a posted state and extension with `PostedExtW`. The posted input needs only the
weak validity, which it has with no condition (`postInp_validW`). -/
theorem postStageW_spec {C_w : ℝ} (hCw : C_w_post ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r)
    (hzM : ∀ a, (r.v2.st.layout a).child.M₀ = r.v2.full.M) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      PostStagePostW C_w j₀ V inp blk r pk o) (postStage inp r pk) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hL0 : 0 ≤ levelWorkBudget C_w K inp.j :=
    levelWorkBudget_nonneg (le_trans (by unfold C_w_post; norm_num) hCw) K inp.j
  unfold postStage
  rw [dite_eq_left hk]
  split_ifs with hf
  · -- a failed face test
    refine .pure ⟨by simp only [CharP.cast_eq_zero]; linarith, ?_⟩
    have hsem := faceDisc_sem (C_w := C_w) hinp hr hf.choose_spec.choose_spec
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · unfold faceDisc
      split_ifs
      · exact OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
      · exact OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
    · unfold faceDisc at h
      split_ifs at h
  · have hF : FacesOK r := fun i s => by
      push Not at hf
      exact hf i s
    have hP := postInp_validW (r := r) (pk := pk) hinp hk
    have hW : ∀ a i, 0 < (V ((postInp inp hk r pk).reader i)).val (wSl r a).toSet :=
      fun a i => wSl_pos hinp hr a i
    have hRS := spec_runFin (V := V) 2
      (fun a R => LayRec.Valid (postInp inp hk r pk) V r.v2.full.sv r.v2.full.M (wSl r a)
          (r.v2.st.layout a).placed (fakeR V (postInp inp hk r pk) (wSl r a) R) ∧
        CrdOK V (postInp inp hk r pk) r.v2.full.sv r.v2.full.M (wSl r a) (crdR r a) R)
      (fun a => layoutBudget (postInp inp hk r pk) r.v2.full.sv r.v2.full.M
        (r.v2.st.layout a).placed)
      _ (fun a => postLayTree_spec V r.v2.full.sv r.v2.full.M (wSl r a)
        (r.v2.st.layout a).placed (crdR r a) (hW a))
    refine (SpecDep.of_spec hRS).bind fun Rp m₁ ⟨hR, hm₁⟩ => ?_
    refine (SpecDep.of_spec (pReads_spec hinp hr hk hsite hreg hpk.toValid hF hR)).map
      fun rd m₂ ⟨hrd, hm₂⟩ => ⟨?_, ?_⟩
    · have := post_cost_le (pk := pk) hCw hinp hdense hr hk (q := m₁ + m₂) (by omega)
      push_cast at this ⊢
      linarith
    · split_ifs with h
      · set a := h.choose
        set i := h.choose_spec.choose
        have hlt : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 :=
          h.choose_spec.choose_spec
        exact ⟨pDisc_sem hinp hr hk hsite hreg hpk.toValid hF hR (hrd a i) hlt,
          OracleDenseBlockPrelim.denseOutFrag2_discrepancy _ _ _ _ _ _ _ _,
          fun acct kind h => by cases h⟩
      · push Not at h
        intro hk'
        obtain ⟨hst, hext⟩ := pState_validW hk hinp hr hsite hreg hpk.toValid hF hP hzM hR hrd h
        refine ⟨hF, hP, hst, hext, fun a i => ⟨pLMax inp hk r pk Rp a i,
          (pLMax_spec (pk := pk) (Rp := Rp) hr hk a i).1, ?_⟩, fun i => rfl, ?_, ?_,
          fun a => rfl, fun a => hzM a⟩
        · show pDebits inp hk r pk Rp rd a i (pLMax inp hk r pk Rp a i) = []
          unfold pDebits; simp
        · refine ⟨fun a => rfl, fun a => rfl, fun a => rfl, fun a => rfl,
            fun a => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun i => ?_⟩
          have h1 := hext.bErr_le i
          have hKt : (pExt inp hk r pk Rp rd).K_tax = OracleDenseF1Transfer.KtaxF k :=
            hr.v2.ext_stock.2.2.2.2
          rw [hKt] at h1
          have h1 : OracleDenseF1Transfer.KtaxF k * (pState inp hk r pk Rp rd).bErr i ≤
              F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := h1
          have hFs : F_slot k = OracleDenseAuditF5.Fm k := by
            rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
          rw [hFs, ← hr.v2.sv_eq] at h1
          show _ ≤ _
          calc OracleDenseF1Transfer.KtaxF k * (pState inp hk r pk Rp rd).bErr i
              ≤ OracleDenseAuditF5.Fm k / (200 * k) * r.v2.full.sv i := h1
            _ = OracleDenseAuditF5.Fm k * r.v2.full.sv i / (200 * k) := by ring
        · intro a x y hxy
          exact hr.coarse a x y hxy

end PostStageW

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 3: The restoration on the awarded holdings at the bank exponent `610`

The restoration of a layout runs before the probe. When it returns nothing, the probe needs to know
that the kept outcome failed its checks on the posted table, but only where the held chart and the
reserve `remSlotsNb` meet the bank bound at `N^{-610}` (`Bank610`). There the reserve is worth at
most `N^{610}` times the held chart's effective value, so the untaken packets and the backs of the
awarded holdings cost the kept outcome far less than its tolerance. -/

section Restore610

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift RecutOK)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)

variable {n K k : ℕ}

variable (inp) in
/-- **The bank bound at `N^{-610}`** of the last step `t` of a layout: twice `N^{-610}` times the
held chart and the reserve `remSlotsNb` is at most the held chart's effective value, in every
row. -/
def Bank610 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (steps : List (ChildStep n K k)) (t : ChildStep n K k) : Prop :=
  ∀ i, 2 * ypow k 610 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
    listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ steps))) ≤
      TK.wslotEffVal (V (inp.reader i)) (lastHeld t)

/-- **What we ask of the restoration on the awarded holdings**: within `b` of the level budget, an
outcome with the guarantee of the audit, or nothing, and then the kept outcome of the layout fails
the checks of the restoration on the posted table wherever `Bank610` holds. -/
def Restore610Valid (b C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (R : PostRestore n K k) : Prop :=
  ∀ a steps recut, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps →
    RecutOK V st blk a steps recut → NoLift V inp steps →
    OracleDenseBlockPrelim.DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (OracleDenseF1Transfer.intactGrants st a recut) →
    (∀ t ∈ steps, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1)) →
    SpecDep V (fun o q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
      (o = none → KeepFailsX V (postInp inp hk r pk) st a steps recut
        (Bank610 V inp hk r pk steps)))
      (R.run a steps recut)

end Restore610

/-! ## Part 4: The audit and the probe on the posted layouts, without the posted entrance -/

section AuditProbeDefs

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_def HeldOK effScoreOf optSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld lastMatch lastTol BankOK)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants rch)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift KeepFails RecutOK ChildrenOK)
open LeanCubic.UpperBound.OracleDenseF5Probe (SignedRecutWit C_probe xiTol)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch)

variable {n K k : ℕ}

/-- **What the audit and the probe guarantee on the posted layouts**, with the restoration of
Part 3: the fields of `OracleDenseFineNeutralPost.PostedProbeData.Valid`, with the failed
restoration at `N^{-610}` (`keep610`) in place of its two bank bounds. -/
structure ProbeData610 (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (pd : PostedProbeData n K k) : Prop where
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (pd.recut a) ∧ NoLift V inp (steps a)
  last : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  cover : ∀ a, OracleDenseFineNeutralPass.C0CoverP C_w j₀ V inp blk r
    (layX inp a (pd.recut a) (OracleDenseFineNeutralPass.parkE inp (fun _ => []) (recHeld (steps a))))
  cover_nb : ∀ a, SlotCover inp.W_slot
    (awHoldNb inp hk r pk (layX inp a (pd.recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
    ((recHeld (steps a)).map TK.WeightedSlot.slot ++
      remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  D_nonneg : ∀ i, 0 ≤ pd.D_tr i
  D_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * pd.D_tr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < pd.D_tr i → ∃ w, pd.wit i = some w ∧ w.r_other = rch st w.lay i ∧
    inp.reader w.r_other ≠ inp.reader i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost r.v2 w.lay).toSet ∧
    Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    pd.D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  probe : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (pd.recut a) (fun _ => []) a' l +
      TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + pd.D_tr i
  awarded : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp
        (awHoldNb inp hk r pk (layX inp a (pd.recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
        (lastHeld t)) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + pd.D_tr i +
      2 * (k * eBack k) * listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  keep610 : ∀ a t, (steps a).getLast? = some t →
    (∀ i, 2 * ypow k 610 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + pd.D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

end AuditProbeDefs

section AuditProbeRun610

open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPass
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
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

/-- **A lifted discrepancy has the guarantee of the audit**, and a failed lift is a tiny tail, on a
state whose extension belongs to the posted input. -/
theorem liftP_postW (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (hP : ValidW j₀ V (postInp inp hk r pk))
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V (postInp inp hk r pk) st ext) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 3 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧ (o = none → NoLift V inp steps))
      (liftRecordDiscrepancy inp steps) := by
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hnone : RWTree.Spec V (fun o => o = none → NoLift V inp steps) (3 * k)
      (liftRecordDiscrepancy inp steps) := by
    by_cases h : NoLift V inp steps
    · refine (OracleDenseG3F5Bridge.liftRecordDiscrepancy_spec (C_w := C_w) hinp hst a
        hrec).mono_post ?_
      intro _ _ _
      exact h
    · unfold NoLift at h
      push Not at h
      obtain ⟨t, ht, D, i₁, i₂, hout, hnot⟩ := h
      rcases liftRecordDiscrepancy_or_tinyTailW hP (st_valid_postInp hk hst)
          hext a (layoutRecord_post hk hrec) ht hout with hs | htt
      · have hs' : RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) := hs
        exact hs'.mono_post fun o ho hnone => by rw [hnone] at ho; cases ho
      · exact absurd htt.2 (hnot htt.1)
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (OracleDenseNarrowPay.spec_and_leaves
    (OracleDenseG3F5Bridge.liftRecordDiscrepancy_spec hinp hst a hrec)
      (OracleDenseF1Complete.leaves_liftRecordDiscrepancy inp steps)) hnone)).mono
    fun o q ⟨⟨⟨hsem, hsh⟩, hnl⟩, hq⟩ => ⟨?_, fun out hout => ?_, hnl⟩
  · have : (q : ℝ) ≤ 3 * k := by exact_mod_cast hq
    linarith
  · obtain ⟨hg, hE⟩ := hsh out hout
    refine ⟨hsem out hout, OracleDenseF1Complete.outFrag2_of_nil K inp.j inp.G inp.reader blk hg,
      fun acct kind h => ?_⟩
    rw [hE acct kind h]
    exact le_trans (by norm_num) (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)

/-- **The guarantee of the probe's result on the posted layouts.** -/
theorem postedProbe_valid610 (hCw0 : 0 ≤ C_w) (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) (hk : 1 ≤ k) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hE : PostedExtW j₀ V inp hk r pk st extP) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (hok : ∀ a, RecutOK V st blk a (steps a) (recut a)) (hnl : ∀ a, NoLift V inp (steps a))
    {res : RecutProbeRes k}
    (hres : RecutValidX V (postInp inp hk r pk) st extP.ext (spareHost r.v2) steps recut
      (fun a => Bank610 V inp hk r pk (steps a)) res) :
    ProbeData610 C_w j₀ V inp blk hk r pk st steps ⟨recut, res.D_tr, res.wit⟩ := by
  classical
  have hP := hE.inp_valid
  have hstP := st_valid_postInp (r := r) (pk := pk) hk hE.st_valid
  have hres1 : ∀ a, (st.layout a).reserve.length ≤ 1 := fun a => hE.same.reserve_le hr.v2 a
  -- the last child's account on the recut grants, for each layout
  have hlast : ∀ a, ∃ t, (steps a).getLast? = some t ∧
      SlotCover inp.W_slot (intactGrants st a (recut a))
        ((lastHeld t).map TK.WeightedSlot.slot ++ (layReserve st a).toList) ∧
      HeldOK K inp.j (lastHeld t) ∧ inp.G.IsPerfectMatching (lastMatch t) := by
    intro a
    obtain ⟨s, rest, hsteps, -⟩ := (hch.record a).head
    obtain ⟨t, ht⟩ : ∃ t, (steps a).getLast? = some t := by
      rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      exact ⟨_, rfl⟩
    have h := last_child_factsW hCw0 hP hstP hE.ext_valid a (hres1 a)
      (layoutRecord_post hk (hch.record a)) ht ((hok a).1 t ht)
    exact ⟨t, ht, h⟩
  -- the covers of the awarded holdings
  have hcovs : ∀ a t, (steps a).getLast? = some t →
      SlotCover inp.W_slot (fun l => placedL r.v2.lay a l ++
        ((recut a) l ++ OracleDenseFineNeutralPass.parkE inp (fun _ => []) (lastHeld t) l))
        [r.v2.lay.S.C0] ∧
      OracleLastStep2.PiecesValid
        (inp.W_slot.toSet \
          (TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot) ∪ r.v2.lay.S.C0.toSet))
        (calBase r (layX inp a (recut a) (fun _ => [])))
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) ∧
      ((lastHeld t).map TK.WeightedSlot.slot).Pairwise (fun S T => Disjoint S.toSet T.toSet) ∧
      TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot) ⊆ inp.W_slot.toSet ∧
      Disjoint (TK.slotListSet ((lastHeld t).map TK.WeightedSlot.slot)) r.v2.lay.S.C0.toSet := by
    intro a t ht
    obtain ⟨t', ht', hcv, -, -⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    exact stopped_covers hr hreg hE.same a hcv
  have hawc : ∀ a t, (steps a).getLast? = some t →
      SlotCover inp.W_slot (awHoldNb inp hk r pk (layX inp a (recut a) (fun _ => []))
        (recMatch inp.M₀ (steps a)))
        ((lastHeld t).map TK.WeightedSlot.slot ++ remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a))) ∧
      ∃ O, OracleLastStep2.PiecesValid O (awBaseNb inp hk r pk (layX inp a (recut a) (fun _ => []))
        (recMatch inp.M₀ (steps a)))
        (fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]) := by
    intro a t ht
    obtain ⟨-, hX, hpw, hW, hH⟩ := hcovs a t ht
    exact ⟨awCoverNb hr hpk.toValid hk hpw hW hH hX _, _, awPiecesNb hr hpk.toValid hk hH hX _⟩
  refine
    { recut_ok := fun a => ⟨hok a, hnl a⟩
      last := fun a => by
        obtain ⟨t, ht, -, hH, hM⟩ := hlast a
        exact ⟨t, ht, hH, hM⟩
      cover := fun a => ?_
      cover_nb := fun a => ?_
      D_nonneg := hres.D_nonneg
      D_fit := hres.D_fit
      wit_spec := hres.wit_spec
      probe := fun a t ht i => ?_
      awarded := fun a t ht i => ?_
      keep610 := fun a t ht hb hpos hsm => ?_ }
  · -- the cover around `C_0` with the held chart at the depot
    obtain ⟨t, ht, -, -, -⟩ := hlast a
    have hcv := (hcovs a t ht).1
    refine ⟨⟨(st.layout a).child, OracleDenseFineRootTail.recutCtxS hE.st_valid hE.coarse hch a
      (hok a)⟩, ?_⟩
    rw [recHeld_of ht]
    exact hcv
  · obtain ⟨t, ht, -, -, -⟩ := hlast a
    rw [recHeld_of ht]
    exact (hawc a t ht).1
  · -- the posted shortfall
    have hb := hres.short_bound a t ht i
    have hpw : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ recut a l) := by
      obtain ⟨t', ht', hcv, -, -⟩ := hlast a
      exact fun l => hcv.grants_pw l
    have e : effScoreOf V (postInp inp hk r pk) (intactGrants st a (recut a)) (lastHeld t) =
        fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
          TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l := by
      funext a' l
      exact postInp_effScore hr hk hE.same a (recut a) hpw (lastHeld t) a' l
    rw [e] at hb
    exact hb
  · -- the awarded shortfall
    obtain ⟨t', ht', -, -, hM⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    have hMt : recMatch inp.M₀ (steps a) = lastMatch t := recMatch_of ht
    have hpost : inp.G.rowShortfall (fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
        TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
        (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
          st.bErr i + res.D_tr i := by
      have hb := hres.short_bound a t ht i
      have hpw : ∀ l, OracleLastStep2.SlotsDisjoint ((st.layout a).placed l ++ recut a l) := by
        obtain ⟨t'', ht'', hcv, -, -⟩ := hlast a
        exact fun l => hcv.grants_pw l
      have e : effScoreOf V (postInp inp hk r pk) (intactGrants st a (recut a)) (lastHeld t) =
          fun a' l => postT V inp hk r pk a (recut a) (fun _ => []) a' l +
            TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l := by
        funext a' l
        exact postInp_effScore hr hk hE.same a (recut a) hpw (lastHeld t) a' l
      rw [e] at hb
      exact hb
    obtain ⟨O, hPO⟩ := (hawc a t ht).2
    have hshort := awNb_short hinp hr hsite hreg hpk hk hPO
      (show inp.G.IsPerfectMatching (recMatch inp.M₀ (steps a)) by rw [hMt]; exact hM)
      (lastHeld t) i
    rw [hMt] at hshort ⊢
    have e2 : (layX inp a (recut a) (fun _ => [])).dst = a := rfl
    have e3 : (layX inp a (recut a) (fun _ => [])).recut = recut a := rfl
    have e4 : (layX inp a (recut a) (fun _ => [])).Xe = fun _ => [] := rfl
    rw [e2, e3, e4] at hshort
    show _ ≤ _
    linarith
  · -- the bank bound at `N^{-2000}` follows from the one at `N^{-610}`
    obtain ⟨t', ht', -, -, hM⟩ := hlast a
    rw [ht] at ht'
    cases ht'
    refine hres.no_sig_keepFails a t ht hb (fun i => ?_) hpos hsm
    have h := hb i
    have hlr : layReserve st a = some r.v2.lay.S.C0 := by
      rw [hE.same.layRes a]; exact OracleDenseFineNeutralPosted.layReserve_fine hr hreg.1 a
    have hC : (postInp inp hk r pk).mval V i (optSet (layReserve st a)) = cR r i := by
      rw [hlr]
      unfold optSet
      rw [Option.toList_some, TK.slotListSet_singleton, postInp_mval, cR_eq hinp hr]
    have hc2 := ((remSlotsNb_facts hinp hr hreg hpk hk (recMatch inp.M₀ (steps a))).2.2.2.2 i).2
    have hy := (ypow_pos hk 2000).le
    have hy' : ypow k 2000 ≤ ypow k 610 := OracleDenseAuditF5.ypow_anti hk (by norm_num)
    have hE0 : 0 ≤ inp.mval V i (TK.wslotSet (lastHeld t)) := (V _).val_nonneg _
    have hL0 := OracleDenseFineNeutralPass.listVal_nonneg (V (inp.reader i))
      (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
    show ypow k 2000 * ((postInp inp hk r pk).mval V i (TK.wslotSet (lastHeld t)) +
      (postInp inp hk r pk).mval V i (optSet (layReserve st a))) ≤ _
    rw [hC, postInp_mval, postInp_reader]
    have h1 : ypow k 2000 * cR r i ≤ ypow k 2000 *
        (2 * listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) :=
      mul_le_mul_of_nonneg_left hc2 hy
    have h2 := mul_nonneg hy hE0
    have h3 : 2 * ypow k 2000 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
        listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) ≤
        2 * ypow k 610 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
        listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-- **The audit and the probe on the posted layouts** (`postAuditAndProbe_spec`). Given the
children's records of both posted layouts and a restoration within `b` of the level budget, the
stage returns, within `(2 b + 6/64)` of the level budget for `C_w ≥ C_w_f5_probe`, an outcome
with the guarantee of the audit, or the data of the probe with `PostedProbeData.Valid`. -/
theorem postAuditAndProbe_spec610 (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    (hpk : pk.Valid V inp r) {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hext : ∀ hk : 1 ≤ k, PostedExtW j₀ V inp hk r pk st extP)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    {b : ℝ} (hb : 0 ≤ b) {R : PostRestore n K k}
    (hR : ∀ hk : 1 ≤ k, Restore610Valid b C_w j₀ V inp blk hk r pk st R) :
    SpecDep V (fun o q => (q : ℝ) ≤ (2 * b + 6 / 64) * levelWorkBudget C_w K inp.j ∧
      match o with
      | .inl out => AuditPost C_w V inp blk out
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
  refine (liftP_postW hinp hk hP hst hE.ext_valid blk 0 (hch.record 0)).bind
    fun o₀ q₀ ⟨hq₀, hs₀, hn₀⟩ => ?_
  cases o₀ with
  | some out =>
      refine .pure ⟨?_, hs₀ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (liftP_postW hinp hk hP hst hE.ext_valid blk 1 (hch.record 1)).bind
    fun o₁ q₁ ⟨hq₁, hs₁, hn₁⟩ => ?_
  cases o₁ with
  | some out =>
      refine .pure ⟨?_, hs₁ out rfl⟩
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
  refine (hR hk 0 (steps 0) (recut 0) (hch.record 0) (hok 0) (hnl 0)
    (OracleDenseFineRootTail.frag2_intactS hinp hdense hB hc hr hst hE.same hE.coarse hch 0 (hok 0))
    (hch.Elen 0)).bind
    fun o₂ q₃ ⟨hq₃, hs₃, hn₃⟩ => ?_
  cases o₂ with
  | some out =>
      refine .pure ⟨?_, hs₃ out rfl⟩
      push_cast
      linarith
  | none =>
  refine (hR hk 1 (steps 1) (recut 1) (hch.record 1) (hok 1) (hnl 1)
    (OracleDenseFineRootTail.frag2_intactS hinp hdense hB hc hr hst hE.same hE.coarse hch 1 (hok 1))
    (hch.Elen 1)).bind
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
        exact auditPost_disc_of_post hk hpost
    | inr res =>
        intro hk'
        exact postedProbe_valid610 hCw0 hinp hr hsite hreg hpk hk hE hch hok hnl hpost

end AuditProbeRun610

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 5: The front of the neutral step

The front runs the packet stage at `N^{-900}` (`1/64`). A missed packet goes to the complete miss
hand-off (`19/64`). Passed packets go through the arm test, the posting stage (`1/64`), both
layouts on the posted children (`2/64`) and the audit and the probe on the posted layouts with the
restoration of Part 3 (`8/64`), and then to the continuation `kF5` of Section F.5, which may spend
`21/64`. So the front fits `33/64` of the level budget (`runNeutralFront610_spec`). -/

section Front

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPay
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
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

variable {n K k : ℕ}

/-- The constant of the front: the constant of `OracleDenseFineNeutralStep`. -/
noncomputable def C_w_neutral_restore610 : ℝ := C_w_neutral_step

lemma C_w_neutral_restore610_pos : 0 < C_w_neutral_restore610 :=
  OracleDenseFineNeutralStep.C_w_neutral_step_pos

/-- **What the continuation of Section F.5 receives**: the eleven standard hypotheses on the ready
hand-off, the packets, the posted state, the records of both layouts, the recut grants, and the
demands and witnesses of the probe. -/
structure F5In (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (D_tr : Fin k → ℝ) (wit : Fin k → Option (SignedRecutWit k)) : Prop where
  hinp : inp.Valid j₀ V
  hdense : inp.j ≤ GlobalComplexity.levelsH K
  hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K
  hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm)
  hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)
  hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st
  hr : r.Valid j₀ V inp
  hsite : FineSiteFact inp (.ready r)
  hreg : RegimeR inp r
  hpk : pk.Valid V inp r
  hstrict : StrictPass r pk
  hst : st.Valid j₀ V inp
  hsame : SamePhys r.v2 st
  hcoarse : Coarse inp st
  hbErr : ∀ i, st.bErr i = (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b *
    r.v2.full.sv i
  hch : ChildrenOK C_w j₀ V inp blk st steps
  hok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  hnl : ∀ a, NoLift V inp (steps a)
  hlast : ∀ a, ∃ t, (steps a).getLast? = some t ∧ HeldOK K inp.j (lastHeld t) ∧
    inp.G.IsPerfectMatching (lastMatch t)
  hcover : ∀ a, OracleDenseFineNeutralPass.C0CoverP C_w j₀ V inp blk r
    (layX inp a (recut a) (OracleDenseFineNeutralPass.parkE inp (fun _ => []) (recHeld (steps a))))
  hcover_nb : ∀ hk : 1 ≤ k, ∀ a, SlotCover inp.W_slot
    (awHoldNb inp hk r pk (layX inp a (recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
    ((recHeld (steps a)).map TK.WeightedSlot.slot ++
      remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  hD_nonneg : ∀ i, 0 ≤ D_tr i
  hD_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * D_tr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  hwit : ∀ i, 0 < D_tr i → ∃ w, wit i = some w ∧ w.r_other = rch st w.lay i ∧
    inp.reader w.r_other ≠ inp.reader i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost r.v2 w.lay).toSet ∧
    Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  hprobe : ∀ hk : 1 ≤ k, ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (fun a' l => OracleDenseFineNeutralPass.postT V inp hk r pk a (recut a) (fun _ => []) a' l +
      TK.wslotRefundVal (V (inp.reader a')) (lastHeld t) l) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i
  hawarded : ∀ hk : 1 ≤ k, ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp
        (awHoldNb inp hk r pk (layX inp a (recut a) (fun _ => [])) (recMatch inp.M₀ (steps a)))
        (lastHeld t)) (lastMatch t) i ≤
    (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
      st.bErr i + D_tr i +
      2 * (k * eBack k) * listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))
  hkeep610 : ∀ hk : 1 ≤ k, ∀ a t, (steps a).getLast? = some t →
    (∀ i, 2 * ypow k 610 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
      listVal (V (inp.reader i)) (remSlotsNb inp hk r pk (recMatch inp.M₀ (steps a)))) ≤
        TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

/-- The continuation of Section F.5: from the call, the ready hand-off, the packets, the posted
state, the records, the recut grants, and the demands and witnesses of the probe, to an
outcome. -/
abbrev F5Cont (n K k : ℕ) :=
  EnclosedLevelInput n K k → (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    DensePrelimState n K k →
    (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) → (Fin k → ℝ) →
    (Fin k → Option (SignedRecutWit k)) → RWTree n (EnclosedLevelOutcome k)

/-- A restoration for every call, ready hand-off, cut of packets, posted state and posted
extension. -/
abbrev RestoreFam (n K k : ℕ) :=
  EnclosedLevelInput n K k → (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    DensePrelimState n K k → PostedExt n K k → PostRestore n K k

/-- **The branch of passed packets up to Section F.5**: posting, both layouts on the posted
children, the audit and the probe with the restoration `R`, and the continuation `kF5`. -/
noncomputable def passFront610 (Rf : RestoreFam n K k) (kF5 : F5Cont n K k) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) : RWTree n (EnclosedLevelOutcome k) :=
  (postStage inp r pk).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr (st, extP) =>
        (OracleDenseMasterV2.runChildLoops rec blk inp st).bind fun L =>
          (postAuditAndProbe inp r pk st extP blk (pairSteps L.1 L.2) (Rf inp r pk st extP)).bind
            fun o =>
            match o with
            | .inl out => .pure out
            | .inr pd => kF5 inp r pk st (pairSteps L.1 L.2) pd.recut pd.D_tr pd.wit

/-- **The front of the neutral fine-stock step**: the packet stage at `N^{-900}`, the miss
hand-off, the arm test, and the branch of passed packets up to Section F.5. -/
noncomputable def runNeutralFront610 (Rf : RestoreFam n K k) (kF5 : F5Cont n K k) {β : Type}
    [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (stepPackets900 inp r).bind fun o =>
    match o with
    | .done out => .pure out
    | .packets r' pk =>
        match armTest inp r' with
        | some out => .pure out
        | none => passFront610 Rf kF5 rec blk inp r' pk
    | .miss r' pk i s => OracleDenseFinePayExits.runMissHandOffComplete rec blk inp r' pk i s
    | .other _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The branch of passed packets up to Section F.5** returns an outcome with the guarantee of the
audit within `32/64` of the level budget, when the restoration meets `Restore610Valid` within
`1/64` and the continuation meets its guarantee within `21/64` on every `F5In`. -/
theorem passFront610_spec (hCw : C_w_neutral_restore610 ≤ C_w) (hinp : inp.Valid j₀ V)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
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
      Restore610Valid (1 / 64) C_w j₀ V inp blk hk r pk st (Rf inp r pk st extP))
    {kF5 : F5Cont n K k}
    (hF5 : ∀ (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
      (recut : Fin 2 → Fin k → List CakeSlot) (D_tr : Fin k → ℝ)
      (wit : Fin k → Option (SignedRecutWit k)),
      F5In C_w j₀ V inp blk r pk st steps recut D_tr wit →
      SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (kF5 inp r pk st steps recut D_tr wit)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passFront610 Rf kF5 rec blk inp r pk) := by
  classical
  obtain ⟨-, hCpost, hCprobe, -, hC4, hCw0⟩ := neutral_step_consts hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hBmax : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K :=
    hBb.trans (OracleDenseH1Recut.pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  set L := levelWorkBudget C_w K inp.j with hLdef
  unfold passFront610
  refine (postStageW_spec hCpost hinp hdense blk hr hsite hreg hpk hz.child_M).bind
    fun o q₁ ⟨hq₁, ho⟩ => ?_
  rcases o with out | ⟨st, extP⟩
  · refine .pure ⟨?_, ho⟩
    push_cast
    linarith
  have hE : PostedExtW j₀ V inp hk r pk st extP := ho hk
  have hloop : ∀ a, LoopI K (st.layout a).child := fun a => hE.loopI hcls a
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hC4 rec hinp hdense blk hBb hrec
    hE.st_valid (fun a => (hloop a).1) (fun a => (hloop a).2)).bind
    fun Ls q₂ ⟨hq₂, hch⟩ => ?_
  refine (postAuditAndProbe_spec610 hCprobe hinp hdense hBmax hcontig hr hsite hreg hpk ho hch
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
  refine (hF5 st _ _ _ _ hin).mono fun out q₄ ⟨hq₄, hpost⟩ => ⟨?_, hpost⟩
  have e : (2 * (1 / 64 : ℝ) + 6 / 64) = 8 / 64 := by norm_num
  rw [e] at hq₃
  push_cast
  linarith

/-- **The front of the neutral fine-stock step returns an outcome with the guarantee of the audit
within `33/64` of the level budget** (`runNeutralFront610_spec`), for
`C_w ≥ C_w_neutral_restore610`, when the restoration on the awarded holdings meets
`Restore610Valid` within `1/64` on every posted state of a passed cut of packets, and the
continuation of Section F.5 meets its guarantee within `21/64` on every `F5In`. -/
theorem runNeutralFront610_spec (hCw : C_w_neutral_restore610 ≤ C_w) (hinp : inp.Valid j₀ V)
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
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : FineSiteFact inp (.ready r))
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {Rf : RestoreFam n K k}
    (hR : ∀ pk : Packets k r.v2.lay.S.numForeground, pk.Valid V inp r → StrictPass900 r pk →
      ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (extP : PostedExt n K k),
      PostedExtW j₀ V inp hk r pk st extP →
      Restore610Valid (1 / 64) C_w j₀ V inp blk hk r pk st (Rf inp r pk st extP))
    {kF5 : F5Cont n K k}
    (hF5 : ∀ (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
      (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
      (D_tr : Fin k → ℝ) (wit : Fin k → Option (SignedRecutWit k)),
      F5In C_w j₀ V inp blk r pk st steps recut D_tr wit →
      SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (kF5 inp r pk st steps recut D_tr wit)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralFront610 Rf kF5 rec blk inp r) := by
  classical
  obtain ⟨hCfp, -, hCprobe, -, -, hCw0⟩ := neutral_step_consts hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runNeutralFront610
  refine (stepPackets900_spec hCfp hinp hdense hr hsite hreg blk).bind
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
        | none => passFront610 Rf kF5 rec blk inp r' pk)
      rcases hat : armTest inp r' with _ | out
      · refine (passFront610_spec hCw hinp hdense rec blk hBb hb hcontig hrec hr hsite hreg
          hv.2.2.2.1 hv.2.2.2.2 hz hcls hlink hcharge (hR pk hv.2.2.2.1 hv.2.2.2.2)
          (hF5 pk)).mono fun out q₂ ⟨hq₂, hpost⟩ => ⟨?_, hpost⟩
        push_cast
        linarith
      · refine .pure ⟨?_, armTest_post hinp hr blk hat⟩
        push_cast
        linarith
  | miss r' pk i s =>
      have e : r' = r := hsh
      subst e
      refine (runMissHandOffComplete_spec900 hCprobe hinp hdense rec blk hBb hb hcontig hrec hr hreg
        hv.2.2.2 hz hcls hlink hcharge).mono fun out q₂ ⟨hq₂, hpost⟩ => ⟨?_, hpost⟩
      push_cast
      linarith
  | other r' => exact hsh.elim

end Front

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610


namespace LeanCubic.UpperBound.OracleDenseFineNeutralRestore610

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 6: The checks of the restoration, before its settlement

We build the restoration of Part 3 up to its settlement. For layout `a`, the restoration reads the
held chart of the kept outcome, the layout's reserve `C_0` and the recut grants, as
`OracleDenseG3F5Bridge.restoreAndSettle` does on the posted input, and the reserve `remSlotsNb` in
every reader. It keeps the outcome only if the bank bound holds at `N^{-610}` with `remSlotsNb`
and at `N^{-2000}` with `C_0`, and the checks of the kept outcome pass on the posted table. Then a
settlement stage `stl` must return a verified outcome (`SettleValid`). Otherwise the restoration
returns nothing, and on exact readings this is exactly the failure that the probe needs
(`restore610_valid`). -/

section Restore

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal evalTable evalTable_spec)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti optSet readerSet readerSet_card
  mem_readerSet)
open LeanCubic.UpperBound.OracleDenseHandOff (lastHeld)
open LeanCubic.UpperBound.OracleDenseG3Restore (Proposal)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (readRestore RestoreObs obsSE obsEV keepProp
  keepProp_ok keepProp_isSome keepProp_shape obsSE_eq obsEV_eq layReserve KeepOK RestoreHyp)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost NoLift RecutOK keptProp restoreReadSum
  readRestore_spec_sum)
open LeanCubic.UpperBound.OracleDenseF5Recut (recMatch)
open LeanCubic.UpperBound.OracleDenseFineNeutralStep (neutral_step_consts)

variable {n K k : ℕ}

/-- A settlement stage for every call, ready hand-off, cut of packets, posted state, layout, record,
recut grants and kept outcome. -/
abbrev SettleFam (n K k : ℕ) :=
  EnclosedLevelInput n K k → (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    DensePrelimState n K k → PostedExt n K k → Fin 2 → List (ChildStep n K k) →
    (Fin k → List CakeSlot) → Proposal k → RWTree n (EnclosedLevelOutcome k)

/-- Row `i`'s reading of a list of slots in a table of readings. -/
noncomputable def tblList (tR : CakeSlot → Fin n → ℝ) (L : List CakeSlot) (x : Fin n) : ℝ :=
  (L.map fun S => tR S x).sum

open Classical in
/-- **The restoration of layout `a` up to its settlement.** Read the kept outcome's held chart, the
reserve `C_0`, the recut grants and the reserve `remSlotsNb`. Keep the outcome if both bank bounds
and the checks of the kept outcome on the posted table pass, and settle it with `stl`. Otherwise
return nothing. -/
noncomputable def restoreRun610 (stl : SettleFam n K k) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (st : DensePrelimState n K k) (extP : PostedExt n K k) (a : Fin 2)
    (steps : List (ChildStep n K k)) (recut : Fin k → List CakeSlot) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  if hk : 1 ≤ k then
    match steps.getLast? with
    | none => .pure none
    | some t =>
      match keptProp t with
      | none => .pure none
      | some p =>
        (readRestore (postInp inp hk r pk) (p.held.map TK.WeightedSlot.slot) (layReserve st a)
            recut).bind fun o =>
        (evalTable (readerSet (postInp inp hk r pk))
            (remSlotsNb inp hk r pk (recMatch inp.M₀ steps))).bind fun tR =>
          if (∀ i, 2 * ypow k 610 * (obsSE (postInp inp hk r pk) p.held o i +
                tblList tR (remSlotsNb inp hk r pk (recMatch inp.M₀ steps))
                  ((postInp inp hk r pk).reader i)) ≤ obsEV (postInp inp hk r pk) p.held o i) ∧
              (∀ i, ypow k 2000 * (obsSE (postInp inp hk r pk) p.held o i +
                o.fC ((postInp inp hk r pk).reader i)) ≤ obsEV (postInp inp hk r pk) p.held o i) then
            match keepProp (postInp inp hk r pk) steps.length (extP.ext.placedVal a) recut o p with
            | some p' => (stl inp r pk st extP a steps recut p').map some
            | none => .pure none
          else .pure none
  else .pure none

/-- **The restoration family** with the settlement `stl`. -/
noncomputable def restore610 (stl : SettleFam n K k) : RestoreFam n K k :=
  fun inp r pk st extP => ⟨restoreRun610 stl inp r pk st extP⟩

/-- **What we ask of the settlement**: once both bank bounds hold and the kept outcome `p'` passes
its checks on the posted table, the settlement returns an outcome with the guarantee of the audit
within `b` of the level budget. -/
def SettleValid (b C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k) (r : FinePrelimReady n K k)
    (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
    (extP : PostedExt n K k) (stl : SettleFam n K k) : Prop :=
  ∀ a steps recut t p p', LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps →
    RecutOK V st blk a steps recut → NoLift V inp steps →
    steps.getLast? = some t → keptProp t = some p →
    Bank610 V inp hk r pk steps t →
    (∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) +
      inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) p.held) →
    p'.held = p.held → p'.graph = p.graph → p'.matching = p.matching →
    p'.OK C_w V (postInp inp hk r pk) (intactGrants st a recut) →
    SpecDep V (fun out q => (q : ℝ) ≤ b * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (stl inp r pk st extP a steps recut p')

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {pk : Packets k r.v2.lay.S.numForeground}

/-- The held chart of the last step has at most `divSlotCap K (j + 1)` slots. -/
lemma lastHeld_len_le {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (ht : steps.getLast? = some t)
    (hdiv : ∀ t ∈ steps, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1)) :
    (lastHeld t).length ≤ divSlotCap K (inp.j + 1) := by
  have h100 := OracleDenseF1Complete.hundred_le_divSlotCap K (inp.j + 1)
  unfold lastHeld
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · simp
  · simp; omega
  · exact hdiv t (List.mem_of_getLast? ht) acct kind hto
  · simp [OracleDenseF1Transfer.carveE]; omega

/-- **The checks of the restoration cost at most `21007 A_{j-1}` queries.** -/
lemma restore_reads_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r) (hk : 1 ≤ k)
    {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {st : DensePrelimState n K k} {a : Fin 2} {recut : Fin k → List CakeSlot}
    (hfrag : OracleDenseBlockPrelim.DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (intactGrants st a recut))
    {H : ℕ} (hH : H ≤ divSlotCap K (inp.j + 1)) (M : Fin k ≃ Fin k) :
    ((restoreReadSum (postInp inp hk r pk) H recut +
        (remSlotsNb inp hk r pk M).length * (readerSet (postInp inp hk r pk)).card : ℕ) : ℝ) ≤
      21007 * GlobalComplexity.budgetA K (inp.j - 1) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hread := OracleDenseBlockPrelim.sum_titleReaders_le_of_frag2 hinp hfrag
  have hsum : ∑ l, (recut l).length * (OracleDenseAuditG3.titleReaders inp l).card ≤
      ∑ l, (intactGrants st a recut l).length * (OracleDenseAuditG3.titleReaders inp l).card :=
    Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (by simp [intactGrants])
  have hsumR : ((∑ l, (recut l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) ≤
      21002 * A := by
    have h1 : ((∑ l, (recut l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, (intactGrants st a recut l).length *
          (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have : (OracleDenseH1Recut.Dcoef + 10002) * A = 21002 * A := by
      unfold OracleDenseH1Recut.Dcoef; ring
    linarith
  have hH' : H ≤ divSlotCap K inp.j := by
    have := divSlotCap_step (K := K) (j := inp.j) hdense
    omega
  have hHk : ((H * k + k : ℕ) : ℝ) ≤ A := by
    have h1 := OracleDenseH1Recut.k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans hdense (Nat.le_succ _))
    have h3 : H * k + k ≤ 2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k hH'
      nlinarith
    have h3R : ((H * k + k : ℕ) : ℝ) ≤ ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h3
    linarith
  -- the reserve in every reader
  have hlen := (remSlotsNb_facts hinp hr hreg hpk hk M).2.1
  · have hnf : r.v2.lay.S.numForeground = OracleDenseC2Prelim.mS inp := nf_eq hr hreg.1
    have hkm := OracleDenseC2Prelim.k_mul_mS_le hinp hdense
    have hcard : (readerSet (postInp inp hk r pk)).card ≤ k := readerSet_card _
    have h2 : (remSlotsNb inp hk r pk M).length * (readerSet (postInp inp hk r pk)).card ≤
        k * OracleDenseC2Prelim.mS inp + k := by
      have := Nat.mul_le_mul hlen hcard
      rw [hnf] at this
      nlinarith
    have h2R : (((remSlotsNb inp hk r pk M).length * (readerSet (postInp inp hk r pk)).card : ℕ) :
        ℝ) ≤ ((k * OracleDenseC2Prelim.mS inp : ℕ) : ℝ) + k := by
      exact_mod_cast h2
    have e : ((restoreReadSum (postInp inp hk r pk) H recut : ℕ) : ℝ) =
        ((H * k + k : ℕ) : ℝ) +
          ((∑ l, (recut l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) := by
      unfold restoreReadSum
      push_cast
      rfl
    push_cast at e h2R ⊢
    rw [e]
    push_cast at hHk hsumR hkm
    linarith

/-- On exact readings of the reserve, a reader's table of `remSlotsNb` is its value. -/
lemma tblList_eq {tR : CakeSlot → Fin n → ℝ} {L : List CakeSlot} {R : Finset (Fin n)}
    (htR : ∀ S ∈ L, ∀ x ∈ R, tR S x = (V x).val S.toSet) {x : Fin n} (hx : x ∈ R) :
    tblList tR L x = listVal (V x) L := by
  unfold tblList listVal
  exact congrArg List.sum (List.map_congr_left fun S hS => htR S hS x hx)

/-- **The checks of the restoration meet `Restore610Valid`** within `1/64` of the level budget,
when the settlement meets `SettleValid` within `1/128`. When the restoration returns nothing,
the kept outcome fails a bank bound or its checks on the posted table, on exact readings. -/
theorem restore610_valid (hCw : C_w_neutral_restore610 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r) (hpk : pk.Valid V inp r) (hk : 1 ≤ k)
    {st : DensePrelimState n K k} {extP : PostedExt n K k}
    (hE : PostedExtW j₀ V inp hk r pk st extP) {stl : SettleFam n K k}
    (hs : SettleValid (1 / 128) C_w j₀ V inp blk hk r pk st extP stl) :
    Restore610Valid (1 / 64) C_w j₀ V inp blk hk r pk st (restore610 stl inp r pk st extP) := by
  classical
  intro a steps recut hrec hok hnl hfrag hdiv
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
  show SpecDep V _ (restoreRun610 stl inp r pk st extP a steps recut)
  unfold restoreRun610
  rw [dite_eq_left hk]
  rcases ht : steps.getLast? with _ | t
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
  have hRH : RestoreHyp C_w V (postInp inp hk r pk) steps.length (intactGrants st a recut)
      (fun l => (st.layout a).placed l) (extP.ext.placedVal a) recut (layReserve st a) p :=
    recut_restoreHypW hCw0 hP hstP hE.ext_valid a hres1 (layoutRecord_post hk hrec) ht hp
      (hok.1 t ht)
  have hpw := hRH.held_pw
  have hheld : p.held = lastHeld t := OracleDenseF5Probe.keptProp_held hp
  have hH : (p.held.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) := by
    rw [List.length_map, hheld]; exact lastHeld_len_le ht hdiv
  have hcost := restore_reads_le (pk := pk) hinp hdense hr hreg hpk hk hfrag hH
    (recMatch inp.M₀ steps)
  set P := postInp inp hk r pk with hPdef
  set Rm := remSlotsNb inp hk r pk (recMatch inp.M₀ steps) with hRm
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
      (Bank610 V inp hk r pk steps t ∧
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
    rcases hkp : keepProp P steps.length (extP.ext.placedVal a) recut o p with _ | p'
    · refine .pure ⟨?_, (fun out h => by cases h), fun _ t' p'' ht' hp'' _ hboth => ?_⟩
      · push_cast; linarith
      · rw [ht] at ht'; cases ht'
        rw [hp] at hp''; cases hp''
        have := keepProp_isSome hRH ho hboth.2
        rw [hkp] at this
        exact absurd this (by simp)
    · obtain ⟨e1, e2, e3⟩ := keepProp_shape hkp
      have hOK := keepProp_ok hk hRH ho hkp
      refine (hs a steps recut t p p' hrec hok hnl ht hp hB610 hB2000 e1 e2 e3 hOK).map
        fun out q ⟨hq, hpost⟩ => ⟨?_, fun out' h => ?_, fun h => by cases h⟩
      · push_cast; linarith
      · cases h; exact hpost
  · rw [ite_eq_right hc]
    refine .pure ⟨?_, (fun out h => by cases h), fun _ t' p'' ht' hp'' hX hboth => ?_⟩
    · push_cast; linarith
    · rw [ht] at ht'; cases ht'
      rw [hp] at hp''; cases hp''
      exact hc (hiff.mpr ⟨hX, hboth.1⟩)

end Restore

section FrontSettle

open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineNeutral
open LeanCubic.UpperBound.OracleDenseFineNeutralPost
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (SignedRecutWit)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **The front of the neutral fine-stock step with the restoration of Part 6**
(`runNeutralFront610_settle_spec`): within `33/64` of the level budget, every outcome has the
guarantee of the audit, when the settlement meets `SettleValid` within `1/128` and the
continuation of Section F.5 meets its guarantee within `21/64` on every `F5In`. -/
theorem runNeutralFront610_settle_spec (hCw : C_w_neutral_restore610 ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type}
    [DecidableEq β]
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
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hreg : RegimeR inp r)
    (hsite : FineSiteFact inp (.ready r))
    (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    (hcharge : (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {stl : SettleFam n K k}
    (hstl : ∀ pk : Packets k r.v2.lay.S.numForeground, pk.Valid V inp r → StrictPass900 r pk →
      ∀ (hk : 1 ≤ k) (st : DensePrelimState n K k) (extP : PostedExt n K k),
      PostedExtW j₀ V inp hk r pk st extP →
      SettleValid (1 / 128) C_w j₀ V inp blk hk r pk st extP stl)
    {kF5 : F5Cont n K k}
    (hF5 : ∀ (pk : Packets k r.v2.lay.S.numForeground) (st : DensePrelimState n K k)
      (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
      (D_tr : Fin k → ℝ) (wit : Fin k → Option (SignedRecutWit k)),
      F5In C_w j₀ V inp blk r pk st steps recut D_tr wit →
      SpecDep V (fun out q => (q : ℝ) ≤ (21 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (kF5 inp r pk st steps recut D_tr wit)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (33 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runNeutralFront610 (restore610 stl) kF5 rec blk inp r) :=
  runNeutralFront610_spec hCw hinp hdense rec blk hBb hb hcontig hrec hr hreg hsite hz hcls hlink
    hcharge (fun pk hpk h9 hk st extP hE =>
      restore610_valid hCw hinp hdense hr hreg hpk hk hE (hstl pk hpk h9 hk st extP hE)) hF5

end FrontSettle

end LeanCubic.UpperBound.OracleDenseFineNeutralRestore610
