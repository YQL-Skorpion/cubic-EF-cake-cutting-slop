import LeanCubic.UpperBound.OracleDenseC2Prelim
import LeanCubic.UpperBound.OracleDenseG3Restore
import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.AuditAndSettlement

/-!
# Section F.5 and Appendix G.3 at a dense level: lifting, probing, swapping and restoring

A dense level-`j` call has run its two layouts and stopped them (Section F.1). This module connects
the preliminary stage of `OracleDenseC2Prelim` and the stopped layout records to the stage of
Section F.5 (`OracleDenseAuditF5`) and to the probe and the reserve settlement of Appendix G.3
(`OracleDenseG3Restore`). It has four parts.

1. **A child's discrepancy** (`liftChildDiscrepancy`, `liftRecordDiscrepancy`). When the last child
   of a layout returned a discrepancy `D` on its slot `W_c`, we read `D`, `W_c` and the call's
   slot in every reader. We return a measured division on the intact entrance account when `D` or
   `W_c` has an entrance gap (Lemma F.2). This asks at most `3k` queries, and whatever it returns
   is verified (`liftRecordDiscrepancy_spec`). It always returns an outcome when `W_c` is worth at
   least `F / 2` of the call's slot, in particular when the layout's first child found the
   discrepancy on `W_a` (`liftRecordDiscrepancy_first`).
2. **Keeping a child's outcome** (`settleLayout`). After Section F.5 keeps the child's outcome,
   we restore the layout and settle its reserve with `settleReserveOnHeld`. The restored layout is
   the intact layout `a`: everything placed at its titles, including the anchor host and the
   unshifted shell grants, the child grants of its record, the last child's held chart and the
   layout's reserve (`layout_restoreHyp`). We read the held chart, the reserve and the child grants.
   On these readings we check the bank bound `N^{-2000} v_i(E ⊔ C) ≤ U_i` and the bounds of
   `Proposal.OK`, as the audit of Appendix G.3 does with every kept outcome. So every returned
   outcome is verified (`settleLayout_spec`), within `(15/64) levelWorkBudget C_w K j` queries for
   `C_w ≥ C_w_restore H P`. After passed shifts with a significant tail we restore the retained
   layout (`settleSignificantTail_spec`). After small crops we restore the source layout, on which
   Section F.5 built the two-crop account (`settleSmallCrops_spec`). The bank bound holds in both
   regimes (`bank_significant`, `bank_smallCrops`), and the restoration returns an outcome whenever
   the kept outcome meets the bounds `KeepOK` in the call's measures (`settleLayout_isSome`).
3. **The transfer probe with the price floor** (`probeDemandFloor`). Section F.5 funds
   `D̂_i = max {D_i, b_i, p_i}`. The probe of `OracleDenseG3Restore` records only the transfer
   errors, so it cannot fund a positive compression error `b_i`. The probe here adds the floor `b`.
   `probeDemandFloor_spec` returns a verified discrepancy or data that meet `F5Hyp`, in at most
   `6 Lp` queries.
4. **The source layout for every placement of the hosts** (`swap_cover`, `swap_shortfall_le`,
   `src_facts`, `c2_src_facts`). Lemma A.2 moves the anchor host to `lR` and the retained layout's
   shell to `lQ`, and in exchange we move the home backups `B₀ lR` and `B₁ lQ` to the depot.
   `srcRestOf` gives the remaining grants, in the shape of `F5Data.srcRest`. The source grants cover
   the working slot for every placement, and a row's shortfall grows by at most four interchange
   errors. In the stock of Section C.2, a home backup and a public slot differ by at most `5 e_0 c_i`
   (`home_interchange`), which fits a quarter of the reserve allowance (`interchange_fits`). So
   `c2_src_facts` proves `F5Hyp.src_cover` for the source layout of the preliminary stage, and it
   derives `F5Hyp.short_src` for every placement from the bound with both hosts at the depot.

## What this module does not discharge

The goal was to prove `ProbeOK`, `F5Base` and `RestoredOK` from `C2PrelimReady.Valid` and
`LayoutRecord.Valid`. The following obstacles stop the parts that are not formalized here.

* *The Lemma F.1 transfer analysis.* The bounds `KeepOK`, `F5Base.short_ret`, the bound of
  `c2_src_facts` with both hosts at the depot, and `ProbeOK.transfer` compare the child's model with
  the call's measures. The child's guarantees hold in its readers' measures, through the table of
  `DenseAuditExtValid` (debit intervals, compression error `b_i`, clipping), over a chain of
  continuations with their witnesses. Turning them into the call's measures is Lemma F.1 with the
  witness chaining of Section F.1, which no module formalizes. Here these bounds enter only as
  runtime checks (soundness needs none of them) and as hypotheses of the coverage theorems.
* *The demand of `ProbeOK`.* `Probe.demand = max 0 te`, and `ProbeOK.transfer` bounds `te` by
  discrepancies alone. `DenseAuditExtValid` allows the call's adjusted score to lie anywhere in
  `[cap - debits - b_i, cap - debits]`, so the call's shortfall can exceed the child's by `b_i`
  while every discrepancy vanishes. Then `F5Base.short_ret` does not follow for small `E` and `C`.
  `probeDemandFloor` fixes the demand. But funding an error `e` through the demand needs
  `K_tax D̂_i ≥ 2 k e / a_j`, while `OracleDenseStockPrelim.K_taxS = 1` and
  `DenseAuditExtValid.bErr_le` bound only `1 · b_i`. A large multiplier would therefore break
  `F5Hyp.demand_fit`.
* *Readings of the transfer errors.* The probe needs every row's transfer error in the call's
  measures. Reading every row's open comparisons costs about `Lp (k + |activeEdges|)` queries,
  far above the level budget for `Lp ≈ 250000 A_{j-1}`, unless the grants are pooled and recut as
  in Section H.1. The restoration therefore assumes a constant number `P` of child grants per
  title, as the audit of `OracleDenseAuditG3` does.
* *The small-crop account lives on the source layout.* `OracleDenseAuditF5.cropDecide` builds the
  two-crop account on `d.srcE` and `d.srcC`. Its guarantees bound the crops by the source chart,
  not by the retained chart `d.E`, so restoring the retained layout after small crops has no bank
  bound. `settleSmallCrops_spec` restores the source layout instead.
* *Facts that `C2PrelimReady.Valid` does not export.* `F5Base.shell_ref` needs the reference value
  `F / k` of the shell grants, which only the internal `CutsOK.sgV` records.
-/
namespace LeanCubic.UpperBound.OracleDenseG3F5Bridge

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Lifting a discrepancy of a child -/

section Lift

variable {n K k : ℕ}

open Classical in
/-- A measured division on the entrance account when two rows' normalized values `sh` of `X`
differ by the entrance threshold, else nothing. -/
noncomputable def gapPick (inp : EnclosedLevelInput n K k) (X : CakeSlot) (sh : Fin k → ℝ) :
    Option (EnclosedLevelOutcome k) :=
  if h : ∃ p : Fin k × Fin k, entranceGapThreshold k ≤ |sh p.1 - sh p.2| then
    some (.earlyDivision (entranceAccount inp X ((sh h.choose.1 + sh h.choose.2) / 2))
      (.measured h.choose.1 h.choose.2))
  else none

/-- Normalized readings of a piece. -/
noncomputable def shareOf (inp : EnclosedLevelInput n K k) (fX fW : Fin n → ℝ) : Fin k → ℝ :=
  fun i => fX (inp.reader i) / fW (inp.reader i)

/-- **Lifting a child's discrepancy** (Section F.5, "Excessive difference on the entrance bank").
A child found that `D` has different normalized values on its slot `Wc` in two of its rows. We read
`D`, `Wc` and the call's slot in every reader, and return a measured division on the intact
entrance account if `D` or `Wc` has an entrance gap. -/
noncomputable def liftChildDiscrepancy (inp : EnclosedLevelInput n K k) (D Wc : CakeSlot) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (TK.evalSlotListOnFinset [D] (readerSet inp)).bind fun fD =>
    (TK.evalSlotListOnFinset [Wc] (readerSet inp)).bind fun fC =>
      (TK.evalSlotListOnFinset [inp.W_slot] (readerSet inp)).map fun fW =>
        (gapPick inp D (shareOf inp fD fW)).orElse fun _ => gapPick inp Wc (shareOf inp fC fW)

lemma gapPick_sem {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {X : CakeSlot} (hX : X.toSet ⊆ inp.W_slot.toSet)
    {sh : Fin k → ℝ} (hsh : ∀ i, sh i = normShare V inp i X) :
    ∀ out, gapPick inp X sh = some out → out.Sem C_w V inp := by
  classical
  intro out hout
  unfold gapPick at hout
  split_ifs at hout with h
  · cases hout
    have hc := h.choose_spec
    rw [hsh, hsh] at hc ⊢
    exact entrance_measured_sem hinp X hX _ _ hc

lemma gapPick_isSome {inp : EnclosedLevelInput n K k} {X : CakeSlot} {sh : Fin k → ℝ}
    (h : ∃ p : Fin k × Fin k, entranceGapThreshold k ≤ |sh p.1 - sh p.2|) :
    (gapPick inp X sh).isSome := by
  classical
  unfold gapPick
  split
  · rfl
  · contradiction

lemma readOne_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (S : CakeSlot) :
    RWTree.Spec V (fun f => ∀ a, f (inp.reader a) = inp.mval V a S.toSet) k
      (TK.evalSlotListOnFinset [S] (readerSet inp)) :=
  OracleDenseAuditF5.readSlot_spec V inp S

lemma shareOf_eq {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {X : CakeSlot}
    {fX fW : Fin n → ℝ} (hX : ∀ a, fX (inp.reader a) = inp.mval V a X.toSet)
    (hW : ∀ a, fW (inp.reader a) = inp.mval V a inp.W_slot.toSet) (i : Fin k) :
    shareOf inp fX fW i = normShare V inp i X := by
  unfold shareOf normShare; rw [hX, hW]

/-- Soundness of the lift: whatever it returns is verified, and it asks at most `3k` queries. -/
theorem liftChildDiscrepancy_spec {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) {D Wc : CakeSlot}
    (hD : D.toSet ⊆ inp.W_slot.toSet) (hWc : Wc.toSet ⊆ inp.W_slot.toSet) :
    RWTree.Spec V (fun o => ∀ out, o = some out → out.Sem C_w V inp) (3 * k)
      (liftChildDiscrepancy inp D Wc) := by
  refine ((readOne_spec V inp D).bind fun fD hfD => (readOne_spec V inp Wc).bind fun fC hfC =>
    (readOne_spec V inp inp.W_slot).map fun fW hfW => ?_).mono_budget (by omega)
  intro out hout
  rcases h1 : gapPick inp D (shareOf inp fD fW) with _ | o1
  · rw [h1, Option.orElse_none] at hout
    exact gapPick_sem hinp hWc (shareOf_eq hfC hfW) out hout
  · rw [h1, Option.orElse_some] at hout
    cases hout
    exact gapPick_sem hinp hD (shareOf_eq hfD hfW) _ h1

/-- The key inequality of the lift: a normalized gap `g` of `D` on `Wc`, on a slot `Wc` worth at
least `F / 2` of the call's slot in the first row, is an entrance gap of `D` or of `Wc`. -/
lemma lift_gap_key {k : ℕ} (hk : 1 ≤ k) {w₁ w₂ a₁ a₂ d₁ d₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hda₁ : d₁ ≤ a₁) (hda₂ : d₂ ≤ a₂)
    (hshare : F_slot k / 2 * w₁ ≤ a₁)
    (hgap : (N_prec k)⁻¹ ^ c_disc ≤ |d₁ / a₁ - d₂ / a₂|) :
    entranceGapThreshold k ≤ |d₁ / w₁ - d₂ / w₂| ∨
      entranceGapThreshold k ≤ |a₁ / w₁ - a₂ / w₂| := by
  have hF : 0 < F_slot k := by unfold F_slot; exact inv_N_prec_pow_pos k hk 3
  have ha₁ : 0 < a₁ := lt_of_lt_of_le (by positivity) hshare
  have hx₂ : 0 ≤ d₂ / a₂ ∧ d₂ / a₂ ≤ 1 := by
    rcases eq_or_lt_of_le (hd₂.trans hda₂) with h0 | hpos
    · have : d₂ / a₂ = 0 := by rw [← h0, div_zero]
      rw [this]; norm_num
    · exact ⟨div_nonneg hd₂ hpos.le, (div_le_one hpos).mpr hda₂⟩
  have hfac : ∀ (d a w : ℝ), 0 ≤ d → d ≤ a → 0 < w → d / w = a / w * (d / a) := by
    intro d a w hd hda hw
    rcases eq_or_lt_of_le (hd.trans hda) with h0 | hpos
    · rw [← h0] at hda ⊢; have : d = 0 := le_antisymm hda hd; simp [this]
    · field_simp
  set s₁ := a₁ / w₁
  set s₂ := a₂ / w₂
  set x₁ := d₁ / a₁
  set x₂ := d₂ / a₂
  have hs₁ : F_slot k / 2 ≤ s₁ := by rw [le_div_iff₀ hw₁]; exact hshare
  set g := |x₁ - x₂|
  have hthr := discrepancy_lifts_threshold k hk
  have hlow : entranceGapThreshold k ≤ s₁ * g / 2 := by
    have hc0 : 0 ≤ (N_prec k)⁻¹ ^ c_disc := (inv_N_prec_pow_pos k hk _).le
    have h1 : F_slot k / 4 * (N_prec k)⁻¹ ^ c_disc ≤ s₁ / 2 * g := by
      calc F_slot k / 4 * (N_prec k)⁻¹ ^ c_disc = F_slot k / 2 / 2 * (N_prec k)⁻¹ ^ c_disc := by
            ring
        _ ≤ s₁ / 2 * g := mul_le_mul (by linarith) hgap hc0 (by positivity)
    linarith
  rw [hfac d₁ a₁ w₁ hd₁ hda₁ hw₁, hfac d₂ a₂ w₂ hd₂ hda₂ hw₂]
  by_cases hsd : s₁ * g / 2 ≤ |s₁ - s₂|
  · exact Or.inr (hlow.trans hsd)
  · left
    push Not at hsd
    have e : s₁ * x₁ - s₂ * x₂ = s₁ * (x₁ - x₂) + x₂ * (s₁ - s₂) := by ring
    have h1 : |x₂ * (s₁ - s₂)| ≤ |s₁ - s₂| := by
      rw [abs_mul, abs_of_nonneg hx₂.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hx₂.2
    have h2 : |s₁ * (x₁ - x₂)| = s₁ * g := by
      rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hs₁)]
    have h3 : s₁ * g - |s₁ - s₂| ≤ |s₁ * x₁ - s₂ * x₂| := by
      rw [e]
      have := abs_sub_abs_le_abs_sub (s₁ * (x₁ - x₂)) (-(x₂ * (s₁ - s₂)))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    linarith

/-- **Coverage of the lift.** If two rows `r₁, r₂` of the call value `D` differently on `Wc` by
`N^{-c_disc}`, and `Wc` is worth at least `F / 2` of the call's slot to `r₁`, the lift returns an
outcome. -/
theorem liftChildDiscrepancy_some {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {D Wc : CakeSlot} (hDW : D.toSet ⊆ Wc.toSet) (r₁ r₂ : Fin k)
    (hshare : F_slot k / 2 * inp.mval V r₁ inp.W_slot.toSet ≤ inp.mval V r₁ Wc.toSet)
    (hgap : (N_prec k)⁻¹ ^ c_disc ≤
      |inp.mval V r₁ D.toSet / inp.mval V r₁ Wc.toSet -
        inp.mval V r₂ D.toSet / inp.mval V r₂ Wc.toSet|) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftChildDiscrepancy inp D Wc) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  refine ((readOne_spec V inp D).bind fun fD hfD => (readOne_spec V inp Wc).bind fun fC hfC =>
    (readOne_spec V inp inp.W_slot).map fun fW hfW => ?_).mono_budget (by omega)
  have hkey := lift_gap_key hk (hinp.mval_pos r₁) (hinp.mval_pos r₂) (mval_nonneg r₁ _)
    (mval_nonneg r₂ _) (mval_mono r₁ hDW) (mval_mono r₂ hDW) hshare hgap
  rcases hkey with h | h
  · have hs : (gapPick inp D (shareOf inp fD fW)).isSome := by
      refine gapPick_isSome ⟨(r₁, r₂), ?_⟩
      rw [shareOf_eq hfD hfW, shareOf_eq hfD hfW]; exact h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    simp [ho]
  · rcases h1 : gapPick inp D (shareOf inp fD fW) with _ | o1
    · have hs : (gapPick inp Wc (shareOf inp fC fW)).isSome := by
        refine gapPick_isSome ⟨(r₁, r₂), ?_⟩
        rw [shareOf_eq hfC hfW, shareOf_eq hfC hfW]; exact h
      simpa using hs
    · simp

end Lift


/-! ## Part 2: What the last step of a stopped layout gives -/

section Records

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- Facts about the last step `t` of a layout record started at `start`. -/
structure LastFacts (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (start : EnclosedLevelInput n K k) (steps : List (ChildStep n K k)) (t : ChildStep n K k) :
    Prop where
  mem : t ∈ steps
  valid : t.input.Valid j₀ V
  sem : t.out.Sem C_w V t.input
  reader : ∀ a, t.input.reader a = start.reader a
  level : t.input.j = start.j
  cover : SetCover start.W_slot.toSet (listGrants steps) (outRest t.input.W_slot t.out)
  graph : t.input.G.edges ⊆ start.G.edges

theorem lastFacts {inp start : EnclosedLevelInput n K k} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp start steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) : LastFacts C_w j₀ V start steps t := by
  obtain ⟨s, rest, hsteps, hs⟩ := hrec.head
  subst hsteps hs
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsem : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have ht' : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
    exact (Option.some.inj ht).symm
  have hmem : t ∈ s :: rest := List.mem_of_getLast? ht
  have hfr := chain_frame s rest hch t hmem
  have hcov := chain_cover (C_w := C_w) (V := V) s rest hch hsem
  have hgr := (chain_graphs (C_w := C_w) (V := V) s rest hch hsem).1
  rw [← ht'] at hcov hgr
  exact ⟨hmem, (hrec.valid t hmem).1, hsem t hmem, hfr.2.2.2.2, hfr.1, hcov, hgr⟩

/-- Where a layout's pieces sit in the call: the child's slot and the reserve are held, and the
child's slot lies in the call's slot. -/
lemma childSlot_sub {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (a : Fin 2) :
    (st.layout a).child.W_slot.toSet ⊆ inp.W_slot.toSet := by
  have h := (SetCover.ofSlotCover (hst.cover a)).rest_subset
  refine (subset_slotListSet (List.mem_cons_self)).trans h

/-- **Lifting the discrepancy that ends a layout.** If the last child of the record returned a
discrepancy `D` on its slot, we lift it with `liftChildDiscrepancy`. Otherwise nothing. -/
noncomputable def liftRecordDiscrepancy (inp : EnclosedLevelInput n K k)
    (steps : List (ChildStep n K k)) : RWTree n (Option (EnclosedLevelOutcome k)) :=
  match steps.getLast? with
  | some t =>
      match t.out with
      | .discrepancy D _ _ => liftChildDiscrepancy inp D t.input.W_slot
      | _ => .pure none
  | none => .pure none

/-- **Soundness of the record lift**, in at most `3k` queries. -/
theorem liftRecordDiscrepancy_spec {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    RWTree.Spec V (fun o => ∀ out, o = some out → out.Sem C_w V inp) (3 * k)
      (liftRecordDiscrepancy inp steps) := by
  unfold liftRecordDiscrepancy
  split
  · rename_i t ht
    have hF := lastFacts hrec ht
    split
    · rename_i D i₁ i₂ hout
      have hs := hF.sem
      rw [hout] at hs
      have hcov := hF.cover
      rw [hout] at hcov
      have hWc : t.input.W_slot.toSet ⊆ inp.W_slot.toSet := by
        have h1 : TK.slotListSet [t.input.W_slot] ⊆ (st.layout a).child.W_slot.toSet :=
          hcov.rest_subset
        rw [TK.slotListSet_singleton] at h1
        exact h1.trans (childSlot_sub hst a)
      exact liftChildDiscrepancy_spec hinp (hs.1.trans hWc) hWc
    · exact .pure fun _ h => by cases h
  · exact .pure fun _ h => by cases h

/-- **Coverage of the record lift.** If the last child's slot is worth at least `F / 2` of the
call's slot to every row (as the first child's slot `W_a` is, by `DenseAuditExtValid.slot_share`),
a child discrepancy that ends the layout is always lifted. -/
theorem liftRecordDiscrepancy_some {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂)
    (hshare : ∀ r, F_slot k / 2 * inp.mval V r inp.W_slot.toSet ≤
      inp.mval V r t.input.W_slot.toSet) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) := by
  have hF := lastFacts hrec ht
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  set c := (st.layout a).child
  have hm : ∀ i (X : Set ℝ), t.input.mval V i X = inp.mval V (c.clsRep (c.cls i)) X := by
    intro i X
    simp only [EnclosedLevelInput.mval]
    rw [hF.reader i, ← reader_child_rep hst a i]
  rw [hm, hm, hm, hm] at hgap
  unfold liftRecordDiscrepancy
  rw [ht]
  dsimp only
  rw [hout]
  exact liftChildDiscrepancy_some hinp hDW _ _ (hshare _) hgap

/-- A layout whose only child returned a discrepancy on `W_a` is always lifted. -/
theorem liftRecordDiscrepancy_first {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {s : ChildStep n K k}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child [s]) {D : CakeSlot}
    {i₁ i₂ : Fin k} (hout : s.out = .discrepancy D i₁ i₂) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp [s]) := by
  have hs0 := first_step hrec
  refine liftRecordDiscrepancy_some hinp hst a hrec (t := s) rfl hout fun r => ?_
  rw [hs0]
  exact hext.slot_share a r

end Records

/-! ## Part 3: Reading a restored layout -/

section Read

variable {n K k : ℕ}

/-- Readings that restore a layout: the held pieces and the reserve in every reader, and the fresh
grants of every title in the title's readers. -/
structure RestoreObs (n k : ℕ) where
  tblH : CakeSlot → Fin n → ℝ
  fC : Fin n → ℝ
  tblF : Fin k → CakeSlot → Fin n → ℝ

/-- Read a restored layout (Appendix G.3, "Which endpoints have to be read?"). -/
noncomputable def readRestore (inp : EnclosedLevelInput n K k) (held : List CakeSlot)
    (C : Option CakeSlot) (fresh : Fin k → List CakeSlot) : RWTree n (RestoreObs n k) :=
  (evalTable (readerSet inp) held).bind fun tblH =>
    (TK.evalSlotListOnFinset C.toList (readerSet inp)).bind fun fC =>
      (runFin k fun l => evalTable (titleReaders inp l) (fresh l)).map fun tblF =>
        ⟨tblH, fC, tblF⟩

/-- The readings are exact. -/
def RestoreObs.OK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (held : List CakeSlot) (C : Option CakeSlot) (fresh : Fin k → List CakeSlot)
    (o : RestoreObs n k) : Prop :=
  (∀ S ∈ held, ∀ i, o.tblH S (inp.reader i) = inp.mval V i S.toSet) ∧
  (∀ i, o.fC (inp.reader i) = inp.mval V i (optSet C)) ∧
  (∀ l, ∀ S ∈ fresh l, ∀ i, (i, l) ∈ inp.G.edges → o.tblF l S (inp.reader i) = inp.mval V i S.toSet)

/-- Query count of `readRestore` when every title has at most `P` fresh grants. -/
noncomputable def restoreReadCost (inp : EnclosedLevelInput n K k) (H P : ℕ) : ℕ :=
  H * k + k + P * (k + inp.activeEdges.card)

theorem readRestore_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (held : List CakeSlot) (C : Option CakeSlot) (fresh : Fin k → List CakeSlot) {P : ℕ}
    (hP : ∀ l, (fresh l).length ≤ P) :
    RWTree.Spec V (RestoreObs.OK V inp held C fresh)
      (restoreReadCost inp held.length P) (readRestore inp held C fresh) := by
  have hH := (evalTable_spec V (readerSet inp) held).mono_budget
    (Nat.mul_le_mul_left held.length (readerSet_card inp))
  have hC := readOpt_spec V inp C
  have hF := spec_runFin (V := V) k
    (fun l (tbl : CakeSlot → Fin n → ℝ) =>
      ∀ S ∈ fresh l, ∀ r ∈ titleReaders inp l, tbl S r = (V r).val S.toSet)
    (fun l => (fresh l).length * (titleReaders inp l).card) _
    (fun l => evalTable_spec V _ (fresh l))
  have hFb : ∑ l : Fin k, (fresh l).length * (titleReaders inp l).card ≤
      P * (k + inp.activeEdges.card) := by
    calc ∑ l : Fin k, (fresh l).length * (titleReaders inp l).card
        ≤ ∑ l : Fin k, P * (titleReaders inp l).card :=
          Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hP l)
      _ = P * ∑ l : Fin k, (titleReaders inp l).card := by rw [Finset.mul_sum]
      _ ≤ P * (k + inp.activeEdges.card) :=
          Nat.mul_le_mul_left _ (sum_titleReaders_card_le inp)
  refine ((hH.bind fun tblH htblH => hC.bind fun fC hfC =>
    (hF.mono_budget hFb).map fun tblF htblF => ?_)).mono_budget (by unfold restoreReadCost; omega)
  refine ⟨fun S hS i => ?_, hfC, fun l S hS i hil => ?_⟩
  · exact htblH S hS _ (mem_readerSet inp i)
  · exact htblF l S hS _ (Finset.mem_image_of_mem _ ((inp.G.mem_readers).mpr hil))

/-! ### Values computed from the readings -/

/-- Reading of a held entry in row `i`. -/
noncomputable def hv (inp : EnclosedLevelInput n K k) (o : RestoreObs n k)
    (e : TK.WeightedSlot (Fin k)) (i : Fin k) : ℝ :=
  o.tblH e.slot (inp.reader i)

/-- Physical value of the held chart. -/
noncomputable def obsSE (inp : EnclosedLevelInput n K k) (E : List (TK.WeightedSlot (Fin k)))
    (o : RestoreObs n k) (i : Fin k) : ℝ :=
  (E.map fun e => hv inp o e i).sum

/-- Effective value of the held chart. -/
noncomputable def obsEV (inp : EnclosedLevelInput n K k) (E : List (TK.WeightedSlot (Fin k)))
    (o : RestoreObs n k) (i : Fin k) : ℝ :=
  (E.map fun e => TK.wslotResidual e * hv inp o e i).sum

/-- Promised refund of the held chart to title `l`. -/
noncomputable def obsRF (inp : EnclosedLevelInput n K k) (E : List (TK.WeightedSlot (Fin k)))
    (o : RestoreObs n k) (i l : Fin k) : ℝ :=
  (E.map fun e => e.refund l * hv inp o e i).sum

/-- Integral of the statistic on the held chart. -/
noncomputable def obsSI (inp : EnclosedLevelInput n K k) (E : List (TK.WeightedSlot (Fin k)))
    (o : RestoreObs n k) (i : Fin k) : ℝ :=
  (E.map fun e => TK.wslotResidual e * e.stat * hv inp o e i).sum

/-- Score of title `l` in row `i`: the fixed score, the recorded value `pre` of the older pieces,
and the readings of the fresh grants. -/
noncomputable def obsSC (inp : EnclosedLevelInput n K k) (pre : Fin k → Fin k → ℝ)
    (fresh : Fin k → List CakeSlot) (o : RestoreObs n k) (i l : Fin k) : ℝ :=
  inp.A_mod i l + pre i l + ((fresh l).map fun S => o.tblF l S (inp.reader i)).sum

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {E : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot} {fresh : Fin k → List CakeSlot}
  {o : RestoreObs n k}

lemma hv_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o) {e}
    (he : e ∈ E) (i : Fin k) : hv inp o e i = inp.mval V i e.slot.toSet :=
  ho.1 e.slot (List.mem_map_of_mem he) i

lemma obsSE_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    (i : Fin k) : obsSE inp E o i = inp.mval V i (TK.wslotSet E) := by
  unfold obsSE TK.wslotSet EnclosedLevelInput.mval
  rw [val_slotListSet_of_pw _ hpw, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e he => hv_eq ho he i)

lemma obsEV_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o) (i : Fin k) :
    obsEV inp E o i = TK.wslotEffVal (V (inp.reader i)) E := by
  unfold obsEV TK.wslotEffVal
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [hv_eq ho he i]; rfl)

lemma obsRF_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o) (i l : Fin k) :
    obsRF inp E o i l = TK.wslotRefundVal (V (inp.reader i)) E l := by
  unfold obsRF TK.wslotRefundVal
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [hv_eq ho he i]; rfl)

lemma obsSI_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o) (i : Fin k) :
    obsSI inp E o i = TK.wslotStatInt (V (inp.reader i)) E := by
  unfold obsSI TK.wslotStatInt
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [hv_eq ho he i]; rfl)

lemma obsSC_eq (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o)
    {fg old : Fin k → List CakeSlot} {pre : Fin k → Fin k → ℝ}
    (hsplit : ∀ l, fg l = old l ++ fresh l)
    (hpw : ∀ l, (fg l).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    (hpre : ∀ i l, (i, l) ∈ inp.G.edges → pre i l = inp.mval V i (TK.slotListSet (old l)))
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    obsSC inp pre fresh o i l = inp.score V fg i l := by
  unfold obsSC EnclosedLevelInput.score
  have h1 := hpw l
  rw [hsplit l] at h1 ⊢
  have hval := val_slotListSet_append (V (inp.reader i)) h1
  have hm : ((fresh l).map fun S => o.tblF l S (inp.reader i)).sum =
      ((fresh l).map fun S => (V (inp.reader i)).val S.toSet).sum :=
    congrArg List.sum (List.map_congr_left fun S hS => ho.2.2 l S hS i hil)
  rw [hm, hpre i l hil]
  unfold EnclosedLevelInput.mval
  rw [hval]
  ring

end Read

/-! ## Part 4: Keeping the child's outcome on a restored layout

`settleReserveOnHeld` needs the restored layout's bounds of `Proposal.OK` in the call's measures.
Rather than assume them, we read the restored layout and check them, as the audit of Appendix G.3
does with every kept outcome. The Lemma F.1 transfer analysis is what makes these checks pass in
the two regimes of Section F.5. It is not needed for soundness. -/

section Keep

variable {n K k : ℕ}

/-- The checks of a kept continuation (`Proposal.OK`, first case) on the scores `sc` and the tail
readings `tT`. The charge comes from the layout's stop (`ChargeAvail`). -/
def ContCheck (inp : EnclosedLevelInput n K k) (len : ℕ) (G' : BipOpenGraph (Fin k) (Fin k))
    (M' : Fin k ≃ Fin k) (sc : Fin k → Fin k → ℝ) (tT : Fin k → ℝ) : Prop :=
  G'.numEdges < inp.G.numEdges ∧
  (∀ i l, (i, l) ∈ G'.edges → sc i l - sc i (M' i) ≤
    (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) * tT i) ∧
  (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
    leadCoef K k inp.j * tT i ≤ sc i (M' i) - sc i b) ∧
  (¬ G'.IsElementary ∨ ChargeAvail inp len G')

/-- The checks of a kept account (`Proposal.OK`, second case) on the scores `sc`, the refunds
`rf`, and the effective and physical values `ev`, `sv` of the held chart. -/
def DivCheck (inp : EnclosedLevelInput n K k) (G_div : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (sc rf : Fin k → Fin k → ℝ) (ev sv : Fin k → ℝ) : Prop :=
  (∀ i l, (i, l) ∈ G_div.edges → (sc i l + rf i l) - (sc i (M i) + rf i (M i)) ≤
    3 / 4 * (a_tol TK.A_trial k inp.j / k) * ev i) ∧
  (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G_div.edges → ∃ w, (i, w) ∈ G_div.edges ∧
    leadCoef K k inp.j * sv i ≤ sc i w - sc i b)

open Classical in
/-- The kind of a kept account, chosen on the readings `ev` and `si` of the held chart: a graph
division, a measured division on two rows, or a null division. -/
noncomputable def chooseKind (G_div : BipOpenGraph (Fin k) (Fin k)) (ev si : Fin k → ℝ) :
    Option (EnclosedDivKind k) :=
  if ∀ i, 0 < ev i then
    if ¬ G_div.IsElementary then some .graph
    else if h : ∃ p : Fin k × Fin k, (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ |si p.1 / ev p.1 - si p.2 / ev p.2|
    then some (.measured h.choose.1 h.choose.2)
    else none
  else if (∃ i, ev i = 0) ∧ (∃ i, 0 < ev i) then some .null
  else none

open Classical in
/-- Keep the child's outcome on the readings, or nothing. -/
noncomputable def keepProp (inp : EnclosedLevelInput n K k) (len : ℕ) (pre : Fin k → Fin k → ℝ)
    (fresh : Fin k → List CakeSlot) (o : RestoreObs n k) : Proposal k → Option (Proposal k)
  | .cont T G' M' =>
      if ContCheck inp len G' M' (obsSC inp pre fresh o) (obsSE inp [plainSlot T] o) then
        some (.cont T G' M')
      else none
  | .div E G M _ =>
      if DivCheck inp G M (obsSC inp pre fresh o) (obsRF inp E o) (obsEV inp E o) (obsSE inp E o)
      then (chooseKind G (obsEV inp E o) (obsSI inp E o)).map fun kd => .div E G M kd
      else none

lemma keepProp_shape {inp : EnclosedLevelInput n K k} {len : ℕ} {pre : Fin k → Fin k → ℝ}
    {fresh : Fin k → List CakeSlot} {o : RestoreObs n k} {p p' : Proposal k}
    (h : keepProp inp len pre fresh o p = some p') :
    p'.held = p.held ∧ p'.graph = p.graph ∧ p'.matching = p.matching := by
  classical
  cases p with
  | cont T G' M' =>
      dsimp only [keepProp] at h
      split_ifs at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
  | div E G M kind =>
      dsimp only [keepProp] at h
      split_ifs at h
      obtain ⟨kd, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, rfl, rfl⟩

/-- The structural hypotheses of a restoration: the grants `fg = old ++ fresh` and the held chart
with the reserve cover the working slot, the older pieces have recorded values `pre`, the kept
outcome's graph and matching are the child's, and a continuation's stop pays for its charge. -/
structure RestoreHyp (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (len : ℕ) (fg old : Fin k → List CakeSlot) (pre : Fin k → Fin k → ℝ)
    (fresh : Fin k → List CakeSlot) (C : Option CakeSlot) (p : Proposal k) : Prop where
  cover : SlotCover inp.W_slot fg (p.held.map TK.WeightedSlot.slot ++ C.toList)
  held : HeldOK K inp.j p.held
  graph_sub : p.graph.edges ⊆ inp.G.edges
  matching : p.graph.IsPerfectMatching p.matching
  split : ∀ l, fg l = old l ++ fresh l
  pre_eq : ∀ i l, (i, l) ∈ inp.G.edges → pre i l = inp.mval V i (TK.slotListSet (old l))
  charge : ∀ T G' M', p = .cont T G' M' → ChargeAvail inp len G' →
    ∃ c, GlobalComplexity.trialW C_w K inp.j ≤ c ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' c

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {len : ℕ}
  {fg old : Fin k → List CakeSlot} {pre : Fin k → Fin k → ℝ} {fresh : Fin k → List CakeSlot}
  {C : Option CakeSlot} {p : Proposal k}

lemma RestoreHyp.held_pw (h : RestoreHyp C_w V inp len fg old pre fresh C p) :
    (p.held.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
  (List.pairwise_append.mp h.cover.rest_pw).1

lemma RestoreHyp.sc_eq (h : RestoreHyp C_w V inp len fg old pre fresh C p) {o : RestoreObs n k}
    (ho : RestoreObs.OK V inp (p.held.map TK.WeightedSlot.slot) C fresh o) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) : obsSC inp pre fresh o i l = inp.score V fg i l :=
  obsSC_eq ho h.split h.cover.grants_pw h.pre_eq hil

/-- A kind chosen on exact readings is valid. -/
lemma chooseKind_valid {E : List (TK.WeightedSlot (Fin k))} {G M : _} {kd : EnclosedDivKind k}
    {ev si : Fin k → ℝ} (hev : ∀ i, ev i = TK.wslotEffVal (V (inp.reader i)) E)
    (hsi : ∀ i, si i = TK.wslotStatInt (V (inp.reader i)) E)
    (h : chooseKind G ev si = some kd) :
    kd.Valid V inp ⟨fg, E, G, M⟩ := by
  classical
  have hev' : ∀ i, (⟨fg, E, G, M⟩ : EnclosedAccount k).effVal V inp i = ev i := fun i =>
    (hev i).symm
  have hmean : ∀ i, (⟨fg, E, G, M⟩ : EnclosedAccount k).effMean V inp i = si i / ev i := fun i => by
    unfold EnclosedAccount.effMean; rw [hev' i, hsi i]
  unfold chooseKind at h
  split_ifs at h with h1 h2 h3 h4
  · cases h
    refine ⟨fun a => by rw [hev']; exact h1 a, ?_⟩
    rw [hmean, hmean]
    exact h3.choose_spec
  · cases h
    exact ⟨fun a => by rw [hev']; exact h1 a, h2⟩
  · cases h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h4
    exact ⟨⟨a, by rw [hev']; exact ha⟩, ⟨b, by rw [hev']; exact hb⟩⟩

/-- **Soundness of the checks.** A kept outcome meets `Proposal.OK` in the call's measures. -/
theorem keepProp_ok (hk : 1 ≤ k) (h : RestoreHyp C_w V inp len fg old pre fresh C p)
    {o : RestoreObs n k} (ho : RestoreObs.OK V inp (p.held.map TK.WeightedSlot.slot) C fresh o)
    {p' : Proposal k} (hkeep : keepProp inp len pre fresh o p = some p') :
    p'.OK C_w V inp fg := by
  classical
  have hsc := fun {i l} (hil : (i, l) ∈ inp.G.edges) => h.sc_eq ho hil
  cases p with
  | cont T G' M' =>
      dsimp only [keepProp] at hkeep
      split_ifs at hkeep with hc
      cases hkeep
      have hsub : G'.edges ⊆ inp.G.edges := h.graph_sub
      have hM : G'.IsPerfectMatching M' := h.matching
      have ho' : RestoreObs.OK V inp ([plainSlot T].map TK.WeightedSlot.slot) C fresh o := ho
      have hpw' : ([plainSlot (k := k) T].map TK.WeightedSlot.slot).Pairwise
          fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := h.held_pw
      have hT : ∀ i, obsSE inp [plainSlot T] o i = inp.mval V i T.toSet := by
        intro i
        rw [obsSE_eq ho' hpw' i, wslotSet_plain]
      obtain ⟨hlt, hsh, hld, hch⟩ := hc
      refine ⟨hlt, fun i l hil => ?_, fun i b hb hb' => ?_, ?_⟩
      · have := hsh i l hil
        rw [hsc (hsub hil), hsc (hsub (hM i)), hT] at this
        exact this
      · have := hld i b hb hb'
        rw [hsc (hsub (hM i)), hsc hb, hT] at this
        exact this
      · rcases hch with hne | hav
        · exact Or.inl hne
        · exact Or.inr (h.charge T G' M' rfl hav)
  | div E G M kind =>
      dsimp only [keepProp] at hkeep
      split_ifs at hkeep with hc
      obtain ⟨kd, hkd, rfl⟩ := Option.map_eq_some_iff.mp hkeep
      have hsub : G.edges ⊆ inp.G.edges := h.graph_sub
      have hM : G.IsPerfectMatching M := h.matching
      have hheld : HeldOK K inp.j E := h.held
      have ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o := ho
      have hpw' : (E.map TK.WeightedSlot.slot).Pairwise
          fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := h.held_pw
      obtain ⟨hsh, hld⟩ := hc
      refine ⟨fun i => ?_, fun i b hb hb' => ?_, ?_⟩
      · have ha : 0 ≤ a_tol TK.A_trial k inp.j / k := by
          have : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
          positivity
        have hev0 := hheld.effVal_nonneg hk (V (inp.reader i))
        refine rowShortfall_le_of_forall (by positivity) fun l hl => ?_
        have := hsh i l hl
        rw [hsc (hsub hl), hsc (hsub (hM i)), obsRF_eq ho, obsRF_eq ho, obsEV_eq ho] at this
        unfold effScoreOf
        linarith
      · obtain ⟨w, hw, hlw⟩ := hld i b hb hb'
        refine ⟨w, hw, ?_⟩
        rw [hsc (hsub hw), hsc hb, obsSE_eq ho hpw'] at hlw
        exact hlw
      · exact chooseKind_valid (fun i => obsEV_eq ho i) (fun i => obsSI_eq ho i) hkd

open Classical in
/-- **Restoring a layout and settling its reserve** (Appendix G.3). We read the restored layout,
check the bank bound `N^{-2000} v_i(E ⊔ C) ≤ U_i` and the bounds of the kept outcome, and settle
the reserve with `settleReserveOnHeld`. When a check fails, we return nothing. -/
noncomputable def restoreAndSettle (inp : EnclosedLevelInput n K k) (len : ℕ)
    (fg : Fin k → List CakeSlot) (pre : Fin k → Fin k → ℝ) (fresh : Fin k → List CakeSlot)
    (C : Option CakeSlot) (p : Proposal k) : RWTree n (Option (EnclosedLevelOutcome k)) :=
  (readRestore inp (p.held.map TK.WeightedSlot.slot) C fresh).bind fun o =>
    if ∀ i, ypow k 2000 * (obsSE inp p.held o i + o.fC (inp.reader i)) ≤ obsEV inp p.held o i then
      match keepProp inp len pre fresh o p with
      | some p' => (settleReserveOnHeld inp ⟨fg, C, p', obsSE inp p.held o, obsSC inp pre fresh o⟩).map
          some
      | none => .pure none
    else .pure none

/-- The restored layout meets `RestoredOK` once the bank check and the checks of the kept outcome
pass on exact readings. -/
theorem restoredOK_of (hk : 1 ≤ k) (h : RestoreHyp C_w V inp len fg old pre fresh C p)
    {o : RestoreObs n k} (ho : RestoreObs.OK V inp (p.held.map TK.WeightedSlot.slot) C fresh o)
    (hbank : ∀ i, ypow k 2000 * (obsSE inp p.held o i + o.fC (inp.reader i)) ≤
      obsEV inp p.held o i)
    {p' : Proposal k} (hkeep : keepProp inp len pre fresh o p = some p') :
    RestoredOK C_w V inp ⟨fg, C, p', obsSE inp p.held o, obsSC inp pre fresh o⟩ := by
  obtain ⟨hh, hg, hm⟩ := keepProp_shape hkeep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, keepProp_ok hk h ho hkeep⟩
  · show SlotCover inp.W_slot fg (p'.held.map TK.WeightedSlot.slot ++ C.toList)
    rw [hh]; exact h.cover
  · show HeldOK K inp.j p'.held
    rw [hh]; exact h.held
  · show p'.graph.edges ⊆ inp.G.edges
    rw [hg]; exact h.graph_sub
  · show p'.graph.IsPerfectMatching p'.matching
    rw [hg, hm]; exact h.matching
  · intro i
    show obsSE inp p.held o i = inp.mval V i (TK.wslotSet p'.held)
    rw [hh]; exact obsSE_eq ho h.held_pw i
  · intro i l hil
    exact h.sc_eq ho hil
  · intro i
    show ypow k 2000 * (inp.mval V i (TK.wslotSet p'.held) + inp.mval V i (optSet C)) ≤
      TK.wslotEffVal (V (inp.reader i)) p'.held
    rw [hh, ← obsSE_eq ho h.held_pw i, ← ho.2.1 i, ← obsEV_eq ho i]
    exact hbank i

/-- **Soundness of the restoration.** Every outcome is verified, within the reading cost and the
settlement's `4k + 2 |activeEdges| + 1` queries. -/
theorem restoreAndSettle_spec {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (h : RestoreHyp C_w V inp len fg old pre fresh C p) {P : ℕ} (hP : ∀ l, (fresh l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
      (restoreReadCost inp p.held.length P + (4 * k + 2 * inp.activeEdges.card + 1))
      (restoreAndSettle inp len fg pre fresh C p) := by
  classical
  have hlev := levelFacts hinp hdense
  have hk := hlev.hk
  have hR := readRestore_spec V inp (p.held.map TK.WeightedSlot.slot) C fresh hP
  rw [List.length_map] at hR
  refine hR.bind fun o ho => ?_
  split_ifs with hbank
  · split
    · rename_i p' hkeep
      exact ((settleReserveOnHeld_sem hlev _ (restoredOK_of hk h ho hbank hkeep)).map
        fun out hout x hx => by cases hx; exact hout).mono_budget le_rfl
    · exact .pure fun _ hx => by cases hx
  · exact .pure fun _ hx => by cases hx

end Keep

/-! ## Part 5: Restoring a stopped layout of the preliminary stage -/

section Layout

variable {n K k : ℕ}

/-- The child outcome that a layout keeps: the last continuation's tail, or the last child's
unspent account. -/
def proposalOf : EnclosedLevelOutcome k → Option (Proposal k)
  | .continued _ T G' M' _ => some (.cont T G' M')
  | .earlyDivision acct kind => some (.div acct.E acct.G_div acct.M_acct kind)
  | _ => none

/-- Grants of the intact layout `a` after its children: everything placed at a title, including the
anchor host and the unshifted shell grants, and the child grants. -/
def layGrants (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k)) :
    Fin k → List CakeSlot :=
  fun l => (st.layout a).placed l ++ listGrants steps l

/-- The reserve of layout `a`. -/
def layReserve (st : DensePrelimState n K k) (a : Fin 2) : Option CakeSlot :=
  (st.layout a).reserve.head?

/-- **Restoring layout `a` and settling its reserve** (Appendix G.3). The kept outcome is the last
child's, the grants are those of the intact layout, and the older pieces have the readings
`placedVal` of the preliminary stage. -/
noncomputable def settleLayout (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (steps : List (ChildStep n K k)) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  match steps.getLast? with
  | some t =>
      match proposalOf t.out with
      | some p => restoreAndSettle inp steps.length (layGrants st a steps) (ext.placedVal a)
          (listGrants steps) (layReserve st a) p
      | none => .pure none
  | none => .pure none

lemma head?_toList {L : List CakeSlot} (h : L.length ≤ 1) : L.head?.toList = L := by
  match L, h with
  | [], _ => rfl
  | [S], _ => rfl

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- The stop of a layout that ends in a continuation pays for a continuation of the call
(Section 3.4(b)), as in the audit of Appendix G.3. -/
theorem record_charge (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) (hav : ChargeAvail inp steps.length G') :
    ∃ c, GlobalComplexity.trialW C_w K inp.j ≤ c ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' c := by
  have hF := lastFacts hrec ht
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hFeeds : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have ht' : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
    exact (Option.some.inj ht).symm
  have hcfr := hst.child_frame a
  have hcj := hst.child_j a
  have hlc : t.IsContinued := isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩
  have hret : t.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
  have hG'sub : G'.edges ⊆ inp.G.edges := by
    have h2 := retGraph_sub hF.sem
    rw [hret] at h2
    have h1 := hF.graph
    rw [hcfr.2.2.2] at h1
    exact h2.trans h1
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  rcases hav with hlen | hstop | hloss
  · rw [ht'] at hlc hret
    obtain ⟨c, hc, hpc⟩ := chain_charge s rest hFeeds hsems hlc
    rw [hret, hs0, hcfr.2.1, hcfr.2.2.1, hcfr.2.2.2] at hpc
    rw [hs0, hcj] at hc
    refine ⟨c, le_trans (le_of_eq ?_) hc, hpc⟩
    rw [hlen, GlobalComplexity.trialW_succ C_w K hj1]
    push_cast
    field_simp
    norm_num
  · exact continued_charge_of_event hCw le_rfl hG'sub
      (PhaseLeafEvent.levelStop hj1 hinp.j_le hstop)
  · refine continued_charge_of_event hCw le_rfl hG'sub
      (PhaseLeafEvent.cumLossStop hj1 hinp.j_le ?_)
    rw [embedToPhase_numEdges, embedToPhase_numEdges]
    exact hloss

/-- The structural hypotheses of the restoration of layout `a` hold. -/
theorem layout_restoreHyp (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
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
    exact record_charge hCw hinp hst a hrec ht hout hav
  · rw [hpc] at hp; cases hp
  · cases hp

/-- Held pieces of the last step of a record. -/
def heldLen (steps : List (ChildStep n K k)) : ℕ :=
  match steps.getLast? with
  | some t =>
      match proposalOf t.out with
      | some p => p.held.length
      | none => 0
  | none => 0

/-- **Soundness of the layout restoration.** Every outcome is verified. The queries are those of
the readings, with at most `P` child grants per title, and those of the settlement. -/
theorem settleLayout_spec (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
      (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleLayout inp st ext a steps) := by
  unfold settleLayout heldLen
  split
  · rename_i t ht
    split
    · rename_i p hp
      exact restoreAndSettle_spec hinp hdense
        (layout_restoreHyp hCw hinp hst hext a hres hrec ht hp) hP
    · exact .pure fun _ hx => by cases hx
  · exact .pure fun _ hx => by cases hx

end Layout

/-! ## Part 6: The budget, and when the restoration keeps the outcome -/

section Budget

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Query constant of the restoration with at most `H` held pieces and `P` child grants per title. -/
noncomputable def C_w_restore (H P : ℕ) : ℝ := ((H + P + 1 : ℕ) : ℝ) * C_w_f5

lemma restore_cost_le (H P : ℕ) :
    restoreReadCost inp H P + (4 * k + 2 * inp.activeEdges.card + 1) ≤
      (H + P + 1) * (40 * k + 8 * inp.activeEdges.card + 8) := by
  unfold restoreReadCost
  set a := inp.activeEdges.card
  have e : (H + P + 1) * (40 * k + 8 * a + 8) =
      40 * (H * k) + 8 * (H * a) + 8 * H + 40 * (P * k) + 8 * (P * a) + 8 * P + 40 * k +
        8 * a + 8 := by ring
  have e2 : P * (k + a) = P * k + P * a := by ring
  rw [e, e2]
  omega

/-- The level budget scales with `C_w`. -/
theorem queries_le_scaled {C_w : ℝ} {m : ℕ} (hm : 1 ≤ m) (hCw : (m : ℝ) * C_w_f5 ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ}
    (hq : q ≤ m * (40 * k + 8 * inp.activeEdges.card + 8)) :
    (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have h1 := f5_queries_le (C_w := C_w_f5) le_rfl hinp hdense
    (q := 40 * k + 8 * inp.activeEdges.card + 8) le_rfl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : levelWorkBudget ((m : ℝ) * C_w_f5) K inp.j = m * levelWorkBudget C_w_f5 K inp.j := by
    unfold levelWorkBudget; ring
  have hmono : levelWorkBudget ((m : ℝ) * C_w_f5) K inp.j ≤ levelWorkBudget C_w K inp.j := by
    unfold levelWorkBudget
    have : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (128 : ℝ) ^ (4 * (inp.j - 1)) := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hCw this
  have hq' : (q : ℝ) ≤ m * ((40 * k + 8 * inp.activeEdges.card + 8 : ℕ) : ℝ) := by
    exact_mod_cast hq
  calc (q : ℝ) ≤ m * ((40 * k + 8 * inp.activeEdges.card + 8 : ℕ) : ℝ) := hq'
    _ ≤ m * ((15 / 64 : ℝ) * levelWorkBudget C_w_f5 K inp.j) :=
        mul_le_mul_of_nonneg_left h1 hm0.le
    _ = (15 / 64 : ℝ) * levelWorkBudget ((m : ℝ) * C_w_f5) K inp.j := by rw [hB]; ring
    _ ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by linarith

end Budget

section Regimes

variable {n K k : ℕ}

/-- On an inherited chart, the effective value is at least `N^{-84}` of the physical value. -/
lemma held_effVal_ge {K j : ℕ} {E : List (TK.WeightedSlot (Fin k))} (h : HeldOK K j E)
    (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) :
    ypow k 84 * v.val (TK.wslotSet E) ≤ TK.wslotEffVal v E := by
  have := (TK.wslotEffVal_bounds v hpw (r_star := (N_prec k)⁻¹ ^ TK.c_r_trial) h.residual_floor
    (fun e he => residual_le_one (h.refund_nonneg e he))).1
  rwa [floor_eq] at this

/-- **The significant-tail regime** (Section F.5): if the held chart keeps a share `e ≥ N^{-996}`
of the bank `E ⊔ C` in every row, the bank bound of the restoration holds. -/
theorem bank_significant {E : List (TK.WeightedSlot (Fin k))} {K j : ℕ} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {c e : ℝ} (he : ypow k 996 ≤ e) (hc : 0 ≤ c)
    (hsig : e * (v.val (TK.wslotSet E) + c) ≤ v.val (TK.wslotSet E)) :
    ypow k 2000 * (v.val (TK.wslotSet E) + c) ≤ TK.wslotEffVal v E :=
  bank_of_significant hk he (v.val_nonneg _) hc le_rfl (by simpa using hsig)
    (held_effVal_ge h v hpw)

/-- **The small-crop regime** (Section F.5): a reserve at most twice the crop demand `D`, with
`D Δ ≤ 2 d_* U` and `Δ ≥ θ / 2`, keeps the bank bound of the restoration. -/
theorem bank_smallCrops {E : List (TK.WeightedSlot (Fin k))} {K j : ℕ} (h : HeldOK K j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {c D Δ : ℝ} (hD : 0 ≤ D) (hcD : c ≤ 2 * D)
    (hDΔ : D * Δ ≤ 2 * dStar k * TK.wslotEffVal v E) (hΔ : θf k / 2 ≤ Δ) :
    ypow k 2000 * (v.val (TK.wslotSet E) + c) ≤ TK.wslotEffVal v E :=
  bank_of_smallCrops hk (held_effVal_nonneg h hk v) hD hcD hDΔ hΔ (held_effVal_ge h v hpw)

end Regimes

/-! ## Part 7: The two settlements of Section F.5, and their coverage -/

section Settle

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

lemma reserve_len_le {inp : EnclosedLevelInput n K k} {ready : OracleDenseC2Prelim.C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (a : Fin 2) : (ready.st.layout a).reserve.length ≤ 1 := by
  rw [hready.reserve_eq a]
  split_ifs <;> simp

lemma restoreReadCost_mono (inp : EnclosedLevelInput n K k) {H H' : ℕ} (h : H ≤ H') (P : ℕ) :
    restoreReadCost inp H P ≤ restoreReadCost inp H' P := by
  unfold restoreReadCost
  have := Nat.mul_le_mul_right k h
  omega

/-- **Restoring a stopped layout of the preliminary stage and settling its reserve.** Every
outcome is verified, within `(15/64) levelWorkBudget C_w K j` queries when the layout has at most
`H` held pieces and `P` child grants per title and `C_w ≥ (H + P + 1) C_w_f5`. -/
theorem settleLayout_full_spec {H P : ℕ} (hCw : C_w_restore H P ≤ C_w)
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {ready : OracleDenseC2Prelim.C2PrelimReady n K k} (hready : ready.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout a).child steps)
    (hH : heldLen steps ≤ H) (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
        (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
        (settleLayout inp ready.st ready.ext a steps) ∧
      ((restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
        (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hC0 : 0 ≤ C_w := le_trans (by unfold C_w_restore C_w_f5; positivity) hCw
  refine ⟨settleLayout_spec hC0 hinp hdense hready.st_valid hready.ext_valid a
    (reserve_len_le hready a) hrec hP, ?_⟩
  refine queries_le_scaled (m := H + P + 1) (by omega) (by unfold C_w_restore at hCw; exact hCw)
    hinp hdense ?_
  exact le_trans (Nat.add_le_add_right (restoreReadCost_mono inp hH P) _) (restore_cost_le H P)

/-- **Settling after passed boundary shifts with a significant held tail** (Sections F.5 and G.3).
The retained layout `dst` is restored intact: the anchor host and the unshifted shell grants are
back among its placed pieces, with its reserve and the child's held chart. -/
theorem settleSignificantTail_spec {H P : ℕ} (hCw : C_w_restore H P ≤ C_w)
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {ready : OracleDenseC2Prelim.C2PrelimReady n K k} (hready : ready.Valid j₀ V inp) (dst : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout dst).child steps)
    (hH : heldLen steps ≤ H) (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
        (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
        (settleLayout inp ready.st ready.ext dst steps) ∧
      ((restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
        (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
  settleLayout_full_spec hCw hinp hdense hready dst hrec hH hP

/-- **Settling after a failed boundary shift with small crops** (Sections F.5 and G.3). The
two-crop account of Section F.5 lives on the source layout `src`, so we restore `src` intact: the
crops return to the two hosts, which go back to the depot with their home backups. -/
theorem settleSmallCrops_spec {H P : ℕ} (hCw : C_w_restore H P ≤ C_w)
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {ready : OracleDenseC2Prelim.C2PrelimReady n K k} (hready : ready.Valid j₀ V inp) (src : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout src).child steps)
    (hH : heldLen steps ≤ H) (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
        (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
        (settleLayout inp ready.st ready.ext src steps) ∧
      ((restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
        (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
  settleLayout_full_spec hCw hinp hdense hready src hrec hH hP

/-! ### Coverage: what the transfer analysis has to give -/

/-- The bounds that the checks of a kept outcome test, in the call's measures. This is what the
Lemma F.1 transfer analysis must establish in the regimes of Section F.5. -/
def KeepOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (len : ℕ)
    (fg : Fin k → List CakeSlot) : Proposal k → Prop
  | .cont T G' M' => ContCheck inp len G' M' (inp.score V fg) fun i => inp.mval V i T.toSet
  | .div E G M _ =>
      DivCheck inp G M (inp.score V fg) (fun i l => TK.wslotRefundVal (V (inp.reader i)) E l)
        (fun i => TK.wslotEffVal (V (inp.reader i)) E) (fun i => inp.mval V i (TK.wslotSet E)) ∧
      (chooseKind G (fun i => TK.wslotEffVal (V (inp.reader i)) E)
        (fun i => TK.wslotStatInt (V (inp.reader i)) E)).isSome

variable {inp : EnclosedLevelInput n K k} {len : ℕ} {fg old : Fin k → List CakeSlot}
  {pre : Fin k → Fin k → ℝ} {fresh : Fin k → List CakeSlot} {C : Option CakeSlot} {p : Proposal k}

lemma contCheck_congr {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k}
    (hsub : G'.edges ⊆ inp.G.edges) (hM : G'.IsPerfectMatching M')
    {sc sc' : Fin k → Fin k → ℝ} (hsc : ∀ i l, (i, l) ∈ inp.G.edges → sc i l = sc' i l)
    {tT tT' : Fin k → ℝ} (ht : ∀ i, tT i = tT' i) (h : ContCheck inp len G' M' sc' tT') :
    ContCheck inp len G' M' sc tT := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun i l hil => ?_, fun i b hb hb' => ?_, h4⟩
  · rw [hsc i l (hsub hil), hsc i (M' i) (hsub (hM i)), ht]; exact h2 i l hil
  · rw [hsc i (M' i) (hsub (hM i)), hsc i b hb, ht]; exact h3 i b hb hb'

lemma divCheck_congr {G : BipOpenGraph (Fin k) (Fin k)} {M : Fin k ≃ Fin k}
    (hsub : G.edges ⊆ inp.G.edges) (hM : G.IsPerfectMatching M)
    {sc sc' rf rf' : Fin k → Fin k → ℝ} (hsc : ∀ i l, (i, l) ∈ inp.G.edges → sc i l = sc' i l)
    (hrf : ∀ i l, rf i l = rf' i l) {ev ev' sv sv' : Fin k → ℝ} (hev : ∀ i, ev i = ev' i)
    (hsv : ∀ i, sv i = sv' i) (h : DivCheck inp G M sc' rf' ev' sv') :
    DivCheck inp G M sc rf ev sv := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i l hil => ?_, fun i b hb hb' => ?_⟩
  · rw [hsc i l (hsub hil), hsc i (M i) (hsub (hM i)), hrf, hrf, hev]; exact h1 i l hil
  · obtain ⟨w, hw, hlw⟩ := h2 i b hb hb'
    refine ⟨w, hw, ?_⟩
    rw [hsc i w (hsub hw), hsc i b hb, hsv]; exact hlw

/-- On exact readings, the checks keep every outcome that meets `KeepOK`. -/
theorem keepProp_isSome (h : RestoreHyp C_w V inp len fg old pre fresh C p) {o : RestoreObs n k}
    (ho : RestoreObs.OK V inp (p.held.map TK.WeightedSlot.slot) C fresh o)
    (hok : KeepOK V inp len fg p) : (keepProp inp len pre fresh o p).isSome := by
  classical
  have hsc := fun i l (hil : (i, l) ∈ inp.G.edges) => h.sc_eq ho hil
  cases p with
  | cont T G' M' =>
      have ho' : RestoreObs.OK V inp ([plainSlot T].map TK.WeightedSlot.slot) C fresh o := ho
      have hpw' : ([plainSlot (k := k) T].map TK.WeightedSlot.slot).Pairwise
          fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := h.held_pw
      have hc : ContCheck inp len G' M' (obsSC inp pre fresh o) (obsSE inp [plainSlot T] o) :=
        contCheck_congr (tT := obsSE inp [plainSlot T] o) (sc := obsSC inp pre fresh o)
          h.graph_sub h.matching hsc
          (fun i => by rw [obsSE_eq ho' hpw' i, wslotSet_plain]) hok
      dsimp only [keepProp]
      split_ifs
      · rfl
  | div E G M kind =>
      have ho' : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o := ho
      have hpw' : (E.map TK.WeightedSlot.slot).Pairwise
          fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := h.held_pw
      obtain ⟨hd, hkind⟩ := hok
      have hc : DivCheck inp G M (obsSC inp pre fresh o) (obsRF inp E o) (obsEV inp E o)
          (obsSE inp E o) :=
        divCheck_congr h.graph_sub h.matching hsc (fun i l => obsRF_eq ho' i l)
          (fun i => obsEV_eq ho' i) (fun i => obsSE_eq ho' hpw' i) hd
      have hev : obsEV inp E o = fun i => TK.wslotEffVal (V (inp.reader i)) E :=
        funext fun i => obsEV_eq ho' i
      have hsi : obsSI inp E o = fun i => TK.wslotStatInt (V (inp.reader i)) E :=
        funext fun i => obsSI_eq ho' i
      dsimp only [keepProp]
      split_ifs
      rw [hev, hsi]
      obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp hkind
      rw [hkd]
      rfl

/-- **Coverage of the restoration.** If the bank bound holds and the kept outcome meets `KeepOK`,
the restoration returns an outcome. -/
theorem restoreAndSettle_isSome {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (h : RestoreHyp C_w V inp len fg old pre fresh C p) {P : ℕ} (hP : ∀ l, (fresh l).length ≤ P)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) + inp.mval V i (optSet C)) ≤
      TK.wslotEffVal (V (inp.reader i)) p.held)
    (hok : KeepOK V inp len fg p) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp p.held.length P + (4 * k + 2 * inp.activeEdges.card + 1))
      (restoreAndSettle inp len fg pre fresh C p) := by
  classical
  have hlev := levelFacts hinp hdense
  have hk := hlev.hk
  have hR := readRestore_spec V inp (p.held.map TK.WeightedSlot.slot) C fresh hP
  rw [List.length_map] at hR
  refine hR.bind fun o ho => ?_
  have hb : ∀ i, ypow k 2000 * (obsSE inp p.held o i + o.fC (inp.reader i)) ≤
      obsEV inp p.held o i := by
    intro i
    rw [obsSE_eq ho h.held_pw i, ho.2.1 i, obsEV_eq ho i]
    exact hbank i
  split_ifs
  obtain ⟨p', hkeep⟩ := Option.isSome_iff_exists.mp (keepProp_isSome h ho hok)
  rw [hkeep]
  exact ((settleReserveOnHeld_sem hlev _ (restoredOK_of hk h ho hb hkeep)).map
    (postB := fun res : Option (EnclosedLevelOutcome k) => res.isSome) fun _ _ => rfl).mono_budget
    le_rfl

end Settle

section SettleCover

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- **Coverage of the layout restoration.** If the last child's outcome meets `KeepOK` for the
intact grants and the bank bound holds on its held chart and the layout's reserve (as in the
regimes `bank_significant` and `bank_smallCrops`), the restoration returns an outcome. -/
theorem settleLayout_isSome (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {p : Proposal k} (hp : proposalOf t.out = some p)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) +
      inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) p.held)
    (hok : KeepOK V inp steps.length (layGrants st a steps) p) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleLayout inp st ext a steps) := by
  have hh : heldLen steps = p.held.length := by
    unfold heldLen; rw [ht]; dsimp only; rw [hp]
  rw [hh]
  unfold settleLayout
  rw [ht]
  dsimp only
  rw [hp]
  exact restoreAndSettle_isSome hinp hdense (layout_restoreHyp hCw hinp hst hext a hres hrec ht hp)
    hP hbank hok

end SettleCover

/-! ## Part 8: The transfer probe with the price floor

Section F.5 funds `D̂_i = max {D_i, b_i, p_i}`, where `b_i` is the one-sided error from compressing
old scores (Appendix D) and `p_i` an auxiliary demand. `OracleDenseG3Restore.Probe.demand` keeps
only the transfer error, so a positive `b_i` cannot be funded by `probeDemand`. The probe below
adds the floor `b` to the demands. A floor that passes the price test of Section D.2 never needs
the discrepancy exit, since it fits the anchor by itself. -/

section ProbeFloor

variable {n K k : ℕ}

/-- A transfer probe with a demand floor `b` (the price error `b_i`, or `max {b_i, p_i}`). -/
structure FloorProbe (k : ℕ) where
  P : Probe k
  b : Fin k → ℝ

/-- The demands `D̂_i = max {b_i, max 0 te_i}`. -/
noncomputable def FloorProbe.demand (Q : FloorProbe k) : Fin k → ℝ :=
  fun i => max (Q.b i) (Q.P.demand i)

/-- Lemma F.1 for the probe's lists, with the multiplier `Ktax`. -/
structure ProbeListOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (Ktax : ℝ)
    (P : Probe k) (Plist : ℝ) (Lp : ℕ) : Prop where
  wv_eq : ∀ i, P.wv i = inp.mval V i inp.W_slot.toSet
  plus_pw : ∀ i, (P.plus i).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet
  minus_pw : ∀ i, (P.minus i).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet
  plus_sub : ∀ i, ∀ S ∈ P.plus i, S.toSet ⊆ inp.W_slot.toSet
  minus_sub : ∀ i, ∀ S ∈ P.minus i, S.toSet ⊆ inp.W_slot.toSet
  plus_len : ∀ i, (P.plus i).length ≤ Lp
  minus_len : ∀ i, (P.minus i).length ≤ Lp
  transfer : ∀ i, P.te i ≤ Plist * inp.mval V i inp.W_slot.toSet *
    (|disc V inp (P.rch i) i (P.plus i)| + |disc V inp (P.rch i) i (P.minus i)|)
  Plist_pos : 0 < Plist
  Ktax_pos : 0 < Ktax
  const : 400 * (k : ℝ) * Ktax * Plist * Lp * ypow k 18000 ≤ Fm k

/-- Hypotheses of the probe with a floor: Lemma F.1 on the lists, the facts of Section F.5 for the
recorded demands, and a floor that passed the price test of Section D.2. -/
structure FloorProbeOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d₀ : F5Data k) (Q : FloorProbe k) (Plist : ℝ) (Lp : ℕ) : Prop where
  lists : ProbeListOK V inp d₀.Ktax Q.P Plist Lp
  base : F5Base V inp (withDemand d₀ Q.demand)
  b_nonneg : ∀ i, 0 ≤ Q.b i
  b_fit : ∀ i, d₀.Ktax * Q.b i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)

/-- The probe's search for a discrepant slot needs only Lemma F.1 on the lists. -/
theorem probeSearch_spec_lists {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) {Ktax : ℝ} {P : Probe k}
    {Plist : ℝ} {Lp : ℕ} (hP : ProbeListOK V inp Ktax P Plist Lp) (i : Fin k)
    (hfail : Fm k * P.wv i / (200 * k) < Ktax * P.demand i) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (6 * Lp) (probeSearch inp P i) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKt : 0 < Ktax := hP.Ktax_pos
  have hF := Fm_pos hk
  have hq2 : 0 < 200 * (k : ℝ) * Ktax * Plist :=
    mul_pos (mul_pos (by positivity) hKt) hP.Plist_pos
  have hq4 : 0 < 400 * (k : ℝ) * Ktax * Plist :=
    mul_pos (mul_pos (by positivity) hKt) hP.Plist_pos
  set r := P.rch i with hr
  have hwi : 0 < inp.mval V i inp.W_slot.toSet := hinp.mval_pos i
  have hte : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) < Ktax * P.te i := by
    rw [← hP.wv_eq i]
    have h0 : 0 < Fm k * P.wv i / (200 * k) := by
      rw [hP.wv_eq i]; exact div_pos (mul_pos hF hwi) (by positivity)
    unfold Probe.demand at hfail
    rcases le_total (P.te i) 0 with h | h
    · rw [max_eq_left h] at hfail; linarith
    · rw [max_eq_right h] at hfail; exact hfail
  set dp := disc V inp r i (P.plus i) with hdp
  set dm := disc V inp r i (P.minus i) with hdm
  have hsum : Fm k / (200 * k * Ktax * Plist) < |dp| + |dm| := by
    have ht := hP.transfer i
    have hPl := hP.Plist_pos
    rw [div_lt_iff₀ hq2]
    have h1 : Fm k * inp.mval V i inp.W_slot.toSet <
        200 * k * Ktax * (Plist * inp.mval V i inp.W_slot.toSet * (|dp| + |dm|)) := by
      have h2 := mul_le_mul_of_nonneg_left ht hKt.le
      rw [div_lt_iff₀ (by positivity)] at hte
      nlinarith
    have h3 : Fm k * inp.mval V i inp.W_slot.toSet <
        (200 * k * Ktax * Plist * (|dp| + |dm|)) * inp.mval V i inp.W_slot.toSet := by
      linarith
    nlinarith
  have hpair : ∀ q : Fin k, inp.reader q ∈ pairReaders inp P i → ∀ L : List CakeSlot,
      (L.Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet) →
      ∀ f : Fin n → ℝ, (∀ x ∈ pairReaders inp P i, f x = (L.map fun S => (V x).val S.toSet).sum) →
        f (inp.reader q) = inp.mval V q (TK.slotListSet L) := by
    intro q hq L hL f hf
    rw [hf _ hq]; exact (val_slotListSet_of_pw _ hL).symm
  have hmi : inp.reader i ∈ pairReaders inp P i := by simp [pairReaders]
  have hmr : inp.reader r ∈ pairReaders inp P i := by simp [pairReaders, hr]
  refine RWTree.Spec.mono_budget (q₁ := (P.plus i).length * 2 + ((P.minus i).length * 2 + 2 * Lp))
    ?_ (by have := hP.plus_len i; have := hP.minus_len i; omega)
  unfold probeSearch
  refine ((TK.evalSlotListOnFinset_spec V (P.plus i) (pairReaders inp P i)).mono_budget
    (Nat.mul_le_mul_left _ (pairReaders_card inp P i))).bind fun fp hfp => ?_
  refine ((TK.evalSlotListOnFinset_spec V (P.minus i) (pairReaders inp P i)).mono_budget
    (Nat.mul_le_mul_left _ (pairReaders_card inp P i))).bind fun fm hfm => ?_
  have hfpi := hpair i hmi _ (hP.plus_pw i) fp hfp
  have hfpr := hpair r hmr _ (hP.plus_pw i) fp hfp
  have hfmi := hpair i hmi _ (hP.minus_pw i) fm hfm
  have hfmr := hpair r hmr _ (hP.minus_pw i) fm hfm
  have hchoice : ∀ (L : List CakeSlot), (L = P.plus i ∨ L = P.minus i) →
      Fm k / (400 * k * Ktax * Plist) < |disc V inp r i L| →
      RWTree.Spec V (fun out => out.Sem C_w V inp) (2 * Lp)
        ((TK.bestDiscrepantSlot (inp.reader i) (inp.reader r) (P.wv i) (P.wv r) L).map
          fun res => EnclosedLevelOutcome.discrepancy res.1 r i) := by
    intro L hL hgap
    have hpw : L.Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := by
      rcases hL with rfl | rfl
      · exact hP.plus_pw i
      · exact hP.minus_pw i
    have hsub : ∀ S ∈ L, S.toSet ⊆ inp.W_slot.toSet := by
      rcases hL with rfl | rfl
      · exact hP.plus_sub i
      · exact hP.minus_sub i
    have hlen : L.length ≤ Lp := by
      rcases hL with rfl | rfl
      · exact hP.plus_len i
      · exact hP.minus_len i
    have he : 0 < |disc V inp r i L| := lt_of_le_of_lt (div_nonneg hF.le hq4.le) hgap
    have hs := TK.singleSlotOfDiscrepantPiece_spec V (inp.reader i) (inp.reader r) (P.wv i)
      (P.wv r) L hpw he (by rw [hP.wv_eq i, hP.wv_eq r]; exact le_of_eq rfl)
    refine (RWTree.Spec.map hs fun res hres => ?_).mono_budget (Nat.mul_le_mul_left 2 hlen)
    obtain ⟨hmem, -, -, -, hres⟩ := hres
    refine ⟨hsub _ hmem, ?_⟩
    rw [hP.wv_eq i, hP.wv_eq r] at hres
    have hne : L ≠ [] := by
      rintro rfl
      simp only [disc, TK.slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty,
        zero_div, sub_self, abs_zero, lt_self_iff_false] at he
    have hlen0 : (0 : ℝ) < L.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
    have hlenR : (L.length : ℝ) ≤ Lp := by exact_mod_cast hlen
    rw [disc_eq]
    refine le_trans ?_ hres
    rw [le_div_iff₀ hlen0]
    have hc := hP.const
    have hPl := hP.Plist_pos
    have hy := (ypow_pos hk 18000).le
    have h1 : ypow k 18000 * L.length ≤ ypow k 18000 * Lp := mul_le_mul_of_nonneg_left hlenR hy
    have hq : 0 < 400 * k * Ktax * Plist := hq4
    rw [div_lt_iff₀ hq] at hgap
    have h2 : (400 * k * Ktax * Plist) * (ypow k 18000 * Lp) ≤
        (400 * k * Ktax * Plist) * |disc V inp r i L| := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hq
    have e : |disc V inp r i L| = |inp.mval V r (TK.slotListSet L) / inp.mval V r inp.W_slot.toSet -
        inp.mval V i (TK.slotListSet L) / inp.mval V i inp.W_slot.toSet| := rfl
    linarith
  split_ifs with hcmp
  · rw [hfpi, hfpr, hfmi, hfmr, hP.wv_eq i, hP.wv_eq r] at hcmp
    refine hchoice (P.plus i) (Or.inl rfl) ?_
    have : |dm| ≤ |dp| := hcmp
    rw [div_lt_iff₀ hq4]
    rw [div_lt_iff₀ hq2] at hsum
    nlinarith
  · rw [hfpi, hfpr, hfmi, hfmr, hP.wv_eq i, hP.wv_eq r] at hcmp
    refine hchoice (P.minus i) (Or.inr rfl) ?_
    have : |dp| < |dm| := lt_of_not_ge hcmp
    rw [div_lt_iff₀ hq4]
    rw [div_lt_iff₀ hq2] at hsum
    nlinarith

open Classical in
/-- **The transfer probe with the price floor.** A funded transfer error above
`F σ_i(W) / (200 k)` is narrowed to a discrepancy. Otherwise the demands are `max {b_i, te_i⁺}`. -/
noncomputable def probeDemandFloor (inp : EnclosedLevelInput n K k) (d₀ : F5Data k)
    (Q : FloorProbe k) : RWTree n (ProbeResult k) :=
  if h : ∃ i, Fm k * Q.P.wv i / (200 * k) < d₀.Ktax * Q.P.demand i then
    (probeSearch inp Q.P h.choose).map .done
  else .pure (.data (withDemand d₀ Q.demand))

/-- **Part 1 of Appendix G.3 with the price floor.** The probe asks at most `6 Lp` queries, and
returns a verified discrepancy or data that meet `F5Hyp`. -/
theorem probeDemandFloor_spec {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) {d₀ : F5Data k}
    {Q : FloorProbe k} {Plist : ℝ} {Lp : ℕ} (hQ : FloorProbeOK V inp d₀ Q Plist Lp) :
    RWTree.Spec V (fun res => res.Sem C_w V inp) (6 * Lp) (probeDemandFloor inp d₀ Q) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKt := hQ.lists.Ktax_pos
  unfold probeDemandFloor
  split_ifs with h
  · exact RWTree.Spec.map (probeSearch_spec_lists hinp hQ.lists h.choose h.choose_spec)
      fun out hout => hout
  · push Not at h
    refine .pure (hQ.base.toHyp hk (fun a => ?_) fun a => ?_)
    · show 0 ≤ max (Q.b a) (Q.P.demand a)
      exact le_trans (hQ.b_nonneg a) (le_max_left _ _)
    · show d₀.Ktax * max (Q.b a) (Q.P.demand a) ≤ _
      have hF := (Fm_pos hk).le
      have hW := mval_nonneg (V := V) (inp := inp) a inp.W_slot.toSet
      have h2 : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
          Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
        div_le_div_of_nonneg_left (mul_nonneg hF hW) (by positivity) (by linarith)
      have h1 := h a
      rw [hQ.lists.wv_eq a] at h1
      rw [mul_max_of_nonneg _ _ hKt.le]
      exact max_le ((hQ.b_fit a).trans h2) (h1.trans h2)

end ProbeFloor

/-! ## Part 9: The source layout with the hosts at the titles of Lemma A.2

After a failed boundary shift, Lemma A.2 chooses titles `lR` and `lQ` for the anchor host `A` and
the retained layout's shell `T`, which the source layout holds whole at the depot. We move `A` to
`lR` and `T` to `lQ`, and in exchange we move the home backups `B₀ lR` and `B₁ lQ` to the depot.
`srcRestOf` gives the remaining grants, so that `hostPart [A] [T] lR lQ l ++ srcRestOf .. lR lQ l` are
the grants of the source layout with the hosts at `lR` and `lQ` (the shape of `F5Data.srcGrants`).
They cover the working slot for every placement (`swap_cover`), and a row's shortfall grows by at
most four times the row's interchange error of the hosts and the backups (`swap_shortfall_le`),
which the stock diameter of Section C.2 bounds. -/

section Swap

open Classical

variable {k : ℕ}

/-- Move the piece `Y` from title `a` to title `b`. -/
noncomputable def movePiece (Y : CakeSlot) (a b : Fin k) (g : Fin k → List CakeSlot) : Fin k → List CakeSlot :=
  fun l => if a = b then g l else if l = a then (g l).erase Y else if l = b then Y :: g l else g l

lemma pw_erase_disj {L : List CakeSlot} {Y : CakeSlot} (hY : Y ∈ L) (hpw : PwDisj L) :
    ∀ S ∈ L.erase Y, Disjoint Y.toSet S.toSet := by
  have hp := List.perm_cons_erase hY
  have h2 : PwDisj (Y :: L.erase Y) := (hp.pairwise_iff (fun h => Disjoint.symm h)).mp hpw
  exact (List.pairwise_cons.mp h2).1

lemma slotListSet_erase_union {L : List CakeSlot} {Y : CakeSlot} (hY : Y ∈ L) :
    TK.slotListSet L = Y.toSet ∪ TK.slotListSet (L.erase Y) := by
  rw [slotListSet_perm (List.perm_cons_erase hY), TK.slotListSet_cons]

lemma slotListSet_erase_sub (L : List CakeSlot) (Y : CakeSlot) :
    TK.slotListSet (L.erase Y) ⊆ TK.slotListSet L :=
  slotListSet_subset_iff.mpr fun _ hS => subset_slotListSet ((List.erase_sublist).subset hS)

/-- Moving one piece between titles keeps a cover. -/
theorem cover_move {X : Set ℝ} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SetCover X g rest) {Y : CakeSlot} {a b : Fin k} (hY : Y ∈ g a) :
    SetCover X (movePiece Y a b g) rest := by
  classical
  by_cases hab : a = b
  · have : movePiece Y a b g = g := funext fun l => by simp [movePiece, hab]
    rw [this]; exact h
  have hYa : Y.toSet ⊆ TK.slotListSet (g a) := subset_slotListSet hY
  -- an upper bound for the set of each title after the move
  let U : Fin k → Set ℝ := fun l =>
    (TK.slotListSet (g l) \ Y.toSet) ∪ (if l = b then Y.toSet else ∅)
  have hYl : ∀ l, l ≠ a → Disjoint Y.toSet (TK.slotListSet (g l)) := fun l hl =>
    (h.grants_disj (Ne.symm hl)).mono_left hYa
  have hsub : ∀ l, TK.slotListSet (movePiece Y a b g l) ⊆ U l := by
    intro l
    simp only [movePiece, hab, ite_false]
    split_ifs with h1 h2
    · subst h1
      refine slotListSet_subset_iff.mpr fun S hS => ?_
      intro x hx
      refine Or.inl ⟨subset_slotListSet ((List.erase_sublist).subset hS) hx, fun hxY => ?_⟩
      exact Set.disjoint_left.mp (pw_erase_disj hY (h.grants_pw l) S hS) hxY hx
    · subst h2
      rw [TK.slotListSet_cons]
      refine Set.union_subset (fun x hx => Or.inr (by simp [hx])) fun x hx => ?_
      exact Or.inl ⟨hx, fun hxY => Set.disjoint_left.mp (hYl l h1) hxY hx⟩
    · intro x hx
      exact Or.inl ⟨hx, fun hxY => Set.disjoint_left.mp (hYl l h1) hxY hx⟩
  have hU : ∀ l, U l ⊆ TK.slotListSet (g l) ∪ TK.slotListSet (g a) := by
    intro l x hx
    rcases hx with ⟨hx, -⟩ | hx
    · exact Or.inl hx
    · split_ifs at hx
      · exact Or.inr (hYa hx)
      · exact absurd hx (Set.notMem_empty x)
  refine ⟨fun l => ?_, h.rest_pw, fun l₁ l₂ hne => ?_, fun l => ?_, ?_⟩
  · simp only [movePiece, hab, ite_false]
    split_ifs with h1 h2
    · exact (h.grants_pw l).sublist List.erase_sublist
    · subst h2
      refine List.pairwise_cons.mpr ⟨fun S hS => ?_, h.grants_pw l⟩
      exact (h.grants_disj hab).mono hYa (subset_slotListSet hS)
    · exact h.grants_pw l
  · refine Disjoint.mono (hsub l₁) (hsub l₂) ?_
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨hx1, hn1⟩ | hx1 <;> rcases hx2 with ⟨hx2, hn2⟩ | hx2
    · exact Set.disjoint_left.mp (h.grants_disj hne) hx1 hx2
    · split_ifs at hx2
      · exact hn1 hx2
      · exact hx2
    · split_ifs at hx1
      · exact hn2 hx1
      · exact hx1
    · split_ifs at hx1 hx2 with e1 e2
      · exact hne (e1.trans e2.symm)
      · exact hx2
      · exact hx1
      · exact hx1
  · refine Disjoint.mono_left ((hsub l).trans (hU l)) ?_
    exact Disjoint.union_left (h.grants_rest_disj l) (h.grants_rest_disj a)
  · rw [← h.cover]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩
      rcases hU l (hsub l hl) with hx | hx
      · exact ⟨l, hx⟩
      · exact ⟨a, hx⟩
    · rintro ⟨l, hl⟩
      by_cases hxY : x ∈ Y.toSet
      · refine ⟨b, ?_⟩
        simp only [movePiece, hab, ite_false, Ne.symm hab, ite_true]
        rw [TK.slotListSet_cons]
        exact Or.inl hxY
      · refine ⟨l, ?_⟩
        simp only [movePiece, hab, ite_false]
        split_ifs with h1 h2
        · subst h1
          rw [slotListSet_erase_union hY] at hl
          rcases hl with hl | hl
          · exact absurd hl hxY
          · exact hl
        · rw [TK.slotListSet_cons]; exact Or.inr hl
        · exact hl

/-- A cover is a cover of any reordering of the titles' lists. -/
theorem cover_perm {X : Set ℝ} {g g' : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SetCover X g rest) (hp : ∀ l, (g l).Perm (g' l)) : SetCover X g' rest := by
  have hs : ∀ l, TK.slotListSet (g l) = TK.slotListSet (g' l) := fun l => slotListSet_perm (hp l)
  refine ⟨fun l => ((hp l).pairwise_iff (fun h => Disjoint.symm h)).mp (h.grants_pw l), h.rest_pw,
    fun l₁ l₂ hne => ?_, fun l => ?_, ?_⟩
  · show Disjoint (TK.slotListSet (g' l₁)) (TK.slotListSet (g' l₂))
    rw [← hs, ← hs]; exact h.grants_disj hne
  · rw [← hs]; exact h.grants_rest_disj l
  · simp only [← hs]; exact h.cover

lemma mem_movePiece_of_ne {Y Z : CakeSlot} {a b : Fin k} {g : Fin k → List CakeSlot} (hZ : Z ≠ Y)
    (l : Fin k) : Z ∈ movePiece Y a b g l ↔ Z ∈ g l := by
  classical
  simp only [movePiece]
  split_ifs
  · exact Iff.rfl
  · exact List.mem_erase_of_ne hZ
  · simp [hZ]
  · exact Iff.rfl

lemma mem_movePiece_target {Y : CakeSlot} {a b : Fin k} {g : Fin k → List CakeSlot}
    (hY : Y ∈ g a) : Y ∈ movePiece Y a b g b := by
  classical
  simp only [movePiece]
  split_ifs with h1 h2
  · rw [← h1]; exact hY
  · exact absurd h2.symm h1
  · exact List.mem_cons_self

/-- The grants of the source layout with the hosts moved to `lR` and `lQ` and the backups to the
depot `d`. -/
noncomputable def swapGrants (A T : CakeSlot) (B₀ B₁ : Fin k → CakeSlot) (d : Fin k)
    (g : Fin k → List CakeSlot) (lR lQ : Fin k) : Fin k → List CakeSlot :=
  movePiece (B₁ lQ) lQ d (movePiece (B₀ lR) lR d (movePiece T d lQ (movePiece A d lR g)))

/-- The remaining grants of the source layout with the hosts at `lR` and `lQ`, in the shape of
`F5Data.srcRest`. -/
noncomputable def srcRestOf (A T : CakeSlot) (B₀ B₁ : Fin k → CakeSlot) (d : Fin k)
    (g : Fin k → List CakeSlot) : Fin k → Fin k → Fin k → List CakeSlot :=
  fun lR lQ l => ((swapGrants A T B₀ B₁ d g lR lQ l).erase A).erase T

/-- Hypotheses on the source layout: the hosts lie whole at the depot, every title holds its two
home backups, and the six kinds of pieces are distinct. -/
structure SwapHyp (A T : CakeSlot) (B₀ B₁ : Fin k → CakeSlot) (d : Fin k)
    (g : Fin k → List CakeSlot) : Prop where
  hA : A ∈ g d
  hT : T ∈ g d
  hB₀ : ∀ l, B₀ l ∈ g l
  hB₁ : ∀ l, B₁ l ∈ g l
  A_ne_T : A ≠ T
  A_ne_B₀ : ∀ l, A ≠ B₀ l
  A_ne_B₁ : ∀ l, A ≠ B₁ l
  T_ne_B₀ : ∀ l, T ≠ B₀ l
  T_ne_B₁ : ∀ l, T ≠ B₁ l
  B₀_ne_B₁ : ∀ l l', B₀ l ≠ B₁ l'
  A_ne : A.toSet.Nonempty
  T_ne : T.toSet.Nonempty

variable {A T : CakeSlot} {B₀ B₁ : Fin k → CakeSlot} {d : Fin k} {g : Fin k → List CakeSlot}

/-- The swapped grants still cover. -/
theorem swapGrants_cover {X : Set ℝ} {rest : List CakeSlot} (h : SetCover X g rest)
    (hs : SwapHyp A T B₀ B₁ d g) (lR lQ : Fin k) :
    SetCover X (swapGrants A T B₀ B₁ d g lR lQ) rest ∧
      A ∈ swapGrants A T B₀ B₁ d g lR lQ lR ∧ T ∈ swapGrants A T B₀ B₁ d g lR lQ lQ := by
  have h1 := cover_move (b := lR) h hs.hA
  have hT1 : T ∈ movePiece A d lR g d := (mem_movePiece_of_ne hs.A_ne_T.symm d).mpr hs.hT
  have h2 := cover_move (b := lQ) h1 hT1
  have hB2 : B₀ lR ∈ movePiece T d lQ (movePiece A d lR g) lR := by
    rw [mem_movePiece_of_ne (hs.T_ne_B₀ lR).symm, mem_movePiece_of_ne (hs.A_ne_B₀ lR).symm]
    exact hs.hB₀ lR
  have h3 := cover_move (b := d) h2 hB2
  have hB3 : B₁ lQ ∈ movePiece (B₀ lR) lR d (movePiece T d lQ (movePiece A d lR g)) lQ := by
    rw [mem_movePiece_of_ne (hs.B₀_ne_B₁ lR lQ).symm, mem_movePiece_of_ne (hs.T_ne_B₁ lQ).symm,
      mem_movePiece_of_ne (hs.A_ne_B₁ lQ).symm]
    exact hs.hB₁ lQ
  have h4 := cover_move (b := d) h3 hB3
  refine ⟨h4, ?_, ?_⟩
  · unfold swapGrants
    rw [mem_movePiece_of_ne (hs.A_ne_B₁ lQ), mem_movePiece_of_ne (hs.A_ne_B₀ lR),
      mem_movePiece_of_ne hs.A_ne_T]
    exact mem_movePiece_target hs.hA
  · unfold swapGrants
    rw [mem_movePiece_of_ne (hs.T_ne_B₁ lQ), mem_movePiece_of_ne (hs.T_ne_B₀ lR)]
    exact mem_movePiece_target hT1

/-- A nonempty piece lies in at most one title of a cover. -/
lemma mem_unique {X : Set ℝ} {g' : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SetCover X g' rest) {Y : CakeSlot} (hne : Y.toSet.Nonempty) {l l' : Fin k}
    (h1 : Y ∈ g' l) (h2 : Y ∈ g' l') : l = l' := by
  by_contra hll
  obtain ⟨x, hx⟩ := hne
  exact Set.disjoint_left.mp (h.grants_disj hll) (subset_slotListSet h1 hx)
    (subset_slotListSet h2 hx)

/-- The grants of the source layout with the hosts at `lR` and `lQ` are a reordering of the
swapped grants. -/
theorem srcGrants_perm {X : Set ℝ} {rest : List CakeSlot} (h : SetCover X g rest)
    (hs : SwapHyp A T B₀ B₁ d g) (lR lQ l : Fin k) :
    (swapGrants A T B₀ B₁ d g lR lQ l).Perm
      (hostPart [A] [T] lR lQ l ++ srcRestOf A T B₀ B₁ d g lR lQ l) := by
  classical
  obtain ⟨hc, hAR, hTQ⟩ := swapGrants_cover h hs lR lQ
  set L := swapGrants A T B₀ B₁ d g lR lQ l
  have hAl : A ∈ L ↔ l = lR :=
    ⟨fun hm => mem_unique hc hs.A_ne hm hAR, fun e => by
      show A ∈ swapGrants A T B₀ B₁ d g lR lQ l
      rw [e]; exact hAR⟩
  have hTl : T ∈ L ↔ l = lQ :=
    ⟨fun hm => mem_unique hc hs.T_ne hm hTQ, fun e => by
      show T ∈ swapGrants A T B₀ B₁ d g lR lQ l
      rw [e]; exact hTQ⟩
  unfold srcRestOf hostPart
  change L.Perm (((if l = lR then [A] else []) ++ if l = lQ then [T] else []) ++ (L.erase A).erase T)
  by_cases e1 : l = lR <;> by_cases e2 : l = lQ
  · rw [ite_eq_left e1, ite_eq_left e2]
    have hT' : T ∈ L.erase A := (List.mem_erase_of_ne hs.A_ne_T.symm).mpr (hTl.mpr e2)
    exact (List.perm_cons_erase (hAl.mpr e1)).trans (List.Perm.cons A (List.perm_cons_erase hT'))
  · have hT : T ∉ L := fun hm => e2 (hTl.mp hm)
    have hT' : T ∉ L.erase A := fun hm => hT ((List.erase_sublist).subset hm)
    rw [ite_eq_left e1, ite_eq_right e2, List.erase_of_not_mem hT']
    exact List.perm_cons_erase (hAl.mpr e1)
  · have hA : A ∉ L := fun hm => e1 (hAl.mp hm)
    rw [ite_eq_right e1, ite_eq_left e2, List.erase_of_not_mem hA]
    exact List.perm_cons_erase (hTl.mpr e2)
  · have hA : A ∉ L := fun hm => e1 (hAl.mp hm)
    have hT : T ∉ L := fun hm => e2 (hTl.mp hm)
    rw [ite_eq_right e1, ite_eq_right e2, List.erase_of_not_mem hA, List.erase_of_not_mem hT]
    exact List.Perm.refl L

/-- **The source layout covers the working slot for every placement of the two hosts.** -/
theorem swap_cover {W : CakeSlot} {rest : List CakeSlot} (h : SlotCover W g rest)
    (hs : SwapHyp A T B₀ B₁ d g) (lR lQ : Fin k) :
    SlotCover W (fun l => hostPart [A] [T] lR lQ l ++ srcRestOf A T B₀ B₁ d g lR lQ l) rest := by
  have h0 := SetCover.ofSlotCover h
  exact (cover_perm (swapGrants_cover h0 hs lR lQ).1 (srcGrants_perm h0 hs lR lQ)).toSlotCover

/-- With both hosts at the depot, the source layout is the layout itself. -/
lemma swapGrants_depot : swapGrants A T B₀ B₁ d g d d = g := by
  funext l; simp [swapGrants, movePiece]

end Swap

section SwapCost

open Classical

variable {k : ℕ}

/-- Value of a title after moving a piece. -/
lemma val_movePiece {X : Set ℝ} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SetCover X g rest) {Y : CakeSlot} {a b : Fin k} (hY : Y ∈ g a) (v : CakeValuation)
    (l : Fin k) :
    v.val (TK.slotListSet (movePiece Y a b g l)) = v.val (TK.slotListSet (g l)) -
      (if l = a then v.val Y.toSet else 0) + (if l = b then v.val Y.toSet else 0) := by
  by_cases hab : a = b
  · subst hab
    simp only [movePiece, ite_true]
    split_ifs <;> ring
  have hYa : Y.toSet ⊆ TK.slotListSet (g a) := subset_slotListSet hY
  have hYl : ∀ l, l ≠ a → Disjoint Y.toSet (TK.slotListSet (g l)) := fun l hl =>
    (h.grants_disj (Ne.symm hl)).mono_left hYa
  simp only [movePiece, hab, ite_false]
  by_cases h1 : l = a
  · subst h1
    have hb : ¬ l = b := hab
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hb]
    have hd : Disjoint Y.toSet (TK.slotListSet ((g l).erase Y)) :=
      disjoint_comm.mp (disjoint_slotListSet_left.mpr fun S hS =>
        (pw_erase_disj hY (h.grants_pw l) S hS).symm)
    rw [slotListSet_erase_union hY, v.val_union_disjoint hd (TK.measurableSet_slotListSet _)]
    ring
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : l = b
    · subst h2
      rw [ite_eq_left rfl, ite_eq_left rfl, TK.slotListSet_cons,
        v.val_union_disjoint (hYl l h1) (TK.measurableSet_slotListSet _)]
      ring
    · rw [ite_eq_right h2, ite_eq_right h2]
      ring

/-- Indicator as a real number. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

variable {A T : CakeSlot} {B₀ B₁ : Fin k → CakeSlot} {d : Fin k} {g : Fin k → List CakeSlot}

/-- **Value of a title of the source layout with the hosts at `lR` and `lQ`.** It changes by the
differences between the hosts and the backups that trade places. -/
theorem val_swapGrants {X : Set ℝ} {rest : List CakeSlot} (h : SetCover X g rest)
    (hs : SwapHyp A T B₀ B₁ d g) (lR lQ : Fin k) (v : CakeValuation) (l : Fin k) :
    v.val (TK.slotListSet (swapGrants A T B₀ B₁ d g lR lQ l)) = v.val (TK.slotListSet (g l)) +
      (ind (l = lR) - ind (l = d)) * (v.val A.toSet - v.val (B₀ lR).toSet) +
      (ind (l = lQ) - ind (l = d)) * (v.val T.toSet - v.val (B₁ lQ).toSet) := by
  have h1 := cover_move (b := lR) h hs.hA
  have hT1 : T ∈ movePiece A d lR g d := (mem_movePiece_of_ne hs.A_ne_T.symm d).mpr hs.hT
  have h2 := cover_move (b := lQ) h1 hT1
  have hB2 : B₀ lR ∈ movePiece T d lQ (movePiece A d lR g) lR := by
    rw [mem_movePiece_of_ne (hs.T_ne_B₀ lR).symm, mem_movePiece_of_ne (hs.A_ne_B₀ lR).symm]
    exact hs.hB₀ lR
  have h3 := cover_move (b := d) h2 hB2
  have hB3 : B₁ lQ ∈ movePiece (B₀ lR) lR d (movePiece T d lQ (movePiece A d lR g)) lQ := by
    rw [mem_movePiece_of_ne (hs.B₀_ne_B₁ lR lQ).symm, mem_movePiece_of_ne (hs.T_ne_B₁ lQ).symm,
      mem_movePiece_of_ne (hs.A_ne_B₁ lQ).symm]
    exact hs.hB₁ lQ
  unfold swapGrants
  rw [val_movePiece h3 hB3, val_movePiece h2 hB2, val_movePiece h1 hT1, val_movePiece h hs.hA]
  unfold ind
  split_ifs <;> ring

/-- The source grants with the hosts at `lR` and `lQ`, in the shape of `F5Data.srcGrants`. -/
noncomputable def srcGrantsOf (A T : CakeSlot) (B₀ B₁ : Fin k → CakeSlot) (d : Fin k)
    (g : Fin k → List CakeSlot) (lR lQ : Fin k) : Fin k → List CakeSlot :=
  fun l => hostPart [A] [T] lR lQ l ++ srcRestOf A T B₀ B₁ d g lR lQ l

lemma slotListSet_srcGrantsOf {X : Set ℝ} {rest : List CakeSlot} (h : SetCover X g rest)
    (hs : SwapHyp A T B₀ B₁ d g) (lR lQ l : Fin k) :
    TK.slotListSet (srcGrantsOf A T B₀ B₁ d g lR lQ l) =
      TK.slotListSet (swapGrants A T B₀ B₁ d g lR lQ l) :=
  (slotListSet_perm (srcGrants_perm h hs lR lQ l)).symm

/-- A row's open scores move by at most `δ` (including at its matched title), so its shortfall
moves by at most `2 δ`. -/
lemma rowShortfall_shift {G : BipOpenGraph (Fin k) (Fin k)} {M : Fin k ≃ Fin k}
    (hM : G.IsPerfectMatching M) {S S' : Fin k → Fin k → ℝ} {i : Fin k} {δ : ℝ}
    (hδ : ∀ l, (i, l) ∈ G.edges → |S' i l - S i l| ≤ δ) :
    G.rowShortfall S' M i ≤ G.rowShortfall S M i + 2 * δ := by
  have hmem : ∀ l, (i, l) ∈ G.edges → S i l - S i (M i) ≤ G.rowShortfall S M i := by
    intro l hl
    unfold BipOpenGraph.rowShortfall
    have hne : (G.neighbors i).Nonempty := ⟨l, G.mem_neighbors.mpr hl⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_sup' (fun l => S i l - S i (M i)) (G.mem_neighbors.mpr hl)
  have h0 : 0 ≤ G.rowShortfall S M i := by
    have := hmem (M i) (hM i); simpa using this
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ (M i) (hM i))
  refine rowShortfall_le_of_forall (by linarith) fun l hl => ?_
  have h1 := (abs_le.mp (hδ l hl)).2
  have h2 := (abs_le.mp (hδ (M i) (hM i))).1
  have h3 := hmem l hl
  linarith

lemma term_bound {p q : Prop} {x e : ℝ} (he : 0 ≤ e) (h : p ∨ q → |x| ≤ e) :
    |(ind p - ind q) * x| ≤ e := by
  by_cases hpq : p ∨ q
  · have h1 : |ind p - ind q| ≤ 1 := by
      unfold ind; rw [abs_le]; split_ifs <;> norm_num
    rw [abs_mul]
    calc |ind p - ind q| * |x| ≤ 1 * e := mul_le_mul h1 (h hpq) (abs_nonneg _) zero_le_one
      _ = e := one_mul e
  · push Not at hpq
    unfold ind
    rw [ite_eq_right hpq.1, ite_eq_right hpq.2]
    simpa using he

variable {n K : ℕ}

/-- **The cost of the host swaps** (Lemma A.2 with the stock of Section C.2). If, in every row
reading the title `l` or the depot, the anchor host and the shell differ from the home backups of
`l` by at most `ε_i`, then for every placement `lR, lQ` the row's shortfall on the source layout
exceeds its shortfall with both hosts at the depot by at most `4 ε_i`. -/
theorem swap_shortfall_le {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {rest : List CakeSlot} (h : SlotCover inp.W_slot g rest) (hs : SwapHyp A T B₀ B₁ d g)
    {M : Fin k ≃ Fin k} (hM : inp.G.IsPerfectMatching M) (E : List (TK.WeightedSlot (Fin k)))
    (ε : Fin k → ℝ)
    (hεA : ∀ i l, (i, l) ∈ inp.G.edges ∨ (i, d) ∈ inp.G.edges →
      |inp.mval V i A.toSet - inp.mval V i (B₀ l).toSet| ≤ ε i)
    (hεT : ∀ i l, (i, l) ∈ inp.G.edges ∨ (i, d) ∈ inp.G.edges →
      |inp.mval V i T.toSet - inp.mval V i (B₁ l).toSet| ≤ ε i)
    (lR lQ i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp (srcGrantsOf A T B₀ B₁ d g lR lQ) E) M i ≤
      inp.G.rowShortfall (effScoreOf V inp g E) M i + 4 * ε i := by
  have h0 := SetCover.ofSlotCover h
  have key : ∀ l, (i, l) ∈ inp.G.edges →
      |effScoreOf V inp (srcGrantsOf A T B₀ B₁ d g lR lQ) E i l - effScoreOf V inp g E i l| ≤
        2 * ε i := by
    intro l hl
    have hε0 : 0 ≤ ε i := le_trans (abs_nonneg _) (hεA i l (Or.inl hl))
    have hor : ∀ l', l = l' ∨ l = d → (i, l') ∈ inp.G.edges ∨ (i, d) ∈ inp.G.edges := by
      rintro l' (e | e)
      · exact Or.inl (e ▸ hl)
      · exact Or.inr (e ▸ hl)
    unfold effScoreOf EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [slotListSet_srcGrantsOf h0 hs, val_swapGrants h0 hs]
    set a := (V (inp.reader i)).val A.toSet - (V (inp.reader i)).val (B₀ lR).toSet
    set b := (V (inp.reader i)).val T.toSet - (V (inp.reader i)).val (B₁ lQ).toSet
    have e : inp.A_mod i l + ((V (inp.reader i)).val (TK.slotListSet (g l)) +
        (ind (l = lR) - ind (l = d)) * a + (ind (l = lQ) - ind (l = d)) * b) +
        TK.wslotRefundVal (V (inp.reader i)) E l -
        (inp.A_mod i l + (V (inp.reader i)).val (TK.slotListSet (g l)) +
          TK.wslotRefundVal (V (inp.reader i)) E l) =
        (ind (l = lR) - ind (l = d)) * a + (ind (l = lQ) - ind (l = d)) * b := by ring
    rw [e]
    have t1 := term_bound hε0 (fun hp => hεA i lR (hor lR hp))
    have t2 := term_bound hε0 (fun hp => hεT i lQ (hor lQ hp))
    calc |(ind (l = lR) - ind (l = d)) * a + (ind (l = lQ) - ind (l = d)) * b|
        ≤ |(ind (l = lR) - ind (l = d)) * a| + |(ind (l = lQ) - ind (l = d)) * b| :=
          abs_add_le _ _
      _ ≤ ε i + ε i := add_le_add t1 t2
      _ = 2 * ε i := by ring
  have := rowShortfall_shift hM key
  linarith

end SwapCost

section SrcLayout

variable {n K k : ℕ}

/-- **The source layout of Section F.5 for every placement of the hosts.** If the source rest of
`F5Data` is `srcRestOf` of a layout `g` that covers the working slot with the source chart and
reserve, the source grants cover the working slot for every placement (`F5Hyp.src_cover`). The
shortfall bound of `F5Hyp.short_src` for every placement follows from the bound with both hosts at
the depot, at `θ / 4`, when four interchange errors fit `θ / 4` of the reserve. -/
theorem src_facts {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hk : 1 ≤ k)
    (d : F5Data k) {B₀ B₁ : Fin k → CakeSlot} {dep : Fin k} {g : Fin k → List CakeSlot}
    (hrest : d.srcRest = srcRestOf d.anchorHost d.shell B₀ B₁ dep g)
    (hcov : SlotCover inp.W_slot g d.srcRestList)
    (hs : SwapHyp d.anchorHost d.shell B₀ B₁ dep g) (hM : inp.G.IsPerfectMatching d.srcM)
    (ε : Fin k → ℝ)
    (hεA : ∀ i l, (i, l) ∈ inp.G.edges ∨ (i, dep) ∈ inp.G.edges →
      |inp.mval V i d.anchorHost.toSet - inp.mval V i (B₀ l).toSet| ≤ ε i)
    (hεT : ∀ i l, (i, l) ∈ inp.G.edges ∨ (i, dep) ∈ inp.G.edges →
      |inp.mval V i d.shell.toSet - inp.mval V i (B₁ l).toSet| ≤ ε i)
    (hbase : ∀ a, inp.G.rowShortfall (effScoreOf V inp g d.srcE) d.srcM a ≤
      a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
        θf k / 4 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)))
    (hε : ∀ a, 4 * ε a ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4 * inp.mval V a (optSet d.srcC)))
    (hKD : ∀ a, 0 ≤ d.Ktax * d.demand a) :
    (∀ lR lQ, SlotCover inp.W_slot (d.srcGrants lR lQ) d.srcRestList) ∧
    ∀ lR lQ a, inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) d.srcE) d.srcM a ≤
      a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
        θf k / 2 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)) := by
  have e : ∀ lR lQ, d.srcGrants lR lQ = srcGrantsOf d.anchorHost d.shell B₀ B₁ dep g lR lQ := by
    intro lR lQ
    funext l
    simp only [F5Data.srcGrants, srcGrantsOf, hrest]
  refine ⟨fun lR lQ => ?_, fun lR lQ a => ?_⟩
  · rw [e]; exact swap_cover hcov hs lR lQ
  · rw [e]
    have h1 := swap_shortfall_le hcov hs hM d.srcE ε hεA hεT lR lQ a
    have h2 := hbase a
    have h3 := hε a
    have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
      have : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
      positivity
    have hθ := (θf_pos hk).le
    have h4 : 0 ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4 * (d.Ktax * d.demand a)) :=
      mul_nonneg hα (mul_nonneg (by linarith) (hKD a))
    have e2 : a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
        θf k / 2 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)) =
        a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
          θf k / 4 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)) +
        a_tol TK.A_trial k inp.j / k * (θf k / 4 * inp.mval V a (optSet d.srcC)) +
        a_tol TK.A_trial k inp.j / k * (θf k / 4 * (d.Ktax * d.demand a)) := by ring
    rw [e2]
    linarith

end SrcLayout

/-! ### The interchange error of the stock of Section C.2 -/

section C2Swap

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

open OracleDenseC2Prelim in
/-- **Home backups are interchangeable with the public stock** (Section F.2). In every row reading
the backup's title or the depot, a home backup and any public slot differ by at most `5 e_0 c_i`,
where `c_i` is the row's value of the cutoff reserve `C_0`. -/
theorem home_interchange (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (jb : Fin k × Fin 2) (r : Fin ready.stock.publicStockCount)
    (i : Fin k) (hi : (i, jb.1) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges) :
    |inp.mval V i (ready.stock.publicStock r).toSet - inp.mval V i (ready.stock.homeBackup jb).toSet|
      ≤ 5 * ready.P.e0 ready.stock.kind * inp.mval V i ready.stock.C0.toSet := by
  have hS := hready.stock_valid
  have hpos : ∀ a, 0 < ready.full.sv a := fun a => by rw [hready.sv_eq]; exact hinp.mval_pos a
  have hnv := fun a S => c2Bank_normVal (V := V) (inp := inp) hready.sv_eq hpos a S
  have hmem : i ∈ ready.P.G.readers jb.1 ∪ ready.P.G.readers ready.P.d_dep := by
    rw [hready.P_frame.1, hready.P_frame.2.2, Finset.mem_union, inp.G.mem_readers,
      inp.G.mem_readers]
    exact hi
  have h := (hS.hHomeBackupBound jb i hmem).2 r
  rw [hnv, hnv, hS.hbVal, hnv] at h
  have hw := hinp.mval_pos i
  set w := inp.mval V i inp.W_slot.toSet
  rw [abs_sub_comm]
  have e : inp.mval V i (ready.stock.homeBackup jb).toSet / w -
      inp.mval V i (ready.stock.publicStock r).toSet / w =
      (inp.mval V i (ready.stock.homeBackup jb).toSet -
        inp.mval V i (ready.stock.publicStock r).toSet) / w := by ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw] at h
  have e2 : 5 * ready.P.e0 ready.stock.kind * (inp.mval V i ready.stock.C0.toSet / w) * w =
      5 * ready.P.e0 ready.stock.kind * inp.mval V i ready.stock.C0.toSet := by
    field_simp
  linarith

open OracleDenseC2Prelim in
/-- The interchange error fits a quarter of the reserve allowance of `F5Hyp.short_src`: four
errors of `5 e_0 c_i` are at most `(a_j / k) (θ / 4) c_i`, and equal stock has no error. -/
theorem interchange_fits (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    4 * (5 * ready.P.e0 ready.stock.kind * inp.mval V i ready.stock.C0.toSet) ≤
      a_tol TK.A_trial k inp.j / k * (θf k / 4 * inp.mval V i (optSet (layReserve ready.st a))) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hc := mval_nonneg (V := V) (inp := inp) i ready.stock.C0.toSet
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    positivity
  have hθ := (θf_pos hk).le
  unfold layReserve
  rw [hready.reserve_eq a]
  cases hkind : ready.stock.kind with
  | equal =>
      simp only [StockParams.e0, mul_zero, zero_mul]
      simp only [ite_true, List.head?_nil]
      have := mval_nonneg (V := V) (inp := inp) i (optSet none)
      positivity
  | comparable =>
      simp only [StockParams.e0, reduceCtorEq, ite_false, List.head?_cons, optSet_some]
      have hq : ready.P.q = ypow k 498 := by
        rw [hready.P_prec.1]; unfold qS; rw [yp_def, ypow_def]
      rw [hq]
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have e : ypow k 498 = ypow k 105 * ypow k 393 := ypow_add' k (by norm_num)
      have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
      have h393 : ypow k 393 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have hp105 := (ypow_pos hk 105).le
      have hp22 := (ypow_pos hk 22).le
      have hp83 := (ypow_pos hk 83).le
      have h1 : 20 * ypow k 498 ≤ ypow k 22 * (ypow k 83 / 4) := by
        rw [e, e2]; nlinarith
      have h2 : ypow k 22 * (ypow k 83 / 4) ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) := by
        unfold θf
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      nlinarith
  | fine =>
      simp only [StockParams.e0, reduceCtorEq, ite_false, List.head?_cons, optSet_some]
      have hη : ready.P.η = ypow k 1411 := by
        rw [hready.P_prec.2.1]; unfold ηS; rw [yp_def, ypow_def]
      rw [hη]
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have e : ypow k 1411 = ypow k 105 * ypow k 1306 := ypow_add' k (by norm_num)
      have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
      have h1306 : ypow k 1306 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have hp105 := (ypow_pos hk 105).le
      have hp22 := (ypow_pos hk 22).le
      have hp83 := (ypow_pos hk 83).le
      have h1 : 20 * ypow k 1411 ≤ ypow k 22 * (ypow k 83 / 4) := by
        rw [e, e2]; nlinarith
      have h2 : ypow k 22 * (ypow k 83 / 4) ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) := by
        unfold θf
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      nlinarith

end C2Swap

section C2Src

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

open OracleDenseC2Prelim

lemma nonempty_of_pos {v : CakeValuation} {S : CakeSlot} (h : 0 < v.val S.toSet) :
    S.toSet.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, CakeValuation.val_empty] at h
  exact lt_irrefl 0 h

lemma ne_of_disj {S T : CakeSlot} (hd : Disjoint S.toSet T.toSet) (hS : S.toSet.Nonempty) :
    S ≠ T := by
  rintro rfl
  obtain ⟨x, hx⟩ := hS
  exact Set.disjoint_left.mp hd hx hx

/-- A piece of reference value `F` is nonempty. -/
lemma nonempty_of_ref (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) {S : CakeSlot}
    (h : (c2Bank inp ready.full.sv).normVal V ready.P.r_ref S.toSet = ready.P.F) :
    S.toSet.Nonempty := by
  have hpos : ∀ a, 0 < ready.full.sv a := fun a => by rw [hready.sv_eq]; exact hinp.mval_pos a
  rw [c2Bank_normVal hready.sv_eq hpos] at h
  have hF := ready.P.hF_pos
  have hw := hinp.mval_pos ready.P.r_ref
  have : 0 < inp.mval V ready.P.r_ref S.toSet := by
    by_contra hle
    push Not at hle
    have h0 : inp.mval V ready.P.r_ref S.toSet = 0 := le_antisymm hle (mval_nonneg _ _)
    rw [h0, zero_div] at h
    linarith
  exact nonempty_of_pos this

lemma tI_val_ne (a : Fin 2) : (6 : ℕ) ≠ (tI a).val := by
  fin_cases a <;> decide

/-- **The source layout of the preliminary stage meets `SwapHyp`**, with the anchor host and the
retained layout's shell at the depot and the two home backups of every title, and the hosts are
interchangeable with every backup within `5 e_0 c_i`. -/
theorem c2_swapHyp (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (src : Fin 2) (steps : List (ChildStep n K k)) :
    SwapHyp ready.stock.specialSlots.anchorHost (ready.stock.specialSlots.slotAt (tI src.rev))
      (fun l => ready.stock.homeBackup (l, 0)) (fun l => ready.stock.homeBackup (l, 1))
      (depot₀ inp) (layGrants ready.st src steps) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i ready.stock.specialSlots.anchorHost.toSet -
        inp.mval V i (ready.stock.homeBackup (l, 0)).toSet| ≤
        5 * ready.P.e0 ready.stock.kind * inp.mval V i ready.stock.C0.toSet) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i (ready.stock.specialSlots.slotAt (tI src.rev)).toSet -
        inp.mval V i (ready.stock.homeBackup (l, 1)).toSet| ≤
        5 * ready.P.e0 ready.stock.kind * inp.mval V i ready.stock.C0.toSet) := by
  have hS := hready.stock_valid
  obtain ⟨h8, hsp⟩ := hS.hSpecialFromPublic
  set rA : Fin ready.stock.publicStockCount := ⟨6, Nat.lt_of_lt_of_le (by norm_num) h8⟩
  set rT : Fin ready.stock.publicStockCount :=
    ⟨(tI src.rev).val, Nat.lt_of_lt_of_le (tI src.rev).isLt h8⟩
  have hA : ready.stock.specialSlots.anchorHost = ready.stock.publicStock rA := hsp ⟨6, by norm_num⟩
  have hT : ready.stock.specialSlots.slotAt (tI src.rev) = ready.stock.publicStock rT :=
    hsp (tI src.rev)
  have hneAT : rA ≠ rT := fun h => tI_val_ne src.rev (congrArg Fin.val h)
  have hpubNE : ∀ r, (ready.stock.publicStock r).toSet.Nonempty := fun r =>
    nonempty_of_ref hinp hready (hS.hPubRef r)
  have hhomeNE : ∀ jb, (ready.stock.homeBackup jb).toSet.Nonempty := fun jb =>
    nonempty_of_ref hinp hready (hS.hHomeRef jb)
  have hmemPlaced : ∀ {S : CakeSlot} {l : Fin k}, S ∈ (ready.st.layout src).placed l →
      S ∈ layGrants ready.st src steps l := fun h => List.mem_append_left _ h
  have hpark := hready.parked src
  refine ⟨⟨hmemPlaced hpark.2.2.2, hmemPlaced hpark.2.2.1,
    fun l => hmemPlaced (hready.homes src l 0), fun l => hmemPlaced (hready.homes src l 1),
    ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l l' => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hA, hT]; exact ne_of_disj (hS.hDisjPub hneAT) (hpubNE rA)
  · rw [hA]; exact ne_of_disj (hS.hDisjPubHome rA (l, 0)) (hpubNE rA)
  · rw [hA]; exact ne_of_disj (hS.hDisjPubHome rA (l, 1)) (hpubNE rA)
  · rw [hT]; exact ne_of_disj (hS.hDisjPubHome rT (l, 0)) (hpubNE rT)
  · rw [hT]; exact ne_of_disj (hS.hDisjPubHome rT (l, 1)) (hpubNE rT)
  · exact ne_of_disj (hS.hDisjHome (by simp)) (hhomeNE (l, 0))
  · rw [hA]; exact hpubNE rA
  · rw [hT]; exact hpubNE rT
  · intro i l hi
    rw [hA]; exact home_interchange hinp hready (l, 0) rA i hi
  · intro i l hi
    rw [hT]; exact home_interchange hinp hready (l, 1) rT i hi

/-- **`F5Hyp.src_cover` and `F5Hyp.short_src` for the source layout of the preliminary stage.**
Let `F5Data` take its source fields from layout `src` after its children: the anchor host, the
retained layout's shell, the remaining grants `srcRestOf` with the home backups, the last child's
held chart and matching, and the layout's reserve. Then the source grants cover the working slot
for every placement of the two hosts, and the shortfall bound with the hosts at the depot, at
`θ / 4`, gives the bound of `F5Hyp.short_src` for every placement. -/
theorem c2_src_facts (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (src : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout src).child steps)
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {p : Proposal k}
    (hp : proposalOf t.out = some p) (d : F5Data k)
    (hdA : d.anchorHost = ready.stock.specialSlots.anchorHost)
    (hdT : d.shell = ready.stock.specialSlots.slotAt (tI src.rev))
    (hrest : d.srcRest = srcRestOf d.anchorHost d.shell (fun l => ready.stock.homeBackup (l, 0))
      (fun l => ready.stock.homeBackup (l, 1)) (depot₀ inp) (layGrants ready.st src steps))
    (hE : d.srcE = p.held) (hC : d.srcC = layReserve ready.st src) (hM : d.srcM = p.matching)
    (hbase : ∀ a, inp.G.rowShortfall (effScoreOf V inp (layGrants ready.st src steps) d.srcE)
        d.srcM a ≤ a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
          θf k / 4 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)))
    (hKD : ∀ a, 0 ≤ d.Ktax * d.demand a) :
    (∀ lR lQ, SlotCover inp.W_slot (d.srcGrants lR lQ) d.srcRestList) ∧
    ∀ lR lQ a, inp.G.rowShortfall (effScoreOf V inp (d.srcGrants lR lQ) d.srcE) d.srcM a ≤
      a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader a)) d.srcE +
        θf k / 2 * (inp.mval V a (optSet d.srcC) + d.Ktax * d.demand a)) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hR := layout_restoreHyp hCw hinp hready.st_valid hready.ext_valid src
    (reserve_len_le hready src) hrec ht hp
  obtain ⟨hs, hεA, hεT⟩ := c2_swapHyp hinp hready src steps
  have hcov : SlotCover inp.W_slot (layGrants ready.st src steps) d.srcRestList := by
    unfold F5Data.srcRestList; rw [hE, hC]; exact hR.cover
  have hMM : inp.G.IsPerfectMatching d.srcM := by
    rw [hM]; exact fun i => hR.graph_sub (hR.matching i)
  rw [← hdA, ← hdT] at hs
  rw [← hdA] at hεA
  rw [← hdT] at hεT
  refine src_facts hk d hrest hcov hs hMM _ hεA hεT hbase (fun a => ?_) hKD
  rw [hC]
  exact interchange_fits hinp hready src a

end C2Src

end LeanCubic.UpperBound.OracleDenseG3F5Bridge
