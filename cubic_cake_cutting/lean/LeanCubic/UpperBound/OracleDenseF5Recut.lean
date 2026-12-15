import LeanCubic.UpperBound.OracleDenseHandOff

/-!
# Section F.5 on the recut grants of a stopped dense pair

`OracleDenseF1Complete` audits a stopped dense pair on the recut grants of Appendix H.1. When
neither lift and neither restoration returns an outcome, it hands the recut grants of both layouts
to Section F.5 (`HandOffSpec`). This module runs Section F.5 on these recut grants, for the ready
hand-off of the preliminary stage of `OracleDensePrelimV2`. It proves that every outcome is
verified, satisfies the extended fragmentation invariant at level `j`, holds at most
`divSlotCap K j` slots if it is an account, and comes within `(10/64)` of the level budget
(`runDenseF5Recut_spec_full`).

## What the module proves

1. *The interface with the probe* (Part 1). `SignedRecutWit` and `ProbeInput` carry the probe's
   signed transfer demands and their witnesses. `ProbeInput.Valid` records what the probe
   guarantees. The demands fit the anchor at `K_tax = N^{1245}`. Every row's inherited shortfall
   on the recut grants exceeds the last child's tolerance by at most its compression error, its
   packet error and its demand (`short_bound`). The failed restorations rule out the bank bound
   with small demands (`no_sig_keepFails`).
2. *The audit data on the recut grants* (Parts 2 to 4). `mkF5Data` builds the data of
   `OracleDenseAuditF5` from the ready hand-off. The retained layout `dst` holds its shell `T_dst`
   in its consecutive cut in the depot-first stock order and the anchor host at the depot. The
   source layout holds both whole at the depot, with the home backups that Lemma A.2 swaps.
   `mkF5Data_hyp` proves every field of `F5Hyp`. The retained grants are the intact grants
   reordered (`retGrants_perm`), so they cover the working slot with the last child's chart and
   the reserve (`last_child_facts`). The child's tolerance is at most `a_j / (8k)` (`lastTol_le`),
   and the anchor funds the compression error and the demand (`tax_facts`). The source layout
   meets `SwapHyp`, and its hosts are interchangeable with every home backup within `5 e_0 c_i`
   (`v2_swapHyp`, `v2_interchange_fits`), so `OracleDenseG3F5Bridge.src_facts` gives the source
   bounds. Every row values the anchor host at `99/100` of `F` at least (`v2_anchor_val`).
3. *What the stage tells beyond its guarantees* (Part 5). Along the tree of
   `runF5SettleOrDivide`, a returned outcome has one of four shapes (`F5DoneShape`). Small crops
   are at most `2 d_* / Δ` of the source chart, and close shares come with the funded anchor
   (`runF5_extra_spec`).
4. *Small crops and significant close shares cannot occur* (Part 6). Both give the bank bound of a
   layout's kept outcome with demands below `N^{-100}` of its chart, which the probe rules out
   (`smallCrops_false`, and `sharesClose_sig_false` for `e_* ≥ N^{-390}`).
5. *The hand-off* (Part 7). `runDenseF5Recut` reads both held charts and the reserve, and runs
   the stage without a payment plan. After close shares on a small held chart, it reads the
   anchor and calls an exit (`SmallECallbacks`): a funded auxiliary demand, a funded compression
   error or signed transfer demand, or the calibrated exit. For `C_w ≥ C_w_f5_recut = 30000`,
   `runDenseF5Recut_spec` proves `AuditPost` for every outcome within `(10/64)` of the level
   budget, given the fragmentation of the stage's own outcomes (`F5FragOK`).
6. *The fragmentation of the stage's outcomes* (Part 8). `shapeRuns` generalizes
   `OracleDensePrelimV2.ownPieces_layout` to any consecutive shell cut, broken home pairs and
   further pieces, and `frag_of_decomp` turns a decomposition of a layout's grants into
   `DenseGrantsFrag2`. A completion and a division of the retained account decompose with the
   rebalanced shells (`rebGrants_perm`). The two-crop account holds the source layout's family
   pieces and recut grants (`crop_le`), with one piece more than the layout (`crop_card_sum`).
   So `f5FragOK_of` discharges `F5FragOK`, which gives `runDenseF5Recut_spec_full`.

## What the module does not discharge

* *The payments after close shares on a small held chart.* The private-price payment of Lemma D.1
  and the signed exchange of Proposition 3.3.4 enter through `SmallECallbacks.Valid.pay_spec`,
  beside the auxiliary and calibrated exits, whose specifications receive what the stages learned
  (`SmallECtx`). Consequently the two-step anchor marking and the layout choice
  `dst = w.lay.rev` for a signed transfer attainer are not built: `dst` is a field of the
  callbacks. No stock-ordered wrapper `payLayoutStockNarrow` is defined either.
  `OracleDenseNarrowPay.payLayoutNarrow` already takes the plan's `titleEquiv`, so the order of
  titles is the plan builder's choice.

## Premises of the prompt that do not hold in the formalization

* `st.bErr i` is not `(fitC (cls i)).b · σ_i(W)` alone: `OracleDenseStockPrelim.bErrOf` adds the
  larger matched-entry error of the two layouts. The demand therefore funds `st.bErr i` itself.
* `FullPrelimState` has no retained heavy component `R_B` and no stored fits. The child's classes
  are those of `OracleDensePrelim.childInput` (`rootCls (root inp)`), so a row outside a heavy
  component is not in a singleton class. `ProbeInput.Valid` takes `R_B` as a parameter, and
  `mem_R_B_of_reader_ne` is not proved.
* `PrelimV2Ready.aux_p` is a normalized calibration distance with no bound at `K_tax = N^{1245}`.
  The auxiliary demand is a field of `SmallECallbacks` with the fit `aux_le`.
* The packet error is bounded by the reserve's value (`ProbeInput.Valid.pkt_le`), not by
  `st.c0`, which is not the reserve's value for equal stock.
-/


namespace LeanCubic.UpperBound.OracleDenseF5Recut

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

/-! ## Part 1: The interface with the probe

The probe of the rows' worst comparisons (`OracleDenseF5Probe`) hands this module, for every row
`i`, a signed transfer demand `D_tr i` and possibly a witness of it: two disjoint pieces `X` and `Y`
in the working slot and the spare host of one layout, worth the same to another row and differently
to `i`. We record what the probe guarantees in `ProbeInput.Valid`. -/

section Interface

variable {n K k : ℕ}

/-- The index of layout `a`'s spare host among the special slots. -/
def spI (a : Fin 2) : Fin 8 := ![2, 3] a

/-- The spare host of layout `a` (Lemma A.4). -/
noncomputable def spareHost (r : PrelimV2Ready n K k) (a : Fin 2) : CakeSlot :=
  atom r.lay.S (.sp (spI a))

/-- A witness of a signed transfer demand: a piece `X` of the working slot of layout `lay` and a
piece `Y` of its spare host, worth the same to the row `r_other`. -/
structure SignedRecutWit (k : ℕ) where
  lay : Fin 2
  r_other : Fin k
  X : CakeSlot
  Y : CakeSlot

/-- What the probe hands to Section F.5: the signed transfer demands and their witnesses. -/
structure ProbeInput (k : ℕ) where
  D_tr : Fin k → ℝ
  wit : Fin k → Option (SignedRecutWit k)

/-- The held chart of the last child of a layout record, and nothing without a child. -/
def recHeld (steps : List (ChildStep n K k)) : List (TK.WeightedSlot (Fin k)) :=
  match steps.getLast? with
  | some t => OracleDenseHandOff.lastHeld t
  | none => []

/-- The matching of the last child's account, and `M₀` without a child. -/
def recMatch (M₀ : Fin k ≃ Fin k) (steps : List (ChildStep n K k)) : Fin k ≃ Fin k :=
  match steps.getLast? with
  | some t => OracleDenseHandOff.lastMatch t
  | none => M₀

lemma recHeld_of {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (ht : steps.getLast? = some t) : recHeld steps = OracleDenseHandOff.lastHeld t := by
  unfold recHeld; rw [ht]

lemma recMatch_of {M₀ : Fin k ≃ Fin k} {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (ht : steps.getLast? = some t) : recMatch M₀ steps = OracleDenseHandOff.lastMatch t := by
  unfold recMatch; rw [ht]

/-- **What the probe guarantees.** The demands are nonnegative and fit the anchor at
`K_tax = N^{1245}`. A positive demand has a witness in the retained heavy component `R_B`. The
packet error `pkt` of a neutral back is small against the reserve. Every row's inherited shortfall
on the recut grants exceeds the last child's tolerance by at most its compression error, its packet
error and its demand. And the bank bound of a layout's kept outcome, with every row valuing the
held chart positively and every demand small against it, contradicts the failed restoration. -/
structure ProbeInput.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (R_B : Finset (Fin k)) (pkt : Fin k → ℝ)
    (pr : ProbeInput k) : Prop where
  D_nonneg : ∀ i, 0 ≤ pr.D_tr i
  D_fit : ∀ i, KtaxF k * pr.D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < pr.D_tr i → ∃ w, pr.wit i = some w ∧ w.r_other ∈ R_B ∧ i ∈ R_B ∧
    w.r_other ≠ i ∧ w.X.toSet ⊆ (r.st.layout w.lay).child.W_slot.toSet ∧
    w.Y.toSet ⊆ (spareHost r w.lay).toSet ∧ Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    pr.D_tr i ≤ 6400 * ((k : ℝ) + 4) * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  pkt_nonneg : ∀ i, 0 ≤ pkt i
  pkt_le : ∀ i, pkt i ≤ (k : ℝ) * ypow k 498 * inp.mval V i (optSet (layReserve r.st 0))
  short_bound : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants r.st a (recut a))
        (OracleDenseHandOff.lastHeld t)) (OracleDenseHandOff.lastMatch t) i ≤
      OracleDenseHandOff.lastTol K k inp.j t *
          TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t) +
        r.st.bErr i + pkt i + pr.D_tr i
  no_sig_keepFails : ∀ a t, (steps a).getLast? = some t →
    OracleDenseHandOff.BankOK V inp r.st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
    (∀ i, r.st.bErr i + pkt i + pr.D_tr i ≤
      ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) → False

/-- The demand that Section F.5 funds in row `i`: the largest of the signed transfer demand, the
compression error and the auxiliary demand. -/
noncomputable def demandOf (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ)
    (i : Fin k) : ℝ :=
  max (max (pr.D_tr i) (r.st.bErr i)) (aux i)

lemma le_demandOf_D (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ) (i : Fin k) :
    pr.D_tr i ≤ demandOf r pr aux i := (le_max_left _ _).trans (le_max_left _ _)

lemma le_demandOf_b (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ) (i : Fin k) :
    r.st.bErr i ≤ demandOf r pr aux i := (le_max_right _ _).trans (le_max_left _ _)

lemma le_demandOf_aux (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ) (i : Fin k) :
    aux i ≤ demandOf r pr aux i := le_max_right _ _

end Interface

/-! ## Part 2: The audit data of Section F.5 on the recut grants

We build the data `F5Data` of `OracleDenseAuditF5` from a ready hand-off of the preliminary stage
of `OracleDensePrelimV2`, the two layout records and their recut grants. The retained layout is
`dst`, and the source layout is the other one. In the retained layout, the payment shell is the
shell `T_dst`, cut in the depot-first stock order, and the anchor host is parked whole at the
depot. In the source layout, both `T_dst` and the anchor host are parked whole at the depot, as
Lemma A.2 needs. -/

section Data

open Classical

variable {n K k : ℕ}

/-- The retained layout's pieces other than its shell grant and, at the depot, the anchor host,
followed by its recut grants. -/
noncomputable def retBase (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (a : Fin 2) (cg : Fin k → List CakeSlot) (l : Fin k) : List CakeSlot :=
  (if l = depot₀ inp then
    (((st.layout a).placed l).erase ((st.layout a).shellGrants l)).erase st.anchorHost
  else ((st.layout a).placed l).erase ((st.layout a).shellGrants l)) ++ cg l

/-- The shell grants of layout `a`, by position in the depot-first stock order. -/
noncomputable def shellByPos (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (a : Fin 2) (i : Fin k) : CakeSlot :=
  (st.layout a).shellGrants (shellTitle (depot₀ inp) i)

/-- The two home backups of every title. -/
noncomputable def homeB (r : PrelimV2Ready n K k) (b : Fin 2) (l : Fin k) : CakeSlot :=
  r.lay.S.homeBackup (l, b)

/-- **The audit data of Section F.5** on the recut grants, with retained layout `dst`, recorded
effective values `sR` and `sS` of the two held charts, reserve values `c0`, and demands `dem`. -/
noncomputable def mkF5Data (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (hk : 1 ≤ k)
    (dst : Fin 2) (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    (sR sS c0 dem : Fin k → ℝ) : F5Data k where
  hk := hk
  titleOrder := shellTitle (depot₀ inp)
  shell := atom r.lay.S (.sp (tI dst))
  shellGrants := shellByPos inp r.st dst
  hPart := hP
  anchorHost := r.st.anchorHost
  base := retBase inp r.st dst (recut dst)
  E := recHeld (steps dst)
  sRec := sR
  C := layReserve r.st dst
  M := recMatch inp.M₀ (steps dst)
  srcRest := srcRestOf r.st.anchorHost (atom r.lay.S (.sp (tI dst))) (homeB r 0) (homeB r 1)
    (depot₀ inp) (intactGrants r.st dst.rev (recut dst.rev))
  srcE := recHeld (steps dst.rev)
  srcSRec := sS
  srcC := layReserve r.st dst.rev
  srcM := recMatch inp.M₀ (steps dst.rev)
  demand := dem
  Ktax := KtaxF k
  c0 := c0

end Data

/-! ### What the last child of a layout leaves -/

section LastChild

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k}

/-- The kept proposal of the last child holds the last child's chart and matching. -/
lemma keptProp_last {t : ChildStep n K k} {p : Proposal k} (hp : keptProp t = some p) :
    p.held = OracleDenseHandOff.lastHeld t ∧ p.matching = OracleDenseHandOff.lastMatch t := by
  unfold keptProp at hp
  unfold OracleDenseHandOff.lastHeld OracleDenseHandOff.lastMatch
  split at hp
  · rename_i g T G' M' newA hout
    cases hp; rw [hout]; exact ⟨rfl, rfl⟩
  · rename_i acct kind hout
    cases hp; rw [hout]; exact ⟨rfl, rfl⟩
  · rename_i D i₁ i₂ hout
    cases hp; rw [hout]; exact ⟨rfl, rfl⟩
  · cases hp

/-- **The last child's account on the recut grants.** The recut grants of layout `a`, the last
child's held chart and the layout's reserve cover the call's slot, the chart is inherited, and the
matching is a perfect matching of the call's graph. -/
theorem last_child_facts (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V) (hst : st.Valid j₀ V inp)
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
      have hR := recut_restoreHyp hCw hinp hst hext a hres hrec ht hp hcov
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

end LastChild

/-! ## Part 3: The stock of the ready hand-off

The source layout of Section F.5 swaps the anchor host and the retained layout's shell with home
backups (Lemma A.2). We restate for the ready hand-off of `OracleDensePrelimV2` the facts that
`OracleDenseG3F5Bridge` proves for the stage of Section C.2: the hosts are interchangeable with
every home backup within `5 e_0 c_i` (`v2_home_interchange`), four such errors fit a quarter of
the reserve allowance (`v2_interchange_fits`), and the source layout meets `SwapHyp`
(`v2_swapHyp`). We also need that every row values the anchor host at about `F` of the slot, so
that it can fund every demand (`v2_anchor_val`). -/

section V2Stock

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank_normVal yp_def qS ηS δS)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

lemma v2_sv_pos (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin k) : 0 < r.full.sv a := by
  rw [hr.sv_eq]; exact hinp.mval_pos a

lemma v2_normVal (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin k) (S : Set ℝ) :
    (c2Bank inp r.full.sv).normVal V a S = inp.mval V a S / inp.mval V a inp.W_slot.toSet :=
  c2Bank_normVal hr.sv_eq (v2_sv_pos hinp hr) a S

/-- The reference value `F` of the stock is `F = N^{-3}`. -/
lemma v2_F (hr : r.Valid j₀ V inp) : r.P.F = Fm k := by
  unfold StockParams.F
  rw [hr.P_k, OracleDenseC2Prelim.stockF_eq, AF5_Fm_eq]

/-- **Home backups are interchangeable with the public stock** in the ready hand-off. -/
theorem v2_home_interchange (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (jb : Fin k × Fin 2)
    (rr : Fin r.lay.S.publicStockCount) (i : Fin k)
    (hi : (i, jb.1) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges) :
    |inp.mval V i (r.lay.S.publicStock rr).toSet - inp.mval V i (r.lay.S.homeBackup jb).toSet|
      ≤ 5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet := by
  have hS := hr.stock_valid
  have hnv := fun a S => v2_normVal (V := V) (inp := inp) hinp hr a S
  have hmem : i ∈ r.P.G.readers jb.1 ∪ r.P.G.readers r.P.d_dep := by
    rw [hr.P_frame.1, hr.P_frame.2.2, Finset.mem_union, inp.G.mem_readers, inp.G.mem_readers]
    exact hi
  have h := (hS.hHomeBackupBound jb i hmem).2 rr
  rw [hnv, hnv, hS.hbVal, hnv] at h
  have hw := hinp.mval_pos i
  set w := inp.mval V i inp.W_slot.toSet
  rw [abs_sub_comm]
  have e : inp.mval V i (r.lay.S.homeBackup jb).toSet / w -
      inp.mval V i (r.lay.S.publicStock rr).toSet / w =
      (inp.mval V i (r.lay.S.homeBackup jb).toSet -
        inp.mval V i (r.lay.S.publicStock rr).toSet) / w := by ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw] at h
  have e2 : 5 * r.P.e0 r.lay.S.kind * (inp.mval V i r.lay.S.C0.toSet / w) * w =
      5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet := by
    field_simp
  linarith

/-- The reserve of both layouts is the same. -/
lemma v2_layReserve (hr : r.Valid j₀ V inp) (a : Fin 2) :
    layReserve r.st a = layReserve r.st 0 := by
  unfold layReserve; rw [hr.reserve_eq a, hr.reserve_eq 0]

/-- **The interchange error fits a quarter of the reserve allowance** of `F5Hyp.short_src`. -/
theorem v2_interchange_fits (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2)
    (i : Fin k) :
    4 * (5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) ≤
      a_tol TK.A_trial k inp.j / k * (θf k / 4 * inp.mval V i (optSet (layReserve r.st a))) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hc := mval_nonneg (V := V) (inp := inp) i r.lay.S.C0.toSet
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    positivity
  have hθ := (θf_pos hk).le
  unfold layReserve
  rw [hr.reserve_eq a]
  cases hkind : r.lay.S.kind with
  | equal =>
      simp only [StockParams.e0, mul_zero, zero_mul]
      simp only [ite_true, List.head?_nil]
      have := mval_nonneg (V := V) (inp := inp) i (optSet none)
      positivity
  | comparable =>
      simp only [StockParams.e0, reduceCtorEq, ite_false, List.head?_cons, optSet_some]
      have hq : r.P.q = ypow k 498 := by
        rw [hr.P_prec.1]; unfold qS; rw [yp_def, ypow_def]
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
      have hη : r.P.η = ypow k 1411 := by
        rw [hr.P_prec.2.1]; unfold ηS; rw [yp_def, ypow_def]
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

/-- A piece of reference value `F` is nonempty. -/
lemma v2_nonempty_of_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {S : CakeSlot}
    (h : (c2Bank inp r.full.sv).normVal V r.P.r_ref S.toSet = r.P.F) : S.toSet.Nonempty := by
  rw [v2_normVal hinp hr] at h
  have hF := r.P.hF_pos
  have : 0 < inp.mval V r.P.r_ref S.toSet := by
    by_contra hle
    push Not at hle
    have h0 : inp.mval V r.P.r_ref S.toSet = 0 := le_antisymm hle (mval_nonneg _ _)
    rw [h0, zero_div] at h
    linarith
  exact nonempty_of_pos this

/-- The special slot `i` is the public stock piece `i`. -/
lemma v2_special (hr : r.Valid j₀ V inp) :
    ∃ h8 : 8 ≤ r.lay.S.publicStockCount, ∀ i : Fin 8,
      atom r.lay.S (.sp i) = r.lay.S.publicStock ⟨i.val, Nat.lt_of_lt_of_le i.isLt h8⟩ := by
  obtain ⟨h8, hsp⟩ := hr.stock_valid.hSpecialFromPublic
  exact ⟨h8, fun i => hsp i⟩

/-- Every special slot is nonempty, and two different special slots are disjoint. -/
lemma v2_special_facts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) :
    (∀ i : Fin 8, (atom r.lay.S (.sp i)).toSet.Nonempty) ∧
    (∀ i i' : Fin 8, i ≠ i' → Disjoint (atom r.lay.S (.sp i)).toSet (atom r.lay.S (.sp i')).toSet) ∧
    (∀ (i : Fin 8) (jb : Fin k × Fin 2),
      Disjoint (atom r.lay.S (.sp i)).toSet (r.lay.S.homeBackup jb).toSet) := by
  have hS := hr.stock_valid
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine ⟨fun i => ?_, fun i i' hne => ?_, fun i jb => ?_⟩
  · rw [hsp i]; exact v2_nonempty_of_ref hinp hr (hS.hPubRef _)
  · rw [hsp i, hsp i']
    refine hS.hDisjPub ?_
    intro h
    exact hne (Fin.ext (by simpa using congrArg Fin.val h))
  · rw [hsp i]; exact hS.hDisjPubHome _ jb

/-- Every home backup is nonempty. -/
lemma v2_home_nonempty (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (jb : Fin k × Fin 2) :
    (r.lay.S.homeBackup jb).toSet.Nonempty :=
  v2_nonempty_of_ref hinp hr (hr.stock_valid.hHomeRef jb)

lemma tI_ne_six (a : Fin 2) : tI a ≠ 6 := by fin_cases a <;> decide

/-- **The source layout meets `SwapHyp`**, and the hosts are interchangeable with every backup. -/
theorem v2_swapHyp (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (src : Fin 2)
    (cg : Fin k → List CakeSlot) :
    SwapHyp r.st.anchorHost (atom r.lay.S (.sp (tI src.rev))) (homeB r 0) (homeB r 1)
      (depot₀ inp) (intactGrants r.st src cg) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i r.st.anchorHost.toSet - inp.mval V i (homeB r 0 l).toSet| ≤
        5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i (atom r.lay.S (.sp (tI src.rev))).toSet - inp.mval V i (homeB r 1 l).toSet| ≤
        5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) := by
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  have hA : r.st.anchorHost = atom r.lay.S (.sp 6) := hr.anchor
  have hmem : ∀ {S : CakeSlot} {l : Fin k}, S ∈ (r.st.layout src).placed l →
      S ∈ intactGrants r.st src cg l := fun h => List.mem_append_left _ h
  have hpark := hr.parked src
  have hT : atom r.lay.S (.sp (tO src)) = atom r.lay.S (.sp (tI src.rev)) := by rw [OracleDenseC2Prelim.tO_eq]
  have hAT : (6 : Fin 8) ≠ tI src.rev := fun h => tI_ne_six src.rev h.symm
  refine ⟨⟨hmem (hA ▸ hpark.2.2.2), hmem (hT ▸ hpark.2.2.1),
    fun l => hmem (hr.homes src l 0), fun l => hmem (hr.homes src l 1),
    ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l l' => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hA]; exact ne_of_disj (hdisj _ _ hAT) (hne 6)
  · rw [hA]; exact ne_of_disj (hdh 6 (l, 0)) (hne 6)
  · rw [hA]; exact ne_of_disj (hdh 6 (l, 1)) (hne 6)
  · exact ne_of_disj (hdh _ (l, 0)) (hne _)
  · exact ne_of_disj (hdh _ (l, 1)) (hne _)
  · exact ne_of_disj (hr.stock_valid.hDisjHome (by simp)) (v2_home_nonempty hinp hr (l, 0))
  · rw [hA]; exact hne 6
  · exact hne _
  · intro i l hi
    rw [hA, hsp 6]; exact v2_home_interchange hinp hr (l, 0) _ i hi
  · intro i l hi
    rw [hsp]; exact v2_home_interchange hinp hr (l, 1) _ i hi

/-- **Every row values the anchor host at `99/100` of `F` of the working slot, at least.** -/
theorem v2_anchor_val (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    99 / 100 * (Fm k * inp.mval V i inp.W_slot.toSet) ≤ inp.mval V i r.st.anchorHost.toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h8, hsp⟩ := v2_special hr
  have e := hsp 6
  rw [← hr.anchor] at e
  have h := hr.stock_valid.hPubFTest ⟨(6 : Fin 8).val, Nat.lt_of_lt_of_le (Fin.isLt _) h8⟩ i
  rw [← e, v2_normVal hinp hr, v2_F hr, hr.P_prec.2.2] at h
  have hδ := OracleDenseC2Prelim.δS_τR_le hk
  have hτ := (OracleDenseC2Prelim.τR_pos hk).le
  rw [← AF5_Fm_eq] at hδ
  have hw := hinp.mval_pos i
  have h1 := (abs_le.mp h).1
  have h2 : Fm k - δS k ≤ inp.mval V i r.st.anchorHost.toSet / inp.mval V i inp.W_slot.toSet := by
    linarith
  rw [le_div_iff₀ hw] at h2
  have hF := (Fm_pos hk).le
  nlinarith

end V2Stock

/-! ## Part 4: The hypotheses of Section F.5 on the recut grants

We now prove `F5Hyp` for the data of Part 2 (`mkF5Data_hyp`). The retained layout's grants are
the intact grants of layout `dst` with the shell grants and the anchor host pulled to the front, so
they cover the working slot with the last child's chart and the reserve (Part 2), and every score
is unchanged. The probe's shortfall bound (`ProbeInput.Valid.short_bound`) then gives both
shortfall bounds of `F5Hyp`: the child's tolerance is at most an eighth of `a_j / k`, and the
anchor funds the compression error and the demand at `K_tax = N^{1245}`. -/

section Hyp

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- What the hand-off of Section F.5 knows about the preliminary stage and the two layout
records. -/
structure RecutCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.Valid j₀ V inp
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (r.st.layout a).child (steps a)
  cover : ∀ a t, (steps a).getLast? = some t →
    SetCover (r.st.layout a).child.W_slot.toSet (recut a) (outRest t.input.W_slot t.out)

variable {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma RecutCtx.reserve_le (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) :
    (r.st.layout a).reserve.length ≤ 1 := by
  rw [hc.ready.reserve_eq a]; split_ifs <;> simp

lemma RecutCtx.last (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (hc.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

/-- The last child's facts on the recut grants of layout `a`. -/
lemma RecutCtx.lastFacts (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) :
    SlotCover inp.W_slot (intactGrants r.st a (recut a))
        ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot ++ (layReserve r.st a).toList) ∧
      HeldOK K inp.j (OracleDenseHandOff.lastHeld t) ∧
      inp.G.IsPerfectMatching (OracleDenseHandOff.lastMatch t) :=
  last_child_facts hc.hCw hc.inp_valid hc.ready.st_valid hc.ready.ext_valid a (hc.reserve_le a)
    (hc.record a) ht (hc.cover a t ht)

/-- The anchor host lies whole at the depot, and it is not a shell grant. -/
lemma anchor_facts_v2 (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2) :
    r.st.anchorHost ∈ (r.st.layout a).placed (depot₀ inp) ∧
    ∀ l, r.st.anchorHost ≠ (r.st.layout a).shellGrants l := by
  obtain ⟨hne, hdisj, -⟩ := v2_special_facts hinp hr
  have hA : r.st.anchorHost = atom r.lay.S (.sp 6) := hr.anchor
  refine ⟨hA ▸ (hr.parked a).2.2.2, fun l => ?_⟩
  have hsub : ((r.st.layout a).shellGrants l).toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet := by
    rw [(hr.shells a).1]; exact hr.lay_ok.sgT a l
  have hd : Disjoint r.st.anchorHost.toSet ((r.st.layout a).shellGrants l).toSet := by
    rw [hA]; exact (hdisj 6 (tI a) (fun h => tI_ne_six a h.symm)).mono_right hsub
  exact ne_of_disj hd (hA ▸ hne 6)

/-- **The retained grants are the intact grants, reordered.** -/
lemma retGrants_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    (sR sS c0 dem : Fin k → ℝ) (l : Fin k) :
    (intactGrants r.st dst (recut dst) l).Perm
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).retGrants
        (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shellGrants
        [(mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchorHost] l) := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hS : d.shellGrants (d.titleOrder.symm l) = (r.st.layout dst).shellGrants l := by
    show shellByPos inp r.st dst ((shellTitle (depot₀ inp)).symm l) = _
    unfold shellByPos; rw [Equiv.apply_symm_apply]
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have hsg : (r.st.layout dst).shellGrants l ∈ (r.st.layout dst).placed l :=
    hr.st_valid.shell_placed dst l
  obtain ⟨hAd, hAne⟩ := anchor_facts_v2 hinp hr dst
  unfold F5Data.retGrants F5Data.shellPart
  rw [hS]
  change (intactGrants r.st dst (recut dst) l).Perm (((r.st.layout dst).shellGrants l ::
    if (d.titleOrder.symm l).val = 0 then [r.st.anchorHost] else []) ++
    retBase inp r.st dst (recut dst) l)
  unfold retBase intactGrants
  by_cases hl : l = depot₀ inp
  · have h0 : (d.titleOrder.symm l).val = 0 := hz.mpr hl
    rw [ite_eq_left h0, ite_eq_left hl]
    subst hl
    have h1 := List.perm_cons_erase hsg
    have hA1 : r.st.anchorHost ∈ ((r.st.layout dst).placed (depot₀ inp)).erase
        ((r.st.layout dst).shellGrants (depot₀ inp)) :=
      (List.mem_erase_of_ne (hAne _)).mpr hAd
    have h2 := List.perm_cons_erase hA1
    have h3 := h1.trans (h2.cons _)
    simpa using h3.append_right (recut dst (depot₀ inp))
  · have h0 : ¬ (d.titleOrder.symm l).val = 0 := fun h => hl (hz.mp h)
    rw [ite_eq_right h0, ite_eq_right hl]
    simpa using (List.perm_cons_erase hsg).append_right (recut dst l)

/-- Scores depend only on what each title holds. -/
lemma effScoreOf_congr {g g' : Fin k → List CakeSlot}
    (h : ∀ l, TK.slotListSet (g l) = TK.slotListSet (g' l)) (E : List (TK.WeightedSlot (Fin k))) :
    effScoreOf V inp g E = effScoreOf V inp g' E := by
  funext a l
  unfold effScoreOf EnclosedLevelInput.score
  rw [h l]

/-- `a_{j+1} = a_j / 8`. -/
lemma a_tol_succ (A k j : ℕ) : a_tol A k (j + 1) = a_tol A k j / 8 := by
  unfold a_tol; rw [pow_succ]; ring

/-- The last child's tolerance is at most an eighth of `a_j / k`. -/
lemma lastTol_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (t : ChildStep n K k) :
    OracleDenseHandOff.lastTol K k inp.j t ≤ a_tol TK.A_trial k inp.j / k / 8 := by
  have hlev := childLevel hinp hdense
  have hk : 1 ≤ k := hlev.hk
  have e : a_tol TK.A_trial k (inp.j + 1) / k = a_tol TK.A_trial k inp.j / k / 8 := by
    rw [a_tol_succ]; ring
  have ha : 0 ≤ a_tol TK.A_trial k inp.j / k / 8 := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  unfold OracleDenseHandOff.lastTol
  split
  · rw [← e]; exact hlev.u_le_a
  · rw [← e]; exact hlev.u_le_a
  · rw [e]
  · exact ha

/-- The anchor's tax against the tolerance: `8 ≤ (a_j / k) θ K_tax / 4`, and the packet error
`k N^{-498}` is at most `(a_j / k) θ / 8`. -/
lemma tax_facts (hinp : inp.Valid j₀ V) :
    8 ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) * KtaxF k ∧
    (k : ℝ) * ypow k 498 ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) / 2 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at ha
  have hθ : θf k = ypow k 83 := rfl
  have hp22 := ypow_pos hk 22
  have hp83 := ypow_pos hk 83
  have hp1245 := ypow_pos hk 1245
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  constructor
  · rw [hθ, hK]
    have e : ypow k 1245 = ypow k 105 * ypow k 1140 := ypow_add' k (by norm_num)
    have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
    have h1140 : ypow k 1140 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp1140 := ypow_pos hk 1140
    have hle : ypow k 22 * (ypow k 83 / 4) ≤ a_tol TK.A_trial k inp.j / k * (ypow k 83 / 4) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    rw [le_mul_inv_iff₀ hp1245]
    rw [e, e2]
    have hxy := mul_pos hp22 hp83
    nlinarith [mul_le_mul_of_nonneg_left h1140 hxy.le]
  · rw [hθ]
    have e : ypow k 498 = ypow k 1 * ypow k 497 := ypow_add' k (by norm_num)
    have e2 : ypow k 497 = ypow k 105 * ypow k 392 := ypow_add' k (by norm_num)
    have e3 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
    have hk1 : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
    have h392 : ypow k 392 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have hp392 := ypow_pos hk 392
    have hle : ypow k 22 * (ypow k 83 / 4) / 2 ≤
        a_tol TK.A_trial k inp.j / k * (ypow k 83 / 4) / 2 := by
      have := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ ypow k 83 / 4 by positivity)
      linarith
    have : (k : ℝ) * ypow k 498 = 1 / 1000 * (ypow k 22 * ypow k 83 * ypow k 392) := by
      rw [e, e2, e3, ← hk1]; ring
    rw [this]
    nlinarith [mul_pos hp22 hp83]

end Hyp

section HypMain

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The arithmetic of the retained shortfall bound. -/
lemma short_ret_arith {α τ θ Kt ev c b p D dem q : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 8)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hp : p ≤ q * c) (hq : q ≤ α * (θ / 4) / 2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1)
    (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + p + D ≤ α / 2 * (ev + c + Kt * dem) := by
  have h1 : τ * ev ≤ α / 8 * ev := mul_le_mul_of_nonneg_right hτ hev
  have h2 : α / 8 * ev ≤ α / 2 * ev := by nlinarith
  have h3 : q * c ≤ α * (θ / 4) / 2 * c := mul_le_mul_of_nonneg_right hq hc
  have hαθ : α * (θ / 4) ≤ α := by nlinarith
  have h4 : α * (θ / 4) / 2 * c ≤ α / 2 * c := by nlinarith
  have hαθ0 : 0 ≤ α * (θ / 4) := by positivity
  have hKt0 : 0 ≤ Kt := by
    by_contra hn; push Not at hn
    nlinarith
  have hKt' : 8 ≤ α * Kt := le_trans hKt (by nlinarith)
  have h5 : 2 * dem ≤ α / 2 * (Kt * dem) := by nlinarith
  nlinarith

/-- The arithmetic of the source shortfall bound. -/
lemma short_src_arith {α τ θ Kt ev c b p D dem q : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 8)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hp : p ≤ q * c) (hq : q ≤ α * (θ / 4) / 2) (hθ0 : 0 ≤ θ) (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + p + D ≤ α * (ev + θ / 4 * (c + Kt * dem)) := by
  have h1 : τ * ev ≤ α / 8 * ev := mul_le_mul_of_nonneg_right hτ hev
  have h2 : α / 8 * ev ≤ α * ev := by nlinarith
  have h3 : q * c ≤ α * (θ / 4) / 2 * c := mul_le_mul_of_nonneg_right hq hc
  have hαθ0 : 0 ≤ α * (θ / 4) := by positivity
  have h4 : α * (θ / 4) / 2 * c ≤ α * (θ / 4) * c := by nlinarith
  have h5 : 2 * dem ≤ α * (θ / 4) * (Kt * dem) := by nlinarith
  nlinarith

/-- **`F5Hyp` on the recut grants.** For valid probe data and auxiliary demands that fit the anchor,
the data of Part 2 meet every hypothesis of the Section F.5 stage, whatever the retained layout
`dst`, once the recorded effective values and reserve values are exact. -/
theorem mkF5Data_hyp (hc : RecutCtx C_w j₀ V inp r steps recut) {R_B : Finset (Fin k)}
    {pkt : Fin k → ℝ} {pr : ProbeInput k} (hpr : pr.Valid V inp r steps recut R_B pkt)
    {aux : Fin k → ℝ}
    (hauxle : ∀ i, KtaxF k * aux i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst))) :
    F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux)) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  obtain ⟨hcovS, hheldS, hMS⟩ := hc.lastFacts dst.rev hu
  set dem := demandOf r pr aux with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hE : d.E = OracleDenseHandOff.lastHeld t := recHeld_of ht
  have hM : d.M = OracleDenseHandOff.lastMatch t := recMatch_of ht
  have hEs : d.srcE = OracleDenseHandOff.lastHeld u := recHeld_of hu
  have hMs : d.srcM = OracleDenseHandOff.lastMatch u := recMatch_of hu
  have hCC : layReserve r.st dst.rev = layReserve r.st dst := by
    rw [v2_layReserve hr, v2_layReserve hr dst]
  have hC0 : layReserve r.st 0 = layReserve r.st dst := (v2_layReserve hr dst).symm
  -- the demands
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hpr.D_nonneg a).trans (le_demandOf_D r pr aux a)
  have hdemfit : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (max (pr.D_tr a) (r.st.bErr a)) (aux a) ≤ _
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
  obtain ⟨hKt, hq⟩ := tax_facts hinp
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
      have h2 := lastTol_le hinp hdense u
      have hev := held_effVal_nonneg hheldS hk (V (inp.reader a))
      have hp := hpr.pkt_le a
      rw [hC0] at hp
      have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
      refine h1.trans ?_
      show _ ≤ a_tol TK.A_trial k inp.j / k * (_ + θf k / 4 *
        (inp.mval V a (optSet (layReserve r.st dst.rev)) + KtaxF k * dem a))
      rw [hCC]
      exact short_src_arith hα h2 hev hc' (le_demandOf_b r pr aux a) (le_demandOf_D r pr aux a)
        (hdem0 a) hp hq (θf_pos hk).le hKt)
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
    have h2 := lastTol_le hinp hdense t
    have hev := held_effVal_nonneg hheldR hk (V (inp.reader a))
    have hp := hpr.pkt_le a
    rw [hC0] at hp
    have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    refine h1.trans ?_
    rw [hE]
    have := short_ret_arith hα h2 hev hc' (le_demandOf_b r pr aux a) (le_demandOf_D r pr aux a)
      (hdem0 a) hp hq (θf_pos hk).le hθ1 hKt
    calc _ ≤ _ := this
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

end HypMain

/-! ## Part 5: What the Section F.5 stage tells beyond its guarantees

`runF5SettleOrDivide_spec'` gives each outcome's guarantee `F5Outcome.Sem`. The hand-off needs
three more facts, which we prove along the same tree (`runF5_extra_spec`).

* *The shape of a returned outcome.* With no payment plan, a returned outcome is a discrepancy, a
  completion on the rebalanced grants, a division of the retained account, or a division of the
  two-crop account (`F5DoneShape`). The fragmentation of these grants is checked later.
* *Small crops are small against the source chart.* The crop account's share tests failed, so by
  Lemma A.2 the reserve and the funded anchor are at most `2 d_* / Δ` times the source chart's
  effective value in every row, which is positive.
* *Close shares come with the funded anchor.* The account is the retained account with the reserve
  and the anchor `R`, and `R` funds every demand. -/

section Extra

open Classical

variable {n K k : ℕ}

/-- The outcomes that the Section F.5 stage returns without a payment plan. -/
def F5DoneShape (inp : EnclosedLevelInput n K k) (d : F5Data k) (out : EnclosedLevelOutcome k) :
    Prop :=
  (∃ D i₁ i₂, out = .discrepancy D i₁ i₂) ∨
  (∃ G' xR, IsConsecutiveShellPartition d.hk d.shell G' ∧
    out = .completed (fun l => d.rebGrants G' xR l ++
      if l = d.depot then d.retRest ++ [d.anchor xR] else []) d.M) ∨
  (∃ G' xR sE sC sR kind, IsConsecutiveShellPartition d.hk d.shell G' ∧
    out = .earlyDivision (d.retAcct inp.G G' xR sE sC sR) kind) ∨
  (∃ lR lQ xR Q rate sC sR sQ kind, Carved d.shell Q ∧
    out = .earlyDivision (d.cropAcct inp.G lR lQ xR Q rate sC sR sQ) kind)

/-- What an outcome of the stage tells beyond `F5Outcome.Sem`. -/
def F5Extra (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    F5Outcome k → Prop
  | .done out => F5DoneShape inp d out
  | .smallCrops _ _ _ => ∃ Δ : ℝ, θf k / 2 ≤ Δ ∧ ∀ a,
      0 < TK.wslotEffVal (V (inp.reader a)) d.srcE ∧
      Δ * inp.mval V a (optSet d.srcC) ≤ 2 * dStar k * TK.wslotEffVal (V (inp.reader a)) d.srcE ∧
      Δ * (d.Ktax * d.demand a) ≤ 2 * dStar k * TK.wslotEffVal (V (inp.reader a)) d.srcE
  | .sharesClose acct held C R => ∃ G' xR, IsConsecutiveShellPartition d.hk d.shell G' ∧
      acct = d.retAcct inp.G G' xR 0 0 0 ∧ held = zeroStat d.E ∧ C = d.C ∧ R = d.anchor xR ∧
      ∀ a, d.Ktax * d.demand a ≤ inp.mval V a R.toSet

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- **The decision on the two-crop account** returns a crop division, or small crops. -/
theorem cropDecide_extra (h : F5Hyp V inp d) {xR : ℝ} {Q : CakeSlot} (hQ : Carved d.shell Q)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    {RV QV cV : Fin k → ℝ}
    (hRV : ∀ a, RV a = inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    (hQV : ∀ a, QV a = inp.mval V a Q.toSet) (hcV : ∀ a, cV a = inp.mval V a (optSet d.srcC))
    {res : TwoCropsRefundResult (Fin k)} (hout : A2Out inp.G d.srcM RV QV cV (θf k) res) :
    F5Extra V inp d (cropDecide inp d xR Q RV QV cV res) := by
  have hk := d.hk
  obtain rfl : RV = fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet := funext hRV
  obtain rfl : QV = fun a => inp.mval V a Q.toSet := funext hQV
  obtain rfl : cV = fun a => inp.mval V a (optSet d.srcC) := funext hcV
  set rate := res.refundRate with hrate_def
  set Δ := 1 - ∑ l, rate l with hΔ_def
  have hΔeq : Δ = res.Delta := hout.delta
  have hθΔ : θf k / 2 ≤ Δ := hΔeq ▸ hout.delta_ge
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by have := θf_pos hk; linarith) hθΔ
  set c := fun a => inp.mval V a (optSet d.srcC)
  set R := fun a => inp.mval V a (d.anchorHost.prefixAt xR).toSet
  set Qv := fun a => inp.mval V a Q.toSet
  have hc0 : ∀ a, 0 ≤ c a := fun a => mval_nonneg a _
  have hR0 : ∀ a, 0 ≤ R a := fun a => mval_nonneg a _
  have hQ0 : ∀ a, 0 ≤ Qv a := fun a => mval_nonneg a _
  have hs0 : ∀ a, 0 ≤ TK.wslotEffVal (V (inp.reader a)) d.srcE :=
    fun a => h.src_held.effVal_nonneg hk _
  have hUnn : ∀ a, 0 ≤ d.srcSRec a + Δ * (c a + R a + Qv a) := by
    intro a
    rw [h.src_sRec a]
    have := mul_nonneg hΔpos.le (by linarith [hc0 a, hR0 a, hQ0 a] : 0 ≤ c a + R a + Qv a)
    linarith [hs0 a]
  unfold cropDecide
  simp only []
  split_ifs with hnull hD hR hQd
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, hQ, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, hQ, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, hQ, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, hQ, rfl⟩))
  · -- the small-crop case
    have hpos : ∀ a, 0 < d.srcSRec a + Δ * (c a + R a + Qv a) := by
      intro a
      rcases (hUnn a).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨a, heq.symm⟩ hnull
    have hdst := dStar_pos hk
    have hsmall : ∀ a, Δ * (c a + R a + Qv a) ≤
        2 * dStar k * TK.wslotEffVal (V (inp.reader a)) d.srcE := by
      intro a
      rcases hout.share (fun a => TK.wslotEffVal (V (inp.reader a)) d.srcE) (dStar k) hs0 hdst
          (dStar_le_half hk) with hsm | hrange
      · have hpa : 0 < TK.wslotEffVal (V (inp.reader a)) d.srcE + res.Delta * (c a + R a + Qv a) := by
          rw [← hΔeq, ← h.src_sRec a]; exact hpos a
        have hb := hsm a hpa
        rw [← hΔeq] at hb
        rw [le_div_iff₀ hΔpos] at hb
        linarith
      · exfalso
        obtain ⟨a₁, b₁, -, -, hr⟩ := hrange
        have hg := gGap_le_crop hk
        simp only [← hΔeq, ← h.src_sRec] at hr
        rcases hr with hr | hr | hr
        · exact hD ⟨a₁, b₁, hg.trans hr⟩
        · exact hR ⟨a₁, b₁, hg.trans hr⟩
        · exact hQd ⟨a₁, b₁, hg.trans hr⟩
    refine ⟨Δ, hθΔ, fun a => ⟨?_, ?_, ?_⟩⟩
    · by_contra hn
      push Not at hn
      have hs := le_antisymm hn (hs0 a)
      have h1 := hsmall a
      rw [hs, mul_zero] at h1
      have h2 : c a + R a + Qv a ≤ 0 := by
        by_contra h3; push Not at h3
        have := mul_pos hΔpos h3
        linarith
      have h4 := hpos a
      rw [h.src_sRec a, hs] at h4
      nlinarith [hc0 a, hR0 a, hQ0 a]
    · have h1 := hsmall a
      have : Δ * c a ≤ Δ * (c a + R a + Qv a) :=
        mul_le_mul_of_nonneg_left (by linarith [hR0 a, hQ0 a]) hΔpos.le
      exact this.trans h1
    · have h1 := hsmall a
      have h2 : Δ * (d.Ktax * d.demand a) ≤ Δ * R a := mul_le_mul_of_nonneg_left (hRdem a) hΔpos.le
      have : Δ * R a ≤ Δ * (c a + R a + Qv a) :=
        mul_le_mul_of_nonneg_left (by linarith [hc0 a, hQ0 a]) hΔpos.le
      exact h2.trans (this.trans h1)

/-- **The crop stage** returns a crop division or small crops, or a discrepancy that cannot
happen. -/
theorem cropStage_extra (h : F5Hyp V inp d) {xR : ℝ} {RV : Fin k → ℝ}
    (hRV : ∀ a, RV a = inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchorHost.prefixAt xR).toSet)
    {u i : Fin k} {Q : CakeSlot} {w : ℝ} (hQsub : Q.toSet ⊆ d.shell.toSet)
    (hupos : 0 < inp.mval V u Q.toSet) :
    RWTree.Spec V (F5Extra V inp d) (k + k) (cropStage inp d xR RV u i Q w) := by
  have hQne : Q.toSet.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hupos
    simp [EnclosedLevelInput.mval] at hupos
  have hQ : Carved d.shell Q := Carved.of_subset hQsub hQne
  unfold cropStage
  refine (readSlot_spec V inp Q).bind fun fQ hfQ => ?_
  refine (readOpt_spec V inp d.srcC).map fun fC hfC => ?_
  split_ifs with hA
  · exact cropDecide_extra h hQ hRdem hRV hfQ hfC (a2Res_out _ _ _ _ _ _ _ _ _ hA)
  · exact Or.inl ⟨_, _, _, rfl⟩

/-- **The share stage** without a payment plan returns a completion or a division of the retained
account, or close shares with the funded anchor. -/
theorem shareStage_extra {G' : Fin k → CakeSlot} {xR : ℝ} {RV : Fin k → ℝ}
    (hpart : IsConsecutiveShellPartition d.hk d.shell G')
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet) :
    RWTree.Spec V (F5Extra V inp d) (k + ((k + inp.activeEdges.card) +
        (8 * k + inp.activeEdges.card + 3)))
      (shareStage inp d (fun _ => none) G' xR RV) := by
  unfold shareStage
  refine ((readOpt_spec V inp d.C).bind fun fC hfC => ?_).mono_budget (le_refl _)
  dsimp only
  split_ifs with h0 h1 hE hC hR hnil
  · exact .pure (Or.inr (Or.inl ⟨G', xR, hpart, rfl⟩))
  · exact .pure (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hpart, rfl⟩)))
  · exact .pure (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hpart, rfl⟩)))
  · exact .pure (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hpart, rfl⟩)))
  · exact .pure (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hpart, rfl⟩)))
  · refine RWTree.Spec.mono_budget (?_ : RWTree.Spec V _ (k + inp.activeEdges.card + 0) _)
      (by omega)
    refine (readShell_spec V inp d G').bind fun sv _ => ?_
    exact .pure ⟨G', xR, hpart, rfl, rfl, rfl, rfl, hRdem⟩
  · exact (RWTree.Spec.pure ⟨G', xR, hpart, rfl, rfl, rfl, rfl, hRdem⟩).mono_budget (Nat.zero_le _)

/-- **What the Section F.5 stage tells beyond its guarantees.** -/
theorem runF5_extra_spec (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V) :
    RWTree.Spec V (F5Extra V inp d) (17 * k + 4 * inp.activeEdges.card + 4)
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
    · exact RWTree.Spec.pure (Or.inl ⟨_, _, _, rfl⟩)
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
          exact (cropStage_extra h hRV hdem hQsub hQpos).mono_budget (by omega)
      | passed G' =>
          obtain ⟨hpart, -, -⟩ := ho
          exact shareStage_extra hpart hdem
  · exact (shareStage_extra d.hPart hdem).mono_budget (by omega)

end Extra

/-! ## Part 6: Small crops and close shares on a significant chart cannot follow failed restorations

Both restorations failed (`KeepFails`), so by the probe's guarantee
(`ProbeInput.Valid.no_sig_keepFails`) no layout's kept outcome satisfies the bank bound with every
demand small against its chart. Small crops give exactly this for the source layout
(`smallCrops_false`): the reserve and the funded demands are at most `4 d_* / θ` times the source
chart's effective value. Close shares with a significant held chart give it for the retained
layout (`sharesClose_sig_false`): every row keeps a share `e_* / 2` of the account on the chart. -/

section NoSignificant

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The arithmetic of a small chart: demands and reserve below `y` times the chart. -/
lemma small_arith {s c b p D dem q K w y : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (hb : b ≤ dem) (hD : D ≤ dem) (hp : p ≤ q * c) (hq : 0 ≤ q)
    (hcs : c ≤ w * s) (hdem : K * dem ≤ w * s) (hy : 2 * w / K + q * w ≤ y) :
    b + p + D ≤ y * s := by
  have h1 : dem ≤ w * s / K := by rw [le_div_iff₀ hK]; linarith
  have h2 : 2 * dem ≤ 2 * w / K * s := by
    have : 2 * w / K * s = 2 * (w * s / K) := by ring
    rw [this]; linarith
  have h3 : p ≤ q * w * s := by
    have := mul_le_mul_of_nonneg_left hcs hq
    nlinarith
  have h4 : (2 * w / K + q * w) * s ≤ y * s := mul_le_mul_of_nonneg_right hy hs
  nlinarith

/-- `2 (4 N^{-166}) / K_tax + k N^{-498} (4 N^{-166}) ≤ N^{-100}`. -/
lemma small_coef (hk : 1 ≤ k) :
    2 * (4 * ypow k 166) / KtaxF k + (k : ℝ) * ypow k 498 * (4 * ypow k 166) ≤ ypow k 100 := by
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  rw [hK, div_inv_eq_mul]
  have e1 : ypow k 166 * ypow k 1245 = ypow k 100 * ypow k 1311 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  have e2 : (k : ℝ) * ypow k 498 * ypow k 166 = ypow k 100 * (k * ypow k 1 * ypow k 563) := by
    have h1 : ypow k 498 * ypow k 166 = ypow k 1 * (ypow k 100 * ypow k 563) := by
      rw [← ypow_add' k (show 498 + 166 = 664 by norm_num),
        show ypow k 664 = ypow k 1 * ypow k 663 from ypow_add' k (by norm_num),
        show ypow k 663 = ypow k 100 * ypow k 563 from ypow_add' k (by norm_num)]
    calc (k : ℝ) * ypow k 498 * ypow k 166 = k * (ypow k 498 * ypow k 166) := by ring
      _ = _ := by rw [h1]; ring
  have hk1 : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have h1311 : ypow k 1311 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h563 : ypow k 563 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp := ypow_pos hk 100
  have : 2 * (4 * ypow k 166) * ypow k 1245 + (k : ℝ) * ypow k 498 * (4 * ypow k 166) =
      ypow k 100 * (8 * ypow k 1311 + 4 * (k * ypow k 1) * ypow k 563) := by
    have : (k : ℝ) * ypow k 498 * (4 * ypow k 166) = 4 * ((k : ℝ) * ypow k 498 * ypow k 166) := by
      ring
    rw [this, e2, show 2 * (4 * ypow k 166) * ypow k 1245 = 8 * (ypow k 166 * ypow k 1245) by ring,
      e1]
    ring
  rw [this, hk1]
  have : 8 * ypow k 1311 + 4 * (1 / 1000) * ypow k 563 ≤ 1 := by nlinarith
  nlinarith

/-- `4 d_* / θ = 4 N^{-166}`. -/
lemma dStar_div_θ (hk : 1 ≤ k) {Δ x s : ℝ} (hΔ : θf k / 2 ≤ Δ) (hx : 0 ≤ x)
    (h : Δ * x ≤ 2 * dStar k * s) : x ≤ 4 * ypow k 166 * s := by
  have hθ := θf_pos hk
  have e : dStar k = θf k * ypow k 166 := by
    unfold dStar θf; exact ypow_add' k (by norm_num)
  have h1 : θf k / 2 * x ≤ Δ * x := mul_le_mul_of_nonneg_right hΔ hx
  rw [e] at h
  have h2 : θf k * x ≤ θf k * (4 * ypow k 166 * s) := by nlinarith
  exact le_of_mul_le_mul_left h2 hθ

/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_false (hc : RecutCtx C_w j₀ V inp r steps recut) {R_B : Finset (Fin k)}
    {pkt : Fin k → ℝ} {pr : ProbeInput k} (hpr : pr.Valid V inp r steps recut R_B pkt)
    {aux : Fin k → ℝ} (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux))
      (.smallCrops acct held crops)) : False := by
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovS, hheldS, -⟩ := hc.lastFacts dst.rev hu
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux)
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
    have hdem0 : 0 ≤ demandOf r pr aux i := (hpr.D_nonneg i).trans (le_demandOf_D r pr aux i)
    have hcs := dStar_div_θ hk hΔ hc0' hci
    have hds := dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have hp := hpr.pkt_le i
    have hCC : layReserve r.st 0 = d.srcC := v2_layReserve hc.ready dst.rev |>.symm
    rw [hCC] at hp
    exact small_arith hspos.le hKpos (le_demandOf_b r pr aux i) (le_demandOf_D r pr aux i) hp
      (by have := (ypow_pos hk 498).le; positivity) hcs hds (small_coef hk)

/-- The arithmetic of a significant chart. -/
lemma sig_arith {e K q y b p D dem c R U ev : ℝ} (he : 0 < e) (hK : 0 < K) (hb : b ≤ dem)
    (hD : D ≤ dem) (hKR : K * dem ≤ R) (hp : p ≤ q * c) (hq : 0 ≤ q) (hc : 0 ≤ c) (hR0 : 0 ≤ R)
    (hU : U = ev + c + R) (hev : 0 ≤ ev) (hsig : e * U ≤ 2 * ev)
    (hcoef : 4 / (e * K) + 2 * q / e ≤ y) : b + p + D ≤ y * ev := by
  have hU2 : U ≤ 2 * ev / e := by rw [le_div_iff₀ he]; linarith
  have hd : dem ≤ 2 * ev / (e * K) := by
    rw [le_div_iff₀ (mul_pos he hK)]
    have : K * dem ≤ U := by linarith
    nlinarith
  have hc' : c ≤ 2 * ev / e := le_trans (by linarith) hU2
  have h1 : b + D ≤ 4 / (e * K) * ev := by
    have : 4 / (e * K) * ev = 2 * (2 * ev / (e * K)) := by ring
    rw [this]; linarith
  have h2 : p ≤ 2 * q / e * ev := by
    have := mul_le_mul_of_nonneg_left hc' hq
    have e2 : 2 * q / e * ev = q * (2 * ev / e) := by ring
    rw [e2]; linarith
  have h3 : (4 / (e * K) + 2 * q / e) * ev ≤ y * ev := mul_le_mul_of_nonneg_right hcoef hev
  nlinarith

/-- `4 / (e K_tax) + 2 k N^{-498} / e ≤ N^{-100}` once `e ≥ N^{-390}`. -/
lemma sig_coef (hk : 1 ≤ k) {e : ℝ} (he : ypow k 390 ≤ e) :
    4 / (e * KtaxF k) + 2 * ((k : ℝ) * ypow k 498) / e ≤ ypow k 100 := by
  have hp390 := ypow_pos hk 390
  have he0 : 0 < e := lt_of_lt_of_le hp390 he
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have hk1 : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have key : 4 / (e * KtaxF k) + 2 * ((k : ℝ) * ypow k 498) / e =
      (4 * ypow k 1245 + 2 * ((k : ℝ) * ypow k 498)) / e := by
    rw [hK]; field_simp
  rw [key, div_le_iff₀ he0]
  have e1 : ypow k 1245 = ypow k 100 * ypow k 390 * ypow k 755 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  have e2 : (k : ℝ) * ypow k 498 = ypow k 100 * ypow k 390 * (k * ypow k 1 * ypow k 7) := by
    rw [show ypow k 498 = ypow k 100 * ypow k 398 from ypow_add' k (by norm_num),
      show ypow k 398 = ypow k 390 * ypow k 8 from ypow_add' k (by norm_num),
      show ypow k 8 = ypow k 1 * ypow k 7 from ypow_add' k (by norm_num)]
    ring
  rw [e1, e2, hk1]
  have h755 : ypow k 755 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h7 : ypow k 7 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp100 := ypow_pos hk 100
  have hxy := mul_pos hp100 hp390
  have h1 : 4 * (ypow k 100 * ypow k 390 * ypow k 755) +
      2 * (ypow k 100 * ypow k 390 * (1 / 1000 * ypow k 7)) ≤ ypow k 100 * ypow k 390 := by
    nlinarith [mul_le_mul_of_nonneg_left h755 hxy.le, mul_le_mul_of_nonneg_left h7 hxy.le]
  have h2 : ypow k 100 * ypow k 390 ≤ ypow k 100 * e := mul_le_mul_of_nonneg_left he hp100.le
  linarith

/-- **Close shares on a significant held chart cannot follow failed restorations.** If some row
keeps more than `e_*` of the retained account on the held chart, with `N^{-390} ≤ e_* ≤ 1`, the
shares give every row more than `e_* / 2`, which is the bank bound with small demands. -/
theorem sharesClose_sig_false (hc : RecutCtx C_w j₀ V inp r steps recut) {R_B : Finset (Fin k)}
    {pkt : Fin k → ℝ} {pr : ProbeInput k} (hpr : pr.Valid V inp r steps recut R_B pkt)
    {aux : Fin k → ℝ} (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ} (heS : ypow k 390 ≤ eS) (heS1 : eS ≤ 1)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i)) (mkF5Data inp r hk dst steps recut hP sR sS c0
        (demandOf r pr aux)).E) : False := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux)
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, -⟩ := hc.lastFacts dst ht
  have hE : d.E = OracleDenseHandOff.lastHeld t := recHeld_of ht
  have hpw : ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hp390 := ypow_pos hk 390
  have heS0 : 0 < eS := lt_of_lt_of_le hp390 heS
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
    have : gGap k ≤ ypow k 390 / 2 := by
      unfold gGap
      have e : ypow k 19000 = ypow k 390 * ypow k 18610 := ypow_add' k (by norm_num)
      have h1 : ypow k 18610 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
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
      have e : ypow k 996 = ypow k 390 * ypow k 606 := ypow_add' k (by norm_num)
      have h1 : ypow k 606 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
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
    have hp := hpr.pkt_le a
    have hCC : layReserve r.st 0 = d.C := v2_layReserve hc.ready dst |>.symm
    rw [hCC] at hp
    have hKR : KtaxF k * demandOf r pr aux a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have := sig_arith heS0 hKpos (le_demandOf_b r pr aux a) (le_demandOf_D r pr aux a) hKR hp
      (by have := (ypow_pos hk 498).le; positivity) hc0' hR0 (hUeq a) (hev0 a) (hshr a)
      (sig_coef hk heS)
    show _ ≤ ypow k 100 * TK.wslotEffVal _ _
    rw [← hE]; exact this

end NoSignificant

/-! ## Part 7: The hand-off of Section F.5 on the recut grants

The hand-off `runDenseF5Recut` reads both layouts' held charts and the reserve, builds the audit
data of Part 2 with the retained layout `dst`, and runs the Section F.5 stage without a payment
plan. A returned outcome is passed on. Small crops cannot occur (Part 6). Close shares on a held
chart that is significant in some row cannot occur either. With close shares on a small held chart,
we read the anchor and hand the account to the exits of the preliminary stage (`SmallECallbacks`):
the exit that pays a funded auxiliary demand, the exit that pays a funded compression error or
signed transfer demand (by Lemma D.1 or Proposition 3.3.4), and the calibrated exit. -/

section Runner

open Classical

variable {n K k : ℕ}

/-- What the hand-off gives an exit after close shares on a small held chart: the audit data, the
account with its held chart, reserve and anchor, and the readings of the reserve and the anchor. -/
structure SmallEData (k : ℕ) where
  d : F5Data k
  acct : EnclosedAccount k
  held : List (TK.WeightedSlot (Fin k))
  C : Option CakeSlot
  R : CakeSlot
  cV : Fin k → ℝ
  RV : Fin k → ℝ

/-- The exits of the preliminary stage after close shares on a small held chart, with the
constants of the precision mode (Appendix G.4), the auxiliary demands and the retained layout. -/
structure SmallECallbacks (n K k : ℕ) where
  /-- The trigger `t` of the precision mode. -/
  mode_t : ℝ
  /-- The significance threshold `e_*` of a held chart. -/
  mode_eStar : ℝ
  /-- The auxiliary demand `p_u` of each row. -/
  aux_p : Fin k → ℝ
  /-- The retained layout of Section F.5. -/
  dst : Fin 2
  /-- The exit that pays a funded auxiliary demand of row `u`. -/
  runSmallEAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The exit that pays a funded compression error (Lemma D.1) or signed transfer demand
  (Proposition 3.3.4) of row `u`. -/
  runSmallEPay : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The calibrated exit. -/
  runSmallECalibrated : SmallEData k → RWTree n (EnclosedLevelOutcome k)

/-- Row `u`'s auxiliary demand is funded on the reserve readings `c`. -/
def AuxFundedSE (cb : SmallECallbacks n K k) (c : Fin k → ℝ) (u : Fin k) : Prop :=
  0 < cb.aux_p u ∧ cb.mode_t * c u ≤ KtaxF k * cb.aux_p u

/-- Row `u`'s compression error or signed transfer demand is funded on the reserve readings `c`. -/
def PayFundedSE (r : PrelimV2Ready n K k) (pr : ProbeInput k) (cb : SmallECallbacks n K k)
    (c : Fin k → ℝ) (u : Fin k) : Prop :=
  0 < max (pr.D_tr u) (r.st.bErr u) ∧ cb.mode_t * c u ≤ KtaxF k * max (pr.D_tr u) (r.st.bErr u)

/-- The stage after close shares: read the anchor, check that the held chart is small, and call
an exit. -/
noncomputable def smallEStage (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (pr : ProbeInput k) (cb : SmallECallbacks n K k) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, cb.mode_eStar * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then
      .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
    else if h : ∃ u, AuxFundedSE cb cV u then
      cb.runSmallEAux ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩ h.choose
    else if h : ∃ u, PayFundedSE r pr cb cV u then
      cb.runSmallEPay ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩ h.choose
    else cb.runSmallECalibrated ⟨d, acct, held, C, R, cV, fun a => fR (inp.reader a)⟩

/-- **Section F.5 on the recut grants.** -/
noncomputable def runDenseF5Recut (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (pr : ProbeInput k) (cb : SmallECallbacks n K k)
    (recut : Fin 2 → Fin k → List CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    if hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI cb.dst)))
        (shellByPos inp r.st cb.dst) then
      (readRestore inp ((recHeld (steps cb.dst)).map TK.WeightedSlot.slot)
          (layReserve r.st cb.dst) (fun _ => [])).bind fun oR =>
      (readRestore inp ((recHeld (steps cb.dst.rev)).map TK.WeightedSlot.slot)
          (layReserve r.st cb.dst.rev) (fun _ => [])).bind fun oS =>
        (runF5SettleOrDivide inp
            (mkF5Data inp r hk cb.dst steps recut hP (obsEV inp (recHeld (steps cb.dst)) oR)
              (obsEV inp (recHeld (steps cb.dst.rev)) oS) (fun a => oR.fC (inp.reader a))
              (demandOf r pr cb.aux_p)) (fun _ => none)).bind fun o =>
          match o with
          | .done out => .pure out
          | .smallCrops _ _ _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
          | .sharesClose acct held C R =>
              smallEStage inp r pr cb
                (mkF5Data inp r hk cb.dst steps recut hP (obsEV inp (recHeld (steps cb.dst)) oR)
                  (obsEV inp (recHeld (steps cb.dst.rev)) oS) (fun a => oR.fC (inp.reader a))
                  (demandOf r pr cb.aux_p))
                (fun a => oR.fC (inp.reader a)) acct held C R
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

end Runner

/-! ### The cost of the hand-off -/

section Cost

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Query constant of the hand-off: `(6/64) C_w_f5_recut` covers `2500 A_{j-1}` queries. -/
noncomputable def C_w_f5_recut : ℝ := 30000

lemma C_w_f5_recut_pos : 0 < C_w_f5_recut := by unfold C_w_f5_recut; norm_num

/-- A held chart of the last child has at most `D + 3` slots when the child's accounts have at
most `D`. -/
lemma lastHeld_length_le {t : ChildStep n K k} {D : ℕ}
    (hE : ∀ acct kind, t.out = .earlyDivision acct kind → acct.E.length ≤ D) :
    (OracleDenseHandOff.lastHeld t).length ≤ D + 3 := by
  unfold OracleDenseHandOff.lastHeld
  split
  · simp
  · simp [carveE]
  · rename_i acct kind hout
    have := hE acct kind hout
    omega
  · simp

/-- `divSlotCap K (j + 1) k ≤ A_{j-1} + k`. -/
lemma divSlotCap_mul_k_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) * k ≤ GlobalComplexity.budgetA K (inp.j - 1) + k := by
  have h1 := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have h2 := stockM_le K inp.j
  have h1r : ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) ≤ (GlobalComplexity.stockM K inp.j : ℝ) := by
    exact_mod_cast h1
  have hTj := scaleT_pos_real inp.j
  have hTj1 := scaleT_pos_real (inp.j - 1)
  have hmono : (GlobalComplexity.scaleT (inp.j - 1) : ℝ) ≤ (GlobalComplexity.scaleT inp.j : ℝ) :=
    scaleT_mono (by omega)
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h3 : (K : ℝ) / (GlobalComplexity.scaleT inp.j : ℝ) * k ≤
      GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hTj hTj1]
    have : (K : ℝ) * k * (GlobalComplexity.scaleT (inp.j - 1) : ℝ) ≤
        (K : ℝ) * K * (GlobalComplexity.scaleT (inp.j - 1) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hkK hK0
      exact mul_le_mul_of_nonneg_right this hTj1.le
    nlinarith
  have h4 : ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) * k ≤
      ((K : ℝ) / (GlobalComplexity.scaleT inp.j : ℝ) + 1) * k :=
    mul_le_mul_of_nonneg_right (h1r.trans h2) hk0
  nlinarith

/-- **The hand-off fits `(10/64)` of the level budget**: two readings of held charts with at most
`divSlotCap K (j + 1) + 3` slots, the Section F.5 stage, the reading of the anchor, and an exit
within `(4/64)` of the budget. -/
lemma f5Recut_cost_le {C_w : ℝ} (hCw : C_w_f5_recut ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {H₁ H₂ m₁ m₂ m₃ m₄ m₅ : ℕ}
    (hH₁ : H₁ ≤ divSlotCap K (inp.j + 1) + 3) (hH₂ : H₂ ≤ divSlotCap K (inp.j + 1) + 3)
    (hm₁ : m₁ ≤ restoreReadCost inp H₁ 0) (hm₂ : m₂ ≤ restoreReadCost inp H₂ 0)
    (hm₃ : m₃ ≤ 17 * k + 4 * inp.activeEdges.card + 4) (hm₄ : m₄ ≤ k)
    (hm₅ : (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j) :
    ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have haud := hinp.audience
  unfold C_aud at haud
  have hdk := divSlotCap_mul_k_le hinp hdense
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hA
  set act := inp.activeEdges.card
  have hcost : ∀ {H m : ℕ}, H ≤ divSlotCap K (inp.j + 1) + 3 → m ≤ restoreReadCost inp H 0 →
      (m : ℝ) ≤ A + 5 * k := by
    intro H m hH hm
    unfold restoreReadCost at hm
    have hm' : (m : ℝ) ≤ (H : ℝ) * k + k := by
      have : m ≤ H * k + k := by simpa using hm
      exact_mod_cast this
    have hHr : (H : ℝ) ≤ ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) + 3 := by exact_mod_cast hH
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have c1 := hcost hH₁ hm₁
  have c2 := hcost hH₂ hm₂
  have c3 : (m₃ : ℝ) ≤ 17 * k + 4 * (act : ℝ) + 4 := by exact_mod_cast hm₃
  have c4 : (m₄ : ℝ) ≤ k := by exact_mod_cast hm₄
  have hB : levelWorkBudget C_w K inp.j = C_w * (128 : ℝ) ^ (inp.j - 1) * A :=
    levelWorkBudget_eq_budgetA C_w K inp.j
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (30000 : ℝ) ≤ C_w := by unfold C_w_f5_recut at hCw; exact hCw
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have h6 : 30000 * A ≤ levelWorkBudget C_w K inp.j := by
    rw [hB]
    have : (30000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  push_cast
  nlinarith

end Cost

/-! ### The guarantee of the hand-off -/

section Spec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **What an exit may use after close shares on a small held chart**: the context of the hand-off,
the probe's guarantees, `F5Hyp` for the audit data built from the recut grants, the guarantees of
the share stage (the account, its funded anchor and the agreeing shares), exact readings of the
reserve and the anchor, and that every row keeps at most `e_*` of the account on the held chart. -/
structure SmallECtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (R_B : Finset (Fin k)) (pkt : Fin k → ℝ)
    (pr : ProbeInput k) (cb : SmallECallbacks n K k) (D : SmallEData k) : Prop where
  ctx : RecutCtx C_w j₀ V inp r steps recut
  probe : pr.Valid V inp r steps recut R_B pkt
  hyp : F5Hyp V inp D.d
  data : ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI cb.dst)))
      (shellByPos inp r.st cb.dst)) (sR sS : Fin k → ℝ),
    D.d = mkF5Data inp r hk cb.dst steps recut hP sR sS D.cV (demandOf r pr cb.aux_p)
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ cb.mode_eStar * D.acct.effVal V inp i

/-- **The validity of the exits**: the constants of the precision mode, the auxiliary demands fit
the anchor, and each exit returns an outcome with `AuditPost` within `(4/64)` of the level budget
whenever it is called. -/
structure SmallECallbacks.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (R_B : Finset (Fin k)) (pkt : Fin k → ℝ)
    (pr : ProbeInput k) (cb : SmallECallbacks n K k) : Prop where
  mode_t_pos : 0 < cb.mode_t
  eStar_ge : ypow k 390 ≤ cb.mode_eStar
  eStar_le : cb.mode_eStar ≤ 1
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  aux_spec : ∀ D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D → AuxFundedSE cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEAux D u)
  pay_spec : ∀ D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D →
    (∀ u', ¬ AuxFundedSE cb D.cV u') → PayFundedSE r pr cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEPay D u)
  cal_spec : ∀ D, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D →
    (∀ u, ¬ AuxFundedSE cb D.cV u) → (∀ u, ¬ PayFundedSE r pr cb D.cV u) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallECalibrated D)

/-- **The fragmentation of the outcomes of Section F.5**: every returned outcome of the stage on
the data built from the recut grants with retained layout `dst` satisfies the extended
fragmentation invariant at level `j`. -/
def F5FragOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (dst : Fin 2) : Prop :=
  ∀ (hk : 1 ≤ k) hP (sR sS c0 dem : Fin k → ℝ) out,
    F5DoneShape inp (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) out →
    out.Sem C_w V inp → DenseOutFrag2 K inp.j inp.G inp.reader blk out

/-- The accounts of the Section F.5 stage hold at most three slots more than the held charts. -/
lemma doneShape_Elen {d : F5Data k} {out : EnclosedLevelOutcome k} (h : F5DoneShape inp d out)
    {D : ℕ} (hE : d.E.length ≤ D) (hEs : d.srcE.length ≤ D) (hC : d.C.toList.length ≤ 1)
    (hCs : d.srcC.toList.length ≤ 1) :
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ D + 3 := by
  intro acct kind hout
  rcases h with ⟨D', i₁, i₂, rfl⟩ | ⟨G', xR, -, rfl⟩ | ⟨G', xR, sE, sC, sR, kd, -, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR, sQ, kd, -, rfl⟩
  · cases hout
  · cases hout
  · cases hout
    simp only [F5Data.retAcct, F5Data.retE, setStat, plainEntries, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  · cases hout
    simp only [F5Data.cropAcct, F5Data.cropNew, zeroStat, rateEntries, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega

/-- The held charts of both layouts have at most `divSlotCap K (j + 1) + 3` slots. -/
lemma recHeld_length_le (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1)) (a : Fin 2) :
    (recHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
  obtain ⟨t, ht⟩ := hc.last a
  rw [recHeld_of ht]
  exact lastHeld_length_le (hElen a t (List.mem_of_getLast? ht))

lemma divSlotCap_add_six (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    divSlotCap K (inp.j + 1) + 3 + 3 ≤ divSlotCap K inp.j := by
  have hH : inp.j ≤ H_levels K := hdense
  rw [divSlotCap_step hH]
  have : 0 < divSlotCap K (inp.j + 1) := by unfold divSlotCap; positivity
  omega

/-- The shells of the retained layout are the consecutive cut of `T_dst`. -/
lemma shellByPos_part (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (a : Fin 2) :
    IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI a))) (shellByPos inp r.st a) := by
  have h := (hr.shells a).2 hk
  have e : shellByPos inp r.st a = fun i => r.lay.sg a (shellTitle (depot₀ inp) i) := by
    funext i; unfold shellByPos; rw [(hr.shells a).1]
  rw [e]; exact h

/-- **The hand-off of Section F.5 on the recut grants.** For `C_w ≥ C_w_f5_recut`, with the
records of both layouts, valid probe data and valid exits, and the fragmentation of the stage's
outcomes, `runDenseF5Recut` returns an outcome with `AuditPost` (verified, `DenseOutFrag2` at level
`j`, at most `divSlotCap K j` held slots) within `(10/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseF5Recut_spec {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k}
    (hpr : pr.Valid V inp r steps recut R_B pkt) {cb : SmallECallbacks n K k}
    (hcb : cb.Valid C_w j₀ V inp blk r steps recut R_B pkt pr)
    (hfrag : F5FragOK C_w V inp blk r steps recut cb.dst) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5Recut inp r steps pr cb recut) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw0 : 0 ≤ C_w := le_trans C_w_f5_recut_pos.le hCw
  have hP := shellByPos_part hr hk cb.dst
  unfold runDenseF5Recut
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hP)]
  set dst := cb.dst with hdst
  have hH₁ := recHeld_length_le hc hElen dst
  have hH₂ := recHeld_length_le hc hElen dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (layReserve r.st dst) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)) := fun a => hoR.2.1 a
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr cb.aux_p) with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp hc hpr hcb.aux_le hk dst hP hsR hsS hc0
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  have hboth := OracleDenseNarrowPay.spec_and
    (runF5SettleOrDivide_spec' C_w hCw0 hF hinp hdense hplan) (runF5_extra_spec hF hinp)
  refine (SpecDep.of_spec hboth).bind fun o m₃ ⟨⟨hosem, hoext⟩, hm₃⟩ => ?_
  -- the lengths of the held charts and of the stage's accounts
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₁
  have hlenEs : d.srcE.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₂
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
    fun m₄ m₅ h4 h5 => f5Recut_cost_le hCw hinp hdense (by simpa using hH₁) (by simpa using hH₂)
      hm₁ hm₂ hm₃ h4 h5
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hfrag hk hP sR sS c0 _ out hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := doneShape_Elen hoext hlenE hlenEs (hlenC dst) (hlenC dst.rev) acct kind hout
        exact h.trans (divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false hc hpr hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEStage
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          cb.mode_eStar * acct.effVal V inp i),
          SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb
            ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ := fun hsmall =>
        { ctx := hc
          probe := hpr
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      split_ifs with hsig hAux hPay
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false hc hpr hk dst hP hcb.eStar_ge hcb.eStar_le hosem
          ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ ⟨i, ?_⟩
        rw [hU i, ← hF.sRec i]
        exact hi
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        exact (hcb.aux_spec _ _ (hctx hsmall) hAux.choose_spec).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux
        exact (hcb.pay_spec _ _ (hctx hsmall) hAux hPay.choose_spec).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux hPay
        exact (hcb.cal_spec _ (hctx hsmall) hAux hPay).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

end Spec

/-! ## Part 8: The fragmentation of the stage's outcomes

We discharge `F5FragOK`. The outcomes of the stage hold the pieces of one layout, reordered,
with a few changes: the rebalanced shells replace the shell grants, the anchor host is cut, and in
the two-crop account two hosts and two home backups move. We first generalize
`OracleDensePrelimV2.ownPieces_layout`: any consecutive cut of a shell in the depot-first stock
order, a few titles whose home pair is broken, and further pieces counted one by one
(`shapeRuns`). -/

section Shape

open LeanCubic.UpperBound.OracleDenseC2Prelim (nf_le_m)

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The family pieces of a title in a block-ordered shape: its base, its shell grant unless it is
the depot, and its home pair unless the pair is promoted or broken. -/
noncomputable def famOf (L : LayV2 k P) (Fs : Fin k → CakeSlot) (Eh : Finset (Fin k))
    (t : Fin k) : List CakeSlot :=
  [L.base t] ++ ((if t = L.d then [] else [Fs t]) ++
    (if UnpromT L.S t ∧ t ∉ Eh then [atom L.S (.home t 0), atom L.S (.home t 1)] else []))

/-- **The runs of a block-ordered shape.** If title `t` holds, up to order, its family pieces and
further pieces `X t`, the runs over the joint blocks are three per block, one for the depot, one
per promoted or broken home pair and one per further piece, and each title holds at most four
family pieces. -/
theorem shapeRuns {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool} {L : LayV2 k P}
    (hL : LayOKV2 L B V ne) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ))
    (hbase : IsConsecutiveShellPartition hk (atom L.S .baseR)
      fun p => L.base ((stockOrder k).symm p))
    {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle L.d i))
    (hc : ContigBlk (blk ∘ (stockOrder k).symm)) (Eh : Finset (Fin k))
    (X : Fin k → List CakeSlot) {g : Fin k → List CakeSlot}
    (hg : ∀ t, (g t).Perm (famOf L Fs Eh t ++ X t)) (hpw : GrantsPW g) :
    blockRuns blk g ≤ 3 * (Finset.univ.image blk).card + 1 + 200 * P.m + Eh.card +
        ∑ t, (X t).length ∧ ∀ t, (g t).length ≤ 4 + (X t).length := by
  classical
  have hS := hL.stock
  set σ := stockOrder k
  set p0 : Fin k → List CakeSlot := fun t => [L.base t]
  set p1 : Fin k → List CakeSlot := fun t => if t = L.d then [] else [Fs t]
  set p2 : Fin k → List CakeSlot := fun t =>
    if UnpromT L.S t ∧ t ∉ Eh then [atom L.S (.home t 0), atom L.S (.home t 1)] else []
  have hperm : ∀ t, (g t).Perm (p0 t ++ (p1 t ++ (p2 t ++ X t))) := by
    intro t
    refine (hg t).trans ?_
    unfold famOf
    simp only [List.append_assoc]
    rfl
  have hR := hpw.perm hperm
  obtain ⟨h0, h1r, -⟩ := hR.split
  obtain ⟨h1, h2r, -⟩ := h1r.split
  obtain ⟨h2, hX, -⟩ := h2r.split
  have r0 : blockRuns blk p0 ≤ (Finset.univ.image blk).card := by
    have e : p0 = famGrants (fun p => L.base (σ.symm p)) σ ∅ := funext fun t =>
      (famGrants_base L.base t).symm
    have := blockRuns_famGrants_le hbase blk σ hc ∅
    rw [e]; simpa using this
  have r1 : blockRuns blk p1 ≤ (Finset.univ.image blk).card + 1 := by
    have e : p1 = famGrants (skipFam (fun i => Fs (shellTitle L.d i)) (σ L.d)) σ {σ L.d} :=
      funext fun t => (famGrants_shell (hk := hk) L.d Fs t).symm
    have := blockRuns_famGrants_le (skipFam_consec hFs (σ L.d)) blk σ hc {σ L.d}
    rw [e]; simpa using this
  have r2 : blockRuns blk p2 ≤ (Finset.univ.image blk).card + ((promTitles L.S).card + Eh.card) := by
    have hU : ∀ t, TK.slotListSet (p2 t) =
        TK.slotListSet (famGrants (pairSlot L.S hPk) σ ((promTitles L.S ∪ Eh).image σ) t) := by
      intro t
      have hmem : σ t ∈ (promTitles L.S ∪ Eh).image σ ↔ ¬ (UnpromT L.S t ∧ t ∉ Eh) := by
        simp only [Finset.mem_image, Finset.mem_union, promTitles, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, hut⟩
          have : u = t := σ.injective hut
          subst this
          tauto
        · intro h
          refine ⟨t, ?_, rfl⟩
          tauto
      simp only [p2, famGrants]
      by_cases hu : UnpromT L.S t ∧ t ∉ Eh
      · rw [ite_eq_left hu, ite_eq_right (fun h => (hmem.mp h) hu), TK.slotListSet_singleton,
          ← homes_pairSlot hL.adj hPk hpos t]
        rw [TK.slotListSet_cons, TK.slotListSet_singleton]
        show (L.S.homeBackup (t, 0)).toSet ∪ (L.S.homeBackup (t, 1)).toSet = _
        rw [hS.hUnpromotedEq _ hu.1.1, hS.hUnpromotedEq _ hu.1.2]
      · rw [ite_eq_right hu, ite_eq_left (hmem.mpr hu)]
    have e : blockRuns blk p2 =
        blockRuns blk (famGrants (pairSlot L.S hPk) σ ((promTitles L.S ∪ Eh).image σ)) :=
      blockRuns_congr blk fun b => by simp only [grantUnion, hU]
    have := blockRuns_famGrants_le (pairSlot_consec hL.adj hPk hk) blk σ hc
      ((promTitles L.S ∪ Eh).image σ)
    rw [e]
    refine this.trans (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_union_le _ _)) _)
  have rX : blockRuns blk X ≤ ∑ t, (X t).length := blockRuns_le_length blk hX
  have hprom := card_promTitles_le hS
  have hruns : blockRuns blk g ≤
      blockRuns blk p0 + (blockRuns blk p1 + (blockRuns blk p2 + blockRuns blk X)) := by
    rw [blockRuns_perm blk hperm]
    have a0 := blockRuns_append_le blk hR
    have a1 := blockRuns_append_le blk h1r
    have a2 := blockRuns_append_le blk h2r
    omega
  refine ⟨by omega, fun t => ?_⟩
  have hl : (g t).length = (p0 t).length + ((p1 t).length + ((p2 t).length + (X t).length)) := by
    have := (hperm t).length_eq
    simpa only [List.length_append] using this
  have hp1 : (p1 t).length ≤ 1 := by simp only [p1]; split_ifs <;> simp
  have hp2 : (p2 t).length ≤ 2 := by simp only [p2]; split_ifs <;> simp
  have hp0 : (p0 t).length = 1 := rfl
  omega

end Shape

/-! ### From a decomposition of the grants to the extended invariant -/

section FragDecomp

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k}

/-- The extended invariant depends only on what each title holds, up to order. -/
lemma frag2_perm {β : Type*} [DecidableEq β] {G : BipOpenGraph (Fin k) (Fin k)}
    {rd : Fin k → Fin n} {blk : Fin k → β} {K j : ℕ} {g g' : Fin k → List CakeSlot}
    (h : DenseGrantsFrag2 K j G rd blk g') (hp : ∀ l, (g l).Perm (g' l)) :
    DenseGrantsFrag2 K j G rd blk g := by
  obtain ⟨o, e, hW⟩ := h
  refine ⟨o, e, fun l => (hp l).length_eq ▸ hW.len_le l, hW.o_le, hW.o_priv, hW.wsum, hW.esum, ?_⟩
  rw [blockRuns_perm blk hp]; exact hW.runs

/-- **The extended invariant from a decomposition.** If the grants `g` of layout `a`'s working slot
hold, title by title and up to order, the family pieces of a block-ordered shape (with any
consecutive shell cut and at most two broken home pairs), further pieces `X` with at most
`1500 m + 400` in total, and the recut grants of the layout's record, then `g` satisfies the
extended fragmentation invariant at level `j`. -/
theorem frag_of_decomp (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (r.st.layout a).child steps)
    (hshrink : ∀ t ∈ steps, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (r.st.layout a).child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V (r.st.layout a).child.G (r.st.layout a).child.reader blk
      (listGrants steps) recut)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk g := by
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  subst hsteps
  have hst := hr.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l).Perm (pl l ++ (recut l ++ [])) := by
    intro l; simpa [hpl, List.append_assoc] using hg l
  have hpw' : GrantsPW fun l => pl l ++ (recut l ++ []) := hpw.perm hperm
  have hpwpl : GrantsPW pl := by
    have := hpw'.split.1
    exact this
  obtain ⟨hruns, hlen⟩ := shapeRuns (blk := blk) hk hr.lay_ok hr.P_k hr.pos_eq (hr.base_raw hk) hFs
    hc Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl (fun _ => []) hpw'
    (fun l => (X l).length) (fun l => by
      have := hlen l
      simp only [List.length_nil, add_zero]
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      have e : (fun l => pl l ++ ([] : List CakeSlot)) = pl := funext fun l => List.append_nil _
      rw [e]
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 3 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 3 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact frag2_perm hfrag hperm

end FragDecomp

/-! ### The outcomes on the retained layout

A division of the retained account holds the retained layout's pieces with the rebalanced shell
grants in place of the shell grants and the anchor's suffix in place of the anchor host. A
completion also hands the held chart, the reserve and the anchor's prefix to the depot. -/

section RetShape

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k}

/-- The special slots that layout `a` parks at the depot, other than the anchor host. -/
def ex5 (nf : ℕ) (a : Fin 2) : List (AIdx k nf) := [.sp (wO a), .sp (tO a), .sp 2, .sp 3, .sp 7]

/-- The pieces of layout `a` at title `l` other than its shell grant and the anchor host. -/
noncomputable def restPl (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (l : Fin k) : List CakeSlot :=
  [r.lay.base l] ++ ([atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)] ++
    ((armsAt r.lay l).map (atom r.lay.S) ++
      (if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
        r.lay.depT.map Prod.fst else [])))

/-- The pieces of layout `a` at title `l`: the shell grant, at the depot the anchor host, and the
rest. -/
lemma placed_perm (hr : r.Valid j₀ V inp) (a : Fin 2) (l : Fin k) :
    ((r.st.layout a).placed l).Perm
      (((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        restPl inp r a l) := by
  rw [hr.placed_eq, placedL_eq, (hr.shells a).1, hr.anchor]
  unfold restPl heldAt
  rw [hr.lay_d]
  rw [← Multiset.coe_eq_coe]
  by_cases hl : l = depot₀ inp
  · simp only [hl, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, extraV2, ex5,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero, List.cons_append, List.nil_append]
    abel
  · simp only [hl, ↓reduceIte, List.map_cons, List.append_nil,
      ← Multiset.cons_coe, ← Multiset.singleton_add, List.cons_append, List.nil_append]
    abel

/-- The intact grants are the shell grant, at the depot the anchor host, and the retained base. -/
lemma intact_perm_retBase (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (l : Fin k) :
    (intactGrants r.st a cg l).Perm
      (((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        retBase inp r.st a cg l) := by
  have hsg : (r.st.layout a).shellGrants l ∈ (r.st.layout a).placed l :=
    hr.st_valid.shell_placed a l
  obtain ⟨hAd, hAne⟩ := anchor_facts_v2 hinp hr a
  unfold retBase intactGrants
  by_cases hl : l = depot₀ inp
  · rw [ite_eq_left hl, ite_eq_left hl]
    subst hl
    have h1 := List.perm_cons_erase hsg
    have hA1 : r.st.anchorHost ∈ ((r.st.layout a).placed (depot₀ inp)).erase
        ((r.st.layout a).shellGrants (depot₀ inp)) :=
      (List.mem_erase_of_ne (hAne _)).mpr hAd
    have h2 := List.perm_cons_erase hA1
    have h3 := h1.trans (h2.cons _)
    simpa using h3.append_right (cg (depot₀ inp))
  · rw [ite_eq_right hl, ite_eq_right hl]
    simpa using (List.perm_cons_erase hsg).append_right (cg l)

/-- The retained base is the rest of the layout's pieces and the recut grants. -/
lemma retBase_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (l : Fin k) :
    (retBase inp r.st a cg l).Perm (restPl inp r a l ++ cg l) := by
  have h1 := intact_perm_retBase (cg := cg) hinp hr a l
  have h2 : (intactGrants r.st a cg l).Perm
      ((((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        restPl inp r a l) ++ cg l) := (placed_perm hr a l).append_right (cg l)
  rw [List.append_assoc] at h2
  exact (List.perm_append_left_iff _).mp (h1.symm.trans h2)

/-- The further pieces of a division of the retained account: at the depot the depot's new shell
grant and the anchor's suffix, the promoted home backups, the arms, and at the depot the other
special slots and the leftover. -/
noncomputable def Xret (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (Fs : Fin k → CakeSlot) (suf : CakeSlot) (l : Fin k) : List CakeSlot :=
  (if l = depot₀ inp then [Fs l, suf] else []) ++
    ((if UnpromT r.lay.S l then [] else [atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)]) ++
      ((armsAt r.lay l).map (atom r.lay.S) ++
        (if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
          r.lay.depT.map Prod.fst else [])))

/-- **A division of the retained account decomposes**: up to order, title `l` holds its family
pieces with the rebalanced shell grants, the further pieces `Xret`, and its recut grants. -/
lemma rebGrants_perm (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants G' xR l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) l ++ recut dst l) := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have e1 : d.rebGrants G' xR l = (G' ((shellTitle (depot₀ inp)).symm l) ::
      (if l = depot₀ inp then [r.st.anchorHost.suffixAt xR] else [])) ++
      retBase inp r.st dst (recut dst) l := by
    unfold F5Data.rebGrants F5Data.retGrants F5Data.shellPart
    by_cases hl : l = depot₀ inp
    · rw [ite_eq_left (hz.mpr hl), ite_eq_left hl]; rfl
    · rw [ite_eq_right (fun h => hl (hz.mp h)), ite_eq_right hl]; rfl
  rw [e1]
  refine ((retBase_perm hinp hr dst (recut dst) l).append_left _).trans ?_
  rw [← List.append_assoc]
  refine List.Perm.append_right _ ?_
  unfold famOf Xret restPl
  rw [hr.lay_d]
  rw [← Multiset.coe_eq_coe]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) <;>
      simp only [hu, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true,
        List.cons_append, List.nil_append, List.append_nil,
        ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add] <;> abel
  · by_cases hu : UnpromT r.lay.S l <;>
      simp only [hl, hu, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true,
        List.cons_append, List.nil_append, List.append_nil,
        ← Multiset.cons_coe, ← Multiset.singleton_add] <;> abel

/-- The further pieces of a division of the retained account are few. -/
lemma sum_Xret_le (hr : r.Valid j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot) :
    ∑ l, (Xret inp r a Fs suf l).length ≤ 1006 * r.P.m + 31 := by
  classical
  have hS := hr.stock_valid
  have hprom := card_promTitles_le hS
  have hnf := OracleDenseC2Prelim.nf_le_m hS
  have hdep := hr.depT_len
  have e : ∀ l, (Xret inp r a Fs suf l).length =
      (if l = depot₀ inp then 7 + r.lay.depT.length else 0) +
        (if UnpromT r.lay.S l then 0 else 2) + nArmOf r.lay.site r.lay.d l := by
    intro l
    unfold Xret
    rw [← length_armsAt]
    by_cases hl : l = depot₀ inp
    · subst hl
      by_cases hu : UnpromT r.lay.S (depot₀ inp) <;> simp [hu, ex5] <;> omega
    · by_cases hu : UnpromT r.lay.S l
      · simp [hl, hu]
      · simp [hl, hu]; omega
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ l : Fin k, (if UnpromT r.lay.S l then 0 else 2) = 2 * (promTitles r.lay.S).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    unfold promTitles
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp_all
  rw [h2, sum_nArmOf]
  omega

end RetShape

/-! ### The two-crop account on the source layout

The two-crop account holds the source layout's pieces with four moves (the anchor host to `lR`,
the retained layout's shell to `lQ`, and two home backups to the depot) and with the hosts cut
around the crops. We count pieces as multisets: the family pieces of a block-ordered shape with
the two titles `lR`, `lQ` as broken home pairs, and the recut grants, are among the account's
grants, and only one piece more than the layout's pieces remains. -/

section CropShape

open Classical

variable {n K k : ℕ}

/-- Moving a piece, counted as multisets. -/
lemma movePiece_add {Y : CakeSlot} {a b : Fin k} {g : Fin k → List CakeSlot} (hY : Y ∈ g a)
    (l : Fin k) :
    (movePiece Y a b g l : Multiset CakeSlot) + (if a ≠ b ∧ l = a then {Y} else 0) =
      (g l : Multiset CakeSlot) + (if a ≠ b ∧ l = b then {Y} else 0) := by
  unfold movePiece
  by_cases hab : a = b
  · simp [hab]
  · by_cases hla : l = a
    · subst hla
      have hlb : ¬ l = b := hab
      simp only [hab, ↓reduceIte, ne_eq, not_false_eq_true, true_and, and_false, add_zero]
      rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add, Multiset.cons_erase hY]
    · by_cases hlb : l = b
      · subst hlb
        simp only [hab, hla, ↓reduceIte, ne_eq, not_false_eq_true, and_false, add_zero, and_true]
        rw [← Multiset.cons_coe, add_comm, Multiset.singleton_add]
      · simp [hab, hla, hlb]

/-- A sub-multiset gives a decomposition of a list. -/
lemma perm_of_le {g f c : List CakeSlot}
    (h : (f : Multiset CakeSlot) + c ≤ g) :
    g.Perm (f ++ (((g : Multiset CakeSlot) - (f + c)).toList) ++ c) := by
  rw [← Multiset.coe_eq_coe]
  have e := add_tsub_cancel_of_le h
  rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_toList]
  conv_lhs => rw [← e]
  exact add_right_comm _ _ _

/-- A multiset below `c + z` avoiding every element of `z` is below `c`. -/
lemma le_of_le_add_disj {s c z : Multiset CakeSlot} (h : s ≤ c + z) (hz : ∀ x ∈ z, x ∉ s) :
    s ≤ c := by
  rw [Multiset.le_iff_count] at h ⊢
  intro x
  by_cases hx : x ∈ z
  · rw [Multiset.count_eq_zero.mpr (hz x hx)]; exact Nat.zero_le _
  · have := h x
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hx, add_zero] at this
    exact this

end CropShape

section CropDecomp

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- A nonempty piece disjoint from every piece of a list is not in the list. -/
lemma not_mem_of_disj {x : CakeSlot} {L : List CakeSlot} (hx : x.toSet.Nonempty)
    (h : ∀ y ∈ L, Disjoint x.toSet y.toSet) : x ∉ (L : Multiset CakeSlot) := by
  intro hm
  have := h x (Multiset.mem_coe.mp hm)
  obtain ⟨z, hz⟩ := hx
  exact Set.disjoint_left.mp this hz hz

/-- Where the family pieces and the recut grants of layout `a` lie. -/
lemma famOf_recut_where (hr : r.Valid j₀ V inp) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) {y : CakeSlot}
    (hy : y ∈ famOf r.lay (r.lay.sg a) Eh l ++ recut a l) :
    y.toSet ⊆ (atom r.lay.S .baseR).toSet ∨ y.toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet ∨
      (l ∉ Eh ∧ (y = atom r.lay.S (.home l 0) ∨ y = atom r.lay.S (.home l 1))) ∨
      y.toSet ⊆ (atom r.lay.S (.sp (wI a))).toSet := by
  rcases List.mem_append.mp hy with hy | hy
  · unfold famOf at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (hr.lay_ok.baseS l)
    · split_ifs at hy
      · simp at hy
      · rw [List.mem_singleton] at hy; subst hy; exact Or.inr (Or.inl (hr.lay_ok.sgT a l))
    · split_ifs at hy with hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hu.2, hy⟩))
      · simp at hy
  · obtain ⟨t, ht⟩ := hc.last a
    have hsub := (hc.cover a t ht).grant_subset l
    rw [hr.W_slot a] at hsub
    exact Or.inr (Or.inr (Or.inr ((OracleDenseAuditG3.subset_slotListSet hy).trans hsub)))

lemma tI_rev_ne (a : Fin 2) : tI a ≠ tI a.rev := by fin_cases a <;> decide
lemma tI_ne_wI_rev (a : Fin 2) : tI a ≠ wI a.rev := by fin_cases a <;> decide
lemma six_ne_wI (a : Fin 2) : (6 : Fin 8) ≠ wI a := by fin_cases a <;> decide

/-- A special slot other than the source layout's working slot and shell avoids its family pieces
and recut grants. -/
lemma special_not_mem (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k)
    {i : Fin 8} (hiT : i ≠ tI a) (hiW : i ≠ wI a) :
    atom r.lay.S (.sp i) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine not_mem_of_disj (hne i) fun y hy => ?_
  rcases famOf_recut_where hr hc a Eh l hy with h | h | ⟨-, rfl | rfl⟩ | h
  · rw [hsp i]; exact (hr.stock_valid.hDisjBaseAll.1 _).symm.mono_right h
  · exact (hdisj i (tI a) hiT).mono_right h
  · exact hdh i (l, 0)
  · exact hdh i (l, 1)
  · exact (hdisj i (wI a) hiW).mono_right h

/-- A home backup of a broken pair avoids the family pieces and recut grants of its title. -/
lemma home_not_mem (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) {Eh : Finset (Fin k)} {l : Fin k}
    (hl : l ∈ Eh) (b : Fin 2) :
    atom r.lay.S (.home l b) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  obtain ⟨-, -, hdh⟩ := v2_special_facts hinp hr
  refine not_mem_of_disj (v2_home_nonempty hinp hr (l, b)) fun y hy => ?_
  rcases famOf_recut_where hr hc a Eh l hy with h | h | ⟨hn, -⟩ | h
  · exact (hr.stock_valid.hDisjBaseAll.2.1 (l, b)).symm.mono_right h
  · exact (hdh (tI a) (l, b)).symm.mono_right h
  · exact absurd hl hn
  · exact (hdh (wI a) (l, b)).symm.mono_right h

end CropDecomp

section CropMain

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The family pieces of a title are among the layout's pieces. -/
lemma famOf_le_placed (hr : r.Valid j₀ V inp) (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) :
    (famOf r.lay (r.lay.sg a) Eh l : Multiset CakeSlot) ≤
      ((r.st.layout a).placed l : Multiset CakeSlot) := by
  have hp := placed_perm hr a l
  rw [← Multiset.coe_eq_coe] at hp
  rw [hp, Multiset.le_iff_exists_add]
  refine ⟨((if l = depot₀ inp then [r.lay.sg a l] else []) ++
    ((if l = depot₀ inp then [r.st.anchorHost] else []) ++
      ((if UnpromT r.lay.S l ∧ l ∉ Eh then [] else
        [atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)]) ++
      ((armsAt r.lay l).map (atom r.lay.S) ++
        (if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
          r.lay.depT.map Prod.fst else []))))), ?_⟩
  unfold famOf restPl
  rw [hr.lay_d, (hr.shells a).1]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) ∧ depot₀ inp ∉ Eh
    · rw [ite_eq_left hu, ite_eq_left hu]
      simp only [ite_true, List.cons_append, List.nil_append]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel
    · rw [ite_eq_right hu, ite_eq_right hu]
      simp only [ite_true, List.cons_append, List.nil_append]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel
  · by_cases hu : UnpromT r.lay.S l ∧ l ∉ Eh
    · rw [ite_eq_left hu, ite_eq_left hu]
      simp only [hl, ite_false, List.cons_append, List.nil_append, List.append_nil]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    · rw [ite_eq_right hu, ite_eq_right hu]
      simp only [hl, ite_false, List.cons_append, List.nil_append, List.append_nil]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
      abel

end CropMain

section CropLe

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The four moves of the source layout, counted as multisets. -/
lemma swap_add (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (src : Fin 2)
    (cg : Fin k → List CakeSlot) (lR lQ l : Fin k) :
    ∃ m a : Multiset CakeSlot,
      (swapGrants r.st.anchorHost (atom r.lay.S (.sp (tI src.rev))) (homeB r 0) (homeB r 1)
          (depot₀ inp) (intactGrants r.st src cg) lR lQ l : Multiset CakeSlot) + m =
        (intactGrants r.st src cg l : Multiset CakeSlot) + a ∧
      (∀ x ∈ m, x = r.st.anchorHost ∨ x = atom r.lay.S (.sp (tI src.rev)) ∨
        (l = lR ∧ x = homeB r 0 lR) ∨ (l = lQ ∧ x = homeB r 1 lQ)) ∧
      Multiset.card m = (if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) +
        (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0) ∧
      Multiset.card a = (if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) +
        (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) +
        (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) := by
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src cg
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI src.rev))
  set g := intactGrants r.st src cg
  set dep := depot₀ inp
  have hT1 : T ∈ movePiece A dep lR g dep := (mem_movePiece_of_ne hs.A_ne_T.symm dep).mpr hs.hT
  have hB2 : homeB r 0 lR ∈ movePiece T dep lQ (movePiece A dep lR g) lR := by
    rw [mem_movePiece_of_ne (hs.T_ne_B₀ lR).symm, mem_movePiece_of_ne (hs.A_ne_B₀ lR).symm]
    exact hs.hB₀ lR
  have hB3 : homeB r 1 lQ ∈ movePiece (homeB r 0 lR) lR dep
      (movePiece T dep lQ (movePiece A dep lR g)) lQ := by
    rw [mem_movePiece_of_ne (hs.B₀_ne_B₁ lR lQ).symm, mem_movePiece_of_ne (hs.T_ne_B₁ lQ).symm,
      mem_movePiece_of_ne (hs.A_ne_B₁ lQ).symm]
    exact hs.hB₁ lQ
  have e1 := movePiece_add (b := lR) hs.hA l
  have e2 := movePiece_add (b := lQ) hT1 l
  have e3 := movePiece_add (b := dep) hB2 l
  have e4 := movePiece_add (b := dep) hB3 l
  set m1 : Multiset CakeSlot := if dep ≠ lR ∧ l = dep then {A} else 0
  set m2 : Multiset CakeSlot := if dep ≠ lQ ∧ l = dep then {T} else 0
  set m3 : Multiset CakeSlot := if lR ≠ dep ∧ l = lR then {homeB r 0 lR} else 0
  set m4 : Multiset CakeSlot := if lQ ≠ dep ∧ l = lQ then {homeB r 1 lQ} else 0
  set a1 : Multiset CakeSlot := if dep ≠ lR ∧ l = lR then {A} else 0
  set a2 : Multiset CakeSlot := if dep ≠ lQ ∧ l = lQ then {T} else 0
  set a3 : Multiset CakeSlot := if lR ≠ dep ∧ l = dep then {homeB r 0 lR} else 0
  set a4 : Multiset CakeSlot := if lQ ≠ dep ∧ l = dep then {homeB r 1 lQ} else 0
  refine ⟨m1 + m2 + m3 + m4, a1 + a2 + a3 + a4, ?_, ?_, ?_, ?_⟩
  · unfold swapGrants
    calc _ = ((movePiece (homeB r 1 lQ) lQ dep (movePiece (homeB r 0 lR) lR dep
            (movePiece T dep lQ (movePiece A dep lR g))) l : Multiset CakeSlot) + m4) + m3 + m2 + m1 := by
          abel
      _ = (movePiece (homeB r 0 lR) lR dep (movePiece T dep lQ (movePiece A dep lR g)) l : Multiset CakeSlot) +
            a4 + m3 + m2 + m1 := by rw [e4]
      _ = ((movePiece (homeB r 0 lR) lR dep (movePiece T dep lQ (movePiece A dep lR g)) l : Multiset CakeSlot) +
            m3) + m2 + m1 + a4 := by abel
      _ = (movePiece T dep lQ (movePiece A dep lR g) l : Multiset CakeSlot) + a3 + m2 + m1 + a4 := by
          rw [e3]
      _ = ((movePiece T dep lQ (movePiece A dep lR g) l : Multiset CakeSlot) + m2) + m1 + a3 + a4 := by
          abel
      _ = (movePiece A dep lR g l : Multiset CakeSlot) + a2 + m1 + a3 + a4 := by rw [e2]
      _ = ((movePiece A dep lR g l : Multiset CakeSlot) + m1) + a2 + a3 + a4 := by abel
      _ = (g l : Multiset CakeSlot) + a1 + a2 + a3 + a4 := by rw [e1]
      _ = _ := by abel
  · intro x hx
    simp only [Multiset.mem_add, m1, m2, m3, m4] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · split_ifs at hx
      · exact Or.inl (Multiset.mem_singleton.mp hx)
      · simp at hx
    · split_ifs at hx
      · exact Or.inr (Or.inl (Multiset.mem_singleton.mp hx))
      · simp at hx
    · split_ifs at hx with h
      · exact Or.inr (Or.inr (Or.inl ⟨h.2, Multiset.mem_singleton.mp hx⟩))
      · simp at hx
    · split_ifs at hx with h
      · exact Or.inr (Or.inr (Or.inr ⟨h.2, Multiset.mem_singleton.mp hx⟩))
      · simp at hx
  · simp only [m1, m2, m3, m4, Multiset.card_add]
    split_ifs <;> simp
  · simp only [a1, a2, a3, a4, Multiset.card_add]
    split_ifs <;> simp

end CropLe

section CropLe2

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma mem_hostPart {A T : List CakeSlot} {lR lQ l : Fin k} {x : CakeSlot}
    (hx : x ∈ hostPart A T lR lQ l) : (l = lR ∧ x ∈ A) ∨ (l = lQ ∧ x ∈ T) := by
  unfold hostPart at hx
  rcases List.mem_append.mp hx with h | h
  · split_ifs at h with e
    · exact Or.inl ⟨e, h⟩
    · simp at h
  · split_ifs at h with e
    · exact Or.inr ⟨e, h⟩
    · simp at h

/-- **The two-crop account holds the family pieces and the recut grants of the source layout**,
with the titles `lR` and `lQ` as broken home pairs. -/
theorem crop_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) (l : Fin k) :
    ((famOf r.lay (r.lay.sg dst.rev) {lR, lQ} l : Multiset CakeSlot) + recut dst.rev l) ≤
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l :
        Multiset CakeSlot) := by
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  obtain ⟨m, a, hma, hm, -, -⟩ := swap_add hinp hr src (recut src) lR lQ l
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  have hsr : src.rev = dst := Fin.rev_rev dst
  rw [hsr] at hma hm hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have hperm := srcGrants_perm h0 hs lR lQ l
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI dst))
  set S : Multiset CakeSlot := (srcRestOf A T (homeB r 0) (homeB r 1) (depot₀ inp)
    (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot)
  set HA : Multiset CakeSlot := (hostPart [A] [T] lR lQ l : Multiset CakeSlot)
  have hW : (swapGrants A T (homeB r 0) (homeB r 1) (depot₀ inp)
      (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot) = HA + S := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.coe_add]
  have hcrop : (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) =
      (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
        lR lQ l : Multiset CakeSlot) + S := by
    unfold F5Data.cropGrants
    rw [← Multiset.coe_add]
    rfl
  set F : Multiset CakeSlot := (famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
    recut src l
  have hFg : F ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) := by
    show _ ≤ (((r.st.layout src).placed l ++ recut src l : List CakeSlot) : Multiset CakeSlot)
    rw [← Multiset.coe_add]
    exact add_le_add (famOf_le_placed hr src {lR, lQ} l) le_rfl
  have hG : (intactGrants r.st src (recut src) l : Multiset CakeSlot) ≤ HA + S + m := by
    calc _ ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) + a :=
          Multiset.le_add_right _ _
      _ = _ := by rw [← hma, hW]
  have hF : F ≤ (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) + (HA + m) := by
    rw [hcrop]
    calc F ≤ HA + S + m := hFg.trans hG
      _ = S + (HA + m) := by abel
      _ ≤ _ := add_le_add (Multiset.le_add_left _ _) le_rfl
  refine le_of_le_add_disj hF fun x hx => ?_
  have hF' : F = ((famOf r.lay (r.lay.sg src) {lR, lQ} l ++ recut src l : List CakeSlot) :
      Multiset CakeSlot) := by rw [← Multiset.coe_add]
  have hAn : A ∉ F := by
    rw [hF']
    have e : A = atom r.lay.S (.sp 6) := hr.anchor
    rw [e]
    exact special_not_mem hinp hr hc src {lR, lQ} l (tI_ne_six src).symm (six_ne_wI src)
  have hTn : T ∉ F := by
    rw [hF']
    exact special_not_mem hinp hr hc src {lR, lQ} l (tI_rev_ne dst) (tI_ne_wI_rev dst)
  have hB0 : l = lR → homeB r 0 lR ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem hinp hr hc src (by simp) 0
  have hB1 : l = lQ → homeB r 1 lQ ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem hinp hr hc src (by simp) 1
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases mem_hostPart (Multiset.mem_coe.mp hx) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [List.mem_singleton.mp h]; exact hAn
    · rw [List.mem_singleton.mp h]; exact hTn
  · rcases hm x hx with rfl | rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · exact hAn
    · exact hTn
    · exact hB0 hl
    · exact hB1 hl

end CropLe2

section CropCount

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma sum_ite_and_eq (P : Prop) [Decidable P] (x : Fin k) :
    ∑ l : Fin k, (if P ∧ l = x then 1 else 0 : ℕ) = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

lemma length_hostPart (A T : List CakeSlot) (lR lQ l : Fin k) :
    (hostPart A T lR lQ l).length =
      (if l = lR then A.length else 0) + (if l = lQ then T.length else 0) := by
  unfold hostPart
  split_ifs <;> simp

/-- **The two-crop account holds one piece more than the source layout.** -/
theorem crop_card_sum (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) :
    ∑ l, ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l).length =
      ∑ l, (intactGrants r.st dst.rev (recut dst.rev) l).length + 1 := by
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hsr : src.rev = dst := Fin.rev_rev dst
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  rw [hsr] at hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have key : ∀ l, (d.cropGrants lR lQ xR Q l).length +
      ((if l = lR then 1 else 0) + (if l = lQ then 1 else 0)) +
      ((if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0)) =
      (intactGrants r.st src (recut src) l).length +
      ((if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0)) +
      ((if l = lR then 1 else 0) + (if l = lQ then 2 else 0)) := by
    intro l
    obtain ⟨m, a, hma, -, hcm, hca⟩ := swap_add hinp hr src (recut src) lR lQ l
    rw [hsr] at hma
    have hperm := srcGrants_perm h0 hs lR lQ l
    have n1 := congrArg Multiset.card hma
    rw [Multiset.card_add, Multiset.card_add, Multiset.coe_card, Multiset.coe_card, hcm, hca] at n1
    have n2 := hperm.length_eq
    rw [List.length_append, length_hostPart] at n2
    have n3 : (d.cropGrants lR lQ xR Q l).length =
        (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
          lR lQ l).length + (d.srcRest lR lQ l).length := List.length_append
    rw [length_hostPart] at n3
    have n4 : d.srcRest lR lQ l = srcRestOf r.st.anchorHost (atom r.lay.S (.sp (tI dst)))
        (homeB r 0) (homeB r 1) (depot₀ inp) (intactGrants r.st src (recut src)) lR lQ l := rfl
    rw [n4] at n3
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at n2 n3
    omega
  have hsum := congrArg (fun f : Fin k → ℕ => ∑ l, f l) (funext key)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_ite_and_eq] at hsum
  omega

/-- The layout's pieces at a title are its family pieces and a few more. -/
lemma placed_len_eq (hr : r.Valid j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) (l : Fin k) :
    ((r.st.layout a).placed l).length = (famOf r.lay Fs Eh l).length +
      ((if l = depot₀ inp then 7 + r.lay.depT.length else 0) + nArmOf r.lay.site r.lay.d l +
        (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2)) := by
  rw [(placed_perm hr a l).length_eq, ← length_armsAt]
  unfold famOf restPl
  rw [hr.lay_d]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) ∧ depot₀ inp ∉ Eh <;> simp [hu, ex5] <;> omega
  · by_cases hu : UnpromT r.lay.S l ∧ l ∉ Eh
    · simp [hl, hu]; omega
    · simp [hl, hu]; omega

/-- **The layout's pieces outside the family pieces are `O(m)`.** -/
lemma sum_placed_le (hr : r.Valid j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) :
    ∑ l, ((r.st.layout a).placed l).length ≤
      ∑ l, (famOf r.lay Fs Eh l).length + (1006 * r.P.m + 31 + 2 * Eh.card) := by
  have hS := hr.stock_valid
  have hprom := card_promTitles_le hS
  have hnf := OracleDenseC2Prelim.nf_le_m hS
  have hdep := hr.depT_len
  simp only [placed_len_eq hr a Fs Eh, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sum_nArmOf]
  have h2 : ∑ l : Fin k, (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2) ≤
      2 * (promTitles r.lay.S).card + 2 * Eh.card := by
    have : ∀ l : Fin k, (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2) ≤
        (if UnpromT r.lay.S l then 0 else 2) + (if l ∈ Eh then 2 else 0) := by
      intro l; by_cases h1 : UnpromT r.lay.S l <;> by_cases h2 : l ∈ Eh <;> simp [h1, h2]
    refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      unfold promTitles
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp_all
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end CropCount

/-! ### The fragmentation of every outcome of the stage -/

section FragOK

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The depot of the audit data is the stock's depot. -/
lemma mkF5Data_depot (hk : 1 ≤ k) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} :
    (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).depot = depot₀ inp :=
  shellTitle_zero hk (depot₀ inp)

/-- The rebalanced shells, by title, are a consecutive cut in the depot-first stock order. -/
lemma rebal_part (hr : r.Valid j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G') :
    IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      fun i => (fun t => G' ((shellTitle (depot₀ inp)).symm t)) (shellTitle r.lay.d i) := by
  rw [hr.lay_d]
  show IsConsecutiveShellPartition hk _
    (fun i => G' ((shellTitle (depot₀ inp)).symm (shellTitle (depot₀ inp) i)))
  simp only [Equiv.symm_apply_apply]
  exact hpart

/-- **Every outcome of the Section F.5 stage satisfies the extended fragmentation invariant**
(`F5FragOK`), from the children's guarantees and the recut. -/
theorem f5FragOK_of (hc : RecutCtx C_w j₀ V inp r steps recut) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} (hch : ChildrenOK C_w j₀ V inp blk r.st steps)
    (hrok : ∀ a, RecutOK V r.st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (dst : Fin 2) : F5FragOK C_w V inp blk r steps recut dst := by
  intro hk hP sR sS c0 dem out hshape hsem
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hpw := grantsPW_outGrants hsem
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hdec : ∀ (a : Fin 2) {Ts : CakeSlot} {Fs : Fin k → CakeSlot},
      IsConsecutiveShellPartition hk Ts (fun i => Fs (shellTitle r.lay.d i)) →
      ∀ (Eh : Finset (Fin k)), Eh.card ≤ 2 → ∀ (X : Fin k → List CakeSlot),
      ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 →
      ∀ {g : Fin k → List CakeSlot}, GrantsPW g →
      (∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk g :=
    fun a _ _ hFs Eh hEh X hX _ hpw hg => frag_of_decomp hinp hdense hr a (hc.record a)
      (hch.shrink a) (hco a) blk (hch.frag a) (hrok a).2.2 hB hcontig hk hFs Eh hEh X hX hpw hg
  -- the length of the retained held chart
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := by
    obtain ⟨t, ht⟩ := hc.last dst
    show (recHeld (steps dst)).length ≤ _
    rw [recHeld_of ht]
    exact lastHeld_length_le (hch.Elen dst t (List.mem_of_getLast? ht))
  have hlenC : d.C.toList.length ≤ 1 := by cases d.C <;> simp
  rcases hshape with ⟨D, i₁, i₂, rfl⟩ | ⟨G', xR, hpart, rfl⟩ | ⟨G', xR, sE, sC, sR', kind, hpart, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR', sQ, kind, hQ, rfl⟩
  · exact denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂
  · -- a completion on the rebalanced grants
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l ++ (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []))
      ?_ (by simpa [outGrants] using hpw) (fun l => ?_)
    · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
      have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []).length =
          d.retRest.length + 1 := by
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      rw [e]
      have : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
        unfold F5Data.retRest; rw [List.length_append, List.length_map]; omega
      omega
    · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
      rw [mkF5Data_depot hk]
      refine (h.append_right _).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · -- a division of the retained account
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l) (by omega) (by simpa [outGrants] using hpw) (fun l => ?_)
    exact rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
  · -- a division of the two-crop account
    set src := dst.rev
    have hFs : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI src)))
        fun i => r.lay.sg src (shellTitle r.lay.d i) := by
      rw [hr.lay_d]; exact (hr.shells src).2 hk
    have hle := fun l => crop_le (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
      (c0 := c0) (dem := dem) hinp hr hc lR lQ xR Q l
    have hperm := fun l => perm_of_le (hle l)
    have hsum : ∑ l, (d.cropGrants lR lQ xR Q l).length =
        ∑ l, (intactGrants r.st src (recut src) l).length + 1 :=
      crop_card_sum (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr hc lR lQ xR Q
    have hpl := sum_placed_le hr src (r.lay.sg src) {lR, lQ}
    have hEh : ({lR, lQ} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    set X : Fin k → List CakeSlot := fun l =>
      (((d.cropGrants lR lQ xR Q l : Multiset CakeSlot) -
        ((famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) + recut src l)).toList)
    have hlen : ∀ l, (d.cropGrants lR lQ xR Q l).length =
        (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + (X l).length + (recut src l).length := by
      intro l
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hint : ∀ l, (intactGrants r.st src (recut src) l).length =
        ((r.st.layout src).placed l).length + (recut src l).length := fun l => List.length_append
    have hsX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
      have h1 : ∑ l, (d.cropGrants lR lQ xR Q l).length =
          ∑ l, (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + ∑ l, (X l).length +
            ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hlen l
      have h2 : ∑ l, (intactGrants r.st src (recut src) l).length =
          ∑ l, ((r.st.layout src).placed l).length + ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hint l
      omega
    unfold DenseOutFrag2 outGrants
    exact hdec src hFs {lR, lQ} hEh X hsX (by simpa [outGrants] using hpw) hperm

/-- **The hand-off of Section F.5 on the recut grants, with the fragmentation discharged.** For
`C_w ≥ C_w_f5_recut`, with the children's guarantees, the recut, valid probe data and valid
exits, `runDenseF5Recut` returns an outcome with `AuditPost` within
`(10/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseF5Recut_spec_full {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hch : ChildrenOK C_w j₀ V inp blk r.st steps)
    (hrok : ∀ a, RecutOK V r.st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k}
    (hpr : pr.Valid V inp r steps recut R_B pkt) {cb : SmallECallbacks n K k}
    (hcb : cb.Valid C_w j₀ V inp blk r steps recut R_B pkt pr) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5Recut inp r steps pr cb recut) :=
  runDenseF5Recut_spec hCw hc hch.Elen hpr hcb
    (f5FragOK_of hc hch hrok hco hB hcontig cb.dst)

end FragOK

end LeanCubic.UpperBound.OracleDenseF5Recut
