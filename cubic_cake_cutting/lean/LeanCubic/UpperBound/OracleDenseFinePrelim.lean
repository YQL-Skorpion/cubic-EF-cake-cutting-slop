import LeanCubic.UpperBound.OracleDensePrelimV2
import LeanCubic.UpperBound.OracleDenseF1Complete
import LeanCubic.UpperBound.OracleDenseNarrowPay
import LeanCubic.UpperBound.OracleDensePlacements

/-!
# The preliminary stage of a dense level, with the calibrated exit

`runDenseFinePrelim` is the preliminary stage of a dense call at level `1 ≤ j ≤ H` (Sections C.2,
D.2, F.2 and G.1, Appendices E and H.1). It is the stage of `OracleDensePrelimV2` with the sites of
Appendix E, and we want every outcome it returns to carry the guarantee of the audit,
`OracleDenseF1Complete.AuditPost`: verified, with grants that satisfy the extended fragmentation
invariant `DenseOutFrag2` at level `j`, and with at most `divSlotCap K j` held slots. We also want
the calibrated exit of Appendix E to return outcomes with the same guarantee. The caller has
relabelled the titles by `OracleDensePrelimV2.π_blk`, so the joint blocks are intervals of the stock's
order (`ContigBlk (blk ∘ (stockOrder k).symm)`), and there are at most `B_*` of them.

## What the module proves

1. *The early exits* (Parts 1 to 5). `runDenseFinePrelim_spec`: the stage asks at most
   `(30/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`, every verified outcome
   satisfies `AuditPost`, and a ready hand-off satisfies `FinePrelimReady.Valid`.
   * A discrepancy holds no grants (`auditPost_disc`).
   * The private-price exit hands grant `stockOrder k l` of its cut to title `l` (`payTreeF`), so
     its grants are one family in the stock's order (`payTreeF_spec`). The guarantee of Section D.2
     holds for every bijective hand-out of a partition (`payV_semF`).
   * The pruning exit holds the pieces of layout `0`, which `ownPieces_layout` handles with a family
     of empty slots (`frag2_placedL`), and two held slots. What the lemma needs of the layout is
     structural, so we prove it as a leaf property of the layout stage and add it to the stock
     stage's specification (`stockStageV2_spec_frag`).
   * A ready hand-off holds two free discrepancies, which we return without a query (`finePost`): a
     reference row that values `C_0` at `0` while another row values it at `N^{-18000}`
     (`nullRef_sem`), and a calibration demand that misses the anchor at `K_tax = N^{1245}`, which
     `Z` or `C_0` turns into a discrepancy with the attainer of the calibration (`auxPick_sem`).
   * `FinePrelimReady.Valid` adds to `PrelimV2Ready.Valid` the null-reference fact, the fit
     `K_tax |σ_i(Z) - c_i| ≤ F σ_i(W) / (200 k)` of every calibration demand (`aux_fit_mval`), and
     the coarse child partitions.
2. *A payment from one slot is one family* (Parts 6 and 7). Paid from a single slot, the quotas
   take the slot's intervals in order whatever the replies (`leaves_recutSlotPool_one`), so a
   verified payment is one consecutive family in the plan's order of titles (`PayFam`).
   `runPlacementOrd` pays the plan that `runPlacementNarrow` selects in an order of our choice,
   since the certificate does not involve the order (`lcert_order`, `runPlacementOrd_spec`).
3. *The grants of the exit* (Part 8). Flipping pairs gives the pieces of the layout with flipped
   sites (`flipLay`, `hold_perm`), to which `ownPieces_layout` still applies (`layOK_flip`). With the
   facts of the audit on the stopped layout (`RecutCtx`, from `ChildrenOK` and `RecutOK` by
   `recutCtx_of_audit`), the layout's pieces, the recut grants, further pieces at the depot and a
   payment in the stock's order satisfy the extended invariant (`frag2_exit`).
4. *The calibrated exit* (Part 9). The candidates are the orientations of the pairs, the model adds
   the arm readings of the preliminary stage (`calMdl`), and the exit pays from `C_0` in the stock's
   order (`runCalibratedExit`). `runCalibratedExit_spec`: every verified outcome satisfies
   `AuditPost`, the exit asks at most `(5/64) levelWorkBudget C_w K j` queries, since the holdings
   of every candidate cost at most `21002 A_{j-1}` readings (`readCost_calHold_le`), and the exit
   pays whenever the placement pays.
5. *When the exit pays* (Parts 10 and 11). The model of an orientation is its actual table
   (`calModel_eq`), and the pool is `C_0`, so the exit pays as soon as some orientation's table
   predicts progress and each such table has a certified plan (`calPays_of`). If fine stock failed
   its calibration, some demand exceeds its reserve (`calFailed_aux_gt`), so an exit that assumes
   every demand below the reserve cannot be reached (`calFailed_not_small`). The decomposition of
   the working slot outside `C_0` follows from the exit's account (`calPieces_of_acct`), so
   `runCalibratedExit_spec'` needs only `CalExitIn.Valid'`. Finally, the restorations of
   Appendix G.3 on the recut grants of a ready hand-off satisfy the extended invariant
   (`frag2_restore_ready`), which is what `OracleDenseF1Complete` asks of `OwnShape`.

## Choices that differ from the prompt

* *The private-price exit.* `payTreeV` returns a discrepancy on a single test slot or a
  continuation, never an account, so there is nothing to narrow. What it lacked is the order: its
  grants were one family in the order `Fin k`. `payTreeF` cuts in the stock's order.
* *The calibration demand* is measured in units of the working slot, as `bErr_strict` is in
  measure units: the test is `K_tax |σ_i(Z) - c_i| ≤ F / (200 k)` on normalized values. The prefix
  `Z` matches the reserve of the attainer of the calibration, not of the reference row
  (`OracleDenseC2Prelim.CalOK`), so the discrepancy is between row `i` and the attainer.
* *`OwnShape`.* The two home backups of a title are two slots, and a family of `BlockShape` is one
  consecutive cut, so the pieces of a ready hand-off are not a `BlockShape` up to permutation.
  `frag2_restore_ready` proves the conclusion of `grantsFrag2_of_shape` for them directly.
* *The exit's interface.* The exit receives an account on `C_0` whose grants are the layout's
  pieces, the recut grants and further pieces `Xe` at the depot (the child's held chart, with the
  anchor restored), and it returns a `PlOutcome`, which may decline. Each title's run count needs
  `Xe` to have at most `794 m + 467` pieces in total, which is a hypothesis (`Xe_le`).

## What the module does not build

* *Lemmas C.1 and C.2 for the orientations.* `calPays_of` reduces `Placement.Pays` to a progress
  orientation of the actual tables and a certified plan for each. Deriving these from the sites of
  `appESites` (comparable stock, and fine stock whose calibration passed) is not done here.
* *The fine dichotomy at a root entrance.* The neutral-site packets of Section F.4, the cycles of
  Lemma E.1 with their face debits and window probes, and the one-piece regime of Section E.4 with
  public near stock are not built. In particular, the stage records no extra witnesses.
* *The funded calibration demand.* `OracleDenseProp334.runPropC3Failed` needs `C3Hyp`: room in the
  shortfall, the anchor cover of the demand and the share range of the small tail. These are facts
  of Section F.5 on the hand-off, which no module builds yet, so the exit of Lemma C.3 is not
  wrapped here.
* The hypotheses `hroute`, `hrootSparse` and `hcls` of the prompt enter only the charging of the
  progress events, which the completeness of the exit needs, so the module does not take them.
-/

namespace LeanCubic.UpperBound.OracleDenseFinePrelim

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Two specifications of one tree -/

section SpecAnd

variable {n : ℕ} {V : Fin n → CakeValuation} {α : Type}

/-- **Two specifications of the same tree combine.** -/
theorem specDep_and {P Q : α → ℕ → Prop} {t : RWTree n α} (h₁ : SpecDep V P t)
    (h₂ : SpecDep V Q t) : SpecDep V (fun x m => P x m ∧ Q x m) t := by
  induction h₁ generalizing Q with
  | pure hp =>
      cases h₂ with
      | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
      cases h₂ with
      | eval _ _ _ h₂' => exact .eval ha0 hab hb1 (ih h₂')
  | cut ha0 ha1 ht0 ht1 _ ih =>
      cases h₂ with
      | cut _ _ _ _ h₂' => exact .cut ha0 ha1 ht0 ht1 fun b hb1 hb2 hb3 => ih b hb1 hb2 hb3 (h₂' b hb1 hb2 hb3)

end SpecAnd


/-! ## Part 2: The private-price exit in the stock's order

`OracleDensePrelimV2.payTreeV` hands grant `t` of a consecutive cut of the working slot to title
`t`. Its grants are one family in the order `Fin k`, in which the joint blocks need not be
intervals. We want the family in the stock's order, so we hand grant `stockOrder k l` to title `l`
(`payTreeF`). The guarantee of Section D.2 holds for every bijective hand-out of the pieces of a
partition (`payV_semF`), and the grants then form one family in the stock's order, which adds one
run per block (`payTreeF_spec`). -/

section PayF

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ}

/-- The cut positions of the private-price exit: title `l` takes position `stockOrder k l`, and
the tail stays last. -/
noncomputable def payPerm (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun t := Fin.lastCases (Fin.last k) (fun l => Fin.castSucc (stockOrder k l)) t
  invFun t := Fin.lastCases (Fin.last k) (fun l => Fin.castSucc ((stockOrder k).symm l)) t
  left_inv t := by
    induction t using Fin.lastCases with
    | last => simp
    | cast l => simp
  right_inv t := by
    induction t using Fin.lastCases with
    | last => simp
    | cast l => simp

@[simp] lemma payPerm_castSucc (l : Fin k) :
    payPerm k (Fin.castSucc l) = Fin.castSucc (stockOrder k l) := by
  simp [payPerm]

@[simp] lemma payPerm_last : payPerm k (Fin.last k) = Fin.last k := by
  simp [payPerm]

variable (inp : EnclosedLevelInput n K k)

/-- **The private-price exit in the stock's order** (Section D.2). As `payTreeV`, except that the
reference buyer's cut hands its position `stockOrder k l` to title `l`. -/
noncomputable def payTreeF (sv : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      inp.W_slot (fun t => payFracV inp sv ((payPerm k).symm t) * inp.vW)).bind fun pcs =>
    (runTests inp (payTestsV inp (fun t => pcs (payPerm k t)) sv)).bind fun res =>
      match res with
      | some t => .pure (.discrepancy t.slot t.row inp.r_ref)
      | none =>
          (readGrid inp.reader (fun l => [pcs (payPerm k (Fin.castSucc l))]) (auditPairs inp)).map
            fun tbl =>
              .continued (fun l => [pcs (payPerm k (Fin.castSucc l))]) (pcs (payPerm k (Fin.last k)))
                (payGraphV inp sv) (optMatch inp (normTable inp sv))
                (fun a b => inp.A_mod a b + tbl (rep inp a) b)

variable {inp} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- **The payment is a continuation** for any hand-out of a partition: `payV_sem` with the
consecutive cut replaced by disjoint pieces that fill the working slot. -/
theorem payV_semF {C_w : ℝ} (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv)
    {pcs : Fin (k + 1) → CakeSlot}
    (hpd : Pairwise fun t₁ t₂ : Fin (k + 1) => Disjoint (pcs t₁).toSet (pcs t₂).toSet)
    (hU : (⋃ t, (pcs t).toSet) = inp.W_slot.toSet)
    (hpass : ∀ t ∈ payTestsV inp pcs sv, ¬ TestFails V inp t)
    {tbl : Fin k → Fin k → ℝ}
    (htbl : ∀ p ∈ auditPairs inp, tbl p.1 p.2 =
      listVal (V (inp.reader p.1)) [pcs (Fin.castSucc p.2)]) :
    (EnclosedLevelOutcome.continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k))
      (payGraphV inp sv) (optMatch inp (normTable inp sv))
      (fun a b => inp.A_mod a b + tbl (rep inp a) b)).Sem C_w V inp := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hM, hsupp, hslack, -, hEG, hEne, hheavy, hwt⟩ := payV_facts hinp hsv hfit
  set A := normTable inp sv
  set M := optMatch inp A
  set E := payBatchV inp sv
  set grants : Fin k → List CakeSlot := fun l => [pcs (Fin.castSucc l)]
  set tail := pcs (Fin.last k)
  have hδ0 := (δt_pos hk1).le
  -- Readings of the tail and the grants.
  have htail : ∀ a, |inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet - bTV k| ≤ δt k := by
    intro a
    have h := hpass _ (mem_payTestsV_tail (inp := inp) pcs sv a)
    unfold TestFails at h
    exact not_lt.mp h
  have htail_lo : ∀ a, (bTV k - δt k) * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a tail.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).1
    have : bTV k - δt k ≤ inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet := by linarith
    rwa [le_div_iff₀ hs] at this
  have htail_hi : ∀ a, inp.mval V a tail.toSet ≤ (bTV k + δt k) * inp.mval V a inp.W_slot.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).2
    have : inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet ≤ bTV k + δt k := by linarith
    rwa [div_le_iff₀ hs] at this
  have hscore : ∀ a l, inp.score V grants a l = inp.A_mod a l + inp.mval V a (pcs (Fin.castSucc l)).toSet := by
    intro a l
    simp only [EnclosedLevelInput.score, grants, TK.slotListSet_singleton]
  have hT : ∀ a l, (a, l) ∈ inp.G.edges →
      |inp.score V grants a l / inp.mval V a inp.W_slot.toSet -
        (A a l + pPayV inp sv l + (1 - bTV k - ∑ l', pPayV inp sv l') / k)| ≤ 5 * (δt k / 5) := by
    intro a l hal
    have h := pass_le hinp hpass (mem_payTestsV_grant (inp := inp) pcs sv hal)
    rw [hscore, add_div]
    have hA : A a l = inp.A_mod a l / inp.mval V a inp.W_slot.toSet := by
      simp only [A, normTable, hsv]
    rw [hA]
    unfold fTV at h
    have : 5 * (δt k / 5) = δt k := by ring
    rw [this]
    have : inp.A_mod a l / inp.mval V a inp.W_slot.toSet +
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
        (inp.A_mod a l / inp.mval V a inp.W_slot.toSet + pPayV inp sv l +
          (1 - bTV k - ∑ l', pPayV inp sv l') / k) =
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
          (pPayV inp sv l + (1 - bTV k - ∑ l', pPayV inp sv l') / k) := by ring
    rw [this]
    exact h
  have hγ := gamma_margin_le_13 (K := K) hinp.j_le
  have hEM : ∀ a, (a, M a) ∉ E := by
    intro a ha
    have h := hslack _ ha
    have h0 : BipOpenGraph.supportSlack A M (pPayV inp sv) a (M a) = 0 := by
      unfold BipOpenGraph.supportSlack; ring
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have := div_pos (δcapV_pos hk1) hk0
    simp only at h
    linarith
  have hG'M : (payGraphV inp sv).IsPerfectMatching M := fun a =>
    Finset.mem_sdiff.mpr ⟨hM a, hEM a⟩
  have hnewA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.A_mod a b + tbl (rep inp a) b = inp.score V grants a b := by
    intro a b hab
    rw [htbl (rep inp a, b) ((mem_auditPairs inp).mpr (rep_mem_readerReps inp hab)),
      listVal_singleton, reader_rep hinp, hscore]
    rfl
  refine ⟨?_, fun a => ?_, Finset.sdiff_subset, ?_, hG'M, ?_, fun a => ?_, ?_, ?_⟩
  · -- The grants and the tail partition the working slot.
    refine ⟨fun _ => List.pairwise_singleton _ _, List.pairwise_singleton _ _,
      fun b₁ b₂ hne => ?_, fun b => ?_, ?_⟩
    · simp only [grants, TK.slotListSet_singleton]
      exact hpd (fun h => hne (Fin.castSucc_injective _ h))
    · simp only [grants, tail, TK.slotListSet_singleton]
      exact hpd (Fin.castSucc_lt_last b).ne
    · simp only [grants, tail, TK.slotListSet_singleton]
      rw [← hU]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨b, hb⟩ | hb)
        · exact ⟨_, hb⟩
        · exact ⟨_, hb⟩
      · rintro ⟨t, ht⟩
        rcases Fin.eq_castSucc_or_eq_last t with ⟨b, rfl⟩ | rfl
        · exact Or.inl ⟨b, ht⟩
        · exact Or.inr ht
  · have hs := hinp.mval_pos a
    have hb := δt_lt_bTV hk1
    have hδp := δt_pos hk1
    have h1 := htail_lo a
    have h2 : 0 < (bTV k - δt k) * inp.mval V a inp.W_slot.toSet := mul_pos (by linarith) hs
    linarith
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hEG hEne)
  · intro a b hab
    exact hnewA a b (Finset.mem_sdiff.mp hab).1
  · -- The tail meets the continuation tolerance.
    have hs := hinp.mval_pos a
    have hne : ((payGraphV inp sv).neighbors a).Nonempty :=
      ⟨M a, BipOpenGraph.mem_neighbors.mpr (hG'M a)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    rw [hnewA a l hl', hnewA a (M a) (hM a)]
    have h1 := score_sub_le_of_transfer hs (hT a) hsupp hM hl'
    have h2 := payV_short hk1 (K := K) (j := inp.j) hinp.j_le
    have h3 := htail_lo a
    have hu : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
      unfold u_cont_tol eps_g_tol tau_0_tol
      have := (inv_N_pow_pos hk1 TK.T_trial).le
      positivity
    have h4 : u_cont_tol TK.T_trial K k inp.j * ((bTV k - δt k) * inp.mval V a inp.W_slot.toSet) ≤
        u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet :=
      mul_le_mul_of_nonneg_left h3 hu
    have h5 : 10 * (δt k / 5) * inp.mval V a inp.W_slot.toSet =
        2 * δt k * inp.mval V a inp.W_slot.toSet := by ring
    rw [h5] at h1
    have h6 : 2 * δt k * inp.mval V a inp.W_slot.toSet ≤
        u_cont_tol TK.T_trial K k inp.j * (bTV k - δt k) * inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right h2 hs.le
    nlinarith
  · -- The deleted batch is guarded.
    intro a b hab hab'
    have hE : (a, b) ∈ E := by
      by_contra hn
      exact hab' (Finset.mem_sdiff.mpr ⟨hab, hn⟩)
    have hs := hinp.mval_pos a
    have hlead := lead_ge_of_transfer hs (hT a) hM hab
    have hsl := hslack _ hE
    have hg := payV_guard hk1
    have h1 := htail_hi a
    have h5 : 10 * (δt k / 5) = 2 * δt k := by ring
    rw [h5] at hlead
    have hγt : gamma_margin K inp.j * inp.mval V a tail.toSet ≤
        13 * ((bTV k + δt k) * inp.mval V a inp.W_slot.toSet) :=
      mul_le_mul hγ h1 ((V (inp.reader a)).val_nonneg _) (by norm_num)
    have hm : (δcapV k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet ≤
        (BipOpenGraph.supportSlack A M (pPayV inp sv) a b - 2 * δt k) *
          inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by simp only at hsl; linarith) hs.le
    have hm2 : 13 * ((bTV k + δt k) * inp.mval V a inp.W_slot.toSet) ≤
        (δcapV k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet := by
      have := mul_le_mul_of_nonneg_right hg hs.le
      nlinarith
    linarith
  · -- The deletion is a private-price event at level `j`.
    have hcut : levelCutoff K inp.j = dLev inp := by
      unfold levelCutoff dLev
      simp [hdense]
    refine ⟨_, le_rfl, chain_single Finset.sdiff_subset ?_⟩
    refine privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hEG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt
    rw [hcut]; exact hheavy e he

end PayF

section PayFSpec

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal outGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The first `k` pieces of a consecutive cut into `k + 1` pieces, as one slot. -/
noncomputable def initSlot (pcs : Fin (k + 1) → CakeSlot) (hk : 1 ≤ k) : CakeSlot :=
  ⟨(pcs ⟨0, by omega⟩).leftEnd, max (pcs ⟨0, by omega⟩).leftEnd (pcs ⟨k - 1, by omega⟩).rightEnd,
    (pcs _).hLeft, le_max_left _ _,
    max_le ((pcs _).hLe.trans (pcs _).hRight) (pcs _).hRight⟩

/-- **The first `k` pieces of a consecutive cut are a consecutive cut.** -/
lemma consec_init {X : CakeSlot} {pcs : Fin (k + 1) → CakeSlot}
    (hP : IsConsecutiveShellPartition (Nat.succ_le_succ (Nat.zero_le k)) X pcs) (hk : 1 ≤ k) :
    IsConsecutiveShellPartition hk (initSlot pcs hk)
      fun p : Fin k => pcs (Fin.castSucc p) := by
  refine ⟨rfl, fun a ha => ?_, ?_⟩
  · exact hP.hAdj a (by omega)
  · show (pcs ⟨k - 1, _⟩).rightEnd = max _ _
    have hle : (pcs ⟨0, by omega⟩).leftEnd ≤ (pcs ⟨k - 1, by omega⟩).rightEnd := by
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
      · have e : (⟨k - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext h0
        rw [e]; exact (pcs _).hLe
      · have h1 := hP.rightEnd_le_leftEnd_of_lt (a := 0) (b := k - 1) (by omega) hpos
        have h2 := (pcs ⟨0, by omega⟩).hLe
        have h3 := (pcs ⟨k - 1, by omega⟩).hLe
        linarith
    rw [max_eq_right hle]

/-- **One family in the stock's order satisfies the extended invariant.** -/
lemma frag2_fam (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {X : CakeSlot} {F : Fin k → CakeSlot} (hF : IsConsecutiveShellPartition hk X F) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (famGrants F (stockOrder k) ∅) := by
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  refine denseGrantsFrag2_of_own hj1 (by omega) (fun _ => 0) (fun l => ?_) (by simp)
    (sum_wt_le_budget hinp) ?_
  · have := famGrants_length_le F (stockOrder k) ∅ l
    unfold P0; omega
  · have h := blockRuns_famGrants_le hF blk (stockOrder k) hc ∅
    rw [Finset.card_empty, add_zero] at h
    unfold ownRuns
    omega

/-- A discrepancy has the guarantee of the audit once it is verified. -/
lemma auditPost_disc {C_w : ℝ} {β : Type*} [DecidableEq β] (blk : Fin k → β) {D : CakeSlot}
    {i₁ i₂ : Fin k} (h : (EnclosedLevelOutcome.discrepancy D i₁ i₂).Sem C_w V inp) :
    AuditPost C_w V inp blk (.discrepancy D i₁ i₂) :=
  ⟨h, denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂, fun _ _ h => by cases h⟩

/-- **The private-price exit in the stock's order** returns an outcome with the guarantee of the
audit: a verified discrepancy, or a continuation whose grants are one family in the stock's
order. -/
theorem payTreeF_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V (fun out q => q ≤ 6 * k + 3 * inp.activeEdges.card ∧ AuditPost C_w V inp blk out)
      (payTreeF inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold payTreeF
  refine (cut_spec V inp (k + 1) _ inp.W_slot
    (fun t => payFracV inp sv ((payPerm k).symm t) * inp.vW)
    (fun t => mul_nonneg ?_ hvW0.le) ?_).bind fun pcs q₁ ⟨⟨hpart, hU, hval⟩, hq₁⟩ => ?_
  · rcases Fin.eq_castSucc_or_eq_last ((payPerm k).symm t) with ⟨l, hl⟩ | hl
    · rw [hl, payFracV_castSucc]; exact fTV_nonneg hinp hsv hfit l
    · rw [hl, payFracV_last]; exact (bTV_pos hk1).le
  · rw [← Finset.sum_mul, Equiv.sum_comp (payPerm k).symm (fun t => payFracV inp sv t),
      sum_payFracV (inp := inp) hk1 sv, one_mul]
    exact hinp.vW_eq
  set pcs' : Fin (k + 1) → CakeSlot := fun t => pcs (payPerm k t) with hpcs'
  have hsub : ∀ t, (pcs' t).toSet ⊆ inp.W_slot.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) _
  have hval' : ∀ t, (V (refBuyer inp)).val (pcs' t).toSet = payFracV inp sv t * inp.vW := by
    intro t
    simp only [pcs', hval, Equiv.symm_apply_apply]
  have hpd' : Pairwise fun t₁ t₂ : Fin (k + 1) => Disjoint (pcs' t₁).toSet (pcs' t₂).toSet :=
    fun t₁ t₂ hne => hpart.pairwise_disjoint ((payPerm k).injective.ne hne)
  have hU' : (⋃ t, (pcs' t).toSet) = inp.W_slot.toSet := by
    rw [← hU]
    exact (payPerm k).surjective.iUnion_comp fun t => (pcs t).toSet
  refine (runTests_spec V inp (payTestsV inp pcs' sv)).bind fun res q₂ ⟨hq₂, hres⟩ => ?_
  rw [length_payTestsV (inp := inp) pcs' sv] at hq₂
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hs, hv⟩ := payTestsV_ok (inp := inp) pcs' sv hsub hval' hmem
      exact .pure ⟨by omega, auditPost_disc blk (discrepancy_sem hinp hs hv hfail)⟩
  | none =>
      have hrd := SpecDep.of_spec (readGrid_spec V inp.reader
        (fun l => [pcs' (Fin.castSucc l)]) (auditPairs inp))
      refine hrd.map fun tbl q₃ ⟨htbl, hq₃⟩ => ⟨?_, ?_⟩
      · have hlen : ((auditPairs inp).map fun p =>
            ([pcs' (Fin.castSucc p.2)] : List CakeSlot).length).sum = (auditPairs inp).length := by
          simp
        rw [hlen, length_auditPairs] at hq₃
        omega
      · have hsem := payV_semF (C_w := C_w) hinp hdense hsv hfit hpd' hU' hres htbl
        refine ⟨hsem, ?_, fun _ _ h => by cases h⟩
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => [pcs' (Fin.castSucc l)]
        have e : (fun l => [pcs' (Fin.castSucc l)]) =
            famGrants (fun p : Fin k => pcs (Fin.castSucc p)) (stockOrder k) ∅ := by
          funext l
          simp [famGrants, pcs']
        rw [e]
        exact frag2_fam hinp hdense hB hc hk1 (consec_init hpart hk1)

end PayFSpec

/-! ## Part 3: The pruning exit satisfies the extended invariant

At the forcing-loss pruning exit, the stage returns a graph division whose grants are the pieces
of layout `0` and whose held chart is `W_0` and the reserve. We want these grants to satisfy
`DenseOutFrag2` at level `j`. The pieces are those of `ownPieces_layout` with no further grants.
That lemma takes one further family, so we give it a family of empty slots, which neither adds
runs nor breaks disjointness (`frag2_placedL`).

What the lemma needs of the layout is structural: the three cuts are consecutive whatever the
replies (`leaves_cutConsecutiveSubslots`), and the leftover readings keep their slots
(`leaves_readTagged`). Only the validity of the stock is semantic, and the stock stage's
specification supplies it. So we prove the property as a leaf property of the layout stage
(`leaves_reserveStageV2`), and add it to the stage's specification (`stockStageV2_spec_frag`). -/

section EmptyFam

variable {k : ℕ}

/-- An empty slot at `0`. -/
def e0 : CakeSlot := emptyAt 0 le_rfl zero_le_one

lemma e0_toSet : e0.toSet = ∅ := emptyAt_toSet 0 le_rfl zero_le_one

/-- A family of empty slots is a consecutive cut of the empty slot. -/
lemma consec_e0 (hk : 1 ≤ k) : IsConsecutiveShellPartition hk e0 fun _ : Fin k => e0 :=
  ⟨rfl, fun _ _ => rfl, rfl⟩

lemma famGrants_e0 (pos : Fin k ≃ Fin k) (t : Fin k) :
    famGrants (fun _ : Fin k => e0) pos ∅ t = [e0] := by
  simp [famGrants]

lemma slotListSet_append_e0 (L : List CakeSlot) :
    TK.slotListSet (L ++ [e0]) = TK.slotListSet L := by
  rw [TK.slotListSet_append, TK.slotListSet_singleton, e0_toSet, Set.union_empty]

/-- Adding an empty slot to every title keeps the grants disjoint. -/
lemma grantsPW_append_e0 {g : Fin k → List CakeSlot} (h : GrantsPW g) :
    GrantsPW fun l => g l ++ [e0] := by
  refine ⟨fun l => ?_, fun l₁ l₂ hne => ?_⟩
  · refine List.pairwise_append.mpr ⟨h.pw l, List.pairwise_singleton _ _, fun S _ T hT => ?_⟩
    rw [List.mem_singleton.mp hT, e0_toSet]
    exact Set.disjoint_empty _
  · show Disjoint (TK.slotListSet (g l₁ ++ [e0])) (TK.slotListSet (g l₂ ++ [e0]))
    rw [slotListSet_append_e0, slotListSet_append_e0]
    exact h.disj hne

/-- Adding an empty slot to every title adds no run. -/
lemma blockRuns_append_e0 {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (g : Fin k → List CakeSlot) : blockRuns blk (fun l => g l ++ [e0]) = blockRuns blk g := by
  refine blockRuns_congr blk fun b => ?_
  ext x
  simp only [mem_grantUnion, slotListSet_append_e0]

end EmptyFam

section OwnLayout

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The pieces of a layout satisfy the extended invariant**, at a dense level with blocks that
are intervals of the stock's order. -/
theorem frag2_placedL (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {B : EntranceBank n (Fin k)} {ne : Bool}
    {L : LayV2 k (stockP inp hk)} (hL : LayOKV2 L B V ne)
    (hbase : IsConsecutiveShellPartition hk (atom L.S .baseR)
      fun p => L.base ((stockOrder k).symm p))
    (a : Fin 2) (hsg : IsConsecutiveShellPartition hk (atom L.S (.sp (tI a)))
      fun i => L.sg a (shellTitle L.d i))
    (hdep : L.depT.length ≤ 604 * (stockP inp hk).m + 24)
    (hpw : GrantsPW (placedL L a)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (placedL L a) := by
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hpw' : GrantsPW fun l => placedL L a l ++
      (famGrants (fun _ : Fin k => e0) (stockOrder k) ∅ l ++ (fun _ : Fin k => []) l) := by
    have e : (fun l => placedL L a l ++
        (famGrants (fun _ : Fin k => e0) (stockOrder k) ∅ l ++ (fun _ : Fin k => []) l)) =
        fun l => placedL L a l ++ [e0] := by
      funext l; rw [famGrants_e0]; rfl
    rw [e]; exact grantsPW_append_e0 hpw
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hm : (stockP inp hk).m = GlobalComplexity.stockM K inp.j :=
    (stockP_m hk).trans (mS_eq hinp)
  obtain ⟨eo, hlen, hsum, hruns⟩ := ownPieces_layout (K := K) (j := inp.j) hk hL rfl
    (stockPos_stockP inp hk) hbase a hsg hdep hB hc (consec_e0 hk) ∅ (fun _ => []) hpw' (by
      rw [hX, hm]
      simp only [Finset.card_empty, List.length_nil, Finset.sum_const_zero, add_zero]
      omega)
  refine denseGrantsFrag2_of_own hj1 (by omega) eo (fun l => ?_) hsum (sum_wt_le_budget hinp) ?_
  · have := hlen l
    simp only [List.length_append] at this
    omega
  · have e : (fun l => placedL L a l ++
        (famGrants (fun _ : Fin k => e0) (stockOrder k) ∅ l ++ (fun _ : Fin k => []) l)) =
        fun l => placedL L a l ++ [e0] := by
      funext l; rw [famGrants_e0]; rfl
    rw [e, blockRuns_append_e0] at hruns
    exact hruns

/-- A layout of the stage meets `LayOKV2` once its cuts are consecutive: the values of the cuts
are not needed. -/
lemma layOKV2_of_raw (hk : 1 ≤ k) {sv : Fin k → ℝ} {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ} {depT : List (CakeSlot × ℝ)}
    (hsgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
      fun i => sg a (shellTitle (depot₀ inp) i))
    (hbaseRaw : IsConsecutiveShellPartition hk (atom S .baseR) fun p => base ((stockOrder k).symm p))
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot) :
    LayOKV2 (mkLayV2 inp hk S sg base site p depT) (c2Bank inp sv) V (neOf S) := by
  obtain ⟨hbS, hbD, hbU⟩ := consec_reindex (stockOrder k).symm hbaseRaw
  have hsg := fun a => consec_reindex (shellTitle (depot₀ inp)) (hsgRaw a)
  exact
    { hk := hk
      stock := hS
      adj := hadj
      sgT := fun a => (hsg a).1
      sgD := fun a => (hsg a).2.1
      sgU := fun a => (hsg a).2.2
      baseS := hbS
      baseD := hbD
      baseU := hbU
      dep := hdepT
      ne_eq := fun h => (hS.hEqual (neOf_eq_false'.mp h)).2.1 }

end OwnLayout

section DoneFrag

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants)

variable {n K k : ℕ}

/-- **What a verified outcome of the preliminary stage should also satisfy:** the extended
invariant at level `j`, and a held chart of at most two slots. -/
def DoneFrag (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (out : EnclosedLevelOutcome k) : Prop :=
  out.Sem C_w V inp → DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ 2

/-- `DoneFrag` on the verified outcomes of the stage, and the coarse child partitions of a ready
hand-off. -/
def V2DoneFrag (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) : V2Outcome n K k → Prop
  | .ready r => ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y
  | .done out => DoneFrag C_w V inp blk out

lemma doneFrag_disc {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (D : CakeSlot) (i₁ i₂ : Fin k) :
    DoneFrag C_w V inp blk (.discrepancy D i₁ i₂) :=
  fun _ => ⟨denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂, fun _ _ h => by
    cases h⟩

/-- A specification and a leaf property of the same tree combine. -/
lemma specDep_and_leaves {α : Type} {V : Fin n → CakeValuation} {P : α → ℕ → Prop}
    {Q : α → Prop} {t : RWTree n α} (hs : SpecDep V P t) (hl : Leaves Q t) :
    SpecDep V (fun x m => P x m ∧ Q x) t := by
  induction hs with
  | pure hp =>
    cases hl with
    | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
    cases hl with
    | eval hk => exact .eval ha0 hab hb1 (ih (hk _))
  | cut ha0 ha1 ht0 ht1 _ ih =>
    cases hl with
    | cut hk => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b)

/-- The leftover readings keep their slots. -/
lemma leaves_readTagged (b : Fin n) (w : ℝ) :
    ∀ L : List CakeSlot, Leaves (fun xs : List (CakeSlot × ℝ) => xs.map Prod.fst = L)
      (readTagged b w L)
  | [] => .pure rfl
  | S :: L => .eval fun _ => (leaves_readTagged b w L).map fun xs hxs => by simp [hxs]

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ} {C_w : ℝ}

/-- **The pruning exit**, and every other leaf after the tests, satisfies `V2DoneFrag`. -/
theorem leaves_afterTestsV2 (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {sv : Fin k → ℝ} {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hsgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
      fun i => sg a (shellTitle (depot₀ inp) i))
    (hbaseRaw : IsConsecutiveShellPartition hk (atom S .baseR) fun p => base ((stockOrder k).symm p))
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot) (vWs : Fin 2 → ℝ) :
    Leaves (V2DoneFrag C_w V inp blk) (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs with hp
  · refine .pure fun hsem => ⟨?_, fun acct kind h => ?_⟩
    · have hL := layOKV2_of_raw (p := subs inp sv) (site := site) hk hS hadj hsgRaw hbaseRaw hdepT
      have hpw := OracleDenseF1Complete.grantsPW_outGrants hsem
      have hlen : depT.length = (loV2 S inp.W_slot).length := by rw [← hdepT, List.length_map]
      exact frag2_placedL hinp hdense hB hc hk hL hbaseRaw 0 (hsgRaw 0)
        (by show depT.length ≤ _; rw [hlen]; exact loV2_length hS hadj inp.W_slot) hpw
    · cases h
      simp only [FullPrelimState.entryAccount, List.length_map, List.length_cons]
      show (if neOf S then [atom S .c0] else []).length + 1 ≤ 2
      split_ifs <;> simp
  · refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => ?_
    intro a x y hxy
    exact prelim_child_coarse hinp sv (normTable inp sv) (optMatch inp (normTable inp sv))
      (subs inp sv) (atom S (.sp (wI a))) (vWs a) hxy

/-- **Every leaf of the layout stage** satisfies `V2DoneFrag`. -/
theorem leaves_layoutStageV2 (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) (sv : Fin k → ℝ) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) :
    Leaves (V2DoneFrag C_w V inp blk) (layoutStageV2 inp hk sv S fg zc site) := by
  unfold layoutStageV2
  refine (OracleDenseF1Complete.leaves_cutConsecutiveSubslots _ k hk _ _).bind fun sg0 h0 => ?_
  refine (OracleDenseF1Complete.leaves_cutConsecutiveSubslots _ k hk _ _).bind fun sg1 h1 => ?_
  refine (leaves_readTagged _ _ _).bind fun depT hdepT => ?_
  refine (OracleDenseF1Complete.leaves_cutConsecutiveSubslots _ k hk _ _).bind fun baseC hb => ?_
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure (doneFrag_disc blk _ _ _)
  | none =>
      refine (Leaves.triv _).bind fun vWs _ => ?_
      refine leaves_afterTestsV2 hinp hdense hB hc hk hS hadj fg zc site (fun a => ?_) ?_ hdepT vWs
      · have e : (fun i => ordSgV2 inp sg0 sg1 a (shellTitle (depot₀ inp) i)) = ![sg0, sg1] a := by
          funext i; simp [ordSgV2, shellTitle]
        rw [e]
        fin_cases a
        · exact h0
        · exact h1
      · have e : (fun p => (fun t => baseC (stockOrder k t)) ((stockOrder k).symm p)) = baseC := by
          funext p; simp
        rw [e]; exact hb

/-- **Every leaf after the stock** satisfies `V2DoneFrag`. -/
theorem leaves_reserveStageV2 (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (rule : SiteRule n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S) :
    Leaves (V2DoneFrag C_w V inp blk) (reserveStageV2 inp rule hk sv S) := by
  classical
  unfold reserveStageV2
  split_ifs with hx
  · exact .pure (doneFrag_disc blk _ _ _)
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
      leaves_layoutStageV2 hinp hdense hB hc hk sv hS hadj _ _ _

/-- **Section C.2 with the extended invariant.** `stockStageV2_spec`, and every verified outcome
satisfies `DoneFrag`. -/
theorem stockStageV2_spec_frag (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (rule : SiteRule n K k)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
    (hfit : FitV2 inp sv) :
    SpecDep V (fun out q => (q ≤ 4000 * k * mS inp + 18 * k + 12 * inp.activeEdges.card +
        (2 * (k * mS inp) + 3 * k + layStageBudgetV2 inp) ∧ V2Outcome.Valid C_w j₀ V inp out) ∧
        V2DoneFrag C_w V inp blk out)
      (stockStageV2 inp rule hk sv) := by
  have hpos := sv_pos hinp hsv
  have hstock := prepareStockMemo_spec_geom (c2Bank inp sv) (c2Bank_valid hsv hpos) (stockP inp hk)
  unfold stockStageV2
  refine (SpecDep.of_spec hstock).bind fun out q₁ ⟨⟨hout, hgeo⟩, hq₁⟩ => ?_
  have hq₁' := hq₁.trans (stock_cost_le hk sv)
  cases out with
  | inl Wd =>
      exact .pure ⟨⟨by omega, stock_disc_sem hinp hsv hk hout, trivial⟩, doneFrag_disc blk _ _ _⟩
  | inr S =>
      obtain ⟨raw, hraw, hadj⟩ := hgeo S rfl
      have hadj' : LocAdj S := by rw [hraw]; exact locAdj_of_raw hadj
      exact (specDep_and_leaves (reserveStageV2_spec hCw hinp hdense rule hsv hk hfit hout hadj')
        (leaves_reserveStageV2 hinp hdense hB hc rule hk sv hout hadj')).mono
        fun out q ⟨⟨hq, hv⟩, hf⟩ => ⟨⟨by omega, hv⟩, hf⟩

end DoneFrag

/-! ## Part 4: Two discrepancies read off a ready hand-off

A ready hand-off of `runDensePrelimV2With` already holds two free discrepancies, which we return
at once, without a query.

1. *A null reference row.* If the reference buyer values the reserve `C_0` at `0` while some row
   values it at `N^{-18000}` of the working slot, `C_0` is a discrepancy between them.
2. *A large calibration demand.* If fine stock failed its calibration, the demand of row `i` is
   `|σ_i(Z) - c_i|` in units of the working slot (`PrelimV2Ready.aux_p`). We want every demand to
   fit the anchor at `K_tax = N^{1245}`, as the compression error does (`bErr_strict`), namely
   `K_tax |σ_i(Z) - c_i| ≤ F / (200 k)`. If a row misses this, the attainer `u` of the
   calibration has `σ_u(Z) = c_u`, so `Z` or `C_0` separates `i` from `u` by half the demand,
   which is far above `N^{-18000}` (`auxPick`). -/

section ReadyDisc

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ}

/-- The reference buyer values `C_0` at `0`, and some row values it at least `N^{-18000}`. -/
def NullRefDisc (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) : Prop :=
  r.lay.S.bVal inp.r_ref = 0 ∧ ∃ i, δt k ≤ r.lay.S.bVal i

/-- Some calibration demand misses the anchor at `K_tax = N^{1245}`. -/
def AuxBig (r : PrelimV2Ready n K k) : Prop :=
  ∃ i, OracleDenseAuditF5.Fm k / (200 * k) < OracleDenseF1Transfer.KtaxF k * r.aux_p i

/-- The discrepancy of a large calibration demand of row `i`: the prefix `Z` or the reserve
`C_0`, whichever separates `i` from the attainer more. -/
noncomputable def auxPick (r : PrelimV2Ready n K k) (i : Fin k) : EnclosedLevelOutcome k :=
  match r.cal with
  | some res =>
      if |r.lay.S.bVal i - r.lay.S.bVal res.attainer| ≤ |res.zVal i - res.zVal res.attainer| then
        .discrepancy res.Z i res.attainer
      else .discrepancy r.lay.S.C0 i res.attainer
  | none => .discrepancy r.lay.S.C0 i i

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

lemma C0_sub_W (hr : r.Valid j₀ V inp) : r.lay.S.C0.toSet ⊆ inp.W_slot.toSet :=
  (C0_sub_Wc hr.stock_valid).trans hr.stock_valid.hWcSub

lemma bVal_eq_r (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    r.lay.S.bVal i = inp.mval V i r.lay.S.C0.toSet / inp.mval V i inp.W_slot.toSet := by
  rw [hr.stock_valid.hbVal i, c2Bank_normVal hr.sv_eq (sv_pos hinp hr.sv_eq)]

lemma disc_thr_eq (k : ℕ) : (N_prec k)⁻¹ ^ c_disc = δt k := (δt_eq k).symm

/-- **The null-reference discrepancy is verified.** -/
theorem nullRef_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (h : NullRefDisc inp r) (i : Fin k) (hi : δt k ≤ r.lay.S.bVal i) :
    (EnclosedLevelOutcome.discrepancy r.lay.S.C0 i inp.r_ref).Sem C_w V inp := by
  refine ⟨C0_sub_W hr, ?_⟩
  rw [← bVal_eq_r hinp hr, ← bVal_eq_r hinp hr, h.1, sub_zero, disc_thr_eq]
  have hδ := δt_pos (k := k) (by have := hinp.two_le_k; omega)
  rw [abs_of_pos (by linarith)]
  exact hi

/-- The calibration demand vanishes unless fine stock failed its calibration. -/
lemma aux_p_cases (r : PrelimV2Ready n K k) (i : Fin k) :
    r.aux_p i = 0 ∨ ∃ res, r.cal = some res ∧ res.passed = false ∧
      r.aux_p i = |res.zVal i - r.lay.S.bVal i| := by
  unfold PrelimV2Ready.aux_p
  rcases hc : r.cal with _ | res
  · exact Or.inl rfl
  · cases hp : res.passed
    · exact Or.inr ⟨res, rfl, hp, by simp [hp]⟩
    · exact Or.inl (by simp [hp])

lemma Fm_div_pos (hk : 1 ≤ k) : 0 < OracleDenseAuditF5.Fm k / (200 * k) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (OracleDenseAuditF5.ypow_pos hk 3) (by positivity)

/-- Half of the anchor's room `F / (200 k K_tax)` is far above `N^{-18000}`. -/
lemma aux_gap (hk : 1 ≤ k) :
    δt k ≤ OracleDenseAuditF5.Fm k / (200 * k) / OracleDenseF1Transfer.KtaxF k / 2 := by
  unfold OracleDenseF1Transfer.KtaxF OracleDenseAuditF5.Fm
  rw [δt_eq_yp, ← ypow_eq_yp, div_inv_eq_mul]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : OracleDenseAuditF5.ypow k 3 / (200 * k) * OracleDenseAuditF5.ypow k 1245 / 2 =
      OracleDenseAuditF5.ypow k 1248 / (400 * k) := by
    rw [OracleDenseAuditF5.ypow_add' k (show 3 + 1245 = 1248 by norm_num)]
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : OracleDenseAuditF5.ypow k 18000 ≤ OracleDenseAuditF5.ypow k 1249 :=
    OracleDenseAuditF5.ypow_anti hk (by norm_num)
  have h2 : OracleDenseAuditF5.ypow k 1249 * (400 * k) ≤ OracleDenseAuditF5.ypow k 1248 := by
    rw [OracleDenseAuditF5.ypow_add' k (show 1248 + 1 = 1249 by norm_num), OracleDenseAuditF5.ypow_one]
    have hy := OracleDenseAuditF5.ypow_pos hk 1248
    have hky := OracleDenseAuditF5.k_mul_y hk
    nlinarith
  have h3 := OracleDenseAuditF5.ypow_pos hk 18000
  nlinarith

/-- **The discrepancy of a large calibration demand is verified.** -/
theorem auxPick_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {i : Fin k}
    (hi : OracleDenseAuditF5.Fm k / (200 * k) < OracleDenseF1Transfer.KtaxF k * r.aux_p i) :
    (auxPick r i).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  rcases aux_p_cases r i with h0 | ⟨res, hres, hfail, haux⟩
  · rw [h0, mul_zero] at hi
    exact absurd hi (not_lt.mpr (Fm_div_pos hk1).le)
  have hfine : r.lay.S.kind = .fine := by
    by_contra hnf
    rw [hr.cal_none hnf] at hres
    exact nomatch hres
  have hcal := hr.cal_fine hfine
  have hmem : res ∈ (r.zHost, r.cal).2 := by show res ∈ r.cal; rw [hres]; rfl
  obtain ⟨hZsub, hzv, -, hatt, -, -, -⟩ := hcal.2.2 res hmem
  have hpos := sv_pos hinp hr.sv_eq
  have hz : ∀ x, res.zVal x = inp.mval V x res.Z.toSet / inp.mval V x inp.W_slot.toSet := fun x => by
    rw [hzv x, c2Bank_normVal hr.sv_eq hpos]
  have hb : ∀ x, r.lay.S.bVal x = inp.mval V x r.lay.S.C0.toSet / inp.mval V x inp.W_slot.toSet :=
    bVal_eq_r hinp hr
  -- the attainer has `σ_u(Z) = c_u`
  have hzb : res.zVal res.attainer = r.lay.S.bVal res.attainer := by
    rw [hzv, hatt, hr.stock_valid.hbVal]
  have hKt : 0 < OracleDenseF1Transfer.KtaxF k :=
    lt_of_lt_of_le one_pos (KtaxF_ge_one hk1)
  have hbig : OracleDenseAuditF5.Fm k / (200 * k) / OracleDenseF1Transfer.KtaxF k <
      |res.zVal i - r.lay.S.bVal i| := by
    rw [← haux, div_lt_iff₀ hKt]
    linarith [mul_comm (OracleDenseF1Transfer.KtaxF k) (r.aux_p i)]
  have htri : |res.zVal i - r.lay.S.bVal i| ≤ |res.zVal i - res.zVal res.attainer| +
      |r.lay.S.bVal i - r.lay.S.bVal res.attainer| := by
    have h1 := abs_sub_le (res.zVal i) (res.zVal res.attainer) (r.lay.S.bVal i)
    have h2 : |res.zVal res.attainer - r.lay.S.bVal i| =
        |r.lay.S.bVal i - r.lay.S.bVal res.attainer| := by rw [hzb, abs_sub_comm]
    linarith
  have hgap := aux_gap hk1
  have hWsub : res.Z.toSet ⊆ inp.W_slot.toSet := by
    have h7 := atom_sub hr.stock_valid (.sp 7)
    exact hZsub.trans h7
  unfold auxPick
  rw [hres]
  dsimp only
  split_ifs with hle
  · refine ⟨hWsub, ?_⟩
    rw [disc_thr_eq, ← hz, ← hz]
    linarith
  · refine ⟨C0_sub_W hr, ?_⟩
    rw [disc_thr_eq, ← hb, ← hb]
    push Not at hle
    linarith

/-- Every pick is a discrepancy. -/
lemma auxPick_disc (r : PrelimV2Ready n K k) (i : Fin k) :
    ∃ D i₁ i₂, auxPick r i = .discrepancy D i₁ i₂ := by
  unfold auxPick
  split
  · split_ifs
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

end ReadyDisc

/-! ## Part 5: The preliminary stage

`runDenseFinePrelim` is the stage of `OracleDensePrelimV2` with the sites of Appendix E
(`appESites`), the private-price exit in the stock's order (`payTreeF`), and the two free
discrepancies of Part 4. Every verified outcome satisfies `AuditPost`, and a ready hand-off
satisfies `FinePrelimReady.Valid`. -/

section Stage

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ}

/-- **What the stage hands to the loop, the audit and the exits**: a ready hand-off of
`OracleDensePrelimV2` without the two free discrepancies of Part 4. -/
structure FinePrelimReady (n K k : ℕ) where
  v2 : PrelimV2Ready n K k

/-- Result of the stage. -/
inductive FinePrelimOutcome (n K k : ℕ)
  | ready (r : FinePrelimReady n K k)
  | done (out : EnclosedLevelOutcome k)

/-- **The guarantees of a ready hand-off**: those of `OracleDensePrelimV2` (`PrelimV2Ready.Valid`),
a reference row that values the reserve at `0` only if every row values it below `N^{-18000}`,
and calibration demands that fit the anchor at `K_tax = N^{1245}`. -/
structure FinePrelimReady.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) : Prop where
  v2 : r.v2.Valid j₀ V inp
  nullRef : r.v2.lay.S.bVal inp.r_ref = 0 → ∀ i, ¬ δt k ≤ r.v2.lay.S.bVal i
  aux_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * r.v2.aux_p i ≤ OracleDenseAuditF5.Fm k / (200 * k)
  /-- The child partitions are coarser than the call's. -/
  coarse : ∀ a x y, inp.reader x = inp.reader y →
    (r.v2.st.layout a).child.reader x = (r.v2.st.layout a).child.reader y

/-- What the stage guarantees. -/
def FinePrelimOutcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    FinePrelimOutcome n K k → Prop
  | .ready r => r.Valid j₀ V inp
  | .done out => AuditPost C_w V inp blk out

open Classical in
/-- The two free discrepancies of a ready hand-off (Part 4). -/
noncomputable def finePost (inp : EnclosedLevelInput n K k) :
    V2Outcome n K k → FinePrelimOutcome n K k
  | .done out => .done out
  | .ready r =>
      if h : NullRefDisc inp r then .done (.discrepancy r.lay.S.C0 h.2.choose inp.r_ref)
      else if h2 : AuxBig r then .done (auxPick r h2.choose)
      else .ready ⟨r⟩

open Classical in
/-- **The preliminary stage of a dense level-`j` call** (Sections C.2, D.2, F.2 and G.1 and
Appendices E and H.1): `runDensePrelimV2` with the private-price exit cut in the stock's order,
and the two free discrepancies of a ready hand-off. -/
noncomputable def runDenseFinePrelim (inp : EnclosedLevelInput n K k) :
    RWTree n (FinePrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitV2 inp sv then (stockStageV2 inp appESites hk sv).map (finePost inp)
      else (payTreeF inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

/-- The query constant of the stage. -/
noncomputable def C_w_fine_prelim : ℝ := 10 ^ 6

lemma C_w_fine_prelim_pos : 0 < C_w_fine_prelim := by unfold C_w_fine_prelim; norm_num

lemma C_w_v2_le_fine : C_w_prelim_v2 ≤ C_w_fine_prelim := by
  unfold C_w_prelim_v2 C_w_fine_prelim; norm_num

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- A ready hand-off of version 2 either gives a verified discrepancy or a valid ready hand-off. -/
theorem finePost_valid {C_w : ℝ} (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp)
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y) :
    (finePost inp (.ready r)).Valid C_w j₀ V inp blk := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold finePost
  dsimp only
  split_ifs with h h2
  · exact auditPost_disc blk (nullRef_sem hinp hr h _ h.2.choose_spec)
  · have hs := auxPick_sem (C_w := C_w) hinp hr h2.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := auxPick_disc r h2.choose
    show AuditPost C_w V inp blk (auxPick r h2.choose)
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · refine ⟨hr, fun h0 i => ?_, fun i => ?_, hco⟩
    · intro hle
      exact h ⟨h0, i, hle⟩
    · by_contra hlt
      exact h2 ⟨i, lt_of_not_ge hlt⟩

/-- **The specification of the stage.** For a valid dense entrance whose joint blocks are
intervals of the stock's order, at most `B_*` of them, the stage asks at most
`(30/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`. Every verified outcome
satisfies `AuditPost`, and a ready hand-off satisfies `FinePrelimReady.Valid`. -/
theorem runDenseFinePrelim_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp blk)
      (runDenseFinePrelim inp) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hCw' : C_w_prelim_v2 ≤ C_w := C_w_v2_le_fine.trans hCw
  have hCw2 : C_w_c2 ≤ C_w := C_w_c2_le_v2.trans hCw'
  suffices hs : SpecDep V (fun out q => q ≤ v2Budget inp ∧ out.Valid C_w j₀ V inp blk)
      (runDenseFinePrelim inp) by
    exact hs.mono fun out q ⟨hq, hv⟩ => ⟨v2Budget_le hCw' hinp hdense hq, hv⟩
  unfold runDenseFinePrelim
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (stockStageV2_spec_frag hCw2 hinp hdense appESites hB hc hsv hk1 hfit).map
      fun out q ⟨⟨hq, hv⟩, hf⟩ => ⟨?_, ?_⟩
    · unfold v2Budget layStageBudgetV2 at *
      have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
      omega
    · cases out with
      | ready r => exact finePost_valid hinp blk hv hf
      | done out =>
          obtain ⟨hsem, -⟩ := hv
          obtain ⟨hfrag, hE⟩ := hf hsem
          exact ⟨hsem, hfrag, fun acct kind h =>
            (hE acct kind h).trans (le_trans (by norm_num) (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j))⟩
  · refine (payTreeF_spec hinp hdense hsv hfit hB hc).map fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    unfold v2Budget; omega

end Stage

/-! ## Part 6: A payment from one slot is one consecutive family

The calibrated exit pays from the single slot `C_0` (Lemma A.3, `TK.payClosedComparisonsSlot`).
The reference buyer first cuts off the tail, and then fills the quotas of the titles one after the
other from the rest (`TK.recutSlotPool`). With a single slot in the pool, each quota takes the next
interval of the slot, whatever the replies. So the grants are one consecutive family in the order
`titleEquiv` of the plan (`leaves_payOneSlot`), and only the last grant may hold a second piece. -/

section PayChain

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n : ℕ}

/-- Grants taken in order from `(a, b]`: each is an interval that starts where the previous one
ended, with at most one slot, and the remainder is the rest of `(a, b]`. -/
def ChainP : ℝ → ℝ → List (List CakeSlot) → List CakeSlot → Prop
  | a, b, [], rem => a ≤ b ∧ TK.slotListSet rem = Set.Ioc a b ∧ rem.length ≤ 1
  | a, b, g :: G, rem => ∃ y, a ≤ y ∧ TK.slotListSet g = Set.Ioc a y ∧ g.length ≤ 1 ∧ ChainP y b G rem

/-- From an empty pool, every grant is empty. -/
lemma leaves_fillSlotQuotas_nil (r : Fin n) (b : ℝ) :
    ∀ qs : List ℝ, Leaves (fun res : List (List CakeSlot) × List (CakeSlot × ℝ) =>
      ChainP b b res.1 (res.2.map Prod.fst)) (TK.fillSlotQuotas r qs [])
  | [] => .pure ⟨le_rfl, by simp [TK.slotListSet_nil], by simp⟩
  | q :: qs => by
      simp only [TK.fillSlotQuotas, TK.fillOneSlotQuota]
      show Leaves _ ((RWTree.pure ([], [])).bind _)
      refine (leaves_fillSlotQuotas_nil r b qs).map fun res hres => ?_
      exact ⟨b, le_rfl, by simp [TK.slotListSet_nil], by simp, hres⟩

/-- **From a single slot, the grants are taken in order**, whatever the replies. -/
lemma leaves_fillSlotQuotas_one (r : Fin n) :
    ∀ (qs : List ℝ) (R : CakeSlot) (v : ℝ),
      Leaves (fun res : List (List CakeSlot) × List (CakeSlot × ℝ) =>
        ChainP R.leftEnd R.rightEnd res.1 (res.2.map Prod.fst)) (TK.fillSlotQuotas r qs [(R, v)])
  | [], R, v => .pure ⟨R.hLe, by simp [TK.slotListSet_singleton, CakeSlot.toSet], by simp⟩
  | q :: qs, R, v => by
      simp only [TK.fillSlotQuotas, TK.fillOneSlotQuota]
      split_ifs with h1 h2
      · refine (leaves_fillSlotQuotas_one r qs R v).map fun res hres => ?_
        exact ⟨R.leftEnd, le_rfl, by simp [TK.slotListSet_nil], by simp, hres⟩
      · refine .cut fun x => ?_
        refine (leaves_fillSlotQuotas_one r qs (R.suffixAt x) (v - q)).map fun res hres => ?_
        refine ⟨R.clamp x, R.leftEnd_le_clamp x, ?_, by simp, hres⟩
        rw [TK.slotListSet_singleton]
        rfl
      · show Leaves _ (((RWTree.pure ([], [])).map _).bind _)
        refine (leaves_fillSlotQuotas_nil r R.rightEnd qs).map fun res hres => ?_
        refine ⟨R.rightEnd, R.hLe, ?_, by simp, hres⟩
        rw [TK.slotListSet_singleton]
        rfl

/-- The cut points of a chain. -/
lemma chainP_points : ∀ (a b : ℝ) (G : List (List CakeSlot)) (rem : List CakeSlot),
    ChainP a b G rem → ∃ y : ℕ → ℝ, y 0 = a ∧ (∀ i, i < G.length → y i ≤ y (i + 1)) ∧
      y G.length ≤ b ∧
      (∀ i (h : i < G.length), TK.slotListSet G[i] = Set.Ioc (y i) (y (i + 1)) ∧ G[i].length ≤ 1) ∧
      TK.slotListSet rem = Set.Ioc (y G.length) b ∧ rem.length ≤ 1
  | a, b, [], rem, ⟨hab, hset, hlen⟩ => ⟨fun _ => a, rfl, fun i h => by simp at h, hab,
      fun i h => by simp at h, hset, hlen⟩
  | a, b, g :: G, rem, ⟨y₀, hay, hg, hgl, hch⟩ => by
      obtain ⟨y, hy0, hmono, hlast, hstep, hrem, hreml⟩ := chainP_points y₀ b G rem hch
      refine ⟨fun i => if i = 0 then a else y (i - 1), by simp, fun i hi => ?_, ?_, fun i hi => ?_,
        ?_, hreml⟩
      · rcases i with _ | i
        · simp [hy0, hay]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact hmono i (by simp at hi; omega)
      · simpa using hlast
      · rcases i with _ | i
        · simp [hy0, hg, hgl]
        · simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel]
          exact hstep i (by simp at hi; omega)
      · simpa using hrem

/-- The values read before the quotas keep their slots. -/
lemma leaves_evalSlotsWithVals_fst (r : Fin n) :
    ∀ pool : List CakeSlot,
      Leaves (fun w : List (CakeSlot × ℝ) => w.map Prod.fst = pool) (TK.evalSlotsWithVals r pool)
  | [] => .pure rfl
  | S :: rest => by
    simp only [TK.evalSlotsWithVals]
    exact .eval fun vS => (leaves_evalSlotsWithVals_fst r rest).map fun w hw => by simp [hw]

/-- Two leaf properties combine. -/
lemma leaves_and {α : Type} {P Q : α → Prop} {t : RWTree n α} (hP : Leaves P t) (hQ : Leaves Q t) :
    Leaves (fun x => P x ∧ Q x) t := by
  induction hP with
  | pure hp => cases hQ with | pure hq => exact .pure ⟨hp, hq⟩
  | eval _ ih => cases hQ with | eval hk => exact .eval fun r => ih r (hk r)
  | cut _ ih => cases hQ with | cut hk => exact .cut fun r => ih r (hk r)

/-- What a recut of one slot gives: a consecutive cut `F` of the slot, with grant `t` covering
`F t`, and at most one piece per grant except the last, which has at most two. -/
def OneSlotCut {m : ℕ} (hm : 1 ≤ m) (S : CakeSlot) (out : Fin m → List CakeSlot) : Prop :=
  ∃ F : Fin m → CakeSlot, IsConsecutiveShellPartition hm S F ∧
    (∀ t, TK.slotListSet (out t) = (F t).toSet) ∧
    ∀ t, (out t).length ≤ 1 + (if t.val = m - 1 then 1 else 0)

lemma mono_points {y : ℕ → ℝ} {m : ℕ} (hmono : ∀ i, i < m → y i ≤ y (i + 1)) :
    ∀ i, i ≤ m → y 0 ≤ y i ∧ y i ≤ y m := by
  have h1 : ∀ i, i ≤ m → y 0 ≤ y i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (hmono i (by omega))
  have h2 : ∀ d i, i + d = m → y i ≤ y m := by
    intro d
    induction d with
    | zero => intro i h; rw [← h]; simp
    | succ d ih => intro i h; exact (hmono i (by omega)).trans (ih (i + 1) (by omega))
  exact fun i hi => ⟨h1 i hi, h2 (m - i) i (by omega)⟩

/-- **The recut of a single slot is a consecutive cut**, whatever the replies. -/
theorem leaves_recutSlotPool_one (r : Fin n) (S : CakeSlot) {m : ℕ} (hm : 0 < m)
    (quota : Fin m → ℝ) :
    Leaves (OneSlotCut (m := m) hm S) (TK.recutSlotPool r [S] hm quota) := by
  unfold TK.recutSlotPool
  refine (leaves_evalSlotsWithVals_fst r [S]).bind fun wpool hw => ?_
  obtain ⟨v, rfl⟩ : ∃ v, wpool = [(S, v)] := by
    rcases wpool with _ | ⟨⟨S', v⟩, _ | ⟨x, w⟩⟩
    · simp at hw
    · simp at hw; exact ⟨v, by rw [hw]⟩
    · simp at hw
  refine (leaves_and (leaves_fillSlotQuotas_one r (List.ofFn quota) S v)
    (OracleDenseNarrowPay.leaves_fillSlotQuotas r (List.ofFn quota) [(S, v)])).map
    fun ⟨grants, finalRem⟩ ⟨hch, hlen, _⟩ => ?_
  dsimp only at hch hlen ⊢
  rw [List.length_ofFn] at hlen
  obtain ⟨y, hy0, hmono, hlast, hstep, hrem, hreml⟩ :=
    chainP_points _ _ _ _ hch
  rw [hlen] at hmono hlast hrem
  have hpts := mono_points hmono
  have hb : ∀ t : Fin m, (grants[t.val]?).getD [] = grants[t.val]'(by omega) := by
    intro t
    have hlt : t.val < grants.length := by omega
    simp [hlt]
  set e : Fin m → ℝ := fun t => if t.val = m - 1 then S.rightEnd else y (t.val + 1) with he
  have hy_lo : ∀ i, i ≤ m → S.leftEnd ≤ y i := fun i hi => hy0 ▸ (hpts i hi).1
  have hy_hi : ∀ i, i ≤ m → y i ≤ S.rightEnd := fun i hi => (hpts i hi).2.trans hlast
  have hey : ∀ t : Fin m, y t.val ≤ e t := by
    intro t
    simp only [e]
    split_ifs
    · exact hy_hi _ (by omega)
    · exact hmono _ t.isLt
  let F : Fin m → CakeSlot := fun t =>
    ⟨y t.val, max (y t.val) (e t), S.hLeft.trans (hy_lo _ (by omega)), le_max_left _ _,
      max_le ((hy_hi _ (by omega)).trans S.hRight) (by
        simp only [e]
        split_ifs
        · exact S.hRight
        · exact (hy_hi _ (by omega)).trans S.hRight)⟩
  have hFr : ∀ t, (F t).rightEnd = e t := fun t => max_eq_right (hey t)
  refine ⟨F, ⟨?_, fun a ha => ?_, ?_⟩, fun t => ?_, fun t => ?_⟩
  · show y 0 = S.leftEnd; exact hy0
  · rw [hFr]
    show (if a = m - 1 then S.rightEnd else y (a + 1)) = y (a + 1)
    rw [ite_eq_right (by omega)]
  · rw [hFr]
    show (if m - 1 = m - 1 then S.rightEnd else y (m - 1 + 1)) = S.rightEnd
    simp
  · show TK.slotListSet (if t.val = m - 1 then (grants[t.val]?).getD [] ++ finalRem.map Prod.fst
        else (grants[t.val]?).getD []) = Set.Ioc (y t.val) (F t).rightEnd
    rw [hFr, hb t]
    obtain ⟨hs, -⟩ := hstep t.val (by omega)
    simp only [e]
    split_ifs with ht
    · rw [TK.slotListSet_append, hs, hrem]
      have e1 : t.val + 1 = m := by omega
      rw [e1]
      exact Set.Ioc_union_Ioc_eq_Ioc ((hpts _ (by omega)).2) hlast
    · exact hs
  · show (if t.val = m - 1 then (grants[t.val]?).getD [] ++ finalRem.map Prod.fst
        else (grants[t.val]?).getD []).length ≤ _
    rw [hb t]
    obtain ⟨-, hl⟩ := hstep t.val (by omega)
    split_ifs with ht
    · rw [List.length_append]; omega
    · omega

end PayChain

/-! ## Part 7: The payment of a placement in the stock's order

`OracleDenseNarrowPay.runPlacementNarrow` pays a plan that `Classical.choose` picks, so its order
of titles is arbitrary. The certificate of a plan does not involve that order, so we pay the same
plan with the order `σ` of our choice (`runPlacementOrd`). Paid from a single slot, the grants of a
verified payment are then one consecutive family in the order `σ⁻¹` (`PayFam`), and a failed reading
keeps the saved grants (`leaves_runPlacementOrd`). -/

section PayOrd

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves payLayoutNarrow runPlacementNarrow PlFrag
  OutFragBound payLayoutNarrow_spec costNarrow)
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseAuditF5 (readSlotIn readSlotIn_spec ypow)

variable {n K k : ℕ}

/-- Grants that are one consecutive family in position order `pos`, with at most one further
piece, at the title in the last position. -/
def PayFam (hk : 1 ≤ k) (pos : Fin k → Fin k) (pay : Fin k → List CakeSlot) : Prop :=
  ∃ X : CakeSlot, ∃ F : Fin k → CakeSlot, IsConsecutiveShellPartition hk X F ∧
    (∀ l, TK.slotListSet (pay l) = (F (pos l)).toSet) ∧
    ∀ l, (pay l).length ≤ 1 + (if (pos l).val = k - 1 then 1 else 0)

/-- The shape of a verified payment from one slot. -/
def PayOneShape {Buyer : Type} (hk : 1 ≤ k) (te : Fin k ≃ Fin k) :
    TK.SlotPaymentOutcome Buyer (Fin k) → Prop
  | .verified grants _ _ _ => PayFam hk te.symm grants
  | .discrepant _ _ _ _ => True

/-- **A payment from one slot hands out one consecutive family** in the order of the plan. -/
lemma leaves_payOneSlot {Buyer : Type} [Fintype Buyer] [DecidableEq Buyer]
    (hk : 0 < k) (rd : Buyer → Fin n) (runSlot : CakeSlot)
    (bankVal : Buyer → ℝ) (runRefVal : ℝ) (G : BipOpenGraph Buyer (Fin k)) (p : Fin k → ℝ)
    (i_ref : Buyer) (te : Fin k ≃ Fin k) (h τ' : ℝ) :
    Leaves (PayOneShape (Buyer := Buyer) hk te)
      (TK.payClosedComparisonsSlot hk rd runSlot [] bankVal runRefVal G p i_ref te h τ') := by
  classical
  unfold TK.payClosedComparisonsSlot
  dsimp only
  refine (Leaves.triv _).bind fun x_tail _ => ?_
  refine (leaves_recutSlotPool_one _ _ hk _).bind fun outSlots hcut => ?_
  refine (Leaves.triv _).bind fun tailFn _ => ?_
  refine (Leaves.triv _).bind fun obs _ => ?_
  split
  · exact .pure trivial
  · split
    · exact (Leaves.triv _).map fun _ _ => trivial
    · refine .pure ?_
      obtain ⟨F, hF, hset, hlen⟩ := hcut
      exact ⟨_, F, hF, fun l => hset _, fun l => hlen _⟩

/-- The shape of an outcome of a layout payment from one slot: the grants of a verified payment
are the holdings and one family in the order `pos`, and a failed reading keeps the saved
grants. -/
def NarrowShape (hk : 1 ≤ k) (pos : Fin k → Fin k) (hold g₀ : Fin k → List CakeSlot) :
    EnclosedLevelOutcome k → Prop
  | .completed _ _ => False
  | .continued g _ _ _ _ => ∃ pay, PayFam hk pos pay ∧ g = fun l => hold l ++ pay l
  | .earlyDivision acct _ =>
      (∃ pay, PayFam hk pos pay ∧ acct.grants = fun l => hold l ++ pay l) ∨ acct.grants = g₀
  | .discrepancy _ _ _ => False

/-- **Every outcome of a layout payment from one slot has the shape `NarrowShape`.** -/
lemma leaves_payLayoutNarrow_one (inp : EnclosedLevelInput n K k) (L : PayLayout k)
    (hL : L.others = []) (pl : LPlan k) :
    Leaves (NarrowShape L.hk pl.titleEquiv.symm L.hold L.acct.grants)
      (payLayoutNarrow inp L pl) := by
  classical
  unfold payLayoutNarrow
  rw [hL]
  refine (leaves_payOneSlot L.hk inp.reader L.run L.bankVal L.runRef inp.G pl.p inp.r_ref
    pl.titleEquiv pl.h _).bind fun out hout => ?_
  cases out with
  | verified grants tail ogv tv =>
      refine .pure ?_
      split_ifs
      · exact ⟨grants, hout, rfl⟩
      · exact Or.inl ⟨grants, hout, rfl⟩
  | discrepant piece pv i₁ i₂ =>
      dsimp only
      split_ifs
      · exact (Leaves.triv _).map fun _ _ => Or.inr rfl
      · exact .pure (Or.inr rfl)

/-- The certificate of a plan does not depend on its order of titles. -/
lemma lcert_order {inp : EnclosedLevelInput n K k} {bk : Fin k → ℝ} {pl : LPlan k}
    (h : LCert inp bk pl) (σ : Fin k ≃ Fin k) : LCert inp bk { pl with titleEquiv := σ } :=
  { G'_sub := h.G'_sub, fewer := h.fewer, matching := h.matching, supp := h.supp, p_sum := h.p_sum
    slack := h.slack, h_floor := h.h_floor, progress := h.progress }

open Classical in
/-- **Choose a placement and pay it in the order `σ`**: `runPlacementNarrow` with the plan's order
of titles replaced by `σ`. -/
noncomputable def runPlacementOrd {m : ℕ} {ι C : Type} [Fintype ι]
    (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) (σ : Fin k ≃ Fin k) :
    RWTree n (PlOutcome k) :=
  (readHold inp (P.hold P.c₀)).bind fun T₀ =>
  (readBank inp P.pool).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) P.run).bind fun rr =>
  (readProbes inp P.probes).bind fun pv =>
    if hM : inp.G.perfectMatchings.Nonempty then
      if hsel : ∃ c, ModelOK inp hM (P.mdl T₀ bank pv c) (P.thr c) then
        (readHold inp (P.hold (Classical.choose hsel))).bind fun T₁ =>
          if hpl : ypow k 40 * bank inp.r_ref ≤ rr ∧
              ∃ pl : LPlan k, LCert inp bank pl ∧ pl.sc = T₁ then
            (payLayoutNarrow inp (P.layout (Classical.choose hsel) bank rr)
              { Classical.choose hpl.2 with titleEquiv := σ }).map PlOutcome.done
          else .pure .declined
      else .pure .declined
    else .pure .declined

/-- The shape of a placement outcome paid from one slot in the order `σ`. -/
def PlShape {m : ℕ} {ι C : Type} [Fintype ι] (P : Placement k m ι C) (σ : Fin k ≃ Fin k) :
    PlOutcome k → Prop
  | .done out => ∃ c, NarrowShape P.hk σ.symm (P.hold c) P.acct.grants out
  | .declined => True

/-- **Every outcome of the ordered placement has the shape `PlShape`**, whatever the replies. -/
lemma leaves_runPlacementOrd {m : ℕ} {ι C : Type} [Fintype ι] (inp : EnclosedLevelInput n K k)
    (P : Placement k m ι C) (hP : P.others = []) (σ : Fin k ≃ Fin k) :
    Leaves (PlShape P σ) (runPlacementOrd inp P σ) := by
  classical
  unfold runPlacementOrd
  refine (Leaves.triv _).bind fun T₀ _ => (Leaves.triv _).bind fun bank _ =>
    (Leaves.triv _).bind fun rr _ => (Leaves.triv _).bind fun pv _ => ?_
  split_ifs with hM hsel
  · refine (Leaves.triv _).bind fun T₁ _ => ?_
    split_ifs with hpl
    · exact (leaves_payLayoutNarrow_one inp _ hP _).map fun out h => ⟨_, h⟩
    · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The ordered placement** has the guarantees of `runPlacementNarrow_spec` (`P.cost` plus the
narrowed readings), and every outcome has the shape `PlShape`. -/
theorem runPlacementOrd_spec {m : ℕ} {ι C : Type} [Fintype ι] [Fintype C]
    (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {P : Placement k m ι C} (hP : P.Valid V inp)
    (hone : P.others = []) (σ : Fin k ≃ Fin k) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out) ∧
        PlShape P σ o ∧
        ∀ out, o = .done out → ∀ acct' kind, out = .earlyDivision acct' kind →
          acct'.E.length ≤ max 1 (3 * P.acct.E.length))
      (costNarrow inp P) (runPlacementOrd inp P σ) := by
  classical
  have hnar : P.others.length + 2 ≤ 100 * k + 10 := by rw [hone]; simp
  suffices hmain : RWTree.Spec V (fun o => o.Sem C_w V inp ∧
      (∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out) ∧
      ∀ out, o = .done out → ∀ acct' kind, out = .earlyDivision acct' kind →
          acct'.E.length ≤ max 1 (3 * P.acct.E.length))
      (costNarrow inp P) (runPlacementOrd inp P σ) by
    exact (OracleDenseNarrowPay.spec_and_leaves hmain (leaves_runPlacementOrd inp P hone σ)).mono_post
      fun o h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
  have hcov0 := hP.cover P.c₀
  unfold runPlacementOrd costNarrow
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
      refine ((readHold_spec V inp (fun t => hcov.grants_pw t)).bind
        (q₂ := P.payQ inp + 2 * (P.others.length + 2))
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
        have hscOK : ScOK V inp (P.layout c (P.bankTrue V inp) rr)
            { Classical.choose hpl.2 with titleEquiv := σ } := by
          intro a b hab
          show (Classical.choose hpl.2).sc a b = _
          rw [hsc]
          unfold gTable
          rw [ite_eq_left hab]
          rfl
        refine RWTree.Spec.map (payLayoutNarrow_spec C_w hCw hinp hdense hL hscOK
          (lcert_order hcert σ) hnar) fun out ⟨hout, hfrag⟩ => ⟨hout, fun _ _ => ⟨out, rfl⟩,
            fun out' h acct' kind hk' => ?_⟩
        cases h
        subst hk'
        exact hfrag.1
      · rw [dite_eq_right hpl]
        refine .pure ⟨trivial, fun hM' hpays => ?_, fun _ h => by cases h⟩
        exfalso
        apply hpl
        refine ⟨?_, hpays.plan c hcspec⟩
        rw [hrr]; exact hpays.run_frac
    · have hsel' : ¬ ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_right hsel']
      exact .pure ⟨trivial, fun hM' hpays => absurd hpays.sel hsel, fun _ h => by cases h⟩
  · rw [dite_eq_right hM]
    exact .pure ⟨trivial, fun hM' _ => absurd hM' hM, fun _ h => by cases h⟩

end PayOrd

/-! ## Part 8: The grants of the calibrated exit satisfy the extended invariant

At the calibrated exit, layout `a` has stopped. Its holdings are the layout's own pieces, the
recut grants of its children, and further pieces `Xe` parked at the depot (the child's held chart
`E`). Flipping a pair `s` swaps its two arms between their sites, so the holdings of an
orientation `e` are those of the layout `flipLay L e`, whose sites are flipped
(`hold_perm`). Nothing else in the layout depends on the sites, so `ownPieces_layout` applies to
`flipLay L e` as it does to `L` (`layOK_flip`). A verified payment from `C_0` adds one family in
the stock's order (`PayFam`), and `denseGrantsFrag2_of_layout` handles the recut grants
(`frag2_exit`). The family's last grant may hold a second piece, so we count one empty slot more
at the last title, which changes no set (`frag2_of_equiv`). -/

section ExitFrag

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (grantsPW_drop_mid)

variable {n K k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- **The layout with the pairs of `e` flipped**: pair `s` has its sites exchanged if `e s`. -/
def flipLay (L : LayV2 k P) (e : Fin L.S.numForeground → Bool) : LayV2 k P :=
  { L with site := fun s b => L.site s (if e s then b.rev else b) }

/-- The owner of arm `x` under orientation `e`, as in `directSwap`. -/
def swapOwn (L : LayV2 k P) (e : Fin L.S.numForeground → Bool) (x : Fin L.S.numForeground × Fin 2) :
    Fin k :=
  L.site x.1 (if e x.1 then x.2.rev else x.2)

lemma layOK_flip {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool}
    {L : LayV2 k P} (hL : LayOKV2 L B V ne) (e : Fin L.S.numForeground → Bool) :
    LayOKV2 (flipLay L e) B V ne :=
  ⟨hL.hk, hL.stock, hL.adj, hL.sgT, hL.sgD, hL.sgU, hL.baseS, hL.baseD, hL.baseU, hL.dep, hL.ne_eq⟩

lemma flatMap_singleton_eq {α β : Type} (f : α → β) (l : List α) :
    (l.flatMap fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- The arms that orientation `e` gives title `t` are the arms of `flipLay L e` at `t`. -/
lemma arms_perm (L : LayV2 k P) (e : Fin L.S.numForeground → Bool) (t : Fin k) :
    (((Finset.univ.filter fun x => swapOwn L e x = t).toList.map
      fun x : Fin L.S.numForeground × Fin 2 => AIdx.arm (k := k) x.1 x.2)).Perm
      (armsAt (flipLay L e) t) := by
  classical
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_armsAt (L := flipLay L e) t)).mpr fun y => ?_
  · refine List.Nodup.map (fun x x' h => ?_) (Finset.nodup_toList _)
    have h' : AIdx.arm (k := k) x.1 x.2 = AIdx.arm x'.1 x'.2 := h
    injection h' with h1 h2
    exact Prod.ext h1 h2
  · constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx' := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      exact mem_armsAt.mpr ⟨x.1, x.2, rfl, hx'⟩
    · intro hy
      obtain ⟨s, b, rfl, hsb⟩ := mem_armsAt.mp hy
      exact List.mem_map.mpr ⟨(s, b), Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb⟩), rfl⟩

/-- The pieces of a title are its pieces without the arms, and its arms. -/
lemma placedL_perm (L : LayV2 k P) (a : Fin 2) (t : Fin k) :
    (placedL L a t).Perm (placedNoArms L a t ++ (armsAt L t).map (atom L.S)) := by
  classical
  rw [OracleDensePrelimV2.placedL_eq, ← Multiset.coe_eq_coe]
  unfold heldAt placedNoArms
  by_cases ht : t = L.d
  · simp only [ht, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero]
    abel
  · simp only [ht, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero, List.append_nil]
    abel

/-- **The holdings of orientation `e`** are, up to order, the pieces of `flipLay L e` and the
further pieces `Xb`. -/
lemma hold_perm (L : LayV2 k P) (a : Fin 2) (Xb : Fin k → List CakeSlot)
    (e : Fin L.S.numForeground → Bool) (t : Fin k) :
    (OracleLastStep2.ownedHold (fun t => placedNoArms L a t ++ Xb t)
      (fun x : Fin L.S.numForeground × Fin 2 => [atom L.S (.arm x.1 x.2)]) (swapOwn L e) t).Perm
      (placedL (flipLay L e) a t ++ Xb t) := by
  classical
  unfold OracleLastStep2.ownedHold
  have harms : ((Finset.univ.filter fun x => swapOwn L e x = t).toList.flatMap
      fun x : Fin L.S.numForeground × Fin 2 => [atom L.S (.arm x.1 x.2)]).Perm
      ((armsAt (flipLay L e) t).map (atom L.S)) := by
    rw [flatMap_singleton_eq]
    have h := (arms_perm L e t).map (atom L.S)
    rw [List.map_map] at h
    exact h
  have hpl : (placedL (flipLay L e) a t).Perm
      (placedNoArms L a t ++ (armsAt (flipLay L e) t).map (atom L.S)) :=
    placedL_perm (flipLay L e) a t
  refine ((List.Perm.append_left _ harms).trans ?_)
  rw [← Multiset.coe_eq_coe]
  have h2 := Multiset.coe_eq_coe.mpr hpl
  simp only [← Multiset.coe_add] at h2 ⊢
  rw [h2]
  abel

/-- The invariant depends only on what each title holds and on how many pieces it holds. -/
lemma frag2_of_equiv {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {j : ℕ}
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {g g' : Fin k → List CakeSlot}
    (h : DenseGrantsFrag2 K j G rd blk g')
    (hset : ∀ l, TK.slotListSet (g l) = TK.slotListSet (g' l))
    (hlen : ∀ l, (g l).length ≤ (g' l).length) : DenseGrantsFrag2 K j G rd blk g := by
  obtain ⟨o, e, hW⟩ := h
  refine ⟨o, e, ⟨fun l => (hlen l).trans (hW.len_le l), hW.o_le, hW.o_priv, hW.wsum, hW.esum, ?_⟩⟩
  have : blockRuns blk g = blockRuns blk g' :=
    blockRuns_congr blk fun b => by
      ext x; simp only [mem_grantUnion, hset]
  rw [this]; exact hW.runs

/-- Replacing a title's pieces `B l` by one slot with the same set keeps the grants disjoint. -/
lemma grantsPW_replace {A B : Fin k → List CakeSlot} {C : Fin k → CakeSlot}
    (h : GrantsPW fun l => A l ++ B l) (hC : ∀ l, (C l).toSet = TK.slotListSet (B l)) :
    GrantsPW fun l => A l ++ [C l] := by
  obtain ⟨hA, hB, hAB⟩ := h.split
  refine ⟨fun l => ?_, fun l₁ l₂ hne => ?_⟩
  · refine List.pairwise_append.mpr ⟨hA.pw l, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
    rw [List.mem_singleton.mp hT, hC]
    have := hAB l l
    rw [OracleDenseAuditG3.disjoint_slotListSet_left] at this
    exact this S hS
  · show Disjoint (TK.slotListSet (A l₁ ++ [C l₁])) (TK.slotListSet (A l₂ ++ [C l₂]))
    rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_singleton,
      TK.slotListSet_singleton, hC, hC, ← TK.slotListSet_append, ← TK.slotListSet_append]
    exact h.disj hne

/-- Appending empty slots keeps the grants disjoint. -/
lemma grantsPW_append_empties {g D : Fin k → List CakeSlot} (h : GrantsPW g)
    (hD : ∀ l, ∀ T ∈ D l, T.toSet = ∅) : GrantsPW fun l => g l ++ D l := by
  have hDs : ∀ l, TK.slotListSet (D l) = ∅ := by
    intro l
    ext x
    simp only [mem_sls, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro T hT hx
    rw [hD l T hT] at hx
    exact hx
  refine ⟨fun l => ?_, fun l₁ l₂ hne => ?_⟩
  · refine List.pairwise_append.mpr ⟨h.pw l, ?_, fun S _ T hT => ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
        (fun _ _ => trivial))
      intro S T hS _ _
      rw [hD l S hS]; exact Set.empty_disjoint _
    · rw [hD l T hT]; exact Set.disjoint_empty _
  · show Disjoint (TK.slotListSet (g l₁ ++ D l₁)) (TK.slotListSet (g l₂ ++ D l₂))
    rw [TK.slotListSet_append, TK.slotListSet_append, hDs, hDs, Set.union_empty, Set.union_empty]
    exact h.disj hne

end ExitFrag

section ExitFragMain

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (grantsPW_drop_mid ChildrenOK RecutOK)

variable {n K k : ℕ}

/-- **What the audit of a stopped layout gives the exits**: the child entrance and its record,
the extended invariant of the children, and the recut grants (`ChildrenOK` and `RecutOK` of
`OracleDenseF1Complete`). -/
structure RecutCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (child : EnclosedLevelInput n K k)
    (recut : Fin k → List CakeSlot) : Prop where
  child_valid : child.Valid j₀ V
  child_j : child.j = inp.j + 1
  child_G : child.G = inp.G
  coarse : ∀ a b, inp.reader a = inp.reader b → child.reader a = child.reader b
  steps : ∃ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    LayoutRecord.Valid C_w j₀ V inp child (s :: rest) ∧
    (∀ t ∈ s :: rest, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) ∧
    (∀ t ∈ s :: rest, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G child.reader blk) t.out) ∧
    RecutPost V child.G child.reader blk (listGrants (s :: rest)) recut

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The audit of a stopped layout of a ready hand-off gives `RecutCtx`. -/
theorem recutCtx_of_audit {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V r.v2.st blk a (steps a) recut) :
    RecutCtx C_w j₀ V inp blk (r.v2.st.layout a).child recut := by
  have hst := hr.v2.st_valid
  obtain ⟨s, rest, hsteps, -⟩ := (hch.record a).head
  have hrec' := hch.record a
  have hshr := hch.shrink a
  have hfr := hch.frag a
  have hpost := hok.2.2
  rw [hsteps] at hrec' hshr hfr hpost
  exact ⟨hst.child_valid a, hst.child_j a, (hst.child_frame a).2.2.2, hr.coarse a,
    s, rest, hrec', hshr, hfr, hpost⟩

/-- One empty slot at the title in the last stock position. -/
noncomputable def lastE0 (k : ℕ) (l : Fin k) : List CakeSlot :=
  if (stockOrder k l).val = k - 1 then [e0] else []

lemma sum_lastE0 (k : ℕ) : ∑ l, (lastE0 k l).length ≤ 1 := by
  classical
  have : ∑ l, (lastE0 k l).length =
      ((Finset.univ.filter fun l : Fin k => (stockOrder k l).val = k - 1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold lastE0; split_ifs <;> simp
  rw [this]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter] at ha hb
  exact (stockOrder k).injective (Fin.ext (ha.2.trans hb.2.symm))

/-- **The grants of the calibrated exit satisfy the extended invariant.** In layout `a` of a
ready hand-off, with the pairs of `e` flipped, the layout's pieces, the recut grants, further
pieces `Xe` (at most `794 m + 467` of them) and a payment `pay` that is one family in the stock's
order satisfy `DenseGrantsFrag2` at level `j`, whenever they are disjoint. -/
theorem frag2_exit (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {recut Xe : Fin k → List CakeSlot}
    (hctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout a).child recut)
    (hXe : ∑ l, (Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467)
    (e : Fin r.v2.lay.S.numForeground → Bool) (hk : 1 ≤ k) {pay : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (placedL (flipLay r.v2.lay e) a l ++ (recut l ++ Xe l)) ++ pay l) := by
  classical
  obtain ⟨X, F, hF, hset, hlen⟩ := hpay
  set L' := flipLay r.v2.lay e with hL'
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants F σ ∅ l ++ (Xe l ++ lastE0 k l) with hex
  have hfam : ∀ l, famGrants F σ ∅ l = [F (σ l)] := fun l => by simp [famGrants]
  -- the idealized grants are disjoint
  have hpw1 : GrantsPW fun l => (placedL L' a l ++ (recut l ++ Xe l)) ++ [F (σ l)] :=
    grantsPW_replace hpw fun l => (hset l).symm
  have hpw2 : GrantsPW fun l => ((placedL L' a l ++ (recut l ++ Xe l)) ++ [F (σ l)]) ++ lastE0 k l :=
    grantsPW_append_empties hpw1 fun l T hT => by
      unfold lastE0 at hT
      split_ifs at hT
      · rw [List.mem_singleton.mp hT]; exact e0_toSet
      · simp at hT
  have hpwg' : GrantsPW fun l => placedL L' a l ++ (recut l ++ ex l) := by
    refine hpw2.perm fun l => ?_
    simp only [hex, hfam, List.append_assoc]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero]
    abel
  have hpwPE : GrantsPW fun l => placedL L' a l ++ (famGrants F σ ∅ l ++ (Xe l ++ lastE0 k l)) :=
    grantsPW_drop_mid (A := placedL L' a) (B := recut) (C := ex) (by
      refine hpwg'.perm fun l => ?_
      rfl)
  -- the layout's own pieces
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  have hsg : IsConsecutiveShellPartition hk (atom L'.S (.sp (tI a)))
      fun i => L'.sg a (shellTitle L'.d i) := by
    show IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI a)))
      fun i => r.v2.lay.sg a (shellTitle r.v2.lay.d i)
    rw [hd]; exact (hr.v2.shells a).2 hk
  have hE0 := sum_lastE0 k
  obtain ⟨eo, hPElen, hPEe, hPEruns⟩ := ownPieces_layout (K := K) (j := inp.j) hk
    (layOK_flip hr.v2.lay_ok e) hr.v2.P_k hr.v2.pos_eq (hr.v2.base_raw hk) a hsg hr.v2.depT_len
    hB hc hF ∅ (fun l => Xe l ++ lastE0 k l) hpwPE (by
      rw [hX, hm, Finset.card_empty]
      have : ∑ l, (Xe l ++ lastE0 k l).length = ∑ l, (Xe l).length + ∑ l, (lastE0 k l).length := by
        rw [← Finset.sum_add_distrib]; simp
      rw [this]
      omega)
  obtain ⟨s, rest, hrec, hshr, hfr, hpost⟩ := hctx.steps
  have hmain := denseGrantsFrag2_of_layout hinp hdense hctx.child_valid hctx.child_j hctx.child_G
    hctx.coarse hrec hshr blk hfr hpost (placedL L' a) ex hpwg' eo hPElen hPEe hPEruns
  refine frag2_of_equiv hmain (fun l => ?_) (fun l => ?_)
  · have h0 : TK.slotListSet (lastE0 k l) = ∅ := by
      unfold lastE0; split_ifs
      · rw [TK.slotListSet_singleton, e0_toSet]
      · rw [TK.slotListSet_nil]
    simp only [hex, hfam, TK.slotListSet_append, TK.slotListSet_singleton, h0, Set.union_empty,
      hset]
    ac_rfl
  · have h1 := hlen l
    simp only [hex, hfam, List.length_append, List.length_singleton]
    have h2 : (lastE0 k l).length = if (σ l).val = k - 1 then 1 else 0 := by
      unfold lastE0; split_ifs <;> simp
    omega

end ExitFragMain

/-! ## Part 9: The calibrated exit with direct swaps, paid in the stock's order

At a small held tail whose anchor is restored, Section F.5 hands the stopped layout `dst` to the
exit with an account on the reserve `C_0` (`CalExitIn`). Its grants are the layout's pieces, the
recut grants of the children, and further pieces `Xe` at the depot. The candidates are the
orientations of the pairs, and flipping a pair swaps its two arms between their sites
(`OracleDensePrelimV2.directSwap`). The model table of an orientation adds the arm differences
that every row read in the preliminary stage (`calMdl`). We pay the selected candidate from `C_0`
in the stock's order (`runPlacementOrd`).

`runCalibratedExit_spec` proves that every verified outcome has the guarantee of the audit, within
`(5/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`, and that the exit pays whenever
the placement pays. The grants of every outcome satisfy the extended invariant by `frag2_exit`,
and so do the holdings of every candidate, which bounds the readings
(`sum_titleReaders_le_of_frag2`). -/

section CalExit

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants)

variable {n K k : ℕ}

/-- **The data of the calibrated exit**: the stopped layout, its recut grants, the further pieces
at the depot, the account on `C_0`, and the loss threshold. -/
structure CalExitIn (n K k : ℕ) where
  dst : Fin 2
  recut : Fin k → List CakeSlot
  Xe : Fin k → List CakeSlot
  acct : EnclosedAccount k
  thr : ℝ

/-- The fixed pieces of title `t`: the layout's pieces without the arms, the recut grants and the
further pieces. -/
noncomputable def calBase (r : FinePrelimReady n K k) (X : CalExitIn n K k) (t : Fin k) :
    List CakeSlot :=
  placedNoArms r.v2.lay X.dst t ++ (X.recut t ++ X.Xe t)

/-- The change of row `a`'s value of title `t` when pair `s` is flipped, from the arm readings of
the preliminary stage: the arm `P_s` moves from `site s 0` to `site s 1`, and `Q_s` back. -/
noncomputable def armShift (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground)
    (a t : Fin k) : ℝ :=
  (if r.v2.lay.site s 1 = t then (r.v2.fgRead a s).1 - (r.v2.fgRead a s).2 else 0) +
    (if r.v2.lay.site s 0 = t then (r.v2.fgRead a s).2 - (r.v2.fgRead a s).1 else 0)

/-- **The model table of an orientation**: on the edges of the graph, the saved table plus the
arm differences of the flipped pairs. -/
noncomputable def calMdl (G : BipOpenGraph (Fin k) (Fin k)) (r : FinePrelimReady n K k) :
    (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) →
      (Fin r.v2.lay.S.numForeground → Bool) → Fin k → Fin k → ℝ :=
  fun T₀ _ _ e a t => if (a, t) ∈ G.edges then T₀ a t + ∑ s, if e s then armShift r s a t else 0
    else 0

/-- **The placement of the calibrated exit.** -/
noncomputable def calPlacement (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : CalExitIn n K k) (hk : 0 < k) :
    Placement k 0 (Fin r.v2.lay.S.numForeground × Fin 2) (Fin r.v2.lay.S.numForeground → Bool) :=
  directSwap hk X.acct r.v2.lay.S.C0 [] (calBase r X) (fun s b => atom r.v2.lay.S (.arm s b))
    r.v2.lay.site (fun _ => X.thr) (calMdl inp.G r)

open Classical in
/-- **The calibrated exit** (Appendix E and Section F.5): choose an orientation whose model
predicts progress, install it, and pay a certified plan from `C_0` in the stock's order. -/
noncomputable def runCalibratedExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : CalExitIn n K k) : RWTree n (PlOutcome k) :=
  if hk : 0 < k then runPlacementOrd inp (calPlacement inp r X hk) (stockOrder k).symm
  else .pure .declined

/-- **What the exit needs.** The audit's facts on the stopped layout `dst`, at most `794 m + 467`
further pieces, a valid account on `C_0` (with at most `33` slots) whose grants are the layout's
pieces, the recut grants and the further pieces, and the decomposition of the working slot outside
`C_0` into the fixed pieces and the arms. -/
structure CalExitIn.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (X : CalExitIn n K k) : Prop where
  ctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout X.dst).child X.recut
  Xe_le : ∑ l, (X.Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467
  acct_valid : X.acct.Valid V inp
  acct_pos : ∀ a, 0 < X.acct.effVal V inp a
  acct_E : TK.wslotSet X.acct.E = r.v2.lay.S.C0.toSet
  acct_E_len : X.acct.E.length ≤ 33
  acct_grants : X.acct.grants = fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l)
  pieces : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
    fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)]

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma flipLay_false {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) :
    flipLay L (fun _ => false) = L := by
  cases L
  simp [flipLay]

/-- The empty family in the stock's order. -/
lemma payFam_nil (hk : 1 ≤ k) : PayFam hk (stockOrder k) fun _ => [] :=
  ⟨e0, fun _ => e0, consec_e0 hk, fun l => by rw [TK.slotListSet_nil, e0_toSet], fun l => by simp⟩

/-- **The holdings of every candidate, with a payment in the stock's order, satisfy the extended
invariant.** -/
theorem frag2_calHold (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) (hk : 0 < k) (e : Fin r.v2.lay.S.numForeground → Bool)
    {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (calPlacement inp r X hk).hold e l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => (calPlacement inp r X hk).hold e l ++ pay l := by
  have hperm : ∀ l, ((calPlacement inp r X hk).hold e l ++ pay l).Perm
      ((placedL (flipLay r.v2.lay e) X.dst l ++ (X.recut l ++ X.Xe l)) ++ pay l) :=
    fun l => (hold_perm r.v2.lay X.dst (fun t => X.recut t ++ X.Xe t) e l).append_right _
  have hpw' := hpw.perm hperm
  have hmain := frag2_exit hinp hdense hB hc hr X.dst hX.ctx hX.Xe_le e hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

/-- **The saved grants satisfy the extended invariant.** -/
theorem frag2_calSaved (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) (hk : 1 ≤ k) (hpw : GrantsPW X.acct.grants) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk X.acct.grants := by
  have e1 : X.acct.grants = fun l =>
      (placedL (flipLay r.v2.lay fun _ => false) X.dst l ++ (X.recut l ++ X.Xe l)) ++ [] := by
    rw [hX.acct_grants, flipLay_false]; simp
  rw [e1] at hpw ⊢
  exact frag2_exit hinp hdense hB hc hr X.dst hX.ctx hX.Xe_le _ hk (payFam_nil hk) hpw

end CalExit

section CalExitSpec

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The placement of the exit is valid. -/
theorem calPlacement_valid {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) (hk : 0 < k) : (calPlacement inp r X hk).Valid V inp := by
  have hset : TK.slotListSet [r.v2.lay.S.C0] = r.v2.lay.S.C0.toSet := TK.slotListSet_singleton _
  refine directSwap_valid hX.acct_valid hX.acct_pos (List.pairwise_singleton _ _) ?_ ?_ ?_
  · rw [hset, hX.acct_E]
  · rw [hset]; exact C0_sub_W hr.v2
  · rw [hset]; exact hX.pieces

lemma grantsPW_append_nil {g : Fin k → List CakeSlot} (h : GrantsPW g) :
    GrantsPW fun l => g l ++ [] := by simpa using h

/-- **The holdings of every candidate are cheap to read**: at most `21002 A_{j-1}` readings. -/
theorem readCost_calHold_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) (hk : 0 < k) (e : Fin r.v2.lay.S.numForeground → Bool) :
    (readCost inp ((calPlacement inp r X hk).hold e) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := calPlacement_valid hr hX hk
  have hpw : GrantsPW fun l => (calPlacement inp r X hk).hold e l ++ [] :=
    grantsPW_append_nil (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover e)))
  have hfrag := frag2_calHold hinp hdense hB hc hr hX hk e (payFam_nil hk) hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp ((calPlacement inp r X hk).hold e) =
      ∑ l, ((calPlacement inp r X hk).hold e l ++ []).length * (titleReaders inp l).card := by
    unfold readCost titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the exit** fit `(5/64)` of the level budget for `C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_cal_le (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) (hk : 0 < k) :
    (costNarrow inp (calPlacement inp r X hk) : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := calPlacement inp r X hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_calHold_le hinp hdense hB hc hr hX hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r.v2.lay.S.numForeground → Bool))
    Finset.univ_nonempty fun c => readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact readCost_calHold_le hinp hdense hB hc hr hX hk c
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (0 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The calibrated exit.** Every verified outcome has the guarantee of the audit: it is verified,
its grants satisfy the extended invariant at level `j`, and its account holds at most
`divSlotCap K j` slots. The exit asks at most `(5/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_fine_prelim`, and it returns a verified outcome whenever the placement pays. -/
theorem runCalibratedExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid C_w j₀ V inp blk r) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (calPlacement inp r X hk).Pays V inp hM → ∃ out, o = .done out)
      (runCalibratedExit inp r X) := by
  classical
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runCalibratedExit
  rw [dite_eq_left hk]
  have hP := calPlacement_valid hr hX hk
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_cal_le hCw hinp hdense hB hc hr hX hk)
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
          exact frag2_calHold hinp hdense hB hc hr hX hk c hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_calHold hinp hdense hB hc hr hX hk c hpay hpwg
          · rw [hg] at hpwg ⊢
            exact frag2_calSaved hinp hdense hB hc hr hX hk hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * X.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hX.acct_E_len; show 3 * X.acct.E.length ≤ 100; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hk' hM hpay
    exact hpays hM hpay

end CalExitSpec

/-! ## Part 10: When the calibrated exit pays

We reduce `Placement.Pays` for the calibrated exit to its combinatorial content.

* The pool is `C_0` alone, so the reference row holds all of it in the run (`run_frac`).
* The model of an orientation is exact: the arm readings of the preliminary stage give each row's
  value of every arm, and flipping a pair moves exactly its two arms (`calModel_eq`).

So the exit pays as soon as some orientation's actual table predicts progress and every such
table has a certified plan (`calPays_of`). These are the statements of Lemmas C.1 and C.2 at the
exit's pool units, which we leave to the regimes of Appendix E.

Two further facts complete the picture. In the fine regime whose calibration failed, some row's
demand exceeds its reserve (`calFailed_aux_gt`), so an exit that assumes every demand below a
fraction of the reserve has contradictory hypotheses. And the restorations of Appendix G.3 on the
recut grants of a ready hand-off satisfy the extended invariant with the settlement cut in the
stock's order (`frag2_restore_ready`), which is what `OracleDenseF1Complete` asks of `OwnShape`. -/

section CalPays

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow PwDisj)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- Row `a`'s value of the holdings of orientation `e` at title `t`: the fixed pieces and the arms
that `e` places there. -/
lemma mval_calHold {r : FinePrelimReady n K k} {X : CalExitIn n K k} (hk : 0 < k)
    (e : Fin r.v2.lay.S.numForeground → Bool) (t : Fin k)
    (hpw : PwDisj ((calPlacement inp r X hk).hold e t)) (a : Fin k) :
    inp.mval V a (TK.slotListSet ((calPlacement inp r X hk).hold e t)) =
      inp.mval V a (TK.slotListSet (calBase r X t)) +
        ∑ s, ∑ b : Fin 2, if swapOwn r.v2.lay e (s, b) = t then
          inp.mval V a (atom r.v2.lay.S (.arm s b)).toSet else 0 := by
  classical
  have hdef : (calPlacement inp r X hk).hold e t = calBase r X t ++
      (Finset.univ.filter fun x => swapOwn r.v2.lay e x = t).toList.flatMap
        fun x => [atom r.v2.lay.S (.arm x.1 x.2)] := rfl
  rw [hdef] at hpw ⊢
  have hpwB : PwDisj (calBase r X t) := (List.pairwise_append.mp hpw).1
  unfold EnclosedLevelInput.mval
  rw [TK.val_slotListSet_eq_sum _ _ hpw, TK.val_slotListSet_eq_sum _ _ hpwB, List.map_append,
    List.sum_append, flatMap_singleton_eq, List.map_map]
  congr 1
  rw [Finset.sum_map_toList, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

/-- The arm values of the preliminary stage. -/
lemma mval_arm {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) (a : Fin k) :
    inp.mval V a (atom r.v2.lay.S (.arm s 0)).toSet = (r.v2.fgRead a s).1 ∧
      inp.mval V a (atom r.v2.lay.S (.arm s 1)).toSet = (r.v2.fgRead a s).2 := by
  rw [hr.v2.fgRead_eq]
  exact ⟨rfl, rfl⟩

/-- **The model of an orientation is its actual table.** -/
theorem calModel_eq {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (e : Fin r.v2.lay.S.numForeground → Bool) :
    (calPlacement inp r X hk).model V inp e = gTable V inp ((calPlacement inp r X hk).hold e) := by
  classical
  funext a t
  have hpw : ∀ c t, PwDisj ((calPlacement inp r X hk).hold c t) :=
    fun c t => (hP.cover c).grants_pw t
  show calMdl inp.G r (gTable V inp ((calPlacement inp r X hk).hold fun _ => false))
    ((calPlacement inp r X hk).bankTrue V inp) ((calPlacement inp r X hk).pvTrue V inp) e a t = _
  unfold calMdl gTable
  by_cases hat : (a, t) ∈ inp.G.edges
  · rw [ite_eq_left hat, ite_eq_left hat, ite_eq_left hat]
    unfold EnclosedLevelInput.score
    rw [mval_calHold hk _ t (hpw _ t) a, mval_calHold hk _ t (hpw _ t) a]
    rw [add_assoc, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨h0, h1⟩ := mval_arm hr s a
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    unfold swapOwn armShift
    cases he : e s
    · simp
    · have r0 : (Fin.rev 0 : Fin 2) = 1 := rfl
      have r1 : (Fin.rev 1 : Fin 2) = 0 := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, r0, r1, h0, h1]
      split_ifs <;> ring
  · rw [ite_eq_right hat, ite_eq_right hat]

/-- **When the calibrated exit pays.** If some orientation's actual table predicts progress, and
every such table has a plan certified at the pool values, the placement pays. -/
theorem calPays_of {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hk : 0 < k) (hP : (calPlacement inp r X hk).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hsel : ∃ e, ModelOK inp hM (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr)
    (hplan : ∀ e, ModelOK inp hM (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr →
      ∃ pl : LPlan k, LCert inp ((calPlacement inp r X hk).bankTrue V inp) pl ∧
        pl.sc = gTable V inp ((calPlacement inp r X hk).hold e)) :
    (calPlacement inp r X hk).Pays V inp hM := by
  have hk1 : 1 ≤ k := hk
  refine ⟨?_, ?_, fun e he => ?_⟩
  · show ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [r.v2.lay.S.C0]) ≤
      inp.mval V inp.r_ref r.v2.lay.S.C0.toSet
    rw [TK.slotListSet_singleton]
    have h0 : 0 ≤ inp.mval V inp.r_ref r.v2.lay.S.C0.toSet := (V _).val_nonneg _
    have h1 := OracleDenseAuditF5.ypow_le_one hk1 40
    nlinarith
  · obtain ⟨e, he⟩ := hsel
    exact ⟨e, by rw [calModel_eq hr hk hP]; exact he⟩
  · rw [calModel_eq hr hk hP] at he
    exact hplan e he

/-- **A failed calibration leaves a demand above its reserve.** In fine stock whose calibration
failed, some row's demand `|σ_w(Z) - c_w|` exceeds its reserve `c_w`. -/
theorem calFailed_aux_gt {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hfail : res.passed = false) : ∃ w, r.v2.lay.S.bVal w < r.v2.aux_p w := by
  have hcal := hr.v2.cal_fine hfine
  have hmem : res ∈ (r.v2.zHost, r.v2.cal).2 := by show res ∈ r.v2.cal; rw [hres]; rfl
  obtain ⟨-, hzv, -, -, -, -, hw⟩ := hcal.2.2 res hmem
  obtain ⟨w, -, hlt⟩ := hw hfail
  refine ⟨w, ?_⟩
  have haux : r.v2.aux_p w = |res.zVal w - r.v2.lay.S.bVal w| := by
    unfold PrelimV2Ready.aux_p
    rw [hres]
    simp [hfail]
  have hb0 : 0 ≤ r.v2.lay.S.bVal w := by
    rw [hr.v2.stock_valid.hbVal w]; exact EntranceBank.normVal_nonneg _ _ _ _
  rw [haux, hzv w]
  have : r.v2.lay.S.bVal w <
      (c2Bank inp r.v2.full.sv).normVal V w res.Z.toSet - r.v2.lay.S.bVal w := by linarith
  exact this.trans_le (le_abs_self _)

/-- **An exit that assumes every demand below its reserve cannot be reached** in fine stock whose
calibration failed. -/
theorem calFailed_not_small {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hfail : res.passed = false) : ¬ ∀ i, r.v2.aux_p i ≤ r.v2.lay.S.bVal i := by
  intro h
  obtain ⟨w, hw⟩ := calFailed_aux_gt hr hfine hres hfail
  exact absurd (h w) (not_le.mpr hw)

end CalPays

section RestoreBridge

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseF1Complete (ExShape)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The restorations of a ready hand-off satisfy the extended invariant** (the replacement of
`OracleDenseF1Complete.OwnShape`). The pieces of layout `a`, its recut grants, and settlement
pieces cut in the stock's order (`ExShape` at `stockOrder k`) satisfy `DenseGrantsFrag2` at
level `j`. -/
theorem frag2_restore_ready (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout a).child recut)
    (hk : 1 ≤ k) {ex : Fin k → List CakeSlot} (hex : ExShape hk (stockOrder k) ex)
    (hpw : GrantsPW fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      fun l => (r.v2.st.layout a).placed l ++ (recut l ++ ex l) := by
  obtain ⟨fam, extra, hfe, hfam, hextra⟩ := hex
  have hpay : PayFam hk (stockOrder k) fam := by
    rcases hfam with h0 | ⟨Cs, sub, hsub, hf⟩
    · have e : fam = fun _ => [] := funext h0
      rw [e]; exact payFam_nil hk
    · exact ⟨Cs, sub, hsub, fun l => by rw [hf l, TK.slotListSet_singleton],
        fun l => by rw [hf l]; simp⟩
  have hplaced : (r.v2.st.layout a).placed = placedL (flipLay r.v2.lay fun _ => false) a := by
    rw [flipLay_false]; exact funext (hr.v2.placed_eq a)
  have hperm : ∀ l, ((r.v2.st.layout a).placed l ++ (recut l ++ ex l)).Perm
      ((placedL (flipLay r.v2.lay fun _ => false) a l ++ (recut l ++ extra l)) ++ fam l) := by
    intro l
    rw [hplaced, hfe l, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have hpw' := hpw.perm hperm
  have hXe : ∑ l, (extra l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467 := by omega
  have hmain := frag2_exit hinp hdense hB hc hr a hctx hXe _ hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

end RestoreBridge

/-! ## Part 11: The decomposition of the exit's working slot

The exit needs the working slot outside `C_0` split into the fixed pieces and the arms
(`OracleLastStep2.PiecesValid`). This follows from the account: its grants cover the working slot
outside its held chart `C_0`, and each title's grants are its fixed pieces and the arms at its
title (`calPieces_of_acct`). So `CalExitIn.Valid'` drops this hypothesis. -/

section CalPieces

open OracleDenseC2Prelim

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- A symmetric pairwise relation holds between any two different members. -/
lemma pw_forall {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  induction h with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hx _ hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hR _ _ (hx _ ha')
      · exact ih ha' hb'

/-- **The exit's working slot splits into the fixed pieces and the arms.** -/
theorem calPieces_of_acct {r : FinePrelimReady n K k} {X : CalExitIn n K k}
    (hcov : SlotCover inp.W_slot X.acct.grants (X.acct.E.map TK.WeightedSlot.slot))
    (hE : TK.wslotSet X.acct.E = r.v2.lay.S.C0.toSet)
    (hg : X.acct.grants = fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l)) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ r.v2.lay.S.C0.toSet) (calBase r X)
      fun x : Fin r.v2.lay.S.numForeground × Fin 2 => [atom r.v2.lay.S (.arm x.1 x.2)] := by
  classical
  set L := r.v2.lay
  set am : Fin k → List CakeSlot := fun t => (armsAt L t).map (atom L.S) with ham
  have hperm : ∀ t, (X.acct.grants t).Perm (calBase r X t ++ am t) := by
    intro t
    rw [hg]
    have h := placedL_perm L X.dst t
    refine ((h.append_right (X.recut t ++ X.Xe t)).trans ?_)
    unfold calBase
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have hpw : ∀ t, (calBase r X t ++ am t).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    fun t => (hperm t).pairwise (hcov.grants_pw t) (fun h => h.symm)
  have hset : ∀ t, TK.slotListSet (X.acct.grants t) =
      TK.slotListSet (calBase r X t) ∪ TK.slotListSet (am t) := by
    intro t
    rw [OracleDenseAuditG3.slotListSet_perm (hperm t), TK.slotListSet_append]
  have hsubB : ∀ t, TK.slotListSet (calBase r X t) ⊆ TK.slotListSet (X.acct.grants t) :=
    fun t => by rw [hset t]; exact Set.subset_union_left
  have hsubA : ∀ t, TK.slotListSet (am t) ⊆ TK.slotListSet (X.acct.grants t) :=
    fun t => by rw [hset t]; exact Set.subset_union_right
  -- an arm sits in the arm list of its site
  have harm : ∀ x : Fin L.S.numForeground × Fin 2,
      (atom L.S (.arm x.1 x.2)).toSet ⊆ TK.slotListSet (am (L.site x.1 x.2)) := by
    intro x z hz
    exact mem_sls.mpr ⟨atom L.S (.arm x.1 x.2),
      List.mem_map.mpr ⟨.arm x.1 x.2, mem_armsAt.mpr ⟨x.1, x.2, rfl, rfl⟩, rfl⟩, hz⟩
  refine ⟨fun t => (List.pairwise_append.mp (hpw t)).1, fun t₁ t₂ hne => ?_,
    fun x => List.pairwise_singleton _ _, fun x₁ x₂ hne => ?_, fun t x => ?_, ?_⟩
  · exact (hcov.grants_disj hne).mono (hsubB t₁) (hsubB t₂)
  · show Disjoint (TK.slotListSet [atom L.S (.arm x₁.1 x₁.2)])
      (TK.slotListSet [atom L.S (.arm x₂.1 x₂.2)])
    rw [TK.slotListSet_singleton, TK.slotListSet_singleton]
    by_cases hs : L.site x₁.1 x₁.2 = L.site x₂.1 x₂.2
    · set t := L.site x₁.1 x₁.2
      have h1 : ((armsAt L t).map (atom L.S)).Pairwise fun S T : CakeSlot =>
          Disjoint S.toSet T.toSet := (List.pairwise_append.mp (hpw t)).2.1
      have hpa : (armsAt L t).Pairwise fun y y' => Disjoint (atom L.S y).toSet (atom L.S y').toSet :=
        (List.pairwise_map (f := atom L.S) (R := fun S T : CakeSlot => Disjoint S.toSet T.toSet)).mp h1
      refine pw_forall (fun _ _ h => h.symm) hpa (mem_armsAt.mpr ⟨x₁.1, x₁.2, rfl, rfl⟩)
        (mem_armsAt.mpr ⟨x₂.1, x₂.2, rfl, hs.symm⟩) ?_
      intro h
      injection h with h1 h2
      exact hne (Prod.ext h1 h2)
    · exact (hcov.grants_disj hs).mono ((harm x₁).trans (hsubA _)) ((harm x₂).trans (hsubA _))
  · rw [TK.slotListSet_singleton]
    by_cases hs : t = L.site x.1 x.2
    · have hcross := (List.pairwise_append.mp (hpw t)).2.2
      refine Set.disjoint_of_subset_right (hs ▸ harm x) ?_
      exact disj_lists fun T₁ hT₁ T₂ hT₂ => hcross T₁ hT₁ T₂ hT₂
    · exact (hcov.grants_disj hs).mono (hsubB t) ((harm x).trans (hsubA _))
  · -- the cover
    have hrest : TK.slotListSet (X.acct.E.map TK.WeightedSlot.slot) = L.S.C0.toSet := hE
    have hU : (⋃ t, TK.slotListSet (X.acct.grants t)) = inp.W_slot.toSet \ L.S.C0.toSet := by
      have hc := hcov.cover
      rw [hrest] at hc
      have hd : Disjoint (⋃ t, TK.slotListSet (X.acct.grants t)) L.S.C0.toSet := by
        rw [Set.disjoint_iUnion_left]
        intro t
        have := hcov.grants_rest_disj t
        rwa [hrest] at this
      rw [← hc, Set.union_sdiff_right, hd.sdiff_eq_left]
    rw [← hU]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, hset]
    constructor
    · rintro (⟨t, hz⟩ | ⟨x, hz⟩)
      · exact ⟨t, Or.inl hz⟩
      · rw [TK.slotListSet_singleton] at hz
        exact ⟨_, Or.inr (harm x hz)⟩
    · rintro ⟨t, hz | hz⟩
      · exact Or.inl ⟨t, hz⟩
      · obtain ⟨T, hT, hzT⟩ := mem_sls.mp hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hT
        obtain ⟨s, b, rfl, -⟩ := mem_armsAt.mp hy
        exact Or.inr ⟨(s, b), by rw [TK.slotListSet_singleton]; exact hzT⟩

end CalPieces

section CalExitValid'

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **What the exit needs**, without the decomposition of the working slot, which follows from the
account (`calPieces_of_acct`). -/
structure CalExitIn.Valid' (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (X : CalExitIn n K k) : Prop where
  ctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout X.dst).child X.recut
  Xe_le : ∑ l, (X.Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467
  acct_valid : X.acct.Valid V inp
  acct_pos : ∀ a, 0 < X.acct.effVal V inp a
  acct_E : TK.wslotSet X.acct.E = r.v2.lay.S.C0.toSet
  acct_E_len : X.acct.E.length ≤ 33
  acct_grants : X.acct.grants = fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l)

theorem CalExitIn.Valid'.toValid {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} {X : CalExitIn n K k} (h : X.Valid' C_w j₀ V inp blk r) :
    X.Valid C_w j₀ V inp blk r :=
  ⟨h.ctx, h.Xe_le, h.acct_valid, h.acct_pos, h.acct_E, h.acct_E_len, h.acct_grants,
    calPieces_of_acct h.acct_valid.cover h.acct_E h.acct_grants⟩

/-- **The calibrated exit**, from the account alone: `runCalibratedExit_spec` under
`CalExitIn.Valid'`. -/
theorem runCalibratedExit_spec' (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {X : CalExitIn n K k}
    (hX : X.Valid' C_w j₀ V inp blk r) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (calPlacement inp r X hk).Pays V inp hM → ∃ out, o = .done out)
      (runCalibratedExit inp r X) :=
  runCalibratedExit_spec hCw hinp hdense hB hc hr hX.toValid

/-- **The calibration demands fit the anchor**, in the call's measures: as `bErr_strict`,
`K_tax |σ_i(Z) - c_i| ≤ F σ_i(W) / (200 k)` at `K_tax = N^{1245}`. -/
theorem FinePrelimReady.Valid.aux_fit_mval {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (i : Fin k) :
    OracleDenseF1Transfer.KtaxF k * (r.v2.aux_p i * inp.mval V i inp.W_slot.toSet) ≤
      OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have h := hr.aux_fit i
  have hW : 0 ≤ inp.mval V i inp.W_slot.toSet := (V _).val_nonneg _
  have e1 : OracleDenseF1Transfer.KtaxF k * (r.v2.aux_p i * inp.mval V i inp.W_slot.toSet) =
      (OracleDenseF1Transfer.KtaxF k * r.v2.aux_p i) * inp.mval V i inp.W_slot.toSet := by ring
  have e2 : OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) =
      (OracleDenseAuditF5.Fm k / (200 * k)) * inp.mval V i inp.W_slot.toSet := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h hW

end CalExitValid'

end LeanCubic.UpperBound.OracleDenseFinePrelim
