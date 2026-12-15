import LeanCubic.UpperBound.OracleDenseF1Transfer
import LeanCubic.UpperBound.OracleDenseBlockPrelim

/-!
# The audit of a stopped pair on recut grants

A dense level-`j` call has run both layouts until they stopped (Section F.1), and we want to return
an outcome whose grants the level above can afford to read. `OracleDenseF1Transfer` audits a stopped
pair on the record's own grants, and it reads at most a constant number `P` of child grants per
title. After the pooled recut of Appendix H.1, that number is no longer constant, but the extended
fragmentation invariant of `OracleDenseBlockPrelim` (`DenseGrantsFrag2`) bounds the total reading
cost by `O(A_{j-1})`. This module audits the pair directly on the recut grants. Every outcome it
returns is verified, its grants satisfy `DenseGrantsFrag2` at level `j`, and an account holds at most
`divSlotCap K j` slots, so that the level above meets the same hypotheses.

## What the module proves

1. *The ordered reserve settlement* (Part 1). The settlement of Appendix G.3 cuts the reserve into
   `k` consecutive pieces, whatever the reference buyer answers (`leaves_cutConsecutiveSubslots`).
   We hand them out in an order `pos` in which the joint blocks are intervals (`settleCOrd`,
   `settleReserveOnHeldOrd`). The guarantee is that of `OracleDenseG3Restore`
   (`settleReserveOnHeldOrd_sem`), and every outcome holds the restored grants, one family cut in
   the order `pos` and at most two further pieces, with at most `3 (|E| + 1)` held slots
   (`leaves_settleReserveOnHeldOrd`).
2. *Restoring without a constant `P`* (Part 2). We count the readings of a restoration title by
   title, `∑_l |fresh l| · |titleReaders l|` (`readRestore_spec_sum`, `restoreAndSettleOrd_spec`).
3. *Restoring a stopped layout on its recut grants* (Part 3). We keep the last child's tail, its
   unspent account, or the tiny tail carved around its discrepancy (`keptProp`, `settleRecut`). The
   recut grants cover the child's slot with the same held pieces as the record's grants
   (`recut_cover`, `recut_restoreHyp`), so every outcome is verified (`settleRecut_spec`).
4. *The extended invariant* (Part 4). If the layout's own pieces are cut in block order
   (`OwnShape`, in the form of `BlockShape`) and the order `pos` keeps the blocks intervals, the
   grants of every restored outcome satisfy `DenseGrantsFrag2` at level `j`
   (`grantsFrag2_of_shape`, `outFrag2_of_shape`).
5. *The audit* (Part 5). `runDenseF1Core` lifts a discrepancy that ends either layout, recuts both
   layouts, and restores the layout `first`, then the other one. Every outcome has `AuditPost`
   (verified, `DenseOutFrag2` at level `j`, at most `divSlotCap K j` held slots), within
   `45000 A_{j-1}` queries (`runDenseF1Core_spec`). If neither restoration keeps its outcome, the
   recut grants of both layouts go to `PrelimHandOff.handoff`, i.e., Section F.5 and the exits of
   the preliminary stage. The hand-off may then use what the stages learned: a layout that ends in
   a discrepancy ends in a tiny tail (`NoLift`), and each kept outcome fails the bank bound or the
   checks in the call's measures (`KeepFails`). `runDenseF1Complete_spec` assembles the audit within
   `(30/64) levelWorkBudget C_w K j` for `C_w ≥ C_w_f1c = 200000`.
6. *Coverage* (Part 6). In the regime of a significant tail, the restoration on recut grants keeps
   a continuation (`settleRecut_isSome_cont`) and a tiny tail (`settleRecut_isSome_tail`, through
   `keepOK_tail_cg`, which is `keepOK_tail` for any grants with the children's values), and then
   the stages never hand off (`runDenseF1Core_isLeft`).
7. *Keeping a child's account* (Part 7). The child's account bounds its comparisons with refunds
   and guards what it pruned, in the child's readers. Row by row, its matched title is worth at
   least minus the held chart, and every comparison of the call's graph outside the account's graph
   trails a title of the account's graph by `(γ - u)` times the held chart (`acct_model`). The
   child guards the comparisons of its own entrance, and an earlier continuation guards the rest
   (`last_chain`). Lemma F.1 moves the scores, the refund integrals and the effective value to the
   call's measures with the discrepancies of the pieces and of the held slots (`wsum_transfer`). A
   guard whose title has a clipped debit is replaced by the matched title, which then leads by at
   least as much (`clipped_guard`). So in the regime of a significant account (`AcctRegime`) the
   account meets `KeepOK` (`keepOK_div_cg`), and the restoration keeps it
   (`settleRecut_isSome_div`).
8. *The budget of a probe on recut grants* (Part 8). Whatever rival each row chooses, the grants of
   the rivals have `O(A_{j-1})` pieces under the extended invariant (`sum_rival_length_le`): a
   private title has at most `17` ordinary pieces, and a public title is the rival of at most as
   many rows as its weight. So reading every row's comparison of its matched title with its rival,
   in its reader and its child reader, asks at most `85000 A_{j-1}` queries
   (`readProbe_spec_sum`, `probe_cost_le`).

## What the module does not discharge

The prompt asked to close every remaining hypothesis of `OracleDenseF1Transfer`. For the stages
that this module runs, the restoration reads the recut grants without a constant `P`, its outcomes
satisfy `DenseOutFrag2`, its accounts hold at most `divSlotCap K j` slots, and the cheap stages
need no hypothesis `hcheap` (the lifts cost `6k`, the recuts `30 A_{j-1}`). Coverage includes
child accounts with refunds (Part 7), and the probe's budget is bounded (Part 8). The following
remain open, and enter as hypotheses.

* *Section F.5 on recut grants.* The probe, the anchor, the C.4 shifts, the payments of Lemma D.1
  and Proposition 3.3.4, and the exits of the preliminary stage are the callback
  `PrelimHandOff.handoff`, with the guarantee `HandOffSpec`. The F.5 stage of
  `OracleDenseAuditF5` works on an `F5Data` that no module builds from the recut grants, and its
  outcomes carry no bound on their pieces, so `DenseOutFrag2` cannot be derived for them without
  the shape of every F.5 outcome.
* *The block order of the preliminary stage* (`PrelimHandOff.Valid.own`, `OwnShape`). As
  `OracleDenseBlockPrelim` explains, the stage of `OracleDenseC2Prelim` cuts its bases, shells and
  home backups in three unrelated orders, so it does not meet `OwnShape`.
* *The kind of a child's account.* Part 7 transfers the bounds of a child's account, but its kind
  is chosen again on the call's readings, and `AcctRegime.kind` asks that it exists. For a graph
  division this follows from positive effective values (`chooseKind_graph_isSome`). A measured or
  null kind does not survive the transfer in general: `EnclosedDivKind.Valid` asks for a gap of
  exactly `N^{-c_gap}` at every level, with no margin for the discrepancies, and a row that is null
  in its child reader need not be null in its own.
* *Child completions.* A child's completion keeps nothing on the working slot, so the restoration
  returns nothing and the hand-off takes it.
* *The regimes.* The coverage theorems of Parts 6 and 7 hold in the regimes of a significant tail
  or account, for every recut that meets `RecutOK`. Which regime holds, and the bank bound, are
  decided by Section F.5.
* *Turning the probe into a discrepancy.* Part 8 bounds the cost of probing one comparison per
  row, for any choice of rivals. Choosing each row's worst comparison, and turning a large
  transfer error into a discrepancy through
  `ChartsAndIntervals.lemma_F1_transfer_signed_comparison` (on the chart of the child's slot), is
  part of Section F.5 and is not done here.
-/

namespace LeanCubic.UpperBound.OracleDenseF1Complete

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


/-! ## Part 1: The shape of an ordered reserve settlement

The settlement of Appendix G.3 cuts the reserve `C` into `k` consecutive pieces and hands them to
the titles. We want these pieces to add only one run per joint block, so we hand them out in an
order `pos` in which the blocks are intervals. The cut itself does not care about the replies:
whatever the reference buyer answers, its pieces follow each other from the left end of `C` to its
right end (`leaves_cutConsecutiveSubslots`). So every run of the settlement hands title `l` the
piece at position `pos l` of a consecutive partition of `C` (`leaves_settleSingleReserveSlot`). -/

section CutShape

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n : ℕ}

/-- **Every run of the consecutive cut** returns a consecutive partition of the slot. -/
theorem leaves_cutConsecutiveSubslots (r : Fin n) :
    ∀ (m : ℕ) (hm : 1 ≤ m) (S : CakeSlot) (q : Fin m → ℝ),
      Leaves (fun out => IsConsecutiveShellPartition hm S out)
        (TK.cutConsecutiveSubslots r m hm S q)
  | 0, hm, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, hm, S, q => by
      dsimp only [TK.cutConsecutiveSubslots]
      exact .pure ⟨rfl, fun a ha => absurd ha (by omega), rfl⟩
  | m + 2, hm, S, q => by
      dsimp only [TK.cutConsecutiveSubslots]
      refine (OracleDenseNarrowPay.Leaves.triv _).bind fun y _ => ?_
      refine (leaves_cutConsecutiveSubslots r (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        (S.suffixAt y) (fun j => q j.succ)).map fun rest hrest => ?_
      refine {
        hFirstLeft := rfl
        hAdj := fun a ha => by
          cases a with
          | zero =>
              change (S.prefixAt y).rightEnd = (rest ⟨0, Nat.succ_pos m⟩).leftEnd
              rw [hrest.hFirstLeft]
              rfl
          | succ a' =>
              have ha' : a' + 1 < m + 1 := Nat.lt_of_succ_lt_succ ha
              exact hrest.hAdj a' ha'
        hLastRight := by
          have hlast : (⟨(m + 2) - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin (m + 2)) =
              (⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_le_succ (Nat.zero_le m)) Nat.zero_lt_one⟩ :
                Fin (m + 1)).succ := by
            ext; dsimp
          change (Fin.cases (S.prefixAt y) rest ⟨(m + 2) - 1, _⟩ : CakeSlot).rightEnd = S.rightEnd
          rw [hlast]
          change (rest ⟨(m + 1) - 1, _⟩).rightEnd = S.rightEnd
          rw [hrest.hLastRight]
          rfl }

variable {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- The grants of an outcome of the settlement. -/
def settleGrantsOf : TK.SingleReserveSettleOutcome Buyer Title → Title → CakeSlot
  | .passed g => g
  | .failed _ _ g => g

/-- **Every run of the settlement** hands title `l` the piece at position `grantOrder⁻¹ l` of a
consecutive partition of the reserve. -/
theorem leaves_settleSingleReserveSlot {k : ℕ} (hk : 1 ≤ k) (G : BipOpenGraph Buyer Title)
    (rd : Buyer → Fin n) (grantOrder : Fin k ≃ Title) (r_ref : Buyer) (C : CakeSlot)
    (c_val B0_val : Buyer → ℝ) (δ : ℝ) :
    Leaves (fun out => ∃ sub : Fin k → CakeSlot, IsConsecutiveShellPartition hk C sub ∧
        ∀ l, settleGrantsOf out l = sub (grantOrder.symm l))
      (TK.settleSingleReserveSlot hk G rd grantOrder r_ref C c_val B0_val δ) := by
  dsimp only [TK.settleSingleReserveSlot]
  refine (leaves_cutConsecutiveSubslots (rd r_ref) k hk C _).bind fun sub hsub => ?_
  refine (OracleDenseNarrowPay.Leaves.triv _).map fun obs _ => ?_
  refine ⟨sub, hsub, fun l => ?_⟩
  split_ifs <;> rfl

end CutShape

/-! ### The settlement in a given order

`settleCOrd` is the reserve settlement `settleC` of `OracleDenseG3Restore`, with the pieces handed
out in the order `pos` instead of the order of `Fin k`. Its guarantee `SettleOK` is the same
(`settleCOrd_spec`), since the order enters neither the tests nor the count of queries. In
addition, its reserve grants are nothing, the reserve whole at the depot, or a consecutive partition
of the reserve handed out in the order `pos` (`leaves_settleCOrd`). -/

section SettleOrd

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

open Classical in
/-- Settle the reserve `C` as `settleC` does, handing title `l` the piece at position `pos l`. -/
noncomputable def settleCOrd (inp : EnclosedLevelInput n K k) (pos : Fin k ≃ Fin k)
    (sE : Fin k → ℝ) : Option CakeSlot → RWTree n (SettleRes k)
  | none => .pure (.ok fun _ => [])
  | some Cs =>
      (TK.evalSlotListOnFinset [Cs] (readerSet inp)).bind fun fC =>
        if h : (∃ r, 0 < fC (inp.reader r)) ∧ 1 ≤ k then
          (TK.settleSingleReserveSlot h.2 inp.G inp.reader pos.symm h.1.choose Cs
              (fun i => fC (inp.reader i)) (fun i => sE i + fC (inp.reader i)) (δs k)).map
            fun out => match out with
              | .passed g => .ok fun l => [g l]
              | .failed ib lb g => .failed Cs (fun i => fC (inp.reader i)) ib lb h.1.choose g
        else .pure (.ok fun l => if l = inp.depot then [Cs] else [])

/-- The reserve grants of a passed settlement: nothing, the reserve whole at the depot, or a
consecutive partition of the reserve handed out in the order `pos`. -/
def FamShape (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (dep : Fin k) (gr : Fin k → List CakeSlot) :
    Prop :=
  (∀ l, gr l = []) ∨ (∃ Cs : CakeSlot, ∀ l, gr l = if l = dep then [Cs] else []) ∨
    ∃ (Cs : CakeSlot) (sub : Fin k → CakeSlot), IsConsecutiveShellPartition hk Cs sub ∧
      ∀ l, gr l = [sub (pos l)]

/-- The shape of a settlement result. -/
def ResShape (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (dep : Fin k) : SettleRes k → Prop
  | .ok gr => FamShape hk pos dep gr
  | .failed .. => True

/-- **The shape of every run of the ordered settlement.** -/
theorem leaves_settleCOrd (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (pos : Fin k ≃ Fin k)
    (sE : Fin k → ℝ) (C : Option CakeSlot) :
    Leaves (ResShape hk pos inp.depot) (settleCOrd inp pos sE C) := by
  classical
  cases C with
  | none => exact .pure (Or.inl fun _ => rfl)
  | some Cs =>
      dsimp only [settleCOrd]
      refine (OracleDenseNarrowPay.Leaves.triv _).bind fun fC _ => ?_
      split
      · rename_i h
        refine (leaves_settleSingleReserveSlot h.2 inp.G inp.reader pos.symm h.1.choose Cs _ _
          (δs k)).map fun out hout => ?_
        obtain ⟨sub, hsub, hg⟩ := hout
        cases out with
        | passed g =>
            refine Or.inr (Or.inr ⟨Cs, sub, hsub, fun l => ?_⟩)
            have := hg l
            simp only [settleGrantsOf, Equiv.symm_symm] at this
            show [g l] = [sub (pos l)]
            rw [this]
        | failed ib lb g => trivial
      · exact .pure (Or.inr (Or.inl ⟨Cs, fun _ => rfl⟩))

/-- **`settleC` in the order `pos`** meets the guarantee `SettleOK` of `settleC`, within the same
`3k + |activeEdges|` queries. -/
theorem settleCOrd_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (pos : Fin k ≃ Fin k) {fg : Fin k → List CakeSlot} {held : List CakeSlot}
    {C : Option CakeSlot} (hcov : SlotCover inp.W_slot fg (held ++ C.toList)) {sE : Fin k → ℝ}
    (hsE : ∀ i, sE i = inp.mval V i (TK.slotListSet held)) :
    RWTree.Spec V (SettleOK V inp fg held C
        (fun i => inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet C)))
      (3 * k + inp.activeEdges.card) (settleCOrd inp pos sE C) := by
  classical
  have hδ := δs_pos hk
  cases C with
  | none =>
      refine .pure ⟨?_, fun _ => by simp, fun i l l' _ _ => ?_⟩
      · simpa using hcov
      · have h1 : 0 ≤ inp.mval V i (TK.slotListSet held) := mval_nonneg i _
        simp only [TK.slotListSet_nil, optSet_none, EnclosedLevelInput.mval,
          CakeValuation.val_empty, sub_self, add_zero]
        have : 0 ≤ (V (inp.reader i)).val (TK.slotListSet held) := h1
        positivity
  | some Cs =>
      have hcov' : SetCover inp.W_slot.toSet fg ([Cs] ++ held) :=
        (SetCover.ofSlotCover hcov).perm List.perm_append_comm
      have key : RWTree.Spec V (SettleOK V inp fg held (some Cs)
          (fun i => inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet (some Cs))))
          (k + (2 * k + inp.activeEdges.card)) (settleCOrd inp pos sE (some Cs)) := by
        dsimp only [settleCOrd]
        refine (readSlot_spec V inp Cs).bind fun fC hfC => ?_
        split
        · rename_i h
          set r := h.1.choose with hr
          have hrpos : 0 < fC (inp.reader r) := h.1.choose_spec
          have hc_val : ∀ i, fC (inp.reader i) = (V (inp.reader i)).val Cs.toSet := hfC
          have hc_le : ∀ i, fC (inp.reader i) ≤ sE i + fC (inp.reader i) := by
            intro i
            have : 0 ≤ sE i := by rw [hsE]; exact mval_nonneg i _
            linarith
          have hspec := TK.settleSingleReserveSlot_spec V h.2 inp.G inp.reader pos.symm
            r Cs (fun i => fC (inp.reader i)) (fun i => sE i + fC (inp.reader i)) hc_val hc_le hδ
          have hbud : (k - 1) + ∑ l : Fin k, ((inp.G.readers l).image inp.reader).card ≤
              2 * k + inp.activeEdges.card := by
            have := sum_titleReaders_card_le inp
            unfold titleReaders at this
            omega
          refine (RWTree.Spec.map hspec fun out hout => ?_).mono_budget hbud
          have hB : ∀ i, sE i + fC (inp.reader i) =
              inp.mval V i (TK.slotListSet held) + inp.mval V i (optSet (some Cs)) := by
            intro i; rw [hsE, hc_val, optSet_some]; rfl
          rcases out with g | ⟨ib, lb, g⟩
          · obtain ⟨hpw, hunion, -, -, hall, -⟩ := hout
            refine ⟨?_, fun _ => by simp, fun i l l' hil hil' => ?_⟩
            · have h2 := SetCover.ofPartition Cs g hpw hunion
              rw [← TK.slotListSet_singleton] at h2
              have h3 := hcov'.refine h2
              simpa using h3.toSlotCover
            · have h1 := (abs_le.mp (hall i l hil)).2
              have h2 := (abs_le.mp (hall i l' hil')).1
              simp only [TK.slotListSet_singleton]
              rw [← hB i]
              change (V (inp.reader i)).val (g l).toSet - (V (inp.reader i)).val (g l').toSet ≤ _
              linarith
          · obtain ⟨-, -, hsub, href, -, hBpos, hgt⟩ := hout
            refine ⟨rfl, fun i => hc_val i, hrpos, hsub lb, ?_, ?_, ?_⟩
            · change (V (inp.reader r)).val (g lb).toSet = _
              rw [href lb]
              exact congrArg (· / (k : ℝ)) (hc_val r).symm
            · show 0 < _ + _
              rw [← hB ib]; exact hBpos
            · show δs k * (_ + _) < _
              rw [← hB ib]
              change δs k * (sE ib + fC (inp.reader ib)) <
                |(V (inp.reader ib)).val (g lb).toSet - fC (inp.reader ib) / k|
              rw [hc_val ib]
              rw [hc_val ib] at hgt
              exact hgt
        · rename_i h
          have hnull : ∀ i, (V (inp.reader i)).val Cs.toSet = 0 := by
            intro i
            have h1 : ¬ ∃ r, 0 < fC (inp.reader r) := fun h' => h ⟨h', hk⟩
            push Not at h1
            have := h1 i
            rw [hfC i] at this
            exact le_antisymm this ((V _).val_nonneg _)
          refine .pure ⟨?_, fun l => by dsimp only; split_ifs <;> simp, fun i l l' _ _ => ?_⟩
          · have h3 := hcov'.refine (depotCover Cs inp.depot)
            simpa using h3.toSlotCover
          · have hz : ∀ l, inp.mval V i (TK.slotListSet (if l = inp.depot then [Cs] else [])) = 0 := by
              intro l
              rw [slotListSet_ite]
              split_ifs
              · rw [TK.slotListSet_singleton]; exact hnull i
              · exact CakeValuation.val_empty _
            rw [hz, hz, sub_self]
            have h0 : 0 ≤ inp.mval V i (TK.slotListSet held) := mval_nonneg i _
            have h1 : 0 ≤ inp.mval V i (optSet (some Cs)) := mval_nonneg i _
            positivity
      exact key.mono_budget (by omega)

end SettleOrd

/-! ### Settling a restored layout in a given order

`settleReserveOnHeldOrd` is `settleReserveOnHeld` of `OracleDenseG3Restore` with the ordered
settlement. Every outcome is verified, as before (`settleReserveOnHeldOrd_sem`). We also record
what the outcome holds (`leaves_settleReserveOnHeldOrd`): its grants are the restored grants `fg`
and the settlement's pieces, i.e., a family cut from the reserve in the order `pos` and at most two
further pieces at the depot, and an account holds at most `3 (|E| + 1)` slots, where `E` is the
held chart of the kept outcome. -/

section SettleHeldOrd

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

/-- Settle the reserve of a restored layout in the order `pos`, and lift the kept outcome. -/
noncomputable def settleReserveOnHeldOrd (inp : EnclosedLevelInput n K k) (pos : Fin k ≃ Fin k)
    (R : Restored k) : RWTree n (EnclosedLevelOutcome k) :=
  (settleCOrd inp pos R.sE R.C).bind fun res =>
    match res with
    | .ok gr => (readGrants inp gr).map fun obs =>
        passOutcome inp (fun l => R.fg l ++ gr l) R.sE
          (fun i l => R.sc i l + obs l (inp.reader i)) R.prop
    | .failed Cs cC ib lb r g => failTree inp R.fg R.prop.held R.prop.matching R.sE Cs cC ib lb r g

/-- **Every outcome of the ordered settlement is verified**, within `4k + 2 |activeEdges| + 1`
queries. -/
theorem settleReserveOnHeldOrd_sem {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hlev : LevelFacts K k inp.j) (pos : Fin k ≃ Fin k)
    (R : Restored k) (hR : RestoredOK C_w V inp R) :
    RWTree.Spec V (fun out => out.Sem C_w V inp) (4 * k + 2 * inp.activeEdges.card + 1)
      (settleReserveOnHeldOrd inp pos R) := by
  have hk := hlev.hk
  have hcov : SlotCover inp.W_slot R.fg
      (R.prop.held.map TK.WeightedSlot.slot ++ R.C.toList) := hR.cover
  have hsE : ∀ i, R.sE i =
      inp.mval V i (TK.slotListSet (R.prop.held.map TK.WeightedSlot.slot)) := hR.sE_eq
  have key : RWTree.Spec V (fun out => out.Sem C_w V inp)
      ((3 * k + inp.activeEdges.card) + (k + inp.activeEdges.card + 1))
      (settleReserveOnHeldOrd inp pos R) := by
    refine (settleCOrd_spec V inp hk pos hcov hsE).bind fun res hres => ?_
    cases res with
    | ok gr =>
        have hres' := hres
        obtain ⟨hcov', hlen, -⟩ := hres
        refine ((readGrants_spec V inp hlen).map fun obs hobs => ?_).mono_budget (by omega)
        refine passOutcome_sem hlev hR hres' fun i l hil => ?_
        have hmem : inp.reader i ∈ titleReaders inp l :=
          Finset.mem_image_of_mem _ (inp.G.mem_readers.mpr hil)
        rw [hobs l _ hmem, score_settled hcov', ← hR.sc_eq i l hil]
        congr 1
        have hpw := (pwDisj_append_iff.mp (hcov'.grants_pw l)).2.1
        exact (val_slotListSet_of_pw _ hpw).symm
    | failed Cs cC ib lb r g =>
        exact (failTree_sem hlev hR hres).mono_budget (by omega)
  exact key.mono_budget (by omega)

/-- What the settlement adds to the restored grants: a family cut from the reserve and handed out
in the order `pos` (or nothing), and at most two further pieces. -/
def ExShape (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (ex : Fin k → List CakeSlot) : Prop :=
  ∃ fam extra : Fin k → List CakeSlot, (∀ l, ex l = fam l ++ extra l) ∧
    ((∀ l, fam l = []) ∨ ∃ (Cs : CakeSlot) (sub : Fin k → CakeSlot),
      IsConsecutiveShellPartition hk Cs sub ∧ ∀ l, fam l = [sub (pos l)]) ∧
    ∑ l, (extra l).length ≤ 2

/-- **The shape of an outcome** of the settlement of a restored layout with grants `fg` and held
chart `held`: its grants are `fg` followed by the settlement's pieces, and an account holds at most
`3 (|held| + 1)` slots. -/
def OutShape (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) (fg : Fin k → List CakeSlot)
    (held : List (TK.WeightedSlot (Fin k))) (out : EnclosedLevelOutcome k) : Prop :=
  (∃ ex : Fin k → List CakeSlot, (∀ l, outGrants out l = fg l ++ ex l) ∧ ExShape hk pos ex) ∧
  ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ 3 * (held.length + 1)

lemma sum_ite_depot_length (dep : Fin k) (x : CakeSlot) :
    ∑ l : Fin k, (if l = dep then [x] else ([] : List CakeSlot)).length = 1 := by
  have : ∀ l : Fin k, (if l = dep then [x] else ([] : List CakeSlot)).length =
      if l = dep then 1 else 0 := fun l => by split_ifs <;> rfl
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

/-- A passed settlement adds a family and at most one further piece. -/
lemma famShape_split {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {dep : Fin k} {gr : Fin k → List CakeSlot}
    (h : FamShape hk pos dep gr) :
    ∃ fam extra : Fin k → List CakeSlot, (∀ l, gr l = fam l ++ extra l) ∧
      ((∀ l, fam l = []) ∨ ∃ (Cs : CakeSlot) (sub : Fin k → CakeSlot),
        IsConsecutiveShellPartition hk Cs sub ∧ ∀ l, fam l = [sub (pos l)]) ∧
      ∑ l, (extra l).length ≤ 1 := by
  rcases h with h0 | ⟨Cs, hd⟩ | hc
  · exact ⟨gr, fun _ => [], fun l => by simp, Or.inl h0, by simp⟩
  · refine ⟨fun _ => [], gr, fun l => by simp, Or.inl fun _ => rfl, ?_⟩
    simp only [hd]
    rw [sum_ite_depot_length]
  · exact ⟨gr, fun _ => [], fun l => by simp, Or.inr hc, by simp⟩

lemma exShape_of_fam {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {dep : Fin k}
    {gr : Fin k → List CakeSlot} (h : FamShape hk pos dep gr) : ExShape hk pos gr := by
  obtain ⟨fam, extra, he, hf, hs⟩ := famShape_split h
  exact ⟨fam, extra, he, hf, hs.trans (by norm_num)⟩

lemma exShape_of_fam_dep {hk : 1 ≤ k} {pos : Fin k ≃ Fin k} {dep : Fin k}
    {gr : Fin k → List CakeSlot} (h : FamShape hk pos dep gr) (T : CakeSlot) :
    ExShape hk pos fun l => gr l ++ if l = dep then [T] else [] := by
  obtain ⟨fam, extra, he, hf, hs⟩ := famShape_split h
  refine ⟨fam, fun l => extra l ++ if l = dep then [T] else [], fun l => ?_, hf, ?_⟩
  · show gr l ++ _ = fam l ++ (extra l ++ _)
    rw [he l, List.append_assoc]
  simp only [List.length_append]
  rw [Finset.sum_add_distrib, sum_ite_depot_length]
  omega

lemma exShape_nil (hk : 1 ≤ k) (pos : Fin k ≃ Fin k) : ExShape hk pos fun _ => [] :=
  ⟨fun _ => [], fun _ => [], fun _ => rfl, Or.inl fun _ => rfl, by simp⟩

/-- **The shape of every run of the ordered settlement.** -/
theorem leaves_settleReserveOnHeldOrd (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (pos : Fin k ≃ Fin k) (R : Restored k) :
    Leaves (OutShape hk pos R.fg R.prop.held) (settleReserveOnHeldOrd inp pos R) := by
  classical
  unfold settleReserveOnHeldOrd
  refine (leaves_settleCOrd inp hk pos R.sE R.C).bind fun res hres => ?_
  cases res with
  | ok gr =>
      have hfam : FamShape hk pos inp.depot gr := hres
      refine (OracleDenseNarrowPay.Leaves.triv _).map fun obs _ => ?_
      cases hp : R.prop with
      | cont T G' M' =>
          dsimp only [passOutcome, Proposal.held]
          split_ifs
          · exact ⟨⟨gr, fun l => rfl, exShape_of_fam hfam⟩, fun acct kind h => by cases h⟩
          · refine ⟨⟨gr, fun l => rfl, exShape_of_fam hfam⟩, fun acct kind h => ?_⟩
            cases h; simp [tailAccount]
          · refine ⟨⟨gr, fun l => rfl, exShape_of_fam hfam⟩, fun acct kind h => ?_⟩
            cases h; simp [tailAccount]
          · refine ⟨⟨fun l => gr l ++ if l = inp.depot then [T] else [],
              fun l => by simp [outGrants], exShape_of_fam_dep hfam T⟩, fun acct kind h => by
                cases h⟩
      | div E G M kind =>
          dsimp only [passOutcome, Proposal.held]
          refine ⟨⟨gr, fun l => rfl, exShape_of_fam hfam⟩, fun acct kd h => ?_⟩
          cases h
          show E.length ≤ 3 * (E.length + 1)
          omega
  | failed Cs cC ib lb r g =>
      unfold failTree
      dsimp only
      split_ifs
      · refine .pure ⟨⟨fun _ => [], fun l => by simp [outGrants], exShape_nil hk pos⟩,
          fun acct kind h => ?_⟩
        cases h
        simp
      · refine .eval fun gv => .pure ⟨⟨fun _ => [], fun l => by simp [outGrants, bankAcct],
          exShape_nil hk pos⟩, fun acct kind h => ?_⟩
        cases h
        simp only [bankAcct, OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton,
          List.length_append, List.length_singleton]
        exact le_rfl
      · refine .eval fun gv => .pure ⟨⟨fun _ => [], fun l => by simp [outGrants, bankAcct],
          exShape_nil hk pos⟩, fun acct kind h => ?_⟩
        cases h
        simp only [bankAcct, OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton,
          List.length_append, List.length_singleton]
        exact le_rfl

end SettleHeldOrd

/-! ## Part 2: Restoring a layout, with the cost of its grants counted title by title

`readRestore` reads every fresh grant of a title in the title's incoming readers.
`OracleDenseG3F5Bridge` bounds this by a constant number `P` of grants per title. On recut grants
that number is not constant, so we count the readings exactly, `∑_l |fresh l| · |titleReaders l|`
(`readRestore_spec_sum`). The extended fragmentation invariant bounds this sum by `O(A_{j-1})`
(Part 4). The restoration itself is `restoreAndSettle` with the ordered settlement
(`restoreAndSettleOrd`). Its outcomes are verified and have the shape of Part 1
(`restoreAndSettleOrd_spec`), and it returns an outcome whenever the old restoration would
(`restoreAndSettleOrd_isSome`). -/

section RestoreOrd

variable {n K k : ℕ}

/-- Queries of `readRestore` with `H` held pieces, counted title by title. -/
noncomputable def restoreReadSum (inp : EnclosedLevelInput n K k) (H : ℕ)
    (fresh : Fin k → List CakeSlot) : ℕ :=
  H * k + k + ∑ l, (fresh l).length * (titleReaders inp l).card

theorem readRestore_spec_sum (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (held : List CakeSlot) (C : Option CakeSlot) (fresh : Fin k → List CakeSlot) :
    RWTree.Spec V (RestoreObs.OK V inp held C fresh)
      (restoreReadSum inp held.length fresh) (readRestore inp held C fresh) := by
  have hH := (evalTable_spec V (readerSet inp) held).mono_budget
    (Nat.mul_le_mul_left held.length (readerSet_card inp))
  have hC := readOpt_spec V inp C
  have hF := spec_runFin (V := V) k
    (fun l (tbl : CakeSlot → Fin n → ℝ) =>
      ∀ S ∈ fresh l, ∀ r ∈ titleReaders inp l, tbl S r = (V r).val S.toSet)
    (fun l => (fresh l).length * (titleReaders inp l).card) _
    (fun l => evalTable_spec V _ (fresh l))
  refine ((hH.bind fun tblH htblH => hC.bind fun fC hfC =>
    hF.map fun tblF htblF => ?_)).mono_budget (by unfold restoreReadSum; omega)
  refine ⟨fun S hS i => ?_, hfC, fun l S hS i hil => ?_⟩
  · exact htblH S hS _ (mem_readerSet inp i)
  · exact htblF l S hS _ (Finset.mem_image_of_mem _ ((inp.G.mem_readers).mpr hil))

open Classical in
/-- **Restoring a layout and settling its reserve in the order `pos`** (Appendix G.3). As
`restoreAndSettle`, with the ordered settlement. -/
noncomputable def restoreAndSettleOrd (inp : EnclosedLevelInput n K k) (pos : Fin k ≃ Fin k)
    (len : ℕ) (fg : Fin k → List CakeSlot) (pre : Fin k → Fin k → ℝ)
    (fresh : Fin k → List CakeSlot) (C : Option CakeSlot) (p : Proposal k) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (readRestore inp (p.held.map TK.WeightedSlot.slot) C fresh).bind fun o =>
    if ∀ i, ypow k 2000 * (obsSE inp p.held o i + o.fC (inp.reader i)) ≤ obsEV inp p.held o i then
      match keepProp inp len pre fresh o p with
      | some p' => (settleReserveOnHeldOrd inp pos
          ⟨fg, C, p', obsSE inp p.held o, obsSC inp pre fresh o⟩).map some
      | none => .pure none
    else .pure none

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {len : ℕ}
  {fg old : Fin k → List CakeSlot} {pre : Fin k → Fin k → ℝ} {fresh : Fin k → List CakeSlot}
  {C : Option CakeSlot} {p : Proposal k}

/-- **Soundness of the ordered restoration.** Every outcome is verified and has the shape of
Part 1, within the readings counted title by title and the settlement's queries. -/
theorem restoreAndSettleOrd_spec {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 1 ≤ k) (pos : Fin k ≃ Fin k)
    (h : RestoreHyp C_w V inp len fg old pre fresh C p) :
    RWTree.Spec V (fun res => ∀ out, res = some out →
        out.Sem C_w V inp ∧ OutShape hk pos fg p.held out)
      (restoreReadSum inp p.held.length fresh + (4 * k + 2 * inp.activeEdges.card + 1))
      (restoreAndSettleOrd inp pos len fg pre fresh C p) := by
  classical
  have hlev := levelFacts hinp hdense
  have hR := readRestore_spec_sum V inp (p.held.map TK.WeightedSlot.slot) C fresh
  rw [List.length_map] at hR
  refine hR.bind fun o ho => ?_
  split_ifs with hbank
  · split
    · rename_i p' hkeep
      have hsh := (keepProp_shape hkeep).1
      have hok := restoredOK_of hlev.hk h ho hbank hkeep
      refine ((OracleDenseNarrowPay.spec_and_leaves (settleReserveOnHeldOrd_sem hlev pos _ hok)
        (leaves_settleReserveOnHeldOrd inp hk pos _)).map fun out hout x hx => ?_).mono_budget le_rfl
      cases hx
      obtain ⟨hs, hshape⟩ := hout
      refine ⟨hs, ?_⟩
      have e : (⟨fg, C, p', obsSE inp p.held o, obsSC inp pre fresh o⟩ : Restored k).prop.held =
          p.held := hsh
      rw [e] at hshape
      exact hshape
    · exact .pure fun _ hx => by cases hx
  · exact .pure fun _ hx => by cases hx

/-- **Coverage of the ordered restoration.** If the bank bound holds and the kept outcome meets
`KeepOK`, the ordered restoration returns an outcome. -/
theorem restoreAndSettleOrd_isSome {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (pos : Fin k ≃ Fin k)
    (h : RestoreHyp C_w V inp len fg old pre fresh C p)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) + inp.mval V i (optSet C)) ≤
      TK.wslotEffVal (V (inp.reader i)) p.held)
    (hok : KeepOK V inp len fg p) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadSum inp p.held.length fresh + (4 * k + 2 * inp.activeEdges.card + 1))
      (restoreAndSettleOrd inp pos len fg pre fresh C p) := by
  classical
  have hlev := levelFacts hinp hdense
  have hk := hlev.hk
  have hR := readRestore_spec_sum V inp (p.held.map TK.WeightedSlot.slot) C fresh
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
  exact ((settleReserveOnHeldOrd_sem hlev pos _ (restoredOK_of hk h ho hb hkeep)).map
    (postB := fun res : Option (EnclosedLevelOutcome k) => res.isSome) fun _ _ => rfl).mono_budget
    le_rfl

end RestoreOrd

/-! ## Part 3: Restoring a stopped layout on its recut grants

After the pooled recut of Appendix H.1, the grants of layout `a` are its placed pieces and the
recut grants (`intactGrants st a recut`). We want to keep the last child's outcome on exactly these
grants, so that the grants of whatever we return satisfy the extended fragmentation invariant. The
kept outcome is the last child's tail, its unspent account, or, if it found a discrepancy, the tiny
tail of `OracleDenseF1Transfer` carved around it (`keptProp`). A completion keeps nothing here.

The structural hypotheses of the restoration are those of `OracleDenseG3F5Bridge` and
`OracleDenseF1Transfer`, except the cover: the recut grants cover the child's slot with the same
held pieces as the record's grants (`recut_restoreHyp`). So every outcome of `settleRecut` is
verified and has the shape of Part 1 (`settleRecut_spec`). -/

section RecutLayout

variable {n K k : ℕ}

/-- The child outcome that a layout keeps: the last continuation's tail, the last child's unspent
account, or the tiny tail carved around the last child's discrepancy. -/
def keptProp (t : ChildStep n K k) : Option (Proposal k) :=
  match t.out with
  | .continued _ T G' M' _ => some (.cont T G' M')
  | .earlyDivision acct kind => some (.div acct.E acct.G_div acct.M_acct kind)
  | .discrepancy D _ _ => some (tailProp t D)
  | .completed _ _ => none

/-- The held chart that layout `a` keeps. -/
def keptHeld (steps : List (ChildStep n K k)) : List (TK.WeightedSlot (Fin k)) :=
  match steps.getLast? with
  | some t =>
      match keptProp t with
      | some p => p.held
      | none => []
  | none => []

/-- **Restore layout `a` on its recut grants** and settle its reserve in the order `pos`. -/
noncomputable def settleRecut (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (pos : Fin k ≃ Fin k) (a : Fin 2)
    (steps : List (ChildStep n K k)) (recut : Fin k → List CakeSlot) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  match steps.getLast? with
  | some t =>
      match keptProp t with
      | some p => restoreAndSettleOrd inp pos steps.length (intactGrants st a recut)
          (ext.placedVal a) recut (layReserve st a) p
      | none => .pure none
  | none => .pure none

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

lemma keptProp_cont {t : ChildStep n K k} {p : Proposal k} (hp : keptProp t = some p)
    (hnd : ∀ D i₁ i₂, t.out ≠ .discrepancy D i₁ i₂) : proposalOf t.out = some p := by
  unfold keptProp at hp
  unfold proposalOf
  split at hp
  · rename_i g T G' M' newA hout
    rw [hout]; exact hp
  · rename_i acct kind hout
    rw [hout]; exact hp
  · rename_i D i₁ i₂ hout
    exact absurd hout (hnd D i₁ i₂)
  · cases hp

/-- The recut grants of layout `a` and the held pieces of its kept outcome cover the call's slot,
with the layout's reserve. -/
theorem recut_cover (hinp : inp.Valid j₀ V) (hst : st.Valid j₀ V inp) (a : Fin 2)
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
    have hcarve := tail_carved hinp hrec ht hout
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
theorem recut_restoreHyp (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {p : Proposal k} (hp : keptProp t = some p)
    {recut : Fin k → List CakeSlot}
    (hcov : SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) :
    RestoreHyp C_w V inp steps.length (intactGrants st a recut) (fun l => (st.layout a).placed l)
      (ext.placedVal a) recut (layReserve st a) p := by
  have hc := recut_cover hinp hst a hres hrec ht hp hcov
  by_cases hd : ∃ D i₁ i₂, t.out = .discrepancy D i₁ i₂
  · obtain ⟨D, i₁, i₂, hout⟩ := hd
    have hpe : p = tailProp t D := by
      simp only [keptProp, hout, Option.some.injEq] at hp
      exact hp.symm
    subst hpe
    have h := (tail_restoreHyp hinp hst hext a hres hrec ht hout).1
    exact ⟨hc, h.held, h.graph_sub, h.matching, fun l => rfl, h.pre_eq, h.charge⟩
  · push Not at hd
    have h := layout_restoreHyp hCw hinp hst hext a hres hrec ht (keptProp_cont hp hd)
    exact ⟨hc, h.held, h.graph_sub, h.matching, fun l => rfl, h.pre_eq, h.charge⟩

/-- **Soundness of the restoration on recut grants.** Every outcome is verified and has the shape
of Part 1, within the readings of the kept chart and of the recut grants, counted title by title,
and the settlement. -/
theorem settleRecut_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) (hk : 1 ≤ k) (pos : Fin k ≃ Fin k)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot}
    (hcov : ∀ t, steps.getLast? = some t →
      SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) :
    RWTree.Spec V (fun res => ∀ out, res = some out →
        out.Sem C_w V inp ∧ OutShape hk pos (intactGrants st a recut) (keptHeld steps) out)
      (restoreReadSum inp (keptHeld steps).length recut + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext pos a steps recut) := by
  unfold settleRecut keptHeld
  cases ht : steps.getLast? with
  | none => exact .pure fun _ hx => by cases hx
  | some t =>
      dsimp only
      cases hp : keptProp t with
      | none => exact .pure fun _ hx => by cases hx
      | some p =>
          dsimp only
          exact restoreAndSettleOrd_spec hinp hdense hk pos
            (recut_restoreHyp hCw hinp hst hext a hres hrec ht hp (hcov t ht))

/-- The kept chart has at most `D` slots when the children's accounts have at most `D ≥ 3`. -/
lemma keptHeld_length_le {steps : List (ChildStep n K k)} {D : ℕ} (h3 : 3 ≤ D)
    (hE : ∀ t ∈ steps, ∀ acct kind, t.out = .earlyDivision acct kind → acct.E.length ≤ D) :
    (keptHeld steps).length ≤ D := by
  unfold keptHeld
  cases ht : steps.getLast? with
  | none => exact Nat.zero_le _
  | some t =>
      dsimp only
      have hmem : t ∈ steps := List.mem_of_getLast? ht
      cases hp : keptProp t with
      | none => exact Nat.zero_le _
      | some p =>
          dsimp only
          unfold keptProp at hp
          split at hp
          · cases hp; show 1 ≤ D; omega
          · rename_i acct kind hout
            cases hp
            exact hE t hmem acct kind hout
          · cases hp; show 3 ≤ D; exact h3
          · cases hp

end RecutLayout

/-! ## Part 4: The grants of a restored layout satisfy the extended fragmentation invariant

We want the grants of every outcome to satisfy `DenseGrantsFrag2` at level `j`, so that the level
above can recut and read them within its budget. A restored outcome holds the layout's own pieces,
the recut grants and the settlement's pieces (Part 1). `denseGrantsFrag2_of_layout` handles the
recut grants. For the layout's own pieces we need the hypothesis of Appendix H.1 that the
preliminary stage cuts them in block order (`OwnShape`, in the form of
`OracleDenseBlockPrelim.BlockShape`), with room for the two further pieces of the settlement. The
settlement adds one family cut in the order `pos`, which adds one run per block when the blocks are
intervals in that order (`grantsFrag2_of_shape`). -/

section Frag

variable {n K k : ℕ}

/-- **The layout's own pieces are cut in block order** (Appendix H.1): up to order, they are the
pieces of a block-ordered layout whose exceptions and further pieces leave room for two more. -/
def OwnShape (K j : ℕ) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (placed : Fin k → List CakeSlot) : Prop :=
  ∃ S : BlockShape blk, GrantsPW S.pieces ∧ (∀ t, (placed t).Perm (S.pieces t)) ∧
    (S.E 0).card + (S.E 1).card + (S.E 2).card + (S.E 3).card + ∑ t, (S.X t).length + 2 ≤
      ownX K j

lemma grantsPW_drop_mid {A B C : Fin k → List CakeSlot}
    (h : GrantsPW fun l => A l ++ (B l ++ C l)) : GrantsPW fun l => A l ++ C l := by
  have hp : ∀ l, (A l ++ (B l ++ C l)).Perm ((A l ++ C l) ++ B l) := by
    intro l
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact ((h.perm hp).split).1

/-- **The runs of the settlement's pieces**: at most one per block and two more. -/
lemma blockRuns_ex_le {β : Type*} [DecidableEq β] (blk : Fin k → β) (hk : 1 ≤ k)
    {pos : Fin k ≃ Fin k} (hcontig : ContigBlk (blk ∘ pos.symm)) {ex : Fin k → List CakeSlot}
    (hpw : GrantsPW ex) (hex : ExShape hk pos ex) :
    blockRuns blk ex ≤ (Finset.univ.image blk).card + 2 := by
  obtain ⟨fam, extra, hfe, hfam, hextra⟩ := hex
  have hfun : ex = fun l => fam l ++ extra l := funext hfe
  subst hfun
  obtain ⟨hpf, hpe, -⟩ := hpw.split
  have h1 := blockRuns_append_le blk hpw
  have h2 : blockRuns blk extra ≤ 2 := (blockRuns_le_length blk hpe).trans hextra
  have h3 : blockRuns blk fam ≤ (Finset.univ.image blk).card := by
    rcases hfam with h0 | ⟨Cs, sub, hsub, hf⟩
    · have := blockRuns_le_length blk hpf
      simp only [h0, List.length_nil, Finset.sum_const_zero] at this
      omega
    · have e : fam = famGrants sub pos ∅ := by
        funext l
        rw [hf l]
        unfold famGrants
        simp
      rw [e]
      have := blockRuns_famGrants_le hsub blk pos hcontig ∅
      simpa using this
  omega

/-- **The extended invariant for a restored layout.** If the layout's own pieces are cut in block
order, the grants `placed ++ (recut ++ ex)` with the settlement's pieces `ex` satisfy the extended
fragmentation invariant at level `j`. -/
theorem grantsFrag2_of_shape {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hchild : child.Valid j₀ V)
    (hchildj : child.j = inp.j + 1) (hchildG : child.G = inp.G)
    (hco : ∀ a b, inp.reader a = inp.reader b → child.reader a = child.reader b)
    {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest))
    (hshrink : ∀ t ∈ s :: rest, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ s :: rest, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V child.G child.reader blk (listGrants (s :: rest)) recut)
    {placed : Fin k → List CakeSlot} (hown : OwnShape K inp.j blk placed)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hk : 1 ≤ k) {pos : Fin k ≃ Fin k}
    (hcontig : ContigBlk (blk ∘ pos.symm)) {ex : Fin k → List CakeSlot}
    (hout : GrantsPW fun l => placed l ++ (recut l ++ ex l)) (hex : ExShape hk pos ex) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => placed l ++ (recut l ++ ex l) := by
  obtain ⟨S, hSpw, hperm, hbud⟩ := hown
  obtain ⟨fam, extra, hfe, hfam, hextra⟩ := hex
  have hfam1 : ∀ l, (fam l).length ≤ 1 := by
    intro l
    rcases hfam with h0 | ⟨Cs, sub, -, hf⟩
    · rw [h0 l]; simp
    · rw [hf l]; simp
  have hpwPE : GrantsPW fun l => placed l ++ ex l := grantsPW_drop_mid hout
  refine denseGrantsFrag2_of_layout hinp hdense hchild hchildj hchildG hco hrec hshrink blk hstepFrag
    hpost placed ex hout (fun l => (S.X l).length + (extra l).length) (fun l => ?_) ?_ ?_
  · have h1 := (hperm l).length_eq
    have h2 := S.pieces_length l
    have h3 := hfam1 l
    rw [hfe l, List.length_append]
    unfold P0
    omega
  · rw [Finset.sum_add_distrib]
    omega
  · have hpwE : GrantsPW ex := (hpwPE.split).2.1
    have h1 := blockRuns_append_le blk hpwPE
    have h2 : blockRuns blk placed = blockRuns blk S.pieces := blockRuns_perm blk hperm
    have h3 := S.blockRuns_pieces_le hSpw
    have h4 := blockRuns_ex_le blk hk hcontig hpwE ⟨fam, extra, hfe, hfam, hextra⟩
    unfold ownRuns
    have hB5 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
      have := Nat.mul_le_mul_left 5 hB
      generalize Bmax K = B at this ⊢
      omega
    generalize ownX K inp.j = x at hbud ⊢
    generalize Bmax K = B at hB5 ⊢
    omega

/-- The grants of an outcome are pairwise disjoint. -/
lemma grantsPW_outGrants {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {out : EnclosedLevelOutcome k} (h : out.Sem C_w V inp) : GrantsPW (outGrants out) :=
  GrantsPW.ofSetCover (out_cover h)

/-- **The extended invariant for the outcomes of a restored layout.** -/
theorem outFrag2_of_shape {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hchild : child.Valid j₀ V)
    (hchildj : child.j = inp.j + 1) (hchildG : child.G = inp.G)
    (hco : ∀ a b, inp.reader a = inp.reader b → child.reader a = child.reader b)
    {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest))
    (hshrink : ∀ t ∈ s :: rest, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ s :: rest, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V child.G child.reader blk (listGrants (s :: rest)) recut)
    {placed : Fin k → List CakeSlot} (hown : OwnShape K inp.j blk placed)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hk : 1 ≤ k) {pos : Fin k ≃ Fin k}
    (hcontig : ContigBlk (blk ∘ pos.symm)) {out : EnclosedLevelOutcome k}
    (hsem : out.Sem C_w V inp)
    (hex : ∃ ex : Fin k → List CakeSlot,
      (∀ l, outGrants out l = (placed l ++ recut l) ++ ex l) ∧ ExShape hk pos ex) :
    DenseOutFrag2 K inp.j inp.G inp.reader blk out := by
  obtain ⟨ex, hg, hex⟩ := hex
  have hfun : outGrants out = fun l => placed l ++ (recut l ++ ex l) :=
    funext fun l => by rw [hg l, List.append_assoc]
  unfold DenseOutFrag2
  rw [hfun]
  have hpw := grantsPW_outGrants hsem
  rw [hfun] at hpw
  exact grantsFrag2_of_shape hinp hdense hchild hchildj hchildG hco hrec hshrink blk hstepFrag hpost
    hown hB hk hcontig hpw hex

end Frag

/-! ## Part 5: The audit of a stopped pair on recut grants

We now put the stages together (`runDenseF1Core`, `runDenseF1Complete`).

1. Lift a discrepancy that ends either layout (`liftRecordDiscrepancy`, `3k` queries each). The
   lifted outcome is a measured division on the entrance account, which grants nothing and holds
   three slots (`leaves_liftRecordDiscrepancy`).
2. Recut both layouts (Appendix H.1), within `15 A_{j-1}` queries each (`recutCost_le_budget2`).
3. Restore the layout `first` on its recut grants and settle its reserve (Part 3). If the checks
   fail, restore the other layout.
4. If neither restoration keeps its outcome, hand both recut layouts to Section F.5 and the exits
   of the preliminary stage (`PrelimHandOff.handoff`), whose guarantee is the hypothesis
   `HandOffSpec`.

Every outcome of the first three steps is verified, satisfies the extended fragmentation invariant
and holds at most `divSlotCap K j` slots (`runDenseF1Core_spec`), within `44500 A_{j-1}` queries.
This fits `(20/64)` of the level budget for `C_w ≥ C_w_f1c = 200000`. -/

section Lifts

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

/-- What a lifted discrepancy holds: no grants, and three slots. -/
def LiftShape (o : Option (EnclosedLevelOutcome k)) : Prop :=
  ∀ out, o = some out → (∀ l, outGrants out l = []) ∧
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length = 3

lemma gapPick_shape (inp : EnclosedLevelInput n K k) (X : CakeSlot) (sh : Fin k → ℝ) :
    LiftShape (gapPick inp X sh) := by
  classical
  intro out hout
  unfold gapPick at hout
  split_ifs at hout
  cases hout
  refine ⟨fun l => rfl, fun acct kind h => ?_⟩
  cases h
  simp [entranceAccount, OracleDenseNarrowPay.length_buildIndicatorUnspent_singleton]

/-- **Every run of the record lift** returns nothing, or an outcome without grants that holds
three slots. -/
theorem leaves_liftRecordDiscrepancy (inp : EnclosedLevelInput n K k)
    (steps : List (ChildStep n K k)) :
    Leaves LiftShape (liftRecordDiscrepancy inp steps) := by
  unfold liftRecordDiscrepancy
  split
  · split
    · rename_i D i₁ i₂ hout
      unfold liftChildDiscrepancy
      refine (OracleDenseNarrowPay.Leaves.triv _).bind fun fD _ =>
        (OracleDenseNarrowPay.Leaves.triv _).bind fun fC _ =>
          (OracleDenseNarrowPay.Leaves.triv _).map fun fW _ => ?_
      intro out hout
      rcases h1 : gapPick inp D (shareOf inp fD fW) with _ | o1
      · rw [h1, Option.orElse_none] at hout
        exact gapPick_shape inp _ _ out hout
      · rw [h1, Option.orElse_some] at hout
        cases hout
        exact gapPick_shape inp _ _ _ h1
    · exact .pure fun _ h => by cases h
  · exact .pure fun _ h => by cases h

/-- An outcome without grants satisfies the extended invariant. -/
lemma outFrag2_of_nil (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    {n : ℕ} (rd : Fin k → Fin n) (blk : Fin k → β) {out : EnclosedLevelOutcome k}
    (h : ∀ l, outGrants out l = []) : DenseOutFrag2 K j G rd blk out := by
  unfold DenseOutFrag2
  have e : outGrants out = fun _ => [] := funext h
  rw [e]
  exact denseGrantsFrag2_of_frag (denseGrantsFrag_nil K j G rd blk)

end Lifts

section HandOff

variable {n K k : ℕ}

/-- **What the preliminary stage hands to the audit of a stopped pair** (Sections F.2, C.2 and
H.1): its state and the audit extension, the order `stockOrd` in which the reserves are cut, the
layout whose outcome we try to keep first, and the remaining stages (Section F.5 and the exits of
the preliminary stage) as a callback on the recut grants of both layouts. -/
structure PrelimHandOff (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : DenseAuditExtData n K k
  /-- Position of each title in the order in which the reserves are cut. -/
  stockOrd : Fin k ≃ Fin k
  /-- The layout whose outcome we try to keep first. -/
  first : Fin 2
  /-- Section F.5 and the exits of the preliminary stage, on the recut grants of both layouts. -/
  handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k)

/-- The facts of the hand-off that the audit uses: those of the stage of Section C.2
(`C2PrelimReady.Valid` and `runDenseC2Prelim_spec_ext`), and the block order of Appendix H.1 for
the layouts' own pieces. -/
structure PrelimHandOff.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (ho : PrelimHandOff n K k) : Prop where
  st_valid : ho.st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp ho.st ho.ext
  reserve_le : ∀ a, (ho.st.layout a).reserve.length ≤ 1
  /-- The child partitions are coarser than the call's (`ready_child_coarse`). -/
  coarse : ∀ a x y, inp.reader x = inp.reader y →
    (ho.st.layout a).child.reader x = (ho.st.layout a).child.reader y
  /-- The layouts' own pieces are cut in block order (Appendix H.1). -/
  own : ∀ a, OwnShape K inp.j blk (ho.st.layout a).placed

/-- What the recut of layout `a` guarantees (`recutStoppedLayoutPriv_spec`). -/
def RecutOK (V : Fin n → CakeValuation) (st : DensePrelimState n K k) {β : Type*}
    [DecidableEq β] (blk : Fin k → β) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) : Prop :=
  (∀ t, steps.getLast? = some t →
    SetCover (st.layout a).child.W_slot.toSet recut (outRest t.input.W_slot t.out)) ∧
  (∀ i l, (i, l) ∈ (st.layout a).child.G.edges →
    (V ((st.layout a).child.reader i)).val (TK.slotListSet (recut l)) =
      listVal (V ((st.layout a).child.reader i)) (listGrants steps l)) ∧
  RecutPost V (st.layout a).child.G (st.layout a).child.reader blk (listGrants steps) recut

/-- The recut of layout `a`. -/
noncomputable def recutLayout (st : DensePrelimState n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (a : Fin 2) (steps : List (ChildStep n K k)) :
    RWTree n (Fin k → List CakeSlot) :=
  recutStoppedLayoutPriv (st.layout a).child.G (st.layout a).child.reader blk (listGrants steps)

theorem recutLayout_spec {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k} {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    RWTree.Spec V (RecutOK V st blk a steps)
      (recutCost (st.layout a).child.G (st.layout a).child.reader blk (listGrants steps))
      (recutLayout st blk a steps) := by
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  subst hsteps
  refine (recutStoppedLayoutPriv_spec hrec blk).mono_post fun recut ⟨hcov, hval, hpost⟩ =>
    ⟨fun t ht => ?_, hval, hpost⟩
  have ht' : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
    exact (Option.some.inj ht).symm
  rw [ht']
  exact hcov

/-- The recut grants of a layout and its placed pieces are pairwise disjoint. -/
lemma recut_grantsPW {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {a : Fin 2} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) :
    GrantsPW fun l => (st.layout a).placed l ++ (recut l ++ []) := by
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  obtain ⟨t, ht⟩ : ∃ t, steps.getLast? = some t := by
    rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    exact ⟨_, rfl⟩
  have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
      ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
  have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut
      (outRest t.input.W_slot t.out) := by
    rw [TK.slotListSet_singleton]; exact hok.1 t ht
  have h₃ := GrantsPW.ofSetCover (h₁.refine h₂)
  refine h₃.perm fun l => ?_
  simp

end HandOff

/-! ### The cost of the stages, in units of `A_{j-1}` -/

section Cost

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

lemma k_le_A (hinp : inp.Valid j₀ V) : (k : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) :=
  le_trans (by exact_mod_cast hinp.k_le) (K_le_budgetA (k25_of_cutoff hinp.K_cutoff) hinp.j_le)

lemma one_le_A (hinp : inp.Valid j₀ V) : (1 : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
  have h2 := hinp.two_le_k
  have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact this.trans (k_le_A hinp)

lemma active_le_A (hinp : inp.Valid j₀ V) :
    (inp.activeEdges.card : ℝ) ≤ 601 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have := hinp.audience
  unfold C_aud at this
  exact this

/-- The recut of a layout asks at most `15 A_{j-1}` queries. -/
lemma recutLayout_cost_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2) {β : Type*}
    [DecidableEq β] (blk : Fin k → β) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hstepFrag : ∀ t ∈ steps, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out) :
    (recutCost (st.layout a).child.G (st.layout a).child.reader blk (listGrants steps) : ℝ) ≤
      15 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hG : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  rw [hG]
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  subst hsteps
  obtain ⟨-, -, -, hcov⟩ := layout_facts hrec
  exact recutCost_le_budget2 hinp.K_cutoff hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hdense blk
    (s :: rest) hrec.length_le hstepFrag (GrantsPW.ofSetCover hcov)

/-- The child's cap on held slots is at least `100`. -/
lemma hundred_le_divSlotCap (K j : ℕ) : 100 ≤ divSlotCap K j := by
  unfold divSlotCap
  have := Nat.one_le_pow (H_levels K + 1 - j) 100 (by norm_num)
  omega

/-- Three times the child's cap, plus three, is at most the call's cap. -/
lemma three_mul_succ_divSlotCap_le {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    3 * (divSlotCap K (j + 1) + 1) ≤ divSlotCap K j := by
  have h := divSlotCap_step (K := K) (j := j) hj
  have := hundred_le_divSlotCap K (j + 1)
  omega

/-- **The restoration of a layout on its recut grants asks at most `22300 A_{j-1}` queries**, when
the layout's own pieces are cut in block order and the children's accounts hold at most
`divSlotCap K (j + 1)` slots. -/
lemma settleRecut_cost_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2)
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hown : OwnShape K inp.j blk (st.layout a).placed) (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hk : 1 ≤ k) {pos : Fin k ≃ Fin k} (hcontig : ContigBlk (blk ∘ pos.symm))
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hshrink : ∀ t ∈ steps, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hstepFrag : ∀ t ∈ steps, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hElen : ∀ t ∈ steps, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) :
    ((restoreReadSum inp (keptHeld steps).length recut +
      (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
      22300 * GlobalComplexity.budgetA K (inp.j - 1) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  -- the grants of the recut layout satisfy the extended invariant
  have hpw := recut_grantsPW hst hrec hok
  have hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (st.layout a).placed l ++ (recut l ++ [])) := by
    obtain ⟨s, rest, hsteps, -⟩ := hrec.head
    subst hsteps
    exact grantsFrag2_of_shape hinp hdense (hst.child_valid a) (hst.child_j a) hGc hco hrec hshrink
      blk hstepFrag hok.2.2 hown hB hk hcontig hpw (exShape_nil hk pos)
  have hread := sum_titleReaders_le_of_frag2 hinp hfrag
  have hsum : ∑ l, (recut l).length * (titleReaders inp l).card ≤
      ∑ l, ((st.layout a).placed l ++ (recut l ++ [])).length * (titleReaders inp l).card := by
    refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ ?_
    simp
  have hsumR : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, ((st.layout a).placed l ++ (recut l ++ [])).length *
          (titleReaders inp l).card : ℕ) : ℝ) := by exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  -- the kept chart
  have hH : (keptHeld steps).length ≤ divSlotCap K (inp.j + 1) :=
    keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) hElen
  have hHk : (((keptHeld steps).length * k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans hdense (Nat.le_succ _))
    have h2 : divSlotCap K (inp.j + 1) ≤ divSlotCap K inp.j := by
      have := divSlotCap_step (K := K) (j := inp.j) hdense
      omega
    have h3 : (keptHeld steps).length * k ≤ 2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k (hH.trans h2)
      nlinarith
    have h3R : (((keptHeld steps).length * k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  nlinarith

end Cost

/-! ### The stages, and the audit -/

section Audit

variable {n K k : ℕ}

/-- **The guarantee of a returned outcome:** verified, satisfying the extended fragmentation
invariant at level `j`, and holding at most `divSlotCap K j` slots if it is an account. -/
def AuditPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (out : EnclosedLevelOutcome k) : Prop :=
  out.Sem C_w V inp ∧ DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j

/-- **The stages of the audit on recut grants**: the two lifts, the recut of both layouts, and the
restorations of the layout `first` and then of the other one. A left value is an outcome, a right
value hands the recut grants of both layouts on. -/
noncomputable def runDenseF1Core (inp : EnclosedLevelInput n K k) (ho : PrelimHandOff n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (steps : Fin 2 → List (ChildStep n K k)) :
    RWTree n (EnclosedLevelOutcome k ⊕ (Fin 2 → Fin k → List CakeSlot)) :=
  (liftRecordDiscrepancy inp (steps 0)).bind fun o₀ =>
    match o₀ with
    | some out => .pure (.inl out)
    | none => (liftRecordDiscrepancy inp (steps 1)).bind fun o₁ =>
      match o₁ with
      | some out => .pure (.inl out)
      | none => (runFin 2 fun a => recutLayout ho.st blk a (steps a)).bind fun recut =>
          (settleRecut inp ho.st ho.ext ho.stockOrd ho.first (steps ho.first)
              (recut ho.first)).bind fun r₁ =>
            match r₁ with
            | some out => .pure (.inl out)
            | none => (settleRecut inp ho.st ho.ext ho.stockOrd ho.first.rev (steps ho.first.rev)
                  (recut ho.first.rev)).map fun r₂ =>
                match r₂ with
                | some out => .inl out
                | none => .inr recut

/-- **The audit of a stopped pair on recut grants** (Sections F.1, F.5, G.3 and H.1). -/
noncomputable def runDenseF1Complete (inp : EnclosedLevelInput n K k) (ho : PrelimHandOff n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (steps : Fin 2 → List (ChildStep n K k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  (runDenseF1Core inp ho blk steps).bind fun r =>
    match r with
    | .inl out => .pure out
    | .inr recut => ho.handoff recut

/-- **What a failed lift tells the hand-off:** a layout whose last child found a discrepancy ends in
a tiny tail, after a continuation into it (`liftRecordDiscrepancy_or_tinyTail`). -/
def NoLift (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (steps : List (ChildStep n K k)) : Prop :=
  ∀ t, steps.getLast? = some t → ∀ D i₁ i₂, t.out = .discrepancy D i₁ i₂ →
    TinyTail V inp t.input.W_slot ∧ Penultimate steps t

/-- **What a failed restoration tells the hand-off:** the kept outcome of layout `a` fails the bank
bound or the checks `KeepOK`, in the call's measures, on the recut grants. -/
def KeepFails (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k))
    (recut : Fin k → List CakeSlot) : Prop :=
  ∀ t p, steps.getLast? = some t → keptProp t = some p →
    ¬ ((∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet p.held) +
        inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) p.held) ∧
      KeepOK V inp steps.length (intactGrants st a recut) p)

/-- What the stages guarantee: an outcome with `AuditPost`, or the recut grants of both layouts. -/
def CorePost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (ho : PrelimHandOff n K k)
    (steps : Fin 2 → List (ChildStep n K k)) :
    EnclosedLevelOutcome k ⊕ (Fin 2 → Fin k → List CakeSlot) → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr recut => ∀ a, RecutOK V ho.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp ho.st a (steps a) (recut a)

/-- **What we ask of the hand-off:** on the recut grants of both layouts, Section F.5 and the exits
of the preliminary stage return an outcome with `AuditPost`, within `(10/64)` of the level
budget. The hand-off may use that both lifts and both restorations failed. -/
def HandOffSpec (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (ho : PrelimHandOff n K k)
    (steps : Fin 2 → List (ChildStep n K k)) : Prop :=
  ∀ recut : Fin 2 → Fin k → List CakeSlot, (∀ a, RecutOK V ho.st blk a (steps a) (recut a) ∧
      NoLift V inp (steps a) ∧ KeepFails V inp ho.st a (steps a) (recut a)) →
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (ho.handoff recut)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The hypotheses on the children of both layouts. -/
structure ChildrenOK (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k)) : Prop where
  /-- The loop's records of both layouts (`OracleDenseLoop.runOneLayoutLoop_spec`). -/
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)
  /-- The children's grants satisfy the extended invariant at level `j + 1`. -/
  frag : ∀ a, ∀ t ∈ steps a, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
    (refineBlk inp.G (st.layout a).child.reader blk) t.out
  /-- The children's accounts hold at most `divSlotCap K (j + 1)` slots. -/
  Elen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
    acct.E.length ≤ divSlotCap K (inp.j + 1)
  /-- Fewer than `A_H` edges disappear along a layout (`runOneLayoutLoop_shrink`). -/
  shrink : ∀ a, ∀ t ∈ steps a, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
    GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)

/-- A lifted discrepancy has the guarantee of the audit. -/
lemma lift_post (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 3 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧ (o = none → NoLift V inp steps))
      (liftRecordDiscrepancy inp steps) := by
  have hkA := k_le_A hinp
  have hnone : RWTree.Spec V (fun o => o = none → NoLift V inp steps) (3 * k)
      (liftRecordDiscrepancy inp steps) := by
    by_cases h : NoLift V inp steps
    · refine (liftRecordDiscrepancy_spec (C_w := C_w) hinp hst a hrec).mono_post ?_
      intro _ _ _
      exact h
    · unfold NoLift at h
      push Not at h
      obtain ⟨t, ht, D, i₁, i₂, hout, hnot⟩ := h
      rcases liftRecordDiscrepancy_or_tinyTail hinp hst hext a hrec ht hout with hs | htt
      · exact hs.mono_post fun o ho hnone => by rw [hnone] at ho; cases ho
      · exact absurd htt.2 (hnot htt.1)
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (OracleDenseNarrowPay.spec_and_leaves
    (liftRecordDiscrepancy_spec hinp hst a hrec) (leaves_liftRecordDiscrepancy inp steps))
      hnone)).mono
    fun o q ⟨⟨⟨hsem, hsh⟩, hnl⟩, hq⟩ => ⟨?_, fun out hout => ?_, hnl⟩
  · have : (q : ℝ) ≤ 3 * k := by exact_mod_cast hq
    linarith
  · obtain ⟨hg, hE⟩ := hsh out hout
    refine ⟨hsem out hout, outFrag2_of_nil K inp.j inp.G inp.reader blk hg, fun acct kind h => ?_⟩
    rw [hE acct kind h]
    exact le_trans (by norm_num) (hundred_le_divSlotCap K inp.j)

/-- A restored layout has the guarantee of the audit. -/
lemma settle_post (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {ho : PrelimHandOff n K k} {β : Type*}
    [DecidableEq β] {blk : Fin k → β} (hho : ho.Valid j₀ V inp blk)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ ho.stockOrd.symm))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk ho.st steps)
    (a : Fin 2) {recut : Fin k → List CakeSlot} (hok : RecutOK V ho.st blk a (steps a) recut) :
    SpecDep V (fun r q => (q : ℝ) ≤ 22300 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, r = some out → AuditPost C_w V inp blk out) ∧
      (r = none → KeepFails V inp ho.st a (steps a) recut))
      (settleRecut inp ho.st ho.ext ho.stockOrd a (steps a) recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hho.st_valid
  have hcost := settleRecut_cost_le hinp hdense hst a (hho.coarse a) blk (hho.own a) hB hk
    hcontig (hch.record a) (hch.shrink a) (hch.frag a) (hch.Elen a) hok
  have hmain := settleRecut_spec hCw hinp hdense hst hho.ext_valid a (hho.reserve_le a) hk
    ho.stockOrd (hch.record a) hok.1
  have hnone : RWTree.Spec V (fun r => r = none → KeepFails V inp ho.st a (steps a) recut)
      (restoreReadSum inp (keptHeld (steps a)).length recut +
        (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp ho.st ho.ext ho.stockOrd a (steps a) recut) := by
    by_cases h : KeepFails V inp ho.st a (steps a) recut
    · refine hmain.mono_post ?_
      intro _ _ _
      exact h
    · unfold KeepFails at h
      push Not at h
      obtain ⟨t, p, ht, hp, hbank, hkeep⟩ := h
      have hR := recut_restoreHyp hCw hinp hst hho.ext_valid a (hho.reserve_le a) (hch.record a) ht
        hp (hok.1 t ht)
      have hh : keptHeld (steps a) = p.held := by
        unfold keptHeld; rw [ht]; dsimp only; rw [hp]
      rw [hh]
      unfold settleRecut
      rw [ht]
      dsimp only
      rw [hp]
      exact (restoreAndSettleOrd_isSome hinp hdense ho.stockOrd hR hbank hkeep).mono_post
        fun r hr hn => by rw [hn] at hr; cases hr
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and hmain hnone)).mono
    fun r q ⟨⟨hr, hkf⟩, hq⟩ => ⟨?_, fun out hout => ?_, hkf⟩
  · exact le_trans (by exact_mod_cast hq) hcost
  · obtain ⟨hsem, ⟨ex, hg, hex⟩, hE⟩ := hr out hout
    obtain ⟨s, rest, hsteps, -⟩ := (hch.record a).head
    have hrec' := hch.record a
    have hshr := hch.shrink a
    have hfr := hch.frag a
    have hpost := hok.2.2
    rw [hsteps] at hrec' hshr hfr hpost
    refine ⟨hsem, outFrag2_of_shape hinp hdense (hst.child_valid a) (hst.child_j a)
      (hst.child_frame a).2.2.2 (hho.coarse a) hrec' hshr blk hfr hpost (hho.own a) hB hk hcontig
      hsem ⟨ex, hg, hex⟩, fun acct kind h => ?_⟩
    have h1 := hE acct kind h
    have h2 : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
      keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
    have h3 := three_mul_succ_divSlotCap_le (K := K) hdense
    have h4 : 3 * ((keptHeld (steps a)).length + 1) ≤ 3 * (divSlotCap K (inp.j + 1) + 1) := by
      omega
    omega

lemma fin2_eq_or_rev (a b : Fin 2) : a = b ∨ a = b.rev := by
  fin_cases a <;> fin_cases b <;> decide

/-- **The stages of the audit.** Every outcome has the guarantee of the audit, and a hand-off
carries the recut grants of both layouts with their guarantees, within `45000 A_{j-1}` queries. -/
theorem runDenseF1Core_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {ho : PrelimHandOff n K k} {β : Type*}
    [DecidableEq β] {blk : Fin k → β} (hho : ho.Valid j₀ V inp blk)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ ho.stockOrd.symm))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk ho.st steps) :
    SpecDep V (fun r q => (q : ℝ) ≤ 45000 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      CorePost C_w V inp blk ho steps r) (runDenseF1Core inp ho blk steps) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hst := hho.st_valid
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V ho.st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout ho.st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r => RecutOK V ho.st blk a (steps a) r)
      (fun a => recutCost (ho.st.layout a).child.G (ho.st.layout a).child.reader blk
        (listGrants (steps a)))
      (fun a => recutLayout ho.st blk a (steps a)) (fun a => recutLayout_spec blk a (hch.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr, hq⟩ => ⟨?_, hr⟩
    have h0 := recutLayout_cost_le hinp hdense hst 0 blk (hch.record 0) (hch.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst 1 blk (hch.record 1) (hch.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (ho.st.layout a).child.G
        (ho.st.layout a).child.reader blk (listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    linarith
  have hext := hho.ext_valid
  unfold runDenseF1Core
  refine (lift_post hinp hst hext blk 0 (hch.record 0)).bind fun o₀ m₀ ⟨hm₀, ho₀, hn₀⟩ => ?_
  rcases o₀ with _ | out
  · refine (lift_post hinp hst hext blk 1 (hch.record 1)).bind fun o₁ m₁ ⟨hm₁, ho₁, hn₁⟩ => ?_
    rcases o₁ with _ | out
    · refine hrecut.bind fun recut m₂ ⟨hm₂, hok⟩ => ?_
      refine (settle_post hCw hinp hdense hho hB hcontig hch ho.first (hok ho.first)).bind
        fun r₁ m₃ ⟨hm₃, hr₁, hf₁⟩ => ?_
      rcases r₁ with _ | out
      · refine (settle_post hCw hinp hdense hho hB hcontig hch ho.first.rev
          (hok ho.first.rev)).map fun r₂ m₄ ⟨hm₄, hr₂, hf₂⟩ => ?_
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

/-- Query constant of the audit on recut grants. -/
noncomputable def C_w_f1c : ℝ := 200000

/-- `45000 A_{j-1}` fits `(20/64)` of the level budget for `C_w ≥ C_w_f1c`. -/
lemma core_fits (hCw : C_w_f1c ≤ C_w) (K j : ℕ) :
    45000 * GlobalComplexity.budgetA K (j - 1) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K j := by
  rw [levelWorkBudget_eq_budgetA]
  have hA := budgetA_nonneg' K (j - 1)
  have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
  unfold C_w_f1c at hCw
  have h1 : 200000 * GlobalComplexity.budgetA K (j - 1) ≤
      C_w * (128 : ℝ) ^ (j - 1) * GlobalComplexity.budgetA K (j - 1) := by
    have : (200000 : ℝ) ≤ C_w * (128 : ℝ) ^ (j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA
  linarith

/-- **The audit of a stopped pair on recut grants** (Sections F.1, F.5, G.3 and H.1). For
`C_w ≥ C_w_f1c`, every outcome of `runDenseF1Complete` is verified, its grants satisfy the extended
fragmentation invariant at level `j`, an account holds at most `divSlotCap K j` slots, and the audit
asks at most `(30/64) levelWorkBudget C_w K j` queries, when
* the hand-off of the preliminary stage is valid (`PrelimHandOff.Valid`), with the joint blocks
  intervals in the order `stockOrd` and at most `B_*` of them,
* the records of both layouts are valid, and their children satisfy the extended invariant and the
  bound on held slots at level `j + 1` (`ChildrenOK`),
* Section F.5 and the exits of the preliminary stage meet `HandOffSpec` on the recut grants. -/
theorem runDenseF1Complete_spec (hCw : C_w_f1c ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {ho : PrelimHandOff n K k} {β : Type*}
    [DecidableEq β] {blk : Fin k → β} (hho : ho.Valid j₀ V inp blk)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ ho.stockOrd.symm))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk ho.st steps)
    (hhand : HandOffSpec C_w V inp blk ho steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Sem C_w V inp ∧ DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
        ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j)
      (runDenseF1Complete inp ho blk steps) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f1c; norm_num) hCw
  have hfit := core_fits hCw K inp.j
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runDenseF1Complete
  refine (runDenseF1Core_spec hCw0 hinp hdense hho hB hcontig hch).bind fun r m₁ ⟨hm₁, hr⟩ => ?_
  rcases r with out | recut
  · obtain ⟨h1, h2, h3⟩ := (hr : AuditPost C_w V inp blk out)
    refine .pure ⟨?_, h1, h2, h3⟩
    push_cast
    linarith
  · refine (hhand recut hr).mono fun out m₂ ⟨hm₂, h1, h2, h3⟩ => ⟨?_, h1, h2, h3⟩
    push_cast
    linarith

end Audit

/-! ## Part 6: When the restoration keeps the child's outcome

We now check that the audit is not vacuous: in the regime of a significant tail, the restoration
on recut grants keeps the last child's outcome, so the stages never hand off. The pooled recut keeps
every child reader's value of every title's grants (`RecutOK`), and the transfer analysis of
`OracleDenseF1Transfer` needs nothing else of the children's grants. So `keepOK_cont` applies to the
recut grants as it stands, and the proof of `keepOK_tail` goes through for any grants with the
children's values (`keepOK_tail_cg`). With the bank bound, the restoration then returns an outcome
(`settleRecut_isSome_cont`, `settleRecut_isSome_tail`), and so do the stages
(`runDenseF1Core_isLeft`). -/

section Coverage

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **Keeping a tiny tail on any grants with the children's values.** As `keepOK_tail`, for grants
`cg` of the children's titles that every child reader values as the record's grants. -/
theorem keepOK_tail_cg (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a cg t.input.W_slot δ) :
    KeepOK V inp steps.length (intactGrants st a cg) (tailProp t D) := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child
  have hF := lastFacts hrec ht
  have hcj := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hcarve := tail_carved hinp hrec ht hout
  obtain ⟨-, pre, s, g, G', M', newA, hsplit, -, -, -, -⟩ := hpen
  have hch := entrance_chain hrec hsplit
  rw [hcj] at hch
  have hgsub : t.input.G.edges ⊆ inp.G.edges := by rw [← hGc]; exact hch.graph_sub
  have hclosed : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ t.input.G.edges →
      (gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1)) *
          (V (c.reader i)).val t.input.W_slot.toSet ≤
        chainScore V c.reader c.A_mod (pre ++ [s]) i (t.input.M₀ i) -
          chainScore V c.reader c.A_mod (pre ++ [s]) i b :=
    fun i b hb hb' => hch.closed i b (by rw [hGc]; exact hb) hb'
  have hlg : ∀ x, (listGrants steps x).Pairwise fun S T => Disjoint S.toSet T.toSet := fun x =>
    (GrantsPW.ofSetCover hF.cover).pw x
  have hsc : ∀ i x, (i, x) ∈ inp.G.edges →
      childSc V inp ext a cg (rch st a i) i x =
        chainScore V c.reader c.A_mod (pre ++ [s]) i x :=
    fun i x hix => childSc_eq_chain hst hext a (pre ++ [s])
      (fun i x hix' => by
        rw [hval i x hix', ← listGrants_val hlg, tail_val hsplit hout hlg _ x]) hix
  have hμT : ∀ i, (V (c.reader i)).val t.input.W_slot.toSet =
      inp.mval V (rch st a i) t.input.W_slot.toSet := by
    intro i; unfold EnclosedLevelInput.mval; rw [reader_rch hst a i]
  have hWW : t.input.W_slot.toSet ⊆ c.W_slot.toSet := by
    have h := hF.cover
    rw [hout] at h
    have := h.rest_subset
    simpa [outRest] using this
  set u := u_cont_tol TK.T_trial K k (inp.j + 1)
  set γ := gamma_margin K (inp.j + 1)
  set ε := eps_g_tol TK.T_trial k
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 0 ≤ γ - u := by linarith [hlev.γ_ge]
  have hγu20 : γ - u ≤ 20 := by linarith [hlev.γ_lt, hlev.u_nonneg]
  have hM : ∀ i, (i, t.input.M₀ i) ∈ inp.G.edges := fun i => hgsub (hF.valid.matching i)
  have hunc : ∀ i, listVal (V (inp.reader i)) (ext.debits a i (t.input.M₀ i)) <
      4 * inp.mval V i c.W_slot.toSet := by
    intro i
    obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
    have h0 : 0 ≤ chainScore V c.reader c.A_mod (pre ++ [s]) i x₀ := by
      unfold chainScore
      rw [hext.child_table a i x₀ hx₀, hdeb]
      simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
      exact listVal_nonneg _ _
    have hge := final_matched_ge (G := inp.G) (G' := t.input.G) (M' := t.input.M₀) hγu hu1 _
      ((V (c.reader i)).val_nonneg t.input.W_slot.toSet) (fun l hl => hch.open_le i l hl)
      (fun b hb hb' => hclosed i b hb hb') hx₀ h0
    refine unclipped_of_chain hinp hext a (rch st a i) i (t.input.M₀ i) (hcgW _) ?_ ?_
    · rw [hsc i _ (hM i)]
      have hTle : inp.mval V (rch st a i) t.input.W_slot.toSet ≤
          inp.mval V (rch st a i) c.W_slot.toSet := mval_mono _ hWW
      rw [hμT] at hge
      linarith
    · have h1 := (hreg.small i).dsum_le hext (hM i)
      have h2 := (hreg.small i).slot
      have h3 := hreg.below_F i
      linarith
  have hev : ∀ i, TK.wslotEffVal (V (inp.reader i)) (carveE (k := k) t.input.W_slot D) =
      inp.mval V i t.input.W_slot.toSet := fun i => effVal_carve hcarve _
  refine ⟨⟨fun i l hil => ?_, fun i b hb hb' => ⟨t.input.M₀ i, hF.valid.matching i, ?_⟩⟩, ?_⟩
  · -- the shortfall of the account
    show (inp.score V (intactGrants st a cg) i l +
        TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) l) -
      (inp.score V (intactGrants st a cg) i (t.input.M₀ i) +
        TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) (t.input.M₀ i)) ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) *
        TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
    rw [refundVal_carve, refundVal_carve, hev]
    have hil' : (i, l) ∈ inp.G.edges := hgsub hil
    have hc := hch.open_le i l hil
    rw [← hsc i l hil', ← hsc i _ (hM i), hμT] at hc
    have h := parent_gap_of_child hinp hext a hpw (rch st a i) i hil' (hM i) (hunc i)
      hlev.u_nonneg t.input.W_slot hc
    have he := (hreg.small i).cmpErr_le hext hil' (hM i)
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hTv := mval_nonneg (V := V) (inp := inp) i t.input.W_slot.toSet
    have hud : u * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 1 * δ i :=
      mul_le_mul hu1 htd (abs_nonneg _) zero_le_one
    have h1 : cmpErr V inp ext a cg (rch st a i) i l (t.input.M₀ i) +
        u * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 32 * δ i := by
      have := (hreg.small i).δ_nonneg; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have h3 := mul_le_mul_of_nonneg_right (u_child_add_le hinp hdense) hTv
    nlinarith
  · -- the guards of the closed comparisons
    show leadCoef K k inp.j * inp.mval V i (TK.wslotSet (carveE t.input.W_slot D)) ≤
      inp.score V (intactGrants st a cg) i (t.input.M₀ i) - inp.score V (intactGrants st a cg) i b
    rw [wslotSet_carve hcarve]
    have hc := hclosed i b hb hb'
    rw [← hsc i _ (hM i), ← hsc i b hb, hμT] at hc
    have h := parent_lead_of_child hinp hext a hpw (rch st a i) i (hM i) hb (hunc i) hγu
      t.input.W_slot hc
    have he := (hreg.small i).cmpErr_le hext hb (hM i)
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hTv := mval_nonneg (V := V) (inp := inp) i t.input.W_slot.toSet
    have hud : (γ - u) * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 20 * δ i :=
      mul_le_mul hγu20 htd (abs_nonneg _) (by norm_num)
    have h1 : cmpErr V inp ext a cg (rch st a i) i b (t.input.M₀ i) +
        (γ - u) * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have hlc : leadCoef K k inp.j ≤ γ - u - ε / 2 := by
      unfold leadCoef; linarith [hlev.u_le_a]
    have h3 := mul_le_mul_of_nonneg_right hlc hTv
    nlinarith
  · exact chooseKind_carve_isSome hst a hrec ht hout hcarve _

/-- The recut grants, read with the layout's placed pieces, keep the facts that the transfer
analysis needs: disjoint pieces, grants inside the child's slot, and the children's values. -/
lemma recut_transfer_facts (hst : st.Valid j₀ V inp) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {a : Fin 2} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) :
    (∀ x, (intactGrants st a recut x).Pairwise fun S T => Disjoint S.toSet T.toSet) ∧
    (∀ x, TK.slotListSet (recut x) ⊆ (st.layout a).child.W_slot.toSet) ∧
    (∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (recut x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x)) := by
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  obtain ⟨t, ht⟩ : ∃ t, steps.getLast? = some t := by
    rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    exact ⟨_, rfl⟩
  have hpw := recut_grantsPW hst hrec hok
  refine ⟨fun x => ?_, fun x => (hok.1 t ht).grant_subset x, fun i x hix => ?_⟩
  · have := hpw.pw x
    simpa [intactGrants] using this
  · exact hok.2.1 i x (by rw [hGc]; exact hix)

/-- **Coverage of the restoration of a continuation on recut grants.** In the regime of a
significant tail, with the bank bound on the tail and the layout's reserve, `settleRecut` returns
an outcome. -/
theorem settleRecut_isSome_cont (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) (pos : Fin k ≃ Fin k) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a recut T δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i T.toSet + inp.mval V i (optSet (layReserve st a))) ≤
      inp.mval V i T.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadSum inp (keptHeld steps).length recut + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext pos a steps recut) := by
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  have hkeep := keepOK_cont hinp hdense hst hext a hrec ht hout hpw hcgW hval hfree hreg
  have hp : keptProp t = some (.cont T G' M') := by simp [keptProp, hout]
  have hR := recut_restoreHyp hCw hinp hst hext a hres hrec ht hp (hok.1 t ht)
  have hh : keptHeld steps = [plainSlot T] := by
    unfold keptHeld; rw [ht]; dsimp only; rw [hp]; rfl
  rw [hh]
  unfold settleRecut
  rw [ht]
  dsimp only
  rw [hp]
  refine restoreAndSettleOrd_isSome hinp hdense pos hR (fun i => ?_) hkeep
  show ypow k 2000 * (inp.mval V i (TK.wslotSet [plainSlot (k := k) T]) +
      inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) [plainSlot T]
  rw [wslotSet_plain, OracleDenseG3Restore.effVal_plain]
  exact hbank i

/-- **Coverage of the restoration of a tiny tail on recut grants.** In the regime of a significant
tail, with the bank bound on the tail and the layout's reserve, `settleRecut` returns an
outcome. -/
theorem settleRecut_isSome_tail (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) (pos : Fin k ≃ Fin k) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a recut t.input.W_slot δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i t.input.W_slot.toSet +
      inp.mval V i (optSet (layReserve st a))) ≤ inp.mval V i t.input.W_slot.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadSum inp (keptHeld steps).length recut + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext pos a steps recut) := by
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  have hcarve := tail_carved hinp hrec ht hout
  have hkeep := keepOK_tail_cg hinp hdense hst hext a hrec ht hout hpen hpw hcgW hval hfree hreg
  have hp : keptProp t = some (tailProp t D) := by simp [keptProp, hout]
  have hR := recut_restoreHyp hCw hinp hst hext a hres hrec ht hp (hok.1 t ht)
  have hh : keptHeld steps = carveE t.input.W_slot D := by
    unfold keptHeld; rw [ht]; dsimp only; rw [hp]; rfl
  rw [hh]
  unfold settleRecut
  rw [ht]
  dsimp only
  rw [hp]
  refine restoreAndSettleOrd_isSome hinp hdense pos hR (fun i => ?_) hkeep
  show ypow k 2000 * (inp.mval V i (TK.wslotSet (carveE t.input.W_slot D)) +
      inp.mval V i (optSet (layReserve st a))) ≤
    TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
  rw [wslotSet_carve hcarve, effVal_carve hcarve]
  exact hbank i

/-- **The stages keep a layout that the restoration keeps.** If, for every recut that meets
`RecutOK`, the restoration of the layout `first` returns an outcome (as in the regimes of
`settleRecut_isSome_cont` and `settleRecut_isSome_tail`), the stages never hand off. -/
theorem runDenseF1Core_isLeft (hinp : inp.Valid j₀ V) {ho : PrelimHandOff n K k} {β : Type*}
    [DecidableEq β] {blk : Fin k → β} (hst : ho.st.Valid j₀ V inp)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hrec : ∀ a, LayoutRecord.Valid C_w j₀ V inp (ho.st.layout a).child (steps a)) {Q : ℕ}
    (hsome : ∀ recut, RecutOK V ho.st blk ho.first (steps ho.first) recut →
      RWTree.Spec V (fun res => res.isSome) Q
        (settleRecut inp ho.st ho.ext ho.stockOrd ho.first (steps ho.first) recut)) :
    SpecDep V (fun r _ => r.isLeft) (runDenseF1Core inp ho blk steps) := by
  have hrecut := spec_runFin (V := V) 2 (fun a r => RecutOK V ho.st blk a (steps a) r)
    (fun a => recutCost (ho.st.layout a).child.G (ho.st.layout a).child.reader blk
      (listGrants (steps a)))
    (fun a => recutLayout ho.st blk a (steps a)) (fun a => recutLayout_spec blk a (hrec a))
  unfold runDenseF1Core
  refine (SpecDep.of_spec (liftRecordDiscrepancy_spec (C_w := C_w) hinp hst 0 (hrec 0))).bind
    fun o₀ _ _ => ?_
  rcases o₀ with _ | out
  · refine (SpecDep.of_spec (liftRecordDiscrepancy_spec (C_w := C_w) hinp hst 1 (hrec 1))).bind
      fun o₁ _ _ => ?_
    rcases o₁ with _ | out
    · refine (SpecDep.of_spec hrecut).bind fun recut _ ⟨hok, _⟩ => ?_
      refine (SpecDep.of_spec (hsome (recut ho.first) (hok ho.first))).bind
        fun r₁ _ ⟨hr₁, _⟩ => ?_
      rcases r₁ with _ | out
      · cases hr₁
      · exact .pure rfl
    · exact .pure rfl
  · exact .pure rfl

end Coverage

/-! ## Part 7: Keeping a child's unspent account

When the last child returned an unspent account `(E, G', M)`, we want the restoration on recut
grants to keep it, as Part 6 does for a tail. The child's account bounds every comparison of `G'`
with its refunds, and guards every comparison it pruned, in the child's readers. We first collect
what this says in the child's model, row by row (`acct_model`). The matched title is worth at least
minus the held chart, and every comparison of the call's graph outside `G'` trails some title of
`G'` by `(γ - u)` times the held chart: the child guards the comparisons of its own entrance, and an
earlier continuation guards the rest, by at least as much, since the last child's grants to the
pruned title fit beside the held chart in the tail. Then Lemma F.1 moves the bounds to the call's
measures (`keepOK_div_cg`). The refund integrals and the effective value move with the
discrepancies of the held slots (`wsum_transfer`). A guard whose title has a clipped debit is
replaced by the matched title, which leads by at least as much. -/

section AcctModel

variable {k : ℕ}

/-- **The child's account in its own model**, for one row. `X` is the child's final score, `Xp` its
score before the last child's grants `g`, `rf` and `ev` the refunds and the effective value, and
`μE`, `μT` the values of the held chart and of the last child's slot. `inD`, `inT` and `inG` are
the comparisons of the account's graph, of the last child's entrance graph and of the call's
graph. -/
lemma acct_model {X Xp g rf : Fin k → ℝ} {ev μE μT a' γ u : ℝ}
    {inD inT inG : Fin k → Prop} {m m₀ x₀ : Fin k}
    (hX : ∀ l, X l = Xp l + g l) (hg : ∀ l, 0 ≤ g l) (hrf : ∀ l, 0 ≤ rf l) (hev : 0 ≤ ev)
    (hrfev : ∀ l, rf l + ev ≤ μE) (hgE : ∀ l, g l + μE ≤ μT) (hμE : 0 ≤ μE)
    (ha' : a' ≤ 1) (hγu : 1 ≤ γ - u) (hu : 0 ≤ u) (hm₀ : inT m₀)
    (hC1 : ∀ l, inD l → (X l + rf l) - (X m + rf m) ≤ a' * ev)
    (hC2 : ∀ b, inT b → ¬ inD b → ∃ w, inD w ∧ γ * μE ≤ X w - X b)
    (hC3 : ∀ b, inG b → ¬ inT b → (γ - u) * μT ≤ Xp m₀ - Xp b)
    (hx₀ : inG x₀) (hXp₀ : 0 ≤ Xp x₀) :
    -μE ≤ X m ∧ ∀ b, inG b → ¬ inD b → ∃ w, inD w ∧ (γ - u) * μE ≤ X w - X b := by
  have hμT : μE ≤ μT := by have := hgE m₀; have := hg m₀; linarith
  have hγ : 1 ≤ γ := by linarith
  -- a title of the entrance graph with a nonnegative score bounds the matched title below
  have hD0 : ∀ y, inT y → 0 ≤ X y → -μE ≤ X m := by
    intro y hy hXy
    by_cases hyD : inD y
    · have h1 := hC1 y hyD
      have h2 := hrfev m
      have h3 := hrf y
      have : a' * ev ≤ ev := mul_le_of_le_one_left hev ha'
      linarith
    · obtain ⟨w, hw, hlead⟩ := hC2 y hy hyD
      have h1 := hC1 w hw
      have h2 := hrfev m
      have h3 := hrf w
      have : a' * ev ≤ ev := mul_le_of_le_one_left hev ha'
      have : μE ≤ γ * μE := le_mul_of_one_le_left hμE hγ
      linarith
  have hlow : -μE ≤ X m := by
    by_cases hx₀T : inT x₀
    · exact hD0 x₀ hx₀T (by rw [hX]; linarith [hg x₀])
    · have h1 := hC3 x₀ hx₀ hx₀T
      have h2 : 0 ≤ (γ - u) * μT := mul_nonneg (by linarith) (le_trans hμE hμT)
      exact hD0 m₀ hm₀ (by rw [hX]; linarith [hg m₀])
  refine ⟨hlow, fun b hb hbD => ?_⟩
  by_cases hbT : inT b
  · obtain ⟨w, hw, hlead⟩ := hC2 b hbT hbD
    refine ⟨w, hw, le_trans ?_ hlead⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hμE
  · have h1 := hC3 b hb hbT
    have hlead₀ : (γ - u) * μE ≤ X m₀ - X b := by
      rw [hX, hX]
      have h2 := hgE b
      have h3 := hg m₀
      have h4 : (γ - u - 1) * μE ≤ (γ - u - 1) * μT := mul_le_mul_of_nonneg_left hμT (by linarith)
      nlinarith
    by_cases hm₀D : inD m₀
    · exact ⟨m₀, hm₀D, hlead₀⟩
    · obtain ⟨w, hw, hlead⟩ := hC2 m₀ hm₀ hm₀D
      refine ⟨w, hw, ?_⟩
      have : 0 ≤ γ * μE := mul_nonneg (by linarith) hμE
      linarith

/-- **A clipped guard.** If the guard `w` of `b` is worth less than minus the child's slot, the
matched title leads `b` by as much as `w` does. -/
lemma clipped_guard {Xm Xw Xb μE μW c : ℝ} (hlow : -μE ≤ Xm) (hEW : μE ≤ μW)
    (hlead : c * μE ≤ Xw - Xb) (hclip : Xw < -μW) : c * μE ≤ Xm - Xb := by
  linarith

end AcctModel

/-! ### Lemma F.1 for the held chart, and the chain at the last child -/

section AcctTransfer

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **Lemma F.1 on a held chart.** Weights in `[0, 1]` on the slots of a held chart move from row
`r` to row `i` with the discrepancies of the slots. This covers the refund integrals and the
effective value. -/
lemma wsum_transfer (hinp : inp.Valid j₀ V) (r i : Fin k) (c : TK.WeightedSlot (Fin k) → ℝ) :
    ∀ (E : List (TK.WeightedSlot (Fin k))), (∀ e ∈ E, 0 ≤ c e ∧ c e ≤ 1) →
      |(E.map fun e => c e * inp.mval V i e.slot.toSet).sum -
          inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet *
            (E.map fun e => c e * inp.mval V r e.slot.toSet).sum| ≤
        inp.mval V i inp.W_slot.toSet * dsum V inp r i (E.map TK.WeightedSlot.slot)
  | [], _ => by simp [dsum]
  | e :: E, hc => by
      have ih := wsum_transfer hinp r i c E fun e' he' => hc e' (List.mem_cons_of_mem _ he')
      have hce := hc e List.mem_cons_self
      have hs := scale_slot hinp r i e.slot
      have hw : 0 ≤ inp.mval V i inp.W_slot.toSet := (hinp.mval_pos i).le
      simp only [List.map_cons, List.sum_cons, dsum] at ih ⊢
      generalize (E.map fun e => c e * inp.mval V i e.slot.toSet).sum = Sv at ih ⊢
      generalize (E.map fun e => c e * inp.mval V r e.slot.toSet).sum = Sμ at ih ⊢
      generalize (List.map (fun S => |disc V inp r i [S]|) (E.map TK.WeightedSlot.slot)).sum = ds
        at ih ⊢
      set w := inp.mval V i inp.W_slot.toSet
      set ρ := w / inp.mval V r inp.W_slot.toSet
      set d := disc V inp r i [e.slot]
      have key : c e * inp.mval V i e.slot.toSet + Sv - ρ * (c e * inp.mval V r e.slot.toSet + Sμ) =
          -(c e * (w * d)) + (Sv - ρ * Sμ) := by
        have : ρ * (c e * inp.mval V r e.slot.toSet) = c e * (ρ * inp.mval V r e.slot.toSet) := by
          ring
        rw [mul_add, this, hs]
        ring
      rw [key]
      have h1 : |-(c e * (w * d))| ≤ w * |d| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hce.1, abs_of_nonneg hw]
        calc c e * (w * |d|) ≤ 1 * (w * |d|) :=
              mul_le_mul_of_nonneg_right hce.2 (mul_nonneg hw (abs_nonneg d))
          _ = w * |d| := one_mul _
      calc |-(c e * (w * d)) + (Sv - ρ * Sμ)| ≤ |-(c e * (w * d))| + |Sv - ρ * Sμ| :=
            abs_add_le _ _
        _ ≤ w * |d| + w * ds := add_le_add h1 ih
        _ = w * (|d| + ds) := by ring

/-- A refund and the effective value of a held chart together are at most its value. -/
lemma refund_add_effVal_le {E : List (TK.WeightedSlot (Fin k))}
    (hnn : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    (v : CakeValuation) (l : Fin k) :
    TK.wslotRefundVal v E l + TK.wslotEffVal v E ≤ v.val (TK.wslotSet E) := by
  have hset : v.val (TK.wslotSet E) = (E.map fun e => v.val e.slot.toSet).sum := by
    unfold TK.wslotSet
    rw [val_slotListSet_of_pw v hpw, List.map_map]; rfl
  rw [hset]
  unfold TK.wslotRefundVal TK.wslotEffVal
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun e he => ?_
  have h1 : e.refund l ≤ ∑ l', e.refund l' :=
    Finset.single_le_sum (fun l' _ => hnn e he l') (Finset.mem_univ l)
  have h2 : e.refund l + TK.wslotResidual e ≤ 1 := by unfold TK.wslotResidual; linarith
  have h3 := v.val_nonneg e.slot.toSet
  nlinarith

/-- The grants of a title and the held pieces of a cover fit in the covered set. -/
lemma setCover_val_le {X : Set ℝ} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SetCover X g rest) (v : CakeValuation) (b : Fin k) :
    v.val (TK.slotListSet (g b)) + v.val (TK.slotListSet rest) ≤ v.val X := by
  rw [← v.val_union_disjoint (h.grants_rest_disj b) (TK.measurableSet_slotListSet _)]
  exact v.val_mono (Set.union_subset (h.grant_subset b) h.rest_subset)

/-- **The chain at the last child.** The last child's table is the chained score of the steps
before it, and every comparison that an earlier continuation closed trails the last child's
entrance matching by `(γ - u)` times the value of the last child's slot. -/
theorem last_chain {start : EnclosedLevelInput n K k} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp start steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) :
    ∃ pre, steps = pre ++ [t] ∧
      (∀ i l, (i, l) ∈ t.input.G.edges →
        t.input.A_mod i l = chainScore V start.reader start.A_mod pre i l) ∧
      ∀ i b, (i, b) ∈ start.G.edges → (i, b) ∉ t.input.G.edges →
        (gamma_margin K start.j - u_cont_tol TK.T_trial K k start.j) *
            (V (start.reader i)).val t.input.W_slot.toSet ≤
          chainScore V start.reader start.A_mod pre i (t.input.M₀ i) -
            chainScore V start.reader start.A_mod pre i b := by
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  have hch : FeedsChain steps := by
    rw [hsteps]; exact feedsChain_of_indexed _ (hsteps ▸ hrec.chained)
  by_cases h2 : 2 ≤ steps.length
  · obtain ⟨pre, s', hsplit, -⟩ := exists_penultimate steps hch t ht h2
    have hc := entrance_chain hrec hsplit
    refine ⟨pre ++ [s'], by rw [hsplit]; simp, hc.table, fun i b hb hb' => hc.closed i b hb hb'⟩
  · have hrest : rest = [] := by
      rcases rest with _ | ⟨x, rest⟩
      · rfl
      · rw [hsteps] at h2; simp at h2
    subst hrest
    rw [hsteps] at ht
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    subst ht
    refine ⟨[], by rw [hsteps]; rfl, fun i l _ => ?_, fun i b hb hb' => ?_⟩
    · simp [chainScore, listVal, hs0]
    · rw [hs0] at hb'
      exact absurd hb hb'

end AcctTransfer

/-! ### Keeping a child's account in the call's measures -/

section AcctKeep

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **The regime of a significant account** (Section F.5). In every row, the pieces of the
comparisons and the child's slot have discrepancies at most `δ_i` (`RowSmall`), and so do the held
slots, in total and as one set. The discrepancies are below `F / 7`. The compression error and
`32 v_i(W) δ_i` fit half the division tolerance of the row's effective value, and `ε_g / 2` of the
row's value of the held chart. The kind is chosen again on the call's readings, and we ask that it
exists. -/
structure AcctRegime (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (acct : EnclosedAccount k) (δ : Fin k → ℝ) : Prop where
  small : ∀ i, RowSmall V inp st ext a cg (st.layout a).child.W_slot i (δ i)
  held : ∀ i, dsum V inp (rch st a i) i (acct.E.map TK.WeightedSlot.slot) ≤ δ i
  heldSet : ∀ i, |disc V inp (rch st a i) i (acct.E.map TK.WeightedSlot.slot)| ≤ δ i
  below_F : ∀ i, 7 * δ i < F_slot k
  fits_div : ∀ i, st.bErr i + 15 * inp.mval V i inp.W_slot.toSet * δ i ≤
    a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader i)) acct.E
  fits_lead : ∀ i, st.bErr i + 32 * inp.mval V i inp.W_slot.toSet * δ i ≤
    eps_g_tol TK.T_trial k / 2 * inp.mval V i (TK.wslotSet acct.E)
  kind : (chooseKind acct.G_div (fun i => TK.wslotEffVal (V (inp.reader i)) acct.E)
    (fun i => TK.wslotStatInt (V (inp.reader i)) acct.E)).isSome

/-- **Keeping a child's account** (Sections F.1, F.5 and G.3). A layout whose last child returned
an unspent account, read on any grants `cg` with the children's values, meets the checks `KeepOK`
of the restoration in the regime of a significant account. -/
theorem keepOK_div_cg (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : AcctRegime V inp st ext a cg acct δ) :
    KeepOK V inp steps.length (intactGrants st a cg)
      (.div acct.E acct.G_div acct.M_acct kind) := by
  have hlev := childLevel hinp hdense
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
  have hcovA : SetCover c.W_slot.toSet (listGrants steps) (E.map TK.WeightedSlot.slot) := by
    have := hF.cover; rw [hout] at this; exact this
  have hEsub : TK.wslotSet E ⊆ c.W_slot.toSet := hcovA.rest_subset
  have hlg : ∀ x, (acct.grants x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  set γ := gamma_margin K (inp.j + 1) with hγdef
  set u := u_cont_tol TK.T_trial K k (inp.j + 1) with hudef
  set a' := a_tol TK.A_trial k (inp.j + 1) / k with ha'def
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 1 ≤ γ - u := by have := hlev.γ_ge; linarith
  have hγu20 : γ - u ≤ 20 := by linarith [hlev.γ_lt, hlev.u_nonneg]
  -- the child's final score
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
  have hGT : t.input.G.edges ⊆ inp.G.edges := by have := hF.graph; rwa [hGc] at this
  have hDT : G'.edges ⊆ t.input.G.edges := hV.G_div_sub
  have hMD : ∀ i, (i, M i) ∈ G'.edges := hV.matching
  have hM₀ : ∀ i, (i, t.input.M₀ i) ∈ t.input.G.edges := hF.valid.matching
  have hHeld : HeldOK K inp.j E := by
    refine ⟨hV.refund_nonneg, hV.residual_floor, hV.stat_mem, ?_⟩
    have := hV.refund_titles
    rw [refundTitles_eq, hF.level, hcj] at this
    exact this
  -- the child's account in its own measures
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
  have hmodel : ∀ i, -(V (c.reader i)).val (TK.wslotSet E) ≤
        chainScore V c.reader c.A_mod steps i (M i) ∧
      ∀ b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges → ∃ w, (i, w) ∈ G'.edges ∧
        (γ - u) * (V (c.reader i)).val (TK.wslotSet E) ≤
          chainScore V c.reader c.A_mod steps i w - chainScore V c.reader c.A_mod steps i b := by
    intro i
    obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
    refine acct_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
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
      (hM₀ i) (fun l hl => hC1 i l hl) (fun b hb hbD => ?_) (fun b hb hbT => ?_) hx₀ ?_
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
  -- the transfer to the call's measures
  have hsc : ∀ i x, (i, x) ∈ inp.G.edges →
      childSc V inp ext a cg (rch st a i) i x = chainScore V c.reader c.A_mod steps i x :=
    fun i x hix => childSc_eq_chain hst hext a steps hval hix
  have hμ : ∀ i (S : Set ℝ), inp.mval V (rch st a i) S = (V (c.reader i)).val S := by
    intro i S; unfold EnclosedLevelInput.mval; rw [reader_rch hst a i]
  have hEW : ∀ i, (V (c.reader i)).val (TK.wslotSet E) ≤ (V (c.reader i)).val c.W_slot.toSet :=
    fun i => (V _).val_mono hEsub
  have hd : ∀ i x, (i, x) ∈ inp.G.edges → 2 * |disc V inp (rch st a i) i [c.W_slot]| +
      dsum V inp (rch st a i) i (ext.debits a i x) < F_slot k := by
    intro i x hx
    have h1 := (hreg.small i).dsum_le hext hx
    have h2 := (hreg.small i).slot
    have h3 := hreg.below_F i
    linarith
  have hunc : ∀ i x, (i, x) ∈ inp.G.edges →
      -(V (c.reader i)).val c.W_slot.toSet ≤ chainScore V c.reader c.A_mod steps i x →
      listVal (V (inp.reader i)) (ext.debits a i x) < 4 * inp.mval V i c.W_slot.toSet := by
    intro i x hx hlow
    refine unclipped_of_chain hinp hext a (rch st a i) i x (hcgW x) ?_ (hd i x hx)
    rw [hsc i x hx, hμ]
    exact hlow
  have hMunc : ∀ i, listVal (V (inp.reader i)) (ext.debits a i (M i)) <
      4 * inp.mval V i c.W_slot.toSet := fun i =>
    hunc i (M i) (hGT (hDT (hMD i))) (le_trans (neg_le_neg (hEW i)) (hmodel i).1)
  -- refunds and the effective value in the call's measures
  have hrf01 : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l ∧ e.refund l ≤ 1 := by
    intro e he l
    refine ⟨hHeld.refund_nonneg e he l, ?_⟩
    have h1 : e.refund l ≤ ∑ l', e.refund l' :=
      Finset.single_le_sum (fun l' _ => hHeld.refund_nonneg e he l') (Finset.mem_univ l)
    have h2 := held_residual_pos hHeld hk e he
    unfold TK.wslotResidual at h2
    linarith
  have hres01 : ∀ e ∈ E, 0 ≤ TK.wslotResidual e ∧ TK.wslotResidual e ≤ 1 :=
    fun e he => ⟨(held_residual_pos hHeld hk e he).le, residual_le_one (hHeld.refund_nonneg e he)⟩
  have hrfT : ∀ i l, |TK.wslotRefundVal (V (inp.reader i)) E l -
      inp.mval V i inp.W_slot.toSet / inp.mval V (rch st a i) inp.W_slot.toSet *
        TK.wslotRefundVal (V (c.reader i)) E l| ≤
      inp.mval V i inp.W_slot.toSet * dsum V inp (rch st a i) i (E.map TK.WeightedSlot.slot) := by
    intro i l
    have h := wsum_transfer hinp (rch st a i) i (fun e => e.refund l) E fun e he => hrf01 e he l
    have e : ∀ S, (V (c.reader i)).val S = inp.mval V (rch st a i) S := fun S => (hμ i S).symm
    unfold TK.wslotRefundVal
    simp only [e]
    exact h
  have hevT : ∀ i, |TK.wslotEffVal (V (inp.reader i)) E -
      inp.mval V i inp.W_slot.toSet / inp.mval V (rch st a i) inp.W_slot.toSet *
        TK.wslotEffVal (V (c.reader i)) E| ≤
      inp.mval V i inp.W_slot.toSet * dsum V inp (rch st a i) i (E.map TK.WeightedSlot.slot) := by
    intro i
    have h := wsum_transfer hinp (rch st a i) i (fun e => TK.wslotResidual e) E hres01
    have e : ∀ S, (V (c.reader i)).val S = inp.mval V (rch st a i) S := fun S => (hμ i S).symm
    unfold TK.wslotEffVal
    simp only [e]
    exact h
  have ha_succ : a' = a_tol TK.A_trial k inp.j / k / 8 := by
    rw [ha'def, a_tol_succ_eq hinp]; ring
  have haj : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hlc : leadCoef K k inp.j ≤ γ - u - eps_g_tol TK.T_trial k / 2 := by
    unfold leadCoef; linarith [hlev.u_le_a]
  -- a guard with an unclipped title transfers
  have hguard : ∀ i b w, (i, b) ∈ inp.G.edges → (i, w) ∈ inp.G.edges →
      listVal (V (inp.reader i)) (ext.debits a i w) < 4 * inp.mval V i c.W_slot.toSet →
      (γ - u) * (V (c.reader i)).val (TK.wslotSet E) ≤
        chainScore V c.reader c.A_mod steps i w - chainScore V c.reader c.A_mod steps i b →
      leadCoef K k inp.j * inp.mval V i (TK.wslotSet E) ≤
        inp.score V (intactGrants st a cg) i w - inp.score V (intactGrants st a cg) i b := by
    intro i b w hb hw hwunc hlead
    have hgap := parent_gap_le hinp hext a hpw (rch st a i) i hb hw hwunc
    rw [hsc i b hb, hsc i w hw] at hgap
    have hset := set_transfer hinp (rch st a i) i (E.map TK.WeightedSlot.slot)
    have hE' : TK.slotListSet (E.map TK.WeightedSlot.slot) = TK.wslotSet E := rfl
    rw [hE'] at hset
    have he := (hreg.small i).cmpErr_le hext hb hw
    have hdE := hreg.heldSet i
    have hfit := hreg.fits_lead i
    have hw0 := (hinp.mval_pos i).le
    have hρ : 0 ≤ inp.mval V i inp.W_slot.toSet / inp.mval V (rch st a i) inp.W_slot.toSet :=
      div_nonneg hw0 (hinp.mval_pos _).le
    have hδ := (hreg.small i).δ_nonneg
    have hvE := mval_nonneg (V := V) (inp := inp) i (TK.wslotSet E)
    set w0 := inp.mval V i inp.W_slot.toSet
    set ρ := w0 / inp.mval V (rch st a i) inp.W_slot.toSet
    set dE := disc V inp (rch st a i) i (E.map TK.WeightedSlot.slot)
    have h1 := mul_le_mul_of_nonneg_left hlead hρ
    have h2 : -(w0 * |dE|) ≤ w0 * dE := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hw0
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ - u by linarith)
    have h4 : (γ - u) * (w0 * |dE|) ≤ 20 * (w0 * δ i) :=
      calc (γ - u) * (w0 * |dE|) ≤ 20 * (w0 * |dE|) :=
            mul_le_mul_of_nonneg_right hγu20 (mul_nonneg hw0 (abs_nonneg _))
        _ ≤ 20 * (w0 * δ i) := by linarith [mul_le_mul_of_nonneg_left hdE hw0]
    have h5 := mul_le_mul_of_nonneg_right hlc hvE
    have h6 := mul_le_mul_of_nonneg_left he hw0
    have h7 : ρ * ((γ - u) * (V (c.reader i)).val (TK.wslotSet E)) =
        (γ - u) * (inp.mval V i (TK.wslotSet E) + w0 * dE) := by
      rw [← hμ i, hset]; ring
    linarith
  unfold KeepOK
  refine ⟨⟨fun i l hl => ?_, fun i b hb hbD => ?_⟩, hreg.kind⟩
  · -- the shortfall with the refunds
    have hil : (i, l) ∈ inp.G.edges := hGT (hDT hl)
    have him : (i, M i) ∈ inp.G.edges := hGT (hDT (hMD i))
    have hgap := parent_gap_le hinp hext a hpw (rch st a i) i hil him (hMunc i)
    rw [hsc i l hil, hsc i (M i) him] at hgap
    have hc := hC1 i l hl
    have hrl := abs_le.mp (hrfT i l)
    have hrm := abs_le.mp (hrfT i (M i))
    have hev := abs_le.mp (hevT i)
    have he := (hreg.small i).cmpErr_le hext hil him
    have hdE := hreg.held i
    have hfit := hreg.fits_div i
    have hw0 := (hinp.mval_pos i).le
    have hρ : 0 ≤ inp.mval V i inp.W_slot.toSet / inp.mval V (rch st a i) inp.W_slot.toSet :=
      div_nonneg hw0 (hinp.mval_pos _).le
    have hevμ := held_effVal_nonneg hHeld hk (V (c.reader i))
    have hevv := held_effVal_nonneg hHeld hk (V (inp.reader i))
    have ha'1 : a' ≤ 1 := hlev.a_le_one
    have ha'0 : 0 ≤ a' := by rw [ha_succ]; positivity
    set w0 := inp.mval V i inp.W_slot.toSet
    set ρ := w0 / inp.mval V (rch st a i) inp.W_slot.toSet
    set D := dsum V inp (rch st a i) i (E.map TK.WeightedSlot.slot)
    have hD0 : 0 ≤ D := dsum_nonneg _ _ _
    have h1 := mul_le_mul_of_nonneg_left hc hρ
    have h2 : a' * (ρ * TK.wslotEffVal (V (c.reader i)) E) ≤
        a' * (TK.wslotEffVal (V (inp.reader i)) E + w0 * D) :=
      mul_le_mul_of_nonneg_left (by linarith) ha'0
    have h3 : a' * (w0 * D) ≤ w0 * D := mul_le_of_le_one_left (mul_nonneg hw0 hD0) ha'1
    have h4 := mul_le_mul_of_nonneg_left he hw0
    have h5 := mul_le_mul_of_nonneg_left hdE hw0
    show (inp.score V (intactGrants st a cg) i l + TK.wslotRefundVal (V (inp.reader i)) E l) -
        (inp.score V (intactGrants st a cg) i (M i) +
          TK.wslotRefundVal (V (inp.reader i)) E (M i)) ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) * TK.wslotEffVal (V (inp.reader i)) E
    rw [ha_succ] at h2 h3 ha'1
    nlinarith
  · -- the guards of the pruned comparisons
    obtain ⟨w, hw, hlead⟩ := (hmodel i).2 b hb hbD
    have hwG : (i, w) ∈ inp.G.edges := hGT (hDT hw)
    by_cases hwunc : listVal (V (inp.reader i)) (ext.debits a i w) <
        4 * inp.mval V i c.W_slot.toSet
    · exact ⟨w, hw, hguard i b w hb hwG hwunc hlead⟩
    · have hclip : chainScore V c.reader c.A_mod steps i w < -(V (c.reader i)).val c.W_slot.toSet := by
        by_contra hcon
        push Not at hcon
        exact hwunc (hunc i w hwG hcon)
      have hleadM := clipped_guard (hmodel i).1 (hEW i) hlead hclip
      exact ⟨M i, hMD i, hguard i b (M i) hb (hGT (hDT (hMD i))) (hMunc i) hleadM⟩

end AcctKeep

section AcctCover

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **Coverage of the restoration of a child's account on recut grants.** In the regime of a
significant account, with the bank bound on the held chart and the layout's reserve, `settleRecut`
returns an outcome. -/
theorem settleRecut_isSome_div (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) (pos : Fin k ≃ Fin k) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : AcctRegime V inp st ext a recut acct δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet acct.E) +
      inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) acct.E) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadSum inp (keptHeld steps).length recut + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext pos a steps recut) := by
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  have hkeep := keepOK_div_cg hinp hdense hst hext a hrec ht hout hpw hcgW hval hfree hreg
  have hp : keptProp t = some (.div acct.E acct.G_div acct.M_acct kind) := by
    simp [keptProp, hout]
  have hR := recut_restoreHyp hCw hinp hst hext a hres hrec ht hp (hok.1 t ht)
  have hh : keptHeld steps = acct.E := by
    unfold keptHeld; rw [ht]; dsimp only; rw [hp]; rfl
  rw [hh]
  unfold settleRecut
  rw [ht]
  dsimp only
  rw [hp]
  exact restoreAndSettleOrd_isSome hinp hdense pos hR hbank hkeep

/-- The kind of an account whose graph is not elementary exists once every row values its effective
bank positively. This discharges `AcctRegime.kind` for a child's graph division. -/
lemma chooseKind_graph_isSome {G : BipOpenGraph (Fin k) (Fin k)} {ev si : Fin k → ℝ}
    (hpos : ∀ i, 0 < ev i) (hG : ¬ G.IsElementary) : (chooseKind G ev si).isSome := by
  classical
  unfold chooseKind
  simp [hpos, hG]

end AcctCover

/-! ## Part 8: The budget of a probe on recut grants

Section F.5 probes each row's worst comparison: the row's matched title against one rival, with the
debits of the two titles. A row can choose its rival from readings of the recut grants, and then
we want to read the pieces of the comparison in the row's reader and in its child reader. We check
that this fits the level budget whatever rival each row chooses. Under the extended fragmentation
invariant, the matched titles' grants cost what the grants cost in all (the matching is a
bijection), and the rivals' grants cost `O(A_{j-1})` (`sum_rival_length_le`). Indeed, a private
title has at most `17` ordinary pieces, and a public title can be the rival of at most as many rows
as it has readers, which is its weight. So the probe asks at most `51000 A_{j-1}` queries
(`readProbeSum_spec`, `probe_cost_le`). -/

section ProbeBudget

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The rivals' grants cost `O(A_{j-1})`.** Under the extended invariant, the grants of one
rival per row, `(i, l i)` an open edge, have at most `21100 A_{j-1}` pieces in total. -/
theorem sum_rival_length_le (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) (l : Fin k → Fin k)
    (hl : ∀ i, (i, l i) ∈ inp.G.edges) :
    ((∑ i, (g (l i)).length : ℕ) : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) := by
  classical
  obtain ⟨o, e, hW⟩ := hfrag
  have h25 := k25_of_cutoff hinp.K_cutoff
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hkA := k_le_A hinp
  -- the extra pieces
  have he : ∑ i, e (l i) ≤ k * ∑ l', e l' := by
    calc ∑ i, e (l i) ≤ ∑ _i : Fin k, ∑ l', e l' :=
          Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
      _ = k * ∑ l', e l' := by simp
  have heR : ((∑ i, e (l i) : ℕ) : ℝ) ≤ 10002 * A := by
    have h1 : ((∑ i, e (l i) : ℕ) : ℝ) ≤ (k : ℝ) * (Ecap2 K inp.j : ℝ) := by
      have := he.trans (Nat.mul_le_mul_left k hW.esum)
      exact_mod_cast this
    have h2 := K_succ_mul_Ecap2_le h25 hj1 hinp.j_le
    have h3 : (k : ℝ) ≤ (K : ℝ) + 1 := by
      have : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
      linarith
    have h4 : (k : ℝ) * (Ecap2 K inp.j : ℝ) ≤ ((K : ℝ) + 1) * (Ecap2 K inp.j : ℝ) :=
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    linarith
  -- the ordinary pieces of private and public rivals
  have ho : ∀ i, o (l i) ≤ (P0 + 1) + (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i)) := by
    intro i
    split_ifs with hp
    · have := hW.o_priv (l i) hp; omega
    · omega
  have hfib : ∑ i, (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i)) ≤
      ∑ l', o l' * wt inp.G inp.reader l' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := l) (t := Finset.univ)
      (fun i _ => Finset.mem_univ (l i))]
    refine Finset.sum_le_sum fun l' _ => ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => l i = l'),
        (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i)) =
        ∑ _i ∈ Finset.univ.filter (fun i => l i = l'),
          (if IsPrivT inp.G inp.reader l' then 0 else o l') :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    split_ifs with hp
    · simp
    · have hsub : Finset.univ.filter (fun i => l i = l') ⊆ inp.G.readers l' := by
        intro i hi
        rw [BipOpenGraph.mem_readers]
        rw [← (Finset.mem_filter.mp hi).2]
        exact hl i
      have hc : (Finset.univ.filter (fun i => l i = l')).card ≤ inp.G.titleDeg l' :=
        Finset.card_le_card hsub
      have hw : wt inp.G inp.reader l' = inp.G.titleDeg l' + 1 := by
        unfold wt; simp [hp]
      rw [hw]
      nlinarith
  have hoR : ((∑ i, o (l i) : ℕ) : ℝ) ≤ 17 * k + 11000 * A := by
    have h1 : ∑ i, o (l i) ≤ k * (P0 + 1) +
        ∑ i, (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i)) := by
      calc ∑ i, o (l i) ≤ ∑ i, ((P0 + 1) +
            (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i))) :=
            Finset.sum_le_sum fun i _ => ho i
        _ = k * (P0 + 1) + ∑ i, (if IsPrivT inp.G inp.reader (l i) then 0 else o (l i)) := by
            rw [Finset.sum_add_distrib]; simp
    have h2 := h1.trans (Nat.add_le_add_left hfib _)
    have h3 : ((∑ i, o (l i) : ℕ) : ℝ) ≤ (k : ℝ) * 17 +
        ((∑ l', o l' * wt inp.G inp.reader l' : ℕ) : ℝ) := by
      have h2' : ∑ i, o (l i) ≤ k * 17 + ∑ l', o l' * wt inp.G inp.reader l' := by
        unfold P0 at h2; exact h2
      exact_mod_cast h2'
    have h4 := hW.wsum
    unfold Dcoef at h4
    linarith
  have hlen : ∑ i, (g (l i)).length ≤ ∑ i, o (l i) + ∑ i, e (l i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hW.len_le (l i)
  have hlenR : ((∑ i, (g (l i)).length : ℕ) : ℝ) ≤
      ((∑ i, o (l i) : ℕ) : ℝ) + ((∑ i, e (l i) : ℕ) : ℝ) := by exact_mod_cast hlen
  linarith

/-- **The matched titles' grants cost `O(A_{j-1})`.** -/
theorem sum_matched_length_le (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) (M : Fin k ≃ Fin k) :
    ((∑ i, (g (M i)).length : ℕ) : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have he : ∑ i, (g (M i)).length = ∑ l, (g l).length := Equiv.sum_comp M (fun l => (g l).length)
  obtain ⟨o, e, hW⟩ := hfrag
  have h25 := k25_of_cutoff hinp.K_cutoff
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hlen : ∑ l, (g l).length ≤ ∑ l, o l * wt inp.G inp.reader l + ∑ l, e l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 := hW.len_le l
    have h2 := Nat.mul_le_mul_left (o l) (one_le_wt inp.G inp.reader l)
    omega
  have hE : ((∑ l, e l : ℕ) : ℝ) ≤ 10002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    have h2 := K_succ_mul_Ecap2_le h25 hj1 hinp.j_le
    have h3 : ((∑ l, e l : ℕ) : ℝ) ≤ (Ecap2 K inp.j : ℝ) := by exact_mod_cast hW.esum
    have hK : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := (Nat.cast_nonneg (α := ℝ) K); linarith
    have h4 : (Ecap2 K inp.j : ℝ) ≤ ((K : ℝ) + 1) * (Ecap2 K inp.j : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hK
    linarith
  have hlenR : ((∑ l, (g l).length : ℕ) : ℝ) ≤
      ((∑ l, o l * wt inp.G inp.reader l : ℕ) : ℝ) + ((∑ l, e l : ℕ) : ℝ) := by exact_mod_cast hlen
  have hw := hW.wsum
  unfold Dcoef at hw
  rw [he]
  linarith

/-- The pieces of row `i`'s probed comparison: the debits of its matched title `M i` and of its
rival `l i`, and the grants `g` of the two titles. -/
def probeList (ext : DenseAuditExtData n K k) (a : Fin 2) (g : Fin k → List CakeSlot)
    (M : Fin k ≃ Fin k) (l : Fin k → Fin k) (i : Fin k) : List CakeSlot :=
  ext.debits a i (M i) ++ ext.debits a i (l i) ++ g (M i) ++ g (l i)

/-- **Reading the probe, counted row by row.** As `readProbe`, with the cost `2 ∑_i |L_i| + k`. -/
theorem readProbe_spec_sum (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rc : Fin k → Fin k) (L : Fin k → List CakeSlot)
    (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    RWTree.Spec V (ProbeObs.OK V inp rc L) (2 * ∑ i, (L i).length + k) (readProbe inp rc L) := by
  have hrun := spec_runFin (V := V) k
    (fun i f => ∀ r ∈ ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)),
      f r = ((L i).map fun S => (V r).val S.toSet).sum)
    (fun i => (L i).length * ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)).card)
    (fun i => TK.evalSlotListOnFinset (L i) {inp.reader i, inp.reader (rc i)})
    (fun i => TK.evalSlotListOnFinset_spec V (L i) _)
  have hb : ∑ i : Fin k, (L i).length * ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)).card ≤
      2 * ∑ i, (L i).length := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := Nat.mul_le_mul_left (L i).length (Finset.card_le_two (a := inp.reader i)
        (b := inp.reader (rc i)))
      linarith
  refine ((hrun.mono_budget hb).bind fun fp hfp =>
    ((readOne_spec V inp inp.W_slot).mono_budget le_rfl).map fun fw hfw => ?_).mono_budget
    (by omega)
  refine ⟨fun i => ?_, fun i => ?_, fun i => hfw i⟩
  · show fp i (inp.reader i) = _
    rw [hfp i _ (by simp), ← val_slotListSet_of_pw _ (hpw i)]; rfl
  · show fp i (inp.reader (rc i)) = _
    rw [hfp i _ (by simp), ← val_slotListSet_of_pw _ (hpw i)]; rfl

/-- **The probe fits the level budget.** On grants with the extended invariant, reading every
row's comparison of its matched title with any one rival asks at most `85000 A_{j-1}` queries. -/
theorem probe_cost_le (hinp : inp.Valid j₀ V) {ext : DenseAuditExtData n K k}
    {st : DensePrelimState n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) (M : Fin k ≃ Fin k)
    (l : Fin k → Fin k) (hl : ∀ i, (i, l i) ∈ inp.G.edges) :
    ((2 * ∑ i, (probeList ext a g M l i).length + k : ℕ) : ℝ) ≤
      85000 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have h1 := sum_rival_length_le hinp hfrag l hl
  have h2 := sum_matched_length_le hinp hfrag M
  have hkA := k_le_A hinp
  have hdeb : ∑ i, ((ext.debits a i (M i)).length + (ext.debits a i (l i)).length) ≤ 10 * k := by
    calc ∑ i, ((ext.debits a i (M i)).length + (ext.debits a i (l i)).length)
        ≤ ∑ _i : Fin k, 10 := Finset.sum_le_sum fun i _ => by
          have := hext.debits_len a i (M i)
          have := hext.debits_len a i (l i)
          omega
      _ = 10 * k := by simp [mul_comm]
  have hsum : ∑ i, (probeList ext a g M l i).length =
      ∑ i, ((ext.debits a i (M i)).length + (ext.debits a i (l i)).length) +
        (∑ i, (g (M i)).length + ∑ i, (g (l i)).length) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [probeList, List.length_append]
    ring
  have hdebR : ((∑ i, ((ext.debits a i (M i)).length + (ext.debits a i (l i)).length) : ℕ) : ℝ) ≤
      10 * k := by exact_mod_cast hdeb
  rw [hsum]
  push_cast
  push_cast at h1 h2 hdebR
  linarith

end ProbeBudget

end LeanCubic.UpperBound.OracleDenseF1Complete
