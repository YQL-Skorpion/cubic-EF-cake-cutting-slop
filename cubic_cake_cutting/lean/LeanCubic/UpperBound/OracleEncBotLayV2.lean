import LeanCubic.UpperBound.OracleEncBotComplete
import LeanCubic.UpperBound.OracleDensePrelimV2
import LeanCubic.UpperBound.OracleDenseFinePrelim

/-!
# The enclosed last scale: stock-ordered layouts and the fine calibrated exit

This module redoes the layout stage of `OracleEncBotDebitLay` at the enclosed last scale
(`inp.j = H + 1`, with `j₀ < inp.j` and `ActivePublicNotRetained K inp`) for two purposes. We want
every return of the stage to satisfy the block-run bound of Appendix H.1 (`DenseOutFrag2`), and we
want the calibrated exit of fine stock (Section F.4), which `OracleEncBotDebitLay` leaves open.

For the block-run bound, every family of pieces must be cut consecutively in one order in which
the joint blocks are intervals. We take the stock's order `stockOrder k`. So the reference buyer
cuts the bases and the working slots in the stock's order, the shells depot-first
(`shellTitle`), and every payment hands out its pieces in the stock's order
(`titleEquiv := (stockOrder k).symm`). The leftover stock is the short leftover `loV2` of
`OracleDensePrelimV2`, of at most `604 m_H + 24` slots, and the stock's local slots are consecutive
(`LocAdj`, from `prepareStockMemo_spec_geom`), so the home pairs are one more consecutive family.

## What the module proves

1. *The layouts and their records* (Parts 1–9). `LD2` holds the two layouts. Since fine pair
   differences are unbounded in reserve units, we must choose the orientation of the fine pairs
   before the working slots are cut, on the reference model of layout `1`. To make this model a pair
   table in every orientation, the fixed holdings leave out the arms, every title is credited
   `n_l (F + δ_raw) σ` for its arms (`DRV`), and each arm's deficit is a separate face mark on
   `W_a` (`faceTree`). The stock records no arm test outside the reference row, so the stage tests
   the arm readings itself (`armTest`).
2. *The protocol* (Part 10) and *the specifications of its stages* (Part 11). The orientation
   comes from Lemma C.1 on the reference model (`orientV2_good`), and the designated batch is its
   set of losing front edges (`batchV2`). The low window (`lowStage`) covers a pair whose face marks
   are close in the reference measure, and the high window (`hiStage`) covers a designated edge
   whose true gap is small while its row's old-price error is small.
3. *The calibrated exits* (Part 12). The comparable exit reorients on the true table, and the fine
   exit pays layout `1` with the designated batch, with a plan of `lplan_exists` on its true table
   (`fineExit2_spec`).
4. *The hand-off* (Parts 13–15 and 19). `mkReadyV2_validP` gives the precondition `ValidP` of the
   decision table of `OracleEncBotAuditV2`, from the facts `ReadyHyp2` that the stage establishes.
   The window witnesses have the shape the table needs (`win_ok_of`), and without a window witness
   the fine batch is nonempty and makes progress (`fine_batch`, `fine_ok_of`).
5. *The block-run bound* (Parts 16–18). `frag2_layPay` bounds the runs of a layout's pieces
   together with one payment family in the stock's order. The private-price exit
   (`payTreeS_spec`) and every leaf of the calibrated exit (`calExit2_leaves`) satisfy it.
6. *The specification* (Parts 20–22). `runEncDebitLayV2_spec`: for `C_w ≥ C_w_enc_lay_v2`, every
   run asks at most half of `levelWorkBudget C_w K inp.j` queries, and returns an outcome `.inl out`
   with `ExitOK` (verified, at most `10` chart entries, and `DenseOutFrag2` for every block map
   whose blocks are intervals of the stock's order with at most `B_*` blocks), or a hand-off
   `.inr r` with `EncLayV2Ready.Valid`. The latter bundles `ValidP`, the stock-order cut facts
   (`RunOK`, `CutOK`, `lo = loV2`, `σ = shellTitle`), the source views of the table, and the
   leaves of the calibrated exit with `ExitShape` and the block-run bound.

## Choices that differ from the prompt

* *The boosted layout is layout `1`*, the one whose working slot carries the face marks, and the
  nominal batch raises the model (raising gives the slack that the payment needs).
* *The witness multiplier* is `Pw k = 152 + 48 k ≤ P_wit k`, since a witness list now holds the
  face marks of the arms.

## A note for the callers

`OracleEncBotAuditFrag.StockLayoutShape` asks for at most three consecutive families in every
view. Our source views hold four (the bases, the grants of the shell `T_a`, the grants of `W_a`
and the home pairs), so that shape cannot be met as stated, although the budget of
`frag_assemble` would allow four. The facts that a caller needs are in `EncLayV2Ready.Valid`.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotLayV2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open OracleDenseTypes OracleDenseAuditF5 OracleDenseC2Prelim OracleDenseProp334
open OracleEncBotLay OracleEncBotDebitLay
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The debit record with an extra score

`OracleEncBotDebitLay.DRec` records the debit marks of a layout. Its validity there asks that the
placed readings `PV` be the values of the fixed holdings. Here the arms are not part of the fixed
holdings: every title is credited `F + δ_raw` per arm placed at it (`X`), and the arms' own deficits
are marked separately (Part 3). So the placed readings are the values of the fixed holdings plus `X`
(`DRV`), and we restate the facts of `OracleEncBotDebitLay` that use the validity. -/

section DebTreeX

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- What the queries of the debit marks record. -/
structure DRV (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (W : CakeSlot)
    (fixOf : Fin k → List CakeSlot) (X : Fin k → Fin k → ℝ) (R : DRec k) : Prop where
  PV_eq : ∀ l, ∀ r ∈ OracleDensePrelim.readerReps inp l, R.PV r l = listVal (V (inp.reader r)) (fixOf l) + X r l
  wA_eq : ∀ i, R.wA i = (V (inp.reader i)).val W.toSet
  Pr_pre : ∀ i, IsPrefix W (R.Pr i)
  Pr_val : ∀ i, (V (inp.reader i)).val (R.Pr i).toSet = slotRem (R.wA i) (DRec.α inp sv R i)
  Ps_pre : ∀ l, IsPrefix W (R.Ps l)
  Ps_val : ∀ l, (V (inp.reader (titleRow inp l))).val (R.Ps l).toSet =
    slotRem (R.wA (titleRow inp l)) (DRec.β inp sv R l)
  Pe_pre : ∀ p, IsPrefix W (R.Pe p)
  Pe_val : ∀ p ∈ exactL inp sv, (V (inp.reader p.1)).val (R.Pe p).toSet = DRec.tEx inp R p
  rW_eq : R.rW = (V (refR inp)).val W.toSet
  rPr_eq : ∀ i, R.rPr i = (V (refR inp)).val (R.Pr i).toSet
  rPs_eq : ∀ l, R.rPs l = (V (refR inp)).val (R.Ps l).toSet
  rPe_eq : ∀ p ∈ exactL inp sv, R.rPe p = (V (refR inp)).val (R.Pe p).toSet

/-- **The debit marks with an extra score** (as `OracleEncBotDebitLay.debTree_spec`). -/
theorem debTree_specX (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (W : CakeSlot)
    (fixOf : Fin k → List CakeSlot) (X : Fin k → Fin k → ℝ) (PV : Fin k → Fin k → ℝ)
    (hPV : ∀ l, ∀ r ∈ OracleDensePrelim.readerReps inp l,
      PV r l = listVal (V (inp.reader r)) (fixOf l) + X r l)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) :
    RWTree.Spec V (fun R => DRV inp V sv W fixOf X R) (debBudget inp sv)
      (debTree inp sv W PV) := by
  unfold debTree debBudget
  refine (readRows_spec V inp.reader (fun _ => W)).bind fun wA hwA => ?_
  have hwpos : ∀ i, 0 < wA i := fun i => by rw [hwA i]; exact hW i
  have hPrS := cutGrid_spec V inp.reader W
    (fun i => slotRem (wA i) (DRec.α inp sv (preD PV wA W) i)) (List.finRange k) fun i _ =>
      ⟨slotRem_nonneg (hwpos i) _, by rw [← hwA i]; exact (slotRem_lt (hwpos i) _).le⟩
  rw [List.length_finRange] at hPrS
  refine hPrS.bind fun Pr ⟨hPr, hPrv⟩ => ?_
  have hPsS := cutGrid_spec V (fun l => inp.reader (titleRow inp l)) W
    (fun l => slotRem (wA (titleRow inp l)) (DRec.β inp sv (preD PV wA W) l))
    (List.finRange k) fun l _ =>
      ⟨slotRem_nonneg (hwpos _) _, by rw [← hwA _]; exact (slotRem_lt (hwpos _) _).le⟩
  rw [List.length_finRange] at hPsS
  refine hPsS.bind fun Ps ⟨hPs, hPsv⟩ => ?_
  have hPeS := cutGrid_spec V (fun p => inp.reader p.1) W (DRec.tEx inp (preD PV wA W))
    (exactL inp sv) fun p hp => by
      have hp' := (mem_exactL inp).mp hp
      have hD : 0 ≤ DRec.dEx inp (preD PV wA W) p.1 p.2 := by
        unfold DRec.dEx DRec.cap
        linarith [BipOpenGraph.le_openRowMax (DRec.sc inp (preD PV wA W)) hp'.1]
      set D := DRec.dEx inp (preD PV wA W) p.1 p.2 with hDdef
      set w := wA p.1
      have hw := hwpos p.1
      have hq : DRec.qEx inp (preD PV wA W) p.1 p.2 = min 4 ⌊D / w⌋₊ := rfl
      have ht : DRec.tEx inp (preD PV wA W) p =
          min D (4 * w) - (DRec.qEx inp (preD PV wA W) p.1 p.2 : ℝ) * w := rfl
      refine ⟨?_, ?_⟩
      · rw [ht, hq]
        rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
        · rw [min_eq_left h4]
          have h4' : (4 : ℝ) ≤ D / w := by
            have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
            exact_mod_cast this
          have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
          rw [min_eq_right this]; push_cast; linarith
        · rw [min_eq_right h4]
          have hfl : (⌊D / w⌋₊ : ℝ) * w ≤ D := by
            have := Nat.floor_le (div_nonneg hD hw.le)
            rwa [le_div_iff₀ hw] at this
          have hfl4 : (⌊D / w⌋₊ : ℝ) ≤ 4 := by exact_mod_cast h4
          rcases le_total D (4 * w) with hD4 | hD4
          · rw [min_eq_left hD4]; linarith
          · rw [min_eq_right hD4]; nlinarith
      · rw [← hwA p.1]
        rw [ht, hq]
        rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
        · rw [min_eq_left h4]
          have h4' : (4 : ℝ) ≤ D / w := by
            have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
            exact_mod_cast this
          have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
          rw [min_eq_right this]; push_cast; linarith
        · rw [min_eq_right h4]
          have hlt : D / w < (⌊D / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt' : D < ((⌊D / w⌋₊ : ℝ) + 1) * w := by rwa [div_lt_iff₀ hw] at hlt
          have := min_le_left D (4 * w)
          nlinarith
  refine hPeS.bind fun Pe ⟨hPe, hPev⟩ => ?_
  refine (readRows_spec V (fun _ => refR inp) (fun _ => W)).bind fun rWs hrW => ?_
  refine (readRows_spec V (fun _ => refR inp) Pr).bind fun rPr hrPr => ?_
  refine (readRows_spec V (fun _ => refR inp) Ps).bind fun rPs hrPs => ?_
  refine (readKeys_spec V (fun _ => refR inp) Pe (exactL inp sv)).map fun rPe hrPe => ?_
  exact
    { PV_eq := hPV
      wA_eq := hwA
      Pr_pre := hPr
      Pr_val := fun i => hPrv i (List.mem_finRange i)
      Ps_pre := hPs
      Ps_val := fun l => hPsv l (List.mem_finRange l)
      Pe_pre := hPe
      Pe_val := hPev
      rW_eq := hrW inp.r_ref
      rPr_eq := hrPr
      rPs_eq := hrPs
      rPe_eq := hrPe }

end DebTreeX

/-! ## Part 2: The debit intervals convert the table -/

section DebFactsX

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {W : CakeSlot} {fixOf : Fin k → List CakeSlot} {X : Fin k → Fin k → ℝ}
  {R : DRec k}

/-- The recorded score is the call's score after the fixed placements. -/
lemma DRV.sc_eq (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hpw : ∀ l, (fixOf l).Pairwise fun S T => Disjoint S.toSet T.toSet) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l = inp.score V fixOf i l + X (rep inp i) l := by
  unfold DRec.sc EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [hR.PV_eq l _ (rep_mem_readerReps inp hil), reader_rep hinp, val_slotListSet_of_pw _ (hpw l)]
  unfold listVal
  ring

lemma DRV.wA_pos (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i : Fin k) : 0 < R.wA i := by
  rw [hR.wA_eq]; exact hW i

/-- The whole copies and the residual of an individually cut entry. -/
lemma DRV.listVal_fitted (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFitE inp sv i l) (hpos : 0 < DRec.dFit inp sv R i l)
    (hlt : DRec.dFit inp sv R i l < 4 * R.wA i) (v : CakeValuation) :
    listVal v (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (DRec.α inp sv R i))
        (slotQuot (R.wA i) (DRec.β inp sv R l))) =
      (((slotQuot (R.wA i) (DRec.α inp sv R i) - slotQuot (R.wA i) (DRec.β inp sv R l) : ℤ) :
        ℝ)) * v.val W.toSet + v.val (R.Pr i).toSet - v.val (R.Ps l).toSet := by
  have hw := DRV.wA_pos hR hW i
  have hc := cls_titleRow_of_fitE hinp h
  obtain ⟨h0, -⟩ := slotQuot_sub_bounds hw hpos hlt
  refine listVal_wsp v (hR.Pr_pre i) (hR.Ps_pre l) (by omega) fun hle => ?_
  have heq : slotQuot (R.wA i) (DRec.α inp sv R i) - slotQuot (R.wA i) (DRec.β inp sv R l) = 0 := by
    omega
  have hgt := slotRem_gt_of_slotQuot_sub_eq_zero hpos heq
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  have hvs : (V (inp.reader i)).val (R.Ps l).toSet < (V (inp.reader i)).val (R.Pr i).toSet := by
    rw [hR.Pr_val i, ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
    exact hgt
  exact (hR.Ps_pre l).rightEnd_le_of_val_lt _ (hR.Pr_pre i) hvs

/-- In the row's own reader, the pieces of a fitted incidence are worth `α_i - β_l`. -/
lemma DRV.listVal_fitted_self (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFitE inp sv i l) (hpos : 0 < DRec.dFit inp sv R i l)
    (hlt : DRec.dFit inp sv R i l < 4 * R.wA i) :
    listVal (V (inp.reader i)) (wsp W (R.Pr i) (R.Ps l)
        (slotQuot (R.wA i) (DRec.α inp sv R i)) (slotQuot (R.wA i) (DRec.β inp sv R l))) =
      DRec.dFit inp sv R i l := by
  have hc := cls_titleRow_of_fitE hinp h
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  rw [DRV.listVal_fitted hinp hR hW h hpos hlt, ← hR.wA_eq, hR.Pr_val i,
    ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
  have := modeledDeficitVal_exact (R.wA i) (DRec.α inp sv R i) (DRec.β inp sv R l)
  unfold modeledDeficitVal at this
  unfold DRec.dFit
  linarith

/-- The debit intervals of an entry are at most five sub-slots of `W_a`. -/
lemma DRV.debits_length (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    (DRec.debits inp sv W R i l).length ≤ 5 := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · rw [DRec.debits_exact inp sv W R h1 h2, exactPieces_length]
    have : DRec.qEx inp R i l ≤ 4 := min_le_left _ _
    omega
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3]; simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4]; simp
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4]
  have hw := DRV.wA_pos hR hW i
  obtain ⟨-, h4'⟩ := slotQuot_sub_bounds hw (lt_of_not_ge h3) (lt_of_not_ge h4)
  exact wsp_length_le h4'

lemma DRV.debits_sub (hR : DRV inp V sv W fixOf X R) (i l : Fin k) :
    ∀ S ∈ DRec.debits inp sv W R i l, S.toSet ⊆ W.toSet := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · rw [DRec.debits_exact inp sv W R h1 h2]; exact exactPieces_sub (hR.Pe_pre _) _
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3]; simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4]
    intro S hS
    rw [List.mem_replicate] at hS
    rw [hS.2]
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4]
  exact wsp_sub (hR.Pr_pre i)

/-- **The reference model.** The reference buyer's value of the debit intervals is computed from
its readings. -/
lemma DRV.refDeb_eq (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    DRec.refDeb inp sv R i l = listVal (V (refR inp)) (DRec.debits inp sv W R i l) := by
  by_cases h1 : (i, l) ∈ inp.G.edges
  swap
  · rw [DRec.debits_not_edge inp sv W R h1, DRec.refDeb_not_edge inp sv R h1]; simp
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨h1, h2⟩
    rw [DRec.debits_exact inp sv W R h1 h2, DRec.refDeb_exact inp sv R h1 h2,
      listVal_exactPieces, hR.rW_eq, hR.rPe_eq _ hex]
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R h1 h2 h3, DRec.refDeb_fit_nonpos inp sv R h1 h2 h3]
    simp
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R h1 h2 h3 h4, DRec.refDeb_fit_big inp sv R h1 h2 h3 h4,
      listVal_replicate, hR.rW_eq]
    push_cast; ring
  rw [DRec.debits_fit_mid inp sv W R h1 h2 h3 h4, DRec.refDeb_fit_mid inp sv R h1 h2 h3 h4,
    DRV.listVal_fitted hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4), hR.rW_eq,
    hR.rPr_eq, hR.rPs_eq]

/-- **Row table.** The call's score plus the debit intervals is at most the cap, and when the
entry is not clipped it is at least the cap minus the old-price error `b_i`. -/
lemma DRV.parent_table (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l + listVal (V (inp.reader i)) (DRec.debits inp sv W R i l) ≤
        DRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (DRec.debits inp sv W R i l) <
          4 * (V (inp.reader i)).val W.toSet →
        DRec.cap inp R i - bErr inp sv i ≤
          DRec.sc inp R i l + listVal (V (inp.reader i)) (DRec.debits inp sv W R i l)) := by
  have hle := DRec.sc_le_cap (inp := inp) R hil
  have hw := DRV.wA_pos hR hW i
  have hb0 := bErr_nonneg inp hinp hsv i
  rw [← hR.wA_eq]
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨hil, h2⟩
    obtain ⟨-, -, hsum, -⟩ := DRec.tEx_bounds (inp := inp) R hil hw
    rw [DRec.debits_exact inp sv W R hil h2, listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex,
      hsum]
    have hD : DRec.sc inp R i l + DRec.dEx inp R i l = DRec.cap inp R i := by
      unfold DRec.dEx; ring
    refine ⟨by linarith [min_le_left (DRec.dEx inp R i l) (4 * R.wA i)], fun hlt => ?_⟩
    have : min (DRec.dEx inp R i l) (4 * R.wA i) = DRec.dEx inp R i l := by
      rcases le_total (DRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith
  obtain ⟨hlo, hhi⟩ := DRec.fitted_bounds hinp R hsv h2
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R hil h2 h3]
    refine ⟨by simpa using hle, fun _ => ?_⟩
    simp only [listVal_nil, add_zero]
    linarith
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R hil h2 h3 h4, listVal_replicate, ← hR.wA_eq]
    refine ⟨by push_cast; linarith, fun hlt => ?_⟩
    push_cast at hlt; linarith
  rw [DRec.debits_fit_mid inp sv W R hil h2 h3 h4,
    DRV.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
  exact ⟨hhi, fun _ => hlo⟩

/-- **A clipped entry holds four whole copies of `W_a`**: if the row's value of the debit
intervals reaches `4 σ_i(W_a)`, the reference values them at least `4 v_r(W_a)`. -/
lemma DRV.clipped_ref (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges)
    (hclip : 4 * (V (inp.reader i)).val W.toSet ≤
      listVal (V (inp.reader i)) (DRec.debits inp sv W R i l)) :
    4 * (V (refR inp)).val W.toSet ≤ listVal (V (refR inp)) (DRec.debits inp sv W R i l) := by
  have hw := DRV.wA_pos hR hW i
  rw [← hR.wA_eq] at hclip
  by_cases h2 : IsFitE inp sv i l
  swap
  · have hex : (i, l) ∈ exactL inp sv := (mem_exactL inp).mpr ⟨hil, h2⟩
    obtain ⟨-, -, hsum, -⟩ := DRec.tEx_bounds (inp := inp) R hil hw
    rw [DRec.debits_exact inp sv W R hil h2] at hclip ⊢
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum] at hclip
    have h4' : 4 * R.wA i ≤ DRec.dEx inp R i l := by
      by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at hclip
      linarith
    rw [listVal_exactPieces, DRec.qEx_eq_four (inp := inp) R hil hw h4']
    have := (V (refR inp)).val_nonneg (R.Pe (i, l)).toSet
    push_cast; linarith
  by_cases h3 : DRec.dFit inp sv R i l ≤ 0
  · rw [DRec.debits_fit_nonpos inp sv W R hil h2 h3] at hclip
    simp only [listVal_nil] at hclip; linarith
  by_cases h4 : 4 * R.wA i ≤ DRec.dFit inp sv R i l
  · rw [DRec.debits_fit_big inp sv W R hil h2 h3 h4, listVal_replicate]; push_cast; linarith
  rw [DRec.debits_fit_mid inp sv W R hil h2 h3 h4,
    DRV.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)] at hclip
  exact absurd hclip (not_le.mpr (lt_of_not_ge h4))

end DebFactsX
/-! ## Part 3: The two layouts and their descriptions

Layout `a` holds, at every title `t`, its base grant, its grant of the shell `T_a`, its grant of the
working slot `W_a`, its two home backups, and the arms sited at `t`. The depot also holds `W_{1-a}`,
both spares, the calibration host, the leftover stock, `T_{1-a}` and the anchor host. The reserve is
held unspent unless the stock is equal.

As in `OracleEncBotDebitLay`, but the leftover is a field (the short leftover `loV2` of
`OracleDensePrelimV2`), and the fixed holding of a title (`fixLay`) leaves out the arms, whose values
every class reads directly. -/

/-- The physical data of the two layouts. -/
structure LD2 (k : ℕ) where
  P : StockParams (Fin k) (Fin k)
  S : PreparedStock P
  W : CakeSlot
  d : Fin k
  σ : Fin k ≃ Fin k
  lo : List CakeSlot
  base : Fin k → CakeSlot
  sg : Fin 2 → Fin k → CakeSlot
  wg : Fin 2 → Fin k → CakeSlot
  sP : Fin S.numForeground → Fin k
  sQ : Fin S.numForeground → Fin k

namespace LD2

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ} (D : LD2 k)

/-- The grants of a shell in consecutive order `σ`. -/
def shellL (g : Fin k → CakeSlot) : List (CakeSlot × Fin k) :=
  (List.finRange k).map fun s => (g (D.σ s), D.σ s)

/-- The four whole special slots parked at the depot in layout `a`: the other working slot, both
spares and the calibration host. -/
def parkL (a : Fin 2) : List (CakeSlot × Fin k) :=
  [(atom D.S (.sp (wO a)), D.d), (atom D.S (.sp (LD.spI a)), D.d),
    (atom D.S (.sp (LD.spI (oth a))), D.d), (atom D.S (.sp 7), D.d)]

/-- The leftover at the depot. -/
def loL : List (CakeSlot × Fin k) := D.lo.map fun X => (X, D.d)

/-- The owned entries of layout `a` other than the arms, the home backups, `T_{1-a}`, the anchor
host and the grants of `W_a`. -/
def coreN (a : Fin 2) : List (CakeSlot × Fin k) :=
  grantLay D.base ++ D.shellL (D.sg a) ++ D.parkL a ++ D.loL

/-- The owned entries of layout `a` other than the home backups, `T_{1-a}`, the anchor host and the
grants of `W_a`. -/
def coreF (a : Fin 2) : List (CakeSlot × Fin k) := D.coreN a ++ armLay D.S D.sP D.sQ

/-- The home backups `b` of every title, at home. -/
def homeB (b : Fin 2) : Lay k := shLay (fun t => D.S.homeBackup (t, b)) id

/-- The depot's two whole slots after the backups: `T_{1-a}` and the anchor host. -/
def tailB (a : Fin 2) : Lay k :=
  [(atom D.S (.sp (tI (oth a))), (Sum.inl D.d : Fin k ⊕ ℝ)),
    (atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))]

/-- The reserve, held unspent when the stock is not equal. -/
def heldC : Lay k := if D.S.kind = .equal then [] else [(D.S.C0, (Sum.inr 0 : Fin k ⊕ ℝ))]

/-- **The fixed part of layout `a`**: everything but the arms, the grants of `W_a` and the
reserve. -/
def fixLay (a : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (D.coreN a) ++ D.homeB 0 ++ D.homeB 1 ++ D.tailB a

/-- **Layout `a` as a source**, in the format of `EncTwoLayouts.srcLay`. -/
def srcL (a : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (D.coreF a ++ grantLay (D.wg a)) ++ (D.homeB 0 ++ D.homeB 1) ++
    D.tailB a ++ D.heldC

/-- The fixed holding of title `t` in layout `a`. -/
def fixG (a : Fin 2) (t : Fin k) : List CakeSlot := (D.fixLay a).grantsOf t

/-- The arms placed at title `t`. -/
def armsAt (t : Fin k) : List CakeSlot := OLay.hold (armLay D.S D.sP D.sQ) t

/-- The working slot `W_a`. -/
def Wa (a : Fin 2) : CakeSlot := atom D.S (.sp (wI a))

/-- The spare of `W_a`. -/
def spare (a : Fin 2) : CakeSlot := atom D.S (.sp (LD.spI a))

end LD2

section LD2Facts

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ}

/-- The layout pieces other than the leftover, in the order of `layOf`. -/
def stockPart {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (base sg wg : Fin k → CakeSlot) (a : Fin 2) : List CakeSlot :=
  (List.finRange k).map base ++ (List.finRange k).map sg ++ (List.finRange k).map wg ++
    (homeIdx k S.numForeground).map (atom S) ++ (parkIdx k S.numForeground a).map (atom S) ++
    (armIdx k S.numForeground).map (atom S)

/-- **The slots of a source description are the stock pieces, the leftover and the reserve.** -/
lemma LD2.srcL_slots_perm (D : LD2 k) (a : Fin 2) :
    (Lay.slots (D.srcL a) ++ (if D.S.kind = .equal then [D.S.C0] else [])).Perm
      (stockPart D.S D.base (D.sg a) (D.wg a) a ++ D.lo ++ [D.S.C0]) := by
  have hsh : ((D.shellL (D.sg a)).map Prod.fst).Perm ((List.finRange k).map (D.sg a)) := by
    unfold LD2.shellL
    rw [List.map_map]
    exact perm_shell D.σ (D.sg a)
  have hhome : ((homeIdx k D.S.numForeground).map (atom D.S)).Perm
      ((List.finRange k).map (fun t => D.S.homeBackup (t, 0)) ++
        (List.finRange k).map (fun t => D.S.homeBackup (t, 1))) := by
    unfold homeIdx
    rw [List.map_flatMap]
    simp only [List.map_cons, List.map_nil]
    exact perm_flatMap_pair _ (fun t => D.S.homeBackup (t, 0)) (fun t => D.S.homeBackup (t, 1))
  have hsp : ([atom D.S (.sp (LD.spI a)), atom D.S (.sp (LD.spI (oth a)))]).Perm
      [atom D.S (.sp 2), atom D.S (.sp 3)] := by
    rcases spI_pair a with h | h
    · have h1 : LD.spI a = 2 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 3 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
    · have h1 : LD.spI a = 3 := by have := congrArg List.head? h; simpa using this
      have h2 : LD.spI (oth a) = 2 := by
        have := congrArg (fun l => l.getD 1 0) h; simpa using this
      rw [h1, h2]
      exact List.Perm.swap _ _ []
  have hheld : Lay.slots D.heldC ++ (if D.S.kind = .equal then [D.S.C0] else []) = [D.S.C0] := by
    unfold LD2.heldC
    split_ifs <;> simp [Lay.slots]
  unfold LD2.srcL stockPart
  simp only [Lay.slots_append, OracleEncBotDebitLay.ownedLay_slots, List.map_append, LD2.coreF, LD2.coreN, LD2.homeB,
    shLay_slots, LD2.tailB, List.append_assoc]
  rw [hheld]
  simp only [Lay.slots, List.map_cons, List.map_nil]
  rw [← Multiset.coe_eq_coe] at hsh hhome hsp ⊢
  simp only [← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero] at hsh hhome hsp ⊢
  have hg : ∀ g : Fin k → CakeSlot, ((grantLay g).map Prod.fst : List CakeSlot) =
      (List.finRange k).map g := fun g => by
    simp [grantLay, List.map_map, Function.comp_def]
  have hpark : ((parkIdx k D.S.numForeground a).map (atom D.S) : Multiset CakeSlot) =
      {atom D.S (.sp (wO a))} + {atom D.S (.sp (tO a))} + {atom D.S (.sp 6)} +
        ({atom D.S (.sp 2)} + {atom D.S (.sp 3)}) + {atom D.S (.sp 7)} := by
    simp only [parkIdx, List.map_cons, List.map_nil, coe_cons_eq, Multiset.coe_nil, add_zero]
    abel
  have harm : (((armLay D.S D.sP D.sQ).map Prod.fst : List CakeSlot) : Multiset CakeSlot) =
      ((armIdx k D.S.numForeground).map (atom D.S) : List CakeSlot) := by
    have := pieces_armLay D.S D.sP D.sQ
    unfold OLay.pieces at this
    rw [this]
  have hlo : (((D.loL).map Prod.fst : List CakeSlot) : Multiset CakeSlot) = (D.lo : List CakeSlot) := by
    simp [LD2.loL, List.map_map, Function.comp_def]
  simp only [LD2.parkL, List.map_cons, List.map_nil, coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [hg, hg, hsh, hpark, harm, hlo, hhome, ← hsp, tI_oth]
  abel

/-- Replacing a sublist by another pairwise disjoint list with the same set keeps a partition. -/
lemma pw_swap_mid {X L L' Z : List CakeSlot} (h : PwDisj (X ++ L ++ Z)) (hL' : PwDisj L')
    (hset : TK.slotListSet L' = TK.slotListSet L) :
    PwDisj (X ++ L' ++ Z) ∧ TK.slotListSet (X ++ L' ++ Z) = TK.slotListSet (X ++ L ++ Z) := by
  rw [pwDisj_append_iff, pwDisj_append_iff] at h
  obtain ⟨⟨hX, hL, hXL⟩, hZ, hXLZ⟩ := h
  rw [TK.slotListSet_append, Set.disjoint_union_left] at hXLZ
  refine ⟨?_, ?_⟩
  · rw [pwDisj_append_iff, pwDisj_append_iff, TK.slotListSet_append, Set.disjoint_union_left, hset]
    exact ⟨⟨hX, hL', hXL⟩, hZ, hXLZ⟩
  · rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_append,
      TK.slotListSet_append, hset]

end LD2Facts

section LD2Phys

open OracleEncBotStep2 OracleEncBotAudit

variable {n k : ℕ} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}

/-- What the cuts of the layouts guarantee physically. -/
structure LD2.CutOK (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation) (D : LD2 k) : Prop where
  stock : PreparedStockValid B V D.P D.S
  W_eq : D.W = B.bank
  lo_pw : PwDisj D.lo
  lo_set : TK.slotListSet D.lo = B.bank.toSet \ TK.slotListSet (Ulist D.S)
  base : OracleLastEnclosed.IsGrantPartition (atom D.S .baseR) D.base
  sg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom D.S (.sp (tI a))) (D.sg a)
  wg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom D.S (.sp (wI a))) (D.wg a)

/-- The pieces of a layout, the leftover and the reserve partition the working slot. -/
theorem LD2.cover {D : LD2 k} (h : D.CutOK B V) (a : Fin 2) :
    PwDisj (stockPart D.S D.base (D.sg a) (D.wg a) a ++ D.lo ++ [D.S.C0]) ∧
      TK.slotListSet (stockPart D.S D.base (D.sg a) (D.wg a) a ++ D.lo ++ [D.S.C0]) =
        D.W.toSet := by
  obtain ⟨hpw, hcov⟩ := layOf_cover h.stock h.base (h.sg a) (h.wg a) (d := D.d) D.sP D.sQ
  rw [layOf_pieces] at hpw hcov
  have hlo : TK.slotListSet D.lo = TK.slotListSet (OracleDenseC2Prelim.lo D.S B.bank) := by
    rw [h.lo_set, OracleDenseC2Prelim.lo_set]
  have := pw_swap_mid (X := stockPart D.S D.base (D.sg a) (D.wg a) a) (L := OracleDenseC2Prelim.lo D.S B.bank)
    (Z := [D.S.C0]) (by simpa [stockPart, List.append_assoc] using hpw) h.lo_pw hlo
  refine ⟨this.1, ?_⟩
  rw [this.2, h.W_eq]
  simpa [stockPart, List.append_assoc] using hcov

/-- **A source description is a physical layout of the working slot.** -/
theorem LD2.srcL_phys {D : LD2 k} (h : D.CutOK B V) (a : Fin 2) :
    Lay.Phys D.W.toSet (D.srcL a) := by
  obtain ⟨hpw, hcov⟩ := D.cover h a
  have hp := LD2.srcL_slots_perm D a
  have hpw' := pw_perm hp.symm hpw
  have hcov' : TK.slotListSet (Lay.slots (D.srcL a) ++
      (if D.S.kind = .equal then [D.S.C0] else [])) = D.W.toSet := by
    rw [OracleEncBotDebitLay.slotListSet_perm hp]; exact hcov
  refine ⟨(List.pairwise_append.mp hpw').1, ?_⟩
  by_cases he : D.S.kind = .equal
  · rw [ite_eq_left he] at hcov'
    rw [TK.slotListSet_append, TK.slotListSet_singleton, (h.stock.hEqual he).2.1,
      Set.union_empty] at hcov'
    exact hcov'
  · rw [ite_eq_right he, List.append_nil] at hcov'
    exact hcov'

lemma grantsOf_ownedLay_grantLay (g : Fin k → CakeSlot) (t : Fin k) :
    (EncTwoLayouts.ownedLay (grantLay g)).grantsOf t = [g t] := by
  unfold EncTwoLayouts.ownedLay grantLay Lay.grantsOf
  rw [List.map_map, List.filter_map, List.map_map]
  have : ((List.finRange k).filter ((Lay.owns t) ∘ ((fun p : CakeSlot × Fin k =>
      (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) ∘ fun t' => (g t', t')))) = [t] := by
    have he : ((Lay.owns t) ∘ ((fun p : CakeSlot × Fin k => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) ∘
        fun t' => (g t', t'))) = fun t' => decide (t' = t) := by
      funext t'; simp [Lay.owns]
    rw [he, List.filter_eq, List.count_finRange]
    rfl
  rw [this]
  simp

/-- The grant of title `t` in a source description: its fixed holding, its arms and its grant of
`W_a`. -/
lemma LD2.srcL_grantsOf (D : LD2 k) (a : Fin 2) (t : Fin k) :
    ((D.srcL a).grantsOf t).Perm (D.fixG a t ++ D.armsAt t ++ [D.wg a t]) := by
  have hheld : D.heldC.grantsOf t = [] := by
    unfold LD2.heldC Lay.grantsOf
    split_ifs <;> simp [Lay.owns]
  have hgl := grantsOf_ownedLay_grantLay (D.wg a) t
  have harm : (EncTwoLayouts.ownedLay (armLay D.S D.sP D.sQ)).grantsOf t = D.armsAt t :=
    grantsOf_ownedLay _ t
  unfold LD2.srcL LD2.fixG LD2.fixLay LD2.coreF
  simp only [Lay.grantsOf, List.filter_append, List.map_append, EncTwoLayouts.ownedLay,
    List.map_append] at hheld hgl harm ⊢
  rw [hheld, hgl, harm, List.append_nil]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

end LD2Phys
/-! ### The destination descriptions of a witness

A witness of row `i` lives on two of the four whole special slots that layout `b` parks at the
depot (the other working slot, the two spares and the calibration host). Its destination
description is layout `b` with these two hosts split into the arms and their complements. The
default witness `wit0` uses the other working slot and its spare, and splits the calibration host at
the prefix of a failed calibration. -/

section WitList

variable {α : Type} [DecidableEq α]

/-- Two distinct members of a duplicate-free list can be moved to its front. -/
lemma perm_two_filter {l : List α} (hl : l.Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : l.Perm (x :: y :: l.filter (fun z => z ≠ x ∧ z ≠ y)) := by
  have hnd : (x :: y :: l.filter (fun z => z ≠ x ∧ z ≠ y)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hl.filter _⟩⟩
    · simp only [List.mem_cons, List.mem_filter, not_or]
      exact ⟨hxy, fun h => by simp at h⟩
    · simp only [List.mem_filter]
      exact fun h => by simp at h
  refine (List.perm_ext_iff_of_nodup hl hnd).mpr fun z => ?_
  simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hz
    by_cases h1 : z = x
    · exact Or.inl h1
    · by_cases h2 : z = y
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hz, h1, h2⟩)
  · rintro (rfl | rfl | ⟨hz, -⟩)
    · exact hx
    · exact hy
    · exact hz

end WitList

namespace LD2

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ} (D : LD2 k)

/-- The indices of the four special slots parked at the depot in layout `b`. -/
def parkI (b : Fin 2) : List (Fin 8) := [wO b, LD.spI b, LD.spI (oth b), 7]

lemma parkI_nodup (b : Fin 2) : (parkI b).Nodup := by
  fin_cases b <;> decide

lemma parkL_eq (b : Fin 2) : D.parkL b = (parkI b).map fun z => (atom D.S (.sp z), D.d) := rfl

/-- The first witness host of destination `b`: `W_{1-b}`. -/
def hX (b : Fin 2) : CakeSlot := atom D.S (.sp (wO b))

/-- The second witness host of destination `b`: the spare of `W_{1-b}`. -/
def hY (b : Fin 2) : CakeSlot := atom D.S (.sp (LD.spI (oth b)))

/-- The calibration host, whole or split at the prefix `Z`. -/
def calE : Option CakeSlot → List (CakeSlot × Fin k)
  | none => [(atom D.S (.sp 7), D.d)]
  | some Z => ((SlotCut.minus (atom D.S (.sp 7)) Z).map fun S => (S, D.d)) ++ [(Z, D.d)]

/-- The home backups `1`, as owned entries. -/
def homes1 : List (CakeSlot × Fin k) := (List.finRange k).map fun t => (D.S.homeBackup (t, 1), t)

/-- The core of the default destination description of layout `b`. -/
def witCore (b : Fin 2) (cal : Option CakeSlot) : List (CakeSlot × Fin k) :=
  grantLay D.base ++ grantLay (D.wg b) ++ [(atom D.S (.sp (LD.spI b)), D.d)] ++ D.calE cal ++
    armLay D.S D.sP D.sQ ++ D.loL ++ D.homes1 ++ [(atom D.S (.sp (tI (oth b))), D.d)]

/-- **The default destination description of layout `b`**, with arms `X ⊆ hX b` and `Y ⊆ hY b`. -/
def witV (b : Fin 2) (X Y : CakeSlot) (cal : Option CakeSlot) : Lay k :=
  EncTwoLayouts.ownedLay (D.witCore b cal) ++ D.homeB 0 ++ splitE (D.hX b) X (Sum.inl D.d) ++
    splitE (D.hY b) Y (Sum.inl D.d) ++ shLay (fun s => D.sg b (D.σ s)) D.σ ++
    [(atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))] ++ D.heldC

/-- The entries of layout `b` other than the two default hosts and the calibration host. -/
def restR (b : Fin 2) : Lay k :=
  EncTwoLayouts.ownedLay (grantLay D.base ++ D.shellL (D.sg b) ++ [(atom D.S (.sp (LD.spI b)), D.d)] ++
    D.loL ++ armLay D.S D.sP D.sQ ++ grantLay (D.wg b)) ++ (D.homeB 0 ++ D.homeB 1) ++
    D.tailB b ++ D.heldC

/-- The core of the destination description of layout `b` with hosts the special slots `x, y`. -/
def witCoreH (b : Fin 2) (x y : Fin 8) : List (CakeSlot × Fin k) :=
  grantLay D.base ++ grantLay (D.wg b) ++
    ((parkI b).filter (fun z => z ≠ x ∧ z ≠ y)).map (fun z => (atom D.S (.sp z), D.d)) ++
    armLay D.S D.sP D.sQ ++ D.loL ++ D.homes1 ++ [(atom D.S (.sp (tI (oth b))), D.d)]

/-- **The destination description of layout `b` with hosts `x, y`** and arms `X ⊆ x`, `Y ⊆ y`. -/
def witVH (b : Fin 2) (x y : Fin 8) (X Y : CakeSlot) : Lay k :=
  EncTwoLayouts.ownedLay (D.witCoreH b x y) ++ D.homeB 0 ++
    splitE (atom D.S (.sp x)) X (Sum.inl D.d) ++ splitE (atom D.S (.sp y)) Y (Sum.inl D.d) ++
    shLay (fun s => D.sg b (D.σ s)) D.σ ++ [(atom D.S (.sp 6), (Sum.inl D.d : Fin k ⊕ ℝ))] ++
    D.heldC

/-- The entries of layout `b` other than the two hosts `x, y`. -/
def restH (b : Fin 2) (x y : Fin 8) : Lay k :=
  EncTwoLayouts.ownedLay (grantLay D.base ++ D.shellL (D.sg b) ++
    ((parkI b).filter (fun z => z ≠ x ∧ z ≠ y)).map (fun z => (atom D.S (.sp z), D.d)) ++
    D.loL ++ armLay D.S D.sP D.sQ ++ grantLay (D.wg b)) ++ (D.homeB 0 ++ D.homeB 1) ++
    D.tailB b ++ D.heldC

end LD2

section WitPhys2

open OracleEncBotStep2 OracleEncBotAudit

lemma ownedLay_app {k : ℕ} (L₁ L₂ : List (CakeSlot × Fin k)) :
    EncTwoLayouts.ownedLay (L₁ ++ L₂) = EncTwoLayouts.ownedLay L₁ ++ EncTwoLayouts.ownedLay L₂ := by
  simp [EncTwoLayouts.ownedLay]

variable {n k : ℕ} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}

lemma LD2.srcL_perm_hosts (D : LD2 k) (b : Fin 2) :
    (D.srcL b).Perm ((D.hX b, (Sum.inl D.d : Fin k ⊕ ℝ)) :: (D.hY b, (Sum.inl D.d : Fin k ⊕ ℝ)) ::
      (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: D.restR b) := by
  unfold LD2.srcL LD2.restR LD2.coreF LD2.coreN LD2.hX LD2.hY LD2.parkL
  rw [← Multiset.coe_eq_coe]
  simp only [EncTwoLayouts.ownedLay, List.map_append, List.map_cons, List.map_nil,
    ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
  abel

lemma LD2.srcL_perm_hostsH (D : LD2 k) (b : Fin 2) {x y : Fin 8} (hx : x ∈ LD2.parkI b)
    (hy : y ∈ LD2.parkI b) (hxy : x ≠ y) :
    (D.srcL b).Perm ((atom D.S (.sp x), (Sum.inl D.d : Fin k ⊕ ℝ)) ::
      (atom D.S (.sp y), (Sum.inl D.d : Fin k ⊕ ℝ)) :: D.restH b x y) := by
  set g : Fin 8 → CakeSlot × (Fin k ⊕ ℝ) := fun z => (atom D.S (.sp z), Sum.inl D.d) with hg
  have hp : (((LD2.parkI b).map g : List _) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
      {g x} + {g y} + ((((LD2.parkI b).filter (fun z => z ≠ x ∧ z ≠ y)).map g : List _) :
        Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
    rw [Multiset.coe_eq_coe.mpr ((perm_two_filter (LD2.parkI_nodup b) hx hy hxy).map g)]
    simp only [List.map_cons, coe_cons_eq]
    abel
  have hpark : (EncTwoLayouts.ownedLay (D.parkL b) : Lay k) = (LD2.parkI b).map g := by
    simp [EncTwoLayouts.ownedLay, LD2.parkL_eq, List.map_map, Function.comp_def, hg]
  have hpark2 : (EncTwoLayouts.ownedLay (((LD2.parkI b).filter (fun z => z ≠ x ∧ z ≠ y)).map
      (fun z => (atom D.S (.sp z), D.d))) : Lay k) =
      ((LD2.parkI b).filter (fun z => z ≠ x ∧ z ≠ y)).map g := by
    simp [EncTwoLayouts.ownedLay, List.map_map, Function.comp_def, hg]
  unfold LD2.srcL LD2.restH LD2.coreF LD2.coreN
  rw [← Multiset.coe_eq_coe]
  simp only [ownedLay_app]
  rw [hpark, hpark2]
  simp only [← Multiset.coe_add, coe_cons_eq, hp]
  abel

lemma LD2.calE_ok (D : LD2 k) (cal : Option CakeSlot)
    (hcal : ∀ Z, cal = some Z → Z.toSet ⊆ (atom D.S (.sp 7)).toSet) :
    ∀ {W : Set ℝ} {L₁ L₂ : Lay k},
      Lay.Phys W (L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂) →
        Lay.Phys W (L₁ ++ EncTwoLayouts.ownedLay (D.calE cal) ++ L₂) ∧
        ∀ t, TK.slotListSet ((L₁ ++ EncTwoLayouts.ownedLay (D.calE cal) ++ L₂).grantsOf t) =
          TK.slotListSet ((L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂).grantsOf t) := by
  intro W L₁ L₂ h
  cases cal with
  | none =>
    have e : L₁ ++ EncTwoLayouts.ownedLay (D.calE none) ++ L₂ =
        L₁ ++ (atom D.S (.sp 7), (Sum.inl D.d : Fin k ⊕ ℝ)) :: L₂ := by
      simp [LD2.calE, EncTwoLayouts.ownedLay]
    rw [e]; exact ⟨h, fun _ => rfl⟩
  | some Z =>
    have e : EncTwoLayouts.ownedLay (D.calE (some Z)) =
        splitE (atom D.S (.sp 7)) Z (Sum.inl D.d) := by
      simp [LD2.calE, EncTwoLayouts.ownedLay, splitE, List.map_map, Function.comp_def]
    rw [e]
    exact ⟨phys_split (hcal Z rfl) h, fun t => grantsOf_split_set (hcal Z rfl) t⟩

/-- **The default destination description is a physical layout with the grant sets of the
source.** -/
theorem LD2.witV_phys {D : LD2 k} (h : D.CutOK B V) (b : Fin 2) {X Y : CakeSlot}
    (hX : X.toSet ⊆ (D.hX b).toSet) (hY : Y.toSet ⊆ (D.hY b).toSet) (cal : Option CakeSlot)
    (hcal : ∀ Z, cal = some Z → Z.toSet ⊆ (atom D.S (.sp 7)).toSet) :
    Lay.Phys D.W.toSet (D.witV b X Y cal) ∧
      ∀ t, TK.slotListSet ((D.witV b X Y cal).grantsOf t) =
        TK.slotListSet ((D.srcL b).grantsOf t) := by
  have hp0 := LD2.srcL_perm_hosts D b
  have h0 := phys_perm hp0 (D.srcL_phys h b)
  set o : Fin k ⊕ ℝ := Sum.inl D.d
  set R := D.restR b
  have h1 := phys_split (L₁ := []) (L₂ := (D.hY b, o) :: (atom D.S (.sp 7), o) :: R) hX h0
  have g1 := fun t => grantsOf_split_set (L₁ := []) (L₂ := (D.hY b, o) ::
    (atom D.S (.sp 7), o) :: R) (o := o) hX t
  simp only [List.nil_append] at h1 g1
  have h2 := phys_split (L₁ := splitE (D.hX b) X o) (L₂ := (atom D.S (.sp 7), o) :: R) hY h1
  have g2 := fun t => grantsOf_split_set (L₁ := splitE (D.hX b) X o)
    (L₂ := (atom D.S (.sp 7), o) :: R) (o := o) hY t
  obtain ⟨h3, g3⟩ := D.calE_ok cal hcal (L₁ := splitE (D.hX b) X o ++ splitE (D.hY b) Y o)
    (L₂ := R) h2
  have hfin : (splitE (D.hX b) X o ++ splitE (D.hY b) Y o ++
      EncTwoLayouts.ownedLay (D.calE cal) ++ R).Perm (D.witV b X Y cal) := by
    unfold LD2.witV LD2.witCore
    simp only [R, LD2.restR, o]
    rw [← Multiset.coe_eq_coe]
    simp only [EncTwoLayouts.ownedLay, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
    have hsh : (((D.shellL (D.sg b)).map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) :
        Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((shLay (fun s => D.sg b (D.σ s)) D.σ : List (CakeSlot × (Fin k ⊕ ℝ))) :
          Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD2.shellL, shLay, List.map_map, Function.comp_def]
    have hh1 : (((D.homes1).map
        (fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ)))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((D.homeB 1 : List (CakeSlot × (Fin k ⊕ ℝ))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD2.homeB, LD2.homes1, shLay, List.map_map, Function.comp_def]
    rw [hsh, hh1]
    simp only [LD2.tailB, coe_cons_eq, Multiset.coe_nil, add_zero]
    abel
  refine ⟨phys_perm hfin h3, fun t => ?_⟩
  rw [← grantsOf_perm_set hfin t, g3 t, g2 t, g1 t, ← grantsOf_perm_set hp0 t]

/-- **A destination description with hosts `x, y` is a physical layout with the grant sets of the
source.** -/
theorem LD2.witVH_phys {D : LD2 k} (h : D.CutOK B V) (b : Fin 2) {x y : Fin 8}
    (hx : x ∈ LD2.parkI b) (hy : y ∈ LD2.parkI b) (hxy : x ≠ y) {X Y : CakeSlot}
    (hX : X.toSet ⊆ (atom D.S (.sp x)).toSet) (hY : Y.toSet ⊆ (atom D.S (.sp y)).toSet) :
    Lay.Phys D.W.toSet (D.witVH b x y X Y) ∧
      ∀ t, TK.slotListSet ((D.witVH b x y X Y).grantsOf t) =
        TK.slotListSet ((D.srcL b).grantsOf t) := by
  have hp0 := LD2.srcL_perm_hostsH D b hx hy hxy
  have h0 := phys_perm hp0 (D.srcL_phys h b)
  set o : Fin k ⊕ ℝ := Sum.inl D.d
  set R := D.restH b x y
  have h1 := phys_split (L₁ := []) (L₂ := (atom D.S (.sp y), o) :: R) hX h0
  have g1 := fun t => grantsOf_split_set (L₁ := []) (L₂ := (atom D.S (.sp y), o) :: R)
    (o := o) hX t
  simp only [List.nil_append] at h1 g1
  have h2 := phys_split (L₁ := splitE (atom D.S (.sp x)) X o) (L₂ := R) hY h1
  have g2 := fun t => grantsOf_split_set (L₁ := splitE (atom D.S (.sp x)) X o) (L₂ := R)
    (o := o) hY t
  have hfin : (splitE (atom D.S (.sp x)) X o ++ splitE (atom D.S (.sp y)) Y o ++ R).Perm
      (D.witVH b x y X Y) := by
    unfold LD2.witVH LD2.witCoreH
    simp only [R, LD2.restH, o]
    rw [← Multiset.coe_eq_coe]
    simp only [EncTwoLayouts.ownedLay, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
    have hsh : (((D.shellL (D.sg b)).map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))) :
        Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((shLay (fun s => D.sg b (D.σ s)) D.σ : List (CakeSlot × (Fin k ⊕ ℝ))) :
          Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD2.shellL, shLay, List.map_map, Function.comp_def]
    have hh1 : (((D.homes1).map
        (fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ)))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) =
        ((D.homeB 1 : List (CakeSlot × (Fin k ⊕ ℝ))) : Multiset (CakeSlot × (Fin k ⊕ ℝ))) := by
      simp [LD2.homeB, LD2.homes1, shLay, List.map_map, Function.comp_def]
    rw [hsh, hh1]
    simp only [LD2.tailB, coe_cons_eq, Multiset.coe_nil, add_zero]
    abel
  have h2' : Lay.Phys D.W.toSet (splitE (atom D.S (.sp x)) X o ++ splitE (atom D.S (.sp y)) Y o ++ R) := by
    simpa [List.append_assoc] using h2
  refine ⟨phys_perm hfin h2', fun t => ?_⟩
  rw [← grantsOf_perm_set hfin t]
  have g2' := g2 t
  simp only [List.append_assoc] at g2' ⊢
  rw [g2', g1 t, ← grantsOf_perm_set hp0 t]

end WitPhys2
/-! ## Part 4: The reference values of the fixed holdings

The reference buyer cuts the base remainder so that every title's holding, arms included, has the
same reference value. Since the reference buyer values every arm at `F σ_r(W)`, the fixed holding of
a title (without its arms) is worth that common value less `F σ_r(W)` per arm placed at it. -/

section RefVals2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {k : ℕ}

lemma sum_shellL2 (D : LD2 k) (v : CakeValuation) (g : Fin k → CakeSlot) (t : Fin k) :
    ((D.shellL g).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum = v.val (g t).toSet := by
  unfold LD2.shellL
  rw [List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_def]
  rw [show (∑ s, if D.σ s = t then v.val (g (D.σ s)).toSet else 0) =
      ∑ s, (fun u => if u = t then v.val (g u).toSet else 0) (D.σ s) from rfl,
    Equiv.sum_comp D.σ (fun u => if u = t then v.val (g u).toSet else 0)]
  simp [Finset.sum_ite_eq']

lemma homeB2_grantsOf (D : LD2 k) (b : Fin 2) (t : Fin k) :
    (D.homeB b).grantsOf t = [D.S.homeBackup (t, b)] := by
  unfold LD2.homeB shLay Lay.grantsOf
  rw [List.filter_map, List.map_map]
  have he : (Lay.owns t ∘ fun s => (D.S.homeBackup (s, b), (Sum.inl (id s) : Fin k ⊕ ℝ))) =
      fun s => decide (s = t) := by
    funext s; simp [Lay.owns]
  rw [he, List.filter_eq, List.count_finRange]
  rfl

lemma tailB2_grantsOf (D : LD2 k) (a : Fin 2) (t : Fin k) :
    (D.tailB a).grantsOf t =
      if D.d = t then [atom D.S (.sp (tI (oth a))), atom D.S (.sp 6)] else [] := by
  unfold LD2.tailB Lay.grantsOf
  by_cases h : D.d = t
  · simp [h, Lay.owns]
  · simp [h, Lay.owns]

/-- **The value of a fixed holding, block by block.** -/
lemma listVal_fixG2 (D : LD2 k) (v : CakeValuation) (a : Fin 2) (t : Fin k) :
    listVal v (D.fixG a t) =
      v.val (D.base t).toSet + v.val (D.sg a t).toSet +
        (if D.d = t then v.val (atom D.S (.sp (wO a))).toSet +
          v.val (atom D.S (.sp (LD.spI a))).toSet +
          v.val (atom D.S (.sp (LD.spI (oth a)))).toSet + v.val (atom D.S (.sp 7)).toSet else 0) +
        (if D.d = t then listVal v D.lo else 0) +
        v.val (D.S.homeBackup (t, 0)).toSet + v.val (D.S.homeBackup (t, 1)).toSet +
        (if D.d = t then v.val (atom D.S (.sp (tI (oth a)))).toSet +
          v.val (atom D.S (.sp 6)).toSet else 0) := by
  unfold LD2.fixG LD2.fixLay
  rw [grantsOf_app, grantsOf_app, grantsOf_app, grantsOf_ownedLay, homeB2_grantsOf, homeB2_grantsOf,
    tailB2_grantsOf, listVal_append, listVal_append, listVal_append, listVal_hold]
  unfold LD2.coreN
  simp only [List.map_append, List.sum_append, sum_grantLay, sum_shellL2]
  have hlo : ((D.loL).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      if D.d = t then listVal v D.lo else 0 := sum_atDepot v _ D.d t
  rw [hlo]
  have hpark : ((D.parkL a).map fun x => if x.2 = t then v.val x.1.toSet else 0).sum =
      if D.d = t then v.val (atom D.S (.sp (wO a))).toSet +
        v.val (atom D.S (.sp (LD.spI a))).toSet +
        v.val (atom D.S (.sp (LD.spI (oth a)))).toSet + v.val (atom D.S (.sp 7)).toSet else 0 := by
    unfold LD2.parkL
    by_cases h : D.d = t
    · simp [h]; ring
    · simp [h]
  rw [hpark]
  have hs : listVal v [D.S.homeBackup (t, 0)] = v.val (D.S.homeBackup (t, 0)).toSet := by
    simp [listVal]
  have hs1 : listVal v [D.S.homeBackup (t, 1)] = v.val (D.S.homeBackup (t, 1)).toSet := by
    simp [listVal]
  rw [hs, hs1]
  have ht : listVal v (if D.d = t then [atom D.S (.sp (tI (oth a))), atom D.S (.sp 6)] else []) =
      if D.d = t then v.val (atom D.S (.sp (tI (oth a)))).toSet + v.val (atom D.S (.sp 6)).toSet
        else 0 := by
    by_cases h : D.d = t
    · simp [h, listVal]
    · simp [h, listVal]
  rw [ht]

/-- The number of arms placed at title `t`. -/
def nArm (D : LD2 k) (t : Fin k) : ℕ :=
  (Finset.univ.filter fun s => D.sP s = t).card + (Finset.univ.filter fun s => D.sQ s = t).card

/-- The value of the arms at a title. -/
lemma listVal_armsAt (D : LD2 k) (v : CakeValuation) (t : Fin k) :
    listVal v (D.armsAt t) =
      ∑ s, ((if D.sP s = t then v.val (D.S.fgLeft s).toSet else 0) +
        (if D.sQ s = t then v.val (D.S.fgRight s).toSet else 0)) := by
  unfold LD2.armsAt
  rw [listVal_hold, sum_armLay]

lemma length_armsAt (D : LD2 k) (t : Fin k) : (D.armsAt t).length = nArm D t := by
  unfold LD2.armsAt nArm
  rw [length_hold, count_armLay]

end RefVals2

section RefFix2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The reference buyer values every stock slot at `F σ_r(W)`. -/
lemma ref_atom2 {D : LD2 k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) :
    (∀ i : Fin 8, (V (refR inp)).val (atom D.S (.sp i)).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ t b, (V (refR inp)).val (D.S.homeBackup (t, b)).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ s, (V (refR inp)).val (D.S.fgLeft s).toSet = D.P.F * sv inp.r_ref) ∧
    (∀ s, (V (refR inp)).val (D.S.fgRight s).toSet = D.P.F * sv inp.r_ref) := by
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * sv inp.r_ref := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  refine ⟨fun i => ?_, fun t b => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨r, -, hr⟩ := sp_eq_pub h i
    rw [hraw]
    show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      (D.S.specialSlots.slotAt i).toSet * sv inp.r_ref = _
    rw [hr, ← hPr, h.hPubRef r]
  · rw [hraw, ← hPr, h.hHomeRef (t, b)]
  · rw [hraw, ← hPr, (h.hFgRef s).1]
  · rw [hraw, ← hPr, (h.hFgRef s).2]

/-- **Every fixed holding has the same reference value up to its arms**: the common value
`C_ref σ_r(W)` less `F σ_r(W)` per arm, when the reference buyer cuts the base remainder by the
balanced fractions. -/
theorem refFix2_eq {D : LD2 k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) D.lo = φ * sv inp.r_ref) (a : Fin 2) (t : Fin k) :
    listVal (V (refR inp)) (D.fixG a t) =
      ((vR + ∑ l, oMass D.P.F φ D.sP D.sQ D.d l) / k - D.P.F / k - (nArm D t : ℝ) * D.P.F) *
        sv inp.r_ref := by
  obtain ⟨hsp, hhome, -, -⟩ := ref_atom2 hpos h hPr
  rw [listVal_fixG2, hbase, hsg, hhome, hhome, hlo]
  simp only [hsp]
  unfold baseFracD oMass nArm
  push_cast
  by_cases hd : D.d = t
  · simp only [hd, ite_true]; ring
  · simp only [hd, ite_false]; ring

/-- The reference value of the arms at a title is `F σ_r(W)` per arm. -/
lemma ref_armsAt {D : LD2 k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) (t : Fin k) :
    listVal (V (refR inp)) (D.armsAt t) = (nArm D t : ℝ) * (D.P.F * sv inp.r_ref) := by
  obtain ⟨-, -, hL, hR⟩ := ref_atom2 hpos h hPr
  rw [listVal_armsAt]
  simp only [hL, hR]
  rw [Finset.sum_add_distrib, sum_ite_card, sum_ite_card]
  unfold nArm
  push_cast
  ring

/-- The reference value of `W_a` is `F σ_r(W)`. -/
lemma ref_W2 {D : LD2 k} (hpos : ∀ a, 0 < sv a)
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) (a : Fin 2) :
    (V (refR inp)).val (D.Wa a).toSet = D.P.F * sv inp.r_ref :=
  (ref_atom2 hpos h hPr).1 _

end RefFix2
/-! ## Part 5: The piece tests of the fixed holdings -/

section PieceTests2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The piece tests of layout `a` pass: every incoming class of each title values every fixed
piece of the title within `δ` of the reference, in units of the working slot. -/
def PassFix2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (a : Fin 2) : Prop :=
  ∀ t, ∀ r ∈ OracleDensePrelim.readerReps inp t, ∀ S ∈ D.fixG a t,
    |(V (inp.reader r)).val S.toSet / sv r - (V (refR inp)).val S.toSet / sv inp.r_ref| ≤
      OracleDensePrelim.δt k

lemma listVal_div (v : CakeValuation) (L : List CakeSlot) (c : ℝ) :
    listVal v L / c = (L.map fun S => v.val S.toSet / c).sum := by
  unfold listVal
  induction L with
  | nil => simp
  | cons S L ih => simp [List.map_cons, List.sum_cons, add_div, ih]

lemma abs_sum_sub_le {L : List CakeSlot} (f g : CakeSlot → ℝ) {δ : ℝ}
    (h : ∀ S ∈ L, |f S - g S| ≤ δ) :
    |(L.map f).sum - (L.map g).sum| ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons S L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h S List.mem_cons_self
      have h2 := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
      have : |f S + (L.map f).sum - (g S + (L.map g).sum)| ≤
          |f S - g S| + |(L.map f).sum - (L.map g).sum| := by
        rw [show f S + (L.map f).sum - (g S + (L.map g).sum) =
          (f S - g S) + ((L.map f).sum - (L.map g).sum) by ring]
        exact abs_add_le _ _
      push_cast
      linarith

/-- **After the piece tests, a row values each fixed holding close to the reference.** -/
lemma fix_close2 (hinp : inp.Valid j₀ V) {D : LD2 k} {a : Fin 2}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpass : PassFix2 V inp sv D a) {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) :
    |listVal (V (inp.reader i)) (D.fixG a t) / sv i -
        listVal (V (refR inp)) (D.fixG a t) / sv inp.r_ref| ≤
      (D.fixG a t).length * OracleDensePrelim.δt k := by
  have hrep := OracleDenseStockPrelim.rep_mem_readerReps inp hit
  have hrd : inp.reader (OracleDenseStockPrelim.rep inp i) = inp.reader i :=
    OracleDenseStockPrelim.reader_rep hinp i
  have hsvr : sv (OracleDenseStockPrelim.rep inp i) = sv i := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  rw [listVal_div, listVal_div]
  refine abs_sum_sub_le _ _ fun S hS => ?_
  have := hpass t _ hrep S hS
  rw [hrd, hsvr] at this
  exact this

end PieceTests2


section FixLen2

open OracleEncBotStep2 OracleEncBotAudit

variable {k : ℕ}

lemma fixG2_length_le (D : LD2 k) (a : Fin 2) (t : Fin k) :
    (D.fixG a t).length ≤ (D.fixLay a).length := by
  unfold LD2.fixG Lay.grantsOf
  rw [List.length_map]
  exact List.length_filter_le _ _

lemma fixLay2_length (D : LD2 k) (a : Fin 2) :
    (D.fixLay a).length = 4 * k + 6 + D.lo.length := by
  unfold LD2.fixLay LD2.coreN LD2.homeB LD2.tailB EncTwoLayouts.ownedLay shLay LD2.parkL LD2.loL
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange]
  have h1 : (grantLay D.base).length = k := by simp [grantLay]
  have h2 : (D.shellL (D.sg a)).length = k := by simp [LD2.shellL]
  rw [h1, h2]
  omega

end FixLen2

/-! ### Reading and testing the fixed holdings (without the arms) -/

section FixRead2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

open Classical in
/-- The readings of the fixed pieces of layout `a`: every piece of title `t` in every incoming
class of `t`, and in the reference. -/
noncomputable def fixKeys2 (D : LD2 k) (a : Fin 2) : List (Fin k × CakeSlot) :=
  (List.finRange k).flatMap fun t =>
    ((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).flatMap fun r =>
      (D.fixG a t).map fun S => (r, S)

lemma mem_fixKeys2 {D : LD2 k} {a : Fin 2} {t : Fin k} {S : CakeSlot} (hS : S ∈ D.fixG a t)
    {r : Fin k} (hr : r ∈ OracleDensePrelim.readerReps inp t ∨ r = inp.r_ref) :
    (r, S) ∈ fixKeys2 inp D a := by
  classical
  unfold fixKeys2
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_flatMap.mpr ⟨r, ?_, ?_⟩⟩
  · rcases hr with hr | hr
    · exact List.mem_append_left _ (Finset.mem_toList.mpr hr)
    · exact List.mem_append_right _ (by simp [hr])
  · exact List.mem_map.mpr ⟨S, hS, rfl⟩

open Classical in
/-- **Read the fixed pieces of both layouts.** -/
noncomputable def fixRead2 (D : LD2 k) : RWTree n (Fin k × CakeSlot → ℝ) :=
  OracleDenseStockPrelim.readKeys (fun x => inp.reader x.1) (fun x => x.2)
    (fixKeys2 inp D 0 ++ fixKeys2 inp D 1)

open Classical in
/-- The placed readings of layout `a` computed from the piece readings. -/
noncomputable def pvOf2 (D : LD2 k) (pv : Fin k × CakeSlot → ℝ) (a : Fin 2) (r t : Fin k) : ℝ :=
  ((D.fixG a t).map fun S => pv (r, S)).sum

/-- A failed piece test: an incoming class and the reference value a fixed piece differently. -/
def FixBad2 (sv : Fin k → ℝ) (D : LD2 k) (pv : Fin k × CakeSlot → ℝ) (x : Fin 2 × Fin k × Fin k × CakeSlot) :
    Prop :=
  x.2.2.1 ∈ OracleDensePrelim.readerReps inp x.2.1 ∧ x.2.2.2 ∈ D.fixG x.1 x.2.1 ∧
    OracleDensePrelim.δt k < |pv (x.2.2.1, x.2.2.2) / sv x.2.2.1 - pv (inp.r_ref, x.2.2.2) / sv inp.r_ref|

open Classical in
/-- **The piece tests**: a failed test is a discrepancy on the piece between the class and the
reference; otherwise the stage continues with the readings. -/
noncomputable def fixStage2 (sv : Fin k → ℝ) (D : LD2 k) : ExD n k (Fin k × CakeSlot → ℝ) :=
  (fixRead2 inp D).map fun pv =>
    if h : ∃ x, FixBad2 inp sv D pv x then
      .error (.discrepancy h.choose.2.2.2 h.choose.2.2.1 inp.r_ref)
    else .ok pv

variable {inp}

lemma fixKeys_length2 (D : LD2 k) (a : Fin 2) :
    (fixKeys2 inp D a).length ≤ ∑ t, ((OracleDensePrelim.readerReps inp t).card + 1) *
      (D.fixLay a).length := by
  classical
  unfold fixKeys2
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [List.length_flatMap]
  have : ∀ r ∈ (OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref],
      ((D.fixG a t).map fun S => (r, S)).length ≤ (D.fixLay a).length := by
    intro r _
    rw [List.length_map]; exact fixG2_length_le D a t
  calc (((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).map
        fun r => ((D.fixG a t).map fun S => (r, S)).length).sum ≤
      (((OracleDensePrelim.readerReps inp t).toList ++ [inp.r_ref]).map
        fun _ => (D.fixLay a).length).sum := by
        apply List.sum_le_sum
        intro r hr
        exact this r hr
    _ = ((OracleDensePrelim.readerReps inp t).card + 1) * (D.fixLay a).length := by
        simp [List.sum_replicate, Finset.length_toList]
        ring

/-- What the piece stage guarantees: the readings, and every test passed. -/
def FixPost2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (pv : Fin k × CakeSlot → ℝ) : Prop :=
  (∀ a, ∀ x ∈ fixKeys2 inp D a, pv x = (V (inp.reader x.1)).val x.2.toSet) ∧
    ∀ x, ¬ FixBad2 inp sv D pv x

theorem fixStage_spec2 {V : Fin n → CakeValuation} {j₀ : ℕ} {C_w : ℝ} (_hinp : inp.Valid j₀ V)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (D : LD2 k)
    (hsub : ∀ a t, ∀ S ∈ D.fixG a t, S.toSet ⊆ inp.W_slot.toSet) :
    SpecDep V (fun r q => q ≤ (fixKeys2 inp D 0).length + (fixKeys2 inp D 1).length ∧
      PostD (fun o => o.Sem C_w V inp) (FixPost2 V inp sv D) r) (fixStage2 inp sv D) := by
  classical
  unfold fixStage2 fixRead2
  have h := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
    (fun x => x.2) (fixKeys2 inp D 0 ++ fixKeys2 inp D 1)
  rw [List.length_append] at h
  refine (SpecDep.of_spec h).map fun pv q ⟨hpv, hq⟩ => ⟨hq, ?_⟩
  split_ifs with hbad
  · obtain ⟨hr, hS, hgap⟩ := hbad.choose_spec
    set x := hbad.choose
    have hkey1 : (x.2.2.1, x.2.2.2) ∈ fixKeys2 inp D 0 ++ fixKeys2 inp D 1 := by
      rcases fin2_cases x.1 with h0 | h1
      · exact List.mem_append_left _ (mem_fixKeys2 inp (h0 ▸ hS) (Or.inl hr))
      · exact List.mem_append_right _ (mem_fixKeys2 inp (h1 ▸ hS) (Or.inl hr))
    have hkey2 : (inp.r_ref, x.2.2.2) ∈ fixKeys2 inp D 0 ++ fixKeys2 inp D 1 := by
      rcases fin2_cases x.1 with h0 | h1
      · exact List.mem_append_left _ (mem_fixKeys2 inp (h0 ▸ hS) (Or.inr rfl))
      · exact List.mem_append_right _ (mem_fixKeys2 inp (h1 ▸ hS) (Or.inr rfl))
    rw [hpv _ hkey1, hpv _ hkey2] at hgap
    refine ⟨hsub _ _ _ hS, ?_⟩
    rw [disc_eq, ← δt_eq_ypow]
    have e1 : inp.mval V x.2.2.1 inp.W_slot.toSet = sv x.2.2.1 := (hsv _).symm
    have e2 : inp.mval V inp.r_ref inp.W_slot.toSet = sv inp.r_ref := (hsv _).symm
    rw [e1, e2]
    exact hgap.le
  · push Not at hbad
    refine ⟨fun a x hx => ?_, fun x hx => ?_⟩
    · rcases fin2_cases a with rfl | rfl
      · exact hpv x (List.mem_append_left _ hx)
      · exact hpv x (List.mem_append_right _ hx)
    · exact hbad x hx

/-- After the piece stage, the tests of each layout pass and the placed readings are exact. -/
lemma FixPost2.pass {V : Fin n → CakeValuation} {sv : Fin k → ℝ} {D : LD2 k}
    {pv : Fin k × CakeSlot → ℝ} (h : FixPost2 V inp sv D pv) (a : Fin 2) :
    PassFix2 V inp sv D a := by
  intro t r hr S hS
  have h1 := h.1 a (r, S) (mem_fixKeys2 inp hS (Or.inl hr))
  have h2 := h.1 a (inp.r_ref, S) (mem_fixKeys2 inp hS (Or.inr rfl))
  have h3 := h.2 (a, t, r, S)
  simp only [FixBad2, not_and, not_lt] at h3
  have := h3 hr hS
  rw [h1, h2] at this
  exact this

lemma FixPost2.pv_eq {V : Fin n → CakeValuation} {sv : Fin k → ℝ} {D : LD2 k}
    {pv : Fin k × CakeSlot → ℝ} (h : FixPost2 V inp sv D pv) (a : Fin 2) (t : Fin k) :
    ∀ r ∈ OracleDensePrelim.readerReps inp t,
      pvOf2 D pv a r t = listVal (V (inp.reader r)) (D.fixG a t) := by
  intro r hr
  unfold pvOf2 listVal
  congr 1
  refine List.map_congr_left fun S hS => ?_
  exact h.1 a (r, S) (mem_fixKeys2 inp hS (Or.inl hr))

end FixRead2
/-! ## Part 6: The face marks

Every arm is credited the cap `F + δ_raw` (in units of the row's `σ(W)`) at the title where it is
placed, and every incoming class marks on each working slot, for every arm, a prefix worth the cap
less the class's value of the arm (Section F.4, "face debit"). The reference buyer reads the marks.
The marks do not depend on where the arms are placed, so the reference model of a layout is known
for every orientation of the pairs. -/

section Face

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ}

/-- The site of arm `x = (s, b)`: `P_s` (`b = 0`) at `sP s`, `Q_s` (`b = 1`) at `sQ s`. -/
def LD2.site (D : LD2 k) (x : Fin D.S.numForeground × Fin 2) : Fin k :=
  if x.2 = 0 then D.sP x.1 else D.sQ x.1

/-- The arm `x` as a slot. -/
def armSlot {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (x : Fin S.numForeground × Fin 2) : CakeSlot := atom S (.arm x.1 x.2)

/-- A row's reading of arm `x`, from the readings `fg` of both arms of every pair. -/
noncomputable def armV {nf : ℕ} (fg : Fin k → Fin nf → ℝ × ℝ) (i : Fin k) (x : Fin nf × Fin 2) : ℝ :=
  if x.2 = 0 then (fg i x.1).1 else (fg i x.1).2

/-- The face target of arm `x` for row `r`: the cap `Fd σ_r(W)` less the row's value of the arm. -/
noncomputable def faceTgt {nf : ℕ} (Fd : ℝ) (sv : Fin k → ℝ) (fg : Fin k → Fin nf → ℝ × ℝ)
    (p : (Fin nf × Fin 2) × Fin k) : ℝ :=
  Fd * sv p.2 - armV fg p.2 p.1

/-- All arms. -/
def armList (nf : ℕ) : List (Fin nf × Fin 2) := (List.finRange nf).flatMap fun s => [(s, 0), (s, 1)]

/-- All face keys: every arm, for every row. -/
def faceKeys (nf k : ℕ) : List ((Fin nf × Fin 2) × Fin k) :=
  (armList nf).flatMap fun x => (List.finRange k).map fun r => (x, r)

lemma mem_armList {nf : ℕ} (x : Fin nf × Fin 2) : x ∈ armList nf := by
  unfold armList
  rcases fin2_cases x.2 with h | h <;>
    exact List.mem_flatMap.mpr ⟨x.1, List.mem_finRange _, by simp [← h]⟩

lemma mem_faceKeys {nf : ℕ} (p : (Fin nf × Fin 2) × Fin k) : p ∈ faceKeys nf k :=
  List.mem_flatMap.mpr ⟨p.1, mem_armList _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

lemma length_armList (nf : ℕ) : (armList nf).length = 2 * nf := by
  simp [armList, List.length_flatMap]; ring

lemma length_faceKeys (nf k : ℕ) : (faceKeys nf k).length = 2 * nf * k := by
  unfold faceKeys
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    length_armList, smul_eq_mul]

variable (inp : EnclosedLevelInput n K k)

/-- **The face marks of a working slot `W`**: every row cuts, for every arm, the prefix of `W`
worth its face target, and the reference buyer reads every mark. -/
noncomputable def faceTree {nf : ℕ} (W : CakeSlot) (Fd : ℝ) (sv : Fin k → ℝ)
    (fg : Fin k → Fin nf → ℝ × ℝ) :
    RWTree n (((Fin nf × Fin 2) × Fin k → CakeSlot) × ((Fin nf × Fin 2) × Fin k → ℝ)) :=
  (cutGrid (fun p : (Fin nf × Fin 2) × Fin k => inp.reader p.2) W (faceTgt Fd sv fg)
      (faceKeys nf k)).bind fun FM =>
    (readKeys (fun _ : (Fin nf × Fin 2) × Fin k => refR inp) FM (faceKeys nf k)).map fun RF =>
      (FM, RF)

/-- What the face marks record. -/
structure FaceOK (V : Fin n → CakeValuation) {nf : ℕ} (W : CakeSlot) (Fd : ℝ)
    (sv : Fin k → ℝ) (fg : Fin k → Fin nf → ℝ × ℝ)
    (FM : (Fin nf × Fin 2) × Fin k → CakeSlot) (RF : (Fin nf × Fin 2) × Fin k → ℝ) : Prop where
  pre : ∀ p, IsPrefix W (FM p)
  val : ∀ p, (V (inp.reader p.2)).val (FM p).toSet = faceTgt Fd sv fg p
  ref : ∀ p, RF p = (V (refR inp)).val (FM p).toSet

theorem faceTree_spec (V : Fin n → CakeValuation) {nf : ℕ} (W : CakeSlot) (Fd : ℝ)
    (sv : Fin k → ℝ) (fg : Fin k → Fin nf → ℝ × ℝ)
    (htgt : ∀ p : (Fin nf × Fin 2) × Fin k,
      0 ≤ faceTgt Fd sv fg p ∧ faceTgt Fd sv fg p ≤ (V (inp.reader p.2)).val W.toSet) :
    RWTree.Spec V (fun FR => FaceOK inp V W Fd sv fg FR.1 FR.2)
      (2 * nf * k + 2 * nf * k) (faceTree inp W Fd sv fg) := by
  unfold faceTree
  have h1 := cutGrid_spec V (fun p : (Fin nf × Fin 2) × Fin k => inp.reader p.2) W
    (faceTgt Fd sv fg) (faceKeys nf k) fun p _ => htgt p
  rw [length_faceKeys] at h1
  refine h1.bind fun FM ⟨hpre, hval⟩ => ?_
  have h2 := readKeys_spec V (fun _ : (Fin nf × Fin 2) × Fin k => refR inp) FM (faceKeys nf k)
  rw [length_faceKeys] at h2
  refine h2.map fun RF hRF => ?_
  exact ⟨hpre, fun p => hval p (mem_faceKeys p), fun p => hRF p (mem_faceKeys p)⟩

/-- The face pieces of row `i` at title `l`: the marks of the arms placed at `l`, cut by the row's
incoming representative. -/
noncomputable def fcL (D : LD2 k) (FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot)
    (i l : Fin k) : List CakeSlot :=
  ((armList D.S.numForeground).filter fun x => D.site x = l).map fun x => FM (x, rep inp i)

/-- The reference buyer's value of the face pieces of row `i` at title `l`. -/
noncomputable def rfcL (D : LD2 k) (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ)
    (i l : Fin k) : ℝ :=
  (((armList D.S.numForeground).filter fun x => D.site x = l).map fun x => RF (x, rep inp i)).sum

end Face

section FaceFacts

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma sum_armList_filter (D : LD2 k) (f : Fin D.S.numForeground × Fin 2 → ℝ) (l : Fin k) :
    (((armList D.S.numForeground).filter fun x => D.site x = l).map f).sum =
      ∑ s, ((if D.sP s = l then f (s, 0) else 0) + (if D.sQ s = l then f (s, 1) else 0)) := by
  unfold armList
  rw [List.filter_flatMap, sum_flatMap', ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : D.site (s, 0) = D.sP s := by simp [LD2.site]
  have h1 : D.site (s, 1) = D.sQ s := by simp [LD2.site]
  by_cases hP : D.sP s = l <;> by_cases hQ : D.sQ s = l <;>
    simp [h0, h1, hP, hQ]

lemma length_fcL (D : LD2 k) (FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot)
    (i l : Fin k) : (fcL inp D FM i l).length = nArm D l := by
  have h := sum_armList_filter D (fun _ => (1 : ℝ)) l
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
  unfold fcL nArm
  rw [List.length_map]
  have h2 : (∑ s : Fin D.S.numForeground, ((if D.sP s = l then (1 : ℝ) else 0) +
      (if D.sQ s = l then 1 else 0))) =
      (((Finset.univ.filter fun s => D.sP s = l).card +
        (Finset.univ.filter fun s => D.sQ s = l).card : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    push_cast; ring
  rw [h2] at h
  exact_mod_cast h

lemma fcL_sub (D : LD2 k) {W : CakeSlot} {Fd : ℝ} {sv : Fin k → ℝ}
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ}
    {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
    {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ} (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) : ∀ S ∈ fcL inp D FM i l, S.toSet ⊆ W.toSet := by
  intro S hS
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hS
  exact (hF.pre _).subset

lemma ref_fcL (D : LD2 k) {W : CakeSlot} {Fd : ℝ} {sv : Fin k → ℝ}
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ}
    {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
    {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ} (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) : listVal (V (refR inp)) (fcL inp D FM i l) = rfcL inp D RF i l := by
  unfold fcL rfcL listVal
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  rw [hF.ref]

/-- The readings `fg` are the rows' values of the arms. -/
def FgExact (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ) :
    Prop :=
  ∀ i s, fg i s = ((V (inp.reader i)).val (S.fgLeft s).toSet, (V (inp.reader i)).val (S.fgRight s).toSet)

/-- **The row's value of its face pieces** is its cap of the arms at the title less its value of
the arms. -/
lemma listVal_fcL (hinp : inp.Valid j₀ V) (D : LD2 k) {W : CakeSlot} {Fd : ℝ} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ} (hfg : FgExact V inp D.S fg)
    {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
    {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ} (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) :
    listVal (V (inp.reader i)) (fcL inp D FM i l) =
      (nArm D l : ℝ) * (Fd * sv i) - listVal (V (inp.reader i)) (D.armsAt l) := by
  have hrd : inp.reader (rep inp i) = inp.reader i := reader_rep hinp i
  have hsvr : sv (rep inp i) = sv i := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  have hA : ∀ x, armV fg (rep inp i) x = armV fg i x := by
    intro x
    unfold armV
    rw [hfg, hfg, hrd]
  have e1 : listVal (V (inp.reader i)) (fcL inp D FM i l) =
      (((armList D.S.numForeground).filter fun x => D.site x = l).map
        fun x => Fd * sv i - armV fg i x).sum := by
    unfold fcL listVal
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    have hv := hF.val (x, rep inp i)
    simp only at hv
    rw [← hrd, hv]
    unfold faceTgt
    simp only
    rw [hsvr, hA]
  rw [e1, sum_armList_filter, listVal_armsAt]
  have hc : ((nArm D l : ℕ) : ℝ) * (Fd * sv i) =
      ∑ s, ((if D.sP s = l then Fd * sv i else 0) + (if D.sQ s = l then Fd * sv i else 0)) := by
    rw [Finset.sum_add_distrib, sum_ite_card, sum_ite_card]
    unfold nArm; push_cast; ring
  rw [hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold armV
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
  rw [hfg i s]
  split_ifs <;> ring

/-- **The true fixed score.** The recorded score, less the row's value of its face pieces, is the
score of the fixed holding together with the arms. -/
lemma sc_sub_fcL (hinp : inp.Valid j₀ V) {D : LD2 k} {a : Fin 2} {W : CakeSlot} {Fd : ℝ}
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ} (hfg : FgExact V inp D.S fg)
    {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
    {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ} (hF : FaceOK inp V W Fd sv fg FM RF)
    {R : DRec k} (hR : DRV inp V sv W (D.fixG a) (fun r l => (nArm D l : ℝ) * (Fd * sv r)) R)
    (hpw : ∀ l, (D.fixG a l ++ D.armsAt l).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    DRec.sc inp R i l - listVal (V (inp.reader i)) (fcL inp D FM i l) =
      inp.score V (fun t => D.fixG a t ++ D.armsAt t) i l := by
  have hpw1 : ∀ l, (D.fixG a l).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    fun l => (List.pairwise_append.mp (hpw l)).1
  rw [DRV.sc_eq hinp hR hpw1 hil, listVal_fcL hinp D hsv hfg hF i l]
  have hrd : inp.reader (rep inp i) = inp.reader i := reader_rep hinp i
  have hsvr : sv (rep inp i) = sv i := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [val_slotListSet_of_pw _ (hpw1 l), val_slotListSet_of_pw _ (hpw l), hsvr]
  simp only [List.map_append, List.sum_append]
  unfold listVal
  ring

end FaceFacts
/-! ## Part 7: The full reference model of a layout

The reference model of an entry is minus the reference value of its full debit pieces: the debit
intervals of `DRec` and the face pieces of the arms at the title. The reference buyer takes an
optimal matching of its model, and the least subsidies supporting it on the model raised by `α / k`
on a designated batch `Dset` (empty unless the layout must exhibit a batch, Section F.4). -/

section FullModel

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The full debit pieces of an entry: its debit intervals and the face pieces of the arms at the
title. -/
noncomputable def fullDeb (sv : Fin k → ℝ) (D : LD2 k) (W : CakeSlot) (R : DRec k)
    (FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot) (i l : Fin k) : List CakeSlot :=
  DRec.debits inp sv W R i l ++ fcL inp D FM i l

/-- The reference value of the full debit pieces, from the readings. -/
noncomputable def fullRef (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (i l : Fin k) : ℝ :=
  DRec.refDeb inp sv R i l + rfcL inp D RF i l

/-- The reference model of a layout, in units of its working slot. -/
noncomputable def modelF (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (i l : Fin k) : ℝ :=
  -(fullRef inp sv D R RF i l / R.rW)

/-- The optimal matching of the full model. -/
noncomputable def MoptF (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) : Fin k ≃ Fin k :=
  OracleDensePrelim.optMatch inp (modelF inp sv D R RF)

/-- The least subsidies supporting `MoptF` on the model raised on `Dset`. -/
noncomputable def psubF (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) (α : ℝ) :
    Fin k → ℝ :=
  inp.G.minSubsidy (BipOpenGraph.raisedTable (modelF inp sv D R RF) Dset α) (MoptF inp sv D R RF)

/-- The reference fraction of title `l`'s grant of the working slot. -/
noncomputable def wFracF (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) (α : ℝ)
    (l : Fin k) : ℝ :=
  psubF inp sv D R RF Dset α l + (1 - ∑ t, psubF inp sv D R RF Dset α t) / k

/-- The model passes the check of Section F.2: the subsidies total at most `1/4`, and no matched
debit holds four whole copies of the working slot in the reference measure. -/
def ModelOKF (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) (α : ℝ) :
    Prop :=
  ∑ l, psubF inp sv D R RF Dset α l ≤ 1 / 4 ∧
    ∀ i, fullRef inp sv D R RF i (MoptF inp sv D R RF i) < 4 * R.rW

lemma sum_wFracF (hk : 1 ≤ k) (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) (α : ℝ) :
    ∑ l, wFracF inp sv D R RF Dset α l = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold wFracF
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end FullModel

section FullModelFacts

open OracleDenseStockPrelim OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {D : LD2 k} {W : CakeSlot} {Fd : ℝ} {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ}
  {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
  {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ}
  {fixOf : Fin k → List CakeSlot} {X : Fin k → Fin k → ℝ} {R : DRec k}

/-- The reference value of the full debit pieces is computed from the readings. -/
lemma fullRef_eq (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) :
    fullRef inp sv D R RF i l = listVal (V (refR inp)) (fullDeb inp sv D W R FM i l) := by
  unfold fullRef fullDeb
  rw [OracleDenseAuditG3.listVal_append, DRV.refDeb_eq hinp hR hW, ref_fcL D hF]

lemma fullRef_nonneg (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) : 0 ≤ fullRef inp sv D R RF i l := by
  rw [fullRef_eq hinp hR hW hF]; exact OracleDenseAuditG3.listVal_nonneg _ _

lemma refDeb_le_fullRef (hF : FaceOK inp V W Fd sv fg FM RF) (i l : Fin k) :
    DRec.refDeb inp sv R i l ≤ fullRef inp sv D R RF i l := by
  unfold fullRef
  have : 0 ≤ rfcL inp D RF i l := by
    rw [← ref_fcL D hF]; exact OracleDenseAuditG3.listVal_nonneg _ _
  linarith

lemma length_fullDeb (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    (fullDeb inp sv D W R FM i l).length ≤ 5 + nArm D l := by
  unfold fullDeb
  rw [List.length_append, length_fcL]
  have := DRV.debits_length hR hW i l
  omega

lemma fullDeb_sub (hR : DRV inp V sv W fixOf X R) (hF : FaceOK inp V W Fd sv fg FM RF)
    (i l : Fin k) : ∀ S ∈ fullDeb inp sv D W R FM i l, S.toSet ⊆ W.toSet := by
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · exact DRV.debits_sub hR i l S hS
  · exact fcL_sub D hF i l S hS

lemma modelF_le_zero (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (hF : FaceOK inp V W Fd sv fg FM RF)
    (hrW : 0 < R.rW) (i l : Fin k) : modelF inp sv D R RF i l ≤ 0 := by
  unfold modelF
  have := fullRef_nonneg hinp hR hW hF i l
  have : 0 ≤ fullRef inp sv D R RF i l / R.rW := div_nonneg this hrW.le
  linarith

lemma MoptF_spec (hinp : inp.Valid j₀ V) :
    MoptF inp sv D R RF ∈ inp.G.perfectMatchings ∧
      BipOpenGraph.matchingScore (modelF inp sv D R RF) (MoptF inp sv D R RF) =
        inp.G.maxMatchingScore (OracleDensePrelim.perfectMatchings_nonempty hinp)
          (modelF inp sv D R RF) :=
  OracleDensePrelim.optMatch_spec hinp _

/-- A designated batch of the model: edges of forcing loss at least `α`. -/
def BatchOK (hinp : inp.Valid j₀ V) (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) (α : ℝ) :
    Prop :=
  0 < α ∧ Dset ⊆ inp.G.edges ∧ ∀ i l, (i, l) ∈ Dset →
    inp.G.HasForcingLossAtLeast (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (modelF inp sv D R RF) α i l

lemma batchOK_empty (hinp : inp.Valid j₀ V) {α : ℝ} (hα : 0 < α) :
    BatchOK hinp sv D R RF ∅ α :=
  ⟨hα, Finset.empty_subset _, fun _ _ h => absurd h (Finset.notMem_empty _)⟩

/-- **The plan of a layout**: the subsidies support the optimal matching on the model, leave slack
`α / k` at the designated batch, and are bounded by the row shortfalls of any perfect matching. -/
theorem plan_facts (hinp : inp.Valid j₀ V) {Dset : Finset (Fin k × Fin k)} {α : ℝ}
    (hB : BatchOK hinp sv D R RF Dset α) :
    inp.G.IsSupportingSubsidy (modelF inp sv D R RF) (MoptF inp sv D R RF)
        (psubF inp sv D R RF Dset α) ∧
      (∀ i l, (i, l) ∈ Dset → α / k ≤ BipOpenGraph.supportSlack (modelF inp sv D R RF)
        (MoptF inp sv D R RF) (psubF inp sv D R RF Dset α) i l) ∧
      ∀ {M₀ : Fin k ≃ Fin k}, inp.G.IsPerfectMatching M₀ →
        ∑ l, psubF inp sv D R RF Dset α l ≤
          (k : ℝ) * (∑ i, inp.G.rowShortfall (modelF inp sv D R RF) M₀ i + α) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMm, hopt⟩ := MoptF_spec (sv := sv) (D := D) (R := R) (RF := RF) hinp
  obtain ⟨hα, hDG, hloss⟩ := hB
  refine ⟨inp.G.isSupportingSubsidy_raisedTable_minSubsidy hMne _ hMm hopt hα hloss,
    fun i l hil => ?_, fun {M₀} hM₀ => ?_⟩
  · have := inp.G.supportSlack_raisedTable_minSubsidy hMne _ hMm hopt hα hDG hloss hil
    rw [hcard] at this; exact this
  · have hopt' := inp.G.matchingScore_raisedTable_eq_maxMatchingScore hMne _ hα hloss hMm hopt
    have hM₀m : M₀ ∈ inp.G.perfectMatchings := BipOpenGraph.mem_perfectMatchings.mpr hM₀
    have heach : ∀ l, psubF inp sv D R RF Dset α l ≤
        ∑ i, inp.G.rowShortfall (BipOpenGraph.raisedTable (modelF inp sv D R RF) Dset α) M₀ i :=
      fun l => inp.G.minSubsidy_le_sum_entrance_rowShortfall hMne _ hM₀m hMm hopt' l
    have hrow : ∑ i, inp.G.rowShortfall (BipOpenGraph.raisedTable (modelF inp sv D R RF) Dset α)
        M₀ i ≤ ∑ i, inp.G.rowShortfall (modelF inp sv D R RF) M₀ i + α := by
      have h1 : ∑ i, inp.G.rowShortfall (BipOpenGraph.raisedTable (modelF inp sv D R RF) Dset α)
          M₀ i ≤ ∑ i : Fin k, (inp.G.rowShortfall (modelF inp sv D R RF) M₀ i +
            α / (Fintype.card (Fin k) : ℝ)) :=
        Finset.sum_le_sum fun i _ => inp.G.rowShortfall_raisedTable_le _ Dset hα.le hM₀m i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        mul_div_cancel₀ _ (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                              linarith)] at h1
      exact h1
    calc ∑ l, psubF inp sv D R RF Dset α l
        ≤ ∑ _l : Fin k, (∑ i, inp.G.rowShortfall (modelF inp sv D R RF) M₀ i + α) :=
          Finset.sum_le_sum fun l _ => (heach l).trans hrow
      _ = (k : ℝ) * (∑ i, inp.G.rowShortfall (modelF inp sv D R RF) M₀ i + α) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma psubF_nonneg (hinp : inp.Valid j₀ V) {Dset : Finset (Fin k × Fin k)} {α : ℝ}
    (hB : BatchOK hinp sv D R RF Dset α) (l : Fin k) : 0 ≤ psubF inp sv D R RF Dset α l :=
  (plan_facts hinp hB).1.1 l

lemma wFracF_nonneg (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) {Dset : Finset (Fin k × Fin k)} {α : ℝ}
    (hB : BatchOK hinp sv D R RF Dset α) (hOK : ModelOKF inp sv D R RF Dset α) (l : Fin k) :
    0 ≤ wFracF inp sv D R RF Dset α l := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold wFracF
  have := psubF_nonneg hinp hB l
  have : 0 ≤ (1 - ∑ t, psubF inp sv D R RF Dset α t) / k := div_nonneg (by linarith [hOK.1]) hk0.le
  linarith

/-- **Section F.2's subsidy bound for the full model.** If every row's full debit at a perfect
matching `M'` is at most `τ v_r(W_a)` in the reference measure, the subsidies total at most
`k (k τ + α)`, and every matched debit of the optimal matching is at most `(k + 1) τ v_r(W_a)`. -/
lemma model_smallF (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (hF : FaceOK inp V W Fd sv fg FM RF)
    (hrW : 0 < R.rW) {Dset : Finset (Fin k × Fin k)} {α : ℝ} (hB : BatchOK hinp sv D R RF Dset α)
    {M' : Fin k ≃ Fin k} (hM' : inp.G.IsPerfectMatching M') {τ : ℝ}
    (hτ : ∀ i, fullRef inp sv D R RF i (M' i) ≤ τ * R.rW) :
    ∑ l, psubF inp sv D R RF Dset α l ≤ (k : ℝ) * ((k : ℝ) * τ + α) ∧
      ∀ i, fullRef inp sv D R RF i (MoptF inp sv D R RF i) ≤ ((k : ℝ) + 1) * τ * R.rW := by
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := MoptF_spec (sv := sv) (D := D) (R := R) (RF := RF) hinp
  have hM'mem : M' ∈ inp.G.perfectMatchings := BipOpenGraph.mem_perfectMatchings.mpr hM'
  set T := modelF inp sv D R RF
  have hTle : ∀ i l, T i l ≤ 0 := fun i l => modelF_le_zero hinp hR hW hF hrW i l
  have hTM' : ∀ i, -T i (M' i) ≤ τ := fun i => by
    unfold T modelF
    rw [neg_neg, div_le_iff₀ hrW]; exact hτ i
  have hshort : ∀ i, inp.G.rowShortfall T M' i ≤ τ := by
    intro i
    have hne : (inp.G.neighbors i).Nonempty := ⟨M' i, BipOpenGraph.mem_neighbors.mpr (hM' i)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l _ => ?_
    linarith [hTle i l, hTM' i]
  have hsum : ∑ u, inp.G.rowShortfall T M' u ≤ k * τ := by
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hshort u
    simpa using this
  refine ⟨?_, fun i => ?_⟩
  · have h := (plan_facts hinp hB).2.2 hM'
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    calc ∑ l, psubF inp sv D R RF Dset α l ≤ (k : ℝ) * (∑ i, inp.G.rowShortfall T M' i + α) := h
      _ ≤ (k : ℝ) * ((k : ℝ) * τ + α) := mul_le_mul_of_nonneg_left (by linarith) hk0
  · have hsc : BipOpenGraph.matchingScore T M' ≤ BipOpenGraph.matchingScore T (MoptF inp sv D R RF) := by
      rw [hopt]
      exact inp.G.matchingScore_le_maxMatchingScore hMne T hM'mem
    have h : T i (M' i) - T i (MoptF inp sv D R RF i) ≤ ∑ u, inp.G.rowShortfall T M' u :=
      inp.G.rematch_loss_le_sum_rowShortfall_of_le T hM'mem hMmem hsc i
    have h1 : -T i (MoptF inp sv D R RF i) ≤ ((k : ℝ) + 1) * τ := by linarith [hTM' i]
    unfold T modelF at h1
    rw [neg_neg, div_le_iff₀ hrW] at h1
    exact h1

/-- **The reference favorite, with slack.** With grants of reference value `wFracF l · v_r(W_a)`,
the matching `MoptF` is ahead of every open entry by its supporting slack in the reference
measure. -/
lemma ref_favoriteF (hrW : 0 < R.rW) {Dset : Finset (Fin k × Fin k)}
    {α : ℝ} {i t : Fin k} :
    -fullRef inp sv D R RF i t + wFracF inp sv D R RF Dset α t * R.rW +
        BipOpenGraph.supportSlack (modelF inp sv D R RF) (MoptF inp sv D R RF)
          (psubF inp sv D R RF Dset α) i t * R.rW =
      -fullRef inp sv D R RF i (MoptF inp sv D R RF i) +
        wFracF inp sv D R RF Dset α (MoptF inp sv D R RF i) * R.rW := by
  unfold BipOpenGraph.supportSlack wFracF modelF
  field_simp
  ring

/-- **The signed comparison of a row** on the full model. With the working-slot grants `g` of
reference values `wFracF l · v_r(W_a)` and an unclipped matched debit, the open gap of row `i`
against title `t` (with the true fixed scores `sc - face`), beyond the old-price error `b_i`, is the
difference in the row's measure of two lists of sub-slots of `W_a`, which the reference values in
the opposite order, apart by the supporting slack. -/
lemma lists_compareF (hinp : inp.Valid j₀ V) (hR : DRV inp V sv W fixOf X R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hF : FaceOK inp V W Fd sv fg FM RF)
    (hrW : 0 < R.rW) {Dset : Finset (Fin k × Fin k)} {α : ℝ}
    {g : Fin k → CakeSlot}
    (hg : ∀ l, (V (refR inp)).val (g l).toSet = wFracF inp sv D R RF Dset α l * R.rW)
    {i t : Fin k} (hit : (i, t) ∈ inp.G.edges)
    (hunc : fullRef inp sv D R RF i (MoptF inp sv D R RF i) < 4 * R.rW) :
    ((DRec.sc inp R i t - listVal (V (inp.reader i)) (fcL inp D FM i t)) +
        (V (inp.reader i)).val (g t).toSet) -
      ((DRec.sc inp R i (MoptF inp sv D R RF i) -
          listVal (V (inp.reader i)) (fcL inp D FM i (MoptF inp sv D R RF i))) +
        (V (inp.reader i)).val (g (MoptF inp sv D R RF i)).toSet) ≤
      bErr inp sv i +
        (listVal (V (inp.reader i)) (fullDeb inp sv D W R FM i (MoptF inp sv D R RF i) ++ [g t]) -
          listVal (V (inp.reader i)) (fullDeb inp sv D W R FM i t ++ [g (MoptF inp sv D R RF i)])) ∧
    listVal (V (refR inp)) (fullDeb inp sv D W R FM i (MoptF inp sv D R RF i) ++ [g t]) +
        BipOpenGraph.supportSlack (modelF inp sv D R RF) (MoptF inp sv D R RF)
          (psubF inp sv D R RF Dset α) i t * R.rW =
      listVal (V (refR inp)) (fullDeb inp sv D W R FM i t ++ [g (MoptF inp sv D R RF i)]) := by
  set M := MoptF inp sv D R RF
  have hM : (i, M i) ∈ inp.G.edges :=
    (BipOpenGraph.mem_perfectMatchings.mp (MoptF_spec (sv := sv) (D := D) (R := R) (RF := RF)
      hinp).1) i
  have hfav := ref_favoriteF (inp := inp) (sv := sv) (D := D) (R := R) (RF := RF) (Dset := Dset)
    (α := α) (i := i) (t := t) hrW
  have hrt := fullRef_eq (D := D) hinp hR hW hF i t
  have hrM := fullRef_eq (D := D) hinp hR hW hF i (M i)
  -- the matched debit intervals are not clipped
  have hunc' : listVal (V (inp.reader i)) (DRec.debits inp sv W R i (M i)) <
      4 * (V (inp.reader i)).val W.toSet := by
    by_contra hc
    push Not at hc
    have := DRV.clipped_ref hinp hR hW hM hc
    rw [← DRV.refDeb_eq hinp hR hW, ← hR.rW_eq] at this
    have := refDeb_le_fullRef (D := D) (R := R) (i := i) (l := M i) hF
    linarith
  obtain ⟨ht1, -⟩ := DRV.parent_table hinp hR hW hsv hit
  obtain ⟨-, hM2⟩ := DRV.parent_table hinp hR hW hsv hM
  have hM2' := hM2 hunc'
  refine ⟨?_, ?_⟩
  · unfold fullDeb
    simp only [OracleDenseAuditG3.listVal_append, OracleDenseStockPrelim.listVal_singleton]
    linarith
  · rw [OracleDenseAuditG3.listVal_append, OracleDenseAuditG3.listVal_append, OracleDenseStockPrelim.listVal_singleton,
      OracleDenseStockPrelim.listVal_singleton, ← hrt, ← hrM, hg, hg]
    linarith

end FullModelFacts
/-! ## Part 8: The matched debits are small

The base targets make every title's holding, arms included, equally valuable to the reference
buyer. After the piece tests, a row values every fixed holding within `δ_t` per piece of the
reference, and every arm within `δ_raw` of `F` (the arm test). So the entrance matching `M₀` is
within `τ₀ + O(k δ_raw)` of every row's favorite after the placements, and its full debit pieces
are worth little to the row. A large reference value of them exposes a discrepant piece. -/

section MErr2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- Every row values every arm within `δ σ(W)` of `F σ(W)` (the arm test). -/
def ArmFOK (sv : Fin k → ℝ) (F δ : ℝ) {nf : ℕ} (fg : Fin k → Fin nf → ℝ × ℝ) : Prop :=
  ∀ i x, |armV fg i x - F * sv i| ≤ δ * sv i

lemma nArm_le (D : LD2 k) (t : Fin k) : nArm D t ≤ 2 * D.S.numForeground := by
  unfold nArm
  have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin D.S.numForeground)) (fun s => D.sP s = t)
  have h2 := Finset.card_filter_le (Finset.univ : Finset (Fin D.S.numForeground)) (fun s => D.sQ s = t)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- **The entrance matching is within `τ₀ + 2 m δ_t + 2 n_f δ` of every row's favorite** once the
piece tests pass. -/
theorem mErr2_le (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpos : ∀ a, 0 < sv a) {D : LD2 k}
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) D.lo = φ * sv inp.r_ref) {a : Fin 2}
    (hpass : PassFix2 V inp sv D a) {δ : ℝ} (hδ : 0 ≤ δ) {W : CakeSlot} {R : DRec k}
    (hR : DRV inp V sv W (D.fixG a) (fun r l => (nArm D l : ℝ) * ((D.P.F + δ) * sv r)) R)
    (i : Fin k) :
    DRec.cap inp R i - DRec.sc inp R i (inp.M₀ i) ≤
      (tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k +
        2 * D.S.numForeground * δ) * sv i := by
  have hs := hpos i
  have hM := hinp.matching i
  have hne : (inp.G.neighbors i).Nonempty := ⟨inp.M₀ i, BipOpenGraph.mem_neighbors.mpr hM⟩
  have hrd : inp.reader (OracleDenseStockPrelim.rep inp i) = inp.reader i :=
    OracleDenseStockPrelim.reader_rep hinp i
  have hsvr : sv (OracleDenseStockPrelim.rep inp i) = sv i := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  have hscv : ∀ l, (i, l) ∈ inp.G.edges →
      DRec.sc inp R i l = inp.A_mod i l + listVal (V (inp.reader i)) (D.fixG a l) +
        (nArm D l : ℝ) * ((D.P.F + δ) * sv i) := by
    intro l hl
    unfold DRec.sc
    rw [hR.PV_eq l _ (OracleDenseStockPrelim.rep_mem_readerReps inp hl), hrd, hsvr]
    ring
  set Cst := (vR + ∑ l, oMass D.P.F φ D.sP D.sQ D.d l) / k - D.P.F / k
  have hfix : ∀ l, listVal (V (refR inp)) (D.fixG a l) / sv inp.r_ref = Cst - (nArm D l : ℝ) * D.P.F := by
    intro l
    rw [refFix2_eq hpos h hPr hbase hsg hlo a l, mul_div_assoc, div_self (hpos _).ne', mul_one]
  have hδt := (OracleDensePrelim.δt_pos (show 1 ≤ k by have := hinp.two_le_k; omega)).le
  have hF0 : 0 ≤ D.P.F := D.P.hF_pos.le
  unfold DRec.cap
  refine sub_le_iff_le_add.mpr (BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_)
  have hl' := hl
  rw [hscv l hl', hscv _ hM]
  have h1 := abs_le.mp (fix_close2 hinp hsv hpass hl')
  have h2 := abs_le.mp (fix_close2 hinp hsv hpass hM)
  rw [hfix] at h1 h2
  have hl1 := fixG2_length_le D a l
  have hl2 := fixG2_length_le D a (inp.M₀ i)
  have hA : inp.A_mod i l - inp.A_mod i (inp.M₀ i) ≤ tau_0_tol TK.T_trial k * sv i := by
    have := inp.G.sub_le_rowShortfall inp.A_mod inp.M₀ hl'
    have := hinp.entrance_shortfall i
    rw [hsv]; linarith
  have hnl : (nArm D l : ℝ) ≤ 2 * D.S.numForeground := by exact_mod_cast nArm_le D l
  have hnM : (0 : ℝ) ≤ nArm D (inp.M₀ i) := Nat.cast_nonneg _
  generalize hm : ((D.fixLay a).length : ℝ) = m at *
  generalize hδd : OracleDensePrelim.δt k = δ' at *
  generalize hx : listVal (V (inp.reader i)) (D.fixG a l) = x at *
  generalize hy : listVal (V (inp.reader i)) (D.fixG a (inp.M₀ i)) = y at *
  generalize hnl' : (nArm D l : ℝ) = nl at *
  generalize hnM' : (nArm D (inp.M₀ i) : ℝ) = nM at *
  have hl1' : ((D.fixG a l).length : ℝ) ≤ m := by rw [← hm]; exact_mod_cast hl1
  have hl2' : ((D.fixG a (inp.M₀ i)).length : ℝ) ≤ m := by rw [← hm]; exact_mod_cast hl2
  have e1 : x / sv i ≤ Cst - nl * D.P.F + m * δ' := by
    have : ((D.fixG a l).length : ℝ) * δ' ≤ m * δ' := mul_le_mul_of_nonneg_right hl1' hδt
    linarith
  have e2 : Cst - nM * D.P.F - m * δ' ≤ y / sv i := by
    have : ((D.fixG a (inp.M₀ i)).length : ℝ) * δ' ≤ m * δ' := mul_le_mul_of_nonneg_right hl2' hδt
    linarith
  rw [div_le_iff₀ hs] at e1
  rw [le_div_iff₀ hs] at e2
  have hnlδ : nl * δ * sv i ≤ 2 * D.S.numForeground * δ * sv i := by
    have := mul_le_mul_of_nonneg_right hnl (mul_nonneg hδ hs.le)
    nlinarith
  have hnMδ : 0 ≤ nM * δ * sv i := by positivity
  nlinarith

/-- The numbers of the matched-debit test: `τ₀ + 2 m δ_t + 6 n_f δ + (5 + 2 n_f) δ_t < F / (8 k²)`
for `m ≤ 1000 k` and `n_f ≤ k`. -/
lemma disc_num2 (hk : 1 ≤ k) {m nf : ℕ} (hm : m ≤ 1000 * k) (hnf : nf ≤ k) :
    tau_0_tol TK.T_trial k + 2 * m * OracleDensePrelim.δt k + 6 * nf * ypow k 8300 +
        (5 + 2 * nf) * OracleDensePrelim.δt k <
      OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ : tau_0_tol TK.T_trial k = ypow k 35 := by
    unfold tau_0_tol TK.T_trial; rw [ypow_def]
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  rw [hτ, hF, δt_eq_ypow]
  have hm' : (m : ℝ) ≤ 1000 * k := by exact_mod_cast hm
  have hnf' : (nf : ℝ) ≤ k := by exact_mod_cast hnf
  rw [lt_div_iff₀ (by positivity)]
  -- every term is at most `k^3` times a tiny power
  have t1 : (k : ℝ) ^ 2 * ypow k 35 ≤ ypow k 4 / 1000 := by
    rw [kpow_ypow hk (show 2 ≤ 35 by norm_num)]
    have := ypow_anti hk (show 5 ≤ 33 by norm_num)
    have := ypow_succ_le hk 4
    have h0 := (ypow_pos hk 33).le
    nlinarith
  have t2 : (k : ℝ) ^ 3 * ypow k 18000 ≤ ypow k 4 / 10 ^ 9 := by
    rw [kpow_ypow hk (show 3 ≤ 18000 by norm_num)]
    have := ypow_anti hk (show 4 ≤ 17997 by norm_num)
    have h0 := (ypow_pos hk 17997).le
    nlinarith
  have t3 : (k : ℝ) ^ 3 * ypow k 8300 ≤ ypow k 4 / 10 ^ 9 := by
    rw [kpow_ypow hk (show 3 ≤ 8300 by norm_num)]
    have := ypow_anti hk (show 4 ≤ 8297 by norm_num)
    have h0 := (ypow_pos hk 8297).le
    nlinarith
  have h4 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
  have hy18 := (ypow_pos hk 18000).le
  have hy83 := (ypow_pos hk 8300).le
  have hy35 := (ypow_pos hk 35).le
  have hy4 := (ypow_pos hk 4).le
  have e1 : 2 * (m : ℝ) * ypow k 18000 * (8 * (k : ℝ) ^ 2) ≤ 16000 * ((k : ℝ) ^ 3 * ypow k 18000) := by
    have : 2 * (m : ℝ) * (8 * (k : ℝ) ^ 2) ≤ 16000 * (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  have e2 : 6 * (nf : ℝ) * ypow k 8300 * (8 * (k : ℝ) ^ 2) ≤ 48 * ((k : ℝ) ^ 3 * ypow k 8300) := by
    have : 6 * (nf : ℝ) * (8 * (k : ℝ) ^ 2) ≤ 48 * (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  have e3 : (5 + 2 * (nf : ℝ)) * ypow k 18000 * (8 * (k : ℝ) ^ 2) ≤
      56 * ((k : ℝ) ^ 3 * ypow k 18000) := by
    have : (5 + 2 * (nf : ℝ)) * (8 * (k : ℝ) ^ 2) ≤ 56 * (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  have e4 : ypow k 35 * (8 * (k : ℝ) ^ 2) = 8 * ((k : ℝ) ^ 2 * ypow k 35) := by ring
  have hy3 := ypow_pos hk 3
  nlinarith

/-- **A large reference value of the matched full debit exposes a discrepant piece.** -/
theorem debit_disc2 (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpos : ∀ a, 0 < sv a) {D : LD2 k}
    (h : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S)
    (hPr : D.P.r_ref = inp.r_ref) (hFk : D.P.F = OracleDensePrelim.Fm k)
    (hδk : D.P.δ_raw = OracleLastStep1.lastDelta k) {φ vR : ℝ}
    (hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
      baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref)
    (hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref)
    (hlo : listVal (V (refR inp)) D.lo = φ * sv inp.r_ref) {a : Fin 2}
    (hpass : PassFix2 V inp sv D a) (hnf : D.S.numForeground ≤ k)
    (hlen : (D.fixLay a).length ≤ 1000 * k)
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ} (hfg : FgExact V inp D.S fg)
    (harm : ArmFOK sv D.P.F D.P.δ_raw fg)
    {FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot}
    {RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ}
    (hF : FaceOK inp V (D.Wa a) (D.P.F + D.P.δ_raw) sv fg FM RF) {R : DRec k}
    (hR : DRV inp V sv (D.Wa a) (D.fixG a)
      (fun r l => (nArm D l : ℝ) * ((D.P.F + D.P.δ_raw) * sv r)) R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val (D.Wa a).toSet) (i : Fin k)
    (hbig : R.rW / (8 * (k : ℝ) ^ 2) < fullRef inp sv D R RF i (inp.M₀ i)) :
    ∃ S ∈ fullDeb inp sv D (D.Wa a) R FM i (inp.M₀ i),
      OracleDensePrelim.δt k <
        (V (refR inp)).val S.toSet / sv inp.r_ref - (V (inp.reader i)).val S.toSet / sv i := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  by_contra hno
  push Not at hno
  set L := fullDeb inp sv D (D.Wa a) R FM i (inp.M₀ i)
  have hM := hinp.matching i
  have hδ0 : 0 ≤ D.P.δ_raw := by rw [hδk, lastDelta_eq]; exact (ypow_pos hk _).le
  obtain ⟨hpt, -⟩ := DRV.parent_table hinp hR hW hsv hM
  have hm := mErr2_le hinp hsv hpos h hPr hbase hsg hlo hpass hδ0 hR i
  have hrW : R.rW = D.P.F * sv inp.r_ref := by rw [hR.rW_eq]; exact ref_W2 hpos h hPr a
  have hrd := fullRef_eq (D := D) hinp hR hW hF i (inp.M₀ i)
  -- the row's value of the face pieces: at most `2 δ` per arm
  have hfc : listVal (V (inp.reader i)) (fcL inp D FM i (inp.M₀ i)) ≤
      2 * D.S.numForeground * (2 * D.P.δ_raw * sv i) := by
    rw [listVal_fcL hinp D hsv hfg hF i (inp.M₀ i), listVal_armsAt]
    have harms : (nArm D (inp.M₀ i) : ℝ) * ((D.P.F + D.P.δ_raw) * sv i) -
        ∑ s, ((if D.sP s = inp.M₀ i then (V (inp.reader i)).val (D.S.fgLeft s).toSet else 0) +
          (if D.sQ s = inp.M₀ i then (V (inp.reader i)).val (D.S.fgRight s).toSet else 0)) ≤
        (nArm D (inp.M₀ i) : ℝ) * (2 * D.P.δ_raw * sv i) := by
      have hc : ∀ c : ℝ, (nArm D (inp.M₀ i) : ℝ) * c =
          ∑ s, ((if D.sP s = inp.M₀ i then c else 0) + (if D.sQ s = inp.M₀ i then c else 0)) := by
        intro c
        rw [Finset.sum_add_distrib, sum_ite_card, sum_ite_card]
        unfold nArm; push_cast; ring
      rw [hc, hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have hP := abs_le.mp (harm i (s, 0))
      have hQ := abs_le.mp (harm i (s, 1))
      simp only [armV, ite_true, Fin.isValue, one_ne_zero, ite_false] at hP hQ
      rw [hfg i s] at hP hQ
      simp only at hP hQ
      split_ifs <;> linarith
    have hn : (nArm D (inp.M₀ i) : ℝ) ≤ 2 * D.S.numForeground := by exact_mod_cast nArm_le D _
    have hd : 0 ≤ 2 * D.P.δ_raw * sv i := by have := hpos i; positivity
    calc _ ≤ (nArm D (inp.M₀ i) : ℝ) * (2 * D.P.δ_raw * sv i) := harms
      _ ≤ 2 * D.S.numForeground * (2 * D.P.δ_raw * sv i) := mul_le_mul_of_nonneg_right hn hd
  -- the row's value of the full debit pieces is small
  have hrow : listVal (V (inp.reader i)) L ≤
      (tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k +
        6 * D.S.numForeground * D.P.δ_raw) * sv i := by
    have e : listVal (V (inp.reader i)) L = listVal (V (inp.reader i))
        (DRec.debits inp sv (D.Wa a) R i (inp.M₀ i)) +
        listVal (V (inp.reader i)) (fcL inp D FM i (inp.M₀ i)) := by
      simp only [L, fullDeb, OracleDenseAuditG3.listVal_append]
    rw [e]
    nlinarith
  -- the sum of the normalized differences is at most `(5 + 2 n_f) δ_t`
  have hsum : listVal (V (refR inp)) L / sv inp.r_ref - listVal (V (inp.reader i)) L / sv i ≤
      (5 + 2 * D.S.numForeground) * OracleDensePrelim.δt k := by
    rw [listVal_div, listVal_div, sum_map_sub']
    have hlenL := length_fullDeb (D := D) (FM := FM) hR hW i (inp.M₀ i)
    have hn := nArm_le D (inp.M₀ i)
    have h1 : (L.map fun S => (V (refR inp)).val S.toSet / sv inp.r_ref -
        (V (inp.reader i)).val S.toSet / sv i).sum ≤ L.length * OracleDensePrelim.δt k := by
      have := List.sum_le_length_nsmul _ (OracleDensePrelim.δt k) (by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
        exact hno S hS)
      simpa [nsmul_eq_mul] using this
    have hδ := (OracleDensePrelim.δt_pos hk).le
    have hL' : (L.length : ℝ) ≤ 5 + 2 * D.S.numForeground := by exact_mod_cast (show L.length ≤ 5 + 2 * D.S.numForeground from le_trans hlenL (by omega))
    have : (L.length : ℝ) * OracleDensePrelim.δt k ≤ (5 + 2 * D.S.numForeground) * OracleDensePrelim.δt k :=
      mul_le_mul_of_nonneg_right hL' hδ
    linarith
  have hnum := disc_num2 hk (m := (D.fixLay a).length) (nf := D.S.numForeground) hlen hnf
  rw [← lastDelta_eq, ← hδk] at hnum
  have hsi := hpos i
  have hsr := hpos inp.r_ref
  have hrowN : listVal (V (inp.reader i)) L / sv i ≤
      tau_0_tol TK.T_trial k + 2 * (D.fixLay a).length * OracleDensePrelim.δt k +
        6 * D.S.numForeground * D.P.δ_raw := by
    rw [div_le_iff₀ hsi]; exact hrow
  have hrefN : OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) <
      listVal (V (refR inp)) L / sv inp.r_ref := by
    rw [lt_div_iff₀ hsr, ← hrd]
    rw [hrW, hFk] at hbig
    have e : OracleDensePrelim.Fm k / (8 * (k : ℝ) ^ 2) * sv inp.r_ref =
        OracleDensePrelim.Fm k * sv inp.r_ref / (8 * (k : ℝ) ^ 2) := by ring
    rw [e]; exact hbig
  linarith

end MErr2
/-! ## Part 9: The window tests at an enclosed call (Section A.3)

The low-window and high-window tests of `ChartsAndIntervals`, on the unit chart, for the reference
buyer's measure and a row's incoming measure. Each returns a pair of slots of equal reference value
on two disjoint intact hosts, together with the row's reading of the difference. -/

section Windows

open OracleLastFineLayout

variable {n : ℕ}

/-- Evaluate a slot in a buyer's measure. -/
noncomputable def readSlotE (b : Fin n) (S : CakeSlot) : RWTree n ℝ := .eval b S.leftEnd S.rightEnd .pure

lemma readSlotE_spec (V : Fin n → CakeValuation) (b : Fin n) (S : CakeSlot) :
    RWTree.Spec V (fun v => v = (V b).val S.toSet) 1 (readSlotE b S) :=
  .eval S.hLeft S.hLe S.hRight (.pure (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ S.hLe).symm)

/-- **The low-window test** (Section A.3): the interval `I` holds a large row value but little
reference value against the calibration prefix `Z`. -/
noncomputable def lowWinE (μb vb : Fin n) (u : ℝ) (Z I : CakeSlot) :
    RWTree n (CakeSlot × CakeSlot × ℝ) :=
  (readCake μb).bind fun wμ =>
  (readCake vb).bind fun wv =>
  (lowWindowCalibrationCheck Chart.cake μb vb [wμ] [wv] (OracleLastStep2c.slotSeg Z)
      (OracleLastStep2c.slotSeg I) u).bind fun IJ =>
    (readSlotE vb (segSlot IJ.1)).bind fun v₁ =>
      (readSlotE vb (segSlot IJ.2)).map fun v₂ => (segSlot IJ.1, segSlot IJ.2, |v₁ - v₂|)

/-- Cost of the low-window test. -/
noncomputable def lowCostE (u : ℝ) : ℕ := 2 * lowWindowScale u + 13

theorem lowWinE_spec (V : Fin n → CakeValuation) (μb vb : Fin n) {u ε c : ℝ} (Z I H Zhost : CakeSlot)
    (hIH : I.toSet ⊆ H.toSet) (hHZ : Disjoint H.toSet Zhost.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hc : 0 < c) (hZr : 0 < (V μb).val Z.toSet) (hZw : (V vb).val Z.toSet ≤ 5 * c)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (huε : u ≤ ε / 40)
    (hvI : ε * c ≤ (V vb).val I.toSet)
    (hμI : (V μb).val I.toSet ≤ u * (V μb).val Z.toSet) :
    RWTree.Spec V (fun w => w.1.toSet ⊆ H.toSet ∧ w.2.1.toSet ⊆ Zhost.toSet ∧
        (V μb).val w.1.toSet = (V μb).val w.2.1.toSet ∧
        w.2.2 = |(V vb).val w.1.toSet - (V vb).val w.2.1.toSet| ∧ ε * c / 8 ≤ w.2.2)
      (lowCostE u) (lowWinE μb vb u Z I) := by
  unfold lowWinE lowCostE readCake
  have hbud : 2 * lowWindowScale u + 13 = (2 * lowWindowScale u + 9 + (1 + 1)) + 1 + 1 := by ring
  rw [hbud]
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  have hW := Chart.cake_valid
  have hdisj : Disjoint (Chart.cake.restrict (OracleLastStep2c.slotSeg I)).toSet
      (Chart.cake.restrict (OracleLastStep2c.slotSeg Z)).toSet := by
    rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _),
      cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _)]
    exact OracleLastStep2c.slotSeg_disjoint ((hHZ.mono_left hIH).mono_right hZ)
  have hchk := lowWindowCalibrationCheck_spec V Chart.cake hW μb vb _ _
    (OracleLastStep2c.slotSeg Z) (OracleLastStep2c.slotSeg I) c ε u (readCake_vals V μb)
    (readCake_vals V vb) (OracleLastStep2c.slotSeg_valid _) (OracleLastStep2c.slotSeg_valid _)
    hdisj hc (by rw [val_cake_slotSeg]; exact hZr) (by rw [val_cake_slotSeg]; exact hZw) hu0 hu1
    huε (by rw [val_cake_slotSeg]; exact hvI) (by rw [val_cake_slotSeg, val_cake_slotSeg]; exact hμI)
  refine RWTree.Spec.mono_budget (hchk.bind (q₂ := 1 + 1) fun IJ hIJ => ?_) (by omega)
  obtain ⟨h1, -, hv2, -, -, -, hJ, -, hμ, -, hgap⟩ := hIJ
  refine (readSlotE_spec V vb _).bind (q₂ := 1) fun v₁ hv₁ => ?_
  refine (readSlotE_spec V vb _).map fun v₂ hv₂ => ?_
  have hv1 : IJ.1.Valid := by rw [h1]; exact OracleLastStep2c.slotSeg_valid _
  refine ⟨?_, (segSlot_subset_slot hv2 hJ).trans hZ, ?_, by rw [hv₁, hv₂], ?_⟩
  · rw [h1]; exact (segSlot_subset_slot (OracleLastStep2c.slotSeg_valid _) le_rfl).trans hIH
  · rw [segSlot_val_cake _ hv1, segSlot_val_cake _ hv2, hμ]
  · rw [hv₁, hv₂, segSlot_val_cake _ hv1, segSlot_val_cake _ hv2]
    exact hgap.trans (le_abs_self _)

/-- **The high-window test** (Section A.3): the reference leads by a fraction `λ` of the calibration
prefix in two lists inside `W1`, while the row sees almost no lead. -/
noncomputable def highWinE (μb vb : Fin n) (lam : ℝ) (W1 Zhost spare Z : CakeSlot)
    (Lr Rr : List CakeSlot) : RWTree n (CakeSlot × CakeSlot × ℝ) :=
  (readCake μb).bind fun wμ =>
  (readCake vb).bind fun wv =>
  (highWindowCalibrationSeparated Chart.cake μb vb [wμ] [wv]
      [OracleLastStep2c.slotSeg W1, OracleLastStep2c.slotSeg Zhost]
      (OracleLastStep2c.slotSeg spare) (OracleLastStep2c.slotSeg Z)
      (Lr.map OracleLastStep2c.slotSeg) (Rr.map OracleLastStep2c.slotSeg) lam).bind fun LR =>
    (readSlotE vb (segSlot LR.1)).bind fun v₁ =>
      (readSlotE vb (segSlot LR.2)).map fun v₂ => (segSlot LR.1, segSlot LR.2, |v₁ - v₂|)

/-- Cost of the high-window test. -/
noncomputable def highCostE (lam : ℝ) (t : ℕ) : ℕ := 2 * highWindowScale lam + 9 * (t + 1) + 28

theorem highWinE_spec (V : Fin n → CakeValuation) (μb vb : Fin n) {lam c : ℝ}
    (W1 Zhost spare Z : CakeSlot)
    (h1Z : Disjoint W1.toSet Zhost.toSet) (h1s : Disjoint W1.toSet spare.toSet)
    (hZs : Disjoint Zhost.toSet spare.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hfit1 : (V μb).val W1.toSet / 2 ≤ (V μb).val spare.toSet)
    (hfitZ : (V μb).val Zhost.toSet / 2 ≤ (V μb).val spare.toSet)
    (Lr Rr : List CakeSlot)
    (hL : ∀ S ∈ Lr, S.toSet ⊆ W1.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ W1.toSet)
    (hc : 0 < c) (hZr : 0 < (V μb).val Z.toSet) (hZi : c ≤ (V vb).val Z.toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlead : lam * (V μb).val Z.toSet ≤
      (Lr.map fun S => (V μb).val S.toSet).sum - (Rr.map fun S => (V μb).val S.toSet).sum)
    (hsmall : (Lr.map fun S => (V vb).val S.toSet).sum - (Rr.map fun S => (V vb).val S.toSet).sum ≤
      lam * c / 8) :
    RWTree.Spec V (fun w =>
        (∃ H₁ ∈ [spare, W1, Zhost], ∃ H₂ ∈ [spare, W1, Zhost], Disjoint H₁.toSet H₂.toSet ∧
          w.1.toSet ⊆ H₁.toSet ∧ w.2.1.toSet ⊆ H₂.toSet) ∧
        (V μb).val w.1.toSet = (V μb).val w.2.1.toSet ∧
        w.2.2 = |(V vb).val w.1.toSet - (V vb).val w.2.1.toSet| ∧
        ∀ Pc : ℝ, 6 * ((Lr.length + Rr.length + 1 : ℕ) : ℝ) + 4 ≤ Pc → lam * c / (32 * Pc) ≤ w.2.2)
      (highCostE lam (Lr.length + Rr.length)) (highWinE μb vb lam W1 Zhost spare Z Lr Rr) := by
  unfold highWinE highCostE readCake
  have hbud : 2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 28 =
      (2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 24 + (1 + 1)) + 1 + 1 := by ring
  rw [hbud]
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  refine .eval (by norm_num) zero_le_one le_rfl ?_
  rw [pure_bind']
  have hW := Chart.cake_valid
  set sg := OracleLastStep2c.slotSeg
  have hres : ∀ S : CakeSlot, (Chart.cake.restrict (sg S)).toSet = (sg S).toSet := fun S =>
    cake_restrict_toSet (OracleLastStep2c.slotSeg_valid S)
  have hLv : ∀ b ∈ Lr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hRv : ∀ b ∈ Rr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hhosts : ∀ H₁ ∈ [sg W1, sg Zhost], ∀ H₂ ∈ [sg W1, sg Zhost], H₁ ≠ H₂ →
      Disjoint (Chart.cake.restrict H₁).toSet (Chart.cake.restrict H₂).toSet := by
    intro H₁ h₁ H₂ h₂ hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z.symm
    · exact absurd rfl hne
  have hspd : ∀ H ∈ [sg W1, sg Zhost],
      Disjoint (Chart.cake.restrict H).toSet (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [hres, hres]
    · exact OracleLastStep2c.slotSeg_disjoint h1s
    · exact OracleLastStep2c.slotSeg_disjoint hZs
  have hspf : ∀ H ∈ [sg W1, sg Zhost],
      (V μb).val (Chart.cake.restrict H).toSet / 2 ≤
        (V μb).val (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [val_cake_slotSeg, val_cake_slotSeg]
    · exact hfit1
    · exact hfitZ
  have hin : ∀ b ∈ sg Z :: (Lr.map sg ++ Rr.map sg), ∃ H ∈ [sg W1, sg Zhost], b.toSet ⊆ H.toSet := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨sg Zhost, by simp, slotSeg_mono hZ⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W1, by simp, slotSeg_mono (hL S hS)⟩
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W1, by simp, slotSeg_mono (hR S hS)⟩
  have hspec := highWindowCalibrationSeparated_spec V Chart.cake hW μb vb _ _
    [sg W1, sg Zhost] (sg spare) (sg Z) (Lr.map sg) (Rr.map sg) c lam (readCake_vals V μb)
    (readCake_vals V vb) (OracleLastStep2c.slotSeg_valid _) (OracleLastStep2c.slotSeg_valid _) hLv hRv
    hhosts hspd hspf hin hc (by rw [val_cake_slotSeg]; exact hZr)
    (by rw [val_cake_slotSeg]; exact hZi) hlam0 hlam1
    (by rw [val_cake_slotSeg, sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hlead)
    (by rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hsmall)
  dsimp only at hspec
  simp only [List.length_map] at hspec
  refine RWTree.Spec.mono_budget (hspec.bind (q₂ := 1 + 1) fun LR hLR => ?_) (by omega)
  obtain ⟨hv1, hv2, -, -, ⟨H₁, hH₁, H₂, hH₂, hd12, hs1, hs2⟩, -, hμ, hgap⟩ := hLR
  refine (readSlotE_spec V vb _).bind (q₂ := 1) fun v₁ hv₁ => ?_
  refine (readSlotE_spec V vb _).map fun v₂ hv₂ => ?_
  have hcands : ∀ H ∈ sg spare :: [sg W1, sg Zhost], ∃ c₀ ∈ [spare, W1, Zhost], H = sg c₀ := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨spare, by simp, rfl⟩
    · exact ⟨W1, by simp, rfl⟩
    · exact ⟨Zhost, by simp, rfl⟩
  have hpair : ∀ c₁ ∈ [spare, W1, Zhost], ∀ c₂ ∈ [spare, W1, Zhost],
      Disjoint (sg c₁).toSet (sg c₂).toSet → Disjoint c₁.toSet c₂.toSet := by
    intro c₁ h₁ c₂ h₂ hd
    by_cases heq : c₁ = c₂
    · subst heq; exact slot_disj_self hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      have hs : Disjoint spare.toSet W1.toSet := h1s.symm
      have hz : Disjoint spare.toSet Zhost.toSet := hZs.symm
      have hz1 : Disjoint Zhost.toSet W1.toSet := h1Z.symm
      rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> rw [h₁, h₂] at heq ⊢
      all_goals first | exact absurd rfl heq | assumption
  obtain ⟨c₁, hc₁, rfl⟩ := hcands H₁ hH₁
  obtain ⟨c₂, hc₂, rfl⟩ := hcands H₂ hH₂
  refine ⟨⟨c₁, hc₁, c₂, hc₂, hpair c₁ hc₁ c₂ hc₂ (by rw [hres, hres] at hd12; exact hd12),
    segSlot_subset_slot hv1 hs1, segSlot_subset_slot hv2 hs2⟩, ?_, by rw [hv₁, hv₂], ?_⟩
  · rw [segSlot_val_cake _ hv1, segSlot_val_cake _ hv2, hμ]
  · intro Pc hPc
    rw [hv₁, hv₂, segSlot_val_cake _ hv1, segSlot_val_cake _ hv2]
    exact hgap Pc hPc

end Windows
/-! ## Part 10: The protocol

The stages of the layout stage, in order (Sections C.2–C.3, F.2 and F.4, Appendix D):

1. *The stock* with consecutive local slots, the Appendix D check, the reserve check, the arm
   readings, the arm test, and Lemma C.3 (`afterStockV2`).
2. *The face marks* on both working slots (`faceStage`).
3. *The sites* (`frontV2`): comparable pairs at the fronts of Lemma C.1 on their scores in reserve
   units; fine pairs, after a passed calibration whose low-window checks all pass, at the fronts of
   Lemma C.1 on the nominal scores of the face marks of `W_1`; all other arms at the depot. A failed
   low-window check runs the low-window test (`lowStage`).
4. *The cuts in the stock's order* (`cutBS2`), the piece tests (`fixStage2`) and the debit marks
   (`debStage2`).
5. *The orientation* (`orientV2`): for fine pairs, Lemma C.1 on the reference model of layout `1`.
   Its losing-bit front edges are the designated batch of layout `1`.
6. *The model check* (`modelStage2`), the working-slot grants in the stock's order (`wgStage2`), their
   readings, the witnesses (`witStage2`), and the high-window test (`hiStage`).
7. *The hand-off* (`mkReadyV2`) and the excessive-demand test. -/

section Protocol

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The face cap `F + δ_raw`. -/
noncomputable def capF (P : StockParams (Fin k) (Fin k)) : ℝ := P.F + P.δ_raw

/-- The window ratio `u = q N^{-6} = N^{-504}`. -/
noncomputable def uW (k : ℕ) : ℝ := ypow k 504

/-- A face record: the marks of one working slot and their reference values. -/
abbrev FaceRec (nf k : ℕ) :=
  ((Fin nf × Fin 2) × Fin k → CakeSlot) × ((Fin nf × Fin 2) × Fin k → ℝ)

/-- A window witness: its row, the indices of its two host slots, its two arms, and the row's
reading of their difference. -/
abbrev WinW (k : ℕ) := Fin k × Fin 8 × Fin 8 × CakeSlot × CakeSlot × ℝ

open Classical in
/-- **The arm test**: a row valuing an arm off `F σ(W)` by more than `δ_raw σ(W)` is a discrepancy
with the reference buyer, which values every arm at `F σ_r(W)`. -/
noncomputable def armTest (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : ExD n k Unit :=
  if h : ∃ p : Fin k × (Fin S.numForeground × Fin 2),
      P.δ_raw * sv p.1 < |armV fg p.1 p.2 - P.F * sv p.1| then
    .pure (.error (.discrepancy (armSlot S h.choose.2) h.choose.1 inp.r_ref))
  else .pure (.ok ())

/-- **The face marks** of both working slots. -/
noncomputable def faceStage (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : RWTree n (Fin 2 → FaceRec S.numForeground k) :=
  (faceTree inp (atom S (.sp (wI 0))) (capF P) sv fg).bind fun FR0 =>
    (faceTree inp (atom S (.sp (wI 1))) (capF P) sv fg).map fun FR1 => ![FR0, FR1]

/-- The reference value `H_Z` of the calibration prefix. -/
noncomputable def HZ (sv : Fin k → ℝ) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    ℝ :=
  match zc.2 with
  | some res => res.zVal inp.r_ref * sv inp.r_ref
  | none => 0

/-- Fine stock whose calibration passed. -/
def FineCal {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : Prop :=
  layCase S = .fine ∧ calPassedOf zc.2 = true

/-- The face marks of pair `s` in the incoming class of row `i` on `W_1`. -/
noncomputable def faceP {nf : ℕ} (FR : FaceRec nf k) (s : Fin nf) (b : Fin 2) (i : Fin k) : ℝ :=
  FR.2 ((s, b), OracleDenseStockPrelim.rep inp i)

/-- **A failed low-window check** of pair `s` (Section F.4): the reference values the interval
between the two face marks of the pair's witness row below `u H_Z`. -/
def LowBad (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) : Prop :=
  |faceP inp FR1 s 0 (S.fgWitness s) - faceP inp FR1 s 1 (S.fgWitness s)| < uW k * HZ inp sv zc

/-- The fine pairs are placed at nominal fronts: the calibration passed and every low-window check
passed. -/
def FinePass (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) : Prop :=
  FineCal S zc ∧ ∀ s, ¬ LowBad inp sv S zc FR1 s

/-- The nominal pair scores of the face marks of `W_1`, in units of `F σ_r(W)`. -/
noncomputable def zN (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) (i : Fin k) : ℝ :=
  (faceP inp FR1 s 1 i - faceP inp FR1 s 0 i) / (P.F * sv inp.r_ref)

/-- The nominal range threshold `g = u H_Z / (F σ_r(W))`. -/
noncomputable def gN (sv : Fin k → ℝ) (P : StockParams (Fin k) (Fin k))
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : ℝ :=
  uW k * HZ inp sv zc / (P.F * sv inp.r_ref)

open Classical in
/-- **The fronts of the pairs**: Lemma C.1 on the comparable scores in reserve units, on the
nominal fine scores after passed low-window checks, and the depot otherwise. -/
noncomputable def frontV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) : Fin S.numForeground → Fin k :=
  if layCase S = .comparable then frontOf inp hk sv S fg
  else if FinePass inp sv S zc FR1 then
    @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc)
  else fun _ => inp.depot

/-- The interval of `W_1` between the two face marks of pair `s` in its witness row. -/
noncomputable def lowIvl {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) : CakeSlot :=
  OracleLastFineLayout.ivl (atom S (.sp (wI 1)))
    (FR1.1 ((s, 0), OracleDenseStockPrelim.rep inp (S.fgWitness s))).rightEnd
    (FR1.1 ((s, 1), OracleDenseStockPrelim.rep inp (S.fgWitness s))).rightEnd

/-- The calibration prefix (the whole cake if there is none). -/
def calPre (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : CakeSlot :=
  match zc.2 with
  | some res => res.Z
  | none => OracleLastStep1.unitSlot

open Classical in
/-- **The low-window test** of the first pair whose check failed (Section A.3): a pair on `W_1`
and the calibration host of equal reference value, read in the witness row. -/
noncomputable def lowStage (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) : RWTree n (Option (WinW k)) :=
  if h : FineCal S zc ∧ ∃ s, LowBad inp sv S zc FR1 s then
    (lowWinE (refR inp) (inp.reader (S.fgWitness h.2.choose)) (uW k) (calPre zc)
        (lowIvl inp S FR1 h.2.choose)).map fun w =>
      some (S.fgWitness h.2.choose, wI 1, 7, w.1, w.2.1, w.2.2)
  else .pure none

/-- **The base and shell cuts in the stock's order** (Section F.2): the reference buyer cuts the
base remainder into consecutive grants in the stock's order, and each shell `T_a` into `k`
consecutive grants of `F / k` in the depot-first stock order. -/
noncomputable def cutBS2 (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (tgtB : Fin k → ℝ) (svR : ℝ) : RWTree n ((Fin k → CakeSlot) × (Fin 2 → Fin k → CakeSlot)) :=
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S .baseR)
      (fun p => tgtB ((stockOrder k).symm p) * svR)).bind fun bp =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 4)) (fun _ => P.F / k * svR)).bind
    fun sh0 =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (atom S (.sp 5)) (fun _ => P.F / k * svR)).map
    fun sh1 =>
  (fun t => bp (stockOrder k t),
    ![fun t => sh0 (shellPos inp.depot t), fun t => sh1 (shellPos inp.depot t)])

/-- The layout data with the pairs oriented by `e`: `P_s` at the front when `e s`, at the depot
otherwise. -/
noncomputable def layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg : Fin 2 → Fin k → CakeSlot) (e : Fin S.numForeground → Bool) : LD2 k :=
  ⟨P, S, inp.W_slot, inp.depot, shellTitle inp.depot, loV2 S inp.W_slot, base, sg, wg,
    fun s => if e s then front s else inp.depot, fun s => if e s then inp.depot else front s⟩

/-- **The debit marks of both layouts**, with the arms credited `capF` at their titles. -/
noncomputable def debStage2 (sv : Fin k → ℝ) (D : LD2 k) (pv : Fin k × CakeSlot → ℝ) :
    RWTree n (Fin 2 → DRec k) :=
  (debTree inp sv (D.Wa 0) (fun r l => pvOf2 D pv 0 r l + (nArm D l : ℝ) * (capF D.P * sv r))).bind
    fun R0 =>
  (debTree inp sv (D.Wa 1) (fun r l => pvOf2 D pv 1 r l + (nArm D l : ℝ) * (capF D.P * sv r))).map
    fun R1 => ![R0, R1]

/-- The reference model of layout `1` without its face pieces, in units of `F σ_r(W)`. -/
noncomputable def baseN (sv : Fin k → ℝ) (P : StockParams (Fin k) (Fin k)) (R1 : DRec k)
    (i l : Fin k) : ℝ :=
  -(DRec.refDeb inp sv R1 i l / (P.F * sv inp.r_ref))

/-- The nominal values of the arms of pair `s` in the reference model of layout `1`. -/
noncomputable def valPN (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) (i : Fin k) : ℝ :=
  -(faceP inp FR1 s 0 i / (P.F * sv inp.r_ref))

noncomputable def valQN (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) (i : Fin k) : ℝ :=
  -(faceP inp FR1 s 1 i / (P.F * sv inp.r_ref))

/-- The reference model of layout `1` for every orientation (a pair table). -/
noncomputable def modelN (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (FR1 : FaceRec S.numForeground k) (R1 : DRec k)
    (e : Fin S.numForeground → Bool) : Fin k → Fin k → ℝ :=
  physPairTable (baseN inp sv P R1) (valPN inp sv S FR1) (valQN inp sv S FR1) front
    (fun _ => inp.depot) e

/-- The forcing loss of the designated fine batch: `g / (2k)`. -/
noncomputable def αN (sv : Fin k → ℝ) (P : StockParams (Fin k) (Fin k))
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : ℝ :=
  gN inp sv P zc / (2 * k)

/-- The threshold bits of the nominal scores. -/
noncomputable def bitsN (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) : Fin S.numForeground → Fin k → Bool :=
  LastScale.thresholdBits (zN inp sv S FR1) (thr (zN inp sv S FR1) (gN inp sv P zc))

/-- **The conclusion of Lemma C.1 on the reference model of layout `1`** for orientation `e`. -/
def C1Good (hk : 1 ≤ k) (hM : inp.G.perfectMatchings.Nonempty) (sv : Fin k → ℝ)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) (e : Fin S.numForeground → Bool) : Prop :=
  ∃ M : Fin k ≃ Fin k, M ∈ inp.G.perfectMatchings ∧
    (∀ x ∈ deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
        (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
        (fun s => !e s),
      inp.G.HasForcingLossAtLeast hM
        (modelN inp sv S (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1)
          (gN inp sv P zc)) FR1 R1 e) (αN inp sv P zc) x.1 x.2 ∧
      M.symm x.2 ∈ inp.G.readers x.2 ∧
      ∀ sameClass : Fin k → Fin k → Prop,
        (∀ b₁ b₂, sameClass b₁ b₂ → ∀ s, zN inp sv S FR1 s b₁ = zN inp sv S FR1 s b₂) →
          ¬ sameClass x.1 (M.symm x.2)) ∧
    (S.numForeground ≤ (deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
        (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
        (fun s => !e s)).card ∨
      (inp.G.filterEdges (fun x => x ∉ deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
        (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
        (fun s => !e s))).HasDivision)

open Classical in
/-- **The orientation of the fine pairs** (Section F.4, Lemma C.1 on the reference model of
layout `1`); the fixed orientation `Q_s` at the front otherwise. -/
noncomputable def orientV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) : Fin S.numForeground → Bool :=
  if h : FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e then
    h.2.2.choose
  else fun _ => false

open Classical in
/-- The designated batch of layout `1`: the losing-bit front edges of the fine orientation. -/
noncomputable def batchV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) : Finset (Fin k × Fin k) :=
  if FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e then
    deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
      (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
      (fun s => !orientV2 inp hk sv S zc FR1 R1 s)
  else ∅

/-- The raise of the designated batch (positive in every case). -/
noncomputable def αV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) : ℝ :=
  if (batchV2 inp hk sv S zc FR1 R1).Nonempty then αN inp sv P zc else ypow k 100

/-- The designated batches of the two layouts. -/
noncomputable def DsetV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) : Fin 2 → Finset (Fin k × Fin k) :=
  ![∅, batchV2 inp hk sv S zc FR1 R1]

open Classical in
/-- **The model check of Section F.2** on the full models: a matched full debit of `M₀` that is
large in the reference measure is read piece by piece in its row and the reference, and a piece
where they disagree is a discrepancy. -/
noncomputable def modelStage2 (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) : ExD n k Unit :=
  if h : ∃ a : Fin 2, ∃ i, (R a).rW / (8 * (k : ℝ) ^ 2) <
      fullRef inp sv D (R a) (FR a).2 i (inp.M₀ i) then
    (OracleDenseStockPrelim.readKeys (fun x : Fin k × CakeSlot => inp.reader x.1) (fun x => x.2)
      ((fullDeb inp sv D (D.Wa h.choose) (R h.choose) (FR h.choose).1 h.choose_spec.choose
          (inp.M₀ h.choose_spec.choose)).map (fun S => (h.choose_spec.choose, S)) ++
        (fullDeb inp sv D (D.Wa h.choose) (R h.choose) (FR h.choose).1 h.choose_spec.choose
          (inp.M₀ h.choose_spec.choose)).map (fun S => (inp.r_ref, S)))).map fun vals =>
      if h3 : ∃ S ∈ fullDeb inp sv D (D.Wa h.choose) (R h.choose) (FR h.choose).1
          h.choose_spec.choose (inp.M₀ h.choose_spec.choose), OracleDensePrelim.δt k <
            vals (inp.r_ref, S) / sv inp.r_ref -
              vals (h.choose_spec.choose, S) / sv h.choose_spec.choose then
        .error (.discrepancy h3.choose h.choose_spec.choose inp.r_ref)
      else .error (.completed (fun _ => []) (Equiv.refl _))
  else .pure (.ok ())

/-- **The working-slot grants in the stock's order.** The reference buyer cuts each `W_a` into
consecutive grants of reference value `wFracF l · v_r(W_a)`. -/
noncomputable def wgStage2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (Dset : Fin 2 → Finset (Fin k × Fin k)) (α : ℝ) :
    RWTree n (Fin 2 → Fin k → CakeSlot) :=
  (TK.cutConsecutiveSubslots (refR inp) k hk (D.Wa 0)
      (fun p => wFracF inp sv D (R 0) (FR 0).2 (Dset 0) α ((stockOrder k).symm p) * (R 0).rW)).bind
    fun g0 =>
  (TK.cutConsecutiveSubslots (refR inp) k hk (D.Wa 1)
      (fun p => wFracF inp sv D (R 1) (FR 1).2 (Dset 1) α ((stockOrder k).symm p) * (R 1).rW)).map
    fun g1 => ![fun t => g0 (stockOrder k t), fun t => g1 (stockOrder k t)]

/-- The value of the arms at title `t` in row `i`, from the readings. -/
noncomputable def armsVal (D : LD2 k) (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (i t : Fin k) :
    ℝ :=
  ∑ s, ((if D.sP s = t then (fg i s).1 else 0) + (if D.sQ s = t then (fg i s).2 else 0))

/-- The open tables of the two layouts. -/
noncomputable def openTbl2 (D : LD2 k) (pv : Fin k × CakeSlot → ℝ)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (a : Fin 2) (i t : Fin k) : ℝ :=
  inp.A_mod i t + pvOf2 D pv a (OracleDenseStockPrelim.rep inp i) t + armsVal D fg i t +
    tw a (OracleDenseStockPrelim.rep inp i) t

/-- The two lists of a row's comparison in layout `a` against the rival `t`. -/
noncomputable def lstL2 (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (a : Fin 2) (i t : Fin k) : List CakeSlot :=
  fullDeb inp sv D (D.Wa a) R FM i t ++ [D.wg a (MoptF inp sv D R RF i)]

noncomputable def lstR2 (sv : Fin k → ℝ) (D : LD2 k) (R : DRec k)
    (FM : (Fin D.S.numForeground × Fin 2) × Fin k → CakeSlot)
    (RF : (Fin D.S.numForeground × Fin 2) × Fin k → ℝ) (a : Fin 2) (i t : Fin k) : List CakeSlot :=
  fullDeb inp sv D (D.Wa a) R FM i (MoptF inp sv D R RF i) ++ [D.wg a t]

/-- The matchings of the two layouts. -/
noncomputable def Mlay (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (a : Fin 2) : Fin k ≃ Fin k :=
  MoptF inp sv D (R a) (FR a).2

/-- **The witness of a row**: if the larger excess is positive, align the two lists of its
comparison against the rival inside `W_a` and separate the pair onto the spare. -/
noncomputable def witStep2 (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (A : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k) :
    RWTree n (CakeSlot × CakeSlot) :=
  let E := excess inp A (Mlay inp sv D R FR) (bErr inp sv)
  let a := bestA E i
  let t := rival inp (A a) (Mlay inp sv D R FR a) i
  if 0 < E a i then
    auditE (refR inp) (inp.reader i) (D.Wa a) (D.spare a)
      (lstL2 inp sv D (R a) (FR a).1 (FR a).2 a i t) (lstR2 inp sv D (R a) (FR a).1 (FR a).2 a i t)
  else .pure (OracleEncBotDebitLay.emptyAt (D.Wa a), OracleEncBotDebitLay.emptyAt (D.spare a))

/-- **The witness stage**: one witness per row. -/
noncomputable def witStage2 (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (A : Fin 2 → Fin k → Fin k → ℝ) :
    RWTree n (Fin k → CakeSlot × CakeSlot) :=
  runFin k (witStep2 inp sv D R FR A)

/-- The marked-gap threshold `h = u / (128 k²)` in reserve units. -/
noncomputable def markThr (k : ℕ) : ℝ := uW k / (128 * (k : ℝ) ^ 2)

/-- The high-window ratio `λ = u / (2 k²)`. -/
noncomputable def lamH (k : ℕ) : ℝ := uW k / (2 * (k : ℝ) ^ 2)

/-- A designated edge of layout `1` whose true gap is below the marked threshold while the row's
old-price error is small. -/
def HiBad (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k) (Dset : Finset (Fin k × Fin k))
    (x : Fin k × Fin k) : Prop :=
  x ∈ Dset ∧ A 1 x.1 (M 1 x.1) - A 1 x.1 x.2 < markThr k * (S.bVal x.1 * sv x.1) ∧
    bErr inp sv x.1 ≤ markThr k * (S.bVal x.1 * sv x.1)

open Classical in
/-- **The high-window test** of the first designated edge of layout `1` with a small true gap
(Section A.3), on `W_1`, the calibration host and the spare of `W_1`. -/
noncomputable def hiStage (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) (A : Fin 2 → Fin k → Fin k → ℝ)
    (Dset : Finset (Fin k × Fin k)) : RWTree n (Option (CakeSlot × CakeSlot × ℝ × Fin k)) :=
  if h : ∃ x, HiBad inp sv D.S A (Mlay inp sv D R FR) Dset x then
    (highWinE (refR inp) (inp.reader h.choose.1) (lamH k) (D.Wa 1) (atom D.S (.sp 7)) (D.spare 1)
        (calPre zc) (lstL2 inp sv D (R 1) (FR 1).1 (FR 1).2 1 h.choose.1 h.choose.2)
        (lstR2 inp sv D (R 1) (FR 1).1 (FR 1).2 1 h.choose.1 h.choose.2)).map fun w =>
      some (w.1, w.2.1, w.2.2, h.choose.1)
  else .pure none

/-- The host indices of a high-window witness: two distinct whole slots among the spare of `W_1`,
`W_1` and the calibration host, containing the two arms. -/
def HostsOK (D : LD2 k) (X Y : CakeSlot) (xy : Fin 8 × Fin 8) : Prop :=
  xy.1 ∈ [LD.spI 1, wI 1, 7] ∧ xy.2 ∈ [LD.spI 1, wI 1, 7] ∧ xy.1 ≠ xy.2 ∧
    X.toSet ⊆ (atom D.S (.sp xy.1)).toSet ∧ Y.toSet ⊆ (atom D.S (.sp xy.2)).toSet

open Classical in
/-- The host indices of a high-window witness. -/
noncomputable def hostsOf (D : LD2 k) (X Y : CakeSlot) : Fin 8 × Fin 8 :=
  if h : ∃ xy, HostsOK D X Y xy then h.choose else (wI 1, 7)

/-- The window witness of the hand-off, if any: the low-window witness, or the high-window
witness. -/
noncomputable def winOf (D : LD2 k) (wlow : Option (WinW k))
    (whi : Option (CakeSlot × CakeSlot × ℝ × Fin k)) : Option (WinW k) :=
  match wlow with
  | some w => some w
  | none => whi.map fun w => (w.2.2.2, (hostsOf D w.1 w.2.1).1, (hostsOf D w.1 w.2.1).2, w.1,
      w.2.1, w.2.2.1)

end Protocol
/-! ### The calibrated exits and the hand-off -/

section Exits

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The saved account of a calibrated exit on layout `a`: its grants, with the reserve as the held
chart. -/
noncomputable def savedAcct2 (D : LD2 k) (a : Fin 2) (M : Fin k ≃ Fin k) : EnclosedAccount k :=
  ⟨(D.srcL a).grantsOf, [tailEntry D.S.C0], inp.G, M⟩

/-- A payment of layout `a` of `D'` from the reserve `C_0`, with failed readings measured on the
saved account of `D`. -/
noncomputable def payLay2 (hk : 0 < k) (D D' : LD2 k) (a : Fin 2) (M : Fin k ≃ Fin k)
    (c : Fin k → ℝ) : PayLayout k :=
  ⟨hk, savedAcct2 inp D a M, (D'.srcL a).grantsOf, D.S.C0, [], c, c inp.r_ref⟩

/-- Pay a plan in the stock's order of titles. -/
noncomputable def payStock (L : PayLayout k) (pl : LPlan k) : RWTree n (EnclosedLevelOutcome k) :=
  payLayout inp L { pl with titleEquiv := (stockOrder k).symm }

/-- Layout `0`'s table without the arms, in reserve units. -/
noncomputable def baseC2 (D : LD2 k) (A0 : Fin k → Fin k → ℝ)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (c : Fin k → ℝ) (i l : Fin k) : ℝ :=
  (A0 i l - armsVal D fg i l) / c i

/-- Pair scores in reserve units. -/
noncomputable def PC2 {nf : ℕ} (fg : Fin k → Fin nf → ℝ × ℝ) (c : Fin k → ℝ) (s : Fin nf) (i : Fin k) :
    ℝ := (fg i s).1 / c i

noncomputable def QC2 {nf : ℕ} (fg : Fin k → Fin nf → ℝ × ℝ) (c : Fin k → ℝ) (s : Fin nf) (i : Fin k) :
    ℝ := (fg i s).2 / c i

/-- A certified plan for orientation `e` of the comparable pairs (Lemma C.5, comparable stock). -/
def CompPlan2 (D : LD2 k) (A0 : Fin k → Fin k → ℝ) (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ)
    (c : Fin k → ℝ) (front : Fin D.S.numForeground → Fin k) (e : Fin D.S.numForeground → Bool)
    (pl : LPlan k) : Prop :=
  (∀ a l, pl.sc a l = c a * physPairTable (baseC2 D A0 fg c) (PC2 fg c) (QC2 fg c) front
      (fun _ => inp.depot) e a l) ∧ LCert inp c pl

open Classical in
/-- **The comparable calibrated exit**: choose the orientation on the actual table in `C_0` units
with a certified plan, flip the arms of layout `0`, and pay the plan from `C_0` in the stock's
order. -/
noncomputable def compExit2 (D : LD2 k) (A0 : Fin k → Fin k → ℝ) (M0 : Fin k ≃ Fin k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (c : Fin k → ℝ)
    (front : Fin D.S.numForeground → Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  if h : 0 < k ∧ ∃ e pl, CompPlan2 inp D A0 fg c front e pl then
    payStock inp (payLay2 inp h.1 D (layE inp D.S front D.base D.sg D.wg h.2.choose) 0 M0 c)
      h.2.choose_spec.choose
  else .pure (.completed (fun _ => []) (Equiv.refl _))

open Classical in
/-- **The null-reserve calibrated exit** (Section F.4). -/
noncomputable def nullExit2 (D : LD2 k) (M0 : Fin k ≃ Fin k) (c : Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∀ i, c i = 0 then
    .pure (.completed (fun t => (D.srcL 0).grantsOf t ++ if t = inp.depot then [D.S.C0] else []) M0)
  else .pure (.earlyDivision (savedAcct2 inp D 0 M0) .null)

open Classical in
/-- **The fine calibrated exit** (Section F.4): layout `1` exhibits the designated batch, and its
actual table carries a certified plan that deletes the batch. Pay it from `C_0`. -/
noncomputable def fineExit2 (D : LD2 k) (A1 : Fin k → Fin k → ℝ) (M1 : Fin k ≃ Fin k)
    (c : Fin k → ℝ) (Dset1 : Finset (Fin k × Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  if h : 0 < k ∧ ∃ pl : LPlan k, LCert inp c pl ∧ pl.sc = A1 ∧ pl.G' = ⟨inp.G.edges \ Dset1⟩ then
    payStock inp (payLay2 inp h.1 D D 1 M1 c) h.2.choose
  else .pure (.completed (fun _ => []) (Equiv.refl _))

/-- **The calibrated exit of each case.** Equal stock holds no reserve. A window witness rules out
the calibrated outcome of fine stock. -/
noncomputable def calExit2 {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (D : LD2 k)
    (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (c : Fin k → ℝ)
    (front : Fin D.S.numForeground → Fin k) (Dset1 : Finset (Fin k × Fin k))
    (win : Option (WinW k)) : RWTree n (EnclosedLevelOutcome k) :=
  match layCase S with
  | .comparable => compExit2 inp D (A 0) (M 0) fg c front
  | .nullRes => nullExit2 inp D (M 0) c
  | .fine => if win = none ∧ Dset1.Nonempty then fineExit2 inp D (A 1) (M 1) c Dset1
      else .pure (.completed (fun _ => []) (Equiv.refl _))
  | .equal => .pure (.completed (fun _ => []) (Equiv.refl _))

/-- The list multiplier of the witnesses: `2 (6 (12 + 4 n_f) + 4) ≤ 152 + 48 k`. -/
noncomputable def Pw (k : ℕ) : ℝ := 152 + 48 * k

/-- The window witness serves row `i`: it is the row's, and its demand covers the ordinary one. -/
def UseWin (win : Option (WinW k)) (ordD : Fin k → ℝ) (i : Fin k) : Prop :=
  ∃ w, win = some w ∧ w.1 = i ∧ ordD i ≤ Pw k * w.2.2.2.2.2

/-- The hand-off of the enclosed last-scale layout stage. -/
structure EncLayV2Ready (n K k : ℕ) where
  L : OracleEncBotAuditV2.EncTwoLayoutsV2 n K k
  D : LD2 k

/-- The ordinary demand of the hand-off: the larger excess of the row. -/
noncomputable def ordDOf (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (D : LD2 k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (pv : Fin k × CakeSlot → ℝ)
    (tw : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k) : ℝ :=
  max 0 (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv)
    (bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv)) i) i)

/-- The layout of the ordinary witness of a row: the one with the larger excess. -/
noncomputable def bestOf (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (D : LD2 k)
    (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (pv : Fin k × CakeSlot → ℝ)
    (tw : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k) : Fin 2 :=
  bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv)) i

open Classical in
/-- **The packaged hand-off.** -/
noncomputable def mkReadyV2 (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (D : LD2 k) (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (pv : Fin k × CakeSlot → ℝ)
    (tw : Fin 2 → Fin k → Fin k → ℝ) (wits : Fin k → CakeSlot × CakeSlot)
    (win : Option (WinW k)) (front : Fin D.S.numForeground → Fin k)
    (Dset1 : Finset (Fin k × Fin k)) : EncLayV2Ready n K k :=
  { L :=
      { toEncTwoLayouts :=
        { mode := if layCase S = .fine then .fineMode else .compOrFixed
          C_opt := if S.kind = .equal then none else some S.C0
          cVal := fun i => S.bVal i * sv i
          ord := fun _ => D.σ
          T := fun a => atom D.S (.sp (tI a))
          shG := fun a s => D.sg a (D.σ s)
          anchorHost := atom D.S (.sp 6)
          homeBk := fun t b => D.S.homeBackup (t, b)
          srcCore := fun a => D.coreF a ++ grantLay (D.wg a)
          A_open := openTbl2 inp D pv fg tw
          M_open := Mlay inp sv D R FR
          D_err := fun i => if h : UseWin win (ordDOf inp sv D fg R FR pv tw) i then
              Pw k * h.choose.2.2.2.2.2 else ordDOf inp sv D fg R FR pv tw i
          wit := fun i => if h : UseWin win (ordDOf inp sv D fg R FR pv tw) i then
              ⟨0, D.witCoreH 0 h.choose.2.1 h.choose.2.2.1, atom D.S (.sp h.choose.2.1),
                h.choose.2.2.2.1, atom D.S (.sp h.choose.2.2.1), h.choose.2.2.2.2.1⟩
            else
              ⟨oth (bestOf inp sv D fg R FR pv tw i),
                D.witCoreH (oth (bestOf inp sv D fg R FR pv tw i))
                  (wO (oth (bestOf inp sv D fg R FR pv tw i)))
                  (LD.spI (oth (oth (bestOf inp sv D fg R FR pv tw i)))),
                D.hX (oth (bestOf inp sv D fg R FR pv tw i)), (wits i).1,
                D.hY (oth (bestOf inp sv D fg R FR pv tw i)), (wits i).2⟩
          wit0 := ⟨0, D.witCore 0 (calZ zc.2), D.hX 0, emptyAt (D.hX 0), D.hY 0, emptyAt (D.hY 0)⟩
          cal_opt := zc.2.map fun res => (res.Z, res.attainer)
          zVal := fun i => match zc.2 with
            | some res => res.zVal i * sv i
            | none => 0
          calPassed := calPassedOf zc.2
          Fsh := D.P.F
          runCalibrated := calExit2 inp S D (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) fg
            (fun i => S.bVal i * sv i) front Dset1 win }
        sv := sv }
    D := D }

/-- The hand-off in the format of the excessive-demand test of `OracleEncBotDebitLay`. -/
noncomputable def toDebit (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (r : EncLayV2Ready n K k) : EncDebitReady n K k :=
  ⟨r.L.toEncTwoLayouts, sv, bErr inp sv, layCase S⟩

/-- **The layout stage** (Sections F.2 and F.4 with Appendix D). -/
noncomputable def layStageV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR : Fin 2 → FaceRec S.numForeground k) (wlow : Option (WinW k)) :
    RWTree n (EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k) :=
  (bindD (okD (TK.evalSlotListOnFinset (loV2 S inp.W_slot) {refR inp})) fun fLo =>
  bindD (okD (cutBS2 inp hk S
      (baseTgtD P.F (fLo (refR inp) / sv inp.r_ref) (vRef S) (fun _ => inp.depot)
        (frontV2 inp hk sv S fg zc (FR 1)) inp.depot) (sv inp.r_ref))) fun cu =>
  bindD (fixStage2 inp sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a))) (fun _ => false))) fun pv =>
  bindD (okD (debStage2 inp sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a))) (fun _ => false)) pv)) fun R =>
  bindD (modelStage2 inp sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a))) (orientV2 inp hk sv S zc (FR 1) (R 1))) R FR) fun _ =>
  bindD (okD (wgStage2 inp hk sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2
      (fun a _ => atom S (.sp (wI a))) (orientV2 inp hk sv S zc (FR 1) (R 1))) R FR
      (DsetV2 inp hk sv S zc (FR 1) (R 1)) (αV2 inp hk sv S zc (FR 1) (R 1)))) fun g =>
  bindD (okD (wReadStage inp g)) fun tw =>
  bindD (okD (witStage2 inp sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
      (orientV2 inp hk sv S zc (FR 1) (R 1))) R FR
      (openTbl2 inp (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) pv fg tw))) fun wits =>
  bindD (okD (hiStage inp sv (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
      (orientV2 inp hk sv S zc (FR 1) (R 1))) R FR zc
      (openTbl2 inp (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) pv fg tw)
      (DsetV2 inp hk sv S zc (FR 1) (R 1) 1))) fun whi =>
  bindD (demStage inp sv (toDebit inp sv S (mkReadyV2 inp sv S zc
      (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) fg R FR pv tw wits
      (winOf (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) wlow whi)
      (frontV2 inp hk sv S fg zc (FR 1)) (DsetV2 inp hk sv S zc (FR 1) (R 1) 1)))) fun _ =>
  .pure (.ok (mkReadyV2 inp sv S zc
      (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) fg R FR pv tw wits
      (winOf (layE inp S (frontV2 inp hk sv S fg zc (FR 1)) cu.1 cu.2 g
        (orientV2 inp hk sv S zc (FR 1) (R 1))) wlow whi)
      (frontV2 inp hk sv S fg zc (FR 1)) (DsetV2 inp hk sv S zc (FR 1) (R 1) 1)))).map toSum

end Exits
/-! ### The private-price exit in the stock's order, and the runner -/

section RunDefs

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- **The private-price exit at the last scale, in the stock's order** (Section D.2). As
`OracleEncBotDebitLay.payTreeL`, except that the reference buyer's cut hands its position
`stockOrder k l` to title `l` (`OracleDenseFinePrelim.payPerm`). -/
noncomputable def payTreeS (sv : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.cutConsecutiveSubslots (OracleDensePrelim.refBuyer inp) (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)) inp.W_slot
      (fun t => payFracL inp sv ((OracleDenseFinePrelim.payPerm k).symm t) * inp.vW)).bind fun pcs =>
    (OracleDensePrelim.runTests inp
        (payTestsL inp (fun t => pcs (OracleDenseFinePrelim.payPerm k t)) sv)).bind fun res =>
      match res with
      | some t => .pure (.discrepancy t.slot t.row inp.r_ref)
      | none =>
          (OracleDenseStockPrelim.readGrid inp.reader
              (fun l => [pcs (OracleDenseFinePrelim.payPerm k (Fin.castSucc l))])
              (OracleDenseStockPrelim.auditPairs inp)).map fun tbl =>
            .continued (fun l => [pcs (OracleDenseFinePrelim.payPerm k (Fin.castSucc l))])
              (pcs (OracleDenseFinePrelim.payPerm k (Fin.last k))) (payGraphL inp sv)
              (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))
              (fun a b => inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b)

/-- **After the stock**: the Appendix D check (Section D.2), the reserve check (Section F.2), the
arm readings and the arm test, Lemma C.3, the face marks and the low-window test, then the
layouts. -/
noncomputable def afterStockV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : RWTree n (EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k) :=
  open Classical in
  if ¬ FitOKL inp sv then (payTreeS inp sv).map .inl
  else if hx : ∃ i, τR k < S.bVal i then
    .pure (.inl (.discrepancy S.C0 (Classical.choose hx) (attainer hk S)))
  else
    (readArms inp S).bind fun fgC =>
    (armTest inp sv S (fun i s => fgC (inp.cls i) s)).bind fun ra =>
      match ra with
      | .error o => .pure (.inl o)
      | .ok _ =>
        (calStage inp sv S).bind fun zc =>
        (faceStage inp sv S (fun i s => fgC (inp.cls i) s)).bind fun FR =>
        (lowStage inp sv S zc (FR 1)).bind fun wlow =>
        layStageV2 inp hk sv S (fun i s => fgC (inp.cls i) s) zc FR wlow

/-- **The enclosed last-scale layout stage, version 2** (Lemma C.5 at `j = H + 1`, Appendix D and
Sections F.2–F.4). -/
noncomputable def runEncDebitLayV2 : RWTree n (EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k) :=
  if hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k then
    (OracleEncBotFull.runEncStock inp hm.1 hm.2).bind fun out =>
      match out with
      | .inl o => .pure (.inl o)
      | .inr q => afterStockV2 inp (hm.1.trans hm.2) q.1 q.2
  else .pure (.inl (.completed (fun _ => []) (Equiv.refl _)))

end RunDefs
/-! ## Part 11: The specifications of the stages

### The cuts in the stock's order -/

section CutSpec2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- What the base and shell cuts guarantee, in the stock's order. -/
structure CutBS2OK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (tgtB : Fin k → ℝ) (svR : ℝ)
    (cu : (Fin k → CakeSlot) × (Fin 2 → Fin k → CakeSlot)) : Prop where
  base_part : OracleLastEnclosed.IsGrantPartition (atom S .baseR) cu.1
  base_cons : IsConsecutiveShellPartition hk (atom S .baseR) fun p => cu.1 ((stockOrder k).symm p)
  base_val : ∀ t, (V (refR inp)).val (cu.1 t).toSet = tgtB t * svR
  sg_part : ∀ a, OracleLastEnclosed.IsGrantPartition (atom S (.sp (tI a))) (cu.2 a)
  sg_cons : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => cu.2 a (shellTitle inp.depot i)
  sg_val : ∀ a t, (V (refR inp)).val (cu.2 a t).toSet = P.F / k * svR

lemma stockOrder_perm_grant {hk : 1 ≤ k} {X : CakeSlot} {out : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X out) (hU : ⋃ t, (out t).toSet = X.toSet)
    (σ : Fin k ≃ Fin k) : OracleLastEnclosed.IsGrantPartition X (fun t => out (σ t)) :=
  grantPart_of_cons hP hU σ

theorem cutBS2_spec (hk : 1 ≤ k) {sv : Fin k → ℝ}
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (tgtB : Fin k → ℝ) (htgt0 : ∀ t, 0 ≤ tgtB t)
    (htgtS : ∑ t, tgtB t = 1 - (P.totalCutCount : ℝ) * P.F) :
    RWTree.Spec V (CutBS2OK V inp hk S tgtB (sv inp.r_ref)) (3 * (k - 1))
      (cutBS2 inp hk S tgtB (sv inp.r_ref)) := by
  set svR := sv inp.r_ref
  have hraw : ∀ X : Set ℝ, (V (refR inp)).val X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref X * svR := by
    intro X
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']
    rfl
  have hsp : ∀ i : Fin 8, (V (refR inp)).val (atom S (.sp i)).toSet = P.F * svR := by
    intro i
    obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
    rw [hraw]
    show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      (S.specialSlots.slotAt i).toSet * svR = _
    rw [hr, ← hPr, hS.hPubRef r]
  have hqF : ∀ i : Fin 8, ∑ _t : Fin k, P.F / k * svR = (V (refR inp)).val (atom S (.sp i)).toSet := by
    intro i
    rw [hsp i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hF0 : 0 ≤ P.F := by unfold StockParams.F; unfold stockSlotValF; positivity
  have hq0 : ∀ _t : Fin k, 0 ≤ P.F / k * svR := fun _ => by
    have := (hpos inp.r_ref).le; positivity
  have hbaseS : ∑ p, tgtB ((stockOrder k).symm p) * svR =
      (V (refR inp)).val (atom S .baseR).toSet := by
    rw [Equiv.sum_comp (stockOrder k).symm (fun t => tgtB t * svR), ← Finset.sum_mul, htgtS,
      hraw]
    show _ = (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
      S.baseRemainder.toSet * svR
    rw [← hPr, hS.hBaseRemRef]
  have hb0 : ∀ p, 0 ≤ tgtB ((stockOrder k).symm p) * svR := fun p =>
    mul_nonneg (htgt0 _) (hpos _).le
  have hbud : (k - 1) + ((k - 1) + (k - 1)) = 3 * (k - 1) := by ring
  rw [← hbud]
  unfold cutBS2
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hb0 hbaseS).bind
    fun bp ⟨hbP, hbU, hbV⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 4)).bind
    fun sh0 ⟨h0P, h0U, h0V⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ hq0 (hqF 5)).map
    fun sh1 ⟨h1P, h1U, h1V⟩ => ?_
  have hsh : ∀ (out : Fin k → CakeSlot),
      (fun i => out (shellPos inp.depot (shellTitle inp.depot i))) = out := by
    intro out; funext i; simp [shellTitle]
  refine ⟨grantPart_of_cons hbP hbU (stockOrder k), ?_, fun t => ?_, fun a => ?_, fun a => ?_,
    fun a t => ?_⟩
  · show IsConsecutiveShellPartition hk _ fun p => bp (stockOrder k ((stockOrder k).symm p))
    simp only [Equiv.apply_symm_apply]; exact hbP
  · show (V (refR inp)).val (bp (stockOrder k t)).toSet = _
    rw [hbV, Equiv.symm_apply_apply]
  · fin_cases a
    · exact grantPart_of_cons h0P h0U (shellPos inp.depot)
    · exact grantPart_of_cons h1P h1U (shellPos inp.depot)
  · fin_cases a
    · show IsConsecutiveShellPartition hk _
        fun i => sh0 (shellPos inp.depot (shellTitle inp.depot i))
      rw [hsh]; exact h0P
    · show IsConsecutiveShellPartition hk _
        fun i => sh1 (shellPos inp.depot (shellTitle inp.depot i))
      rw [hsh]; exact h1P
  · fin_cases a
    · exact h0V _
    · exact h1V _

end CutSpec2

/-! ### The debit marks, the model check and the working-slot grants -/

section DebSpec2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The extra score of the arms of a layout: `capF` per arm. -/
noncomputable def Xarm (D : LD2 k) (sv : Fin k → ℝ) : Fin k → Fin k → ℝ :=
  fun r l => (nArm D l : ℝ) * (capF D.P * sv r)

theorem debStage2_spec (_hinp : inp.Valid j₀ V) {D : LD2 k} {pv : Fin k × CakeSlot → ℝ}
    (hfix : FixPost2 V inp sv D pv)
    (hW : ∀ a i, 0 < (V (inp.reader i)).val (D.Wa a).toSet) :
    RWTree.Spec V (fun R => ∀ a, DRV inp V sv (D.Wa a) (D.fixG a) (Xarm D sv) (R a))
      (debBudget inp sv + debBudget inp sv) (debStage2 inp sv D pv) := by
  unfold debStage2
  refine (debTree_specX inp V sv (D.Wa 0) (D.fixG 0) (Xarm D sv) _ (fun l r hr => ?_)
    (hW 0)).bind fun R0 h0 => ?_
  · rw [hfix.pv_eq 0 l r hr]; rfl
  refine (debTree_specX inp V sv (D.Wa 1) (D.fixG 1) (Xarm D sv) _ (fun l r hr => ?_)
    (hW 1)).map fun R1 h1 => ?_
  · rw [hfix.pv_eq 1 l r hr]; rfl
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact h0
  · exact h1

/-- **The working-slot grants in the stock's order.** -/
theorem wgStage2_spec (hk : 1 ≤ k) (hinp : inp.Valid j₀ V) {D : LD2 k} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {Dset : Fin 2 → Finset (Fin k × Fin k)} {α : ℝ}
    (hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (Dset a) α)
    (hok : ∀ a, ModelOKF inp sv D (R a) (FR a).2 (Dset a) α)
    (hrW : ∀ a, (R a).rW = (V (refR inp)).val (D.Wa a).toSet) (hrWpos : ∀ a, 0 < (R a).rW) :
    RWTree.Spec V (fun g => ∀ a, OracleLastEnclosed.IsGrantPartition (D.Wa a) (g a) ∧
      IsConsecutiveShellPartition hk (D.Wa a) (fun p => g a ((stockOrder k).symm p)) ∧
      ∀ l, (V (refR inp)).val (g a l).toSet =
        wFracF inp sv D (R a) (FR a).2 (Dset a) α l * (R a).rW)
      ((k - 1) + (k - 1)) (wgStage2 inp hk sv D R FR Dset α) := by
  have hsum : ∀ a, ∑ p, wFracF inp sv D (R a) (FR a).2 (Dset a) α ((stockOrder k).symm p) * (R a).rW =
      (V (refR inp)).val (D.Wa a).toSet := by
    intro a
    rw [Equiv.sum_comp (stockOrder k).symm
      (fun l => wFracF inp sv D (R a) (FR a).2 (Dset a) α l * (R a).rW), ← Finset.sum_mul,
      sum_wFracF inp hk sv D (R a) (FR a).2 (Dset a) α, one_mul, hrW a]
  have hnn : ∀ a p, 0 ≤ wFracF inp sv D (R a) (FR a).2 (Dset a) α ((stockOrder k).symm p) * (R a).rW :=
    fun a p => mul_nonneg (wFracF_nonneg hk hinp (hB a) (hok a) _) (hrWpos a).le
  unfold wgStage2
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ (hnn 0) (hsum 0)).bind
    fun g0 ⟨h0P, h0U, h0V⟩ => ?_
  refine (TK.cutConsecutiveSubslots_spec V (refR inp) k hk _ _ (hnn 1) (hsum 1)).map
    fun g1 ⟨h1P, h1U, h1V⟩ => ?_
  intro a
  rcases fin2_cases a with rfl | rfl
  · refine ⟨grantPart_of_cons h0P h0U (stockOrder k), ?_, fun l => ?_⟩
    · show IsConsecutiveShellPartition hk _ fun p => g0 (stockOrder k ((stockOrder k).symm p))
      simp only [Equiv.apply_symm_apply]; exact h0P
    · show (V (refR inp)).val (g0 (stockOrder k l)).toSet = _
      rw [h0V, Equiv.symm_apply_apply]
  · refine ⟨grantPart_of_cons h1P h1U (stockOrder k), ?_, fun l => ?_⟩
    · show IsConsecutiveShellPartition hk _ fun p => g1 (stockOrder k ((stockOrder k).symm p))
      simp only [Equiv.apply_symm_apply]; exact h1P
    · show (V (refR inp)).val (g1 (stockOrder k l)).toSet = _
      rw [h1V, Equiv.symm_apply_apply]

end DebSpec2
/-! ### The model check -/

section ModelSpec2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The data under which the model check is analyzed. -/
structure ModelCtx2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (φ vR : ℝ) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S
  hPr : D.P.r_ref = inp.r_ref
  hFk : D.P.F = OracleDensePrelim.Fm k
  hδk : D.P.δ_raw = OracleLastStep1.lastDelta k
  hbase : ∀ t, (V (refR inp)).val (D.base t).toSet =
    baseFracD D.P.F φ vR D.sP D.sQ D.d t * sv inp.r_ref
  hsg : ∀ a t, (V (refR inp)).val (D.sg a t).toSet = D.P.F / k * sv inp.r_ref
  hlo : listVal (V (refR inp)) D.lo = φ * sv inp.r_ref
  pass : ∀ a, PassFix2 V inp sv D a
  hnf : D.S.numForeground ≤ k
  hlen : ∀ a, (D.fixLay a).length ≤ 1000 * k
  hR : ∀ a, DRV inp V sv (D.Wa a) (D.fixG a) (Xarm D sv) (R a)
  hW : ∀ a i, 0 < (V (inp.reader i)).val (D.Wa a).toSet
  W_eq : D.W = inp.W_slot
  hfg : FgExact V inp D.S fg
  harm : ArmFOK sv D.P.F D.P.δ_raw fg
  hF : ∀ a, FaceOK inp V (D.Wa a) (capF D.P) sv fg (FR a).1 (FR a).2

lemma ModelCtx2.rW_eq {D : LD2 k} {fg} {R : Fin 2 → DRec k} {FR} {φ vR : ℝ}
    (hc : ModelCtx2 V inp sv D fg R FR φ vR) (a : Fin 2) : (R a).rW = D.P.F * sv inp.r_ref := by
  rw [(hc.hR a).rW_eq]; exact ref_W2 hc.hpos hc.stock hc.hPr a

lemma ModelCtx2.rW_pos (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k} {FR}
    {φ vR : ℝ} (hc : ModelCtx2 V inp sv D fg R FR φ vR) (a : Fin 2) : 0 < (R a).rW := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  rw [hc.rW_eq, hc.hFk]
  exact mul_pos (OracleDensePrelim.Fm_pos hk) (hc.hpos _)

/-- **The model stage** returns a discrepancy, or every matched full debit of `M₀` is small in the
reference measure. -/
theorem modelStage2_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {φ vR : ℝ}
    (hc : ModelCtx2 V inp sv D fg R FR φ vR) :
    SpecDep V (fun r q => q ≤ 2 * (5 + 2 * k) ∧ PostD (fun o => o.Sem C_w V inp)
      (fun _ => ∀ a i, fullRef inp sv D (R a) (FR a).2 i (inp.M₀ i) ≤
        (R a).rW / (8 * (k : ℝ) ^ 2)) r) (modelStage2 inp sv D R FR) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold modelStage2
  split_ifs with h
  · set a := h.choose
    set i := h.choose_spec.choose
    have hi := h.choose_spec.choose_spec
    set L := fullDeb inp sv D (D.Wa a) (R a) (FR a).1 i (inp.M₀ i)
    have hlen : L.length ≤ 5 + 2 * k := by
      have h1 := length_fullDeb (D := D) (FM := (FR a).1) (hc.hR a) (hc.hW a) i (inp.M₀ i)
      have h2 := nArm_le D (inp.M₀ i)
      have h3 := hc.hnf
      show (fullDeb inp sv D (D.Wa a) (R a) (FR a).1 i (inp.M₀ i)).length ≤ 5 + 2 * k
      omega
    have hspec := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
      (fun x => x.2) (L.map (fun S => (i, S)) ++ L.map (fun S => (inp.r_ref, S)))
    refine (SpecDep.of_spec hspec).map fun vals q ⟨hv, hq⟩ => ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_map] at hq; omega
    · have hex := debit_disc2 hinp hc.hsv hc.hpos hc.stock hc.hPr hc.hFk hc.hδk hc.hbase hc.hsg
        hc.hlo (hc.pass a) hc.hnf (hc.hlen a) hc.hfg hc.harm (hc.hF a) (hc.hR a) (hc.hW a) i hi
      have hval : ∀ S ∈ L, vals (inp.r_ref, S) = (V (refR inp)).val S.toSet ∧
          vals (i, S) = (V (inp.reader i)).val S.toSet := by
        intro S hS
        exact ⟨hv _ (List.mem_append_right _ (List.mem_map.mpr ⟨S, hS, rfl⟩)),
          hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨S, hS, rfl⟩))⟩
      have h3 : ∃ S ∈ L, OracleDensePrelim.δt k <
          vals (inp.r_ref, S) / sv inp.r_ref - vals (i, S) / sv i := by
        obtain ⟨S, hS, hgap⟩ := hex
        exact ⟨S, hS, by rw [(hval S hS).1, (hval S hS).2]; exact hgap⟩
      simp only [L] at h3
      rw [dite_eq_left h3]
      obtain ⟨hS, hgap⟩ := h3.choose_spec
      set S := h3.choose
      rw [(hval S hS).1, (hval S hS).2] at hgap
      refine ⟨?_, ?_⟩
      · have := fullDeb_sub (hc.hR a) (hc.hF a) i (inp.M₀ i) S hS
        refine this.trans ?_
        have hsub := (hc.stock).hPubSub
        obtain ⟨r, -, hr⟩ := sp_eq_pub hc.stock (wI a)
        show (D.S.specialSlots.slotAt (wI a)).toSet ⊆ _
        rw [hr]; exact hsub r
      · rw [disc_eq, ← δt_eq_ypow]
        have e1 : inp.mval V i inp.W_slot.toSet = sv i := (hc.hsv _).symm
        have e2 : inp.mval V inp.r_ref inp.W_slot.toSet = sv inp.r_ref := (hc.hsv _).symm
        rw [e1, e2, abs_sub_comm]
        refine hgap.le.trans (le_abs_self _)
  · push Not at h
    exact .pure ⟨Nat.zero_le _, fun a i => h a i⟩

/-- **Small matched debits pass the model check**: the subsidies total at most `1/4`, and the
optimal matching's debits are unclipped, when `k α ≤ 1/8`. -/
theorem modelOK_of_small (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {φ vR : ℝ}
    (hc : ModelCtx2 V inp sv D fg R FR φ vR) {Dset : Fin 2 → Finset (Fin k × Fin k)} {α : ℝ}
    (hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (Dset a) α) (hα : (k : ℝ) * α ≤ 1 / 8)
    (hsmall : ∀ a i, fullRef inp sv D (R a) (FR a).2 i (inp.M₀ i) ≤ (R a).rW / (8 * (k : ℝ) ^ 2))
    (a : Fin 2) : ModelOKF inp sv D (R a) (FR a).2 (Dset a) α := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hrW := hc.rW_pos hinp a
  have hτ : ∀ i, fullRef inp sv D (R a) (FR a).2 i (inp.M₀ i) ≤ (1 / (8 * (k : ℝ) ^ 2)) * (R a).rW := by
    intro i; have := hsmall a i; rw [one_div_mul_eq_div]; exact this
  obtain ⟨hs, hm⟩ := model_smallF hinp (hc.hR a) (hc.hW a) (hc.hF a) hrW (hB a) hinp.matching hτ
  refine ⟨?_, fun i => ?_⟩
  · have e : (k : ℝ) * ((k : ℝ) * (1 / (8 * (k : ℝ) ^ 2)) + α) = 1 / 8 + k * α := by
      field_simp
    linarith
  · have h1 := hm i
    have : ((k : ℝ) + 1) * (1 / (8 * (k : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h2 : ((k : ℝ) + 1) * (1 / (8 * (k : ℝ) ^ 2)) * (R a).rW ≤ (R a).rW := by
      nlinarith
    linarith

end ModelSpec2
/-! ### The open tables and the signed witnesses -/

section Tables2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma armsVal_eq {D : LD2 k} {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp D.S fg) (i t : Fin k) :
    armsVal D fg i t = listVal (V (inp.reader i)) (D.armsAt t) := by
  rw [listVal_armsAt]
  unfold armsVal
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hfg i s]

/-- **The tables are the scores of the source layouts** on the open edges. -/
theorem openTbl2_eq (hinp : inp.Valid j₀ V) {D : LD2 k}
    (hcut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V)
    {pv : Fin k × CakeSlot → ℝ} (hfix : FixPost2 V inp sv D pv)
    {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ} (hfg : FgExact V inp D.S fg)
    {tw : Fin 2 → Fin k → Fin k → ℝ}
    (htw : ∀ a, ∀ p ∈ OracleDenseStockPrelim.auditPairs inp,
      tw a p.1 p.2 = listVal (V (inp.reader p.1)) [D.wg a p.2])
    (a : Fin 2) {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) :
    openTbl2 inp D pv fg tw a i t = inp.score V (D.srcL a).grantsOf i t ∧
      openTbl2 inp D pv fg tw a i t = inp.A_mod i t + listVal (V (inp.reader i)) (D.fixG a t) +
        listVal (V (inp.reader i)) (D.armsAt t) + (V (inp.reader i)).val (D.wg a t).toSet := by
  have hph := D.srcL_phys hcut a
  have hrep := OracleDenseStockPrelim.rep_mem_readerReps inp hit
  have hrd := OracleDenseStockPrelim.reader_rep hinp i
  have h1 : pvOf2 D pv a (OracleDenseStockPrelim.rep inp i) t =
      listVal (V (inp.reader i)) (D.fixG a t) := by
    rw [hfix.pv_eq a t _ hrep, hrd]
  have h2 : tw a (OracleDenseStockPrelim.rep inp i) t = (V (inp.reader i)).val (D.wg a t).toSet := by
    rw [htw a (OracleDenseStockPrelim.rep inp i, t)
      ((OracleDenseStockPrelim.mem_auditPairs inp).mpr hrep), hrd]
    simp [listVal]
  have hval : openTbl2 inp D pv fg tw a i t = inp.A_mod i t +
      listVal (V (inp.reader i)) (D.fixG a t) + listVal (V (inp.reader i)) (D.armsAt t) +
        (V (inp.reader i)).val (D.wg a t).toSet := by
    unfold openTbl2; rw [h1, h2, armsVal_eq hfg]
  refine ⟨?_, hval⟩
  rw [hval]
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [mval_grantsOf hph, listVal_perm' (D.srcL_grantsOf a t), OracleDenseAuditG3.listVal_append,
    OracleDenseAuditG3.listVal_append]
  simp [listVal]
  ring

end Tables2

section WitStage2Spec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- Everything the layout stage records before the witnesses. -/
structure TblCtx2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (fg : Fin k → Fin D.S.numForeground → ℝ × ℝ) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) (Dset : Fin 2 → Finset (Fin k × Fin k)) (α : ℝ)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ) (φ vR : ℝ) : Prop where
  model : ModelCtx2 V inp sv D fg R FR φ vR
  ok : ∀ a, ModelOKF inp sv D (R a) (FR a).2 (Dset a) α
  cut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
  wg_ref : ∀ a l, (V (refR inp)).val (D.wg a l).toSet =
    wFracF inp sv D (R a) (FR a).2 (Dset a) α l * (R a).rW
  fix : FixPost2 V inp sv D pv
  tw_eq : ∀ a, ∀ p ∈ OracleDenseStockPrelim.auditPairs inp,
    tw a p.1 p.2 = listVal (V (inp.reader p.1)) [D.wg a p.2]

lemma Wa_spare_disj2 {B : EntranceBank n (Fin k)} {D : LD2 k}
    (hS : PreparedStockValid B V D.P D.S) (a : Fin 2) :
    Disjoint (D.Wa a).toSet (D.spare a).toSet := by
  refine atom_disj hS ?_
  intro h
  have := AIdx.sp.inj h
  fin_cases a <;> simp [wI, LD.spI] at this

/-- The pieces of layout `a`'s fixed holding and arms are pairwise disjoint. -/
lemma fix_arms_pw {D : LD2 k} (hcut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V)
    (a : Fin 2) (l : Fin k) :
    (D.fixG a l ++ D.armsAt l).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  have hph := D.srcL_phys hcut a
  have hsub := grantsOf_sublist (D.srcL a) l
  have hpw := hph.pw.sublist hsub
  have hp := D.srcL_grantsOf a l
  have hpw' := pw_perm hp hpw
  exact (List.pairwise_append.mp hpw').1

/-- **The tables of a recorded layout**: the true fixed score (the recorded score less the face
pieces) plus the grant of `W_a`. -/
lemma tbl_sc2 (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {Dset} {α : ℝ} {pv tw} {φ vR : ℝ}
    (hc : TblCtx2 V inp sv D fg R FR Dset α pv tw φ vR) (a : Fin 2) {i t : Fin k}
    (hit : (i, t) ∈ inp.G.edges) :
    openTbl2 inp D pv fg tw a i t =
      (DRec.sc inp (R a) i t - listVal (V (inp.reader i)) (fcL inp D (FR a).1 i t)) +
        (V (inp.reader i)).val (D.wg a t).toSet := by
  rw [(openTbl2_eq hinp hc.cut hc.fix hc.model.hfg hc.tw_eq a hit).2,
    sc_sub_fcL hinp hc.model.hsv hc.model.hfg (hc.model.hF a) (hc.model.hR a)
      (fix_arms_pw hc.cut a) hit]
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [OracleDenseAuditG3.val_slotListSet_of_pw _ (fix_arms_pw hc.cut a t)]
  simp only [List.map_append, List.sum_append]
  unfold listVal
  ring

/-- What the witness of row `i` guarantees. -/
def WitPost2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (R : Fin 2 → DRec k) (FR : Fin 2 → FaceRec D.S.numForeground k)
    (A : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k) (XY : CakeSlot × CakeSlot) : Prop :=
  XY.1.toSet ⊆ (D.Wa (bestA (excess inp A (Mlay inp sv D R FR) (bErr inp sv)) i)).toSet ∧
  XY.2.toSet ⊆ (D.spare (bestA (excess inp A (Mlay inp sv D R FR) (bErr inp sv)) i)).toSet ∧
  (V (refR inp)).val XY.1.toSet = (V (refR inp)).val XY.2.toSet ∧
  max 0 (excess inp A (Mlay inp sv D R FR) (bErr inp sv)
      (bestA (excess inp A (Mlay inp sv D R FR) (bErr inp sv)) i) i) ≤
    Pw k * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet|

/-- The cost of one witness. -/
def witCost2 (nf : ℕ) : ℕ := 130 + 36 * nf

theorem witStep2_spec (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {Dset} {α : ℝ} {pv tw} {φ vR : ℝ}
    (hc : TblCtx2 V inp sv D fg R FR Dset α pv tw φ vR) (hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (Dset a) α)
    (i : Fin k) :
    RWTree.Spec V (WitPost2 V inp sv D R FR (openTbl2 inp D pv fg tw) i)
      (witCost2 D.S.numForeground)
      (witStep2 inp sv D R FR (openTbl2 inp D pv fg tw) i) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  dsimp only [witStep2, WitPost2]
  generalize hA : openTbl2 inp D pv fg tw = A
  generalize hE : excess inp A (Mlay inp sv D R FR) (bErr inp sv) = E
  generalize ha : bestA E i = a
  have hMi : (i, Mlay inp sv D R FR a i) ∈ inp.G.edges :=
    (BipOpenGraph.mem_perfectMatchings.mp (MoptF_spec (sv := sv) (D := D) (R := R a)
      (RF := (FR a).2) hinp).1) i
  have hne : (inp.G.neighbors i).Nonempty :=
    ⟨Mlay inp sv D R FR a i, BipOpenGraph.mem_neighbors.mpr hMi⟩
  obtain ⟨ht, hsh⟩ := rival_spec inp (A a) (Mlay inp sv D R FR a) i hne
  generalize htd : rival inp (A a) (Mlay inp sv D R FR a) i = t at ht hsh ⊢
  split_ifs with hpos
  · have hm := hc.model
    have hsupp := (plan_facts hinp (hB a)).1
    obtain ⟨hcmp, hμ⟩ := lists_compareF hinp (hm.hR a) (hm.hW a) hm.hsv (hm.hF a)
      (hm.rW_pos hinp a) (hc.wg_ref a) ht ((hc.ok a).2 i)
    have hslack : 0 ≤ BipOpenGraph.supportSlack (modelF inp sv D (R a) (FR a).2)
        (MoptF inp sv D (R a) (FR a).2) (psubF inp sv D (R a) (FR a).2 (Dset a) α) i t := by
      unfold BipOpenGraph.supportSlack
      have := hsupp.2 i t ht
      linarith
    have hAt := tbl_sc2 hinp hc a ht
    have hAM := tbl_sc2 hinp hc a hMi
    rw [hA] at hAt hAM
    have hEeq : E a i = A a i t - A a i (Mlay inp sv D R FR a i) - bErr inp sv i := by
      rw [← hE]
      show inp.G.rowShortfall (A a) (Mlay inp sv D R FR a) i - bErr inp sv i = _
      rw [hsh]
    set Lr := lstL2 inp sv D (R a) (FR a).1 (FR a).2 a i t
    set Rr := lstR2 inp sv D (R a) (FR a).1 (FR a).2 a i t
    have hgap : E a i ≤ listVal (V (inp.reader i)) Rr - listVal (V (inp.reader i)) Lr := by
      rw [hEeq, hAt, hAM]
      simp only [Lr, Rr, lstL2, lstR2]
      simp only [Mlay] at hcmp ⊢
      linarith
    have hlenL : Lr.length ≤ 6 + 2 * D.S.numForeground := by
      simp only [Lr, lstL2]
      rw [List.length_append, List.length_singleton]
      have := length_fullDeb (D := D) (FM := (FR a).1) (hm.hR a) (hm.hW a) i t
      have := nArm_le D t
      have := hm.hnf
      omega
    have hlenR : Rr.length ≤ 6 + 2 * D.S.numForeground := by
      simp only [Rr, lstR2]
      rw [List.length_append, List.length_singleton]
      have := length_fullDeb (D := D) (FM := (FR a).1) (hm.hR a) (hm.hW a) i
        (MoptF inp sv D (R a) (FR a).2 i)
      have := nArm_le D (MoptF inp sv D (R a) (FR a).2 i)
      have := hm.hnf
      omega
    have hsubW : ∀ l, (D.wg a l).toSet ⊆ (D.Wa a).toSet := fun l => (hc.cut.wg a).1 l
    have hL : ∀ S ∈ Lr, S.toSet ⊆ (D.Wa a).toSet := by
      intro S hS
      simp only [Lr, lstL2] at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact fullDeb_sub (hm.hR a) (hm.hF a) i t S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hR' : ∀ S ∈ Rr, S.toSet ⊆ (D.Wa a).toSet := by
      intro S hS
      simp only [Rr, lstR2] at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact fullDeb_sub (hm.hR a) (hm.hF a) i _ S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hdisj := Wa_spare_disj2 hm.stock a
    have hfit : (V (refR inp)).val (D.Wa a).toSet / 2 ≤ (V (refR inp)).val (D.spare a).toSet := by
      obtain ⟨hsp, -⟩ := ref_atom2 hm.hpos hm.stock hm.hPr
      unfold LD2.Wa LD2.spare
      rw [hsp, hsp]
      have : 0 ≤ D.P.F * sv inp.r_ref := by
        rw [hm.hFk]; exact mul_nonneg (OracleDensePrelim.Fm_pos hk).le (hm.hpos _).le
      linarith
    have hμ' : (Rr.map fun S => (V (refR inp)).val S.toSet).sum ≤
        (Lr.map fun S => (V (refR inp)).val S.toSet).sum := by
      have hrW := hm.rW_pos hinp a
      have := mul_nonneg hslack hrW.le
      have e := hμ
      unfold listVal at e
      simp only [Rr, Lr, lstR2, lstL2]
      linarith
    have hv : (Lr.map fun S => (V (inp.reader i)).val S.toSet).sum <
        (Rr.map fun S => (V (inp.reader i)).val S.toSet).sum := by
      have := hgap; unfold listVal at this; linarith
    have hspec := auditE_spec V (refR inp) (inp.reader i) (D.Wa a) (D.spare a) hdisj hfit
      Lr Rr hL hR' hμ' hv
    have hcost : auditECost (Lr.length + Rr.length) ≤ witCost2 D.S.numForeground := by
      unfold auditECost witCost2; omega
    have hnfk := hm.hnf
    refine (hspec.mono_budget hcost).mono_post fun XY ⟨h1, h2, h3, h4⟩ => ?_
    unfold WitPost2
    rw [hE, ha]
    refine ⟨h1, h2, h3, ?_⟩
    rw [max_eq_right hpos.le]
    have hlen : (((Lr.length + Rr.length : ℕ)) : ℝ) ≤ 12 + 4 * k := by
      have : Lr.length + Rr.length ≤ 12 + 4 * k := by omega
      exact_mod_cast this
    have hlen0' : (0 : ℝ) ≤ ((Lr.length + Rr.length : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((Lr.length + Rr.length : ℕ) : ℝ) = len at hlen h4 hlen0'
    have hlen0 : (0 : ℝ) ≤ len := hlen0'
    have hden : (0 : ℝ) < 2 * (6 * len + 4) := by positivity
    have hden' : 2 * (6 * len + 4) ≤ Pw k := by unfold Pw; linarith
    have hgap' : E a i ≤ (Rr.map fun S => (V (inp.reader i)).val S.toSet).sum -
        (Lr.map fun S => (V (inp.reader i)).val S.toSet).sum := by
      unfold listVal at hgap; exact hgap
    rw [div_le_iff₀ hden] at h4
    have habs := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
    nlinarith
  · refine .pure ?_
    unfold WitPost2
    rw [hE, ha]
    refine ⟨OracleEncBotDebitLay.emptyAt_sub _, OracleEncBotDebitLay.emptyAt_sub _, ?_, ?_⟩
    · show (V (refR inp)).val (OracleEncBotDebitLay.emptyAt (D.Wa a)).toSet = (V (refR inp)).val (OracleEncBotDebitLay.emptyAt (D.spare a)).toSet
      rw [OracleEncBotDebitLay.emptyAt_toSet, OracleEncBotDebitLay.emptyAt_toSet]
    · push Not at hpos
      rw [max_eq_left hpos]
      have : (0 : ℝ) ≤ Pw k := by unfold Pw; positivity
      positivity

theorem witStage2_spec (hinp : inp.Valid j₀ V) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {Dset} {α : ℝ} {pv tw} {φ vR : ℝ}
    (hc : TblCtx2 V inp sv D fg R FR Dset α pv tw φ vR)
    (hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (Dset a) α) :
    RWTree.Spec V (fun res => ∀ i, WitPost2 V inp sv D R FR (openTbl2 inp D pv fg tw) i (res i))
      (witCost2 D.S.numForeground * k) (witStage2 inp sv D R FR (openTbl2 inp D pv fg tw)) := by
  have h := spec_runFin (V := V) k (fun i => WitPost2 V inp sv D R FR (openTbl2 inp D pv fg tw) i)
    (fun _ => witCost2 D.S.numForeground) (witStep2 inp sv D R FR (openTbl2 inp D pv fg tw))
    (fun i => witStep2_spec hinp hc hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold witStage2
  rw [mul_comm]
  exact h

end WitStage2Spec
/-! ### The arm test, the face marks and the low-window test -/

section ArmFaceSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma armSlot_eq {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (x : Fin S.numForeground × Fin 2) :
    armSlot S x = if x.2 = 0 then S.fgLeft x.1 else S.fgRight x.1 := rfl

lemma raw_of_norm (hpos : ∀ a, 0 < sv a) (i : Fin k) (X : Set ℝ) :
    inp.mval V i X = (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X * sv i := by
  rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos i).ne']

/-- The reference buyer values every arm at `F σ_r(W)`. -/
lemma ref_arm (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (x : Fin S.numForeground × Fin 2) :
    inp.mval V inp.r_ref (armSlot S x).toSet = P.F * sv inp.r_ref := by
  rw [raw_of_norm hpos, armSlot_eq, ← hPr]
  split_ifs
  · rw [(hS.hFgRef x.1).1]
  · rw [(hS.hFgRef x.1).2]

lemma armV_eq {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg) (i : Fin k)
    (x : Fin S.numForeground × Fin 2) :
    armV fg i x = inp.mval V i (armSlot S x).toSet := by
  unfold armV EnclosedLevelInput.mval
  rw [hfg i x.1, armSlot_eq]
  split_ifs <;> rfl

/-- **The arm test** returns a discrepancy, or every row values every arm within `δ_raw` of `F`. -/
theorem armTest_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hδ : P.δ_raw = OracleLastStep1.lastDelta k)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg) :
    SpecDep V (fun r q => q ≤ 0 ∧ PostD (fun o => o.Sem C_w V inp)
      (fun _ => ArmFOK sv P.F P.δ_raw fg) r) (armTest inp sv S fg) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold armTest
  split_ifs with h
  · refine .pure ⟨le_rfl, ?_, ?_⟩
    · exact (atom_sub hS _).trans (le_of_eq rfl)
    · set p := h.choose
      have hp := h.choose_spec
      have hsi := hpos p.1
      rw [← hsv, ← hsv, ref_arm hpos hS hPr, mul_div_assoc, div_self (hpos _).ne', mul_one,
        ← armV_eq hfg]
      have h1 : P.δ_raw < |armV fg p.1 p.2 / sv p.1 - P.F| := by
        have e : armV fg p.1 p.2 / sv p.1 - P.F = (armV fg p.1 p.2 - P.F * sv p.1) / sv p.1 := by
          field_simp
        rw [e, abs_div, abs_of_pos hsi, lt_div_iff₀ hsi]
        exact hp
      have h2 := OracleEncBotFull.discGap_le_lastDelta hk
      rw [← hδ] at h2
      linarith
  · push Not at h
    exact .pure ⟨le_rfl, fun i x => h (i, x)⟩

/-- The face targets fit the working slots once the arm test passed. -/
lemma faceTgt_bounds (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hδF : 3 * P.δ_raw ≤ P.F) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (harm : ArmFOK sv P.F P.δ_raw fg) (j : Fin 8) (p : (Fin S.numForeground × Fin 2) × Fin k) :
    0 ≤ faceTgt (capF P) sv fg p ∧ faceTgt (capF P) sv fg p ≤ 2 * P.δ_raw * sv p.2 ∧
      faceTgt (capF P) sv fg p ≤ (V (inp.reader p.2)).val (atom S (.sp j)).toSet := by
  have h1 := abs_le.mp (harm p.2 p.1)
  have hsi := hpos p.2
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS j
  have hW := abs_le.mp (hS.hPubFTest r p.2)
  have hWv : (P.F - P.δ_raw) * sv p.2 ≤ (V (inp.reader p.2)).val (atom S (.sp j)).toSet := by
    have e := raw_of_norm (V := V) (inp := inp) hpos p.2 (S.publicStock r).toSet
    show _ ≤ (V (inp.reader p.2)).val (S.specialSlots.slotAt j).toSet
    rw [hr]
    have : (P.F - P.δ_raw) ≤ (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V p.2
        (S.publicStock r).toSet := by linarith
    unfold EnclosedLevelInput.mval at e
    rw [e]
    exact mul_le_mul_of_nonneg_right this hsi.le
  unfold faceTgt capF
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have : (P.F + P.δ_raw) * sv p.2 - armV fg p.2 p.1 ≤ 2 * P.δ_raw * sv p.2 := by nlinarith
  have h3 : 2 * P.δ_raw * sv p.2 ≤ (P.F - P.δ_raw) * sv p.2 := by nlinarith
  linarith

/-- **The face marks** of both working slots. -/
theorem faceStage_spec (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hδF : 3 * P.δ_raw ≤ P.F) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (harm : ArmFOK sv P.F P.δ_raw fg) :
    RWTree.Spec V (fun FR => ∀ a, FaceOK inp V (atom S (.sp (wI a))) (capF P) sv fg (FR a).1 (FR a).2)
      ((2 * S.numForeground * k + 2 * S.numForeground * k) +
        (2 * S.numForeground * k + 2 * S.numForeground * k)) (faceStage inp sv S fg) := by
  unfold faceStage
  have ht : ∀ a : Fin 2, ∀ p : (Fin S.numForeground × Fin 2) × Fin k,
      0 ≤ faceTgt (capF P) sv fg p ∧
        faceTgt (capF P) sv fg p ≤ (V (inp.reader p.2)).val (atom S (.sp (wI a))).toSet :=
    fun a p => ⟨(faceTgt_bounds hpos hS hδF harm (wI a) p).1,
      (faceTgt_bounds hpos hS hδF harm (wI a) p).2.2⟩
  refine (faceTree_spec inp V (atom S (.sp (wI 0))) (capF P) sv fg (ht 0)).bind fun FR0 h0 => ?_
  refine (faceTree_spec inp V (atom S (.sp (wI 1))) (capF P) sv fg (ht 1)).map fun FR1 h1 => ?_
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact h0
  · exact h1

/-- What the low-window stage returns. -/
def LowPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (wlow : Option (WinW k)) : Prop :=
  (¬ (FineCal S zc ∧ ∃ s, LowBad inp sv S zc FR1 s) → wlow = none) ∧
  ∀ w, wlow = some w → FineCal S zc ∧ w.2.1 = wI 1 ∧ w.2.2.1 = 7 ∧
    w.2.2.2.1.toSet ⊆ (atom S (.sp (wI 1))).toSet ∧ w.2.2.2.2.1.toSet ⊆ (atom S (.sp 7)).toSet ∧
    inp.mval V inp.r_ref w.2.2.2.1.toSet = inp.mval V inp.r_ref w.2.2.2.2.1.toSet ∧
    w.2.2.2.2.2 = |inp.mval V w.1 w.2.2.2.1.toSet - inp.mval V w.1 w.2.2.2.2.1.toSet| ∧
    P.q * (S.bVal w.1 * sv w.1) / 8 ≤ w.2.2.2.2.2

lemma uW_pos (hk : 1 ≤ k) : 0 < uW k := ypow_pos hk 504
lemma uW_le_one (hk : 1 ≤ k) : uW k ≤ 1 := ypow_le_one hk 504

lemma thousand_k_le' (hk : 1 ≤ k) : (1000 * (k : ℝ)) ≤ (2 : ℝ) ^ (10 + k) := by
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  rw [pow_add]
  have : (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
  have h2 : (0 : ℝ) ≤ k := by positivity
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

lemma ypow_inv_le' (hk : 1 ≤ k) (a : ℕ) : (ypow k a)⁻¹ ≤ (2 : ℝ) ^ (a * (10 + k)) := by
  rw [← ypow_def, inv_pow, inv_inv, pow_mul']
  have h0 : (0 : ℝ) ≤ 1000 * k := by positivity
  unfold N_prec
  exact pow_le_pow_left₀ h0 (thousand_k_le' hk) a

lemma lowScaleW_le (hk : 1 ≤ k) : lowWindowScale (uW k) ≤ 504 * (10 + k) := by
  unfold lowWindowScale
  refine Nat.floor_le_of_le (OracleLastFineLayout.logb_two_le_of_le ?_ ?_)
  · exact div_pos one_pos (uW_pos hk)
  · rw [one_div]; unfold uW; exact_mod_cast ypow_inv_le' hk 504

/-- **The low-window stage.** -/
theorem lowStage_spec (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPq : P.q = OracleLastStep1.lastQ k)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg)
    {FR1 : FaceRec S.numForeground k}
    (hF1 : FaceOK inp V (atom S (.sp (wI 1))) (capF P) sv fg FR1.1 FR1.2) :
    RWTree.Spec V (LowPost V inp sv S zc FR1) (2 * (504 * (10 + k)) + 13)
      (lowStage inp sv S zc FR1) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold lowStage
  split_ifs with h
  · obtain ⟨hfc, hex⟩ := h
    set s := hex.choose
    have hs := hex.choose_spec
    set w := S.fgWitness s
    obtain ⟨hfine, hpassd⟩ := hfc
    obtain ⟨hkind, hbpos⟩ := kind_of_layCase_fine hfine
    -- the calibration
    obtain ⟨hok, hsome⟩ := hzc.1 hfine
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hZsub, hzv, -, -, hcle, hpassle, -⟩ := hok.2.2 res (by rw [hres]; rfl)
    have hpassr : res.passed = true := by
      have : calPassedOf zc.2 = true := hpassd
      rw [hres] at this; exact this
    have hZ : calPre zc = res.Z := by unfold calPre; rw [hres]
    have hHZ : HZ inp sv zc = inp.mval V inp.r_ref res.Z.toSet := by
      unfold HZ; rw [hres]; simp only
      rw [hzv, raw_of_norm hpos]
    have hc : 0 < S.bVal w * sv w := mul_pos (hbpos w) (hpos w)
    have hZr : 0 < (V (refR inp)).val res.Z.toSet := by
      have := hcle inp.r_ref (Finset.mem_univ _)
      have hb := hbpos inp.r_ref
      have e := raw_of_norm (V := V) (inp := inp) hpos inp.r_ref res.Z.toSet
      show 0 < inp.mval V inp.r_ref res.Z.toSet
      rw [e]
      exact mul_pos (lt_of_lt_of_le hb this) (hpos _)
    have hZw : (V (inp.reader w)).val res.Z.toSet ≤ 5 * (S.bVal w * sv w) := by
      have := hpassle hpassr w (Finset.mem_univ _)
      have e := raw_of_norm (V := V) (inp := inp) hpos w res.Z.toSet
      show inp.mval V w res.Z.toSet ≤ _
      rw [e]
      have hb := (hbpos w).le
      nlinarith [hpos w]
    -- the interval between the two face marks of the witness row
    set I := lowIvl inp S FR1 s
    have hpre0 := hF1.pre ((s, 0), OracleDenseStockPrelim.rep inp w)
    have hpre1 := hF1.pre ((s, 1), OracleDenseStockPrelim.rep inp w)
    have hrd : inp.reader (OracleDenseStockPrelim.rep inp w) = inp.reader w :=
      OracleDenseStockPrelim.reader_rep hinp w
    have hbnd : ∀ (X : CakeSlot), OracleDenseStockPrelim.IsPrefix (atom S (.sp (wI 1))) X →
        (atom S (.sp (wI 1))).leftEnd ≤ X.rightEnd ∧ X.rightEnd ≤ (atom S (.sp (wI 1))).rightEnd := by
      intro X hX
      exact ⟨hX.left ▸ X.hLe, hX.right_le⟩
    have hpe : ∀ (X : CakeSlot), OracleDenseStockPrelim.IsPrefix (atom S (.sp (wI 1))) X →
        ((atom S (.sp (wI 1))).prefixAt X.rightEnd).toSet = X.toSet := by
      intro X hX
      obtain ⟨h1, h2⟩ := hbnd X hX
      have hc := (atom S (.sp (wI 1))).clamp_eq_of_mem h1 h2
      show Set.Ioc (atom S (.sp (wI 1))).leftEnd ((atom S (.sp (wI 1))).clamp X.rightEnd) =
        Set.Ioc X.leftEnd X.rightEnd
      rw [hc, hX.left]
    have hval_ivl : ∀ v : CakeValuation, v.val I.toSet =
        |v.val (FR1.1 ((s, 0), OracleDenseStockPrelim.rep inp w)).toSet -
          v.val (FR1.1 ((s, 1), OracleDenseStockPrelim.rep inp w)).toSet| := by
      intro v
      have := OracleLastFineLayout.val_ivl v (atom S (.sp (wI 1))) (hbnd _ hpre0) (hbnd _ hpre1)
      rw [hpe _ hpre0, hpe _ hpre1] at this
      exact this
    have hvI : P.q * (S.bVal w * sv w) ≤ (V (inp.reader w)).val I.toSet := by
      rw [hval_ivl]
      have hv0 := hF1.val ((s, 0), OracleDenseStockPrelim.rep inp w)
      have hv1 := hF1.val ((s, 1), OracleDenseStockPrelim.rep inp w)
      simp only at hv0 hv1
      rw [hrd] at hv0 hv1
      rw [hv0, hv1]
      unfold faceTgt armV
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
      have hsvr : sv (OracleDenseStockPrelim.rep inp w) = sv w := by
        rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
      rw [hsvr, hfg, hrd]
      simp only
      have hfine2 := ((hS.hFine hkind).2 s).1
      rw [OracleEncBotStep1.stockBank_normVal hpos, OracleEncBotStep1.stockBank_normVal hpos,
        ← sub_div, abs_div, abs_of_pos (hpos _), le_div_iff₀ (hpos _)] at hfine2
      have e : (capF P * sv w - (V (inp.reader w)).val (S.fgLeft s).toSet) -
          (capF P * sv w - (V (inp.reader w)).val (S.fgRight s).toSet) =
          -((V (inp.reader w)).val (S.fgLeft s).toSet - (V (inp.reader w)).val (S.fgRight s).toSet) := by
        ring
      rw [e, abs_neg]
      unfold EnclosedLevelInput.mval at hfine2
      nlinarith
    have hμI : (V (refR inp)).val I.toSet ≤ uW k * (V (refR inp)).val res.Z.toSet := by
      rw [hval_ivl]
      have hr0 := hF1.ref ((s, 0), OracleDenseStockPrelim.rep inp w)
      have hr1 := hF1.ref ((s, 1), OracleDenseStockPrelim.rep inp w)
      rw [← hr0, ← hr1]
      have h1 : |faceP inp FR1 s 0 w - faceP inp FR1 s 1 w| < uW k * HZ inp sv zc := hs
      have h2 : HZ inp sv zc = (V (refR inp)).val res.Z.toSet := hHZ
      generalize uW k = u0 at h1 ⊢
      rw [h2] at h1
      exact h1.le
    have hdisj : Disjoint (atom S (.sp (wI 1))).toSet (atom S (.sp 7)).toSet :=
      atom_disj hS (by intro h; cases h)
    have hZsub7 : res.Z.toSet ⊆ (atom S (.sp 7)).toSet := hZsub
    have hspec := lowWinE_spec V (refR inp) (inp.reader w) (u := uW k) (ε := P.q)
      (c := S.bVal w * sv w) res.Z I (atom S (.sp (wI 1))) (atom S (.sp 7))
      (OracleLastFineLayout.ivl_sub _ _ _) hdisj hZsub7 hc hZr hZw (uW_pos hk) (uW_le_one hk)
      (by
        rw [hPq, lastQ_eq]; unfold uW
        have := ypow_succ_le hk 503
        have := ypow_anti hk (show 499 ≤ 503 by norm_num)
        have := ypow_succ_le hk 498
        have := (ypow_pos hk 503).le
        linarith) hvI hμI
    rw [hZ]
    refine (hspec.mono_budget ?_).map fun wv hwv => ?_
    · unfold lowCostE; have := lowScaleW_le hk; omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwv
    refine ⟨fun hn => absurd ⟨⟨hfine, hpassd⟩, hex⟩ hn, fun w' hw' => ?_⟩
    obtain rfl := Option.some.inj hw'
    exact ⟨⟨hfine, hpassd⟩, rfl, rfl, h1, h2, h3, h4, h5⟩
  · exact .pure ⟨fun _ => rfl, fun w hw => by cases hw⟩

end ArmFaceSpec
/-! ### The orientation of the fine pairs (Lemma C.1 on the reference model) -/

section C1Spec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The model does not depend on the working-slot grants. -/
lemma modelF_layE_wg {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg wg' : Fin 2 → Fin k → CakeSlot)
    (e : Fin S.numForeground → Bool) (R : DRec k) (RF : (Fin S.numForeground × Fin 2) × Fin k → ℝ) :
    modelF inp sv (layE inp S front base sg wg e) R RF =
      modelF inp sv (layE inp S front base sg wg' e) R RF := rfl

/-- The reference value of the face pieces in an orientation. -/
lemma rfcL_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot)
    (e : Fin S.numForeground → Bool) (RF : (Fin S.numForeground × Fin 2) × Fin k → ℝ) (i l : Fin k) :
    rfcL inp (layE inp S front base sg wg e) RF i l =
      ∑ s, ((if l = (if e s then front s else inp.depot) then
          RF ((s, 0), OracleDenseStockPrelim.rep inp i) else 0) +
        (if l = (if e s then inp.depot else front s) then
          RF ((s, 1), OracleDenseStockPrelim.rep inp i) else 0)) := by
  have h := sum_armList_filter (layE inp S front base sg wg e)
    (fun x => RF (x, OracleDenseStockPrelim.rep inp i)) l
  refine h.trans (Finset.sum_congr rfl fun s _ => ?_)
  simp only [eq_comm (a := l)]
  rfl

/-- **The reference model of layout `1` is the pair table `modelN`** in every orientation. -/
lemma modelF_eq_modelN {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot)
    (e : Fin S.numForeground → Bool) (R : DRec k) (FR1 : FaceRec S.numForeground k)
    (hrW : R.rW = P.F * sv inp.r_ref) :
    modelF inp sv (layE inp S front base sg wg e) R FR1.2 = modelN inp sv S front FR1 R e := by
  funext i l
  show -((DRec.refDeb inp sv R i l + rfcL inp (layE inp S front base sg wg e) FR1.2 i l) / R.rW) = _
  rw [rfcL_layE, hrW]
  unfold modelN physPairTable baseN valPN valQN
  rw [add_div, neg_add, Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold faceP
  cases e s
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> ring
  · simp only [ite_true]
    split_ifs <;> ring

/-- The nominal pair scores are `valPN - valQN`. -/
lemma zN_eq_val {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (FR1 : FaceRec S.numForeground k) (s : Fin S.numForeground) (i : Fin k) :
    zN inp sv S FR1 s i = valPN inp sv S FR1 s i - valQN inp sv S FR1 s i := by
  unfold zN valPN valQN
  ring

/-- The nominal scores are constant on incoming classes. -/
lemma zN_cls {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (FR1 : FaceRec S.numForeground k)
    {a b : Fin k} (h : inp.cls a = inp.cls b) (s : Fin S.numForeground) :
    zN inp sv S FR1 s a = zN inp sv S FR1 s b := by
  unfold zN faceP
  rw [OracleDenseStockPrelim.rep_eq_of_cls h]

/-- The reference row's nominal scores vanish. -/
lemma zN_ref (hinp : inp.Valid j₀ V) (hpos : ∀ a, 0 < sv a)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp S fg) {FR1 : FaceRec S.numForeground k} {W : CakeSlot}
    (hF : FaceOK inp V W (capF P) sv fg FR1.1 FR1.2) (s : Fin S.numForeground) :
    zN inp sv S FR1 s inp.r_ref = 0 := by
  have hrd : inp.reader (OracleDenseStockPrelim.rep inp inp.r_ref) = refR inp :=
    OracleDenseStockPrelim.reader_rep hinp inp.r_ref
  have hsvr : sv (OracleDenseStockPrelim.rep inp inp.r_ref) = sv inp.r_ref := by
    rw [hsv, hsv]; simp only [EnclosedLevelInput.mval, hrd]
  have hb : ∀ b : Fin 2, faceP inp FR1 s b inp.r_ref = capF P * sv inp.r_ref - P.F * sv inp.r_ref := by
    intro b
    unfold faceP
    have hv := hF.val ((s, b), OracleDenseStockPrelim.rep inp inp.r_ref)
    simp only at hv
    rw [hF.ref, ← hrd, hv]
    unfold faceTgt
    simp only
    rw [hsvr, armV_eq hfg, ← ref_arm hpos hS hPr (s, b)]
    simp only [EnclosedLevelInput.mval, hrd]
  unfold zN
  rw [hb 0, hb 1, sub_self, zero_div]

/-- **Lemma C.1 applies to the reference model of layout `1`**: if the fine pairs passed their
low-window checks, some orientation satisfies `C1Good`. -/
theorem exists_c1Good (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) (hk : 1 ≤ k)
    (hpos : ∀ a, 0 < sv a) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp S fg) {FR1 : FaceRec S.numForeground k} {W : CakeSlot}
    (hF : FaceOK inp V W (capF P) sv fg FR1.1 FR1.2)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hpass : FinePass inp sv S zc FR1) (hg : 0 < gN inp sv P zc) (R1 : DRec k) :
    ∃ e, C1Good inp hk (OracleDensePrelim.perfectMatchings_nonempty hinp) sv S zc FR1 R1 e := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  set z := zN inp sv S FR1
  set g := gN inp sv P zc
  have hFpos : 0 < P.F * sv inp.r_ref := mul_pos P.hF_pos (hpos _)
  -- every pair has range at least `g`
  have hR : ∀ s, ∃ i₁ i₂ : Fin k, g ≤ z s i₂ - z s i₁ := by
    intro s
    have hnb := hpass.2 s
    unfold LowBad at hnb
    push Not at hnb
    have hz0 : z s inp.r_ref = 0 := zN_ref hinp hpos hsv hS hPr hfg hF s
    have hw : g ≤ |z s (S.fgWitness s)| := by
      show gN inp sv P zc ≤ |zN inp sv S FR1 s (S.fgWitness s)|
      unfold gN zN
      rw [abs_div, abs_of_pos hFpos, div_le_div_iff_of_pos_right hFpos, abs_sub_comm]
      exact hnb
    rcases le_or_gt 0 (z s (S.fgWitness s)) with h0 | h0
    · refine ⟨inp.r_ref, S.fgWitness s, ?_⟩
      rw [hz0, sub_zero]; rwa [abs_of_nonneg h0] at hw
    · refine ⟨S.fgWitness s, inp.r_ref, ?_⟩
      rw [hz0, zero_sub]; rwa [abs_of_neg h0] at hw
  have hthr : ∀ s, _ := fun s => thr_spec (z := z) hg s (hR s)
  set base := modelN inp sv S (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground z g) FR1 R1
    (fun _ => false)
  obtain ⟨e, M, hMm, -, hdel, hcount⟩ := LastScale.private_depot_placement inp.G hM base z
    (thr z g) (fun s => z s inp.r_ref) inp.depot (α := g / (2 * (k : ℝ))) (a := 0)
    (fun s i => (hthr s).2 i)
    (fun s u hu => by
      have hcu : inp.cls u = inp.cls inp.r_ref :=
        (hinp.depot_private hj₀).1 u (BipOpenGraph.mem_readers.mp hu)
      rw [show z s u = z s inp.r_ref from zN_cls S FR1 hcu s, sub_self, abs_zero])
    (by positivity) (fun s => (hthr s).1)
  have hfront : chooseFronts inp.G (LastScale.thresholdBits z (thr z g)) =
      @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground z g := rfl
  rw [hfront] at hdel hcount
  have htab : pairTable base z (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground z g)
      (fun _ => inp.depot) e =
      modelN inp sv S (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground z g) FR1 R1 e := by
    unfold modelN
    rw [physPairTable_eq_pairTable]
    congr 1
    funext s i
    exact (zN_eq_val S FR1 s i)
  refine ⟨e, M, hMm, fun x hx => ?_, hcount⟩
  obtain ⟨hl, hr, hcl⟩ := hdel x hx
  refine ⟨?_, hr, hcl⟩
  rw [sub_zero, htab] at hl
  exact hl

/-- In the fine pass case, the orientation of the protocol satisfies `C1Good`. -/
theorem orientV2_good (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) (hk : 1 ≤ k)
    (hpos : ∀ a, 0 < sv a) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp S fg) {FR1 : FaceRec S.numForeground k} {W : CakeSlot}
    (hF : FaceOK inp V W (capF P) sv fg FR1.1 FR1.2)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hpass : FinePass inp sv S zc FR1) (hg : 0 < gN inp sv P zc) (R1 : DRec k) :
    (FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e) ∧
    C1Good inp hk (OracleDensePrelim.perfectMatchings_nonempty hinp) sv S zc FR1 R1
      (orientV2 inp hk sv S zc FR1 R1) := by
  classical
  have hex := exists_c1Good hinp hj₀ hk hpos hsv hS hPr hfg hF hpass hg R1
  have hcond : FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e := ⟨hpass, _, hex⟩
  refine ⟨hcond, ?_⟩
  unfold orientV2
  rw [dite_eq_left hcond]
  exact hcond.2.choose_spec.choose_spec

/-- **The designated batches form a batch of the model** in every case. -/
theorem batchOK_V2 (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {FR : Fin 2 → FaceRec S.numForeground k} {R : Fin 2 → DRec k}
    (hrW : (R 1).rW = P.F * sv inp.r_ref) (hg : FinePass inp sv S zc (FR 1) → 0 < gN inp sv P zc)
    (front : Fin S.numForeground → Fin k)
    (hfront : FinePass inp sv S zc (FR 1) →
      front = @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S (FR 1)) (gN inp sv P zc))
    (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot) (a : Fin 2) :
    BatchOK hinp sv (layE inp S front base sg wg (orientV2 inp hk sv S zc (FR 1) (R 1))) (R a)
      (FR a).2 (DsetV2 inp hk sv S zc (FR 1) (R 1) a) (αV2 inp hk sv S zc (FR 1) (R 1)) := by
  classical
  have hy : 0 < ypow k 100 := ypow_pos hk 100
  rcases fin2_cases a with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold αV2; split_ifs
      · exact div_pos (hg (by
          by_contra hn
          have : batchV2 inp hk sv S zc (FR 1) (R 1) = ∅ := by
            unfold batchV2; rw [ite_eq_right (fun h => hn h.1)]
          rename_i hne
          rw [this] at hne; exact Finset.not_nonempty_empty hne)) (by positivity)
      · exact hy
    · intro x hx; simp [DsetV2] at hx
    · intro i l hil; simp [DsetV2] at hil
  · by_cases hc : FinePass inp sv S zc (FR 1) ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
        C1Good inp hk hM sv S zc (FR 1) (R 1) e
    · have hbe : batchV2 inp hk sv S zc (FR 1) (R 1) = deletedFrontEdges inp.G
          (bitsN inp sv S zc (FR 1))
          (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S (FR 1)) (gN inp sv P zc))
          (fun s => !orientV2 inp hk sv S zc (FR 1) (R 1) s) := by
        unfold batchV2; rw [ite_eq_left hc]
      have hgood : C1Good inp hk (OracleDensePrelim.perfectMatchings_nonempty hinp) sv S zc (FR 1)
          (R 1) (orientV2 inp hk sv S zc (FR 1) (R 1)) := by
        unfold orientV2; rw [dite_eq_left hc]
        have := hc.2.choose_spec.choose_spec
        exact this
      obtain ⟨M, -, hdel, -⟩ := hgood
      have hgp := hg hc.1
      by_cases hne : (batchV2 inp hk sv S zc (FR 1) (R 1)).Nonempty
      · have hα : αV2 inp hk sv S zc (FR 1) (R 1) = αN inp sv P zc := by
          unfold αV2; rw [ite_eq_left hne]
        refine ⟨by rw [hα]; unfold αN; positivity, ?_, ?_⟩
        · show batchV2 inp hk sv S zc (FR 1) (R 1) ⊆ inp.G.edges
          rw [hbe]; exact Finset.filter_subset _ _
        · intro i l hil
          show inp.G.HasForcingLossAtLeast _ _ _ i l
          change (i, l) ∈ batchV2 inp hk sv S zc (FR 1) (R 1) at hil
          rw [hbe] at hil
          have h1 := (hdel (i, l) hil).1
          rw [hα, hfront hc.1, modelF_eq_modelN S _ base sg wg _ (R 1) (FR 1) hrW]
          exact h1
      · have hemp : batchV2 inp hk sv S zc (FR 1) (R 1) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨?_, ?_, ?_⟩
        · unfold αV2; rw [ite_eq_right hne]; exact hy
        · show batchV2 inp hk sv S zc (FR 1) (R 1) ⊆ inp.G.edges
          rw [hemp]; exact Finset.empty_subset _
        · intro i l hil
          change (i, l) ∈ batchV2 inp hk sv S zc (FR 1) (R 1) at hil
          rw [hemp] at hil; exact absurd hil (Finset.notMem_empty _)
    · have hemp : batchV2 inp hk sv S zc (FR 1) (R 1) = ∅ := by
        unfold batchV2; rw [ite_eq_right hc]
      have hne : ¬ (batchV2 inp hk sv S zc (FR 1) (R 1)).Nonempty := by
        rw [hemp]; exact Finset.not_nonempty_empty
      refine ⟨?_, ?_, ?_⟩
      · unfold αV2; rw [ite_eq_right hne]; exact hy
      · show batchV2 inp hk sv S zc (FR 1) (R 1) ⊆ inp.G.edges
        rw [hemp]; exact Finset.empty_subset _
      · intro i l hil
        change (i, l) ∈ batchV2 inp hk sv S zc (FR 1) (R 1) at hil
        rw [hemp] at hil; exact absurd hil (Finset.notMem_empty _)

end C1Spec
/-! ### The high-window test -/

section HiSpec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma lamH_pos (hk : 1 ≤ k) : 0 < lamH k := by
  unfold lamH; have := uW_pos hk; positivity

lemma lamH_le_one (hk : 1 ≤ k) : lamH k ≤ 1 := by
  unfold lamH
  have h1 := uW_le_one hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
  rw [div_le_one (by positivity)]
  linarith

lemma ypow507_le_lamH (hk : 1 ≤ k) : ypow k 507 ≤ lamH k := by
  unfold lamH uW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity), ypow_add' k (show 504 + 3 = 507 by norm_num)]
  have h3 : (k : ℝ) ^ 3 * ypow k 3 = (1 / 1000) ^ 3 * ypow k 0 := kpow_ypow hk (by norm_num)
  have h0 : ypow k 0 = 1 := by rw [← ypow_def]; simp
  rw [h0] at h3
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : 2 * (k : ℝ) ^ 2 * ypow k 3 ≤ 1 := by
    have : 2 * (k : ℝ) ^ 2 * ypow k 3 ≤ 2 * ((k : ℝ) ^ 3 * ypow k 3) := by
      have := (ypow_pos hk 3).le
      nlinarith
    linarith
  have h504 := (ypow_pos hk 504).le
  nlinarith

lemma highScaleW_le (hk : 1 ≤ k) : highWindowScale (lamH k) ≤ 507 * (10 + k) + 1 := by
  unfold highWindowScale
  refine Nat.ceil_le.mpr (OracleLastFineLayout.logb_two_le_of_le ?_ ?_)
  · exact div_pos two_pos (lamH_pos hk)
  · have h1 := ypow_inv_le' hk 507
    have h2 := ypow507_le_lamH hk
    have h3 := ypow_pos hk 507
    have h4 : 2 / lamH k ≤ 2 / ypow k 507 := div_le_div_of_nonneg_left (by norm_num) h3 h2
    rw [div_eq_mul_inv 2 (ypow k 507)] at h4
    generalize 507 * (10 + k) = N at h1 ⊢
    rw [pow_succ]
    linarith

/-- What the high-window stage returns. -/
def HiPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (R : Fin 2 → DRec k) (FR : Fin 2 → FaceRec D.S.numForeground k)
    (A : Fin 2 → Fin k → Fin k → ℝ) (Dset : Finset (Fin k × Fin k))
    (whi : Option (CakeSlot × CakeSlot × ℝ × Fin k)) : Prop :=
  ((∀ x, ¬ HiBad inp sv D.S A (Mlay inp sv D R FR) Dset x) → whi = none) ∧
  ∀ w, whi = some w →
    (∃ H₁ ∈ [D.spare 1, D.Wa 1, atom D.S (.sp 7)], ∃ H₂ ∈ [D.spare 1, D.Wa 1, atom D.S (.sp 7)],
      Disjoint H₁.toSet H₂.toSet ∧ w.1.toSet ⊆ H₁.toSet ∧ w.2.1.toSet ⊆ H₂.toSet) ∧
    inp.mval V inp.r_ref w.1.toSet = inp.mval V inp.r_ref w.2.1.toSet ∧
    w.2.2.1 = |inp.mval V w.2.2.2 w.1.toSet - inp.mval V w.2.2.2 w.2.1.toSet| ∧
    lamH k * (D.S.bVal w.2.2.2 * sv w.2.2.2) / (32 * (6 * (13 + 4 * (k : ℝ)) + 4)) ≤ w.2.2.1

/-- The cost of the high-window stage. -/
def hiCost (k : ℕ) : ℕ := 2 * (507 * (10 + k) + 1) + 9 * (12 + 4 * k + 1) + 28

/-- **The high-window stage** (Section A.3). A designated edge of layout `1` whose true gap is
below the marked threshold while its row's old-price error is small gives a pair of equal
reference value on two of the spare of `W_1`, `W_1` and the calibration host, whose values in the
row differ by a fraction of the calibration. -/
theorem hiStage_spec (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {D : LD2 k} {fg} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec D.S.numForeground k} {Dset : Fin 2 → Finset (Fin k × Fin k)} {α : ℝ}
    {pv tw} {φ vR : ℝ} (hc : TblCtx2 V inp sv D fg R FR Dset α pv tw φ vR)
    (hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (Dset a) α)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : CalPost V inp sv D.S zc)
    (hfine : (Dset 1).Nonempty → FineCal D.S zc ∧
      lamH k * inp.mval V inp.r_ref (calPre zc).toSet ≤ α / k * (R 1).rW) :
    RWTree.Spec V (HiPost V inp sv D R FR (openTbl2 inp D pv fg tw) (Dset 1)) (hiCost k)
      (hiStage inp sv D R FR zc (openTbl2 inp D pv fg tw) (Dset 1)) := by
  classical
  unfold hiStage
  split_ifs with h
  · set x := h.choose
    obtain ⟨hxD, hgap, hbx⟩ := h.choose_spec
    set i := x.1
    set l := x.2
    have hm := hc.model
    obtain ⟨hfc, hlead0⟩ := hfine ⟨x, hxD⟩
    obtain ⟨hfine', hpassd⟩ := hfc
    obtain ⟨hkind, hbpos⟩ := kind_of_layCase_fine hfine'
    obtain ⟨hok, hsome⟩ := hzc.1 hfine'
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hZsub, -, -, -, hcle, -, -⟩ := hok.2.2 res (by rw [hres]; rfl)
    have hZ : calPre zc = res.Z := by unfold calPre; rw [hres]
    rw [hZ] at hlead0
    have hil : (i, l) ∈ inp.G.edges := (hB 1).2.1 hxD
    have hMi : (i, Mlay inp sv D R FR 1 i) ∈ inp.G.edges :=
      (BipOpenGraph.mem_perfectMatchings.mp (MoptF_spec (sv := sv) (D := D) (R := R 1)
        (RF := (FR 1).2) hinp).1) i
    obtain ⟨hcmp, hμ⟩ := lists_compareF hinp (hm.hR 1) (hm.hW 1) hm.hsv (hm.hF 1)
      (hm.rW_pos hinp 1) (hc.wg_ref 1) hil ((hc.ok 1).2 i)
    have hslack := (plan_facts hinp (hB 1)).2.1 i l hxD
    have hAt := tbl_sc2 hinp hc 1 hil
    have hAM := tbl_sc2 hinp hc 1 hMi
    set Lr := lstL2 inp sv D (R 1) (FR 1).1 (FR 1).2 1 i l
    set Rr := lstR2 inp sv D (R 1) (FR 1).1 (FR 1).2 1 i l
    have hrW := hm.rW_pos hinp 1
    have hci : 0 < D.S.bVal i * sv i := mul_pos (hbpos i) (hm.hpos i)
    have hlead : lamH k * (V (refR inp)).val res.Z.toSet ≤
        (Lr.map fun S => (V (refR inp)).val S.toSet).sum -
          (Rr.map fun S => (V (refR inp)).val S.toSet).sum := by
      have e := hμ
      unfold listVal at e
      simp only [Lr, Rr, lstL2, lstR2]
      have h2 : α / k * (R 1).rW ≤ BipOpenGraph.supportSlack (modelF inp sv D (R 1) (FR 1).2)
          (MoptF inp sv D (R 1) (FR 1).2) (psubF inp sv D (R 1) (FR 1).2 (Dset 1) α) i l * (R 1).rW :=
        mul_le_mul_of_nonneg_right hslack hrW.le
      show lamH k * inp.mval V inp.r_ref res.Z.toSet ≤ _
      linarith
    have hsmall : (Lr.map fun S => (V (inp.reader i)).val S.toSet).sum -
        (Rr.map fun S => (V (inp.reader i)).val S.toSet).sum ≤
          lamH k * (D.S.bVal i * sv i) / 8 := by
      have e := hcmp
      simp only [Mlay] at hAM
      rw [← hAt, ← hAM] at e
      unfold listVal at e
      have hg : openTbl2 inp D pv fg tw 1 i (Mlay inp sv D R FR 1 i) - openTbl2 inp D pv fg tw 1 i l <
          markThr k * (D.S.bVal i * sv i) := hgap
      have hb : bErr inp sv i ≤ markThr k * (D.S.bVal i * sv i) := hbx
      have hmt : 2 * (markThr k * (D.S.bVal i * sv i)) ≤ lamH k * (D.S.bVal i * sv i) / 8 := by
        unfold markThr lamH
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hu := uW_pos hk
        rw [show 2 * (uW k / (128 * (k : ℝ) ^ 2) * (D.S.bVal i * sv i)) =
          uW k / (2 * (k : ℝ) ^ 2) * (D.S.bVal i * sv i) / 32 by field_simp; ring]
        have : 0 ≤ uW k / (2 * (k : ℝ) ^ 2) * (D.S.bVal i * sv i) := by positivity
        linarith
      simp only [Lr, Rr, lstL2, lstR2]
      simp only [Mlay] at e hg
      linarith
    have hsubW : ∀ l', (D.wg 1 l').toSet ⊆ (D.Wa 1).toSet := fun l' => (hc.cut.wg 1).1 l'
    have hL : ∀ S ∈ Lr, S.toSet ⊆ (D.Wa 1).toSet := by
      intro S hS
      simp only [Lr, lstL2] at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact fullDeb_sub (hm.hR 1) (hm.hF 1) i l S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hR' : ∀ S ∈ Rr, S.toSet ⊆ (D.Wa 1).toSet := by
      intro S hS
      simp only [Rr, lstR2] at hS
      rcases List.mem_append.mp hS with hS | hS
      · exact fullDeb_sub (hm.hR 1) (hm.hF 1) i _ S hS
      · rw [List.mem_singleton] at hS; rw [hS]; exact hsubW _
    have hS := hm.stock
    obtain ⟨hsp, -⟩ := ref_atom2 hm.hpos hS hm.hPr
    have hdj : ∀ a b : Fin 8, a ≠ b → Disjoint (atom D.S (.sp a)).toSet (atom D.S (.sp b)).toSet :=
      fun a b h => atom_disj hS (fun e => h (AIdx.sp.inj e))
    have hF0 : 0 ≤ D.P.F * sv inp.r_ref := by
      rw [hm.hFk]; exact mul_nonneg (OracleDensePrelim.Fm_pos hk).le (hm.hpos _).le
    have hZr : 0 < (V (refR inp)).val res.Z.toSet := by
      have := hcle inp.r_ref (Finset.mem_univ _)
      have e := raw_of_norm (V := V) (inp := inp) hm.hpos inp.r_ref res.Z.toSet
      show 0 < inp.mval V inp.r_ref res.Z.toSet
      rw [e]
      exact mul_pos (lt_of_lt_of_le (hbpos _) this) (hm.hpos _)
    have hZi : D.S.bVal i * sv i ≤ (V (inp.reader i)).val res.Z.toSet := by
      have := hcle i (Finset.mem_univ _)
      have e := raw_of_norm (V := V) (inp := inp) hm.hpos i res.Z.toSet
      show _ ≤ inp.mval V i res.Z.toSet
      rw [e]
      exact mul_le_mul_of_nonneg_right this (hm.hpos i).le
    have hspec := highWinE_spec V (refR inp) (inp.reader i) (lam := lamH k) (c := D.S.bVal i * sv i)
      (D.Wa 1) (atom D.S (.sp 7)) (D.spare 1) res.Z (hdj _ _ (by decide)) (hdj _ _ (by decide))
      (hdj _ _ (by decide)) hZsub
      (by unfold LD2.Wa LD2.spare; rw [hsp, hsp]; linarith)
      (by unfold LD2.spare; rw [hsp, hsp]; linarith)
      Lr Rr hL hR' hci hZr hZi (lamH_pos hk) (lamH_le_one hk) hlead hsmall
    rw [hZ]
    have hlenL : Lr.length ≤ 6 + 2 * k := by
      simp only [Lr, lstL2]
      rw [List.length_append, List.length_singleton]
      have := length_fullDeb (D := D) (FM := (FR 1).1) (hm.hR 1) (hm.hW 1) i l
      have := nArm_le D l
      have := hm.hnf
      omega
    have hlenR : Rr.length ≤ 6 + 2 * k := by
      simp only [Rr, lstR2]
      rw [List.length_append, List.length_singleton]
      have := length_fullDeb (D := D) (FM := (FR 1).1) (hm.hR 1) (hm.hW 1) i
        (MoptF inp sv D (R 1) (FR 1).2 i)
      have := nArm_le D (MoptF inp sv D (R 1) (FR 1).2 i)
      have := hm.hnf
      omega
    refine (hspec.mono_budget ?_).map fun w hw => ?_
    · unfold highCostE hiCost
      have := highScaleW_le hk
      have : Lr.length + Rr.length ≤ 12 + 4 * k := by omega
      nlinarith
    obtain ⟨hhost, hμw, hval, hgw⟩ := hw
    refine ⟨fun hn => absurd h.choose_spec (hn _), fun w' hw' => ?_⟩
    obtain rfl := Option.some.inj hw'
    refine ⟨hhost, hμw, hval, ?_⟩
    have hPc : 6 * ((Lr.length + Rr.length + 1 : ℕ) : ℝ) + 4 ≤ 6 * (13 + 4 * (k : ℝ)) + 4 := by
      have : Lr.length + Rr.length + 1 ≤ 13 + 4 * k := by omega
      have : ((Lr.length + Rr.length + 1 : ℕ) : ℝ) ≤ 13 + 4 * (k : ℝ) := by exact_mod_cast this
      linarith
    exact hgw _ hPc
  · push Not at h
    exact .pure ⟨fun _ => rfl, fun w hw => by cases hw⟩

end HiSpec
/-! ## Part 12: The calibrated exits

At the calibrated outcome the row shortfalls of both layouts are at most `200 t c_i`, which is
far below the division tolerance. Every exit pays from the reserve `C_0` alone, in the stock's
order, and measures a failed reading on the saved account of its layout. -/

section ExitFacts

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma filter_isHeld_owned (L : List (CakeSlot × Fin k)) :
    (L.map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))).filter Lay.isHeld = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  simp [Lay.isHeld]

lemma filter_isHeld_sh (g : Fin k → CakeSlot) (o : Fin k → Fin k) :
    (shLay g o).filter Lay.isHeld = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  unfold shLay at hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  simp [Lay.isHeld]

/-- The held slots of a source description: the reserve, unless the stock is equal. -/
lemma srcL_heldSlots (D : LD2 k) (a : Fin 2) (hne : D.S.kind ≠ .equal) :
    (D.srcL a).heldSlots = [D.S.C0] := by
  unfold LD2.srcL LD2.heldC Lay.heldSlots
  rw [ite_eq_right hne]
  have h1 : ([(D.S.C0, (Sum.inr 0 : Fin k ⊕ ℝ))] : Lay k).filter Lay.isHeld =
      [(D.S.C0, Sum.inr 0)] := by
    simp [Lay.isHeld]
  have h2 : (D.tailB a).filter Lay.isHeld = [] := by
    unfold LD2.tailB; simp [Lay.isHeld]
  simp only [List.filter_append, EncTwoLayouts.ownedLay, filter_isHeld_owned, LD2.homeB,
    filter_isHeld_sh, h1, h2]
  simp

/-- **Each layout and the held reserve partition the working slot.** -/
lemma LD2.cover_C0 {D : LD2 k} (h : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V)
    (hW : D.W = inp.W_slot) (hne : D.S.kind ≠ .equal) (a : Fin 2) :
    SlotCover inp.W_slot ((D.srcL a).grantsOf) [D.S.C0] := by
  have hph := D.srcL_phys h a
  rw [hW] at hph
  have := Lay.slotCover hph
  rwa [srcL_heldSlots D a hne] at this

/-- What the calibrated exits need of the layouts. -/
structure ExitCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (D : LD2 k) (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k) (c : Fin k → ℝ) :
    Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V D.P D.S
  cut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
  W_eq : D.W = inp.W_slot
  ne : D.S.kind ≠ .equal
  c_eq : ∀ i, c i = inp.mval V i D.S.C0.toSet
  tables : ∀ a i t, (i, t) ∈ inp.G.edges → A a i t = inp.score V (D.srcL a).grantsOf i t
  matching : ∀ a, inp.G.IsPerfectMatching (M a)

lemma ExitCtx.c_nonneg {D : LD2 k} {A} {M} {c : Fin k → ℝ} (h : ExitCtx V inp sv D A M c) (i : Fin k) :
    0 ≤ c i := by rw [h.c_eq]; exact (V _).val_nonneg _

lemma ExitCtx.rowShortfall_score {D : LD2 k} {A} {M} {c : Fin k → ℝ} (h : ExitCtx V inp sv D A M c)
    (a : Fin 2) (i : Fin k) :
    inp.G.rowShortfall (inp.score V (D.srcL a).grantsOf) (M a) i = inp.G.rowShortfall (A a) (M a) i :=
  OracleLastOpenPay.rowShortfall_congr_open (h.matching a i) fun t ht => (h.tables a i t ht).symm

/-- **The saved account of a calibrated exit is valid.** -/
theorem savedAcct2_valid (hinp : inp.Valid j₀ V) {D : LD2 k} {A} {M} {c : Fin k → ℝ}
    (h : ExitCtx V inp sv D A M c) (a : Fin 2)
    (hD : ∀ i, inp.G.rowShortfall (A a) (M a) i ≤ a_tol TK.A_trial k inp.j / k * c i) :
    (savedAcct2 inp D a (M a)).Valid V inp := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, h.matching a, ?_, ?_⟩
  · have hc := LD2.cover_C0 h.cut h.W_eq h.ne a
    simpa [savedAcct2, tailEntry] using hc
  · intro e he l
    simp only [savedAcct2, List.mem_singleton] at he
    subst he; simp [tailEntry]
  · intro e he
    simp only [savedAcct2, List.mem_singleton] at he
    subst he; rw [tailEntry_residual]; exact floor_le_one hk
  · intro e he
    simp only [savedAcct2, List.mem_singleton] at he
    subst he; simp [tailEntry]
  · unfold savedAcct2; rw [refundTitles_tail]; simp
  · intro a b hab hnot
    exact absurd hab hnot
  · intro i
    have hev : (savedAcct2 inp D a (M a)).effVal V inp i = c i := by
      simp only [savedAcct2, EnclosedAccount.effVal, effVal_tail]
      rw [h.c_eq]; rfl
    rw [hev]
    have hes : (savedAcct2 inp D a (M a)).effScore V inp = inp.score V (D.srcL a).grantsOf := by
      funext a l
      simp only [savedAcct2, EnclosedAccount.effScore, refundVal_tail, add_zero]
    show inp.G.rowShortfall ((savedAcct2 inp D a (M a)).effScore V inp) (M a) i ≤ _
    rw [hes, h.rowShortfall_score a i]
    exact hD i

/-- **A payment from `C_0` of a layout with the same cuts is valid.** -/
theorem payLay2_valid (hinp : inp.Valid j₀ V) {D D' : LD2 k} {A} {M} {c : Fin k → ℝ}
    (h : ExitCtx V inp sv D A M c)
    (h' : D'.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V) (hW' : D'.W = inp.W_slot)
    (hS' : D'.S.C0 = D.S.C0) (hne' : D'.S.kind ≠ .equal) (hc : ∀ i, 0 < c i) (a : Fin 2)
    (hD : ∀ i, inp.G.rowShortfall (A a) (M a) i ≤ a_tol TK.A_trial k inp.j / k * c i) (hk : 0 < k) :
    (payLay2 inp hk D D' a (M a) c).Valid V inp := by
  have hk1 : 1 ≤ k := hk
  have hC0 : ∀ i, inp.mval V i (TK.slotListSet [D.S.C0]) = c i := by
    intro i; rw [TK.slotListSet_singleton, h.c_eq]
  refine ⟨savedAcct2_valid hinp h a hD, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [payLay2, savedAcct2, EnclosedAccount.effVal, effVal_tail]
    have := hc i
    rw [h.c_eq] at this
    exact this
  · simp [payLay2, savedAcct2, TK.wslotSet, tailEntry]
  · show SlotCover inp.W_slot ((D'.srcL a).grantsOf) [D.S.C0]
    rw [← hS']
    exact LD2.cover_C0 h' hW' hne' a
  · intro i; exact (hC0 i).symm
  · show c inp.r_ref = inp.mval V inp.r_ref D.S.C0.toSet
    exact h.c_eq _
  · show ypow k 40 * c inp.r_ref ≤ c inp.r_ref
    have := ypow_le_one hk1 40
    have := hc inp.r_ref
    nlinarith

/-- Paying in the stock's order keeps the certificate. -/
lemma lcert_stock {bk : Fin k → ℝ} {pl : LPlan k} (h : LCert inp bk pl) :
    LCert inp bk { pl with titleEquiv := (stockOrder k).symm } :=
  OracleDenseFinePrelim.lcert_order h _

/-- **A forcing loss from a marked gap**: if every row of the table falls short of the matching
`M₀` by at most `t`, an entry `t` below its row's matched entry by `g` has forcing loss
`g - k t`. -/
lemma forcingLoss_of_gap {G : BipOpenGraph (Fin k) (Fin k)} (hM : G.perfectMatchings.Nonempty)
    {T : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} (hM₀ : G.IsPerfectMatching M₀) {t g : ℝ}
    (ht : 0 ≤ t) (hshort : ∀ a, G.rowShortfall T M₀ a ≤ t) {i l : Fin k}
    (hgap : g ≤ T i (M₀ i) - T i l) :
    G.HasForcingLossAtLeast hM T (g - k * t) i l := by
  intro M hM'
  obtain ⟨hMm, hMi⟩ := BipOpenGraph.mem_matchingsThrough.mp hM'
  have hMp := BipOpenGraph.mem_perfectMatchings.mp hMm
  have hle : ∀ a, T a (M a) ≤ T a (M₀ a) + t := by
    intro a
    have := G.sub_le_rowShortfall T M₀ (hMp a)
    linarith [hshort a]
  have hsum : BipOpenGraph.matchingScore T M ≤
      BipOpenGraph.matchingScore T M₀ + (k - 1) * t - g := by
    unfold BipOpenGraph.matchingScore
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : ∑ a ∈ Finset.univ.erase i, T a (M a) ≤ ∑ a ∈ Finset.univ.erase i, (T a (M₀ a) + t) :=
      Finset.sum_le_sum fun a _ => hle a
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hk1 : (1 : ℝ) ≤ k := by
      have : 0 < k := Fin.pos i
      exact_mod_cast this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := Fin.pos i
      push_cast [Nat.cast_sub this]; ring
    rw [hcast] at h1
    rw [hMi]
    linarith
  have hmax := G.matchingScore_le_maxMatchingScore hM T (BipOpenGraph.mem_perfectMatchings.mpr hM₀)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end ExitFacts

section ExitSpecs

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The calibrated shortfall fits the division tolerance in either mode. -/
lemma calib_tol (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {m : EncAuditMode} {x c : ℝ} (hc : 0 ≤ c) (hx : x ≤ C_cal2 * m.t_trig k * c) :
    x ≤ a_tol TK.A_trial k inp.j / k * c := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have h2 := ccal2_comp_le hk
  have h3 := a_tol_last hinp hj
  have ht : m.t_trig k ≤ ypow k 415 := by
    cases m
    · exact le_rfl
    · exact ypow_anti hk (by unfold EncAuditMode.kExp; norm_num)
  have h4 : C_cal2 * m.t_trig k ≤ C_cal2 * ypow k 415 :=
    mul_le_mul_of_nonneg_left ht (by unfold C_cal2; norm_num)
  have : C_cal2 * m.t_trig k * c ≤ a_tol TK.A_trial k inp.j / k * c :=
    mul_le_mul_of_nonneg_right ((h4.trans h2).trans h3) hc
  linarith

/-- The cost of a payment from `C_0` fits a quarter of the level budget. -/
lemma payCost_fits {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) {L : PayLayout k} (hL : L.others = []) {q : ℕ}
    (hq : q ≤ payCost inp L) : (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  have hcost : (payCost inp L : ℝ) ≤ 609 * AH K := by
    unfold payCost
    rw [hL]
    simp only [List.length_nil, zero_add, mul_one]
    push_cast
    have h1 := k_le_AH hinp
    have h2 := act_le_AH hinp hj
    have h3 := one_le_AH hinp
    linarith
  have hqR : (q : ℝ) ≤ payCost inp L := by exact_mod_cast hq
  exact fits_budget hinp hj hCw0 (by norm_num) (hqR.trans hcost)
    (by unfold C_w_enc_lay at hCw; linarith)

/-- **The fine calibrated exit returns a verified outcome** within a quarter of the budget. -/
theorem fineExit2_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) {D : LD2 k} {A} {M} {c : Fin k → ℝ}
    (h : ExitCtx V inp sv D A M c) (hc : ∀ i, 0 < c i) {Dset1 : Finset (Fin k × Fin k)}
    (hDG : Dset1 ⊆ inp.G.edges) (hDne : Dset1.Nonempty)
    (hgap : ∀ i l, (i, l) ∈ Dset1 → markThr k * c i ≤ A 1 i (M 1 i) - A 1 i l)
    (hshort : ∀ i, inp.G.rowShortfall (A 1) (M 1) i ≤ C_cal2 * ypow k 1328 * c i)
    (hprog : Progress inp ⟨inp.G.edges \ Dset1⟩) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (fineExit2 inp D (A 1) (M 1) c Dset1) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  set t : ℝ := C_cal2 * ypow k 1328 with ht
  have ht0 : 0 ≤ t := by unfold C_cal2 at ht; have := ypow_pos hk 1328; rw [ht]; positivity
  -- the table in reserve units
  set T : Fin k → Fin k → ℝ := fun a l => A 1 a l / c a with hT
  have hshortT : ∀ a, inp.G.rowShortfall T (M 1) a ≤ t := by
    intro a
    rw [hT, rowShortfall_div _ _ hc, div_le_iff₀ (hc a)]
    exact hshort a
  have hmt : markThr k = ypow k 504 / (128 * (k : ℝ) ^ 2) := rfl
  -- numerics: `k t ≤ markThr / 2` and `k N^{-2000} ≤ markThr / 2`
  have hnum1 : (k : ℝ) * t ≤ markThr k / 2 := by
    rw [hmt, ht]
    unfold C_cal2
    have e : (k : ℝ) ^ 3 * ypow k 1328 = (1 / 1000) ^ 3 * ypow k 1325 := kpow_ypow hk (by norm_num)
    have e2 : ypow k 1325 ≤ ypow k 505 := ypow_anti hk (by norm_num)
    have e3 : ypow k 505 ≤ ypow k 504 / 1000 := ypow_succ_le hk 504
    rw [div_div, le_div_iff₀ (by positivity)]
    have e4 : (k : ℝ) * (200 * ypow k 1328) * (128 * (k : ℝ) ^ 2 * 2) =
        51200 * ((k : ℝ) ^ 3 * ypow k 1328) := by ring
    rw [e4, e]
    have h0 := (ypow_pos hk 1325).le
    nlinarith
  have hnum2 : (k : ℝ) * ypow k 2000 ≤ markThr k / 2 := by
    rw [hmt]
    have e : (k : ℝ) ^ 3 * ypow k 2000 = (1 / 1000) ^ 3 * ypow k 1997 := kpow_ypow hk (by norm_num)
    have e2 : ypow k 1997 ≤ ypow k 505 := ypow_anti hk (by norm_num)
    have e3 : ypow k 505 ≤ ypow k 504 / 1000 := ypow_succ_le hk 504
    rw [div_div, le_div_iff₀ (by positivity)]
    have h0 := (ypow_pos hk 1997).le
    nlinarith
  have hnum3 : 8 * (k : ℝ) ^ 2 * t ≤ 1 := by
    rw [ht]; unfold C_cal2
    have e : (k : ℝ) ^ 2 * ypow k 1328 = (1 / 1000) ^ 2 * ypow k 1326 := kpow_ypow hk (by norm_num)
    have h1 := ypow_le_one hk 1326
    have h0 := (ypow_pos hk 1326).le
    nlinarith
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hloss : ∀ i l, (i, l) ∈ Dset1 → inp.G.HasForcingLossAtLeast hMne T (markThr k / 2) i l := by
    intro i l hil
    have hg : markThr k ≤ T i (M 1 i) - T i l := by
      rw [hT]
      simp only
      rw [← sub_div, le_div_iff₀ (hc i)]
      exact hgap i l hil
    have := forcingLoss_of_gap hMne (h.matching 1) ht0 hshortT hg
    exact BipOpenGraph.hasForcingLossAtLeast_mono (by linarith) this
  obtain ⟨pl, hcert, hsc, hG'⟩ := lplan_exists hinp (sc := A 1) (bk := c) hDG hDne
    (η := markThr k / 2) hnum2 hloss (h.matching 1) ht0 hnum3 hshortT hprog
  have hcond : 0 < k ∧ ∃ pl : LPlan k, LCert inp c pl ∧ pl.sc = A 1 ∧
      pl.G' = ⟨inp.G.edges \ Dset1⟩ := ⟨hk, pl, hcert, hsc, hG'⟩
  unfold fineExit2
  rw [dite_eq_left hcond]
  obtain ⟨hcert', hsc', -⟩ := hcond.2.choose_spec
  have hD : ∀ i, inp.G.rowShortfall (A 1) (M 1) i ≤ a_tol TK.A_trial k inp.j / k * c i := by
    intro i
    exact calib_tol hinp hj (m := .fineMode) (hc i).le (hshort i)
  have hL := payLay2_valid hinp h h.cut h.W_eq rfl h.ne hc 1 hD hcond.1
  have hscOK : ScOK V inp (payLay2 inp hcond.1 D D 1 (M 1) c)
      { hcond.2.choose with titleEquiv := (stockOrder k).symm } := by
    intro a b hab
    show hcond.2.choose.sc a b = _
    rw [hsc', h.tables 1 a b hab]
    rfl
  have hspec := payLast_spec C_w hCw0 hinp hj hL hscOK (lcert_stock hcert')
  exact (SpecDep.of_spec hspec).mono fun out q ⟨hsem, hq⟩ =>
    ⟨payCost_fits hCw hinp hj rfl hq, hsem⟩

/-- **The null-reserve calibrated exit returns a verified outcome** (no queries). -/
theorem nullExit2_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) {D : LD2 k} {A} {M} {c : Fin k → ℝ}
    (h : ExitCtx V inp sv D A M c) (hnull : ∃ i, c i = 0)
    (hCw0 : 0 ≤ C_w) {m : EncAuditMode}
    (hcal : ∀ i, inp.G.rowShortfall (A 0) (M 0) i ≤ C_cal2 * m.t_trig k * c i) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp) (nullExit2 inp D (M 0) c) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨i₀, hi₀⟩ := hnull
  have hD : ∀ i, inp.G.rowShortfall (A 0) (M 0) i ≤ a_tol TK.A_trial k inp.j / k * c i :=
    fun i => calib_tol hinp hj (h.c_nonneg i) (hcal i)
  have hbud : (0 : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j :=
    mul_nonneg (by norm_num) (levelWorkBudget_nonneg hCw0 K inp.j)
  have hcov := LD2.cover_C0 h.cut h.W_eq h.ne 0
  unfold nullExit2
  split_ifs with hall
  · refine .pure ⟨by simpa using hbud, ?_, h.matching 0, ?_⟩
    · exact SlotCover.merge hcov inp.depot
    · intro a b hab
      have hzero : ∀ t, inp.score V (fun t => (D.srcL 0).grantsOf t ++
          if t = inp.depot then [D.S.C0] else []) a t = inp.score V (D.srcL 0).grantsOf a t := by
        intro t
        have hdj : Disjoint (TK.slotListSet ((D.srcL 0).grantsOf t))
            (TK.slotListSet (if t = inp.depot then [D.S.C0] else [])) := by
          split_ifs
          · exact hcov.grants_rest_disj t
          · simp [TK.slotListSet]
        unfold EnclosedLevelInput.score
        rw [mval_append a hdj]
        have hC0 : inp.mval V a (TK.slotListSet (if t = inp.depot then [D.S.C0] else [])) = 0 := by
          split_ifs
          · rw [TK.slotListSet_singleton, ← h.c_eq]; exact hall a
          · simp [TK.slotListSet, EnclosedLevelInput.mval]
        rw [hC0, add_zero]
      rw [hzero, hzero]
      have h1 : inp.G.rowShortfall (A 0) (M 0) a ≤ 0 := by
        have := hD a; rw [hall a, mul_zero] at this; exact this
      have h2 := inp.G.sub_le_rowShortfall (inp.score V (D.srcL 0).grantsOf) (M 0) hab
      rw [h.rowShortfall_score 0 a] at h2
      linarith
  · refine .pure ⟨by simpa using hbud, savedAcct2_valid hinp h 0 hD, ?_, ?_⟩
    · refine ⟨i₀, ?_⟩
      simp only [savedAcct2, EnclosedAccount.effVal, effVal_tail]
      have := h.c_eq i₀
      rw [hi₀] at this
      exact this.symm
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨i, ?_⟩
      simp only [savedAcct2, EnclosedAccount.effVal, effVal_tail]
      have := lt_of_le_of_ne (h.c_nonneg i) (Ne.symm hi)
      rw [h.c_eq] at this
      exact this

end ExitSpecs
/-! ### The comparable calibrated exit -/

section CompExit2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- **The score of a layout**: base and fixed pieces, the arms at the title, and the grant of the
working slot. -/
lemma score_srcL {D : LD2 k} (hcut : D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot sv) V)
    (hW : D.W = inp.W_slot) {fg : Fin k → Fin D.S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp D.S fg) (a : Fin 2) (i b : Fin k) :
    inp.score V (D.srcL a).grantsOf i b = inp.A_mod i b + listVal (V (inp.reader i)) (D.fixG a b) +
      armsVal D fg i b + (V (inp.reader i)).val (D.wg a b).toSet := by
  have hph := D.srcL_phys hcut a
  rw [hW] at hph
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [mval_grantsOf hph, listVal_perm' (D.srcL_grantsOf a b), OracleDenseAuditG3.listVal_append,
    OracleDenseAuditG3.listVal_append, armsVal_eq hfg]
  simp [listVal]
  ring

/-- The fixed holdings and working-slot grants do not depend on the orientation. -/
lemma fixG_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot)
    (e e' : Fin S.numForeground → Bool) :
    (layE inp S front base sg wg e).fixG = (layE inp S front base sg wg e').fixG := rfl

/-- **Reorienting the comparable pairs** changes the table by the arms, which every class reads. -/
lemma c_mul_physPair2 {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot)
    (A0 : Fin k → Fin k → ℝ) (fg : Fin k → Fin S.numForeground → ℝ × ℝ) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (e : Fin S.numForeground → Bool) (a b : Fin k) :
    c a * physPairTable (baseC2 (layE inp S front base sg wg (fun _ => false)) A0 fg c) (PC2 fg c)
        (QC2 fg c) front (fun _ => inp.depot) e a b =
      A0 a b - armsVal (layE inp S front base sg wg (fun _ => false)) fg a b +
        armsVal (layE inp S front base sg wg e) fg a b := by
  have hca := (hc a).ne'
  unfold physPairTable baseC2 PC2 QC2 armsVal
  simp only [layE]
  rw [mul_add, mul_div_cancel₀ _ hca, Finset.mul_sum]
  have e1 : ∀ s, c a * ((if b = front s then (if e s then (fg a s).1 / c a else (fg a s).2 / c a)
      else 0) + (if b = inp.depot then (if e s then (fg a s).2 / c a else (fg a s).1 / c a) else 0)) =
      (if (if e s then front s else inp.depot) = b then (fg a s).1 else 0) +
        (if (if e s then inp.depot else front s) = b then (fg a s).2 else 0) := by
    intro s
    simp only [@eq_comm _ b]
    cases e s
    · simp only [Bool.false_eq_true, ite_false]
      split_ifs <;> field_simp <;> ring
    · simp only [ite_true]
      split_ifs <;> field_simp <;> ring
  rw [Finset.sum_congr rfl fun s _ => e1 s]
  simp only [Bool.false_eq_true, ite_false]
  congr 1

end CompExit2

section CompExit2Spec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- **A certified plan exists at the comparable calibrated exit.** -/
theorem compPlan2_exists (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hPq : P.q = OracleLastStep1.lastQ k)
    (hPη : P.η = OracleLastStep1.lastEta k) (hPm : P.m = OracleEncBotFull.mH K) (hPk : P.k = k)
    (hcase : layCase S = .comparable) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp S fg) (hfgc : ∀ a b, inp.cls a = inp.cls b → fg a = fg b)
    (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot) {A0 : Fin k → Fin k → ℝ}
    {M0 : Fin k ≃ Fin k} (hM0 : inp.G.IsPerfectMatching M0)
    (hcal : ∀ i, inp.G.rowShortfall A0 M0 i ≤ C_cal2 * ypow k 415 * (S.bVal i * sv i)) :
    ∃ e pl, CompPlan2 inp (layE inp S (frontOf inp hk sv S fg) base sg wg (fun _ => false)) A0 fg
      (fun i => S.bVal i * sv i) (frontOf inp hk sv S fg) e pl := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hkind, hb⟩ := kind_of_layCase_comparable hcase
  set c : Fin k → ℝ := fun i => S.bVal i * sv i with hcdef
  have hc : ∀ i, 0 < c i := fun i => mul_pos (hb i) (hpos i)
  have hne : S.kind ≠ .equal := by rw [hkind]; simp
  have hnfm : S.numForeground = P.m := (hS.hNonemptyCutoff hne).2.2.1
  have hnf : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ S.numForeground := by
    rw [hnfm, hPm]; exact le_rfl
  have hnfk : S.numForeground ≤ k := by
    rw [hnfm]; have := P.hmk; rw [hPk] at this; exact this
  have hcomp := hS.hComparable hkind
  have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
      inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal hpos i X
  have hpair : ∀ s i, PC2 fg c s i - QC2 fg c s i =
      ((OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i (S.fgLeft s).toSet -
        (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i (S.fgRight s).toSet) / S.bVal i := by
    intro s i
    unfold PC2 QC2
    rw [hfg i s, hnv, hnv]
    simp only [EnclosedLevelInput.mval, hcdef]
    have := hpos i
    have := hb i
    field_simp
  -- the reference buyer reads both arms at `F`
  have href : ∀ s, PC2 fg c s inp.r_ref - QC2 fg c s inp.r_ref = 0 := by
    intro s
    rw [hpair]
    have h1 := (hS.hFgRef s).1
    have h2 := (hS.hFgRef s).2
    rw [hPr] at h1 h2
    rw [h1, h2, sub_self, zero_div]
  have hrange : ∀ s, ∃ i₁ i₂ : Fin k,
      P.η ≤ (PC2 fg c s i₂ - QC2 fg c s i₂) - (PC2 fg c s i₁ - QC2 fg c s i₁) := by
    intro s
    have hw := (hcomp.2 s).2.1
    set w := S.fgWitness s
    have hzw : P.η ≤ |PC2 fg c s w - QC2 fg c s w| := by
      rw [hpair, abs_div, abs_of_pos (hb w), le_div_iff₀ (hb w)]
      exact hw
    rcases le_or_gt 0 (PC2 fg c s w - QC2 fg c s w) with hp | hn
    · refine ⟨inp.r_ref, w, ?_⟩
      rw [href s, sub_zero]; rwa [abs_of_nonneg hp] at hzw
    · refine ⟨w, inp.r_ref, ?_⟩
      rw [href s, zero_sub]; rwa [abs_of_neg hn] at hzw
  have hzq : ∀ s i, |PC2 fg c s i - QC2 fg c s i| ≤ 2 * P.q := by
    intro s i
    rw [hpair, abs_div, abs_of_pos (hb i), div_le_iff₀ (hb i)]
    obtain ⟨h1, h2⟩ := (hcomp.2 s).1 i
    calc _ ≤ |(OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i
              (S.fgLeft s).toSet - S.wMedian i| +
            |S.wMedian i - (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i
              (S.fgRight s).toSet| := abs_sub_le _ _ _
      _ ≤ P.q * S.bVal i + P.q * S.bVal i := by
          rw [abs_sub_comm (S.wMedian i)]; exact add_le_add h1 h2
      _ = 2 * P.q * S.bVal i := by ring
  have hcm : ∀ a, c a = inp.mval V a S.C0.toSet := by
    intro a
    simp only [hcdef]
    rw [hS.hbVal a, hnv, div_mul_cancel₀ _ (hpos a).ne']
  have hcls : ∀ a b, inp.cls a = inp.cls b → ∀ s,
      PC2 fg c s a - QC2 fg c s a = PC2 fg c s b - QC2 fg c s b := by
    intro a b hab s
    have hc' : c a = c b := by
      rw [hcm, hcm, OracleEncBotFull.mval_eq_of_cls_eq hab]
    unfold PC2 QC2
    rw [hfgc a b hab, hc']
  -- the fixed orientation is the recorded table in reserve units
  have hphys0 : ∀ i l, physPairTable (baseC2 (layE inp S (frontOf inp hk sv S fg) base sg wg
      (fun _ => false)) A0 fg c) (PC2 fg c) (QC2 fg c) (frontOf inp hk sv S fg)
      (fun _ => inp.depot) (fun _ => false) i l = A0 i l / c i := by
    intro i l
    have e1 := c_mul_physPair2 (inp := inp) S (frontOf inp hk sv S fg) base sg wg A0 fg hc
      (fun _ => false) i l
    rw [sub_add_cancel] at e1
    rw [eq_div_iff (hc i).ne', mul_comm]
    exact e1
  have hshort : ∀ i, inp.G.rowShortfall (physPairTable (baseC2 (layE inp S
      (frontOf inp hk sv S fg) base sg wg (fun _ => false)) A0 fg c) (PC2 fg c) (QC2 fg c)
      (compFront inp.G (fun s i => PC2 fg c s i - QC2 fg c s i) P.η) (fun _ => inp.depot)
      (fun _ => false)) M0 i ≤ C_cal2 * ypow k 415 := by
    intro i
    have hfr : compFront inp.G (fun s i => PC2 fg c s i - QC2 fg c s i) P.η =
        frontOf inp hk sv S fg := rfl
    rw [hfr]
    have : physPairTable (baseC2 (layE inp S (frontOf inp hk sv S fg) base sg wg (fun _ => false))
        A0 fg c) (PC2 fg c) (QC2 fg c) (frontOf inp hk sv S fg) (fun _ => inp.depot)
        (fun _ => false) = fun a l => A0 a l / c a := by
      funext a l; exact hphys0 a l
    rw [this, rowShortfall_div _ _ hc, div_le_iff₀ (hc i)]
    exact hcal i
  have hnum := comp_num2 hk hnfk
  rw [← lastQ_eq, ← lastEta_eq, ← hPq, ← hPη] at hnum
  have hfloor := comp_floor (k := k) hk
  rw [← lastEta_eq, ← hPη] at hfloor
  have hη : 0 < P.η := P.hη_pos
  obtain ⟨e, pl, hsc, hcert⟩ := comp_cert hinp hj hj₀ hpub hnf c hc
    (baseC2 (layE inp S (frontOf inp hk sv S fg) base sg wg (fun _ => false)) A0 fg c)
    (PC2 fg c) (QC2 fg c) hcls hη hrange hzq hM0 hshort hnum hfloor
  exact ⟨e, pl, fun a l => by rw [hsc a l]; rfl, hcert⟩

/-- The cuts of a layout do not depend on the orientation. -/
lemma cutOK_layE {P : StockParams (Fin k) (Fin k)} {B : EntranceBank n (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot)
    {e : Fin S.numForeground → Bool} (h : (layE inp S front base sg wg e).CutOK B V)
    (e' : Fin S.numForeground → Bool) : (layE inp S front base sg wg e').CutOK B V :=
  ⟨h.stock, h.W_eq, h.lo_pw, h.lo_set, h.base, h.sg, h.wg⟩

/-- **The payment of a certified comparable plan** is verified, within a quarter of the
budget. -/
theorem payComp_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hk : 0 < k)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} {front : Fin S.numForeground → Fin k}
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg)
    (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot) {A : Fin 2 → Fin k → Fin k → ℝ}
    {M : Fin 2 → Fin k ≃ Fin k} {c : Fin k → ℝ}
    (h : ExitCtx V inp sv (layE inp S front base sg wg (fun _ => false)) A M c) (hc : ∀ i, 0 < c i)
    (hD : ∀ i, inp.G.rowShortfall (A 0) (M 0) i ≤ a_tol TK.A_trial k inp.j / k * c i)
    (e : Fin S.numForeground → Bool) (pl : LPlan k)
    (hpl : CompPlan2 inp (layE inp S front base sg wg (fun _ => false)) (A 0) fg c front e pl) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp)
      (payStock inp (payLay2 inp hk (layE inp S front base sg wg (fun _ => false))
        (layE inp S front base sg wg e) 0 (M 0) c) pl) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay; norm_num) hCw
  have hcutE : (layE inp S front base sg wg e).CutOK
      (OracleEncBotStep1.stockBank inp inp.W_slot sv) V := cutOK_layE S _ base sg wg h.cut e
  have hL := payLay2_valid hinp h (D' := layE inp S front base sg wg e) hcutE rfl rfl h.ne hc 0 hD hk
  have hscOK : ScOK V inp (payLay2 inp hk (layE inp S front base sg wg (fun _ => false))
      (layE inp S front base sg wg e) 0 (M 0) c) { pl with titleEquiv := (stockOrder k).symm } := by
    intro a b hab
    have h1 := hpl.1 a b
    have h2 := c_mul_physPair2 (inp := inp) S front base sg wg (A 0) fg hc e a b
    have h3 := h.tables 0 a b hab
    have h4 := score_srcL h.cut h.W_eq hfg 0 a b
    have h5 := score_srcL hcutE rfl hfg 0 a b
    show pl.sc a b = inp.score V ((layE inp S front base sg wg e).srcL 0).grantsOf a b
    have hfx : (layE inp S front base sg wg e).fixG = (layE inp S front base sg wg (fun _ => false)).fixG :=
      rfl
    have hw1 : (layE inp S front base sg wg e).wg = wg := rfl
    have hw0 : (layE inp S front base sg wg (fun _ => false)).wg = wg := rfl
    rw [hfx, hw1] at h5
    rw [hw0] at h4
    have h6 := h1.trans h2
    rw [h5, h6, h3, h4]
    ring
  have hspec := payLast_spec C_w hCw0 hinp hj hL hscOK (lcert_stock hpl.2)
  exact (SpecDep.of_spec hspec).mono fun out q ⟨hsem, hq⟩ =>
    ⟨payCost_fits hCw hinp hj rfl hq, hsem⟩

/-- **The comparable calibrated exit returns a verified outcome** within a quarter of the
budget. -/
theorem compExit2_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hPq : P.q = OracleLastStep1.lastQ k)
    (hPη : P.η = OracleLastStep1.lastEta k) (hPm : P.m = OracleEncBotFull.mH K) (hPk : P.k = k)
    (hcase : layCase S = .comparable) {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : FgExact V inp S fg) (hfgc : ∀ a b, inp.cls a = inp.cls b → fg a = fg b)
    (base : Fin k → CakeSlot) (sg wg : Fin 2 → Fin k → CakeSlot) {A : Fin 2 → Fin k → Fin k → ℝ}
    {M : Fin 2 → Fin k ≃ Fin k}
    (h : ExitCtx V inp sv (layE inp S (frontOf inp hk sv S fg) base sg wg (fun _ => false)) A M
      (fun i => S.bVal i * sv i))
    (hcal : ∀ i, inp.G.rowShortfall (A 0) (M 0) i ≤ C_cal2 * ypow k 415 * (S.bVal i * sv i)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 4 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp)
      (compExit2 inp (layE inp S (frontOf inp hk sv S fg) base sg wg (fun _ => false)) (A 0) (M 0)
        fg (fun i => S.bVal i * sv i) (frontOf inp hk sv S fg)) := by
  classical
  obtain ⟨hkind, hb⟩ := kind_of_layCase_comparable hcase
  have hc : ∀ i, 0 < S.bVal i * sv i := fun i => mul_pos (hb i) (hpos i)
  have hex := compPlan2_exists hinp hj hj₀ hpub hk hpos hS hPr hPq hPη hPm hPk hcase hfg hfgc
    base sg wg (h.matching 0) hcal
  have hcond : 0 < k ∧ ∃ e pl, CompPlan2 inp (layE inp S (frontOf inp hk sv S fg) base sg wg
      (fun _ => false)) (A 0) fg (fun i => S.bVal i * sv i) (frontOf inp hk sv S fg) e pl :=
    ⟨hk, hex⟩
  have hD : ∀ i, inp.G.rowShortfall (A 0) (M 0) i ≤ a_tol TK.A_trial k inp.j / k *
      (S.bVal i * sv i) := fun i => calib_tol hinp hj (m := .compOrFixed) (hc i).le (hcal i)
  unfold compExit2
  rw [dite_eq_left hcond]
  exact payComp_spec hCw hinp hj hcond.1 hfg base sg wg h hc hD _ _
    hcond.2.choose_spec.choose_spec

end CompExit2Spec
/-! ## Part 13: The descriptions of the hand-off are the layouts -/

section Views2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

lemma cHeld_eq_heldC2 (L : EncTwoLayouts n K k) (D : LD2 k)
    (hC : L.C_opt = if D.S.kind = .equal then none else some D.S.C0) :
    L.cHeld 0 = D.heldC := by
  unfold EncTwoLayouts.cHeld LD2.heldC
  rw [hC]
  by_cases h : D.S.kind = .equal
  · simp [h]
  · simp [h]

/-- The source description of the hand-off is the source layout. -/
lemma srcLay_eq2 (L : EncTwoLayouts n K k) (D : LD2 k)
    (hC : L.C_opt = if D.S.kind = .equal then none else some D.S.C0)
    (hcore : L.srcCore = fun a => D.coreF a ++ grantLay (D.wg a))
    (hbk : L.homeBk = fun t b => D.S.homeBackup (t, b))
    (hT : L.T = fun a => atom D.S (.sp (tI a))) (hanc : L.anchorHost = atom D.S (.sp 6))
    (hd : D.d = inp.depot) (a : Fin 2) :
    L.srcLay inp.depot a = D.srcL a := by
  unfold EncTwoLayouts.srcLay LD2.srcL
  rw [cHeld_eq_heldC2 L D hC, hcore, hT, hanc]
  simp only [EncTwoLayouts.bk2Lay, hbk, LD2.homeB, LD2.tailB, hd]

/-- The destination description of a witness with core `witCoreH` is `witVH`. -/
lemma witLayH_eq (L : EncTwoLayouts n K k) (D : LD2 k)
    (hC : L.C_opt = if D.S.kind = .equal then none else some D.S.C0)
    (hbk : L.homeBk = fun t b => D.S.homeBackup (t, b))
    (hsh : L.shG = fun a s => D.sg a (D.σ s)) (hord : L.ord = fun _ => D.σ)
    (hanc : L.anchorHost = atom D.S (.sp 6)) (hd : D.d = inp.depot)
    (b : Fin 2) (x y : Fin 8) (X Y : CakeSlot) :
    L.witLay inp.depot ⟨b, D.witCoreH b x y, atom D.S (.sp x), X, atom D.S (.sp y), Y⟩ =
      D.witVH b x y X Y := by
  unfold EncTwoLayouts.witLay EncFineDecisionInput.layout₀ LD2.witVH
  rw [hd]
  have hch : (L.passIn inp.depot ⟨b, D.witCoreH b x y, atom D.S (.sp x), X, atom D.S (.sp y), Y⟩
      L.anchorHost inp.depot (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0).cHeld 0 = D.heldC := by
    unfold EncFineDecisionInput.cHeld EncTwoLayouts.passIn LD2.heldC
    simp only
    rw [hC]
    by_cases h : D.S.kind = .equal
    · simp [h]
    · simp [h]
  rw [hch]
  simp only [EncFineDecisionInput.coreLay, EncFineDecisionInput.hostLay, EncTwoLayouts.passIn,
    EncFineDecisionInput.hosts, OracleLastStep2.ExchangeHosts.own₀, EncTwoLayouts.ownedLay,
    splitE, LD2.homeB, shLay, List.append_assoc, hbk, hsh, hord, hanc, id]

/-- The destination description of the default witness is `witV`. -/
lemma witLay0_eq (L : EncTwoLayouts n K k) (D : LD2 k)
    (hC : L.C_opt = if D.S.kind = .equal then none else some D.S.C0)
    (hbk : L.homeBk = fun t b => D.S.homeBackup (t, b))
    (hsh : L.shG = fun a s => D.sg a (D.σ s)) (hord : L.ord = fun _ => D.σ)
    (hanc : L.anchorHost = atom D.S (.sp 6)) (hd : D.d = inp.depot)
    (b : Fin 2) (X Y : CakeSlot) (cal : Option CakeSlot) :
    L.witLay inp.depot ⟨b, D.witCore b cal, D.hX b, X, D.hY b, Y⟩ = D.witV b X Y cal := by
  unfold EncTwoLayouts.witLay EncFineDecisionInput.layout₀ LD2.witV
  rw [hd]
  have hch : (L.passIn inp.depot ⟨b, D.witCore b cal, D.hX b, X, D.hY b, Y⟩
      L.anchorHost inp.depot (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 0 0 0).cHeld 0 = D.heldC := by
    unfold EncFineDecisionInput.cHeld EncTwoLayouts.passIn LD2.heldC
    simp only
    rw [hC]
    by_cases h : D.S.kind = .equal
    · simp [h]
    · simp [h]
  rw [hch]
  simp only [EncFineDecisionInput.coreLay, EncFineDecisionInput.hostLay, EncTwoLayouts.passIn,
    EncFineDecisionInput.hosts, OracleLastStep2.ExchangeHosts.own₀, EncTwoLayouts.ownedLay,
    splitE, LD2.homeB, shLay, List.append_assoc, hbk, hsh, hord, hanc, id]

end Views2
/-! ## Part 14: The excessive-demand test, with the multiplier `Pw` -/

section DemSpec2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The numbers of the demand test: `F κ / (60800 k) ≥ 2 δ` and `F κ / (400 k) ≥ τ_R + δ`. -/
lemma dem_num2 (hk : 1 ≤ k) (m : EncAuditMode) :
    2 * OracleDensePrelim.δt k ≤ OracleDensePrelim.Fm k / (200 * k) / (2 * m.Ktax k) / Pw k ∧
      τR k + OracleDensePrelim.δt k ≤ OracleDensePrelim.Fm k / (200 * k) / (2 * m.Ktax k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hκ := m.κ_pos hk
  have hK : m.Ktax k = (m.κ k)⁻¹ := rfl
  have hκge := m.κ_ge hk
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  have hτ : τR k = ypow k 7000 := by
    unfold τR; rw [yp_def, ypow_def]
  rw [hF, δt_eq_ypow, hτ]
  have e : ypow k 3 / (200 * k) / (2 * m.Ktax k) = ypow k 3 * m.κ k / (400 * k) := by
    rw [hK]; field_simp; ring
  rw [e]
  have h1 : ypow k 3 * ypow k 1245 ≤ ypow k 3 * m.κ k :=
    mul_le_mul_of_nonneg_left hκge (ypow_pos hk 3).le
  have h2 : ypow k 3 * ypow k 1245 = ypow k 1248 := (ypow_add' k (by norm_num)).symm
  rw [h2] at h1
  have hk1 := k_mul_ypow_succ hk 1248 (b := 1249) rfl
  have h3 : ypow k 1250 ≤ ypow k 1249 / 1000 := ypow_succ_le hk 1249
  have h4 : ypow k 7000 ≤ ypow k 1250 := ypow_anti hk (by norm_num)
  have h5 : ypow k 18000 ≤ ypow k 1250 := ypow_anti hk (by norm_num)
  have hpos1249 := (ypow_pos hk 1249).le
  have hpos1250 := (ypow_pos hk 1250).le
  -- `ypow 1248 / (400 k) ≥ 2.5 ypow 1249 ≥ 2500 ypow 1250`
  have hkey : ypow k 1250 * 1000 ≤ ypow k 1248 / (400 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have : (k : ℝ) * ypow k 1249 ≤ ypow k 1248 / 1000 := hk1
    nlinarith
  constructor
  · have hX : ypow k 3 * m.κ k / (400 * k) ≥ 1000 * ypow k 1250 := by
      have : ypow k 1248 / (400 * k) ≤ ypow k 3 * m.κ k / (400 * k) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith
    have hPw : Pw k ≤ 200 * k := by
      unfold Pw; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hPw0 : 0 < Pw k := by unfold Pw; positivity
    have hk18 := k_mul_ypow_succ hk 17999 (b := 18000) rfl
    have h17 : ypow k 17999 ≤ ypow k 1250 := ypow_anti hk (by norm_num)
    have h6 : 2 * ypow k 18000 * Pw k ≤ 1000 * ypow k 1250 := by
      have : 2 * ypow k 18000 * Pw k ≤ 2 * ypow k 18000 * (200 * k) :=
        mul_le_mul_of_nonneg_left hPw (by have := (ypow_pos hk 18000).le; positivity)
      nlinarith
    have h7 : 2 * ypow k 18000 ≤ ypow k 3 * m.κ k / (400 * k) / Pw k := by
      rw [le_div_iff₀ hPw0]; linarith
    exact h7
  · have : ypow k 1248 / (400 * k) ≤ ypow k 3 * m.κ k / (400 * k) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    nlinarith

/-- What the demand test needs about a hand-off. -/
structure DemCtx2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (r : EncDebitReady n K k) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  Fsh_eq : r.L.Fsh = OracleDensePrelim.Fm k
  wit_ref : ∀ i, inp.mval V inp.r_ref (r.L.wit i).X.toSet = inp.mval V inp.r_ref (r.L.wit i).Y.toSet
  wit_sub : ∀ i, (r.L.wit i).X.toSet ⊆ inp.W_slot.toSet ∧ (r.L.wit i).Y.toSet ⊆ inp.W_slot.toSet
  wit_cov : ∀ i, r.L.D_err i ≤ Pw k * |inp.mval V i (r.L.wit i).X.toSet -
    inp.mval V i (r.L.wit i).Y.toSet|
  cal : ∀ Z a, r.L.cal_opt = some (Z, a) → Z.toSet ⊆ inp.W_slot.toSet ∧
    (∀ i, r.L.zVal i = inp.mval V i Z.toSet) ∧ inp.mval V a Z.toSet = r.L.cVal a
  cVal : ∀ i, 0 ≤ r.L.cVal i ∧ r.L.cVal i ≤ τR k * sv i

lemma p_cases2 (L : EncTwoLayouts n K k) (i : Fin k) :
    L.p i = 0 ∨ ∃ Z a, L.calPassed = false ∧ L.cal_opt = some (Z, a) ∧
      L.p i = |L.zVal i - L.cVal i| := by
  unfold EncTwoLayouts.p
  rcases hpass : L.calPassed with _ | _ <;> rcases hopt : L.cal_opt with _ | ⟨Z, a⟩
  · left; rfl
  · right; exact ⟨Z, a, rfl, rfl, rfl⟩
  · left; rfl
  · left; rfl

theorem demStage_spec2 {C_w : ℝ} (hinp : inp.Valid j₀ V) {r : EncDebitReady n K k}
    (hc : DemCtx2 V inp sv r) :
    SpecDep V (fun x q => q ≤ 3 ∧ PostD (fun o => o.Sem C_w V inp)
      (fun _ => (∀ i, 2 * r.L.mode.Ktax k * r.L.D_err i ≤ r.L.Fsh / (200 * k) * sv i) ∧
        ∀ i, 2 * r.L.mode.Ktax k * r.L.p i ≤ r.L.Fsh / (200 * k) * sv i) x)
      (demStage inp sv r) := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKt := r.L.mode.Ktax_pos hk
  obtain ⟨hn1, hn2⟩ := dem_num2 hk r.L.mode
  rw [← hc.Fsh_eq] at hn1 hn2
  have hδ := OracleDensePrelim.δt_pos hk
  unfold demStage
  split_ifs with h h2
  · set i := h.choose
    have hi := h.choose_spec
    set X := (r.L.wit i).X
    set Y := (r.L.wit i).Y
    have hspec := OracleDenseStockPrelim.readKeys_spec V (fun x : Fin k × CakeSlot => inp.reader x.1)
      (fun x => x.2) [(i, X), (i, Y), (inp.r_ref, X)]
    refine (SpecDep.of_spec hspec).map fun vals q ⟨hv, hq⟩ => ⟨by simpa using hq, ?_⟩
    have vX : vals (i, X) = inp.mval V i X.toSet := hv _ (by simp)
    have vY : vals (i, Y) = inp.mval V i Y.toSet := hv _ (by simp)
    have vR : vals (inp.r_ref, X) = inp.mval V inp.r_ref X.toSet := hv _ (by simp)
    have hsi : sv i = inp.mval V i inp.W_slot.toSet := hc.hsv i
    have hsr : sv inp.r_ref = inp.mval V inp.r_ref inp.W_slot.toSet := hc.hsv inp.r_ref
    have hpi := hc.hpos i
    have hpr := hc.hpos inp.r_ref
    rw [vX, vR]
    split_ifs with hX
    · refine ⟨(hc.wit_sub i).1, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hsi, ← hsr]
      exact hX.le
    · refine ⟨(hc.wit_sub i).2, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hsi, ← hsr]
      push Not at hX
      -- the witness gap is large in the row's units
      have hcov := hc.wit_cov i
      have hbig : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i < r.L.D_err i := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have hPw0 : 0 < Pw k := by unfold Pw; positivity
      have hz : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / Pw k <
          |inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i| := by
        rw [← sub_div, abs_div, abs_of_pos hpi, lt_div_iff₀ hpi]
        have : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / Pw k * sv i * Pw k < Pw k *
            |inp.mval V i X.toSet - inp.mval V i Y.toSet| := by
          have e : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / Pw k * sv i * Pw k =
              r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i := by field_simp
          rw [e]; linarith
        have h2 : Pw k * (r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) / Pw k * sv i) <
            Pw k * |inp.mval V i X.toSet - inp.mval V i Y.toSet| := by linarith
        exact lt_of_mul_lt_mul_left h2 hPw0.le
      have href := hc.wit_ref i
      have htri : |inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i| ≤
          |inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref X.toSet / sv inp.r_ref| +
            |inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref| := by
        rw [href]
        have := abs_sub (inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref)
          (inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref)
        have e : inp.mval V i X.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref -
            (inp.mval V i Y.toSet / sv i - inp.mval V inp.r_ref Y.toSet / sv inp.r_ref) =
            inp.mval V i X.toSet / sv i - inp.mval V i Y.toSet / sv i := by ring
        rw [e] at this
        exact this
      linarith
  · set i := h2.choose
    have hi : r.L.Fsh / (200 * k) * sv i < 2 * r.L.mode.Ktax k * r.L.p i := h2.choose_spec
    rcases p_cases2 r.L i with hp | ⟨Z, a, -, hopt, hpe⟩
    · exfalso
      rw [hp, mul_zero] at hi
      have : 0 ≤ r.L.Fsh / (200 * k) * sv i := by
        rw [hc.Fsh_eq]; have := OracleDensePrelim.Fm_pos hk; have := hc.hpos i; positivity
      linarith
    · rw [hopt]
      refine .pure ⟨Nat.zero_le _, ?_⟩
      rw [hpe] at hi
      obtain ⟨hZW, hzv, hZa⟩ := hc.cal Z a hopt
      refine ⟨hZW, ?_⟩
      rw [disc_eq, ← δt_eq_ypow, ← hc.hsv i, ← hc.hsv a, ← hzv i, hZa]
      have hpi := hc.hpos i
      have hpa := hc.hpos a
      obtain ⟨hci0, hci⟩ := hc.cVal i
      obtain ⟨hca0, hca⟩ := hc.cVal a
      have hbig : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) * sv i <
          |r.L.zVal i - r.L.cVal i| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      have h1 : r.L.Fsh / (200 * k) / (2 * r.L.mode.Ktax k) <
          |r.L.zVal i / sv i - r.L.cVal i / sv i| := by
        rw [← sub_div, abs_div, abs_of_pos hpi, lt_div_iff₀ hpi]; exact hbig
      have h2' : r.L.cVal i / sv i ≤ τR k := by rw [div_le_iff₀ hpi]; exact hci
      have h3 : r.L.cVal a / sv a ≤ τR k := by rw [div_le_iff₀ hpa]; exact hca
      have h4 : 0 ≤ r.L.cVal i / sv i := div_nonneg hci0 hpi.le
      have h5 : 0 ≤ r.L.cVal a / sv a := div_nonneg hca0 hpa.le
      have htri : |r.L.zVal i / sv i - r.L.cVal i / sv i| ≤
          |r.L.zVal i / sv i - r.L.cVal a / sv a| + |r.L.cVal a / sv a - r.L.cVal i / sv i| :=
        abs_sub_le _ _ _
      have h6 : |r.L.cVal a / sv a - r.L.cVal i / sv i| ≤ τR k := by
        rw [abs_le]; constructor <;> linarith
      linarith
  · push Not at h h2
    exact .pure ⟨Nat.zero_le _, fun i => h i, fun i => h2 i⟩

end DemSpec2/-! ## Part 15: The hand-off is a valid input of the decision table -/

section ReadyHyp2Sec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The facts the layout stage establishes before packaging.** -/
structure ReadyHyp2 (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg g : Fin 2 → Fin k → CakeSlot) (e : Fin S.numForeground → Bool)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec S.numForeground k) (Dset : Fin 2 → Finset (Fin k × Fin k)) (α : ℝ)
    (pv : Fin k × CakeSlot → ℝ) (tw : Fin 2 → Fin k → Fin k → ℝ)
    (wits : Fin k → CakeSlot × CakeSlot) (win : Option (WinW k)) (φ vR : ℝ) : Prop where
  hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  hpos : ∀ a, 0 < sv a
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S
  Pk : P.k = k
  Pm : P.m = OracleEncBotFull.mH K
  Pframe : P.G = inp.G ∧ P.r_ref = inp.r_ref ∧ P.d_dep = inp.depot
  Pprec : P.q = OracleLastStep1.lastQ k ∧ P.η = OracleLastStep1.lastEta k ∧
    P.δ_raw = OracleLastStep1.lastDelta k
  res : ∀ i, S.bVal i ≤ τR k
  fit : FitOKL inp sv
  hfg : FgExact V inp S fg
  hfgc : ∀ a b, inp.cls a = inp.cls b → fg a = fg b
  hzc : CalPost V inp sv S zc
  tbl : TblCtx2 V inp sv (layE inp S front base sg g e) fg R FR Dset α pv tw φ vR
  hB : ∀ a, BatchOK hinp sv (layE inp S front base sg g e) (R a) (FR a).2 (Dset a) α
  sgc : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => sg a (shellTitle inp.depot i)
  sgr : ∀ a t, (V (refR inp)).val (sg a t).toSet = P.F / k * sv inp.r_ref
  wit : ∀ i, WitPost2 V inp sv (layE inp S front base sg g e) R FR
    (openTbl2 inp (layE inp S front base sg g e) pv fg tw) i (wits i)
  win_ok : ∀ w, win = some w → layCase S = .fine ∧ w.2.1 ∈ LD2.parkI 0 ∧ w.2.2.1 ∈ LD2.parkI 0 ∧
    w.2.1 ≠ w.2.2.1 ∧ w.2.2.2.1.toSet ⊆ (atom S (.sp w.2.1)).toSet ∧
    w.2.2.2.2.1.toSet ⊆ (atom S (.sp w.2.2.1)).toSet ∧
    inp.mval V inp.r_ref w.2.2.2.1.toSet = inp.mval V inp.r_ref w.2.2.2.2.1.toSet ∧
    w.2.2.2.2.2 = |inp.mval V w.1 w.2.2.2.1.toSet - inp.mval V w.1 w.2.2.2.2.1.toSet| ∧
    100 * ypow k 1328 * (S.bVal w.1 * sv w.1) < w.2.2.2.2.2
  front_cmp : layCase S = .comparable → front = frontOf inp hk sv S fg
  e_cmp : layCase S = .comparable → e = fun _ => false
  fine_ok : layCase S = .fine → calPassedOf zc.2 = true → win = none →
    (Dset 1).Nonempty ∧ Dset 1 ⊆ inp.G.edges ∧ Progress inp ⟨inp.G.edges \ Dset 1⟩ ∧
    ∀ x, ¬ HiBad inp sv S (openTbl2 inp (layE inp S front base sg g e) pv fg tw)
      (Mlay inp sv (layE inp S front base sg g e) R FR) (Dset 1) x

end ReadyHyp2Sec

section ReadyWit

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma wO_oth_eq (a : Fin 2) : wO (oth a) = wI a := by fin_cases a <;> rfl

lemma wO_ne_spI (b c : Fin 2) : wO b ≠ LD.spI c := by
  fin_cases b <;> fin_cases c <;> decide

lemma mem_parkI_hX (b : Fin 2) : wO b ∈ LD2.parkI b := by simp [LD2.parkI]

lemma mem_parkI_hY (b : Fin 2) : LD.spI (oth b) ∈ LD2.parkI b := by simp [LD2.parkI]

lemma Pw_pos (k : ℕ) : 0 < Pw k := by unfold Pw; positivity

lemma Pw_le_Pwit (hk : 1 ≤ k) : Pw k ≤ P_wit k := by
  unfold Pw P_wit
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1000 * (k : ℝ)) ≤ (1000 * (k : ℝ)) ^ 4 := by
    have : (1 : ℝ) ≤ 1000 * k := by linarith
    calc (1000 * (k : ℝ)) = (1000 * (k : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (1000 * (k : ℝ)) ^ 4 := pow_le_pow_right₀ this (by norm_num)
  nlinarith

end ReadyWit
section WitShape

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

variable {hinp : inp.Valid j₀ V} {hk : 1 ≤ k} {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)}
  {S : PreparedStock P} {front : Fin S.numForeground → Fin k} {base : Fin k → CakeSlot}
  {sg g : Fin 2 → Fin k → CakeSlot} {e : Fin S.numForeground → Bool}
  {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
  {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} {R : Fin 2 → DRec k}
  {FR : Fin 2 → FaceRec S.numForeground k} {Dset : Fin 2 → Finset (Fin k × Fin k)} {α : ℝ}
  {pv : Fin k × CakeSlot → ℝ} {tw : Fin 2 → Fin k → Fin k → ℝ}
  {wits : Fin k → CakeSlot × CakeSlot} {win : Option (WinW k)} {φ vR : ℝ}

open Classical in
lemma derr_eq (i : Fin k) :
    (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front (Dset 1)).L.D_err i =
      if h : UseWin win (ordDOf inp sv (layE inp S front base sg g e) fg R FR pv tw) i then
        Pw k * h.choose.2.2.2.2.2
      else ordDOf inp sv (layE inp S front base sg g e) fg R FR pv tw i := rfl

lemma ordD_le_derr (i : Fin k) :
    ordDOf inp sv (layE inp S front base sg g e) fg R FR pv tw i ≤
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.D_err i := by
  classical
  rw [derr_eq]
  split_ifs with hu
  · obtain ⟨-, hw1, hle⟩ := hu.choose_spec
    exact hle
  · exact le_rfl

lemma win_le_derr {w : WinW k} (hw : win = some w) :
    Pw k * w.2.2.2.2.2 ≤
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.D_err w.1 := by
  classical
  rw [derr_eq]
  split_ifs with hu
  · obtain ⟨hw', -, -⟩ := hu.choose_spec
    have heq : hu.choose = w := Option.some.inj (hw'.symm.trans hw)
    rw [heq]
  · unfold UseWin at hu
    push Not at hu
    exact (hu w hw rfl).le

/-- **The shape of every row's witness**: two distinct whole special slots parked at the depot of
its destination, arms of equal reference value, and a demand within `Pw` of the arms' gap. -/
theorem wit_shape (h : ReadyHyp2 V inp hinp hk sv S front base sg g e fg zc R FR Dset α pv tw wits
    win φ vR) (i : Fin k) :
    ∃ (b : Fin 2) (x y : Fin 8) (X Y : CakeSlot),
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.wit i =
        ⟨b, (layE inp S front base sg g e).witCoreH b x y, atom (layE inp S front base sg g e).S (.sp x),
          X, atom (layE inp S front base sg g e).S (.sp y), Y⟩ ∧
      x ∈ LD2.parkI b ∧ y ∈ LD2.parkI b ∧ x ≠ y ∧ X.toSet ⊆ (atom S (.sp x)).toSet ∧
      Y.toSet ⊆ (atom S (.sp y)).toSet ∧
      inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet ∧
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.D_err i ≤ Pw k * |inp.mval V i X.toSet - inp.mval V i Y.toSet| := by
  classical
  by_cases hu : UseWin win (ordDOf inp sv (layE inp S front base sg g e) fg R FR pv tw) i
  · obtain ⟨hw, hwi, -⟩ := hu.choose_spec
    set w := hu.choose
    obtain ⟨-, hx, hy, hxy, hX, hY, hr, hval, -⟩ := h.win_ok w hw
    refine ⟨0, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, ?_, hx, hy, hxy, hX, hY, hr, ?_⟩
    · simp only [mkReadyV2]
      rw [dite_eq_left hu]
    · rw [derr_eq, dite_eq_left hu, hval]
      rw [hwi]
  · set a := bestOf inp sv (layE inp S front base sg g e) fg R FR pv tw i
    obtain ⟨h1, h2, h3, h4⟩ := h.wit i
    refine ⟨oth a, wO (oth a), LD.spI (oth (oth a)), (wits i).1, (wits i).2, ?_, mem_parkI_hX _,
      mem_parkI_hY _, wO_ne_spI _ _, ?_, ?_, h3, ?_⟩
    · simp only [mkReadyV2]
      rw [dite_eq_right hu]
      rfl
    · rw [wO_oth_eq]; exact h1
    · rw [oth_oth]; exact h2
    · rw [derr_eq, dite_eq_right hu]
      exact h4

end WitShape
section ReadyValidV2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `100 x^{16} < h` for the marked threshold. -/
lemma markThr_big (hk : 1 ≤ k) : 100 * ypow k 1328 < markThr k := by
  unfold markThr uW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ (by positivity)]
  have e : (k : ℝ) ^ 2 * ypow k 1328 = (1 / 1000) ^ 2 * ypow k 1326 := kpow_ypow hk (by norm_num)
  have e2 : ypow k 1326 ≤ ypow k 505 := ypow_anti hk (by norm_num)
  have e3 : ypow k 505 ≤ ypow k 504 / 1000 := ypow_succ_le hk 504
  have h0 := (ypow_pos hk 1326).le
  have h1 := ypow_pos hk 504
  nlinarith

/-- **The packaged hand-off is a valid input of the decision table.** -/
theorem mkReadyV2_validP {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    {hk : 1 ≤ k} {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {front : Fin S.numForeground → Fin k} {base : Fin k → CakeSlot}
    {sg g : Fin 2 → Fin k → CakeSlot} {e : Fin S.numForeground → Bool}
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} {R : Fin 2 → DRec k}
    {FR : Fin 2 → FaceRec S.numForeground k} {Dset : Fin 2 → Finset (Fin k × Fin k)} {α : ℝ}
    {pv : Fin k × CakeSlot → ℝ} {tw : Fin 2 → Fin k → Fin k → ℝ}
    {wits : Fin k → CakeSlot × CakeSlot} {win : Option (WinW k)} {φ vR : ℝ}
    (h : ReadyHyp2 V inp hinp hk sv S front base sg g e fg zc R FR Dset α pv tw wits win φ vR)
    (hdD : ∀ i, 2 * (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win
        front (Dset 1)).L.mode.Ktax k * (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R
          FR pv tw wits win front (Dset 1)).L.D_err i ≤
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.Fsh / (200 * k) * sv i)
    (hdP : ∀ i, 2 * (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win
        front (Dset 1)).L.mode.Ktax k * (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R
          FR pv tw wits win front (Dset 1)).L.p i ≤
      (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
        (Dset 1)).L.Fsh / (200 * k) * sv i) :
    (mkReadyV2 inp sv S zc (layE inp S front base sg g e) fg R FR pv tw wits win front
      (Dset 1)).L.ValidP C_w V inp := by
  classical
  set D := layE inp S front base sg g e with hD
  set r := mkReadyV2 inp sv S zc D fg R FR pv tw wits win front (Dset 1) with hr
  have hcut := h.tbl.cut
  have hS := h.stock
  have hpos := h.hpos
  have hsv := h.hsv
  have hnv : ∀ i X, (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X =
      inp.mval V i X / sv i := fun i X => OracleEncBotStep1.stockBank_normVal hpos i X
  have hraw : ∀ i X, inp.mval V i X =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V i X * sv i := by
    intro i X; rw [hnv, div_mul_cancel₀ _ (hpos i).ne']
  have hFk : P.F = OracleDensePrelim.Fm k := by
    unfold StockParams.F; rw [h.Pk, stockF_eq]
  obtain ⟨hsp, -, -, -⟩ := ref_atom2 (D := D) hpos hS h.Pframe.2.1
  have hC : r.L.C_opt = if D.S.kind = .equal then none else some D.S.C0 := rfl
  have hbkL : r.L.homeBk = fun t b => D.S.homeBackup (t, b) := rfl
  have hshL : r.L.shG = fun a s => D.sg a (D.σ s) := rfl
  have hordL : r.L.ord = fun _ => D.σ := rfl
  have hancL : r.L.anchorHost = atom D.S (.sp 6) := rfl
  have hsrc : ∀ a, r.L.srcLay inp.depot a = D.srcL a := fun a =>
    srcLay_eq2 inp r.L.toEncTwoLayouts D hC rfl hbkL rfl hancL rfl a
  have hA : r.L.A_open = openTbl2 inp D pv fg tw := rfl
  have hM : r.L.M_open = Mlay inp sv D R FR := rfl
  have hcv : ∀ i, r.L.cVal i = S.bVal i * sv i := fun i => rfl
  have hbv0 : ∀ i, 0 ≤ S.bVal i := fun i => by
    rw [hS.hbVal i, hnv]; exact div_nonneg ((V _).val_nonneg _) (hpos i).le
  have hcv0 : ∀ i, 0 ≤ r.L.cVal i := fun i => by rw [hcv]; exact mul_nonneg (hbv0 i) (hpos i).le
  have hmode : r.L.mode = if layCase S = .fine then .fineMode else .compOrFixed := rfl
  have he0 := e0_le_mode hk S h.Pprec.1 h.Pprec.2.1
  rw [← hmode] at he0
  have hbk : ∀ (j : Fin 8) t i, ((i, t) ∈ inp.G.edges ∨ (i, inp.depot) ∈ inp.G.edges) →
      |inp.mval V i (atom S (.sp j)).toSet - inp.mval V i (S.homeBackup (t, 0)).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i ∧
      |inp.mval V i (atom S (.sp j)).toSet - inp.mval V i (S.homeBackup (t, 1)).toSet| ≤
        5 * r.L.mode.e0_bound k * r.L.cVal i := by
    intro j t i hi
    have h0 := special_bk hpos hS h.Pframe.1 h.Pframe.2.2 j t 0 hi
    have h1 := special_bk hpos hS h.Pframe.1 h.Pframe.2.2 j t 1 hi
    have hm : 5 * P.e0 S.kind * (S.bVal i * sv i) ≤ 5 * r.L.mode.e0_bound k * r.L.cVal i := by
      rw [hcv]
      have := mul_nonneg (hbv0 i) (hpos i).le
      nlinarith
    exact ⟨h0.trans hm, h1.trans hm⟩
  have hb_eq : ∀ i, r.L.b_err inp i = bErr inp sv i := by
    intro i
    unfold OracleEncBotAuditV2.EncTwoLayoutsV2.b_err bErr
    rw [OracleEncBotComplete.fitL_b_eq inp hj]
    rfl
  -- the calibration
  have hcalZ : ∀ Z, calZ zc.2 = some Z → Z.toSet ⊆ (atom S (.sp 7)).toSet := by
    intro Z hZ
    rcases hz : zc.2 with _ | res
    · rw [hz] at hZ; simp [calZ] at hZ
    · rw [hz] at hZ
      obtain ⟨-, hok⟩ := calPost_some h.hzc hz
      have := (hok.2.2 res (by rw [hz]; rfl)).1
      by_cases hp : res.passed
      · simp [calZ, hp] at hZ
      · simp [calZ, hp] at hZ; rw [← hZ]; exact this
  -- the witnesses
  have hwit0 : r.L.wit0 = ⟨0, D.witCore 0 (calZ zc.2), D.hX 0, emptyAt (D.hX 0), D.hY 0,
      emptyAt (D.hY 0)⟩ := rfl
  have hshape := fun i => wit_shape (hinp := hinp) h i
  have hwitphys : ∀ w, r.L.IsWit w → Lay.Phys inp.W_slot.toSet (r.L.witLay inp.depot w) ∧
      ∀ t, TK.slotListSet ((r.L.witLay inp.depot w).grantsOf t) =
        TK.slotListSet ((D.srcL w.dst).grantsOf t) := by
    rintro w (rfl | ⟨a, rfl⟩)
    · rw [hwit0, witLay0_eq inp r.L.toEncTwoLayouts D hC hbkL hshL hordL hancL rfl]
      exact D.witV_phys hcut 0 (emptyAt_sub _) (emptyAt_sub _) (calZ zc.2) hcalZ
    · obtain ⟨b, x, y, X, Y, hw, hx, hy, hxy, hX, hY, -, -⟩ := hshape a
      rw [hw, witLayH_eq inp r.L.toEncTwoLayouts D hC hbkL hshL hordL hancL rfl]
      exact D.witVH_phys hcut b hx hy hxy hX hY
  refine
    { ord_zero := fun a hk' => ?_
      shell_part := fun a hk' => ?_
      src_phys := fun a => ?_
      src_score := fun a i t hit => ?_
      wit_phys := fun w hw => (hwitphys w hw).1
      wit_score := fun w hw i t hit => ?_
      wit_sub := fun w hw => ?_
      wit_ref := fun a => ?_
      M_perfect := fun a => BipOpenGraph.mem_perfectMatchings.mp
        (MoptF_spec (sv := sv) (D := D) (R := R a) (RF := (FR a).2) hinp).1
      sv_eq := hsv
      D_ge := fun a i => ?_
      c_eq := fun i => ?_
      c_pos := fun C hC' => ?_
      Fsh_ge := ?_
      anchor_share := ?_
      shell_share := fun a s _ => ?_
      dem_fit := fun i => ?_
      anchor_bk := fun i t hi => (hbk 6 t i hi).1
      T_bk := fun a i t hi => (hbk (tI a) t i hi).2
      wit_cover := fun a _ _ => ?_
      wit_bk := fun a _ => Or.inr fun i t hi => ?_
      zVal_eq := fun Z a hZ i => ?_
      cal_fail := fun hfail => ?_
      calibrated := fun C hC' hcpos hpass hDc hbc => ?_ }
  · -- ord_zero
    exact shellTitle_zero hk' inp.depot
  · -- shell_part
    exact h.sgc a
  · -- src_phys
    rw [hsrc]; exact D.srcL_phys hcut a
  · -- src_score
    rw [hsrc]; exact (openTbl2_eq hinp hcut h.tbl.fix h.hfg h.tbl.tw_eq a hit).1
  · -- wit_score
    obtain ⟨-, hg⟩ := hwitphys w hw
    refine (openTbl2_eq hinp hcut h.tbl.fix h.hfg h.tbl.tw_eq w.dst hit).1.trans ?_
    exact score_congr_sets V inp (hg t).symm
  · -- wit_sub
    rcases hw with rfl | ⟨a, rfl⟩
    · exact ⟨emptyAt_sub _, emptyAt_sub _⟩
    · obtain ⟨b, x, y, X, Y, hw, -, -, -, hX, hY, -, -⟩ := hshape a
      rw [hw]; exact ⟨hX, hY⟩
  · -- wit_ref
    obtain ⟨b, x, y, X, Y, hw, -, -, -, -, -, hr', -⟩ := hshape a
    rw [hw]; exact hr'
  · -- D_ge
    rw [hb_eq, hA, hM]
    have h1 := le_bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv)) a i
    have h2 : excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv) a i =
        inp.G.rowShortfall (openTbl2 inp D pv fg tw a) (Mlay inp sv D R FR a) i - bErr inp sv i := rfl
    have h3 := le_max_right 0 (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR)
      (bErr inp sv) (bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR)
        (bErr inp sv)) i) i)
    have h4 := ordD_le_derr (inp := inp) (sv := sv) (S := S) (front := front) (base := base)
      (sg := sg) (g := g) (e := e) (fg := fg) (zc := zc) (R := R) (FR := FR) (Dset := Dset)
      (pv := pv) (tw := tw) (wits := wits) (win := win) i
    unfold ordDOf at h4
    linarith
  · -- c_eq
    rw [hcv]
    by_cases he : S.kind = .equal
    · have hC0 := (hS.hEqual he).2.1
      have hb0 : S.bVal i = 0 := by
        rw [hS.hbVal i, hC0, EntranceBank.normVal_empty]
      have hcs : r.L.cSlots = [] := by
        unfold EncTwoLayouts.cSlots; simp [hr, mkReadyV2, he]
      rw [hcs, hb0, zero_mul]
      simp [TK.slotListSet, EnclosedLevelInput.mval]
    · have hcs : r.L.cSlots = [S.C0] := by
        unfold EncTwoLayouts.cSlots; simp [hr, mkReadyV2, he]
      rw [hcs, TK.slotListSet_singleton, hraw, hS.hbVal i]
  · -- c_pos
    have he : S.kind ≠ .equal := by
      intro he
      have : r.L.C_opt = none := by simp [hr, mkReadyV2, he]
      rw [this] at hC'; cases hC'
    obtain ⟨-, -, -, ⟨iat, hiat, -⟩⟩ := hS.hNonemptyCutoff he
    exact ⟨iat, by rw [hcv]; exact mul_pos hiat (hpos iat)⟩
  · -- Fsh_ge
    show ypow k 16000 ≤ P.F
    rw [hFk]
    have hF3 : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
    rw [hF3]; exact ypow_anti hk (by norm_num)
  · -- anchor_share
    show P.F * inp.mval V inp.r_ref inp.W_slot.toSet ≤ inp.mval V inp.r_ref (atom S (.sp 6)).toSet
    rw [← hsv]
    show P.F * sv inp.r_ref ≤ (V (refR inp)).val (atom D.S (.sp 6)).toSet
    rw [hsp 6]
    exact le_rfl
  · -- shell_share
    show P.F / k * inp.mval V inp.r_ref inp.W_slot.toSet ≤
      inp.mval V inp.r_ref (sg a (shellTitle inp.depot s)).toSet
    rw [← hsv]
    show P.F / k * sv inp.r_ref ≤ (V (refR inp)).val (sg a (shellTitle inp.depot s)).toSet
    rw [h.sgr a]
  · -- dem_fit
    have hb := b_fit hk hpos h.fit r.L.mode i
    have hFsh : r.L.Fsh = OracleDensePrelim.Fm k := hFk
    rw [← hFsh] at hb
    rw [← hsv, hb_eq]
    have hK := r.L.mode.Ktax_pos hk
    rcases le_total (r.L.D_err i) (max (bErr inp sv i) (r.L.p i)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (bErr inp sv i) (r.L.p i) with h2 | h2
      · rw [max_eq_right h2]; exact hdP i
      · rw [max_eq_left h2]; exact hb
    · rw [max_eq_left h1]; exact hdD i
  · -- wit_cover
    obtain ⟨b, x, y, X, Y, hw, -, -, -, -, -, -, hcov⟩ := hshape a
    unfold EncTwoLayouts.zOf
    rw [hw]
    show r.L.D_err a ≤ P_wit k * |inp.mval V a Y.toSet - inp.mval V a X.toSet|
    have hP := Pw_le_Pwit hk
    rw [abs_sub_comm]
    have := mul_le_mul_of_nonneg_right hP (abs_nonneg (inp.mval V a X.toSet - inp.mval V a Y.toSet))
    linarith
  · -- wit_bk
    obtain ⟨b, x, y, X, Y, hw, -, -, -, -, -, -, -⟩ := hshape a
    rw [hw]
    exact ⟨(hbk x t i hi).1, (hbk y t i hi).1⟩
  · -- zVal_eq
    rcases hz : zc.2 with _ | res
    · have : r.L.cal_opt = none := by simp [hr, mkReadyV2, hz]
      rw [this] at hZ; cases hZ
    · have hco : r.L.cal_opt = some (res.Z, res.attainer) := by simp [hr, mkReadyV2, hz]
      rw [hco] at hZ
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hZ)
      obtain ⟨-, hok⟩ := calPost_some h.hzc hz
      have hzv := (hok.2.2 res (by rw [hz]; rfl)).2.1 i
      show (match zc.2 with | some res => res.zVal i * sv i | none => 0) = _
      rw [hz]
      show res.zVal i * sv i = _
      rw [hzv, hraw]
  · -- cal_fail
    have hfail' : calPassedOf zc.2 = false := hfail
    rcases hz : zc.2 with _ | res
    · rw [hz] at hfail'; cases hfail'
    · rw [hz] at hfail'
      have hpf : res.passed = false := hfail'
      obtain ⟨hfine, hok⟩ := calPost_some h.hzc hz
      obtain ⟨hZsub, hzv, -, hatt, -, -, hw⟩ := hok.2.2 res (by rw [hz]; rfl)
      obtain ⟨hkind, hbpos⟩ := kind_of_layCase_fine hfine
      have hne : S.kind ≠ .equal := by rw [hkind]; simp
      refine ⟨res.Z, res.attainer, S.C0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hr, mkReadyV2, hz]
      · simp [hr, mkReadyV2, hne]
      · rw [hwit0]
        show (res.Z, inp.depot) ∈ D.witCore 0 (calZ zc.2)
        have hcz : calZ zc.2 = some res.Z := by rw [hz]; simp [calZ, hpf]
        rw [hcz]
        unfold LD2.witCore LD2.calE
        simp [D, layE]
      · rw [hraw, hatt, hcv]
      · intro i; rw [hcv]; exact mul_pos (hbpos i) (hpos i)
      · obtain ⟨w, -, hw'⟩ := hw hpf
        refine ⟨w, ?_⟩
        rw [hcv, hraw]
        have := hpos w
        nlinarith
  · -- calibrated
    have hne : S.kind ≠ .equal := by
      intro he
      have : r.L.C_opt = none := by simp [hr, mkReadyV2, he]
      rw [this] at hC'; cases hC'
    have hc : ∀ i, 0 < S.bVal i * sv i := fun i => by rw [← hcv]; exact hcpos i
    have hcm : ∀ i, S.bVal i * sv i = inp.mval V i S.C0.toSet := by
      intro i; rw [hraw, hS.hbVal i]
    have hExit : ExitCtx V inp sv D (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR)
        (fun i => S.bVal i * sv i) :=
      { hsv := hsv
        stock := hS
        cut := hcut
        W_eq := rfl
        ne := hne
        c_eq := hcm
        tables := fun a i t hit => (openTbl2_eq hinp hcut h.tbl.fix h.hfg h.tbl.tw_eq a hit).1
        matching := fun a => BipOpenGraph.mem_perfectMatchings.mp
          (MoptF_spec (sv := sv) (D := D) (R := R a) (RF := (FR a).2) hinp).1 }
    have hshort : ∀ a i, inp.G.rowShortfall (openTbl2 inp D pv fg tw a) (Mlay inp sv D R FR a) i ≤
        2 * (100 * r.L.mode.t_trig k * (S.bVal i * sv i)) := by
      intro a i
      have h1 := le_bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv)) a i
      have h2 : excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) (bErr inp sv) a i =
          inp.G.rowShortfall (openTbl2 inp D pv fg tw a) (Mlay inp sv D R FR a) i - bErr inp sv i := rfl
      have h3 := le_max_right 0 (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR)
        (bErr inp sv) (bestA (excess inp (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR)
          (bErr inp sv)) i) i)
      have h4 := ordD_le_derr (inp := inp) (sv := sv) (S := S) (front := front) (base := base)
        (sg := sg) (g := g) (e := e) (fg := fg) (zc := zc) (R := R) (FR := FR) (Dset := Dset)
        (pv := pv) (tw := tw) (wits := wits) (win := win) i
      unfold ordDOf at h4
      have h5 := hDc i
      have h6 := hbc i
      rw [hb_eq] at h6
      rw [hcv] at h5 h6
      linarith
    show SpecDep V _ (calExit2 inp S D (openTbl2 inp D pv fg tw) (Mlay inp sv D R FR) fg
      (fun i => S.bVal i * sv i) front (Dset 1) win)
    unfold calExit2
    rcases hcs : layCase S with _ | _ | _ | _
    · exact absurd ((layCase_equal_iff S).mp hcs) hne
    · exfalso
      obtain ⟨-, i, hi⟩ := null_of_layCase_nullRes hcs
      have := hc i
      have := hpos i
      nlinarith
    · -- comparable
      have hfr := h.front_cmp hcs
      have hec := h.e_cmp hcs
      have hmode' : r.L.mode.t_trig k = ypow k 415 := by
        rw [hmode, ite_eq_right (by rw [hcs]; simp)]; rfl
      simp only
      subst hfr hec
      refine compExit2_spec hCw hinp hj hj₀ hpub hk hpos hS h.Pframe.2.1 h.Pprec.1 h.Pprec.2.1
        h.Pm h.Pk hcs h.hfg h.hfgc base sg g hExit fun i => ?_
      have := hshort 0 i
      rw [hmode'] at this
      unfold C_cal2; linarith
    · -- fine
      have hmode' : r.L.mode.t_trig k = ypow k 1328 := by
        rw [hmode, ite_eq_left hcs]; rfl
      simp only
      rcases hw : win with _ | w
      · obtain ⟨hDne, hDG, hprog, hnobad⟩ := h.fine_ok hcs hpass hw
        rw [ite_eq_left ⟨rfl, hDne⟩]
        refine fineExit2_spec hCw hinp hj hExit hc hDG hDne (fun i l hil => ?_) (fun i => ?_) hprog
        · have hn := hnobad (i, l)
          simp only [HiBad, not_and] at hn
          by_contra hlt
          push Not at hlt
          refine hn hil hlt ?_
          have h6 := hbc i
          rw [hb_eq, hcv, hmode'] at h6
          have hmt := markThr_big hk
          have := hc i
          nlinarith
        · have := hshort 1 i
          rw [hmode'] at this
          unfold C_cal2; linarith
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, -, hbig⟩ := h.win_ok w hw
        have h1 := win_le_derr (inp := inp) (sv := sv) (S := S) (front := front) (base := base)
          (sg := sg) (g := g) (e := e) (fg := fg) (zc := zc) (R := R) (FR := FR) (Dset := Dset)
          (pv := pv) (tw := tw) (wits := wits) hw
        have h2 := hDc w.1
        rw [hcv, hmode'] at h2
        have hval0 : 0 ≤ w.2.2.2.2.2 := by
          have := hc w.1
          have := (ypow_pos hk 1328).le
          nlinarith
        have hPw1 : 1 ≤ Pw k := by unfold Pw; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
        have : w.2.2.2.2.2 ≤ Pw k * w.2.2.2.2.2 := by nlinarith
        linarith

end ReadyValidV2
/-! ## Part 16: The private-price exit in the stock's order -/

section PayS

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2
open OracleEncBotAuditV2 OracleDenseBlockPrelim OracleDenseH1Recut

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

open OracleDensePrelim OracleDensePrelimFull in
/-- **The payment is a continuation.** If the tests pass, the grants and the tail cover the
working slot, every row keeps a positive tail, the batch is guarded and deleted, and the deletion
is a private-price event at the last scale. -/
theorem payS_sem {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv)
    {pcs : Fin (k + 1) → CakeSlot}
    (hpd : Pairwise fun t₁ t₂ : Fin (k + 1) => Disjoint (pcs t₁).toSet (pcs t₂).toSet)
    (hU : (⋃ t, (pcs t).toSet) = inp.W_slot.toSet)
    (hpass : ∀ t ∈ payTestsL inp pcs sv, ¬ TestFails V inp t)
    {tbl : Fin k → Fin k → ℝ}
    (htbl : ∀ p ∈ OracleDenseStockPrelim.auditPairs inp, tbl p.1 p.2 =
      OracleDenseAuditG3.listVal (V (inp.reader p.1)) [pcs (Fin.castSucc p.2)]) :
    (EnclosedLevelOutcome.continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k))
      (payGraphL inp sv) (optMatch inp (normTable inp sv))
      (fun a b => inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b)).Sem C_w V inp := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hM, hsupp, hslack, -, hEG, hEne, hheavy, hwt⟩ := pay_factsL hinp hsv hfit
  set A := normTable inp sv
  set M := optMatch inp A
  set E := payBatchL inp sv
  set grants : Fin k → List CakeSlot := fun l => [pcs (Fin.castSucc l)]
  set tail := pcs (Fin.last k)
  have hδ0 := (δt_pos hk1).le
  have htail : ∀ a, |inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet - bTL k| ≤ δt k := by
    intro a
    have h := hpass _ (mem_payTestsL_tail (inp := inp) pcs sv a)
    unfold TestFails at h
    exact not_lt.mp h
  have htail_lo : ∀ a, (bTL k - δt k) * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a tail.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).1
    have : bTL k - δt k ≤ inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet := by linarith
    rwa [le_div_iff₀ hs] at this
  have htail_hi : ∀ a, inp.mval V a tail.toSet ≤ (bTL k + δt k) * inp.mval V a inp.W_slot.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).2
    have : inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet ≤ bTL k + δt k := by linarith
    rwa [div_le_iff₀ hs] at this
  have hscore : ∀ a l, inp.score V grants a l =
      inp.A_mod a l + inp.mval V a (pcs (Fin.castSucc l)).toSet := by
    intro a l
    simp only [EnclosedLevelInput.score, grants, TK.slotListSet_singleton]
  have hT : ∀ a l, (a, l) ∈ inp.G.edges →
      |inp.score V grants a l / inp.mval V a inp.W_slot.toSet -
        (A a l + pPayL inp sv l + (1 - bTL k - ∑ l', pPayL inp sv l') / k)| ≤ 5 * (δt k / 5) := by
    intro a l hal
    have h := pass_le hinp hpass (mem_payTestsL_grant (inp := inp) pcs sv hal)
    rw [hscore, add_div]
    have hA : A a l = inp.A_mod a l / inp.mval V a inp.W_slot.toSet := by
      simp only [A, normTable, hsv]
    rw [hA]
    unfold fTL at h
    have : 5 * (δt k / 5) = δt k := by ring
    rw [this]
    have : inp.A_mod a l / inp.mval V a inp.W_slot.toSet +
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
        (inp.A_mod a l / inp.mval V a inp.W_slot.toSet + pPayL inp sv l +
          (1 - bTL k - ∑ l', pPayL inp sv l') / k) =
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
          (pPayL inp sv l + (1 - bTL k - ∑ l', pPayL inp sv l') / k) := by ring
    rw [this]
    exact h
  have hγ := gamma_margin_le_13 (K := K) hinp.j_le
  have hEM : ∀ a, (a, M a) ∉ E := by
    intro a ha
    have h := hslack _ ha
    have h0 : BipOpenGraph.supportSlack A M (pPayL inp sv) a (M a) = 0 := by
      unfold BipOpenGraph.supportSlack; ring
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have := div_pos (δL_pos hk1) hk0
    simp only at h
    linarith
  have hG'M : (payGraphL inp sv).IsPerfectMatching M := fun a =>
    Finset.mem_sdiff.mpr ⟨hM a, hEM a⟩
  have hnewA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.A_mod a b + tbl (OracleDenseStockPrelim.rep inp a) b = inp.score V grants a b := by
    intro a b hab
    rw [htbl (OracleDenseStockPrelim.rep inp a, b)
      ((OracleDenseStockPrelim.mem_auditPairs inp).mpr
        (OracleDenseStockPrelim.rep_mem_readerReps inp hab)),
      OracleDenseStockPrelim.listVal_singleton, OracleDenseStockPrelim.reader_rep hinp, hscore]
    rfl
  refine ⟨?_, fun a => ?_, Finset.sdiff_subset, ?_, hG'M, ?_, fun a => ?_, ?_, ?_⟩
  · refine ⟨fun _ => List.pairwise_singleton _ _, List.pairwise_singleton _ _,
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
    have hb := two_δt_lt_bTL hk1
    have hδp := δt_pos hk1
    have h1 := htail_lo a
    have h2 : 0 < (bTL k - δt k) * inp.mval V a inp.W_slot.toSet := mul_pos (by linarith) hs
    linarith
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hEG hEne)
  · intro a b hab
    exact hnewA a b (Finset.mem_sdiff.mp hab).1
  · have hs := hinp.mval_pos a
    have hne : ((payGraphL inp sv).neighbors a).Nonempty :=
      ⟨M a, BipOpenGraph.mem_neighbors.mpr (hG'M a)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    rw [hnewA a l hl', hnewA a (M a) (hM a)]
    have h1 := score_sub_le_of_transfer hs (hT a) hsupp hM hl'
    have h2 := pay_shortL hk1 (K := K) (j := inp.j) hinp.j_le
    have h3 := htail_lo a
    have hu : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
      unfold u_cont_tol eps_g_tol tau_0_tol
      have := (inv_N_pow_pos hk1 TK.T_trial).le
      positivity
    have h4 : u_cont_tol TK.T_trial K k inp.j * ((bTL k - δt k) * inp.mval V a inp.W_slot.toSet) ≤
        u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet :=
      mul_le_mul_of_nonneg_left h3 hu
    have h5 : 10 * (δt k / 5) * inp.mval V a inp.W_slot.toSet =
        2 * δt k * inp.mval V a inp.W_slot.toSet := by ring
    rw [h5] at h1
    have h6 : 2 * δt k * inp.mval V a inp.W_slot.toSet ≤
        u_cont_tol TK.T_trial K k inp.j * (bTL k - δt k) * inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right h2 hs.le
    nlinarith
  · intro a b hab hab'
    have hE : (a, b) ∈ E := by
      by_contra hn
      exact hab' (Finset.mem_sdiff.mpr ⟨hab, hn⟩)
    have hs := hinp.mval_pos a
    have hlead := lead_ge_of_transfer hs (hT a) hM hab
    have hsl := hslack _ hE
    have hg := pay_guardL hk1
    have h1 := htail_hi a
    have h5 : 10 * (δt k / 5) = 2 * δt k := by ring
    rw [h5] at hlead
    have hγt : gamma_margin K inp.j * inp.mval V a tail.toSet ≤
        13 * ((bTL k + δt k) * inp.mval V a inp.W_slot.toSet) :=
      mul_le_mul hγ h1 ((V (inp.reader a)).val_nonneg _) (by norm_num)
    have hm : (δL k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet ≤
        (BipOpenGraph.supportSlack A M (pPayL inp sv) a b - 2 * δt k) *
          inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by simp only at hsl; linarith) hs.le
    have hm2 : 13 * ((bTL k + δt k) * inp.mval V a inp.W_slot.toSet) ≤
        (δL k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet := by
      have := mul_le_mul_of_nonneg_right hg hs.le
      nlinarith
    linarith
  · have hcut : levelCutoff K inp.j = dH K := by rw [hj]; exact levelCutoff_last
    refine ⟨_, le_rfl, chain_single Finset.sdiff_subset ?_⟩
    refine OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hEG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt
    rw [hcut]; exact hheavy e he

/-- The block-run bound of an outcome, for every block map whose blocks are intervals of the stock's
order. -/
def FragOK (K : ℕ) (inp : EnclosedLevelInput n K k) (out : EnclosedLevelOutcome k) : Prop :=
  ∀ {β : Type} [DecidableEq β] (blk : Fin k → β), GrantsPW (outGrants out) →
    ContigBlk (blk ∘ (stockOrder k).symm) → (Finset.univ.image blk).card ≤ Bmax K →
      DenseOutFrag2 K inp.j inp.G inp.reader blk out

/-- What every exit of the stage guarantees: a verified outcome, a short held chart, and the
block-run bound. -/
def ExitOK (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (out : EnclosedLevelOutcome k) : Prop :=
  out.Sem C_w V inp ∧ ExitShape out ∧ FragOK K inp out

lemma fragOK_disc (D : CakeSlot) (i₁ i₂ : Fin k) : FragOK K inp (.discrepancy D i₁ i₂) :=
  fun blk _ _ _ => denseOutFrag2_discrepancy _ _ _ _ blk D i₁ i₂

lemma fragOK_dummy : FragOK K inp (.completed (fun _ => []) (Equiv.refl _)) :=
  fun blk _ _ _ => denseGrantsFrag2_of_frag (denseGrantsFrag_nil _ _ _ _ blk)

lemma exitOK_disc {C_w : ℝ} {D : CakeSlot} {i₁ i₂ : Fin k}
    (h : (EnclosedLevelOutcome.discrepancy D i₁ i₂).Sem C_w V inp) :
    ExitOK C_w V inp (.discrepancy D i₁ i₂) :=
  ⟨h, exitShape_disc _ _ _, fragOK_disc _ _ _⟩

lemma exitOK_dummy {C_w : ℝ} (h : (EnclosedLevelOutcome.completed (k := k) (fun _ => [])
    (Equiv.refl _)).Sem C_w V inp) :
    ExitOK C_w V inp (.completed (fun _ => []) (Equiv.refl _)) :=
  ⟨h, exitShape_completed _ _, fragOK_dummy⟩

/-- **One family in the stock's order satisfies the extended invariant at the last scale.** -/
lemma frag2_famL (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {β : Type} [DecidableEq β] {blk : Fin k → β}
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

open OracleDensePrelim OracleDenseFinePrelim in
/-- **The private-price exit in the stock's order** returns a verified discrepancy, or a
continuation whose grants are one family in the stock's order, within `6 k + 3 |activeEdges|`
queries. -/
theorem payTreeS_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOKL inp sv) :
    SpecDep V (fun out q => q ≤ 6 * k + 3 * inp.activeEdges.card ∧ ExitOK C_w V inp out)
      (payTreeS inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold payTreeS
  refine (cut_spec V inp (k + 1) _ inp.W_slot
    (fun t => payFracL inp sv ((payPerm k).symm t) * inp.vW)
    (fun t => mul_nonneg ?_ hvW0.le) ?_).bind fun pcs q₁ ⟨⟨hpart, hU, hval⟩, hq₁⟩ => ?_
  · rcases Fin.eq_castSucc_or_eq_last ((payPerm k).symm t) with ⟨l, hl⟩ | hl
    · rw [hl, payFracL_castSucc]; exact fTL_nonneg hinp hsv hfit l
    · rw [hl, payFracL_last]; exact (bTL_pos hk1).le
  · rw [← Finset.sum_mul, Equiv.sum_comp (payPerm k).symm (fun t => payFracL inp sv t),
      sum_payFracL (inp := inp) hk1 sv, one_mul]
    exact hinp.vW_eq
  set pcs' : Fin (k + 1) → CakeSlot := fun t => pcs (payPerm k t) with hpcs'
  have hsub : ∀ t, (pcs' t).toSet ⊆ inp.W_slot.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) _
  have hval' : ∀ t, (V (refBuyer inp)).val (pcs' t).toSet = payFracL inp sv t * inp.vW := by
    intro t
    simp only [pcs', hval, Equiv.symm_apply_apply]
  have hpd' : Pairwise fun t₁ t₂ : Fin (k + 1) => Disjoint (pcs' t₁).toSet (pcs' t₂).toSet :=
    fun t₁ t₂ hne => hpart.pairwise_disjoint ((payPerm k).injective.ne hne)
  have hU' : (⋃ t, (pcs' t).toSet) = inp.W_slot.toSet := by
    rw [← hU]
    exact (payPerm k).surjective.iUnion_comp fun t => (pcs t).toSet
  refine (runTests_spec V inp (payTestsL inp pcs' sv)).bind fun res q₂ ⟨hq₂, hres⟩ => ?_
  rw [length_payTestsL (inp := inp) pcs' sv] at hq₂
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hs, hv⟩ := payTestsL_ok (inp := inp) pcs' sv hsub hval' hmem
      exact .pure ⟨by omega, exitOK_disc (discrepancy_sem hinp hs hv hfail)⟩
  | none =>
      have hrd := SpecDep.of_spec (OracleDenseStockPrelim.readGrid_spec V inp.reader
        (fun l => [pcs' (Fin.castSucc l)]) (OracleDenseStockPrelim.auditPairs inp))
      refine hrd.map fun tbl q₃ ⟨htbl, hq₃⟩ => ⟨?_, ?_⟩
      · have hlen : ((OracleDenseStockPrelim.auditPairs inp).map fun p =>
            ([pcs' (Fin.castSucc p.2)] : List CakeSlot).length).sum =
            (OracleDenseStockPrelim.auditPairs inp).length := by
          simp
        rw [hlen, OracleDenseStockPrelim.length_auditPairs] at hq₃
        omega
      · refine ⟨payS_sem hinp hj hsv hfit hpd' hU' hres htbl, exitShape_continued _ _ _ _ _,
          fun blk _ hc hB => ?_⟩
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => [pcs' (Fin.castSucc l)]
        have e : (fun l => [pcs' (Fin.castSucc l)]) =
            famGrants (fun p : Fin k => pcs (Fin.castSucc p)) (stockOrder k) ∅ := by
          funext l
          simp [famGrants, pcs']
        rw [e]
        exact frag2_famL hinp hj hB hc hk1 (consec_init hpart hk1)

end PayS
/-! ## Part 17: The block-run bound of the layouts' grants (Appendix H.1)

We want every exit that hands out a layout's pieces, possibly with one payment cut in the stock's
order, to grant only a bounded number of runs per joint block. Since the bases, the shell grants
outside the depot, the home pairs and the grants of `W_a` are each one family cut consecutively in
the stock's order, each of them has at most one run per block, up to its exceptions. The pieces
that remain are few: the depot's whole slots and leftover, the promoted home backups, the arms and
the extra pieces of the exit. -/

section FragLay

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2
open OracleEncBotAuditV2 OracleDenseBlockPrelim OracleDenseH1Recut

variable {k : ℕ}

lemma hold_grantLay (g : Fin k → CakeSlot) (t : Fin k) : OLay.hold (grantLay g) t = [g t] := by
  rw [← grantsOf_ownedLay]; exact grantsOf_ownedLay_grantLay g t

lemma hold_shellL (D : LD2 k) (g : Fin k → CakeSlot) (t : Fin k) :
    OLay.hold (D.shellL g) t = [g t] := by
  unfold OLay.hold LD2.shellL
  rw [List.filter_map, List.map_map]
  have he : ((fun x : CakeSlot × Fin k => decide (x.2 = t)) ∘ fun s => (g (D.σ s), D.σ s)) =
      fun s => decide (s = D.σ.symm t) := by
    funext s; simp [Equiv.eq_symm_apply]
  rw [he, List.filter_eq, List.count_finRange]
  simp

lemma hold_atD (l : List CakeSlot) (d t : Fin k) :
    OLay.hold (l.map fun X => (X, d)) t = if d = t then l else [] := by
  unfold OLay.hold
  rw [List.filter_map, List.map_map]
  by_cases h : d = t
  · rw [ite_eq_left h]
    have : ((fun x : CakeSlot × Fin k => decide (x.2 = t)) ∘ fun X => (X, d)) = fun _ => true := by
      funext X; simp [h]
    rw [this, List.filter_true]
    simp [Function.comp_def]
  · rw [ite_eq_right h]
    have : ((fun x : CakeSlot × Fin k => decide (x.2 = t)) ∘ fun X => (X, d)) = fun _ => false := by
      funext X; simp [h]
    rw [this, List.filter_false]
    rfl

/-- The whole slots and the leftover that layout `a` parks at the depot. -/
def LD2.depX (D : LD2 k) (a : Fin 2) : List CakeSlot :=
  [atom D.S (.sp (wO a)), atom D.S (.sp (LD.spI a)), atom D.S (.sp (LD.spI (oth a))),
    atom D.S (.sp 7)] ++ D.lo ++ [atom D.S (.sp (tI (oth a))), atom D.S (.sp 6)]

lemma LD2.length_depX (D : LD2 k) (a : Fin 2) : (D.depX a).length = 6 + D.lo.length := by
  simp [LD2.depX]; omega

/-- **The fixed holding of a title**: its base grant, its shell grant, its two home backups, and
at the depot the parked whole slots and the leftover. -/
lemma LD2.fixG_perm (D : LD2 k) (a : Fin 2) (t : Fin k) :
    (D.fixG a t).Perm ([D.base t] ++ [D.sg a t] ++ [D.S.homeBackup (t, 0)] ++
      [D.S.homeBackup (t, 1)] ++ (if D.d = t then D.depX a else [])) := by
  unfold LD2.fixG LD2.fixLay
  rw [grantsOf_app, grantsOf_app, grantsOf_app, grantsOf_ownedLay, homeB2_grantsOf,
    homeB2_grantsOf, tailB2_grantsOf]
  unfold LD2.coreN
  rw [OLay.hold_append, OLay.hold_append, OLay.hold_append, hold_grantLay, hold_shellL]
  have hpark : OLay.hold (D.parkL a) t = if D.d = t then [atom D.S (.sp (wO a)),
      atom D.S (.sp (LD.spI a)), atom D.S (.sp (LD.spI (oth a))), atom D.S (.sp 7)] else [] := by
    unfold LD2.parkL
    by_cases h : D.d = t <;> simp [OLay.hold, h]
  have hlo : OLay.hold D.loL t = if D.d = t then D.lo else [] := hold_atD _ _ _
  rw [hpark, hlo]
  unfold LD2.depX
  rw [← Multiset.coe_eq_coe]
  by_cases h : D.d = t
  · simp only [ite_eq_left h, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]
    abel
  · simp only [ite_eq_right h, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]

lemma LD2.sum_armsAt (D : LD2 k) : ∑ t, (D.armsAt t).length = 2 * D.S.numForeground := by
  have h := OLay.sum_hold_length_mul (armLay D.S D.sP D.sQ) (fun _ => 1)
  simp only [mul_one] at h
  unfold LD2.armsAt
  rw [h]
  simp [armLay, List.length_flatMap]
  ring

end FragLay
section FragMain

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2
open OracleEncBotAuditV2 OracleDenseBlockPrelim OracleDenseH1Recut OracleDenseFinePrelim

variable {n K k : ℕ}

/-- **What the run count needs of layout `a`**: the stock's local slots are consecutive in the
stock's order, and the bases, the shell `T_a` (depot first) and `W_a` are cut consecutively in the
stock's order, with a short leftover. -/
structure LD2.RunOK (hk : 1 ≤ k) (D : LD2 k) (a : Fin 2) : Prop where
  Pk : D.P.k = k
  pos : ∀ t, ((stockPos D.P t : Fin D.P.k) : ℕ) = (stockOrder k t : ℕ)
  adj : LocAdj D.S
  base : IsConsecutiveShellPartition hk (atom D.S .baseR) fun p => D.base ((stockOrder k).symm p)
  sg : IsConsecutiveShellPartition hk (atom D.S (.sp (tI a))) fun i => D.sg a (shellTitle D.d i)
  wg : IsConsecutiveShellPartition hk (atom D.S (.sp (wI a))) fun p =>
    D.wg a ((stockOrder k).symm p)
  lo : D.lo.length ≤ 604 * D.P.m + 24

/-- **The runs of a layout's grants with one payment** (Appendix H.1). The pieces of layout `a`,
a payment `pay` that is one family in the stock's order, and at most `100` further pieces `Xe`
satisfy the extended invariant at the last scale, for every block map whose blocks are intervals of
the stock's order. -/
theorem frag2_layPay {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n}
    {β : Type} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hk : 1 ≤ k) {D : LD2 k} (hS : PreparedStockValid B V D.P D.S)
    (hm : D.P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K))
    {a : Fin 2} (hD : D.RunOK hk a)
    {pay Xe : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hXe : ∑ l, (Xe l).length ≤ 100)
    (hpw : GrantsPW fun l => (D.srcL a).grantsOf l ++ (pay l ++ Xe l)) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) G rd blk
      (fun l => (D.srcL a).grantsOf l ++ (pay l ++ Xe l)) := by
  classical
  obtain ⟨X, F, hF, hset, hlen⟩ := hpay
  set σ := stockOrder k with hσ
  set h : Fin k → List CakeSlot :=
    fun l => (((D.srcL a).grantsOf l ++ Xe l) ++ [F (σ l)]) ++ lastE0 k l with hh
  have hpw0 : GrantsPW fun l => ((D.srcL a).grantsOf l ++ Xe l) ++ pay l :=
    hpw.perm fun l => by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  have hpw1 : GrantsPW fun l => ((D.srcL a).grantsOf l ++ Xe l) ++ [F (σ l)] :=
    grantsPW_replace hpw0 fun l => (hset l).symm
  have hpwh : GrantsPW h :=
    grantsPW_append_empties hpw1 fun l T hT => by
      unfold lastE0 at hT
      split_ifs at hT
      · rw [List.mem_singleton.mp hT]; exact e0_toSet
      · simp at hT
  -- the families
  set p0 : Fin k → List CakeSlot := fun t => [D.base t] with hp0
  set p1 : Fin k → List CakeSlot := fun t => if D.d = t then [] else [D.sg a t] with hp1
  set p2 : Fin k → List CakeSlot := fun t =>
    if UnpromT D.S t then [D.S.homeBackup (t, 0), D.S.homeBackup (t, 1)] else [] with hp2
  set p3 : Fin k → List CakeSlot := fun t => [D.wg a t] with hp3
  set p4 : Fin k → List CakeSlot := fun t => [F (σ t)] with hp4
  set pX : Fin k → List CakeSlot := fun t =>
    (if D.d = t then D.sg a t :: D.depX a else []) ++
      (if UnpromT D.S t then [] else [D.S.homeBackup (t, 0), D.S.homeBackup (t, 1)]) ++
      D.armsAt t ++ Xe t ++ lastE0 k t with hpX
  have hperm : ∀ t, (h t).Perm (p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ (p4 t ++ pX t))))) := by
    intro t
    have e3 := (D.srcL_grantsOf a t).trans
      (((D.fixG_perm a t).append_right (D.armsAt t)).append_right [D.wg a t])
    refine (((e3.append_right (Xe t)).append_right [F (σ t)]).append_right (lastE0 k t)).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [hp0, hp1, hp2, hp3, hp4, hpX]
    rcases em (D.d = t) with hd | hd <;> rcases em (UnpromT D.S t) with hu | hu
    · simp only [ite_eq_left hd, ite_eq_left hu, ← Multiset.coe_add, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
      abel
    · simp only [ite_eq_left hd, ite_eq_right hu, ← Multiset.coe_add, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
      abel
    · simp only [ite_eq_right hd, ite_eq_left hu, ← Multiset.coe_add, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
      abel
    · simp only [ite_eq_right hd, ite_eq_right hu, ← Multiset.coe_add, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
      abel
  have hR := hpwh.perm hperm
  obtain ⟨-, h1r, -⟩ := hR.split
  obtain ⟨-, h2r, -⟩ := h1r.split
  obtain ⟨-, h3r, -⟩ := h2r.split
  obtain ⟨-, h4r, -⟩ := h3r.split
  obtain ⟨-, hX, -⟩ := h4r.split
  have r0 : blockRuns blk p0 ≤ (Finset.univ.image blk).card := by
    have e : p0 = famGrants (fun p => D.base (σ.symm p)) σ ∅ := funext fun t =>
      (famGrants_base D.base t).symm
    have := blockRuns_famGrants_le hD.base blk σ hc ∅
    rw [e]; simpa using this
  have r1 : blockRuns blk p1 ≤ (Finset.univ.image blk).card + 1 := by
    have e : p1 = famGrants (skipFam (fun i => D.sg a (shellTitle D.d i)) (σ D.d)) σ
        {σ D.d} := by
      funext t
      rw [famGrants_shell (hk := hk) D.d (D.sg a) t]
      simp only [hp1, @eq_comm _ D.d t]
    have := blockRuns_famGrants_le (skipFam_consec hD.sg (σ D.d)) blk σ hc {σ D.d}
    rw [e]; simpa using this
  have r2 : blockRuns blk p2 ≤ (Finset.univ.image blk).card + (promTitles D.S).card := by
    have hU : ∀ t, TK.slotListSet (p2 t) =
        TK.slotListSet (famGrants (pairSlot D.S hD.Pk) σ ((promTitles D.S).image σ) t) := by
      intro t
      have hmem : σ t ∈ (promTitles D.S).image σ ↔ ¬ UnpromT D.S t := by
        simp [promTitles, σ]
      simp only [hp2, famGrants]
      by_cases hu : UnpromT D.S t
      · rw [ite_eq_left hu, ite_eq_right (fun h => (hmem.mp h) hu), TK.slotListSet_singleton,
          ← homes_pairSlot hD.adj hD.Pk hD.pos t]
        rw [TK.slotListSet_cons, TK.slotListSet_singleton]
        rw [hS.hUnpromotedEq _ hu.1, hS.hUnpromotedEq _ hu.2]
      · rw [ite_eq_right hu, ite_eq_left (hmem.mpr hu)]
    have e : blockRuns blk p2 =
        blockRuns blk (famGrants (pairSlot D.S hD.Pk) σ ((promTitles D.S).image σ)) :=
      blockRuns_congr blk fun b => by simp only [grantUnion, hU]
    have := blockRuns_famGrants_le (pairSlot_consec hD.adj hD.Pk hk) blk σ hc
      ((promTitles D.S).image σ)
    rw [e]
    exact this.trans (Nat.add_le_add_left Finset.card_image_le _)
  have r3 : blockRuns blk p3 ≤ (Finset.univ.image blk).card := by
    have e : p3 = famGrants (fun p => D.wg a (σ.symm p)) σ ∅ := funext fun t =>
      (famGrants_base (D.wg a) t).symm
    have := blockRuns_famGrants_le hD.wg blk σ hc ∅
    rw [e]; simpa using this
  have r4 : blockRuns blk p4 ≤ (Finset.univ.image blk).card := by
    have e : p4 = famGrants F σ ∅ := funext fun t => by simp [hp4, famGrants]
    have := blockRuns_famGrants_le hF blk σ hc ∅
    rw [e]; simpa using this
  have rX : blockRuns blk pX ≤ ∑ t, (pX t).length := blockRuns_le_length blk hX
  have hsX : ∑ t, (pX t).length ≤ 8 + D.lo.length + 2 * (promTitles D.S).card +
      2 * D.S.numForeground + ∑ t, (Xe t).length := by
    have e : ∀ t, (pX t).length = (if D.d = t then 7 + D.lo.length else 0) +
        (if UnpromT D.S t then 0 else 2) + (D.armsAt t).length + (Xe t).length +
        (lastE0 k t).length := by
      intro t
      simp only [hpX]
      by_cases hd : D.d = t <;> by_cases hu : UnpromT D.S t <;>
        simp [hd, hu, LD2.length_depX] <;> omega
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      LD2.sum_armsAt]
    have hp : ∑ t, (if UnpromT D.S t then 0 else 2) = 2 * (promTitles D.S).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
        mul_comm]
      rfl
    have := sum_lastE0 k
    omega
  have hprom := card_promTitles_le hS
  have hnf := nf_le_m hS
  have hlo := hD.lo
  have hruns : blockRuns blk h ≤ blockRuns blk p0 + (blockRuns blk p1 + (blockRuns blk p2 +
      (blockRuns blk p3 + (blockRuns blk p4 + blockRuns blk pX)))) := by
    rw [blockRuns_perm blk hperm]
    have a0 := blockRuns_append_le blk hR
    have a1 := blockRuns_append_le blk h1r
    have a2 := blockRuns_append_le blk h2r
    have a3 := blockRuns_append_le blk h3r
    have a4 := blockRuns_append_le blk h4r
    omega
  have hmain : DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) G rd blk h := by
    refine denseGrantsFrag2_last (fun t => (pX t).length) (fun l => ?_) ?_ hwt ?_
    · have hl : (h l).length = (p0 l).length + ((p1 l).length + ((p2 l).length +
          ((p3 l).length + ((p4 l).length + (pX l).length)))) := by
        have := (hperm l).length_eq
        simpa only [List.length_append] using this
      have hp1 : (p1 l).length ≤ 1 := by simp only [hp1]; split_ifs <;> simp
      have hp2 : (p2 l).length ≤ 2 := by simp only [hp2]; split_ifs <;> simp
      have hp0 : (p0 l).length = 1 := rfl
      have hp3 : (p3 l).length = 1 := rfl
      have hp4 : (p4 l).length = 1 := rfl
      omega
    · rw [← hm]; omega
    · have hB4 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 5 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [← hm]
      generalize Bmax K = Bm at hB4 ⊢
      omega
  refine frag2_of_equiv hmain (fun l => ?_) (fun l => ?_)
  · have h0 : TK.slotListSet (lastE0 k l) = ∅ := by
      unfold lastE0; split_ifs
      · rw [TK.slotListSet_singleton, e0_toSet]
      · rw [TK.slotListSet_nil]
    simp only [hh, TK.slotListSet_append, TK.slotListSet_singleton, h0, Set.union_empty, hset]
    ac_rfl
  · have h1 := hlen l
    simp only [hh, List.length_append, List.length_singleton]
    have h2 : (lastE0 k l).length = if (σ l).val = k - 1 then 1 else 0 := by
      unfold lastE0; split_ifs <;> simp
    omega

end FragMain
/-! ## Part 18: The leaves of the calibrated exits -/

section CalLeaves

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2
open OracleEncBotAuditV2 OracleDenseBlockPrelim OracleDenseH1Recut OracleDenseFinePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The empty payment is a family in any order. -/
lemma payFam_nil (hk : 1 ≤ k) (pos : Fin k → Fin k) : PayFam hk pos fun _ => [] :=
  ⟨e0, fun _ => e0, consec_e0 hk, fun _ => by rw [TK.slotListSet_nil, e0_toSet],
    fun _ => by simp⟩

/-- **The block-run bound of a layout's grants with one payment**, as a property of an outcome. -/
lemma fragOK_lay (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hk : 1 ≤ k) {B : EntranceBank n (Fin k)} {D : LD2 k} (hS : PreparedStockValid B V D.P D.S)
    (hm : D.P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K))
    {a : Fin 2} (hD : D.RunOK hk a) {pay Xe : Fin k → List CakeSlot}
    (hpay : PayFam hk (stockOrder k) pay) (hXe : ∑ l, (Xe l).length ≤ 100)
    {out : EnclosedLevelOutcome k}
    (hg : outGrants out = fun l => (D.srcL a).grantsOf l ++ (pay l ++ Xe l)) :
    FragOK K inp out := by
  intro β _ blk hpw hc hB
  unfold DenseOutFrag2
  rw [hg] at hpw ⊢
  have hwt := sum_wt_le_budget hinp
  rw [hj, Nat.add_sub_cancel] at hwt
  rw [hj]
  exact frag2_layPay hB hc hwt hk hS hm hD hpay hXe hpw

/-- The shape of a leaf of a layout payment: a short chart, and the saved grants or the holdings
with one family in the stock's order. -/
def PayLeaf (L : PayLayout k) (out : EnclosedLevelOutcome k) : Prop :=
  ExitShape out ∧ (outGrants out = L.acct.grants ∨
    ∃ pay, PayFam L.hk (stockOrder k) pay ∧ outGrants out = fun l => L.hold l ++ pay l)

variable (inp) in
/-- **Every leaf of a payment from one slot in the stock's order has the shape `PayLeaf`.** -/
lemma payStock_leaves (L : PayLayout k) (pl : LPlan k) (hothers : L.others = [])
    (hE : L.acct.E.length = 1) : OracleEncBotAuditV2.AllLeaves (PayLeaf L) (payStock inp L pl) := by
  classical
  unfold payStock payLayout
  rw [hothers]
  refine OracleEncBotAuditV2.AllLeaves.map (OracleEncBotComplete.allLeaves_of_leaves (leaves_and
    (leaves_payOneSlot L.hk inp.reader L.run L.bankVal L.runRef inp.G pl.p inp.r_ref
      (stockOrder k).symm pl.h _)
    (OracleDenseNarrowPay.leaves_payClosedComparisonsSlot L.hk inp.reader L.run [] L.bankVal
      L.runRef inp.G pl.p inp.r_ref (stockOrder k).symm pl.h _))) ?_
  intro out ⟨h1, h2⟩
  cases out with
  | verified grants tail ogv tv =>
    have hfam : PayFam L.hk (stockOrder k) grants := by
      have : PayFam L.hk (stockOrder k).symm.symm grants := h1
      rwa [Equiv.symm_symm] at this
    simp only
    split_ifs
    · exact ⟨exitShape_continued _ _ _ _ _, Or.inr ⟨grants, hfam, rfl⟩⟩
    · exact ⟨exitShape_div (by simp), Or.inr ⟨grants, hfam, rfl⟩⟩
  | discrepant piece pv i₁ i₂ =>
    simp only
    refine ⟨exitShape_div ?_, Or.inl rfl⟩
    have hp : piece.length ≤ 0 + 2 := h2
    refine (OracleEncBotComplete.length_buildIndicatorUnspent_le _ _ _ _).trans ?_
    rw [hE, mul_one]
    calc 3 ^ piece.length ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 10 := by norm_num

/-- A leaf of a payment of layout `a` of `D'`, with the saved grants of `D`, has the block-run
bound. -/
lemma fragOK_payLeaf (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hk : 1 ≤ k) (hk0 : 0 < k) {B : EntranceBank n (Fin k)} {D D' : LD2 k}
    (hS : PreparedStockValid B V D.P D.S) (hS' : PreparedStockValid B V D'.P D'.S)
    (hm : D.P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K))
    (hm' : D'.P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K))
    {a : Fin 2} (hD : D.RunOK hk a) (hD' : D'.RunOK hk a) {M : Fin k ≃ Fin k} {c : Fin k → ℝ}
    {out : EnclosedLevelOutcome k} (hout : PayLeaf (payLay2 inp hk0 D D' a M c) out) :
    ExitShape out ∧ FragOK K inp out := by
  refine ⟨hout.1, ?_⟩
  rcases hout.2 with hg | ⟨pay, hpay, hg⟩
  · refine fragOK_lay hinp hj hk hS hm hD (payFam_nil hk _) (Xe := fun _ => []) (by simp) ?_
    rw [hg]
    funext l
    simp [payLay2, savedAcct2]
  · refine fragOK_lay hinp hj hk hS' hm' hD' hpay (Xe := fun _ => []) (by simp) ?_
    rw [hg]
    funext l
    simp [payLay2]

end CalLeaves
section CalLeaves2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2
open OracleEncBotAuditV2 OracleDenseBlockPrelim OracleDenseH1Recut OracleDenseFinePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

variable (inp) in
/-- **The cut facts of the layouts that the run count needs**: the stock's local slots are
consecutive in the stock's order, and the bases, the shells (depot first) and the working slots are
cut consecutively in the stock's order. -/
structure LayRun (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (base : Fin k → CakeSlot) (sg g : Fin 2 → Fin k → CakeSlot) : Prop where
  Pk : P.k = k
  pos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ)
  adj : LocAdj S
  base : IsConsecutiveShellPartition hk (atom S .baseR) fun p => base ((stockOrder k).symm p)
  sg : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => sg a (shellTitle inp.depot i)
  wg : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (wI a)))
    fun p => g a ((stockOrder k).symm p)

lemma runOK_layE {hk : 1 ≤ k} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {base : Fin k → CakeSlot} {sg g : Fin 2 → Fin k → CakeSlot} (h : LayRun inp hk S base sg g)
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V P S)
    (front : Fin S.numForeground → Fin k) (e : Fin S.numForeground → Bool) (a : Fin 2) :
    (layE inp S front base sg g e).RunOK hk a :=
  ⟨h.Pk, h.pos, h.adj, h.base, h.sg a, h.wg a, loV2_length hS h.adj inp.W_slot⟩

/-- **Every leaf of the calibrated exit has a short chart and the block-run bound.** -/
theorem calExit2_leaves (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V P S)
    (hm : P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K))
    {base : Fin k → CakeSlot} {sg g : Fin 2 → Fin k → CakeSlot} (hL : LayRun inp hk S base sg g)
    (front : Fin S.numForeground → Fin k) (e₀ : Fin S.numForeground → Bool)
    (A : Fin 2 → Fin k → Fin k → ℝ) (M : Fin 2 → Fin k ≃ Fin k)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) (c : Fin k → ℝ) (Dset1 : Finset (Fin k × Fin k))
    (win : Option (WinW k)) :
    OracleEncBotAuditV2.AllLeaves (fun out => ExitShape out ∧ FragOK K inp out)
      (calExit2 inp S (layE inp S front base sg g e₀) A M fg c front Dset1 win) := by
  classical
  have hR := runOK_layE hL hS
  unfold calExit2
  split
  · unfold compExit2
    split_ifs with h
    · exact OracleEncBotAuditV2.AllLeaves.mono (payStock_leaves inp _ _ rfl rfl) fun out hout =>
        fragOK_payLeaf hinp hj hk h.1 hS hS hm hm (hR _ _ 0) (hR _ _ 0) hout
    · exact .pure ⟨exitShape_completed _ _, fragOK_dummy⟩
  · unfold nullExit2
    split_ifs
    · refine .pure ⟨exitShape_completed _ _, fragOK_lay hinp hj hk hS hm (hR front e₀ 0)
        (payFam_nil hk _) (Xe := fun t => if t = inp.depot then [S.C0] else []) ?_ ?_⟩
      · have : ∀ t, (if t = inp.depot then [S.C0] else []).length =
            if inp.depot = t then 1 else 0 := by
          intro t; by_cases h : t = inp.depot
          · subst h; simp
          · simp [h, Ne.symm h]
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        norm_num
      · funext t
        simp only [outGrants, List.nil_append]
        rfl
    · refine .pure ⟨exitShape_div (by simp [savedAcct2]), fragOK_lay hinp hj hk hS hm
        (hR front e₀ 0) (payFam_nil hk _) (Xe := fun _ => []) (by simp) ?_⟩
      funext t
      simp [outGrants, savedAcct2]
  · split_ifs
    · unfold fineExit2
      split_ifs with h
      · exact OracleEncBotAuditV2.AllLeaves.mono (payStock_leaves inp _ _ rfl rfl)
          fun out hout =>
            fragOK_payLeaf hinp hj hk h.1 hS hS hm hm (hR _ _ 1) (hR _ _ 1) hout
      · exact .pure ⟨exitShape_completed _ _, fragOK_dummy⟩
    · exact .pure ⟨exitShape_completed _ _, fragOK_dummy⟩
  · exact .pure ⟨exitShape_completed _ _, fragOK_dummy⟩

end CalLeaves2
/-! ## Part 19: The window witnesses and the fine batch of the hand-off -/

section WinFacts

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The reference value of a special slot is `F σ_r(W)`. -/
lemma sp_val (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (i : Fin 8) :
    (V (refR inp)).val (atom S (.sp i)).toSet = P.F * sv inp.r_ref := by
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
  rw [show (V (refR inp)).val (atom S (.sp i)).toSet =
      (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
        (atom S (.sp i)).toSet * sv inp.r_ref by
    rw [OracleEncBotStep1.stockBank_normVal hpos, div_mul_cancel₀ _ (hpos _).ne']; rfl]
  show (OracleEncBotStep1.stockBank inp inp.W_slot sv).normVal V inp.r_ref
    (S.specialSlots.slotAt i).toSet * sv inp.r_ref = _
  rw [hr, ← hPr, hS.hPubRef r]

lemma sp_nonempty (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (i : Fin 8) : (atom S (.sp i)).toSet.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  have h := sp_val hpos hS hPr i
  rw [he, CakeValuation.val_empty] at h
  have := mul_pos P.hF_pos (hpos inp.r_ref)
  linarith

/-- The reference value of the calibration prefix is positive once the calibration of fine stock
passed. -/
lemma HZ_pos (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    (hfc : FineCal S zc) : 0 < HZ inp sv zc := by
  obtain ⟨hfine, -⟩ := hfc
  obtain ⟨-, hbpos⟩ := kind_of_layCase_fine hfine
  obtain ⟨hok, hsome⟩ := hzc.1 hfine
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨-, hzv, -, -, hcle, -, -⟩ := hok.2.2 res (by rw [hres]; rfl)
  have hHZ : HZ inp sv zc = inp.mval V inp.r_ref res.Z.toSet := by
    unfold HZ; rw [hres]; simp only
    rw [hzv, raw_of_norm hpos]
  rw [hHZ]
  have := hcle inp.r_ref (Finset.mem_univ _)
  have hb := hbpos inp.r_ref
  rw [raw_of_norm (V := V) (inp := inp) hpos inp.r_ref res.Z.toSet]
  exact mul_pos (lt_of_lt_of_le hb this) (hpos _)

lemma gN_pos (hk : 1 ≤ k) (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : CalPost V inp sv S zc) (hfc : FineCal S zc) : 0 < gN inp sv P zc := by
  unfold gN
  have := HZ_pos hpos hzc hfc
  have := uW_pos hk
  have := mul_pos P.hF_pos (hpos inp.r_ref)
  positivity

variable (inp) in
/-- A failed low-window check always returns a witness. -/
lemma leaves_lowStage {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) :
    OracleDenseNarrowPay.Leaves (fun w => (FineCal S zc ∧ ∃ s, LowBad inp sv S zc FR1 s) →
      w ≠ none) (lowStage inp sv S zc FR1) := by
  classical
  unfold lowStage
  split_ifs with h
  · exact (OracleDenseNarrowPay.Leaves.triv _).map fun _ _ _ => Option.some_ne_none _
  · exact .pure fun hc => absurd hc h

variable (inp) in
/-- The high-window stage returns a witness exactly when some designated edge is bad. -/
lemma leaves_hiStage (D : LD2 k) (R : Fin 2 → DRec k) (FR : Fin 2 → FaceRec D.S.numForeground k)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (A : Fin 2 → Fin k → Fin k → ℝ) (Dset : Finset (Fin k × Fin k)) :
    OracleDenseNarrowPay.Leaves (fun whi =>
      (whi ≠ none → ∃ x, HiBad inp sv D.S A (Mlay inp sv D R FR) Dset x) ∧
      ((∃ x, HiBad inp sv D.S A (Mlay inp sv D R FR) Dset x) → whi ≠ none))
      (hiStage inp sv D R FR zc A Dset) := by
  classical
  unfold hiStage
  split_ifs with h
  · exact (OracleDenseNarrowPay.Leaves.triv _).map fun _ _ =>
      ⟨fun _ => h, fun _ => Option.some_ne_none _⟩
  · exact .pure ⟨fun hn => absurd rfl hn, fun hc => absurd hc h⟩

/-- A nonempty fine batch comes from passed low-window checks and Lemma C.1. -/
lemma batchV2_cond {hk : 1 ≤ k} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {FR1 : FaceRec S.numForeground k} {R1 : DRec k}
    (h : (batchV2 inp hk sv S zc FR1 R1).Nonempty) :
    FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e := by
  classical
  unfold batchV2 at h
  split_ifs at h with hc
  · exact hc
  · simp at h

/-- **The fine batch** (Lemma C.1 on the reference model of layout `1`): it is a nonempty set of
edges, and its deletion is an ordinary-batch event at the last scale or splits the graph. -/
theorem fine_batch (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPm : P.m = OracleEncBotFull.mH K) (hne : S.kind ≠ .equal)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {FR1 : FaceRec S.numForeground k} {R1 : DRec k}
    (hcond : FinePass inp sv S zc FR1 ∧ ∃ hM : inp.G.perfectMatchings.Nonempty, ∃ e,
      C1Good inp hk hM sv S zc FR1 R1 e) :
    (batchV2 inp hk sv S zc FR1 R1).Nonempty ∧ batchV2 inp hk sv S zc FR1 R1 ⊆ inp.G.edges ∧
      Progress inp ⟨inp.G.edges \ batchV2 inp hk sv S zc FR1 R1⟩ := by
  classical
  set e := hcond.2.2.choose with he
  have hb : batchV2 inp hk sv S zc FR1 R1 = deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
      (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
      (fun s => !e s) := by
    unfold batchV2
    rw [ite_eq_left hcond]
    congr 2
    funext s
    unfold orientV2
    rw [dite_eq_left hcond]
  obtain ⟨M, -, hdel, hcount⟩ := hcond.2.2.choose_spec
  rw [hb]
  set D := deletedFrontEdges inp.G (bitsN inp sv S zc FR1)
    (@compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc))
    (fun s => !e s) with hD
  have hDG : D ⊆ inp.G.edges := by
    intro x hx; rw [hD, deletedFrontEdges] at hx; exact (Finset.mem_filter.mp hx).1
  have hnf : GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ S.numForeground := by
    rw [(hS.hNonemptyCutoff hne).2.2.1, hPm]; exact le_rfl
  have hGeq : (⟨inp.G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)) =
      inp.G.filterEdges fun x => x ∉ D := by
    unfold BipOpenGraph.filterEdges
    rw [Finset.sdiff_eq_filter]
  have hDne : D.Nonempty := by
    rcases hcount with hcard | hdiv
    · have h1 := OracleEncBotFull.one_le_mH (hk.trans hinp.k_le)
      unfold OracleEncBotFull.mH at h1
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le h1 (hnf.trans hcard)
    · by_contra hD0
      rw [Finset.not_nonempty_iff_eq_empty] at hD0
      apply hdiv.not_connected
      have hG0 : (inp.G.filterEdges fun x => x ∉ D) = inp.G := by
        cases hG : inp.G with
        | mk edges =>
          simp only [BipOpenGraph.filterEdges, hD0, Finset.notMem_empty, not_false_eq_true,
            Finset.filter_true_of_mem, implies_true]
      rw [hG0]
      exact hinp.elementary.1
  refine ⟨hDne, hDG, ?_⟩
  rcases hcount with hcard | hdiv
  · left
    refine ⟨GlobalComplexity.levelsH K + 1, hj.ge, ?_⟩
    exact OracleEncBotFull.privateDepot_batch_event TK.c_sp_trial hj hpub
      (z := zN inp sv S FR1) (fun a b hab s => zN_cls S FR1 hab s) M hDG
      (fun x hx => (hdel x hx).2) (hnf.trans hcard)
      (fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx)
  · right
    intro hel
    rw [hGeq] at hel
    exact hdiv.not_connected hel.1

end WinFacts
section WinOK

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma low_num (hk : 1 ≤ k) : 100 * ypow k 1328 < ypow k 498 / 8 := by
  have e1 : ypow k 1328 ≤ ypow k 499 := ypow_anti hk (by norm_num)
  have e2 : ypow k 499 ≤ ypow k 498 / 1000 := ypow_succ_le hk 498
  have h0 := ypow_pos hk 498
  linarith

lemma hi_num (hk : 1 ≤ k) :
    100 * ypow k 1328 < lamH k / (32 * (6 * (13 + 4 * (k : ℝ)) + 4)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold lamH uW
  rw [div_div, lt_div_iff₀ (by positivity)]
  have e : (k : ℝ) ^ 3 * ypow k 1328 = (1 / 1000) ^ 3 * ypow k 1325 := kpow_ypow hk (by norm_num)
  have e2 : ypow k 1325 ≤ ypow k 505 := ypow_anti hk (by norm_num)
  have e3 : ypow k 505 ≤ ypow k 504 / 1000 := ypow_succ_le hk 504
  have h0 := (ypow_pos hk 1325).le
  have h1 := (ypow_pos hk 1328).le
  have hb : 100 * ypow k 1328 * (2 * (k : ℝ) ^ 2 * (32 * (6 * (13 + 4 * (k : ℝ)) + 4))) ≤
      100 * 64 * 106 * ((k : ℝ) ^ 3 * ypow k 1328) := by
    have : (k : ℝ) ^ 2 * (82 + 24 * k) ≤ 106 * (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  have := ypow_pos hk 504
  nlinarith

/-- The host index of a high-window host. -/
lemma hostIdx (D : LD2 k) {H : CakeSlot} (hH : H ∈ [D.spare 1, D.Wa 1, atom D.S (.sp 7)]) :
    ∃ x ∈ [LD.spI 1, wI 1, (7 : Fin 8)], H = atom D.S (.sp x) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hH
  rcases hH with rfl | rfl | rfl
  · exact ⟨LD.spI 1, by simp, rfl⟩
  · exact ⟨wI 1, by simp, rfl⟩
  · exact ⟨7, by simp, rfl⟩

lemma hostsOf_spec (D : LD2 k) {X Y : CakeSlot} (h : ∃ xy, HostsOK D X Y xy) :
    HostsOK D X Y (hostsOf D X Y) := by
  classical
  unfold hostsOf
  rw [dite_eq_left h]
  exact h.choose_spec

lemma hosts_parkI (x : Fin 8) (hx : x ∈ [LD.spI 1, wI 1, (7 : Fin 8)]) : x ∈ LD2.parkI 0 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

/-- **The window witness of the hand-off has the shape the table needs.** -/
theorem win_ok_of (hk : 1 ≤ k) (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hPq : P.q = OracleLastStep1.lastQ k)
    {front : Fin S.numForeground → Fin k} {base : Fin k → CakeSlot}
    {sg g : Fin 2 → Fin k → CakeSlot} {e : Fin S.numForeground → Bool}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    {FR : Fin 2 → FaceRec S.numForeground k} {R : Fin 2 → DRec k}
    {A : Fin 2 → Fin k → Fin k → ℝ} {wlow : Option (WinW k)}
    {whi : Option (CakeSlot × CakeSlot × ℝ × Fin k)}
    (hlow : LowPost V inp sv S zc (FR 1) wlow)
    (hhi : HiPost V inp sv (layE inp S front base sg g e) R FR A
      (DsetV2 inp hk sv S zc (FR 1) (R 1) 1) whi)
    (hhiL : whi ≠ none → ∃ x, HiBad inp sv S A (Mlay inp sv (layE inp S front base sg g e) R FR)
      (DsetV2 inp hk sv S zc (FR 1) (R 1) 1) x) :
    ∀ w, winOf (layE inp S front base sg g e) wlow whi = some w → layCase S = .fine ∧
      w.2.1 ∈ LD2.parkI 0 ∧ w.2.2.1 ∈ LD2.parkI 0 ∧
      w.2.1 ≠ w.2.2.1 ∧ w.2.2.2.1.toSet ⊆ (atom S (.sp w.2.1)).toSet ∧
      w.2.2.2.2.1.toSet ⊆ (atom S (.sp w.2.2.1)).toSet ∧
      inp.mval V inp.r_ref w.2.2.2.1.toSet = inp.mval V inp.r_ref w.2.2.2.2.1.toSet ∧
      w.2.2.2.2.2 = |inp.mval V w.1 w.2.2.2.1.toSet - inp.mval V w.1 w.2.2.2.2.1.toSet| ∧
      100 * ypow k 1328 * (S.bVal w.1 * sv w.1) < w.2.2.2.2.2 := by
  intro w hw
  cases hwl : wlow with
  | some w0 =>
    rw [hwl] at hw hlow
    simp only [winOf, Option.some.injEq] at hw
    subst hw
    obtain ⟨hfc, h1, h2, hX, hY, hr, hv, hb⟩ := hlow.2 w0 rfl
    have hfine := hfc.1
    have hbp := (kind_of_layCase_fine hfine).2 w0.1
    have hc := mul_pos hbp (hpos w0.1)
    refine ⟨hfine, ?_, ?_, ?_, ?_, ?_, hr, hv, ?_⟩
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h1, h2]; decide
    · rw [h1]; exact hX
    · rw [h2]; exact hY
    · rw [hPq, lastQ_eq] at hb
      have := low_num hk
      have e : ypow k 498 * (S.bVal w0.1 * sv w0.1) / 8 = ypow k 498 / 8 * (S.bVal w0.1 * sv w0.1) :=
        by ring
      rw [e] at hb
      nlinarith
  | none =>
    rw [hwl] at hw
    cases hwh : whi with
    | none => rw [hwh] at hw; simp [winOf] at hw
    | some w1 =>
      rw [hwh] at hw hhi hhiL
      simp only [winOf, Option.map_some, Option.some.injEq] at hw
      subst hw
      obtain ⟨⟨H₁, hH₁, H₂, hH₂, hd, hX, hY⟩, hr, hv, hb⟩ := hhi.2 w1 rfl
      obtain ⟨x, hxD⟩ := hhiL (Option.some_ne_none _)
      have hcond := batchV2_cond ⟨x, hxD.1⟩
      have hfine := hcond.1.1.1
      have hex : ∃ xy, HostsOK (layE inp S front base sg g e) w1.1 w1.2.1 xy := by
        obtain ⟨x, hx, rfl⟩ := hostIdx _ hH₁
        obtain ⟨y, hy, rfl⟩ := hostIdx _ hH₂
        refine ⟨(x, y), hx, hy, ?_, hX, hY⟩
        rintro (rfl : x = y)
        obtain ⟨z, hz⟩ := sp_nonempty hpos hS hPr x
        exact Set.disjoint_left.mp hd hz hz
      obtain ⟨hx, hy, hxy, hX', hY'⟩ := hostsOf_spec _ hex
      have hbp := (kind_of_layCase_fine hfine).2 w1.2.2.2
      have hc := mul_pos hbp (hpos w1.2.2.2)
      refine ⟨hfine, hosts_parkI _ hx, hosts_parkI _ hy, hxy, hX', hY', hr, hv, ?_⟩
      have := hi_num hk
      have e : lamH k * (S.bVal w1.2.2.2 * sv w1.2.2.2) / (32 * (6 * (13 + 4 * (k : ℝ)) + 4)) =
          lamH k / (32 * (6 * (13 + 4 * (k : ℝ)) + 4)) * (S.bVal w1.2.2.2 * sv w1.2.2.2) := by ring
      have hb' : lamH k / (32 * (6 * (13 + 4 * (k : ℝ)) + 4)) * (S.bVal w1.2.2.2 * sv w1.2.2.2) ≤
          w1.2.2.1 := by rw [← e]; exact hb
      show 100 * ypow k 1328 * (S.bVal w1.2.2.2 * sv w1.2.2.2) < w1.2.2.1
      nlinarith

/-- **The fine calibrated exit has its batch** whenever no window witness exists. -/
theorem fine_ok_of (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hj₀ : j₀ < inp.j) (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref) (hPm : P.m = OracleEncBotFull.mH K)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    {FR : Fin 2 → FaceRec S.numForeground k}
    (hF1 : FaceOK inp V (atom S (.sp (wI 1))) (capF P) sv fg (FR 1).1 (FR 1).2)
    {R : Fin 2 → DRec k} {front : Fin S.numForeground → Fin k} {base : Fin k → CakeSlot}
    {sg g : Fin 2 → Fin k → CakeSlot} {e : Fin S.numForeground → Bool}
    {A : Fin 2 → Fin k → Fin k → ℝ}
    {wlow : Option (WinW k)} {whi : Option (CakeSlot × CakeSlot × ℝ × Fin k)}
    (hlowL : (FineCal S zc ∧ ∃ s, LowBad inp sv S zc (FR 1) s) → wlow ≠ none)
    (hhiL : (∃ x, HiBad inp sv S A (Mlay inp sv (layE inp S front base sg g e) R FR)
      (DsetV2 inp hk sv S zc (FR 1) (R 1) 1) x) → whi ≠ none) :
    layCase S = .fine → calPassedOf zc.2 = true →
      winOf (layE inp S front base sg g e) wlow whi = none →
      (DsetV2 inp hk sv S zc (FR 1) (R 1) 1).Nonempty ∧
      DsetV2 inp hk sv S zc (FR 1) (R 1) 1 ⊆ inp.G.edges ∧
      Progress inp ⟨inp.G.edges \ DsetV2 inp hk sv S zc (FR 1) (R 1) 1⟩ ∧
      ∀ x, ¬ HiBad inp sv S A (Mlay inp sv (layE inp S front base sg g e) R FR)
        (DsetV2 inp hk sv S zc (FR 1) (R 1) 1) x := by
  intro hfine hcal hw
  have hfc : FineCal S zc := ⟨hfine, hcal⟩
  have hwl : wlow = none := by
    cases h : wlow with
    | none => rfl
    | some w => rw [h] at hw; simp [winOf] at hw
  have hwh : whi = none := by
    rw [hwl] at hw
    cases h : whi with
    | none => rfl
    | some w => rw [h] at hw; simp [winOf] at hw
  have hpass : FinePass inp sv S zc (FR 1) :=
    ⟨hfc, fun s hs => hlowL ⟨hfc, s, hs⟩ hwl⟩
  have hg := gN_pos hk hpos hzc hfc
  have hcond := (orientV2_good hinp hj₀ hk hpos hsv hS hPr hfg hF1 hpass hg (R 1)).1
  have hne : S.kind ≠ .equal := by rw [(kind_of_layCase_fine hfine).1]; simp
  obtain ⟨h1, h2, h3⟩ := fine_batch hinp hj hpub hk hS hPm hne hcond
  exact ⟨h1, h2, h3, fun x hx => hhiL ⟨x, hx⟩ hwh⟩

end WinOK
/-! ## Part 20: Preparing the composition -/

section CompPrep

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The arms at a title do not depend on the orientation**: each pair has one arm at its front and
one at the depot. -/
lemma armCnt_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg : Fin 2 → Fin k → CakeSlot) (e : Fin S.numForeground → Bool) (t : Fin k) :
    (Finset.univ.filter fun s => (layE inp S front base sg wg e).sP s = t).card +
      (Finset.univ.filter fun s => (layE inp S front base sg wg e).sQ s = t).card =
    (Finset.univ.filter fun _ : Fin S.numForeground => inp.depot = t).card +
      (Finset.univ.filter fun s => front s = t).card := by
  classical
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  show ((if (if e s then front s else inp.depot) = t then 1 else 0) +
      (if (if e s then inp.depot else front s) = t then 1 else 0)) = _
  rcases Bool.eq_false_or_eq_true (e s) with h | h <;> simp [h, add_comm]

lemma nArm_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base base' : Fin k → CakeSlot)
    (sg sg' wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool) (t : Fin k) :
    nArm (layE inp S front base sg wg e) t = nArm (layE inp S front base' sg' wg' e') t := by
  unfold nArm
  rw [armCnt_layE, armCnt_layE]

lemma Xarm_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base base' : Fin k → CakeSlot)
    (sg sg' wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool)
    (sv : Fin k → ℝ) :
    Xarm (layE inp S front base sg wg e) sv = Xarm (layE inp S front base' sg' wg' e') sv := by
  funext r l
  unfold Xarm
  rw [nArm_layE S front base base' sg sg' wg wg' e e' l]
  rfl

lemma oMass_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg : Fin 2 → Fin k → CakeSlot) (e : Fin S.numForeground → Bool) (F φ : ℝ) (d t : Fin k) :
    oMass F φ (layE inp S front base sg wg e).sP (layE inp S front base sg wg e).sQ d t =
      oMass F φ (fun _ => inp.depot) front d t := by
  unfold oMass
  have h := armCnt_layE (inp := inp) S front base sg wg e t
  have h' : (((Finset.univ.filter fun s => (layE inp S front base sg wg e).sP s = t).card : ℝ) +
      ((Finset.univ.filter fun s => (layE inp S front base sg wg e).sQ s = t).card : ℝ)) =
      ((Finset.univ.filter fun _ : Fin S.numForeground => inp.depot = t).card : ℝ) +
        ((Finset.univ.filter fun s => front s = t).card : ℝ) := by exact_mod_cast h
  rw [h']

lemma baseFracD_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg : Fin 2 → Fin k → CakeSlot) (e : Fin S.numForeground → Bool) (F φ vR : ℝ)
    (d t : Fin k) :
    baseFracD F φ vR (layE inp S front base sg wg e).sP (layE inp S front base sg wg e).sQ d t =
      baseFracD F φ vR (fun _ => inp.depot) front d t := by
  unfold baseFracD
  simp only [oMass_layE]

/-- The fixed holdings do not depend on the fronts, the grants of the working slots or the
orientation. -/
lemma fixG_layE' {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front front' : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool) :
    (layE inp S front base sg wg e).fixG = (layE inp S front' base sg wg' e').fixG := rfl

lemma fixPost_layE {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front front' : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool)
    {pv : Fin k × CakeSlot → ℝ} (h : FixPost2 V inp sv (layE inp S front base sg wg e) pv) :
    FixPost2 V inp sv (layE inp S front' base sg wg' e') pv := h

lemma passFix_layE {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front front' : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool) {a : Fin 2}
    (h : PassFix2 V inp sv (layE inp S front base sg wg e) a) :
    PassFix2 V inp sv (layE inp S front' base sg wg' e') a := h

lemma pvOf2_layE {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (front front' : Fin S.numForeground → Fin k) (base : Fin k → CakeSlot)
    (sg wg wg' : Fin 2 → Fin k → CakeSlot) (e e' : Fin S.numForeground → Bool) :
    pvOf2 (layE inp S front base sg wg e) = pvOf2 (layE inp S front' base sg wg' e') := rfl

lemma length_fixG2 (D : LD2 k) (a : Fin 2) (t : Fin k) :
    (D.fixG a t).length = 4 + (if D.d = t then 6 + D.lo.length else 0) := by
  have h := (D.fixG_perm a t).length_eq
  rw [h]
  by_cases hd : D.d = t
  · simp [hd, LD2.length_depX]; omega
  · simp [hd]

lemma fixKeys2_length_eq (D : LD2 k) (a : Fin 2) :
    (fixKeys2 inp D a).length =
      ∑ t, ((OracleDensePrelim.readerReps inp t).card + 1) * (D.fixG a t).length := by
  classical
  unfold fixKeys2
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [List.length_flatMap]
  simp [List.sum_replicate, Finset.length_toList]
  ring

/-- **The reading cost of the fixed pieces of a layout**: `O(k + |active| + m)`, since the depot
has one incoming class. -/
theorem fixKeys2_le (hinp : inp.Valid j₀ V) (hj₀ : j₀ < inp.j) (D : LD2 k) (hd : D.d = inp.depot)
    (a : Fin 2) :
    (fixKeys2 inp D a).length ≤ 8 * k + 4 * inp.activeEdges.card + 2 * (6 + D.lo.length) := by
  classical
  rw [fixKeys2_length_eq]
  simp only [length_fixG2, hd]
  have hsum := OracleDensePrelim.sum_readerReps_le (inp := inp)
  have hdep := readerReps_depot_le hinp hj₀
  have e : ∀ t, ((OracleDensePrelim.readerReps inp t).card + 1) *
      (4 + (if inp.depot = t then 6 + D.lo.length else 0)) =
      4 * ((OracleDensePrelim.readerReps inp t).card + 1) +
        (if inp.depot = t then ((OracleDensePrelim.readerReps inp t).card + 1) *
          (6 + D.lo.length) else 0) := by
    intro t
    by_cases h : inp.depot = t
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∑ t, 4 * ((OracleDensePrelim.readerReps inp t).card + 1) ≤
      4 * (2 * k + inp.activeEdges.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have h3 : ((OracleDensePrelim.readerReps inp inp.depot).card + 1) * (6 + D.lo.length) ≤
      2 * (6 + D.lo.length) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The fixed pieces lie in the working slot. -/
lemma fixG2_sub {sv : Fin k → ℝ} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hadj : LocAdj S) {front : Fin S.numForeground → Fin k} {base : Fin k → CakeSlot}
    {sg wg : Fin 2 → Fin k → CakeSlot} {e : Fin S.numForeground → Bool}
    (hbase : OracleLastEnclosed.IsGrantPartition (atom S .baseR) base)
    (hsg : ∀ a, OracleLastEnclosed.IsGrantPartition (atom S (.sp (tI a))) (sg a))
    (a : Fin 2) (t : Fin k) :
    ∀ X ∈ (layE inp S front base sg wg e).fixG a t, X.toSet ⊆ inp.W_slot.toSet := by
  intro X hX
  have hW : ∀ x, (atom S x).toSet ⊆ inp.W_slot.toSet := fun x => atom_sub hS x
  have hm := ((layE inp S front base sg wg e).fixG_perm a t).subset hX
  simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | hm
  · exact (hbase.1 t).trans (hW _)
  · exact ((hsg a).1 t).trans (hW _)
  · exact hW (.home t 0)
  · exact hW (.home t 1)
  · split_ifs at hm
    · simp only [LD2.depX, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with ((h | h | h | h) | hm) | (h | h)
      · rw [h]; exact hW _
      · rw [h]; exact hW _
      · rw [h]; exact hW _
      · rw [h]; exact hW _
      · exact (OracleDenseC2Prelim.mem_slotListSet hm).trans (loV2_sub hS hadj inp.W_slot)
      · rw [h]; exact hW _
      · rw [h]; exact hW _
    · simp at hm

end CompPrep
/-! ### Early outcomes without grants -/

section DOutSec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- An early outcome that holds no grants: a discrepancy or the empty completion. -/
def DOut (o : EnclosedLevelOutcome k) : Prop :=
  (∃ D i₁ i₂, o = .discrepancy D i₁ i₂) ∨ o = .completed (fun _ => []) (Equiv.refl _)

/-- A stage result whose early outcome holds no grants. -/
def DLeaf {α : Type} (r : Except (EnclosedLevelOutcome k) α) : Prop :=
  ∀ o, r = .error o → DOut o

lemma exitOK_of_dout {C_w : ℝ} {o : EnclosedLevelOutcome k} (h : o.Sem C_w V inp)
    (hd : DOut o) : ExitOK C_w V inp o := by
  rcases hd with ⟨D, i₁, i₂, rfl⟩ | rfl
  · exact exitOK_disc h
  · exact exitOK_dummy h

/-- A stage whose early outcomes are verified and hold no grants meets `ExitOK`. -/
lemma specD_exitOK {C_w : ℝ} {α : Type} {PA : α → Prop} {q : ℕ} {t : ExD n k α}
    (h : SpecDep V (fun r m => m ≤ q ∧ PostD (fun o => o.Sem C_w V inp) PA r) t)
    (hl : OracleEncBotAuditV2.AllLeaves DLeaf t) :
    SpecDep V (fun r m => m ≤ q ∧ PostD (ExitOK C_w V inp) PA r) t :=
  (OracleEncBotAuditV2.specDep_and_leaves h hl).mono fun r m ⟨⟨hm, hp⟩, hd⟩ => ⟨hm, by
    cases r with
    | error o => exact exitOK_of_dout hp (hd o rfl)
    | ok a => exact hp⟩

variable (inp) in
lemma fixStage2_dleaf (sv : Fin k → ℝ) (D : LD2 k) :
    OracleEncBotAuditV2.AllLeaves DLeaf (fixStage2 inp sv D) := by
  classical
  unfold fixStage2
  refine OracleEncBotAuditV2.AllLeaves.map' _ fun pv => ?_
  split_ifs
  · intro o ho; cases ho; exact Or.inl ⟨_, _, _, rfl⟩
  · intro o ho; cases ho

variable (inp) in
lemma modelStage2_dleaf (sv : Fin k → ℝ) (D : LD2 k) (R : Fin 2 → DRec k)
    (FR : Fin 2 → FaceRec D.S.numForeground k) :
    OracleEncBotAuditV2.AllLeaves DLeaf (modelStage2 inp sv D R FR) := by
  classical
  unfold modelStage2
  split_ifs
  · refine OracleEncBotAuditV2.AllLeaves.map' _ fun vals => ?_
    split_ifs
    · intro o ho; cases ho; exact Or.inl ⟨_, _, _, rfl⟩
    · intro o ho; cases ho; exact Or.inr rfl
  · exact .pure fun o ho => by cases ho

variable (inp) in
lemma demStage_dleaf (sv : Fin k → ℝ) (r : EncDebitReady n K k) :
    OracleEncBotAuditV2.AllLeaves DLeaf (demStage inp sv r) := by
  classical
  unfold demStage
  split_ifs with h h2
  · refine OracleEncBotAuditV2.AllLeaves.map' _ fun vals => ?_
    split_ifs
    · intro o ho; cases ho; exact Or.inl ⟨_, _, _, rfl⟩
    · intro o ho; cases ho; exact Or.inl ⟨_, _, _, rfl⟩
  · split
    · exact .pure fun o ho => by cases ho; exact Or.inl ⟨_, _, _, rfl⟩
    · exact .pure fun o ho => by cases ho; exact Or.inr rfl
  · exact .pure fun o ho => by cases ho

end DOutSec
section LayAux

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma calHost_eq {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    S.specialSlots.calHostZ = atom S (.sp 7) := rfl

/-- The reference value of the calibration prefix is at most that of its host. -/
lemma HZ_le (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc) :
    HZ inp sv zc ≤ P.F * sv inp.r_ref := by
  have hF := mul_pos P.hF_pos (hpos inp.r_ref)
  rcases hz : zc.2 with _ | res
  · unfold HZ; rw [hz]; exact hF.le
  · obtain ⟨-, hok⟩ := calPost_some hzc hz
    obtain ⟨hZs, hzv, -⟩ := hok.2.2 res (by rw [hz]; rfl)
    unfold HZ; rw [hz]; simp only
    rw [hzv, ← raw_of_norm hpos, ← sp_val hpos hS hPr 7]
    exact (V (refR inp)).val_mono (by rw [← calHost_eq]; exact hZs)

lemma calPre_val (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    (hfc : FineCal S zc) : inp.mval V inp.r_ref (calPre zc).toSet = HZ inp sv zc := by
  obtain ⟨hok, hsome⟩ := hzc.1 hfc.1
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨-, hzv, -⟩ := hok.2.2 res (by rw [hres]; rfl)
  unfold calPre HZ; rw [hres]; simp only
  rw [hzv, ← raw_of_norm hpos]

/-- The raise of the designated batch is small. -/
lemma kα_le (hk : 1 ≤ k) (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V P S)
    (hPr : P.r_ref = inp.r_ref)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) :
    (k : ℝ) * αV2 inp hk sv S zc FR1 R1 ≤ 1 / 8 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold αV2
  split_ifs
  · unfold αN gN
    have hF := mul_pos P.hF_pos (hpos inp.r_ref)
    have hHZ := HZ_le hpos hS hPr hzc
    have hu8 : uW k ≤ 1 / 4 := by
      have := ypow_le_one hk 503
      have e := ypow_succ_le hk 503
      unfold uW; linarith
    have hu0 := (uW_pos hk).le
    have h1 : uW k * HZ inp sv zc / (P.F * sv inp.r_ref) ≤ uW k := by
      rw [div_le_iff₀ hF]
      exact mul_le_mul_of_nonneg_left hHZ hu0
    have e : (k : ℝ) * (uW k * HZ inp sv zc / (P.F * sv inp.r_ref) / (2 * k)) =
        uW k * HZ inp sv zc / (P.F * sv inp.r_ref) / 2 := by
      field_simp
    rw [e]
    linarith
  · have e : (k : ℝ) ^ 1 * ypow k 100 = (1 / 1000) ^ 1 * ypow k 99 := kpow_ypow hk (by norm_num)
    have := ypow_le_one hk 99
    rw [pow_one, pow_one] at e
    rw [e]; linarith

/-- The precondition of the high-window stage. -/
lemma hfine_of (hk : 1 ≤ k) (hpos : ∀ a, 0 < sv a) {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    {FR1 : FaceRec S.numForeground k} {R1 : DRec k} (hrW : R1.rW = P.F * sv inp.r_ref) :
    (batchV2 inp hk sv S zc FR1 R1).Nonempty → FineCal S zc ∧
      lamH k * inp.mval V inp.r_ref (calPre zc).toSet ≤
        αV2 inp hk sv S zc FR1 R1 / k * R1.rW := by
  intro hne
  have hc := batchV2_cond hne
  refine ⟨hc.1.1, le_of_eq ?_⟩
  have hα : αV2 inp hk sv S zc FR1 R1 = αN inp sv P zc := by
    unfold αV2; rw [ite_eq_left hne]
  rw [calPre_val hpos hzc hc.1.1, hα, hrW]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hF := mul_pos P.hF_pos (hpos inp.r_ref)
  unfold αN gN lamH
  field_simp
  rw [mul_assoc (uW k * HZ inp sv zc), mul_div_assoc, div_self hF.ne', mul_one]

lemma front_cmp_of (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (h : layCase S = .comparable) :
    frontV2 inp hk sv S fg zc FR1 = frontOf inp hk sv S fg := by
  unfold frontV2; rw [ite_eq_left h]

lemma front_fine_of (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (h : FinePass inp sv S zc FR1) :
    frontV2 inp hk sv S fg zc FR1 =
      @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S FR1) (gN inp sv P zc) := by
  have hnc : layCase S ≠ .comparable := by
    rw [h.1.1]; decide
  unfold frontV2; rw [ite_eq_right hnc, ite_eq_left h]

lemma orient_cmp_of (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (FR1 : FaceRec S.numForeground k) (R1 : DRec k) (h : layCase S = .comparable) :
    orientV2 inp hk sv S zc FR1 R1 = fun _ => false := by
  unfold orientV2
  rw [dite_eq_right]
  intro hc
  have := hc.1.1.1
  rw [h] at this
  exact absurd this (by decide)

end LayAux
/-! ## Part 21: The hand-off and the specification of the layout stage -/

section ReadyValidDef

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ}

/-- **What a hand-off of the stage guarantees.** Besides the precondition `ValidP` of the decision
table, the layouts are cut in the stock's order (`RunOK`), the source views of the table are the
layouts, and every leaf of the calibrated exit holds a short chart and has the block-run bound. -/
structure EncLayV2Ready.Valid (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : EncLayV2Ready n K k) : Prop where
  validP : r.L.ValidP C_w V inp
  hk : 1 ≤ k
  W_eq : r.D.W = inp.W_slot
  d_eq : r.D.d = inp.depot
  σ_eq : r.D.σ = shellTitle inp.depot
  lo_eq : r.D.lo = loV2 r.D.S inp.W_slot
  stock : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot r.L.sv) V r.D.P r.D.S
  P_m : r.D.P.m = GlobalComplexity.stockM K (GlobalComplexity.levelsH K)
  cut : r.D.CutOK (OracleEncBotStep1.stockBank inp inp.W_slot r.L.sv) V
  run : ∀ a, r.D.RunOK hk a
  srcLay : ∀ a, r.L.srcLay inp.depot a = r.D.srcL a
  leaves : OracleEncBotAuditV2.AllLeaves (fun out => OracleEncBotAuditV2.ExitShape out ∧ FragOK K inp out)
    r.L.runCalibrated

/-- What an outcome of the stage guarantees. -/
def OutPost2 (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelOutcome k ⊕ EncLayV2Ready n K k → Prop
  | .inl o => ExitOK C_w V inp o
  | .inr r => r.Valid C_w V inp

/-- The query bound of the layout stage. -/
noncomputable def layBound2 (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : ℕ :=
  (loV2 S inp.W_slot).length + (3 * (k - 1) +
    (2 * (8 * k + 4 * inp.activeEdges.card + 2 * (6 + (loV2 S inp.W_slot).length)) +
      (2 * (6 * k + 2 * (inp.activeEdges.card + k * dH K + k)) +
        (2 * (5 + 2 * k) + ((k - 1 + (k - 1)) + (2 * (k + inp.activeEdges.card) +
          (witCost2 S.numForeground * k + (hiCost k + (3 + 0)))))))))

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma listVal_loV2 {B : EntranceBank n (Fin k)} {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (v : CakeValuation) :
    listVal v (loV2 S B.bank) = listVal v (OracleDenseC2Prelim.lo S B.bank) := by
  unfold listVal
  rw [← OracleDenseAuditG3.val_slotListSet_of_pw v (loV2_pw hadj B.bank),
    ← OracleDenseAuditG3.val_slotListSet_of_pw v (OracleDenseC2Prelim.lo_pw S B.bank),
    loV2_set hS hadj,
    OracleDenseC2Prelim.lo_set]

end ReadyValidDef
section LayStageV2Spec

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The layout stage returns a verified outcome or a valid hand-off** within `layBound2`
queries. -/
theorem layStageV2_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S)
    (hadj : LocAdj S) (hres : ∀ i, S.bVal i ≤ τR k) (hfit : FitOKL inp sv)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ} (hfg : FgExact V inp S fg)
    (hfgc : ∀ a b, inp.cls a = inp.cls b → fg a = fg b)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))} (hzc : CalPost V inp sv S zc)
    (harm : ArmFOK sv (OracleEncBotFull.encStockP inp hm1 hmk).F
      (OracleEncBotFull.encStockP inp hm1 hmk).δ_raw fg)
    {FR : Fin 2 → FaceRec S.numForeground k}
    (hF : ∀ a, FaceOK inp V (atom S (.sp (wI a))) (capF (OracleEncBotFull.encStockP inp hm1 hmk))
      sv fg (FR a).1 (FR a).2)
    {wlow : Option (WinW k)} (hlow : LowPost V inp sv S zc (FR 1) wlow)
    (hlowL : (FineCal S zc ∧ ∃ s, LowBad inp sv S zc (FR 1) s) → wlow ≠ none) :
    SpecDep V (fun out q => q ≤ layBound2 inp S ∧ OutPost2 C_w V inp out)
      (layStageV2 inp hk sv S fg zc FR wlow) := by
  classical
  have hPk : (OracleEncBotFull.encStockP inp hm1 hmk).k = k := rfl
  have hPm : (OracleEncBotFull.encStockP inp hm1 hmk).m = OracleEncBotFull.mH K := rfl
  have hFk : (OracleEncBotFull.encStockP inp hm1 hmk).F = OracleDensePrelim.Fm k := stockF_eq' _ _ _ _ _ _ _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnfm : S.numForeground ≤ OracleEncBotFull.mH K := nf_le_mH hS
  have hnfk : S.numForeground ≤ k := hnfm.trans hmk
  set front := frontV2 inp hk sv S fg zc (FR 1) with hfront
  set B := layBound2 inp S
  unfold layStageV2
  refine SpecDep.map (postA := fun x q => q ≤ B ∧ PostD (ExitOK C_w V inp)
    (fun r => r.Valid C_w V inp) x) ?_ (fun x q ⟨hq, hx⟩ => ?_)
  rotate_left
  · cases x with
    | error o => exact ⟨hq, hx⟩
    | ok r => exact ⟨hq, hx⟩
  -- stage 1: the leftover
  have h1 := TK.evalSlotListOnFinset_spec V (loV2 S inp.W_slot) {refR inp}
  rw [Finset.card_singleton, mul_one] at h1
  refine specD_bind (specD_ok h1) fun fLo hfLo => ?_
  have hfLo : fLo (refR inp) = listVal (V (refR inp)) (loV2 S inp.W_slot) :=
    hfLo _ (Finset.mem_singleton_self _)
  set φ := fLo (refR inp) / sv inp.r_ref with hφ
  set vR := vRef S with hvR
  have hlo : listVal (V (refR inp)) (loV2 S inp.W_slot) = φ * sv inp.r_ref := by
    rw [hφ, hfLo, div_mul_cancel₀ _ (hpos _).ne']
  have hvR0 : 0 ≤ vR := by
    have h1 := hS.hBaseRemRef
    have h2 := hS.hBaseRemPos
    rw [h1] at h2
    exact h2.le
  have hF0 : 0 ≤ (OracleEncBotFull.encStockP inp hm1 hmk).F := by rw [hFk]; exact (OracleDensePrelim.Fm_pos hk).le
  have hbf : ∀ t, 0 ≤ baseFracD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR (fun _ => inp.depot) front inp.depot t := by
    intro t
    refine baseFracD_nonneg hk _ _ inp.depot (T := (OracleEncBotFull.encStockP inp hm1 hmk).totalCutCount) hF0 ?_ ?_ ?_ ?_ hnfk rfl t
    · rw [hFk]; unfold OracleDensePrelim.Fm N_prec
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      ring_nf; nlinarith [pow_pos hk0 3]
    · rw [hφ, hfLo]
      exact div_nonneg (listVal_nonneg _ _) (hpos _).le
    · rw [hφ, hfLo, div_le_iff₀ (hpos _)]
      have := listVal_loV2 (V := V) hS hadj (V (refR inp))
      have e : (OracleEncBotStep1.stockBank inp inp.W_slot sv).bank = inp.W_slot := rfl
      rw [e] at this
      rw [this]
      exact lo_ref_le hpos hS rfl hsv
    · rw [StockParams.totalCutCount_eq]
      have : (OracleEncBotFull.mH K : ℝ) ≤ k := by exact_mod_cast hmk
      rw [hPm, hPk]; push_cast
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  have htgt := baseTgtD_props hk (OracleEncBotFull.encStockP inp hm1 hmk).F φ hvR0 (fun _ => inp.depot) front inp.depot
  have htgtEq : ∀ t, baseTgtD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR (fun _ => inp.depot) front inp.depot t =
      baseFracD (OracleEncBotFull.encStockP inp hm1 hmk).F φ vR (fun _ => inp.depot) front inp.depot t := by
    intro t; unfold baseTgtD; rw [ite_eq_left hbf]
  -- stage 2: the base and shell cuts
  refine specD_bind (specD_ok (cutBS2_spec hk hpos hS rfl _ htgt.1 htgt.2)) fun cu hcu => ?_
  rw [← hfront] at hcu
  set wg0 : Fin 2 → Fin k → CakeSlot := fun a _ => atom S (.sp (wI a)) with hwg0
  set D₀ := layE inp S front cu.1 cu.2 wg0 (fun _ => false) with hD₀
  have hsub : ∀ a t, ∀ X ∈ D₀.fixG a t, X.toSet ⊆ inp.W_slot.toSet :=
    fun a t => fixG2_sub hS hadj hcu.base_part hcu.sg_part a t
  have hlo2 : (loV2 S inp.W_slot).length ≤ 604 * OracleEncBotFull.mH K + 24 :=
    loV2_length hS hadj inp.W_slot
  -- stage 3: the fixed pieces
  have hfk : ∀ a, (fixKeys2 inp D₀ a).length ≤
      8 * k + 4 * inp.activeEdges.card + 2 * (6 + (loV2 S inp.W_slot).length) :=
    fun a => fixKeys2_le hinp hj₀ D₀ rfl a
  refine specD_bind (q₁ := 2 * (8 * k + 4 * inp.activeEdges.card +
      2 * (6 + (loV2 S inp.W_slot).length)))
    (specD_mono (specD_exitOK (fixStage_spec2 (C_w := C_w) hinp hsv D₀ hsub)
      (fixStage2_dleaf inp sv D₀)) (by have := hfk 0; have := hfk 1; omega)) fun pv hfix => ?_
  -- stage 4: the debit marks
  have hWpos : ∀ a i, 0 < (V (inp.reader i)).val (D₀.Wa a).toSet := fun a i =>
    Wa_pos hk hpos hS rfl rfl (wI a) i
  have hdb : debBudget inp sv ≤ 6 * k + 2 * (inp.activeEdges.card + k * dH K + k) := by
    unfold debBudget
    have := exactL_length_le inp sv
    omega
  refine specD_bind (q₁ := 2 * (6 * k + 2 * (inp.activeEdges.card + k * dH K + k)))
    (specD_mono (specD_ok (debStage2_spec hinp hfix hWpos)) (by omega)) fun R hR => ?_
  -- stage 5: the model check
  set e₁ := orientV2 inp hk sv S zc (FR 1) (R 1) with he₁
  set D₁ := layE inp S front cu.1 cu.2 wg0 e₁ with hD₁
  have hc : ModelCtx2 V inp sv D₁ fg R FR φ vR :=
    { hsv := hsv
      hpos := hpos
      stock := hS
      hPr := rfl
      hFk := hFk
      hδk := rfl
      hbase := fun t => by
        show (V (refR inp)).val (cu.1 t).toSet = baseFracD (OracleEncBotFull.encStockP inp hm1 hmk).F
          φ vR (layE inp S front cu.1 cu.2 wg0 e₁).sP (layE inp S front cu.1 cu.2 wg0 e₁).sQ
          inp.depot t * sv inp.r_ref
        rw [hcu.base_val t, htgtEq t, baseFracD_layE]
      hsg := hcu.sg_val
      hlo := hlo
      pass := fun a => hfix.pass a
      hnf := hnfk
      hlen := fun a => by
        rw [fixLay2_length]
        show 4 * k + 6 + (loV2 S inp.W_slot).length ≤ 1000 * k
        have : OracleEncBotFull.mH K ≤ k := hmk
        omega
      hR := fun a => by
        have h := hR a
        rw [Xarm_layE S front cu.1 cu.1 cu.2 cu.2 wg0 wg0 (fun _ => false) e₁ sv] at h
        exact h
      hW := hWpos
      W_eq := rfl
      hfg := hfg
      harm := harm
      hF := hF }
  refine specD_bind (specD_exitOK (modelStage2_spec hinp hc) (modelStage2_dleaf inp sv D₁ R FR))
    fun _ hsmall => ?_
  -- stage 6: the grants of the working slots
  have hg0 : FinePass inp sv S zc (FR 1) → 0 < gN inp sv (OracleEncBotFull.encStockP inp hm1 hmk) zc :=
    fun h => gN_pos hk hpos hzc h.1
  have hfr : FinePass inp sv S zc (FR 1) → front =
      @compFront k ⟨⟨0, hk⟩⟩ inp.G S.numForeground (zN inp sv S (FR 1)) (gN inp sv (OracleEncBotFull.encStockP inp hm1 hmk) zc) :=
    fun h => front_fine_of hk fg zc (FR 1) h
  have hB₁ : ∀ a, BatchOK hinp sv D₁ (R a) (FR a).2 (DsetV2 inp hk sv S zc (FR 1) (R 1) a)
      (αV2 inp hk sv S zc (FR 1) (R 1)) :=
    fun a => batchOK_V2 hinp hk (hc.rW_eq 1) hg0 front hfr cu.1 cu.2 wg0 a
  have hok : ∀ a, ModelOKF inp sv D₁ (R a) (FR a).2 (DsetV2 inp hk sv S zc (FR 1) (R 1) a)
      (αV2 inp hk sv S zc (FR 1) (R 1)) :=
    modelOK_of_small hinp hc hB₁ (kα_le hk hpos hS rfl hzc (FR 1) (R 1)) hsmall
  have hrW : ∀ a, (R a).rW = (V (refR inp)).val (D₁.Wa a).toSet := fun a => by
    rw [hc.rW_eq a]
    exact (sp_val hpos hS rfl (wI a)).symm
  refine specD_bind (specD_ok (wgStage2_spec hk hinp hB₁ hok hrW (hc.rW_pos hinp)))
    fun g hg => ?_
  set D := layE inp S front cu.1 cu.2 g e₁ with hD
  -- stage 7: the audiences read the grants
  have hap : (OracleDenseStockPrelim.auditPairs inp).length ≤ k + inp.activeEdges.card := by
    rw [OracleDenseStockPrelim.length_auditPairs]; exact OracleDensePrelim.sum_readerReps_le
  refine specD_bind (q₁ := 2 * (k + inp.activeEdges.card))
    (specD_mono (specD_ok (wReadStage_spec (V := V) (inp := inp) g)) (by omega)) fun tw htw => ?_
  -- stage 8: the witnesses
  have htbl : TblCtx2 V inp sv D fg R FR (DsetV2 inp hk sv S zc (FR 1) (R 1))
      (αV2 inp hk sv S zc (FR 1) (R 1)) pv tw φ vR :=
    { model := ⟨hc.hsv, hc.hpos, hc.stock, hc.hPr, hc.hFk, hc.hδk, hc.hbase, hc.hsg, hc.hlo,
        hc.pass, hc.hnf, hc.hlen, hc.hR, hc.hW, hc.W_eq, hc.hfg, hc.harm, hc.hF⟩
      ok := hok
      cut := ⟨hS, rfl, loV2_pw hadj _, loV2_set hS hadj _, hcu.base_part, hcu.sg_part,
        fun a => (hg a).1⟩
      wg_ref := fun a l => (hg a).2.2 l
      fix := hfix
      tw_eq := htw }
  have hB : ∀ a, BatchOK hinp sv D (R a) (FR a).2 (DsetV2 inp hk sv S zc (FR 1) (R 1) a)
      (αV2 inp hk sv S zc (FR 1) (R 1)) :=
    fun a => batchOK_V2 hinp hk (hc.rW_eq 1) hg0 front hfr cu.1 cu.2 g a
  refine specD_bind (specD_ok (witStage2_spec hinp htbl hB)) fun wits hwits => ?_
  -- stage 9: the high window
  have hhi := OracleDenseNarrowPay.spec_and_leaves
    (hiStage_spec hinp hk htbl hB hzc (hfine_of hk hpos hzc (hc.rW_eq 1)))
    (leaves_hiStage inp D R FR zc (openTbl2 inp D pv fg tw) (DsetV2 inp hk sv S zc (FR 1) (R 1) 1))
  refine specD_bind (specD_ok hhi) fun whi ⟨hhiP, hhiL1, hhiL2⟩ => ?_
  -- stage 10: the demand test
  set win := winOf D wlow whi with hwin
  have hhyp : ReadyHyp2 V inp hinp hk sv S front cu.1 cu.2 g e₁ fg zc R FR
      (DsetV2 inp hk sv S zc (FR 1) (R 1)) (αV2 inp hk sv S zc (FR 1) (R 1)) pv tw wits win
      φ vR :=
    { hsv := hsv
      hpos := hpos
      stock := hS
      Pk := rfl
      Pm := rfl
      Pframe := ⟨rfl, rfl, rfl⟩
      Pprec := ⟨rfl, rfl, rfl⟩
      res := hres
      fit := hfit
      hfg := hfg
      hfgc := hfgc
      hzc := hzc
      tbl := htbl
      hB := hB
      sgc := hcu.sg_cons
      sgr := hcu.sg_val
      wit := hwits
      win_ok := win_ok_of hk hpos hS rfl rfl hlow hhiP hhiL1
      front_cmp := front_cmp_of hk fg zc (FR 1)
      e_cmp := orient_cmp_of hk zc (FR 1) (R 1)
      fine_ok := fine_ok_of hinp hj hj₀ hpub hk hsv hpos hS rfl rfl hfg hzc (hF 1) hlowL hhiL2 }
  set r₀ := mkReadyV2 inp sv S zc D fg R FR pv tw wits win front
    (DsetV2 inp hk sv S zc (FR 1) (R 1) 1) with hr₀
  have hdc : DemCtx2 V inp sv (toDebit inp sv S r₀) :=
    { hsv := hsv
      hpos := hpos
      Fsh_eq := hFk
      wit_ref := fun i => by
        obtain ⟨b, x, y, X, Y, hw, -, -, -, -, -, hr, -⟩ := wit_shape hhyp i
        show inp.mval V inp.r_ref (r₀.L.wit i).X.toSet = inp.mval V inp.r_ref (r₀.L.wit i).Y.toSet
        rw [hw]; exact hr
      wit_sub := fun i => by
        obtain ⟨b, x, y, X, Y, hw, -, -, -, hX, hY, -, -⟩ := wit_shape hhyp i
        show (r₀.L.wit i).X.toSet ⊆ inp.W_slot.toSet ∧ (r₀.L.wit i).Y.toSet ⊆ inp.W_slot.toSet
        rw [hw]
        exact ⟨hX.trans (atom_sub hS _), hY.trans (atom_sub hS _)⟩
      wit_cov := fun i => by
        obtain ⟨b, x, y, X, Y, hw, -, -, -, -, -, -, hcov⟩ := wit_shape hhyp i
        show r₀.L.D_err i ≤ Pw k * |inp.mval V i (r₀.L.wit i).X.toSet -
          inp.mval V i (r₀.L.wit i).Y.toSet|
        rw [hw]; exact hcov
      cal := fun Z a hZ => by
        rcases hz : zc.2 with _ | res
        · have : (toDebit inp sv S r₀).L.cal_opt = none := by
            simp [hr₀, mkReadyV2, toDebit, hz]
          rw [this] at hZ; cases hZ
        · have hco : (toDebit inp sv S r₀).L.cal_opt = some (res.Z, res.attainer) := by
            simp [hr₀, mkReadyV2, toDebit, hz]
          rw [hco] at hZ
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hZ)
          obtain ⟨-, hok'⟩ := calPost_some hzc hz
          obtain ⟨hZs, hzv, -, hatt, -⟩ := hok'.2.2 res (by rw [hz]; rfl)
          refine ⟨hZs.trans (atom_sub hS (.sp 7)), fun i => ?_, ?_⟩
          · show (match zc.2 with | some res => res.zVal i * sv i | none => 0) = _
            rw [hz]
            show res.zVal i * sv i = _
            rw [hzv, raw_of_norm hpos]
          · rw [raw_of_norm hpos, hatt]; rfl
      cVal := fun i => by
        have hb0 : 0 ≤ S.bVal i := by
          rw [hS.hbVal i, OracleEncBotStep1.stockBank_normVal hpos]
          exact div_nonneg ((V _).val_nonneg _) (hpos i).le
        refine ⟨mul_nonneg hb0 (hpos i).le, ?_⟩
        show S.bVal i * sv i ≤ τR k * sv i
        exact mul_le_mul_of_nonneg_right (hres i) (hpos i).le }
  refine specD_bind (specD_exitOK (demStage_spec2 hinp hdc) (demStage_dleaf inp sv _))
    fun _ ⟨hdD, hdP⟩ => ?_
  -- stage 11: the hand-off
  have hLR : LayRun inp hk S cu.1 cu.2 g :=
    ⟨rfl, fun _ => rfl, hadj, hcu.base_cons, hcu.sg_cons, fun a => (hg a).2.1⟩
  refine specD_pure ?_
  exact
    { validP := mkReadyV2_validP hCw hinp hj hj₀ hpub hhyp hdD hdP
      hk := hk
      W_eq := rfl
      d_eq := rfl
      σ_eq := rfl
      lo_eq := rfl
      stock := hS
      P_m := rfl
      cut := htbl.cut
      run := fun a => runOK_layE hLR hS front e₁ a
      srcLay := fun a => srcLay_eq2 inp r₀.L.toEncTwoLayouts D rfl rfl rfl rfl rfl rfl a
      leaves := calExit2_leaves hinp hj hk hS rfl hLR front e₁ _ _ fg _ _ win }

end LayStageV2Spec
section AfterSpecV2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

variable (inp) in
lemma armTest_dleaf (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) :
    OracleEncBotAuditV2.AllLeaves DLeaf (armTest inp sv S fg) := by
  classical
  unfold armTest
  split_ifs
  · exact .pure fun o ho => by cases ho; exact Or.inl ⟨_, _, _, rfl⟩
  · exact .pure fun o ho => by cases ho

lemma δF_enc (hk : 1 ≤ k) {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} :
    3 * (OracleEncBotFull.encStockP inp hm1 hmk).δ_raw ≤
      (OracleEncBotFull.encStockP inp hm1 hmk).F := by
  rw [show (OracleEncBotFull.encStockP inp hm1 hmk).F = OracleDensePrelim.Fm k from
    stockF_eq' _ _ _ _ _ _ _]
  show 3 * OracleLastStep1.lastDelta k ≤ _
  have hF : OracleDensePrelim.Fm k = ypow k 3 := by unfold OracleDensePrelim.Fm; rw [ypow_def]
  rw [lastDelta_eq, hF]
  have e1 : ypow k 8300 ≤ ypow k 4 := ypow_anti hk (by norm_num)
  have e2 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
  have := ypow_pos hk 3
  linarith

/-- The query bound after the stock. -/
noncomputable def afterBound2 (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : ℕ :=
  6 * k + 3 * inp.activeEdges.card + (inp.numCls * (S.numForeground * 2) + (3 * k +
    (8 * (S.numForeground * k) + (2 * (504 * (10 + k)) + 13 + layBound2 inp S))))

/-- **After the stock**, the stage returns a verified outcome or a valid hand-off within
`afterBound2` queries. -/
theorem afterStockV2_spec {C_w : ℝ} (hCw : C_w_enc_lay ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) (hadj : LocAdj S) :
    SpecDep V (fun out q => q ≤ afterBound2 inp S ∧ OutPost2 C_w V inp out)
      (afterStockV2 inp hk sv S) := by
  classical
  have hpos : ∀ a, 0 < sv a := fun a => by rw [hsv]; exact hinp.mval_pos a
  unfold afterStockV2
  by_cases hfit : FitOKL inp sv
  swap
  · rw [ite_eq_left hfit]
    refine (payTreeS_spec (C_w := C_w) hinp hj hsv hfit).map fun out q ⟨hq, hok⟩ => ⟨?_, hok⟩
    unfold afterBound2; omega
  rw [ite_eq_right (not_not.mpr hfit)]
  by_cases hx : ∃ i, τR k < S.bVal i
  · rw [dite_eq_left hx]
    exact .pure ⟨Nat.zero_le _, exitOK_disc (reserve_disc_sem' (C_w := C_w) hk hsv hpos hS rfl rfl
      (Classical.choose_spec hx))⟩
  · rw [dite_eq_right hx]
    have hres : ∀ i, S.bVal i ≤ τR k := fun i => by
      push Not at hx; exact hx i
    refine (SpecDep.of_spec (readArms_spec V inp S)).bind fun fgC q₁ ⟨hfgC, hq₁⟩ => ?_
    have hfg : FgExact V inp S (fun i s => fgC (inp.cls i) s) := fun i s => by
      show fgC (inp.cls i) s = _
      rw [hfgC]; rfl
    have hfgc : ∀ a b, inp.cls a = inp.cls b →
        (fun i s => fgC (inp.cls i) s) a = (fun i s => fgC (inp.cls i) s) b := fun a b h => by
      simp only [h]
    have harm := OracleEncBotAuditV2.specDep_and_leaves
      (armTest_spec (C_w := C_w) hinp hsv hpos hS rfl rfl hfg) (armTest_dleaf inp sv S _)
    refine harm.bind fun ra q₂ ⟨⟨hq₂, hra⟩, hdl⟩ => ?_
    cases ra with
    | error o =>
      exact .pure ⟨by unfold afterBound2; omega, exitOK_of_dout hra (hdl o rfl)⟩
    | ok u =>
      have harmOK : ArmFOK sv (OracleEncBotFull.encStockP inp hm1 hmk).F
          (OracleEncBotFull.encStockP inp hm1 hmk).δ_raw (fun i s => fgC (inp.cls i) s) := hra
      refine (SpecDep.of_spec (calStage_spec hpos hS rfl rfl hk hres)).bind
        fun zc q₃ ⟨hzc, hq₃⟩ => ?_
      refine (SpecDep.of_spec (faceStage_spec hpos hS (δF_enc hk) harmOK)).bind
        fun FR q₄ ⟨hF, hq₄⟩ => ?_
      refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and_leaves
        (lowStage_spec hinp hsv hpos hS rfl hzc hfg (hF 1))
        (leaves_lowStage inp S zc (FR 1)))).bind fun wlow q₅ ⟨⟨hlow, hlowL⟩, hq₅⟩ => ?_
      refine (layStageV2_spec hCw hinp hj hj₀ hpub hk hsv hpos hS hadj hres hfit hfg hfgc hzc
        harmOK hF hlow hlowL).mono fun out q₆ ⟨hq₆, hout⟩ => ⟨?_, hout⟩
      unfold afterBound2
      have : 2 * S.numForeground * k + 2 * S.numForeground * k +
          (2 * S.numForeground * k + 2 * S.numForeground * k) = 8 * (S.numForeground * k) := by
        ring
      omega

end AfterSpecV2
/-! ## Part 22: The specification of the module -/

/-- Constant of the query bound of the layout stage. -/
noncomputable def C_w_enc_lay_v2 : ℝ := 10 ^ 7

lemma C_w_enc_lay_v2_pos : 0 < C_w_enc_lay_v2 := by unfold C_w_enc_lay_v2; positivity

section MainSpecV2

open OracleEncBotStep2 OracleEncBotAudit OracleDenseAuditG3 OracleDensePrelimV2

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

variable (inp) in
/-- **The stock of the stage has consecutive local slots**, whatever the replies. -/
lemma runEncStock_adj (hm1 : 1 ≤ OracleEncBotFull.mH K) (hmk : OracleEncBotFull.mH K ≤ k) :
    OracleEncBotAuditV2.AllLeaves
      (fun out : OracleEncBotFull.EncStockOut inp hm1 hmk => ∀ p, out = .inr p → LocAdj p.2)
      (OracleEncBotFull.runEncStock inp hm1 hmk) := by
  unfold OracleEncBotFull.runEncStock
  refine OracleEncBotAuditV2.AllLeaves.bind _ fun sv => ?_
  refine OracleEncBotAuditV2.AllLeaves.map (OracleEncBotComplete.allLeaves_of_leaves
    (OracleDenseBlockPrelim.leaves_prepareStockMemo _ _)) ?_
  intro out hout p hp
  cases out with
  | inl W => simp [OracleEncBotFull.stockConvert] at hp
  | inr S =>
    simp only [OracleEncBotFull.stockConvert, Sum.inr.injEq] at hp
    subst hp
    obtain ⟨raw, hraw, hadj⟩ := hout S rfl
    rw [hraw]
    exact locAdj_of_raw hadj

/-- **The query count of the module** fits half of the level budget. -/
lemma layv2_queries_le {C_w : ℝ} (hCw : C_w_enc_lay_v2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hk : 1 ≤ k)
    {hm1 : 1 ≤ OracleEncBotFull.mH K} {hmk : OracleEncBotFull.mH K ≤ k} {sv : Fin k → ℝ}
    {S : PreparedStock (OracleEncBotFull.encStockP inp hm1 hmk)}
    (hS : PreparedStockValid (OracleEncBotStep1.stockBank inp inp.W_slot sv) V
      (OracleEncBotFull.encStockP inp hm1 hmk) S) (hadj : LocAdj S) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ k + 4000 * k * OracleEncBotFull.mH K + 6 * (k + inp.activeEdges.card) + 6 * k)
    (hq₂ : q₂ ≤ afterBound2 inp S) :
    ((q₁ + q₂ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_enc_lay_v2; norm_num) hCw
  have hnc : inp.numCls ≤ k := OracleDenseC2Prelim.numCls_le hinp
  have hnf := nf_le_mH hS
  have hlo : (loV2 S inp.W_slot).length ≤ 604 * OracleEncBotFull.mH K + 24 :=
    loV2_length hS hadj inp.W_slot
  unfold afterBound2 layBound2 witCost2 hiCost at hq₂
  have hkm : k ≤ k * OracleEncBotFull.mH K := Nat.le_mul_of_pos_right _ hm1
  have hm_km : OracleEncBotFull.mH K ≤ k * OracleEncBotFull.mH K := Nat.le_mul_of_pos_left _ hk
  have h1 : inp.numCls * (S.numForeground * 2) ≤ 2 * (k * OracleEncBotFull.mH K) := by
    have := Nat.mul_le_mul hnc (Nat.mul_le_mul_right 2 hnf); linarith
  have h2 : S.numForeground * k ≤ k * OracleEncBotFull.mH K := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hnf
  have h3 : (130 + 36 * S.numForeground) * k ≤ 130 * k + 36 * (k * OracleEncBotFull.mH K) := by
    nlinarith
  have e1 : 4000 * k * OracleEncBotFull.mH K = 4000 * (k * OracleEncBotFull.mH K) := by ring
  rw [e1] at hq₁
  have hN : q₁ + q₂ ≤ 8000 * (k * OracleEncBotFull.mH K) + 3000 * k +
      30 * inp.activeEdges.card + 4 * (k * dH K) + 25000 := by
    omega
  have hNR : ((q₁ + q₂ : ℕ) : ℝ) ≤ 8000 * ((k * OracleEncBotFull.mH K : ℕ) : ℝ) + 3000 * k +
      30 * (inp.activeEdges.card : ℝ) + 4 * ((k * dH K : ℕ) : ℝ) + 25000 := by
    exact_mod_cast hN
  refine fits_budget hinp hj hCw0 (by norm_num) (c := 70000) ?_ ?_
  · have a1 := kmH_le_AH hinp
    have a2 := k_le_AH hinp
    have a3 := act_le_AH hinp hj
    have a4 := kdH_le (k := k) hinp.k_le
    have a5 := one_le_AH hinp
    linarith
  · unfold C_w_enc_lay_v2 at hCw; linarith

/-- **Specification of the enclosed last-scale layout stage, version 2** (Lemma C.5 at
`j = H + 1`, Appendix D and Sections F.2–F.4). For `C_w ≥ C_w_enc_lay_v2`, every run asks at most
half of `levelWorkBudget C_w K inp.j` queries and returns either an outcome `.inl out` that is
verified, whose early divisions hold at most `10` entries, and whose grants satisfy
`DenseOutFrag2` for every block map whose blocks are intervals of the stock's order with at most
`B_*` blocks (`ExitOK`), or a hand-off `.inr r` with `r.Valid C_w V inp`. -/
theorem runEncDebitLayV2_spec {C_w : ℝ} (hCw : C_w_enc_lay_v2 ≤ C_w) (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hj₀ : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧
      OutPost2 C_w V inp out) (runEncDebitLayV2 inp) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw' : C_w_enc_lay ≤ C_w := by
    unfold C_w_enc_lay; unfold C_w_enc_lay_v2 at hCw; linarith
  have hm : 1 ≤ OracleEncBotFull.mH K ∧ OracleEncBotFull.mH K ≤ k :=
    ⟨OracleEncBotFull.one_le_mH (hk.trans hinp.k_le), OracleEncBotFull.mH_le_k hinp.K_lt⟩
  unfold runEncDebitLayV2
  rw [dite_eq_left hm]
  have hst := OracleEncBotAuditV2.specDep_and_leaves
    (OracleEncBotFull.runEncStock_spec C_w hinp hj₀ hm.1 hm.2) (runEncStock_adj inp hm.1 hm.2)
  refine hst.bind fun out q₁ ⟨⟨hq₁, hpost⟩, hadj⟩ => ?_
  cases out with
  | inl o =>
      obtain ⟨hsem, D, i₁, i₂, rfl⟩ := hpost
      refine .pure ⟨?_, exitOK_disc hsem⟩
      have hCw24 : (24000 : ℝ) ≤ C_w := by unfold C_w_enc_lay_v2 at hCw; linarith
      have := OracleEncBotFull.encStock_queries_le hCw24 hinp hj
      have hq : ((q₁ + 0 : ℕ) : ℝ) ≤ ((k + 4000 * k * OracleEncBotFull.mH K +
          6 * (k + inp.activeEdges.card) + 6 * k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : q₁ + 0 ≤ _)
      linarith
  | inr p =>
      obtain ⟨hsv, hS⟩ := hpost
      refine (afterStockV2_spec hCw' hinp hj hj₀ hpub (hm.1.trans hm.2) hsv hS
        (hadj p rfl)).mono fun out q₂ ⟨hq₂, hv⟩ =>
        ⟨layv2_queries_le hCw hinp hj hk hS (hadj p rfl) hq₁ hq₂, hv⟩

end MainSpecV2

end LeanCubic.UpperBound.OracleEncBotLayV2
