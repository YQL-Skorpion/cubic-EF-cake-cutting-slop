import LeanCubic.UpperBound.OracleDenseFineRootFinish

/-!
# The one-piece regime at the fine root, with public backups

`OracleDenseFineRootFinish` left the funded exit of the one-piece regime open (`RootOPExit`). The
layouts of `OracleDensePrelimV2` hold no near-stock piece at a head except its home backups, and
the stock bounds a home backup only for the readers of its title and of the depot. This module
builds the placement of Section E.4 on the ready hand-off's prepared stock: `P = P_{s₀}` at a
head `h₀ ∈ J`, and a public near-stock backup at every other head of `J`. With these backups, the
payment of `OracleDenseFineRootFinish.opPaysJ` holds, and the one-piece tail needs only Section F.5
on the trial's state.

## Why public backups work

We want `10 d_j - 1` backups, each near `Q = Q_{s₀}` for every reader of a head. The prepared
stock has at least `500 m + 50` public slots, and only its first `8` are special slots. Since
`d_j ≤ m_j` (`cutoffD_le_stockM`), the `10 d_j` heads fit after the special slots
(`pubCount_ge`), so we give each head of `J \ {h₀}` its own public slot (`pubSlot`). Fine stock
puts every public slot within `η b_i` of every right arm in every row, so every backup is within
`η c_i` of `Q` in every row (`pub_near_Q`). This is the bound that `opPaysJ` asks at the readers of
the two changed columns, and now it holds for every choice of `h₀` (`opPubPays`).

## What the module proves

1. *The stock over the stage's parameters* (Part 1). The parameters of the ready hand-off's stock
   are those of the stage (`P_eq_stockP`), and no field of a prepared stock mentions its
   parameters (`reP`). So, every lemma of `OracleDensePrelimV2` about a stock over `stockP` applies
   to the ready hand-off's stock.
2. *The payment* (Part 2). Every one-piece placement with public backups from a head of `J` pays,
   given the facts of the funded exit and an affordable matching of the saved table
   (`opPubPays`).
3. *The trial's layouts* (Part 3). The leftover is the stock's leftover without the backups
   (`loOP`, at most `604 m + 24 + |J|` slots). Moving pieces out of the depot's leftover keeps a
   cover (`slotCover_move`), so each layout covers the working slot (`layoutOP_cover`). The base
   targets also pay for the backups (`βOP`, `sum_βOP`), the scores transfer under passed tests
   (`layoutOP_score_transfer`), and the state is a valid hand-off with the core facts of
   Section C.2 (`mkStateOP_valid`, `mkFullOP_core`).
4. *The trial* (Parts 4 and 5). The trial reads the leftover, cuts the bases, tests every piece,
   and records both layouts. It asks at most `(1/64) levelWorkBudget C_w K j` queries for
   `C_w ≥ 10^7`, and returns a verified discrepancy or a hand-off with `OPTrialOut.Valid`: a
   valid state and audit extension at `K_tax = N^{1245}` with the compression error fitting the
   anchor, debit-free matched entries, the core facts, and the loop invariant of the children
   (`opTrial_spec`, `rootOPTrial_spec`). In both layouts `P` sits at `h₀`, every backup at its
   head and `Q` at the depot (`trial_P_at_head`, `trial_pub_at_head`, `trial_Q_at_depot`).
5. *The funded exit* (Part 6). Given the facts of `OPExitCtx`, the exit pays the placement from
   the anchor in the stock's order and returns an outcome with `AuditPost` within `5/64` of the
   level budget (`runOPPubExit_spec`).
6. *The tail and the step* (Parts 7 and 8). The trial, the children of both layouts and
   Section F.5 fit `26/64` (`runRootOPPublicTail_spec`), and the root nonneutral fine step with
   this tail fits `32/64` (`runRootFineOP_spec`), without `RootOPExit`.

## What stays open, and why

*Section F.5 on the trial's state* (`OPF5Runner`). The trial places other pieces than the ready
hand-off, so the probe's hypothesis `SamePhys` with the ready hand-off fails, and neither the
bridge of `OracleDenseF5ProbeBridge` nor `OracleDenseFineRootFinish.FineF5Runner` applies to the
trial. The runner runs the audit core on recut grants, the probe and Section F.5 on the trial's
state. At the funded exit it hands over the facts of `OPExitCtx`: the facts of Section E.4
(`OPFacts`, which `opFacts_of_ctx` derives on the ready hand-off), fixed holdings outside the anchor
with a valid placement, an affordable matching of the saved table, and the runs of the holdings in
the stock's order. Like `FineF5Runner`, the runner is a parameter. The cycle regime's passed tail
stays the parameter `RootPassTail` of `OracleDenseFineRootFinish`.

## Where this departs from the prompt

* *The backup bound* is one step of the fine-stock guarantee, `η c_i` in every row. The prompt's
  triangle inequality through the median gives `3 η c_i`, which is weaker.
* *The shells.* The trial keeps the hand-off's shell grants, since the shells are cut at `F / k`
  per title whatever the placement. It cuts only the bases again.
* *The home backups.* Both layouts hold both home backups of every title, as in
  `OracleDensePrelimV2`.
* *The compression error.* The trial records `K_tax b_i ≤ F σ_i(W) / (200 k)`, as the ready
  hand-off does. Its matched-entry error is not refined to `0`, so this refinement
  (`OracleDenseSmallEPay.zeroMErrStage` on the ready hand-off) belongs to the runner.
* *The runs of the exit's holdings* (`DenseGrantsFrag2`) depend on the recut grants, which only
  Section F.5 knows. So, they are part of `OPExitCtx`, and the runner certifies them.
* *The runner* is stated for the one-piece trial only. The oriented trial of the cycle regime has
  other pieces and other facts at its exits.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootOP

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The public near-stock backups

We want a backup near `Q` at every head of `J` other than `h₀`, and the paper takes a public
near-stock slot for each (Section E.4). The prepared stock has at least `500 m + 50` public slots,
and its first `8` are the special slots. Since `J` has `10 d_j` heads and `d_j ≤ m_j`, the heads
fit into the public slots after the special ones, so we give head `h` the slot at position `8`
plus the number of heads of `J \ {h₀}` below `h` (`pubSlot`). Fine stock puts every public slot
within `η b_i` of every right arm `Q_s` in every row (`hFine`), so each backup is within `η c_i`
of `Q` for every reader, not only for the readers of its title (`pub_near_Q`). -/

section PublicBackups

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **A stock seen over other parameters.** No field of a prepared stock mentions its parameters,
so a stock prepared over `P` is also a stock over `P'`. -/
def reP {P P' : StockParams (Fin k) (Fin k)} (S : PreparedStock P) : PreparedStock P' where
  kind := S.kind
  Wc := S.Wc
  cutoff := S.cutoff
  C0 := S.C0
  bVal := S.bVal
  wMedian := S.wMedian
  baseRemainder := S.baseRemainder
  numForeground := S.numForeground
  fgLeft := S.fgLeft
  fgRight := S.fgRight
  fgWitness := S.fgWitness
  unpromotedLocal := S.unpromotedLocal
  rawLocalBackup := S.rawLocalBackup
  homeBackup := S.homeBackup
  publicStockCount := S.publicStockCount
  publicStock := S.publicStock
  origInPublicStockCount := S.origInPublicStockCount
  specialSlots := S.specialSlots

lemma reP_valid {P P' : StockParams (Fin k) (Fin k)} {B : EntranceBank n (Fin k)}
    {V : Fin n → CakeValuation} {S : PreparedStock P} (hP : P = P')
    (hS : PreparedStockValid B V P S) : PreparedStockValid B V P' (reP S) := by
  subst hP; exact hS

lemma reP_locAdj {P P' : StockParams (Fin k) (Fin k)} {S : PreparedStock P} (hP : P = P')
    (h : LocAdj S) : LocAdj (reP (P' := P') S) := by
  subst hP; exact h

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The stock's parameters are those of the stage.** -/
lemma P_eq_stockP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) :
    r.v2.P = stockP inp hk := by
  have hm := hr.v2.P_m
  have hf := hr.v2.P_frame
  have hp := hr.v2.P_prec
  have hkk := hr.v2.P_k
  rw [← mS_eq hinp] at hm
  revert hm hf hp hkk
  generalize r.v2.P = P
  intro hm hf hp hkk
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨h4, h5, h6⟩ := hp
  cases P
  simp only at hm h1 h2 h3 h4 h5 h6 hkk
  subst hm h1 h2 h3 h4 h5 h6 hkk
  rfl

/-- `d_j ≤ m_j`: the floor of `K / T_j` is at most its ceiling. -/
lemma cutoffD_le_stockM (K j : ℕ) : GlobalComplexity.cutoffD K j ≤ GlobalComplexity.stockM K j := by
  unfold GlobalComplexity.cutoffD GlobalComplexity.stockM
  have := GlobalComplexity.scaleT_pos j
  exact Nat.div_le_div_right (by omega)

/-- The heads of the one-piece regime number at most `10 m`. -/
lemma J_card_le (hr : r.Valid j₀ V inp) {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OracleDenseFineRootComplete.OPReg inp r s₀ J) : J.card ≤ 10 * r.v2.P.m := by
  rw [hreg.card, hr.v2.P_m]
  have := cutoffD_le_stockM K inp.j
  omega

/-- **The public stock has room for the heads**: `9 + |J| ≤ 500 m + 50`. -/
lemma pubCount_ge (hr : r.Valid j₀ V inp) {s₀ : Fin r.v2.lay.S.numForeground}
    {J : Finset (Fin k)} (hreg : OracleDenseFineRootComplete.OPReg inp r s₀ J) :
    9 + J.card ≤ r.v2.lay.S.publicStockCount := by
  have h1 := hr.v2.stock_valid.hOrigRemainingGe
  have h2 := hr.v2.stock_valid.hOrigLePubCount
  have h3 := J_card_le hr hreg
  have h4 := hr.v2.P_m_le.1
  omega

/-- The position of head `h` in the public stock: `8` plus the number of heads of `J \ {h₀}`
below `h`. -/
def pubPos (J : Finset (Fin k)) (h₀ h : Fin k) : ℕ := 8 + ((J.erase h₀).filter (· < h)).card

/-- **The backup of head `h`**: the public slot at position `pubPos J h₀ h`. -/
noncomputable def pubSlot {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (J : Finset (Fin k)) (h₀ h : Fin k) : CakeSlot :=
  if hlt : pubPos J h₀ h < S.publicStockCount then S.publicStock ⟨_, hlt⟩ else S.Wc

lemma eight_le_pubPos (J : Finset (Fin k)) (h₀ h : Fin k) : 8 ≤ pubPos J h₀ h :=
  Nat.le_add_right 8 _

lemma pubPos_le (J : Finset (Fin k)) (h₀ h : Fin k) : pubPos J h₀ h ≤ 8 + J.card := by
  unfold pubPos
  have h1 := Finset.card_filter_le (J.erase h₀) (· < h)
  have h2 := Finset.card_erase_le (s := J) (a := h₀)
  omega

/-- Two heads of `J \ {h₀}` have different positions. -/
lemma pubPos_inj {J : Finset (Fin k)} {h₀ h h' : Fin k} (hh : h ∈ J.erase h₀)
    (hh' : h' ∈ J.erase h₀) (hne : h ≠ h') : pubPos J h₀ h ≠ pubPos J h₀ h' := by
  have key : ∀ x y : Fin k, x ∈ J.erase h₀ → y ∈ J.erase h₀ → x < y →
      ((J.erase h₀).filter (· < x)).card < ((J.erase h₀).filter (· < y)).card := by
    intro x y hx hy hxy
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hxy⟩
    · have : x ∈ (J.erase h₀).filter (· < x) := hsub (Finset.mem_filter.mpr ⟨hx, hxy⟩)
      exact lt_irrefl x (Finset.mem_filter.mp this).2
  unfold pubPos
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := key h h' hh hh' hlt; omega
  · have := key h' h hh' hh hlt; omega

section Stock

variable {P : StockParams (Fin k) (Fin k)} {B : EntranceBank n (Fin k)} {S : PreparedStock P}
  {J : Finset (Fin k)} {h₀ : Fin k}

lemma pubPos_lt (hc : 9 + J.card ≤ S.publicStockCount) (h : Fin k) :
    pubPos J h₀ h < S.publicStockCount := by
  have := pubPos_le J h₀ h; omega

lemma pubSlot_eq (hc : 9 + J.card ≤ S.publicStockCount) (h : Fin k) :
    pubSlot S J h₀ h = S.publicStock ⟨pubPos J h₀ h, pubPos_lt hc h⟩ := by
  unfold pubSlot
  rw [dite_eq_left (pubPos_lt hc h)]

variable (hS : PreparedStockValid B V P S) (hc : 9 + J.card ≤ S.publicStockCount)
include hS hc

/-- **The backups of two heads are disjoint.** -/
lemma pubSlot_disj {h h' : Fin k} (hh : h ∈ J.erase h₀) (hh' : h' ∈ J.erase h₀) (hne : h ≠ h') :
    Disjoint (pubSlot S J h₀ h).toSet (pubSlot S J h₀ h').toSet := by
  rw [pubSlot_eq hc, pubSlot_eq hc]
  refine hS.hDisjPub fun e => ?_
  exact pubPos_inj hh hh' hne (congrArg Fin.val e)

/-- **A backup is disjoint from every piece of the layouts' stock.** -/
lemma pubSlot_disj_atom (h : Fin k) (x : AIdx k S.numForeground) :
    Disjoint (pubSlot S J h₀ h).toSet (atom S x).toSet := by
  rw [pubSlot_eq hc]
  set p : Fin S.publicStockCount := ⟨pubPos J h₀ h, pubPos_lt hc h⟩
  cases x with
  | sp i =>
      obtain ⟨q, hq, hqe⟩ := sp_eq_pub hS i
      show Disjoint _ (S.specialSlots.slotAt i).toSet
      rw [hqe]
      refine hS.hDisjPub fun e => ?_
      have h1 : p.val = q.val := congrArg Fin.val e
      have h2 := eight_le_pubPos J h₀ h
      have h3 := i.isLt
      simp only [p] at h1
      omega
  | home t b => exact hS.hDisjPubHome p (t, b)
  | arm s b => exact (arm_disj_pub hS s b p).symm
  | baseR => exact (hS.hDisjBaseAll.1 p).symm
  | c0 => exact ((hS.hDisjWcAll.2.1 p).symm).mono_right (C0_sub_Wc hS)

lemma pubSlot_sub (h : Fin k) : (pubSlot S J h₀ h).toSet ⊆ B.bank.toSet := by
  rw [pubSlot_eq hc]; exact hS.hPubSub _

end Stock

/-- **Every backup is within `η c_a` of `Q_s` in every row** (Section C.2 for fine stock). -/
theorem pub_near_Q (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {J : Finset (Fin k)}
    (hc : 9 + J.card ≤ r.v2.lay.S.publicStockCount) (h₀ h : Fin k)
    (s : Fin r.v2.lay.S.numForeground) (a : Fin k) :
    |inp.mval V a (pubSlot r.v2.lay.S J h₀ h).toSet -
        inp.mval V a (r.v2.lay.S.fgRight s).toSet| ≤
      r.v2.P.η * OracleDenseFineRootNonNeutral.resC r a := by
  have hS := hr.v2.stock_valid
  have hsv := hr.v2.sv_eq
  have hpos := sv_pos hinp hsv
  have hW := hinp.mval_pos a
  have h1 := ((hS.hFine hfine).2 s).2.2 ⟨pubPos J h₀ h, pubPos_lt hc h⟩ a
  rw [← pubSlot_eq hc, c2Bank_normVal hsv hpos, c2Bank_normVal hsv hpos, ← sub_div, abs_div,
    abs_of_pos hW, div_le_iff₀ hW] at h1
  unfold OracleDenseFineRootNonNeutral.resC
  rw [hr.v2.c0_eq]
  linarith

end PublicBackups

/-! ## Part 2: The one-piece placement with public backups pays

Here we want the payment of Section E.4 for the placement that puts `P = P_{s₀}` at a head
`h₀ ∈ J` and the public backup of every other head of `J` at that head. In
`OracleDenseFineRootFinish.opPaysJ`, what is left for the exit is the backup bound at the readers
of the two changed columns, and an affordable matching of the saved table. With public backups,
the backup bound holds in every row (`pub_near_Q`), so it no longer restricts the head `h₀`
(`opPubPays`). -/

section OnePiecePub

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334 (OnePiece onePiecePlacement opBase opZ Placement)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (gOP)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (OPFacts opPaysJ)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)

variable {n K k : ℕ}

/-- **The backups at title `t`**: the public slot of `t` if `t` is a head of `J` other than
`h₀`, and nothing otherwise. -/
noncomputable def pubAt {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (J : Finset (Fin k)) (h₀ t : Fin k) : List CakeSlot :=
  if t ∈ J.erase h₀ then [pubSlot S J h₀ t] else []

/-- **The one-piece placement with public backups** (Section E.4): the fixed holdings `base`,
`P = P_{s₀}` at `h₀`, the comparison piece `Q = Q_{s₀}`, and the public backup at every other
head of `J`. -/
noncomputable def opPub (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground)
    (J : Finset (Fin k)) (h₀ : Fin k) (base : Fin k → List CakeSlot) : OnePiece k where
  base := base
  Pc := r.v2.lay.S.fgLeft s₀
  Qc := r.v2.lay.S.fgRight s₀
  D := pubAt r.v2.lay.S J h₀
  J := J
  h₀ := h₀

lemma pubAt_of_mem {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} {J : Finset (Fin k)}
    {h₀ t : Fin k} (ht : t ∈ J.erase h₀) : pubAt S J h₀ t = [pubSlot S J h₀ t] :=
  ite_eq_left ht

lemma pubAt_of_not_mem {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
    {J : Finset (Fin k)} {h₀ t : Fin k} (ht : t ∉ J.erase h₀) : pubAt S J h₀ t = [] :=
  ite_eq_right ht

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The public backups are near `Q` in every row**, within `6 η c_a`, the tolerance of
`opPaysJ`. -/
theorem pub_DQ (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J)
    (h₀ : Fin k) (base : Fin k → List CakeSlot) :
    ∀ h ∈ J, h ≠ (opPub r s₀ J h₀ base).h₀ → ∀ a,
      (a ∈ inp.G.readers h ∨ a ∈ inp.G.readers (opPub r s₀ J h₀ base).h₀) →
      |inp.mval V a (TK.slotListSet ((opPub r s₀ J h₀ base).D h)) -
          inp.mval V a (opPub r s₀ J h₀ base).Qc.toSet| ≤ 6 * r.v2.P.η * resC r a := by
  intro h hh hne a _
  have hhe : h ∈ J.erase h₀ := Finset.mem_erase.mpr ⟨hne, hh⟩
  have hc := pubCount_ge hr hreg
  show |inp.mval V a (TK.slotListSet (pubAt r.v2.lay.S J h₀ h)) -
      inp.mval V a (r.v2.lay.S.fgRight s₀).toSet| ≤ _
  rw [pubAt_of_mem hhe, TK.slotListSet_singleton]
  have h1 := pub_near_Q hinp hr hfine hc h₀ h s₀ a
  have h2 : 0 ≤ r.v2.P.η * resC r a := (abs_nonneg _).trans h1
  linarith

/-- **The one-piece placement with public backups pays** (Section E.4 and Proposition 3.3.5),
given the facts of the funded exit of Section F.5, a head `h₀ ∈ J`, a valid placement paid from
the anchor alone, and a perfect matching of the saved table with shortfall `t₀ ≤ 1 / (16 k²)`. -/
theorem opPubPays (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J)
    {u : Fin k} {D : SmallEData k} (hF : OPFacts V inp r s₀ J u D)
    (hRV : ∀ a, D.RV a = inp.mval V a D.R.toSet) (hk : 0 < k) {acct : EnclosedAccount k}
    {h₀ : Fin k} (hh₀ : h₀ ∈ J) {base : Fin k → List CakeSlot}
    (hPl : (onePiecePlacement hk acct D.R [] (opPub r s₀ J h₀ base)
      (gOP k / (10000 * (k : ℝ)))).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty) {M₀ : Fin k ≃ Fin k}
    (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp [D.R] (opPub r s₀ J h₀ base)) M₀ a ≤ t₀)
    (ht0 : 0 ≤ t₀) (hsmall : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1) :
    (onePiecePlacement hk acct D.R [] (opPub r s₀ J h₀ base)
      (gOP k / (10000 * (k : ℝ)))).Pays V inp hM :=
  opPaysJ hinp hdense hedges hr hreg hF hRV hk rfl hh₀ rfl rfl hPl hM
    (pub_DQ hinp hr hfine hreg h₀ base) hM₀ ht₀ ht0 hsmall

/-- The first head of `J`, where `P` sits. -/
noncomputable def headOf (J : Finset (Fin k)) (hJ : J.Nonempty) : Fin k := J.min' hJ

lemma headOf_mem (J : Finset (Fin k)) (hJ : J.Nonempty) : headOf J hJ ∈ J := J.min'_mem hJ

end OnePiecePub

/-! ## Part 3: The layouts of the one-piece trial

The trial places `P_{s₀}` at `h₀` and the backup of every other head of `J` at that head, and
keeps everything else of `OracleDensePrelimV2`: every title holds its base grant, its shell grant
and its two home backups, the depot holds the other arms, the whole special slots and the
leftover. Since the backups now sit at the heads, the leftover is the stock's leftover without
them (`loOP`). We take the layout data of `OracleDensePrelimV2` (`LayV2`), with the arms at the
sites `opSite`, and add the backups to the heads (`placedTOP`).

To see that each layout still covers the working slot, we compare it with the layout whose depot
holds the whole leftover. That layout covers the slot by `layoutV2_cover`. Moving pieces of the
depot's leftover to other titles keeps a cover, as long as the moved pieces and the rest of the
leftover are disjoint (`slotCover_move`). -/

section MoveCover

open OracleDenseC2Prelim

variable {k : ℕ}

/-- **Moving pieces out of the depot's leftover keeps a cover.** Suppose title `d` holds the
leftover `lo` after its other pieces. If `lo` splits into a disjoint list `lo'` and pieces `xs t`,
pairwise disjoint and disjoint from `lo'`, then handing `xs t` to title `t` and keeping `lo'` at
`d` still covers the slot. -/
theorem slotCover_move {W : CakeSlot} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover W g rest) (d : Fin k) (pre : Fin k → List CakeSlot) (lo lo' : List CakeSlot)
    (xs : Fin k → List CakeSlot)
    (hg : ∀ t, g t = pre t ++ (if t = d then lo else []))
    (hlo' : PW lo') (hxs : ∀ t, PW (xs t))
    (hset : TK.slotListSet lo = TK.slotListSet lo' ∪ ⋃ t, TK.slotListSet (xs t))
    (hd1 : ∀ t, Disjoint (TK.slotListSet lo') (TK.slotListSet (xs t)))
    (hd2 : ∀ t t', t ≠ t' → Disjoint (TK.slotListSet (xs t)) (TK.slotListSet (xs t'))) :
    SlotCover W (fun t => pre t ++ (if t = d then lo' else []) ++ xs t) rest := by
  have hgd : TK.slotListSet lo ⊆ TK.slotListSet (g d) := by
    rw [hg d, ite_eq_left rfl, TK.slotListSet_append]; exact Set.subset_union_right
  have hpre : ∀ t, TK.slotListSet (pre t) ⊆ TK.slotListSet (g t) := by
    intro t; rw [hg t, TK.slotListSet_append]; exact Set.subset_union_left
  have hlo'_sub : TK.slotListSet lo' ⊆ TK.slotListSet lo := by
    rw [hset]; exact Set.subset_union_left
  have hxs_sub : ∀ t, TK.slotListSet (xs t) ⊆ TK.slotListSet lo := by
    intro t; rw [hset]
    exact Set.subset_union_of_subset_right
      (Set.subset_iUnion (fun t => TK.slotListSet (xs t)) t) _
  have hpreLo : ∀ t, Disjoint (TK.slotListSet (pre t)) (TK.slotListSet lo) := by
    intro t
    by_cases ht : t = d
    · subst ht
      have hpw := h.grants_pw t
      rw [hg t, ite_eq_left rfl] at hpw
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨T, hT, hzT⟩ := mem_sls.mp hz1
      obtain ⟨T', hT', hzT'⟩ := mem_sls.mp hz2
      exact Set.disjoint_left.mp ((List.pairwise_append.mp hpw).2.2 T hT T' hT') hzT hzT'
    · exact ((h.grants_disj ht).mono_left (hpre t)).mono_right hgd
  have hmem : ∀ t z, z ∈ TK.slotListSet (pre t ++ (if t = d then lo' else []) ++ xs t) →
      z ∈ TK.slotListSet (pre t) ∨ (t = d ∧ z ∈ TK.slotListSet lo') ∨
        z ∈ TK.slotListSet (xs t) := by
    intro t z hz
    rw [TK.slotListSet_append, TK.slotListSet_append] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl hz
    · split_ifs at hz with ht
      · exact Or.inr (Or.inl ⟨ht, hz⟩)
      · simp at hz
    · exact Or.inr (Or.inr hz)
  refine ⟨fun t => ?_, h.rest_pw, fun t t' htt => ?_, fun t => ?_, ?_⟩
  · have hpw := h.grants_pw t
    rw [hg t] at hpw
    have hpw0 : PW (pre t) := (List.pairwise_append.mp hpw).1
    refine pw_append' (pw_append' hpw0 ?_ ?_) (hxs t) ?_
    · split_ifs
      · exact hlo'
      · exact List.Pairwise.nil
    · split_ifs
      · exact (hpreLo t).mono_right hlo'_sub
      · simp
    · rw [TK.slotListSet_append]
      refine Disjoint.union_left ((hpreLo t).mono_right (hxs_sub t)) ?_
      split_ifs
      · exact hd1 t
      · simp
  · show Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hmem t z hz with h1 | ⟨htd, h1⟩ | h1 <;>
      rcases hmem t' z hz' with h2 | ⟨htd', h2⟩ | h2
    · exact Set.disjoint_left.mp (h.grants_disj htt) (hpre t h1) (hpre t' h2)
    · exact Set.disjoint_left.mp (hpreLo t) h1 (hlo'_sub h2)
    · exact Set.disjoint_left.mp (hpreLo t) h1 (hxs_sub t' h2)
    · exact Set.disjoint_left.mp (hpreLo t') h2 (hlo'_sub h1)
    · exact htt (htd.trans htd'.symm)
    · exact Set.disjoint_left.mp (hd1 t') h1 h2
    · exact Set.disjoint_left.mp (hpreLo t') h2 (hxs_sub t h1)
    · exact Set.disjoint_left.mp (hd1 t) h2 h1
    · exact Set.disjoint_left.mp (hd2 t t' htt) h1 h2
  · rw [Set.disjoint_left]
    intro z hz hz'
    have hrd := h.grants_rest_disj
    rcases hmem t z hz with h1 | ⟨-, h1⟩ | h1
    · exact Set.disjoint_left.mp (hrd t) (hpre t h1) hz'
    · exact Set.disjoint_left.mp (hrd d) (hgd (hlo'_sub h1)) hz'
    · exact Set.disjoint_left.mp (hrd d) (hgd (hxs_sub t h1)) hz'
  · rw [← h.cover]
    congr 1
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, hz⟩
      rcases hmem t z hz with h1 | ⟨-, h1⟩ | h1
      · exact ⟨t, hpre t h1⟩
      · exact ⟨d, hgd (hlo'_sub h1)⟩
      · exact ⟨d, hgd (hxs_sub t h1)⟩
    · rintro ⟨t, hz⟩
      rw [hg t, TK.slotListSet_append] at hz
      rcases hz with hz | hz
      · exact ⟨t, by
          rw [TK.slotListSet_append, TK.slotListSet_append]; exact Or.inl (Or.inl hz)⟩
      · split_ifs at hz with ht
        · rw [hset] at hz
          rcases hz with hz | hz
          · refine ⟨d, ?_⟩
            rw [TK.slotListSet_append, TK.slotListSet_append, ite_eq_left rfl]
            exact Or.inl (Or.inr hz)
          · obtain ⟨t'', hz⟩ := Set.mem_iUnion.mp hz
            exact ⟨t'', by rw [TK.slotListSet_append]; exact Or.inr hz⟩
        · simp at hz

end MoveCover

section LeftoverOP

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The backups of the heads of `J` other than `h₀`, as a list. -/
noncomputable def pubList (S : PreparedStock P) (J : Finset (Fin k)) (h₀ : Fin k) :
    List CakeSlot :=
  (J.erase h₀).toList.map (pubSlot S J h₀)

/-- **The leftover of the one-piece trial**: the stock's leftover without the backups. -/
noncomputable def loOP (S : PreparedStock P) (W : CakeSlot) (J : Finset (Fin k)) (h₀ : Fin k) :
    List CakeSlot :=
  subtractAll (loV2 S W) (pubList S J h₀)

variable {S : PreparedStock P} {J : Finset (Fin k)} {h₀ : Fin k}

lemma mem_pubList_set {z : ℝ} :
    z ∈ TK.slotListSet (pubList S J h₀) ↔ ∃ t ∈ J.erase h₀, z ∈ (pubSlot S J h₀ t).toSet := by
  rw [mem_sls]
  simp only [pubList, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨T, ⟨t, ht, rfl⟩, hz⟩; exact ⟨t, ht, hz⟩
  · rintro ⟨t, ht, hz⟩; exact ⟨_, ⟨t, ht, rfl⟩, hz⟩

lemma mem_pubAt_set {z : ℝ} {t : Fin k} :
    z ∈ TK.slotListSet (pubAt S J h₀ t) ↔ t ∈ J.erase h₀ ∧ z ∈ (pubSlot S J h₀ t).toSet := by
  unfold pubAt
  split_ifs with ht <;> simp [ht]

lemma pubList_eq_iUnion :
    TK.slotListSet (pubList S J h₀) = ⋃ t, TK.slotListSet (pubAt S J h₀ t) := by
  ext z
  rw [mem_pubList_set, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hz⟩; exact ⟨t, mem_pubAt_set.mpr ⟨ht, hz⟩⟩
  · rintro ⟨t, hz⟩; exact ⟨t, (mem_pubAt_set.mp hz).1, (mem_pubAt_set.mp hz).2⟩

lemma pubAt_pw (t : Fin k) : PW (pubAt S J h₀ t) := by
  unfold pubAt
  split_ifs
  · exact List.pairwise_singleton _ _
  · exact List.Pairwise.nil

lemma length_pubAt (t : Fin k) : (pubAt S J h₀ t).length = if t ∈ J.erase h₀ then 1 else 0 := by
  unfold pubAt; split_ifs <;> rfl

lemma length_pubList : (pubList S J h₀).length ≤ J.card := by
  unfold pubList
  rw [List.length_map, Finset.length_toList]
  exact Finset.card_erase_le

lemma loOP_pw (hadj : LocAdj S) (W : CakeSlot) : PW (loOP S W J h₀) :=
  subtractAll_pw (loV2_pw hadj W) _

lemma loOP_set (W : CakeSlot) :
    TK.slotListSet (loOP S W J h₀) = TK.slotListSet (loV2 S W) \ TK.slotListSet (pubList S J h₀) :=
  subtractAll_set _ _

/-- **The leftover of the trial has `O(m)` slots.** -/
lemma loOP_length {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}
    (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot) :
    (loOP S W J h₀).length ≤ 604 * P.m + 24 + J.card := by
  have h1 := subtractAll_length (loV2_pw hadj W) (pubList S J h₀)
  have h2 := loV2_length hS hadj W
  have h3 := length_pubList (S := S) (J := J) (h₀ := h₀)
  unfold loOP
  omega

variable {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}

/-- **The backups lie in the stock's leftover**: inside the working slot and outside every piece
of the layouts' stock. -/
lemma pub_sub_loV2 (hS : PreparedStockValid B V P S) (hadj : LocAdj S)
    (hc : 9 + J.card ≤ S.publicStockCount) (t : Fin k) :
    (pubSlot S J h₀ t).toSet ⊆ TK.slotListSet (loV2 S B.bank) := by
  rw [loV2_set hS hadj]
  intro z hz
  refine ⟨pubSlot_sub hS hc t hz, fun hU => ?_⟩
  unfold Ulist at hU
  rw [slotListSet_map_atoms] at hU
  simp only [Set.mem_iUnion, exists_prop] at hU
  obtain ⟨x, -, hx⟩ := hU
  exact Set.disjoint_left.mp (pubSlot_disj_atom hS hc t x) hz hx

lemma loV2_split (hS : PreparedStockValid B V P S) (hadj : LocAdj S)
    (hc : 9 + J.card ≤ S.publicStockCount) :
    TK.slotListSet (loV2 S B.bank) =
      TK.slotListSet (loOP S B.bank J h₀) ∪ ⋃ t, TK.slotListSet (pubAt S J h₀ t) := by
  rw [loOP_set, ← pubList_eq_iUnion]
  refine (Set.sdiff_union_of_subset ?_).symm
  intro z hz
  obtain ⟨t, -, hz⟩ := mem_pubList_set.mp hz
  exact pub_sub_loV2 hS hadj hc t hz

lemma loOP_disj_pubAt (W : CakeSlot) (t : Fin k) :
    Disjoint (TK.slotListSet (loOP S W J h₀)) (TK.slotListSet (pubAt S J h₀ t)) := by
  rw [loOP_set, Set.disjoint_left]
  intro z hz hz'
  refine hz.2 ?_
  rw [pubList_eq_iUnion]
  exact Set.mem_iUnion.mpr ⟨t, hz'⟩

lemma pubAt_disj (hS : PreparedStockValid B V P S) (hc : 9 + J.card ≤ S.publicStockCount)
    {t t' : Fin k} (htt : t ≠ t') :
    Disjoint (TK.slotListSet (pubAt S J h₀ t)) (TK.slotListSet (pubAt S J h₀ t')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨ht, hz⟩ := mem_pubAt_set.mp hz
  obtain ⟨ht', hz'⟩ := mem_pubAt_set.mp hz'
  exact Set.disjoint_left.mp (pubSlot_disj hS hc ht ht' htt) hz hz'

end LeftoverOP

section LayoutOP

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- **The sites of the trial's arms**: `P_{s₀}` at `h₀`, and every other arm at the depot `d`. -/
def opSite {nf : ℕ} (s₀ : Fin nf) (h₀ d : Fin k) : Fin nf → Fin 2 → Fin k :=
  fun s b => if s = s₀ ∧ b = 0 then h₀ else d

/-- **The pieces of title `t` in layout `a` of the trial**, each with its reference fraction:
those of the layout data `L`, and the backup of `t` if `t` is a head of `J` other than `h₀`. -/
noncomputable def placedTOP (L : LayV2 k P) (J : Finset (Fin k)) (h₀ : Fin k) (a : Fin 2)
    (t : Fin k) : List (CakeSlot × ℝ) :=
  OracleDensePrelimV2.placedT L a t ++ (pubAt L.S J h₀ t).map fun T => (T, L.F)

/-- The pieces of title `t` in layout `a` of the trial. -/
noncomputable def placedOP (L : LayV2 k P) (J : Finset (Fin k)) (h₀ : Fin k) (a : Fin 2)
    (t : Fin k) : List CakeSlot :=
  (placedTOP L J h₀ a t).map Prod.fst

lemma placedOP_eq (L : LayV2 k P) (J : Finset (Fin k)) (h₀ : Fin k) (a : Fin 2) (t : Fin k) :
    placedOP L J h₀ a t = OracleDensePrelimV2.placedL L a t ++ pubAt L.S J h₀ t := by
  unfold placedOP placedTOP OracleDensePrelimV2.placedL
  rw [List.map_append, List.map_map]
  simp [Function.comp_def]

/-- The layout data with the whole leftover of the stock at the depot. -/
noncomputable def lay0 (L : LayV2 k P) (W : CakeSlot) : LayV2 k P :=
  { L with depT := (loV2 L.S W).map fun T => (T, (0 : ℝ)) }

/-- **What the cuts and the stock give about the trial's layout data**: those of `LayOKV2`, with
the trial's leftover at the depot, and room for the backups in the public stock. -/
structure LayOKOP (L : LayV2 k P) (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation)
    (ne : Bool) (J : Finset (Fin k)) (h₀ : Fin k) : Prop where
  hk : 1 ≤ k
  stock : PreparedStockValid B V P L.S
  adj : LocAdj L.S
  sgT : ∀ a t, (L.sg a t).toSet ⊆ (atom L.S (.sp (tI a))).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (L.sg a t).toSet (L.sg a t').toSet
  sgU : ∀ a, ⋃ t, (L.sg a t).toSet = (atom L.S (.sp (tI a))).toSet
  baseS : ∀ t, (L.base t).toSet ⊆ (atom L.S .baseR).toSet
  baseD : Pairwise fun t t' : Fin k => Disjoint (L.base t).toSet (L.base t').toSet
  baseU : ⋃ t, (L.base t).toSet = (atom L.S .baseR).toSet
  dep : L.depT.map Prod.fst = loOP L.S B.bank J h₀
  ne_eq : ne = false → L.S.C0.toSet = ∅
  cnt : 9 + J.card ≤ L.S.publicStockCount

variable {L : LayV2 k P} {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool}
  {J : Finset (Fin k)} {h₀ : Fin k}

/-- The layout with the whole leftover at the depot is a layout of `OracleDensePrelimV2`. -/
lemma LayOKOP.toLay0 (h : LayOKOP L B V ne J h₀) : LayOKV2 (lay0 L B.bank) B V ne where
  hk := h.hk
  stock := h.stock
  adj := h.adj
  sgT := h.sgT
  sgD := h.sgD
  sgU := h.sgU
  baseS := h.baseS
  baseD := h.baseD
  baseU := h.baseU
  dep := by simp [lay0, List.map_map, Function.comp_def]
  ne_eq := h.ne_eq

/-- **Each layout of the trial covers the working slot.** -/
theorem layoutOP_cover (h : LayOKOP L B V ne J h₀) (a : Fin 2) :
    SlotCover B.bank (placedOP L J h₀ a) (restV2 L ne a) := by
  have hV : SlotCover B.bank (OracleDensePrelimV2.placedL (lay0 L B.bank) a) (restV2 L ne a) :=
    layoutV2_cover h.toLay0 a
  have hg : ∀ t, OracleDensePrelimV2.placedL (lay0 L B.bank) a t =
      ([L.base t, L.sg a t] ++ (heldAt L a t).map (atom L.S)) ++
        (if t = L.d then loV2 L.S B.bank else []) := by
    intro t
    rw [OracleDensePrelimV2.placedL_eq]
    have e : (lay0 L B.bank).depT.map Prod.fst = loV2 L.S B.bank := by
      simp [lay0, List.map_map, Function.comp_def]
    rw [e]
    rfl
  have hmv := slotCover_move hV L.d (fun t => [L.base t, L.sg a t] ++ (heldAt L a t).map (atom L.S))
    (loV2 L.S B.bank) (loOP L.S B.bank J h₀) (pubAt L.S J h₀) hg (loOP_pw h.adj _)
    (fun t => pubAt_pw t) (loV2_split h.stock h.adj h.cnt) (fun t => loOP_disj_pubAt _ t)
    (fun t t' htt => pubAt_disj h.stock h.cnt htt)
  have e : placedOP L J h₀ a = fun t => [L.base t, L.sg a t] ++ (heldAt L a t).map (atom L.S) ++
      (if t = L.d then loOP L.S B.bank J h₀ else []) ++ pubAt L.S J h₀ t := by
    funext t
    rw [placedOP_eq, OracleDensePrelimV2.placedL_eq, h.dep]
  rw [e]
  exact hmv

/-- The pieces of a title of the trial are pairwise disjoint. -/
lemma placedOP_pw (h : LayOKOP L B V ne J h₀) (a : Fin 2) (t : Fin k) :
    PW (placedOP L J h₀ a t) :=
  (layoutOP_cover h a).grants_pw t

lemma placedL_sub_placedOP {a : Fin 2} {t : Fin k} {T : CakeSlot} (hT : T ∈ OracleDensePrelimV2.placedL L a t) :
    T ∈ placedOP L J h₀ a t := by
  rw [placedOP_eq]; exact List.mem_append_left _ hT

lemma pub_mem_placedOP {a : Fin 2} {t : Fin k} (ht : t ∈ J.erase h₀) :
    pubSlot L.S J h₀ t ∈ placedOP L J h₀ a t := by
  rw [placedOP_eq, pubAt_of_mem ht]; simp

end LayoutOP

/-! ### Base targets and the tests of the trial

Each title's base target is its common share plus its subsidy, minus the reference fractions of
its other pieces, as in `OracleDensePrelimV2.βV2`, and now also minus `F` at every head that holds
a backup. The common share grows by `F / k` per backup, so the targets still add up to the
reference share of the base remainder (`sum_βOP`). -/

section TargetsOP

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The common share of every title in the trial. -/
noncomputable def cShareOP (hk : 1 ≤ k) (nf : ℕ) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ))
    (nJ : ℕ) : ℝ :=
  cShareV2 inp hk nf p depT + (nJ : ℝ) * Fm k / k

/-- **Base target** of title `t` in the trial. -/
noncomputable def βOP (hk : 1 ≤ k) {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) (J : Finset (Fin k)) (h₀ t : Fin k) : ℝ :=
  cShareOP inp hk nf p depT (J.erase h₀).card + p t - 2 * Fm k - Fm k / k -
    (nArmOf site (depot₀ inp) t : ℝ) * Fm k - (if t ∈ J.erase h₀ then Fm k else 0) -
    (if t = depot₀ inp then 6 * Fm k + φV depT else 0)

/-- The layout data of the trial. -/
noncomputable def mkLayOP {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (β : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) (site : Fin S.numForeground → Fin 2 → Fin k) : LayV2 k P :=
  ⟨S, sg, base, β, depT, site, depot₀ inp, Fm k⟩

/-- Every audience reader of a title tests each piece that either layout of the trial places
there. -/
noncomputable def layTestsOP {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P)
    (J : Finset (Fin k)) (h₀ : Fin k) : List (Test k) :=
  (List.finRange k).flatMap fun t => (readerReps inp t).toList.flatMap fun r =>
    (placedTOP L J h₀ 0 t ++ placedTOP L J h₀ 1 t).map fun x => (⟨r, x.1, x.2⟩ : Test k)

variable {inp}

lemma sum_βOP (hk : 1 ≤ k) {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) (J : Finset (Fin k)) (h₀ : Fin k) :
    ∑ t, βOP inp hk site p depT J h₀ t = 1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  have hs : ∑ t, (nArmOf site (depot₀ inp) t : ℝ) = 2 * nf := by
    rw [← Nat.cast_sum, sum_nArmOf]; push_cast; ring
  have hJ : ∑ t : Fin k, (if t ∈ J.erase h₀ then Fm k else 0) = ((J.erase h₀).card : ℝ) * Fm k := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hV := sum_βV2 (inp := inp) hk site p depT
  unfold βV2 at hV
  unfold βOP cShareOP
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hJ] at hV ⊢
  field_simp at hV ⊢
  linarith

variable {V : Fin n → CakeValuation} {j₀ : ℕ}

lemma length_placedTOP {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (J : Finset (Fin k))
    (h₀ : Fin k) (a : Fin 2) (t : Fin k) :
    (placedTOP L J h₀ a t).length = (OracleDensePrelimV2.placedT L a t).length + if t ∈ J.erase h₀ then 1 else 0 := by
  unfold placedTOP
  rw [List.length_append, List.length_map, length_pubAt]

lemma placedTOP_snd_sum {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (J : Finset (Fin k))
    (h₀ : Fin k) (a : Fin 2) (t : Fin k) :
    ((placedTOP L J h₀ a t).map Prod.snd).sum =
      ((OracleDensePrelimV2.placedT L a t).map Prod.snd).sum + if t ∈ J.erase h₀ then L.F else 0 := by
  unfold placedTOP pubAt
  split_ifs <;> simp

/-- **The reference fractions at every title of the trial add up to the title's share plus its
subsidy.** -/
lemma refSumOP (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ))
    (J : Finset (Fin k)) (h₀ : Fin k) (a : Fin 2) (t : Fin k) :
    ((placedTOP (mkLayOP inp S sg base (βOP inp hk site p depT J h₀) depT site) J h₀ a t).map
        Prod.snd).sum = cShareOP inp hk S.numForeground p depT (J.erase h₀).card + p t := by
  rw [placedTOP_snd_sum, OracleDensePrelimV2.placedT_snd_sum, length_heldAt]
  simp only [mkLayOP, βOP]
  by_cases ht : t = depot₀ inp
  · simp only [ht, ite_true]; push_cast; split_ifs <;> ring
  · simp only [ht, ite_false]; push_cast; split_ifs <;> ring

lemma mem_layTestsOP {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {J : Finset (Fin k)}
    {h₀ : Fin k} {i t : Fin k} (hit : (i, t) ∈ inp.G.edges) {a : Fin 2} {x : CakeSlot × ℝ}
    (hx : x ∈ placedTOP L J h₀ a t) :
    (⟨inp.clsRep (inp.cls i), x.1, x.2⟩ : Test k) ∈ layTestsOP inp L J h₀ := by
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
  refine List.mem_flatMap.mpr ⟨inp.clsRep (inp.cls i), ?_, ?_⟩
  · rw [Finset.mem_toList]
    exact Finset.mem_image.mpr ⟨i, BipOpenGraph.mem_readers.mpr hit, rfl⟩
  · refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    fin_cases a
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx

lemma mem_layTestsOP_iff {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {J : Finset (Fin k)}
    {h₀ : Fin k} {τ : Test k} (hτ : τ ∈ layTestsOP inp L J h₀) :
    ∃ t, ∃ a : Fin 2, τ.row ∈ readerReps inp t ∧ (τ.slot, τ.frac) ∈ placedTOP L J h₀ a t := by
  unfold layTestsOP at hτ
  simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, List.mem_map,
    List.mem_append] at hτ
  obtain ⟨t, r, hr, x, hx, rfl⟩ := hτ
  rcases hx with hx | hx
  · exact ⟨t, 0, hr, hx⟩
  · exact ⟨t, 1, hr, hx⟩

lemma length_layTestsOP {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (J : Finset (Fin k))
    (h₀ : Fin k) :
    (layTestsOP inp L J h₀).length =
      ∑ t, (readerReps inp t).card * ((placedTOP L J h₀ 0 t).length +
        (placedTOP L J h₀ 1 t).length) := by
  unfold layTestsOP
  simp only [List.length_flatMap, List.length_map, List.length_append, List.map_const',
    List.sum_replicate, Finset.length_toList, smul_eq_mul]
  rw [← Fin.sum_univ_def]

/-- **Score transfer in the trial.** If the tests pass and a title holds at most `20 k` pieces,
the row's normalized value of the title's pieces is the sum of their reference fractions up to
`5 δ_s`. -/
theorem placedOP_transfer (hinp : inp.Valid j₀ V) {P : StockParams (Fin k) (Fin k)}
    {L : LayV2 k P} {J : Finset (Fin k)} {h₀ : Fin k}
    (hpass : ∀ τ ∈ layTestsOP inp L J h₀, ¬ TestFails V inp τ) (a : Fin 2)
    {row t : Fin k} (hrt : (row, t) ∈ inp.G.edges) (hpw : PW (placedOP L J h₀ a t))
    (hlen : (placedTOP L J h₀ a t).length ≤ 20 * k) :
    |inp.mval V row (TK.slotListSet (placedOP L J h₀ a t)) / inp.mval V row inp.W_slot.toSet -
        ((placedTOP L J h₀ a t).map Prod.snd).sum| ≤ 5 * δs k := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have h := transfer_set (V (inp.reader row)) (s := inp.mval V row inp.W_slot.toSet)
    (δ := δt k) (placedTOP L J h₀ a t) hpw fun x hx =>
      pass_le' hinp hpass (mem_layTestsOP hrt hx)
  have hlenR : ((placedTOP L J h₀ a t).length : ℝ) ≤ 20 * k := by exact_mod_cast hlen
  have hδ := (δt_pos hk1).le
  unfold δs
  calc _ ≤ ((placedTOP L J h₀ a t).length : ℝ) * δt k := h
    _ ≤ 20 * k * δt k := mul_le_mul_of_nonneg_right hlenR hδ
    _ = 5 * (4 * k * δt k) := by ring

end TargetsOP

/-! ### The state of the trial's layouts

The trial's state is that of `OracleDensePrelimV2.mkStateV2` with the trial's pieces: the children
are the same level-`(j + 1)` entrances on the working slots `W_0` and `W_1`, and the reserve, the
anchor host and the reserve values are those of the stock. So, the guarantees of a ready hand-off
follow as in `OracleDensePrelimV2`, with the cover of `layoutOP_cover` (`mkStateOP_valid`) and the
score transfer of the trial's tests (`layoutOP_score_transfer`, `mkFullOP_core`). -/

section StateOP

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ}

variable (inp : EnclosedLevelInput n K k) in
/-- **The state of the trial's two layouts.** -/
noncomputable def mkStateOP {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P)
    (J : Finset (Fin k)) (h₀ : Fin k) (sv : Fin k → ℝ) (vWs : Fin 2 → ℝ) :
    DensePrelimState n K k where
  layout := fun a =>
    { placed := placedOP L J h₀ a
      shellGrants := L.sg a
      reserve := if neOf L.S then [atom L.S .c0] else []
      child := childInput inp sv (normTable inp sv) (optMatch inp (normTable inp sv)) (subs inp sv)
        (atom L.S (.sp (wI a))) (vWs a) }
  anchorHost := atom L.S (.sp 6)
  bErr := fun _ => 0
  c0 := fun i => L.S.bVal i * sv i

variable (inp : EnclosedLevelInput n K k) in
/-- The trial's layout data, with the base targets of the trial. -/
noncomputable def layOP (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (depT : List (CakeSlot × ℝ))
    (J : Finset (Fin k)) (h₀ : Fin k) : LayV2 k (stockP inp hk) :=
  mkLayOP inp S sg base (βOP inp hk site (subs inp sv) depT J h₀) depT site

variable (inp : EnclosedLevelInput n K k) in
/-- **The enriched state of the trial.** -/
noncomputable def mkFullOP (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (depT : List (CakeSlot × ℝ))
    (J : Finset (Fin k)) (h₀ : Fin k) (vWs : Fin 2 → ℝ) : FullPrelimState n K k where
  st := mkStateOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀ sv vWs
  sv := sv
  M := optMatch inp (normTable inp sv)
  p := subs inp sv
  G_surv := survG inp (normTable inp sv)

variable (inp : EnclosedLevelInput n K k) in
/-- What the cuts give: the shells in depot-first stock order and the base remainder in the
stock's order, with the trial's base targets. -/
structure CutsOKOP (V : Fin n → CakeValuation) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (depT : List (CakeSlot × ℝ))
    (J : Finset (Fin k)) (h₀ : Fin k) : Prop where
  sgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => sg a (shellTitle (depot₀ inp) i)
  sgV : ∀ a t, (V (refBuyer inp)).val (sg a t).toSet = Fm k / k * inp.vW
  baseRaw : IsConsecutiveShellPartition hk (atom S .baseR) fun p => base ((stockOrder k).symm p)
  baseV : ∀ t, (V (refBuyer inp)).val (base t).toSet =
    βOP inp hk site (subs inp sv) depT J h₀ t * inp.vW

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma layOKOP_mk (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hcnt : 9 + J.card ≤ S.publicStockCount) :
    LayOKOP (layOP inp hk sv S sg base site depT J h₀) (c2Bank inp sv) V (neOf S) J h₀ := by
  obtain ⟨hbS, hbD, hbU⟩ := consec_reindex (stockOrder k).symm hc.baseRaw
  have hsg := fun a => consec_reindex (shellTitle (depot₀ inp)) (hc.sgRaw a)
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
      ne_eq := fun h => (hS.hEqual (neOf_eq_false'.mp h)).2.1
      cnt := hcnt }

variable (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
include hinp hsv

/-- **The state of the trial is a valid hand-off.** -/
theorem mkStateOP_valid (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hcnt : 9 + J.card ≤ S.publicStockCount) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    (mkStateOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀ sv vWs).Valid j₀ V inp := by
  obtain ⟨hM, -, hsupp, -, -, -⟩ := pruning_facts hinp hsv
  have hL := layOKOP_mk hk hS hadj hc hdepT hcnt
  set L := layOP inp hk sv S sg base site depT J h₀
  exact
    { dense_level := hdense
      child_j := fun _ => rfl
      child_frame := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      child_valid := fun a => childInput_valid hinp hdense hsv hsupp hM
        (fun r _ => Wa_pos' hinp hsv hk hS (wI a) r) (hvWs a)
      child_reps := fun _ c => rootRep_isRep hinp.rep_cls c
      cover := fun a => by
        have h := layoutOP_cover hL a
        rw [restV2_eq] at h
        exact h
      slots_disjoint := atom_disj hS (by
        intro h; injection h with h1; exact absurd h1 (by decide))
      other_whole := fun a => ⟨depot₀ inp, by
        show atom S (.sp (wI a)) ∈ placedOP L J h₀ a.rev (depot₀ inp)
        refine placedL_sub_placedOP ?_
        have h := OracleDensePrelimV2.held_mem_placed (L := L) (hold_wO L a.rev)
        rwa [← wI_rev, Fin.rev_rev] at h⟩
      shell_placed := fun a b =>
        placedL_sub_placedOP (OracleDensePrelimV2.sg_mem_placed (L := L) a b)
      anchor_whole := fun a => ⟨depot₀ inp,
        placedL_sub_placedOP (OracleDensePrelimV2.held_mem_placed (L := L) (hold_sp6 L a))⟩
      bErr_nonneg := fun _ => le_rfl
      reserve_le_c0 := fun a i => reserve_val hinp hsv hk hS i }

omit hsv in
/-- **Every title of the trial holds at most `20 k` pieces.** -/
lemma placedTOP_len_le {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k} (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hJm : J.card ≤ 10 * mS inp) (a : Fin 2) (t : Fin k) :
    (placedTOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a t).length ≤ 20 * k := by
  have hlen : depT.length = (loOP S inp.W_slot J h₀).length := by rw [← hdepT, List.length_map]
  have h1 := loOP_length (J := J) (h₀ := h₀) hS hadj inp.W_slot
  have h2 := nf_le_m hS
  have h3 := nArmOf_le site (depot₀ inp) t
  have h4 := mS_small hinp
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [length_placedTOP, OracleDensePrelimV2.length_placedT]
  simp only [layOP, mkLayOP]
  rw [hm] at h1 h2
  have h5 : (if t ∈ J.erase h₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
  by_cases ht : t = depot₀ inp
  · subst ht; simp only [ite_true]; omega
  · simp only [ht, ite_false]; omega

/-- **Score transfer from the passed tests of the trial.** -/
theorem layoutOP_score_transfer {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hcnt : 9 + J.card ≤ S.publicStockCount) (hJm : J.card ≤ 10 * mS inp)
    (hpass : ∀ τ ∈ layTestsOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀,
      ¬ TestFails V inp τ) (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |inp.score V (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a) row b /
        inp.mval V row inp.W_slot.toSet -
      (normTable inp sv row b + subs inp sv b +
        cShareOP inp hk S.numForeground (subs inp sv) depT (J.erase h₀).card)| ≤ 5 * δs k := by
  have hL := layOKOP_mk hk hS hadj hc hdepT hcnt
  have hpw := placedOP_pw hL a b
  have ht := placedOP_transfer hinp hpass a hrb hpw
    (placedTOP_len_le hinp hk hS hadj hdepT hJm a b)
  rw [layOP, refSumOP] at ht
  unfold EnclosedLevelInput.score normTable
  rw [hsv, add_div]
  set X := inp.mval V row (TK.slotListSet (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀
    a b)) / inp.mval V row inp.W_slot.toSet
  have e : inp.A_mod row b / inp.mval V row inp.W_slot.toSet + X -
      (inp.A_mod row b / inp.mval V row inp.W_slot.toSet + subs inp sv b +
        cShareOP inp hk S.numForeground (subs inp sv) depT (J.erase h₀).card) =
      X - (cShareOP inp hk S.numForeground (subs inp sv) depT (J.erase h₀).card +
        subs inp sv b) := by ring
  rw [e]
  exact ht

/-- **The core facts of the trial's layouts of passed tests.** -/
theorem mkFullOP_core (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hcnt : 9 + J.card ≤ S.publicStockCount) (hJm : J.card ≤ 10 * mS inp)
    (hpass : ∀ τ ∈ layTestsOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀,
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    C2Core j₀ V inp (mkFullOP inp hk sv S sg base site depT J h₀ vWs)
      (cShareOP inp hk S.numForeground (subs inp sv) depT (J.erase h₀).card) := by
  obtain ⟨hM, -, hsupp, -, hsM, hslack⟩ := pruning_facts hinp hsv
  exact
    { base_valid := mkStateOP_valid hinp hsv hk hdense hS hadj hc hdepT hcnt hvWs
      sv_eq := hsv
      matching := hM
      supp := hsupp
      child_M := fun _ => rfl
      surv_eq := fun hM' => survG_eq _ hM'
      surv_matching := hsM
      pruned_slack := hslack
      W_frac := fun a row => pub_frac hinp hsv hk hS (wI a) row
      anchor_frac := fun row => pub_frac hinp hsv hk hS 6 row
      reserve_small := fun a row => by
        have h1 := reserve_val hinp hsv hk hS row
        have hs := hinp.mval_pos row
        show inp.mval V row (TK.slotListSet (if neOf S then [atom S .c0] else [])) ≤ _
        rw [hsv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hno row) hs.le)
      score_transfer := fun a row b hrb =>
        layoutOP_score_transfer hinp hsv hk hS hadj hc hdepT hcnt hJm hpass a hrb }

end StateOP

/-! ## Part 4: The trial of the one-piece regime

The trial reuses the prepared stock, its shell grants and its calibration, and so it asks only
for what changes with the placement. The reference buyer reads the trial's leftover and cuts the
base remainder for the trial's targets. Every audience then tests every piece of both layouts. A
failed test is a discrepancy on the intact slot. Otherwise the child's reference buyer reads both
working slots, and each layout records its readings (`layoutTree`), as in
`OracleDensePrelimV2.afterTestsV2`. The state and the audit extension are assembled by
`OracleDenseC2Prelim.c2_assembly_valid`, with the anchor's multiplier `K_tax = N^{1245}`
(`opTrial_spec`). -/

section TrialOP

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ}

/-- **What the trial hands on**: its state, audit extension and enriched state, the records of
its two layouts, its base grants and its leftover with the reference readings. -/
structure OPTrialOut (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : OracleDenseAuditG3.DenseAuditExtData n K k
  full : FullPrelimState n K k
  lays : Fin 2 → LayRec k
  base : Fin k → CakeSlot
  depT : List (CakeSlot × ℝ)

variable (inp : EnclosedLevelInput n K k)

/-- After the tests pass: the two layout records and the hand-off. -/
noncomputable def opAfter (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (site : Fin S.numForeground → Fin 2 → Fin k)
    (calib : Option CakeSlot) (J : Finset (Fin k)) (h₀ : Fin k) (base : Fin k → CakeSlot)
    (depT : List (CakeSlot × ℝ)) (vWs : Fin 2 → ℝ) : RWTree n (OPTrialOut n K k) :=
  (layoutTree inp sv (optMatch inp (normTable inp sv)) (atom S (.sp (wI 0)))
      (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ 0)).bind fun R0 =>
  (layoutTree inp sv (optMatch inp (normTable inp sv)) (atom S (.sp (wI 1)))
      (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ 1)).map fun R1 =>
    { st := mkStockState inp (mkFullOP inp hk sv S sg base site depT J h₀ vWs) ![R0, R1]
      ext := mkExtV2 inp (mkFullOP inp hk sv S sg base site depT J h₀ vWs) ![R0, R1]
        (g3Kind S.kind) (armPairs S) calib (depot₀ inp)
      full := mkFullOP inp hk sv S sg base site depT J h₀ vWs
      lays := ![R0, R1]
      base := base
      depT := depT }

/-- **The trial of the one-piece regime** (Section E.4): on the prepared stock `S` with its shell
grants `sg`, the arms at `site` and the backups at the heads of `J` other than `h₀`, read the
leftover, cut the bases, test the pieces, read the working slots and record both layouts. -/
noncomputable def opTrial (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (site : Fin S.numForeground → Fin 2 → Fin k)
    (calib : Option CakeSlot) (J : Finset (Fin k)) (h₀ : Fin k) :
    RWTree n (EnclosedLevelOutcome k ⊕ OPTrialOut n K k) :=
  (readTagged (refBuyer inp) inp.vW (loOP S inp.W_slot J h₀)).bind fun depT =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S .baseR)
      (fun p => βOP inp hk site (subs inp sv) depT J h₀ ((stockOrder k).symm p) * inp.vW)).bind
    fun baseC =>
  (runTests inp (layTestsOP inp (layOP inp hk sv S sg (fun t => baseC (stockOrder k t)) site depT
      J h₀) J h₀)).bind fun res =>
  match res with
  | some τ => .pure (.inl (.discrepancy τ.slot τ.row inp.r_ref))
  | none =>
      (readVW2 inp (atom S (.sp 0)) (atom S (.sp 1))).bind fun vWs =>
        (opAfter inp hk sv S sg site calib J h₀ (fun t => baseC (stockOrder k t)) depT vWs).map
          .inr

variable {inp}

/-- **What the trial guarantees on its hand-off**: the state and the audit extension are valid,
the extension records `K_tax = N^{1245}` and the compression error fits the anchor at it, the
matched entries carry no debits, the cuts are those of the stock's order, the pieces are those of
the trial's layout data, the working slots, shells, anchor host, reserve and reserve values are
those of the stock, the core facts of Section C.2 hold, and the children satisfy the loop
invariant when the call satisfies the class-size invariant. -/
structure OPTrialOut.Valid (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (site : Fin S.numForeground → Fin 2 → Fin k)
    (J : Finset (Fin k)) (h₀ : Fin k) (X : OPTrialOut n K k) : Prop where
  st_valid : X.st.Valid j₀ V inp
  ext_valid : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp X.st X.ext
  ktax : X.ext.K_tax = OracleDenseF1Transfer.KtaxF k
  bErr_fit : ∀ i, OracleDenseF1Transfer.KtaxF k * X.st.bErr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  matched_free : ∀ a i, X.ext.debits a i (X.full.M i) = []
  entry_matching : ∀ a, X.ext.entryMatching a = X.full.M
  matching : inp.G.IsPerfectMatching X.full.M
  cuts : CutsOKOP inp V hk sv S sg X.base site X.depT J h₀
  dep : X.depT.map Prod.fst = loOP S inp.W_slot J h₀
  placed : ∀ a, (X.st.layout a).placed = placedOP (layOP inp hk sv S sg X.base site X.depT J h₀) J h₀ a
  W_slot : ∀ a, (X.st.layout a).child.W_slot = atom S (.sp (wI a))
  shells : ∀ a, (X.st.layout a).shellGrants = sg a
  anchor : X.st.anchorHost = atom S (.sp 6)
  reserve : ∀ a, (X.st.layout a).reserve = if neOf S then [atom S .c0] else []
  c0 : ∀ i, X.st.c0 i = S.bVal i * sv i
  core : C2Core j₀ V inp X.full (cShareOP inp hk S.numForeground (subs inp sv) X.depT (J.erase h₀).card)
  children : ClassSizeInv K inp → ∀ a, OracleDenseMaster.LoopI K (X.st.layout a).child

/-- The query budget of the trial. -/
noncomputable def opTrialBudget (inp : EnclosedLevelInput n K k) : ℕ :=
  120 * k + 80 * inp.activeEdges.card + 4 * (k * dLev inp) + 20 * (k * mS inp) + 16

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {sv : Fin k → ℝ}

/-- The pieces of the trial cost few readings. -/
lemma sum_reps_placedOP_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k} (hlen : depT.length = (loOP S inp.W_slot J h₀).length)
    (hJm : J.card ≤ 10 * mS inp) (a : Fin 2) :
    ∑ t, (readerReps inp t).card * (placedTOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a t).length ≤
      8 * k + 6 * inp.activeEdges.card + 2 * (k * mS inp) := by
  have hk2 := hinp.two_le_k
  have h1 := sum_readerReps_le (inp := inp)
  have h3 := k_mul_card_depot₀ (inp := inp) hk
  have hlo := loOP_length (J := J) (h₀ := h₀) hS hadj inp.W_slot
  have hsm := mS_small hinp
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [hm] at hlo
  have hnf := (nf_le_m hS).trans (le_of_eq hm)
  have hrk : ∀ t, (readerReps inp t).card ≤ k := fun t => by
    have := Finset.card_le_univ (readerReps inp t); simpa using this
  have e : ∀ t, (placedTOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a t).length =
      4 + nArmOf site (depot₀ inp) t + (if t = depot₀ inp then 6 + depT.length else 0) +
        (if t ∈ J.erase h₀ then 1 else 0) := by
    intro t; rw [length_placedTOP, OracleDensePrelimV2.length_placedT]; rfl
  simp only [e, mul_add, Finset.sum_add_distrib]
  have hA : ∑ t, (readerReps inp t).card * nArmOf site (depot₀ inp) t ≤
      k * (2 * S.numForeground) := by
    calc ∑ t, (readerReps inp t).card * nArmOf site (depot₀ inp) t
        ≤ ∑ t, k * nArmOf site (depot₀ inp) t := Finset.sum_le_sum fun t _ =>
          Nat.mul_le_mul_right _ (hrk t)
      _ = k * (2 * S.numForeground) := by rw [← Finset.mul_sum, sum_nArmOf]
  have hD : ∑ t, (readerReps inp t).card * (if t = depot₀ inp then 6 + depT.length else 0) ≤
      2 * k + inp.activeEdges.card := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc (readerReps inp (depot₀ inp)).card * (6 + depT.length)
        ≤ (readerReps inp (depot₀ inp)).card * k := Nat.mul_le_mul_left _ (by omega)
      _ = k * (readerReps inp (depot₀ inp)).card := by ring
      _ ≤ 2 * k + inp.activeEdges.card := h3
  have hP : ∑ t, (readerReps inp t).card * (if t ∈ J.erase h₀ then 1 else 0) ≤
      k + inp.activeEdges.card := by
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) h1
    split_ifs <;> simp
  have h4 : ∑ t, (readerReps inp t).card * 4 = 4 * ∑ t, (readerReps inp t).card := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have hkm : k * (2 * S.numForeground) ≤ 2 * (k * mS inp) := by
    have := Nat.mul_le_mul_left k hnf; nlinarith
  omega

/-- **The trial fits `1/64` of the level budget** for `C_w ≥ 10^7`. -/
theorem opTrialBudget_le {C_w : ℝ} (hCw : (10 ^ 7 : ℝ) ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ} (hq : q ≤ opTrialBudget inp) :
    (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hkd : ((k * dLev inp : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    have h1 := kd_le (inp := inp) hinp.k_le
    have h2 := budgetA_succ_le K (inp.j - 1)
    rw [Nat.sub_add_cancel hj1] at h2
    linarith
  have hkm := k_mul_mS_le hinp hdense
  have hqR : (q : ℝ) ≤ 120 * (k : ℝ) + 80 * (inp.activeEdges.card : ℝ) +
      4 * ((k * dLev inp : ℕ) : ℝ) + 20 * ((k * mS inp : ℕ) : ℝ) + 16 := by
    unfold opTrialBudget at hq
    exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    have := hinp.two_le_k
    have : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 10 ^ 7 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (10 ^ 7 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end TrialOP

section TrialSpec

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The reference share of the trial's leftover is at most `TC F`. -/
lemma φOP_bounds (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (J : Finset (Fin k)) (h₀ : Fin k) :
    0 ≤ φV ((loOP S inp.W_slot J h₀).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ∧
      φV ((loOP S inp.W_slot J h₀).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ≤
        ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hv := hinp.vW_pos
  have hsum : φV ((loOP S inp.W_slot J h₀).map fun T =>
      (T, (V (refBuyer inp)).val T.toSet / inp.vW)) =
      (V (refBuyer inp)).val (TK.slotListSet (loOP S inp.W_slot J h₀)) / inp.vW := by
    unfold φV
    rw [OracleDenseAuditG3.val_slotListSet_of_pw _ (loOP_pw hadj _), List.map_map]
    generalize loOP S inp.W_slot J h₀ = L
    induction L with
    | nil => simp
    | cons T L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
        rw [ih, add_div]
  rw [hsum]
  refine ⟨div_nonneg ((V _).val_nonneg _) hv.le, ?_⟩
  have hsubV : TK.slotListSet (loOP S inp.W_slot J h₀) ⊆ TK.slotListSet (loV2 S inp.W_slot) := by
    rw [loOP_set]; exact Set.sdiff_subset
  have hB : (V (refBuyer inp)).val (atom S .baseR).toSet =
      (1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k) * inp.vW := by
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact ref_val_of_norm hinp hsv h
  have hsub : TK.slotListSet (loOP S inp.W_slot J h₀) ∪ (atom S .baseR).toSet ⊆
      inp.W_slot.toSet :=
    Set.union_subset (hsubV.trans (loV2_sub hS hadj _)) (atom_sub hS _)
  have hU := (V (refBuyer inp)).val_union_disjoint
    ((loV2_disj hS hadj inp.W_slot .baseR).mono_left hsubV) (atom S .baseR).measurableSet
  have hle := (V (refBuyer inp)).val_mono hsub
  have hvW : (V (refBuyer inp)).val inp.W_slot.toSet = inp.vW := hinp.vW_eq.symm
  rw [hU, hB, hvW] at hle
  rw [div_le_iff₀ hv]
  linarith

/-- The base targets of the trial are nonnegative. -/
lemma βOP_nonneg (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {nf : ℕ} (hnf : nf ≤ k) (site : Fin nf → Fin 2 → Fin k)
    {depT : List (CakeSlot × ℝ)} (hφ0 : 0 ≤ φV depT)
    (hφ : φV depT ≤ ((stockP inp hk).totalCutCount : ℝ) * Fm k) (J : Finset (Fin k))
    (h₀ t : Fin k) : 0 ≤ βOP inp hk site (subs inp sv) depT J h₀ t := by
  obtain ⟨-, -, -, hP, -, -⟩ := pruning_facts hinp hsv
  have hp0 : ∀ l, 0 ≤ subs inp sv l := fun l => inp.G.minSubsidy_nonneg _ _ l
  have hkF := k_mul_Fm_le hk
  have hk2F := k_sq_mul_Fm_le hk
  have hF0 := (Fm_pos hk).le
  have hTC := totalCut_le (inp := inp) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnA : (nArmOf site (depot₀ inp) t : ℝ) ≤ 2 * k := by
    have := (nArmOf_le site (depot₀ inp) t).trans (Nat.mul_le_mul_left 2 hnf)
    exact_mod_cast this
  set TC := ((stockP inp hk).totalCutCount : ℝ)
  set F := Fm k
  set φ := φV depT
  set P := ∑ l, subs inp sv l
  have hTCF : TC * F ≤ 1103 * (k * F) := by nlinarith
  have hkφ : k * φ ≤ 1103 * ((k : ℝ) ^ 2 * F) := by
    have : (k : ℝ) * φ ≤ k * (TC * F) := mul_le_mul_of_nonneg_left hφ hk0.le
    nlinarith
  have hkey : 9 * F + F / k + 2 * k * F + φ ≤ (1 - TC * F - P) / k := by
    rw [le_div_iff₀ hk0]
    have e : (9 * F + F / k + 2 * k * F + φ) * k =
        9 * (k * F) + F + 2 * ((k : ℝ) ^ 2 * F) + k * φ := by
      field_simp
    rw [e]
    nlinarith
  have hc : (1 - TC * F - P) / k ≤ cShareV2 inp hk nf (subs inp sv) depT := by
    unfold cShareV2
    apply div_le_div_of_nonneg_right _ hk0.le
    have : 0 ≤ 2 * (k : ℝ) * F := by positivity
    have : 0 ≤ 2 * (nf : ℝ) * F := by positivity
    linarith
  have hJ0 : 0 ≤ ((J.erase h₀).card : ℝ) * F / k := by positivity
  unfold βOP cShareOP
  have hpt := hp0 t
  have hite : (if t = depot₀ inp then 6 * F + φ else 0) ≤ 6 * F + φ := by
    split_ifs <;> linarith
  have hite2 : (if t ∈ J.erase h₀ then F else 0) ≤ F := by
    split_ifs <;> linarith
  have hnAF : (nArmOf site (depot₀ inp) t : ℝ) * F ≤ 2 * k * F :=
    mul_le_mul_of_nonneg_right hnA hF0
  have : F / k ≥ 0 := div_nonneg hF0 hk0.le
  linarith

/-- **Every test of the trial reads a sub-slot of the working slot against its exact reference
fraction.** -/
theorem layTestsOP_ref (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT = (loOP S inp.W_slot J h₀).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW))
    (hcnt : 9 + J.card ≤ S.publicStockCount)
    {τ : Test k} (hτ : τ ∈ layTestsOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀) :
    τ.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val τ.slot.toSet = τ.frac * inp.vW := by
  have hdepT' : depT.map Prod.fst = loOP S inp.W_slot J h₀ := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hL := layOKOP_mk hk hS hadj hc hdepT' hcnt
  obtain ⟨t, a, -, hx⟩ := mem_layTestsOP_iff hτ
  have hmem : τ.slot ∈ placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a t :=
    List.mem_map.mpr ⟨_, hx, rfl⟩
  refine ⟨((layoutOP_cover hL a).grant_subset t).trans' (mem_slotListSet hmem), ?_⟩
  have hv := hinp.vW_pos
  unfold placedTOP at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · unfold OracleDensePrelimV2.placedT at hx
    simp only [layOP, mkLayOP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with ((hx | hx) | ⟨x, hxm, hxe⟩) | hx
    · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact hc.baseV t
    · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact hc.sgV a t
    · simp only [Prod.mk.injEq] at hxe
      rw [← hxe.1, ← hxe.2]
      have hh := mem_heldAt.mp hxm
      refine held_ref hinp hsv hk hS ?_ ?_
      · rintro rfl; simp [holdV2] at hh
      · rintro rfl; simp [holdV2] at hh
    · by_cases ht : t = depot₀ inp
      · simp only [ht, ite_true] at hx
        rw [hdepT] at hx
        obtain ⟨T, -, hTe⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hTe
        rw [← hTe.1, ← hTe.2]
        field_simp
      · simp [ht] at hx
  · obtain ⟨T, hT, hTe⟩ := List.mem_map.mp hx
    simp only [Prod.mk.injEq] at hTe
    rw [← hTe.1, ← hTe.2]
    have ht : t ∈ J.erase h₀ := by
      by_contra ht; rw [pubAt_of_not_mem ht] at hT; exact nomatch hT
    rw [pubAt_of_mem ht, List.mem_singleton] at hT
    rw [hT]
    show (V (refBuyer inp)).val (pubSlot S J h₀ t).toSet = Fm k * inp.vW
    rw [pubSlot_eq hcnt]
    have h := hS.hPubRef ⟨pubPos J h₀ t, pubPos_lt hcnt t⟩
    rw [stockP_F] at h
    exact ref_val_of_norm hinp hsv h

end TrialSpec

section TrialSpec2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The two layout records of the trial cost few readings. -/
lemma layoutBudget_le_OP (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    {J : Finset (Fin k)} {h₀ : Fin k} (hlen : depT.length = (loOP S inp.W_slot J h₀).length)
    (hJm : J.card ≤ 10 * mS inp) (sv' : Fin k → ℝ) (M : Fin k ≃ Fin k) (a : Fin 2) :
    layoutBudget inp sv' M (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a) ≤
      16 * k + 8 * inp.activeEdges.card + 2 * (k * dLev inp) + 2 * (k * mS inp) := by
  unfold layoutBudget
  rw [sum_auditPairs inp (fun l => (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a l).length)]
  have e : ∀ l, (placedOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a l).length =
      (placedTOP (layOP inp hk sv S sg base site depT J h₀) J h₀ a l).length := by
    intro l; unfold placedOP; rw [List.length_map]
  simp only [e]
  have h0 := sum_reps_placedOP_le (sv := sv) hinp hk hS hadj (sg := sg) (base := base)
    (site := site) hlen hJm a
  have h3 := exactList_length_le inp sv' M
  omega

/-- **After the tests of the trial pass**, the hand-off is valid. -/
theorem opAfter_spec (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k)
    {sg : Fin 2 → Fin k → CakeSlot} {site : Fin S.numForeground → Fin 2 → Fin k}
    {calib : Option CakeSlot} (hcal : ∀ Z ∈ calib, Z.toSet ⊆ inp.W_slot.toSet)
    {J : Finset (Fin k)} {h₀ : Fin k} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKOP inp V hk sv S sg base site depT J h₀)
    (hdepT : depT.map Prod.fst = loOP S inp.W_slot J h₀)
    (hcnt : 9 + J.card ≤ S.publicStockCount) (hJm : J.card ≤ 10 * mS inp)
    (hpass : ∀ τ ∈ layTestsOP inp (layOP inp hk sv S sg base site depT J h₀) J h₀,
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    SpecDep V (fun X q => q ≤ 2 * (16 * k + 8 * inp.activeEdges.card + 2 * (k * dLev inp) +
        2 * (k * mS inp)) ∧ X.Valid j₀ V inp hk sv S sg site J h₀)
      (opAfter inp hk sv S sg site calib J h₀ base depT vWs) := by
  classical
  have hcore := mkFullOP_core hinp hsv hk hdense hS hadj hno hc hdepT hcnt hJm hpass hvWs
  have hlen : depT.length = (loOP S inp.W_slot J h₀).length := by rw [← hdepT, List.length_map]
  set L := layOP inp hk sv S sg base site depT J h₀ with hLdef
  set fs := mkFullOP inp hk sv S sg base site depT J h₀ vWs with hfs
  have hW := c2_W_pos hinp hcore
  unfold opAfter
  refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 0))).bind
    fun R0 q₁ ⟨hR0, hq₁⟩ => ?_
  refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 1))).map
    fun R1 q₂ ⟨hR1, hq₂⟩ => ⟨?_, ?_⟩
  · have h0 := layoutBudget_le_OP (sv := sv) hinp hk hS hadj (sg := sg) (base := base)
      (site := site) hlen hJm fs.sv fs.M 0
    have h1 := layoutBudget_le_OP (sv := sv) hinp hk hS hadj (sg := sg) (base := base)
      (site := site) hlen hJm fs.sv fs.M 1
    omega
  have hR : LaysValid V inp fs ![R0, R1] := by
    intro a
    fin_cases a
    · exact hR0
    · exact hR1
  have hx : C2Extras V inp fs (depot₀ inp) :=
    { child_reader := fun a i => child_reader (inp := inp) _ _ i
      shell := fun a i l hil => by
        have hmem : (L.sg a l, L.F / k) ∈ placedTOP L J h₀ a l := by
          unfold placedTOP OracleDensePrelimV2.placedT; simp
        have h := abs_le.mp (pass_le' hinp hpass (mem_layTestsOP hil hmem))
        have hs := hinp.mval_pos i
        show inp.mval V i (L.sg a l).toSet ≤ (Fm k / k + δt k) * sv i
        rw [hsv]
        have : inp.mval V i (L.sg a l).toSet / inp.mval V i inp.W_slot.toSet ≤
            Fm k / k + δt k := by
          have hF : L.F = Fm k := rfl
          rw [hF] at h; linarith [h.2]
        rwa [div_le_iff₀ hs] at this
      anchor := fun a =>
        placedL_sub_placedOP (OracleDensePrelimV2.held_mem_placed (L := L) (hold_sp6 L a)) }
  have hfaces : ∀ p ∈ armPairs S, p.1.toSet ⊆ inp.W_slot.toSet ∧
      p.2.toSet ⊆ inp.W_slot.toSet := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    exact hS.hFgSub s
  have hfitOK := fitOK_of_fitV2 hk hfit
  obtain ⟨hst, hext⟩ := c2_assembly_valid hinp hcore hfitOK hR hx hfaces hcal
    (kind := g3Kind S.kind)
  have hbs : ∀ i, OracleDenseF1Transfer.KtaxF k * (mkStockState inp fs ![R0, R1]).bErr i ≤
      Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
    intro i
    have hs := hinp.mval_pos i
    have hm0 := c2_mErr_le hinp hcore hR 0 i
    have hm1 := c2_mErr_le hinp hcore hR 1 i
    refine ktax_bErr_le hk hs (hfit (inp.cls i)) (max_le hm0 hm1) ?_
    show bErrOf inp fs ![R0, R1] i = _
    unfold bErrOf
    rw [show fs.sv i = sv i from rfl, hsv]
    rfl
  have hext' := extValid_ktax hext (KtaxF_ge_one hk) fun i => by
    have := hbs i
    rw [F_slot_eq]
    calc _ ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := this
      _ = _ := by ring
  exact
    { st_valid := hst
      ext_valid := hext'
      ktax := rfl
      bErr_fit := fun i => by rw [AF5_Fm_eq]; exact hbs i
      matched_free := fun a i => by
        show LayRec.debits inp fs.sv fs.M _ _ i (fs.M i) = []
        unfold LayRec.debits
        simp
      entry_matching := fun _ => rfl
      matching := hcore.matching
      cuts := hc
      dep := hdepT
      placed := fun a => rfl
      W_slot := fun a => rfl
      shells := fun a => rfl
      anchor := rfl
      reserve := fun a => rfl
      c0 := fun i => rfl
      core := hcore
      children := fun hcs a => ⟨classSizeInv_of_reader_eq
          (inp := childInput inp sv (normTable inp sv) (optMatch inp (normTable inp sv))
            (subs inp sv) (atom S (.sp (wI a))) (vWs a)) (fun _ => rfl)
          (classSizeInv_child hinp hdense hcs sv _ _ _ _ _),
        OracleEncBotFull.activePublicNotRetained_childInput hinp sv (normTable inp sv)
          (optMatch inp (normTable inp sv)) (subs inp sv) (atom S (.sp (wI a))) (vWs a)⟩ }

/-- **Specification of the trial.** On a valid dense entrance with a valid prepared stock whose
shells are cut in depot-first stock order at `F / k` each, the trial asks at most
`(1/64) levelWorkBudget C_w K j` queries for `C_w ≥ 10^7`. It returns either a verified
discrepancy on the intact slot, or a hand-off with the guarantees of `OPTrialOut.Valid`. -/
theorem opTrial_spec {C_w : ℝ} (hCw : (10 ^ 7 : ℝ) ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k) {sg : Fin 2 → Fin k → CakeSlot}
    (hsgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
      fun i => sg a (shellTitle (depot₀ inp) i))
    (hsgV : ∀ a t, (V (refBuyer inp)).val (sg a t).toSet = Fm k / k * inp.vW)
    (site : Fin S.numForeground → Fin 2 → Fin k) {calib : Option CakeSlot}
    (hcal : ∀ Z ∈ calib, Z.toSet ⊆ inp.W_slot.toSet) {J : Finset (Fin k)} {h₀ : Fin k}
    (hcnt : 9 + J.card ≤ S.publicStockCount) (hJm : J.card ≤ 10 * mS inp) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → ∃ D i₁ i₂, out = .discrepancy D i₁ i₂ ∧ out.Sem C_w V inp) ∧
        (∀ X, o = .inr X → X.Valid j₀ V inp hk sv S sg site J h₀))
      (opTrial inp hk sv S sg site calib J h₀) := by
  have hk2 := hinp.two_le_k
  have hvW0 := hinp.vW_pos
  have hsm := mS_small hinp
  suffices hs : SpecDep V (fun o q => q ≤ opTrialBudget inp ∧
      (∀ out, o = .inl out → ∃ D i₁ i₂, out = .discrepancy D i₁ i₂ ∧ out.Sem C_w V inp) ∧
      (∀ X, o = .inr X → X.Valid j₀ V inp hk sv S sg site J h₀))
      (opTrial inp hk sv S sg site calib J h₀) by
    exact hs.mono fun o q ⟨hq, h1, h2⟩ => ⟨opTrialBudget_le hCw hinp hdense hq, h1, h2⟩
  unfold opTrial
  refine (SpecDep.of_spec (readTagged_spec V (refBuyer inp) inp.vW
    (loOP S inp.W_slot J h₀))).bind fun depT q₁ ⟨hdepT, hq₁⟩ => ?_
  obtain ⟨hφ0, hφ⟩ := φOP_bounds hinp hsv hk hS hadj J h₀
  rw [← hdepT] at hφ0 hφ
  have hnf := nf_le_k hk hS
  refine (cut_spec V inp k hk (atom S .baseR)
    (fun p => βOP inp hk site (subs inp sv) depT J h₀ ((stockOrder k).symm p) * inp.vW)
    (fun p => mul_nonneg (βOP_nonneg hinp hsv hk hnf site hφ0 hφ J h₀ _) hvW0.le) ?_).bind
    fun baseC q₂ ⟨⟨hbP, hbU, hbV⟩, hq₂⟩ => ?_
  · rw [← Finset.sum_mul,
      Equiv.sum_comp (stockOrder k).symm (fun t => βOP inp hk site (subs inp sv) depT J h₀ t),
      sum_βOP]
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact (ref_val_of_norm hinp hsv h).symm
  have hc : CutsOKOP inp V hk sv S sg (fun t => baseC (stockOrder k t)) site depT J h₀ :=
    { sgRaw := hsgRaw
      sgV := hsgV
      baseRaw := by
        have e : (fun p => (fun t => baseC (stockOrder k t)) ((stockOrder k).symm p)) = baseC := by
          funext p; simp
        rw [e]; exact hbP
      baseV := fun t => by
        have := hbV (stockOrder k t)
        simpa using this }
  have hdepT' : depT.map Prod.fst = loOP S inp.W_slot J h₀ := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hlen : depT.length = (loOP S inp.W_slot J h₀).length := by rw [hdepT, List.length_map]
  have hT : (layTestsOP inp (layOP inp hk sv S sg (fun t => baseC (stockOrder k t)) site depT J h₀)
      J h₀).length ≤ 16 * k + 12 * inp.activeEdges.card + 4 * (k * mS inp) := by
    rw [length_layTestsOP]
    have h0 := sum_reps_placedOP_le (sv := sv) hinp hk hS hadj
      (sg := sg) (base := fun t => baseC (stockOrder k t)) (site := site) hlen hJm 0
    have h1 := sum_reps_placedOP_le (sv := sv) hinp hk hS hadj
      (sg := sg) (base := fun t => baseC (stockOrder k t)) (site := site) hlen hJm 1
    simp only [mul_add, Finset.sum_add_distrib]
    omega
  have hD := loOP_length (J := J) (h₀ := h₀) hS hadj inp.W_slot
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [hm] at hD
  refine (runTests_spec V inp _).bind fun res q₃ ⟨hq₃, hres⟩ => ?_
  cases res with
  | some τ =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := layTestsOP_ref hinp hsv hk hS hadj hc hdepT hcnt hmem
      refine .pure ⟨?_, fun out hout => ?_, fun X hX => nomatch hX⟩
      · unfold opTrialBudget; omega
      · cases hout
        exact ⟨_, _, _, rfl, discrepancy_sem hinp hsub hval hfail⟩
  | none =>
      refine (readVW2_spec V inp (atom S (.sp 0)) (atom S (.sp 1))).bind
        fun vWs q₄ ⟨hvWs, hq₄⟩ => ?_
      have hvWs' : ∀ a, vWs a =
          (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet := by
        intro a; fin_cases a
        · exact hvWs 0
        · exact hvWs 1
      refine (opAfter_spec hinp hdense hsv hk hfit hS hadj hno hcal hc hdepT' hcnt hJm hres
        hvWs').map fun X q₅ ⟨hq₅, hX⟩ => ⟨?_, (fun out hout => nomatch hout), ?_⟩
      · unfold opTrialBudget; omega
      · intro X' hX'
        cases hX'
        exact hX

end TrialSpec2

/-! ## Part 5: The trial on the ready hand-off

At the root one-piece regime, the trial runs on the ready hand-off's prepared stock, read over the
stage's parameters (`stockOf`), with its shell grants and its calibration prefix. `P_{s₀}` sits at
the least head of `J` (`opHead`), and every other arm at the depot. Every hypothesis of
`opTrial_spec` is a guarantee of the ready hand-off (`rootOPTrial_spec`). -/

section RootTrial

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)

variable {n K k : ℕ}

/-- **The head where `P` sits**: the least head of `J` (the depot if `J` is empty). -/
noncomputable def opHead (inp : EnclosedLevelInput n K k) (J : Finset (Fin k)) : Fin k :=
  if hJ : J.Nonempty then J.min' hJ else depot₀ inp

lemma opHead_mem {inp : EnclosedLevelInput n K k} {J : Finset (Fin k)} (hJ : J.Nonempty) :
    opHead inp J ∈ J := by
  unfold opHead; rw [dite_eq_left hJ]; exact J.min'_mem hJ

/-- The prepared stock of a ready hand-off, over the stage's parameters. -/
noncomputable def stockOf (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (hk : 1 ≤ k) : PreparedStock (stockP inp hk) :=
  reP r.v2.lay.S

/-- The sites of the arms in the root trial. -/
noncomputable def rootSite (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) :
    Fin r.v2.lay.S.numForeground → Fin 2 → Fin k :=
  opSite s₀ (opHead inp J) (depot₀ inp)

/-- **The one-piece trial at the root** (Section E.4). -/
noncomputable def rootOPTrial (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) :
    RWTree n (EnclosedLevelOutcome k ⊕ OPTrialOut n K k) :=
  if hk : 1 ≤ k then
    opTrial inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J)
      (r.v2.cal.map (·.Z)) J (opHead inp J)
  else .pure (.inl (OracleDenseFineRootTail.nilOut inp))

/-- What the root trial guarantees on its hand-off. -/
def RootOPValid (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (X : OPTrialOut n K k) : Prop :=
  ∃ hk : 1 ≤ k, X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg
    (rootSite inp r s₀ J) J (opHead inp J)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma stockOf_valid (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) :
    PreparedStockValid (c2Bank inp r.v2.full.sv) V (stockP inp hk) (stockOf inp r hk) :=
  reP_valid (P_eq_stockP hinp hr hk) hr.v2.stock_valid

lemma stockOf_adj (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) :
    LocAdj (stockOf inp r hk) :=
  reP_locAdj (P_eq_stockP hinp hr hk) hr.v2.loc_adj

/-- **Specification of the root trial.** -/
theorem rootOPTrial_spec {C_w : ℝ} (hCw : (10 ^ 7 : ℝ) ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → ∃ D i₁ i₂, out = .discrepancy D i₁ i₂ ∧ out.Sem C_w V inp) ∧
        (∀ X, o = .inr X → RootOPValid j₀ V inp r s₀ J X))
      (rootOPTrial inp r s₀ J) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold rootOPTrial
  rw [dite_eq_left hk]
  have hS := stockOf_valid hinp hr hk
  have hS0 := hr.v2.stock_valid
  have hcal : ∀ Z ∈ r.v2.cal.map (·.Z), Z.toSet ⊆ inp.W_slot.toSet := by
    intro Z hZ
    obtain ⟨res, hres, rfl⟩ := Option.mem_map.mp hZ
    by_cases hfine : r.v2.lay.S.kind = .fine
    · exact ((hr.v2.cal_fine hfine).2.2 res hres).1.trans (atom_sub hS0 (.sp 7))
    · rw [hr.v2.cal_none hfine] at hres; exact nomatch hres
  have hJm : J.card ≤ 10 * mS inp := by
    have h1 := J_card_le hr hreg
    rw [hr.v2.P_m, ← mS_eq hinp] at h1
    exact h1
  refine (opTrial_spec hCw hinp hdense hr.v2.sv_eq hk hr.v2.fit hS (stockOf_adj hinp hr hk)
    hr.v2.reserve_small (fun a => (hr.v2.shells a).2 hk) hr.v2.shell_val (rootSite inp r s₀ J)
    hcal (pubCount_ge hr hreg) hJm).mono fun o q ⟨hq, h1, h2⟩ =>
      ⟨hq, h1, fun X hX => ⟨hk, h2 X hX⟩⟩

end RootTrial

/-! ## Part 6: The funded exit of the trial

At the funded exit, Section F.5 hands over the anchor `R`, its recorded values, the saved account
and the attaining row `u`, together with the facts of Section E.4 (`OPFacts`). We want to move
`P` to one head by Proposition 3.3.5, paid from `R` alone in the stock's order (`runOPPubExit`).
Since the backups are public near-stock slots, `opPubPays` makes this placement pay once the saved
table has an affordable matching. So, the exit always returns a verified outcome with the guarantee
of the audit, within `5/64` of the level budget (`runOPPubExit_spec`).

The exit needs three facts that only Section F.5 can certify on its recut grants, namely the
fixed holdings `base` with their decomposition of the working slot outside `R` (the validity of
the placement), the affordable matching of the saved table, and the runs of the holdings in the
stock's order (`OPExitCtx`). -/

section PubExit

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334 (OnePiece onePiecePlacement opBase Placement PlOutcome)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (gOP)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (OPFacts)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)

variable {n K k : ℕ}

/-- **The one-piece placement of the exit**: the saved account, paid from the anchor `R` alone,
with `P_{s₀}` at `opHead J` and the public backups at the other heads. -/
noncomputable def opPubPlacement (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (base : Fin k → List CakeSlot)
    (D : SmallEData k) (hk : 0 < k) : Placement k 2 (Option (Fin k)) (Fin k) :=
  onePiecePlacement hk D.acct D.R [] (opPub r s₀ J (opHead inp J) base) (gOP k / (10000 * (k : ℝ)))

/-- **The funded exit of the one-piece trial** (Sections E.4 and F.5): select a head by
Proposition 3.3.5, move `P` there, and pay a certified plan from the anchor in the stock's
order. -/
noncomputable def runOPPubExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (base : Fin k → List CakeSlot)
    (D : SmallEData k) (_u : Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    (OracleDenseFinePrelim.runPlacementOrd inp (opPubPlacement inp r s₀ J base D hk)
        (stockOrder k).symm).map fun o =>
      match o with
      | .done out => out
      | .declined => OracleDenseFineRootTail.nilOut inp
  else .pure (OracleDenseFineRootTail.nilOut inp)

/-- **What the funded exit of the trial receives** from Section F.5 for the attaining row `u`:
the facts of Section E.4 on the anchor `D.R`, a valid placement whose saved account holds at most
`33` slots, a perfect matching of the saved table with shortfall `t₀ ≤ 1 / (16 k²)`, and the runs
of the holdings in the stock's order. -/
structure OPExitCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (base : Fin k → List CakeSlot)
    (D : SmallEData k) (u : Fin k) : Prop where
  facts : OPFacts V inp r s₀ J u D
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  valid : ∀ hk : 0 < k, (opPubPlacement inp r s₀ J base D hk).Valid V inp
  E_len : D.acct.E.length ≤ 33
  afford : ∃ (M₀ : Fin k ≃ Fin k) (t₀ : ℝ), inp.G.IsPerfectMatching M₀ ∧
    (∀ a, inp.G.rowShortfall (opBase V inp [D.R] (opPub r s₀ J (opHead inp J) base)) M₀ a ≤ t₀) ∧
    0 ≤ t₀ ∧ 16 * (k : ℝ) ^ 2 * t₀ ≤ 1
  hold_frag : ∀ (hk : 0 < k) (c : Fin k) (pay : Fin k → List CakeSlot),
    OracleDenseFinePrelim.PayFam hk (stockOrder k) pay →
    GrantsPW (fun l => (opPubPlacement inp r s₀ J base D hk).hold c l ++ pay l) →
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (opPubPlacement inp r s₀ J base D hk).hold c l ++ pay l)
  saved_frag : GrantsPW D.acct.grants →
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk D.acct.grants

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {β : Type*} [DecidableEq β] {blk : Fin k → β}
  {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} {base : Fin k → List CakeSlot}
  {D : SmallEData k} {u : Fin k}

/-- The holdings of every candidate are cheap to read: at most `21002 A_{j-1}` readings. -/
lemma readCost_pubHold_le (hinp : inp.Valid j₀ V) (h : OPExitCtx V inp blk r s₀ J base D u)
    (hk : 0 < k) (c : Fin k) :
    (OracleDenseProp334.readCost inp ((opPubPlacement inp r s₀ J base D hk).hold c) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := h.valid hk
  have hpw : GrantsPW fun l => (opPubPlacement inp r s₀ J base D hk).hold c l ++ [] :=
    OracleDenseFinePrelim.grantsPW_append_nil
      (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover c)))
  have hfrag := h.hold_frag hk c _ (OracleDenseFinePrelim.payFam_nil hk) hpw
  have h2 := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : OracleDenseProp334.readCost inp ((opPubPlacement inp r s₀ J base D hk).hold c) =
      ∑ l, ((opPubPlacement inp r s₀ J base D hk).hold c l ++ []).length *
        (OracleDenseAuditG3.titleReaders inp l).card := by
    unfold OracleDenseProp334.readCost OracleDenseAuditG3.titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the exit** fit `(5/64)` of the level budget for `C_w ≥ 10^6`. -/
theorem costNarrow_pub_le (hCw : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (h : OPExitCtx V inp blk r s₀ J base D u) (hk : 0 < k) :
    (costNarrow inp (opPubPlacement inp r s₀ J base D hk) : ℝ) ≤
      (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := opPubPlacement inp r s₀ J base D hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_pubHold_le hinp h hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun c => OracleDenseProp334.readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact readCost_pubHold_le hinp h hk c
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = OracleDenseProp334.readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (2 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by
    unfold OracleDenseFinePrelim.C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The funded exit of the trial returns a verified outcome with the guarantee of the audit**
within `5/64` of the level budget. -/
theorem runOPPubExit_spec (hCw : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    (h : OPExitCtx V inp blk r s₀ J base D u) :
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runOPPubExit inp r s₀ J base D u) := by
  classical
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w :=
    le_trans (le_of_lt OracleDenseFinePrelim.C_w_fine_prelim_pos) hCw
  have hJ := OracleDenseFineRootFinish.opReg_nonempty hinp hdense hreg
  unfold runOPPubExit
  rw [dite_eq_left hk]
  have hP := h.valid hk
  obtain ⟨M₀, t₀, hM₀, ht₀, ht0, hsmall⟩ := h.afford
  have hM : inp.G.perfectMatchings.Nonempty := ⟨M₀, BipOpenGraph.mem_perfectMatchings.mpr hM₀⟩
  have hpays : (opPubPlacement inp r s₀ J base D hk).Pays V inp hM :=
    opPubPays hinp hdense hedges hr hfine hreg h.facts h.RV_eq hk (opHead_mem hJ) hP hM hM₀ ht₀
      ht0 hsmall
  refine (SpecDep.of_spec (OracleDenseFinePrelim.runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).map fun o q ⟨⟨hsem, hdone, hshape, hElen⟩, hq⟩ => ?_
  obtain ⟨out, rfl⟩ := hdone hM hpays
  refine ⟨le_trans (by exact_mod_cast hq) (costNarrow_pub_le hCw hinp h hk), hsem, ?_, ?_⟩
  · obtain ⟨c, hsh⟩ := hshape
    rw [Equiv.symm_symm] at hsh
    have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    unfold DenseOutFrag2
    cases out with
    | completed g M => exact hsh.elim
    | continued g T G' M' A' =>
        obtain ⟨pay, hpay, hg⟩ := hsh
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g
        have hpwg : GrantsPW g := hpwO
        rw [hg] at hpwg ⊢
        exact h.hold_frag hk c pay hpay hpwg
    | earlyDivision acct kind =>
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
        have hpwg : GrantsPW acct.grants := hpwO
        rcases hsh with ⟨pay, hpay, hg⟩ | hg
        · rw [hg] at hpwg ⊢
          exact h.hold_frag hk c pay hpay hpwg
        · rw [hg] at hpwg ⊢
          exact h.saved_frag hpwg
    | discrepancy D' i₁ i₂ => exact hsh.elim
  · intro acct' kind he
    have h1 := hElen _ rfl acct' kind he
    have h2 : max 1 (3 * D.acct.E.length) ≤ 100 := max_le (by norm_num) (by
      have := h.E_len; show 3 * D.acct.E.length ≤ 100; omega)
    exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)

end PubExit

/-! ### Where the pieces of the trial sit

In both layouts of the trial, `P_{s₀}` sits at `h₀ = opHead J`, the public backup of every other
head of `J` sits at that head, `Q_{s₀}` sits at the depot, and every title holds its two home
backups. So, `P` and the backups sit at the same titles in both layouts. As in
`OracleDensePrelimV2`, the two layouts differ only in which working slot and which shell they
spend, and each parks the other ones at the depot. -/

section TrialFacts

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
  {X : OPTrialOut n K k}

/-- **`P_{s₀}` sits at `h₀` in both layouts of the trial.** -/
lemma trial_P_at_head (hX : RootOPValid j₀ V inp r s₀ J X) (a : Fin 2) :
    r.v2.lay.S.fgLeft s₀ ∈ (X.st.layout a).placed (opHead inp J) := by
  obtain ⟨hk, hXv⟩ := hX
  rw [hXv.placed a]
  refine placedL_sub_placedOP ?_
  have h := OracleDensePrelimV2.held_mem_placed
    (L := layOP inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg X.base (rootSite inp r s₀ J)
      X.depT J (opHead inp J)) (a := a) (t := opHead inp J) (x := .arm s₀ 0)
    (by simp [holdV2, layOP, mkLayOP, rootSite, opSite])
  exact h

/-- **`Q_{s₀}` sits at the depot in both layouts of the trial.** -/
lemma trial_Q_at_depot (hX : RootOPValid j₀ V inp r s₀ J X) (a : Fin 2) :
    r.v2.lay.S.fgRight s₀ ∈ (X.st.layout a).placed (depot₀ inp) := by
  obtain ⟨hk, hXv⟩ := hX
  rw [hXv.placed a]
  refine placedL_sub_placedOP ?_
  have h := OracleDensePrelimV2.held_mem_placed
    (L := layOP inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg X.base (rootSite inp r s₀ J)
      X.depT J (opHead inp J)) (a := a) (t := depot₀ inp) (x := .arm s₀ 1)
    (by simp [holdV2, layOP, mkLayOP, rootSite, opSite])
  exact h

/-- **The public backup of every other head sits at that head in both layouts.** -/
lemma trial_pub_at_head (hX : RootOPValid j₀ V inp r s₀ J X) (a : Fin 2) {h : Fin k}
    (hh : h ∈ J) (hne : h ≠ opHead inp J) :
    pubSlot r.v2.lay.S J (opHead inp J) h ∈ (X.st.layout a).placed h := by
  obtain ⟨hk, hXv⟩ := hX
  rw [hXv.placed a]
  exact pub_mem_placedOP (Finset.mem_erase.mpr ⟨hne, hh⟩)

/-- **Every title holds its two home backups in both layouts.** -/
lemma trial_home (hX : RootOPValid j₀ V inp r s₀ J X) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    r.v2.lay.S.homeBackup (t, b) ∈ (X.st.layout a).placed t := by
  obtain ⟨hk, hXv⟩ := hX
  rw [hXv.placed a]
  refine placedL_sub_placedOP ?_
  exact OracleDensePrelimV2.held_mem_placed
    (L := layOP inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg X.base (rootSite inp r s₀ J)
      X.depT J (opHead inp J)) (a := a) (t := t) (x := .home t b) rfl

/-- **Every backup is within `η c_a` of `Q_{s₀}` in every row.** -/
lemma trial_pub_near_Q (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine)
    (hreg : OracleDenseFineRootComplete.OPReg inp r s₀ J) (h a : Fin k) :
    |inp.mval V a (pubSlot r.v2.lay.S J (opHead inp J) h).toSet -
        inp.mval V a (r.v2.lay.S.fgRight s₀).toSet| ≤
      r.v2.P.η * OracleDenseFineRootNonNeutral.resC r a :=
  pub_near_Q hinp hr hfine (pubCount_ge hr hreg) _ h s₀ a

end TrialFacts

/-! ## Part 7: The one-piece tail with public backups

The tail runs the trial, the children of both layouts (`OracleDenseMasterV2.runChildLoops`), and
then Section F.5 on the trial's state with the funded exit of Part 6. The state of the trial is
not the ready hand-off's, so the probe's hypothesis `SamePhys` with the ready hand-off fails, and
the runners of `OracleDenseF5ProbeBridge` and `OracleDenseFineRootFinish.FineF5Runner` do not
apply to it. We state what Section F.5 must do on the trial's state as one runner (`OPF5Runner`):
given the guarantees of the trial (`RootOPValid`) and the children's records, it runs the audit
core, the probe and Section F.5 with the auxiliary demand `opAuxJ` on the readers of `J`, and it
calls the funded exit with the facts of `OPExitCtx`. Section F.5 never reaches its calibrated
exit in this regime (`OracleDenseFineRootFinish.opJ_cal_absurd` on the ready hand-off), so the
runner has no calibrated exit. The trial fits `1/64` of the level budget, the children `2/64`, and
the runner `23/64` with the exit, so the tail fits `26/64` (`runRootOPPublicTail_spec`). -/

section PubTail

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost ChildrenOK)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost pairSteps)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

/-- **Section F.5 on the state of the one-piece trial.** On the trial's hand-off and the records
of its children, the runner runs the audit core on recut grants, the probe and Section F.5 with
the auxiliary demand `opAuxJ` of the readers of `J`. Whenever its funded exit, under the facts of
`OPExitCtx`, returns an outcome with the guarantee of the audit within `5/64` of the level budget,
the runner does so within `23/64`. -/
structure OPF5Runner where
  C_w_opf5 : ℝ
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → (r : FinePrelimReady n K k) →
    Fin r.v2.lay.S.numForeground → Finset (Fin k) → OPTrialOut n K k →
    (Fin 2 → List (ChildStep n K k)) →
    ((Fin k → List CakeSlot) → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)) →
    RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_opf5 ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (X : OPTrialOut n K k) (steps : Fin 2 → List (ChildStep n K k))
    (exit : (Fin k → List CakeSlot) → SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)),
    j₀ = inp.j → inp.j ≤ GlobalComplexity.levelsH K →
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) →
    inp.r_ref = OracleDensePrelim.heavyBuyer inp →
    r.Valid j₀ V inp → r.v2.lay.S.kind = .fine → OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
    RootOPValid j₀ V inp r s₀ J X → ChildrenOK C_w j₀ V inp blk X.st steps →
    (Finset.univ.image blk).card ≤ Bmax K → ContigBlk (blk ∘ (stockOrder k).symm) →
    (∀ base D u, OPExitCtx V inp blk r s₀ J base D u →
      SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (exit base D u)) →
    SpecDep V (fun out q => (q : ℝ) ≤ (23 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run inp r s₀ J X steps exit)

variable {n K k : ℕ}

/-- **The one-piece tail with public backups** (Sections E.4 and F.5): the trial, the children of
both layouts, and Section F.5 with the funded exit `runOPPubExit`. -/
noncomputable def runRootOPPublicTail (F : OPF5Runner) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  (rootOPTrial inp r s₀ J).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr X =>
        (OracleDenseMasterV2.runChildLoops rec blk inp X.st).bind fun L =>
          F.run inp r s₀ J X (pairSteps L.1 L.2) (runOPPubExit inp r s₀ J)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The one-piece tail with public backups meets its budget.** At the genuine root of a dense
level with fine stock and `heavyBuyer inp` as the reference buyer, in the one-piece regime with
no large demand, suppose that the children meet `MasterPost` at level `j + 1` and that Section F.5
on the trial's state meets its obligation (`OPF5Runner`). Then the tail returns an outcome with
the guarantee of the audit within `26/64` of the level budget. -/
theorem runRootOPPublicTail_spec (hCw : C_w_f5_probe ≤ C_w) (F : OPF5Runner)
    (hCf : F.C_w_opf5 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp)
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
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} (hreg : OPReg inp r s₀ J)
    (hbig : ¬ AuxAllBig r s₀) :
    SpecDep V (fun out q => (q : ℝ) ≤ (26 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootOPPublicTail F rec blk inp r s₀ J) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw7 : (10 : ℝ) ^ 7 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf' : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold OracleDenseFinePrelim.C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hcs : ClassSizeInv K inp := classSizeInv_root hinp hroot.symm
  unfold runRootOPPublicTail
  refine (rootOPTrial_spec hCw7 hinp hdense hr hreg).bind fun o m₁ ⟨hm₁, hdisc, hX⟩ => ?_
  rcases o with out | X
  · obtain ⟨D, i₁, i₂, rfl, hsem⟩ := hdisc _ rfl
    refine .pure ⟨?_, OracleDenseFinePrelim.auditPost_disc blk hsem⟩
    push_cast; linarith
  have hXv := hX X rfl
  obtain ⟨hk, hXv'⟩ := hXv
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec
    hXv'.st_valid (fun a => (hXv'.children hcs a).1) (fun a => (hXv'.children hcs a).2)).bind
    fun L m₂ ⟨hm₂, hch⟩ => ?_
  refine (F.spec C_w hCf V j₀ inp blk r s₀ J X _ _ hroot hdense hedges href hr hfine hreg hbig
    ⟨hk, hXv'⟩ hch hBmax hcontig fun base D u hctx =>
      runOPPubExit_spec hCf' hinp hdense hedges hr hfine hreg hctx).mono
    fun out m₃ ⟨hm₃, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end PubTail

/-! ## Part 8: The root nonneutral fine step with public backups

With the tail of Part 7, the one-piece regime no longer needs the funded one-piece exit
`OracleDenseFineRootFinish.RootOPExit` on the ready hand-off. The step is that of
`OracleDenseFineRootFinish.runRootFineComplete`, with `runRootOPPublicTail` as the one-piece tail
(`runRootFineOP`), and it meets the same budget of `32/64` (`runRootFineOP_spec`). -/

section AssemblyOP

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open LeanCubic.UpperBound.OracleDenseFineRootComplete
open LeanCubic.UpperBound.OracleDenseFineRootFinish (FineF5Runner RootPassTail rootCycF5
  rootWitF5_spec site_of_rule)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)

variable {n K k : ℕ}

/-- **The root nonneutral fine step with public backups**: the regime of
`OracleDenseFineRootComplete`, with the cycle tail of `OracleDenseFineRootFinish` and the one-piece
tail of Part 7. -/
noncomputable def runRootFineOP (F5 : FineF5Runner) (Pt : RootPassTail) (OPF : OPF5Runner)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  runRootFineNonNeutral inp r res (rootCycF5 F5 Pt rec blk inp r res)
    (runRootOPPublicTail OPF rec blk inp r)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The root nonneutral fine step with public backups meets its budget** (Sections E.3, E.4,
F.4 and F.5). The hypotheses are those of `OracleDenseFineRootFinish.runRootFineComplete_spec`,
with Section F.5 on the trial's state (`OPF5Runner`) in place of the funded one-piece exit on the
ready hand-off. The step returns an outcome with the guarantee of the audit within `32/64` of the
level budget. -/
theorem runRootFineOP_spec (hCw : C_w_f5_probe ≤ C_w) (F5 : FineF5Runner)
    (hCf : F5.C_w_f5 ≤ C_w) (Pt : RootPassTail) (hCp : Pt.C_w_pass ≤ C_w) (OPF : OPF5Runner)
    (hCo : OPF.C_w_opf5 ≤ C_w)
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
    (hsite : RuleSiteFact rootCycleSites inp r) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootFineOP F5 Pt OPF rec blk inp r res) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf' : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold OracleDenseFinePrelim.C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  unfold runRootFineOP runRootFineNonNeutral
  split_ifs with h h2 hbig
  · set D := h.choose with hDdef
    have hD : D.Good inp (pairD r) (resC r) := h.choose_spec
    have hsD : r.v2.lay.site = D.site (OracleDenseC2Prelim.depot₀ inp) :=
      site_of_rule hinp hr hsite h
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
        refine (rootWitF5_spec hCw F5 hCf hinp hdense hroot rec blk hBb hb hcontig hrec hr hfine
          hres hpos hret hz hcls (hw x) hX hY heq hgap' (hfit (D.wt x))).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
    | pass mk hZ =>
        refine (Pt.spec C_w hCp F5 hCf V j₀ inp rec blk hBb hb hcontig hrec r res D mk hZ hz hcls
          ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩ hsD).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact OracleDenseFinePrelim.auditPost_disc blk hs
  · exact (runRootOPPublicTail_spec hCw OPF hCo hinp hdense hroot hedges href rec blk hBb hb
      hcontig hrec hr hfine h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ =>
        ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_good_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩

end AssemblyOP


end LeanCubic.UpperBound.OracleDenseFineRootOP
