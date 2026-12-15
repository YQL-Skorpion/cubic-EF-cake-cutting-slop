import LeanCubic.UpperBound.OracleDenseBlockPrelim
import LeanCubic.UpperBound.OracleDenseF1Transfer

/-!
# The preliminary stage of a dense level, version 2

`runDensePrelimV2` is the preliminary stage of a dense call at level `1 ≤ j ≤ H` (Sections C.2,
F.2 and G.1, Appendices D, E and H.1). It follows `OracleDenseC2Prelim.runDenseC2Prelim`, with
three changes that the later stages need (`task-2187`, `task-2188` and `task-2039`).

1. *Everything is cut in the stock's order.* The stock cuts its home backups in its own order of
   titles `stockOrder k` (`stockPos_stockP`), so the stage cuts its bases in that order and its
   shell grants in the depot-first stock order (`shellPos`, `shellTitle`). On titles relabelled
   by `π_blk blk`, the joint blocks are intervals of the stock's order (`contigBlk_π_blk`).
2. *The stricter fit of Appendix D.* The class fit error must be at most
   `δ_cap = F N^{-1245} / (400 k)` (`FitV2`). Otherwise the call pays a heavy private batch at once
   (`payTreeV`, Lemma D.1 and Section D.2 at this threshold, `payTreeV_spec`).
3. *The arms are placed before the bases are cut.* Every incoming class reads every arm, a site
   rule (`SiteRule`) chooses the two titles of every pair from these readings, and each title's
   base target is lowered by the arms placed at it (`βV2`). The rule `appESites` uses the fronts
   of Lemma C.1 with the private depot as back in an enclosed call (`appESites_enclosed`), and
   the sites of Lemma C.2 at a root entrance (`appESites_root`).

## What the module proves

* *The leftover has `O(m)` slots* (Part 3). The `2k` local slots of the stock fill one slot
  `U_loc` (`locConsec`), so the cake of the working slot outside all stock pieces is computed by
  removing `O(m)` slots (`loV2`, `loV2_set`), and `loV2_length` gives at most `604 m + 24` slots.
* *The layouts* (Parts 4 to 7). `layoutV2_cover` shows that each layout covers the working slot.
  `mkFullV2_core` gives the core facts `OracleDenseC2Prelim.C2Core` of the layouts of passed tests,
  so the assembly of `OracleDenseC2Prelim` applies unchanged. Since `700 m + 700 ≤ k` at a dense
  level (`mS_small`), every title holds at most `20 k` pieces and the scores transfer within
  `5 δ_s`.
* *The stage* (Parts 8 to 11). `runDensePrelimV2With_spec` holds for every site rule, and
  `runDensePrelimV2_spec` for `appESites`: the stage asks at most `(30/64) levelWorkBudget C_w K j`
  queries for `C_w ≥ C_w_prelim_v2`, and returns either a verified outcome with `HeldBound`, or a
  ready hand-off whose `PrelimV2Ready.Valid` records, beyond the guarantees of Section C.2, the
  consecutive cuts in the stock's order, the arms at their sites, the leftover bound, the fit
  `FitV2`, and the compression error `K_tax b_i ≤ F σ_i(W) / (200 k)` at `K_tax = N^{1245}`
  (`bErr_strict`, which is the hypothesis `hbfit` of `OracleDenseF1Transfer`). The audit extension
  records `K_tax = N^{1245}`. `prelimV2Runner` is the callback of `OracleDenseLoop`.
* *The runs of the level's own pieces* (Part 12). The two backups of a title form one slot, and
  these pair slots are a consecutive cut of `U_loc` in the stock's order (`pairSlot_consec`).
  `ownPieces` shows that the pieces of a ready layout, together with further grants made of one
  family cut in the stock's order and at most `794 m + 468` exceptions and further pieces, meet
  the hypotheses `hPElen`, `hPEe` and `hPEruns` of `OracleDenseBlockPrelim.denseGrantsFrag2_of_layout`
  whenever the joint blocks are intervals of the stock's order.
* *The calibrated exit with direct swaps* (Part 13). Flipping a pair swaps its two arms between
  its two sites, so the candidates are the orientations of the pairs and no home backup moves
  (`directSwap`, `directSwap_flip`). `runCalExitV2` runs it through
  `OracleDenseNarrowPay.runPlacementNarrow`. `runCalExitV2_spec` gives a verified outcome, a
  payment whenever the placement pays, the fragment bound, and `acct.E.length ≤ divSlotCap K j`
  for a pool of at most `33` slots.
* *Further facts of a ready hand-off* (Part 14): the homes and arms at their titles, the depot's
  pieces, `shell_ref`, `c2_free`, and the calibration demand `aux_p`.

## Choices that differ from the prompt

* *The relabelling.* With `π_blk blk = (sortPerm blk).trans (stockOrder k)`, the composite
  `(blk ∘ π_blk blk) ∘ (stockOrder k).symm` is not `blk ∘ sortPerm blk` in general. We take
  `π_blk blk = (stockOrder k).trans (sortPerm blk)`, for which it is (`contigBlk_π_blk`).
* *The depot's shell grant* is an exception of the shell family. The other grants, read in the
  stock's order with an empty slot at the depot's position, are a consecutive cut of the shell
  after the depot's grant (`skipFam_consec`). So the shells need no separate run lemma.
* *The leftover* removes `U_loc`, the special slots, the arms, the base remainder, `C_0` and the
  promoted backups from the working slot, and adds back the promoted local slots inside the
  working slot. This gives at most `604 m + 24` slots.
* *The depot* holds the six other special slots as whole pieces, and the arms are not parked
  there. The base target of a title is lowered by `F` per arm placed at it.
* *Precision.* `δ_cap` uses `OracleDenseC2Prelim.yp`, which equals `OracleDenseAuditF5.ypow`
  (`ypow_eq_yp`).

## What the module does not build

* *The fine dichotomy at a root entrance.* The rule places fine pairs like comparable ones (the
  sites of Lemma C.2). The neutral-back split, the cycles of Lemma E.1 and the one-piece regime of
  Section E.4 are not chosen, so `aux_p` records only the demand of a failed calibration, and the
  stage records no extra probes for face debits.
* *Completeness of the calibrated exit.* `runCalExitV2_spec` pays whenever the placement pays
  (`Placement.Pays`). Deriving `Pays` from the sites (Lemmas C.1 and C.2 at the exit's pool units)
  and bounding `costNarrow` by `(10/64) levelWorkBudget` are left to the caller, as in
  `OracleDensePlacements.ExitHyp`. The decomposition of the stopped layout outside the pool into
  bases and arms (`OracleLastStep2.PiecesValid`) is an input.
* *The extended invariant of the outcomes.* `ownPieces` gives the hypotheses on the level's own
  pieces. `DenseOutFrag2` of the outcomes of the calibrated exit and of the private-price exit is
  not assembled here.
-/

namespace LeanCubic.UpperBound.OracleDensePrelimV2

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The stock's order of titles -/

section Orders

variable {k : ℕ}

/-- **The stock's order of titles.** The stock of Section C.2 cuts the home backups of the titles
in this order (`OracleDenseBlockPrelim.stockPos`), and the stage cuts its bases and shell grants
in the same order. -/
noncomputable def stockOrder (k : ℕ) : Fin k ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_fin k)

/-- The stock's order is the order `stockPos` of the stock that the stage prepares. -/
lemma stockPos_stockP {n K : ℕ} (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) :
    ∀ t, ((stockPos (OracleDenseC2Prelim.stockP inp hk) t : Fin k) : ℕ) = (stockOrder k t : ℕ) :=
  fun _ => rfl

/-- The relabelling that makes the joint blocks intervals of the stock's order: relabelled title
`t` is the original title `sortPerm blk (stockOrder k t)`. -/
noncomputable def π_blk {β : Type*} [DecidableEq β] (blk : Fin k → β) : Fin k ≃ Fin k :=
  (stockOrder k).trans (sortPerm blk)

/-- **On the relabelled titles, the joint blocks are intervals of the stock's order.** -/
theorem contigBlk_π_blk {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    ContigBlk ((blk ∘ π_blk blk) ∘ (stockOrder k).symm) := by
  have : (blk ∘ π_blk blk) ∘ (stockOrder k).symm = blk ∘ sortPerm blk := by
    funext x; simp [π_blk]
  rw [this]; exact contigBlk_sortPerm blk

/-- The cut position of title `t` in the depot-first stock order: the depot first, then the other
titles in the stock's order. -/
noncomputable def shellPos (d : Fin k) : Fin k ≃ Fin k :=
  (stockOrder k).trans (Fin.cycleRange (stockOrder k d))

/-- The title at cut position `i` of the depot-first stock order. -/
noncomputable def shellTitle (d : Fin k) : Fin k ≃ Fin k := (shellPos d).symm

lemma shellPos_self (hk : 1 ≤ k) (d : Fin k) : shellPos d d = ⟨0, hk⟩ := by
  have : NeZero k := ⟨by omega⟩
  simp only [shellPos, Equiv.trans_apply, Fin.cycleRange_self]
  rfl

lemma shellTitle_zero (hk : 1 ≤ k) (d : Fin k) : shellTitle d ⟨0, hk⟩ = d := by
  rw [shellTitle, Equiv.symm_apply_eq, shellPos_self hk]

lemma shellPos_lt (hk : 1 ≤ k) {d t : Fin k} (h : stockOrder k t < stockOrder k d) :
    (shellPos d t).val = (stockOrder k t).val + 1 := by
  have : NeZero k := ⟨by omega⟩
  simp only [shellPos, Equiv.trans_apply, Fin.cycleRange_of_lt h]
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt]
  have := (stockOrder k d).isLt
  have : (stockOrder k t).val < (stockOrder k d).val := h
  omega

lemma shellPos_gt {d t : Fin k} (h : stockOrder k d < stockOrder k t) :
    shellPos d t = stockOrder k t := by
  simp only [shellPos, Equiv.trans_apply, Fin.cycleRange_of_gt h]

end Orders

/-! ## Part 2: Families cut consecutively -/

section Consec

variable {k : ℕ}

lemma consec_left_le {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) (p : Fin k) : X.leftEnd ≤ (F p).leftEnd := by
  rcases Nat.eq_zero_or_pos p.val with h | h
  · have e : p = ⟨0, hk⟩ := Fin.ext h
    rw [e, hP.hFirstLeft]
  · have h1 := hP.rightEnd_le_leftEnd_of_lt p.isLt h
    have h2 := (F ⟨0, by omega⟩).hLe
    rw [hP.hFirstLeft] at h2
    simp only [Fin.eta] at h1
    linarith

lemma consec_right_le {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) (p : Fin k) : (F p).rightEnd ≤ X.rightEnd := by
  rcases Nat.lt_or_ge p.val (k - 1) with h | h
  · have h1 := hP.rightEnd_le_leftEnd_of_lt (a := p.val) (b := k - 1) (by omega) h
    have h2 := (F ⟨k - 1, by omega⟩).hLe
    have h3 := hP.hLastRight
    simp only [Fin.eta] at h1
    linarith
  · have e : p = ⟨k - 1, by omega⟩ := Fin.ext (by have := p.isLt; simp; omega)
    rw [e, hP.hLastRight]

/-- The pieces of a consecutive cut fill the slot. -/
lemma consec_iUnion {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) : (⋃ p, (F p).toSet) = X.toSet := by
  have h := consec_iUnion_Icc hP 0 (k - 1) (by omega)
  have e1 : (⟨0 + (k - 1), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp)
  rw [e1, hP.hFirstLeft, hP.hLastRight] at h
  show _ = Set.Ioc X.leftEnd X.rightEnd
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hx⟩; exact ⟨i, ⟨Nat.zero_le _, by have := i.isLt; omega⟩, hx⟩
  · rintro ⟨i, -, hx⟩; exact ⟨i, hx⟩

/-- An empty slot at the point `x` of `[0, 1]`. -/
def emptyAt (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : CakeSlot := ⟨x, x, h0, le_rfl, h1⟩

lemma emptyAt_toSet (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (emptyAt x h0 h1).toSet = ∅ := by
  ext y; simp only [emptyAt, CakeSlot.toSet, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
  intro h; linarith [h.1, h.2]

/-- The slot after the first piece of a consecutive cut. -/
def afterFirst {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) : CakeSlot :=
  ⟨(F ⟨0, hk⟩).rightEnd, X.rightEnd, (F _).hLeft.trans (F _).hLe, consec_right_le hP _, X.hRight⟩

open Classical in
/-- **The depot-first cut seen in the stock's order.** The piece of the title at stock position
`p`, for every title other than the depot, and an empty piece at the depot's position `p₀`. -/
noncomputable def skipFam (F : Fin k → CakeSlot) (p₀ : Fin k) (p : Fin k) : CakeSlot :=
  if h : p.val < p₀.val then F ⟨p.val + 1, by omega⟩
  else if p = p₀ then emptyAt (F p₀).rightEnd ((F p₀).hLeft.trans (F p₀).hLe) (F p₀).hRight
  else F p

/-- **The pieces cut in depot-first order, other than the depot's, are a consecutive cut in the
stock's order, with an empty piece at the depot's position.** -/
lemma skipFam_lt (F : Fin k → CakeSlot) {p₀ p : Fin k} (h : p.val < p₀.val) :
    skipFam F p₀ p = F ⟨p.val + 1, by omega⟩ := by
  unfold skipFam; rw [dite_eq_left h]

lemma skipFam_self (F : Fin k → CakeSlot) (p₀ : Fin k) :
    skipFam F p₀ p₀ = emptyAt (F p₀).rightEnd ((F p₀).hLeft.trans (F p₀).hLe) (F p₀).hRight := by
  unfold skipFam; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]

lemma skipFam_gt (F : Fin k → CakeSlot) {p₀ p : Fin k} (h : p₀.val < p.val) :
    skipFam F p₀ p = F p := by
  unfold skipFam
  rw [dite_eq_right (by omega), ite_eq_right (fun e => by rw [e] at h; exact lt_irrefl _ h)]

/-- **The pieces cut in depot-first order, other than the depot's, are a consecutive cut in the
stock's order, with an empty piece at the depot's position.** -/
theorem skipFam_consec {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) (p₀ : Fin k) :
    IsConsecutiveShellPartition hk (afterFirst hP) (skipFam F p₀) := by
  have hadj := hP.hAdj
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · show (skipFam F p₀ ⟨0, hk⟩).leftEnd = (F ⟨0, hk⟩).rightEnd
    rcases Nat.eq_zero_or_pos p₀.val with h0 | h0
    · have e : p₀ = ⟨0, hk⟩ := Fin.ext h0
      rw [← e, skipFam_self]; rfl
    · rw [skipFam_lt F (p := ⟨0, hk⟩) h0]
      exact (hadj 0 (by omega)).symm
  · show (skipFam F p₀ ⟨a, by omega⟩).rightEnd = (skipFam F p₀ ⟨a + 1, ha⟩).leftEnd
    rcases Nat.lt_trichotomy (a + 1) p₀.val with h | h | h
    · rw [skipFam_lt F (p := ⟨a, by omega⟩) (show a < p₀.val by omega),
        skipFam_lt F (p := ⟨a + 1, ha⟩) (show a + 1 < p₀.val from h)]
      exact hadj (a + 1) (by omega)
    · obtain rfl : p₀ = ⟨a + 1, ha⟩ := Fin.ext h.symm
      rw [skipFam_lt F (p := ⟨a, by omega⟩) (show a < a + 1 by omega), skipFam_self]
      rfl
    · rcases Nat.lt_or_ge p₀.val a with h' | h'
      · rw [skipFam_gt F (p := ⟨a, by omega⟩) h',
          skipFam_gt F (p := ⟨a + 1, ha⟩) (show p₀.val < a + 1 by omega)]
        exact hadj _ ha
      · obtain rfl : p₀ = ⟨a, Nat.lt_of_succ_lt ha⟩ := Fin.ext (show p₀.val = a by omega)
        rw [skipFam_self, skipFam_gt F (p := ⟨a + 1, ha⟩) (show a < a + 1 by omega)]
        exact hadj _ ha
  · show (skipFam F p₀ ⟨k - 1, by omega⟩).rightEnd = X.rightEnd
    rcases Nat.lt_or_ge p₀.val (k - 1) with h | h
    · rw [skipFam_gt F (p := ⟨k - 1, by omega⟩) (show p₀.val < k - 1 from h)]
      exact hP.hLastRight
    · have e : p₀ = ⟨k - 1, by omega⟩ := Fin.ext (show p₀.val = k - 1 by have := p₀.isLt; omega)
      rw [e, skipFam_self]; exact hP.hLastRight

end Consec

/-! ## Part 3: The leftover of the stock in `O(m)` slots

The stock of Section C.2 cuts its `2k` local slots in one sweep, so they fill one slot `U_loc`
(`locConsec`). Every home backup of a title that was not promoted is its own local slot. So the
cake of the working slot that no stock piece holds is the working slot minus `U_loc` and the
`O(m)` other stock pieces, together with the promoted local slots minus those pieces. Both parts
are computed by removing `O(m)` slots, so the leftover has `O(m)` slots whatever `k` is
(`loV2_length`). -/

section Leftover

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The local backup slots of a stock, in the order of the cut. -/
noncomputable def locSlot (S : PreparedStock P) (l : Fin (2 * P.k)) : CakeSlot :=
  S.rawLocalBackup (P.localIdxEquiv l)

/-- The local backup slots were cut consecutively. -/
def LocAdj (S : PreparedStock P) : Prop :=
  ∀ p (h : p + 1 < 2 * P.k), (locSlot S ⟨p, by omega⟩).rightEnd = (locSlot S ⟨p + 1, h⟩).leftEnd

/-- **Every stock of the memoized preparation has consecutive local slots.** -/
theorem locAdj_of_raw {bank : CakeSlot} {raw : RawStockTranscript P}
    (h : SlotsAdj bank raw.allSlots) : LocAdj (assemblePreparedStock raw) := by
  intro p hp
  have e : ∀ l, locSlot (assemblePreparedStock raw) l = raw.localSlot l := by
    intro l
    unfold locSlot
    rw [rawLocalBackup_eq, Equiv.symm_apply_apply]
  rw [e, e]
  exact localSlot_adj h p hp

lemma two_k_pos (P : StockParams (Fin k) (Fin k)) : 1 ≤ 2 * P.k := by
  have := P.hk1; omega

/-- The slot that the local backups fill. -/
noncomputable def uLoc (S : PreparedStock P) : CakeSlot :=
  ⟨(locSlot S ⟨0, two_k_pos P⟩).leftEnd,
    max (locSlot S ⟨0, two_k_pos P⟩).leftEnd (locSlot S ⟨2 * P.k - 1, by have := two_k_pos P; omega⟩).rightEnd,
    (locSlot S _).hLeft, le_max_left _ _,
    max_le ((locSlot S _).hLe.trans (locSlot S _).hRight) (locSlot S _).hRight⟩

lemma locSlot_chain {S : PreparedStock P} (hadj : LocAdj S) :
    ∀ p (h : p < 2 * P.k), (locSlot S ⟨0, two_k_pos P⟩).leftEnd ≤ (locSlot S ⟨p, h⟩).rightEnd
  | 0, _ => (locSlot S _).hLe
  | p + 1, h => by
      have ih := locSlot_chain hadj p (by omega)
      have e := hadj p h
      have := (locSlot S ⟨p + 1, h⟩).hLe
      linarith

/-- **The local slots are a consecutive cut of `U_loc`.** -/
theorem locConsec {S : PreparedStock P} (hadj : LocAdj S) :
    IsConsecutiveShellPartition (two_k_pos P) (uLoc S) (locSlot S) := by
  refine ⟨rfl, hadj, ?_⟩
  show _ = max _ _
  rw [max_eq_right (locSlot_chain hadj _ _)]

/-- The title backups whose local slot was promoted. -/
noncomputable def promL (S : PreparedStock P) : List (Fin k × Fin 2) :=
  (Finset.univ \ S.unpromotedLocal).toList

lemma mem_promL {S : PreparedStock P} {jb : Fin k × Fin 2} :
    jb ∈ promL S ↔ jb ∉ S.unpromotedLocal := by
  simp [promL]

/-- The stock pieces other than the home backups of unpromoted titles. -/
noncomputable def xList (S : PreparedStock P) : List CakeSlot :=
  (List.finRange 8).map (fun i => atom S (.sp i)) ++ (armIdx k S.numForeground).map (atom S) ++
    [atom S .baseR, atom S .c0] ++ (promL S).map S.homeBackup

/-- The two slots of `[0, 1]` outside `W`. -/
def complW (W : CakeSlot) : List CakeSlot :=
  [⟨0, W.leftEnd, le_rfl, W.hLeft, W.hLe.trans W.hRight⟩,
    ⟨W.rightEnd, 1, W.hLeft.trans W.hLe, W.hRight, le_rfl⟩]

/-- **The leftover of the stock in the working slot `W`.** -/
noncomputable def loV2 (S : PreparedStock P) (W : CakeSlot) : List CakeSlot :=
  subtractAll [W] (uLoc S :: xList S) ++
    subtractAll ((promL S).map S.rawLocalBackup) (xList S ++ complW W)

lemma length_xList (S : PreparedStock P) :
    (xList S).length = 10 + 2 * S.numForeground + (promL S).length := by
  simp [xList, OracleDenseC2Prelim.length_armIdx]
  ring

lemma locSlot_disj {S : PreparedStock P} (hadj : LocAdj S) {l l' : Fin (2 * P.k)} (h : l ≠ l') :
    Disjoint (locSlot S l).toSet (locSlot S l').toSet :=
  (locConsec hadj).pairwise_disjoint h

lemma rawLocal_eq_locSlot (S : PreparedStock P) (jb : Fin k × Fin 2) :
    S.rawLocalBackup jb = locSlot S (P.localIdxEquiv.symm jb) := by
  unfold locSlot; rw [Equiv.apply_symm_apply]

lemma rawLocal_disj {S : PreparedStock P} (hadj : LocAdj S) {jb jb' : Fin k × Fin 2}
    (h : jb ≠ jb') : Disjoint (S.rawLocalBackup jb).toSet (S.rawLocalBackup jb').toSet := by
  rw [rawLocal_eq_locSlot, rawLocal_eq_locSlot]
  exact locSlot_disj hadj (fun e => h (P.localIdxEquiv.symm.injective e))

lemma rawLocal_sub_uLoc {S : PreparedStock P} (hadj : LocAdj S) (jb : Fin k × Fin 2) :
    (S.rawLocalBackup jb).toSet ⊆ (uLoc S).toSet := by
  rw [rawLocal_eq_locSlot]
  exact (locConsec hadj).subset_shell _

lemma promRaw_pw {S : PreparedStock P} (hadj : LocAdj S) :
    PW ((promL S).map S.rawLocalBackup) := by
  unfold PW
  rw [List.pairwise_map]
  exact (Finset.nodup_toList _).imp fun h => rawLocal_disj hadj h

/-- **The leftover has `O(m)` slots.** -/
theorem loV2_length {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {S : PreparedStock P}
    (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot) :
    (loV2 S W).length ≤ 604 * P.m + 24 := by
  have hpr : (promL S).length ≤ 200 * P.m := by
    have := hS.hPromotedReplacedLe
    simpa [promL] using this
  have hnf := nf_le_m hS
  have h1 := subtractAll_length (List.pairwise_singleton (fun S T : CakeSlot =>
    Disjoint S.toSet T.toSet) W) (uLoc S :: xList S)
  have h2 := subtractAll_length (promRaw_pw hadj) (xList S ++ complW W)
  unfold loV2
  rw [List.length_append]
  simp only [List.length_cons, List.length_nil, length_xList] at h1
  rw [List.length_append, length_xList, List.length_map] at h2
  have h3 : (complW W).length = 2 := rfl
  omega

end Leftover

/-! ### What the leftover covers -/

section LeftoverSet

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)} {B : EntranceBank n (Fin k)}
  {V : Fin n → CakeValuation} {S : PreparedStock P}

lemma mem_sls {L : List CakeSlot} {x : ℝ} : x ∈ TK.slotListSet L ↔ ∃ T ∈ L, x ∈ T.toSet :=
  OracleDenseAuditG3.mem_slotListSet

lemma slot_unit (T : CakeSlot) {z : ℝ} (hz : z ∈ T.toSet) : 0 < z ∧ z ≤ 1 :=
  ⟨lt_of_le_of_lt T.hLeft hz.1, hz.2.trans T.hRight⟩

lemma mem_complW {W : CakeSlot} {z : ℝ} (hz : 0 < z ∧ z ≤ 1) :
    z ∈ TK.slotListSet (complW W) ↔ z ∉ W.toSet := by
  rw [mem_sls]
  simp only [complW, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    CakeSlot.toSet, Set.mem_Ioc, not_and, not_le]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩) h1
    · linarith
    · exact h
  · intro h
    by_cases h1 : W.leftEnd < z
    · exact Or.inr ⟨h h1, hz.2⟩
    · exact Or.inl ⟨hz.1, le_of_not_gt h1⟩

lemma mem_uLoc (hadj : LocAdj S) {z : ℝ} :
    z ∈ (uLoc S).toSet ↔ ∃ jb, z ∈ (S.rawLocalBackup jb).toSet := by
  rw [← consec_iUnion (locConsec hadj), Set.mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨P.localIdxEquiv l, hl⟩
  · rintro ⟨jb, hjb⟩; rw [rawLocal_eq_locSlot] at hjb; exact ⟨_, hjb⟩

lemma mem_promRaw {z : ℝ} :
    z ∈ TK.slotListSet ((promL S).map S.rawLocalBackup) ↔
      ∃ jb, jb ∉ S.unpromotedLocal ∧ z ∈ (S.rawLocalBackup jb).toSet := by
  rw [mem_sls]
  simp only [List.mem_map, mem_promL]
  constructor
  · rintro ⟨T, ⟨jb, hjb, rfl⟩, hz⟩; exact ⟨jb, hjb, hz⟩
  · rintro ⟨jb, hjb, hz⟩; exact ⟨_, ⟨jb, hjb, rfl⟩, hz⟩

lemma atom_home (S : PreparedStock P) (jb : Fin k × Fin 2) :
    atom S (.home jb.1 jb.2) = S.homeBackup jb := rfl

lemma xList_atoms {T : CakeSlot} (hT : T ∈ xList S) : ∃ x, T = atom S x := by
  simp only [xList, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hT
  rcases hT with (((⟨i, rfl⟩ | ⟨x, -, rfl⟩) | (rfl | rfl)) | ⟨jb, -, rfl⟩)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, (atom_home S jb).symm⟩

/-- **The stock pieces are the pieces of `xList` and the home backups of unpromoted titles.** -/
lemma mem_Ulist (hS : PreparedStockValid B V P S) {z : ℝ} :
    z ∈ TK.slotListSet (Ulist S) ↔
      z ∈ TK.slotListSet (xList S) ∨
        ∃ jb, jb ∈ S.unpromotedLocal ∧ z ∈ (S.rawLocalBackup jb).toSet := by
  unfold Ulist
  rw [slotListSet_map_atoms]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, -, hz⟩
    cases x with
    | sp i => exact Or.inl (mem_sls.mpr ⟨_, by simp [xList], hz⟩)
    | home t b =>
        by_cases hu : (t, b) ∈ S.unpromotedLocal
        · refine Or.inr ⟨(t, b), hu, ?_⟩
          rw [← hS.hUnpromotedEq _ hu]; exact hz
        · exact Or.inl (mem_sls.mpr ⟨S.homeBackup (t, b), by
            simp only [xList, List.mem_append, List.mem_map]
            exact Or.inr ⟨(t, b), mem_promL.mpr hu, rfl⟩, hz⟩)
    | arm s b => exact Or.inl (mem_sls.mpr ⟨atom S (.arm s b), by
        simp only [xList, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨_, mem_armIdx s b, rfl⟩)), hz⟩)
    | baseR => exact Or.inl (mem_sls.mpr ⟨_, by simp [xList], hz⟩)
    | c0 => exact Or.inl (mem_sls.mpr ⟨_, by simp [xList], hz⟩)
  · rintro (hz | ⟨jb, hu, hz⟩)
    · obtain ⟨T, hT, hz⟩ := mem_sls.mp hz
      obtain ⟨x, rfl⟩ := xList_atoms hT
      exact ⟨x, mem_allIdx x, hz⟩
    · refine ⟨.home jb.1 jb.2, mem_allIdx _, ?_⟩
      rw [atom_home, hS.hUnpromotedEq _ hu]; exact hz

/-- **The leftover is the working slot outside the stock pieces.** -/
theorem loV2_set (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot) :
    TK.slotListSet (loV2 S W) = W.toSet \ TK.slotListSet (Ulist S) := by
  ext z
  unfold loV2
  rw [TK.slotListSet_append, subtractAll_set, subtractAll_set, TK.slotListSet_singleton,
    TK.slotListSet_cons, TK.slotListSet_append]
  simp only [Set.mem_union, Set.mem_sdiff, mem_Ulist hS, mem_uLoc hadj, mem_promRaw, not_or,
    not_exists, not_and]
  constructor
  · rintro (⟨hW, ⟨hU, hX⟩⟩ | ⟨⟨jb, hjb, hz⟩, hX, hc⟩)
    · exact ⟨hW, hX, fun jb _ h => hU jb h⟩
    · have hW : z ∈ W.toSet := by
        by_contra hW
        exact hc ((mem_complW (slot_unit _ hz)).mpr hW)
      refine ⟨hW, hX, fun jb' hjb' hz' => ?_⟩
      have hne : jb ≠ jb' := fun e => hjb (e ▸ hjb')
      exact Set.disjoint_left.mp (rawLocal_disj hadj hne) hz hz'
  · rintro ⟨hW, hX, hu⟩
    by_cases hU : ∃ jb, z ∈ (S.rawLocalBackup jb).toSet
    · obtain ⟨jb, hz⟩ := hU
      refine Or.inr ⟨⟨jb, fun h => hu jb h hz, hz⟩, hX, fun hc => ?_⟩
      exact (mem_complW (slot_unit _ hz)).mp hc hW
    · push Not at hU
      exact Or.inl ⟨hW, fun jb => hU jb, hX⟩

lemma loV2_pw (hadj : LocAdj S) (W : CakeSlot) : PW (loV2 S W) := by
  unfold loV2
  refine pw_append' (subtractAll_pw (List.pairwise_singleton _ _) _)
    (subtractAll_pw (promRaw_pw hadj) _) ?_
  rw [subtractAll_set, subtractAll_set, TK.slotListSet_singleton, TK.slotListSet_cons,
    Set.disjoint_left]
  intro z h1 h2
  rw [Set.mem_sdiff, Set.mem_union, not_or] at h1
  rw [Set.mem_sdiff, mem_promRaw] at h2
  obtain ⟨jb, -, hz⟩ := h2.1
  exact h1.2.1 (rawLocal_sub_uLoc hadj jb hz)

lemma loV2_sub (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot) :
    TK.slotListSet (loV2 S W) ⊆ W.toSet := by
  rw [loV2_set hS hadj]; exact Set.sdiff_subset

lemma loV2_disj (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot)
    (x : AIdx k S.numForeground) : Disjoint (TK.slotListSet (loV2 S W)) (atom S x).toSet := by
  rw [loV2_set hS hadj]
  refine Set.disjoint_sdiff_left.mono_right ?_
  exact mem_slotListSet (List.mem_map_of_mem (mem_allIdx x))

lemma loV2_disj_list (hS : PreparedStockValid B V P S) (hadj : LocAdj S) (W : CakeSlot)
    (xs : List (AIdx k S.numForeground)) :
    Disjoint (TK.slotListSet (loV2 S W)) (TK.slotListSet (xs.map (atom S))) := by
  rw [slotListSet_map_atoms, Set.disjoint_iUnion₂_right]
  exact fun x _ => loV2_disj hS hadj W x

lemma U_loV2_cover (hS : PreparedStockValid B V P S) (hadj : LocAdj S) :
    TK.slotListSet (Ulist S) ∪ TK.slotListSet (loV2 S B.bank) = B.bank.toSet := by
  rw [loV2_set hS hadj]
  refine Set.union_sdiff_cancel ?_
  unfold Ulist
  rw [slotListSet_map_atoms]
  exact Set.iUnion₂_subset fun x _ => atom_sub hS x

end LeftoverSet

/-! ## Part 4: The two layouts, with the arms at their sites

In layout `a`, every title holds its base grant, its grant of the shell `T_a`, its two home backups,
and the arms placed at it. The depot also holds the other working slot and shell, the anchor
host, the spares, the calibration host and the leftover. The working slot `W_a` and, unless the
stock is equal, the reserve `C_0` are held unspent. Each arm sits at the title `site s b` in both
layouts, so arms do not move between the layouts. -/

section LayoutV2Defs

open OracleDenseC2Prelim

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The data of the two layouts. -/
structure LayV2 (k : ℕ) (P : StockParams (Fin k) (Fin k)) where
  S : PreparedStock P
  sg : Fin 2 → Fin k → CakeSlot
  base : Fin k → CakeSlot
  β : Fin k → ℝ
  depT : List (CakeSlot × ℝ)
  site : Fin S.numForeground → Fin 2 → Fin k
  d : Fin k
  F : ℝ

/-- The title of an arm under a site map, and the depot for every other piece. -/
def armSiteOf {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (d : Fin k) : AIdx k nf → Fin k
  | .arm s b => site s b
  | _ => d

/-- The title of an arm (and the depot for every other piece). -/
def armSite (L : LayV2 k P) : AIdx k L.S.numForeground → Fin k := armSiteOf L.site L.d

/-- The arms placed at title `t`. -/
def armsAt (L : LayV2 k P) (t : Fin k) : List (AIdx k L.S.numForeground) :=
  (armIdx k L.S.numForeground).filter fun x => armSite L x = t

/-- The whole special slots at the depot in layout `a`: all but `W_a` and `T_a`. -/
def extraV2 (k nf : ℕ) (a : Fin 2) : List (AIdx k nf) :=
  [.sp (wO a), .sp (tO a), .sp 6, .sp 2, .sp 3, .sp 7]

/-- The whole stock pieces held by title `t` in layout `a`. -/
def heldAt (L : LayV2 k P) (a : Fin 2) (t : Fin k) : List (AIdx k L.S.numForeground) :=
  [.home t 0, .home t 1] ++ armsAt L t ++ (if t = L.d then extraV2 k L.S.numForeground a else [])

/-- The holder of a stock piece in layout `a`, if a title holds it whole. -/
def holdV2 (L : LayV2 k P) (a : Fin 2) : AIdx k L.S.numForeground → Option (Fin k)
  | .sp i => if i = wI a ∨ i = tI a then none else some L.d
  | .home t _ => some t
  | .arm s b => some (L.site s b)
  | .baseR => none
  | .c0 => none

/-- **The pieces at title `t` in layout `a`**, each with its reference fraction. -/
noncomputable def placedT (L : LayV2 k P) (a : Fin 2) (t : Fin k) : List (CakeSlot × ℝ) :=
  [(L.base t, L.β t), (L.sg a t, L.F / k)] ++ (heldAt L a t).map (fun x => (atom L.S x, L.F)) ++
    (if t = L.d then L.depT else [])

/-- The pieces at title `t` in layout `a`. -/
noncomputable def placedL (L : LayV2 k P) (a : Fin 2) (t : Fin k) : List CakeSlot :=
  (placedT L a t).map Prod.fst

/-- The pieces held unspent in layout `a`. -/
def restV2 (L : LayV2 k P) (ne : Bool) (a : Fin 2) : List CakeSlot :=
  (restIdx k L.S.numForeground ne a).map (atom L.S)

/-- The pieces at title `t` without the arms. -/
noncomputable def placedNoArms (L : LayV2 k P) (a : Fin 2) (t : Fin k) : List CakeSlot :=
  [L.base t, L.sg a t, atom L.S (.home t 0), atom L.S (.home t 1)] ++
    (if t = L.d then (extraV2 k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst
     else [])

/-- What the cuts and the stock give about a layout's data. -/
structure LayOKV2 {n : ℕ} (L : LayV2 k P) (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation)
    (ne : Bool) : Prop where
  hk : 1 ≤ k
  stock : PreparedStockValid B V P L.S
  adj : LocAdj L.S
  sgT : ∀ a t, (L.sg a t).toSet ⊆ (atom L.S (.sp (tI a))).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (L.sg a t).toSet (L.sg a t').toSet
  sgU : ∀ a, ⋃ t, (L.sg a t).toSet = (atom L.S (.sp (tI a))).toSet
  baseS : ∀ t, (L.base t).toSet ⊆ (atom L.S .baseR).toSet
  baseD : Pairwise fun t t' : Fin k => Disjoint (L.base t).toSet (L.base t').toSet
  baseU : ⋃ t, (L.base t).toSet = (atom L.S .baseR).toSet
  dep : L.depT.map Prod.fst = loV2 L.S B.bank
  ne_eq : ne = false → L.S.C0.toSet = ∅

end LayoutV2Defs

section LayoutV2Facts

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {B : EntranceBank n (Fin k)}
  {V : Fin n → CakeValuation} {ne : Bool}

lemma wI_ne_tI (a : Fin 2) : wI a ≠ tI a := by fin_cases a <;> decide

lemma mem_extraV2 {nf : ℕ} {a : Fin 2} {x : AIdx k nf} :
    x ∈ extraV2 k nf a ↔ ∃ i, x = .sp i ∧ ¬ (i = wI a ∨ i = tI a) := by
  constructor
  · intro hx
    simp only [extraV2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by fin_cases a <;> decide⟩
  · rintro ⟨i, rfl, hi⟩
    simp only [extraV2, List.mem_cons, List.not_mem_nil, or_false, AIdx.sp.injEq]
    fin_cases a <;> fin_cases i <;> simp_all [wI, wO, tI, tO]

lemma nodup_extraV2 (k nf : ℕ) (a : Fin 2) : (extraV2 k nf a).Nodup := by
  fin_cases a <;> simp [extraV2, wO, tO]

lemma mem_armsAt {t : Fin k} {x : AIdx k L.S.numForeground} :
    x ∈ armsAt L t ↔ ∃ s b, x = .arm s b ∧ L.site s b = t := by
  unfold armsAt
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx, ht⟩
    obtain ⟨s, b, rfl⟩ := armIdx_cases hx
    exact ⟨s, b, rfl, of_decide_eq_true ht⟩
  · rintro ⟨s, b, rfl, ht⟩
    exact ⟨mem_armIdx s b, decide_eq_true ht⟩

/-- **A piece is held at `t` exactly when its holder is `t`.** -/
lemma mem_heldAt {a : Fin 2} {t : Fin k} {x : AIdx k L.S.numForeground} :
    x ∈ heldAt L a t ↔ holdV2 L a x = some t := by
  unfold heldAt
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((rfl | rfl) | hx) | hx)
    · rfl
    · rfl
    · obtain ⟨s, b, rfl, ht⟩ := mem_armsAt.mp hx; simp [holdV2, ht]
    · split_ifs at hx with ht
      · obtain ⟨i, rfl, hi⟩ := mem_extraV2.mp hx
        simp [holdV2, hi, ht]
      · simp at hx
  · intro h
    cases x with
    | sp i =>
        simp only [holdV2] at h
        split_ifs at h with hi
        cases h
        refine Or.inr ?_
        rw [ite_eq_left rfl]
        exact mem_extraV2.mpr ⟨i, rfl, hi⟩
    | home t' b =>
        simp only [holdV2, Option.some.injEq] at h
        subst h
        rcases fin2_cases b with rfl | rfl
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
    | arm s b =>
        simp only [holdV2, Option.some.injEq] at h
        exact Or.inl (Or.inr (mem_armsAt.mpr ⟨s, b, rfl, h⟩))
    | baseR => simp [holdV2] at h
    | c0 => simp [holdV2] at h

lemma nodup_armsAt (t : Fin k) : (armsAt L t).Nodup :=
  (nodup_armIdx _ _).filter _

lemma nodup_heldAt (a : Fin 2) (t : Fin k) : (heldAt L a t).Nodup := by
  unfold heldAt
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, nodup_armsAt t, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨s, b, rfl, -⟩ := mem_armsAt.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> intro h <;> cases h
  · split_ifs
    · exact nodup_extraV2 _ _ _
    · simp
  · intro x hx y hy
    split_ifs at hy
    · obtain ⟨i, rfl, -⟩ := mem_extraV2.mp hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | hx
      · intro h; cases h
      · intro h; cases h
      · obtain ⟨s, b, rfl, -⟩ := mem_armsAt.mp hx
        intro h; cases h
    · simp at hy

lemma placedL_eq (L : LayV2 k P) (a : Fin 2) (t : Fin k) :
    placedL L a t = [L.base t, L.sg a t] ++ (heldAt L a t).map (atom L.S) ++
      (if t = L.d then L.depT.map Prod.fst else []) := by
  unfold placedL placedT
  split_ifs <;> simp [List.map_append, List.map_map, Function.comp_def]

lemma disj_lists {L₁ L₂ : List CakeSlot}
    (h : ∀ T₁ ∈ L₁, ∀ T₂ ∈ L₂, Disjoint T₁.toSet T₂.toSet) :
    Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨T₁, hT₁, hz₁⟩ := mem_sls.mp h1
  obtain ⟨T₂, hT₂, hz₂⟩ := mem_sls.mp h2
  exact Set.disjoint_left.mp (h T₁ hT₁ T₂ hT₂) hz₁ hz₂

/-- The kinds of piece of a title. -/
inductive PieceOf (L : LayV2 k P) (a : Fin 2) (t : Fin k) : CakeSlot → Prop
  | base : PieceOf L a t (L.base t)
  | shell : PieceOf L a t (L.sg a t)
  | held (x : AIdx k L.S.numForeground) (hx : holdV2 L a x = some t) : PieceOf L a t (atom L.S x)
  | dep (T : CakeSlot) (ht : t = L.d) (hT : T ∈ L.depT.map Prod.fst) : PieceOf L a t T

lemma pieceOf_of_mem {a : Fin 2} {t : Fin k} {T : CakeSlot} (h : T ∈ placedL L a t) :
    PieceOf L a t T := by
  rw [placedL_eq] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
  rcases h with ((rfl | rfl) | ⟨x, hx, rfl⟩) | h
  · exact .base
  · exact .shell
  · exact .held x (mem_heldAt.mp hx)
  · split_ifs at h with ht
    · exact .dep T ht h
    · simp at h

/-- **Pieces of two titles are disjoint.** -/
lemma pieceOf_disj (h : LayOKV2 L B V ne) {a : Fin 2} {t t' : Fin k} {T T' : CakeSlot}
    (hT : PieceOf L a t T) (hT' : PieceOf L a t' T') (htt : t ≠ t') :
    Disjoint T.toSet T'.toSet := by
  have hS := h.stock
  have hlo : ∀ T ∈ L.depT.map Prod.fst, ∀ x, Disjoint T.toSet (atom L.S x).toSet := by
    intro T hT x
    rw [h.dep] at hT
    exact (loV2_disj hS h.adj B.bank x).mono_left (mem_slotListSet hT)
  have hbase : ∀ t x, x ≠ .baseR → Disjoint (L.base t).toSet (atom L.S x).toSet :=
    fun t x hx => (atom_disj hS (Ne.symm hx)).mono_left (h.baseS t)
  have hsg : ∀ t x, x ≠ .sp (tI a) → Disjoint (L.sg a t).toSet (atom L.S x).toSet :=
    fun t x hx => (atom_disj hS (Ne.symm hx)).mono_left (h.sgT a t)
  have hbs : ∀ t t', Disjoint (L.base t).toSet (L.sg a t').toSet :=
    fun t t' => ((hbase t (.sp (tI a)) (by intro e; cases e)).mono_right (h.sgT a t'))
  have hnb : ∀ x (u : Fin k), holdV2 L a x = some u → x ≠ .baseR := by
    rintro x u hx rfl; simp [holdV2] at hx
  have hns : ∀ x (u : Fin k), holdV2 L a x = some u → x ≠ .sp (tI a) := by
    rintro x u hx rfl; simp [holdV2] at hx
  cases hT with
  | base =>
      cases hT' with
      | base => exact h.baseD htt
      | shell => exact hbs t t'
      | held y hy => exact hbase t y (hnb y t' hy)
      | dep T' _ hT'm => exact (hlo T' hT'm .baseR).symm.mono_left (h.baseS t)
  | shell =>
      cases hT' with
      | base => exact (hbs t' t).symm
      | shell => exact h.sgD a htt
      | held y hy => exact hsg t y (hns y t' hy)
      | dep T' _ hT'm => exact (hlo T' hT'm (.sp (tI a))).symm.mono_left (h.sgT a t)
  | held x hx =>
      cases hT' with
      | base => exact (hbase t' x (hnb x t hx)).symm
      | shell => exact (hsg t' x (hns x t hx)).symm
      | held y hy =>
          refine atom_disj hS fun e => ?_
          subst e
          rw [hx] at hy
          exact htt (Option.some.inj hy)
      | dep T' _ hT'm => exact (hlo T' hT'm x).symm
  | dep T ht hTm =>
      cases hT' with
      | base => exact (hlo T hTm .baseR).mono_right (h.baseS t')
      | shell => exact (hlo T hTm (.sp (tI a))).mono_right (h.sgT a t')
      | held y _ => exact hlo T hTm y
      | dep T' ht' hT'm => exact absurd (ht.trans ht'.symm) htt

/-- **The pieces of one title are pairwise disjoint.** -/
lemma placedL_pw (h : LayOKV2 L B V ne) (a : Fin 2) (t : Fin k) : PW (placedL L a t) := by
  have hS := h.stock
  rw [placedL_eq]
  have hlo : ∀ T ∈ L.depT.map Prod.fst, ∀ x, Disjoint T.toSet (atom L.S x).toSet := by
    intro T hT x
    rw [h.dep] at hT
    exact (loV2_disj hS h.adj B.bank x).mono_left (mem_slotListSet hT)
  have hnb : ∀ x, holdV2 L a x = some t → x ≠ .baseR := by
    rintro x hx rfl; simp [holdV2] at hx
  have hns : ∀ x, holdV2 L a x = some t → x ≠ .sp (tI a) := by
    rintro x hx rfl; simp [holdV2] at hx
  have hbs : Disjoint (L.base t).toSet (L.sg a t).toSet :=
    ((atom_disj hS (show AIdx.baseR ≠ .sp (tI a) by intro e; cases e)).mono_left
      (h.baseS t)).mono_right (h.sgT a t)
  refine pw_append' (pw_append' ?_ (pw_atoms hS (nodup_heldAt a t)) ?_) ?_ ?_
  · exact pw_cons' (by rw [TK.slotListSet_singleton]; exact hbs) (List.pairwise_singleton _ _)
  · refine disj_lists fun T hT T' hT' => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hT'
    have hy' := mem_heldAt.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact (atom_disj hS (Ne.symm (hnb y hy'))).mono_left (h.baseS t)
    · exact (atom_disj hS (Ne.symm (hns y hy'))).mono_left (h.sgT a t)
  · split_ifs
    · rw [h.dep]; exact loV2_pw h.adj _
    · exact List.Pairwise.nil
  · refine disj_lists fun T hT T' hT' => ?_
    split_ifs at hT' with htd
    · rw [List.mem_append] at hT
      rcases hT with hT | hT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · exact (hlo T' hT' .baseR).symm.mono_left (h.baseS t)
        · exact (hlo T' hT' (.sp (tI a))).symm.mono_left (h.sgT a t)
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hT
        exact (hlo T' hT' y).symm
    · simp at hT'

lemma restV2_pw (h : LayOKV2 L B V ne) (a : Fin 2) : PW (restV2 L ne a) := by
  refine pw_atoms h.stock ?_
  unfold restIdx
  split_ifs <;> simp

lemma restV2_atoms {a : Fin 2} {T : CakeSlot} (hT : T ∈ restV2 L ne a) :
    ∃ x, holdV2 L a x = none ∧ x ≠ .baseR ∧ x ≠ .sp (tI a) ∧ T = atom L.S x := by
  unfold restV2 restIdx at hT
  simp only [List.mem_map, List.mem_cons] at hT
  obtain ⟨x, hx, rfl⟩ := hT
  rcases hx with rfl | hx
  · refine ⟨.sp (wI a), (by simp [holdV2]), (by intro e; cases e), ?_, rfl⟩
    intro e; injection e with e; exact wI_ne_tI a e
  · split_ifs at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨.c0, rfl, (by intro e; cases e), (by intro e; cases e), rfl⟩
    · simp at hx

lemma placedL_rest_disj (h : LayOKV2 L B V ne) (a : Fin 2) (t : Fin k) :
    Disjoint (TK.slotListSet (placedL L a t)) (TK.slotListSet (restV2 L ne a)) := by
  have hS := h.stock
  refine disj_lists fun T hT T' hT' => ?_
  obtain ⟨x, hx0, hxb, hxs, rfl⟩ := restV2_atoms hT'
  cases pieceOf_of_mem hT with
  | base => exact (atom_disj hS (Ne.symm hxb)).mono_left (h.baseS t)
  | shell => exact (atom_disj hS (Ne.symm hxs)).mono_left (h.sgT a t)
  | held y hy =>
      refine atom_disj hS fun e => ?_
      subst e; rw [hy] at hx0; cases hx0
  | dep T' _ hT'm =>
      rw [h.dep] at hT'm
      exact (loV2_disj hS h.adj B.bank x).mono_left (mem_slotListSet hT'm)

lemma c0_sub_restV2 (h : LayOKV2 L B V ne) (a : Fin 2) :
    (atom L.S .c0).toSet ⊆ TK.slotListSet (restV2 L ne a) := by
  cases ne with
  | false => show L.S.C0.toSet ⊆ _; rw [h.ne_eq rfl]; exact Set.empty_subset _
  | true =>
      refine mem_slotListSet (List.mem_map_of_mem ?_)
      simp [restIdx]

lemma held_mem_placed {a : Fin 2} {t : Fin k} {x : AIdx k L.S.numForeground}
    (hx : holdV2 L a x = some t) : atom L.S x ∈ placedL L a t := by
  rw [placedL_eq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (mem_heldAt.mpr hx)))

lemma base_mem_placed (a : Fin 2) (t : Fin k) : L.base t ∈ placedL L a t := by
  rw [placedL_eq]; simp

lemma sg_mem_placed (a : Fin 2) (t : Fin k) : L.sg a t ∈ placedL L a t := by
  rw [placedL_eq]; simp

lemma dep_mem_placed (a : Fin 2) {T : CakeSlot} (hT : T ∈ L.depT.map Prod.fst) :
    T ∈ placedL L a L.d := by
  rw [placedL_eq]
  exact List.mem_append_right _ (by rw [ite_eq_left rfl]; exact hT)

/-- **Each layout covers the working slot.** -/
theorem layoutV2_cover (h : LayOKV2 L B V ne) (a : Fin 2) :
    SlotCover B.bank (placedL L a) (restV2 L ne a) := by
  have hS := h.stock
  refine ⟨placedL_pw h a, restV2_pw h a, fun t t' htt => ?_, placedL_rest_disj h a, ?_⟩
  · exact disj_lists fun T hT T' hT' =>
      pieceOf_disj h (pieceOf_of_mem hT) (pieceOf_of_mem hT') htt
  · apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun t => ?_) ?_
      · intro z hz
        obtain ⟨T, hT, hz⟩ := mem_sls.mp hz
        cases pieceOf_of_mem hT with
        | base => exact atom_sub hS .baseR (h.baseS t hz)
        | shell => exact atom_sub hS _ (h.sgT a t hz)
        | held y _ => exact atom_sub hS y hz
        | dep T' _ hT'm =>
            rw [h.dep] at hT'm
            exact loV2_sub hS h.adj B.bank (mem_slotListSet hT'm hz)
      · intro z hz
        obtain ⟨T, hT, hz⟩ := mem_sls.mp hz
        obtain ⟨x, -, -, -, rfl⟩ := restV2_atoms hT
        exact atom_sub hS x hz
    · intro z hz
      rw [← U_loV2_cover hS h.adj] at hz
      have hin : ∀ t, ∀ T ∈ placedL L a t, z ∈ T.toSet →
          z ∈ (⋃ t, TK.slotListSet (placedL L a t)) ∪ TK.slotListSet (restV2 L ne a) :=
        fun t T hT hzT => Or.inl (Set.mem_iUnion.mpr ⟨t, mem_slotListSet hT hzT⟩)
      rcases hz with hz | hz
      · unfold Ulist at hz
        rw [slotListSet_map_atoms] at hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        obtain ⟨x, -, hz⟩ := hz
        cases hx : holdV2 L a x with
        | some t => exact hin t _ (held_mem_placed hx) hz
        | none =>
            cases x with
            | sp i =>
                simp only [holdV2] at hx
                split_ifs at hx with hi
                rcases hi with rfl | rfl
                · exact Or.inr (mem_slotListSet (List.mem_map_of_mem (by simp [restIdx])) hz)
                · rw [← h.sgU a, Set.mem_iUnion] at hz
                  obtain ⟨t, hzt⟩ := hz
                  exact hin t _ (sg_mem_placed a t) hzt
            | home t b => simp [holdV2] at hx
            | arm s b => simp [holdV2] at hx
            | baseR =>
                rw [← h.baseU, Set.mem_iUnion] at hz
                obtain ⟨t, hzt⟩ := hz
                exact hin t _ (base_mem_placed a t) hzt
            | c0 => exact Or.inr (c0_sub_restV2 h a hz)
      · obtain ⟨T, hT, hzT⟩ := mem_sls.mp hz
        rw [← h.dep] at hT
        exact hin L.d T (dep_mem_placed a hT) hzT

end LayoutV2Facts

/-! ## Part 5: The stricter fit of Appendix D

The anchor of Section F.5 funds `D̂_i ≥ b_i` at the multiplier `K_tax = N^{1245}`. So, the class
fit error must be at most `F / (400 k)` divided by `K_tax`: the threshold is
`δ_cap = F N^{-1245} / (400 k)`. Lemma D.1 does not depend on the threshold, and a class that
misses it still yields a heavy private batch with forcing loss at least `δ_cap`. The payment of
Section D.2 works at this threshold because its tail `δ_cap / (40 k) ≥ N^{-1250}` is still far
above the test tolerance `N^{-18000}`. -/

section PayConstantsV

open OracleDenseC2Prelim OracleDensePrelim OracleDenseStockPrelim

variable {k : ℕ}

/-- **The capped threshold** `δ_cap = F N^{-1245} / (400 k)` on the fit error. -/
noncomputable def δcapV (k : ℕ) : ℝ := Fm k * yp k 1245 / (400 * k)

/-- Reference fraction of the tail of a private-price payment. -/
noncomputable def bTV (k : ℕ) : ℝ := δcapV k / (40 * k)

lemma δcapV_pos (hk : 1 ≤ k) : 0 < δcapV k := by
  unfold δcapV
  have := Fm_pos hk
  have := yp_pos hk 1245
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma bTV_pos (hk : 1 ≤ k) : 0 < bTV k := by
  unfold bTV
  have := δcapV_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma δcapV_le_δcap (hk : 1 ≤ k) : δcapV k ≤ δcap k := by
  unfold δcapV δcap
  have hF := Fm_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := yp_le_one hk 1245
  nlinarith

lemma bTV_eq (hk : 1 ≤ k) : bTV k = Fm k * yp k 1245 / (16000 * (k : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold bTV δcapV
  field_simp
  ring

lemma yp_two (k : ℕ) : yp k 2 = 1 / (10 ^ 6 * (k : ℝ) ^ 2) := by
  rw [yp_def]
  unfold N_prec
  rw [inv_pow, mul_pow]
  norm_num

/-- The tail is at least `N^{-1250}`. -/
lemma yp_le_bTV (hk : 1 ≤ k) : yp k 1250 ≤ bTV k := by
  rw [bTV_eq hk, Fm_eq_yp]
  have e : yp k 1250 = yp k 3 * yp k 1245 * yp k 2 := by rw [← yp_add, ← yp_add]
  rw [e, yp_two]
  have h1 := yp_pos hk 3
  have h2 := yp_pos hk 1245
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < yp k 3 * yp k 1245 * (k : ℝ) ^ 2 := by positivity
  nlinarith

lemma bTV_le (hk : 1 ≤ k) : bTV k ≤ 1 / 10 := by
  have h1 : bTV k ≤ bT k := by
    unfold bTV bT
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    exact div_le_div_of_nonneg_right (δcapV_le_δcap hk) (by positivity)
  have h2 : bT k ≤ 1 / 10 := by
    rw [bT_eq hk]
    have := Fm_le hk
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hk1' 2]
  linarith

lemma δt_lt_bTV (hk : 1 ≤ k) : 2 * δt k ≤ bTV k := by
  have h1 := yp_le_bTV hk
  have h2 : 2 * yp k 18000 ≤ yp k 1250 := c_yp_le hk (by norm_num) (by norm_num)
  rw [δt_eq_yp]
  linarith

/-- The witness margin of a payment: `13 (b + δ) + 2 δ ≤ δ_cap / k`. -/
lemma payV_guard (hk : 1 ≤ k) : 13 * (bTV k + δt k) + 2 * δt k ≤ δcapV k / k := by
  have h := δt_lt_bTV hk
  have hb := bTV_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : δcapV k / k = 40 * bTV k := by
    unfold bTV; field_simp
  rw [e]
  linarith

/-- The shortfall of a payment: `2 δ ≤ u_j (b - δ)`. -/
lemma payV_short (hk : 1 ≤ k) {K j : ℕ} (hj : j ≤ H_levels K + 1) :
    2 * δt k ≤ u_cont_tol TK.T_trial K k j * (bTV k - δt k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := inv_N_pos hk
  have hx1 := inv_N_le hk
  set x := (N_prec k)⁻¹ with hxdef
  have hNi : x = 1 / (1000 * k) := by rw [hxdef]; unfold N_prec; rw [one_div]
  have hu : x ^ 35 / (100 * k) ≤ u_cont_tol TK.T_trial K k j := by
    unfold u_cont_tol eps_g_tol tau_0_tol TK.T_trial
    have h1 : (1 : ℝ) ≤ ((H_levels K + 2 - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ H_levels K + 2 - j)
    have h0 : 0 ≤ x ^ 35 / (100 * k) := by positivity
    rw [← hxdef]
    nlinarith
  have hk100 : x ^ 36 ≤ x ^ 35 / (100 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have : x * (100 * k) ≤ 1 := by rw [hNi]; field_simp; norm_num
    have h35 : 0 < x ^ 35 := by positivity
    calc x ^ 36 * (100 * k) = x ^ 35 * (x * (100 * k)) := by ring
      _ ≤ x ^ 35 * 1 := mul_le_mul_of_nonneg_left this h35.le
      _ = x ^ 35 := by ring
  have h36 : x ^ 36 = yp k 36 := by rw [yp_def]
  have hb := yp_le_bTV hk
  have hδb := δt_lt_bTV hk
  have hδ : δt k = yp k 18000 := δt_eq_yp k
  have hb2 : yp k 1250 / 2 ≤ bTV k - δt k := by linarith
  have hu0 : 0 ≤ yp k 36 := (yp_pos hk 36).le
  have hy1 : 0 ≤ yp k 1250 / 2 := by have := yp_pos hk 1250; positivity
  have hprod : yp k 36 * (yp k 1250 / 2) ≤ u_cont_tol TK.T_trial K k j * (bTV k - δt k) :=
    mul_le_mul (by rw [← h36]; linarith) hb2 hy1 (by rw [← h36] at hu0; linarith)
  have e : yp k 36 * (yp k 1250 / 2) = yp k 1286 / 2 := by
    rw [show (1286 : ℕ) = 36 + 1250 from rfl, yp_add]; ring
  have h4 : 4 * yp k 18000 ≤ yp k 1286 := c_yp_le hk (by norm_num) (by norm_num)
  rw [e] at hprod
  linarith

/-- The payment subsidies stay small: `k^2 (δ_cap / k) ≤ F / 400`. -/
lemma δcapV_sq_le (hk : 1 ≤ k) : (k : ℝ) ^ 2 * (δcapV k / k) ≤ Fm k / 400 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := yp_le_one hk 1245
  have hF := Fm_pos hk
  have e : (k : ℝ) ^ 2 * (δcapV k / k) = Fm k * yp k 1245 / 400 := by
    unfold δcapV; field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith

end PayConstantsV

section PrivatePriceV

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- **The stricter fit**: every class fits within `δ_cap = F N^{-1245} / (400 k)`. -/
def FitV2 (sv : Fin k → ℝ) : Prop := ∀ c, (fitC inp sv c).b ≤ δcapV k

omit inp in
lemma fitOK_of_fitV2 {inp : EnclosedLevelInput n K k} {sv : Fin k → ℝ} (hk : 1 ≤ k)
    (h : FitV2 inp sv) : FitOK inp sv :=
  fun c => (h c).trans (δcapV_le_δcap hk)

/-- A heavy private batch of one class, of reciprocal-degree weight above `1/8`, whose supporting
slack is at least the cap (Lemma D.1). -/
def IsPayBatchV (sv : Fin k → ℝ) (E : Finset (Fin k × Fin k)) : Prop :=
  (∃ c, E ⊆ inp.G.heavyPrivateEdges (clsSet inp c) (dLev inp)) ∧
    (1 : ℝ) / 8 < ∑ e ∈ E, inp.G.edgeWeight e ∧
    ∀ e ∈ E, δcapV k ≤ BipOpenGraph.supportSlack (normTable inp sv)
      (optMatch inp (normTable inp sv)) (qStar inp sv) e.1 e.2

open Classical in
/-- The batch that the private-price exit pays. -/
noncomputable def payBatchV (sv : Fin k → ℝ) : Finset (Fin k × Fin k) :=
  if h : ∃ E, IsPayBatchV inp sv E then h.choose else ∅

/-- Subsidies of the payment: the raised table of the batch (Section A.1). -/
noncomputable def pPayV (sv : Fin k → ℝ) : Fin k → ℝ :=
  inp.G.minSubsidy (BipOpenGraph.raisedTable (normTable inp sv) (payBatchV inp sv) (δcapV k))
    (optMatch inp (normTable inp sv))

/-- Reference fraction of the grant of title `l`. -/
noncomputable def fTV (sv : Fin k → ℝ) (l : Fin k) : ℝ :=
  pPayV inp sv l + (1 - bTV k - ∑ l', pPayV inp sv l') / k

/-- Reference fractions of the `k` grants and the tail. -/
noncomputable def payFracV (sv : Fin k → ℝ) (t : Fin (k + 1)) : ℝ :=
  if h : t.val < k then fTV inp sv ⟨t.val, h⟩ else bTV k

/-- Tests of the payment: every row tests the tail, and the audience of each title tests its
grant. -/
noncomputable def payTestsV (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) : List (Test k) :=
  (List.finRange k).map (fun r => ⟨r, pcs (Fin.last k), bTV k⟩) ++
    (List.finRange k).flatMap fun l =>
      (readerReps inp l).toList.map fun r => ⟨r, pcs (Fin.castSucc l), fTV inp sv l⟩

/-- The graph after the payment: the batch is deleted. -/
noncomputable def payGraphV (sv : Fin k → ℝ) : BipOpenGraph (Fin k) (Fin k) := ⟨inp.G.edges \ payBatchV inp sv⟩

/-- **The private-price exit** (Section D.2): the reference buyer cuts the working slot into a
grant per title, shifted by the subsidies of the raised table, and a tail. The audiences test the
pieces, and the batch is deleted. -/
noncomputable def payTreeV (sv : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      inp.W_slot (fun t => payFracV inp sv t * inp.vW)).bind fun pcs =>
    (runTests inp (payTestsV inp pcs sv)).bind fun res =>
      match res with
      | some t => .pure (.discrepancy t.slot t.row inp.r_ref)
      | none =>
          (readGrid inp.reader (fun l => [pcs (Fin.castSucc l)]) (auditPairs inp)).map fun tbl =>
            .continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k)) (payGraphV inp sv)
              (optMatch inp (normTable inp sv))
              (fun a b => inp.A_mod a b + tbl (rep inp a) b)

end PrivatePriceV


section PaySpecV

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Lemma D.1.** If some class does not fit within the cap, the payable batch exists. -/
lemma payBatchV_spec (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} (hfit : ¬ FitV2 inp sv) :
    IsPayBatchV inp sv (payBatchV inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold FitV2 at hfit
  push Not at hfit
  obtain ⟨c, hc⟩ := hfit
  set A := normTable inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStar inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hb : 0 < (fitC inp sv c).b := lt_of_le_of_lt (δcapV_pos hk1).le hc
  obtain ⟨E, hsub, -, hwt, hslack, -, -⟩ := (fitC inp sv c).exists_payable_subset hb
    (A_true := A) (r := fun _ => 0) (c := fun _ => 0) (by intro e _; simp only [add_zero]; rfl)
    hMmem hsupp
  have hex : ∃ E, IsPayBatchV inp sv E :=
    ⟨E, ⟨c, hsub.trans ((fitC inp sv c).payableEdges_subset _ _ _)⟩, hwt,
      fun e he => hc.le.trans (hslack e he)⟩
  unfold payBatchV
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- What the payment subsidies give. -/
lemma payV_facts (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv) :
    inp.G.IsPerfectMatching (optMatch inp (normTable inp sv)) ∧
      inp.G.IsSupportingSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))
        (pPayV inp sv) ∧
      (∀ e ∈ payBatchV inp sv, δcapV k / k ≤ BipOpenGraph.supportSlack (normTable inp sv)
        (optMatch inp (normTable inp sv)) (pPayV inp sv) e.1 e.2) ∧
      ∑ l, pPayV inp sv l ≤ 1 / 10 ^ 7 ∧
      payBatchV inp sv ⊆ inp.G.edges ∧ (payBatchV inp sv).Nonempty ∧
      (∀ e ∈ payBatchV inp sv, dLev inp ≤ inp.G.titleDeg e.2) ∧
      (1 : ℝ) / 8 ≤ ∑ e ∈ payBatchV inp sv, inp.G.edgeWeight e := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  obtain ⟨⟨c, hEsub⟩, hwt, hslack⟩ := payBatchV_spec hinp hfit
  set A := normTable inp sv
  set E := payBatchV inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStar inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hEG : E ⊆ inp.G.edges := fun e he =>
    (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).1
  have hloss : ∀ i l, (i, l) ∈ E → inp.G.HasForcingLossAtLeast hMne A (δcapV k) i l :=
    fun i l hil => BipOpenGraph.hasForcingLossAtLeast_mono (hslack (i, l) hil)
      (inp.G.hasForcingLossAtLeast_supportSlack hMne hMmem hsupp i l)
  have hδ := δcapV_pos hk1
  refine ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem, ?_, ?_, ?_, hEG, ?_, ?_, hwt.le⟩
  · exact BipOpenGraph.isSupportingSubsidy_raisedTable_minSubsidy hMne A hMmem hopt hδ hloss
  · intro e he
    have h := BipOpenGraph.supportSlack_raisedTable_minSubsidy hMne A hMmem hopt hδ hEG hloss
      (i := e.1) (l := e.2) he
    rw [hcard] at h
    exact h
  · have h := BipOpenGraph.sum_raisedTable_minSubsidy_le_sq hMne A
      (BipOpenGraph.mem_perfectMatchings.mpr hinp.matching) hMmem hopt
      (rowShortfall_normTable_le hinp hsv) hδ hloss
    rw [hcard] at h
    refine h.trans ?_
    have h1 := cube_mul_tau_0_le hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
      unfold tau_0_tol; exact (inv_N_pow_pos hk1 _).le
    have hsq : (k : ℝ) ^ 2 * tau_0_tol TK.T_trial k ≤ (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1' (by norm_num)) hτ
    have hcap := δcapV_sq_le hk1
    have hkF := k_mul_Fm_le hk1
    rw [mul_add]
    nlinarith
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  · intro e he
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).2.2.2

lemma fTV_nonneg (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv) (l : Fin k) :
    0 ≤ fTV inp sv l := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨-, hsupp, -, hsum, -⟩ := payV_facts hinp hsv hfit
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb : bTV k ≤ 1 / 10 := bTV_le hk1
  unfold fTV
  have := hsupp.1 l
  have : 0 ≤ (1 - bTV k - ∑ l', pPayV inp sv l') / k := div_nonneg (by linarith) hk0.le
  linarith

lemma sum_payFracV (hk : 1 ≤ k) (sv : Fin k → ℝ) : ∑ t, payFracV inp sv t = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ l : Fin k, payFracV inp sv (Fin.castSucc l) = fTV inp sv l := by
    intro l
    unfold payFracV
    rw [dite_eq_left (by simp)]
    rfl
  have h2 : payFracV inp sv (Fin.last k) = bTV k := by
    unfold payFracV
    rw [dite_eq_right (by simp)]
  simp only [h1, h2, fTV, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma payFracV_castSucc (sv : Fin k → ℝ) (l : Fin k) :
    payFracV inp sv (Fin.castSucc l) = fTV inp sv l := by
  unfold payFracV; rw [dite_eq_left (by simp)]; rfl

lemma payFracV_last (sv : Fin k → ℝ) : payFracV inp sv (Fin.last k) = bTV k := by
  unfold payFracV; rw [dite_eq_right (by simp)]

lemma mem_payTestsV_tail (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) (r : Fin k) :
    (⟨r, pcs (Fin.last k), bTV k⟩ : Test k) ∈ payTestsV inp pcs sv :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

lemma mem_payTestsV_grant (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    (⟨inp.clsRep (inp.cls a), pcs (Fin.castSucc l), fTV inp sv l⟩ : Test k) ∈
      payTestsV inp pcs sv := by
  classical
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
  refine List.mem_map.mpr ⟨inp.clsRep (inp.cls a), ?_, rfl⟩
  rw [Finset.mem_toList]
  exact rep_mem_readerReps inp hal

lemma payTestsV_ok (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ)
    (hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet)
    (hval : ∀ t, (V (refBuyer inp)).val (pcs t).toSet = payFracV inp sv t * inp.vW)
    {t : Test k} (ht : t ∈ payTestsV inp pcs sv) :
    t.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val t.slot.toSet = t.frac * inp.vW := by
  classical
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp h
    exact ⟨hsub _, by rw [hval, payFracV_last]⟩
  · obtain ⟨l, -, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp h'
    exact ⟨hsub _, by rw [hval, payFracV_castSucc]⟩

lemma length_payTestsV (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) :
    (payTestsV inp pcs sv).length = k + ∑ l, (readerReps inp l).card := by
  classical
  unfold payTestsV
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap,
    Finset.length_toList]
  rw [← Fin.sum_univ_def]

/-- **The payment is a continuation.** If the tests pass, the grants and the tail cover the
working slot, every row keeps a positive tail, the batch is guarded and deleted, and the deletion
is a private-price event at level `j`. -/
theorem payV_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv)
    {pcs : Fin (k + 1) → CakeSlot}
    (hpart : IsConsecutiveShellPartition (Nat.succ_le_succ (Nat.zero_le k)) inp.W_slot pcs)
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
  have hpd := hpart.pairwise_disjoint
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
  have hγ0 : 0 ≤ gamma_margin K inp.j := by unfold gamma_margin; positivity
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

/-- **The private-price exit** returns a valid outcome within `7 k + 3 |activeEdges|` queries. -/
theorem payTreeV_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitV2 inp sv) :
    SpecDep V (fun out q => q ≤ 6 * k + 3 * inp.activeEdges.card ∧ out.Sem C_w V inp ∧
      OracleDenseLoop.HeldBound C_w inp out) (payTreeV inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold payTreeV
  refine (cut_spec V inp (k + 1) _ inp.W_slot (fun t => payFracV inp sv t * inp.vW)
    (fun t => mul_nonneg ?_ hvW0.le) ?_).bind fun pcs q₁ ⟨⟨hpart, hU, hval⟩, hq₁⟩ => ?_
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨l, rfl⟩ | rfl
    · rw [payFracV_castSucc]; exact fTV_nonneg hinp hsv hfit l
    · rw [payFracV_last]; exact (bTV_pos hk1).le
  · rw [← Finset.sum_mul, sum_payFracV (inp := inp) hk1 sv, one_mul]
    exact hinp.vW_eq
  have hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) t
  refine (runTests_spec V inp (payTestsV inp pcs sv)).bind fun res q₂ ⟨hq₂, hres⟩ => ?_
  rw [length_payTestsV (inp := inp) pcs sv] at hq₂
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hs, hv⟩ := payTestsV_ok (inp := inp) pcs sv hsub hval hmem
      refine .pure ⟨by omega, discrepancy_sem hinp hs hv hfail, trivial⟩
  | none =>
      have hrd := SpecDep.of_spec (readGrid_spec V inp.reader
        (fun l => [pcs (Fin.castSucc l)]) (auditPairs inp))
      refine hrd.map fun tbl q₃ ⟨htbl, hq₃⟩ => ⟨?_, payV_sem hinp hdense hsv hfit hpart hU hres htbl,
        trivial⟩
      have hlen : ((auditPairs inp).map fun p => ([pcs (Fin.castSucc p.2)] : List CakeSlot).length).sum =
          (auditPairs inp).length := by
        simp
      rw [hlen, length_auditPairs] at hq₃
      omega

end PaySpecV

/-! ## Part 6: Base targets, entrance tests and the transfer of the scores -/

section TargetsV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The number of arms at title `t` under a site map. -/
def nArmOf {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (d : Fin k) (t : Fin k) : ℕ :=
  ((armIdx k nf).filter fun x => armSiteOf site d x = t).length

lemma sum_filter_length {α : Type} (f : α → Fin k) :
    ∀ l : List α, ∑ t, (l.filter fun x => f x = t).length = l.length
  | [] => by simp
  | x :: l => by
      have ih := sum_filter_length f l
      simp only [List.filter_cons, List.length_cons]
      have e : ∀ t, (if decide (f x = t) = true then x :: l.filter (fun x => f x = t)
          else l.filter fun x => f x = t).length =
          (l.filter fun x => f x = t).length + if f x = t then 1 else 0 := by
        intro t; by_cases h : f x = t <;> simp [h]
      simp only [e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_nArmOf {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (d : Fin k) :
    ∑ t, nArmOf site d t = 2 * nf := by
  unfold nArmOf
  rw [sum_filter_length, length_armIdx]

/-- Reference share of the depot's leftover, from the reference buyer's readings. -/
noncomputable def φV (depT : List (CakeSlot × ℝ)) : ℝ := (depT.map Prod.snd).sum

/-- The common share of every title in either layout, in normalized entrance units. -/
noncomputable def cShareV2 (hk : 1 ≤ k) (nf : ℕ) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) :
    ℝ :=
  (1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k + 2 * k * Fm k + 7 * Fm k + 2 * nf * Fm k +
    φV depT - ∑ l, p l) / k

/-- **Base target** of title `t`: its share plus its subsidy, minus its shell grant, its two home
backups, the arms placed at it and, at the depot, the whole special slots and the leftover. -/
noncomputable def βV2 (hk : 1 ≤ k) {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) (t : Fin k) : ℝ :=
  cShareV2 inp hk nf p depT + p t - 2 * Fm k - Fm k / k - (nArmOf site (depot₀ inp) t : ℝ) * Fm k -
    (if t = depot₀ inp then 6 * Fm k + φV depT else 0)

/-- The data of the two layouts. -/
noncomputable def mkLayV2 (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) :
    LayV2 k (stockP inp hk) :=
  ⟨S, sg, base, βV2 inp hk site p depT, depT, site, depot₀ inp, Fm k⟩

/-- Every audience reader of a title tests each piece that either layout places there. -/
noncomputable def layTestsV2 {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) : List (Test k) :=
  (List.finRange k).flatMap fun t => (readerReps inp t).toList.flatMap fun r =>
    (placedT L 0 t ++ placedT L 1 t).map fun x => (⟨r, x.1, x.2⟩ : Test k)

variable {inp}

lemma sum_βV2 (hk : 1 ≤ k) {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) :
    ∑ t, βV2 inp hk site p depT t = 1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  have hs : ∑ t, (nArmOf site (depot₀ inp) t : ℝ) = 2 * nf := by
    rw [← Nat.cast_sum, sum_nArmOf]; push_cast; ring
  simp only [βV2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul, hs]
  unfold cShareV2
  field_simp
  ring

lemma length_armsAt {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (t : Fin k) :
    (armsAt L t).length = nArmOf L.site L.d t := rfl

lemma length_heldAt {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) (t : Fin k) :
    (heldAt L a t).length = 2 + nArmOf L.site L.d t + (if t = L.d then 6 else 0) := by
  unfold heldAt
  rw [List.length_append, List.length_append, length_armsAt]
  split_ifs <;> simp [extraV2]

lemma sum_map_snd_const {α : Type} (f : α → CakeSlot) (c : ℝ) :
    ∀ l : List α, (l.map (Prod.snd ∘ fun x => (f x, c))).sum = l.length * c
  | [] => by simp
  | x :: l => by
      rw [List.map_cons, List.sum_cons, sum_map_snd_const f c l, List.length_cons]
      push_cast; simp only [Function.comp_apply]; ring

lemma placedT_snd_sum {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) (t : Fin k) :
    ((placedT L a t).map Prod.snd).sum =
      L.β t + L.F / k + (heldAt L a t).length * L.F + (if t = L.d then φV L.depT else 0) := by
  unfold placedT φV
  split_ifs
  · simp only [List.map_append, List.sum_append, List.map_map, sum_map_snd_const, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · simp only [List.map_append, List.sum_append, List.map_map, sum_map_snd_const, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- The reference fractions at every title add up to the title's share plus its subsidy. -/
lemma refSumV2 (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk)) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (site : Fin S.numForeground → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) (a : Fin 2) (t : Fin k) :
    ((placedT (mkLayV2 inp hk S sg base site p depT) a t).map Prod.snd).sum =
      cShareV2 inp hk S.numForeground p depT + p t := by
  rw [placedT_snd_sum, length_heldAt]
  simp only [mkLayV2, βV2]
  by_cases ht : t = depot₀ inp
  · simp only [ht, ite_true]; push_cast; ring
  · simp only [ht, ite_false]; push_cast; ring

lemma length_placedT {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) (t : Fin k) :
    (placedT L a t).length =
      4 + nArmOf L.site L.d t + (if t = L.d then 6 + L.depT.length else 0) := by
  unfold placedT
  rw [List.length_append, List.length_append, List.length_map, length_heldAt]
  split_ifs <;> simp <;> ring

lemma mem_layTestsV2 {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {i t : Fin k}
    (hit : (i, t) ∈ inp.G.edges) {a : Fin 2} {x : CakeSlot × ℝ} (hx : x ∈ placedT L a t) :
    (⟨inp.clsRep (inp.cls i), x.1, x.2⟩ : Test k) ∈ layTestsV2 inp L := by
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
  refine List.mem_flatMap.mpr ⟨inp.clsRep (inp.cls i), ?_, ?_⟩
  · rw [Finset.mem_toList]
    exact Finset.mem_image.mpr ⟨i, BipOpenGraph.mem_readers.mpr hit, rfl⟩
  · refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    fin_cases a
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx

lemma mem_layTestsV2_iff {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {τ : Test k}
    (hτ : τ ∈ layTestsV2 inp L) :
    ∃ t, ∃ a : Fin 2, τ.row ∈ readerReps inp t ∧ (τ.slot, τ.frac) ∈ placedT L a t := by
  unfold layTestsV2 at hτ
  simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, List.mem_map,
    List.mem_append] at hτ
  obtain ⟨t, r, hr, x, hx, rfl⟩ := hτ
  rcases hx with hx | hx
  · exact ⟨t, 0, hr, hx⟩
  · exact ⟨t, 1, hr, hx⟩

lemma length_layTestsV2 {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) :
    (layTestsV2 inp L).length =
      ∑ t, (readerReps inp t).card * ((placedT L 0 t).length + (placedT L 1 t).length) := by
  unfold layTestsV2
  simp only [List.length_flatMap, List.length_map, List.length_append, List.map_const',
    List.sum_replicate, Finset.length_toList, smul_eq_mul]
  rw [← Fin.sum_univ_def]

variable {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- **Score transfer.** If the tests pass and a title holds at most `20 k` pieces, the row's
normalized value of the title's pieces is the sum of their reference fractions up to `5 δ_s`. -/
theorem placedV2_transfer (hinp : inp.Valid j₀ V) {P : StockParams (Fin k) (Fin k)}
    {L : LayV2 k P} (hpass : ∀ τ ∈ layTestsV2 inp L, ¬ TestFails V inp τ) (a : Fin 2)
    {row t : Fin k} (hrt : (row, t) ∈ inp.G.edges) (hpw : PW (placedL L a t))
    (hlen : (placedT L a t).length ≤ 20 * k) :
    |inp.mval V row (TK.slotListSet (placedL L a t)) / inp.mval V row inp.W_slot.toSet -
        ((placedT L a t).map Prod.snd).sum| ≤ 5 * δs k := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have h := transfer_set (V (inp.reader row)) (s := inp.mval V row inp.W_slot.toSet)
    (δ := δt k) (placedT L a t) hpw fun x hx =>
      pass_le' hinp hpass (mem_layTestsV2 hrt hx)
  have hlenR : ((placedT L a t).length : ℝ) ≤ 20 * k := by exact_mod_cast hlen
  have hδ := (δt_pos hk1).le
  unfold δs
  calc _ ≤ ((placedT L a t).length : ℝ) * δt k := h
    _ ≤ 20 * k * δt k := mul_le_mul_of_nonneg_right hlenR hδ
    _ = 5 * (4 * k * δt k) := by ring

end TargetsV2

/-! ## Part 7: The state of the layouts of passed tests -/

section BuildV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

variable (inp) in
/-- **The state of the two layouts** (Section F.2). -/
noncomputable def mkStateV2 {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (sv : Fin k → ℝ)
    (vWs : Fin 2 → ℝ) : DensePrelimState n K k where
  layout := fun a =>
    { placed := placedL L a
      shellGrants := L.sg a
      reserve := if neOf L.S then [atom L.S .c0] else []
      child := childInput inp sv (normTable inp sv) (optMatch inp (normTable inp sv)) (subs inp sv)
        (atom L.S (.sp (wI a))) (vWs a) }
  anchorHost := atom L.S (.sp 6)
  bErr := fun _ => 0
  c0 := fun i => L.S.bVal i * sv i

variable (inp) in
/-- The enriched state of the two layouts. -/
noncomputable def mkFullV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) : FullPrelimState n K k where
  st := mkStateV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT) sv vWs
  sv := sv
  M := optMatch inp (normTable inp sv)
  p := subs inp sv
  G_surv := survG inp (normTable inp sv)

variable (inp) in
/-- What the three rounds of consecutive cuts give: the shells in depot-first stock order and the
base remainder in the stock's order. -/
structure CutsOKV2 (V : Fin n → CakeValuation) (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) : Prop where
  sgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a)))
    fun i => sg a (shellTitle (depot₀ inp) i)
  sgV : ∀ a t, (V (refBuyer inp)).val (sg a t).toSet = Fm k / k * inp.vW
  baseRaw : IsConsecutiveShellPartition hk (atom S .baseR) fun p => base ((stockOrder k).symm p)
  baseV : ∀ t, (V (refBuyer inp)).val (base t).toSet = βV2 inp hk site p depT t * inp.vW

/-- A consecutive cut handed out by a bijection is a partition. -/
lemma consec_reindex {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot} (e : Fin k ≃ Fin k)
    (hP : IsConsecutiveShellPartition hk X fun i => F (e i)) :
    (∀ t, (F t).toSet ⊆ X.toSet) ∧
      (Pairwise fun t t' : Fin k => Disjoint (F t).toSet (F t').toSet) ∧
      ⋃ t, (F t).toSet = X.toSet := by
  refine ⟨fun t => ?_, fun t t' htt => ?_, ?_⟩
  · have := hP.subset_shell (e.symm t); simpa using this
  · have := hP.pairwise_disjoint (i := e.symm t) (j := e.symm t') (e.symm.injective.ne htt)
    simpa using this
  · rw [← consec_iUnion hP]
    exact (e.surjective.iUnion_comp fun i => (F i).toSet).symm

lemma neOf_eq_false' {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} :
    neOf S = false ↔ S.kind = .equal := by
  unfold neOf
  cases S.kind <;> simp

lemma layOKV2_mk (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site p depT)
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot) :
    LayOKV2 (mkLayV2 inp hk S sg base site p depT) (c2Bank inp sv) V (neOf S) := by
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
      ne_eq := fun h => (hS.hEqual (neOf_eq_false'.mp h)).2.1 }

/-- **The stock is small against `k`.** At a dense level, `700 m + 700 ≤ k`. -/
lemma mS_small (hinp : inp.Valid j₀ V) : 700 * mS inp + 700 ≤ k := by
  have hj : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hK := k25_of_cutoff hinp.K_cutoff
  have hK7 : 10 ^ 7 ≤ K := le_trans (by norm_num) hK
  have hK2 := hinp.K_lt
  set T := GlobalComplexity.scaleT inp.j with hTdef
  have hT : 128 ^ 5 ≤ T := by
    rw [hTdef]; unfold GlobalComplexity.scaleT
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hm : mS inp ≤ K / T + 1 := by
    have hm1 : mS inp ≤ GlobalComplexity.stockM K inp.j := by
      unfold mS; exact (min_le_right _ _).trans (max_le (by
        unfold GlobalComplexity.stockM
        rw [Nat.le_div_iff_mul_le hTpos]; rw [← hTdef]; omega) le_rfl)
    refine hm1.trans ?_
    unfold GlobalComplexity.stockM
    rw [← hTdef]
    calc (K + T - 1) / T ≤ (K + T) / T := Nat.div_le_div_right (by omega)
      _ = K / T + 1 := Nat.add_div_right K hTpos
  have h2 : K / T ≤ K / 128 ^ 5 := Nat.div_le_div_left hT (by norm_num)
  have h3 : K / 128 ^ 5 * 128 ^ 5 ≤ K := Nat.div_mul_le_self K _
  norm_num at h2 h3 ⊢
  omega

lemma nArmOf_le {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (d t : Fin k) :
    nArmOf site d t ≤ 2 * nf := by
  unfold nArmOf
  exact (List.length_filter_le _ _).trans (le_of_eq (length_armIdx k nf))

variable (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
include hinp hsv

/-- The reference value of an arm is `F vW`. -/
lemma arm_ref {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (s : Fin S.numForeground)
    (b : Fin 2) : (V (refBuyer inp)).val (atom S (.arm s b)).toSet = Fm k * inp.vW := by
  have h := hS.hFgRef s
  rw [stockP_F] at h
  show (V (refBuyer inp)).val (if b = 0 then S.fgLeft s else S.fgRight s).toSet = _
  split_ifs
  · exact ref_val_of_norm hinp hsv h.1
  · exact ref_val_of_norm hinp hsv h.2

/-- The reference value of a stock piece held whole is `F vW`. -/
lemma held_ref {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    {x : AIdx k S.numForeground} (hx : x ≠ .baseR) (hx' : x ≠ .c0) :
    (V (refBuyer inp)).val (atom S x).toSet = Fm k * inp.vW := by
  cases x with
  | sp i => exact sp_ref hinp hsv hk hS i
  | home t b => exact home_ref hinp hsv hk hS t b
  | arm s b => exact arm_ref hinp hsv hk hS s b
  | baseR => exact absurd rfl hx
  | c0 => exact absurd rfl hx'

omit hsv in
lemma placedT_len_le {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hdepT : depT.map Prod.fst = loV2 S inp.W_slot)
    (a : Fin 2) (t : Fin k) :
    (placedT (mkLayV2 inp hk S sg base site p depT) a t).length ≤ 20 * k := by
  have hlen : depT.length = (loV2 S inp.W_slot).length := by rw [← hdepT, List.length_map]
  have h1 := loV2_length hS hadj inp.W_slot
  have h2 := nf_le_m hS
  have h3 := nArmOf_le site (depot₀ inp) t
  have h4 := mS_small hinp
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [length_placedT]
  simp only [mkLayV2]
  rw [hm] at h1 h2
  by_cases ht : t = depot₀ inp
  · subst ht; simp only [ite_true]; omega
  · simp only [ht, ite_false]; omega

end BuildV2

section CoreV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma restV2_eq {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (ne : Bool) (a : Fin 2) :
    restV2 L ne a = atom L.S (.sp (wI a)) :: (if ne then [atom L.S .c0] else []) := by
  cases ne <;> rfl

lemma hold_wO {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) :
    holdV2 L a (.sp (wO a)) = some L.d := by
  fin_cases a <;> simp [holdV2, wO, wI, tI]

lemma hold_sp6 {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) :
    holdV2 L a (.sp 6) = some L.d := by
  fin_cases a <;> simp [holdV2, wI, tI]

lemma hold_tO {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2) :
    holdV2 L a (.sp (tO a)) = some L.d := by
  fin_cases a <;> simp [holdV2, tO, wI, tI]

lemma wI_rev (a : Fin 2) : wI a.rev = wO a := by fin_cases a <;> rfl
lemma tI_rev (a : Fin 2) : tI a.rev = tO a := by fin_cases a <;> rfl

variable (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
include hinp hsv

/-- **The state of the two layouts is a valid hand-off.** -/
theorem mkStateV2_valid (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    (mkStateV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT) sv vWs).Valid j₀ V inp := by
  obtain ⟨hM, -, hsupp, -, -, -⟩ := pruning_facts hinp hsv
  have hL := layOKV2_mk hk hS hadj hc hdepT
  set L := mkLayV2 inp hk S sg base site (subs inp sv) depT
  exact
    { dense_level := hdense
      child_j := fun _ => rfl
      child_frame := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      child_valid := fun a => childInput_valid hinp hdense hsv hsupp hM
        (fun r _ => Wa_pos' hinp hsv hk hS (wI a) r) (hvWs a)
      child_reps := fun _ c => rootRep_isRep hinp.rep_cls c
      cover := fun a => by
        have h := layoutV2_cover hL a
        rw [restV2_eq] at h
        exact h
      slots_disjoint := atom_disj hS (by
        intro h; injection h with h1; exact absurd h1 (by decide))
      other_whole := fun a => ⟨depot₀ inp, by
        show atom S (.sp (wI a)) ∈ placedL L a.rev (depot₀ inp)
        have h := held_mem_placed (L := L) (hold_wO L a.rev)
        rwa [← wI_rev, Fin.rev_rev] at h⟩
      shell_placed := fun a b => sg_mem_placed (L := L) a b
      anchor_whole := fun a => ⟨depot₀ inp, held_mem_placed (L := L) (hold_sp6 L a)⟩
      bErr_nonneg := fun _ => le_rfl
      reserve_le_c0 := fun a i => reserve_val hinp hsv hk hS i }

/-- **Score transfer from the passed tests.** -/
theorem layoutV2_score_transfer {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot)
    (hpass : ∀ τ ∈ layTestsV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT),
      ¬ TestFails V inp τ) (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |inp.score V (placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) a) row b /
        inp.mval V row inp.W_slot.toSet -
      (normTable inp sv row b + subs inp sv b +
        cShareV2 inp hk S.numForeground (subs inp sv) depT)| ≤ 5 * δs k := by
  have hL := layOKV2_mk hk hS hadj hc hdepT
  have hpw := placedL_pw hL a b
  have ht := placedV2_transfer hinp hpass a hrb hpw
    (placedT_len_le hinp hk hS hadj hdepT a b)
  rw [refSumV2] at ht
  unfold EnclosedLevelInput.score normTable
  rw [hsv, add_div]
  have e : inp.A_mod row b / inp.mval V row inp.W_slot.toSet +
      inp.mval V row (TK.slotListSet (placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) a b)) /
        inp.mval V row inp.W_slot.toSet -
      (inp.A_mod row b / inp.mval V row inp.W_slot.toSet + subs inp sv b +
        cShareV2 inp hk S.numForeground (subs inp sv) depT) =
      inp.mval V row (TK.slotListSet (placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) a b)) /
        inp.mval V row inp.W_slot.toSet -
      (cShareV2 inp hk S.numForeground (subs inp sv) depT + subs inp sv b) := by ring
  rw [e]
  exact ht

/-- **The core facts of the layouts of passed tests.** -/
theorem mkFullV2_core (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot)
    (hpass : ∀ τ ∈ layTestsV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT),
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    C2Core j₀ V inp (mkFullV2 inp hk sv S sg base site depT vWs)
      (cShareV2 inp hk S.numForeground (subs inp sv) depT) := by
  obtain ⟨hM, -, hsupp, -, hsM, hslack⟩ := pruning_facts hinp hsv
  exact
    { base_valid := mkStateV2_valid hinp hsv hk hdense hS hadj hc hdepT hvWs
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
        layoutV2_score_transfer hinp hsv hk hS hadj hc hdepT hpass a hrb }

/-- Every test reads a sub-slot of the working slot against its exact reference fraction. -/
theorem layTestsV2_ref {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site (subs inp sv) depT)
    (hdepT : depT = (loV2 S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW))
    {τ : Test k} (hτ : τ ∈ layTestsV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT)) :
    τ.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val τ.slot.toSet = τ.frac * inp.vW := by
  have hdepT' : depT.map Prod.fst = loV2 S inp.W_slot := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hL := layOKV2_mk hk hS hadj hc hdepT'
  obtain ⟨t, a, -, hx⟩ := mem_layTestsV2_iff hτ
  have hmem : τ.slot ∈ placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) a t :=
    List.mem_map.mpr ⟨_, hx, rfl⟩
  refine ⟨((layoutV2_cover hL a).grant_subset t).trans' (mem_slotListSet hmem), ?_⟩
  have hv := hinp.vW_pos
  unfold placedT at hx
  simp only [mkLayV2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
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

end CoreV2

/-! ## Part 8: The query tree -/

section TreeV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

/-- **A rule choosing the sites of the foreground arms** from the readings of the stage: the
working slot, the arm readings of every row and the calibration. -/
abbrev SiteRule (n K k : ℕ) : Type :=
  ∀ (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk)),
    (Fin k → ℝ) → (Fin k → Fin S.numForeground → ℝ × ℝ) →
    ((Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) → Fin S.numForeground → Fin 2 → Fin k

/-- The rule that parks every arm at the depot. -/
noncomputable def depotSites {n K k : ℕ} : SiteRule n K k :=
  fun inp _ _ _ _ _ _ _ => depot₀ inp

/-- What the stage hands to the loop and the audit: the state, its audit extension and its
placement metadata, the stock parameters, the two layouts (stock, cuts, sites and leftover), the
enriched state, the two layout records, the arm readings of every row and the calibration. -/
structure PrelimV2Ready (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : OracleDenseAuditG3.DenseAuditExtData n K k
  «meta» : DensePlacementMeta n K k
  P : StockParams (Fin k) (Fin k)
  lay : LayV2 k P
  full : FullPrelimState n K k
  lays : Fin 2 → LayRec k
  fgRead : Fin k → Fin lay.S.numForeground → ℝ × ℝ
  zHost : Fin k → ℝ
  cal : Option (CalibrationPrefixResult (Fin k))

/-- Result of the stage. -/
inductive V2Outcome (n K k : ℕ)
  | ready (r : PrelimV2Ready n K k)
  | done (out : EnclosedLevelOutcome k)

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- **The audit extension**: that of Section C.2 with the anchor's multiplier
`K_tax = N^{1245}`. -/
noncomputable def mkExtV2 (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k)
    (kind : OracleDenseAuditG3.StockKind) (faces : List (CakeSlot × CakeSlot))
    (calib : Option CakeSlot) (d : Fin k) : OracleDenseAuditG3.DenseAuditExtData n K k :=
  { mkExtC2 inp fs R kind faces calib d with K_tax := OracleDenseF1Transfer.KtaxF k }

open Classical in
/-- After the tests pass: the pruning exit, or the layout readings and the hand-off. -/
noncomputable def afterTestsV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) : RWTree n (V2Outcome n K k) :=
  if PruneExitC2 inp (mkFullV2 inp hk sv S sg base site depT vWs) then
    .pure (.done (.earlyDivision ((mkFullV2 inp hk sv S sg base site depT vWs).entryAccount 0
      (mkFullV2 inp hk sv S sg base site depT vWs).G_surv) .graph))
  else
    (layoutTree inp sv (optMatch inp (normTable inp sv)) (atom S (.sp (wI 0)))
        (placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) 0)).bind fun R0 =>
    (layoutTree inp sv (optMatch inp (normTable inp sv)) (atom S (.sp (wI 1)))
        (placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) 1)).map fun R1 =>
    .ready
      { st := mkStockState inp (mkFullV2 inp hk sv S sg base site depT vWs) ![R0, R1]
        ext := mkExtV2 inp (mkFullV2 inp hk sv S sg base site depT vWs) ![R0, R1]
          (g3Kind S.kind) (armPairs S) (zc.2.map (·.Z)) (depot₀ inp)
        «meta» := mkMeta inp
        P := stockP inp hk
        lay := mkLayV2 inp hk S sg base site (subs inp sv) depT
        full := mkFullV2 inp hk sv S sg base site depT vWs
        lays := ![R0, R1]
        fgRead := fg
        zHost := zc.1
        cal := zc.2 }

/-- The shell grants of both layouts, indexed by title, from the two consecutive cuts in
depot-first stock order. -/
noncomputable def ordSgV2 (sg0 sg1 : Fin k → CakeSlot) : Fin 2 → Fin k → CakeSlot :=
  fun a t => (![sg0, sg1] a) (shellPos (depot₀ inp) t)

/-- **The layouts** (Section F.2), with the arms at their sites. The reference buyer cuts the two
payment shells into `k` equal consecutive grants in depot-first stock order, reads the leftover,
and cuts the base remainder into base grants in the stock's order, each title's target lowered by
the arms placed at it. Every audience tests every piece placed at its title. A failed test is a
discrepancy on the intact slot. -/
noncomputable def layoutStageV2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) : RWTree n (V2Outcome n K k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S (.sp 4))
      (fun _ => Fm k / k * inp.vW)).bind fun sg0 =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S (.sp 5))
      (fun _ => Fm k / k * inp.vW)).bind fun sg1 =>
  (readTagged (refBuyer inp) inp.vW (loV2 S inp.W_slot)).bind fun depT =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S .baseR)
      (fun p => βV2 inp hk site (subs inp sv) depT ((stockOrder k).symm p) * inp.vW)).bind
    fun baseC =>
  (runTests inp (layTestsV2 inp (mkLayV2 inp hk S (ordSgV2 inp sg0 sg1)
      (fun t => baseC (stockOrder k t)) site (subs inp sv) depT))).bind fun res =>
  match res with
  | some τ => .pure (.done (.discrepancy τ.slot τ.row inp.r_ref))
  | none =>
      (readVW2 inp (atom S (.sp 0)) (atom S (.sp 1))).bind fun vWs =>
        afterTestsV2 inp hk sv S fg zc site (ordSgV2 inp sg0 sg1)
          (fun t => baseC (stockOrder k t)) depT vWs

open Classical in
/-- **After the stock**: a reserve reading above the threshold is a discrepancy with the cutoff
attainer. Otherwise every class reads the arms, the fine stock is calibrated, the rule chooses
the sites of the arms, and the layouts are cut. -/
noncomputable def reserveStageV2 (rule : SiteRule n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) : RWTree n (V2Outcome n K k) :=
  if hx : ∃ i, τR k < S.bVal i then
    .pure (.done (.discrepancy S.C0 (Classical.choose hx) (attainer hk S)))
  else
    (readArms inp S).bind fun fgC =>
    (calTree inp sv S).bind fun zc =>
    layoutStageV2 inp hk sv S (fun i s => fgC (inp.cls i) s) zc
      (rule inp hk S sv (fun i s => fgC (inp.cls i) s) zc)

/-- **Section C.2.** Prepare the stock on the working slot. -/
noncomputable def stockStageV2 (rule : SiteRule n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    RWTree n (V2Outcome n K k) :=
  (TK.prepareStockMemo (c2Bank inp sv) (stockP inp hk)).bind fun out =>
    match out with
    | .inl Wd => .pure (.done (.discrepancy Wd.slot Wd.discrepantBuyer inp.r_ref))
    | .inr S => reserveStageV2 inp rule hk sv S

open Classical in
/-- **The preliminary stage of a dense level-`j` call, version 2**, with a site rule. Every row
reads the working slot. If a class misses the stricter cap `δ_cap = F N^{-1245} / (400 k)`, the
call pays a heavy private batch at once (Section D.2). Otherwise it prepares the stock, checks
the reserve, calibrates fine stock, places the arms at their sites, cuts and tests the two
layouts in the stock's order, checks the forcing-loss pruning, and converts the call's table into
the children's tables through debit intervals (Section D.1). -/
noncomputable def runDensePrelimV2With (rule : SiteRule n K k) : RWTree n (V2Outcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitV2 inp sv then stockStageV2 inp rule hk sv else (payTreeV inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end TreeV2

/-! ## Part 9: What the stage guarantees -/

section ValidV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ}

/-- **Postcondition of a ready hand-off.** Beyond the guarantees of the stage of Section C.2: the
stock's local slots were cut consecutively, the shells are cut in depot-first stock order and the
bases in the stock's order, the arms sit at their sites, the leftover has `O(m)` slots, the fit
meets the stricter cap, and the compression error fits the anchor at `K_tax = N^{1245}`. -/
structure PrelimV2Ready.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) : Prop where
  st_valid : r.st.Valid j₀ V inp
  ext_valid : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp r.st r.ext
  meta_valid : r.«meta».Valid inp
  P_m : r.P.m = GlobalComplexity.stockM K inp.j
  P_m_le : 1 ≤ r.P.m ∧ r.P.m ≤ k
  P_frame : r.P.G = inp.G ∧ r.P.r_ref = inp.r_ref ∧ r.P.d_dep = depot₀ inp
  P_prec : r.P.q = qS k ∧ r.P.η = ηS k ∧ r.P.δ_raw = δS k
  /-- The stock's order of titles is `stockOrder k`. -/
  P_k : r.P.k = k
  pos_eq : ∀ t, ((stockPos r.P t : Fin r.P.k) : ℕ) = (stockOrder k t : ℕ)
  sv_eq : ∀ i, r.full.sv i = inp.mval V i inp.W_slot.toSet
  /-- **The prepared stock is valid** on the working slot, and its local slots are consecutive. -/
  stock_valid : PreparedStockValid (c2Bank inp r.full.sv) V r.P r.lay.S
  loc_adj : LocAdj r.lay.S
  /-- The layouts. -/
  lay_ok : LayOKV2 r.lay (c2Bank inp r.full.sv) V (neOf r.lay.S)
  lay_d : r.lay.d = depot₀ inp
  lay_F : r.lay.F = Fm k
  placed_eq : ∀ a t, (r.st.layout a).placed t = placedL r.lay a t
  W_slot : ∀ a, (r.st.layout a).child.W_slot = atom r.lay.S (.sp (wI a))
  /-- The shell grants of `T_a` are its consecutive cut in depot-first stock order. -/
  shells : ∀ a, (r.st.layout a).shellGrants = r.lay.sg a ∧
    ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI a)))
      fun i => r.lay.sg a (shellTitle (depot₀ inp) i)
  shell_val : ∀ a t, (V (refBuyer inp)).val (r.lay.sg a t).toSet = Fm k / k * inp.vW
  /-- The base grants are the consecutive cut of the base remainder in the stock's order. -/
  base_raw : ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk (atom r.lay.S .baseR)
    fun p => r.lay.base ((stockOrder k).symm p)
  anchor : r.st.anchorHost = atom r.lay.S (.sp 6)
  reserve_eq : ∀ a, (r.st.layout a).reserve =
    if r.lay.S.kind = .equal then [] else [r.lay.S.C0]
  reserve_small : ∀ i, r.lay.S.bVal i ≤ τR k
  c0_eq : ∀ i, r.st.c0 i = r.lay.S.bVal i * inp.mval V i inp.W_slot.toSet
  fgRead_eq : ∀ i s, r.fgRead i s =
    (inp.mval V i (r.lay.S.fgLeft s).toSet, inp.mval V i (r.lay.S.fgRight s).toSet)
  cal_fine : r.lay.S.kind = .fine →
    CalOK (c2Bank inp r.full.sv) V (calPart inp r.lay.S) r.lay.S.specialSlots.calHostZ
      r.lay.S.bVal (r.zHost, r.cal)
  cal_none : r.lay.S.kind ≠ .fine → r.cal = none
  ext_stock : r.ext.stockKind = g3Kind r.lay.S.kind ∧ r.ext.faces = armPairs r.lay.S ∧
    r.ext.calibPrefix = r.cal.map (·.Z) ∧ (∀ a, r.ext.anchorTitle a = depot₀ inp) ∧
    r.ext.K_tax = OracleDenseF1Transfer.KtaxF k
  full_core : ∃ c, C2Core j₀ V inp r.full c
  /-- **The stricter fit of Appendix D.** -/
  fit : FitV2 inp r.full.sv
  /-- **The compression error fits the anchor at `K_tax = N^{1245}`.** -/
  bErr_strict : ∀ i, OracleDenseF1Transfer.KtaxF k * r.st.bErr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  cap_eq : ∀ a i, r.ext.commonCap a i = inp.G.openRowMax (inp.score V (r.st.layout a).placed) i
  matched_free : ∀ a i, r.ext.debits a i (r.full.M i) = []
  entry_matching : ∀ a, r.ext.entryMatching a = r.full.M
  /-- **The leftover has `O(m)` slots.** -/
  depT_len : r.lay.depT.length ≤ 604 * r.P.m + 24
  surv : r.full.G_surv.IsElementary ∨
    levelWorkBudget C_w_c2 K inp.j <
      (OracleDenseLoop.accountReadCost (r.full.entryAccount 0 r.full.G_surv) : ℝ)

def V2Outcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : V2Outcome n K k → Prop
  | .ready r => r.Valid j₀ V inp
  | .done out => out.Sem C_w V inp ∧ OracleDenseLoop.HeldBound C_w inp out

/-- The outcome seen by the interface of `OracleDenseTypes`. -/
def V2Outcome.toPrelim : V2Outcome n K k → PrelimOutcome n K k
  | .ready r => .ready r.st
  | .done out => .done out

theorem V2Outcome.Valid.toPrelim {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {out : V2Outcome n K k} (h : out.Valid C_w j₀ V inp) :
    out.toPrelim.Valid C_w j₀ V inp ∧ OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim := by
  cases out with
  | ready r => exact ⟨h.st_valid, trivial⟩
  | done out => exact h

end ValidV2

section ExtKtax

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Raising the anchor's multiplier keeps the extension valid once the compression error fits. -/
lemma extValid_ktax {st : DensePrelimState n K k} {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    (h : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp st ext) {Kt : ℝ} (hK : 1 ≤ Kt)
    (hb : ∀ i, Kt * st.bErr i ≤ F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet) :
    OracleDenseAuditG3.DenseAuditExtValid j₀ V inp st { ext with K_tax := Kt } :=
  { h with K_tax_ge_one := hK, bErr_le := hb }

lemma ypow_eq_yp (k m : ℕ) : OracleDenseAuditF5.ypow k m = yp k m := by
  rw [← OracleDenseAuditF5.ypow_def, yp_def]

lemma KtaxF_ge_one (hk : 1 ≤ k) : 1 ≤ OracleDenseF1Transfer.KtaxF k := by
  unfold OracleDenseF1Transfer.KtaxF
  rw [ypow_eq_yp]
  exact one_le_inv₀ (yp_pos hk _) |>.mpr (yp_le_one hk _)

lemma AF5_Fm_eq (k : ℕ) : OracleDenseAuditF5.Fm k = Fm k := by
  unfold OracleDenseAuditF5.Fm; rw [ypow_eq_yp, Fm_eq_yp]

lemma F_slot_eq (k : ℕ) : F_slot k = Fm k := rfl

/-- **The compression error at the stricter cap.** If the class fit error is at most
`δ_cap = F N^{-1245} / (400 k)` and the matched-entry error at most `10 δ_s` of the slot, then
`K_tax b_i ≤ F σ_i(W) / (200 k)` at `K_tax = N^{1245}`. -/
lemma ktax_bErr_le (hk : 1 ≤ k) {s b fit mE : ℝ} (hs : 0 < s) (hfit : fit ≤ δcapV k)
    (hmE : mE ≤ 10 * δs k * s) (hb : b = fit * s + mE) :
    OracleDenseF1Transfer.KtaxF k * b ≤ Fm k * s / (200 * k) := by
  unfold OracleDenseF1Transfer.KtaxF
  rw [ypow_eq_yp]
  have hy := yp_pos hk 1245
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (yp k 1245)⁻¹ * δcapV k = Fm k / (400 * k) := by
    unfold δcapV; field_simp
  have e2 : (yp k 1245)⁻¹ * (10 * δs k) = 40 * k * yp k 16755 := by
    unfold δs
    rw [δt_eq_yp, show (18000 : ℕ) = 1245 + 16755 from rfl, yp_add]
    field_simp
    ring
  have hsmall : 40 * k * yp k 16755 ≤ Fm k / (400 * k) := by
    rw [Fm_eq_yp, le_div_iff₀ (by positivity)]
    have e3 : yp k 16755 = yp k 2 * yp k 16753 := by rw [← yp_add]
    rw [e3, yp_two]
    have h1 : 16000 * yp k 16753 ≤ 10 ^ 6 * yp k 3 := by
      have := c_yp_le hk (a := 3) (b := 16753) (by norm_num) (c := 1000) (by norm_num)
      have := yp_pos hk 3
      nlinarith
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    field_simp
    nlinarith [yp_pos hk 16753]
  have hKt : 0 ≤ (yp k 1245)⁻¹ := (inv_pos.mpr hy).le
  rw [hb]
  have h1 : (yp k 1245)⁻¹ * (fit * s) ≤ Fm k / (400 * k) * s := by
    have := mul_le_mul_of_nonneg_left hfit hKt
    rw [e1] at this
    have h2 : (yp k 1245)⁻¹ * (fit * s) = ((yp k 1245)⁻¹ * fit) * s := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right this hs.le
  have h2 : (yp k 1245)⁻¹ * mE ≤ Fm k / (400 * k) * s := by
    have := mul_le_mul_of_nonneg_left hmE hKt
    have h3 : (yp k 1245)⁻¹ * (10 * δs k * s) = ((yp k 1245)⁻¹ * (10 * δs k)) * s := by ring
    rw [h3, e2] at this
    exact this.trans (mul_le_mul_of_nonneg_right hsmall hs.le)
  have e4 : Fm k * s / (200 * k) = Fm k / (400 * k) * s + Fm k / (400 * k) * s := by
    field_simp; ring
  rw [mul_add, e4]
  linarith

end ExtKtax

/-! ## Part 10: The specification -/

section AfterTestsV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The pieces of the layouts cost few readings: `4` per title and reader class, the arms at
their titles, and the depot's further pieces. -/
lemma sum_reps_placed_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (loV2 S inp.W_slot).length) (a : Fin 2) :
    ∑ t, (readerReps inp t).card * (placedT (mkLayV2 inp hk S sg base site p depT) a t).length ≤
      7 * k + 5 * inp.activeEdges.card + 2 * (k * mS inp) := by
  have hk2 := hinp.two_le_k
  have h1 := sum_readerReps_le (inp := inp)
  have h3 := k_mul_card_depot₀ (inp := inp) hk
  have hlo := loV2_length hS hadj inp.W_slot
  have hsm := mS_small hinp
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [hm] at hlo
  have hnf := (nf_le_m hS).trans (le_of_eq hm)
  have hrk : ∀ t, (readerReps inp t).card ≤ k := fun t => by
    have := Finset.card_le_univ (readerReps inp t); simpa using this
  have e : ∀ t, (placedT (mkLayV2 inp hk S sg base site p depT) a t).length =
      4 + nArmOf site (depot₀ inp) t + (if t = depot₀ inp then 6 + depT.length else 0) := by
    intro t; rw [length_placedT]; rfl
  simp only [e, mul_add, Finset.sum_add_distrib]
  have hA : ∑ t, (readerReps inp t).card * nArmOf site (depot₀ inp) t ≤ k * (2 * S.numForeground) := by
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
  have h4 : ∑ t, (readerReps inp t).card * 4 = 4 * ∑ t, (readerReps inp t).card := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have hkm : k * (2 * S.numForeground) ≤ 2 * (k * mS inp) := by
    have := Nat.mul_le_mul_left k hnf; nlinarith
  omega

lemma layTestsV2_length_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (loV2 S inp.W_slot).length) :
    (layTestsV2 inp (mkLayV2 inp hk S sg base site p depT)).length ≤
      14 * k + 10 * inp.activeEdges.card + 4 * (k * mS inp) := by
  rw [length_layTestsV2]
  have h0 := sum_reps_placed_le hinp hk hS hadj (sg := sg) (base := base) (site := site) (p := p) hlen 0
  have h1 := sum_reps_placed_le hinp hk hS hadj (sg := sg) (base := base) (site := site) (p := p) hlen 1
  simp only [mul_add, Finset.sum_add_distrib]
  omega

lemma layoutBudget_le_V2 (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S) (hadj : LocAdj S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {site : Fin S.numForeground → Fin 2 → Fin k} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (loV2 S inp.W_slot).length)
    (M : Fin k ≃ Fin k) (a : Fin 2) :
    layoutBudget inp sv M (placedL (mkLayV2 inp hk S sg base site p depT) a) ≤
      15 * k + 10 * inp.activeEdges.card + 2 * (k * dLev inp) + 2 * (k * mS inp) := by
  unfold layoutBudget
  rw [sum_auditPairs inp (fun l => (placedL (mkLayV2 inp hk S sg base site p depT) a l).length)]
  have e : ∀ l, (placedL (mkLayV2 inp hk S sg base site p depT) a l).length =
      (placedT (mkLayV2 inp hk S sg base site p depT) a l).length := by
    intro l; unfold placedL; rw [List.length_map]
  simp only [e]
  have h0 := sum_reps_placed_le hinp hk hS hadj (sg := sg) (base := base) (site := site) (p := p) hlen a
  have h3 := exactList_length_le inp sv M
  omega

end AfterTestsV2

section AfterTestsSpecV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- **After the tests pass.** The pruning exit, or the two layouts handed to the loop. -/
theorem afterTestsV2_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : S.kind = .fine →
      CalOK (c2Bank inp sv) V (calPart inp S) S.specialSlots.calHostZ S.bVal zc)
    (hzc' : S.kind ≠ .fine → zc.2 = none)
    {site : Fin S.numForeground → Fin 2 → Fin k}
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOKV2 inp V hk S sg base site (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = loV2 S inp.W_slot)
    (hpass : ∀ τ ∈ layTestsV2 inp (mkLayV2 inp hk S sg base site (subs inp sv) depT),
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    SpecDep V (fun out q => q ≤ 2 * (15 * k + 10 * inp.activeEdges.card + 2 * (k * dLev inp) +
        2 * (k * mS inp)) ∧ V2Outcome.Valid C_w j₀ V inp out)
      (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  have hk1 := hk
  have hcore := mkFullV2_core hinp hsv hk hdense hS hadj hno hc hdepT hpass hvWs
  have hlen : depT.length = (loV2 S inp.W_slot).length := by rw [← hdepT, List.length_map]
  have hL := layOKV2_mk hk hS hadj hc hdepT
  set L := mkLayV2 inp hk S sg base site (subs inp sv) depT with hLdef
  set fs := mkFullV2 inp hk sv S sg base site depT vWs with hfs
  unfold afterTestsV2
  split_ifs with hp
  · refine .pure ⟨Nat.zero_le _, ⟨⟨c2_entry_surv_valid hinp hcore 0, fun row => ?_, hp.1⟩, ?_, ?_⟩⟩
    · rw [c2_entry_effVal hcore]
      have h1 := c2_W_pos hinp hcore 0 row
      have h2 : 0 ≤ inp.mval V row (TK.slotListSet (fs.st.layout 0).reserve) :=
        (V (inp.reader row)).val_nonneg _
      linarith
    · exact hp.2.trans (levelWorkBudget_mono' hCw K inp.j)
    · have hE : (fs.entryAccount 0 fs.G_surv).E.length ≤ 2 := by
        simp only [FullPrelimState.entryAccount, List.length_map, List.length_cons]
        show (if neOf S then [atom S .c0] else []).length + 1 ≤ 2
        split_ifs <;> simp
      calc (fs.entryAccount 0 fs.G_surv).E.length + 1 ≤ 3 := by omega
        _ ≤ 1000 * (k + 2) := by omega
        _ ≤ (1000 * (k + 2)) ^ 10 := Nat.le_self_pow (by norm_num) _
  · have hW := c2_W_pos hinp hcore
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 0))).bind
      fun R0 q₁ ⟨hR0, hq₁⟩ => ?_
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 1))).map
      fun R1 q₂ ⟨hR1, hq₂⟩ => ⟨?_, ?_⟩
    · have h0 := layoutBudget_le_V2 (sv := fs.sv) hinp hk hS hadj (sg := sg) (base := base)
        (site := site) (p := subs inp sv) hlen fs.M 0
      have h1 := layoutBudget_le_V2 (sv := fs.sv) hinp hk hS hadj (sg := sg) (base := base)
        (site := site) (p := subs inp sv) hlen fs.M 1
      omega
    · have hR : LaysValid V inp fs ![R0, R1] := by
        intro a
        fin_cases a
        · exact hR0
        · exact hR1
      have hx : C2Extras V inp fs (depot₀ inp) :=
        { child_reader := fun a i => child_reader (inp := inp) _ _ i
          shell := fun a i l hil => by
            have hmem : (L.sg a l, L.F / k) ∈ placedT L a l := by
              unfold placedT; simp
            have h := abs_le.mp (pass_le' hinp hpass (mem_layTestsV2 hil hmem))
            have hs := hinp.mval_pos i
            show inp.mval V i (L.sg a l).toSet ≤ (Fm k / k + δt k) * sv i
            rw [hsv]
            have : inp.mval V i (L.sg a l).toSet / inp.mval V i inp.W_slot.toSet ≤
                Fm k / k + δt k := by
              have hF : L.F = Fm k := rfl
              rw [hF] at h; linarith [h.2]
            rwa [div_le_iff₀ hs] at this
          anchor := fun a => held_mem_placed (L := L) (hold_sp6 L a) }
      have hfaces : ∀ p ∈ armPairs S, p.1.toSet ⊆ inp.W_slot.toSet ∧
          p.2.toSet ⊆ inp.W_slot.toSet := by
        intro p hp
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
        exact hS.hFgSub s
      have hcal : ∀ Z ∈ zc.2.map (·.Z), Z.toSet ⊆ inp.W_slot.toSet := by
        intro Z hZ
        obtain ⟨res, hres, rfl⟩ := Option.mem_map.mp hZ
        by_cases hfine : S.kind = .fine
        · exact ((hzc hfine).2.2 res hres).1.trans (atom_sub hS (.sp 7))
        · rw [hzc' hfine] at hres; exact nomatch hres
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
          meta_valid := mkMeta_valid hinp hdense
          P_m := (stockP_m hk).trans (mS_eq hinp)
          P_m_le := ⟨(stockP inp hk).hm1, (stockP inp hk).hmk⟩
          P_frame := ⟨rfl, rfl, rfl⟩
          P_prec := ⟨rfl, rfl, rfl⟩
          P_k := rfl
          pos_eq := fun _ => rfl
          sv_eq := hsv
          stock_valid := hS
          loc_adj := hadj
          lay_ok := hL
          lay_d := rfl
          lay_F := rfl
          placed_eq := fun a t => rfl
          W_slot := fun a => rfl
          shells := fun a => ⟨rfl, fun _ => hc.sgRaw a⟩
          shell_val := hc.sgV
          base_raw := fun _ => hc.baseRaw
          anchor := rfl
          reserve_eq := fun a => by
            show (if neOf S then [atom S .c0] else []) = if S.kind = .equal then [] else [S.C0]
            unfold neOf
            cases S.kind <;> rfl
          reserve_small := hno
          c0_eq := fun i => by
            show S.bVal i * sv i = S.bVal i * _
            rw [hsv]
          fgRead_eq := hfg
          cal_fine := hzc
          cal_none := hzc'
          ext_stock := ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
          full_core := ⟨_, hcore⟩
          fit := hfit
          bErr_strict := fun i => by rw [AF5_Fm_eq]; exact hbs i
          cap_eq := fun a i => by
            show LayRec.cap inp (![R0, R1] a) i = _
            unfold LayRec.cap
            exact openRowMax_congr fun l hl =>
              LayRec.sc_eq hinp (hR a) (c2_placed_pw hcore a) hl
          matched_free := fun a i => by
            show LayRec.debits inp fs.sv fs.M _ _ i (fs.M i) = []
            unfold LayRec.debits
            simp
          entry_matching := fun _ => rfl
          depT_len := by
            show depT.length ≤ 604 * (stockP inp hk).m + 24
            rw [hlen]; exact loV2_length hS hadj inp.W_slot
          surv := by
            by_cases he : fs.G_surv.IsElementary
            · exact Or.inl he
            · exact Or.inr (lt_of_not_ge fun hle => hp ⟨he, hle⟩) }

end AfterTestsSpecV2

section LayoutStageSpecV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The reference share of the leftover is at most `TC F`, the cut stock outside the base
remainder. -/
lemma φV_bounds (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S) :
    0 ≤ φV ((loV2 S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ∧
      φV ((loV2 S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ≤
        ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hv := hinp.vW_pos
  have hsum : φV ((loV2 S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) =
      (V (refBuyer inp)).val (TK.slotListSet (loV2 S inp.W_slot)) / inp.vW := by
    unfold φV
    rw [OracleDenseAuditG3.val_slotListSet_of_pw _ (loV2_pw hadj _), List.map_map]
    generalize loV2 S inp.W_slot = L
    induction L with
    | nil => simp
    | cons T L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
        rw [ih, add_div]
  rw [hsum]
  refine ⟨div_nonneg ((V _).val_nonneg _) hv.le, ?_⟩
  have hB : (V (refBuyer inp)).val (atom S .baseR).toSet =
      (1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k) * inp.vW := by
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact ref_val_of_norm hinp hsv h
  have hsub : TK.slotListSet (loV2 S inp.W_slot) ∪ (atom S .baseR).toSet ⊆ inp.W_slot.toSet :=
    Set.union_subset (loV2_sub hS hadj _) (atom_sub hS _)
  have hU := (V (refBuyer inp)).val_union_disjoint (loV2_disj hS hadj inp.W_slot .baseR)
    (atom S .baseR).measurableSet
  have hle := (V (refBuyer inp)).val_mono hsub
  have hvW : (V (refBuyer inp)).val inp.W_slot.toSet = inp.vW := hinp.vW_eq.symm
  rw [hU, hB, hvW] at hle
  rw [div_le_iff₀ hv]
  linarith

/-- The base targets are nonnegative. -/
lemma βV2_nonneg (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {nf : ℕ} (hnf : nf ≤ k) (site : Fin nf → Fin 2 → Fin k)
    {depT : List (CakeSlot × ℝ)} (hφ0 : 0 ≤ φV depT)
    (hφ : φV depT ≤ ((stockP inp hk).totalCutCount : ℝ) * Fm k) (t : Fin k) :
    0 ≤ βV2 inp hk site (subs inp sv) depT t := by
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
  have hkey : 8 * F + F / k + 2 * k * F + φ ≤ (1 - TC * F - P) / k := by
    rw [le_div_iff₀ hk0]
    have e : (8 * F + F / k + 2 * k * F + φ) * k = 8 * (k * F) + F + 2 * ((k : ℝ) ^ 2 * F) + k * φ := by
      field_simp
    rw [e]
    nlinarith
  have hc : (1 - TC * F - P) / k ≤ cShareV2 inp hk nf (subs inp sv) depT := by
    unfold cShareV2
    apply div_le_div_of_nonneg_right _ hk0.le
    have : 0 ≤ 2 * (k : ℝ) * F := by positivity
    have : 0 ≤ 2 * (nf : ℝ) * F := by positivity
    linarith
  unfold βV2
  have hpt := hp0 t
  have hite : (if t = depot₀ inp then 6 * F + φ else 0) ≤ 6 * F + φ := by
    split_ifs <;> linarith
  have hnAF : (nArmOf site (depot₀ inp) t : ℝ) * F ≤ 2 * k * F :=
    mul_le_mul_of_nonneg_right hnA hF0
  have : F / k ≥ 0 := div_nonneg hF0 hk0.le
  linarith

/-- Budget of the layout stage. -/
noncomputable def layStageBudgetV2 (inp : EnclosedLevelInput n K k) : ℕ :=
  80 * k + 60 * inp.activeEdges.card + 4 * (k * dLev inp) + 12 * (k * mS inp) + 16

/-- **The layout stage.** -/
theorem layoutStageV2_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S)
    (hno : ∀ i, S.bVal i ≤ τR k)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : S.kind = .fine →
      CalOK (c2Bank inp sv) V (calPart inp S) S.specialSlots.calHostZ S.bVal zc)
    (hzc' : S.kind ≠ .fine → zc.2 = none) (site : Fin S.numForeground → Fin 2 → Fin k) :
    SpecDep V (fun out q => q ≤ layStageBudgetV2 inp ∧ V2Outcome.Valid C_w j₀ V inp out)
      (layoutStageV2 inp hk sv S fg zc site) := by
  have hk2 := hinp.two_le_k
  have hvW0 := hinp.vW_pos
  unfold layoutStageV2
  have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
    mul_nonneg (div_nonneg (Fm_pos hk).le (Nat.cast_nonneg k)) hvW0.le
  refine (cut_spec V inp k hk (atom S (.sp 4)) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg0 q₁ ⟨⟨h0P, h0U, h0V⟩, hq₁⟩ => ?_
  · rw [sum_shell hk]; exact (sp_ref hinp hsv hk hS 4).symm
  refine (cut_spec V inp k hk (atom S (.sp 5)) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg1 q₂ ⟨⟨h1P, h1U, h1V⟩, hq₂⟩ => ?_
  · rw [sum_shell hk]; exact (sp_ref hinp hsv hk hS 5).symm
  refine (SpecDep.of_spec (readTagged_spec V (refBuyer inp) inp.vW
    (loV2 S inp.W_slot))).bind fun depT q₃ ⟨hdepT, hq₃⟩ => ?_
  obtain ⟨hφ0, hφ⟩ := φV_bounds hinp hsv hk hS hadj
  rw [← hdepT] at hφ0 hφ
  have hnf := nf_le_k hk hS
  refine (cut_spec V inp k hk (atom S .baseR)
    (fun p => βV2 inp hk site (subs inp sv) depT ((stockOrder k).symm p) * inp.vW)
    (fun p => mul_nonneg (βV2_nonneg hinp hsv hk hnf site hφ0 hφ _) hvW0.le) ?_).bind
    fun baseC q₄ ⟨⟨hbP, hbU, hbV⟩, hq₄⟩ => ?_
  · rw [← Finset.sum_mul,
      Equiv.sum_comp (stockOrder k).symm (fun t => βV2 inp hk site (subs inp sv) depT t), sum_βV2]
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact (ref_val_of_norm hinp hsv h).symm
  have hc : CutsOKV2 inp V hk S (ordSgV2 inp sg0 sg1) (fun t => baseC (stockOrder k t)) site
      (subs inp sv) depT :=
    { sgRaw := fun a => by
        have e : (fun i => ordSgV2 inp sg0 sg1 a (shellTitle (depot₀ inp) i)) = ![sg0, sg1] a := by
          funext i; simp [ordSgV2, shellTitle]
        rw [e]
        fin_cases a
        · exact h0P
        · exact h1P
      sgV := fun a t => by
        fin_cases a
        · exact h0V _
        · exact h1V _
      baseRaw := by
        have e : (fun p => (fun t => baseC (stockOrder k t)) ((stockOrder k).symm p)) = baseC := by
          funext p; simp
        rw [e]; exact hbP
      baseV := fun t => by
        have := hbV (stockOrder k t)
        simpa using this }
  have hdepT' : depT.map Prod.fst = loV2 S inp.W_slot := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hlen : depT.length = (loV2 S inp.W_slot).length := by rw [hdepT, List.length_map]
  have hT := layTestsV2_length_le hinp hk hS hadj (sg := ordSgV2 inp sg0 sg1)
    (base := fun t => baseC (stockOrder k t)) (site := site) (p := subs inp sv) hlen
  have hD := loV2_length hS hadj inp.W_slot
  have hsm := mS_small hinp
  have hm : (stockP inp hk).m = mS inp := rfl
  rw [hm] at hD
  refine (runTests_spec V inp _).bind fun res q₅ ⟨hq₅, hres⟩ => ?_
  cases res with
  | some τ =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := layTestsV2_ref hinp hsv hk hS hadj hc hdepT hmem
      refine .pure ⟨?_, discrepancy_sem hinp hsub hval hfail, trivial⟩
      unfold layStageBudgetV2
      omega
  | none =>
      refine (readVW2_spec V inp (atom S (.sp 0)) (atom S (.sp 1))).bind
        fun vWs q₆ ⟨hvWs, hq₆⟩ => ?_
      have hvWs' : ∀ a, vWs a =
          (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet := by
        intro a; fin_cases a
        · exact hvWs 0
        · exact hvWs 1
      refine (afterTestsV2_spec hCw hinp hdense hsv hk hfit hS hadj hno hfg hzc hzc' hc hdepT'
        hres hvWs').mono fun out q₇ ⟨hq₇, hv⟩ => ⟨?_, hv⟩
      unfold layStageBudgetV2
      omega

end LayoutStageSpecV2

section MainSpecV2

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- **After the stock.** -/
theorem reserveStageV2_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (rule : SiteRule n K k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hadj : LocAdj S) :
    SpecDep V (fun out q => q ≤ 2 * (k * mS inp) + 3 * k + layStageBudgetV2 inp ∧
      V2Outcome.Valid C_w j₀ V inp out) (reserveStageV2 inp rule hk sv S) := by
  classical
  unfold reserveStageV2
  split_ifs with hx
  · exact .pure ⟨Nat.zero_le _, reserve_disc_sem hinp hsv hk hS (Classical.choose_spec hx), trivial⟩
  · have hno : ∀ i, S.bVal i ≤ τR k := fun i => le_of_not_gt fun h => hx ⟨i, h⟩
    refine (SpecDep.of_spec (readArms_spec V inp S)).bind fun fgC q₁ ⟨hfgC, hq₁⟩ => ?_
    refine (calTree_spec hinp hsv hk hS hno).bind fun zc q₂ ⟨hq₂, hzc, hzc'⟩ => ?_
    have hfg : ∀ i s, (fun i s => fgC (inp.cls i) s) i s =
        (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet) := by
      intro i s
      show fgC (inp.cls i) s = _
      rw [hfgC]
      rfl
    refine (layoutStageV2_spec hCw hinp hdense hsv hk hfit hS hadj hno hfg hzc hzc' _).mono
      fun out q₃ ⟨hq₃, hv⟩ => ⟨?_, hv⟩
    have hc := numCls_le hinp
    have hnf := (nf_le_m hS).trans (le_of_eq (stockP_m hk))
    have h1 : inp.numCls * (S.numForeground * 2) ≤ k * (mS inp * 2) :=
      Nat.mul_le_mul hc (Nat.mul_le_mul_right 2 hnf)
    have h2 : k * (mS inp * 2) = 2 * (k * mS inp) := by ring
    omega

/-- **Section C.2 on the working slot**, with the geometry of its local slots. -/
theorem stockStageV2_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (rule : SiteRule n K k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitV2 inp sv) :
    SpecDep V (fun out q => q ≤ 4000 * k * mS inp + 18 * k + 12 * inp.activeEdges.card +
        (2 * (k * mS inp) + 3 * k + layStageBudgetV2 inp) ∧ V2Outcome.Valid C_w j₀ V inp out)
      (stockStageV2 inp rule hk sv) := by
  have hpos := sv_pos hinp hsv
  have hstock := prepareStockMemo_spec_geom (c2Bank inp sv) (c2Bank_valid hsv hpos) (stockP inp hk)
  unfold stockStageV2
  refine (SpecDep.of_spec hstock).bind fun out q₁ ⟨⟨hout, hgeo⟩, hq₁⟩ => ?_
  have hq₁' := hq₁.trans (stock_cost_le hk sv)
  cases out with
  | inl Wd =>
      exact .pure ⟨by omega, stock_disc_sem hinp hsv hk hout, trivial⟩
  | inr S =>
      obtain ⟨raw, hraw, hadj⟩ := hgeo S rfl
      have hadj' : LocAdj S := by rw [hraw]; exact locAdj_of_raw hadj
      exact (reserveStageV2_spec hCw hinp hdense rule hsv hk hfit hout hadj').mono
        fun out q ⟨hq, hv⟩ => ⟨by omega, hv⟩

/-- The query count of the whole stage. -/
noncomputable def v2Budget (inp : EnclosedLevelInput n K k) : ℕ :=
  4014 * (k * mS inp) + 110 * k + 80 * inp.activeEdges.card + 4 * (k * dLev inp) + 16

/-- The query constant of the stage. -/
noncomputable def C_w_prelim_v2 : ℝ := 10 ^ 6

lemma C_w_prelim_v2_pos : 0 < C_w_prelim_v2 := by unfold C_w_prelim_v2; norm_num

/-- The count fits `(30/64)` of the level budget for `C_w ≥ C_w_prelim_v2`. -/
theorem v2Budget_le {C_w : ℝ} (hCw : C_w_prelim_v2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ} (hq : q ≤ v2Budget inp) :
    (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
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
  have hqR : (q : ℝ) ≤ 4014 * ((k * mS inp : ℕ) : ℝ) + 110 * (k : ℝ) +
      80 * (inp.activeEdges.card : ℝ) + 4 * ((k * dLev inp : ℕ) : ℝ) + 16 := by
    unfold v2Budget at hq
    exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    have := hinp.two_le_k
    have : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_prelim_v2 at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 10 ^ 6 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

lemma C_w_c2_le_v2 : C_w_c2 ≤ C_w_prelim_v2 := by unfold C_w_c2 C_w_prelim_v2; norm_num

/-- **The preliminary stage, version 2, for any site rule.** For a valid dense entrance,
`runDensePrelimV2With rule` either returns an outcome that it has verified, with `HeldBound` (a
discrepancy on the intact slot, a private-price continuation at the stricter cap, or a graph
division after the forcing-loss pruning), or hands the loop two layouts whose state and audit
extension are valid (`PrelimV2Ready.Valid`). It asks at most `(30/64) levelWorkBudget C_w K j`
queries for `C_w ≥ C_w_prelim_v2`. -/
theorem runDensePrelimV2With_spec {C_w : ℝ} (hCw : C_w_prelim_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (rule : SiteRule n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧
        OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim)
      (runDensePrelimV2With inp rule) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hCw2 : C_w_c2 ≤ C_w := C_w_c2_le_v2.trans hCw
  suffices hs : SpecDep V (fun out q => q ≤ v2Budget inp ∧ out.Valid C_w j₀ V inp)
      (runDensePrelimV2With inp rule) by
    exact hs.mono fun out q ⟨hq, hv⟩ =>
      ⟨v2Budget_le hCw hinp hdense hq, hv, hv.toPrelim.2⟩
  unfold runDensePrelimV2With
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (stockStageV2_spec hCw2 hinp hdense rule hsv hk1 hfit).mono
      fun out q ⟨hq, hv⟩ => ⟨?_, hv⟩
    unfold v2Budget layStageBudgetV2 at *
    have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
    omega
  · refine (payTreeV_spec (C_w := C_w) hinp hdense hsv hfit).map fun out q ⟨hq, hsem, hheld⟩ =>
      ⟨?_, hsem, hheld⟩
    unfold v2Budget; omega

end MainSpecV2

/-! ## Part 11: Placing the foreground pairs (Appendix E)

The stage reads every arm in every incoming class before it cuts the bases, so it can choose the
sites of the pairs from these readings. In units of the reserve, the pair `s` has the difference
`z_s(i) = (σ_i(P_s) - σ_i(Q_s)) / (b_i σ_i(W))` in row `i`. If every pair has a range `g > 0`,
* an enclosed call (whose incoming depot is private) places the pair at the front of Lemma C.1
  for the thresholds of `exists_threshold`, with the private depot as common back;
* a root entrance places the pair at the sites of Lemma C.2 (`lemma_C2`).
Equal stock has no pairs, and fine stock whose calibration failed parks its arms at the depot, as
does every other case. The stage's guarantees hold for every rule (`runDensePrelimV2With_spec`);
`appESites_enclosed` and `appESites_root` record what this rule achieves. -/

section Sites

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim

variable {n K k : ℕ}

/-- The differences of the pairs in units of the reserve, from the stage's readings. -/
noncomputable def zPre {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → Fin k → ℝ :=
  fun s i => ((fg i s).1 - (fg i s).2) / (S.bVal i * sv i)

/-- Every pair has a range of at least `g` over the rows. -/
abbrev RangeOK {m : ℕ} (z : Fin m → Fin k → ℝ) (g : ℝ) : Prop :=
  0 < g ∧ ∀ s, ∃ i₁ i₂, g ≤ z s i₂ - z s i₁

open Classical in
/-- **The property of the sites of Lemma C.2** at range `g`: for every background table some
orientation deletes `min (m, max degree) / 32` incidences of forcing loss `g / (1000 k^2)`, or
its deletions divide the graph. -/
def C2SitesOK {m : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (z : Fin m → Fin k → ℝ) (g : ℝ)
    (site₁ site₂ : Fin m → Fin k) : Prop :=
  ∀ hM : G.perfectMatchings.Nonempty, ∀ base : Fin k → Fin k → ℝ, ∃ e : Fin m → Bool,
    min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (G.edges.filter fun p : Fin k × Fin k =>
        G.HasForcingLossAtLeast hM (pairTable base z site₁ site₂ e)
          (g / (1000 * (k : ℝ) ^ 2)) p.1 p.2).card ∨
      (G.filterEdges fun p : Fin k × Fin k => ¬ G.HasForcingLossAtLeast hM
        (pairTable base z site₁ site₂ e) (g / (1000 * (k : ℝ) ^ 2)) p.1 p.2).HasDivision

/-- Fine stock whose calibration failed. -/
def CalFailed {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Prop :=
  S.kind = .fine ∧ ∃ res ∈ zc.2, res.passed = false

open Classical in
/-- **The sites of Appendix E.** -/
noncomputable def appESites : SiteRule n K k := fun inp hk S sv fg zc =>
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  if S.kind = .equal ∨ CalFailed S zc then fun _ _ => depot₀ inp
  else if hg : ∃ g, RangeOK (zPre S sv fg) g then
    if inp.IsPrivateTitle inp.depot then
      fun s b => if b = 0 then
          chooseFronts inp.G (LastScale.thresholdBits (zPre S sv fg)
            (OracleDensePlacements.exists_threshold (z := zPre S sv fg) (g := hg.choose)
              hg.choose_spec.1 hg.choose_spec.2).choose) s
        else inp.depot
    else if h2 : ∃ s₁ s₂ : Fin S.numForeground → Fin k,
        C2SitesOK inp.G (zPre S sv fg) hg.choose s₁ s₂ then
      fun s b => if b = 0 then h2.choose s else h2.choose_spec.choose s
    else fun _ _ => depot₀ inp
  else fun _ _ => depot₀ inp

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Lemma C.2 supplies sites** whenever every pair has a positive range. -/
theorem exists_C2SitesOK (hinp : inp.Valid j₀ V) {m : ℕ} {z : Fin m → Fin k → ℝ} {g : ℝ}
    (hg : RangeOK z g) : ∃ s₁ s₂ : Fin m → Fin k, C2SitesOK inp.G z g s₁ s₂ := by
  obtain ⟨s₁, s₂, h⟩ := lemma_C2 inp.G hinp.elementary (Fintype.card_fin k) (Fintype.card_fin k)
    z hg.1 hg.2
  exact ⟨s₁, s₂, fun hM base => h base⟩

/-- **At a root entrance the rule places the pairs at the sites of Lemma C.2.** -/
theorem appESites_root (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {sv : Fin k → ℝ} {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hne : ¬ (S.kind = .equal ∨ CalFailed S zc)) (hg : ∃ g, RangeOK (zPre S sv fg) g)
    (hroot : ¬ inp.IsPrivateTitle inp.depot) :
    ∃ g, RangeOK (zPre S sv fg) g ∧
      C2SitesOK inp.G (zPre S sv fg) g (fun s => appESites inp hk S sv fg zc s 0)
        (fun s => appESites inp hk S sv fg zc s 1) := by
  classical
  have h2 := exists_C2SitesOK hinp hg.choose_spec
  refine ⟨hg.choose, hg.choose_spec, ?_⟩
  have e0 : (fun s => appESites inp hk S sv fg zc s 0) = h2.choose := by
    funext s
    simp [appESites, hne, hg, hroot, h2]
  have e1 : (fun s => appESites inp hk S sv fg zc s 1) = h2.choose_spec.choose := by
    funext s
    simp [appESites, hne, hg, hroot, h2]
  rw [e0, e1]
  exact h2.choose_spec.choose_spec

/-- **In an enclosed call the rule places each pair at the front of Lemma C.1, with the private
depot as common back**, for thresholds at distance `g / (2k)` from every difference whose bits are
not constant. -/
theorem appESites_enclosed (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {sv : Fin k → ℝ} {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hne : ¬ (S.kind = .equal ∨ CalFailed S zc)) (hg : ∃ g, RangeOK (zPre S sv fg) g)
    (henc : inp.IsPrivateTitle inp.depot) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    ∃ g y, RangeOK (zPre S sv fg) g ∧
      (∀ s i, g / (2 * (k : ℝ)) ≤ |zPre S sv fg s i - y s|) ∧
      (∀ s, ∃ i₁ i₂, LastScale.thresholdBits (zPre S sv fg) y s i₁ ≠
        LastScale.thresholdBits (zPre S sv fg) y s i₂) ∧
      (∀ s, appESites inp hk S sv fg zc s 0 =
        chooseFronts inp.G (LastScale.thresholdBits (zPre S sv fg) y) s) ∧
      ∀ s, appESites inp hk S sv fg zc s 1 = inp.depot := by
  classical
  intro _
  have hy := OracleDensePlacements.exists_threshold hg.choose_spec.1 hg.choose_spec.2
  refine ⟨hg.choose, hy.choose, hg.choose_spec, hy.choose_spec.1, hy.choose_spec.2,
    fun s => ?_, fun s => ?_⟩
  · simp [appESites, hne, hg, henc]
  · simp [appESites, hne, hg, henc]

end Sites

section RunV2

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **The preliminary stage of a dense level-`j` call, version 2**, with the sites of Appendix E. -/
noncomputable def runDensePrelimV2 (inp : EnclosedLevelInput n K k) : RWTree n (V2Outcome n K k) :=
  runDensePrelimV2With inp appESites

/-- **The specification of the stage.** -/
theorem runDensePrelimV2_spec {C_w : ℝ} {j₀ : ℕ} (hCw : C_w_prelim_v2 ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧
        OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim)
      (runDensePrelimV2 inp) :=
  runDensePrelimV2With_spec hCw V inp appESites hinp hdense

/-- **The preliminary-stage callback of `OracleDenseLoop`**, built from the stage of version 2. -/
noncomputable def prelimV2Runner : OracleDenseLoop.DensePrelimRunner where
  C_w_prelim := C_w_prelim_v2
  C_w_prelim_pos := C_w_prelim_v2_pos
  run := fun inp => (runDensePrelimV2 inp).map V2Outcome.toPrelim
  spec := by
    intro C_w hCw n K k V j₀ inp hinp hdense
    exact (runDensePrelimV2_spec hCw V inp hinp hdense).map fun _ _ ⟨hq, hv, hh⟩ =>
      ⟨hq, hv.toPrelim.1, hh⟩

end RunV2

/-! ## Part 12: The level's own pieces add `O(1)` runs per joint block (Appendix H.1)

Every family of pieces of the stage is cut consecutively and handed out in the stock's order:
the bases (`base_raw`), the shell grants other than the depot's (`skipFam_consec`), and the home
backups, whose two local slots form one slot per title (`pairSlot_consec`). So if the joint
blocks are intervals of the stock's order, each family has one run per block, plus one per
exception: the depot's shell grant, and the titles with a promoted backup (at most `200 m`).
The arms, the depot's whole slots and the leftover add at most one run each. -/

section PairSlots

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The two local slots of the title at stock position `p`, as one slot. -/
noncomputable def pairSlot (S : PreparedStock P) (hPk : P.k = k) (p : Fin k) : CakeSlot :=
  ⟨(locSlot S ⟨2 * p.val, by have := p.isLt; omega⟩).leftEnd,
    max (locSlot S ⟨2 * p.val, by have := p.isLt; omega⟩).leftEnd
      (locSlot S ⟨2 * p.val + 1, by have := p.isLt; omega⟩).rightEnd,
    (locSlot S _).hLeft, le_max_left _ _,
    max_le ((locSlot S _).hLe.trans (locSlot S _).hRight) (locSlot S _).hRight⟩

lemma pairSlot_right {S : PreparedStock P} (hadj : LocAdj S) (hPk : P.k = k) (p : Fin k) :
    (pairSlot S hPk p).rightEnd = (locSlot S ⟨2 * p.val + 1, by have := p.isLt; omega⟩).rightEnd := by
  show max _ _ = _
  have h := hadj (2 * p.val) (by have := p.isLt; omega)
  have h1 := (locSlot S ⟨2 * p.val, by have := p.isLt; omega⟩).hLe
  have h2 := (locSlot S ⟨2 * p.val + 1, by have := p.isLt; omega⟩).hLe
  rw [max_eq_right (by linarith)]

/-- **The pairs of local slots are a consecutive cut of `U_loc` in the stock's positions.** -/
theorem pairSlot_consec {S : PreparedStock P} (hadj : LocAdj S) (hPk : P.k = k) (hk : 1 ≤ k) :
    IsConsecutiveShellPartition hk (uLoc S) (pairSlot S hPk) := by
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · show (locSlot S ⟨2 * 0, _⟩).leftEnd = (locSlot S ⟨0, two_k_pos P⟩).leftEnd
    rfl
  · rw [pairSlot_right hadj]
    show _ = (locSlot S ⟨2 * (a + 1), _⟩).leftEnd
    have := hadj (2 * a + 1) (by omega)
    simpa [Nat.mul_add, Nat.add_assoc] using this
  · rw [pairSlot_right hadj]
    show _ = max _ _
    rw [max_eq_right (locSlot_chain hadj _ _)]
    congr 2
    simp only [Fin.mk.injEq]
    omega

lemma pairSlot_set {S : PreparedStock P} (hadj : LocAdj S) (hPk : P.k = k) (p : Fin k) :
    (pairSlot S hPk p).toSet = (locSlot S ⟨2 * p.val, by have := p.isLt; omega⟩).toSet ∪
      (locSlot S ⟨2 * p.val + 1, by have := p.isLt; omega⟩).toSet := by
  have h := hadj (2 * p.val) (by have := p.isLt; omega)
  have h1 := (locSlot S ⟨2 * p.val, by have := p.isLt; omega⟩).hLe
  have h2 := (locSlot S ⟨2 * p.val + 1, by have := p.isLt; omega⟩).hLe
  unfold CakeSlot.toSet
  rw [pairSlot_right hadj]
  show Set.Ioc _ _ = _
  rw [← h] at h2 ⊢
  exact (Set.Ioc_union_Ioc_eq_Ioc h1 h2).symm

/-- The local slot of a title's backup sits at the title's stock position. -/
lemma rawLocal_at (S : PreparedStock P) (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) =
    (stockOrder k t : ℕ)) (t : Fin k) (b : Fin 2) :
    S.rawLocalBackup (t, b) = locSlot S ⟨b.val + 2 * (stockOrder k t).val,
      by have h1 := (stockPos P t).isLt; have h2 := hpos t; have := b.isLt; omega⟩ := by
  rw [rawLocal_eq_locSlot]
  congr 1
  exact Fin.ext (by simp only [localIdx_val, hpos])

/-- **The two backups of a title fill its pair slot.** -/
lemma homes_pairSlot {S : PreparedStock P} (hadj : LocAdj S) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ)) (t : Fin k) :
    (S.rawLocalBackup (t, 0)).toSet ∪ (S.rawLocalBackup (t, 1)).toSet =
      (pairSlot S hPk (stockOrder k t)).toSet := by
  rw [pairSlot_set hadj, rawLocal_at S hpos, rawLocal_at S hpos]
  congr 3 <;> simp [Nat.add_comm]

end PairSlots

section OwnPiecesV2

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Neither backup of the title was promoted. -/
def UnpromT (S : PreparedStock P) (t : Fin k) : Prop :=
  (t, 0) ∈ S.unpromotedLocal ∧ (t, 1) ∈ S.unpromotedLocal

instance (S : PreparedStock P) (t : Fin k) : Decidable (UnpromT S t) := by
  unfold UnpromT; infer_instance

/-- The titles with a promoted backup. -/
noncomputable def promTitles (S : PreparedStock P) : Finset (Fin k) :=
  Finset.univ.filter fun t => ¬ UnpromT S t

lemma card_promTitles_le {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B V P S) : (promTitles S).card ≤ 200 * P.m := by
  classical
  refine le_trans ?_ hS.hPromotedReplacedLe
  refine Finset.card_le_card_of_injOn
    (fun t => if (t, 0) ∈ S.unpromotedLocal then (t, 1) else (t, 0)) ?_ ?_
  · intro t ht
    simp only [promTitles, UnpromT, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, not_and] at ht
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
      Finset.mem_coe]
    split_ifs with h
    · exact ht h
    · exact h
  · intro t₁ _ t₂ _ h
    simp only at h
    split_ifs at h <;> simp_all [Prod.mk.injEq]

/-- The level's pieces at title `t` sorted into the families of the run count. -/
noncomputable def partX (L : LayV2 k P) (a : Fin 2) (Xe : Fin k → List CakeSlot) (t : Fin k) :
    List CakeSlot :=
  (if t = L.d then [L.sg a t] else []) ++
    (if UnpromT L.S t then [] else [atom L.S (.home t 0), atom L.S (.home t 1)]) ++
    (armsAt L t).map (atom L.S) ++
    (if t = L.d then (extraV2 k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst
     else []) ++ Xe t

lemma pieces_perm (L : LayV2 k P) (a : Fin 2) (ex Xe : Fin k → List CakeSlot) (t : Fin k)
    (E3 : List CakeSlot) (hex : ex t = E3 ++ Xe t) :
    (placedL L a t ++ ex t).Perm ([L.base t] ++ ((if t = L.d then [] else [L.sg a t]) ++
      ((if UnpromT L.S t then [atom L.S (.home t 0), atom L.S (.home t 1)] else []) ++
        (E3 ++ partX L a Xe t)))) := by
  classical
  rw [hex, placedL_eq, ← Multiset.coe_eq_coe]
  unfold heldAt partX
  by_cases ht : t = L.d
  · subst ht
    by_cases hu : UnpromT L.S L.d <;>
      simp only [hu, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
        ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
        add_zero, zero_add] <;> abel
  · by_cases hu : UnpromT L.S t <;>
      simp only [ht, hu, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
        ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
        add_zero, zero_add] <;> abel

lemma sum_partX_le (L : LayV2 k P) (a : Fin 2) (Xe : Fin k → List CakeSlot) :
    ∑ t, (partX L a Xe t).length ≤
      7 + L.depT.length + 2 * (promTitles L.S).card + 2 * L.S.numForeground + ∑ t, (Xe t).length := by
  classical
  have e : ∀ t, (partX L a Xe t).length =
      (if t = L.d then 7 + L.depT.length else 0) + (if UnpromT L.S t then 0 else 2) +
        nArmOf L.site L.d t + (Xe t).length := by
    intro t
    unfold partX
    rw [← length_armsAt]
    by_cases ht : t = L.d
    · subst ht
      by_cases hu : UnpromT L.S L.d <;>
        simp only [hu, ↓reduceIte, List.length_append, List.length_map, List.length_cons,
          List.length_nil, extraV2] <;> omega
    · by_cases hu : UnpromT L.S t <;>
        simp only [ht, hu, ↓reduceIte, List.length_append, List.length_map, List.length_cons,
          List.length_nil] <;> omega
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_nArmOf]
  have hp : ∑ t, (if UnpromT L.S t then 0 else 2) = 2 * (promTitles L.S).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      mul_comm]
    rfl
  omega

end OwnPiecesV2

section OwnPiecesMain

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

lemma famGrants_base (base : Fin k → CakeSlot) (t : Fin k) :
    famGrants (fun p => base ((stockOrder k).symm p)) (stockOrder k) ∅ t = [base t] := by
  simp [famGrants]

lemma skipFam_at {hk : 1 ≤ k} (d : Fin k) (G : Fin k → CakeSlot) {t : Fin k} (ht : t ≠ d) :
    skipFam G (stockOrder k d) (stockOrder k t) = G (shellPos d t) := by
  have hne : stockOrder k t ≠ stockOrder k d := (stockOrder k).injective.ne ht
  rcases lt_or_gt_of_ne hne with h | h
  · rw [skipFam_lt G h]
    congr 1
    exact Fin.ext (by rw [shellPos_lt hk h])
  · rw [skipFam_gt G h, shellPos_gt h]

lemma famGrants_shell {hk : 1 ≤ k} (d : Fin k) (sg : Fin k → CakeSlot) (t : Fin k) :
    famGrants (skipFam (fun i => sg (shellTitle d i)) (stockOrder k d)) (stockOrder k)
      {stockOrder k d} t = if t = d then [] else [sg t] := by
  unfold famGrants
  by_cases ht : t = d
  · subst ht; simp
  · have : stockOrder k t ∉ ({stockOrder k d} : Finset (Fin k)) := by
      simpa using (stockOrder k).injective.ne ht
    rw [ite_eq_right this, ite_eq_right ht, skipFam_at (hk := hk) d _ ht]
    simp [shellTitle]

/-- **The runs of the level's own pieces** (Appendix H.1). Let the joint blocks be intervals of
the stock's order, at most `B_*` of them. The pieces that layout `a` places, together with further
grants `ex` made of one family cut consecutively in the stock's order (with exceptions `Ee`) and
further pieces `Xe`, satisfy the hypotheses `hPElen`, `hPEe` and `hPEruns` of
`denseGrantsFrag2_of_layout`, as long as `Ee` and `Xe` fit the remaining allowance. -/
theorem ownPieces_layout {K j : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool} {L : LayV2 k P}
    (hL : LayOKV2 L B V ne) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ))
    (hbase : IsConsecutiveShellPartition hk (atom L.S .baseR)
      fun p => L.base ((stockOrder k).symm p))
    (a : Fin 2) (hsg : IsConsecutiveShellPartition hk (atom L.S (.sp (tI a)))
      fun i => L.sg a (shellTitle L.d i))
    (hdep : L.depT.length ≤ 604 * P.m + 24)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {Te : CakeSlot} {Fe : Fin k → CakeSlot} (hFe : IsConsecutiveShellPartition hk Te Fe)
    (Ee : Finset (Fin k)) (Xe : Fin k → List CakeSlot)
    (hpw : GrantsPW fun l => placedL L a l ++ (famGrants Fe (stockOrder k) Ee l ++ Xe l))
    (hbud : 1206 * P.m + 32 + Ee.card + ∑ l, (Xe l).length ≤ ownX K j) :
    ∃ eo : Fin k → ℕ,
      (∀ l, (placedL L a l).length + (famGrants Fe (stockOrder k) Ee l ++ Xe l).length ≤ P0 + eo l) ∧
      ∑ l, eo l ≤ ownX K j ∧
      blockRuns blk (fun l => placedL L a l ++ (famGrants Fe (stockOrder k) Ee l ++ Xe l)) ≤
        ownRuns K j := by
  classical
  have hS := hL.stock
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants Fe σ Ee l ++ Xe l with hexdef
  set p0 : Fin k → List CakeSlot := fun t => [L.base t]
  set p1 : Fin k → List CakeSlot := fun t => if t = L.d then [] else [L.sg a t]
  set p2 : Fin k → List CakeSlot := fun t =>
    if UnpromT L.S t then [atom L.S (.home t 0), atom L.S (.home t 1)] else []
  set p3 : Fin k → List CakeSlot := fun t => famGrants Fe σ Ee t
  set pX : Fin k → List CakeSlot := partX L a Xe
  have hperm : ∀ t, (placedL L a t ++ ex t).Perm (p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ pX t)))) :=
    fun t => pieces_perm L a ex Xe t _ rfl
  have hR := hpw.perm hperm
  obtain ⟨h0, h1r, -⟩ := hR.split
  obtain ⟨h1, h2r, -⟩ := h1r.split
  obtain ⟨h2, h3r, -⟩ := h2r.split
  obtain ⟨h3, hX, -⟩ := h3r.split
  -- the families
  have r0 : blockRuns blk p0 ≤ (Finset.univ.image blk).card := by
    have e : p0 = famGrants (fun p => L.base (σ.symm p)) σ ∅ := funext fun t =>
      (famGrants_base L.base t).symm
    have := blockRuns_famGrants_le hbase blk σ hc ∅
    rw [e]; simpa using this
  have r1 : blockRuns blk p1 ≤ (Finset.univ.image blk).card + 1 := by
    have e : p1 = famGrants (skipFam (fun i => L.sg a (shellTitle L.d i)) (σ L.d)) σ {σ L.d} :=
      funext fun t => (famGrants_shell (hk := hk) L.d (L.sg a) t).symm
    have := blockRuns_famGrants_le (skipFam_consec hsg (σ L.d)) blk σ hc {σ L.d}
    rw [e]; simpa using this
  have r2 : blockRuns blk p2 ≤ (Finset.univ.image blk).card + (promTitles L.S).card := by
    have hU : ∀ t, TK.slotListSet (p2 t) =
        TK.slotListSet (famGrants (pairSlot L.S hPk) σ ((promTitles L.S).image σ) t) := by
      intro t
      have hmem : σ t ∈ (promTitles L.S).image σ ↔ ¬ UnpromT L.S t := by
        simp [promTitles, σ]
      simp only [p2, famGrants]
      by_cases hu : UnpromT L.S t
      · rw [ite_eq_left hu, ite_eq_right (fun h => (hmem.mp h) hu), TK.slotListSet_singleton,
          ← homes_pairSlot hL.adj hPk hpos t]
        rw [TK.slotListSet_cons, TK.slotListSet_singleton]
        show (L.S.homeBackup (t, 0)).toSet ∪ (L.S.homeBackup (t, 1)).toSet = _
        rw [hS.hUnpromotedEq _ hu.1, hS.hUnpromotedEq _ hu.2]
      · rw [ite_eq_right hu, ite_eq_left (hmem.mpr hu)]
    have e : blockRuns blk p2 =
        blockRuns blk (famGrants (pairSlot L.S hPk) σ ((promTitles L.S).image σ)) :=
      blockRuns_congr blk fun b => by simp only [grantUnion, hU]
    have := blockRuns_famGrants_le (pairSlot_consec hL.adj hPk hk) blk σ hc
      ((promTitles L.S).image σ)
    rw [e]
    exact this.trans (Nat.add_le_add_left Finset.card_image_le _)
  have r3 : blockRuns blk p3 ≤ (Finset.univ.image blk).card + Ee.card :=
    blockRuns_famGrants_le hFe blk σ hc Ee
  have rX : blockRuns blk pX ≤ ∑ t, (pX t).length := blockRuns_le_length blk hX
  have hsX : ∑ t, (pX t).length ≤ 7 + L.depT.length + 2 * (promTitles L.S).card +
      2 * L.S.numForeground + ∑ t, (Xe t).length := sum_partX_le L a Xe
  have hprom := card_promTitles_le hS
  have hnf := nf_le_m hS
  -- the sums
  have hruns : blockRuns blk (fun l => placedL L a l ++ ex l) ≤
      blockRuns blk p0 + (blockRuns blk p1 + (blockRuns blk p2 + (blockRuns blk p3 +
        blockRuns blk pX))) := by
    rw [blockRuns_perm blk hperm]
    have a0 := blockRuns_append_le blk hR
    have a1 := blockRuns_append_le blk h1r
    have a2 := blockRuns_append_le blk h2r
    have a3 := blockRuns_append_le blk h3r
    omega
  refine ⟨fun t => (pX t).length, fun l => ?_, ?_, ?_⟩
  · have hl : (placedL L a l).length + (ex l).length = (p0 l).length + ((p1 l).length +
        ((p2 l).length + ((p3 l).length + (pX l).length))) := by
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hp1 : (p1 l).length ≤ 1 := by simp only [p1]; split_ifs <;> simp
    have hp2 : (p2 l).length ≤ 2 := by simp only [p2]; split_ifs <;> simp
    have hp3 : (p3 l).length ≤ 1 := famGrants_length_le Fe σ Ee l
    have hp0 : (p0 l).length = 1 := rfl
    show (placedL L a l).length + (ex l).length ≤ P0 + (pX l).length
    unfold P0
    omega
  · show ∑ t, (pX t).length ≤ ownX K j
    omega
  · have hB4 : 4 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
      have := Nat.mul_le_mul_left 4 hB
      generalize Bmax K = Bm at this ⊢
      omega
    show blockRuns blk (fun l => placedL L a l ++ ex l) ≤ ownRuns K j
    unfold ownRuns
    generalize Bmax K = Bm at hB4 ⊢
    generalize ownX K j = X at hbud ⊢
    omega

end OwnPiecesMain

/-! ### The level's own pieces of a ready hand-off -/

section OwnPiecesReady

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **`ownPieces`.** In a ready hand-off of the stage, let the joint blocks be intervals of the
stock's order, at most `B_*` of them. Then the pieces of layout `a`, together with any further
grants `ex` made of one family cut consecutively in the stock's order with at most
`794 m + 468` exceptions and further pieces, satisfy the hypotheses `hPElen`, `hPEe` and
`hPEruns` of `OracleDenseBlockPrelim.denseGrantsFrag2_of_layout`. -/
theorem ownPieces {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (a : Fin 2)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {Te : CakeSlot} {Fe : Fin k → CakeSlot} (hk : 1 ≤ k)
    (hFe : IsConsecutiveShellPartition hk Te Fe)
    (Ee : Finset (Fin k)) (Xe : Fin k → List CakeSlot)
    (hpw : GrantsPW fun l => (r.st.layout a).placed l ++
      (famGrants Fe (stockOrder k) Ee l ++ Xe l))
    (hbud : Ee.card + ∑ l, (Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 468) :
    ∃ eo : Fin k → ℕ,
      (∀ l, ((r.st.layout a).placed l).length + (famGrants Fe (stockOrder k) Ee l ++ Xe l).length ≤
        P0 + eo l) ∧
      ∑ l, eo l ≤ ownX K inp.j ∧
      blockRuns blk (fun l => (r.st.layout a).placed l ++
        (famGrants Fe (stockOrder k) Ee l ++ Xe l)) ≤ ownRuns K inp.j := by
  have hpl : (r.st.layout a).placed = placedL r.lay a := funext (hr.placed_eq a)
  rw [hpl] at hpw ⊢
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hd := hr.lay_d
  refine ownPieces_layout hk hr.lay_ok hr.P_k hr.pos_eq (hr.base_raw hk) a
    (by rw [hd]; exact (hr.shells a).2 hk) hr.depT_len hB hc hFe Ee Xe hpw ?_
  rw [hX, hr.P_m]
  omega

end OwnPiecesReady

/-! ## Part 13: The calibrated exit with direct swaps

Since the arms of every pair sit at the pair's two sites, flipping a pair swaps its two arms
between these sites, one for one. No home backup moves, whatever the multiplicity of pairs at a
title. So the candidates of the calibrated exit are the orientations `e : Fin m → Bool` of the
pairs, the movable pieces are the arms, and everything else is a fixed base. This is a
`Placement` of `OracleDenseProp334`, which `OracleDenseNarrowPay.runPlacementNarrow` selects and
pays from the pool with a narrowed failed reading. Its physical validity does not depend on the
candidate (`directSwap_valid`): the bases and the arms cover the working slot outside the pool. -/

section DirectSwap

open OracleDenseProp334 OracleDenseNarrowPay

variable {n K k : ℕ}

/-- **The direct-swap placement** of `m` pairs with sites `site s 0`, `site s 1` and arms
`arm s 0`, `arm s 1`. Under orientation `e`, the arm `b` of pair `s` sits at `site s b` if
`e s = false`, and at the other site if `e s = true`. -/
noncomputable def directSwap {m : ℕ} (hk : 0 < k) (acct : EnclosedAccount k) (run : CakeSlot)
    (others : List CakeSlot) (base : Fin k → List CakeSlot) (arm : Fin m → Fin 2 → CakeSlot)
    (site : Fin m → Fin 2 → Fin k) (thr : (Fin m → Bool) → ℝ)
    (mdl : (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) → (Fin m → Bool) →
      Fin k → Fin k → ℝ) :
    Placement k 0 (Fin m × Fin 2) (Fin m → Bool) where
  hk := hk
  acct := acct
  run := run
  others := others
  base := base
  piece := fun x => [arm x.1 x.2]
  own := fun e x => site x.1 (if e x.1 then x.2.rev else x.2)
  c₀ := fun _ => false
  probes := Fin.elim0
  thr := thr
  mdl := mdl

variable {m : ℕ} {hk : 0 < k} {acct : EnclosedAccount k} {run : CakeSlot}
  {others : List CakeSlot} {base : Fin k → List CakeSlot} {arm : Fin m → Fin 2 → CakeSlot}
  {site : Fin m → Fin 2 → Fin k} {thr : (Fin m → Bool) → ℝ}
  {mdl : (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) → (Fin m → Bool) →
      Fin k → Fin k → ℝ}

/-- In the saved orientation every arm sits at its own site. -/
lemma directSwap_saved (x : Fin m × Fin 2) :
    (directSwap hk acct run others base arm site thr mdl).own
      (directSwap hk acct run others base arm site thr mdl).c₀ x = site x.1 x.2 := by
  simp [directSwap]

/-- Flipping pair `s` swaps its arms between its two sites. -/
lemma directSwap_flip (e : Fin m → Bool) (s : Fin m) (b : Fin 2) (he : e s = true) :
    (directSwap hk acct run others base arm site thr mdl).own e (s, b) = site s b.rev := by
  simp [directSwap, he]

/-- **The direct-swap placement is valid for every candidate** once the account, the pool and
the decomposition of the rest of the working slot into bases and arms are. -/
theorem directSwap_valid {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hacct : acct.Valid V inp) (hpos : ∀ a, 0 < acct.effVal V inp a)
    (hpw : OracleDenseAuditF5.PwDisj (run :: others)) (hset : TK.slotListSet (run :: others) = TK.wslotSet acct.E)
    (hsub : TK.slotListSet (run :: others) ⊆ inp.W_slot.toSet)
    (hpieces : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet (run :: others))
      base fun x : Fin m × Fin 2 => [arm x.1 x.2]) :
    (directSwap hk acct run others base arm site thr mdl).Valid V inp :=
  ⟨hacct, hpos, hpw, hset, hsub, hpieces⟩

/-- **The calibrated exit with direct swaps.** -/
noncomputable def runCalExitV2 (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run : CakeSlot) (others : List CakeSlot)
    (base : Fin k → List CakeSlot) (arm : Fin m → Fin 2 → CakeSlot)
    (site : Fin m → Fin 2 → Fin k) (thr : (Fin m → Bool) → ℝ)
    (mdl : (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) → (Fin m → Bool) →
      Fin k → Fin k → ℝ) : RWTree n (PlOutcome k) :=
  runPlacementNarrow inp (directSwap hk acct run others base arm site thr mdl)

lemma length_ownedHold_le {ι : Type} [Fintype ι] (base' : Fin k → List CakeSlot)
    (piece : ι → List CakeSlot) (hpiece : ∀ i, (piece i).length = 1) (own : ι → Fin k)
    (t : Fin k) :
    (OracleLastStep2.ownedHold base' piece own t).length ≤ (base' t).length + Fintype.card ι := by
  classical
  unfold OracleLastStep2.ownedHold
  rw [List.length_append, List.length_flatMap]
  have : ((Finset.univ.filter fun i => own i = t).toList.map fun i => (piece i).length).sum =
      (Finset.univ.filter fun i => own i = t).card := by
    simp [hpiece]
  rw [this]
  exact Nat.add_le_add_left (Finset.card_le_univ _) _

/-- **What the calibrated exit with direct swaps guarantees.** Every outcome is verified; the exit
pays whenever the placement pays (`Placement.Pays`); a returned division holds at most
`max 1 (3 |E|)` slots, which is at most `divSlotCap K j` for a pool of at most `33` slots; and the
grants add at most `|others| + 1` fragments to holdings of at most `B + 2m` slots. -/
theorem runCalExitV2_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hP : (directSwap hk acct run others base arm site thr mdl).Valid V inp)
    (hnar : others.length + 2 ≤ 100 * k + 10) {B : ℕ} (hB : ∀ t, (base t).length ≤ B)
    (hE : 3 * acct.E.length ≤ 100) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty,
          (directSwap hk acct run others base arm site thr mdl).Pays V inp hM →
            ∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * acct.E.length)) (others.length + 1) (fun _ => B + 2 * m)
          acct.grants o ∧
        ∀ out, o = .done out → ∀ acct' kind, out = .earlyDivision acct' kind →
          acct'.E.length ≤ divSlotCap K inp.j)
      (costNarrow inp (directSwap hk acct run others base arm site thr mdl))
      (runCalExitV2 inp hk acct run others base arm site thr mdl) := by
  have hBh : ∀ c t, ((directSwap hk acct run others base arm site thr mdl).hold c t).length ≤
      B + 2 * m := by
    intro c t
    have h := length_ownedHold_le base (fun x : Fin m × Fin 2 => [arm x.1 x.2]) (fun _ => rfl)
      ((directSwap hk acct run others base arm site thr mdl).own c) t
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have := hB t
    show (OracleLastStep2.ownedHold base (fun x : Fin m × Fin 2 => [arm x.1 x.2])
      ((directSwap hk acct run others base arm site thr mdl).own c) t).length ≤ _
    omega
  refine RWTree.Spec.mono_post (fun o ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3, fun out ho acct' kind hk' => ?_⟩) (runPlacementNarrow_spec C_w hCw hinp hdense hP hnar hBh)
  subst ho
  have h := h3
  simp only [PlFrag] at h
  rw [hk'] at h
  have hcap : max 1 (3 * acct.E.length) ≤ divSlotCap K inp.j := by
    unfold divSlotCap
    have : 1 ≤ 100 ^ (H_levels K + 1 - inp.j) := Nat.one_le_pow _ _ (by norm_num)
    have : max 1 (3 * acct.E.length) ≤ 100 := max_le (by norm_num) hE
    omega
  exact h.1.trans hcap

end DirectSwap

/-! ## Part 14: What a ready hand-off gives the later stages -/

section ReadyFacts

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- Every title holds its two home backups. -/
theorem PrelimV2Ready.Valid.homes (hr : r.Valid j₀ V inp) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    r.lay.S.homeBackup (t, b) ∈ (r.st.layout a).placed t := by
  rw [hr.placed_eq]
  exact held_mem_placed (L := r.lay) (x := .home t b) rfl

/-- **Every arm sits at its site**, in both layouts. -/
theorem PrelimV2Ready.Valid.arms_at_sites (hr : r.Valid j₀ V inp) (a : Fin 2)
    (s : Fin r.lay.S.numForeground) (b : Fin 2) :
    atom r.lay.S (.arm s b) ∈ (r.st.layout a).placed (r.lay.site s b) := by
  rw [hr.placed_eq]
  exact held_mem_placed (L := r.lay) (x := .arm s b) rfl

/-- The depot holds the other working slot and shell, the anchor host, the spares, the
calibration host and the leftover. -/
theorem PrelimV2Ready.Valid.parked (hr : r.Valid j₀ V inp) (a : Fin 2) :
    (∀ T ∈ loV2 r.lay.S inp.W_slot, T ∈ (r.st.layout a).placed (depot₀ inp)) ∧
    atom r.lay.S (.sp (wO a)) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    atom r.lay.S (.sp (tO a)) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    atom r.lay.S (.sp 6) ∈ (r.st.layout a).placed (depot₀ inp) := by
  rw [hr.placed_eq, ← hr.lay_d]
  refine ⟨fun T hT => ?_, held_mem_placed (hold_wO r.lay a), held_mem_placed (hold_tO r.lay a),
    held_mem_placed (hold_sp6 r.lay a)⟩
  have hdep := hr.lay_ok.dep
  have hW : (c2Bank inp r.full.sv).bank = inp.W_slot := rfl
  rw [hW] at hdep
  exact dep_mem_placed a (by rw [hdep]; exact hT)

/-- **`shell_ref`.** Every shell grant is worth `F / k` of the working slot to the reference
buyer (`OracleDenseF1Transfer.F5Struct.shell_ref`). -/
theorem PrelimV2Ready.Valid.shell_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (a : Fin 2) (t : Fin k) :
    inp.mval V inp.r_ref ((r.st.layout a).shellGrants t).toSet = Fm k / k * inp.vW := by
  rw [(hr.shells a).1, ref_mval hinp]
  exact hr.shell_val a t

/-- **`c2_free`.** Every row has an entry title without debit. -/
theorem PrelimV2Ready.Valid.c2_free (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ r.ext.debits a i x₀ = [] := by
  refine ⟨r.full.M i, ?_, hr.matched_free a i⟩
  have hm := (hr.ext_valid.entry_account a).matching i
  have e : (OracleDenseAuditG3.entryAccount inp r.st r.ext a).M_acct = r.full.M := by
    show r.ext.entryMatching a = r.full.M
    exact hr.entry_matching a
  rw [e] at hm
  exact hm

/-- **`bErr_strict`**, in the units of the prompt: `N^{1245} b_i ≤ F σ_i(W) / (200 k)`. -/
theorem PrelimV2Ready.Valid.bErr_strict' (hr : r.Valid j₀ V inp) (i : Fin k) :
    (OracleDenseAuditF5.ypow k 1245)⁻¹ * r.st.bErr i ≤
      F_slot k / (200 * k) * inp.mval V i inp.W_slot.toSet := by
  have h := hr.bErr_strict i
  unfold OracleDenseF1Transfer.KtaxF at h
  rw [AF5_Fm_eq] at h
  rw [F_slot_eq]
  calc _ ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := h
    _ = _ := by ring

/-- The audit extension records the anchor's multiplier `K_tax = N^{1245}`. -/
theorem PrelimV2Ready.Valid.K_tax (hr : r.Valid j₀ V inp) :
    r.ext.K_tax = OracleDenseF1Transfer.KtaxF k := hr.ext_stock.2.2.2.2

/-- **The calibration demand** of a fine stock whose calibration failed: row `i`'s distance
`|v_i(Z) - c_i|` between the calibration prefix and its reserve, in entrance-bank units. It is
zero when the calibration passed or did not run. -/
noncomputable def PrelimV2Ready.aux_p (r : PrelimV2Ready n K k) (i : Fin k) : ℝ :=
  match r.cal with
  | some res => if res.passed then 0 else |res.zVal i - r.lay.S.bVal i|
  | none => 0

lemma PrelimV2Ready.aux_p_nonneg (r : PrelimV2Ready n K k) (i : Fin k) : 0 ≤ r.aux_p i := by
  unfold PrelimV2Ready.aux_p
  split
  · split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  · exact le_rfl

/-- **The calibration demand is exact.** For fine stock it is the distance between the reserve and
the calibration prefix in row `i`'s normalized measure. -/
theorem PrelimV2Ready.Valid.aux_p_eq (hr : r.Valid j₀ V inp) (hfine : r.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.cal = some res) (hfail : res.passed = false)
    (i : Fin k) :
    r.aux_p i = |(c2Bank inp r.full.sv).normVal V i res.Z.toSet -
      (c2Bank inp r.full.sv).normVal V i r.lay.S.C0.toSet| := by
  have hcal := hr.cal_fine hfine
  have hmem : res ∈ (r.zHost, r.cal).2 := by
    show res ∈ r.cal
    rw [hres]; rfl
  have hz := ((hcal.2.2 res hmem).2.1) i
  unfold PrelimV2Ready.aux_p
  rw [hres]
  simp only [hfail, Bool.false_eq_true, ↓reduceIte]
  rw [hz, (hr.stock_valid).hbVal i]

end ReadyFacts

end LeanCubic.UpperBound.OracleDensePrelimV2
