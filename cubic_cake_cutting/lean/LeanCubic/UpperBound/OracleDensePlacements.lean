import LeanCubic.UpperBound.OracleDenseC2Prelim
import LeanCubic.UpperBound.OracleDenseProp334
import LeanCubic.UpperBound.OracleEncBotFull
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.CyclePacking
import LeanCubic.UpperBound.LastScale

/-!
# Appendix E at a dense level: placing the foreground pairs and paying at the calibrated exit

At a small held tail whose anchor is not funded, Section F.5 pays from the reserve `C_0`. Its
hand-off `F5Outcome.sharesClose` gives a pool `R ⊔ C_0 ⊔ E` that `C_0` dominates. What the
reserve pays for is a placement of the foreground pairs of the stock (Appendix E). This module
chooses that placement, installs it and pays for it, at every dense level `1 ≤ j ≤ H`, both at
root entrances and in enclosed calls.

## The protocol

The preliminary stage parks the arms of the foreground pairs at the depot
(`OracleDenseC2Prelim`), so we cannot place them before the bases are cut, as Appendix E does.
We place them now. We want every title to keep the value its base was cut for, so each arm that
leaves the depot takes the place of a home backup of its destination, and that backup goes to the
depot (`PairSwap`). A candidate (`SCand`) fixes the two sites of every pair, its orientation, and
the backup that each role displaces.

`runSwap` reads the saved table, the pool, every arm in every row, and every backup in the readers
of its title and of the depot. These readings determine the table of every candidate exactly
(`mdl_eq`). So, we select any candidate whose table predicts progress and has an affordable
matching, install it, and pay a plan certified on its table from the pool
(`OracleDenseProp334.payLayout`). `runSwap_spec` proves that every outcome meets its guarantees,
and that the outcome is a verified return whenever some candidate is selectable.
`runDenseCalibratedExit` wraps it, and `runDenseCalibratedExit_spec` shows that it asks at most
`4/64` of the level budget once `C_w ≥ C_w_e_pl cb L`.

## Why some candidate is selectable

By `PairSwap.table_pairTable`, the table of a candidate is the pair table of Appendix C, with the
pool-unit differences `z_s = (v(P_s) - v(Q_s)) / B` and a background that does not depend on the
orientation. So, the lemmas of Appendices C and E apply.
* In an enclosed call (`enclosed_ready`), the inherited private depot is a common back. Lemma C.1
  picks the fronts (`LastScale.private_depot_placement`). Every deleted front incidence is public,
  so the deletions are a batch that `ActivePublicNotRetained` charges (`enclosedBatch_event`).
* At a root entrance (`root_ready`), the sites of Lemma C.2 (`exists_C2_sites`) give `d_j / 32`
  forcing losses, which are an ordinary batch of the entrance (`rootBatch_event`), or a division.
* The one-piece placement of Section E.4 (`onePiece_ready`) is the candidate that moves one
  outlier to a head and the first backup of that head to the depot. Proposition 3.3.5 selects the
  head. A protected deletion is a level stop (`protected_event`), and `bridge335_root` charges the
  other structural alternatives.

`PairSwap.afford` and `selOK_opCand` bound the shortfall of every candidate, and
`comparable_link` and `fine_link` translate the prepared stock into pool units.
`exit_spec_enclosed`, `exit_spec_root` and `exit_spec_onePiece` combine all of this with the exit.

## What the module leaves to its callers

* *Capacity.* Each title has two home backups, so a placement of several pairs may put at most two
  roles on each title other than the depot (`hcap`). Lemmas C.1 and C.2 do not bound how many
  sites share a title, so this is a hypothesis of `enclosed_ready` and `root_ready`. The one-piece
  placement needs no such hypothesis. Appendix E never meets the question, because it fixes the
  sites before the bases are cut.
* *Fine outliers.* The stock bounds the near arm of a fine pair, but not its outlier. The exits
  take the bound `zmax` on the outlier differences in pool units as a hypothesis, which Section F.4
  provides in the paper.
* *The fine dichotomy at a root entrance.* Its first two branches (a neutral back for a quarter of
  the pairs, and the cycles of Lemma E.1 for a large matching) are not formalized separately.
  Under the capacity hypothesis, the sites of Lemma C.2 serve fine stock at a root entrance as
  well (`exit_spec_root`). The third branch is `exit_spec_onePiece`.
* *Inputs from Section F.5.* The decomposition of the working slot outside the pool into bases,
  parked arms and home backups (`PairSwap.Valid`), the saved shortfall `t₀`, the fraction of the
  pool in `R`, the gain `g₀` of the one-piece placement, and `ScaleConditions` at `d_j` are
  hypotheses.
* The one-piece placement runs inside `runSwap` rather than through
  `OracleDenseProp334.runProp335Calibrated`. Its backups are read exactly, so their error enters
  Proposition 3.3.5 as its error `ρ`.
-/

namespace LeanCubic.UpperBound.OracleDensePlacements

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseProp334
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Charging the alternatives of a dense level -/

section Charging

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- At a dense level the batch threshold of `ordinaryBatchDense` is the heavy cutoff `d_j`. -/
lemma levelCutoff_dense {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    levelCutoff K j = GlobalComplexity.cutoffD K j := by
  unfold levelCutoff
  exact ite_eq_left_iff.mpr fun h => absurd hj h

/-- **A batch at a root entrance is a leaf event.** At a root entrance whose graph has at most
`500 A_{j-1}` incidences, deleting at least `c_ord d_j` of them is an ordinary batch at level
`j` (`ordinaryBatch1` at level `1`, and the first alternative of `ordinaryBatchDense` above). -/
theorem rootBatch_event (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {G'' : BipOpenGraph (Fin k) (Fin k)} {B : Finset (Fin k × Fin k)}
    (hB : B ⊆ inp.G.edges \ G''.edges)
    (hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (B.card : ℝ)) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hsub := embed_sdiff_sub (inp := inp) inp.G G'' B hB
  rcases Nat.lt_or_ge inp.j 2 with hj | hj
  · have h1 : inp.j = 1 := by omega
    rw [h1]
    refine PhaseLeafEvent.ordinaryBatch1 _ hsub ?_
    rw [Finset.card_map, ← h1]
    exact hcard
  · refine PhaseLeafEvent.ordinaryBatchDense _ hj (by omega) hsub ?_ (Or.inl ?_)
    · rw [Finset.card_map, levelCutoff_dense hdense]
      exact hcard
    · rw [embedToPhase_numEdges]
      exact hroot

/-- **A protected deletion stops the level.** Deleting a protected incidence `(i, l)` at the heavy
cutoff `d_j` drops the heavy degree of `i` from `1` to `0`, which is a level stop at `j`. -/
theorem protected_event (hj1 : 1 ≤ inp.j) (hjH : inp.j ≤ GlobalComplexity.levelsH K + 1)
    {G'' : BipOpenGraph (Fin k) (Fin k)} (hsub : G''.edges ⊆ inp.G.edges) {i l : Fin k}
    (hprot : inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i l)
    (hnot : (i, l) ∉ G''.edges) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j with hd
  obtain ⟨hil, hset⟩ := hprot
  have hl : l ∈ (inp.G.neighbors i).filter (fun l' => d ≤ inp.G.titleDeg l') := by
    rw [hset]; exact Finset.mem_singleton_self l
  have hld : d ≤ inp.G.titleDeg l := (Finset.mem_filter.mp hl).2
  have hpre : 0 < GlobalComplexity.heavyDeg inp.G d i := by
    unfold GlobalComplexity.heavyDeg
    refine Finset.card_pos.mpr ⟨l, ?_⟩
    rw [GlobalComplexity.mem_heavyNbrs]
    exact ⟨hil, hld⟩
  have hpost : GlobalComplexity.heavyDeg G'' d i = 0 := by
    unfold GlobalComplexity.heavyDeg
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun l' hl' => ?_)
    rw [GlobalComplexity.mem_heavyNbrs] at hl'
    have hG : (i, l') ∈ inp.G.edges := hsub hl'.1
    have hdeg : d ≤ inp.G.titleDeg l' :=
      hl'.2.trans (BipOpenGraph.titleDeg_le_of_subset hsub l')
    have hmem : l' ∈ (inp.G.neighbors i).filter (fun l' => d ≤ inp.G.titleDeg l') :=
      Finset.mem_filter.mpr ⟨BipOpenGraph.mem_neighbors.mpr hG, hdeg⟩
    rw [hset, Finset.mem_singleton] at hmem
    subst hmem
    exact hnot hl'.1
  refine PhaseLeafEvent.levelStop hj1 hjH ?_
  unfold IsLevelStopStep
  refine Or.inr (Or.inl ⟨inp.inPB i, Or.inr ⟨?_, ?_⟩⟩)
  · rw [OracleEncBotFull.embed_heavyDeg]; exact hpre
  · rw [OracleEncBotFull.embed_heavyDeg]; exact hpost

/-- `⌊d / q⌋ ≤ c` with `q ≤ min(d, 1000)` gives `c_ord d ≤ c`. -/
lemma c_ord_le_of_div {d q c : ℕ} (hq0 : 0 < q) (hqd : q ≤ d) (hq : q ≤ 1000) (h : d / q ≤ c) :
    TK.c_ord_trial * (d : ℝ) ≤ (c : ℝ) := by
  have h2 : (d : ℝ) ≤ 2 * q * (d / q : ℕ) := by
    have hmod := Nat.div_add_mod d q
    have hlt := Nat.mod_lt d hq0
    have hdq1 : 1 ≤ d / q := Nat.div_pos hqd hq0
    have : d ≤ 2 * q * (d / q) := by nlinarith
    exact_mod_cast this
  have h3 : ((d / q : ℕ) : ℝ) ≤ c := by exact_mod_cast h
  have hq1 : (q : ℝ) ≤ 1000 := by exact_mod_cast hq
  have hdq0 : (0 : ℝ) ≤ ((d / q : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold TK.c_ord_trial
  nlinarith

/-- **The bridge of Proposition 3.3.5 at a root entrance.** At heavy cutoff `d_j ≥ 100`, a
protected deletion is a level stop and a deletion of `⌊d_j / 100⌋` incidences is an ordinary
batch, both at level `j`. -/
theorem bridge335_root (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hd : 100 ≤ GlobalComplexity.cutoffD K inp.j) :
    Bridge335 inp (GlobalComplexity.cutoffD K inp.j) := by
  intro G'' hsub _ h
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  refine ⟨inp.j, le_rfl, ?_⟩
  rcases h with ⟨i, l, hprot, hnot⟩ | h
  · exact protected_event hj1 hinp.j_le hsub hprot hnot
  · refine rootBatch_event hinp hdense hroot (B := inp.G.edges \ G''.edges) subset_rfl ?_
    have hcard : inp.G.edges.card - G''.edges.card ≤ (inp.G.edges \ G''.edges).card :=
      Finset.le_card_sdiff _ _
    exact c_ord_le_of_div (by norm_num) hd (by norm_num) (h.trans hcard)

/-- **A batch of active deletions at an enclosed dense call is a leaf event.** Under the
invariant `ActivePublicNotRetained`, every active incidence lies outside the retained components
of level `j - 1`, which is the second alternative of `ordinaryBatchDense` at level `j ≥ 2`. -/
theorem enclosedBatch_event (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hencl : j₀ < inp.j) (hpub : OracleEncBotFull.ActivePublicNotRetained K inp)
    {G'' : BipOpenGraph (Fin k) (Fin k)} {B : Finset (Fin k × Fin k)}
    (hB : B ⊆ inp.activeEdges) (hBG'' : ∀ e ∈ B, e ∉ G''.edges)
    (hcard : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (B.card : ℝ)) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  have hj2 : 2 ≤ inp.j := by have := hinp.j₀_pos; omega
  refine PhaseLeafEvent.ordinaryBatchDense (B.map (Function.Embedding.prodMap inp.inPB inp.inPT))
    hj2 (by omega) ?_ ?_ (Or.inr ?_)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_sdiff]
    have hG : e ∈ inp.G.edges := EnclosedLevelInput.activeEdges_subset inp (hB he)
    refine ⟨(OracleEncBotFull.embed_mem_edges_iff inp.inPB inp.inPT inp.G e.1 e.2).mpr hG,
      fun hG'' => hBG'' e he ?_⟩
    exact (OracleEncBotFull.embed_mem_edges_iff inp.inPB inp.inPT G'' e.1 e.2).mp hG''
  · rw [Finset.card_map, levelCutoff_dense hdense]
    exact hcard
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    exact hpub e (hB he)

end Charging

/-! ## Part 2: Placing the foreground pairs by swapping them with backups -/

/-- The movable pieces: the arm `b` of pair `s` (`inl (s, b)`, `b = 0` is the outlier `P_s`,
`b = 1` the near arm `Q_s`), and the backup `β` of title `t` (`inr (t, β)`). -/
abbrev SPiece (m k : ℕ) := (Fin m × Fin 2) ⊕ (Fin k × Fin 2)

/-- A candidate placement of the pairs: the sites of the two roles of each pair, the
orientation (`e s` puts `P_s` in role `0`), and the backup slot that each role sends from its
site to the depot. -/
structure SCand (m k : ℕ) where
  site : Fin m → Fin 2 → Fin k
  e : Fin m → Bool
  slot : Fin m → Fin 2 → Fin 2

/-- The arm of pair `s` that sits in role `r` under orientation `o` (an involution of `Fin 2`). -/
def orient (o : Bool) (r : Fin 2) : Fin 2 := if o then r else r.rev

lemma orient_orient (o : Bool) (r : Fin 2) : orient o (orient o r) = r := by
  cases o <;> simp [orient]

namespace SCand

variable {m k : ℕ}

/-- A candidate fits the backups: two distinct roles at the same title other than the depot use
distinct backup slots. -/
def Fits (dep : Fin k) (c : SCand m k) : Prop :=
  ∀ x y : Fin m × Fin 2, x ≠ y → c.site x.1 x.2 = c.site y.1 y.2 → c.site x.1 x.2 ≠ dep →
    c.slot x.1 x.2 ≠ c.slot y.1 y.2

/-- The backup `(t, β)` is sent to the depot by some role at `t ≠ dep`. -/
def Used (dep : Fin k) (c : SCand m k) (y : Fin k × Fin 2) : Prop :=
  ∃ x : Fin m × Fin 2, c.site x.1 x.2 = y.1 ∧ y.1 ≠ dep ∧ c.slot x.1 x.2 = y.2

/-- The saved placement: every role at the depot. -/
def saved (dep : Fin k) : SCand m k := ⟨fun _ _ => dep, fun _ => false, fun _ _ => 0⟩

/-- The same sites and slots with every pair in orientation `false`. -/
def flat (c : SCand m k) : SCand m k := ⟨c.site, fun _ => false, c.slot⟩

lemma fits_flat {dep : Fin k} {c : SCand m k} : (flat c).Fits dep ↔ c.Fits dep := Iff.rfl

lemma fits_saved (dep : Fin k) : (saved (m := m) dep).Fits dep := by
  intro x y _ _ h; exact absurd rfl h

end SCand

/-- A placement of the foreground pairs at a small held tail. The pool `run :: others` is the
held chart of the saved account `acct`. Outside the pool, the working slot is covered by the
fixed bases, the arms (at the depot `dep` in the saved placement) and the backups (at their
titles). A candidate is selected at loss threshold `thr` and affordable shortfall `tA`. -/
structure PairSwap (k m : ℕ) where
  hk : 0 < k
  acct : EnclosedAccount k
  run : CakeSlot
  others : List CakeSlot
  base : Fin k → List CakeSlot
  arm : Fin m → Fin 2 → CakeSlot
  bk : Fin k → Fin 2 → CakeSlot
  dep : Fin k
  thr : ℝ
  tA : ℝ

namespace PairSwap

variable {k m : ℕ} (P : PairSwap k m)

/-- The slots of a movable piece. -/
def piece : SPiece m k → List CakeSlot
  | .inl x => [P.arm x.1 x.2]
  | .inr y => [P.bk y.1 y.2]

open Classical in
/-- Owners under a candidate. A fitting candidate puts the arm of pair `s` in role `r` at
`site s r`, and sends every used backup to the depot. Any other candidate keeps the saved
placement. -/
noncomputable def own (c : SCand m k) : SPiece m k → Fin k
  | .inl x => if c.Fits P.dep then c.site x.1 (orient (c.e x.1) x.2) else P.dep
  | .inr y => if c.Fits P.dep ∧ c.Used P.dep y then P.dep else y.1

/-- The pool. -/
def pool : List CakeSlot := P.run :: P.others

/-- Holdings under a candidate. -/
noncomputable def hold (c : SCand m k) : Fin k → List CakeSlot :=
  OracleLastStep2.ownedHold P.base P.piece (P.own c)

/-- The view of the placement as a `Placement` of `OracleDenseProp334`, to reuse its physical
facts. -/
noncomputable def toPl : Placement k 0 (SPiece m k) (SCand m k) where
  hk := P.hk
  acct := P.acct
  run := P.run
  others := P.others
  base := P.base
  piece := P.piece
  own := P.own
  c₀ := SCand.saved P.dep
  probes := Fin.elim0
  thr := fun _ => P.thr
  mdl := fun _ _ _ _ _ _ => 0

lemma toPl_hold (c : SCand m k) : P.toPl.hold c = P.hold c := rfl

lemma own_saved (y : SPiece m k) : P.own (SCand.saved P.dep) y =
    match y with
    | .inl _ => P.dep
    | .inr y => y.1 := by
  classical
  rcases y with x | y
  · simp only [own]
    split_ifs <;> rfl
  · simp only [own]
    rw [ite_eq_right_iff]
    rintro ⟨-, x, h1, h2, -⟩
    exact absurd h1.symm h2

end PairSwap

section Valid

variable {n K k m : ℕ}

/-- Physical validity of a pair placement: that of its `Placement` view. -/
def PairSwap.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) : Prop :=
  P.toPl.Valid V inp

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {P : PairSwap k m}

lemma PairSwap.Valid.cover (h : P.Valid V inp) (c : SCand m k) :
    SlotCover inp.W_slot (P.hold c) P.pool :=
  Placement.Valid.cover h c

lemma PairSwap.Valid.bank_pos (h : P.Valid V inp) (a : Fin k) :
    0 < inp.mval V a (TK.slotListSet P.pool) :=
  Placement.Valid.bank_pos h a

end Valid

/-! ## Part 3: The table of a candidate -/

section Values

variable {k m : ℕ} (P : PairSwap k m)

namespace PairSwap

/-- The indicator difference of role `x`: `+1` at its site, `-1` at the depot. -/
def chi (c : SCand m k) (x : Fin m × Fin 2) (t : Fin k) : ℝ :=
  (if c.site x.1 x.2 = t then 1 else 0) - (if P.dep = t then 1 else 0)

/-- What role `x` changes in a measure: its arm in, its backup out. -/
noncomputable def dval (v : CakeValuation) (c : SCand m k) (x : Fin m × Fin 2) : ℝ :=
  v.val (P.arm x.1 (orient (c.e x.1) x.2)).toSet -
    v.val (P.bk (c.site x.1 x.2) (c.slot x.1 x.2)).toSet

lemma chi_eq_zero_of_dep {c : SCand m k} {x : Fin m × Fin 2} (h : c.site x.1 x.2 = P.dep)
    (t : Fin k) : P.chi c x t = 0 := by
  unfold chi; rw [h]; ring

lemma abs_chi_le (c : SCand m k) (x : Fin m × Fin 2) (t : Fin k) : |P.chi c x t| ≤ 1 := by
  unfold chi; split_ifs <;> norm_num

lemma chi_ne_zero {c : SCand m k} {x : Fin m × Fin 2} {t : Fin k} (h : P.chi c x t ≠ 0) :
    c.site x.1 x.2 = t ∨ P.dep = t := by
  unfold chi at h
  by_contra hno
  push Not at hno
  rw [ite_eq_right hno.1, ite_eq_right hno.2, sub_zero] at h
  exact h rfl

end PairSwap

/-- The orientation as a permutation of `Fin 2`. -/
def orientEquiv (o : Bool) : Fin 2 ≃ Fin 2 where
  toFun := orient o
  invFun := orient o
  left_inv := orient_orient o
  right_inv := orient_orient o

lemma sum_orient (o : Bool) (f : Fin 2 → ℝ) : ∑ r, f (orient o r) = ∑ r, f r :=
  Equiv.sum_comp (orientEquiv o) f

/-- **The values moved by a fitting candidate.** Every role away from the depot brings its arm
to its site and sends its backup to the depot. -/
theorem PairSwap.val_hold_sub {outside : Set ℝ}
    (hv : OracleLastStep2.PiecesValid outside P.base P.piece) (v : CakeValuation)
    {c : SCand m k} (hc : c.Fits P.dep) (t : Fin k) :
    v.val (TK.slotListSet (P.hold c t)) - v.val (TK.slotListSet (P.hold (SCand.saved P.dep) t)) =
      ∑ x : Fin m × Fin 2, P.dval v c x * P.chi c x t := by
  classical
  unfold PairSwap.hold
  rw [val_ownedHold_sub hv, Fintype.sum_sum_type]
  -- the arms
  have harms : ∑ x : Fin m × Fin 2, v.val (TK.slotListSet (P.piece (.inl x))) *
      ((if P.own c (.inl x) = t then 1 else 0) -
        (if P.own (SCand.saved P.dep) (.inl x) = t then 1 else 0)) =
      ∑ x : Fin m × Fin 2, v.val (P.arm x.1 (orient (c.e x.1) x.2)).toSet * P.chi c x t := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sum_orient (c.e s)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : P.own c (.inl (s, orient (c.e s) r)) = c.site s r := by
      simp only [PairSwap.own, ite_eq_left_iff.mpr (fun h => absurd hc h), orient_orient]
    have h2 : P.own (SCand.saved P.dep) (.inl (s, orient (c.e s) r)) = P.dep := by
      rw [P.own_saved]
    simp only [PairSwap.piece, TK.slotListSet_singleton, h1, h2, PairSwap.chi]
  -- the backups
  set moved : Finset (Fin m × Fin 2) := Finset.univ.filter fun x => c.site x.1 x.2 ≠ P.dep
    with hmoved
  set φ : Fin m × Fin 2 → Fin k × Fin 2 := fun x => (c.site x.1 x.2, c.slot x.1 x.2) with hφ
  have hinj : Set.InjOn φ moved := by
    intro x hx y hy hxy
    by_contra hne
    have hs : c.site x.1 x.2 = c.site y.1 y.2 := (Prod.mk.inj hxy).1
    have hsl : c.slot x.1 x.2 = c.slot y.1 y.2 := (Prod.mk.inj hxy).2
    exact hc x y hne hs (Finset.mem_filter.mp hx).2 hsl
  have himg : moved.image φ = Finset.univ.filter fun y => c.Used P.dep y := by
    ext y
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Finset.mem_univ _, x, rfl, (Finset.mem_filter.mp hx).2, rfl⟩
    · rintro ⟨-, x, h1, h2, h3⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; exact h2⟩, ?_⟩
      rw [hφ]
      exact Prod.ext h1 h3
  have hbk : ∑ y : Fin k × Fin 2, v.val (TK.slotListSet (P.piece (.inr y))) *
      ((if P.own c (.inr y) = t then 1 else 0) -
        (if P.own (SCand.saved P.dep) (.inr y) = t then 1 else 0)) =
      ∑ x : Fin m × Fin 2, -(v.val (P.bk (c.site x.1 x.2) (c.slot x.1 x.2)).toSet *
        P.chi c x t) := by
    have hterm : ∀ y : Fin k × Fin 2, v.val (TK.slotListSet (P.piece (.inr y))) *
        ((if P.own c (.inr y) = t then 1 else 0) -
          (if P.own (SCand.saved P.dep) (.inr y) = t then 1 else 0)) =
        if c.Used P.dep y then v.val (P.bk y.1 y.2).toSet *
          ((if P.dep = t then 1 else 0) - (if y.1 = t then 1 else 0)) else 0 := by
      intro y
      rw [P.own_saved]
      simp only [PairSwap.piece, TK.slotListSet_singleton]
      by_cases hu : c.Used P.dep y
      · have hown : P.own c (.inr y) = P.dep := by
          unfold PairSwap.own; exact ite_eq_left ⟨hc, hu⟩
        rw [hown, ite_eq_left hu]
      · have hown : P.own c (.inr y) = y.1 := by
          unfold PairSwap.own; exact ite_eq_right (fun h => hu h.2)
        rw [hown, ite_eq_right hu, sub_self, mul_zero]
    simp only [hterm]
    rw [← Finset.sum_filter, ← himg, Finset.sum_image hinj]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => c.site x.1 x.2 ≠ P.dep)]
    rw [← hmoved]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin m × Fin 2 => ¬ c.site x.1 x.2 ≠ P.dep),
        -(v.val (P.bk (c.site x.1 x.2) (c.slot x.1 x.2)).toSet * P.chi c x t) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : c.site x.1 x.2 = P.dep := not_not.mp (Finset.mem_filter.mp hx).2
      rw [P.chi_eq_zero_of_dep hx' t]; ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hφ, PairSwap.chi]
    ring
  rw [harms, hbk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold PairSwap.dval
  ring

/-- The pair difference `z_s = (v(P_s) - v(Q_s)) / B` in pool units. -/
noncomputable def zP {n K : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (s : Fin m) (a : Fin k) : ℝ :=
  (inp.mval V a (P.arm s 0).toSet - inp.mval V a (P.arm s 1).toSet) /
    inp.mval V a (TK.slotListSet P.pool)

/-- The table of a candidate in pool units, on the entrance graph. -/
noncomputable def PairSwap.table {n K : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (c : SCand m k) (a t : Fin k) : ℝ :=
  gTable V inp (P.hold c) a t / inp.mval V a (TK.slotListSet P.pool)

/-- Flipping the orientation of a pair swaps its two arms between its roles. -/
lemma sum_orient_diff (o : Bool) (f g : Fin 2 → ℝ) :
    ∑ r, (f (orient o r) - f (orient false r)) * g r =
      if o then (f 0 - f 1) * (g 0 - g 1) else 0 := by
  have hr0 : (0 : Fin 2).rev = 1 := rfl
  have hr1 : (1 : Fin 2).rev = 0 := rfl
  rw [Fin.sum_univ_two]
  cases o
  · simp only [orient, Bool.false_eq_true, ite_false, sub_self, zero_mul, add_zero]
  · simp only [orient, Bool.false_eq_true, ite_false, ite_true, hr0, hr1]
    ring

/-- The orientation changes the values by the pair differences only. -/
lemma PairSwap.sum_dval_sub (v : CakeValuation) (c : SCand m k) (t : Fin k) :
    ∑ x : Fin m × Fin 2, P.dval v c x * P.chi c x t -
        ∑ x : Fin m × Fin 2, P.dval v (SCand.flat c) x * P.chi (SCand.flat c) x t =
      ∑ s : Fin m, if c.e s then (v.val (P.arm s 0).toSet - v.val (P.arm s 1).toSet) *
        ((if c.site s 0 = t then 1 else 0) - (if c.site s 1 = t then 1 else 0)) else 0 := by
  have hchi : ∀ x, P.chi (SCand.flat c) x t = P.chi c x t := fun _ => rfl
  have hd : ∀ x, P.dval v c x * P.chi c x t - P.dval v (SCand.flat c) x * P.chi c x t =
      (v.val (P.arm x.1 (orient (c.e x.1) x.2)).toSet -
        v.val (P.arm x.1 (orient false x.2)).toSet) * P.chi c x t := by
    intro x
    have h1 : P.dval v (SCand.flat c) x = v.val (P.arm x.1 (orient false x.2)).toSet -
        v.val (P.bk (c.site x.1 x.2) (c.slot x.1 x.2)).toSet := rfl
    rw [h1]; unfold PairSwap.dval; ring
  simp only [hchi]
  rw [← Finset.sum_sub_distrib]
  simp only [hd]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_orient_diff (c.e s) (fun r => v.val (P.arm s r).toSet) (fun r => P.chi c (s, r) t)]
  have hg : ∀ r : Fin 2, P.chi c (s, r) t =
      (if c.site s r = t then 1 else 0) - (if P.dep = t then 1 else 0) := fun _ => rfl
  rw [hg 0, hg 1]
  split_ifs <;> ring

end Values

section TableForm

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {P : PairSwap k m}

/-- **The pair-table form.** On the entrance graph, the table of a fitting candidate is the
table of its orientation-`false` version plus the flips of the pairs with `e s`, each moving the
pool-unit difference `z_s` from `site s 1` to `site s 0`. This is the table of Lemmas C.1, C.2
and E.1, with a background that does not depend on the orientation. -/
theorem PairSwap.table_pairTable (hP : P.Valid V inp) {c : SCand m k} (hc : c.Fits P.dep)
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    P.table V inp c a t = pairTable (P.table V inp (SCand.flat c)) (zP P V inp)
      (fun s => c.site s 0) (fun s => c.site s 1) c.e a t := by
  have hB := hP.bank_pos a
  have h1 := P.val_hold_sub hP.pieces (V (inp.reader a)) hc t
  have h2 := P.val_hold_sub hP.pieces (V (inp.reader a)) (SCand.fits_flat.mpr hc) t
  have h3 := P.sum_dval_sub (V (inp.reader a)) c t
  unfold pairTable PairSwap.table gTable
  rw [ite_eq_left hat, ite_eq_left hat]
  simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval] at hB ⊢
  have hsum : ∑ s : Fin m, (if c.e s then
        (if t = c.site s 0 then zP P V inp s a else 0) -
          (if t = c.site s 1 then zP P V inp s a else 0) else 0) =
      (∑ s : Fin m, if c.e s then ((V (inp.reader a)).val (P.arm s 0).toSet -
          (V (inp.reader a)).val (P.arm s 1).toSet) *
        ((if c.site s 0 = t then 1 else 0) - (if c.site s 1 = t then 1 else 0)) else 0) /
        (V (inp.reader a)).val (TK.slotListSet P.pool) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold zP EnclosedLevelInput.mval
    by_cases he : c.e s
    · rw [ite_eq_left he, ite_eq_left he]
      have e0 : (t = c.site s 0) ↔ (c.site s 0 = t) := eq_comm
      have e1 : (t = c.site s 1) ↔ (c.site s 1 = t) := eq_comm
      by_cases h0 : c.site s 0 = t <;> by_cases h1 : c.site s 1 = t
      · rw [ite_eq_left (e0.mpr h0), ite_eq_left (e1.mpr h1), ite_eq_left h0, ite_eq_left h1]
        ring
      · rw [ite_eq_left (e0.mpr h0), ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_left h0,
          ite_eq_right h1]
        ring
      · rw [ite_eq_right (fun h => h0 (e0.mp h)), ite_eq_left (e1.mpr h1), ite_eq_right h0,
          ite_eq_left h1]
        ring
      · rw [ite_eq_right (fun h => h0 (e0.mp h)), ite_eq_right (fun h => h1 (e1.mp h)),
          ite_eq_right h0, ite_eq_right h1]
        ring
    · rw [ite_eq_right he, ite_eq_right he, zero_div]
  rw [hsum, ← h3]
  field_simp
  linarith

end TableForm

/-! ## Part 4: The protocol -/

section Read

variable {n K k m : ℕ}

/-- Read every arm in every row. -/
noncomputable def readArms (inp : EnclosedLevelInput n K k) (P : PairSwap k m) :
    RWTree n (Fin m → Fin 2 → Fin k → ℝ) :=
  runFin m fun s => runFin 2 fun b => readBank inp [P.arm s b]

lemma readArms_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) :
    RWTree.Spec V (fun pa => ∀ s b a, pa s b a = inp.mval V a (P.arm s b).toSet)
      (m * (2 * k)) (readArms inp P) := by
  have hinner : ∀ s : Fin m, RWTree.Spec V
      (fun f : Fin 2 → Fin k → ℝ => ∀ b a, f b a = inp.mval V a (P.arm s b).toSet) (2 * k)
      (runFin 2 fun b => readBank inp [P.arm s b]) := by
    intro s
    have h := spec_runFin 2 (fun b (g : Fin k → ℝ) => ∀ a, g a = inp.mval V a
        (TK.slotListSet [P.arm s b])) (fun b => [P.arm s b].length * k)
      (fun b => readBank inp [P.arm s b]) fun b => readBank_spec V inp (pwDisj_singleton _)
    have hsum : ∑ b : Fin 2, [P.arm s b].length * k = 2 * k := by simp
    rw [hsum] at h
    refine h.mono_post fun f hf b a => ?_
    rw [hf b a, TK.slotListSet_singleton]
  have h := spec_runFin m (fun s (f : Fin 2 → Fin k → ℝ) => ∀ b a,
      f b a = inp.mval V a (P.arm s b).toSet) (fun _ => 2 * k)
    (fun s => runFin 2 fun b => readBank inp [P.arm s b]) hinner
  have hsum : ∑ _s : Fin m, 2 * k = m * (2 * k) := by simp
  rw [hsum] at h
  exact h.mono_post fun f hf s b a => hf s b a

/-- The rows that read a backup of title `t`: the incoming readers of `t` and of the depot. -/
noncomputable def bkRows (inp : EnclosedLevelInput n K k) (t dep : Fin k) : Finset (Fin n) :=
  (inp.G.readers t ∪ inp.G.readers dep).image inp.reader

/-- Read every backup in the readers of its title and of the depot. -/
noncomputable def readBks (inp : EnclosedLevelInput n K k) (P : PairSwap k m) :
    RWTree n (Fin k → Fin 2 → Fin k → ℝ) :=
  (runFin k fun t => runFin 2 fun β =>
      TK.evalSlotListOnFinset [P.bk t β] (bkRows inp t P.dep)).map
    fun obs t β a => obs t β (inp.reader a)

/-- Queries of `readBks`. -/
noncomputable def bkCost (inp : EnclosedLevelInput n K k) (dep : Fin k) : ℕ :=
  ∑ t, 2 * (bkRows inp t dep).card

lemma readBks_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) :
    RWTree.Spec V (fun pb => ∀ t β a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) →
        pb t β a = inp.mval V a (P.bk t β).toSet)
      (bkCost inp P.dep) (readBks inp P) := by
  have hinner : ∀ t : Fin k, RWTree.Spec V
      (fun f : Fin 2 → Fin n → ℝ => ∀ β, ∀ r ∈ bkRows inp t P.dep, f β r = (V r).val (P.bk t β).toSet)
      (2 * (bkRows inp t P.dep).card)
      (runFin 2 fun β => TK.evalSlotListOnFinset [P.bk t β] (bkRows inp t P.dep)) := by
    intro t
    have h := spec_runFin 2 (fun β (g : Fin n → ℝ) => ∀ r ∈ bkRows inp t P.dep,
        g r = ([P.bk t β].map fun S => (V r).val S.toSet).sum)
      (fun β => [P.bk t β].length * (bkRows inp t P.dep).card)
      (fun β => TK.evalSlotListOnFinset [P.bk t β] (bkRows inp t P.dep))
      fun β => TK.evalSlotListOnFinset_spec V [P.bk t β] _
    have hsum : ∑ β : Fin 2, [P.bk t β].length * (bkRows inp t P.dep).card =
        2 * (bkRows inp t P.dep).card := by simp
    rw [hsum] at h
    refine h.mono_post fun f hf β r hr => ?_
    rw [hf β r hr]
    simp
  have h := spec_runFin k (fun t (f : Fin 2 → Fin n → ℝ) => ∀ β, ∀ r ∈ bkRows inp t P.dep,
      f β r = (V r).val (P.bk t β).toSet) (fun t => 2 * (bkRows inp t P.dep).card)
    (fun t => runFin 2 fun β => TK.evalSlotListOnFinset [P.bk t β] (bkRows inp t P.dep)) hinner
  unfold readBks bkCost
  refine h.map fun obs hobs t β a ha => ?_
  have hr : inp.reader a ∈ bkRows inp t P.dep := by
    unfold bkRows
    refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
    rcases ha with ha | ha
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ ha
  rw [hobs t β _ hr]
  rfl

end Read

section Runner

variable {n K k m : ℕ}

open Classical in
/-- The model table of a candidate in pool units, from the saved table `T₀`, the pool values,
the arm readings `pa` and the backup readings `pb`: the saved table plus, for a fitting candidate,
what each role away from the depot moves. -/
noncomputable def mdl (inp : EnclosedLevelInput n K k) (P : PairSwap k m)
    (T₀ : Fin k → Fin k → ℝ) (bank : Fin k → ℝ) (pa : Fin m → Fin 2 → Fin k → ℝ)
    (pb : Fin k → Fin 2 → Fin k → ℝ) (c : SCand m k) (a t : Fin k) : ℝ :=
  if (a, t) ∈ inp.G.edges then
    (T₀ a t + if c.Fits P.dep then
      ∑ x : Fin m × Fin 2, (pa x.1 (orient (c.e x.1) x.2) a -
        pb (c.site x.1 x.2) (c.slot x.1 x.2) a) * P.chi c x t else 0) / bank a
  else 0

/-- A candidate is selected when its table predicts progress at the threshold `thr` and has a
perfect matching of shortfall at most `tA`. -/
def SelOK (inp : EnclosedLevelInput n K k) (hM : inp.G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (thr tA : ℝ) : Prop :=
  ModelOK inp hM T thr ∧ ∃ M₀, inp.G.IsPerfectMatching M₀ ∧ ∀ a, inp.G.rowShortfall T M₀ a ≤ tA

/-- The layout of a candidate with recorded pool values. -/
noncomputable def PairSwap.layout (P : PairSwap k m) (c : SCand m k) (bank : Fin k → ℝ) (rr : ℝ) :
    PayLayout k :=
  ⟨P.hk, P.acct, P.hold c, P.run, P.others, bank, rr⟩

open Classical in
/-- **Placing the foreground pairs and paying for the placement.** Read the saved table, the
pool, every arm in every row and every backup in the readers of its title and of the depot.
Select a candidate whose (exact) table predicts progress and is affordable, swap its arms with
the backups of their sites, and pay a plan certified on its table from the pool. -/
noncomputable def runSwap (inp : EnclosedLevelInput n K k) (P : PairSwap k m) :
    RWTree n (PlOutcome k) :=
  (readHold inp (P.hold (SCand.saved P.dep))).bind fun T₀ =>
  (readBank inp P.pool).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) P.run).bind fun rr =>
  (readArms inp P).bind fun pa =>
  (readBks inp P).bind fun pb =>
    if hM : inp.G.perfectMatchings.Nonempty then
      if hsel : ∃ c, SelOK inp hM (mdl inp P T₀ bank pa pb c) P.thr P.tA then
        if hpl : ypow k 40 * bank inp.r_ref ≤ rr ∧ ∃ pl : LPlan k, LCert inp bank pl ∧
            pl.sc = fun a b => mdl inp P T₀ bank pa pb (Classical.choose hsel) a b * bank a then
          (payLayout inp (P.layout (Classical.choose hsel) bank rr)
            (Classical.choose hpl.2)).map PlOutcome.done
        else .pure .declined
      else .pure .declined
    else .pure .declined

/-- Queries of a layout payment from the pool. -/
noncomputable def PairSwap.payQ (inp : EnclosedLevelInput n K k) (P : PairSwap k m) : ℕ :=
  1 + (P.others.length + 1) + 3 * k + 2 * k * (P.others.length + 1) + (k + inp.activeEdges.card)

/-- Queries of `runSwap`. -/
noncomputable def PairSwap.cost (inp : EnclosedLevelInput n K k) (P : PairSwap k m) : ℕ :=
  readCost inp (P.hold (SCand.saved P.dep)) + (P.pool.length * k + (1 + (m * (2 * k) +
    (bkCost inp P.dep + P.payQ inp))))

end Runner

section RunnerSpec

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- A candidate that does not fit keeps the saved holdings. -/
lemma PairSwap.hold_of_not_fits {c : SCand m k} (hc : ¬ c.Fits P.dep) :
    P.hold c = P.hold (SCand.saved P.dep) := by
  classical
  unfold PairSwap.hold
  congr 1
  funext y
  rw [P.own_saved]
  rcases y with x | y
  · simp only [PairSwap.own]; rw [ite_eq_right hc]
  · simp only [PairSwap.own]; rw [ite_eq_right (fun h => hc h.1)]

/-- **The model is exact.** With correct readings, the model table of every candidate is its
table in pool units. -/
theorem mdl_eq (hP : P.Valid V inp) {pa : Fin m → Fin 2 → Fin k → ℝ}
    {pb : Fin k → Fin 2 → Fin k → ℝ}
    (hpa : ∀ s b a, pa s b a = inp.mval V a (P.arm s b).toSet)
    (hpb : ∀ t β a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) →
      pb t β a = inp.mval V a (P.bk t β).toSet) (c : SCand m k) :
    mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
      (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c = P.table V inp c := by
  classical
  funext a t
  unfold mdl PairSwap.table gTable
  by_cases hat : (a, t) ∈ inp.G.edges
  · rw [ite_eq_left hat, ite_eq_left hat, ite_eq_left hat]
    congr 1
    by_cases hc : c.Fits P.dep
    · rw [ite_eq_left hc]
      have h1 := P.val_hold_sub hP.pieces (V (inp.reader a)) hc t
      have hsum : ∑ x : Fin m × Fin 2, (pa x.1 (orient (c.e x.1) x.2) a -
          pb (c.site x.1 x.2) (c.slot x.1 x.2) a) * P.chi c x t =
          ∑ x : Fin m × Fin 2, P.dval (V (inp.reader a)) c x * P.chi c x t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hchi : P.chi c x t = 0
        · rw [hchi, mul_zero, mul_zero]
        · have hrd : a ∈ inp.G.readers (c.site x.1 x.2) ∨ a ∈ inp.G.readers P.dep := by
            rcases P.chi_ne_zero hchi with h | h
            · left; rw [h]; exact BipOpenGraph.mem_readers.mpr hat
            · right; rw [h]; exact BipOpenGraph.mem_readers.mpr hat
          rw [hpa, hpb _ _ _ hrd]
          rfl
      rw [hsum, ← h1]
      simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval]
      ring
    · rw [ite_eq_right hc, add_zero, P.hold_of_not_fits hc]
  · rw [ite_eq_right hat, ite_eq_right hat, zero_div]

/-- Validity of the layout of a candidate. -/
lemma PairSwap.layout_valid (hP : P.Valid V inp) (c : SCand m k) {rr : ℝ}
    (hrr : rr = inp.mval V inp.r_ref P.run.toSet)
    (hfrac : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet P.pool) ≤ rr) :
    (P.layout c (fun a => inp.mval V a (TK.slotListSet P.pool)) rr).Valid V inp :=
  ⟨hP.acct_valid, hP.acct_pos, hP.pool_pw, hP.pool_set, hP.cover c, fun _ => rfl, hrr, hfrac⟩

/-- **The placement returns a valid outcome, and pays when a good candidate exists.** Every
outcome meets its guarantees. If the reference row holds `N^{-40}` of the pool in `run`, the
threshold exceeds the payment floor, `8 k² t_A ≤ 1`, and some candidate's table predicts progress
with a perfect matching of shortfall at most `t_A`, the outcome is a verified return. -/
theorem runSwap_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hP : P.Valid V inp) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        (ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet P.pool) ≤
            inp.mval V inp.r_ref P.run.toSet →
          (k : ℝ) * ypow k 2000 ≤ P.thr → 0 ≤ P.tA → 8 * (k : ℝ) ^ 2 * P.tA ≤ 1 →
          (∀ hM : inp.G.perfectMatchings.Nonempty, ∃ c, SelOK inp hM (P.table V inp c) P.thr P.tA) →
          ∃ out, o = .done out))
      (P.cost inp) (runSwap inp P) := by
  classical
  have hcov0 := hP.cover (SCand.saved P.dep)
  unfold runSwap PairSwap.cost
  refine (readHold_spec V inp (fun t => hcov0.grants_pw t)).bind fun T₀ hT₀ => ?_
  refine (readBank_spec V inp hP.pool_pw).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ P.run).bind fun rr hrr => ?_
  refine (readArms_spec V inp P).bind fun pa hpa => ?_
  refine (readBks_spec V inp P).bind (q₂ := P.payQ inp) fun pb hpb => ?_
  have hbank' : bank = fun a => inp.mval V a (TK.slotListSet P.pool) := funext hbank
  subst hT₀ hbank'
  have hmdl := mdl_eq hP hpa hpb
  have hrr' : rr = inp.mval V inp.r_ref P.run.toSet := hrr
  by_cases hM : inp.G.perfectMatchings.Nonempty
  · rw [dite_eq_left hM]
    by_cases hsel : ∃ c, SelOK inp hM (mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
        (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c) P.thr P.tA
    · rw [dite_eq_left hsel]
      set c := Classical.choose hsel with hc
      by_cases hpl : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet P.pool) ≤ rr ∧
          ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet P.pool)) pl ∧
            pl.sc = fun a b => mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
              (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c a b *
                inp.mval V a (TK.slotListSet P.pool)
      · rw [dite_eq_left hpl]
        obtain ⟨hcert, hsc⟩ := Classical.choose_spec hpl.2
        have hL := P.layout_valid hP c hrr' hpl.1
        have hscOK : ScOK V inp (P.layout c (fun a => inp.mval V a (TK.slotListSet P.pool)) rr)
            (Classical.choose hpl.2) := by
          intro a b hab
          rw [hsc]
          show mdl inp P _ _ pa pb c a b * _ = inp.score V (P.hold c) a b
          rw [hmdl c]
          unfold PairSwap.table gTable
          rw [ite_eq_left hab]
          have hB := hP.bank_pos a
          field_simp
        refine RWTree.Spec.map (payLayout_spec C_w hCw hinp hdense hL hscOK hcert)
          fun out hout => ⟨hout, fun _ _ _ _ _ => ⟨out, rfl⟩⟩
      · rw [dite_eq_right hpl]
        refine .pure ⟨trivial, fun hfrac hthr htA0 htA hex => ?_⟩
        exfalso
        apply hpl
        refine ⟨by rw [hrr']; exact hfrac, ?_⟩
        have hcs : SelOK inp hM (P.table V inp c) P.thr P.tA := by
          have := Classical.choose_spec hsel
          rw [← hc, hmdl c] at this
          exact this
        obtain ⟨⟨hfew, hprog⟩, M₀, hM₀, hshort⟩ := hcs
        set G'' := keptGraph inp hM (P.table V inp c) P.thr with hG''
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
        have hsc_eq : (fun a l => (fun a b => mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
            (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c a b *
              inp.mval V a (TK.slotListSet P.pool)) a l /
              (fun a => inp.mval V a (TK.slotListSet P.pool)) a) = P.table V inp c := by
          funext a l
          have hB := hP.bank_pos a
          simp only
          rw [hmdl c]
          field_simp
        have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
            (OracleDensePrelim.perfectMatchings_nonempty hinp)
            (fun a l => (fun a b => mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
              (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c a b *
                inp.mval V a (TK.slotListSet P.pool)) a l /
              (fun a => inp.mval V a (TK.slotListSet P.pool)) a) P.thr i l := by
          intro i l hil
          rw [hsc_eq]
          obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
          by_contra hno
          exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
        have hshort' : ∀ a, inp.G.rowShortfall
            (fun a l => (fun a b => mdl inp P (gTable V inp (P.hold (SCand.saved P.dep)))
              (fun a => inp.mval V a (TK.slotListSet P.pool)) pa pb c a b *
                inp.mval V a (TK.slotListSet P.pool)) a l /
              (fun a => inp.mval V a (TK.slotListSet P.pool)) a) M₀ a ≤ P.tA := by
          intro a; rw [hsc_eq]; exact hshort a
        have hprog' : Progress inp ⟨inp.G.edges \ D⟩ := by rw [hGD]; exact hprog
        obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp Finset.sdiff_subset hDne hthr hloss hM₀
          htA0 htA hshort' hprog'
        exact ⟨pl, hcert, hsc⟩
    · rw [dite_eq_right hsel]
      refine .pure ⟨trivial, fun _ _ _ _ hex => ?_⟩
      exfalso
      obtain ⟨c, hc⟩ := hex hM
      exact hsel ⟨c, by rw [hmdl c]; exact hc⟩
  · rw [dite_eq_right hM]
    exact .pure ⟨trivial, fun _ _ _ _ _ => absurd (OracleDensePrelim.perfectMatchings_nonempty hinp) hM⟩

end RunnerSpec

/-! ## Part 5: Tables that agree on the graph, affordability, and progress -/

section Congr

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

lemma matchingScore_congr {G : BipOpenGraph (Fin k) (Fin k)} {A B : Fin k → Fin k → ℝ}
    (h : ∀ a t, (a, t) ∈ G.edges → A a t = B a t) {M : Fin k ≃ Fin k}
    (hM : M ∈ G.perfectMatchings) :
    BipOpenGraph.matchingScore A M = BipOpenGraph.matchingScore B M := by
  unfold BipOpenGraph.matchingScore
  exact Finset.sum_congr rfl fun i _ => h i (M i) ((BipOpenGraph.mem_perfectMatchings.mp hM) i)

lemma hasForcingLoss_congr {G : BipOpenGraph (Fin k) (Fin k)} (hM : G.perfectMatchings.Nonempty)
    {A B : Fin k → Fin k → ℝ} (h : ∀ a t, (a, t) ∈ G.edges → A a t = B a t) (thr : ℝ)
    (i l : Fin k) :
    G.HasForcingLossAtLeast hM A thr i l ↔ G.HasForcingLossAtLeast hM B thr i l := by
  have hmax : G.maxMatchingScore hM A = G.maxMatchingScore hM B := by
    unfold BipOpenGraph.maxMatchingScore
    exact Finset.sup'_congr hM rfl fun M hM' => matchingScore_congr h hM'
  unfold BipOpenGraph.HasForcingLossAtLeast
  rw [hmax]
  constructor
  · intro H M hMt
    rw [← matchingScore_congr h (BipOpenGraph.mem_matchingsThrough.mp hMt).1]
    exact H M hMt
  · intro H M hMt
    rw [matchingScore_congr h (BipOpenGraph.mem_matchingsThrough.mp hMt).1]
    exact H M hMt

lemma keptGraph_congr (hM : inp.G.perfectMatchings.Nonempty) {A B : Fin k → Fin k → ℝ}
    (h : ∀ a t, (a, t) ∈ inp.G.edges → A a t = B a t) (thr : ℝ) :
    keptGraph inp hM A thr = keptGraph inp hM B thr := by
  refine bip_eq (Finset.ext fun e => ?_)
  unfold keptGraph
  rw [BipOpenGraph.mem_retainedGraph_edges, BipOpenGraph.mem_retainedGraph_edges]
  exact and_congr_right fun _ => not_congr (hasForcingLoss_congr hM h thr e.1 e.2)

lemma rowShortfall_congr {G : BipOpenGraph (Fin k) (Fin k)} {A B : Fin k → Fin k → ℝ}
    (h : ∀ a t, (a, t) ∈ G.edges → A a t = B a t) {M : Fin k ≃ Fin k}
    (hM : G.IsPerfectMatching M) (a : Fin k) :
    G.rowShortfall A M a = G.rowShortfall B M a := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun l hl => ?_
    rw [h a l (BipOpenGraph.mem_neighbors.mp hl), h a (M a) (hM a)]
  · rfl

lemma selOK_congr (hM : inp.G.perfectMatchings.Nonempty) {A B : Fin k → Fin k → ℝ}
    (h : ∀ a t, (a, t) ∈ inp.G.edges → A a t = B a t) {thr tA : ℝ} (hA : SelOK inp hM A thr tA) :
    SelOK inp hM B thr tA := by
  obtain ⟨hmod, M₀, hM₀, hs⟩ := hA
  refine ⟨?_, M₀, hM₀, fun a => ?_⟩
  · unfold ModelOK at hmod ⊢
    rw [← keptGraph_congr hM h thr]
    exact hmod
  · rw [← rowShortfall_congr h hM₀ a]
    exact hs a

end Congr

section Progress

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Edges of forcing loss at least `thr` leave the kept graph. -/
lemma not_mem_kept (hM : inp.G.perfectMatchings.Nonempty) {T : Fin k → Fin k → ℝ} {thr : ℝ}
    {e : Fin k × Fin k} (he : inp.G.HasForcingLossAtLeast hM T thr e.1 e.2) :
    e ∉ (keptGraph inp hM T thr).edges := by
  unfold keptGraph
  rw [BipOpenGraph.mem_retainedGraph_edges]
  exact fun h => h.2 he

/-- **A charged batch of forcing losses predicts progress.** -/
lemma modelOK_of_batch (hM : inp.G.perfectMatchings.Nonempty) {T : Fin k → Fin k → ℝ}
    {thr : ℝ} {B : Finset (Fin k × Fin k)} (hBG : B ⊆ inp.G.edges) (hBne : B.Nonempty)
    (hloss : ∀ e ∈ B, inp.G.HasForcingLossAtLeast hM T thr e.1 e.2)
    (hev : ∀ G'' : BipOpenGraph (Fin k) (Fin k), G''.edges ⊆ inp.G.edges →
      (∀ e ∈ B, e ∉ G''.edges) →
      ∃ j', j' ≤ inp.j ∧ PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' j') :
    ModelOK inp hM T thr := by
  have hout : ∀ e ∈ B, e ∉ (keptGraph inp hM T thr).edges := fun e he =>
    not_mem_kept hM (hloss e he)
  obtain ⟨e, he⟩ := hBne
  refine modelOK_of_event hM (fun heq => hout e he ?_) (hev _ (keptGraph_sub hM T thr) hout)
  rw [heq]; exact hBG he

/-- **A divided graph above the kept graph predicts progress.** -/
lemma modelOK_of_division (hinp : inp.Valid j₀ V) (hM : inp.G.perfectMatchings.Nonempty)
    {T : Fin k → Fin k → ℝ} {thr : ℝ} {G₁ : BipOpenGraph (Fin k) (Fin k)} (hdiv : G₁.HasDivision)
    (hsub : (keptGraph inp hM T thr).edges ⊆ G₁.edges) :
    ModelOK inp hM T thr := by
  refine modelOK_of_split hinp hM fun helem => ?_
  exact hdiv.not_connected (helem.1.mono (BipOpenGraph.toSimpleGraph_mono hsub))

end Progress

section Afford

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {P : PairSwap k m}

/-- What the stock guarantees about the arms and the backups, in pool units: every pair
difference is at most `zmax`, and every backup is within `ebk` of every near arm in the readers
of its title and of the depot. -/
structure SwapBounds (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) (zmax ebk : ℝ) : Prop where
  arm : ∀ s a, |inp.mval V a (P.arm s 0).toSet - inp.mval V a (P.arm s 1).toSet| ≤
    zmax * inp.mval V a (TK.slotListSet P.pool)
  bk : ∀ t β a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) → ∀ s,
    |inp.mval V a (P.bk t β).toSet - inp.mval V a (P.arm s 1).toSet| ≤
      ebk * inp.mval V a (TK.slotListSet P.pool)

/-- Every candidate moves each entry by at most `2 m (zmax + ebk)` pool units. -/
theorem PairSwap.table_close (hP : P.Valid V inp) {zmax ebk : ℝ}
    (hb : SwapBounds V inp P zmax ebk) (hz0 : 0 ≤ zmax) (he0 : 0 ≤ ebk) (c : SCand m k)
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    |P.table V inp (SCand.saved P.dep) a t - P.table V inp c a t| ≤ 2 * m * (zmax + ebk) := by
  classical
  have hB := hP.bank_pos a
  set B := inp.mval V a (TK.slotListSet P.pool) with hBdef
  unfold PairSwap.table gTable
  rw [ite_eq_left hat, ite_eq_left hat, ← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  by_cases hc : c.Fits P.dep
  · have h1 := P.val_hold_sub hP.pieces (V (inp.reader a)) hc t
    have hx : ∀ x : Fin m × Fin 2, |P.dval (V (inp.reader a)) c x * P.chi c x t| ≤
        (zmax + ebk) * B := by
      intro x
      by_cases hchi : P.chi c x t = 0
      · rw [hchi, mul_zero, abs_zero]; positivity
      · have hrd : a ∈ inp.G.readers (c.site x.1 x.2) ∨ a ∈ inp.G.readers P.dep := by
          rcases P.chi_ne_zero hchi with h | h
          · left; rw [h]; exact BipOpenGraph.mem_readers.mpr hat
          · right; rw [h]; exact BipOpenGraph.mem_readers.mpr hat
        rw [abs_mul]
        have hc1 := P.abs_chi_le c x t
        have hd : |P.dval (V (inp.reader a)) c x| ≤ (zmax + ebk) * B := by
          unfold PairSwap.dval
          have e1 : |(V (inp.reader a)).val (P.arm x.1 (orient (c.e x.1) x.2)).toSet -
              (V (inp.reader a)).val (P.arm x.1 1).toSet| ≤ zmax * B := by
            rcases OracleDenseC2Prelim.fin2_cases (orient (c.e x.1) x.2) with h0 | h0
            · rw [h0]; exact hb.arm x.1 a
            · rw [h0, sub_self, abs_zero]; positivity
          have e2 := hb.bk (c.site x.1 x.2) (c.slot x.1 x.2) a hrd x.1
          simp only [EnclosedLevelInput.mval] at e1 e2 hBdef
          rw [abs_sub_comm] at e2
          calc _ = |((V (inp.reader a)).val (P.arm x.1 (orient (c.e x.1) x.2)).toSet -
                  (V (inp.reader a)).val (P.arm x.1 1).toSet) +
                ((V (inp.reader a)).val (P.arm x.1 1).toSet -
                  (V (inp.reader a)).val (P.bk (c.site x.1 x.2) (c.slot x.1 x.2)).toSet)| := by
                ring_nf
            _ ≤ _ := abs_add_le _ _
            _ ≤ zmax * B + ebk * B := add_le_add e1 e2
            _ = (zmax + ebk) * B := by ring
        have hnn : 0 ≤ (zmax + ebk) * B := by positivity
        calc |P.dval (V (inp.reader a)) c x| * |P.chi c x t| ≤ (zmax + ebk) * B * 1 :=
              mul_le_mul hd hc1 (abs_nonneg _) hnn
          _ = (zmax + ebk) * B := by ring
    have hsum : |∑ x : Fin m × Fin 2, P.dval (V (inp.reader a)) c x * P.chi c x t| ≤
        2 * m * (zmax + ebk) * B := by
      calc _ ≤ ∑ x : Fin m × Fin 2, |P.dval (V (inp.reader a)) c x * P.chi c x t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Fin m × Fin 2, (zmax + ebk) * B := Finset.sum_le_sum fun x _ => hx x
        _ = 2 * m * (zmax + ebk) * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval] at h1 hsum ⊢
    have : (inp.A_mod a t + (V (inp.reader a)).val (TK.slotListSet (P.hold c t))) -
        (inp.A_mod a t + (V (inp.reader a)).val (TK.slotListSet (P.hold (SCand.saved P.dep) t))) =
        ∑ x : Fin m × Fin 2, P.dval (V (inp.reader a)) c x * P.chi c x t := by
      rw [← h1]; ring
    rw [abs_sub_comm, this]
    exact hsum
  · rw [P.hold_of_not_fits hc, sub_self, abs_zero]
    have : 0 ≤ 2 * (m : ℝ) * (zmax + ebk) := by positivity
    nlinarith

/-- **Every candidate is affordable.** If the saved table has a perfect matching of shortfall at
most `t₀` in pool units, so does every candidate's table, up to `4 m (zmax + ebk)`. -/
theorem PairSwap.afford (hP : P.Valid V inp) {zmax ebk : ℝ} (hb : SwapBounds V inp P zmax ebk)
    (hz0 : 0 ≤ zmax) (he0 : 0 ≤ ebk) {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀)
    {t₀ : ℝ} (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (c : SCand m k) (a : Fin k) :
    inp.G.rowShortfall (P.table V inp c) M₀ a ≤ t₀ + 4 * m * (zmax + ebk) := by
  have h := rowShortfall_le_of_close (fun a t hat => P.table_close hP hb hz0 he0 c hat) hM₀ a
  linarith [ht₀ a]

end Afford

/-! ## Part 6: Placements that make progress (Appendices C.1, C.2, E.2 and E.4) -/

section Slots

variable {m k : ℕ}

/-- A numbering of the roles. -/
def roleNum (x : Fin m × Fin 2) : ℕ := x.1.val * 2 + x.2.val

lemma roleNum_inj {x y : Fin m × Fin 2} (h : roleNum x = roleNum y) : x = y := by
  unfold roleNum at h
  have hx := x.2.isLt
  have hy := y.2.isLt
  have h1 : x.1.val = y.1.val := by omega
  have h2 : x.2.val = y.2.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The number of earlier roles at the site of role `x`. -/
def roleRank (site : Fin m × Fin 2 → Fin k) (x : Fin m × Fin 2) : ℕ :=
  (Finset.univ.filter fun y => site y = site x ∧ roleNum y < roleNum x).card

lemma roleRank_lt_card (site : Fin m × Fin 2 → Fin k) (x : Fin m × Fin 2) :
    roleRank site x < (Finset.univ.filter fun y => site y = site x).card := by
  unfold roleRank
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro hx
    exact lt_irrefl _ (Finset.mem_filter.mp hx).2.2

lemma roleRank_lt_of_lt (site : Fin m × Fin 2 → Fin k) {x y : Fin m × Fin 2}
    (hs : site x = site y) (hlt : roleNum y < roleNum x) : roleRank site y < roleRank site x := by
  unfold roleRank
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨y, ?_, ?_⟩)
  · intro z hz
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hs.symm, h2.trans hlt⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm, hlt⟩
  · intro hy
    exact lt_irrefl _ (Finset.mem_filter.mp hy).2.2

/-- **Backup slots for sites of bounded multiplicity.** If every title other than the depot hosts
at most two roles, the two backups of each title can be assigned to its roles, so that the
candidate fits for every orientation. -/
theorem exists_fitting_slot (dep : Fin k) (site : Fin m → Fin 2 → Fin k)
    (hcap : ∀ t, t ≠ dep →
      (Finset.univ.filter fun x : Fin m × Fin 2 => site x.1 x.2 = t).card ≤ 2) :
    ∃ slot : Fin m → Fin 2 → Fin 2, ∀ e, (SCand.mk site e slot).Fits dep := by
  set site' : Fin m × Fin 2 → Fin k := fun x => site x.1 x.2 with hsite'
  refine ⟨fun s r => ⟨min (roleRank site' (s, r)) 1, by omega⟩, fun e x y hxy hs₀ hd₀ => ?_⟩
  have hs : site' x = site' y := hs₀
  have hd : site' x ≠ dep := hd₀
  have hlt : ∀ z : Fin m × Fin 2, site' z ≠ dep → roleRank site' z < 2 := fun z hz =>
    lt_of_lt_of_le (roleRank_lt_card site' z) (hcap _ hz)
  have hx2 := hlt x hd
  have hy2 := hlt y (by rw [← hs]; exact hd)
  intro heq
  have hval : min (roleRank site' x) 1 = min (roleRank site' y) 1 := by
    have := congrArg Fin.val heq
    simpa using this
  have hrank : roleRank site' x = roleRank site' y := by omega
  have hne : roleNum x ≠ roleNum y := fun h => hxy (roleNum_inj h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd hrank (Nat.ne_of_lt (roleRank_lt_of_lt site' hs.symm h))
  · exact absurd hrank (Nat.ne_of_gt (roleRank_lt_of_lt site' hs h))

end Slots

section Scale

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- At a dense level the heavy cutoff is positive. -/
lemma one_le_cutoffD (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    1 ≤ GlobalComplexity.cutoffD K inp.j := by
  have h25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hT : GlobalComplexity.scaleT inp.j ≤ K :=
    le_trans (T_scale_mono hdense) (scaleT_levelsH_le_of_cutoff h25)
  unfold GlobalComplexity.cutoffD
  exact (Nat.one_le_div_iff (GlobalComplexity.scaleT_pos _)).mpr hT

/-- At a dense entrance some buyer has degree above `500 d_j`. -/
lemma cutoffD_le_maxDeg (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    GlobalComplexity.cutoffD K inp.j ≤ Finset.univ.sup inp.G.buyerDeg := by
  have hd := hinp.dense hdense
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hinp.k_le
  have h500 : 500 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT inp.j : ℝ) <
      (inp.G.edges.card : ℝ) := by
    unfold GlobalComplexity.budgetA at hd
    unfold BipOpenGraph.numEdges at hd
    rw [mul_div_assoc]
    exact hd
  obtain ⟨i, hi⟩ := BipOpenGraph.exists_buyerDeg_gt_of_dense inp.G hB h500
  have hle : inp.G.buyerDeg i ≤ Finset.univ.sup inp.G.buyerDeg :=
    Finset.le_sup (f := inp.G.buyerDeg) (Finset.mem_univ i)
  unfold GlobalComplexity.cutoffD
  omega

/-- `d ≤ c` gives `c_ord d ≤ c`. -/
lemma c_ord_le_of_le {d c : ℕ} (h : d ≤ c) : TK.c_ord_trial * (d : ℝ) ≤ (c : ℝ) := by
  have h1 : (d : ℝ) ≤ c := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold TK.c_ord_trial
  nlinarith

end Scale

section Regimes

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- Pool-unit differences are read in the incoming measures, so they are constant on classes. -/
lemma zP_cls {a b : Fin k} (h : inp.cls a = inp.cls b) (s : Fin m) :
    zP P V inp s a = zP P V inp s b := by
  unfold zP EnclosedLevelInput.mval EnclosedLevelInput.reader
  rw [h]

/-- The two sites of a pair as one map on roles. -/
def roleSite (site₁ site₂ : Fin m → Fin k) (s : Fin m) (r : Fin 2) : Fin k :=
  if r = 0 then site₁ s else site₂ s

lemma roleSite_zero (site₁ site₂ : Fin m → Fin k) : (fun s => roleSite site₁ site₂ s 0) = site₁ := by
  funext s; simp [roleSite]

lemma roleSite_one (site₁ site₂ : Fin m → Fin k) : (fun s => roleSite site₁ site₂ s 1) = site₂ := by
  funext s; simp [roleSite]

/-- A fitting candidate's table agrees with its pair table on the graph. -/
lemma table_agree (hP : P.Valid V inp) {site₁ site₂ : Fin m → Fin k} {e : Fin m → Bool}
    {slot : Fin m → Fin 2 → Fin 2} (hfit : (SCand.mk (roleSite site₁ site₂) e slot).Fits P.dep) :
    ∀ a t, (a, t) ∈ inp.G.edges →
      pairTable (P.table V inp ⟨roleSite site₁ site₂, fun _ => false, slot⟩) (zP P V inp)
        site₁ site₂ e a t = P.table V inp ⟨roleSite site₁ site₂, e, slot⟩ a t := by
  intro a t hat
  rw [P.table_pairTable hP hfit hat]
  simp only [roleSite_zero, roleSite_one]
  rfl

open Classical in
/-- **Enclosed calls: the private depot is a common back (Lemma C.1, Section E.2).** Fronts are
chosen by Lemma C.1 on the threshold bits, backs at the inherited private depot, and the losing
bits are oriented on the table. Either at least `m ≥ d_j` front incidences of forcing loss `α`
are deleted, each public because its reader and the matched reader of its title lie in different
classes (a batch charged by `ActivePublicNotRetained`), or the deletion divides the graph. The
fronts must fit the two backups of their titles. -/
theorem enclosed_ready [Nonempty (Fin k)] (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hencl : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hP : P.Valid V inp)
    (hdep : P.dep = inp.depot) {y : Fin m → ℝ} {α : ℝ} (hα : 0 < α) (hthr : P.thr ≤ α)
    (hGap : ∀ s i, α ≤ |zP P V inp s i - y s|)
    (hNonconst : ∀ s, ∃ i₁ i₂, LastScale.thresholdBits (zP P V inp) y s i₁ ≠
      LastScale.thresholdBits (zP P V inp) y s i₂)
    (hcap : ∀ t, t ≠ P.dep → (Finset.univ.filter fun s =>
      chooseFronts inp.G (LastScale.thresholdBits (zP P V inp) y) s = t).card ≤ 2)
    (hm : GlobalComplexity.cutoffD K inp.j ≤ m) (hM : inp.G.perfectMatchings.Nonempty) :
    ∃ c, ModelOK inp hM (P.table V inp c) P.thr := by
  set z := zP P V inp with hz
  set bits := LastScale.thresholdBits z y with hbits
  set front := chooseFronts inp.G bits with hfront
  set site := roleSite front (fun _ => P.dep) with hsite
  have hcap' : ∀ t, t ≠ P.dep →
      (Finset.univ.filter fun x : Fin m × Fin 2 => site x.1 x.2 = t).card ≤ 2 := by
    intro t ht
    refine le_trans (Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_) (hcap t ht)
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases OracleDenseC2Prelim.fin2_cases x.2 with h0 | h0
      · simpa [hsite, roleSite, h0] using hx'
      · exact absurd (by simpa [hsite, roleSite, h0] using hx') ht.symm
    · intro x hx x' hx' hxx
      have h0 : ∀ w ∈ (Finset.univ.filter fun x : Fin m × Fin 2 => site x.1 x.2 = t), w.2 = 0 := by
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        rcases OracleDenseC2Prelim.fin2_cases w.2 with h0 | h0
        · exact h0
        · exact absurd (by simpa [hsite, roleSite, h0] using hw') ht.symm
      exact Prod.ext hxx ((h0 x hx).trans (h0 x' hx').symm)
  obtain ⟨slot, hfit⟩ := exists_fitting_slot P.dep site hcap'
  set base := P.table V inp ⟨site, fun _ => false, slot⟩ with hbase
  have hdepcls := (hinp.depot_private hencl).1
  have hDepot : ∀ s u, u ∈ inp.G.readers P.dep → |z s u - z s inp.r_ref| ≤ 0 := by
    intro s u hu
    rw [hdep] at hu
    rw [hz, zP_cls (hdepcls u (BipOpenGraph.mem_readers.mp hu)) s, sub_self, abs_zero]
  obtain ⟨e, M, -, -, hdel, hcount⟩ := LastScale.private_depot_placement inp.G hM base z y
    (fun s => z s inp.r_ref) P.dep hGap hDepot hα hNonconst
  set c : SCand m k := ⟨site, e, slot⟩ with hc
  have hagree := table_agree hP (hfit e)
  have hloss : ∀ x ∈ deletedFrontEdges inp.G bits front (fun s => !e s),
      inp.G.HasForcingLossAtLeast hM (P.table V inp c) P.thr x.1 x.2 := by
    intro x hx
    have h1 := (hdel x hx).1
    rw [sub_zero] at h1
    exact LastScale.hasForcingLossAtLeast_mono' hthr
      ((hasForcingLoss_congr hM hagree α x.1 x.2).mp h1)
  refine ⟨c, ?_⟩
  rcases hcount with hcard | hdiv
  · have hd1 := one_le_cutoffD hinp hdense
    have hm0 : 0 < m := lt_of_lt_of_le hd1 hm
    have hne : (deletedFrontEdges inp.G bits front (fun s => !e s)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hm0 hcard)
    refine modelOK_of_batch hM (Finset.filter_subset _ _) hne hloss fun G'' _ hout => ⟨inp.j,
      le_rfl, enclosedBatch_event hinp hdense hencl hpub (fun x hx => ?_) hout
        (c_ord_le_of_le (hm.trans hcard))⟩
    have hxG : x ∈ inp.G.edges := (Finset.mem_filter.mp hx).1
    exact OracleEncBotFull.active_of_separated inp
      (fun a b hab s => zP_cls hab s) hxG (hdel x hx).2.1 (hdel x hx).2.2
  · refine modelOK_of_division hinp hM hdiv fun x hx => ?_
    unfold keptGraph at hx
    rw [BipOpenGraph.mem_retainedGraph_edges] at hx
    simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
    exact ⟨hx.1, fun hD => hx.2 (hloss x hD)⟩

open Classical in
/-- **Root entrances: the sites of Lemma C.2.** For sites that satisfy the conclusion of
`lemma_C2` for the pool-unit differences (some orientation on any background gives
`min(m, max deg)` forcing losses up to a factor `32`, or a division), and that fit the backups,
the table of some orientation predicts progress: at least `d_j / 32` forcing losses are an
ordinary batch of the root entrance, or the deletion divides the graph. -/
theorem root_ready (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hP : P.Valid V inp) (hM : inp.G.perfectMatchings.Nonempty) {site₁ site₂ : Fin m → Fin k}
    {h : ℝ} (hthr : P.thr ≤ h)
    (hsites : ∀ base : Fin k → Fin k → ℝ, ∃ e : Fin m → Bool,
      min m (Finset.univ.sup inp.G.buyerDeg) ≤ 32 * (inp.G.edges.filter fun p =>
          inp.G.HasForcingLossAtLeast hM (pairTable base (zP P V inp) site₁ site₂ e) h p.1 p.2).card ∨
        (inp.G.filterEdges fun p => ¬ inp.G.HasForcingLossAtLeast hM
          (pairTable base (zP P V inp) site₁ site₂ e) h p.1 p.2).HasDivision)
    (hcap : ∀ t, t ≠ P.dep → (Finset.univ.filter fun x : Fin m × Fin 2 =>
      roleSite site₁ site₂ x.1 x.2 = t).card ≤ 2)
    (hm : GlobalComplexity.cutoffD K inp.j ≤ m) :
    ∃ c, ModelOK inp hM (P.table V inp c) P.thr := by
  obtain ⟨slot, hfit⟩ := exists_fitting_slot P.dep (roleSite site₁ site₂) hcap
  obtain ⟨e, hcase⟩ := hsites (P.table V inp ⟨roleSite site₁ site₂, fun _ => false, slot⟩)
  have hagree := table_agree hP (hfit e)
  set c : SCand m k := ⟨roleSite site₁ site₂, e, slot⟩ with hc
  refine ⟨c, ?_⟩
  set B := inp.G.edges.filter fun p => inp.G.HasForcingLossAtLeast hM
    (pairTable (P.table V inp ⟨roleSite site₁ site₂, fun _ => false, slot⟩) (zP P V inp)
      site₁ site₂ e) h p.1 p.2 with hB
  have hlossB : ∀ x ∈ B, inp.G.HasForcingLossAtLeast hM (P.table V inp c) P.thr x.1 x.2 := by
    intro x hx
    exact LastScale.hasForcingLossAtLeast_mono' hthr
      ((hasForcingLoss_congr hM hagree h x.1 x.2).mp (Finset.mem_filter.mp hx).2)
  rcases hcase with hcard | hdiv
  · have hd1 := one_le_cutoffD hinp hdense
    have hmin : GlobalComplexity.cutoffD K inp.j ≤ min m (Finset.univ.sup inp.G.buyerDeg) :=
      le_min hm (cutoffD_le_maxDeg hinp hdense)
    have h32 : GlobalComplexity.cutoffD K inp.j ≤ 32 * B.card := hmin.trans hcard
    have hne : B.Nonempty := by rw [← Finset.card_pos]; omega
    refine modelOK_of_batch hM (Finset.filter_subset _ _) hne hlossB fun G'' hsub hout =>
      ⟨inp.j, le_rfl, rootBatch_event hinp hdense hroot (B := B) (fun x hx =>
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
      ((hasForcingLoss_congr hM hagree h x.1 x.2).mp hl)

end Regimes

section OnePiece

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- The one-piece candidate of Section E.4: the outlier `P_{s₀}` goes to the head `h` and the
first backup of `h` goes to the depot. Every other arm stays at the depot. -/
def opCand (dep : Fin k) (s₀ : Fin m) (h : Fin k) : SCand m k :=
  ⟨fun s r => if s = s₀ ∧ r = 0 then h else dep, fun _ => true, fun _ _ => 0⟩

lemma opCand_site_ne {dep : Fin k} {s₀ : Fin m} {h : Fin k} {x : Fin m × Fin 2}
    (hd : (opCand dep s₀ h).site x.1 x.2 ≠ dep) : x = (s₀, 0) := by
  by_contra hno
  apply hd
  have hc : ¬ (x.1 = s₀ ∧ x.2 = 0) := fun h' => hno (Prod.ext h'.1 h'.2)
  simp only [opCand]
  exact ite_eq_right hc

lemma opCand_fits (dep : Fin k) (s₀ : Fin m) (h : Fin k) : (opCand dep s₀ h).Fits dep := by
  intro x y hxy hs hd _
  have hx := opCand_site_ne hd
  have hy := opCand_site_ne (x := y) (by rw [← hs]; exact hd)
  exact hxy (hx.trans hy.symm)

/-- The error of the backup of `h` against the near arm, in pool units. -/
noncomputable def betaBk (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) (s₀ : Fin m) (h i : Fin k) : ℝ :=
  (inp.mval V i (P.arm s₀ 1).toSet - inp.mval V i (P.bk h 0).toSet) /
    inp.mval V i (TK.slotListSet P.pool)

/-- The table of the one-piece candidate: the saved table plus `z + β` at `h` and minus it at the
depot. -/
lemma table_opCand (hP : P.Valid V inp) (s₀ : Fin m) (h : Fin k) {i t : Fin k}
    (hit : (i, t) ∈ inp.G.edges) :
    P.table V inp (opCand P.dep s₀ h) i t = P.table V inp (SCand.saved P.dep) i t +
      (zP P V inp s₀ i + betaBk V inp P s₀ h i) *
        ((if h = t then 1 else 0) - (if P.dep = t then 1 else 0)) := by
  have hB := hP.bank_pos i
  have h1 := P.val_hold_sub hP.pieces (V (inp.reader i)) (opCand_fits P.dep s₀ h) t
  have hsum : ∑ x : Fin m × Fin 2, P.dval (V (inp.reader i)) (opCand P.dep s₀ h) x *
      P.chi (opCand P.dep s₀ h) x t =
      P.dval (V (inp.reader i)) (opCand P.dep s₀ h) (s₀, 0) * P.chi (opCand P.dep s₀ h) (s₀, 0) t := by
    refine Finset.sum_eq_single (s₀, 0) (fun x _ hx => ?_) (fun hx => absurd (Finset.mem_univ _) hx)
    have hdep : (opCand P.dep s₀ h).site x.1 x.2 = P.dep := by
      by_contra hd
      exact hx (opCand_site_ne hd)
    rw [P.chi_eq_zero_of_dep hdep, mul_zero]
  have hdv : P.dval (V (inp.reader i)) (opCand P.dep s₀ h) (s₀, 0) =
      (V (inp.reader i)).val (P.arm s₀ 0).toSet - (V (inp.reader i)).val (P.bk h 0).toSet := by
    simp [PairSwap.dval, opCand, orient]
  have hch : P.chi (opCand P.dep s₀ h) (s₀, 0) t =
      (if h = t then 1 else 0) - (if P.dep = t then 1 else 0) := by
    simp [PairSwap.chi, opCand]
  rw [hsum, hdv, hch] at h1
  unfold PairSwap.table gTable
  rw [ite_eq_left hit, ite_eq_left hit]
  unfold zP betaBk
  simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval] at hB h1 ⊢
  field_simp
  linarith

lemma sum_mul_ind (M : Fin k ≃ Fin k) (f : Fin k → ℝ) (h d : Fin k) :
    ∑ i, f i * ((if h = M i then 1 else 0) - (if d = M i then 1 else 0)) =
      f (M.symm h) - f (M.symm d) := by
  have e1 : ∀ x : Fin k, ∑ i, f i * (if x = M i then 1 else 0) = f (M.symm x) := by
    intro x
    rw [← sum_ite_symm M f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : M i = x
    · rw [ite_eq_left hx.symm, ite_eq_left hx, mul_one]
    · rw [ite_eq_right (fun h' => hx h'.symm), ite_eq_right hx, mul_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, e1]

/-- **The one-piece placement of Proposition 3.3.5 (Section E.4) at a root entrance.** Take
`10 d_j` candidate heads `J` adjacent to one buyer, a pair `s₀` whose gain `z` in pool units
reaches `g₀` at a reader of a head, `d_j / 2` neutral readers (`|z| ≤ e ≤ g₀ / 1000`) at each
head and every other reader of a head protected, threshold `λ = g₀ / (10^4 k)`, and backups
within `ebk ≤ λ / 200` of the near arm. Then moving `P_{s₀}` to some head predicts progress:
a division, a protected deletion (a level stop), a batch of `d_j / 100` deletions (an ordinary
batch of the root entrance), or a drop of the certificate potential. -/
theorem onePiece_ready (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hP : P.Valid V inp) (hM : inp.G.perfectMatchings.Nonempty)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {s₀ : Fin m} {r : Fin k} {J : Finset (Fin k)} (hJ : J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ J.card) {g₀ e : ℝ} (hg₀ : 0 < g₀)
    (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000) (hthr : P.thr = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ J, ∃ i ∈ inp.G.readers j, g₀ ≤ |zP P V inp s₀ i|)
    (hneutral : ∀ j ∈ J, ((GlobalComplexity.cutoffD K inp.j : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |zP P V inp s₀ i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ J, ∀ i ∈ inp.G.readers j, |zP P V inp s₀ i| ≤ e ∨
      inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {ebk : ℝ} (he0 : 0 ≤ ebk)
    (hbk : ∀ t a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) →
      |inp.mval V a (P.bk t 0).toSet - inp.mval V a (P.arm s₀ 1).toSet| ≤
        ebk * inp.mval V a (TK.slotListSet P.pool))
    (hebk : 2 * ebk ≤ g₀ / (10000 * (k : ℝ)) / 100) :
    ∃ h, ModelOK inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr := by
  classical
  have hk1 : 1 ≤ k := P.hk
  set z := zP P V inp s₀ with hz
  set T₀ := P.table V inp (SCand.saved P.dep) with hT₀
  set A : Fin k → Fin k → ℝ := fun i t => T₀ i t - (if t = P.dep then z i else 0) with hA
  have hβ : ∀ h i, (i ∈ inp.G.readers h ∨ i ∈ inp.G.readers P.dep) →
      |betaBk V inp P s₀ h i| ≤ ebk := by
    intro h i hi
    have hB := hP.bank_pos i
    unfold betaBk
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, abs_sub_comm]
    exact hbk h i hi
  have herr : ∀ j ∈ J, ∀ M ∈ inp.G.perfectMatchings,
      |BipOpenGraph.matchingScore (P.table V inp (opCand P.dep s₀ j)) M -
        (BipOpenGraph.matchingScore A M + z (M.symm j) + (0 : ℝ))| ≤ 2 * ebk := by
    intro j _ M hMm
    have hMe := BipOpenGraph.mem_perfectMatchings.mp hMm
    have hms : BipOpenGraph.matchingScore (P.table V inp (opCand P.dep s₀ j)) M =
        BipOpenGraph.matchingScore T₀ M + ((z (M.symm j) + betaBk V inp P s₀ j (M.symm j)) -
          (z (M.symm P.dep) + betaBk V inp P s₀ j (M.symm P.dep))) := by
      unfold BipOpenGraph.matchingScore
      rw [← sum_mul_ind M (fun i => z i + betaBk V inp P s₀ j i) j P.dep, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => table_opCand hP s₀ j (hMe i)
    have hmsA : BipOpenGraph.matchingScore A M = BipOpenGraph.matchingScore T₀ M - z (M.symm P.dep) := by
      unfold BipOpenGraph.matchingScore
      rw [hA]
      simp only [Finset.sum_sub_distrib, sum_ite_symm]
    rw [hms, hmsA]
    have h1 : |betaBk V inp P s₀ j (M.symm j)| ≤ ebk := hβ j _ (Or.inl (by
      rw [BipOpenGraph.mem_readers]
      have := hMe (M.symm j)
      rwa [Equiv.apply_symm_apply] at this))
    have h2 : |betaBk V inp P s₀ j (M.symm P.dep)| ≤ ebk := hβ j _ (Or.inr (by
      rw [BipOpenGraph.mem_readers]
      have := hMe (M.symm P.dep)
      rwa [Equiv.apply_symm_apply] at this))
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hC : (1 : ℝ) ≤ TK.C_star_trial := by unfold TK.C_star_trial; norm_num
  have h335 := BipOpenGraph.proposition_3_3_5 inp.G hinp.elementary hC hscale
    (Fintype.card_fin k) (Fintype.card_fin k) hk1 hinp.k_le hM r J hJ hJcard A z (fun _ => 0)
    (fun j => BipOpenGraph.matchingScore (P.table V inp (opCand P.dep s₀ j))) hg₀ he he_le
    (by positivity) hebk herr hmax hneutral hprotected
  dsimp only at h335
  rw [← hthr] at h335
  obtain ⟨h, -, halt⟩ := h335
  refine ⟨h, ?_⟩
  have hd := hscale.2.1
  have hbridge := bridge335_root hinp hdense hroot (by omega)
  have hthr_pos : 0 < P.thr := by rw [hthr]; positivity
  rcases halt with h1 | h1 | h1 | h1
  · exact modelOK_of_split hinp hM h1
  · have hne : (keptGraph inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr).edges ≠
        inp.G.edges := by
      obtain ⟨i, j, hprot, hnot⟩ := h1
      intro he'
      exact hnot (show (i, j) ∈ (keptGraph inp hM _ P.thr).edges by rw [he']; exact hprot.1)
    exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inl h1))
  · have hne : (keptGraph inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr).edges ≠
        inp.G.edges := by
      intro he'
      have h2 : GlobalComplexity.cutoffD K inp.j / 100 ≤ inp.G.edges.card -
          (keptGraph inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr).edges.card := h1
      rw [he', Nat.sub_self] at h2
      have : 1 ≤ GlobalComplexity.cutoffD K inp.j / 100 :=
        (Nat.one_le_div_iff (by norm_num)).mpr (by omega)
      omega
    exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inr h1))
  · exact modelOK_of_cert hinp hM hthr_pos h1

/-- **From Section E.3 to the hypotheses of Proposition 3.3.5.** At heads that are heavy
neighbors of `r` with at least `d / 2` nonpendant readers, if every nonpendant reader is neutral,
then every head has `d / 2` neutral readers, and every reader who is not neutral is pendant, so
her incidence at the head is protected. -/
lemma onePiece_hyps {G : BipOpenGraph (Fin k) (Fin k)} {d : ℕ} {r : Fin k} {J : Finset (Fin k)}
    (hJ : J ⊆ G.heavyNbrs d r) (hnonp : ∀ h ∈ J, d ≤ 2 * (G.nonpendantReaders d h).card)
    {z : Fin k → ℝ} {e : ℝ}
    (hnp : ∀ h ∈ J, ∀ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 → |z i| ≤ e) :
    J ⊆ G.neighbors r ∧
      (∀ h ∈ J, ((d : ℝ) / 2) ≤ (((G.readers h).filter fun i => |z i| ≤ e).card : ℝ)) ∧
      ∀ h ∈ J, ∀ i ∈ G.readers h, |z i| ≤ e ∨ G.IsProtectedIncidence d i h := by
  classical
  have hheavy : ∀ h ∈ J, (r, h) ∈ G.edges ∧ d ≤ G.titleDeg h := fun h hh =>
    BipOpenGraph.mem_heavyNbrs.mp (hJ hh)
  refine ⟨fun h hh => BipOpenGraph.mem_neighbors.mpr (hheavy h hh).1, fun h hh => ?_,
    fun h hh i hi => ?_⟩
  · have hsub : G.nonpendantReaders d h ⊆ (G.readers h).filter fun i => |z i| ≤ e := by
      intro i hi
      rw [BipOpenGraph.mem_nonpendantReaders] at hi
      exact Finset.mem_filter.mpr ⟨BipOpenGraph.mem_readers.mpr hi.1,
        hnp h hh i (BipOpenGraph.mem_readers.mpr hi.1) hi.2⟩
    have h1 : d ≤ 2 * ((G.readers h).filter fun i => |z i| ≤ e).card :=
      (hnonp h hh).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have h2 : (d : ℝ) ≤ 2 * (((G.readers h).filter fun i => |z i| ≤ e).card : ℝ) := by
      exact_mod_cast h1
    linarith
  · by_cases hz : |z i| ≤ e
    · exact Or.inl hz
    · right
      have hp : G.heavyBuyerDeg d i = 1 := by
        by_contra hnp'
        exact hz (hnp h hh i hi hnp')
      have hil := BipOpenGraph.mem_readers.mp hi
      exact ⟨hil, BipOpenGraph.heavyNbrs_eq_singleton_of_pendant hp
        (BipOpenGraph.mem_heavyNbrs.mpr ⟨hil, (hheavy h hh).2⟩)⟩

end OnePiece

section C2Sites

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

open Classical in
/-- **Lemma C.2 supplies the sites of `root_ready`.** If every pool-unit difference has range at
least `g > 0`, the sites of `lemma_C2` (chosen without the background) satisfy the hypothesis
`hsites` of `root_ready` at threshold `g / (1000 k²)`. -/
theorem exists_C2_sites (hinp : inp.Valid j₀ V) (hM : inp.G.perfectMatchings.Nonempty) {g : ℝ}
    (hg : 0 < g) (hRange : ∀ s, ∃ i₁ i₂, g ≤ zP P V inp s i₂ - zP P V inp s i₁) :
    ∃ site₁ site₂ : Fin m → Fin k, ∀ base : Fin k → Fin k → ℝ, ∃ e : Fin m → Bool,
      min m (Finset.univ.sup inp.G.buyerDeg) ≤ 32 * (inp.G.edges.filter fun p =>
          inp.G.HasForcingLossAtLeast hM (pairTable base (zP P V inp) site₁ site₂ e)
            (g / (1000 * (k : ℝ) ^ 2)) p.1 p.2).card ∨
        (inp.G.filterEdges fun p => ¬ inp.G.HasForcingLossAtLeast hM
          (pairTable base (zP P V inp) site₁ site₂ e) (g / (1000 * (k : ℝ) ^ 2)) p.1 p.2).HasDivision := by
  obtain ⟨site₁, site₂, h⟩ := lemma_C2 inp.G hinp.elementary (Fintype.card_fin k)
    (Fintype.card_fin k) (zP P V inp) hg hRange
  exact ⟨site₁, site₂, h⟩

end C2Sites

/-! ## Part 7: Affordability of the selected candidates -/

section Ready

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- A candidate that predicts progress is selected once every candidate is affordable. -/
theorem selOK_of_modelOK (hP : P.Valid V inp) {zmax ebk : ℝ} (hb : SwapBounds V inp P zmax ebk)
    (hz0 : 0 ≤ zmax) (he0 : 0 ≤ ebk) {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀)
    {t₀ : ℝ} (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (htA : t₀ + 4 * m * (zmax + ebk) ≤ P.tA) {hM : inp.G.perfectMatchings.Nonempty}
    {c : SCand m k} (h : ModelOK inp hM (P.table V inp c) P.thr) :
    SelOK inp hM (P.table V inp c) P.thr P.tA :=
  ⟨h, M₀, hM₀, fun a => (P.afford hP hb hz0 he0 hM₀ ht₀ c a).trans htA⟩

/-- The one-piece candidate moves only the pair `s₀`, so it is affordable with the bounds of that
pair alone. -/
theorem selOK_opCand (hP : P.Valid V inp) {s₀ : Fin m} {zmax ebk : ℝ}
    (hz : ∀ a, |inp.mval V a (P.arm s₀ 0).toSet - inp.mval V a (P.arm s₀ 1).toSet| ≤
      zmax * inp.mval V a (TK.slotListSet P.pool))
    (hbk : ∀ t a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) →
      |inp.mval V a (P.bk t 0).toSet - inp.mval V a (P.arm s₀ 1).toSet| ≤
        ebk * inp.mval V a (TK.slotListSet P.pool)) (he0 : 0 ≤ ebk)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀)
    {t₀ : ℝ} (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (htA : t₀ + 2 * (zmax + ebk) ≤ P.tA) {hM : inp.G.perfectMatchings.Nonempty} {h : Fin k}
    (hmod : ModelOK inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr) :
    SelOK inp hM (P.table V inp (opCand P.dep s₀ h)) P.thr P.tA := by
  refine ⟨hmod, M₀, hM₀, fun a => ?_⟩
  have hclose : ∀ i t, (i, t) ∈ inp.G.edges →
      |P.table V inp (SCand.saved P.dep) i t - P.table V inp (opCand P.dep s₀ h) i t| ≤
        zmax + ebk := by
    intro i t hit
    have hB := hP.bank_pos i
    rw [table_opCand hP s₀ h hit]
    have hz' : |zP P V inp s₀ i| ≤ zmax := by
      unfold zP; rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]; exact hz i
    have hβ : (i ∈ inp.G.readers h ∨ i ∈ inp.G.readers P.dep) →
        |betaBk V inp P s₀ h i| ≤ ebk := by
      intro hi
      unfold betaBk; rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, abs_sub_comm]; exact hbk h i hi
    have hchi : |(if h = t then (1 : ℝ) else 0) - (if P.dep = t then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    by_cases hc : (if h = t then (1 : ℝ) else 0) - (if P.dep = t then 1 else 0) = 0
    · rw [hc, mul_zero, add_zero, sub_self, abs_zero]
      have := abs_nonneg (zP P V inp s₀ i)
      have := abs_nonneg (betaBk V inp P s₀ h i)
      linarith
    · have hi : i ∈ inp.G.readers h ∨ i ∈ inp.G.readers P.dep := by
        by_contra hno
        push Not at hno
        have h1 : h ≠ t := fun e => hno.1 (by rw [e]; exact BipOpenGraph.mem_readers.mpr hit)
        have h2 : P.dep ≠ t := fun e => hno.2 (by rw [e]; exact BipOpenGraph.mem_readers.mpr hit)
        exact hc (by rw [ite_eq_right h1, ite_eq_right h2, sub_zero])
      have hzb : |zP P V inp s₀ i + betaBk V inp P s₀ h i| ≤ zmax + ebk :=
        (abs_add_le _ _).trans (add_le_add hz' (hβ hi))
      rw [show ∀ x y : ℝ, x - (x + y) = -y by intros; ring, abs_neg, abs_mul]
      have hnn : 0 ≤ zmax + ebk := (abs_nonneg _).trans hzb
      calc _ ≤ (zmax + ebk) * 1 := mul_le_mul hzb hchi (abs_nonneg _) hnn
        _ = zmax + ebk := by ring
  have := rowShortfall_le_of_close hclose hM₀ a
  linarith [ht₀ a]

end Ready

/-! ## Part 8: The query budget and the calibrated exit -/

section Budget

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- The saved holdings: the base, the two backups, and at the depot the `2 m` arms. -/
lemma PairSwap.length_hold_saved (t : Fin k) :
    (P.hold (SCand.saved P.dep) t).length ≤ (P.base t).length + 2 + (if P.dep = t then 2 * m else 0) := by
  classical
  unfold PairSwap.hold OracleLastStep2.ownedHold
  rw [List.length_append, List.length_flatMap]
  have hpiece : ∀ i, (P.piece i).length = 1 := by intro i; rcases i with x | y <;> rfl
  simp only [hpiece, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    Finset.length_toList]
  set F := Finset.univ.filter fun i => P.own (SCand.saved P.dep) i = t
  have hsub : F ⊆ (if P.dep = t then Finset.univ.map Function.Embedding.inl else ∅) ∪
      (Finset.univ : Finset (Fin 2)).map ⟨fun β => Sum.inr (t, β), fun a b h => by
        simpa using h⟩ := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [P.own_saved] at hi'
    rcases i with x | y
    · refine Finset.mem_union_left _ ?_
      have hd : P.dep = t := hi'
      rw [ite_eq_left hd]
      exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y.2, Finset.mem_univ _, ?_⟩)
      have hy : y.1 = t := hi'
      simp [← hy]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (if P.dep = t then Finset.univ.map (Function.Embedding.inl :
      (Fin m × Fin 2) ↪ (Fin m × Fin 2) ⊕ (Fin k × Fin 2)) else ∅).card ≤
      (if P.dep = t then 2 * m else 0) := by
    split_ifs
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm]
    · simp
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- The distinct readers of the titles, summed. -/
lemma sum_cls_le : ∑ t, ((inp.G.readers t).image inp.reader).card ≤ k + inp.activeEdges.card :=
  sum_image_readers_le inp (G := inp.G) subset_rfl

/-- **The query count.** With the bases read in `cb (k + |active|)` queries, a pool of at most `L`
slots, and a depot read by few classes, `runSwap` asks at most
`(cb + 4 L + 20)(k + |active|) + 2 k m` queries. -/
theorem PairSwap.cost_le (hk : 1 ≤ k) {cb L : ℕ}
    (hbase : readCost inp P.base ≤ cb * (k + inp.activeEdges.card))
    (hL : P.others.length + 1 ≤ L)
    (hdepc : k * ((inp.G.readers P.dep).image inp.reader).card ≤ 2 * k + inp.activeEdges.card)
    (hmk : m ≤ k) :
    P.cost inp ≤ (cb + 4 * L + 20) * (k + inp.activeEdges.card) + 2 * (k * m) := by
  set A := inp.activeEdges.card with hA
  set cd := ((inp.G.readers P.dep).image inp.reader).card with hcd
  set cls : Fin k → ℕ := fun t => ((inp.G.readers t).image inp.reader).card with hcls
  have hsum : ∑ t, cls t ≤ k + A := sum_cls_le
  have hmd : m * cd ≤ 2 * k + A := le_trans (Nat.mul_le_mul_right _ hmk) hdepc
  -- the saved table
  have h1 : readCost inp (P.hold (SCand.saved P.dep)) ≤ cb * (k + A) + 2 * (k + A) + 2 * (2 * k + A) := by
    unfold readCost
    calc ∑ t, (P.hold (SCand.saved P.dep) t).length * cls t
        ≤ ∑ t, ((P.base t).length * cls t + 2 * cls t + (if P.dep = t then 2 * m * cd else 0)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have := P.length_hold_saved t
          by_cases hd : P.dep = t
          · rw [ite_eq_left hd] at this ⊢
            have hct : cls t = cd := by rw [hcls, hcd, hd]
            rw [hct] at *
            nlinarith
          · rw [ite_eq_right hd] at this ⊢
            nlinarith
      _ = readCost inp P.base + 2 * ∑ t, cls t + 2 * m * cd := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_ite_eq]
          simp
      _ ≤ _ := by nlinarith
  -- the backups
  have h2 : bkCost inp P.dep ≤ 2 * (k + A) + 2 * (2 * k + A) := by
    unfold bkCost bkRows
    calc ∑ t, 2 * ((inp.G.readers t ∪ inp.G.readers P.dep).image inp.reader).card
        ≤ ∑ t, (2 * cls t + 2 * cd) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Finset.image_union]
          have := Finset.card_union_le ((inp.G.readers t).image inp.reader)
            ((inp.G.readers P.dep).image inp.reader)
          simp only [hcls, hcd]
          omega
      _ = 2 * ∑ t, cls t + 2 * (k * cd) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, Finset.card_univ]
          ring
      _ ≤ _ := by nlinarith
  have hpool : P.pool.length = P.others.length + 1 := rfl
  unfold PairSwap.cost PairSwap.payQ
  rw [hpool]
  have e1 : (P.others.length + 1) * k ≤ L * k := Nat.mul_le_mul_right _ hL
  have e2 : 2 * k * (P.others.length + 1) ≤ 2 * k * L := Nat.mul_le_mul_left _ hL
  have e3 : L ≤ L * k := Nat.le_mul_of_pos_right L hk
  have e4 : (cb + 4 * L + 20) * (k + A) = cb * (k + A) + 4 * (L * k) + 4 * (L * A) + 20 * k + 20 * A := by
    ring
  have e5 : m * (2 * k) = 2 * (k * m) := by ring
  rw [e4, e5]
  nlinarith

/-- Query constant of the calibrated exit. -/
noncomputable def C_w_e_pl (cb L : ℕ) : ℝ := C_w_334 * ((cb + 4 * L + 20 : ℕ) : ℝ) + 256

/-- **The calibrated exit fits `4/64` of the level budget.** -/
theorem PairSwap.queries_le {C_w : ℝ} {cb L : ℕ} (hCw : C_w_e_pl cb L ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hbase : readCost inp P.base ≤ cb * (k + inp.activeEdges.card))
    (hL : P.others.length + 1 ≤ L)
    (hdepc : k * ((inp.G.readers P.dep).image inp.reader).card ≤ 2 * k + inp.activeEdges.card)
    (hm : m ≤ GlobalComplexity.stockM K inp.j) {q : ℕ} (hq : q ≤ P.cost inp) :
    (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hk : 1 ≤ k := P.hk
  have hmk : m ≤ k := hm.trans (OracleDenseC2Prelim.stockM_bounds hinp).2
  have hc := P.cost_le hk hbase hL hdepc hmk
  set c := cb + 4 * L + 20 with hcdef
  have h256 : (0 : ℝ) ≤ 256 := by norm_num
  have hC1 : C_w_334 * (c : ℝ) ≤ C_w := by unfold C_w_e_pl at hCw; linarith
  have h1 := queries_le_budget (q := c * (k + inp.activeEdges.card)) hC1 hinp hdense le_rfl
  have hkm : ((k * m : ℕ) : ℝ) ≤ 2 * GlobalComplexity.budgetA K (inp.j - 1) := by
    have h0 := OracleDenseC2Prelim.k_mul_mS_le hinp hdense
    rw [OracleDenseC2Prelim.mS_eq hinp] at h0
    have : k * m ≤ k * GlobalComplexity.stockM K inp.j := Nat.mul_le_mul_left _ hm
    exact le_trans (by exact_mod_cast this) h0
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hc0 : (0 : ℝ) ≤ C_w_334 * (c : ℝ) := by unfold C_w_334; positivity
  have hC256 : (256 : ℝ) ≤ C_w := by unfold C_w_e_pl at hCw; linarith
  have h2 : (2 * (k * m) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have h3 : (256 : ℝ) * GlobalComplexity.budgetA K (inp.j - 1) ≤
        C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ hA0
      nlinarith
    push_cast at hkm
    nlinarith
  have hqR : (q : ℝ) ≤ (c * (k + inp.activeEdges.card) : ℕ) + 2 * (k * m : ℕ) := by
    exact_mod_cast hq.trans hc
  push_cast at hqR h1 ⊢
  nlinarith

end Budget

section Exit

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- **The calibrated exit of a small held tail.** Run the pair placement. A decline cannot happen
under the hypotheses of `runDenseCalibratedExit_spec`; it is mapped to the saved account. -/
noncomputable def runDenseCalibratedExit (inp : EnclosedLevelInput n K k) (P : PairSwap k m) :
    RWTree n (EnclosedLevelOutcome k) :=
  (runSwap inp P).map fun o => match o with
    | .done out => out
    | .declined => .earlyDivision P.acct .graph

/-- **Specification of the calibrated exit.** If the reference row holds `N^{-40}` of the pool in
`run`, the threshold exceeds the payment floor, `8 k² t_A ≤ 1`, and some candidate is selectable
(as each regime of Appendix E shows), the exit returns a verified outcome within `4/64` of the
level budget. -/
theorem runDenseCalibratedExit_spec {C_w : ℝ} {cb L : ℕ} (hCw : C_w_e_pl cb L ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hP : P.Valid V inp)
    (hbase : readCost inp P.base ≤ cb * (k + inp.activeEdges.card))
    (hL : P.others.length + 1 ≤ L)
    (hdepc : k * ((inp.G.readers P.dep).image inp.reader).card ≤ 2 * k + inp.activeEdges.card)
    (hm : m ≤ GlobalComplexity.stockM K inp.j)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet P.pool) ≤
      inp.mval V inp.r_ref P.run.toSet)
    (hthr : (k : ℝ) * ypow k 2000 ≤ P.thr) (htA0 : 0 ≤ P.tA) (htA : 8 * (k : ℝ) ^ 2 * P.tA ≤ 1)
    (hready : ∀ hM : inp.G.perfectMatchings.Nonempty, ∃ c, SelOK inp hM (P.table V inp c) P.thr P.tA) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runDenseCalibratedExit inp P) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_e_pl C_w_334; positivity) hCw
  have h := runSwap_spec C_w hCw0 hinp hdense hP
  refine (SpecDep.of_spec h).map fun o q ⟨⟨hsem, hpay⟩, hq⟩ => ?_
  obtain ⟨out, rfl⟩ := hpay hrun hthr htA0 htA hready
  exact ⟨P.queries_le hCw hinp hdense hbase hL hdepc hm hq, hsem⟩

end Exit

/-! ## Part 9: The prepared stock in pool units -/

section Stock

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m} {sv : Fin k → ℝ} {Pst : StockParams (Fin k) (Fin k)} {S : PreparedStock Pst}

/-- How a pair placement is built from the prepared stock of Section C.2: its arms are the
foreground arms `(P_{π s}, Q_{π s})`, its backups the home backups, its depot the depot of the
stock, and the reserve `C_0` lies in the pool and holds at least half of it in every row (the
anchor was not funded). -/
structure StockLink (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (Pst : StockParams (Fin k) (Fin k)) (S : PreparedStock Pst) (P : PairSwap k m)
    (π : Fin m → Fin S.numForeground) : Prop where
  sv_eq : ∀ a, sv a = inp.mval V a inp.W_slot.toSet
  valid : PreparedStockValid (OracleDenseC2Prelim.c2Bank inp sv) V Pst S
  G_eq : Pst.G = inp.G
  ref_eq : Pst.r_ref = inp.r_ref
  dep_eq : Pst.d_dep = P.dep
  arm0 : ∀ s, P.arm s 0 = S.fgLeft (π s)
  arm1 : ∀ s, P.arm s 1 = S.fgRight (π s)
  bk_eq : ∀ t β, P.bk t β = S.homeBackup (t, β)
  C0_le : ∀ a, inp.mval V a S.C0.toSet ≤ inp.mval V a (TK.slotListSet P.pool)
  C0_dom : ∀ a, inp.mval V a (TK.slotListSet P.pool) ≤ 2 * inp.mval V a S.C0.toSet

/-- An entrance-bank bound times the row's value of `W`. -/
lemma unnorm {x c W w e : ℝ} (hW : 0 < W) (h : |x / W - w| ≤ e * (c / W)) :
    |x - w * W| ≤ e * c := by
  have h1 : x / W - w = (x - w * W) / W := by field_simp
  rw [h1, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h
  have h2 : e * (c / W) * W = e * c := by field_simp
  linarith

lemma normVal_eq (hinp : inp.Valid j₀ V) (hL : StockLink V inp sv Pst S P π) (a : Fin k)
    (X : Set ℝ) :
    (OracleDenseC2Prelim.c2Bank inp sv).normVal V a X =
      inp.mval V a X / inp.mval V a inp.W_slot.toSet :=
  OracleDenseC2Prelim.c2Bank_normVal hL.sv_eq (fun a => by rw [hL.sv_eq]; exact hinp.mval_pos a) a X

lemma bVal_eq (hinp : inp.Valid j₀ V) (hL : StockLink V inp sv Pst S P π) (a : Fin k) :
    S.bVal a = inp.mval V a S.C0.toSet / inp.mval V a inp.W_slot.toSet := by
  rw [hL.valid.hbVal a, normVal_eq hinp hL]

/-- A stock bound `|σ(X) - w| ≤ e b` in entrance-bank units, in measure units. -/
lemma stock_unnorm (hinp : inp.Valid j₀ V) (hL : StockLink V inp sv Pst S P π) {a : Fin k}
    {X : Set ℝ} {w e : ℝ} (h : |(OracleDenseC2Prelim.c2Bank inp sv).normVal V a X - w| ≤ e * S.bVal a) :
    |inp.mval V a X - w * inp.mval V a inp.W_slot.toSet| ≤ e * inp.mval V a S.C0.toSet := by
  rw [normVal_eq hinp hL, bVal_eq hinp hL] at h
  exact unnorm (hinp.mval_pos a) h

/-- The two arms of a pair have the reference value `F`, so the reference row sees no
difference. -/
lemma zP_ref (hinp : inp.Valid j₀ V) (hL : StockLink V inp sv Pst S P π) (s : Fin m) :
    zP P V inp s inp.r_ref = 0 := by
  obtain ⟨h0, h1⟩ := hL.valid.hFgRef (π s)
  rw [hL.ref_eq, normVal_eq hinp hL] at h0 h1
  have hW := hinp.mval_pos inp.r_ref
  have : inp.mval V inp.r_ref (P.arm s 0).toSet = inp.mval V inp.r_ref (P.arm s 1).toSet := by
    rw [hL.arm0, hL.arm1]
    have e0 := (div_eq_iff hW.ne').mp h0
    have e1 := (div_eq_iff hW.ne').mp h1
    rw [e0, e1]
  unfold zP
  rw [this, sub_self, zero_div]

/-- A witness difference of at least `g` reserve values is a range of at least `g / 2` pool
units. -/
lemma range_of_witness (hinp : inp.Valid j₀ V) (hP : P.Valid V inp)
    (hL : StockLink V inp sv Pst S P π) {g : ℝ}
    (hg : 0 ≤ g) (s : Fin m) {w : Fin k}
    (hw : g * S.bVal w ≤ |(OracleDenseC2Prelim.c2Bank inp sv).normVal V w (S.fgLeft (π s)).toSet -
      (OracleDenseC2Prelim.c2Bank inp sv).normVal V w (S.fgRight (π s)).toSet|) :
    ∃ i₁ i₂, g / 2 ≤ zP P V inp s i₂ - zP P V inp s i₁ := by
  have hW := hinp.mval_pos w
  rw [normVal_eq hinp hL, normVal_eq hinp hL, bVal_eq hinp hL, ← sub_div, abs_div,
    abs_of_pos hW] at hw
  have hdiff : g * inp.mval V w S.C0.toSet ≤
      |inp.mval V w (P.arm s 0).toSet - inp.mval V w (P.arm s 1).toSet| := by
    rw [hL.arm0, hL.arm1]
    have h2 : g * (inp.mval V w S.C0.toSet / inp.mval V w inp.W_slot.toSet) *
        inp.mval V w inp.W_slot.toSet = g * inp.mval V w S.C0.toSet := by field_simp
    have h3 := (le_div_iff₀ hW).mp hw
    linarith
  have hB := hL.C0_dom w
  have hBpos : 0 < inp.mval V w (TK.slotListSet P.pool) := hP.bank_pos w
  have hz : g / 2 ≤ |zP P V inp s w| := by
    unfold zP
    rw [abs_div, abs_of_pos hBpos, le_div_iff₀ hBpos]
    nlinarith
  have hr := zP_ref hinp hL s
  rcases le_or_gt 0 (zP P V inp s w) with hpos | hneg
  · refine ⟨inp.r_ref, w, ?_⟩
    rw [hr, sub_zero]; rwa [abs_of_nonneg hpos] at hz
  · refine ⟨w, inp.r_ref, ?_⟩
    rw [hr, zero_sub]; rwa [abs_of_neg hneg] at hz

/-- **Comparable stock in pool units.** Every pair difference is at most `2 q`, every home backup
is within `5 q` of every near arm in the readers of its title and of the depot, and every pair
has range at least `η / 2`. -/
theorem comparable_link (hinp : inp.Valid j₀ V) (hP : P.Valid V inp)
    (hL : StockLink V inp sv Pst S P π)
    (hkind : S.kind = .comparable) :
    SwapBounds V inp P (2 * Pst.q) (5 * Pst.q) ∧
      ∀ s, ∃ i₁ i₂, Pst.η / 2 ≤ zP P V inp s i₂ - zP P V inp s i₁ := by
  obtain ⟨-, hfg⟩ := hL.valid.hComparable hkind
  have hq : 0 ≤ Pst.q := le_trans Pst.hη_pos.le Pst.hη_le_q
  have hC := fun a => hL.C0_le a
  refine ⟨⟨fun s a => ?_, fun t β a ha s => ?_⟩, fun s => ?_⟩
  · obtain ⟨hlr, -, -⟩ := hfg (π s)
    have h0 := stock_unnorm hinp hL (hlr a).1
    have h1 := stock_unnorm hinp hL (hlr a).2
    rw [hL.arm0, hL.arm1]
    have hc0 : 0 ≤ inp.mval V a S.C0.toSet := mval_nonneg a _
    calc _ ≤ |inp.mval V a (S.fgLeft (π s)).toSet - S.wMedian a * inp.mval V a inp.W_slot.toSet| +
          |inp.mval V a (S.fgRight (π s)).toSet - S.wMedian a * inp.mval V a inp.W_slot.toSet| := by
          rw [abs_sub_comm (inp.mval V a (S.fgRight (π s)).toSet)]
          exact abs_sub_le _ _ _
      _ ≤ Pst.q * inp.mval V a S.C0.toSet + Pst.q * inp.mval V a S.C0.toSet := add_le_add h0 h1
      _ ≤ 2 * Pst.q * inp.mval V a (TK.slotListSet P.pool) := by nlinarith [hC a]
  · have ha' : a ∈ Pst.G.readers (t, β).1 ∪ Pst.G.readers Pst.d_dep := by
      rw [hL.G_eq, hL.dep_eq]
      rcases ha with ha | ha
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ ha
    have hh := stock_unnorm hinp hL (hL.valid.hHomeBackupBound (t, β) a ha').1
    obtain ⟨hlr, -, -⟩ := hfg (π s)
    have h1 := stock_unnorm hinp hL (hlr a).2
    simp only [StockParams.e0, hkind] at hh
    rw [hL.bk_eq, hL.arm1]
    have hc0 : 0 ≤ inp.mval V a S.C0.toSet := mval_nonneg a _
    calc _ ≤ |inp.mval V a (S.homeBackup (t, β)).toSet - S.wMedian a * inp.mval V a inp.W_slot.toSet| +
          |inp.mval V a (S.fgRight (π s)).toSet - S.wMedian a * inp.mval V a inp.W_slot.toSet| := by
          rw [abs_sub_comm (inp.mval V a (S.fgRight (π s)).toSet)]
          exact abs_sub_le _ _ _
      _ ≤ 4 * Pst.q * inp.mval V a S.C0.toSet + Pst.q * inp.mval V a S.C0.toSet := add_le_add hh h1
      _ ≤ 5 * Pst.q * inp.mval V a (TK.slotListSet P.pool) := by nlinarith [hC a]
  · obtain ⟨-, hw, -⟩ := hfg (π s)
    exact range_of_witness hinp hP hL Pst.hη_pos.le s hw

/-- **Fine stock in pool units.** Every home backup is within `6 η` of every near arm in the
readers of its title and of the depot, and every pair has range at least `q / 2`. The outlier's
difference is not bounded by the stock; the exits take it as `zmax`. -/
theorem fine_link (hinp : inp.Valid j₀ V) (hP : P.Valid V inp)
    (hL : StockLink V inp sv Pst S P π)
    (hkind : S.kind = .fine) :
    (∀ t β a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) → ∀ s,
      |inp.mval V a (P.bk t β).toSet - inp.mval V a (P.arm s 1).toSet| ≤
        6 * Pst.η * inp.mval V a (TK.slotListSet P.pool)) ∧
      ∀ s, ∃ i₁ i₂, Pst.q / 2 ≤ zP P V inp s i₂ - zP P V inp s i₁ := by
  obtain ⟨-, hfg⟩ := hL.valid.hFine hkind
  obtain ⟨h8, -⟩ := hL.valid.hSpecialFromPublic
  set r₀ : Fin S.publicStockCount := ⟨0, by omega⟩
  have hη : 0 ≤ Pst.η := Pst.hη_pos.le
  refine ⟨fun t β a ha s => ?_, fun s => ?_⟩
  · have ha' : a ∈ Pst.G.readers (t, β).1 ∪ Pst.G.readers Pst.d_dep := by
      rw [hL.G_eq, hL.dep_eq]
      rcases ha with ha | ha
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ ha
    have hh := (hL.valid.hHomeBackupBound (t, β) a ha').2 r₀
    simp only [StockParams.e0, hkind] at hh
    obtain ⟨-, -, hpub⟩ := hfg (π s)
    have hp := hpub r₀ a
    rw [normVal_eq hinp hL, normVal_eq hinp hL, bVal_eq hinp hL, ← sub_div, abs_div,
      abs_of_pos (hinp.mval_pos a)] at hh hp
    have hW := hinp.mval_pos a
    have hh' := (div_le_iff₀ hW).mp hh
    have hp' := (div_le_iff₀ hW).mp hp
    have e1 : 5 * Pst.η * (inp.mval V a S.C0.toSet / inp.mval V a inp.W_slot.toSet) *
        inp.mval V a inp.W_slot.toSet = 5 * Pst.η * inp.mval V a S.C0.toSet := by field_simp
    have e2 : Pst.η * (inp.mval V a S.C0.toSet / inp.mval V a inp.W_slot.toSet) *
        inp.mval V a inp.W_slot.toSet = Pst.η * inp.mval V a S.C0.toSet := by field_simp
    rw [hL.bk_eq, hL.arm1]
    have hc0 : 0 ≤ inp.mval V a S.C0.toSet := mval_nonneg a _
    calc _ ≤ |inp.mval V a (S.homeBackup (t, β)).toSet - inp.mval V a (S.publicStock r₀).toSet| +
          |inp.mval V a (S.publicStock r₀).toSet - inp.mval V a (S.fgRight (π s)).toSet| :=
          abs_sub_le _ _ _
      _ ≤ 5 * Pst.η * inp.mval V a S.C0.toSet + Pst.η * inp.mval V a S.C0.toSet := by
          linarith
      _ ≤ 6 * Pst.η * inp.mval V a (TK.slotListSet P.pool) := by nlinarith [hL.C0_le a]
  · obtain ⟨hw, -, -⟩ := hfg (π s)
    exact range_of_witness hinp hP hL (le_trans Pst.hη_pos.le Pst.hη_le_q) s hw

/-- **The thresholds of Lemma C.1.** A range of at least `g > 0` in every pair gives thresholds
`y` whose bits are not constant and are at distance at least `g / (2k)` from every difference. -/
theorem exists_threshold {z : Fin m → Fin k → ℝ} {g : ℝ} (hg : 0 < g)
    (hRange : ∀ s, ∃ i₁ i₂, g ≤ z s i₂ - z s i₁) :
    ∃ y : Fin m → ℝ, (∀ s i, g / (2 * (k : ℝ)) ≤ |z s i - y s|) ∧
      ∀ s, ∃ i₁ i₂, LastScale.thresholdBits z y s i₁ ≠ LastScale.thresholdBits z y s i₂ := by
  have h : ∀ s, ∃ y, (∃ i₀ i₁, decide (y < z s i₀) ≠ decide (y < z s i₁)) ∧
      ∀ i, g / (2 * (k : ℝ)) ≤ |z s i - y| := fun s =>
    exists_widest_gap_midpoint hg (by rw [Fintype.card_fin]) (hRange s)
  choose y hy using h
  exact ⟨y, fun s i => (hy s).2 i, fun s => (hy s).1⟩

end Stock

/-! ## Part 10: The calibrated exit in each regime of Appendix E -/

section ExitRegimes

variable {n K k m : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {P : PairSwap k m}

/-- The hypotheses shared by every regime of the calibrated exit: the query parameters, the
validity of the placement, the fraction of the pool in `run` for the reference row, the payment
floor, and the affordable shortfall `t_A`. -/
structure ExitHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (P : PairSwap k m) (cb L : ℕ) : Prop where
  Cw : C_w_e_pl cb L ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  valid : P.Valid V inp
  base : readCost inp P.base ≤ cb * (k + inp.activeEdges.card)
  others : P.others.length + 1 ≤ L
  depc : k * ((inp.G.readers P.dep).image inp.reader).card ≤ 2 * k + inp.activeEdges.card
  m_le : m ≤ GlobalComplexity.stockM K inp.j
  run : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet P.pool) ≤ inp.mval V inp.r_ref P.run.toSet
  thr : (k : ℝ) * ypow k 2000 ≤ P.thr
  tA0 : 0 ≤ P.tA
  tA : 8 * (k : ℝ) ^ 2 * P.tA ≤ 1

theorem ExitHyp.spec {C_w : ℝ} {cb L : ℕ} (h : ExitHyp C_w j₀ V inp P cb L)
    (hready : ∀ hM : inp.G.perfectMatchings.Nonempty, ∃ c, SelOK inp hM (P.table V inp c) P.thr P.tA) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runDenseCalibratedExit inp P) :=
  runDenseCalibratedExit_spec h.Cw h.inp_valid h.dense h.valid h.base h.others h.depc h.m_le h.run
    h.thr h.tA0 h.tA hready

/-- **Enclosed calls** (comparable or fine stock). With the private depot as common back and
the fronts of Lemma C.1 fitting the backups, the exit returns a verified outcome. The bounds `hb`
come from `comparable_link` (`zmax = 2 q`, `ebk = 5 q`) or from `fine_link` and the bound on the
outlier differences; the thresholds come from `exists_threshold`. -/
theorem exit_spec_enclosed [Nonempty (Fin k)] {C_w : ℝ} {cb L : ℕ}
    (h : ExitHyp C_w j₀ V inp P cb L) (hencl : j₀ < inp.j)
    (hpub : OracleEncBotFull.ActivePublicNotRetained K inp) (hdep : P.dep = inp.depot)
    {zmax ebk : ℝ} (hb : SwapBounds V inp P zmax ebk) (hz0 : 0 ≤ zmax) (he0 : 0 ≤ ebk)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (htA : t₀ + 4 * m * (zmax + ebk) ≤ P.tA)
    {y : Fin m → ℝ} {α : ℝ} (hα : 0 < α) (hthr : P.thr ≤ α)
    (hGap : ∀ s i, α ≤ |zP P V inp s i - y s|)
    (hNonconst : ∀ s, ∃ i₁ i₂, LastScale.thresholdBits (zP P V inp) y s i₁ ≠
      LastScale.thresholdBits (zP P V inp) y s i₂)
    (hcap : ∀ t, t ≠ P.dep → (Finset.univ.filter fun s =>
      chooseFronts inp.G (LastScale.thresholdBits (zP P V inp) y) s = t).card ≤ 2)
    (hm : GlobalComplexity.cutoffD K inp.j ≤ m) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runDenseCalibratedExit inp P) := by
  refine h.spec fun hM => ?_
  obtain ⟨c, hc⟩ := enclosed_ready h.inp_valid h.dense hencl hpub h.valid hdep hα hthr hGap
    hNonconst hcap hm hM
  exact ⟨c, selOK_of_modelOK h.valid hb hz0 he0 hM₀ ht₀ htA hc⟩

open Classical in
/-- **Root entrances with the sites of Lemma C.2** (comparable stock, and fine stock whose
outlier differences are bounded). For sites with the conclusion of Lemma C.2 (`exists_C2_sites`)
that fit the backups, the exit returns a verified outcome. -/
theorem exit_spec_root {C_w : ℝ} {cb L : ℕ} (h : ExitHyp C_w j₀ V inp P cb L)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {zmax ebk : ℝ} (hb : SwapBounds V inp P zmax ebk) (hz0 : 0 ≤ zmax) (he0 : 0 ≤ ebk)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (htA : t₀ + 4 * m * (zmax + ebk) ≤ P.tA)
    {site₁ site₂ : Fin m → Fin k} {hl : ℝ} (hthr : P.thr ≤ hl)
    (hsites : ∀ hM : inp.G.perfectMatchings.Nonempty, ∀ base : Fin k → Fin k → ℝ,
      ∃ e : Fin m → Bool,
      min m (Finset.univ.sup inp.G.buyerDeg) ≤ 32 * (inp.G.edges.filter fun p =>
          inp.G.HasForcingLossAtLeast hM (pairTable base (zP P V inp) site₁ site₂ e) hl p.1 p.2).card ∨
        (inp.G.filterEdges fun p => ¬ inp.G.HasForcingLossAtLeast hM
          (pairTable base (zP P V inp) site₁ site₂ e) hl p.1 p.2).HasDivision)
    (hcap : ∀ t, t ≠ P.dep → (Finset.univ.filter fun x : Fin m × Fin 2 =>
      roleSite site₁ site₂ x.1 x.2 = t).card ≤ 2)
    (hm : GlobalComplexity.cutoffD K inp.j ≤ m) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runDenseCalibratedExit inp P) := by
  refine h.spec fun hM => ?_
  obtain ⟨c, hc⟩ := root_ready h.inp_valid h.dense hroot h.valid hM hthr (hsites hM) hcap hm
  exact ⟨c, selOK_of_modelOK h.valid hb hz0 he0 hM₀ ht₀ htA hc⟩

/-- **Root entrances with one fine pair whose destination matters** (Sections E.3 and E.4). When
the fine dichotomy leaves a pair `s₀` and `10 d_j` heads `J` whose nonpendant readers are neutral
(`onePiece_hyps` turns this into the neutral and protected conditions), and Section F.5 supplies
the gain `g₀`, the exit moves `P_{s₀}` to one head and returns a verified outcome. Only the pair
`s₀` and the first backups of the heads move, so only their bounds enter. -/
theorem exit_spec_onePiece {C_w : ℝ} {cb L : ℕ} (h : ExitHyp C_w j₀ V inp P cb L)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {s₀ : Fin m} {r : Fin k} {J : Finset (Fin k)} (hJ : J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ J.card) {g₀ e : ℝ} (hg₀ : 0 < g₀)
    (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000) (hthr : P.thr = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ J, ∃ i ∈ inp.G.readers j, g₀ ≤ |zP P V inp s₀ i|)
    (hneutral : ∀ j ∈ J, ((GlobalComplexity.cutoffD K inp.j : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |zP P V inp s₀ i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ J, ∀ i ∈ inp.G.readers j, |zP P V inp s₀ i| ≤ e ∨
      inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {zmax ebk : ℝ} (he0 : 0 ≤ ebk)
    (hz : ∀ a, |inp.mval V a (P.arm s₀ 0).toSet - inp.mval V a (P.arm s₀ 1).toSet| ≤
      zmax * inp.mval V a (TK.slotListSet P.pool))
    (hbk : ∀ t a, (a ∈ inp.G.readers t ∨ a ∈ inp.G.readers P.dep) →
      |inp.mval V a (P.bk t 0).toSet - inp.mval V a (P.arm s₀ 1).toSet| ≤
        ebk * inp.mval V a (TK.slotListSet P.pool))
    (hebk : 2 * ebk ≤ g₀ / (10000 * (k : ℝ)) / 100)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (P.table V inp (SCand.saved P.dep)) M₀ a ≤ t₀)
    (htA : t₀ + 2 * (zmax + ebk) ≤ P.tA) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runDenseCalibratedExit inp P) := by
  refine h.spec fun hM => ?_
  obtain ⟨hh, hc⟩ := onePiece_ready h.inp_valid h.dense hroot h.valid hM hscale hJ hJcard hg₀ he
    he_le hthr hmax hneutral hprotected he0 hbk hebk
  exact ⟨_, selOK_opCand h.valid hz hbk he0 hM₀ ht₀ htA hc⟩

end ExitRegimes

end LeanCubic.UpperBound.OracleDensePlacements
