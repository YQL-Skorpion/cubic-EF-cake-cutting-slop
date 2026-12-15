import LeanCubic.UpperBound.OracleDenseFineRootPass

/-!
# The passed cycle tail at the root: the obstruction, and the orientation lemmas

We wanted to close the passed branch of the root nonneutral fine regime without callbacks, from the
oriented trial through the nominations and Section F.5 to the calibrated exit (Sections E.1, E.3,
F.2, F.4 and F.5, lines 2417–2425, 2603–2610, 2705–2723 and 2928–2931 of the paper). The current
interfaces do not allow this. The oriented hand-off of `OracleDenseFineRootPass` cannot exist in
general, and a direct pipeline meets further obstacles in other modules, which this module may not
change. So this module proves the obstruction, together with the parts of the oriented trial that do
not depend on these obstacles. It does not define `runRootPassComplete`.

## What the module proves

1. *The oriented hand-off of `OracleDenseFineRootPass` does not exist in general* (Part 1). Under
   `OrientedOK`, every matched title is an exact row maximum, in both layouts and in every row's own
   measure (`orientedOK_matched_max`). The difference between the two is the matched-entry error,
   which the preliminary stage puts into the compression error (`OracleDenseStockPrelim.bErrOf`) and
   which is positive in general. So no trial meets `OrientedTrial`, and the callback `PassCalExit`
   would be called only from a state that cannot occur in general.
2. *Orienting the pairs costs no new cuts* (Part 2). Flipping pairs keeps the number of arms at
   every title (`nArmOf_orient`), hence the base targets (`βV2_orient`, `mkLayV2_β_orient`), and the
   shell and base cuts of the stage stay valid for the oriented sites (`cutsOKV2_orient`). The sites
   `D.site dep s (if D.lift ε s then b.rev else b)` put the chosen arm of each cycle pair at its head
   and the other at its back title (`CycleSites.orient_eq`, `CycleSites.orient_head`). This is the
   part of the prompt's first observation that holds.
3. *The orientation must come from a computed table* (Part 3). A query tree branches only on its
   readings, so the trial must choose the orientation from a table that it knows for every
   orientation (`chooseOrient`). If this table meets the hypotheses of `cycleSites_orient`, the
   choice passes half of the cycles (`chooseOrient_spec`).

## Why the branch does not close in this file

A direct pipeline avoids `OrientedOK`. It would refine the oriented layout as
`OracleDenseSmallEPay.zeroMErrStage` refines the ready hand-off, with a debit-free title in every row
in place of `matched_free`. We checked its remaining steps against the modules they need.

* *The split debit table of the prompt does not orient.* The prompt splits the witness's face debit
  off at `(w_x, hd x)` and claims that the rest of the debit table adds only row and column
  constants to the alternating sums. It does not. Each remaining debit is a prefix of `W_0` that row
  `i` cuts in its own measure, while the child reads it in the reference buyer's measure, so its
  reference value is no shift of anything. Hence the averaging of Section E.3 needs the reference
  buyer's table on the cycle edges for every orientation, as the paper says ("enumeration finds an
  orientation", line 1929). Flipping a pair changes every reader's deficit at its head and at its
  back title, so the trial must hold one debit interval for each arm that can flip at a title. The
  paper marks each physical debit separately (line 2609). Here `DenseAuditExtValid.debits_len`
  allows five intervals per entry, and `LayRec.debits` already uses up to four whole copies of `W_0`
  and a residual prefix, so at most one arm per entry can get its own interval. Good cycle sites
  only keep a back title off its own cycle (`CycleSites.Good`), so many back arms may share a title
  that lies on another cycle. Choosing other back titles does not help in general, since many cycles
  of length `k - 1` may all miss the same title while another cycle passes through it.
* *The children read the reference component with another buyer.* The nominations need the child of
  layout `0` to read every buyer of the reference component in the reference buyer's measure
  (`OrientedOK.cread`, used by `short_of_last`). The children of the preliminary stage read row `b`
  with the least representative linked to `b` (`OracleDensePrelim.root`), which is not the reference
  buyer in general. `OracleDenseFineRootComplete.rootRef` names the right reader, but no construction
  of children uses it.
* *The retained layout at the calibrated exit.* The nominations live in layout `0`. For a signed
  attainer, the fine runner retains the layout opposite to the probe's witness
  (`OracleDenseFinePayExits.signedStage`), so its calibrated exit can run on layout `1`. The prompt's
  shortcut runs Section F.5 on layout `0` without `signedStage` when every transfer demand is below
  `N^{-83}` times the reserve. A funded signed attainer is still possible then, and without its
  witness the runner pays it by `fitExit`, whose payment needs the attaining demand to be the
  compression error. So the nominations have to be made in both layouts, as in the paper's two
  trials.
* *The threshold of the calibrated exit.* `OracleDenseFineRootComplete.rootNom_pass_done` asks that
  the exit's threshold plus the summed row shortfalls of the stopped matching stay below `h_D c_i`
  (`hθ`). Its table is in absolute units, while Section F.5 bounds row `a`'s shortfall only relative
  to its own reserve `c_a`, and nothing bounds `c_a / c_i` across rows. The paper divides each row
  by `c_i` (line 2918), as the comparable exit of `OracleDenseCompCalExit` works in units of the
  pool. The fine calibrated exit needs the same.
* *No runner of Section F.5.* No module builds a `FineF5Runner`, and
  `OracleDenseFinePayExits.runProbeAndF5Fine` needs `FineHyp.link` and `FineHyp.route`, which
  `FineF5Runner.spec` does not provide.

## What would close the branch

Four changes upstream would do it: one debit interval per flippable arm at every title of a cycle
(by relaxing `debits_len`, or by a site rule that puts at most one flippable arm on each such title),
an oriented refinement whose children read the reference component with the reference buyer,
nominations in the layout that Section F.5 retains, and a fine calibrated exit in units of the
reserve. With these, `nomStageP_spec`, `short_of_last`, `failDem_ok`, `failWit_ok` and
`fail_cal_absurd` of `OracleDenseFineRootPass` carry over with the refined state in place of the
ready hand-off, and the lemmas of this module give the oriented sites and their orientation.

## Where this departs from the prompt

* `runRootPassComplete`, `runRootPassComplete_spec` and `C_w_root_pass_complete` are not provided,
  for the reasons above.
* The prompt allows up to `12` debit intervals per entry. `DenseAuditExtValid.debits_len` allows `5`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootPassComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseC2Prelim (AIdx armIdx)
open LeanCubic.UpperBound.OracleDensePrelimV2 (nArmOf armSiteOf βV2 CutsOKV2 mkLayV2)

/-! ## Part 1: The oriented hand-off of `OracleDenseFineRootPass` does not exist in general

`OracleDenseFineRootPass.OrientedOK` asks for a ready hand-off with `PrelimV2Ready.Valid`, whose
matched titles carry no debit (`matched_free`) and whose common cap is the largest open score
(`cap_eq`), and asks in addition for no compression error (`bErr0`). We show that these three facts
together make every matched title an exact row maximum, in both layouts and in every row's own
measure. In the preliminary stage this difference is the matched-entry error, which the compression
error `OracleDenseStockPrelim.bErrOf` carries and which is positive in general. So no trial can
return such a hand-off in general, and the callback `OrientedTrial` cannot be implemented. -/

section Obstruction

open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady OrientedOK)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- **An oriented hand-off has exact matched maxima.** Under `OrientedOK`, in each layout `a` and
each row `i`, the matched title `M i` attains the row's largest open score. -/
theorem orientedOK_matched_max {j₀ : ℕ} {V : Fin n → CakeValuation}
    {res : CalibrationPrefixResult (Fin k)} {o : OrientedReady inp}
    (hinp : inp.Valid j₀ V) (hok : OrientedOK j₀ V inp res o) (a : Fin 2) (i : Fin k) :
    inp.G.openRowMax (inp.score V (o.r.v2.st.layout a).placed) i =
      inp.score V (o.r.v2.st.layout a).placed i (o.r.v2.full.M i) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hr := hok.ready.v2
  have hM := OracleDenseSmallEPay.full_M_edge hr i
  refine le_antisymm ?_ (BipOpenGraph.le_openRowMax _ hM)
  have hW : 0 < inp.mval V i (o.r.v2.st.layout a).child.W_slot.toSet := by
    have h1 := hr.ext_valid.slot_share a i
    have h2 := hinp.mval_pos i
    have h3 : (0 : ℝ) < F_slot k := by
      rw [OracleDensePrelimV2.F_slot_eq]; exact OracleDensePrelim.Fm_pos hk
    nlinarith
  have hge := hr.ext_valid.parent_table_ge a i _ hM
  rw [hr.matched_free a i] at hge
  have h0 : listVal (V (inp.reader i)) ([] : List CakeSlot) = 0 := by simp [listVal]
  rw [h0] at hge
  have h := hge (by linarith)
  rw [hok.bErr0 i, hr.cap_eq a i, hr.ext_valid.placedVal_eq a i _ hM] at h
  have e : inp.score V (o.r.v2.st.layout a).placed i (o.r.v2.full.M i) =
      inp.A_mod i (o.r.v2.full.M i) +
        inp.mval V i (TK.slotListSet ((o.r.v2.st.layout a).placed (o.r.v2.full.M i))) := rfl
  linarith

end Obstruction

/-! ## Part 2: Orienting the pairs keeps the arm counts, the base targets and the cuts

An oriented trial places the arms of the cycle pairs at their heads in a chosen orientation. We
want this re-placement to cost no new cuts of the shells and the bases. Flipping a pair swaps its
two arms between their two sites, so every title keeps the number of arms placed at it
(`nArmOf_orient`). The base target of a title depends on the sites only through this number, so
the base targets do not change (`βV2_orient`), and the shell and base cuts of the stage remain
valid cuts for the oriented sites (`cutsOKV2_orient`). The sites of the prompt,
`D.site dep s (if D.lift ε s then b.rev else b)`, are `orientSite (D.site dep) (D.lift ε)`, and
they put the chosen arm of each cycle pair at its head and the other at its back title
(`CycleSites.orient_eq`, `CycleSites.orient_head`). -/

section Orient

variable {k : ℕ}

/-- The sites of the arms after flipping every pair `s` with `e s = true`. -/
def orientSite {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (e : Fin nf → Bool) :
    Fin nf → Fin 2 → Fin k :=
  fun s b => site s (if e s then b.rev else b)

/-- The arms of pair `s` at title `t`. -/
lemma pair_count {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (d t : Fin k) (s : Fin nf) :
    ([AIdx.arm s 0, AIdx.arm s 1].filter fun x : AIdx k nf =>
        decide (armSiteOf site d x = t)).length =
      (if site s 0 = t then 1 else 0) + (if site s 1 = t then 1 else 0) := by
  simp only [List.filter_cons, List.filter_nil, armSiteOf]
  split_ifs <;> simp_all

/-- **Flipping pairs keeps the number of arms at every title.** -/
lemma nArmOf_orient {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (e : Fin nf → Bool) (d t : Fin k) :
    nArmOf (orientSite site e) d t = nArmOf site d t := by
  unfold nArmOf armIdx
  rw [List.filter_flatMap, List.filter_flatMap, List.length_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [pair_count, pair_count]
  unfold orientSite
  cases e s
  · simp
  · have h0 : (0 : Fin 2).rev = 1 := rfl
    have h1 : (1 : Fin 2).rev = 0 := rfl
    simp only [ite_true, h0, h1]
    omega

variable {n K : ℕ} (inp : EnclosedLevelInput n K k)

/-- **Flipping pairs keeps the base targets.** -/
lemma βV2_orient (hk : 1 ≤ k) {nf : ℕ} (site : Fin nf → Fin 2 → Fin k) (e : Fin nf → Bool)
    (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) :
    βV2 inp hk (orientSite site e) p depT = βV2 inp hk site p depT := by
  funext t
  unfold βV2
  rw [nArmOf_orient]

/-- The layouts of the oriented sites have the base targets of the original sites. -/
lemma mkLayV2_β_orient (hk : 1 ≤ k) (S : PreparedStock (OracleDenseC2Prelim.stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (e : Fin S.numForeground → Bool)
    (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) :
    (mkLayV2 inp hk S sg base (orientSite site e) p depT).β =
      (mkLayV2 inp hk S sg base site p depT).β :=
  βV2_orient inp hk site e p depT

variable {inp}

/-- **The cuts of the stage stay valid for the oriented sites.** -/
lemma cutsOKV2_orient {V : Fin n → CakeValuation} {hk : 1 ≤ k}
    {S : PreparedStock (OracleDenseC2Prelim.stockP inp hk)} {sg : Fin 2 → Fin k → CakeSlot}
    {base : Fin k → CakeSlot} {site : Fin S.numForeground → Fin 2 → Fin k}
    {p : Fin k → ℝ} {depT : List (CakeSlot × ℝ)}
    (h : CutsOKV2 inp V hk S sg base site p depT) (e : Fin S.numForeground → Bool) :
    CutsOKV2 inp V hk S sg base (orientSite site e) p depT :=
  { h with baseV := fun t => by rw [βV2_orient]; exact h.baseV t }

open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites)

/-- The oriented sites of the cycle data. -/
lemma CycleSites.orient_eq {nf : ℕ} (D : CycleSites k nf) (dep : Fin k) (ε : Fin D.c₂ → Bool) :
    (fun s b => D.site dep s (if D.lift ε s then b.rev else b)) =
      orientSite (D.site dep) (D.lift ε) := rfl

/-- **The oriented pair of cycle `x`**: arm `1` sits at the head when `ε x`, arm `0` otherwise,
and the other arm sits at the back title. -/
lemma CycleSites.orient_head {nf : ℕ} (D : CycleSites k nf) (dep : Fin k)
    (ε : Fin D.c₂ → Bool) (x : Fin D.c₂) :
    orientSite (D.site dep) (D.lift ε) (D.pr x) (if ε x then 1 else 0) = D.hd x ∧
      orientSite (D.site dep) (D.lift ε) (D.pr x) (if ε x then 0 else 1) = D.bk x := by
  have hp := OracleDenseFineRootComplete.CycleSites.lift_pr D ε x
  have hs := OracleDenseFineRootComplete.CycleSites.site_pr D dep x
  unfold orientSite
  rw [hp]
  cases ε x
  · exact hs
  · exact hs

end Orient

/-! ## Part 3: An orientation chosen from a table that the trial knows

The averaging of Section E.3 shows that some orientation passes half of the cycles, but a query
tree may branch only on its readings. So the trial must choose the orientation from a table that
it has computed for every orientation (line 1929 of the paper: "enumeration finds an orientation").
We record this choice. Whenever the computed table meets the hypotheses of
`OracleDenseFineRootComplete.cycleSites_orient`, the chosen orientation passes half of the cycles
(`chooseOrient_spec`). The choice depends only on the table, so a trial that computes the table
from its readings may use it. -/

section Choose

open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites)

variable {k : ℕ}

open Classical in
/-- **The orientation chosen from a computed table**: one that passes half of the cycles with
alternating sum at least `g / 2`, kept or reversed, if there is one. -/
noncomputable def chooseOrient {G : BipOpenGraph (Fin k) (Fin k)} {nf : ℕ} (D : CycleSites k nf)
    (cyc : Fin D.c₂ → AltCycle G) (T : (Fin nf → Bool) → Fin k → Fin k → ℝ) (g : ℝ) :
    Fin D.c₂ → Bool :=
  if h : ∃ (ε : Fin D.c₂ → Bool) (P : Finset (Fin D.c₂)), D.c₂ ≤ 2 * P.card ∧
      ∀ x ∈ P, ∃ C' : AltCycle G, C'.edgeSet = (cyc x).edgeSet ∧ C'.len = (cyc x).len ∧
        g / 2 ≤ C'.altSum (T (D.lift ε)) then h.choose
  else fun _ => false

/-- **The chosen orientation passes half of the cycles**, under the hypotheses of
`cycleSites_orient`. -/
theorem chooseOrient_spec {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {nf : ℕ}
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
      T e (D.wt x) (D.hd x)|) :
    ∃ P : Finset (Fin D.c₂), D.c₂ ≤ 2 * P.card ∧
      ∀ x ∈ P, ∃ C' : AltCycle G, C'.edgeSet = (cyc x).edgeSet ∧ C'.len = (cyc x).len ∧
        g / 2 ≤ C'.altSum (T (D.lift (chooseOrient D cyc T g))) := by
  classical
  have h := OracleDenseFineRootComplete.cycleSites_orient D cyc hstart hback T hloc href hwit
  unfold chooseOrient
  rw [dite_eq_left h]
  exact h.choose_spec

end Choose

end LeanCubic.UpperBound.OracleDenseFineRootPassComplete
