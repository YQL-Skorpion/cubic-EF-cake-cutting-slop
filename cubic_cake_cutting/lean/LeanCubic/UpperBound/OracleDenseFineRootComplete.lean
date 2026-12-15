import LeanCubic.UpperBound.OracleDenseFineCycleStage

/-!
# The root nonneutral fine regime, assembled

`OracleDenseFineRootNonNeutral` chooses between the cycle regime and the one-piece regime at a
genuine dense entrance with fine stock, and `OracleDenseFineCycleStage` supplies the stages of the
cycle regime under membership hypotheses that it could not discharge. This module works at the
genuine root (`j₀ = j`). We want to discharge those hypotheses there, to choose the sites and the
orientation of the cycle pairs, and to assemble the regime into one runner whose outcomes carry
the guarantee of the audit.

## What the module proves

1. *The root entrance* (Part 1). Every row is its own class (`root_cls_inj`, `root_clsSet`), so
   no class has a heavy private title (`heavyPrivateEdges_empty_of_root`), the private fit of
   Appendix D has error `0` (`fitC_b_root`), and the compression error of the preliminary stage is
   only the larger matched-entry error (`bErrOf_root`). The witnesses of the angles and the
   vertices of the cycles lie in the reference buyer's heavy component (`angle_wit_mem`,
   `cycle_buyer_mem`). When that component is the calibration's, a passed calibration with positive
   reserves gives every buyer of it `0 < c_i ≤ v_i(Z) ≤ 2 c_i` (`root_cal_ref`), and the
   reference buyer values `Z` positively (`root_Z_ref_pos`). The child's reader `rootRef` is the
   reference buyer on a retained reference component (`rootRef_eq_ref`), and a row outside the
   retained components reads for itself (`rootRef_eq_self`).
2. *Short cycles, back titles and sites* (Part 2). At most one cycle of Lemma E.1 has length `k`
   or more, so at least `2 c_ord d_j` short cycles remain (`short_angles_cycles`), each with a title
   outside it (`exists_backTitle`). The site rule `rootCycleSites` places the pair of every short
   cycle at its head and its back title (`rootCycleSites_spec`, `CycleSites.site_pr`).
3. *The orientation* (Part 2). Reversing a cycle keeps its edges and negates its alternating sum
   (`revCycle`). If flipping the pair of a cycle changes only the columns of its head and back
   title, keeps the reference buyer's entry and moves the witness's entry by at least `g`, then the
   averaging of Section E.3 orients at least half of the cycles to alternating sum `g / 2`
   (`cycleSites_orient`), and these cycles nominate distinct edges with gap `g / (4 k)`
   (`cycleSites_nominate`).
4. *The low window at the root* (Part 3). A row whose recorded arm reading misses the reference
   buyer's by more than `δ_raw` is a verified discrepancy without a query (`fgBad_sem`). Otherwise
   the face-debit targets fit in `W_0` (`faceT_bounds`), and the low window runs with all
   hypotheses of `lowStage_spec` discharged (`rootLow`, `rootLow_spec`).
5. *The nominations at the root* (Part 4). The hosts `W_0`, the calibration host and a spare are
   valid (`rootHosts`), so the nomination check applies with threshold `h_D c_i`
   (`rootNom_spec`). Passing nominations make the calibrated exit pay (`rootNom_pass_done`), and a
   failed one cannot reach the unfunded exit (`rootNomWit_absurd`).
6. *The one-piece branch at the root* (Part 5). The demand is checked in every row (`auxAll`,
   `auxAllPick_sem`). A funded demand bounds every gain by `N^{-1245}` (`opZ_le_of_funded`), which
   gives the affordable matching (`afford_of_funded`), and an attaining row gives the gain
   (`gain_of_attain`). Then the one-piece exit returns a verified outcome (`rootOnePiece_done`).
7. *The regime* (Part 6). `runRootFineNonNeutral` decides between the regimes on the recorded
   readings, runs the low window or the demand check, and hands on to the later stages. If they fit
   `31/64` of the level budget, the regime fits `32/64` and every outcome satisfies `AuditPost`
   (`runRootFineNonNeutral_spec`). With `heavyBuyer inp` as the reference buyer, the membership and
   degree hypotheses hold (`runRootFineNonNeutral_spec_heavyBuyer`). The low window alone fits
   `1/64` of the budget (`rootLow_cost_le`).

## Choices that differ from the prompt

* *The calibration's component.* `calPart` filters the heavy component of `heavyBuyer inp`, not
  that of `heavyArgmax`. Two retained components can coexist, so with `r_ref = heavyArgmax` a
  witness may lie outside the calibration and have no reserve bound. We take the agreement of the
  two components as the hypothesis `hcomp`. It holds when `r_ref = heavyBuyer inp`
  (`comp_of_heavyBuyer`), and that buyer also has room for the candidate heads
  (`rootHeavyDeg_of_heavyBuyer`).
* *The arm test* compares every row with the reference buyer's recorded reading, so the targets are
  `δ_raw + a_r - a_w`, in `[0, 2 δ_raw]`. Every row reads `W_0` once before the marks, since the
  marks need its value in the witness's measure.
* *The one-piece demand* is checked in every row, as the prompt suggests, so that a funded demand
  bounds every gain of the placement.

## What the module does not build

* *The zero-error children* (`rootZeroMErrStage`). Cutting every open entry exactly, the matched
  one included, means new children with new tables and readers, and so re-proving
  `DensePrelimState.Valid` and `DenseAuditExtValid` for them. Also, the face-debit representation
  needs a cap that does not depend on the orientation, and a row whose largest score sits at a face
  title then has no entry without debits. The properties of that table enter `cycleSites_orient` as
  hypotheses (`hloc`, `href`, `hwit`).
* *The stages after the low window*: the trial of both layouts, the recut, the probe of Section F.5,
  the comparison lists of the nominations, the funded exchange of a signed pair, and the account of
  the one-piece exit. They enter `runRootFineNonNeutral` as `cycTail` and `opTail`, with their
  specifications as hypotheses.
* *The length of the comparison lists.* The nomination check costs `c' t` for lists of at most `t`
  pieces, and a failed nomination is out of reach of the unfunded exit only when `t ≤ 1000 k`. The
  prompt's bound `t ≤ 21100 A_{j-1} + 15` does not fit the level budget, since there are at least
  `c_ord d_j` nominations. So, `t` stays a parameter.
* *The bank ratio of the one-piece exit.* Deriving `c_i ≤ (x^6 + ω) v_i(R)` from the share
  agreement of Section F.5 needs a lower bound on the anchor's share in the attaining row, which no
  stage records. It stays the hypothesis `hratio`, as in `OracleDenseFineCycleStage`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The root entrance

At the genuine root `j₀ = j` every row reads its own measure, so every incoming class is a single
row (`root_cls_inj`, `root_clsSet`). A class of one row has no heavy private title, since a heavy
title has at least `d_j ≥ 1000` readers (`heavyPrivateEdges_empty_of_root`). So, the private fit of
Appendix D has error `0` at the root (`fitC_b_root`), and the compression error of the preliminary
stage is only the larger matched-entry error (`bErrOf_root`). -/

section RootClasses

open LeanCubic.UpperBound.OracleDenseStockPrelim (clsSet fitC bErrOf)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **At the genuine root every row is its own class.** -/
lemma root_cls_inj (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) {i i' : Fin k}
    (h : inp.cls i = inp.cls i') : i = i' := by
  have h1 := hinp.root_identity hroot.symm i
  have h2 := hinp.root_identity hroot.symm i'
  rw [← h1, ← h2, h]

lemma root_clsSet (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) (i : Fin k) :
    clsSet inp (inp.cls i) = {i} := by
  ext a
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨root_cls_inj hinp hroot, fun h => h ▸ rfl⟩

lemma card_clsSet_le_one (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) (c : Fin inp.numCls) :
    (clsSet inp c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact root_cls_inj hinp hroot (ha.trans hb.symm)

/-- The heavy cutoff of a dense level is at least `1000`. -/
lemma thousand_le_dLev (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    1000 ≤ OracleDensePrelim.dLev inp :=
  (scaleConditions_inp hinp hdense).2.1

/-- **No class has a heavy private title at the root.** A private title of a one-row class has at
most one reader, and a heavy title has at least `d ≥ 2`. -/
theorem heavyPrivateEdges_empty_of_root (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) {d : ℕ}
    (hd : 2 ≤ d) (c : Fin inp.numCls) :
    inp.G.heavyPrivateEdges (clsSet inp c) d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨-, -, hpriv, hdeg⟩ := BipOpenGraph.mem_heavyPrivateEdges.mp he
  have h1 : inp.G.titleDeg e.2 ≤ 1 :=
    (Finset.card_le_card hpriv).trans (card_clsSet_le_one hinp hroot c)
  omega

/-- **The private fit has error `0` at the root.** -/
theorem fitC_b_root (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (sv : Fin k → ℝ) (c : Fin inp.numCls) :
    (fitC inp sv c).b = 0 := by
  have hd : 2 ≤ OracleDensePrelim.dLev inp := le_trans (by norm_num) (thousand_le_dLev hinp hdense)
  unfold OptimalPrivateFit.b OptimalPrivateFit.g
  rw [heavyPrivateEdges_empty_of_root hinp hroot hd c, Finset.empty_sdiff, fitMaxError_empty,
    mul_zero]

/-- **At the root the compression error is the larger matched-entry error.** -/
theorem bErrOf_root (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (fs : OracleDensePrelimFull.FullPrelimState n K k)
    (R : Fin 2 → OracleDenseStockPrelim.LayRec k) (i : Fin k) :
    bErrOf inp fs R i = max (OracleDenseStockPrelim.LayRec.mErr inp fs.M (R 0) i)
      (OracleDenseStockPrelim.LayRec.mErr inp fs.M (R 1) i) := by
  unfold bErrOf
  rw [fitC_b_root hinp hroot hdense, zero_mul, zero_add]

end RootClasses

/-! ### The heavy component of the reference buyer and the calibration

The cycles of the angle regime live in the heavy component of the reference buyer
(`refBuyers`): its buyer, every witness and every vertex of a cycle lie there
(`ref_mem_refBuyers`, `angle_wit_mem`, `cycle_buyer_mem`). The calibration of Lemma C.3 runs on
the heavy component of `heavyBuyer inp` (`calPart`), so we want the two components to agree. They
do when the reference buyer is `heavyBuyer inp` (`comp_of_heavyBuyer`), and this buyer has room
for the candidate heads (`rootHeavyDeg_of_heavyBuyer`). On that component, with positive reserves
and a passed calibration, every row values the calibration prefix `Z` between its reserve value
and twice it (`root_cal`). -/

section RefComp

open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta)
open LeanCubic.UpperBound.OracleDensePrelim (heavyBuyer dLev θLev)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The buyers of the reference buyer's heavy component at the cutoff `d_j`. -/
noncomputable abbrev refBuyers (inp : EnclosedLevelInput n K k) : Finset (Fin k) :=
  inp.G.compBuyers (GlobalComplexity.cutoffD K inp.j)
    (inp.G.heavyCompOf (GlobalComplexity.cutoffD K inp.j) (Sum.inl inp.r_ref))

lemma ref_mem_refBuyers : inp.r_ref ∈ refBuyers inp := BipOpenGraph.mem_compBuyers.mpr rfl

/-- Every vertex of a cycle in the reference buyer's component lies in that component. -/
lemma cycle_buyer_mem
    (C : AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref))
    (u : Fin C.len) : C.buyer u ∈ refBuyers inp :=
  (BipOpenGraph.mem_compSubgraph_edges.mp (C.mem_fwd u)).2

/-- Every reader of a heavy neighbor of the reference buyer lies in its component. -/
lemma reader_mem_refBuyers {h : Fin k}
    (hh : h ∈ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref) {i : Fin k}
    (hi : i ∈ inp.G.readers h) : i ∈ refBuyers inp :=
  BipOpenGraph.readers_subset_compBuyers hh hi

/-- The witness of every angle lies in the reference buyer's component. -/
lemma angle_wit_mem {σ : Type*} {cand : Finset (Fin k)} {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ}
    {e : ℝ} {q : ℕ} {pairOf : Fin q → σ} {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c e q pairOf head
      wit) (x : Fin q) : wit x ∈ refBuyers inp :=
  reader_mem_refBuyers (hA.head_nbr x) (BipOpenGraph.mem_readers.mpr (hA.wit_edge x))

/-- **The calibration runs on the reference buyer's component** when the reference buyer is
`heavyBuyer inp`. -/
lemma comp_of_heavyBuyer (href : inp.r_ref = heavyBuyer inp) {i : Fin k}
    (hi : i ∈ refBuyers inp) : i ∈ (mkMeta inp).compBuyers := by
  classical
  have h := BipOpenGraph.mem_compBuyers.mp hi
  simp only [mkMeta, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold OracleDenseStockPrelim.refComp
  rw [← href]
  exact h

/-- **The buyer `heavyBuyer inp` has room for the candidate heads**: at least `12 d_j + 2 K / d_j`
heavy neighbors, since it has more than `θ_j = ⌊100 K / T_j⌋`. -/
theorem rootHeavyDeg_of_heavyBuyer (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) (heavyBuyer inp) := by
  have hθ := OracleDensePrelim.heavyBuyer_spec hinp hdense
  have heq := OracleDenseStockPrelim.heavyBuyerDeg_eq (inp := inp) (heavyBuyer inp)
  set t := GlobalComplexity.scaleT inp.j with ht
  set deg := inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) (heavyBuyer inp)
  have hdeg : θLev inp < deg := by
    show θLev inp < inp.G.heavyBuyerDeg (dLev inp) (heavyBuyer inp)
    rw [heq]; exact hθ
  have ht0 : 0 < t := by rw [ht]; unfold GlobalComplexity.scaleT; positivity
  have hnat : 100 * K < deg * t := by
    have h1 : 100 * K < 100 * K / t * t + t := Nat.lt_div_mul_add ht0
    have h2 : 100 * K / t + 1 ≤ deg := hdeg
    have h3 : (100 * K / t + 1) * t ≤ deg * t := Nat.mul_le_mul_right t h2
    rw [add_mul, one_mul] at h3
    omega
  have hreal : 100 * (K : ℝ) / t < (deg : ℝ) := by
    have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
    rw [div_lt_iff₀ ht0']
    exact_mod_cast hnat
  have h := BipOpenGraph.candHeads_degree_of_scale (d := GlobalComplexity.cutoffD K inp.j) rfl hreal
    (two_K_div_le (scaleConditions_inp hinp hdense))
  omega

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank_normVal sv_pos)

variable {r : FinePrelimReady n K k}

/-- **The calibrated reserve values at the root** (Lemma C.3). With fine stock, positive reserves
and a passed calibration, every buyer of the calibration's component values `Z` between its
reserve value `c_i` and `2 c_i`, and `c_i > 0`. -/
theorem root_cal (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) {i : Fin k} (hi : i ∈ (mkMeta inp).compBuyers) :
    0 < resC r i ∧ resC r i ≤ inp.mval V i res.Z.toSet ∧
      inp.mval V i res.Z.toSet ≤ 2 * resC r i := by
  obtain ⟨-, -, hcal⟩ := hr.v2.cal_fine hfine
  obtain ⟨-, -, -, -, hlow, hhigh, -⟩ := hcal res (Option.mem_def.mpr hres)
  have hip : i ∈ OracleDenseC2Prelim.calPart inp r.v2.lay.S :=
    Finset.mem_filter.mpr ⟨hi, hpos i⟩
  have hl := hlow i hip
  have hh := hhigh hpass i hip
  have hsv := hr.v2.sv_eq
  have hW := hinp.mval_pos i
  rw [c2Bank_normVal hsv (sv_pos hinp hsv)] at hl hh
  have hc : resC r i = r.v2.lay.S.bVal i * inp.mval V i inp.W_slot.toSet := hr.v2.c0_eq i
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact mul_pos (hpos i) hW
  · rw [hc]; rwa [le_div_iff₀ hW] at hl
  · rw [hc]
    rw [div_le_iff₀ hW] at hh
    linarith

/-- The calibration prefix lies in the calibration host. -/
lemma root_Z_sub (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res) :
    res.Z.toSet ⊆ r.v2.lay.S.specialSlots.calHostZ.toSet := by
  obtain ⟨-, -, hcal⟩ := hr.v2.cal_fine hfine
  exact (hcal res (Option.mem_def.mpr hres)).1

/-- **The membership facts of the cycle regime**, for every buyer of the reference buyer's component
when it is the calibration's component. -/
theorem root_cal_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers) {i : Fin k}
    (hi : i ∈ refBuyers inp) :
    0 < resC r i ∧ resC r i ≤ inp.mval V i res.Z.toSet ∧
      inp.mval V i res.Z.toSet ≤ 2 * resC r i :=
  root_cal hinp hr hfine hres hpass hpos (hcomp i hi)

/-- The reference buyer values the calibration prefix positively. -/
lemma root_Z_ref_pos (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers) :
    0 < inp.mval V inp.r_ref res.Z.toSet := by
  obtain ⟨h0, h1, -⟩ := root_cal_ref hinp hr hfine hres hpass hpos hcomp ref_mem_refBuyers
  linarith

end RefComp

/-! ### The child's reader at the root

At the root, every row is its own class, so two rows share the child's reader only if they lie in
one retained heavy component. We want the reference buyer to read for its whole component
(`rootRef`). If the reference buyer's component is retained, every buyer of it is linked to the
reference buyer (`rootRef_eq_ref`). A buyer outside the retained components is linked to nobody, so
it reads for itself (`rootRef_eq_self`). -/

section RootRef

open LeanCubic.UpperBound.OracleDensePrelim (repsReach root linkGraph InRetained heavyBuyer dLev
  θLev mem_repsReach reachable_of_link root_mem)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

open Classical in
/-- **The child's reader at the root**: the reference buyer for every row linked to it, and the
least linked representative otherwise. -/
noncomputable def rootRef (inp : EnclosedLevelInput n K k) (a : Fin k) : Fin k :=
  if inp.r_ref ∈ repsReach inp a then inp.r_ref else root inp a

/-- The reference buyer's component is retained when it is `heavyBuyer inp`. -/
lemma inRetained_ref_of_heavyBuyer (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (href : inp.r_ref = heavyBuyer inp) :
    InRetained inp inp.r_ref :=
  ⟨inp.r_ref, SimpleGraph.Reachable.refl _, by
    rw [href]; exact OracleDensePrelim.heavyBuyer_spec hinp hdense⟩

/-- The reference buyer's component is retained when it has the largest heavy degree. -/
lemma inRetained_ref_of_argmax (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k)
    (href : inp.r_ref = heavyArgmax inp.G (GlobalComplexity.cutoffD K inp.j) hk) :
    InRetained inp inp.r_ref := by
  refine ⟨inp.r_ref, SimpleGraph.Reachable.refl _, ?_⟩
  have h1 := OracleDensePrelim.heavyBuyer_spec hinp hdense
  have h2 := heavyArgmax_max inp.G (GlobalComplexity.cutoffD K inp.j) hk (heavyBuyer inp)
  rw [← href] at h2
  have e1 := OracleDenseStockPrelim.heavyBuyerDeg_eq (inp := inp) (heavyBuyer inp)
  have e2 := OracleDenseStockPrelim.heavyBuyerDeg_eq (inp := inp) inp.r_ref
  show θLev inp < GlobalComplexity.heavyDeg inp.G (dLev inp) inp.r_ref
  have h2' : inp.G.heavyBuyerDeg (dLev inp) (heavyBuyer inp) ≤
      inp.G.heavyBuyerDeg (dLev inp) inp.r_ref := h2
  rw [e1, e2] at h2'
  omega

/-- **Every buyer of a retained reference component reads in the reference buyer's measure.** -/
theorem rootRef_eq_ref (hinp : inp.Valid j₀ V) (hret : InRetained inp inp.r_ref) {a : Fin k}
    (ha : a ∈ refBuyers inp) : rootRef inp a = inp.r_ref := by
  have hc := BipOpenGraph.mem_compBuyers.mp ha
  have hreach : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Reachable (Sum.inl a)
      (Sum.inl inp.r_ref) := SimpleGraph.ConnectedComponent.exact hc
  have hretA : InRetained inp a :=
    (GlobalComplexity.isRetainedComp_iff_of_reachable hreach).mpr hret
  have hlink := reachable_of_link inp (Or.inr ⟨hretA, hreach⟩)
  have hmem : inp.r_ref ∈ repsReach inp a := mem_repsReach.mpr ⟨hinp.ref_rep, hlink⟩
  simp only [rootRef, hmem, ↓reduceIte]

/-- At the root, a row outside the retained components is linked to nobody. -/
lemma linkReach_eq_of_not_retained (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) {a b : Fin k}
    (ha : ¬ InRetained inp a) (h : (linkGraph inp).Reachable a b) : b = a := by
  have hiso : ∀ b, ¬ (linkGraph inp).Adj a b := by
    intro b hadj
    obtain ⟨hne, hl⟩ := (SimpleGraph.fromRel_adj _ a b).mp hadj
    rcases hl with (hc | ⟨hra, -⟩) | (hc | ⟨hrb, hrch⟩)
    · exact hne (root_cls_inj hinp hroot hc)
    · exact ha hra
    · exact hne (root_cls_inj hinp hroot hc).symm
    · exact ha ((GlobalComplexity.isRetainedComp_iff_of_reachable hrch).mp hrb)
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

/-- **A row outside the retained components reads for itself.** -/
theorem rootRef_eq_self (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) {a : Fin k}
    (ha : ¬ InRetained inp a) : rootRef inp a = a := by
  unfold rootRef
  split_ifs with h
  · exact linkReach_eq_of_not_retained hinp hroot ha (mem_repsReach.mp h).2
  · exact linkReach_eq_of_not_retained hinp hroot ha
      (mem_repsReach.mp (root_mem hinp.rep_cls a)).2

end RootRef

/-! ## Part 2: Short cycles, back titles and the orientation of the cycles

Lemma E.1 packs the angles into edge-disjoint cycles of total length at most `3 k`
(`BipOpenGraph.matched_angles_pack_cycles`). So, at most one of them has length `k` or more, and the
others leave a title of `Fin k` unused, which serves as the back of the cycle's pair
(`short_angles_cycles`, `exists_backTitle`). We then want to orient the cycles. Reversing a cycle
keeps its edges and negates its alternating sum (`revCycle`, `edgeSet_revCycle`,
`altSum_revCycle`). A change of a table at one backward edge of a cycle changes its alternating sum
by exactly that change (`altSum_sub_of_agree`). So, if flipping the pair of each cycle moves the
alternating sum of that cycle by at least `g`, the averaging of Section E.3 gives an orientation
under which at least half of the cycles, suitably reversed, have alternating sum at least `g / 2`
(`orient_cycles`). -/

section Reverse

variable {Buyer Title : Type*} {G : BipOpenGraph Buyer Title}

/-- The index `-u mod L` of the reversed cycle. -/
def revIdx {L : ℕ} (hL : 1 ≤ L) (u : Fin L) : Fin L := ⟨(L - u.val) % L, Nat.mod_lt _ (by omega)⟩

lemma revIdx_invol {L : ℕ} (hL : 1 ≤ L) (u : Fin L) : revIdx hL (revIdx hL u) = u := by
  ext
  show (L - (L - u.val) % L) % L = u.val
  by_cases h0 : u.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have h1 : (L - u.val) % L = L - u.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show L - (L - u.val) = u.val by omega, Nat.mod_eq_of_lt u.isLt]

lemma revIdx_injective {L : ℕ} (hL : 1 ≤ L) : Function.Injective (revIdx hL) := fun u v h => by
  rw [← revIdx_invol hL u, h, revIdx_invol]

/-- The reversal as a permutation of the positions. -/
def revPerm {L : ℕ} (hL : 1 ≤ L) : Equiv.Perm (Fin L) :=
  Function.Involutive.toPerm (revIdx hL) (revIdx_invol hL)

lemma next_revIdx_next {L : ℕ} (hL : 1 ≤ L) (u : Fin L) :
    BipOpenGraph.cyclicNextPerm hL (revIdx hL (BipOpenGraph.cyclicNextPerm hL u)) =
      revIdx hL u := by
  ext
  show ((L - (u.val + 1) % L) % L + 1) % L = (L - u.val) % L
  by_cases h : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show L - (u.val + 1) < L by omega),
      show L - (u.val + 1) + 1 = L - u.val by omega]
  · have heq : u.val + 1 = L := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add, show L - u.val = 1 by omega]

/-- **The reversed cycle**: the backward edges of `C` become its forward edges. -/
def revCycle (C : AltCycle G) : AltCycle G where
  len := C.len
  hlen := C.hlen
  buyer u := C.buyer (C.next (revIdx C.hlen u))
  title u := C.title (revIdx C.hlen u)
  buyer_injective := fun _ _ h =>
    revIdx_injective C.hlen (C.next.injective (C.buyer_injective h))
  title_injective := fun _ _ h => revIdx_injective C.hlen (C.title_injective h)
  mem_fwd u := C.mem_bwd (revIdx C.hlen u)
  mem_bwd u := by
    have e : C.next (revIdx C.hlen (BipOpenGraph.cyclicNextPerm C.hlen u)) = revIdx C.hlen u :=
      next_revIdx_next C.hlen u
    show (C.buyer (C.next (revIdx C.hlen (BipOpenGraph.cyclicNextPerm C.hlen u))),
      C.title (revIdx C.hlen u)) ∈ G.edges
    rw [e]
    exact C.mem_fwd _

lemma len_revCycle (C : AltCycle G) : (revCycle C).len = C.len := rfl

lemma revCycle_next_buyer (C : AltCycle G) (u : Fin (revCycle C).len) :
    (revCycle C).buyer ((revCycle C).next u) = C.buyer (revIdx C.hlen u) := by
  show C.buyer (C.next (revIdx C.hlen (BipOpenGraph.cyclicNextPerm C.hlen u))) = _
  rw [show C.next (revIdx C.hlen (BipOpenGraph.cyclicNextPerm C.hlen u)) = revIdx C.hlen u from
    next_revIdx_next C.hlen u]

/-- **Reversing a cycle keeps its edges.** -/
lemma edgeSet_revCycle [DecidableEq Buyer] [DecidableEq Title] (C : AltCycle G) :
    (revCycle C).edgeSet = C.edgeSet := by
  unfold AltCycle.edgeSet
  rw [Finset.union_comm]
  congr 1
  · ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨revIdx C.hlen u, by rw [revCycle_next_buyer]; rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨revIdx C.hlen v, ?_⟩
      rw [revCycle_next_buyer]
      show (C.buyer (revIdx C.hlen (revIdx C.hlen v)), C.title (revIdx C.hlen (revIdx C.hlen v))) = _
      rw [revIdx_invol]
  · ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨revIdx C.hlen u, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨revIdx C.hlen v, ?_⟩
      show (C.buyer (C.next (revIdx C.hlen (revIdx C.hlen v))),
        C.title (revIdx C.hlen (revIdx C.hlen v))) = _
      rw [revIdx_invol]

/-- **Reversing a cycle negates its alternating sum.** -/
lemma altSum_revCycle (C : AltCycle G) (A : Buyer → Title → ℝ) :
    (revCycle C).altSum A = - C.altSum A := by
  unfold AltCycle.altSum
  have e1 : ∀ u : Fin (revCycle C).len,
      A ((revCycle C).buyer u) ((revCycle C).title u) -
        A ((revCycle C).buyer ((revCycle C).next u)) ((revCycle C).title u) =
      (fun v : Fin C.len => A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v))
        (revPerm C.hlen u) := by
    intro u
    rw [revCycle_next_buyer]
    rfl
  have e2 : (∑ u : Fin C.len,
      (fun v : Fin C.len => A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v))
        (revPerm C.hlen u)) =
      ∑ v : Fin C.len, (A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v)) :=
    Equiv.sum_comp (revPerm C.hlen)
      (fun v : Fin C.len => A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v))
  calc (∑ u : Fin (revCycle C).len, (A ((revCycle C).buyer u) ((revCycle C).title u) -
        A ((revCycle C).buyer ((revCycle C).next u)) ((revCycle C).title u)))
      = ∑ u : Fin C.len,
          (fun v : Fin C.len => A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v))
            (revPerm C.hlen u) := Finset.sum_congr rfl fun u _ => e1 u
    _ = ∑ v : Fin C.len, (A (C.buyer (C.next v)) (C.title v) - A (C.buyer v) (C.title v)) := e2
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring

/-- On a cycle of length at least `2`, the next position differs from the current one. -/
lemma next_ne_self (C : AltCycle G) (h2 : 2 ≤ C.len) (u : Fin C.len) : C.next u ≠ u := by
  intro h
  have hv : (u.val + 1) % C.len = u.val := congrArg Fin.val h
  by_cases hlt : u.val + 1 < C.len
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : u.val + 1 = C.len := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- **A change at one backward edge.** If two tables agree on every forward edge of the cycle and
on every backward edge except `(b_{u₀+1}, t_{u₀})`, the alternating sums differ by the change
there, with the opposite sign. -/
theorem altSum_sub_of_agree (C : AltCycle G) (A B : Buyer → Title → ℝ) (u₀ : Fin C.len)
    (hfwd : ∀ u, A (C.buyer u) (C.title u) = B (C.buyer u) (C.title u))
    (hbwd : ∀ u, u ≠ u₀ →
      A (C.buyer (C.next u)) (C.title u) = B (C.buyer (C.next u)) (C.title u)) :
    C.altSum A - C.altSum B =
      B (C.buyer (C.next u₀)) (C.title u₀) - A (C.buyer (C.next u₀)) (C.title u₀) := by
  unfold AltCycle.altSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u₀]
  · rw [hfwd u₀]; ring
  · intro u _ hu
    rw [hfwd u, hbwd u hu, sub_self]
  · intro h; exact absurd (Finset.mem_univ u₀) h

/-- **The orientation of the cycles** (Section E.3, by `exists_orientation_half_cycles_pass`).
If flipping the pair of each cycle moves that cycle's alternating sum by at least `g`, then some
orientation `e` has a set `P` of at least half of the cycles, each of which, kept or reversed,
has alternating sum at least `g / 2` under `e`. -/
theorem orient_cycles [DecidableEq Buyer] [DecidableEq Title] {c : ℕ} (C : Fin c → AltCycle G)
    (T : (Fin c → Bool) → Buyer → Title → ℝ) {g : ℝ}
    (hFlip : ∀ (s : Fin c) (e : Fin c → Bool),
      g ≤ |(C s).altSum (T (Function.update e s (!e s))) - (C s).altSum (T e)|) :
    ∃ (e : Fin c → Bool) (P : Finset (Fin c)), c ≤ 2 * P.card ∧
      ∀ s ∈ P, ∃ C' : AltCycle G, C'.edgeSet = (C s).edgeSet ∧ C'.len = (C s).len ∧
        g / 2 ≤ C'.altSum (T e) := by
  classical
  obtain ⟨e, hc, -⟩ := AltCycle.exists_orientation_half_cycles_pass C T hFlip
  refine ⟨e, _, hc, fun s hs => ?_⟩
  have hs' := (Finset.mem_filter.mp hs).2
  by_cases hsign : 0 ≤ (C s).altSum (T e)
  · exact ⟨C s, rfl, rfl, by rwa [abs_of_nonneg hsign] at hs'⟩
  · push Not at hsign
    refine ⟨revCycle (C s), edgeSet_revCycle _, rfl, ?_⟩
    rw [altSum_revCycle]
    rwa [abs_of_neg hsign] at hs'

end Reverse

/-! ### Short cycles and their back titles -/

section ShortCycles

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The short cycles of the angle regime** (Lemma E.1 and Section E.3). Lemma E.1 packs the
angles into edge-disjoint cycles of the reference buyer's component whose doubled lengths sum to at
most `|𝓡| + 2 |titles| ≤ 3 k`. So, at most one cycle has length `k` or more. Dropping it leaves at
least `2 c_ord d_j` cycles, each through its own designated angle and of length below `k`. -/
theorem short_angles_cycles (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {σ : Type*} {cand : Finset (Fin k)} {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ} {e : ℝ} {q : ℕ}
    {pairOf : Fin q → σ} {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c e q pairOf head
      wit) :
    ∃ (c₂ : ℕ) (cyc : Fin c₂ →
        AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref))
      (which : Fin c₂ ↪ Fin q),
      2 * TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c₂ : ℝ) ∧
      (∀ x, (cyc x).len < k) ∧
      (∀ x : Fin c₂, ∃ h2 : 2 ≤ (cyc x).len,
        (cyc x).buyer ⟨0, by omega⟩ = inp.r_ref ∧
        (cyc x).title ⟨0, by omega⟩ = head (which x) ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = wit (which x)) ∧
      Pairwise (fun x₁ x₂ : Fin c₂ => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j with hd_def
  have hs := scaleConditions_inp hinp hdense
  have hd1000 : 1000 ≤ d := hs.2.1
  have hd : 0 < d := by omega
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hinp.k_le
  obtain ⟨c, cycles, whichA, hcount, hstart, hdisj, hsum⟩ := inp.G.matched_angles_pack_cycles hd hB
    inp.r_ref head hA.head_inj hA.head_nbr wit hA.wit_ne hA.wit_edge hA.second
  have hk := hinp.two_le_k
  have hR : (inp.G.compBuyers d (inp.G.heavyCompOf d (Sum.inl inp.r_ref))).card ≤ k := by
    simpa using Finset.card_le_univ (inp.G.compBuyers d (inp.G.heavyCompOf d (Sum.inl inp.r_ref)))
  have hT : ((inp.G.compSubgraph d inp.r_ref).edges.image Prod.snd).card ≤ k := by
    simpa using Finset.card_le_univ ((inp.G.compSubgraph d inp.r_ref).edges.image Prod.snd)
  have hsum3 : ∑ x : Fin c, 2 * (cycles x).len ≤ 3 * k := by omega
  set S := Finset.univ.filter (fun x : Fin c => (cycles x).len < k) with hS
  set L := Finset.univ.filter (fun x : Fin c => ¬ (cycles x).len < k) with hL
  have hLcard : L.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin c)))
      (fun x _ _ => Nat.zero_le (2 * (cycles x).len))
    rw [Finset.sum_pair hab] at h1
    omega
  have hcard : S.card + L.card = c := by
    rw [hS, hL, Finset.card_filter_add_card_filter_not]; simp
  let eS := S.equivFin
  refine ⟨S.card, fun x => cycles (eS.symm x).1,
    ⟨fun x => whichA (eS.symm x).1, fun x y h => eS.symm.injective (Subtype.ext (whichA.injective h))⟩,
    ?_, fun x => (Finset.mem_filter.mp (eS.symm x).2).2, fun x => hstart (eS.symm x).1,
    fun x y hxy => hdisj fun h => hxy (eS.symm.injective (Subtype.ext h))⟩
  have h1 : q ≤ 8 * c + K / d := by omega
  have h1' : (q : ℝ) ≤ 8 * (c : ℝ) + ((K / d : ℕ) : ℝ) := by exact_mod_cast h1
  have hKd : ((K / d : ℕ) : ℝ) ≤ (d : ℝ) / 10000 := Nat.cast_div_le.trans hs.2.2.2.1
  have h2 : (d : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast hA.d_le
  have h3 : (1000 : ℝ) ≤ d := by exact_mod_cast hd1000
  have h4 : (c : ℝ) ≤ (S.card : ℝ) + 1 := by
    have : c ≤ S.card + 1 := by omega
    exact_mod_cast this
  unfold TK.c_ord_trial
  linarith

/-- **A short cycle leaves a title unused**, since it visits fewer than `k` titles. -/
lemma exists_backTitle {Buyer : Type*} {G : BipOpenGraph Buyer (Fin k)} (C : AltCycle G)
    (h : C.len < k) : ∃ t : Fin k, ∀ u, C.title u ≠ t := by
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective C.title := fun t => hno t
  have := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fin] at this
  omega

end ShortCycles

/-! ### The sites of the cycle pairs

Before the layouts are cut, we place the pair of every short cycle at its head and at a back title
outside the cycle (Section E.3, "the remaining arm goes to a title outside the cycle"). Then
flipping the pair of a cycle changes, among the entries of that cycle, only the entry of its
witness at the head (`altSum_sub_of_agree`). The choice uses only the recorded arm readings and
reserve values, so it is a rule of the preliminary stage (`OracleDensePrelimV2.SiteRule`). -/

section Sites

open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)

variable {n K k : ℕ}

/-- The data of the cycle sites: for every short cycle `x`, its pair, its head, its back title
and the witness of its angle. -/
structure CycleSites (k nf : ℕ) where
  c₂ : ℕ
  pr : Fin c₂ → Fin nf
  hd : Fin c₂ → Fin k
  bk : Fin c₂ → Fin k
  wt : Fin c₂ → Fin k
  pr_inj : Function.Injective pr

/-- What makes cycle sites valid for an entrance: the angles of the regime with the tolerance
`e_in`, their short cycles in the reference buyer's component, and the back titles outside the
cycles. Here `Δ` and `c` are the recorded arm differences and reserve values. -/
def CycleSites.Good (inp : EnclosedLevelInput n K k) {nf : ℕ} (Δ : Fin nf → Fin k → ℝ)
    (c : Fin k → ℝ) (D : CycleSites k nf) : Prop :=
  ∃ (cand : Finset (Fin k)) (q : ℕ) (pairOf : Fin q → Fin nf) (head wit : Fin q → Fin k)
    (cyc : Fin D.c₂ → AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref))
    (which : Fin D.c₂ ↪ Fin q),
    AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c (eIn k) q pairOf head
      wit ∧
    2 * TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (D.c₂ : ℝ) ∧
    (∀ x, (cyc x).len < k) ∧
    (∀ x : Fin D.c₂, ∃ h2 : 2 ≤ (cyc x).len,
      (cyc x).buyer ⟨0, by omega⟩ = inp.r_ref ∧
      (cyc x).title ⟨0, by omega⟩ = head (which x) ∧
      (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = wit (which x)) ∧
    Pairwise (fun x₁ x₂ : Fin D.c₂ => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) ∧
    (∀ x, D.pr x = pairOf (which x)) ∧ (∀ x, D.hd x = head (which x)) ∧
    (∀ x u, (cyc x).title u ≠ D.bk x) ∧ (∀ x, D.wt x = wit (which x))

open Classical in
/-- The sites of the cycle data: the pair of cycle `x` at its head and its back title, every other
pair at the depot `dep`. -/
noncomputable def CycleSites.site {nf : ℕ} (D : CycleSites k nf) (dep : Fin k) :
    Fin nf → Fin 2 → Fin k :=
  fun s b => if h : ∃ x, D.pr x = s then (if b = 0 then D.hd h.choose else D.bk h.choose) else dep

lemma CycleSites.site_pr {nf : ℕ} (D : CycleSites k nf) (dep : Fin k) (x : Fin D.c₂) :
    D.site dep (D.pr x) 0 = D.hd x ∧ D.site dep (D.pr x) 1 = D.bk x := by
  classical
  have hex : ∃ y, D.pr y = D.pr x := ⟨x, rfl⟩
  have hy : hex.choose = x := D.pr_inj hex.choose_spec
  unfold CycleSites.site
  simp only [hex, ↓reduceDIte, hy]
  exact ⟨rfl, rfl⟩

/-- **What good cycle sites give the low window**: at most `k` cycles, and the witness of every
cycle lies in the reference buyer's component and reads its pair's difference above `e_in c_w`. -/
lemma CycleSites.Good.facts {inp : EnclosedLevelInput n K k} {nf : ℕ} {Δ : Fin nf → Fin k → ℝ}
    {c : Fin k → ℝ} {D : CycleSites k nf} (hD : D.Good inp Δ c) :
    D.c₂ ≤ k ∧ (∀ x, D.wt x ∈ refBuyers inp) ∧ ∀ x, eIn k * c (D.wt x) < |Δ (D.pr x) (D.wt x)| := by
  obtain ⟨cand, q, pairOf, head, wit, cyc, which, hA, -, -, -, -, hpr, -, -, hwt⟩ := hD
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · have h1 := Fintype.card_le_of_injective which which.injective
    have h2 := Fintype.card_le_of_injective head hA.head_inj
    simp only [Fintype.card_fin] at h1 h2
    omega
  · rw [hwt x]; exact angle_wit_mem hA _
  · rw [hwt x, hpr x]; exact hA.gap _

/-- **Good cycle sites exist in the angle regime** at a dense level: take the short cycles of
`short_angles_cycles` and a back title of each. -/
theorem exists_good_sites {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) {nf : ℕ}
    {Δ : Fin nf → Fin k → ℝ} {c : Fin k → ℝ} {cand : Finset (Fin k)} {q : ℕ}
    {pairOf : Fin q → Fin nf} {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand Δ c (eIn k) q pairOf
      head wit) :
    ∃ D : CycleSites k nf, D.Good inp Δ c := by
  classical
  obtain ⟨c₂, cyc, which, hcount, hlen, hstart, hdisj⟩ := short_angles_cycles hinp hdense hA
  refine ⟨⟨c₂, fun x => pairOf (which x), fun x => head (which x),
    fun x => (exists_backTitle (cyc x) (hlen x)).choose, fun x => wit (which x),
    fun x y h => which.injective (hA.pair_inj h)⟩,
    cand, q, pairOf, head, wit, cyc, which, hA, hcount, hlen, hstart, hdisj,
    fun _ => rfl, fun _ => rfl, fun x => (exists_backTitle (cyc x) (hlen x)).choose_spec,
    fun _ => rfl⟩

open Classical in
/-- **The site rule of the root nonneutral cycle regime.** From the recorded arm readings `fg`
and reserve values `bVal · sv`, it places the pairs of good cycle sites at their heads and back
titles, and every arm at the depot when there are none. -/
noncomputable def rootCycleSites : OracleDensePrelimV2.SiteRule n K k :=
  fun inp _ S sv fg _ =>
    if h : ∃ D : CycleSites k S.numForeground,
        D.Good inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i) then
      h.choose.site (depot₀ inp)
    else fun _ _ => depot₀ inp

/-- **What the site rule guarantees**: in the angle regime of the recorded readings, the sites are
those of good cycle sites. -/
theorem rootCycleSites_spec (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (S : PreparedStock (OracleDenseC2Prelim.stockP inp hk)) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (hgood : ∃ D : CycleSites k S.numForeground,
      D.Good inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i)) :
    ∃ D : CycleSites k S.numForeground,
      D.Good inp (fun s i => (fg i s).1 - (fg i s).2) (fun i => S.bVal i * sv i) ∧
      rootCycleSites inp hk S sv fg zc = D.site (depot₀ inp) := by
  classical
  refine ⟨hgood.choose, hgood.choose_spec, ?_⟩
  unfold rootCycleSites
  simp only [hgood, ↓reduceDIte]

end Sites

/-! ### Orienting the cycle pairs

The table that the reference buyer reads depends on the orientation of the pairs. We want to know
when the averaging of Section E.3 applies to the cycles of good sites. Flipping the pair of cycle
`x` moves its arms between the head and the back title. So, suppose that a flip changes no entry
outside these two columns, leaves the reference buyer's entry at the head alone, and moves the
witness's entry at the head by at least `g`. Since the back title lies outside the cycle and the
head is its title at position `0`, the flip then moves the cycle's alternating sum by exactly the
witness's change (`altSum_sub_of_agree`). So, the averaging gives an orientation under which at least
half of the cycles, kept or reversed, have alternating sum at least `g / 2`
(`cycleSites_orient`). In the construction of Section F.4, the face debits of the witness are the
two marks of the low window, and the change at her entry is the reference value of the interval
between them, at least `u_fee v_r(Z)` once the low window passes. -/

section OrientSites

variable {k : ℕ}

open Classical in
/-- An orientation of the pairs from an orientation of the cycles: the pair of cycle `x` takes
the bit of `x`, every other pair keeps `false`. -/
noncomputable def CycleSites.lift {nf : ℕ} (D : CycleSites k nf) (ε : Fin D.c₂ → Bool) :
    Fin nf → Bool :=
  fun s => if h : ∃ x, D.pr x = s then ε h.choose else false

lemma CycleSites.lift_pr {nf : ℕ} (D : CycleSites k nf) (ε : Fin D.c₂ → Bool) (x : Fin D.c₂) :
    D.lift ε (D.pr x) = ε x := by
  classical
  have hex : ∃ y, D.pr y = D.pr x := ⟨x, rfl⟩
  have hy : hex.choose = x := D.pr_inj hex.choose_spec
  unfold CycleSites.lift
  simp only [hex, ↓reduceDIte, hy]

lemma CycleSites.lift_update {nf : ℕ} (D : CycleSites k nf) (ε : Fin D.c₂ → Bool)
    (x : Fin D.c₂) (b : Bool) :
    D.lift (Function.update ε x b) = Function.update (D.lift ε) (D.pr x) b := by
  classical
  funext s
  by_cases hs : ∃ y, D.pr y = s
  · obtain ⟨y, rfl⟩ := hs
    rw [CycleSites.lift_pr]
    by_cases hxy : y = x
    · subst hxy; simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne (fun h => hxy (D.pr_inj h)),
        CycleSites.lift_pr]
  · have hne : s ≠ D.pr x := fun h => hs ⟨x, h.symm⟩
    rw [Function.update_of_ne hne]
    unfold CycleSites.lift
    simp only [hs, ↓reduceDIte]

/-- **The cycles of good sites can be oriented** (Sections E.3 and F.4). Let a table depend on
the orientation of the pairs so that flipping the pair of a cycle changes only the columns of its
head and back title, keeps the reference buyer's entry at the head, and moves the witness's entry
at the head by at least `g`. Then some orientation of the cycles has at least half of them, kept
or reversed, with alternating sum at least `g / 2`. -/
theorem cycleSites_orient {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {nf : ℕ}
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
    ∃ (ε : Fin D.c₂ → Bool) (P : Finset (Fin D.c₂)), D.c₂ ≤ 2 * P.card ∧
      ∀ x ∈ P, ∃ C' : AltCycle G, C'.edgeSet = (cyc x).edgeSet ∧
        C'.len = (cyc x).len ∧ g / 2 ≤ C'.altSum (T (D.lift ε)) := by
  classical
  refine orient_cycles cyc (fun ε => T (D.lift ε)) fun x ε => ?_
  obtain ⟨h2, h0, hh, hw⟩ := hstart x
  set u₀ : Fin (cyc x).len := ⟨0, by omega⟩
  set e := D.lift ε
  have hlift : D.lift (Function.update ε x (!ε x)) = Function.update e (D.pr x) (!e (D.pr x)) := by
    have hp : e (D.pr x) = ε x := CycleSites.lift_pr D ε x
    rw [CycleSites.lift_update, hp]
  rw [hlift]
  have hcol : ∀ u, u ≠ u₀ → (cyc x).title u ≠ D.hd x := fun u hu h => by
    rw [← hh] at h; exact hu ((cyc x).title_injective h)
  have hdiff := altSum_sub_of_agree (cyc x) (T (Function.update e (D.pr x) (!e (D.pr x))))
    (T e) u₀ (fun u => ?_) (fun u hu => hloc e x _ _ _ (hcol u hu) (hback x u))
  · rw [hdiff, hw, hh, abs_sub_comm]
    exact hwit e x
  · by_cases hu : u = u₀
    · subst hu; rw [h0, hh]; exact href e x _
    · exact hloc e x _ _ _ (hcol u hu) (hback x u)

end OrientSites

/-! ## Part 3: The low window of the cycle regime at the root

In each angle `x` of the cycle regime, the witness `w_x` marks two face debits of her pair `s_x` on
the working slot `W_0` of layout `0` (Section F.4). We want both targets to lie in `[0, v_w(W_0)]`.
The reference buyer reads both arms at the same value, so we first compare every row's recorded
arm readings with hers, without a query. A row that misses by more than `δ_raw = N^{-8300}` gives a
verified discrepancy on the arm (`fgPick_sem`). Otherwise the targets `δ_raw + a_r - a_w` lie in
`[0, 2 δ_raw]`, which fits in `W_0` (`faceT_bounds`). Then every row reads `W_0` and the stage of
`OracleDenseFineCycleStage` runs with `u = u_fee` and `ε = e_in` (`rootLow`). The membership facts
of Part 1 discharge its hypotheses (`rootLow_spec`). -/

section LowRoot

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank c2Bank_normVal sv_pos δS atom AIdx
  disj_atoms atom_sub yp yp_def c_yp_le yp_pos)
open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta readRows readRows_spec)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- The working slot of layout `0`. -/
noncomputable def W0 (r : FinePrelimReady n K k) : CakeSlot := atom r.v2.lay.S (.sp 0)

/-- Row `i`'s two arm readings of pair `s`, in units of the working slot. -/
noncomputable def armN (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    ℝ × ℝ :=
  ((r.v2.fgRead i s).1 / r.v2.full.sv i, (r.v2.fgRead i s).2 / r.v2.full.sv i)

/-- Every row reads both arms of every pair within `δ_raw` of the reference buyer. -/
def FgOK (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) : Prop :=
  ∀ s i, |(armN r s i).1 - (armN r s inp.r_ref).1| ≤ δS k ∧
    |(armN r s i).2 - (armN r s inp.r_ref).2| ≤ δS k

/-- The discrepancy of a row that misses the reference buyer on an arm. -/
noncomputable def fgPick (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s : Fin r.v2.lay.S.numForeground) (i : Fin k) : EnclosedLevelOutcome k :=
  if δS k < |(armN r s i).1 - (armN r s inp.r_ref).1| then
    .discrepancy (r.v2.lay.S.fgLeft s) i inp.r_ref
  else .discrepancy (r.v2.lay.S.fgRight s) i inp.r_ref

lemma armN_eq (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    armN r s i = (inp.mval V i (r.v2.lay.S.fgLeft s).toSet / inp.mval V i inp.W_slot.toSet,
      inp.mval V i (r.v2.lay.S.fgRight s).toSet / inp.mval V i inp.W_slot.toSet) := by
  unfold armN; rw [hr.v2.fgRead_eq, hr.v2.sv_eq]

/-- **A missed arm is a verified discrepancy.** -/
theorem fgPick_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s : Fin r.v2.lay.S.numForeground} {i : Fin k}
    (h : ¬ (|(armN r s i).1 - (armN r s inp.r_ref).1| ≤ δS k ∧
      |(armN r s i).2 - (armN r s inp.r_ref).2| ≤ δS k)) :
    (fgPick inp r s i).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hδ := OracleDenseC2Prelim.δt_le_δS hk1
  have hsub := hr.v2.stock_valid.hFgSub s
  have e1 := armN_eq hr s i
  have e2 := armN_eq hr s inp.r_ref
  unfold fgPick
  split_ifs with h1
  · refine ⟨hsub.1, ?_⟩
    rw [disc_thr_eq]
    rw [e1, e2] at h1
    linarith
  · refine ⟨hsub.2, ?_⟩
    rw [disc_thr_eq]
    have h2 : δS k < |(armN r s i).2 - (armN r s inp.r_ref).2| := by
      by_contra h2; push Not at h2 h1; exact h ⟨h1, h2⟩
    rw [e1, e2] at h2
    linarith

lemma fgPick_disc (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    ∃ D i₁ i₂, fgPick inp r s i = .discrepancy D i₁ i₂ := by
  unfold fgPick; split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

open Classical in
/-- The discrepancy of the first row and pair that miss the arm comparison. -/
noncomputable def fgBad (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    EnclosedLevelOutcome k :=
  if h : ∃ p : Fin r.v2.lay.S.numForeground × Fin k,
      ¬ (|(armN r p.1 p.2).1 - (armN r p.1 inp.r_ref).1| ≤ δS k ∧
        |(armN r p.1 p.2).2 - (armN r p.1 inp.r_ref).2| ≤ δS k) then
    fgPick inp r h.choose.1 h.choose.2
  else .discrepancy inp.W_slot inp.r_ref inp.r_ref

/-- **When the arm comparison fails, its discrepancy is verified.** -/
theorem fgBad_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (h : ¬ FgOK inp r) :
    (fgBad inp r).Sem C_w V inp ∧ ∃ D i₁ i₂, fgBad inp r = .discrepancy D i₁ i₂ := by
  classical
  have hex : ∃ p : Fin r.v2.lay.S.numForeground × Fin k,
      ¬ (|(armN r p.1 p.2).1 - (armN r p.1 inp.r_ref).1| ≤ δS k ∧
        |(armN r p.1 p.2).2 - (armN r p.1 inp.r_ref).2| ≤ δS k) := by
    unfold FgOK at h; push Not at h
    obtain ⟨s, i, hi⟩ := h
    refine ⟨(s, i), fun hc => ?_⟩
    exact absurd hc.2 (not_le.mpr (hi hc.1))
  unfold fgBad
  rw [dite_eq_left hex]
  exact ⟨fgPick_sem hinp hr hex.choose_spec, fgPick_disc _ _ _ _⟩

/-- The face-debit target of arm `b` of pair `s` for row `w`: `δ_raw + a_r - a_w`. -/
noncomputable def faceT (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (b : Fin 2)
    (s : Fin r.v2.lay.S.numForeground) (w : Fin k) : ℝ :=
  if b = 0 then δS k + (armN r s inp.r_ref).1 - (armN r s w).1
  else δS k + (armN r s inp.r_ref).2 - (armN r s w).2

/-- `W_0` is worth at least `F / 2` of the working slot to every row, which is far above the
targets. -/
lemma two_δS_le_W0 (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    2 * δS k ≤ (c2Bank inp r.v2.full.sv).normVal V i (W0 r).toSet := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hsv := hr.v2.sv_eq
  have hW := hinp.mval_pos i
  rw [c2Bank_normVal hsv (sv_pos hinp hsv), le_div_iff₀ hW]
  have hsh := hr.v2.ext_valid.slot_share 0 i
  rw [hr.v2.W_slot 0] at hsh
  have hW0 : (r.v2.st.layout 0).child.W_slot = W0 r := hr.v2.W_slot 0
  have hF : F_slot k = yp k 3 := by rw [yp_def]; rfl
  have h1 : 4 * yp k 8300 ≤ yp k 3 := c_yp_le hk1 (by norm_num) (by norm_num)
  have h2 : δS k = yp k 8300 := rfl
  rw [hF] at hsh
  have : 2 * δS k * inp.mval V i inp.W_slot.toSet ≤ yp k 3 / 2 * inp.mval V i inp.W_slot.toSet := by
    apply mul_le_mul_of_nonneg_right _ hW.le
    rw [h2]; linarith
  exact this.trans hsh

/-- **The targets fit in `W_0`** when every row passes the arm comparison. -/
lemma faceT_bounds (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r) (b : Fin 2)
    (s : Fin r.v2.lay.S.numForeground) (w : Fin k) :
    0 ≤ faceT inp r b s w ∧ faceT inp r b s w ≤ (c2Bank inp r.v2.full.sv).normVal V w (W0 r).toSet := by
  have hW := two_δS_le_W0 hinp hr w
  obtain ⟨h1, h2⟩ := hok s w
  rw [abs_le] at h1 h2
  unfold faceT
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith

/-- The two targets differ by the pair's difference in units of the working slot. -/
lemma faceT_gap (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (s : Fin r.v2.lay.S.numForeground) (w : Fin k) :
    |faceT inp r 0 s w - faceT inp r 1 s w| * r.v2.full.sv w = |pairD r s w| := by
  have hpos := sv_pos hinp hr.v2.sv_eq w
  have href := pairD_ref hinp hr s
  unfold pairD at href
  have e : faceT inp r 0 s w - faceT inp r 1 s w =
      -(pairD r s w / r.v2.full.sv w) := by
    unfold faceT armN pairD
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hr0 := sv_pos hinp hr.v2.sv_eq inp.r_ref
    have hrr : (r.v2.fgRead inp.r_ref s).1 / r.v2.full.sv inp.r_ref =
        (r.v2.fgRead inp.r_ref s).2 / r.v2.full.sv inp.r_ref := by
      rw [sub_eq_zero.mp href]
    rw [hrr]
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

open Classical in
/-- **The low window of the cycle regime at the root.** The arm comparison without a query, then
every row reads `W_0`, the witnesses mark their face debits and the reference buyer checks the
intervals against `u_fee v_r(Z)`. -/
noncomputable def rootLow (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (Z : CakeSlot)
    {c' : ℕ} (w : Fin c' → Fin k) (s : Fin c' → Fin r.v2.lay.S.numForeground) :
    RWTree n (LowOut c' k) :=
  if FgOK inp r then
    (readRows inp.reader fun _ => W0 r).bind fun raw =>
      lowStage inp r.v2.full.sv (W0 r) Z (fun a => raw a / r.v2.full.sv a) w
        (fun x => faceT inp r 0 (s x) (w x)) (fun x => faceT inp r 1 (s x) (w x)) (uFee k)
  else .pure (.disc (fgBad inp r))

variable {β : Type*} [DecidableEq β]

/-- **Specification of the root low window.** In the angle regime with fine stock, a passed
calibration, positive reserves and the calibration on the reference buyer's component, for angles
whose witnesses lie in that component and read their pair's difference above `e_in c_w`, the stage
asks at most `k + lowStageCost` queries and returns a verified discrepancy, a signed pair of the
low window, or passing marks (`LowPost` with `u = u_fee`, `ε = e_in`, `c = resC r`). -/
theorem rootLow_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers)
    {c' : ℕ} {w : Fin c' → Fin k} {s : Fin c' → Fin r.v2.lay.S.numForeground}
    (hw : ∀ x, w x ∈ refBuyers inp) (hgap : ∀ x, eIn k * resC r (w x) < |pairD r (s x) (w x)|) :
    RWTree.Spec V (LowPost C_w V inp r.v2.full.sv (W0 r) res.Z w
        (fun x => faceT inp r 0 (s x) (w x)) (fun x => faceT inp r 1 (s x) (w x)) (uFee k) (eIn k)
        (resC r))
      (k + lowStageCost k c' (uFee k)) (rootLow inp r res.Z w s) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hsv := hr.v2.sv_eq
  have hS := hr.v2.stock_valid
  unfold rootLow
  split_ifs with hok
  · refine (readRows_spec V inp.reader fun _ => W0 r).bind fun raw hraw => ?_
    have hWs : (W0 r).toSet ⊆ inp.W_slot.toSet := atom_sub hS _
    have hZs : r.v2.lay.S.specialSlots.calHostZ.toSet ⊆ inp.W_slot.toSet := atom_sub hS (.sp 7)
    have hWZ : Disjoint (W0 r).toSet r.v2.lay.S.specialSlots.calHostZ.toSet := by
      have h := disj_atoms hS (xs := [.sp 0]) (ys := [.sp 7]) (by simp)
      rw [List.map_singleton, List.map_singleton, TK.slotListSet_singleton,
        TK.slotListSet_singleton] at h
      exact h
    have hZ := root_Z_sub hr hfine hres
    have hcal := fun x => root_cal_ref hinp hr hfine hres hpass hpos hcomp (hw x)
    have hwW : ∀ a, raw a / r.v2.full.sv a = (c2Bank inp r.v2.full.sv).normVal V a (W0 r).toSet :=
      fun a => by rw [hraw a, c2Bank_normVal hsv (sv_pos hinp hsv), hsv]; rfl
    refine lowStage_spec C_w hinp hsv hWs hZs hWZ hZ hwW
      (fun x => by rw [hwW]; exact faceT_bounds hinp hr hok 0 (s x) (w x))
      (fun x => by rw [hwW]; exact faceT_bounds hinp hr hok 1 (s x) (w x)) (fun x => (hcal x).1)
      (root_Z_ref_pos hinp hr hfine hres hpass hpos hcomp) (fun x => ?_) (uFee_pos hk1)
      (uFee_le_one hk1) (uFee_le_eIn hk1) (fun x => ?_)
    · obtain ⟨h0, -, h2⟩ := hcal x
      linarith
    · rw [faceT_gap hinp hr]
      exact (hgap x).le
  · exact .pure (fgBad_sem hinp hr hok)

/-- **A signed pair of the root low window cannot reach the unfunded calibrated exit.** -/
theorem rootLowWit_absurd (hinp : inp.Valid j₀ V) {c' : ℕ} {w : Fin c' → Fin k} {x : Fin c'}
    (hc : 0 < resC r (w x)) {X Y : CakeSlot} {D : ℝ}
    (hsep : eIn k * resC r (w x) / 8 ≤ inp.mval V (w x) X.toSet - inp.mval V (w x) Y.toSet)
    (hD : |inp.mval V (w x) X.toSet - inp.mval V (w x) Y.toSet| ≤ D)
    (hcal : D ≤ 2 * OracleDenseFineNeutral.tF k * resC r (w x)) : False := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  exact lowWit_unfunded_absurd hk1 hc hsep hD hcal

/-- **The discrepancy of the root low window has the guarantee of the audit.** -/
lemma rootLow_disc_post {C_w : ℝ} (blk : Fin k → β) {o : EnclosedLevelOutcome k}
    (h : o.Sem C_w V inp ∧ ∃ D i₁ i₂, o = .discrepancy D i₁ i₂) : AuditPost C_w V inp blk o := by
  obtain ⟨hs, D, i₁, i₂, rfl⟩ := h
  exact auditPost_disc blk hs

end LowRoot

/-! ## Part 4: The nominations of the oriented cycles

After the orientation, each passing cycle has alternating sum at least `g / 2` in the table that
the reference buyer reads. Its alternating sum is the sum of its gaps (`cycSum_eq_altSum`), so one
gap carries a `1 / (2 k)` share, and this nominates one of its edges (`exists_nominations`). The
cycles are edge-disjoint, so the nominations are distinct (`nominations_injective`). Adding a column
constant, such as the reference value of the recut grants of a title, leaves every alternating sum
unchanged (`AltCycle.altSum_add_row_col`).

Then each nominated row checks its comparison lists in its own measure (`nomStage`). At the root,
the nominated rows lie in the reference buyer's component, so the calibration gives them a positive
reserve below their value of `Z`, and the three hosts `W_0`, the calibration host and the spare are
disjoint special slots of equal reference value (`rootHosts`). So, the stage applies with the
threshold `h_D c_i` (`rootNom_spec`). Passing nominations lose their edges at the calibrated exit,
which then returns a verified outcome (`rootNom_pass_done`). A failed nomination gives a signed
pair of the high window, which cannot reach the unfunded exit (`rootNomWit_absurd`). -/

section Nominations

variable {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title]

/-- The alternating sum of a cycle is the sum of its gaps. -/
lemma cycSum_eq_altSum {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (T : Fin k → Fin k → ℝ)
    (C : AltCycle G) : cycSum T C = C.altSum T := by
  rw [cycSum_eq]
  unfold AltCycle.altSum
  rw [Finset.sum_sub_distrib]

/-- **Every cycle nominates an edge** whose gap carries a `1 / (2 k)` share of a lower bound `S`
on its alternating sum: the backward edge `(b_{u+1}, t_u)` against the forward title `t_{u+1}`. -/
theorem exists_nominations {k c : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (cyc : Fin c → AltCycle G)
    (T : Fin k → Fin k → ℝ) {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x, S ≤ (cyc x).altSum T)
    (hlen : ∀ x, (cyc x).len ≤ 2 * k) :
    ∃ (nom : Fin c → Fin k × Fin k) (fwd : Fin c → Fin k), ∀ x,
      nom x ∈ (cyc x).edgeSet ∧ ((nom x).1, fwd x) ∈ (cyc x).edgeSet ∧
        S / (2 * k) ≤ T (nom x).1 (fwd x) - T (nom x).1 (nom x).2 := by
  have h : ∀ x, ∃ u, S / (2 * k) ≤ cycGap T (cyc x) u := fun x =>
    exists_nom_of_len T (cyc x) hS0 (by rw [cycSum_eq_altSum]; exact hS x) (hlen x)
  choose u hu using h
  refine ⟨fun x => nomEdge (cyc x) (u x), fun x => (cyc x).title ((cyc x).next (u x)),
    fun x => ⟨nomEdge_mem _ _, ?_, hu x⟩⟩
  exact Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(cyc x).next (u x), Finset.mem_univ _, rfl⟩)

/-- **Edge-disjoint cycles nominate distinct edges.** -/
lemma nominations_injective {k c : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {cyc : Fin c → AltCycle G}
    (hdisj : Pairwise (fun x₁ x₂ : Fin c => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    {nom : Fin c → Fin k × Fin k} (hnom : ∀ x, nom x ∈ (cyc x).edgeSet) :
    Function.Injective nom := by
  intro x₁ x₂ h
  by_contra hne
  have := Finset.disjoint_left.mp (hdisj hne) (hnom x₁)
  rw [h] at this
  exact this (hnom x₂)

end Nominations

section RootNom

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank c2Bank_normVal sv_pos atom AIdx disj_atoms
  atom_sub)
open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseProp334 (gTable LPlan LCert ModelOK keptGraph PlOutcome)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- The spare of the high window: the first spare of the stock. -/
noncomputable def spare0 (r : FinePrelimReady n K k) : CakeSlot := atom r.v2.lay.S (.sp 2)

/-- The calibration host. -/
noncomputable def zHost (r : FinePrelimReady n K k) : CakeSlot :=
  r.v2.lay.S.specialSlots.calHostZ

/-- The special slots have equal reference value. -/
lemma sp_ref_eq (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a b : Fin 8) :
    inp.mval V inp.r_ref (atom r.v2.lay.S (.sp a)).toSet =
      inp.mval V inp.r_ref (atom r.v2.lay.S (.sp b)).toSet := by
  have hS := hr.v2.stock_valid
  obtain ⟨h8, hsp⟩ := hS.hSpecialFromPublic
  have ha := hS.hPubRef ⟨a.val, Nat.lt_of_lt_of_le a.isLt h8⟩
  have hb := hS.hPubRef ⟨b.val, Nat.lt_of_lt_of_le b.isLt h8⟩
  rw [← hsp a, hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq)] at ha
  rw [← hsp b, hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq)] at hb
  have hW := hinp.mval_pos inp.r_ref
  have h := ha.trans hb.symm
  rw [div_left_inj₀ hW.ne'] at h
  exact h

lemma atom_disj {S : PreparedStock r.v2.P} (hS : PreparedStockValid
    (c2Bank inp r.v2.full.sv) V r.v2.P S) {x y : OracleDenseC2Prelim.AIdx k S.numForeground}
    (hxy : x ≠ y) : Disjoint (atom S x).toSet (atom S y).toSet := by
  have h := disj_atoms hS (xs := [x]) (ys := [y]) (by simpa using hxy)
  rw [List.map_singleton, List.map_singleton, TK.slotListSet_singleton,
    TK.slotListSet_singleton] at h
  exact h

/-- **The hosts of the high window at the root**: `W_0`, the calibration host and the first spare. -/
theorem rootHosts (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers) :
    HostsOK V inp (W0 r) (zHost r) (spare0 r) res.Z := by
  have hS := hr.v2.stock_valid
  have h02 := sp_ref_eq hinp hr 0 2
  have h72 := sp_ref_eq hinp hr 7 2
  have hv : 0 ≤ inp.mval V inp.r_ref (atom r.v2.lay.S (.sp 2)).toSet := (V _).val_nonneg _
  have d07 : Disjoint (W0 r).toSet (zHost r).toSet :=
    atom_disj (x := .sp 0) (y := .sp 7) hS (by simp)
  have d02 : Disjoint (W0 r).toSet (spare0 r).toSet :=
    atom_disj (x := .sp 0) (y := .sp 2) hS (by simp)
  have d72 : Disjoint (zHost r).toSet (spare0 r).toSet :=
    atom_disj (x := .sp 7) (y := .sp 2) hS (by simp)
  refine ⟨atom_sub hS _, atom_sub hS (.sp 7), atom_sub hS _, d07, d02, d72,
    root_Z_sub hr hfine hres, ?_, ?_, root_Z_ref_pos hinp hr hfine hres hpass hpos hcomp⟩
  · show inp.mval V inp.r_ref (atom r.v2.lay.S (.sp 0)).toSet / 2 ≤
      inp.mval V inp.r_ref (atom r.v2.lay.S (.sp 2)).toSet
    rw [h02]; linarith
  · show inp.mval V inp.r_ref (atom r.v2.lay.S (.sp 7)).toSet / 2 ≤
      inp.mval V inp.r_ref (atom r.v2.lay.S (.sp 2)).toSet
    rw [h72]; linarith

/-- **The nomination check at the root** (Section F.4) with the threshold `h_D c_i`. The nominated
rows lie in the reference buyer's component, the comparison lists lie in `W_0` with at most `t`
pieces, and the reference buyer separates the lists of every nomination by at least
`λ v_r(Z)`. -/
theorem rootNom_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers) {c' : ℕ}
    {rowOf : Fin c' → Fin k} (hrow : ∀ x, rowOf x ∈ refBuyers inp)
    {Lr Rr : Fin c' → List CakeSlot} {t : ℕ}
    (hlen : ∀ x, (Lr x).length + (Rr x).length ≤ t)
    (hL : ∀ x, ∀ S ∈ Lr x, S.toSet ⊆ (W0 r).toSet) (hR : ∀ x, ∀ S ∈ Rr x, S.toSet ⊆ (W0 r).toSet)
    (hlead : ∀ x, lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
      listGap V inp inp.r_ref (Lr x) (Rr x)) :
    RWTree.Spec V (NomPost C_w V inp r.v2.full.sv rowOf Lr Rr (fun x => hD k * resC r (rowOf x))
        (W0 r) (zHost r) (spare0 r) (lamHi k) (resC r))
      (c' * t + (highCostD (lamHi k) t + (k + k)))
      (nomStage inp r.v2.full.sv rowOf Lr Rr (fun x => hD k * resC r (rowOf x)) (W0 r) (zHost r)
        (spare0 r) res.Z (lamHi k)) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hcal := fun x => root_cal_ref hinp hr hfine hres hpass hpos hcomp (hrow x)
  exact nomStage_spec C_w hinp hr.v2.sv_eq (rootHosts hinp hr hfine hres hpass hpos hcomp) hlen hL hR
    (fun x => (hcal x).1) (fun x => (hcal x).2.1) (lamHi_pos hk1) (lamHi_le_one hk1)
    (fun x => hD_le_lamHi hk1 (hcal x).1.le) hlead

/-- **A failed nomination cannot reach the unfunded calibrated exit** when its lists have at most
`1000 k` pieces. -/
theorem rootNomWit_absurd {C_w : ℝ} (hinp : inp.Valid j₀ V) {c' : ℕ} {rowOf : Fin c' → Fin k}
    {Lr Rr : Fin c' → List CakeSlot} {θ : Fin c' → ℝ} {x : Fin c'} {X Y : CakeSlot}
    (hpost : NomPost C_w V inp r.v2.full.sv rowOf Lr Rr θ (W0 r) (zHost r) (spare0 r) (lamHi k)
      (resC r) (.wit x X Y))
    (hshort : (Lr x).length + (Rr x).length ≤ 1000 * k) (hc : 0 < resC r (rowOf x)) {D : ℝ}
    (hD : |inp.mval V (rowOf x) X.toSet - inp.mval V (rowOf x) Y.toSet| ≤ D)
    (hcal : D ≤ 2 * OracleDenseFineNeutral.tF k * resC r (rowOf x)) : False := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨-, -, -, hsep, -⟩ := hpost
  exact highWit_unfunded_absurd hk1 hshort hc hsep hD hcal

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **Passing nominations make the calibrated exit pay** (Sections F.4 and F.5). The nominations
lie on `c' ≥ c_ord d_j` edge-disjoint cycles, their true gaps are row gaps of the table of some
orientation of the exit against a perfect matching `M₀`, and every threshold exceeds the exit's
threshold plus the summed shortfall of `M₀`. Then the calibrated exit returns a verified outcome
with the guarantee of the audit, within `(5/64) levelWorkBudget C_w K j` queries. -/
theorem rootNom_pass_done {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) {X : CalExitIn n K k} (hX : X.Valid C_w j₀ V inp blk r)
    {d : ℕ} {rb : Fin k} {c' : ℕ} (cyc : Fin c' → AltCycle (inp.G.compSubgraph d rb))
    (hdisj : Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (nom : Fin c' → Fin k × Fin k) (hnom : ∀ x, nom x ∈ (cyc x).edgeSet)
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ))
    {rowOf : Fin c' → Fin k} {Lr Rr : Fin c' → List CakeSlot} {θ g : Fin c' → ℝ}
    (hpass : ∀ x, g x = listGap V inp (rowOf x) (Lr x) (Rr x) ∧ θ x ≤ g x) (hk : 0 < k)
    (e : Fin r.v2.lay.S.numForeground → Bool) {M₀ : Fin k ≃ Fin k}
    (hM₀ : inp.G.IsPerfectMatching M₀)
    (hT : ∀ x, gTable V inp ((calPlacement inp r X hk).hold e) (nom x).1 (M₀ (nom x).1) -
      gTable V inp ((calPlacement inp r X hk).hold e) (nom x).1 (nom x).2 =
        listGap V inp (rowOf x) (Lr x) (Rr x))
    (hθ : ∀ x, X.thr + ∑ a, inp.G.rowShortfall (gTable V inp ((calPlacement inp r X hk).hold e))
      M₀ a ≤ θ x)
    (hplan : ∀ e, ModelOK inp (OracleDensePrelim.perfectMatchings_nonempty hinp)
        (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr →
      ∃ pl : LPlan k, LCert inp ((calPlacement inp r X hk).bankTrue V inp) pl ∧
        pl.sc = gTable V inp ((calPlacement inp r X hk).hold e)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runCalibratedExit inp r X) :=
  cycleExit_done hCw hinp hdense hroot hB hc hr hX cyc hdisj nom hnom hcount hk
    ⟨e, fun x => pass_not_kept hinp hpass _ X.thr hM₀ nom hT hθ x⟩ hplan

end RootNom

/-! ### From the orientation to the nominations

Once the cycles are oriented, each passing cycle nominates an edge with a `1 / (2 k)` share of its
alternating sum (`exists_nominations`). We collect the passing cycles, reindexed, with their
nominations (`cycleSites_nominate`). At least half of the cycles pass, they stay edge-disjoint,
and so their nominations are distinct. -/

section NominateSites

variable {k : ℕ}

/-- **The nominations of the oriented cycles.** Under the hypotheses of `cycleSites_orient`, with
`g ≥ 0`, cycles of length below `k` and edge-disjoint cycles, some orientation has at least half of
the cycles, kept or reversed, each nominating a distinct edge `(i, l)` whose gap against a forward
title of `i` on the cycle is at least `g / 2 / (2 k)` in the table of that orientation. -/
theorem cycleSites_nominate {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {nf : ℕ}
    (D : CycleSites k nf) (cyc : Fin D.c₂ → AltCycle G)
    (hstart : ∀ x : Fin D.c₂, ∃ h2 : 2 ≤ (cyc x).len,
      (cyc x).buyer ⟨0, by omega⟩ = r₀ ∧ (cyc x).title ⟨0, by omega⟩ = D.hd x ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = D.wt x)
    (hback : ∀ x u, (cyc x).title u ≠ D.bk x) (hlen : ∀ x, (cyc x).len < k)
    (hdisj : Pairwise (fun x₁ x₂ : Fin D.c₂ => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (T : (Fin nf → Bool) → Fin k → Fin k → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hloc : ∀ e x b i l, l ≠ D.hd x → l ≠ D.bk x →
      T (Function.update e (D.pr x) b) i l = T e i l)
    (href : ∀ e x b, T (Function.update e (D.pr x) b) r₀ (D.hd x) = T e r₀ (D.hd x))
    (hwit : ∀ e x, g ≤ |T (Function.update e (D.pr x) (!e (D.pr x))) (D.wt x) (D.hd x) -
      T e (D.wt x) (D.hd x)|) :
    ∃ (ε : Fin D.c₂ → Bool) (c₃ : ℕ) (C : Fin c₃ → AltCycle G) (nom : Fin c₃ → Fin k × Fin k)
      (fwd : Fin c₃ → Fin k),
      D.c₂ ≤ 2 * c₃ ∧ Pairwise (fun y₁ y₂ : Fin c₃ => Disjoint (C y₁).edgeSet (C y₂).edgeSet) ∧
      Function.Injective nom ∧ (∀ y, (C y).len < k) ∧
      ∀ y, nom y ∈ (C y).edgeSet ∧ ((nom y).1, fwd y) ∈ (C y).edgeSet ∧
        g / 2 / (2 * k) ≤ T (D.lift ε) (nom y).1 (fwd y) - T (D.lift ε) (nom y).1 (nom y).2 := by
  classical
  obtain ⟨ε, P, hP, hpass⟩ := cycleSites_orient D cyc hstart hback T hloc href hwit
  choose C' hC'e hC'l hC'a using hpass
  let eP := P.equivFin
  let C : Fin P.card → AltCycle G := fun y => C' (eP.symm y).1 (eP.symm y).2
  have hCe : ∀ y, (C y).edgeSet = (cyc (eP.symm y).1).edgeSet := fun y => hC'e _ _
  have hCl : ∀ y, (C y).len < k := fun y => by
    show (C' (eP.symm y).1 (eP.symm y).2).len < k
    rw [hC'l]; exact hlen _
  have hCdisj : Pairwise (fun y₁ y₂ : Fin P.card => Disjoint (C y₁).edgeSet (C y₂).edgeSet) := by
    intro y₁ y₂ hne
    rw [hCe, hCe]
    exact hdisj fun h => hne (eP.symm.injective (Subtype.ext h))
  obtain ⟨nom, fwd, hnom⟩ := exists_nominations C (T (D.lift ε)) (by linarith)
    (fun y => hC'a _ _) (fun y => by have := hCl y; omega)
  exact ⟨ε, P.card, C, nom, fwd, hP, hCdisj,
    nominations_injective hCdisj (fun y => (hnom y).1), hCl, hnom⟩

end NominateSites

/-! ## Part 5: The one-piece branch at the root

`OracleDenseFineRootNonNeutral` checks the demand `|v_i(P_{s₀}) - v_i(Q_{s₀})|` of the one-piece
placement against the anchor only on the readers of the heads. We check it in every row
(`auxAll`). The reference buyer reads no difference on `s₀`, so a large demand separates any row
from her, not only a reader of a head (`auxAllPick_sem`). When every demand fits the anchor, so do
the demands of the readers (`not_opBig`). This matters at the funded exit. If the anchor funds the
demand of every row, `K_tax |v_a(P) - v_a(Q)| ≤ v_a(R)`, then every gain of the placement in units
of the paying slot is at most `1 / K_tax = N^{-1245}` (`opZ_le_of_funded`). So, the affordable
matching of Section F.5 only needs a small shortfall of the saved table (`afford_of_funded`), and
an attaining row gives the gain `g₀` (`gain_of_attain`). With the bank ratio of Section F.5, the
exit then returns a verified outcome (`rootOnePiece_done`). -/

section OnePieceRoot

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le ηS
  c2Bank_normVal sv_pos)
open LeanCubic.UpperBound.OracleDenseProp334 (opZ opBase PlOutcome)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k}

/-- **The demand of the one-piece placement in every row**, in units of the working slot. -/
noncomputable def auxAll (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground)
    (i : Fin k) : ℝ :=
  |pairD r s₀ i| / r.v2.full.sv i

/-- Some row's demand misses the anchor at `K_tax = N^{1245}`. -/
def AuxAllBig (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) : Prop :=
  ∃ i, OracleDenseAuditF5.Fm k / (200 * k) < OracleDenseF1Transfer.KtaxF k * auxAll r s₀ i

lemma opAux_le_auxAll (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (i : Fin k) :
    opAux inp r s₀ J i ≤ auxAll r s₀ i := by
  unfold opAux auxAll
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (sv_pos hinp hr.v2.sv_eq i).le

/-- Without a large demand in any row, the readers of the heads have none either. -/
lemma not_opBig (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s₀ : Fin r.v2.lay.S.numForeground} (h : ¬ AuxAllBig r s₀) (J : Finset (Fin k)) :
    ¬ OpBig inp r s₀ J := by
  rintro ⟨i, hi⟩
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hK := (KtaxF_ge_one hk1)
  exact h ⟨i, hi.trans_le (mul_le_mul_of_nonneg_left (opAux_le_auxAll hinp hr s₀ J i)
    (by linarith))⟩

/-- **A large demand in any row is a verified discrepancy** with the reference buyer, on the arm
`P` or `Q` that separates them more. -/
theorem auxAllPick_sem (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s₀ : Fin r.v2.lay.S.numForeground} {i : Fin k}
    (hi : OracleDenseAuditF5.Fm k / (200 * k) <
      OracleDenseF1Transfer.KtaxF k * auxAll r s₀ i) :
    (opPick inp r s₀ i).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hKt : 0 < OracleDenseF1Transfer.KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk1)
  set W : Fin k → ℝ := fun x => inp.mval V x inp.W_slot.toSet with hWdef
  have hWi : 0 < W i := hinp.mval_pos i
  set Pc := r.v2.lay.S.fgLeft s₀
  set Qc := r.v2.lay.S.fgRight s₀
  have href := pairD_ref hinp hr s₀
  rw [pairD_eq hr, sub_eq_zero] at href
  have hbb : inp.mval V inp.r_ref Pc.toSet / W inp.r_ref =
      inp.mval V inp.r_ref Qc.toSet / W inp.r_ref := by rw [href]
  have haux : auxAll r s₀ i = |inp.mval V i Pc.toSet / W i - inp.mval V i Qc.toSet / W i| := by
    unfold auxAll
    rw [pairD_eq hr, hr.v2.sv_eq, ← sub_div, abs_div, abs_of_pos hWi]
  have hbig : OracleDenseAuditF5.Fm k / (200 * k) / OracleDenseF1Transfer.KtaxF k <
      auxAll r s₀ i := by
    rw [div_lt_iff₀ hKt]; linarith [mul_comm (OracleDenseF1Transfer.KtaxF k) (auxAll r s₀ i)]
  have hgap := aux_gap hk1
  have htri : |inp.mval V i Pc.toSet / W i - inp.mval V i Qc.toSet / W i| ≤
      |inp.mval V i Pc.toSet / W i - inp.mval V inp.r_ref Pc.toSet / W inp.r_ref| +
        |inp.mval V i Qc.toSet / W i - inp.mval V inp.r_ref Qc.toSet / W inp.r_ref| := by
    rw [hbb]
    have := abs_sub_le (inp.mval V i Pc.toSet / W i)
      (inp.mval V inp.r_ref Qc.toSet / W inp.r_ref) (inp.mval V i Qc.toSet / W i)
    rw [abs_sub_comm (inp.mval V inp.r_ref Qc.toSet / W inp.r_ref)] at this
    exact this
  rw [haux] at hbig
  unfold opPick
  simp only [hr.v2.fgRead_eq, hr.v2.sv_eq]
  split_ifs with hle
  · refine ⟨(hr.v2.stock_valid.hFgSub s₀).2, ?_⟩
    rw [disc_thr_eq]
    linarith
  · refine ⟨(hr.v2.stock_valid.hFgSub s₀).1, ?_⟩
    rw [disc_thr_eq]
    push Not at hle
    linarith

/-- **A funded demand bounds the gain**: if `K_tax |v_a(P) - v_a(Q)| ≤ v_a(R)` in row `a`, the
gain of the one-piece placement there is at most `N^{-1245}` in units of `R`. -/
theorem opZ_le_of_funded (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {X : OPExitIn n K k}
    {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}
    (hrun : ∀ a, 0 < inp.mval V a X.run.toSet)
    (hfund : ∀ a, OracleDenseF1Transfer.KtaxF k * |pairD r s₀ a| ≤ inp.mval V a X.run.toSet)
    (a : Fin k) : |opZ V inp [X.run] (opOne r X J s₀) a| ≤ yp k 1245 := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  rw [opZ_eq hr, abs_div, abs_of_pos (hrun a), div_le_iff₀ (hrun a)]
  have h := hfund a
  unfold OracleDenseF1Transfer.KtaxF at h
  rw [ypow_eq_yp] at h
  rw [inv_mul_le_iff₀ (yp_pos hk1 1245)] at h
  exact h

/-- The numbers of the affordable matching: a shortfall `t₀` with `16 k² t₀ ≤ 1` leaves room for
the gains `N^{-1245}` and the backup error `6 η`. -/
lemma afford_numeric (hk : 1 ≤ k) {t₀ : ℝ} (ht : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1) :
    8 * (k : ℝ) ^ 2 * (t₀ + 2 * yp k 1245 + 2 * (6 * ηS k)) ≤ 1 := by
  have e1 := kpow_yp_le hk 2 1243
  have e2 := kpow_yp_le hk 2 1409
  have h1 := yp_le_one hk 1243
  have h2 := yp_le_one hk 1409
  unfold ηS
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  norm_num at e1 e2
  nlinarith

/-- **The affordable matching of the one-piece exit**, when every demand is funded and the saved
table has a perfect matching with small shortfall. -/
theorem afford_of_funded (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {X : OPExitIn n K k}
    {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}
    (hrun : ∀ a, 0 < inp.mval V a X.run.toSet)
    (hfund : ∀ a, OracleDenseF1Transfer.KtaxF k * |pairD r s₀ a| ≤ inp.mval V a X.run.toSet)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀)
    (ht0 : 0 ≤ t₀) (hsmall : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1) :
    ∃ (M₀ : Fin k ≃ Fin k) (t₀ zmax : ℝ), inp.G.IsPerfectMatching M₀ ∧
      (∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀) ∧
      (∀ a, |opZ V inp [X.run] (opOne r X J s₀) a| ≤ zmax) ∧ 0 ≤ t₀ ∧
      8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * (6 * ηS k)) ≤ 1 := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  exact ⟨M₀, t₀, yp k 1245, hM₀, ht₀, opZ_le_of_funded hinp hr hrun hfund, ht0,
    afford_numeric hk1 hsmall⟩

/-- **An attaining row gives the gain** `g₀ = N^{-1245} / 2`: if the anchor's value in row `u`
is at most `K_tax |v_u(P) - v_u(Q)|`, then `g₀ v_u(R) ≤ |v_u(P) - v_u(Q)|`. -/
theorem gain_of_attain (hinp : inp.Valid j₀ V) {X : OPExitIn n K k} {J : Finset (Fin k)}
    {s₀ : Fin r.v2.lay.S.numForeground}
    (hatt : ∃ h ∈ J, ∃ u ∈ inp.G.readers h,
      inp.mval V u X.run.toSet ≤ OracleDenseF1Transfer.KtaxF k * |pairD r s₀ u|) :
    ∃ h ∈ J, ∃ u ∈ inp.G.readers h, gOP k * inp.mval V u X.run.toSet ≤ |pairD r s₀ u| := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨h, hh, u, hu, hle⟩ := hatt
  refine ⟨h, hh, u, hu, ?_⟩
  have hy := yp_pos hk1 1245
  have hp := abs_nonneg (pairD r s₀ u)
  unfold OracleDenseF1Transfer.KtaxF at hle
  rw [ypow_eq_yp] at hle
  unfold gOP
  have h2 : yp k 1245 * inp.mval V u X.run.toSet ≤ |pairD r s₀ u| := by
    have := mul_le_mul_of_nonneg_left hle hy.le
    rwa [← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul] at this
  have h3 : 0 ≤ yp k 1245 * inp.mval V u X.run.toSet := by
    have := (V (inp.reader u)).val_nonneg X.run.toSet
    exact mul_nonneg hy.le this
  linarith

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The one-piece exit at the root returns a verified outcome** with the guarantee of the audit,
within `(5/64) levelWorkBudget C_w K j` queries. Its inputs are the facts that Section F.5 states
at the funded exit: the bank ratio, an attaining row, the funded demand of every row, and a
perfect matching of the saved table with shortfall `t₀ ≤ 1 / (16 k²)`. -/
theorem rootOnePiece_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) {X : OPExitIn n K k}
    {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}
    (hX : X.Valid C_w j₀ V inp blk r J s₀) {cand : Finset (Fin k)}
    (hcand : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    {e_out : ℝ} (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand
      (pairD r) (resC r) (eIn k) e_out s₀ J)
    (hrun : ∀ i, 0 < inp.mval V i X.run.toSet)
    (hratio : ∀ i, resC r i ≤ bankRatio k * inp.mval V i X.run.toSet)
    (hatt : ∃ h ∈ J, ∃ u ∈ inp.G.readers h,
      inp.mval V u X.run.toSet ≤ OracleDenseF1Transfer.KtaxF k * |pairD r s₀ u|)
    (hfund : ∀ a, OracleDenseF1Transfer.KtaxF k * |pairD r s₀ a| ≤ inp.mval V a X.run.toSet)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀)
    (ht0 : 0 ≤ t₀) (hsmall : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runOnePieceExit inp r X J s₀ (gOP k / (10000 * (k : ℝ)))) :=
  runOnePieceExit_done_G4 hCw hinp hdense hroot hB hc hr hfine hX hcand hreg hrun hratio
    (gain_of_attain hinp hatt) (afford_of_funded hinp hr hrun hfund hM₀ ht₀ ht0 hsmall)

end OnePieceRoot

/-! ## Part 6: The root nonneutral regime

We now assemble the regime. The protocol first decides, without a query, which construction of
Section E.3 applies. The decision reads the graph, the recorded arm readings and the recorded
reserve values. If good cycle sites exist (`CycleSites.Good`), the root low window runs on them
(`rootLow`), and its signed pairs and passing marks go on to the stages after the trial
(`cycTail`). Otherwise the one-piece regime holds. Its demand is checked in every row
(`AuxAllBig`), and a large demand is a verified discrepancy. Otherwise the stages of Section F.5
and the one-piece exit follow (`opTail`). By the dichotomy of Section E.3 one of the two regimes
holds whenever fewer than `m / 4` pairs have a neutral back among the candidate heads of the
reference buyer (`rootCand`).

The low window asks at most `k + lowStageCost k k u_fee` queries, which is far below
`(1/64) levelWorkBudget C_w K j` (`rootLow_cost_le`). So, if the two later stages fit `31/64` of the
level budget, the regime fits `32/64` of it (`runRootFineNonNeutral_spec`). -/

section Budget

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_def)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `2^{-a (k + 10)} ≤ N^{-a}`, since `N = 1000 k < 2^{k + 10}`. -/
lemma half_pow_le_yp (hk : 1 ≤ k) (a : ℕ) : (1 / 2 : ℝ) ^ (a * (k + 10)) ≤ yp k a := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : N_prec k ≤ (2 : ℝ) ^ (k + 10) := by
    unfold N_prec
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (k + 10) = 1024 * 2 ^ k := by rw [pow_add]; norm_num; ring
    rw [h2]; nlinarith
  have hNpos : 0 < N_prec k := by unfold N_prec; positivity
  have hb : (1 / 2 : ℝ) ^ (k + 10) ≤ (N_prec k)⁻¹ := by
    rw [one_div_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le hNpos hN
  rw [yp_def, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hb a

/-- The dyadic exponent of the low window is at most `m` when `2^{-m} ≤ u`. -/
lemma lowWindowScale_le {u : ℝ} {m : ℕ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hm : (1 / 2 : ℝ) ^ m ≤ u) :
    lowWindowScale u ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨h1, -⟩ := lowWindowScale_spec hu0 hu1
  have h2 : (1 / 2 : ℝ) ^ (lowWindowScale u) ≤ (1 / 2) ^ (m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h3 : (1 / 2 : ℝ) ^ (m + 1) < (1 / 2) ^ m :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

lemma lowScale_uFee_le (hk : 1 ≤ k) : lowWindowScale (uFee k) ≤ 836 * (k + 10) :=
  lowWindowScale_le (uFee_pos hk) (uFee_le_one hk) (by unfold uFee; exact half_pow_le_yp hk 836)

/-- **The low window fits `1/64` of the level budget.** -/
lemma rootLow_cost_le {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V) {c' : ℕ}
    (hc' : c' ≤ k) :
    ((k + lowStageCost k c' (uFee k) : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hs := lowScale_uFee_le hk1
  have hnat : k + lowStageCost k c' (uFee k) ≤ 1678 * k + 16732 := by unfold lowStageCost; omega
  have hA := OracleDenseF1Complete.k_le_A hinp
  rw [levelWorkBudget_eq_budgetA]
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have h1 : ((k + lowStageCost k c' (uFee k) : ℕ) : ℝ) ≤ 1678 * k + 16732 := by exact_mod_cast hnat
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hA0 : 0 ≤ A := by linarith
  have h2 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end Budget

section Assembly

open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k}

open Classical in
/-- **The candidate heads of the reference buyer** (Section E.2): `12 d_j` heavy neighbors, each
with at least `d_j / 2` nonpendant readers, when they exist. -/
noncomputable def rootCand (inp : EnclosedLevelInput n K k) : Finset (Fin k) :=
  if h : ∃ cand : Finset (Fin k), cand.card = 12 * GlobalComplexity.cutoffD K inp.j ∧
      cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref ∧
      ∀ h ∈ cand, GlobalComplexity.cutoffD K inp.j ≤
        2 * (inp.G.nonpendantReaders (GlobalComplexity.cutoffD K inp.j) h).card then h.choose
  else ∅

lemma rootCand_spec (hinp : inp.Valid j₀ V)
    (hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) :
    (rootCand inp).card = 12 * GlobalComplexity.cutoffD K inp.j ∧
      rootCand inp ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref ∧
      ∀ h ∈ rootCand inp, GlobalComplexity.cutoffD K inp.j ≤
        2 * (inp.G.nonpendantReaders (GlobalComplexity.cutoffD K inp.j) h).card := by
  classical
  have h := exists_rootHeads hinp hdeg
  unfold rootCand
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The one-piece regime on the candidate heads, with the tolerances of Section G.4. -/
def OPReg (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : Prop :=
  OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) (rootCand inp) (pairD r) (resC r)
    (eIn k) (eOut k) s₀ J

open Classical in
/-- **The root nonneutral regime** (Sections E.3, E.4 and F.4): the choice between the cycle
regime and the one-piece regime on the recorded readings, the low window of the cycle regime, and
the demand check of the one-piece regime. The stages after the trial enter as `cycTail` and
`opTail`. -/
noncomputable def runRootFineNonNeutral (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (cycTail : ∀ D : CycleSites k r.v2.lay.S.numForeground, LowOut D.c₂ k →
      RWTree n (EnclosedLevelOutcome k))
    (opTail : Fin r.v2.lay.S.numForeground → Finset (Fin k) → RWTree n (EnclosedLevelOutcome k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  if h : ∃ D : CycleSites k r.v2.lay.S.numForeground, D.Good inp (pairD r) (resC r) then
    (rootLow inp r res.Z h.choose.wt h.choose.pr).bind fun lo =>
      match lo with
      | .disc o => .pure o
      | .wit x X Y => cycTail h.choose (.wit x X Y)
      | .pass mk hZ => cycTail h.choose (.pass mk hZ)
  else if h2 : ∃ s₀ J, OPReg inp r s₀ J then
    if hb : AuxAllBig r h2.choose then .pure (opPick inp r h2.choose hb.choose)
    else opTail h2.choose h2.choose_spec.choose
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **Specification of the root nonneutral regime.** At a dense entrance with fine stock, a passed
calibration, positive reserves, the calibration on the reference buyer's component, room for the
candidate heads, and fewer than `m / 4` pairs with a neutral back, suppose that the stages after
the low window return outcomes with the guarantee of the audit within `b ≤ (31/64)` of the level
budget. Then the regime returns an outcome with the guarantee of the audit within `(32/64)` of the
level budget. -/
theorem runRootFineNonNeutral_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers)
    (hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) (eOut k) (rootCand inp)
      Finset.univ).card < r.v2.lay.S.numForeground)
    {cycTail : ∀ D : CycleSites k r.v2.lay.S.numForeground, LowOut D.c₂ k →
      RWTree n (EnclosedLevelOutcome k)}
    {opTail : Fin r.v2.lay.S.numForeground → Finset (Fin k) → RWTree n (EnclosedLevelOutcome k)}
    {b : ℝ} (hb : b ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j)
    (hcyc : ∀ D : CycleSites k r.v2.lay.S.numForeground, D.Good inp (pairD r) (resC r) →
      ∀ lo : LowOut D.c₂ k, (∀ o, lo ≠ .disc o) →
        LowPost C_w V inp r.v2.full.sv (W0 r) res.Z D.wt
          (fun x => faceT inp r 0 (D.pr x) (D.wt x)) (fun x => faceT inp r 1 (D.pr x) (D.wt x))
          (uFee k) (eIn k) (resC r) lo →
        SpecDep V (fun out q => (q : ℝ) ≤ b ∧ AuditPost C_w V inp blk out) (cycTail D lo))
    (hop : ∀ s₀ J, OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
      SpecDep V (fun out q => (q : ℝ) ≤ b ∧ AuditPost C_w V inp blk out) (opTail s₀ J)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (runRootFineNonNeutral inp r res cycTail opTail) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hL0 : 0 ≤ levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have hA := OracleDenseF1Complete.one_le_A hinp
    have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
    positivity
  unfold runRootFineNonNeutral
  split_ifs with h h2 hbig
  · set D := h.choose with hDdef
    have hD : D.Good inp (pairD r) (resC r) := h.choose_spec
    obtain ⟨hc₂, hw, hgap⟩ := hD.facts
    have hlow := rootLow_spec C_w hinp hr hfine hres hpass hpos hcomp hw hgap
    have hcost := rootLow_cost_le hCw hinp hc₂
    refine (SpecDep.of_spec hlow).bind fun lo m₁ ⟨hpost, hm₁⟩ => ?_
    have hm₁' : (m₁ : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast hm₁) hcost
    cases lo with
    | disc o =>
        refine .pure ⟨?_, rootLow_disc_post blk hpost⟩
        push_cast; linarith
    | wit x X Y =>
        refine (hcyc D hD _ (fun o h => by cases h) hpost).mono fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
    | pass mk hZ =>
        refine (hcyc D hD _ (fun o h => by cases h) hpost).mono fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · exact (hop _ _ h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ => ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_good_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩

/-- **The root nonneutral regime with `heavyBuyer inp` as the reference buyer**: the calibration's
component and the room for the candidate heads then hold, and the regime returns an outcome with
the guarantee of the audit within `(32/64)` of the level budget. -/
theorem runRootFineNonNeutral_spec_heavyBuyer (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) (eOut k) (rootCand inp)
      Finset.univ).card < r.v2.lay.S.numForeground)
    {cycTail : ∀ D : CycleSites k r.v2.lay.S.numForeground, LowOut D.c₂ k →
      RWTree n (EnclosedLevelOutcome k)}
    {opTail : Fin r.v2.lay.S.numForeground → Finset (Fin k) → RWTree n (EnclosedLevelOutcome k)}
    {b : ℝ} (hb : b ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j)
    (hcyc : ∀ D : CycleSites k r.v2.lay.S.numForeground, D.Good inp (pairD r) (resC r) →
      ∀ lo : LowOut D.c₂ k, (∀ o, lo ≠ .disc o) →
        LowPost C_w V inp r.v2.full.sv (W0 r) res.Z D.wt
          (fun x => faceT inp r 0 (D.pr x) (D.wt x)) (fun x => faceT inp r 1 (D.pr x) (D.wt x))
          (uFee k) (eIn k) (resC r) lo →
        SpecDep V (fun out q => (q : ℝ) ≤ b ∧ AuditPost C_w V inp blk out) (cycTail D lo))
    (hop : ∀ s₀ J, OPReg inp r s₀ J → ¬ AuxAllBig r s₀ →
      SpecDep V (fun out q => (q : ℝ) ≤ b ∧ AuditPost C_w V inp blk out) (opTail s₀ J)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out)
      (runRootFineNonNeutral inp r res cycTail opTail) := by
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  exact runRootFineNonNeutral_spec hCw hinp hdense hr hfine hres hpass hpos
    (fun i hi => comp_of_heavyBuyer href hi) hdeg hfew hb hcyc hop

end Assembly

end LeanCubic.UpperBound.OracleDenseFineRootComplete
