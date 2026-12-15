import LeanCubic.UpperBound.OracleDenseFineRootFinish

/-!
# The passed cycle tail of the root nonneutral fine regime

When every angle of the cycle regime passes the low window, the paper orients the cycles before
the trials, nominates one edge on every passing cycle, checks the nominations in the incoming
measures, and pays at the calibrated exit (Sections E.1, E.3, F.4 and F.5, lines 2708–2723 and
2928–2931 of the paper). `OracleDenseFineRootFinish` leaves this tail to one callback,
`RootPassTail`. We want to prove everything between the oriented trial and the calibrated exit:
the children of the oriented layouts, the audit core, the nominations, the high window of a failed
nomination, and Section F.5 with its demands. Then the tail needs only two narrow callbacks, the
oriented trial (`OrientedTrial`) and the calibrated exit of passed nominations (`PassCalExit`).

## The protocol

The oriented trial returns a ready hand-off of its own (`OrientedReady`): layout `0` places the
cycle pairs in an orientation under which every listed cycle has alternating sum at least
`u_fee v_r(Z) / 2` in the reference buyer's reading of the debit table, and the state carries no
compression error (`OrientedOK`). Since it is a ready hand-off, the probe's hypotheses hold on it
directly (`orientRunHyp`), and the runner of Section F.5 applies unchanged.

1. The children of both layouts run, and the audit core lifts, recuts and tries to restore them.
2. *The nominations* (`nomStageP`). The reference buyer reads `v_r(Z)`, each intact grant of a
   title with a reader once, and the debits of the cycles' backward edges and of their rows'
   stopped matches. Each cycle proposes its edge of largest gap against the stopped matching
   (`bestOf`). If every proposal reaches `λ v_r(Z)` with `λ = u_fee / (8 k)`, the nominated rows
   read their true gaps from one table of all readers' readings (`trueStage`). A gap below
   `h_D c_i` runs the high window on its comparison lists.
3. *Section F.5* (`passF5`). A failed nomination becomes an extra demand of its row, witnessed by
   the reference buyer on the two special slots that hold the pair (`hostPair`). Otherwise Section
   F.5 runs without demands, and its calibrated exit is `PassCalExit`.

## What the module proves

1. *The stopped table* (Part 2). Adding the recut grants is a column constant, so the stopped table
   keeps the alternating sums (`altSum_stopT`). The gap of a nominated edge is the reference buyer's
   gap of its comparison lists (`stopT_gap`). The gaps of a cycle against a matching sum to its
   alternating sum plus the matching's forward gaps, so one gap is at least `(S - L s) / L`
   (`exists_mGap`).
2. *The readings* (Part 4) are exact, and the true gaps are those of the comparison lists
   (`trueStage_spec`).
3. *The nomination stage* (Parts 5 and 6). It returns a verified discrepancy, passed nominations,
   a failed nomination with its high-window pair, or the report that a cycle falls short
   (`nominate_spec`, `nomStageP_spec`), within `270000 A_{j-1}` queries. The child of layout `0`
   reads the reference component in the reference buyer's measure, so at its stop the matching
   trails every forward title by at most `2 v_r(E_0)` (`short_of_last`, from
   `OracleDenseHandOff.last_full_graph`). Hence a cycle falls short only if
   `3 λ v_r(Z) < 2 v_r(E_0)` (`big_of_short`).
4. *The demands of Section F.5* (Part 7). The demand of a failed nomination fits the anchor and has
   a valid witness (`failDem_ok`, `failWit_ok`). Its pair is separated by more than the calibrated
   exit allows, so that exit is never reached (`fail_cal_absurd`).
5. *The tail* (Part 8). `runRootPassOriented_spec` proves `AuditPost` within `28/64` of the level
   budget: `6/64` for the trial, `2/64` for the children, `1/64` for the audit core, `3/64` for the
   nominations and `16/64` for Section F.5.
6. *The root step* (Part 9). `runRootFineOriented_spec` is `runRootFineComplete_spec` with this
   tail, within `32/64`.

## The two callbacks, and why

* *The oriented trial.* It needs a new layout stage on the prepared stock. In the layouts of
  `OracleDensePrelimV2`, the common cap of a row is the largest score after the placements
  (`cap_eq`), so flipping one pair can move every debit of a row, and the averaging of Section E.3
  (`cycleSites_orient`, hypothesis `hloc`) does not apply to their tables. The paper fixes a cap
  that does not depend on the orientation and splits the face debit off the base debit at each
  head. This changes the debit table, so `PrelimV2Ready.Valid`, the audit extension and the child
  entrances must be proved again for it.
* *The calibrated exit of passed nominations.* `OracleDenseFineRootComplete.rootNom_pass_done` needs
  certified plans (`hplan`) and an input of the calibrated exit built from the close shares on fine
  stock. Only comparable stock has such an input (`OracleDenseEqualCompStep.calIn`). The exit
  receives what the nominations learned (`NomFacts`).

## Where this departs from the prompt

* *No generalized runner.* The prompt's `GenFineRootF5` does not exist. We need none, since the
  oriented trial hands off a ready hand-off of its own, and `FineF5Runner` runs on it.
* *The branch on the held chart.* The prompt makes the calibrated exit unreachable when
  `v_r(E_0)` is large, assuming that Section F.5 retains layout `0` and that `U_r ≤ 3 c_r`. The
  retained layout follows the probe's witness (`chooseDst`), and `CalCtx` records no bound on
  `U_r`. So the stage branches on whether every cycle finds a nomination, and a shortfall goes to
  `PassCalExit` with `3 λ v_r(Z) < 2 v_r(E_0)`.
* *The cycle lengths.* Good cycle sites give `len < k`, not `len ≤ 40`. The cycle argument works
  with `len < k` and `λ = u_fee / (8 k)`.
* *The back titles.* A back title outside every head and outside its cycle needs `c₂ + len < k`,
  which good sites do not give, so we do not re-pick them. The heads are distinct
  (`CycleSites.Good.hd_injective`).
* *The list lengths.* The comparison lists have at most `10 + 20006 A_{j-1}` pieces, beyond the
  `1000 k` of `highWit_unfunded_absurd`. Since `A_{j-1} ≤ 4 k²`, the list factor still fits `N²`
  (`listFactor_A`), and `highGap_gt` applies.
* *`RootPassTail`.* Its specification does not provide the validity of the input, so this tail is
  not a `RootPassTail`. We assemble the root step anew instead (`runRootFineOriented`).
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootPass

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The oriented trial and the calibrated exit of passed nominations

The passed tail needs two stages that this module does not build. The first is the oriented trial
of Sections E.1 and F.4: a new ready hand-off on the same stock, whose layout `0` places the cycle
pairs in an orientation with large alternating sums, and whose state carries no compression error.
The second is the calibrated exit after every nomination passed. We state both as callbacks, each
with the obligation that the paper's argument meets. -/

section Interfaces

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites refBuyers)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee lamHi hD)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (CalCtx)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)

variable {n K k : ℕ}

/-- The cycles of the reference buyer's heavy component. -/
abbrev RefCyc (inp : EnclosedLevelInput n K k) : Type :=
  AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref)

/-- **The oriented hand-off**: a ready hand-off whose layout `0` places the cycle pairs in the
chosen orientation, with the cycles that this orientation makes pass. -/
structure OrientedReady (inp : EnclosedLevelInput n K k) where
  r : FinePrelimReady n K k
  c₃ : ℕ
  cyc : Fin c₃ → RefCyc inp

/-- The reference buyer's reading of the debit table of layout `a`: minus her value of the debit
intervals. -/
noncomputable def debT (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (i l : Fin k) : ℝ :=
  -listVal (V (inp.reader inp.r_ref)) (ext.debits a i l)

/-- **What the oriented trial guarantees.** The hand-off is valid with fine stock, the same passed
calibration and positive reserves, it has no compression error, and its children keep the loop
invariant. The child of layout `0` reads every buyer of the reference component in the reference
buyer's measure. At least `c_ord d_j` edge-disjoint short cycles of that component have alternating
sum at least `u_fee v_r(Z) / 2` in the reference buyer's reading of the debit table of layout `0`
(Sections E.1 and E.3, with the face debits of Section F.4). -/
structure OrientedOK (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (res : CalibrationPrefixResult (Fin k)) (o : OrientedReady inp) : Prop where
  ready : o.r.Valid j₀ V inp
  fine : o.r.v2.lay.S.kind = .fine
  cal : o.r.v2.cal = some res
  pos : ∀ i, 0 < o.r.v2.lay.S.bVal i
  bErr0 : ∀ i, o.r.v2.st.bErr i = 0
  loopI : ∀ a, LoopI K (o.r.v2.st.layout a).child
  cread : ∀ b ∈ refBuyers inp, (o.r.v2.st.layout 0).child.reader b = inp.reader inp.r_ref
  count : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (o.c₃ : ℝ)
  disj : Pairwise fun y₁ y₂ : Fin o.c₃ => Disjoint (o.cyc y₁).edgeSet (o.cyc y₂).edgeSet
  len : ∀ y, (o.cyc y).len < k
  orient : ∀ y, uFee k * inp.mval V inp.r_ref res.Z.toSet / 2 ≤
    (o.cyc y).altSum (debT V inp o.r.v2.ext 0)

/-- **The oriented trial** (Sections E.1, E.3 and F.4): after passed marks of the low window, it
returns an outcome with the guarantee of the audit, or an oriented hand-off, within `6/64` of the
level budget. -/
structure OrientedTrial where
  C_w_ot : ℝ
  run : ∀ {n K k : ℕ} (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k),
    CalibrationPrefixResult (Fin k) → (D : CycleSites k r.v2.lay.S.numForeground) →
    (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ → RWTree n (EnclosedLevelOutcome k ⊕ OrientedReady inp)
  spec : ∀ (C_w : ℝ), C_w_ot ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ),
    PassCtx C_w j₀ V inp r res D mk hZ → r.v2.lay.site = D.site (depot₀ inp) →
    ZeroMErrHyp V inp r.v2 → (∀ a, LoopI K (r.v2.st.layout a).child) →
    SpecDep V (fun o q => (q : ℝ) ≤ (6 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
      (∀ x, o = .inr x → OrientedOK j₀ V inp res x)) (run inp r res D mk hZ)

/-- The comparison lists of a nominated edge `(i, l)` of layout `0` against the stopped matching
`M`: the debits of `(i, l)` with the recut grants of `M i`, and the debits of `(i, M i)` with the
recut grants of `l`. -/
def nomL (ext : DenseAuditExtData n K k) (recut : Fin 2 → Fin k → List CakeSlot)
    (M : Fin k ≃ Fin k) (e : Fin k × Fin k) : List CakeSlot :=
  ext.debits 0 e.1 e.2 ++ recut 0 (M e.1)

def nomR (ext : DenseAuditExtData n K k) (recut : Fin 2 → Fin k → List CakeSlot)
    (M : Fin k ≃ Fin k) (e : Fin k × Fin k) : List CakeSlot :=
  ext.debits 0 e.1 (M e.1) ++ recut 0 e.2

/-- The stopped matching of layout `0`. -/
def stopM (inp : EnclosedLevelInput n K k) (steps : Fin 2 → List (ChildStep n K k)) :
    Fin k ≃ Fin k :=
  OracleDenseF5Recut.recMatch inp.M₀ (steps 0)

/-- **What the nomination stage hands to the calibrated exit.** `none`: some passing cycle
nominates no edge, and then the held chart of layout `0` is large for the reference buyer. `some`:
every passing cycle nominates an edge on it whose comparison lists the reference buyer separates
by at least `λ v_r(Z)` and the nominated row by at least `h_D c_i`. -/
def NomFacts (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (res : CalibrationPrefixResult (Fin k)) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ)) → Prop
  | none => ∃ t, (steps 0).getLast? = some t ∧
      3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet <
        2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t))
  | some (nom, g) => ∀ y, nom y ∈ (o.cyc y).edgeSet ∧
      lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
        OracleDenseFineCycleStage.listGap V inp inp.r_ref
          (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
          (nomR o.r.v2.ext recut (stopM inp steps) (nom y)) ∧
      g y = OracleDenseFineCycleStage.listGap V inp (nom y).1
          (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
          (nomR o.r.v2.ext recut (stopM inp steps) (nom y)) ∧
      hD k * resC o.r (nom y).1 ≤ g y

/-- **The calibrated exit after the nominations** (Sections F.4 and F.5). Section F.5 ran without
auxiliary or extra demands, and every demand is unfunded. With what the nominations learned, the
exit returns an outcome with the guarantee of the audit within `5/64` of the level budget. -/
structure PassCalExit where
  C_w_pc : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) →
    (inp : EnclosedLevelInput n K k) → CalibrationPrefixResult (Fin k) → (o : OrientedReady inp) →
    Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ)) → (Fin 2 → List (ChildStep n K k)) →
    (Fin 2 → Fin k → List CakeSlot) → SmallEData k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_pc ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
    (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ)
    (o : OrientedReady inp) (nr : Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ)))
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (res' : OracleDenseF5Probe.RecutProbeRes k) (u : Fin k) (Dd : SmallEData k),
    PassCtx C_w j₀ V inp r res D mk hZ → OrientedOK j₀ V inp res o →
    RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut →
    NomFacts V inp res o steps recut nr →
    CalCtx C_w j₀ V inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0) (fun _ => 0)
      (fun _ => 0) 0 res' u Dd →
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run blk inp res o nr steps recut Dd)

end Interfaces

/-! ### The heads of good cycle sites are distinct

The oriented trial flips the pair of cycle `x` between its head and its back title. We record that
the heads of good cycle sites are distinct, since they are heads of distinct angles. -/

section Heads

open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites)

variable {n K k : ℕ}

/-- **The heads of good cycle sites are distinct.** -/
lemma CycleSites.Good.hd_injective {inp : EnclosedLevelInput n K k} {nf : ℕ}
    {Δ : Fin nf → Fin k → ℝ} {c : Fin k → ℝ} {D : CycleSites k nf} (hD : D.Good inp Δ c) :
    Function.Injective D.hd := by
  obtain ⟨cand, q, pairOf, head, wit, cyc, which, hA, -, -, -, -, -, hhd, -, -⟩ := hD
  intro x y h
  rw [hhd x, hhd y] at h
  exact which.injective (hA.head_inj h)

end Heads

/-! ## Part 2: The stopped table and the cycle argument

After the trial, layout `0` stopped at the matching `M = stopM`. In the reference buyer's measure,
the child sees the stopped table `T(i, l) = -v_r(debits_{il}) + v_r(recut_l)` (`stopT`). We want each
passing cycle to nominate an edge whose gap against `M` is large. Adding the recut grants of a title
is a column constant, so the alternating sum of a cycle is the same in the stopped table as in the
debit table (`altSum_stopT`). The gap of a nominated edge `(i, l)` against `M` is the reference
buyer's difference of the two comparison lists (`stopT_gap`). Finally, the gaps of a cycle against
`M` sum to its alternating sum plus the forward gaps of `M`, so when `M` trails every forward title
by at most `s`, one gap is at least `(S - L s) / L` (`exists_mGap`). -/

section StopTable

open LeanCubic.UpperBound.OracleDenseFineCycleStage (cycGap cycSum cycSum_eq nomEdge nomEdge_mem
  listGap)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (cycSum_eq_altSum)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal)

variable {n K k : ℕ}

/-- **The reference buyer's stopped table of layout `0`.** -/
noncomputable def stopT (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (ext : DenseAuditExtData n K k) (recut : Fin 2 → Fin k → List CakeSlot) (i l : Fin k) : ℝ :=
  debT V inp ext 0 i l + listVal (V (inp.reader inp.r_ref)) (recut 0 l)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {ext : DenseAuditExtData n K k} {recut : Fin 2 → Fin k → List CakeSlot}

/-- The recut grants add a column constant, so the alternating sums do not change. -/
lemma altSum_stopT {G : BipOpenGraph (Fin k) (Fin k)} (C : AltCycle G) :
    C.altSum (stopT V inp ext recut) = C.altSum (debT V inp ext 0) := by
  have h := C.altSum_add_row_col (debT V inp ext 0) (fun _ => 0)
    (fun l => listVal (V (inp.reader inp.r_ref)) (recut 0 l))
  have e : (fun i l => debT V inp ext 0 i l + (fun _ : Fin k => (0 : ℝ)) i +
      (fun l => listVal (V (inp.reader inp.r_ref)) (recut 0 l)) l) = stopT V inp ext recut := by
    funext i l; unfold stopT; ring
  rw [e] at h
  exact h

/-- **The gap of a nominated edge is the reference buyer's gap of its comparison lists.** -/
lemma stopT_gap (M : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    stopT V inp ext recut e.1 (M e.1) - stopT V inp ext recut e.1 e.2 =
      listGap V inp inp.r_ref (nomL ext recut M e) (nomR ext recut M e) := by
  unfold stopT debT nomL nomR listGap
  simp only [List.map_append, List.sum_append]
  unfold listVal EnclosedLevelInput.mval
  ring

variable {G : BipOpenGraph (Fin k) (Fin k)}

/-- The gap of position `u` of a cycle against a matching `M`: the row gap of the nominated
backward edge `(b_{u+1}, t_u)`. -/
def mGap (T : Fin k → Fin k → ℝ) (C : AltCycle G) (M : Fin k ≃ Fin k) (u : Fin C.len) : ℝ :=
  T (nomEdge C u).1 (M (nomEdge C u).1) - T (nomEdge C u).1 (nomEdge C u).2

/-- The gaps against `M` sum to the alternating sum plus the forward gaps of `M`. -/
lemma sum_mGap (T : Fin k → Fin k → ℝ) (C : AltCycle G) (M : Fin k ≃ Fin k) :
    ∑ u, mGap T C M u = C.altSum T +
      ∑ u, (T (C.buyer u) (M (C.buyer u)) - T (C.buyer u) (C.title u)) := by
  have hsplit : ∀ u, mGap T C M u =
      (T (C.buyer (C.next u)) (M (C.buyer (C.next u))) -
        T (C.buyer (C.next u)) (C.title (C.next u))) + cycGap T C u := by
    intro u; unfold mGap cycGap nomEdge; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · show cycSum T C = C.altSum T
    exact cycSum_eq_altSum T C
  · exact Equiv.sum_comp C.next
      (fun u => T (C.buyer u) (M (C.buyer u)) - T (C.buyer u) (C.title u))

/-- **The cycle argument against a matching.** If the alternating sum is at least `S` and `M`
trails every forward title of the cycle by at most `s`, some position has gap at least
`(S - L s) / L` against `M`. -/
theorem exists_mGap (T : Fin k → Fin k → ℝ) (C : AltCycle G) (M : Fin k ≃ Fin k) {S s : ℝ}
    (hS : S ≤ C.altSum T)
    (hs : ∀ u, T (C.buyer u) (C.title u) - T (C.buyer u) (M (C.buyer u)) ≤ s) :
    ∃ u, (S - C.len * s) / C.len ≤ mGap T C M u := by
  by_contra hno
  push Not at hno
  have hL : (0 : ℝ) < C.len := by have := C.hlen; exact_mod_cast this
  have hne : (Finset.univ : Finset (Fin C.len)).Nonempty := ⟨⟨0, C.hlen⟩, Finset.mem_univ _⟩
  have h1 : ∑ u, mGap T C M u < ∑ _u : Fin C.len, (S - C.len * s) / C.len :=
    Finset.sum_lt_sum_of_nonempty hne fun u _ => hno u
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hL.ne'] at h1
  have h2 : -(C.len * s) ≤ ∑ u, (T (C.buyer u) (M (C.buyer u)) - T (C.buyer u) (C.title u)) := by
    have : ∑ _u : Fin C.len, -s ≤
        ∑ u, (T (C.buyer u) (M (C.buyer u)) - T (C.buyer u) (C.title u)) :=
      Finset.sum_le_sum fun u _ => by linarith [hs u]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  rw [sum_mGap] at h1
  linarith

open Classical in
/-- The position of largest value of a function on the positions of a cycle. -/
noncomputable def bestPos (C : AltCycle G) (f : Fin C.len → ℝ) : Fin C.len :=
  (Finset.univ.exists_max_image f ⟨⟨0, C.hlen⟩, Finset.mem_univ _⟩).choose

lemma le_bestPos (C : AltCycle G) (f : Fin C.len → ℝ) (u : Fin C.len) : f u ≤ f (bestPos C f) :=
  (Finset.univ.exists_max_image f ⟨⟨0, C.hlen⟩, Finset.mem_univ _⟩).choose_spec.2 u
    (Finset.mem_univ _)

end StopTable

/-! ## Part 3: The nomination stage and the hand-off to Section F.5

After the audit core returns the recut grants, the stage works on layout `0` in four steps.

1. The reference buyer reads `v_r(Z)` and the intact grants of every title that has a reader. Each
   title's grants are read once (`refStage`).
2. She reads the debits of every backward edge of every cycle and of its row's stopped match
   (`debStage`). This fixes the stopped table on the cycles, and each cycle proposes its position of
   largest gap against the stopped matching (`bestOf`).
3. If every cycle's best gap reaches `λ v_r(Z)` with `λ = u_fee / (8 k)`, the nominations are these
   edges. The nominated rows read their true gaps from one table of all readers' readings of the
   intact grants (`trueStage`). A gap below `h_D c_i` runs the high window on its comparison lists
   (`highStage`), and the row reads the two pieces of its pair.
4. If some cycle's best gap falls short, the stage reports it.

Then Section F.5 runs (`passF5`). A failed nomination becomes an extra demand of its row, with the
reference buyer as the witness and the two special slots that hold the pair. Otherwise Section F.5
runs without demands, and its calibrated exit is the callback `PassCalExit`. -/

section Protocol

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nomEdge lamHi hD highStage HighOut)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData evalTable)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (FineF5Runner ExtraWit noWit)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut stHandOff)
open LeanCubic.UpperBound.OracleDenseMaster (pairSteps)
open LeanCubic.UpperBound.OracleDenseF1Complete (runDenseF1Core)
open LeanCubic.UpperBound.OracleLastFineLayout (runFun)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom)

variable {n K k : ℕ}

/-- Read the sum of a list of slots in one measure. -/
noncomputable def readSum (i : Fin n) (L : List CakeSlot) : RWTree n ℝ :=
  (OracleEncBotStep1.readList i L).map List.sum

/-- The positions of all cycles. -/
abbrev CycIdx {inp : EnclosedLevelInput n K k} (o : OrientedReady inp) : Type :=
  Σ y : Fin o.c₃, Fin (o.cyc y).len

/-- The nominated edge of a position. -/
noncomputable def posEdge {inp : EnclosedLevelInput n K k} (o : OrientedReady inp) (p : CycIdx o) : Fin k × Fin k :=
  nomEdge (o.cyc p.1) p.2

/-- **Step 1**: the reference buyer reads the grants of every title that has a reader. -/
noncomputable def refStage (inp : EnclosedLevelInput n K k) (g : Fin k → List CakeSlot) :
    RWTree n (Fin k → CakeSlot → Fin n → ℝ) :=
  runFun fun l : Fin k =>
    if (inp.G.readers l).Nonempty then evalTable {inp.reader inp.r_ref} (g l)
    else .pure fun _ _ => 0

/-- **Step 2**: the reference buyer reads the debits of every backward edge of the cycles and of
its row's stopped match. -/
noncomputable def debStage (inp : EnclosedLevelInput n K k) (o : OrientedReady inp)
    (M : Fin k ≃ Fin k) : RWTree n (CycIdx o → ℝ × ℝ) :=
  runFun fun p : CycIdx o =>
    (readSum (inp.reader inp.r_ref) (o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2)).bind
      fun x => (readSum (inp.reader inp.r_ref)
        (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1))).map fun z => (x, z)

/-- The value of the recut grants of title `l` in reader `ρ`, from a table of readings. -/
noncomputable def rvOf (tbl : Fin k → CakeSlot → Fin n → ℝ) (ρ : Fin n)
    (recut : Fin 2 → Fin k → List CakeSlot) (l : Fin k) : ℝ :=
  ((recut 0 l).map fun S => tbl l S ρ).sum

/-- The modeled gap of an edge against `M`, from the debit readings `dv` and the recut readings. -/
def gapOf (rv : Fin k → ℝ) (dv : ℝ × ℝ) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) : ℝ :=
  (-dv.2 + rv (M e.1)) - (-dv.1 + rv e.2)

/-- The position of largest modeled gap on cycle `y`. -/
noncomputable def bestOf {inp : EnclosedLevelInput n K k} (o : OrientedReady inp)
    (gm : CycIdx o → ℝ) (y : Fin o.c₃) : Fin (o.cyc y).len :=
  bestPos (o.cyc y) fun u => gm ⟨y, u⟩

/-- The nominations: the edge of largest modeled gap on every cycle. -/
noncomputable def nomOf {inp : EnclosedLevelInput n K k} (o : OrientedReady inp)
    (best : (y : Fin o.c₃) → Fin (o.cyc y).len) (y : Fin o.c₃) : Fin k × Fin k :=
  posEdge o ⟨y, best y⟩

/-- **Step 3**: the true gaps of the nominations, from all readers' readings of the intact grants
and the nominated rows' readings of their debits. -/
noncomputable def trueStage (inp : EnclosedLevelInput n K k) (o : OrientedReady inp)
    (recut : Fin 2 → Fin k → List CakeSlot) (M : Fin k ≃ Fin k)
    (nom : Fin o.c₃ → Fin k × Fin k) : RWTree n (Fin o.c₃ → ℝ) :=
  (evalRecutLayoutScores inp (intactGrants o.r.v2.st 0 (recut 0))).bind fun tbl =>
    (runFun fun y : Fin o.c₃ =>
      (readSum (inp.reader (nom y).1) (o.r.v2.ext.debits 0 (nom y).1 (nom y).2)).bind fun x =>
        (readSum (inp.reader (nom y).1) (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1))).map
          fun z => (x, z)).map fun dI y =>
      gapOf (rvOf tbl (inp.reader (nom y).1) recut) (dI y) M (nom y)

/-- The outcome of the nomination stage. -/
inductive PassOut (k c : ℕ)
  | disc (o : EnclosedLevelOutcome k)
  | big
  | pass (nom : Fin c → Fin k × Fin k) (g : Fin c → ℝ)
  | fail (i : Fin k) (X Y : CakeSlot) (vX vY : ℝ)

/-- After a high window on the lists of row `i`: a discrepancy, or the row's readings of the pair. -/
noncomputable def afterHigh {c : ℕ} (inp : EnclosedLevelInput n K k) (i : Fin k) :
    HighOut k → RWTree n (PassOut k c)
  | .disc d => .pure (.disc d)
  | .wit X Y => (readSum (inp.reader i) [X]).bind fun vX =>
      (readSum (inp.reader i) [Y]).map fun vY => .fail i X Y vX vY

open Classical in
/-- The check of the true gaps against `h_D c_i`, and the high window of a failed one. -/
noncomputable def checkStage (inp : EnclosedLevelInput n K k) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (recut : Fin 2 → Fin k → List CakeSlot) (M : Fin k ≃ Fin k)
    (nom : Fin o.c₃ → Fin k × Fin k) (g : Fin o.c₃ → ℝ) : RWTree n (PassOut k o.c₃) :=
  if hf : ∃ y, g y < hD k * resC o.r (nom y).1 then
    (highStage inp o.r.v2.full.sv (nom hf.choose).1 (W0 o.r) (zHost o.r) (spare0 o.r) res.Z
        (nomL o.r.v2.ext recut M (nom hf.choose)) (nomR o.r.v2.ext recut M (nom hf.choose))
        (lamHi k)).bind (afterHigh inp (nom hf.choose).1)
  else .pure (.pass nom g)

open Classical in
/-- The nominations, or the report that some cycle's best gap falls short. -/
noncomputable def nominate (inp : EnclosedLevelInput n K k) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (recut : Fin 2 → Fin k → List CakeSlot) (M : Fin k ≃ Fin k)
    (zr : ℝ) (gm : CycIdx o → ℝ) : RWTree n (PassOut k o.c₃) :=
  if ∀ y, lamHi k * zr ≤ gm ⟨y, bestOf o gm y⟩ then
    (trueStage inp o recut M (nomOf o (bestOf o gm))).bind
      (checkStage inp res o recut M (nomOf o (bestOf o gm)))
  else .pure .big

/-- **The nomination stage** on layout `0`. -/
noncomputable def nomStageP (inp : EnclosedLevelInput n K k) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : RWTree n (PassOut k o.c₃) :=
  (readSum (inp.reader inp.r_ref) [res.Z]).bind fun zr =>
    (refStage inp (intactGrants o.r.v2.st 0 (recut 0))).bind fun tbl =>
      (debStage inp o (stopM inp steps)).bind fun dv =>
        nominate inp res o recut (stopM inp steps) zr fun p =>
          gapOf (rvOf tbl (inp.reader inp.r_ref) recut) (dv p) (stopM inp steps) (posEdge o p)

/-- The special slot of index `s`. -/
noncomputable def hostOf (r : FinePrelimReady n K k) (s : Fin 8) : CakeSlot := atom r.v2.lay.S (.sp s)

open Classical in
/-- Two different special slots among the spare, `W_0` and the calibration host that hold `X` and
`Y`, in a fixed order of preference. -/
noncomputable def hostPair (r : FinePrelimReady n K k) (X Y : CakeSlot) : Fin 8 × Fin 8 :=
  if X.toSet ⊆ (hostOf r 2).toSet ∧ Y.toSet ⊆ (hostOf r 0).toSet then (2, 0)
  else if X.toSet ⊆ (hostOf r 2).toSet ∧ Y.toSet ⊆ (hostOf r 7).toSet then (2, 7)
  else if X.toSet ⊆ (hostOf r 0).toSet ∧ Y.toSet ⊆ (hostOf r 2).toSet then (0, 2)
  else if X.toSet ⊆ (hostOf r 0).toSet ∧ Y.toSet ⊆ (hostOf r 7).toSet then (0, 7)
  else if X.toSet ⊆ (hostOf r 7).toSet ∧ Y.toSet ⊆ (hostOf r 2).toSet then (7, 2)
  else (7, 0)

/-- The extra demand of a failed nomination of row `i`: her separation of the pair. -/
noncomputable def failExtra (i : Fin k) (vX vY : ℝ) (a : Fin k) : ℝ :=
  if a = i then |vX - vY| else 0

/-- The witness of the extra demand: the reference buyer with the two special slots of the pair. -/
noncomputable def failWit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X Y : CakeSlot) (_ : Fin k) : ExtraWit k :=
  ⟨inp.r_ref, (hostPair r X Y).1, (hostPair r X Y).2, X, Y⟩

/-- **Section F.5 after the nominations.** -/
noncomputable def passF5 (F5 : FineF5Runner) (PC : PassCalExit) {β : Type} [DecidableEq β]
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : PassOut k o.c₃ → RWTree n (EnclosedLevelOutcome k)
  | .disc out => .pure out
  | .big => F5.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun Dd => PC.run blk inp res o none steps recut Dd
  | .pass nom g => F5.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun Dd => PC.run blk inp res o (some (nom, g)) steps recut Dd
  | .fail i X Y vX vY => F5.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
      (failExtra i vX vY) (fun _ => 0) (failWit inp o.r X Y) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => .pure (nilOut inp)

/-- **The passed cycle tail with an oriented trial**: the oriented trial, the children of both
layouts, the audit core, the nomination stage and Section F.5. -/
noncomputable def runRootPassOriented (F5 : FineF5Runner) (OT : OrientedTrial) (PC : PassCalExit)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k))
    (D : OracleDenseFineRootComplete.CycleSites k r.v2.lay.S.numForeground)
    (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (OT.run inp r res D mk hZ).bind fun x =>
    match x with
    | .inl out => .pure out
    | .inr o =>
      (OracleDenseMasterV2.runChildLoops rec blk inp o.r.v2.st).bind fun L =>
        (runDenseF1Core inp (stHandOff o.r.v2.st o.r.v2.ext 0 fun _ => .pure (nilOut inp)) blk
            (pairSteps L.1 L.2)).bind fun c =>
          match c with
          | .inl out => .pure out
          | .inr recut =>
              (nomStageP inp res o (pairSteps L.1 L.2) recut).bind
                (passF5 F5 PC blk inp res o (pairSteps L.1 L.2) recut)

end Protocol

/-! ## Part 4: The readings

Each reading stage returns exact values. The reference buyer's readings cost one query per intact
grant of a title with a reader, and ten per position of a cycle. The true gaps cost the readings of
all readers on the intact grants, which the extended invariant bounds by `(Dcoef + 10002) A_{j-1}`,
and ten per nomination. -/

section ReadSpecs

open LeanCubic.UpperBound.OracleDenseFineCycleStage (listGap)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal evalTable evalTable_spec
  titleReaders)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleLastFineLayout (runFun spec_runFun)

variable {n K k : ℕ}

lemma readSum_spec (V : Fin n → CakeValuation) (i : Fin n) (L : List CakeSlot) :
    RWTree.Spec V (fun x => x = listVal (V i) L) L.length (readSum i L) :=
  (OracleEncBotStep1.readList_spec V i L).map fun xs hxs => by rw [hxs]; rfl

lemma refStage_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (g : Fin k → List CakeSlot) :
    RWTree.Spec V (fun tbl => ∀ l, (inp.G.readers l).Nonempty → ∀ S ∈ g l,
        tbl l S (inp.reader inp.r_ref) = (V (inp.reader inp.r_ref)).val S.toSet)
      (∑ l, if (inp.G.readers l).Nonempty then (g l).length else 0) (refStage inp g) := by
  unfold refStage
  refine spec_runFun (fun l (tbl : CakeSlot → Fin n → ℝ) => (inp.G.readers l).Nonempty →
      ∀ S ∈ g l, tbl S (inp.reader inp.r_ref) = (V (inp.reader inp.r_ref)).val S.toSet) _ _
    fun l => ?_
  by_cases h : (inp.G.readers l).Nonempty
  · rw [ite_eq_left h, ite_eq_left h]
    have hs := evalTable_spec V {inp.reader inp.r_ref} (g l)
    rw [Finset.card_singleton, mul_one] at hs
    exact hs.mono_post fun tbl htbl _ S hS => htbl S hS _ (Finset.mem_singleton_self _)
  · rw [ite_eq_right h, ite_eq_right h]
    exact .pure fun h' => absurd h' h

lemma debStage_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (o : OrientedReady inp) (M : Fin k ≃ Fin k) :
    RWTree.Spec V (fun dv => ∀ p, dv p =
        (listVal (V (inp.reader inp.r_ref)) (o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2),
          listVal (V (inp.reader inp.r_ref))
            (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1))))
      (∑ p, ((o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2).length +
        (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1)).length)) (debStage inp o M) := by
  unfold debStage
  exact spec_runFun (V := V) (fun p (d : ℝ × ℝ) => d =
      (listVal (V (inp.reader inp.r_ref)) (o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2),
        listVal (V (inp.reader inp.r_ref))
          (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1))))
    (fun p => (o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2).length +
      (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1)).length)
    (fun p => (readSum (inp.reader inp.r_ref)
      (o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2)).bind fun x =>
        (readSum (inp.reader inp.r_ref)
          (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1))).map fun z => (x, z))
    fun p => (readSum_spec V _ _).bind fun x hx => (readSum_spec V _ _).map fun z hz => by
      rw [hx, hz]

/-- The reading of the recut grants from an exact table. -/
lemma rvOf_eq {V : Fin n → CakeValuation} {tbl : Fin k → CakeSlot → Fin n → ℝ} {ρ : Fin n}
    {recut : Fin 2 → Fin k → List CakeSlot} {l : Fin k}
    (h : ∀ S ∈ recut 0 l, tbl l S ρ = (V ρ).val S.toSet) :
    rvOf tbl ρ recut l = listVal (V ρ) (recut 0 l) := by
  unfold rvOf listVal
  congr 1
  exact List.map_congr_left h

/-- The modeled gap of exact readings is the reference measure's gap of the comparison lists. -/
lemma gapOf_eq {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {i : Fin k}
    {ext : DenseAuditExtData n K k} {recut : Fin 2 → Fin k → List CakeSlot} {M : Fin k ≃ Fin k}
    {e : Fin k × Fin k} {rv : Fin k → ℝ} {dv : ℝ × ℝ}
    (hrv1 : rv (M e.1) = listVal (V (inp.reader i)) (recut 0 (M e.1)))
    (hrv2 : rv e.2 = listVal (V (inp.reader i)) (recut 0 e.2))
    (hdv : dv = (listVal (V (inp.reader i)) (ext.debits 0 e.1 e.2),
      listVal (V (inp.reader i)) (ext.debits 0 e.1 (M e.1)))) :
    gapOf rv dv M e = listGap V inp i (nomL ext recut M e) (nomR ext recut M e) := by
  unfold gapOf listGap nomL nomR
  rw [hrv1, hrv2, hdv]
  simp only [List.map_append, List.sum_append]
  unfold listVal EnclosedLevelInput.mval
  ring

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The true gaps** of the nominations, when the nominated edges and the rows' stopped matches
are edges of the call. -/
theorem trueStage_spec (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (o : OrientedReady inp) (recut : Fin 2 → Fin k → List CakeSlot)
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants o.r.v2.st 0 (recut 0)))
    (M : Fin k ≃ Fin k) (nom : Fin o.c₃ → Fin k × Fin k) :
    SpecDep V (fun g q => (∀ y, nom y ∈ inp.G.edges → ((nom y).1, M (nom y).1) ∈ inp.G.edges →
        g y = listGap V inp (nom y).1 (nomL o.r.v2.ext recut M (nom y))
          (nomR o.r.v2.ext recut M (nom y))) ∧
      (q : ℝ) ≤ (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) +
        ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
          (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ))
      (trueStage inp o recut M nom) := by
  unfold trueStage
  refine (evalRecutLayoutScores_spec2 hinp hfrag).bind fun tbl q₁ ⟨htbl, hq₁⟩ => ?_
  have hs := spec_runFun (V := V) (fun y (d : ℝ × ℝ) => d =
      (listVal (V (inp.reader (nom y).1)) (o.r.v2.ext.debits 0 (nom y).1 (nom y).2),
        listVal (V (inp.reader (nom y).1)) (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1))))
    (fun y => (o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
      (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length)
    (fun y => (readSum (inp.reader (nom y).1) (o.r.v2.ext.debits 0 (nom y).1 (nom y).2)).bind
      fun x => (readSum (inp.reader (nom y).1)
        (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1))).map fun z => (x, z))
    (fun y => (readSum_spec V _ _).bind fun x hx => (readSum_spec V _ _).map fun z hz => by
      rw [hx, hz])
  refine (SpecDep.of_spec hs).map fun dI q₂ ⟨hdI, hq₂⟩ => ⟨fun y he hM => ?_, ?_⟩
  · have hread : ∀ l, (nom y).1 ∈ inp.G.readers l → ∀ S ∈ recut 0 l,
        tbl l S (inp.reader (nom y).1) = (V (inp.reader (nom y).1)).val S.toSet := by
      intro l hl S hS
      exact htbl l S (List.mem_append_right _ hS) _ (Finset.mem_image_of_mem _ hl)
    refine gapOf_eq (rvOf_eq (hread _ (BipOpenGraph.mem_readers.mpr hM)))
      (rvOf_eq (hread _ (BipOpenGraph.mem_readers.mpr he))) (hdI y)
  · have : (q₂ : ℝ) ≤ ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
        (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ) := by exact_mod_cast hq₂
    push_cast at this ⊢
    linarith

end ReadSpecs

/-! ## Part 5: What the nomination stage guarantees

We collect the facts that the stage uses in `NomCtx`: the oriented hand-off, the passed calibration,
the extended invariant of the intact grants, the stopped matching and the recut grants inside
`W_0`. Given a bound `s` on how far the stopped matching trails the forward titles of the cycles,
the stage returns a verified discrepancy, the passed nominations of `NomFacts`, a failed nomination
with its high-window pair, or the report that some cycle falls short. In the last case the cycle
argument gives `3 λ v_r(Z) < s` (`nominate_spec`). -/

section NomSpec

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers rootHosts
  root_cal_ref cycle_buyer_mem)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nomEdge nomEdge_mem lamHi hD uFee listGap
  highStage highStage_spec HighPost HighOut highCostD hD_le_lamHi lamHi_pos lamHi_le_one uFee_pos)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (half_pow_le_yp)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_def)
open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta)

variable {n K k : ℕ}

/-- What the stage reports. -/
def PassPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (res : CalibrationPrefixResult (Fin k)) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) (s : ℝ) :
    PassOut k o.c₃ → Prop
  | .disc out => out.Sem C_w V inp ∧ ∃ D i₁ i₂, out = .discrepancy D i₁ i₂
  | .big => 3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet < s
  | .pass nom g => NomFacts V inp res o steps recut (some (nom, g))
  | .fail i X Y vX vY => i ∈ refBuyers inp ∧ vX = inp.mval V i X.toSet ∧
      vY = inp.mval V i Y.toSet ∧ ∃ t : ℕ, (6 * ((t + 1 : ℕ) : ℝ) + 4) * yp k 2 ≤ 1 ∧
        HighPost C_w V inp o.r.v2.full.sv i (W0 o.r) (zHost o.r) (spare0 o.r) t (lamHi k)
          (resC o.r i) (.wit X Y)

/-- What the nomination stage needs. -/
structure NomCtx (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  inp_valid : inp.Valid j₀ V
  ok : OrientedOK j₀ V inp res o
  passed : res.passed = true
  hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers
  frag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants o.r.v2.st 0 (recut 0))
  matching : inp.G.IsPerfectMatching (stopM inp steps)
  recut_sub : ∀ l, ∀ S ∈ recut 0 l, S.toSet ⊆ (W0 o.r).toSet

/-- The dyadic exponent of the high window is at most `m` when `2^{-m} ≤ λ / 4`. -/
lemma highWindowScale_le {lam : ℝ} {m : ℕ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hm : (1 / 2 : ℝ) ^ m ≤ lam / 4) : highWindowScale lam ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨h1, -⟩ := highWindowScale_spec hl0 hl1
  have h2 : (1 / 2 : ℝ) ^ (highWindowScale lam) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
  linarith

/-- `32 k N^{-838} ≤ N^{-836}`, so `N^{-838} ≤ λ / 4` at `λ = u_fee / (8 k)`. -/
lemma yp838_le_lamHi (hk : 1 ≤ k) : yp k 838 ≤ lamHi k / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : yp k 838 = yp k 836 * yp k 2 := by rw [← yp_add]
  have e2 : yp k 2 = yp k 1 * yp k 1 := by rw [← yp_add]
  have hy1 : (k : ℝ) * yp k 1 = 1 / 1000 := OracleDenseFineCycleStage.k_mul_yp_one hk
  have hy0 := yp_pos hk 1
  have h836 := yp_pos hk 836
  have hy1' : yp k 1 ≤ 1 := OracleDenseC2Prelim.yp_le_one hk 1
  have hkey : 32 * k * yp k 838 ≤ yp k 836 := by
    rw [e, e2]
    have : 32 * (k : ℝ) * (yp k 836 * (yp k 1 * yp k 1)) =
        32 * ((k : ℝ) * yp k 1) * yp k 1 * yp k 836 := by ring
    rw [this, hy1]
    nlinarith
  have hl : lamHi k / 4 = yp k 836 / (32 * k) := by
    unfold lamHi uFee; field_simp; ring
  rw [hl, le_div_iff₀ (by positivity)]
  linarith

/-- The dyadic exponent of the high window at `λ = u_fee / (8 k)`. -/
lemma highScale_le (hk : 1 ≤ k) : highWindowScale (lamHi k) ≤ 838 * (k + 10) :=
  highWindowScale_le (lamHi_pos hk) (lamHi_le_one hk)
    ((half_pow_le_yp hk 838).trans (yp838_le_lamHi hk))

/-- The high-window factor of lists of at most `10 + 20006 A_{j-1}` pieces fits `N²`. -/
lemma listFactor_A {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) {t : ℕ}
    (ht : (t : ℝ) ≤ 10 + 20006 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (6 * ((t + 1 : ℕ) : ℝ) + 4) * yp k 2 ≤ 1 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hA := OracleDenseF5Probe.budgetA_le_four_k_sq hinp (inp.j - 1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e2 : yp k 2 = yp k 1 * yp k 1 := by rw [← yp_add]
  have hy1 : (k : ℝ) * yp k 1 = 1 / 1000 := OracleDenseFineCycleStage.k_mul_yp_one hk
  have hy0 := yp_pos hk 1
  have hk2 : (k : ℝ) ^ 2 * yp k 2 = 1 / 1000000 := by
    rw [e2]; have : (k : ℝ) ^ 2 * (yp k 1 * yp k 1) = (k * yp k 1) * (k * yp k 1) := by ring
    rw [this, hy1]; norm_num
  have hy2 : yp k 2 ≤ 1 / 1000000 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h0 : 0 < yp k 2 := yp_pos hk 2
    nlinarith
  push_cast
  have ht' : (t : ℝ) ≤ 10 + 80024 * (k : ℝ) ^ 2 := by nlinarith
  have h0 : 0 < yp k 2 := yp_pos hk 2
  nlinarith

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {res : CalibrationPrefixResult (Fin k)}
  {o : OrientedReady inp} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma NomCtx.hk (h : NomCtx j₀ V inp blk res o steps recut) : 1 ≤ k :=
  le_trans (by norm_num) h.inp_valid.two_le_k

/-- Every edge of a cycle of the reference component is an edge of the call. -/
lemma cyc_edge_mem (C : RefCyc inp) {e : Fin k × Fin k} (he : e ∈ C.edgeSet) :
    e ∈ inp.G.edges :=
  (BipOpenGraph.mem_compSubgraph_edges.mp (C.edgeSet_subset he)).1

/-- The buyer of a nominated edge lies in the reference component. -/
lemma nomEdge_buyer_mem (C : RefCyc inp) (u : Fin C.len) : (nomEdge C u).1 ∈ refBuyers inp :=
  cycle_buyer_mem C (C.next u)

/-- The debits and the recut grants lie in `W_0`, so the comparison lists do. -/
lemma nomL_sub (h : NomCtx j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    ∀ S ∈ nomL o.r.v2.ext recut M e, S.toSet ⊆ (W0 o.r).toSet := by
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · have := h.ok.ready.v2.ext_valid.debits_sub 0 e.1 e.2 S hS
    rwa [h.ok.ready.v2.W_slot 0] at this
  · exact h.recut_sub _ S hS

lemma nomR_sub (h : NomCtx j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    ∀ S ∈ nomR o.r.v2.ext recut M e, S.toSet ⊆ (W0 o.r).toSet := by
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · have := h.ok.ready.v2.ext_valid.debits_sub 0 e.1 (M e.1) S hS
    rwa [h.ok.ready.v2.W_slot 0] at this
  · exact h.recut_sub _ S hS

/-- The comparison lists have at most `10 + 20006 A_{j-1}` pieces. -/
lemma nom_len_le (h : NomCtx j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k)
    (e : Fin k × Fin k) :
    (((nomL o.r.v2.ext recut M e).length + (nomR o.r.v2.ext recut M e).length : ℕ) : ℝ) ≤
      10 + 20006 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hinp := h.inp_valid
  have hd := h.ok.ready.v2.ext_valid.debits_len
  have hL : ∀ l, ((recut 0 l).length : ℝ) ≤ 10003 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro l
    have h1 := length_le_budgetA_of_frag2 (k25_of_cutoff hinp.K_cutoff)
      (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le h.frag l
    have h2 : (recut 0 l).length ≤ (intactGrants o.r.v2.st 0 (recut 0) l).length := by
      simp [intactGrants]
    have h2' : ((recut 0 l).length : ℝ) ≤ (intactGrants o.r.v2.st 0 (recut 0) l).length := by
      exact_mod_cast h2
    linarith
  unfold nomL nomR
  simp only [List.length_append]
  have h1 := hd 0 e.1 e.2
  have h2 := hd 0 e.1 (M e.1)
  have h3 := hL (M e.1)
  have h4 := hL e.2
  have h1' : ((o.r.v2.ext.debits 0 e.1 e.2).length : ℝ) ≤ 5 := by exact_mod_cast h1
  have h2' : ((o.r.v2.ext.debits 0 e.1 (M e.1)).length : ℝ) ≤ 5 := by exact_mod_cast h2
  push_cast
  linarith

/-- The cost of the high window on the comparison lists. -/
lemma highCost_le (h : NomCtx j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k)
    (e : Fin k × Fin k) :
    ((highCostD (lamHi k) ((nomL o.r.v2.ext recut M e).length +
      (nomR o.r.v2.ext recut M e).length) + (k + k) : ℕ) : ℝ) ≤
      200000 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hk := h.hk
  have hs := highScale_le hk
  have hl := nom_len_le h M e
  have hkA := OracleDenseF1Complete.k_le_A h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A h.inp_valid
  unfold highCostD
  have hs' : (highWindowScale (lamHi k) : ℝ) ≤ 838 * ((k : ℝ) + 10) := by exact_mod_cast hs
  push_cast
  push_cast at hl
  linarith

end NomSpec

section NomSpec2

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers rootHosts
  root_cal_ref)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nomEdge nomEdge_mem lamHi hD uFee listGap
  highStage highStage_spec HighPost HighOut highCostD hD_le_lamHi lamHi_pos lamHi_le_one uFee_pos)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {res : CalibrationPrefixResult (Fin k)}
  {o : OrientedReady inp} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma listVal_single (v : CakeValuation) (X : CakeSlot) : listVal v [X] = v.val X.toSet := by
  simp [listVal]

/-- **The check of the true gaps.** Every nomination lies on its cycle in the reference
component, the reference buyer separates its comparison lists by at least `λ v_r(Z)`, and `g` are
the true gaps. Then the check returns a verified discrepancy, a failed nomination with its pair, or
the passed nominations, within `200002 A_{j-1}` queries. -/
theorem checkStage_spec (h : NomCtx j₀ V inp blk res o steps recut) (s : ℝ)
    (nom : Fin o.c₃ → Fin k × Fin k) (g : Fin o.c₃ → ℝ)
    (hnom : ∀ y, nom y ∈ (o.cyc y).edgeSet ∧ (nom y).1 ∈ refBuyers inp)
    (hlead : ∀ y, lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
      listGap V inp inp.r_ref (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
        (nomR o.r.v2.ext recut (stopM inp steps) (nom y)))
    (hg : ∀ y, g y = listGap V inp (nom y).1 (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
        (nomR o.r.v2.ext recut (stopM inp steps) (nom y))) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 200002 * GlobalComplexity.budgetA K (inp.j - 1))
      (checkStage inp res o recut (stopM inp steps) nom g) := by
  classical
  have hinp := h.inp_valid
  have hk := h.hk
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hr := h.ok.ready
  unfold checkStage
  split_ifs with hf
  · set y := hf.choose with hydef
    have hy : g y < hD k * resC o.r (nom y).1 := hf.choose_spec
    set i := (nom y).1 with hidef
    have hi : i ∈ refBuyers inp := (hnom y).2
    have hcal := root_cal_ref hinp hr h.ok.fine h.ok.cal h.passed h.ok.pos h.hcomp hi
    have hH := rootHosts hinp hr h.ok.fine h.ok.cal h.passed h.ok.pos h.hcomp
    set M := stopM inp steps with hMdef
    set Lr := nomL o.r.v2.ext recut M (nom y)
    set Rr := nomR o.r.v2.ext recut M (nom y)
    have hθ := hD_le_lamHi hk hcal.1.le
    have hsmall : (Lr.map fun S => inp.mval V i S.toSet).sum -
        (Rr.map fun S => inp.mval V i S.toSet).sum ≤ lamHi k * resC o.r i / 8 := by
      have := hg y
      unfold listGap at this
      rw [← this]
      linarith
    have hs := highStage_spec C_w hinp hr.v2.sv_eq i (W0 o.r) (zHost o.r) (spare0 o.r) res.Z
      hH.W_sub hH.Zh_sub hH.sp_sub hH.WZ hH.Wsp hH.Zsp hH.Z_sub hH.fitW hH.fitZ Lr Rr
      (nomL_sub h M (nom y)) (nomR_sub h M (nom y)) hcal.1 hH.Zr hcal.2.1 (lamHi_pos hk)
      (lamHi_le_one hk) (hlead y) hsmall
    have hcost := highCost_le h M (nom y)
    refine (SpecDep.of_spec hs).bind fun ho q₁ ⟨hpost, hq₁⟩ => ?_
    have hq₁' : (q₁ : ℝ) ≤ 200000 * GlobalComplexity.budgetA K (inp.j - 1) :=
      le_trans (by exact_mod_cast hq₁) hcost
    cases ho with
    | disc d =>
        refine .pure ⟨hpost, ?_⟩
        push_cast; linarith
    | wit X Y =>
        unfold afterHigh
        refine (SpecDep.of_spec (readSum_spec V (inp.reader i) [X])).bind
          fun vX q₂ ⟨hvX, hq₂⟩ => ?_
        refine (SpecDep.of_spec (readSum_spec V (inp.reader i) [Y])).map
          fun vY q₃ ⟨hvY, hq₃⟩ => ⟨⟨hi, ?_, ?_, _, listFactor_A hinp (nom_len_le h M (nom y)),
            hpost⟩, ?_⟩
        · rw [hvX, listVal_single]; rfl
        · rw [hvY, listVal_single]; rfl
        · simp only [List.length_singleton] at hq₂ hq₃
          have : (q₂ : ℝ) ≤ 1 := by exact_mod_cast hq₂
          have : (q₃ : ℝ) ≤ 1 := by exact_mod_cast hq₃
          push_cast; linarith
  · push Not at hf
    refine .pure ⟨fun y => ⟨(hnom y).1, hlead y, hg y, hf y⟩, ?_⟩
    simp only [Nat.cast_zero]
    linarith

/-- **The cycle argument when a cycle falls short.** If the stopped matching trails every forward
title of the cycles by at most `s`, and the best modeled gap of a cycle is below `λ v_r(Z)`, then
`3 λ v_r(Z) < s`. -/
theorem big_of_short (h : NomCtx j₀ V inp blk res o steps recut) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s)
    {gm : CycIdx o → ℝ}
    (hgm : ∀ p, gm p = mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) (stopM inp steps) p.2)
    (y : Fin o.c₃)
    (hy : gm ⟨y, bestOf o gm y⟩ < lamHi k * inp.mval V inp.r_ref res.Z.toSet) :
    3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet < s := by
  have hk := h.hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set zr := inp.mval V inp.r_ref res.Z.toSet with hzr
  have hz0 : 0 ≤ zr := (V _).val_nonneg _
  set C := o.cyc y
  set T := stopT V inp o.r.v2.ext recut
  set M := stopM inp steps
  have hS : uFee k * zr / 2 ≤ C.altSum T := by rw [altSum_stopT]; exact h.ok.orient y
  obtain ⟨u, hu⟩ := exists_mGap T C M hS (hshort y)
  have hu' : mGap T C M u < lamHi k * zr := by
    have e : gm ⟨y, u⟩ = mGap T C M u := hgm ⟨y, u⟩
    have hle : gm ⟨y, u⟩ ≤ gm ⟨y, bestOf o gm y⟩ := le_bestPos (o.cyc y) (fun u => gm ⟨y, u⟩) u
    linarith
  have hL : (0 : ℝ) < C.len := by have := C.hlen; exact_mod_cast this
  have hLk : (C.len : ℝ) ≤ k := by have := h.ok.len y; exact_mod_cast this.le
  set S := uFee k * zr / 2 with hSdef
  have h1 : S - C.len * s < lamHi k * zr * C.len := by
    have := lt_of_le_of_lt hu hu'
    rwa [div_lt_iff₀ hL] at this
  have hS0 : 0 ≤ S := by have := uFee_pos hk; positivity
  have h3 : 0 < lamHi k * zr + s := by
    by_contra hneg
    push Not at hneg
    have : (C.len : ℝ) * (lamHi k * zr + s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hneg
    nlinarith
  have h4 : (C.len : ℝ) * (lamHi k * zr + s) ≤ k * (lamHi k * zr + s) :=
    mul_le_mul_of_nonneg_right hLk h3.le
  have hkl : (k : ℝ) * lamHi k = uFee k / 8 := by unfold lamHi; field_simp
  have h5 : S < k * (lamHi k * zr + s) := by nlinarith
  have h6 : 3 * (uFee k * zr) / 8 < k * s := by
    have : (k : ℝ) * (lamHi k * zr + s) = uFee k * zr / 8 + k * s := by
      rw [mul_add, ← mul_assoc, hkl]; ring
    rw [this] at h5
    rw [hSdef] at h5
    linarith
  have e3 : 3 * lamHi k * zr = 3 * (uFee k * zr) / 8 / k := by unfold lamHi; field_simp
  rw [e3, div_lt_iff₀ hk0]
  linarith

/-- **The nominations.** -/
theorem nominate_spec (h : NomCtx j₀ V inp blk res o steps recut) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s)
    {zr : ℝ} (hzr : zr = inp.mval V inp.r_ref res.Z.toSet) {gm : CycIdx o → ℝ}
    (hgm : ∀ p, gm p = mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) (stopM inp steps) p.2) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 230000 * GlobalComplexity.budgetA K (inp.j - 1) + 10 * (o.c₃ : ℝ))
      (nominate inp res o recut (stopM inp steps) zr gm) := by
  classical
  have hinp := h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hc₃ : (0 : ℝ) ≤ o.c₃ := Nat.cast_nonneg _
  unfold nominate
  split_ifs with hall
  · set M := stopM inp steps with hMdef
    set nom := nomOf o (bestOf o gm) with hnomdef
    have hnomE : ∀ y, nom y ∈ (o.cyc y).edgeSet := fun y => nomEdge_mem _ _
    have hnomR : ∀ y, (nom y).1 ∈ refBuyers inp := fun y => nomEdge_buyer_mem _ _
    have hlead : ∀ y, lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
        listGap V inp inp.r_ref (nomL o.r.v2.ext recut M (nom y))
          (nomR o.r.v2.ext recut M (nom y)) := by
      intro y
      rw [← stopT_gap, ← hzr]
      have := hall y
      rw [hgm] at this
      exact this
    refine (trueStage_spec hinp o recut h.frag M nom).bind fun g q₁ ⟨hg, hq₁⟩ => ?_
    have hg' : ∀ y, g y = listGap V inp (nom y).1 (nomL o.r.v2.ext recut M (nom y))
        (nomR o.r.v2.ext recut M (nom y)) := fun y =>
      hg y (cyc_edge_mem _ (hnomE y)) (h.matching _)
    have hdeb : ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
        (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ) ≤ 10 * (o.c₃ : ℝ) := by
      have hd := h.ok.ready.v2.ext_valid.debits_len
      have : (∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
          (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length)) ≤ ∑ _y : Fin o.c₃, 10 :=
        Finset.sum_le_sum fun y _ => by
          have h1 := hd 0 (nom y).1 (nom y).2
          have h2 := hd 0 (nom y).1 (M (nom y).1)
          omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      calc ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
            (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ)
          ≤ ((o.c₃ * 10 : ℕ) : ℝ) := by exact_mod_cast this
        _ = 10 * (o.c₃ : ℝ) := by push_cast; ring
    refine (checkStage_spec h s nom g (fun y => ⟨hnomE y, hnomR y⟩) hlead hg').mono
      fun x q₂ ⟨hx, hq₂⟩ => ⟨hx, ?_⟩
    have hD : (Dcoef + 10002) = 21002 := by unfold Dcoef; norm_num
    rw [hD] at hq₁
    push_cast
    linarith
  · push Not at hall
    obtain ⟨y, hy⟩ := hall
    refine .pure ⟨big_of_short h hshort hgm y (by rw [← hzr]; exact hy), ?_⟩
    simp only [Nat.cast_zero]
    positivity

end NomSpec2

/-! ## Part 6: The whole nomination stage, and the shortfall of the stopped matching

The positions of the cycles are at most the edges of the call, since the cycles are edge-disjoint
(`card_cycIdx_le`). With the reference buyer's readings, the modeled gaps are the gaps of the
stopped table (`nomStageP_spec`). The shortfall bound comes from the child's guarantee at its stop
(`OracleDenseHandOff.last_full_graph`). The child of layout `0` reads every buyer of the reference
component in the reference buyer's measure, so its scores are the stopped table there. Its
matching trails each forward title by at most its tolerance times the held chart plus a refund, at
most `2 v_r(E_0)` (`short_of_last`). -/

section StageSpec

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 refBuyers cycle_buyer_mem)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nomEdge lamHi listGap)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal titleReaders
  val_slotListSet_of_pw subset_slotListSet chainScore)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {res : CalibrationPrefixResult (Fin k)}
  {o : OrientedReady inp} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The positions of edge-disjoint cycles are at most the edges of the call.** -/
lemma card_cycIdx_le (hdisj : Pairwise fun y₁ y₂ : Fin o.c₃ =>
    Disjoint (o.cyc y₁).edgeSet (o.cyc y₂).edgeSet) :
    Fintype.card (CycIdx o) ≤ inp.G.numEdges := by
  classical
  let f : CycIdx o → Fin k × Fin k := fun p => ((o.cyc p.1).buyer p.2, (o.cyc p.1).title p.2)
  have hmemE : ∀ p : CycIdx o, f p ∈ (o.cyc p.1).edgeSet := fun p =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩)
  have hinj : Set.InjOn f (Finset.univ : Finset (CycIdx o)) := by
    rintro ⟨y, u⟩ - ⟨y', u'⟩ - hf
    have hy : y = y' := by
      by_contra hne
      have h1 := hmemE ⟨y, u⟩
      have h2 := hmemE ⟨y', u'⟩
      have : f ⟨y, u⟩ ∈ (o.cyc y').edgeSet := by rw [hf]; exact h2
      exact Finset.disjoint_left.mp (hdisj hne) h1 this
    subst hy
    have hu : u = u' := (o.cyc y).title_injective (Prod.ext_iff.mp hf).2
    subst hu
    rfl
  have h := Finset.card_le_card_of_injOn f (fun p _ => cyc_edge_mem _ (hmemE p)) hinj
  simpa [BipOpenGraph.numEdges] using h

/-- Every cycle has a position, so there are at least as many positions as cycles. -/
lemma c₃_le_card_cycIdx (o : OrientedReady inp) : o.c₃ ≤ Fintype.card (CycIdx o) := by
  have hinj : Function.Injective fun y : Fin o.c₃ => (⟨y, ⟨0, (o.cyc y).hlen⟩⟩ : CycIdx o) := by
    intro y y' h
    exact (Sigma.mk.inj_iff.mp h).1
  simpa using Fintype.card_le_of_injective _ hinj

/-- The reference buyer reads each intact grant of a title with a reader once. -/
lemma refCost_le (hinp : inp.Valid j₀ V)
    {g : Fin k → List CakeSlot} (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) :
    (((∑ l, if (inp.G.readers l).Nonempty then (g l).length else 0) : ℕ) : ℝ) ≤
      (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) := by
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have hle : (∑ l, if (inp.G.readers l).Nonempty then (g l).length else 0) ≤
      ∑ l, (g l).length * (titleReaders inp l).card := by
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hne
    · have : 1 ≤ (titleReaders inp l).card := by
        unfold titleReaders
        exact Finset.card_pos.mpr (hne.image _)
      nlinarith
    · exact Nat.zero_le _
  have : (((∑ l, if (inp.G.readers l).Nonempty then (g l).length else 0) : ℕ) : ℝ) ≤
      ((∑ l, (g l).length * (titleReaders inp l).card : ℕ) : ℝ) := by exact_mod_cast hle
  linarith

/-- **The nomination stage.** Given a bound `s` on the shortfall of the stopped matching on the
cycles, the stage reports as in `PassPost` within `270000 A_{j-1}` queries, when the call has at
most `500 A_{j-1}` edges. -/
theorem nomStageP_spec (h : NomCtx j₀ V inp blk res o steps recut)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 270000 * GlobalComplexity.budgetA K (inp.j - 1))
      (nomStageP inp res o steps recut) := by
  classical
  have hinp := h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  set M := stopM inp steps with hMdef
  set ρ := inp.reader inp.r_ref
  have hcard := card_cycIdx_le h.ok.disj
  have hcard' : (Fintype.card (CycIdx o) : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) :=
    le_trans (by exact_mod_cast hcard) hedges
  have hc₃ : (o.c₃ : ℝ) ≤ Fintype.card (CycIdx o) := by exact_mod_cast c₃_le_card_cycIdx o
  unfold nomStageP
  refine (SpecDep.of_spec (readSum_spec V ρ [res.Z])).bind fun zr q₀ ⟨hzr, hq₀⟩ => ?_
  have hzr' : zr = inp.mval V inp.r_ref res.Z.toSet := by rw [hzr, listVal_single]; rfl
  refine (SpecDep.of_spec (refStage_spec V inp (intactGrants o.r.v2.st 0 (recut 0)))).bind
    fun tbl q₁ ⟨htbl, hq₁⟩ => ?_
  refine (SpecDep.of_spec (debStage_spec V inp o M)).bind fun dv q₂ ⟨hdv, hq₂⟩ => ?_
  have hrv : ∀ l, (inp.G.readers l).Nonempty →
      rvOf tbl ρ recut l = listVal (V ρ) (recut 0 l) := fun l hl =>
    rvOf_eq fun S hS => htbl l hl S (List.mem_append_right _ hS)
  have hgm : ∀ p, gapOf (rvOf tbl ρ recut) (dv p) M (posEdge o p) =
      mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) M p.2 := by
    intro p
    have he : posEdge o p ∈ inp.G.edges :=
      cyc_edge_mem _ (OracleDenseFineCycleStage.nomEdge_mem (o.cyc p.1) p.2)
    have e1 : rvOf tbl ρ recut (posEdge o p).2 = listVal (V ρ) (recut 0 (posEdge o p).2) :=
      hrv _ ⟨_, BipOpenGraph.mem_readers.mpr he⟩
    have e2 : rvOf tbl ρ recut (M (posEdge o p).1) =
        listVal (V ρ) (recut 0 (M (posEdge o p).1)) :=
      hrv _ ⟨_, BipOpenGraph.mem_readers.mpr (h.matching (posEdge o p).1)⟩
    unfold mGap gapOf stopT debT
    rw [hdv p, e1, e2]
    rfl
  refine (nominate_spec (C_w := C_w) h hshort hzr' hgm).mono fun x q₃ ⟨hx, hq₃⟩ => ⟨hx, ?_⟩
  have hq₀' : (q₀ : ℝ) ≤ 1 := by simp only [List.length_singleton] at hq₀; exact_mod_cast hq₀
  have hq₁' : (q₁ : ℝ) ≤ (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) :=
    le_trans (by exact_mod_cast hq₁) (refCost_le hinp h.frag)
  have hq₂' : (q₂ : ℝ) ≤ 10 * (Fintype.card (CycIdx o) : ℝ) := by
    have hd := h.ok.ready.v2.ext_valid.debits_len
    have : (∑ p : CycIdx o, ((o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2).length +
        (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1)).length)) ≤
        ∑ _p : CycIdx o, 10 := Finset.sum_le_sum fun p _ => by
      have h1 := hd 0 (posEdge o p).1 (posEdge o p).2
      have h2 := hd 0 (posEdge o p).1 (M (posEdge o p).1)
      omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc (q₂ : ℝ) ≤ ((Fintype.card (CycIdx o) * 10 : ℕ) : ℝ) := by exact_mod_cast hq₂.trans this
      _ = 10 * (Fintype.card (CycIdx o) : ℝ) := by push_cast; ring
  have hD : (Dcoef + 10002) = 21002 := by unfold Dcoef; norm_num
  rw [hD] at hq₁'
  push_cast
  linarith

/-- **The shortfall of the stopped matching on the cycles.** On a stopped layout `0` whose child
reads the reference component in the reference buyer's measure, the stopped matching trails every
forward title of every cycle by at most twice the reference value of the held chart. -/
theorem short_of_last (hh : RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut)
    (hcread : ∀ b ∈ refBuyers inp, (o.r.v2.st.layout 0).child.reader b = inp.reader inp.r_ref)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) (y : Fin o.c₃)
    (u : Fin (o.cyc y).len) :
    stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤
      2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t)) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set st := o.r.v2.st
  set ρ := inp.reader inp.r_ref
  set b := (o.cyc y).buyer u with hbdef
  set l := (o.cyc y).title u with hldef
  have hb : b ∈ refBuyers inp := cycle_buyer_mem _ u
  have hrd : (st.layout 0).child.reader b = ρ := hcread b hb
  obtain ⟨hcovR, hheld, hMt⟩ := hh.ctx.lastFacts 0 ht
  have hM : stopM inp steps = OracleDenseHandOff.lastMatch t := OracleDenseF5Recut.recMatch_of ht
  have hbl : (b, l) ∈ inp.G.edges := cyc_edge_mem _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
  have hbM : (b, OracleDenseHandOff.lastMatch t b) ∈ inp.G.edges := hMt b
  have hLB := OracleDenseHandOff.last_full_graph hinp hh.dense hh.st_valid hh.ext_valid 0
    (hh.children.record 0) (hh.no_lift 0) (hh.free 0) t ht b l hbl
  -- the child's scores of the reference component are the stopped table
  have hGc : (st.layout 0).child.G = inp.G := (hh.st_valid.child_frame 0).2.2.2
  obtain ⟨hcov, hval, -⟩ := hh.recut_ok 0
  have hpw : ∀ x, (recut 0 x).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    (hcov t ht).grants_pw
  have hcs : ∀ x, (b, x) ∈ inp.G.edges →
      chainScore V (st.layout 0).child.reader (st.layout 0).child.A_mod (steps 0) b x =
        stopT V inp o.r.v2.ext recut b x := by
    intro x hx
    unfold chainScore stopT debT
    rw [hh.ext_valid.child_table 0 b x hx, hrd]
    have := hval b x (by rw [hGc]; exact hx)
    rw [hrd, val_slotListSet_of_pw _ (hpw x)] at this
    rw [← this]
    rfl
  rw [hcs l hbl, hcs _ hbM, hrd] at hLB
  rw [hM]
  -- the refunds and the tolerance
  have hpwE : ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hrf0 := OracleDenseG3Restore.held_refundVal_nonneg hheld (V ρ) l
  have hrf1 := OracleDenseG3Restore.held_refundVal_le hheld hk (V ρ) hpwE
    (OracleDenseHandOff.lastMatch t b)
  have hev0 := OracleDenseG3Restore.held_effVal_nonneg hheld hk (V ρ)
  have hev1 := OracleDenseG3Restore.held_effVal_le hheld hk (V ρ) hpwE
  have htol := OracleDenseF5Recut.lastTol_le hinp hh.dense t
  have hat := OracleDensePayPlan.a_tol_le hk inp.j
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htol1 : OracleDenseHandOff.lastTol K k inp.j t ≤ 1 := by
    have h1 : a_tol TK.A_trial k inp.j ≤ 1 / 1000 := by nlinarith [OracleDenseAuditF5.a_tol_nonneg hk TK.A_trial inp.j]
    have h2 : a_tol TK.A_trial k inp.j / k / 8 ≤ 1 := by
      have : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
        div_le_self (OracleDenseAuditF5.a_tol_nonneg hk _ _) hk1
      have : 0 ≤ a_tol TK.A_trial k inp.j / k := div_nonneg (OracleDenseAuditF5.a_tol_nonneg hk _ _) hk0.le
      linarith
    linarith
  have hmul : OracleDenseHandOff.lastTol K k inp.j t *
      TK.wslotEffVal (V ρ) (OracleDenseHandOff.lastHeld t) ≤
      TK.wslotEffVal (V ρ) (OracleDenseHandOff.lastHeld t) := by
    have := mul_le_mul_of_nonneg_right htol1 hev0
    linarith
  show _ ≤ 2 * (V ρ).val (TK.wslotSet (OracleDenseHandOff.lastHeld t))
  linarith

end StageSpec

/-! ## Part 7: The demands handed to Section F.5

A failed nomination of row `i` hands Section F.5 the extra demand `|v_i(X) - v_i(Y)|` of the
high-window pair. Its witness is the reference buyer, who values `X` and `Y` equally, with the two
special slots that hold them (`hostPair`). These lie among the spare, `W_0` and the calibration
host, which are whole at the depot of layout `1`. The demand fits the anchor by the verdict of the
high window (`failDem_ok`, `failWit_ok`). The high window separates the pair by more than the
calibrated exit allows, so Section F.5 never reaches that exit (`fail_cal_absurd`). Without a
failed nomination there is no demand at all (`zeroDem_ok`, `zeroWit_ok`). -/

section F5Demands

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers root_cal_ref)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (lamHi HighPost highGap_gt)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (DemOK ExtraWitOK ExtraWit CalCtx fineCb noWit
  reach_ref)
open LeanCubic.UpperBound.OracleDenseFineRootTail (sp_mem_placed1 cV_le_c0 unfunded_le_tF
  extra_le_demP)
open LeanCubic.UpperBound.OracleDenseAuditF5 (Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom depot₀ yp yp_pos)
open LeanCubic.UpperBound.OracleDensePrelim (InRetained)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

lemma hostPair_mem (r : FinePrelimReady n K k) (X Y : CakeSlot) :
    ((hostPair r X Y).1 = 0 ∨ (hostPair r X Y).1 = 2 ∨ (hostPair r X Y).1 = 7) ∧
      ((hostPair r X Y).2 = 0 ∨ (hostPair r X Y).2 = 2 ∨ (hostPair r X Y).2 = 7) := by
  classical
  unfold hostPair
  split_ifs <;> decide

/-- **The two special slots of a high-window pair.** If `X` and `Y` lie in two disjoint hosts
among the spare, `W_0` and the calibration host, `hostPair` names two different special slots
that hold them. -/
lemma hostPair_spec (r : FinePrelimReady n K k) {X Y : CakeSlot}
    (h : ∃ c₁ ∈ [spare0 r, W0 r, zHost r], ∃ c₂ ∈ [spare0 r, W0 r, zHost r],
      Disjoint c₁.toSet c₂.toSet ∧ X.toSet ⊆ c₁.toSet ∧ Y.toSet ⊆ c₂.toSet) :
    (hostPair r X Y).1 ≠ (hostPair r X Y).2 ∧
      X.toSet ⊆ (hostOf r (hostPair r X Y).1).toSet ∧
      Y.toSet ⊆ (hostOf r (hostPair r X Y).2).toSet := by
  classical
  have e2 : spare0 r = hostOf r 2 := rfl
  have e0 : W0 r = hostOf r 0 := rfl
  have e7 : zHost r = hostOf r 7 := rfl
  rw [e2, e0, e7] at h
  obtain ⟨c₁, hc₁, c₂, hc₂, hd, hX, hY⟩ := h
  have hcases : (X.toSet ⊆ (hostOf r 2).toSet ∧ Y.toSet ⊆ (hostOf r 0).toSet) ∨
      (X.toSet ⊆ (hostOf r 2).toSet ∧ Y.toSet ⊆ (hostOf r 7).toSet) ∨
      (X.toSet ⊆ (hostOf r 0).toSet ∧ Y.toSet ⊆ (hostOf r 2).toSet) ∨
      (X.toSet ⊆ (hostOf r 0).toSet ∧ Y.toSet ⊆ (hostOf r 7).toSet) ∨
      (X.toSet ⊆ (hostOf r 7).toSet ∧ Y.toSet ⊆ (hostOf r 2).toSet) ∨
      (X.toSet ⊆ (hostOf r 7).toSet ∧ Y.toSet ⊆ (hostOf r 0).toSet) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
    have hempty : ∀ H : CakeSlot, Disjoint H.toSet H.toSet → ∀ Z : CakeSlot, Z.toSet ⊆ H.toSet →
        ∀ H' : CakeSlot, Z.toSet ⊆ H'.toSet := by
      intro H hH Z hZ H'
      have : H.toSet = ∅ := disjoint_self.mp hH
      rw [this] at hZ
      exact hZ.trans (Set.empty_subset _)
    rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl
    · exact Or.inl ⟨hX, hempty _ hd Y hY _⟩
    · exact Or.inl ⟨hX, hY⟩
    · exact Or.inr (Or.inl ⟨hX, hY⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hX, hY⟩))
    · exact Or.inl ⟨hempty _ hd X hX _, hempty _ hd Y hY _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX, hY⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX, hY⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hX, hY⟩))))
    · exact Or.inl ⟨hempty _ hd X hX _, hempty _ hd Y hY _⟩
  unfold hostPair
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨by decide, h1⟩
  · exact ⟨by decide, h2⟩
  · exact ⟨by decide, h3⟩
  · exact ⟨by decide, h4⟩
  · exact ⟨by decide, h5⟩
  · refine ⟨by decide, ?_⟩
    rcases hcases with h' | h' | h' | h' | h' | h'
    · exact absurd h' h1
    · exact absurd h' h2
    · exact absurd h' h3
    · exact absurd h' h4
    · exact absurd h' h5
    · exact h'

/-- No demands fit the anchor. -/
lemma zeroDem_ok (hinp : inp.Valid j₀ V) : DemOK V inp (fun _ => 0) (fun _ => 0) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpos : ∀ i, 0 ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := fun i => by
    have := hinp.mval_pos i
    have := Fm_pos hk
    positivity
  exact ⟨fun _ => le_rfl, fun i => by rw [mul_zero]; exact hpos i, fun _ => le_rfl,
    fun i => by rw [mul_zero]; exact hpos i⟩

/-- No extra demand needs a witness. -/
lemma zeroWit_ok (r : OracleDensePrelimV2.PrelimV2Ready n K k) (w : Fin k → ExtraWit k) :
    ExtraWitOK V inp r (fun _ => 0) (fun _ => 0) w :=
  fun _ h => absurd h (lt_irrefl 0)

/-- **The demand of a failed nomination fits the anchor.** -/
lemma failDem_ok (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {i : Fin k} {X Y : CakeSlot} {vX vY : ℝ} (hvX : vX = inp.mval V i X.toSet)
    (hvY : vY = inp.mval V i Y.toSet)
    (hfit : ∀ a, KtaxF k * |inp.mval V a X.toSet - inp.mval V a Y.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv a) :
    DemOK V inp (fun _ => 0) (failExtra i vX vY) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpos : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := fun a => by
    have := hinp.mval_pos a
    have := Fm_pos hk
    positivity
  refine ⟨fun _ => le_rfl, fun a => by rw [mul_zero]; exact hpos a, fun a => ?_, fun a => ?_⟩
  · unfold failExtra
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  · unfold failExtra
    split_ifs with h
    · subst h
      rw [hvX, hvY]
      have := hfit a
      rw [hr.v2.sv_eq, div_mul_eq_mul_div] at this
      exact this
    · rw [mul_zero]; exact hpos a

/-- **The witness of a failed nomination.** -/
lemma failWit_ok (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hret : InRetained inp inp.r_ref) {i : Fin k} (hi : i ∈ refBuyers inp) {X Y : CakeSlot}
    {vX vY : ℝ} (hvX : vX = inp.mval V i X.toSet) (hvY : vY = inp.mval V i Y.toSet)
    (hhost : ∃ c₁ ∈ [spare0 r, W0 r, zHost r], ∃ c₂ ∈ [spare0 r, W0 r, zHost r],
      Disjoint c₁.toSet c₂.toSet ∧ X.toSet ⊆ c₁.toSet ∧ Y.toSet ⊆ c₂.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet) :
    ExtraWitOK V inp r.v2 (failExtra i vX vY) (fun _ => 0) (failWit inp r X Y) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  intro a ha
  have hai : a = i := by
    by_contra h
    have : failExtra i vX vY a = 0 := ite_eq_right h
    rw [this] at ha
    exact lt_irrefl 0 ha
  subst hai
  obtain ⟨hne, hX, hY⟩ := hostPair_spec r hhost
  obtain ⟨hm1, hm2⟩ := hostPair_mem r X Y
  have hrev : (0 : Fin 2).rev = 1 := rfl
  refine ⟨hne, hX, hY, ?_, ?_, heq, reach_ref hret hi, ?_⟩
  · show atom r.v2.lay.S (.sp (hostPair r X Y).1) ∈ (r.v2.st.layout (0 : Fin 2).rev).placed _
    rw [hrev]; exact sp_mem_placed1 hr hm1
  · show atom r.v2.lay.S (.sp (hostPair r X Y).2) ∈ (r.v2.st.layout (0 : Fin 2).rev).placed _
    rw [hrev]; exact sp_mem_placed1 hr hm2
  · show (if a = a then |vX - vY| else 0) ≤ _
    rw [ite_eq_left rfl, hvX, hvY]
    have hN : (1 : ℝ) ≤ N_prec k ^ 5 := by
      have : (1 : ℝ) ≤ N_prec k := by
        unfold N_prec
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact one_le_pow₀ this
    have := abs_nonneg (inp.mval V a X.toSet - inp.mval V a Y.toSet)
    show _ ≤ N_prec k ^ 5 * |inp.mval V a X.toSet - inp.mval V a Y.toSet|
    nlinarith

/-- **A failed nomination never reaches the calibrated exit.** The high window separates its pair
by at least `λ c_i / (32 P)` with `P N^{-2} ≤ 1`, while at the calibrated exit every demand is below
`t_F c_i`. -/
theorem fail_cal_absurd (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {i : Fin k} (hc : 0 < resC r i) {X Y : CakeSlot} {vX vY : ℝ}
    (hvX : vX = inp.mval V i X.toSet) (hvY : vY = inp.mval V i Y.toSet) {t : ℕ}
    (hP : (6 * ((t + 1 : ℕ) : ℝ) + 4) * yp k 2 ≤ 1)
    (hsep : ∀ P : ℝ, 6 * ((t + 1 : ℕ) : ℝ) + 4 ≤ P →
      lamHi k * resC r i / (32 * P) ≤ |inp.mval V i X.toSet - inp.mval V i Y.toSet|)
    {st : DensePrelimState n K k} {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {res' : OracleDenseF5Probe.RecutProbeRes k} {u : Fin k} {Dd : OracleDenseF5Recut.SmallEData k}
    (hctx : CalCtx C_w j₀ V inp r.v2 st ext steps recut (fun _ => 0) (failExtra i vX vY)
      (fun _ => 0) 0 res' u Dd) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set cb := fineCb inp (fun _ => 0) (failExtra i vX vY) (fun _ => 0) 0
  have h1 := hctx.unfunded i
  have h2 := unfunded_le_tF hk (cV_le_c0 hr.v2 hctx.ctx i) h1
  have h3 : cb.extraD i ≤ OracleDenseF5ProbeBridge.demP st res' cb i := extra_le_demP res' i
  have h4 : cb.extraD i = |vX - vY| := ite_eq_left rfl
  have hP1 : (1 : ℝ) ≤ 6 * ((t + 1 : ℕ) : ℝ) + 4 := by
    have : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h5 := highGap_gt hk hP1 hP hc
  have h6 := hsep _ le_rfl
  rw [← hvX, ← hvY] at h6
  have htF : 0 ≤ OracleDenseFineNeutral.tF k := (yp_pos hk _).le
  have e : resC r i = r.v2.st.c0 i := rfl
  rw [e] at h5 h6 hc
  have h7 : OracleDenseFineNeutral.tF k * r.v2.st.c0 i ≤
      2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 i := by
    have : 0 ≤ OracleDenseFineNeutral.tF k * r.v2.st.c0 i := mul_nonneg htF hc.le
    linarith
  linarith

end F5Demands

/-! ## Part 8: The passed cycle tail, assembled

The tail runs the oriented trial (`6/64` of the level budget), the children of both layouts of
the oriented hand-off (`2/64`), the audit core (`45000 A_{j-1}`, within `1/64`), the nomination
stage (`270000 A_{j-1}`, within `3/64`) and Section F.5 (`16/64`). The probe's hypotheses `RunHyp`
hold on the oriented hand-off itself, since it has no compression error (`orientRunHyp`). So the
tail fits `28/64` of the level budget, and every outcome carries the guarantee of the audit
(`runRootPassOriented_spec`). -/

section Assembly

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 refBuyers root_cal_ref rootLow_disc_post
  comp_of_heavyBuyer inRetained_ref_of_heavyBuyer)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (lamHi HighPost)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (FineF5Runner AuxCtx CalCtx noWit)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx nilOut stHandOff runDenseF1CoreS_spec
  frag2_intactS small_stages_le)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp samePhys_self)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost CorePost runDenseF1Core ChildrenOK)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseAuditG3 (subset_slotListSet)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost pairSteps)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- The oriented hand-off has a debit-free entry in every row: its matched title. -/
lemma orient_free {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) :
    ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ r.v2.ext.debits a i x₀ = [] := by
  obtain ⟨c, hc⟩ := hr.v2.full_core
  exact fun a i => ⟨r.v2.full.M i, hc.matching i, hr.v2.matched_free a i⟩

/-- **The probe's hypotheses on the oriented hand-off.** -/
theorem orientRunHyp (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type} [DecidableEq β] {blk : Fin k → β}
    (hBmax : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk r.v2.st steps) {recut : Fin 2 → Fin k → List CakeSlot}
    (ho : CorePost C_w V inp blk (stHandOff r.v2.st r.v2.ext 0 fun _ => .pure (nilOut inp)) steps
      (.inr recut)) :
    RunHyp C_w j₀ V inp blk r.v2 r.v2.st r.v2.ext steps recut :=
  ⟨hCw, hinp, hdense, hr.v2, samePhys_self hr.v2, hr.v2.st_valid, hr.v2.ext_valid, orient_free hr,
    hch, fun a => (ho a).1, fun a => (ho a).2.1,
    fun a => frag2_intactS hinp hdense hBmax hcontig hr hr.v2.st_valid (samePhys_self hr.v2)
      hr.coarse hch a (ho a).1,
    fun a => (ho a).2.2, hr.coarse, hBmax, hcontig⟩

/-- **What the nomination stage needs**, from the probe's hypotheses on the oriented hand-off. -/
theorem nomCtx_of {β : Type} [DecidableEq β] {blk : Fin k → β} {res : CalibrationPrefixResult (Fin k)}
    {o : OrientedReady inp} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut)
    (hok : OrientedOK j₀ V inp res o) (hpass : res.passed = true)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) {t : ChildStep n K k}
    (ht : (steps 0).getLast? = some t) :
    NomCtx j₀ V inp blk res o steps recut := by
  obtain ⟨-, -, hMt⟩ := hh.ctx.lastFacts 0 ht
  refine ⟨hh.inp_valid, hok, hpass, fun i hi => comp_of_heavyBuyer href hi, hh.frag 0, ?_, ?_⟩
  · rw [stopM, OracleDenseF5Recut.recMatch_of ht]; exact hMt
  · intro l S hS
    have hcov := ((hh.recut_ok 0).1 t ht).cover
    have h1 : S.toSet ⊆ (o.r.v2.st.layout 0).child.W_slot.toSet := by
      rw [← hcov]
      exact (subset_slotListSet hS).trans
        (Set.subset_union_of_subset_left (Set.subset_iUnion (fun b => TK.slotListSet (recut 0 b)) l) _)
    rwa [hok.ready.v2.W_slot 0] at h1

/-- The nomination stage and Section F.5 fit `3/64` and `16/64` of the level budget. -/
lemma nom_budget_le (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V) :
    270000 * GlobalComplexity.budgetA K (inp.j - 1) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  rw [levelWorkBudget_eq_budgetA]
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (60000000000 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; exact hCw
  have hA0 : 0 ≤ A := by linarith
  have h1 : 60000000000 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **Section F.5 after the nominations.** On the oriented hand-off, after a report of the
nomination stage, Section F.5 and its exits return an outcome with the guarantee of the audit
within `16/64` of the level budget. -/
theorem passF5_spec (F5 : FineF5Runner) (PC : PassCalExit) (hCf : F5.C_w_f5 ≤ C_w)
    (hCp : PC.C_w_pc ≤ C_w) {β : Type} [DecidableEq β] (blk : Fin k → β)
    {r : FinePrelimReady n K k} {res : CalibrationPrefixResult (Fin k)}
    {D : OracleDenseFineRootComplete.CycleSites k r.v2.lay.S.numForeground}
    {mk : Fin D.c₂ → ℝ × ℝ × ℝ} {hZ : ℝ} (hP : PassCtx C_w j₀ V inp r res D mk hZ)
    {o : OrientedReady inp} (hok : OrientedOK j₀ V inp res o)
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) (x : PassOut k o.c₃)
    (hx : PassPost C_w V inp res o steps recut
      (2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t))) x) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passF5 F5 PC blk inp res o steps recut x) := by
  have hinp := hh.inp_valid
  have hL0 := levelWorkBudget_nonneg hh.hCw K inp.j
  have hroot := hP.root
  have hnoaux : ∀ (ex : Fin k → ℝ) (lay : Fin k → Fin 2) res' u Dd,
      AuxCtx C_w j₀ V inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0) ex lay 0 res' u Dd →
      SpecDep V (fun out q => (q : ℝ) ≤ (3 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) ((fun _ _ => .pure (nilOut inp) :
          OracleDenseF5Recut.SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)) Dd u) :=
    fun _ _ _ _ _ hA => absurd (hA.absurd_zero fun _ => rfl) id
  cases x with
  | disc out =>
      exact .pure ⟨by simp only [Nat.cast_zero]; linarith, rootLow_disc_post blk hx⟩
  | big =>
      refine F5.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hroot hok.fine hh hok.bErr0 (zeroDem_ok hinp)
        (zeroWit_ok _ _) (fun res' u Dd hA => hnoaux _ _ res' u Dd hA) fun res' u Dd hC => ?_
      exact PC.spec C_w hCp V j₀ inp blk r res D mk hZ o none steps recut res' u Dd hP hok hh
        ⟨t, ht, hx⟩ hC
  | pass nom g =>
      exact F5.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hroot hok.fine hh hok.bErr0 (zeroDem_ok hinp)
        (zeroWit_ok _ _) (fun res' u Dd hA => hnoaux _ _ res' u Dd hA) fun res' u Dd hC =>
          PC.spec C_w hCp V j₀ inp blk r res D mk hZ o (some (nom, g)) steps recut res' u Dd hP hok
            hh hx hC
  | fail i X Y vX vY =>
      obtain ⟨hi, hvX, hvY, tl, hPt, ⟨hhost, heq, hsep, hfit⟩⟩ := hx
      have hret := inRetained_ref_of_heavyBuyer hinp hP.dense hP.href
      have hc := (root_cal_ref hinp hok.ready hok.fine hok.cal hP.passed hok.pos
        (fun a ha => comp_of_heavyBuyer hP.href ha) hi).1
      exact F5.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
        (failExtra i vX vY) (fun _ => 0) (failWit inp o.r X Y) 0 _ _ hroot hok.fine hh hok.bErr0
        (failDem_ok hinp hok.ready hvX hvY hfit)
        (failWit_ok hinp hok.ready hret hi hvX hvY hhost heq)
        (fun res' u Dd hA => hnoaux _ _ res' u Dd hA)
        fun res' u Dd hC => (fail_cal_absurd hinp hok.ready hc hvX hvY hPt hsep hC).elim

/-- **The passed cycle tail with an oriented trial meets its budget** (Sections E.1, E.3, F.4 and
F.5). After passed marks of the low window at the genuine root with fine stock, suppose that the
children meet `MasterPost` at level `j + 1`, and that the runner of Section F.5, the oriented trial
and the calibrated exit of the nominations meet their obligations. Then the tail returns an
outcome with the guarantee of the audit within `28/64` of the level budget. -/
theorem runRootPassOriented_spec (F5 : FineF5Runner) (OT : OrientedTrial) (PC : PassCalExit)
    (hCw : C_w_f5_probe ≤ C_w) (hCf : F5.C_w_f5 ≤ C_w) (hCo : OT.C_w_ot ≤ C_w)
    (hCp : PC.C_w_pc ≤ C_w) (hinp : inp.Valid j₀ V) {β : Type} [DecidableEq β]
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
    {r : FinePrelimReady n K k} {res : CalibrationPrefixResult (Fin k)}
    {D : OracleDenseFineRootComplete.CycleSites k r.v2.lay.S.numForeground}
    {mk : Fin D.c₂ → ℝ × ℝ × ℝ} {hZ : ℝ} (hP : PassCtx C_w j₀ V inp r res D mk hZ)
    (hsite : r.v2.lay.site = D.site (depot₀ inp)) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) :
    SpecDep V (fun out q => (q : ℝ) ≤ (28 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootPassOriented F5 OT PC rec blk inp r res D mk hZ) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hdense := hP.dense
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hnom := nom_budget_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  unfold runRootPassOriented
  refine (OT.spec C_w hCo V j₀ inp blk r res D mk hZ hP hsite hz hcls).bind
    fun x m₀ ⟨hm₀, hx1, hx2⟩ => ?_
  rcases x with out | o
  · refine .pure ⟨?_, hx1 out rfl⟩
    push_cast; linarith
  have hok := hx2 o rfl
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec
    hok.ready.v2.st_valid (fun a => (hok.loopI a).1) (fun a => (hok.loopI a).2)).bind
    fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hok.ready hok.ready.v2.st_valid
    hok.ready.v2.ext_valid (samePhys_self hok.ready.v2) hok.ready.coarse 0
    (fun _ => .pure (nilOut inp)) hch).bind fun c m₂ ⟨hm₂, hc⟩ => ?_
  rcases c with out | recut
  · refine .pure ⟨?_, hc⟩
    push_cast; linarith
  have hh := orientRunHyp hCw0 hinp hdense hBmax hcontig hok.ready hch hc
  obtain ⟨t, ht⟩ := hh.ctx.last 0
  have hN := nomCtx_of hh hok hP.passed hP.href ht
  refine (nomStageP_spec (C_w := C_w) hN hP.edges (short_of_last hh hok.cread ht)).bind
    fun x m₃ ⟨hx, hm₃⟩ => ?_
  refine (passF5_spec F5 PC hCf hCp blk hP hok hh ht x hx).mono fun out m₄ ⟨hm₄, hpost⟩ =>
    ⟨?_, hpost⟩
  push_cast; linarith

end Assembly

/-! ## Part 9: The root nonneutral fine step with the oriented passed tail

`OracleDenseFineRootFinish.runRootFineComplete` leaves the passed tail to a callback
`RootPassTail`, whose specification does not hand the tail the validity of the input. We assemble the
root step with the tail of this module instead (`runRootFineOriented`). The proof is that of
`runRootFineComplete_spec`, with the passed tail of Part 8: the low window fits `1/64` of the
level budget and the tail `28/64`, so the step fits `32/64` (`runRootFineOriented_spec`). -/

section RootStep

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open LeanCubic.UpperBound.OracleDenseFineRootComplete
open LeanCubic.UpperBound.OracleDenseFineRootFinish (FineF5Runner RootOPExit rootWitF5 rootOpF5
  rootWitF5_spec rootOpF5_spec site_of_rule)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseMasterV3 (RuleSiteFact)

variable {n K k : ℕ}

/-- **The cycle tail at the root**, with the passed tail of this module. -/
noncomputable def rootCycOriented (F5 : FineF5Runner) (OT : OrientedTrial) (PC : PassCalExit)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    LowOut D.c₂ k → RWTree n (EnclosedLevelOutcome k)
  | .disc o => .pure o
  | .wit x XS YS => rootWitF5 F5 rec blk inp r (D.wt x) XS YS
  | .pass mk hZ => runRootPassOriented F5 OT PC rec blk inp r res D mk hZ

/-- **The root nonneutral fine step** with the oriented passed tail. -/
noncomputable def runRootFineOriented (F5 : FineF5Runner) (A : RootOPExit) (OT : OrientedTrial)
    (PC : PassCalExit) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  runRootFineNonNeutral inp r res (rootCycOriented F5 OT PC rec blk inp r res)
    (rootOpF5 F5 A rec blk inp r)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The root nonneutral fine step meets its budget** (Sections E.3, E.4, F.4 and F.5), as in
`OracleDenseFineRootFinish.runRootFineComplete_spec`, with the passed tail given by the oriented
trial and the calibrated exit of the nominations. -/
theorem runRootFineOriented_spec (hCw : C_w_f5_probe ≤ C_w) (F5 : FineF5Runner)
    (hCf : F5.C_w_f5 ≤ C_w) (A : RootOPExit) (hCa : A.C_w_op ≤ C_w) (OT : OrientedTrial)
    (hCo : OT.C_w_ot ≤ C_w) (PC : PassCalExit) (hCp : PC.C_w_pc ≤ C_w)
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
      AuditPost C_w V inp blk out) (runRootFineOriented F5 A OT PC rec blk inp r res) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf' : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  unfold runRootFineOriented runRootFineNonNeutral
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
        refine (runRootPassOriented_spec F5 OT PC hCw hCf hCo hCp hinp rec blk hBb hb hcontig hrec
          ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩ hsD hz hcls).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · exact (rootOpF5_spec hCw F5 hCf A hCa hinp hdense hroot hedges href rec blk hBb hb hcontig hrec
      hr hfine hz hcls h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ =>
        ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_good_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩

end RootStep

end LeanCubic.UpperBound.OracleDenseFineRootPass
