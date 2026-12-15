import LeanCubic.UpperBound.OracleDenseSmallEPayExits
import LeanCubic.UpperBound.OracleDenseEqualCompStep
import LeanCubic.UpperBound.OracleDenseMasterV3
import LeanCubic.UpperBound.OracleDenseFineRootTail
import LeanCubic.UpperBound.OracleDenseCompCalExit

/-!
# A dense level after its preliminary stage, in four regimes, with no callbacks

After a ready hand-off in equal stock, in comparable stock, with a row that values the reserve at
`0`, or in fine stock whose calibration failed, we want to finish the dense level with no callback
other than the level-`(j + 1)` recursion of the children, within `(32/64)` of the level budget
(`runEqualCompComplete_spec`). `OracleDenseEqualCompStep` reaches these regimes with the funded
exits as callbacks, and `OracleDenseSmallEPayExits` builds the payments but leaves the auxiliary
and the calibrated exits as callbacks. This module supplies both exits and runs the whole level.

## The route

1. *The matched-debit refinement* (`OracleDenseSmallEPay.zeroMErrStage`, `6 k` queries). Every row
   moves its matched-entry error into the children's tables, so the compression error is the fit
   error alone, as `RunHypX` asks.
2. *The two layouts* on the refined tables (`OracleDenseMasterV2.runChildLoops`, `2/64`).
3. *The audit core* on the refined state (`OracleDenseFineRootTail.runDenseF1CoreS_spec`,
   `45000 A_{j-1}` queries).
4. *The probe and Section F.5* on the recut grants (`runProbeAndF5WithExits`, `16/64`), with the
   exits of the four regimes (`eqcCb`). The auxiliary demand of a row is the calibration demand
   `|σ_i(Z) - c_i|` of a failed calibration, its funded exit is that of Lemma C.3 (`c3AuxExit`),
   and the calibrated exit is the comparable calibrated exit on the retained layout (`calTree`).

In total, the level asks at most `19/64` of the budget.

## What the module proves

1. *The children's classes are linked rows* (Part 1). The children of a ready hand-off are
   entrances of `OracleDensePrelim.childInput`, whose class of row `i` is represented by
   `root inp i`, and `i` reaches `root inp i` by links. We follow the stage's tree to every ready
   leaf (`leaves_runDenseFinePrelimR_link`). With the rule `appESitesC`, the stage gives every
   hypothesis that the level asks of a ready hand-off (`runDenseFinePrelimC_ready_all`).
2. *The refined state below the root* (Part 2). It places the pieces of the ready hand-off, and its
   compression error fits the anchor by the stricter fit of Appendix D (`zOKX_of_post`).
3. *The runner with exits that know the demands* (Part 3, `runProbeAndF5WithExits_specX`).
4. *The comparable calibrated exit on a refined child* (Part 4, `runComparableCalExit_specC`),
   within `(4/64)` of the budget.
5. *The exits* (Part 5). When the attaining row fails the funding test, the agreeing reserve shares
   give `t_F U_a ≤ 4 c_a` in every row (`xctx_U_le`). In equal stock, with a null reserve row, and
   in fine stock whose calibration failed, this contradicts close shares (`eqc_vacuous`). In
   comparable stock, it leaves the held chart below `4 N^{-196} c_a` and every demand below
   `4 N^{-445} c_a`, so the account of `calIn` has shortfall at most `N^{-100} c_a`, and the
   comparable exit pays (`eqc_comparable_spec`). A funded calibration demand comes from a failed
   calibration, and the exit of Lemma C.3 pays it (`eqcCb_valid`).
6. *The level* (Part 6, `runEqualCompComplete_spec`).

## Where this departs from the prompt

* *`PrelimV2Ready.Valid` does not give `child_link`.* Its field `full_core` (`C2Core`) says nothing
  about the children's classes. So we prove the links at the ready leaves of the stage (Part 1),
  and the refinement keeps them, since it changes only the children's tables.
* *The exits need two facts that `XCtx` does not carry.* `ExitCallbacks.Valid` asks for each exit
  on every demand `dem` with `XCtx`. First, `XCtx` does not say that `dem` is at least the probe's
  transfer demand, the compression error and the auxiliary demand (`DemOK`). Comparable stock gives
  no lower bound on the reserve values `b_i`, so without `DemOK` we cannot bound the shortfall of
  `calIn` by the reserve, and `c3AuxExit_spec` lacks its hypothesis `hauxle`. Second, the vacuity
  in equal stock needs a row whose anchor is at most its taxed demand, which `XCtx` does not record
  either. The runner knows both facts where it calls the exits, so we restate its specification
  with them (`ExValidX`, Part 3). The proofs are those of `OracleDenseSmallEPayExits`, with only
  the two calls changed.
* *The comparable exit asks for `RecutCtx` on the ready hand-off's child*, while our children run
  on the refined tables. So we restate its chain for any child entrance, with
  `OracleDenseFineRootTail.frag2_exitC` (Part 4).
* *The auxiliary demand is `auxM r`*, i.e., `r.v2.aux_p i σ_i(W)`, which is `0` unless the
  calibration failed. Its bound `aux_le` is then `FinePrelimReady.Valid.aux_fit_mval`, in every
  kind of stock.
* *The calibrated exit reads the retained layout off the data's shell* (`dstOfD`), since it
  receives only the close-shares data.
* *The comparable exit fits `(4/64)` already for `C_w ≥ C_w_fine_prelim`.* The level asks
  `C_w ≥ C_w_eqc_complete = 10^12`.

## What the module assumes

`runEqualCompComplete_spec` takes the facts of the depth recursion (`ActivePublicNotRetained` below
the root, a sparse graph at the root), the regime, and four facts of the ready hand-off:
`ZeroMErrHyp`, the children's loop invariant, `ChildLink` and `SitesReady`. The preliminary stage
with the rule `appESitesC` gives all four (`runDenseFinePrelimC_ready_all`).
-/

namespace LeanCubic.UpperBound.OracleDenseEqualCompComplete

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The children's classes are linked rows

`OracleDenseSmallEPayExits.RunHypX` asks that every row is linked to the row whose measure the
child gives it (`child_link`). The children of a ready hand-off are the entrances of
`OracleDensePrelim.childInput`, whose class of row `i` is represented by `root inp i`, the least
class representative linked to `i`. So every row reaches its child's representative in the link
graph (`childLink_mkStock`). Nothing in `FinePrelimReady.Valid` records this, so we follow the
stage's tree to every ready leaf, as `OracleDenseMasterV3` does for the rule's sites
(`leaves_runDenseFinePrelimR_link`). -/

section Links

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseMasterV3 (runDenseFinePrelimR)

variable {n K k : ℕ}

/-- **Every row is linked to its child's representative**, in both layouts of a state. -/
def ChildLink (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k) : Prop :=
  ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (OracleDenseF1Transfer.rch st a i)

/-- `ChildLink` at a ready leaf of version 2. -/
def LinkV2 (inp : EnclosedLevelInput n K k) : V2Outcome n K k → Prop
  | .ready r => ChildLink inp r.st
  | .done _ => True

/-- `ChildLink` at a ready leaf of the stage. -/
def LinkF (inp : EnclosedLevelInput n K k) : FinePrelimOutcome n K k → Prop
  | .ready r => ChildLink inp r.v2.st
  | .done _ => True

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- **The children of the stock state are linked.** Their class of row `i` is represented by
`root inp i`, which `i` reaches in the link graph. -/
lemma childLink_mkStock (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (site : Fin S.numForeground → Fin 2 → Fin k) (depT : List (CakeSlot × ℝ)) (vWs : Fin 2 → ℝ)
    (R : Fin 2 → LayRec k) :
    ChildLink inp (mkStockState inp (mkFullV2 inp hk sv S sg base site depT vWs) R) := by
  intro a i
  show (linkGraph inp).Reachable i (rootRep (root inp) (rootCls (root inp) i))
  rw [rootRep_rootCls]
  exact root_reach hinp.rep_cls i

variable (inp)

lemma leaves_afterTestsV2_link (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves (LinkV2 inp) (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure trivial
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ =>
      childLink_mkStock hinp hk sv S sg base site depT vWs _

lemma leaves_layoutStageV2_link (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) :
    Leaves (LinkV2 inp) (layoutStageV2 inp hk sv S fg zc site) := by
  unfold layoutStageV2
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (Leaves.triv _).bind fun _ _ =>
      leaves_afterTestsV2_link inp hinp hk sv S fg zc site _ _ _ _

lemma leaves_stockStageV2_link (rule : SiteRule n K k) (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    (sv : Fin k → ℝ) : Leaves (LinkV2 inp) (stockStageV2 inp rule hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show Leaves (LinkV2 inp) (reserveStageV2 inp rule hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          leaves_layoutStageV2_link inp hinp hk sv S _ _ _

lemma finePost_link {o : V2Outcome n K k} (h : LinkV2 inp o) : LinkF inp (finePost inp o) := by
  classical
  cases o with
  | done out => trivial
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact h

/-- **Every ready leaf of the stage has linked children**, for any site rule. -/
theorem leaves_runDenseFinePrelimR_link (rule : SiteRule n K k) (hinp : inp.Valid j₀ V) :
    Leaves (LinkF inp) (runDenseFinePrelimR inp rule) := by
  classical
  unfold runDenseFinePrelimR
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (leaves_stockStageV2_link inp rule hinp hk sv).map fun o ho => finePost_link inp ho
    · exact (Leaves.triv _).map fun _ _ => trivial
  · exact .pure trivial

variable {inp}

/-- **The ready leaves of the stage with linked children**: `runDenseFinePrelim_ready_extra`
together with `ChildLink` of every ready hand-off. -/
theorem runDenseFinePrelim_ready_extra_link {C_w : ℝ}
    (hCw : C_w_fine_prelim ≤ C_w) (rule : SiteRule n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        OracleDenseMasterV3.FineExtraPost C_w j₀ V inp rule blk out ∧ LinkF inp out)
      (runDenseFinePrelimR inp rule) :=
  (OracleDenseFinePrelim.specDep_and_leaves
    (OracleDenseMasterV3.runDenseFinePrelim_ready_extra rule hCw hinp hdense hcs blk hB hc)
    (leaves_runDenseFinePrelimR_link inp rule hinp)).mono fun _ _ ⟨⟨hq, he⟩, hl⟩ => ⟨hq, he, hl⟩

/-- **The preliminary stage with the sites of Appendix E at range `η`**
(`OracleDenseCompCalExit.runDenseFinePrelimC`, the stage with the rule `appESitesC`) gives every
ready hand-off what `runEqualCompComplete_spec` asks of it: `ReadyExtra`, linked children, and the
sites of comparable stock (`SitesReady`). -/
theorem runDenseFinePrelimC_ready_all {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        OracleDenseMasterV3.FineExtraPost C_w j₀ V inp OracleDenseCompCalExit.appESitesC blk out ∧
        LinkF inp out ∧ ∀ r, out = .ready r → OracleDenseCompCalExit.SitesReady inp r.v2)
      (OracleDenseCompCalExit.runDenseFinePrelimC inp) := by
  have e : OracleDenseCompCalExit.runDenseFinePrelimC inp =
      runDenseFinePrelimR inp OracleDenseCompCalExit.appESitesC := rfl
  have h2 := OracleDenseCompCalExit.runDenseFinePrelimC_spec hCw V inp hinp hdense blk hB hc
  rw [e] at h2 ⊢
  exact (OracleDenseFinePrelim.specDep_and
    (runDenseFinePrelim_ready_extra_link hCw _ hinp hdense hcs blk hB hc) h2).mono
    fun _ _ ⟨⟨hq, he, hl⟩, _, _, hs⟩ => ⟨hq, he, hl, hs⟩

end Links

/-! ## Part 2: The refined state below the root

`OracleDenseSmallEPay.zeroMErrStage` moves every row's matched-entry error into the children's
tables, so the refined state's compression error is the fit error alone. At the root this is `0`
(`OracleDenseFineRootTail.zOK_of_post`). Below the root we want what the bridge needs of the
refined state: the pieces of the ready hand-off with a compression error that fits the anchor
(`SamePhys`), which the stricter fit of Appendix D gives (`fit_bErr_fit`), and the children's
coarseness, links and loop invariant, which the refinement keeps since it changes only the
children's tables (`zOKX_of_post`). -/

section ZStateX

open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrPost)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (Fm Fm_pos ypow ypow_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos rch)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **The fit error fits the anchor**: `K_tax b_c σ_i(W) ≤ F σ_i(W) / (200 k)`, since
`b_c ≤ δ_cap = F N^{-1245} / (400 k)`. -/
lemma fit_bErr_fit (hinp : inp.Valid j₀ V) {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp)
    (i : Fin k) :
    KtaxF k * ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i) ≤
      Fm k * r.full.sv i / (200 * k) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hfit := hr.fit (inp.cls i)
  have hδ : OracleDensePrelimV2.δcapV k = Fm k * ypow k 1245 / (400 * k) := by
    unfold OracleDensePrelimV2.δcapV
    rw [← OracleDensePrelimV2.AF5_Fm_eq, ← OracleDensePrelimV2.ypow_eq_yp]
  rw [hδ] at hfit
  have hw : 0 ≤ r.full.sv i := by rw [hr.sv_eq]; exact (hinp.mval_pos i).le
  have hK : KtaxF k * ypow k 1245 = 1 := by
    unfold KtaxF; exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'
  have hKpos : 0 ≤ KtaxF k := (KtaxF_pos hk).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hF0 := (Fm_pos hk).le
  calc KtaxF k * ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i)
      ≤ KtaxF k * (Fm k * ypow k 1245 / (400 * k) * r.full.sv i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfit hw) hKpos
    _ = (KtaxF k * ypow k 1245) * (Fm k * r.full.sv i / (400 * k)) := by ring
    _ = Fm k * r.full.sv i / (400 * k) := by rw [hK, one_mul]
    _ ≤ Fm k * r.full.sv i / (200 * k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **What the refined state guarantees below the root**: it is valid with a valid audit
extension, a debit-free title in every row, the fit error as its compression error, the pieces of
the ready hand-off, children coarser than the call, and children that differ from the ready
hand-off's only in their tables. -/
structure ZOKX (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) :
    Prop where
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  fit_bErr : ∀ i,
    st.bErr i ≤ r.v2.full.sv i * (OracleDenseStockPrelim.fitC inp r.v2.full.sv (inp.cls i)).b
  same : SamePhys r.v2 st
  co : Coarse inp st
  child_eq : ∀ a, (st.layout a).child =
    { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod }

/-- **The refined state meets `ZOKX`**, at any level. -/
theorem zOKX_of_post {β : Type*} [DecidableEq β] {blk : Fin k → β} (hinp : inp.Valid j₀ V)
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    (h : ZeroMErrPost C_w j₀ V inp r.v2 blk (.inr (st, ext))) : ZOKX j₀ V inp r st ext := by
  obtain ⟨hst, hext, hfree, hbeq, -, hphys, hanc, hc0, -⟩ := h
  have hceq : ∀ a, (st.layout a).child =
      { (r.v2.st.layout a).child with A_mod := (st.layout a).child.A_mod } :=
    fun a => (hphys a).2.2.2
  refine ⟨hst, hext, hfree, fun i => by rw [hbeq i, mul_comm], ?_, ?_, hceq⟩
  · refine ⟨fun a => (hphys a).1, fun a => (hphys a).2.1, fun a => (hphys a).2.2.1,
      fun a => by rw [hceq a], fun a => by rw [hceq a]; exact ⟨rfl, rfl⟩, ⟨hanc, hc0⟩,
      fun i => ?_⟩
    rw [hbeq i]
    exact fit_bErr_fit hinp hr.v2 i
  · intro a x y hxy
    rw [hceq a]
    exact hr.coarse a x y hxy

variable {r : FinePrelimReady n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- The refined children are linked as the ready hand-off's children are. -/
lemma ZOKX.link (h : ZOKX j₀ V inp r st ext) (hl : ChildLink inp r.v2.st) : ChildLink inp st := by
  intro a i
  have e : rch st a i = rch r.v2.st a i := by
    unfold rch
    rw [h.child_eq a]
  rw [e]
  exact hl a i

/-- The refined children keep the loop invariant of the ready hand-off's children. -/
lemma ZOKX.loopI (h : ZOKX j₀ V inp r st ext)
    (hcls : ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child) (a : Fin 2) :
    OracleDenseMaster.LoopI K (st.layout a).child := by
  rw [h.child_eq a]
  exact hcls a

end ZStateX

/-! ## Part 3: The runner with exits that know the demands

`OracleDenseSmallEPayExits.ExitCallbacks.Valid` asks for the auxiliary and the calibrated exits on
every close-shares context `XCtx` and every demand `dem`. Two facts that the runner always has are
not part of that context. First, the runner's demand is the largest of the probe's transfer
demand, the compression error and the auxiliary demand (`DemOK`). Without it, the calibrated exit
cannot bound the shortfall of its account by the reserve, and the exit of Lemma C.3 cannot bound
the calibration differences by the demand. Second, the attaining row values the anchor at most at
its taxed demand, and its funding test failed. Without it, we cannot rule out close shares in
equal stock or with a null reserve row.

So we restate the validity of the exits with these facts (`ExValidX`), and the runner's
specification with them (`runProbeAndF5WithExits_specX`). The proofs are those of
`OracleDenseSmallEPayExits`, which already know both facts where they call the exits; only the two
calls change. -/

section RunnerX

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseSmallEPayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open LeanCubic.UpperBound.OracleDenseProp334 (tailEntry)

variable {n K k : ℕ}

/-- **The demands of an exit's call dominate its parts**: the probe's transfer demand, the
compression error and the auxiliary demand. -/
def DemOK (st : DensePrelimState n K k) (res : RecutProbeRes k) (cb : ExitCallbacks n K k)
    (dem : Fin k → ℝ) : Prop :=
  ∀ a, res.D_tr a ≤ dem a ∧ st.bErr a ≤ dem a ∧ cb.aux_p a ≤ dem a

/-- **The validity of the exits, knowing the demands.** As `ExitCallbacks.Valid`, but both exits
may use `DemOK`, and the calibrated exit also knows a row `u` that values the anchor at most at
its taxed demand and whose funding test failed. -/
structure ExValidX (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ExitCallbacks n K k) : Prop where
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_wit : ∀ i, 0 < cb.extraD i → ∃ w, cb.extraWit i = some w ∧ w.OK V inp r i (cb.extraD i)
  aux_spec : ∀ res dem u (D : SmallEData k), XCtx C_w j₀ V inp r st ext steps recut res dem D →
    DemOK st res cb dem →
    0 < dem u → D.RV u = KtaxF k * dem u → D.cV u ≤ tFund k * D.RV u → cb.aux_p u = dem u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runAux D u)
  cal_spec : ∀ res dem (D : SmallEData k), XCtx C_w j₀ V inp r st ext steps recut res dem D →
    DemOK st res cb dem →
    (∃ u, D.RV u ≤ KtaxF k * dem u ∧ ¬ (0 < dem u ∧ D.cV u ≤ tFund k * D.RV u)) →
    (∀ a, KtaxF k * dem a ≤ 4 / tFund k * D.cV a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runCal D)

/-- A prefix that ends where its slot starts is worth nothing. -/
lemma val_prefixAt_left (v : CakeValuation) (S : CakeSlot) :
    v.val (S.prefixAt S.leftEnd).toSet = 0 := by
  have hc : S.clamp S.leftEnd = S.leftEnd := S.clamp_eq_of_mem le_rfl S.hLe
  simp only [CakeSlot.prefixAt, CakeSlot.toSet, hc, Set.Ioc_self]
  exact CakeValuation.val_empty _

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The close-shares stage, with exits that know the demands** (`smallEStageX_spec` with
`ExValidX`). Within `k` readings of the anchor and `(4/64)` of the level budget, every outcome has
`AuditPost`. Both exits are called with `DemOK`, and the calibrated exit also with the attaining
row, whose anchor is at most its taxed demand and whose funding test failed. -/
theorem smallEStageX_specX (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut)
    {Dt : Fin k → ℝ} (hDt : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)))
    (hF : F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)))
    {marks : Fin k → ℝ}
    (hmd : ∀ a, MarkOK V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      a (marks a))
    {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot}
    {R : CakeSlot}
    (hosem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hext : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      (.sharesClose acct held C R))
    (hreb : RebLeaf V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p))
      (.sharesClose acct held C R))
    (hRtop : R = (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)).anchor
      (marks (topOf hk (demOf st Dt cb.aux_p) marks)))
    {wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))}
    (hwiS : ∀ w xv yv, wi = some (w, xv, yv) → WiSome V inp r (demOf st Dt cb.aux_p) dst R w xv yv)
    (hwiN : wi = none → 0 < demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) ≠
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      st.bErr (topOf hk (demOf st Dt cb.aux_p) marks) =
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks)) :
    SpecDep V (fun out q => ∃ m₄ m₅ : ℕ, q = m₄ + m₅ ∧ m₄ ≤ k ∧
        (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out)
      (smallEStageX inp r cb (demOf st Dt cb.aux_p) (topOf hk (demOf st Dt cb.aux_p) marks) wi
        (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt cb.aux_p)) c0 acct held C R) := by
  have hh0 := hh.run
  have hc := hh0.ctx
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hdense := hh0.dense
  have hCw0 : 0 ≤ C_w := hh0.hCw
  set dem := demOf st Dt cb.aux_p with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set u := topOf hk dem marks with hu_def
  have htop : anchorTop d marks = u := rfl
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  unfold smallEStageX
  refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
  have hext' := hext
  have hreb' := hreb
  obtain ⟨-, -, -, -, hheld, hC, -, hRdem⟩ := hext
  obtain ⟨G', xR, hrb, hacct, hRR⟩ := hreb
  have hpart := hrb.part
  have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
    intro i
    rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
    rfl
  have hpos := hosem.2.2.1
  have hshare := hosem.2.2.2
  obtain ⟨-, hupos, hnone⟩ := anchor_facts hF hmd
  rw [htop] at hupos hnone
  have hk' : 1 ≤ k := hk
  have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
      eStarX k * acct.effVal V inp i),
      XCtx C_w j₀ V inp r st ext steps recut res dem ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ :=
    fun hsmall =>
      { ctx := hc
        probe := hres
        hyp := hF
        dem_eq := rfl
        data := ⟨hk, dst, hP, sR, sS, c0, rfl⟩
        sem := hosem
        extra := hext'
        reb := hreb'
        cV_eq := fun a => by
          show c0 a = inp.mval V a (optSet C)
          rw [hc0 a, hC]; rfl
        RV_eq := hfR
        smallE := hsmall }
  have hpost0 : ∀ (out : EnclosedLevelOutcome k) (m₅ : ℕ), (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      AuditPost C_w V inp blk out →
      ∃ m₄' m₅' : ℕ, m₄ + m₅ = m₄' + m₅' ∧ m₄' ≤ k ∧
        (m₅' : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out :=
    fun out m₅ h5 hp => ⟨m₄, m₅, rfl, hm₄, h5, hp⟩
  have hU' : ∀ i, d.sRec i = TK.wslotEffVal (V (inp.reader i)) d.E := hF.sRec
  by_cases hsig : ∃ i, eStarX k * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i
  · -- a significant held chart contradicts the probe
    rw [ite_eq_left hsig]
    exfalso
    obtain ⟨i, hi⟩ := hsig
    refine sharesClose_sig_false_probe hc hres hDt hk dst hP (le_refl (ypow k 996))
      (ypow_le_one hk 996) hosem hext' ⟨i, ?_⟩
    show ypow k 996 * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
    rw [hU i, ← hF.sRec i]
    exact hi
  rw [ite_eq_right hsig]
  push Not at hsig
  have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤ eStarX k * acct.effVal V inp i := by
    intro i; rw [hU i, ← hF.sRec i]; exact hsig i
  have hgt := gGap_le_tFund hk
  have he8 : eStarX k ≤ 1 / 8 := (eStarX_le hk).trans (by norm_num)
  have ht8 : tFund k ≤ 1 / 8 := (tFund_le hk).trans (by norm_num)
  have htF := tFund_pos hk
  have hs0 : ∀ a, 0 ≤ d.sRec a := fun a => by rw [hU' a]; exact hF.held.effVal_nonneg hk _
  have hcv0 : ∀ a, 0 ≤ c0 a := fun a => by rw [hc0 a]; exact mval_nonneg a _
  have hR0 : ∀ a, 0 ≤ fR (inp.reader a) := fun a => by rw [hfR a]; exact mval_nonneg a _
  have hUa : ∀ a, 0 < d.sRec a + c0 a + fR (inp.reader a) := fun a => by rw [← hU a]; exact hpos a
  have hsh : ∀ a b, |fR (inp.reader a) / (d.sRec a + c0 a + fR (inp.reader a)) -
        fR (inp.reader b) / (d.sRec b + c0 b + fR (inp.reader b))| < gGap k ∧
      |c0 a / (d.sRec a + c0 a + fR (inp.reader a)) -
        c0 b / (d.sRec b + c0 b + fR (inp.reader b))| < gGap k := by
    intro a b
    have h2 := (hshare a b).2.1
    have h3 := (hshare a b).2.2
    rw [← hfR a, ← hfR b, hU a, hU b] at h3
    rw [hU a, hU b] at h2
    have hca : inp.mval V a (optSet C) = c0 a := by rw [hc0, hC]; rfl
    have hcb : inp.mval V b (optSet C) = c0 b := by rw [hc0, hC]; rfl
    rw [hca, hcb] at h2
    exact ⟨h3, h2⟩
  have hsle : ∀ a, d.sRec a ≤ eStarX k * (d.sRec a + c0 a + fR (inp.reader a)) := hsig
  have hdemok : DemOK st res cb dem := fun a =>
    ⟨(hDt a).trans (le_demOf_D a), le_demOf_b a, le_demOf_aux a⟩
  have htopR : fR (inp.reader u) ≤ KtaxF k * dem u := by
    by_cases hdu : 0 < dem u
    · rw [hfR u, hRtop]; exact ((hupos ⟨u, hdu⟩).2).le
    · have hno : ¬ ∃ a, 0 < dem a := fun hex => hdu (hupos hex).1
      have hd0 : 0 ≤ dem u := (hcb.aux_nonneg u).trans (le_demOf_aux u)
      rw [hfR u, hRtop, hnone hno]
      show (V (inp.reader u)).val (d.anchorHost.prefixAt d.anchorHost.leftEnd).toSet ≤ _
      rw [val_prefixAt_left]
      exact mul_nonneg (KtaxF_pos hk).le hd0
  by_cases hunf : ¬ (0 < dem u ∧ c0 u ≤ tFund k * fR (inp.reader u))
  · rw [ite_eq_left hunf]
    refine (hcb.cal_spec res dem _ (hctx hsmall) hdemok ⟨u, htopR, hunf⟩ fun a => ?_).mono
      fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
    show KtaxF k * dem a ≤ 4 / tFund k * c0 a
    have hRa : KtaxF k * dem a ≤ fR (inp.reader a) := by
      rw [hfR a]; exact hRdem a
    by_cases hdu : 0 < dem u
    · have hunf' : tFund k * fR (inp.reader u) < c0 u := by
        by_contra hc'
        exact hunf ⟨hdu, by push Not at hc'; linarith⟩
      have h := unfunded_row he8 htF ht8 hgt (hUa a) (hUa u) rfl (hR0 u) (hsle u)
        (hsh a u).1 (hsh a u).2 hunf'
      rw [div_mul_eq_mul_div, le_div_iff₀ htF]
      nlinarith
    · -- no positive demand
      have hno : ¬ ∃ a, 0 < dem a := fun hex => hdu (hupos hex).1
      push Not at hno
      have h0 : dem a = 0 := le_antisymm (hno a) (by
        show 0 ≤ demOf st Dt cb.aux_p a
        exact (hcb.aux_nonneg a).trans (le_demOf_aux a))
      rw [h0, mul_zero]
      have := hcv0 a
      positivity
  · -- a funded signal pays
    rw [ite_eq_right hunf]
    push Not at hunf
    obtain ⟨hdu, hfund⟩ := hunf
    have hk0 : 0 < k := hk
    rw [dite_eq_left hk0]
    have hex : ∃ a, 0 < dem a := ⟨u, hdu⟩
    have hRu : fR (inp.reader u) = KtaxF k * dem u := by
      rw [hfR u, hRtop]; exact (hupos hex).2
    have hrow := fun a => funded_row he8 htF.le ht8 hgt (hUa a) (hUa u) rfl (hs0 a) (hs0 u)
      (hcv0 u) (hsle a) (hsle u) (hsh a u).1 (hsh a u).2 hfund
    have hRpos : ∀ a, 0 < inp.mval V a (d.anchor xR).toSet := fun a => by
      rw [← hRR, ← hfR a]; have := (hrow a).1; have := hUa a; linarith
    have hcR : ∀ a, inp.mval V a (optSet (layReserve r.st dst)) ≤
        8 * tFund k * inp.mval V a (d.anchor xR).toSet := fun a => by
      rw [← hc0 a, ← hRR, ← hfR a]; exact (hrow a).2.1
    -- the account on the anchor is valid
    have hpwE : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
      have := hF.cover.rest_pw
      unfold F5Data.retRest at this
      exact (pwDisj_append_iff.mp this).1
    have hacctA : (anchAcct inp.G d G' xR).Valid V inp := by
      refine anchAcct_valid hF hinp hdense hrb (fun a => by rw [← hRR]; exact hRdem a) fun a => ?_
      have hα := atol_ge hinp
      have hα1 : a_tol TK.A_trial k inp.j / k ≤ 1 := by
        have h1 := OracleDensePayPlan.a_tol_le hk inp.j
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h2 := a_tol_nonneg hk TK.A_trial inp.j
        rw [div_le_one (by linarith)]; nlinarith
      have hEf : ypow k 84 * ePh V inp d a ≤ TK.wslotEffVal (V (inp.reader a)) d.E := by
        have := (TK.wslotEffVal_bounds (V (inp.reader a)) hpwE (r_star := ypow k 84)
          (fun e he => by rw [← floor_eq]; exact hF.held.residual_floor e he)
          (fun e he => OracleDenseProp334.residual_le_one (hF.held.refund_nonneg e he))).1
        exact this
      have hsr : TK.wslotEffVal (V (inp.reader a)) d.E ≤ 4 * eStarX k * inp.mval V a (d.anchor xR).toSet := by
        rw [← hU' a, ← hRR, ← hfR a]; exact (hrow a).2.2
      have hcr : inp.mval V a (optSet d.C) ≤ 8 * tFund k * inp.mval V a (d.anchor xR).toSet := hcR a
      have := anchRoom_of hk hα hα1 (hF.held.effVal_nonneg hk _) (mval_nonneg a _)
        (mval_nonneg a _) hsr hcr hEf
      have e : a_tol TK.A_trial k inp.j / k / 2 = a_tol TK.A_trial k inp.j / k / 2 := rfl
      linarith
    have hDacct : anchAcctOf ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ =
        anchAcct inp.G d G' xR := by
      rw [hacct, hRR]; rfl
    have hDgr : anchGrantsOf ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ =
        anchGrants d G' xR := by
      rw [hacct]; rfl
    rcases hw : wi with _ | ⟨w, xv, yv⟩
    · -- no witness: the auxiliary exit or the private-price payment
      dsimp only
      split_ifs with haux
      · refine (hcb.aux_spec res dem u _ (hctx hsmall) hdemok hdu hRu (by
          show c0 u ≤ tFund k * fR (inp.reader u); exact hfund) haux).mono
          fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
      · have hbE := hwiN hw hdu haux
        rw [hDacct, hRR]
        have hfl : (k : ℝ) * ypow k 2000 ≤ r.full.sv (inp.clsRep (inp.cls u)) /
            inp.mval V (inp.clsRep (inp.cls u)) (d.anchor xR).toSet *
            (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b := by
          have hsv : r.full.sv (inp.clsRep (inp.cls u)) = r.full.sv u := by
            rw [hr.sv_eq, hr.sv_eq]; exact (OracleDensePayPlan.mval_cls hinp rfl _).symm
          have hRc : inp.mval V (inp.clsRep (inp.cls u)) (d.anchor xR).toSet =
              inp.mval V u (d.anchor xR).toSet := (OracleDensePayPlan.mval_cls hinp rfl _).symm
          rw [hsv, hRc]
          have hRu' : inp.mval V u (d.anchor xR).toSet = KtaxF k * st.bErr u := by
            rw [← hRR, ← hfR u, hRu, hbE]
          have hb := hh.fit_bErr u
          have hpb : 0 < st.bErr u := by rw [hbE]; exact hdu
          have hK := KtaxF_pos hk
          rw [hRu', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h1 := floor_le_tax hk
          have h2 : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
          calc (k : ℝ) * ypow k 2000 * (KtaxF k * st.bErr u)
              ≤ ypow k 1245 * (KtaxF k * st.bErr u) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = st.bErr u := by rw [← mul_assoc, mul_comm (ypow k 1245), h2, one_mul]
            _ ≤ _ := by linarith
        exact (fitExit_spec hCw hh0 hpart hacctA hRpos (inp.cls u) hfl).mono
          fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
    · -- a signed witness: the exchange
      have hW := hwiS w xv yv hw
      obtain ⟨hdst, h₁, h₂, hi, hX, hY, heq, hxv, hyv, s, hsr, hsig₁, hcov⟩ := hW
      subst hdst
      dsimp only
      rw [hDacct, hDgr, hRR]
      rw [hRR] at hsig₁
      refine (exchExit_spec hCw hh0 hh.route hF hpart hacctA hRpos hcR hi h₁ h₂ hX hY heq hsig₁ hsr
        (fun a ha => ?_) (fun a => ?_)).mono fun out m₅ ⟨h5, hp⟩ => hpost0 out m₅ h5 hp
      · have h1 := hcov a ha
        have h2 := hRdem a
        rw [hRR] at h2
        have hK := KtaxF_pos hk
        exact (mul_le_mul_of_nonneg_left h1 hK.le).trans h2
      · show (yv a - xv a) / fR (inp.reader a) = _
        rw [hxv, hyv, hfR a, hRR]


/-- **Section F.5 on the marks** (`afterMarksX_spec` with `ExValidX`), within `(10/64)` of the
level budget together with the `k` cuts of a marking. -/
theorem afterMarksX_specX (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut)
    {Dt : Fin k → ℝ} (hDt : ∀ i, res.D_tr i ≤ Dt i) (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demOf st Dt cb.aux_p) a (marks a))
    (dst : Fin 2) {wi : Option (ExWit k × (Fin k → ℝ) × (Fin k → ℝ))}
    (hwiS : ∀ w xv yv, wi = some (w, xv, yv) → WiSome V inp r (demOf st Dt cb.aux_p) dst
      (r.st.anchorHost.prefixAt (marks (topOf hk (demOf st Dt cb.aux_p) marks))) w xv yv)
    (hwiN : wi = none → 0 < demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) ≠
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks) →
      st.bErr (topOf hk (demOf st Dt cb.aux_p) marks) =
        demOf st Dt cb.aux_p (topOf hk (demOf st Dt cb.aux_p) marks)) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksX inp r steps recut cb (demOf st Dt cb.aux_p) hk marks dst wi) := by
  have hh0 := hh.run
  have hc := hh0.ctx
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hdense := hh0.dense
  have hCw0 : 0 ≤ C_w := hh0.hCw
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  set dem := demOf st Dt cb.aux_p with hdem_def
  set u := topOf hk dem marks with hu_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
  unfold afterMarksX
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hElen := hh0.children.Elen
  have hH₁ := hc.recHeld_len hElen dst
  have hH₂ := hc.recHeld_len hElen dst.rev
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
  set d := dataP inp r hk dst steps recut hP oR oS dem with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc ((ProbeShort.of_probe hk hres).mono hDt) hDt0
    hDtfit hcb.aux_le hk dst hP hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = u := rfl
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (f5Rest_spec C_w hCw0 hF hinp hdense hmd)
    (f5Rest_reb hF hinp hmd))).bind fun o m₃ ⟨⟨⟨⟨hosem, hoext⟩, hleaf⟩, hreb⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  -- the cost
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := OracleDenseF5Recut.f5Recut_cost_le hCw' hinp hdense (m₃ := k + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((k + m₃) + (m₄ + m₅))) := by omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hh0.fragOK dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (hlenC dst) (hlenC dst.rev)
          acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hres hDt hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      have hRtop : R = d.anchor (marks u) := hleaf acct held C R rfl
      refine (smallEStageX_specX hCw hh hcb hres hDt hk hsR hc0 hF hmd hosem hoext hreb hRtop
        (fun w xv yv hw => ?_) hwiN).mono fun out q ⟨m₄, m₅, hq, h4, h5, hp⟩ =>
          ⟨by rw [hq]; exact hcost m₄ m₅ h4 h5, hp⟩
      rw [hRtop]
      exact hwiS w xv yv hw


/-- `witOf_some` with `ExValidX`. -/
lemma witOf_someX (hh : RunHypX C_w j₀ V inp blk r st ext steps recut) {cb : ExitCallbacks n K k}
    (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k} {w : ExWit k}
    (hw : OracleDenseSmallEPayExits.witOf st res cb (demX st res cb) u = some w) :
    0 < demX st res cb u ∧ DtOf res cb.extraD u = demX st res cb u ∧
      w.OK V inp r u (demX st res cb u) := by
  unfold OracleDenseSmallEPayExits.witOf at hw
  by_cases hc : 0 < demX st res cb u ∧ cb.aux_p u ≠ demX st res cb u ∧
      st.bErr u ≠ demX st res cb u
  · rw [ite_eq_left hc] at hw
    obtain ⟨hpos, haux, hb⟩ := hc
    have hDt : DtOf res cb.extraD u = demX st res cb u := by
      rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with h | h | h
      · exact absurd h.symm haux
      · exact absurd h.symm hb
      · exact h.symm
    refine ⟨hpos, hDt, ?_⟩
    by_cases hx : cb.extraD u = demX st res cb u
    · rw [ite_eq_left hx] at hw
      obtain ⟨w', hw', hok⟩ := hcb.extra_wit u (by rw [hx]; exact hpos)
      rw [hw] at hw'
      cases hw'
      rw [hx] at hok
      exact hok
    · rw [ite_eq_right hx] at hw
      have hD : res.D_tr u = demX st res cb u := by
        unfold DtOf at hDt
        rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
        · rw [h] at hDt; exact hDt
        · rw [h] at hDt; exact absurd hDt hx
      obtain ⟨w₀, hw₀, hok⟩ := probeWit_ok hh hres (i := u) (by rw [hD]; exact hpos)
      rw [hw₀] at hw
      cases hw
      rw [hD] at hok
      exact hok
  · rw [ite_eq_right hc] at hw
    cases hw

/-- `witOf_none` with `ExValidX`. -/
lemma witOf_noneX (hh : RunHypX C_w j₀ V inp blk r st ext steps recut) {cb : ExitCallbacks n K k}
    (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k}
    (hw : OracleDenseSmallEPayExits.witOf st res cb (demX st res cb) u = none) (hpos : 0 < demX st res cb u)
    (haux : cb.aux_p u ≠ demX st res cb u) : st.bErr u = demX st res cb u := by
  by_contra hb
  unfold OracleDenseSmallEPayExits.witOf at hw
  rw [ite_eq_left ⟨hpos, haux, hb⟩] at hw
  have hDt : DtOf res cb.extraD u = demX st res cb u := by
    rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with h | h | h
    · exact absurd h.symm haux
    · exact absurd h.symm hb
    · exact h.symm
  by_cases hx : cb.extraD u = demX st res cb u
  · rw [ite_eq_left hx] at hw
    obtain ⟨w', hw', -⟩ := hcb.extra_wit u (by rw [hx]; exact hpos)
    rw [hw] at hw'
    cases hw'
  · rw [ite_eq_right hx] at hw
    have hD : res.D_tr u = demX st res cb u := by
      unfold DtOf at hDt
      rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
      · rw [h] at hDt; exact hDt
      · rw [h] at hDt; exact absurd hDt hx
    obtain ⟨w₀, hw₀, -⟩ := probeWit_ok hh hres (i := u) (by rw [hD]; exact hpos)
    rw [hw₀] at hw
    cases hw


/-- `demOf_host` with `ExValidX`. -/
lemma demOf_hostX (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb)
    {Dt : Fin k → ℝ} (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (a : Fin k) : KtaxF k * demOf st Dt cb.aux_p a ≤ inp.mval V a r.st.anchorHost.toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos := KtaxF_pos hk
  have hfit : KtaxF k * demOf st Dt cb.aux_p a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    show KtaxF k * max (max (Dt a) (st.bErr a)) (cb.aux_p a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (max_le (hDtfit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
  have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
      99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact hfit.trans (this.trans hA)


/-- **Section F.5 after the probe** (`afterProbeX_spec` with `ExValidX`), within `(11/64)` of the
level budget. -/
theorem afterProbeX_specX (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbeX inp r st steps recut cb res) := by
  have hh0 := hh.run
  have hinp := hh0.inp_valid
  have hr := hh0.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos := KtaxF_pos hk
  have h3k := three_k_le hCw hinp
  set dem := demX st res cb with hdem_def
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  unfold afterProbeX
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0
    (demOf_hostX hinp hr hh0 hcb hDtfit))).bind fun marks m₀ ⟨hm, hm₀⟩ => ?_
  set u₀ := topOf hk dem marks with hu₀
  rcases hw : OracleDenseSmallEPayExits.witOf st res cb dem u₀ with _ | w
  · -- no witness
    dsimp only
    refine (afterMarksX_specX hCw hh hcb hres (Dt := DtOf res cb.extraD)
      (fun i => le_max_left _ _) hDt0 hDtfit hk hm cb.defaultDst (fun w xv yv h => by cases h)
      (fun _ hpos haux => witOf_noneX hh hcb hres hw hpos haux)).mono fun out q ⟨hq, hp⟩ =>
        ⟨?_, hp⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
    linarith
  · -- a signed witness
    obtain ⟨hpos0, hDtu, hok⟩ := witOf_someX hh hcb hres hw
    dsimp only
    refine (SpecDep.of_spec (OracleDenseProp334.readBank_spec V inp (pwDisj_singleton w.X))).bind
      fun xv m₁ ⟨hxv, hm₁⟩ => ?_
    refine (SpecDep.of_spec (OracleDenseProp334.readBank_spec V inp (pwDisj_singleton w.Y))).bind
      fun yv m₂ ⟨hyv, hm₂⟩ => ?_
    have hxv' : ∀ a, xv a = inp.mval V a w.X.toSet := fun a => by
      rw [hxv a, TK.slotListSet_singleton]
    have hyv' : ∀ a, yv a = inp.mval V a w.Y.toSet := fun a => by
      rw [hyv a, TK.slotListSet_singleton]
    have hm₁' : m₁ ≤ k := by simpa using hm₁
    have hm₂' : m₂ ≤ k := by simpa using hm₂
    split_ifs with hbad
    · -- an excessive difference of the arms
      refine .pure ⟨?_, excDisc_post hinp hr hok.hX hok.hY hok.heq hxv' hyv' hbad.choose_spec.2⟩
      have : ((m₀ + (m₁ + (m₂ + 0)) : ℕ) : ℝ) ≤ 3 * k := by
        have : m₀ + (m₁ + (m₂ + 0)) ≤ 3 * k := by omega
        exact_mod_cast this
      have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
      linarith
    · push Not at hbad
      set Dt' := DtExt inp res cb w xv yv with hDt'
      set dem' := demOf st Dt' cb.aux_p with hdem'
      have hdem'eq : ∀ a, dem' a = max (dem a) (zExt inp w xv yv a) :=
        fun a => demExt_eq st res cb w xv yv a
      have hle : ∀ a, dem a ≤ dem' a := fun a => by rw [hdem'eq]; exact le_max_left _ _
      have hz : ∀ a, InCls inp w a → zExt inp w xv yv a = |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| :=
        fun a ha => by unfold zExt; rw [ite_eq_left ha, hxv', hyv']
      have hz0 : ∀ a, 0 ≤ zExt inp w xv yv a := fun a => by
        unfold zExt; split_ifs
        · exact abs_nonneg _
        · exact le_rfl
      have hzfit : ∀ a, KtaxF k * zExt inp w xv yv a ≤
          Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
        intro a
        unfold zExt
        split_ifs with ha
        · have := hbad a ha
          rw [hr.sv_eq] at this
          exact this
        · rw [mul_zero]
          have := hinp.mval_pos a
          have := Fm_pos hk
          positivity
      have hDt'0 : ∀ a, 0 ≤ Dt' a := fun a => (hDt0 a).trans (le_max_left _ _)
      have hDt'fit : ∀ a, KtaxF k * Dt' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
        intro a
        show KtaxF k * max (DtOf res cb.extraD a) (zExt inp w xv yv a) ≤ _
        rw [mul_max_of_nonneg _ _ hKpos.le]
        exact max_le (hDtfit a) (hzfit a)
      refine (SpecDep.of_spec (extendMarks_spec V inp r.st.anchorHost hKpos.le hle hdem0
        (demOf_hostX hinp hr hh0 hcb hDt'fit) hm)).bind fun marks' m₃ ⟨⟨hm', hkeep⟩, hm₃⟩ => ?_
      refine (afterMarksX_specX hCw hh hcb hres (Dt := Dt')
        (fun i => (le_max_left _ _).trans (le_max_left _ _)) hDt'0 hDt'fit hk hm' w.dst
        (fun w' xv' yv' hw' => ?_) (fun h => by cases h)).mono fun out q ⟨hq, hp⟩ => ⟨?_, hp⟩
      · -- the witness facts, with the signal row
        simp only [Option.some.injEq, Prod.mk.injEq] at hw'
        obtain ⟨h1, h2, h3⟩ := hw'
        rw [← h1, ← h2, ← h3]
        refine ⟨rfl, hok.h₁, hok.h₂, hok.hi, hok.hX, hok.hY, hok.heq, hxv', hyv', ?_⟩
        set u₁ := topOf hk dem' marks' with hu₁
        have hcov : ∀ s, (OracleDensePrelim.linkGraph inp).Reachable s w.r_other →
            ∀ a, (OracleDensePrelim.linkGraph inp).Reachable s a →
              |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| ≤ dem' a := by
          intro s hs a ha
          have hca : InCls inp w a := ha.symm.trans hs
          rw [hdem'eq, ← hz a hca]
          exact le_max_right _ _
        have hex' : ∃ a, 0 < dem' a := ⟨u₀, lt_of_lt_of_le hpos0 (hle u₀)⟩
        obtain ⟨hpos1, hmax1⟩ := topOf_spec hk dem' marks' hex'
        have hval : ∀ a, 0 < dem' a →
            inp.mval V a (r.st.anchorHost.prefixAt (marks' a)).toSet = KtaxF k * dem' a := by
          intro a ha
          obtain ⟨h1, -, h3⟩ := (hm' a).1 ha
          exact prefix_val _ r.st.anchorHost h1 h3 (demOf_hostX hinp hr hh0 hcb hDt'fit a)
        have hC1 := one_le_Cprobe hk
        by_cases hgrow : dem u₁ < dem' u₁
        · -- the attaining row grew: it is the signal row
          have hzu : dem' u₁ = zExt inp w xv yv u₁ := by
            rw [hdem'eq] at hgrow ⊢
            rcases le_total (dem u₁) (zExt inp w xv yv u₁) with h | h
            · exact max_eq_right h
            · rw [max_eq_left h] at hgrow; exact absurd hgrow (lt_irrefl _)
          have hcls : InCls inp w u₁ := by
            by_contra hn
            have h0 : zExt inp w xv yv u₁ = 0 := by unfold zExt; rw [ite_eq_right hn]
            rw [hdem'eq, h0, max_eq_left (hdem0 u₁)] at hgrow
            exact lt_irrefl _ hgrow
          refine ⟨u₁, hcls, ?_, hcov u₁ hcls⟩
          rw [hval u₁ hpos1, hzu, hz u₁ hcls]
          have := abs_nonneg (inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet)
          have h2 : |inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet| ≤
              C_probe k * |inp.mval V u₁ w.X.toSet - inp.mval V u₁ w.Y.toSet| := by nlinarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hKpos.le
        · -- the attaining row kept its mark: the anchor ends at `u₀`'s mark
          have heq1 : dem u₁ = dem' u₁ := le_antisymm (hle u₁) (not_lt.mp hgrow)
          have hkeep1 : marks' u₁ = marks u₁ := hkeep u₁ hgrow
          have hposu₁ : 0 < dem u₁ := by rw [heq1]; exact hpos1
          obtain ⟨-, hmax0⟩ := topOf_spec hk dem marks ⟨u₀, hpos0⟩
          have h1 : marks u₁ ≤ marks u₀ := hmax0 u₁ hposu₁
          have h2 : marks u₀ ≤ marks' u₀ := by
            by_cases hg0 : dem u₀ < dem' u₀
            · exact mark_le_of_lt hKpos (hdem0 u₀) hg0 (hm u₀) (hm' u₀)
            · rw [hkeep u₀ hg0]
          have h3 : marks' u₀ ≤ marks' u₁ := hmax1 u₀ (lt_of_lt_of_le hpos0 (hle u₀))
          have heqm : marks' u₁ = marks' u₀ := le_antisymm (by linarith) h3
          refine ⟨u₀, hok.reach, ?_, hcov u₀ hok.reach⟩
          rw [heqm, hval u₀ (lt_of_lt_of_le hpos0 (hle u₀)), hdem'eq, hz u₀ hok.reach]
          have hm0 := hok.mult
          have hd0 : dem u₀ ≤ C_probe k *
              |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| := hm0
          have hab := abs_nonneg (inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet)
          have h4 : max (dem u₀) |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| ≤
              C_probe k * |inp.mval V u₀ w.X.toSet - inp.mval V u₀ w.Y.toSet| :=
            max_le hd0 (by nlinarith)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h4 hKpos.le
      · -- the cost
        have : ((m₀ + (m₁ + (m₂ + (m₃ + q))) : ℕ) : ℝ) ≤ 3 * k + ((k + q : ℕ) : ℝ) := by
          have hm₃' : m₃ ≤ k := hm₃
          push_cast
          have : (m₀ : ℝ) ≤ k := by exact_mod_cast hm₀
          have : (m₁ : ℝ) ≤ k := by exact_mod_cast hm₁'
          have : (m₂ : ℝ) ≤ k := by exact_mod_cast hm₂'
          have : (m₃ : ℝ) ≤ k := by exact_mod_cast hm₃'
          linarith
        have hB := levelWorkBudget_nonneg hh0.hCw K inp.j
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith

/-- **The probe and Section F.5 on the recut grants, with exits that know the demands**
(`runProbeAndF5WithExits_spec` with `ExValidX`). For `C_w ≥ C_w_f5_probe`, under `RunHypX`,
`runProbeAndF5WithExits` asks at most `(16/64) levelWorkBudget C_w K j` queries and returns an
outcome with `AuditPost`. -/
theorem runProbeAndF5WithExits_specX (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHypX C_w j₀ V inp blk r st ext steps recut)
    {cb : ExitCallbacks n K k} (hcb : ExValidX C_w j₀ V inp blk r st ext steps recut cb) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5WithExits inp r st ext steps recut cb) := by
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.run.hCw K inp.j
  unfold runProbeAndF5WithExits
  refine (runF5RecutProbe_spec hCw hh.run.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbeX_specX hCw hh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end RunnerX

/-! ## Part 4: The comparable calibrated exit on a refined child

The comparable calibrated exit (`OracleDenseCompCalExit.runComparableCalExit_spec`) asks for
`CalExitIn.Valid'`, whose recut grants come from the ready hand-off's child (`RecutCtx` on
`r.v2.st`). Our children run on the refined tables of `zeroMErrStage`, so their records start at
other entrances. The exit reads its child only through the fragmentation lemmas of
`OracleDenseFinePrelim`, and `OracleDenseFineRootTail.frag2_exitC` proves those for any child
entrance. So we restate the exit's chain with the child as a parameter (`CalValidC`). The proofs
are those of `OracleDenseFinePrelim` and `OracleDenseCompCalExit`, with `frag2_exitC` in place of
`frag2_exit`. The exit fits `(4/64)` of the level budget, as the runner's calibrated exit must. -/

section CalExitC

open Classical
open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_le_one ypow_anti
  ypow_def k_mul_y PwDisj)
open LeanCubic.UpperBound.OracleDenseCompCalExit

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k}

/-- **`CalExitIn.Valid'` for any child entrance**: the recut grants come from a child `child`
with `RecutCtx`, and the account is that of `CalExitIn.Valid'`. -/
structure CalValidC (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (child : EnclosedLevelInput n K k) (X : CalExitIn n K k) :
    Prop where
  ctx : RecutCtx C_w j₀ V inp blk child X.recut
  Xe_le : ∑ l, (X.Xe l).length ≤ 794 * GlobalComplexity.stockM K inp.j + 467
  acct_valid : X.acct.Valid V inp
  acct_pos : ∀ a, 0 < X.acct.effVal V inp a
  acct_E : TK.wslotSet X.acct.E = r.v2.lay.S.C0.toSet
  acct_E_len : X.acct.E.length ≤ 33
  acct_grants : X.acct.grants = fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l)

/-- **`frag2_calHoldC` for any child entrance.** -/
theorem frag2_calHoldC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) (e : Fin r.v2.lay.S.numForeground → Bool)
    {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (calPlacement inp r X hk).hold e l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => (calPlacement inp r X hk).hold e l ++ pay l := by
  have hperm : ∀ l, ((calPlacement inp r X hk).hold e l ++ pay l).Perm
      ((placedL (flipLay r.v2.lay e) X.dst l ++ (X.recut l ++ X.Xe l)) ++ pay l) :=
    fun l => (hold_perm r.v2.lay X.dst (fun t => X.recut t ++ X.Xe t) e l).append_right _
  have hpw' := hpw.perm hperm
  have hmain := OracleDenseFineRootTail.frag2_exitC hinp hdense hB hc hr X.dst hX.ctx hX.Xe_le e hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

/-- **`frag2_calSavedC` for any child entrance.** -/
theorem frag2_calSavedC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 1 ≤ k) (hpw : GrantsPW X.acct.grants) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk X.acct.grants := by
  have e1 : X.acct.grants = fun l =>
      (placedL (flipLay r.v2.lay fun _ => false) X.dst l ++ (X.recut l ++ X.Xe l)) ++ [] := by
    rw [hX.acct_grants, flipLay_false]; simp
  rw [e1] at hpw ⊢
  exact OracleDenseFineRootTail.frag2_exitC hinp hdense hB hc hr X.dst hX.ctx hX.Xe_le _ hk (payFam_nil hk) hpw

/-- **`calPlacement_validC` for any child entrance.** -/
theorem calPlacement_validC {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) : (calPlacement inp r X hk).Valid V inp := by
  have hset : TK.slotListSet [r.v2.lay.S.C0] = r.v2.lay.S.C0.toSet := TK.slotListSet_singleton _
  refine directSwap_valid hX.acct_valid hX.acct_pos (List.pairwise_singleton _ _) ?_ ?_ ?_
  · rw [hset, hX.acct_E]
  · rw [hset]; exact C0_sub_W hr.v2
  · rw [hset]; exact (calPieces_of_acct hX.acct_valid.cover hX.acct_E hX.acct_grants)

/-- **`readCost_calHold_leC` for any child entrance.** -/
theorem readCost_calHold_leC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) (e : Fin r.v2.lay.S.numForeground → Bool) :
    (readCost inp ((calPlacement inp r X hk).hold e) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := calPlacement_validC hr hX hk
  have hpw : GrantsPW fun l => (calPlacement inp r X hk).hold e l ++ [] :=
    grantsPW_append_nil (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover e)))
  have hfrag := frag2_calHoldC hinp hdense hB hc hr hX hk e (payFam_nil hk) hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp ((calPlacement inp r X hk).hold e) =
      ∑ l, ((calPlacement inp r X hk).hold e l ++ []).length * (titleReaders inp l).card := by
    unfold readCost titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the exit fit `(4/64)` of the level budget** for `C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_cal_leC (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) :
    (costNarrow inp (calPlacement inp r X hk) : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := calPlacement inp r X hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_calHold_leC hinp hdense hB hc hr hX hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r.v2.lay.S.numForeground → Bool))
    Finset.univ_nonempty fun c => readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact readCost_calHold_leC hinp hdense hB hc hr hX hk c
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

/-- **`runCalExitP_specC` for any child entrance**, within `(4/64)` of the level budget. -/
theorem runCalExitP_specC (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (calPlacementP inp r X hk).Pays V inp hM → ∃ out, o = .done out)
      (runComparableCalExit inp r X) := by
  classical
  have hXv := hX
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runComparableCalExit
  rw [dite_eq_left hk]
  have hP0 := calPlacement_validC hr hXv hk
  have hP : (calPlacementP inp r X hk).Valid V inp :=
    ⟨hP0.acct_valid, hP0.acct_pos, hP0.pool_pw, hP0.pool_set, hP0.pool_sub, hP0.pieces⟩
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_cal_leC hCw hinp hdense hB hc hr hXv hk)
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
          exact frag2_calHoldC hinp hdense hB hc hr hXv hk c hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_calHoldC hinp hdense hB hc hr hXv hk c hpay hpwg
          · rw [hg] at hpwg ⊢
            exact frag2_calSavedC hinp hdense hB hc hr hXv hk hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * X.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hX.acct_E_len; show 3 * X.acct.E.length ≤ 100; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hk' hM hpay
    exact hpays hM hpay

/-- **`gTable_savedC` for any child entrance.** -/
lemma gTable_savedC {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
    {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    gTable V inp ((calPlacement inp r X hk).hold fun _ => false) a t =
      inp.score V X.acct.grants a t := by
  have hperm : ((calPlacement inp r X hk).hold (fun _ => false) t).Perm
      (placedL (flipLay r.v2.lay fun _ => false) X.dst t ++ (X.recut t ++ X.Xe t)) :=
    hold_perm r.v2.lay X.dst (fun t => X.recut t ++ X.Xe t) (fun _ => false) t
  rw [flipLay_false, ← congrFun hX.acct_grants t] at hperm
  unfold gTable EnclosedLevelInput.score
  rw [ite_eq_left hat, OracleDenseAuditG3.slotListSet_perm hperm]

/-- **`calPlanC` for any child entrance.** -/
theorem calPlanC (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hthr : X.thr = thrC k) (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet)
    (hM : inp.G.perfectMatchings.Nonempty) (e : Fin r.v2.lay.S.numForeground → Bool)
    (hmod : ModelOK inp hM (tableP V inp r X hk e) X.thr) :
    ∃ pl : LPlan k, LCert inp ((calPlacementP inp r X hk).bankTrue V inp) pl ∧
      pl.sc = gTable V inp ((calPlacementP inp r X hk).hold e) := by
  classical
  have hk1 : 1 ≤ k := hk
  have hP := calPlacement_validC hr hX hk
  set T := tableP V inp r X hk e with hT
  obtain ⟨hfew, hprog⟩ := hmod
  set G'' := keptGraph inp hM T X.thr with hG''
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
  have hsc_eq : (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
      (calPlacementP inp r X hk).bankTrue V inp a) = T := by
    funext a l
    rw [bankTrue_calP]
    rfl
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
        (calPlacementP inp r X hk).bankTrue V inp a) X.thr i l := by
    intro i l hil
    rw [hsc_eq]
    obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
    by_contra hno
    exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
  -- the account's matching is a perfect matching of the graph
  have hacct := hX.acct_valid
  have hM₀ : inp.G.IsPerfectMatching X.acct.M_acct := fun a => hacct.G_div_sub (hacct.matching a)
  -- every orientation has a cheap matching in pool units
  have hnf : r.v2.lay.S.numForeground ≤ k := by
    obtain ⟨-, -, hnf, -⟩ := hr.v2.stock_valid.hNonemptyCutoff (by rw [hcomp]; decide)
    rw [hnf]; exact hr.v2.P_m_le.2
  have hshort' : ∀ a, inp.G.rowShortfall
      (fun a l => gTable V inp ((calPlacementP inp r X hk).hold e) a l /
        (calPlacementP inp r X hk).bankTrue V inp a) X.acct.M_acct a ≤
        t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k) := by
    intro a
    rw [hsc_eq]
    have hsaved : inp.G.rowShortfall (tableP V inp r X hk fun _ => false) X.acct.M_acct a ≤ t₀ := by
      refine rowShortfall_le_of hM₀ fun l hl => ?_
      have hb := C0_pos hinp hr hbpos a
      unfold tableP
      rw [hold_calP, gTable_savedC hX hk hl, gTable_savedC hX hk (hM₀ a), ← sub_div,
        div_le_iff₀ hb]
      have h1 := inp.G.sub_le_rowShortfall (X.acct.effScore V inp) X.acct.M_acct hl
      unfold EnclosedAccount.effScore at h1
      rw [refundVal_zero hE0, refundVal_zero hE0, add_zero, add_zero] at h1
      exact h1.trans (hshort a)
    have hc := rowShortfall_le_of_close (fun a t hat =>
      tableP_close hinp hr hk hP hcomp hbpos e hat) hM₀ a
    linarith
  have hq0 : 0 ≤ qS k := by unfold qS; exact (yp_pos hk1 _).le
  have ht0 : 0 ≤ t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k) := by positivity
  have ht : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * (4 * r.v2.lay.S.numForeground * qS k)) ≤ 1 := by
    have h1 := mq_small hk1 hnf
    nlinarith
  have hη : (k : ℝ) * ypow k 2000 ≤ X.thr := by rw [hthr]; exact floor_le_thrC hk1
  have hprog' : Progress inp ⟨inp.G.edges \ D⟩ := by rw [hGD]; exact hprog
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp Finset.sdiff_subset hDne hη hloss hM₀ ht0 ht
    hshort' hprog'
  exact ⟨pl, hcert, hsc⟩

/-- **`calPaysPC` for any child entrance.** -/
theorem calPaysPC (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : SitesReady inp r.v2) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet) :
    (calPlacementP inp r X hk).Pays V inp hM := by
  have hk1 : 1 ≤ k := hk
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hP := calPlacement_validC hr hX hk
  have hmodel : ∀ e, (calPlacementP inp r X hk).model V inp e = tableP V inp r X hk e :=
    fun e => calModelP_eq hr hk hP e
  have hsf := siteFacts_of_ready hinp hr hcomp hbpos hs hk1
  refine ⟨?_, ?_, fun e he => ?_⟩
  · show ypow k 40 * (calPlacementP inp r X hk).bankTrue V inp inp.r_ref ≤
      inp.mval V inp.r_ref r.v2.lay.S.C0.toSet
    rw [bankTrue_calP]
    have h0 : 0 ≤ inp.mval V inp.r_ref r.v2.lay.S.C0.toSet := (V _).val_nonneg _
    have h1 := ypow_le_one hk1 40
    nlinarith
  · obtain ⟨e, he⟩ := calSel hinp hdense hr hk hP hM hcomp hroute hrootSparse hsf (le_of_eq hthr)
    exact ⟨e, by rw [hmodel]; exact he⟩
  · rw [hmodel] at he
    exact calPlanC hinp hr hX hk hcomp hbpos hthr hE0 ht₀ ht₀s hshort hM e he

/-- **The comparable calibrated exit for any child entrance.** As `runComparableCalExit_specC`, for an account whose recut comes from any child entrance with `RecutCtx`, within `(4/64)` of the level budget. -/
theorem runComparableCalExit_specC (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : SitesReady inp r.v2) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 16 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runComparableCalExit inp r X) := by
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  refine (runCalExitP_specC hCw hinp hdense hB hc hr hX).mono fun o q ⟨hq, hpost, hpays⟩ =>
    ⟨hq, ?_⟩
  obtain ⟨out, hout⟩ := hpays hk hM (calPaysPC hinp hdense hr hX hk hM hcomp hbpos hroute
    hrootSparse hs hthr hE0 ht₀ ht₀s hshort)
  exact ⟨out, hout, hpost out hout⟩

end CalExitC

/-! ## Part 5: The exits of the four regimes

We give the runner the exits of the four regimes (`eqcCb`). The auxiliary demand of row `i` is the
calibration demand `|σ_i(Z) - c_i|` of a failed calibration (`auxM`), there are no extra demands,
the auxiliary exit is the funded exit of Lemma C.3 (`c3AuxExit`), and the calibrated exit is the
comparable calibrated exit on the retained layout (`calTree`), which it reads off the data's shell
(`dstOfD`).

When the funding test fails, the attaining row gives the reserve a share of at least `t_F / 2` of
its account, and the agreeing shares carry this to every row: `t_F U_a ≤ 4 c_a`
(`unfunded_U`, `xctx_U_le`). In equal stock, with a row that values the reserve at `0`, and in fine
stock whose calibration failed, this contradicts the close shares (`eqc_vacuous`). In comparable
stock it makes the held chart and the demands tiny beside the reserve, so the account of `calIn`
has shortfall at most `N^{-100}` of the reserve (`cal_short_arithX`, `calIn_factsX`), and the
comparable calibrated exit pays (`eqc_comparable_spec`). -/

section Arith

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_add' ypow_le_one ypow_anti
  ypow_one_le ypow_one k_mul_y)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos)
open LeanCubic.UpperBound.OracleDenseSmallEPayExits (tFund eStarX tFund_pos tFund_le eStarX_le)

variable {k : ℕ}

/-- `K_tax N^{-445} t_F = 1`. -/
lemma Ktax_y445_tFund (hk : 1 ≤ k) : KtaxF k * ypow k 445 * tFund k = 1 := by
  unfold KtaxF tFund
  rw [mul_assoc, ← ypow_add' k (show 445 + 800 = 1245 by norm_num)]
  exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'

/-- **The reserve's share in an unfunded call.** If the attaining row `u` fails the funding test
(`t R_u < c_u`, or its anchor is worthless), every held chart is at most `e ≤ 1/8` of its
account, and the reserve shares agree within `g ≤ t / 8`, then every row has `t U_a ≤ 4 c_a`. -/
lemma unfunded_U {e t g ca Ua su cu Ru Uu : ℝ} (he : e ≤ 1 / 8) (ht0 : 0 < t)
    (ht : t ≤ 1 / 8) (hg : g ≤ t / 8) (hUa : 0 < Ua) (hUu : 0 < Uu)
    (hUueq : Uu = su + cu + Ru) (hRu0 : 0 ≤ Ru) (hsu : su ≤ e * Uu) (hcu0 : 0 ≤ cu)
    (hc : |ca / Ua - cu / Uu| < g) (hunf : t * Ru < cu ∨ Ru ≤ 0) : t * Ua ≤ 4 * ca := by
  have hcu : t / 2 * Uu ≤ cu := by
    rcases hunf with hunf | hR0
    · have h0 : t * Uu ≤ t * (e * Uu) + t * cu + t * Ru := by
        have : Uu ≤ e * Uu + cu + Ru := by linarith
        nlinarith
      have h1 : t * (e * Uu) ≤ t * (1 / 8 * Uu) :=
        mul_le_mul_of_nonneg_left (by nlinarith) ht0.le
      have h2 : t * cu ≤ 1 / 8 * cu := mul_le_mul_of_nonneg_right ht hcu0
      nlinarith
    · have hR : Ru = 0 := le_antisymm hR0 hRu0
      have h1 : 7 / 8 * Uu ≤ cu := by nlinarith
      nlinarith
  have h1 : t / 2 ≤ cu / Uu := by rw [le_div_iff₀ hUu]; linarith
  have h2 := (abs_lt.mp hc).1
  have h3 : t / 4 ≤ ca / Ua := by linarith
  rw [le_div_iff₀ hUa] at h3
  linarith

/-- `16 k² N^{-100} ≤ 1`. -/
lemma ypow100_ok (hk : 1 ≤ k) : 16 * (k : ℝ) ^ 2 * ypow k 100 ≤ 1 := by
  have e : ypow k 100 = ypow k 2 * ypow k 98 := ypow_add' k (by norm_num)
  have hky : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have e2 : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k (by norm_num)
  have h98 := ypow_le_one hk 98
  have hp := (ypow_pos hk 98).le
  rw [e, e2]
  have : 16 * (k : ℝ) ^ 2 * (ypow k 1 * ypow k 1 * ypow k 98) =
      16 * ((k : ℝ) * ypow k 1) ^ 2 * ypow k 98 := by ring
  rw [this, hky]
  nlinarith

/-- **The arithmetic of the comparable exit's shortfall.** With `t_F U ≤ 4 c`, a held chart below
`e_* U`, demands below `4 c / (t_F K_tax)`, and the physical held chart below `N^{84}` times its
effective value, the probe's bound `τ ev + b + D + 2 h` is at most `N^{-100} c`. -/
lemma cal_short_arithX (hk : 1 ≤ k) {S τ ev b D dem c U h : ℝ}
    (hS : S ≤ τ * ev + b + D + 2 * h) (hτ : τ ≤ 1) (hev0 : 0 ≤ ev) (hb : b ≤ dem) (hD : D ≤ dem)
    (hdem : KtaxF k * dem ≤ 4 / tFund k * c) (hev : ev ≤ eStarX k * U)
    (hU : tFund k * U ≤ 4 * c) (hh : ypow k 84 * h ≤ ev) (hc : 0 ≤ c) :
    S ≤ ypow k 100 * c := by
  have p84 := ypow_pos hk 84
  have p100 := ypow_pos hk 100
  have p112 := ypow_pos hk 112
  have p196 := ypow_pos hk 196
  have p445 := ypow_pos hk 445
  have p800 := ypow_pos hk 800
  -- the held chart: `ev ≤ 4 N^{-196} c`
  have hev' : ev ≤ 4 * ypow k 196 * c := by
    have e : eStarX k = ypow k 196 * tFund k := by
      unfold eStarX tFund; exact ypow_add' k (by norm_num)
    rw [e] at hev
    have := mul_le_mul_of_nonneg_left hU p196.le
    nlinarith
  -- the physical held chart: `h ≤ 4 N^{-112} c`
  have hh' : h ≤ 4 * ypow k 112 * c := by
    have e : ypow k 196 = ypow k 84 * ypow k 112 := ypow_add' k (by norm_num)
    rw [e] at hev'
    have h1 : ypow k 84 * h ≤ ypow k 84 * (4 * ypow k 112 * c) := by nlinarith
    exact le_of_mul_le_mul_left h1 p84
  -- the demands: `dem ≤ 4 N^{-445} c`
  have hdem' : dem ≤ 4 * ypow k 445 * c := by
    have e := Ktax_y445_tFund hk
    have hK := KtaxF_pos hk
    have h4 : 4 / tFund k = KtaxF k * (4 * ypow k 445) := by
      rw [div_eq_iff (tFund_pos hk).ne']
      calc (4 : ℝ) = 4 * (KtaxF k * ypow k 445 * tFund k) := by rw [e, mul_one]
        _ = KtaxF k * (4 * ypow k 445) * tFund k := by ring
    rw [h4] at hdem
    have : KtaxF k * dem ≤ KtaxF k * (4 * ypow k 445 * c) := by nlinarith
    exact le_of_mul_le_mul_left this hK
  have h196 : ypow k 196 ≤ ypow k 112 := ypow_anti hk (by norm_num)
  have h445 : ypow k 445 ≤ ypow k 112 := ypow_anti hk (by norm_num)
  have h112 : ypow k 112 ≤ ypow k 100 / 1000 := by
    rw [show ypow k 112 = ypow k 100 * ypow k 12 from ypow_add' k (by norm_num)]
    have := (ypow_anti hk (by norm_num : 1 ≤ 12)).trans (ypow_one_le hk)
    nlinarith
  have hτev : τ * ev ≤ ev := by
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · nlinarith
    · nlinarith
  have hc1 : ypow k 196 * c ≤ ypow k 112 * c := mul_le_mul_of_nonneg_right h196 hc
  have hc2 : ypow k 445 * c ≤ ypow k 112 * c := mul_le_mul_of_nonneg_right h445 hc
  have hc3 : ypow k 112 * c ≤ ypow k 100 / 1000 * c := mul_le_mul_of_nonneg_right h112 hc
  nlinarith

end Arith

section Exits

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF KtaxF_pos intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (BridgeCtx)
open LeanCubic.UpperBound.OracleDenseSmallEPayExits
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost mkF5Data recHeld recMatch recHeld_of
  recMatch_of SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom tI depot₀)
open LeanCubic.UpperBound.OracleDenseEqualCompStep (auxM calIn calXe calTree auxM_fit
  rowShortfall_le_row setCover_at plainSlot_refundVal plainSlot_effVal lastTol_xi_le)

variable {n K k : ℕ}

/-- **The retained layout of a close-shares outcome**, read off the shell of its audit data:
`T_0` for layout `0`, and layout `1` otherwise. -/
noncomputable def dstOfD (r : PrelimV2Ready n K k) (D : SmallEData k) : Fin 2 :=
  if D.d.shell = atom r.lay.S (.sp (tI 0)) then 0 else 1

/-- **The exits of the four regimes**: the calibration demand of a failed calibration as the
auxiliary demand, no extra demand, the funded exit of Lemma C.3, and the comparable calibrated
exit on the retained layout. -/
noncomputable def eqcCb (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    ExitCallbacks n K k where
  aux_p := auxM r
  extraD := fun _ => 0
  extraWit := fun _ => none
  defaultDst := 0
  runAux := c3AuxExit inp r.v2
  runCal := fun D => calTree inp r (dstOfD r.v2 D) steps recut

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `dstOfD` finds the retained layout, since the two payment shells are different slots. -/
lemma dstOfD_eq (hinp : inp.Valid j₀ V) {r : PrelimV2Ready n K k} (hr : r.Valid j₀ V inp)
    {D : SmallEData k} {dst : Fin 2} (hsh : D.d.shell = atom r.lay.S (.sp (tI dst))) :
    dstOfD r D = dst := by
  obtain ⟨hne, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr
  unfold dstOfD
  rcases OracleDenseC2Prelim.fin2_cases dst with rfl | rfl
  · rw [ite_eq_left hsh]
  · have h10 : atom r.lay.S (.sp (tI 1)) ≠ atom r.lay.S (.sp (tI 0)) := by
      intro he
      have hd := hdisj (tI 1) (tI 0) (by decide)
      rw [he] at hd
      obtain ⟨x, hx⟩ := hne (tI 0)
      exact Set.disjoint_left.mp hd hx hx
    rw [ite_eq_right (by rw [hsh]; exact h10)]

/-- A positive calibration demand comes from fine stock whose calibration failed. -/
lemma auxM_pos {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {u : Fin k} (h : 0 < auxM r u) :
    r.v2.lay.S.kind = .fine ∧ ∃ cres, r.v2.cal = some cres ∧ cres.passed = false := by
  have hp : 0 < r.v2.aux_p u := by
    by_contra h0
    push Not at h0
    have h1 : r.v2.aux_p u = 0 := le_antisymm h0 (r.v2.aux_p_nonneg u)
    unfold auxM at h
    rw [h1, zero_mul] at h
    exact lt_irrefl 0 h
  unfold PrelimV2Ready.aux_p at hp
  rcases hcal : r.v2.cal with _ | cres
  · rw [hcal] at hp
    exact absurd hp (lt_irrefl 0)
  · rw [hcal] at hp
    cases hpass : cres.passed
    · refine ⟨?_, cres, rfl, hpass⟩
      by_contra hf
      have h2 := hr.v2.cal_none hf
      rw [hcal] at h2
      cases h2
    · simp [hpass] at hp

/-- **The calibration demand in the call's measure**: `|σ_i(Z) - σ_i(C_0)|`. -/
lemma auxM_eq (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {cres : CalibrationPrefixResult (Fin k)}
    (hcal : r.v2.cal = some cres) (hfail : cres.passed = false) (i : Fin k) :
    auxM r i = |inp.mval V i cres.Z.toSet - inp.mval V i r.v2.lay.S.C0.toSet| := by
  have hw := hinp.mval_pos i
  unfold auxM
  rw [hr.v2.aux_p_eq hfine hcal hfail i, OracleDenseF5Recut.v2_normVal hinp hr.v2,
    OracleDenseF5Recut.v2_normVal hinp hr.v2, hr.v2.sv_eq i, ← sub_div, abs_div, abs_of_pos hw,
    div_mul_cancel₀ _ hw.ne']

section XFacts

variable {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {res : RecutProbeRes k} {dem : Fin k → ℝ} {D : SmallEData k}

/-- The account of close shares is its held chart, its reserve and its anchor. -/
lemma xctx_U (hx : XCtx C_w j₀ V inp r st ext steps recut res dem D) (a : Fin k) :
    D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.d.E + D.cV a + D.RV a := by
  obtain ⟨G', xR, -, hacct, -, hC, hRR, -⟩ := hx.extra
  rw [hacct, D.d.effVal_retAcct G' xR 0 0 0 a, hx.cV_eq a, hx.RV_eq a, hC, hRR]

/-- The held chart of close shares keeps a nonnegative residual and is at most half of every
account. -/
lemma xctx_held (hx : XCtx C_w j₀ V inp r st ext steps recut res dem D) :
    (∀ e ∈ D.held, 0 ≤ TK.wslotResidual e) ∧
      ∀ a, TK.wslotEffVal (V (inp.reader a)) D.held ≤ (1 / 2) * D.acct.effVal V inp a := by
  have hk : 1 ≤ k := hx.ctx.hk
  obtain ⟨G', xR, -, -, hheld, -, -, -⟩ := hx.extra
  refine ⟨fun e he => ?_, fun a => ?_⟩
  · rw [hheld] at he
    obtain ⟨e₀, he₀, -, hrf, -⟩ := residual_zeroStat he
    have : TK.wslotResidual e = TK.wslotResidual e₀ := by
      unfold TK.wslotResidual; rw [hrf]
    rw [this]
    exact (held_residual_pos hx.hyp.held hk e₀ he₀).le
  · rw [hheld, effVal_zeroStat]
    have h1 := hx.smallE a
    have hUa := hx.sem.2.2.1 a
    have h2 : eStarX k ≤ 1 / 2 := (eStarX_le hk).trans (by norm_num)
    nlinarith

/-- **The anchor of the attaining row of an unfunded call** is at most `K_tax N^{-445}` times its
reserve: either its funding test failed, `t_F R_u < c_u`, or its demand and anchor vanish. -/
lemma xctx_unfR (hx : XCtx C_w j₀ V inp r st ext steps recut res dem D)
    (htop : ∃ u, D.RV u ≤ KtaxF k * dem u ∧ ¬ (0 < dem u ∧ D.cV u ≤ tFund k * D.RV u)) :
    ∃ u, inp.mval V u D.R.toSet ≤ KtaxF k * ypow k 445 * inp.mval V u (optSet D.C) := by
  have hk : 1 ≤ k := hx.ctx.hk
  obtain ⟨u, hRu, hnf⟩ := htop
  refine ⟨u, ?_⟩
  rw [← hx.RV_eq u, ← hx.cV_eq u]
  have hK0 : 0 ≤ KtaxF k * ypow k 445 := mul_nonneg (KtaxF_pos hk).le (ypow_pos hk 445).le
  have hc0 : 0 ≤ D.cV u := by rw [hx.cV_eq]; exact mval_nonneg _ _
  by_cases hdu : 0 < dem u
  · have hlt : tFund k * D.RV u < D.cV u := by
      by_contra h
      push Not at h
      exact hnf ⟨hdu, h⟩
    have e := Ktax_y445_tFund hk
    calc D.RV u = KtaxF k * ypow k 445 * tFund k * D.RV u := by rw [e, one_mul]
      _ = KtaxF k * ypow k 445 * (tFund k * D.RV u) := by ring
      _ ≤ KtaxF k * ypow k 445 * D.cV u := mul_le_mul_of_nonneg_left hlt.le hK0
  · push Not at hdu
    have h1 : KtaxF k * dem u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (KtaxF_pos hk).le hdu
    have h3 : 0 ≤ KtaxF k * ypow k 445 * D.cV u := mul_nonneg hK0 hc0
    linarith

/-- **An unfunded call gives the reserve a share of `t_F / 4` in every row**: `t_F U_a ≤ 4 c_a`. -/
lemma xctx_U_le (hx : XCtx C_w j₀ V inp r st ext steps recut res dem D)
    (htop : ∃ u, D.RV u ≤ KtaxF k * dem u ∧ ¬ (0 < dem u ∧ D.cV u ≤ tFund k * D.RV u))
    (a : Fin k) : tFund k * D.acct.effVal V inp a ≤ 4 * D.cV a := by
  have hk : 1 ≤ k := hx.ctx.hk
  obtain ⟨u, hRu, hnf⟩ := htop
  have hpos := hx.sem.2.2.1
  have hc := ((hx.sem.2.2.2) a u).2.1
  rw [← hx.cV_eq a, ← hx.cV_eq u] at hc
  have hunf : tFund k * D.RV u < D.cV u ∨ D.RV u ≤ 0 := by
    by_cases hdu : 0 < dem u
    · left
      by_contra h
      push Not at h
      exact hnf ⟨hdu, h⟩
    · right
      push Not at hdu
      have := mul_nonpos_of_nonneg_of_nonpos (KtaxF_pos hk).le hdu
      linarith
  exact unfunded_U ((eStarX_le hk).trans (by norm_num)) (tFund_pos hk)
    ((tFund_le hk).trans (by norm_num)) (gGap_le_tFund hk) (hpos a) (hpos u) (xctx_U hx u)
    (by rw [hx.RV_eq]; exact mval_nonneg _ _) (hx.smallE u)
    (by rw [hx.cV_eq]; exact mval_nonneg _ _) hc hunf

end XFacts

/-- **No exit is needed in three regimes.** If the funding test of the attaining row fails, close
shares contradict equal stock (no reserve), a reserve that some row values at `0`, and fine stock
whose calibration failed (every calibration demand is then below its reserve). -/
theorem eqc_vacuous (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {res : RecutProbeRes k} {dem : Fin k → ℝ} {D : SmallEData k}
    (hx : XCtx C_w j₀ V inp r.v2 st ext steps recut res dem D)
    (haux : ∀ a, auxM r a ≤ dem a)
    (htop : ∃ u, D.RV u ≤ KtaxF k * dem u ∧ ¬ (0 < dem u ∧ D.cV u ≤ tFund k * D.RV u))
    (hunf : ∀ a, KtaxF k * dem a ≤ 4 / tFund k * D.cV a)
    (hreg : r.v2.lay.S.kind = .equal ∨ (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
      CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hk', dst, hP, sR, sS, c0, hd⟩ := hx.data
  have hCd : D.C = layReserve r.v2.st dst := by
    obtain ⟨-, -, -, -, -, hC, -, -⟩ := hx.extra
    rw [hC, hd]; rfl
  obtain ⟨hres, hsmall⟩ := xctx_held hx
  have hunfR := xctx_unfR hx htop
  have ht1 : ypow k 445 ≤ 1 := ypow_le_one hk 445
  have hsem := hx.sem
  have hres' := OracleDenseCompCalExit.layReserve_ready hr dst
  by_cases heq : r.v2.lay.S.kind = .equal
  · rw [hres', ite_eq_left heq] at hCd
    rw [hCd] at hsem hunfR
    exact OracleDenseCompCalExit.reserve_ne_none hk hsem hres hsmall ht1 hunfR
  · rw [hres', ite_eq_right heq] at hCd
    rcases hreg with h | ⟨i₀, hi₀⟩ | ⟨hfine, cres, hmem, hfail⟩
    · exact heq h
    · have hb0 : 0 ≤ r.v2.lay.S.bVal i₀ := by
        rw [hr.v2.stock_valid.hbVal i₀]; exact EntranceBank.normVal_nonneg _ _ _ _
      have hz : r.v2.lay.S.bVal i₀ = 0 := le_antisymm (not_lt.mp hi₀) hb0
      rw [hCd] at hsem hunfR
      exact OracleDenseCompCalExit.reserve_null_false hk hsem hres hsmall ht1 hunfR
        (OracleDenseCompCalExit.mval_C0_null hinp hr hz)
    · -- every calibration demand is below its reserve
      have hcal : r.v2.cal = some cres := hmem
      refine OracleDenseFinePrelim.calFailed_not_small hr hfine hcal hfail fun i => ?_
      have hw := hinp.mval_pos i
      have hC0 : D.cV i = r.v2.lay.S.bVal i * inp.mval V i inp.W_slot.toSet := by
        rw [hx.cV_eq i, hCd, OracleDenseFinePrelim.bVal_eq_r hinp hr.v2 i]
        simp only [optSet, Option.toList_some, TK.slotListSet_singleton]
        field_simp
      have hb0 : 0 ≤ r.v2.lay.S.bVal i := by
        rw [hr.v2.stock_valid.hbVal i]; exact EntranceBank.normVal_nonneg _ _ _ _
      have hK := KtaxF_pos hk
      have h1 : KtaxF k * (r.v2.aux_p i * inp.mval V i inp.W_slot.toSet) ≤
          4 / tFund k * (r.v2.lay.S.bVal i * inp.mval V i inp.W_slot.toSet) := by
        have h2 := haux i
        unfold auxM at h2
        rw [hr.v2.sv_eq i] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hK.le
        rw [← hC0]
        exact h3.trans (hunf i)
      have e := Ktax_y445_tFund hk
      have h4 : 4 / tFund k = KtaxF k * (4 * ypow k 445) := by
        rw [div_eq_iff (tFund_pos hk).ne']
        calc (4 : ℝ) = 4 * (KtaxF k * ypow k 445 * tFund k) := by rw [e, mul_one]
          _ = KtaxF k * (4 * ypow k 445) * tFund k := by ring
      rw [h4, mul_assoc] at h1
      have h5 := le_of_mul_le_mul_left h1 hK
      have h6 : r.v2.aux_p i * inp.mval V i inp.W_slot.toSet ≤
          (4 * ypow k 445 * r.v2.lay.S.bVal i) * inp.mval V i inp.W_slot.toSet := by
        linarith [mul_assoc (4 * ypow k 445) (r.v2.lay.S.bVal i) (inp.mval V i inp.W_slot.toSet)]
      have h7 := le_of_mul_le_mul_right h6 hw
      have h8 : 4 * ypow k 445 ≤ 1 := by
        have := (ypow_anti hk (by norm_num : 1 ≤ 445)).trans (ypow_one_le hk)
        linarith
      nlinarith

/-- **The account of the comparable calibrated exit** on the retained layout `dst` covers the
working slot with `C_0` held, its matching is perfect, its shortfall exceeds the shortfall of the
intact grants with the child's held chart by at most twice that chart, and the chart's physical
value is at most `N^{84}` times its effective value. -/
theorem calIn_factsX {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hc : BridgeCtx C_w j₀ V inp r.v2 st ext steps recut)
    (dst : Fin 2) (hlay : layReserve r.v2.st dst = some r.v2.lay.S.C0)
    {t : ChildStep n K k} (ht : (steps dst).getLast? = some t) :
    SlotCover inp.W_slot (calIn inp r dst steps recut).acct.grants
      ((calIn inp r dst steps recut).acct.E.map TK.WeightedSlot.slot) ∧
    inp.G.IsPerfectMatching (calIn inp r dst steps recut).acct.M_acct ∧
    (∀ a, inp.G.rowShortfall ((calIn inp r dst steps recut).acct.effScore V inp)
      (calIn inp r dst steps recut).acct.M_acct a ≤
        inp.G.rowShortfall (effScoreOf V inp (intactGrants r.v2.st dst (recut dst))
          (OracleDenseHandOff.lastHeld t)) (OracleDenseHandOff.lastMatch t) a +
        2 * inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t))) ∧
    ∀ a, ypow k 84 * inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  set E := OracleDenseHandOff.lastHeld t with hEdef
  set Hs := E.map TK.WeightedSlot.slot with hHsdef
  have hrecH : recHeld (steps dst) = E := recHeld_of ht
  have hrecM : recMatch inp.M₀ (steps dst) = OracleDenseHandOff.lastMatch t := recMatch_of ht
  set g₂ : Fin k → List CakeSlot := fun l => if l = depot₀ inp then Hs else [] with hg₂
  have hgr : (calIn inp r dst steps recut).acct.grants =
      fun l => intactGrants r.v2.st dst (recut dst) l ++ g₂ l := by
    funext l
    show placedL r.v2.lay dst l ++ (recut dst l ++ calXe inp (steps dst) l) = _
    unfold calXe
    rw [hrecH, ← hr.placed_eq dst l]
    simp only [intactGrants, List.append_assoc, hg₂, hHsdef]
  have hEacct : (calIn inp r dst steps recut).acct.E = [plainSlot r.v2.lay.S.C0] := rfl
  have hMacct : (calIn inp r dst steps recut).acct.M_acct = OracleDenseHandOff.lastMatch t := by
    show recMatch inp.M₀ (steps dst) = _
    exact hrecM
  -- the cover
  have hcov1 : SetCover inp.W_slot.toSet (intactGrants r.v2.st dst (recut dst))
      (Hs ++ [r.v2.lay.S.C0]) := by
    have := SetCover.ofSlotCover hcovR
    rw [hlay] at this
    simpa using this
  have hpwH : Hs.Pairwise fun S T => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcov1.rest_pw).1
  have hcov2 := hcov1.refine (setCover_at Hs hpwH (depot₀ inp))
  have hcov : SlotCover inp.W_slot (calIn inp r dst steps recut).acct.grants
      ((calIn inp r dst steps recut).acct.E.map TK.WeightedSlot.slot) := by
    rw [hgr, hEacct]
    have e : ([plainSlot r.v2.lay.S.C0] : List (TK.WeightedSlot (Fin k))).map
        TK.WeightedSlot.slot = [] ++ [r.v2.lay.S.C0] := by simp [plainSlot]
    rw [e]
    exact hcov2.toSlotCover
  have hpwE : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) =>
      Disjoint S.toSet T.toSet := hpwH
  refine ⟨hcov, by rw [hMacct]; exact hMR, fun a => ?_,
    fun a => held_effVal_ge hheldR (V (inp.reader a)) hpwE⟩
  -- the scores move by at most the held chart
  have hdisj : ∀ l, Disjoint (TK.slotListSet (intactGrants r.v2.st dst (recut dst) l))
      (TK.slotListSet (g₂ l)) := by
    intro l
    refine (hcov1.grants_rest_disj l).mono_right ?_
    show TK.slotListSet (if l = depot₀ inp then Hs else []) ⊆ _
    rw [slotListSet_ite, TK.slotListSet_append]
    split_ifs
    · exact Set.subset_union_left
    · exact Set.empty_subset _
  have hclose : ∀ l, |effScoreOf V inp (intactGrants r.v2.st dst (recut dst)) E a l -
      (calIn inp r dst steps recut).acct.effScore V inp a l| ≤
        inp.mval V a (TK.wslotSet E) := by
    intro l
    have hs1 : (calIn inp r dst steps recut).acct.effScore V inp a l =
        inp.score V (fun l => intactGrants r.v2.st dst (recut dst) l ++ g₂ l) a l := by
      unfold EnclosedAccount.effScore
      rw [hEacct, plainSlot_refundVal, add_zero, hgr]
    rw [hs1, score_append a l (hdisj l)]
    unfold effScoreOf EnclosedLevelInput.score
    have hrf0 := held_refundVal_nonneg hheldR (V (inp.reader a)) l
    have hrf1 := held_refundVal_le hheldR hk (V (inp.reader a)) hpwE l
    have hg : inp.mval V a (TK.slotListSet (g₂ l)) =
        if l = depot₀ inp then inp.mval V a (TK.wslotSet E) else 0 := by
      show inp.mval V a (TK.slotListSet (if l = depot₀ inp then Hs else [])) = _
      rw [slotListSet_ite]
      split_ifs
      · rfl
      · simp [EnclosedLevelInput.mval]
    rw [hg]
    have hW0 := mval_nonneg (V := V) (inp := inp) a (TK.wslotSet E)
    have hrf1' : TK.wslotRefundVal (V (inp.reader a)) E l ≤ inp.mval V a (TK.wslotSet E) := hrf1
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  rw [hMacct]
  exact rowShortfall_le_row hMR a hclose

/-- **The comparable calibrated exit after an unfunded call.** In comparable stock with a positive
reserve in every row, the account of `calIn` on the retained layout has shortfall at most
`N^{-100}` of the reserve, so the comparable calibrated exit returns an outcome with `AuditPost`
within `(4/64)` of the level budget. -/
theorem eqc_comparable_spec (hCw : C_w_fine_prelim ≤ C_w) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHypX C_w j₀ V inp blk r.v2 st ext steps recut) (hr : r.Valid j₀ V inp)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hs : OracleDenseCompCalExit.SitesReady inp r.v2)
    (hcomp : r.v2.lay.S.kind = .comparable) (hbpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    {res : RecutProbeRes k} {dem : Fin k → ℝ} {D : SmallEData k}
    (hx : XCtx C_w j₀ V inp r.v2 st ext steps recut res dem D)
    (hdem : ∀ a, res.D_tr a ≤ dem a ∧ st.bErr a ≤ dem a)
    (htop : ∃ u, D.RV u ≤ KtaxF k * dem u ∧ ¬ (0 < dem u ∧ D.cV u ≤ tFund k * D.RV u))
    (hunf : ∀ a, KtaxF k * dem a ≤ 4 / tFund k * D.cV a) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (calTree inp r (dstOfD r.v2 D) steps recut) := by
  have hc := hx.ctx
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hk : 1 ≤ k := hc.hk
  obtain ⟨hk', dst, hP, sR, sS, c0, hd⟩ := hx.data
  have hdst : dstOfD r.v2 D = dst := dstOfD_eq hinp hr.v2 (by rw [hd]; rfl)
  rw [hdst]
  have hlay : layReserve r.v2.st dst = some r.v2.lay.S.C0 := by
    rw [OracleDenseCompCalExit.layReserve_ready hr dst, ite_eq_right (by rw [hcomp]; decide)]
  have hCd : D.C = some r.v2.lay.S.C0 := by
    obtain ⟨-, -, -, -, -, hC, -, -⟩ := hx.extra
    rw [hC, hd]
    exact hlay
  have hcV : ∀ a, D.cV a = inp.mval V a r.v2.lay.S.C0.toSet := by
    intro a
    rw [hx.cV_eq a, hCd]
    simp [optSet, TK.slotListSet_singleton]
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcov, hM, hshortR, hphys⟩ := calIn_factsX hc dst hlay ht
  have hheldR := (hc.lastFacts dst ht).2.1
  have hc0pos : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet := by
    intro a
    have h := OracleDenseFinePrelim.bVal_eq_r hinp hr.v2 a
    have hw := hinp.mval_pos a
    have hb := hbpos a
    rw [h] at hb
    exact (div_pos_iff_of_pos_right hw).mp hb
  -- the shortfall is below `N^{-100}` of the reserve
  have hτ : OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k ≤ 1 := by
    have h1 := lastTol_xi_le hinp hdense t
    have h2 := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha0 : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    have h3 : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
      div_le_self ha0 hk1
    have h4 : a_tol TK.A_trial k inp.j ≤ 1 := by nlinarith
    linarith
  have hE : D.d.E = OracleDenseHandOff.lastHeld t := by rw [hd]; exact recHeld_of ht
  have hshort : ∀ a, inp.G.rowShortfall ((calIn inp r dst steps recut).acct.effScore V inp)
      (calIn inp r dst steps recut).acct.M_acct a ≤
        ypow k 100 * inp.mval V a r.v2.lay.S.C0.toSet := by
    intro a
    have h1 := hshortR a
    have h2 := hx.probe.short_bound dst t ht a
    rw [hh.run.same.intact dst (recut dst)] at h2
    have hev := hx.smallE a
    rw [hE] at hev
    have hU := xctx_U_le hx htop a
    rw [hcV a] at hU
    have hdm := hunf a
    rw [hcV a] at hdm
    have hev0 := held_effVal_nonneg hheldR hk (V (inp.reader a))
    exact cal_short_arithX hk (by linarith) hτ hev0 (hdem a).2 (hdem a).1 hdm hev hU (hphys a)
      (mval_nonneg _ _)
  -- the input of the exit is valid
  have heff : ∀ a, (calIn inp r dst steps recut).acct.effVal V inp a =
      inp.mval V a r.v2.lay.S.C0.toSet := fun a => plainSlot_effVal _ _
  have hX : CalValidC C_w j₀ V inp blk r (st.layout dst).child (calIn inp r dst steps recut) := by
    refine ⟨OracleDenseFineRootTail.recutCtxS hh.run.st_valid hh.run.co hh.run.children dst
      (hh.run.recut_ok dst), ?_,
      ⟨hcov, ?_, ?_, ?_, ?_, subset_rfl, hM, ?_, fun a => ?_⟩, fun a => by rw [heff]; exact hc0pos a,
      ?_, by simp [calIn], rfl⟩
    · -- the held chart at the depot
      have hH := hc.recHeld_len hh.run.children.Elen dst
      have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
      have e : ∑ l, (calXe inp (steps dst) l).length = (recHeld (steps dst)).length := by
        unfold calXe
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      show ∑ l, (calXe inp (steps dst) l).length ≤ _
      rw [e]
      omega
    · intro e he l
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he, floor_eq]
      have : TK.wslotResidual (plainSlot r.v2.lay.S.C0 : TK.WeightedSlot (Fin k)) = 1 := by
        simp [TK.wslotResidual, plainSlot]
      rw [this]
      exact ypow_le_one hk 84
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · have : (calIn inp r dst steps recut).acct.refundTitles = ∅ := by
        unfold EnclosedAccount.refundTitles
        simp [calIn, plainSlot]
      rw [this]; simp
    · intro a b h1 h2
      exact absurd h1 h2
    · -- the shortfall fits the allowance
      have h1 := hshort a
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have h2 : ypow k 100 ≤ ypow k 22 := ypow_anti hk (by norm_num)
      have hc0 := (hc0pos a).le
      rw [heff]
      show inp.G.rowShortfall _ _ a ≤ _
      nlinarith
    · simp [calIn, TK.wslotSet, plainSlot, TK.slotListSet_singleton]
  have hE0 : ∀ e ∈ (calIn inp r dst steps recut).acct.E, ∀ l, e.refund l = 0 := by
    intro e he l
    simp only [calIn, List.mem_singleton] at he
    rw [he]; rfl
  unfold calTree
  refine (runComparableCalExit_specC hCw hinp hdense hh.run.blocks hh.run.contig hr hX hcomp
    hbpos hroute hrootSparse hs rfl hE0 (ypow_pos hk 100).le (ypow100_ok hk) hshort).map
    fun o q ⟨hq, out, hout, hpost⟩ => ?_
  subst hout
  exact ⟨hq, hpost⟩

/-- **The exits of the four regimes are valid**, knowing the demands. The auxiliary demand fits
the anchor, a funded auxiliary demand is a failed calibration's, which the funded exit of
Lemma C.3 pays, and an unfunded call is vacuous outside comparable stock and pays by the
comparable calibrated exit in it. -/
theorem eqcCb_valid (hCw : C_w_fine_prelim ≤ C_w) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {r : FinePrelimReady n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHypX C_w j₀ V inp blk r.v2 st ext steps recut) (hr : r.Valid j₀ V inp)
    (hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp))
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hreg : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal))
    (hsites : r.v2.lay.S.kind = .comparable → OracleDenseCompCalExit.SitesReady inp r.v2) :
    ExValidX C_w j₀ V inp blk r.v2 st ext steps recut (eqcCb inp r steps recut) := by
  have hinp := hh.run.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  refine ⟨fun i => ?_, fun i => auxM_fit hr i, fun _ => le_rfl, fun i => ?_,
    fun i h => absurd h (lt_irrefl _), ?_, ?_⟩
  · show 0 ≤ r.v2.aux_p i * r.v2.full.sv i
    rw [hr.v2.sv_eq i]
    exact mul_nonneg (r.v2.aux_p_nonneg i) (hinp.mval_pos i).le
  · show KtaxF k * 0 ≤ _
    rw [mul_zero]
    have := hinp.mval_pos i
    have := Fm_pos hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  · -- the funded exit of Lemma C.3
    intro res dem u D hx hdem hdu hRu hfund haux
    have haux' : auxM r u = dem u := haux
    obtain ⟨hfine, cres, hcal, hfail⟩ := auxM_pos hr (haux' ▸ hdu)
    have heq := auxM_eq hinp hr hfine hcal hfail
    exact c3AuxExit_spec hh.run hx hRu hfund hfine hcal (haux'.symm.trans (heq u))
      (fun a => (heq a).symm.le.trans (hdem a).2.2)
  · -- the calibrated exit
    intro res dem D hx hdem htop hunf
    show SpecDep V _ (calTree inp r (dstOfD r.v2 D) steps recut)
    by_cases hv : r.v2.lay.S.kind = .equal ∨ (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨
        CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)
    · exact (eqc_vacuous hinp hr hx (fun a => (hdem a).2.2) htop hunf hv).elim
    · push Not at hv
      obtain ⟨hne, hbpos, hnc⟩ := hv
      have hcomp : r.v2.lay.S.kind = .comparable := by
        rcases hreg with h | h | ⟨i, hi⟩ | h
        · exact absurd h hne
        · exact h
        · exact absurd (hbpos i) hi
        · exact absurd h hnc
      exact eqc_comparable_spec hCw hh hr hroute hrootSparse (hsites hcomp) hcomp hbpos hx
        (fun a => ⟨(hdem a).1, (hdem a).2.1⟩) htop hunf

end Exits

/-! ## Part 6: The level after the preliminary stage

We can now collect what we have built. After a ready hand-off in one of the four regimes, the
level runs the matched-debit refinement, both layouts' children on the refined tables, the audit
core on the refined state, and the probe with Section F.5 on the recut grants, with the exits of
Part 5 (`runEqualCompComplete`). Its only callback is the level-`(j + 1)` recursion `rec` of the
children. -/

section Level

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseSmallEPayExits (RunHypX runProbeAndF5WithExits
  route_of_master)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost runDenseF1Core)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseFineRootTail (stHandOff nilOut runDenseF1CoreS_spec
  frag2_intactS small_stages_le)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- **A dense level after a ready hand-off in the four regimes**: the matched-debit refinement,
the two layouts on the refined tables, the audit core, and the probe with Section F.5 and the
exits of Part 5. -/
noncomputable def runEqualCompComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  (zeroMErrStage inp r.v2).bind fun z =>
    match z with
    | .inl out => .pure out
    | .inr p =>
      (OracleDenseMasterV2.runChildLoops rec blk inp p.1).bind fun L =>
        (runDenseF1Core inp (stHandOff p.1 p.2 0 fun _ => .pure (nilOut inp)) blk
            (pairSteps L.1 L.2)).bind fun o =>
          match o with
          | .inl out => .pure out
          | .inr recut => runProbeAndF5WithExits inp r.v2 p.1 p.2 (pairSteps L.1 L.2) recut
              (eqcCb inp r (pairSteps L.1 L.2) recut)

/-- The query constant of the level. -/
noncomputable def C_w_eqc_complete : ℝ := 10 ^ 12

lemma C_w_eqc_complete_pos : 0 < C_w_eqc_complete := by unfold C_w_eqc_complete; norm_num

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The level after a ready hand-off in the four regimes.** Let `C_w ≥ C_w_eqc_complete`, and
let `r` be a valid ready hand-off of a valid dense call in equal stock, comparable stock, with a
row that values the reserve at `0`, or in fine stock whose calibration failed. Suppose that `r`
meets `ZeroMErrHyp`, that its children satisfy the loop invariant and are linked
(`OracleDenseMasterV3.ReadyExtra` and `leaves_runDenseFinePrelimR_link` give all three), that its
comparable stock has the sites of Appendix E (`SitesReady`), and that the call has the facts of
the depth recursion. Then `runEqualCompComplete` returns an outcome with `AuditPost` within
`(32/64)` of the level budget (in fact `19/64`). -/
theorem runEqualCompComplete_spec (hCw : C_w_eqc_complete ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (hrootSparse : j₀ = inp.j →
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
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
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child) (hlink : ChildLink inp r.v2.st)
    (hsites : r.v2.lay.S.kind = .comparable → OracleDenseCompCalExit.SitesReady inp r.v2)
    (hreg : r.v2.lay.S.kind = .equal ∨ r.v2.lay.S.kind = .comparable ∨
      (∃ i, ¬ 0 < r.v2.lay.S.bVal i) ∨ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runEqualCompComplete rec blk inp r) := by
  have hCw' : C_w_f5_probe ≤ C_w :=
    le_trans (by unfold C_w_f5_probe C_w_eqc_complete; norm_num) hCw
  have hCwF : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_eqc_complete; norm_num) hCw
  have hCw0 : 0 ≤ C_w := le_trans C_w_eqc_complete_pos.le hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_eqc_complete; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw' hinp
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hroute : j₀ = inp.j ∨ (j₀ < inp.j ∧ OracleEncBotFull.ActivePublicNotRetained K inp) := by
    rcases lt_or_eq_of_le hinp.j₀_le with h | h
    · exact Or.inr ⟨h, hpub h⟩
    · exact Or.inl h
  unfold runEqualCompComplete
  refine (SpecDep.of_spec (OracleDenseSmallEPay.zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2
    hz)).bind fun z m₀ ⟨hz0, hm₀⟩ => ?_
  have hm₀' : (m₀ : ℝ) ≤ 6 * k := by exact_mod_cast hm₀
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast
    linarith
  have hZ := zOKX_of_post hinp hr hz0
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec
    hZ.st_valid (fun a => (hZ.loopI hcls a).1) (fun a => (hZ.loopI hcls a).2)).bind
    fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hZ.st_valid hZ.ext_valid hZ.same
    hZ.co 0 (fun _ => .pure (nilOut inp)) hch).bind fun o m₂ ⟨hm₂, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast
    linarith
  have hh0 : RunHyp C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hZ.st_valid hZ.same hZ.co hch a (ho a).1,
      fun a => (ho a).2.2, hZ.co, hBmax, hcontig⟩
  have hh : RunHypX C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hh0, route_of_master hinp hpub hrootSparse, hZ.link hlink, hZ.fit_bErr⟩
  refine (runProbeAndF5WithExits_specX hCw' hh
    (eqcCb_valid hCwF hh hr hroute hrootSparse hreg hsites)).mono
    fun out m₃ ⟨hm₃, hpost⟩ => ⟨?_, hpost⟩
  push_cast
  linarith

end Level

end LeanCubic.UpperBound.OracleDenseEqualCompComplete
