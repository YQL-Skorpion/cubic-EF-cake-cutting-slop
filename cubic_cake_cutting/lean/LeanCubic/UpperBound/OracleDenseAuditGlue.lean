import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.OracleDenseAuditF5

/-!
# The full dense audit, and the genuine trial oracle with an extended preliminary stage

`OracleDenseLoop.DenseAuditRunner` sees only `(inp, st, records)`. The two audit modules need
more: `OracleDenseAuditG3.runDenseAuditG3` reads the recorded data `DenseAuditExtData` of the
preliminary stage, and `OracleDenseAuditF5.runF5SettleOrDivide` runs the payment planner of the
stock placements. This module passes both from the preliminary stage to the audit, and glues the
two audit modules together.

1. `PrelimExtRunner` is the preliminary stage with its extra output `AuditExtInput`, i.e., the
   layouts, the recorded data of the G.3 audit, and the planner `planMeta`.
2. `runFullDenseAudit` runs the G.3 lifting, then, on a hand-off, the Section F.5 stage on the
   data that `HandoffRunner.setup` assembles, and finally the reserve settlement
   `HandoffRunner.settle` for the two F.5 hand-offs `smallCrops` and `sharesClose`.
   `runFullDenseAudit_spec` proves that every return meets `EnclosedLevelOutcome.Sem` and
   `HeldBound` within `30/64` of the level budget.
3. `runEnclosedLevelExt` is the level recursion of `OracleDenseLoop` with this audit, and
   `assembleGenuineTrialOracleExt` builds the genuine trial oracle from it.

Two checks keep the glue sound without any assumption on piece counts. The G.3 lifting runs only
when the stopped records meet `RecordPieceBound P`, which its query bound needs, and a verified
outcome is returned only when it meets `HeldBound` at the audit's own constant. Otherwise the
layout goes the way of a G.3 hand-off.

`HandoffRunner` holds the steps of the audit that no module proves.
* `setup` stands for the transfer-list tests of Appendix G.3: it records the demands and
  assembles the Section F.5 data, with `F5Hyp` and the soundness of the planner.
* `settle` stands for the reserve settlement of Appendix G. `F5Outcome.Sem` gives a valid account
  for `smallCrops` and `sharesClose`, but at the full tolerance `a_tol(j)` and without the child's
  outcome on the held chart. Settling a reserve slot by `TK.settleSingleReserveSlot` gives each
  title a share within `δ B_i` of `c_i / k` in row `i`, which adds up to `2 δ B_i` to the row's
  shortfall while the held chart loses the slot. So, the settled account can exceed `a_tol(j)`,
  and it is not an exact completion. A continuation needs a progress event, which neither
  outcome carries. `settle` also consolidates a verified outcome whose account fails `HeldBound`
  (Appendix H). Its specification is stated inside the postcondition of `setup`, so it is only
  required for the data that `setup` built.
-/

namespace LeanCubic.UpperBound.OracleDenseAuditGlue

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The interfaces -/

section Interfaces

variable {n K k : ℕ}

/-- What the preliminary stage of Sections F.2 and G.1 hands to the audit: the two layouts, the
recorded data of the G.3 audit, and the payment planner of the stock placements of
Appendices C–E, which Section F.5 runs after passed shifts. -/
structure AuditExtInput (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : OracleDenseAuditG3.DenseAuditExtData n K k
  planMeta : OracleDenseAuditF5.Rebalanced k → Option (OracleDenseAuditF5.PayPlan k)

/-- The layouts and the recorded data meet the guarantees of the preliminary stage. -/
structure AuditExtInput.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (aux : AuditExtInput n K k) : Prop where
  st_valid : aux.st.Valid j₀ V inp
  ext_valid : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp aux.st aux.ext

/-- Result of the extended preliminary stage. -/
inductive PrelimExtOutcome (n K k : ℕ)
  | ready (aux : AuditExtInput n K k)
  | done (out : EnclosedLevelOutcome k)

def PrelimExtOutcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : PrelimExtOutcome n K k → Prop
  | .ready aux => aux.Valid j₀ V inp
  | .done out => out.Sem C_w V inp ∧ HeldBound C_w inp out

/-- Result of the Section F.5 setup: an outcome that the setup has already verified, or the data
of the F.5 stage. -/
inductive F5Setup (k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | data (d : OracleDenseAuditF5.F5Data k)

/-- Guarantee of the setup. For the data it returns, the F.5 hypotheses hold, the planner is
sound, and the settlement `settleFn d` turns every F.5 outcome into a verified return within
`7/64` of the level budget. -/
def F5Setup.Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (plan : OracleDenseAuditF5.Rebalanced k → Option (OracleDenseAuditF5.PayPlan k))
    (settleFn : OracleDenseAuditF5.F5Data k → OracleDenseAuditF5.F5Outcome k →
      RWTree n (EnclosedLevelOutcome k)) : F5Setup k → Prop
  | .done out => out.Sem C_w V inp ∧ HeldBound C_w inp out
  | .data d =>
      OracleDenseAuditF5.F5Hyp V inp d ∧ OracleDenseAuditF5.PlanSound V inp d plan ∧
        ∀ o : OracleDenseAuditF5.F5Outcome k, o.Sem C_w V inp →
          SpecDep V (fun out q => (q : ℝ) ≤ (7 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
            out.Sem C_w V inp ∧ HeldBound C_w inp out) (settleFn d o)

end Interfaces

/-- The preliminary stage of a dense level `1 ≤ j ≤ H` (Sections F.2 and G.1), with the data
that the audit needs. It uses at most `30/64` of the level budget. -/
structure PrelimExtRunner where
  C_w_prelim : ℝ
  C_w_prelim_pos : 0 < C_w_prelim
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (PrelimExtOutcome n K k)
  spec : ∀ (C_w : ℝ), C_w_prelim ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K →
      SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp) (run inp)

/-- The steps of the dense audit that no module proves: the transfer-list tests of Appendix G.3
that assemble the Section F.5 data (`setup`, within `7/64` of the level budget), and the reserve
settlement of Appendix G (`settle`, within another `7/64`). -/
structure HandoffRunner where
  C_w_hand : ℝ
  C_w_hand_pos : 0 < C_w_hand
  setup : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → AuditExtInput n K k →
    (Fin 2 → List (ChildStep n K k)) → RWTree n (F5Setup k)
  settle : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → AuditExtInput n K k →
    (Fin 2 → List (ChildStep n K k)) → OracleDenseAuditF5.F5Data k →
    OracleDenseAuditF5.F5Outcome k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_hand ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
      (aux : AuditExtInput n K k) (records : Fin 2 → List (ChildStep n K k)),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K → aux.Valid j₀ V inp →
      (∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (aux.st.layout a).child (records a)) →
      SpecDep V (fun s q => (q : ℝ) ≤ (7 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        F5Setup.Valid C_w V inp aux.planMeta (settle inp aux records) s)
        (setup inp aux records)

/-! ## Part 2: The full dense audit -/

section FullAudit

variable {n K k : ℕ}

/-- Constant of the glued audit: twice the constants of the G.3 and F.5 stages, so that each of
them uses `15/128` of the level budget, and the constant of the hand-off runner. -/
noncomputable def C_w_full (P : ℕ) (hand : HandoffRunner) : ℝ :=
  max (max (2 * OracleDenseAuditG3.C_w_g3 P) (2 * OracleDenseAuditF5.C_w_f5)) hand.C_w_hand

lemma C_w_full_pos (P : ℕ) (hand : HandoffRunner) : 0 < C_w_full P hand :=
  lt_of_lt_of_le hand.C_w_hand_pos (le_max_right _ _)

lemma g3_le_C_w_full (P : ℕ) (hand : HandoffRunner) :
    2 * OracleDenseAuditG3.C_w_g3 P ≤ C_w_full P hand :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma f5_le_C_w_full (P : ℕ) (hand : HandoffRunner) :
    2 * OracleDenseAuditF5.C_w_f5 ≤ C_w_full P hand :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma hand_le_C_w_full (P : ℕ) (hand : HandoffRunner) : hand.C_w_hand ≤ C_w_full P hand :=
  le_max_right _ _

lemma levelWorkBudget_half (C_w : ℝ) (K j : ℕ) :
    levelWorkBudget (C_w / 2) K j = levelWorkBudget C_w K j / 2 := by
  unfold levelWorkBudget; ring

lemma levelWorkBudget_mono {C₀ C_w : ℝ} (h : C₀ ≤ C_w) (K j : ℕ) :
    levelWorkBudget C₀ K j ≤ levelWorkBudget C_w K j := by
  unfold levelWorkBudget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- `HeldBound` at a smaller constant implies it at a larger one. -/
lemma heldBound_mono {C₀ C_w : ℝ} (h : C₀ ≤ C_w) {inp : EnclosedLevelInput n K k}
    {out : EnclosedLevelOutcome k} (hb : HeldBound C₀ inp out) : HeldBound C_w inp out := by
  cases out with
  | earlyDivision acct kind =>
      exact ⟨hb.1.trans (levelWorkBudget_mono h K inp.j), hb.2⟩
  | completed g M => trivial
  | continued g T G' M' newA => trivial
  | discrepancy D i₁ i₂ => trivial

open Classical in
/-- The F.5 branch of the audit: the setup, the F.5 stage, and the reserve settlement of any F.5
outcome that is not a verified return meeting `HeldBound`. -/
noncomputable def handoffPath (P : ℕ) (hand : HandoffRunner) (inp : EnclosedLevelInput n K k)
    (aux : AuditExtInput n K k) (records : Fin 2 → List (ChildStep n K k)) :
    RWTree n (EnclosedLevelOutcome k) :=
  (hand.setup inp aux records).bind fun s =>
    match s with
    | .done out => .pure out
    | .data d =>
        (OracleDenseAuditF5.runF5SettleOrDivide inp d aux.planMeta).bind fun o =>
          match o with
          | .done out =>
              if HeldBound (C_w_full P hand) inp out then .pure out
              else hand.settle inp aux records d o
          | _ => hand.settle inp aux records d o

open Classical in
/-- The G.3 lifting when the stopped records meet the piece bound `P`, and a hand-off otherwise. -/
noncomputable def runG3Checked (P : ℕ) (inp : EnclosedLevelInput n K k)
    (aux : AuditExtInput n K k) (records : Fin 2 → List (ChildStep n K k)) :
    RWTree n (OracleDenseAuditG3.G3Result k) :=
  if ∀ a : Fin 2, OracleDenseAuditG3.RecordPieceBound P (aux.st.layout a) (records a) then
    OracleDenseAuditG3.runDenseAuditG3 inp aux.st aux.ext records
  else .pure (.handoff 0 .emptyRecord)

open Classical in
/-- **The full dense audit** (Sections F.5, G.3 and G.4). It returns the outcome that the G.3
lifting verifies when its account meets `HeldBound`, and otherwise continues with the F.5
branch `handoffPath`. -/
noncomputable def runFullDenseAudit (P : ℕ) (hand : HandoffRunner)
    (inp : EnclosedLevelInput n K k) (aux : AuditExtInput n K k)
    (records : Fin 2 → List (ChildStep n K k)) : RWTree n (EnclosedLevelOutcome k) :=
  (runG3Checked P inp aux records).bind fun r =>
    match r with
    | .verified out =>
        if HeldBound (C_w_full P hand) inp out then .pure out
        else handoffPath P hand inp aux records
    | .handoff _ _ => handoffPath P hand inp aux records

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- The G.3 lifting uses at most `15/128` of the level budget once `C_w ≥ 2 C_w_g3 P`. -/
theorem runG3Checked_spec {P : ℕ} (hCw : 2 * OracleDenseAuditG3.C_w_g3 P ≤ C_w)
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {aux : AuditExtInput n K k}
    (haux : aux.Valid j₀ V inp) {records : Fin 2 → List (ChildStep n K k)}
    (hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (aux.st.layout a).child (records a)) :
    SpecDep V (fun r q => (q : ℝ) ≤ (15 / 128 : ℝ) * levelWorkBudget C_w K inp.j ∧
      r.Valid C_w V inp) (runG3Checked P inp aux records) := by
  classical
  have hP0 := OracleDenseAuditG3.C_w_g3_pos P
  have hC0 : 0 ≤ C_w := by linarith
  have hB := levelWorkBudget_nonneg hC0 K inp.j
  unfold runG3Checked
  by_cases hpb : ∀ a : Fin 2, OracleDenseAuditG3.RecordPieceBound P (aux.st.layout a) (records a)
  · simp only [hpb, implies_true, ↓reduceIte]
    have hst := haux.st_valid
    have hext := haux.ext_valid
    have hs : RWTree.Spec V (fun out => out.Valid C_w V inp)
        (OracleDenseAuditG3.auditLayoutBudget inp aux.st 0 (records 0) +
          OracleDenseAuditG3.auditLayoutBudget inp aux.st 1 (records 1))
        (OracleDenseAuditG3.runDenseAuditG3 inp aux.st aux.ext records) := by
      refine RWTree.Spec.bind
        (OracleDenseAuditG3.auditLayout_spec hC0 hinp hst hext 0 (hrec 0)) fun r₀ hr₀ => ?_
      cases r₀ with
      | verified out => exact .pure hr₀
      | handoff b reason => exact OracleDenseAuditG3.auditLayout_spec hC0 hinp hst hext 1 (hrec 1)
    refine (SpecDep.of_spec hs).mono fun out q ⟨hv, hq⟩ => ⟨?_, hv⟩
    have h0 := OracleDenseAuditG3.auditLayoutBudget_le 0 (hrec 0) (hpb 0)
    have h1 := OracleDenseAuditG3.auditLayoutBudget_le 1 (hrec 1) (hpb 1)
    have h := OracleDenseAuditG3.two_layouts_le_budget (C_w := C_w / 2) (P := P) (by linarith)
      hinp hdense (q := q) (by omega)
    rw [levelWorkBudget_half] at h
    linarith
  · simp only [hpb, ↓reduceIte]
    exact .pure ⟨by simp only [CharP.cast_eq_zero]; positivity, trivial⟩

/-- The F.5 branch uses at most `7/64 + 15/128 + 7/64 = 43/128` of the level budget, and each of
its returns meets the call's postcondition and `HeldBound`. -/
theorem handoffPath_spec {P : ℕ} {hand : HandoffRunner} (hCw : C_w_full P hand ≤ C_w)
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {aux : AuditExtInput n K k}
    (haux : aux.Valid j₀ V inp) {records : Fin 2 → List (ChildStep n K k)}
    (hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (aux.st.layout a).child (records a)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (43 / 128 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp ∧ HeldBound C_w inp out) (handoffPath P hand inp aux records) := by
  classical
  have hpos := C_w_full_pos P hand
  have hC0 : 0 ≤ C_w := by linarith
  have hB := levelWorkBudget_nonneg hC0 K inp.j
  have hf5 := f5_le_C_w_full P hand
  have hCh := (hand_le_C_w_full P hand).trans hCw
  unfold handoffPath
  refine (hand.spec C_w hCh V j₀ inp aux records hinp hdense haux hrec).bind ?_
  rintro s m₁ ⟨hm₁, hs⟩
  cases s with
  | done out =>
      obtain ⟨hsem, hheld⟩ := hs
      exact .pure ⟨by simp only [add_zero]; linarith, hsem, hheld⟩
  | data d =>
      obtain ⟨hHyp, hplan, hsettle⟩ := hs
      refine (SpecDep.of_spec (OracleDenseAuditF5.runF5SettleOrDivide_spec' C_w hC0 hHyp hinp
        hdense hplan)).bind ?_
      rintro o m₂ ⟨ho, hm₂⟩
      have hm₂' : (m₂ : ℝ) ≤ (15 / 128 : ℝ) * levelWorkBudget C_w K inp.j := by
        have h := OracleDenseAuditF5.f5_queries_le (C_w := C_w / 2) (by linarith) hinp hdense
          (q := m₂) (by omega)
        rw [levelWorkBudget_half] at h
        linarith
      have hfin : SpecDep V (fun y m₃ => ((m₁ + (m₂ + m₃) : ℕ) : ℝ) ≤
          (43 / 128 : ℝ) * levelWorkBudget C_w K inp.j ∧ y.Sem C_w V inp ∧ HeldBound C_w inp y)
          (hand.settle inp aux records d o) :=
        (hsettle o ho).mono fun y m₃ ⟨hm₃, hy, hyh⟩ => ⟨by push_cast; linarith, hy, hyh⟩
      cases o with
      | done out =>
          by_cases hh : HeldBound (C_w_full P hand) inp out
          · simp only [hh, ↓reduceIte]
            exact .pure ⟨by push_cast; linarith, ho, heldBound_mono hCw hh⟩
          · simp only [hh, ↓reduceIte]
            exact hfin
      | smallCrops acct held crops => exact hfin
      | sharesClose acct held C R => exact hfin

end FullAudit

section FullAuditSpec

variable {n K k : ℕ}

/-- **The full dense audit.** For a valid dense entrance, valid data of the preliminary stage and
two valid stopped layouts, every return meets the call's postcondition `EnclosedLevelOutcome.Sem`
and `HeldBound`, within `30/64` of the level budget: `15/128` for the G.3 lifting, and `43/128`
for the setup, the F.5 stage and the settlement. -/
theorem runFullDenseAudit_spec (P : ℕ) (hand : HandoffRunner) {C_w : ℝ}
    (hCw : C_w_full P hand ≤ C_w) (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) (aux : AuditExtInput n K k)
    (records : Fin 2 → List (ChildStep n K k)) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (haux : aux.Valid j₀ V inp)
    (hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (aux.st.layout a).child (records a)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      out.Sem C_w V inp ∧ HeldBound C_w inp out) (runFullDenseAudit P hand inp aux records) := by
  classical
  have hpos := C_w_full_pos P hand
  have hC0 : 0 ≤ C_w := by linarith
  have hB := levelWorkBudget_nonneg hC0 K inp.j
  have hhp := handoffPath_spec (P := P) (hand := hand) hCw hinp hdense haux hrec
  unfold runFullDenseAudit
  refine (runG3Checked_spec ((g3_le_C_w_full P hand).trans hCw) hinp hdense haux hrec).bind ?_
  rintro r m₁ ⟨hm₁, hr⟩
  have hpath : SpecDep V (fun y m₂ => ((m₁ + m₂ : ℕ) : ℝ) ≤
      (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ y.Sem C_w V inp ∧ HeldBound C_w inp y)
      (handoffPath P hand inp aux records) :=
    hhp.mono fun y m₂ ⟨hm₂, hy, hyh⟩ => ⟨by push_cast; linarith, hy, hyh⟩
  cases r with
  | verified out =>
      by_cases hh : HeldBound (C_w_full P hand) inp out
      · simp only [hh, ↓reduceIte]
        exact .pure ⟨by push_cast; linarith, hr, heldBound_mono hCw hh⟩
      · simp only [hh, ↓reduceIte]
        exact hpath
  | handoff b reason => exact hpath

end FullAuditSpec

/-! ## Part 3: One dense level, and the backward recursion over levels -/

section Level

variable {n K k : ℕ}

/-- A dense level-`j` call: the extended preliminary stage, the two layouts of up to `128^3`
children at level `j + 1`, and the full audit, which receives the data of the preliminary stage. -/
noncomputable def levelStepExt (prelim : PrelimExtRunner) (P : ℕ) (hand : HandoffRunner)
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (prelim.run inp).bind fun po =>
    match po with
    | .done out => .pure out
    | .ready aux =>
        (runOneLayoutLoop child inp (aux.st.layout 0).child).bind fun L₀ =>
          (runOneLayoutLoop child inp (aux.st.layout 1).child).bind fun L₁ =>
            runFullDenseAudit P hand inp aux fun a => if a = 0 then L₀ else L₁

/-- **One dense level.** With a child runner for level `j + 1`, the level-`j` call meets its
postcondition and `HeldBound` within the level budget `w_j`, as in `OracleDenseLoop.levelStep_spec`:
the preliminary stage and the audit use `30/64` each, and the two layouts with their tail readings
use `2/64`. -/
theorem levelStepExt_spec (prelim : PrelimExtRunner) (P : ℕ) (hand : HandoffRunner) {C_w : ℝ}
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : C_w_full P hand ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {j₀ : ℕ} {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V →
      SpecDep V (fun out q => out.Valid C_w V c q) (child c)) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (levelStepExt prelim P hand child inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hsplit := levelWorkBudget_split C_w K hj1
  unfold levelStepExt
  refine (prelim.spec C_w hCp V j₀ inp hinp hdense).bind ?_
  rintro po m₁ ⟨hm₁, hpo⟩
  cases po with
  | done out =>
      obtain ⟨hsem, hheld⟩ := hpo
      refine .pure ⟨⟨?_, hsem⟩, hheld⟩
      simp only [add_zero]
      linarith
  | ready aux =>
      have haux : aux.Valid j₀ V inp := hpo
      have hst := haux.st_valid
      refine (runOneLayoutLoop_spec hCw0 child hinp hdense hchild
        (loopInv_start hinp hst 0)).bind ?_
      rintro L₀ m₂ ⟨hL₀, hm₂⟩
      refine (runOneLayoutLoop_spec hCw0 child hinp hdense hchild
        (loopInv_start hinp hst 1)).bind ?_
      rintro L₁ m₃ ⟨hL₁, hm₃⟩
      have hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (aux.st.layout a).child
          (if a = 0 then L₀ else L₁) := by
        intro a
        fin_cases a
        · simpa using hL₀
        · simpa using hL₁
      refine (runFullDenseAudit_spec P hand hCa V j₀ inp aux _ hinp hdense haux hrec).mono ?_
      rintro out m₄ ⟨hm₄, hsem, hheld'⟩
      refine ⟨⟨?_, hsem⟩, hheld'⟩
      push_cast
      nlinarith

/-- The enclosed call at depth `d = H + 1 - j`: the bottom builder at `d = 0`, and otherwise one
dense level whose children run at depth `d - 1`. -/
noncomputable def runDepthExt (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) :
    ℕ → ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  | 0 => fun inp => bot.run inp
  | d + 1 => fun inp =>
      levelStepExt prelim P hand (fun c => runDepthExt bot prelim P hand d c) inp

end Level

/-- **The enclosed level-`j` call** for `1 ≤ j ≤ H + 1`, with the full dense audit. -/
noncomputable def runEnclosedLevelExt (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner)
    (P : ℕ) (hand : HandoffRunner) {n K k : ℕ} (inp : EnclosedLevelInput n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  runDepthExt bot prelim P hand (GlobalComplexity.levelsH K + 1 - inp.j) inp

theorem runDepthExt_spec (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : C_w_full P hand ≤ C_w) (hCw : 128 ^ 4 ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      SpecDep V (fun out q => out.Valid C_w V inp q ∧
          (inp.j ≤ GlobalComplexity.levelsH K → HeldBound C_w inp out))
        (runDepthExt bot prelim P hand d inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      exact (bot.spec C_w hCb V j₀ inp hj hinp).mono fun out q h =>
        ⟨h, fun hle => absurd hle (by omega)⟩
  | succ d ih =>
      intro n K k V j₀ inp hinp hd
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      exact (levelStepExt_spec prelim P hand hCp hCa hCw _ hinp hdense fun c hc hcv =>
        (ih V j₀ c hcv (by omega)).mono fun out q h => h.1).mono fun out q h =>
          ⟨h.1, fun _ => h.2⟩

theorem runEnclosedLevelExt_spec (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner)
    (P : ℕ) (hand : HandoffRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : C_w_full P hand ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧
        (inp.j ≤ GlobalComplexity.levelsH K → HeldBound C_w inp out))
      (runEnclosedLevelExt bot prelim P hand inp) :=
  runDepthExt_spec bot prelim P hand hCb hCp hCa hCw _ V j₀ inp hinp rfl

/-- The enclosed call packaged as a level-`j` runner, for every `j`. -/
noncomputable def enclosedLevelRunnerExt (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner)
    (P : ℕ) (hand : HandoffRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : C_w_full P hand ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    (j : ℕ) : EnclosedLevelRunner C_w j where
  run := fun inp => runEnclosedLevelExt bot prelim P hand inp
  spec := fun V j₀ inp _ hinp =>
    (runEnclosedLevelExt_spec bot prelim P hand hCb hCp hCa hCw V j₀ inp hinp).mono
      fun _ _ h => h.1

/-! ## Part 4: The dense root entrance -/

section DenseRoot

variable {n K k : ℕ}

/-- The constants that every callback accepts, and `128^4` for the tail readings of the lists. -/
noncomputable def innerCwExt (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) : ℝ :=
  max (max prelim.C_w_prelim (C_w_full P hand)) (max (max bot.C_w_bot ds.C_w_ds) (128 ^ 4))

lemma le_innerCwExt_prelim (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) :
    prelim.C_w_prelim ≤ innerCwExt bot prelim P hand ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCwExt_audit (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) :
    C_w_full P hand ≤ innerCwExt bot prelim P hand ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCwExt_bot (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) :
    bot.C_w_bot ≤ innerCwExt bot prelim P hand ds :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma le_innerCwExt_ds (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) :
    ds.C_w_ds ≤ innerCwExt bot prelim P hand ds :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma le_innerCwExt_const (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) :
    (128 : ℝ) ^ 4 ≤ innerCwExt bot prelim P hand ds :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The dense root entrance at level `j₀`, as in `OracleDenseLoop.denseRoot`, with the enclosed
call `runEnclosedLevelExt`. -/
noncomputable def denseRootExt (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (j₀ : ℕ) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial r₀ buyers G bank bankVals scores M₀).bind
    fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runEnclosedLevelExt bot prelim P hand
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt)))).bind fun out =>
        (convertRoot buyers G r₀ remBank₀ remBankVals₀ scores₀ M_opt out).map
          (OracleBridge.prependOutcome x₀ preGrants₀)

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`, as in
`OracleDenseLoop.denseRoot_spec`. The account of a root division meets `HeldBound` by
`runFullDenseAudit_spec`, so reading it fits the level budget. -/
theorem denseRootExt_spec (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) (ds : DirectSparseRunner) (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (r₀ : Fin k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwExt bot prelim P hand ds) q_small V buyers inPB inPT G bank
        scores)
      (denseRootExt bot prelim P hand j₀ r₀ buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCwExt bot prelim P hand ds with hCdef
  have hC4 := le_innerCwExt_const bot prelim P hand ds
  rw [← hCdef] at hC4
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC4
  have hC8000 : 8000 ≤ C := le_trans (by norm_num) hC4
  have hk2 : 2 ≤ k := by have := two_le_K_0_cutoff TK.C_star_trial; omega
  have hGK := numEdges_le_sq (G := G) hk
  have hkG : (k : ℝ) ≤ (G.numEdges : ℝ) := by
    exact_mod_cast OracleBridge.card_le_numEdges_of_perfectMatching hent.matching
  have hK2pos : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hnotsmall : ¬ K < K_0_cutoff TK.C_star_trial := not_lt.mpr hK
  have hW1 : GlobalComplexity.trialW (8 * C) K 1 = 8 * C * (K : ℝ) ^ 2 :=
    GlobalComplexity.trialW_one _ K
  have hL := levelWorkBudget_le_sq hC0 K j₀
  have hLW := levelWorkBudget_le_trialW hC0 K j₀
  have h16 := sixteen_mul_le_trialW hC8000 hsparse
  have hLnn := levelWorkBudget_nonneg hC0 K j₀
  unfold denseRootExt
  refine (SpecDep.of_spec (OracleBridge.tightenEntranceShortfall_spec (c_r := TK.c_r_trial)
    (C_ref := TK.C_ref_trial) (C_atom := 10) V r₀ buyers G bank bankVals scores M₀
    (by unfold TK.c_gap_trial; norm_num) (by norm_num) hent.bank_valid hent.bankVals_eq
    hent.bank_pos hent.matching hent.shortfall)).bind ?_
  rintro r m₁ ⟨hr, hm₁⟩
  have hm₁' : (m₁ : ℝ) ≤ 12 * (G.numEdges : ℝ) := by exact_mod_cast hm₁
  cases r with
  | early o =>
      obtain ⟨hsem, hnc⟩ := hr
      refine .pure ?_
      rw [TrialValid, OracleBridge.TrialOutcome.valid_iff]
      refine ⟨hsem, OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ o hnc
        (fun h => absurd h hnotsmall) fun _ => ?_⟩
      rw [hW1]
      push_cast
      nlinarith
  | tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      obtain ⟨hS, hrv, hM, hpos, hshort⟩ := hr
      have hB := hS.rem_valid
      have hinpV := rootInput_valid (V := V) (buyers := buyers) (inPB := inPB) (inPT := inPT)
        (r₀ := r₀) hK hK2 hk hj₀ hj₀H hdense hsparse hent.elementary hM hB hrv hpos hshort
      have henc := runEnclosedLevelExt_spec bot prelim P hand
        (le_innerCwExt_bot bot prelim P hand ds) (le_innerCwExt_prelim bot prelim P hand ds)
        (le_innerCwExt_audit bot prelim P hand ds) hC4 (rootVals V buyers remBank₀) j₀ _ hinpV
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) out)
        (Q := ⌊levelWorkBudget C K j₀⌋₊) fun out q h =>
          ⟨⟨h.1.2, h.2 hj₀H⟩, Nat.le_floor h.1.1⟩
      have hlift := TK.liftToChart_spec (fun a => V (buyers a)) remBank₀ remBankVals₀ hB hrv hspec
      have hrel := relabel_spec (V := V) (fun a => buyers a) hlift
      refine (SpecDep.of_spec hrel).bind ?_
      rintro out m₂ ⟨⟨hsem, hheld⟩, hm₂⟩
      have hm₂' : (m₂ : ℝ) ≤ 3 * levelWorkBudget C K j₀ := by
        have h1 : (m₂ : ℝ) ≤ ((3 * ⌊levelWorkBudget C K j₀⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm₂
        have h2 : (⌊levelWorkBudget C K j₀⌋₊ : ℝ) ≤ levelWorkBudget C K j₀ := Nat.floor_le hLnn
        push_cast at h1
        linarith
      have hshortτ : ∀ a, G.rowShortfall scores₀ M_opt a ≤
          tauParam k * (V (buyers a)).val remBank₀.toSet := fun a =>
        (hshort a).trans (mul_le_mul_of_nonneg_right
          (OracleBridge.tau_0_tol_le_tauParam (by omega)) ((V (buyers a)).val_nonneg _))
      cases out with
      | completed grants M_fin =>
          refine SpecDep.map
            (postA := fun o m => o = .completion (completionCharts remBank₀ r₀ grants) M_fin ∧
              m = 0)
            (.pure ⟨rfl, rfl⟩) fun o m₃ ⟨ho, hm₃⟩ => ?_
          subst hm₃ ho
          refine finish_root hS (convert_completed_spec hB hsem)
            (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
              (fun _ _ _ _ _ _ h => by simp at h) (fun h => absurd h hnotsmall) fun _ => ?_)
          rw [hW1]
          push_cast
          nlinarith
      | continued grants tail G' M' newA =>
          have hchain := hsem.2.2.2.2.2.2.2.2
          refine (convert_continued_spec hK hK2 hk hj₀ (by omega) hB hrv hsem).map
            fun o m₃ ⟨ho, ⟨grs, tl, tv, hoeq⟩, hm₃⟩ => ?_
          refine finish_root hS ho ?_
          rw [hoeq]
          refine ⟨fun h => absurd h hnotsmall, fun _ => ?_⟩
          obtain ⟨charge, hcharge, hch⟩ := hchain
          refine ⟨8 * charge, ?_, chain_scale 8 hch⟩
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          push_cast
          have hWc : GlobalComplexity.trialW C K j₀ ≤ charge := hcharge
          nlinarith
      | earlyDivision acct kind =>
          obtain ⟨hcost, hatoms⟩ := hheld
          refine (convert_division_spec hk2 hK2 hj₀ hB hrv hsem hatoms).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ (accountReadCost acct : ℝ) := by exact_mod_cast hm₃
          have hcost' : (accountReadCost acct : ℝ) ≤ levelWorkBudget C K j₀ := hcost
          rw [hW1]
          push_cast
          nlinarith
      | discrepancy D i₁ i₂ =>
          refine (convert_discrepancy_spec hB hrv hM hpos hshortτ hsem).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          rw [hW1]
          push_cast
          nlinarith

end DenseRoot

/-! ## Part 5: The master oracle -/

section Master

open Classical in
/-- The genuine trial, as in `OracleDenseLoop.oracleRun`, with the dense root `denseRootExt`. -/
noncomputable def oracleRunExt (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ) (hand : HandoffRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRootExt bot prelim P hand
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      ⟨0, hk⟩ buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRunExt_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ) (hand : HandoffRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwExt bot prelim P hand ds) sm.q_small V buyers inPB inPT G
        bank scores)
      (oracleRunExt sm ds bot prelim P hand buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRunExt
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCwExt bot prelim P hand ds := by
        have h1 := le_innerCwExt_ds bot prelim P hand ds
        have h2 := le_innerCwExt_const bot prelim P hand ds
        linarith
      exact ds.spec _ hC sm.q_small V buyers inPB inPT G bank bankVals scores M₀ hK' (hK2 hK')
        hkK hsp hent
    · simp only [hsp, ↓reduceDIte]
      have hk0 : 0 < k := by omega
      simp only [hk0, ↓reduceDIte]
      set h : ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ) := ⟨_, not_le.mp hsp⟩
      have hspec := Nat.find_spec h
      have hle : Nat.find h ≤ GlobalComplexity.levelsH K := Nat.find_min' h (not_le.mp hsp)
      have hpos : 1 ≤ Nat.find h := by
        by_contra h0
        have h0' : Nat.find h = 0 := by omega
        rw [h0'] at hspec
        have hA0 : GlobalComplexity.budgetA K 0 = (K : ℝ) ^ 2 := by
          simp [GlobalComplexity.budgetA, GlobalComplexity.scaleT_zero]
        rw [hA0] at hspec
        have hGK := numEdges_le_sq (G := G) hkK
        have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
        linarith
      have hprev : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (Nat.find h - 1) :=
        not_lt.mp (Nat.find_min h (by omega))
      exact denseRootExt_spec bot prelim P hand ds sm.q_small ⟨0, hk0⟩ hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle** with the full dense audit, assembled from the extended
preliminary stage, the G.3 piece bound `P`, the hand-off runner, and the three runners of
`OracleDenseLoop`, with `C_star = 100000`, `c_ord = 1/2000`, `c_sp = 1/64`, `c_r = 84`,
`c_gap = 19000`, `C_ref = 4`, `C_atom = 10` and `C_w = 8 C_in`. -/
noncomputable def assembleGenuineTrialOracleExt (sm : SmallSubtreeRunner)
    (ds : DirectSparseRunner) (bot : EnclosedBottomBuilder) (prelim : PrelimExtRunner) (P : ℕ)
    (hand : HandoffRunner) : GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCwExt bot prelim P hand ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCwExt_const bot prelim P hand ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRunExt sm ds bot prelim P hand buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRunExt_spec sm ds bot prelim P hand V buyers inPB inPT G bank bankVals scores M₀ hk2
      hkK hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

end Master

end LeanCubic.UpperBound.OracleDenseAuditGlue
