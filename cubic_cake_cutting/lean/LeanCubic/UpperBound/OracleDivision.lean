import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.DivisionToolkitV2
import LeanCubic.UpperBound.OracleDivAtoms
import LeanCubic.UpperBound.OracleDivSetup
import LeanCubic.UpperBound.OracleDivOutcomes
import LeanCubic.UpperBound.OracleDivK16Setup
import LeanCubic.UpperBound.OracleDivK16Restart
import LeanCubic.UpperBound.OracleDivFastLift

/-!
# The Appendix B physical division oracle (Lemma 3.5.1)

This module constructs `physicalDivisionOracle : PhysicalDivisionOracle 84 19104 4 10`, the input
that `OracleMasterGlue.cubic_upper_bound_assembled` needs from Appendix B. It takes no callback:
every step of the division is a query tree from the imported modules, with its proof.

The division recurses on the number of buyers (Section B.4), and we pay for the recursion as in
Section B.5.

1. **The recursion invariant** (`RecPlanInv`). We keep the margin `β ≥ Λ^{30}` and a spare of at
   least `8 k Λ`, where `Λ = P₀^{-21002}`. Every top-level plan has both, and so does the prescribed
   plan of a restart child, whose margin is `Λ(k)^{15} ≥ Λ(k_C)^{30}`.
2. **Constant-rate child plans** (`ConstPlan`). The prescribed plan depends on its bank only
   through the buyers' values of the whole bank, so we can place it on the child's physical bank.
3. **What one step guarantees** (`DonePost`, `StepPost`). A step runs on a coalesced bank. It
   finishes a division, or it restarts and hands its largest part a prescribed plan.
4. **The `k ≥ 16` attempt** (`attempt_spec`). On top of `runK16Attempt_spec` and the new ends of
   `OracleDivFastLift`, we need two facts. A finished division leaves outside its largest child
   every buyer that the plan leaves outside each part, up to a factor `6` at a measured split. The
   chart of a successful restart grows only by new ends that were read in all rows.
5. **The bounded-population step** (`smallRun`, `smallRun_spec0`). A restart child may have fewer
   than `16` buyers, with a margin far below what `OracleDivSetup.runSmallPopDivision_spec` asks
   for. The validity of that division does not depend on the margin, so we only bound its query
   count and its output size again, at the floor of the recursion invariant.
6. **The routing of a restart** (`Route.plan`, `Route.margins`). After a restart, the base colors
   go where the plan sends them, with the margins that `OracleDivK16Restart.RestartMargins` asks
   for.
7. **The restart output** (`restartOut`, `restart_params`, `ConstPlan.ok_of_isProperPlan`).
8. **One `k ≥ 16` step** (`stepRun`, `stepRun_spec16`), through
   `OracleDivK16Restart.restart_stage`.
9. **One constant for both steps** (`C_step`).
10. **The physical recursion invariant and the cost inequalities** (`RecInv`, `done_arith`,
    `restart_arith`).
11. **The recursion** (`physRun`, `physRun_spec`). Each level coalesces its own physical bank,
    runs one step with the valuations restricted to that bank, and lifts the result back at `3`
    queries per simulated query and `2` queries per new end of a child bank and buyer of the child.
    So the simulations never nest. The induction on `k` carries the inherited charge of Section
    B.5. A restart costs `O(k² t)` for `t` designated readers, and the prescribed division of the
    largest part pays for it, since each of its families holds more than `t / 3` buyers.
12. **The oracle** (`physicalDivisionOracle`).
-/

namespace LeanCubic.UpperBound.OracleDivision

open LeanCubic.UpperBound
open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: The recursion invariant on the margin and the spare -/

section Invariant

/-- **The two-clause recursion invariant** at `L₀ = 1000` and `D₀ = 21002`: the plan has margin
`β ≥ Λ^{30}` and spare at least `8 k Λ`, where `Λ = P₀^{-21002}` and `P₀ = 1000 (k + 2)`. -/
def RecPlanInv {k : ℕ} {B : Chart} (plan : RawDivisionPlan k B) : Prop :=
  (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 30 ≤ plan.beta ∧
  8 * (k : ℝ) * PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ≤ plan.spare

/-- **The invariant at the top-level call**: a plan with `β ≥ (1000 k)^{-b₀}` for some
`b₀ ≤ 21000` (in particular `b₀ = 19104`) and `β ≤ S` satisfies both clauses, since
`Λ^{30} ≤ (1000 k)^{-21000}` and `8 k Λ ≤ (1000 k)^{-21000}`. -/
theorem recPlanInv_of_root {k b_0 : ℕ} (hk : 1 ≤ k) (hb0 : b_0 ≤ 21000) {B : Chart}
    {plan : RawDivisionPlan k B} (hβ : (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) ≤ plan.beta)
    (hβS : plan.beta ≤ plan.spare) : RecPlanInv plan := by
  obtain ⟨h30, h8⟩ := OracleDivK16Setup.lam_bounds hk
  have hb := OracleDivK16Setup.pow21000_le_zpow hk hb0
  exact ⟨h30.trans (hb.trans hβ), h8.trans (hb.trans (hβ.trans hβS))⟩

/-- `Λ ≤ 1 / P₀`. -/
lemma lam_le_inv_P0 (k : ℕ) :
    PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ≤ (PhysicalDivision.P0 1000 k)⁻¹ := by
  have hP1 : (1 : ℝ) ≤ PhysicalDivision.P0 1000 k := by
    have := OracleDivK16Setup.P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  unfold PhysicalDivision.Lam
  refine pow_le_of_le_one (inv_nonneg.mpr (OracleDivK16Setup.P0_pos k).le) (inv_le_one_of_one_le₀ hP1) ?_
  rw [OracleDivK16Setup.divD0_eq]; norm_num

/-- **The invariant at a restart child**: a child of `k_C > k / 2` buyers whose plan has margin
`β ≥ Λ(k)^{15}` and spare at least `1/2` (the prescribed division of Section B.4) satisfies both
clauses at `k_C`, since `Λ(k_C)^{30} ≤ Λ(k)^{15}` when `k < 2 k_C`. -/
theorem recPlanInv_of_child {k kC : ℕ} (hkC : 1 ≤ kC) (hk : k < 2 * kC) {B : Chart}
    {plan : RawDivisionPlan kC B}
    (hβ : (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 15 ≤ plan.beta)
    (hS : 1 / 2 ≤ plan.spare) : RecPlanInv plan := by
  refine ⟨(PhysicalDivision.Lam_pow_thirty_child_le (by norm_num) hkC hk).trans hβ, ?_⟩
  refine le_trans ?_ hS
  have hl := lam_le_inv_P0 kC
  have hP := OracleDivK16Setup.P0_ge kC
  have hPpos := OracleDivK16Setup.P0_pos kC
  have hk0 : (0 : ℝ) ≤ kC := Nat.cast_nonneg kC
  have h1 : 8 * (kC : ℝ) * PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 kC ≤
      8 * (kC : ℝ) * (PhysicalDivision.P0 1000 kC)⁻¹ :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  refine h1.trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hPpos]
  nlinarith

/-- The margin exponent of the recursion: `(1000 k)^{-b_rec} ≤ Λ^{30}` for every `k ≥ 1`. -/
def bRec : ℕ := 2 * ((2 * DivisionToolkitV2.divD0) * 15)

lemma bRec_ge : 19104 ≤ bRec := by
  unfold bRec; rw [OracleDivK16Setup.divD0_eq]; norm_num

lemma zpow_bRec_le_lam30 {k : ℕ} (hk : 1 ≤ k) :
    (1000 * (k : ℝ)) ^ (-(bRec : ℤ)) ≤ (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 30 := by
  have h := OracleDivOutcomes.prescribed_beta_ge_gen (k := k) (kC := k)
    (D₀ := 2 * DivisionToolkitV2.divD0) hk (by omega)
  have e : (PhysicalDivision.Lam 1000 (2 * DivisionToolkitV2.divD0) k) ^ 15 =
      (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 30 := by
    unfold PhysicalDivision.Lam
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [← e]
  exact h

/-- A plan satisfying the recursion invariant meets the quantitative margin bound with
exponent `b_rec`. -/
lemma zpow_bRec_le_beta {k : ℕ} (hk : 1 ≤ k) {B : Chart} {plan : RawDivisionPlan k B}
    (h : RecPlanInv plan) : (1000 * (k : ℝ)) ^ (-(bRec : ℤ)) ≤ plan.beta :=
  (zpow_bRec_le_lam30 hk).trans h.1

end Invariant

/-! ## Section 2: Constant-rate child plans

After a successful restart, the largest part `C` receives a prescribed division with constant
rates and no refunds (`PhysicalDivision.child_prescribed_division`). Such a plan depends on its
bank only through the buyers' values of the whole bank. So we record it as a `ConstPlan`, check
it once in terms of these values (`ConstPlan.OK`), and place it on whichever chart represents the
bank (`ConstPlan.toRaw`). -/

section ConstPlanSec

/-- The data of a plan with constant rates. -/
structure ConstPlan (k : ℕ) where
  rate : Fin k → ℝ
  spare : ℝ
  beta : ℝ
  M : Fin k ≃ Fin k
  part : Fin k → Option ℕ

namespace ConstPlan

variable {k : ℕ}

/-- The constant-rate plan on the chart `B`. -/
def toRaw (cp : ConstPlan k) (B : Chart) : RawDivisionPlan k B where
  f := fun l _ => cp.rate l
  spare := cp.spare
  beta := cp.beta
  M := cp.M
  part := cp.part

/-- **A proper constant-rate plan**, stated through the buyers' values `tot` of the bank: the
clauses of a proper `FractionalDivisionPlan` once every integral of a constant rate `c` is
written as `c · tot i`. -/
structure OK (cp : ConstPlan k) (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ)
    (tot : Fin k → ℝ) : Prop where
  rate_nonneg : ∀ l, 0 ≤ cp.rate l
  spare_eq : 1 - ∑ l, cp.rate l = cp.spare
  beta_pos : 0 < cp.beta
  beta_le_spare : cp.beta ≤ cp.spare
  is_matching : G.IsPerfectMatching cp.M
  part_none_iff : ∀ i, cp.part i = none ↔ tot i = 0
  within_shortfall : ∀ i l, 0 < tot i → (i, l) ∈ G.edges → cp.part (cp.M.symm l) = cp.part i →
    (A i l + cp.rate l * tot i) - (A i (cp.M i) + cp.rate (cp.M i) * tot i) ≤
      tauParam k * cp.beta * tot i
  outside_lead : ∀ i l, 0 < tot i → (i, l) ∈ G.edges → cp.part (cp.M.symm l) ≠ cp.part i →
    4 * cp.beta * tot i ≤
      (A i (cp.M i) + cp.rate (cp.M i) * tot i) - (A i l + cp.rate l * tot i)
  null_favorite : ∀ i l, tot i = 0 → (i, l) ∈ G.edges → A i l ≤ A i (cp.M i)
  proper : 2 ≤ (Finset.univ.image cp.part).card

lemma OK.congr_tot {cp : ConstPlan k} {G : BipOpenGraph (Fin k) (Fin k)} {A : Fin k → Fin k → ℝ}
    {tot tot' : Fin k → ℝ} (h : cp.OK G A tot) (heq : ∀ i, tot i = tot' i) : cp.OK G A tot' := by
  have : tot = tot' := funext heq
  subst this
  exact h

/-- **Placing a constant-rate plan on a chart**: on a valid chart whose values are `tot`, a
plan satisfying `OK` is a proper fractional division plan. -/
theorem toRaw_isProperPlan {cp : ConstPlan k} {G : BipOpenGraph (Fin k) (Fin k)}
    {A : Fin k → Fin k → ℝ} {B : Chart} (hB : B.Valid) {v : Fin k → CakeValuation}
    (h : cp.OK G A (fun i => (v i).val B.toSet)) :
    (cp.toRaw B).IsProperPlan G A v := by
  have h1 : ∀ i, stepIntegral B 1 (v i) = (v i).val B.toSet := fun i => stepIntegral_one hB (v i)
  have hf : ∀ l i, stepIntegral B (fun r => (1 : StepFn B) r * (cp.toRaw B).f l r) (v i) =
      cp.rate l * (v i).val B.toSet := by
    intro l i
    have : (fun r => (1 : StepFn B) r * (cp.toRaw B).f l r) = fun _ => cp.rate l := by
      funext r; simp [toRaw]
    rw [this, stepIntegral_const hB]
  have hcard : tauParam (Fintype.card (Fin k)) = tauParam k := by rw [Fintype.card_fin]
  let P : FractionalDivisionPlan B G A v :=
    { f := (cp.toRaw B).f
      spare := cp.spare
      beta := cp.beta
      M := cp.M
      part := cp.part
      f_nonneg := fun l _ => h.rate_nonneg l
      const_spare := fun _ => h.spare_eq
      beta_pos := h.beta_pos
      beta_le_spare := h.beta_le_spare
      is_matching := h.is_matching
      part_none_iff := fun i => by rw [h1 i]; exact h.part_none_iff i
      within_shortfall := fun i l hpos hedge hpart => by
        rw [h1 i] at hpos ⊢
        rw [hf l i, hf (cp.M i) i, hcard]
        exact h.within_shortfall i l hpos hedge hpart
      outside_lead := fun i l hpos hedge hpart => by
        rw [h1 i] at hpos ⊢
        rw [hf l i, hf (cp.M i) i]
        exact h.outside_lead i l hpos hedge hpart
      null_favorite := fun i l hnull hedge => by
        rw [h1 i] at hnull
        rw [hf l i, hf (cp.M i) i, hnull, mul_zero, mul_zero, add_zero, add_zero]
        exact ⟨h.null_favorite i l hnull hedge, h.null_favorite i l hnull hedge⟩ }
  exact ⟨P, rfl, h.proper⟩

end ConstPlan

end ConstPlanSec


/-! ## Section 3: What one step of the division guarantees

One step runs on a coalesced bank `E`. It either finishes a division, or it restarts successfully
and hands the largest part `C` a prescribed constant-rate division. We record what the recursion
needs from each outcome.

Section B.5 charges the restart's extra work of `O(k² t)`, for `t` designated readers, to the
prescribed division of `C`, whose two families each hold more than `t / 3` buyers. We track this
with `SplitOK x`: at least `x` buyers lie outside every part of the plan. A division of such a plan
leaves at least `x / C` buyers outside its largest child, which pays for the inherited work. -/

section Contract

/-- `⌈k^{0.95}⌉`, the large-rank threshold of Section B.4. -/
noncomputable abbrev thrK (k : ℕ) : ℕ := OracleDivK16Setup.K16.thrK k

/-- At least `x` buyers lie outside every part of the plan. -/
def SplitOK {k : ℕ} (x : ℕ) (part : Fin k → Option ℕ) : Prop :=
  ∀ p : ℕ, x + (Finset.univ.filter fun a : Fin k => part a = some p).card ≤ k

lemma splitOK_zero {k : ℕ} (part : Fin k → Option ℕ) : SplitOK 0 part := fun p => by
  rw [zero_add]
  simpa using Finset.card_le_univ (Finset.univ.filter fun a : Fin k => part a = some p)

/-- The largest child of a division. -/
def supK {k : ℕ} (res : PhysicalDivisionResult k) : ℕ :=
  Finset.univ.sup fun c : Fin res.numChildren => (res.child c).k_sub

/-- The Section B.5 cost term `k² (1 + (k - max k_c)) + k e₊`. -/
def costTerm {k : ℕ} (res : PhysicalDivisionResult k) (e : ℕ) : ℕ :=
  k ^ 2 * (1 + (k - supK res)) + k * e

/-- **A finished division of the coalesced bank** with constant `C`: the semantic clauses, a
largest child that leaves at least `x / C` buyers outside it whenever the plan leaves `x` buyers
outside each part, and the query count and the weighted new ends of the child banks within `C`
times the cost term. -/
def DonePost (C : ℕ) {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ) (part : Fin k → Option ℕ)
    (res : PhysicalDivisionResult k) (m : ℕ) : Prop :=
  OracleDivAtoms.SemValid V buyers E G pre res ∧
  (∀ x : ℕ, SplitOK x part → x ≤ thrK k → x ≤ C * (k - supK res)) ∧
  ∃ e : ℕ, e + (∑ c : Fin res.numChildren, (res.child c).G.numEdges) ≤ G.numEdges ∧
    m ≤ C * costTerm res e ∧ OracleDivFastLift.endsCost E res ≤ C * costTerm res e

/-- The outcome of one step: a finished division, or a successful restart with the intermediate
division `res₁`, the index `c₀` of the largest part, and its prescribed constant-rate plan. -/
inductive StepOut (k : ℕ) where
  | done (res : PhysicalDivisionResult k)
  | restart (res₁ : PhysicalDivisionResult k) (c₀ : Fin res₁.numChildren)
      (cp : ConstPlan (res₁.child c₀).k_sub)

/-- **What one step guarantees** with constant `C`. A finished division satisfies `DonePost`. A
restart returns an intermediate division `res₁` whose child `c₀` is the largest part `C`. It
satisfies the semantic clauses, leads the buyers of `c₀` by the value of their bank
(`FlatMargin`), and keeps every buyer of `c₀` positive on `c₀`'s bank unless she is null on `E`.
The part `C` has more than `k / 2` buyers, and at most `k - x` of them when the plan leaves `x`
buyers outside each part. Its prescribed plan is proper on `c₀`'s bank with margin `Λ(k)^{15}`,
spare at least `1/2`, and `x_C` buyers outside each family. The step's queries and the weighted
new ends of `res₁` are `O(k² (1 + (k - |C|)) + k² x_C + k e₁)`: the term `k² x_C` is the restart's
extra work, which the child's division pays. -/
def StepPost (C : ℕ) {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ) (part : Fin k → Option ℕ) :
    StepOut k → ℕ → Prop
  | .done res, m => DonePost C V buyers E G pre part res m
  | .restart res₁ c₀ cp, m =>
      OracleDivAtoms.SemValid V buyers E G pre res₁ ∧
      OracleDivAtoms.FlatMargin V buyers G pre res₁ c₀ ∧
      (∀ a' : Fin (res₁.child c₀).k_sub,
        (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
        (V (buyers ((res₁.child c₀).buyers a'))).val E.toSet = 0) ∧
      k < 2 * (res₁.child c₀).k_sub ∧
      (∀ x : ℕ, SplitOK x part → x ≤ k - (res₁.child c₀).k_sub) ∧
      cp.OK (res₁.child c₀).G (res₁.child c₀).scores
        (fun a' => (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet) ∧
      (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 15 ≤ cp.beta ∧
      1 / 2 ≤ cp.spare ∧
      ∃ xC e₁ : ℕ, SplitOK xC cp.part ∧ xC ≤ thrK (res₁.child c₀).k_sub ∧
        e₁ + (∑ c : Fin res₁.numChildren, (res₁.child c).G.numEdges) ≤ G.numEdges ∧
        m ≤ C * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC + k * e₁) ∧
        OracleDivFastLift.endsCost E res₁ ≤
          C * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC + k * e₁)

end Contract

/-! ## Section 4: The `k ≥ 16` attempt, with what the recursion needs

`OracleDivK16Setup.runK16Attempt_spec` and `OracleDivFastLift.k16FirstAttempt_newEnds_le` give
the validity and the new ends of a finished attempt. The recursion needs two more facts. A
finished division leaves outside its largest child every buyer that the plan leaves outside each
part, up to a factor `6` at a measured split, whose two sides each hold a sixth of the threshold.
A successful restart has a final chart that grows from the initial chart by new ends read in all
rows. -/

section Attempt

open OracleDivSetup OracleDivOutcomes OracleDivK16Setup OracleDivFastLift

variable {k : ℕ}

/-- The extra facts of an attempt. -/
def XPost (I : DivIn k) (exc : Finset (Fin k)) :
    K16StepOutcome k I.posSet.card → ℕ → Prop
  | .done res, _ => ∀ x : ℕ, SplitOK x I.plan.part → x ≤ thrK k → x ≤ 6 * (k - supK res)
  | .restart w, m => Grow (K16.initK I exc) w.s1.chart m

/-- A division with one child per positive part leaves outside its largest child every buyer
that the plan leaves outside each part. -/
lemma splitOK_resultOf (I : DivIn k) (L : List (PhysicalDivision.RPiece k (SColor k)))
    {x : ℕ} (hx : SplitOK x I.plan.part) : x ≤ k - supK (I.resultOf L) := by
  have hle : supK (I.resultOf L) ≤ k - x := by
    refine Finset.sup_le fun c _ => ?_
    have hlead : I.leaders.get c ∈ I.leaders := List.get_mem _ _
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((I.mem_leaders).mp hlead).1
    have h := hx p
    have hmem : I.members (I.leaders.get c) =
        Finset.univ.filter fun a : Fin k => I.plan.part a = some p := by
      unfold DivIn.members; rw [hp]
    show (I.members (I.leaders.get c)).card ≤ k - x
    rw [hmem]
    omega
  have := hx 0
  omega

/-- **A measured split leaves a sixth of the threshold outside its largest child**: both sides
of the central gap hold at least `thr / 6` positive buyers (`thr_le_six_sMeas`). -/
lemma splitOK_meas {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}
    {st : PhysicalDivision.DivState k (K16.KCol I exc)}
    {s1 : PhysicalDivision.B1State k (K16.KCol I exc)}
    {inp : PhysicalDivision.B3In k (K16.KCol I exc)} {o : K16.OutK k}
    (hpost : PhysicalDivision.DivPost v (K16.mkD I exc) (K16.mkEnv I exc) (K16.post3K I exc v)
      (.measured st s1 inp o))
    (out : MeasuredGap.B3Out k) (fs : Fin k → Fin k → ℝ) (l₀ : Fin k) (bv : Bool → Fin k → List ℝ)
    {x : ℕ} (hx : x ≤ thrK k) :
    x ≤ 6 * (k - supK (K16.measLayoutK I.E I.posSet
      (DivisionToolkitV2.divB3RefundToMGInput (K16.mkCtx I exc) inp).side
      out fs l₀ inp.chart bv).toResult) := by
  have hthr := PhysicalDivision.thr_le_six_sMeas hpost
  obtain ⟨-, -, -, hgap, -⟩ := hpost
  obtain ⟨hlohi, -, -, -, -⟩ := hgap
  set side := (DivisionToolkitV2.divB3RefundToMGInput (K16.mkCtx I exc) inp).side with hside_def
  set a := (I.posSet.filter fun j => side j = false).card with ha
  set b := (I.posSet.filter fun j => side j = true).card with hb
  have hab : a + b ≤ k := by
    have h := Finset.card_filter_add_card_filter_not (s := I.posSet) (fun j => side j = true)
    have hf : I.posSet.filter (fun j => ¬ side j = true) = I.posSet.filter (fun j => side j = false) :=
      Finset.filter_congr fun j _ => by simp
    rw [hf] at h
    have hk : I.posSet.card ≤ k := by
      calc I.posSet.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    omega
  have hsup : supK (K16.measLayoutK I.E I.posSet side out fs l₀ inp.chart bv).toResult ≤
      max a b := by
    refine Finset.sup_le fun c _ => ?_
    show (I.posSet.filter fun j => side j = sideOf c).card ≤ max a b
    cases sideOf c
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hsm : PhysicalDivision.sMeas (K16.mkD I exc) inp ≤ min a b := by
    unfold PhysicalDivision.sMeas
    refine min_le_min (Finset.card_le_card fun j hj => ?_) (Finset.card_le_card fun j hj => ?_)
    · obtain ⟨hjp, hjq⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjp, ?_⟩
      change decide (inp.hi ≤ inp.q j) = false
      exact decide_eq_false (by linarith)
    · obtain ⟨hjp, hjq⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjp, decide_eq_true hjq⟩
  have hthr' : thrK k = (K16.mkD I exc).thr := rfl
  have h1 : min a b ≤ k - max a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  omega

/-- The extra facts hold at every leaf of the processing of a controller outcome. -/
lemma processK_extra {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}
    (l₀ : Fin k) (o : PhysicalDivision.DivOutcome k (K16.KCol I exc) (K16.OutK k)) (m₁ : ℕ)
    (ho : ((PhysicalDivision.DivPost v (K16.mkD I exc) (K16.mkEnv I exc) (K16.post3K I exc v) o ∧
        m₁ ≤ PhysicalDivision.DivCost (K16.mkD I exc) (K16.mkEnv I exc)
          (DivisionToolkitV2.divB3RefundEPlus (K16.mkCtx I exc)) o) ∧
      ∀ st' s1, o = .rounded st' s1 → st'.opt = none → st' = K16.st0 I exc) ∧
      GrowOut (K16.st0 I exc).chart o m₁) :
    LeavesN (fun r m₂ => XPost I exc r (m₁ + m₂)) (K16.processK I exc l₀ o) := by
  obtain ⟨⟨⟨hpost, -⟩, -⟩, hgrow⟩ := ho
  match o, hpost, hgrow with
  | .rounded st s1, hpost, hgrow =>
      rcases hopt : st.opt with _ | ⟨Q, c₀⟩
      · have he : K16.processK I exc l₀ (.rounded st s1) =
            .pure (.done (I.resultOf (K16.projL I exc s1.chart))) := by
          simp only [K16.processK, hopt]
        rw [he]
        intro x hx _
        exact (splitOK_resultOf I _ hx).trans (Nat.le_mul_of_pos_left _ (by norm_num))
      · have he : K16.processK I exc l₀ (.rounded st s1) = .pure (.restart ⟨st, s1, Q, c₀⟩) := by
          simp only [K16.processK, hopt]
        rw [he]
        show Grow (K16.initK I exc) s1.chart (m₁ + 0)
        exact hgrow
  | .measured st s1 inp (some (out, fs)), hpost, _ =>
      have he : K16.processK I exc l₀ (.measured st s1 inp (some (out, fs))) =
          (K16.readBoth inp.chart out).map fun bv =>
            .done (K16.measLayoutK I.E I.posSet
              (DivisionToolkitV2.divB3RefundToMGInput (K16.mkCtx I exc) inp).side
              out fs l₀ inp.chart bv).toResult := by
        simp only [K16.processK]
      rw [he, RWTree.map]
      refine LeavesN.bind (LeavesN.any _) fun bv m _ => ?_
      intro x _ hx
      exact splitOK_meas hpost out fs l₀ bv hx
  | .measured st s1 inp none, hpost, _ =>
      exfalso
      obtain ⟨⟨⟨out', fs', u, heq, -⟩, -⟩, -⟩ := hpost
      exact absurd heq (by simp)
  | .fuelOut, hpost, _ => exact absurd hpost id

/-- **One `k ≥ 16` attempt with the facts the recursion needs**: the guarantees of
`runK16Attempt_spec` and `k16FirstAttempt_newEnds_le`, and `XPost`. -/
theorem attempt_spec {n : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (E : Chart) (bvals : Fin k → List ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk16 : 16 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : InternalPlanHyp E G_div preScores acct plan (fun a => V (buyers a))) :
    SpecDep V
      (fun r m =>
        (K16.K16Post (k16Input E bvals G_div preScores acct plan)
          (k16Exc (k16Input E bvals G_div preScores acct plan)) V buyers r m ∧
        K16EndsPost (k16Input E bvals G_div preScores acct plan)
          (k16Exc (k16Input E bvals G_div preScores acct plan)) V buyers r m) ∧
        XPost (k16Input E bvals G_div preScores acct plan)
          (k16Exc (k16Input E bvals G_div preScores acct plan)) r m)
      (runK16Attempt buyers E bvals G_div preScores acct plan) := by
  set I := k16Input E bvals G_div preScores acct plan with hI
  set exc := k16Exc I with hexc_def
  have hR : I.Recorded (fun a => V (buyers a)) := ⟨hE, hbvals⟩
  have hF : I.PlanFacts (fun a => V (buyers a)) := DivIn.planFacts hR hint.proper
  have hexc : I.ExcOK (2 * H_levels k + 4) exc := I.exc_spec hint.exc_span
  have hβ : K16.lam k ^ 30 ≤ I.plan.beta := by rw [K16.lam_eq]; exact hint.lam30_le_beta
  have hS : 8 * (k : ℝ) * K16.lam k ≤ I.plan.spare := by
    rw [K16.lam_eq]; exact hint.spare_ge_reserve
  have hk : 0 < k := by omega
  unfold runK16Attempt
  rw [dite_eq_left hk]
  refine OracleDivAtoms.specDep_of_specN (DivisionToolkitV2.specN_relabel buyers ?_)
  unfold K16.attemptK
  exact PhysicalDivision.SpecN.bind
    (specN_and_leavesN
      (OracleDivK16Setup.SpecN.and_leaves
        (K16.loopK_spec hR hF hk16 hint.acct_valid hβ hS hexc hint.segs_le)
        (divLoop_first_leaves _ _ _ _ _ _))
      (divLoop_grow _ _ _ _ _ _))
    fun o m₁ ho => specN_and_leavesN
      (processK_ends_spec hR hF hk16 hint.acct_valid hβ hS hexc ⟨0, hk⟩ hint.segs_le o m₁ ho)
      (processK_extra ⟨0, hk⟩ o m₁ ho)

end Attempt

/-! ## Section 5: The bounded-population step at the margin of a restart child

A restart child has more than half of its parent's buyers, so it may have between `9` and `15`
buyers. Its prescribed margin `Λ(k)^{15}` is far below the `(1000 k)^{-21000}` that
`OracleDivSetup.runSmallPopDivision_spec` asks for. The validity of the bounded-population
division (`DivIn.resultOf_valid`) holds for every margin `0 < β ≤ 1`, and only its query count and
its output size depend on `β`, through a logarithm of `1 / e_F`. So we bound them again at the floor
`β ≥ Λ(15)^{30}` of the recursion invariant, which gives other absolute constants. -/

section SmallStep

open OracleDivSetup OracleDivSetup.DivIn

variable {k : ℕ}

/-- The floor on the designated threshold `e_F` for `2 ≤ k < 16` and `β ≥ Λ(15)^{30}`
(`Λ = P₀^{-21002}`). -/
noncomputable def smallFloor : ℝ :=
  PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 15
      (OracleDivK16Setup.K16.lam 15 ^ 30) /
    ((DivisionToolkit.divSigma0 * 15 : ℕ) : ℝ)

/-- The query budget of the bounded-population step at the floor. -/
noncomputable def smallBudget : ℕ :=
  (32 + DivisionToolkit.divCutoffK0 + 1) *
    (DivisionToolkit.concreteGeneralRoundCost smallFloor 15 500 (2 * DivisionToolkit.divCutoffK0) +
      DivisionToolkit.divCutoffK0 *
        DivisionToolkit.concreteGeneralRoundEnds smallFloor 15 500 (2 * DivisionToolkit.divCutoffK0))

/-- The new public ends of one rounding call at the floor. -/
noncomputable def smallEnds : ℕ :=
  DivisionToolkit.concreteGeneralRoundEnds smallFloor 15 500 (2 * DivisionToolkit.divCutoffK0)

/-- The output segments of the bounded-population step at the floor. -/
noncomputable def smallSegs : ℕ := 2 * 17000 ^ 10 + 46 * smallEnds

/-- The constant of the bounded-population step. -/
noncomputable def Csmall : ℕ := smallBudget + 30 * smallSegs + 1

lemma lam15_le {k : ℕ} (hk15 : k ≤ 15) :
    OracleDivK16Setup.K16.lam 15 ≤ OracleDivK16Setup.K16.lam k := by
  rw [OracleDivK16Setup.K16.lam_eq, OracleDivK16Setup.K16.lam_eq]
  have hP_mono : PhysicalDivision.P0 DivisionToolkitV2.divL0 k ≤
      PhysicalDivision.P0 DivisionToolkitV2.divL0 15 := by
    unfold PhysicalDivision.P0 DivisionToolkitV2.divL0
    have : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    push_cast
    linarith
  have hP_pos : 0 < PhysicalDivision.P0 DivisionToolkitV2.divL0 k := OracleDivK16Setup.P0_pos k
  unfold PhysicalDivision.Lam
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hP_pos.trans_le hP_mono).le)
    (inv_anti₀ hP_pos hP_mono) _

lemma smallFloor_pos : 0 < smallFloor := by
  unfold smallFloor PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
  have h1 := OracleDivSetup.lam_pos 15
  have h2 := OracleDivK16Setup.K16.lam_pos' 15
  have h3 := OracleDivSetup.P0_pos 15
  have h4 : (0 : ℝ) < ((DivisionToolkit.divSigma0 * 15 : ℕ) : ℝ) := by
    unfold DivisionToolkit.divSigma0; positivity
  positivity

variable {I : DivIn k} {v : Fin k → CakeValuation}

/-- The thresholds of the bounded-population attempt, for every margin `0 < β ≤ 1`. -/
lemma eF_facts' (hF : I.PlanFacts v) (hk2 : 2 ≤ k) (hk16 : k < DivisionToolkit.divCutoffK0)
    (exc : Finset (Fin k)) :
    0 < I.eF exc ∧ I.eF exc ≤ I.eO exc ∧ 0 < I.eO exc ∧ I.eF exc < 8 := by
  obtain ⟨hσ1, -⟩ := σ_small (I := I) hk2 hk16 exc
  have hσ : (1 : ℝ) ≤ (σ I exc : ℝ) := by exact_mod_cast hσ1
  have hβ := hF.beta_pos
  have hβ1 := beta_le_one hF
  have hΛ0 := OracleDivSetup.lam_pos k
  have hΛ1 := OracleDivSetup.lam_le_one k
  have hP1 := OracleDivSetup.P0_ge_one k
  set Λ := PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 k
  set P := PhysicalDivision.P0 DivisionToolkit.divL0 k
  have hγ : 0 < I.plan.beta / P ^ 3 := by positivity
  have hγ1 : I.plan.beta / P ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    linarith
  have hη : PhysicalDivision.etaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta =
      Λ ^ 10 * (I.plan.beta / P ^ 3) := rfl
  have hδ : PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta =
      Λ ^ 5 * (Λ ^ 10 * (I.plan.beta / P ^ 3)) := rfl
  have h10 : Λ ^ 10 ≤ 1 := pow_le_one₀ hΛ0.le hΛ1
  have h5 : Λ ^ 5 ≤ 1 := pow_le_one₀ hΛ0.le hΛ1
  have hη0 : 0 < Λ ^ 10 * (I.plan.beta / P ^ 3) := by positivity
  have hδη : Λ ^ 5 * (Λ ^ 10 * (I.plan.beta / P ^ 3)) ≤ Λ ^ 10 * (I.plan.beta / P ^ 3) := by
    nlinarith
  have hη1 : Λ ^ 10 * (I.plan.beta / P ^ 3) ≤ 1 := by nlinarith
  unfold eF eO
  rw [hη, hδ]
  refine ⟨by positivity, div_le_div_of_nonneg_right hδη (by linarith), by positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The hypotheses of Section B.1** for the bounded-population attempt, for every margin. -/
lemma spHyp' {h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) :
    DivisionToolkit.StepB1Hyp v (I.spP exc) (I.spX v exc)
      (DivisionToolkit.concreteGeneralRoundOracle (I.eF exc))
      (PhysicalDivision.cramerSel I.rate) (fun _ => True) := by
  obtain ⟨heF, heFO, heO, heF8⟩ := eF_facts' hF hk2 hk16 exc
  obtain ⟨w, hw⟩ := rate_span hexc
  obtain ⟨-, -, -, -, hval, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  refine
    { nodup := I.order_nodup exc
      f_nonneg := rate_nonneg hR hF (by omega)
      tot_eq := fun j => ?_
      tot_pos := fun j hj => ?_
      des_sub := subset_refl _
      eF_nonneg := heF.le
      eF_le := heFO
      eO_pos := heO
      Bc_le := Bc_le exc
      cost_mono := DivisionToolkit.concreteGeneralRoundCost_mono heF k
      ends_mono := DivisionToolkit.concreteGeneralRoundEnds_mono heF k
      adm := fun _ _ => trivial
      oracle := DivisionToolkit.concreteGeneralRoundOracle_spec v (Bmax exc) heF heF8
      sel := DivisionToolkit.stepSelOKOn_cramerSel_of_dim (rate_nonneg hR hF (by omega))
        (excColors exc) w hw (I.excFirst exc) }
  · show I.tot j = (v j).val (DivisionToolkit.unionSegIco I.E)
    rw [tot_eq hR, hval j]
  · show 0 < I.tot j
    rw [tot_eq hR]
    exact (pos_iff hF j).mp (mem_posSet.mp hj)

/-- A completed attempt yields the final-chart facts, for every margin. -/
lemma final_of_inv' {h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) {st : PhysicalDivision.B1State k (SColor k)}
    (hI : PhysicalDivision.B1Inv v (I.spP exc) (I.spX v exc) st) (hw : st.waiting = []) :
    I.Final v exc st.chart := by
  have H := spHyp' hR hF hk2 hk16 hexc
  have hσpos : (0 : ℝ) < (σ I exc : ℝ) := by
    have := (σ_small (I := I) hk2 hk16 exc).1; exact_mod_cast this
  have hacc := (DivisionToolkit.b1_done_accuracy_step H hI hw
    (η := PhysicalDivision.etaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta)
    (δ := I.δ) (by
      show ((((I.order exc).map (Bc exc)).sum : ℕ) : ℝ) * I.eO exc ≤ _
      unfold eO; rw [← σ, mul_div_cancel₀ _ hσpos.ne'])
    (by
      show ((((I.order exc).map (Bc exc)).sum : ℕ) : ℝ) * I.eF exc ≤ _
      unfold eF δ; rw [← σ, mul_div_cancel₀ _ hσpos.ne'])).2
  have hlen := hI.len
  refine ⟨hI.chartOK, hI.cover, fun s hs => ?_, hacc, ?_⟩
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hI.doneOwned hw s hs)
    exact ⟨c, (hI.own s hs c hc).1, hc⟩
  · have : (PhysicalDivision.geo st.chart).length = st.chart.length := List.length_map _
    show st.chart.length ≤ (I.spX v exc).Nmax
    omega

/-- **The attempt completes**, for every margin. -/
lemma spTree_spec' {h_max : ℕ} (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0) {exc : Finset (Fin k)}
    (hexc : I.ExcOK h_max exc) :
    RWTree.Spec v
      (fun res => ∃ st', res = .done st' ∧ PhysicalDivision.B1Inv v (I.spP exc) (I.spX v exc) st' ∧
        st'.waiting = [])
      (PhysicalDivision.b1Cost (I.spP exc) (I.spX v exc) (I.spSt0 exc)) (I.spTree exc) :=
  DivisionToolkit.small_population_rounding_step (spHyp' hR hF hk2 hk16 hexc) rfl rfl rfl
    (spInv0 hR hF (by omega) exc)

/-- The designated threshold is at least the floor. -/
lemma eF_ge_floor' (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0)
    (hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta) (exc : Finset (Fin k)) :
    smallFloor ≤ I.eF exc := by
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have hP_mono : PhysicalDivision.P0 DivisionToolkit.divL0 k ≤
      PhysicalDivision.P0 DivisionToolkit.divL0 15 := by
    unfold PhysicalDivision.P0 DivisionToolkit.divL0
    have : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    push_cast
    linarith
  have hP_pos := OracleDivSetup.P0_pos k
  have hP15_pos := OracleDivSetup.P0_pos 15
  have hLam_ge : PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 15 ≤
      PhysicalDivision.Lam DivisionToolkit.divL0 DivisionToolkit.divD0 k := by
    unfold PhysicalDivision.Lam
    exact pow_le_pow_left₀ (inv_nonneg.mpr hP15_pos.le) (inv_anti₀ hP_pos hP_mono) _
  have hLam_pos15 := OracleDivSetup.lam_pos 15
  have hβ15pos : 0 < OracleDivK16Setup.K16.lam 15 ^ 30 :=
    pow_pos (OracleDivK16Setup.K16.lam_pos' 15) 30
  have hδ_ge15 : PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 15
      (OracleDivK16Setup.K16.lam 15 ^ 30) ≤
      PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k I.plan.beta := by
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 5)
      (mul_le_mul (pow_le_pow_left₀ hLam_pos15.le hLam_ge 10)
        (mul_le_mul hβ
          (inv_anti₀ (pow_pos hP_pos 3) (pow_le_pow_left₀ hP_pos.le hP_mono 3))
          (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3)) (hβ15pos.le.trans hβ))
        (mul_nonneg hβ15pos.le (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3)))
        (pow_nonneg (hLam_pos15.le.trans hLam_ge) 10))
      (mul_nonneg (pow_nonneg hLam_pos15.le 10)
        (mul_nonneg hβ15pos.le (inv_nonneg.mpr (pow_nonneg hP15_pos.le 3))))
      (pow_nonneg (hLam_pos15.le.trans hLam_ge) 5)
  obtain ⟨hσ1, hσle⟩ := σ_small (I := I) hk2 hk16 exc
  have hσ_le15 : (σ I exc : ℝ) ≤ ((DivisionToolkit.divSigma0 * 15 : ℕ) : ℝ) := by
    have : σ I exc ≤ DivisionToolkit.divSigma0 * 15 :=
      hσle.trans (Nat.mul_le_mul_left _ hk15)
    exact_mod_cast this
  have hσ_pos : (0 : ℝ) < (σ I exc : ℝ) := by exact_mod_cast hσ1
  have hδ_k_pos : 0 < PhysicalDivision.deltaTol DivisionToolkit.divL0 DivisionToolkit.divD0 k
      I.plan.beta := by
    unfold PhysicalDivision.deltaTol PhysicalDivision.etaTol PhysicalDivision.gamma0
    have := hF.beta_pos; have := OracleDivSetup.lam_pos k
    positivity
  unfold smallFloor eF
  exact div_le_div₀ hδ_k_pos.le hδ_ge15 hσ_pos hσ_le15

lemma log_arg_le (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0)
    (hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta) (exc : Finset (Fin k)) {B R : ℕ}
    (hB : B ≤ 500) (hR : R ≤ 2 * DivisionToolkit.divCutoffK0) :
    B * R * 2 ≤ 500 * (2 * DivisionToolkit.divCutoffK0) * 2 ∧
    Real.log (max 1 (2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (I.eF exc / 8))) ≤
      Real.log (max 1 (2 * (15 : ℝ) * ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) /
        (smallFloor / 8))) := by
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have heF_ge := eF_ge_floor' hF hk2 hk16 hβ exc
  have hfloor_pos := smallFloor_pos
  have hD_le : B * R * 2 ≤ 500 * (2 * DivisionToolkit.divCutoffK0) * 2 :=
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB hR)
  refine ⟨hD_le, ?_⟩
  have harg_le :
      2 * (k : ℝ) * ((B * R * 2 : ℕ) : ℝ) / (I.eF exc / 8) ≤
        2 * (15 : ℝ) * ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) /
          (smallFloor / 8) := by
    have hkR : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
    have hDR : ((B * R * 2 : ℕ) : ℝ) ≤ ((500 * (2 * DivisionToolkit.divCutoffK0) * 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hD_le
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    exact mul_le_mul (by linarith) hDR (by positivity) (by positivity)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max le_rfl harg_le)

lemma spEnds_le' (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0)
    (hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta) (exc : Finset (Fin k)) {B R : ℕ}
    (hB : B ≤ 500) (hR : R ≤ 2 * DivisionToolkit.divCutoffK0) :
    I.spEnds exc B R ≤ smallEnds := by
  obtain ⟨hD_le, hlog_le⟩ := log_arg_le hF hk2 hk16 hβ exc hB hR
  unfold spEnds smallEnds DivisionToolkit.concreteGeneralRoundEnds
  dsimp only
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hD_le)
    (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)

/-- The query bound of the bounded-population attempt at the floor. -/
lemma spCost_le' (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0)
    (hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta) (exc : Finset (Fin k)) :
    PhysicalDivision.b1Cost (I.spP exc) (I.spX v exc) (I.spSt0 exc) ≤ smallBudget := by
  obtain ⟨heF, -, -, -⟩ := eF_facts' hF hk2 hk16 exc
  have hk15 : k ≤ 15 := by unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have h1 := PhysicalDivision.b1Cost_le_of_small (P := I.spP exc) (X := I.spX v exc) hk16 rfl rfl
    (DivisionToolkit.concreteGeneralRoundCost_mono heF k)
    (DivisionToolkit.concreteGeneralRoundEnds_mono heF k) (Bc_le exc) (I.spSt0 exc)
  have hexc : exc.card ≤ k := by simpa using Finset.card_le_univ exc
  have hord : (I.order exc).length ≤ 2 * k := by rw [length_order]; have := I.nparts_le; omega
  have hBm : Bmax exc ≤ 500 := by unfold Bmax; omega
  obtain ⟨hD_le, hlog_le⟩ := log_arg_le hF hk2 hk16 hβ exc hBm (le_refl (2 * DivisionToolkit.divCutoffK0))
  have hcost_le :
      DivisionToolkit.concreteGeneralRoundCost (I.eF exc) k (Bmax exc)
          (2 * DivisionToolkit.divCutoffK0) ≤
        DivisionToolkit.concreteGeneralRoundCost smallFloor 15 500
          (2 * DivisionToolkit.divCutoffK0) := by
    unfold DivisionToolkit.concreteGeneralRoundCost
    dsimp only
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left generalMomentConstant hk15) hD_le)
      (Nat.add_le_add_left (Nat.ceil_mono hlog_le) 1)
  have hends_le := spEnds_le' hF hk2 hk16 hβ exc hBm (le_refl (2 * DivisionToolkit.divCutoffK0))
  have hw : (I.spSt0 exc).waiting.length ≤ 32 := by
    show (I.order exc).length ≤ 32
    unfold DivisionToolkit.divCutoffK0 at hk16; omega
  refine h1.trans ?_
  unfold smallBudget
  exact Nat.mul_le_mul (by omega)
    (Nat.add_le_add hcost_le (Nat.mul_le_mul_left DivisionToolkit.divCutoffK0 hends_le))

/-- The final chart is short at the floor. -/
lemma final_length_le' (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hk16 : k < DivisionToolkit.divCutoffK0)
    (hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : I.Final v exc L) :
    L.length ≤ I.E.segs.length + 46 * smallEnds := by
  obtain ⟨-, -, -, hlen0, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := SColor k) hR.E_valid hR.bvals
  have hexc : exc.card ≤ k := by simpa using Finset.card_le_univ exc
  have hRmax : (I.spP exc).Rmax ≤ 2 * DivisionToolkit.divCutoffK0 := by
    unfold PhysicalDivision.B1Params.Rmax PhysicalDivision.B1Params.cap
    show min k (min I.posSet.card (2 * k + 2)) + I.posSet.card ≤ _
    have : I.posSet.card ≤ k := by simpa using Finset.card_le_univ I.posSet
    unfold DivisionToolkit.divCutoffK0 at hk16 ⊢
    omega
  have hends := spEnds_le' hF hk2 hk16 hβ exc (B := Bmax exc)
    (by unfold Bmax; unfold DivisionToolkit.divCutoffK0 at hk16; omega) hRmax
  have hcap : (I.spP exc).cap ≤ k := by
    unfold PhysicalDivision.B1Params.cap; exact min_le_left _ _
  have hord : (I.order exc).length ≤ 2 * k := by
    rw [length_order]; have := I.nparts_le; omega
  have hlen := hL.len
  unfold spNmax at hlen
  have hfac : (I.order exc).length + ((I.spP exc).cap + 1 -
      PhysicalDivision.numClasses I.posSet I.rep0) ≤ 46 := by
    unfold DivisionToolkit.divCutoffK0 at hk16; omega
  have hmul := Nat.mul_le_mul hfac hends
  have hinit : (PhysicalDivision.geo I.initChart).length ≤ I.E.segs.length := hlen0
  omega

/-- A chart has at most twice as many ends as segments. -/
lemma chartEnds_card_le (S : Chart) :
    (OracleDivFastLift.chartEnds S).card ≤ 2 * S.segs.length := by
  unfold OracleDivFastLift.chartEnds DivisionToolkitV2.segListEnds
  calc ((S.segs.map ChartSeg.a).toFinset ∪ (S.segs.map ChartSeg.b).toFinset).card
      ≤ (S.segs.map ChartSeg.a).toFinset.card + (S.segs.map ChartSeg.b).toFinset.card :=
        Finset.card_union_le _ _
    _ ≤ (S.segs.map ChartSeg.a).length + (S.segs.map ChartSeg.b).length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ = 2 * S.segs.length := by simp only [List.length_map]; ring

/-- The weighted new ends of a division are at most `2 k` times its output segments. -/
lemma endsCost_le_segCount (A : Chart) (res : PhysicalDivisionResult k)
    (hks : ∀ c : Fin res.numChildren, (res.child c).k_sub ≤ k) :
    OracleDivFastLift.endsCost A res ≤ 2 * k * segCount res := by
  unfold OracleDivFastLift.endsCost segCount
  have h : ∀ c : Fin res.numChildren,
      (res.child c).k_sub * (OracleDivFastLift.newEnds A (res.child c).bank).card ≤
        2 * k * (res.child c).bank.segs.length := by
    intro c
    have h1 : (OracleDivFastLift.newEnds A (res.child c).bank).card ≤
        2 * (res.child c).bank.segs.length :=
      (Finset.card_le_card Finset.sdiff_subset).trans (chartEnds_card_le _)
    calc (res.child c).k_sub * (OracleDivFastLift.newEnds A (res.child c).bank).card
        ≤ k * (2 * (res.child c).bank.segs.length) := Nat.mul_le_mul (hks c) h1
      _ = 2 * k * (res.child c).bank.segs.length := by ring
  calc ∑ c, (res.child c).k_sub * (OracleDivFastLift.newEnds A (res.child c).bank).card
      ≤ ∑ c, 2 * k * (res.child c).bank.segs.length := Finset.sum_le_sum fun c _ => h c
    _ = 2 * k * ∑ c, (res.child c).bank.segs.length := by rw [Finset.mul_sum]
    _ ≤ 2 * k * (∑ b, (res.divGrants b).segs.length +
          ∑ c, (res.child c).bank.segs.length) := Nat.mul_le_mul_left _ (by omega)

/-- **The bounded-population step** on a coalesced bank: the bounded-population division of
`OracleDivSetup`. -/
noncomputable def smallRun {n k : ℕ} (buyers : Fin k ↪ Fin n) (E : Chart) (bvals : Fin k → List ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ) (acct : UnspentAccount k E)
    (plan : RawDivisionPlan k E) : RWTree n (PhysicalDivisionResult k) :=
  runSmallPopDivision 4 buyers E bvals G pre acct plan

/-- **Specification of the bounded-population step** under the recursion invariant: a finished
division whose query count and weighted new ends are absolute constants. -/
theorem smallRun_spec0 {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk2 : 2 ≤ k) (hk16 : k < 16) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : OracleDivK16Setup.InternalPlanHyp E G pre acct plan (fun a => V (buyers a))) :
    SpecDep V (DonePost Csmall V buyers E G pre plan.part)
      (smallRun buyers E bvals G pre acct plan) := by
  let I : DivIn k := ⟨E, bvals, G, pre, acct, plan⟩
  have hk16' : k < DivisionToolkit.divCutoffK0 := by unfold DivisionToolkit.divCutoffK0; omega
  have hk15 : k ≤ 15 := by omega
  have hR : I.Recorded (fun a => V (buyers a)) := ⟨hE, hbvals⟩
  have hF : I.PlanFacts (fun a => V (buyers a)) := DivIn.planFacts hR hint.proper
  have hβ : OracleDivK16Setup.K16.lam 15 ^ 30 ≤ I.plan.beta := by
    refine le_trans ?_ hint.lam30_le_beta
    rw [← OracleDivK16Setup.K16.lam_eq]
    exact pow_le_pow_left₀ (OracleDivK16Setup.K16.lam_pos' 15).le (lam15_le hk15) 30
  have hexc : I.ExcOK (2 * H_levels k + 4) (I.exc (2 * H_levels k + 4)) :=
    I.exc_spec hint.exc_span
  have hspec := spTree_spec' hR hF hk2 hk16' hexc
  have hrel := MeasuredGap.spec_relabel buyers (V := V) hspec
  unfold smallRun runSmallPopDivision
  refine (SpecDep.of_spec hrel).map fun res m ⟨⟨st, hres, hI, hw⟩, hm⟩ => ?_
  subst hres
  have hL := final_of_inv' hR hF hk2 hk16' hexc hI hw
  have hcost := spCost_le' hF hk2 hk16' hβ (I.exc (2 * H_levels k + 4))
  have hval := DivIn.resultOf_valid hR hF hk2 hL (C := smallBudget) (hm.trans hcost)
  obtain ⟨hsem, e, he, hme⟩ := OracleDivAtoms.valid_iff.mp hval
  have hseg : segCount (I.resultOf st.chart) ≤ smallSegs := by
    have h1 := DivIn.segCount_resultOf_le (I := I) (exc := I.exc (2 * H_levels k + 4))
      (by omega) st.chart
    have h2 := final_length_le' hR hF hk2 hk16' hβ hL
    have h3 : I.E.segs.length ≤ 17000 ^ 10 :=
      hint.segs_le.trans (Nat.pow_le_pow_left (by omega) 10)
    unfold smallSegs
    omega
  have hends : OracleDivFastLift.endsCost E (I.resultOf st.chart) ≤ 30 * smallSegs := by
    have := endsCost_le_segCount E (I.resultOf st.chart) fun c => (hsem.ksub c).2.le
    calc _ ≤ 2 * k * segCount (I.resultOf st.chart) := this
      _ ≤ 30 * smallSegs := Nat.mul_le_mul (by omega) hseg
  have hT1 : 1 ≤ costTerm (I.resultOf st.chart) e := by
    unfold costTerm
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : k ^ 2 ≤ k ^ 2 * (1 + (k - supK (I.resultOf st.chart))) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨hsem, fun x hs _ => (splitOK_resultOf I st.chart hs).trans
    (Nat.le_mul_of_pos_left _ (by unfold Csmall; omega)), e, he, ?_, ?_⟩
  · have : m ≤ smallBudget * costTerm (I.resultOf st.chart) e := hme
    exact this.trans (Nat.mul_le_mul_right _ (by unfold Csmall; omega))
  · calc OracleDivFastLift.endsCost E (I.resultOf st.chart) ≤ 30 * smallSegs := hends
      _ ≤ 30 * smallSegs * costTerm (I.resultOf st.chart) e := Nat.le_mul_of_pos_right _ hT1
      _ ≤ Csmall * costTerm (I.resultOf st.chart) e :=
          Nat.mul_le_mul_right _ (by unfold Csmall; omega)

end SmallStep

/-! ## Section 6: The routing of a restart and its margins

After a successful restart, the base colors of the setup go where the plan sends them: the title
colors to their titles, and the bank color of a part to that part's bank. We number the positive
parts by the positions of their leaders. The intended values after a restart differ from those of a
first attempt by the same reserve `2 p Λ / k` at every title, so the comparisons inside a part are
still supported, and every comparison leaving a part still trails by `β / (20 k)`, which exceeds
`20 γ₀ + η`. -/

section Routing

open OracleDivSetup OracleDivOutcomes OracleDivK16Setup OracleDivK16Restart

variable {k : ℕ}

namespace Route

variable (I : DivIn k)

/-- The index of the positive part of buyer `j`: the position of its part's leader. -/
noncomputable def partIdx (j : Fin k) : Option (Fin I.leaders.length) :=
  if h : ∃ p : Fin I.leaders.length,
      (I.plan.part j).isSome = true ∧ I.plan.part (I.leaders.get p) = I.plan.part j
  then some (Classical.choose h) else none

/-- The position of a leader. -/
noncomputable def leadIdx (a : Fin k) : Option (Fin I.leaders.length) :=
  if h : ∃ p : Fin I.leaders.length, I.leaders.get p = a then some (Classical.choose h) else none

/-- The destination of a base color. -/
noncomputable def dest : KBase k → Dest k I.leaders.length
  | .inl (.inl l) => .title l
  | .inl (.inr a) => match leadIdx I a with
      | some p => .bank p
      | none => .title a
  | .inr l => .title l

/-- **The routing of a restart**: the parts numbered by their leaders and the rematched
matching. -/
noncomputable def plan (l₀ : Fin k) : RoundedPlan k (KBase k) where
  m := I.leaders.length
  dest := dest I
  part := partIdx I
  M := I.M'
  l₀ := l₀

variable {I}

lemma get_injective : Function.Injective I.leaders.get :=
  List.nodup_iff_injective_get.mp I.leaders_nodup

lemma partIdx_eq_some {j : Fin k} {p : Fin I.leaders.length} :
    partIdx I j = some p ↔
      (I.plan.part j).isSome = true ∧ I.plan.part (I.leaders.get p) = I.plan.part j := by
  unfold partIdx
  constructor
  · intro h
    split_ifs at h with hex
    rw [Option.some.injEq] at h
    rw [← h]
    exact Classical.choose_spec hex
  · rintro ⟨hs, hp⟩
    have hex : ∃ p : Fin I.leaders.length,
        (I.plan.part j).isSome = true ∧ I.plan.part (I.leaders.get p) = I.plan.part j :=
      ⟨p, hs, hp⟩
    rw [dite_eq_left hex, Option.some.injEq]
    apply get_injective
    exact I.leader_unique (List.get_mem _ _) (List.get_mem _ _)
      ((Classical.choose_spec hex).2.trans hp.symm)

lemma partIdx_isSome {j : Fin k} (hj : (I.plan.part j).isSome = true) :
    ∃ p, partIdx I j = some p := by
  obtain ⟨a₀, ha₀, hpa⟩ := I.exists_leader hj
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp ha₀
  exact ⟨p, partIdx_eq_some.mpr ⟨hj, hpa⟩⟩

lemma partIdx_ne_none {j : Fin k} : partIdx I j ≠ none ↔ (I.plan.part j).isSome = true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
    exact (partIdx_eq_some.mp hp).1
  · intro hj
    obtain ⟨p, hp⟩ := partIdx_isSome hj
    rw [hp]; exact Option.some_ne_none p

lemma leadIdx_get (p : Fin I.leaders.length) : leadIdx I (I.leaders.get p) = some p := by
  unfold leadIdx
  have hex : ∃ p' : Fin I.leaders.length, I.leaders.get p' = I.leaders.get p := ⟨p, rfl⟩
  rw [dite_eq_left hex, Option.some.injEq]
  exact get_injective (Classical.choose_spec hex)

lemma dest_bank (p : Fin I.leaders.length) :
    dest I (.inl (.inr (I.leaders.get p))) = .bank p := by
  simp only [dest, leadIdx_get]

/-- A list without duplicates has exactly one element satisfying `P` when one element does and
any other that does is equal to it. -/
lemma filter_eq_singleton {α : Type} {L : List α} (hL : L.Nodup) {P : α → Bool} {x : α}
    (hx : x ∈ L) (hPx : P x = true) (huniq : ∀ y ∈ L, P y = true → y = x) :
    L.filter P = [x] := by
  have h1 : ∀ y ∈ L.filter P, y = x := fun y hy =>
    huniq y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2
  have h2 : x ∈ L.filter P := List.mem_filter.mpr ⟨hx, hPx⟩
  have h3 : (L.filter P).Nodup := hL.filter P
  rcases hf : L.filter P with _ | ⟨a, t⟩
  · rw [hf] at h2; simp at h2
  · rw [hf] at h1 h3
    have ha : a = x := h1 a List.mem_cons_self
    subst ha
    cases t with
    | nil => rfl
    | cons b t =>
        have hb : b = a := h1 b (List.mem_cons_of_mem _ List.mem_cons_self)
        subst hb
        exact absurd List.mem_cons_self (List.nodup_cons.mp h3).1

/-- The ordered base colors of the setup. -/
lemma ordB_eq (exc : Finset (Fin k)) :
    (K16.mkD I exc).ordB =
      ((DivIn.titleOrder exc).map Sum.inl ++ I.leaders.map Sum.inr).map Sum.inl := rfl

lemma ordB_nodup (exc : Finset (Fin k)) : (K16.mkD I exc).ordB.Nodup :=
  (I.order_nodup exc).map Sum.inl_injective

lemma mem_ordB {exc : Finset (Fin k)} {c : KBase k} (hc : c ∈ (K16.mkD I exc).ordB) :
    (∃ l, c = .inl (.inl l)) ∨ ∃ p : Fin I.leaders.length, c = .inl (.inr (I.leaders.get p)) := by
  rw [ordB_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hc' with h | h
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨l, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp ha
    exact Or.inr ⟨p, rfl⟩

lemma title_mem_ordB (exc : Finset (Fin k)) (l : Fin k) :
    (Sum.inl (Sum.inl l) : KBase k) ∈ (K16.mkD I exc).ordB :=
  List.mem_map_of_mem (I.mem_order_inl exc l)

lemma bank_mem_ordB (exc : Finset (Fin k)) (p : Fin I.leaders.length) :
    (Sum.inl (Sum.inr (I.leaders.get p)) : KBase k) ∈ (K16.mkD I exc).ordB :=
  List.mem_map_of_mem ((I.mem_order_inr exc).mpr (List.get_mem _ _))

/-- The base color sent to a title. -/
lemma filter_title (exc : Finset (Fin k)) (l₀ l : Fin k) :
    (K16.mkD I exc).ordB.filter ((plan I l₀).toDest (.title l)) = [.inl (.inl l)] := by
  refine filter_eq_singleton (ordB_nodup exc) (title_mem_ordB exc l)
    (by simp [RoundedPlan.toDest, plan, dest]) fun y hy hPy => ?_
  rcases mem_ordB hy with ⟨l', rfl⟩ | ⟨p, rfl⟩
  · simp only [RoundedPlan.toDest, plan, dest, decide_eq_true_eq, Dest.title.injEq] at hPy
    rw [hPy]
  · change decide (dest I (.inl (.inr (I.leaders.get p))) = .title l) = true at hPy
    rw [dest_bank] at hPy
    exact absurd hPy (by simp)

/-- The base color sent to a bank. -/
lemma filter_bank (exc : Finset (Fin k)) (l₀ : Fin k) (p : Fin I.leaders.length) :
    (K16.mkD I exc).ordB.filter ((plan I l₀).toDest (.bank p)) =
      [.inl (.inr (I.leaders.get p))] := by
  refine filter_eq_singleton (ordB_nodup exc) (bank_mem_ordB exc p)
    (by
      show decide (dest I (.inl (.inr (I.leaders.get p))) = .bank p) = true
      rw [dest_bank]; simp) fun y hy hPy => ?_
  rcases mem_ordB hy with ⟨l', rfl⟩ | ⟨p', rfl⟩
  · simp only [RoundedPlan.toDest, plan, dest] at hPy
    exact absurd hPy (by simp)
  · change decide (dest I (.inl (.inr (I.leaders.get p'))) = .bank p) = true at hPy
    rw [dest_bank] at hPy
    simp only [decide_eq_true_eq, Dest.bank.injEq] at hPy
    rw [hPy]

lemma filter_length (exc : Finset (Fin k)) (l₀ : Fin k) (d : Dest k (plan I l₀).m) :
    ((K16.mkD I exc).ordB.filter ((plan I l₀).toDest d)).length ≤ 1 := by
  cases d with
  | title l => rw [filter_title]; simp
  | bank p => rw [filter_bank exc l₀ p]; simp

end Route

end Routing

section Margins

open OracleDivSetup OracleDivOutcomes OracleDivK16Setup OracleDivK16Restart

variable {k : ℕ}

namespace Route

variable {I : DivIn k} {v : Fin k → CakeValuation}

/-- The intended value of a title after a restart: its first-attempt rate less the reserve. -/
lemma int_f1_title (hR : I.Recorded v) (hF : I.PlanFacts v) (exc : Finset (Fin k)) (j l : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inl l)) x ∂(v j).measure =
      stepIntegral I.E (I.titleRate l) (v j) -
        K16.kap I (.inl (.inl l)) * (v j).val I.E.toSet := by
  have hlen := K16.segs_pos hF
  have hfun : ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inl l)) x
      ∂(v j).measure = ∫ x in DivisionToolkit.unionSegIco I.E,
        liftK I.E (fun r => I.titleRate l r + -K16.kap I (.inl (.inl l))) x ∂(v j).measure := by
    congr 1
    funext x
    obtain ⟨r, hr⟩ := liftK_eq_at hR.E_valid hlen x
    show liftK I.E (I.titleRate l) x - K16.kap I (.inl (.inl l)) = _
    rw [hr, hr]; ring
  rw [hfun, K16.int_liftK hR, DivIn.stepIntegral_add_const hR.E_valid]
  ring

/-- The intended value of a bank after a restart: `γ₀ v(E)`. -/
lemma int_f1_bank (hR : I.Recorded v) (hF : I.PlanFacts v) (exc : Finset (Fin k)) (j a : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inr a)) x ∂(v j).measure =
      I.γ₀ * (v j).val I.E.toSet := by
  have hlen := K16.segs_pos hF
  have hfun : ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inr a)) x
      ∂(v j).measure = ∫ x in DivisionToolkit.unionSegIco I.E,
        liftK I.E (fun _ => I.γ₀) x ∂(v j).measure := by
    congr 1
    funext x
    show liftK I.E (fun _ => I.γ₀) x - 0 = _
    ring
  rw [hfun, K16.int_liftK hR, stepIntegral_const hR.E_valid]

/-- In bank units, the intended score of a title after a restart is the supported table plus the
balancing share, less the reserve. -/
lemma title_score (hR : I.Recorded v) (hF : I.PlanFacts v) (exc : Finset (Fin k)) {i : Fin k}
    (hi : (I.plan.part i).isSome = true) (l : Fin k) :
    I.preScores i l + ∫ x in DivisionToolkit.unionSegIco I.E,
        (K16.mkD I exc).f₁ (.inl (.inl l)) x ∂(v i).measure =
      (v i).val I.E.toSet * (I.frac.supportedTable i l + I.eqShare) -
        K16.kap I (.inl (.inl l)) * (v i).val I.E.toSet := by
  rw [int_f1_title hR hF exc i l, DivIn.supported_mul hR hF hi l, DivIn.O_inl hR]
  have : stepIntegral I.E (I.titleRate l) (v i) =
      stepIntegral I.E (I.plan.f l) (v i) + I.titleConst l * (v i).val I.E.toSet :=
    DivIn.stepIntegral_add_const hR.E_valid (I.plan.f l) (I.titleConst l) (v i)
  rw [this]
  ring

lemma baseTgt_title (exc : Finset (Fin k)) (l₀ : Fin k) (i l : Fin k) :
    baseTgt v (K16.mkEnv I exc).U (K16.mkD I exc) (plan I l₀) i (.title l) =
      ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inl l)) x ∂(v i).measure := by
  unfold baseTgt
  rw [filter_title]
  simp
  rfl

lemma baseTgt_bank (exc : Finset (Fin k)) (l₀ : Fin k) (i : Fin k)
    (p : Fin I.leaders.length) :
    baseTgt v (K16.mkEnv I exc).U (K16.mkD I exc) (plan I l₀) i (.bank p) =
      ∫ x in DivisionToolkit.unionSegIco I.E, (K16.mkD I exc).f₁ (.inl (.inr (I.leaders.get p))) x
        ∂(v i).measure := by
  unfold baseTgt
  rw [filter_bank exc l₀ p]
  simp
  rfl

/-- `20 γ₀ + η ≤ β / (20 k)`. -/
lemma margin_le (hF : I.PlanFacts v) (hk : 1 ≤ k) :
    20 * I.γ₀ + K16.etaK I ≤ I.plan.beta / (20 * k) := by
  have hγ := DivIn.γ₀_pos hF
  have hΛ0 := K16.lam_pos' k
  have hΛ1 := K16.lam_le_one' k
  have hη : K16.etaK I ≤ I.γ₀ := by
    unfold K16.etaK
    have : K16.lam k ^ 10 ≤ 1 := pow_le_one₀ hΛ0.le hΛ1
    nlinarith
  have hβ := hF.beta_pos
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP := OracleDivSetup.P0_ge k
  have hPpos : 0 < PhysicalDivision.P0 DivisionToolkit.divL0 k := OracleDivSetup.P0_pos k
  have hγeq : I.γ₀ = I.plan.beta / (PhysicalDivision.P0 DivisionToolkit.divL0 k) ^ 3 := rfl
  have hP3 : 420 * (k : ℝ) ≤ (PhysicalDivision.P0 DivisionToolkit.divL0 k) ^ 3 := by
    have h1 : (2000 : ℝ) ≤ PhysicalDivision.P0 DivisionToolkit.divL0 k := by nlinarith
    have h2 : 420 * (k : ℝ) ≤ PhysicalDivision.P0 DivisionToolkit.divL0 k := by nlinarith
    have h3 : (1 : ℝ) ≤ (PhysicalDivision.P0 DivisionToolkit.divL0 k) ^ 2 := by nlinarith
    nlinarith
  have h21 : 21 * I.γ₀ ≤ I.plan.beta / (20 * k) := by
    rw [hγeq, le_div_iff₀ (by positivity)]
    rw [show 21 * (I.plan.beta / PhysicalDivision.P0 DivisionToolkit.divL0 k ^ 3) * (20 * (k : ℝ))
      = I.plan.beta * (420 * k / PhysicalDivision.P0 DivisionToolkit.divL0 k ^ 3) by
        field_simp; ring]
    have : 420 * (k : ℝ) / PhysicalDivision.P0 DivisionToolkit.divL0 k ^ 3 ≤ 1 :=
      (div_le_one (by positivity)).mpr hP3
    nlinarith
  linarith

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}

/-- **The margins of the routing after a restart** (Section B.4). -/
theorem margins (hR : I.Recorded (fun a => V (buyers a)))
    (hF : I.PlanFacts (fun a => V (buyers a))) (hk : 1 ≤ k) (exc : Finset (Fin k))
    (l₀ : Fin k) :
    RestartMargins V buyers I.E I.G I.preScores (K16.mkD I exc) (plan I l₀)
      (baseTgt (fun i => V (buyers i)) (K16.mkEnv I exc).U (K16.mkD I exc) (plan I l₀)) I.γ₀
      (K16.etaK I) := by
  set v : Fin k → CakeValuation := fun a => V (buyers a) with hv
  obtain ⟨hMpm, -, hMnull⟩ := DivIn.M'_facts hR hF hk
  have hγ := DivIn.γ₀_pos hF
  -- the scores of the titles in bank units
  have hT : ∀ i, (I.plan.part i).isSome = true → ∀ l,
      I.preScores i l + baseTgt v (K16.mkEnv I exc).U (K16.mkD I exc) (plan I l₀) i (.title l) =
        (v i).val I.E.toSet * (I.frac.supportedTable i l + I.eqShare) -
          K16.kap I (.inl (.inl l)) * (v i).val I.E.toSet := by
    intro i hi l
    rw [baseTgt_title exc l₀ i l]
    exact title_score hR hF exc hi l
  have hkap : ∀ l l' : Fin k, K16.kap I (.inl (.inl l)) = K16.kap I (.inl (.inl l')) :=
    fun _ _ => rfl
  have hB : ∀ i (p : Fin I.leaders.length),
      baseTgt v (K16.mkEnv I exc).U (K16.mkD I exc) (plan I l₀) i (.bank p) =
        I.γ₀ * (v i).val I.E.toSet := by
    intro i p
    rw [baseTgt_bank exc l₀ i p, int_f1_bank hR hF exc i]
  refine
    { m_pos := ?_
      part_ne := fun p => ⟨I.leaders.get p, partIdx_eq_some.mpr
        ⟨((I.mem_leaders).mp (List.get_mem _ _)).1, rfl⟩⟩
      part_lt := fun p => ?_
      part_pos := fun i => ?_
      pos_iff := fun i => ?_
      M_perf := hMpm
      within := fun i p l hip hl hlp => ?_
      outside := fun i p l hip hl hlp => ?_
      bank_lo := fun i p _ => (hB i p).ge
      bank_hi := fun i p _ => (hB i p).le
      null_fav := fun a b ha hab => ?_ }
  · obtain ⟨a, ha⟩ := DivIn.exists_pos hF
    obtain ⟨a₀, ha₀, -⟩ := I.exists_leader ha
    exact List.length_pos_of_mem ha₀
  · by_contra hall
    push Not at hall
    have hsub : Finset.univ.image I.plan.part ⊆ {I.plan.part (I.leaders.get p)} := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_singleton.mpr (partIdx_eq_some.mp (hall i)).2.symm
    have := Finset.card_le_card hsub
    have := hF.proper
    simp at *
    omega
  · show partIdx I i ≠ none ↔ i ∈ I.posSet
    rw [partIdx_ne_none]
    exact (DivIn.mem_posSet).symm
  · show partIdx I i ≠ none ↔ _
    rw [partIdx_ne_none]
    exact DivIn.pos_iff hF i
  · -- within a part
    have hip' : partIdx I i = some p := hip
    have hlp' : partIdx I (I.M'.symm l) = some p := hlp
    obtain ⟨hi, hpi⟩ := partIdx_eq_some.mp hip'
    obtain ⟨hls, hpl⟩ := partIdx_eq_some.mp hlp'
    have hpart' : I.plan.part (I.M'.symm l) = I.plan.part i := hpl.symm.trans hpi
    rw [DivIn.part_M'_symm hR hF hk] at hpart' hls
    have hst : I.frac.supportedTable i l ≤ I.frac.supportedTable i (I.frac.rematch i) :=
      I.frac.supportedTable_within_le (DivIn.frac_valid hR hF) hi hl hls hpart'
    have hu := (v i).val_nonneg I.E.toSet
    have h1 := hT i hi l
    have h2 := hT i hi (I.M' i)
    rw [hkap (I.M' i) l] at h2
    have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst I.eqShare) hu
    have e : (plan I l₀).M i = I.frac.rematch i := rfl
    rw [e]
    rw [show I.M' i = I.frac.rematch i from rfl] at h2
    linarith
  · -- leaving a part
    have hip' : partIdx I i = some p := hip
    obtain ⟨hi, hpi⟩ := partIdx_eq_some.mp hip'
    have hout : ¬ (I.frac.posTitle l = true ∧ I.frac.titlePart l = I.frac.part i) := by
      rintro ⟨hls, hpart⟩
      apply hlp
      show partIdx I (I.M'.symm l) = some p
      refine partIdx_eq_some.mpr ⟨?_, ?_⟩
      · rw [DivIn.part_M'_symm hR hF hk]; exact hls
      · rw [DivIn.part_M'_symm hR hF hk]; exact hpi.trans hpart.symm
    have hst := I.frac.supportedTable_outside_trail (DivIn.frac_valid hR hF)
      (by rw [Fintype.card_fin]; exact hk) hi hl hout
    rw [Fintype.card_fin] at hst
    have hmar := margin_le hF hk
    have hu := (v i).val_nonneg I.E.toSet
    have h1 := hT i hi l
    have h2 := hT i hi (I.M' i)
    rw [hkap (I.M' i) l] at h2
    have hst' : I.frac.supportedTable i l + (20 * I.γ₀ + K16.etaK I) ≤
        I.frac.supportedTable i (I.frac.rematch i) := by
      have : I.frac.β = I.plan.beta := rfl
      rw [this] at hst
      linarith
    have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst' I.eqShare) hu
    have e : (plan I l₀).M i = I.frac.rematch i := rfl
    rw [e]
    rw [show I.M' i = I.frac.rematch i from rfl] at h2
    nlinarith
  · -- frozen buyers
    have hs : (I.plan.part a).isSome = false := by
      have h : ¬ (partIdx I a ≠ none) := fun h => h ha
      rw [partIdx_ne_none] at h
      simpa using h
    have hnull : (v a).val I.E.toSet = 0 := by
      have h := (DivIn.pos_iff hF a).not.mp (by simp [hs])
      exact le_antisymm (not_lt.mp h) ((v a).val_nonneg _)
    show I.preScores a b ≤ I.preScores a (I.M' a)
    rw [hMnull a hs]
    exact hF.null a b hnull hab

end Route

end Margins

/-! ## Section 7: The restart output and its guarantees

After a successful restart, `OracleDivK16Restart.restart_stage` provides the intermediate division
`res₁`, the largest part with its prescribed plan, the restart's query bound and the sides of the
prescribed plan. We check its hypotheses for the routing of Section 6 and the parameters of
Section B.4, and collect what the recursion needs. -/

section RestartStep

open OracleDivSetup OracleDivOutcomes OracleDivK16Setup OracleDivK16Restart OracleDivFastLift

variable {k : ℕ}

/-- **A proper constant-rate plan on a chart with a segment satisfies `ConstPlan.OK`.** -/
theorem ConstPlan.ok_of_isProperPlan {cp : ConstPlan k} {G : BipOpenGraph (Fin k) (Fin k)}
    {A : Fin k → Fin k → ℝ} {B : Chart} (hB : B.Valid) {v : Fin k → CakeValuation}
    (hseg : 0 < B.segs.length) (h : (cp.toRaw B).IsProperPlan G A v) :
    cp.OK G A (fun i => (v i).val B.toSet) := by
  obtain ⟨P, hP, hprop⟩ := h
  have hf : ∀ l r, P.f l r = cp.rate l := fun l r => by
    have := congrArg RawDivisionPlan.f hP
    exact congrFun (congrFun this l) r
  have hS : P.spare = cp.spare := congrArg RawDivisionPlan.spare hP
  have hβ : P.beta = cp.beta := congrArg RawDivisionPlan.beta hP
  have hM : P.M = cp.M := congrArg RawDivisionPlan.M hP
  have hpart : P.part = cp.part := congrArg RawDivisionPlan.part hP
  have h1 : ∀ i, stepIntegral B 1 (v i) = (v i).val B.toSet := fun i => stepIntegral_one hB (v i)
  have hfi : ∀ l i, stepIntegral B (fun r => (1 : StepFn B) r * P.f l r) (v i) =
      cp.rate l * (v i).val B.toSet := by
    intro l i
    have : (fun r => (1 : StepFn B) r * P.f l r) = fun _ => cp.rate l := by
      funext r; simp [hf]
    rw [this, stepIntegral_const hB]
  have hcard : tauParam (Fintype.card (Fin k)) = tauParam k := by rw [Fintype.card_fin]
  have hfn := P.f_nonneg
  have hcs := P.const_spare ⟨0, hseg⟩
  simp only [hf] at hfn hcs
  refine
    { rate_nonneg := fun l => hfn l ⟨0, hseg⟩
      spare_eq := by rw [← hS]; exact hcs
      beta_pos := hβ ▸ P.beta_pos
      beta_le_spare := by rw [← hβ, ← hS]; exact P.beta_le_spare
      is_matching := hM ▸ P.is_matching
      part_none_iff := fun i => by rw [← hpart, ← h1 i]; exact P.part_none_iff i
      within_shortfall := fun i l hpos hedge hp => by
        have := P.within_shortfall i l (by rw [h1 i]; exact hpos) hedge
          (by rw [hpart, hM]; exact hp)
        rw [hfi, hfi, h1, hβ, hM] at this
        rw [hcard] at this
        exact this
      outside_lead := fun i l hpos hedge hp => by
        have := P.outside_lead i l (by rw [h1 i]; exact hpos) hedge
          (by rw [hpart, hM]; exact hp)
        rw [hfi, hfi, h1, hβ, hM] at this
        exact this
      null_favorite := fun i l hnull hedge => by
        have := (P.null_favorite i l (by rw [h1 i]; exact hnull) hedge).1
        rw [hM] at this
        exact this
      proper := by
        have : P.IsProper := hprop
        unfold WeightedDivisionPlan.IsProper at this
        rw [hpart] at this
        exact this }

/-- A chart whose set has positive value has a segment. -/
lemma segs_pos_of_val {B : Chart} {w : CakeValuation} (h : 0 < w.val B.toSet) :
    0 < B.segs.length := by
  rcases Nat.eq_zero_or_pos B.segs.length with h0 | h0
  · have hnil : B.segs = [] := List.length_eq_zero_iff.mp h0
    have : B.toSet = ∅ := by simp [Chart.toSet, hnil]
    rw [this, w.val_empty] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

/-- **The banks of a rounded layout are pieces of the recorded chart**: their ends are ends of
the chart's pieces. -/
lemma roundedLayout_bank_ends {Color : Type} (E : Chart) (G : BipOpenGraph (Fin k) (Fin k))
    (pre : Fin k → Fin k → ℝ) (R : RoundedPlan k Color)
    (L : List (PhysicalDivision.RPiece k Color)) (p : Fin R.m) :
    ∀ s ∈ ((roundedLayout E G pre R L).bank p).segs,
      s.a ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∧
        s.b ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) := by
  intro s hs
  change s ∈ (sortPairs (ownedPairs L (R.toDest (.bank p)))).map Prod.fst at hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  have hq' : q ∈ ownedPairs L (R.toDest (.bank p)) :=
    (List.perm_insertionSort _ _).mem_iff.mp hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
  have hxL : x.1 ∈ PhysicalDivision.geo L :=
    List.mem_map_of_mem (List.mem_filter.mp hx).1
  exact ⟨lo_mem_pieceListEnds hxL, hi_mem_pieceListEnds hxL⟩

/-- `⌈k^{0.95}⌉ ≤ 2 ⌈k_C^{0.95}⌉` when `k ≤ 2 k_C`. -/
lemma thrK_le_two_mul {k kC : ℕ} (h : k ≤ 2 * kC) : thrK k ≤ 2 * thrK kC := by
  show ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊ ≤ 2 * ⌈(kC : ℝ) ^ (0.95 : ℝ)⌉₊
  rw [Nat.ceil_le]
  push_cast
  have hk : (k : ℝ) ≤ 2 * (kC : ℝ) := by exact_mod_cast h
  have h1 : (k : ℝ) ^ (0.95 : ℝ) ≤ (2 * (kC : ℝ)) ^ (0.95 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hk (by norm_num)
  have h2 : (2 * (kC : ℝ)) ^ (0.95 : ℝ) = (2 : ℝ) ^ (0.95 : ℝ) * (kC : ℝ) ^ (0.95 : ℝ) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ (0.95 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (0.95 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : (kC : ℝ) ^ (0.95 : ℝ) ≤ (⌈(kC : ℝ) ^ (0.95 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h5 : 0 ≤ (kC : ℝ) ^ (0.95 : ℝ) := by positivity
  nlinarith

/-- `Λ P₀^{32} ≤ 1 / P₀`. -/
lemma lam_mul_P32_le (k : ℕ) :
    K16.lam k * PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^ 32 ≤
      (PhysicalDivision.P0 DivisionToolkitV2.divL0 k)⁻¹ := by
  have hL : DivisionToolkitV2.divL0 = 1000 := rfl
  rw [hL]
  set P := PhysicalDivision.P0 1000 k with hP
  have hP1 : 1 ≤ P := by
    have := OracleDivK16Setup.P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  set x := P⁻¹ with hx
  have hx0 : 0 ≤ x := inv_nonneg.mpr (by linarith)
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hxP : x * P = 1 := inv_mul_cancel₀ (by linarith)
  have h1 : K16.lam k = x ^ 20970 * x ^ 32 := by
    rw [K16.lam_eq]; unfold PhysicalDivision.Lam; rw [OracleDivK16Setup.divD0_eq, ← pow_add]
  rw [h1, mul_assoc, ← mul_pow, hxP, one_pow, mul_one]
  calc x ^ 20970 ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
    _ = x := pow_one x

/-- **The parameters of Section B.4 after a restart**: the accuracies `σ e_o ≤ η` and
`σ e_f ≤ δ ≤ η`, the separations of the options, `Λ = Λ(1000, D₀, k)`, `η = Λ^{10} γ₀`, and
`Λ η < d`. -/
lemma restart_params {I : DivIn k} {v : Fin k → CakeValuation} (hF : I.PlanFacts v) (hk : 1 ≤ k)
    (exc : Finset (Fin k)) :
    ((1 : ℕ) : ℝ) * (((K16.mkEnv I exc).σ : ℝ) * (K16.mkD I exc).eO) ≤ K16.etaK I ∧
    ((K16.mkEnv I exc).σ : ℝ) * (K16.mkD I exc).eF ≤ K16.deltaK I ∧
    0 ≤ K16.deltaK I ∧ K16.deltaK I ≤ K16.etaK I ∧
    4 * K16.deltaK I < 3 * (K16.mkD I exc).Λ * (K16.mkD I exc).d / 8 ∧
    (K16.mkD I exc).Λ * (K16.mkD I exc).d / 8 ≤ K16.etaK I ∧
    (K16.mkD I exc).Λ = PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ∧
    K16.etaK I = (K16.mkD I exc).Λ ^ 10 * I.γ₀ ∧
    (K16.mkD I exc).Λ * K16.etaK I < (K16.mkD I exc).d := by
  have hη := K16.etaK_pos (I := I) hF
  have hΛ := K16.lam_pos' k
  have hΛ1 := K16.lam_le_one' k
  have hσpos : (0 : ℝ) < (K16.sigK k : ℝ) := by
    have := K16.sigK_pos (k := k) hk; exact_mod_cast (show 0 < K16.sigK k by omega)
  have hd0 : 0 ≤ K16.deltaK I := by
    unfold K16.deltaK; have := hη.le; positivity
  have hPL1 : 1 ≤ PhysicalDivision.P0 DivisionToolkitV2.divL0 k := by
    have := OracleDivK16Setup.P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show 1 ≤ PhysicalDivision.P0 1000 k; linarith
  set P := PhysicalDivision.P0 DivisionToolkitV2.divL0 k with hPdef
  have hd : (K16.mkD I exc).d = K16.etaK I / P ^ 32 := rfl
  have hA := K16.lam4_mul_P32_le k
  rw [← hPdef] at hA
  have hP32 : 1 ≤ P ^ 32 := one_le_pow₀ hPL1
  have hx : P⁻¹ ≤ 1 / 2000 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := OracleDivK16Setup.P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show (2000 : ℝ) ≤ PhysicalDivision.P0 1000 k; linarith
  refine ⟨?_, ?_, hd0, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · show ((1 : ℕ) : ℝ) * ((K16.sigK k : ℝ) * (K16.etaK I / (K16.sigK k : ℝ))) ≤ K16.etaK I
    rw [Nat.cast_one, one_mul, mul_div_cancel₀ _ hσpos.ne']
  · show (K16.sigK k : ℝ) * (K16.deltaK I / (K16.sigK k : ℝ)) ≤ K16.deltaK I
    rw [mul_div_cancel₀ _ hσpos.ne']
  · unfold K16.deltaK
    have : K16.lam k ^ 5 ≤ 1 := pow_le_one₀ hΛ.le hΛ1
    nlinarith
  · show 4 * K16.deltaK I < 3 * K16.lam k * (K16.mkD I exc).d / 8
    rw [hd]
    unfold K16.deltaK
    have hLη : 0 < K16.lam k * K16.etaK I := mul_pos hΛ hη
    have key : 32 * (K16.lam k ^ 4 * P ^ 32) * (K16.lam k * K16.etaK I) <
        3 * (K16.lam k * K16.etaK I) := by
      have : K16.lam k ^ 4 * P ^ 32 ≤ 1 / 2000 := hA.trans hx
      nlinarith
    rw [show 3 * K16.lam k * (K16.etaK I / P ^ 32) / 8 =
      3 * (K16.lam k * K16.etaK I) / (8 * P ^ 32) by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · show K16.lam k * (K16.mkD I exc).d / 8 ≤ K16.etaK I
    rw [hd]
    have h1 : K16.etaK I / P ^ 32 ≤ K16.etaK I := div_le_self hη.le hP32
    have h2 : K16.lam k * (K16.etaK I / P ^ 32) ≤ K16.etaK I / P ^ 32 := by
      have := div_nonneg hη.le (by positivity : (0 : ℝ) ≤ P ^ 32)
      nlinarith
    have h3 : 0 ≤ K16.lam k * (K16.etaK I / P ^ 32) := mul_nonneg hΛ.le (by positivity)
    linarith
  · show K16.lam k = _
    rw [K16.lam_eq]
  · show K16.lam k * K16.etaK I < K16.etaK I / P ^ 32
    have hB := lam_mul_P32_le k
    rw [← hPdef] at hB
    have hlt : K16.lam k * P ^ 32 < 1 := lt_of_le_of_lt (hB.trans hx) (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-- The prescribed plan of the largest child as a constant-rate plan. -/
noncomputable def cpOf {Base : Type} [DecidableEq Base] (RI : RestartIn k Base) (p₀ : Fin RI.R.m) :
    ConstPlan (RI.res.child (RI.cidx p₀)).k_sub :=
  ⟨RI.childRate p₀, (RI.childPlan p₀).spare, (RI.childPlan p₀).beta, (RI.childPlan p₀).M,
    (RI.childPlan p₀).part⟩

lemma cpOf_toRaw {Base : Type} [DecidableEq Base] (RI : RestartIn k Base) (p₀ : Fin RI.R.m) :
    (cpOf RI p₀).toRaw (RI.res.child (RI.cidx p₀)).bank = RI.childPlan p₀ := rfl

/-- The restart input built from a successful restart. -/
noncomputable def restartInK (I : DivIn k) (exc : Finset (Fin k)) (l₀ : Fin k)
    (w : RestartWitness k I.posSet.card) : RestartIn k (KBase k) :=
  restartIn I.E I.G I.preScores (K16.mkD I exc) (Route.plan I l₀) w.st w.s1 w.Q w.c₀
    (K16.etaK I) (K16.deltaK I) I.γ₀

/-- **The output of a successful restart**: the intermediate division, the largest part and its
prescribed plan. -/
noncomputable def restartOut (I : DivIn k) (exc : Finset (Fin k)) (l₀ : Fin k)
    (w : RestartWitness k I.posSet.card) : StepOut k :=
  if h : ∃ p₀ : Fin (Route.plan I l₀).m,
      Finset.univ.filter (fun i => (Route.plan I l₀).part i = some p₀) = (K16.mkD I exc).C then
    .restart (restartInK I exc l₀ w).res ((restartInK I exc l₀ w).cidx (Classical.choose h))
      (cpOf (restartInK I exc l₀ w) (Classical.choose h))
  else .done (dummyRes k)

end RestartStep

/-! ## Section 8: One `k ≥ 16` step -/

section K16Step

open OracleDivSetup OracleDivOutcomes OracleDivK16Setup OracleDivK16Restart OracleDivFastLift

variable {k : ℕ}

/-- The constant of a `k ≥ 16` step. -/
noncomputable def C16 : ℕ :=
  6 + 2 * C_div_k16 + 54 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0

/-- **A finished attempt finishes the step.** -/
theorem done_post {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : DivIn k}
    {exc : Finset (Fin k)} {res : PhysicalDivisionResult k} {m : ℕ}
    (hK : K16.K16Post I exc V buyers (.done res) m)
    (hE : K16EndsPost I exc V buyers (.done res) m) (hX : XPost I exc (.done res) m) :
    DonePost C16 V buyers I.E I.G I.preScores I.plan.part res m := by
  obtain ⟨hval, -⟩ := hK
  obtain ⟨hsem, e, he, hm⟩ := OracleDivAtoms.valid_iff.mp hval
  obtain ⟨e', he', hends⟩ := k16_endsCost_costOK hE
  have hC1 : C_div_k16 ≤ C16 := by unfold C16; omega
  have hC2 : 2 * C_div_k16 ≤ C16 := by unfold C16; omega
  refine ⟨hsem, fun x hs ht => (hX x hs ht).trans (Nat.mul_le_mul_right _ (by unfold C16; omega)),
    max e e', ?_, ?_, ?_⟩
  · rcases max_cases e e' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  · unfold costTerm supK
    have h1 : k * e ≤ k * max e e' := Nat.mul_le_mul_left _ (le_max_left _ _)
    calc m ≤ C_div_k16 * (k ^ 2 * (1 + (k - Finset.univ.sup fun c => (res.child c).k_sub)) +
          k * e) := hm
      _ ≤ C16 * (k ^ 2 * (1 + (k - Finset.univ.sup fun c => (res.child c).k_sub)) +
          k * max e e') := Nat.mul_le_mul hC1 (by omega)
  · unfold costTerm supK
    have h1 : k * e' ≤ k * max e e' := Nat.mul_le_mul_left _ (le_max_right _ _)
    calc endsCost I.E res ≤ 2 * C_div_k16 * (k ^ 2 * (1 + (k - Finset.univ.sup fun c =>
          (res.child c).k_sub)) + k * e') := hends
      _ ≤ C16 * (k ^ 2 * (1 + (k - Finset.univ.sup fun c => (res.child c).k_sub)) +
          k * max e e') := Nat.mul_le_mul hC2 (by omega)

/-- **A successful restart with a chosen largest part** gives the restart clauses of
`StepPost`. -/
theorem restart_post_of {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {I : DivIn k} {exc : Finset (Fin k)}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (l₀ : Fin k) (w : RestartWitness k I.posSet.card) {m : ℕ}
    (hK : K16.K16Post I exc V buyers (.restart w) m) (hX : XPost I exc (.restart w) m)
    {p₀ : Fin (Route.plan I l₀).m}
    (hp₀ : Finset.univ.filter (fun i => (Route.plan I l₀).part i = some p₀) =
      (K16.mkD I exc).C) :
    StepPost C16 V buyers I.E I.G I.preScores I.plan.part
      (.restart (restartInK I exc l₀ w).res ((restartInK I exc l₀ w).cidx p₀)
        (cpOf (restartInK I exc l₀ w) p₀)) m := by
  obtain ⟨H, hpost, hopt, -, hm⟩ := hK
  have hk1 : 1 ≤ k := by omega
  have hMarg := Route.margins (V := V) (buyers := buyers) hR hF hk1 exc l₀
  obtain ⟨hηacc, hδacc, hδ0, hδη, hpsep, hpg, hΛ, hη, hd⟩ := restart_params hF hk1 exc
  have hγ := DivIn.γ₀_pos hF
  have hcount := Route.filter_length (I := I) exc l₀
  have hstage := restart_stage H hpost hopt hR.E_valid rfl (Route.plan I l₀) hcount le_rfl
    hηacc hδacc hδ0 hδη hpsep hpg hγ hΛ hη hd hMarg hp₀ (by omega)
    (σ₀ := DivisionToolkitV2.divSigma0) (κ₀ := DivisionToolkitV2.divKappa0) le_rfl le_rfl hm 84 4
  obtain ⟨hsem, hedges, hflat, hnull, hkC, hhalf, hm₁, -, hproper, -, -, -, -, hsides⟩ := hstage
  have H' := restartHyp_of_controller H hpost hopt hR.E_valid rfl (Route.plan I l₀) hcount
    le_rfl hηacc hδacc hδ0 hδη hpsep hpg hγ hΛ hη hd hMarg
  have hCL : LargestPart (restartInK I exc l₀ w) p₀ := largestPart_of_controller hpost hopt hp₀
  have hRF := hpost.2.2.2.2.2 w.Q w.c₀ hopt
  set RI := restartInK I exc l₀ w with hRI
  have hsem : OracleDivAtoms.SemValid V buyers I.E I.G I.preScores RI.res := hsem
  have hedges : 0 + ∑ c : Fin RI.res.numChildren, (RI.res.child c).G.numEdges ≤ I.G.numEdges :=
    hedges
  have hflat : OracleDivAtoms.FlatMargin V buyers I.G I.preScores RI.res (RI.cidx p₀) := hflat
  have hnull : ∀ a' : Fin (RI.res.child (RI.cidx p₀)).k_sub,
      (V (buyers ((RI.res.child (RI.cidx p₀)).buyers a'))).val
          (RI.res.child (RI.cidx p₀)).bank.toSet = 0 →
        (V (buyers ((RI.res.child (RI.cidx p₀)).buyers a'))).val I.E.toSet = 0 := hnull
  have hkC : (RI.res.child (RI.cidx p₀)).k_sub = (K16.mkD I exc).C.card := hkC
  have hhalf : k < 2 * (RI.res.child (RI.cidx p₀)).k_sub := hhalf
  have hm₁ : m ≤ 18 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 *
      (k ^ 2 * (1 + (k - (RI.res.child (RI.cidx p₀)).k_sub)) + k ^ 2 * w.st.des.card) := hm₁
  have hproper : (RI.childPlan p₀).IsProperPlan (RI.res.child (RI.cidx p₀)).G
      (RI.res.child (RI.cidx p₀)).scores
      (fun a' => V (((RI.res.child (RI.cidx p₀)).buyers.trans buyers) a')) := hproper
  have hsides : ∀ x : Option ℕ, w.st.des.card < 3 * ((RI.res.child (RI.cidx p₀)).k_sub -
      (Finset.univ.filter fun a' => (RI.childPlan p₀).part a' = x).card) := hsides
  have hspare : 3 / 4 ≤ (RI.childPlan p₀).spare := H'.childPlan_spare_ge hCL
  have hbpos : ∀ a', 0 < (V (buyers ((RI.res.child (RI.cidx p₀)).buyers a'))).val
      (RI.res.child (RI.cidx p₀)).bank.toSet := H'.child_bank_pos p₀
  set t := w.st.des.card with ht
  have hkC1 : 1 ≤ (RI.res.child (RI.cidx p₀)).k_sub := (hsem.ksub (RI.cidx p₀)).1
  -- the largest part is a part of the plan
  have hsplit : ∀ x : ℕ, SplitOK x I.plan.part → x ≤ k - (RI.res.child (RI.cidx p₀)).k_sub := by
    intro x hx
    rw [hkC]
    obtain ⟨a, ha, hal, -⟩ := K16.bigLeader_spec hF
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((I.mem_leaders).mp hal).1
    have hC : (K16.mkD I exc).C = Finset.univ.filter fun i => I.plan.part i = some q := by
      show K16.bigC I = _
      unfold K16.bigC
      rw [ha]
      show I.members a = _
      unfold DivIn.members
      rw [hq]
    have := hx q
    rw [hC]
    omega
  -- the child's bank has a segment
  have hseg : 0 < (RI.res.child (RI.cidx p₀)).bank.segs.length :=
    segs_pos_of_val (hbpos ⟨0, hkC1⟩)
  -- the inherited charge
  have hthr2 : thrK k ≤ 2 * thrK (RI.res.child (RI.cidx p₀)).k_sub := thrK_le_two_mul (by omega)
  have hdes : t < thrK k := hRF.des_thr
  -- new ends of the intermediate division
  obtain ⟨nb, hnb, -, hnbk⟩ := hX
  have hN : ∀ c, EndsIn I.E nb (RI.res.child c).bank := by
    intro c
    refine endsIn_of_ends (X := DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo w.s1.chart))
      ?_ (roundedLayout_bank_ends RI.E RI.G_div RI.preScores RI.plan RI.L c)
    intro x hx
    rcases Finset.mem_union.mp (hnb hx) with h0 | h1
    · exact Finset.mem_union_left _ (initK_ends h0)
    · exact Finset.mem_union_right _ h1
  have hends : endsCost I.E RI.res ≤ k * nb.card :=
    (endsCost_le_resNewEnds hsem.buyers_disj).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card (resNewEnds_subset hN)))
  have hσκ : 54 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 ≤ C16 := by
    unfold C16; omega
  have hmC : m ≤ C16 * (k ^ 2 * (1 + (k - (RI.res.child (RI.cidx p₀)).k_sub)) + k ^ 2 * ((t + 2) / 3) +
      k * 0) := by
    have ht3 : t ≤ 3 * ((t + 2) / 3) := by omega
    have h1 : k ^ 2 * t ≤ 3 * (k ^ 2 * ((t + 2) / 3)) := by
      calc k ^ 2 * t ≤ k ^ 2 * (3 * ((t + 2) / 3)) := Nat.mul_le_mul_left _ ht3
        _ = 3 * (k ^ 2 * ((t + 2) / 3)) := by ring
    set X := k ^ 2 * (1 + (k - (RI.res.child (RI.cidx p₀)).k_sub))
    set Y := k ^ 2 * ((t + 2) / 3)
    have h2 : 18 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + k ^ 2 * t) ≤
        54 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + Y) := by
      have : X + k ^ 2 * t ≤ 3 * (X + Y) := by omega
      calc 18 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + k ^ 2 * t)
          ≤ 18 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (3 * (X + Y)) :=
            Nat.mul_le_mul_left _ this
        _ = 54 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + Y) := by ring
    calc m ≤ 18 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + k ^ 2 * t) :=
          hm₁
      _ ≤ 54 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 * (X + Y) := h2
      _ ≤ C16 * (X + Y + k * 0) := by
          rw [mul_zero, add_zero]; exact Nat.mul_le_mul_right _ hσκ
  refine ⟨hsem, hflat, hnull, hhalf, hsplit, ?_, ?_, ?_, (t + 2) / 3, 0, ?_, ?_, hedges, hmC,
    hends.trans (hnbk.trans hmC)⟩
  · exact ConstPlan.ok_of_isProperPlan (v := fun a' => V (((RI.res.child (RI.cidx p₀)).buyers.trans buyers) a'))
      (hsem.banks_valid (RI.cidx p₀)) hseg hproper
  · show PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ^ 15 ≤ K16.lam k ^ 15
    rw [K16.lam_eq]
  · show 1 / 2 ≤ (RI.childPlan p₀).spare
    linarith
  · intro q
    have := hsides (some q)
    show (t + 2) / 3 + (Finset.univ.filter fun a' => (RI.childPlan p₀).part a' = some q).card ≤
      (RI.res.child (RI.cidx p₀)).k_sub
    omega
  · show (t + 2) / 3 ≤ thrK (RI.res.child (RI.cidx p₀)).k_sub
    have hT : 1 ≤ thrK (RI.res.child (RI.cidx p₀)).k_sub := by omega
    omega

/-- **A successful restart gives the restart clauses of `StepPost`.** -/
theorem restart_post {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {I : DivIn k} {exc : Finset (Fin k)}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (l₀ : Fin k) (w : RestartWitness k I.posSet.card) {m : ℕ}
    (hK : K16.K16Post I exc V buyers (.restart w) m) (hX : XPost I exc (.restart w) m) :
    StepPost C16 V buyers I.E I.G I.preScores I.plan.part (restartOut I exc l₀ w) m := by
  obtain ⟨a, ha, hal, -⟩ := K16.bigLeader_spec hF
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hal
  have hex : ∃ p₀ : Fin (Route.plan I l₀).m,
      Finset.univ.filter (fun i => (Route.plan I l₀).part i = some p₀) = (K16.mkD I exc).C := by
    refine ⟨q, ?_⟩
    show _ = K16.bigC I
    unfold K16.bigC
    rw [ha]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show Route.partIdx I i = some q ↔ i ∈ I.members (I.leaders.get q)
    rw [Route.partIdx_eq_some]
    unfold DivIn.members
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · intro h
      refine ⟨?_, h.symm⟩
      rw [h]; exact ((I.mem_leaders).mp hal).1
  unfold restartOut
  rw [dite_eq_left hex]
  exact restart_post_of hR hF hk16 l₀ w hK hX (Classical.choose_spec hex)

/-- Turn an attempt outcome into a step outcome. -/
noncomputable def stepOf (I : DivIn k) (exc : Finset (Fin k)) :
    K16StepOutcome k I.posSet.card → StepOut k
  | .done res => .done res
  | .restart w => if hk : 0 < k then restartOut I exc ⟨0, hk⟩ w else .done (dummyRes k)

/-- **One `k ≥ 16` step** (Section B.4) on a coalesced bank. -/
noncomputable def stepRun {n : ℕ} (buyers : Fin k ↪ Fin n) (E : Chart) (bvals : Fin k → List ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ) (acct : UnspentAccount k E)
    (plan : RawDivisionPlan k E) : RWTree n (StepOut k) :=
  (runK16Attempt buyers E bvals G pre acct plan).map
    (stepOf (k16Input E bvals G pre acct plan) (k16Exc (k16Input E bvals G pre acct plan)))

/-- **Specification of one `k ≥ 16` step.** -/
theorem stepRun_spec16 {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk16 : 16 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : InternalPlanHyp E G pre acct plan (fun a => V (buyers a))) :
    SpecDep V (StepPost C16 V buyers E G pre plan.part)
      (stepRun buyers E bvals G pre acct plan) := by
  set I := k16Input E bvals G pre acct plan with hI
  have hR : I.Recorded (fun a => V (buyers a)) := ⟨hE, hbvals⟩
  have hF : I.PlanFacts (fun a => V (buyers a)) := DivIn.planFacts hR hint.proper
  refine (attempt_spec V buyers E bvals G pre acct plan hk16 hE hbvals hint).map ?_
  rintro r m ⟨⟨hK, hEnds⟩, hX⟩
  cases r with
  | done res => exact done_post hK hEnds hX
  | restart w =>
      have hk : 0 < k := by omega
      show StepPost C16 V buyers I.E I.G I.preScores I.plan.part
        (if hk : 0 < k then restartOut I (k16Exc I) ⟨0, hk⟩ w else .done (dummyRes k)) m
      rw [dite_eq_left hk]
      exact restart_post hR hF hk16 ⟨0, hk⟩ w hK hX

end K16Step

/-! ## Section 9: The two steps with one constant -/

section Steps

/-- The constant of one step. -/
noncomputable def C_step : ℕ := C16 + Csmall

lemma donePost_mono {C C' n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {E : Chart} {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ}
    {part : Fin k → Option ℕ} {res : PhysicalDivisionResult k} {m : ℕ} (hCC : C ≤ C')
    (h : DonePost C V buyers E G pre part res m) : DonePost C' V buyers E G pre part res m := by
  obtain ⟨hsem, hx, e, he, hm, hq⟩ := h
  exact ⟨hsem, fun x hs ht => (hx x hs ht).trans (Nat.mul_le_mul_right _ hCC), e, he,
    hm.trans (Nat.mul_le_mul_right _ hCC), hq.trans (Nat.mul_le_mul_right _ hCC)⟩

lemma stepPost_mono {C C' n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {E : Chart} {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ}
    {part : Fin k → Option ℕ} {o : StepOut k} {m : ℕ} (hCC : C ≤ C')
    (h : StepPost C V buyers E G pre part o m) : StepPost C' V buyers E G pre part o m := by
  cases o with
  | done res => exact donePost_mono hCC h
  | restart res₁ c₀ cp =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, xC, e₁, h9, h10, h11, hm, hq⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, xC, e₁, h9, h10, h11,
        hm.trans (Nat.mul_le_mul_right _ hCC), hq.trans (Nat.mul_le_mul_right _ hCC)⟩

/-- **The bounded-population step** with the common constant. -/
theorem smallRun_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk2 : 2 ≤ k) (hk16 : k < 16) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : OracleDivK16Setup.InternalPlanHyp E G pre acct plan (fun a => V (buyers a))) :
    SpecDep V (DonePost C_step V buyers E G pre plan.part)
      (smallRun buyers E bvals G pre acct plan) :=
  (smallRun_spec0 V buyers E bvals G pre acct plan hk2 hk16 hE hbvals hint).mono
    fun _ _ h => donePost_mono (by unfold C_step; omega) h

/-- **The `k ≥ 16` step** with the common constant. -/
theorem stepRun_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk16 : 16 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : OracleDivK16Setup.InternalPlanHyp E G pre acct plan (fun a => V (buyers a))) :
    SpecDep V (StepPost C_step V buyers E G pre plan.part)
      (stepRun buyers E bvals G pre acct plan) :=
  (stepRun_spec16 V buyers E bvals G pre acct plan hk16 hE hbvals hint).mono
    fun _ _ h => stepPost_mono (by unfold C_step; omega) h

end Steps
/-! ## Section 10: The physical recursion invariant, coalescing, and lifting -/

section Physical

/-- **The recursion invariant on a physical bank**: a valid account, a quantitative proper plan
with margin exponent `b_rec`, at most `2 H + 4` exceptional titles and at most
`(1000 (k + 2))^{10}` logical atoms, and the two clauses of `RecPlanInv`. -/
structure RecInv {k : ℕ} (B : Chart)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k B) (plan : RawDivisionPlan k B)
    (v : Fin k → CakeValuation) : Prop where
  acct_valid : acct.Valid 84 4 G_div preScores v
  quant : plan.IsQuantProperPlan bRec 4 10 acct.refund G_div preScores v
  inv : RecPlanInv plan

/-- **Coalescing a physical bank** gives the hypothesis of one step on the coalesced bank, with
the valuations restricted to `B`. -/
theorem coreInv_of_recInv {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} (hB : B.Valid) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ}
    {acct : UnspentAccount k B} {plan : RawDivisionPlan k B}
    (h : RecInv B G pre acct plan (fun a => V (buyers a))) :
    (OracleDivAtoms.atomBank acct plan).Valid ∧
    B.toSet ⊆ (OracleDivAtoms.atomBank acct plan).toSet ∧
    (∀ a, OracleDivAtoms.atomBvals acct plan bvals a =
      (OracleDivAtoms.atomBank acct plan).segs.map
        (fun s => (OracleDivAtoms.restrictToChart (V (buyers a)) B).val (Set.Icc s.a s.b))) ∧
    OracleDivK16Setup.InternalPlanHyp (OracleDivAtoms.atomBank acct plan) G pre
      (OracleDivAtoms.atomAcct acct plan) (OracleDivAtoms.atomPlan acct plan)
      (fun a => OracleDivAtoms.restrictToChart (V (buyers a)) B) := by
  obtain ⟨hEv, hlen, hsub, -, hEbv, hacctE, hplanE⟩ :=
    OracleDivAtoms.coalesceLogicalAtoms_spec hB hbvals h.acct_valid h.quant
  exact ⟨hEv, hsub, hEbv, ⟨hacctE, hplanE.1, hplanE.2.2.1, hlen.trans h.quant.2.2.2, h.inv.1,
    h.inv.2⟩⟩

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ}

/-- `FlatMargin` passes from the coalesced bank to the lifted division. -/
lemma flatMargin_lift {res : PhysicalDivisionResult k} {c₀ : Fin res.numChildren}
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ)
    (h : OracleDivAtoms.FlatMargin (fun a => OracleDivAtoms.restrictToChart (V (buyers a)) B)
      (Function.Embedding.refl (Fin k)) G pre res c₀) :
    OracleDivAtoms.FlatMargin V buyers G pre (OracleDivAtoms.liftResultWith B res vals) c₀ := by
  have hd := fun a b => OracleDivAtoms.divScoresOf_lift (V := V) (buyers := buyers) (B := B)
    (preScores := pre) res vals a b
  have hv := fun a (X : Chart) => OracleDivAtoms.val_restrict_eq_phys (V (buyers a)) B X
  intro a' b hG hnot
  obtain ⟨h1, h2⟩ := h a' b hG hnot
  refine ⟨fun c hc => ?_, fun hc => ?_⟩
  · have := h1 c hc
    simp only [Function.Embedding.refl_apply] at this
    rw [hd, hd, hv, hv] at this
    exact this
  · have := h2 hc
    simp only [Function.Embedding.refl_apply] at this
    rw [hd, hd, hv] at this
    exact this

/-- The null clause of a restart passes from the coalesced bank to the lifted division. -/
lemma null_lift {E : Chart} (hsub : B.toSet ⊆ E.toSet) {res : PhysicalDivisionResult k}
    {c₀ : Fin res.numChildren}
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ)
    (h : ∀ a' : Fin (res.child c₀).k_sub,
      (OracleDivAtoms.restrictToChart (V (buyers ((res.child c₀).buyers a'))) B).val
          (res.child c₀).bank.toSet = 0 →
      (OracleDivAtoms.restrictToChart (V (buyers ((res.child c₀).buyers a'))) B).val
          E.toSet = 0) :
    ∀ a' : Fin ((OracleDivAtoms.liftResultWith B res vals).child c₀).k_sub,
      (V (buyers (((OracleDivAtoms.liftResultWith B res vals).child c₀).buyers a'))).val
          ((OracleDivAtoms.liftResultWith B res vals).child c₀).bank.toSet = 0 →
      (V (buyers (((OracleDivAtoms.liftResultWith B res vals).child c₀).buyers a'))).val
          B.toSet = 0 := by
  intro a' h0
  have h0' : (OracleDivAtoms.restrictToChart (V (buyers ((res.child c₀).buyers a'))) B).val
      (res.child c₀).bank.toSet = 0 := by
    rw [OracleDivAtoms.val_restrict_eq_phys]; exact h0
  have := h a' h0'
  rw [OracleDivAtoms.restrictToChart_val, Set.inter_eq_right.mpr hsub] at this
  exact this

/-- Two different children of a valid division together have at most `k` buyers. -/
lemma ksub_add_le {res : PhysicalDivisionResult k}
    (h : OracleDivAtoms.SemValid V buyers B G pre res) {c c₀ : Fin res.numChildren}
    (hne : c ≠ c₀) : (res.child c).k_sub + (res.child c₀).k_sub ≤ k := by
  have hd := h.buyers_disj hne
  have hdf : Disjoint (Finset.univ.map (res.child c).buyers)
      (Finset.univ.map (res.child c₀).buyers) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨y, hy⟩
  have := Finset.card_le_univ
    (Finset.univ.map (res.child c).buyers ∪ Finset.univ.map (res.child c₀).buyers)
  rw [Finset.card_union_of_disjoint hdf, Finset.card_map, Finset.card_map, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  exact this

/-- The children other than `c₀` have at most `k - k_{c₀}` buyers each. -/
lemma sup_erase_add_le {res : PhysicalDivisionResult k}
    (h : OracleDivAtoms.SemValid V buyers B G pre res) (c₀ : Fin res.numChildren) :
    (Finset.univ.erase c₀).sup (fun c => (res.child c).k_sub) + (res.child c₀).k_sub ≤ k := by
  have hle : (Finset.univ.erase c₀).sup (fun c => (res.child c).k_sub) ≤
      k - (res.child c₀).k_sub := by
    refine Finset.sup_le fun c hc => ?_
    have := ksub_add_le h (Finset.ne_of_mem_erase hc)
    omega
  have := (h.ksub c₀).2
  omega

lemma supK_le_of_semValid {res : PhysicalDivisionResult k}
    (h : OracleDivAtoms.SemValid V buyers B G pre res) : supK res ≤ k :=
  Finset.sup_le fun c _ => (h.ksub c).2.le

end Physical

/-! ### The cost inequalities -/

section Arith

/-- **The cost of a finished division**: simulating the step (`3` queries per query) and reading
its new ends cost `4 C_s` times the cost term, and the inherited charge `D k² x` is paid by the
`x / C_s` buyers outside the largest child. -/
lemma done_arith {k M x e m₀ m₁ q Cs D C : ℕ}
    (hm₁ : m₁ ≤ 3 * m₀) (hm₀ : m₀ ≤ Cs * (k ^ 2 * (1 + (k - M)) + k * e))
    (hq : q ≤ Cs * (k ^ 2 * (1 + (k - M)) + k * e)) (hx : x ≤ Cs * (k - M))
    (hC : 4 * Cs + D * Cs ≤ C) :
    m₁ + q + D * k ^ 2 * x ≤ C * (k ^ 2 * (1 + (k - M)) + k * e) := by
  set T := k ^ 2 * (1 + (k - M)) + k * e with hT
  have h1 : D * k ^ 2 * x ≤ D * Cs * T := by
    have : k ^ 2 * x ≤ Cs * T := by
      calc k ^ 2 * x ≤ k ^ 2 * (Cs * (k - M)) := Nat.mul_le_mul_left _ hx
        _ = Cs * (k ^ 2 * (k - M)) := by ring
        _ ≤ Cs * T := Nat.mul_le_mul_left _ (by rw [hT]; nlinarith)
    calc D * k ^ 2 * x = D * (k ^ 2 * x) := by ring
      _ ≤ D * (Cs * T) := Nat.mul_le_mul_left _ this
      _ = D * Cs * T := by ring
  have h2 : (4 * Cs + D * Cs) * T ≤ C * T := Nat.mul_le_mul_right _ hC
  nlinarith

/-- **The cost of a restart and its child** (Section B.5): the step's work
`O(k² (1 + (k - k_C)) + k² x_C + k e₁)`, the child's division, and the inherited charge
`D k² x` fit the cost term of the flattened division. The child pays `k² x_C` from its own
inherited charge `D k_C² x_C`, since `k < 2 k_C`. The parent pays its own charge and the rest of
the step from the `k - k_C` buyers outside `C`. -/
lemma restart_arith {k kC Ms Mo xC x e₁ e₂ m₀ m₁ q m₂ Cs D C : ℕ}
    (hkC : kC < k) (h2 : k < 2 * kC) (hMs : Ms ≤ kC) (hMo : Mo + kC ≤ k) (hx : x ≤ k - kC)
    (hm₁ : m₁ ≤ 3 * m₀)
    (hm₀ : m₀ ≤ Cs * (k ^ 2 * (1 + (k - kC)) + k ^ 2 * xC + k * e₁))
    (hq : q ≤ Cs * (k ^ 2 * (1 + (k - kC)) + k ^ 2 * xC + k * e₁))
    (hm₂ : m₂ + D * kC ^ 2 * xC ≤ C * (kC ^ 2 * (1 + (kC - Ms)) + kC * e₂))
    (hD : 16 * Cs ≤ D) (hC : 2 * (8 * Cs + D) ≤ C) :
    m₁ + (q + m₂) + D * k ^ 2 * x ≤ C * (k ^ 2 * (1 + (k - max Mo Ms)) + k * (e₁ + e₂)) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = kC + s := ⟨k - kC, by omega⟩
  have hks : kC + s - kC = s := by omega
  rw [hks] at hx hm₀ hq
  have hs1 : 1 ≤ s := by omega
  have hsC : kC - Ms ≤ kC := Nat.sub_le _ _
  set sC := kC - Ms with hsC_def
  set K := kC + s with hK
  -- the step's work
  have hT : m₁ + q ≤ 4 * Cs * (K ^ 2 * (1 + s)) + 4 * Cs * (K ^ 2 * xC) + 4 * Cs * (K * e₁) := by
    have : m₁ + q ≤ 4 * (Cs * (K ^ 2 * (1 + s) + K ^ 2 * xC + K * e₁)) := by omega
    linarith [this]
  -- the child pays `k² x_C`
  have hsq : K ^ 2 ≤ 4 * kC ^ 2 := by
    have : K ≤ 2 * kC := by omega
    calc K ^ 2 ≤ (2 * kC) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * kC ^ 2 := by ring
  have hxC : 4 * Cs * (K ^ 2 * xC) ≤ D * kC ^ 2 * xC := by
    have h4 : 4 * Cs * K ^ 2 ≤ D * kC ^ 2 :=
      calc 4 * Cs * K ^ 2 ≤ 4 * Cs * (4 * kC ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = (16 * Cs) * kC ^ 2 := by ring
        _ ≤ D * kC ^ 2 := Nat.mul_le_mul_right _ hD
    calc 4 * Cs * (K ^ 2 * xC) = (4 * Cs * K ^ 2) * xC := by ring
      _ ≤ (D * kC ^ 2) * xC := Nat.mul_le_mul_right _ h4
  -- the parent's own charge and the rest of the step
  set A := 8 * Cs + D with hA
  have hown : 4 * Cs * (K ^ 2 * (1 + s)) + D * K ^ 2 * x ≤ A * K ^ 2 * s := by
    have e1 : 4 * Cs * (K ^ 2 * (1 + s)) ≤ 8 * Cs * K ^ 2 * s := by
      calc 4 * Cs * (K ^ 2 * (1 + s)) ≤ 4 * Cs * (K ^ 2 * (2 * s)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 8 * Cs * K ^ 2 * s := by ring
    have e2 : D * K ^ 2 * x ≤ D * K ^ 2 * s := Nat.mul_le_mul_left _ hx
    calc 4 * Cs * (K ^ 2 * (1 + s)) + D * K ^ 2 * x ≤ 8 * Cs * K ^ 2 * s + D * K ^ 2 * s :=
          Nat.add_le_add e1 e2
      _ = A * K ^ 2 * s := by rw [hA]; ring
  have he₁ : 4 * Cs * (K * e₁) ≤ C * (K * e₁) := Nat.mul_le_mul_right _ (by omega)
  have he₂ : C * (kC * e₂) ≤ C * (K * e₂) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hAC : A ≤ C := by omega
  -- assemble against the two possible largest children
  have hmain : A * K ^ 2 * s + C * (kC ^ 2 * (1 + sC)) ≤ C * (K ^ 2 * (1 + (K - max Mo Ms))) := by
    rcases le_total Mo Ms with hle | hle
    · rw [max_eq_right hle]
      have hKM : K - Ms = s + sC := by omega
      rw [hKM]
      have hk2 : kC ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have f1 : A * K ^ 2 * s ≤ C * (K ^ 2 * s) := by
        calc A * K ^ 2 * s = A * (K ^ 2 * s) := by ring
          _ ≤ C * (K ^ 2 * s) := Nat.mul_le_mul_right _ hAC
      have f2 : C * (kC ^ 2 * (1 + sC)) ≤ C * (K ^ 2 * (1 + sC)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk2)
      calc A * K ^ 2 * s + C * (kC ^ 2 * (1 + sC)) ≤ C * (K ^ 2 * s) + C * (K ^ 2 * (1 + sC)) :=
            Nat.add_le_add f1 f2
        _ = C * (K ^ 2 * (1 + (s + sC))) := by ring
    · rw [max_eq_left hle]
      have hKM : kC ≤ K - Mo := by omega
      have g0 : C * (K ^ 2 * (1 + kC)) ≤ C * (K ^ 2 * (1 + (K - Mo))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      refine le_trans ?_ g0
      have g1 : C * (kC ^ 2 * (1 + sC)) ≤ C * (kC ^ 2 * (1 + kC)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      -- `K² - kC² = s (K + kC)` and `K ≤ 2 (1 + kC)`
      have hdiff : K ^ 2 = kC ^ 2 + s * (K + kC) := by rw [hK]; ring
      have hK2 : K * K ≤ 2 * (K * (1 + kC)) := by
        have : K ≤ 2 * (1 + kC) := by omega
        calc K * K ≤ K * (2 * (1 + kC)) := Nat.mul_le_mul_left _ this
          _ = 2 * (K * (1 + kC)) := by ring
      have g2 : A * K ^ 2 * s ≤ C * (s * (K + kC) * (1 + kC)) := by
        have h3 : 2 * A * (K * K) ≤ C * (2 * (K * (1 + kC))) := by
          calc 2 * A * (K * K) ≤ 2 * A * (2 * (K * (1 + kC))) := Nat.mul_le_mul_left _ hK2
            _ = (2 * A) * (2 * (K * (1 + kC))) := by ring
            _ ≤ C * (2 * (K * (1 + kC))) := Nat.mul_le_mul_right _ (by omega)
        have h4 : A * (K * K) ≤ C * (K * (1 + kC)) := by
          have : 2 * (A * (K * K)) ≤ 2 * (C * (K * (1 + kC))) := by
            calc 2 * (A * (K * K)) = 2 * A * (K * K) := by ring
              _ ≤ C * (2 * (K * (1 + kC))) := h3
              _ = 2 * (C * (K * (1 + kC))) := by ring
          omega
        have h5 : C * (K * (1 + kC)) ≤ C * ((K + kC) * (1 + kC)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        calc A * K ^ 2 * s = (A * (K * K)) * s := by ring
          _ ≤ (C * ((K + kC) * (1 + kC))) * s := Nat.mul_le_mul_right _ (h4.trans h5)
          _ = C * (s * (K + kC) * (1 + kC)) := by ring
      calc A * K ^ 2 * s + C * (kC ^ 2 * (1 + sC))
          ≤ C * (s * (K + kC) * (1 + kC)) + C * (kC ^ 2 * (1 + kC)) := Nat.add_le_add g2 g1
        _ = C * ((kC ^ 2 + s * (K + kC)) * (1 + kC)) := by ring
        _ = C * (K ^ 2 * (1 + kC)) := by rw [← hdiff]
  have hm₂' : m₂ + 4 * Cs * (K ^ 2 * xC) ≤ C * (kC ^ 2 * (1 + sC)) + C * (kC * e₂) := by
    have := hm₂
    rw [mul_add] at this
    omega
  calc m₁ + (q + m₂) + D * K ^ 2 * x
      ≤ (4 * Cs * (K ^ 2 * (1 + s)) + D * K ^ 2 * x) + (m₂ + 4 * Cs * (K ^ 2 * xC)) +
          4 * Cs * (K * e₁) := by omega
    _ ≤ A * K ^ 2 * s + (C * (kC ^ 2 * (1 + sC)) + C * (kC * e₂)) + C * (K * e₁) :=
        Nat.add_le_add (Nat.add_le_add hown hm₂') he₁
    _ ≤ C * (K ^ 2 * (1 + (K - max Mo Ms))) + C * (K * e₂) + C * (K * e₁) := by
        have := Nat.add_le_add hmain he₂
        omega
    _ = C * (K ^ 2 * (1 + (K - max Mo Ms)) + K * (e₁ + e₂)) := by ring

end Arith

/-! ## Section 11: The recursion (Appendix B.4) and its strong induction

On a physical bank `B`, the division coalesces `B` into logical atoms, runs one step on the
coalesced bank with the valuations restricted to `B` (`3` physical queries per simulated query),
and reads the new ends of the child banks (`2` queries per new end and buyer). A finished step is
lifted to `B`. After a successful restart, the largest part `C` keeps its physical bank and
receives its prescribed constant-rate plan with zero refunds, and the division recurses on `C`. The
child's division is then flattened into the intermediate division. Each level coalesces its own
bank, so the simulations never nest.

The induction carries the inherited charge `D k² x` of Section B.5: a division of a plan that
leaves `x` buyers outside each part costs at most `C` times its cost term minus `D k² x`. -/

section Recursion

/-- The step constant with the reading factor `2` of the fast reader. -/
noncomputable def recS : ℕ := 2 * C_step

/-- The inherited-charge coefficient `D = 16 C_s`. -/
noncomputable def recD : ℕ := 16 * recS

/-- The query constant of the recursion. -/
noncomputable def recC : ℕ := 64 * recS + 16 * recS * recS

/-- **The recursive physical division** of Appendix B.4. -/
noncomputable def physRun (k : ℕ) {n : ℕ} (buyers : Fin k ↪ Fin n) (B : Chart)
    (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k B) (plan : RawDivisionPlan k B) :
    RWTree n (PhysicalDivisionResult k) :=
  if k < 16 then
    OracleDivFastLift.liftDivisionTreeFast B buyers bvals
      (smallRun (Function.Embedding.refl (Fin k)) (OracleDivAtoms.atomBank acct plan)
        (OracleDivAtoms.atomBvals acct plan bvals) G pre (OracleDivAtoms.atomAcct acct plan)
        (OracleDivAtoms.atomPlan acct plan))
  else
    (DivisionToolkit.simulateTreeOnChart B buyers bvals
      (stepRun (Function.Embedding.refl (Fin k)) (OracleDivAtoms.atomBank acct plan)
        (OracleDivAtoms.atomBvals acct plan bvals) G pre (OracleDivAtoms.atomAcct acct plan)
        (OracleDivAtoms.atomPlan acct plan))).bind fun o =>
      match o with
      | .done res => OracleDivFastLift.liftResultTreeFast B buyers bvals res
      | .restart res₁ c₀ cp =>
          (OracleDivFastLift.readBankValsFast B buyers bvals res₁).bind fun vals =>
            if _h : (res₁.child c₀).k_sub < k then
              (physRun (res₁.child c₀).k_sub ((res₁.child c₀).buyers.trans buyers)
                (OracleDivAtoms.physSubchart B (res₁.child c₀).bank) (vals c₀)
                (res₁.child c₀).G (res₁.child c₀).scores
                (UnspentAccount.zero _ _ (res₁.child c₀).M₀) (cp.toRaw _)).map
                (OracleDivAtoms.flattenChildDivision
                  (OracleDivAtoms.liftResultWith B res₁ vals) c₀)
            else .pure (OracleDivAtoms.liftResultWith B res₁ vals)
termination_by k

/-- **The guarantee of the recursion**: the semantic clauses, and the query count plus the
inherited charge `D k² x` within `C` times the cost term. -/
def RecPost (C D : ℕ) {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (B : Chart) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ) (x : ℕ)
    (res : PhysicalDivisionResult k) (m : ℕ) : Prop :=
  OracleDivAtoms.SemValid V buyers B G pre res ∧
  ∃ e : ℕ, e + (∑ c : Fin res.numChildren, (res.child c).G.numEdges) ≤ G.numEdges ∧
    m + D * k ^ 2 * x ≤ C * costTerm res e

lemma recC_done : 4 * recS + recD * recS ≤ recC := by
  unfold recC recD; nlinarith

lemma recC_restart : 2 * (8 * recS + recD) ≤ recC := by
  unfold recC recD; nlinarith

/-- **Lifting a finished step** to the physical bank. -/
lemma liftDone_spec {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B E : Chart} (hB : B.Valid) (hsub : B.toSet ⊆ E.toSet)
    (hA : OracleDivFastLift.chartEnds E ⊆ OracleDivFastLift.chartEnds B) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ} {part : Fin k → Option ℕ}
    {x : ℕ} (hsplit : SplitOK x part) (hthr : x ≤ thrK k) {Cs D C : ℕ}
    (hC : 4 * (2 * Cs) + D * (2 * Cs) ≤ C) {res : PhysicalDivisionResult k} {m₀ m₁ : ℕ}
    (hpost : DonePost Cs (fun a => OracleDivAtoms.restrictToChart (V (buyers a)) B)
      (Function.Embedding.refl (Fin k)) E G pre part res m₀) (hm₁ : m₁ ≤ 3 * m₀) :
    SpecDep V (fun y m₂ => RecPost C D V buyers B G pre x y (m₁ + m₂))
      (OracleDivFastLift.liftResultTreeFast B buyers bvals res) := by
  obtain ⟨hsem, hxs, e, he, hm₀, hnew⟩ := hpost
  unfold OracleDivFastLift.liftResultTreeFast
  refine (OracleDivFastLift.readBankValsFast_spec V hB buyers hbvals hA res
    hsem.banks_valid).map fun vals q ⟨hvals, hq⟩ => ?_
  refine ⟨OracleDivAtoms.semValid_lift hB hsub hsem hvals, e, he, ?_⟩
  have hq' : q ≤ (2 * Cs) * costTerm res e := by
    calc q ≤ 2 * OracleDivFastLift.endsCost E res := hq
      _ ≤ 2 * (Cs * costTerm res e) := Nat.mul_le_mul_left _ hnew
      _ = (2 * Cs) * costTerm res e := by ring
  have hm₀' : m₀ ≤ (2 * Cs) * costTerm res e :=
    hm₀.trans (Nat.mul_le_mul_right _ (by omega))
  have hx' : x ≤ (2 * Cs) * (k - supK res) :=
    (hxs x hsplit hthr).trans (Nat.mul_le_mul_right _ (by omega))
  unfold costTerm at hm₀' hq' ⊢
  exact done_arith hm₁ hm₀' hq' hx' hC

/-- **The child of a restart** satisfies the recursion invariant on its physical bank, with
zero refunds and its prescribed constant-rate plan. -/
lemma childRecInv {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
    {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ}
    {r₁ : PhysicalDivisionResult k} {c₀ : Fin r₁.numChildren}
    (hsem : OracleDivAtoms.SemValid V buyers B G pre r₁) {cp : ConstPlan (r₁.child c₀).k_sub}
    (hk : k < 2 * (r₁.child c₀).k_sub)
    (hOK : cp.OK (r₁.child c₀).G (r₁.child c₀).scores
      (fun a' => (V (buyers ((r₁.child c₀).buyers a'))).val (r₁.child c₀).bank.toSet))
    (hβ : (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 15 ≤ cp.beta)
    (hS : 1 / 2 ≤ cp.spare) :
    RecInv (r₁.child c₀).bank (r₁.child c₀).G (r₁.child c₀).scores
      (UnspentAccount.zero _ _ (r₁.child c₀).M₀) (cp.toRaw (r₁.child c₀).bank)
      (fun a' => V (((r₁.child c₀).buyers.trans buyers) a')) := by
  have hkC1 : 1 ≤ (r₁.child c₀).k_sub := (hsem.ksub c₀).1
  have hbank := hsem.banks_valid c₀
  have hinv : RecPlanInv (cp.toRaw (r₁.child c₀).bank) := recPlanInv_of_child hkC1 hk hβ hS
  refine ⟨UnspentAccount.zero_valid hkC1 hbank (hsem.child_pm c₀) (fun a' => hsem.child_entry c₀ a'),
    ⟨ConstPlan.toRaw_isProperPlan hbank hOK, ?_⟩, hinv⟩
  exact OracleDivOutcomes.hasQuantBounds_of_const cp.rate (fun _ _ => rfl)
    (zpow_bRec_le_beta hkC1 hinv)

/-- **The recursion is correct and within budget** (strong induction on `k`): on a valid
recorded physical bank satisfying `RecInv`, for a plan that leaves `x ≤ ⌈k^{0.95}⌉` buyers outside
each part, every run issues only valid queries and returns a division satisfying `RecPost`. -/
theorem physRun_spec (k : ℕ) :
    ∀ {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (B : Chart)
      (bvals : Fin k → List ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (pre : Fin k → Fin k → ℝ)
      (acct : UnspentAccount k B) (plan : RawDivisionPlan k B) (x : ℕ),
      2 ≤ k → B.Valid →
      (∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
      RecInv B G pre acct plan (fun a => V (buyers a)) →
      SplitOK x plan.part → x ≤ thrK k →
      SpecDep V (RecPost recC recD V buyers B G pre x)
        (physRun k buyers B bvals G pre acct plan) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n V buyers B bvals G pre acct plan x hk2 hB hbvals hinv hsplit hthr
  obtain ⟨hEv, hsub, hEbv, hcore⟩ := coreInv_of_recInv hB hbvals hinv
  have hA := OracleDivFastLift.atomBank_ends acct plan
  rw [physRun]
  split_ifs with hk16
  · -- the bounded-population branch
    have hstep := smallRun_spec (fun a => OracleDivAtoms.restrictToChart (V (buyers a)) B)
      (Function.Embedding.refl (Fin k)) _ _ G pre _ _ hk2 hk16 hEv hEbv hcore
    have hsim := OracleDivAtoms.specDep_of_specN
      (DivisionToolkit.simulateTreeOnChart_specN V B hB buyers bvals hbvals
        (OracleDivAtoms.specN_of_specDep hstep))
    unfold OracleDivFastLift.liftDivisionTreeFast
    refine hsim.bind fun res m₁ hres => ?_
    obtain ⟨m₀, hpost, hm₁⟩ := hres
    exact liftDone_spec hB hsub hA hbvals hsplit hthr recC_done hpost hm₁
  · have hk16' : 16 ≤ k := by omega
    have hstep := stepRun_spec (fun a => OracleDivAtoms.restrictToChart (V (buyers a)) B)
      (Function.Embedding.refl (Fin k)) _ _ G pre _ _ hk16' hEv hEbv hcore
    have hsim := OracleDivAtoms.specDep_of_specN
      (DivisionToolkit.simulateTreeOnChart_specN V B hB buyers bvals hbvals
        (OracleDivAtoms.specN_of_specDep hstep))
    refine hsim.bind fun o m₁ ho => ?_
    obtain ⟨m₀, hpost, hm₁⟩ := ho
    cases o with
    | done res =>
        exact liftDone_spec hB hsub hA hbvals hsplit hthr recC_done hpost hm₁
    | restart res₁ c₀ cp =>
        obtain ⟨hsem₁, hmarg, hnull, hk2C, hxle, hOK, hβ, hS, xC, e₁, hsplitC, hthrC, he₁,
          hm₀, hnew⟩ := hpost
        refine (OracleDivFastLift.readBankValsFast_spec V hB buyers hbvals hA res₁
          hsem₁.banks_valid).bind fun vals q hvq => ?_
        obtain ⟨hvals, hq⟩ := hvq
        have hsemr : OracleDivAtoms.SemValid V buyers B G pre
            (OracleDivAtoms.liftResultWith B res₁ vals) :=
          OracleDivAtoms.semValid_lift hB hsub hsem₁ hvals
        have hlt : (res₁.child c₀).k_sub < k := (hsem₁.ksub c₀).2
        rw [dite_eq_left hlt]
        have hkC2 : 2 ≤ (res₁.child c₀).k_sub := by omega
        have hOK' : cp.OK (res₁.child c₀).G (res₁.child c₀).scores
            (fun a' => (V (buyers ((res₁.child c₀).buyers a'))).val
              (OracleDivAtoms.physSubchart B (res₁.child c₀).bank).toSet) :=
          hOK.congr_tot fun a' => OracleDivAtoms.val_restrict_eq_phys _ _ _
        have hrec := childRecInv (r₁ := OracleDivAtoms.liftResultWith B res₁ vals) (c₀ := c₀)
          hsemr hk2C hOK' hβ hS
        have hchild := ih (res₁.child c₀).k_sub hlt V ((res₁.child c₀).buyers.trans buyers)
          (OracleDivAtoms.physSubchart B (res₁.child c₀).bank) (vals c₀) (res₁.child c₀).G
          (res₁.child c₀).scores (UnspentAccount.zero _ _ (res₁.child c₀).M₀) (cp.toRaw _) xC
          hkC2 (hsemr.banks_valid c₀) (hvals c₀) hrec hsplitC hthrC
        refine hchild.map fun res₂ m₂ h₂ => ?_
        obtain ⟨hsem₂, e₂, he₂, hm₂⟩ := h₂
        obtain ⟨hsemF, heF, hsupF⟩ := OracleDivAtoms.flattenChildDivision_valid
          (res₁ := OracleDivAtoms.liftResultWith B res₁ vals) (c₀ := c₀) (res₂ := res₂)
          hsemr he₁ hsem₂ he₂ (flatMargin_lift vals hmarg) (null_lift hsub vals hnull)
        refine ⟨hsemF, e₁ + e₂, heF, ?_⟩
        have hq' : q ≤ recS * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC +
            k * e₁) := by
          unfold recS
          calc q ≤ 2 * OracleDivFastLift.endsCost _ res₁ := hq
            _ ≤ 2 * (C_step * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC +
                k * e₁)) := Nat.mul_le_mul_left _ hnew
            _ = 2 * C_step * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC +
                k * e₁) := by ring
        have hm₀' : m₀ ≤ recS * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * xC +
            k * e₁) := hm₀.trans (Nat.mul_le_mul_right _ (by unfold recS; omega))
        have hMs : supK res₂ ≤ (res₁.child c₀).k_sub := supK_le_of_semValid hsem₂
        have hMo := sup_erase_add_le hsemr c₀
        unfold costTerm at hm₂ ⊢
        unfold supK at hm₂ hMs ⊢
        rw [hsupF]
        exact restart_arith hlt hk2C hMs hMo (hxle x hsplit) hm₁ hm₀' hq' hm₂
          (by unfold recD; omega) recC_restart

end Recursion

/-! ## Section 12: The division oracle

Every top-level plan satisfies the recursion invariant with `x = 0`, so the recursion divides
every population of `k ≥ 2` buyers. -/

section Oracle

/-- Every top-level plan satisfies the recursion invariant. -/
lemma recInv_of_root {k : ℕ} (hk : 1 ≤ k) {B : Chart} {G : BipOpenGraph (Fin k) (Fin k)}
    {pre : Fin k → Fin k → ℝ} {acct : UnspentAccount k B} {plan : RawDivisionPlan k B}
    {v : Fin k → CakeValuation} (hacct : acct.Valid 84 4 G pre v)
    (hplan : plan.IsQuantProperPlan 19104 4 10 acct.refund G pre v) :
    RecInv B G pre acct plan v := by
  have hβS : plan.beta ≤ plan.spare := by
    obtain ⟨P, hP, -⟩ := hplan.1
    rw [← hP]
    exact P.beta_le_spare
  exact ⟨hacct, ⟨hplan.1, RawDivisionPlan.HasQuantBounds.mono hk bRec_ge le_rfl le_rfl hplan.2⟩,
    recPlanInv_of_root hk (by norm_num) hplan.2.1 hβS⟩

/-- **The Appendix B physical division oracle** (Lemma 3.5.1): the recursion of Section B.4 on
the physical bank, with the constant `recC`. -/
noncomputable def physicalDivisionOracle : PhysicalDivisionOracle 84 19104 4 10 where
  C_div := recC
  run := fun {_n k} buyers B bvals G pre acct plan => physRun k buyers B bvals G pre acct plan
  spec := by
    intro n k V buyers B bvals G pre acct plan hk2 hB hbvals hacct hplan
    have hinv := recInv_of_root (by omega) hacct hplan
    refine (physRun_spec k V buyers B bvals G pre acct plan 0 hk2 hB hbvals hinv
      (splitOK_zero _) (Nat.zero_le _)).mono ?_
    rintro res m ⟨hsem, e, he, hm⟩
    refine OracleDivAtoms.valid_iff.mpr ⟨hsem, e, he, ?_⟩
    unfold costTerm supK at hm
    simpa using hm

end Oracle

end LeanCubic.UpperBound.OracleDivision
