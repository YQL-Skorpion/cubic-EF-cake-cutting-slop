import LeanCubic.UpperBound.DivisionToolkitV2
import LeanCubic.UpperBound.OracleDivAtoms
import LeanCubic.UpperBound.OracleDivSetup
import LeanCubic.UpperBound.OracleDivOutcomes

/-!
# Appendix B physical division for `k ≥ 16`, part A: setup, attempt, and two outcomes

This module runs the Section B.4 controller of `DivisionToolkitV2` (`divD0 = 21002`) on the
`V`-free setup of `OracleDivSetup`, and turns two of its three outcomes into valid physical
divisions. The third outcome, a successful restart, is handed to `OracleDivK16Restart`.

1. **The recursion invariant** (`InternalPlanHyp`, `internalPlanHyp_of_quantProper`). An input
   satisfies it when its account is valid, its plan is proper with at most `2 H + 4` exceptional
   titles outside of which the rates lie in a six-dimensional span containing `1`, its bank has at
   most `(1000 (k + 2))^{10}` segments, and its plan has `Λ^{30} ≤ β` and spare at least `8 k Λ`.
   Every quantitative plan with `b₀ ≤ 21000` satisfies it.
2. **The controller's data and hypotheses** (`K16.mkD`, `K16.mkEnv`, `K16.mkCtx`,
   `K16.stepDivHyp`). The base colors are the colors of the setup (titles and part banks) and one
   phantom color per title, whose rate is the title's refund. The processing order lists only the
   colors of the setup, so the phantom colors are never granted, but every refund rate is a base
   rate, as the refund-enabled Section B.3 call requires. The rates are lifted to the line with a
   linear default (`liftK`), so they add up to one everywhere.
3. **The attempt** (`runK16Attempt`, `runK16Attempt_spec`). A first-attempt success becomes the
   division `OracleDivSetup.DivIn.resultOf` of its final chart, with at most `k16SegBound`
   output segments. A measured split becomes the layout `measLayoutK`, whose child banks are read
   on the recorded pieces of the restored chart at `3 k` queries per new end. A successful restart
   is returned as a `RestartWitness`, with the controller's postcondition and its valid options.
-/

namespace LeanCubic.UpperBound.OracleDivK16Setup

open LeanCubic.UpperBound
open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: The recursion-invariant plan hypothesis -/

section Internal

/-- **The recursion invariant of the `k ≥ 16` division**: the account is valid, the plan is
proper with at most `2 H + 4` exceptional titles carrying the refunds, outside of which the rates
lie in a six-dimensional span containing `1`, the bank has at most `(1000 (k + 2))^{10}`
segments, and the plan has margin `β ≥ Λ^{30}` and spare at least `8 k Λ`, where
`Λ = P₀^{-21002}`. -/
structure InternalPlanHyp {k : ℕ} (E : Chart)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (v : Fin k → CakeValuation) : Prop where
  acct_valid : acct.Valid 84 4 G_div preScores v
  proper : plan.IsProperPlan G_div preScores v
  exc_span : ∃ exc : Finset (Fin k),
    exc.card ≤ 2 * H_levels k + 4 ∧
    (∀ b : Fin k, b ∉ exc → ∀ r : Fin E.segs.length, acct.refund b r = 0) ∧
    ∃ basis : Fin 6 → StepFn E,
      (1 : StepFn E) ∈ Submodule.span ℝ (Set.range basis) ∧
      ∀ b : Fin k, b ∉ exc → plan.f b ∈ Submodule.span ℝ (Set.range basis)
  segs_le : E.segs.length ≤ (1000 * (k + 2)) ^ 10
  lam30_le_beta : (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 30 ≤ plan.beta
  spare_ge_reserve :
    8 * (k : ℝ) * PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ≤ plan.spare

lemma divD0_eq : DivisionToolkitV2.divD0 = 21002 := by unfold DivisionToolkitV2.divD0; rfl

lemma P0_ge (k : ℕ) : 1000 * ((k : ℝ) + 2) ≤ PhysicalDivision.P0 1000 k := by
  unfold PhysicalDivision.P0; push_cast; linarith

lemma P0_pos (k : ℕ) : 0 < PhysicalDivision.P0 1000 k := by
  have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

/-- `Λ = P₀^{-21002}` is positive. -/
lemma lam_pos (k : ℕ) : 0 < PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k := by
  unfold PhysicalDivision.Lam
  exact pow_pos (inv_pos.mpr (P0_pos k)) _

lemma lam_le_one (k : ℕ) : PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ≤ 1 := by
  have h1 : (1 : ℝ) ≤ PhysicalDivision.P0 1000 k := by
    have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  unfold PhysicalDivision.Lam
  exact pow_le_one₀ (inv_nonneg.mpr (P0_pos k).le) (inv_le_one_of_one_le₀ h1)

/-- `Λ^{30} ≤ (1000 k)^{-21000}` and `8 k Λ ≤ (1000 k)^{-21000}`. -/
lemma lam_bounds {k : ℕ} (hk : 1 ≤ k) :
    (PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k) ^ 30 ≤ ((1000 * (k : ℝ)) ^ 21000)⁻¹ ∧
    8 * (k : ℝ) * PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k ≤
      ((1000 * (k : ℝ)) ^ 21000)⁻¹ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set P := PhysicalDivision.P0 1000 k with hP
  have hPge : 1000 * ((k : ℝ) + 2) ≤ P := P0_ge k
  have hNpos : (0 : ℝ) < 1000 * (k : ℝ) := by positivity
  have hNP : 1000 * (k : ℝ) ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  set x := P⁻¹ with hx
  set y := (1000 * (k : ℝ))⁻¹ with hy
  have hx0 : 0 < x := inv_pos.mpr hPpos
  have hxy : x ≤ y := inv_anti₀ hNpos hNP
  have hy0 : 0 < y := inv_pos.mpr hNpos
  have hlam : PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k = x ^ 21002 := by
    unfold PhysicalDivision.Lam; rw [divD0_eq]
  have hpow : ((1000 * (k : ℝ)) ^ 21000)⁻¹ = y ^ 21000 := by rw [inv_pow]
  rw [hlam, hpow]
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hA : x ^ 21000 ≤ y ^ 21000 := pow_le_pow_left₀ hx0.le hxy 21000
  have hB : 0 ≤ x ^ 21000 := pow_nonneg hx0.le 21000
  refine ⟨?_, ?_⟩
  · have h1 : (x ^ 21002) ^ 30 ≤ x ^ 21000 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    exact h1.trans hA
  · -- `8 k x² ≤ 1` since `x ≤ 1 / (1000 (k + 2))`
    have hx2 : 8 * (k : ℝ) * x ^ 2 ≤ 1 := by
      have hxP : x * P = 1 := inv_mul_cancel₀ hPpos.ne'
      have hkP : 8 * (k : ℝ) ≤ P := by linarith
      have hP1 : 1 ≤ P := by linarith
      have : 8 * (k : ℝ) * x ^ 2 ≤ P * x ^ 2 := by
        exact mul_le_mul_of_nonneg_right hkP (by positivity)
      have h2 : P * x ^ 2 = x * (x * P) := by ring
      rw [h2, hxP, mul_one] at this
      linarith
    have : x ^ 21002 = x ^ 2 * x ^ 21000 := by rw [← pow_add]
    rw [this]
    calc 8 * (k : ℝ) * (x ^ 2 * x ^ 21000) = (8 * (k : ℝ) * x ^ 2) * x ^ 21000 := by ring
      _ ≤ 1 * x ^ 21000 := mul_le_mul_of_nonneg_right hx2 hB
      _ = x ^ 21000 := one_mul _
      _ ≤ y ^ 21000 := hA

/-- `(1000 k)^{-21000} ≤ (1000 k)^{-b₀}` for `b₀ ≤ 21000`. -/
lemma pow21000_le_zpow {k b_0 : ℕ} (hk : 1 ≤ k) (hb0 : b_0 ≤ 21000) :
    ((1000 * (k : ℝ)) ^ 21000)⁻¹ ≤ (1000 * (k : ℝ)) ^ (-(b_0 : ℤ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hN1 hb0)

/-- **Every quantitative plan satisfies the recursion invariant**: a valid account and a proper
plan with `β ≥ (1000 k)^{-b₀}`, `b₀ ≤ 21000`, at most `2 H + 4` exceptional titles, on a bank of at
most `(1000 (k + 2))^{10}` segments. The margin holds since `Λ^{30} ≤ (1000 k)^{-21000}`, and the
reserve since `β ≤ S` and `8 k Λ ≤ (1000 k)^{-21000}`. -/
theorem internalPlanHyp_of_quantProper {k b_0 : ℕ} (hk : 1 ≤ k) (hb0 : b_0 ≤ 21000)
    {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    {acct : UnspentAccount k E} {plan : RawDivisionPlan k E} {v : Fin k → CakeValuation}
    (hacct : acct.Valid 84 4 G_div preScores v)
    (hplan : plan.IsQuantProperPlan b_0 4 10 acct.refund G_div preScores v)
    (hsegs : E.segs.length ≤ (1000 * (k + 2)) ^ 10) :
    InternalPlanHyp E G_div preScores acct plan v := by
  obtain ⟨hprop, hβ, hexc, -⟩ := hplan
  have hβS : plan.beta ≤ plan.spare := by
    obtain ⟨P, hP, -⟩ := hprop
    rw [← hP]
    exact P.beta_le_spare
  obtain ⟨h30, h8⟩ := lam_bounds hk
  have hb := pow21000_le_zpow hk hb0
  exact ⟨hacct, hprop, hexc, hsegs, h30.trans (hb.trans hβ), h8.trans (hb.trans (hβ.trans hβS))⟩

end Internal

/-! ## Section 2: The `V`-free data of the controller -/

section Defs

open OracleDivSetup

variable {k : ℕ}

/-- The base colors: the colors of the setup (titles and part banks) and one phantom color per
title, which carries the title's refund rate and is never granted. -/
abbrev KBase (k : ℕ) := SColor k ⊕ Fin k

/-- The value of a step function on the first segment of `E` (`0` if `E` has no segment). -/
noncomputable def dflt {E : Chart} (g : StepFn E) : ℝ :=
  if h : 0 < E.segs.length then g ⟨0, h⟩ else 0

/-- A step function on `E` lifted to the line, with its value on the first segment off the
segments of `E`. The lift is linear and maps `1` to the constant `1`, so rates that add up to one
on `E` add up to one everywhere. -/
noncomputable def liftK (E : Chart) (g : StepFn E) : ℝ → ℝ :=
  DivisionToolkit.liftStepFn E g (dflt g)

namespace K16

variable (I : DivIn k) (exc : Finset (Fin k))

/-- The step rates of the colors of the setup. -/
noncomputable def baseStep : SColor k → StepFn I.E
  | .inl l => I.titleRate l
  | .inr _ => fun _ => I.γ₀

/-- The first-attempt rates of the base colors: the setup's rates, and the refund of title `l`
on its phantom color. -/
noncomputable def f0 : KBase k → ℝ → ℝ
  | .inl c => liftK I.E (baseStep I c)
  | .inr l => liftK I.E (I.acct.refund l)

/-- `Λ = P₀^{-21002}`, kept opaque so that no definitional check ever unfolds the power. -/
noncomputable irreducible_def lam (k : ℕ) : ℝ :=
  PhysicalDivision.Lam DivisionToolkitV2.divL0 DivisionToolkitV2.divD0 k

/-- The option reserve `2 p Λ`, set aside equally by the titles after a restart. -/
noncomputable def kap : KBase k → ℝ
  | .inl (.inl _) => 2 * (I.posSet.card : ℝ) * lam k / k
  | _ => 0

/-- The base rates after a restart. -/
noncomputable def f1 (b : KBase k) (y : ℝ) : ℝ := f0 I b y - kap I b

/-- The ordinary accuracy `η = Λ^{10} γ₀`. -/
noncomputable def etaK : ℝ := lam k ^ 10 * I.γ₀

/-- The designated accuracy `δ = Λ^5 η`. -/
noncomputable def deltaK : ℝ := lam k ^ 5 * etaK I

/-- The bound `σ = σ₀ k` on the total basis size. -/
def sigK (k : ℕ) : ℕ := DivisionToolkitV2.divSigma0 * k

/-- The rank threshold `⌈k^{0.95}⌉`. -/
noncomputable def thrK (k : ℕ) : ℕ := ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊

/-- A leader of a largest positive part, if any. -/
noncomputable def bigLeader : Option (Fin k) :=
  if h : ∃ a ∈ I.leaders, ∀ a' ∈ I.leaders, (I.members a').card ≤ (I.members a).card then
    some (Classical.choose h)
  else none

/-- A largest positive part. -/
noncomputable def bigC : Finset (Fin k) :=
  match bigLeader I with
  | some a => I.members a
  | none => ∅

/-- **The fixed data of the division** (Section B.4). -/
noncomputable def mkD : PhysicalDivision.DivData k (KBase k) where
  pos := I.posSet
  C := bigC I
  ordB := (I.order exc).map Sum.inl
  f₀ := f0 I
  f₁ := f1 I
  Λ := lam k
  tot := I.tot
  eO := etaK I / (sigK k : ℝ)
  eF := deltaK I / (sigK k : ℝ)
  thr := thrK k
  G := (DivisionToolkitV2.divL0 * (k + 2)) ^ 6
  d := etaK I / PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^ (DivisionToolkitV2.divA0 + 7)

/-- The colors of the division. -/
abbrev KCol := PhysicalDivision.DColor (KBase k) (mkD I exc).p

/-- The exceptional colors: the exceptional titles and their phantom colors. -/
noncomputable def excD : Finset (KCol I exc) :=
  exc.image (fun l => Sum.inl (Sum.inl (Sum.inl l))) ∪ exc.image (fun l => Sum.inl (Sum.inr l))

/-- Basis sizes of the sequential tests with `d₀ = 7` (six step functions and the statistic). -/
noncomputable def BcK (c : KCol I exc) : ℕ :=
  if c ∈ excD I exc then 7 + (excD I exc).card + 2 else 7 + 2

/-- The largest basis size, in the form `d₀ + h + 4`. -/
noncomputable def BmaxK : ℕ := 7 + (excD I exc).card + 4

/-- The chart growth allowed per attempt. -/
noncomputable def WK : ℕ :=
  ((mkD I exc).ordB.length + 2 * (mkD I exc).p + thrK k + 1) *
    DivisionToolkitV2.concreteStepRoundEnds DivisionToolkitV2.divBDeg DivisionToolkitV2.divBErr
      (BmaxK I exc) (thrK k + k)

/-- The log exponent of the refund-enabled Section B.3 call. -/
noncomputable def cLK : ℕ :=
  DivisionToolkitV2.divB3RefundCL DivisionToolkitV2.divDGamma DivisionToolkitV2.divDTau
    DivisionToolkitV2.divDRstarExp

/-- **The cost environment of the division.** -/
noncomputable def mkEnv : PhysicalDivision.DivEnv k (KCol I exc) where
  U := DivisionToolkit.unionSegIco I.E
  Bc := BcK I exc
  Bmax := BmaxK I exc
  cost := DivisionToolkitV2.concreteStepRoundCost DivisionToolkitV2.divBDeg
    DivisionToolkitV2.divBErr k
  ends := DivisionToolkitV2.concreteStepRoundEnds DivisionToolkitV2.divBDeg
    DivisionToolkitV2.divBErr
  κ := DivisionToolkitV2.divKappa0 * k
  σ := sigK k
  Nglob := (DivisionToolkitV2.divL0 * (k + 2)) ^ 10 + (k + 2) * WK I exc
  L₀ := DivisionToolkitV2.divL0
  a₀ := DivisionToolkitV2.divA0
  η := etaK I
  c₃ := DivisionToolkitV2.b3PolyC3 cLK (DivisionToolkitV2.divB3CR DivisionToolkitV2.divDGamma)
  L₃ := DivisionToolkitV2.b3RefundPolyCL cLK
    (DivisionToolkitV2.divB3CR DivisionToolkitV2.divDGamma) * k ^ 2 * thrK k

/-- The open comparisons among positive rows and titles matched (by the account) to positive
rows. -/
noncomputable def gPos : BipOpenGraph (Fin k) (Fin k) :=
  ⟨I.G.edges.filter fun e => e.1 ∈ I.posSet ∧ I.acct.M_acct.symm e.2 ∈ I.posSet⟩

/-- **The entrance of the refund-enabled Section B.3 call**: the restored bank with its unspent
account. -/
noncomputable def mkCtx : DivisionToolkitV2.DivB3RefundCtx k where
  U := DivisionToolkit.unionSegIco I.E
  pos := I.posSet
  A₀ := I.preScores
  M₀ := I.acct.M_acct
  G_pos := gPos I
  refundTitles := exc
  refund := fun l => liftK I.E (I.acct.refund l)
  rstar := min I.acct.w_star 1
  τnext := PhysicalDivision.tauK k
  d_min := (mkD I exc).d / ((k : ℝ) + 1)

/-- The output of the Section B.3 call. -/
abbrev OutK (k : ℕ) := Option (MeasuredGap.B3Out k × (Fin k → Fin k → ℝ))

/-- The rounding oracle (log-free Lemma A.5). -/
noncomputable def oracleK :
    PhysicalDivision.RoundIn k (KCol I exc) → RWTree k PhysicalDivision.RoundOut :=
  DivisionToolkitV2.concreteStepRoundOracle (mkD I exc).eF

/-- The Section B.3 call. -/
noncomputable def b3K : PhysicalDivision.B3In k (KCol I exc) → RWTree k (OutK k) :=
  DivisionToolkitV2.concreteDivB3Refund (mkCtx I exc)

/-- The postcondition of the Section B.3 call. -/
def post3K (v : Fin k → CakeValuation) :
    PhysicalDivision.B3In k (KCol I exc) → OutK k → Prop :=
  DivisionToolkitV2.MeasuredRefundPost DivisionToolkitV2.divDGamma DivisionToolkitV2.divDTau
    DivisionToolkitV2.divDRstarExp v (mkCtx I exc)

/-- The initial recorded chart: one piece per positive-width segment of `E`. -/
noncomputable def initK : List (PhysicalDivision.RPiece k (KCol I exc)) :=
  DivisionToolkit.stepModeInitChart k (KCol I exc) I.E I.bvals

/-- The initial controller state: one class represented by a positive buyer. -/
noncomputable def st0 : PhysicalDivision.DivState k (KCol I exc) :=
  ⟨initK I exc, I.rep0, [], ∅, 8 * ((mkD I exc).s + 1), none⟩

/-- **The controller run** on the `k` buyers. -/
noncomputable def loopK : RWTree k (PhysicalDivision.DivOutcome k (KCol I exc) (OutK k)) :=
  PhysicalDivision.divLoop (mkD I exc) (oracleK I exc) PhysicalDivision.cramerSel (b3K I exc)
    (k + 2) (st0 I exc)

end K16

end Defs

/-! ## Section 3: The lifted rates -/

section LiftFacts

open OracleDivSetup

variable {k : ℕ}

lemma liftK_eq_at {E : Chart} (hE : E.Valid) (hlen : 0 < E.segs.length) (y : ℝ) :
    ∃ r : Fin E.segs.length, ∀ g : StepFn E, liftK E g y = g r := by
  by_cases hy : y ∈ DivisionToolkit.unionSegIco E
  · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    exact ⟨r, fun g => DivisionToolkit.liftStepFn_on_seg hE g _ r hr⟩
  · refine ⟨⟨0, hlen⟩, fun g => ?_⟩
    unfold liftK
    rw [DivisionToolkit.liftStepFn_outside E g _ hy]
    unfold dflt
    rw [dite_eq_left hlen]

lemma liftK_of_empty {E : Chart} (hlen : ¬ 0 < E.segs.length) (g : StepFn E) (y : ℝ) :
    liftK E g y = 0 := by
  have h0 : E.segs.length = 0 := by omega
  unfold liftK DivisionToolkit.liftStepFn dflt
  rw [dite_eq_right hlen]
  have hU : DivisionToolkit.unionSegIco E = ∅ := by
    ext x
    simp only [DivisionToolkit.unionSegIco, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro r; exact absurd r.2 (by omega)
  have hsum : ∑ r : Fin E.segs.length, (DivisionToolkit.segIcoSet E r).indicator (fun _ => g r) y
      = 0 := Finset.sum_eq_zero fun r _ => absurd r.2 (by omega)
  rw [hsum]
  simp

/-- The lift is linear. -/
lemma liftK_lin {E : Chart} (hE : E.Valid) {m : ℕ} (c : Fin m → ℝ) (g : Fin m → StepFn E)
    (y : ℝ) :
    liftK E (fun r => ∑ t, c t * g t r) y = ∑ t, c t * liftK E (g t) y := by
  by_cases hlen : 0 < E.segs.length
  · obtain ⟨r, hr⟩ := liftK_eq_at hE hlen y
    rw [hr]
    exact Finset.sum_congr rfl fun t _ => by rw [hr]
  · rw [liftK_of_empty hlen]
    simp [liftK_of_empty hlen]

lemma liftK_const {E : Chart} (hE : E.Valid) (hlen : 0 < E.segs.length) (c : ℝ) (y : ℝ) :
    liftK E (fun _ => c) y = c := by
  obtain ⟨r, hr⟩ := liftK_eq_at hE hlen y
  rw [hr]

lemma liftK_nonneg {E : Chart} (hE : E.Valid) {g : StepFn E} (hg : ∀ r, 0 ≤ g r) (y : ℝ) :
    0 ≤ liftK E g y := by
  by_cases hlen : 0 < E.segs.length
  · obtain ⟨r, hr⟩ := liftK_eq_at hE hlen y
    rw [hr]; exact hg r
  · rw [liftK_of_empty hlen]

lemma liftK_zero {E : Chart} (y : ℝ) : liftK E (fun _ => 0) y = 0 := by
  unfold liftK DivisionToolkit.liftStepFn dflt
  simp

namespace K16

variable {I : DivIn k} {v : Fin k → CakeValuation}

/-- A bank with a positive buyer has a segment. -/
lemma segs_pos (hF : I.PlanFacts v) : 0 < I.E.segs.length := by
  obtain ⟨a, ha⟩ := DivIn.exists_pos hF
  have hu := (DivIn.pos_iff hF a).mp ha
  by_contra hne
  have h0 : I.E.segs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have : I.E.toSet = ∅ := by simp [Chart.toSet, h0]
  rw [this, (v a).val_empty] at hu
  exact lt_irrefl _ hu

variable (I)

lemma sum_order_baseStep {exc : Finset (Fin k)} (hF : I.PlanFacts v) (hk : 1 ≤ k)
    (r : Fin I.E.segs.length) :
    ((I.order exc).map fun c => baseStep I c r).sum = 1 := by
  unfold DivIn.order
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((DivIn.titleOrder exc).map ((fun c => baseStep I c r) ∘ Sum.inl)).sum =
      ∑ l, I.titleRate l r := by
    rw [DivIn.sum_titleOrder]; rfl
  have h2 : (I.leaders.map ((fun c => baseStep I c r) ∘ Sum.inr)).sum = I.nparts * I.γ₀ := by
    have : I.leaders.map ((fun c => baseStep I c r) ∘ Sum.inr) = I.leaders.map (fun _ => I.γ₀) :=
      List.map_congr_left fun a _ => rfl
    rw [this, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rfl
  rw [h1, h2]
  exact DivIn.titleRate_sum hF hk r

lemma sum_order_kap (exc : Finset (Fin k)) (hk : 1 ≤ k) :
    ((I.order exc).map fun c => kap I (Sum.inl c)).sum =
      2 * (I.posSet.card : ℝ) * lam k := by
  unfold DivIn.order
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((DivIn.titleOrder exc).map ((fun c => kap I (Sum.inl c)) ∘ Sum.inl)).sum =
      ∑ _l : Fin k, 2 * (I.posSet.card : ℝ) * lam k / k := by
    rw [DivIn.sum_titleOrder]
    rfl
  have h2 : (I.leaders.map ((fun c => kap I (Sum.inl c)) ∘ Sum.inr)).sum = 0 := by
    have : I.leaders.map ((fun c => kap I (Sum.inl c)) ∘ Sum.inr) =
        I.leaders.map (fun _ => (0 : ℝ)) :=
      List.map_congr_left fun a _ => rfl
    rw [this]; simp
  rw [h1, h2, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkR : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  field_simp

variable {I}

lemma f0_nonneg (hR : I.Recorded v) (hF : I.PlanFacts v)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hk : 1 ≤ k) (b : KBase k) (y : ℝ) :
    0 ≤ f0 I b y := by
  rcases b with c | l
  · rcases c with l | a
    · exact liftK_nonneg hR.E_valid (DivIn.titleRate_nonneg hR hF hk l) y
    · exact liftK_nonneg hR.E_valid (fun _ => (DivIn.γ₀_pos hF).le) y
  · exact liftK_nonneg hR.E_valid (fun r => hacct.1 l r) y

lemma lam_eq (k : ℕ) : lam k = PhysicalDivision.Lam 1000 DivisionToolkitV2.divD0 k := by
  rw [lam_def]; rfl

lemma lam_pos' (k : ℕ) : 0 < lam k := by rw [lam_eq]; exact lam_pos k

lemma lam_le_one' (k : ℕ) : lam k ≤ 1 := by rw [lam_eq]; exact lam_le_one k

lemma etaK_eq (I : DivIn k) :
    etaK I = PhysicalDivision.etaTol DivisionToolkitV2.divL0 DivisionToolkitV2.divD0 k
      I.plan.beta := by
  unfold etaK PhysicalDivision.etaTol
  rw [lam_def]; rfl

lemma deltaK_eq (I : DivIn k) :
    deltaK I = PhysicalDivision.deltaTol DivisionToolkitV2.divL0 DivisionToolkitV2.divD0 k
      I.plan.beta := by
  unfold deltaK PhysicalDivision.deltaTol
  rw [etaK_eq, lam_def]

/-- The option reserve fits under the balancing share: `2 p Λ / k ≤ eqShare`. -/
lemma kap_le_eqShare (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare) :
    2 * (I.posSet.card : ℝ) * lam k / k ≤ I.eqShare := by
  have h := DivIn.spare_left_gt hR hF hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (I.posSet.card : ℝ) ≤ k := by
    have := Finset.card_le_univ I.posSet
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hΛ := lam_pos' k
  have h2 : 2 * (I.posSet.card : ℝ) * lam k ≤ 2 * k * lam k := by nlinarith
  have h3 : 0 ≤ (k : ℝ) * lam k := by positivity
  unfold DivIn.eqShare
  rw [div_le_div_iff_of_pos_right hkR]
  linarith

lemma f1_nonneg (hR : I.Recorded v) (hF : I.PlanFacts v)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hk : 1 ≤ k)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare) (b : KBase k) (y : ℝ) :
    0 ≤ f1 I b y := by
  unfold f1
  rcases b with c | l
  · rcases c with l | a
    · obtain ⟨r, hr⟩ := liftK_eq_at hR.E_valid (segs_pos hF) y
      show 0 ≤ liftK I.E (I.titleRate l) y - 2 * (I.posSet.card : ℝ) * lam k / k
      rw [hr]
      have h1 := kap_le_eqShare hR hF hk hS
      have h2 := hF.f_nonneg l r
      have h3 := I.subsidy_nonneg l
      have h4 := DivIn.bonus_nonneg hF l
      unfold DivIn.titleRate DivIn.titleConst
      linarith
    · show 0 ≤ f0 I (Sum.inl (Sum.inr a)) y - 0
      rw [sub_zero]; exact f0_nonneg hR hF hacct hk _ y
  · show 0 ≤ f0 I (Sum.inr l) y - 0
    rw [sub_zero]; exact f0_nonneg hR hF hacct hk _ y

lemma sum_map_sub' {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum
  | [] => by simp
  | x :: L => by simp only [List.map_cons, List.sum_cons, sum_map_sub' f g L]; ring

lemma sum0 (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (exc : Finset (Fin k))
    (y : ℝ) : ((mkD I exc).ordB.map fun b => (mkD I exc).f₀ b y).sum = 1 := by
  obtain ⟨r, hr⟩ := liftK_eq_at hR.E_valid (segs_pos hF) y
  show (((I.order exc).map Sum.inl).map fun b => f0 I b y).sum = 1
  rw [List.map_map]
  have : (fun b => f0 I b y) ∘ (Sum.inl : SColor k → KBase k) = fun c => baseStep I c r := by
    funext c; exact hr _
  rw [this]
  exact sum_order_baseStep I hF hk r

lemma sum1 (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) (exc : Finset (Fin k))
    (y : ℝ) : ((mkD I exc).ordB.map fun b => (mkD I exc).f₁ b y).sum +
      2 * (mkD I exc).p * (mkD I exc).Λ = 1 := by
  have h0 := sum0 hR hF hk exc y
  show (((I.order exc).map Sum.inl).map fun b => f1 I b y).sum +
      2 * (I.posSet.card : ℝ) * lam k = 1
  change (((I.order exc).map Sum.inl).map fun b => f0 I b y).sum = 1 at h0
  rw [List.map_map] at h0 ⊢
  have : (fun b => f1 I b y) ∘ (Sum.inl : SColor k → KBase k) =
      fun c => f0 I (Sum.inl c) y - kap I (Sum.inl c) := rfl
  rw [this, sum_map_sub']
  rw [show ((fun b => f0 I b y) ∘ (Sum.inl : SColor k → KBase k)) =
    fun c => f0 I (Sum.inl c) y from rfl] at h0
  rw [h0, sum_order_kap I exc hk]
  ring

end K16

end LiftFacts

/-! ## Section 4: Parameters, the basis span, and the Section B.3 entrance -/

section Params

open OracleDivSetup

variable {k : ℕ}

namespace K16

variable (I : DivIn k) (exc : Finset (Fin k))

lemma mem_excD {c : KCol I exc} :
    c ∈ excD I exc ↔ (∃ l ∈ exc, c = Sum.inl (Sum.inl (Sum.inl l))) ∨
      (∃ l ∈ exc, c = Sum.inl (Sum.inr l)) := by
  unfold excD
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr ⟨l, hl, rfl⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr ⟨l, hl, rfl⟩

lemma title_mem_excD {l : Fin k} :
    (Sum.inl (Sum.inl (Sum.inl l)) : KCol I exc) ∈ excD I exc ↔ l ∈ exc := by
  rw [mem_excD]
  constructor
  · rintro (⟨l', hl', h⟩ | ⟨l', -, h⟩)
    · simp only [Sum.inl.injEq] at h; rw [h]; exact hl'
    · simp at h
  · intro hl; exact Or.inl ⟨l, hl, rfl⟩

lemma bank_not_mem_excD {a : Fin k} :
    (Sum.inl (Sum.inl (Sum.inr a)) : KCol I exc) ∉ excD I exc := by
  rw [mem_excD]
  rintro (⟨l', -, h⟩ | ⟨l', -, h⟩) <;> simp at h

lemma phantom_mem_excD {l : Fin k} :
    (Sum.inl (Sum.inr l) : KCol I exc) ∈ excD I exc ↔ l ∈ exc := by
  rw [mem_excD]
  constructor
  · rintro (⟨l', -, h⟩ | ⟨l', hl', h⟩)
    · simp at h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]; exact hl'
  · intro hl; exact Or.inr ⟨l, hl, rfl⟩

lemma option_not_mem_excD {x : Bool × Fin (mkD I exc).p} :
    (Sum.inr x : KCol I exc) ∉ excD I exc := by
  rw [mem_excD]
  rintro (⟨l', -, h⟩ | ⟨l', -, h⟩) <;> simp at h

lemma excD_card_le : (excD I exc).card ≤ 2 * exc.card := by
  unfold excD
  calc _ ≤ (exc.image fun l => (Sum.inl (Sum.inl (Sum.inl l)) : KCol I exc)).card +
        (exc.image fun l => (Sum.inl (Sum.inr l) : KCol I exc)).card := Finset.card_union_le _ _
    _ ≤ exc.card + exc.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * exc.card := by ring

lemma excD_card_le_rpow (hk2 : 2 ≤ k) (hexc : exc.card ≤ 2 * H_levels k + 4) :
    (excD I exc).card ≤ 200 * ⌈(k : ℝ) ^ ((1 : ℝ) / 20)⌉₊ := by
  have h1 := (DivisionToolkitV2.H_levels_bound_div hk2).1
  have h2 := excD_card_le I exc
  omega

/-- The basis-size bounds of Section B.1 with `d₀ = 7`. -/
lemma sigma7K (hk2 : 2 ≤ k) (hexc : exc.card ≤ 2 * H_levels k + 4) :
    (excD I exc).card * BmaxK I exc + 4 * k * (7 + 4) ≤ sigK k ∧
    BmaxK I exc * (thrK k + 1) ≤ sigK k ∧
    ((2 * BmaxK I exc * k : ℕ) : ℝ) ≤ (k : ℝ) ^ DivisionToolkitV2.divBDeg ∧
    (BmaxK I exc : ℝ) ≤ PhysicalDivision.P0 DivisionToolkitV2.divL0 k :=
  OracleDivSetup.sigma_and_Bmax_bounds7 (d₀' := 7) hk2 le_rfl
    (excD_card_le_rpow I exc hk2 hexc)

lemma BcK_le (c : KCol I exc) : BcK I exc c ≤ BmaxK I exc := by
  unfold BcK BmaxK; split_ifs <;> omega

lemma sum_BcK_eq : ∀ L : List (KCol I exc),
    (L.map (BcK I exc)).sum =
      9 * L.length + (excD I exc).card * (L.filter fun c => decide (c ∈ excD I exc)).length
  | [] => by simp
  | c :: L => by
      rw [List.map_cons, List.sum_cons, sum_BcK_eq L, List.filter_cons, List.length_cons]
      unfold BcK
      by_cases hc : c ∈ excD I exc
      · simp only [hc, ↓reduceIte, decide_true, List.length_cons]; ring
      · simp only [hc, ↓reduceIte, decide_false, Bool.false_eq_true]; ring

lemma sum_BcK_le (L : List (KCol I exc)) (hL : L.Nodup) :
    (L.map (BcK I exc)).sum ≤
      9 * L.length + (excD I exc).card * (excD I exc).card := by
  rw [sum_BcK_eq]
  have : (L.filter fun c => decide (c ∈ excD I exc)).length ≤ (excD I exc).card := by
    rw [← List.toFinset_card_of_nodup (hL.filter _)]
    refine Finset.card_le_card fun c hc => ?_
    have := (List.mem_filter.mp (List.mem_toFinset.mp hc)).2
    simpa using this
  have := Nat.mul_le_mul_left (excD I exc).card this
  omega

lemma ordB_length_le : (mkD I exc).ordB.length ≤ 2 * k := by
  show ((I.order exc).map Sum.inl).length ≤ 2 * k
  rw [List.length_map, DivIn.length_order]
  have := I.nparts_le; omega

lemma p_le : (mkD I exc).p ≤ k := by
  show I.posSet.card ≤ k
  simpa using Finset.card_le_univ I.posSet

lemma ordB_nodup : (mkD I exc).ordB.Nodup :=
  (I.order_nodup exc).map Sum.inl_injective

lemma sumBc_le (hk2 : 2 ≤ k) (hexc : exc.card ≤ 2 * H_levels k + 4)
    (opt : Option ((ℝ → ℝ) × ℝ)) :
    (((mkD I exc).order opt).map (BcK I exc)).sum ≤ sigK k := by
  have h1 := sum_BcK_le I exc _ ((mkD I exc).order_nodup (ordB_nodup I exc) opt)
  have h2 := PhysicalDivision.order_length_le (mkD I exc) opt
  have h3 := ordB_length_le I exc
  have h4 := p_le I exc
  have h5 := (sigma7K I exc hk2 hexc).1
  unfold BmaxK at h5
  nlinarith

variable {I exc}

lemma beta_pos_of (hF : I.PlanFacts v) : 0 < I.plan.beta := hF.beta_pos

/-- The test thresholds `e_f ≤ e_o` (Section B.1). -/
lemma eF_facts (hF : I.PlanFacts v) (hk2 : 2 ≤ k) (hβ : lam k ^ 30 ≤ I.plan.beta) :
    0 < (mkD I exc).eF ∧ (mkD I exc).eF ≤ (mkD I exc).eO ∧ 0 < (mkD I exc).eO ∧
      (mkD I exc).eF < 8 ∧ 8 / (mkD I exc).eF ≤ (k : ℝ) ^ DivisionToolkitV2.divBErr := by
  have hσ1 : 1 ≤ sigK k := by unfold sigK DivisionToolkitV2.divSigma0; omega
  rw [lam_def] at hβ
  have h := DivisionToolkitV2.eF_bounds_div (σ := sigK k) hk2 hβ (DivIn.beta_le_one hF) hσ1
    (le_of_eq rfl)
  show 0 < deltaK I / (sigK k : ℝ) ∧ deltaK I / (sigK k : ℝ) ≤ etaK I / (sigK k : ℝ) ∧
    0 < etaK I / (sigK k : ℝ) ∧ deltaK I / (sigK k : ℝ) < 8 ∧
    8 / (deltaK I / (sigK k : ℝ)) ≤ (k : ℝ) ^ DivisionToolkitV2.divBErr
  rw [deltaK_eq, etaK_eq]
  exact h

lemma etaK_pos (hF : I.PlanFacts v) : 0 < etaK I := by
  unfold etaK
  have := lam_pos' k; have := DivIn.γ₀_pos hF
  positivity

end K16

end Params

/-! ### The basis span of Section B.1 with `d₀ = 7` -/

section Span

open OracleDivSetup

variable {k : ℕ}

/-- `F` is a combination of the seven functions `w` on the whole line. -/
def InSpan7 (w : Fin 7 → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ a : Fin 7 → ℝ, ∀ y, F y = ∑ t, a t * w t y

lemma InSpan7.add {w : Fin 7 → ℝ → ℝ} {F G : ℝ → ℝ} (hF : InSpan7 w F) (hG : InSpan7 w G) :
    InSpan7 w (fun y => F y + G y) := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  refine ⟨fun t => a t + b t, fun y => ?_⟩
  show F y + G y = ∑ t, (a t + b t) * w t y
  rw [ha, hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma InSpan7.smul {w : Fin 7 → ℝ → ℝ} {F : ℝ → ℝ} (c : ℝ) (hF : InSpan7 w F) :
    InSpan7 w (fun y => c * F y) := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun t => c * a t, fun y => ?_⟩
  show c * F y = ∑ t, (c * a t) * w t y
  rw [ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma InSpan7.zero (w : Fin 7 → ℝ → ℝ) : InSpan7 w (fun _ => 0) :=
  ⟨fun _ => 0, fun y => by simp⟩

lemma InSpan7.congr {w : Fin 7 → ℝ → ℝ} {F G : ℝ → ℝ} (hF : InSpan7 w F) (h : ∀ y, G y = F y) :
    InSpan7 w G := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨a, fun y => by rw [h, ha]⟩

/-- The seven test functions: the six lifted basis functions and the statistic `Q`. -/
noncomputable def w7 {E : Chart} (basis : Fin 6 → StepFn E) (Q : ℝ → ℝ) : Fin 7 → ℝ → ℝ :=
  fun t => if h : t.1 < 6 then liftK E (basis ⟨t.1, h⟩) else Q

lemma inSpan7_of {E : Chart} (basis : Fin 6 → StepFn E) (Q : ℝ → ℝ) {F : ℝ → ℝ}
    (c : Fin 6 → ℝ) (c' : ℝ)
    (h : ∀ y, F y = ∑ i, c i * liftK E (basis i) y + c' * Q y) :
    InSpan7 (w7 basis Q) F := by
  refine ⟨fun t => if h : t.1 < 6 then c ⟨t.1, h⟩ else c', fun y => ?_⟩
  rw [h, Fin.sum_univ_castSucc (n := 6)]
  simp [w7]

lemma inSpan7_lift {E : Chart} (hE : E.Valid) (basis : Fin 6 → StepFn E) (Q : ℝ → ℝ)
    {g : StepFn E} (hg : g ∈ Submodule.span ℝ (Set.range basis)) :
    InSpan7 (w7 basis Q) (liftK E g) := by
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span hg
  refine inSpan7_of basis Q c 0 fun y => ?_
  have : g = fun r => ∑ t, c t * basis t r := funext hc
  rw [this, liftK_lin hE]
  simp

lemma inSpan7_const {E : Chart} (hE : E.Valid) (hlen : 0 < E.segs.length)
    (basis : Fin 6 → StepFn E) (Q : ℝ → ℝ) (hone : (1 : StepFn E) ∈ Submodule.span ℝ (Set.range basis))
    (c : ℝ) : InSpan7 (w7 basis Q) (fun _ => c) := by
  have h1 := inSpan7_lift hE basis Q hone
  refine (h1.smul c).congr fun y => ?_
  have : liftK E (1 : StepFn E) y = 1 := liftK_const hE hlen 1 y
  rw [this, mul_one]

lemma inSpan7_Q {E : Chart} (basis : Fin 6 → StepFn E) (Q : ℝ → ℝ) :
    InSpan7 (w7 basis Q) Q :=
  inSpan7_of basis Q 0 1 fun y => by simp

end Span

/-! ### The selector and the Section B.3 entrance -/

section SelCtx

open OracleDivSetup

variable {k : ℕ}

namespace K16

variable {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}

lemma excFirstK (opt : Option ((ℝ → ℝ) × ℝ)) :
    PhysicalDivision.ExcFirst (excD I exc) ((mkD I exc).order opt) := by
  obtain ⟨l₁, l₂, hord, h₁, h₂⟩ := I.excFirst exc
  have hin : ∀ c ∈ l₁, (Sum.inl (Sum.inl c) : KCol I exc) ∈ excD I exc := by
    intro c hc
    have := h₁ c hc
    simp only [DivIn.excColors, Finset.mem_map, Function.Embedding.inl_apply] at this
    obtain ⟨l, hl, rfl⟩ := this
    exact (title_mem_excD I exc).mpr hl
  have hout : ∀ c ∈ l₂, (Sum.inl (Sum.inl c) : KCol I exc) ∉ excD I exc := by
    intro c hc
    have := h₂ c hc
    rcases c with l | a
    · rw [title_mem_excD]
      intro hl; apply this
      simp only [DivIn.excColors, Finset.mem_map, Function.Embedding.inl_apply]
      exact ⟨l, hl, rfl⟩
    · exact bank_not_mem_excD I exc
  have hbase : ((I.order exc).map Sum.inl).map (Sum.inl : KBase k → KCol I exc) =
      l₁.map (fun c => Sum.inl (Sum.inl c)) ++ l₂.map (fun c => Sum.inl (Sum.inl c)) := by
    rw [hord, List.map_map, List.map_append]; rfl
  cases opt with
  | none =>
      refine ⟨l₁.map (fun c => Sum.inl (Sum.inl c)), l₂.map (fun c => Sum.inl (Sum.inl c)),
        hbase, ?_, ?_⟩
      · intro c hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; exact hin c' hc'
      · intro c hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; exact hout c' hc'
  | some qc =>
      refine ⟨l₁.map (fun c => Sum.inl (Sum.inl c)),
        l₂.map (fun c => Sum.inl (Sum.inl c)) ++ (mkD I exc).optList.map Sum.inr, ?_, ?_, ?_⟩
      · show ((I.order exc).map Sum.inl).map Sum.inl ++ (mkD I exc).optList.map Sum.inr = _
        rw [hbase, List.append_assoc]
      · intro c hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; exact hin c' hc'
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; exact hout c' hc'
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; exact option_not_mem_excD I exc

/-- The statistic of an option, `0` on a first attempt. -/
noncomputable def optQ : Option ((ℝ → ℝ) × ℝ) → ℝ → ℝ
  | some (Q, _) => Q
  | none => fun _ => 0

lemma f0_inSpan (hR : I.Recorded v)
    {basis : Fin 6 → StepFn I.E} (hone : (1 : StepFn I.E) ∈ Submodule.span ℝ (Set.range basis))
    (hspan : ∀ b : Fin k, b ∉ exc → I.plan.f b ∈ Submodule.span ℝ (Set.range basis))
    (hzero : ∀ b : Fin k, b ∉ exc → ∀ r : Fin I.E.segs.length, I.acct.refund b r = 0)
    (Q : ℝ → ℝ) (b : KBase k) (hb : (Sum.inl b : KCol I exc) ∉ excD I exc) :
    InSpan7 (w7 basis Q) (f0 I b) := by
  have hE := hR.E_valid
  rcases b with c | l
  · rcases c with l | a
    · have hl : l ∉ exc := fun h => hb ((title_mem_excD I exc).mpr h)
      have hmem : I.titleRate l ∈ Submodule.span ℝ (Set.range basis) := by
        have : I.titleRate l = I.plan.f l + I.titleConst l • (1 : StepFn I.E) := by
          funext r; simp [DivIn.titleRate]
        rw [this]
        exact Submodule.add_mem _ (hspan l hl) (Submodule.smul_mem _ _ hone)
      exact inSpan7_lift hE basis Q hmem
    · have hmem : (fun _ => I.γ₀ : StepFn I.E) ∈ Submodule.span ℝ (Set.range basis) := by
        have : (fun _ => I.γ₀ : StepFn I.E) = I.γ₀ • (1 : StepFn I.E) := by
          funext r; simp
        rw [this]
        exact Submodule.smul_mem _ _ hone
      exact inSpan7_lift hE basis Q hmem
  · have hl : l ∉ exc := fun h => hb ((phantom_mem_excD I exc).mpr h)
    have h0 : I.acct.refund l = 0 := funext (hzero l hl)
    have hmem : I.acct.refund l ∈ Submodule.span ℝ (Set.range basis) := by
      rw [h0]; exact Submodule.zero_mem _
    exact inSpan7_lift hE basis Q hmem

/-- **The selector contract** (Section B.1 with `d₀ = 7`): the rates of every color outside the
exceptional ones lie in the span of the six lifted basis functions and the option statistic. -/
lemma selK (hR : I.Recorded v) (hF : I.PlanFacts v)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hk : 1 ≤ k)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc) (opt : Option ((ℝ → ℝ) × ℝ))
    (hopt : ∀ Q c₀, opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) :
    DivisionToolkitV2.StepSelOKOn ((mkD I exc).order opt) ((mkD I exc).rates opt)
      (PhysicalDivision.cramerSel ((mkD I exc).rates opt)) (BcK I exc) := by
  obtain ⟨-, hzero, basis, hone, hspan⟩ := hexc
  have hf := (mkD I exc).rates_nonneg (f0_nonneg hR hF hacct hk) (f1_nonneg hR hF hacct hk hS)
    (lam_pos' k).le hopt
  have hlen := segs_pos hF
  have hw : ∀ c, c ∉ excD I exc → ∃ a : Fin 7 → ℝ, ∀ y,
      (mkD I exc).rates opt c y = ∑ t, a t * w7 basis (optQ opt) t y := by
    intro c hc
    rcases c with b | x
    · have h0 := f0_inSpan (exc := exc) hR hone hspan hzero (optQ opt) b hc
      cases opt with
      | none => exact h0
      | some qc =>
          have h1 := h0.add (inSpan7_const hR.E_valid hlen basis (optQ (some qc)) hone (-kap I b))
          exact h1.congr fun y => by
            show f0 I b y - kap I b = f0 I b y + -kap I b
            ring
    · cases opt with
      | none => exact (InSpan7.zero _).congr fun y => rfl
      | some qc =>
          obtain ⟨Q, c₀⟩ := qc
          have h1 := (inSpan7_const hR.E_valid hlen basis Q hone
            (lam k * (1 - (if x.1 then 1 else -1) * c₀ / 4))).add
            ((inSpan7_Q basis Q).smul (lam k * (if x.1 then 1 else -1) / 4))
          exact h1.congr fun y => by
            show lam k * (1 + (if x.1 then 1 else -1) * (Q y - c₀) / 4) = _
            ring
  exact DivisionToolkitV2.stepSelOKOn_cramerSel_of_dim hf (excD I exc) (w7 basis (optQ opt)) hw
    (excFirstK opt)

/-- `∫_U lift(g) dv = ∫_E g dv`. -/
lemma int_liftK (hR : I.Recorded v) (g : StepFn I.E) (j : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, liftK I.E g x ∂(v j).measure =
      stepIntegral I.E g (v j) := by
  obtain ⟨-, -, -, -, -, -, hint, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := KBase k) hR.E_valid hR.bvals
  exact hint g (dflt g) j

lemma stepIntegral_residual (hR : I.Recorded v) (j : Fin k) :
    stepIntegral I.E (fun r => 1 - ∑ b : Fin k, I.acct.refund b r) (v j) =
      (v j).val I.E.toSet - ∑ b : Fin k, stepIntegral I.E (I.acct.refund b) (v j) := by
  rw [← stepIntegral_one hR.E_valid (v j)]
  unfold stepIntegral
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Pi.one_apply]
  rw [Finset.sum_comm]

/-- **The Section B.3 entrance is valid**: the restored bank with its unspent account meets the
entrance hypotheses of the refund-enabled call. -/
lemma ctxValid (hR : I.Recorded v) (hF : I.PlanFacts v) (hk2 : 2 ≤ k)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hβ : lam k ^ 30 ≤ I.plan.beta)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc) :
    (mkCtx I exc).Valid v := by
  obtain ⟨hnn, hw, hres, -, hM, hshort⟩ := hacct
  have hk1 : 1 ≤ k := by omega
  have hE := hR.E_valid
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hwpos : 0 < I.acct.w_star := lt_of_lt_of_le (by positivity) hw
  have hb3 := DivisionToolkitV2.b3_param_bounds_div (β := I.plan.beta) (rstar := 1) hk2
    (by rw [lam_def] at hβ; exact hβ)
    (by
      have : (1 : ℝ) ≤ (MeasuredGap.bigN k : ℝ) ^ DivisionToolkitV2.divDRstar := by
        unfold MeasuredGap.bigN; push_cast
        exact one_le_pow₀ (by linarith)
      exact inv_le_one_of_one_le₀ this)
  refine
    { k_ge := hk2
      τ_pos := by
        show 0 < PhysicalDivision.tauK k
        unfold PhysicalDivision.tauK PhysicalDivision.bigN; positivity
      d_pos := by
        show 0 < etaK I / PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^
          (DivisionToolkitV2.divA0 + 7) / ((k : ℝ) + 1)
        rw [etaK_eq]; exact hb3.1
      rstar_pos := lt_min hwpos one_pos
      rstar_le := min_le_right _ _
      refund_nonneg := fun l y => liftK_nonneg hE (fun r => hnn l r) y
      refund_zero := fun l hl y => by
        show liftK I.E (I.acct.refund l) y = 0
        have : I.acct.refund l = fun _ => 0 := funext (hexc.2.1 l hl)
        rw [this, liftK_zero]
      refund_card_le := hexc.1.trans (DivisionToolkitV2.H_levels_bound_div hk2).1
      residual_ge := fun y hy => ?_
      pos_ne := ?_
      pos_iff := fun i => ?_
      G_pos_ok := fun e he => (Finset.mem_filter.mp he).2
      M_open := fun i hi => Finset.mem_filter.mpr ⟨hM i, hi, by
        show I.acct.M_acct.symm (I.acct.M_acct i) ∈ I.posSet
        rw [Equiv.symm_apply_apply]; exact hi⟩
      entry := fun i hi => ?_ }
  · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    have hval : ∀ l, liftK I.E (I.acct.refund l) y = I.acct.refund l r := fun l =>
      DivisionToolkit.liftStepFn_on_seg hE _ _ r hr
    show min I.acct.w_star 1 ≤ 1 - ∑ l : Fin k, liftK I.E (I.acct.refund l) y
    simp_rw [hval]
    exact (min_le_left _ _).trans (hres r)
  · obtain ⟨a, ha⟩ := DivIn.exists_pos hF
    exact ⟨a, DivIn.mem_posSet.mpr ha⟩
  · show i ∈ I.posSet ↔ 0 < (v i).val (DivisionToolkit.unionSegIco I.E)
    rw [DivIn.mem_posSet, DivIn.pos_iff hF, DivIn.val_union_eq hR]
  · -- the entrance shortfall
    have hA : (fun i' l' => (mkCtx I exc).A₀ i' l' +
        ∫ x in (mkCtx I exc).U, (mkCtx I exc).refund l' x ∂(v i').measure) =
        fun a' b' => I.preScores a' b' + stepIntegral I.E (I.acct.refund b') (v a') := by
      funext a' b'
      show I.preScores a' b' + ∫ x in DivisionToolkit.unionSegIco I.E,
        liftK I.E (I.acct.refund b') x ∂(v a').measure = _
      rw [int_liftK hR]
    have hB : (v i).val (mkCtx I exc).U - ∑ l' : Fin k,
        ∫ x in (mkCtx I exc).U, (mkCtx I exc).refund l' x ∂(v i).measure =
        stepIntegral I.E (fun r => 1 - ∑ b : Fin k, I.acct.refund b r) (v i) := by
      show (v i).val (DivisionToolkit.unionSegIco I.E) - ∑ l' : Fin k,
        ∫ x in DivisionToolkit.unionSegIco I.E, liftK I.E (I.acct.refund l') x ∂(v i).measure = _
      rw [stepIntegral_residual hR, DivIn.val_union_eq hR]
      simp_rw [int_liftK hR]
    rw [hA, hB]
    set Aeff : Fin k → Fin k → ℝ :=
      fun a' b' => I.preScores a' b' + stepIntegral I.E (I.acct.refund b') (v a')
    have h0 : 0 ≤ I.G.rowShortfall Aeff I.acct.M_acct i := by
      have := BipOpenGraph.sub_le_rowShortfall Aeff I.acct.M_acct (hM i)
      linarith
    have h1 : (gPos I).rowShortfall Aeff I.acct.M_acct i ≤
        I.G.rowShortfall Aeff I.acct.M_acct i :=
      DivIn.rowShortfall_le_of _ _ i h0 fun l hl =>
        BipOpenGraph.sub_le_rowShortfall Aeff I.acct.M_acct (Finset.mem_filter.mp hl).1
    have h2 := hshort i
    have hX : 0 ≤ stepIntegral I.E (fun r => 1 - ∑ b : Fin k, I.acct.refund b r) (v i) :=
      stepIntegral_nonneg _ (fun r => hwpos.le.trans (hres r)) _
    have hτ : tauParam k ≤ ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
      unfold tauParam MeasuredGap.bigN
      push_cast
      have hN : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN (by norm_num))
    calc (gPos I).rowShortfall Aeff I.acct.M_acct i
        ≤ I.G.rowShortfall Aeff I.acct.M_acct i := h1
      _ ≤ tauParam k * stepIntegral I.E (fun r => 1 - ∑ b : Fin k, I.acct.refund b r) (v i) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hτ hX

end K16

end SelCtx

/-! ## Section 5: The hypotheses of the division -/

section Hyp

open OracleDivSetup

variable {k : ℕ}

namespace K16

variable {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}

lemma bigLeader_spec (hF : I.PlanFacts v) :
    ∃ a, bigLeader I = some a ∧ a ∈ I.leaders ∧
      ∀ a' ∈ I.leaders, (I.members a').card ≤ (I.members a).card := by
  have hne : I.leaders.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := DivIn.exists_pos hF
    obtain ⟨a₀, ha₀, -⟩ := I.exists_leader ha
    exact ⟨a₀, List.mem_toFinset.mpr ha₀⟩
  obtain ⟨a, ha, hmax⟩ := I.leaders.toFinset.exists_max_image (fun a => (I.members a).card) hne
  have h : ∃ a ∈ I.leaders, ∀ a' ∈ I.leaders, (I.members a').card ≤ (I.members a).card :=
    ⟨a, List.mem_toFinset.mp ha, fun a' ha' => hmax a' (List.mem_toFinset.mpr ha')⟩
  refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  unfold bigLeader; rw [dite_eq_left h]

lemma bigC_sub (hF : I.PlanFacts v) : bigC I ⊆ I.posSet := by
  obtain ⟨a, ha, hal, -⟩ := bigLeader_spec hF
  unfold bigC; rw [ha]
  intro b hb
  have hpb : I.plan.part b = I.plan.part a := by
    simpa [DivIn.members] using hb
  rw [DivIn.mem_posSet, hpb]
  exact ((I.mem_leaders).mp hal).1

/-- The largest positive part is at least as large as every part. -/
lemma members_le_bigC (hF : I.PlanFacts v) {a : Fin k} (ha : a ∈ I.leaders) :
    (I.members a).card ≤ (bigC I).card := by
  obtain ⟨b, hb, -, hmax⟩ := bigLeader_spec hF
  unfold bigC; rw [hb]
  exact hmax a ha

lemma sigK_pos (hk : 1 ≤ k) : 1 ≤ sigK k := by
  unfold sigK DivisionToolkitV2.divSigma0; omega

/-- **The hypotheses of the step-aware division** for `k ≥ 16`. -/
theorem stepDivHyp (hR : I.Recorded v) (hF : I.PlanFacts v) (hk16 : 16 ≤ k)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hβ : lam k ^ 30 ≤ I.plan.beta)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare) (hexc : I.ExcOK (2 * H_levels k + 4) exc) :
    DivisionToolkitV2.StepDivHyp v (mkD I exc) (mkEnv I exc) (oracleK I exc)
      PhysicalDivision.cramerSel (b3K I exc) (post3K I exc v)
      (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (fun R => R < thrK k) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have heF := eF_facts (exc := exc) hF hk2 hβ
  have hσ7 := sigma7K I exc hk2 hexc.1
  have hctx := ctxValid hR hF hk2 hacct hβ hexc
  have hβ' : (PhysicalDivision.Lam DivisionToolkitV2.divL0 DivisionToolkitV2.divD0 k) ^ 30 ≤
      I.plan.beta := by rw [lam_def] at hβ; exact hβ
  have hwpos : 0 < I.acct.w_star := lt_of_lt_of_le (by positivity) hacct.2.1
  have hr_ge : ((MeasuredGap.bigN k : ℝ) ^ DivisionToolkitV2.divDRstar)⁻¹ ≤
      (mkCtx I exc).rstar := by
    show _ ≤ min I.acct.w_star 1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hN : (1 : ℝ) ≤ (MeasuredGap.bigN k : ℝ) ^ DivisionToolkitV2.divDRstar := by
      unfold MeasuredGap.bigN; push_cast
      exact one_le_pow₀ (by linarith)
    refine le_min ?_ (inv_le_one_of_one_le₀ hN)
    have h := hacct.2.1
    have heq : ((MeasuredGap.bigN k : ℝ) ^ DivisionToolkitV2.divDRstar)⁻¹ =
        (1000 * (k : ℝ)) ^ (-((84 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      unfold MeasuredGap.bigN DivisionToolkitV2.divDRstar
      push_cast; rfl
    rw [heq]; exact h
  have hb3 := DivisionToolkitV2.b3_param_bounds_div hk2 hβ' hr_ge
  refine
    { k_pos := hk1
      tot_eq := fun j => by
        show I.tot j = (v j).val (DivisionToolkit.unionSegIco I.E)
        rw [DivIn.tot_eq hR, DivIn.val_union_eq hR]
      tot_pos := fun j hj => by
        show 0 < I.tot j
        rw [DivIn.tot_eq hR]
        exact (DivIn.pos_iff hF j).mp (DivIn.mem_posSet.mp hj)
      C_sub := bigC_sub hF
      ordB_nodup := ordB_nodup I exc
      ordB_ne := by
        show (I.order exc).map Sum.inl ≠ []
        simpa using I.order_ne_nil hk1 exc
      f₀_nonneg := f0_nonneg hR hF hacct hk1
      f₁_nonneg := f1_nonneg hR hF hacct hk1 hS
      Λ_nonneg := (lam_pos' k).le
      f₁_shift := ⟨kap I, fun b y => rfl⟩
      sum₀ := sum0 hR hF hk1 exc
      sum₁ := sum1 hR hF hk1 exc
      eF_nonneg := heF.1.le
      eF_le := heF.2.1
      eO_pos := heF.2.2.1
      Bc_le := BcK_le I exc
      cost_mono := DivisionToolkitV2.concreteStepRoundCost_mono _ _ k
      ends_mono := DivisionToolkitV2.concreteStepRoundEnds_mono _ _
      adm := fun R h => h
      oracle := DivisionToolkitV2.concreteStepRoundOracle_spec v heF.1 heF.2.2.2.1 hσ7.2.2.1
        heF.2.2.2.2
      sel := fun opt hopt => selK hR hF hacct hk1 hS hexc opt hopt
      iter := fun B R => DivisionToolkitV2.concreteStepRound_iter _ _ k B R
      sumBc := sumBc_le I exc hk2 hexc.1
      Bmax_thr := hσ7.2.1
      L₀_ge := by show 2 ≤ DivisionToolkitV2.divL0; unfold DivisionToolkitV2.divL0; norm_num
      η_pos := etaK_pos hF
      G_eq := rfl
      d_eq := rfl
      width := ?_
      thr_ge := DivisionToolkitV2.thr_ge_four_of_ge_16 hk16
      b3 := ?_ }
  · have h := DivisionToolkitV2.width_bound_div (σ := sigK k) (β := I.plan.beta) hk2 hF.beta_pos
      (sigK_pos hk1) le_rfl hσ7.2.2.2 (ordB_length_le I exc) (p_le I exc)
    show etaK I / PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^ DivisionToolkitV2.divA0 ≤
      3 * (etaK I / (sigK k : ℝ)) / (8 * (k : ℝ) * ((mkEnv I exc).Nglob : ℝ))
    rw [etaK_eq]
    exact h
  · have hd : 1 / (mkCtx I exc).d_min ≤ (k : ℝ) ^ DivisionToolkitV2.divDGamma := by
      show 1 / (etaK I / PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^
        (DivisionToolkitV2.divA0 + 7) / ((k : ℝ) + 1)) ≤ _
      rw [etaK_eq]; exact hb3.2.1
    exact DivisionToolkitV2.concreteDivB3Refund_measured_spec (Color := KCol I exc) hctx
      (mkD I exc).f₀ (fun l _ => ⟨Sum.inr l, rfl⟩) hd hb3.2.2.1 hb3.2.2.2

end K16

end Hyp

/-! ## Section 6: A first-attempt success is a valid division

The validity proof of the bounded-population division (`OracleDivSetup.DivIn.resultOf_valid`)
uses of the final chart only that it is a correct recorded chart of the bank, owned by the colors
of the setup, with every color granted within `δ` of its intended total. Its chart-length field
`Final.len` is used only for the segment count. We restate it without that field (`FinalK`) and
repeat the proof, with the query bound of Section B.5 in place of a constant. -/

section FirstValid

open OracleDivSetup OracleDivSetup.DivIn

variable {k : ℕ}

namespace K16

/-- What the validity proof uses about the final recorded chart `L` of a completed attempt. -/
structure FinalK (I : DivIn k) (v : Fin k → CakeValuation) (exc : Finset (Fin k))
    (L : List (PhysicalDivision.RPiece k (SColor k))) : Prop where
  ok : PhysicalDivision.ChartOK v L
  cover : PhysicalDivision.chartSet (PhysicalDivision.geo L) = DivisionToolkit.unionSegIco I.E
  owned : ∀ s ∈ PhysicalDivision.geo L, ∃ c ∈ I.order exc, s.own = some c
  acc : ∀ j ∈ I.posSet, ∀ c ∈ I.order exc,
    |(v j).val (PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L)) -
        ∫ x in DivisionToolkit.unionSegIco I.E, I.rate c x ∂(v j).measure| ≤
      I.δ * (v j).val (DivisionToolkit.unionSegIco I.E)

variable {I : DivIn k} {v : Fin k → CakeValuation}

lemma ownSet_sub_UK {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : FinalK I v exc L) (o : Option (SColor k)) :
    PhysicalDivision.ownSet o (PhysicalDivision.geo L) ⊆ DivisionToolkit.unionSegIco I.E := by
  rw [← hL.cover]; exact PhysicalDivision.ownSet_subset_chartSet o _

lemma extra_disjK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L)
    (o : Option (SColor k)) (b : Fin k) :
    Disjoint (PhysicalDivision.ownSet o (PhysicalDivision.geo L)) (I.extraSet b) := by
  unfold extraSet
  split_ifs
  · exact (remPts_facts hR).2.2.1.mono_left (ownSet_sub_UK hL o)
  · exact disjoint_empty _

lemma grantList_validK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) (b : Fin k) :
    ∀ s ∈ (colorChart L (Sum.inl b)).segs ++
      (if b.1 = 0 then DivisionToolkit.remPtsList I.E else []), s.Valid := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact (colorChart_valid hL.ok.1 _).1 s hs
  · split_ifs at hs
    · exact (remPts_facts hR).1 s hs
    · simp at hs

lemma grantChart_validK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) (b : Fin k) :
    (I.grantChart L b).Valid := by
  refine DivisionToolkit.canonicalizeChart_valid (grantList_validK hR hL b) ?_
  rw [List.pairwise_append]
  refine ⟨(colorChart_valid hL.ok.1 _).2.imp fun h => h.disjoint, ?_, fun s hs t ht => ?_⟩
  · split_ifs
    · exact (remPts_facts hR).2.1
    · exact List.Pairwise.nil
  · split_ifs at ht with h0
    · have hs' : s.toSet ⊆ PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L) := by
        rw [← colorChart_toSet]
        exact fun x hx => Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩
      have ht' : t.toSet ⊆ I.extraSet b := by
        unfold extraSet; rw [ite_eq_left h0]
        exact fun x hx => Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩
      exact (extra_disjK hR hL _ b).mono hs' ht'
    · simp at ht

lemma grantChart_toSetK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) (b : Fin k) :
    (I.grantChart L b).toSet =
      PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L) ∪ I.extraSet b := by
  unfold grantChart
  rw [DivisionToolkit.canonicalizeChart_toSet (grantList_validK hR hL b),
    DivisionToolkit.segListSet_append, ← DivisionToolkit.chart_toSet_eq_segListSet,
    colorChart_toSet]
  unfold extraSet
  split_ifs <;> simp

lemma extra_sub (hR : I.Recorded v) (b : Fin k) : I.extraSet b ⊆ I.E.toSet := by
  unfold extraSet
  split_ifs
  · rw [← (remPts_facts hR).2.2.2.1]; exact Set.subset_union_right
  · exact Set.empty_subset _

lemma ownSet_sub_EK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L)
    (o : Option (SColor k)) :
    PhysicalDivision.ownSet o (PhysicalDivision.geo L) ⊆ I.E.toSet := by
  rw [← (remPts_facts hR).2.2.2.1]
  exact (ownSet_sub_UK hL o).trans Set.subset_union_left

lemma grant_subK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) (b : Fin k) :
    (I.grantChart L b).toSet ⊆ I.E.toSet := by
  rw [grantChart_toSetK hR hL]
  exact Set.union_subset (ownSet_sub_EK hR hL _) (extra_sub hR b)

/-- The extra endpoints are a null set: a grant is worth what its pieces are worth. -/
lemma grant_valK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) (j b : Fin k) :
    (v j).val (I.grantChart L b).toSet =
      (v j).val (PhysicalDivision.ownSet (some (Sum.inl b)) (PhysicalDivision.geo L)) := by
  rw [grantChart_toSetK hR hL, (v j).val_union_disjoint (extra_disjK hR hL _ b)
    (by unfold extraSet; split_ifs
        · exact Chart.measurableSet_toSet ⟨DivisionToolkit.remPtsList I.E⟩
        · exact MeasurableSet.empty)]
  unfold extraSet
  split_ifs
  · rw [(remPts_facts hR).2.2.2.2 j, add_zero]
  · rw [(v j).val_empty, add_zero]

/-- **Scores after rounding** (Section B.4): a positive buyer values title `l`, together with its
fixed score, within `δ v_a(E)` of `v_a(E) (supported table + balancing share)`. -/
lemma score_approxK (hR : I.Recorded v) (hF : I.PlanFacts v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) (l : Fin k) :
    |(I.preScores a l + (v a).val (I.grantChart L l).toSet) -
        (v a).val I.E.toSet * (I.frac.supportedTable a l + I.eqShare)| ≤
      I.δ * (v a).val I.E.toSet := by
  have h := hL.acc a (mem_posSet.mpr ha) (Sum.inl l) (I.mem_order_inl exc l)
  rw [val_union_eq hR] at h
  rw [supported_mul hR hF ha, grant_valK hR hL]
  rw [show I.preScores a l + (v a).val (PhysicalDivision.ownSet (some (Sum.inl l))
      (PhysicalDivision.geo L)) - (I.preScores a l + ∫ x in DivisionToolkit.unionSegIco I.E,
        I.rate (Sum.inl l) x ∂(v a).measure) =
      (v a).val (PhysicalDivision.ownSet (some (Sum.inl l)) (PhysicalDivision.geo L)) -
        ∫ x in DivisionToolkit.unionSegIco I.E, I.rate (Sum.inl l) x ∂(v a).measure by ring]
  exact h

/-- **Banks after rounding**: a positive buyer values the bank of every positive part within
`δ v_a(E)` of `γ₀ v_a(E)`. -/
lemma bank_approxK (hR : I.Recorded v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders) :
    |(v a).val (colorChart L (Sum.inr a₀)).toSet - I.γ₀ * (v a).val I.E.toSet| ≤
      I.δ * (v a).val I.E.toSet := by
  have h := hL.acc a (mem_posSet.mpr ha) (Sum.inr a₀) ((I.mem_order_inr exc).mpr ha₀)
  rw [val_union_eq hR, O_inr hR] at h
  rw [colorChart_toSet]
  exact h

/-- **Within-part comparisons after rounding**: a positive buyer loses at most `2δ v_a(E)` against
any open title of her own part. -/
lemma within_leK (hR : I.Recorded v) (hF : I.PlanFacts v) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {l : Fin k} (hl : (a, l) ∈ I.G.edges)
    (hlpos : (I.plan.part (I.plan.M.symm l)).isSome = true)
    (hpart : I.plan.part (I.plan.M.symm l) = I.plan.part a) :
    (I.preScores a l + (v a).val (I.grantChart L l).toSet) -
      (I.preScores a (I.M' a) + (v a).val (I.grantChart L (I.M' a)).toSet) ≤
      2 * I.δ * (v a).val I.E.toSet := by
  have h1 := score_approxK hR hF hL ha l
  have h2 := score_approxK hR hF hL ha (I.M' a)
  have hst : I.frac.supportedTable a l ≤ I.frac.supportedTable a (I.frac.rematch a) :=
    I.frac.supportedTable_within_le (frac_valid hR hF) ha hl hlpos hpart
  have hu := (v a).val_nonneg I.E.toSet
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst I.eqShare) hu
  rw [abs_le] at h1 h2
  have : I.M' a = I.frac.rematch a := rfl
  rw [this] at h2 ⊢
  linarith [h1.2, h2.1]

/-- **Outside comparisons after rounding**: every open title outside her own part trails a
positive buyer's title by more than `20 γ₀ v_a(E) - 2 δ v_a(E)`. -/
lemma outside_leK (hR : I.Recorded v) (hF : I.PlanFacts v) (hk : 1 ≤ k) {exc : Finset (Fin k)}
    {L : List (PhysicalDivision.RPiece k (SColor k))} (hL : FinalK I v exc L) {a : Fin k}
    (ha : (I.plan.part a).isSome = true) {l : Fin k} (hl : (a, l) ∈ I.G.edges)
    (hout : I.plan.part (I.plan.M.symm l) ≠ I.plan.part a) :
    (I.preScores a l + (v a).val (I.grantChart L l).toSet) +
        20 * I.γ₀ * (v a).val I.E.toSet - 2 * I.δ * (v a).val I.E.toSet ≤
      I.preScores a (I.M' a) + (v a).val (I.grantChart L (I.M' a)).toSet := by
  have h1 := score_approxK hR hF hL ha l
  have h2 := score_approxK hR hF hL ha (I.M' a)
  have hst := I.frac.outside_margin_gt_twenty_gamma0 (frac_valid hR hF)
    (by rw [Fintype.card_fin]; exact hk) (L₀ := DivisionToolkit.divL0)
    (by unfold DivisionToolkit.divL0; norm_num) ha hl (fun h => hout h.2)
  rw [Fintype.card_fin] at hst
  have hst' : I.frac.supportedTable a l + 20 * I.γ₀ ≤ I.frac.supportedTable a (I.frac.rematch a) :=
    hst.le
  have hu := (v a).val_nonneg I.E.toSet
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hst' I.eqShare) hu
  rw [abs_le] at h1 h2
  have : I.M' a = I.frac.rematch a := rfl
  rw [this] at h2 ⊢
  nlinarith [h1.2, h2.1]



/-- The clauses of one child of the bounded-population division. -/
lemma child_okK {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : FinalK I (fun a => V (buyers a)) exc L) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders) :
    (∀ e ∈ (I.childGraph a₀).edges, (I.childBuyers a₀ e.1, I.childTitles a₀ e.2) ∈ I.G.edges) ∧
    (I.childGraph a₀).IsPerfectMatching (Equiv.refl _) ∧
    (∀ a', colorVals L (Sum.inr a₀) (I.childBuyers a₀ a') =
      (colorChart L (Sum.inr a₀)).segs.map
        (fun s => (V (buyers (I.childBuyers a₀ a'))).val (Set.Icc s.a s.b))) ∧
    (∀ a' b', I.childScores L a₀ a' b' =
      I.preScores (I.childBuyers a₀ a') (I.childTitles a₀ b') +
        (V (buyers (I.childBuyers a₀ a'))).val (I.grantChart L (I.childTitles a₀ b')).toSet) ∧
    (∀ a', (I.childGraph a₀).rowShortfall (I.childScores L a₀) (Equiv.refl _) a' ≤
      tauParam (I.members a₀).card *
        (V (buyers (I.childBuyers a₀ a'))).val (colorChart L (Sum.inr a₀)).toSet) ∧
    (∀ a' b', (I.childBuyers a₀ a', I.childTitles a₀ b') ∈ I.G.edges →
      (a', b') ∈ (I.childGraph a₀).edges) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hMpm, -, -⟩ := M'_facts hR hF hk1
  have hδ0 := delta_nonneg hF
  have hδle := delta_le hF hk1
  have hγ := γ₀_pos hF
  have hτ0 := tauParam_nonneg k
  have ha₀pos : (I.plan.part a₀).isSome = true := ((I.mem_leaders).mp ha₀).1
  have hscore : ∀ a' b', I.childScores L a₀ a' b' =
      I.preScores (I.childBuyers a₀ a') (I.childTitles a₀ b') +
        (V (buyers (I.childBuyers a₀ a'))).val (I.grantChart L (I.childTitles a₀ b')).toSet := by
    intro a' b'
    unfold childScores
    rw [DivisionToolkit.recGrantVal_eq hL.ok, grant_valK hR hL]
  refine ⟨fun e he => mem_childGraph.mp he, fun a' => mem_childGraph.mpr (hMpm _),
    fun a' => colorVals_eq hL.ok _ _, hscore, fun a' => ?_, fun a' b' h => mem_childGraph.mpr h⟩
  set a := I.childBuyers a₀ a'
  have hpa : I.plan.part a = I.plan.part a₀ := mem_range_childBuyers.mp ⟨a', rfl⟩
  have ha : (I.plan.part a).isSome = true := by rw [hpa]; exact ha₀pos
  have hu0 : 0 ≤ (V (buyers a)).val I.E.toSet := (V (buyers a)).val_nonneg _
  have hB := abs_le.mp (bank_approxK hR hL ha ha₀)
  have hB0 := (V (buyers a)).val_nonneg (colorChart L (Sum.inr a₀)).toSet
  have hτm : tauParam k ≤ tauParam (I.members a₀).card :=
    tauParam_anti (one_le_members a₀) (members_lt hF a₀).le
  refine rowShortfall_le_of _ _ a' (mul_nonneg (tauParam_nonneg _) hB0) fun b' hb' => ?_
  have hedge : (a, I.childTitles a₀ b') ∈ I.G.edges := mem_childGraph.mp hb'
  have hpb : I.plan.part (I.childBuyers a₀ b') = I.plan.part a₀ :=
    mem_range_childBuyers.mp ⟨b', rfl⟩
  have hl_part : I.plan.part (I.plan.M.symm (I.childTitles a₀ b')) = I.plan.part a := by
    rw [← part_M'_symm hR hF hk1, childTitles_apply, Equiv.symm_apply_apply, hpb, hpa]
  have hl_pos : (I.plan.part (I.plan.M.symm (I.childTitles a₀ b'))).isSome = true := by
    rw [hl_part]; exact ha
  have hw := within_leK hR hF hL ha hedge hl_pos hl_part
  rw [hscore, hscore, Equiv.refl_apply, childTitles_apply a₀ a']
  have h1 : 2 * I.δ * (V (buyers a)).val I.E.toSet ≤
      tauParam k * I.γ₀ / 2 * (V (buyers a)).val I.E.toSet := by nlinarith
  have h2 : tauParam k * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet ≤
      tauParam (I.members a₀).card * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet :=
    mul_le_mul_of_nonneg_right hτm hB0
  have h3 : tauParam k * ((I.γ₀ - I.δ) * (V (buyers a)).val I.E.toSet) ≤
      tauParam k * (V (buyers a)).val (colorChart L (Sum.inr a₀)).toSet :=
    mul_le_mul_of_nonneg_left (by linarith [hB.1]) hτ0
  have h4 : tauParam k * I.γ₀ / 2 * (V (buyers a)).val I.E.toSet ≤
      tauParam k * ((I.γ₀ - I.δ) * (V (buyers a)).val I.E.toSet) := by
    have hτ1 := tauParam_le_one k hk1
    have hδγ : I.δ ≤ I.γ₀ / 4 := by nlinarith
    have : 0 ≤ tauParam k * (I.γ₀ / 2 - I.δ) * (V (buyers a)).val I.E.toSet :=
      mul_nonneg (mul_nonneg hτ0 (by linarith)) hu0
    nlinarith
  have hM : I.M' (I.childBuyers a₀ a') = I.M' a := rfl
  rw [hM]
  linarith

/-- The cross-part guards of the bounded-population division: an open title outside a child's
part trails the child buyer's title by more than any one bank. -/
lemma cross_okK {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : FinalK I (fun a => V (buyers a)) exc L) {a₀ : Fin k} (ha₀ : a₀ ∈ I.leaders)
    (x : Fin (I.members a₀).card) {b : Fin k} (hb : b ∉ Set.range (I.childTitles a₀))
    (hedge : (I.childBuyers a₀ x, b) ∈ I.G.edges) :
    (∀ a₁ ∈ I.leaders,
      I.preScores (I.childBuyers a₀ x) b +
          (V (buyers (I.childBuyers a₀ x))).val (I.grantChart L b).toSet +
        (V (buyers (I.childBuyers a₀ x))).val (colorChart L (Sum.inr a₁)).toSet ≤
      I.preScores (I.childBuyers a₀ x) (I.M' (I.childBuyers a₀ x)) +
        (V (buyers (I.childBuyers a₀ x))).val
          (I.grantChart L (I.M' (I.childBuyers a₀ x))).toSet) ∧
    I.preScores (I.childBuyers a₀ x) b +
        (V (buyers (I.childBuyers a₀ x))).val (I.grantChart L b).toSet ≤
      I.preScores (I.childBuyers a₀ x) (I.M' (I.childBuyers a₀ x)) +
        (V (buyers (I.childBuyers a₀ x))).val
          (I.grantChart L (I.M' (I.childBuyers a₀ x))).toSet := by
  have hk1 : 1 ≤ k := by omega
  have hδ0 := delta_nonneg hF
  have hδle := delta_le hF hk1
  have hγ := γ₀_pos hF
  have hτ1 := tauParam_le_one k hk1
  have hτ0 := tauParam_nonneg k
  have hδγ : I.δ ≤ I.γ₀ / 4 := by nlinarith
  set a := I.childBuyers a₀ x
  have ha₀pos : (I.plan.part a₀).isSome = true := ((I.mem_leaders).mp ha₀).1
  have hpa : I.plan.part a = I.plan.part a₀ := mem_range_childBuyers.mp ⟨x, rfl⟩
  have ha : (I.plan.part a).isSome = true := by rw [hpa]; exact ha₀pos
  have hout : I.plan.part (I.plan.M.symm b) ≠ I.plan.part a := by
    intro h
    apply hb
    rw [mem_range_childTitles, part_M'_symm hR hF hk1, h, hpa]
  have hO := outside_leK hR hF hk1 hL ha hedge hout
  have hu0 : 0 ≤ (V (buyers a)).val I.E.toSet := (V (buyers a)).val_nonneg _
  have hmarg : 0 ≤ (19 * I.γ₀ - 3 * I.δ) * (V (buyers a)).val I.E.toSet :=
    mul_nonneg (by linarith) hu0
  have hmarg' : 0 ≤ (20 * I.γ₀ - 2 * I.δ) * (V (buyers a)).val I.E.toSet :=
    mul_nonneg (by linarith) hu0
  refine ⟨fun a₁ ha₁ => ?_, by nlinarith⟩
  have hB := abs_le.mp (bank_approxK hR hL ha ha₁)
  nlinarith [hB.2]

/-- **The bounded-population division is a valid physical division** (all clauses of
`PhysicalDivisionResult.Valid`), for any query count `m ≤ C`. -/
theorem resultOf_validK {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk2 : 2 ≤ k) {exc : Finset (Fin k)} {L : List (PhysicalDivision.RPiece k (SColor k))}
    (hL : FinalK I (fun a => V (buyers a)) exc L) {C m : ℕ}
    (hm : m ≤ C * (k ^ 2 * (1 + (k - Finset.univ.sup
      (fun c : Fin (I.resultOf L).numChildren => ((I.resultOf L).child c).k_sub))))) :
    PhysicalDivisionResult.Valid C V buyers I.E I.G I.preScores (I.resultOf L) m := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hMpm, -, hMnull⟩ := M'_facts hR hF hk1
  have hlead : ∀ c : Fin I.leaders.length, I.leaders.get c ∈ I.leaders := fun c => List.get_mem _ _
  unfold PhysicalDivisionResult.Valid
  intro divScores
  have hD : ∀ a b, divScores a b = I.preScores a b +
      (V (buyers a)).val (I.grantChart L b).toSet := fun _ _ => rfl
  refine ⟨?_, fun b => grantChart_validK hR hL b, fun c => colorChart_valid hL.ok.1 _, ?_, ?_, ?_,
    ?_, fun c => ⟨one_le_members _, members_lt hF _⟩, ?_, ?_, hMpm, ?_, fun _ _ => rfl, ?_, ?_,
    ?_, ?_⟩
  -- at least one child
  · show 1 ≤ I.leaders.length
    obtain ⟨a, ha⟩ := exists_pos hF
    obtain ⟨a₀, h₀, -⟩ := I.exists_leader ha
    exact List.length_pos_of_mem h₀
  -- disjoint grants
  · intro b₁ b₂ hne
    show Disjoint (I.grantChart L b₁).toSet (I.grantChart L b₂).toSet
    rw [grantChart_toSetK hR hL, grantChart_toSetK hR hL]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact PhysicalDivision.disjoint_ownSet hL.ok.1 (fun h => hne (Sum.inl_injective h))
    · exact extra_disjK hR hL _ b₂
    · exact (extra_disjK hR hL _ b₁).symm
    · unfold extraSet
      by_cases h1 : b₁.1 = 0
      · have h2 : ¬ b₂.1 = 0 := fun h2 => hne (Fin.ext (h1.trans h2.symm))
        simp [h2]
      · simp [h1]
  -- disjoint banks
  · intro c₁ c₂ hne
    show Disjoint (colorChart L (Sum.inr (I.leaders.get c₁))).toSet
      (colorChart L (Sum.inr (I.leaders.get c₂))).toSet
    rw [colorChart_toSet, colorChart_toSet]
    refine PhysicalDivision.disjoint_ownSet hL.ok.1 fun h => hne ?_
    exact (I.leaders_nodup.get_inj_iff).mp (Sum.inr_injective h)
  -- grants and banks
  · intro b c
    show Disjoint (I.grantChart L b).toSet (colorChart L (Sum.inr (I.leaders.get c))).toSet
    rw [grantChart_toSetK hR hL, colorChart_toSet]
    exact Disjoint.union_left (PhysicalDivision.disjoint_ownSet hL.ok.1 Sum.inl_ne_inr)
      (extra_disjK hR hL _ b).symm
  -- the pieces partition the bank
  · show (⋃ b, (I.grantChart L b).toSet) ∪
      (⋃ c : Fin I.leaders.length, (colorChart L (Sum.inr (I.leaders.get c))).toSet) = I.E.toSet
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun b => grant_subK hR hL b)
        (Set.iUnion_subset fun c => ?_)
      rw [colorChart_toSet]; exact ownSet_sub_EK hR hL _
    · intro x hx
      rw [← (remPts_facts hR).2.2.2.1] at hx
      rcases hx with hx | hx
      · rw [← hL.cover] at hx
        simp only [PhysicalDivision.chartSet, Set.mem_iUnion] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        obtain ⟨c, hc, hsc⟩ := hL.owned s hs
        have hxo : x ∈ PhysicalDivision.ownSet (some c) (PhysicalDivision.geo L) := by
          simp only [PhysicalDivision.ownSet, Set.mem_iUnion]; exact ⟨s, hs, hsc, hxs⟩
        cases c with
        | inl l =>
            left
            refine Set.mem_iUnion.mpr ⟨l, ?_⟩
            rw [grantChart_toSetK hR hL]; exact Or.inl hxo
        | inr a₀ =>
            right
            have ha₀ : a₀ ∈ I.leaders := (I.mem_order_inr exc).mp hc
            obtain ⟨c, hc'⟩ := List.mem_iff_get.mp ha₀
            refine Set.mem_iUnion.mpr ⟨c, ?_⟩
            rw [colorChart_toSet, hc']; exact hxo
      · left
        refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
        rw [grantChart_toSetK hR hL]
        right
        simp [extraSet, hx]
  -- buyers of distinct children are disjoint
  · intro c₁ c₂ hne
    show Disjoint (Set.range (I.childBuyers (I.leaders.get c₁)))
      (Set.range (I.childBuyers (I.leaders.get c₂)))
    rw [Set.disjoint_left]
    intro a h₁ h₂
    rw [mem_range_childBuyers] at h₁ h₂
    exact hne ((I.leaders_nodup.get_inj_iff).mp
      (I.leader_unique (hlead c₁) (hlead c₂) (h₁.symm.trans h₂)))
  -- titles of distinct children are disjoint
  · intro c₁ c₂ hne
    show Disjoint (Set.range (I.childTitles (I.leaders.get c₁)))
      (Set.range (I.childTitles (I.leaders.get c₂)))
    rw [Set.disjoint_left]
    intro b h₁ h₂
    rw [mem_range_childTitles] at h₁ h₂
    exact hne ((I.leaders_nodup.get_inj_iff).mp
      (I.leader_unique (hlead c₁) (hlead c₂) (h₁.symm.trans h₂)))
  -- the matching respects the children
  · intro c a
    show a ∈ Set.range (I.childBuyers _) ↔ I.M' a ∈ Set.range (I.childTitles _)
    rw [mem_range_childBuyers, mem_range_childTitles, Equiv.symm_apply_apply]
  -- each child
  · intro c
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := child_okK hR hF hk2 hL (hlead c)
    exact ⟨h1, h2, h3, fun a' b' _ => h4 a' b', h5,
      fun a' b' h h' => absurd (h6 a' b' h) h'⟩
  -- cross-part guards
  · intro c a' b a hb hedge
    obtain ⟨h1, h2⟩ := cross_okK hR hF hk2 hL (hlead c) a' hb hedge
    exact ⟨fun c' _ => h1 _ (hlead c'), fun _ => h2⟩
  -- frozen buyers
  · intro a hnot
    have hnull : (I.plan.part a).isSome = false := by
      by_contra h
      have h' : (I.plan.part a).isSome = true := by
        cases hb : (I.plan.part a).isSome
        · exact absurd hb h
        · rfl
      obtain ⟨a₀, ha₀, hpa⟩ := I.exists_leader h'
      obtain ⟨c, hc⟩ := List.mem_iff_get.mp ha₀
      exact hnot c (by
        show a ∈ Set.range (I.childBuyers (I.leaders.get c))
        rw [mem_range_childBuyers, hc, hpa])
    have hu : (V (buyers a)).val I.E.toSet = 0 :=
      (hF.part_none a).mp (by simpa using hnull)
    have hg0 : ∀ b, (V (buyers a)).val (I.grantChart L b).toSet = 0 := fun b =>
      le_antisymm (hu ▸ (V (buyers a)).val_mono (grant_subK hR hL b)) ((V (buyers a)).val_nonneg _)
    refine ⟨hu, fun b hb => ?_⟩
    show divScores a b ≤ divScores a (I.M' a)
    rw [hD, hD, hg0, hg0, hMnull a hnull]
    linarith [hF.null a b hu hb]
  -- closed edges and the query bound
  · refine ⟨0, ?_, ?_⟩
    · rw [zero_add]
      exact sum_child_edges_le
    · rw [mul_zero, add_zero]; exact hm


end K16

end FirstValid

/-! ## Section 7: The run of the controller and a first-attempt success -/

section Run

open OracleDivSetup

variable {k : ℕ}

namespace K16

variable {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}

/-- **The controller run terminates** with the postcondition of Section B.4 and the query
bound of Section B.5. -/
theorem loopK_spec (hR : I.Recorded v) (hF : I.PlanFacts v) (hk16 : 16 ≤ k)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hβ : lam k ^ 30 ≤ I.plan.beta)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare) (hexc : I.ExcOK (2 * H_levels k + 4) exc)
    (hsegs : I.E.segs.length ≤ (1000 * (k + 2)) ^ 10) :
    PhysicalDivision.SpecN v
      (fun out m => PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v) out ∧
        m ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
          (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) out)
      (loopK I exc) := by
  have H := stepDivHyp hR hF hk16 hacct hβ hS hexc
  obtain ⟨hOK, hnone, hU, hlen, -, hstep, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := KCol I exc) hR.E_valid hR.bvals
  obtain ⟨a, ha⟩ := DivIn.exists_pos hF
  have hr₀ : I.rep0 a ∈ (mkD I exc).pos := DivIn.rep0_mem hF a
  have hst : st0 I exc = (mkD I exc).initState (initK I exc) (I.rep0 a) := by
    unfold st0 PhysicalDivision.DivData.initState
    congr 1
    funext b; rw [DivIn.rep0_eq hF, DivIn.rep0_eq hF]
  have hN : (PhysicalDivision.geo (initK I exc)).length + (k + 2) * (mkD I exc).W (mkEnv I exc) ≤
      (mkEnv I exc).Nglob := by
    show _ ≤ (DivisionToolkitV2.divL0 * (k + 2)) ^ 10 + (k + 2) * WK I exc
    have hW : (mkD I exc).W (mkEnv I exc) = WK I exc := rfl
    have hL : DivisionToolkitV2.divL0 = 1000 := rfl
    rw [hW, hL]
    have : (PhysicalDivision.geo (initK I exc)).length ≤ I.E.segs.length := hlen
    omega
  unfold loopK; rw [hst]
  refine DivisionToolkitV2.spec_division_step H hOK hnone hU (fun b => ?_) hr₀ hN
  rcases b with c | l
  · exact hstep _ _
  · exact hstep _ _

/-- The hypotheses of an attempt run from a controller state (step-aware, as in
`DivisionToolkitV2`). -/
lemma stepB1Hyp_of {Base Out : Type} {V : Fin k → CakeValuation}
    {D : PhysicalDivision.DivData k Base}
    {E : PhysicalDivision.DivEnv k (PhysicalDivision.DColor Base D.p)}
    {oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut}
    {sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) → List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ)}
    {b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out}
    {Post3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkitV2.StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)) (hdes : st.des ⊆ D.pos)
    (hopt : ∀ Q c₀, st.opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) :
    DivisionToolkitV2.StepB1Hyp V (D.attP st) (D.attX V E st) oracle (sel (D.rates st.opt))
      Adm where
  nodup := D.order_nodup H.ordB_nodup st.opt
  f_nonneg := D.rates_nonneg H.f₀_nonneg H.f₁_nonneg H.Λ_nonneg hopt
  tot_eq := H.tot_eq
  tot_pos := H.tot_pos
  des_sub := hdes
  eF_nonneg := H.eF_nonneg
  eF_le := H.eF_le
  eO_pos := H.eO_pos
  Bc_le := H.Bc_le
  cost_mono := H.cost_mono
  ends_mono := H.ends_mono
  adm := H.adm
  oracle := H.oracle
  sel := H.sel st.opt hopt

/-! ### Projecting the final chart onto the colors of the setup -/

/-- The setup color of a granted base color (`none` for the phantom and option colors). -/
def projOwn : Option (KCol I exc) → Option (SColor k)
  | some (Sum.inl (Sum.inl c)) => some c
  | _ => none

variable (I exc) in
/-- The final chart with its owners read as colors of the setup. -/
def projL (L : List (PhysicalDivision.RPiece k (KCol I exc))) :
    List (PhysicalDivision.RPiece k (SColor k)) :=
  L.map fun s => (⟨s.1.lo, s.1.hi, projOwn s.1.own⟩, s.2)

lemma projOwn_eq_some {o : Option (KCol I exc)} {c : SColor k} :
    projOwn o = some c ↔ o = some (Sum.inl (Sum.inl c)) := by
  constructor
  · intro h
    match o, h with
    | some (Sum.inl (Sum.inl c')), h => simp only [projOwn, Option.some.injEq] at h; rw [h]
    | some (Sum.inl (Sum.inr _)), h => simp [projOwn] at h
    | some (Sum.inr _), h => simp [projOwn] at h
    | none, h => simp [projOwn] at h
  · rintro rfl; rfl

lemma geo_projL (L : List (PhysicalDivision.RPiece k (KCol I exc))) :
    PhysicalDivision.geo (projL I exc L) =
      (PhysicalDivision.geo L).map fun s => ⟨s.lo, s.hi, projOwn s.own⟩ := by
  unfold projL PhysicalDivision.geo
  simp [List.map_map, Function.comp_def]

lemma chartOK_projL {L : List (PhysicalDivision.RPiece k (KCol I exc))}
    (h : PhysicalDivision.ChartOK v L) : PhysicalDivision.ChartOK v (projL I exc L) := by
  obtain ⟨⟨hv, hd⟩, hrec⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [geo_projL]
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hv t ht
  · rw [geo_projL, List.pairwise_map]
    exact hd.imp fun h => h
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hrec t ht

lemma chartSet_projL (L : List (PhysicalDivision.RPiece k (KCol I exc))) :
    PhysicalDivision.chartSet (PhysicalDivision.geo (projL I exc L)) =
      PhysicalDivision.chartSet (PhysicalDivision.geo L) := by
  rw [geo_projL]
  ext x
  simp only [PhysicalDivision.chartSet, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨t, ht, rfl⟩, hx⟩

lemma ownSet_projL (L : List (PhysicalDivision.RPiece k (KCol I exc))) (c : SColor k) :
    PhysicalDivision.ownSet (some c) (PhysicalDivision.geo (projL I exc L)) =
      PhysicalDivision.ownSet (some (Sum.inl (Sum.inl c))) (PhysicalDivision.geo L) := by
  rw [geo_projL]
  ext x
  simp only [PhysicalDivision.ownSet, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hown, hx⟩
    exact ⟨t, ht, projOwn_eq_some.mp hown, hx⟩
  · rintro ⟨t, ht, hown, hx⟩
    exact ⟨_, ⟨t, ht, rfl⟩, projOwn_eq_some.mpr hown, hx⟩

/-- The intended total of a setup color, read on the bank. -/
lemma int_rate (hR : I.Recorded v) (c : SColor k) (j : Fin k) :
    ∫ x in DivisionToolkit.unionSegIco I.E, I.rate c x ∂(v j).measure =
      stepIntegral I.E (baseStep I c) (v j) := by
  obtain ⟨-, -, -, -, -, -, hint, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := KBase k) hR.E_valid hR.bvals
  rcases c with l | a
  · exact hint (I.titleRate l) 0 j
  · exact hint (fun _ => I.γ₀) 0 j

/-- `η = Λ^{10} γ₀` with `Λ = P₀^{-21002}` is below the bounded-population accuracy
`δ = P₀^{-10500} γ₀`. -/
lemma etaK_le_delta (hF : I.PlanFacts v) : etaK I ≤ I.δ := by
  have hγ := DivIn.γ₀_pos hF
  set P := PhysicalDivision.P0 1000 k with hP
  have hP1 : 1 ≤ P := by
    have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  set x := P⁻¹ with hx
  have hx0 : 0 ≤ x := inv_nonneg.mpr (by linarith)
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hP1
  have h1 : lam k ^ 10 = x ^ 210020 := by
    rw [lam_eq]; unfold PhysicalDivision.Lam; rw [divD0_eq, ← pow_mul]
  have h2 : I.δ = x ^ 10500 * I.γ₀ := by
    unfold DivIn.δ PhysicalDivision.deltaTol PhysicalDivision.etaTol DivIn.γ₀
    unfold PhysicalDivision.Lam
    rw [OracleDivSetup.divD0_eq]
    have hL : DivisionToolkit.divL0 = 1000 := rfl
    rw [hL, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  unfold etaK
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 (by norm_num)) hγ.le

/-- **A first-attempt success yields the final-chart facts** of the bounded-population proof. -/
lemma finalK_of_post (hR : I.Recorded v) (hF : I.PlanFacts v) (hk16 : 16 ≤ k)
    (hacct : I.acct.Valid 84 4 I.G I.preScores v) (hβ : lam k ^ 30 ≤ I.plan.beta)
    (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare) (hexc : I.ExcOK (2 * H_levels k + 4) exc)
    {st : PhysicalDivision.DivState k (KCol I exc)} {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v)
      (.rounded st s1)) (hfirst : st.opt = none) :
    FinalK I v exc (projL I exc s1.chart) := by
  have H := stepDivHyp hR hF hk16 hacct hβ hS hexc
  obtain ⟨hI, hw, -, -, hfst, -⟩ := hpost
  have hdes : st.des = ∅ := (hfst hfirst).1
  have hopt : ∀ Q c₀, st.opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q c₀ h; rw [hfirst] at h; exact absurd h (by simp)
  have H1 := stepB1Hyp_of H st (by rw [hdes]; exact Finset.empty_subset _) hopt
  have hσpos : (0 : ℝ) < (sigK k : ℝ) := by
    have := sigK_pos (k := k) (by omega); exact_mod_cast (show 0 < sigK k by omega)
  have hsum : ((((mkD I exc).order st.opt).map (BcK I exc)).sum : ℝ) ≤ (sigK k : ℝ) := by
    exact_mod_cast H.sumBc st.opt
  have hacc := (DivisionToolkitV2.b1_done_accuracy_step H1 hI hw (η := etaK I) (δ := deltaK I)
    (by
      show ((((mkD I exc).order st.opt).map (BcK I exc)).sum : ℝ) * (etaK I / (sigK k : ℝ)) ≤ _
      calc _ ≤ (sigK k : ℝ) * (etaK I / (sigK k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum (div_nonneg (etaK_pos hF).le hσpos.le)
        _ = etaK I := by field_simp)
    (by
      show ((((mkD I exc).order st.opt).map (BcK I exc)).sum : ℝ) * (deltaK I / (sigK k : ℝ)) ≤ _
      have hd : 0 ≤ deltaK I := by unfold deltaK; have := lam_pos' k; have := etaK_pos hF; positivity
      calc _ ≤ (sigK k : ℝ) * (deltaK I / (sigK k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum (div_nonneg hd hσpos.le)
        _ = deltaK I := by field_simp)).1
  have hord : (mkD I exc).order st.opt = ((I.order exc).map Sum.inl).map Sum.inl := by
    rw [hfirst]; rfl
  refine ⟨chartOK_projL hI.chartOK, by rw [chartSet_projL]; exact hI.cover, ?_, ?_⟩
  · intro s hs
    rw [geo_projL] at hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp (hI.doneOwned hw t ht)
    have hCo := (hI.own t ht C hC).1
    change C ∈ (mkD I exc).order st.opt at hCo
    rw [hord, List.map_map] at hCo
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hCo
    exact ⟨c, hc, by simp only [hC]; rfl⟩
  · intro j hj c hc
    have h := hacc j hj (Sum.inl (Sum.inl c)) (by
      change _ ∈ (mkD I exc).order st.opt
      rw [hord, List.map_map]; exact List.mem_map_of_mem hc)
    have hO : ((mkD I exc).attX v (mkEnv I exc) st).O j (Sum.inl (Sum.inl c)) =
        stepIntegral I.E (baseStep I c) (v j) := by
      show ∫ x in DivisionToolkit.unionSegIco I.E, (mkD I exc).rates st.opt
        (Sum.inl (Sum.inl c)) x ∂(v j).measure = _
      rw [hfirst]
      exact int_liftK hR (baseStep I c) j
    rw [hO] at h
    rw [ownSet_projL, int_rate hR]
    have hU0 : 0 ≤ (v j).val (DivisionToolkit.unionSegIco I.E) := (v j).val_nonneg _
    calc _ ≤ etaK I * (v j).val (DivisionToolkit.unionSegIco I.E) := h
      _ ≤ I.δ * (v j).val (DivisionToolkit.unionSegIco I.E) :=
          mul_le_mul_of_nonneg_right (etaK_le_delta hF) hU0

end K16

end Run

/-! ## Section 8: A measured split

At the large-rank stop the controller restores the bank and calls the refund-enabled Section B.3
division. Its child banks are unions of segments whose ends are ends of the recorded pieces of the
restored chart, or among `nb` new ends, with `k |nb|` within the Section B.5 budget. We take the
recorded pieces as a chart (`pieceChart`) with their recorded readings, and cut it along the child
banks (`DivisionToolkitV2.childBankOfRaw`). Reading the child banks then costs `3 k` queries per new
end, and none for the ends of the pieces. -/

section Measured

open OracleDivSetup OracleDivOutcomes

variable {k : ℕ}

namespace K16

variable {Color : Type}

/-- The recorded pieces of a chart as segments `[lo, hi)` with their readings. -/
def allPairs (L : List (PhysicalDivision.RPiece k Color)) : List (ChartSeg × (Fin k → ℝ)) :=
  L.map fun s => (DivisionToolkit.pieceToCISeg s.1, s.2)

/-- The chart of the recorded pieces, sorted. -/
noncomputable def pieceChart (L : List (PhysicalDivision.RPiece k Color)) : Chart :=
  pairsChart (allPairs L)

/-- The recorded readings of row `i` on `pieceChart L`. -/
noncomputable def pieceVals (L : List (PhysicalDivision.RPiece k Color)) (i : Fin k) : List ℝ :=
  pairsVals (allPairs L) i

lemma allPairs_facts {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) :
    (∀ q ∈ allPairs L, q.1.Valid ∧ DivisionToolkit.segNonempty q.1 = true) ∧
    ((allPairs L).map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) ∧
    (∀ q ∈ allPairs L, ∀ i, q.2 i = (V i).val (Set.Icc q.1.a q.1.b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hv : s.1.Valid := hOK.1.1 s.1 (List.mem_map_of_mem hs)
    refine ⟨⟨hv.1, hv.2.1.le, hv.2.2⟩, ?_⟩
    simp [DivisionToolkit.segNonempty, DivisionToolkit.pieceToCISeg, hv.2.1]
  · unfold allPairs
    rw [List.map_map]
    have hpw : L.Pairwise (fun s t : PhysicalDivision.RPiece k Color =>
        Disjoint s.1.set t.1.set) := by
      simpa [PhysicalDivision.geo, List.pairwise_map] using hOK.1.2
    rw [List.pairwise_map]
    exact hpw.imp fun h => by simpa [DivisionToolkit.pieceToCISeg_toSet] using h
  · intro q hq i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hv : s.1.Valid := hOK.1.1 s.1 (List.mem_map_of_mem hs)
    rw [hOK.2 s hs i]
    change (V i).val (Set.Ico s.1.lo s.1.hi) = (V i).val (Set.Icc s.1.lo s.1.hi)
    rw [← Set.Ico_union_right hv.2.1.le,
      (V i).val_union_disjoint (by simp) (measurableSet_singleton _), (V i).val_singleton,
      add_zero]

lemma pieceChart_valid {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) : (pieceChart L).Valid := by
  obtain ⟨hv, hd, -⟩ := allPairs_facts hOK
  exact pairsChart_valid hv hd

lemma segListSet_allPairs (L : List (PhysicalDivision.RPiece k Color)) :
    DivisionToolkit.segListSet ((allPairs L).map Prod.fst) =
      PhysicalDivision.chartSet (PhysicalDivision.geo L) := by
  ext x
  simp [DivisionToolkit.segListSet, PhysicalDivision.chartSet, allPairs, PhysicalDivision.geo,
    DivisionToolkit.pieceToCISeg_toSet]

lemma pieceChart_toSet {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) :
    (pieceChart L).toSet = PhysicalDivision.chartSet (PhysicalDivision.geo L) := by
  obtain ⟨hv, -, -⟩ := allPairs_facts hOK
  unfold pieceChart
  rw [pairsChart_toSet hv, segListSet_allPairs]

lemma pieceVals_eq {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) (i : Fin k) :
    pieceVals L i = (pieceChart L).segs.map (fun s => (V i).val (Set.Icc s.a s.b)) := by
  obtain ⟨-, -, hval⟩ := allPairs_facts hOK
  exact pairsVals_eq fun q hq => hval q hq i

lemma pieceChart_length (L : List (PhysicalDivision.RPiece k Color)) :
    (pieceChart L).segs.length = L.length := by
  unfold pieceChart pairsChart sortPairs allPairs
  simp [List.length_insertionSort]

lemma mem_pieceChart_segs {L : List (PhysicalDivision.RPiece k Color)} {s : ChartSeg}
    (hs : s ∈ (pieceChart L).segs) : ∃ t ∈ L, s = DivisionToolkit.pieceToCISeg t.1 := by
  unfold pieceChart pairsChart at hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  have hq' : q ∈ allPairs L := (List.mem_insertionSort _).mp hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq'
  exact ⟨t, ht, rfl⟩

lemma hitsOpenSeg_eq_zero_of {x : ℝ} :
    ∀ {segs : List ChartSeg}, (∀ s ∈ segs, ¬ (s.a < x ∧ x < s.b)) → hitsOpenSeg x segs = 0
  | [], _ => rfl
  | s :: ss, h => by
      unfold hitsOpenSeg
      rw [ite_eq_right (h s List.mem_cons_self),
        hitsOpenSeg_eq_zero_of fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- The ends of the recorded pieces are not inside any piece. -/
lemma hits_zero {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) {x : ℝ}
    (hx : x ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L)) :
    hitsOpenSeg x (pieceChart L).segs = 0 := by
  refine hitsOpenSeg_eq_zero_of fun s hs ⟨h1, h2⟩ => ?_
  obtain ⟨t, ht, rfl⟩ := mem_pieceChart_segs hs
  simp only [DivisionToolkit.pieceToCISeg] at h1 h2
  have htL : t.1 ∈ PhysicalDivision.geo L := List.mem_map_of_mem ht
  have hp : ∃ p ∈ PhysicalDivision.geo L, x = p.lo ∨ x = p.hi := by
    simp only [DivisionToolkitV2.pieceListEnds, Finset.mem_union, List.mem_toFinset,
      List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  obtain ⟨p, hpL, hxp⟩ := hp
  have hpv : p.Valid := hOK.1.1 p hpL
  by_cases hpt : p = t.1
  · subst hpt
    rcases hxp with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  · have hdisj := hOK.1.disjoint_of_ne hpL htL hpt
    rcases hxp with rfl | rfl
    · exact Set.disjoint_left.mp hdisj (PhysicalDivision.Piece.lo_mem hpv) ⟨h1.le, h2⟩
    · have hy1 : max p.lo t.1.lo ∈ p.set := ⟨le_max_left _ _, max_lt hpv.2.1 h1⟩
      have hy2 : max p.lo t.1.lo ∈ t.1.set :=
        ⟨le_max_right _ _, lt_of_lt_of_le (max_lt hpv.2.1 h1) h2.le⟩
      exact Set.disjoint_left.mp hdisj hy1 hy2

/-- The segments of the child bank of side `σ`. -/
def rawOf (out : MeasuredGap.B3Out k) (σ : Bool) : List ChartSeg :=
  (MeasuredGap.childOf out σ).map DivisionToolkitV2.mgSegToCISeg

lemma rawOf_valid {out : MeasuredGap.B3Out k} {σ : Bool}
    (h : MeasuredGap.ChartValid (MeasuredGap.childOf out σ)) : ∀ t ∈ rawOf out σ, t.Valid := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h.1 s hs

lemma rawOf_disj {out : MeasuredGap.B3Out k} {σ : Bool}
    (h : MeasuredGap.ChartValid (MeasuredGap.childOf out σ)) :
    (rawOf out σ).Pairwise (fun t₁ t₂ => Disjoint t₁.toSet t₂.toSet) := by
  unfold rawOf
  rw [List.pairwise_map]
  exact h.2.imp fun h => h

lemma segListEnds_rawOf (out : MeasuredGap.B3Out k) (σ : Bool) :
    DivisionToolkitV2.segListEnds (rawOf out σ) =
      DivisionToolkitV2.mgChartEnds (MeasuredGap.childOf out σ) := by
  ext x
  simp [DivisionToolkitV2.segListEnds, DivisionToolkitV2.mgChartEnds, rawOf,
    DivisionToolkitV2.mgSegToCISeg]

/-- Read one child bank: all `k` rows on the pieces of the chart cut along the bank. -/
noncomputable def readSide (L : List (PhysicalDivision.RPiece k Color)) (out : MeasuredGap.B3Out k)
    (σ : Bool) : RWTree k (Fin k → List ℝ) :=
  DivisionToolkitV2.evalRecordedBank (k_sub := k) (fun i => i) (pieceChart L) (pieceVals L)
    (fun i => i) (rawOf out σ)

/-- Read both child banks. -/
noncomputable def readBoth (L : List (PhysicalDivision.RPiece k Color))
    (out : MeasuredGap.B3Out k) : RWTree k (Bool → Fin k → List ℝ) :=
  (readSide L out false).bind fun v0 => (readSide L out true).map fun v1 σ => if σ then v1 else v0

/-- **Reading the child banks** costs `3 k` queries per new end on each side. -/
lemma readBoth_spec {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) {out : MeasuredGap.B3Out k}
    (hcv : ∀ σ, MeasuredGap.ChartValid (MeasuredGap.childOf out σ)) {nb : Finset ℝ}
    (hends : ∀ σ, DivisionToolkitV2.mgChartEnds (MeasuredGap.childOf out σ) ⊆
      DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∪ nb) :
    RWTree.Spec V
      (fun bv => ∀ σ i, bv σ i =
        (DivisionToolkitV2.childBankOfRaw (pieceChart L) (rawOf out σ)).segs.map
          (fun s => (V i).val (Set.Icc s.a s.b)))
      (3 * k * nb.card + 3 * k * nb.card) (readBoth L out) := by
  have hside : ∀ σ, RWTree.Spec V
      (fun bv : Fin k → List ℝ => ∀ i, bv i =
        (DivisionToolkitV2.childBankOfRaw (pieceChart L) (rawOf out σ)).segs.map
          (fun s => (V i).val (Set.Icc s.a s.b)))
      (3 * k * nb.card) (readSide L out σ) := fun σ =>
    DivisionToolkitV2.evalRecordedBank_spec V (fun i => i) (pieceChart_valid hOK)
      (fun a => pieceVals_eq hOK a) (fun i => i) (rawOf_valid (hcv σ)) (rawOf_disj (hcv σ))
      (Orig := DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L))
      (fun x hx => hits_zero hOK hx) (by rw [segListEnds_rawOf]; exact hends σ)
  unfold readBoth RWTree.map
  refine RWTree.Spec.bind (hside false) fun v0 h0 => ?_
  refine (RWTree.Spec.bind (q₂ := 0) (hside true) fun v1 h1 => RWTree.Spec.pure ?_).mono_budget
    (by omega)
  intro σ i
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h0 i
  · simp only [↓reduceIte]; exact h1 i

end K16

end Measured

/-! ### A measured split is a valid division -/

section MeasuredValid

open OracleDivSetup OracleDivOutcomes

variable {k : ℕ}

/-- The constant `c_L` of the refund-enabled Section B.3 call. -/
noncomputable def cLB : ℕ :=
  DivisionToolkitV2.b3RefundPolyCL K16.cLK (DivisionToolkitV2.divB3CR DivisionToolkitV2.divDGamma)

/-- The constant `c₃` of the refund-enabled Section B.3 call. -/
noncomputable def c3B : ℕ :=
  DivisionToolkitV2.b3PolyC3 K16.cLK (DivisionToolkitV2.divB3CR DivisionToolkitV2.divDGamma)

/-- The query constant of reading the two child banks of a measured split. -/
noncomputable def cRec : ℕ := 6 * c3B + 36 * cLB

/-- **The query constant of the `k ≥ 16` division** (Section B.5). -/
noncomputable def C_div_k16 : ℕ :=
  6 * (28 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 + cLB) +
    16 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 + cRec + c3B

namespace K16

/-- A layout with its child banks replaced by charts covering the same sets, with exact readings. -/
lemma valid_replaceBank {n C m : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {E : Chart} {G : BipOpenGraph (Fin k) (Fin k)} {pre : Fin k → Fin k → ℝ} {L : Layout k}
    (bank' : Fin L.m → Chart) (bv' : Fin L.m → Fin k → List ℝ)
    (hv : ∀ c, (bank' c).Valid) (hset : ∀ c, (bank' c).toSet = (L.bank c).toSet)
    (hbv : ∀ c, ∀ i ∈ L.S c, bv' c i =
      (bank' c).segs.map (fun s => (V (buyers i)).val (Set.Icc s.a s.b)))
    (h : PhysicalDivisionResult.Valid C V buyers E G pre L.toResult m) :
    PhysicalDivisionResult.Valid C V buyers E G pre
      ({ L with bank := bank', bankVals := bv' } : Layout k).toResult m := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨h1, h2, hv, h4, ?_, ?_, ?_, h8, h9, h10, h11, h12, h13, ?_, ?_, h16, h17⟩
  · intro c₁ c₂ hne
    have h : Disjoint (L.bank c₁).toSet (L.bank c₂).toSet := h5 hne
    rw [← hset c₁, ← hset c₂] at h
    exact h
  · intro b c
    have h : Disjoint (L.grants b).toSet (L.bank c).toSet := h6 b c
    rw [← hset c] at h
    exact h
  · have h : (⋃ b, (L.grants b).toSet) ∪ (⋃ c : Fin L.m, (L.bank c).toSet) = E.toSet := h7
    have h' : (⋃ c : Fin L.m, (L.bank c).toSet) = ⋃ c : Fin L.m, (bank' c).toSet :=
      Set.iUnion_congr fun c => (hset c).symm
    rw [h'] at h
    exact h
  · intro c
    obtain ⟨a, b, -, d, e, f⟩ := h14 c
    refine ⟨a, b, fun a' => hbv c _ (L.childBuyers_mem c a'), d, fun a' => ?_,
      fun a' b' hG hnot => ?_⟩
    · have h := e a'
      change _ ≤ _ * (V _).val (L.bank c).toSet at h
      rw [← hset c] at h
      exact h
    · have h := f a' b' hG hnot
      change _ + (V _).val (L.bank c).toSet ≤ _ at h
      rw [← hset c] at h
      exact h
  · intro c a' b _ hb hab
    obtain ⟨x, y⟩ := h15 c a' b hb hab
    refine ⟨fun c' hc' => ?_, y⟩
    have h := x c' hc'
    change _ + (V _).val (L.bank c').toSet ≤ _ at h
    rw [← hset c'] at h
    exact h

/-- The refund context in the form of `DivisionToolkit` (the definitions agree). -/
def toV1 (ctx : DivisionToolkitV2.DivB3RefundCtx k) : DivisionToolkit.DivB3RefundCtx k :=
  ⟨ctx.U, ctx.pos, ctx.A₀, ctx.M₀, ctx.G_pos, ctx.refundTitles, ctx.refund, ctx.rstar,
    ctx.τnext, ctx.d_min⟩

lemma toV1_valid {V : Fin k → CakeValuation} {ctx : DivisionToolkitV2.DivB3RefundCtx k}
    (h : ctx.Valid V) : (toV1 ctx).Valid V :=
  ⟨h.k_ge, h.τ_pos, h.d_pos, h.rstar_pos, h.rstar_le, h.refund_nonneg, h.refund_zero,
    h.refund_card_le, h.residual_ge, h.pos_ne, h.pos_iff, h.G_pos_ok, h.M_open, h.entry⟩

variable {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}

lemma stepIntegral_null {E : Chart} {w : CakeValuation} (h : w.val E.toSet = 0) (g : StepFn E) :
    stepIntegral E g w = 0 := by
  unfold stepIntegral
  refine Finset.sum_eq_zero fun r _ => ?_
  have hsub : (E.segs.get r).toSet ⊆ E.toSet :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨_, List.get_mem E.segs r, hx⟩
  have : w.val (E.segs.get r).toSet = 0 :=
    le_antisymm (h ▸ w.val_mono hsub) (w.val_nonneg _)
  rw [this, mul_zero]

/-- **The measured split matches the division**: the context of the Section B.3 call is the
restored bank with the division's scores and open comparisons. -/
lemma measuredCompat {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk1 : 1 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores (fun a => V (buyers a))) :
    MeasuredCompat V buyers I.E I.G I.preScores (toV1 (mkCtx I exc)) := by
  obtain ⟨hnn, hw, hres, -, hM, hshort⟩ := hacct
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hwpos : 0 < I.acct.w_star := lt_of_lt_of_le (by positivity) hw
  set Aeff : Fin k → Fin k → ℝ := fun a' b' =>
    I.preScores a' b' + stepIntegral I.E (I.acct.refund b') (V (buyers a'))
  have hτ : tauParam k ≤ ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ := by
    unfold tauParam MeasuredGap.bigN
    push_cast
    have hN : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  refine
    { U_eq := rfl
      A₀_eq := rfl
      M₀_perf := hM
      G_sub := Finset.filter_subset _ _
      G_sup := fun e he h1 h2 => Finset.mem_filter.mpr ⟨he, h1, h2⟩
      τ_le := (tauK_eq_tauParam k).le
      frozen_entry := fun i _ f _ hedge => ?_
      null_fav := fun a ha b hb => ?_ }
  · show I.preScores i f + ∫ x in DivisionToolkit.unionSegIco I.E,
        liftK I.E (I.acct.refund f) x ∂(V (buyers i)).measure ≤
      I.preScores i (I.acct.M_acct i) + ∫ x in DivisionToolkit.unionSegIco I.E,
        liftK I.E (I.acct.refund (I.acct.M_acct i)) x ∂(V (buyers i)).measure +
      ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ * ((V (buyers i)).val (DivisionToolkit.unionSegIco I.E) -
        ∑ l : Fin k, ∫ x in DivisionToolkit.unionSegIco I.E,
          liftK I.E (I.acct.refund l) x ∂(V (buyers i)).measure)
    simp_rw [int_liftK hR]
    rw [DivIn.val_union_eq hR, ← stepIntegral_residual hR]
    have h1 := BipOpenGraph.sub_le_rowShortfall Aeff I.acct.M_acct hedge
    have h2 := hshort i
    have hX : 0 ≤ stepIntegral I.E (fun r => 1 - ∑ b : Fin k, I.acct.refund b r)
        (V (buyers i)) := stepIntegral_nonneg _ (fun r => hwpos.le.trans (hres r)) _
    have h3 := mul_le_mul_of_nonneg_right hτ hX
    simp only [Aeff] at h1
    linarith
  · have hnull : (V (buyers a)).val I.E.toSet = 0 := by
      have : ¬ 0 < (V (buyers a)).val I.E.toSet := by
        rw [← DivIn.pos_iff hF a, ← DivIn.mem_posSet]; exact ha
      exact le_antisymm (not_lt.mp this) ((V (buyers a)).val_nonneg _)
    have h1 := BipOpenGraph.sub_le_rowShortfall Aeff I.acct.M_acct hb
    have h2 := hshort a
    simp only [Aeff, stepIntegral_null hnull] at h1 h2
    show I.preScores a b ≤ I.preScores a (I.acct.M_acct a)
    linarith

/-- The layout of a measured split, with its child banks cut from the recorded pieces of the
restored chart. -/
noncomputable def measLayoutK {Color : Type} (E : Chart) (pos : Finset (Fin k))
    (side : Fin k → Bool) (out : MeasuredGap.B3Out k) (fs : Fin k → Fin k → ℝ) (l₀ : Fin k)
    (L : List (PhysicalDivision.RPiece k Color)) (bv : Bool → Fin k → List ℝ) : Layout k :=
  { measuredLayout E pos side out ⟨fun _ _ => [], fs⟩ l₀ with
    bank := fun c => DivisionToolkitV2.childBankOfRaw (pieceChart L) (rawOf out (sideOf c))
    bankVals := fun c => bv (sideOf c) }

lemma segListSet_rawOf (out : MeasuredGap.B3Out k) (σ : Bool) :
    DivisionToolkitV2.segListSet (rawOf out σ) = MeasuredGap.chartSet (MeasuredGap.childOf out σ) := by
  ext x
  simp [DivisionToolkitV2.segListSet, rawOf, MeasuredGap.chartSet,
    DivisionToolkitV2.mgSegToCISeg_toSet]

/-- **A measured split is a valid physical division** (Sections B.3–B.5): its child banks are
read on the recorded pieces with `m₂ ≤ 6 k |nb|` queries, within the Section B.5 budget. -/
theorem measuredK_valid {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores (fun a => V (buyers a)))
    (hβ : lam k ^ 30 ≤ I.plan.beta) (hexc : I.ExcOK (2 * H_levels k + 4) exc)
    {st : PhysicalDivision.DivState k (KCol I exc)} {s1 : PhysicalDivision.B1State k (KCol I exc)}
    {inp : PhysicalDivision.B3In k (KCol I exc)} {out : MeasuredGap.B3Out k}
    {fs : Fin k → Fin k → ℝ}
    (hpost : PhysicalDivision.DivPost (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
      (post3K I exc (fun a => V (buyers a))) (.measured st s1 inp (some (out, fs))))
    {m₁ : ℕ} (hm₁ : m₁ ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
      (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (.measured st s1 inp (some (out, fs))))
    (l₀ : Fin k) :
    PhysicalDivision.SpecN (fun a => V (buyers a))
      (fun bv m₂ => PhysicalDivisionResult.Valid C_div_k16 V buyers I.E I.G I.preScores
        (measLayoutK I.E I.posSet (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
          out fs l₀ inp.chart bv).toResult (m₁ + m₂))
      (readBoth inp.chart out) := by
  set v : Fin k → CakeValuation := fun a => V (buyers a) with hv
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hctx := ctxValid hR hF hk2 hacct hβ hexc
  have hctx1 := toV1_valid hctx
  have hthr := PhysicalDivision.thr_le_six_sMeas hpost
  obtain ⟨hP3, hrest⟩ := hpost
  obtain ⟨⟨out', fs', u, heq, hyp, hP, hfs, nb, hnb1, hnb2, hnbk⟩, hOKc, hUc, hfroz⟩ := hP3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
  -- the child banks
  have hcv : ∀ σ, MeasuredGap.ChartValid (MeasuredGap.childOf out σ) := by
    intro σ; cases σ
    · exact hP.phys.1 (Sum.inr false)
    · exact hP.phys.1 (Sum.inr true)
  have hends : ∀ σ, DivisionToolkitV2.mgChartEnds (MeasuredGap.childOf out σ) ⊆
      DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo inp.chart) ∪ nb := by
    intro σ; cases σ
    · exact hnb2
    · exact hnb1
  have hUset : MeasuredGap.chartSet (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).U =
      DivisionToolkit.unionSegIco I.E := by
    show MeasuredGap.chartSet (DivisionToolkitV2.rchartToMGChart
      (DivisionToolkitV2.rpieceListToRChart inp.chart)) = _
    rw [DivisionToolkitV2.rchartToMGChart_chartSet,
      (DivisionToolkitV2.rpieceListToRChart_ok_and_set hOKc).2]
    exact hUc
  have hchild_sub : ∀ σ, MeasuredGap.chartSet (MeasuredGap.childOf out σ) ⊆
      DivisionToolkit.unionSegIco I.E := by
    intro σ x hx
    rw [← hUset, ← hP.phys.2.2]
    refine Set.mem_iUnion.mpr ⟨Sum.inr σ, ?_⟩
    cases σ <;> exact hx
  refine (PhysicalDivision.SpecN.of_spec (readBoth_spec hOKc hcv hends)).mono
    fun bv m₂ ⟨hbv, hm₂⟩ => ?_
  -- the validity of the original measured layout
  set ctx1 := toV1 (mkCtx I exc) with hctx1_def
  let recV : MeasuredRec k :=
    ⟨fun σ i => (DivisionToolkit.mgChartToCIChart (MeasuredGap.childOf out σ)).segs.map
      (fun s => (V (buyers i)).val (Set.Icc s.a s.b)), fs⟩
  have hpost1 : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (MeasuredPost v ctx1)
      (.measured st s1 inp (some out)) :=
    ⟨⟨⟨out, u, rfl, hyp, hP⟩, hOKc, hUc, hfroz⟩, hrest⟩
  have hrec_sc : ∀ i ∈ ctx1.pos, ∀ l, (i, l) ∈ out.G.edges →
      recV.sc i l = I.preScores i l + (V (buyers i)).val (MeasuredGap.chartSet (out.H l)) := by
    intro i _ l hl
    have hl' := (hctx.G_pos_ok _ (hP.G_sub hl)).2
    show fs i l = _
    rw [hfs i l]
    unfold MeasuredGap.finalScore
    congr 1
    show (if (mkCtx I exc).M₀.symm l ∈ (mkCtx I exc).pos then (mkCtx I exc).A₀ i l else _) = _
    rw [ite_eq_left hl']
    rfl
  have heP : DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc) (some (out, fs)) =
      DivisionToolkit.divB3RefundEPlus ctx1 (some out) := rfl
  have hDC : PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
      (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (.measured st s1 inp (some (out, fs))) =
      PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
        (DivisionToolkit.divB3RefundEPlus ctx1) (.measured st s1 inp (some out)) := rfl
  have hmrec : m₂ ≤ cRec * (k ^ 2 * (1 + PhysicalDivision.sMeas (mkD I exc) inp) +
      k * DivisionToolkit.divB3RefundEPlus ctx1 (some out)) := by
    have heCl : MeasuredGap.eCl (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp) out =
        DivisionToolkit.divB3RefundEPlus ctx1 (some out) := rfl
    rw [heCl] at hnbk
    change k * nb.card ≤ c3B * (k * DivisionToolkit.divB3RefundEPlus ctx1 (some out)) +
      cLB * k ^ 2 * (mkD I exc).thr at hnbk
    set e := DivisionToolkit.divB3RefundEPlus ctx1 (some out)
    set s := PhysicalDivision.sMeas (mkD I exc) inp
    set t := (mkD I exc).thr
    have h1 : k ^ 2 * t ≤ 6 * (k ^ 2 * (1 + s)) := by
      calc k ^ 2 * t ≤ k ^ 2 * (6 * s) := Nat.mul_le_mul_left _ hthr
        _ ≤ k ^ 2 * (6 * (1 + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (k ^ 2 * (1 + s)) := by ring
    have h2 : m₂ ≤ 6 * (k * nb.card) := by
      have : 3 * k * nb.card + 3 * k * nb.card = 6 * (k * nb.card) := by ring
      omega
    have h3 : cLB * k ^ 2 * t ≤ cLB * (6 * (k ^ 2 * (1 + s))) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h1
    unfold cRec
    nlinarith [Nat.zero_le (c3B * (k ^ 2 * (1 + s))), Nat.zero_le (cLB * (k * e)),
      Nat.zero_le (k * e), Nat.zero_le (k ^ 2 * (1 + s))]
  have hval := measured_valid (V := V) (buyers := buyers) (D := mkD I exc) (Env := mkEnv I exc)
    (ctx := ctx1) hpost1 hR.E_valid hctx1 (measuredCompat hR hF hk1 hacct) rfl rfl
    (rec := recV) (fun _ _ _ _ => rfl) hrec_sc l₀
    (σ₀ := DivisionToolkitV2.divSigma0) (κ₀ := DivisionToolkitV2.divKappa0) (cL := cLB)
    le_rfl le_rfl le_rfl (m := m₁ + m₂) (m_rec := m₂) (C_rec := cRec)
    (by rw [← hDC]; omega) hmrec (C_div := C_div_k16)
    (by unfold C_div_k16; omega) (by show c3B + cRec ≤ C_div_k16; unfold C_div_k16; omega)
  -- replace the child banks by the banks read on the recorded pieces
  refine valid_replaceBank (L := measuredLayout I.E ctx1.pos
      (DivisionToolkit.divB3RefundToMGInput ctx1 inp).side out recV l₀)
    (fun c => DivisionToolkitV2.childBankOfRaw (pieceChart inp.chart) (rawOf out (sideOf c)))
    (fun c => bv (sideOf c)) (fun c => ?_) (fun c => ?_) (fun c i _ => hbv _ i) hval
  · exact (DivisionToolkitV2.childBankOfRaw_props (pieceChart_valid hOKc)
      (rawOf_valid (hcv _)) (rawOf_disj (hcv _))).1
  · rw [(DivisionToolkitV2.childBankOfRaw_props (pieceChart_valid hOKc)
      (rawOf_valid (hcv _)) (rawOf_disj (hcv _))).2, pieceChart_toSet hOKc, hUc,
      segListSet_rawOf]
    show _ = (DivisionToolkit.mgChartToCIChart (MeasuredGap.childOf out (sideOf c))).toSet
    rw [DivisionToolkit.mgChartToCIChart_toSet (hcv _)]
    exact Set.inter_eq_right.mpr (hchild_sub _)

end K16

end MeasuredValid

/-! ## Section 9: The length of the final chart of a first attempt

A first-attempt success starts from the initial chart, which has one piece per segment of `E`,
and each attempt adds at most `W` pieces. So the division read off its final chart has at most
`2 |E| + W` segments, a polynomial in `k` on an atom-coalesced bank. The controller's
postcondition does not remember the starting state, so we first show, from the shape of the
controller alone, that every rounded outcome without options comes from the initial state. -/

section FirstLength

open OracleDivSetup

variable {k : ℕ}

/-- Every leaf of a query tree satisfies `P`, whatever the answers. -/
def AllLeaves {n : ℕ} {α : Type} (P : α → Prop) : RWTree n α → Prop
  | .pure x => P x
  | .eval _ _ _ c => ∀ r, AllLeaves P (c r)
  | .cut _ _ _ c => ∀ r, AllLeaves P (c r)

lemma AllLeaves.of_forall {n : ℕ} {α : Type} {P : α → Prop} (h : ∀ x, P x) :
    ∀ t : RWTree n α, AllLeaves P t
  | .pure x => h x
  | .eval _ _ _ c => fun r => AllLeaves.of_forall h (c r)
  | .cut _ _ _ c => fun r => AllLeaves.of_forall h (c r)

lemma AllLeaves.mono {n : ℕ} {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ∀ {t : RWTree n α}, AllLeaves P t → AllLeaves Q t
  | .pure x, hp => h x hp
  | .eval _ _ _ _, hp => fun r => AllLeaves.mono h (hp r)
  | .cut _ _ _ _, hp => fun r => AllLeaves.mono h (hp r)

lemma AllLeaves.bind {n : ℕ} {α β : Type} {P : β → Prop} {f : α → RWTree n β} :
    ∀ {t : RWTree n α}, AllLeaves (fun x => AllLeaves P (f x)) t → AllLeaves P (t.bind f)
  | .pure _, h => h
  | .eval _ _ _ c, h => fun r => AllLeaves.bind (t := c r) (h r)
  | .cut _ _ _ c, h => fun r => AllLeaves.bind (t := c r) (h r)

lemma SpecN.and_leaves {n : ℕ} {V : Fin n → CakeValuation} {α : Type} {P : α → ℕ → Prop}
    {Q : α → Prop} {t : RWTree n α} (hs : PhysicalDivision.SpecN V P t) (hl : AllLeaves Q t) :
    PhysicalDivision.SpecN V (fun x m => P x m ∧ Q x) t := by
  revert hl
  induction hs with
  | pure hp => intro hl; exact .pure ⟨hp, hl⟩
  | eval ha hab hb _ ih => intro hl; exact .eval ha hab hb (ih (hl _))
  | cut ha ha1 ht ht1 _ ih => intro hl; exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hl b)

/-- **A rounded outcome without options comes from the initial state.** Every restart installs
options, so a successful attempt without options is the first one. -/
lemma divLoop_first_leaves {Base Out : Type} [DecidableEq Base]
    (D : PhysicalDivision.DivData k Base)
    (oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut)
    (sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) → List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ))
    (b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)),
      AllLeaves (fun o => ∀ st' s1, o = .rounded st' s1 → st'.opt = none → st' = st)
        (PhysicalDivision.divLoop D oracle sel b3 fuel st)
  | 0, st => fun st' s1 h => by cases h
  | fuel + 1, st => by
      unfold PhysicalDivision.divLoop
      refine AllLeaves.bind (AllLeaves.of_forall (fun res => ?_) _)
      cases res with
      | done s1 =>
          intro st' s1' h _
          cases h; rfl
      | stopBud s1 =>
          refine AllLeaves.mono ?_ (divLoop_first_leaves D oracle sel b3 fuel (D.restart st s1))
          intro o ho st' s1' h hnone
          have := ho st' s1' h hnone
          subst this
          simp [PhysicalDivision.DivData.restart] at hnone
      | stopThr s1 =>
          refine AllLeaves.bind (AllLeaves.of_forall (fun out => ?_) _)
          intro st' s1' h; cases h
      | fuelOut _ => intro st' s1' h; cases h

namespace K16

variable {I : DivIn k} {exc : Finset (Fin k)} {v : Fin k → CakeValuation}

/-- One attempt grows the chart by at most `W` pieces. -/
lemma pot_mul_ends_le (hends : ∀ B B' R R', B ≤ B' → R ≤ R' →
      (mkEnv I exc).ends B R ≤ (mkEnv I exc).ends B' R')
    (st : PhysicalDivision.DivState k (KCol I exc)) :
    PhysicalDivision.pot ((mkD I exc).attP st) ((mkD I exc).attSt st) *
        (mkEnv I exc).ends (mkEnv I exc).Bmax ((mkD I exc).attP st).Rmax ≤
      (mkD I exc).W (mkEnv I exc) := by
  unfold PhysicalDivision.pot PhysicalDivision.DivData.W
  have h1 := PhysicalDivision.order_length_le (mkD I exc) st.opt
  have h2 : ((mkD I exc).attP st).cap ≤ (mkD I exc).thr :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h3 : st.des.card ≤ k := by simpa using Finset.card_le_univ st.des
  have h4 : ((mkD I exc).attP st).Rmax ≤ (mkD I exc).thr + k := by
    unfold PhysicalDivision.B1Params.Rmax; exact Nat.add_le_add h2 h3
  refine Nat.mul_le_mul ?_ (hends _ _ _ _ le_rfl h4)
  show ((mkD I exc).order st.opt).length + (((mkD I exc).attP st).cap + 1 -
    PhysicalDivision.numClasses (mkD I exc).pos st.rep) ≤ _
  omega

/-- **The final chart of a first-attempt success** has at most `|E| + W` pieces. -/
lemma first_chart_length_le (hR : I.Recorded v)
    {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v)
      (.rounded (st0 I exc) s1)) :
    s1.chart.length ≤ I.E.segs.length + WK I exc := by
  obtain ⟨hI, -⟩ := hpost
  obtain ⟨-, -, -, hlen0, -⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := KCol I exc) hR.E_valid hR.bvals
  have hlen := hI.len
  have hgeo : (PhysicalDivision.geo s1.chart).length = s1.chart.length := List.length_map _
  have hW := pot_mul_ends_le (I := I) (exc := exc)
    (DivisionToolkitV2.concreteStepRoundEnds_mono _ _) (st0 I exc)
  have hW' : (mkD I exc).W (mkEnv I exc) = WK I exc := rfl
  change (PhysicalDivision.geo s1.chart).length + _ ≤
    (PhysicalDivision.geo (initK I exc)).length + _ at hlen
  have : (PhysicalDivision.geo (initK I exc)).length ≤ I.E.segs.length := hlen0
  omega

/-- The segment bound of a first-attempt division. -/
noncomputable def k16SegBound (I : DivIn k) (exc : Finset (Fin k)) : ℕ :=
  2 * (1000 * (k + 2)) ^ 10 + WK I exc

/-- **The output segments of a first-attempt success** are at most `2 (1000 (k + 2))^{10} + W`. -/
theorem first_segCount_le (hR : I.Recorded v) (hk : 1 ≤ k)
    (hsegs : I.E.segs.length ≤ (1000 * (k + 2)) ^ 10)
    {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v)
      (.rounded (st0 I exc) s1)) :
    segCount (I.resultOf (projL I exc s1.chart)) ≤ k16SegBound I exc := by
  have h1 := DivIn.segCount_resultOf_le (I := I) (exc := exc) hk (projL I exc s1.chart)
  have h2 := first_chart_length_le hR hpost
  have h3 : (projL I exc s1.chart).length = s1.chart.length := List.length_map _
  unfold k16SegBound
  omega

/-- `⌈k^{0.95}⌉ ≤ k`. -/
lemma thrK_le (hk : 1 ≤ k) : thrK k ≤ k := by
  unfold thrK
  refine Nat.ceil_le.mpr ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc (k : ℝ) ^ (0.95 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    _ = k := Real.rpow_one _

/-- **The growth `W` per attempt is polynomial in `k`**: at most
`(5k + 1) · C₃ · 4 · 1000 (k + 2) · k`, with `C₃` the boundary constant of the log-free
rounding. -/
lemma WK_le (hk2 : 2 ≤ k) (hexc : exc.card ≤ 2 * H_levels k + 4) :
    WK I exc ≤ (5 * k + 1) *
      (logFreeBoundaryConstant (1 / 20) DivisionToolkitV2.divBDeg DivisionToolkitV2.divBErr *
        (1000 * (k + 2) * (2 * k) * 2)) := by
  have hB : (BmaxK I exc : ℝ) ≤ PhysicalDivision.P0 DivisionToolkitV2.divL0 k :=
    (sigma7K I exc hk2 hexc).2.2.2
  have hB' : BmaxK I exc ≤ 1000 * (k + 2) := by
    have : PhysicalDivision.P0 DivisionToolkitV2.divL0 k = ((1000 * (k + 2) : ℕ) : ℝ) := by
      unfold PhysicalDivision.P0 DivisionToolkitV2.divL0; push_cast; ring
    rw [this] at hB; exact_mod_cast hB
  have hthr := thrK_le (k := k) (by omega)
  have hord := ordB_length_le I exc
  have hp := p_le I exc
  unfold WK DivisionToolkitV2.concreteStepRoundEnds
  refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ ?_)
  refine Nat.mul_le_mul_right 2 (Nat.mul_le_mul hB' (by omega))

end K16

end FirstLength

/-! ## Section 10: The options of a successful restart

A successful restart leaves the rounded options of Section B.4: the `X` and `Y` copies granted by
the last attempt, the statistic `Q` with the means `q` of the positive buyers, and the median
score `c₀`. They form a valid `OptionData` with `Λ = P₀^{-21002}`, `η = Λ^{10} γ₀` and
`δ = Λ^5 η`, which is what `OracleDivK16Restart` needs to build the intermediate division and the
prescribed plan of the largest part. -/

section RestartOptions

open OracleDivSetup

variable {k : ℕ}

namespace K16

variable {I : DivIn k} {exc : Finset (Fin k)}

/-- `Λ^4 P₀^{32} ≤ 1 / P₀`. -/
lemma lam4_mul_P32_le (k : ℕ) :
    lam k ^ 4 * PhysicalDivision.P0 DivisionToolkitV2.divL0 k ^ 32 ≤
      (PhysicalDivision.P0 DivisionToolkitV2.divL0 k)⁻¹ := by
  have hL : DivisionToolkitV2.divL0 = 1000 := rfl
  rw [hL]
  set P := PhysicalDivision.P0 1000 k with hP
  have hP1 : 1 ≤ P := by
    have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  set x := P⁻¹ with hx
  have hx0 : 0 ≤ x := inv_nonneg.mpr (by linarith)
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hxP : x * P = 1 := inv_mul_cancel₀ (by linarith)
  have h1 : lam k ^ 4 = x ^ 83976 * x ^ 32 := by
    rw [lam_eq]; unfold PhysicalDivision.Lam; rw [divD0_eq, ← pow_mul, ← pow_add]
  rw [h1, mul_assoc, ← mul_pow, hxP, one_pow, mul_one]
  calc x ^ 83976 ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
    _ = x := pow_one x

/-- **The options of a successful restart are valid** (Section B.4): with `η = Λ^{10} γ₀` and
`δ = Λ^5 η`, the rounded `X` and `Y` copies, the means of the statistic and the median score form
a valid `OptionData` on the positive buyers. -/
theorem restart_optionData {v : Fin k → CakeValuation} (hR : I.Recorded v) (hF : I.PlanFacts v)
    (hk16 : 16 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores v)
    (hβ : lam k ^ 30 ≤ I.plan.beta) (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc)
    {st : PhysicalDivision.DivState k (KCol I exc)} {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v)
      (.rounded st s1)) {Q : ℝ → ℝ} {c₀ : ℝ} (hopt : st.opt = some (Q, c₀)) :
    ∃ q : Fin k → ℝ,
      (∀ j ∈ I.posSet, q j * I.tot j =
        ∫ x in DivisionToolkit.unionSegIco I.E, Q x ∂(v j).measure) ∧
      (∀ j ∈ I.posSet, q j ∈ Set.Icc (0 : ℝ) 1) ∧
      ((mkD I exc).optionData v s1 q c₀ (etaK I) (deltaK I) st.des).Valid := by
  have H := stepDivHyp hR hF hk16 hacct hβ hS hexc
  obtain ⟨q, hq, hmed, hsep, h01⟩ := (hpost.2.2.2.2.2 Q c₀ hopt).stat
  refine ⟨q, hq, h01, ?_⟩
  have hη := etaK_pos (I := I) hF
  have hΛ := lam_pos' k
  have hΛ1 := lam_le_one' k
  have hσpos : (0 : ℝ) < (sigK k : ℝ) := by
    have := sigK_pos (k := k) (by omega); exact_mod_cast (show 0 < sigK k by omega)
  have hsum : ((((mkD I exc).order st.opt).map (mkEnv I exc).Bc).sum : ℝ) ≤ (sigK k : ℝ) := by
    exact_mod_cast H.sumBc st.opt
  have hd0 : 0 ≤ deltaK I := by unfold deltaK; positivity
  have hP := P0_pos k
  have hPL : (0 : ℝ) < PhysicalDivision.P0 DivisionToolkitV2.divL0 k := hP
  have hPL1 : 1 ≤ PhysicalDivision.P0 DivisionToolkitV2.divL0 k := by
    have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show 1 ≤ PhysicalDivision.P0 1000 k; linarith
  set P := PhysicalDivision.P0 DivisionToolkitV2.divL0 k with hPdef
  have hd : (mkD I exc).d = etaK I / P ^ 32 := rfl
  have hA := lam4_mul_P32_le k
  rw [← hPdef] at hA
  have hP32 : 1 ≤ P ^ 32 := one_le_pow₀ hPL1
  refine DivisionToolkitV2.optionData_valid_step H hpost hopt hq hmed hsep hd0 ?_ hΛ ?_ ?_ ?_ ?_
  · -- `δ ≤ η`
    unfold deltaK
    have : lam k ^ 5 ≤ 1 := pow_le_one₀ hΛ.le hΛ1
    nlinarith
  · show ((((mkD I exc).order st.opt).map (mkEnv I exc).Bc).sum : ℝ) *
      (etaK I / (sigK k : ℝ)) ≤ etaK I
    calc _ ≤ (sigK k : ℝ) * (etaK I / (sigK k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum (div_nonneg hη.le hσpos.le)
      _ = etaK I := by field_simp
  · show ((((mkD I exc).order st.opt).map (mkEnv I exc).Bc).sum : ℝ) *
      (deltaK I / (sigK k : ℝ)) ≤ deltaK I
    calc _ ≤ (sigK k : ℝ) * (deltaK I / (sigK k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum (div_nonneg hd0 hσpos.le)
      _ = deltaK I := by field_simp
  · -- `4 δ < 3 Λ d / 8`
    show 4 * deltaK I < 3 * lam k * (mkD I exc).d / 8
    rw [hd]
    unfold deltaK
    have hx : P⁻¹ ≤ 1 / 2000 := by
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := P0_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      show (2000 : ℝ) ≤ PhysicalDivision.P0 1000 k; linarith
    have hLη : 0 < lam k * etaK I := mul_pos hΛ hη
    have key : 32 * (lam k ^ 4 * P ^ 32) * (lam k * etaK I) < 3 * (lam k * etaK I) := by
      have : lam k ^ 4 * P ^ 32 ≤ 1 / 2000 := hA.trans hx
      nlinarith
    rw [show 3 * lam k * (etaK I / P ^ 32) / 8 = 3 * (lam k * etaK I) / (8 * P ^ 32) by
      field_simp]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · -- `Λ d / 8 ≤ η`
    show lam k * (mkD I exc).d / 8 ≤ etaK I
    rw [hd]
    have h1 : etaK I / P ^ 32 ≤ etaK I := div_le_self hη.le hP32
    have h2 : lam k * (etaK I / P ^ 32) ≤ etaK I / P ^ 32 := by
      have := div_nonneg hη.le (by positivity : (0 : ℝ) ≤ P ^ 32)
      nlinarith
    have h3 : 0 ≤ lam k * (etaK I / P ^ 32) := mul_nonneg hΛ.le (by positivity)
    linarith

end K16

end RestartOptions

/-! ## Section 11: The attempt and its outcomes -/

section Attempt

open OracleDivSetup OracleDivOutcomes

variable {k : ℕ}

/-- The colors of a `k ≥ 16` division with `p` positive buyers. -/
abbrev KColP (k p : ℕ) := PhysicalDivision.DColor (KBase k) p

/-- **The data of a successful restart**: the controller state of the successful attempt, its
final recorded chart, and the statistic and median score of the options. -/
structure RestartWitness (k p : ℕ) where
  st : PhysicalDivision.DivState k (KColP k p)
  s1 : PhysicalDivision.B1State k (KColP k p)
  Q : ℝ → ℝ
  c₀ : ℝ

/-- The outcome of a `k ≥ 16` attempt: a finished division (a first-attempt success or a
measured split), or a successful restart, which `OracleDivK16Restart` completes. -/
inductive K16StepOutcome (k p : ℕ) where
  | done (res : PhysicalDivisionResult k)
  | restart (w : RestartWitness k p)

/-- An empty result, for branches that never occur. -/
def dummyRes (k : ℕ) : PhysicalDivisionResult k :=
  ⟨fun _ => ⟨[]⟩, 0, Fin.elim0, Equiv.refl _⟩

namespace K16

variable (I : DivIn k) (exc : Finset (Fin k))

/-- Turn the controller's outcome into a division or a restart witness. A measured split reads
its two child banks. -/
noncomputable def processK (l₀ : Fin k) :
    PhysicalDivision.DivOutcome k (KCol I exc) (OutK k) → RWTree k (K16StepOutcome k I.posSet.card)
  | .rounded st s1 =>
      match st.opt with
      | none => .pure (.done (I.resultOf (projL I exc s1.chart)))
      | some (Q, c₀) => .pure (.restart ⟨st, s1, Q, c₀⟩)
  | .measured _ _ inp (some (out, fs)) =>
      (readBoth inp.chart out).map fun bv =>
        .done (measLayoutK I.E I.posSet (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
          out fs l₀ inp.chart bv).toResult
  | .measured _ _ _ none => .pure (.done (dummyRes k))
  | .fuelOut => .pure (.done (dummyRes k))

/-- The attempt on the `k` buyers. -/
noncomputable def attemptK (l₀ : Fin k) : RWTree k (K16StepOutcome k I.posSet.card) :=
  (loopK I exc).bind (processK I exc l₀)

/-- **What an attempt guarantees** with `m` queries. A finished division is valid with the
constant `C_div_k16`; it is either a first-attempt success, with at most
`k16SegBound` output segments, or a measured split, the layout `measLayoutK` of a Section B.3
output. A restart comes with the hypotheses and the postcondition of the controller, the valid
options of Section B.4 (`η = Λ^{10} γ₀`, `δ = Λ^5 η`), and the controller's query bound. -/
def K16Post {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) :
    K16StepOutcome k I.posSet.card → ℕ → Prop
  | .done res, m => PhysicalDivisionResult.Valid C_div_k16 V buyers I.E I.G I.preScores res m ∧
      (segCount res ≤ k16SegBound I exc ∨
        ∃ (inp : PhysicalDivision.B3In k (KCol I exc)) (out : MeasuredGap.B3Out k)
          (fs : Fin k → Fin k → ℝ) (l₀ : Fin k) (bv : Bool → Fin k → List ℝ),
          res = (measLayoutK I.E I.posSet
            (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
            out fs l₀ inp.chart bv).toResult)
  | .restart w, m =>
      DivisionToolkitV2.StepDivHyp (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
        (oracleK I exc) PhysicalDivision.cramerSel (b3K I exc)
        (post3K I exc (fun a => V (buyers a))) (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc))
        (fun R => R < thrK k) ∧
      PhysicalDivision.DivPost (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
        (post3K I exc (fun a => V (buyers a))) (.rounded w.st w.s1) ∧
      w.st.opt = some (w.Q, w.c₀) ∧
      (∃ q : Fin k → ℝ,
        (∀ j ∈ I.posSet, q j * I.tot j =
          ∫ x in DivisionToolkit.unionSegIco I.E, w.Q x ∂(V (buyers j)).measure) ∧
        (∀ j ∈ I.posSet, q j ∈ Set.Icc (0 : ℝ) 1) ∧
        ((mkD I exc).optionData (fun a => V (buyers a)) w.s1 q w.c₀ (etaK I) (deltaK I)
          w.st.des).Valid) ∧
      m ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
        (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (.rounded w.st w.s1)

variable {I exc}

/-- **A first-attempt success is a valid division** with the constant `C_div_k16`. -/
theorem firstK_valid {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores (fun a => V (buyers a)))
    (hβ : lam k ^ 30 ≤ I.plan.beta) (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc)
    {st : PhysicalDivision.DivState k (KCol I exc)} {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
      (post3K I exc (fun a => V (buyers a))) (.rounded st s1)) (hfirst : st.opt = none)
    {m : ℕ} (hm : m ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
      (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (.rounded st s1)) :
    PhysicalDivisionResult.Valid C_div_k16 V buyers I.E I.G I.preScores
      (I.resultOf (projL I exc s1.chart)) m := by
  have hL := finalK_of_post hR hF hk16 hacct hβ hS hexc hpost hfirst
  refine resultOf_validK hR hF (by omega) hL ?_
  have h1 := divCost_first_le (ePlus := DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc))
    (s1 := s1) hfirst (σ₀ := DivisionToolkitV2.divSigma0) (κ₀ := DivisionToolkitV2.divKappa0)
    (E := mkEnv I exc) (D := mkD I exc) le_rfl le_rfl
  have hsup : Finset.univ.sup (fun c : Fin (I.resultOf (projL I exc s1.chart)).numChildren =>
      ((I.resultOf (projL I exc s1.chart)).child c).k_sub) ≤ (bigC I).card :=
    Finset.sup_le fun c _ => members_le_bigC hF (List.get_mem _ _)
  have hs : (mkD I exc).s ≤ k - Finset.univ.sup
      (fun c : Fin (I.resultOf (projL I exc s1.chart)).numChildren =>
        ((I.resultOf (projL I exc s1.chart)).child c).k_sub) := by
    show k - (bigC I).card ≤ _
    omega
  have hC : 16 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 ≤ C_div_k16 := by
    unfold C_div_k16; omega
  calc m ≤ 16 * DivisionToolkitV2.divSigma0 * DivisionToolkitV2.divKappa0 *
        (k ^ 2 * (1 + (mkD I exc).s)) := hm.trans h1
    _ ≤ C_div_k16 * (k ^ 2 * (1 + (k - Finset.univ.sup
          (fun c : Fin (I.resultOf (projL I exc s1.chart)).numChildren =>
            ((I.resultOf (projL I exc s1.chart)).child c).k_sub)))) :=
        Nat.mul_le_mul hC (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs 1))

/-- **The outcomes are processed correctly.** -/
theorem processK_spec {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores (fun a => V (buyers a)))
    (hβ : lam k ^ 30 ≤ I.plan.beta) (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc) (l₀ : Fin k)
    (hsegs : I.E.segs.length ≤ (1000 * (k + 2)) ^ 10)
    (o : PhysicalDivision.DivOutcome k (KCol I exc) (OutK k)) (m₁ : ℕ)
    (ho : (PhysicalDivision.DivPost (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
        (post3K I exc (fun a => V (buyers a))) o ∧
      m₁ ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
        (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) o) ∧
      ∀ st' s1, o = .rounded st' s1 → st'.opt = none → st' = st0 I exc) :
    PhysicalDivision.SpecN (fun a => V (buyers a))
      (fun r m₂ => K16Post I exc V buyers r (m₁ + m₂)) (processK I exc l₀ o) := by
  obtain ⟨⟨hpost, hm⟩, hleaf⟩ := ho
  match o, hpost, hm, hleaf with
  | .rounded st s1, hpost, hm, hleaf =>
      rcases hopt : st.opt with _ | ⟨Q, c₀⟩
      · have he : processK I exc l₀ (.rounded st s1) =
            .pure (.done (I.resultOf (projL I exc s1.chart))) := by
          simp only [processK, hopt]
        rw [he]
        have hst := hleaf st s1 rfl hopt
        refine PhysicalDivision.SpecN.pure ⟨by
          rw [add_zero]; exact firstK_valid hR hF hk16 hacct hβ hS hexc hpost hopt hm, Or.inl ?_⟩
        subst hst
        exact first_segCount_le hR (by omega) hsegs hpost
      · have he : processK I exc l₀ (.rounded st s1) = .pure (.restart ⟨st, s1, Q, c₀⟩) := by
          simp only [processK, hopt]
        rw [he]
        exact PhysicalDivision.SpecN.pure
          ⟨stepDivHyp hR hF hk16 hacct hβ hS hexc, hpost, hopt,
            restart_optionData hR hF hk16 hacct hβ hS hexc hpost hopt,
            by rw [add_zero]; exact hm⟩
  | .measured st s1 inp (some (out, fs)), hpost, hm, _ =>
      have he : processK I exc l₀ (.measured st s1 inp (some (out, fs))) =
          (readBoth inp.chart out).map fun bv =>
            .done (measLayoutK I.E I.posSet
              (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
              out fs l₀ inp.chart bv).toResult := by
        simp only [processK]
      rw [he, RWTree.map]
      refine PhysicalDivision.SpecN.bind (measuredK_valid hR hF hk16 hacct hβ hexc hpost hm l₀)
        fun bv m₂ h => PhysicalDivision.SpecN.pure ⟨by rw [add_zero]; exact h,
          Or.inr ⟨inp, out, fs, l₀, bv, rfl⟩⟩
  | .measured st s1 inp none, hpost, _, _ =>
      exfalso
      obtain ⟨⟨⟨out', fs', u, heq, -⟩, -⟩, -⟩ := hpost
      exact absurd heq (by simp)
  | .fuelOut, hpost, _, _ => exact absurd hpost id

end K16

/-- The bundled input of a division. -/
def k16Input (E : Chart) (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k E) (plan : RawDivisionPlan k E) :
    DivIn k :=
  ⟨E, bvals, G_div, preScores, acct, plan⟩

/-- The exceptional titles chosen for a division. -/
noncomputable def k16Exc (I : DivIn k) : Finset (Fin k) := I.exc (2 * H_levels k + 4)

/-- **One `k ≥ 16` attempt** (Section B.4): the controller with the log-free rounding oracle, the
basis selector of Section B.1 and the refund-enabled Section B.3 call, run on the buyers
`buyers`, followed by the processing of its outcome. -/
noncomputable def runK16Attempt {n k : ℕ} (buyers : Fin k ↪ Fin n) (E : Chart)
    (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k E) (plan : RawDivisionPlan k E) :
    RWTree n (K16StepOutcome k (k16Input E bvals G_div preScores acct plan).posSet.card) :=
  if hk : 0 < k then
    MeasuredGap.relabelTree buyers
      (K16.attemptK (k16Input E bvals G_div preScores acct plan)
        (k16Exc (k16Input E bvals G_div preScores acct plan)) ⟨0, hk⟩)
  else .pure (.done (dummyRes k))

/-- **Specification of one `k ≥ 16` attempt**: under the recursion invariant, on a correctly
recorded bank, every run issues only valid queries, and returns either a valid division with the
constant `C_div_k16`, or a successful restart together with the hypotheses and postcondition of
the controller, within the controller's query bound. -/
theorem runK16Attempt_spec {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (bvals : Fin k → List ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk16 : 16 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : InternalPlanHyp E G_div preScores acct plan (fun a => V (buyers a))) :
    SpecDep V
      (K16.K16Post (k16Input E bvals G_div preScores acct plan)
        (k16Exc (k16Input E bvals G_div preScores acct plan)) V buyers)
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
    (SpecN.and_leaves (K16.loopK_spec hR hF hk16 hint.acct_valid hβ hS hexc hint.segs_le)
      (divLoop_first_leaves _ _ _ _ _ _))
    fun o m₁ ho => K16.processK_spec hR hF hk16 hint.acct_valid hβ hS hexc ⟨0, hk⟩
      hint.segs_le o m₁ ho

end Attempt

end LeanCubic.UpperBound.OracleDivK16Setup
