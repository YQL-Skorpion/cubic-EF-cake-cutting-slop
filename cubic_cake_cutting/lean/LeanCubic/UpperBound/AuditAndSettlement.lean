import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import LeanCubic.UpperBound.Subsidies
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Trial Construction, Stopping-Time Audit, and Parent Reserve Settlement

This module formalizes Appendices F.1, F.2, F.4, F.5 (stopping records, witness chaining,
private working-slot quota recuts, shifted-base targets, common-cap cancellation, two-layout
slot intactness, fine threshold choice, neutral front packets, unspent-account measurement
conversion, anchor funding, calibrated-reserve affordability, and Section E.4 one-piece bank
guarantees) and Appendices G.1 and G.3 (entry base shift and parent reserve settlement) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*.
-/

namespace LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators

/-! ## Section F.1: Stopping Records, Witness Chaining, and Private Quota Recuts -/

section SectionF1

/-! ### Stopping Records, Refund Densities, and Effective Tail Measures -/

/-- Residual unrefunded density `r(x) = 1 - ∑_l g_l(x)` on a held tail `E`
(Section F.1, p. 50, line 2581). -/
def residualDensity {Title : Type*} [Fintype Title] (g : Title → ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - ∑ l : Title, g l x

/-- Validity of pointwise promised title refund rates `g_l` on a held chart `E`:
each `g_l` is Borel measurable, nonnegative on `E`, and the total promised fraction
at each point of `E` is at most `1` (line 2581). -/
def ValidRefundRates {Title : Type*} [Fintype Title] (E : Set ℝ) (g : Title → ℝ → ℝ) : Prop :=
  (∀ l : Title, Measurable (g l)) ∧
  (∀ l : Title, ∀ x ∈ E, 0 ≤ g l x) ∧
  (∀ x ∈ E, ∑ l : Title, g l x ≤ 1)

lemma sum_refund_add_residualDensity {Title : Type*} [Fintype Title]
    (g : Title → ℝ → ℝ) (x : ℝ) :
    (∑ l : Title, g l x) + residualDensity g x = 1 := by
  unfold residualDensity
  ring

lemma residualDensity_nonneg {Title : Type*} [Fintype Title]
    {E : Set ℝ} {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g) {x : ℝ} (hx : x ∈ E) :
    0 ≤ residualDensity g x := by
  unfold residualDensity
  linarith [hg.2.2 x hx]

lemma residualDensity_le_one {Title : Type*} [Fintype Title]
    {E : Set ℝ} {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g) {x : ℝ} (hx : x ∈ E) :
    residualDensity g x ≤ 1 := by
  unfold residualDensity
  have hsum : 0 ≤ ∑ l : Title, g l x := Finset.sum_nonneg fun l _ => hg.2.1 l x hx
  linarith

lemma measurable_residualDensity {Title : Type*} [Fintype Title]
    {E : Set ℝ} {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g) :
    Measurable (residualDensity g) := by
  unfold residualDensity
  exact measurable_const.sub (Finset.measurable_sum Finset.univ fun l _ => hg.1 l)

@[simp]
lemma residualDensity_zero {Title : Type*} [Fintype Title] (x : ℝ) :
    residualDensity (fun (_ : Title) (_ : ℝ) => (0 : ℝ)) x = 1 := by
  simp [residualDensity]

/-- The ordinary transfer-list integrand `g_{l₁}(x) - g_{l₂}(x) + β * r(x)` lies in `[-1, 1]`
for `0 ≤ β ≤ 1` because all refund rates and the residual density are nonnegative and sum to `1`
(Section F.5, lines 2783–2784). -/
theorem abs_refund_diff_add_shortfall_le_one {Title : Type*} [Fintype Title] [DecidableEq Title]
    {E : Set ℝ} {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (l₁ l₂ : Title) {x : ℝ} (hx : x ∈ E) :
    |g l₁ x - g l₂ x + β * residualDensity g x| ≤ 1 := by
  have hr0 : 0 ≤ residualDensity g x := residualDensity_nonneg hg hx
  have hr1 : residualDensity g x ≤ 1 := residualDensity_le_one hg hx
  by_cases hEq : l₁ = l₂
  · subst hEq
    rw [sub_self, zero_add, abs_of_nonneg (mul_nonneg hβ0 hr0)]
    nlinarith
  · have hpair_le : g l₁ x + g l₂ x ≤ ∑ l : Title, g l x := by
      have hsub : ({l₁, l₂} : Finset Title) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hg.2.1 l x hx
      rwa [Finset.sum_pair hEq] at h1
    have htot := hg.2.2 x hx
    have hg1 : 0 ≤ g l₁ x := hg.2.1 l₁ x hx
    have hg2 : 0 ≤ g l₂ x := hg.2.1 l₂ x hx
    have hsum_r : g l₁ x + g l₂ x + residualDensity g x ≤ 1 := by
      unfold residualDensity
      linarith
    rw [abs_le]
    constructor <;> nlinarith

/-- Effective unrefunded measure `s_i = ∫_E r d v_i` of held tail `E` under valuation `v`
(lines 2581 and 2775). -/
noncomputable def effectiveTailVal {Title : Type*} [Fintype Title]
    (v : CakeValuation) (E : Set ℝ) (g : Title → ℝ → ℝ) : ℝ :=
  ∫ x in E, residualDensity g x ∂v.measure

/-- Promised refund value `∫_E g_l d v_i` to title `l` on held tail `E`. -/
noncomputable def refundTailVal (v : CakeValuation) (E : Set ℝ) (g_l : ℝ → ℝ) : ℝ :=
  ∫ x in E, g_l x ∂v.measure

lemma integrableOn_of_measurable_bounded (v : CakeValuation) {E : Set ℝ}
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x ∈ E, |f x| ≤ M)
    (hE : MeasurableSet E) :
    IntegrableOn f E v.measure := by
  refine Integrable.mono' (integrable_const (max M 0)) hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hE] with x hx
  simp only [Real.norm_eq_abs]
  exact (hM x hx).trans (le_max_left M 0)

lemma effectiveTailVal_bounds {Title : Type*} [Fintype Title]
    (v : CakeValuation) {E : Set ℝ} (hE : MeasurableSet E)
    {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g) :
    0 ≤ effectiveTailVal v E g ∧ effectiveTailVal v E g ≤ v.val E := by
  have hint_r : IntegrableOn (residualDensity g) E v.measure := by
    refine integrableOn_of_measurable_bounded v (measurable_residualDensity hg) (M := 1) ?_ hE
    intro x hx
    rw [abs_of_nonneg (residualDensity_nonneg hg hx)]
    exact residualDensity_le_one hg hx
  have hint_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E v.measure := by simp
  constructor
  · unfold effectiveTailVal
    exact setIntegral_nonneg hE fun x hx => residualDensity_nonneg hg hx
  · unfold effectiveTailVal CakeValuation.val
    have hle : ∫ x in E, residualDensity g x ∂v.measure ≤ ∫ _x in E, (1 : ℝ) ∂v.measure :=
      setIntegral_mono_on hint_r hint_one hE fun x hx => residualDensity_le_one hg hx
    simpa using hle

@[simp]
lemma effectiveTailVal_zero_refunds {Title : Type*} [Fintype Title]
    (v : CakeValuation) (E : Set ℝ) :
    effectiveTailVal v E (fun (_ : Title) (_ : ℝ) => (0 : ℝ)) = v.val E := by
  simp [effectiveTailVal, CakeValuation.val]

lemma effectiveTailVal_ge_floor {Title : Type*} [Fintype Title]
    (v : CakeValuation) {E : Set ℝ} (hE : MeasurableSet E)
    {g : Title → ℝ → ℝ} (hg : ValidRefundRates E g)
    {r_star : ℝ} (hfloor : ∀ x ∈ E, r_star ≤ residualDensity g x) :
    r_star * v.val E ≤ effectiveTailVal v E g := by
  have hint_r : IntegrableOn (residualDensity g) E v.measure := by
    refine integrableOn_of_measurable_bounded v (measurable_residualDensity hg) (M := 1) ?_ hE
    intro x hx
    rw [abs_of_nonneg (residualDensity_nonneg hg hx)]
    exact residualDensity_le_one hg hx
  have hint_c : IntegrableOn (fun _ : ℝ => r_star) E v.measure := by simp
  have hle : ∫ _x in E, r_star ∂v.measure ≤ ∫ x in E, residualDensity g x ∂v.measure :=
    setIntegral_mono_on hint_c hint_r hE hfloor
  have hlhs : (∫ _x in E, r_star ∂v.measure) = r_star * v.val E := by
    simp [CakeValuation.val, mul_comm]
  rw [← hlhs]
  exact hle

/-- A single witnessed comparison deletion recorded during a child trial
(Section F.1, lines 2581–2585). -/
structure WitnessedDeletion (Buyer Title : Type*) where
  buyer : Buyer
  retiredTitle : Title
  witnessTitle : Title
  thenTail : Set ℝ

/-- Measured-division return certificate: a bounded statistic `Q : ℝ → [0, 1]` and two rows
with distinct effective means in `r d σ_i` (line 2581). -/
structure MeasuredAccountRecord (Buyer : Type*) where
  stat : ℝ → ℝ
  stat_measurable : Measurable stat
  stat_mem_Icc : ∀ x : ℝ, stat x ∈ Set.Icc (0 : ℝ) 1
  row₁ : Buyer
  row₂ : Buyer
  mean₁ : ℝ
  mean₂ : ℝ
  means_ne : mean₁ ≠ mean₂

/-- Null-division return certificate identifying disjoint nonempty sets of positive and zero rows
(line 2581). -/
structure NullAccountRecord (Buyer : Type*) where
  posRows : Finset Buyer
  zeroRows : Finset Buyer
  disjoint : Disjoint posRows zeroRows
  pos_nonempty : posRows.Nonempty
  zero_nonempty : zeroRows.Nonempty

/-- Graph continuation or graph division certificate carrying the ordered list of witnessed
deletions and the resulting open graph (line 2581). -/
structure GraphAccountRecord (Buyer Title : Type*) where
  deletions : List (WitnessedDeletion Buyer Title)
  finalGraph : BipOpenGraph Buyer Title

/-- Outcome tag of a stopped layout (lines 2575–2582). -/
inductive StoppingOutcome (Buyer Title : Type*)
  | completion
  | continuation (rec : GraphAccountRecord Buyer Title)
  | graphDivision (rec : GraphAccountRecord Buyer Title)
  | measuredDivision (rec : MeasuredAccountRecord Buyer)
  | nullDivision (rec : NullAccountRecord Buyer)

/-- Full stopping record of a child trial (Section F.1, line 2581):
provisional physical grants, perfect matching `M`, held chart `E`, promised refund rates `g_l`,
and the outcome certificate. -/
structure StoppingRecord (Buyer Title : Type*) where
  provisionalGrants : Title → Set ℝ
  matching : Buyer ≃ Title
  heldTail : Set ℝ
  refundRates : Title → ℝ → ℝ
  outcome : StoppingOutcome Buyer Title

/-- Per-row child shortfall allowance `β`: `0` at completion, `u_{j+1}` for a continuation,
and `a_{j+1} / k` for any division (Section F.5, line 2781). -/
def StoppingOutcome.shortfallAllowance {Buyer Title : Type*}
    (out : StoppingOutcome Buyer Title) (u_next a_next_div_k : ℝ) : ℝ :=
  match out with
  | .completion => 0
  | .continuation _ => u_next
  | .graphDivision _ => a_next_div_k
  | .measuredDivision _ => a_next_div_k
  | .nullDivision _ => a_next_div_k

/-- A completion record holds an empty tail `E = ∅` and gives every row an exact open favorite
on the fully allocated chart (line 2581). -/
def StoppingRecord.IsValidCompletion {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (rec : StoppingRecord Buyer Title) (G : BipOpenGraph Buyer Title)
    (score : Buyer → Title → ℝ) : Prop :=
  rec.outcome = .completion ∧
  rec.heldTail = ∅ ∧
  rec.matching ∈ G.perfectMatchings ∧
  ∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
    score i l ≤ score i (rec.matching i)

/-! ### Depth Margin and Witness Chaining Theorem -/

/-- Guarded deletion margin `γ_j = 12 + j / (H + 2)` at depth `j` for maximum tree depth `H`
(Section F.1, line 2584; Section G.3, line 3062). -/
noncomputable def depthMargin (H j : ℕ) : ℝ :=
  12 + (j : ℝ) / ((H : ℝ) + 2)

lemma twelve_le_depthMargin (H j : ℕ) : (12 : ℝ) ≤ depthMargin H j := by
  unfold depthMargin
  have hdiv : 0 ≤ (j : ℝ) / ((H : ℝ) + 2) := by positivity
  linarith

lemma one_le_depthMargin (H j : ℕ) : (1 : ℝ) ≤ depthMargin H j :=
  le_trans (by norm_num) (twelve_le_depthMargin H j)

lemma depthMargin_lt_twenty {H j : ℕ} (hj : j ≤ H + 1) :
    depthMargin H j < 20 := by
  unfold depthMargin
  have hden : (0 : ℝ) < (H : ℝ) + 2 := by positivity
  have hnum : (j : ℝ) < (H : ℝ) + 2 := by
    have : (j : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hj
    linarith
  have hdiv : (j : ℝ) / ((H : ℝ) + 2) < 1 := (div_lt_one hden).mpr hnum
  linarith

lemma depthMargin_succ_sub (H j : ℕ) :
    depthMargin H (j + 1) - depthMargin H j = 1 / ((H : ℝ) + 2) := by
  unfold depthMargin
  have hden : ((H : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-- Single-link witness preservation (Section F.1, line 2584):
if witness `w` led retired rival `l` by at least `γ * σ_T` when the tail had value `σ_T`,
and subsequent grants before reaching final tail `E` (`0 ≤ σ_E ≤ σ_T`) did not decrease `w`'s
score and increased `l`'s score by at most `σ_T - σ_E`, then for any `1 ≤ γ` (in particular
`γ = γ_{j+1}`), `w` still leads `l` by at least `γ * σ_E` at the stop. -/
theorem witness_single_link_lead {γ σ_T σ_E S_then_w S_then_l S_fin_w S_fin_l : ℝ}
    (hγ : 1 ≤ γ) (hET : σ_E ≤ σ_T)
    (hlead : γ * σ_T ≤ S_then_w - S_then_l)
    (hw_mono : S_then_w ≤ S_fin_w)
    (hl_gain : S_fin_l - S_then_l ≤ σ_T - σ_E) :
    γ * σ_E ≤ S_fin_w - S_fin_l := by
  have h1 : (γ - 1) * (σ_T - σ_E) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hET)
  linarith

/-- Measure-theoretic single-link witness preservation for a `CakeValuation` `σ_i`:
if `E ⊆ T` are measurable charts and intervening physical grants `G_w, G_l ⊆ T \ E` are added
to `w` and `l` respectively, any lead `≥ γ_{j+1} * σ_i(T)` at retirement becomes a lead
`≥ γ_{j+1} * σ_i(E)` at the stop (line 2584). -/
theorem witness_single_link_cakeValuation (σ_i : CakeValuation) (H j : ℕ)
    {E T G_l : Set ℝ} (hE_meas : MeasurableSet E) (hET : E ⊆ T) (hGl : G_l ⊆ T \ E)
    {S_then_w S_then_l Δ_w : ℝ} (hΔ_w : 0 ≤ Δ_w)
    (hlead : depthMargin H (j + 1) * σ_i.val T ≤ S_then_w - S_then_l) :
    depthMargin H (j + 1) * σ_i.val E ≤
      (S_then_w + Δ_w) - (S_then_l + σ_i.val G_l) := by
  have hTE : σ_i.val E ≤ σ_i.val T := σ_i.val_mono hET
  have hunion : (T \ E) ∪ E = T := Set.sdiff_union_of_subset hET
  have hval_split : σ_i.val (T \ E) + σ_i.val E = σ_i.val T := by
    have h := σ_i.val_union_disjoint (S := T \ E) (T := E) Set.disjoint_sdiff_left hE_meas
    rw [hunion] at h
    exact h.symm
  have hGl_le : σ_i.val G_l ≤ σ_i.val T - σ_i.val E := by
    have h1 : σ_i.val G_l ≤ σ_i.val (T \ E) := σ_i.val_mono hGl
    linarith
  exact witness_single_link_lead (one_le_depthMargin H (j + 1)) hTE hlead
    (by linarith) (by linarith)

/-- Data of one link in a retired witness chain in row `i`: at retirement on tail `T_r` (`σ_E ≤ σ_T`),
`nextTitle` led `currTitle` by `≥ γ * σ_T`, and intervening grants cost at most `σ_T - σ_E`. -/
structure RetiredLinkSpec {Title : Type*} (γ σ_E : ℝ) (S_fin : Title → ℝ)
    (l₁ l₂ : Title) : Prop where
  exists_snapshot :
    ∃ (σ_T S_then₁ S_then₂ : ℝ),
      σ_E ≤ σ_T ∧
      γ * σ_T ≤ S_then₂ - S_then₁ ∧
      S_then₂ ≤ S_fin l₂ ∧
      S_fin l₁ - S_then₁ ≤ σ_T - σ_E

/-- Inductive chain of `≥ 1` retired witness links `l₀ → l₁ → ... → l_m` (`m ≥ 1`). -/
inductive WitnessChain {Title : Type*} (γ σ_E : ℝ) (S_fin : Title → ℝ) :
    Title → Title → Prop
  | single {l₀ l₁ : Title} :
      RetiredLinkSpec γ σ_E S_fin l₀ l₁ →
      WitnessChain γ σ_E S_fin l₀ l₁
  | step {l₀ l₁ l₂ : Title} :
      RetiredLinkSpec γ σ_E S_fin l₀ l₁ →
      WitnessChain γ σ_E S_fin l₁ l₂ →
      WitnessChain γ σ_E S_fin l₀ l₂

/-- Chaining arbitrary-length witness links (Section F.1, lines 2584–2585):
if `1 ≤ γ` and `0 ≤ σ_E`, then along any finite chain `l₀ → ... → w` of retired witnesses,
the surviving witness `w` leads `l₀` by at least `γ * σ_E` at the stop. -/
theorem witness_chain_lead {Title : Type*} {γ σ_E : ℝ} (hγ : 1 ≤ γ) (hE : 0 ≤ σ_E)
    {S_fin : Title → ℝ} {l₀ w : Title}
    (hchain : WitnessChain γ σ_E S_fin l₀ w) :
    γ * σ_E ≤ S_fin w - S_fin l₀ := by
  induction hchain with
  | single hlink =>
      rcases hlink.exists_snapshot with ⟨σ_T, S₁, S₂, hET, hlead, hw, hl⟩
      exact witness_single_link_lead hγ hET hlead hw hl
  | step hlink _ ih =>
      rcases hlink.exists_snapshot with ⟨σ_T, S₁, S₂, hET, hlead, hw, hl⟩
      have hfirst : γ * σ_E ≤ _ := witness_single_link_lead hγ hET hlead hw hl
      have hnonneg : 0 ≤ γ * σ_E := mul_nonneg (le_trans zero_le_one hγ) hE
      linarith

/-- **Witness Chaining Theorem** (Section F.1, lines 2583–2585):
For depth margin `γ_{j+1} = 12 + (j + 1) / (H + 2)`, if a retired title `l₀` in row `i` is connected
by a finite chain of retired witnesses to a surviving open title `w` (`(i, w) ∈ G_final.edges`),
and the child's final matching `M` has row shortfall at most `(a_next / k) * σ_i(E)` on `G_final`,
then `M i` leads `l₀` at the child's stop by at least `(γ_{j+1} - a_next / k) * σ_i(E)`. -/
theorem witness_chain_matched_lead {Buyer Title : Type*} [Fintype Title]
    [DecidableEq Buyer] [DecidableEq Title]
    (H j : ℕ) {G_final : BipOpenGraph Buyer Title}
    (S_fin : Buyer → Title → ℝ) (M : Buyer ≃ Title)
    {i : Buyer} {l₀ w : Title} {σ_E a_next k : ℝ}
    (hE : 0 ≤ σ_E)
    (hchain : WitnessChain (depthMargin H (j + 1)) σ_E (S_fin i) l₀ w)
    (hw_open : (i, w) ∈ G_final.edges)
    (hshort : G_final.rowShortfall S_fin M i ≤ (a_next / k) * σ_E) :
    (depthMargin H (j + 1) - a_next / k) * σ_E ≤ S_fin i (M i) - S_fin i l₀ := by
  have hlead_w : depthMargin H (j + 1) * σ_E ≤ S_fin i w - S_fin i l₀ :=
    witness_chain_lead (one_le_depthMargin H (j + 1)) hE hchain
  have htrail : S_fin i w - S_fin i (M i) ≤ G_final.rowShortfall S_fin M i :=
    G_final.sub_le_rowShortfall S_fin M hw_open
  linarith

/-- Chronological specification of an ordered list of guarded deletions transforming open graph
`G_cur` into `G_final`: each step retires an edge `(d.buyer, d.retiredTitle)` witnessed by a
currently open edge `(d.buyer, d.witnessTitle)` (`d.witnessTitle ≠ d.retiredTitle`) satisfying
`RetiredLinkSpec`. -/
inductive ValidOrderedDeletions {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title]
    (γ : ℝ) (σ_E : Buyer → ℝ) (S_fin : Buyer → Title → ℝ) :
    BipOpenGraph Buyer Title → List (WitnessedDeletion Buyer Title) →
      BipOpenGraph Buyer Title → Prop
  | nil (G : BipOpenGraph Buyer Title) :
      ValidOrderedDeletions γ σ_E S_fin G [] G
  | cons {G : BipOpenGraph Buyer Title} (d : WitnessedDeletion Buyer Title)
      {rest : List (WitnessedDeletion Buyer Title)} {G_final : BipOpenGraph Buyer Title} :
      (d.buyer, d.retiredTitle) ∈ G.edges →
      (d.buyer, d.witnessTitle) ∈ G.edges →
      d.witnessTitle ≠ d.retiredTitle →
      RetiredLinkSpec γ (σ_E d.buyer) (S_fin d.buyer) d.retiredTitle d.witnessTitle →
      ValidOrderedDeletions γ σ_E S_fin ⟨G.edges.erase (d.buyer, d.retiredTitle)⟩ rest G_final →
      ValidOrderedDeletions γ σ_E S_fin G (d :: rest) G_final

/-- Every edge present in `G` is either still open in `G_final` or connected via `WitnessChain`
to an edge still open in `G_final`. -/
lemma exists_open_or_witnessChain_of_validOrderedDeletions
    {Buyer Title : Type*} [DecidableEq Buyer] [DecidableEq Title]
    {γ : ℝ} {σ_E : Buyer → ℝ} {S_fin : Buyer → Title → ℝ}
    {G G_final : BipOpenGraph Buyer Title} {dels : List (WitnessedDeletion Buyer Title)}
    (hdels : ValidOrderedDeletions γ σ_E S_fin G dels G_final) :
    ∀ {i : Buyer} {l : Title}, (i, l) ∈ G.edges →
      (i, l) ∈ G_final.edges ∨
      ∃ w : Title, (i, w) ∈ G_final.edges ∧ WitnessChain γ (σ_E i) (S_fin i) l w := by
  induction hdels with
  | nil _ =>
      intro i l hil
      exact Or.inl hil
  | @cons G d rest G_final _ hw_edge hne hlink _ ih =>
      intro i l hil
      by_cases heq : (i, l) = (d.buyer, d.retiredTitle)
      · cases Prod.mk.inj heq with
        | intro hi hl =>
            subst hi; subst hl
            have hw_erased : (d.buyer, d.witnessTitle) ∈
                (G.edges.erase (d.buyer, d.retiredTitle)) :=
              Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).2, hw_edge⟩
            rcases ih hw_erased with hw_fin | ⟨w, hw_fin, hchain⟩
            · exact Or.inr ⟨d.witnessTitle, hw_fin, .single hlink⟩
            · exact Or.inr ⟨w, hw_fin, .step hlink hchain⟩
      · have hil_erased : (i, l) ∈ G.edges.erase (d.buyer, d.retiredTitle) :=
          Finset.mem_erase.mpr ⟨heq, hil⟩
        exact ih hil_erased

/-- **Ordered Deletion-List Witness Chaining Theorem** (Section F.1, lines 2583–2585):
Along any valid ordered list of guarded deletions of any length from `G_init` to `G_final`,
every retired deletion `d ∈ dels` retains a final matched-title lead of at least
`(γ_{j+1} - a_next / k) * σ_{d.buyer}(E)`. -/
theorem ordered_deletions_witness_chaining
    {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (H j : ℕ) {σ_E : Buyer → ℝ} (hE : ∀ i : Buyer, 0 ≤ σ_E i)
    {S_fin : Buyer → Title → ℝ} (M : Buyer ≃ Title)
    {G_init G_final : BipOpenGraph Buyer Title}
    {dels : List (WitnessedDeletion Buyer Title)}
    (hdels : ValidOrderedDeletions (depthMargin H (j + 1)) σ_E S_fin G_init dels G_final)
    {a_next k : ℝ}
    (hshort : ∀ i : Buyer, G_final.rowShortfall S_fin M i ≤ (a_next / k) * σ_E i) :
    ∀ d ∈ dels,
      (depthMargin H (j + 1) - a_next / k) * σ_E d.buyer ≤
        S_fin d.buyer (M d.buyer) - S_fin d.buyer d.retiredTitle := by
  induction hdels with
  | nil _ =>
      intro d hd
      cases hd
  | @cons G d₀ rest G_final _ hw_edge hne hlink hrest ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · have hw_erased : (d.buyer, d.witnessTitle) ∈ G.edges.erase (d.buyer, d.retiredTitle) :=
          Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).2, hw_edge⟩
        rcases exists_open_or_witnessChain_of_validOrderedDeletions hrest hw_erased with
          hw_fin | ⟨w, hw_fin, hchain⟩
        · exact witness_chain_matched_lead H j S_fin M (hE d.buyer)
            (.single hlink) hw_fin (hshort d.buyer)
        · exact witness_chain_matched_lead H j S_fin M (hE d.buyer)
            (.step hlink hchain) hw_fin (hshort d.buyer)
      · exact ih hshort d hmem

/-! ### Private Working-Slot Pooling and Quota Recutting in `RWTree` -/

/-- An interval piece of `Cake = [0, 1]` annotated with explicit endpoints `[a, b] ⊆ [0, 1]`
so that Robertson–Webb `eval` and `cut` queries can address `[a, b]` directly while preserving
the exact underlying `Set ℝ` (including boundary points). -/
structure CakeSeg where
  set : Set ℝ
  a : ℝ
  b : ℝ

/-- A `CakeSeg` is valid if `set` is an `IsCakeInterval`, `0 ≤ a ≤ b ≤ 1`, and
`(a, b) ⊆ set ⊆ [a, b]`. -/
def CakeSeg.Valid (s : CakeSeg) : Prop :=
  IsCakeInterval s.set ∧
  0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ 1 ∧
  Set.Ioo s.a s.b ⊆ s.set ∧ s.set ⊆ Set.Icc s.a s.b

/-- Canonical endpoint extraction turning any `IsCakeInterval` into a `CakeSeg`. -/
noncomputable def CakeSeg.ofSet (I : Set ℝ) : CakeSeg :=
  open Classical in
  if I.Nonempty then ⟨I, sInf I, sSup I⟩ else ⟨I, 0, 0⟩

lemma CakeSeg.ofSet_set (I : Set ℝ) : (CakeSeg.ofSet I).set = I := by
  unfold CakeSeg.ofSet
  split_ifs <;> rfl

lemma CakeSeg.valid_ofSet {I : Set ℝ} (hI : IsCakeInterval I) :
    (CakeSeg.ofSet I).Valid := by
  unfold CakeSeg.ofSet
  by_cases hne : I.Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨hsub, hord⟩ := isCakeInterval_iff_ordConnected.mp hI
    have hbddBelow : BddBelow I := ⟨0, fun x hx => (hsub hx).1⟩
    have hbddAbove : BddAbove I := ⟨1, fun x hx => (hsub hx).2⟩
    have ⟨x₀, hx₀⟩ := hne
    have ha0 : 0 ≤ sInf I := le_csInf hne fun x hx => (hsub hx).1
    have hb1 : sSup I ≤ 1 := csSup_le hne fun x hx => (hsub hx).2
    have hab : sInf I ≤ sSup I := le_trans (csInf_le hbddBelow hx₀) (le_csSup hbddAbove hx₀)
    have hIoo : Set.Ioo (sInf I) (sSup I) ⊆ I := by
      intro x ⟨hax, hxb⟩
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hax
      obtain ⟨w, hw, hxw⟩ := exists_lt_of_lt_csSup hne hxb
      exact hord.out hu hw ⟨hux.le, hxw.le⟩
    have hIcc : I ⊆ Set.Icc (sInf I) (sSup I) :=
      fun x hx => ⟨csInf_le hbddBelow hx, le_csSup hbddAbove hx⟩
    exact ⟨hI, ha0, hab, hb1, hIoo, hIcc⟩
  · simp only [hne, ↓reduceIte]
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨hI, le_rfl, le_rfl, zero_le_one, by simp, by simp⟩

lemma val_Ioo_eq_val_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ioo a b) = v.val (Set.Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpair_disj : Disjoint ({a} : Set ℝ) {b} :=
      Set.disjoint_singleton.mpr (ne_of_lt hlt)
    have hpair_val : v.val ({a} ∪ {b}) = 0 := by
      rw [v.val_union_disjoint hpair_disj (measurableSet_singleton b)]
      simp
    have hunion : Set.Ioo a b ∪ ({a} ∪ {b}) = Set.Icc a b := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | rfl | rfl)
        · exact ⟨h1.le, h2.le⟩
        · exact ⟨le_rfl, hlt.le⟩
        · exact ⟨hlt.le, le_rfl⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨h1', h2'⟩
    have hdisj : Disjoint (Set.Ioo a b) ({a} ∪ {b}) := by
      rw [Set.disjoint_left]
      rintro x ⟨h1, h2⟩ (rfl | rfl)
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
    have hmeas : MeasurableSet ({a} ∪ {b} : Set ℝ) :=
      (measurableSet_singleton a).union (measurableSet_singleton b)
    rw [← hunion, v.val_union_disjoint hdisj hmeas, hpair_val, add_zero]

private lemma val_Ioc_eq_val_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ioc a b) = v.val (Set.Icc a b) := by
  have hunion : ({a} : Set ℝ) ∪ Set.Ioc a b = Set.Icc a b := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inl rfl
      · exact Or.inr ⟨h1', h2⟩
  have hdisj : Disjoint ({a} : Set ℝ) (Set.Ioc a b) := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [← hunion, v.val_union_disjoint hdisj measurableSet_Ioc, v.val_singleton, zero_add]

lemma val_Icc_split (v : CakeValuation) {a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    v.val (Set.Icc a x) + v.val (Set.Icc x b) = v.val (Set.Icc a b) := by
  have hunion : Set.Icc a x ∪ Set.Ioc x b = Set.Icc a b := Set.Icc_union_Ioc_eq_Icc hax hxb
  have hdisj : Disjoint (Set.Icc a x) (Set.Ioc x b) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact not_lt_of_ge hy1.2 hy2.1
  rw [← hunion, v.val_union_disjoint hdisj measurableSet_Ioc, val_Ioc_eq_val_Icc v hxb]

/-- Because `CakeValuation` is nonatomic, every valid `CakeSeg` has the exact same measure
as `[s.a, s.b]`. -/
lemma CakeSeg.val_eq_Icc {s : CakeSeg} (hs : s.Valid) (v : CakeValuation) :
    v.val s.set = v.val (Set.Icc s.a s.b) := by
  rcases hs with ⟨_, _, hab, _, hIoo, hIcc⟩
  apply le_antisymm (v.val_mono hIcc)
  rw [← val_Ioo_eq_val_Icc v hab]
  exact v.val_mono hIoo

/-- Left half `s.set ∩ (-∞, x]` of `s` at cut point `x`. -/
def CakeSeg.splitLeft (s : CakeSeg) (x : ℝ) : CakeSeg :=
  ⟨s.set ∩ Set.Iic x, s.a, x⟩

/-- Right half `s.set ∩ (x, ∞)` of `s` at cut point `x`. -/
def CakeSeg.splitRight (s : CakeSeg) (x : ℝ) : CakeSeg :=
  ⟨s.set ∩ Set.Ioi x, x, s.b⟩

lemma CakeSeg.split_disjoint (s : CakeSeg) (x : ℝ) :
    Disjoint (s.splitLeft x).set (s.splitRight x).set := by
  dsimp [CakeSeg.splitLeft, CakeSeg.splitRight]
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have h1 : y ≤ x := hy1.2
  have h2 : x < y := hy2.2
  exact not_lt_of_ge h1 h2

lemma CakeSeg.split_union (s : CakeSeg) (x : ℝ) :
    (s.splitLeft x).set ∪ (s.splitRight x).set = s.set := by
  dsimp [CakeSeg.splitLeft, CakeSeg.splitRight]
  rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioi, Set.inter_univ]

lemma CakeSeg.valid_splitLeft {s : CakeSeg} (hs : s.Valid) {x : ℝ}
    (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.splitLeft x).Valid := by
  rcases hs with ⟨hI, ha0, _, hb1, hIoo, hIcc⟩
  obtain ⟨hsub, hord⟩ := isCakeInterval_iff_ordConnected.mp hI
  have hI_left : IsCakeInterval (s.set ∩ Set.Iic x) :=
    isCakeInterval_iff_ordConnected.mpr
      ⟨Set.inter_subset_left.trans hsub, hord.inter Set.ordConnected_Iic⟩
  refine ⟨hI_left, ha0, hax, le_trans hxb hb1, ?_, ?_⟩
  · intro y ⟨hay, hyx⟩
    exact ⟨hIoo ⟨hay, lt_of_lt_of_le hyx hxb⟩, hyx.le⟩
  · intro y ⟨hyS, hyx⟩
    exact ⟨(hIcc hyS).1, hyx⟩

lemma CakeSeg.valid_splitRight {s : CakeSeg} (hs : s.Valid) {x : ℝ}
    (hax : s.a ≤ x) (hxb : x ≤ s.b) :
    (s.splitRight x).Valid := by
  rcases hs with ⟨hI, ha0, _, hb1, hIoo, hIcc⟩
  obtain ⟨hsub, hord⟩ := isCakeInterval_iff_ordConnected.mp hI
  have hI_right : IsCakeInterval (s.set ∩ Set.Ioi x) :=
    isCakeInterval_iff_ordConnected.mpr
      ⟨Set.inter_subset_left.trans hsub, hord.inter Set.ordConnected_Ioi⟩
  refine ⟨hI_right, le_trans ha0 hax, hxb, hb1, ?_, ?_⟩
  · intro y ⟨hxy, hyb⟩
    exact ⟨hIoo ⟨lt_of_le_of_lt hax hxy, hyb⟩, hxy⟩
  · intro y ⟨hyS, hxy⟩
    exact ⟨hxy.le, (hIcc hyS).2⟩

/-- Union of sets in a `List CakeSeg`. -/
def segListUnion (L : List CakeSeg) : Set ℝ :=
  ⋃ s ∈ L, s.set

@[simp]
lemma mem_segListUnion {x : ℝ} {L : List CakeSeg} :
    x ∈ segListUnion L ↔ ∃ s ∈ L, x ∈ s.set := by
  simp [segListUnion]

lemma segListUnion_append (xs ys : List CakeSeg) :
    segListUnion (xs ++ ys) = segListUnion xs ∪ segListUnion ys := by
  ext y
  simp only [mem_segListUnion, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨u, (hu | hu), hyu⟩
    · exact Or.inl ⟨u, hu, hyu⟩
    · exact Or.inr ⟨u, hu, hyu⟩
  · rintro (⟨u, hu, hyu⟩ | ⟨u, hu, hyu⟩)
    · exact ⟨u, Or.inl hu, hyu⟩
    · exact ⟨u, Or.inr hu, hyu⟩

lemma isCakeBundle_segListUnion {L : List CakeSeg} (hvalid : ∀ s ∈ L, s.Valid) :
    IsCakeBundle (segListUnion L) := by
  refine ⟨L.map CakeSeg.set, ?_, ?_⟩
  · intro I hI
    rcases List.mem_map.mp hI with ⟨s, hs, rfl⟩
    exact (hvalid s hs).1
  · ext x
    simp [segListUnion]

lemma val_segListUnion_eq_sum (v : CakeValuation) :
    ∀ (L : List CakeSeg),
      (∀ s ∈ L, s.Valid) →
      L.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) →
      v.val (segListUnion L) = (L.map (fun s => v.val s.set)).sum
  | [], _, _ => by simp [segListUnion]
  | s :: rest, hvalid, hpw => by
      obtain ⟨hdisj_head, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hs_valid : s.Valid := hvalid s List.mem_cons_self
      have hrest_valid : ∀ t ∈ rest, t.Valid :=
        fun t ht => hvalid t (List.mem_cons_of_mem s ht)
      have hrest_bundle : IsCakeBundle (segListUnion rest) :=
        isCakeBundle_segListUnion hrest_valid
      have hdisj_union : Disjoint s.set (segListUnion rest) := by
        rw [Set.disjoint_left]
        intro x hxs hxrest
        simp only [segListUnion, Set.mem_iUnion] at hxrest
        rcases hxrest with ⟨t, ht, hxt⟩
        exact Set.disjoint_left.mp (hdisj_head t ht) hxs hxt
      have hunion_cons : segListUnion (s :: rest) = s.set ∪ segListUnion rest := by
        ext x
        simp [segListUnion]
      rw [hunion_cons, v.val_union_disjoint hdisj_union hrest_bundle.measurableSet,
        List.map_cons, List.sum_cons, val_segListUnion_eq_sum v rest hrest_valid hpw_rest]

lemma val_setListUnion_eq_sum (v : CakeValuation) :
    ∀ (L : List (Set ℝ)),
      (∀ I ∈ L, IsCakeInterval I) →
      L.Pairwise Disjoint →
      v.val (⋃ I ∈ L, I) = (L.map v.val).sum
  | [], _, _ => by simp
  | I :: rest, hvalid, hpw => by
      obtain ⟨hdisj_head, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hrest_valid : ∀ J ∈ rest, IsCakeInterval J :=
        fun J hJ => hvalid J (List.mem_cons_of_mem I hJ)
      have hrest_bundle : IsCakeBundle (⋃ J ∈ rest, J) := ⟨rest, hrest_valid, rfl⟩
      have hdisj_union : Disjoint I (⋃ J ∈ rest, J) := by
        rw [Set.disjoint_left]
        intro x hxI hxrest
        simp only [Set.mem_iUnion] at hxrest
        rcases hxrest with ⟨J, hJ, hxJ⟩
        exact Set.disjoint_left.mp (hdisj_head J hJ) hxI hxJ
      have hunion_cons : (⋃ J ∈ (I :: rest), J) = I ∪ (⋃ J ∈ rest, J) := by
        ext x
        simp
      rw [hunion_cons, v.val_union_disjoint hdisj_union hrest_bundle.measurableSet,
        List.map_cons, List.sum_cons, val_setListUnion_eq_sum v rest hrest_valid hpw_rest]

private lemma RWTree.Spec.map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q : ℕ} {t : RWTree n α} {f : α → β}
    (ht : RWTree.Spec V postA q t) (hf : ∀ x, postA x → postB (f x)) :
    RWTree.Spec V postB q (t.map f) := by
  simpa [RWTree.map] using ht.bind (q₂ := 0) fun x hx => .pure (hf x hx)

/-- Evaluate every segment `[s.a, s.b]` in `pool` using one `askEval` query to `reader`. -/
def evalCakeSegs {n : ℕ} (reader : Fin n) : List CakeSeg → RWTree n (List (CakeSeg × ℝ))
  | [] => .pure []
  | s :: rest =>
      (RWTree.askEval reader s.a s.b).bind fun w =>
        (evalCakeSegs reader rest).map fun tail => (s, w) :: tail

lemma evalCakeSegs_spec {n : ℕ} (V : Fin n → CakeValuation) (reader : Fin n) :
    ∀ (pool : List CakeSeg),
      (∀ s ∈ pool, s.Valid) →
      RWTree.Spec V
        (fun res =>
          res.map Prod.fst = pool ∧
          ∀ p ∈ res, p.1.Valid ∧ p.2 = (V reader).val p.1.set)
        pool.length
        (evalCakeSegs reader pool)
  | [], _ => .pure ⟨rfl, by simp⟩
  | s :: rest, hvalid => by
      have hs : s.Valid := hvalid s List.mem_cons_self
      have hrest : ∀ t ∈ rest, t.Valid := fun t ht => hvalid t (List.mem_cons_of_mem s ht)
      dsimp [evalCakeSegs]
      have h1 := RWTree.Spec.askEval (V := V) reader hs.2.1 hs.2.2.1 hs.2.2.2.1
      rw [Nat.add_comm]
      refine h1.bind fun w hw =>
        (evalCakeSegs_spec V reader rest hrest).map fun tail htail => ?_
      refine ⟨by simp [htail.1], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨hs, hw.trans (CakeSeg.val_eq_Icc hs (V reader)).symm⟩
      · exact htail.2 p hmem

/-- Fill a single target quota `q ≥ 0` from a weighted segment pool `wpool`, returning
`(assignedSegs, remainingWeightedPool)`. Uses `[]` immediately when `q ≤ 0` (zero quota),
consumes whole segments without cut queries when `w ≤ q`, and issues at most `1` `askCut`
query when `0 < q < w`. -/
noncomputable def fillOneQuota {n : ℕ} (reader : Fin n) (q : ℝ) :
    List (CakeSeg × ℝ) → RWTree n (List CakeSeg × List (CakeSeg × ℝ))
  | [] => .pure ([], [])
  | (s, w) :: rest =>
      open Classical in
      if q ≤ 0 then
        .pure ([], (s, w) :: rest)
      else if w ≤ q then
        (fillOneQuota reader (q - w) rest).map fun res => (s :: res.1, res.2)
      else
        (RWTree.askCut reader s.a q).map fun x =>
          ([s.splitLeft x], (s.splitRight x, w - q) :: rest)

lemma fillOneQuota_spec {n : ℕ} (V : Fin n → CakeValuation) (reader : Fin n) :
    ∀ (wpool : List (CakeSeg × ℝ)) (q : ℝ),
      0 ≤ q →
      q ≤ (wpool.map Prod.snd).sum →
      (∀ p ∈ wpool, p.1.Valid ∧ p.2 = (V reader).val p.1.set) →
      (wpool.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) →
      RWTree.Spec V
        (fun res =>
          (q = 0 → res.1 = [] ∧ res.2 = wpool) ∧
          res.1.length + res.2.length ≤ wpool.length + 1 ∧
          (∀ s ∈ res.1, s.Valid) ∧
          (∀ p ∈ res.2, p.1.Valid ∧ p.2 = (V reader).val p.1.set) ∧
          (res.1 ++ res.2.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) ∧
          segListUnion (res.1 ++ res.2.map Prod.fst) = segListUnion (wpool.map Prod.fst) ∧
          (res.1.map (fun s => (V reader).val s.set)).sum = q ∧
          (res.2.map Prod.snd).sum = (wpool.map Prod.snd).sum - q)
        1
        (fillOneQuota reader q wpool)
  | [], q, hq0, hq_le, _, _ => by
      simp only [List.map_nil, List.sum_nil] at hq_le
      have hq_eq : q = 0 := le_antisymm hq_le hq0
      subst hq_eq
      exact .pure ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp,
        List.Pairwise.nil, rfl, by simp, by simp⟩
  | (s, w) :: rest, q, hq0, hq_le, hvalid, hpw => by
      unfold fillOneQuota
      obtain ⟨hs_valid, hw_eq⟩ := hvalid (s, w) List.mem_cons_self
      have hrest_valid : ∀ p ∈ rest, p.1.Valid ∧ p.2 = (V reader).val p.1.set :=
        fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
      obtain ⟨hdisj_s, hpw_rest⟩ := List.pairwise_cons.mp hpw
      by_cases hq_nonpos : q ≤ 0
      · simp only [hq_nonpos, ↓reduceIte]
        have hq_eq : q = 0 := le_antisymm hq_nonpos hq0
        subst hq_eq
        exact .pure ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp, hvalid,
          by simpa using hpw, by simp, by simp, by simp⟩
      · by_cases hw_le : w ≤ q
        · simp only [hq_nonpos, hw_le, ↓reduceIte]
          have hq_pos : 0 < q := lt_of_not_ge hq_nonpos
          have hsub0 : 0 ≤ q - w := sub_nonneg.mpr hw_le
          have hsub_le : q - w ≤ (rest.map Prod.snd).sum := by
            simp only [List.map_cons, List.sum_cons] at hq_le
            linarith
          have ih := fillOneQuota_spec V reader rest (q - w) hsub0 hsub_le hrest_valid hpw_rest
          refine ih.map fun res hres => ?_
          rcases hres with ⟨_, hlen, hv1, hv2, hpw_res, hunion_res, hsum1, hsum2⟩
          refine ⟨fun hq0' => False.elim (ne_of_gt hq_pos hq0'), ?_, ?_, hv2, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hlen ⊢
            omega
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact hs_valid
            · exact hv1 t hmem
          · rw [List.cons_append, List.pairwise_cons]
            refine ⟨?_, hpw_res⟩
            intro t ht
            have ht_in : t.set ⊆ segListUnion (res.1 ++ res.2.map Prod.fst) :=
              fun _ hy => mem_segListUnion.mpr ⟨t, ht, hy⟩
            rw [hunion_res] at ht_in
            rw [Set.disjoint_left]
            intro y hys hyt
            have hy_rest := ht_in hyt
            simp only [segListUnion, Set.mem_iUnion] at hy_rest
            rcases hy_rest with ⟨u, hu, hyu⟩
            exact Set.disjoint_left.mp (hdisj_s u hu) hys hyu
          · have hcons_u : ∀ (x : CakeSeg) (xs : List CakeSeg),
                segListUnion (x :: xs) = x.set ∪ segListUnion xs := by
              intro x xs; ext y; simp [segListUnion]
            rw [List.cons_append, hcons_u, hunion_res, List.map_cons, hcons_u]
          · simp only [List.map_cons, List.sum_cons, hsum1, ← hw_eq]
            ring
          · simp only [List.map_cons, List.sum_cons]
            linarith
        · simp only [hq_nonpos, hw_le, ↓reduceIte]
          have hq_pos : 0 < q := lt_of_not_ge hq_nonpos
          have hq_lt_w : q < w := lt_of_not_ge hw_le
          have hw_Icc : w = (V reader).val (Set.Icc s.a s.b) :=
            hw_eq.trans (CakeSeg.val_eq_Icc hs_valid (V reader))
          have ha0 : 0 ≤ s.a := hs_valid.2.1
          have hab : s.a ≤ s.b := hs_valid.2.2.1
          have hb1 : s.b ≤ 1 := hs_valid.2.2.2.1
          have ha1 : s.a ≤ 1 := le_trans hab hb1
          have hq_le_a1 : q ≤ (V reader).val (Set.Icc s.a 1) := by
            have hsub_Icc : Set.Icc s.a s.b ⊆ Set.Icc s.a 1 := Set.Icc_subset_Icc_right hb1
            exact le_trans hq_lt_w.le (hw_Icc ▸ (V reader).val_mono hsub_Icc)
          have hcut := RWTree.Spec.askCut (V := V) reader ha0 ha1 hq_pos.le hq_le_a1
          refine hcut.map fun x hx => ?_
          rcases hx with ⟨hax, _, hval_ax⟩
          have hxb : x ≤ s.b := by
            by_contra hnot
            have hbx : s.b < x := lt_of_not_ge hnot
            have hsub_ab : Set.Icc s.a s.b ⊆ Set.Icc s.a x :=
              Set.Icc_subset_Icc_right hbx.le
            have hw_le_q : w ≤ q := by
              rw [hw_Icc, ← hval_ax]
              exact (V reader).val_mono hsub_ab
            linarith
          have hv_left : (s.splitLeft x).Valid := CakeSeg.valid_splitLeft hs_valid hax hxb
          have hv_right : (s.splitRight x).Valid := CakeSeg.valid_splitRight hs_valid hax hxb
          have hval_left : (V reader).val (s.splitLeft x).set = q :=
            (CakeSeg.val_eq_Icc hv_left (V reader)).trans hval_ax
          have hval_right : w - q = (V reader).val (s.splitRight x).set := by
            rw [CakeSeg.val_eq_Icc hv_right (V reader)]
            dsimp [CakeSeg.splitRight]
            have hsplit := val_Icc_split (V reader) hax hxb
            linarith
          refine ⟨fun hq0' => False.elim (ne_of_gt hq_pos hq0'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp; omega
          · intro t ht
            rcases List.mem_singleton.mp ht with rfl
            exact hv_left
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact ⟨hv_right, hval_right⟩
            · exact hrest_valid p hmem
          · simp only [List.singleton_append, List.map_cons, List.pairwise_cons]
            refine ⟨?_, ?_, hpw_rest⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | hmem
              · exact s.split_disjoint x
              · exact Disjoint.mono_left Set.inter_subset_left (hdisj_s t hmem)
            · intro t ht
              exact Disjoint.mono_left Set.inter_subset_left (hdisj_s t ht)
          · ext y
            simp only [List.singleton_append, List.map_cons, mem_segListUnion, List.mem_cons]
            constructor
            · rintro ⟨u, (rfl | rfl | hu), hyu⟩
              · exact ⟨s, Or.inl rfl, hyu.1⟩
              · exact ⟨s, Or.inl rfl, hyu.1⟩
              · exact ⟨u, Or.inr hu, hyu⟩
            · rintro ⟨u, (hu | hu), hyu⟩
              · rw [hu] at hyu
                have hy_u : y ∈ (s.splitLeft x).set ∪ (s.splitRight x).set := by
                  rwa [s.split_union x]
                rcases hy_u with hyL | hyR
                · exact ⟨s.splitLeft x, Or.inl rfl, hyL⟩
                · exact ⟨s.splitRight x, Or.inr (Or.inl rfl), hyR⟩
              · exact ⟨u, Or.inr (Or.inr hu), hyu⟩
          · simp [hval_left]
          · simp only [List.map_cons, List.sum_cons]
            ring

/-- Fill a list of quotas sequentially from `wpool`, returning the list of segment-lists
assigned to each quota together with any remaining zero-value segments in `wpool`. -/
noncomputable def fillQuotaList {n : ℕ} (reader : Fin n) :
    List ℝ → List (CakeSeg × ℝ) → RWTree n (List (List CakeSeg) × List (CakeSeg × ℝ))
  | [], wpool => .pure ([], wpool)
  | q :: qs, wpool =>
      (fillOneQuota reader q wpool).bind fun step1 =>
        (fillQuotaList reader qs step1.2).map fun step2 =>
          (step1.1 :: step2.1, step2.2)

lemma fillQuotaList_spec {n : ℕ} (V : Fin n → CakeValuation) (reader : Fin n) :
    ∀ (qs : List ℝ) (wpool : List (CakeSeg × ℝ)),
      (∀ q ∈ qs, 0 ≤ q) →
      qs.sum ≤ (wpool.map Prod.snd).sum →
      (∀ p ∈ wpool, p.1.Valid ∧ p.2 = (V reader).val p.1.set) →
      (wpool.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) →
      RWTree.Spec V
        (fun res =>
          res.1.length = qs.length ∧
          (res.1.flatten.length + res.2.length ≤ wpool.length + qs.length) ∧
          (∀ L ∈ res.1, ∀ s ∈ L, s.Valid) ∧
          (∀ p ∈ res.2, p.1.Valid ∧ p.2 = (V reader).val p.1.set) ∧
          (res.1.flatten ++ res.2.map Prod.fst).Pairwise
            (fun s₁ s₂ => Disjoint s₁.set s₂.set) ∧
          segListUnion (res.1.flatten ++ res.2.map Prod.fst) =
            segListUnion (wpool.map Prod.fst) ∧
          res.1.map (fun L => (L.map (fun s => (V reader).val s.set)).sum) = qs ∧
          (∀ (idx : ℕ) (h1 : idx < res.1.length) (h2 : idx < qs.length),
            qs[idx]'h2 = 0 → res.1[idx]'h1 = []) ∧
          (res.2.map Prod.snd).sum = (wpool.map Prod.snd).sum - qs.sum)
        qs.length
        (fillQuotaList reader qs wpool)
  | [], wpool, _, _, hvalid, hpw =>
      .pure ⟨rfl, by simp, by simp, hvalid, by simpa using hpw,
        by simp, rfl, by intro idx h1; simp at h1, by simp⟩
  | q :: qs, wpool, hqs_nn, hqs_le, hvalid, hpw => by
      dsimp [fillQuotaList]
      have hq0 : 0 ≤ q := hqs_nn q List.mem_cons_self
      have hrest_nn : ∀ r ∈ qs, 0 ≤ r := fun r hr => hqs_nn r (List.mem_cons_of_mem q hr)
      have hrest_sum_nn : 0 ≤ qs.sum := List.sum_nonneg hrest_nn
      simp only [List.sum_cons] at hqs_le
      have hq_le : q ≤ (wpool.map Prod.snd).sum := by linarith
      have hstep1 := fillOneQuota_spec V reader wpool q hq0 hq_le hvalid hpw
      refine (hstep1.bind (q₂ := qs.length) fun step1 hs1 => ?_).mono_budget (by omega)
      rcases hs1 with ⟨hq_zero, hlen1, hv1_L, hv1_R, hpw1, hunion1, hval1, hrem1⟩
      have hqs_rem : qs.sum ≤ (step1.2.map Prod.snd).sum := by linarith
      have hpw1_R : (step1.2.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) :=
        (List.pairwise_append.mp hpw1).2.1
      have hstep2 := fillQuotaList_spec V reader qs step1.2 hrest_nn hqs_rem hv1_R hpw1_R
      refine hstep2.map fun step2 hs2 => ?_
      rcases hs2 with
        ⟨hlen2_eq, hlen2_bd, hv2_L, hv2_R, hpw2, hunion2, hmap2, hzero2, hrem2⟩
      refine ⟨by simp [hlen2_eq], ?_, ?_, hv2_R, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]
        omega
      · intro L hL s hs
        rcases List.mem_cons.mp hL with rfl | hmem
        · exact hv1_L s hs
        · exact hv2_L L hmem s hs
      · simp only [List.flatten_cons, List.append_assoc]
        rw [List.pairwise_append] at hpw1 ⊢
        refine ⟨hpw1.1, hpw2, ?_⟩
        intro s₁ hs₁ s₂ hs₂
        have hs₂_sub : s₂.set ⊆ segListUnion (step2.1.flatten ++ step2.2.map Prod.fst) :=
          fun _ hy => mem_segListUnion.mpr ⟨s₂, hs₂, hy⟩
        rw [hunion2] at hs₂_sub
        rw [Set.disjoint_left]
        intro y hy1 hy2
        have hy_rem := hs₂_sub hy2
        simp only [segListUnion, Set.mem_iUnion] at hy_rem
        rcases hy_rem with ⟨u, hu, hyu⟩
        exact Set.disjoint_left.mp (hpw1.2.2 s₁ hs₁ u hu) hy1 hyu
      · simp only [List.flatten_cons, List.append_assoc]
        rw [segListUnion_append, hunion2, ← segListUnion_append, hunion1]
      · simp [hval1, hmap2]
      · intro idx h1 h2 hz
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero] at hz ⊢
            exact (hq_zero hz).1
        | succ idx' =>
            simp only [List.getElem_cons_succ] at hz ⊢
            exact hzero2 idx' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hz
      · linarith

/-- Sequential `RWTree` recutting of a segment pool `pool : List CakeSeg` into `m` (`0 < m`)
segment-lists according to target `quota : Fin m → ℝ`, giving `[]` to zero-quota non-last labels
and assigning any remaining zero-value segments to the last label `⟨m - 1, _⟩`
(Section F.1, lines 2586–2588). -/
noncomputable def recutSegPool {n : ℕ} (reader : Fin n) (pool : List CakeSeg)
    {m : ℕ} (_hm : 0 < m) (quota : Fin m → ℝ) : RWTree n (Fin m → List CakeSeg) :=
  (evalCakeSegs reader pool).bind fun wpool =>
    (fillQuotaList reader (List.ofFn quota) wpool).map fun res =>
      fun l : Fin m =>
        let base := (res.1[l.1]?).getD []
        if l.1 = m - 1 then base ++ res.2.map Prod.fst else base

private lemma list_ofFn_sum {m : ℕ} (f : Fin m → ℝ) :
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

private lemma flatten_eq_biUnion_fin :
    ∀ (Ls : List (List CakeSeg)),
      segListUnion Ls.flatten = ⋃ idx : Fin Ls.length, segListUnion (Ls[idx.1]'idx.2)
  | [] => by simp [segListUnion]
  | L :: rest => by
      ext x
      simp only [List.flatten_cons, segListUnion, List.mem_append, Set.mem_iUnion]
      constructor
      · rintro ⟨s, (hsL | hsR), hxs⟩
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, s, hsL, hxs⟩
        · have hmemR : x ∈ segListUnion rest.flatten := by
            simp only [segListUnion, Set.mem_iUnion]
            exact ⟨s, hsR, hxs⟩
          rw [flatten_eq_biUnion_fin rest] at hmemR
          simp only [Set.mem_iUnion, segListUnion] at hmemR
          rcases hmemR with ⟨⟨j, hj⟩, t, ht, hxt⟩
          exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, t, ht, hxt⟩
      · rintro ⟨⟨idx, hidx⟩, s, hs, hxs⟩
        cases idx with
        | zero => exact ⟨s, Or.inl hs, hxs⟩
        | succ j =>
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hidx
            have hs' : s ∈ rest[j]'hj := by simpa using hs
            have hmemR : x ∈ ⋃ k : Fin rest.length, segListUnion (rest[k.1]'k.2) :=
              Set.mem_iUnion.mpr ⟨⟨j, hj⟩, mem_segListUnion.mpr ⟨s, hs', hxs⟩⟩
            rw [← flatten_eq_biUnion_fin rest] at hmemR
            simp only [segListUnion, Set.mem_iUnion] at hmemR
            rcases hmemR with ⟨t, ht, hxt⟩
            exact ⟨t, Or.inr ht, hxt⟩

private lemma pairwise_disjoint_getElem_of_flatten_pairwise :
    ∀ (Ls : List (List CakeSeg)),
      Ls.flatten.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) →
      ∀ (i j : ℕ) (hi : i < Ls.length) (hj : j < Ls.length),
        i ≠ j →
        ∀ s₁ ∈ Ls[i]'hi, ∀ s₂ ∈ Ls[j]'hj, Disjoint s₁.set s₂.set
  | [], _, i, _, hi, _, _, _, _, _, _ => by simp at hi
  | L :: rest, hpw, i, j, hi, hj, hij, s₁, hs₁, s₂, hs₂ => by
      rw [List.flatten_cons, List.pairwise_append] at hpw
      rcases hpw with ⟨_, hpw_rest, hcross⟩
      cases i with
      | zero =>
          cases j with
          | zero => exact False.elim (hij rfl)
          | succ j' =>
              have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
              have hs₂_flat : s₂ ∈ rest.flatten :=
                List.mem_flatten.mpr ⟨rest[j']'hj', List.getElem_mem hj', hs₂⟩
              exact hcross s₁ hs₁ s₂ hs₂_flat
      | succ i' =>
          have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
          cases j with
          | zero =>
              have hs₁_flat : s₁ ∈ rest.flatten :=
                List.mem_flatten.mpr ⟨rest[i']'hi', List.getElem_mem hi', hs₁⟩
              exact (hcross s₂ hs₂ s₁ hs₁_flat).symm
          | succ j' =>
              have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
              exact pairwise_disjoint_getElem_of_flatten_pairwise rest hpw_rest
                i' j' hi' hj' (fun h => hij (congrArg Nat.succ h)) s₁ hs₁ s₂ hs₂

private lemma sum_fin_lengths_le_flatten :
    ∀ (Ls : List (List CakeSeg)),
      (∑ idx : Fin Ls.length, (Ls[idx.1]'idx.2).length) = Ls.flatten.length
  | [] => by simp
  | L :: rest => by
      change (∑ idx : Fin (rest.length + 1), ((L :: rest)[idx.1]'idx.2).length) =
        (L :: rest).flatten.length
      rw [Fin.sum_univ_succ]
      simp [List.flatten_cons, sum_fin_lengths_le_flatten rest]

/-- Full `RWTree.Spec` for `recutSegPool`: uses `pool.length + m` queries, produces valid
pairwise-disjoint segment lists covering `pool` with at most `pool.length + m` total segments,
gives `[]` to every non-last zero-quota label, and realizes the exact target quotas in `V reader`. -/
theorem recutSegPool_spec {n : ℕ} (V : Fin n → CakeValuation) (reader : Fin n)
    (pool : List CakeSeg) (hvalid : ∀ s ∈ pool, s.Valid)
    (hpw : pool.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set))
    {m : ℕ} (hm : 0 < m) (quota : Fin m → ℝ)
    (hquota_nn : ∀ l : Fin m, 0 ≤ quota l)
    (hquota_sum : ∑ l : Fin m, quota l = (V reader).val (segListUnion pool)) :
    RWTree.Spec V
      (fun out =>
        (∀ l : Fin m, ∀ s ∈ out l, s.Valid) ∧
        (∀ l : Fin m, (out l).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set)) ∧
        Pairwise (fun l₁ l₂ : Fin m =>
          Disjoint (segListUnion (out l₁)) (segListUnion (out l₂))) ∧
        (⋃ l : Fin m, segListUnion (out l)) = segListUnion pool ∧
        (∑ l : Fin m, (out l).length) ≤ pool.length + m ∧
        (∀ l : Fin m, quota l = 0 → l.1 < m - 1 → out l = []) ∧
        (∀ l : Fin m, (V reader).val (segListUnion (out l)) = quota l))
      (pool.length + m)
      (recutSegPool reader pool hm quota) := by
  dsimp [recutSegPool]
  have heval := evalCakeSegs_spec V reader pool hvalid
  have hlen_qs : (List.ofFn quota).length = m := List.length_ofFn
  refine heval.bind (q₂ := m) fun wpool hwpool => ?_
  rcases hwpool with ⟨hfst_eq, hw_valid⟩
  have hw_snd_sum : (wpool.map Prod.snd).sum = (V reader).val (segListUnion pool) := by
    rw [val_segListUnion_eq_sum (V reader) pool hvalid hpw, ← hfst_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact (hw_valid p hp).2
  have hqs_nn : ∀ q ∈ List.ofFn quota, 0 ≤ q := by
    intro q hq
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
    exact hquota_nn l
  have hqs_le : (List.ofFn quota).sum ≤ (wpool.map Prod.snd).sum := by
    rw [list_ofFn_sum, hquota_sum, hw_snd_sum]
  have hpw_w : (wpool.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) := by
    rwa [hfst_eq]
  have hfill := fillQuotaList_spec V reader (List.ofFn quota) wpool
    hqs_nn hqs_le hw_valid hpw_w
  refine (hfill.mono_budget hlen_qs.le).map fun res hres => ?_
  rcases hres with
    ⟨hlen1_eq, hlen_tot, hv_L, hv_R, hpw_all, hunion_all, hvals_eq, hzeros, hrem_zero⟩
  rw [hlen_qs] at hlen1_eq
  have hwpool_len : wpool.length = pool.length := by
    have := congrArg List.length hfst_eq
    simpa using this
  rw [hwpool_len, hlen_qs] at hlen_tot
  rw [hfst_eq] at hunion_all
  rw [list_ofFn_sum, hquota_sum, hw_snd_sum, sub_self] at hrem_zero
  let outFn : Fin m → List CakeSeg := fun l =>
    let base := (res.1[l.1]?).getD []
    if l.1 = m - 1 then base ++ res.2.map Prod.fst else base
  change
    (∀ l : Fin m, ∀ s ∈ outFn l, s.Valid) ∧
    (∀ l : Fin m, (outFn l).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set)) ∧
    Pairwise (fun l₁ l₂ : Fin m =>
      Disjoint (segListUnion (outFn l₁)) (segListUnion (outFn l₂))) ∧
    (⋃ l : Fin m, segListUnion (outFn l)) = segListUnion pool ∧
    (∑ l : Fin m, (outFn l).length) ≤ pool.length + m ∧
    (∀ l : Fin m, quota l = 0 → l.1 < m - 1 → outFn l = []) ∧
    (∀ l : Fin m, (V reader).val (segListUnion (outFn l)) = quota l)
  have hgetD_eq : ∀ l : Fin m, (res.1[l.1]?).getD [] = res.1[l.1]'(by omega) := by
    intro l
    have hlt : l.1 < res.1.length := by omega
    simp [List.getElem?_eq_getElem hlt]
  have hpw_flat_pair := List.pairwise_append.mp hpw_all
  have hEach_pw : ∀ l : Fin m,
      (outFn l).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) := by
    intro l
    dsimp only [outFn]
    rw [hgetD_eq l]
    let L₀ : List CakeSeg := res.1[l.1]'(by omega)
    have hbase_mem : L₀ ∈ res.1 := List.getElem_mem _
    have hbase_pw : L₀.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) := by
      obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hbase_mem
      have hflat : res.1.flatten = pre.flatten ++ (L₀ ++ suf.flatten) := by
        rw [hsplit, List.flatten_append, List.flatten_cons]
      have h1 := hpw_flat_pair.1
      rw [hflat] at h1
      exact (List.pairwise_append.mp (List.pairwise_append.mp h1).2.1).1
    change (if l.1 = m - 1 then L₀ ++ res.2.map Prod.fst else L₀).Pairwise _
    split_ifs with hlast
    · refine List.pairwise_append.mpr ⟨hbase_pw, hpw_flat_pair.2.1, ?_⟩
      intro s₁ hs₁ s₂ hs₂
      have hs₁_flat : s₁ ∈ res.1.flatten :=
        List.mem_flatten.mpr ⟨_, hbase_mem, hs₁⟩
      exact hpw_flat_pair.2.2 s₁ hs₁_flat s₂ hs₂
    · exact hbase_pw
  have hEach_valid : ∀ l : Fin m, ∀ s ∈ outFn l, s.Valid := by
    intro l s hs
    dsimp only [outFn] at hs
    rw [hgetD_eq l] at hs
    split_ifs at hs with hlast
    · rcases List.mem_append.mp hs with hs1 | hs2
      · exact hv_L _ (List.getElem_mem _) s hs1
      · rcases List.mem_map.mp hs2 with ⟨p, hp, rfl⟩
        exact (hv_R p hp).1
    · exact hv_L _ (List.getElem_mem _) s hs
  refine ⟨hEach_valid, hEach_pw, ?_, ?_, ?_, ?_, ?_⟩
  · intro l₁ l₂ hne
    have hne_val : l₁.1 ≠ l₂.1 := fun h => hne (Fin.ext h)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [segListUnion, Set.mem_iUnion] at hx₁ hx₂
    rcases hx₁ with ⟨s₁, hs₁, hxs₁⟩
    rcases hx₂ with ⟨s₂, hs₂, hxs₂⟩
    dsimp only [outFn] at hs₁ hs₂
    rw [hgetD_eq l₁] at hs₁
    rw [hgetD_eq l₂] at hs₂
    have hdisj_seg : Disjoint s₁.set s₂.set := by
      split_ifs at hs₁ hs₂ with hl₁ hl₂
      · exact False.elim (hne_val (hl₁.trans hl₂.symm))
      · rcases List.mem_append.mp hs₁ with hs₁L | hs₁R
        · exact pairwise_disjoint_getElem_of_flatten_pairwise res.1 hpw_flat_pair.1
            l₁.1 l₂.1 (by omega) (by omega) hne_val s₁ hs₁L s₂ hs₂
        · have hs₂_flat : s₂ ∈ res.1.flatten :=
            List.mem_flatten.mpr ⟨_, List.getElem_mem _, hs₂⟩
          exact (hpw_flat_pair.2.2 s₂ hs₂_flat s₁ hs₁R).symm
      · rcases List.mem_append.mp hs₂ with hs₂L | hs₂R
        · exact pairwise_disjoint_getElem_of_flatten_pairwise res.1 hpw_flat_pair.1
            l₁.1 l₂.1 (by omega) (by omega) hne_val s₁ hs₁ s₂ hs₂L
        · have hs₁_flat : s₁ ∈ res.1.flatten :=
            List.mem_flatten.mpr ⟨_, List.getElem_mem _, hs₁⟩
          exact hpw_flat_pair.2.2 s₁ hs₁_flat s₂ hs₂R
      · exact pairwise_disjoint_getElem_of_flatten_pairwise res.1 hpw_flat_pair.1
          l₁.1 l₂.1 (by omega) (by omega) hne_val s₁ hs₁ s₂ hs₂
    exact Set.disjoint_left.mp hdisj_seg hxs₁ hxs₂
  · rw [← hunion_all, segListUnion_append, flatten_eq_biUnion_fin res.1]
    let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨l, hy⟩
      dsimp only [outFn] at hy
      rw [hgetD_eq l] at hy
      split_ifs at hy with hlast
      · rw [segListUnion_append] at hy
        rcases hy with hyL | hyR
        · exact Or.inl ⟨⟨l.1, by omega⟩, hyL⟩
        · exact Or.inr hyR
      · exact Or.inl ⟨⟨l.1, by omega⟩, hy⟩
    · rintro (⟨⟨idx, hidx⟩, hy⟩ | hyR)
      · refine ⟨⟨idx, by omega⟩, ?_⟩
        dsimp only [outFn]
        rw [hgetD_eq ⟨idx, by omega⟩]
        split_ifs
        · simp only [segListUnion, List.mem_append, Set.mem_iUnion] at hy ⊢
          rcases hy with ⟨s, hs, hys⟩
          exact ⟨s, Or.inl hs, hys⟩
        · exact hy
      · refine ⟨lastIdx, ?_⟩
        dsimp only [outFn, lastIdx]
        rw [hgetD_eq lastIdx]
        simp only [↓reduceIte, segListUnion, List.mem_append, Set.mem_iUnion] at hyR ⊢
        rcases hyR with ⟨s, hs, hys⟩
        exact ⟨s, Or.inr hs, hys⟩
  · have hsum_out :
        (∑ l : Fin m, (outFn l).length) =
          (∑ l : Fin m, (res.1[l.1]'(by omega)).length) + res.2.length := by
      let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      have hpt : ∀ l : Fin m,
          (outFn l).length =
            (res.1[l.1]'(by omega)).length + (if l = lastIdx then res.2.length else 0) := by
        intro l
        dsimp only [outFn, lastIdx]
        rw [hgetD_eq l]
        have hiff : (l.1 = m - 1) ↔ (l = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        by_cases hl : l.1 = m - 1
        · have hl' : l = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := hiff.mp hl
          simp [hl']
        · have hl' : l ≠ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := fun h => hl (hiff.mpr h)
          simp [hl, hl']
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    rw [hsum_out]
    have hreindex :
        (∑ l : Fin m, (res.1[l.1]'(by omega)).length) =
          ∑ idx : Fin res.1.length, (res.1[idx.1]'idx.2).length := by
      refine Finset.sum_equiv (finCongr hlen1_eq.symm) (fun _ => by simp) (fun _ _ => rfl)
    rw [hreindex, sum_fin_lengths_le_flatten]
    exact hlen_tot
  · intro l hql hlt_last
    have hne_last : l.1 ≠ m - 1 := ne_of_lt hlt_last
    dsimp only [outFn]
    rw [hgetD_eq l]
    simp only [hne_last, ↓reduceIte]
    refine hzeros l.1 (by omega) (by simp) ?_
    simpa using hql
  · intro l
    rw [val_segListUnion_eq_sum (V reader) (outFn l) (hEach_valid l) (hEach_pw l)]
    have hbase_val :
        ((res.1[l.1]'(by omega)).map (fun s => (V reader).val s.set)).sum = quota l := by
      have hget := congrArg (fun xs => xs[l.1]?) hvals_eq
      have hl1 : l.1 < (res.1.map (fun L => (L.map (fun s => (V reader).val s.set)).sum)).length := by
        simp [hlen1_eq]
      have hl2 : l.1 < (List.ofFn quota).length := by simp [hlen_qs]
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hget
      simp only [Option.some.injEq, List.getElem_map, List.getElem_ofFn] at hget
      exact hget
    have hrem_val_zero :
        ((res.2.map Prod.fst).map (fun s => (V reader).val s.set)).sum = 0 := by
      rw [List.map_map]
      have hcongr : res.2.map ((fun s => (V reader).val s.set) ∘ Prod.fst) =
          res.2.map Prod.snd := by
        refine List.map_congr_left fun p hp => ?_
        exact (hv_R p hp).2.symm
      rw [hcongr, hrem_zero]
    dsimp only [outFn]
    rw [hgetD_eq l]
    split_ifs
    · rw [List.map_append, List.sum_append, hbase_val, hrem_val_zero, add_zero]
    · exact hbase_val

/-- Set-level `RWTree` subroutine for pooling and recutting a finite pool `pool : List (Set ℝ)`
of pairwise disjoint `IsCakeInterval` pieces to target quotas `quota : Fin m → ℝ` (`0 < m`)
in common reader `V reader` (Section F.1, lines 2586–2588). -/
noncomputable def recutIntervalPool {n : ℕ} (reader : Fin n) (pool : List (Set ℝ))
    {m : ℕ} (hm : 0 < m) (quota : Fin m → ℝ) : RWTree n (Fin m → Set ℝ) :=
  (recutSegPool reader (pool.map CakeSeg.ofSet) hm quota).map fun out =>
    fun l => segListUnion (out l)

/-- **Private Working-Slot Pooling and Quota Recutting Theorem** (Section F.1, lines 2586–2588):
Given a finite pool `pool : List (Set ℝ)` of pairwise disjoint `IsCakeInterval` pieces and target
nonnegative quotas `quota : Fin m → ℝ` (`0 < m`) summing to `(V reader).val (⋃ I ∈ pool, I)`,
`recutIntervalPool` runs within `pool.length + m` (`= O(m + pool.length)`) Robertson–Webb queries
and outputs pairwise disjoint `IsCakeBundle` interval unions covering `⋃ I ∈ pool, I`, giving `∅`
to every non-last zero-quota label, assigning any zero-value remainder to the last label, and
achieving `(V reader).val (out l) = quota l` for every label `l`. -/
theorem recutIntervalPool_spec {n : ℕ} (V : Fin n → CakeValuation) (reader : Fin n)
    (pool : List (Set ℝ)) (hpool : ∀ I ∈ pool, IsCakeInterval I)
    (hpw : pool.Pairwise Disjoint)
    {m : ℕ} (hm : 0 < m) (quota : Fin m → ℝ)
    (hquota_nn : ∀ l : Fin m, 0 ≤ quota l)
    (hquota_sum : ∑ l : Fin m, quota l = (V reader).val (⋃ I ∈ pool, I)) :
    RWTree.Spec V
      (fun out =>
        (∀ l : Fin m, IsCakeBundle (out l)) ∧
        Pairwise (fun l₁ l₂ : Fin m => Disjoint (out l₁) (out l₂)) ∧
        (⋃ l : Fin m, out l) = (⋃ I ∈ pool, I) ∧
        (∀ l : Fin m, quota l = 0 → l.1 < m - 1 → out l = ∅) ∧
        (∀ l : Fin m, (V reader).val (out l) = quota l))
      (pool.length + m)
      (recutIntervalPool reader pool hm quota) := by
  dsimp [recutIntervalPool]
  let segs := pool.map CakeSeg.ofSet
  have hsegs_len : segs.length = pool.length := List.length_map _
  have hsegs_valid : ∀ s ∈ segs, s.Valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨I, hI, rfl⟩
    exact CakeSeg.valid_ofSet (hpool I hI)
  have hsegs_pw : segs.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) := by
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro I₁ I₂ hd
    simpa [CakeSeg.ofSet_set] using hd
  have hsegs_union : segListUnion segs = ⋃ I ∈ pool, I := by
    ext x
    simp [segs, segListUnion, CakeSeg.ofSet_set]
  have hsum' : ∑ l : Fin m, quota l = (V reader).val (segListUnion segs) := by
    rwa [hsegs_union]
  have hseg_spec := recutSegPool_spec V reader segs hsegs_valid hsegs_pw hm quota hquota_nn hsum'
  rw [hsegs_len] at hseg_spec
  refine hseg_spec.map fun out hout => ?_
  rcases hout with ⟨hv, _, hdisj, hunion, _, hzero, hval⟩
  refine ⟨fun l => isCakeBundle_segListUnion (hv l), hdisj, ?_, ?_, hval⟩
  · rwa [← hsegs_union]
  · intro l hql hlt
    dsimp only
    rw [hzero l hql hlt]
    simp [segListUnion]

end SectionF1

/-! ## Sections F.2 & G.1: Shifted Base Targets, Common-Cap Cancellation, and Disjoint Working Slots -/

section SectionF2AndG1

open BipOpenGraph

/-! ### Entrance Reference Mass, Shifted Base Targets, and Positivity -/

/-- Reference working-slot mass `F = (1000 k)^{-3}` (Section F.2, p. 50, line 2591). -/
noncomputable def workingSlotRefMass (k : ℕ) : ℝ :=
  (1000 * (k : ℝ)) ^ (-3 : ℤ)

lemma workingSlotRefMass_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < workingSlotRefMass k := by
  unfold workingSlotRefMass
  have hk_pos : (0 : ℝ) < 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact zpow_pos hk_pos (-3)

/-- Shifted base reference target `(1 - 2 F) / k - n_l F + p_l^0 - P^0 / k` at title `l`
(Section F.2, line 2600; Section G.1, lines 2962–2966). -/
noncomputable def shiftedBaseTarget {Title : Type*}
    (F k : ℝ) (n : Title → ℕ) (p₀ : Title → ℝ) (P₀ : ℝ) (l : Title) : ℝ :=
  (1 - 2 * F) / k - (n l : ℝ) * F + p₀ l - P₀ / k

/-- Reference value `F / k` of each title's payment-shell grant from `T_a` (line 2598). -/
noncomputable def shellRefTarget (F k : ℝ) : ℝ :=
  F / k

/-- Reference value `n_l * F` of title `l`'s `n_l` other parked slots (lines 2598–2601). -/
def parkedSlotsRefTarget {Title : Type*} (F : ℝ) (n : Title → ℕ) (l : Title) : ℝ :=
  (n l : ℝ) * F

/-- The base subsidy shifts `p_l^0 - P^0 / k` sum to zero across all `k` titles
(Section G.1, line 2966). -/
lemma sum_subsidy_shifts_eq_zero {Buyer Title : Type*} [Fintype Buyer] [Fintype Title]
    [Nonempty Buyer] (M : Buyer ≃ Title) (p₀ : Title → ℝ) :
    let k : ℝ := (Fintype.card Buyer : ℝ)
    let P₀ : ℝ := ∑ l : Title, p₀ l
    ∑ l : Title, (p₀ l - P₀ / k) = 0 := by
  intro k P₀
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos (α := Buyer))
  have hcard : (Fintype.card Title : ℝ) = k :=
    congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr M).symm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [mul_div_cancel₀ P₀ hk_pos.ne']
  ring

/-- **Shifted Base Target Positivity and Mass Conservation Theorem**
(Section F.2, lines 2598–2602; Section G.1, lines 2962–2967):
Let `M` be an optimal perfect matching of entrance table `A` on `G`, and `M₀` an entrance
perfect matching with per-row shortfall at most `τ₀ ≥ 0`. Using `p₀ := G.minSubsidy A M` and
`P₀ := ∑_l p₀ l`:
1. `p₀` is a nonnegative supporting subsidy for `M` with `P₀ ≤ k^2 * τ₀` and `P₀ ≤ k^3 * τ₀`.
2. Every shift `p₀ l - P₀ / k` lowers the base target by at most `k^2 * τ₀` (and at most `k * τ₀`).
3. Under `2 * F + k * L * F + k^2 * τ₀ < 1` (`0 ≤ F`, `∀ l, n l ≤ L`), every shifted base target
   is strictly positive (`0 < shiftedBaseTarget F k n p₀ P₀ l`).
4. Across all titles, the shifted base targets, shell grants `F / k`, and parked slots `n_l * F`
   sum to `1 - F` (leaving `F` for working slot `W_a`). -/
theorem shiftedBaseTargets_pos_and_sum_eq_one_sub_F
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A : Buyer → Title → ℝ) {M₀ M : Buyer ≃ Title}
    (hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : matchingScore A M = G.maxMatchingScore hM_ne A)
    {τ₀ F : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hshort₀ : ∀ i : Buyer, G.rowShortfall A M₀ i ≤ τ₀)
    (hF : 0 ≤ F) (n : Title → ℕ) (L : ℕ) (hnL : ∀ l : Title, n l ≤ L)
    (hfit : 2 * F + (Fintype.card Buyer : ℝ) * (L : ℝ) * F +
      (Fintype.card Buyer : ℝ) ^ 2 * τ₀ < 1) :
    let k : ℝ := (Fintype.card Buyer : ℝ)
    let p₀ : Title → ℝ := G.minSubsidy A M
    let P₀ : ℝ := ∑ l : Title, p₀ l
    G.IsSupportingSubsidy A M p₀ ∧
    P₀ ≤ k ^ 2 * τ₀ ∧
    P₀ ≤ k ^ 3 * τ₀ ∧
    (∀ l : Title, - (k ^ 2 * τ₀) ≤ p₀ l - P₀ / k) ∧
    (∀ l : Title, 0 < shiftedBaseTarget F k n p₀ P₀ l) ∧
    (∑ l : Title,
      (shiftedBaseTarget F k n p₀ P₀ l + shellRefTarget F k + parkedSlotsRefTarget F n l)) =
      1 - F := by
  intro k p₀ P₀
  have hk_nat : 1 ≤ Fintype.card Buyer := Nat.succ_le_of_lt (Fintype.card_pos (α := Buyer))
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos (α := Buyer))
  have hcard_title : (Fintype.card Title : ℝ) = k :=
    congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr M).symm
  have hsupp : G.IsSupportingSubsidy A M p₀ :=
    G.isSupportingSubsidy_minSubsidy hM_ne A hM hopt
  have hP_sq : P₀ ≤ k ^ 2 * τ₀ :=
    G.sum_minSubsidy_le_sq_mul hM_ne A hM₀ hM hopt hshort₀
  have hP_cube : P₀ ≤ k ^ 3 * τ₀ :=
    G.sum_minSubsidy_le_cube_mul hM_ne A hM₀ hM hopt hk_nat hτ₀ hshort₀
  refine ⟨hsupp, hP_sq, hP_cube, ?_, ?_, ?_⟩
  · intro l
    have hp_nn : 0 ≤ p₀ l := hsupp.1 l
    have hdiv : P₀ / k ≤ k ^ 2 * τ₀ := by
      have hmul : P₀ ≤ (k ^ 2 * τ₀) * k := by
        simpa [show (k ^ 2 * τ₀) * k = k ^ 3 * τ₀ by ring] using hP_cube
      exact (div_le_iff₀ hk_pos).mpr hmul
    linarith
  · intro l
    have hp_nn : 0 ≤ p₀ l := hsupp.1 l
    have hnl : (n l : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnL l
    have hnlF : (n l : ℝ) * F ≤ (L : ℝ) * F := mul_le_mul_of_nonneg_right hnl hF
    have hknlF : k * ((n l : ℝ) * F) ≤ k * (L : ℝ) * F := by
      have := mul_le_mul_of_nonneg_left hnlF hk_pos.le
      linarith
    have hmul_target :
        k * shiftedBaseTarget F k n p₀ P₀ l =
          1 - 2 * F - k * ((n l : ℝ) * F) + k * p₀ l - P₀ := by
      unfold shiftedBaseTarget
      field_simp [hk_pos.ne']
    have hkp_nn : 0 ≤ k * p₀ l := mul_nonneg hk_pos.le hp_nn
    have hmul_pos : 0 < k * shiftedBaseTarget F k n p₀ P₀ l := by linarith
    exact pos_of_mul_pos_right hmul_pos hk_pos.le
  · have hpt : ∀ l : Title,
        shiftedBaseTarget F k n p₀ P₀ l + shellRefTarget F k + parkedSlotsRefTarget F n l =
          (1 - F) / k + (p₀ l - P₀ / k) := by
      intro l
      unfold shiftedBaseTarget shellRefTarget parkedSlotsRefTarget
      field_simp [hk_pos.ne']
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hzero := sum_subsidy_shifts_eq_zero M p₀
    dsimp only at hzero
    rw [hzero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, hcard_title, nsmul_eq_mul]
    exact mul_div_cancel₀ (1 - F) hk_pos.ne'

/-! ### Raw Upper Caps, Common-Cap Cancellation, Physical Debits, and Adjusted Old Deficit -/

/-- Shell grant upper cap `F / k + δ_raw` after passing the entrance test (line 2604). -/
noncomputable def shellUpperCap (F k δ_raw : ℝ) : ℝ :=
  F / k + δ_raw

/-- Parked slot upper cap `F + δ_raw` after passing the entrance test (line 2604). -/
def slotUpperCap (F δ_raw : ℝ) : ℝ :=
  F + δ_raw

/-- Base grant upper cap `(1 - 2 F) / k - n_l F + p_l^0 - P^0 / k + (L + 1 - n_l) δ_raw`
(line 2605). -/
noncomputable def baseUpperCap {Title : Type*}
    (F k : ℝ) (L : ℕ) (n : Title → ℕ) (p₀ : Title → ℝ) (P₀ δ_raw : ℝ) (l : Title) : ℝ :=
  shiftedBaseTarget F k n p₀ P₀ l + ((L : ℝ) + 1 - (n l : ℝ)) * δ_raw

/-- Common title-independent cap `(1 - F) / k - P^0 / k + (L + 2) δ_raw` after absorbing `p_l^0`
into `A_{i, l} + p_l^0` (line 2607). -/
noncomputable def commonEntryCap (F k : ℝ) (L : ℕ) (P₀ δ_raw : ℝ) : ℝ :=
  (1 - F) / k - P₀ / k + ((L : ℝ) + 2) * δ_raw

/-- Adjusted old entrance score table `A_{i, l} + p_l^0` (lines 2607 and 2967). -/
def adjustedOldTable {Buyer Title : Type*}
    (A : Buyer → Title → ℝ) (p₀ : Title → ℝ) (i : Buyer) (l : Title) : ℝ :=
  A i l + p₀ l

/-- At every title `l`, the upper caps of the shell grant, the `n_l` parked slots, and the shifted
base sum to `commonEntryCap F k L P₀ δ_raw + p₀ l` (Section F.2, lines 2604–2607). -/
theorem entry_caps_sum_eq_commonEntryCap_add_subsidy {Title : Type*}
    (F : ℝ) {k : ℝ} (hk : k ≠ 0) (L : ℕ) (n : Title → ℕ)
    (p₀ : Title → ℝ) (P₀ δ_raw : ℝ) (l : Title) :
    shellUpperCap F k δ_raw + (n l : ℝ) * slotUpperCap F δ_raw +
      baseUpperCap F k L n p₀ P₀ δ_raw l =
        commonEntryCap F k L P₀ δ_raw + p₀ l := by
  unfold shellUpperCap slotUpperCap baseUpperCap shiftedBaseTarget commonEntryCap
  field_simp [hk]
  ring

/-- When `n l ≤ L + 1`, the real factor `(L : ℝ) + 1 - (n l : ℝ)` coincides with the cast of the
natural number `L + 1 - n l`. -/
lemma baseUpperCap_natSub_eq {Title : Type*}
    (F k : ℝ) (L : ℕ) (n : Title → ℕ) (p₀ : Title → ℝ) (P₀ δ_raw : ℝ)
    {l : Title} (hnl : n l ≤ L + 1) :
    baseUpperCap F k L n p₀ P₀ δ_raw l =
      shiftedBaseTarget F k n p₀ P₀ l + ((L + 1 - n l : ℕ) : ℝ) * δ_raw := by
  unfold baseUpperCap
  rw [Nat.cast_sub hnl, Nat.cast_add, Nat.cast_one]

/-- **Common-Cap Cancellation and Nonnegative Physical Debits Theorem**
(Section F.2, lines 2602–2610):
Suppose `0 ≤ δ_raw`, `∀ l, n l ≤ L`, and row `i`'s observed readings `shellVal`, `parkedVal`,
`baseVal`, and host withdrawal `hostWithdraw` pass the raw entrance tests at tolerance `δ_raw`
with `0 ≤ hostWithdraw l ≤ c_i`. Then:
1. Every individual physical debit (cap minus observed value) is nonnegative.
2. Their sum `totalPhysicalDebit l` is nonnegative and at most `(2 L + 4) δ_raw + c_i`.
3. Every observed score `A_{i, l} + shellVal l + parkedVal l + baseVal l - hostWithdraw l` equals
   `adjustedOldTable A p₀ i l + commonEntryCap F k L P₀ δ_raw - totalPhysicalDebit l`.
4. In every comparison between two titles `l₁, l₂`, `commonEntryCap` cancels identically. -/
theorem entry_debits_nonneg_and_common_cap_cancels {Buyer Title : Type*}
    (A : Buyer → Title → ℝ) (p₀ : Title → ℝ) (P₀ F : ℝ) {k : ℝ} (hk : k ≠ 0)
    (L : ℕ) (n : Title → ℕ) (hnL : ∀ l : Title, n l ≤ L)
    {δ_raw c_i : ℝ} (hδ : 0 ≤ δ_raw)
    (i : Buyer) (shellVal parkedVal baseVal hostWithdraw : Title → ℝ)
    (hshell : ∀ l : Title, |shellVal l - F / k| ≤ δ_raw)
    (hparked : ∀ l : Title, |parkedVal l - (n l : ℝ) * F| ≤ (n l : ℝ) * δ_raw)
    (hbase : ∀ l : Title, |baseVal l - shiftedBaseTarget F k n p₀ P₀ l| ≤ δ_raw)
    (hhost : ∀ l : Title, 0 ≤ hostWithdraw l ∧ hostWithdraw l ≤ c_i) :
    let shellDebit : Title → ℝ := fun l => shellUpperCap F k δ_raw - shellVal l
    let slotsDebit : Title → ℝ := fun l => (n l : ℝ) * slotUpperCap F δ_raw - parkedVal l
    let baseDebit : Title → ℝ := fun l => baseUpperCap F k L n p₀ P₀ δ_raw l - baseVal l
    let totalPhysicalDebit : Title → ℝ :=
      fun l => shellDebit l + slotsDebit l + baseDebit l + hostWithdraw l
    let observedEntryScore : Title → ℝ :=
      fun l => A i l + shellVal l + parkedVal l + baseVal l - hostWithdraw l
    (∀ l : Title, 0 ≤ shellDebit l ∧ 0 ≤ slotsDebit l ∧ 0 ≤ baseDebit l ∧
      0 ≤ totalPhysicalDebit l) ∧
    (∀ l : Title, totalPhysicalDebit l ≤ (2 * (L : ℝ) + 4) * δ_raw + c_i) ∧
    (∀ l : Title,
      observedEntryScore l =
        adjustedOldTable A p₀ i l + commonEntryCap F k L P₀ δ_raw - totalPhysicalDebit l) ∧
    (∀ l₁ l₂ : Title,
      observedEntryScore l₁ - observedEntryScore l₂ =
        (adjustedOldTable A p₀ i l₁ - totalPhysicalDebit l₁) -
          (adjustedOldTable A p₀ i l₂ - totalPhysicalDebit l₂)) := by
  intro shellDebit slotsDebit baseDebit totalPhysicalDebit observedEntryScore
  have hindiv : ∀ l : Title,
      (0 ≤ shellDebit l ∧ shellDebit l ≤ 2 * δ_raw) ∧
      (0 ≤ slotsDebit l ∧ slotsDebit l ≤ 2 * (n l : ℝ) * δ_raw) ∧
      (0 ≤ baseDebit l ∧ baseDebit l ≤ ((L : ℝ) + 2 - (n l : ℝ)) * δ_raw) := by
    intro l
    have hnl : (n l : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnL l
    have hs := abs_le.mp (hshell l)
    have hp := abs_le.mp (hparked l)
    have hb := abs_le.mp (hbase l)
    have hextra_nn : 0 ≤ ((L : ℝ) - (n l : ℝ)) * δ_raw :=
      mul_nonneg (sub_nonneg.mpr hnl) hδ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [shellDebit, shellUpperCap]; linarith
    · dsimp [shellDebit, shellUpperCap]; linarith
    · dsimp [slotsDebit, slotUpperCap]; linarith
    · dsimp [slotsDebit, slotUpperCap]; linarith
    · dsimp [baseDebit, baseUpperCap]; linarith
    · dsimp [baseDebit, baseUpperCap]; linarith
  have hscore_eq : ∀ l : Title,
      observedEntryScore l =
        adjustedOldTable A p₀ i l + commonEntryCap F k L P₀ δ_raw - totalPhysicalDebit l := by
    intro l
    have hcap := entry_caps_sum_eq_commonEntryCap_add_subsidy F hk L n p₀ P₀ δ_raw l
    dsimp [observedEntryScore, adjustedOldTable, totalPhysicalDebit,
      shellDebit, slotsDebit, baseDebit]
    linarith
  refine ⟨?_, ?_, hscore_eq, ?_⟩
  · intro l
    obtain ⟨⟨hs0, _⟩, ⟨hp0, _⟩, ⟨hb0, _⟩⟩ := hindiv l
    have hh0 := (hhost l).1
    exact ⟨hs0, hp0, hb0, by dsimp [totalPhysicalDebit]; linarith⟩
  · intro l
    obtain ⟨⟨_, hs1⟩, ⟨_, hp1⟩, ⟨_, hb1⟩⟩ := hindiv l
    have hnl : (n l : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnL l
    have hnl_δ : (n l : ℝ) * δ_raw ≤ (L : ℝ) * δ_raw :=
      mul_le_mul_of_nonneg_right hnl hδ
    have hh1 := (hhost l).2
    dsimp [totalPhysicalDebit]
    linarith
  · intro l₁ l₂
    rw [hscore_eq l₁, hscore_eq l₂]
    ring

/-- **Zero Adjusted Old Deficit Theorem** (Section F.2, line 2610; Section G.1, line 2967):
For any supporting subsidy `p₀` of `M` on `(G, A)` (in particular `p₀ = G.minSubsidy A M` for an
optimal matching `M ∈ G.perfectMatchings`), `M i` attains `G.rowMax (adjustedOldTable A p₀) i` in
every row `i`, and `M` has zero adjusted old shortfall (`G.rowShortfall (adjustedOldTable A p₀) M i = 0`). -/
theorem adjustedOldTable_zero_rowShortfall
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {p₀ : Title → ℝ} (hsupp : G.IsSupportingSubsidy A M p₀) :
    (∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
      adjustedOldTable A p₀ i l ≤ adjustedOldTable A p₀ i (M i)) ∧
    (∀ i : Buyer, G.rowMax (adjustedOldTable A p₀) i = adjustedOldTable A p₀ i (M i)) ∧
    (∀ i : Buyer, G.rowShortfall (adjustedOldTable A p₀) M i = 0) := by
  have hM_pm := G.mem_perfectMatchings.mp hM
  have hfav : ∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
      adjustedOldTable A p₀ i l ≤ adjustedOldTable A p₀ i (M i) :=
    fun i l hil => hsupp.2 i l hil
  have hmax : ∀ i : Buyer, G.rowMax (adjustedOldTable A p₀) i = adjustedOldTable A p₀ i (M i) := by
    intro i
    have hi_edge : (i, M i) ∈ G.edges := hM_pm i
    have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi_edge⟩
    apply le_antisymm
    · simp only [BipOpenGraph.rowMax, hne, ↓reduceDIte]
      refine Finset.sup'_le hne _ fun l hl => hfav i l (G.mem_neighbors.mp hl)
    · exact G.le_rowMax (adjustedOldTable A p₀) hi_edge
  refine ⟨hfav, hmax, fun i => ?_⟩
  rw [G.rowShortfall_eq_rowMax_sub (adjustedOldTable A p₀) hM i, hmax i, sub_self]

/-! ### Private-Fit Clipping at `4 v_i(W_a)`, Conservative Rival Clipping, and Entrance Shortfall -/

/-- Specification of an Appendix D compressed upper-bound score table `A_hat` on `A_adj` for
matching `M` with per-row one-sided compression error `b_i ≥ 0`
(Lemma D.1 / Section F.2, lines 2609–2610). -/
structure IsCompressedEntryFit {Buyer Title : Type*} [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) (A_adj A_hat : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (b : Buyer → ℝ) : Prop where
  b_nonneg : ∀ i : Buyer, 0 ≤ b i
  entry_bounds : ∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
    A_adj i l ≤ A_hat i l ∧ A_hat i l ≤ A_adj i l + b i
  rowMax_eq : ∀ i : Buyer, G.rowMax A_hat i = G.rowMax A_adj i
  matching_eq : ∀ i : Buyer, A_hat i (M i) = A_adj i (M i)

/-- Any compressed fit `A_hat` of `adjustedOldTable A p₀` preserves zero adjusted old deficit
at `M` (`G.rowShortfall A_hat M i = 0`) and has nonnegative deficits `0 ≤ rowMax_i - A_hat_{i, l}`
bounded above by the true deficits `rowMax_i - (A_{i, l} + p_l^0)`. -/
theorem IsCompressedEntryFit.zero_rowShortfall_and_deficit_bounds
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A A_hat : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    {p₀ : Title → ℝ} (hsupp : G.IsSupportingSubsidy A M p₀)
    {b : Buyer → ℝ} (hfit : IsCompressedEntryFit G (adjustedOldTable A p₀) A_hat M b) :
    (∀ i : Buyer, G.rowShortfall A_hat M i = 0) ∧
    (∀ i : Buyer, ∀ l : Title, (i, l) ∈ G.edges →
      0 ≤ A_hat i (M i) - A_hat i l ∧
      A_hat i (M i) - A_hat i l ≤
        adjustedOldTable A p₀ i (M i) - adjustedOldTable A p₀ i l ∧
      adjustedOldTable A p₀ i (M i) - adjustedOldTable A p₀ i l ≤
        (A_hat i (M i) - A_hat i l) + b i) := by
  obtain ⟨_, hmax_adj, _⟩ := adjustedOldTable_zero_rowShortfall hM hsupp
  refine ⟨fun i => ?_, fun i l hil => ?_⟩
  · rw [G.rowShortfall_eq_rowMax_sub A_hat hM i, hfit.rowMax_eq i,
      hmax_adj i, hfit.matching_eq i, sub_self]
  · have hM_hat : A_hat i (M i) = G.rowMax A_hat i := by
      rw [hfit.rowMax_eq i, hmax_adj i, hfit.matching_eq i]
    have hle_max : A_hat i l ≤ G.rowMax A_hat i := G.le_rowMax A_hat hil
    obtain ⟨hlow, hhigh⟩ := hfit.entry_bounds i l hil
    have hMi_eq := hfit.matching_eq i
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Old-score deficit clipped at `4 * w_i` (`w_i = v_i(W_a)`), matching Appendix D.1 and
Section F.2 (line 2609). -/
def clipAtFourWorkingSlots (w_i d : ℝ) : ℝ :=
  min (4 * w_i) (max 0 d)

@[simp]
lemma clipAtFourWorkingSlots_zero {w_i : ℝ} (hw : 0 ≤ w_i) :
    clipAtFourWorkingSlots w_i 0 = 0 := by
  unfold clipAtFourWorkingSlots
  rw [max_self, min_eq_right (by linarith)]

lemma clipAtFourWorkingSlots_bounds {w_i d : ℝ} (hw : 0 ≤ w_i) (hd : 0 ≤ d) :
    0 ≤ clipAtFourWorkingSlots w_i d ∧ clipAtFourWorkingSlots w_i d ≤ d ∧
      clipAtFourWorkingSlots w_i d ≤ 4 * w_i := by
  unfold clipAtFourWorkingSlots
  rw [max_eq_right hd]
  exact ⟨le_min (by linarith) hd, min_le_right _ _, min_le_left _ _⟩

/-- **Conservative Rival-Clipping Inequality** (Section F.2, line 2610; Section F.5, line 2779):
Matched deficits equal `0` and are unclipped (`clipAtFourWorkingSlots w_i 0 = 0`). Clipping any
nonnegative rival deficit `d_rival` at `4 * w_i` raises the rival's modeled score
`- clipAtFourWorkingSlots w_i d_rival ≥ - d_rival` and lowers the asserted matched-minus-rival gap,
so any comparison passing with rival clipping holds a fortiori without clipping. -/
theorem conservative_rival_clipping {w_i d_rival deb_match deb_rival grant_match grant_rival : ℝ}
    (hw : 0 ≤ w_i) (hd : 0 ≤ d_rival) :
    let score_match_clipped := - clipAtFourWorkingSlots w_i 0 - deb_match + grant_match
    let score_rival_clipped := - clipAtFourWorkingSlots w_i d_rival - deb_rival + grant_rival
    let score_match_true := - deb_match + grant_match
    let score_rival_true := - d_rival - deb_rival + grant_rival
    score_match_clipped = score_match_true ∧
    score_rival_true ≤ score_rival_clipped ∧
    (score_match_clipped - score_rival_clipped) ≤ (score_match_true - score_rival_true) := by
  intro score_match_clipped score_rival_clipped score_match_true score_rival_true
  have h0 : clipAtFourWorkingSlots w_i 0 = 0 := clipAtFourWorkingSlots_zero hw
  have hle : clipAtFourWorkingSlots w_i d_rival ≤ d_rival :=
    (clipAtFourWorkingSlots_bounds hw hd).2.1
  dsimp only [score_match_clipped, score_rival_clipped, score_match_true, score_rival_true]
  rw [h0]
  refine ⟨by ring, by linarith, by linarith⟩

/-- **Clipped Entry Trails Even With Entire Working Slot** (Section F.2, line 2610):
If a rival `l` is actually clipped (`4 * w_i ≤ d_rival`, `0 < w_i`), then even giving the entire
working slot `w_i` of new grants to `l` (`grant_rival ≤ w_i`, `0 ≤ grant_match`, `0 ≤ deb_rival`)
while `deb_match ≤ 2 * w_i` leaves `l`'s unclipped score strictly behind `M i` by at least `w_i`. -/
theorem clipped_entry_trails_with_entire_working_slot
    {w_i d_rival deb_match deb_rival grant_match grant_rival : ℝ}
    (hw : 0 < w_i) (hclip : 4 * w_i ≤ d_rival)
    (hdeb_m : deb_match ≤ 2 * w_i) (hdeb_r : 0 ≤ deb_rival)
    (hgm : 0 ≤ grant_match) (hgr : grant_rival ≤ w_i) :
    w_i ≤ (- deb_match + grant_match) - (- d_rival - deb_rival + grant_rival) ∧
    (- d_rival - deb_rival + grant_rival) < (- deb_match + grant_match) := by
  constructor <;> linarith

/-- **Working-Slot Normalized Entrance Shortfall Bound** (Section F.2, line 2610):
Suppose on open graph `G`, `M ∈ G.perfectMatchings` has zero adjusted old deficit on `A_hat`
(`∀ i l, (i, l) ∈ G.edges → A_hat i l ≤ A_hat i (M i)`), buyer `i`'s working slot `W_a` has
`F / 2 ≤ w_i` (`0 < F`), physical debits satisfy `0 ≤ totalDebit l ≤ (2 L + 4) δ_raw + c_i`,
and the working-slot mark conversion of `- clipAtFourWorkingSlots w_i (A_hat i (M i) - A_hat i l) - totalDebit l`
into `W_a`-units has per-entry conversion error at most `ε_conv` (`0 ≤ ε_conv`).
Then `M`'s row shortfall on the resulting modeled working-slot entry table `entryW` is at most
`2 * ((2 L + 4) δ_raw + c_i) / F + 2 * ε_conv`. -/
theorem workingSlot_entrance_shortfall_le
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {A_hat entryW : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} (hM : M ∈ G.perfectMatchings)
    (i : Buyer)
    (hfav : ∀ l : Title, (i, l) ∈ G.edges → A_hat i l ≤ A_hat i (M i))
    {F w_i δ_raw c_i ε_conv : ℝ} (L : ℕ)
    (hF : 0 < F) (hw : F / 2 ≤ w_i) (hδ : 0 ≤ δ_raw) (hc : 0 ≤ c_i)
    (totalDebit : Title → ℝ)
    (hdeb_nn : ∀ l : Title, 0 ≤ totalDebit l)
    (hdeb_ub : ∀ l : Title, totalDebit l ≤ (2 * (L : ℝ) + 4) * δ_raw + c_i)
    (hconv : ∀ l : Title, (i, l) ∈ G.edges →
      |entryW i l -
        (- clipAtFourWorkingSlots w_i (A_hat i (M i) - A_hat i l) - totalDebit l) / w_i| ≤
        ε_conv) :
    G.rowShortfall entryW M i ≤
      2 * ((2 * (L : ℝ) + 4) * δ_raw + c_i) / F + 2 * ε_conv := by
  have hw_pos : 0 < w_i := lt_of_lt_of_le (half_pos hF) hw
  have hM_pm := G.mem_perfectMatchings.mp hM
  have hi_edge : (i, M i) ∈ G.edges := hM_pm i
  have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi_edge⟩
  simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have hl_edge : (i, l) ∈ G.edges := G.mem_neighbors.mp hl
  have hd_nn : 0 ≤ A_hat i (M i) - A_hat i l := sub_nonneg.mpr (hfav l hl_edge)
  have hclip_nn : 0 ≤ clipAtFourWorkingSlots w_i (A_hat i (M i) - A_hat i l) :=
    (clipAtFourWorkingSlots_bounds hw_pos.le hd_nn).1
  have hclip_M : clipAtFourWorkingSlots w_i (A_hat i (M i) - A_hat i (M i)) = 0 := by
    rw [sub_self, clipAtFourWorkingSlots_zero hw_pos.le]
  have hconv_l := (abs_le.mp (hconv l hl_edge)).2
  have hconv_M := (abs_le.mp (hconv (M i) hi_edge)).1
  rw [hclip_M] at hconv_M
  have hnum_r_nonpos :
      (- clipAtFourWorkingSlots w_i (A_hat i (M i) - A_hat i l) - totalDebit l) / w_i ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hdeb_nn l]) hw_pos.le
  have hdeb_M_div :
      totalDebit (M i) / w_i ≤ 2 * ((2 * (L : ℝ) + 4) * δ_raw + c_i) / F := by
    have hnum_nn : 0 ≤ (2 * (L : ℝ) + 4) * δ_raw + c_i := by positivity
    have h1 : totalDebit (M i) / w_i ≤ ((2 * (L : ℝ) + 4) * δ_raw + c_i) / w_i :=
      div_le_div_of_nonneg_right (hdeb_ub (M i)) hw_pos.le
    have h2 : ((2 * (L : ℝ) + 4) * δ_raw + c_i) / w_i ≤
        ((2 * (L : ℝ) + 4) * δ_raw + c_i) / (F / 2) :=
      div_le_div_of_nonneg_left hnum_nn (half_pos hF) hw
    have h3 : ((2 * (L : ℝ) + 4) * δ_raw + c_i) / (F / 2) =
        2 * ((2 * (L : ℝ) + 4) * δ_raw + c_i) / F := by
      field_simp [hF.ne']
    exact h1.trans (h2.trans h3.le)
  have hneg_M : (-0 - totalDebit (M i)) / w_i = - (totalDebit (M i) / w_i) := by ring
  rw [hneg_M] at hconv_M
  linarith

/-! ### Two-Layout Slot Partition and Cross-Layout Intactness -/

/-- The two independent trial layouts `a ∈ {1, 2}` opened at a saved entrance
(Section F.2, lines 2595–2597). -/
inductive TrialLayout
  | first
  | second
  deriving DecidableEq

/-- The complementary layout `3 - a`. -/
def TrialLayout.other : TrialLayout → TrialLayout
  | .first => .second
  | .second => .first

@[simp]
lemma TrialLayout.other_other (a : TrialLayout) : a.other.other = a := by
  cases a <;> rfl

lemma TrialLayout.other_ne (a : TrialLayout) : a.other ≠ a := by
  cases a <;> decide

/-- Distinct public slot roles reserved before cutting the large base grants:
working slots `W₁, W₂`, payment shells `T₁, T₂`, comparison spares `spare₁, spare₂`,
common anchor host, and calibration host `Z` (Section F.2, lines 2595–2597). -/
inductive ReservedSlotRole
  | working (a : TrialLayout)
  | shell (a : TrialLayout)
  | spare (a : TrialLayout)
  | anchorHost
  | calibrationHost
  deriving DecidableEq

/-- Pairwise-disjoint reservation of the eight special public slots inside an entrance bank
(Section F.2, lines 2595–2597). -/
structure TwoLayoutSlotPartition where
  entranceBank : Set ℝ
  slot : ReservedSlotRole → Set ℝ
  bank_subset_cake : entranceBank ⊆ Cake
  slot_subset_bank : ∀ r : ReservedSlotRole, slot r ⊆ entranceBank
  slot_isBundle : ∀ r : ReservedSlotRole, IsCakeBundle (slot r)
  pairwise_disjoint : Pairwise (fun r₁ r₂ : ReservedSlotRole => Disjoint (slot r₁) (slot r₂))

namespace TwoLayoutSlotPartition

/-- Working slot `W_a` of layout `a`. -/
def workingSlot (P : TwoLayoutSlotPartition) (a : TrialLayout) : Set ℝ :=
  P.slot (.working a)

/-- Payment shell `T_a` of layout `a`. -/
def shellSlot (P : TwoLayoutSlotPartition) (a : TrialLayout) : Set ℝ :=
  P.slot (.shell a)

/-- Comparison spare of layout `a`. -/
def spareSlot (P : TwoLayoutSlotPartition) (a : TrialLayout) : Set ℝ :=
  P.slot (.spare a)

/-- Common anchor host slot. -/
def anchorHostSlot (P : TwoLayoutSlotPartition) : Set ℝ :=
  P.slot .anchorHost

/-- Common calibration host slot. -/
def calibrationHostSlot (P : TwoLayoutSlotPartition) : Set ℝ :=
  P.slot .calibrationHost

lemma role_disjoint_of_ne (P : TwoLayoutSlotPartition) {r₁ r₂ : ReservedSlotRole}
    (hne : r₁ ≠ r₂) :
    Disjoint (P.slot r₁) (P.slot r₂) :=
  P.pairwise_disjoint hne

/-- **Cross-Layout Slot Intactness Theorem** (Section F.2, lines 2595–2597):
Every child grant, continuation, and quota recut in layout `a` takes cake only from `W_a`.
Consequently, for *any* family of sub-allocations `subAlloc : ι → Set ℝ` inside `W_a`,
the unspent entrance remainder `rem = entranceBank \ (⋃ idx, subAlloc idx)` leaves every other
reserved role — in particular `W_{3-a}`, `T_{3-a}`, `spare_{3-a}`, the anchor host, and the
calibration host (as well as `T_a` and `spare_a` prior to boundary shifts) — completely intact
as whole slots with unchanged valuations. -/
theorem intact_under_workingSlot_suballocations (P : TwoLayoutSlotPartition)
    (a : TrialLayout) {ι : Type*} (subAlloc : ι → Set ℝ)
    (hsub : ∀ idx : ι, subAlloc idx ⊆ P.workingSlot a) :
    let spent : Set ℝ := ⋃ idx : ι, subAlloc idx
    let rem : Set ℝ := P.entranceBank \ spent
    (∀ r : ReservedSlotRole, r ≠ .working a →
      Disjoint spent (P.slot r) ∧
      P.slot r ⊆ rem ∧
      rem ∩ P.slot r = P.slot r ∧
      ∀ v : CakeValuation, v.val (rem ∩ P.slot r) = v.val (P.slot r)) ∧
    rem ∩ P.workingSlot a.other = P.workingSlot a.other ∧
    rem ∩ P.shellSlot a.other = P.shellSlot a.other ∧
    rem ∩ P.spareSlot a.other = P.spareSlot a.other ∧
    rem ∩ P.anchorHostSlot = P.anchorHostSlot ∧
    rem ∩ P.calibrationHostSlot = P.calibrationHostSlot := by
  intro spent rem
  have hspent_sub : spent ⊆ P.slot (.working a) :=
    Set.iUnion_subset hsub
  have hrole : ∀ r : ReservedSlotRole, r ≠ .working a →
      Disjoint spent (P.slot r) ∧
      P.slot r ⊆ rem ∧
      rem ∩ P.slot r = P.slot r ∧
      ∀ v : CakeValuation, v.val (rem ∩ P.slot r) = v.val (P.slot r) := by
    intro r hr
    have hdisj_slot : Disjoint (P.slot (.working a)) (P.slot r) :=
      P.role_disjoint_of_ne hr.symm
    have hdisj : Disjoint spent (P.slot r) :=
      Disjoint.mono_left hspent_sub hdisj_slot
    have hsub_rem : P.slot r ⊆ rem := by
      intro x hx
      exact ⟨P.slot_subset_bank r hx, fun hxs => Set.disjoint_left.mp hdisj hxs hx⟩
    have hinter : rem ∩ P.slot r = P.slot r :=
      Set.inter_eq_self_of_subset_right hsub_rem
    exact ⟨hdisj, hsub_rem, hinter, fun v => by rw [hinter]⟩
  have hne_W : ReservedSlotRole.working a.other ≠ .working a :=
    fun h => a.other_ne (ReservedSlotRole.working.inj h)
  refine ⟨hrole,
    (hrole (.working a.other) hne_W).2.2.1,
    (hrole (.shell a.other) (by intro h; cases h)).2.2.1,
    (hrole (.spare a.other) (by intro h; cases h)).2.2.1,
    (hrole .anchorHost (by intro h; cases h)).2.2.1,
    (hrole .calibrationHost (by intro h; cases h)).2.2.1⟩

end TwoLayoutSlotPartition

end SectionF2AndG1

/-! ## Sections F.4 & F.5: Threshold Choice, Neutral Packets, Audit Funding, and Bank Guarantees -/

section SectionF4AndF5

open BipOpenGraph

/-! ### Section F.4: Fine Threshold Avoidance and Neutral Front Packets -/

/-- Fine threshold separation radius `α = q / (30 * (k + 1))`
(Section F.4, p. 52, line 2678). -/
noncomputable def fineThresholdAlpha (q : ℝ) (k : ℕ) : ℝ :=
  q / (30 * ((k : ℝ) + 1))

/-- Packet-cutting test tolerance `κ = α / 10` on the original cutoff reserve `C_0`
(Section F.4, p. 53, line 2685). -/
noncomputable def neutralPacketKappa (q : ℝ) (k : ℕ) : ℝ :=
  fineThresholdAlpha q k / 10

lemma fineThresholdAlpha_pos {q : ℝ} (hq : 0 < q) (k : ℕ) :
    0 < fineThresholdAlpha q k := by
  unfold fineThresholdAlpha
  positivity

lemma neutralPacketKappa_pos {q : ℝ} (hq : 0 < q) (k : ℕ) :
    0 < neutralPacketKappa q k := by
  unfold neutralPacketKappa
  exact div_pos (fineThresholdAlpha_pos hq k) (by norm_num)

lemma neutralPacketKappa_le_alpha {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    neutralPacketKappa q k ≤ fineThresholdAlpha q k := by
  unfold neutralPacketKappa fineThresholdAlpha
  have hnn : 0 ≤ q / (30 * ((k : ℝ) + 1)) := by positivity
  linarith

/-- **Fine Threshold Choice Theorem** (Section F.4, lines 2672–2680):
For `k = Fintype.card Buyer`, `0 < q`, `α = q / (30 * (k + 1))`, and any `k` buyer scores
`z : Buyer → ℝ`, there exists a threshold `y ∈ [q / 8, q / 4]` at distance at least `α` from
every `z i`. Moreover, if the reference buyer `i_ref` has score `0` and some witnessing buyer
`i_wit` has score `≥ q`, then both threshold bits occur (`z i_ref < y` and `y < z i_wit`). -/
theorem exists_fine_threshold_avoiding_scores {Buyer : Type*} [Fintype Buyer]
    {q : ℝ} (hq : 0 < q) (z : Buyer → ℝ) :
    let k := Fintype.card Buyer
    let α := fineThresholdAlpha q k
    ∃ y ∈ Set.Icc (q / 8) (q / 4),
      (∀ i : Buyer, α ≤ |z i - y|) ∧
      (∀ i_ref : Buyer, z i_ref = 0 → ¬ (y < z i_ref) ∧ z i_ref < y) ∧
      (∀ i_wit : Buyer, q ≤ z i_wit → y < z i_wit) := by
  classical
  intro k α
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let step : ℝ := q / (8 * ((k : ℝ) + 1))
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have h2α_lt_step : 2 * α < step := by
    dsimp [α, fineThresholdAlpha, step]
    have h1 : 2 * (q / (30 * ((k : ℝ) + 1))) = q / (15 * ((k : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']
      ring
    rw [h1]
    refine div_lt_div_of_pos_left hq (by positivity) ?_
    linarith
  let grid : Fin (k + 1) → ℝ := fun m => q / 8 + (m.1 : ℝ) * step
  have hgrid_mem : ∀ m : Fin (k + 1), grid m ∈ Set.Icc (q / 8) (q / 4) := by
    intro m
    have hm0 : 0 ≤ (m.1 : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
    have hm_le : (m.1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : m.1 ≤ k + 1 := le_of_lt m.2
      exact_mod_cast this
    have hmul_le : (m.1 : ℝ) * step ≤ q / 8 := by
      calc
        (m.1 : ℝ) * step ≤ ((k : ℝ) + 1) * step :=
          mul_le_mul_of_nonneg_right hm_le hstep_pos.le
        _ = q / 8 := by
          dsimp [step]
          field_simp [hk1_pos.ne']
    dsimp [grid]
    exact ⟨by linarith, by linarith⟩
  have hgrid_sep : ∀ m₁ m₂ : Fin (k + 1), m₁ ≠ m₂ → step ≤ |grid m₁ - grid m₂| := by
    intro m₁ m₂ hne
    have hne_val : m₁.1 ≠ m₂.1 := fun h => hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(m₁.1 : ℝ) - (m₂.1 : ℝ)| := by
      rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
      · have h1 : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact False.elim (hne_val heq)
      · have h1 : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hrew : grid m₁ - grid m₂ = ((m₁.1 : ℝ) - (m₂.1 : ℝ)) * step := by
      dsimp [grid]; ring
    rw [hrew, abs_mul, abs_of_pos hstep_pos]
    nlinarith
  let badFor : Buyer → Finset (Fin (k + 1)) :=
    fun i => Finset.univ.filter (fun m => |z i - grid m| < α)
  have hbad_card_le_one : ∀ i : Buyer, (badFor i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one_iff]
    intro m₁ m₂ hm₁ hm₂
    by_contra hne
    simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    have hsep := hgrid_sep m₁ m₂ hne
    have htri : |grid m₁ - grid m₂| ≤ |z i - grid m₁| + |z i - grid m₂| := by
      have : grid m₁ - grid m₂ = (z i - grid m₂) - (z i - grid m₁) := by ring
      rw [this]
      exact le_trans (abs_sub _ _) (by linarith)
    linarith
  let badAll : Finset (Fin (k + 1)) := (Finset.univ : Finset Buyer).biUnion badFor
  have hbadAll_card : badAll.card ≤ k := by
    calc
      badAll.card ≤ ∑ i : Buyer, (badFor i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Buyer, 1 := Finset.sum_le_sum fun i _ => hbad_card_le_one i
      _ = k := by simp [k]
  have hgood_ne : ((Finset.univ : Finset (Fin (k + 1))) \ badAll).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hcard_univ := Finset.card_le_card hemp
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_univ
    omega
  obtain ⟨m₀, hm₀⟩ := hgood_ne
  rw [Finset.mem_sdiff] at hm₀
  refine ⟨grid m₀, hgrid_mem m₀, ?_, ?_, ?_⟩
  · intro i
    by_contra hlt_raw
    have hlt : |z i - grid m₀| < α := lt_of_not_ge hlt_raw
    apply hm₀.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hlt⟩⟩
  · intro i_ref href
    have hy_low := (hgrid_mem m₀).1
    rw [href]
    exact ⟨not_lt.mpr (by linarith), by linarith⟩
  · intro i_wit hwit
    have hy_high := (hgrid_mem m₀).2
    linarith

lemma quarter_add_neutralPacketKappa_le_q {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    q / 4 + neutralPacketKappa q k ≤ q := by
  unfold neutralPacketKappa fineThresholdAlpha
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hden : (30 : ℝ) ≤ 30 * ((k : ℝ) + 1) := by linarith
  have hdiv : q / (30 * ((k : ℝ) + 1)) ≤ q / 30 :=
    div_le_div_of_nonneg_left hq (by norm_num) hden
  linarith

lemma mul_quarter_add_neutralPacketKappa_lt_half {q : ℝ} (hq0 : 0 < q) (k : ℕ)
    (hkq : ((k : ℝ) + 1) * q ≤ 1) :
    (k : ℝ) * (q / 4 + neutralPacketKappa q k) < (1 : ℝ) / 2 := by
  unfold neutralPacketKappa fineThresholdAlpha
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkq_le : (k : ℝ) * q ≤ 1 := by
    have : (k : ℝ) * q ≤ ((k : ℝ) + 1) * q := by nlinarith
    linarith
  have hk_div : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
    (div_le_one hk1_pos).mpr (by linarith)
  have hterm2 : (k : ℝ) * (q / (30 * ((k : ℝ) + 1)) / 10) ≤ q / 300 := by
    have heq : (k : ℝ) * (q / (30 * ((k : ℝ) + 1)) / 10) =
        (q / 300) * ((k : ℝ) / ((k : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']
      ring
    rw [heq]
    nlinarith
  have hq_le1 : q ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

/-- Neutral front balancing debit `k * q * c_i^0 - ∑_{s at front l} v_i(I_s)` giving every title
the same extra cap `k * q * c_i^0` in row `i` (Section F.4, lines 2692–2695). -/
noncomputable def neutralBalancingDebit {Packet Title : Type*} [DecidableEq Title]
    (k : ℕ) (q c0_i : ℝ) (S : Finset Packet) (front : Packet → Title)
    (pktVal : Packet → ℝ) (l : Title) : ℝ :=
  (k : ℝ) * q * c0_i - ∑ s ∈ S.filter (fun s => front s = l), pktVal s

/-- **Neutral Balancing Debit Nonnegativity and Common-Cap Identity**
(Section F.4, lines 2691–2695):
When `S.card ≤ k` packets pass the `κ`-fraction test `|pktVal s / c0_i - y s| ≤ κ` with
`y s ≤ q / 4` and `q / 4 + κ ≤ q` (`0 < c0_i`, `0 ≤ q`), every packet satisfies
`pktVal s / c0_i ≤ y s + κ ≤ q / 4 + κ ≤ q`, the balancing debit at every title `l` is
nonnegative, and adding it to the front-packet caps produces the uniform extra cap `k * q * c0_i`
at every title `l`. -/
theorem neutralBalancingDebit_nonneg_and_uniform_cap {Packet Title : Type*} [DecidableEq Title]
    {k : ℕ} {q c0_i κ : ℝ} (hq : 0 ≤ q) (hc0 : 0 < c0_i)
    (hκq : q / 4 + κ ≤ q)
    (S : Finset Packet) (hcard : S.card ≤ k)
    (front : Packet → Title) (y pktVal : Packet → ℝ)
    (hy : ∀ s ∈ S, y s ≤ q / 4)
    (hpkt : ∀ s ∈ S, |pktVal s / c0_i - y s| ≤ κ) :
    (∀ s ∈ S,
      pktVal s / c0_i ≤ y s + κ ∧ y s + κ ≤ q / 4 + κ ∧ pktVal s ≤ q * c0_i) ∧
    (∀ l : Title, 0 ≤ neutralBalancingDebit k q c0_i S front pktVal l) ∧
    (∀ l : Title,
      (∑ s ∈ S.filter (fun s => front s = l), pktVal s) +
        neutralBalancingDebit k q c0_i S front pktVal l = (k : ℝ) * q * c0_i) := by
  have hper_pkt : ∀ s ∈ S,
      pktVal s / c0_i ≤ y s + κ ∧ y s + κ ≤ q / 4 + κ ∧ pktVal s ≤ q * c0_i := by
    intro s hs
    have h1 : pktVal s / c0_i ≤ y s + κ := by linarith [(abs_le.mp (hpkt s hs)).2]
    have h2 : y s + κ ≤ q / 4 + κ := by linarith [hy s hs]
    have hdiv_le : pktVal s / c0_i ≤ q := le_trans h1 (le_trans h2 hκq)
    have hmul : pktVal s ≤ q * c0_i := (div_le_iff₀ hc0).mp hdiv_le
    exact ⟨h1, h2, hmul⟩
  refine ⟨hper_pkt, fun l => ?_, fun l => ?_⟩
  · unfold neutralBalancingDebit
    have hfilt_card : (S.filter (fun s => front s = l)).card ≤ k :=
      (Finset.card_filter_le S _).trans hcard
    have hsum_le :
        (∑ s ∈ S.filter (fun s => front s = l), pktVal s) ≤ (k : ℝ) * (q * c0_i) := by
      calc
        (∑ s ∈ S.filter (fun s => front s = l), pktVal s)
          ≤ ∑ _s ∈ S.filter (fun s => front s = l), (q * c0_i) :=
            Finset.sum_le_sum fun s hs => (hper_pkt s (Finset.mem_filter.mp hs).1).2.2
        _ = ((S.filter (fun s => front s = l)).card : ℝ) * (q * c0_i) := by simp
        _ ≤ (k : ℝ) * (q * c0_i) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfilt_card) (mul_nonneg hq hc0.le)
    linarith
  · unfold neutralBalancingDebit
    ring

/-- Posted front value `max(v_i(P_s), v_i(Q_s) + v_i(I_s))` at a neutral front site (line 2691). -/
def postedNeutralFront (vP vQ vI : ℝ) : ℝ :=
  max vP (vQ + vI)

/-- Physically realized front value: `v_i(P_s)` when `useP = true` (single face `P_s`),
and `v_i(Q_s) + v_i(I_s)` when `useP = false` (pair `Q_s ⊔ I_s`) (line 2697). -/
def realizedNeutralFront (useP : Bool) (vP vQ vI : ℝ) : ℝ :=
  if useP then vP else vQ + vI

/-- Posted back value `min(v_i(P_s), v_i(Q_s))` at a neutral back site (line 2691). -/
def postedNeutralBack (vP vQ : ℝ) : ℝ :=
  min vP vQ

/-- Physically realized back value (the complementary face not placed at the front):
`v_i(Q_s)` when `useP = true`, and `v_i(P_s)` when `useP = false` (line 2697). -/
def realizedNeutralBack (useP : Bool) (vP vQ : ℝ) : ℝ :=
  if useP then vQ else vP

/-- **Neutral Front Realization, Rival Wrong-Bit Loss, and Back Bound Theorem**
(Section F.4, line 2697):
1. Choosing `useP := decide (vQ_match + vI_match ≤ vP_match)` for the matched holder realizes
   her posted front score *exactly*.
2. Every buyer receives at most her posted front score under any `useP : Bool`.
3. Any rival `i` (`0 < c0_i`, `κ ≤ α`) whose score `z_i = (vP_i - vQ_i) / c0_i` satisfies
   `α ≤ |z_i - y_s|`, `|vI_i / c0_i - y_s| ≤ κ`, and whose threshold bit disagrees with `useP`
   (`useP = true` with `z_i < y_s`, or `useP = false` with `y_s < z_i`) loses at least
   `(α - κ) * c0_i` relative to her posted front score.
4. Any physical back piece with `|vP_i - vQ_i| ≤ e_back * c0_i` exceeds its posted minimum by
   at least `0` and at most `e_back * c0_i`. -/
theorem neutral_packet_realization_and_losses
    (vP_match vQ_match vI_match : ℝ) :
    let useP_opt : Bool := decide (vQ_match + vI_match ≤ vP_match)
    realizedNeutralFront useP_opt vP_match vQ_match vI_match =
      postedNeutralFront vP_match vQ_match vI_match ∧
    (∀ (useP : Bool) (vP vQ vI : ℝ),
      realizedNeutralFront useP vP vQ vI ≤ postedNeutralFront vP vQ vI) ∧
    (∀ (useP : Bool) {vP_i vQ_i vI_i c0_i y_s α κ : ℝ},
      0 < c0_i → κ ≤ α →
      α ≤ |(vP_i - vQ_i) / c0_i - y_s| →
      |vI_i / c0_i - y_s| ≤ κ →
      ((useP = true ∧ (vP_i - vQ_i) / c0_i < y_s) ∨
       (useP = false ∧ y_s < (vP_i - vQ_i) / c0_i)) →
      (α - κ) * c0_i ≤
        postedNeutralFront vP_i vQ_i vI_i - realizedNeutralFront useP vP_i vQ_i vI_i) ∧
    (∀ (useP : Bool) {vP_i vQ_i e_back c0_i : ℝ},
      |vP_i - vQ_i| ≤ e_back * c0_i →
      0 ≤ realizedNeutralBack useP vP_i vQ_i - postedNeutralBack vP_i vQ_i ∧
      realizedNeutralBack useP vP_i vQ_i - postedNeutralBack vP_i vQ_i ≤ e_back * c0_i) := by
  intro useP_opt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold realizedNeutralFront postedNeutralFront
    by_cases hle : vQ_match + vI_match ≤ vP_match
    · simp [useP_opt, hle]
    · have hgt : vP_match ≤ vQ_match + vI_match := le_of_not_ge hle
      simp [useP_opt, hle, max_eq_right hgt]
  · intro useP vP vQ vI
    unfold realizedNeutralFront postedNeutralFront
    cases useP
    · exact le_max_right _ _
    · exact le_max_left _ _
  · intro useP vP_i vQ_i vI_i c0_i y_s α κ hc0 hκα hsep hpkt hwrong
    have hpkt_bounds := abs_le.mp hpkt
    have hI_low : (y_s - κ) * c0_i ≤ vI_i := by
      have h1 : y_s - κ ≤ vI_i / c0_i := by linarith [hpkt_bounds.1]
      exact (le_div_iff₀ hc0).mp h1
    have hI_high : vI_i ≤ (y_s + κ) * c0_i := by
      have h1 : vI_i / c0_i ≤ y_s + κ := by linarith [hpkt_bounds.2]
      exact (div_le_iff₀ hc0).mp h1
    rcases hwrong with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have hneg : (vP_i - vQ_i) / c0_i - y_s < 0 := by linarith
      rw [abs_of_neg hneg] at hsep
      have hz_ub : (vP_i - vQ_i) / c0_i ≤ y_s - α := by linarith
      have hPQ_ub : vP_i - vQ_i ≤ (y_s - α) * c0_i := (div_le_iff₀ hc0).mp hz_ub
      have hgap : (α - κ) * c0_i ≤ (vQ_i + vI_i) - vP_i := by nlinarith
      have hnn : 0 ≤ (α - κ) * c0_i := mul_nonneg (sub_nonneg.mpr hκα) hc0.le
      unfold postedNeutralFront realizedNeutralFront
      simp only [↓reduceIte]
      rw [max_eq_right (by linarith)]
      exact hgap
    · have hpos : 0 < (vP_i - vQ_i) / c0_i - y_s := by linarith
      rw [abs_of_pos hpos] at hsep
      have hz_lb : y_s + α ≤ (vP_i - vQ_i) / c0_i := by linarith
      have hPQ_lb : (y_s + α) * c0_i ≤ vP_i - vQ_i := (le_div_iff₀ hc0).mp hz_lb
      have hgap : (α - κ) * c0_i ≤ vP_i - (vQ_i + vI_i) := by nlinarith
      have hnn : 0 ≤ (α - κ) * c0_i := mul_nonneg (sub_nonneg.mpr hκα) hc0.le
      unfold postedNeutralFront realizedNeutralFront
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      exact hgap
  · intro useP vP_i vQ_i e_back c0_i hdiam
    have hec_nn : 0 ≤ e_back * c0_i := le_trans (abs_nonneg _) hdiam
    have hd := abs_le.mp hdiam
    unfold realizedNeutralBack postedNeutralBack
    cases useP
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      by_cases hle : vP_i ≤ vQ_i
      · rw [min_eq_left hle, sub_self]; exact hec_nn
      · rw [min_eq_right (le_of_not_ge hle)]; linarith
    · simp only [↓reduceIte]
      refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
      by_cases hle : vP_i ≤ vQ_i
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right (le_of_not_ge hle), sub_self]; exact hec_nn

/-- **Remaining Reserve Floor Theorem** (`c_i ≥ c_i^0 / 2`, Section F.4, lines 2699–2703):
When `S.card ≤ k` pairwise disjoint measurable packets `I : Packet → Set ℝ` inside `C_0` satisfy
`v_i(I s) / c_i^0 ≤ q / 4 + κ` (`c_i^0 = v_i(C_0) > 0`) and `k * (q / 4 + κ) ≤ 1 / 2`,
the remaining reserve `C = C_0 \ (⋃ s ∈ S, I s)` satisfies `v_i(C) ≥ c_i^0 / 2`
(hence `c_i^0 ≤ 2 * v_i(C)`). -/
theorem neutral_remaining_reserve_ge_half {Packet : Type*}
    (v_i : CakeValuation) {C_0 : Set ℝ}
    (S : Finset Packet) {k : ℕ} (hcard : S.card ≤ k)
    (I : Packet → Set ℝ)
    (hmeas : ∀ s ∈ S, MeasurableSet (I s))
    (hsub : ∀ s ∈ S, I s ⊆ C_0)
    (hdisj : (S : Set Packet).PairwiseDisjoint I)
    {q κ : ℝ} (hc0 : 0 < v_i.val C_0)
    (hpkt : ∀ s ∈ S, v_i.val (I s) / v_i.val C_0 ≤ q / 4 + κ)
    (hbudget : (k : ℝ) * (q / 4 + κ) ≤ (1 : ℝ) / 2) :
    let C := C_0 \ (⋃ s ∈ S, I s)
    v_i.val C_0 / 2 ≤ v_i.val C ∧ v_i.val C_0 ≤ 2 * v_i.val C := by
  intro C
  let U := ⋃ s ∈ S, I s
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion S hmeas
  have hU_sub : U ⊆ C_0 := Set.iUnion₂_subset hsub
  have hU_val : v_i.val U = ∑ s ∈ S, v_i.val (I s) := by
    unfold CakeValuation.val
    exact MeasureTheory.measureReal_biUnion_finset hdisj hmeas
  have hsplit : v_i.val C + v_i.val U = v_i.val C_0 := by
    have hunion : C ∪ U = C_0 := Set.sdiff_union_of_subset hU_sub
    have hd : Disjoint C U := Set.disjoint_sdiff_left
    have h := v_i.val_union_disjoint hd hU_meas
    rwa [hunion, eq_comm] at h
  have hU_le : v_i.val U ≤ ((1 : ℝ) / 2) * v_i.val C_0 := by
    rw [hU_val]
    by_cases hSne : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hSne
      have hqk_nn : 0 ≤ q / 4 + κ :=
        le_trans (div_nonneg (v_i.val_nonneg (I s₀)) hc0.le) (hpkt s₀ hs₀)
      calc
        ∑ s ∈ S, v_i.val (I s)
          ≤ ∑ _s ∈ S, ((q / 4 + κ) * v_i.val C_0) :=
            Finset.sum_le_sum fun s hs => (div_le_iff₀ hc0).mp (hpkt s hs)
        _ = ((S.card : ℝ) * (q / 4 + κ)) * v_i.val C_0 := by simp; ring
        _ ≤ ((k : ℝ) * (q / 4 + κ)) * v_i.val C_0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hqk_nn) hc0.le
        _ ≤ ((1 : ℝ) / 2) * v_i.val C_0 :=
            mul_le_mul_of_nonneg_right hbudget hc0.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      simp
      positivity
  constructor <;> linarith

/-! ### Lemma F.2: Measurement Conversion onto an Effective Unspent Account -/

/-- Converted statistic on `B` from Lemma F.2 (`res:F.2`, lines 2737–2741):
`1 / 2` off `S`, and `(1 / 2) * (1 + (w_* / w(x)) * (Q(x) - m))` on `S`. -/
noncomputable def convertedUnspentStat (S : Set ℝ) (w_star : ℝ)
    (w Q : ℝ → ℝ) (m : ℝ) (x : ℝ) : ℝ :=
  open Classical in
  if x ∈ S then (1 / 2) * (1 + (w_star / w x) * (Q x - m)) else 1 / 2

/-- **Lemma F.2 (`res:F.2`): A Measurement on the Unspent Account**
(Section F.5, pp. 53–54, lines 2728–2742):
Suppose `0 < w_* ≤ w ≤ 1` is a measurable residual density on measurable `B ⊆ ℝ`,
`S ⊆ B` is measurable, `U_i = ∫_B w d v_i > 0`, `U_j = ∫_B w d v_j > 0`, and `Q : ℝ → ℝ` is
measurable with `Q(x) ∈ [0, 1]` on `S` and physical means `q_i, q_j ∈ [0, 1]` on `S`
(`∫_S Q d v_i = q_i * v_i(S)`, `∫_S Q d v_j = q_j * v_j(S)`) differing by `|q_i - q_j| ≥ g ≥ 0`.
Then `Q_eff := convertedUnspentStat S w_* w Q ((q_i + q_j) / 2)` maps `B` into `[0, 1]` and has
effective-mean separation at least `(w_* * g / 4) * (v_i(S) / U_i + v_j(S) / U_j)`
(and at least `w_* * g / 2` when `S = B`). -/
theorem unspent_account_measurement_conversion
    {B S : Set ℝ} (hB_meas : MeasurableSet B) (hS_meas : MeasurableSet S) (hSB : S ⊆ B)
    {w_star : ℝ} (hw_star : 0 < w_star)
    {w Q : ℝ → ℝ} (hw_meas : Measurable w) (hQ_meas : Measurable Q)
    (hw_bounds : ∀ x ∈ B, w_star ≤ w x ∧ w x ≤ 1)
    (hQ_bounds : ∀ x ∈ S, Q x ∈ Set.Icc (0 : ℝ) 1)
    (v_i v_j : CakeValuation)
    {q_i q_j g : ℝ} (hqi_mem : q_i ∈ Set.Icc (0 : ℝ) 1) (hqj_mem : q_j ∈ Set.Icc (0 : ℝ) 1)
    (hqi_int : (∫ x in S, Q x ∂v_i.measure) = q_i * v_i.val S)
    (hqj_int : (∫ x in S, Q x ∂v_j.measure) = q_j * v_j.val S)
    (hg_nn : 0 ≤ g) (hgap : g ≤ |q_i - q_j|)
    (hUi_pos : 0 < ∫ x in B, w x ∂v_i.measure)
    (hUj_pos : 0 < ∫ x in B, w x ∂v_j.measure) :
    let m := (q_i + q_j) / 2
    let Q_eff := convertedUnspentStat S w_star w Q m
    let U_i := ∫ x in B, w x ∂v_i.measure
    let U_j := ∫ x in B, w x ∂v_j.measure
    let effMean_i := (∫ x in B, Q_eff x * w x ∂v_i.measure) / U_i
    let effMean_j := (∫ x in B, Q_eff x * w x ∂v_j.measure) / U_j
    (∀ x ∈ B, Q_eff x ∈ Set.Icc (0 : ℝ) 1) ∧
    effMean_i = 1 / 2 + w_star * v_i.val S * (q_i - m) / (2 * U_i) ∧
    effMean_j = 1 / 2 + w_star * v_j.val S * (q_j - m) / (2 * U_j) ∧
    (w_star * g / 4) * (v_i.val S / U_i + v_j.val S / U_j) ≤ |effMean_i - effMean_j| ∧
    (S = B → w_star * g / 2 ≤ |effMean_i - effMean_j|) := by
  intro m Q_eff U_i U_j effMean_i effMean_j
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [m]; linarith [hqi_mem.1, hqj_mem.1],
     by dsimp [m]; linarith [hqi_mem.2, hqj_mem.2]⟩
  have hQeff_bounds : ∀ x ∈ B, Q_eff x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hxB
    dsimp only [Q_eff, convertedUnspentStat]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      have hwx := hw_bounds x hxB
      have hwx_pos : 0 < w x := lt_of_lt_of_le hw_star hwx.1
      have hrat_nn : 0 ≤ w_star / w x := div_nonneg hw_star.le hwx_pos.le
      have hrat_le : w_star / w x ≤ 1 := (div_le_one hwx_pos).mpr hwx.1
      have hQx := hQ_bounds x hxS
      have habs_Qm : |Q x - m| ≤ 1 := abs_le.mpr ⟨by linarith [hQx.1, hm_mem.2],
        by linarith [hQx.2, hm_mem.1]⟩
      have hprod_abs : |(w_star / w x) * (Q x - m)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hrat_nn]
        nlinarith
      have hprod_le := abs_le.mp hprod_abs
      exact ⟨by linarith, by linarith⟩
    · simp only [hxS, ↓reduceIte, Set.mem_Icc]
      norm_num
  have hmean_eval : ∀ (v : CakeValuation) (q_v : ℝ),
      (∫ x in S, Q x ∂v.measure) = q_v * v.val S →
      0 < (∫ x in B, w x ∂v.measure) →
      (∫ x in B, Q_eff x * w x ∂v.measure) / (∫ x in B, w x ∂v.measure) =
        1 / 2 + w_star * v.val S * (q_v - m) / (2 * ∫ x in B, w x ∂v.measure) := by
    intro v q_v hq_int hUv_pos
    have hpt_eq : ∀ x ∈ B,
        Q_eff x * w x =
          (1 / 2) * w x + Set.indicator S (fun y => (w_star / 2) * (Q y - m)) x := by
      intro x hxB
      dsimp only [Q_eff, convertedUnspentStat]
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte, Set.indicator_of_mem]
        have hwx_pos : 0 < w x := lt_of_lt_of_le hw_star (hw_bounds x hxB).1
        field_simp [hwx_pos.ne']
      · simp only [hxS, ↓reduceIte]
        rw [Set.indicator_of_notMem hxS, add_zero]
    have hint_w : IntegrableOn w B v.measure := by
      refine integrableOn_of_measurable_bounded v hw_meas (M := 1) ?_ hB_meas
      intro x hxB
      rw [abs_of_nonneg (le_trans hw_star.le (hw_bounds x hxB).1)]
      exact (hw_bounds x hxB).2
    have hint_half_w : IntegrableOn (fun x => (1 / 2 : ℝ) * w x) B v.measure :=
      hint_w.const_mul (1 / 2)
    have hint_Q_S : IntegrableOn Q S v.measure := by
      refine integrableOn_of_measurable_bounded v hQ_meas (M := 1) ?_ hS_meas
      intro x hxS
      rw [abs_of_nonneg (hQ_bounds x hxS).1]
      exact (hQ_bounds x hxS).2
    have hmeas_ind : Measurable (Set.indicator S (fun y => (w_star / 2) * (Q y - m))) :=
      (((measurable_const.mul (hQ_meas.sub measurable_const)))).indicator hS_meas
    have hint_ind : IntegrableOn
        (Set.indicator S (fun y => (w_star / 2) * (Q y - m))) B v.measure := by
      refine integrableOn_of_measurable_bounded v hmeas_ind (M := w_star / 2) ?_ hB_meas
      intro x _
      by_cases hxS : x ∈ S
      · simp only [Set.indicator_of_mem hxS, abs_mul, abs_of_pos (half_pos hw_star)]
        have hQx := hQ_bounds x hxS
        have habs_Qm : |Q x - m| ≤ 1 := abs_le.mpr
          ⟨by linarith [hQx.1, hm_mem.2], by linarith [hQx.2, hm_mem.1]⟩
        nlinarith
      · simp only [Set.indicator_of_notMem hxS, abs_zero]
        positivity
    have hrew_int :
        (∫ x in B, Q_eff x * w x ∂v.measure) =
          (∫ x in B, ((1 / 2 : ℝ) * w x +
            Set.indicator S (fun y => (w_star / 2) * (Q y - m)) x) ∂v.measure) :=
      setIntegral_congr_fun hB_meas fun x hxB => hpt_eq x hxB
    rw [hrew_int, integral_add hint_half_w hint_ind]
    have h1 : (∫ x in B, (1 / 2 : ℝ) * w x ∂v.measure) =
        (1 / 2 : ℝ) * ∫ x in B, w x ∂v.measure :=
      integral_const_mul (1 / 2 : ℝ) _
    have hBS : B ∩ S = S := Set.inter_eq_right.mpr hSB
    have h2 : (∫ x in B, Set.indicator S (fun y => (w_star / 2) * (Q y - m)) x ∂v.measure) =
        (w_star / 2) * (q_v - m) * v.val S := by
      rw [setIntegral_indicator hS_meas, hBS, integral_const_mul,
        integral_sub hint_Q_S (integrable_const m), hq_int]
      have hconst_S : (∫ _x in S, m ∂v.measure) = m * v.val S := by
        simp [CakeValuation.val, mul_comm]
      rw [hconst_S]
      ring
    rw [h1, h2]
    field_simp [hUv_pos.ne']
  have hmi : effMean_i = 1 / 2 + w_star * v_i.val S * (q_i - m) / (2 * U_i) :=
    hmean_eval v_i q_i hqi_int hUi_pos
  have hmj : effMean_j = 1 / 2 + w_star * v_j.val S * (q_j - m) / (2 * U_j) :=
    hmean_eval v_j q_j hqj_int hUj_pos
  have hdiff_eq :
      effMean_i - effMean_j =
        ((q_i - q_j) * w_star / 4) * (v_i.val S / U_i + v_j.val S / U_j) := by
    rw [hmi, hmj]
    dsimp [m]
    field_simp [hUi_pos.ne', hUj_pos.ne']
    ring
  have hsum_ratios_nn : 0 ≤ v_i.val S / U_i + v_j.val S / U_j :=
    add_nonneg (div_nonneg (v_i.val_nonneg S) hUi_pos.le)
      (div_nonneg (v_j.val_nonneg S) hUj_pos.le)
  have hrange :
      (w_star * g / 4) * (v_i.val S / U_i + v_j.val S / U_j) ≤ |effMean_i - effMean_j| := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg hsum_ratios_nn]
    have h1 : |(q_i - q_j) * w_star / 4| = |q_i - q_j| * (w_star / 4) := by
      have : (q_i - q_j) * w_star / 4 = (q_i - q_j) * (w_star / 4) := by ring
      rw [this, abs_mul, abs_of_pos (a := w_star / 4) (by linarith)]
    rw [h1]
    have h2 : w_star * g / 4 = g * (w_star / 4) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgap (by linarith)) hsum_ratios_nn
  refine ⟨hQeff_bounds, hmi, hmj, hrange, fun hSeq => ?_⟩
  subst hSeq
  have hUi_le : U_i ≤ v_i.val S := by
    have hint_w : IntegrableOn w S v_i.measure := by
      refine integrableOn_of_measurable_bounded v_i hw_meas (M := 1) ?_ hS_meas
      intro x hxS
      rw [abs_of_nonneg (le_trans hw_star.le (hw_bounds x hxS).1)]
      exact (hw_bounds x hxS).2
    have hle := setIntegral_mono_on hint_w (by simp) hS_meas fun x hxS => (hw_bounds x hxS).2
    simpa [U_i, CakeValuation.val] using hle
  have hUj_le : U_j ≤ v_j.val S := by
    have hint_w : IntegrableOn w S v_j.measure := by
      refine integrableOn_of_measurable_bounded v_j hw_meas (M := 1) ?_ hS_meas
      intro x hxS
      rw [abs_of_nonneg (le_trans hw_star.le (hw_bounds x hxS).1)]
      exact (hw_bounds x hxS).2
    have hle := setIntegral_mono_on hint_w (by simp) hS_meas fun x hxS => (hw_bounds x hxS).2
    simpa [U_j, CakeValuation.val] using hle
  have hr1 : 1 ≤ v_i.val S / U_i := (one_le_div hUi_pos).mpr hUi_le
  have hr2 : 1 ≤ v_j.val S / U_j := (one_le_div hUj_pos).mpr hUj_le
  have h2le : 2 ≤ v_i.val S / U_i + v_j.val S / U_j := by linarith
  have hmul : (w_star * g / 4) * 2 ≤
      (w_star * g / 4) * (v_i.val S / U_i + v_j.val S / U_j) :=
    mul_le_mul_of_nonneg_left h2le (by positivity)
  linarith

/-! ### Section F.5: Audit Discrepancy, Anchor Funding, Rebalancing, and Calibrated Reserve -/

/-- Combined audit demand `D̂_i = max {D_i, b_i, p_i}` in row `i`
(Section F.5, p. 55, line 2803). -/
def combinedAuditDemand (D_i b_i p_i : ℝ) : ℝ :=
  max D_i (max b_i p_i)

lemma le_combinedAuditDemand (D_i b_i p_i : ℝ) :
    D_i ≤ combinedAuditDemand D_i b_i p_i ∧
    b_i ≤ combinedAuditDemand D_i b_i p_i ∧
    p_i ≤ combinedAuditDemand D_i b_i p_i :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
   (le_max_right _ _).trans (le_max_right _ _)⟩

lemma combinedAuditDemand_nonneg {D_i b_i p_i : ℝ} (hD : 0 ≤ D_i) :
    0 ≤ combinedAuditDemand D_i b_i p_i :=
  le_trans hD (le_max_left _ _)

/-- **Incoming Shortfall and Guard Bounds Before Host/Back/Rebalancing Allowances**
(Section F.5, lines 2798–2810):
Suppose Lemma F.1 transfers a modeled comparison with list coefficient `P_list_raw ≥ 0`,
transfer precision `ν`, and equal-reference discrepancy `D_i ≥ 0`, and restoring individual
old scores from compressed scores `[A_{i, l}, A_{i, l} + b_i]` lowers a matched-minus-rival gap
by at most `b_i ≥ 0` (`err_M ∈ [0, b_i]`, `err_l ∈ [0, b_i]`). Enlarging `P_list ≥ P_list_raw + 1`
absorbs `b_i` into `P_list * D̂_i`, yielding:
1. ordinary incoming shortfall at most `β * s_i + ν * E_i + P_list * D̂_i`, and
2. incoming guard lead at least `(γ_{j+1} - a_{j+1} / k - ν) * E_i - P_list * D̂_i`. -/
theorem audit_incoming_shortfall_and_guard_bounds
    {D_i b_i p_i P_list_raw P_list β s_i ν E_i γ_next a_next k : ℝ}
    (hD : 0 ≤ D_i) (hb : 0 ≤ b_i) (hPraw : 0 ≤ P_list_raw)
    (hPlist : P_list_raw + 1 ≤ P_list) :
    let D_hat := combinedAuditDemand D_i b_i p_i
    -- 1. Ordinary comparison transfer + old-score restoration:
    (∀ {compGap_hat trueGap err_M err_l : ℝ},
      0 ≤ err_M → err_M ≤ b_i → 0 ≤ err_l → err_l ≤ b_i →
      trueGap = compGap_hat - err_M + err_l →
      - (β * s_i + ν * E_i + P_list_raw * D_i) ≤ compGap_hat →
      - (β * s_i + ν * E_i + P_list * D_hat) ≤ trueGap) ∧
    -- 2. Guarded deletion transfer + old-score restoration:
    (∀ {guardGap_hat trueGuard err_M err_l : ℝ},
      0 ≤ err_M → err_M ≤ b_i → 0 ≤ err_l → err_l ≤ b_i →
      trueGuard = guardGap_hat - err_M + err_l →
      (γ_next - a_next / k) * E_i - ν * E_i - P_list_raw * D_i ≤ guardGap_hat →
      (γ_next - a_next / k - ν) * E_i - P_list * D_hat ≤ trueGuard) := by
  intro D_hat
  obtain ⟨hD_le, hb_le, _⟩ := le_combinedAuditDemand D_i b_i p_i
  have hDhat_nn : 0 ≤ D_hat := le_trans hD hD_le
  have habsorb : P_list_raw * D_i + b_i ≤ P_list * D_hat := by
    calc
      P_list_raw * D_i + b_i
        ≤ P_list_raw * D_hat + 1 * D_hat :=
          add_le_add (mul_le_mul_of_nonneg_left hD_le hPraw) (by simpa using hb_le)
      _ = (P_list_raw + 1) * D_hat := by ring
      _ ≤ P_list * D_hat := mul_le_mul_of_nonneg_right hPlist hDhat_nn
  have _ := hb
  refine ⟨?_, ?_⟩
  · intro compGap_hat trueGap err_M err_l _ herrM herrl0 _ htrue hcomp
    linarith
  · intro guardGap_hat trueGuard err_M err_l _ herrM herrl0 _ htrue hguard
    have hrew : (γ_next - a_next / k - ν) * E_i = (γ_next - a_next / k) * E_i - ν * E_i := by
      ring
    linarith

/-- **Excessive-Discrepancy Entrance Separation Test** (Section F.5, lines 2814–2819):
If representative `a` assigns equal normalized values `v_bar_a_S = v_bar_a_T` to `(S, T)` while
incoming buyer `i` sees discrepancy `|v_bar_i_S - v_bar_i_T| = D_i`, then at least one arm
`X ∈ {S, T}` separates `i` and `a` on the intact entrance bank by at least `D_i / 2`. -/
theorem excessive_discrepancy_entrance_separation
    {v_bar_a_S v_bar_a_T v_bar_i_S v_bar_i_T D_i : ℝ}
    (ha_eq : v_bar_a_S = v_bar_a_T)
    (hi_diff : |v_bar_i_S - v_bar_i_T| = D_i) :
    D_i / 2 ≤ max |v_bar_i_S - v_bar_a_S| |v_bar_i_T - v_bar_a_T| := by
  have hrew : v_bar_i_S - v_bar_i_T =
      (v_bar_i_S - v_bar_a_S) - (v_bar_i_T - v_bar_a_T) := by linarith
  have htri : D_i ≤ |v_bar_i_S - v_bar_a_S| + |v_bar_i_T - v_bar_a_T| := by
    rw [← hi_diff, hrew]
    exact abs_sub _ _
  have hm1 : |v_bar_i_S - v_bar_a_S| ≤ max |v_bar_i_S - v_bar_a_S| |v_bar_i_T - v_bar_a_T| :=
    le_max_left _ _
  have hm2 : |v_bar_i_T - v_bar_a_T| ≤ max |v_bar_i_S - v_bar_a_S| |v_bar_i_T - v_bar_a_T| :=
    le_max_right _ _
  linarith

/-- **Spare-Prefix Triangle-Inequality Separation** (Section F.5, line 2824):
If `P_sp` has the same representative value as two equal-`v_a` arms `S` and `T`
(`v_a_P = v_a_S` and `v_a_S = v_a_T`), then `(P_sp, S)` and `(P_sp, T)` are both equal-`v_a`
pairs and at least one retains at least half of `|v_i(S) - v_i(T)|`. -/
theorem spare_prefix_arm_separation
    {v_a_P v_a_S v_a_T v_i_P v_i_S v_i_T : ℝ}
    (haP : v_a_P = v_a_S) (haST : v_a_S = v_a_T) :
    (v_a_P = v_a_S ∧ v_a_P = v_a_T) ∧
    |v_i_S - v_i_T| / 2 ≤ max |v_i_P - v_i_S| |v_i_P - v_i_T| := by
  refine ⟨⟨haP, haP.trans haST⟩, ?_⟩
  have hrew : v_i_S - v_i_T = (v_i_P - v_i_T) - (v_i_P - v_i_S) := by ring
  have htri : |v_i_S - v_i_T| ≤ |v_i_P - v_i_T| + |v_i_P - v_i_S| := by
    rw [hrew]
    exact abs_sub _ _
  have hm1 : |v_i_P - v_i_S| ≤ max |v_i_P - v_i_S| |v_i_P - v_i_T| := le_max_left _ _
  have hm2 : |v_i_P - v_i_T| ≤ max |v_i_P - v_i_S| |v_i_P - v_i_T| := le_max_right _ _
  linarith

/-- Concrete `CakeValuation` spare-prefix existence when both arms `S, T` lie disjointly on one
public parent (`v_a(parent) ≤ F + δ_raw`) and the unused public spare `[a_sp, b_sp] ⊆ Cake`
passed `a`'s `F`-test (`F - δ_raw ≤ v_a(spare)`, `3 * δ_raw ≤ F`, Section F.5, line 2824). -/
theorem exists_spare_prefix_on_unused_spare (v_a v_i : CakeValuation)
    {parent S T : Set ℝ} (hT_meas : MeasurableSet T)
    (hS_sub : S ⊆ parent) (hT_sub : T ⊆ parent) (hdisj : Disjoint S T)
    (ha_eq : v_a.val S = v_a.val T)
    {F δ_raw : ℝ} (hparent_ub : v_a.val parent ≤ F + δ_raw)
    (hδ_fit : 3 * δ_raw ≤ F)
    {a_sp b_sp : ℝ} (ha0 : 0 ≤ a_sp) (hab : a_sp ≤ b_sp) (hb1 : b_sp ≤ 1)
    (hspare_lb : F - δ_raw ≤ v_a.val (Set.Icc a_sp b_sp)) :
    v_a.val S ≤ (F + δ_raw) / 2 ∧
    ∃ P_sp : Set ℝ,
      P_sp ⊆ Set.Icc a_sp b_sp ∧
      IsCakeInterval P_sp ∧
      v_a.val P_sp = v_a.val S ∧
      v_a.val P_sp = v_a.val T ∧
      |v_i.val S - v_i.val T| / 2 ≤ max |v_i.val P_sp - v_i.val S| |v_i.val P_sp - v_i.val T| := by
  have h2S : v_a.val S + v_a.val T ≤ F + δ_raw := by
    rw [← v_a.val_union_disjoint hdisj hT_meas]
    exact (v_a.val_mono (Set.union_subset hS_sub hT_sub)).trans hparent_ub
  have hS_half : v_a.val S ≤ (F + δ_raw) / 2 := by linarith
  refine ⟨hS_half, ?_⟩
  by_cases hS0 : v_a.val S = 0
  · refine ⟨∅, Set.empty_subset _, ⟨Set.empty_subset _, 0, 0, Or.inr (Or.inr (Or.inr (by simp)))⟩,
      ?_, ?_, ?_⟩
    · simp [hS0]
    · simp [← ha_eq, hS0]
    · have hsep0 := spare_prefix_arm_separation
        (v_a_P := (0 : ℝ)) (v_a_S := v_a.val S) (v_a_T := v_a.val T)
        (v_i_P := v_i.val ∅) (v_i_S := v_i.val S) (v_i_T := v_i.val T) hS0.symm ha_eq
      exact hsep0.2
  · have hS_pos : 0 < v_a.val S := lt_of_le_of_ne (v_a.val_nonneg S) (Ne.symm hS0)
    have hS_le_sp : v_a.val S ≤ v_a.val (Set.Icc a_sp b_sp) := by linarith
    have hS_le_a1 : v_a.val S ≤ v_a.val (Set.Icc a_sp 1) :=
      hS_le_sp.trans (v_a.val_mono (Set.Icc_subset_Icc_right hb1))
    obtain ⟨x_sp, ⟨hax, hx1⟩, hx_val⟩ :=
      v_a.exists_cut_point ha0 (le_trans hab hb1) hS_pos.le hS_le_a1
    let x' := min x_sp b_sp
    have hax' : a_sp ≤ x' := le_min hax hab
    have hx'b : x' ≤ b_sp := min_le_right _ _
    have hx'_val : v_a.val (Set.Icc a_sp x') = v_a.val S := by
      by_cases hle : x_sp ≤ b_sp
      · simp [x', min_eq_left hle, hx_val]
      · have hgt : b_sp < x_sp := lt_of_not_ge hle
        simp only [x', min_eq_right hgt.le]
        apply le_antisymm _ hS_le_sp
        rw [← hx_val]
        exact v_a.val_mono (Set.Icc_subset_Icc_right hgt.le)
    have hP_cake : Set.Icc a_sp x' ⊆ Cake :=
      fun y hy => ⟨le_trans ha0 hy.1, le_trans hy.2 (le_trans hx'b hb1)⟩
    have hsep := spare_prefix_arm_separation (v_i_P := v_i.val (Set.Icc a_sp x'))
      (v_i_S := v_i.val S) (v_i_T := v_i.val T) hx'_val ha_eq
    exact ⟨Set.Icc a_sp x', Set.Icc_subset_Icc_right hx'b,
      ⟨hP_cake, a_sp, x', Or.inl rfl⟩, hsep.1.1, hsep.1.2, hsep.2⟩

/-- **Equation (F.2) Anchor Prefix Construction and Funding Bounds**
(Section F.5, lines 2822–2833, Eq. (F.2)):
Given anchor parent `[a_anc, b_anc] ⊆ Cake` (`0 ≤ a_anc ≤ b_anc ≤ 1`), tax multiplier `0 ≤ K_tax`,
demands `0 ≤ D̂_i` with `K_tax * D̂_i ≤ v_i([a_anc, b_anc])`, and (in the signed-attainer branch)
retained signed differences `z_i` on `selectedClass` with `K_tax * |z_i| ≤ v_i([a_anc, b_anc])`:
1. Taking the latest prefix mark across all positive demands yields a prefix `R₀ ⊆ [a_anc, b_anc]`
   satisfying `∀ i, K_tax * D̂_i ≤ v_i(R₀)` and `v_{u₀}(R₀) = K_tax * D̂_{u₀}` at an attaining row `u₀`
   (giving `R_{u₀} = K_tax * b_{u₀}` or `K_tax * p_{u₀}` for price/auxiliary attainers).
2. In the signed-attainer branch (`D̂_{u₀} = D_{u₀}`, `u₀ ∈ selectedClass`, `D_{u₀} / 2 ≤ |z_{u₀}|`),
   extending `R₀` once if needed to cover `K_tax * |z_i|` across `selectedClass` yields a prefix
   `R ⊆ [a_anc, b_anc]` and final attaining row `u ∈ selectedClass` satisfying Eq. (F.2) for every
   `C_3 ≥ 2`:
   `∀ i, K_tax * D̂_i ≤ v_i(R)`, `∀ i ∈ selectedClass, K_tax * |z_i| ≤ v_i(R)`, and
   `v_u(R) ≤ C_3 * K_tax * |z_u|`. -/
theorem anchor_funding_bounds_eq_F2 {Buyer : Type*} [Fintype Buyer] [Nonempty Buyer]
    (V : Buyer → CakeValuation)
    {a_anc b_anc : ℝ} (ha0 : 0 ≤ a_anc) (hab : a_anc ≤ b_anc) (hb1 : b_anc ≤ 1)
    {K_tax : ℝ} (hK : 0 ≤ K_tax)
    (D_hat : Buyer → ℝ) (hD_nn : ∀ i : Buyer, 0 ≤ D_hat i)
    (hD_fit : ∀ i : Buyer, K_tax * D_hat i ≤ (V i).val (Set.Icc a_anc b_anc)) :
    (∃ (x₀ : ℝ) (u₀ : Buyer),
      a_anc ≤ x₀ ∧ x₀ ≤ b_anc ∧
      (∀ i : Buyer, K_tax * D_hat i ≤ (V i).val (Set.Icc a_anc x₀)) ∧
      (V u₀).val (Set.Icc a_anc x₀) = K_tax * D_hat u₀) ∧
    (∀ (selectedClass : Finset Buyer) (z : Buyer → ℝ) {C_3 : ℝ},
      2 ≤ C_3 →
      (∀ i ∈ selectedClass, K_tax * |z i| ≤ (V i).val (Set.Icc a_anc b_anc)) →
      ∀ {x₀ : ℝ} {u₀ : Buyer},
        a_anc ≤ x₀ → x₀ ≤ b_anc →
        (∀ i : Buyer, K_tax * D_hat i ≤ (V i).val (Set.Icc a_anc x₀)) →
        (V u₀).val (Set.Icc a_anc x₀) = K_tax * D_hat u₀ →
        u₀ ∈ selectedClass →
        D_hat u₀ / 2 ≤ |z u₀| →
        ∃ (x_fin : ℝ) (u : Buyer),
          a_anc ≤ x_fin ∧ x_fin ≤ b_anc ∧ u ∈ selectedClass ∧
          (∀ i : Buyer, K_tax * D_hat i ≤ (V i).val (Set.Icc a_anc x_fin)) ∧
          (∀ i ∈ selectedClass, K_tax * |z i| ≤ (V i).val (Set.Icc a_anc x_fin)) ∧
          (V u).val (Set.Icc a_anc x_fin) ≤ C_3 * K_tax * |z u|) := by
  -- Helper: cut a prefix `[a_anc, x_t] ⊆ [a_anc, b_anc]` of exact value `t` (using `a_anc` when `t = 0`).
  have hcut_in_parent : ∀ (i : Buyer) {t : ℝ},
      0 ≤ t → t ≤ (V i).val (Set.Icc a_anc b_anc) →
      ∃ x ∈ Set.Icc a_anc b_anc, (V i).val (Set.Icc a_anc x) = t := by
    intro i t ht0 htle
    by_cases ht_zero : t = 0
    · subst ht_zero
      refine ⟨a_anc, ⟨le_rfl, hab⟩, ?_⟩
      rw [Set.Icc_self, (V i).val_singleton]
    · have htle1 : t ≤ (V i).val (Set.Icc a_anc 1) :=
        htle.trans ((V i).val_mono (Set.Icc_subset_Icc_right hb1))
      obtain ⟨x, ⟨hax, _⟩, hval⟩ := (V i).exists_cut_point ha0 (le_trans hab hb1) ht0 htle1
      let x' := min x b_anc
      refine ⟨x', ⟨le_min hax hab, min_le_right _ _⟩, ?_⟩
      by_cases hxle : x ≤ b_anc
      · simp [x', min_eq_left hxle, hval]
      · have hgt : b_anc < x := lt_of_not_ge hxle
        simp only [x', min_eq_right hgt.le]
        apply le_antisymm _ htle
        rw [← hval]
        exact (V i).val_mono (Set.Icc_subset_Icc_right hgt.le)
  refine ⟨?_, ?_⟩
  · have hmark : ∀ i : Buyer,
        ∃ x ∈ Set.Icc a_anc b_anc, (V i).val (Set.Icc a_anc x) = K_tax * D_hat i :=
      fun i => hcut_in_parent i (mul_nonneg hK (hD_nn i)) (hD_fit i)
    let mark : Buyer → ℝ := fun i => (hmark i).choose
    have hmark_spec : ∀ i : Buyer,
        mark i ∈ Set.Icc a_anc b_anc ∧ (V i).val (Set.Icc a_anc (mark i)) = K_tax * D_hat i :=
      fun i => (hmark i).choose_spec
    obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ mark Finset.univ_nonempty
    refine ⟨mark u₀, u₀, (hmark_spec u₀).1.1, (hmark_spec u₀).1.2, ?_, (hmark_spec u₀).2⟩
    intro i
    rw [← (hmark_spec i).2]
    exact (V i).val_mono (Set.Icc_subset_Icc_right (hu₀_max i (Finset.mem_univ i)))
  · intro selectedClass z C_3 hC3 hz_fit x₀ u₀ hax₀ hx₀b hcov₀ heq₀ hu₀_mem hhalf
    have hne_sel : selectedClass.Nonempty := ⟨u₀, hu₀_mem⟩
    have hz_mark : ∀ i : Buyer,
        ∃ y ∈ Set.Icc a_anc b_anc,
          (i ∈ selectedClass → (V i).val (Set.Icc a_anc y) = K_tax * |z i|) := by
      intro i
      by_cases hi : i ∈ selectedClass
      · obtain ⟨y, hy_mem, hy_val⟩ :=
          hcut_in_parent i (mul_nonneg hK (abs_nonneg _)) (hz_fit i hi)
        exact ⟨y, hy_mem, fun _ => hy_val⟩
      · exact ⟨a_anc, ⟨le_rfl, hab⟩, fun h => False.elim (hi h)⟩
    let ymark : Buyer → ℝ := fun i => (hz_mark i).choose
    have hymark_spec : ∀ i ∈ selectedClass,
        ymark i ∈ Set.Icc a_anc b_anc ∧ (V i).val (Set.Icc a_anc (ymark i)) = K_tax * |z i| :=
      fun i hi => ⟨(hz_mark i).choose_spec.1, (hz_mark i).choose_spec.2 hi⟩
    obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := Finset.exists_max_image selectedClass ymark hne_sel
    by_cases hext : ymark u₁ ≤ x₀
    · refine ⟨x₀, u₀, hax₀, hx₀b, hu₀_mem, hcov₀, ?_, ?_⟩
      · intro i hi
        rw [← (hymark_spec i hi).2]
        exact (V i).val_mono (Set.Icc_subset_Icc_right ((hu₁_max i hi).trans hext))
      · rw [heq₀]
        have h1 : K_tax * D_hat u₀ ≤ 2 * K_tax * |z u₀| := by nlinarith
        have h2 : 2 * K_tax * |z u₀| ≤ C_3 * K_tax * |z u₀| := by
          have hKz : 0 ≤ K_tax * |z u₀| := mul_nonneg hK (abs_nonneg _)
          nlinarith
        linarith
    · have hx₀_lt : x₀ < ymark u₁ := lt_of_not_ge hext
      refine ⟨ymark u₁, u₁, (hymark_spec u₁ hu₁_mem).1.1, (hymark_spec u₁ hu₁_mem).1.2,
        hu₁_mem, ?_, ?_, ?_⟩
      · intro i
        exact (hcov₀ i).trans ((V i).val_mono (Set.Icc_subset_Icc_right hx₀_lt.le))
      · intro i hi
        rw [← (hymark_spec i hi).2]
        exact (V i).val_mono (Set.Icc_subset_Icc_right (hu₁_max i hi))
      · rw [(hymark_spec u₁ hu₁_mem).2]
        have hKz : 0 ≤ K_tax * |z u₁| := mul_nonneg hK (abs_nonneg _)
        nlinarith

/-- **Rebalancing Common-Part `R_i / k` Cancellation** (Section F.5, lines 2842–2846):
When the boundary adjustment distributes the anchor withdrawal at net cost
`R_i / k + err l` per affected title `l` with `|err l| ≤ C_reb * θ * (c_i + R_i)`,
the common part `R_i / k` cancels in every comparison between titles `l₁` and `l₂`,
changing their difference by at most `2 * C_reb * θ * (c_i + R_i)`. -/
theorem rebalancing_common_part_cancels {Title : Type*}
    (score netCost : Title → ℝ) (R_i k ε_reb : ℝ)
    (hcost : ∀ l : Title, |netCost l - R_i / k| ≤ ε_reb) (l₁ l₂ : Title) :
    ((score l₁ - netCost l₁) - (score l₂ - netCost l₂)) - (score l₁ - score l₂) =
      (netCost l₂ - R_i / k) - (netCost l₁ - R_i / k) ∧
    |((score l₁ - netCost l₁) - (score l₂ - netCost l₂)) - (score l₁ - score l₂)| ≤
      2 * ε_reb := by
  have h1 := abs_le.mp (hcost l₁)
  have h2 := abs_le.mp (hcost l₂)
  refine ⟨by ring, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- If some positive row `i₀` fails the significance test (`E_{i₀} / B_{i₀} < e_*`), the physical
share range across positive rows is at most `ω`, and `ω ≤ e_*`, then every positive row `i` has
`E_i / B_i ≤ 2 * e_*` (Section F.5, line 2885). -/
lemma small_tail_share_le_two_e_star {Buyer : Type*}
    {E B : Buyer → ℝ} {e_star ω : ℝ} (hω : ω ≤ e_star)
    {i₀ : Buyer} (hBi₀ : 0 < B i₀) (hsmall₀ : E i₀ / B i₀ < e_star)
    (hrange : ∀ i j : Buyer, 0 < B i → 0 < B j → |E i / B i - E j / B j| ≤ ω)
    {i : Buyer} (hBi : 0 < B i) :
    E i / B i ≤ 2 * e_star := by
  have h := (abs_le.mp (hrange i i₀ hBi hBi₀)).2
  linarith

/-- **Equation (F.3) Funded-Signal Lower Bound** (Section F.5, lines 2887–2893, Eq. (F.3)):
In an attaining positive row `u` (`B_u = E_u + c_u + R_u > 0`) with `E_u / B_u ≤ 2 * e_*`,
`R_u ≤ C_3 * K_tax * g * B_u`, `c_0 = c_u / B_u`, and funded signal `g ≥ t * c_0`
(`0 < t`, `0 ≤ C_3`, `0 ≤ K_tax`), we have
`1 - 2 * e_* ≤ c_0 + C_3 * K_tax * g` and `g ≥ (1 - 2 * e_*) / (t⁻¹ + C_3 * K_tax)`. -/
theorem funded_signal_lower_bound_eq_F3
    {E_u c_u R_u B_u e_star C_3 K_tax g t : ℝ}
    (hBu_eq : B_u = E_u + c_u + R_u) (hBu_pos : 0 < B_u)
    (hE_share : E_u / B_u ≤ 2 * e_star)
    (hR_ub : R_u ≤ C_3 * K_tax * g * B_u)
    (ht_pos : 0 < t) (hC3 : 0 ≤ C_3) (hK : 0 ≤ K_tax)
    (hfunded : t * (c_u / B_u) ≤ g) :
    let c_0 := c_u / B_u
    1 - 2 * e_star ≤ c_0 + C_3 * K_tax * g ∧
    (1 - 2 * e_star) / (t⁻¹ + C_3 * K_tax) ≤ g := by
  intro c_0
  have hsum_shares : E_u / B_u + c_0 + R_u / B_u = 1 := by
    dsimp [c_0]
    field_simp [hBu_pos.ne']
    linarith
  have hR_share : R_u / B_u ≤ C_3 * K_tax * g :=
    (div_le_iff₀ hBu_pos).mpr hR_ub
  have hineq1 : 1 - 2 * e_star ≤ c_0 + C_3 * K_tax * g := by linarith
  have hc0_le : c_0 ≤ t⁻¹ * g := by
    have h1 : c_0 ≤ g / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    rwa [div_eq_inv_mul] at h1
  have hden_pos : 0 < t⁻¹ + C_3 * K_tax :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr ht_pos) (mul_nonneg hC3 hK)
  have hmul_g : 1 - 2 * e_star ≤ g * (t⁻¹ + C_3 * K_tax) := by
    calc
      1 - 2 * e_star ≤ t⁻¹ * g + C_3 * K_tax * g := by linarith
      _ = g * (t⁻¹ + C_3 * K_tax) := by ring
  exact ⟨hineq1, (div_le_iff₀ hden_pos).mpr hmul_g⟩

/-- **Equation (F.4) Calibrated-Reserve Bounds** (Section F.5, lines 2905–2914, Eq. (F.4)):
When the small-tail condition `E_i / B_i ≤ 2 * e_*` (`0 ≤ e_* ≤ 1 / 4`) and share-range bounds
`≤ ω` hold across all positive rows (`B_i = E_i + c_i + R_i > 0`), and *either* the anchor is
empty (`∀ i, R_i = 0 ∧ D̂_i = 0`) *or* the attaining signal `g` in positive row `u` is unfunded
(`g ≤ t * (c_u / B_u)` with `R_u ≤ C_3 * K_tax * g * B_u`, `∀ i, K_tax * D̂_i ≤ R_i`), then under
`ω ≤ min (1 / 4) t / (4 * (1 + C_3 * K_tax * t))` (`0 < t`, `1 ≤ K_tax`, `0 ≤ C_3`), every
positive row `i` satisfies:
* `0 < c_i`,
* `D̂_i / c_i ≤ (2 * C_3 + 1) * t` (`= O(t)`), and
* `E_i / c_i ≤ 8 * e_* * (1 + C_3 * K_tax * t)` (`= O(e_* (1 + C_3 K_tax t))`). -/
theorem calibrated_reserve_bounds_eq_F4 {Buyer : Type*}
    {E c R B D_hat : Buyer → ℝ}
    {e_star C_3 K_tax t ω : ℝ}
    (he0 : 0 ≤ e_star) (he_ub : e_star ≤ (1 : ℝ) / 4)
    (hC3 : 0 ≤ C_3) (hK1 : 1 ≤ K_tax) (ht_pos : 0 < t)
    (hB_eq : ∀ i : Buyer, B i = E i + c i + R i)
    (_hnn : ∀ i : Buyer, 0 ≤ E i ∧ 0 ≤ c i ∧ 0 ≤ R i ∧ 0 ≤ D_hat i)
    (hE_small : ∀ i : Buyer, 0 < B i → E i / B i ≤ 2 * e_star)
    (hc_range : ∀ i j : Buyer, 0 < B i → 0 < B j → |c i / B i - c j / B j| ≤ ω)
    (hR_range : ∀ i j : Buyer, 0 < B i → 0 < B j → |R i / B i - R j / B j| ≤ ω)
    (hω_nn : 0 ≤ ω)
    (hω_ub : ω ≤ min ((1 : ℝ) / 4) t / (4 * (1 + C_3 * K_tax * t)))
    (hbranch :
      (∀ i : Buyer, R i = 0 ∧ D_hat i = 0) ∨
      ∃ (u : Buyer) (g : ℝ),
        0 < B u ∧ 0 ≤ g ∧ g ≤ t * (c u / B u) ∧
        R u ≤ C_3 * K_tax * g * B u ∧
        (∀ i : Buyer, K_tax * D_hat i ≤ R i)) :
    ∀ i : Buyer, 0 < B i →
      0 < c i ∧
      D_hat i / c i ≤ (2 * C_3 + 1) * t ∧
      E i / c i ≤ 8 * e_star * (1 + C_3 * K_tax * t) := by
  intro i hBi
  have hden_fac_ge1 : 1 ≤ 1 + C_3 * K_tax * t := by
    have : 0 ≤ C_3 * K_tax * t := mul_nonneg (mul_nonneg hC3 (by linarith)) ht_pos.le
    linarith
  have hden_fac_pos : 0 < 1 + C_3 * K_tax * t := by linarith
  have h4den_pos : 0 < 4 * (1 + C_3 * K_tax * t) := by positivity
  rcases hbranch with hempty | ⟨u, g, hBu, _, hg_unfunded, hRu_ub, hanchor_cov⟩
  · have hRi0 : R i = 0 := (hempty i).1
    have hDi0 : D_hat i = 0 := (hempty i).2
    have hsum : E i / B i + c i / B i = 1 := by
      have hBeq := hB_eq i
      rw [hRi0] at hBeq
      field_simp [hBi.ne']
      linarith
    have hEi_sh := hE_small i hBi
    have hci_sh : (1 : ℝ) / 2 ≤ c i / B i := by linarith
    have hci_pos : 0 < c i := by
      have : (1 : ℝ) / 2 * B i ≤ c i := (le_div_iff₀ hBi).mp hci_sh
      linarith
    refine ⟨hci_pos, ?_, ?_⟩
    · rw [hDi0, zero_div]
      positivity
    · have hEc : E i / c i = (E i / B i) / (c i / B i) :=
        (div_div_div_cancel_right₀ hBi.ne' (E i) (c i)).symm
      rw [hEc]
      have h1 : (E i / B i) / (c i / B i) ≤ (2 * e_star) / ((1 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hEi_sh (by norm_num) hci_sh
      have h2 : (2 * e_star) / ((1 : ℝ) / 2) = 4 * e_star := by ring
      rw [h2] at h1
      have h3 : 4 * e_star ≤ 8 * e_star * (1 + C_3 * K_tax * t) := by
        nlinarith
      exact h1.trans h3
  · let c_0 := c u / B u
    have hsum_u : E u / B u + c_0 + R u / B u = 1 := by
      dsimp [c_0]
      have hBeq := hB_eq u
      field_simp [hBu.ne']
      linarith
    have hEu_sh := hE_small u hBu
    have hRu_sh : R u / B u ≤ C_3 * K_tax * t * c_0 := by
      have h1 : R u / B u ≤ C_3 * K_tax * g := (div_le_iff₀ hBu).mpr hRu_ub
      have hCK : 0 ≤ C_3 * K_tax := mul_nonneg hC3 (by linarith)
      have h2 : C_3 * K_tax * g ≤ C_3 * K_tax * (t * c_0) :=
        mul_le_mul_of_nonneg_left hg_unfunded hCK
      linarith
    have hc0_lb : (1 - 2 * e_star) / (1 + C_3 * K_tax * t) ≤ c_0 := by
      refine (div_le_iff₀ hden_fac_pos).mpr ?_
      nlinarith
    have hc0_lb_clean : ((1 : ℝ) / 2) / (1 + C_3 * K_tax * t) ≤ c_0 :=
      le_trans (div_le_div_of_nonneg_right (by linarith) hden_fac_pos.le) hc0_lb
    have hω_le_quarter : ω ≤ ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) := by
      have h1 : min ((1 : ℝ) / 4) t ≤ (1 : ℝ) / 4 := min_le_left _ _
      have h2 : min ((1 : ℝ) / 4) t / (4 * (1 + C_3 * K_tax * t)) ≤
          ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) := by
        have hrew : ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) =
            (1 : ℝ) / (4 * (1 + C_3 * K_tax * t)) := by
          field_simp [hden_fac_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) h4den_pos.le
      exact hω_ub.trans h2
    have hω_le_t : ω ≤ t * (((1 : ℝ) / 4) / (1 + C_3 * K_tax * t)) := by
      have h1 : min ((1 : ℝ) / 4) t ≤ t := min_le_right _ _
      have hrew : t * (((1 : ℝ) / 4) / (1 + C_3 * K_tax * t)) =
          t / (4 * (1 + C_3 * K_tax * t)) := by
        field_simp [hden_fac_pos.ne']
      rw [hrew]
      exact hω_ub.trans (div_le_div_of_nonneg_right h1 h4den_pos.le)
    have hci_diff := abs_le.mp (hc_range i u hBi hBu)
    have hci_sh_lb : ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) ≤ c i / B i := by
      have : c_0 - ω ≤ c i / B i := by linarith [hci_diff.1]
      have hsub : ((1 : ℝ) / 2) / (1 + C_3 * K_tax * t) -
          ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) =
          ((1 : ℝ) / 4) / (1 + C_3 * K_tax * t) := by ring
      linarith
    have hci_sh_pos : 0 < c i / B i :=
      lt_of_lt_of_le (div_pos (by norm_num) hden_fac_pos) hci_sh_lb
    have hci_pos : 0 < c i := by
      have := mul_pos hci_sh_pos hBi
      rwa [div_mul_cancel₀ _ hBi.ne'] at this
    have hc0_le_2ci : c_0 ≤ 2 * (c i / B i) := by
      have : c_0 ≤ c i / B i + ω := by linarith [hci_diff.2]
      linarith
    have hRi_diff := (abs_le.mp (hR_range i u hBi hBu)).2
    have hRi_sh_ub : R i / B i ≤ C_3 * K_tax * t * c_0 + ω := by linarith
    have hDi_sh_ub : D_hat i / B i ≤ (2 * C_3 + 1) * t * (c i / B i) := by
      have hcov_i : K_tax * (D_hat i / B i) ≤ R i / B i := by
        have h1 := (div_le_div_iff_of_pos_right hBi).mpr (hanchor_cov i)
        rwa [mul_div_assoc] at h1
      have hK_pos : 0 < K_tax := lt_of_lt_of_le zero_lt_one hK1
      have h1 : D_hat i / B i ≤ (C_3 * K_tax * t * c_0 + ω) / K_tax := by
        refine (le_div_iff₀ hK_pos).mpr ?_
        linarith
      have h2 : (C_3 * K_tax * t * c_0 + ω) / K_tax = C_3 * t * c_0 + ω / K_tax := by
        field_simp [hK_pos.ne']
      rw [h2] at h1
      have hω_div_K : ω / K_tax ≤ ω := div_le_self hω_nn hK1
      have hω_le_t_ci : ω ≤ t * (c i / B i) :=
        hω_le_t.trans (mul_le_mul_of_nonneg_left hci_sh_lb ht_pos.le)
      have hCt : C_3 * t * c_0 ≤ 2 * C_3 * t * (c i / B i) := by
        have hCt_nn : 0 ≤ C_3 * t := mul_nonneg hC3 ht_pos.le
        have := mul_le_mul_of_nonneg_left hc0_le_2ci hCt_nn
        linarith
      linarith
    refine ⟨hci_pos, ?_, ?_⟩
    · have hDc : D_hat i / c i = (D_hat i / B i) / (c i / B i) :=
        (div_div_div_cancel_right₀ hBi.ne' (D_hat i) (c i)).symm
      rw [hDc]
      exact (div_le_iff₀ hci_sh_pos).mpr hDi_sh_ub
    · have hEc : E i / c i = (E i / B i) / (c i / B i) :=
        (div_div_div_cancel_right₀ hBi.ne' (E i) (c i)).symm
      rw [hEc]
      have hEi_sh := hE_small i hBi
      have h1 : (E i / B i) / (c i / B i) ≤
          (2 * e_star) / (((1 : ℝ) / 4) / (1 + C_3 * K_tax * t)) :=
        div_le_div₀ (by positivity) hEi_sh (div_pos (by norm_num) hden_fac_pos) hci_sh_lb
      have h2 : (2 * e_star) / (((1 : ℝ) / 4) / (1 + C_3 * K_tax * t)) =
          8 * e_star * (1 + C_3 * K_tax * t) := by
        field_simp [hden_fac_pos.ne']
        ring
      rwa [h2] at h1

/-! ### Calibrated-Reserve Subsidy Affordability `< 1 / 4` Across All Three Stock Branches -/

private lemma forcingLoss_mono
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} {hM_ne : G.perfectMatchings.Nonempty}
    {A : Buyer → Title → ℝ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) {i : Buyer} {l : Title}
    (hloss : G.HasForcingLossAtLeast hM_ne A h₂ i l) :
    G.HasForcingLossAtLeast hM_ne A h₁ i l := by
  intro M' hM'
  have h := hloss M' hM'
  linarith

/-- Row-gap minus summed-shortfall forcing-loss criterion (Section F.5, line 2930):
if `M₀ ∈ G.perfectMatchings` and `(i, l)` has row gap `gap ≤ A_C i (M₀ i) - A_C i l`, then
every perfect matching through `(i, l)` trails `M₀` (and hence `G.maxMatchingScore`) by at least
`gap - ∑ u, G.rowShortfall A_C M₀ u`. -/
theorem hasForcingLossAtLeast_of_row_gap_sub_sum_shortfall
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hM_ne : G.perfectMatchings.Nonempty)
    (A_C : Buyer → Title → ℝ) {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    {i : Buyer} {l : Title} {gap : ℝ}
    (hgap : gap ≤ A_C i (M₀ i) - A_C i l) :
    G.HasForcingLossAtLeast hM_ne A_C
      (gap - ∑ u : Buyer, G.rowShortfall A_C M₀ u) i l := by
  intro M' hM'
  obtain ⟨hM'_pm, hM'_eq⟩ := G.mem_matchingsThrough.mp hM'
  have hM₀_edges := G.mem_perfectMatchings.mp hM₀
  have hM'_edges := G.mem_perfectMatchings.mp hM'_pm
  have hM₀_le_max : matchingScore A_C M₀ ≤ G.maxMatchingScore hM_ne A_C :=
    G.matchingScore_le_maxMatchingScore hM_ne A_C hM₀
  have hdiff : matchingScore A_C M' - matchingScore A_C M₀ =
      (A_C i (M' i) - A_C i (M₀ i)) +
        ∑ u ∈ Finset.univ.erase i, (A_C u (M' u) - A_C u (M₀ u)) := by
    unfold matchingScore
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ (fun u => A_C u (M' u) - A_C u (M₀ u)) (Finset.mem_univ i)]
  have herase_le :
      ∑ u ∈ Finset.univ.erase i, (A_C u (M' u) - A_C u (M₀ u)) ≤
        ∑ u : Buyer, G.rowShortfall A_C M₀ u := by
    refine (Finset.sum_le_sum fun u _ => G.sub_le_rowShortfall A_C M₀ (hM'_edges u)).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun u =>
      G.rowShortfall_nonneg_of_mem A_C (hM₀_edges u)
  rw [hM'_eq] at hdiff
  linarith

/-- **Comparable-Stock Calibrated-Reserve Subsidy Affordability `< 1 / 4`**
(Section F.5, lines 2918–2920):
On the restored `C`-unit table `A_C`, if designated edges `D ⊆ G.edges` have forcing loss at
least `h = η / (1000 * k^2)` (`0 < η ≤ 1`) and the trial matching `M₀ ∈ G.perfectMatchings` has
per-row shortfall at most `N^{-14} / k` (`N = 1000 * k`, so summed shortfall `≤ N^{-14}`), then
applying `G.raisedTable_minSubsidy_properties` yields supporting subsidies on `A_C` with slack
`≥ h / k` on every `(i, l) ∈ D` and total subsidy `< 1 / 4`. -/
theorem comparable_stock_calibrated_affordability
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (A_C : Buyer → Title → ℝ)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hshort : ∀ i : Buyer,
      G.rowShortfall A_C M₀ i ≤
        (1000 * (Fintype.card Buyer : ℝ)) ^ (-14 : ℤ) / (Fintype.card Buyer : ℝ))
    (hloss : ∀ i l, (i, l) ∈ D →
      G.HasForcingLossAtLeast ⟨M₀, hM₀⟩ A_C
        (η / (1000 * (Fintype.card Buyer : ℝ) ^ 2)) i l) :
    let k : ℝ := (Fintype.card Buyer : ℝ)
    let h : ℝ := η / (1000 * k ^ 2)
    ∃ M ∈ G.perfectMatchings,
      matchingScore A_C M = G.maxMatchingScore ⟨M₀, hM₀⟩ A_C ∧
      (∀ i : Buyer, (i, M i) ∉ D) ∧
      G.IsSupportingSubsidy A_C M (G.minSubsidy (raisedTable A_C D h) M) ∧
      (∀ i l, (i, l) ∈ D →
        h / k ≤ supportSlack A_C M (G.minSubsidy (raisedTable A_C D h) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable A_C D h) M l < (1 : ℝ) / 4 := by
  intro k h
  have hM_ne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀⟩
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos (α := Buyer))
  have hk1 : 1 ≤ k := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := Buyer)))
  let N : ℝ := 1000 * k
  have hN_ge : (1000 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have ht0 : 0 ≤ N ^ (-14 : ℤ) / k := div_nonneg (zpow_nonneg hN_pos.le (-14)) hk_pos.le
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A_C
  obtain ⟨hnotD, _, hsupp, hslack, hsum_sq, _⟩ :=
    G.raisedTable_minSubsidy_properties hM_ne A_C hM₀ hM hopt ht0 hshort hh_pos hD hloss
  refine ⟨M, hM, hopt, hnotD, hsupp, hslack, lt_of_le_of_lt hsum_sq ?_⟩
  have hsimp : k ^ 2 * (N ^ (-14 : ℤ) / k + h / k) = k * N ^ (-14 : ℤ) + k * h := by
    field_simp [hk_pos.ne']
  rw [hsimp]
  have hterm1 : k * N ^ (-14 : ℤ) < (1 : ℝ) / 8 := by
    have hz : N ^ (-14 : ℤ) * N ^ 14 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hN_pos.ne']
      norm_num
    have hmul : (k * N ^ (-14 : ℤ)) * N ^ 14 < ((1 : ℝ) / 8) * N ^ 14 := by
      have hlhs : (k * N ^ (-14 : ℤ)) * N ^ 14 = k := by
        calc (k * N ^ (-14 : ℤ)) * N ^ 14 = k * (N ^ (-14 : ℤ) * N ^ 14) := by ring
          _ = k := by rw [hz, mul_one]
      rw [hlhs]
      have hpow : N ^ 1 ≤ N ^ 14 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (by omega)
      simp only [pow_one] at hpow
      have h8k : 8 * k < N := by dsimp [N]; linarith
      linarith
    exact lt_of_mul_lt_mul_right hmul (pow_nonneg hN_pos.le 14)
  have hterm2 : k * h < (1 : ℝ) / 8 := by
    have heq : k * h = η / (1000 * k) := by
      dsimp [h]
      field_simp [hk_pos.ne']
    rw [heq]
    have h1 : η / (1000 * k) ≤ 1 / 1000 := by
      refine (div_le_iff₀ (by positivity)).mpr ?_
      linarith
    linarith
  linarith

/-- **Neutral Fine-Stock Calibrated-Reserve Subsidy Affordability `< 1 / 4`**
(Section F.5, lines 2922–2930):
With `α = fineThresholdAlpha q k` (`0 < q ≤ 1`), if every nominated wrong-bit edge `(i, l) ∈ D`
(`D ⊆ G.edges`) trails `M₀ i` on `A_C` by at least `(3 / 4) * α` and `M₀` has per-row shortfall
at most `α / (4 * k)` (so summed shortfall `≤ α / 4` and forcing loss `≥ α / 2`), then
`G.raisedTable_minSubsidy_properties` produces supporting subsidies on `A_C` with slack
`≥ α / (2 * k)` on every `(i, l) ∈ D` and total subsidy `< 1 / 4`. -/
theorem neutral_fine_stock_calibrated_affordability
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (A_C : Buyer → Title → ℝ)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    {q : ℝ} (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hshort : ∀ i : Buyer,
      G.rowShortfall A_C M₀ i ≤
        fineThresholdAlpha q (Fintype.card Buyer) / (4 * (Fintype.card Buyer : ℝ)))
    (hrow_gap : ∀ i l, (i, l) ∈ D →
      (3 / 4 : ℝ) * fineThresholdAlpha q (Fintype.card Buyer) ≤ A_C i (M₀ i) - A_C i l) :
    let k_nat := Fintype.card Buyer
    let k : ℝ := (k_nat : ℝ)
    let α : ℝ := fineThresholdAlpha q k_nat
    let h : ℝ := α / 2
    ∃ M ∈ G.perfectMatchings,
      matchingScore A_C M = G.maxMatchingScore ⟨M₀, hM₀⟩ A_C ∧
      (∀ i : Buyer, (i, M i) ∉ D) ∧
      G.IsSupportingSubsidy A_C M (G.minSubsidy (raisedTable A_C D h) M) ∧
      (∀ i l, (i, l) ∈ D →
        h / k ≤ supportSlack A_C M (G.minSubsidy (raisedTable A_C D h) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable A_C D h) M l < (1 : ℝ) / 4 := by
  intro k_nat k α h
  have hM_ne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀⟩
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos (α := Buyer))
  have hα_pos : 0 < α := fineThresholdAlpha_pos hq_pos k_nat
  have hh_pos : 0 < h := half_pos hα_pos
  have hsum_short : ∑ u : Buyer, G.rowShortfall A_C M₀ u ≤ α / 4 := by
    calc
      ∑ u : Buyer, G.rowShortfall A_C M₀ u
        ≤ ∑ _u : Buyer, (α / (4 * k)) := Finset.sum_le_sum fun u _ => hshort u
      _ = k * (α / (4 * k)) := by simp [k, k_nat]
      _ = α / 4 := by field_simp [hk_pos.ne']
  have hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A_C h i l := by
    intro i l hil
    refine forcingLoss_mono (h₂ := (3 / 4 : ℝ) * α - ∑ u : Buyer, G.rowShortfall A_C M₀ u)
      (by dsimp [h]; linarith) ?_
    exact hasForcingLossAtLeast_of_row_gap_sub_sum_shortfall hM_ne A_C hM₀ (hrow_gap i l hil)
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A_C
  have ht0 : 0 ≤ α / (4 * k) := by positivity
  obtain ⟨hnotD, _, hsupp, hslack, hsum_sq, _⟩ :=
    G.raisedTable_minSubsidy_properties hM_ne A_C hM₀ hM hopt ht0 hshort hh_pos hD hloss
  refine ⟨M, hM, hopt, hnotD, hsupp, hslack, lt_of_le_of_lt hsum_sq ?_⟩
  have hsimp : k ^ 2 * (α / (4 * k) + h / k) = (3 / 4 : ℝ) * k * α := by
    dsimp [h]
    field_simp [hk_pos.ne']
    ring
  rw [hsimp]
  have hk_div : k / (k + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hprod : (3 / 4 : ℝ) * k * α ≤ q / 40 := by
    have heq : (3 / 4 : ℝ) * k * α = (q / 40) * (k / (k + 1)) := by
      dsimp [α, fineThresholdAlpha, k]
      field_simp [(by positivity : (0 : ℝ) < k + 1).ne']
      ring
    rw [heq]
    nlinarith
  linarith

/-- Nonneutral cycle conversion fee `u_fee = e / N^6` (`N = 1000 k`, Section F.4, line 2710). -/
noncomputable def nonneutralCycleFee (e : ℝ) (k : ℕ) : ℝ :=
  e / (1000 * (k : ℝ)) ^ 6

/-- Nonneutral cycle incoming gap requirement `h_D = u_fee / N^8` (Section F.4, line 2720). -/
noncomputable def nonneutralCycleGap (e : ℝ) (k : ℕ) : ℝ :=
  nonneutralCycleFee e k / (1000 * (k : ℝ)) ^ 8

/-- Under the calibrated-reserve bound `D_i / c_i ≤ (2 * C_3 + 1) * t` of Eq. (F.4), whenever
`(2 * C_3 + 1) * t < u_fee / N^{C_2}`, neither the low-window conversion probe nor the high-window
nomination probe can have failed (`D_i / c_i ≥ u_fee / N^{C_2}` is impossible, Section F.5, line 2928). -/
lemma nonneutral_probes_pass_of_calibrated_bound
    {D_i c_i C_3 t u_fee N : ℝ} {C_2 : ℕ}
    (hcal : D_i / c_i ≤ (2 * C_3 + 1) * t)
    (hsmall : (2 * C_3 + 1) * t < u_fee / N ^ C_2) :
    ¬ (u_fee / N ^ C_2 ≤ D_i / c_i) :=
  not_le_of_gt (lt_of_le_of_lt hcal hsmall)

/-- **Nonneutral Fine-Cycle Calibrated-Reserve Subsidy Affordability `< 1 / 4`**
(Section F.5, lines 2928–2930):
With `h_D = nonneutralCycleGap e k` (`0 < e ≤ 1`), if every nominated cycle edge `(i, l) ∈ D`
(`D ⊆ G.edges`) has verified row gap `≥ h_D` under `M₀` and `M₀` has per-row shortfall at most
`h_D / (4 * k)` (so summed shortfall `≤ h_D / 4` and forcing loss `≥ (3 / 4) * h_D`), then
`G.raisedTable_minSubsidy_properties` produces supporting subsidies on `A_C` with slack
`≥ (3 / 4) * h_D / k` on every `(i, l) ∈ D` and total subsidy `< 1 / 4`. -/
theorem nonneutral_fine_cycle_calibrated_affordability
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (A_C : Buyer → Title → ℝ)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    {e : ℝ} (he_pos : 0 < e) (he_le1 : e ≤ 1)
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hshort : ∀ i : Buyer,
      G.rowShortfall A_C M₀ i ≤
        nonneutralCycleGap e (Fintype.card Buyer) / (4 * (Fintype.card Buyer : ℝ)))
    (hrow_gap : ∀ i l, (i, l) ∈ D →
      nonneutralCycleGap e (Fintype.card Buyer) ≤ A_C i (M₀ i) - A_C i l) :
    let k_nat := Fintype.card Buyer
    let k : ℝ := (k_nat : ℝ)
    let h_D : ℝ := nonneutralCycleGap e k_nat
    let h : ℝ := (3 / 4 : ℝ) * h_D
    ∃ M ∈ G.perfectMatchings,
      matchingScore A_C M = G.maxMatchingScore ⟨M₀, hM₀⟩ A_C ∧
      (∀ i : Buyer, (i, M i) ∉ D) ∧
      G.IsSupportingSubsidy A_C M (G.minSubsidy (raisedTable A_C D h) M) ∧
      (∀ i l, (i, l) ∈ D →
        h / k ≤ supportSlack A_C M (G.minSubsidy (raisedTable A_C D h) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable A_C D h) M l < (1 : ℝ) / 4 := by
  intro k_nat k h_D h
  have hM_ne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀⟩
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos (α := Buyer))
  have hk1 : 1 ≤ k := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := Buyer)))
  let N : ℝ := 1000 * k
  have hN_ge : (1000 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hhD_pos : 0 < h_D := by
    dsimp [h_D, nonneutralCycleGap, nonneutralCycleFee, k]
    positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hsum_short : ∑ u : Buyer, G.rowShortfall A_C M₀ u ≤ h_D / 4 := by
    calc
      ∑ u : Buyer, G.rowShortfall A_C M₀ u
        ≤ ∑ _u : Buyer, (h_D / (4 * k)) := Finset.sum_le_sum fun u _ => hshort u
      _ = k * (h_D / (4 * k)) := by simp [k, k_nat]
      _ = h_D / 4 := by field_simp [hk_pos.ne']
  have hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast hM_ne A_C h i l := by
    intro i l hil
    refine forcingLoss_mono (h₂ := h_D - ∑ u : Buyer, G.rowShortfall A_C M₀ u)
      (by dsimp [h]; linarith) ?_
    exact hasForcingLossAtLeast_of_row_gap_sub_sum_shortfall hM_ne A_C hM₀ (hrow_gap i l hil)
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A_C
  have ht0 : 0 ≤ h_D / (4 * k) := by positivity
  obtain ⟨hnotD, _, hsupp, hslack, hsum_sq, _⟩ :=
    G.raisedTable_minSubsidy_properties hM_ne A_C hM₀ hM hopt ht0 hshort hh_pos hD hloss
  refine ⟨M, hM, hopt, hnotD, hsupp, hslack, lt_of_le_of_lt hsum_sq ?_⟩
  have hsimp : k ^ 2 * (h_D / (4 * k) + h / k) = k * h_D := by
    dsimp [h]
    field_simp [hk_pos.ne']
    ring
  rw [hsimp]
  have hhD_eq : h_D = e / N ^ 14 := by
    dsimp [h_D, nonneutralCycleGap, nonneutralCycleFee, N, k]
    rw [div_div, ← pow_add]
  rw [hhD_eq]
  have hpow : N ^ 1 ≤ N ^ 14 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (by omega)
  simp only [pow_one] at hpow
  have hmul : (k * (e / N ^ 14)) * N ^ 14 < ((1 : ℝ) / 4) * N ^ 14 := by
    have hlhs : (k * (e / N ^ 14)) * N ^ 14 = k * e := by
      field_simp [hN_pos.ne']
    rw [hlhs]
    have hke : k * e ≤ k := mul_le_of_le_one_right hk_pos.le he_le1
    have h4k : 4 * k < N := by dsimp [N]; linarith
    linarith
  exact lt_of_mul_lt_mul_right hmul (pow_nonneg hN_pos.le 14)

/-! ### Section E.4 / Section F.5: All Three One-Piece Placement Bank Guarantees -/

/-- Precision unit `x = (1000 * k)^{-L}` from Section G.4 (line 3087) satisfies `0 < x` and
`4 * 10^6 * k * x^2 ≤ 1` (and `x ≤ 1 / 10^6`) whenever `1 ≤ k` and `2 ≤ L` (line 2950). -/
lemma g4_precision_unit_bounds {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) :
    let N : ℝ := 1000 * (k : ℝ)
    let x : ℝ := (N ^ L)⁻¹
    0 < x ∧ x ≤ 1 / (10 ^ 6 : ℝ) ∧ 4 * (10 ^ 6 : ℝ) * (k : ℝ) * x ^ 2 ≤ 1 := by
  intro N x
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN_ge : (1000 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hx_pos : 0 < x := inv_pos.mpr (pow_pos hN_pos L)
  have hNL_ge : N ^ 2 ≤ N ^ L := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hL
  have hN2_ge : (10 ^ 6 : ℝ) * (k : ℝ) ^ 2 = N ^ 2 := by dsimp [N]; ring
  have hx_le_N2 : x ≤ (N ^ 2)⁻¹ := inv_anti₀ (pow_pos hN_pos 2) hNL_ge
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hx_le_106 : x ≤ 1 / (10 ^ 6 : ℝ) := by
    refine hx_le_N2.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [← hN2_ge]
    nlinarith
  refine ⟨hx_pos, hx_le_106, ?_⟩
  have hx2_le : x ^ 2 ≤ (N ^ 2)⁻¹ ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le_N2 2
  have hprod : 4 * (10 ^ 6 : ℝ) * (k : ℝ) * ((N ^ 2)⁻¹ ^ 2) ≤ 1 := by
    have hpos_den : 0 < (N ^ 2) ^ 2 := by positivity
    rw [inv_pow]
    have hrew : 4 * (10 ^ 6 : ℝ) * (k : ℝ) * ((N ^ 2) ^ 2)⁻¹ =
        (4 * (10 ^ 6 : ℝ) * (k : ℝ)) / ((N ^ 2) ^ 2) := by ring
    rw [hrew, div_le_one hpos_den, ← hN2_ge]
    have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
    nlinarith
  exact (mul_le_mul_of_nonneg_left hx2_le (by positivity)).trans hprod

/-- **Section E.4 One-Piece Placement Bank Share, Score, and Backup Guarantees**
(Section F.5, lines 2937–2951):
Under the G.4 fine-parameter schedule `e_out = x^9`, `e_in = x^{10}`, `e_{*,D} = x^{12}`,
`K_tax = (x^{15})⁻¹`, `η = x^{17}`, `ω = x^{44}` with `1 ≤ k`, `0 < x`, and
`4 * 10^6 * k * x^2 ≤ 1`:
1. **Bank share bounds**: `c_i / B_i ≤ (K_tax * e_out)⁻¹ + ω` and `R_i / B_i > 1 / 2` in every
   positive row (`B_i > 0`), given witness row `w` (`B_w > 0`) with `e_out * c_w ≤ p_w`.
2. **Score bounds**: for `z_i = (v_i(P) - v_i(Q)) / B_i` (`|z_i| ≤ p_i / B_i`) and
   `g_0 = 1 / (2 * K_tax)`:
   * `∀ i, 0 < B i → |z_i| ≤ K_tax⁻¹`,
   * at the auxiliary attainer `u` (`B_u > 0`, `R_u = K_tax * p_u`, `|z_u| = p_u / B_u`),
     `g_0 ≤ |z_u|` (strictly `g_0 < |z_u|`), and
   * for every nonpendant positive reader `i` (`p_i ≤ e_in * c_i`), `|z_i| ≤ g_0 / 1000`.
3. **Backup matching error bound**: for `λ = g_0 / (10^4 * k)`, `2 * η ≤ λ / 100`. -/
theorem onePiece_placement_bank_and_score_guarantees {Buyer : Type*}
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx_pos : 0 < x)
    (hx_small : x ≤ 1 / 4000)
    (hx_fit : 4 * (10 ^ 6 : ℝ) * (k : ℝ) * x ^ 2 ≤ 1)
    {E c R B p z : Buyer → ℝ}
    (hB_eq : ∀ i : Buyer, B i = E i + c i + R i)
    (hnn : ∀ i : Buyer, 0 ≤ E i ∧ 0 ≤ c i ∧ 0 ≤ R i ∧ 0 ≤ p i)
    (hE_small : ∀ i : Buyer, 0 < B i → E i / B i ≤ 2 * x ^ 12)
    (hc_range : ∀ i j : Buyer, 0 < B i → 0 < B j → |c i / B i - c j / B j| ≤ x ^ 44)
    (hanchor : ∀ i : Buyer, (x ^ 15)⁻¹ * p i ≤ R i)
    (hz_le : ∀ i : Buyer, 0 < B i → |z i| ≤ p i / B i)
    {w : Buyer} (hBw : 0 < B w) (hw_out : x ^ 9 * c w ≤ p w) :
    let e_out : ℝ := x ^ 9
    let e_in : ℝ := x ^ 10
    let K_tax : ℝ := (x ^ 15)⁻¹
    let η : ℝ := x ^ 17
    let ω : ℝ := x ^ 44
    let g_0 : ℝ := 1 / (2 * K_tax)
    let lam : ℝ := g_0 / (10000 * (k : ℝ))
    (∀ i : Buyer, 0 < B i →
      c i / B i ≤ (K_tax * e_out)⁻¹ + ω ∧ (1 : ℝ) / 2 < R i / B i) ∧
    (∀ i : Buyer, 0 < B i → |z i| ≤ K_tax⁻¹) ∧
    (∀ u : Buyer, 0 < B u → R u = K_tax * p u → |z u| = p u / B u → g_0 ≤ |z u|) ∧
    (∀ i : Buyer, 0 < B i → p i ≤ e_in * c i → |z i| ≤ g_0 / 1000) ∧
    2 * η ≤ lam / 100 := by
  intro e_out e_in K_tax η ω g_0 lam
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_le : x ≤ 1 := by linarith
  have hK_pos : 0 < K_tax := by dsimp [K_tax]; positivity
  have hKe_inv : (K_tax * e_out)⁻¹ = x ^ 6 := by
    dsimp [K_tax, e_out]
    field_simp [hx_ne]
  have hK_inv : K_tax⁻¹ = x ^ 15 := inv_inv (x ^ 15)
  have hg0_eq : g_0 = x ^ 15 / 2 := by
    dsimp [g_0, K_tax]
    field_simp [hx_ne]
  have hRw_le_Bw : R w ≤ B w := by
    have := hB_eq w
    have := hnn w
    linarith
  have hcw_sh : c w / B w ≤ (K_tax * e_out)⁻¹ := by
    have h1 : K_tax * (e_out * c w) ≤ K_tax * p w :=
      mul_le_mul_of_nonneg_left hw_out hK_pos.le
    have h2 : (K_tax * e_out) * c w ≤ B w := by
      calc (K_tax * e_out) * c w = K_tax * (e_out * c w) := by ring
        _ ≤ K_tax * p w := h1
        _ ≤ R w := hanchor w
        _ ≤ B w := hRw_le_Bw
    have hKe_pos : 0 < K_tax * e_out := mul_pos hK_pos (pow_pos hx_pos 9)
    have h3 : c w ≤ (K_tax * e_out)⁻¹ * B w := by
      have := (le_div_iff₀' hKe_pos).mpr h2
      simpa [div_eq_inv_mul] using this
    exact (div_le_iff₀ hBw).mpr h3
  have hshares : ∀ i : Buyer, 0 < B i →
      c i / B i ≤ (K_tax * e_out)⁻¹ + ω ∧ (1 : ℝ) / 2 < R i / B i := by
    intro i hBi
    have hdiff := (abs_le.mp (hc_range i w hBi hBw)).2
    have hci_ub : c i / B i ≤ (K_tax * e_out)⁻¹ + ω := by linarith
    refine ⟨hci_ub, ?_⟩
    have hsum : E i / B i + c i / B i + R i / B i = 1 := by
      have := hB_eq i
      field_simp [hBi.ne']
      linarith
    have hEi_ub := hE_small i hBi
    have hx6_le : x ^ 6 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hx12_le : x ^ 12 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hx44_le : x ^ 44 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hsmall_sum : 2 * x ^ 12 + ((K_tax * e_out)⁻¹ + ω) < (1 : ℝ) / 2 := by
      rw [hKe_inv]
      dsimp [ω]
      linarith
    linarith
  refine ⟨hshares, ?_, ?_, ?_, ?_⟩
  · intro i hBi
    have hRi_le_Bi : R i ≤ B i := by
      have := hB_eq i
      have := hnn i
      linarith
    have hp_le : p i / B i ≤ K_tax⁻¹ := by
      rw [hK_inv]
      have h1 : (x ^ 15)⁻¹ * p i ≤ B i := (hanchor i).trans hRi_le_Bi
      have h2 : p i ≤ x ^ 15 * B i := by
        have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx_pos.le 15)
        have hcancel : x ^ 15 * ((x ^ 15)⁻¹ * p i) = p i := by
          field_simp [hx_ne]
        rwa [hcancel] at this
      exact (div_le_iff₀ hBi).mpr h2
    exact (hz_le i hBi).trans hp_le
  · intro u hBu hRu_eq hzu_eq
    have hRu_half : (1 : ℝ) / 2 < R u / B u := (hshares u hBu).2
    rw [hRu_eq, mul_div_assoc] at hRu_half
    have hpu_lb : g_0 < p u / B u := by
      have h1 : (1 : ℝ) / 2 < K_tax * (p u / B u) := hRu_half
      have h2 : ((1 : ℝ) / 2) / K_tax < p u / B u := (div_lt_iff₀' hK_pos).mpr h1
      have heq : ((1 : ℝ) / 2) / K_tax = g_0 := by dsimp [g_0]; ring
      rwa [heq] at h2
    rw [hzu_eq]
    exact hpu_lb.le
  · intro i hBi hnonpendant
    have hci_ub : c i / B i ≤ x ^ 6 + x ^ 44 := by
      have h1 := (hshares i hBi).1
      rwa [hKe_inv] at h1
    have hzi_ub1 : |z i| ≤ e_in * (c i / B i) := by
      have h1 : p i / B i ≤ (e_in * c i) / B i :=
        div_le_div_of_nonneg_right hnonpendant hBi.le
      rw [mul_div_assoc] at h1
      exact (hz_le i hBi).trans h1
    have hzi_ub2 : |z i| ≤ x ^ 10 * (x ^ 6 + x ^ 44) :=
      hzi_ub1.trans (mul_le_mul_of_nonneg_left hci_ub (pow_nonneg hx_pos.le 10))
    refine hzi_ub2.trans ?_
    rw [hg0_eq]
    have hx38_le1 : x ^ 38 ≤ 1 := pow_le_one₀ hx_pos.le hx1_le
    have hfactor : x + x ^ 39 ≤ 2 * x := by
      have : x ^ 39 = x * x ^ 38 := by ring
      rw [this]
      nlinarith
    have h2x_le : 2 * x ≤ 1 / 2000 := by linarith
    have hexpand : x ^ 10 * (x ^ 6 + x ^ 44) = x ^ 15 * (x + x ^ 39) := by ring
    rw [hexpand]
    have hmul := mul_le_mul_of_nonneg_left (hfactor.trans h2x_le) (pow_nonneg hx_pos.le 15)
    linarith
  · dsimp [η, lam]
    rw [hg0_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < 2 * (10 ^ 6 : ℝ) * (k : ℝ) := by positivity
    have hrhs : x ^ 15 / 2 / (10000 * (k : ℝ)) / 100 =
        x ^ 15 / (2 * (10 ^ 6 : ℝ) * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    rw [hrhs, le_div_iff₀ hden_pos]
    have hlhs : 2 * x ^ 17 * (2 * (10 ^ 6 : ℝ) * (k : ℝ)) =
        x ^ 15 * (4 * (10 ^ 6 : ℝ) * (k : ℝ) * x ^ 2) := by ring
    rw [hlhs]
    exact mul_le_of_le_one_right (pow_nonneg hx_pos.le 15) hx_fit

/-- **Section E.4 One-Piece Placement Raised-Table Subsidy Affordability `< 1 / 4`**
(Section F.5, lines 2950–2951):
Using `G.raisedTable_minSubsidy_properties` from `Subsidies.lean`, if designated edges `D ⊆ G.edges`
have forcing loss at least `λ > 0` on the one-piece placement table `A_one` (in `B`-units) and the
trial matching `M₀ ∈ G.perfectMatchings` has per-row shortfall at most `t_err ≥ 0` with
`k^3 * (t_err + λ / k) < 1 / 4`, then `G.minSubsidy (raisedTable A_one D λ) M` supports an optimal
matching `M` on `A_one` with slack `≥ λ / k` on every `(i, l) ∈ D` and total subsidy `< 1 / 4`. -/
theorem onePiece_placement_subsidy_affordability
    {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] [Nonempty Buyer]
    {G : BipOpenGraph Buyer Title} (A_one : Buyer → Title → ℝ)
    {M₀ : Buyer ≃ Title} (hM₀ : M₀ ∈ G.perfectMatchings)
    {t_err lam : ℝ} (ht_nn : 0 ≤ t_err) (hlam_pos : 0 < lam)
    (hshort : ∀ i : Buyer, G.rowShortfall A_one M₀ i ≤ t_err)
    {D : Finset (Buyer × Title)} (hD : D ⊆ G.edges)
    (hloss : ∀ i l, (i, l) ∈ D → G.HasForcingLossAtLeast ⟨M₀, hM₀⟩ A_one lam i l)
    (hbudget : (Fintype.card Buyer : ℝ) ^ 3 *
      (t_err + lam / (Fintype.card Buyer : ℝ)) < (1 : ℝ) / 4) :
    ∃ M ∈ G.perfectMatchings,
      matchingScore A_one M = G.maxMatchingScore ⟨M₀, hM₀⟩ A_one ∧
      (∀ i : Buyer, (i, M i) ∉ D) ∧
      G.IsSupportingSubsidy A_one M (G.minSubsidy (raisedTable A_one D lam) M) ∧
      (∀ i l, (i, l) ∈ D →
        lam / (Fintype.card Buyer : ℝ) ≤
          supportSlack A_one M (G.minSubsidy (raisedTable A_one D lam) M) i l) ∧
      ∑ l : Title, G.minSubsidy (raisedTable A_one D lam) M l < (1 : ℝ) / 4 := by
  have hM_ne : G.perfectMatchings.Nonempty := ⟨M₀, hM₀⟩
  obtain ⟨M, hM, hopt⟩ := G.exists_max_matching hM_ne A_one
  obtain ⟨hnotD, _, hsupp, hslack, _, hsum_cube⟩ :=
    G.raisedTable_minSubsidy_properties hM_ne A_one hM₀ hM hopt ht_nn hshort hlam_pos hD hloss
  exact ⟨M, hM, hopt, hnotD, hsupp, hslack, lt_of_le_of_lt hsum_cube hbudget⟩

/-- Explicit G.4 verification of the `k^3 * (t_err + λ / k) < 1 / 4` budget hypothesis for the
one-piece placement (Section F.5, lines 2950–2951 & Section G.4, lines 3087–3105):
when `x = (N^L)⁻¹` (`N = 1000 * k`, `1 ≤ k`), `P_list ≤ N^{C_P}`, `C_raw ≤ N`, and `C_P + 5 ≤ L`,
the total per-row error `t_err = C_raw * (e_{*,D} + k * θ + P_list / K_tax) + K_tax⁻¹ + 2 * η`
and boost `λ = (x^{15} / 2) / (10^4 * k)` satisfy `k^3 * (t_err + λ / k) < 1 / 4`. -/
theorem g4_onePiece_subsidy_budget_lt_quarter {k C_P L : ℕ}
    (hk : 1 ≤ k) (hL : C_P + 5 ≤ L)
    {C_raw P_list : ℝ} (hCraw_nn : 0 ≤ C_raw) (hPlist_nn : 0 ≤ P_list)
    (hCraw_ub : C_raw ≤ 1000 * (k : ℝ))
    (hPlist_ub : P_list ≤ (1000 * (k : ℝ)) ^ C_P) :
    let N : ℝ := 1000 * (k : ℝ)
    let x : ℝ := (N ^ L)⁻¹
    let θ : ℝ := x
    let e_star_D : ℝ := x ^ 12
    let K_tax : ℝ := (x ^ 15)⁻¹
    let η : ℝ := x ^ 17
    let g_0 : ℝ := 1 / (2 * K_tax)
    let lam : ℝ := g_0 / (10000 * (k : ℝ))
    let t_err : ℝ := C_raw * (e_star_D + (k : ℝ) * θ + P_list / K_tax) + K_tax⁻¹ + 2 * η
    (k : ℝ) ^ 3 * (t_err + lam / (k : ℝ)) < (1 : ℝ) / 4 := by
  intro N x θ e_star_D K_tax η g_0 lam t_err
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hN_ge : (1000 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hx_pos : 0 < x := inv_pos.mpr (pow_pos hN_pos L)
  have hx1_le : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have hk_le_N : (k : ℝ) ≤ N := by dsimp [N]; linarith
  have hx_le_N5 : x ≤ (N ^ 5)⁻¹ :=
    inv_anti₀ (pow_pos hN_pos 5) (pow_le_pow_right₀ hN1 (by omega))
  have hPx_le_x : P_list * x ^ 15 ≤ x := by
    have hNL : N ^ C_P ≤ N ^ L := pow_le_pow_right₀ hN1 (by omega)
    have hPx1 : P_list * x ≤ 1 := by
      dsimp [x]
      have h1 : P_list * (N ^ L)⁻¹ ≤ N ^ C_P * (N ^ L)⁻¹ :=
        mul_le_mul_of_nonneg_right hPlist_ub hx_pos.le
      have h2 : N ^ C_P * (N ^ L)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos hN_pos L)]
        exact hNL
      exact h1.trans h2
    have hx14_le1 : x ^ 14 ≤ 1 := pow_le_one₀ hx_pos.le hx1_le
    calc
      P_list * x ^ 15 = (P_list * x) * (x * x ^ 13) := by ring
      _ ≤ 1 * (x * 1) := by
        refine mul_le_mul hPx1 ?_ (by positivity) zero_le_one
        have : x ^ 13 ≤ 1 := pow_le_one₀ hx_pos.le hx1_le
        nlinarith
      _ = x := by ring
  have ht_err_ub : t_err ≤ 6 * N ^ 2 * x := by
    have hPK : P_list / K_tax = P_list * x ^ 15 := by
      dsimp [K_tax]
      rw [div_inv_eq_mul]
    have hKinv : K_tax⁻¹ = x ^ 15 := inv_inv (x ^ 15)
    have hx12 : x ^ 12 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hx15 : x ^ 15 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hx17 : x ^ 17 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hinner : e_star_D + (k : ℝ) * θ + P_list / K_tax ≤ 3 * N * x := by
      rw [hPK]
      dsimp [e_star_D, θ]
      have hkx : (k : ℝ) * x ≤ N * x := mul_le_mul_of_nonneg_right hk_le_N hx_pos.le
      have h1N : x ≤ N * x := by nlinarith
      linarith
    have hprod1 : C_raw * (e_star_D + (k : ℝ) * θ + P_list / K_tax) ≤ 3 * N ^ 2 * x := by
      calc
        C_raw * (e_star_D + (k : ℝ) * θ + P_list / K_tax)
          ≤ N * (3 * N * x) :=
            mul_le_mul hCraw_ub hinner (by rw [hPK]; dsimp [e_star_D, θ]; positivity) hN_pos.le
        _ = 3 * N ^ 2 * x := by ring
    dsimp [t_err, η]
    rw [hKinv]
    have hN2_ge1 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith
  have hlam_ub : lam / (k : ℝ) ≤ x := by
    have hg0_eq : g_0 = x ^ 15 / 2 := by
      dsimp [g_0, K_tax]
      field_simp [hx_pos.ne']
    dsimp [lam]
    rw [hg0_eq]
    have hx15 : x ^ 15 ≤ x := pow_le_of_le_one hx_pos.le hx1_le (by omega)
    have hden_ge1 : (1 : ℝ) ≤ 2 * (10000 * (k : ℝ)) * (k : ℝ) := by nlinarith
    have hrew : x ^ 15 / 2 / (10000 * (k : ℝ)) / (k : ℝ) =
        x ^ 15 / (2 * (10000 * (k : ℝ)) * (k : ℝ)) := by ring
    rw [hrew]
    exact (div_le_self (pow_nonneg hx_pos.le 15) hden_ge1).trans hx15
  have htot : (k : ℝ) ^ 3 * (t_err + lam / (k : ℝ)) ≤ 7 * N ^ 5 * x := by
    have hk3 : (k : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le_N 3
    have hsum : t_err + lam / (k : ℝ) ≤ 7 * N ^ 2 * x := by
      have : (1 : ℝ) ≤ N ^ 2 := by nlinarith
      nlinarith
    have hnn_sum : 0 ≤ t_err + lam / (k : ℝ) := by
      have hPK : 0 ≤ P_list / K_tax := by dsimp [K_tax]; positivity
      have hlam0 : 0 ≤ lam / (k : ℝ) := by dsimp [lam, g_0, K_tax]; positivity
      dsimp [t_err, e_star_D, θ, K_tax, η]
      positivity
    calc
      (k : ℝ) ^ 3 * (t_err + lam / (k : ℝ))
        ≤ N ^ 3 * (7 * N ^ 2 * x) := mul_le_mul hk3 hsum hnn_sum (by positivity)
      _ = 7 * N ^ 5 * x := by ring
  -- Wait: `7 * N^5 * x` with `x ≤ (N^6)⁻¹` or note `(k : ℝ) = N / 1000`, so `(k : ℝ)^3 = N^3 / 10^9`!!
  -- Aha! Using `(k : ℝ)^3 = N^3 / 10^9` gives `(7 / 10^9) * N^5 * x ≤ 7 / 10^9 < 1 / 4` ALREADY for `L ≥ 5`!!
  have htot_tight : (k : ℝ) ^ 3 * (t_err + lam / (k : ℝ)) ≤ (7 / (10 ^ 9 : ℝ)) * N ^ 5 * x := by
    have hk3_eq : (k : ℝ) ^ 3 = N ^ 3 / (10 ^ 9 : ℝ) := by dsimp [N]; ring
    have hsum : t_err + lam / (k : ℝ) ≤ 7 * N ^ 2 * x := by
      have : (1 : ℝ) ≤ N ^ 2 := by nlinarith
      nlinarith
    calc
      (k : ℝ) ^ 3 * (t_err + lam / (k : ℝ))
        ≤ (N ^ 3 / (10 ^ 9 : ℝ)) * (7 * N ^ 2 * x) := by
          rw [← hk3_eq]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (7 / (10 ^ 9 : ℝ)) * N ^ 5 * x := by ring
  have hN5x_le1 : N ^ 5 * x ≤ 1 := by
    calc
      N ^ 5 * x ≤ N ^ 5 * (N ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hx_le_N5 (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 5 hN_pos.ne')
  have hfinal : (7 / (10 ^ 9 : ℝ)) * N ^ 5 * x ≤ 7 / (10 ^ 9 : ℝ) := by
    calc
      (7 / (10 ^ 9 : ℝ)) * N ^ 5 * x = (7 / (10 ^ 9 : ℝ)) * (N ^ 5 * x) := by ring
      _ ≤ (7 / (10 ^ 9 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hN5x_le1 (by norm_num)
      _ = 7 / (10 ^ 9 : ℝ) := mul_one _
  linarith

end SectionF4AndF5

/-! ## Section G.3: Parent Reserve Restoration and `k`-Equal-Grant Settlement -/

section SectionG3

open BipOpenGraph

/-! ### Restoration Error Bounds and Null/Positive Equivalence on `B_0 = E ⊔ C` -/

/-- **Significant-Return Restoration Error Bounds** (Section G.3, pp. 63–64, lines 3010–3017 & 3054):
When a stopped layout had `E_i ≥ e_* * (E_i + c_i^C + R_i)` (`0 < e_*`, `0 < E_i`, `0 ≤ c_i^C`,
`0 ≤ R_i`), anchor bound `K_tax * D̂_i ≤ R_i` (`0 < K_tax`, `0 ≤ D̂_i`), packet reserve floor
`0 ≤ c_i^0 ≤ 2 * c_i^C`, and density floor `r_* * E_i ≤ s_i` (`0 < r_*`), undoing the anchor
withdrawal and rebalancing leaves physical bank `B_0 = E ⊔ C` (`B0_i = E_i + c_i^C`) satisfying:
1. `P_list * D̂_i / E_i ≤ P_list / (K_tax * e_*)` and `c_i^C / E_i ≤ 1 / e_*`,
2. relative transfer + back error in `E_i` units at most
   `ν + P_list / (K_tax * e_*) + 2 * k * e_back / e_*`,
3. relative transfer + back error in `s_i` units at most
   `(ν + P_list / (K_tax * e_*) + 2 * k * e_back / e_*) / r_*`, and
4. `B0_i / s_i ≤ (1 + 1 / e_*) / r_*`. -/
theorem significant_return_restoration_bounds
    {E_i c_iC c_i0 R_i D_hat_i s_i e_star K_tax r_star ν P_list e_back : ℝ} (k : ℕ)
    (hEi_pos : 0 < E_i) (hcC_nn : 0 ≤ c_iC) (hR_nn : 0 ≤ R_i) (_hD_nn : 0 ≤ D_hat_i)
    (he_pos : 0 < e_star) (hK_pos : 0 < K_tax) (hr_pos : 0 < r_star)
    (hP_nn : 0 ≤ P_list) (heb_nn : 0 ≤ e_back)
    (hsig : e_star * (E_i + c_iC + R_i) ≤ E_i)
    (hanchor : K_tax * D_hat_i ≤ R_i)
    (hc0_ub : c_i0 ≤ 2 * c_iC)
    (hs_lb : r_star * E_i ≤ s_i) :
    let B0_i := E_i + c_iC
    let err_i := ν * E_i + P_list * D_hat_i + (k : ℝ) * e_back * c_i0
    P_list * D_hat_i / E_i ≤ P_list / (K_tax * e_star) ∧
    c_iC / E_i ≤ 1 / e_star ∧
    err_i / E_i ≤ ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star ∧
    (0 ≤ err_i →
      err_i / s_i ≤ (ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star) / r_star) ∧
    B0_i / s_i ≤ (1 + 1 / e_star) / r_star := by
  intro B0_i err_i
  have hsi_pos : 0 < s_i := lt_of_lt_of_le (mul_pos hr_pos hEi_pos) hs_lb
  have hB_le : E_i + c_iC + R_i ≤ E_i / e_star :=
    (le_div_iff₀' he_pos).mpr hsig
  have hR_div : R_i / E_i ≤ 1 / e_star := by
    have hR_le : R_i ≤ E_i / e_star := by linarith
    have h1 : R_i * e_star ≤ E_i := (le_div_iff₀ he_pos).mp hR_le
    rw [div_le_div_iff₀ hEi_pos he_pos]
    linarith
  have hcC_div : c_iC / E_i ≤ 1 / e_star := by
    have hc_le : c_iC ≤ E_i / e_star := by linarith
    have h1 : c_iC * e_star ≤ E_i := (le_div_iff₀ he_pos).mp hc_le
    rw [div_le_div_iff₀ hEi_pos he_pos]
    linarith
  have hPD_div : P_list * D_hat_i / E_i ≤ P_list / (K_tax * e_star) := by
    have hD_le : D_hat_i ≤ R_i / K_tax := (le_div_iff₀' hK_pos).mpr hanchor
    have h1 : D_hat_i / E_i ≤ (R_i / E_i) / K_tax := by
      have := div_le_div_of_nonneg_right hD_le hEi_pos.le
      rwa [div_right_comm] at this
    have h2 : (R_i / E_i) / K_tax ≤ (1 / e_star) / K_tax :=
      div_le_div_of_nonneg_right hR_div hK_pos.le
    have h3 : (1 / e_star) / K_tax = 1 / (K_tax * e_star) := by
      field_simp [he_pos.ne', hK_pos.ne']
    have hDE : D_hat_i / E_i ≤ 1 / (K_tax * e_star) := h1.trans (h2.trans h3.le)
    have hmul := mul_le_mul_of_nonneg_left hDE hP_nn
    rwa [← mul_div_assoc, mul_one_div] at hmul
  have herr_E : err_i / E_i ≤ ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star := by
    have hsplit : err_i / E_i =
        ν + P_list * D_hat_i / E_i + ((k : ℝ) * e_back) * (c_i0 / E_i) := by
      dsimp [err_i]
      field_simp [hEi_pos.ne']
    rw [hsplit]
    have hc0_div : c_i0 / E_i ≤ 2 * (1 / e_star) := by
      have h1 : c_i0 / E_i ≤ (2 * c_iC) / E_i :=
        div_le_div_of_nonneg_right hc0_ub hEi_pos.le
      rw [mul_div_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcC_div (by norm_num))
    have hkeb_nn : 0 ≤ (k : ℝ) * e_back := mul_nonneg (Nat.cast_nonneg k) heb_nn
    have hback := mul_le_mul_of_nonneg_left hc0_div hkeb_nn
    have hback_eq : ((k : ℝ) * e_back) * (2 * (1 / e_star)) =
        2 * (k : ℝ) * e_back / e_star := by ring
    rw [hback_eq] at hback
    linarith
  have hB0_s : B0_i / s_i ≤ (1 + 1 / e_star) / r_star := by
    have hB0_E : B0_i / E_i ≤ 1 + 1 / e_star := by
      have hsplit : B0_i / E_i = 1 + c_iC / E_i := by
        dsimp [B0_i]
        field_simp [hEi_pos.ne']
      linarith
    have hB0_le : B0_i ≤ (1 + 1 / e_star) * E_i := (div_le_iff₀ hEi_pos).mp hB0_E
    have h1 : B0_i / s_i ≤ B0_i / (r_star * E_i) :=
      div_le_div_of_nonneg_left (by dsimp [B0_i]; positivity) (mul_pos hr_pos hEi_pos) hs_lb
    have h2 : B0_i / (r_star * E_i) ≤ ((1 + 1 / e_star) * E_i) / (r_star * E_i) :=
      div_le_div_of_nonneg_right hB0_le (by positivity)
    have h3 : ((1 + 1 / e_star) * E_i) / (r_star * E_i) = (1 + 1 / e_star) / r_star := by
      field_simp [hEi_pos.ne', hr_pos.ne']
    exact h1.trans (h2.trans h3.le)
  refine ⟨hPD_div, hcC_div, herr_E, ?_, hB0_s⟩
  intro herr_nn
  have herr_le : err_i ≤
      (ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star) * E_i :=
    (div_le_iff₀ hEi_pos).mp herr_E
  have h1 : err_i / s_i ≤ err_i / (r_star * E_i) :=
    div_le_div_of_nonneg_left herr_nn (mul_pos hr_pos hEi_pos) hs_lb
  have h2 : err_i / (r_star * E_i) ≤
      ((ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star) * E_i) /
        (r_star * E_i) :=
    div_le_div_of_nonneg_right herr_le (by positivity)
  have h3 :
      ((ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star) * E_i) /
        (r_star * E_i) =
      (ν + P_list / (K_tax * e_star) + 2 * (k : ℝ) * e_back / e_star) / r_star := by
    field_simp [hEi_pos.ne', hr_pos.ne']
  exact h1.trans (h2.trans h3.le)

/-- Failing the significant-crop test `Δ * D_i^* / U_i ≥ d_*` on `U_i = s_i + Δ * D_i^*`
(`0 < U_i`, `0 < Δ`, `0 ≤ d_* ≤ 1 / 2`) implies `(1 - d_*) * U_i < s_i` and
`D_i^* ≤ 2 * d_* * s_i / Δ` (Section F.5, line 2865; Section G.3, lines 3020–3031). -/
lemma small_crop_bound_of_lt {s_i D_star_i Δ d_star : ℝ}
    (_hs_nn : 0 ≤ s_i) (hD_nn : 0 ≤ D_star_i) (hΔ_pos : 0 < Δ)
    (_hd_nn : 0 ≤ d_star) (hd_half : d_star ≤ (1 : ℝ) / 2)
    (hU_pos : 0 < s_i + Δ * D_star_i)
    (hsmall : Δ * D_star_i / (s_i + Δ * D_star_i) < d_star) :
    (1 - d_star) * (s_i + Δ * D_star_i) < s_i ∧
    D_star_i ≤ 2 * d_star * s_i / Δ := by
  have h1 : Δ * D_star_i < d_star * (s_i + Δ * D_star_i) :=
    (div_lt_iff₀ hU_pos).mp hsmall
  have h2 : (1 - d_star) * (s_i + Δ * D_star_i) < s_i := by linarith
  have h3 : (1 / 2 : ℝ) * (Δ * D_star_i) ≤ (1 - d_star) * (Δ * D_star_i) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hΔ_pos.le hD_nn)
  have h4 : (1 - d_star) * (Δ * D_star_i) ≤ d_star * s_i := by linarith
  have h5 : Δ * D_star_i ≤ 2 * d_star * s_i := by linarith
  exact ⟨h2, (le_div_iff₀' hΔ_pos).mpr h5⟩

/-- **Failed-Rebalancing Small-Crop Restoration Error Bounds**
(Section G.3, pp. 63–64, lines 3018–3026 & 3054–3055):
When a boundary shift fails with small crop shares (`D_i^* = c_i^src + R_i + q_b_i`,
`D_i^* ≤ 2 * d_* * s_i / Δ`, `θ / 2 ≤ Δ`, `0 < θ`, `K_tax * D̂_i ≤ R_i`, `c_i^0 ≤ 2 * c_i^src`,
`c_i^C ≤ 2 * c_i^src`, and `r_* * E_i ≤ s_i` with `0 < s_i`), undoing the two crops leaves
physical bank `B_0 = E ⊔ C` (`B0_i = E_i + c_i^C`) satisfying:
1. `D_i^* / s_i ≤ 2 * d_* / Δ ≤ 4 * d_* / θ` and `D̂_i / s_i ≤ 2 * d_* / (K_tax * Δ)`,
2. `c_i^C / s_i ≤ 4 * d_* / Δ` and `c_i^0 / s_i ≤ 4 * d_* / Δ`,
3. relative transfer + host-restoration + neutral-back error in `s_i` units at most
   `ν / r_* + (P_list / K_tax + 2 * C_host * e_0 + 2 * k * e_back) * (2 * d_* / Δ)`, and
4. `B0_i / s_i ≤ 1 / r_* + 4 * d_* / Δ`. -/
theorem failed_rebalancing_small_crop_restoration_bounds
    {E_i s_i c_i_src c_iC c_i0 R_i q_b_i D_star_i D_hat_i : ℝ}
    {Δ θ d_star K_tax r_star ν P_list C_host e_0 e_back : ℝ} (k : ℕ)
    (_hE_nn : 0 ≤ E_i) (hs_pos : 0 < s_i)
    (hc_src_nn : 0 ≤ c_i_src) (hR_nn : 0 ≤ R_i) (hqb_nn : 0 ≤ q_b_i) (_hDhat_nn : 0 ≤ D_hat_i)
    (hDstar_eq : D_star_i = c_i_src + R_i + q_b_i)
    (hθ_pos : 0 < θ) (hΔ_lb : θ / 2 ≤ Δ) (hd_nn : 0 ≤ d_star)
    (hK_pos : 0 < K_tax) (hr_pos : 0 < r_star)
    (hν_nn : 0 ≤ ν) (hP_nn : 0 ≤ P_list)
    (hChost_nn : 0 ≤ C_host) (he0_nn : 0 ≤ e_0) (heb_nn : 0 ≤ e_back)
    (hsmall_crop : D_star_i ≤ 2 * d_star * s_i / Δ)
    (hanchor : K_tax * D_hat_i ≤ R_i)
    (hc0_ub : c_i0 ≤ 2 * c_i_src)
    (hcC_ub : c_iC ≤ 2 * c_i_src)
    (hs_lb : r_star * E_i ≤ s_i) :
    let B0_i := E_i + c_iC
    let err_i := ν * E_i + P_list * D_hat_i + C_host * e_0 * c_iC + (k : ℝ) * e_back * c_i0
    (D_star_i / s_i ≤ 2 * d_star / Δ ∧ 2 * d_star / Δ ≤ 4 * d_star / θ) ∧
    D_hat_i / s_i ≤ 2 * d_star / (K_tax * Δ) ∧
    c_iC / s_i ≤ 4 * d_star / Δ ∧
    c_i0 / s_i ≤ 4 * d_star / Δ ∧
    err_i / s_i ≤
      ν / r_star +
        (P_list / K_tax + 2 * C_host * e_0 + 2 * (k : ℝ) * e_back) * (2 * d_star / Δ) ∧
    B0_i / s_i ≤ 1 / r_star + 4 * d_star / Δ := by
  intro B0_i err_i
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (half_pos hθ_pos) hΔ_lb
  have hEs_ub : E_i / s_i ≤ 1 / r_star := by
    have h1 : E_i ≤ s_i / r_star := (le_div_iff₀' hr_pos).mpr hs_lb
    have h2 := div_le_div_of_nonneg_right h1 hs_pos.le
    have h3 : (s_i / r_star) / s_i = 1 / r_star := by
      field_simp [hs_pos.ne', hr_pos.ne']
    rwa [h3] at h2
  have hDstar_s : D_star_i / s_i ≤ 2 * d_star / Δ := by
    have h1 := div_le_div_of_nonneg_right hsmall_crop hs_pos.le
    have h2 : (2 * d_star * s_i / Δ) / s_i = 2 * d_star / Δ := by
      field_simp [hs_pos.ne', hΔ_pos.ne']
    rwa [h2] at h1
  have h2d_4d : 2 * d_star / Δ ≤ 4 * d_star / θ := by
    have h1 : 2 * d_star / Δ ≤ 2 * d_star / (θ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hθ_pos) hΔ_lb
    have h2 : 2 * d_star / (θ / 2) = 4 * d_star / θ := by
      field_simp [hθ_pos.ne']
      ring
    rwa [h2] at h1
  have hR_le_Dstar : R_i ≤ D_star_i := by linarith
  have hc_src_le_Dstar : c_i_src ≤ D_star_i := by linarith
  have hDhat_s : D_hat_i / s_i ≤ 2 * d_star / (K_tax * Δ) := by
    have h1 : D_hat_i ≤ D_star_i / K_tax :=
      (le_div_iff₀' hK_pos).mpr (hanchor.trans hR_le_Dstar)
    have h2 : D_hat_i / s_i ≤ (D_star_i / s_i) / K_tax := by
      have := div_le_div_of_nonneg_right h1 hs_pos.le
      rwa [div_right_comm] at this
    have h3 : (D_star_i / s_i) / K_tax ≤ (2 * d_star / Δ) / K_tax :=
      div_le_div_of_nonneg_right hDstar_s hK_pos.le
    have h4 : (2 * d_star / Δ) / K_tax = 2 * d_star / (K_tax * Δ) := by
      field_simp [hK_pos.ne', hΔ_pos.ne']
    exact h2.trans (h3.trans h4.le)
  have hcC_s : c_iC / s_i ≤ 4 * d_star / Δ := by
    have h1 : c_iC ≤ 2 * D_star_i := hcC_ub.trans (by linarith)
    have h2 : c_iC / s_i ≤ 2 * (D_star_i / s_i) := by
      have := div_le_div_of_nonneg_right h1 hs_pos.le
      rwa [mul_div_assoc] at this
    have h3 := mul_le_mul_of_nonneg_left hDstar_s (by norm_num : (0 : ℝ) ≤ 2)
    have h4 : 2 * (2 * d_star / Δ) = 4 * d_star / Δ := by ring
    exact h2.trans (h3.trans h4.le)
  have hc0_s : c_i0 / s_i ≤ 4 * d_star / Δ := by
    have h1 : c_i0 ≤ 2 * D_star_i := hc0_ub.trans (by linarith)
    have h2 : c_i0 / s_i ≤ 2 * (D_star_i / s_i) := by
      have := div_le_div_of_nonneg_right h1 hs_pos.le
      rwa [mul_div_assoc] at this
    have h3 := mul_le_mul_of_nonneg_left hDstar_s (by norm_num : (0 : ℝ) ≤ 2)
    have h4 : 2 * (2 * d_star / Δ) = 4 * d_star / Δ := by ring
    exact h2.trans (h3.trans h4.le)
  have herr_s :
      err_i / s_i ≤
        ν / r_star +
          (P_list / K_tax + 2 * C_host * e_0 + 2 * (k : ℝ) * e_back) * (2 * d_star / Δ) := by
    have hsplit : err_i / s_i =
        ν * (E_i / s_i) + P_list * (D_hat_i / s_i) +
          (C_host * e_0) * (c_iC / s_i) + ((k : ℝ) * e_back) * (c_i0 / s_i) := by
      dsimp [err_i]
      field_simp [hs_pos.ne']
    rw [hsplit]
    have ht1 : ν * (E_i / s_i) ≤ ν * (1 / r_star) :=
      mul_le_mul_of_nonneg_left hEs_ub hν_nn
    have ht2 : P_list * (D_hat_i / s_i) ≤ P_list * (2 * d_star / (K_tax * Δ)) :=
      mul_le_mul_of_nonneg_left hDhat_s hP_nn
    have ht3 : (C_host * e_0) * (c_iC / s_i) ≤ (C_host * e_0) * (4 * d_star / Δ) :=
      mul_le_mul_of_nonneg_left hcC_s (mul_nonneg hChost_nn he0_nn)
    have ht4 : ((k : ℝ) * e_back) * (c_i0 / s_i) ≤ ((k : ℝ) * e_back) * (4 * d_star / Δ) :=
      mul_le_mul_of_nonneg_left hc0_s (mul_nonneg (Nat.cast_nonneg k) heb_nn)
    have hrhs_eq :
        ν * (1 / r_star) + P_list * (2 * d_star / (K_tax * Δ)) +
          (C_host * e_0) * (4 * d_star / Δ) + ((k : ℝ) * e_back) * (4 * d_star / Δ) =
        ν / r_star +
          (P_list / K_tax + 2 * C_host * e_0 + 2 * (k : ℝ) * e_back) * (2 * d_star / Δ) := by
      field_simp [hr_pos.ne', hK_pos.ne', hΔ_pos.ne']
      ring
    linarith
  have hB0_s : B0_i / s_i ≤ 1 / r_star + 4 * d_star / Δ := by
    have hsplit : B0_i / s_i = E_i / s_i + c_iC / s_i := by
      dsimp [B0_i]
      exact add_div E_i c_iC s_i
    linarith
  exact ⟨⟨hDstar_s, h2d_4d⟩, hDhat_s, hcC_s, hc0_s, herr_s, hB0_s⟩

/-- **Null / Positive Equivalence and Modeled-Null Exclusion Theorem**
(Section G.3, p. 63, lines 3029–3035):
1. In the **significant return** case (`e_* * B_i ≤ E_i`, `r_* * E_i ≤ s_i ≤ E_i`),
   `0 < B_i ↔ 0 < s_i` and `s_i = 0 ↔ B_i = 0`; when `s_i = 0`, `E_i = c_i^C = R_i = D̂_i = 0`.
2. In the **failed rebalancing small-crop** case (`U_i = s_i + Δ * D_i^*`,
   `0 < U_i → Δ * D_i^* < d_* * U_i`, `D_i^* ≤ 2 * d_* * s_i / Δ`), `0 < U_i ↔ 0 < s_i` and
   `s_i = 0 ↔ U_i = 0`; when `s_i = 0`, `D_i^* = E_i = R_i = D̂_i = 0`.
3. Every positive row (`0 < s_i`) has `0 < E_i` (so `E ≠ ∅`, ruling out an empty completion chart),
   positive normalized working-slot tail in any positive supplying reader, and `P_list * D̂_i < E_i`
   (when `P_list < K_tax * e_*` resp. `2 * P_list * d_* < K_tax * Δ`), ruling out the modeled-null
   inequality `E_i ≤ P_list * D_i`. -/
theorem restoration_null_positive_equivalence :
    -- 1. Significant return branch:
    (∀ {E_i c_iC R_i B_i s_i D_hat_i e_star r_star K_tax P_list : ℝ},
      0 < e_star → 0 < r_star → 0 < K_tax →
      B_i = E_i + c_iC + R_i →
      0 ≤ E_i → 0 ≤ c_iC → 0 ≤ R_i → 0 ≤ D_hat_i →
      e_star * B_i ≤ E_i →
      r_star * E_i ≤ s_i → s_i ≤ E_i →
      K_tax * D_hat_i ≤ R_i →
      ((0 < B_i ↔ 0 < s_i) ∧
       (s_i = 0 ↔ B_i = 0) ∧
       (s_i = 0 → E_i = 0 ∧ c_iC = 0 ∧ R_i = 0 ∧ D_hat_i = 0) ∧
       (0 < B_i → 0 ≤ P_list → P_list < K_tax * e_star → ¬ (E_i ≤ P_list * D_hat_i)))) ∧
    -- 2. Failed rebalancing small-crop branch:
    (∀ {E_i s_i c_i_src R_i q_b_i D_star_i U_i D_hat_i Δ d_star r_star K_tax P_list : ℝ},
      0 ≤ d_star → d_star < 1 → 0 < Δ → 0 < r_star → 0 < K_tax →
      D_star_i = c_i_src + R_i + q_b_i →
      U_i = s_i + Δ * D_star_i →
      0 ≤ E_i → 0 ≤ s_i → 0 ≤ c_i_src → 0 ≤ R_i → 0 ≤ q_b_i → 0 ≤ D_hat_i →
      r_star * E_i ≤ s_i → s_i ≤ E_i →
      (0 < U_i → Δ * D_star_i < d_star * U_i) →
      D_star_i ≤ 2 * d_star * s_i / Δ →
      K_tax * D_hat_i ≤ R_i →
      ((0 < U_i ↔ 0 < s_i) ∧
       (s_i = 0 ↔ U_i = 0) ∧
       (s_i = 0 → D_star_i = 0 ∧ E_i = 0 ∧ R_i = 0 ∧ D_hat_i = 0) ∧
       (0 < U_i → 0 ≤ P_list → 2 * P_list * d_star < K_tax * Δ → ¬ (E_i ≤ P_list * D_hat_i)))) ∧
    -- 3. Physical chart nonemptiness and supplying-reader positivity:
    (∀ (v : CakeValuation) {E W : Set ℝ},
      0 < v.val E → E ≠ ∅ ∧ (0 < v.val W → 0 < v.val E / v.val W)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E_i c_iC R_i B_i s_i D_hat_i e_star r_star K_tax P_list
      he hr hK hBeq hE0 hc0 hR0 hD0 hsig hs_lb hs_ub hanc
    have hB0 : 0 ≤ B_i := by linarith
    have hs0 : 0 ≤ s_i := le_trans (mul_nonneg hr.le hE0) hs_lb
    have hpos_iff : 0 < B_i ↔ 0 < s_i := by
      constructor
      · intro hBp
        have hEp : 0 < E_i := lt_of_lt_of_le (mul_pos he hBp) hsig
        exact lt_of_lt_of_le (mul_pos hr hEp) hs_lb
      · intro hsp
        have hEp : 0 < E_i := lt_of_lt_of_le hsp hs_ub
        linarith
    have hzero_imp : s_i = 0 → E_i = 0 ∧ c_iC = 0 ∧ R_i = 0 ∧ D_hat_i = 0 := by
      intro hsz
      have hE_le0 : E_i ≤ 0 := by
        by_contra hnot
        have hEp : 0 < E_i := lt_of_not_ge hnot
        have : 0 < s_i := lt_of_lt_of_le (mul_pos hr hEp) hs_lb
        linarith
      have hEz : E_i = 0 := le_antisymm hE_le0 hE0
      have hB_le0 : B_i ≤ 0 := by
        by_contra hnot
        have hBp : 0 < B_i := lt_of_not_ge hnot
        have : 0 < E_i := lt_of_lt_of_le (mul_pos he hBp) hsig
        linarith
      have hBz : B_i = 0 := le_antisymm hB_le0 hB0
      have hcz : c_iC = 0 := by linarith
      have hRz : R_i = 0 := by linarith
      have hDz : D_hat_i = 0 := by
        have hKD : K_tax * D_hat_i ≤ 0 := by linarith
        have hD_le0 : D_hat_i ≤ 0 := nonpos_of_mul_nonpos_right hKD hK
        exact le_antisymm hD_le0 hD0
      exact ⟨hEz, hcz, hRz, hDz⟩
    have hzero_iff : s_i = 0 ↔ B_i = 0 := by
      constructor
      · intro hsz
        obtain ⟨hEz, hcz, hRz, _⟩ := hzero_imp hsz
        linarith
      · intro hBz
        by_contra hne
        have hsp : 0 < s_i := lt_of_le_of_ne hs0 (Ne.symm hne)
        have hBp := hpos_iff.mpr hsp
        linarith
    refine ⟨hpos_iff, hzero_iff, hzero_imp, ?_⟩
    intro hBp hP0 hP_lt hmod_null
    have hEp : 0 < E_i := lt_of_lt_of_le (mul_pos he hBp) hsig
    have hR_le_B : R_i ≤ B_i := by linarith
    have hKD_le_E : K_tax * e_star * D_hat_i ≤ E_i := by
      calc
        K_tax * e_star * D_hat_i = e_star * (K_tax * D_hat_i) := by ring
        _ ≤ e_star * R_i := mul_le_mul_of_nonneg_left hanc he.le
        _ ≤ e_star * B_i := mul_le_mul_of_nonneg_left hR_le_B he.le
        _ ≤ E_i := hsig
    by_cases hD_pos : 0 < D_hat_i
    · have hPD_lt : P_list * D_hat_i < K_tax * e_star * D_hat_i :=
        mul_lt_mul_of_pos_right hP_lt hD_pos
      linarith
    · have hDz : D_hat_i = 0 := le_antisymm (le_of_not_gt hD_pos) hD0
      rw [hDz, mul_zero] at hmod_null
      linarith
  · intro E_i s_i c_i_src R_i q_b_i D_star_i U_i D_hat_i Δ d_star r_star K_tax P_list
      hd0 hd1 hΔ hr hK hDeq hUeq hE0 hs0 hc0 hR0 hq0 hD0 hs_lb hs_ub hsmall_lt hsmall_le hanc
    have hDs0 : 0 ≤ D_star_i := by linarith
    have hU0 : 0 ≤ U_i := by
      rw [hUeq]
      exact add_nonneg hs0 (mul_nonneg hΔ.le hDs0)
    have hpos_iff : 0 < U_i ↔ 0 < s_i := by
      constructor
      · intro hUp
        have hlt := hsmall_lt hUp
        have h1 : (1 - d_star) * U_i < s_i := by linarith
        have h2 : 0 < (1 - d_star) * U_i := mul_pos (by linarith) hUp
        linarith
      · intro hsp
        have : 0 ≤ Δ * D_star_i := mul_nonneg hΔ.le hDs0
        linarith
    have hzero_imp : s_i = 0 → D_star_i = 0 ∧ E_i = 0 ∧ R_i = 0 ∧ D_hat_i = 0 := by
      intro hsz
      have hDs_le0 : D_star_i ≤ 0 := by
        simpa [hsz] using hsmall_le
      have hDsz : D_star_i = 0 := le_antisymm hDs_le0 hDs0
      have hE_le0 : E_i ≤ 0 := by
        have h1 : r_star * E_i ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right h1 hr
      have hEz : E_i = 0 := le_antisymm hE_le0 hE0
      have hRz : R_i = 0 := by linarith
      have hDz : D_hat_i = 0 := by
        have hKD : K_tax * D_hat_i ≤ 0 := by linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right hKD hK) hD0
      exact ⟨hDsz, hEz, hRz, hDz⟩
    have hzero_iff : s_i = 0 ↔ U_i = 0 := by
      constructor
      · intro hsz
        obtain ⟨hDsz, _, _, _⟩ := hzero_imp hsz
        rw [hUeq, hsz, hDsz, mul_zero, add_zero]
      · intro hUz
        by_contra hne
        have hsp : 0 < s_i := lt_of_le_of_ne hs0 (Ne.symm hne)
        have hUp := hpos_iff.mpr hsp
        linarith
    refine ⟨hpos_iff, hzero_iff, hzero_imp, ?_⟩
    intro hUp hP0 hP_lt hmod_null
    have hsp : 0 < s_i := hpos_iff.mp hUp
    have hR_le_Ds : R_i ≤ D_star_i := by linarith
    have hD_ub : K_tax * Δ * D_hat_i ≤ 2 * d_star * s_i := by
      have h1 : K_tax * D_hat_i ≤ 2 * d_star * s_i / Δ :=
        (hanc.trans hR_le_Ds).trans hsmall_le
      have h2 := (le_div_iff₀ hΔ).mp h1
      linarith
    have hPD_lt : P_list * D_hat_i < s_i := by
      have hmul1 : (2 * P_list * d_star) * s_i < (K_tax * Δ) * s_i :=
        mul_lt_mul_of_pos_right hP_lt hsp
      have hmul2 : P_list * (K_tax * Δ * D_hat_i) ≤ P_list * (2 * d_star * s_i) :=
        mul_le_mul_of_nonneg_left hD_ub hP0
      have hKΔ_pos : 0 < K_tax * Δ := mul_pos hK hΔ
      have hcomb : (K_tax * Δ) * (P_list * D_hat_i) < (K_tax * Δ) * s_i := by linarith
      exact lt_of_mul_lt_mul_left hcomb hKΔ_pos.le
    linarith
  · intro v E W hEp
    refine ⟨?_, fun hWp => div_pos hEp hWp⟩
    intro hemp
    subst hemp
    simp at hEp

/-! ### `k`-Equal-Grant Reserve Settlement in `RWTree` and Full `RWTree.Spec` -/

/-- Outcome returned by the parent reserve settlement subroutine (Section G.3, lines 3037–3066):
* `failed i l L`: open incidence `(i, l)` failed `|v_i(L_l) - c_i^C / k| ≤ δ * v_i(B_0)`
  (returning the failing reader `i`, failing title `l`, and the cut grants `L`), or
* `passed L`: every open incidence passed, returning the verified `k`-equal-grant partition `L`. -/
inductive ReserveSettlementOutcome (n : ℕ) (Title : Type*)
  | failed (buyer : Fin n) (title : Title) (grants : Title → Set ℝ)
  | passed (grants : Title → Set ℝ)

/-- Underlying `k`-grant partition of `C` carried by a `ReserveSettlementOutcome`. -/
def ReserveSettlementOutcome.grantsOf {n : ℕ} {Title : Type*} :
    ReserveSettlementOutcome n Title → (Title → Set ℝ)
  | .failed _ _ L => L
  | .passed L => L

/-- Physical settlement failure statistic `(1 + 1_{L_l} - 1_C / k) / 2` on `B_0`
(Section G.3, p. 64, lines 3047–3048). -/
noncomputable def settlementFailureStat (C L_l : Set ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 + Set.indicator L_l (fun _ => (1 : ℝ)) x -
    Set.indicator C (fun _ => (1 : ℝ) / (k : ℝ)) x) / 2

lemma measurable_settlementFailureStat {C L_l : Set ℝ}
    (hC : MeasurableSet C) (hL : MeasurableSet L_l) (k : ℕ) :
    Measurable (settlementFailureStat C L_l k) := by
  unfold settlementFailureStat
  exact (((measurable_const.add (measurable_const.indicator hL)).sub
    (measurable_const.indicator hC))).div_const 2

lemma settlementFailureStat_mem_Icc {C L_l : Set ℝ} (hLC : L_l ⊆ C)
    {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    settlementFailureStat C L_l k x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold settlementFailureStat
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdiv_nn : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
  have hdiv_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
  by_cases hxL : x ∈ L_l
  · have hxC : x ∈ C := hLC hxL
    simp only [Set.indicator_of_mem hxL, Set.indicator_of_mem hxC, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · simp only [Set.indicator_of_notMem hxL, add_zero]
    by_cases hxC : x ∈ C
    · simp only [Set.indicator_of_mem hxC, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · simp only [Set.indicator_of_notMem hxC, sub_zero, Set.mem_Icc]
      norm_num

/-- Exact physical integral and mean of `settlementFailureStat C L_l k` on `B_0` when
`L_l ⊆ C ⊆ B_0` and `1 ≤ k` (Section G.3, lines 3047–3049). -/
theorem settlementFailureStat_integral_and_mean (v : CakeValuation)
    {B_0 C L_l : Set ℝ} (hB0 : MeasurableSet B_0) (hC : MeasurableSet C) (hL : MeasurableSet L_l)
    (hLC : L_l ⊆ C) (hCB : C ⊆ B_0) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in B_0, settlementFailureStat C L_l k x ∂v.measure) =
      (v.val B_0 + v.val L_l - v.val C / (k : ℝ)) / 2 ∧
    (0 < v.val B_0 →
      (∫ x in B_0, settlementFailureStat C L_l k x ∂v.measure) / v.val B_0 ∈
        Set.Icc (0 : ℝ) 1 ∧
      (∫ x in B_0, settlementFailureStat C L_l k x ∂v.measure) / v.val B_0 =
        1 / 2 + (v.val L_l - v.val C / (k : ℝ)) / (2 * v.val B_0)) := by
  have hLB : L_l ⊆ B_0 := hLC.trans hCB
  have hpt : ∀ x : ℝ,
      settlementFailureStat C L_l k x =
        (1 / 2 : ℝ) +
          (Set.indicator L_l (fun _ => (1 / 2 : ℝ)) x -
            Set.indicator C (fun _ => (1 : ℝ) / (2 * (k : ℝ))) x) := by
    intro x
    unfold settlementFailureStat
    by_cases hxL : x ∈ L_l <;> by_cases hxC : x ∈ C <;>
      simp [hxL, hxC] <;> ring
  have hint_const : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) B_0 v.measure := by simp
  have hint_L : IntegrableOn (Set.indicator L_l (fun _ => (1 / 2 : ℝ))) B_0 v.measure := by
    refine integrableOn_of_measurable_bounded v (measurable_const.indicator hL) (M := 1) ?_ hB0
    intro x _
    by_cases hx : x ∈ L_l
    · simp [hx]; norm_num
    · simp [hx]
  have hint_C : IntegrableOn
      (Set.indicator C (fun _ => (1 : ℝ) / (2 * (k : ℝ)))) B_0 v.measure := by
    refine integrableOn_of_measurable_bounded v (measurable_const.indicator hC) (M := 1) ?_ hB0
    intro x _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnn : 0 ≤ (1 : ℝ) / (2 * (k : ℝ)) := by positivity
    have hle : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, abs_of_nonneg hnn]
      exact hle
    · simp [hx]
  have hint_val :
      (∫ x in B_0, settlementFailureStat C L_l k x ∂v.measure) =
        (v.val B_0 + v.val L_l - v.val C / (k : ℝ)) / 2 := by
    simp_rw [hpt]
    have hadd_int :=
      integral_add (μ := v.measure.restrict B_0)
        (f := fun _ : ℝ => (1 / 2 : ℝ))
        (g := fun x : ℝ =>
          Set.indicator L_l (fun _ => (1 / 2 : ℝ)) x -
            Set.indicator C (fun _ => (1 : ℝ) / (2 * (k : ℝ))) x)
        hint_const (hint_L.sub hint_C)
    have hsub_int :=
      integral_sub (μ := v.measure.restrict B_0)
        (f := Set.indicator L_l (fun _ => (1 / 2 : ℝ)))
        (g := Set.indicator C (fun _ => (1 : ℝ) / (2 * (k : ℝ))))
        hint_L hint_C
    rw [hadd_int, hsub_int,
      setIntegral_indicator hL, setIntegral_indicator hC,
      Set.inter_eq_right.mpr hLB, Set.inter_eq_right.mpr hCB]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      smul_eq_mul]
    unfold CakeValuation.val
    ring
  refine ⟨hint_val, fun hB0_pos => ?_⟩
  have hmean_eq :
      (∫ x in B_0, settlementFailureStat C L_l k x ∂v.measure) / v.val B_0 =
        1 / 2 + (v.val L_l - v.val C / (k : ℝ)) / (2 * v.val B_0) := by
    rw [hint_val]
    field_simp [hB0_pos.ne']
    ring
  refine ⟨?_, hmean_eq⟩
  rw [hmean_eq]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_le_B : v.val L_l ≤ v.val B_0 := v.val_mono hLB
  have hC_le_B : v.val C ≤ v.val B_0 := v.val_mono hCB
  have hCk_le_C : v.val C / (k : ℝ) ≤ v.val C := div_le_self (v.val_nonneg C) hk1
  have hL_nn : 0 ≤ v.val L_l := v.val_nonneg L_l
  have hCk_nn : 0 ≤ v.val C / (k : ℝ) := div_nonneg (v.val_nonneg C) (by positivity)
  have hlow : - (1 / 2 : ℝ) ≤ (v.val L_l - v.val C / (k : ℝ)) / (2 * v.val B_0) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hhigh : (v.val L_l - v.val C / (k : ℝ)) / (2 * v.val B_0) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Evaluate the total valuation of a segment list `segs : List CakeSeg` for buyer `i`. -/
def evalSegListVal {n : ℕ} (i : Fin n) (segs : List CakeSeg) : RWTree n ℝ :=
  (evalCakeSegs i segs).map fun pairs => (pairs.map Prod.snd).sum

lemma evalSegListVal_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n)
    (segs : List CakeSeg) (hvalid : ∀ s ∈ segs, s.Valid)
    (hpw : segs.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set)) :
    RWTree.Spec V
      (fun r => r = (V i).val (segListUnion segs))
      segs.length
      (evalSegListVal i segs) := by
  dsimp [evalSegListVal]
  refine (evalCakeSegs_spec V i segs hvalid).map fun pairs hpairs => ?_
  rcases hpairs with ⟨hfst, hval⟩
  rw [val_segListUnion_eq_sum (V i) segs hvalid hpw, ← hfst, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact (hval p hp).2

/-- Evaluate `outSegs idx` for buyer `i` across a list of indices `idxs : List (Fin k)`. -/
def evalGrantIndicesForBuyer {n k : ℕ} (i : Fin n) (outSegs : Fin k → List CakeSeg) :
    List (Fin k) → RWTree n (List (Fin k × ℝ))
  | [] => .pure []
  | idx :: rest =>
      (evalSegListVal i (outSegs idx)).bind fun v =>
        (evalGrantIndicesForBuyer i outSegs rest).map fun tail => (idx, v) :: tail

lemma evalGrantIndicesForBuyer_spec {n k : ℕ} (V : Fin n → CakeValuation) (i : Fin n)
    (outSegs : Fin k → List CakeSeg)
    (hvalid : ∀ idx : Fin k, ∀ s ∈ outSegs idx, s.Valid)
    (hpw : ∀ idx : Fin k, (outSegs idx).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set)) :
    ∀ (idxs : List (Fin k)),
      RWTree.Spec V
        (fun pairs =>
          pairs.map Prod.fst = idxs ∧
          ∀ p ∈ pairs, p.2 = (V i).val (segListUnion (outSegs p.1)))
        ((idxs.map (fun idx => (outSegs idx).length)).sum)
        (evalGrantIndicesForBuyer i outSegs idxs)
  | [] => .pure ⟨rfl, by simp⟩
  | idx :: rest => by
      dsimp [evalGrantIndicesForBuyer]
      have h1 := evalSegListVal_spec V i (outSegs idx) (hvalid idx) (hpw idx)
      refine h1.bind fun v hv => ?_
      refine (evalGrantIndicesForBuyer_spec V i outSegs hvalid hpw rest).map fun tail htail => ?_
      refine ⟨by simp [htail.1], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hv
      · exact htail.2 p hmem

private lemma list_ofFn_nat_sum : ∀ {k : ℕ} (f : Fin k → ℕ),
    (List.ofFn f).sum = ∑ idx : Fin k, f idx
  | 0, _ => by simp
  | _ + 1, f => by
      rw [List.ofFn_succ, List.sum_cons, list_ofFn_nat_sum, Fin.sum_univ_succ]

private lemma list_ofFn_id_map_sum {k : ℕ} (f : Fin k → ℕ) :
    ((List.ofFn (fun idx : Fin k => idx)).map f).sum = ∑ idx : Fin k, f idx := by
  have h : (List.ofFn (fun idx : Fin k => idx)).map f = List.ofFn f := by
    rw [List.map_ofFn]
    rfl
  rw [h, list_ofFn_nat_sum]

/-- Evaluate all `k` grant segment-lists for every buyer in `buyers : List (Fin n)`. -/
def evalBuyersOnAllGrants {n k : ℕ} (outSegs : Fin k → List CakeSeg) :
    List (Fin n) → RWTree n (List (Fin n × List (Fin k × ℝ)))
  | [] => .pure []
  | i :: rest =>
      (evalGrantIndicesForBuyer i outSegs (List.ofFn fun idx : Fin k => idx)).bind fun row =>
        (evalBuyersOnAllGrants outSegs rest).map fun tail => (i, row) :: tail

lemma evalBuyersOnAllGrants_spec {n k : ℕ} (V : Fin n → CakeValuation)
    (outSegs : Fin k → List CakeSeg) {budgetPerBuyer : ℕ}
    (hsum_len : (∑ idx : Fin k, (outSegs idx).length) ≤ budgetPerBuyer)
    (hvalid : ∀ idx : Fin k, ∀ s ∈ outSegs idx, s.Valid)
    (hpw : ∀ idx : Fin k, (outSegs idx).Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set)) :
    ∀ (buyers : List (Fin n)),
      RWTree.Spec V
        (fun rows =>
          rows.map Prod.fst = buyers ∧
          ∀ p ∈ rows,
            p.2.map Prod.fst = (List.ofFn fun idx : Fin k => idx) ∧
            ∀ q ∈ p.2, q.2 = (V p.1).val (segListUnion (outSegs q.1)))
        (buyers.length * budgetPerBuyer)
        (evalBuyersOnAllGrants outSegs buyers)
  | [] => .pure ⟨rfl, by simp⟩
  | i :: rest => by
      dsimp [evalBuyersOnAllGrants]
      have hrow_raw :=
        evalGrantIndicesForBuyer_spec V i outSegs hvalid hpw (List.ofFn fun idx : Fin k => idx)
      rw [list_ofFn_id_map_sum] at hrow_raw
      have hrow := hrow_raw.mono_budget hsum_len
      refine (hrow.bind (q₂ := rest.length * budgetPerBuyer) fun row hrow_post => ?_).mono_budget
        (by
          have : (rest.length + 1) * budgetPerBuyer =
              budgetPerBuyer + rest.length * budgetPerBuyer := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega)
      refine (evalBuyersOnAllGrants_spec V outSegs hsum_len hvalid hpw rest).map
        fun tail htail => ?_
      refine ⟨by simp [htail.1], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hrow_post
      · exact htail.2 p hmem

/-- Extract the observed value of grant `idx : Fin k` for buyer `i : Fin n` from the evaluated
association table `rows`. -/
def lookupGrantVal {n k : ℕ}
    (rows : List (Fin n × List (Fin k × ℝ))) (i : Fin n) (idx : Fin k) : ℝ :=
  match rows.find? (fun p => p.1 == i) with
  | none => 0
  | some (_, row) =>
      match row.find? (fun q => q.1 == idx) with
      | none => 0
      | some (_, v) => v

private lemma lookupGrantVal_eq {n k : ℕ} {V : Fin n → CakeValuation}
    {outSegs : Fin k → List CakeSeg}
    {rows : List (Fin n × List (Fin k × ℝ))}
    (hfst : rows.map Prod.fst = (List.ofFn fun j : Fin n => j))
    (hval : ∀ p ∈ rows,
      p.2.map Prod.fst = (List.ofFn fun idx : Fin k => idx) ∧
      ∀ q ∈ p.2, q.2 = (V p.1).val (segListUnion (outSegs q.1)))
    (i : Fin n) (idx : Fin k) :
    lookupGrantVal rows i idx = (V i).val (segListUnion (outSegs idx)) := by
  unfold lookupGrantVal
  have hi_mem_map : i ∈ rows.map Prod.fst := by
    rw [hfst]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rcases List.mem_map.mp hi_mem_map with ⟨p₀, hp₀_mem, hp₀_fst⟩
  cases hfind_i : rows.find? (fun p => p.1 == i) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind_i p₀ hp₀_mem
      simp [hp₀_fst] at hfalse
  | some p =>
      rcases p with ⟨i', row⟩
      dsimp only
      have hp_mem : (i', row) ∈ rows := List.mem_of_find?_eq_some hfind_i
      have hp_eq := List.find?_some hfind_i
      dsimp at hp_eq
      have hi'_eq : i' = i := beq_iff_eq.mp hp_eq
      rw [hi'_eq] at hp_mem
      obtain ⟨hrow_fst, hrow_val⟩ := hval (i, row) hp_mem
      have hidx_mem_map : idx ∈ row.map Prod.fst := by
        rw [hrow_fst]
        exact List.mem_ofFn.mpr ⟨idx, rfl⟩
      rcases List.mem_map.mp hidx_mem_map with ⟨q₀, hq₀_mem, hq₀_fst⟩
      cases hfind_idx : row.find? (fun q => q.1 == idx) with
      | none =>
          have hfalse := List.find?_eq_none.mp hfind_idx q₀ hq₀_mem
          simp [hq₀_fst] at hfalse
      | some q =>
          rcases q with ⟨idx', v⟩
          dsimp only
          have hq_mem : (idx', v) ∈ row := List.mem_of_find?_eq_some hfind_idx
          have hq_eq := List.find?_some hfind_idx
          dsimp at hq_eq
          have hidx'_eq : idx' = idx := beq_iff_eq.mp hq_eq
          rw [hidx'_eq] at hq_mem
          exact hrow_val (idx, v) hq_mem

/-- **`k`-Equal-Grant Parent Reserve Settlement `RWTree` Subroutine**
(Section G.3, pp. 63–64, lines 3037–3056):
Cuts the reserve pool `C_segs` into `k` consecutive grants `L_l` of equal value `c_ref / k` to
chosen reference buyer `ref` in grant order `grantOrder : Fin k ≃ Title`, evaluates the resulting
grant pieces across all buyers, and tests `|v_i(L_l) - c_i^C / k| ≤ δ * v_i(B_0)` at every open
incidence `(i, l) ∈ G.edges`. -/
noncomputable def settleParentReserve {n k : ℕ} {Title : Type}
    [DecidableEq Title]
    (G : BipOpenGraph (Fin n) Title)
    (grantOrder : Fin k ≃ Title) (hk : 0 < k)
    (ref : Fin n) (C_segs : List (Set ℝ))
    (c_val B0_val : Fin n → ℝ) (δ : ℝ) :
    RWTree n (ReserveSettlementOutcome n Title) :=
  let segs := C_segs.map CakeSeg.ofSet
  let quota : Fin k → ℝ := fun _ => c_val ref / (k : ℝ)
  (recutSegPool ref segs hk quota).bind fun outSegs =>
    (evalBuyersOnAllGrants outSegs (List.ofFn fun i : Fin n => i)).map fun rows =>
      let L : Title → Set ℝ := fun l => segListUnion (outSegs (grantOrder.symm l))
      let obsVal : Fin n → Title → ℝ :=
        fun i l => lookupGrantVal rows i (grantOrder.symm l)
      open Classical in
      if hfail : ∃ e ∈ G.edges, ¬ (|obsVal e.1 e.2 - c_val e.1 / (k : ℝ)| ≤ δ * B0_val e.1) then
        let e₀ := hfail.choose
        .failed e₀.1 e₀.2 L
      else
        .passed L

/-- **Parent Reserve Settlement `RWTree.Spec` Theorem**
(Section G.3, pp. 63–64, lines 3037–3056):
Given `B_0 = E ∪ C` (`MeasurableSet E`, `Disjoint E C`), reserve pool `C_segs` of pairwise
disjoint `IsCakeInterval`s (`C = ⋃ I ∈ C_segs, I`), stored totals `c_val i = v_i(C)` and
`B0_val i = v_i(B_0)`, reference buyer `ref`, and tolerance `0 < δ`, `settleParentReserve` uses at
most `(n + 1) * (C_segs.length + k)` queries and terminates with `out` whose underlying grants
`L = out.grantsOf` partition `C` into `k` pairwise-disjoint `IsCakeBundle`s of equal reference
value `v_ref(C) / k`, satisfying one of two cases:
* **Failure (`out = .failed i l L`)**:
  `(i, l) ∈ G.edges`, `δ * v_i(B_0) < |v_i(L l) - v_i(C) / k|`, `0 < v_i(B_0)`, and whenever
  `0 < v_ref(C)` (so `0 < v_ref(B_0)`), the physical statistic
  `Q = settlementFailureStat C (L l) k` maps `ℝ` into `[0, 1]`, has physical mean `1 / 2` for
  `ref` on `B_0`, has physical mean gap `> δ / 2` between `i` and `ref` on `B_0`, and under any
  measurable residual density `0 < r_* ≤ w ≤ 1` on `B_0` converts via Lemma F.2 to an effective
  statistic `Q_eff : B_0 → [0, 1]` with effective mean gap `> r_* * δ / 4`!
* **Passage (`out = .passed L`)**:
  every open edge `(i, l) ∈ G.edges` satisfies `|v_i(L l) - v_i(C) / k| ≤ δ * v_i(B_0)`, so
  nominal `v_i(C) / k` shares cancel in every open comparison `(i, M i)` vs `(i, l)` with per-row
  error at most `2 * δ * v_i(B_0)` (increasing `G.rowShortfall` by at most `2 * δ * v_i(B_0)`). -/
theorem settleParentReserve_spec {n k : ℕ} {Title : Type}
    [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (G : BipOpenGraph (Fin n) Title)
    (grantOrder : Fin k ≃ Title) (hk : 0 < k)
    (ref : Fin n)
    (E : Set ℝ) (hE_meas : MeasurableSet E)
    (C_segs : List (Set ℝ)) (hC_segs : ∀ I ∈ C_segs, IsCakeInterval I)
    (hC_pw : C_segs.Pairwise Disjoint)
    (c_val B0_val : Fin n → ℝ)
    (hc_val : ∀ i : Fin n, c_val i = (V i).val (⋃ I ∈ C_segs, I))
    (hB0_val : ∀ i : Fin n, B0_val i = (V i).val (E ∪ ⋃ I ∈ C_segs, I))
    {δ : ℝ} (hδ_pos : 0 < δ) :
    let C : Set ℝ := ⋃ I ∈ C_segs, I
    let B_0 : Set ℝ := E ∪ C
    RWTree.Spec V
      (fun out =>
        let L := out.grantsOf
        (∀ l : Title, IsCakeBundle (L l)) ∧
        Pairwise (fun l₁ l₂ : Title => Disjoint (L l₁) (L l₂)) ∧
        (⋃ l : Title, L l) = C ∧
        (∀ l : Title, (V ref).val (L l) = (V ref).val C / (k : ℝ)) ∧
        match out with
        | .failed i l _ =>
            (i, l) ∈ G.edges ∧
            δ * (V i).val B_0 < |(V i).val (L l) - (V i).val C / (k : ℝ)| ∧
            0 < (V i).val B_0 ∧
            (0 < (V ref).val C →
              0 < (V ref).val B_0 ∧
              let Q := settlementFailureStat C (L l) k
              (∀ x : ℝ, Q x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∫ x in B_0, Q x ∂(V ref).measure) / (V ref).val B_0 = 1 / 2 ∧
              δ / 2 <
                |(∫ x in B_0, Q x ∂(V i).measure) / (V i).val B_0 -
                  (∫ x in B_0, Q x ∂(V ref).measure) / (V ref).val B_0| ∧
              (∀ {r_star : ℝ} {w : ℝ → ℝ},
                0 < r_star → Measurable w →
                (∀ x ∈ B_0, r_star ≤ w x ∧ w x ≤ 1) →
                ∃ Q_eff : ℝ → ℝ,
                  (∀ x ∈ B_0, Q_eff x ∈ Set.Icc (0 : ℝ) 1) ∧
                  r_star * δ / 4 <
                    |(∫ x in B_0, Q_eff x * w x ∂(V i).measure) /
                      (∫ x in B_0, w x ∂(V i).measure) -
                     (∫ x in B_0, Q_eff x * w x ∂(V ref).measure) /
                      (∫ x in B_0, w x ∂(V ref).measure)|))
        | .passed _ =>
            (∀ i : Fin n, ∀ l : Title, (i, l) ∈ G.edges →
              |(V i).val (L l) - (V i).val C / (k : ℝ)| ≤ δ * (V i).val B_0) ∧
            (∀ (A_pre : Fin n → Title → ℝ) (M : Fin n ≃ Title),
              M ∈ G.perfectMatchings →
              ∀ i : Fin n,
                G.rowShortfall (fun i' l' => A_pre i' l' + (V i').val (L l')) M i ≤
                  G.rowShortfall A_pre M i + 2 * δ * (V i).val B_0))
      ((n + 1) * (C_segs.length + k))
      (settleParentReserve G grantOrder hk ref C_segs c_val B0_val δ) := by
  intro C B_0
  dsimp [settleParentReserve]
  have hk1_nat : 1 ≤ k := Nat.succ_le_of_lt hk
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let segs := C_segs.map CakeSeg.ofSet
  have hsegs_len : segs.length = C_segs.length := List.length_map _
  have hsegs_valid : ∀ s ∈ segs, s.Valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨I, hI, rfl⟩
    exact CakeSeg.valid_ofSet (hC_segs I hI)
  have hsegs_pw : segs.Pairwise (fun s₁ s₂ => Disjoint s₁.set s₂.set) := by
    rw [List.pairwise_map]
    refine hC_pw.imp ?_
    intro I₁ I₂ hd
    simpa [CakeSeg.ofSet_set] using hd
  have hsegs_union : segListUnion segs = C := by
    ext x
    simp [segs, C, segListUnion, CakeSeg.ofSet_set]
  let quota : Fin k → ℝ := fun _ => c_val ref / (k : ℝ)
  have hquota_nn : ∀ idx : Fin k, 0 ≤ quota idx := by
    intro _
    dsimp [quota]
    rw [hc_val ref]
    exact div_nonneg ((V ref).val_nonneg C) hk_pos_r.le
  have hquota_sum : ∑ idx : Fin k, quota idx = (V ref).val (segListUnion segs) := by
    dsimp [quota]
    rw [hsegs_union, hc_val ref]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk_pos_r.ne'
  have hrecut := recutSegPool_spec V ref segs hsegs_valid hsegs_pw hk quota hquota_nn hquota_sum
  rw [hsegs_len] at hrecut
  refine (hrecut.bind (q₂ := n * (C_segs.length + k)) fun outSegs hout => ?_).mono_budget
    (by
      have : (C_segs.length + k) + n * (C_segs.length + k) = (n + 1) * (C_segs.length + k) := by
        ring
      omega)
  rcases hout with ⟨hout_valid, hout_pw, hout_disj, hout_union, hout_len, _, hout_val⟩
  have heval_all :=
    evalBuyersOnAllGrants_spec V outSegs hout_len hout_valid hout_pw (List.ofFn fun i : Fin n => i)
  rw [List.length_ofFn] at heval_all
  refine heval_all.map fun rows hrows => ?_
  rcases hrows with ⟨hrows_fst, hrows_val⟩
  let L : Title → Set ℝ := fun l => segListUnion (outSegs (grantOrder.symm l))
  have hL_bundle : ∀ l : Title, IsCakeBundle (L l) :=
    fun l => isCakeBundle_segListUnion (hout_valid (grantOrder.symm l))
  have hL_disj : Pairwise (fun l₁ l₂ : Title => Disjoint (L l₁) (L l₂)) := by
    intro l₁ l₂ hne
    exact hout_disj (fun h => hne (grantOrder.symm.injective h))
  have hL_union : (⋃ l : Title, L l) = C := by
    rw [← hsegs_union, ← hout_union]
    ext x
    simp only [L, Set.mem_iUnion]
    constructor
    · rintro ⟨l, hx⟩
      exact ⟨grantOrder.symm l, hx⟩
    · rintro ⟨idx, hx⟩
      exact ⟨grantOrder idx, by simpa using hx⟩
  have hL_ref : ∀ l : Title, (V ref).val (L l) = (V ref).val C / (k : ℝ) := by
    intro l
    have h1 := hout_val (grantOrder.symm l)
    dsimp [quota] at h1
    rwa [hc_val ref] at h1
  have hobs_eq : ∀ (i : Fin n) (l : Title),
      lookupGrantVal rows i (grantOrder.symm l) = (V i).val (L l) :=
    fun i l => lookupGrantVal_eq hrows_fst hrows_val i (grantOrder.symm l)
  have hC_bundle : IsCakeBundle C := ⟨C_segs, hC_segs, rfl⟩
  have hC_meas : MeasurableSet C := hC_bundle.measurableSet
  have hB0_meas : MeasurableSet B_0 := hE_meas.union hC_meas
  have hCB0 : C ⊆ B_0 := Set.subset_union_right
  by_cases hfail :
      ∃ e ∈ G.edges,
        ¬ (|lookupGrantVal rows e.1 (grantOrder.symm e.2) - c_val e.1 / (k : ℝ)| ≤
            δ * B0_val e.1)
  · simp only [hfail, ↓reduceDIte]
    let e₀ := hfail.choose
    obtain ⟨he₀_edge, he₀_not_le⟩ := hfail.choose_spec
    have hstrict :
        δ * (V e₀.1).val B_0 < |(V e₀.1).val (L e₀.2) - (V e₀.1).val C / (k : ℝ)| := by
      have hlt := lt_of_not_ge he₀_not_le
      rwa [hobs_eq e₀.1 e₀.2, hc_val e₀.1, hB0_val e₀.1] at hlt
    have hL_sub_C : L e₀.2 ⊆ C := by
      rw [← hL_union]
      exact Set.subset_iUnion L e₀.2
    have hBi_pos : 0 < (V e₀.1).val B_0 := by
      by_contra hnot
      have hBi0 : (V e₀.1).val B_0 = 0 :=
        le_antisymm (not_lt.mp hnot) ((V e₀.1).val_nonneg B_0)
      have hCi0 : (V e₀.1).val C = 0 :=
        le_antisymm (hBi0 ▸ (V e₀.1).val_mono hCB0) ((V e₀.1).val_nonneg C)
      have hLi0 : (V e₀.1).val (L e₀.2) = 0 :=
        le_antisymm (hCi0 ▸ (V e₀.1).val_mono hL_sub_C) ((V e₀.1).val_nonneg _)
      rw [hBi0, hCi0, hLi0] at hstrict
      simp at hstrict
    refine ⟨hL_bundle, hL_disj, hL_union, hL_ref, he₀_edge, hstrict, hBi_pos, ?_⟩
    intro hCref_pos
    have hBref_pos : 0 < (V ref).val B_0 :=
      lt_of_lt_of_le hCref_pos ((V ref).val_mono hCB0)
    let Q := settlementFailureStat C (L e₀.2) k
    have hL_meas : MeasurableSet (L e₀.2) := (hL_bundle e₀.2).measurableSet
    have hQ_meas : Measurable Q := measurable_settlementFailureStat hC_meas hL_meas k
    have hQ_icc : ∀ x : ℝ, Q x ∈ Set.Icc (0 : ℝ) 1 :=
      settlementFailureStat_mem_Icc hL_sub_C hk1_nat
    obtain ⟨hint_ref, hmean_ref_fn⟩ :=
      settlementFailureStat_integral_and_mean (V ref) hB0_meas hC_meas hL_meas hL_sub_C hCB0 hk1_nat
    obtain ⟨hmean_ref_icc, hmean_ref_eq⟩ := hmean_ref_fn hBref_pos
    have hmean_ref_half : (∫ x in B_0, Q x ∂(V ref).measure) / (V ref).val B_0 = 1 / 2 := by
      rw [hmean_ref_eq, hL_ref e₀.2, sub_self, zero_div, add_zero]
    obtain ⟨hint_i, hmean_i_fn⟩ :=
      settlementFailureStat_integral_and_mean (V e₀.1) hB0_meas hC_meas hL_meas hL_sub_C hCB0 hk1_nat
    obtain ⟨hmean_i_icc, hmean_i_eq⟩ := hmean_i_fn hBi_pos
    let q_i := (∫ x in B_0, Q x ∂(V e₀.1).measure) / (V e₀.1).val B_0
    let q_ref := (∫ x in B_0, Q x ∂(V ref).measure) / (V ref).val B_0
    have hphys_gap : δ / 2 < |q_i - q_ref| := by
      dsimp [q_i, q_ref]
      rw [hmean_i_eq, hmean_ref_half]
      have hrew : (1 / 2 + ((V e₀.1).val (L e₀.2) - (V e₀.1).val C / (k : ℝ)) /
          (2 * (V e₀.1).val B_0)) - 1 / 2 =
          ((V e₀.1).val (L e₀.2) - (V e₀.1).val C / (k : ℝ)) / (2 * (V e₀.1).val B_0) := by
        ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * (V e₀.1).val B_0)]
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      linarith
    refine ⟨hBref_pos, hQ_icc, hmean_ref_half, hphys_gap, ?_⟩
    intro r_star w hr_pos hw_meas hw_bounds
    -- Effective integrals `U_i, U_ref ≥ r_* * v(B_0) > 0`
    have hU_pos_of : ∀ u : Fin n, 0 < (V u).val B_0 → 0 < ∫ x in B_0, w x ∂(V u).measure := by
      intro u hBu
      have hint_w : IntegrableOn w B_0 (V u).measure := by
        refine integrableOn_of_measurable_bounded (V u) hw_meas (M := 1) ?_ hB0_meas
        intro x hxB
        rw [abs_of_nonneg (le_trans hr_pos.le (hw_bounds x hxB).1)]
        exact (hw_bounds x hxB).2
      have hle := setIntegral_mono_on (integrable_const r_star) hint_w hB0_meas
        fun x hxB => (hw_bounds x hxB).1
      have hlhs : (∫ _x in B_0, r_star ∂(V u).measure) = r_star * (V u).val B_0 := by
        simp [CakeValuation.val, mul_comm]
      rw [hlhs] at hle
      exact lt_of_lt_of_le (mul_pos hr_pos hBu) hle
    have hUi_pos := hU_pos_of e₀.1 hBi_pos
    have hUref_pos := hU_pos_of ref hBref_pos
    have hqi_int : (∫ x in B_0, Q x ∂(V e₀.1).measure) = q_i * (V e₀.1).val B_0 := by
      dsimp [q_i]
      exact (div_mul_cancel₀ _ hBi_pos.ne').symm
    have hqref_int : (∫ x in B_0, Q x ∂(V ref).measure) = q_ref * (V ref).val B_0 := by
      dsimp [q_ref]
      exact (div_mul_cancel₀ _ hBref_pos.ne').symm
    let g_phys := |q_i - q_ref|
    have hg_pos : 0 < g_phys := lt_trans (half_pos hδ_pos) hphys_gap
    have hconv := unspent_account_measurement_conversion hB0_meas hB0_meas
      (Set.Subset.refl B_0) hr_pos hw_meas hQ_meas hw_bounds
      (fun x _ => hQ_icc x) (V e₀.1) (V ref) hmean_i_icc hmean_ref_icc
      hqi_int hqref_int hg_pos.le le_rfl hUi_pos hUref_pos
    refine ⟨convertedUnspentStat B_0 r_star w Q ((q_i + q_ref) / 2), hconv.1, ?_⟩
    have hge := hconv.2.2.2.2 rfl
    have hstrict_eff : r_star * δ / 4 < r_star * g_phys / 2 := by
      have : r_star * (δ / 2) < r_star * g_phys := mul_lt_mul_of_pos_left hphys_gap hr_pos
      linarith
    exact lt_of_lt_of_le hstrict_eff hge
  · simp only [hfail, ↓reduceDIte]
    push Not at hfail
    have hpass : ∀ i : Fin n, ∀ l : Title, (i, l) ∈ G.edges →
        |(V i).val (L l) - (V i).val C / (k : ℝ)| ≤ δ * (V i).val B_0 := by
      intro i l hil
      have h := hfail (i, l) hil
      rwa [hobs_eq i l, hc_val i, hB0_val i] at h
    refine ⟨hL_bundle, hL_disj, hL_union, hL_ref, hpass, ?_⟩
    intro A_pre M hM i
    have hM_pm := G.mem_perfectMatchings.mp hM
    have hi_edge : (i, M i) ∈ G.edges := hM_pm i
    have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hi_edge⟩
    let A_post : Fin n → Title → ℝ := fun i' l' => A_pre i' l' + (V i').val (L l')
    change G.rowShortfall A_post M i ≤ G.rowShortfall A_pre M i + 2 * δ * (V i).val B_0
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun l hl => ?_
    have hl_edge : (i, l) ∈ G.edges := G.mem_neighbors.mp hl
    have hpre_le : A_pre i l - A_pre i (M i) ≤ G.rowShortfall A_pre M i :=
      G.sub_le_rowShortfall A_pre M hl_edge
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte] at hpre_le
    have hbd_l := (abs_le.mp (hpass i l hl_edge)).2
    have hbd_M := (abs_le.mp (hpass i (M i) hi_edge)).1
    -- Nominal `v_i(C) / k` share cancels identically between `L l` and `L (M i)`!
    have hcancel :
        (A_post i l - A_post i (M i)) - (A_pre i l - A_pre i (M i)) =
          ((V i).val (L l) - (V i).val C / (k : ℝ)) -
            ((V i).val (L (M i)) - (V i).val C / (k : ℝ)) := by
      dsimp [A_post]
      ring
    linarith

/-! ### Post-Settlement Measured Witness Preservation, Continuation Budget, and Witness Margin -/

/-- **Measured-Return Quotient Normalization Cancellation**
(Section G.3, p. 64, lines 3056–3060):
When a child row's working-slot valuation `σ_m` on `E` is the `1 / v_a(W)`-rescaled valuation of
its supplying incoming reader `v_a` (`0 < v_a(W)`, `0 < ∫_E r d v_a`), the normalization factor
`1 / v_a(W)` cancels identically in the effective-mean quotient `(∫_E Q r d σ_m) / (∫_E r d σ_m)`.
Hence the two incoming witness readers `a₁, a₂` preserve the exact distinct means `mean₁ ≠ mean₂`
on `E`. -/
theorem measured_witness_quotient_normalization_cancels
    {num_a₁ den_a₁ w₁ num_a₂ den_a₂ w₂ mean₁ mean₂ : ℝ}
    (hw₁ : 0 < w₁) (hden₁ : 0 < den_a₁)
    (hw₂ : 0 < w₂) (hden₂ : 0 < den_a₂)
    (hm₁ : (num_a₁ / w₁) / (den_a₁ / w₁) = mean₁)
    (hm₂ : (num_a₂ / w₂) / (den_a₂ / w₂) = mean₂)
    (hne : mean₁ ≠ mean₂) :
    num_a₁ / den_a₁ = mean₁ ∧
    num_a₂ / den_a₂ = mean₂ ∧
    num_a₁ / den_a₁ ≠ num_a₂ / den_a₂ := by
  have hc₁ : (num_a₁ / w₁) / (den_a₁ / w₁) = num_a₁ / den_a₁ :=
    div_div_div_cancel_right₀ hw₁.ne' num_a₁ den_a₁
  have hc₂ : (num_a₂ / w₂) / (den_a₂ / w₂) = num_a₂ / den_a₂ :=
    div_div_div_cancel_right₀ hw₂.ne' num_a₂ den_a₂
  have _ := hden₁
  have _ := hden₂
  rw [hc₁] at hm₁
  rw [hc₂] at hm₂
  exact ⟨hm₁, hm₂, by rwa [hm₁, hm₂]⟩

/-- Depth-`j` continuation shortfall budget `u_j = (H + 2 - j) * ε_g`
(Section G.2, p. 62, line 2984; Section G.3, p. 64, line 3062). -/
def continuationBudget (H j : ℕ) (ε_g : ℝ) : ℝ :=
  ((H + 2 - j : ℕ) : ℝ) * ε_g

/-- **Graph Continuation Shortfall Step Identity and Entrance Fit**
(Section G.2, lines 2983–2986; Section G.3, lines 3061–3062):
For `j ≤ H + 1`:
1. `continuationBudget H (j + 1) ε_g + ε_g = continuationBudget H j ε_g` (`u_{j+1} + ε_g = u_j`).
2. When `1 ≤ j`, `H + 1 < k`, and `ε_g = τ₀ / (100 * k)` (`0 < τ₀`), `u_j < τ₀`.
3. If a child continuation has pre-settlement shortfall `≤ u_{j+1} * E_i` on `E` (no refunds,
   `0 < E_i`) and total restoration + reserve-settlement error `≤ ε_g * E_i`, its post-settlement
   normalized shortfall on `E` is at most `u_j`. -/
theorem continuation_shortfall_step_eq_u_j {H j : ℕ} (hj : j ≤ H + 1) (ε_g : ℝ) :
    continuationBudget H (j + 1) ε_g + ε_g = continuationBudget H j ε_g ∧
    (∀ {k : ℕ} {τ₀ : ℝ},
      1 ≤ j → H + 1 < k → 0 < τ₀ → ε_g = τ₀ / (100 * (k : ℝ)) →
      continuationBudget H j ε_g < τ₀) ∧
    (∀ {preShort err_new E_i : ℝ},
      0 < E_i →
      preShort ≤ continuationBudget H (j + 1) ε_g * E_i →
      err_new ≤ ε_g * E_i →
      (preShort + err_new) / E_i ≤ continuationBudget H j ε_g) := by
  have hsub_succ : (H + 2 - j : ℕ) = (H + 2 - (j + 1) : ℕ) + 1 := by omega
  have hstep : continuationBudget H (j + 1) ε_g + ε_g = continuationBudget H j ε_g := by
    unfold continuationBudget
    rw [hsub_succ, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hstep, ?_, ?_⟩
  · intro k τ₀ hj1 hHk hτ₀ hε_eq
    unfold continuationBudget
    rw [hε_eq]
    have hsub_le_k : (H + 2 - j : ℕ) ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    have hcast_le : ((H + 2 - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsub_le_k
    calc
      ((H + 2 - j : ℕ) : ℝ) * (τ₀ / (100 * (k : ℝ)))
        ≤ (k : ℝ) * (τ₀ / (100 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcast_le (by positivity)
      _ = τ₀ / 100 := by field_simp [hk_pos.ne']
      _ < τ₀ := by linarith
  · intro preShort err_new E_i hEi hpre herr
    have hsum : preShort + err_new ≤ continuationBudget H j ε_g * E_i := by
      rw [← hstep]
      linarith
    exact (div_le_iff₀ hEi).mpr hsum

/-- Depth-`j` general shortfall schedule `a_j = 8^{-j} * N^{-A}` (`N = 1000 * k`, Section G.2, line 2976). -/
noncomputable def generalDepthAllowance (k A j : ℕ) : ℝ :=
  ((8 : ℝ) ^ j)⁻¹ * ((1000 * (k : ℝ)) ^ A)⁻¹

/-- Under the Section G.2 tolerance schedule (`a_{j+1} = generalDepthAllowance k A (j + 1)` with
`1 ≤ A`, `ε_g = τ₀ / (100 * k)` with `0 ≤ τ₀ ≤ 1`, and `H + 1 < k`), the witness-margin loss
`a_{j+1} / k + ε_g` is strictly less than `1 / (H + 2)` (Section G.3, line 3064). -/
lemma g2_witness_loss_lt_inv_depth {H j k A : ℕ} {τ₀ : ℝ}
    (hHk : H + 1 < k) (_hA : 1 ≤ A) (_hτ0 : 0 ≤ τ₀) (hτ1 : τ₀ ≤ 1) :
    let a_next := generalDepthAllowance k A (j + 1)
    let ε_g := τ₀ / (100 * (k : ℝ))
    a_next / (k : ℝ) + ε_g < 1 / ((H : ℝ) + 2) := by
  intro a_next ε_g
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hH2_le_k : (H : ℝ) + 2 ≤ (k : ℝ) := by
    have : H + 2 ≤ k := by omega
    exact_mod_cast this
  have hN_ge1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have h8_le1 : ((8 : ℝ) ^ (j + 1))⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h1 : (8 : ℝ) ^ 1 ≤ (8 : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h1
  have hNA_le1 : ((1000 * (k : ℝ)) ^ A)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hN_ge1)
  have ha_le : a_next ≤ 1 / 8 := by
    dsimp [a_next, generalDepthAllowance]
    calc
      ((8 : ℝ) ^ (j + 1))⁻¹ * ((1000 * (k : ℝ)) ^ A)⁻¹
        ≤ (1 / 8) * 1 := mul_le_mul h8_le1 hNA_le1 (by positivity) (by norm_num)
      _ = 1 / 8 := mul_one _
  have h1 : a_next / (k : ℝ) ≤ (1 / 8) / (k : ℝ) :=
    div_le_div_of_nonneg_right ha_le hk_pos.le
  have h2 : ε_g ≤ (1 / 100) / (k : ℝ) := by
    dsimp [ε_g]
    have hrew : (1 / 100 : ℝ) / (k : ℝ) = 1 / (100 * (k : ℝ)) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hτ1 (by positivity)
  have hsum_lt : a_next / (k : ℝ) + ε_g < 1 / (k : ℝ) := by
    have hfrac : (1 / 8 : ℝ) / (k : ℝ) + (1 / 100 : ℝ) / (k : ℝ) = (27 / 200 : ℝ) / (k : ℝ) := by
      ring
    have hlt_k : (27 / 200 : ℝ) / (k : ℝ) < 1 / (k : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hk_pos
    linarith
  have hk_le_H2 : 1 / (k : ℝ) ≤ 1 / ((H : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) hH2_le_k
  exact lt_of_lt_of_le hsum_lt hk_le_H2

/-- **Post-Settlement Witness Margin Maintenance Theorem**
(Section G.3, p. 64, lines 3062–3065):
Whenever `a_{j+1} / k + ε_g ≤ 1 / (H + 2)` (in particular strictly under the G.2 schedule by
`g2_witness_loss_lt_inv_depth`), `γ_{j+1} - a_{j+1} / k - ε_g ≥ γ_j`. Consequently, any retired
deletion whose child guard lead was `(γ_{j+1} - a_{j+1} / k) * E_i` and whose total restoration +
settlement loss is at most `ε_g * E_i` (`0 ≤ E_i`) retains an incoming lead of at least
`(γ_{j+1} - a_{j+1} / k - ε_g) * E_i ≥ γ_j * E_i`. -/
theorem witness_margin_maintained_after_settlement
    (H j : ℕ) {a_next k ε_g : ℝ}
    (hloss_fit : a_next / k + ε_g ≤ 1 / ((H : ℝ) + 2)) :
    depthMargin H j ≤ depthMargin H (j + 1) - a_next / k - ε_g ∧
    (∀ {E_i preGuard loss_new : ℝ},
      0 ≤ E_i →
      (depthMargin H (j + 1) - a_next / k) * E_i ≤ preGuard →
      loss_new ≤ ε_g * E_i →
      (depthMargin H (j + 1) - a_next / k - ε_g) * E_i ≤ preGuard - loss_new ∧
      depthMargin H j * E_i ≤ preGuard - loss_new) := by
  have hstep := depthMargin_succ_sub H j
  have hmargin : depthMargin H j ≤ depthMargin H (j + 1) - a_next / k - ε_g := by linarith
  refine ⟨hmargin, ?_⟩
  intro E_i preGuard loss_new hEi hpre hloss
  have h1 : (depthMargin H (j + 1) - a_next / k - ε_g) * E_i ≤ preGuard - loss_new := by
    linarith
  have h2 : depthMargin H j * E_i ≤ (depthMargin H (j + 1) - a_next / k - ε_g) * E_i :=
    mul_le_mul_of_nonneg_right hmargin hEi
  exact ⟨h1, h2.trans h1⟩

end SectionG3

end LeanCubic.UpperBound
