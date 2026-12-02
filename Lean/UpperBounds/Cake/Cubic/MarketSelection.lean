import Cake.Cubic.MarketFlagSparsity
import Cake.Cubic.FiniteSelection

/-! Select a passing finite market candidate by recorded real comparisons.
The selected scales and fractions are Borel in the recorded table. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open MeasureTheory Matrix

noncomputable section
universe u v

variable {I : Type u} {P : Type v} [Fintype I] [Nonempty I] [Fintype P]
variable [DecidableEq I] [DecidableEq P]

structure Candidate (I : Type u) (P : Type v) where
  pattern : Pattern I P
  active : Finset (Variable I P)

instance : Fintype (Candidate I P) := by
  classical
  exact Fintype.ofEquiv (Pattern I P × Finset (Variable I P))
    { toFun := fun c => ⟨c.1, c.2⟩
      invFun := fun c => (c.pattern, c.active)
      left_inv := fun c => by cases c; rfl
      right_inv := fun c => by cases c; rfl }

def candidateVector (raw : I → P → ℝ) (a : ℝ) (c : Candidate I P) : Variable I P → ℝ :=
  linearCandidate (LinearMap.toMatrix' (constraintMap raw c.pattern))
    (constraintRhs a c.pattern) c.active

def candidatePasses (raw : I → P → ℝ) (a : ℝ) (c : Candidate I P) : Prop :=
  (∀ j, 0 ≤ candidateVector raw a c j) ∧
  constraintMap raw c.pattern (candidateVector raw a c) = constraintRhs a c.pattern ∧
  c.pattern.shared.card ≤ Fintype.card I - 1

theorem Table.exists_passing_candidate (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c : Candidate I P, candidatePasses T.raw a c := by
  obtain ⟨E⟩ := T.nonempty_clearing_of_nonneg ha
  obtain ⟨basic, hscale, hsparse⟩ := Table.Clearing.exists_sparse T E ha
  obtain ⟨flag, x, hn, hfeasible, hflag⟩ := T.exists_feasible_pattern ha basic
  have hsize : flag.shared.card ≤ Fintype.card I - 1 := by
    have hcov := flag.shared_le_positiveShared (fun p => charge a (T.price basic.scale p))
      basic.fraction (fun p => add_nonneg (basic.price_nonneg p) (le_min (basic.price_nonneg p) ha))
      basic.nonneg hflag
    rw [hscale] at hcov
    exact hcov.trans hsparse
  have hlinear :
      ∃ x : Variable I P → ℝ, (∀ j, 0 ≤ x j) ∧
        LinearMap.toMatrix' (constraintMap T.raw flag) *ᵥ x = constraintRhs a flag :=
    ⟨x, hn, by simpa only [LinearMap.toMatrix'_mulVec] using hfeasible⟩
  obtain ⟨S, hnonneg, hs⟩ := exists_linearCandidate_of_feasible _ _ hlinear
  exact ⟨⟨flag, S⟩, hnonneg, by simpa only [LinearMap.toMatrix'_mulVec, candidateVector] using hs, hsize⟩

def selectedVector (raw : I → P → ℝ) (a : ℝ) : Variable I P → ℝ :=
  Cake.Cubic.selectFirst (X := (I → P → ℝ) × ℝ)
    (fun c d => candidatePasses d.1 d.2 c)
    (fun c d => candidateVector d.1 d.2 c) (fun _ => 0)
    (Finset.univ : Finset (Candidate I P)).toList (raw, a)

theorem Table.selectedVector_feasible (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    ∃ pattern : Pattern I P, (∀ v, 0 ≤ selectedVector T.raw a v) ∧
      constraintMap T.raw pattern (selectedVector T.raw a) = constraintRhs a pattern ∧
      pattern.shared.card ≤ Fintype.card I - 1 := by
  obtain ⟨c, hc⟩ := T.exists_passing_candidate ha
  obtain ⟨c', _, hc', hchosen⟩ := Cake.Cubic.selectFirst_found
    (pass := fun c (d : (I → P → ℝ) × ℝ) => candidatePasses d.1 d.2 c)
    (value := fun c d => candidateVector d.1 d.2 c) (fallback := fun _ => 0)
    (Finset.univ : Finset (Candidate I P)).toList (T.raw, a) ⟨c, by simp, hc⟩
  change selectedVector T.raw a = candidateVector T.raw a c' at hchosen
  rw [hchosen]
  exact ⟨c'.pattern, hc'⟩

/-- A chosen clearing whose numeric fields are the finite-selection
formulas, even though the feasibility proof uses the existence theorem. -/
def Table.selectedClearing (T : Table I P) {a : ℝ} (ha : 0 ≤ a) : T.Clearing a :=
  let H := T.selectedVector_feasible ha
  T.clearingFromFeasible ha (Classical.choose H) (selectedVector T.raw a)
    (Classical.choose_spec H).1 (Classical.choose_spec H).2.1

theorem Table.selectedClearing_scale (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    (T.selectedClearing ha).scale = reconstructedScale (selectedVector T.raw a) := rfl

theorem Table.selectedClearing_fraction (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    (T.selectedClearing ha).fraction = reconstructedFraction a (selectedVector T.raw a) := rfl

theorem Table.selectedClearing_shared (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    let E := T.selectedClearing ha
    positiveShared (fun p => charge a (T.price E.scale p)) E.fraction ≤ Fintype.card I - 1 := by
  let H := T.selectedVector_feasible ha
  exact (T.clearingFromFeasible_shared ha (Classical.choose H) (selectedVector T.raw a)
    (Classical.choose_spec H).1 (Classical.choose_spec H).2.1).trans (Classical.choose_spec H).2.2

/-- Measurable numerical choice for the equal-budget regular-parent
market, with multipliers expressed in the original row units. -/
def selectedFisher (raw : I → P → ℝ) (hnonneg : ∀ i p, 0 ≤ raw i p)
    (hpositive : ∀ i, 0 < ∑ p, raw i p) : Fisher raw :=
  fisherFromNormalized raw hnonneg hpositive
    ((normalizedTable raw hnonneg hpositive).selectedClearing (a := 0) le_rfl)

theorem selectedFisher_shared (raw : I → P → ℝ) (hnonneg : ∀ i p, 0 ≤ raw i p)
    (hpositive : ∀ i, 0 < ∑ p, raw i p) :
    let F := selectedFisher raw hnonneg hpositive
    positiveShared F.price F.fraction ≤ Fintype.card I - 1 := by
  let T := normalizedTable raw hnonneg hpositive
  let E := T.selectedClearing (a := 0) le_rfl
  change positiveShared (T.price E.scale) E.fraction ≤ Fintype.card I - 1
  have hc (p : P) : charge 0 (T.price E.scale p) = T.price E.scale p := by
    simp [charge, min_eq_right (E.price_nonneg p)]
  have h := T.selectedClearing_shared (a := 0) le_rfl
  change positiveShared (fun p => charge 0 (T.price E.scale p)) E.fraction ≤ _ at h
  simpa only [hc] using h

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty I] [DecidableEq I] [DecidableEq P] in
theorem measurable_constraintMap_apply (raw : Ω → I → P → ℝ) (flag : Pattern I P)
    (x : Ω → Variable I P → ℝ) (hraw : ∀ i p, Measurable (fun ω => raw ω i p))
    (hx : ∀ j, Measurable (fun ω => x ω j)) (e : Constraint I P) :
    Measurable (fun ω => constraintMap (raw ω) flag (x ω) e) := by
  simp only [constraintMap_apply]
  cases e with
  | dominance i p =>
    exact ((hx (.price p)).sub ((hraw i p).mul (hx (.scale i)))).sub
      (hx (.dominanceSlack i p))
  | support i p =>
    cases h : flag.tight i p
    · simpa [h] using hx (.payment i p)
    · simpa [h] using hx (.dominanceSlack i p)
  | priceRegion p =>
    cases h : flag.small p
    · simp only [h, Bool.false_eq_true, if_false]
      exact (hx (.price p)).sub (hx (.tariffSlack p))
    · simp only [h, if_true]
      exact (hx (.price p)).add (hx (.tariffSlack p))
  | buyerBudget i => exact Finset.measurable_sum _ fun p _ => hx (.payment i p)
  | cellSupply p =>
    have hsum : Measurable (fun ω => ∑ i, x ω (.payment i p)) :=
      Finset.measurable_sum _ fun i _ => hx (.payment i p)
    cases h : flag.small p
    · simp only [h, Bool.false_eq_true, if_false]
      exact hsum.sub (hx (.price p))
    · simp only [h, if_true]
      exact hsum.sub ((measurable_const (a := (2 : ℝ))).mul (hx (.price p)))

omit [Nonempty I] [Fintype P] [DecidableEq I] [DecidableEq P] in
theorem measurable_constraintRhs (a : Ω → ℝ) (flag : Pattern I P)
    (ha : Measurable a) (e : Constraint I P) :
    Measurable (fun ω => constraintRhs (a ω) flag e) := by
  cases e with
  | cellSupply p => cases h : flag.small p <;> simp [constraintRhs, h, ha, measurable_const]
  | _ => simp [constraintRhs, ha, measurable_const]

omit [Nonempty I] in
theorem measurable_candidateVector (raw : Ω → I → P → ℝ) (a : Ω → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p)) (ha : Measurable a)
    (c : Candidate I P) (v : Variable I P) :
    Measurable (fun ω => candidateVector (raw ω) (a ω) c v) := by
  apply measurable_linearCandidate
  · intro e j
    simp only [LinearMap.toMatrix'_apply]
    exact measurable_constraintMap_apply raw c.pattern (fun _ => Pi.single j 1)
      hraw (fun _ => measurable_const) e
  · exact measurable_constraintRhs a c.pattern ha

theorem measurableSet_candidatePasses (raw : Ω → I → P → ℝ) (a : Ω → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p)) (ha : Measurable a)
    (c : Candidate I P) :
    MeasurableSet {ω | candidatePasses (raw ω) (a ω) c} := by
  rw [show {ω | candidatePasses (raw ω) (a ω) c} =
      ((⋂ v, {ω | 0 ≤ candidateVector (raw ω) (a ω) c v}) ∩
      (⋂ e, {ω | constraintMap (raw ω) c.pattern (candidateVector (raw ω) (a ω) c) e =
        constraintRhs (a ω) c.pattern e})) ∩
        setOf (fun _ : Ω => c.pattern.shared.card ≤ Fintype.card I - 1)
        by ext ω; simp [candidatePasses, funext_iff, and_assoc]]
  refine MeasurableSet.inter ((MeasurableSet.iInter fun v => measurableSet_le measurable_const
    (measurable_candidateVector raw a hraw ha c v)).inter ?_) ?_
  · exact MeasurableSet.iInter fun e => measurableSet_eq_fun
      (measurable_constraintMap_apply raw c.pattern _ hraw
        (measurable_candidateVector raw a hraw ha c) e)
      (measurable_constraintRhs a c.pattern ha e)
  · by_cases h : c.pattern.shared.card ≤ Fintype.card I - 1 <;> simp [h]

theorem measurable_selectedVector (raw : Ω → I → P → ℝ) (a : Ω → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p)) (ha : Measurable a)
    (v : Variable I P) : Measurable (fun ω => selectedVector (raw ω) (a ω) v) := by
  let Data := (I → P → ℝ) × ℝ
  have input : Measurable (fun ω : Ω => ((raw ω, a ω) : Data)) :=
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun p => hraw i p).prodMk ha
  have htable (i : I) (p : P) : Measurable (fun d : Data => d.1 i p) := by
    have hrow : Measurable (fun d : Data => d.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact (measurable_pi_apply p).comp hrow
  have hsel := Cake.Cubic.measurable_selectFirst
    (measurableSet_candidatePasses (fun d : Data => d.1) Prod.snd htable measurable_snd)
    (fun c => measurable_pi_lambda _ (measurable_candidateVector
      (fun d : Data => d.1) Prod.snd htable measurable_snd c))
    (measurable_const (a := (0 : Variable I P → ℝ))) (Finset.univ : Finset (Candidate I P)).toList
  exact (measurable_pi_apply v).comp (hsel.comp input)

theorem measurable_selectedFraction (raw : Ω → I → P → ℝ) (a : Ω → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p)) (ha : Measurable a) (i : I) (p : P) :
    Measurable (fun ω => reconstructedFraction (a ω) (selectedVector (raw ω) (a ω)) i p) := by
  have hprice := measurable_selectedVector raw a hraw ha (.price p)
  have hpay := measurable_selectedVector raw a hraw ha (.payment i p)
  have hcharge : Measurable (fun ω => charge (a ω) (selectedVector (raw ω) (a ω) (.price p))) :=
    hprice.add (hprice.min ha)
  exact (hpay.div hcharge).ite (measurableSet_lt measurable_const hcharge) measurable_const

omit [Fintype I] [Nonempty I] [DecidableEq I] [DecidableEq P] in
theorem measurable_normalizedRows (raw : Ω → I → P → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p)) (i : I) (p : P) :
    Measurable (fun ω => normalizedRows (raw ω) i p) :=
  (hraw i p).div (Finset.measurable_sum _ fun q _ => hraw i q)

theorem measurable_selectedFisher_scale (raw : Ω → I → P → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p))
    (hnonneg : ∀ ω i p, 0 ≤ raw ω i p) (hpositive : ∀ ω i, 0 < ∑ p, raw ω i p) (i : I) :
    Measurable (fun ω => (selectedFisher (raw ω) (hnonneg ω) (hpositive ω)).scale i) :=
  (measurable_selectedVector (fun ω => normalizedRows (raw ω)) (fun _ => 0)
      (measurable_normalizedRows raw hraw) measurable_const (.scale i)).div
    (Finset.measurable_sum _ fun p _ => hraw i p)

theorem measurable_selectedFisher_fraction (raw : Ω → I → P → ℝ)
    (hraw : ∀ i p, Measurable (fun ω => raw ω i p))
    (hnonneg : ∀ ω i p, 0 ≤ raw ω i p) (hpositive : ∀ ω i, 0 < ∑ p, raw ω i p) (i : I) (p : P) :
    Measurable (fun ω => (selectedFisher (raw ω) (hnonneg ω) (hpositive ω)).fraction i p) :=
  measurable_selectedFraction (fun ω => normalizedRows (raw ω)) (fun _ => 0)
    (measurable_normalizedRows raw hraw) measurable_const i p

end Measurable
end
end Cake.Cubic.Market
