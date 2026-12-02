import Cake.Cubic.MarketEquilibrium
import Cake.Cubic.MarketLinearSolve
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype

/-! A numerical clearing is reconstructible by enumerating Boolean
patterns and solving nonnegative linear systems on recorded values. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Matrix

noncomputable section

universe u v
variable {I : Type u} {P : Type v} [Fintype I] [Nonempty I] [Fintype P]

inductive Variable (I : Type u) (P : Type v)
  | scale (i : I)
  | price (p : P)
  | payment (i : I) (p : P)
  | dominanceSlack (i : I) (p : P)
  | tariffSlack (p : P)
  deriving DecidableEq, Fintype

inductive Constraint (I : Type u) (P : Type v)
  | dominance (i : I) (p : P)
  | support (i : I) (p : P)
  | priceRegion (p : P)
  | buyerBudget (i : I)
  | cellSupply (p : P)
  deriving DecidableEq, Fintype

structure Pattern (I : Type u) (P : Type v) where
  tight : I → P → Bool
  small : P → Bool

instance : Fintype (Pattern I P) := by
  classical
  exact Fintype.ofEquiv ((I → P → Bool) × (P → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.tight, p.small)
      left_inv := fun p => by cases p; rfl
      right_inv := fun p => by cases p; rfl }

/-- Domination, tightness, tariff-region, and conservation constraints.
The right-hand sides are explicit in `constraintRhs`. -/
def constraintMap (raw : I → P → ℝ) (flag : Pattern I P) :
    (Variable I P → ℝ) →ₗ[ℝ] (Constraint I P → ℝ) :=
  LinearMap.pi fun constraint =>
    match constraint with
    | .dominance i p =>
        LinearMap.proj (.price p) - raw i p • LinearMap.proj (.scale i) -
          LinearMap.proj (.dominanceSlack i p)
    | .support i p =>
        if flag.tight i p then LinearMap.proj (.dominanceSlack i p)
        else LinearMap.proj (.payment i p)
    | .priceRegion p =>
        if flag.small p then LinearMap.proj (.price p) + LinearMap.proj (.tariffSlack p)
        else LinearMap.proj (.price p) - LinearMap.proj (.tariffSlack p)
    | .buyerBudget i => ∑ p, LinearMap.proj (.payment i p)
    | .cellSupply p =>
        (∑ i, LinearMap.proj (.payment i p)) -
          (if flag.small p then (2 : ℝ) • LinearMap.proj (.price p) else LinearMap.proj (.price p))

def constraintRhs (a : ℝ) (flag : Pattern I P) : Constraint I P → ℝ
  | .dominance _ _ => 0
  | .support _ _ => 0
  | .priceRegion _ => a
  | .buyerBudget _ => budget I
  | .cellSupply p => if flag.small p then 0 else a

omit [Nonempty I] in
theorem constraintMap_apply (raw : I → P → ℝ) (flag : Pattern I P)
    (x : Variable I P → ℝ) (e : Constraint I P) :
    constraintMap raw flag x e =
      match e with
      | .dominance i p => x (.price p) - raw i p * x (.scale i) - x (.dominanceSlack i p)
      | .support i p => if flag.tight i p then x (.dominanceSlack i p) else x (.payment i p)
      | .priceRegion p => if flag.small p then x (.price p) + x (.tariffSlack p)
          else x (.price p) - x (.tariffSlack p)
      | .buyerBudget i => ∑ p, x (.payment i p)
      | .cellSupply p => (∑ i, x (.payment i p)) -
          (if flag.small p then 2 * x (.price p) else x (.price p)) := by
  cases e with
  | dominance i p => simp [constraintMap]
  | support i p => cases h : flag.tight i p <;> simp [constraintMap, h]
  | priceRegion p => cases h : flag.small p <;> simp [constraintMap, h]
  | buyerBudget i => simp [constraintMap, LinearMap.sum_apply]
  | cellSupply p => cases h : flag.small p <;> simp [constraintMap, h, LinearMap.sum_apply]

/-- Every clearing supplies a feasible reconstruction pattern. -/
theorem Table.exists_feasible_pattern (T : Table I P) {a : ℝ} (ha : 0 ≤ a) (E : T.Clearing a) :
    ∃ (flag : Pattern I P) (x : Variable I P → ℝ),
      (∀ v, 0 ≤ x v) ∧ constraintMap T.raw flag x = constraintRhs a flag ∧
      (∀ i p, flag.tight i p = true ↔ 0 < E.fraction i p * charge a (T.price E.scale p)) := by
  let price := T.price E.scale
  let flag : Pattern I P :=
    ⟨fun i p => decide (0 < E.fraction i p * charge a (price p)), fun p => decide (price p ≤ a)⟩
  let x : Variable I P → ℝ
    | .scale i => E.scale i
    | .price p => price p
    | .payment i p => E.fraction i p * charge a (price p)
    | .dominanceSlack i p => price p - E.scale i * T.raw i p
    | .tariffSlack p => if price p ≤ a then a - price p else price p - a
  have hcharge p : 0 ≤ charge a (price p) :=
    add_nonneg (E.price_nonneg p) (le_min (E.price_nonneg p) ha)
  refine ⟨flag, x, ?_, ?_, fun i p => by simp [flag, price]⟩
  · intro v
    cases v with
    | scale i => exact (E.scale_pos i).le
    | price p => exact E.price_nonneg p
    | payment i p => exact mul_nonneg (E.nonneg i p) (hcharge p)
    | dominanceSlack i p => exact sub_nonneg.mpr (T.scaled_le_price E.scale i p)
    | tariffSlack p =>
      dsimp only [x]
      split <;> rename_i h
      · exact sub_nonneg.mpr h
      · exact sub_nonneg.mpr (le_of_not_ge h)
  · funext e
    rw [constraintMap_apply]
    cases e with
    | dominance i p =>
      simp only [x, constraintRhs]
      ring
    | support i p =>
      dsimp [flag, x, constraintRhs]
      by_cases h : 0 < E.fraction i p * charge a (price p)
      · have hf : E.fraction i p ≠ 0 := fun hz => h.ne' (by simp [hz])
        simp [h, E.tight i p hf, price]
      · have hz : E.fraction i p * charge a (price p) = 0 :=
          le_antisymm (le_of_not_gt h) (mul_nonneg (E.nonneg i p) (hcharge p))
        simp [hz]
    | priceRegion p =>
      dsimp [flag, x, constraintRhs]
      by_cases h : price p ≤ a <;> simp [h]
    | buyerBudget i => exact E.spending i
    | cellSupply p =>
      simp only [flag, x, constraintRhs, ← Finset.sum_mul, E.complete, one_mul]
      by_cases h : price p ≤ a
      · simp [h, charge]
        ring
      · simp [h, charge, min_eq_right (le_of_not_ge h)]

def reconstructedScale (x : Variable I P → ℝ) (i : I) : ℝ := x (.scale i)

def reconstructedFraction (a : ℝ) (x : Variable I P → ℝ) (i : I) (p : P) : ℝ :=
  if 0 < charge a (x (.price p)) then x (.payment i p) / charge a (x (.price p)) else budget I

/-- A passing nonnegative solution reconstructs an exact clearing.
Positive price implies positive payments by some tight row; zero-price
columns can be distributed uniformly without changing any budget. -/
def Table.reconstruct (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (flag : Pattern I P) (x : Variable I P → ℝ) (hx : ∀ v, 0 ≤ x v)
    (h : constraintMap T.raw flag x = constraintRhs a flag) :
    {E : T.Clearing a // ∀ p, T.price E.scale p = x (.price p)} := by
  let scale := reconstructedScale x
  let π (p : P) := x (.price p)
  let pay (i : I) (p : P) := x (.payment i p)
  let f := reconstructedFraction a x
  have hdom i p : scale i * T.raw i p ≤ π p := by
    have hh := congr_fun h (.dominance i p)
    simp only [constraintMap_apply, constraintRhs] at hh
    exact (by
      have hslack := hx (.dominanceSlack i p)
      change x (.scale i) * T.raw i p ≤ x (.price p)
      linarith only [hh, hslack, mul_comm (x (.scale i)) (T.raw i p)])
  have htight i p (hp : pay i p ≠ 0) : scale i * T.raw i p = π p := by
    have hs := congr_fun h (.support i p)
    simp only [constraintMap_apply, constraintRhs] at hs
    have hd := congr_fun h (.dominance i p)
    simp only [constraintMap_apply, constraintRhs] at hd
    split at hs
    · change x (.scale i) * T.raw i p = x (.price p)
      linarith only [hs, hd, mul_comm (x (.scale i)) (T.raw i p)]
    · exact (hp hs).elim
  have hcol p : (∑ i, pay i p) = charge a (π p) := by
    have hs := congr_fun h (.cellSupply p)
    have hr := congr_fun h (.priceRegion p)
    simp only [constraintMap_apply, constraintRhs] at hs hr
    have hslack := hx (.tariffSlack p)
    cases hflag : flag.small p
    · simp only [hflag, Bool.false_eq_true, if_false] at hr hs
      have hb : a ≤ π p := by change a ≤ x (.price p); linarith only [hr, hslack]
      simp only [charge, min_eq_right hb]
      change (∑ i, x (.payment i p)) = x (.price p) + a
      linarith only [hs]
    · simp only [hflag, if_true] at hr hs
      have hb : π p ≤ a := by change x (.price p) ≤ a; linarith only [hr, hslack]
      simp only [charge, min_eq_left hb]
      change (∑ i, x (.payment i p)) = x (.price p) + x (.price p)
      linarith only [hs]
  have hcharge₀ (p : P) : 0 ≤ charge a (π p) :=
    add_nonneg (hx (.price p)) (le_min (hx (.price p)) ha)
  have pay_le_col (i : I) (p : P) : pay i p ≤ charge a (π p) := by
    rw [← hcol]
    exact Finset.single_le_sum (fun j _ => hx (.payment j p)) (Finset.mem_univ i)
  have pay_forces_price (i : I) (p : P) (hpay : 0 < pay i p) : 0 < π p := by
    by_contra! hp
    have hz : π p = 0 := le_antisymm hp (hx (.price p))
    have hc : charge a (π p) = 0 := by simp [charge, hz, ha]
    linarith only [hpay, hc, pay_le_col i p]
  have hscale (i : I) : 0 < scale i := by
    have hb := congr_fun h (.buyerBudget i)
    simp only [constraintMap_apply, constraintRhs] at hb
    have hpay : ∃ p, 0 < pay i p := by
      by_contra! hp
      have hn : (∑ p, pay i p) ≤ 0 := Finset.sum_nonpos fun p _ => hp p
      change (∑ p, pay i p) = budget I at hb
      linarith only [hn, hb, budget_pos (I := I)]
    obtain ⟨p, hp⟩ := hpay
    have hπ := pay_forces_price i p hp
    have htp := htight i p hp.ne'
    by_contra! hz
    have hzero : scale i = 0 := le_antisymm hz (hx (.scale i))
    rw [hzero, zero_mul] at htp
    exact hπ.ne' htp.symm
  have prices (p : P) : T.price scale p = π p := by
    refine le_antisymm (T.price_le scale p (fun i => hdom i p)) ?_
    by_cases hp : 0 < π p
    · have hpay : ∃ i, 0 < pay i p := by
        by_contra! hn
        have hsum : (∑ i, pay i p) ≤ 0 := Finset.sum_nonpos fun i _ => hn i
        have hpos : 0 < charge a (π p) := add_pos_of_pos_of_nonneg hp (le_min hp.le ha)
        linarith only [hsum, hcol p, hpos]
      obtain ⟨i, hi⟩ := hpay
      rw [← htight i p hi.ne']
      exact T.scaled_le_price scale i p
    · exact (le_of_not_gt hp).trans (T.price_nonneg scale (fun i => (hscale i).le) p)
  have hbudget (p : P) : (∑ _ : I, budget I) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm, budget_mul_count]
  refine ⟨{
    scale := scale
    fraction := f
    scale_pos := hscale
    nonneg := ?_
    complete := ?_
    tight := ?_
    spending := ?_
  }, prices⟩
  · intro i p
    unfold f reconstructedFraction
    split
    · rename_i h
      exact div_nonneg (hx (.payment i p)) h.le
    · exact budget_pos.le
  · intro p
    by_cases hp : 0 < charge a (π p)
    · change (∑ i, if 0 < charge a (π p) then pay i p / charge a (π p) else budget I) = 1
      simp only [if_pos hp]
      rw [← Finset.sum_div, hcol, div_self hp.ne']
    · change (∑ _ : I, if 0 < charge a (π p) then _ else budget I) = 1
      simpa only [if_neg hp] using hbudget p
  · intro i p hf
    rw [prices]
    by_cases hp : 0 < charge a (π p)
    · apply htight i p
      intro hz
      apply hf
      change (if 0 < charge a (π p) then pay i p / charge a (π p) else budget I) = 0
      simp [hp, hz]
    · have hz : π p = 0 := by
        by_contra hn
        have hπ : 0 < π p := (hx (.price p)).lt_of_ne (Ne.symm hn)
        exact hp (add_pos_of_pos_of_nonneg hπ (le_min hπ.le ha))
      apply le_antisymm (hdom i p)
      rw [hz]
      exact mul_nonneg (hscale i).le (T.raw_nonneg i p)
  · intro i
    have hrow := congr_fun h (.buyerBudget i)
    simp only [constraintMap_apply, constraintRhs] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [prices]
    change (if 0 < charge a (π p) then pay i p / charge a (π p) else budget I) *
      charge a (π p) = pay i p
    by_cases hp : 0 < charge a (π p)
    · rw [if_pos hp, div_mul_cancel₀ _ hp.ne']
    · have hzero : charge a (π p) = 0 := le_antisymm (le_of_not_gt hp) (hcharge₀ p)
      have hpay := pay_le_col i p
      rw [hzero] at hpay
      simp only [hzero, mul_zero]
      exact (le_antisymm hpay (hx (.payment i p))).symm

def Table.clearingFromFeasible (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (flag : Pattern I P) (x : Variable I P → ℝ) (hx : ∀ v, 0 ≤ x v)
    (h : constraintMap T.raw flag x = constraintRhs a flag) : T.Clearing a :=
  (T.reconstruct ha flag x hx h).val

theorem Table.clearingFromFeasible_price (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (flag : Pattern I P) (x : Variable I P → ℝ) (hx : ∀ v, 0 ≤ x v)
    (h : constraintMap T.raw flag x = constraintRhs a flag) (p : P) :
    T.price (T.clearingFromFeasible ha flag x hx h).scale p = x (.price p) :=
  (T.reconstruct ha flag x hx h).property p

end
end Cake.Cubic.Market
