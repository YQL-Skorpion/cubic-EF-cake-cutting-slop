import Cake.Cubic.MarketEquilibrium

/-! The equal-budget market used on the regular parents in Lemma 8.
Unlike the price-refinement market it charges the ordinary price. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

structure Fisher (raw : I → P → ℝ) where
  scale : I → ℝ
  price : P → ℝ
  fraction : I → P → ℝ
  scale_pos : ∀ i, 0 < scale i
  fraction_nonneg : ∀ i p, 0 ≤ fraction i p
  fraction_total : ∀ p, ∑ i, fraction i p = 1
  scaled_le_price : ∀ i p, scale i * raw i p ≤ price p
  price_attained : ∀ p, ∃ i, scale i * raw i p = price p
  fraction_tight : ∀ i p, fraction i p ≠ 0 → scale i * raw i p = price p
  spending : ∀ i, ∑ p, fraction i p * price p = budget I

def normalizedRows (raw : I → P → ℝ) (i : I) (p : P) : ℝ :=
  raw i p / ∑ q, raw i q

def normalizedTable (raw : I → P → ℝ) (hnonneg : ∀ i p, 0 ≤ raw i p)
    (hpositive : ∀ i, 0 < ∑ p, raw i p) : Table I P where
  raw := normalizedRows raw
  raw_nonneg i p := div_nonneg (hnonneg i p) (hpositive i).le
  raw_total i := by simp only [normalizedRows, ← Finset.sum_div, div_self (hpositive i).ne']

/-- Reexpress a normalized ordinary clearing in the original raw rows. -/
def fisherFromNormalized (raw : I → P → ℝ) (hnonneg : ∀ i p, 0 ≤ raw i p)
    (hpositive : ∀ i, 0 < ∑ p, raw i p)
    (E : (normalizedTable raw hnonneg hpositive).Clearing 0) : Fisher raw := by
  let total i := ∑ p, raw i p
  let T := normalizedTable raw hnonneg hpositive
  let scale i := E.scale i / total i
  have hscaled (i : I) (p : P) : scale i * raw i p = E.scale i * T.raw i p := by
    dsimp [scale, T, normalizedTable, normalizedRows, total]
    ring
  refine {
    scale := scale
    price := T.price E.scale
    fraction := E.fraction
    scale_pos := fun i => div_pos (E.scale_pos i) (hpositive i)
    fraction_nonneg := E.nonneg
    fraction_total := E.complete
    scaled_le_price := fun i p => (hscaled i p).trans_le (T.scaled_le_price E.scale i p)
    price_attained := ?_
    fraction_tight := fun i p h => (hscaled i p).trans (E.tight i p h)
    spending := ?_
  }
  · intro p
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset I))
      Finset.univ_nonempty (fun i => E.scale i * T.raw i p)
    exact ⟨i, (hscaled i p).trans hi.symm⟩
  · intro i
    have h (p : P) : charge 0 ((normalizedTable raw hnonneg hpositive).price E.scale p) =
        (normalizedTable raw hnonneg hpositive).price E.scale p := by
      unfold charge
      rw [min_eq_right (E.price_nonneg p), add_zero]
    simpa only [h] using E.spending i

/-- A finite nonnegative table with positive row totals clears at equal
budgets. The multiplier returned is relative to the original raw row. -/
theorem nonempty_fisher (raw : I → P → ℝ) (hnonneg : ∀ i p, 0 ≤ raw i p)
    (hpositive : ∀ i, 0 < ∑ p, raw i p) : Nonempty (Fisher raw) :=
  ⟨fisherFromNormalized raw hnonneg hpositive
    ((normalizedTable raw hnonneg hpositive).nonempty_clearing_of_nonneg (a := 0) le_rfl).some⟩

namespace Fisher
variable {raw : I → P → ℝ} (E : Fisher raw)

def value (i j : I) : ℝ := ∑ p, E.fraction j p * raw i p

omit [Nonempty I] in
theorem scale_mul_value_le (i j : I) : E.scale i * E.value i j ≤ budget I := by
  rw [← E.spending j, value, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  calc
    E.scale i * (E.fraction j p * raw i p) = E.fraction j p * (E.scale i * raw i p) := by ring
    _ ≤ E.fraction j p * E.price p :=
      mul_le_mul_of_nonneg_left (E.scaled_le_price i p) (E.fraction_nonneg j p)

omit [Nonempty I] in
theorem scale_mul_own_value (i : I) : E.scale i * E.value i i = budget I := by
  rw [← E.spending i, value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hz : E.fraction i p = 0
  · simp [hz]
  · rw [← E.fraction_tight i p hz]
    ring

omit [Nonempty I] in
theorem envyFree (i j : I) : E.value i j ≤ E.value i i := by
  apply le_of_mul_le_mul_left _ (E.scale_pos i)
  rw [E.scale_mul_own_value]
  exact E.scale_mul_value_le i j

omit [Nonempty I] in
theorem sum_values (i : I) : (∑ j, E.value i j) = ∑ p, raw i p := by
  unfold value
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul, E.fraction_total, one_mul]

theorem own_value_lower_bound (i : I) :
    budget I * (∑ p, raw i p) ≤ E.value i i := by
  have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset I)) => E.envyFree i j
  rw [E.sum_values, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (budget_pos (I := I)).le
  rwa [← mul_assoc, budget_mul_count, one_mul] at h'

def referenceValue (reference : P → ℝ) (j : I) : ℝ :=
  ∑ p, E.fraction j p * reference p

omit [Nonempty I] in
theorem sum_referenceValue (reference : P → ℝ) :
    (∑ j, E.referenceValue reference j) = ∑ p, reference p := by
  unfold referenceValue
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul, E.fraction_total, one_mul]

omit [Nonempty I] in
theorem value_comparable (reference : P → ℝ)
    (hlo : ∀ i p, reference p / 2 ≤ raw i p) (hhi : ∀ i p, raw i p ≤ 2 * reference p)
    (i j : I) :
    E.referenceValue reference j / 2 ≤ E.value i j ∧
    E.value i j ≤ 2 * E.referenceValue reference j := by
  constructor
  · unfold referenceValue value
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p _ => ?_
    have h := mul_le_mul_of_nonneg_left (hlo i p) (E.fraction_nonneg j p)
    linarith only [h]
  · unfold referenceValue value
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h := mul_le_mul_of_nonneg_left (hhi i p) (E.fraction_nonneg j p)
    linarith only [h]

theorem referenceValue_upper_bound (reference : P → ℝ)
    (hlo : ∀ i p, reference p / 2 ≤ raw i p) (hhi : ∀ i p, raw i p ≤ 2 * reference p)
    (href : (∑ p, reference p) ≤ 1) (j : I) :
    E.referenceValue reference j ≤ 4 * budget I := by
  have hb (i : I) : E.referenceValue reference j / 4 ≤ E.referenceValue reference i := by
    have h₁ := (E.value_comparable reference hlo hhi i j).1
    have h₂ := E.envyFree i j
    have h₃ := (E.value_comparable reference hlo hhi i i).2
    linarith only [h₁, h₂, h₃]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) => hb i
  rw [E.sum_referenceValue, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h := mul_le_mul_of_nonneg_left (hsum.trans href) (budget_pos (I := I)).le
  rw [← mul_assoc, budget_mul_count, one_mul, mul_one] at h
  linarith only [h]

/-- Explicit absolute bounds for the scalings on regular parents. -/
theorem regular_scale_bounds (reference : P → ℝ)
    (hlo : ∀ i p, reference p / 2 ≤ raw i p) (hhi : ∀ i p, raw i p ≤ 2 * reference p)
    (href : (∑ p, reference p) ≤ 1) (hmass : ∀ i, 1 / 2 ≤ ∑ p, raw i p)
    (i : I) : 1 / 8 ≤ E.scale i ∧ E.scale i ≤ 2 := by
  have hbottom : budget I / 2 ≤ E.value i i := by
    have h := mul_le_mul_of_nonneg_left (hmass i) (budget_pos (I := I)).le
    linarith only [h, E.own_value_lower_bound i]
  have htop : E.value i i ≤ 8 * budget I := by
    linarith only [(E.value_comparable reference hlo hhi i i).2,
      E.referenceValue_upper_bound reference hlo hhi href i]
  have hbottom' := mul_le_mul_of_nonneg_left hbottom (E.scale_pos i).le
  have htop' := mul_le_mul_of_nonneg_left htop (E.scale_pos i).le
  rw [E.scale_mul_own_value] at hbottom' htop'
  constructor
  · apply le_of_mul_le_mul_right _ (budget_pos (I := I))
    linarith only [htop']
  · apply le_of_mul_le_mul_right _ (budget_pos (I := I))
    linarith only [hbottom']

theorem regular_price_bounds (reference : P → ℝ) (href₀ : ∀ p, 0 ≤ reference p)
    (hlo : ∀ i p, reference p / 2 ≤ raw i p) (hhi : ∀ i p, raw i p ≤ 2 * reference p)
    (href : (∑ p, reference p) ≤ 1) (hmass : ∀ i, 1 / 2 ≤ ∑ p, raw i p)
    (p : P) : reference p / 16 ≤ E.price p ∧ E.price p ≤ 4 * reference p := by
  have mid (i : I) : reference p / 16 ≤ E.scale i * raw i p ∧
      E.scale i * raw i p ≤ 4 * reference p := by
    have h := E.regular_scale_bounds reference hlo hhi href hmass i
    constructor
    · have hmul := mul_le_mul h.1 (hlo i p) (by linarith [href₀ p]) (E.scale_pos i).le
      linarith only [hmul]
    · have hmul := mul_le_mul h.2 (hhi i p) (by linarith [href₀ p, hlo i p]) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hmul]
  obtain ⟨i, hi⟩ := E.price_attained p
  simpa only [← hi] using mid i

end Fisher
end
end Cake.Cubic.Market
