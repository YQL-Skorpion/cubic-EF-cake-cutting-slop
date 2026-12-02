import Cake.Cubic.MarketScalar

/-! The finite price potential and its quantitative lower bound. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section

/-- A bank priced in every row. Cells of zero value can be retained in the table. -/
structure Table (I P : Type*) [Fintype P] where
  raw : I → P → ℝ
  raw_nonneg : ∀ i p, 0 ≤ raw i p
  raw_total : ∀ i, ∑ p, raw i p = 1

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

def budget (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ)⁻¹

theorem budget_pos : 0 < budget I := by
  unfold budget
  have h : 0 < Fintype.card I := Fintype.card_pos
  positivity

def Table.price (T : Table I P) (scale : I → ℝ) (p : P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => scale i * T.raw i p

theorem Table.scaled_le_price (T : Table I P) (scale : I → ℝ) (i : I) (p : P) :
    scale i * T.raw i p ≤ T.price scale p :=
  Finset.le_sup' (f := fun j => scale j * T.raw j p) (Finset.mem_univ i)

theorem Table.price_le (T : Table I P) (scale : I → ℝ) (p : P) {z : ℝ}
    (h : ∀ i, scale i * T.raw i p ≤ z) : T.price scale p ≤ z :=
  Finset.sup'_le _ _ fun i _ => h i

theorem Table.price_nonneg (T : Table I P) (scale : I → ℝ)
    (h : ∀ i, 0 ≤ scale i) (p : P) : 0 ≤ T.price scale p := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact (mul_nonneg (h i) (T.raw_nonneg i p)).trans (T.scaled_le_price scale i p)

theorem Table.scale_le_total_price (T : Table I P) (scale : I → ℝ) (i : I) :
    scale i ≤ ∑ p, T.price scale p := by
  calc
    scale i = ∑ p, scale i * T.raw i p := by rw [← Finset.mul_sum, T.raw_total, mul_one]
    _ ≤ ∑ p, T.price scale p := Finset.sum_le_sum fun p _ => T.scaled_le_price scale i p

def Table.potential (T : Table I P) (a : ℝ) (scale : I → ℝ) : ℝ :=
  (∑ p, tariff a (T.price scale p)) - budget I * ∑ i, Real.log (scale i)

/-- Tight fractions satisfying the first-order spending equations. Zero-price
cells may carry arbitrary fractions, which contribute zero spending. -/
structure Table.Clearing (T : Table I P) (a : ℝ) where
  scale : I → ℝ
  fraction : I → P → ℝ
  scale_pos : ∀ i, 0 < scale i
  nonneg : ∀ i p, 0 ≤ fraction i p
  complete : ∀ p, ∑ i, fraction i p = 1
  tight : ∀ i p, fraction i p ≠ 0 → scale i * T.raw i p = T.price scale p
  spending : ∀ i, ∑ p, fraction i p * charge a (T.price scale p) = budget I

namespace Table.Clearing

variable {T : Table I P} {a : ℝ} (E : T.Clearing a)

def spend (i : I) : ℝ := ∑ p, E.fraction i p * T.price E.scale p

theorem price_nonneg (p : P) : 0 ≤ T.price E.scale p :=
  T.price_nonneg E.scale (fun i => (E.scale_pos i).le) p

theorem spend_bounds (ha : 0 < a) (i : I) : budget I / 2 ≤ E.spend i ∧ E.spend i ≤ budget I := by
  constructor
  · rw [div_le_iff₀ (by norm_num), ← E.spending i, spend, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    calc
      E.fraction i p * charge a (T.price E.scale p) ≤
          E.fraction i p * (2 * T.price E.scale p) := by
        apply mul_le_mul_of_nonneg_left _ (E.nonneg i p)
        unfold charge
        linarith [min_le_left (T.price E.scale p) a]
      _ = E.fraction i p * T.price E.scale p * 2 := by ring
  · rw [spend, ← E.spending i]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (E.nonneg i p)
    unfold charge
    linarith [le_min (E.price_nonneg p) ha.le]

theorem total_price_eq_spend : (∑ p, T.price E.scale p) = ∑ i, E.spend i := by
  unfold spend
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul, E.complete, one_mul]

theorem total_price_bounds (ha : 0 < a) :
    1 / 2 ≤ (∑ p, T.price E.scale p) ∧ (∑ p, T.price E.scale p) ≤ 1 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card I := Fintype.card_pos
    positivity
  have hlow : (∑ _ : I, budget I / 2) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, budget]
    field_simp
  have hhigh : (∑ _ : I, budget I) = 1 := by
    simp [budget, hcard]
  rw [E.total_price_eq_spend, ← hlow, ← hhigh]
  exact ⟨Finset.sum_le_sum fun i _ => (E.spend_bounds ha i).1,
    Finset.sum_le_sum fun i _ => (E.spend_bounds ha i).2⟩

theorem scale_bounds (ha : 0 < a) (i : I) : budget I / 2 ≤ E.scale i ∧ E.scale i ≤ 1 := by
  refine ⟨(E.spend_bounds ha i).1.trans ?_,
    (T.scale_le_total_price E.scale i).trans (E.total_price_bounds ha).2⟩
  calc
    E.spend i = ∑ p, E.fraction i p * (E.scale i * T.raw i p) := by
      unfold spend
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hf : E.fraction i p = 0
      · simp [hf]
      · rw [E.tight i p hf]
    _ ≤ ∑ p, E.scale i * T.raw i p := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hf : E.fraction i p ≤ 1 := by
        rw [← E.complete p]
        exact Finset.single_le_sum (fun j _ => E.nonneg j p) (Finset.mem_univ i)
      simpa using mul_le_mul_of_nonneg_right hf
        (mul_nonneg (E.scale_pos i).le (T.raw_nonneg i p))
    _ = E.scale i := by rw [← Finset.mul_sum, T.raw_total, mul_one]

theorem potential_nonneg (ha : 0 < a) : 0 ≤ T.potential a E.scale := by
  unfold Table.potential
  have hp : 0 ≤ ∑ p, tariff a (T.price E.scale p) :=
    Finset.sum_nonneg fun p _ => (E.price_nonneg p).trans (price_le_tariff ha (E.price_nonneg p))
  have hl : (∑ i, Real.log (E.scale i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Real.log_nonpos (E.scale_pos i).le (E.scale_bounds ha i).2
  exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos budget_pos.le hl).trans hp)

/-- A priced clearing table supplies a global quantitative lower bound.
In particular the certified scale minimizes the potential on positive scales. -/
theorem potential_gap (ha : 0 < a) (scale' : I → ℝ) (hscale' : ∀ i, 0 < scale' i) :
    (∑ i, E.spend i *
      (scale' i / E.scale i - 1 - Real.log (scale' i / E.scale i))) ≤
      T.potential a scale' - T.potential a E.scale := by
  let r i := scale' i / E.scale i
  let gap i := r i - 1 - Real.log (r i)
  let contribution i p := T.price E.scale p * gap i + charge a (T.price E.scale p) * Real.log (r i)
  have hr i : 0 < r i := div_pos (hscale' i) (E.scale_pos i)
  have tight_bound (i : I) (p : P) (h : E.fraction i p ≠ 0) :
      contribution i p ≤ tariff a (T.price scale' p) - tariff a (T.price E.scale p) := by
    have hscaled : r i * T.price E.scale p = scale' i * T.raw i p := by
      rw [← E.tight i p h]
      unfold r
      field_simp [(E.scale_pos i).ne']
    calc
      contribution i p ≤ tariff a (r i * T.price E.scale p) -
          tariff a (T.price E.scale p) := tariff_support ha (E.price_nonneg p) (hr i)
      _ ≤ _ := by
        rw [hscaled]
        exact sub_le_sub_right (tariff_mono ha (T.scaled_le_price scale' i p)) _
  have hcell (p : P) : (∑ i, E.fraction i p * contribution i p) ≤
      tariff a (T.price scale' p) - tariff a (T.price E.scale p) := by
    calc
      (∑ i, E.fraction i p * contribution i p) ≤
          ∑ i, E.fraction i p * (tariff a (T.price scale' p) - tariff a (T.price E.scale p)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : E.fraction i p = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (tight_bound i p h) (E.nonneg i p)
      _ = _ := by rw [← Finset.sum_mul, E.complete, one_mul]
  have hrow (i : I) : (∑ p, E.fraction i p * contribution i p) =
      E.spend i * gap i + budget I * Real.log (r i) := by
    simp only [contribution, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
      spend, E.spending i]
  have hs := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset P)) => hcell p
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hrow i),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have hlog : (∑ i, Real.log (r i)) = (∑ i, Real.log (scale' i)) - ∑ i, Real.log (E.scale i) := by
    simp only [r, Real.log_div (hscale' _).ne' (E.scale_pos _).ne', Finset.sum_sub_distrib]
  rw [hlog, mul_sub] at hs
  unfold Table.potential
  change (∑ i, E.spend i * gap i) ≤ _
  linarith only [hs]

theorem minimizes (ha : 0 < a) (scale' : I → ℝ) (hscale' : ∀ i, 0 < scale' i) :
    T.potential a E.scale ≤ T.potential a scale' := by
  have hnonneg : (0 : ℝ) ≤ ∑ i, E.spend i *
      (scale' i / E.scale i - 1 - Real.log (scale' i / E.scale i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_
      (logarithmic_gap_nonneg (div_pos (hscale' i) (E.scale_pos i)))
    exact (div_nonneg budget_pos.le (by norm_num)).trans (E.spend_bounds ha i).1
  exact sub_nonneg.mp (hnonneg.trans (E.potential_gap ha scale' hscale'))

end Table.Clearing
end
end Cake.Cubic.Market
