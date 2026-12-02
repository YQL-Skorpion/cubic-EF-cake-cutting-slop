import Cake.Cubic.MarketPotential

/-! One refinement step of the market potential, with explicit constants. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P] [DecidableEq P]

/-- Split the cell `s`. The new index `none` has value `left`; the old
index `some s` carries the balance. All other cells are unchanged. -/
def Table.split (T : Table I P) (s : P) (left : I → ℝ)
    (h₀ : ∀ i, 0 ≤ left i) (h₁ : ∀ i, left i ≤ T.raw i s) : Table I (Option P) where
  raw i p := p.elim (left i) fun p => T.raw i p - if p = s then left i else 0
  raw_nonneg i p := by
    cases p with
    | none => exact h₀ i
    | some p =>
      change 0 ≤ T.raw i p - if p = s then left i else 0
      split
      · rename_i h
        subst p
        exact sub_nonneg.mpr (h₁ i)
      · simpa using T.raw_nonneg i p
  raw_total i := by
    simp [Fintype.sum_option, Finset.sum_sub_distrib, T.raw_total]

section
variable (T : Table I P) (s : P) (left : I → ℝ)
  (h₀ : ∀ i, 0 ≤ left i) (h₁ : ∀ i, left i ≤ T.raw i s)

local notation "T'" => T.split s left h₀ h₁

theorem Table.split_price_unchanged (scale : I → ℝ) {p : P} (hp : p ≠ s) :
    (T').price scale (some p) = T.price scale p := by
  simp [Table.price, Table.split, hp]

theorem Table.split_prices_cover (scale : I → ℝ) :
    T.price scale s ≤ (T').price scale none + (T').price scale (some s) := by
  apply T.price_le
  intro i
  have hfirst := (T').scaled_le_price scale i none
  have hlast := (T').scaled_le_price scale i (some s)
  change scale i * left i ≤ _ at hfirst
  change scale i * (T.raw i s - if s = s then left i else 0) ≤ _ at hlast
  simp only [if_true] at hlast
  linarith only [hfirst, hlast, mul_sub (scale i) (T.raw i s) (left i)]

theorem Table.split_child_le_price (scale : I → ℝ) (hscale : ∀ i, 0 ≤ scale i) :
    (T').price scale none ≤ T.price scale s ∧ (T').price scale (some s) ≤ T.price scale s := by
  constructor
  · apply (T').price_le
    intro i
    exact (mul_le_mul_of_nonneg_left (h₁ i) (hscale i)).trans (T.scaled_le_price scale i s)
  · apply (T').price_le
    intro i
    change scale i * (T.raw i s - if s = s then left i else 0) ≤ _
    simp only [if_true]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (h₀ i)) (hscale i)).trans
      (T.scaled_le_price scale i s)

theorem Table.split_potential_difference (a : ℝ) (scale : I → ℝ) :
    (T').potential a scale - T.potential a scale =
      tariff a ((T').price scale none) + tariff a ((T').price scale (some s)) -
        tariff a (T.price scale s) := by
  unfold Table.potential
  rw [Fintype.sum_option]
  have hoff : ∑ p ∈ (Finset.univ.erase s), tariff a ((T').price scale (some p)) =
      ∑ p ∈ (Finset.univ.erase s), tariff a (T.price scale p) :=
    Finset.sum_congr rfl fun p hp => by rw [T.split_price_unchanged s left h₀ h₁ scale
      (Finset.ne_of_mem_erase hp)]
  rw [← Finset.sum_erase_add Finset.univ (fun p => tariff a ((T').price scale (some p)))
    (Finset.mem_univ s), hoff]
  rw [← Finset.sum_erase_add Finset.univ (fun p => tariff a (T.price scale p)) (Finset.mem_univ s)]
  ring

theorem Table.split_potential_le (a : ℝ) (ha : 0 < a) (scale : I → ℝ)
    (hscale : ∀ i, 0 ≤ scale i) : T.potential a scale ≤ (T').potential a scale := by
  apply sub_nonneg.mp
  rw [T.split_potential_difference s left h₀ h₁]
  exact sub_nonneg.mpr ((tariff_mono ha (T.split_prices_cover s left h₀ h₁ scale)).trans
    (tariff_subadditive ha ((T').price_nonneg scale hscale none)
      ((T').price_nonneg scale hscale (some s))))

/-- Splitting an oversized cell in half in a tight row raises the optimal
potential by at least one sixteenth of the current parameter. -/
theorem Table.split_clearing_gain {a : ℝ} (ha : 0 < a) (hbudget : a ≤ budget I)
    (E : T.Clearing a) (E' : (T').Clearing a) (h : I)
    (htight : E.scale h * T.raw h s = T.price E.scale s)
    (hhalf : left h = T.raw h s / 2) (hprice : 4 * a < T.price E.scale s) :
    a / 16 ≤ (T').potential a E'.scale - T.potential a E.scale := by
  let ratio := E'.scale h / E.scale h
  have hratio : 0 < ratio := div_pos (E'.scale_pos h) (E.scale_pos h)
  have hgap := E.potential_gap ha E'.scale E'.scale_pos
  by_cases hsmall : ratio ≤ 1 / 2
  · let term i := E.spend i *
          (E'.scale i / E.scale i - 1 - Real.log (E'.scale i / E.scale i))
    have hterm (i : I) : 0 ≤ term i :=
      mul_nonneg ((div_nonneg budget_pos.le (by norm_num)).trans (E.spend_bounds ha i).1)
        (logarithmic_gap_nonneg (div_pos (E'.scale_pos i) (E.scale_pos i)))
    have hh : a / 16 ≤ term h := by
      have hspend : a / 2 ≤ E.spend h := by linarith [(E.spend_bounds ha h).1]
      have hg := eighth_le_logarithmic_gap hratio hsmall
      exact (by ring : a / 16 = (a / 2) * (1 / 8)) ▸
        mul_le_mul hspend hg (by norm_num) ((by positivity : 0 ≤ a / 2).trans hspend)
    have hs : term h ≤ ∑ i, term i :=
      Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ h)
    have hmono := T.split_potential_le s left h₀ h₁ a ha E'.scale
      (fun i => (E'.scale_pos i).le)
    change (∑ i, term i) ≤ _ at hgap
    linarith only [hh, hs, hgap, hmono]
  · have hhprice : a < E'.scale h * (T.raw h s / 2) := by
      have hscaled : E'.scale h * (T.raw h s / 2) =
          ratio * (T.price E.scale s / 2) := by
        rw [← htight]
        unfold ratio
        field_simp [(E.scale_pos h).ne']
      rw [hscaled]
      have h := mul_lt_mul_of_pos_right (lt_of_not_ge hsmall)
        (by linarith : 0 < T.price E.scale s / 2)
      linarith only [h, hprice]
    have hfirst := (T').scaled_le_price E'.scale h none
    have hlast := (T').scaled_le_price E'.scale h (some s)
    change E'.scale h * left h ≤ _ at hfirst
    change E'.scale h * (T.raw h s - if s = s then left h else 0) ≤ _ at hlast
    rw [hhalf] at hfirst
    simp only [if_true] at hlast
    rw [hhalf, show T.raw h s - T.raw h s / 2 = T.raw h s / 2 by ring] at hlast
    have hgain := quarter_parameter_le_split_gain ha (hhprice.trans_le hfirst)
      (hhprice.trans_le hlast)
    have hcover := tariff_mono ha (T.split_prices_cover s left h₀ h₁ E'.scale)
    have hdiff := T.split_potential_difference s left h₀ h₁ a E'.scale
    have hopt := E.minimizes ha E'.scale E'.scale_pos
    linarith only [ha, hgain, hcover, hdiff, hopt]

end
end
end Cake.Cubic.Market
