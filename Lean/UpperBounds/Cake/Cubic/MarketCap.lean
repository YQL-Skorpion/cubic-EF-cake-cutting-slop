import Cake.Cubic.MarketSplit

/-! Price-cap bookkeeping for Lemma 5. A split costs one new endpoint;
these estimates bound the number of splits in the first and subsequent
price-cap epochs. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section

variable {I P Q : Type*} [Fintype I] [Nonempty I] [Fintype P] [Fintype Q]

theorem Table.price_mul_scale (T : Table I P) (scale : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (p : P) : T.price (fun i => c * scale i) p = c * T.price scale p := by
  apply le_antisymm
  · apply T.price_le
    intro i
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.scaled_le_price scale i p) hc
  · obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset I))
      Finset.univ_nonempty (fun i => scale i * T.raw i p)
    change T.price scale p = scale i * T.raw i p at hmax
    rw [hmax, ← mul_assoc]
    exact T.scaled_le_price (fun i => c * scale i) i p

theorem Table.total_uniform_price_le_one (T : Table I P) :
    (∑ p, T.price (fun _ => budget I) p) ≤ 1 := by
  calc
    (∑ p, T.price (fun _ => budget I) p) ≤ ∑ p, budget I * (∑ i, T.raw i p) := by
      refine Finset.sum_le_sum fun p _ => T.price_le _ p fun i => ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => T.raw_nonneg j p) (Finset.mem_univ i)) budget_pos.le
    _ = 1 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [T.raw_total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      unfold budget
      have h : 0 < Fintype.card I := Fintype.card_pos
      simp [Nat.cast_ne_zero.mpr h.ne']

theorem Table.Clearing.potential_upper_bound (T : Table I P) {a : ℝ} (ha : 0 < a)
    (E : T.Clearing a) :
    T.potential a E.scale ≤ 2 + Real.log (Fintype.card I : ℝ) := by
  have huniform := E.minimizes ha (fun _ => budget I) (fun _ => budget_pos)
  refine huniform.trans ?_
  have htariff : (∑ p, tariff a (T.price (fun _ => budget I) p)) ≤ 2 := by
    calc
      (∑ p, tariff a (T.price (fun _ => budget I) p)) ≤ ∑ p, 2 * T.price (fun _ => budget I) p :=
        Finset.sum_le_sum fun _ _ => tariff_le_twice_price ha
      _ ≤ 2 := by
        rw [← Finset.mul_sum]
        linarith [T.total_uniform_price_le_one]
  have hlogs : budget I * (∑ _i : I, Real.log (budget I)) = -Real.log (Fintype.card I : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have h : 0 < Fintype.card I := Fintype.card_pos
    unfold budget
    simp [Nat.cast_ne_zero.mpr h.ne', Real.log_inv]
  unfold Table.potential
  rw [hlogs]
  linarith

section Split
variable [DecidableEq P]

/-- A split preserves a price cap measured in a fixed set of row units
and raises total ordinary price by at most that cap. -/
theorem Table.split_fixed_scale_cap (T : Table I P) (s : P) (left : I → ℝ)
    (h₀ : ∀ i, 0 ≤ left i) (h₁ : ∀ i, left i ≤ T.raw i s) (scale : I → ℝ)
    (hscale : ∀ i, 0 ≤ scale i) {v : ℝ} (hcap : ∀ p, T.price scale p ≤ v) :
    (∀ p, (T.split s left h₀ h₁).price scale p ≤ v) ∧
    (∑ p, (T.split s left h₀ h₁).price scale p) ≤ (∑ p, T.price scale p) + v := by
  let T' := T.split s left h₀ h₁
  have hc := T.split_child_le_price s left h₀ h₁ scale hscale
  constructor
  · intro p
    cases p with
    | none => exact hc.1.trans (hcap s)
    | some p =>
      by_cases hp : p = s
      · subst p
        exact hc.2.trans (hcap s)
      · rw [T.split_price_unchanged s left h₀ h₁ scale hp]
        exact hcap p
  · change (∑ p, T'.price scale p) ≤ _
    rw [Fintype.sum_option]
    have hsame : (∑ p ∈ Finset.univ.erase s, T'.price scale (some p)) =
        ∑ p ∈ Finset.univ.erase s, T.price scale p := by
      exact Finset.sum_congr rfl fun p hp => T.split_price_unchanged s left h₀ h₁ scale
        (Finset.ne_of_mem_erase hp)
    rw [← Finset.sum_erase_add Finset.univ (fun p => T'.price scale (some p)) (Finset.mem_univ s),
      ← Finset.sum_erase_add Finset.univ (T.price scale) (Finset.mem_univ s), hsame]
    linarith only [hc.1, hc.2, hcap s]

end Split

/-- Switching the tariff parameter loses at most one unit of potential
before the next epoch begins. -/
theorem Table.Clearing.parameter_switch_lower_bound (T : Table I P) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (old : T.Clearing b) (new : T.Clearing a) :
    -(budget I * ∑ i, Real.log (old.scale i)) - 1 ≤ T.potential a new.scale := by
  have hold := old.minimizes hb new.scale new.scale_pos
  have hcompare : T.potential b new.scale - T.potential a new.scale ≤ 1 := by
    unfold Table.potential
    have h := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      tariff_compare_parameters ha hb (new.price_nonneg p))
    rw [Finset.sum_sub_distrib] at h
    linarith only [h, (new.total_price_bounds ha).2]
  have hsum : 0 ≤ ∑ p, tariff b (T.price old.scale p) :=
    Finset.sum_nonneg fun p _ => (old.price_nonneg p).trans (price_le_tariff hb (old.price_nonneg p))
  have hlow : -(budget I * ∑ i, Real.log (old.scale i)) ≤ T.potential b old.scale := by
    unfold Table.potential
    linarith only [hsum]
  linarith only [hold, hcompare, hlow]

/-- A test scale reduced by a fixed factor gives the small-slope upper
bound in a cap-halving epoch. -/
theorem Table.Clearing.halving_test_upper_bound (T : Table I P) {a v : ℝ} (ha : 0 < a)
    (hva : v ≤ 8 * a) (reference : I → ℝ) (hreference : ∀ i, 0 < reference i)
    (hcap : ∀ p, T.price reference p ≤ v) (E : T.Clearing a) :
    T.potential a E.scale ≤
      (∑ p, T.price reference p) / 256 -
        budget I * (∑ i, Real.log (reference i)) + Real.log 512 := by
  let test i := (1 / 512 : ℝ) * reference i
  have htest : ∀ i, 0 < test i := fun i => mul_pos (by norm_num) (hreference i)
  have hopt := E.minimizes ha test htest
  refine hopt.trans_eq ?_
  have hprice p : T.price test p = (1 / 512 : ℝ) * T.price reference p :=
    T.price_mul_scale reference (by norm_num) p
  have hsmall p : T.price test p ≤ a := by
    rw [hprice]
    linarith only [hcap p, hva, ha]
  have htariff : (∑ p, tariff a (T.price test p)) = (∑ p, T.price reference p) / 256 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by
      rw [tariff_eq_twice_price (hsmall p), hprice]
      ring
  have hlog (i : I) : Real.log (test i) = Real.log (reference i) - Real.log 512 := by
    change Real.log ((1 / 512 : ℝ) * reference i) = _
    rw [one_div, Real.log_mul (by norm_num : (512 : ℝ)⁻¹ ≠ 0) (hreference i).ne', Real.log_inv]
    ring
  have hsumlogs : (∑ i, Real.log (test i)) =
      (∑ i, Real.log (reference i)) - (Fintype.card I : ℝ) * Real.log 512 := by
    simp [hlog, Finset.sum_sub_distrib]
  have hcard : budget I * (Fintype.card I : ℝ) = 1 := by
    unfold budget
    have h : 0 < Fintype.card I := Fintype.card_pos
    simp [Nat.cast_ne_zero.mpr h.ne']
  unfold Table.potential
  rw [htariff, hsumlogs, mul_sub, ← mul_assoc, hcard, one_mul]
  ring

/-- Summing the single-split gains yields a quantitative epoch bound.
The hypotheses concern the old and new clearing tables and the cumulative
split count; the earlier lemmas supply the gains and preserve the cap. -/
theorem Table.halving_epoch_bound (T : Table I P) (T' : Table I Q)
    {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hva : v ≤ 8 * a)
    (old : T.Clearing b) (initial : T.Clearing a) (last : T'.Clearing a) (t : ℕ)
    (hcap : ∀ p, T'.price old.scale p ≤ v)
    (htotal : (∑ p, T'.price old.scale p) ≤ 1 + (t : ℝ) * v)
    (hgain : T.potential a initial.scale + (t : ℝ) * (a / 16) ≤
      T'.potential a last.scale) :
    (t : ℝ) ≤ (257 + 256 * Real.log 512) / v := by
  have hbase := Table.Clearing.parameter_switch_lower_bound T ha hb old initial
  have htest := last.halving_test_upper_bound T' ha hva old.scale old.scale_pos hcap
  have hg : (t : ℝ) * (v / 128) ≤ (t : ℝ) * (a / 16) :=
    mul_le_mul_of_nonneg_left (by linarith only [hva]) (Nat.cast_nonneg t)
  apply (le_div_iff₀ hv).2
  linarith only [hbase, htest, hgain, htotal, hg]

end
end Cake.Cubic.Market
