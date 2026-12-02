import Cake.Cubic.MarketSparse

/-! Discarding shared cells leaves almost the entire ordinary spend in
private cells, for both the drain market and the regular-parent market. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Classical

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

def privatePrice (price : P → ℝ) (fraction : I → P → ℝ) (i : I) : ℝ :=
  ∑ p, if fraction i p = 1 then price p else 0

omit [Nonempty I] [Fintype P] in
theorem private_fraction_of_unshared (fraction : I → P → ℝ)
    (hn : ∀ i p, 0 ≤ fraction i p) (hfull : ∀ p, ∑ i, fraction i p = 1)
    (i : I) (p : P) (hpos : 0 < fraction i p)
    (hcard : (Finset.univ.filter fun i => 0 < fraction i p).card ≤ 1) :
    fraction i p = 1 := by
  have hi : i ∈ Finset.univ.filter (fun j => 0 < fraction j p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
  have hz (j : I) (hj : j ≠ i) : fraction j p = 0 := by
    by_contra hnzero
    have hpos' : 0 < fraction j p := (hn j p).lt_of_ne (fun h => hnzero h.symm)
    have hjmem : j ∈ Finset.univ.filter (fun l => 0 < fraction l p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos'⟩
    exact hj (Finset.card_le_one_iff.mp hcard hjmem hi)
  have h := hfull p
  rwa [Finset.sum_eq_single i (fun j _ hj => hz j hj) (fun hi => (hi (Finset.mem_univ i)).elim)]
    at h

omit [Nonempty I] in
theorem ordinary_spend_le_private_plus_shared (price cost : P → ℝ) (fraction : I → P → ℝ)
    {u : ℝ} (hn : ∀ i p, 0 ≤ fraction i p) (hfull : ∀ p, ∑ i, fraction i p = 1)
    (hp : ∀ p, 0 ≤ price p) (hcap : ∀ p, price p ≤ u)
    (hcost : ∀ p, 0 < cost p ↔ 0 < price p) (i : I) :
    (∑ p, fraction i p * price p) ≤ privatePrice price fraction i +
      (positiveShared cost fraction : ℝ) * u := by
  classical
  let Positive := {p : P // 0 < cost p}
  let S : Finset Positive := Finset.univ.filter fun p =>
    1 < (Finset.univ.filter fun j => 0 < fraction j p.val).card
  have hzero (p : P) (h : ¬ 0 < cost p) : price p = 0 :=
    le_antisymm (le_of_not_gt (fun hpos => h ((hcost p).mpr hpos))) (hp p)
  have spent : (∑ p : Positive, fraction i p.val * price p.val) = ∑ p, fraction i p * price p :=
    sum_pos_cost (cost := cost) (fun p => fraction i p * price p)
      (fun p h => by simp [hzero p h])
  have private_eq : (∑ p : Positive, if fraction i p.val = 1 then price p.val else 0) =
      privatePrice price fraction i :=
    sum_pos_cost (cost := cost) (fun p => if fraction i p = 1 then price p else 0)
      (fun p h => by simp [hzero p h])
  have fraction_le_one (p : P) : fraction i p ≤ 1 := by
    rw [← hfull p]
    exact Finset.single_le_sum (fun j _ => hn j p) (Finset.mem_univ i)
  have pointwise (p : Positive) : fraction i p.val * price p.val ≤
      (if fraction i p.val = 1 then price p.val else 0) + (if p ∈ S then price p.val else 0) := by
    by_cases hf : fraction i p.val = 1
    · simp only [hf, if_true, one_mul]
      exact le_add_of_nonneg_right (by split <;> simp [hp])
    · simp only [if_neg hf, zero_add]
      by_cases hs : p ∈ S
      · rw [if_pos hs]
        simpa using mul_le_mul_of_nonneg_right (fraction_le_one p.val) (hp p.val)
      · rw [if_neg hs]
        have hcard : (Finset.univ.filter fun j => 0 < fraction j p.val).card ≤ 1 :=
          le_of_not_gt (fun hc => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩))
        have hz : fraction i p.val = 0 := le_antisymm
          (le_of_not_gt fun h => hf (private_fraction_of_unshared fraction hn hfull i p.val h hcard))
          (hn i p.val)
        rw [hz, zero_mul]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset Positive)) => pointwise p
  rw [Finset.sum_add_distrib, spent, private_eq] at hsum
  have hshared : (∑ p : Positive, if p ∈ S then price p.val else 0) ≤
      (positiveShared cost fraction : ℝ) * u := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc
      (∑ p ∈ S, price p.val) ≤ ∑ _p ∈ S, u := Finset.sum_le_sum fun p _ => hcap p.val
      _ = (positiveShared cost fraction : ℝ) * u := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rfl
  exact hsum.trans (add_le_add_right hshared _)

theorem Table.Clearing.private_price_lower_bound (T : Table I P) {a u : ℝ}
    (E : T.Clearing a) (ha : 0 < a) (hu : 0 ≤ u) (hc : ∀ p, T.price E.scale p ≤ u)
    (hs : positiveShared (fun p => charge a (T.price E.scale p)) E.fraction ≤ Fintype.card I - 1)
    (i : I) :
    budget I / 2 - ((Fintype.card I - 1 : ℕ) : ℝ) * u ≤
      privatePrice (T.price E.scale) E.fraction i := by
  have hcharge (p : P) : 0 < charge a (T.price E.scale p) ↔ 0 < T.price E.scale p := by
    unfold charge
    constructor
    · intro h
      have hn := min_le_left (T.price E.scale p) a
      linarith only [h, hn]
    · intro h
      exact add_pos_of_pos_of_nonneg h (le_min h.le ha.le)
  have h := ordinary_spend_le_private_plus_shared (T.price E.scale) (fun p => charge a (T.price E.scale p))
    E.fraction E.nonneg E.complete E.price_nonneg hc hcharge i
  have hcount := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hu
  have hspend := (E.spend_bounds ha i).1
  unfold Table.Clearing.spend at hspend
  linarith only [h, hcount, hspend]

theorem Fisher.private_price_lower_bound {raw : I → P → ℝ} {u : ℝ} (E : Fisher raw)
    (hn : ∀ i p, 0 ≤ raw i p) (hu : 0 ≤ u) (hc : ∀ p, E.price p ≤ u)
    (hs : positiveShared E.price E.fraction ≤ Fintype.card I - 1) (i : I) :
    budget I - ((Fintype.card I - 1 : ℕ) : ℝ) * u ≤ privatePrice E.price E.fraction i := by
  have hp (p : P) : 0 ≤ E.price p := by
    obtain ⟨i, hi⟩ := E.price_attained p
    rw [← hi]
    exact mul_nonneg (E.scale_pos i).le (hn i p)
  have h := ordinary_spend_le_private_plus_shared E.price E.price E.fraction E.fraction_nonneg
    E.fraction_total hp hc (fun _ => Iff.rfl) i
  have hcount := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hu
  rw [E.spending i] at h
  linarith only [h, hcount]

end
end Cake.Cubic.Market
