import Cake.Cubic.MarketPotential

/-! Compactness of a sublevel and attainment of the market minimum. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Set

noncomputable section

theorem tariff_eq_large {a p : ℝ} (ha : 0 < a) (hp : a ≤ p) :
    tariff a p = p + a + a * Real.log (p / a) := by
  rcases hp.eq_or_lt with heq | hlt
  · subst p
    simp [tariff, premium, ha.ne']
  · simp only [tariff, premium, if_neg (not_le_of_gt hlt)]
    ring

theorem continuous_tariff {a : ℝ} (ha : 0 < a) : Continuous (tariff a) := by
  have hL : ContinuousOn (tariff a) (Iic a) := by
    have hc : Continuous (fun p : ℝ => 2 * p) := by fun_prop
    exact hc.continuousOn.congr fun p hp => tariff_eq_twice_price hp
  have hR : ContinuousOn (tariff a) (Ici a) := by
    have hc : Continuous (fun p : ℝ => p / a) := by fun_prop
    have hlog : ContinuousOn (fun p : ℝ => Real.log (p / a)) (Ici a) :=
      hc.continuousOn.log fun p hp => (div_pos (ha.trans_le hp) ha).ne'
    have hp : Continuous (fun p : ℝ => p + a) := by fun_prop
    exact (hp.continuousOn.add (continuousOn_const.mul hlog)).congr
      fun p hp => tariff_eq_large ha hp
  have h := hL.union_of_isClosed hR isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici, continuousOn_univ] at h
  exact h

theorem continuous_tariff_of_nonneg {a : ℝ} (ha : 0 ≤ a) : Continuous (tariff a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [funext tariff_zero]
    fun_prop
  · exact continuous_tariff h

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

theorem budget_mul_count : budget I * (Fintype.card I : ℝ) = 1 := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  simp [budget, Nat.cast_ne_zero.mpr h.ne']

def Table.logPotential (T : Table I P) (a : ℝ) (β : I → ℝ) : ℝ :=
  (∑ p, tariff a (T.price (fun i => Real.exp (β i)) p)) - budget I * ∑ i, β i

theorem Table.logPotential_eq (T : Table I P) (a : ℝ) (β : I → ℝ) :
    T.logPotential a β = T.potential a (fun i => Real.exp (β i)) := by
  simp [Table.logPotential, Table.potential]

theorem Table.continuous_logPotential (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (T.logPotential a) := by
  have hprice p : Continuous (fun β : I → ℝ => T.price (fun i => Real.exp (β i)) p) := by
    unfold Table.price
    refine Continuous.finset_sup'_apply _ fun i _ => ?_
    exact (Real.continuous_exp.comp (continuous_apply i)).mul continuous_const
  unfold Table.logPotential
  exact (continuous_finsetSum _ fun p _ => (continuous_tariff_of_nonneg ha).comp (hprice p)).sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i))

theorem Table.exp_coord_le_twice_logPotential (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (β : I → ℝ) (i : I) :
    Real.exp (β i) ≤ 2 * T.logPotential a β := by
  classical
  let scale j := Real.exp (β j)
  let m := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) β
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset I))
    Finset.univ_nonempty β
  have hm : β j = m := hj.symm
  have hmax (j : I) : β j ≤ m := Finset.le_sup' β (Finset.mem_univ j)
  have hsum : (∑ j, β j) ≤ (Fintype.card I : ℝ) * m := by
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset I)) => hmax j)
  have hweighted : budget I * (∑ j, β j) ≤ m := by
    have h := mul_le_mul_of_nonneg_left hsum (budget_pos (I := I)).le
    rwa [← mul_assoc, budget_mul_count, one_mul] at h
  have hprice : Real.exp m ≤ ∑ p, tariff a (T.price scale p) := by
    rw [← hm]
    exact (T.scale_le_total_price scale j).trans (Finset.sum_le_sum fun p _ =>
      price_le_tariff_of_nonneg ha (T.price_nonneg scale (fun i => (Real.exp_pos _).le) p))
  have hlog := log_ratio_bound (p := 2) (by norm_num) (Real.exp_pos m)
  rw [Real.log_div (Real.exp_pos m).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hlog
  have hcoord := Real.exp_le_exp.mpr (hmax i)
  unfold Table.logPotential
  change scale i ≤ 2 * ((∑ p, tariff a (T.price scale p)) - budget I * ∑ j, β j)
  linarith only [hprice, hweighted, hlog, hcoord, Real.log_two_lt_d9]

/-- The optimal scale exists for every finite normalized table, even when
some cells have no positive entry. -/
theorem Table.exists_logPotential_minimum_of_nonneg (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    ∃ β : I → ℝ, ∀ γ : I → ℝ, T.logPotential a β ≤ T.logPotential a γ := by
  classical
  let C := T.logPotential a (fun _ => 0)
  have hC : 0 ≤ C := by
    have h := T.exp_coord_le_twice_logPotential ha (fun _ => 0) (Classical.arbitrary I)
    rw [Real.exp_zero] at h
    change 1 ≤ 2 * C at h
    linarith
  let M := Real.log (2 * (C + 1))
  have hM : 0 ≤ M := Real.log_nonneg (by linarith)
  let L := -C / budget I - (Fintype.card I : ℝ) * M
  let S : Set (I → ℝ) := {β | T.logPotential a β ≤ C}
  have hSclosed : IsClosed S := isClosed_le (T.continuous_logPotential ha) continuous_const
  have hSbounded : S ⊆ Icc (fun _ => L) (fun _ => M) := by
    intro β hβ
    change T.logPotential a β ≤ C at hβ
    have hupper (i : I) : β i ≤ M := by
      have h := T.exp_coord_le_twice_logPotential ha β i
      have hbound : Real.exp (β i) ≤ 2 * (C + 1) := by linarith
      have hlog := Real.log_le_log (Real.exp_pos (β i)) hbound
      rw [Real.log_exp] at hlog
      exact hlog
    refine ⟨?_, hupper⟩
    intro i
    have htariff : 0 ≤ ∑ p, tariff a (T.price (fun j => Real.exp (β j)) p) := by
      refine Finset.sum_nonneg fun p _ => ?_
      have hp := T.price_nonneg (fun j => Real.exp (β j)) (fun _ => (Real.exp_pos _).le) p
      exact hp.trans (price_le_tariff_of_nonneg ha hp)
    have hweighted : -C ≤ budget I * ∑ j, β j := by
      unfold Table.logPotential at hβ
      linarith
    have hsum : -C / budget I ≤ ∑ j, β j := by
      exact (div_le_iff₀ budget_pos).2 (by simpa [mul_comm] using hweighted)
    have hothers : (∑ j ∈ Finset.univ.erase i, β j) ≤ (Fintype.card I : ℝ) * M := by
      calc
        (∑ j ∈ Finset.univ.erase i, β j) ≤ ∑ _j ∈ Finset.univ.erase i, M :=
          Finset.sum_le_sum fun j _ => hupper j
        _ ≤ (Fintype.card I : ℝ) * M := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_univ _)) hM
    rw [← Finset.sum_erase_add Finset.univ β (Finset.mem_univ i)] at hsum
    change L ≤ β i
    unfold L
    linarith
  have hScompact := isCompact_Icc.of_isClosed_subset hSclosed hSbounded
  have hSne : S.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    change T.logPotential a (fun _ => 0) ≤ C
    exact le_rfl
  obtain ⟨β, hβ, hmin⟩ := hScompact.exists_isMinOn hSne
    (T.continuous_logPotential ha).continuousOn
  refine ⟨β, fun γ => ?_⟩
  by_cases hg : γ ∈ S
  · exact hmin hg
  · exact hβ.trans (le_of_not_ge hg)

theorem Table.exists_logPotential_minimum (T : Table I P) {a : ℝ} (ha : 0 < a) :
    ∃ β : I → ℝ, ∀ γ : I → ℝ, T.logPotential a β ≤ T.logPotential a γ :=
  T.exists_logPotential_minimum_of_nonneg ha.le

end
end Cake.Cubic.Market
