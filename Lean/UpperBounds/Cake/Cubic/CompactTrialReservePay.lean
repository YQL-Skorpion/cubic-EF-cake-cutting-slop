import Cake.Cubic.CompactTrialTraining
import Cake.Cubic.DrainTrialPayments

/-! Pay the compact menus' numerical credits from private regular
reserves, using the ordinary whole-parent payment program. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k q : ℕ} [NeZero k] {H : ChartTable k (Fin q)} (S : CompactStock H)

def CompactStock.reserveGroups (i : Fin k) : List (PricedGroup k) :=
  (S.reserve i).map fun p => H.cells p.val

theorem CompactStock.reserve_value (i : Fin k) :
    signedTotal (pricedRowValue S.physicalScale i) (S.reserveGroups i) =
      signedTotal S.market.price (S.reserve i) := by
  unfold reserveGroups signedTotal
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  change S.physicalScale i * total i (H.cells p.val) = S.market.price p
  rw [S.physicalScale_parent]
  exact S.market.fraction_tight i p (by rw [S.reserve_mem_private i hp]; norm_num)

theorem CompactStock.reserveGroups_dominated (i j : Fin k) (C : PricedGroup k)
    (h : C ∈ S.reserveGroups j) :
    pricedRowValue S.physicalScale i C ≤ pricedRowValue S.physicalScale j C := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact S.reserve_tight j i p hp

theorem CompactStock.reserveGroups_cap (i j : Fin k) (C : PricedGroup k)
    (h : C ∈ S.reserveGroups j) : pricedRowValue S.physicalScale i C ≤ 4 / (q : ℝ) := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  change S.physicalScale i * total i (H.cells p.val) ≤ _
  rw [S.physicalScale_parent]
  exact (S.market.scaled_le_price i p).trans (S.priceBounds p).2

theorem CompactStock.reserveGroups_sound {v : Fin k → Valuation} (sound : ∀ g, Sound v (H.cells g))
    (j : Fin k) (C : PricedGroup k) (h : C ∈ S.reserveGroups j) : Sound v C := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  exact sound p.val

theorem CompactStock.payment_supply {credit : Fin k → ℝ} {K : ℕ} (hq : 0 < q)
    (fine : 1024 * ((K : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (creditCap : ∀ i, credit i ≤ ((K : ℝ) + 1) * (k : ℝ) * (4 / (q : ℝ))) (i : Fin k) :
    credit i < signedTotal (pricedRowValue S.physicalScale i) (S.reserveGroups i) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have base : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ) := by
    have t := mul_le_mul_of_nonneg_right
      (show (1024 : ℝ) ≤ 1024 * ((K : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) K])
      (sq_nonneg (k : ℝ))
    exact t.trans fine
  have budget : ((K : ℝ) + 1) * (k : ℝ) * (4 / (q : ℝ)) ≤ 1 / (256 * (k : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 256 * (k : ℝ))).mpr
    calc
      _ = 1024 * ((K : ℝ) + 1) * (k : ℝ) ^ 2 / (q : ℝ) := by ring
      _ ≤ 1 := (div_le_one hq').mpr fine
  rw [S.reserve_value]
  refine (creditCap i).trans_lt (budget.trans_lt ?_)
  apply lt_of_lt_of_le _ (S.reserve_bounds hq base i).1
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

variable {S}

namespace CompactMenuRun

variable {m rounds : ℕ} (out : CompactMenuRun H S m rounds)

def paidAwards (R : (compactTrainingTable H out.samples).CompactRun S.physicalScale compactCenterSamples
    (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents) :
    Fin k → PricedGroup k :=
  DrainWholePay.awards S.physicalScale R.credits S.reserveGroups (TrainingFeatureTable.compactAwards R)

theorem paidAwards_checked {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (R : (compactTrainingTable H out.samples).CompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents)
    (hq : 0 < q) (fine : 1024 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ)) :
    (∀ i, Sound v (out.paidAwards R i)) ∧
    (∀ i, 0 ≤ DrainWholePay.unpaid S.physicalScale R.credits S.reserveGroups i ∧
      DrainWholePay.unpaid S.physicalScale R.credits S.reserveGroups i < 4 / (q : ℝ)) ∧
    Supports (fun i j => pricedRowValue S.physicalScale i (out.paidAwards R j))
      (DrainWholePay.unpaid S.physicalScale R.credits S.reserveGroups)
      (fun i j => R.learnedMargin i j + R.crossGap i j) ∧
    ∀ (B : Type) [AddCommMonoid B] (w : Content B),
      (∑ i, w.cells (out.paidAwards R i)) +
        (∑ i, w.cells (DrainWholePay.unused S.physicalScale R.credits S.reserveGroups i).flatten) =
      (∑ i, w.cells (TrainingFeatureTable.compactAwards R i)) + ∑ i, w.cells (S.reserveChart i) := by
  have nonneg (i : Fin k) : 0 ≤ R.credits i := (R.credit_bounds i).1
  have creditCap (i : Fin k) : R.credits i ≤ ((rounds : ℝ) + 1) * (k : ℝ) * (4 / (q : ℝ)) := by
    have h := (R.credit_bounds i).2
    rw [List.length_finRange] at h
    nlinarith only [h]
  refine ⟨DrainWholePay.awards_sound _ _ _ nonneg _ (TrainingFeatureTable.compactAwards_sound valid R)
    (S.reserveGroups_sound valid.1), ?_, DrainWholePay.supports _ _ _ nonneg S.reserveGroups_dominated _
      (TrainingFeatureTable.compactAwards_support valid R), ?_⟩
  · exact DrainWholePay.unpaid_bounds _ _ _ nonneg (S.payment_supply hq fine creditCap)
      (fun i C h => S.reserveGroups_cap i i C h)
  · intro B _ w
    have bridge (i : Fin k) : (S.reserveGroups i).flatten = S.reserveChart i := by
      unfold CompactStock.reserveGroups CompactStock.reserveChart
      rw [List.flatMap_def]
    have h := DrainWholePay.conserves S.physicalScale R.credits S.reserveGroups w nonneg
      (TrainingFeatureTable.compactAwards R)
    simp_rw [bridge] at h
    exact h

end CompactMenuRun

end
end Cake.Cubic
