import Cake.Cubic.DrainGroups
import Cake.Cubic.ChartMeasurable
import Cake.Cubic.DrainTrialPayments
import Cake.Cubic.TrainMenusSelectionPaths
import Cake.Cubic.FiniteSelection
import Batteries.Tactic.OpenPrivate

/-! Deterministic old-label reassignment for a drain. The maximizing
permutation and all payment targets use only the recorded real table. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Matching MeasureTheory
open scoped Classical BigOperators
noncomputable section

open private weight_le_sum_charges from Cake.Cubic.Credits

variable {I : Type*} [Fintype I]

local instance : MeasurableSpace (Equiv.Perm I) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm I) := ⟨fun _ => trivial⟩

def repairPermutation (a : I → I → ℝ) : Equiv.Perm I :=
  chooseMaximum (fun P table => welfare table P) Finset.univ.toList (Equiv.refl I) a

theorem repairPermutation_optimal (a : I → I → ℝ) (P : Equiv.Perm I) :
    welfare a P ≤ welfare a (repairPermutation a) :=
  chooseMaximum_maximal (fun P table => welfare table P) Finset.univ.toList (Equiv.refl I) (by simp) a P

theorem measurable_repairPermutation : Measurable (repairPermutation (I := I)) := by
  apply measurable_chooseMaximum
  intro P
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply (P i)).comp (measurable_pi_apply i))

def repairDeviation (a : I → I → ℝ) (i j : I) : ℝ :=
  a i (repairPermutation a j) - a i (repairPermutation a i)

theorem measurable_repairDeviation (i j : I) : Measurable (fun a : I → I → ℝ => repairDeviation a i j) := by
  have lookup : Measurable (fun p : Equiv.Perm I × (I → I → ℝ) => p.2 i (p.1 j) - p.2 i (p.1 i)) :=
    measurable_from_prod_countable_right fun P => by
      have value (k : I) : Measurable (fun table : I → I → ℝ => table i (P k)) :=
        (measurable_pi_apply (P k)).comp (measurable_pi_apply i)
      exact (value j).sub (value i)
  exact lookup.comp (measurable_repairPermutation.prodMk measurable_id)

def selectedRepairCredit (a : I → I → ℝ) (i : I) : ℝ := finitePathCredit (repairDeviation a) i

theorem measurable_selectedRepairCredit : Measurable (selectedRepairCredit (I := I)) :=
  measurable_pi_lambda _ fun i => measurable_finitePathCredit measurable_repairDeviation i

theorem selectedRepairCredit_spec (a : I → I → ℝ) {t : ℝ}
    (defect : ∀ i j, a i j - a i i ≤ t) :
    (∀ i, 0 ≤ selectedRepairCredit a i ∧ selectedRepairCredit a i ≤ (Fintype.card I : ℝ) * t) ∧
      Supports (fun i j => a i (repairPermutation a j)) (selectedRepairCredit a) (fun _ _ => 0) := by
  let d (i : I) := a i i + t - a i (repairPermutation a i)
  have hd (i : I) : 0 ≤ d i := by dsimp [d]; linarith [defect i (repairPermutation a i)]
  have hw (i j : I) : repairDeviation a i j ≤ d i := by
    dsimp [repairDeviation, d]
    linarith [defect i (repairPermutation a j)]
  have hsum : ∑ i, d i ≤ (Fintype.card I : ℝ) * t := by
    have hid := repairPermutation_optimal a (Equiv.refl I)
    simp only [welfare, Equiv.refl_apply] at hid
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    linarith
  have hopt (P : Equiv.Perm I) : ∑ i, repairDeviation a i (P i) ≤ 0 := by
    have opt := repairPermutation_optimal a (P.trans (repairPermutation a))
    simpa only [repairDeviation, Finset.sum_sub_distrib, welfare, Equiv.trans_apply, sub_nonpos] using opt
  have path := simplePathCredit_spec (fun _ _ : I => True) (repairDeviation a) (fun _ => trivial)
    (by simp [repairDeviation]) (fun P _ => hopt P) (B := (Fintype.card I : ℝ) * t) (by
      intro x ys hnd _
      exact (weight_le_sum_charges (repairDeviation a) d hd hw x ys hnd).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hd i)).trans hsum))
  have eq : selectedRepairCredit a = simplePathCredit (fun _ _ => True) (repairDeviation a) := by
    funext i
    exact finitePathCredit_eq_simplePathCredit _ _
  rw [eq]
  refine ⟨fun i => ⟨path.1 i, path.2.2.1 i⟩, ?_⟩
  intro i j
  have h := path.2.1 i j trivial
  dsimp [repairDeviation] at h
  linarith

variable {n : ℕ}

def oldChartTable (scale : Fin n → ℝ) (old : Fin n → PricedGroup n) : Fin n → Fin n → ℝ :=
  fun i j => pricedRowValue scale i (old j)

theorem measurable_oldChartTable : Measurable (fun p : (Fin n → ℝ) × (Fin n → PricedGroup n) => oldChartTable p.1 p.2) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_chart_total i).comp ((measurable_pi_apply j).comp measurable_snd))

def repairOldAwards (scale : Fin n → ℝ) (old : Fin n → PricedGroup n) (j : Fin n) : PricedGroup n :=
  old (repairPermutation (oldChartTable scale old) j)

def repairOldCredit (scale : Fin n → ℝ) (old : Fin n → PricedGroup n) : Fin n → ℝ :=
  selectedRepairCredit (oldChartTable scale old)

theorem measurable_repairOldAwards :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → PricedGroup n) => repairOldAwards p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  have lookup : Measurable (fun p : Equiv.Perm (Fin n) × (Fin n → PricedGroup n) => p.2 (p.1 j)) :=
    measurable_from_prod_countable_right (fun P => measurable_pi_apply (P j))
  exact lookup.comp ((measurable_repairPermutation.comp measurable_oldChartTable).prodMk measurable_snd)

theorem measurable_repairOldCredit :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → PricedGroup n) => repairOldCredit p.1 p.2) :=
  measurable_selectedRepairCredit.comp measurable_oldChartTable

theorem repairOldAwards_sound (v : Fin n → Valuation) (scale : Fin n → ℝ) (old : Fin n → PricedGroup n)
    (sound : ∀ j, Sound v (old j)) (j : Fin n) : Sound v (repairOldAwards scale old j) := sound _

theorem repairOldAwards_conserves (scale : Fin n → ℝ) (old : Fin n → PricedGroup n)
    {B : Type} [AddCommMonoid B] (w : Content B) :
    ∑ j, w.cells (repairOldAwards scale old j) = ∑ j, w.cells (old j) :=
  Equiv.sum_comp (repairPermutation (oldChartTable scale old)) (fun j => w.cells (old j))

theorem repairOldAwards_spec (scale : Fin n → ℝ) (old : Fin n → PricedGroup n)
    (hn : 0 < n) (defect : ∀ i j, oldChartTable scale old i j - oldChartTable scale old i i ≤ 1 / (16 * (n : ℝ)^2)) :
    (∀ i, 0 ≤ repairOldCredit scale old i ∧ repairOldCredit scale old i ≤ 1 / (16 * (n : ℝ))) ∧
      Supports (fun i j => pricedRowValue scale i (repairOldAwards scale old j)) (repairOldCredit scale old)
        (fun _ _ => 0) := by
  have eq : (n : ℝ) * (1 / (16 * (n : ℝ)^2)) = 1 / (16 * (n : ℝ)) := by
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  simpa only [Fintype.card_fin, eq, repairOldCredit, repairOldAwards, oldChartTable] using
    selectedRepairCredit_spec (oldChartTable scale old) defect

end
end Cake.Cubic
