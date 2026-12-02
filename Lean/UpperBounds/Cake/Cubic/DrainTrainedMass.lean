import Cake.Cubic.DrainAllTrainingLaw
import Cake.Cubic.DrainTrialGoodBlocks

/-! Transfer the training sample's normalized bad-mass bound to the sum
of scaled owner masses of bad points in the surviving groups. -/

namespace Cake.Cubic.DrainTrialInput

open NearCubic NearCubic.Physical MeasureTheory Finset Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n : ℕ} {A : Fin n → Type*} [∀ h, Fintype (A h)]
variable {D : DrainTrialInput n} {v : Fin n → Valuation}
variable (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

def trainingPoints (h : Fin n) (j : A h) : D.Index h × ℝ :=
  ((S.table h).group j, (S.table h).mark j)

def learnedBadEvent (h : Fin n) : Set (D.Index h × ℝ) :=
  thresholdSet (fun i => stockEndpointFeature v (S.table h).stock D.scale h i false)
    Prod.fst Set.univ (Finset.univ \ survivors V S sv h) (fun i => (trained V S sv).threshold i h)

omit [∀ h, Fintype (A h)] in
theorem measurable_learnedBadEvent (h : Fin n) : MeasurableSet (learnedBadEvent V S sv h) :=
  measurableSet_thresholdSet (fun i => measurable_stockEndpointFeature v (S.table h).stock D.scale h i false)
    measurable_fst MeasurableSet.univ _ _

theorem learnedBad_no_training_hit (h : Fin n) (samples : S.draws h = Finset.univ) :
    Disjoint (range (trainingPoints S h)) (learnedBadEvent V S sv h) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨j,rfl⟩ ⟨_, notRemoved, i, bad⟩
  let R := (trained V S sv).runs h
  have live : (S.table h).group j ∈ R.remaining := by
    by_contra missing
    exact notRemoved (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missing⟩)
  have hj : j ∈ S.draws h := by rw [samples]; exact Finset.mem_univ _
  have passes := (S.table h).drainSamplePass_actual D.scale (S.draws h) h D.u Finset.univ
    (sv.priced h) R hj live i
  exact (not_lt_of_ge passes) bad

theorem goodTraining_measures_le (h : Fin n) (samples : S.draws h = Finset.univ) (ε : ℝ≥0∞)
    (good : trainingPoints S h ∉ trainingFailure (stockSampleLaw v h (S.table h).stock)
      (fun i => stockEndpointFeature v (S.table h).stock D.scale h i false)
      Prod.fst Set.univ (2*n) ε) :
    stockSampleLaw v h (S.table h).stock (learnedBadEvent V S sv h) ≤ ε := by
  by_contra! tooLarge
  apply good
  have counted := ((trained V S sv).runs h).deletion_count
  have all : (trained V S sv).live h = Finset.univ := rfl
  simp only [Fintype.card_fin] at counted
  have count : (Finset.univ \ survivors V S sv h).card ≤ 2*(n-1) := by
    convert counted using 2
    ext j
    simp [survivors, all]
  exact ⟨_, _, count.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),
    tooLarge, learnedBad_no_training_hit V S sv h samples⟩

omit [∀ h, Fintype (A h)] in
private theorem groupBad_raw_mass (h : Fin n) (g : D.Index h) :
    stockEndpointMass v h (S.table h).stock (learnedBadEvent V S sv h) g =
      if g ∈ survivors V S sv h then
        groupBadMass v h D.scale (fun i => (trained V S sv).threshold i h) ((S.table h).stock g)
      else 0 := by
  let C := (S.table h).stock g
  let μ := virtualOwner (v h) C
  have support : ∀ᵐ x ∂μ, x ∈ Ioo 0 (chartShift C) := by
    rw [ae_iff]
    exact virtualOwner_support (v h) C
  have restricted : μ.restrict (Ioc 0 (chartShift C)) = μ :=
    Measure.restrict_eq_self_of_ae_mem
      (support.mono (fun _ hx => ⟨hx.1,hx.2.le⟩))
  change (μ.restrict (Ioc 0 (chartShift C))).real _ = _
  rw [restricted]
  by_cases alive : g ∈ survivors V S sv h
  · rw [if_pos alive]
    apply measureReal_congr
    filter_upwards [support] with x within
    have bounds : x ∈ Icc 0 (chartShift C) := ⟨within.1.le,within.2.le⟩
    obtain ⟨lo,hi⟩ := bounds
    change ((g,x) ∈ learnedBadEvent V S sv h) =
      (x ∈ groupBadSet v h D.scale (fun i => (trained V S sv).threshold i h) C)
    simp [learnedBadEvent, thresholdSet, alive, groupBadSet, lo, show x ≤ chartShift ((S.table h).stock g) from hi,
      stockEndpointFeature, C]
  · rw [if_neg alive]
    have empty : Prod.mk g ⁻¹' learnedBadEvent V S sv h = ∅ := by
      ext x
      simp [learnedBadEvent, thresholdSet, alive]
    rw [empty, measureReal_empty]

theorem learnedBad_scaled_mass_le (h : Fin n) (samples : S.draws h = Finset.univ)
    {ε : ℝ} (nonnegative : 0 ≤ ε)
    (good : trainingPoints S h ∉ trainingFailure (stockSampleLaw v h (S.table h).stock)
      (fun i => stockEndpointFeature v (S.table h).stock D.scale h i false)
      Prod.fst Set.univ (2*n) (ENNReal.ofReal ε)) :
    (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤ ε / (8*(n : ℝ)) := by
  have positive (g : D.Index h) : 0 < total h ((S.table h).stock g) := by
    rw [sv.stock]
    exact pos_of_mul_pos_right (V.unitPositive.trans_le (V.groupBounds h _
      (DrainStock.training_mem D.scale D.groups h g)).1) (V.scalePositive h).le
  let h0 : D.Index h := ⟨0,D.trainingStock_positive V h⟩
  have raw := stockEndpointMass_le_of_sampleLaw v h h0 (S.table h).stock positive
    (measurable_learnedBadEvent V S sv h) nonnegative
    (goodTraining_measures_le V S sv h samples (ENNReal.ofReal ε) good)
  have equality : (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) =
      D.scale h * ∑ g, stockEndpointMass v h (S.table h).stock (learnedBadEvent V S sv h) g := by
    simp_rw [groupBad_raw_mass V S sv h]
    rw [← Finset.sum_filter, Finset.mul_sum]
    simp [scaledBad]
  rw [equality]
  calc
    _ ≤ D.scale h * (ε * ∑ g, total h ((S.table h).stock g)) :=
      mul_le_mul_of_nonneg_left raw (V.scalePositive h).le
    _ = ε * ∑ g, pricedRowValue D.scale h ((S.table h).stock g) := by
      simp only [pricedRowValue, ← Finset.mul_sum]
      ring
    _ ≤ _ := by simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (training_stock_upper V S sv h) nonnegative

end
end Cake.Cubic.DrainTrialInput
