import Cake.Cubic.CompactTrainingRate

/-! A good conditional training sample certifies the bad endpoint mass of
its actual surviving center menu, even with data-dependent deletion. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {n q m : ℕ}

def compactRecordPoints (out : Fin m → GroupedSample q n) (a : Fin m) : Fin q × ℝ :=
  ((out a).1, (out a).2.point)

theorem measurable_compactRecordPoints : Measurable (compactRecordPoints (n := n) (q := q) (m := m)) := by
  apply measurable_pi_lambda
  intro a
  exact (measurable_fst.prodMk (measurable_sample_point.comp measurable_snd)).comp (measurable_pi_apply a)

def compactLearnedEvent (v : Fin n → Valuation) (stock : Stock q n) (scale : Fin n → ℝ) (h : Fin n)
    (live remaining : Finset (Fin q)) (threshold : Fin n → ℝ) : Set (Fin q × ℝ) :=
  thresholdSet (fun i => stockEndpointFeature v stock scale h i true) Prod.fst
    (compactEligibleEvent live) (live \ remaining) threshold

theorem measurableSet_compactLearnedEvent (v : Fin n → Valuation) (stock : Stock q n)
    (scale : Fin n → ℝ) (h : Fin n) (live remaining : Finset (Fin q)) (threshold : Fin n → ℝ) :
    MeasurableSet (compactLearnedEvent v stock scale h live remaining threshold) :=
  measurableSet_thresholdSet (fun i => measurable_stockEndpointFeature v stock scale h i true)
    measurable_fst (measurableSet_compactEligibleEvent live) _ _

theorem compactLearned_mass_le (v : Fin n → Valuation) (stock : Stock q n) (scale : Fin n → ℝ)
    (h : Fin n) (rounds : ℕ) (u : ℝ) (live : Finset (Fin q)) (out : Fin m → GroupedSample q n)
    (valid : (groupedFeatureTable stock out).Valid v) (ε : ℝ≥0∞)
    (good : compactRecordPoints out ∉ compactMissedCenter v h stock scale live rounds ε)
    (R : CompactTraining ((groupedFeatureTable stock out).featureValue scale)
      ((groupedFeatureTable stock out).compactLocalOffers Finset.univ live) h u rounds live) :
    stockSampleLaw v h stock (compactLearnedEvent v stock scale h live R.remaining R.threshold) ≤ ε := by
  by_contra! large
  apply good
  have count := R.deletion_count
  rw [Fintype.card_fin] at count
  have bounded : (live \ R.remaining).card ≤ (rounds + 1) * n := by
    have eq : @SDiff.sdiff _ (@Finset.instSDiff _ (instDecidableEqFin q)) live R.remaining =
        @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) live R.remaining :=
      Finset.ext (fun j =>
        (@Finset.mem_sdiff (Fin q) (instDecidableEqFin q) live R.remaining j).trans
          (@Finset.mem_sdiff (Fin q) (Classical.decEq _) live R.remaining j).symm)
    rw [eq]
    exact count.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine ⟨R.threshold, live \ R.remaining, bounded, large, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨enter,notRetired,i,high⟩
  have alive : (out a).1 ∈ R.remaining := by
    by_contra absent
    exact notRetired (Finset.mem_sdiff.mpr ⟨enter,absent⟩)
  have passes := (groupedFeatureTable stock out).compactLocal_sample_pass Finset.univ live
    scale h u rounds R valid (Finset.mem_univ a) alive i
  exact (not_lt_of_ge passes) high

end
end Cake.Cubic
