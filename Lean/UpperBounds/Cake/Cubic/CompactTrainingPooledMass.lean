import Cake.Cubic.CompactTrainingPhysicalBridge
import Cake.Cubic.CompactTrialResult

/-! The bad mass bound applies to the actual pooled menu threshold and
its recorded entering set. Subsequent retirements only remove bad mass. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {n q m : ℕ} [NeZero n] {v : Fin n → Valuation}

set_option maxHeartbeats 1800000 in
theorem compactPooled_sample_pass (H : ChartTable n (Fin q)) (scale : Fin n → ℝ)
    (observed : CompactSamples n q m) (initial : Finset (Fin q)) (u : ℝ) (rounds : ℕ)
    (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) (j : Fin m) (i : Fin n) (live : (observed c.center j).1 ∈ c.training.remaining) :
    stockEndpointFeature v H.cells scale c.center i true (compactRecordPoints (observed c.center) j) ≤ c.training.threshold i := by
  let T := compactTrainingTable H observed
  let a := (c.center,j)
  let g := T.group a
  have within : g ∈ initial := (R.snapshot_subsets present).1 (c.training.remaining_subset live)
  have sample : a ∈ compactCenterSamples c.center := by simp [a,compactCenterSamples]
  have leftOffer : (Sum.inr (a,true) : TrainingFeature (Fin n × Fin m) (Fin q)) ∈
      T.compactOffers compactCenterSamples initial c.center g := by
    rw [TrainingFeatureTable.compactOffers, if_pos within]
    exact trainingOffers_prefix _ _ _ _ _ sample
  have rightOffer : (Sum.inr (a,false) : TrainingFeature (Fin n × Fin m) (Fin q)) ∈
      T.compactOffers compactCenterSamples initial c.center g := by
    rw [TrainingFeatureTable.compactOffers, if_pos within]
    exact trainingOffers_suffix _ _ _ _ _ sample
  have wholeOffer : (Sum.inl g : TrainingFeature (Fin n × Fin m) (Fin q)) ∈
      T.compactOffers compactCenterSamples initial c.center g := by
    rw [TrainingFeatureTable.compactOffers, if_pos within]
    exact trainingOffers_whole _ _ _ _ _ (by rfl)
  have left := c.training.threshold_pass i live leftOffer
  have right := c.training.threshold_pass i live rightOffer
  have whole := c.training.threshold_pass i live wholeOffer
  have parent (j : Fin n) : (byValue (v j)).cells (H.cells g) = total j (H.cells g) := cells_actual (valid.1 _) j
  have read (j : Fin n) : chartPrefix (v j) (H.cells g) (T.mark a) = total j (T.left a) :=
    ((valid.2 a).2.2.2 j).1.symm
  have rest (j : Fin n) : total j (H.cells g) - total j (T.left a) = total j (T.right a) := by
    have balance : total j (T.left a) + total j (T.right a) = total j (H.cells g) :=
      ((valid.2 a).2.2.2 j).2
    linarith only [balance]
  change trueEndpointFeature v (H.cells g) scale c.center i true (T.mark a) ≤ c.training.threshold i
  unfold trueEndpointFeature endpointFeature
  simp only [parent,read,rest,if_true]
  exact max_le (max_le left right) whole

set_option maxHeartbeats 1800000 in
theorem compactPooled_mass_le (H : ChartTable n (Fin q)) (scale : Fin n → ℝ)
    (observed : CompactSamples n q m) (initial : Finset (Fin q)) (u : ℝ) (rounds : ℕ)
    (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {future : Finset (Fin q)} (subset : future ⊆ R.remaining) (ε : ℝ≥0∞)
    (good : compactRecordPoints (observed c.center) ∉ compactMissedCenter v c.center H.cells scale c.entering rounds ε) :
    stockSampleLaw v c.center H.cells (compactLearnedEvent v H.cells scale c.center c.entering future c.training.threshold) ≤ ε := by
  apply le_trans (measure_mono ?_)
  · by_contra! large
    apply good
    have count := c.training.deletion_count
    rw [Fintype.card_fin] at count
    have bounded : (c.entering \ c.training.remaining).card ≤ (rounds + 1) * n := by
      have eq : @SDiff.sdiff _ (@Finset.instSDiff _ (instDecidableEqFin q)) c.entering c.training.remaining =
          @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) c.entering c.training.remaining :=
        Finset.ext (fun j =>
          (@Finset.mem_sdiff (Fin q) (instDecidableEqFin q) c.entering c.training.remaining j).trans
            (@Finset.mem_sdiff (Fin q) (Classical.decEq _) c.entering c.training.remaining j).symm)
      rw [eq]
      exact count.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    refine ⟨c.training.threshold, c.entering \ c.training.remaining, bounded, large,?_⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨j,rfl⟩ ⟨enter,notRetired,i,high⟩
    have alive : (observed c.center j).1 ∈ c.training.remaining := by
      by_contra absent
      exact notRetired (Finset.mem_sdiff.mpr ⟨enter,absent⟩)
    exact (not_lt_of_ge (compactPooled_sample_pass H scale observed initial u rounds valid R present j i alive)) high
  · rintro x ⟨enter,notRetired,i,high⟩
    refine ⟨enter,?_,i,high⟩
    intro out
    apply notRetired
    refine Finset.mem_sdiff.mpr ⟨enter, ?_⟩
    exact fun live => (Finset.mem_sdiff.mp out).2 ((R.snapshot_subsets present).2 (subset live))

set_option maxHeartbeats 1800000 in
theorem compactPooled_scaled_mass_le (H : ChartTable n (Fin q)) (scale : Fin n → ℝ)
    (observed : CompactSamples n q m) (initial : Finset (Fin q)) (u : ℝ) (rounds : ℕ)
    (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {future : Finset (Fin q)} (subset : future ⊆ R.remaining)
    (positive : 0 < ∑ g, total c.center (H.cells g)) (nonnegative : 0 ≤ scale c.center) {ε : ℝ} (hε : 0 ≤ ε)
    (good : compactRecordPoints (observed c.center) ∉ compactMissedCenter v c.center H.cells scale c.entering rounds (ENNReal.ofReal ε)) :
    scale c.center * (∑ g, stockEndpointMass v c.center H.cells
      (compactLearnedEvent v H.cells scale c.center c.entering future c.training.threshold) g) ≤
        ε * ∑ g, scale c.center * total c.center (H.cells g) := by
  have bound := compactPooled_mass_le H scale observed initial u rounds valid R present subset (ENNReal.ofReal ε) good
  rw [stockSampleLaw_apply_nonnegative v c.center H.cells valid.1 (H.cell_nonneg c.center) positive
    (measurableSet_compactLearnedEvent v H.cells scale c.center c.entering future c.training.threshold),
    ENNReal.ofReal_le_ofReal_iff hε] at bound
  calc
    _ ≤ scale c.center * (ε * ∑ g, total c.center (H.cells g)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ positive).mp bound) nonnegative
    _ = _ := by simp only [← Finset.mul_sum]; ring

end
end Cake.Cubic
