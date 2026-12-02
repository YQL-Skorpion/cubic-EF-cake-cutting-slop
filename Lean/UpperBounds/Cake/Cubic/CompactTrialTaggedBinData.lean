import Cake.Cubic.CompactTrialTaggedInitialMeasurable
import Cake.Cubic.CompactTrialTaggedBins

/-! Borel binning and load checks for a variable list of original-parent fragments. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {k cap : ℕ} [NeZero k]

private def seedAt (seed : List UnitPoint) (j : ℕ) : UnitPoint :=
  seed[j]?.getD ⟨0,by simp⟩

private theorem measurable_seedAt (j : ℕ) : Measurable (fun seed => seedAt seed j) :=
  by
    have pick : Measurable (fun seed : List UnitPoint => seed[j]?) :=
      measurable_list_indexOption.comp (measurable_id.prodMk (measurable_const (a := j)))
    have run := (measurable_option_elim_with measurable_snd measurable_id).comp
      ((measurable_const (a := (⟨0,by simp⟩ : UnitPoint))).prodMk pick)
    convert run using 1
    funext seed
    simp only [Function.comp_apply, id_eq, seedAt]
    cases seed[j]? <;> rfl

def taggedSeedBinsFromList (fragments : List (CompactParentFragment k)) (seeds : List UnitPoint) :
    TaggedReferenceBins (Fin k) k :=
  fun bin => (fragments.mapIdx fun j frag => if uniformTag k (seedAt seeds j) = bin then frag.tagged else []).flatten

theorem measurable_taggedSeedBinsFromList : Measurable
    (fun p : List (CompactParentFragment k) × List UnitPoint => taggedSeedBinsFromList p.1 p.2) := by
  apply measurable_pi_lambda
  intro bin
  let Input := List UnitPoint × CompactParentFragment k
  have each (j : ℕ) : Measurable (fun p : Input =>
      if uniformTag k (seedAt p.1 j) = bin then p.2.tagged else []) := by
    have test : MeasurableSet {p : Input | uniformTag k (seedAt p.1 j) = bin} :=
      ((uniformTag_measurable k).comp ((measurable_seedAt j).comp measurable_fst)) (measurableSet_singleton _)
    exact @Measurable.ite _ _ _ _ _ _ (fun p : Input => uniformTag k (seedAt p.1 j) = bin)
      (fun _ => inferInstance) test (measurable_fragment_tagged.comp measurable_snd) measurable_const
  exact measurable_list_flatten.comp (measurable_list_mapIdx_with each)

theorem taggedSeedBinsFromList_exact (out : CompactCouponBatch k)
    (seeds : Fin out.parentFragments.length → UnitPoint) :
    taggedSeedBinsFromList out.parentFragments (List.ofFn seeds) = out.taggedSeedBins k seeds := by
  funext bin
  unfold taggedSeedBinsFromList CompactCouponBatch.taggedSeedBins taggedPhysicalBins
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hr
  have fits : j < out.parentFragments.length := by simpa using hr
  simp [seedAt, List.getElem?_ofFn, fits]

omit [NeZero k] in
theorem measurableSet_compactTaggedLoadPass (ref : Fin k) :
    MeasurableSet {p : ℝ × TaggedReferenceBins (Fin k) k | compactTaggedLoadPass ref p.1 p.2} := by
  let Input := ℝ × TaggedReferenceBins (Fin k) k
  have each (i : Fin k) : Measurable (fun p : Input => total ref (taggedBinsPhysical p.2 i) / p.1) :=
    ((measurable_chart_total ref).comp (measurable_taggedCells.comp
      ((measurable_pi_apply i).comp measurable_snd))).div measurable_fst
  have eq : {p : Input | compactTaggedLoadPass ref p.1 p.2} = ⋂ i : Fin k,
      {p : Input | total ref (taggedBinsPhysical p.2 i) / p.1 ∈ Icc ((1 - 1 / 32) / (k : ℝ)) ((1 + 1 / 32) / (k : ℝ))} := by
    ext p
    simp [compactTaggedLoadPass]
  rw [eq]
  exact MeasurableSet.iInter (fun i => each i measurableSet_Icc)

end
end Cake.Cubic
