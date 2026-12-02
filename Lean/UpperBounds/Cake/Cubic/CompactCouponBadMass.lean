import Cake.Cubic.CompactTrialTaggedBadSeeds
import Cake.Cubic.CompactTrainingPooledMass
import Cake.Cubic.DrainTrialBadMass

/-! Relate the additive bad content on whole-parent tagged charts to the
same parent event used by the actual compact training law. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q m : ℕ} {v : Fin n → Valuation}

def wholeBadPositions (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (C : PricedGroup n) : Set ℝ :=
  {x | ∃ i, threshold i < trueEndpointFeature v C scale owner i true x}

private theorem measurable_wholeBadPositions (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (C : PricedGroup n) : MeasurableSet (wholeBadPositions v scale threshold owner C) := by
  unfold wholeBadPositions
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_trueEndpointFeature v C scale owner i true)

set_option maxHeartbeats 1500000 in
theorem wholeParent_badContent_eq (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (C : PricedGroup n) :
    (originalBadContent v scale threshold owner).total (tagWholeParent C) =
      (virtualOwner (v owner) C).restrict (Ioc 0 (chartShift C)) (wholeBadPositions v scale threshold owner C) := by
  let A := virtualChartLayout C
  let W := originalBadContent v scale threshold owner
  let bad := wholeBadPositions v scale threshold owner C
  let tagged := tagWholeParent C
  have badMeas : MeasurableSet bad := measurable_wholeBadPositions v scale threshold owner C
  have length : tagged.length = C.length := by
    have eq := congrArg List.length (taggedCells_tagWholeParent C)
    simpa [taggedCells,tagged] using eq
  change W.total tagged = (A.joined (v owner)).measure.restrict (Ioc 0 A.length) bad
  rw [Measure.restrict_apply badMeas]
  change W.total tagged = (∑ p, A.piece (v owner) p) (bad ∩ Ioc 0 A.length)
  rw [Measure.finsetSum_apply]
  rw [show W.total tagged = ∑ p : Fin tagged.length, W.value tagged[p.val] by
    rw [← Fin.sum_ofFn,List.ofFn_getElem_eq_map]
    rfl]
  refine Fintype.sum_equiv (finCongr length) _ _ (fun p => ?_)
  let j := finCongr length p
  have eq : tagged[p.val] = ⟨C[j.val], C, j.val, fun i => total i (C.take j.val)⟩ := by
    have known : C[j.val]? = some C[j.val] := List.getElem?_eq_getElem j.isLt
    exact Option.some.inj ((List.getElem?_eq_getElem p.isLt).symm.trans (tagWholeParent_getElem? C known))
  rw [eq,ChartLayout.piece,Measure.map_apply (A.measurable_place j) (badMeas.inter measurableSet_Ioc),
    Measure.restrict_apply ((A.measurable_place j) (badMeas.inter measurableSet_Ioc))]
  change (v owner).measure.restrict (originalEndpointBad v scale threshold owner C j.val)
    (Ioc C[j.val].interval.left.val C[j.val].interval.right.val) = _
  rw [Measure.restrict_apply measurableSet_Ioc]
  congr 1
  ext y
  have place : A.place j y = 2 * (j.val : ℝ) + y := by
    unfold ChartLayout.place
    change 2 * (j.val : ℝ) + A.left j + (y - A.left j) = _
    ring
  constructor
  · rintro ⟨inside,hbad⟩
    refine ⟨⟨?_,?_⟩,inside⟩
    · rwa [place]
    · obtain ⟨lo,hi⟩ := A.place_slot (p := j) (by exact inside)
      exact ⟨(A.offsetPositive j).trans_lt lo, hi.trans (A.totalFits j)⟩
  · rintro ⟨⟨hbad,_⟩,inside⟩
    refine ⟨inside,?_⟩
    change A.place j y ∈ bad at hbad
    rwa [place] at hbad

def tagWholeBank (stock : Stock q n) (live : Finset (Fin q)) : TaggedParentChart n :=
  live.toList.flatMap (fun g => tagWholeParent (stock g))

theorem tagWholeBank_correct (stock : Stock q n) (live : Finset (Fin q)) (sound : ∀ g, Sound v (stock g)) :
    (tagWholeBank stock live).Correct v := by
  intro c hc
  obtain ⟨g,_,present⟩ := List.mem_flatMap.mp hc
  exact tagWholeParent_checked v (stock g) (sound g) c present

set_option maxHeartbeats 1500000 in
theorem tagWholeBank_bad_eq (v : Fin n → Valuation) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (stock : Stock q n) (entering live : Finset (Fin q)) (subset : live ⊆ entering) :
    let C := tagWholeBank stock live
    let A := virtualChartLayout (taggedCells C)
    (A.joined (v owner)).measure.restrict (Ioc 0 A.length) (taggedChartBad v scale threshold owner C) =
      ENNReal.ofReal (∑ g, stockEndpointMass v owner stock
        (compactLearnedEvent v stock scale owner entering live threshold) g) := by
  dsimp only
  rw [taggedChartBad_mass]
  let μ (g : Fin q) := (virtualOwner (v owner) (stock g)).restrict (Ioc 0 (chartShift (stock g)))
  let E := compactLearnedEvent v stock scale owner entering live threshold
  have sum_append (ls : List (Fin q)) :
      (originalBadContent v scale threshold owner).total (ls.flatMap fun g => tagWholeParent (stock g)) =
        (ls.map fun g => μ g (wholeBadPositions v scale threshold owner (stock g))).sum := by
    induction ls with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.flatMap_cons, ParentContent.total_append, List.map_cons, List.sum_cons,ih,wholeParent_badContent_eq,μ]
  change (originalBadContent v scale threshold owner).total (live.toList.flatMap fun g => tagWholeParent (stock g)) = _
  rw [sum_append, ← List.sum_toFinset _ live.nodup_toList, Finset.toList_toFinset]
  have nonnegative (g : Fin q) : 0 ≤ stockEndpointMass v owner stock E g := measureReal_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => nonnegative g)]
  simp_rw [show ∀ g, ENNReal.ofReal (stockEndpointMass v owner stock E g) = μ g (Prod.mk g ⁻¹' E) from
    fun g => ENNReal.ofReal_toReal (measure_ne_top (μ g) _)]
  have split (g : Fin q) : μ g (Prod.mk g ⁻¹' E) =
      if g ∈ live then μ g (wholeBadPositions v scale threshold owner (stock g)) else 0 := by
    by_cases yes : g ∈ live
    · rw [if_pos yes]
      congr 1
      ext x
      simp [E,compactLearnedEvent,thresholdSet,compactEligibleEvent,subset yes,yes,wholeBadPositions,stockEndpointFeature]
    · rw [if_neg yes]
      have empty : Prod.mk g ⁻¹' E = ∅ := by
        ext x
        by_cases enters : g ∈ entering <;>
          simp [E,compactLearnedEvent,thresholdSet,compactEligibleEvent,enters,yes]
      rw [empty,measure_empty]
  simp_rw [split]
  rw [← Finset.sum_filter]
  simp

set_option maxHeartbeats 1600000 in
theorem compactPooled_tagged_rejection_cover [NeZero n] (H : ChartTable n (Fin q))
    (scale : Fin n → ℝ) (observed : CompactSamples n q m) (initial : Finset (Fin q))
    (u : ℝ) (rounds : ℕ) (valid : (compactTrainingTable H observed).Valid v)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {live : Finset (Fin q)} (subset : live ⊆ R.remaining)
    (scalePositive : 0 < scale c.center) {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (good : compactRecordPoints (observed c.center) ∉ compactMissedCenter v c.center H.cells scale c.entering rounds (ENNReal.ofReal ε))
    (remainingMass : α * (∑ g, total c.center (H.cells g)) ≤ total c.center (taggedCells (tagWholeBank H.cells live)))
    {length : ℝ} (nonnegative : 0 ≤ length) (fits : length ≤ total c.center (taggedCells (tagWholeBank H.cells live))) :
    let stock := tagWholeBank H.cells live
    let mass := total c.center (taggedCells stock)
    ∃ bad : Set UnitPoint, MeasurableSet bad ∧ uniformUnit bad ≤ ENNReal.ofReal (2*ε/α) ∧
      ∀ seed out, TaggedArcPost v c.center (seed.val * mass) length stock out →
        out.passes scale c.center c.training.threshold = false → seed ∈ bad := by
  let stock := tagWholeBank H.cells live
  let mass := total c.center (taggedCells stock)
  let totalOriginal := ∑ g, total c.center (H.cells g)
  let E := compactLearnedEvent v H.cells scale c.center c.entering live c.training.threshold
  let badRaw := ∑ g, stockEndpointMass v c.center H.cells E g
  have original : 0 < totalOriginal := H.row_pos c.center
  have hasMass : 0 < mass := (mul_pos hα original).trans_le remainingMass
  have cover := taggedCircular_rejection_cover (tagWholeBank_correct H.cells live valid.1)
    scale c.training.threshold hasMass nonnegative fits
  dsimp only at cover
  obtain ⟨bad,measured,upper,pass⟩ := cover
  refine ⟨bad,measured,upper.trans ?_,pass⟩
  have sub : live ⊆ c.entering := subset.trans ((R.snapshot_subsets present).2.trans c.training.remaining_subset)
  have bad_eq := tagWholeBank_bad_eq v scale c.training.threshold c.center H.cells c.entering live sub
  dsimp only at bad_eq
  rw [bad_eq]
  have scaled := compactPooled_scaled_mass_le H scale observed initial u rounds valid R present subset original
    scalePositive.le hε good
  have raw : badRaw ≤ ε * totalOriginal := by
    apply le_of_mul_le_mul_left _ scalePositive
    simpa only [← Finset.mul_sum, mul_left_comm ε (scale c.center), badRaw,totalOriginal,E] using scaled
  have nonneg : 0 ≤ badRaw := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  change 2 * (ENNReal.ofReal mass)⁻¹ * ENNReal.ofReal badRaw ≤ _
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos hasMass,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hasMass hα).mpr
  calc
    (2 * badRaw) * α ≤ (2 * (ε * totalOriginal)) * α := by gcongr
    _ = (2*ε) * (α*totalOriginal) := by ring
    _ ≤ (2*ε) * mass := mul_le_mul_of_nonneg_left remainingMass (by positivity)

end
end Cake.Cubic
