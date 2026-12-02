import Cake.Cubic.CompactTrialTaggedArcTransport
import Cake.Cubic.CertificateSampleQueries
import Cake.Cubic.SampleProduct

/-! Rejection depends on the original parent chart. A value seed is
counted as bad if any legal mark at that value would be bad. This event
has the same measure as testing one legal mark. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {k : ℕ}

def badValueSeeds (v : Valuation) (width : ℝ) (bad : Set ℝ) : Set UnitPoint :=
  {u | ∃ x ∈ Icc 0 width, v.mass 0 x = u.val * v.mass 0 width ∧ x ∈ bad}

theorem badValueSeeds_measure (v : Valuation) {width : ℝ} (positive : 0 < v.mass 0 width)
    {bad : Set ℝ} (measurable : MeasurableSet bad) :
    MeasurableSet (badValueSeeds v width bad) ∧
      uniformUnit (badValueSeeds v width bad) =
        (ENNReal.ofReal (v.mass 0 width))⁻¹ * v.measure.restrict (Ioc 0 width) bad := by
  obtain ⟨canonical, _, within, hits⟩ := exists_measurable_value_mark v positive
  have choose (u : UnitPoint) : ∃ x ∈ Icc 0 width,
      v.mass 0 x = u.val * v.mass 0 width ∧ (x ∈ bad ↔ u ∈ badValueSeeds v width bad) := by
    by_cases selected : u ∈ badValueSeeds v width bad
    · obtain ⟨x, inChart, value, present⟩ := selected
      exact ⟨x, inChart, value, ⟨fun hb => ⟨x, inChart, value, hb⟩, fun _ => present⟩⟩
    · have good : canonical u ∉ bad := fun c => selected ⟨canonical u, within u, hits u, c⟩
      exact ⟨canonical u, within u, hits u, by simp [good, selected]⟩
  choose mark markWithin markHits same using choose
  have mono : Monotone mark := by
    intro u w huw
    rcases eq_or_lt_of_le huw with eq | lt
    · rw [eq]
    · by_contra! wrong
      have mass := mass_monotone v 0 wrong.le
      rw [markHits, markHits] at mass
      exact (not_le_of_gt (mul_lt_mul_of_pos_right (show u.val < w.val from lt) positive)) mass
  have eq : mark ⁻¹' bad = badValueSeeds v width bad := Set.ext same
  have law := legal_value_draw_law v positive markWithin markHits
  refine ⟨eq ▸ mono.measurable measurable, ?_⟩
  rw [← eq, ← Measure.map_apply mono.measurable measurable, law, Measure.smul_apply, smul_eq_mul]

def originalEndpointBad (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k)
    (parent : PricedGroup k) (slot : ℕ) : Set ℝ :=
  {y | ∃ i, threshold i < trueEndpointFeature v parent scale ref i true (2 * (slot : ℝ) + y)}

theorem originalEndpointBad_measurable (v : Fin k → Valuation) (scale threshold : Fin k → ℝ)
    (ref : Fin k) (parent : PricedGroup k) (slot : ℕ) :
    MeasurableSet (originalEndpointBad v scale threshold ref parent slot) := by
  unfold originalEndpointBad
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    ((measurable_trueEndpointFeature v parent scale ref i true).comp (measurable_const.add measurable_id))

def taggedChartBad (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k)
    (C : TaggedParentChart k) : Set ℝ :=
  ⋃ j : Fin C.length,
    Icc (2 * (j.val : ℝ) + C[j.val].cell.interval.left.val) (2 * (j.val : ℝ) + C[j.val].cell.interval.right.val) ∩
      (fun x => x - 2 * (j.val : ℝ)) ⁻¹' originalEndpointBad v scale threshold ref C[j.val].parent C[j.val].slot

theorem taggedChartBad_measurable (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k)
    (C : TaggedParentChart k) : MeasurableSet (taggedChartBad v scale threshold ref C) :=
  MeasurableSet.iUnion fun j => measurableSet_Icc.inter
    ((measurable_id.sub measurable_const) (originalEndpointBad_measurable v scale threshold ref ..))

theorem EndpointInTaggedChart.in_bad {C : TaggedParentChart k} {x : ℝ} {p : ParentEndpoint k}
    (known : EndpointInTaggedChart C x p) (v : Fin k → Valuation) (scale threshold : Fin k → ℝ)
    (ref : Fin k) (bad : ¬ ∀ j, trueEndpointFeature v p.parent scale ref j true p.coordinate ≤ threshold j) :
    x ∈ taggedChartBad v scale threshold ref C := by
  obtain ⟨j, c, y, member, point, lo, hi, parent, coordinate⟩ := known
  have hj := List.getElem?_eq_some_iff.mp member
  rw [taggedChartBad]
  refine Set.mem_iUnion.mpr ⟨⟨j, hj.1⟩, ?_⟩
  simp only [hj.2, point, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage,
    originalEndpointBad, Set.mem_setOf_eq, add_sub_cancel_left]
  push Not at bad
  exact ⟨⟨add_le_add_right lo _, add_le_add_right hi _⟩, by simpa only [parent, coordinate] using bad⟩

def originalBadContent (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k) :
    ParentContent k ℝ≥0∞ where
  content parent slot :=
    let w := (v ref).measure.restrict (originalEndpointBad v scale threshold ref parent slot)
    ⟨fun c => w (Ioc c.left.val c.right.val), fun c y lo hi => by
      change w (Ioc c.left.val y.val) + w (Ioc y.val c.right.val) = w (Ioc c.left.val c.right.val)
      rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc lo hi]⟩

theorem taggedChartBad_at {v : Fin k → Valuation} {scale threshold : Fin k → ℝ} {ref : Fin k}
    {C : TaggedParentChart k} {p : Fin C.length} {y : ℝ}
    (inside : y ∈ Icc C[p.val].cell.interval.left.val C[p.val].cell.interval.right.val) :
    2 * (p.val : ℝ) + y ∈ taggedChartBad v scale threshold ref C ↔
      y ∈ originalEndpointBad v scale threshold ref C[p.val].parent C[p.val].slot := by
  rw [taggedChartBad, Set.mem_iUnion]
  constructor
  · rintro ⟨q, bounds, hb⟩
    have same : p = q := by
      rcases lt_trichotomy p q with earlier | rfl | later
      · have qp : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast earlier
        have low := bounds.1
        have loq := C[q.val].cell.interval.left.property.1
        have hip := C[p.val].cell.interval.right.property.2
        exfalso
        linarith only [qp, low, inside.2, loq, hip]
      · rfl
      · have qp : (q.val : ℝ) + 1 ≤ p.val := by exact_mod_cast later
        have high := bounds.2
        have lop := C[p.val].cell.interval.left.property.1
        have hiq := C[q.val].cell.interval.right.property.2
        exfalso
        linarith only [qp, high, inside.1, lop, hiq]
    subst q
    simpa only [Set.mem_preimage, add_sub_cancel_left] using hb
  · intro hb
    exact ⟨p, ⟨add_le_add_right inside.1 _, add_le_add_right inside.2 _⟩,
      by simpa only [Set.mem_preimage, add_sub_cancel_left] using hb⟩

theorem taggedChartBad_mass (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k)
    (C : TaggedParentChart k) :
    let A := virtualChartLayout (taggedCells C)
    (A.joined (v ref)).measure.restrict (Ioc 0 A.length) (taggedChartBad v scale threshold ref C) =
      (originalBadContent v scale threshold ref).total C := by
  let A := virtualChartLayout (taggedCells C)
  let bad := taggedChartBad v scale threshold ref C
  let w := originalBadContent v scale threshold ref
  change (A.joined (v ref)).measure.restrict (Ioc 0 A.length) bad = w.total C
  have measured := taggedChartBad_measurable v scale threshold ref C
  rw [Measure.restrict_apply measured]
  change (∑ p, A.piece (v ref) p) (bad ∩ Ioc 0 A.length) = _
  rw [Measure.finsetSum_apply]
  have sizes : (taggedCells C).length = C.length := by simp [taggedCells]
  rw [show w.total C = ∑ p : Fin C.length, w.value C[p.val] by
    rw [← Fin.sum_ofFn, List.ofFn_getElem_eq_map]
    rfl]
  refine Fintype.sum_equiv (finCongr sizes) _ _ (fun p => ?_)
  rw [ChartLayout.piece, Measure.map_apply (A.measurable_place p) (measured.inter measurableSet_Ioc),
    Measure.restrict_apply ((A.measurable_place p) (measured.inter measurableSet_Ioc))]
  have located (y : ℝ) : A.place p y = 2 * (p.val : ℝ) + y := by
    unfold ChartLayout.place
    change 2 * (p.val : ℝ) + A.left p + (y - A.left p) = _
    ring
  let q := finCongr sizes p
  have same : q.val = p.val := rfl
  change _ = (v ref).measure.restrict (originalEndpointBad v scale threshold ref C[q.val].parent C[q.val].slot)
    (Ioc C[q.val].cell.interval.left.val C[q.val].cell.interval.right.val)
  rw [Measure.restrict_apply measurableSet_Ioc]
  congr 1
  ext y
  have leftEq : A.left p = C[q.val].cell.interval.left.val := by simp [A, virtualChartLayout, taggedCells, same]
  have rightEq : A.right p = C[q.val].cell.interval.right.val := by simp [A, virtualChartLayout, taggedCells, same]
  constructor
  · rintro ⟨⟨inside, _⟩, phys⟩
    rw [leftEq, rightEq] at phys
    refine ⟨phys, ?_⟩
    change A.place p y ∈ bad at inside
    rw [located, ← same] at inside
    exact taggedChartBad_at ⟨phys.1.le, phys.2⟩ |>.mp inside
  · rintro ⟨phys, enlarged⟩
    refine ⟨⟨?_, ?_⟩, by rwa [leftEq, rightEq]⟩
    · change A.place p y ∈ bad
      rw [located, ← same]
      exact taggedChartBad_at ⟨phys.1.le, phys.2⟩ |>.mpr enlarged
    · obtain ⟨lo, hi⟩ := A.place_slot (p := p) (by rwa [leftEq, rightEq])
      exact ⟨(A.offsetPositive p).trans_lt lo, hi.trans (A.totalFits p)⟩

private theorem uniformUnit_nullPoint (u : UnitPoint) : uniformUnit {u} = 0 := by
  let embed : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [uniformUnit, Measure.comap_apply _ embed.injective (fun _ => embed.measurableSet_image.mpr)
    _ (measurableSet_singleton _), Set.image_singleton]
  simp

theorem taggedCircular_rejection_cover {v : Fin k → Valuation} {ref : Fin k} {length : ℝ}
    {C : TaggedParentChart k} (known : C.Correct v) (scale threshold : Fin k → ℝ)
    (positive : 0 < total ref (taggedCells C)) (nonnegative : 0 ≤ length)
    (fits : length ≤ total ref (taggedCells C)) :
    let A := virtualChartLayout (taggedCells C)
    ∃ bad : Set UnitPoint, MeasurableSet bad ∧
      uniformUnit bad ≤ 2 * (ENNReal.ofReal (total ref (taggedCells C)))⁻¹ *
        (A.joined (v ref)).measure.restrict (Ioc 0 A.length) (taggedChartBad v scale threshold ref C) ∧
      ∀ u out, TaggedArcPost v ref (u.val * total ref (taggedCells C)) length C out →
        out.passes scale ref threshold = false → u ∈ bad := by
  let A := virtualChartLayout (taggedCells C)
  let M := total ref (taggedCells C)
  let step : UnitPoint := ⟨length / M, div_nonneg nonnegative positive.le, (div_le_one positive).mpr fits⟩
  let seam : UnitPoint := ⟨1 - length / M, sub_nonneg.mpr step.property.2,
    sub_le_self 1 step.property.1⟩
  let B := taggedChartBad v scale threshold ref C
  let bad := badValueSeeds (A.joined (v ref)) A.length B
  have full : (A.joined (v ref)).mass 0 A.length = M :=
    (A.joined_total _).trans (virtualChartLayout_total v ref _ (TaggedParentChart.sound known))
  have valPositive : 0 < (A.joined (v ref)).mass 0 A.length := by rwa [full]
  have law := badValueSeeds_measure (A.joined (v ref)) valPositive
    (taggedChartBad_measurable v scale threshold ref C)
  have circ := circular_bad_endpoints step law.1
  refine ⟨(bad ∪ circularValueShift step ⁻¹' bad) ∪ {seam},
    (law.1.union ((circularValueShift_preserving step).measurable law.1)).union (measurableSet_singleton _), ?_, ?_⟩
  · have est := (measure_union_le (bad ∪ circularValueShift step ⁻¹' bad) {seam}).trans
      (add_le_add_left circ _)
    rw [uniformUnit_nullPoint, add_zero, law.2, full] at est
    simpa only [mul_assoc] using est
  · intro u out cert failed
    by_cases atSeam : u.val * M + length = M
    · apply Set.mem_union_right
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      change u.val = 1 - length / M
      calc
        _ = (M - length) / M := (eq_div_iff positive.ne').mpr (by linarith only [atSeam])
        _ = _ := by rw [sub_div, div_self positive.ne']
    have chartNonempty : C ≠ [] := by
      intro eq
      simp [eq, taggedCells, total] at positive
    have rotatedNonempty : out.first.right ++ out.first.left ≠ [] := by
      intro h
      have sides := List.append_eq_nil_iff.mp h
      have keep := cert.first.physical.2.2.2.2 ref
      simp [sides.1, sides.2, taggedCells, total] at keep
      exact positive.ne' (by simpa only [total, taggedCells, List.map_map] using keep.symm)
    obtain ⟨⟨x,p⟩, hp⟩ := Option.isSome_iff_exists.mp (cert.first.endpoint_exists chartNonempty)
    obtain ⟨⟨y,q⟩, hq⟩ := Option.isSome_iff_exists.mp (cert.second.endpoint_exists rotatedNonempty)
    have badSide : (¬ ∀ j, trueEndpointFeature v p.parent scale ref j true p.coordinate ≤ threshold j) ∨
        (¬ ∀ j, trueEndpointFeature v q.parent scale ref j true q.coordinate ≤ threshold j) := by
      by_contra! two
      have yes := (cert.passes_iff scale ref threshold).mpr ⟨x, y, p, q, hp, hq, two.1, two.2⟩
      rw [failed] at yes
      contradiction
    apply Set.mem_union_left
    rcases badSide with pBad | qBad
    · apply Set.mem_union_left
      have located := cert.first.shape.endpoint_in_chart hp
      have rightValue := (cert.first.endpoint_correct x p hp).2.2 ref
      rw [cert.first.physical.2.2.2.1] at rightValue
      exact ⟨x, by simpa only [A, virtualChartLayout, taggedCells, List.length_map] using located.inside,
        by rw [← chartPrefix_joined, full]; exact rightValue, located.in_bad v scale threshold ref pBad⟩
    · apply Set.mem_union_right
      obtain ⟨z, located, rightValue⟩ := cert.second_transport hq atSeam
      have rotated := circularValueShift_value u positive nonnegative fits
      exact ⟨z, by simpa only [A, virtualChartLayout, taggedCells, List.length_map] using located.inside,
        by rw [← chartPrefix_joined, full, rightValue]; exact rotated.symm,
        located.in_bad v scale threshold ref qBad⟩

end
end Cake.Cubic
