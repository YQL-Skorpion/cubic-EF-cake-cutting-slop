import Cake.Cubic.ValueSampling
import Mathlib.Data.ENNReal.BigOperators

/-! # Value sampling on disconnected charts

Each physical component is translated to its place on a synthetic line.
The sum of their translated measures is another finite atomless valuation.
Ordinary component-local Cut replies giving the requested value therefore
push forward to the joined chart law. -/
namespace Cake.Cubic

open MeasureTheory Set NearCubic
open scoped BigOperators ENNReal Classical
noncomputable section

structure ChartLayout (P : Type*) [LinearOrder P] where
  left : P → ℝ
  right : P → ℝ
  offset : P → ℝ
  length : ℝ
  componentOrder : ∀ p, left p ≤ right p
  offsetPositive : ∀ p, 0 ≤ offset p
  totalFits : ∀ p, offset p + (right p - left p) ≤ length
  ordered : ∀ p q, p < q → offset p + (right p - left p) ≤ offset q

variable {P : Type*} [LinearOrder P]

def ChartLayout.place (C : ChartLayout P) (p : P) (x : ℝ) : ℝ :=
  C.offset p + (x - C.left p)

def ChartLayout.physical (C : ChartLayout P) (p : P) (x : ℝ) : ℝ :=
  C.left p + (x - C.offset p)

theorem ChartLayout.measurable_place (C : ChartLayout P) (p : P) : Measurable (C.place p) :=
  measurable_const.add (measurable_id.sub measurable_const)

theorem ChartLayout.measurable_physical (C : ChartLayout P) (p : P) : Measurable (C.physical p) :=
  measurable_const.add (measurable_id.sub measurable_const)

@[simp] theorem ChartLayout.physical_place (C : ChartLayout P) (p : P) (x : ℝ) :
    C.physical p (C.place p x) = x := by simp only [ChartLayout.physical, ChartLayout.place]; ring

def ChartLayout.piece (C : ChartLayout P) (v : Valuation) (p : P) : Measure ℝ :=
  (v.measure.restrict (Ioc (C.left p) (C.right p))).map (C.place p)

private theorem ChartLayout.piece_finite (C : ChartLayout P) (v : Valuation) (p : P) (A : Set ℝ) :
    C.piece v p A < ∞ := by
  exact (measure_mono (subset_univ A)).trans_lt (by
    rw [ChartLayout.piece, Measure.map_apply (C.measurable_place p) MeasurableSet.univ]
    exact measure_lt_top _ _)

private theorem ChartLayout.piece_nullPoint (C : ChartLayout P) (v : Valuation) (p : P) (x : ℝ) :
    C.piece v p {x} = 0 := by
  have e : C.place p ⁻¹' {x} = {C.physical p x} := by
    ext y
    change C.offset p + (y - C.left p) = x ↔ y = C.left p + (x - C.offset p)
    constructor <;> intro h <;> linarith
  rw [ChartLayout.piece, Measure.map_apply (C.measurable_place p) (measurableSet_singleton _), e]
  exact measure_singleton _

variable [Fintype P]

/-- The joined measure is defined on the same real line type as a valuation.
Its support may use a different length than the original cake. -/
def ChartLayout.joined (C : ChartLayout P) (v : Valuation) : Valuation where
  measure := ∑ p, C.piece v p
  finite := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun p _ => C.piece_finite v p _⟩
  atomless := ⟨fun x => by
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun p _ => C.piece_nullPoint v p x⟩

omit [Fintype P] in
theorem ChartLayout.piece_prefix (C : ChartLayout P) (v : Valuation) (p : P) (y : ℝ) :
    (C.piece v p).real (Ioc 0 y) =
      v.mass (C.left p) (min (C.right p) (C.physical p y)) := by
  unfold Measure.real ChartLayout.piece Valuation.mass
  rw [Measure.map_apply (C.measurable_place p) measurableSet_Ioc,
    Measure.restrict_apply ((C.measurable_place p) measurableSet_Ioc)]
  have eq : C.place p ⁻¹' Ioc 0 y ∩ Ioc (C.left p) (C.right p) =
      Ioc (C.left p) (min (C.right p) (C.physical p y)) := by
    ext x
    change
      (0 < C.offset p + (x - C.left p) ∧ C.offset p + (x - C.left p) ≤ y) ∧
        (C.left p < x ∧ x ≤ C.right p) ↔
        C.left p < x ∧ x ≤ min (C.right p) (C.left p + (y - C.offset p))
    rw [le_min_iff]
    constructor
    · rintro ⟨⟨_, h⟩, hx, hr⟩
      exact ⟨hx, hr, by linarith⟩
    · rintro ⟨hx, hr, h⟩
      exact ⟨⟨by linarith [C.offsetPositive p], by linarith⟩, hx, hr⟩
  rw [eq]
  rfl

theorem ChartLayout.joined_prefix_sum (C : ChartLayout P) (v : Valuation) (y : ℝ) :
    (C.joined v).mass 0 y =
      ∑ p, v.mass (C.left p) (min (C.right p) (C.physical p y)) := by
  unfold Valuation.mass at *
  change ((∑ p, C.piece v p) (Ioc 0 y)).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun p _ => C.piece_prefix v p y
  · exact fun p _ => (C.piece_finite v p _).ne

def ChartLayout.total (C : ChartLayout P) (v : Valuation) : ℝ :=
  ∑ p, v.mass (C.left p) (C.right p)

theorem ChartLayout.joined_total (C : ChartLayout P) (v : Valuation) :
    (C.joined v).mass 0 C.length = C.total v := by
  rw [C.joined_prefix_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : C.right p ≤ C.physical p C.length := by
    unfold ChartLayout.physical
    linarith [C.totalFits p]
  rw [min_eq_left h]

def ChartLayout.previous (C : ChartLayout P) (v : Valuation) (p : P) : ℝ :=
  ∑ q, if q < p then v.mass (C.left q) (C.right q) else 0

/-- The joined prefix is exactly the cached value of preceding components
plus the component-local answer. -/
theorem ChartLayout.joined_prefix (C : ChartLayout P) (v : Valuation) (p : P) (x : ℝ)
    (hx : x ∈ Icc (C.left p) (C.right p)) :
    (C.joined v).mass 0 (C.place p x) = C.previous v p + v.mass (C.left p) x := by
  rw [C.joined_prefix_sum]
  unfold ChartLayout.previous
  have each (q : P) :
      v.mass (C.left q) (min (C.right q) (C.physical q (C.place p x))) =
        (if q < p then v.mass (C.left q) (C.right q) else 0) +
        (if q = p then v.mass (C.left p) x else 0) := by
    rcases lt_trichotomy q p with before | rfl | after
    · have h : C.right q ≤ C.physical q (C.place p x) := by
        unfold ChartLayout.physical ChartLayout.place
        linarith [C.ordered q p before, hx.1]
      simp [min_eq_left h, before, before.ne]
    · simp [min_eq_right hx.2]
    · have h : C.physical q (C.place p x) ≤ C.left q := by
        unfold ChartLayout.physical ChartLayout.place
        linarith [C.ordered p q after, hx.2]
      have zero : v.mass (C.left q) (min (C.right q) (C.physical q (C.place p x))) = 0 := by
        unfold Valuation.mass
        rw [Ioc_eq_empty_of_le ((min_le_right _ _).trans h)]
        simp
      simp [zero, not_lt_of_gt after, after.ne']
  simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Every policy returning legal component-local marks has the same joined
value-coordinate sampling law. The component selector and the cut reply
may vary with the random draw. -/
theorem legal_joined_chart_draw (C : ChartLayout P) (v : Valuation) (positive : 0 < C.total v)
    (choose : UnitPoint → P) (mark : UnitPoint → ℝ)
    (within : ∀ u, mark u ∈ Icc (C.left (choose u)) (C.right (choose u)))
    (attains : ∀ u, C.previous v (choose u) + v.mass (C.left (choose u)) (mark u) =
      u.val * C.total v) :
    uniformUnit.map (fun u => C.place (choose u) (mark u)) =
      (ENNReal.ofReal (C.total v))⁻¹ • (C.joined v).measure.restrict (Ioc 0 C.length) := by
  have positive' : 0 < (C.joined v).mass 0 C.length := by rwa [C.joined_total]
  have inRange (u : UnitPoint) : C.place (choose u) (mark u) ∈ Icc 0 C.length := by
    obtain ⟨lo, hi⟩ := within u
    unfold ChartLayout.place
    exact ⟨by linarith [C.offsetPositive (choose u)], by linarith [C.totalFits (choose u)]⟩
  have mass (u : UnitPoint) : (C.joined v).mass 0 (C.place (choose u) (mark u)) =
      u.val * (C.joined v).mass 0 C.length := by
    rw [C.joined_prefix _ _ _ (within u), C.joined_total]
    exact attains u
  simpa only [C.joined_total] using legal_value_draw_law (C.joined v) positive' inRange mass

def ChartLayout.slot (C : ChartLayout P) (p : P) : Set ℝ :=
  Ioc (C.offset p) (C.offset p + (C.right p - C.left p))

omit [Fintype P] in
theorem ChartLayout.place_slot (C : ChartLayout P) {p : P} {x : ℝ}
    (hx : x ∈ Ioc (C.left p) (C.right p)) : C.place p x ∈ C.slot p := by
  obtain ⟨hxL, hxR⟩ := hx
  unfold ChartLayout.place ChartLayout.slot
  exact ⟨by linarith, by linarith⟩

omit [Fintype P] in
theorem ChartLayout.slot_disjoint (C : ChartLayout P) {p q : P} (different : p ≠ q) :
    Disjoint (C.slot p) (C.slot q) := by
  rcases lt_or_gt_of_ne different with less | greater
  · apply Set.Ioc_disjoint_Ioc_of_le (C.ordered p q less)
  · exact (Set.Ioc_disjoint_Ioc_of_le (C.ordered q p greater)).symm

def ChartLayout.placeSet (C : ChartLayout P) (B : Set ℝ) : Set ℝ :=
  ⋃ p, C.slot p ∩ C.physical p ⁻¹' B

theorem ChartLayout.measurable_placeSet (C : ChartLayout P) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (C.placeSet B) :=
  MeasurableSet.iUnion fun p => measurableSet_Ioc.inter ((C.measurable_physical p) hB)

omit [Fintype P] in
theorem ChartLayout.mem_placeSet (C : ChartLayout P) {B : Set ℝ} {p : P} {x : ℝ}
    (hx : x ∈ Ioc (C.left p) (C.right p)) : C.place p x ∈ C.placeSet B ↔ x ∈ B := by
  have placed := C.place_slot hx
  constructor
  · intro h
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion.mp h
    have eq : p = q := by
      by_contra different
      exact Set.disjoint_left.mp (C.slot_disjoint different) placed hq
    subst q
    simpa only [mem_preimage, C.physical_place] using hxq
  · intro h
    exact Set.mem_iUnion.mpr ⟨p, placed, by simpa only [mem_preimage, C.physical_place]⟩

/-- The joined event has the sum of the original components' masses. -/
theorem ChartLayout.placeSet_mass (C : ChartLayout P) (v : Valuation) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (C.joined v).measure.restrict (Ioc 0 C.length) (C.placeSet B) =
      (∑ p, v.measure.restrict (Ioc (C.left p) (C.right p))) B := by
  rw [Measure.restrict_apply (C.measurable_placeSet hB)]
  change (∑ p, C.piece v p) (C.placeSet B ∩ Ioc 0 C.length) = _
  simp only [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ChartLayout.piece,
    Measure.map_apply (C.measurable_place p) ((C.measurable_placeSet hB).inter measurableSet_Ioc),
    Measure.restrict_apply ((C.measurable_place p) ((C.measurable_placeSet hB).inter measurableSet_Ioc)),
    Measure.restrict_apply hB]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨h, _⟩, hx⟩
    exact ⟨(C.mem_placeSet hx).mp h, hx⟩
  · rintro ⟨hb, hx⟩
    have hplace := C.place_slot hx
    exact ⟨⟨(C.mem_placeSet hx).mpr hb,
      (C.offsetPositive p).trans_lt hplace.1, hplace.2.trans (C.totalFits p)⟩, hx⟩

/-- Back on the physical line, the returned position has the normalized
component measure. A chart seam can be returned by a legal Cut policy,
but the seam event is null. -/
theorem legal_chart_draw (C : ChartLayout P) (v : Valuation) (positive : 0 < C.total v)
    (choose : UnitPoint → P) (mark : UnitPoint → ℝ) (markMeasurable : Measurable mark)
    (within : ∀ u, mark u ∈ Icc (C.left (choose u)) (C.right (choose u)))
    (attains : ∀ u, C.previous v (choose u) + v.mass (C.left (choose u)) (mark u) =
      u.val * C.total v) :
    uniformUnit.map mark = (ENNReal.ofReal (C.total v))⁻¹ •
      (∑ p, v.measure.restrict (Ioc (C.left p) (C.right p))) := by
  let sample (u : UnitPoint) := C.place (choose u) (mark u)
  have read (u : UnitPoint) : (C.joined v).mass 0 (sample u) = u.val * C.total v :=
    (C.joined_prefix _ _ _ (within u)).trans (attains u)
  have monotone : Monotone sample := by
    intro u w h
    rcases eq_or_lt_of_le h with rfl | h
    · rfl
    · by_contra! bad
      have le := mass_monotone (C.joined v) 0 bad.le
      rw [read, read] at le
      have coe : (u : ℝ) < (w : ℝ) := h
      exact (not_le_of_gt (mul_lt_mul_of_pos_right coe positive)) le
  have sampleMeas : Measurable sample := monotone.measurable
  have law := legal_joined_chart_draw C v positive choose mark within attains
  change uniformUnit.map sample = _ at law
  let seams := Set.range C.offset
  have seamMeas : MeasurableSet seams := (Set.finite_range _).measurableSet
  have seamZero : (C.joined v).measure seams = 0 :=
    (Set.finite_range _).countable.measure_zero _
  have bad : uniformUnit (sample ⁻¹' seams) = 0 := by
    rw [← Measure.map_apply sampleMeas seamMeas, law, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply seamMeas]
    have restricted : (C.joined v).measure (seams ∩ Ioc 0 C.length) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq seamZero) bot_le
    rw [restricted, mul_zero]
  have almost : ∀ᵐ u ∂uniformUnit, mark u ∈ Ioc (C.left (choose u)) (C.right (choose u)) := by
    filter_upwards [compl_mem_ae_iff.mpr bad] with u no
    have h := within u
    refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
    intro e
    apply no
    refine ⟨choose u, ?_⟩
    simp [sample, ChartLayout.place, e]
  ext B hB
  rw [Measure.map_apply markMeasurable hB, Measure.smul_apply, smul_eq_mul]
  have event : (mark ⁻¹' B) =ᵐ[uniformUnit] (sample ⁻¹' C.placeSet B) := by
    filter_upwards [almost] with u h
    exact propext (C.mem_placeSet h).symm
  rw [measure_congr event, ← Measure.map_apply sampleMeas (C.measurable_placeSet hB), law,
    Measure.smul_apply, smul_eq_mul, C.placeSet_mass v hB]

theorem legal_disjoint_chart_draw (C : ChartLayout P) (v : Valuation) (positive : 0 < C.total v)
    (choose : UnitPoint → P) (mark : UnitPoint → ℝ) (markMeasurable : Measurable mark)
    (within : ∀ u, mark u ∈ Icc (C.left (choose u)) (C.right (choose u)))
    (attains : ∀ u, C.previous v (choose u) + v.mass (C.left (choose u)) (mark u) =
      u.val * C.total v)
    (physicalDisjoint : Pairwise (fun p q => Disjoint (Ioc (C.left p) (C.right p))
      (Ioc (C.left q) (C.right q)))) :
    uniformUnit.map mark = (ENNReal.ofReal (C.total v))⁻¹ •
      v.measure.restrict (⋃ p, Ioc (C.left p) (C.right p)) := by
  rw [Measure.restrict_iUnion physicalDisjoint (fun _ => measurableSet_Ioc), Measure.sum_fintype]
  exact legal_chart_draw C v positive choose mark markMeasurable within attains

end
end Cake.Cubic
