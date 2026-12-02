import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-! Replacing a missed set by a witness in a countable class, without asking
the thresholds or the deleted groups to be independent of the observations. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

section

variable {I G Ω : Type*} [Fintype I] [MeasurableSpace Ω]

def thresholdSet (f : I → Ω → ℝ) (group : Ω → G) (eligible : Set Ω) (deleted : Finset G)
    (threshold : I → ℝ) : Set Ω :=
  {x | x ∈ eligible ∧ group x ∉ deleted ∧ ∃ i, threshold i < f i x}

theorem measurableSet_thresholdSet [MeasurableSpace G] [MeasurableSingletonClass G]
    {f : I → Ω → ℝ} (featureMeasurable : ∀ i, Measurable (f i))
    {group : Ω → G} (groupMeasurable : Measurable group) {eligible : Set Ω}
    (eligibleMeasurable : MeasurableSet eligible) (deleted : Finset G) (threshold : I → ℝ) :
    MeasurableSet (thresholdSet f group eligible deleted threshold) := by
  have repr : thresholdSet f group eligible deleted threshold =
      eligible ∩ ((group ⁻¹' (deleted : Set G))ᶜ ∩ ⋃ i, f i ⁻¹' Ioi (threshold i)) := by
    ext x; simp [thresholdSet]; tauto
  rw [repr]
  exact eligibleMeasurable.inter ((groupMeasurable deleted.measurableSet).compl.inter
    (MeasurableSet.iUnion fun i => featureMeasurable i measurableSet_Ioi))

omit [Fintype I] [MeasurableSpace Ω] in
theorem thresholdSet_antitone (f : I → Ω → ℝ) (group : Ω → G) (eligible : Set Ω)
    (deleted : Finset G) : Antitone (thresholdSet f group eligible deleted) := by
  intro a b hab x hx
  obtain ⟨hel, hdel, i, hi⟩ := hx
  exact ⟨hel, hdel, i, (hab i).trans_lt hi⟩

/-- An arbitrary real threshold vector that misses the sample and has too
much mass can be replaced by rational thresholds with both properties. -/
theorem exists_rational_threshold_witness {μ : Measure Ω} {ε : ℝ≥0∞}
    {f : I → Ω → ℝ} {group : Ω → G} {eligible sample : Set Ω} {deleted : Finset G}
    {threshold : I → ℝ} (large : ε < μ (thresholdSet f group eligible deleted threshold))
    (missed : Disjoint sample (thresholdSet f group eligible deleted threshold)) :
    ∃ q : I → ℚ, ε < μ (thresholdSet f group eligible deleted (fun i => q i)) ∧
      Disjoint sample (thresholdSet f group eligible deleted (fun i => q i)) := by
  classical
  let Above := {q : I → ℚ // ∀ i, threshold i < (q i : ℝ)}
  let family (q : Above) := thresholdSet f group eligible deleted (fun i => (q.val i : ℝ))
  have covers : (⋃ q, family q) = thresholdSet f group eligible deleted threshold := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact thresholdSet_antitone f group eligible deleted (fun i => (q.property i).le) hq
    · rintro ⟨hel, hdel, i, hi⟩
      obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn hi
      have upper (j : I) : ∃ q : ℚ, threshold j < (q : ℝ) :=
        (exists_rat_btwn (lt_add_one (threshold j))).imp (fun _ h => h.1)
      choose q hq using upper
      refine ⟨⟨fun j => if j = i then b else q j, ?_⟩, hel, hdel, i, ?_⟩
      · intro j
        by_cases h : j = i
        · subst j; simpa using hb₁
        · simpa [h] using hq j
      · simpa using hb₂
  have directed : Directed (· ⊆ ·) family := by
    intro a b
    refine ⟨⟨fun i => min (a.val i) (b.val i), ?_⟩, ?_, ?_⟩
    · intro i
      simpa only [Rat.cast_min, lt_min_iff] using And.intro (a.property i) (b.property i)
    · apply thresholdSet_antitone
      intro i
      simp only [Rat.cast_min, min_le_left]
    · apply thresholdSet_antitone
      intro i
      simp only [Rat.cast_min, min_le_right]
  rw [← covers, directed.measure_iUnion] at large
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp large
  exact ⟨q.val, hq, missed.mono_right
    (thresholdSet_antitone f group eligible deleted (fun i => (q.property i).le))⟩

/-- The event of missing any large admissible set is measurable. This
quantifies over arbitrary real thresholds picked after seeing the sample. -/
theorem measurableSet_missing_threshold {A : Type*} [Fintype A]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {μ : Measure Ω} {ε : ℝ≥0∞} {f : I → Ω → ℝ} (features : ∀ i, Measurable (f i))
    {group : Ω → G} (groupMeasurable : Measurable group) {eligible : Set Ω}
    (eligibleMeasurable : MeasurableSet eligible) (d : ℕ) :
    MeasurableSet {sample : A → Ω | ∃ (threshold : I → ℝ) (deleted : Finset G),
      deleted.card ≤ d ∧ ε < μ (thresholdSet f group eligible deleted threshold) ∧
        Disjoint (range sample) (thresholdSet f group eligible deleted threshold)} := by
  let Witness := {w : (I → ℚ) × Finset G // w.2.card ≤ d ∧
    ε < μ (thresholdSet f group eligible w.2 (fun i => w.1 i))}
  let hits (w : Witness) := thresholdSet f group eligible w.val.2 (fun i => w.val.1 i)
  let misses (w : Witness) : Set (A → Ω) := ⋂ j, (fun sample : A → Ω => sample j) ⁻¹' (hits w)ᶜ
  have missed_iff (w : Witness) (sample : A → Ω) :
      sample ∈ misses w ↔ Disjoint (range sample) (hits w) := by
    simp only [misses, mem_iInter, mem_preimage, mem_compl_iff, Set.disjoint_left,
      mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have repr : {sample : A → Ω | ∃ (threshold : I → ℝ) (deleted : Finset G),
      deleted.card ≤ d ∧ ε < μ (thresholdSet f group eligible deleted threshold) ∧
        Disjoint (range sample) (thresholdSet f group eligible deleted threshold)} =
        ⋃ w, misses w := by
    ext sample
    rw [mem_iUnion]
    constructor
    · rintro ⟨threshold, deleted, few, large, disjoint⟩
      obtain ⟨q, hq, miss⟩ := exists_rational_threshold_witness large disjoint
      exact ⟨⟨(q, deleted), few, hq⟩, (missed_iff _ _).2 miss⟩
    · rintro ⟨w, miss⟩
      exact ⟨fun i => w.val.1 i, w.val.2, w.property.1, w.property.2, (missed_iff w _).1 miss⟩
  rw [repr]
  apply MeasurableSet.iUnion
  intro w
  apply MeasurableSet.iInter
  intro j
  exact measurable_pi_apply j
    (measurableSet_thresholdSet features groupMeasurable eligibleMeasurable _ _).compl

end
end Cake.Cubic
