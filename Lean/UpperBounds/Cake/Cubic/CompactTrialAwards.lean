import Cake.Cubic.TrainMenusCenterAwards
import Cake.Cubic.DrainTrainingPhysical

/-! Convert all compact training menus to actual recorded fragments.
Every originally matched parent is retired, including those whose award
was released by thresholding. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {A G : Type} [Fintype G] {k : ℕ}

namespace TrainingFeatureTable

variable (T : TrainingFeatureTable A G k) (scale : Fin k → ℝ)
    (samples : Fin k → Finset A) (u : ℝ) (rounds : ℕ) (centers : List (Fin k)) (live : Finset G)

def compactOffers (i : Fin k) (g : G) : Finset (TrainingFeature A G) :=
  if g ∈ live then T.offers (samples i) true g else ∅

abbrev CompactRun := CompactCenters (T.featureValue scale) (T.compactOffers samples live)
  u rounds centers live

omit [Fintype G] in
theorem compact_feature_bound {v : Fin k → Valuation} (valid : T.Valid v)
    (nonnegative : ∀ i, 0 ≤ scale i)
    (i center : Fin k) (g : G) (f : TrainingFeature A G) (offered : f ∈ T.offers (samples center) true g)
    (bound : scale i * total i (T.stock g) ≤ u) :
    0 ≤ T.featureValue scale i f ∧ T.featureValue scale i f ≤ u := by
  have hg := T.group_of_offer _ _ offered
  have balance := T.piece_complement valid f (byValue (v i))
  rw [hg, cells_actual (T.piece_sound valid f), cells_actual (T.complement_sound valid f),
    cells_actual (valid.1 g)] at balance
  have he := total_nonneg v _ (T.complement_sound valid f) i
  have h := total_nonneg v _ (T.piece_sound valid f) i
  exact ⟨mul_nonneg (nonnegative i) h,
    (mul_le_mul_of_nonneg_left (by linarith only [balance, he]) (nonnegative i)).trans bound⟩

def tryCompactRun : Option (T.CompactRun scale samples u rounds centers live) :=
  if h : 0 ≤ u ∧ ∀ j i g f, f ∈ T.compactOffers samples live j g →
      0 ≤ T.featureValue scale i f ∧ T.featureValue scale i f ≤ u then
    some (CompactCenters.choose _ _ u rounds h.1 h.2 centers live)
  else none

theorem tryCompactRun_success {v : Fin k → Valuation} (valid : T.Valid v) (hu : 0 ≤ u)
    (nonnegative : ∀ i, 0 ≤ scale i) (bound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ u) :
    ∃ R, T.tryCompactRun scale samples u rounds centers live = some R := by
  unfold tryCompactRun
  have h : ∀ j i g f, f ∈ T.compactOffers samples live j g →
      0 ≤ T.featureValue scale i f ∧ T.featureValue scale i f ≤ u := by
    intro h i g f hf
    by_cases hg : g ∈ live
    · have offered : f ∈ T.offers (samples h) true g := by simpa [compactOffers, hg] using hf
      exact T.compact_feature_bound scale samples u valid nonnegative i h g f offered (bound i g hg)
    · simp [compactOffers, hg] at hf
  rw [dif_pos ⟨hu, h⟩]
  exact ⟨_, rfl⟩

variable {T scale samples u rounds centers live}

def compactAwards (R : T.CompactRun scale samples u rounds centers live) (i : Fin k) : List (Cell k) :=
  (R.awards i).flatMap fun p => T.piece p.2

def compactClaim (R : T.CompactRun scale samples u rounds centers live) (g : G) :
    Option (TrainingFeature A G) :=
  ((List.finRange k).flatMap R.awards |>.find? (fun p => decide (p.1 = g))).map Prod.snd

def compactGroupCleanup (R : T.CompactRun scale samples u rounds centers live) (g : G) : List (Cell k) :=
  T.unassignedHalf (compactClaim R) g

def compactCleanup (R : T.CompactRun scale samples u rounds centers live) : List (List (Cell k)) :=
  (live \ R.remaining).toList.map (compactGroupCleanup R)

def compactRetained (R : T.CompactRun scale samples u rounds centers live) : List (Cell k) :=
  R.remaining.toList.flatMap T.stock

theorem compactAwards_sound {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) (i : Fin k) :
    Sound v (compactAwards R i) := by
  intro c hc j
  obtain ⟨p, _, hit⟩ := List.mem_flatMap.mp hc
  exact T.piece_sound valid p.2 c hit j

theorem compactGroupCleanup_sound {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) (g : G) :
    Sound v (compactGroupCleanup R g) := by
  cases he : compactClaim R g with
  | none => simpa [compactGroupCleanup, unassignedHalf, he] using valid.1 g
  | some f => simpa [compactGroupCleanup, unassignedHalf, he] using T.complement_sound valid f

theorem compactCleanup_sound {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) {C : List (Cell k)} (h : C ∈ compactCleanup R) :
    Sound v C := by
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
  exact compactGroupCleanup_sound valid R g

theorem compactRetained_sound {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) :
    Sound v (compactRetained R) := by
  intro c hc j
  obtain ⟨g, _, hit⟩ := List.mem_flatMap.mp hc
  exact valid.1 g c hit j

theorem compactAwards_value {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) (i j : Fin k) :
    R.values i j = scale i * total i (compactAwards R j) := by
  rw [← cells_actual (compactAwards_sound valid R j), R.award_values, compactAwards, cells_flatMap]
  simp_rw [T.featureValue_actual valid]
  generalize R.awards j = awards
  induction awards with
  | nil => simp
  | cons p ps ih => simp [ih, mul_add]

theorem compactAwards_support {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) :
    Supports (fun i j => scale i * total i (compactAwards R j))
      R.credits (fun i j => R.learnedMargin i j + R.crossGap i j) := by
  intro i j
  simpa only [compactAwards_value valid R] using R.comparison i j

theorem compactClaim_source (R : T.CompactRun scale samples u rounds centers live)
    {g : G} {f : TrainingFeature A G} (h : compactClaim R g = some f) :
    ∃ i, (g, f) ∈ R.awards i := by
  unfold compactClaim at h
  generalize found : ((List.finRange k).flatMap R.awards).find?
    (fun p : G × TrainingFeature A G => decide (p.1 = g)) = out at h
  cases out with
  | none => simp at h
  | some p =>
    have belongs := List.mem_of_find?_eq_some found
    have label := of_decide_eq_true (List.find?_some
      (p := fun p : G × TrainingFeature A G => decide (p.1 = g)) found)
    have feature : p.2 = f := by simpa using h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp belongs
    exact ⟨i, by simpa only [← label, ← feature, Prod.eta] using hi⟩

theorem compactClaim_owner (R : T.CompactRun scale samples u rounds centers live)
    {g : G} {f : TrainingFeature A G} (h : compactClaim R g = some f) : T.ownerGroup f = g := by
  obtain ⟨i, hi⟩ := compactClaim_source R h
  obtain ⟨_, snapshot, _, offered⟩ := R.award_mem i hi
  apply T.group_of_offer (samples snapshot.center) true
  by_cases hg : g ∈ live
  · simpa [compactOffers, hg] using offered
  · simp [compactOffers, hg] at offered

theorem compactClaim_unique (R : T.CompactRun scale samples u rounds centers live)
    {i j : Fin k} {g : G} {f h : TrainingFeature A G}
    (hi : (g, f) ∈ R.awards i) (hj : (g, h) ∈ R.awards j) : i = j ∧ f = h := by
  by_cases same : i = j
  · subst j
    have inj := (List.nodup_map_iff_inj_on ((R.award_groups_nodup i).of_map)).mp (R.award_groups_nodup i)
    exact ⟨rfl, congrArg Prod.snd (inj _ hi _ hj rfl)⟩
  · exact (R.award_groups_apart same hi hj).elim

theorem compactClaim_iff (R : T.CompactRun scale samples u rounds centers live)
    {g : G} {f : TrainingFeature A G} :
    compactClaim R g = some f ↔ ∃ i, (g, f) ∈ R.awards i := by
  refine ⟨compactClaim_source R, ?_⟩
  rintro ⟨i, hi⟩
  cases e : compactClaim R g with
  | none =>
    have missing : ((List.finRange k).flatMap R.awards).find?
        (fun p : G × TrainingFeature A G => decide (p.1 = g)) = none := by
      simpa only [compactClaim, Option.map_eq_none_iff] using e
    have mem : (g, f) ∈ (List.finRange k).flatMap R.awards :=
      List.mem_flatMap.mpr ⟨i, by simp, hi⟩
    have bad := List.find?_eq_none.mp missing _ mem
    simp at bad
  | some f' =>
    obtain ⟨j, hj⟩ := compactClaim_source R e
    rw [(compactClaim_unique R hj hi).2]

private def compactClaims (R : T.CompactRun scale samples u rounds centers live) :
    Finset (G × TrainingFeature A G) :=
  Finset.univ.biUnion fun i => (R.awards i).toFinset

private theorem mem_compactClaims (R : T.CompactRun scale samples u rounds centers live)
    (p : G × TrainingFeature A G) :
    p ∈ compactClaims R ↔ ∃ i, p ∈ R.awards i := by
  simp [compactClaims]

private theorem compactClaims_sum (R : T.CompactRun scale samples u rounds centers live)
    {B : Type} [AddCommMonoid B] (f : G × TrainingFeature A G → B) :
    (∑ p ∈ compactClaims R, f p) = ∑ i, ((R.awards i).map f).sum := by
  unfold compactClaims
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact List.sum_toFinset _ ((R.award_groups_nodup i).of_map)
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨g, f⟩ hi hj
    exact hne (compactClaim_unique R (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)).1

private theorem compactAssigned_sum (R : T.CompactRun scale samples u rounds centers live)
    {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (compactAwards R i)) =
      ∑ g ∈ live \ R.remaining, w.cells (T.assignedHalf (compactClaim R) g) := by
  let used := (compactClaims R).image Prod.fst
  have belongs : used ⊆ live \ R.remaining := by
    intro g hg
    obtain ⟨⟨_, f⟩, hf, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨i, hi⟩ := (mem_compactClaims R _).mp hf
    exact (R.award_mem i hi).1
  have zero (g : G) (hg : g ∉ used) : w.cells (T.assignedHalf (compactClaim R) g) = 0 := by
    cases eq : compactClaim R g with
    | none => simp [assignedHalf, eq]
    | some f => exact (hg (Finset.mem_image.mpr
        ⟨(g, f), (mem_compactClaims R _).mpr ((compactClaim_iff R).mp eq), rfl⟩)).elim
  have injective : Set.InjOn Prod.fst (compactClaims R : Set (G × TrainingFeature A G)) := by
    rintro ⟨g, f⟩ hp ⟨g', h⟩ hq same
    change g = g' at same
    subst g'
    obtain ⟨i, hi⟩ := (mem_compactClaims R _).mp hp
    obtain ⟨j, hj⟩ := (mem_compactClaims R _).mp hq
    rw [(compactClaim_unique R hi hj).2]
  calc
    _ = ∑ i, ((R.awards i).map fun p => w.cells (T.piece p.2)).sum := by
      simp_rw [compactAwards, cells_flatMap]
    _ = ∑ p ∈ compactClaims R, w.cells (T.piece p.2) := (compactClaims_sum R _).symm
    _ = ∑ p ∈ compactClaims R, w.cells (T.assignedHalf (compactClaim R) p.1) := by
      apply Finset.sum_congr rfl
      intro p hp
      have eq := (compactClaim_iff R).mpr ((mem_compactClaims R p).mp hp)
      simp [assignedHalf, eq]
    _ = ∑ g ∈ used, w.cells (T.assignedHalf (compactClaim R) g) :=
      (Finset.sum_image (f := fun g => w.cells (T.assignedHalf (compactClaim R) g)) injective).symm
    _ = _ := Finset.sum_subset belongs (fun g _ hg => zero g hg)

theorem compactContent {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live)
    {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (compactAwards R i)) + w.cells (compactCleanup R).flatten +
      w.cells (compactRetained R) = ∑ g ∈ live, w.cells (T.stock g) := by
  rw [compactAssigned_sum R w]
  have hclean : w.cells (compactCleanup R).flatten =
      ∑ g ∈ live \ R.remaining, w.cells (compactGroupCleanup R g) := by
    rw [compactCleanup, ← List.flatMap_def, cells_collectFinset]
  rw [hclean, compactRetained, cells_collectFinset, ← Finset.sum_add_distrib]
  have actual (g : G) : w.cells (T.assignedHalf (compactClaim R) g) +
      w.cells (compactGroupCleanup R g) = w.cells (T.stock g) := by
    cases he : compactClaim R g with
    | none => simp [assignedHalf, compactGroupCleanup, unassignedHalf, he]
    | some f =>
      simpa [assignedHalf, compactGroupCleanup, unassignedHalf, he, compactClaim_owner R he] using
        T.piece_complement valid f w
  simp_rw [actual]
  exact Finset.sum_sdiff R.remaining_subset

theorem compactCleanup_cap {v : Fin k → Valuation} (valid : T.Valid v)
    (R : T.CompactRun scale samples u rounds centers live) (nonnegative : ∀ i, 0 ≤ scale i)
    (bound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ u)
    (i : Fin k) {C : List (Cell k)} (h : C ∈ compactCleanup R) :
    scale i * total i C ≤ u := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
  have hLive := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hg)).1
  cases eq : compactClaim R g with
  | none => simpa [compactGroupCleanup, unassignedHalf, eq] using bound i g hLive
  | some f =>
    have balance := T.piece_complement valid f (byValue (v i))
    rw [compactClaim_owner R eq, cells_actual (T.piece_sound valid f), cells_actual (T.complement_sound valid f),
      cells_actual (valid.1 g)] at balance
    have pos := total_nonneg v _ (T.piece_sound valid f) i
    have smaller : total i (T.complement f) ≤ total i (T.stock g) := by linarith only [balance, pos]
    simpa [compactGroupCleanup, unassignedHalf, eq] using
      (mul_le_mul_of_nonneg_left smaller (nonnegative i)).trans (bound i g hLive)

end TrainingFeatureTable

end
end Cake.Cubic
