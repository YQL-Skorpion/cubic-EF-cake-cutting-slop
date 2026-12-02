import Cake.Cubic.TrainingFeatures
import Cake.Cubic.TrainMenusAwards
import Cake.Cubic.EndpointTest
import Cake.Cubic.CertificateStock
import Cake.NearCubic.PhysicalMedian

/-! Execute the two drain menus on the supplied priced physical charts.
Awards are cut fragments and their complements become individual cleanup
items. Unretired groups remain intact for the circular-block proposals. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Credits Finset Set
open scoped BigOperators Classical

noncomputable section

variable {A G I F B : Type*} {n : ℕ}

theorem cells_flatMap [AddCommMonoid B] (w : Content B) (data : A → List (Cell n))
    (xs : List A) : w.cells (xs.flatMap data) = (xs.map fun a => w.cells (data a)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem cells_collectFinset [AddCommMonoid B] (w : Content B) (data : A → List (Cell n))
    (s : Finset A) : w.cells (s.toList.flatMap data) = ∑ a ∈ s, w.cells (data a) := by
  rw [cells_flatMap, ← List.sum_toFinset _ s.nodup_toList]
  simp

namespace TrainingRun

variable [Fintype I] {v : I → F → ℝ} {offers : G → Finset F} {h : I} {b : ℝ}
  {k : ℕ} {live : Finset G}

/-- The named awarded group/feature pairs, ignoring which buyer holds them. -/
def claims (run : TrainingRun v offers h b k live) : Finset (G × F) :=
  Finset.univ.biUnion fun i => (run.awards i).toFinset

theorem mem_claims (run : TrainingRun v offers h b k live) (c : G × F) :
    c ∈ run.claims ↔ ∃ i, c ∈ run.awards i := by
  simp [claims]

theorem claims_group_injective (run : TrainingRun v offers h b k live) :
    Set.InjOn Prod.fst (run.claims : Set (G × F)) := by
  rintro ⟨g, f⟩ p ⟨g', f'⟩ q eq
  change g = g' at eq
  subst g'
  obtain ⟨i, hi⟩ := (run.mem_claims (g, f)).mp p
  obtain ⟨j, hj⟩ := (run.mem_claims (g, f')).mp q
  by_cases same : i = j
  · subst j
    exact (List.nodup_map_iff_inj_on ((run.award_groups_nodup i).of_map)).mp
      (run.award_groups_nodup i) _ hi _ hj rfl
  · exact (run.award_groups_apart same hi hj).elim

/-- Retrieving the claimed feature uses a finite equality test on each group,
and does not need a new oracle call. -/
def claimedFeature (run : TrainingRun v offers h b k live) (g : G) : Option F :=
  (run.claims.toList.find? (fun c => decide (c.1 = g))).map Prod.snd

theorem claimedFeature_iff (run : TrainingRun v offers h b k live) (g : G) (f : F) :
    run.claimedFeature g = some f ↔ (g, f) ∈ run.claims := by
  unfold claimedFeature
  cases he : run.claims.toList.find? (fun c => decide (c.1 = g)) with
  | none =>
    have no : (g, f) ∉ run.claims := by
      intro hm
      have inList : (g, f) ∈ run.claims.toList := by simpa using hm
      exact (List.find?_eq_none.mp he _ inList) (by simp)
    simp [no]
  | some c =>
    have found : c ∈ run.claims := by simpa using List.mem_of_find?_eq_some he
    have hit : decide (c.1 = g) = true :=
      List.find?_some (p := fun p : G × F => decide (p.1 = g)) (a := c) he
    have grp : c.1 = g := of_decide_eq_true hit
    constructor
    · intro eq
      have feat : c.2 = f := by simpa using eq
      have names : c = (g, f) := Prod.ext grp feat
      exact names ▸ found
    · intro mem
      have eq := run.claims_group_injective found mem grp
      simp [eq]

theorem claimedFeature_offered (run : TrainingRun v offers h b k live) {g : G} {f : F}
    (claim : run.claimedFeature g = some f) : g ∈ live \ run.remaining ∧ f ∈ offers g := by
  obtain ⟨i, hi⟩ := (run.mem_claims (g, f)).mp ((run.claimedFeature_iff g f).mp claim)
  exact run.award_mem i hi

theorem claims_sum (run : TrainingRun v offers h b k live) [AddCommMonoid B] (f : G × F → B) :
    ∑ p ∈ run.claims, f p = ∑ i, ((run.awards i).map f).sum := by
  unfold claims
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact List.sum_toFinset _ ((run.award_groups_nodup i).of_map)
  · intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨g, f⟩ hi hj
    exact run.award_groups_apart hn (by simpa using hi) (by simpa using hj)

end TrainingRun

namespace TrainingFeatureTable

variable (T : TrainingFeatureTable A G n) (scale : Fin n → ℝ)
  (sample : Finset A) (center : Fin n) (u : ℝ) (live : Finset G)

abbrev DrainRun := TrainingRun (T.featureValue scale) (T.offers sample false) center (2 * u) 2 live

/-- Physical menu awards in their allocation order. -/
def drainAwards (run : T.DrainRun scale sample center u live) (i : Fin n) : List (Cell n) :=
  (run.awards i).flatMap fun p => T.piece p.2

/-- Each retired group contributes one cleanup item, possibly empty. -/
def drainGroupCleanup (run : T.DrainRun scale sample center u live) (g : G) : List (Cell n) :=
  T.unassignedHalf run.claimedFeature g

def drainCleanupItems (run : T.DrainRun scale sample center u live) : List (List (Cell n)) :=
  (live \ run.remaining).toList.map (T.drainGroupCleanup scale sample center u live run)

def drainRetained (run : T.DrainRun scale sample center u live) : List (Cell n) :=
  run.remaining.toList.flatMap T.stock

def drainOriginal : List (Cell n) := live.toList.flatMap T.stock

private theorem sampled_group_in_live
    (inside : ∀ a ∈ sample, T.group a ∈ live)
    {f : TrainingFeature A G} {g : G} (offered : f ∈ T.offers sample false g) : g ∈ live := by
  simp only [offers, trainingOffers, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at offered
  rcases offered with (⟨a, ⟨ha, eq⟩, _⟩ | ⟨a, ⟨ha, eq⟩, _⟩) | whole
  · exact eq ▸ inside a ha
  · exact eq ▸ inside a ha
  · simp at whole

theorem feature_value_bounds {v : Fin n → Valuation} (valid : T.Valid v)
    (nonnegative : ∀ i, 0 ≤ scale i)
    (inside : ∀ a ∈ sample, T.group a ∈ live)
    (stockBound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ 2 * u)
    (i : Fin n) (g : G) (f : TrainingFeature A G) (offered : f ∈ T.offers sample false g) :
    0 ≤ T.featureValue scale i f ∧ T.featureValue scale i f ≤ 2 * u := by
  have hgroup := T.group_of_offer sample false offered
  have content := T.piece_complement valid f (byValue (v i))
  rw [hgroup, cells_actual (T.piece_sound valid f), cells_actual (T.complement_sound valid f),
    cells_actual (valid.1 g)] at content
  have rest := total_nonneg v _ (T.complement_sound valid f) i
  have part := total_nonneg v _ (T.piece_sound valid f) i
  have sz : total i (T.piece f) ≤ total i (T.stock g) := by linarith
  exact ⟨mul_nonneg (nonnegative i) part, (mul_le_mul_of_nonneg_left sz (nonnegative i)).trans
    (stockBound i g (T.sampled_group_in_live sample live inside offered))⟩

/-- The actual two-menu plan, computed from the supplied recorded values. -/
def chooseDrainRun {v : Fin n → Valuation} (valid : T.Valid v) (hu : 0 ≤ u)
    (nonnegative : ∀ i, 0 ≤ scale i) (inside : ∀ a ∈ sample, T.group a ∈ live)
    (stockBound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ 2 * u) :
    T.DrainRun scale sample center u live :=
  TrainingRun.choose _ _ _ _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
    (T.feature_value_bounds scale sample u live valid nonnegative inside stockBound) 2 live

theorem drainAwards_sound {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) (i : Fin n) :
    Sound v (T.drainAwards scale sample center u live run i) := by
  intro c hc j
  obtain ⟨p, _, hit⟩ := List.mem_flatMap.mp hc
  exact T.piece_sound valid p.2 c hit j

theorem drainGroupCleanup_sound {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) (g : G) :
    Sound v (T.drainGroupCleanup scale sample center u live run g) := by
  cases he : run.claimedFeature g with
  | none => simpa [drainGroupCleanup, unassignedHalf, he] using valid.1 g
  | some f => simpa [drainGroupCleanup, unassignedHalf, he] using T.complement_sound valid f

theorem drainRetained_sound {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) :
    Sound v (T.drainRetained scale sample center u live run) := by
  intro c hc j
  obtain ⟨g, _, hit⟩ := List.mem_flatMap.mp hc
  exact valid.1 g c hit j

theorem drainCleanupItems_sound {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) {C : List (Cell n)}
    (mem : C ∈ T.drainCleanupItems scale sample center u live run) : Sound v C := by
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem
  exact T.drainGroupCleanup_sound scale sample center u live valid run g

/-- Every individual cleanup item is contained in one original stock
group and retains its observer cap. -/
theorem drainCleanupItems_cap {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) (nonnegative : ∀ i, 0 ≤ scale i)
    (stockBound : ∀ i g, g ∈ live → scale i * total i (T.stock g) ≤ 2 * u)
    (i : Fin n) {C : List (Cell n)} (mem : C ∈ T.drainCleanupItems scale sample center u live run) :
    scale i * total i C ≤ 2 * u := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
  have hLive : g ∈ live := (Finset.mem_sdiff.mp (by simpa using hg)).1
  cases eq : run.claimedFeature g with
  | none => simpa [drainGroupCleanup, unassignedHalf, eq] using stockBound i g hLive
  | some f =>
    have hgood := T.group_of_offer sample false (run.claimedFeature_offered eq).2
    have balance := T.piece_complement valid f (byValue (v i))
    rw [hgood, cells_actual (T.piece_sound valid f), cells_actual (T.complement_sound valid f),
      cells_actual (valid.1 g)] at balance
    have pos := total_nonneg v _ (T.piece_sound valid f) i
    have smaller : total i (T.complement f) ≤ total i (T.stock g) := by linarith
    simpa [drainGroupCleanup, unassignedHalf, eq] using
      (mul_le_mul_of_nonneg_left smaller (nonnegative i)).trans (stockBound i g hLive)

theorem drainAwards_value {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) (i j : Fin n) :
    run.values i j = scale i * total i (T.drainAwards scale sample center u live run j) := by
  rw [← cells_actual (T.drainAwards_sound scale sample center u live valid run j)]
  rw [run.award_values, drainAwards, cells_flatMap]
  simp_rw [T.featureValue_actual valid]
  generalize run.awards j = awards
  induction awards with
  | nil => simp
  | cons p ps ih => simp [ih, mul_add]

/-- Numerical margins apply to the actual physical pieces used by each
buyer. They include twice the surviving-group threshold toward the center. -/
theorem drainAwards_support {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) :
    Supports (fun i j => scale i * total i (T.drainAwards scale sample center u live run j))
      run.credits (fun i j => if j = center then
        2 * learnedThreshold (T.featureValue scale) (T.offers sample false) center run.remaining i else 0) := by
  intro i j
  have h := run.comparison (still := run.remaining) Finset.Subset.rfl i j
  simpa only [Nat.cast_ofNat, T.drainAwards_value scale sample center u live valid run] using h

/-- The value differences used to train the menus are exactly the actual
endpoint tests on the entering group, using its original chart. -/
theorem drainSamplePass_actual {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) {a : A} (ha : a ∈ sample)
    (remain : T.group a ∈ run.remaining) (i : Fin n) :
    trueEndpointFeature v (T.stock (T.group a)) scale center i false (T.mark a) ≤
      learnedThreshold (T.featureValue scale) (T.offers sample false) center run.remaining i := by
  have hp := learnedThreshold_sample_pass (T.featureValue scale) center i sample T.group
    (fun a => Sum.inr (a, true)) (fun a => Sum.inr (a, false)) (fun _ => none) run.remaining ha remain
  have wholeEq : (fun j => (byValue (v j)).cells (T.stock (T.group a))) =
      fun j => total j (T.stock (T.group a)) :=
    funext fun j => cells_actual (valid.1 (T.group a)) j
  have prefixEq : (fun j => chartPrefix (v j) (T.stock (T.group a)) (T.mark a)) =
      fun j => total j (T.left a) :=
    funext fun j => ((valid.2 a).2.2.2 j).1.symm
  have suffixEq : (fun j => total j (T.stock (T.group a)) - total j (T.left a)) =
      fun j => total j (T.right a) := by
    funext j
    linarith [((valid.2 a).2.2.2 j).2]
  unfold trueEndpointFeature
  rw [wholeEq, prefixEq]
  simp only [endpointFeature, Bool.false_eq_true, if_false, suffixEq]
  change max (endpointDifference scale center i (fun j => total j (T.left a)))
      (endpointDifference scale center i (fun j => total j (T.right a))) ≤ _
  apply (max_le_max le_rfl (le_max_left _ _)).trans
  exact hp

private theorem assigned_content_sum [AddCommMonoid B] (w : Content B)
    (run : T.DrainRun scale sample center u live) :
    (∑ i, w.cells (T.drainAwards scale sample center u live run i)) =
      ∑ g ∈ live \ run.remaining, w.cells (T.assignedHalf run.claimedFeature g) := by
  let used := run.claims.image Prod.fst
  have belongs : used ⊆ live \ run.remaining := by
    intro g hg
    obtain ⟨⟨_, f⟩, hf, rfl⟩ := Finset.mem_image.mp hg
    exact (run.claimedFeature_offered ((run.claimedFeature_iff _ _).mpr hf)).1
  have zero (g : G) (hg : g ∉ used) : w.cells (T.assignedHalf run.claimedFeature g) = 0 := by
    cases eq : run.claimedFeature g with
    | none => simp [assignedHalf, eq]
    | some f => exact (hg (Finset.mem_image.mpr
        ⟨(g, f), (run.claimedFeature_iff g f).mp eq, rfl⟩)).elim
  calc
    _ = ∑ i, ((run.awards i).map fun p => w.cells (T.piece p.2)).sum := by
      simp_rw [drainAwards, cells_flatMap]
    _ = ∑ p ∈ run.claims, w.cells (T.piece p.2) := (run.claims_sum _).symm
    _ = ∑ p ∈ run.claims, w.cells (T.assignedHalf run.claimedFeature p.1) := by
      apply Finset.sum_congr rfl
      intro p hp
      have eq := (run.claimedFeature_iff p.1 p.2).mpr hp
      simp [assignedHalf, eq]
    _ = ∑ g ∈ used, w.cells (T.assignedHalf run.claimedFeature g) :=
      (Finset.sum_image (f := fun g => w.cells (T.assignedHalf run.claimedFeature g))
        run.claims_group_injective).symm
    _ = _ := Finset.sum_subset belongs (fun g _ hg => zero g hg)

/-- Every content of the entering stock is conserved by the physical menu
awards, cleanup remnants, and the retained whole groups. In particular this
holds for the count of every physical point. -/
theorem drain_content [AddCommMonoid B] (w : Content B) {v : Fin n → Valuation} (valid : T.Valid v)
    (run : T.DrainRun scale sample center u live) :
    (∑ i, w.cells (T.drainAwards scale sample center u live run i)) +
      w.cells (T.drainCleanupItems scale sample center u live run).flatten +
      w.cells (T.drainRetained scale sample center u live run) =
      w.cells (T.drainOriginal live) := by
  have clean :
      w.cells (T.drainCleanupItems scale sample center u live run).flatten =
        ∑ g ∈ live \ run.remaining, w.cells (T.unassignedHalf run.claimedFeature g) := by
    simp only [drainCleanupItems, drainGroupCleanup, ← List.flatMap_def, cells_collectFinset]
  rw [T.assigned_content_sum scale sample center u live w run, clean,
    drainRetained, drainOriginal, cells_collectFinset, cells_collectFinset, ← Finset.sum_add_distrib]
  have conservation (g : G) : w.cells (T.assignedHalf run.claimedFeature g) +
      w.cells (T.unassignedHalf run.claimedFeature g) = w.cells (T.stock g) := by
    cases he : run.claimedFeature g with
    | none => simp [assignedHalf, unassignedHalf, he]
    | some f =>
      have inOffers := (run.claimedFeature_offered he).2
      have original := T.group_of_offer sample false inOffers
      simpa [assignedHalf, unassignedHalf, he, original] using T.piece_complement valid f w
  simp_rw [conservation]
  exact Finset.sum_sdiff run.remaining_subset

end TrainingFeatureTable

end

end Cake.Cubic
