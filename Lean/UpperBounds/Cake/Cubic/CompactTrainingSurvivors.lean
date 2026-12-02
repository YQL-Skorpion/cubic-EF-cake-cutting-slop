import Cake.Cubic.CompactTrainingRate
import Cake.Cubic.DrainTrialSnapshotBorel
import Cake.Cubic.TrainingFeatureMeasurable

/-! The next center needs only the originally matched group IDs.
The final compact threshold test can release awards, but retirement is
identical to that of its underlying ordinary match. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Credits MeasureTheory Set Finset
open scoped Classical
noncomputable section

namespace DrainMenuSnapshot

variable {I G F : Type*} [Fintype I]

def iterateRemaining (offer : G → Finset F) (h : I) (v : MenuTable I F) : ℕ → Finset G → Finset G
  | 0, live => live
  | rounds + 1, live => iterateRemaining offer h v rounds (remaining offer h live v)

theorem iterateRemaining_eq (offer : G → Finset F) (h : I) (v : MenuTable I F) (b : ℝ) (hb : 0 ≤ b)
    (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) (rounds : ℕ) (live : Finset G) :
    (TrainingRun.choose v offer h b hb bounds rounds live).remaining = iterateRemaining offer h v rounds live := by
  induction rounds generalizing live with
  | zero => rfl
  | succ k ih =>
    simp only [TrainingRun.choose, TrainingRun.remaining, iterateRemaining]
    rw [ih, remaining_eq offer h b live v hb bounds]

theorem iterateRemaining_append (offer : G → Finset F) (h : I) (v : MenuTable I F)
    (a b : ℕ) (live : Finset G) :
    iterateRemaining offer h v (a+b) live =
      iterateRemaining offer h v b (iterateRemaining offer h v a live) := by
  induction a generalizing live with
  | zero => simp [iterateRemaining]
  | succ a ih =>
    rw [Nat.succ_add, iterateRemaining, iterateRemaining]
    exact ih _

theorem compactRemaining_eq (offer : G → Finset F) (h : I) (v : MenuTable I F) (b : ℝ) (hb : 0 ≤ b)
    (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) (rounds : ℕ) (live : Finset G) :
    (CompactTraining.choose v offer h b rounds live hb bounds).remaining =
      iterateRemaining offer h v (rounds+1) live := by
  rw [iterateRemaining_append, iterateRemaining, iterateRemaining]
  unfold CompactTraining.remaining CompactTraining.choose
  rw [remaining_eq offer h b _ v hb bounds, iterateRemaining_eq offer h v b hb bounds]

local instance compactFinsetSpace (X : Type*) : MeasurableSpace (Finset X) := ⊤
local instance compactFinsetSingleton (X : Type*) : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩

private theorem choosePiece {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [MeasurableSpace Y] {tag : X → J} (tm : Measurable tag)
    {piece : J → X → Y} (p : ∀ j, Measurable (piece j)) : Measurable (fun x => piece (tag x) x) := by
  intro A hm
  have eq : (fun x => piece (tag x) x) ⁻¹' A = ⋃ j, tag ⁻¹' {j} ∩ piece j ⁻¹' A := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun j => (tm (measurableSet_singleton j)).inter (p j hm)

theorem measurable_iterateRemaining {X : Type*} [MeasurableSpace X] [Fintype G] [Fintype F]
    {offer : X → G → Finset F} (om : Measurable offer) {v : X → MenuTable I F} (vm : Measurable v)
    (h : I) (rounds : ℕ) {live : X → Finset G} (lm : Measurable live) :
    Measurable (fun x => iterateRemaining (offer x) h (v x) rounds (live x)) := by
  induction rounds generalizing live with
  | zero => exact lm
  | succ rounds ih =>
    apply ih
    exact choosePiece ((om.prodMk lm)) (piece := fun tags x => remaining tags.1 h tags.2 (v x))
      (fun tags => (measurable_remaining tags.1 h tags.2).comp vm)

end DrainMenuSnapshot

variable {n q m : ℕ}

def compactNextEligible (stock : Stock q n) (scale : Fin n → ℝ) (h : Fin n)
    (rounds : ℕ) (live : Finset (Fin q)) (out : Fin m → GroupedSample q n) : Finset (Fin q) :=
  let T := groupedFeatureTable stock out
  DrainMenuSnapshot.iterateRemaining (T.compactLocalOffers Finset.univ live) h (T.featureValue scale)
    (rounds+1) live

section

local instance compactParentTags : MeasurableSpace (Finset (Fin q)) := ⊤
local instance compactOfferTags : MeasurableSpace (Finset (TrainingFeature (Fin m) (Fin q))) := ⊤

private theorem measurable_compactNextEligible_discrete (stock : Stock q n) (scale : Fin n → ℝ) (h : Fin n)
    (rounds : ℕ) (live : Finset (Fin q)) :
    Measurable (compactNextEligible (m := m) stock scale h rounds live) := by
  let T := groupedFeatureTable (m := m) stock
  have mt : Measurable T := measurable_groupedFeatureTable.comp (measurable_const.prodMk measurable_id)
  have off : Measurable (fun out => (T out).compactLocalOffers Finset.univ live) := by
    apply measurable_pi_lambda
    intro g
    by_cases hg : g ∈ live
    · simp only [TrainingFeatureTable.compactLocalOffers, hg, if_pos]
      exact (((measurable_pi_apply g).comp (TrainingFeatureTable.measurable_offers Finset.univ true)).comp mt)
    · simp only [TrainingFeatureTable.compactLocalOffers, hg, if_false]
      exact measurable_const
  have vals := TrainingFeatureTable.measurable_featureValues.comp (mt.prodMk (measurable_const (a := scale)))
  exact DrainMenuSnapshot.measurable_iterateRemaining off vals h (rounds+1) (measurable_const (a := live))

end

theorem measurable_compactNextEligible (stock : Stock q n) (scale : Fin n → ℝ) (h : Fin n)
    (rounds : ℕ) (live : Finset (Fin q)) :
    Measurable (compactNextEligible (m := m) stock scale h rounds live) := by
  intro E _
  exact measurable_compactNextEligible_discrete stock scale h rounds live (t := E) trivial

theorem compactNextEligible_eq (stock : Stock q n) (scale : Fin n → ℝ) (h : Fin n) (u : ℝ)
    (rounds : ℕ) (live : Finset (Fin q)) (out : Fin m → GroupedSample q n) {v : Fin n → Valuation}
    (valid : (groupedFeatureTable stock out).Valid v) (hu : 0 ≤ u) (nonnegative : ∀ i, 0 ≤ scale i)
    (stockBound : ∀ i g, g ∈ live → scale i * total i ((groupedFeatureTable stock out).stock g) ≤ u) :
    ((groupedFeatureTable stock out).compactChooseLocal Finset.univ live scale h u rounds valid hu nonnegative stockBound).remaining =
      compactNextEligible stock scale h rounds live out :=
  DrainMenuSnapshot.compactRemaining_eq _ h _ u hu
    ((groupedFeatureTable stock out).compactLocalFeature_bound Finset.univ live scale valid nonnegative stockBound)
    rounds live

end
end Cake.Cubic
