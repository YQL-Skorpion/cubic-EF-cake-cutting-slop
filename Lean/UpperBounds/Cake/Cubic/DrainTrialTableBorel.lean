import Cake.Cubic.DrainTrialPure
import Cake.Cubic.DrainTrialSnapshotBorel
import Cake.Cubic.TrainingFeatureMeasurable

/-! Measurability of the total training selectors on the actual table
of chart fragments and all observed row values. -/

namespace Cake.Cubic.TrainingFeatureTable

open MeasureTheory NearCubic NearCubic.Physical Set
open scoped Classical

noncomputable section

variable {n : ℕ} {A G : Type*} [Fintype A] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

local instance trainingFeaturesSpace : MeasurableSpace (Finset (TrainingFeature A G)) := ⊤
local instance trainingSurvivorsSpace : MeasurableSpace (Finset G) := ⊤
local instance trainingSurvivorsSingleton : MeasurableSingletonClass (Finset G) := ⟨fun _ => trivial⟩
local instance trainingAwardListSpace : MeasurableSpace (List (G × TrainingFeature A G)) := ⊤
local instance trainingAwardsSingleton : MeasurableSingletonClass (List (G × TrainingFeature A G)) := ⟨fun _ => trivial⟩

variable (sample : Finset A) (live : Finset G) (h : Fin n)

theorem measurable_pureRemaining :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.pureRemaining sample p.2 h live) :=
  DrainMenuSnapshot.measurable_dynamicSurvivors ((measurable_offers sample false).comp measurable_fst)
    measurable_featureValues h live

theorem measurable_pureThreshold (i : Fin n) :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.pureThreshold sample p.2 h live i) :=
  DrainMenuSnapshot.measurable_dynamicThreshold ((measurable_offers sample false).comp measurable_fst)
    measurable_featureValues h live i

theorem measurable_pureCredits (i : Fin n) :
    Measurable (fun p : TrainingFeatureTable A G n × ((Fin n → ℝ) × ℝ) =>
      p.1.pureCredits sample p.2.1 h p.2.2 live i) :=
  DrainMenuSnapshot.measurable_dynamicCredits
    ((measurable_offers sample false).comp measurable_fst)
    (measurable_featureValues.comp (measurable_fst.prodMk measurable_snd.fst))
    h live (measurable_const.mul measurable_snd.snd) i

theorem measurable_pureAwards (i : Fin n) :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.pureAwards sample p.2 h live i) :=
  DrainMenuSnapshot.measurable_dynamicAwards ((measurable_offers sample false).comp measurable_fst)
    measurable_featureValues h live i

theorem measurable_pureMenuChart (i : Fin n) :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.pureMenuChart sample p.2 h live i) := by
  have chart (tags : List (G × TrainingFeature A G)) :
      Measurable (fun t : TrainingFeatureTable A G n => tags.flatMap fun p => t.piece p.2) := by
    induction tags with
    | nil => exact measurable_const
    | cons tag tags ih => exact measurable_list_append.comp ((measurable_piece tag.2).prodMk ih)
  have read : Measurable (fun p : TrainingFeatureTable A G n × List (G × TrainingFeature A G) =>
      p.2.flatMap fun q => p.1.piece q.2) := measurable_from_prod_countable_left chart
  exact read.comp (measurable_fst.prodMk (measurable_pureAwards sample live h i))

theorem measurable_pureMenuCleanup :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.pureMenuCleanup sample p.2 h live) := by
  let X := TrainingFeatureTable A G n
  let Tag := Finset G × (Fin n → List (G × TrainingFeature A G))
  let choose (tag : Tag) (g : G) : Option (TrainingFeature A G) :=
    ((collectedClaims tag.2).toList.find? (fun c => decide (c.1 = g))).map Prod.snd
  let cleanup (tag : Tag) (t : X) : List (PricedGroup n) :=
    (live \ tag.1).toList.map (t.unassignedHalf (choose tag))
  have one (tag : Tag) (g : G) : Measurable (fun t : X => t.unassignedHalf (choose tag) g) := by
    cases he : choose tag g with
    | none => simpa only [unassignedHalf, he, Option.elim, Function.comp_def] using
        (measurable_pi_apply g).comp measurable_stock
    | some f => simpa only [unassignedHalf, he, Option.elim] using measurable_complement f
  have fixed (tag : Tag) : Measurable (cleanup tag) := by
    unfold cleanup
    let labels := (live \ tag.1).toList
    change Measurable (fun t : X => labels.map (t.unassignedHalf (choose tag)))
    induction labels with
    | nil => exact measurable_const
    | cons g gs ih => exact measurable_list_cons.comp ((one tag g).prodMk ih)
  have read : Measurable (fun p : X × Tag => cleanup p.2 p.1) :=
    measurable_from_prod_countable_left fixed
  have tags : Measurable (fun p : X × (Fin n → ℝ) =>
      (p.1.pureRemaining sample p.2 h live, p.1.pureAwards sample p.2 h live) : X × (Fin n → ℝ) → Tag) :=
    (measurable_pureRemaining sample live h).prodMk
      (measurable_pi_lambda _ (measurable_pureAwards sample live h))
  have assembled := read.comp ((measurable_fst : Measurable (Prod.fst : X × (Fin n → ℝ) → X)).prodMk tags)
  convert assembled using 1
  funext p
  unfold pureMenuCleanup pureClaim pureClaims cleanup choose
  rfl

end

end Cake.Cubic.TrainingFeatureTable
