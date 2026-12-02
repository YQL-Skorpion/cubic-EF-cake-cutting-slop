import Cake.Cubic.GroupedTraining

/-! Measurable physical feature tables obtained directly from grouped
training observations. Fixed features are read from recorded charts. -/

namespace Cake.Cubic.TrainingFeatureTable

open NearCubic NearCubic.Physical MeasureTheory
open scoped Classical
noncomputable section

variable {A G : Type*} {n : ℕ}

private def tableCoordinates (t : TrainingFeatureTable A G n) :
    (A → G) × ((G → List (Cell n)) × ((A → List (Cell n)) × ((A → List (Cell n)) × (A → ℝ)))) :=
  (t.group, t.stock, t.left, t.right, t.mark)

instance [MeasurableSpace G] : MeasurableSpace (TrainingFeatureTable A G n) :=
  MeasurableSpace.comap tableCoordinates inferInstance

variable [MeasurableSpace G]

theorem measurable_group : Measurable (TrainingFeatureTable.group : TrainingFeatureTable A G n → _) :=
  measurable_fst.comp (comap_measurable tableCoordinates)

theorem measurable_stock : Measurable (TrainingFeatureTable.stock : TrainingFeatureTable A G n → _) :=
  measurable_snd.fst.comp (comap_measurable tableCoordinates)

theorem measurable_left : Measurable (TrainingFeatureTable.left : TrainingFeatureTable A G n → _) :=
  measurable_snd.snd.fst.comp (comap_measurable tableCoordinates)

theorem measurable_right : Measurable (TrainingFeatureTable.right : TrainingFeatureTable A G n → _) :=
  measurable_snd.snd.snd.fst.comp (comap_measurable tableCoordinates)

theorem measurable_mark : Measurable (TrainingFeatureTable.mark : TrainingFeatureTable A G n → _) :=
  measurable_snd.snd.snd.snd.comp (comap_measurable tableCoordinates)

theorem measurable_mk {P : Type*} [MeasurableSpace P]
    {group : P → A → G} {stock : P → G → List (Cell n)} {left right : P → A → List (Cell n)}
    {mark : P → A → ℝ} (hg : Measurable group) (hs : Measurable stock)
    (hl : Measurable left) (hr : Measurable right) (hm : Measurable mark) :
    Measurable (fun p => TrainingFeatureTable.mk (group p) (stock p) (left p) (right p) (mark p)) :=
  measurable_comap_iff.mpr (hg.prodMk (hs.prodMk (hl.prodMk (hr.prodMk hm))))

theorem measurable_piece (f : TrainingFeature A G) :
    Measurable (fun t : TrainingFeatureTable A G n => t.piece f) := by
  rcases f with g | ⟨a, side⟩
  · exact (measurable_pi_apply g).comp measurable_stock
  · cases side
    · exact (measurable_pi_apply a).comp measurable_right
    · exact (measurable_pi_apply a).comp measurable_left

theorem measurable_complement (f : TrainingFeature A G) :
    Measurable (fun t : TrainingFeatureTable A G n => t.complement f) := by
  rcases f with g | ⟨a, side⟩
  · exact measurable_const
  · cases side
    · exact (measurable_pi_apply a).comp measurable_left
    · exact (measurable_pi_apply a).comp measurable_right

theorem measurable_featureValue (i : Fin n) (f : TrainingFeature A G) :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.featureValue p.2 i f) :=
  ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_chart_total i).comp ((measurable_piece f).comp measurable_fst))

theorem measurable_featureValues :
    Measurable (fun p : TrainingFeatureTable A G n × (Fin n → ℝ) => p.1.featureValue p.2) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun f => measurable_featureValue i f

local instance featureSingleton [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSingletonClass G] :
    MeasurableSingletonClass (TrainingFeature A G) := by
  constructor
  intro f
  rcases f with g | a
  · simpa only [Set.image_singleton] using (measurableSet_singleton g).inl_image
  · simpa only [Set.image_singleton] using (measurableSet_singleton a).inr_image

theorem measurable_piece_select [Countable A] [Countable G] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSingletonClass G] :
    Measurable (fun p : TrainingFeatureTable A G n × TrainingFeature A G => p.1.piece p.2) :=
  measurable_from_prod_countable_left measurable_piece

theorem measurable_complement_select [Countable A] [Countable G] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSingletonClass G] :
    Measurable (fun p : TrainingFeatureTable A G n × TrainingFeature A G => p.1.complement p.2) :=
  measurable_from_prod_countable_left measurable_complement

local instance featureFinsetSpace : MeasurableSpace (Finset (TrainingFeature A G)) := ⊤

theorem measurable_offers [Fintype A] [Fintype G] [MeasurableSingletonClass G]
    (sample : Finset A) (includeWhole : Bool) :
    Measurable (fun t : TrainingFeatureTable A G n => t.offers sample includeWhole) := by
  let offersFromGroup (group : A → G) : G → Finset (TrainingFeature A G) :=
    trainingOffers sample group (fun a => .inr (a, true)) (fun a => .inr (a, false))
      (fun g => if includeWhole then some (.inl g) else none)
  exact (measurable_of_finite offersFromGroup).comp measurable_group

end
end Cake.Cubic.TrainingFeatureTable

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory

theorem measurable_groupedFeatureTable {g n m : ℕ} :
    Measurable (fun p : Stock g n × (Fin m → GroupedSample g n) => groupedFeatureTable p.1 p.2) := by
  have observed (j : Fin m) : Measurable (fun p : Stock g n × (Fin m → GroupedSample g n) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact TrainingFeatureTable.measurable_mk
    (measurable_pi_lambda _ fun j => (observed j).fst) measurable_fst
    (measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (observed j).snd).fst)
    (measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (observed j).snd).snd)
    (measurable_pi_lambda _ fun j => measurable_sample_point.comp (observed j).snd)

end Cake.Cubic
