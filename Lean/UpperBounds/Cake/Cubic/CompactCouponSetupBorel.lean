import Cake.Cubic.CompactCouponSetupNumeric
import Cake.Cubic.DrainReserveBorel

/-! All data needed at the compact coupon handoff are measurable functions
of the recorded training and irregular-refinement outcomes. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory DrainReserve
open scoped Classical
noncomputable section

variable {n q m : ℕ} [NeZero n]

private def compactPreparedCoordinates (d : CompactPreparedCoupons n q) :=
  (d.before,(d.scale,(d.threshold,(d.target,(d.crossGap,d.live)))))

instance : MeasurableSpace (CompactPreparedCoupons n q) :=
  MeasurableSpace.comap compactPreparedCoordinates inferInstance

omit [NeZero n] in
theorem measurable_compactPrepared_scale : Measurable (CompactPreparedCoupons.scale : CompactPreparedCoupons n q → _) :=
  measurable_snd.fst.comp (comap_measurable compactPreparedCoordinates)

omit [NeZero n] in
theorem measurable_compactPrepared_threshold : Measurable (CompactPreparedCoupons.threshold : CompactPreparedCoupons n q → _) :=
  measurable_snd.snd.fst.comp (comap_measurable compactPreparedCoordinates)

omit [NeZero n] in
theorem measurable_compactPrepared_target : Measurable (CompactPreparedCoupons.target : CompactPreparedCoupons n q → _) :=
  measurable_snd.snd.snd.fst.comp (comap_measurable compactPreparedCoordinates)

omit [NeZero n] in
theorem measurable_compactPrepared_live : Measurable (CompactPreparedCoupons.live : CompactPreparedCoupons n q → _) :=
  measurable_snd.snd.snd.snd.snd.comp (comap_measurable compactPreparedCoordinates)

local instance setupFinset (A : Type*) : MeasurableSpace (Finset A) := ⊤
local instance setupFinsetSingleton (A : Type*) : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩

private theorem plainFinset {X A : Type*} [MeasurableSpace X] {f : X → Finset A}
    (hf : Measurable f) : @Measurable X (Finset A) _ Finset.instMeasurableSpace f := by
  intro s _
  exact hf trivial

local instance setupList (A : Type*) [Fintype A] : MeasurableSpace (List A) := ⊤
local instance setupListSingleton (A : Type*) [Fintype A] : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩

variable (H : ChartTable n (Fin q)) (S : CompactStock H)

omit [NeZero n] in
private theorem measurable_compactTrainingTable : Measurable (compactTrainingTable (m := m) H) := by
  have read (a : Fin n × Fin m) : Measurable (fun out : CompactSamples n q m => out a.1 a.2) :=
    (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  exact TrainingFeatureTable.measurable_mk
    (measurable_pi_lambda _ fun a => (read a).fst) measurable_const
    (measurable_pi_lambda _ fun a => (measurable_sample_pieces.comp (read a).snd).fst)
    (measurable_pi_lambda _ fun a => (measurable_sample_pieces.comp (read a).snd).snd)
    (measurable_pi_lambda _ fun a => measurable_sample_point.comp (read a).snd)

omit [NeZero n] in
theorem measurable_compactNumericPlan (rounds : ℕ) : Measurable (compactNumericPlan (m := m) H S rounds) := by
  let table := compactTrainingTable (m := m) H
  have tm := measurable_compactTrainingTable (m := m) H
  have menu : Measurable (fun out => (table out).compactOffers compactCenterSamples S.eligibleParents) := by
    apply measurable_pi_lambda
    intro h
    apply measurable_pi_lambda
    intro g
    by_cases hg : g ∈ S.eligibleParents
    · simp only [TrainingFeatureTable.compactOffers,hg,if_true]
      exact ((measurable_pi_apply g).comp (TrainingFeatureTable.measurable_offers (compactCenterSamples h) true)).comp tm
    · simp only [TrainingFeatureTable.compactOffers,hg,if_false]
      exact measurable_const
  have rows := TrainingFeatureTable.measurable_featureValues.comp
    (tm.prodMk (measurable_const (a := S.physicalScale)))
  let F := CompactFeature n q m
  let resolve (p : (Fin n → Fin q → Finset F) × MenuTable (Fin n) F) :=
    CompactMenuNumeric.plan p.1 (4 / (q : ℝ)) p.2 rounds (List.finRange n) S.eligibleParents
  have mf : Measurable resolve := measurable_from_prod_countable_right fun offers =>
    CompactMenuNumeric.measurable_plan offers (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents
  exact mf.comp (menu.prodMk rows)

set_option maxHeartbeats 2500000 in
omit [NeZero n] in
theorem measurable_compactNumericPrepare (pivot : Fin n) (rounds : ℕ) :
    Measurable (fun p : CompactSamples n q m × List (PricedGroup n) => compactNumericPrepare H S pivot rounds p.1 p.2) := by
  let X := CompactSamples n q m × List (PricedGroup n)
  let P (p : X) := compactNumericPlan H S rounds p.1
  let T (p : X) := compactTrainingTable H p.1
  have tp : Measurable T := (measurable_compactTrainingTable (m := m) H).comp measurable_fst
  have pm : Measurable P := (measurable_compactNumericPlan (m := m) H S rounds).comp measurable_fst
  have credit (i : Fin n) : Measurable (fun p : X => (P p).2.2.1 i) := (measurable_pi_apply i).comp pm.snd.snd.fst
  have taken (i : Fin n) : Measurable (fun p : X => DrainWholePay.selection S.physicalScale (P p).2.2.1 S.reserveGroups i) :=
    (measurable_payWholeGroups (fun scale chart => pricedRowValue scale i chart)
      (measurable_pricedRowValue i)).comp (measurable_const.prodMk (measurable_const.prodMk (credit i)))
  have awards (i : Fin n) : Measurable (fun p : X => compactNumericAwards (T p) (P p) i) := by
    let read (p : List (Fin q × CompactFeature n q m) × TrainingFeatureTable (Fin n × Fin m) (Fin q) n) :=
      p.1.flatMap (fun pair => p.2.piece pair.2)
    have old : Measurable read := measurable_from_prod_countable_right fun pieces => by
      simpa only [read,List.flatMap_def,List.map_map,Function.comp_def] using
        measurable_list_flatten.comp ((measurable_list_map_at (pieces.map Prod.snd)).comp
          (measurable_pi_lambda _ TrainingFeatureTable.measurable_piece))
    exact old.comp (((measurable_pi_apply i).comp pm.snd.fst).prodMk tp)
  have paid (i : Fin n) : Measurable (fun p : X => DrainWholePay.paid S.physicalScale (P p).2.2.1 S.reserveGroups i) :=
    measurable_list_flatten.comp (taken i).fst
  have both (i : Fin n) : Measurable (fun p : X => DrainWholePay.awards S.physicalScale (P p).2.2.1 S.reserveGroups
      (compactNumericAwards (T p) (P p)) i) := measurable_list_append.comp ((awards i).prodMk (paid i))
  have remaining (i : Fin n) : Measurable (fun p : X => DrainWholePay.unpaid S.physicalScale (P p).2.2.1 S.reserveGroups i) :=
    (credit i).sub ((measurable_pricedRowValue i).comp (measurable_const (a := S.physicalScale) |>.prodMk (paid i)))
  have released : Measurable (fun p : X => (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) S.eligibleParents (P p).1).toList.map
      ((T p).unassignedHalf (compactNumericClaim (P p)))) := by
    let L := Finset (Fin q) × (Fin n → List (Fin q × CompactFeature n q m))
    let compute (p : L × TrainingFeatureTable (Fin n × Fin m) (Fin q) n) :=
      (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) S.eligibleParents p.1.1).toList.map fun g =>
        p.2.unassignedHalf (fun g => ((List.finRange n).flatMap p.1.2 |>.find? (fun p => @decide (p.1 = g) (Classical.propDecidable _))).map Prod.snd) g
    have prep : Measurable compute := measurable_from_prod_countable_right fun tags => by
      let claim (g : Fin q) := ((List.finRange n).flatMap tags.2 |>.find? (fun p => @decide (p.1 = g) (Classical.propDecidable _))).map Prod.snd
      apply (measurable_list_map_at (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) S.eligibleParents tags.1).toList).comp
      apply measurable_pi_lambda
      intro g
      change Measurable (fun t : TrainingFeatureTable (Fin n × Fin m) (Fin q) n => t.unassignedHalf claim g)
      cases e : claim g with
      | none =>
        simpa only [TrainingFeatureTable.unassignedHalf,e,Option.elim_none,Function.comp_def] using
          (measurable_pi_apply g).comp TrainingFeatureTable.measurable_stock
      | some f =>
        simpa only [TrainingFeatureTable.unassignedHalf,e,Option.elim_some] using TrainingFeatureTable.measurable_complement f
    exact prep.comp ((pm.fst.prodMk pm.snd.fst).prodMk tp)
  have untaken : Measurable (fun p : X => (List.finRange n).flatMap
      (DrainWholePay.unused S.physicalScale (P p).2.2.1 S.reserveGroups)) :=
    measurable_list_flatten.comp ((measurable_list_map_at (List.finRange n)).comp
      (measurable_pi_lambda _ fun i => (taken i).snd))
  let items (p : X) := compactNumericCleanup H S (T p) (P p) p.2
  have itemsM : Measurable items := measurable_list_append.comp
    ((measurable_list_append.comp ((measurable_list_append.comp
      (measurable_snd.prodMk measurable_const)).prodMk released)).prodMk untaken)
  have itemScale : Measurable (fun p : X => (items p,S.physicalScale)) := itemsM.prodMk measurable_const
  have before (i : Fin n) : Measurable (fun p : X => (compactNumericPrepare H S pivot rounds p.1 p.2).before i) :=
    measurable_list_append.comp ((both i).prodMk ((measurable_cleanupDataAwards pivot i).comp itemScale))
  have targets (i : Fin n) : Measurable (fun p : X => (compactNumericPrepare H S pivot rounds p.1 p.2).target i) :=
    ((remaining i).add ((measurable_cleanupDataCredit pivot i).comp itemScale)).add measurable_const
  have gaps (i j : Fin n) : Measurable (fun p : X => (compactNumericPrepare H S pivot rounds p.1 p.2).crossGap i j) :=
    Measurable.ite (pm.snd.snd.snd.snd.snd (show MeasurableSet {s : Finset (Fin n) | i ∈ s ↔ j ∈ s} from trivial))
      measurable_const (pm.snd.snd.snd.snd.fst.div_const _)
  apply measurable_comap_iff.mpr
  exact (measurable_pi_lambda _ before).prodMk (measurable_const.prodMk
    (pm.snd.snd.snd.fst.prodMk ((measurable_pi_lambda _ targets).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ (gaps i)).prodMk (plainFinset pm.fst)))))

end
end Cake.Cubic
