import Cake.Cubic.CompactCouponSetupBorel
import Batteries.Tactic.OpenPrivate


/-! The compact coupon setup depends measurably on the recorded bank and
market fields, so the histogram may be part of the preceding transcript. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory DrainReserve
open scoped Classical
noncomputable section

variable {n q m : ℕ}

def rawCompactTrainingTable (stock : Stock q n) (observed : CompactSamples n q m) :
    TrainingFeatureTable (Fin n × Fin m) (Fin q) n where
  group a := (observed a.1 a.2).1
  stock := stock
  left a := (observed a.1 a.2).2.pieces.1
  right a := (observed a.1 a.2).2.pieces.2
  mark a := (observed a.1 a.2).2.point

def rawCompactPlan (stock : Stock q n) (scale : Fin n → ℝ) (live : Finset (Fin q))
    (rounds : ℕ) (observed : CompactSamples n q m) : CompactNumericPlan n q m :=
  let T := rawCompactTrainingTable stock observed
  CompactMenuNumeric.plan (T.compactOffers compactCenterSamples live) (4 / (q : ℝ))
    (T.featureValue scale) rounds (List.finRange n) live

def rawCompactRetired (T : TrainingFeatureTable (Fin n × Fin m) (Fin q) n)
    (live : Finset (Fin q)) (data : CompactNumericPlan n q m) : List (PricedGroup n) :=
  (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) live data.1).toList.map
    (T.unassignedHalf (compactNumericClaim data))

def rawCompactPrepare (stock : Stock q n) (scale : Fin n → ℝ) (live : Finset (Fin q))
    (reserve : Fin n → List (PricedGroup n)) (shared irregular : List (PricedGroup n))
    (pivot : Fin n) (rounds : ℕ) (observed : CompactSamples n q m) : CompactPreparedCoupons n q :=
  let T := rawCompactTrainingTable stock observed
  let P := rawCompactPlan stock scale live rounds observed
  let credit := P.2.2.1
  let items := irregular ++ shared ++ rawCompactRetired T live P ++ (List.finRange n).flatMap
    (DrainWholePay.unused scale credit reserve)
  let before := DrainWholePay.awards scale credit reserve (compactNumericAwards T P)
  ⟨fun i => before i ++ cleanupDataAwards pivot i (items,scale), scale, P.2.2.2.1,
    fun i => DrainWholePay.unpaid scale credit reserve i + cleanupDataCredit pivot i (items,scale) + 2*(4/(q : ℝ)),
    fun i j => if (i ∈ P.2.2.2.2.2 ↔ j ∈ P.2.2.2.2.2) then 0 else P.2.2.2.2.1/(2*(Fintype.card (Fin n) : ℝ)),
    P.1⟩

theorem rawCompactPrepare_fixed (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (pivot : Fin n) (rounds : ℕ) (observed : CompactSamples n q m) :
    rawCompactPrepare H.cells S.physicalScale S.eligibleParents S.reserveGroups
      (S.shared.toList.map fun p => H.cells p.val) irregular pivot rounds observed =
        compactNumericPrepare H S pivot rounds observed irregular := rfl

section Borel

open private compactPreparedCoordinates from Cake.Cubic.CompactCouponSetupBorel

local instance rawFinset (A : Type*) : MeasurableSpace (Finset A) := ⊤
local instance rawFinsetSingleton (A : Type*) : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩
local instance rawList (A : Type*) [Fintype A] : MeasurableSpace (List A) := ⊤
local instance rawListSingleton (A : Type*) [Fintype A] : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩

variable {X : Type*} [MeasurableSpace X]
  {stock : X → Stock q n} {scale : X → Fin n → ℝ} {live : X → Finset (Fin q)}
  {reserve : X → Fin n → List (PricedGroup n)} {shared irregular : X → List (PricedGroup n)}
  {observed : X → CompactSamples n q m}

theorem measurable_rawCompactTrainingTable (stockM : Measurable stock) (observedM : Measurable observed) :
    Measurable (fun x => rawCompactTrainingTable (stock x) (observed x)) := by
  have read (a : Fin n × Fin m) : Measurable (fun x => observed x a.1 a.2) :=
    (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp observedM)
  exact TrainingFeatureTable.measurable_mk
    (measurable_pi_lambda _ fun a => (read a).fst) stockM
    (measurable_pi_lambda _ fun a => (measurable_sample_pieces.comp (read a).snd).fst)
    (measurable_pi_lambda _ fun a => (measurable_sample_pieces.comp (read a).snd).snd)
    (measurable_pi_lambda _ fun a => measurable_sample_point.comp (read a).snd)

set_option maxHeartbeats 2000000 in
theorem measurable_rawCompactPlan (stockM : Measurable stock) (scaleM : Measurable scale)
    (liveM : Measurable live) (observedM : Measurable observed) (rounds : ℕ) :
    Measurable (fun x => rawCompactPlan (stock x) (scale x) (live x) rounds (observed x)) := by
  let T (x : X) := rawCompactTrainingTable (stock x) (observed x)
  have tm : Measurable T := measurable_rawCompactTrainingTable stockM observedM
  let B := TrainingFeatureTable (Fin n × Fin m) (Fin q) n
  have menu : Measurable (fun p : Finset (Fin q) × B => p.2.compactOffers compactCenterSamples p.1) := by
    apply measurable_from_prod_countable_right
    intro eligible
    apply measurable_pi_lambda
    intro h
    apply measurable_pi_lambda
    intro g
    by_cases hg : g ∈ eligible
    · simp only [TrainingFeatureTable.compactOffers,hg,if_true]
      exact (measurable_pi_apply g).comp (TrainingFeatureTable.measurable_offers (compactCenterSamples h) true)
    · simp only [TrainingFeatureTable.compactOffers,hg,if_false]
      exact measurable_const
  have rows := TrainingFeatureTable.measurable_featureValues.comp (tm.prodMk scaleM)
  let F := CompactFeature n q m
  let resolve (p : ((Fin n → Fin q → Finset F) × Finset (Fin q)) × MenuTable (Fin n) F) :=
    CompactMenuNumeric.plan p.1.1 (4 / (q : ℝ)) p.2 rounds (List.finRange n) p.1.2
  have m : Measurable resolve := measurable_from_prod_countable_right fun tags =>
    CompactMenuNumeric.measurable_plan tags.1 (4 / (q : ℝ)) rounds (List.finRange n) tags.2
  exact m.comp (((menu.comp (liveM.prodMk tm)).prodMk liveM).prodMk rows)

set_option maxHeartbeats 2300000 in
theorem measurable_rawCompactPrepare (stockM : Measurable stock) (scaleM : Measurable scale)
    (liveM : Measurable live) (reserveM : Measurable reserve) (sharedM : Measurable shared)
    (irregularM : Measurable irregular) (observedM : Measurable observed) (pivot : Fin n) (rounds : ℕ) :
    Measurable (fun x : X => rawCompactPrepare (stock x) (scale x) (live x) (reserve x)
      (shared x) (irregular x) pivot rounds (observed x)) := by
  let P (x : X) := rawCompactPlan (stock x) (scale x) (live x) rounds (observed x)
  let T (x : X) := rawCompactTrainingTable (stock x) (observed x)
  have tp : Measurable T := measurable_rawCompactTrainingTable stockM observedM
  have pm : Measurable P := measurable_rawCompactPlan stockM scaleM liveM observedM rounds
  have credit (i : Fin n) : Measurable (fun x : X => (P x).2.2.1 i) := (measurable_pi_apply i).comp pm.snd.snd.fst
  have taken (i : Fin n) : Measurable (fun x : X => DrainWholePay.selection (scale x) (P x).2.2.1 (reserve x) i) :=
    (measurable_payWholeGroups (fun s c => pricedRowValue s i c) (measurable_pricedRowValue i)).comp
      (((measurable_pi_apply i).comp reserveM).prodMk (scaleM.prodMk (credit i)))
  have awards (i : Fin n) : Measurable (fun x : X => compactNumericAwards (T x) (P x) i) := by
    let read (p : List (Fin q × CompactFeature n q m) × TrainingFeatureTable (Fin n × Fin m) (Fin q) n) :=
      p.1.flatMap (fun pair => p.2.piece pair.2)
    have old : Measurable read := measurable_from_prod_countable_right fun pieces => by
      simpa only [read,List.flatMap_def,List.map_map,Function.comp_def] using
        measurable_list_flatten.comp ((measurable_list_map_at (pieces.map Prod.snd)).comp
          (measurable_pi_lambda _ TrainingFeatureTable.measurable_piece))
    exact old.comp (((measurable_pi_apply i).comp pm.snd.fst).prodMk tp)
  have paid (i : Fin n) : Measurable (fun x : X => DrainWholePay.paid (scale x) (P x).2.2.1 (reserve x) i) :=
    measurable_list_flatten.comp (taken i).fst
  have both (i : Fin n) : Measurable (fun x : X => DrainWholePay.awards (scale x) (P x).2.2.1 (reserve x)
      (compactNumericAwards (T x) (P x)) i) := measurable_list_append.comp ((awards i).prodMk (paid i))
  have unpaid (i : Fin n) : Measurable (fun x : X => DrainWholePay.unpaid (scale x) (P x).2.2.1 (reserve x) i) :=
    (credit i).sub ((measurable_pricedRowValue i).comp (scaleM.prodMk (paid i)))
  have released : Measurable (fun x : X => rawCompactRetired (T x) (live x) (P x)) := by
    let L := Finset (Fin q) × (Finset (Fin q) × (Fin n → List (Fin q × CompactFeature n q m)))
    let compute (p : L × TrainingFeatureTable (Fin n × Fin m) (Fin q) n) :=
      (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) p.1.1 p.1.2.1).toList.map fun g =>
        p.2.unassignedHalf (fun g => ((List.finRange n).flatMap p.1.2.2 |>.find? (fun p => @decide (p.1 = g) (Classical.propDecidable _))).map Prod.snd) g
    have prep : Measurable compute := measurable_from_prod_countable_right fun tags => by
      let claim (g : Fin q) := ((List.finRange n).flatMap tags.2.2 |>.find? (fun p => @decide (p.1 = g) (Classical.propDecidable _))).map Prod.snd
      apply (measurable_list_map_at (@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) tags.1 tags.2.1).toList).comp
      apply measurable_pi_lambda
      intro g
      change Measurable (fun t : TrainingFeatureTable (Fin n × Fin m) (Fin q) n => t.unassignedHalf claim g)
      cases e : claim g with
      | none => simpa only [TrainingFeatureTable.unassignedHalf,e,Option.elim_none,Function.comp_def] using
          (measurable_pi_apply g).comp TrainingFeatureTable.measurable_stock
      | some f => simpa only [TrainingFeatureTable.unassignedHalf,e,Option.elim_some] using TrainingFeatureTable.measurable_complement f
    exact prep.comp ((liveM.prodMk (pm.fst.prodMk pm.snd.fst)).prodMk tp)
  have untaken : Measurable (fun x : X => (List.finRange n).flatMap
      (DrainWholePay.unused (scale x) (P x).2.2.1 (reserve x))) :=
    measurable_list_flatten.comp ((measurable_list_map_at (List.finRange n)).comp
      (measurable_pi_lambda _ fun i => (taken i).snd))
  let items (x : X) := irregular x ++ shared x ++ rawCompactRetired (T x) (live x) (P x) ++
    (List.finRange n).flatMap (DrainWholePay.unused (scale x) (P x).2.2.1 (reserve x))
  have itemsM : Measurable items := measurable_list_append.comp
    ((measurable_list_append.comp ((measurable_list_append.comp (irregularM.prodMk sharedM)).prodMk released)).prodMk untaken)
  have mats : Measurable (fun x : X => (items x,scale x)) := itemsM.prodMk scaleM
  have before (i : Fin n) : Measurable (fun x : X => (rawCompactPrepare (stock x) (scale x) (live x) (reserve x)
      (shared x) (irregular x) pivot rounds (observed x)).before i) :=
    measurable_list_append.comp ((both i).prodMk ((measurable_cleanupDataAwards pivot i).comp mats))
  have targets (i : Fin n) : Measurable (fun x : X => (rawCompactPrepare (stock x) (scale x) (live x) (reserve x)
      (shared x) (irregular x) pivot rounds (observed x)).target i) :=
    ((unpaid i).add ((measurable_cleanupDataCredit pivot i).comp mats)).add measurable_const
  have gaps (i j : Fin n) : Measurable (fun x : X => (rawCompactPrepare (stock x) (scale x) (live x) (reserve x)
      (shared x) (irregular x) pivot rounds (observed x)).crossGap i j) :=
    Measurable.ite (pm.snd.snd.snd.snd.snd (show MeasurableSet {s : Finset (Fin n) | i ∈ s ↔ j ∈ s} from trivial))
      measurable_const (pm.snd.snd.snd.snd.fst.div_const _)
  have livePlain : @Measurable X (Finset (Fin q)) _ Finset.instMeasurableSpace (fun x => (P x).1) := by
    intro s _
    exact pm.fst trivial
  apply measurable_comap_iff.mpr
  exact (measurable_pi_lambda _ before).prodMk (scaleM.prodMk
    (pm.snd.snd.snd.fst.prodMk ((measurable_pi_lambda _ targets).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ (gaps i)).prodMk livePlain))))

end Borel
end
end Cake.Cubic
