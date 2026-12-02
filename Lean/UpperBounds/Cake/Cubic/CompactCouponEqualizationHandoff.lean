import Cake.Cubic.CompactFreshHandoffFamily
import Cake.Cubic.CompactCouponControllers
import Cake.Cubic.ForcingMeasurable

/-! Pass the measured coupon ledger into compact equalization without
recomputing prices. The ledger remains available to the exit for awards
and the possible old-label repair. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set TranscriptMachine
open scoped Classical
noncomputable section

variable {k q : ℕ} [NeZero k]

private def couponBatchCoordinates (out : CompactCouponBatch k) := (out.coupons,out.untouched)

instance : MeasurableSpace (CompactCouponBatch k) := MeasurableSpace.comap couponBatchCoordinates inferInstance

omit [NeZero k] in
theorem measurable_couponBatch_coupons : Measurable (CompactCouponBatch.coupons : CompactCouponBatch k → _) :=
  measurable_fst.comp (comap_measurable couponBatchCoordinates)

omit [NeZero k] in
theorem measurable_couponBatch_untouched : Measurable (CompactCouponBatch.untouched : CompactCouponBatch k → _) :=
  measurable_snd.comp (comap_measurable couponBatchCoordinates)

omit [NeZero k] in
theorem measurable_couponBatch_mk {X : Type*} [MeasurableSpace X] {coupons : X → List (Fin k × CompactSelectedCoupon k)}
    {untouched : X → List (PricedGroup k)} (mc : Measurable coupons) (mu : Measurable untouched) :
    Measurable (fun x => CompactCouponBatch.mk (coupons x) (untouched x)) :=
  measurable_comap_iff.mpr (mc.prodMk mu)

theorem measurable_couponBatch_parentFragments : Measurable (CompactCouponBatch.parentFragments : CompactCouponBatch k → _) := by
  let P := Fin k × CompactSelectedCoupon k
  have segment : Measurable (fun p : P => p.2.segment) := measurable_compactSelected_segment.comp measurable_snd
  have prefixFragment : Measurable (fun p : P =>
      CompactParentFragment.mk p.2.firstParent p.2.segment.startPrefix .prefix) :=
    measurable_fragment_mk (measurable_compactSelected_first.comp measurable_snd)
      (measurable_coupon_startPrefix.comp segment) measurable_const
  have suffixFragment : Measurable (fun p : P =>
      CompactParentFragment.mk p.2.lastParent p.2.segment.lastSuffix .suffix) :=
    measurable_fragment_mk (measurable_compactSelected_last.comp measurable_snd)
      (measurable_coupon_lastSuffix.comp segment) measurable_const
  have fragments : Measurable (fun p : P =>
      [⟨p.2.firstParent,p.2.segment.startPrefix,.prefix⟩,⟨p.2.lastParent,p.2.segment.lastSuffix,.suffix⟩] :
        P → List (CompactParentFragment k)) :=
    measurable_list_cons.comp (prefixFragment.prodMk (measurable_list_cons.comp
      (suffixFragment.prodMk measurable_const)))
  have split : Measurable (fun p : CompactCouponBatch k => (p.coupons.map fun p =>
      [CompactParentFragment.mk p.2.firstParent p.2.segment.startPrefix .prefix,
       CompactParentFragment.mk p.2.lastParent p.2.segment.lastSuffix .suffix]).flatten) :=
    measurable_list_flatten.comp ((measurable_list_map fragments).comp measurable_couponBatch_coupons)
  have whole : Measurable (fun p : CompactCouponBatch k => p.untouched.map (fun C => CompactParentFragment.mk C C .whole)) :=
    (measurable_list_map (measurable_fragment_mk measurable_id measurable_id measurable_const)).comp
      measurable_couponBatch_untouched
  have both := measurable_list_append.comp (split.prodMk whole)
  convert both using 1
  funext p
  simp only [CompactCouponBatch.parentFragments,Function.comp_apply,List.flatMap_def]

theorem measurable_couponBatch_residue : Measurable (CompactCouponBatch.residue : CompactCouponBatch k → _) := by
  have pieces : Measurable (fun p : CompactCouponBatch k => (p.parentFragments.map CompactParentFragment.piece).flatten) :=
    measurable_list_flatten.comp ((measurable_list_map measurable_fragment_piece).comp
      (measurable_couponBatch_parentFragments (k := k)))
  simpa only [CompactCouponBatch.parentFragments_eq] using pieces

omit [NeZero k] in
theorem measurable_compactCouponCheckpointOutput : Measurable (compactCouponCheckpointOutput (n := k) (q := q)) := by
  let P := CompactPreparedCoupons k q × (List (Fin k × CompactSelectedCoupon k) × List (PricedGroup k))
  have build : Measurable (fun p : P => CompactCouponBatch.mk p.2.1.reverse p.2.2) :=
    measurable_couponBatch_mk (measurable_list_reverse.comp measurable_snd.fst) measurable_snd.snd
  exact (measurable_option_map_with (build.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

def compactCouponFreshInput (ref : Fin k) (γ : ℝ) (p : CompactCouponCheckpoint k q) : CompactFreshInput k :=
  p.elim (([],[]),(ref,γ,(fun _ => 0,fun _ => 0))) fun data =>
    CompactFreshInput.ofBatch ⟨data.2.1.reverse,data.2.2⟩ ref data.1.scale (data.1.threshold ref) γ

theorem measurable_compactCouponFreshInput (ref : Fin k) (γ : ℝ) :
    Measurable (compactCouponFreshInput (q := q) ref γ) := by
  let P := CompactPreparedCoupons k q × (List (Fin k × CompactSelectedCoupon k) × List (PricedGroup k))
  let out (p : P) := CompactCouponBatch.mk p.2.1.reverse p.2.2
  have batch : Measurable out := measurable_couponBatch_mk (measurable_list_reverse.comp measurable_snd.fst) measurable_snd.snd
  have scale : Measurable (fun p : P => p.1.scale) := measurable_compactPrepared_scale.comp measurable_fst
  have test : Measurable (fun p : P => p.1.threshold ref) :=
    (measurable_pi_apply ref).comp (measurable_compactPrepared_threshold.comp measurable_fst)
  have input : Measurable (fun p : P => CompactFreshInput.ofBatch (out p) ref p.1.scale (p.1.threshold ref) γ) :=
    (((measurable_couponBatch_parentFragments.comp batch).prodMk (measurable_couponBatch_residue.comp batch)).prodMk
      (measurable_const.prodMk (measurable_const.prodMk (scale.prodMk test))))
  exact (measurable_option_elim_with (input.comp measurable_snd) measurable_const).comp
    ((measurable_const (a := ())).prodMk measurable_id)

def compactCouponEqualizationFamily (ref : Fin k) (γ : ℝ) (cap : ℕ)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    Family (Fin k) (CompactCouponCheckpoint k q) (CompactFreshState k cap) :=
  let family := (compactEqualizationFamily cap render fallback).precomposeParams
    (compactCouponFreshInput (q := q) ref γ) (measurable_compactCouponFreshInput ref γ)
  { family with
    action := fun p => if p.1.isSome then family.action p else Instruction.finish
    actionMeasurable := family.actionMeasurable.ite
      ((measurable_option_isSome.comp measurable_fst) (measurableSet_singleton true)) measurable_const }

def compactCouponEqualizationEnter (_ref : Fin k) (_γ : ℝ) (cap : ℕ)
    (p : CompactCouponCheckpoint k q) : CompactCouponCheckpoint k q × CompactFreshState k cap :=
  (p,.inl SeedMachine.start)

omit [NeZero k] in
theorem measurable_compactCouponEqualizationEnter (ref : Fin k) (γ : ℝ) (cap : ℕ) :
    Measurable (compactCouponEqualizationEnter (q := q) ref γ cap) :=
  measurable_id.prodMk measurable_const

def compactCouponEqualizationResult (ref : Fin k) (γ : ℝ) (cap : ℕ)
    (p : CompactCouponCheckpoint k q × CompactFreshState k cap) : CompactFreshOutput k :=
  if p.1.isSome then compactEqualizationResult cap (compactCouponFreshInput ref γ p.1,p.2) else none

theorem measurable_compactCouponEqualizationResult (ref : Fin k) (γ : ℝ) (cap : ℕ) :
    Measurable (compactCouponEqualizationResult (q := q) ref γ cap) :=
  ((measurable_compactEqualizationResult cap).comp (((measurable_compactCouponFreshInput ref γ).comp
    measurable_fst).prodMk measurable_snd)).ite ((measurable_option_isSome.comp measurable_fst)
    (measurableSet_singleton true)) measurable_const

end
end Cake.Cubic
