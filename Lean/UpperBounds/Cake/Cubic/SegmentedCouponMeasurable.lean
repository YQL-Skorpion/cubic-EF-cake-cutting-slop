import Cake.Cubic.CouponMeasurable
import Cake.Cubic.DrainTrialCouponQueries
import Batteries.Tactic.OpenPrivate

/-! Borel replay of a coupon with recorded starting, intervening and ending
groups. Its decision about the ending group uses the cached group prices. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

open private borel_sumElim from Cake.Cubic.ChartMeasurable

variable {n : ℕ}

theorem measurable_option_map_with {P X Y : Type*}
    [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y] {f : P × X → Y}
    (hf : Measurable f) : Measurable (fun p : P × Option X => p.2.map fun x => f (p.1, x)) := by
  let distribute := MeasurableEquiv.prodSumDistrib P X Unit
  have branch := (measurable_option_some.comp hf).sumElim
    (measurable_const (a := (none : Option Y)) : Measurable fun _ : P × Unit => (none : Option Y))
  have encode := measurable_fst.prodMk (measurable_optionCoordinates.comp
    (measurable_snd : Measurable (Prod.snd : P × Option X → Option X)))
  convert branch.comp (distribute.measurable.comp encode) using 1
  funext p
  rcases p with ⟨_, _ | _⟩ <;> rfl

theorem borel_option_cases {P X Y : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    {someCase : P × X → Dialogue (Fin n) Y} {noneCase : P → Dialogue (Fin n) Y}
    (hs : BorelFamily someCase) (hn : BorelFamily noneCase) :
    BorelFamily (fun p : P × Option X => p.2.elim (noneCase p.1) (fun x => someCase (p.1, x))) := by
  let distribute := MeasurableEquiv.prodSumDistrib P X Unit
  have branch := borel_sumElim hs (hn.comp (measurable_fst : Measurable (Prod.fst : P × Unit → P)))
  have encode := measurable_fst.prodMk (measurable_optionCoordinates.comp
    (measurable_snd : Measurable (Prod.snd : P × Option X → Option X)))
  convert branch.comp (distribute.measurable.comp encode) using 1
  funext p
  rcases p with ⟨_, _ | _⟩ <;> rfl

theorem measurable_option_filter_with {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    {test : P × X → Bool} (ht : Measurable test) :
    Measurable (fun p : P × Option X => p.2.filter fun x => test (p.1, x)) := by
  let distribute := MeasurableEquiv.prodSumDistrib P X Unit
  have passes : MeasurableSet {p : P × X | test p = true} := measurableSet_eq_fun ht measurable_const
  have keep : Measurable (fun p : P × X => if test p = true then some p.2 else none) :=
    @Measurable.ite _ _ _ _ _ _ (fun p : P × X => test p = true) (fun _ => inferInstance) passes
      (measurable_option_some.comp measurable_snd) measurable_const
  have branch := keep.sumElim
    (measurable_const (a := (none : Option X)) : Measurable fun _ : P × Unit => (none : Option X))
  have encode := measurable_fst.prodMk (measurable_optionCoordinates.comp
    (measurable_snd : Measurable (Prod.snd : P × Option X → Option X)))
  convert branch.comp (distribute.measurable.comp encode) using 1
  funext p
  rcases p with ⟨p, _ | x⟩
  · rfl
  · rfl

private def endGroupCoordinates {X : Type*} (e : EndGroup X) : (List X × X) × (ℝ × List X) :=
  ((e.whole, e.group), (e.residual, e.trailing))

instance {X : Type*} [MeasurableSpace X] : MeasurableSpace (EndGroup X) :=
  MeasurableSpace.comap endGroupCoordinates inferInstance

theorem measurable_endGroup_whole {X : Type*} [MeasurableSpace X] : Measurable (EndGroup.whole : EndGroup X → _) :=
  measurable_fst.fst.comp (comap_measurable endGroupCoordinates)

theorem measurable_endGroup_group {X : Type*} [MeasurableSpace X] : Measurable (EndGroup.group : EndGroup X → _) :=
  measurable_fst.snd.comp (comap_measurable endGroupCoordinates)

theorem measurable_endGroup_residual {X : Type*} [MeasurableSpace X] : Measurable (EndGroup.residual : EndGroup X → _) :=
  measurable_snd.fst.comp (comap_measurable endGroupCoordinates)

theorem measurable_endGroup_trailing {X : Type*} [MeasurableSpace X] : Measurable (EndGroup.trailing : EndGroup X → _) :=
  measurable_snd.snd.comp (comap_measurable endGroupCoordinates)

theorem measurable_endGroup_mk {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    {w : P → List X} {g : P → X} {r : P → ℝ} {t : P → List X}
    (hw : Measurable w) (hg : Measurable g) (hr : Measurable r) (ht : Measurable t) :
    Measurable (fun p => EndGroup.mk (w p) (g p) (r p) (t p)) :=
  measurable_comap_iff.mpr ((hw.prodMk hg).prodMk (hr.prodMk ht))

theorem measurable_endGroup {X : Type*} [MeasurableSpace X] {price : X → ℝ} (hp : Measurable price) :
    Measurable (fun p : List X × ℝ => endGroup price p.2 p.1) := by
  classical
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, endGroup] using measurable_const
  | succ k ih =>
    let Input := (Fin (k + 1) → X) × ℝ
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have rawTail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have tail := (measurable_list_ofFn k).comp rawTail
    have cost := hp.comp head
    have recurse := ih.comp (rawTail.prodMk (measurable_snd.sub cost))
    have update : Measurable (fun p : X × EndGroup X => {p.2 with whole := p.1 :: p.2.whole}) :=
      measurable_endGroup_mk
        (measurable_list_cons.comp (measurable_fst.prodMk (measurable_endGroup_whole.comp measurable_snd)))
        (measurable_endGroup_group.comp measurable_snd) (measurable_endGroup_residual.comp measurable_snd)
        (measurable_endGroup_trailing.comp measurable_snd)
    have matchTail := (measurable_option_map_with update).comp (head.prodMk recurse)
    have matchHead := measurable_option_some.comp
      (measurable_endGroup_mk (measurable_const (a := ([] : List X))) head measurable_snd tail)
    have branch : MeasurableSet {p : Input | p.2 ≤ price (p.1 0)} := measurableSet_le measurable_snd cost
    have both := @Measurable.ite _ _ _ _ _ _ (fun p : Input => p.2 ≤ price (p.1 0))
      (fun _ => inferInstance) branch matchHead matchTail
    simpa only [List.ofFn_succ, endGroup, Function.comp_def, Pi.sub_apply] using both

private def segmentedCouponCoordinates (x : SegmentedCoupon n) :
    (PricedGroup n × PricedGroup n) × ((List (PricedGroup n) × List (PricedGroup n)) ×
      (PricedGroup n × PricedGroup n)) :=
  ((x.startPrefix, x.startSuffix), ((x.whole, x.trailing), (x.lastPrefix, x.lastSuffix)))

instance : MeasurableSpace (SegmentedCoupon n) :=
  MeasurableSpace.comap segmentedCouponCoordinates inferInstance

theorem measurable_coupon_startPrefix : Measurable (SegmentedCoupon.startPrefix : SegmentedCoupon n → _) :=
  measurable_fst.fst.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_coupon_startSuffix : Measurable (SegmentedCoupon.startSuffix : SegmentedCoupon n → _) :=
  measurable_fst.snd.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_coupon_whole : Measurable (SegmentedCoupon.whole : SegmentedCoupon n → _) :=
  measurable_snd.fst.fst.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_coupon_trailing : Measurable (SegmentedCoupon.trailing : SegmentedCoupon n → _) :=
  measurable_snd.fst.snd.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_coupon_lastPrefix : Measurable (SegmentedCoupon.lastPrefix : SegmentedCoupon n → _) :=
  measurable_snd.snd.fst.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_coupon_lastSuffix : Measurable (SegmentedCoupon.lastSuffix : SegmentedCoupon n → _) :=
  measurable_snd.snd.snd.comp (comap_measurable segmentedCouponCoordinates)

theorem measurable_segmentedCoupon_mk {P : Type*} [MeasurableSpace P]
    {a b c d : P → PricedGroup n} {w t : P → List (PricedGroup n)}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w)
    (hc : Measurable c) (hd : Measurable d) (ht : Measurable t) :
    Measurable (fun p => SegmentedCoupon.mk (a p) (b p) (w p) (c p) (d p) (t p)) :=
  measurable_comap_iff.mpr ((ha.prodMk hb).prodMk ((hw.prodMk ht).prodMk (hc.prodMk hd)))

theorem borel_segmentedCoupon (owner : Fin n) :
    BorelFamily (fun p : (PricedGroup n × List (PricedGroup n)) × (UnitPoint × ℝ) =>
      segmentedCoupon owner p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Input := (PricedGroup n × List (PricedGroup n)) × (UnitPoint × ℝ)
  let Sides := PricedGroup n × PricedGroup n
  let Ctx := Input × Sides
  let Endpoint := EndGroup (PricedGroup n)
  have priceStart : Measurable (fun p : Input => p.2.1.val * total owner p.1.1) :=
    (measurable_subtype_coe.comp measurable_snd.fst).mul
      ((measurable_chart_total owner).comp measurable_fst.fst)
  have start : BorelFamily (fun p : Input => split owner (p.2.1.val * total owner p.1.1) p.1.1) :=
    (borel_chartSplit owner).comp (measurable_fst.fst.prodMk priceStart)
  have remainder : Measurable (fun p : Ctx => p.1.2.2 - total owner p.2.2) :=
    measurable_fst.snd.snd.sub ((measurable_chart_total owner).comp measurable_snd.snd)
  have findEnd : Measurable (fun p : Ctx => endGroup (total owner) (p.1.2.2 - total owner p.2.2) p.1.1.2) :=
    (measurable_endGroup (measurable_chart_total owner)).comp (measurable_fst.fst.snd.prodMk remainder)
  have last : BorelFamily (fun p : Ctx × Endpoint => split owner p.2.residual p.2.group) :=
    (borel_chartSplit owner).comp ((measurable_endGroup_group.comp measurable_snd).prodMk
      (measurable_endGroup_residual.comp measurable_snd))
  have done : BorelFamily (fun p : (Ctx × Endpoint) × Sides => Dialogue.ret (ι := Fin n)
      (some (SegmentedCoupon.mk p.1.1.2.1 p.1.1.2.2 p.1.2.whole p.2.1 p.2.2 p.1.2.trailing))) :=
    BorelFamily.ret (measurable_option_some.comp (measurable_segmentedCoupon_mk
      measurable_fst.fst.snd.fst measurable_fst.fst.snd.snd
      (measurable_endGroup_whole.comp measurable_fst.snd) measurable_snd.fst measurable_snd.snd
      (measurable_endGroup_trailing.comp measurable_fst.snd)))
  have found := last.bind (f := fun p sides => Dialogue.ret (some
    (SegmentedCoupon.mk p.1.2.1 p.1.2.2 p.2.whole sides.1 sides.2 p.2.trailing))) done
  have missing : BorelFamily (fun _ : Ctx => Dialogue.ret (ι := Fin n) (none : Option (SegmentedCoupon n))) :=
    BorelFamily.ret measurable_const
  have finish := (borel_option_cases found missing).comp (measurable_id.prodMk findEnd)
  apply start.bind
  convert finish using 1
  funext p
  simp only [Function.comp_apply, id_eq]
  cases endGroup (total owner) (p.1.2.2 - total owner p.2.2) p.1.1.2 <;> rfl

theorem measurable_segmentedCoupon_passes (center : Fin n) :
    MeasurableSet {p : SegmentedCoupon n × ((Fin n → ℝ) × (Fin n → ℝ)) |
      p.1.passes p.2.1 center p.2.2} := by
  let Input := SegmentedCoupon n × ((Fin n → ℝ) × (Fin n → ℝ))
  have scale (j : Fin n) : Measurable (fun p : Input => p.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.fst
  have threshold (j : Fin n) : Measurable (fun p : Input => p.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have started (j : Fin n) : Measurable (fun p : Input => pricedRowValue p.2.1 j p.1.startSuffix) :=
    (scale j).mul ((measurable_chart_total j).comp (measurable_coupon_startSuffix.comp measurable_fst))
  have ended (j : Fin n) : Measurable (fun p : Input => pricedRowValue p.2.1 j p.1.lastPrefix) :=
    (scale j).mul ((measurable_chart_total j).comp (measurable_coupon_lastPrefix.comp measurable_fst))
  have eq : {p : Input | p.1.passes p.2.1 center p.2.2} = ⋂ i : Fin n,
      {p : Input | pricedRowValue p.2.1 i p.1.startSuffix - pricedRowValue p.2.1 center p.1.startSuffix ≤ p.2.2 i ∧
        pricedRowValue p.2.1 i p.1.lastPrefix - pricedRowValue p.2.1 center p.1.lastPrefix ≤ p.2.2 i} := by
    ext p
    simp [SegmentedCoupon.passes]
  rw [eq]
  exact MeasurableSet.iInter fun i => (measurableSet_le ((started i).sub (started center)) (threshold i)).inter
    (measurableSet_le ((ended i).sub (ended center)) (threshold i))

theorem measurable_segmentedCoupon_verdict (center : Fin n) :
    Measurable (fun p : SegmentedCoupon n × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      decide (p.1.passes p.2.1 center p.2.2)) := by
  apply measurable_to_bool
  simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using measurable_segmentedCoupon_passes center

theorem measurable_filterSegmentedCoupon (center : Fin n) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × Option (SegmentedCoupon n) =>
      p.2.filter (fun out => decide (out.passes p.1.1 center p.1.2))) :=
  measurable_option_filter_with ((measurable_segmentedCoupon_verdict center).comp
    (measurable_snd.prodMk measurable_fst))

end
end Cake.Cubic
