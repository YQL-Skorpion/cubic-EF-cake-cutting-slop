import Cake.Cubic.ChartArcMeasurable
import Cake.Cubic.CouponQueries
import Cake.Cubic.EndpointTest

/-! Borel replay of physical coupons and the all-row endpoint test. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n : ℕ}

def optionCoordinates {A : Type*} : Option A → A ⊕ Unit
  | some x => .inl x
  | none => .inr ()

instance recordedOptionMeasurableSpace {A : Type*} [MeasurableSpace A] : MeasurableSpace (Option A) :=
  MeasurableSpace.comap optionCoordinates inferInstance

theorem measurable_option_some {A : Type*} [MeasurableSpace A] : Measurable (some : A → Option A) :=
  measurable_comap_iff.mpr measurable_inl

theorem measurable_optionCoordinates {A : Type*} [MeasurableSpace A] :
    Measurable (optionCoordinates : Option A → A ⊕ Unit) :=
  comap_measurable optionCoordinates

private abbrev Cells (n : ℕ) := List (Cell n)

private def forwardCouponCoordinates (x : ForwardCoupon n) : (Cells n × Cells n) × (Cells n × Cells n) :=
  ((x.before, x.tail), (x.coupon, x.after))

instance : MeasurableSpace (ForwardCoupon n) := MeasurableSpace.comap forwardCouponCoordinates inferInstance

theorem measurable_forwardCoupon_mk {P : Type*} [MeasurableSpace P]
    {a b c d : P → Cells n} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable (fun p => ForwardCoupon.mk (a p) (b p) (c p) (d p)) :=
  measurable_comap_iff.mpr ((ha.prodMk hb).prodMk (hc.prodMk hd))

theorem measurable_forwardCoupon_before : Measurable (ForwardCoupon.before : ForwardCoupon n → Cells n) :=
  measurable_fst.fst.comp (comap_measurable forwardCouponCoordinates)

theorem measurable_forwardCoupon_tail : Measurable (ForwardCoupon.tail : ForwardCoupon n → Cells n) :=
  measurable_fst.snd.comp (comap_measurable forwardCouponCoordinates)

theorem measurable_forwardCoupon_coupon : Measurable (ForwardCoupon.coupon : ForwardCoupon n → Cells n) :=
  measurable_snd.fst.comp (comap_measurable forwardCouponCoordinates)

theorem measurable_forwardCoupon_after : Measurable (ForwardCoupon.after : ForwardCoupon n → Cells n) :=
  measurable_snd.snd.comp (comap_measurable forwardCouponCoordinates)

theorem borel_forwardCoupon (owner : Fin n) :
    BorelFamily (fun p : (Cells n × Cells n) × (UnitPoint × ℝ) =>
      forwardCoupon owner p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Input := (Cells n × Cells n) × (UnitPoint × ℝ)
  let sides := Cells n × Cells n
  have chart : Measurable (fun p : Input => p.1.1 ++ p.1.2) :=
    measurable_list_append.comp measurable_fst
  have start : Measurable (fun p : Input => p.2.1.val * total owner p.1.1) :=
    (measurable_subtype_coe.comp measurable_snd.fst).mul
      ((measurable_chart_total owner).comp measurable_fst.fst)
  have first : BorelFamily (fun p : Input => split owner (p.2.1.val * total owner p.1.1) (p.1.1 ++ p.1.2)) :=
    (borel_chartSplit owner).comp (chart.prodMk start)
  have second : BorelFamily (fun p : Input × sides => split owner p.1.2.2 p.2.2) :=
    (borel_chartSplit owner).comp (measurable_snd.snd.prodMk measurable_fst.snd.snd)
  have done : BorelFamily (fun p : (Input × sides) × sides =>
      Dialogue.ret (ι := Fin n) (ForwardCoupon.mk p.1.2.1 p.1.2.2 p.2.1 p.2.2)) :=
    BorelFamily.ret (measurable_forwardCoupon_mk measurable_fst.snd.fst measurable_fst.snd.snd
      measurable_snd.fst measurable_snd.snd)
  exact first.bind (second.bind done)

theorem measurable_endpointFeature (center i : Fin n) (includeWhole : Bool) :
    Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      endpointFeature p.1 center i includeWhole p.2.1 p.2.2) := by
  let Input := (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))
  have scale (j : Fin n) : Measurable (fun p : Input => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have whole (j : Fin n) : Measurable (fun p : Input => p.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.fst
  have readings (j : Fin n) : Measurable (fun p : Input => p.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have left := ((scale i).mul (readings i)).sub ((scale center).mul (readings center))
  have right := ((scale i).mul ((whole i).sub (readings i))).sub
    ((scale center).mul ((whole center).sub (readings center)))
  have all := ((scale i).mul (whole i)).sub ((scale center).mul (whole center))
  cases includeWhole
  · exact left.max right
  · exact (left.max right).max all

theorem borel_testEndpoint (center : Fin n) (includeWhole : Bool) :
    BorelFamily (fun p : (Cells n × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      testEndpoint p.1.1 p.1.2 p.2.1 center includeWhole p.2.2) := by
  let Input := (Cells n × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))
  let State := Input × (Fin n → ℝ)
  have observations : BorelFamily (fun p : Input => Dialogue.gather n (fun i => readPrefix i p.1.1 p.1.2)) :=
    borel_gather n _ fun i => (borel_chartReadPrefix i).comp measurable_fst
  have whole : Measurable (fun p : State => fun j => total j p.1.1.1) :=
    measurable_pi_lambda _ fun j => (measurable_chart_total j).comp measurable_fst.fst.fst
  have features (i : Fin n) : Measurable (fun p : State => endpointFeature p.1.2.1 center i includeWhole
      (fun j => total j p.1.1.1) p.2) :=
    (measurable_endpointFeature center i includeWhole).comp (measurable_fst.snd.fst.prodMk
      (whole.prodMk measurable_snd))
  have threshold (i : Fin n) : Measurable (fun p : State => p.1.2.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.snd
  let passes (p : State) := ∀ i, endpointFeature p.1.2.1 center i includeWhole
    (fun j => total j p.1.1.1) p.2 ≤ p.1.2.2 i
  have cut : MeasurableSet {p : State | passes p} := by
    have eq : {p : State | passes p} = ⋂ i : Fin n,
        {p : State | endpointFeature p.1.2.1 center i includeWhole (fun j => total j p.1.1.1) p.2 ≤ p.1.2.2 i} := by
      ext p
      simp [passes]
    rw [eq]
    exact MeasurableSet.iInter fun i => measurableSet_le (features i) (threshold i)
  have verdict : Measurable (fun p : State => decide (passes p)) := by
    apply measurable_to_bool
    simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using cut
  exact observations.bind (f := fun p reading => Dialogue.ret (decide (passes (p, reading)))) (BorelFamily.ret verdict)

end
end Cake.Cubic
