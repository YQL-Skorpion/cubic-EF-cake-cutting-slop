import Cake.Cubic.CompactTrialCouponCycle
import Cake.Cubic.SegmentedCouponMeasurable
import Cake.Cubic.DrainReserveBorel

/-! Borel implementation of the exact compact coupon checks and rotating
weighted-parent proposal. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev CompactProposalTable (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private theorem measurable_compactBoundaryTest (h : Fin n) :
    MeasurableSet {p : CompactProposalTable n × (PricedGroup n × PricedGroup n) |
      compactBoundaryTest p.1.1 h p.1.2 p.2.1 p.2.2} := by
  rw [show {p : CompactProposalTable n × (PricedGroup n × PricedGroup n) |
    compactBoundaryTest p.1.1 h p.1.2 p.2.1 p.2.2} =
      ⋂ i : Fin n, {p : CompactProposalTable n × (PricedGroup n × PricedGroup n) |
        endpointFeature p.1.1 h i true (fun j => total j p.2.1 + total j p.2.2)
          (fun j => total j p.2.1) ≤ p.1.2 i} by
    ext p
    simp [compactBoundaryTest]]
  apply MeasurableSet.iInter
  intro i
  have values (j : Fin n) : Measurable (fun p : CompactProposalTable n × (PricedGroup n × PricedGroup n) => total j p.2.1) :=
    (measurable_chart_total j).comp measurable_snd.fst
  have combined (j : Fin n) : Measurable (fun p : CompactProposalTable n × (PricedGroup n × PricedGroup n) => total j p.2.1 + total j p.2.2) :=
    (values j).add ((measurable_chart_total j).comp measurable_snd.snd)
  have scale (j : Fin n) := (measurable_pi_apply j).comp (measurable_fst.fst : Measurable (fun p : CompactProposalTable n × (PricedGroup n × PricedGroup n) => p.1.1))
  have whole := ((scale i).mul (combined i)).sub ((scale h).mul (combined h))
  have before := ((scale i).mul (values i)).sub ((scale h).mul (values h))
  have after := ((scale i).mul ((combined i).sub (values i))).sub ((scale h).mul ((combined h).sub (values h)))
  exact measurableSet_le ((before.max after).max whole) ((measurable_pi_apply i).comp measurable_fst.snd)

private theorem measurable_compactMiddle (h : Fin n) :
    MeasurableSet {p : List (PricedGroup n) × CompactProposalTable n |
      ∀ i g, g ∈ p.1 → pricedRowValue p.2.1 i g - pricedRowValue p.2.1 h g ≤ p.2.2 i} := by
  apply measurableSet_setOf.mpr
  apply measurable_from_list_prod
  intro k
  apply measurableSet_setOf.mp
  let X := (Fin k → PricedGroup n) × CompactProposalTable n
  have repr : {p : X | ∀ i g, g ∈ List.ofFn p.1 →
      pricedRowValue p.2.1 i g - pricedRowValue p.2.1 h g ≤ p.2.2 i} =
      ⋂ i : Fin n, ⋂ j : Fin k, {p : X | pricedRowValue p.2.1 i (p.1 j) - pricedRowValue p.2.1 h (p.1 j) ≤ p.2.2 i} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_setOf_eq, List.mem_ofFn]
    constructor
    · intro yes i j
      exact yes i (p.1 j) ⟨j,rfl⟩
    · rintro yes i g ⟨j,rfl⟩
      exact yes i j
  change MeasurableSet {p : X | _}
  rw [repr]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have v (r : Fin n) : Measurable (fun p : X => pricedRowValue p.2.1 r (p.1 j)) :=
    ((measurable_pi_apply r).comp measurable_snd.fst).mul
      ((measurable_chart_total r).comp ((measurable_pi_apply j).comp measurable_fst))
  exact measurableSet_le ((v i).sub (v h)) ((measurable_pi_apply i).comp measurable_snd.snd)

theorem measurableSet_compactCouponPass (h : Fin n) (B : ℕ) :
    MeasurableSet {p : CompactProposalTable n × SegmentedCoupon n | CompactCouponPass p.1.1 h p.1.2 B p.2} := by
  have left := (measurable_fst.prodMk
    ((measurable_coupon_startPrefix.prodMk measurable_coupon_startSuffix).comp measurable_snd))
    (measurable_compactBoundaryTest h)
  have right := (measurable_fst.prodMk
    ((measurable_coupon_lastPrefix.prodMk measurable_coupon_lastSuffix).comp measurable_snd))
    (measurable_compactBoundaryTest h)
  have middle := ((measurable_coupon_whole.comp measurable_snd).prodMk measurable_fst)
    (measurable_compactMiddle h)
  have count : MeasurableSet {p : CompactProposalTable n × SegmentedCoupon n | p.2.whole.length + 2 ≤ B} :=
    ((measurable_of_countable (fun j : ℕ => j + 2)).comp
      (measurable_list_length.comp (measurable_coupon_whole.comp measurable_snd))) (measurableSet_Iic (a := B))
  convert left.inter (right.inter (middle.inter count)) using 1
  ext p
  exact ⟨fun h => ⟨h.first,h.last,h.middle,h.count⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

abbrev CompactCouponParams (n : ℕ) := (PricedGroup n × List (PricedGroup n)) ×
  (CompactProposalTable n × (UnitPoint × ℝ))

theorem borel_compactCouponProposal (h : Fin n) (B : ℕ) :
    BorelFamily (fun p : CompactCouponParams n =>
      compactCouponProposal p.2.1.1 h p.2.1.2 B p.1.1 p.1.2 p.2.2.1 p.2.2.2) := by
  let P := CompactCouponParams n
  let raw (p : P) := p.2.2.2 / p.2.1.1 h
  have scale : Measurable (fun p : P => p.2.1.1 h) := (measurable_pi_apply h).comp measurable_snd.fst.fst
  have mraw : Measurable raw := measurable_snd.snd.snd.div scale
  have startValue : Measurable (fun p : P => total h p.1.1) := (measurable_chart_total h).comp measurable_fst.fst
  have stock : Measurable (fun p : P => total h (p.1.1 ++ p.1.2.flatten)) :=
    (measurable_chart_total h).comp (measurable_list_append.comp
      (measurable_fst.fst.prodMk (measurable_list_flatten.comp measurable_fst.snd)))
  let guard : Set P := {p | 0 < p.2.1.1 h ∧ total h p.1.1 < raw p ∧ total h p.1.1 + raw p ≤ total h (p.1.1 ++ p.1.2.flatten)}
  have guardMeas : MeasurableSet guard := (measurableSet_lt measurable_const scale).inter
    ((measurableSet_lt startValue mraw).inter (measurableSet_le (startValue.add mraw) stock))
  have physical : BorelFamily (fun p : P => segmentedCoupon h p.1.1 p.1.2 p.2.2.1 (raw p)) :=
    (borel_segmentedCoupon h).comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk mraw))
  let filter (p : P × Option (SegmentedCoupon n)) :=
    p.2.filter (fun out => decide (CompactCouponPass p.1.2.1.1 h p.1.2.1.2 B out))
  have test : Measurable (fun p : CompactProposalTable n × SegmentedCoupon n =>
      decide (CompactCouponPass p.1.1 h p.1.2 B p.2)) :=
    Measurable.ite (measurableSet_compactCouponPass h B) measurable_const measurable_const
  have filtered : Measurable filter :=
    (measurable_option_filter_with test).comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have both := BorelFamily.ite (S := guard) guardMeas
    (physical.bind (f := fun p result => Dialogue.ret (filter (p,result))) (BorelFamily.ret filtered))
    (BorelFamily.ret (measurable_const (a := (none : Option (SegmentedCoupon n)))))
  convert both using 1
  funext p
  unfold compactCouponProposal
  dsimp only
  by_cases safe : p ∈ guard
  · have admissible : 0 < p.2.1.1 h ∧ total h p.1.1 < raw p ∧
        total h p.1.1 + raw p ≤ total h (p.1.1 ++ p.1.2.flatten) := safe
    rw [if_pos admissible, if_pos safe]
    have eq : (fun result : Option (SegmentedCoupon n) =>
        match result with
        | none => Dialogue.ret (ι := Fin n) none
        | some out => Dialogue.ret (if CompactCouponPass p.2.1.1 h p.2.1.2 B out then some out else none)) =
          fun result => Dialogue.ret (filter (p,result)) := by
      funext result
      cases result <;> simp [filter, Option.filter]
    exact congrArg (fun next => (segmentedCoupon h p.1.1 p.1.2 p.2.2.1 (raw p)).bind next) eq
  · have inadmissible : ¬ (0 < p.2.1.1 h ∧ total h p.1.1 < raw p ∧
        total h p.1.1 + raw p ≤ total h (p.1.1 ++ p.1.2.flatten)) := safe
    rw [if_neg inadmissible,if_neg safe]

end
end Cake.Cubic
