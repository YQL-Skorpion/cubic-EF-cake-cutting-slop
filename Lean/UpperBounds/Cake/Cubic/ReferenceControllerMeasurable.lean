import Cake.Cubic.ReferenceProposalMeasurable

/-! Exact Borel replay of the finite reference balancing controller. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n cap : ℕ} {I X : Type*} [MeasurableSpace X] [MeasurableSpace I]
variable [Fintype I] [MeasurableSingletonClass I]

omit [Fintype I] [MeasurableSingletonClass I] in
private theorem measurable_findFirst {f : I → X → Prop} (tests : ∀ i, MeasurableSet {x | f i x})
    (order : List I) : Measurable (fun x => order.find? (fun i => decide (f i x))) := by
  induction order with
  | nil => exact measurable_const
  | cons i rest ih =>
    have cases : Measurable (fun x => if f i x then some i else rest.find? (fun i => decide (f i x))) :=
      measurable_const.ite (tests i) ih
    convert cases using 1
    funext x
    by_cases hi : f i x <;> simp [hi]

private theorem measurable_referencePair (order : List I) {value target : X → I → ℝ}
    (values : Measurable value) (targets : Measurable target) :
    Measurable (fun x => referencePair order (value x) (target x)) := by
  have first := measurable_findFirst (f := fun i x => target x i < value x i)
    (fun i => measurableSet_lt ((measurable_pi_apply i).comp targets) ((measurable_pi_apply i).comp values))
    order
  have second := measurable_findFirst (f := fun i x => value x i < target x i)
    (fun i => measurableSet_lt ((measurable_pi_apply i).comp values) ((measurable_pi_apply i).comp targets))
    order
  have wrap : Measurable (fun p : I × Option I => p.2.map fun r => (p.1,r)) :=
    measurable_option_map_with measurable_id
  have found : Measurable (fun z : X × I =>
      (order.find? (fun j => decide (value z.1 j < target z.1 j))).map (fun r => (z.2,r))) :=
    wrap.comp (measurable_snd.prodMk (second.comp measurable_fst))
  let e := MeasurableEquiv.prodSumDistrib X I Unit
  have noneBranch : Measurable (fun _ : X × Unit => (none : Option (I × I))) :=
    measurable_const
  have branches := found.sumElim noneBranch
  have coords := measurable_id.prodMk (measurable_optionCoordinates.comp first)
  convert (branches.comp e.measurable).comp coords using 1
  funext x
  unfold referencePair
  rcases he : order.find? (fun i => decide (target x i < value x i)) with _ | _ <;>
    simp only [Function.comp_apply, id_eq, he] <;> rfl

private theorem borel_finite_dispatch {P J Y : Type*} [MeasurableSpace P]
    [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J] [MeasurableSpace Y]
    {D : P → J → Dialogue (Fin n) Y} (checked : ∀ j, BorelFamily (fun p => D p j)) :
    BorelFamily (fun z : P × J => D z.1 z.2) := by
  intro start fuel
  have arr : Measurable (fun z : J × (P × AnswerTape) =>
      ((D z.2.1 z.1).replay z.2.2 start fuel).observation) :=
    measurable_from_prod_countable_right (fun j => checked j start fuel)
  exact arr.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))

private theorem measurable_commitReferenceArc (d r : I) :
    Measurable (fun p : ReferenceBins I n × ArcPieces n => commitReferenceArc p.1 d r p.2) := by
  apply measurable_pi_lambda
  intro i
  unfold commitReferenceArc
  split
  · exact measurable_arc_rest.comp measurable_snd
  · split
    · have pieces : Measurable (fun p : ReferenceBins I n × ArcPieces n => (p.1 i, p.2.arc)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_arc_chart.comp measurable_snd)
      exact measurable_list_append.comp pieces
    · exact (measurable_pi_apply i).comp measurable_fst

abbrev BalanceData (X I : Type*) (n cap fuel : ℕ) :=
  X × (I → ℝ) × (ReferenceBins I n) × (Fin fuel → Fin cap → UnitPoint)

theorem borel_balanceReference (ref : Fin n) (order : List I)
    (test : X → ReferenceBins I n → I → I → ArcPieces n → Bool)
    (measurableTest : ∀ d r, Measurable (fun p : (X × ReferenceBins I n) × ArcPieces n =>
      test p.1.1 p.1.2 d r p.2)) (fuel : ℕ) :
    BorelFamily (fun p : BalanceData X I n cap fuel =>
      balanceReference ref order p.2.1 (test p.1) fuel p.2.2.2 p.2.2.1) := by
  induction fuel with
  | zero => exact BorelFamily.ret (measurable_option_some.comp measurable_snd.snd.fst)
  | succ fuel ih =>
    let P := BalanceData X I n cap (fuel+1)
    let tail (p : P) (j : Fin fuel) := p.2.2.2 j.succ
    have measuredTail : Measurable tail := measurable_pi_lambda _ fun j =>
      (measurable_pi_apply j.succ).comp measurable_snd.snd.snd
    have targets : Measurable (fun p : P => p.2.1) := measurable_snd.fst
    have bins : Measurable (fun p : P => p.2.2.1) := measurable_snd.snd.fst
    have values : Measurable (fun p : P => fun i => total ref (p.2.2.1 i)) :=
      measurable_pi_lambda _ fun i => (measurable_chart_total ref).comp ((measurable_pi_apply i).comp bins)
    have selected := measurable_referencePair order values targets
    have transfer (d r : I) : BorelFamily (fun p : P =>
        (referenceProposals ref p.2.1 p.2.2.1 d r (test p.1 p.2.2.1 d r)
          (List.ofFn (p.2.2.2 0))).bind fun out =>
          match out with
          | none => .ret none
          | some (_,arc) => balanceReference ref order p.2.1 (test p.1) fuel (tail p)
              (commitReferenceArc p.2.2.1 d r arc)) := by
      have tests : Measurable (fun z : P × ArcPieces n => test z.1.1 z.1.2.2.1 d r z.2) :=
        (measurableTest d r).comp ((measurable_fst.fst.prodMk
          (bins.comp measurable_fst)).prodMk measurable_snd)
      have propose := borel_referenceProposals ref d r targets bins
        (test := fun (p : P) arc => test p.1 p.2.2.1 d r arc) tests (m := cap)
        (seed := fun p : P => p.2.2.2 0) (fun j =>
          (measurable_pi_apply j).comp ((measurable_pi_apply (0 : Fin (fuel+1))).comp measurable_snd.snd.snd))
      have after : Measurable (fun z : P × (UnitPoint × ArcPieces n) =>
          (z.1.1,z.1.2.1,commitReferenceArc z.1.2.2.1 d r z.2.2,tail z.1)) :=
        measurable_fst.fst.prodMk ((targets.comp measurable_fst).prodMk
          (((measurable_commitReferenceArc d r).comp ((bins.comp measurable_fst).prodMk measurable_snd.snd)).prodMk
            (measuredTail.comp measurable_fst)))
      have continuing := ih.comp after
      apply propose.bind
      convert (borel_option_cases continuing (BorelFamily.ret measurable_const)) using 1
      funext z
      rcases z.2 with _ | ⟨_,_⟩ <;> rfl
    have allTransfers := borel_finite_dispatch (D := fun p (z : I × I) =>
      (referenceProposals ref p.2.1 p.2.2.1 z.1 z.2 (test p.1 p.2.2.1 z.1 z.2)
        (List.ofFn (p.2.2.2 0))).bind fun out =>
        match out with
        | none => .ret none
        | some (_,arc) => balanceReference ref order p.2.1 (test p.1) fuel (tail p)
            (commitReferenceArc p.2.2.1 z.1 z.2 arc))
      (fun p => transfer p.1 p.2)
    have branches := borel_option_cases allTransfers
      (BorelFamily.ret (measurable_option_some.comp bins))
    have coupled := branches.comp (measurable_id.prodMk selected)
    convert coupled using 1
    funext p
    rw [balanceReference]
    rcases selected : referencePair order (fun i => total ref (p.2.2.1 i)) p.2.1 with _ | ⟨_,_⟩ <;>
      simp only [Function.comp_apply, id_eq, selected] <;> rfl

end
end Cake.Cubic
