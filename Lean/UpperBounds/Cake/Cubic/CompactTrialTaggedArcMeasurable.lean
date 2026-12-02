import Cake.Cubic.CompactTrialTaggedMeasurable
import Cake.Cubic.CompactTrialTaggedArc
import Cake.Cubic.DrainCouponNumeric
import Batteries.Tactic.OpenPrivate

/-! Measurable stored-parent arcs and their exact short-circuit trial
dialogue for a finite list of uniform seeds. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

open private bind_assoc from Cake.Cubic.ChartMeasurable

variable {k : ℕ}

private def taggedArcCoordinates (out : TaggedArcResult k) : TaggedSplitResult k × TaggedSplitResult k :=
  (out.first,out.second)

instance : MeasurableSpace (TaggedArcResult k) := MeasurableSpace.comap taggedArcCoordinates inferInstance

theorem measurable_taggedArc_first : Measurable (TaggedArcResult.first : TaggedArcResult k → _) :=
  measurable_fst.comp (comap_measurable taggedArcCoordinates)

theorem measurable_taggedArc_second : Measurable (TaggedArcResult.second : TaggedArcResult k → _) :=
  measurable_snd.comp (comap_measurable taggedArcCoordinates)

theorem measurable_taggedArc_mk {P : Type*} [MeasurableSpace P] {first second : P → TaggedSplitResult k}
    (hf : Measurable first) (hs : Measurable second) : Measurable (fun p => TaggedArcResult.mk (first p) (second p)) :=
  measurable_comap_iff.mpr (hf.prodMk hs)

theorem measurable_taggedArc_physical : Measurable (TaggedArcResult.physical : TaggedArcResult k → _) :=
  measurable_arcPieces_mk
    (measurable_taggedCells.comp (measurable_taggedSplit_left.comp measurable_taggedArc_first))
    (measurable_taggedCells.comp (measurable_taggedSplit_right.comp measurable_taggedArc_first))
    (measurable_taggedCells.comp (measurable_taggedSplit_left.comp measurable_taggedArc_second))
    (measurable_taggedCells.comp (measurable_taggedSplit_right.comp measurable_taggedArc_second))

theorem borel_taggedCircularChartCut (i : Fin k) :
    BorelFamily (fun p : TaggedParentChart k × (ℝ × ℝ) => taggedCircularChartCut i p.2.1 p.2.2 p.1) := by
  let Input := TaggedParentChart k × (ℝ × ℝ)
  have first : BorelFamily (fun p : Input => taggedParentSplit i p.2.1 p.1) :=
    (borel_taggedParentSplit i).comp (measurable_fst.prodMk measurable_snd.fst)
  have rotated : Measurable (fun p : Input × TaggedSplitResult k => p.2.right ++ p.2.left) :=
    measurable_list_append.comp ((measurable_taggedSplit_right.comp measurable_snd).prodMk
      (measurable_taggedSplit_left.comp measurable_snd))
  have second : BorelFamily (fun p : Input × TaggedSplitResult k => taggedParentSplit i p.1.2.2 (p.2.right ++ p.2.left)) :=
    (borel_taggedParentSplit i).comp (rotated.prodMk measurable_fst.snd.snd)
  have done : BorelFamily (fun p : (Input × TaggedSplitResult k) × TaggedSplitResult k =>
      Dialogue.ret (ι := Fin k) (TaggedArcResult.mk p.1.2 p.2)) :=
    BorelFamily.ret (measurable_taggedArc_mk measurable_fst.snd measurable_snd)
  exact first.bind (second.bind done)

theorem measurable_taggedArc_passes (i : Fin k) :
    Measurable (fun p : TaggedArcResult k × ((Fin k → ℝ) × (Fin k → ℝ)) => p.1.passes p.2.1 i p.2.2) := by
  let P := (Fin k → ℝ) × (Fin k → ℝ)
  have yes : Measurable (fun p : P × (ℝ × ParentEndpoint k) => p.2.2.passes p.1.1 i p.1.2) :=
    (measurable_parentEndpoint_passes i).comp (measurable_snd.snd.prodMk measurable_fst)
  have each := measurable_option_elim_with yes (measurable_const (a := false) : Measurable (fun _ : P => false))
  have left : Measurable (fun p : TaggedArcResult k × P =>
      p.1.first.endpoint.elim false (fun q => q.2.passes p.2.1 i p.2.2)) :=
    each.comp (measurable_snd.prodMk
      (measurable_taggedSplit_endpoint.comp (measurable_taggedArc_first.comp measurable_fst)))
  have right : Measurable (fun p : TaggedArcResult k × P =>
      p.1.second.endpoint.elim false (fun q => q.2.passes p.2.1 i p.2.2)) :=
    each.comp (measurable_snd.prodMk
      (measurable_taggedSplit_endpoint.comp (measurable_taggedArc_second.comp measurable_fst)))
  exact (measurable_of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (left.prodMk right)

abbrev TaggedArcData (k : ℕ) := TaggedParentChart k × (((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)

private def testedTaggedArc (ref : Fin k) (d : TaggedArcData k) (seed : UnitPoint) :
    Dialogue (Fin k) (Option (TaggedArcResult k)) :=
  (taggedCircularChartCut ref (seed.val * total ref (taggedCells d.1)) d.2.2 d.1).bind fun out =>
    .ret (if out.passes d.2.1.1 ref d.2.1.2 then some out else none)

private theorem borel_testedTaggedArc (ref : Fin k) :
    BorelFamily (fun p : TaggedArcData k × UnitPoint => testedTaggedArc ref p.1 p.2) := by
  classical
  let Input := TaggedArcData k × UnitPoint
  let Output := Input × TaggedArcResult k
  have amount : Measurable (fun p : Input => p.2.val * total ref (taggedCells p.1.1)) :=
    (measurable_subtype_coe.comp measurable_snd).mul ((measurable_chart_total ref).comp
      (measurable_taggedCells.comp measurable_fst.fst))
  have cut : BorelFamily (fun p : Input => taggedCircularChartCut ref
      (p.2.val * total ref (taggedCells p.1.1)) p.1.2.2 p.1.1) :=
    (borel_taggedCircularChartCut ref).comp (measurable_fst.fst.prodMk (amount.prodMk measurable_fst.snd.snd))
  have pass : Measurable (fun p : Output => p.2.passes p.1.1.2.1.1 ref p.1.1.2.1.2) :=
    (measurable_taggedArc_passes ref).comp (measurable_snd.prodMk measurable_fst.fst.snd.fst)
  have branch : MeasurableSet {p : Output | p.2.passes p.1.1.2.1.1 ref p.1.1.2.1.2 = true} :=
    measurableSet_eq_fun pass measurable_const
  have result : Measurable (fun p : Output => if p.2.passes p.1.1.2.1.1 ref p.1.1.2.1.2 then some p.2 else none) :=
    @Measurable.ite _ _ _ _ _ _ (fun p : Output => p.2.passes p.1.1.2.1.1 ref p.1.1.2.1.2 = true)
      (fun _ => inferInstance) branch (measurable_option_some.comp measurable_snd) measurable_const
  exact cut.bind (f := fun p out => Dialogue.ret (if out.passes p.1.2.1.1 ref p.1.2.1.2 then some out else none))
    (BorelFamily.ret result)

private theorem taggedRetriedArc_eq (ref : Fin k) (d : TaggedArcData k) (seeds : List UnitPoint) :
    taggedRetriedArc ref d.2.1.1 d.2.1.2 d.2.2 d.1 seeds = firstAccepted (testedTaggedArc ref) d seeds := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    simp only [taggedRetriedArc, firstAccepted, testedTaggedArc, bind_assoc, ih]
    congr 1
    funext out
    cases out.passes d.2.1.1 ref d.2.1.2 <;> rfl

theorem borel_taggedRetriedArc (ref : Fin k) :
    BorelFamily (fun p : TaggedArcData k × List UnitPoint =>
      taggedRetriedArc ref p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.1.1 p.2) := by
  simpa only [taggedRetriedArc_eq] using borel_firstAccepted (borel_testedTaggedArc ref)

end
end Cake.Cubic
