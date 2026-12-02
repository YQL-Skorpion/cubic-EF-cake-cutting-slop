import Cake.Cubic.CompactTrialTaggedSplit
import Cake.Cubic.SegmentedCouponMeasurable
import Cake.Cubic.DrainReserveBorel
import Batteries.Tactic.OpenPrivate

/-! Borel replay of compact cuts that retain original parent coordinates
and cached values at both resulting boundaries. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {k : ℕ}

private def tagCoordinates (t : TaggedParentCell k) : Cell k × (List (Cell k) × (ℕ × (Fin k → ℝ))) :=
  (t.cell,t.parent,t.slot,t.prefixAtLeft)

instance : MeasurableSpace (TaggedParentCell k) := MeasurableSpace.comap tagCoordinates inferInstance

theorem measurable_tag_cell : Measurable (TaggedParentCell.cell : TaggedParentCell k → _) :=
  measurable_fst.comp (comap_measurable tagCoordinates)

theorem measurable_tag_parent : Measurable (TaggedParentCell.parent : TaggedParentCell k → _) :=
  measurable_snd.fst.comp (comap_measurable tagCoordinates)

theorem measurable_tag_slot : Measurable (TaggedParentCell.slot : TaggedParentCell k → _) :=
  measurable_snd.snd.fst.comp (comap_measurable tagCoordinates)

theorem measurable_tag_prefix : Measurable (TaggedParentCell.prefixAtLeft : TaggedParentCell k → _) :=
  measurable_snd.snd.snd.comp (comap_measurable tagCoordinates)

theorem measurable_tag_mk {P : Type*} [MeasurableSpace P] {cell : P → Cell k} {parent : P → List (Cell k)}
    {slot : P → ℕ} {value : P → Fin k → ℝ} (hc : Measurable cell) (hp : Measurable parent)
    (hs : Measurable slot) (hv : Measurable value) :
    Measurable (fun p => TaggedParentCell.mk (cell p) (parent p) (slot p) (value p)) :=
  measurable_comap_iff.mpr (hc.prodMk (hp.prodMk (hs.prodMk hv)))

theorem measurable_taggedCells : Measurable (taggedCells (k := k)) := measurable_list_map measurable_tag_cell

private def endpointCoordinates (p : ParentEndpoint k) : List (Cell k) × (ℝ × (Fin k → ℝ)) :=
  (p.parent,p.coordinate,p.readings)

instance : MeasurableSpace (ParentEndpoint k) := MeasurableSpace.comap endpointCoordinates inferInstance

theorem measurable_parentEndpoint_parent : Measurable (ParentEndpoint.parent : ParentEndpoint k → _) :=
  measurable_fst.comp (comap_measurable endpointCoordinates)

theorem measurable_parentEndpoint_coordinate : Measurable (ParentEndpoint.coordinate : ParentEndpoint k → _) :=
  measurable_snd.fst.comp (comap_measurable endpointCoordinates)

theorem measurable_parentEndpoint_readings : Measurable (ParentEndpoint.readings : ParentEndpoint k → _) :=
  measurable_snd.snd.comp (comap_measurable endpointCoordinates)

theorem measurable_parentEndpoint_mk {P : Type*} [MeasurableSpace P] {parent : P → List (Cell k)}
    {coord : P → ℝ} {read : P → Fin k → ℝ} (hp : Measurable parent) (hc : Measurable coord) (hr : Measurable read) :
    Measurable (fun p => ParentEndpoint.mk (parent p) (coord p) (read p)) :=
  measurable_comap_iff.mpr (hp.prodMk (hc.prodMk hr))

theorem measurable_tag_leftCoord : Measurable (fun t : TaggedParentCell k => t.cell.interval.left.val) :=
  measurable_subtype_coe.comp (measurable_component_left.comp (measurable_cell_interval.comp measurable_tag_cell))

theorem measurable_tag_rightCoord : Measurable (fun t : TaggedParentCell k => t.cell.interval.right.val) :=
  measurable_subtype_coe.comp (measurable_component_right.comp (measurable_cell_interval.comp measurable_tag_cell))

theorem measurable_leftEndpoint : Measurable (TaggedParentCell.leftEndpoint : TaggedParentCell k → _) :=
  measurable_parentEndpoint_mk measurable_tag_parent
    (((measurable_of_countable (fun s : ℕ => 2 * (s : ℝ))).comp measurable_tag_slot).add measurable_tag_leftCoord)
    measurable_tag_prefix

theorem measurable_rightEndpoint : Measurable (TaggedParentCell.rightEndpoint : TaggedParentCell k → _) :=
  measurable_parentEndpoint_mk measurable_tag_parent
    (((measurable_of_countable (fun s : ℕ => 2 * (s : ℝ))).comp measurable_tag_slot).add measurable_tag_rightCoord)
    (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_tag_prefix).add
      ((measurable_cell_mass i).comp measurable_tag_cell))

theorem measurable_leftChild : Measurable (fun p : TaggedParentCell k × Cell k => p.1.leftChild p.2) :=
  measurable_tag_mk measurable_snd (measurable_tag_parent.comp measurable_fst)
    (measurable_tag_slot.comp measurable_fst) (measurable_tag_prefix.comp measurable_fst)

theorem measurable_rightChild : Measurable (fun p : TaggedParentCell k × Cell k => p.1.rightChild p.2) :=
  measurable_tag_mk measurable_snd (measurable_tag_parent.comp measurable_fst)
    (measurable_tag_slot.comp measurable_fst) (measurable_pi_lambda _ fun i =>
      (((measurable_pi_apply i).comp measurable_tag_prefix).comp measurable_fst).add
        ((((measurable_cell_mass i).comp measurable_tag_cell).comp measurable_fst).sub
          ((measurable_cell_mass i).comp measurable_snd)))

private def taggedSplitCoordinates (out : TaggedSplitResult k) :
    (TaggedParentChart k × TaggedParentChart k) × Option (ℝ × ParentEndpoint k) :=
  ((out.left,out.right),out.endpoint)

instance : MeasurableSpace (TaggedSplitResult k) := MeasurableSpace.comap taggedSplitCoordinates inferInstance

theorem measurable_taggedSplit_left : Measurable (TaggedSplitResult.left : TaggedSplitResult k → _) :=
  measurable_fst.fst.comp (comap_measurable taggedSplitCoordinates)

theorem measurable_taggedSplit_right : Measurable (TaggedSplitResult.right : TaggedSplitResult k → _) :=
  measurable_fst.snd.comp (comap_measurable taggedSplitCoordinates)

theorem measurable_taggedSplit_endpoint : Measurable (TaggedSplitResult.endpoint : TaggedSplitResult k → _) :=
  measurable_snd.comp (comap_measurable taggedSplitCoordinates)

theorem measurable_taggedSplit_mk {P : Type*} [MeasurableSpace P] {left right : P → TaggedParentChart k}
    {endpoint : P → Option (ℝ × ParentEndpoint k)} (hl : Measurable left) (hr : Measurable right)
    (he : Measurable endpoint) : Measurable (fun p => TaggedSplitResult.mk (left p) (right p) (endpoint p)) :=
  measurable_comap_iff.mpr ((hl.prodMk hr).prodMk he)

theorem measurable_list_map_with {P X Y : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    {f : P × X → Y} (hf : Measurable f) : Measurable (fun p : List X × P => p.1.map (fun x => f (p.2,x))) := by
  apply measurable_from_list_prod
  intro k
  rw [show (fun p : (Fin k → X) × P => (List.ofFn p.1).map (fun x => f (p.2,x))) =
    fun p => List.ofFn (fun j => f (p.2,p.1 j)) from funext fun _ => List.map_ofFn ..]
  exact (measurable_list_ofFn k).comp (measurable_pi_lambda _ fun j =>
    hf.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))

theorem measurable_list_lastOption {X : Type*} [MeasurableSpace X] : Measurable (List.getLast? : List X → Option X) := by
  apply measurable_from_list
  intro k
  cases k with
  | zero => simpa only [List.ofFn_zero, List.getLast?_nil] using measurable_const
  | succ k =>
    have bound : k < k+1 := Nat.lt_succ_self k
    simpa only [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, dif_pos bound,
      Function.comp_def] using measurable_option_some.comp (measurable_pi_apply (⟨k,bound⟩ : Fin (k+1)))

theorem measurable_option_elim_with {P X Y : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    {someCase : P × X → Y} {noneCase : P → Y} (hs : Measurable someCase) (hn : Measurable noneCase) :
    Measurable (fun p : P × Option X => p.2.elim (noneCase p.1) (fun x => someCase (p.1,x))) := by
  let distribute := MeasurableEquiv.prodSumDistrib P X Unit
  have branch := hs.sumElim (hn.comp (measurable_fst : Measurable (Prod.fst : P × Unit → P)))
  have encode := measurable_fst.prodMk (measurable_optionCoordinates.comp
    (measurable_snd : Measurable (Prod.snd : P × Option X → Option X)))
  convert branch.comp (distribute.measurable.comp encode) using 1
  funext p
  rcases p with ⟨_, _ | _⟩ <;> rfl

private def prependTagged (c : TaggedParentCell k) (out : TaggedSplitResult k) : TaggedSplitResult k :=
  ⟨c :: out.left, out.right, some (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
    (fun p => (2 + p.1, p.2)))⟩

private theorem measurable_prependTagged : Measurable (fun p : TaggedParentCell k × TaggedSplitResult k =>
    prependTagged p.1 p.2) := by
  have advance : Measurable (fun p : TaggedParentCell k × (ℝ × ParentEndpoint k) => (2 + p.2.1,p.2.2)) :=
    (measurable_const.add measurable_snd.fst).prodMk measurable_snd.snd
  have retreat : Measurable (fun c : TaggedParentCell k => (c.cell.interval.right.val,c.rightEndpoint)) :=
    measurable_tag_rightCoord.prodMk measurable_rightEndpoint
  have endpoint := (measurable_option_elim_with advance retreat).comp
    (measurable_fst.prodMk (measurable_taggedSplit_endpoint.comp measurable_snd))
  exact measurable_taggedSplit_mk
    (measurable_list_cons.comp (measurable_fst.prodMk (measurable_taggedSplit_left.comp measurable_snd)))
    (measurable_taggedSplit_right.comp measurable_snd) (measurable_option_some.comp endpoint)

private abbrev RetagInput (k : ℕ) := (TaggedParentCell k × TaggedParentChart k) × (List (Cell k) × List (Cell k))

private def retagInterior (p : RetagInput k) : TaggedSplitResult k :=
  let left := p.2.1.map p.1.1.leftChild
  let right := p.2.2.map p.1.1.rightChild
  ⟨left, right ++ p.1.2, left.getLast?.map (fun q => (q.cell.interval.right.val, q.rightEndpoint))⟩

private theorem measurable_retagInterior : Measurable (retagInterior (k := k)) := by
  have left : Measurable (fun p : RetagInput k => p.2.1.map p.1.1.leftChild) :=
    (measurable_list_map_with measurable_leftChild).comp (measurable_snd.fst.prodMk measurable_fst.fst)
  have right : Measurable (fun p : RetagInput k => p.2.2.map p.1.1.rightChild) :=
    (measurable_list_map_with measurable_rightChild).comp (measurable_snd.snd.prodMk measurable_fst.fst)
  have tail := measurable_list_append.comp (right.prodMk measurable_fst.snd)
  have read := (measurable_tag_rightCoord.prodMk measurable_rightEndpoint).comp
    (measurable_snd : Measurable (Prod.snd : Unit × TaggedParentCell k → TaggedParentCell k))
  have endpoint := (measurable_option_map_with read).comp
    ((measurable_const (a := ())).prodMk (measurable_list_lastOption.comp left))
  exact measurable_taggedSplit_mk left tail endpoint

theorem borel_taggedParentSplit (i : Fin k) :
    BorelFamily (fun p : TaggedParentChart k × ℝ => taggedParentSplit i p.2 p.1) := by
  classical
  apply borel_from_list_prod
  intro j
  induction j with
  | zero => simpa only [List.ofFn_zero, taggedParentSplit] using BorelFamily.ret measurable_const
  | succ j ih =>
    let Input := (Fin (j+1) → TaggedParentCell k) × ℝ
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have rawTail : Measurable (fun p : Input => fun l : Fin j => p.1 l.succ) :=
      measurable_pi_lambda _ fun l => (measurable_pi_apply l.succ).comp measurable_fst
    have tail : Measurable (fun p : Input => List.ofFn (fun l : Fin j => p.1 l.succ)) :=
      (measurable_list_ofFn j).comp rawTail
    have mass : Measurable (fun p : Input => (p.1 0).cell.mass i) :=
      (measurable_cell_mass i).comp (measurable_tag_cell.comp head)
    have atStart : BorelFamily (fun p : Input => Dialogue.ret (ι := Fin k) (TaggedSplitResult.mk [] (List.ofFn p.1)
        (some ((p.1 0).cell.interval.left.val, (p.1 0).leftEndpoint)))) :=
      BorelFamily.ret (measurable_taggedSplit_mk measurable_const ((measurable_list_ofFn (j+1)).comp measurable_fst)
        (measurable_option_some.comp ((measurable_tag_leftCoord.prodMk measurable_leftEndpoint).comp head)))
    have recurse : BorelFamily (fun p : Input => taggedParentSplit i (p.2 - (p.1 0).cell.mass i)
        (List.ofFn (fun l : Fin j => p.1 l.succ))) :=
      ih.comp (rawTail.prodMk (measurable_snd.sub mass))
    have later : BorelFamily (fun p : Input =>
        (taggedParentSplit i (p.2 - (p.1 0).cell.mass i) (List.ofFn (fun l : Fin j => p.1 l.succ))).bind
          (fun out => .ret (prependTagged (p.1 0) out))) :=
      recurse.bind (f := fun p out => Dialogue.ret (prependTagged (p.1 0) out))
        (BorelFamily.ret (measurable_prependTagged.comp ((head.comp measurable_fst).prodMk measurable_snd)))
    have singleton : Measurable (fun p : Input => [(p.1 0).cell]) :=
      measurable_list_cons.comp ((measurable_tag_cell.comp head).prodMk (measurable_const (a := ([] : List (Cell k)))))
    have splitHere : BorelFamily (fun p : Input => split i p.2 [(p.1 0).cell]) :=
      (borel_chartSplit i).comp (singleton.prodMk measurable_snd)
    have interior := splitHere.bind
      (f := fun p out => Dialogue.ret (retagInterior (((p.1 0), List.ofFn (fun l : Fin j => p.1 l.succ)),out)))
      (BorelFamily.ret (measurable_retagInterior.comp (((head.prodMk tail).comp measurable_fst).prodMk measurable_snd)))
    have next := BorelFamily.ite (S := {p : Input | (p.1 0).cell.mass i ≤ p.2})
      (measurableSet_le mass measurable_snd) later interior
    have both := BorelFamily.ite (S := {p : Input | p.2 ≤ 0})
      (measurableSet_le measurable_snd measurable_const) atStart next
    convert both using 1
    funext p
    by_cases here : p.2 ≤ 0
    · simp only [List.ofFn_succ, taggedParentSplit, if_pos here, Set.mem_setOf_eq]
    · by_cases skip : (p.1 0).cell.mass i ≤ p.2
      · simp only [List.ofFn_succ, taggedParentSplit, if_neg here, if_pos skip, Set.mem_setOf_eq, prependTagged]
      · simp only [List.ofFn_succ, taggedParentSplit, if_neg here, if_neg skip, Set.mem_setOf_eq, retagInterior]

theorem measurable_parentEndpoint_passes (center : Fin k) :
    Measurable (fun p : ParentEndpoint k × ((Fin k → ℝ) × (Fin k → ℝ)) =>
      p.1.passes p.2.1 center p.2.2) := by
  let Input := ParentEndpoint k × ((Fin k → ℝ) × (Fin k → ℝ))
  have totals : Measurable (fun p : Input => fun j => total j p.1.parent) :=
    measurable_pi_lambda _ fun j => (measurable_chart_total j).comp (measurable_parentEndpoint_parent.comp measurable_fst)
  have rows (i : Fin k) : Measurable (fun p : Input => endpointFeature p.2.1 center i true
      (fun j => total j p.1.parent) p.1.readings) :=
    (measurable_endpointFeature center i true).comp (measurable_snd.fst.prodMk
      (totals.prodMk (measurable_parentEndpoint_readings.comp measurable_fst)))
  have limit (i : Fin k) : Measurable (fun p : Input => p.2.2 i) := (measurable_pi_apply i).comp measurable_snd.snd
  apply measurable_to_bool
  have event : {p : Input | p.1.passes p.2.1 center p.2.2 = true} = ⋂ i : Fin k,
      {p : Input | endpointFeature p.2.1 center i true (fun j => total j p.1.parent) p.1.readings ≤ p.2.2 i} := by
    ext p
    simp [ParentEndpoint.passes]
  change MeasurableSet {p : Input | p.1.passes p.2.1 center p.2.2 = true}
  rw [event]
  exact MeasurableSet.iInter (fun i => measurableSet_le (rows i) (limit i))

end
end Cake.Cubic
