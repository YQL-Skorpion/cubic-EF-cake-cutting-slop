import Cake.Cubic.ChartMeasurable
import Cake.Cubic.CertificateArcs
import Batteries.Tactic.OpenPrivate

/-! Borel replay for exact value splits and the two-split circular arc. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

open private readings makeSplit from Cake.NearCubic.PhysicalCut
open private cutAtCell measurable_cutAtCell from Cake.Cubic.ChartMeasurable

variable {n : ℕ}

private abbrev ChartSplit (n : ℕ) := List (Cell n) × List (Cell n)

private def componentEval (i : Fin n) (c : Component) : Request (Fin n) :=
  .inl (i, ⟨(c.left, c.right), c.order⟩)

private theorem measurable_componentEval (i : Fin n) : Measurable (componentEval i) :=
  measurable_inl.comp (measurable_const.prodMk
    (measurable_component_left.prodMk measurable_component_right).subtype_mk)

private theorem borel_splitReadings {P Y : Type} [MeasurableSpace P] [MeasurableSpace Y]
    {c : P → Component} (hc : Measurable c) (ids : List (Fin n))
    {k : P → List ℝ → Dialogue (Fin n) Y}
    (hk : BorelFamily (fun p : P × List ℝ => k p.1 p.2)) :
    BorelFamily (fun p => readings (c p) ids (k p)) := by
  induction ids generalizing P with
  | nil =>
    simpa only [readings, Function.comp_def, id_eq] using
      hk.comp (measurable_id.prodMk (measurable_const (a := ([] : List ℝ))))
  | cons i ids ih =>
    have next : BorelFamily (fun p : (P × Answer) × List ℝ =>
        k p.1.1 (evalReplyValue p.1.2.reply :: p.2)) :=
      hk.comp (measurable_fst.fst.prodMk (measurable_list_cons.comp
        ((measurable_evalReplyValue.comp measurable_fst.snd).prodMk measurable_snd)))
    have consume := ih (hc.comp (measurable_fst : Measurable (Prod.fst : P × Answer → P)))
      (k := fun p rest => k p.1 (evalReplyValue p.2.reply :: rest)) next
    have actual : BorelFamily (fun p : P × Answer => match p.2.reply with
        | .value t => readings (c p.1) ids (fun rest => k p.1 (t :: rest))
        | .cut _ => readings (c p.1) ids (fun rest => k p.1 (0 :: rest))) := by
      convert consume using 1
      funext p
      rcases p with ⟨_, value | (failed | point)⟩ <;> rfl
    simpa only [readings, componentEval, Request.query, Function.comp_def] using
      BorelFamily.ask ((measurable_componentEval i).comp hc) actual

private theorem measurable_amountLookup (j : ℕ) :
    Measurable (fun xs : List ℝ => xs[j]?.getD 0) := by
  apply measurable_from_list
  intro k
  by_cases fits : j < k
  · simpa only [List.getElem?_ofFn, dif_pos fits, Option.getD_some] using
      (measurable_pi_apply (⟨j, fits⟩ : Fin k) : Measurable (fun x : Fin k → ℝ => x ⟨j, fits⟩))
  · simpa only [List.getElem?_ofFn, dif_neg fits, Option.getD_none] using
      (measurable_const : Measurable fun _ : Fin k → ℝ => (0 : ℝ))

private abbrev CellTail (n : ℕ) := Cell n × List (Cell n)

private def cutPoint (p : CellTail n × ℝ) : UnitPoint := boundedPoint p.1.1.interval p.2

private theorem measurable_cutPoint : Measurable (cutPoint (n := n)) :=
  measurable_boundedPoint.comp ((measurable_cell_interval.comp measurable_fst.fst).prodMk measurable_snd)

private def cutLeftInterval (p : CellTail n × ℝ) : Component :=
  ⟨p.1.1.interval.left, cutPoint p, le_max_left ..⟩

private theorem measurable_cutLeftInterval : Measurable (cutLeftInterval (n := n)) :=
  measurable_component_mk
    (measurable_component_left.comp (measurable_cell_interval.comp measurable_fst.fst))
    measurable_cutPoint (fun _ => le_max_left ..)

private def splitInside (p : CellTail n × ℝ) : Dialogue (Fin n) (ChartSplit n) :=
  readings (cutLeftInterval p) (List.finRange n) fun values =>
    .ret (makeSplit p.1.1 p.1.2 (cutPoint p) (le_max_left ..)
      (max_le p.1.1.interval.order (min_le_right ..)) values)

private theorem borel_splitInside : BorelFamily (splitInside (n := n)) := by
  apply borel_splitReadings measurable_cutLeftInterval
  have frame : Measurable (fun p : (CellTail n × ℝ) × List ℝ =>
      (⟨[], p.1.1.1, p.1.2, p.1.1.2⟩ : ChartBoundaryFrame n)) :=
    measurable_boundary_mk measurable_const measurable_fst.fst.fst measurable_fst.snd measurable_fst.fst.snd
  have values : Measurable (fun p : (CellTail n × ℝ) × List ℝ => fun i : Fin n => p.2[i.val]?.getD 0) :=
    measurable_pi_lambda _ fun i => (measurable_amountLookup i.val).comp measurable_snd
  exact BorelFamily.ret (measurable_boundary_finish.comp (frame.prodMk values))

private def cutSuccess : Answer → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem measurable_cutSuccess : Measurable cutSuccess :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private def splitReply (p : CellTail n) : IntervalRW.Reply → Dialogue (Fin n) (ChartSplit n)
  | .cut (some y) =>
    if h : y ∈ Icc p.1.interval.left.val p.1.interval.right.val then
      let z : UnitPoint := ⟨y, p.1.interval.left.property.1.trans h.1,
        h.2.trans p.1.interval.right.property.2⟩
      readings ⟨p.1.interval.left, z, h.1⟩ (List.finRange n)
        (fun values => .ret (makeSplit p.1 p.2 z h.1 h.2 values))
    else .ret ([], p.1 :: p.2)
  | _ => .ret ([], p.1 :: p.2)

private theorem borel_splitReply : BorelFamily (fun p : CellTail n × Answer => splitReply p.1 p.2.reply) := by
  classical
  let y (p : CellTail n × Answer) := cutReplyCoordinate p.2.reply
  have ym : Measurable y := measurable_cutReplyCoordinate.comp measurable_snd
  let good : Set (CellTail n × Answer) := {p | cutSuccess p.2 = true ∧
    p.1.1.interval.left.val ≤ y p ∧ y p ≤ p.1.1.interval.right.val}
  have compm := measurable_cell_interval.comp
    (measurable_fst.fst : Measurable (fun p : CellTail n × Answer => p.1.1))
  have left := measurable_subtype_coe.comp (measurable_component_left.comp compm)
  have right := measurable_subtype_coe.comp (measurable_component_right.comp compm)
  have hg : MeasurableSet good :=
    (measurableSet_eq_fun (measurable_cutSuccess.comp measurable_snd) measurable_const).inter
      ((measurableSet_le left ym).inter (measurableSet_le ym right))
  have inside : BorelFamily (fun p : CellTail n × Answer => splitInside (p.1, y p)) :=
    borel_splitInside.comp (measurable_fst.prodMk ym)
  have outside : BorelFamily (fun p : CellTail n × Answer =>
      Dialogue.ret (ι := Fin n) (([] : List (Cell n)), p.1.1 :: p.1.2)) :=
    BorelFamily.ret ((measurable_const (a := ([] : List (Cell n)))).prodMk
      (measurable_list_cons.comp measurable_fst))
  have both := BorelFamily.ite hg inside outside
  convert both using 1
  funext p
  rcases p with ⟨⟨c, tail⟩, value | (failed | x)⟩
  · simp [good, cutSuccess, Answer.reply, splitReply]
  · simp [good, cutSuccess, Answer.reply, splitReply]
  · by_cases h : x ∈ Icc c.interval.left.val c.interval.right.val
    · simp only [good, y, cutSuccess, Answer.reply, cutReplyCoordinate, Set.mem_setOf_eq,
        true_and, show (c.interval.left.val ≤ x ∧ x ≤ c.interval.right.val) from h,
        if_true, splitReply, dif_pos h]
      have boundEq : cutPoint ((c, tail), x) = (⟨x, c.interval.left.property.1.trans h.1,
          h.2.trans c.interval.right.property.2⟩ : UnitPoint) := by
        apply Subtype.ext
        change max c.interval.left.val (min x c.interval.right.val) = x
        rw [min_eq_left h.2, max_eq_right h.1]
      unfold splitInside cutLeftInterval
      simp only [boundEq]
    · simp only [good, y, cutSuccess, Answer.reply, cutReplyCoordinate, Set.mem_setOf_eq, true_and,
        show ¬ (c.interval.left.val ≤ x ∧ x ≤ c.interval.right.val) from h,
        if_false, splitReply, dif_neg h]

private def splitInteriorRequest (i : Fin n) (p : CellTail n × ℝ) : Dialogue (Fin n) (ChartSplit n) :=
  .ask (cutAtCell i p.1.1 p.2).query (splitReply p.1)

private theorem borel_splitInteriorRequest (i : Fin n) :
    BorelFamily (splitInteriorRequest (n := n) i) :=
  BorelFamily.ask ((measurable_cutAtCell i).comp (measurable_fst.fst.prodMk measurable_snd))
    (borel_splitReply.comp (measurable_fst.fst.prodMk measurable_snd))

theorem borel_chartSplit (i : Fin n) : BorelFamily (fun p : List (Cell n) × ℝ => split i p.2 p.1) := by
  classical
  apply borel_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, split] using BorelFamily.ret measurable_const
  | succ k ih =>
    let Input := (Fin (k + 1) → Cell n) × ℝ
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have rawTail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have tail := (measurable_list_ofFn k).comp rawTail
    have mass : Measurable (fun p : Input => (p.1 0).mass i) := (measurable_cell_mass i).comp head
    have zero : BorelFamily (fun p : Input => Dialogue.ret (ι := Fin n) (([] : List (Cell n)), List.ofFn p.1)) :=
      BorelFamily.ret ((measurable_const (a := ([] : List (Cell n)))).prodMk
        ((measurable_list_ofFn (k + 1)).comp measurable_fst))
    have recurse : BorelFamily (fun p : Input =>
        split i (p.2 - (p.1 0).mass i) (List.ofFn fun j => p.1 j.succ)) :=
      ih.comp (rawTail.prodMk (measurable_snd.sub mass))
    have prepend : BorelFamily (fun p : Input × ChartSplit n =>
        Dialogue.ret (ι := Fin n) (p.1.1 0 :: p.2.1, p.2.2)) :=
      BorelFamily.ret ((measurable_list_cons.comp ((head.comp measurable_fst).prodMk measurable_snd.fst)).prodMk
        measurable_snd.snd)
    have advance := recurse.bind (f := fun p lr => Dialogue.ret (p.1 0 :: lr.1, lr.2)) prepend
    have inside : BorelFamily (fun p : Input =>
        splitInteriorRequest i ((p.1 0, List.ofFn fun j => p.1 j.succ), p.2)) :=
      (borel_splitInteriorRequest i).comp ((head.prodMk tail).prodMk measurable_snd)
    have next := BorelFamily.ite (S := {p : Input | (p.1 0).mass i ≤ p.2})
      (measurableSet_le mass measurable_snd) advance inside
    have both := BorelFamily.ite (S := {p : Input | p.2 ≤ 0})
      (measurableSet_le measurable_snd measurable_const) zero next
    convert both using 1
    funext p
    by_cases h : p.2 ≤ 0
    · simp only [List.ofFn_succ, split, if_pos h, Set.mem_setOf_eq]
    · by_cases h' : (p.1 0).mass i ≤ p.2
      · simp only [List.ofFn_succ, split, if_neg h, if_pos h', Set.mem_setOf_eq]
      · simp only [List.ofFn_succ, split, if_neg h, if_neg h', Set.mem_setOf_eq]
        rfl

private def arcCoordinates (x : ArcPieces n) : ChartSplit n × ChartSplit n :=
  ((x.startLeft, x.startRight), (x.arc, x.rest))

instance : MeasurableSpace (ArcPieces n) := MeasurableSpace.comap arcCoordinates inferInstance

theorem measurable_arc_startLeft : Measurable (ArcPieces.startLeft : ArcPieces n → List (Cell n)) :=
  (measurable_fst.comp measurable_fst).comp (comap_measurable arcCoordinates)

theorem measurable_arc_startRight : Measurable (ArcPieces.startRight : ArcPieces n → List (Cell n)) :=
  (measurable_snd.comp measurable_fst).comp (comap_measurable arcCoordinates)

theorem measurable_arc_chart : Measurable (ArcPieces.arc : ArcPieces n → List (Cell n)) :=
  (measurable_fst.comp measurable_snd).comp (comap_measurable arcCoordinates)

theorem measurable_arc_rest : Measurable (ArcPieces.rest : ArcPieces n → List (Cell n)) :=
  (measurable_snd.comp measurable_snd).comp (comap_measurable arcCoordinates)

theorem measurable_arcPieces_mk {P : Type*} [MeasurableSpace P]
    {a b : P → List (Cell n)} {l r : P → List (Cell n)}
    (ha : Measurable a) (hb : Measurable b) (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun p => ArcPieces.mk (a p) (b p) (l p) (r p)) :=
  measurable_comap_iff.mpr ((ha.prodMk hb).prodMk (hl.prodMk hr))

theorem borel_circularChartCut (i : Fin n) :
    BorelFamily (fun p : List (Cell n) × (ℝ × ℝ) => circularChartCut i p.2.1 p.2.2 p.1) := by
  let Input := List (Cell n) × (ℝ × ℝ)
  have first : BorelFamily (fun p : Input => split i p.2.1 p.1) :=
    (borel_chartSplit i).comp (measurable_fst.prodMk measurable_snd.fst)
  have rotate : Measurable (fun p : Input × ChartSplit n => p.2.2 ++ p.2.1) :=
    measurable_list_append.comp (measurable_snd.snd.prodMk measurable_snd.fst)
  have second : BorelFamily (fun p : Input × ChartSplit n => split i p.1.2.2 (p.2.2 ++ p.2.1)) :=
    (borel_chartSplit i).comp (rotate.prodMk measurable_fst.snd.snd)
  have combine : BorelFamily (fun p : (Input × ChartSplit n) × ChartSplit n =>
      Dialogue.ret (ι := Fin n) (ArcPieces.mk p.1.2.1 p.1.2.2 p.2.1 p.2.2)) :=
    BorelFamily.ret (measurable_arcPieces_mk measurable_fst.snd.fst measurable_fst.snd.snd
      measurable_snd.fst measurable_snd.snd)
  exact first.bind (second.bind combine)

theorem borel_seededCircularChartCut (i : Fin n) :
    BorelFamily (fun p : List (Cell n) × (UnitPoint × ℝ) =>
      circularChartCut i (p.2.1.val * total i p.1) p.2.2 p.1) :=
  (borel_circularChartCut i).comp (measurable_fst.prodMk
    (((measurable_subtype_coe.comp measurable_snd.fst).mul
      ((measurable_chart_total i).comp measurable_fst)).prodMk measurable_snd.snd))

end
end Cake.Cubic
