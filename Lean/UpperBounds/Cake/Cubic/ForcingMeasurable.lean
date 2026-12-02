import Cake.Cubic.ChartScanMeasurable
import Cake.Cubic.SplitTrialForcing
import Mathlib.MeasureTheory.Function.Floor

/-! Borel replay of the forcing scan, including its input-dependent grid size
and the greedy selection of boundaries for all-row pricing. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n : ℕ}

private def markCoordinates (x : ForcingMark) : ℝ × (ℝ × ℝ) :=
  (x.coordinate, x.ownerValue, x.centerValue)

instance : MeasurableSpace ForcingMark := MeasurableSpace.comap markCoordinates inferInstance

theorem measurable_forcing_coordinate : Measurable ForcingMark.coordinate :=
  measurable_fst.comp (comap_measurable markCoordinates)

theorem measurable_forcing_owner : Measurable ForcingMark.ownerValue :=
  measurable_snd.fst.comp (comap_measurable markCoordinates)

theorem measurable_forcing_center : Measurable ForcingMark.centerValue :=
  measurable_snd.snd.comp (comap_measurable markCoordinates)

theorem measurable_forcing_mark {P : Type*} [MeasurableSpace P] {coord owner center : P → ℝ}
    (hc : Measurable coord) (ho : Measurable owner) (hr : Measurable center) :
    Measurable (fun p => ForcingMark.mk (coord p) (owner p) (center p)) :=
  measurable_comap_iff.mpr (hc.prodMk (ho.prodMk hr))

theorem measurable_list_take_fixed {A : Type*} [MeasurableSpace A] (j : ℕ) :
    Measurable (fun xs : List A => xs.take j) := by
  apply measurable_from_list
  intro k
  induction k generalizing j with
  | zero => simpa only [List.ofFn_zero, List.take_nil] using measurable_const
  | succ k ih =>
    cases j with
    | zero => simpa only [List.take_zero] using measurable_const
    | succ j =>
      have tail : Measurable (fun xs : Fin (k + 1) → A => fun i : Fin k => xs i.succ) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
      simpa only [List.ofFn_succ, List.take_succ_cons, Function.comp_def] using
        measurable_list_cons.comp ((measurable_pi_apply (0 : Fin (k + 1))).prodMk ((ih j).comp tail))

theorem measurable_list_reverse {A : Type*} [MeasurableSpace A] :
    Measurable (List.reverse : List A → List A) := by
  apply measurable_from_list
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, List.reverse_nil] using measurable_const
  | succ k ih =>
    have tail : Measurable (fun xs : Fin (k + 1) → A => fun i : Fin k => xs i.succ) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
    have head : Measurable (fun xs : Fin (k + 1) → A => [xs 0]) :=
      measurable_list_cons.comp ((measurable_pi_apply (0 : Fin (k + 1))).prodMk
      (measurable_const (a := ([] : List A))))
    simpa only [List.ofFn_succ, List.reverse_cons, Function.comp_def] using
      measurable_list_append.comp ((ih.comp tail).prodMk head)

theorem measurable_forcingEnds {P A : Type*} [MeasurableSpace P] [MeasurableSpace A]
    {threshold : P → ℝ} {value : P × A → ℝ} (he : Measurable threshold) (hv : Measurable value) :
    Measurable (fun p : List A × (P × A) => forcingEnds (fun x => value (p.2.1, x))
      (threshold p.2.1) p.2.2 p.1) := by
  classical
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, forcingEnds] using measurable_const
  | succ k ih =>
    let Input := (Fin (k + 1) → A) × (P × A)
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have tail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have reset := measurable_snd.fst.prodMk head
    have accept := measurable_list_cons.comp (head.prodMk (ih.comp (tail.prodMk reset)))
    have pass := ih.comp (tail.prodMk measurable_snd)
    have branch : MeasurableSet {p : Input |
        threshold p.2.1 ≤ value (p.2.1, p.1 0) - value p.2} :=
      measurableSet_le (he.comp measurable_snd.fst) ((hv.comp reset).sub (hv.comp measurable_snd))
    have merge := @Measurable.ite _ _ _ _ _ _
      (fun p : Input => threshold p.2.1 ≤ value (p.2.1, p.1 0) - value p.2)
      (fun _ => inferInstance) branch accept pass
    simpa only [List.ofFn_succ, forcingEnds, Function.comp_def] using merge

theorem borel_natural_index {ι P Y : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace Y]
    {d : ℕ → P → Dialogue ι Y} {index : P → ℕ} (hi : Measurable index)
    (each : ∀ m, BorelFamily (d m)) : BorelFamily (fun p => d (index p) p) := by
  intro s k
  have joined : Measurable (fun p : ℕ × (P × AnswerTape) =>
      ((d p.1 p.2.1).replay p.2.2 s k).observation) :=
    measurable_from_prod_countable_right (fun m => each m s k)
  exact joined.comp ((hi.comp measurable_fst).prodMk measurable_id)

private abbrev ForcingInput (n : ℕ) := (Fin n → ℝ) × List (Cell n)

theorem measurable_forcingGap (owner center : Fin n) :
    Measurable (fun p : ForcingInput n => forcingGap p.1 owner center p.2) := by
  have own := ((measurable_pi_apply owner).comp measurable_fst).mul
    ((measurable_chart_total owner).comp (measurable_snd : Measurable (Prod.snd : ForcingInput n → _)))
  have ctr := ((measurable_pi_apply center).comp measurable_fst).mul
    ((measurable_chart_total center).comp (measurable_snd : Measurable (Prod.snd : ForcingInput n → _)))
  exact (own.sub ctr).div_const _

theorem measurable_forcingStep (owner center : Fin n) :
    Measurable (fun p : ForcingInput n => forcingStep p.1 owner center p.2) :=
  (measurable_forcingGap owner center).div ((measurable_pi_apply owner).comp measurable_fst)

private def fixedTargets (m : ℕ) (owner center : Fin n) (p : ForcingInput n) (j : Fin m) : ℝ :=
  (j.val + 1 : ℝ) * forcingStep p.1 owner center p.2

private theorem measurable_fixedTargets (m : ℕ) (owner center : Fin n) :
    Measurable (fixedTargets m owner center) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (measurable_forcingStep owner center)

private def fixedMarks (m : ℕ) (owner center : Fin n) (p : ForcingInput n) (grid : Fin m → ℝ × ℝ) :
    List ForcingMark :=
  List.ofFn (fun j => ⟨(grid j).1, fixedTargets m owner center p j, (grid j).2⟩) ++
    [⟨chartEnd p.2, total owner p.2, total center p.2⟩]

private theorem measurable_fixedMarks (m : ℕ) (owner center : Fin n) :
    Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) => fixedMarks m owner center p.1 p.2) := by
  have interior : Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) =>
      fun j => ForcingMark.mk (p.2 j).1 (fixedTargets m owner center p.1 j) (p.2 j).2) := by
    apply measurable_pi_lambda
    intro j
    have pair := (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ForcingInput n × (Fin m → ℝ × ℝ) → _))
    have target : Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) => fixedTargets m owner center p.1 j) :=
      (measurable_pi_apply j).comp ((measurable_fixedTargets m owner center).comp measurable_fst)
    exact measurable_forcing_mark pair.fst target pair.snd
  have chart : Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) => p.1.2) := measurable_fst.snd
  have endCoord : Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) => chartEnd p.1.2) :=
    (measurable_of_countable (fun k : ℕ => (2 : ℝ) * k)).comp (measurable_list_length.comp chart)
  have last := measurable_forcing_mark endCoord ((measurable_chart_total owner).comp chart)
    ((measurable_chart_total center).comp chart)
  exact measurable_list_append.comp (((measurable_list_ofFn m).comp interior).prodMk
    (measurable_list_cons.comp (last.prodMk (measurable_const (a := ([] : List ForcingMark))))))

private def fixedSelection (m : ℕ) (owner center : Fin n) (p : ForcingInput n) (grid : Fin m → ℝ × ℝ) : List ℝ :=
  ((forcingEnds (signedPrefix (p.1 owner) (p.1 center)) (forcingGap p.1 owner center p.2)
    startForcingMark (fixedMarks m owner center p grid)).take n).reverse.map ForcingMark.coordinate

private theorem measurable_fixedSelection (m : ℕ) (owner center : Fin n) :
    Measurable (fun p : ForcingInput n × (Fin m → ℝ × ℝ) => fixedSelection m owner center p.1 p.2) := by
  have own : Measurable (fun p : ForcingInput n × ForcingMark => p.1.1 owner) :=
    (measurable_pi_apply owner).comp measurable_fst.fst
  have ctr : Measurable (fun p : ForcingInput n × ForcingMark => p.1.1 center) :=
    (measurable_pi_apply center).comp measurable_fst.fst
  have signed : Measurable (fun p : ForcingInput n × ForcingMark =>
      signedPrefix (p.1.1 owner) (p.1.1 center) p.2) :=
    (own.mul (measurable_forcing_owner.comp measurable_snd)).sub
      (ctr.mul (measurable_forcing_center.comp measurable_snd))
  have picks := (measurable_forcingEnds (measurable_forcingGap owner center) signed).comp
    ((measurable_fixedMarks m owner center).prodMk (measurable_fst.prodMk (measurable_const (a := startForcingMark))))
  exact (measurable_list_map measurable_forcing_coordinate).comp
    (measurable_list_reverse.comp ((measurable_list_take_fixed n).comp picks))

private def fixedForcingDialogue (m : ℕ) (owner center : Fin n) (p : ForcingInput n) :
    Dialogue (Fin n) (List (List (Cell n))) :=
  (scanGrid owner center p.2 (fixedTargets m owner center p)).bind fun grid =>
    repriceSlices p.2 (fixedSelection m owner center p grid)

private theorem borel_fixedForcingDialogue (m : ℕ) (owner center : Fin n) :
    BorelFamily (fixedForcingDialogue m owner center) := by
  have scan : BorelFamily (fun p : ForcingInput n => scanGrid owner center p.2 (fixedTargets m owner center p)) :=
    (borel_scanGrid owner center).comp (measurable_snd.prodMk (measurable_fixedTargets m owner center))
  have price : BorelFamily (fun p : ForcingInput n × (Fin m → ℝ × ℝ) =>
      repriceSlices p.1.2 (fixedSelection m owner center p.1 p.2)) :=
    borel_repriceSlices.comp (measurable_fst.snd.prodMk (measurable_fixedSelection m owner center))
  exact scan.bind price

theorem borel_forcingPiecesDialogue (owner center : Fin n) :
    BorelFamily (fun p : (Fin n → ℝ) × List (Cell n) => forcingPiecesDialogue p.1 owner center p.2) := by
  have gridSize : Measurable (fun p : ForcingInput n => scanMarks (total owner p.2) (forcingStep p.1 owner center p.2)) :=
    (measurable_of_countable (fun k : ℕ => k - 1)).comp
      (Nat.measurable_ceil.comp (((measurable_chart_total owner).comp measurable_snd).div
        (measurable_forcingStep owner center)))
  exact borel_natural_index gridSize (fun m => borel_fixedForcingDialogue m owner center)

end
end Cake.Cubic
