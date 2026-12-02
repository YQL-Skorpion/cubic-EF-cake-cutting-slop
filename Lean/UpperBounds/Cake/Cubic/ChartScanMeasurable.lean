import Cake.Cubic.ChartMeasurable
import Cake.Cubic.ScanQueries
import Cake.Cubic.SplitTrialSlices

/-! Borel replay for the ordinary paired scan and recorded repricing. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n m : ℕ}

theorem borel_scanReading (owner observer : Fin n) :
    BorelFamily (fun p : List (Cell n) × ℝ => scanReading owner observer p.1 p.2) := by
  have read : BorelFamily (fun p : (List (Cell n) × ℝ) × ℝ => readPrefix observer p.1.1 p.2) :=
    (borel_chartReadPrefix observer).comp (measurable_fst.fst.prodMk measurable_snd)
  have out : BorelFamily (fun p : ((List (Cell n) × ℝ) × ℝ) × ℝ => Dialogue.ret (ι := Fin n) (p.1.2, p.2)) :=
    BorelFamily.ret (measurable_fst.snd.prodMk measurable_snd)
  exact (borel_chartMark owner).bind (read.bind out)

theorem borel_scanGrid (owner observer : Fin n) :
    BorelFamily (fun p : List (Cell n) × (Fin m → ℝ) => scanGrid owner observer p.1 p.2) :=
  borel_gather m _ (fun j => (borel_scanReading owner observer).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

theorem measurable_recordedCut :
    Measurable (fun p : List (Cell n) × RecordedPrefix n => recordedCut p.1 p.2.1 p.2.2) := by
  classical
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, recordedCut] using measurable_const
  | succ k ih =>
    let Input := (Fin (k + 1) → Cell n) × RecordedPrefix n
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have rawTail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have tail := (measurable_list_ofFn k).comp rawTail
    have coord : Measurable (fun p : Input => p.2.1 - 2) := measurable_snd.fst.sub measurable_const
    have restMass : Measurable (fun p : Input => fun i => p.2.2 i - (p.1 0).mass i) :=
      measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd.snd).sub
        ((measurable_cell_mass i).comp head)
    have recur := ih.comp (rawTail.prodMk (coord.prodMk restMass))
    have later := (measurable_list_cons.comp (head.prodMk recur.fst)).prodMk recur.snd
    have localFrame := measurable_boundary_mk
      (measurable_const (a := ([] : List (Cell n)))) head measurable_snd.fst tail
    have here := measurable_boundary_finish.comp (localFrame.prodMk measurable_snd.snd)
    have branch : MeasurableSet {p : Input | p.2.1 < 2} :=
      measurableSet_lt measurable_snd.fst measurable_const
    have both := @Measurable.ite _ _ _ _ _ _ (fun p : Input => p.2.1 < 2)
      (fun _ => inferInstance) branch here later
    simpa only [List.ofFn_succ, recordedCut, Function.comp_def, ChartBoundaryFrame.finish,
      List.nil_append] using both

theorem borel_priceRetainedPrefixes :
    BorelFamily (fun p : List (Cell n) × List ℝ => priceRetainedPrefixes p.1 p.2) := by
  have flipped : BorelFamily (fun p : List ℝ × List (Cell n) => priceRetainedPrefixes p.2 p.1) := by
    apply borel_from_list_prod
    intro k
    induction k with
    | zero => simpa only [List.ofFn_zero, priceRetainedPrefixes] using BorelFamily.ret measurable_const
    | succ k ih =>
      let Input := (Fin (k + 1) → ℝ) × List (Cell n)
      have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
      have rawTail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
        measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
      have first : BorelFamily (fun p : Input => Dialogue.gather n fun i => readPrefix i p.2 (p.1 0)) :=
        borel_gather n _ fun i => (borel_chartReadPrefix i).comp (measurable_snd.prodMk head)
      have rest : BorelFamily (fun p : Input × (Fin n → ℝ) =>
          priceRetainedPrefixes p.1.2 (List.ofFn fun j => p.1.1 j.succ)) :=
        ih.comp ((rawTail.comp measurable_fst).prodMk measurable_fst.snd)
      have done : BorelFamily (fun p : (Input × (Fin n → ℝ)) × List (RecordedPrefix n) =>
          Dialogue.ret (ι := Fin n) ((p.1.1.1 0, p.1.2) :: p.2)) :=
        BorelFamily.ret (measurable_list_cons.comp
          (((head.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd))
      simpa only [List.ofFn_succ, priceRetainedPrefixes] using first.bind (rest.bind done)
  exact flipped.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_sliceRetained :
    Measurable (fun p : List (Cell n) × List (RecordedPrefix n) => sliceRetained p.1 p.2) := by
  have flipped : Measurable (fun p : List (RecordedPrefix n) × List (Cell n) => sliceRetained p.2 p.1) := by
    apply measurable_from_list_prod
    intro k
    induction k with
    | zero =>
      simpa only [List.ofFn_zero, sliceRetained, Function.comp_def] using
        measurable_list_cons.comp (measurable_snd.prodMk (measurable_const (a := ([] : List (List (Cell n))))))
    | succ k ih =>
      let Input := (Fin (k + 1) → RecordedPrefix n) × List (Cell n)
      have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
      have rawTail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
        measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
      have split := measurable_recordedCut.comp (measurable_snd.prodMk head)
      have rest := ih.comp (rawTail.prodMk split.fst)
      simpa only [List.ofFn_succ, sliceRetained, Function.comp_def] using
        measurable_list_cons.comp (split.snd.prodMk rest)
  exact flipped.comp (measurable_snd.prodMk measurable_fst)

theorem borel_repriceSlices :
    BorelFamily (fun p : List (Cell n) × List ℝ => repriceSlices p.1 p.2) := by
  have done : BorelFamily (fun p : (List (Cell n) × List ℝ) × List (RecordedPrefix n) =>
      Dialogue.ret (ι := Fin n) (sliceRetained p.1.1 p.2)) :=
    BorelFamily.ret (measurable_sliceRetained.comp (measurable_fst.fst.prodMk measurable_snd))
  exact borel_priceRetainedPrefixes.bind done

end
end Cake.Cubic
