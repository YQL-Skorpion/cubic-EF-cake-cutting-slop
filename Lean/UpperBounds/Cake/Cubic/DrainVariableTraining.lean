import Cake.Cubic.DrainEntryMeasurable
import Cake.Cubic.DrainTrialSetupBorel
import Cake.Cubic.DrainTrialSetupFixed
import Cake.Cubic.DrainTrainingMachine

/-! The training readout as a numeric function on a changing market.
Each finite stock length is dispatched separately. This makes the
reserve handoff measurable even when the market depends on prior replies. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Physical Set Finset
open scoped Classical BigOperators
noncomputable section

variable {n t : ℕ}

local instance variableTags : MeasurableSpace (Finset ℕ) := ⊤
local instance localFinTags (l : ℕ) : MeasurableSpace (Finset (Fin l)) := ⊤

theorem measurable_scale : Measurable (scale : DrainTrialInput n → Fin n → ℝ) :=
  measurable_fst.comp measurable_fields

theorem measurable_unit : Measurable (u : DrainTrialInput n → ℝ) :=
  measurable_snd.fst.comp measurable_fields

theorem measurable_groups : Measurable (groups : DrainTrialInput n → Fin n → List (PricedGroup n)) :=
  measurable_snd.snd.fst.comp measurable_fields

theorem measurable_baseAwards : Measurable (baseAwards : DrainTrialInput n → Fin n → PricedGroup n) :=
  measurable_snd.snd.snd.fst.comp measurable_fields

theorem measurable_baseCredit : Measurable (baseCredit : DrainTrialInput n → Fin n → ℝ) :=
  measurable_snd.snd.snd.snd.fst.comp measurable_fields

theorem measurable_baseCleanup : Measurable (baseCleanup : DrainTrialInput n → List (PricedGroup n)) :=
  measurable_snd.snd.snd.snd.snd.snd.comp measurable_fields

theorem measurable_stockSplit (h : Fin n) :
    Measurable (fun D : DrainTrialInput n => DrainStock.split D.scale D.groups h) :=
  (measurable_reserveWholeGroups (fun scale chart => pricedRowValue scale h chart)
    (measurable_pricedRowValue h)).comp (((measurable_pi_apply h).comp measurable_groups).prodMk
      (measurable_scale.prodMk measurable_const))

theorem measurable_trainingStock : Measurable (trainingStock : DrainTrialInput n → DrainStockChart n) :=
  measurable_pi_lambda _ fun h => (measurable_stockSplit h).fst

abbrev TrainingObservations (n t : ℕ) := Fin n → Fin t → IndexedSample n

private def rowTable (stock : List (PricedGroup n)) (nonempty : 0 < stock.length)
    (out : Fin t → IndexedSample n) : TrainingFeatureTable (Fin t) (Fin stock.length) n where
  group j := if fits : (out j).1 < stock.length then ⟨(out j).1,fits⟩ else ⟨0,nonempty⟩
  stock := stock.get
  left j := (out j).2.pieces.1
  right j := (out j).2.pieces.2
  mark j := (out j).2.point

abbrev TrainedRow (n : ℕ) :=
  (Fin n → PricedGroup n) × (Fin n → ℝ) × List (PricedGroup n) × (Fin n → ℝ) × Finset ℕ

private def trainedRowFromTable (h : Fin n) {l : ℕ} (T : TrainingFeatureTable (Fin t) (Fin l) n)
    (scale : Fin n → ℝ) (u : ℝ) : TrainedRow n :=
  (T.pureMenuChart Finset.univ scale h Finset.univ,
   T.pureCredits Finset.univ scale h u Finset.univ,
   T.pureMenuCleanup Finset.univ scale h Finset.univ,
   T.pureThreshold Finset.univ scale h Finset.univ,
   (T.pureRemaining Finset.univ scale h Finset.univ).image Fin.val)

set_option maxHeartbeats 900000 in
private theorem measurable_trainedRowFromTable (h : Fin n) (l : ℕ) :
    Measurable (fun d : TrainingFeatureTable (Fin t) (Fin l) n × ((Fin n → ℝ) × ℝ) =>
      trainedRowFromTable h d.1 d.2.1 d.2.2) := by
  let X := TrainingFeatureTable (Fin t) (Fin l) n × ((Fin n → ℝ) × ℝ)
  have sh : Measurable (fun p : X => (p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have A : Measurable (fun d : X => d.1.pureMenuChart Finset.univ d.2.1 h Finset.univ) := by
    apply measurable_pi_lambda
    intro i
    have source := TrainingFeatureTable.measurable_pureMenuChart
      (n := n) (A := Fin t) (G := Fin l) Finset.univ Finset.univ h i
    change Measurable ((fun p : TrainingFeatureTable (Fin t) (Fin l) n × (Fin n → ℝ) =>
      p.1.pureMenuChart Finset.univ p.2 h Finset.univ i) ∘ (fun p : X => (p.1,p.2.1)))
    exact source.comp sh
  have B : Measurable (fun d : X => d.1.pureCredits Finset.univ d.2.1 h d.2.2 Finset.univ) :=
    measurable_pi_lambda _ fun i => TrainingFeatureTable.measurable_pureCredits
      (n := n) (A := Fin t) (G := Fin l) Finset.univ Finset.univ h i
  have C : Measurable (fun d : X => d.1.pureMenuCleanup Finset.univ d.2.1 h Finset.univ) := by
    change Measurable ((fun p : TrainingFeatureTable (Fin t) (Fin l) n × (Fin n → ℝ) =>
      p.1.pureMenuCleanup Finset.univ p.2 h Finset.univ) ∘ (fun p : X => (p.1,p.2.1)))
    exact (TrainingFeatureTable.measurable_pureMenuCleanup (n := n) (A := Fin t) (G := Fin l)
      Finset.univ Finset.univ h).comp sh
  have E : Measurable (fun d : X => d.1.pureThreshold Finset.univ d.2.1 h Finset.univ) := by
    apply measurable_pi_lambda
    intro i
    change Measurable ((fun p : TrainingFeatureTable (Fin t) (Fin l) n × (Fin n → ℝ) =>
      p.1.pureThreshold Finset.univ p.2 h Finset.univ i) ∘ (fun p : X => (p.1,p.2.1)))
    exact (TrainingFeatureTable.measurable_pureThreshold
      (n := n) (A := Fin t) (G := Fin l) Finset.univ Finset.univ h i).comp sh
  have G : Measurable (fun d : X =>
      (d.1.pureRemaining Finset.univ d.2.1 h Finset.univ).image Fin.val) := by
    let tableRead (p : TrainingFeatureTable (Fin t) (Fin l) n × (Fin n → ℝ)) :=
      p.1.pureRemaining Finset.univ p.2 h Finset.univ
    have m : Measurable tableRead :=
      TrainingFeatureTable.measurable_pureRemaining Finset.univ Finset.univ h
    change Measurable ((fun x : Finset (Fin l) => x.image Fin.val) ∘
      (tableRead ∘ (fun p : X => (p.1,p.2.1))))
    exact (measurable_of_finite (fun x : Finset (Fin l) => x.image Fin.val)).comp (m.comp sh)
  change Measurable (fun d : X => (d.1.pureMenuChart Finset.univ d.2.1 h Finset.univ,
    d.1.pureCredits Finset.univ d.2.1 h d.2.2 Finset.univ,
    d.1.pureMenuCleanup Finset.univ d.2.1 h Finset.univ,
    d.1.pureThreshold Finset.univ d.2.1 h Finset.univ,
    (d.1.pureRemaining Finset.univ d.2.1 h Finset.univ).image Fin.val))
  exact A.prodMk (B.prodMk (C.prodMk (E.prodMk G)))

private def trainedRow (h : Fin n) (stock : List (PricedGroup n)) (out : Fin t → IndexedSample n)
    (scale : Fin n → ℝ) (u : ℝ) : TrainedRow n :=
  if nonempty : 0 < stock.length then trainedRowFromTable h (rowTable stock nonempty out) scale u
  else (fun _ => [], fun _ => 0, [], fun _ => 0, ∅)

private def fixedRow (l : ℕ) (positive : 0 < l) (stock : Fin l → PricedGroup n)
    (out : Fin t → IndexedSample n) : TrainingFeatureTable (Fin t) (Fin l) n where
  group j := if fits : (out j).1 < l then ⟨(out j).1,fits⟩ else ⟨0,positive⟩
  stock := stock
  left j := (out j).2.pieces.1
  right j := (out j).2.pieces.2
  mark j := (out j).2.point

private theorem measurable_fixedRow (l : ℕ) (positive : 0 < l) :
    Measurable (fun p : (Fin l → PricedGroup n) × (Fin t → IndexedSample n) =>
      fixedRow l positive p.1 p.2) := by
  have sample (j : Fin t) : Measurable (fun p : (Fin l → PricedGroup n) × (Fin t → IndexedSample n) =>
      p.2 j) := (measurable_pi_apply j).comp measurable_snd
  apply TrainingFeatureTable.measurable_mk
  · exact measurable_pi_lambda _ fun j =>
      (measurable_of_countable (fun tag : ℕ => if fits : tag < l then (⟨tag,fits⟩ : Fin l)
        else ⟨0,positive⟩)).comp (sample j).fst
  · exact measurable_fst
  · exact measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (sample j).snd).fst
  · exact measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (sample j).snd).snd
  · exact measurable_pi_lambda _ fun j => measurable_sample_point.comp (sample j).snd

private theorem rowOfFn (l : ℕ) (positive : 0 < l) (stock : Fin l → PricedGroup n)
    (out : Fin t → IndexedSample n) (h : Fin n) (scale : Fin n → ℝ) (u : ℝ) :
    trainedRow h (List.ofFn stock) out scale u = trainedRowFromTable h (fixedRow l positive stock out) scale u := by
  have transport (xs : List (PricedGroup n)) (k : ℕ) (length : xs.length = k) (pos : 0 < k) :
      trainedRow h xs out scale u =
        trainedRowFromTable h (fixedRow k pos (fun j => xs.get (j.cast length.symm)) out) scale u := by
    subst k
    unfold trainedRow
    rw [dif_pos pos]
    rfl
  have read : (fun j : Fin l => (List.ofFn stock).get (j.cast (List.length_ofFn (f := stock)).symm)) =
      stock := by
    funext j
    simp [List.get_eq_getElem]
  rw [transport (List.ofFn stock) l List.length_ofFn positive, read]

theorem measurable_trainedRow (h : Fin n) :
    Measurable (fun d : List (PricedGroup n) × (Fin t → IndexedSample n) × (Fin n → ℝ) × ℝ =>
      trainedRow h d.1 d.2.1 d.2.2.1 d.2.2.2) := by
  apply measurable_from_list_prod
  intro l
  cases l with
  | zero =>
    simpa [List.ofFn_zero, trainedRow] using
      (measurable_const : Measurable (fun _ : (Fin 0 → PricedGroup n) × _ =>
        ((fun _ => [], fun _ => 0, [], fun _ => 0, ∅) : TrainedRow n)))
  | succ l =>
    have hm := (measurable_trainedRowFromTable (n := n) (t := t) h (l+1)).comp
      (((measurable_fixedRow (n := n) (t := t) (l+1) (Nat.succ_pos l)).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    convert hm using 1
    funext d
    exact rowOfFn (l+1) (Nat.succ_pos l) d.1 d.2.1 h d.2.2.1 d.2.2.2

def recordedTrainedRow (D : DrainTrialInput n) (out : TrainingObservations n t) (h : Fin n) :
    TrainedRow n :=
  trainedRow h (D.trainingStock h) (out h) D.scale D.u

theorem measurable_recordedTrainedRow :
    Measurable (fun p : DrainTrialInput n × TrainingObservations n t => recordedTrainedRow p.1 p.2) := by
  apply measurable_pi_lambda
  intro h
  let P := DrainTrialInput n × TrainingObservations n t
  have stock : Measurable (fun p : P => p.1.trainingStock h) :=
    ((measurable_pi_apply h).comp measurable_trainingStock).comp measurable_fst
  have out : Measurable (fun p : P => p.2 h) := (measurable_pi_apply h).comp measurable_snd
  have scale : Measurable (fun p : P => p.1.scale) := measurable_scale.comp measurable_fst
  have unit : Measurable (fun p : P => p.1.u) := measurable_unit.comp measurable_fst
  exact (measurable_trainedRow h).comp (stock.prodMk (out.prodMk (scale.prodMk unit)))

theorem recordedTrainedRow_exact (D : DrainTrialInput n) (out : TrainingObservations n t) (h : Fin n)
    (pos : ∀ h, 0 < (D.trainingStock h).length) :
    let S := D.observedTraining pos out
    D.recordedTrainedRow out h =
      ((S.table h).pureMenuChart Finset.univ D.scale h Finset.univ,
       (S.table h).pureCredits Finset.univ D.scale h D.u Finset.univ,
       (S.table h).pureMenuCleanup Finset.univ D.scale h Finset.univ,
       (S.table h).pureThreshold Finset.univ D.scale h Finset.univ,
       ((S.table h).pureRemaining Finset.univ D.scale h Finset.univ).image Fin.val) := by
  unfold recordedTrainedRow trainedRow
  rw [dif_pos (pos h)]
  rfl

end
end Cake.Cubic.DrainTrialInput
