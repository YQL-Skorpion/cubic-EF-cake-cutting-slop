import Cake.Cubic.DrainVariableTraining
import Cake.Cubic.DrainCompleteMachine

/-! The arithmetic reserve handoff with a dynamic entering market. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Physical NearCubic.Dialogue Finset Set
open scoped Classical BigOperators
noncomputable section

variable {n t : ℕ}
local instance reserveTags : MeasurableSpace (Finset ℕ) := ⊤

private def recordedCredits (D : DrainTrialInput n) (out : TrainingObservations n t) (h : Fin n) : ℝ :=
  D.baseCredit h + ∑ j, (D.recordedTrainedRow out j).2.1 h

private def recordedPayment (D : DrainTrialInput n) (out : TrainingObservations n t) (h : Fin n) :=
  DrainWholePay.selection D.scale (D.recordedCredits out) (DrainStock.payment D.scale D.groups) h

def recordedBeforeReserve (D : DrainTrialInput n) (out : TrainingObservations n t) : DrainCouponSetup.BeforeReserve n :=
  let awards := fun i => (D.baseAwards i ++
    (List.ofFn fun j => (D.recordedTrainedRow out j).1 i).flatten) ++ (D.recordedPayment out i).1.flatten
  let unpaid := fun i => D.recordedCredits out i - pricedRowValue D.scale i (D.recordedPayment out i).1.flatten
  let threshold := fun i j => (D.recordedTrainedRow out j).2.2.2.1 i
  let unspent := (D.baseCleanup ++ (List.ofFn fun j => (D.recordedTrainedRow out j).2.2.1).flatten) ++
    (List.ofFn fun h => (D.recordedPayment out h).2).flatten
  (⟨D.scale, D.u, awards, unpaid, threshold, unspent⟩,
    D.trainingStock, fun j => (D.recordedTrainedRow out j).2.2.2.2)

set_option maxHeartbeats 1200000 in
theorem recordedBeforeReserve_exact (D : DrainTrialInput n) (out : TrainingObservations n t)
    (pos : ∀ h, 0 < (D.trainingStock h).length) :
    D.recordedBeforeReserve out = D.pureBeforeReserve (D.observedTraining pos out) := by
  have credits : D.recordedCredits out = D.pureCredit (D.observedTraining pos out) := by
    funext i
    simp only [recordedCredits, pureCredit, pureTrainingCredits, recordedTrainedRow_exact D out _ pos]
    rfl
  simp only [recordedBeforeReserve, recordedPayment, credits, recordedTrainedRow_exact D out _ pos]
  rfl

private theorem measurable_recordedCredits (h : Fin n) :
    Measurable (fun p : DrainTrialInput n × TrainingObservations n t => p.1.recordedCredits p.2 h) := by
  apply Measurable.add ((measurable_pi_apply h).comp (measurable_baseCredit.comp measurable_fst))
  apply Finset.measurable_sum
  intro j _
  exact (measurable_pi_apply h).comp (((measurable_pi_apply j).comp measurable_recordedTrainedRow).snd.fst)

private theorem measurable_recordedPayment (h : Fin n) :
    Measurable (fun p : DrainTrialInput n × TrainingObservations n t => p.1.recordedPayment p.2 h) :=
  (measurable_payWholeGroups (fun scale chart => pricedRowValue scale h chart)
    (measurable_pricedRowValue h)).comp
      (((measurable_stockSplit h).snd.comp measurable_fst).prodMk
        ((measurable_scale.comp measurable_fst).prodMk (measurable_recordedCredits h)))

theorem measurable_recordedBeforeReserve :
    Measurable (fun p : DrainTrialInput n × TrainingObservations n t => p.1.recordedBeforeReserve p.2) := by
  let P := DrainTrialInput n × TrainingObservations n t
  have row (h : Fin n) : Measurable (fun p : P => p.1.recordedTrainedRow p.2 h) :=
    (measurable_pi_apply h).comp measurable_recordedTrainedRow
  have scale : Measurable (fun p : P => p.1.scale) := measurable_scale.comp measurable_fst
  have unit : Measurable (fun p : P => p.1.u) := measurable_unit.comp measurable_fst
  have paid (h : Fin n) : Measurable (fun p : P => (p.1.recordedPayment p.2 h).1.flatten) :=
    measurable_list_flatten.comp (measurable_recordedPayment h).fst
  have earned (h : Fin n) : Measurable (fun p : P =>
      (List.ofFn fun j => (p.1.recordedTrainedRow p.2 j).1 h).flatten) :=
    measurable_list_flatten.comp ((measurable_list_ofFn n).comp (measurable_pi_lambda _ fun j =>
      (measurable_pi_apply h).comp (row j).fst))
  have awards : Measurable (fun p : P => fun i => (p.1.baseAwards i ++
      (List.ofFn fun j => (p.1.recordedTrainedRow p.2 j).1 i).flatten) ++ (p.1.recordedPayment p.2 i).1.flatten) := by
    apply measurable_pi_lambda
    intro h
    have base : Measurable (fun p : P => p.1.baseAwards h) :=
      (measurable_pi_apply h).comp (measurable_baseAwards.comp measurable_fst)
    exact measurable_list_append.comp
      ((measurable_list_append.comp (base.prodMk (earned h))).prodMk (paid h))
  have unpaid : Measurable (fun p : P => fun i =>
      p.1.recordedCredits p.2 i - pricedRowValue p.1.scale i (p.1.recordedPayment p.2 i).1.flatten) :=
    measurable_pi_lambda _ fun h => (measurable_recordedCredits h).sub
      ((measurable_pricedRowValue h).comp (scale.prodMk (paid h)))
  have threshold : Measurable (fun p : P => fun i j => (p.1.recordedTrainedRow p.2 j).2.2.2.1 i) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (measurable_pi_apply i).comp (row j).snd.snd.snd.fst
  have unused : Measurable (fun p : P => (p.1.baseCleanup ++
      (List.ofFn fun j => (p.1.recordedTrainedRow p.2 j).2.2.1).flatten) ++
      (List.ofFn fun j => (p.1.recordedPayment p.2 j).2).flatten) := by
    have base : Measurable (fun p : P => p.1.baseCleanup) := measurable_baseCleanup.comp measurable_fst
    have middle : Measurable (fun p : P => (List.ofFn fun j => (p.1.recordedTrainedRow p.2 j).2.2.1).flatten) :=
      measurable_list_flatten.comp ((measurable_list_ofFn n).comp
        (measurable_pi_lambda _ fun j => (row j).snd.snd.fst))
    have last : Measurable (fun p : P => (List.ofFn fun j => (p.1.recordedPayment p.2 j).2).flatten) :=
      measurable_list_flatten.comp ((measurable_list_ofFn n).comp
        (measurable_pi_lambda _ fun j => (measurable_recordedPayment j).snd))
    exact measurable_list_append.comp ((measurable_list_append.comp (base.prodMk middle)).prodMk last)
  have setup := DrainCouponSetup.measurable_mk scale unit awards unpaid threshold unused
  exact setup.prodMk ((measurable_trainingStock.comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun j => (row j).snd.snd.snd.snd))

end
end Cake.Cubic.DrainTrialInput
