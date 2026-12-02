import Cake.Cubic.MeasuredMachineFamily

/-! A parameter chosen at the end of a measured first stage is carried
with the next stage. Specialization exposes the usual sequential
machine, so its fresh-suffix execution and charge rules apply directly. -/

namespace Cake.Cubic.TranscriptMachine.Family

open MeasureTheory
noncomputable section

variable {I P Q S T : Type*} [MeasurableSpace I] [MeasurableSpace P] [MeasurableSpace Q]
  [MeasurableSpace S] [MeasurableSpace T]

def carryParams (G : Family I Q T) (starter : P → Q) (measured : Measurable starter) : Family I P (Q × T) where
  start p := (starter p,G.start (starter p))
  startMeasurable := measured.prodMk (G.startMeasurable.comp measured)
  action p := G.action p.2
  actionMeasurable := G.actionMeasurable.comp measurable_snd
  update p := (p.1.2.1,G.update (p.1.2,p.2))
  updateMeasurable := measurable_fst.snd.fst.prodMk
    (G.updateMeasurable.comp (measurable_fst.snd.prodMk measurable_snd))
  output p := G.output p.2

theorem specialize_carryParams (G : Family I Q T) (starter : P → Q) (measured : Measurable starter) (p : P) :
    (G.carryParams starter measured).specialize p = G.machine (starter p) := rfl

def thenWithParams (F : Family I P S) (G : Family I Q T) (pick : P × S → Q) (measured : Measurable pick) :
    Family I P (S ⊕ (Q × T)) :=
  F.thenFamily (G.carryParams (fun p => pick (p,F.start p)) (measured.comp (measurable_id.prodMk F.startMeasurable)))
    (fun p => (pick p,G.start (pick p))) (measured.prodMk (G.startMeasurable.comp measured))

theorem specialize_thenWithParams (F : Family I P S) (G : Family I Q T) (pick : P × S → Q)
    (measured : Measurable pick) (p : P) :
    (F.thenWithParams G pick measured).specialize p =
      (F.specialize p).thenMachine (G.machine (pick (p,F.start p)))
        (fun s => (pick (p,s),G.start (pick (p,s))))
        ((measured.prodMk (G.startMeasurable.comp measured)).comp
          ((measurable_const (a := p)).prodMk measurable_id)) := by
  unfold thenWithParams
  rw [specialize_thenFamily,specialize_carryParams]

end
end Cake.Cubic.TranscriptMachine.Family
