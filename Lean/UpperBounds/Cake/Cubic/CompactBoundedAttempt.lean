import Cake.Cubic.CompactIrregularFamily
import Cake.Cubic.CompactAttemptExit
import Cake.Cubic.FamilyMeasuredHandoff
import Cake.Cubic.ReadoutRetry
import Cake.Cubic.CompactThroughCouponRecorded
import Cake.Cubic.CompactAttemptCharge

/-! A compact bounded attempt first refines the irregular chart, then
runs the measured training and coupon stages, then the optional compact
equalizer. A large buffer fraction bypasses equalization and accepts the
recorded packet directly. A failed coupon or equalization yields none. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q : ℕ} [NeZero n]


namespace TranscriptMachine.Family

variable {I P Q S T : Type*} [MeasurableSpace I] [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace S] [MeasurableSpace T]

def rightReadout (G : Family I Q T) (pick : P × S → Q) (z : P × (S ⊕ (Q × T))) : Q × T :=
  z.2.elim (fun s => (pick (z.1,s),G.start (pick (z.1,s)))) id

theorem measurable_rightReadout (G : Family I Q T) {pick : P × S → Q} (measured : Measurable pick) :
    Measurable (G.rightReadout pick) := by
  let split := MeasurableEquiv.prodSumDistrib P S (Q × T)
  have observed := ((measured.prodMk (G.startMeasurable.comp measured)).sumElim measurable_snd).comp split.measurable
  convert observed using 1
  funext p
  rcases p with ⟨_,_|_⟩ <;> rfl

end TranscriptMachine.Family

variable {QState : Type*} [MeasurableSpace QState]

abbrev CompactAttemptState (n q cap : ℕ) (QState : Type*) :=
  CompactIrregularState ⊕ (CompactRecordedInput n q × (QState ⊕ (CompactCouponCheckpoint n q × CompactFreshState n cap)))

def compactBoundedAttempt (ref : Fin n) (cap stepsPred : ℕ)
    (coupons : Family (Fin n) (CompactRecordedInput n q) QState)
    (readCoupons : CompactRecordedInput n q × QState → CompactCouponCheckpoint n q) (measured : Measurable readCoupons) :
    ReadoutTrial (I := Fin n) (P := ChartTable n (Fin q)) (S := CompactAttemptState n q cap QState)
      (X := CompactExitBalanced n q) := by
  let exit := compactAttemptEqualizer (q := q) ref cap
  let trainAndExit := coupons.thenWithParams exit readCoupons measured
  exact {
    controller := compactIrregularFamily.thenWithParams trainAndExit compactIrregularHandoff measurable_compactIrregularHandoff
    readout := compactAttemptEqualized ref cap ∘ exit.rightReadout readCoupons ∘ trainAndExit.rightReadout compactIrregularHandoff
    measurable_readout := (measurable_compactAttemptEqualized ref cap).comp
      ((exit.measurable_rightReadout measured).comp (trainAndExit.measurable_rightReadout measurable_compactIrregularHandoff))
    stepsPred := stepsPred }

abbrev CompactRecordedCouponState (n m : ℕ) :=
  CompactSequenceState n (CompactParameters.parentCount n) m (List.finRange n) ⊕
    CompactCouponSequenceState n (CompactParameters.parentCount n) (CompactParameters.proposalCount n) (List.finRange n)

def compactRecordedFallback (hn : 2 ≤ n) : Fin (CompactParameters.parentCount n) :=
  ⟨0,(CompactParameters.size_bounds hn).2.1⟩

def compactRecordedCouponFamily (hn : 2 ≤ n) (ref : Fin n) (m : ℕ) :
    Family (Fin n) (CompactRecordedInput n (CompactParameters.parentCount n)) (CompactRecordedCouponState n m) :=
  compactRecordedThroughCouponFamily (m := m) (cap := CompactParameters.proposalCount n)
    (compactRecordedFallback hn) ref CompactParameters.rounds CompactParameters.touched (List.finRange n) (List.finRange n)

def compactRecordedCouponRead (hn : 2 ≤ n) (ref : Fin n) (m : ℕ) :
    CompactRecordedInput n (CompactParameters.parentCount n) × CompactRecordedCouponState n m →
      CompactCouponCheckpoint n (CompactParameters.parentCount n) :=
  compactRecordedThroughCouponRead (m := m) (cap := CompactParameters.proposalCount n)
    (compactRecordedFallback hn) ref CompactParameters.rounds CompactParameters.touched (List.finRange n) (List.finRange n)

theorem measurable_compactRecordedCouponRead (hn : 2 ≤ n) (ref : Fin n) (m : ℕ) :
    Measurable (compactRecordedCouponRead hn ref m) :=
  measurable_compactRecordedThroughCouponRead (m := m) (cap := CompactParameters.proposalCount n)
    (compactRecordedFallback hn) ref CompactParameters.rounds CompactParameters.touched (List.finRange n) (List.finRange n)

abbrev CompactRecordedAttemptState (n m : ℕ) :=
  CompactAttemptState n (CompactParameters.parentCount n) (CompactParameters.proposalCount n) (CompactRecordedCouponState n m)

def compactRecordedAttempt (hn : 2 ≤ n) (ref : Fin n) (m : ℕ) :
    ReadoutTrial (I := Fin n) (P := ChartTable n (Fin (CompactParameters.parentCount n)))
      (S := CompactRecordedAttemptState n m) (X := CompactExitBalanced n (CompactParameters.parentCount n)) :=
  compactBoundedAttempt ref (CompactParameters.proposalCount n) (compactAttemptStepsPred n m)
    (compactRecordedCouponFamily hn ref m) (compactRecordedCouponRead hn ref m)
    (measurable_compactRecordedCouponRead hn ref m)


end
end Cake.Cubic
