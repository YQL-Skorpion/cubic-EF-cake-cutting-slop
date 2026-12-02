import Cake.Cubic.HistoryFirstStop
import Cake.Cubic.CompactThroughCouponExecution
import Cake.Cubic.CompactThroughCouponProbability

/-! Recover the physical training ledger from the public transcript
after its private state is replaced by the coupon checkpoint. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q m cap : ℕ} [NeZero n] {v : Fin n → Valuation}
variable (H : ChartTable n (Fin q)) (S : CompactStock H) (fallback : Fin q) (rounds : ℕ)

abbrev compactTrainingPhase :=
  compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)

def compactTrainingFromHistory (h : History) : CompactTrainingLedger n q m :=
  let M := compactTrainingPhase (m := m) H S fallback rounds
  compactTrainingSequenceRead H.cells fallback S.physicalScale rounds (List.finRange n)
    (M.decode (M.compile.firstStopPrefix (compactCenterHorizon n m * n) h))

theorem measurable_compactTrainingFromHistory : Measurable (compactTrainingFromHistory (m := m) H S fallback rounds) :=
  let M := compactTrainingPhase (m := m) H S fallback rounds
  (measurable_compactTrainingSequenceRead H.cells fallback S.physicalScale rounds (List.finRange n)).comp
    (M.decode_measurable.comp (M.compile.measurable_firstStopPrefix _))

set_option maxHeartbeats 2600000 in
theorem compactTrainingFromHistory_of_stop (irregular : List (PricedGroup n)) (pivot : Fin n) (B : ℕ)
    (π : ReplyPolicy v) (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g)) (j : ℕ)
    (stop : let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
      W.compile.stopped π tape j) :
    let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
    compactTrainingFromHistory (m := m) H S fallback rounds (W.compile.state π tape j) =
      compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape := by
  let M := compactTrainingPhase (m := m) H S fallback rounds
  let N := compactCouponSequence (q := q) (cap := cap) B (List.finRange n) (none : CompactCouponCheckpoint n q)
  let transfer := compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  let measured := measurable_compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  let W := M.thenMachine N transfer measured
  have initialStop : M.compile.stopped π tape (compactCenterHorizon n m * n) := by
    simpa only [List.length_finRange] using compactTrainingSequence_stopped H.cells fallback S.physicalScale rounds
      (List.finRange n) (compactInitialLedger (m := m) H S) π tape sound H.cell_nonneg
  obtain ⟨k,within,first⟩ := M.compile.some_first_stop π tape initialStop
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  have reached : k ≤ j := by
    by_contra missed
    have pending : ∀ l ≤ j, ¬ M.compile.stopped π tape l := fun l le => atFirst.2 l (by omega)
    have command := M.thenMachine_before_command N transfer measured π tape j pending
    exact pending j le_rfl (command.symm.trans stop)
  have exactPrefix := firstStopPrefix_thenMachine M N transfer measured π tape within reached first
  change compactTrainingFromHistory H S fallback rounds (W.compile.state π tape j) = _
  unfold compactTrainingFromHistory
  dsimp only
  change compactTrainingSequenceRead H.cells fallback S.physicalScale rounds (List.finRange n)
    (M.decode (M.compile.firstStopPrefix _ (W.compile.state π tape j))) = _
  rw [exactPrefix, ← M.compile.state_freeze π tape within atFirst.1]
  unfold compactPhysicalTrainingLedger compactTrainingObservation
  simp only [List.length_finRange]
  rfl

end
end Cake.Cubic
