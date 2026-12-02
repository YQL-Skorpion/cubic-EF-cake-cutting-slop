import Cake.Cubic.CompactTrainingPooled
import Cake.Cubic.CompactTrainingLedger
import Cake.Cubic.CompactTrainingProbability
import Cake.Cubic.CompactTrainingScaledMass

/-! The actual staged observations satisfy the original physical compact
menu's eligibility snapshots and learned-mass guarantee. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {n q m : ℕ} [NeZero n] {v : Fin n → Valuation}

namespace CompactLedgerRun

set_option maxHeartbeats 2000000 in
theorem pooled_contract (H : ChartTable n (Fin q)) (scale : Fin n → ℝ) (rounds : ℕ)
    (observed : CompactSamples n q m) (initial : Finset (Fin q)) (u : ℝ) (hu : 0 ≤ u)
    (bounds : ∀ j i g f, f ∈ (compactTrainingTable H observed).compactOffers compactCenterSamples initial j g →
      0 ≤ (compactTrainingTable H observed).featureValue scale i f ∧
        (compactTrainingTable H observed).featureValue scale i f ≤ u)
    {centers : List (Fin n)} {input finish : CompactTrainingLedger n q m}
    (run : CompactLedgerRun H.cells scale rounds centers input finish)
    (subset : input.1 ⊆ initial) (read : ∀ r ∈ finish.2, observed r.1 = r.2.2) :
    let choose := CompactCenters.choose ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds hu bounds centers input.1
    choose.remaining = finish.1 ∧
      ∀ c ∈ choose.snapshots, (c.center,c.entering,observed c.center) ∈ finish.2 := by
  induction run with
  | done input => exact ⟨rfl, by simp [CompactCenters.snapshots, CompactCenters.choose]⟩
  | next h rest input finish sample step ih =>
    have isRecorded : (h,input.1,sample) ∈ finish.2 := step.keeps _ List.mem_cons_self
    have sampleEq : observed h = sample := read _ isRecorded
    let C := CompactTraining.choose ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial h)
      h u rounds input.1 hu (bounds h)
    have eq : C.remaining = compactNextEligible H.cells scale h rounds input.1 sample := by
      exact (compactPooled_remaining H scale h observed initial input.1 subset u hu rounds bounds).trans
        (congrArg (compactNextEligible H.cells scale h rounds input.1) sampleEq)
    have contract := ih (eq ▸ (C.remaining_subset.trans subset)) read
    let pooledEnd (live : Finset (Fin q)) := CompactCenters.choose ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds hu bounds rest live
    change (pooledEnd (compactNextEligible H.cells scale h rounds input.1 sample)).remaining = finish.1 ∧
      (∀ c ∈ (pooledEnd (compactNextEligible H.cells scale h rounds input.1 sample)).snapshots,
        (c.center,c.entering,observed c.center) ∈ finish.2) at contract
    dsimp only [CompactCenters.choose, CompactCenters.remaining, CompactCenters.snapshots]
    change (pooledEnd C.remaining).remaining = finish.1 ∧
      (∀ c ∈ ⟨h,input.1,C⟩ :: (pooledEnd C.remaining).snapshots, (c.center,c.entering,observed c.center) ∈ finish.2)
    refine ⟨eq.symm ▸ contract.1,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hs
    · simpa only [sampleEq] using isRecorded
    · exact contract.2 _ (eq ▸ hs)

end CompactLedgerRun

variable (H : ChartTable n (Fin q)) (S : CompactStock H) (fallback : Fin q) (rounds : ℕ)
  (π : ReplyPolicy v) (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g))

abbrev compactInitialLedger : CompactTrainingLedger n q m := (S.eligibleParents,[])

def compactPhysicalTrainingLedger : CompactTrainingLedger n q m :=
  compactTrainingObservation H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger H S) π tape

def compactPhysicalSamples : CompactSamples n q m :=
  readCompactLedger fallback (compactPhysicalTrainingLedger H S fallback rounds π tape).2

omit [NeZero n] in
theorem measurable_compactPhysicalSamples : Measurable (compactPhysicalSamples (m := m) H S fallback rounds π) :=
  (measurable_readCompactLedger fallback).comp
    (measurable_compactTrainingObservation H.cells fallback S.physicalScale rounds (List.finRange n)
      (compactInitialLedger H S) π).snd

omit [NeZero n] in
include sound in
private theorem physical_record_contract :
    let ledger := compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape
    ledger.2.map Prod.fst = (List.finRange n).reverse ∧
      ∀ r ∈ ledger.2, (groupedFeatureTable H.cells r.2.2).Valid v := by
  simpa only [compactPhysicalTrainingLedger, compactInitialLedger, List.map_nil, List.append_nil] using
    compactTrainingObservation_records H.cells fallback S.physicalScale rounds (List.finRange n)
      (compactInitialLedger (m := m) H S) π tape sound H.cell_nonneg (by simp)

include sound in
theorem compactPhysicalSamples_valid : (compactTrainingTable H (compactPhysicalSamples (m := m) H S fallback rounds π tape)).Valid v := by
  let ledger := compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape
  have stored := physical_record_contract (m := m) H S fallback rounds π tape sound
  have nodup : (ledger.2.map Prod.fst).Nodup := by
    rw [stored.1]
    exact List.nodup_reverse.mpr (List.nodup_finRange n)
  refine ⟨sound,?_⟩
  intro a
  obtain ⟨r,belongs,center⟩ := readCompactLedger_has_record ledger.2 a.1 (by
    rw [stored.1, List.mem_reverse]
    exact List.mem_finRange a.1)
  have eq : compactPhysicalSamples (m := m) H S fallback rounds π tape a.1 = r.2.2 := by
    rw [← center]
    exact readCompactLedger_of_mem fallback ledger.2 nodup belongs
  have cell := (stored.2 r belongs).2 a.2
  simpa only [compactTrainingTable, groupedFeatureTable, eq] using cell

set_option maxHeartbeats 2000000 in
include sound in
theorem compactPhysicalTraining_checked :
    let observed := compactPhysicalSamples (m := m) H S fallback rounds π tape
    let ledger := compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape
    ∃ R, (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange n) S.eligibleParents = some R ∧
        R.remaining = ledger.1 ∧ ∀ c ∈ R.snapshots, (c.center,c.entering,observed c.center) ∈ ledger.2 := by
  let observed := compactPhysicalSamples (m := m) H S fallback rounds π tape
  let ledger := compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape
  let T := compactTrainingTable H observed
  let u := 4 / (q : ℝ)
  have valid := compactPhysicalSamples_valid (m := m) H S fallback rounds π tape sound
  have bounds : ∀ j i g f, f ∈ T.compactOffers compactCenterSamples S.eligibleParents j g →
      0 ≤ T.featureValue S.physicalScale i f ∧ T.featureValue S.physicalScale i f ≤ u := by
    intro j i g f hf
    by_cases hg : g ∈ S.eligibleParents
    · exact T.compact_feature_bound S.physicalScale compactCenterSamples u valid
        (fun k => (S.physicalScale_pos k).le) i j g f
        (by simpa [TrainingFeatureTable.compactOffers, hg] using hf) (S.eligible_cap i g hg)
    · simp [TrainingFeatureTable.compactOffers, hg] at hf
  have nonnegative : 0 ≤ u := by positivity
  have stored := physical_record_contract (m := m) H S fallback rounds π tape sound
  have nodup : (ledger.2.map Prod.fst).Nodup := by
    rw [stored.1]
    exact List.nodup_reverse.mpr (List.nodup_finRange n)
  have run := compactTrainingObservation_run H.cells fallback S.physicalScale rounds (List.finRange n)
    (compactInitialLedger (m := m) H S) π tape sound H.cell_nonneg
  have exactRun := run.pooled_contract H S.physicalScale rounds observed S.eligibleParents u nonnegative bounds
    (by exact Finset.Subset.rfl) (fun r mem => readCompactLedger_of_mem fallback ledger.2 nodup mem)
  refine ⟨_,?_,exactRun⟩
  unfold TrainingFeatureTable.tryCompactRun
  rw [dif_pos ⟨nonnegative,bounds⟩]

end
end Cake.Cubic
