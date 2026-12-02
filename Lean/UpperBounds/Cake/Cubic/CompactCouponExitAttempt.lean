import Cake.Cubic.CompactBoundedAttempt
import Cake.Cubic.FamilyBoundedHandoff
import Cake.Cubic.CompactTrainingHistory
import Cake.Cubic.CompactHistogramProcedure
import Cake.Cubic.CompactExitFixedCertificate
import Cake.Cubic.CompactThroughCouponPacket
import Cake.Cubic.CompactThroughCouponSafety

/-! The actual training/coupon run hands a certified packet and a fresh
tape to the bounded equalizer. The discarded training ledger is recovered
from the public transcript when bounding the conditional rejection rate. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal BigOperators
noncomputable section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 3000000

variable {n : ℕ} [NeZero n]


variable (hn : 2 ≤ n) (ref : Fin n) (m : ℕ)

abbrev compactCouponExitFamily :=
  (compactRecordedCouponFamily hn ref m).thenWithParams (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))
    (compactRecordedCouponRead hn ref m) (measurable_compactRecordedCouponRead hn ref m)

def compactCouponExitRead
    (z : CompactRecordedInput n (CompactParameters.parentCount n) ×
      (CompactRecordedCouponState n m ⊕ (CompactCouponCheckpoint n (CompactParameters.parentCount n) × CompactFreshState n (CompactParameters.proposalCount n)))) :
      Option (CompactExitBalanced n (CompactParameters.parentCount n)) :=
  compactAttemptEqualized ref (CompactParameters.proposalCount n) ((compactAttemptEqualizer ref (CompactParameters.proposalCount n)).rightReadout (compactRecordedCouponRead hn ref m) z)

theorem measurable_compactCouponExitRead : Measurable (compactCouponExitRead hn ref m) :=
  (measurable_compactAttemptEqualized ref (CompactParameters.proposalCount n)).comp
    ((compactAttemptEqualizer ref (CompactParameters.proposalCount n)).measurable_rightReadout (measurable_compactRecordedCouponRead hn ref m))

variable {H : ChartTable n (Fin (CompactParameters.parentCount n))} {v : Fin n → Valuation} {bank : List (Cell n)}
  (hist : HistogramSpec v ref bank H)
  (pass : ∀ i, (∑ p, |H.numeric.raw i p - 1 / ((CompactParameters.parentCount n) : ℝ)|) / 2 ≤ CompactParameters.histogramTolerance / (n : ℝ))
  (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)

def compactCouponExitStock (H : ChartTable n (Fin (CompactParameters.parentCount n)))
    (pass : ∀ i, (∑ p, |H.numeric.raw i p - 1 / ((CompactParameters.parentCount n) : ℝ)|) / 2 ≤ CompactParameters.histogramTolerance / (n : ℝ)) :
    CompactStock H :=
  CompactStock.ofPassing H (by norm_num [CompactParameters.histogramTolerance]) hn
    (CompactParameters.size_bounds hn).2.1 pass

abbrev compactCouponExitInput (H : ChartTable n (Fin (CompactParameters.parentCount n))) (irregular : List (PricedGroup n)) :
    CompactRecordedInput n (CompactParameters.parentCount n) := (H,(compactRecordedStock H,irregular))


private theorem compactCouponExit_exact :
    (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)) = compactThroughCouponMachine H (compactCouponExitStock hn H pass) irregular ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched) ∧
      ∀ s, (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),s) = compactThroughCouponRead H (compactCouponExitStock hn H pass) irregular ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched) s := by
  exact compactRecordedThroughCoupon_exact H (by norm_num [CompactParameters.histogramTolerance]) hn
    (CompactParameters.size_bounds hn).2.1 pass irregular (compactRecordedFallback hn) ref (CompactParameters.rounds) (CompactParameters.touched)

include hist pass irr in
theorem compactCouponExit_coupons_done (π : ReplyPolicy v) (tape : RandomTape) :
    (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.stopped π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) := by
  rw [(compactCouponExit_exact hn ref m pass irregular).1]
  exact (compactThroughCoupon_checked H (compactCouponExitStock hn H pass) irregular irr ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched) CompactParameters.basic.1
    π tape hist.sound (CompactParameters.size_bounds hn).2.1 (CompactParameters.size_bounds hn).2.2.2.2.1).1

def compactCouponExitGood (_π : ReplyPolicy v) (h : History) : Bool :=
  ((compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)).isSome &&
    decide ((compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) h).2 ∉
      compactBadRecords v H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds) (ENNReal.ofReal CompactParameters.trainingTolerance))

theorem compactCouponExitGood_iff (π : ReplyPolicy v) (h : History) :
    compactCouponExitGood hn ref m pass irregular π h = true ↔
      ((compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)).isSome = true ∧
      (compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) h).2 ∉
        compactBadRecords v H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds) (ENNReal.ofReal CompactParameters.trainingTolerance) := by
  simp [compactCouponExitGood]

include hist in
theorem measurable_compactCouponExitGood (π : ReplyPolicy v) :
    Measurable (compactCouponExitGood hn ref m pass irregular π) := by
  classical
  let bad := compactBadRecords (m := m) v H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds) (ENNReal.ofReal CompactParameters.trainingTolerance)
  have badMeas := measurableSet_compactBadRecords (m := m) H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds)
    (ENNReal.ofReal CompactParameters.trainingTolerance) hist.sound H.cell_nonneg H.row_pos
  have observed := (measurable_compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds)).snd
  have test : Measurable (fun h : History => decide ((compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) h).2 ∉ bad)) := by
    have setMeas : MeasurableSet {h : History | (compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) h).2 ∉ bad} :=
      (observed badMeas).compl
    apply measurable_to_countable'
    intro b
    cases b
    · convert setMeas.compl using 1
      ext h
      simp
    · convert setMeas using 1
      ext h
      simp
  let pick := compactCouponExitInput H irregular
  let W := (compactRecordedCouponFamily hn ref m).specialize pick
  have decoded : Measurable (fun h : History => (pick,W.decode h)) :=
    measurable_const.prodMk W.decode_measurable
  have present := measurable_option_isSome.comp ((measurable_compactRecordedCouponRead hn ref m).comp decoded)
  exact (measurable_of_countable (fun z : Bool × Bool => z.1 && z.2)).comp (present.prodMk test)

include hist irr in
theorem compactCouponExit_training (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (done : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.stopped π tape j) :
    (compactTrainingFromHistory (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j)) =
      compactPhysicalTrainingLedger H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape := by
  rw [(compactCouponExit_exact hn ref m pass irregular).1] at done ⊢
  exact compactTrainingFromHistory_of_stop H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) irregular ref (CompactParameters.touched) π tape hist.sound j done

include hist irr in
theorem compactCouponExitGood_failure (sampleConstant : ℕ) (mEq : m = sampleConstant*n)
    (trained : CompactTrainingPass sampleConstant) (π : ReplyPolicy v) :
    tapeLaw {tape | compactCouponExitGood hn ref m pass irregular π ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n))) ≠ true} ≤
      ENNReal.ofReal (2/100) := by
  have base := CompactParameters.compactThroughCoupon_bad_or_failed_le (m := m) (compactCouponExitStock hn H pass) irregular irr
    (compactRecordedFallback hn) ref hn hist.sound pass π
  have equality : {tape | compactCouponExitGood hn ref m pass irregular π ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n))) ≠ true} =
      {tape | let L := compactThroughCouponMachine (m := m) (cap := (CompactParameters.proposalCount n)) H (compactCouponExitStock hn H pass) irregular ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched)
        compactThroughCouponRead H (compactCouponExitStock hn H pass) irregular ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched) (L.decode (L.compile.state π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)))) = none ∨
        (compactPhysicalTrainingLedger (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape).2 ∈
          compactBadRecords v H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds) (ENNReal.ofReal CompactParameters.trainingTolerance)} := by
    ext tape
    have stop := compactCouponExit_coupons_done hn ref m hist pass irregular irr π tape
    have train := compactCouponExit_training hn ref m hist pass irregular irr π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) stop
    simp only [Set.mem_setOf_eq]
    rw [ne_eq,compactCouponExitGood_iff,train,not_and_or,not_not]
    rw [← (compactCouponExit_exact hn ref m pass irregular).2, ← (compactCouponExit_exact hn ref m pass irregular).1]
    cases (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)))) <;> simp
  rw [equality]
  have training : tapeLaw {tape | (compactPhysicalTrainingLedger (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape).2 ∈
      compactBadRecords v H.cells ((compactCouponExitStock hn H pass)).physicalScale (CompactParameters.rounds) (ENNReal.ofReal CompactParameters.trainingTolerance)} ≤
        ENNReal.ofReal (1 / 100) := by
    rw [mEq]
    exact trained hn H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) π hist.sound
  refine base.trans ((add_le_add training le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def CompactCouponExitPacketEvidence (π : ReplyPolicy v) (tape : RandomTape)
    (d : CompactCouponCheckpoint n (CompactParameters.parentCount n)) : Prop :=
  let observed := compactPhysicalSamples (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape
  let menu : CompactMenuRun H (compactCouponExitStock hn H pass) m (CompactParameters.rounds) := ⟨observed,
    (compactTrainingTable H observed).tryCompactRun ((compactCouponExitStock hn H pass)).physicalScale compactCenterSamples
      (4 / ((CompactParameters.parentCount n) : ℝ)) (CompactParameters.rounds) (List.finRange n) ((compactCouponExitStock hn H pass)).eligibleParents⟩
  ∃ r, menu.result = some r ∧
    CompactExitCertificate menu r v bank (CompactParameters.touched) (compactExitPacketOrDefault d) ∧
    (compactExitPacketOrDefault d).2.parentFragments.length ≤ (CompactParameters.parentCount n) + 2*n ∧
    ∀ c ∈ r.snapshots, (c.center,c.entering,menu.samples c.center) ∈
      (compactPhysicalTrainingLedger (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape).2

include hist pass irr in
theorem compactCouponExit_couponState_eq (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (done : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.stopped π tape j) :
    (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j = (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) := by
  rcases le_total j (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) with early | later
  · exact ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state_freeze π tape early done).symm
  · exact (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state_freeze π tape later (compactCouponExit_coupons_done hn ref m hist pass irregular irr π tape)

include hist irr in
theorem compactCouponExit_packet_at (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (done : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.stopped π tape j) (d : CompactCouponCheckpoint n (CompactParameters.parentCount n))
    (present : d.isSome = true) (eq : (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j)) = d) :
    CompactCouponExitPacketEvidence hn (H := H) (bank := bank) m pass π tape d := by
  rw [compactCouponExit_couponState_eq hn ref m hist pass irregular irr π tape j done] at eq
  cases d with
  | none => cases present
  | some d =>
    rw [(compactCouponExit_exact hn ref m pass irregular).2, (compactCouponExit_exact hn ref m pass irregular).1] at eq
    exact CompactParameters.compactThroughCoupon_packet H (compactCouponExitStock hn H pass) irregular irr ref (compactRecordedFallback hn) hn π tape hist.sound pass
      (fun t => hist.contents ℕ (atPoint t)) d eq

include hist pass irr in
private theorem compactCouponExit_tail_stops (π : ReplyPolicy v) (j : ℕ) (tape : RandomTape)
    (first : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j ∈ (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop j) (fresh : RandomTape) :
    let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
    (((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize ((compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h))).compile.stopped (π.withPrefix h) fresh (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n)) := by
  let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
  let d := (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)
  have done := ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop_iff π tape j).mp first |>.1
  have sizes : (compactExitPacketOrDefault d).2.parentFragments.length ≤ (CompactParameters.parentCount n)+2*n := by
    by_cases present : d.isSome = true
    · obtain ⟨_,_,_,size,_⟩ := compactCouponExit_packet_at hn ref m hist pass irregular irr π tape j done d present rfl
      exact size
    · cases hd : d with
      | none => exact Nat.zero_le _
      | some _ => exact (present ((congrArg Option.isSome hd).trans rfl)).elim
  exact compactAttemptEqualizer_stops ref (CompactParameters.proposalCount n) ((CompactParameters.parentCount n)+2*n) d sizes (π.withPrefix h) fresh

include hist pass irr in
theorem compactCouponExit_stopped (π : ReplyPolicy v) (tape : RandomTape) :
    (Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.stopped π tape ((compactThroughCouponHorizon n m (CompactParameters.proposalCount n))+(compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))) :=
  ((compactRecordedCouponFamily hn ref m)).bounded_handoff_stops (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n)) (compactRecordedCouponRead hn ref m) (measurable_compactRecordedCouponRead hn ref m) (compactCouponExitInput H irregular) π (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))
    (compactCouponExit_coupons_done hn ref m hist pass irregular irr π) (fun j _ t e fresh =>
      compactCouponExit_tail_stops hn ref m hist pass irregular irr π j t e fresh) tape

include hist pass irr in
theorem compactCouponExit_failure (sampleConstant : ℕ) (mEq : m = sampleConstant*n)
    (trained : CompactTrainingPass sampleConstant) (π : ReplyPolicy v) :
    tapeLaw {tape | compactCouponExitRead hn ref m ((compactCouponExitInput H irregular),(Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).decode ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape ((compactThroughCouponHorizon n m (CompactParameters.proposalCount n))+(compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))))) = none} ≤
      ENNReal.ofReal (4/100) := by
  let good := compactCouponExitGood hn ref m pass irregular π
  let accepted := fun z : CompactCouponCheckpoint n (CompactParameters.parentCount n) × CompactFreshState n (CompactParameters.proposalCount n) =>
    (compactAttemptEqualized ref (CompactParameters.proposalCount n) z).isSome
  have measured : Measurable accepted :=
    measurable_option_isSome.comp (measurable_compactAttemptEqualized ref (CompactParameters.proposalCount n))
  have sections (j : ℕ) (_ : j ≤ (compactThroughCouponHorizon n m (CompactParameters.proposalCount n))) (tape : RandomTape) (first : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j ∈ (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop j) :
      let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
      good h = true →
      let d := (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)
      let E := ((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d
      tapeLaw {fresh | accepted (d,E.decode (E.compile.state (π.withPrefix h) fresh (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n)))) ≠ true} ≤
        ENNReal.ofReal (1/50) := by
    let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
    let d := (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)
    let E := ((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d
    intro step yes
    have done := ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop_iff π tape j).mp first |>.1
    have trainedPrior := (compactCouponExitGood_iff hn ref m pass irregular π h).mp yes
    have exactTraining := compactCouponExit_training hn ref m hist pass irregular irr π tape j done
    rw [exactTraining] at trainedPrior
    obtain ⟨run,found,cert,size,ledger⟩ :=
      compactCouponExit_packet_at hn ref m hist pass irregular irr π tape j done d trainedPrior.1 rfl
    obtain ⟨snapshot,picked⟩ := CompactMenuRun.find_reference_snapshot _ run ref
    have refIs : snapshot.center = ref := by
      exact of_decide_eq_true (List.find?_some (p := fun s => decide (CenterSnapshot.center s = ref)) picked)
    have listed := List.mem_of_find?_eq_some picked
    have sampleGood : compactRecordPoints ((compactPhysicalSamples (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape) ref) ∉
        compactMissedCenter v ref H.cells ((compactCouponExitStock hn H pass)).physicalScale snapshot.entering (CompactParameters.rounds)
          (ENNReal.ofReal CompactParameters.trainingTolerance) := by
      intro miss
      have recorded := ledger snapshot listed
      change (snapshot.center,snapshot.entering,
        compactPhysicalSamples (m := m) H (compactCouponExitStock hn H pass) (compactRecordedFallback hn) (CompactParameters.rounds) π tape snapshot.center) ∈ _ at recorded
      rw [refIs] at recorded
      exact trainedPrior.2 ⟨_,recorded,miss⟩
    have chance := compactAttemptEqualizer_failure ref ((CompactParameters.parentCount n)+2*n) d trainedPrior.1 cert hn pass picked sampleGood size
      (π.withPrefix h)
    refine (measure_mono (t := {fresh | _}) ?_).trans chance
    intro fresh fail
    change (compactAttemptEqualized ref (CompactParameters.proposalCount n) (d,E.decode (E.compile.state (π.withPrefix h) fresh (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))))).isSome ≠ true at fail
    cases result : compactAttemptEqualized ref (CompactParameters.proposalCount n) (d,E.decode (E.compile.state (π.withPrefix h) fresh (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n)))) with
    | none => exact result
    | some _ => exact (fail (by rw [result]; rfl)).elim
  have core := ((compactRecordedCouponFamily hn ref m)).bounded_handoff_rejection (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n)) (compactRecordedCouponRead hn ref m) (measurable_compactRecordedCouponRead hn ref m) (compactCouponExitInput H irregular) π (compactThroughCouponHorizon n m (CompactParameters.proposalCount n)) (compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))
    (compactCouponExit_coupons_done hn ref m hist pass irregular irr π)
    (fun j _ t e fresh => compactCouponExit_tail_stops hn ref m hist pass irregular irr π j t e fresh)
    good accepted (measurable_compactCouponExitGood hn ref m hist pass irregular π) measured sections
  refine ((measure_mono (t := {tape | accepted _ ≠ true}) ?_).trans core).trans
    ((add_le_add (compactCouponExitGood_failure hn ref m hist pass irregular irr sampleConstant mEq trained π) le_rfl).trans_eq ?_)
  · intro tape fail
    change ((compactAttemptEqualized ref (CompactParameters.proposalCount n) (rightState (Family.handoff (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n)) (compactRecordedCouponRead hn ref m) (compactCouponExitInput H irregular)) ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).decode ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape ((compactThroughCouponHorizon n m (CompactParameters.proposalCount n))+(compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n))))))).isSome ≠ true)
    change compactAttemptEqualized ref (CompactParameters.proposalCount n) (rightState (Family.handoff (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n)) (compactRecordedCouponRead hn ref m) (compactCouponExitInput H irregular)) ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).decode ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape ((compactThroughCouponHorizon n m (CompactParameters.proposalCount n))+(compactFreshHorizon ((CompactParameters.parentCount n)+2*n) n (CompactParameters.proposalCount n)))))) = none at fail
    rw [fail]
    intro impossible
    cases impossible
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

include hist pass irr in
theorem compactCouponExit_path_with_cut [NeZero (DrainParameters.blockCount n)] (π : ReplyPolicy v)
    (couponCuts : ∀ (tape : RandomTape) (j : ℕ) (i : Fin n) (u : UnitPoint) (a : IntervalRW.RequestedValue),
      (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.command ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j) = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1)
    (tape : RandomTape) (j : ℕ) :
    let h := (Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
    (∀ i u a, (Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
      ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.command h = Instruction.finish → ∀ out,
        compactCouponExitRead hn ref m ((compactCouponExitInput H irregular),(Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).decode h) = some out → CompactAccepted ref (CompactParameters.proposalCount n) v bank H out) := by
  let post := fun p : CompactCouponCheckpoint n (CompactParameters.parentCount n) × CompactFreshState n (CompactParameters.proposalCount n) => ∀ out,
    compactAttemptEqualized ref (CompactParameters.proposalCount n) p = some out → CompactAccepted ref (CompactParameters.proposalCount n) v bank H out
  have tail (k : ℕ) (prior : RandomTape) (first : (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π prior k ∈ (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop k)
      (fresh : RandomTape) (l : ℕ) :
      let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π prior k
      let d := (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)
      let E := ((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d
      let observed := E.compile.state (π.withPrefix h) fresh l
      (∀ i u a, E.compile.command observed = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
      (E.compile.command observed = Instruction.finish → post (d,E.decode observed)) := by
    let h := (Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π prior k
    let d := (compactRecordedCouponRead hn ref m) ((compactCouponExitInput H irregular),(Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).decode h)
    let E := ((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d
    let observed := E.compile.state (π.withPrefix h) fresh l
    have done := ((Family.specialize (compactRecordedCouponFamily hn ref m) (compactCouponExitInput H irregular)).compile.atFirstStop_iff π prior k).mp first |>.1
    dsimp only
    by_cases present : d.isSome = true
    · obtain ⟨run,_,cert,_,_⟩ :=
        compactCouponExit_packet_at hn ref m hist pass irregular irr π prior k done d present rfl
      have checked := compactAttemptEqualizer_path ref (CompactParameters.proposalCount n) d (fun _ => cert) (π.withPrefix h) fresh l
      refine ⟨checked.1,?_⟩
      intro ret out accepted
      obtain ⟨exit,balanced⟩ := checked.2 ret out accepted
      exact ⟨balanced,m,(CompactParameters.rounds),(CompactParameters.touched),(compactCouponExitStock hn H pass),_,run,exit⟩
    · have absent : d = none := by
        cases hd : d with
        | none => rfl
        | some z => exact (present ((congrArg Option.isSome hd).trans rfl)).elim
      change (∀ i u a, E.compile.command observed = Instruction.ask (.inr (i,u,a)) → _) ∧
        (E.compile.command observed = Instruction.finish → post (d,E.decode observed))
      constructor
      · intro i u a cut
        change (((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d).compile.command ((((compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n))).specialize d).compile.state (π.withPrefix h) fresh l) = _ at cut
        rw [absent] at cut
        cases cut
      · intro _ out accepted
        change compactAttemptEqualized ref (CompactParameters.proposalCount n) (d,E.decode observed) = some out at accepted
        simp [compactAttemptEqualized,absent] at accepted
  exact ((compactRecordedCouponFamily hn ref m)).bounded_handoff_path (compactAttemptEqualizer (q := (CompactParameters.parentCount n)) ref (CompactParameters.proposalCount n)) (compactRecordedCouponRead hn ref m) (measurable_compactRecordedCouponRead hn ref m) (compactCouponExitInput H irregular) π post couponCuts tail tape j


include hist pass irr in
theorem compactCouponExit_path [NeZero (DrainParameters.blockCount n)] (π : ReplyPolicy v)
    (tape : RandomTape) (j : ℕ) :
    let h := (Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.state π tape j
    (∀ i u a, (Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
      ((Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).compile.command h = Instruction.finish → ∀ out,
        compactCouponExitRead hn ref m ((compactCouponExitInput H irregular),(Family.specialize (compactCouponExitFamily hn ref m) (compactCouponExitInput H irregular)).decode h) = some out → CompactAccepted ref (CompactParameters.proposalCount n) v bank H out) := by
  apply compactCouponExit_path_with_cut hn ref m hist pass irregular irr π _ tape j
  intro tape j i u a query
  rw [(compactCouponExit_exact hn ref m pass irregular).1] at query
  exact compactThroughCoupon_path_cut H (compactCouponExitStock hn H pass) irregular irr ref (compactRecordedFallback hn) (CompactParameters.rounds) (CompactParameters.touched) CompactParameters.basic.1 hist.sound
    (CompactParameters.size_bounds hn).2.1 (CompactParameters.size_bounds hn).2.2.2.2.1 π tape j i u a query

end
end Cake.Cubic
