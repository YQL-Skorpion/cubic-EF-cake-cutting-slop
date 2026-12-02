import Cake.Cubic.CompactCouponUniform
import Cake.Cubic.CompactThroughCouponExecution
import Cake.Cubic.CompactTrainingFixedRate

/-! The exact physical cutoff between training and coupon purchase retains
the measured training event and starts the next conditional experiment. -/

namespace Cake.Cubic.CompactParameters

open NearCubic NearCubic.Physical Market MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation}
  {H : ChartTable n (Fin (parentCount n))} {S : CompactStock H}

set_option maxHeartbeats 4500000 in
theorem compactThroughCoupon_bad_or_failed_le (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (fallback : Fin (parentCount n)) (pivot : Fin n) (hn : 2 ≤ n) (sound : ∀ g, Sound v (H.cells g))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    (π : ReplyPolicy v) :
    let W := compactThroughCouponMachine (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds touched
    tapeLaw {tape | compactThroughCouponRead H S irregular pivot fallback rounds touched
      (W.decode (W.compile.state π tape (compactThroughCouponHorizon n m (proposalCount n)))) = none ∨
        (compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape).2 ∈
          compactBadRecords v H.cells S.physicalScale rounds (ENNReal.ofReal trainingTolerance)} ≤
    tapeLaw {tape | (compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape).2 ∈
        compactBadRecords v H.cells S.physicalScale rounds (ENNReal.ofReal trainingTolerance)} + ENNReal.ofReal (1 / 100) := by
  let bad := compactBadRecords (m := m) v H.cells S.physicalScale rounds (ENNReal.ofReal trainingTolerance)
  let cs := List.finRange n
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds cs (compactInitialLedger (m := m) H S)
  let W := compactThroughCouponMachine (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds touched
  let read := compactThroughCouponRead (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds touched
  let R := compactTrainingSequenceRead (m := m) H.cells fallback S.physicalScale rounds cs
  let ni := compactCenterHorizon n m * n
  let nj := compactCouponOwnerHorizon n (proposalCount n) * cs.length
  let early : Set RandomTape := {tape | (compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape).2 ∈ bad}
  let failed : Set RandomTape := {tape | read (W.decode (W.compile.state π tape (compactThroughCouponHorizon n m (proposalCount n)))) = none ∨
    tape ∈ early}
  let good : Set History := {hist | (R (M.decode hist)).2 ∉ bad}
  let late : Set (History × RandomTape) := {z | read (W.decode (W.compile.continueFrom π z.1 z.2 nj)) = none}
  have nonnegative (h : Fin n) (g : Fin (parentCount n)) : 0 ≤ total h (H.cells g) := total_nonneg v _ (sound g) h
  have positive (h : Fin n) : 0 < ∑ g, total h (H.cells g) := H.row_pos h
  have badM := measurableSet_compactBadRecords (m := m) H.cells S.physicalScale rounds
    (ENNReal.ofReal trainingTolerance) sound nonnegative positive
  have goodM : MeasurableSet good :=
    (((measurable_compactTrainingSequenceRead H.cells fallback S.physicalScale rounds cs).snd.comp M.decode_measurable) badM).compl
  have lateM : MeasurableSet late := DrainTrialInput.measurableSet_readout_none
    ((measurable_compactThroughCouponRead H S irregular pivot fallback rounds touched).comp
      (W.decode_measurable.comp (W.compile.measurable_continueFrom π nj)))
  have qpos := (size_bounds hn).2.1
  have menuFine := (size_bounds hn).2.2.2.2.1
  have freeze (tape : RandomTape) (k : ℕ) (kle : k ≤ ni)
      (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
      R (M.decode (M.compile.state π tape k)) = compactPhysicalTrainingLedger H S fallback rounds π tape := by
    have eq := M.compile.state_freeze π tape kle ((M.compile.atFirstStop_iff π tape k).mp first).1
    have same := congrArg (R ∘ M.decode) eq.symm
    simpa only [Function.comp_apply,compactPhysicalTrainingLedger,compactTrainingObservation, List.length_finRange] using same
  have path (tape : RandomTape) (fail : tape ∈ failed) :
      tape ∈ early ∨ ∃ k ≤ ni, M.compile.state π tape k ∈ M.compile.atFirstStop k ∧
        (M.compile.state π tape k,suffixTape k tape) ∈ late := by
    by_cases a : tape ∈ early
    · exact Or.inl a
    have trained := compactTrainingSequence_stopped H.cells fallback S.physicalScale rounds cs
      (compactInitialLedger (m := m) H S) π tape sound nonnegative
    have stopped : M.compile.stopped π tape ni := by simpa only [cs,ni,List.length_finRange] using trained
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stopped
    have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
    obtain ⟨data,legal,ready⟩ := compactTrainingToCoupons_checked H S irregular irr pivot fallback rounds touched basic.1
      π tape sound qpos menuFine k kle atFirst.1 (cap := proposalCount n)
    let input := compactCouponCheckpoint H data
    have Bank (g : PricedGroup n) (hg : g ∈ data.live.toList.map H.cells) : Sound v g := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact sound i
    have safe : CompactCheckpointSound v input := by
      intro d he
      have eq := Option.some.inj (show some (data,([],data.live.toList.map H.cells)) = some d from he)
      subst d
      exact ⟨legal.threshold_nonnegative,Bank⟩
    let prior := M.compile.state π tape k
    let N := compactCouponSequence (cap := proposalCount n) touched cs (none : CompactCouponCheckpoint n (parentCount n))
    let transfer := compactTrainingToCoupons (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds
    have measured := measurable_compactTrainingToCoupons (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds
    have before := M.thenMachine_before N transfer measured π tape k atFirst.2
    have via : W.compile.state π tape (k+nj) = W.compile.continueFrom π prior (suffixTape k tape) nj := by
      have prefixEq : W.compile.state π tape k = prior := before.1
      rw [W.compile.state_add π tape k nj,prefixEq]
      rfl
    have replay := compactThroughCoupon_replay H S irregular pivot fallback rounds touched π tape k nj first input ready (suffixTape k tape)
    have localStop := compactCouponSequence_stopped touched cs input (π.withPrefix prior) (suffixTape k tape) safe (cap := proposalCount n)
    have Wstop : W.compile.stopped π tape (k+nj) := by
      change W.compile.command (W.compile.state π tape (k+nj)) = Instruction.finish
      rw [via]
      exact replay.2.1.trans localStop
    have bound : k+nj ≤ compactThroughCouponHorizon n m (proposalCount n) := by
      rw [show nj = compactCouponOwnerHorizon n (proposalCount n) * n by simp [nj,cs]]
      exact Nat.add_le_add_right kle _
    refine Or.inr ⟨k,kle,first,?_⟩
    change read (W.decode (W.compile.continueFrom π prior (suffixTape k tape) nj)) = none
    rw [← via, ← W.compile.state_freeze π tape bound Wstop]
    exact fail.resolve_right a
  have localBound (k : ℕ) (kle : k ≤ ni) (tape : RandomTape)
      (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) (pass : tape ∉ early) :
      tapeLaw (Prod.mk (M.compile.state π tape k) ⁻¹' late) ≤ ENNReal.ofReal (1/100) := by
    let P := compactPhysicalSamples (m := m) H S fallback rounds π tape
    let menu : CompactMenuRun H S m rounds := ⟨P,(compactTrainingTable H P).tryCompactRun S.physicalScale
      compactCenterSamples (4 / (parentCount n : ℝ)) rounds cs S.eligibleParents⟩
    have valid := compactPhysicalSamples_valid (m := m) H S fallback rounds π tape sound
    obtain ⟨run,found,_,ledger⟩ := compactPhysicalTraining_checked (m := m) H S fallback rounds π tape sound
    obtain ⟨clean,cleanup⟩ := menu.tryCleanup_success run irregular valid irr pivot
    let data := CompactPreparedCoupons.fromRun H S menu run irregular clean
    have prep : prepareCompactCoupons H S rounds P irregular pivot = some data := by
      change menu.result.bind _ = _
      have result : menu.result = some run := found
      rw [result]
      change (menu.tryCleanup run irregular pivot).map _ = _
      rw [cleanup]
      rfl
    have numeric := compactNumericPrepare_eq H S _ irregular pivot prep
    let prior := M.compile.state π tape k
    have ready : compactTrainingToCoupons (cap := proposalCount n) H S irregular pivot fallback rounds (M.decode prior) =
        compactCouponEnter cs (compactCouponCheckpoint H data) := by
      change compactCouponEnter cs (compactCouponCheckpoint H (compactNumericPrepare H S pivot rounds
        (readCompactLedger fallback (R (M.decode prior)).2) irregular)) = _
      rw [freeze tape k kle first]
      exact congrArg (compactCouponEnter cs ∘ compactCouponCheckpoint H) numeric
    have events c (hc : c ∈ run.snapshots) : compactRecordPoints (menu.samples c.center) ∉
        compactMissedCenter v c.center H.cells S.physicalScale c.entering rounds (ENNReal.ofReal trainingTolerance) :=
      fun hit => pass ⟨(c.center,c.entering,P c.center),ledger c hc,hit⟩
    have settled := compactCouponSequence_uniform menu run irregular irr clean hn valid passes events (π.withPrefix prior)
    have eq : Prod.mk prior ⁻¹' late =
      {fresh | compactCouponSequenceOutput (cap := proposalCount n) touched cs (compactCouponCheckpoint H data)
        (π.withPrefix prior) fresh = none} := by
      ext fresh
      have replay := compactThroughCoupon_replay H S irregular pivot fallback rounds touched π tape k nj first
        (compactCouponCheckpoint H data) ready fresh
      change (read (W.decode (W.compile.continueFrom π prior fresh nj)) = none) ↔ _
      exact iff_of_eq (congrArg (· = none) replay.2.2)
    rwa [eq]
  exact M.compile.handoff_failure_le π ni early failed late lateM good goodM path localBound (by
    intro k kle tape first
    change (compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape).2 ∉ bad ↔
      (R (M.decode (M.compile.state π tape k))).2 ∉ bad
    rw [freeze tape k kle first])

theorem compactThroughCoupon_failure_le (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (fallback : Fin (parentCount n)) (pivot : Fin n) (hn : 2 ≤ n) (sound : ∀ g, Sound v (H.cells g))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    (π : ReplyPolicy v) :
    let W := compactThroughCouponMachine (m := m) (cap := proposalCount n) H S irregular pivot fallback rounds touched
    tapeLaw {tape | compactThroughCouponRead H S irregular pivot fallback rounds touched
      (W.decode (W.compile.state π tape (compactThroughCouponHorizon n m (proposalCount n)))) = none} ≤
    tapeLaw {tape | (compactPhysicalTrainingLedger (m := m) H S fallback rounds π tape).2 ∈
        compactBadRecords v H.cells S.physicalScale rounds (ENNReal.ofReal trainingTolerance)} + ENNReal.ofReal (1/100) :=
  (measure_mono (fun _ fail => Or.inl fail)).trans
    (compactThroughCoupon_bad_or_failed_le S irregular irr fallback pivot hn sound passes π)

set_option maxHeartbeats 3300000 in
/-- A single constant gives both successful training and physical coupons
with probability at least 0.98, uniformly over every legal adaptive policy. -/
theorem exists_compact_through_coupon_rate :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ (hN : NeZero n),
      ∀ (H : ChartTable n (Fin (parentCount n))) (S : CompactStock H)
      (v : Fin n → Valuation) (π : ReplyPolicy v)
      (irregular : List (PricedGroup n)), IrregularItemsPost v H (compactIrregular H).toList irregular →
      ∀ (fallback : Fin (parentCount n)) (pivot : Fin n), (∀ g, Sound v (H.cells g)) →
      (∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ)) →
      let W := compactThroughCouponMachine (m := C*n) (cap := proposalCount n) H S irregular pivot fallback rounds touched
      tapeLaw {tape | compactThroughCouponRead H S irregular pivot fallback rounds touched
        (W.decode (W.compile.state π tape (compactThroughCouponHorizon n (C*n) (proposalCount n)))) = none} ≤
          ENNReal.ofReal (2 / 100) := by
  obtain ⟨C, Cpos, training⟩ := exists_compactTrainingPass
  refine ⟨C,Cpos,?_⟩
  intro k hk hK M S v π irr good fallback pivot sound passes
  letI := hK
  have base := compactThroughCoupon_bad_or_failed_le (m := C*k) S irr good fallback pivot hk sound passes π
  have bad := training hk M S fallback π sound
  refine (measure_mono (fun _ fail => Or.inl fail)).trans (base.trans ((add_le_add bad (le_refl _)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end
end Cake.Cubic.CompactParameters
