import Cake.Cubic.CompactCouponHandoff
import Cake.Cubic.CompactCouponSequenceExecution

/-! The exact handoff from staged training to staged coupons. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q m cap : ℕ} [NeZero n] {v : Fin n → Valuation}

abbrev compactThroughCouponHorizon (n m cap : ℕ) :=
  compactCenterHorizon n m * n + compactCouponOwnerHorizon n cap * n

def compactThroughCouponRead (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) :
    CompactSequenceState n q m (List.finRange n) ⊕ CompactCouponSequenceState n q cap (List.finRange n) →
      CompactCouponCheckpoint n q :=
  compactCouponSequenceRead B (List.finRange n) ∘
    TranscriptMachine.rightState (compactTrainingToCoupons H S irregular pivot fallback rounds)

theorem measurable_compactThroughCouponRead (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) :
    Measurable (compactThroughCouponRead (m := m) (cap := cap) H S irregular pivot fallback rounds B) :=
  (measurable_compactCouponSequenceRead B (List.finRange n)).comp
    ((measurable_compactTrainingToCoupons H S irregular pivot fallback rounds).sumElim measurable_id)

set_option maxHeartbeats 3000000 in
theorem compactThroughCoupon_replay (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ)
    (π : ReplyPolicy v) (tape : RandomTape) (k j : ℕ)
    (first : let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)
      M.compile.state π tape k ∈ M.compile.atFirstStop k)
    (p : CompactCouponCheckpoint n q)
    (ready : let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)
      compactTrainingToCoupons (cap := cap) H S irregular pivot fallback rounds (M.decode (M.compile.state π tape k)) =
        compactCouponEnter (List.finRange n) p) (fresh : RandomTape) :
    let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)
    let prior := M.compile.state π tape k
    let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
    let N := compactCouponSequence (cap := cap) B (List.finRange n) p
    let g := W.compile.continueFrom π prior fresh j
    let l := N.compile.state (π.withPrefix prior) fresh j
    g = prior.append l ∧ W.compile.command g = N.compile.command l ∧
      compactThroughCouponRead H S irregular pivot fallback rounds B (W.decode g) =
        compactCouponSequenceRead B (List.finRange n) (N.decode l) := by
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)
  let prior := M.compile.state π tape k
  let N := compactCouponSequence (q := q) (cap := cap) B (List.finRange n) none
  let V := compactCouponSequence (cap := cap) B (List.finRange n) p
  let transfer := compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have measured := measurable_compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  let W := M.thenMachine N transfer measured
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N transfer measured π tape k atFirst.2
  have replay := M.thenMachine_after N transfer measured π prior _ atFirst.1 before.2 fresh j
  have cmd := M.thenMachine_after_command N transfer measured π tape k first fresh j
  have new : N.withInitial (transfer (M.decode prior)) = V := by
    change transfer (M.decode prior) = _ at ready
    rw [ready]
    exact compactCouponSequence_withInitial B (List.finRange n) none p
  dsimp only at replay cmd ⊢
  rw [new] at replay cmd
  exact ⟨replay.1,cmd,congrArg (compactCouponSequenceRead B (List.finRange n)) replay.2.2⟩

set_option maxHeartbeats 3500000 in
theorem compactThroughCoupon_checked (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) (enough : B ≤ rounds) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g)) (hq : 0 < q)
    (fine : 1024 * ((rounds : ℝ) + 1) * (n : ℝ)^2 ≤ (q : ℝ)) :
    let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
    let final := W.compile.state π tape (compactThroughCouponHorizon n m cap)
    W.compile.command final = Instruction.finish ∧
      ∀ d, compactThroughCouponRead H S irregular pivot fallback rounds B (W.decode final) = some d →
        CompactPreparedPost H v S B d.1 ∧
          CompactCouponBatchPost v d.1.scale d.1.threshold B d.1.target (List.finRange n)
            (d.1.live.toList.map H.cells) ⟨d.2.1.reverse,d.2.2⟩ := by
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds (List.finRange n) (compactInitialLedger (m := m) H S)
  let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
  let N := compactCouponSequence (q := q) (cap := cap) B (List.finRange n) none
  let transfer := compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have measured := measurable_compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have nonnegative (h : Fin n) (g : Fin q) : 0 ≤ total h (H.cells g) := total_nonneg v _ (sound g) h
  have trained := compactTrainingSequence_stopped H.cells fallback S.physicalScale rounds (List.finRange n)
    (compactInitialLedger (m := m) H S) π tape sound nonnegative
  have finished : M.compile.stopped π tape (compactCenterHorizon n m * n) := by
    simpa only [List.length_finRange] using trained
  obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape finished
  let prior := M.compile.state π tape k
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N transfer measured π tape k atFirst.2
  obtain ⟨data,legal,ready⟩ := compactTrainingToCoupons_checked H S irregular irr pivot fallback rounds B
    enough π tape sound hq fine k kle atFirst.1 (cap := cap)
  let p := compactCouponCheckpoint H data
  let j := compactCouponOwnerHorizon n cap * (List.finRange n).length
  have after := compactThroughCoupon_replay H S irregular pivot fallback rounds B π tape k j first p ready (suffixTape k tape)
  have bank (g : PricedGroup n) (hg : g ∈ data.live.toList.map H.cells) : Sound v g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact sound i
  have safe : CompactCheckpointSound v p := by
    intro d hd
    have eq := Option.some.inj (show some (data,([],data.live.toList.map H.cells)) = some d from hd)
    subst d
    exact ⟨legal.threshold_nonnegative,bank⟩
  have bound : k+j ≤ compactThroughCouponHorizon n m cap := by
    rw [show j = compactCouponOwnerHorizon n cap * n by simp [j]]
    exact Nat.add_le_add_right kle _
  have prefixEq : W.compile.state π tape k = prior := before.1
  have via : W.compile.state π tape (k+j) = W.compile.continueFrom π prior (suffixTape k tape) j := by
    rw [W.compile.state_add π tape k j,prefixEq]
    rfl
  have stopped : W.compile.stopped π tape (k+j) := by
    change W.compile.command (W.compile.state π tape (k+j)) = Instruction.finish
    rw [via]
    exact after.2.1.trans (compactCouponSequence_stopped B (List.finRange n) p (π.withPrefix prior) (suffixTape k tape) safe)
  dsimp only
  rw [W.compile.state_freeze π tape bound stopped,via]
  refine ⟨after.2.1.trans (compactCouponSequence_stopped B (List.finRange n) p (π.withPrefix prior) (suffixTape k tape) safe),?_⟩
  intro d yes
  have result : compactCouponSequenceOutput (cap := cap) B (List.finRange n) p (π.withPrefix prior) (suffixTape k tape) = some d :=
    after.2.2.symm.trans yes
  obtain ⟨batch,eq,cert⟩ := compactCouponSequenceOutput_checked (cap := cap) B (List.finRange n) data []
    (data.live.toList.map H.cells) (π.withPrefix prior) (suffixTape k tape) legal.threshold_nonnegative bank result
  subst d
  refine ⟨legal, ?_⟩
  simpa only [List.append_nil,List.reverse_reverse] using cert

end
end Cake.Cubic
