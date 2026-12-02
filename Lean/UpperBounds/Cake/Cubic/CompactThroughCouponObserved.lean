import Cake.Cubic.CompactThroughCouponExecution

/-! A successful coupon checkpoint retains its exact preparation from the
statistical training ledger, as needed by the later equalizer. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped Classical
noncomputable section

variable {n q m cap : ℕ} [NeZero n] {v : Fin n → Valuation}

set_option maxHeartbeats 2800000 in
theorem compactThroughCoupon_observed (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) (enough : B ≤ rounds) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (H.cells g)) (hq : 0 < q)
    (fine : 1024 * ((rounds : ℝ) + 1) * (n : ℝ)^2 ≤ (q : ℝ)) :
    let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
    let final := W.compile.state π tape (compactThroughCouponHorizon n m cap)
    ∀ d, compactThroughCouponRead H S irregular pivot fallback rounds B (W.decode final) = some d →
      prepareCompactCoupons H S rounds (compactPhysicalSamples (m := m) H S fallback rounds π tape) irregular pivot =
        some d.1 := by
  let cs := List.finRange n
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds cs (compactInitialLedger (m := m) H S)
  let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
  let N := compactCouponSequence (q := q) (cap := cap) B cs none
  let transfer := compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have measured := measurable_compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have stopped : M.compile.stopped π tape (compactCenterHorizon n m * cs.length) :=
    compactTrainingSequence_stopped H.cells fallback S.physicalScale rounds cs (compactInitialLedger (m := m) H S)
      π tape sound (fun h g => total_nonneg v _ (sound g) h)
  obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stopped
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  let prior := M.compile.state π tape k
  have before := M.thenMachine_before N transfer measured π tape k atFirst.2
  have via (j : ℕ) : W.compile.state π tape (k+j) = W.compile.continueFrom π prior (suffixTape k tape) j := by
    have prefixEq : W.compile.state π tape k = prior := before.1
    rw [W.compile.state_add π tape k j,prefixEq]
    rfl
  obtain ⟨data,found,legal,_⟩ := prepareCompactCoupons_checked (m := m) H S fallback pivot rounds B enough
    π tape sound irregular irr hq fine
  have eq := compactNumericPrepare_eq H S _ irregular pivot found
  let p := compactCouponCheckpoint H data
  have ready : transfer (M.decode prior) = compactCouponEnter cs p := by
    change transfer (M.decode (M.compile.state π tape k)) = _
    rw [← M.compile.state_freeze π tape kle atFirst.1]
    change compactCouponEnter cs (compactCouponCheckpoint H (compactNumericPrepare H S pivot rounds
      (compactPhysicalSamples (m := m) H S fallback rounds π tape) irregular)) = _
    rw [eq]
  have bank (g : PricedGroup n) (hg : g ∈ data.live.toList.map H.cells) : Sound v g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact sound i
  have safe : CompactCheckpointSound v p := by
    intro d hd
    have same := Option.some.inj (show some (data,([],data.live.toList.map H.cells)) = some d from hd)
    subst d
    exact ⟨legal.threshold_nonnegative,bank⟩
  let j := compactCouponOwnerHorizon n cap * cs.length
  have replay := compactThroughCoupon_replay H S irregular pivot fallback rounds B π tape k j first p ready (suffixTape k tape)
  have done : W.compile.stopped π tape (k+j) := by
    change W.compile.command (W.compile.state π tape (k+j)) = Instruction.finish
    rw [via]
    exact replay.2.1.trans
      (compactCouponSequence_stopped B cs p (π.withPrefix prior) (suffixTape k tape) safe)
  have bound : k+j ≤ compactThroughCouponHorizon n m cap := by
    simp only [j,cs,List.length_finRange] at kle ⊢
    exact Nat.add_le_add_right kle _
  dsimp only
  rw [W.compile.state_freeze π tape bound done,via]
  intro d yes
  have result : compactCouponSequenceOutput (cap := cap) B cs p (π.withPrefix prior) (suffixTape k tape) = some d :=
    replay.2.2.symm.trans yes
  obtain ⟨batch,read,_⟩ := compactCouponSequenceOutput_checked (cap := cap) B cs data [] _
    (π.withPrefix prior) (suffixTape k tape) legal.threshold_nonnegative bank result
  rwa [read]

end
end Cake.Cubic
