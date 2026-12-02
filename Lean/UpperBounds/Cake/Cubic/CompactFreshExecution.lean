import Cake.Cubic.CompactFreshMachine
import Cake.Cubic.CompactFreshSafety
import Cake.Cubic.FreshDialogueFeasible

/-! Exact random-tape execution of compact equalization, with independent
fresh proposal blocks after the bin label phase. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

namespace SeedMachine

variable {ι : Type*} [MeasurableSpace ι] {v : ι → Valuation}

theorem standalone_prefix (count : ℕ) (fallback : Allocation ι) (π : ReplyPolicy v)
    (tape : RandomTape) {j : ℕ} (fits : j ≤ count) :
    let M := machine count fallback
    let r := M.decode (M.compile.state π tape j)
    r.1 = j ∧ ∀ i < j, r.2 i = tape i := by
  let M := machine count fallback
  change (M.decode (M.compile.state π tape j)).1 = j ∧
    ∀ i < j, (M.decode (M.compile.state π tape j)).2 i = tape i
  induction j with
  | zero => exact ⟨rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    obtain ⟨atTime,seen⟩ := ih (by omega)
    let h := M.compile.state π tape j
    let r := M.decode h
    have emit : M.compile.command h = Instruction.draw := by
      change M.instruction r = _
      have active : r.1 < count := by change r.1 = j at atTime; omega
      simp [M,machine,active]
    have next : M.compile.state π tape (j+1) = h.push (.inr (tape j)) := by
      rw [RandomProtocol.state, RandomProtocol.advance, emit]
      rfl
    rw [next, M.decode_push]
    change (record r (tape j)).1 = j+1 ∧ _
    change r.1 = j at atTime
    refine ⟨by simp [record,atTime], ?_⟩
    intro i within
    change Function.update r.2 r.1 (tape j) i = tape i
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ within) with rfl | before
    · simp [atTime]
    · rw [atTime,Function.update_of_ne before.ne]
      exact seen i before

theorem standalone_firstStop (count : ℕ) (fallback : Allocation ι) (π : ReplyPolicy v) (tape : RandomTape) :
    let M := machine count fallback
    M.compile.state π tape count ∈ M.compile.atFirstStop count := by
  let M := machine count fallback
  apply (M.compile.atFirstStop_iff π tape count).mpr
  constructor
  · have ready := (standalone_prefix count fallback π tape (j := count) le_rfl).1
    change (if (M.decode (M.compile.state π tape count)).1 < count then Instruction.draw
      else Instruction.finish) = Instruction.finish
    change (M.decode (M.compile.state π tape count)).1 = count at ready
    simp [ready]
  · intro j before
    have ready := (standalone_prefix count fallback π tape before.le).1
    change (if (M.decode (M.compile.state π tape j)).1 < count then Instruction.draw
      else Instruction.finish) ≠ Instruction.finish
    change (M.decode (M.compile.state π tape j)).1 = j at ready
    simp [ready,before,Instruction.draw,Instruction.finish]

theorem standalone_totalQueries (count : ℕ) (fallback : Allocation ι) (π : ReplyPolicy v) (tape : RandomTape) :
    (machine count fallback).compile.totalQueries π tape = 0 := by
  unfold RandomProtocol.totalQueries
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  change ((machine count fallback).instruction ((machine count fallback).decode _)).queryCharge = _
  simp only [machine]
  split <;> simp [Instruction.queryCharge,Instruction.draw,Instruction.finish]

end SeedMachine

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}
variable (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ) (cap : ℕ)
variable (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
variable (π : ReplyPolicy v) (tape : RandomTape)

abbrev compactFreshHorizon (fragments k cap : ℕ) : ℕ := fragments+(k*cap)*(2*(k+1)+1)

local notation "m" => out.parentFragments.length
local notation "phase" => compactFreshPhaseMachine ref scale threshold (total ref out.residue) γ cap
local notation "protocol" => compactFreshEqualizationMachine out ref scale threshold γ cap render fallback

theorem compactFreshAfterBins (j : ℕ) :
    let first := SeedMachine.machine m fallback
    let earlier := first.compile.state π tape m
    let initial := compactFreshInitial out ref γ cap (SeedMachine.tapePrefix m tape)
    let next := phase initial render fallback
    let localHistory := next.compile.state (π.withPrefix earlier) (suffixTape m tape) j
    let history := (protocol).compile.state π tape (m+j)
    history = earlier.append localHistory ∧
      (protocol).compile.command history = next.compile.command localHistory ∧
      compactFreshReadout out ref scale threshold γ cap ((protocol).decode history) =
        compactFreshResult ref (compactFreshTargets (total ref out.residue) γ)
          (FreshRoundState.checkpoint (compactFreshRound ref scale threshold (compactFreshTargets (total ref out.residue) γ)
            (γ * total ref out.residue) cap) (k*cap) (next.decode localHistory)) := by
  let A := SeedMachine.machine m fallback
  let B := phase none render fallback
  let handoff := compactFreshHandoff out ref γ cap
  let hMeas := measurable_compactFreshHandoff out ref γ cap
  let earlier := A.compile.state π tape m
  let reg := A.decode earlier
  let start := compactFreshInitial out ref γ cap (SeedMachine.tapePrefix m tape)
  let next := phase start render fallback
  let fresh := suffixTape m tape
  let hist := (protocol).compile.state π tape (m+j)
  let localHist := next.compile.state (π.withPrefix earlier) fresh j
  have boundary := SeedMachine.standalone_firstStop m fallback π tape
  have first := (A.compile.atFirstStop_iff π tape m).mp boundary
  obtain ⟨earlierEq, decoded⟩ := A.thenMachine_before B handoff hMeas π tape m first.2
  have counts := (SeedMachine.standalone_prefix m fallback π tape (j := m) le_rfl).2
  have earlierRecorded : SeedMachine.tapePrefix m reg.2 = SeedMachine.tapePrefix m tape := by
    funext i
    exact counts i i.isLt
  have nextMachine : B.withInitial (handoff reg) = next := by
    change B.withInitial (compactFreshHandoff out ref γ cap reg) = next
    unfold compactFreshHandoff
    rw [earlierRecorded]
    exact freshRounds_withInitial _ _ _ _ (k*cap) _ _
  have when : hist = (protocol).compile.continueFrom π earlier fresh j := by
    change (protocol).compile.state π tape (m+j) = _
    rw [(protocol).compile.state_add π tape m j]
    exact congrArg (fun h => (protocol).compile.continueFrom π h fresh j) earlierEq
  have progression := A.thenMachine_after B handoff hMeas π earlier reg first.1 decoded fresh j
  dsimp only at progression
  rw [nextMachine] at progression
  change (protocol).compile.continueFrom π earlier fresh j = earlier.append localHist ∧
    A.rightReady ((protocol).decode ((protocol).compile.continueFrom π earlier fresh j)) ∧
      TranscriptMachine.rightState handoff ((protocol).decode ((protocol).compile.continueFrom π earlier fresh j)) =
        next.decode localHist at progression
  rw [← when] at progression
  have command := A.thenMachine_after_command B handoff hMeas π tape m boundary fresh j
  dsimp only at command
  rw [nextMachine] at command
  change (protocol).compile.command ((protocol).compile.continueFrom π earlier fresh j) = _ at command
  rw [← when] at command
  exact ⟨progression.1, command, congrArg (fun z =>
    compactFreshResult ref (compactFreshTargets (total ref out.residue) γ)
      (FreshRoundState.checkpoint (compactFreshRound ref scale threshold _ (γ*total ref out.residue) cap)
        (k*cap) z)) progression.2.2⟩

theorem compactFresh_stopped : (protocol).compile.stopped π tape (compactFreshHorizon m k cap) := by
  unfold RandomProtocol.stopped
  rw [(compactFreshAfterBins out ref scale threshold γ cap render fallback π tape ((k*cap)*(2*(k+1)+1))).2.1]
  exact freshRounds_stopped _ _ _ _ _ _ _ _

theorem compactFresh_queryBound : (protocol).compile.totalQueries π tape ≤ (k*cap*(2*(k+1)) : ℕ) := by
  let A := SeedMachine.machine m fallback
  let B := phase none render fallback
  let earlier := A.compile.state π tape m
  let next := phase (compactFreshInitial out ref γ cap (SeedMachine.tapePrefix m tape)) render fallback
  let shifted := π.withPrefix earlier
  let fresh := suffixTape m tape
  have boundary := SeedMachine.standalone_firstStop m fallback π tape
  have split := A.thenMachine_totalQueries_split B (compactFreshHandoff out ref γ cap)
    (measurable_compactFreshHandoff out ref γ cap) π tape m boundary
  change (protocol).compile.totalQueries π tape = A.compile.totalQueries π tape +
    (protocol).compile.remainingQueries π earlier fresh at split
  have remains : (protocol).compile.remainingQueries π earlier fresh =
      next.compile.totalQueries shifted fresh := by
    unfold RandomProtocol.remainingQueries RandomProtocol.totalQueries
    apply tsum_congr
    intro j
    have first := (A.compile.atFirstStop_iff π tape m).mp boundary
    have joinedPrefix := A.thenMachine_before B (compactFreshHandoff out ref γ cap)
      (measurable_compactFreshHandoff out ref γ cap) π tape m first.2
    have joined : (protocol).compile.state π tape (m+j) = (protocol).compile.continueFrom π earlier fresh j := by
      rw [(protocol).compile.state_add π tape m j]
      exact congrArg (fun h => (protocol).compile.continueFrom π h fresh j) joinedPrefix.1
    rw [← joined]
    exact congrArg Instruction.queryCharge (compactFreshAfterBins out ref scale threshold γ cap render fallback π tape j).2.1
  have noBill : A.compile.totalQueries π tape = 0 := SeedMachine.standalone_totalQueries m fallback π tape
  rw [split, noBill, zero_add, remains]
  exact freshRounds_totalQueries_le _ _ _ _ _ _ _ _

theorem compactFreshInitial_ready {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {targets : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B targets recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (seeds : Fin m → UnitPoint) :
    (compactFreshInitial out ref γ cap seeds).Ready v ref (γ*total ref out.residue) := by
  unfold compactFreshInitial
  dsimp only
  split
  next guard =>
    intro p hp
    have same := Option.some.inj (Option.mem_def.mp hp)
    subst p
    have kOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have kPos : (0 : ℝ) < k := by linarith only [kOne]
    have γfits : γ ≤ (1 - 1 / 32) / (k : ℝ) := by
      refine guard.2.2.1.le.trans ?_
      rw [show (1 : ℝ) / (8 * (k : ℝ)) = (1 / 8) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) kPos.le
    refine ⟨cert.taggedSeedBins_checked ledger k seeds,?_,fun _ =>
      (mul_le_mul_of_nonneg_right γfits guard.1.le).trans ((le_div_iff₀ guard.1).mp (guard.2.2.2 0).1)⟩
    intro C belongs
    split at belongs
    · obtain rfl := Option.some.inj (Option.mem_def.mp belongs)
      simp [TaggedParentChart.Correct]
    · simp at belongs
  next _ => simp [CompactCheckpoint.Ready]

theorem compactFresh_pathCut {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {targets : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B targets recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (nonnegative : 0 ≤ γ) (small : γ ≤ 1)
    {j : ℕ} {i : Fin k} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (protocol).compile.command ((protocol).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let A := SeedMachine.machine m fallback
  let B := phase none render fallback
  by_cases early : j < m
  · have first := (A.compile.atFirstStop_iff π tape m).mp (SeedMachine.standalone_firstStop m fallback π tape)
    have before := A.thenMachine_before_command B (compactFreshHandoff out ref γ cap)
      (measurable_compactFreshHandoff out ref γ cap) π tape j (fun _ h => first.2 _ (h.trans_lt early))
    change (protocol).compile.command ((protocol).compile.state π tape j) = _ at before
    rw [before] at tag
    change (if (A.decode (A.compile.state π tape j)).1 < m then Instruction.draw else Instruction.finish) = _ at tag
    have measured := (SeedMachine.standalone_prefix m fallback π tape early.le).1
    change (A.decode (A.compile.state π tape j)).1 = j at measured
    simp [measured,early,Instruction.draw,Instruction.ask] at tag
  obtain ⟨step,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
  rw [(compactFreshAfterBins out ref scale threshold γ cap render fallback π tape step).2.1] at tag
  have width : 0 ≤ total ref out.residue := total_nonneg v out.residue cert.residue_sound ref
  have allTargets : ∀ z : Fin k, 0 ≤ compactFreshTargets (total ref out.residue) γ z :=
    fun _ => mul_nonneg (div_nonneg (sub_nonneg.mpr small) (by positivity)) width
  exact freshRounds_path_cut (borel_compactFreshRound ref scale threshold _ _ cap) _ _ _
    (CompactCheckpoint.Ready v ref (γ*total ref out.residue))
    (fun _ ready seed => (compactFreshRound_certified ref scale threshold _ _ allTargets (mul_nonneg nonnegative width) cap ready seed).1)
    (fun _ ready seed => (compactFreshRound_certified ref scale threshold _ _ allTargets (mul_nonneg nonnegative width) cap ready seed).2)
    _ _ _ _ (compactFreshInitial_ready out ref γ cap cert ledger _) tag

omit π tape in
theorem compactFresh_cuts_feasible {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {targets : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B targets recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (nonnegative : 0 ≤ γ) (small : γ ≤ 1)
    {h : History} (past : (protocol).compile.LegalTrace v h)
    {i : Fin k} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (tag : (protocol).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  obtain ⟨π,tape,agrees⟩ := (protocol).compile.legalTrace_executable past
  exact compactFresh_pathCut out ref scale threshold γ cap render fallback π tape cert ledger
    nonnegative small (agrees.symm ▸ tag)

end
end Cake.Cubic
