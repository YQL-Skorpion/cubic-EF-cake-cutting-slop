import Cake.Cubic.DrainCompleteMachine

/-! Erasing the carried reservation data gives the standard seeded
execution on the admitted coupon branch. This comparison retains the
same public history and all legal replies. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

variable {n r : ℕ} [NeZero r] (m : ℕ)
  (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))

def eraseCouponCarry : CouponStage n r m → SeededState (n*m+n*m) (CouponData n r) :=
  Sum.map Prod.snd id

def sameCouponParameter (p : CouponData n r) : CouponStage n r m → Prop :=
  Sum.elim (fun reg => reg.1 = p) (fun _ => True)

abbrev referenceCouponMachine (p : CouponData n r) :=
  seededMachine (borel_couponRead m) p render fallback

private theorem couponStage_equiv_step (p : CouponData n r) (active : p.isSome = true)
    (state : CouponStage n r m) (same : sameCouponParameter m p state) :
    (couponStageMachine m render fallback).instruction state =
      (referenceCouponMachine m render fallback p).instruction (eraseCouponCarry m state) ∧
    ∀ e, sameCouponParameter m p ((couponStageMachine m render fallback).receive (state,e)) ∧
      eraseCouponCarry m ((couponStageMachine m render fallback).receive (state,e)) =
        (referenceCouponMachine m render fallback p).receive (eraseCouponCarry m state,e) := by
  rcases state with ⟨q,reg⟩ | replay
  · have eq : q = p := same
    subst q
    by_cases early : reg.1 < n*m+n*m
    · simp [couponStageMachine, referenceCouponMachine, seededMachine, carrySeedMachine,
        TranscriptMachine.thenMachine, TranscriptMachine.finished, SeedMachine.machine,
        Instruction.draw, Instruction.finish, active, early, not_le_of_gt early, eraseCouponCarry, sameCouponParameter]
    · simp [couponStageMachine, referenceCouponMachine, seededMachine, carrySeedMachine,
        TranscriptMachine.thenMachine, TranscriptMachine.finished, SeedMachine.machine,
        Instruction.draw, Instruction.finish, active, le_of_not_gt early, eraseCouponCarry, sameCouponParameter,
        afterCouponSeeds, SeededState.afterSeeds, transcriptMachine]
  · exact ⟨rfl, fun _ => ⟨trivial,rfl⟩⟩

theorem couponStage_equiv_run (p : CouponData n r) (active : p.isSome = true)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
    let spec := referenceCouponMachine m render fallback p
    let history := actual.compile.state π tape j
    history = spec.compile.state π tape j ∧
      sameCouponParameter m p (actual.decode history) ∧
      eraseCouponCarry m (actual.decode history) = spec.decode history := by
  let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
  let spec := referenceCouponMachine m render fallback p
  change actual.compile.state π tape j = spec.compile.state π tape j ∧
    sameCouponParameter m p (actual.decode (actual.compile.state π tape j)) ∧
    eraseCouponCarry m (actual.decode (actual.compile.state π tape j)) = spec.decode (actual.compile.state π tape j)
  induction j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    let history := actual.compile.state π tape j
    obtain ⟨joined, same, decoded⟩ := ih
    change history = spec.compile.state π tape j at joined
    change sameCouponParameter m p (actual.decode history) at same
    change eraseCouponCarry m (actual.decode history) = spec.decode history at decoded
    have ports := couponStage_equiv_step m render fallback p active (actual.decode history) same
    have commands : actual.compile.command history = spec.compile.command history := by
      change (couponStageMachine m render fallback).instruction (actual.decode history) =
        spec.instruction (spec.decode history)
      rw [← decoded]
      exact ports.1
    have next : actual.compile.state π tape (j+1) = spec.compile.state π tape (j+1) := by
      change actual.compile.advance π history (tape j) =
        spec.compile.advance π (spec.compile.state π tape j) (tape j)
      rw [← joined, RandomProtocol.advance, commands]
      rfl
    refine ⟨next, ?_⟩
    have after {e : TranscriptEvent} (jump : actual.compile.state π tape (j+1) = history.push e) :
        sameCouponParameter m p (actual.decode (actual.compile.state π tape (j+1))) ∧
          eraseCouponCarry m (actual.decode (actual.compile.state π tape (j+1))) =
            spec.decode (actual.compile.state π tape (j+1)) := by
      rw [jump, actual.decode_push, spec.decode_push, ← decoded]
      exact ports.2 e
    rcases command : actual.compile.command history with _ | (_ | q)
    · have idle : actual.compile.state π tape (j+1) = history := by
        rw [RandomProtocol.state, RandomProtocol.advance, command]
        rfl
      rw [idle]
      exact ⟨same,decoded⟩
    · apply after
      rw [RandomProtocol.state, RandomProtocol.advance, command]
      rfl
    · apply after
      rw [RandomProtocol.state, actual.compile.advance_ask π command]

theorem couponStage_output_projection (p : CouponData n r) (state : CouponStage n r m)
    (same : sameCouponParameter m p state) : couponStageOutput m state =
      SeededState.output (couponRead m) p none (eraseCouponCarry m state) := by
  rcases state with ⟨q,reg⟩ | s
  · have eq : q = p := same
    subst q
    rfl
  · rfl

theorem couponStage_command_eq (p : CouponData n r) (active : p.isSome = true)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
    let spec := referenceCouponMachine m render fallback p
    actual.compile.command (actual.compile.state π tape j) = spec.compile.command (spec.compile.state π tape j) := by
  let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
  let spec := referenceCouponMachine m render fallback p
  let history := actual.compile.state π tape j
  obtain ⟨sameHistory, same, projected⟩ := couponStage_equiv_run m render fallback p active π tape j
  change history = spec.compile.state π tape j at sameHistory
  change sameCouponParameter m p (actual.decode history) at same
  change eraseCouponCarry m (actual.decode history) = spec.decode history at projected
  have actions := (couponStage_equiv_step m render fallback p active (actual.decode history) same).1
  change (couponStageMachine m render fallback).instruction (actual.decode history) =
    spec.instruction (spec.decode (spec.compile.state π tape j))
  rw [actions, projected, sameHistory]

theorem couponStage_checked (p : CouponData n r) (active : p.isSome = true)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) {budget : ℕ}
    {post : CouponSeed n m → Option (DrainOutput n) → Prop}
    (cert : ∀ seed, Checked v (post seed) budget (couponRead m (p,seed))) :
    let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
    let history := actual.compile.state π tape (n*m+n*m+budget)
    post (SeedMachine.tapePrefix (n*m+n*m) tape) (couponStageOutput m (actual.decode history)) ∧
      actual.compile.stopped π tape (n*m+n*m+budget) := by
  let actual := (couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))
  let history := actual.compile.state π tape (n*m+n*m+budget)
  have checked := seededOutput_checked (borel_couponRead m) p render fallback π none tape cert
  obtain ⟨sameHistory, same, projected⟩ := couponStage_equiv_run m render fallback p active π tape (n*m+n*m+budget)
  change actual.compile.state π tape (n*m+n*m+budget) = _ at sameHistory
  change sameCouponParameter m p (actual.decode history) at same
  change eraseCouponCarry m (actual.decode history) = _ at projected
  have actions := (couponStage_equiv_step m render fallback p active (actual.decode history) same).1
  dsimp only
  constructor
  · rw [couponStage_output_projection m p _ same, projected, sameHistory]
    exact checked.1
  · change (couponStageMachine m render fallback).instruction (actual.decode history) = _
    rw [actions, projected, sameHistory]
    exact checked.2

theorem couponStage_rejected {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) :
    let actual := (couponStageMachine (r := r) m render fallback).withInitial (.inl (none, SeedMachine.start))
    actual.compile.stopped π tape 0 ∧ couponStageOutput m actual.initial = none := by
  constructor
  · change (couponStageMachine m render fallback).instruction (.inl (none, SeedMachine.start)) = _
    simp [couponStageMachine, carrySeedMachine, TranscriptMachine.thenMachine, TranscriptMachine.finished,
      afterCouponSeeds, transcriptMachine, ReplayState.instruction, couponRead, observation]
  · rfl

open scoped ENNReal in
theorem couponStage_queryBound (p : CouponData n r) (active : p.isSome = true)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) {budget : ℕ}
    {post : CouponSeed n m → Option (DrainOutput n) → Prop}
    (cert : ∀ seed, Checked v (post seed) budget (couponRead m (p,seed))) :
    ((couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))).compile.totalQueries π tape ≤
      (budget : ℝ≥0∞) := by
  have eq : ((couponStageMachine m render fallback).withInitial (.inl (p, SeedMachine.start))).compile.totalQueries π tape =
      (referenceCouponMachine m render fallback p).compile.totalQueries π tape := by
    unfold RandomProtocol.totalQueries
    congr 1
    funext k
    rw [couponStage_command_eq m render fallback p active π tape k]
  rw [eq]
  exact seededMachine_totalQueries_le (borel_couponRead m) p render fallback π tape
    (seededOutput_checked (borel_couponRead m) p render fallback π none tape cert).2

end
end Cake.Cubic.DrainTrialInput
