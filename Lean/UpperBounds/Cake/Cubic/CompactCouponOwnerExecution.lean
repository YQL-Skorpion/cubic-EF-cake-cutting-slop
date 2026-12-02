import Cake.Cubic.CompactCouponSequence
import Cake.Cubic.SeededDialogueSafety

/-! The dynamic coupon stage runs exactly the fixed-entry seeded dialogue
under the same legal policy, with no changes to its oracle transcript. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory
open scoped Classical
noncomputable section

variable {n q cap : ℕ}

def eraseCompactCouponCarry : CompactCouponStage n q cap → SeededState (cap+cap) (CompactCouponCheckpoint n q) :=
  Sum.elim (fun p => .inl p.2) Sum.inr

def sameCompactCouponParameter (p : CompactCouponCheckpoint n q) : CompactCouponStage n q cap → Prop :=
  Sum.elim (fun reg => reg.1 = p) (fun _ => True)

private theorem compactFreshOwner_step (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (active : p.isSome = true) (s : CompactCouponStage n q cap) (same : sameCompactCouponParameter p s) :
    (compactFreshOwnerMachine h B p).instruction s =
      (compactCouponCheckpointMachine h B p).instruction (eraseCompactCouponCarry s) ∧
    ∀ e, sameCompactCouponParameter p ((compactFreshOwnerMachine h B p).receive (s,e)) ∧
      eraseCompactCouponCarry ((compactFreshOwnerMachine h B p).receive (s,e)) =
        (compactCouponCheckpointMachine h B p).receive (eraseCompactCouponCarry s,e) := by
  rcases s with ⟨p',reg⟩ | replay
  · have eq : p' = p := same
    subst p'
    by_cases early : reg.1 < cap+cap
    · simp [compactFreshOwnerMachine,compactCouponCheckpointMachine,seededMachine,carrySeedMachine,
        TranscriptMachine.thenMachine,TranscriptMachine.finished,SeedMachine.machine,
        Instruction.draw,Instruction.finish,active,early,not_le_of_gt early,eraseCompactCouponCarry,sameCompactCouponParameter]
    · simp [compactFreshOwnerMachine,compactCouponCheckpointMachine,seededMachine,carrySeedMachine,
        TranscriptMachine.thenMachine,TranscriptMachine.finished,SeedMachine.machine,
        Instruction.draw,Instruction.finish,active,le_of_not_gt early,eraseCompactCouponCarry,sameCompactCouponParameter,
        compactCheckpointAfterSeeds,SeededState.afterSeeds,transcriptMachine]
  · exact ⟨rfl,fun _ => ⟨trivial,rfl⟩⟩

set_option maxHeartbeats 1600000 in
theorem compactFreshOwner_equiv (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (active : p.isSome = true) {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let N := compactCouponCheckpointMachine (cap := cap) h B p
    let hist := M.compile.state π tape j
    hist = N.compile.state π tape j ∧
      M.compile.command hist = N.compile.command hist ∧
      compactFreshOwnerRead h B (M.decode hist) = compactCouponCheckpointRead h B p (N.decode hist) := by
  let M := compactFreshOwnerMachine (cap := cap) h B p
  let N := compactCouponCheckpointMachine (cap := cap) h B p
  have invariant (j : ℕ) :
      let hist := M.compile.state π tape j
      hist = N.compile.state π tape j ∧ sameCompactCouponParameter p (M.decode hist) ∧
        eraseCompactCouponCarry (M.decode hist) = N.decode hist := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      let hist := M.compile.state π tape j
      obtain ⟨joint,param,read⟩ := ih
      have ports := compactFreshOwner_step h B p active (M.decode hist) param
      have cmd : M.compile.command hist = N.compile.command hist := by
        change M.instruction (M.decode hist) = N.instruction (N.decode hist)
        rw [← read]
        exact ports.1
      have next : M.compile.state π tape (j+1) = N.compile.state π tape (j+1) := by
        change M.compile.advance π hist (tape j) = N.compile.advance π (N.compile.state π tape j) (tape j)
        rw [← joint,RandomProtocol.advance,cmd]
        rfl
      refine ⟨next,?_⟩
      have step {e : TranscriptEvent} (go : M.compile.state π tape (j+1) = hist.push e) :
          sameCompactCouponParameter p (M.decode (M.compile.state π tape (j+1))) ∧
            eraseCompactCouponCarry (M.decode (M.compile.state π tape (j+1))) = N.decode (M.compile.state π tape (j+1)) := by
        rw [go,M.decode_push,N.decode_push,← read]
        exact ports.2 e
      rcases action : M.compile.command hist with _ | (_ | q)
      · have idle : M.compile.state π tape (j+1) = hist := by
          rw [RandomProtocol.state,RandomProtocol.advance,action]
          rfl
        rw [idle]
        exact ⟨param,read⟩
      · apply step
        rw [RandomProtocol.state,RandomProtocol.advance,action]
        rfl
      · apply step
        rw [RandomProtocol.state,M.compile.advance_ask π action]
  let hist := M.compile.state π tape j
  obtain ⟨joint,param,read⟩ := invariant j
  have ports := compactFreshOwner_step h B p active (M.decode hist) param
  refine ⟨joint,?_,?_⟩
  · change M.instruction (M.decode hist) = N.instruction (N.decode hist)
    rw [← read]
    exact ports.1
  · change compactFreshOwnerRead h B (M.decode hist) = compactCouponCheckpointRead h B p (N.decode hist)
    rw [← read]
    generalize value : M.decode hist = s at param ⊢
    rcases s with ⟨p',reg⟩ | replay
    · have eq : p' = p := param
      subst p'
      rfl
    · rfl

abbrev compactCouponOwnerHorizon (n cap : ℕ) := cap+cap+cap*(2*(n+1))

theorem compactFreshOwner_checked (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (active : p.isSome = true) {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape)
    (post : (Fin (cap+cap) → UnitPoint) → CompactCouponCheckpoint n q → Prop)
    (cert : ∀ seeds, Dialogue.Checked v (post seeds) (cap*(2*(n+1)))
      (compactCouponCheckpointStep h B (p,seeds))) :
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let final := M.compile.state π tape (compactCouponOwnerHorizon n cap)
    post (SeedMachine.tapePrefix (cap+cap) tape) (compactFreshOwnerRead h B (M.decode final)) ∧
      M.compile.stopped π tape (compactCouponOwnerHorizon n cap) := by
  let M := compactFreshOwnerMachine (cap := cap) h B p
  let N := compactCouponCheckpointMachine (cap := cap) h B p
  let i := compactCouponOwnerHorizon n cap
  have correct := seededOutput_checked (borel_compactCouponCheckpointStep h B) p
    (fun _ _ => ∅) (fun _ => ∅) π none tape cert
  obtain ⟨same,cmd,read⟩ := compactFreshOwner_equiv (cap := cap) h B p active π tape i
  dsimp only at same cmd read ⊢
  rw [read,same] 
  exact ⟨correct.1,cmd.trans (by rw [same]; exact correct.2)⟩

set_option maxHeartbeats 1800000 in
theorem compactCouponCheckpointStep_checked (h : Fin n) (B : ℕ) {v : Fin n → Valuation}
    (data : CompactPreparedCoupons n q) (awarded : List (Fin n × CompactSelectedCoupon n))
    (stock : List (PricedGroup n)) (known : ∀ g ∈ stock, Sound v g)
    (threshold : ∀ i, 0 ≤ data.threshold h i) (seed : Fin (cap+cap) → UnitPoint) :
    Dialogue.Checked v (fun result => ∀ after, result = some after →
      ∃ coupon, after = (data,((h,coupon) :: awarded,coupon.segment.trailing)) ∧
        CompactCyclePost v data.scale h (data.threshold h) B stock (data.target h) coupon)
      (cap*(2*(n+1))) (compactCouponCheckpointStep h B (some (data,(awarded,stock)),seed)) := by
  have read := compactCycleProposals_checked v data.scale h (data.threshold h) threshold B stock known
    (data.target h) (List.ofFn (trainingPair seed))
  rw [List.length_ofFn] at read
  unfold compactCouponCheckpointStep compactCouponOwnerDialogue
  rw [← Nat.add_zero (cap*(2*(n+1)))]
  apply read.bind
  intro result checked
  apply Dialogue.Checked.ret
  intro after rendered
  cases result with
  | none => simp at rendered
  | some chosen =>
    simp only [Option.map_some,Option.some.injEq] at rendered
    exact ⟨chosen,rendered.symm,checked chosen rfl⟩

theorem compactFreshOwner_success_checked (h : Fin n) (B : ℕ) {v : Fin n → Valuation}
    (data : CompactPreparedCoupons n q) (awarded : List (Fin n × CompactSelectedCoupon n))
    (stock : List (PricedGroup n)) (known : ∀ g ∈ stock, Sound v g)
    (threshold : ∀ i, 0 ≤ data.threshold h i) (π : ReplyPolicy v) (tape : RandomTape) :
    let M := compactFreshOwnerMachine (cap := cap) h B (some (data, (awarded,stock)))
    let result := compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))
    (∀ after, result = some after → ∃ coupon,
      after = (data,((h,coupon) :: awarded,coupon.segment.trailing)) ∧
        CompactCyclePost v data.scale h (data.threshold h) B stock (data.target h) coupon) ∧
    M.compile.stopped π tape (compactCouponOwnerHorizon n cap) :=
  compactFreshOwner_checked h B (some (data,(awarded,stock))) rfl π tape (fun _ result => ∀ after,
    result = some after → ∃ coupon, after = (data,((h,coupon) :: awarded,coupon.segment.trailing)) ∧
      CompactCyclePost v data.scale h (data.threshold h) B stock (data.target h) coupon)
    (compactCouponCheckpointStep_checked h B data awarded stock known threshold)

end
end Cake.Cubic
