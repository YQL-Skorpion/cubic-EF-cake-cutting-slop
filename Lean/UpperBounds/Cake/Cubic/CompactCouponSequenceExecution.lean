import Cake.Cubic.CompactCouponOwnerExecution
import Cake.Cubic.MachineComposeCost

/-! Pathwise execution and stopping of the sequential compact coupon
controller. It preserves the certified physical batch over actual draws. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

variable {n q cap : ℕ} {v : Fin n → Valuation}

theorem compactCouponSequence_withInitial (B : ℕ) (cs : List (Fin n)) (p next : CompactCouponCheckpoint n q) :
    (compactCouponSequence (cap := cap) B cs p).withInitial (compactCouponEnter cs next) = compactCouponSequence B cs next := by
  induction cs with
  | nil => rfl
  | cons h cs ih =>
    have i := congrArg TranscriptMachine.instruction ih
    have r := congrArg TranscriptMachine.receive ih
    have a := congrArg TranscriptMachine.allocation ih
    simp only [TranscriptMachine.withInitial] at i r a
    simp only [compactCouponSequence,compactCouponEnter,TranscriptMachine.thenMachine,TranscriptMachine.finished,
      TranscriptMachine.withInitial,compactFreshOwnerMachine,carrySeedMachine]
    simp only [i,r,a]
    rfl

def compactCouponSequenceOutput (B : ℕ) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) : CompactCouponCheckpoint n q :=
  let M := compactCouponSequence (cap := cap) B cs p
  compactCouponSequenceRead B cs (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap * cs.length)))

theorem measurable_compactCouponSequenceOutput (B : ℕ) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) : Measurable (compactCouponSequenceOutput (cap := cap) B cs p π) :=
  (measurable_compactCouponSequenceRead B cs).comp
    ((compactCouponSequence (cap := cap) B cs p).decode_measurable.comp
      ((compactCouponSequence B cs p).compile.measurable_state π _))

theorem compactFreshOwner_none (h : Fin n) (B : ℕ) (π : ReplyPolicy v) (tape : RandomTape) :
    let M := compactFreshOwnerMachine (q := q) (cap := cap) h B none
    M.compile.stopped π tape 0 ∧ compactFreshOwnerRead h B (M.decode (M.compile.state π tape 0)) = none := by
  constructor
  · change (compactFreshOwnerMachine (q := q) (cap := cap) h B none).instruction
      (.inl (none,SeedMachine.start)) = Instruction.finish
    simp [compactFreshOwnerMachine,carrySeedMachine,TranscriptMachine.thenMachine,TranscriptMachine.finished,
      Instruction.finish,compactCheckpointAfterSeeds,transcriptMachine, ReplayState.start,
      ReplayState.instruction,ReplayState.current,compactCouponCheckpointStep,Dialogue.observation]
  · rfl

set_option maxHeartbeats 1800000 in
theorem compactCouponSequence_tail (B : ℕ) (h : Fin n) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (k j : ℕ)
    (first : let M := compactFreshOwnerMachine (cap := cap) h B p
      M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let prior := M.compile.state π tape k
    let later := compactFreshOwnerRead h B (M.decode prior)
    let whole := compactCouponSequence (cap := cap) B (h::cs) p
    let next := compactCouponSequence (cap := cap) B cs later
    let g := whole.compile.state π tape (k+j)
    let l := next.compile.state (π.withPrefix prior) (suffixTape k tape) j
    g = prior.append l ∧ whole.compile.command g = next.compile.command l ∧
      compactCouponSequenceRead B (h::cs) (whole.decode g) = compactCouponSequenceRead B cs (next.decode l) := by
  let M := compactFreshOwnerMachine (cap := cap) h B p
  let prior := M.compile.state π tape k
  let N := compactCouponSequence (cap := cap) B cs p
  let handoff : CompactCouponStage n q cap → CompactCouponSequenceState n q cap cs :=
    compactCouponEnter cs ∘ compactFreshOwnerRead h B
  have measurableHandoff : Measurable handoff := (measurable_compactCouponEnter cs).comp
    (measurable_compactFreshOwnerRead h B)
  let whole := M.thenMachine N handoff measurableHandoff
  have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
  have before := M.thenMachine_before N handoff measurableHandoff π tape k atFirst.2
  have after := M.thenMachine_after N handoff measurableHandoff π prior _ atFirst.1 before.2 (suffixTape k tape) j
  have cmd := M.thenMachine_after_command N handoff measurableHandoff π tape k first (suffixTape k tape) j
  have next := compactCouponSequence_withInitial B cs p (compactFreshOwnerRead h B (M.decode prior)) (cap := cap)
  change N.withInitial (handoff (M.decode prior)) = _ at next
  dsimp only at after cmd ⊢
  rw [next] at after cmd
  let nextM := compactCouponSequence (cap := cap) B cs (compactFreshOwnerRead h B (M.decode prior))
  let localHistory := nextM.compile.state (π.withPrefix prior) (suffixTape k tape) j
  change whole.compile.state π tape (k+j) = prior.append localHistory ∧
    whole.compile.command (whole.compile.state π tape (k+j)) = nextM.compile.command localHistory ∧
    compactCouponSequenceRead B (h::cs) (whole.decode (whole.compile.state π tape (k+j))) =
      compactCouponSequenceRead B cs (nextM.decode localHistory)
  have prefixEq : whole.compile.state π tape k = prior := before.1
  rw [whole.compile.state_add π tape k j, prefixEq]
  refine ⟨after.1,cmd,?_⟩
  have readEq (z : CompactCouponStage n q cap ⊕ CompactCouponSequenceState n q cap cs) :
      compactCouponSequenceRead B (h::cs) z = compactCouponSequenceRead B cs (TranscriptMachine.rightState handoff z) := by
    cases z <;> rfl
  rw [readEq]
  exact congrArg (compactCouponSequenceRead B cs) after.2.2

abbrev CompactCheckpointSound (v : Fin n → Valuation) (p : CompactCouponCheckpoint n q) : Prop :=
  ∀ d, p = some d → (∀ i j, 0 ≤ d.1.threshold i j) ∧ (∀ g ∈ d.2.2, Sound v g)

theorem compactFreshOwner_late (B : ℕ) (h : Fin n) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (safe : CompactCheckpointSound v p) :
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let result := compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))
    M.compile.stopped π tape (compactCouponOwnerHorizon n cap) ∧ CompactCheckpointSound v result := by
  dsimp only
  cases p with
  | none =>
    let M := compactFreshOwnerMachine (q := q) (cap := cap) h B none
    have init := compactFreshOwner_none (q := q) (cap := cap) h B π tape
    have eq := M.compile.state_freeze π tape (Nat.zero_le (compactCouponOwnerHorizon n cap)) init.1
    change M.compile.command (M.compile.state π tape (compactCouponOwnerHorizon n cap)) = Instruction.finish ∧ _
    rw [eq,init.2]
    exact ⟨init.1, by simp⟩
  | some input =>
    obtain ⟨allow,sound⟩ := safe input rfl
    have post := compactFreshOwner_success_checked (cap := cap) h B input.1 input.2.1 input.2.2 sound (allow h) π tape
    refine ⟨post.2,?_⟩
    intro next yes
    obtain ⟨picked,eq,legal⟩ := post.1 next yes
    subst next
    exact ⟨allow,fun g hg => sound g (legal.remaining g hg)⟩

set_option maxHeartbeats 2100000 in
theorem compactCouponSequence_stopped (B : ℕ) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (safe : CompactCheckpointSound v p) :
    (compactCouponSequence (cap := cap) B cs p).compile.stopped π tape (compactCouponOwnerHorizon n cap * cs.length) := by
  induction cs generalizing p π tape with
  | nil => rfl
  | cons h cs ih =>
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let W := compactCouponSequence (cap := cap) B (h::cs) p
    have stage := compactFreshOwner_late (cap := cap) B h p π tape safe
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stage.1
    have freeze := M.compile.state_freeze π tape kle ((M.compile.atFirstStop_iff π tape k).mp first).1
    let j := compactCouponOwnerHorizon n cap * cs.length
    have after := compactCouponSequence_tail B h cs p π tape k j first
    have afterSafe : CompactCheckpointSound v (compactFreshOwnerRead h B (M.decode (M.compile.state π tape k))) := by
      rw [← freeze]
      exact stage.2
    have stopped : W.compile.stopped π tape (k+j) := after.2.1.trans (ih _ _ _ afterSafe)
    have bound : k+j ≤ compactCouponOwnerHorizon n cap * (h::cs).length := by
      rw [List.length_cons,Nat.mul_succ]
      exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left kle _)
    unfold RandomProtocol.stopped
    rwa [W.compile.state_freeze π tape bound stopped]

set_option maxHeartbeats 2000000 in
theorem compactCouponSequenceOutput_cons (B : ℕ) (h : Fin n) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (safe : CompactCheckpointSound v p) (k : ℕ)
    (bound : k ≤ compactCouponOwnerHorizon n cap)
    (first : let M := compactFreshOwnerMachine (cap := cap) h B p
      M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let earlier := M.compile.state π tape k
    let result := compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))
    compactCouponSequenceOutput (cap := cap) B (h::cs) p π tape =
      compactCouponSequenceOutput (cap := cap) B cs result (π.withPrefix earlier) (suffixTape k tape) := by
  let M := compactFreshOwnerMachine (cap := cap) h B p
  let W := compactCouponSequence (cap := cap) B (h::cs) p
  let prior := M.compile.state π tape k
  let fix := compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))
  let j := compactCouponOwnerHorizon n cap * cs.length
  have freeze := M.compile.state_freeze π tape bound ((M.compile.atFirstStop_iff π tape k).mp first).1
  have exactTail := compactCouponSequence_tail B h cs p π tape k j first
  have known := (compactFreshOwner_late (cap := cap) B h p π tape safe).2
  have tailSafe : CompactCheckpointSound v (compactFreshOwnerRead h B (M.decode prior)) := by
    change CompactCheckpointSound v (compactFreshOwnerRead h B (M.decode (M.compile.state π tape k)))
    rw [← freeze]
    exact known
  have done : W.compile.stopped π tape (k+j) := exactTail.2.1.trans
    (compactCouponSequence_stopped B cs _ (π.withPrefix prior) (suffixTape k tape) tailSafe)
  have horizon : k+j ≤ compactCouponOwnerHorizon n cap * (h::cs).length := by
    rw [List.length_cons,Nat.mul_succ]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left bound _)
  have Wfreeze : (compactCouponSequence (cap := cap) B (h::cs) p).compile.state π tape
      (compactCouponOwnerHorizon n cap * (h::cs).length) = W.compile.state π tape (k+j) :=
    W.compile.state_freeze π tape horizon done
  dsimp only [compactCouponSequenceOutput]
  rw [Wfreeze,freeze]
  exact exactTail.2.2

theorem compactCouponSequenceOutput_none (B : ℕ) (cs : List (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) :
    compactCouponSequenceOutput (q := q) (cap := cap) B cs none π tape = none := by
  induction cs generalizing π tape with
  | nil => rfl
  | cons h cs ih =>
    let M := compactFreshOwnerMachine (q := q) (cap := cap) h B none
    have zero := compactFreshOwner_none (q := q) (cap := cap) h B π tape
    have first : M.compile.state π tape 0 ∈ M.compile.atFirstStop 0 :=
      (M.compile.atFirstStop_iff π tape 0).mpr ⟨zero.1,by simp⟩
    have obs := compactCouponSequenceOutput_cons B h cs (none : CompactCouponCheckpoint n q) π tape
      (by simp) 0 (Nat.zero_le _) first
    have freeze := M.compile.state_freeze π tape (Nat.zero_le (compactCouponOwnerHorizon n cap)) zero.1
    dsimp only at obs zero
    rw [freeze,zero.2] at obs
    exact obs.trans (ih _ _)

set_option maxHeartbeats 2300000 in
theorem compactCouponSequenceOutput_checked (B : ℕ) (cs : List (Fin n))
    (data : CompactPreparedCoupons n q) (awards : List (Fin n × CompactSelectedCoupon n)) (stock : List (PricedGroup n))
    (π : ReplyPolicy v) (tape : RandomTape) (threshold : ∀ i j, 0 ≤ data.threshold i j) (sound : ∀ g ∈ stock, Sound v g)
    {after : CompactPreparedCoupons n q × (List (Fin n × CompactSelectedCoupon n) × List (PricedGroup n))}
    (yes : compactCouponSequenceOutput (cap := cap) B cs (some (data,(awards,stock))) π tape = some after) :
    ∃ batch : CompactCouponBatch n, after = (data,(batch.coupons.reverse ++ awards,batch.untouched)) ∧
      CompactCouponBatchPost v data.scale data.threshold B data.target cs stock batch := by
  induction cs generalizing awards stock π tape with
  | nil =>
    change some (data,(awards,stock)) = some after at yes
    exact ⟨⟨[],stock⟩,(Option.some.inj yes).symm,CompactCouponBatchPost.empty stock sound⟩
  | cons h cs ih =>
    let input : CompactCouponCheckpoint n q := some (data,(awards,stock))
    let M := compactFreshOwnerMachine (cap := cap) h B input
    let stageResult := compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))
    have safe : CompactCheckpointSound v input := by
      intro d hd
      have eq := Option.some.inj (show some (data, (awards, stock)) = some d from hd)
      subst d
      exact ⟨threshold,sound⟩
    have stage := compactFreshOwner_success_checked (cap := cap) h B data awards stock sound (threshold h) π tape
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stage.2
    have obs := compactCouponSequenceOutput_cons B h cs input π tape safe k kle first
    change _ = compactCouponSequenceOutput B cs stageResult (π.withPrefix (M.compile.state π tape k)) (suffixTape k tape) at obs
    rw [obs] at yes
    cases next : stageResult with
    | none => simp [next,compactCouponSequenceOutput_none] at yes
    | some returned =>
      obtain ⟨coupon,eq,checked⟩ := stage.1 returned next
      subst returned
      rw [next] at yes
      obtain ⟨batch,read,cert⟩ := ih ((h,coupon)::awards) coupon.segment.trailing
        (π.withPrefix (M.compile.state π tape k)) (suffixTape k tape)
        (fun g hg => sound g (checked.remaining g hg)) yes
      refine ⟨{batch with coupons := (h,coupon)::batch.coupons},?_,CompactCouponBatchPost.prepend checked cert⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using read

end
end Cake.Cubic
