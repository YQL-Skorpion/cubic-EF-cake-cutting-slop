import Cake.Cubic.CanonicalReplies

/-! Every finite legal history is an execution prefix for a measurable
legal reply policy and a tape. Exceptional draw values and Cut plateaus
therefore remain part of exact pathwise correctness. -/

namespace Cake.Cubic

open NearCubic MeasureTheory Set
open scoped Classical
noncomputable section

local instance discreteSumSingleton {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) := by
  constructor
  intro x
  rcases x with a | b
  · simpa only [Set.image_singleton] using (measurableSet_singleton a).inl_image
  · simpa only [Set.image_singleton] using (measurableSet_singleton b).inr_image

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] {v : ι → Valuation}

def ReplyPolicy.overrideAt (π : ReplyPolicy v) (time : ℕ) (q : Request ι) (a : Answer)
    (legal : LegalReply v q.query a.reply) : ReplyPolicy v where
  answer p := if p.1.1 = time ∧ p.2 = q then a else π.answer p
  measurable_answer := by
    have test : MeasurableSet {p : History × Request ι | p.1.1 = time ∧ p.2 = q} :=
      (measurable_fst.fst (measurableSet_singleton time)).inter (measurable_snd (measurableSet_singleton q))
    exact measurable_const.ite test π.measurable_answer
  legal h request := by
    split
    next matched =>
      have eq : request = q := matched.2
      rw [eq]
      exact legal
    next _ => exact π.legal h request

theorem ReplyPolicy.overrideAt_equal (π : ReplyPolicy v) (q : Request ι) (a : Answer)
    (legal : LegalReply v q.query a.reply) (h : History) :
    (π.overrideAt h.1 q a legal).answer (h,q) = a := by
  simp [overrideAt]

theorem ReplyPolicy.overrideAt_earlier (π : ReplyPolicy v) (time : ℕ) (q : Request ι) (a : Answer)
    (legal : LegalReply v q.query a.reply) (h : History) (earlier : h.1 < time) (query : Request ι) :
    (π.overrideAt time q a legal).answer (h,query) = π.answer (h,query) := by
  simp [overrideAt, Nat.ne_of_lt earlier]

namespace RandomProtocol

omit [MeasurableSingletonClass ι] in
theorem state_length_le (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    (p.state π tape j).1 ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state, advance]
    rcases cmd : p.command (p.state π tape j) with _ | (_ | q)
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih
    · exact Nat.succ_le_succ ih

theorem state_overrideAt_prefix (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape)
    (time : ℕ) (q : Request ι) (a : Answer) (legal : LegalReply v q.query a.reply)
    {j : ℕ} (earlier : j ≤ time) : p.state (π.overrideAt time q a legal) tape j = p.state π tape j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlen := p.state_length_le π tape j
    rw [state, state, ih (Nat.le_of_succ_le earlier), advance, advance]
    rcases cmd : p.command (p.state π tape j) with _ | (_ | other)
    · rfl
    · rfl
    · change (p.state π tape j).push (.inl ((π.overrideAt time q a legal).answer (p.state π tape j, other))) = _
      rw [π.overrideAt_earlier time q a legal _ (hlen.trans_lt (Nat.lt_of_succ_le earlier))]
      rfl

/-- A statement about every executed path, for every legal measurable
policy and tape, consequently holds on every finite legal transcript. -/
theorem legalTrace_executable [Fintype ι] (p : RandomProtocol ι) {h : History} (trace : p.LegalTrace v h) :
    ∃ (π : ReplyPolicy v) (tape : RandomTape), p.state π tape h.1 = h := by
  induction trace with
  | start => exact ⟨canonicalReplyPolicy v, fun _ => ⟨0,by simp⟩, rfl⟩
  | @draw h _ command u ih =>
    obtain ⟨π, tape, exactPrefix⟩ := ih
    let future := Function.update tape h.1 u
    have same : p.state π future h.1 = h := by
      refine (p.state_congr π (fun j earlier => ?_)).trans exactPrefix
      simp [future, Function.update_of_ne (Nat.ne_of_lt earlier)]
    refine ⟨π,future,?_⟩
    change p.state π future (h.1+1) = _
    rw [state, same, advance, command]
    change h.push (.inr (future h.1)) = _
    simp [future]
  | @ask h q _ command a legal ih =>
    obtain ⟨π, tape, exactPrefix⟩ := ih
    let modified := π.overrideAt h.1 q a legal
    have same : p.state modified tape h.1 = h :=
      (p.state_overrideAt_prefix π tape h.1 q a legal le_rfl).trans exactPrefix
    refine ⟨modified,tape,?_⟩
    change p.state modified tape (h.1+1) = _
    rw [state, same, p.advance_ask modified command]
    rw [π.overrideAt_equal q a legal h]

theorem legalOnEveryTrace_of_paths [Fintype ι] (p : RandomProtocol ι)
    (good : ∀ (v : ι → Valuation) (π : ReplyPolicy v) (tape : RandomTape) (m : ℕ),
      let h := p.state π tape m
      (∀ i x a, p.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
        (p.command h = Instruction.finish → Complete (p.allocation h) ∧ IsEnvyFree v (p.allocation h))) :
    p.LegalAndSound := by
  intro v h trace
  obtain ⟨π,tape,run⟩ := p.legalTrace_executable trace
  simpa only [run] using good v π tape h.1

end RandomProtocol
end
end Cake.Cubic
