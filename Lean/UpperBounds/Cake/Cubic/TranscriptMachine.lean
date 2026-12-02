import Cake.Cubic.RandomOracle

/-! A compiler from measurable state updates to the transcript-only
Robertson–Webb model. It reveals a random coordinate solely when the state
machine requests its next draw. -/

namespace Cake.Cubic

open MeasureTheory
noncomputable section

abbrev TranscriptEvent := Answer ⊕ UnitPoint

structure TranscriptMachine (ι S : Type*) [MeasurableSpace ι] [MeasurableSpace S] where
  initial : S
  instruction : S → Instruction ι
  instructionMeasurable : Measurable instruction
  receive : S × TranscriptEvent → S
  receiveMeasurable : Measurable receive
  allocation : S → Allocation ι

namespace TranscriptMachine

variable {ι S : Type*} [MeasurableSpace ι] [MeasurableSpace S]

private def consume (M : TranscriptMachine ι S) (s : S) : Unit ⊕ TranscriptEvent → S
  | .inl _ => s
  | .inr e => M.receive (s, e)

private theorem measurable_consume (M : TranscriptMachine ι S) :
    Measurable (fun x : S × (Unit ⊕ TranscriptEvent) => M.consume x.1 x.2) := by
  let e := MeasurableEquiv.prodSumDistrib S Unit TranscriptEvent
  have h := (measurable_fst.sumElim M.receiveMeasurable).comp e.measurable
  convert h using 1
  funext y
  rcases y with ⟨_, _ | _⟩ <;> rfl

private def decodeSlots (M : TranscriptMachine ι S) (slots : ℕ → Unit ⊕ TranscriptEvent) : ℕ → S
  | 0 => M.initial
  | n + 1 => M.consume (decodeSlots M slots n) (slots n)

private theorem decodeSlots_measurable (M : TranscriptMachine ι S) (n : ℕ) :
    Measurable (fun slots => M.decodeSlots slots n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact M.measurable_consume.comp (ih.prodMk (measurable_pi_apply n))

private theorem decodeSlots_congr (M : TranscriptMachine ι S) {a b : ℕ → Unit ⊕ TranscriptEvent}
    {n : ℕ} (agrees : ∀ j < n, a j = b j) : M.decodeSlots a n = M.decodeSlots b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decodeSlots, decodeSlots, ih (fun j hj => agrees j (Nat.lt_succ_of_lt hj)), agrees n (Nat.lt_succ_self n)]

def decode (M : TranscriptMachine ι S) (h : History) : S := M.decodeSlots h.2 h.1

theorem decode_of_same_updates {κ : Type*} [MeasurableSpace κ] (M : TranscriptMachine ι S)
    (N : TranscriptMachine κ S) (initial : M.initial = N.initial)
    (receive : M.receive = N.receive) (h : History) : M.decode h = N.decode h := by
  obtain ⟨length, slots⟩ := h
  change M.decodeSlots slots length = N.decodeSlots slots length
  induction length with
  | zero => exact initial
  | succ k ih =>
    simp only [decodeSlots, ih]
    rcases slots k with _ | _ <;> simp [consume, receive]

theorem decode_measurable (M : TranscriptMachine ι S) : Measurable M.decode :=
  measurable_from_prod_countable_right fun n => M.decodeSlots_measurable n

theorem decode_push (M : TranscriptMachine ι S) (h : History) (e : TranscriptEvent) :
    M.decode (h.push e) = M.receive (M.decode h, e) := by
  change M.consume (M.decodeSlots (Function.update h.2 h.1 (.inr e)) h.1)
    (Function.update h.2 h.1 (.inr e) h.1) = _
  rw [Function.update_self, M.decodeSlots_congr (fun j hj => Function.update_of_ne hj.ne _ _), consume]
  rfl

def compile (M : TranscriptMachine ι S) : RandomProtocol ι where
  command := M.instruction ∘ M.decode
  measurable_command := M.instructionMeasurable.comp M.decode_measurable
  allocation := M.allocation ∘ M.decode

/-- A machine state reached by some finite legal transcript. This includes
every sequence of draws in the unit interval. -/
inductive Reachable (M : TranscriptMachine ι S) (v : ι → NearCubic.Valuation) : S → Prop where
  | initial : Reachable M v M.initial
  | draw {s} (before : Reachable M v s) (command : M.instruction s = Instruction.draw) (u : UnitPoint) :
      Reachable M v (M.receive (s, .inr u))
  | ask {s q} (before : Reachable M v s) (command : M.instruction s = Instruction.ask q) (a : Answer)
      (legal : NearCubic.LegalReply v q.query a.reply) : Reachable M v (M.receive (s, .inl a))

theorem decode_reachable (M : TranscriptMachine ι S) {v : ι → NearCubic.Valuation} {h : History}
    (legal : M.compile.LegalTrace v h) : M.Reachable v (M.decode h) := by
  induction legal with
  | start => exact .initial
  | draw _ tag u ih =>
    rw [M.decode_push]
    exact .draw ih tag u
  | ask _ tag a valid ih =>
    rw [M.decode_push]
    exact .ask ih tag a valid

theorem compile_sound (M : TranscriptMachine ι S)
    (sound : ∀ v s, M.Reachable v s →
      (∀ i x a, M.instruction s = Instruction.ask (.inr (i, x, a)) → a.val ≤ (v i).mass x.val 1) ∧
      (M.instruction s = Instruction.finish → Complete (M.allocation s) ∧ NearCubic.IsEnvyFree v (M.allocation s))) :
    M.compile.LegalAndSound := by
  intro v h trace
  exact sound v (M.decode h) (M.decode_reachable trace)

end TranscriptMachine
end
end Cake.Cubic
