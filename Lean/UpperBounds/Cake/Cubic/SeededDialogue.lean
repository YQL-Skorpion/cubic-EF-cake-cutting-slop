import Cake.Cubic.SeedMachine
import Cake.Cubic.DialogueMachine
import Cake.Cubic.DialogueFeasible

/-! Every finite seed family can be revealed before running a Borel
dialogue. The replay checks the dialogue directly against the actual
policy's replies, including when the policy sees every drawn seed. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
noncomputable section

variable {ι P X : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
variable {m : ℕ}

abbrev SeededState (m : ℕ) (P : Type*) :=
  SeedMachine.Register ⊕ ReplayState (P × (Fin m → UnitPoint))

def SeededState.afterSeeds (p : P) (r : SeedMachine.Register) :
    ReplayState (P × (Fin m → UnitPoint)) :=
  ReplayState.start (p, SeedMachine.tapePrefix m r.2)

def SeededState.replay (p : P) : SeededState m P → ReplayState (P × (Fin m → UnitPoint)) :=
  Sum.elim (SeededState.afterSeeds p) id

theorem SeededState.measurable_afterSeeds (p : P) :
    Measurable (SeededState.afterSeeds (m := m) p) :=
  ReplayState.measurable_start.comp (measurable_const.prodMk
    ((SeedMachine.measurable_tapePrefix m).comp measurable_snd))

theorem SeededState.measurable_replay (p : P) :
    Measurable (SeededState.replay (m := m) p) :=
  (SeededState.measurable_afterSeeds p).sumElim measurable_id

variable {d : P × (Fin m → UnitPoint) → Dialogue ι X} (borel : BorelFamily d)
variable (p : P) (render : X → Allocation ι) (fallback : Allocation ι)

def seededMachine : TranscriptMachine ι (SeededState m P) :=
  (SeedMachine.machine m fallback).thenMachine
    (transcriptMachine d borel (p, SeedMachine.tapePrefix m SeedMachine.start.2) render fallback)
    (SeededState.afterSeeds p) (SeededState.measurable_afterSeeds p)

local notation "M" => seededMachine borel p render fallback

def SeededState.ready (z : SeededState m P) : Prop :=
  match z with
  | .inl r => m ≤ r.1
  | .inr _ => True

private theorem seedRegister_finished {r : SeedMachine.Register} (done : m ≤ r.1) :
    r ∈ (SeedMachine.machine m fallback).finished := by
  have stop : ¬r.1 < m := Nat.not_lt.mpr done
  simp [TranscriptMachine.finished, SeedMachine.machine, stop]

theorem seededMachine_instruction {z : SeededState m P} (ready : z.ready) :
    (M).instruction z = (z.replay p).instruction d := by
  rcases z with r | s
  · exact (SeedMachine.machine m fallback).thenMachine_instruction_handoff _ _ _
      (seedRegister_finished fallback ready)
  · rfl

theorem seededMachine_receive_answer {z : SeededState m P} (ready : z.ready) (a : Answer) :
    (M).receive (z, .inl a) = .inr ((z.replay p).push a) := by
  rcases z with r | s
  · exact (SeedMachine.machine m fallback).thenMachine_receive_handoff _ _ _
      (seedRegister_finished fallback ready) (.inl a)
  · rfl

variable {v : ι → Valuation} (π : ReplyPolicy v)

theorem seededMachine_first (tape : RandomTape) :
    let z := (M).decode ((M).compile.state π tape m)
    z.ready ∧ (z.replay p).1 = (p, SeedMachine.tapePrefix m tape) ∧ (z.replay p).2.1 = 0 := by
  dsimp only
  obtain ⟨r, decoded, count, recorded⟩ := SeedMachine.register_prefix m fallback
    (transcriptMachine d borel (p, SeedMachine.tapePrefix m SeedMachine.start.2) render fallback)
    (SeededState.afterSeeds p) (SeededState.measurable_afterSeeds p) π tape (j := m) le_rfl
  change (M).decode ((M).compile.state π tape m) = _ at decoded
  rw [decoded]
  refine ⟨by change m ≤ r.1; omega, ?_, rfl⟩
  change (p, SeedMachine.tapePrefix m r.2) = (p, SeedMachine.tapePrefix m tape)
  apply Prod.ext
  · rfl
  funext i
  exact recorded i.val i.isLt

theorem seededMachine_checked (tape : RandomTape) {post : (Fin m → UnitPoint) → X → Prop}
    {cap : ℕ} (cert : ∀ u, Checked v (post u) cap (d (p,u))) {j : ℕ} (within : j ≤ cap) :
    let z := (M).decode ((M).compile.state π tape (m+j))
    z.ready ∧ Checked v (post (SeedMachine.tapePrefix m tape)) (cap-j) ((z.replay p).current d) := by
  dsimp only
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.sub_zero]
    obtain ⟨ready, param, count⟩ := seededMachine_first borel p render fallback π tape
    refine ⟨ready, ?_⟩
    change Checked v _ _ (((d (((M).decode ((M).compile.state π tape m)).replay p).1).replay _ 0 _))
    rw [param, count]
    exact cert _
  | succ j ih =>
    let history := (M).compile.state π tape (m+j)
    let z := (M).decode history
    let s := z.replay p
    obtain ⟨ready, valid⟩ := ih (by omega)
    have command : (M).compile.command history = s.instruction d :=
      seededMachine_instruction borel p render fallback ready
    change ((M).decode ((M).compile.advance π history (tape (m+j)))).ready ∧
      Checked v _ (cap-(j+1)) ((((M).decode ((M).compile.advance π history (tape (m+j)))).replay p).current d)
    rcases h : s.current d with x | ⟨q,next⟩
    · have done : (M).compile.command history = Instruction.finish := by
        rw [command]
        simp [ReplayState.instruction, h, observation]
      rw [(M).compile.advance_finish π done]
      change z.ready ∧ Checked v _ (cap-(j+1)) (s.current d)
      change Checked v _ (cap-j) (s.current d) at valid
      rw [h] at valid ⊢
      generalize k : cap-j = fuel at valid
      cases valid with
      | ret good => exact ⟨ready, .ret good⟩
    · let request := Request.ofQuery q
      have ask : (M).compile.command history = Instruction.ask request := by
        rw [command]
        simp [ReplayState.instruction, h, observation, request]
      rw [(M).compile.advance_ask π ask, (M).decode_push,
        seededMachine_receive_answer borel p render fallback ready]
      change True ∧ Checked v _ (cap-(j+1)) ((s.push _).current d)
      rw [ReplayState.current_push, h]
      change Checked v _ (cap-j) (s.current d) at valid
      rw [h] at valid
      generalize k : cap-j = fuel at valid
      cases valid with
      | @ask left _ _ all =>
        have legal := π.legal history request
        change LegalReply v request.query _ at legal
        rw [show request.query = q from Request.query_ofQuery q] at legal
        refine ⟨trivial, ?_⟩
        exact (show cap-(j+1) = left by omega) ▸ all _ legal

def SeededState.output (d : P × (Fin m → UnitPoint) → Dialogue ι X) (p : P)
    (default : X) (z : SeededState m P) : X :=
  ((z.replay p).current d).observation.elim id (fun _ => default)

def seededOutput (default : X) (cap : ℕ) (tape : RandomTape) : X :=
  SeededState.output d p default ((M).decode ((M).compile.state π tape (m+cap)))

theorem measurable_seededOutput (default : X) (cap : ℕ) :
    Measurable (seededOutput borel p render fallback π default cap) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation borel)).comp
    ((SeededState.measurable_replay p).comp ((M).decode_measurable.comp
      ((M).compile.measurable_state π (m+cap))))

theorem seededOutput_checked (default : X) (tape : RandomTape) {post : (Fin m → UnitPoint) → X → Prop}
    {cap : ℕ} (cert : ∀ u, Checked v (post u) cap (d (p,u))) :
    post (SeedMachine.tapePrefix m tape) (seededOutput borel p render fallback π default cap tape) ∧
      (M).compile.stopped π tape (m+cap) := by
  let h := (M).compile.state π tape (m+cap)
  let z := (M).decode h
  let s := z.replay p
  obtain ⟨ready, valid⟩ := seededMachine_checked borel p render fallback π tape cert le_rfl
  change Checked v _ (cap-cap) (s.current d) at valid
  rw [Nat.sub_self] at valid
  obtain ⟨x, eq, good⟩ : ∃ x, s.current d = Dialogue.ret x ∧ post (SeedMachine.tapePrefix m tape) x := by
    generalize eq : s.current d = D at valid
    cases valid with
    | ret good => exact ⟨_, rfl, good⟩
  constructor
  · change post _ ((s.current d).observation.elim id (fun _ => default))
    simpa only [eq, observation, Sum.elim_inl, id_eq] using good
  · change (M).instruction z = Instruction.finish
    rw [seededMachine_instruction borel p render fallback ready]
    change s.instruction d = Instruction.finish
    simp [ReplayState.instruction, eq, observation]

end
end Cake.NearCubic.Dialogue
