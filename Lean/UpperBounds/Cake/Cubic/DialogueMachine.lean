import Cake.Cubic.DialogueBorel

/-! Compile a Borel deterministic dialogue into a transcript machine state.
Recorded scalar replies are the only inputs to the replay, and every ask
still costs exactly one ordinary oracle query. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory
noncomputable section

variable {ι P X : Type*}

abbrev ReplayState (P : Type*) := P × ℕ × AnswerTape

def ReplayState.start (p : P) : ReplayState P := (p, 0, fun _ => .inl 0)

def ReplayState.push (s : ReplayState P) (r : Answer) : ReplayState P :=
  (s.1, s.2.1 + 1, Function.update s.2.2 s.2.1 r)

theorem ReplayState.measurable_start [MeasurableSpace P] :
    Measurable (ReplayState.start : P → ReplayState P) :=
  measurable_id.prodMk measurable_const

theorem ReplayState.measurable_push [MeasurableSpace P] :
    Measurable (fun p : ReplayState P × Answer => p.1.push p.2) := by
  classical
  refine measurable_fst.fst.prodMk (((measurable_of_countable (fun n : ℕ => n + 1)).comp
    measurable_fst.snd.fst).prodMk ?_)
  apply measurable_pi_lambda
  intro j
  simp only [Function.update_apply]
  exact measurable_snd.ite (measurable_fst.snd.fst (measurableSet_singleton j))
    ((measurable_pi_apply j).comp measurable_fst.snd.snd)

def ReplayState.current (d : P → Dialogue ι X) (s : ReplayState P) : Dialogue ι X :=
  (d s.1).replay s.2.2 0 s.2.1

@[simp] theorem ReplayState.current_start (d : P → Dialogue ι X) (p : P) :
    (ReplayState.start p).current d = d p := rfl

theorem replay_congr (d : Dialogue ι X) {a b : AnswerTape} {s k : ℕ}
    (agree : ∀ j, s ≤ j → j < s+k → a j = b j) :
    d.replay a s k = d.replay b s k := by
  induction k generalizing d s with
  | zero => rfl
  | succ k ih =>
    rw [replay, replay, agree s le_rfl (by omega)]
    apply ih
    intro j hs hj
    exact agree j (by omega) (by omega)

theorem ReplayState.current_push (d : P → Dialogue ι X) (s : ReplayState P) (r : Answer) :
    (s.push r).current d = (s.current d).after r.reply := by
  unfold ReplayState.push ReplayState.current
  obtain ⟨p, n, a⟩ := s
  dsimp only
  rw [replay_add (d p) _ 0 n 1]
  have same : (d p).replay (Function.update a n r) 0 n = (d p).replay a 0 n := by
    apply replay_congr
    intro j _ hj
    have different : j ≠ n := by omega
    exact Function.update_of_ne (β := fun _ : ℕ => Answer) different r a
  simp [same, replay]

theorem ReplayState.measurable_observation [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    {d : P → Dialogue ι X} (borel : BorelFamily d) :
    Measurable (fun s : ReplayState P => (s.current d).observation) := by
  have arranged : Measurable (fun s : ℕ × (P × AnswerTape) =>
      ((d s.2.1).replay s.2.2 0 s.1).observation) :=
    measurable_from_prod_countable_right (borel 0)
  exact arranged.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

def ReplayState.instruction (d : P → Dialogue ι X) (s : ReplayState P) : Instruction ι :=
  (s.current d).observation.elim (fun _ => .finish) Instruction.ask

def ReplayState.result (d : P → Dialogue ι X) (s : ReplayState P) : Option X :=
  (s.current d).observation.elim some (fun _ => none)

def ReplayState.receive (s : ReplayState P) : TranscriptEvent → ReplayState P
  | .inl r => s.push r
  | .inr _ => s

theorem ReplayState.measurable_receive [MeasurableSpace P] :
    Measurable (fun p : ReplayState P × TranscriptEvent => p.1.receive p.2) := by
  let e := MeasurableEquiv.prodSumDistrib (ReplayState P) Answer UnitPoint
  convert (ReplayState.measurable_push.sumElim measurable_fst).comp e.measurable using 1
  funext p
  rcases p with ⟨_, _ | _⟩ <;> rfl

def transcriptMachine [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    (d : P → Dialogue ι X) (borel : BorelFamily d) (p : P)
    (render : X → Allocation ι) (fallback : Allocation ι) : TranscriptMachine ι (ReplayState P) where
  initial := ReplayState.start p
  instruction := ReplayState.instruction d
  instructionMeasurable := (measurable_const.sumElim (measurable_inr.comp measurable_inr)).comp
    (ReplayState.measurable_observation borel)
  receive z := z.1.receive z.2
  receiveMeasurable := ReplayState.measurable_receive
  allocation s := ((s.result d).map render).getD fallback

@[simp] theorem ReplayState.instruction_ne_draw (d : P → Dialogue ι X) (s : ReplayState P) :
    s.instruction d ≠ Instruction.draw := by
  unfold ReplayState.instruction
  cases s.current d <;> simp [observation, Instruction.finish, Instruction.ask, Instruction.draw]

theorem ReplayState.current_of_ask (d : P → Dialogue ι X) {s : ReplayState P}
    {q : Request ι} (ask : s.instruction d = Instruction.ask q) :
    ∃ next, s.current d = Dialogue.ask q.query next := by
  unfold ReplayState.instruction at ask
  rcases h : s.current d with x | ⟨request, next⟩
  · simp [h, observation, Instruction.finish, Instruction.ask] at ask
  · simp only [h, observation, Sum.elim_inr, Instruction.ask, Sum.inr.injEq] at ask
    exact ⟨next, by simp [← ask]⟩

theorem ReplayState.current_of_finish (d : P → Dialogue ι X) {s : ReplayState P}
    (done : s.instruction d = Instruction.finish) :
    ∃ x, s.current d = Dialogue.ret x := by
  unfold ReplayState.instruction at done
  rcases h : s.current d with x | ⟨q, next⟩
  · exact ⟨x, rfl⟩
  · simp [h, observation, Instruction.finish, Instruction.ask] at done

theorem transcriptMachine_reachable_checked
    [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    {d : P → Dialogue ι X} (borel : BorelFamily d) {p : P}
    (render : X → Allocation ι) (fallback : Allocation ι)
    {v : ι → Valuation} {post : X → Prop} {budget : ℕ}
    (cert : Checked v post budget (d p)) {s : ReplayState P}
    (reach : (transcriptMachine d borel p render fallback).Reachable v s) :
    s.1 = p ∧ s.2.1 ≤ budget ∧ Checked v post (budget-s.2.1) (s.current d) := by
  induction reach with
  | initial =>
    exact ⟨rfl, Nat.zero_le _, cert⟩
  | draw _ tag _ _ =>
    exact ((ReplayState.instruction_ne_draw d _) tag).elim
  | @ask s q _ tag a legal ih =>
    obtain ⟨param, bound, current⟩ := ih
    obtain ⟨next, eq⟩ := ReplayState.current_of_ask d tag
    rw [eq] at current
    generalize h : budget - s.2.1 = fuel at current
    cases current with
    | @ask k _ _ all =>
      change (s.push a).1 = p ∧ (s.push a).2.1 ≤ budget ∧
        Checked v post (budget - (s.push a).2.1) ((s.push a).current d)
      rw [ReplayState.current_push, eq]
      change s.1 = p ∧ s.2.1 + 1 ≤ budget ∧ Checked v post (budget-(s.2.1+1)) (next a.reply)
      exact ⟨param, by omega, (show budget-(s.2.1+1) = k by omega) ▸ all a.reply legal⟩

end
end Cake.NearCubic.Dialogue
