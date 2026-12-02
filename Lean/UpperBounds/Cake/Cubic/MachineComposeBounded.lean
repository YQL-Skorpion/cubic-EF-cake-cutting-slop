import Cake.Cubic.MachineComposeCost

/-! A finite physical handoff preserves a bounded horizon and permits a
sum of pre- and post-handoff rejection probabilities. These estimates
hold for an arbitrary legal policy observing the entire prior trace. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

namespace RandomProtocol

variable {I : Type*} [MeasurableSpace I] {v : I → NearCubic.Valuation}

theorem state_eq_at_later_stop (p : RandomProtocol I) (π : ReplyPolicy v) (tape : RandomTape) {j l : ℕ}
    (before : j ≤ l) (stop : p.stopped π tape j) : p.state π tape l = p.state π tape j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le before
  rw [p.state_add_eq_runWindow π, p.runWindow_of_finished π _ _ _ stop]

end RandomProtocol

namespace TranscriptMachine

variable {I S T : Type*} [MeasurableSpace I] [MeasurableSpace S] [MeasurableSpace T]
variable {v : I → NearCubic.Valuation} (M : TranscriptMachine I S) (N : TranscriptMachine I T)
variable (move : S → T) (measured : Measurable move) (π : ReplyPolicy v)

local notation "R" => M.thenMachine N move measured

theorem thenMachine_at_later_phase (tape : RandomTape) (j l : ℕ)
    (first : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
    let h := M.compile.state π tape j
    let next := N.withInitial (move (M.decode h))
    let hLocal := next.compile.state (π.withPrefix h) (suffixTape j tape) l
    let hGlobal := (R).compile.state π tape (j+l)
    (R).compile.command hGlobal = next.compile.command hLocal ∧
      rightState move ((R).decode hGlobal) = next.decode hLocal := by
  let h := M.compile.state π tape j
  have stop := (M.compile.atFirstStop_iff π tape j).mp first
  have before := M.thenMachine_before N move measured π tape j stop.2
  have joined : (R).compile.state π tape (j+l) = (R).compile.continueFrom π h (suffixTape j tape) l := by
    rw [(R).compile.state_add π tape j l, before.1]
    rfl
  rw [joined]
  exact ⟨M.thenMachine_after_command N move measured π tape j first (suffixTape j tape) l,
    (M.thenMachine_after N move measured π h (M.decode h) stop.1 before.2 (suffixTape j tape) l).2.2⟩

def FirstStopTail (a b : ℕ) : Prop :=
  ∀ j ≤ a, ∀ tape, M.compile.state π tape j ∈ M.compile.atFirstStop j → ∀ fresh,
    let h := M.compile.state π tape j
    (N.withInitial (move (M.decode h))).compile.stopped (π.withPrefix h) fresh b

theorem thenMachine_stopped_add (a b : ℕ) (firstStops : ∀ tape, M.compile.stopped π tape a)
    (tailStops : FirstStopTail M N move π a b) (tape : RandomTape) : (R).compile.stopped π tape (a+b) := by
  obtain ⟨j,within,first⟩ := M.compile.some_first_stop π tape (firstStops tape)
  have tailDone := tailStops j within tape first (suffixTape j tape)
  have run := M.thenMachine_at_later_phase N move measured π tape j b first
  have done : (R).compile.stopped π tape (j+b) := by
    unfold RandomProtocol.stopped at tailDone ⊢
    rw [run.1]
    exact tailDone
  have same := (R).compile.state_eq_at_later_stop π tape (show j+b ≤ a+b by omega) done
  unfold RandomProtocol.stopped at *
  rwa [same]

theorem thenMachine_bounded_rejection_history (a b : ℕ) (firstStops : ∀ tape, M.compile.stopped π tape a)
    (tailStops : FirstStopTail M N move π a b) (firstPass : History → Bool) (secondPass : T → Bool)
    (fMeasured : Measurable firstPass) (sMeasured : Measurable secondPass) {failure : ℝ≥0∞}
    (sections : ∀ j ≤ a, ∀ tape, M.compile.state π tape j ∈ M.compile.atFirstStop j →
      let h := M.compile.state π tape j
      firstPass h = true →
      let next := N.withInitial (move (M.decode h))
      tapeLaw {fresh | secondPass (next.decode (next.compile.state (π.withPrefix h) fresh b)) ≠ true} ≤ failure) :
    tapeLaw {tape | secondPass (rightState move ((R).decode ((R).compile.state π tape (a+b)))) ≠ true} ≤
      tapeLaw {tape | firstPass (M.compile.state π tape a) ≠ true} + failure := by
  let early : Set RandomTape := {tape | firstPass (M.compile.state π tape a) ≠ true}
  let failed : Set RandomTape := {tape | secondPass (rightState move ((R).decode ((R).compile.state π tape (a+b)))) ≠ true}
  let good : Set History := {h | firstPass h = true}
  let late : Set (History × RandomTape) := {p |
    secondPass (rightState move ((R).decode ((R).compile.continueFrom π p.1 p.2 b))) ≠ true}
  have goodMeasured : MeasurableSet good := fMeasured (measurableSet_singleton true)
  have lateMeasured : MeasurableSet late := by
    have obs : Measurable (fun p : History × RandomTape =>
        secondPass (rightState move ((R).decode ((R).compile.continueFrom π p.1 p.2 b)))) :=
      sMeasured.comp ((measured.sumElim measurable_id).comp ((R).decode_measurable.comp ((R).compile.measurable_continueFrom π b)))
    exact (obs (measurableSet_singleton true)).compl
  apply M.compile.handoff_failure_le π a early failed late lateMeasured good goodMeasured
  · intro tape failureHere
    by_cases bad : tape ∈ early
    · exact Or.inl bad
    · obtain ⟨j,within,first⟩ := M.compile.some_first_stop π tape (firstStops tape)
      have tailDone := tailStops j within tape first (suffixTape j tape)
      have run := M.thenMachine_at_later_phase N move measured π tape j b first
      have done : (R).compile.stopped π tape (j+b) := by
        unfold RandomProtocol.stopped at tailDone ⊢
        rw [run.1]
        exact tailDone
      have stable := (R).compile.state_eq_at_later_stop π tape (show j+b ≤ a+b by omega) done
      have before := M.thenMachine_before N move measured π tape j ((M.compile.atFirstStop_iff π tape j).mp first).2
      have joined : (R).compile.state π tape (a+b) =
          (R).compile.continueFrom π (M.compile.state π tape j) (suffixTape j tape) b := by
        rw [stable,(R).compile.state_add π tape j b,before.1]
        rfl
      refine Or.inr ⟨j,within,first,?_⟩
      change secondPass (rightState move ((R).decode ((R).compile.continueFrom π
        (M.compile.state π tape j) (suffixTape j tape) b))) ≠ true
      rw [← joined]
      exact failureHere
  · intro j within tape first hEarly
    let h := M.compile.state π tape j
    have atStop := (M.compile.atFirstStop_iff π tape j).mp first
    have before := M.thenMachine_before N move measured π tape j atStop.2
    have accepted : firstPass h = true := by
      have eq := M.compile.state_eq_at_later_stop π tape within atStop.1
      change ¬ firstPass (M.compile.state π tape a) ≠ true at hEarly
      rw [eq] at hEarly
      exact not_not.mp hEarly
    have chance := sections j within tape first accepted
    refine (measure_mono (t := {fresh | _}) ?_).trans chance
    intro fresh reject
    have continued := M.thenMachine_after N move measured π h (M.decode h) atStop.1 before.2 fresh b
    change secondPass (rightState move ((R).decode ((R).compile.continueFrom π h fresh b))) ≠ true at reject
    rwa [continued.2.2] at reject
  · intro j within tape first
    have eq := M.compile.state_eq_at_later_stop π tape within ((M.compile.atFirstStop_iff π tape j).mp first).1
    change ¬ firstPass (M.compile.state π tape a) ≠ true ↔
      firstPass (M.compile.state π tape j) = true
    rw [eq,not_not]

theorem thenMachine_bounded_rejection (a b : ℕ) (firstStops : ∀ tape, M.compile.stopped π tape a)
    (tailStops : FirstStopTail M N move π a b) (firstPass : S → Bool) (secondPass : T → Bool)
    (fMeasured : Measurable firstPass) (sMeasured : Measurable secondPass) {failure : ℝ≥0∞}
    (sections : ∀ j ≤ a, ∀ tape, M.compile.state π tape j ∈ M.compile.atFirstStop j →
      let h := M.compile.state π tape j
      firstPass (M.decode h) = true →
      let next := N.withInitial (move (M.decode h))
      tapeLaw {fresh | secondPass (next.decode (next.compile.state (π.withPrefix h) fresh b)) ≠ true} ≤ failure) :
    tapeLaw {tape | secondPass (rightState move ((R).decode ((R).compile.state π tape (a+b)))) ≠ true} ≤
      tapeLaw {tape | firstPass (M.decode (M.compile.state π tape a)) ≠ true} + failure :=
  M.thenMachine_bounded_rejection_history N move measured π a b firstStops tailStops (firstPass ∘ M.decode)
    secondPass (fMeasured.comp M.decode_measurable) sMeasured sections

theorem thenMachine_path_post (post : T → Prop)
    (left : ∀ tape j i x a,
      M.compile.command (M.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1)
    (right : ∀ j tape, M.compile.state π tape j ∈ M.compile.atFirstStop j → ∀ fresh l,
      let h := M.compile.state π tape j
      let next := N.withInitial (move (M.decode h))
      let observed := next.compile.state (π.withPrefix h) fresh l
      (∀ i x a, next.compile.command observed = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
        (next.compile.command observed = Instruction.finish → post (next.decode observed)))
    (tape : RandomTape) (n : ℕ) :
    let h := (R).compile.state π tape n
    (∀ i x a, (R).compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
      ((R).compile.command h = Instruction.finish → post (rightState move ((R).decode h))) := by
  by_cases ready : ∃ j ≤ n, M.compile.stopped π tape j
  · obtain ⟨j,within,done⟩ := ready
    obtain ⟨k,before,first⟩ := M.compile.some_first_stop π tape done
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (before.trans within)
    have run := M.thenMachine_at_later_phase N move measured π tape k l first
    have certified := right k tape first (suffixTape k tape) l
    dsimp only
    rw [run.1,run.2]
    exact certified
  · have pending (j : ℕ) (within : j ≤ n) : ¬M.compile.stopped π tape j :=
      fun stop => ready ⟨j,within,stop⟩
    dsimp only
    rw [M.thenMachine_before_command N move measured π tape n pending]
    exact ⟨left tape n,fun finish => (pending n le_rfl finish).elim⟩

end TranscriptMachine
end
end Cake.Cubic
