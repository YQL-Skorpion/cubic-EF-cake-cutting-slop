import Cake.Cubic.MachineComposeBounded

/-! A later history retains a measurable copy of the transcript at an
earlier stage's first stop. This allows a test of that stage after its
private state has been discarded. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped Classical
noncomputable section

namespace History

def truncate (k : ℕ) (h : History) : History :=
  (min k h.1, fun i => if i < min k h.1 then h.2 i else .inl ())

theorem measurable_truncate (k : ℕ) : Measurable (truncate k) := by
  refine ((measurable_of_countable fun j : ℕ => min k j).comp measurable_fst).prodMk ?_
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i).comp measurable_snd).ite
    (measurable_fst (MeasurableSet.of_discrete (s := {j : ℕ | i < min k j}))) measurable_const

theorem truncate_self (h : History) (emptyAfter : ∀ i, h.1 ≤ i → h.2 i = .inl ()) :
    truncate h.1 h = h := by
  apply Prod.ext (Nat.min_self _)
  funext i
  simp only [truncate,Nat.min_self]
  split
  · rfl
  · next ge => exact (emptyAfter i (Nat.le_of_not_gt ge)).symm

theorem truncate_push (h : History) (e : Answer ⊕ UnitPoint) {k : ℕ} (before : k ≤ h.1) :
    truncate k (h.push e) = truncate k h := by
  apply Prod.ext (by simp [truncate,push,min_eq_left before,min_eq_left (before.trans (Nat.le_succ _))])
  funext i
  simp only [truncate,push,min_eq_left before,min_eq_left (before.trans (Nat.le_succ _))]
  split
  · next earlier =>
      rw [Function.update_of_ne (show i ≠ h.1 by omega)]
  · rfl

end History

namespace RandomProtocol

variable {I : Type*} [MeasurableSpace I] {v : I → NearCubic.Valuation}

theorem LegalTrace.emptyAfter {p : RandomProtocol I} {h : History} (valid : p.LegalTrace v h) :
    ∀ i, h.1 ≤ i → h.2 i = .inl () := by
  induction valid with
  | start => exact fun _ _ => rfl
  | @draw h past take u ih =>
    intro i above
    change h.1 + 1 ≤ i at above
    change Function.update h.2 h.1 _ i = _
    rw [Function.update_of_ne (show i ≠ h.1 by omega)]
    exact ih i (by omega)
  | @ask h q past issue a allows ih =>
    intro i above
    change h.1 + 1 ≤ i at above
    change Function.update h.2 h.1 _ i = _
    rw [Function.update_of_ne (show i ≠ h.1 by omega)]
    exact ih i (by omega)

private theorem advance_step (p : RandomProtocol I) (π : ReplyPolicy v) (h : History) (u : UnitPoint) :
    p.advance π h u = h ∨ ∃ e, p.advance π h u = h.push e := by
  unfold advance
  rcases command : p.command h with a | (a | q)
  · exact Or.inl rfl
  · exact Or.inr ⟨.inr u,rfl⟩
  · exact Or.inr ⟨.inl (π.answer (h,q)),rfl⟩

theorem state_length_eq_of_pending (p : RandomProtocol I) (π : ReplyPolicy v) (tape : RandomTape) (k : ℕ)
    (pending : ∀ i < k, ¬ p.stopped π tape i) : (p.state π tape k).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have own := ih (fun i hi => pending i (by omega))
    change (p.advance π (p.state π tape k) (tape k)).1 = k+1
    unfold advance
    rcases choice : p.command (p.state π tape k) with u | (u | q)
    · cases u
      exact (pending k (by omega) choice).elim
    · exact congrArg Nat.succ own
    · exact congrArg Nat.succ own

theorem state_length_mono (p : RandomProtocol I) (π : ReplyPolicy v) (tape : RandomTape) :
    Monotone (fun k => (p.state π tape k).1) := by
  apply monotone_nat_of_le_succ
  intro k
  change (p.state π tape k).1 ≤ (p.advance π (p.state π tape k) (tape k)).1
  obtain same | ⟨e,same⟩ := p.advance_step π (p.state π tape k) (tape k)
  · rw [same]
  · rw [same]
    exact Nat.le_succ _

theorem truncate_state_of_length (p : RandomProtocol I) (π : ReplyPolicy v) (tape : RandomTape) {k l : ℕ}
    (before : k ≤ l) : (p.state π tape l).truncate (p.state π tape k).1 = p.state π tape k := by
  obtain ⟨shift,rfl⟩ := Nat.exists_eq_add_of_le before
  clear before
  induction shift with
  | zero =>
    exact History.truncate_self _ (p.state_legalTrace π tape k).emptyAfter
  | succ j ih =>
    have bounds : (p.state π tape k).1 ≤ (p.state π tape (k+j)).1 :=
      p.state_length_mono π tape (Nat.le_add_right ..)
    change (p.advance π (p.state π tape (k+j)) (tape (k+j))).truncate _ = _
    obtain same | ⟨e,same⟩ := p.advance_step π (p.state π tape (k+j)) (tape (k+j))
    · rwa [same]
    · rwa [same, History.truncate_push _ _ bounds]

private def firstIndex (test : ℕ → Prop) : ℕ → Option ℕ
  | 0 => if test 0 then some 0 else none
  | k+1 => (firstIndex test k).orElse (fun _ => if test (k+1) then some (k+1) else none)

private theorem firstIndex_none {test : ℕ → Prop} (bound : ℕ)
    (pending : ∀ j ≤ bound, ¬ test j) : firstIndex test bound = none := by
  induction bound with
  | zero => simp [firstIndex,pending 0 le_rfl]
  | succ k ih =>
    rw [firstIndex,ih (fun j hj => pending j (by omega))]
    simp [pending (k+1) le_rfl]

private theorem firstIndex_exact {test : ℕ → Prop} {k : ℕ} (bound : ℕ)
    (within : k ≤ bound) (stop : test k) (pending : ∀ j < k, ¬ test j) :
    firstIndex test bound = some k := by
  induction bound with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero within
    subst k
    simp [firstIndex,stop]
  | succ j ih =>
    by_cases early : k ≤ j
    · simp [firstIndex,ih early]
    · have : k = j+1 := by omega
      subst k
      rw [firstIndex,firstIndex_none j (fun i hi => pending i (by omega))]
      simp [stop]

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => MeasurableSet.of_discrete⟩

def firstStopPrefix (p : RandomProtocol I) (bound : ℕ) (h : History) : History :=
  h.truncate ((firstIndex (fun j => p.command (h.truncate j) = Instruction.finish) bound).getD bound)

theorem measurable_firstStopPrefix (p : RandomProtocol I) (bound : ℕ) : Measurable (p.firstStopPrefix bound) := by
  have tag : MeasurableSet ({Instruction.finish} : Set (Instruction I)) := by
    have shape : ({Instruction.finish} : Set (Instruction I)) = range Sum.inl := by
      ext x
      rcases x with ⟨⟩ | _ <;> simp [Instruction.finish]
    rw [shape]
    exact measurableSet_range_inl
  have test (j : ℕ) : MeasurableSet {h : History | p.command (h.truncate j) = Instruction.finish} :=
    (p.measurable_command.comp (History.measurable_truncate j)) tag
  have obs (k : ℕ) : Measurable (fun h : History =>
      firstIndex (fun j => p.command (h.truncate j) = Instruction.finish) k) := by
    induction k with
    | zero =>
      simp only [firstIndex]
      exact measurable_const.ite (test 0) measurable_const
    | succ j ih =>
      have choose : Measurable (fun h : History => if p.command (h.truncate (j+1)) = Instruction.finish then
          some (j+1) else (none : Option ℕ)) := measurable_const.ite (test (j+1)) measurable_const
      have op : Measurable (fun z : Option ℕ × Option ℕ => z.1.orElse (fun _ => z.2)) := measurable_of_countable _
      simp only [firstIndex]
      convert op.comp (ih.prodMk choose) using 1
      funext h
      change _ = _
      by_cases hit : p.command (h.truncate (j+1)) = Instruction.finish <;> simp [hit]
  have part : Measurable (fun h : History =>
      (firstIndex (fun j => p.command (h.truncate j) = Instruction.finish) bound).getD bound) :=
    (measurable_of_countable fun x : Option ℕ => x.getD bound).comp (obs bound)
  exact (measurable_from_prod_countable_right (f := fun z : ℕ × History => z.2.truncate z.1)
    (fun j => History.measurable_truncate j)).comp (part.prodMk measurable_id)

theorem firstStopPrefix_exact (p : RandomProtocol I) (π : ReplyPolicy v) (tape : RandomTape)
    {k bound : ℕ} (h : History) (within : k ≤ bound) (first : p.state π tape k ∈ p.atFirstStop k)
    (retained : ∀ j ≤ k, h.truncate j = p.state π tape j) :
    p.firstStopPrefix bound h = p.state π tape k := by
  have ⟨stop,pending⟩ := (p.atFirstStop_iff π tape k).mp first
  unfold firstStopPrefix
  rw [firstIndex_exact bound within
    (show p.command (h.truncate k) = Instruction.finish by rw [retained k le_rfl]; exact stop)
    (fun j prev => by rw [retained j prev.le]; exact pending j prev)]
  exact retained k le_rfl

end RandomProtocol

namespace TranscriptMachine

variable {I S T : Type*} [MeasurableSpace I] [MeasurableSpace S] [MeasurableSpace T]
variable {v : I → NearCubic.Valuation}

theorem firstStopPrefix_thenMachine (M : TranscriptMachine I S) (N : TranscriptMachine I T)
    (move : S → T) (measured : Measurable move) (π : ReplyPolicy v) (tape : RandomTape)
    {k bound later : ℕ} (within : k ≤ bound) (after : k ≤ later)
    (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
    M.compile.firstStopPrefix bound ((M.thenMachine N move measured).compile.state π tape later) =
      M.compile.state π tape k := by
  apply M.compile.firstStopPrefix_exact π tape _ within first
  intro j preceding
  have pending := (M.compile.atFirstStop_iff π tape k).mp first |>.2
  have earlier : ∀ i < j, ¬ M.compile.stopped π tape i := fun i lt => pending i (lt.trans_le preceding)
  have path := M.thenMachine_before N move measured π tape j earlier
  have size := M.compile.state_length_eq_of_pending π tape j earlier
  have inherited := (M.thenMachine N move measured).compile.truncate_state_of_length π tape (preceding.trans after)
  rw [path.1] at inherited
  change ((M.thenMachine N move measured).compile.state π tape later).truncate
    (M.compile.state π tape j).1 = M.compile.state π tape j at inherited
  rwa [size] at inherited

end TranscriptMachine

end
end Cake.Cubic
