import Cake.Cubic.RandomOracle

/-! The first `n` individual queries record everybody's total value. This
prefix is part of the randomized execution and uses no random draws. -/

namespace Cake.Cubic.RandomProtocol

open MeasureTheory Set

noncomputable section

private def beginPoint : UnitPoint := ⟨0, by norm_num⟩
private def endPoint : UnitPoint := ⟨1, by norm_num⟩

def rootQuery {n : ℕ} (i : Fin n) : Request (Fin n) :=
  .inl (i, ⟨(beginPoint, endPoint), by norm_num [beginPoint, endPoint]⟩)

/-- `next` sees the completed prefix in the transcript and can use these
recorded totals to choose the positive rows. -/
def withRootQueries {n : ℕ} (next : RandomProtocol (Fin n)) : RandomProtocol (Fin n) where
  command h := if hi : h.1 < n then Instruction.ask (rootQuery ⟨h.1, hi⟩) else next.command h
  measurable_command := by
    classical
    let cmd (m : ℕ) := if hi : m < n then Instruction.ask (rootQuery (⟨m, hi⟩ : Fin n))
      else Instruction.finish
    have test : MeasurableSet {h : History | h.1 < n} :=
      measurable_fst (t := {m : ℕ | m < n}) (Set.to_countable _).measurableSet
    letI : DecidablePred (fun h : History => h.1 < n) := fun _ => inferInstance
    have meas : Measurable (fun h : History => if h.1 < n then cmd h.1 else next.command h) :=
      ((measurable_of_countable cmd).comp measurable_fst).ite test next.measurable_command
    convert meas using 1
    funext h
    by_cases hi : h.1 < n <;> simp [cmd, hi]
  allocation := next.allocation

def rootTotal (h : History) (i : ℕ) : ℝ :=
  match h.2 i with
  | .inr (.inl (.inl value)) => value
  | _ => 0

theorem measurable_rootTotal (i : ℕ) : Measurable (fun h => rootTotal h i) := by
  have unpack : Measurable (fun slot : Unit ⊕ (Answer ⊕ UnitPoint) =>
      match slot with
      | .inr (.inl (.inl value)) => value
      | _ => 0) :=
    measurable_const.sumElim ((measurable_id.sumElim measurable_const).sumElim measurable_const)
  exact unpack.comp ((measurable_pi_apply i).comp measurable_snd)

private theorem rootQuery_answer {n : ℕ} {v : Fin n → NearCubic.Valuation}
    (π : ReplyPolicy v) (h : History) (i : Fin n) :
    π.answer (h, rootQuery i) = .inl ((v i).mass 0 1) := by
  have exactAnswer (a : Answer) (legal : NearCubic.LegalReply v (rootQuery i).query a.reply) :
      a = .inl ((v i).mass 0 1) := by
    rcases a with value | (u | y) <;> cases legal
    rfl
  exact exactAnswer _ (π.legal h (rootQuery i))

/-- At step `m ≤ n` the transcript contains exactly the `m` expected Eval
responses. There is no condition on the tape or tie-breaking policy. -/
theorem root_prefix_recorded {n : ℕ} {v : Fin n → NearCubic.Valuation}
    (next : RandomProtocol (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) (m : ℕ) (hm : m ≤ n) :
    let h := next.withRootQueries.state π tape m
    h.1 = m ∧ ∀ i : Fin n, i.val < m → rootTotal h i.val = (v i).mass 0 1 := by
  induction m with
  | zero => exact ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    let h := next.withRootQueries.state π tape m
    obtain ⟨len, old⟩ := ih (Nat.le_of_succ_le hm)
    have hlen : h.1 = m := len
    have active : m < n := hm
    let current : Fin n := ⟨m, active⟩
    have command : next.withRootQueries.command h = Instruction.ask (rootQuery current) := by
      have bound : h.1 < n := hlen ▸ active
      simp only [withRootQueries, dif_pos bound]
      congr 2
      exact Fin.ext hlen
    rw [state, next.withRootQueries.advance_ask π command, rootQuery_answer]
    refine ⟨by simp [History.push, hlen], ?_⟩
    intro i hi
    by_cases now : i.val = m
    · have same : i = current := Fin.ext now
      subst i
      simp [History.push, rootTotal, current, hlen]
    · have earlier : i.val < m := by omega
      simpa [History.push, rootTotal, hlen, Function.update_of_ne now] using old i earlier

theorem root_totals_recorded {n : ℕ} {v : Fin n → NearCubic.Valuation}
    (next : RandomProtocol (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) (i : Fin n) :
    rootTotal (next.withRootQueries.state π tape n) i.val = (v i).mass 0 1 :=
  (root_prefix_recorded next π tape n le_rfl).2 i i.isLt

end
end Cake.Cubic.RandomProtocol
