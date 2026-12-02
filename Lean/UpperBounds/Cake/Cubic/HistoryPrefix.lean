import Cake.Cubic.RandomOracle

/-! A local trial can run under an arbitrary earlier transcript. The
induced reply policy exposes that earlier transcript to the oracle on
every request. -/

namespace Cake.Cubic

open MeasureTheory Set
noncomputable section

def History.append (before after : History) : History :=
  (before.1+after.1, fun j =>
    if before.1 ≤ j ∧ j < before.1+after.1 then after.2 (j-before.1) else before.2 j)

theorem History.measurable_append : Measurable (fun p : History × History => p.1.append p.2) := by
  refine ((measurable_of_countable (fun p : ℕ × ℕ => p.1+p.2)).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk ?_
  apply measurable_pi_lambda
  intro j
  have offset : Measurable (fun p : History × History => j-p.1.1) :=
    (measurable_of_countable (fun n : ℕ => j-n)).comp measurable_fst.fst
  have lookup : Measurable (fun z : ℕ × (ℕ → Unit ⊕ (Answer ⊕ UnitPoint)) => z.2 z.1) :=
    measurable_from_prod_countable_right (fun k => measurable_pi_apply k)
  have chosen : Measurable (fun p : History × History => p.2.2 (j-p.1.1)) :=
    lookup.comp (offset.prodMk measurable_snd.snd)
  have area : MeasurableSet {p : History × History | p.1.1 ≤ j ∧ j < p.1.1+p.2.1} :=
    (measurable_fst.fst.prodMk measurable_snd.fst) (MeasurableSet.of_discrete
      (s := {p : ℕ × ℕ | p.1 ≤ j ∧ j < p.1+p.2}))
  exact chosen.ite area ((measurable_pi_apply j).comp measurable_fst.snd)

@[simp] theorem History.append_empty (h : History) : h.append History.empty = h := by
  simp only [append, empty, Nat.add_zero]
  congr 1
  funext j
  split
  next prior => exact False.elim (by omega)
  next _ => rfl

theorem History.append_push (before after : History) (e : Answer ⊕ UnitPoint) :
    before.append (after.push e) = (before.append after).push e := by
  classical
  apply Prod.ext (by simp [append, push, Nat.add_assoc])
  funext j
  simp only [append, push, Function.update_apply]
  by_cases atEnd : j = before.1+after.1
  · subst j
    have lower : before.1 ≤ before.1+after.1 := Nat.le_add_right ..
    have upper : before.1+after.1 < before.1+(after.1+1) := by omega
    simp [lower, upper]
  · rw [if_neg atEnd]
    by_cases branch : before.1 ≤ j ∧ j < before.1+after.1
    · have longer : before.1 ≤ j ∧ j < before.1+(after.1+1) := by omega
      have old : j-before.1 ≠ after.1 := by omega
      simp [branch, longer, old]
    · have beyond : ¬(before.1 ≤ j ∧ j < before.1+(after.1+1)) := by omega
      simp [branch, beyond]

def ReplyPolicy.withPrefix {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}
    (π : ReplyPolicy v) (prior : History) : ReplyPolicy v where
  answer x := π.answer (prior.append x.1, x.2)
  measurable_answer := π.measurable_answer.comp
    ((History.measurable_append.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  legal h q := π.legal (prior.append h) q

theorem RandomProtocol.advance_append {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}
    (whole localRun : RandomProtocol ι) (π : ReplyPolicy v) (prior localHistory : History)
    (command : whole.command (prior.append localHistory) = localRun.command localHistory)
    (u : UnitPoint) :
    whole.advance π (prior.append localHistory) u =
      prior.append (localRun.advance (π.withPrefix prior) localHistory u) := by
  rw [RandomProtocol.advance, command, RandomProtocol.advance]
  rcases localRun.command localHistory with _ | (_ | _)
  · rfl
  · exact (History.append_push prior localHistory (.inr u)).symm
  · exact (History.append_push prior localHistory (.inl _)).symm

end
end Cake.Cubic
