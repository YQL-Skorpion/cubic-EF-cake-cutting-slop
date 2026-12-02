import Cake.Cubic.MeasuredMachineRetry

/-! Select an oracle continuation using only a measured input parameter.
The chosen branch keeps the same public transcript. -/

namespace Cake.Cubic.TranscriptMachine.Family

open MeasureTheory Set NearCubic
open scoped Classical
noncomputable section

variable {I P Q S T : Type*} [MeasurableSpace I] [MeasurableSpace P] [MeasurableSpace Q]
  [MeasurableSpace S] [MeasurableSpace T]

def reparam (F : Family I Q S) (f : P → Q) (measured : Measurable f) : Family I P S where
  start := F.start ∘ f
  startMeasurable := F.startMeasurable.comp measured
  action p := F.action (f p.1,p.2)
  actionMeasurable := F.actionMeasurable.comp ((measured.comp measurable_fst).prodMk measurable_snd)
  update z := F.update ((f z.1.1,z.1.2),z.2)
  updateMeasurable := F.updateMeasurable.comp
    (((measured.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  output z := F.output (f z.1,z.2)

theorem specialize_reparam (F : Family I Q S) (f : P → Q) (measured : Measurable f) (p : P) :
    (F.reparam f measured).specialize p = F.specialize (f p) := rfl

def select (F : Family I P S) (G : Family I P T) (passes : Set P) (hm : MeasurableSet passes) :
    Family I P (S ⊕ T) where
  start p := if p ∈ passes then .inl (F.start p) else .inr (G.start p)
  startMeasurable :=
    (measurable_inl.comp F.startMeasurable).ite hm (measurable_inr.comp G.startMeasurable)
  action z := z.2.elim (fun s => F.action (z.1,s)) (fun t => G.action (z.1,t))
  actionMeasurable := by
    let e := MeasurableEquiv.prodSumDistrib P S T
    convert (F.actionMeasurable.sumElim G.actionMeasurable).comp e.measurable using 1
    funext z
    rcases z with ⟨_,_ | _⟩ <;> rfl
  update z := z.1.2.elim (fun s => .inl (F.update ((z.1.1,s),z.2)))
    (fun t => .inr (G.update ((z.1.1,t),z.2)))
  updateMeasurable := by
    let e := ((MeasurableEquiv.prodSumDistrib P S T).prodCongr
      (MeasurableEquiv.refl TranscriptEvent)).trans
      (MeasurableEquiv.sumProdDistrib (P × S) (P × T) TranscriptEvent)
    convert ((measurable_inl.comp F.updateMeasurable).sumElim
      (measurable_inr.comp G.updateMeasurable)).comp e.measurable using 1
    funext z
    rcases z with ⟨⟨_,_ | _⟩,_⟩ <;> rfl
  output z := z.2.elim (fun s => F.output (z.1,s)) (fun t => G.output (z.1,t))

theorem select_left_execution (F : Family I P S) (G : Family I P T) (passes : Set P) (hm : MeasurableSet passes)
    (p : P) (left : p ∈ passes) {v : I → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let localM := F.specialize p
    let globalM := (F.select G passes hm).specialize p
    let h := localM.compile.state π tape j
    globalM.compile.state π tape j = h ∧ globalM.decode h = .inl (localM.decode h) ∧
      globalM.compile.command h = localM.compile.command h := by
  let localM := F.specialize p
  let globalM := (F.select G passes hm).specialize p
  have init : globalM.initial = Sum.inl localM.initial := by
    change (if p ∈ passes then _ else _) = _
    rw [if_pos left]
    rfl
  have tag (s : S) : localM.instruction s = (localM.instruction s).rename id := by
    rcases localM.instruction s with ⟨⟩ | (⟨⟩ | (⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  have eq := localM.embedding_execution globalM measurable_id Sum.inl init tag
    (fun _ _ => rfl) π tape j
  rw [TranscriptMachine.restrict_id_eq π] at eq
  dsimp only at eq
  refine ⟨eq.1,eq.2,?_⟩
  change globalM.instruction (globalM.decode (localM.compile.state π tape j)) = _
  exact (congrArg globalM.instruction eq.2).trans rfl

theorem select_right_execution (F : Family I P S) (G : Family I P T) (passes : Set P) (hm : MeasurableSet passes)
    (p : P) (right : p ∉ passes) {v : I → Valuation} (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let localM := G.specialize p
    let globalM := (F.select G passes hm).specialize p
    let h := localM.compile.state π tape j
    globalM.compile.state π tape j = h ∧ globalM.decode h = .inr (localM.decode h) ∧
      globalM.compile.command h = localM.compile.command h := by
  let localM := G.specialize p
  let globalM := (F.select G passes hm).specialize p
  have init : globalM.initial = Sum.inr localM.initial := by
    change (if p ∈ passes then _ else _) = _
    rw [if_neg right]
    rfl
  have tag (s : T) : localM.instruction s = (localM.instruction s).rename id := by
    rcases localM.instruction s with ⟨⟩ | (⟨⟩ | (⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl
  have eq := localM.embedding_execution globalM measurable_id Sum.inr init tag
    (fun _ _ => rfl) π tape j
  rw [TranscriptMachine.restrict_id_eq π] at eq
  dsimp only at eq
  refine ⟨eq.1,eq.2,?_⟩
  change globalM.instruction (globalM.decode (localM.compile.state π tape j)) = _
  exact (congrArg globalM.instruction eq.2).trans rfl

end
end Cake.Cubic.TranscriptMachine.Family
