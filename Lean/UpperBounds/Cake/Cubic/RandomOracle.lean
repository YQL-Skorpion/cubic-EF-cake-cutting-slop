import Cake.NearCubic.Oracle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! A measurable transcript model of randomized Robertson–Webb protocols. The
ordinary scalar calls and their legal replies are those of `NearCubic.Oracle`.
Each transition has a fresh uniform draw available. Only a draw instruction
reveals it. Query instructions reveal one reply and charge one query. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev RandomTape := ℕ → UnitPoint

/-- Uniform Lebesgue probability on the public unit interval. -/
def uniformUnit : Measure UnitPoint := volume.comap Subtype.val

instance : IsProbabilityMeasure uniformUnit where
  measure_univ := by
    have emb : MeasurableEmbedding (Subtype.val : UnitPoint → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [uniformUnit, Measure.comap_apply _ emb.injective (fun _ => emb.measurableSet_image.mpr)
      _ MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num

/-- The coordinates are independent, with law `uniformUnit` in each coordinate. -/
def tapeLaw : Measure RandomTape := Measure.infinitePi fun (_ : ℕ) => uniformUnit

instance : IsProbabilityMeasure tapeLaw := by
  unfold tapeLaw
  infer_instance

theorem tapeLaw_coordinate (m : ℕ) : tapeLaw.map (fun tape => tape m) = uniformUnit :=
  Measure.infinitePi_map_eval _ m

theorem tapeLaw_independent :
    ProbabilityTheory.iIndepFun (fun (m : ℕ) (tape : RandomTape) => tape m) tapeLaw :=
  ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (u : UnitPoint) => u) (fun _ => measurable_id)

/-- An evaluation request carries ordered endpoints. The two payloads encode
ordinary Eval and Cut respectively. -/
abbrev Request (ι : Type*) :=
  (ι × {xy : UnitPoint × UnitPoint // xy.1.val ≤ xy.2.val}) ⊕
    (ι × UnitPoint × IntervalRW.RequestedValue)

def Request.query {ι : Type*} : Request ι → IntervalRW.Query ι
  | .inl (i, xy) => .eval i xy.val.1 xy.val.2 xy.property
  | .inr (i, x, a) => .cut i x a

/-- Eval value, failed Cut, and successful Cut respectively. -/
abbrev Answer := ℝ ⊕ (Unit ⊕ ℝ)

def Answer.reply : Answer → IntervalRW.Reply
  | .inl v => .value v
  | .inr (.inl _) => .cut none
  | .inr (.inr y) => .cut (some y)

/-- A transcript contains a finite initial block of replies and revealed draws.
Its length and empty slots are public. The initial state has every slot empty. -/
abbrev History := ℕ × (ℕ → Unit ⊕ (Answer ⊕ UnitPoint))

def History.empty : History := (0, fun _ => .inl ())

def History.push (h : History) (e : Answer ⊕ UnitPoint) : History :=
  (h.1 + 1, Function.update h.2 h.1 (.inr e))

theorem History.measurable_push : Measurable (fun p : History × (Answer ⊕ UnitPoint) =>
    p.1.push p.2) := by
  refine (measurable_of_countable (fun n : ℕ => n + 1)).comp measurable_fst.fst |>.prodMk ?_
  apply measurable_pi_lambda
  intro j
  classical
  simp only [Function.update_apply]
  exact (measurable_inr.comp measurable_snd).ite
    (measurable_fst.fst (measurableSet_singleton j))
    ((measurable_pi_apply j).comp measurable_fst.snd)

/-- The tags are return, reveal a uniform draw, and ask one ordinary query. -/
abbrev Instruction (ι : Type*) := Unit ⊕ (Unit ⊕ Request ι)

namespace Instruction

def finish {ι : Type*} : Instruction ι := .inl ()

def draw {ι : Type*} : Instruction ι := .inr (.inl ())

def ask {ι : Type*} (q : Request ι) : Instruction ι := .inr (.inr q)

def queryCharge {ι : Type*} : Instruction ι → ℝ≥0∞
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr _) => 1

theorem measurable_queryCharge {ι : Type*} [MeasurableSpace ι] :
    Measurable (@queryCharge ι) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

end Instruction

structure RandomProtocol (ι : Type*) [MeasurableSpace ι] where
  command : History → Instruction ι
  measurable_command : Measurable command
  allocation : History → Allocation ι

/-- The policy can see the past and the current request. It has no argument
through which it can read a future random draw. -/
structure ReplyPolicy {ι : Type*} [MeasurableSpace ι] (v : ι → NearCubic.Valuation) where
  answer : History × Request ι → Answer
  measurable_answer : Measurable answer
  legal : ∀ h q, NearCubic.LegalReply v q.query (answer (h, q)).reply

namespace RandomProtocol

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}

private def transition (π : ReplyPolicy v) (x : History × UnitPoint) : Instruction ι → History
  | .inl _ => x.1
  | .inr (.inl _) => x.1.push (.inr x.2)
  | .inr (.inr q) => x.1.push (.inl (π.answer (x.1, q)))

private theorem measurable_transition (π : ReplyPolicy v) :
    Measurable (fun x : (History × UnitPoint) × Instruction ι => transition π x.1 x.2) := by
  let E := History × UnitPoint
  let outer := MeasurableEquiv.prodSumDistrib E Unit (Unit ⊕ Request ι)
  let inner := MeasurableEquiv.prodSumDistrib E Unit (Request ι)
  have read : Measurable (fun x : E × Unit => x.1.1.push (.inr x.1.2)) :=
    History.measurable_push.comp (measurable_fst.fst.prodMk (measurable_inr.comp measurable_fst.snd))
  have ask : Measurable (fun x : E × Request ι => x.1.1.push (.inl (π.answer (x.1.1, x.2)))) :=
    History.measurable_push.comp (measurable_fst.fst.prodMk
      (measurable_inl.comp (π.measurable_answer.comp (measurable_fst.fst.prodMk measurable_snd))))
  convert (measurable_fst.fst.sumElim ((read.sumElim ask).comp inner.measurable)).comp
    outer.measurable using 1
  funext x
  rcases x with ⟨x, u | (u | q)⟩ <;> rfl

def advance (p : RandomProtocol ι) (π : ReplyPolicy v) (h : History) (u : UnitPoint) : History :=
  transition π (h, u) (p.command h)

theorem advance_finish (p : RandomProtocol ι) (π : ReplyPolicy v) {h : History}
    (done : p.command h = Instruction.finish) (u : UnitPoint) : p.advance π h u = h := by
  simp [advance, done, Instruction.finish, transition]

theorem advance_ask (p : RandomProtocol ι) (π : ReplyPolicy v) {h : History} {q : Request ι}
    (ask : p.command h = Instruction.ask q) (u : UnitPoint) :
    p.advance π h u = h.push (.inl (π.answer (h, q))) := by
  simp [advance, ask, Instruction.ask, transition]

theorem measurable_advance (p : RandomProtocol ι) (π : ReplyPolicy v) :
    Measurable (fun x : History × UnitPoint => p.advance π x.1 x.2) :=
  (measurable_transition π).comp (measurable_id.prodMk (p.measurable_command.comp measurable_fst))

/-- Idle after return. Only a draw instruction passes the current coordinate
to the transcript. In particular, a reply policy cannot observe skipped draws. -/
def state (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) : ℕ → History
  | 0 => .empty
  | m + 1 => p.advance π (state p π tape m) (tape m)

theorem measurable_state (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ) :
    Measurable (fun tape => p.state π tape m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih => exact (p.measurable_advance π).comp (ih.prodMk (measurable_pi_apply m))

/-- An execution prefix depends exclusively on already-used tape coordinates. -/
theorem state_congr (p : RandomProtocol ι) (π : ReplyPolicy v) {a b : RandomTape} {m : ℕ}
    (agree : ∀ j < m, a j = b j) : p.state π a m = p.state π b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [state]
    rw [ih (fun j hj => agree j (Nat.lt_succ_of_lt hj)), agree m (Nat.lt_succ_self m)]

private def extendPrefix (m : ℕ) (a : ↥(Finset.range m) → UnitPoint) : RandomTape :=
  fun j => if h : j ∈ Finset.range m then a ⟨j, h⟩ else ⟨0, by norm_num⟩

private theorem measurable_extendPrefix (m : ℕ) : Measurable (extendPrefix m) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j ∈ Finset.range m
  · simpa only [extendPrefix, dif_pos h] using measurable_pi_apply (⟨j, h⟩ : ↥(Finset.range m))
  · simp only [extendPrefix, dif_neg h]
    exact measurable_const

/-- Any unused finite block of tape coordinates is independent of the current
transcript, even with an adaptive legal reply policy. -/
theorem state_indep_block (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ)
    (s : Finset ℕ) (fresh : Disjoint (Finset.range m) s) :
    ProbabilityTheory.IndepFun (fun tape => p.state π tape m)
      (fun tape : RandomTape => s.restrict tape) tapeLaw := by
  have independent := tapeLaw_independent.indepFun_finset (Finset.range m) s fresh
    (fun j => measurable_pi_apply j)
  have transformed := independent.comp
    ((p.measurable_state π m).comp (measurable_extendPrefix m)) measurable_id
  have factor : (fun tape : RandomTape => p.state π (extendPrefix m ((Finset.range m).restrict tape)) m) =
      (fun tape => p.state π tape m) := by
    funext tape
    apply p.state_congr π
    intro j hj
    simp [extendPrefix, Finset.mem_range.mpr hj]
  rw [← factor]
  exact transformed

def stopped (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (m : ℕ) : Prop :=
  p.command (p.state π tape m) = Instruction.finish

theorem stopped_persists (p : RandomProtocol ι) (π : ReplyPolicy v) {tape : RandomTape} {m : ℕ}
    (done : p.stopped π tape m) : p.state π tape (m + 1) = p.state π tape m := by
  simp [state, advance, stopped, Instruction.finish, transition] at done ⊢
  rw [done]

theorem measurableSet_stopped (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ) :
    MeasurableSet {tape | p.stopped π tape m} := by
  have finishTag : {tag : Instruction ι | tag = Instruction.finish} = range Sum.inl := by
    ext tag
    cases tag with
    | inl u => cases u; simp [Instruction.finish]
    | inr rest => simp [Instruction.finish]
  have tags : MeasurableSet {tag : Instruction ι | tag = Instruction.finish} := by
    rw [finishTag]
    exact measurableSet_range_inl
  exact (p.measurable_command.comp (p.measurable_state π m)) tags

def totalQueries (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) : ℝ≥0∞ :=
  ∑' m : ℕ, Instruction.queryCharge (p.command (p.state π tape m))

theorem measurable_totalQueries (p : RandomProtocol ι) (π : ReplyPolicy v) :
    Measurable (p.totalQueries π) :=
  Measurable.tsum fun m =>
    Instruction.measurable_queryCharge.comp (p.measurable_command.comp (p.measurable_state π m))

/-- Correctness is checked on every finite legal transcript, including
exceptional draws and every permitted answer at a plateau. -/
inductive LegalTrace (p : RandomProtocol ι) (v : ι → NearCubic.Valuation) : History → Prop where
  | start : LegalTrace p v History.empty
  | draw {h} (past : LegalTrace p v h) (take : p.command h = Instruction.draw) (u : UnitPoint) :
      LegalTrace p v (h.push (.inr u))
  | ask {h q} (past : LegalTrace p v h) (issue : p.command h = Instruction.ask q) (a : Answer)
      (allows : NearCubic.LegalReply v q.query a.reply) : LegalTrace p v (h.push (.inl a))

theorem state_legalTrace (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (m : ℕ) :
    p.LegalTrace v (p.state π tape m) := by
  induction m with
  | zero => exact .start
  | succ m ih =>
    let h := p.state π tape m
    change p.LegalTrace v (p.advance π h (tape m))
    unfold advance
    rcases issued : p.command h with u | (u | q)
    · exact ih
    · cases u
      exact .draw ih issued _
    · exact .ask ih issued _ (π.legal h q)

def LegalAndSound (p : RandomProtocol ι) : Prop :=
  ∀ v h, p.LegalTrace v h →
    (∀ i x a, p.command h = Instruction.ask (.inr (i, x, a)) → a.val ≤ (v i).mass x.val 1) ∧
    (p.command h = Instruction.finish →
      Complete (p.allocation h) ∧ NearCubic.IsEnvyFree v (p.allocation h))

def Solves (p : RandomProtocol ι) (budget : ℝ≥0∞) : Prop :=
  p.LegalAndSound ∧ ∀ v (π : ReplyPolicy v),
    (∀ᵐ tape ∂tapeLaw, ∃ m, p.stopped π tape m) ∧
    (∫⁻ tape, p.totalQueries π tape ∂tapeLaw) ≤ budget

end RandomProtocol

/-- The uniform cubic expected query theorem. The protocol is selected before
the profile, the legal reply policy, or any of the random draws. -/
def CubicExpectedQueryBound : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ p : RandomProtocol (Fin n),
    p.Solves ((C * n ^ 3 : ℕ) : ℝ≥0∞)

end
end Cake.Cubic
