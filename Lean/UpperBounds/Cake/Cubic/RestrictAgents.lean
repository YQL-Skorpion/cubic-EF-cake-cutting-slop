import Cake.Cubic.TranscriptMachine
import Cake.NearCubic.ChartGeometry
import Mathlib.Data.Finset.Card

/-! Rebuild the recorded chart in the rows of a chosen recursive side.
Renaming a transcript machine sends requests only to those original
agents. Its query charges and physical intervals are unchanged. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
noncomputable section

namespace Request

def rename {I J : Type*} (name : I → J) : Request I → Request J
  | .inl (i,xy) => .inl (name i,xy)
  | .inr (i,x,a) => .inr (name i,x,a)

theorem measurable_rename {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {name : I → J} (measured : Measurable name) : Measurable (rename name) :=
  (measurable_inl.comp ((measured.comp measurable_fst).prodMk measurable_snd)).sumElim
    (measurable_inr.comp ((measured.comp measurable_fst).prodMk measurable_snd))

theorem legalRename_iff {I J : Type*} (name : I → J) (v : J → Valuation)
    (q : Request I) (r : Answer) :
    LegalReply v (q.rename name).query r.reply ↔ LegalReply (v ∘ name) q.query r.reply := by
  generalize r.reply = response
  rcases q with ⟨i, xy⟩ | ⟨i,x,a⟩ <;> constructor <;> intro good
  · cases good
    exact .eval ..
  · cases good
    exact .eval ..
  · cases good with
    | cut _ _ _ y fitting hits => exact .cut _ _ _ y fitting hits
    | failed _ _ _ over => exact .failed _ _ _ over
  · cases good with
    | cut _ _ _ y fitting hits => exact .cut _ _ _ y fitting hits
    | failed _ _ _ over => exact .failed _ _ _ over

end Request

namespace Instruction

def rename {I J : Type*} (name : I → J) : Instruction I → Instruction J
  | .inl _ => finish
  | .inr (.inl _) => draw
  | .inr (.inr q) => ask (q.rename name)

theorem measurable_rename {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {name : I → J} (measured : Measurable name) : Measurable (rename name) :=
  measurable_const.sumElim (measurable_const.sumElim
    ((measurable_inr.comp measurable_inr).comp (Request.measurable_rename measured)))

@[simp] theorem rename_charge {I J : Type*} (name : I → J) (i : Instruction I) :
    (i.rename name).queryCharge = i.queryCharge := by
  rcases i with _ | (_ | _) <;> rfl

end Instruction

namespace ReplyPolicy

def restrict {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {name : I → J} (measured : Measurable name) {v : J → Valuation}
    (π : ReplyPolicy v) : ReplyPolicy (v ∘ name) where
  answer x := π.answer (x.1, x.2.rename name)
  measurable_answer := π.measurable_answer.comp (measurable_fst.prodMk
    ((Request.measurable_rename measured).comp measurable_snd))
  legal h q :=
    (Request.legalRename_iff name v q _).mp (π.legal h (q.rename name))

end ReplyPolicy

namespace TranscriptMachine

variable {I J S : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace S]

def rename (M : TranscriptMachine I S) {name : I → J} (measured : Measurable name)
    (allocation : S → Allocation J) : TranscriptMachine J S where
  initial := M.initial
  instruction := Instruction.rename name ∘ M.instruction
  instructionMeasurable := (Instruction.measurable_rename measured).comp M.instructionMeasurable
  receive := M.receive
  receiveMeasurable := M.receiveMeasurable
  allocation := allocation

theorem rename_decode (M : TranscriptMachine I S) {name : I → J} (measured : Measurable name)
    (allocation : S → Allocation J) (h : History) :
    (M.rename measured allocation).decode h = M.decode h :=
  (M.rename measured allocation).decode_of_same_updates M rfl rfl h

theorem rename_command (M : TranscriptMachine I S) {name : I → J} (measured : Measurable name)
    (allocation : S → Allocation J) (h : History) :
    (M.rename measured allocation).compile.command h = (M.compile.command h).rename name := by
  change Instruction.rename name (M.instruction ((M.rename measured allocation).decode h)) = _
  rw [M.rename_decode]
  rfl

theorem rename_state (M : TranscriptMachine I S) {name : I → J} (measured : Measurable name)
    (allocation : S → Allocation J) {v : J → Valuation} (π : ReplyPolicy v)
    (tape : RandomTape) (m : ℕ) :
    (M.rename measured allocation).compile.state π tape m = M.compile.state (π.restrict measured) tape m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let h := M.compile.state (π.restrict measured) tape m
    change (M.rename measured allocation).compile.advance π
      ((M.rename measured allocation).compile.state π tape m) (tape m) =
      M.compile.advance (π.restrict measured) h (tape m)
    rw [ih, RandomProtocol.advance, RandomProtocol.advance]
    have instruction := M.rename_command measured allocation h
    rw [instruction]
    rcases M.compile.command h with _ | (_ | _) <;> rfl

theorem rename_totalQueries (M : TranscriptMachine I S) {name : I → J} (measured : Measurable name)
    (allocation : S → Allocation J) {v : J → Valuation} (π : ReplyPolicy v) (tape : RandomTape) :
    (M.rename measured allocation).compile.totalQueries π tape =
      M.compile.totalQueries (π.restrict measured) tape := by
  unfold RandomProtocol.totalQueries
  congr 1 with m
  rw [M.rename_state measured allocation π tape m, M.rename_command, Instruction.rename_charge]

end TranscriptMachine

namespace AgentChart

variable {k n : ℕ}

def restrictCell (name : Fin k → Fin n) (c : Cell n) : Cell k :=
  ⟨c.interval, fun i => c.mass (name i)⟩

def restrict (name : Fin k → Fin n) (C : List (Cell n)) : List (Cell k) :=
  C.map (restrictCell name)

theorem restrict_sound (name : Fin k → Fin n) {v : Fin n → Valuation} {C : List (Cell n)}
    (sound : Sound v C) : Sound (v ∘ name) (restrict name C) := by
  intro c hc i
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact sound d hd (name i)

@[simp] theorem restrict_total (name : Fin k → Fin n) (C : List (Cell n)) (i : Fin k) :
    total i (restrict name C) = total (name i) C := by
  simp [restrict, restrictCell, total, Function.comp_def]

@[simp] theorem restrict_content {A : Type*} [AddCommMonoid A] (w : Content A)
    (name : Fin k → Fin n) (C : List (Cell n)) :
    w.cells (restrict name C) = w.cells C := by
  unfold restrict Content.cells
  rw [List.map_map]
  rfl

end AgentChart

end
end Cake.Cubic
