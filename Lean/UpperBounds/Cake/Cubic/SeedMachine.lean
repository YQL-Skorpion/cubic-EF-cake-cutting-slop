import Cake.Cubic.MachineCompose
import Cake.Cubic.FreshBlock

/-! Read a fixed number of uniform seeds into a finite register, without
asking any oracle questions. The register can then be handed to a
deterministic priced training dialogue. -/

namespace Cake.Cubic

open MeasureTheory Set
noncomputable section

namespace SeedMachine

variable {ι : Type*} [MeasurableSpace ι]

abbrev Register := ℕ × RandomTape

def start : Register := (0, fun _ => ⟨0, by norm_num⟩)

def record (r : Register) (u : UnitPoint) : Register :=
  (r.1+1, Function.update r.2 r.1 u)

theorem measurable_record : Measurable (fun z : Register × UnitPoint => record z.1 z.2) := by
  classical
  refine ((measurable_of_countable (fun k : ℕ => k+1)).comp measurable_fst.fst).prodMk ?_
  apply measurable_pi_lambda
  intro k
  simp only [Function.update_apply]
  exact measurable_snd.ite (measurable_fst.fst (measurableSet_singleton k))
    ((measurable_pi_apply k).comp measurable_fst.snd)

def machine (m : ℕ) (fallback : Allocation ι) : TranscriptMachine ι Register where
  initial := start
  instruction r := if r.1 < m then Instruction.draw else Instruction.finish
  instructionMeasurable := measurable_const.ite
    (measurable_fst (MeasurableSet.of_discrete (s := Set.Iio m))) measurable_const
  receive z := z.2.elim (fun _ => z.1) (record z.1)
  receiveMeasurable := by
    let e := MeasurableEquiv.prodSumDistrib Register Answer UnitPoint
    convert (measurable_fst.sumElim measurable_record).comp e.measurable using 1
    funext z
    rcases z with ⟨_, _ | _⟩ <;> rfl
  allocation := fun _ => fallback

def tapePrefix (m : ℕ) (tape : RandomTape) : Fin m → UnitPoint := fun j => tape j.val

theorem measurable_tapePrefix (m : ℕ) : Measurable (tapePrefix m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)

theorem tapePrefix_law (m : ℕ) :
    tapeLaw.map (tapePrefix m) = Measure.pi (fun _ : Fin m => uniformUnit) := by
  let e : Fin m ≃ ↥(Finset.range m) :=
    { toFun := fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      invFun := fun i => ⟨i.val, Finset.mem_range.mp i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let restrictDomain (f : Block (Finset.range m)) (j : Fin m) := f (e j)
  have measurableRestrict : Measurable restrictDomain :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))
  change tapeLaw.map (restrictDomain ∘ (Finset.range m).restrict) = _
  rw [← Measure.map_map measurableRestrict (measurable_block _), tapeLaw_block, blockLaw]
  exact Measure.pi_map_piCongrLeft (β := fun _ : Fin m => UnitPoint) e.symm (fun _ => uniformUnit)

theorem register_prefix (m : ℕ) (A : Allocation ι)
    {T : Type*} [MeasurableSpace T] (N : TranscriptMachine ι T)
    (handoff : Register → T) (borel : Measurable handoff)
    {v : ι → NearCubic.Valuation} (π : ReplyPolicy v) (tape : RandomTape)
    {j : ℕ} (within : j ≤ m) :
    let M := (machine m A).thenMachine N handoff borel
    ∃ r : Register, M.decode (M.compile.state π tape j) = .inl r ∧
      r.1 = j ∧ ∀ k < j, r.2 k = tape k := by
  let first := machine m A
  let M := first.thenMachine N handoff borel
  change ∃ r : Register, M.decode (M.compile.state π tape j) = .inl r ∧
    r.1 = j ∧ ∀ k < j, r.2 k = tape k
  induction j with
  | zero => exact ⟨start, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    obtain ⟨r, decoded, count, values⟩ := ih (by omega)
    have pending : r ∉ first.finished := by
      have advanceTime : r.1 < m := by omega
      simp [TranscriptMachine.finished, first, machine, advanceTime, Instruction.draw, Instruction.finish]
    let history := M.compile.state π tape j
    have tag : M.compile.command history = Instruction.draw := by
      change M.instruction (M.decode history) = _
      rw [decoded, first.thenMachine_instruction_left N handoff borel pending]
      simp [first, machine, count, show j < m by omega]
    refine ⟨record r (tape j), ?_, by simp [record, count], ?_⟩
    · change M.decode (M.compile.advance π history (tape j)) = _
      rw [RandomProtocol.advance, tag]
      change M.decode (history.push (.inr (tape j))) = _
      rw [M.decode_push, show M.decode history = .inl r from decoded,
        first.thenMachine_receive_left N handoff borel pending]
      rfl
    · intro k hk
      change Function.update r.2 r.1 (tape j) k = tape k
      rw [count]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
      · exact Function.update_self _ _ _
      · exact (Function.update_of_ne (β := fun _ : ℕ => UnitPoint) h.ne _ _).trans (values k h)

end SeedMachine

end
end Cake.Cubic
