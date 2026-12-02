import Cake.Cubic.FreshDialogueRounds

/-! Geometric bounds for a consecutive chain of rejections. On such a
chain the numerical progress (for example, remaining attempts) has a
predetermined path. The bound holds for every transcript-dependent
legal policy and all of its shifted versions. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]
variable {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d)
variable (cap : ℕ) (render : P → Allocation ι) (fallback : Allocation ι) {v : ι → Valuation}

def followsRoundPlan : ℕ → (ℕ → P) → ReplyPolicy v → RandomTape → Prop
  | 0, _, _, _ => True
  | n+1, plan, π, tape =>
    let one := drawMachine d borel (plan 0) cap render fallback
    let previous := one.compile.state π tape (cap+1)
    (one.decode previous).checkpoint d = plan 1 ∧
      followsRoundPlan n (fun j => plan (j+1)) (π.withPrefix previous) (suffixTape (cap+1) tape)

theorem followsRoundPlan_of_checkpoints (n : ℕ) (plan : ℕ → P) (π : ReplyPolicy v) (tape : RandomTape)
    (matchOutput : ∀ j < n,
      freshRoundsOutput borel cap render fallback π (j+1) (plan 0) tape = plan (j+1)) :
    followsRoundPlan borel cap render fallback n plan π tape := by
  induction n generalizing plan π tape with
  | zero => trivial
  | succ n ih =>
    let one := drawMachine d borel (plan 0) cap render fallback
    let previous := one.compile.state π tape (cap+1)
    let result := (one.decode previous).checkpoint d
    have first : result = plan 1 := by
      have h := matchOutput 0 (Nat.zero_lt_succ n)
      rw [freshRounds_succ_output] at h
      rw [freshRoundsOutput,Nat.zero_mul] at h
      change result = plan 1 at h
      exact h
    change result = plan 1 ∧ _
    refine ⟨first, ih (fun j => plan (j+1)) (π.withPrefix previous) (suffixTape (cap+1) tape) ?_⟩
    intro j within
    have h := matchOutput (j+1) (Nat.succ_lt_succ within)
    rw [freshRounds_succ_output] at h
    change freshRoundsOutput borel cap render fallback (π.withPrefix previous) (j+1) result
      (suffixTape (cap+1) tape) = plan (j+1+1) at h
    rwa [first] at h

theorem followsRoundPlan_seeds (n : ℕ) (plan : ℕ → P) (π : ReplyPolicy v) (tape : RandomTape) {bad : Set UnitPoint}
    (cert : ∀ j < n, ∀ u, Checked v (fun result => result = plan (j+1) → u ∈ bad) cap (d (plan j,u)))
    (path : followsRoundPlan borel cap render fallback n plan π tape) :
    ∀ j < n, tape (j*(cap+1)) ∈ bad := by
  induction n generalizing plan π tape with
  | zero => exact fun j h => (Nat.not_lt_zero j h).elim
  | succ n ih =>
    let one := drawMachine d borel (plan 0) cap render fallback
    let previous := one.compile.state π tape (cap+1)
    obtain ⟨first, remaining⟩ := path
    intro j inside
    cases j with
    | zero =>
      rw [Nat.zero_mul]
      exact drawMachine_checkpoint_checked borel cap render fallback π tape (plan 0)
        (post := fun u out => out = plan 1 → u ∈ bad) (cert 0 (Nat.zero_lt_succ n)) first
    | succ j =>
      have future := ih (fun i => plan (i+1)) (π.withPrefix previous) (suffixTape (cap+1) tape)
        (fun i hi => cert (i+1) (Nat.succ_lt_succ hi)) remaining j (Nat.lt_of_succ_lt_succ inside)
      simpa only [suffixTape,Nat.succ_mul,Nat.add_comm (j*(cap+1))] using future

theorem followsRoundPlan_probability_le (n : ℕ) (plan : ℕ → P) (π : ReplyPolicy v) {bad : Set UnitPoint}
    (measured : MeasurableSet bad)
    (cert : ∀ j < n, ∀ u, Checked v (fun result => result = plan (j+1) → u ∈ bad) cap (d (plan j,u))) :
    tapeLaw {tape | followsRoundPlan borel cap render fallback n plan π tape} ≤ (uniformUnit bad)^n := by
  let stride : ℕ ↪ ℕ := ⟨fun j => j*(cap+1), fun _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h⟩
  let coords := (Finset.range n).map stride
  refine (measure_mono (t := Set.pi (coords : Set ℕ) (fun _ => bad)) ?_).trans_eq ?_
  · intro tape path j hj
    obtain ⟨i,inRange,rfl⟩ := Finset.mem_map.mp hj
    exact followsRoundPlan_seeds borel cap render fallback n plan π tape cert path i (Finset.mem_range.mp inRange)
  · rw [tapeLaw, Measure.infinitePi_pi _ (fun _ _ => measured)]
    simp [coords]

end
end Cake.NearCubic.Dialogue
