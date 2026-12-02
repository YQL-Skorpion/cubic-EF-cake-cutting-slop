import CakeCutting.Prerequisites

namespace CakeCutting.Domination

open Finset

/-- (Paper: domination step) If the comparison (i,j) is closed by witness `h` when agent `i`
values the residue at `R` (i.e. `F i h ≥ F i j + R`), then any later non-negative additions
`Xih` to `h` and `Xij ≤ R` to `j` keep `h` weakly ahead of `j`. -/
theorem domination_step {Fih Fij R Xij Xih : ℝ} (hclosed : Fij + R ≤ Fih)
    (hXij : Xij ≤ R) (hXih : 0 ≤ Xih) : Fij + Xij ≤ Fih + Xih := by
  linarith

/-- (Paper: domination step, summed form) If all future additions `X ℓ ≥ 0` to the labels come
from the residue (so they sum to at most `R`), then after closure of `(i,j)` by `h`,
the final value of `h` dominates that of `j`. -/
theorem domination_step_sum {ι : Type*} [Fintype ι] {F X : ι → ℝ} {h j : ι} {R : ℝ}
    (hclosed : F j + R ≤ F h) (hX : ∀ ℓ, 0 ≤ X ℓ) (hsum : ∑ ℓ, X ℓ ≤ R) :
    F j + X j ≤ F h + X h := by
  have hj : X j ≤ ∑ ℓ, X ℓ :=
    Finset.single_le_sum (f := X) (fun ℓ _ => hX ℓ) (Finset.mem_univ j)
  exact domination_step hclosed (hj.trans hsum) (hX h)

section Closure

variable {α Lb : Type*}

/-- (Paper: envy-freeness from closure of comparisons) Abstract run. Agent `i` still compares
labels `O i` at the end, favors her own label `σ i ∈ O i` there; every label `j ∉ O i` was closed
at time `t i j < T` by a witness `w i j` with `V i j ≤ V i (w i j)`, where the witness is either
still open or was closed strictly later. Then `σ` is envy-free: `V i j ≤ V i (σ i)` for all `j`. -/
theorem envyfree_of_closure (V : α → Lb → ℝ) (σ : α ≃ Lb) (O : α → Finset Lb)
    (w : α → Lb → Lb) (t : α → Lb → ℕ) (T : ℕ)
    (_hσO : ∀ i, σ i ∈ O i)
    (hfav : ∀ i, ∀ j ∈ O i, V i j ≤ V i (σ i))
    (ht : ∀ i, ∀ j, j ∉ O i → t i j < T)
    (hw : ∀ i, ∀ j, j ∉ O i →
      V i j ≤ V i (w i j) ∧ (w i j ∈ O i ∨ (w i j ∉ O i ∧ t i j < t i (w i j)))) :
    ∀ i j, V i j ≤ V i (σ i) := by
  intro i
  have key : ∀ n : ℕ, ∀ j, T - t i j = n → j ∉ O i → V i j ≤ V i (σ i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hn hj
      obtain ⟨h1, h2⟩ := hw i j hj
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact h1.trans (hfav i _ h2)
      · have hTj := ht i j hj
        have hTw := ht i _ h2
        have hlt : T - t i (w i j) < n := by omega
        exact h1.trans (ih _ hlt _ rfl h2)
  intro j
  by_cases hj : j ∈ O i
  · exact hfav i j hj
  · exact key _ j rfl hj

end Closure

/-- (Paper: two-agent base case, equalizing cut) If `|a1 - a2| ≤ b`, then
`x = (b - (a1 - a2))/2` lies in `[0,b]` and `a1 + x = a2 + (b - x)`. -/
theorem two_agent_base_case {a1 a2 b : ℝ} (h : |a1 - a2| ≤ b) :
    0 ≤ (b - (a1 - a2)) / 2 ∧ (b - (a1 - a2)) / 2 ≤ b ∧
      a1 + (b - (a1 - a2)) / 2 = a2 + (b - (b - (a1 - a2)) / 2) := by
  have h' := abs_le.mp h
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h'.1, h'.2]

/-- (Paper: two-agent base case, no envy) With the equalizing cut `x`, agent 1 values the two
augmented labels (`true` = prefix, `false` = remainder) equally, so whichever label agent 2 picks
(any `c`), agent 1 receives the other one, `!c`, and values it at least as much as `c`. -/
theorem two_agent_no_envy {a1 a2 b : ℝ} (h : |a1 - a2| ≤ b) (c : Bool) :
    let x := (b - (a1 - a2)) / 2
    let v : Bool → ℝ := fun l => if l then a1 + x else a2 + (b - x)
    0 ≤ x ∧ x ≤ b ∧ v true = v false ∧ v c ≤ v (!c) := by
  intro x v
  obtain ⟨h1, h2, h3⟩ := two_agent_base_case h
  have heq : v true = v false := by simp only [v, x]; simpa using h3
  refine ⟨h1, h2, heq, ?_⟩
  cases c <;> simp [heq]

section Uniform

variable {α : Type*} [Fintype α]

/-- (Paper: uniform shares, lower bound) Agents `u ∈ U` value the share of agent `a` by its
length `ℓ a`; lengths are non-negative and sum to 1; every `u ∈ U` is envy-free. If `U` is
nonempty, all `u ∈ U` have a common length `L`, every length is `≤ L`, `1/n ≤ L` and
`L ≤ 1/|U|`. -/
theorem uniform_shares (ℓ : α → ℝ) (hnn : ∀ a, 0 ≤ ℓ a) (hsum : ∑ a, ℓ a = 1)
    (U : Finset α) (hU : U.Nonempty) (hEF : ∀ u ∈ U, ∀ a, ℓ a ≤ ℓ u) :
    ∃ L : ℝ, (∀ u ∈ U, ℓ u = L) ∧ (∀ a, ℓ a ≤ L) ∧
      1 / (Fintype.card α : ℝ) ≤ L ∧ L ≤ 1 / (U.card : ℝ) := by
  obtain ⟨u0, hu0⟩ := hU
  refine ⟨ℓ u0, ?_, hEF u0 hu0, ?_, ?_⟩
  · intro u hu
    exact le_antisymm (hEF u0 hu0 u) (hEF u hu u0)
  · have hn : (0 : ℝ) < Fintype.card α := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨u0⟩
    rw [div_le_iff₀ hn]
    calc (1 : ℝ) = ∑ a, ℓ a := hsum.symm
      _ ≤ ∑ _a : α, ℓ u0 := Finset.sum_le_sum (fun a _ => hEF u0 hu0 a)
      _ = ℓ u0 * Fintype.card α := by simp [mul_comm]
  · have hc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr ⟨u0, hu0⟩
    rw [le_div_iff₀ hc]
    calc ℓ u0 * U.card = ∑ _u ∈ U, ℓ u0 := by simp [mul_comm]
      _ = ∑ u ∈ U, ℓ u := Finset.sum_congr rfl (fun u hu =>
          le_antisymm (hEF u hu u0) (hEF u0 hu0 u))
      _ ≤ ∑ a, ℓ a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          (fun a _ _ => hnn a)
      _ = 1 := hsum

end Uniform

/-- (Paper: identical agents) Two agents with the same valuation `v` of shares who do not envy
each other value their own shares equally. -/
theorem identical_agents_equal {S : Type*} (v : S → ℝ) (s1 s2 : S)
    (h12 : v s2 ≤ v s1) (h21 : v s1 ≤ v s2) : v s1 = v s2 :=
  le_antisymm h21 h12

end CakeCutting.Domination

-- SUMMARY:
-- domination_step: closure by h at residue R plus Xij ≤ R, Xih ≥ 0 gives F j + X j ≤ F h + X h.
-- domination_step_sum: same, deriving Xij ≤ R from nonneg additions summing to ≤ R.
-- envyfree_of_closure: abstract run with open sets, witnesses and closure times (< T) is envy-free.
-- two_agent_base_case: |a1-a2| ≤ b gives x=(b-(a1-a2))/2 in [0,b] equalizing a1+x and a2+(b-x).
-- two_agent_no_envy: with that cut, whichever label agent 2 picks, agent 1 does not envy.
-- uniform_shares: uniform EF agents have common length L, all ℓ a ≤ L, 1/n ≤ L ≤ 1/|U|.
-- identical_agents_equal: identical valuations + mutual no-envy imply equal own values.
