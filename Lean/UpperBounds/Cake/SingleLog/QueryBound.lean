import Cake.SingleLog.Recursion

namespace Cake.SingleLog
open NearCubic NearCubic.Dialogue NearCubic.Recursion
noncomputable section

/-- The new target in the same ordinary Robertson–Webb model as the preexisting development. -/
def UpperBound : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ p : IntervalRW.Protocol (Fin n),
    SolvesWithin p (C*n^3*logFactor n)

/-- Local stages are uniformly chosen independently of the valuation. The verifier can
reason about the unknown true profile but the stage programs see only oracle replies. -/
structure LocalStages (n : ℕ) (ρ : ℝ) (base fee : ℕ) where
  State : Type
  machine : Machine (Fin n) State (Allocation (Fin n))
  debt : State → ℕ
  initial : State
  population : machine.buyers initial = n
  initialCount : machine.certs initial =
    Fintype.card (Certificates.Certificate (fun _ _ : Fin n => True))
  ready : (Fin n → Valuation) → State → Prop
  correct : (Fin n → Valuation) → State → Allocation (Fin n) → Prop
  start : ∀ v, (∀ i, (v i).mass 0 1 = 1) → ready v initial
  finish : ∀ v X, correct v initial X → Complete X ∧ IsEnvyFree v X
  step : ∀ v s, ready v s → ∀ u q, Completes v (machine.stage s) u q →
    StageChecks machine debt (ready v) (correct v) ρ base fee s u q

private theorem bound_stages {n c : ℕ} {a : Accounting.Counts} {ρ : ℝ}
    (hρ : 0 < ρ) (hlt : ρ < 1) (hn : 0 < n) (hc : 0 < c)
    (code : c ≤ (2*n)^(5*n)) (tree : Accounting.Run ρ n c a) :
    (a.paid+a.splits+a.leaves : ℕ) ≤ ⌈10/(-Real.log ρ)+2⌉₊ * n * logFactor n := by
  have hd : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hlt)
  have hlog := (tree.paid_bound hρ).trans (Accounting.log_certificate_budget hn hc code)
  have retired : (a.paid:ℝ) ≤ 10/(-Real.log ρ)*n*(1+(n.log2:ℝ)) := by
    have h := (le_div_iff₀ hd).mpr hlog
    calc
      (a.paid:ℝ) ≤ 10*n*(1+(n.log2:ℝ))/(-Real.log ρ) := h
      _ = _ := by ring
  have pop := tree.population_bound
  have rest : (a.splits:ℝ)+a.leaves ≤ 2*(n:ℝ) := by
    exact_mod_cast (show a.splits+a.leaves ≤ 2*n by omega)
  have r := Nat.le_ceil (10/(-Real.log ρ)+2)
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r
    (Nat.cast_nonneg n)) (show (0:ℝ) ≤ 1 + (n.log2:ℝ) by positivity)
  have L : 0 ≤ (n:ℝ)*(n.log2:ℝ) := by positivity
  dsimp [logFactor]
  exact_mod_cast (show (a.paid:ℝ)+a.splits+a.leaves ≤
      (⌈10/(-Real.log ρ)+2⌉₊:ℝ)*(n:ℝ)*(1+(n.log2:ℝ)) by linarith)

/-- Given physical stages with the local obligations in Section 5, their compiled
protocol has a single logarithm for all finite nonatomic valuations, including zero rows
and every legal choice of cuts. No running-time restriction is imposed on offline arithmetic. -/
theorem upper_bound_of_stages {ρ : ℝ} {base fee : ℕ} (hρ : 0 < ρ) (hlt : ρ < 1)
    (family : ∀ n, 0 < n → Nonempty (LocalStages n ρ base fee)) : UpperBound := by
  let C := base*⌈10/(-Real.log ρ)+2⌉₊ + 2*fee
  let cost := fun n : ℕ => C*n^3*logFactor n
  let stage n hn := Classical.choice (family n hn)
  let program := fun n hn => (stage n hn).machine.run (stage n hn).initial
  have mono : Monotone cost := by
    intro a b ab
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab 3)) (logFactor_mono ab)
  have correct (n) (hn : 0 < n) (v : Fin n → Valuation) (norm : ∀ i, (v i).mass 0 1 = 1) :
      Checked v (fun X => Complete X ∧ IsEnvyFree v X) (cost n) (program n hn) := by
    let A := stage n hn
    apply checked_of_completes
    intro X q run
    obtain ⟨good,a,tree,bill⟩ := collect A.machine A.debt v (A.ready v) (A.correct v) hlt
      base fee n (A.step v) A.initial (A.start v norm) A.population.le run
    refine ⟨A.finish v X good,?_⟩
    rw [A.population,A.initialCount] at tree
    rw [A.population] at bill
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    haveI := Certificates.exists_certificate (fun _ _ : Fin n => True) (Equiv.refl _)
      (fun _ => trivial) (fun _ _ => Relation.ReflTransGen.single trivial)
    have count := bound_stages hρ hlt hn Fintype.card_pos
      (Certificates.card_bound (fun _ _ : Fin n => True) hn) tree
    have stagesBound := Nat.mul_le_mul_left (base*n^2) count
    change q + _ ≤ base*n^2*(a.paid+a.splits+a.leaves) + _ at bill
    calc
      q ≤ base*n^2*(a.paid+a.splits+a.leaves) + fee*logFactor n*(2*n^3) := by omega
      _ ≤ _ := Nat.add_le_add_right stagesBound _
      _ = cost n := by dsimp [cost,C]; ring
  refine ⟨C+1,?_⟩
  intro n hn
  refine ⟨(Initial.normalize hn program).compile,?_⟩
  have solved := Initial.normalized_input hn program cost mono correct
  intro v h path
  have actual := solved v h path
  refine ⟨actual.1,fun q ask => (actual.2 q ask).trans_le ?_⟩
  have hn3 : n ≤ n^3 := Nat.le_self_pow (by decide) n
  have room : n^3 ≤ n^3*logFactor n := Nat.le_mul_of_pos_right _ (by simp [logFactor])
  dsimp [cost]
  nlinarith

end
end Cake.SingleLog
