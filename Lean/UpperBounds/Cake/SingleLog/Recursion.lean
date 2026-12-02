import Cake.SingleLog.Amortization
import Cake.NearCubic.Recursion
import Cake.NearCubic.CertificateBound
import Cake.NearCubic.Initial

/-! Compile a split protocol using the paper's single logarithm. A stage can bill
a designated child, but that debt must be paid by the child's immediate division.
Correctness, population accounting and query counts refer to the same execution. -/

namespace Cake.SingleLog
open NearCubic NearCubic.Recursion NearCubic.Dialogue
noncomputable section

/-- The price of one rounding pass grows with the precision at its population size. -/
def logFactor (k : ℕ) := 1 + k.log2

theorem logFactor_mono : Monotone logFactor := by
  intro a b ab
  dsimp [logFactor]
  simp only [Nat.log2_eq_log_two]
  exact Nat.add_le_add_left (Nat.log_mono_right ab) _

variable {I S X : Type}

/-- Physical retirement and split obligations, quantified over the actual replies.
The split may transfer a part of its query charge to a child with a prescribed split. -/
def StageChecks (m : Machine I S X) (debt : S → ℕ) (P : S → Prop) (Q : S → X → Prop)
    (ρ : ℝ) (base fee : ℕ) (s : S) (u : Step S X) (q : ℕ) : Prop :=
  match u with
  | .done x => Q s x ∧ 0 < m.buyers s ∧ 0 < m.certs s ∧ debt s = 0 ∧ q ≤ base*(m.buyers s)^2
  | .retire z => P z ∧ (∀ x, Q z x → Q s x) ∧ 0 < m.certs s ∧ 0 < m.certs z ∧
      m.buyers z = m.buyers s ∧ (m.certs z : ℝ) ≤ ρ*m.certs s ∧ debt s = 0 ∧
      q ≤ base*(m.buyers s)^2
  | .split t next join =>
      let k := m.buyers s
      let drop := decrease k (fun i => m.buyers (next i))
      (∀ i, P (next i)) ∧ (∀ xs, (∀ i, Q (next i) (xs i)) → Q s (join xs)) ∧
      2 ≤ t ∧ (∀ i, 0 < m.buyers (next i)) ∧ (∀ i, 0 < m.certs (next i)) ∧
      (∑ i, m.buyers (next i)) = k ∧ (∏ i, m.certs (next i)) ≤ m.certs s ∧
      debt s ≤ drop ∧ q ≤ base*k^2 + fee*logFactor k*(drop + ∑ i, debt (next i))

private def stages (a : Accounting.Counts) := a.paid + a.splits + a.leaves

private theorem stages_retire (a : Accounting.Counts) :
    stages (Accounting.afterPaid a) = 1 + stages a := by
  simp [stages,Accounting.afterPaid]; omega

private theorem stages_split {t : ℕ} (k : ℕ) (a : Fin t → Accounting.Counts) :
    stages (Accounting.afterSplit k a) = 1 + ∑ i, stages (a i) := by
  simp only [stages,Accounting.afterSplit,Finset.sum_add_distrib]; omega

/-- The unused cubic potential pays the incoming debt as well as all queries in
the subtree. The certificate counts used for retirements are from this same run. -/
theorem collect (m : Machine I S X) (debt : S → ℕ) (v : I → Valuation)
    (P : S → Prop) (Q : S → X → Prop) {ρ : ℝ} (hlt : ρ < 1) (base fee n : ℕ)
    (check : ∀ s, P s → ∀ u q, Completes v (m.stage s) u q →
      StageChecks m debt P Q ρ base fee s u q)
    (s : S) (ready : P s) (small : m.buyers s ≤ n)
    {x q} (run : Completes v (m.run s) x q) :
    Q s x ∧ ∃ a, Accounting.Run ρ (m.buyers s) (m.certs s) a ∧
      q + fee*logFactor n*debt s ≤ base*n^2*stages a + fee*logFactor n*(2*(m.buyers s)^3) := by
  rw [Machine.run] at run
  obtain ⟨u, cost, rest, first, tail, rfl⟩ := (Completes.bind_iff _).mp run
  have ok := check s ready u cost first
  have baseBound := Nat.mul_le_mul_left base (Nat.pow_le_pow_left small 2)
  cases u with
  | done y =>
    obtain ⟨valid,hk,hc,zero,bill⟩ := ok
    cases tail
    refine ⟨valid, Accounting.terminal, .finish hk hc, ?_⟩
    simpa [zero, stages, Accounting.terminal] using
      (Nat.le_add_right_of_le (bill.trans baseBound) :
        cost ≤ base*n^2 + fee*logFactor n*(2*(m.buyers s)^3))
  | retire z =>
    obtain ⟨valid, transfer, hc, hc', eq, drop, zero, bill⟩ := ok
    have strict := (mul_lt_mul_of_pos_right hlt (show (0:ℝ)<m.certs s by exact_mod_cast hc))
    rw [one_mul] at strict
    have shrinks : m.certs z < m.certs s := by exact_mod_cast drop.trans_lt strict
    simp only [dif_pos (And.intro eq shrinks)] at tail
    obtain ⟨sol, a, tree, bound⟩ := collect m debt v P Q hlt base fee n check z valid
      (eq ▸ small) tail
    rw [eq] at bound tree
    refine ⟨transfer _ sol, Accounting.afterPaid a, .pay hc hc' drop tree, ?_⟩
    rw [zero, Nat.mul_zero, Nat.add_zero, stages_retire, Nat.mul_add, Nat.mul_one]
    have charge := bill.trans baseBound
    omega
  | split t next join =>
    obtain ⟨valid, transfer, ht, hp, hc, pop, cert, incoming, bill⟩ := ok
    have smaller (i : Fin t) : m.buyers (next i) < m.buyers s := by
      have h := Accounting.child_add_others_le (fun i => m.buyers (next i)) hp pop i
      omega
    simp only [dif_pos smaller] at tail
    obtain ⟨xs, runs, rfl⟩ := Completes.map_iff.mp tail
    obtain ⟨fees, paths, rfl⟩ := runs.gather v t _
    have sub (i : Fin t) := collect m debt v P Q hlt base fee n check (next i) (valid i)
      ((smaller i).le.trans small) (paths i)
    choose a trees bounds using fun i => (sub i).2
    refine ⟨transfer xs (fun i => (sub i).1), Accounting.afterSplit (m.buyers s) a,
      .split ht hp hc pop cert trees, ?_⟩
    let L := fee*logFactor n
    have upgrade : fee*logFactor (m.buyers s) ≤ L :=
      Nat.mul_le_mul_left fee (logFactor_mono small)
    have own := bill.trans (Nat.add_le_add baseBound (Nat.mul_le_mul_right _ upgrade))
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bounds i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
    have release := decrease_add_children (fun i => m.buyers (next i)) pop
    have cover := Nat.mul_le_mul_left L incoming
    have balance := congrArg (fun y => L * (2*y)) release
    change (∑ i, fees i) + L * (∑ i, debt (next i)) ≤
      base*n^2*(∑ i, stages (a i)) + L*(2*∑ i, m.buyers (next i)^3) at total
    change _ + L * _ ≤ _ + L * _
    rw [stages_split, Nat.mul_add, Nat.mul_one]
    simp only [Nat.mul_add] at own balance
    rw [Nat.mul_left_comm L 2 (decrease _ _)] at balance
    omega
termination_by (m.buyers s,m.certs s)
decreasing_by
  · exact Prod.lex_def.mpr (.inr ⟨eq,shrinks⟩)
  · exact Prod.Lex.left _ _ (smaller _)

end
end Cake.SingleLog
