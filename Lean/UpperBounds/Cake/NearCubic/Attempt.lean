import Cake.NearCubic.RoundPhase
import Cake.NearCubic.FinishRounding
import Cake.NearCubic.Precision

/-! A full, budgeted Appendix A attempt, including the final assignment of
unrounded cells. The only alternative is a measured doubling certificate. -/
namespace Cake.NearCubic.Rounding
open Physical
noncomputable section
variable {n c : ℕ} [NeZero n]

inductive AttemptResult (n c : ℕ) where
  | restart (sig : Signature n) (tests : List (PhysicalTest n))
  | done (pieces : Fin c → List (Cell n))

def attempt (s : State n c) (sig : Signature n) (t b l : ℕ) (owner : Fin c) :
    Dialogue (Fin n) (AttemptResult n c) :=
  (phase t (gapSize b (l+1)) (refTolerance n b l) (gap_positive ..) le_rfl
      (rounds b l) s sig).bind (fun
    | .restart e logs => .ret (.restart e logs)
    | .done out _ _ => .ret (.done (out.finish owner)))

def AttemptSpec (v : Fin n → Valuation) (s : State n c) (sig : Signature n) (t b l : ℕ) :
    AttemptResult n c → Prop
  | .restart e logs => TestHistory v (gapSize b (l+1)) sig e logs ∧ 2*t ≤ (classes e).card
  | .done pieces => (∀ j, Sound v (pieces j)) ∧
      ∀ i j, |total i (pieces j) - s.value i j| ≤ accuracy b l

theorem attempt_checked (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (t b l M : ℕ) (owner : Fin c) (bpos : 1≤b) (depth : l≤b)
    (cells : M≤2^b) (buyers : n≤2^b) (ledger : s.sound v) (size : s.count≤M)
    (limit : 2*(2*t*c+1) ≤ M) (initialCap : s.cap n) :
    Dialogue.Checked v (AttemptSpec v s sig t b l)
      (100*(b+1)^2*((2*t*c+1)*(2*n))) (attempt s sig t b l owner) := by
  have run := phase_checked v t _ _ (gap_positive b (l+1)) (le_refl (refTolerance n b l))
    (rounds b l) M s sig ledger size limit initialCap
  apply Dialogue.Checked.larger (m := (rounds b l)*((2*t*c+1)*(2*n)))
    (more := Nat.mul_le_mul_right _ (rounds_bound depth))
  apply run.bind (n := 0)
  intro res good
  cases res with
  | restart e logs => exact .ret good
  | done endState e logs =>
    obtain ⟨_,sound,small,cap,val⟩ := good
    apply Dialogue.Checked.ret
    refine ⟨endState.finish_sound v sound owner,?_⟩
    intro i j
    let J := rounds b l
    have rounding := endState.finish_error v sound owner i j _ cap
    have tail := mul_le_mul_of_nonneg_right (show (endState.count:ℝ) ≤ M by exact_mod_cast small)
      (show 0 ≤ (3/4:ℝ)^J*n by positivity)
    have h := abs_add_le (total i (endState.finish owner j)-endState.value i j)
      (endState.value i j-s.value i j)
    rw [sub_add_sub_cancel] at h
    have budget := schedule_budget bpos depth cells buyers
    change _ ≤ accuracy b l
    dsimp [J] at tail
    nlinarith [val i j]

end
end Cake.NearCubic.Rounding
