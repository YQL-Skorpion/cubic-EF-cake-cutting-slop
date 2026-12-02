import Cake.SingleLog.Rounding

/-! One precision schedule works for both passes and for every attempted
class budget at the same stage. The logarithm counts queries even when a
recorded chart has very small positive mass. -/

namespace Cake.SingleLog.Rounding
open Cake.NearCubic Cake.NearCubic.Rounding Cake.NearCubic.Physical
noncomputable section

def roundNumber (P D : ℕ) : ℕ := 3*(50*D*(P.log2+1))
def stageScale (P D : ℕ) : ℝ := ((P:ℝ)^D)⁻¹
def coarseAccuracy (P D : ℕ) (β : ℝ) := (stageScale P D)^10 * (β/(P:ℝ)^3)
def fineAccuracy (P D : ℕ) (β : ℝ) := (stageScale P D)^5 * coarseAccuracy P D β

/-- The fixed round count suffices on every refinement with at most P⁴
measured cells. The parameter P may absorb constant factors in the
chart-size estimates while remaining linear in the active population. -/
theorem precision_budget {P D M n : ℕ} (large : 150*D ≤ P) (degree : 8 ≤ D)
    (cells : M ≤ P^4) (buyers : n ≤ P) {β : ℝ} (beta : stageScale P D ^ 30 ≤ β) :
    let scale := stageScale P D
    let J := roundNumber P D
    let η := coarseAccuracy P D β
    let ε := fineAccuracy P D β
    (J:ℝ)*M*(scale*η) + (M:ℝ)*((3/4)^J * n) ≤ η ∧
    (M:ℝ)*((3/4)^J * n) ≤ ε := by
  dsimp only
  let p : ℝ := P
  let lam := stageScale P D
  let J := roundNumber P D
  let η := coarseAccuracy P D β
  let ε := fineAccuracy P D β
  change (J:ℝ)*M*(lam*η) + M*((3/4)^J*n) ≤ η ∧ M*((3/4)^J*n) ≤ ε
  have p2 : (2:ℝ) ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ P by omega)
  have p0 : 0 < p := by linarith
  have p1 : 1 ≤ p := by linarith
  have lamEq : lam = (p^D)⁻¹ := rfl
  have lam0 : 0 < lam := by rw [lamEq]; positivity
  have lam1 : lam ≤ 1 := by rw [lamEq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ p1)
  have beta0 : 0 ≤ β := (pow_nonneg lam0.le 30).trans beta
  have η0 : 0 ≤ η := by change 0 ≤ lam^10 * (β/p^3); positivity
  have hsmall : lam ≤ 1/p^3 := by
    rw [lamEq,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ p1 (by omega))
  have epsFloor : lam^46 ≤ ε := by
    have first := mul_le_mul beta hsmall lam0.le beta0
    have mult := mul_le_mul_of_nonneg_left first (show 0 ≤ lam^5*lam^10 by positivity)
    calc
      lam^46 = (lam^5*lam^10)*(lam^30*lam) := by ring
      _ ≤ (lam^5*lam^10)*(β*(1/p^3)) := mult
      _ = ε := by change _ = lam^5*(lam^10*(β/p^3)); ring
  have epsLe : ε ≤ η := by
    change lam^5*η ≤ η
    have h := pow_le_one₀ lam0.le lam1 (n := 5)
    simpa using mul_le_mul_of_nonneg_right h η0
  have pNat : 0 < P := by omega
  have logBound : P.log2+1 ≤ P :=
    Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := P.log2))) (Nat.log2_self_le pNat.ne')
  have roundCap : J ≤ P^2 := by
    dsimp [J,roundNumber]
    rw [show 3*(50*D*(P.log2+1)) = (150*D)*(P.log2+1) by ring,pow_two]
    exact Nat.mul_le_mul large logBound
  have Mbound : (M:ℝ) ≤ p^4 := by dsimp [p]; exact_mod_cast cells
  have Jbound : (J:ℝ) ≤ p^2 := by dsimp [p]; exact_mod_cast roundCap
  have nb : (n:ℝ) ≤ p := by dsimp [p]; exact_mod_cast buyers
  have coarse : (J:ℝ)*M*(lam*η) ≤ η/2 := by
    have prod : (J:ℝ)*M ≤ p^6 := by
      calc _ ≤ p^2 * p^4 := mul_le_mul Jbound Mbound (Nat.cast_nonneg M) (pow_nonneg p0.le 2)
           _ = p^6 := by ring
    have twice : 2*p^6 ≤ p^D := calc
      2*p^6 ≤ p*p^6 := mul_le_mul_of_nonneg_right p2 (by positivity)
      _ = p^7 := by ring
      _ ≤ p^D := pow_le_pow_right₀ p1 (by omega)
    have coef : (J:ℝ)*M/(p^D) ≤ 1/2 := (div_le_iff₀ (pow_pos p0 D)).mpr (by linarith)
    rw [lamEq]
    calc _ = ((J:ℝ)*M / p^D)*η := by ring
         _ ≤ (1/2)*η := mul_le_mul_of_nonneg_right coef η0
         _ = η/2 := by ring
  have tail : (M:ℝ)*((3/4)^J*n) ≤ ε/2 := by
    have step := median_decay (50*D*(P.log2+1))
    have qbound : p ≤ (2:ℝ)^(P.log2+1) := by dsimp [p]; exact_mod_cast (Nat.lt_log2_self (n := P)).le
    have den : p^(50*D) ≤ (2:ℝ)^(50*D*(P.log2+1)) := by
      rw [Nat.mul_comm (50*D),pow_mul (2:ℝ) (P.log2+1) (50*D)]
      exact pow_le_pow_left₀ p0.le qbound _
    have shrink : (3/4:ℝ)^J ≤ 1 / p^(50*D) :=
      step.trans (one_div_le_one_div_of_le (by positivity) den)
    have den' : 2*(p^5*p^(46*D)) ≤ p^(50*D) := calc
      2*(p^5*p^(46*D)) ≤ p*(p^5*p^(46*D)) := mul_le_mul_of_nonneg_right p2 (by positivity)
      _ = p^(6+46*D) := by rw [pow_add]; ring
      _ ≤ p^(50*D) := pow_le_pow_right₀ p1 (by omega)
    have ratio : p^5 / p^(50*D) ≤ (1/p^(46*D))/2 := by
      rw [div_div,div_le_div_iff₀ (pow_pos p0 _) (by positivity)]
      linarith
    calc
      (M:ℝ)*((3/4)^J*n) = (M*n)*(3/4:ℝ)^J := by ring
      _ ≤ (p^4*p)*(1/p^(50*D)) :=
        mul_le_mul (mul_le_mul Mbound nb (Nat.cast_nonneg n) (by positivity)) shrink
          (by positivity) (by positivity)
      _ = p^5 / p^(50*D) := by ring
      _ ≤ (1/p^(46*D))/2 := ratio
      _ = lam^46/2 := by rw [lamEq,inv_pow,←pow_mul,Nat.mul_comm D 46,one_div]
      _ ≤ ε/2 := by linarith
  exact ⟨by linarith,by linarith [((pow_nonneg lam0.le 46).trans epsFloor)]⟩

set_option linter.unusedVariables false in
/-- Lemma 3 in the stage units of the single-logarithm paper. On failure
the open interval empty of observed values has width ξ/n. -/
theorem lemmaThree {n c d : ℕ} [NeZero n] (v : Fin n → Valuation) (s : State n c)
    (sig : Signature n) (designated : Fin d → Fin n) (owner : Fin c)
    (w P D M : ℕ) (β : ℝ) (large : 150*D ≤ P) (degree : 8 ≤ D)
    (cells : M ≤ P^4) (buyers : n ≤ P) (beta : stageScale P D ^ 30 ≤ β)
    (sound : s.sound v) (size : s.count ≤ M) (limit : 2*((w+d)*c+1) ≤ M)
    (initial : s.cap n) :
    let η := coarseAccuracy P D β
    let ε := fineAccuracy P D β
    let ξ := stageScale P D * η
    ∃ (pos : 0 < ξ/(2*n)) (scale : 2*(n:ℝ)*(ξ/(2*n)) ≤ ξ),
      Dialogue.Checked v (PassSpec v s sig designated w (ξ/(2*n)) η ε)
        (roundNumber P D * roundCost n c w d)
        (pass s sig designated owner w (roundNumber P D) (ξ/(2*n)) ξ pos scale) := by
  dsimp only
  let η := coarseAccuracy P D β
  let ξ := stageScale P D * η
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have p0 : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have scale0 : 0 < stageScale P D := by unfold stageScale; positivity
  have βpos : 0 < β := (pow_pos scale0 30).trans_le beta
  have ηpos : 0 < η := by dsimp [η,coarseAccuracy]; positivity
  have ξpos : 0 < ξ := mul_pos scale0 ηpos
  have pos : 0 < ξ/(2*n) := by positivity
  have scale : 2*(n:ℝ)*(ξ/(2*n)) ≤ ξ := le_of_eq (by field_simp)
  have budget := precision_budget large degree cells buyers beta
  exact ⟨pos,scale,pass_checked v s sig designated owner w (roundNumber P D) M
    (ξ/(2*n)) ξ η (fineAccuracy P D β) n pos scale sound size limit (by positivity) initial
    budget.1 budget.2⟩

end
end Cake.SingleLog.Rounding
