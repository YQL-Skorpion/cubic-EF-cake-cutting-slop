import Cake.NearCubic.PhaseBounds
import Mathlib.Tactic.FieldSimp

/-! An explicit binary precision schedule for Appendix A. The parameter b
bounds the logarithms of the population, cell count, and required relative
accuracy. One phase uses O((b+1)^2) weighted-median rounds. -/
namespace Cake.NearCubic.Rounding
noncomputable section

def gapSize (b l : ℕ) : ℝ := ((2:ℝ)^(20*b*(l+1)))⁻¹
def accuracy (b l : ℕ) : ℝ := gapSize b l / (2:ℝ)^b
def refTolerance (n b l : ℕ) : ℝ := (2*(n:ℝ)+2)*gapSize b (l+1)
def rounds (b l : ℕ) : ℕ := 3*(20*b*(l+1)+3*b+1)

theorem gap_positive (b l : ℕ) : 0 < gapSize b l := by unfold gapSize; positivity

theorem gap_next (b l : ℕ) : gapSize b (l+1) = gapSize b l / ((2:ℝ)^b)^20 := by
  unfold gapSize
  rw [show 20*b*(l+1+1) = 20*b*(l+1)+b*20 by ring,pow_add,pow_mul (2:ℝ) b 20]
  simp [div_eq_mul_inv,mul_comm]

theorem gap_decreases (b l : ℕ) : gapSize b (l+1) ≤ gapSize b l := by
  rw [gap_next]
  exact div_le_self (gap_positive ..).le (one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem rounds_bound {b l : ℕ} (depth : l ≤ b) : rounds b l ≤ 100*(b+1)^2 := by
  unfold rounds; nlinarith [Nat.mul_le_mul_left b depth]

theorem schedule_budget {b l m n : ℕ} (bpos : 1 ≤ b) (depth : l ≤ b)
    (cells : m ≤ 2^b) (buyers : n ≤ 2^b) :
    (rounds b l:ℝ)*m*refTolerance n b l + m*(n:ℝ)*(3/4:ℝ)^(rounds b l) ≤ accuracy b l := by
  let P := (2:ℝ)^b
  have Ppos : 0<P := by dsimp [P]; positivity
  have Ptwo : 2 ≤ P := by
    simpa [P] using (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) bpos)
  have kmax : (n:ℝ) ≤ P := by dsimp [P]; exact_mod_cast buyers
  have mmax : (m:ℝ) ≤ P := by dsimp [P]; exact_mod_cast cells
  have bp : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have jmax : (rounds b l:ℝ) ≤ 100*P^2 := by
    have h := (rounds_bound depth).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bp 2))
    dsimp [P]; exact_mod_cast h
  have bank := gap_positive b l
  have left : (rounds b l:ℝ)*m*refTolerance n b l ≤ (gapSize b l / P)/2 := by
    have a := mul_le_mul jmax mmax (Nat.cast_nonneg m) (by positivity : 0 ≤ 100*P^2)
    have bnd : 2*(n:ℝ)+2 ≤ 4*P := by linarith
    have a' := mul_le_mul a bnd (by positivity : 0 ≤ 2*(n:ℝ)+2) (by positivity : 0 ≤ 100*P^2*P)
    have a'' := mul_le_mul_of_nonneg_right a' (gap_positive b (l+1)).le
    have coeff : (800:ℝ) ≤ P^15 := by
      have grow := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Ptwo 15)
      norm_num at grow; linarith
    calc _ = (rounds b l*m*(2*(n:ℝ)+2))*gapSize b (l+1) := by unfold refTolerance; ring
         _ ≤ _ := a''
         _ ≤ _ := by
           rw [gap_next]; change 100*P^2*P*(4*P)*(gapSize b l/P^20) ≤ (gapSize b l/P)/2
           field_simp
           linarith
  have right : (m:ℝ)*n*(3/4:ℝ)^(rounds b l) ≤ (gapSize b l/P)/2 := by
    let D := 20*b*(l+1)
    have j := median_decay (D+3*b+1)
    have c := mul_le_mul mmax kmax (Nat.cast_nonneg n) Ppos.le
    have h := mul_le_mul c j (by positivity) (mul_nonneg Ppos.le Ppos.le)
    calc _ ≤ P*P*(1/(2:ℝ)^(D+3*b+1)) := h
         _ = _ := by
           rw [pow_succ,pow_add,show 3*b=b*3 by omega,pow_mul (2:ℝ) b 3]
           change P*P*(1/(2^D*P^3*2)) = ((2^D)⁻¹/P)/2
           field_simp
  change _ ≤ gapSize b l/P
  linarith

end
end Cake.NearCubic.Rounding
