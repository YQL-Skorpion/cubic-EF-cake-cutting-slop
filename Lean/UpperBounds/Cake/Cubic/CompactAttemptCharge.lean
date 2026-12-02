import Cake.Cubic.CompactParameters
import Cake.Cubic.CompactThroughCouponExecution
import Cake.Cubic.CompactFreshExecution

/-! A uniform query-clock budget for a complete bounded compact attempt. -/

namespace Cake.Cubic

def compactAttemptHorizon (n m : ℕ) : ℕ :=
  12582912 * n ^ 3 + compactThroughCouponHorizon n m (CompactParameters.proposalCount n) +
    compactFreshHorizon (CompactParameters.parentCount n + 2 * n) n
      (CompactParameters.proposalCount n)

def compactAttemptStepsPred (n m : ℕ) : ℕ := compactAttemptHorizon n m - 1

theorem compactAttemptStepsPred_succ {n : ℕ} (hn : 0 < n) (m : ℕ) :
    compactAttemptStepsPred n m + 1 = compactAttemptHorizon n m := by
  have first : 0 < 12582912 * n ^ 3 := Nat.mul_pos (by decide) (pow_pos hn _)
  unfold compactAttemptStepsPred compactAttemptHorizon
  omega

theorem compactAttemptHorizon_cubic {n m sampleConstant : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ sampleConstant * n) :
    compactAttemptHorizon n m ≤ (3 * sampleConstant + 14680194) * n ^ 3 := by
  have n_le_cube : n ≤ n ^ 3 := by
    have hpow : 1 ≤ n ^ 2 := (pow_pos (by omega : 0 < n) _ : 0 < n ^ 2)
    calc
      n = n * 1 := by simp
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n hpow
      _ = n ^ 3 := by ring
  have square_le_cube : n ^ 2 ≤ n ^ 3 := by
    calc
      n ^ 2 = n ^ 2 * 1 := by simp
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) (by omega)
      _ = n ^ 3 := by ring
  have training : compactCenterHorizon n m * n ≤ (3 * sampleConstant) * n ^ 3 := by
    calc
      compactCenterHorizon n m * n = (m * n) * (n + 3) := by
        unfold compactCenterHorizon
        ring
      _ ≤ (sampleConstant * n * n) * (3 * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right n hm) (by omega)
      _ = (3 * sampleConstant) * n ^ 3 := by ring
  have coupons : compactCouponOwnerHorizon n (CompactParameters.proposalCount n) * n ≤ 64 * n ^ 3 := by
    calc
      compactCouponOwnerHorizon n (CompactParameters.proposalCount n) * n = (32 * n ^ 2) * (n + 2) := by
        unfold compactCouponOwnerHorizon CompactParameters.proposalCount
        ring
      _ ≤ (32 * n ^ 2) * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * n ^ 3 := by ring
  have labels : CompactParameters.parentCount n + 2 * n ≤ 2097154 * n ^ 3 := by
    unfold CompactParameters.parentCount
    calc
      2097152 * n ^ 2 + 2 * n ≤ 2097152 * n ^ 3 + 2 * n ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ square_le_cube) (Nat.mul_le_mul_left _ n_le_cube)
      _ = 2097154 * n ^ 3 := by ring
  have proposals : (n * CompactParameters.proposalCount n) * (2 * (n + 1) + 1) ≤ 64 * n ^ 3 := by
    calc
      (n * CompactParameters.proposalCount n) * (2 * (n + 1) + 1) = (16 * n ^ 2) * (2 * n + 3) := by
        unfold CompactParameters.proposalCount
        ring
      _ ≤ (16 * n ^ 2) * (4 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * n ^ 3 := by ring
  calc
    compactAttemptHorizon n m ≤ 12582912 * n ^ 3 + ((3 * sampleConstant) * n ^ 3 + 64 * n ^ 3) +
        (2097154 * n ^ 3 + 64 * n ^ 3) := by
      unfold compactAttemptHorizon compactThroughCouponHorizon compactFreshHorizon
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add training coupons) _)
        (Nat.add_le_add labels proposals)
    _ = (3 * sampleConstant + 14680194) * n ^ 3 := by ring

theorem compactAttemptStepsPred_cubic {n m sampleConstant : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ sampleConstant * n) :
    compactAttemptStepsPred n m + 1 ≤ (3 * sampleConstant + 14680194) * n ^ 3 := by
  rw [compactAttemptStepsPred_succ (by omega : 0 < n)]
  exact compactAttemptHorizon_cubic hn hm

end Cake.Cubic
