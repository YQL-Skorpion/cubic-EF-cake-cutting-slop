import Cake.SingleLog.RoundingPrecision

/-! Converting the actual per-pass scalar query count to the
single-logarithm stage cost with constants independent of the population. -/
namespace Cake.SingleLog.Rounding
open Cake.NearCubic Cake.NearCubic.Rounding

theorem rounds_linear_log {L D k : ℕ} (hL : 0 < L) (hk : 0 < k) :
    roundNumber (L*(k+2)) D ≤ 150*D*(L.log2+4)*(1+k.log2) := by
  have one : 4*L*k < 4*2^(L.log2+1)*2^(k.log2+1) := by
    have h₁ := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := L)) (by decide : 0<4)
    exact Nat.mul_lt_mul_of_lt_of_le h₁ Nat.lt_log2_self.le (by positivity)
  have bound : L*(k+2) < 2^(L.log2+k.log2+4) := by
    calc
      L*(k+2) ≤ L*(4*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*L*k := by ring
      _ < 4*2^(L.log2+1)*2^(k.log2+1) := one
      _ = 2^(L.log2+k.log2+4) := by rw [pow_add,pow_add,pow_succ,pow_succ]; ring
  have lg := (Nat.log2_lt (Nat.mul_pos hL (by omega : 0 < k+2)).ne').mpr bound
  have compare : (L*(k+2)).log2+1 ≤ (L.log2+4)*(1+k.log2) := by nlinarith only [lg]
  calc
    roundNumber (L*(k+2)) D = (150*D)*((L*(k+2)).log2+1) := by unfold roundNumber; ring
    _ ≤ (150*D)*((L.log2+4)*(1+k.log2)) := Nat.mul_le_mul_left _ compare
    _ = _ := by ring

theorem roundCost_le {n c d w k A : ℕ} (buyers : n≤k) (colors : c≤A*k) (extra : d≤2*w)
    (hk : 0<k) (hw : 0<w) :
    roundCost n c w d ≤ (6*A+2)*k^2*w := by
  have m := Nat.mul_le_mul (show w+d ≤ 3*w by omega) colors
  have one : 1 ≤ w*k := Nat.mul_pos hw hk
  have cells : (w+d)*c+1 ≤ (3*A+1)*w*k := by nlinarith only [m,one]
  calc
    roundCost n c w d ≤ ((3*A+1)*w*k)*(2*k) :=
      Nat.mul_le_mul cells (Nat.mul_le_mul_left 2 buyers)
    _ = _ := by ring

/-- Bound for a full physical pass with d designated rows and c colors. -/
theorem pass_query_bound {L D n c d w k A : ℕ} (hL : 0<L)
    (buyers : n≤k) (colors : c≤A*k) (extra : d≤2*w) (hk : 0<k) (hw : 0<w) :
    roundNumber (L*(k+2)) D * roundCost n c w d ≤
      (150*D*(L.log2+4)*(6*A+2)) * k^2 * w * (1+k.log2) := by
  calc
    _ ≤ (150*D*(L.log2+4)*(1+k.log2))*((6*A+2)*k^2*w) :=
      Nat.mul_le_mul (rounds_linear_log hL hk) (roundCost_le buyers colors extra hk hw)
    _ = _ := by ring

end Cake.SingleLog.Rounding
