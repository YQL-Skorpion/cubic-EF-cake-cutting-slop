import Cake.NearCubic.Accounting

/-! The split charge in Section 5. All charges here are integers before the
common logarithmic factor is applied. A prescribed child can receive a debt
from its parent only up to the cubic decrease at its own immediate split. -/

namespace Cake.SingleLog

/-- Cubic potential released when a population breaks into the indicated parts. -/
def decrease {t : ℕ} (k : ℕ) (sizes : Fin t → ℕ) := k ^ 3 - ∑ i, sizes i ^ 3

theorem sum_cubes_le {t k : ℕ} (sizes : Fin t → ℕ) (pop : ∑ i, sizes i = k) :
    ∑ i, sizes i ^ 3 ≤ k ^ 3 := by
  have one (i : Fin t) : sizes i ≤ k := pop ▸ Finset.single_le_sum (f := sizes)
    (fun j _ => Nat.zero_le (sizes j)) (Finset.mem_univ i)
  calc
    ∑ i, sizes i ^ 3 = ∑ i, sizes i * sizes i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ ∑ i, sizes i * k ^ 2 := Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (one i) 2)
    _ = k ^ 3 := by rw [← Finset.sum_mul, pop]; ring

theorem decrease_add_children {t k : ℕ} (sizes : Fin t → ℕ) (pop : ∑ i, sizes i = k) :
    decrease k sizes + ∑ i, sizes i ^ 3 = k ^ 3 :=
  Nat.sub_add_cancel (sum_cubes_le sizes pop)

/-- If every part leaves at least s buyers outside it, the current split pays k²s. -/
theorem decrease_of_largest {t k s : ℕ} (sizes : Fin t → ℕ) (pop : ∑ i, sizes i = k)
    (hs : s ≤ k) (outside : ∀ i, sizes i ≤ k - s) :
    k ^ 2 * s ≤ decrease k sizes := by
  have bound : ∑ i, sizes i ^ 3 ≤ k * (k - s) ^ 2 := by
    calc
      _ = ∑ i, sizes i * sizes i ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i, sizes i * (k - s) ^ 2 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (outside i) 2)
      _ = _ := by rw [← Finset.sum_mul, pop]
  have h : k - s + s = k := Nat.sub_add_cancel hs
  have hsq := Nat.mul_le_mul_left (k-s) (show k-s ≤ k by omega)
  have hh := Nat.mul_le_mul_left k hsq
  have amount := decrease_add_children sizes pop
  have simplify := congrArg (fun x : ℕ => k^2 * x) h
  nlinarith only [bound, hh, amount, simplify]

/-- A successful first pass with budget 8(s+1) can use this split's own decrease. -/
theorem first_pass_charge {t k s : ℕ} (sizes : Fin t → ℕ) (pop : ∑ i, sizes i = k)
    (hs : 0 < s) (hsk : s ≤ k) (outside : ∀ i, sizes i ≤ k-s) :
    k ^ 2 * (8*(s+1)) ≤ 16 * decrease k sizes := by
  have h := Nat.mul_le_mul_left (k^2) (show s+1 ≤ 2*s by omega)
  have := decrease_of_largest sizes pop hsk outside
  nlinarith

/-- The next binary split pays for its parent's class count. Both sides contain
at least one buyer for each four pairs (rounded down, plus one). -/
theorem prescribed_charge {k s w u a b : ℕ}
    (child : k-s = a+b) (outside : s ≤ k) (classes : w ≤ k)
    (overflow : 8*(s+1) < w) (pairs : (w-s)/2 ≤ u)
    (left : u/4+1 ≤ a) (right : u/4+1 ≤ b) :
    k^2*w ≤ 256*((a+b)^3 - (a^3+b^3)) := by
  have wa : w ≤ 16*a := by omega
  have wb : w ≤ 16*b := by omega
  have ksmall : k ≤ 2*(a+b) := by omega
  have side : (a+b)*w ≤ 32*(a*b) := by
    nlinarith [Nat.mul_le_mul_left a wb, Nat.mul_le_mul_left b wa]
  have h := Nat.mul_le_mul_right w (Nat.pow_le_pow_left ksmall 2)
  have h' := Nat.mul_le_mul_left (a+b) side
  have identity : (a+b)^3 = a^3+b^3 + 3*(a*b)*(a+b) := by ring
  rw [identity, Nat.add_sub_cancel_left]
  nlinarith

/-- Work in a final attempted class budget w includes all earlier attempts,
provided the successive starting budgets at least double. -/
theorem geometric_budgets {m : ℕ} (budget : ℕ → ℕ)
    (doubles : ∀ i < m, 2 * budget i ≤ budget (i+1)) :
    (∑ i ∈ Finset.range (m+1), budget i) + budget 0 ≤ 2*budget m := by
  induction m with
  | zero => simp [Nat.two_mul]
  | succ m ih =>
    have old := ih (fun i hi => doubles i (by omega))
    rw [Finset.sum_range_succ]
    have := doubles m (by omega)
    omega

end Cake.SingleLog
