import Cake.NearCubic.Precision
import Mathlib.Data.Nat.Log

/-! Choose the outer binary scale from the actual inverse-polynomial margin.
The exponent of n is independent of the stage's accuracy constant. -/
namespace Cake.NearCubic.Rounding
noncomputable section

def scale (n e a : ℕ) := (e+a+20)*(n.log2+16)

theorem scale_time (n e a : ℕ) : scale n e a+1 ≤ (16*(e+a+20)+1)*(1+n.log2) := by
  unfold scale; nlinarith

theorem scale_base (n : ℕ) : 1000*n ≤ 2^(n.log2+16) := by
  have h := Nat.lt_log2_self (n := n)
  rw [pow_add]
  have h' : n ≤ 2^(n.log2+1) := by omega
  rw [pow_succ] at h'
  norm_num; omega

theorem scale_covers {n e a M : ℕ} (_hn : 1≤n) (size : M≤(1000*n)^a) :
    1≤scale n e a ∧ M≤2^scale n e a ∧ n≤2^scale n e a := by
  let base : ℕ := 2^(n.log2+16)
  have fit : 1000*n ≤ base := scale_base n
  have major : base^(e+a+20) = 2^scale n e a := by
    dsimp only [base,scale]; rw [←pow_mul,Nat.mul_comm (n.log2+16)]
  have one : 1≤base := Nat.pow_pos (by decide : 0<2)
  have h := (Nat.pow_le_pow_left fit a).trans (Nat.pow_le_pow_right one (show a≤e+a+20 by omega))
  refine ⟨by unfold scale; exact Nat.mul_pos (by omega) (by omega), (size.trans h).trans_eq major,?_⟩
  have first : n ≤ base := by omega
  rw [←major]
  exact first.trans (Nat.le_self_pow (by omega) _)

theorem scale_accuracy {n e a l : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (margin : 1/(1000*(n:ℝ))^e ≤ β) :
    accuracy (scale n e a) l ≤ (1/(1000*(n:ℝ))^12) *
      (β/(16*n*(n+1))) * gapSize (scale n e a) l / 1280 := by
  let Y := (2:ℝ)^(n.log2+16)
  let N := 1000*(n:ℝ)
  have nr : 1≤(n:ℝ) := by exact_mod_cast hn
  have Npos : 0<N := by dsimp [N]; positivity
  have NY : N ≤ Y := by dsimp [N,Y]; exact_mod_cast scale_base n
  have Ybig : (20480:ℝ) ≤ Y := by
    dsimp [Y]; rw [pow_add]
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n.log2)
    norm_num at *; nlinarith
  have Yone : 1≤Y := by linarith
  have yr : (n:ℝ) ≤ Y := by dsimp [N] at NY; linarith
  have yr' : (n:ℝ)+1 ≤ Y := by dsimp [N] at NY; linarith
  have Hpow := pow_le_pow_left₀ Npos.le NY (12+e)
  have prod := mul_le_mul (mul_le_mul Ybig yr (by positivity) (by linarith : (0:ℝ)≤Y)) yr' (by positivity) (by positivity : (0:ℝ)≤Y*Y)
  have necessary : (20480:ℝ)*n*(n+1)*N^(12+e) ≤ (2:ℝ)^scale n e a := by
    calc _ ≤ (Y*Y*Y)*Y^(12+e) := mul_le_mul prod Hpow (by positivity) (by positivity)
         _ = Y^(12+e+3) := by rw [pow_add]; ring
         _ ≤ Y^(e+a+20) := pow_le_pow_right₀ Yone (by omega)
         _ = _ := by dsimp only [Y,scale]; rw [←pow_mul,Nat.mul_comm (n.log2+16)]
  let g := gapSize (scale n e a) l
  have g0 := gap_positive (scale n e a) l
  have bnd : (20480:ℝ)*n*(n+1)*N^12*N^e ≤ (2:ℝ)^scale n e a := by
    simpa [pow_add,mul_assoc] using necessary
  have unit : 1/(2:ℝ)^scale n e a ≤ (1/N^12)*(1/N^e/(16*n*(n+1)))/1280 := by
    field_simp; nlinarith
  have more : 1/N^e/(16*n*(n+1)) ≤ β/(16*n*(n+1)) := by gcongr
  have comp := unit.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left more (by positivity)) (by norm_num)))
  change g/(2:ℝ)^scale n e a ≤ (1/N^12)*(β/(16*n*(n+1)))*g/1280
  calc _ = (1/(2:ℝ)^scale n e a)*g := by ring
       _ ≤ ((1/N^12)*(β/(16*n*(n+1)))/1280)*g := mul_le_mul_of_nonneg_right comp g0.le
       _ = _ := by ring

end
end Cake.NearCubic.Rounding
