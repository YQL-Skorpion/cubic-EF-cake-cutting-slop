import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform numerical estimates for physical credit conversion. -/
namespace Cake.SingleLog.PhysicalSplit
noncomputable section

/-- The error in replacing a buyer's normalization of the credits with the common rate.
The two actual base values are arbitrary and cancel from the error. -/
theorem credit_conversion {a b pi pj γ η z R : ℝ} (γpos : 0 < γ) (small : η < γ)
    (close : |z-γ| ≤ η) (cap : |pi-pj| ≤ R) :
    |((a/ z + pi/γ) - (b/z + pj/γ)) - (((a+pi)-(b+pj))/z)| ≤
      R*η/(γ*(γ-η)) := by
  have sides := abs_le.mp close
  have zpos : 0 < z := by linarith [sides.1]
  have cap0 := (abs_nonneg _).trans cap
  have η0 := (abs_nonneg _).trans close
  have eq : ((a/z+pi/γ)-(b/z+pj/γ))-(((a+pi)-(b+pj))/z) =
      (pi-pj)*(z-γ)/(γ*z) := by field_simp; ring
  rw [eq,abs_div,abs_mul,abs_of_pos (mul_pos γpos zpos)]
  apply (div_le_div_iff₀ (mul_pos γpos zpos) (mul_pos γpos (sub_pos.mpr small))).mpr
  have hnum := mul_le_mul cap close (abs_nonneg _) cap0
  have hden := mul_le_mul_of_nonneg_left (show γ-η ≤ z by linarith [sides.1]) γpos.le
  exact mul_le_mul hnum hden (mul_pos γpos (sub_pos.mpr small)).le (mul_nonneg cap0 η0)

/-- The scale hypotheses only require kscale ≤ 1/100 and scale ≤ 1/100. The advertised
scale=(L(k+2))⁻ᴰ satisfies both uniformly. -/
structure Precision (k scale γ : ℝ) : Prop where
  size : 1 ≤ k
  positive : 0 < scale
  small : scale ≤ 1/100
  scaled : k*scale ≤ 1/100
  bank : 0 < γ

namespace Precision
variable {k scale γ : ℝ} (p : Precision k scale γ)
include p

theorem coarse_half : scale^10*γ ≤ γ/2 := by
  have le := pow_le_pow_of_le_one p.positive.le (by linarith [p.small]) (show 1 ≤ 10 by decide)
  have h : scale^10 ≤ 1/2 := by rw [pow_one] at le; linarith [p.small]
  linarith [mul_le_mul_of_nonneg_right h p.bank.le]

theorem reserve : k*(10*k^2*(scale^10*γ))/γ ≤ 1/4 := by
  have cub := pow_le_pow_left₀ (mul_nonneg (by linarith [p.size]) p.positive.le) p.scaled 3
  have extra : scale^7 ≤ 1 := pow_le_one₀ p.positive.le (by linarith [p.small])
  have cube0 : 0 ≤ (k*scale)^3 := by have := p.size; have := p.positive; positivity
  calc
    k*(10*k^2*(scale^10*γ))/γ = 10*((k*scale)^3*scale^7) := by field_simp [ne_of_gt p.bank]
    _ ≤ 10*((1/100:ℝ)^3*1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul cub extra (by have := p.positive; positivity) (by norm_num)
    _ ≤ 1/4 := by norm_num

theorem conversion_error :
    (10*k^2*(scale^10*γ))*(scale^10*γ)/(γ*(γ-scale^10*γ)) ≤ 20*k^2*scale^20 := by
  have h := p.coarse_half
  have den : 0 < γ*(γ-scale^10*γ) := mul_pos p.bank (by linarith [p.bank])
  apply (div_le_iff₀ den).mpr
  have mul0 : 0 ≤ 20*k^2*scale^20*γ := by have := p.bank; positivity
  have h' := mul_le_mul_of_nonneg_left (show γ/2 ≤ γ-scale^10*γ by linarith) mul0
  linarith only [h']

theorem error_for_child {τ : ℝ} (τbig : scale ≤ τ) : 20*k^2*scale^20 ≤ τ*scale^15 := by
  have sq := pow_le_pow_left₀ (mul_nonneg (by linarith [p.size]) p.positive.le) p.scaled 2
  have cap : 20*(k*scale)^2 ≤ 1 := by norm_num at sq ⊢; linarith
  have small : scale^2 ≤ 1 := pow_le_one₀ p.positive.le (by linarith [p.small])
  have lp := p.positive
  calc
    20*k^2*scale^20 = (20*(k*scale)^2*scale^2)*scale^16 := by ring
    _ ≤ 1*scale^16 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using mul_le_mul cap small (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = scale*scale^15 := by ring
    _ ≤ τ*scale^15 := mul_le_mul_of_nonneg_right τbig (by positivity)

theorem cross_after_error : 4*scale^15 + 20*k^2*scale^20 ≤ scale^14/2 := by
  have e := p.error_for_child (le_rfl : scale ≤ scale)
  have l16 : scale^16 ≤ scale^15 := pow_le_pow_of_le_one p.positive.le (by linarith [p.small]) (by decide)
  have l15 : 5*scale^15 ≤ scale^14/2 := by
    have l := mul_le_mul_of_nonneg_right p.small (pow_nonneg p.positive.le 14)
    linarith only [l,pow_nonneg p.positive.le 14]
  linarith

theorem margin_in_child {z h : ℝ} (close : |z-γ| ≤ scale^10*γ)
    (margin : scale^4*(scale^10*γ) ≤ h) : scale^14/2 ≤ h/z := by
  have sides := abs_le.mp close
  have coarse := p.coarse_half
  have zp : 0 < z := by linarith [sides.1,p.bank]
  apply (le_div_iff₀ zp).mpr
  have zle : z ≤ 2*γ := by linarith [sides.2,p.bank]
  have bound := mul_le_mul_of_nonneg_left zle (div_nonneg (pow_nonneg p.positive.le 14) (by norm_num : (0:ℝ)≤2))
  linarith only [bound,margin]

end Precision
end
end Cake.SingleLog.PhysicalSplit
