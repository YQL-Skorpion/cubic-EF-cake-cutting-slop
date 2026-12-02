import Cake.SingleLog.PhysicalSplit
import Mathlib.Analysis.Real.Sqrt

/-! Choose one threshold from the recorded net utilities of the two families.
Designated rows on the two sides of the common statistic stay on the intended
sides of the threshold even after the two physical assignments. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Finset Classical
noncomputable section
variable {I : Type*}

/-- The kth-power choice of scale verifies the explicit bounds used by the
child conversion and price invoices, independently of the valuations. -/
theorem precision_from_power {k P γ : ℝ} {D : ℕ} (large : 100*k ≤ P) (kpos : 1 ≤ k)
    (degree : 2 ≤ D) (γpos : 0 < γ) : Precision k ((P^D)⁻¹) γ := by
  have Ppos : 0 < P := by linarith
  have Pbig : 1 ≤ P := by linarith
  have den : P ≤ P^D := by simpa using pow_le_pow_right₀ Pbig (show 1 ≤ D by omega)
  have powPos : 0 < P^D := pow_pos Ppos _
  refine ⟨kpos,inv_pos.mpr powPos,?_,?_,γpos⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [←div_eq_mul_inv]
    exact (div_le_iff₀ powPos).mpr (by linarith)

/-- Both invoice bounds for the auxiliary bank: each individual credit is
at most its value and the sum is affordable. -/
theorem invoices_from_power {k P : ℝ} {D : ℕ} (large : 100*k ≤ P) (kpos : 1 ≤ k)
    (degree : 2 ≤ D) :
    let scale := (P^D)⁻¹
    0 < Real.sqrt scale ∧ 2*scale ≤ Real.sqrt scale ∧ k*(2*scale) ≤ Real.sqrt scale/4 := by
  intro scale
  have Ppos : 0 < P := by linarith
  have Pbig : 1 ≤ P := by linarith
  have sc0 : 0 < scale := inv_pos.mpr (pow_pos Ppos _)
  have squareBound : P^2 ≤ P^D := pow_le_pow_right₀ Pbig degree
  have small : P^2 * scale ≤ 1 := by
    change P^2*(P^D)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (pow_pos Ppos _)]
    exact squareBound
  have r0 := Real.sqrt_pos.mpr sc0
  have r2 := Real.sq_sqrt sc0.le
  have cap : P * Real.sqrt scale ≤ 1 := by
    have e : (P*Real.sqrt scale)^2 ≤ 1 := by rw [mul_pow,r2]; exact small
    nlinarith
  have tiny : 8*k*Real.sqrt scale ≤ 1 := by
    have v := mul_le_mul_of_nonneg_right (show 8*k ≤ P by linarith) r0.le
    linarith
  have total : k*(2*scale) ≤ Real.sqrt scale / 4 := by
    have v := mul_le_mul_of_nonneg_right tiny r0.le
    have e : 8*k*Real.sqrt scale * Real.sqrt scale = 8*k*scale := by
      rw [mul_assoc, ← sq, r2]
    linarith [e]
  constructor
  · exact r0
  · exact ⟨by linarith [mul_le_mul_of_nonneg_right kpos (mul_nonneg (by norm_num : (0:ℝ)≤2) sc0.le)],total⟩

/-- The precision lower bound on β in the next large child, independent of
the number of recursive generations. -/
theorem child_precision {P Q : ℝ} {D : ℕ} (p0 : 0 < P) (q0 : 0 < Q)
    (child : P ≤ Q^2) : ((Q^D)⁻¹)^30 ≤ ((P^D)⁻¹)^15 := by
  simp only [inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    (P^D)^15 ≤ ((Q^2)^D)^15 := pow_le_pow_left₀ (pow_pos p0 D).le (pow_le_pow_left₀ p0.le child D) 15
    _ = (Q^D)^30 := by simp only [← pow_mul]; congr 1; omega

/-- A threshold chosen from recorded utilities. Every comparison is at least
the margin needed for the prescribed child's fractional seed. -/
theorem choose_threshold [Fintype I] [Nonempty I] {a b : I → I → ℝ} {d k scale γ : ℝ}
    (prec : Precision k scale γ) (size : (Fintype.card I : ℝ) ≤ k)
    (X : Assignment a d) (Y : Assignment b d) :
    let η := scale^10*γ
    let g := scale^3*η
    ∃ c, |c| ≤ g ∧ ∀ i, scale^4*η ≤ |X.utility i-Y.utility i-c| := by
  intro η g
  let count : ℝ := Fintype.card I
  have ηpos : 0 < η := mul_pos (pow_pos prec.positive _) prec.bank
  have gpos : 0 < g := mul_pos (pow_pos prec.positive _) ηpos
  have npos : 0 < count+1 := by dsimp [count]; positivity
  have hpos : 0 < g/(count+1) := div_pos gpos npos
  obtain ⟨c,l,u,away⟩ := Financing.clear_threshold (fun i => X.utility i - Y.utility i) (a := -g) hpos
  have cap : (2*count+1)* (g/(count+1)) ≤ 2*g := by
    rw [←mul_div_assoc,div_le_iff₀ npos]
    nlinarith
  refine ⟨c,abs_le.mpr ⟨l,by change c ≤ -g+(2*count+1)*(g/(count+1)) at u; linarith⟩,?_⟩
  intro i
  apply le_trans _ (away i)
  apply (le_div_iff₀ npos).mpr
  have csmall : (count+1)*scale ≤ 1 := by
    have ck := mul_le_mul_of_nonneg_right size prec.positive.le
    dsimp [count]; linarith [prec.scaled,prec.small]
  have v := mul_le_mul_of_nonneg_right csmall gpos.le
  change scale^4*η*(count+1) ≤ scale^3*η
  dsimp only [g] at v
  linarith only [v]

/-- If the ideal integrals have the stated lead, every selected upper/lower
representative keeps its side. Counts of such buyers therefore survive
threshold selection. -/
theorem designated_side {a b : I → I → ℝ} {d ε g c x y : ℝ}
    (X : Assignment a d) (Y : Assignment b d) (i : I) (threshold : |c| ≤ g)
    (fineX : ∀ j, |a i j-x| ≤ ε) (fineY : ∀ j, |b i j-y| ≤ ε) :
    (g + 2*ε < x-y → chooseFirst X Y c i) ∧
    (g + 2*ε < y-x → ¬chooseFirst X Y c i) := by
  have hx := abs_le.mp (X.utility_close i fineX)
  have hy := abs_le.mp (Y.utility_close i fineY)
  obtain ⟨cl,cu⟩ := abs_le.mp threshold
  unfold chooseFirst
  constructor <;> intro h <;> linarith [hx.1,hx.2,hy.1,hy.2]

end
end Cake.SingleLog.PhysicalSplit
