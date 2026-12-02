import Cake.SingleLog.RoundingPrecision
import Cake.SingleLog.PhysicalThreshold
import Cake.NearCubic.StagePrecheck

/-! Fix every precision parameter as a function of a single absolute exponent
from the ordinary stages. Repeated prescribed divisions use the same exponent.
No bound depends on the number of generations. -/
namespace Cake.SingleLog.Schedule
open Rounding NearCubic.Stage PhysicalSplit

def quarter (b : ℕ) := b+25
def degree (b : ℕ) := 4*quarter b
def multiplier (b : ℕ) := 1000+150*degree b
def populationScale (b k : ℕ) := multiplier b*(k+2)
noncomputable def lambda (b k : ℕ) := stageScale (populationScale b k) (degree b)

theorem bounds (b k : ℕ) (hk : 0<k) :
    12 ≤ degree b ∧ 150*degree b ≤ populationScale b k ∧
    1000*k ≤ populationScale b k ∧ 0 < multiplier b := by
  have m : 1000 ≤ multiplier b := by unfold multiplier; omega
  have d : 150*degree b ≤ multiplier b := by unfold multiplier; omega
  have one : multiplier b ≤ populationScale b k := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨by unfold degree quarter; omega,d.trans one,Nat.mul_le_mul m (by omega : k ≤ k+2),by omega⟩

theorem positive (b k : ℕ) (hk : 0<k) : 0 < lambda b k := by
  have big := (bounds b k hk).2.2.1
  have h : 0 < (populationScale b k:ℝ) := by exact_mod_cast (show 0 < populationScale b k by omega)
  unfold lambda stageScale; positivity

theorem below_tolerance (b k : ℕ) (hk : 0<k) : lambda b k ≤ tolerance k := by
  obtain ⟨d,_,big,_⟩ := bounds b k hk
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 1000*(k:ℝ) ≤ populationScale b k := by exact_mod_cast big
  have p1 : (1:ℝ) ≤ populationScale b k := by linarith
  rw [lambda,stageScale,tolerance,←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ (by positivity) h 12).trans (pow_le_pow_right₀ p1 d)

/-- An ordinary inverse-polynomial margin funds a fourth root of λ. -/
theorem ordinary {b k : ℕ} (hk : 0<k) {β : ℝ} (old : ((1000*(k:ℝ))^b)⁻¹ ≤ β) :
    stageScale (populationScale b k) (quarter b) ≤ β ∧ (lambda b k)^30 ≤ β := by
  obtain ⟨d,_,large,_⟩ := bounds b k hk
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have big : 1000*(k:ℝ) ≤ populationScale b k := by exact_mod_cast large
  have p1 : (1:ℝ) ≤ populationScale b k := by linarith
  have hq : b ≤ quarter b := by unfold quarter; omega
  have base : stageScale (populationScale b k) (quarter b) ≤ β := by
    apply le_trans _ old
    refine (inv_le_inv₀ (pow_pos (by linarith : (0:ℝ)<populationScale b k) _) (pow_pos (by linarith : 0<1000*(k:ℝ)) _)).mpr ?_
    exact (pow_le_pow_left₀ (by positivity) big b).trans (pow_le_pow_right₀ p1 hq)
  refine ⟨base,le_trans ?_ base⟩
  unfold lambda stageScale
  rw [inv_pow ((populationScale b k:ℝ)^degree b) 30,←pow_mul]
  apply (inv_le_inv₀ (pow_pos (by linarith : (0:ℝ)<populationScale b k) _) (pow_pos (by linarith : (0:ℝ)<populationScale b k) _)).mpr
  exact pow_le_pow_right₀ p1 (by unfold degree; omega)

/-- The large prescribed child has size at least half its parent, so its required
precision is within the margin that its parent actually returns. -/
theorem inherited {b parent child : ℕ} (hc : 0<child) (hp : 0<parent) (half : parent ≤ 2*child) :
    lambda b child ^ 30 ≤ lambda b parent ^ 15 := by
  have m := (bounds b child hc).2.2.2
  have cp : 2 ≤ populationScale b child := by have := (bounds b child hc).2.2.1; omega
  have pp : 0 < populationScale b parent := by have := (bounds b parent hp).2.2.1; omega
  apply child_precision (by exact_mod_cast pp) (by exact_mod_cast (show 0<populationScale b child by omega))
  have step : populationScale b parent ≤ 2*populationScale b child := by
    unfold populationScale
    calc _ ≤ multiplier b*(2*(child+2)) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  exact_mod_cast step.trans (show 2*populationScale b child ≤ populationScale b child^2 by
    simpa [pow_two] using Nat.mul_le_mul_right (populationScale b child) cp)

theorem physical {b k n : ℕ} {β : ℝ} (hk : 0<k) (buyers : n≤k) (hb : 0<β) (unit : β≤1) :
    let P := populationScale b k
    let r := Real.sqrt (lambda b k)
    0 < β/(P:ℝ)^3 ∧ β/(P:ℝ)^3 ≤ 1 ∧ 100*(k:ℝ) ≤ P ∧
      0<r ∧ 2*lambda b k ≤ r ∧ (n:ℝ)*(2*lambda b k) ≤ r ∧ lambda b k ≤ tolerance k := by
  intro P r
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨d,_,big,_⟩ := bounds b k hk
  have ge : 1000*(k:ℝ) ≤ P := by exact_mod_cast big
  have p1 : (1:ℝ) ≤ P := by linarith
  have p0 : (0:ℝ) < P := by linarith
  have ample : 100*(k:ℝ) ≤ P := by linarith
  obtain ⟨r0,fits,sum⟩ := invoices_from_power (D:=degree b) ample kp (by omega)
  have diff := Nat.cast_le (α:=ℝ).mpr buyers
  have paid := mul_le_mul_of_nonneg_right diff (mul_nonneg (by norm_num : (0:ℝ)≤2) (positive b k hk).le)
  refine ⟨div_pos hb (pow_pos p0 _),(div_le_one (pow_pos p0 _)).mpr (unit.trans (one_le_pow₀ p1)),ample,r0,fits,?_,below_tolerance b k hk⟩
  change (k:ℝ)*(2*lambda b k) ≤ r/4 at sum
  change 0<r at r0
  linarith

end Cake.SingleLog.Schedule
