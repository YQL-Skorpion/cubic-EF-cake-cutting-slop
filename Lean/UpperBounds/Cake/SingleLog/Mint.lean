import Cake.NearCubic.PhysicalRound
import Cake.NearCubic.GroupPlan
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The actual fractional coloring supplied to the first pass in Section 3.
Labels keep their old grant, banks have constant rates, and each positive
buyer indexes one piece of each of the two families. -/
namespace Cake.SingleLog.Mint
open Finset NearCubic
noncomputable section

abbrev Color (labels groups buyers : ℕ) :=
  Fin labels ⊕ (Fin groups ⊕ (Unit ⊕ (Fin buyers ⊕ Fin buyers)))

def familyRate (scale q midpoint : ℝ) (first : Bool) : ℝ :=
  if first then scale * (1 + (q-midpoint)/4) else scale * (1 - (q-midpoint)/4)

theorem family_rates {scale q midpoint : ℝ} (pos : 0 ≤ scale) (bound : |q| ≤ 1)
    (mid : |midpoint| ≤ 1) (side : Bool) :
    scale/2 ≤ familyRate scale q midpoint side ∧ familyRate scale q midpoint side ≤ 3*scale/2 := by
  obtain ⟨ql,qu⟩ := abs_le.mp bound
  obtain ⟨ml,mu⟩ := abs_le.mp mid
  have up := mul_le_mul_of_nonneg_left (show q-midpoint ≤ 2 by linarith) pos
  have lo := mul_le_mul_of_nonneg_left (show -2 ≤ q-midpoint by linarith) pos
  cases side <;> simp only [familyRate, Bool.false_eq_true, reduceIte] <;> constructor <;> linarith

def spare (groups buyers : ℕ) (S γ r scale : ℝ) := S - groups*γ - r - 2*buyers*scale

def rates {labels groups buyers : ℕ} (base : Fin labels → ℝ) (S γ r scale q midpoint : ℝ) :
    Color labels groups buyers → ℝ :=
  Sum.elim (fun j => base j + spare groups buyers S γ r scale / labels)
    (Sum.elim (fun _ => γ) (Sum.elim (fun _ => r)
      (Sum.elim (fun _ => familyRate scale q midpoint true)
                (fun _ => familyRate scale q midpoint false))))

theorem rates_total {labels groups buyers : ℕ} (hn : 0 < labels) (base : Fin labels → ℝ)
    {S γ r scale q m : ℝ} (remaining : ∑ j, base j = 1 - S) :
    ∑ j : Color labels groups buyers, rates base S γ r scale q m j = 1 := by
  have nz : (labels:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Color, rates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, nsmul_eq_mul, Nat.cast_one, one_mul, remaining, familyRate,
    Bool.false_eq_true, reduceIte]
  unfold spare
  field_simp [nz]
  ring

theorem rates_nonneg {labels groups buyers : ℕ} {base : Fin labels → ℝ}
    {S γ r scale q m : ℝ} (base0 : ∀ j, 0 ≤ base j) (bank0 : 0 ≤ γ) (r0 : 0 ≤ r)
    (scale0 : 0 ≤ scale) (qsmall : |q| ≤ 1) (msmall : |m| ≤ 1)
    (fits : 0 ≤ spare groups buyers S γ r scale) (j : Color labels groups buyers) :
    0 ≤ rates base S γ r scale q m j := by
  rcases j with j | j | j | j | j
  · exact add_nonneg (base0 _) (div_nonneg fits (Nat.cast_nonneg _))
  · exact bank0
  · exact r0
  · exact (div_nonneg scale0 (by norm_num : (0:ℝ) ≤ 2)).trans (family_rates scale0 qsmall msmall true).1
  · exact (div_nonneg scale0 (by norm_num : (0:ℝ) ≤ 2)).trans (family_rates scale0 qsmall msmall false).1

/-- Reindex the colors as a physical rounding plan. The surplus split among base
labels is common, hence does not affect comparisons. -/
def plan {m labels groups buyers : ℕ} (hn : 0 < labels) (base : Fin m → Fin labels → ℝ)
    (S γ r scale midpoint : ℝ) (Q : Fin m → ℝ)
    (remaining : ∀ a, ∑ j, base a j = 1-S) (base0 : ∀ a j, 0 ≤ base a j)
    (bank0 : 0 ≤ γ) (r0 : 0 ≤ r) (scale0 : 0 ≤ scale) (qsmall : ∀ a, |Q a| ≤ 1)
    (msmall : |midpoint| ≤ 1) (fits : 0 ≤ spare groups buyers S γ r scale) :
    NearCubic.Rounding.Plan m (Fintype.card (Color labels groups buyers)) where
  rate a j := rates (base a) S γ r scale (Q a) midpoint ((Fintype.equivFin _).symm j)
  nonneg a j := rates_nonneg (base0 a) bank0 r0 scale0 (qsmall a) msmall fits ((Fintype.equivFin _).symm j)
  total a := ((Fintype.equivFin _).symm.sum_comp _).trans (rates_total hn _ (remaining a))

/-- A buyer's fractional value of each X- or Y-piece is determined by her
single observed average of Q on the bank. -/
theorem family_value {A : Type*} [Fintype A] (mass Q : A → ℝ) (one : ∑ a, mass a = 1)
    (scale midpoint : ℝ) (side : Bool) :
    (∑ a, mass a * familyRate scale (Q a) midpoint side) =
      familyRate scale (∑ a, mass a * Q a) midpoint side := by
  have affine (u v : ℝ) :
      (∑ a, mass a * (u + v*Q a)) = u + v * ∑ a, mass a * Q a := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,one,one_mul,Finset.mul_sum]
    exact congrArg (u + ·) (Finset.sum_congr rfl (fun a _ => by ring))
  cases side
  · simp only [familyRate,Bool.false_eq_true,reduceIte]
    convert affine (scale*(1+midpoint/4)) (-scale/4) using 1
    · apply Finset.sum_congr rfl; intro _ _; ring
    · ring
  · simp only [familyRate,reduceIte]
    convert affine (scale*(1-midpoint/4)) (scale/4) using 1
    · apply Finset.sum_congr rfl; intro _ _; ring
    · ring

/-- The ordinary, low-cost attempt has no X/Y stock or auxiliary bank. -/
def firstPlan {m labels groups : ℕ} (hn : 0 < labels) (base : Fin m → Fin labels → ℝ)
    (S γ : ℝ) (remaining : ∀ a, ∑ j, base a j = 1-S) (base0 : ∀ a j, 0 ≤ base a j)
    (γ0 : 0 ≤ γ) (fits : (groups:ℝ)*γ ≤ S) :
    NearCubic.Rounding.Plan m (labels+groups) where
  rate a j := Fin.addCases (fun i => base a i + (S-groups*γ)/labels) (fun _ => γ) j
  nonneg a j := by
    refine Fin.addCases (motive := fun j =>
      (0:ℝ) ≤ Fin.addCases (fun i => base a i + (S-groups*γ)/labels) (fun _ => γ) j) ?_ ?_ j
    · intro i
      simpa only [Fin.addCases_left] using
        add_nonneg (base0 a i) (div_nonneg (sub_nonneg.mpr fits) (Nat.cast_nonneg labels))
    · intro i
      simpa only [Fin.addCases_right] using γ0
  total a := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, remaining]
    field_simp [show (labels:ℝ) ≠ 0 by exact_mod_cast hn.ne']
    ring

end
end Cake.SingleLog.Mint
