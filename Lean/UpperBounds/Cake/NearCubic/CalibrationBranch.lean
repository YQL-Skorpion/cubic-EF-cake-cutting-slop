import Cake.NearCubic.Calibration
import Cake.NearCubic.PrivateFee

/-! The second, relative inspection of the two temporary trials. Small
measured shortfalls fund the split on their *actual* residual bank. If
no split applies then both private templates supply the calibrated
intervals subsequently used in the fine tests. -/
namespace Cake.NearCubic.Calibration
open Physical Matching Stage Witness Invoices PrivateFee
open scoped BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

def coupon (r i : Fin n) (L : Layer n) : Piece (PrivateParent n) :=
  templateCoupon none L.anchor.position (total r L.anchor.left) (total i L.anchor.left)

/-- Turn the stored race endpoint into a measured coupon in the original
private parent; there is nothing to cut upon discarding the temporary bank. -/
theorem coupon_valid (v : Fin n → Valuation) (W : Fin n → List (Cell n)) (home r i : Fin n) (b : Fin n → ℝ)
    (L : Layer n) (valid : ValidLayer v W home b L) (money : Fin n → List (Cell n)) (H : 0<total r L.anchor.left) :
    Good v r i (charts (W home) money) (coupon r i L) ∧ ref (coupon r i L)=total r L.anchor.left ∧ val (coupon r i L)=total i L.anchor.left := by
  have c := valid.charts home; rw [valid.atHome] at c
  have closed : 0≤L.anchor.position := by
    by_contra! early
    have m := prefix_mono (v r) (W home) early.le
    rw [prefix_zero,←(c.2.2.2 r).1] at m; linarith
  refine ⟨⟨closed,⟨(prefix_zero ..).symm,(prefix_zero ..).symm⟩,(c.2.2.2 r).1,(c.2.2.2 i).1⟩,?_,?_⟩ <;> simp [coupon,templateCoupon,origin,ref,val]

/-- The P3 tests are in original units; this lemma checks the actual
conversion to the hypotheses of the measured split after a low-D outcome. -/
theorem temporary_branch (v : Fin n → Valuation) (W : Bool → Fin n → List (Cell n)) (home : Fin n)
    (b D : Fin n → ℝ) (L : Bool → Layer n) (valid : ∀ s, ValidLayer v (W s) home b (L s))
    (G : Fin n → Fin n → Prop) (T : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n)) (feasible : Feasible G M)
    {N : ℝ} (hn : N=1000*(n:ℝ)) (hn2 : 2≤(n:ℝ)) (b0 : ∀ i, 0≤b i) (present : ∃ i, 0<b i)
    (p3 : ∀ i j, G i j → T i j ≤ T i (M i)+8*N*D i) :
    let C := reserve b L; let t := 1/N^1500; let a := fun i j => T i j/C i; let tau := tolerance n
    (∃ i, t*C i<D i) ∨
    ((∃ h, 0<C h) ∧ (∃ h, C h=0) ∧ (∀ i, C i=0 → ∀ j, G i j → T i j ≤ T i (M i)) ∧
      (∀ i, 0<C i → ∀ j, G i j → a i j ≤ a i (M i)+tau)) ∨
    (∃ z : ID n, ∃ O : Equiv.Perm (Fin n), Feasible G O ∧ Nonempty (Seed Bool (fun i j => G i (O j))
      (fun i j => a i (O j)) (bitMass (fun i => chart b L i z/C i)) tau ((1/N^30)/(4*((n:ℝ)+1))/(128*n)))) ∨
    (∀ i, 0<b i ∧ C i ≤ 4*(n:ℝ)*b i ∧ ∀ s, b i ≤ total i (L s).anchor.left ∧ total i (L s).anchor.left ≤ C i) := by
  intro C t a tau
  by_cases high : ∃ i, t*C i<D i
  · exact Or.inl high
  right
  have N0 : 0<N := by linarith
  have N1 : 1≤N := by linarith
  have c0 i : 0≤C i := (b0 i).trans (component v W home b L valid b0 i none).2
  have small i : D i ≤ t*C i := le_of_not_gt fun h => high ⟨i,h⟩
  have cbound : 8*N*t ≤ tau := by
    change 8*N*(1/N^1500) ≤ 1/(1000*(n:ℝ))^12; rw [←hn]; field_simp
    have le : (8:ℝ) ≤ N^1487 := by have := pow_le_pow_right₀ N1 (show 1 ≤ 1487 by decide); rw [pow_one] at this; linarith
    exact le
  have nearP i (positive : 0<C i) j (ij : G i j) : a i j ≤ a i (M i)+tau := by
    change T i j/C i ≤ T i (M i)/C i+tau
    apply (div_le_iff₀ positive).mpr
    rw [add_mul,div_mul_cancel₀ _ positive.ne']
    nlinarith only [p3 i j ij,mul_le_mul_of_nonneg_left (small i) (show 0≤8*N by positivity),mul_le_mul_of_nonneg_right cbound positive.le]
  by_cases null : ∃ h, C h=0
  · left
    obtain ⟨h,hp⟩ := present
    refine ⟨⟨h,hp.trans_le (component v W home b L valid b0 h none).2⟩,null,?_,nearP⟩
    intro i ci j ij
    have low : D i≤0 := by simpa [ci] using small i
    linarith [p3 i j ij,mul_nonpos_of_nonneg_of_nonpos (show 0≤8*N by positivity) low]
  right
  have pos i : 0<C i := lt_of_le_of_ne (c0 i) (fun eq => null ⟨i,eq.symm⟩)
  rcases relative v W home b L valid b0 pos hn hn2 with ⟨z,low,high,span⟩ | yes
  · left
    have near : NearFavorite G a M (tolerance (Fintype.card (Fin n))) := fun i j edge => by simpa using nearP i (pos i) j edge
    obtain ⟨O,feas,seed⟩ := original_discrepancy G a M feasible near (fun i => chart b L i z/C i)
      (show 0<1/N^30 by positivity) (fun i => ⟨div_nonneg (component v W home b L valid b0 i z).1 (pos i).le,
        (div_le_one (pos i)).mpr (component v W home b L valid b0 i z).2⟩) ⟨low,high,span⟩
    exact ⟨z,O,feas,by simpa [tau] using seed⟩
  · exact Or.inr yes

end
end Cake.NearCubic.Calibration
