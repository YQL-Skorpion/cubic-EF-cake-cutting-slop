import Cake.SingleLog.PhysicalFamilies
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Paying the prices on the leftover pieces, then rematching the augmented pieces. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {I : Type*} [Fintype I]

def paymentRate (b : I → ℝ) (r : ℝ) (j : I) : ℝ :=
  b j / r + (1 - (∑ l, b l) / r) / Fintype.card I

theorem payment_plan [Nonempty I] (b : I → ℝ) {r : ℝ} (hr : 0 < r) (b0 : ∀ j, 0 ≤ b j)
    (afford : ∑ j, b j ≤ r) :
    (∀ j, 0 ≤ paymentRate b r j) ∧ (∑ j, paymentRate b r j) = 1 := by
  have kpos : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have rest : 0 ≤ 1 - (∑ l, b l) / r := sub_nonneg.mpr ((div_le_one hr).mpr afford)
  constructor
  · intro j
    exact add_nonneg (div_nonneg (b0 _) hr.le) (div_nonneg rest kpos.le)
  · simp only [paymentRate,div_eq_mul_inv,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

/-- The projected payment changes a pairwise comparison by the intended
credit difference, up to the error from measuring the bank in the common unit r. -/
theorem payment_difference (b : I → ℝ) {r z η : ℝ} (hr : 0 < r)
    (cap : ∀ j l, |b j-b l| ≤ r) (bank : |z-r| ≤ η) (j l : I) :
    |(z*paymentRate b r j - z*paymentRate b r l) - (b j-b l)| ≤ η := by
  have eq : z*paymentRate b r j - z*paymentRate b r l -(b j-b l) =
      (b j-b l)*(z-r)/r := by unfold paymentRate; field_simp; ring
  rw [eq, abs_div, abs_mul,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  calc
    |b j-b l| * |z-r| ≤ r*|z-r| := mul_le_mul_of_nonneg_right (cap ..) (abs_nonneg _)
    _ ≤ r*η := mul_le_mul_of_nonneg_left bank hr.le
    _ = η*r := mul_comm _ _

/-- Only the physical grants' recorded accuracy is needed here; no exact
payment on the physical cake is assumed. The output assignment and credits
are chosen from the actual augmented table. -/
theorem reassign_paid (a grant : I → I → ℝ) (bank : I → ℝ) (b : I → ℝ)
    (M : Equiv.Perm I) {r η : ℝ} (hr : 0 < r) (η0 : 0 ≤ η)
    (supp : ∀ i j, a i j + b j ≤ a i (M i) + b (M i))
    (cap : ∀ j l, |b j-b l| ≤ r) (bankAcc : ∀ i, |bank i-r| ≤ η)
    (acc : ∀ i j, |grant i j - bank i * paymentRate b r j| ≤ η) :
    ∃ (N : Equiv.Perm I) (p : I → ℝ),
      Optimal (fun _ _ => True) (fun i j => a i j + grant i j) N ∧
      (∀ j, 0 ≤ p j ∧ p j ≤ 3*(Fintype.card I : ℝ)^2*η) ∧
      (∀ i j, a i j + grant i j + p j ≤ a i (N i) + grant i (N i) + p (N i)) := by
  let G := fun (_ _ : I) => True
  let aug := fun i j => a i j + grant i j
  have feas : Feasible G M := fun _ => trivial
  have near : NearFavorite G aug M (3*η) := by
    intro i j _
    have diff := (abs_le.mp (payment_difference b hr cap (bankAcc i) j (M i))).2
    have lo := (abs_le.mp (acc i (M i))).1
    have hi := (abs_le.mp (acc i j)).2
    dsimp [aug]
    linarith [supp i j]
  obtain ⟨N,opt⟩ := optimal_exists G aug feas
  obtain ⟨p,p0,ps,pCap,_⟩ := supporting_matching G aug N M opt feas (by positivity) near
  exact ⟨N,p,opt,fun j => ⟨p0 j,by linarith [pCap j]⟩,fun i j => ps i j trivial⟩

/-- Translate the subtractive prices into nonnegative actual-grant targets. -/
theorem Assignment.invoice {a : I → I → ℝ} {d r : ℝ} (X : Assignment a d)
    (dr : d ≤ r) (bill : (Fintype.card I : ℝ)*d ≤ r) :
    let b := fun j => d-X.price j
    (∀ j, 0 ≤ b j) ∧ (∑ j, b j) ≤ r ∧
      (∀ j l, |b j-b l| ≤ r) ∧ (∀ i j, a i j+b j ≤ a i (X.ownerPiece i)+b (X.ownerPiece i)) := by
  intro b
  have low (j) : 0 ≤ b j := sub_nonneg.mpr (X.bounded j)
  have high (j) : b j ≤ d := sub_le_self _ (X.nonneg j)
  refine ⟨low,?_,fun j l => abs_le.mpr ⟨by linarith [low j,high l],by linarith [low l,high j]⟩,?_⟩
  · calc
      (∑ j, b j) ≤ ∑ _j : I, d := sum_le_sum fun j _ => high j
      _ ≤ r := by simpa using bill
  · intro i j
    dsimp [b]
    linarith [X.best i j]

end
end Cake.SingleLog.PhysicalSplit
