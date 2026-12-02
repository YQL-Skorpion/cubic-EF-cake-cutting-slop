import Cake.Cubic.CertificatePayments
import Cake.Cubic.CreditsSplit

/-! Bridge the finite matching certificates to the paid physical
comparisons. Menus with a common center contribute their margins additively. -/
namespace Cake.Cubic

open scoped BigOperators Classical
open Credits
noncomputable section

variable {I G F : Type*}

theorem supports_zero {x : I → I → ℝ} {credit : I → ℝ} :
    Supports x credit (fun _ _ => 0) ↔ EnvyFreeWith x credit := by
  constructor <;> intro h i j <;> linarith [h i j]

theorem Supports.weaken {x : I → I → ℝ} {credit : I → ℝ} {gap smaller : I → I → ℝ}
    (h : Supports x credit gap) (le : ∀ i j, smaller i j ≤ gap i j) :
    Supports x credit smaller := by
  intro i j
  linarith [h i j, le i j]

/-- Disjoint menus and cleanup allocations have additive numerical
comparisons. -/
theorem Supports.sum {A : Type*} (s : Finset A) {x : A → I → I → ℝ}
    {credit : A → I → ℝ} {gap : A → I → I → ℝ}
    (h : ∀ a ∈ s, Supports (x a) (credit a) (gap a)) :
    Supports (fun i j => ∑ a ∈ s, x a i j) (fun i => ∑ a ∈ s, credit a i)
      (fun i j => ∑ a ∈ s, gap a i j) := by
  intro i j
  have all := Finset.sum_le_sum fun a ha => h a ha i j
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib] using all

theorem centeredMenu_supports {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) :
    Supports (fun i j => featureValue v i (M.feature j)) M.credit
      (fun i j => if j = h then M.utility i else 0) := by
  classical
  intro i j
  by_cases atCenter : j = h
  · subst j
    simp only [if_true, M.center_feature, M.center_credit, featureValue, Option.elim_none,
      sub_zero, CenteredMenu.utility]
    linarith
  · have comp := M.envy_free i j
    simp only [if_neg atCenter]
    linarith

/-- A common certificate on groups that survived the menu supplies the
margin used to pay for a coupon to this center. -/
theorem centeredMenu_learned {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) (T : I → ℝ)
    (learned : ∀ i, T i ≤ M.utility i) :
    Supports (fun i j => featureValue v i (M.feature j)) M.credit
      (fun i j => if j = h then T i else 0) := by
  classical
  apply (centeredMenu_supports M).weaken
  intro i j
  by_cases e : j = h <;> simp [e, learned]

theorem thresholdMenu_supports [Fintype I] {v : I → F → ℝ}
    {offer : G → Finset F} {h : I} {b d : ℝ}
    {M : CenteredMenu v offer h b} (result : ThresholdMenu M d) :
    Supports
      (fun i j => featureValue v i (if j ∈ result.high then M.feature j else none))
      result.credit (fun i j => if (i ∈ result.high ↔ j ∈ result.high) then 0 else d) := by
  classical
  intro i j
  linarith [result.margins i j]

end
end Cake.Cubic
