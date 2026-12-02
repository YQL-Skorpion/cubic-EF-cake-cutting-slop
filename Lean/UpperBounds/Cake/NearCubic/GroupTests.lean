import Cake.NearCubic.GroupPlan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Centered class-separation tests

A test adds balanced label rates on its measured set and its complement.
Labels are indexed by their newly matched buyers. Null labels receive zero. -/
namespace Cake.NearCubic.GroupPlan
noncomputable section
open Finset Classical
open scoped BigOperators

variable {I C A B : Type*} [Fintype I] [DecidableEq I] [Fintype A]
structure Test (I C : Type*) (positive : Finset I) where
  high : Finset I
  positiveHigh : high ⊆ positive
  part : C → Bool
  mid : ℝ
  mid0 : 0 ≤ mid
  mid1 : mid ≤ 1

def Test.slope {pos : Finset I} (w : Test I C pos) (ρ : ℝ) (j : I) : ℝ :=
  ρ*((if j ∈ w.high then 1 else 0) - (if j ∈ pos then (w.high.card:ℝ)/pos.card else 0))

def Test.score {pos : Finset I} (w : Test I C pos) (ρ : ℝ) (j : I) (z : ℝ) : ℝ :=
  w.slope ρ j * (z-w.mid)

private theorem sum_indicator (S : Finset I) (d : ℝ) :
    ∑ i : I, (if i ∈ S then d else 0) = (S.card:ℝ)*d := by
  rw [← Finset.sum_filter]; simp

theorem Test.slope_zero {pos : Finset I} (w : Test I C pos) (hp : 0 < pos.card) (ρ : ℝ) :
    ∑ i, w.slope ρ i = 0 := by
  unfold slope
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,sum_indicator,sum_indicator]
  have h : (pos.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp <;> ring

theorem Test.score_cancels {pos : Finset I} (w : Test I C pos) (hp : 0 < pos.card)
    (ρ z : ℝ) : ∑ j, w.score ρ j z = 0 := by
  simp only [score,← Finset.sum_mul,w.slope_zero hp,zero_mul]

private theorem ratio_bounds {pos : Finset I} (w : Test I C pos) (hp : 0 < pos.card) :
    0 ≤ (w.high.card:ℝ)/pos.card ∧ (w.high.card:ℝ)/pos.card ≤ 1 := by
  refine ⟨by positivity,(div_le_iff₀ (by exact_mod_cast hp)).mpr ?_⟩
  simpa using (show (w.high.card:ℝ) ≤ pos.card by exact_mod_cast Finset.card_le_card w.positiveHigh)

theorem Test.score_bound {pos : Finset I} (w : Test I C pos) (hp : 0 < pos.card)
    {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (j : I) : |w.score ρ j z| ≤ ρ := by
  obtain ⟨lo,hi⟩ := ratio_bounds w hp
  have sc : |w.slope ρ j| ≤ ρ := by
    unfold slope; rw [abs_mul,abs_of_nonneg hρ]
    apply mul_le_of_le_one_right hρ
    by_cases H : j ∈ w.high
    · simp only [if_pos H,if_pos (w.positiveHigh H)]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    · by_cases P : j ∈ pos
      · simp only [if_neg H,if_pos P]; exact abs_le.mpr ⟨by linarith,by linarith⟩
      · simp [H,P]
  have unit : |z-w.mid| ≤ 1 := abs_le.mpr ⟨by linarith [w.mid1],by linarith [w.mid0]⟩
  exact (abs_mul _ _).le.trans ((mul_le_of_le_one_right (abs_nonneg _) unit).trans sc)

/-- The same test is weakly beneficial against *every* competing label, including nulls.
It yields the full gap when the other positive label has the opposite bit. -/
theorem Test.preference {pos : Finset I} (w : Test I C pos) (hp : 0 < pos.card)
    {ρ g : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (z : I → ℝ)
    (high : ∀ i ∈ w.high, w.mid + g/2 ≤ z i)
    (low : ∀ i ∈ pos, i ∉ w.high → z i ≤ w.mid - g/2)
    (i : I) (pi : i ∈ pos) (j : I) :
    w.score ρ j (z i) ≤ w.score ρ i (z i) ∧
    (j ∈ pos → ¬(i ∈ w.high ↔ j ∈ w.high) →
      w.score ρ j (z i) + ρ*g/2 ≤ w.score ρ i (z i)) := by
  obtain ⟨lo,hi⟩ := ratio_bounds w hp
  let r := (w.high.card:ℝ)/pos.card
  change 0 ≤ r at lo; change r ≤ 1 at hi
  have Hr := mul_nonneg hρ lo
  have Hc := mul_nonneg hρ (sub_nonneg.mpr hi)
  by_cases H : i ∈ w.high
  · have sep := high i H
    have z0 : 0 ≤ z i-w.mid := by linarith
    by_cases J : j ∈ w.high
    · simp [score,slope,H,J,pi,w.positiveHigh J]
    · by_cases pj : j ∈ pos
      · have d := mul_le_mul_of_nonneg_left (show g/2 ≤ z i-w.mid by linarith) hρ
        simp only [score,slope,H,J,pi,pj,if_false,if_true]
        change ρ*(0-r)*(z i-w.mid) ≤ ρ*(1-r)*(z i-w.mid) ∧ _
        constructor <;> first | nlinarith [mul_nonneg hρ z0] | intro _ _; dsimp [r] at *; nlinarith
      · simp only [score,slope,H,J,pi,pj,if_true,if_false,sub_self,mul_zero,zero_mul,
          false_implies,and_true]
        exact mul_nonneg Hc z0
  · have sep := low i pi H
    have z0 : z i-w.mid ≤ 0 := by linarith
    by_cases J : j ∈ w.high
    · have d := mul_le_mul_of_nonneg_left (show g/2 ≤ -(z i-w.mid) by linarith) hρ
      simp only [score,slope,H,J,pi,w.positiveHigh J,if_false,if_true]
      constructor <;> first | nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ z0] | intro _ _; nlinarith
    · by_cases pj : j ∈ pos
      · simp [score,slope,H,J,pi,pj]
      · simp only [score,slope,H,J,pi,pj,if_true,if_false,sub_self,mul_zero,zero_mul,
          false_implies,and_true]
        change 0 ≤ ρ*(0-r)*(z i-w.mid)
        nlinarith [mul_nonpos_of_nonneg_of_nonpos Hr z0]

/-- Two positive holders are proposed for the same frozen class just when their
original groups agree and all previous tests give them the same bits. -/
def sameClass {pos : Finset I} (group : I → B) (tests : A → Test I C pos) (i j : I) : Prop :=
  j ∈ pos ∧ group i = group j ∧ ∀ a, i ∈ (tests a).high ↔ j ∈ (tests a).high

def testAward {pos : Finset I} (tests : A → Test I C pos) (ρ : ℝ) (z : A → I → ℝ) (i j : I) : ℝ :=
  ∑ a, (tests a).score ρ j (z a i)

/-- In a positive row all tests weakly favor its owner. Failure of one class bit
pays the full new cross margin in addition to the other weak advantages. -/
theorem class_margins {pos : Finset I} (tests : A → Test I C pos) (group : I → B)
    (z : A → I → ℝ) (base : I → I → ℝ) (G : I → I → Prop)
    {ρ g M : ℝ} (hp : 0 < pos.card) (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (gap : M ≤ ρ*g/2)
    (high : ∀ a i, i ∈ (tests a).high → (tests a).mid+g/2 ≤ z a i)
    (low : ∀ a i, i ∈ pos → i ∉ (tests a).high → z a i ≤ (tests a).mid-g/2)
    (inside : ∀ i ∈ pos, ∀ j ∈ pos, G i j → group i = group j → base i j ≤ base i i)
    (outside : ∀ i ∈ pos, ∀ j, G i j → j ∉ pos ∨ group i ≠ group j → base i j+M ≤ base i i)
    (i : I) (pi : i ∈ pos) (j : I) (edge : G i j) :
    let score := fun j' => base i j' + testAward tests ρ z i j'
    (sameClass group tests i j → score j ≤ score i) ∧
    (¬sameClass group tests i j → score j + M ≤ score i) := by
  dsimp only
  have each a := (tests a).preference hp hρ hg (z a) (high a) (low a) i pi j
  have weak := Finset.sum_le_sum (s := univ) (fun a _ => (each a).1)
  change testAward tests ρ z i j ≤ testAward tests ρ z i i at weak
  constructor
  · intro h; exact add_le_add (inside i pi j h.1 edge h.2.1) weak
  · intro h
    by_cases good : j ∈ pos ∧ group i = group j
    · have different : ∃ a, ¬(i ∈ (tests a).high ↔ j ∈ (tests a).high) := by
        by_contra! agree; exact h ⟨good.1,good.2,agree⟩
      obtain ⟨a,bit⟩ := different
      have selected := (each a).2 good.1 bit
      have diffs := Finset.single_le_sum (s := univ)
        (f := fun b => (tests b).score ρ i (z b i)-(tests b).score ρ j (z b i))
        (fun b _ => sub_nonneg.mpr (each b).1) (mem_univ a)
      simp only [Finset.sum_sub_distrib] at diffs
      change _ ≤ testAward tests ρ z i i - testAward tests ρ z i j at diffs
      linarith [inside i pi j good.1 edge good.2]
    · push Not at good
      have d : j ∉ pos ∨ group i ≠ group j := by by_cases pj : j ∈ pos; exact Or.inr (good pj); exact Or.inl pj
      linarith [outside i pi j edge d]

end
end Cake.NearCubic.GroupPlan
