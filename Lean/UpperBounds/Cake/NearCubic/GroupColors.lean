import Cake.NearCubic.GroupTests

/-! # The frozen phase's actual color rates and values

Each label gets its previous rate, a common nonnegative grant from the unspent
portion, and one balanced test term per recorded set. One additional color per
class gets a constant rate γ. The unspent portion may vary from cell to cell. -/
namespace Cake.NearCubic.GroupPlan
noncomputable section
open Finset Classical
open scoped BigOperators

variable {I C A B : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def Test.bit {pos : Finset I} (w : Test I C pos) (c : C) : ℝ := if w.part c then 1 else 0

def cellAward {pos : Finset I} (tests : A → Test I C pos) (ρ : ℝ) (j : I) (c : C) : ℝ :=
  ∑ a, (tests a).score ρ j ((tests a).bit c)

def labelRate {pos : Finset I} (tests : A → Test I C pos) (ρ γ : ℝ) (t : ℕ)
    (prior : I → C → ℝ) (remainder : C → ℝ) (j : I) (c : C) : ℝ :=
  prior j c + (remainder c - (t:ℝ)*γ)/(Fintype.card I:ℝ) + cellAward tests ρ j c

theorem label_partition {pos : Finset I} (tests : A → Test I C pos) (hp : 0 < pos.card)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (t : ℕ) (prior : I → C → ℝ) (remainder : C → ℝ)
    (prior0 : ∀ j c, 0 ≤ prior j c) (balanced : ∀ c, (∑ j, prior j c)+remainder c = 1)
    (room : ∀ c, (Fintype.card A:ℝ)*ρ ≤ (remainder c-t*γ)/(Fintype.card I:ℝ)) (c : C) :
    (∀ j, 0 ≤ labelRate tests ρ γ t prior remainder j c) ∧
    (∑ j, labelRate tests ρ γ t prior remainder j c) + (t:ℝ)*γ = 1 := by
  have hk : 0 < (Fintype.card I:ℝ) := by
    exact_mod_cast hp.trans_le (Finset.card_le_univ pos)
  have total : ∑ j, cellAward tests ρ j c = 0 := by
    unfold cellAward; rw [Finset.sum_comm]; simp only [Test.score_cancels _ hp,Finset.sum_const_zero]
  constructor
  · intro j
    have each (a : A) : -ρ ≤ (tests a).score ρ j ((tests a).bit c) := by
      apply (abs_le.mp ((tests a).score_bound hp hρ (j := j) ?_ ?_)).1
      · unfold Test.bit; split <;> norm_num
      · unfold Test.bit; split <;> norm_num
    have lo := Finset.sum_le_sum (s := univ) (fun a _ => each a)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
    change (Fintype.card A:ℝ)*(-ρ) ≤ cellAward tests ρ j c at lo
    unfold labelRate; linarith [room c,prior0 j c]
  · simp only [labelRate,Finset.sum_add_distrib,total,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have h : (Fintype.card I:ℝ)*((remainder c-t*γ)/(Fintype.card I:ℝ)) = remainder c-t*γ := by field_simp
    rw [h]; linarith [balanced c]

/-- An integral over the physical cell partition transforms this pointwise
rate into precisely the centered test of that buyer's own measured set value. -/
theorem Test.mean_score [Fintype C] {pos : Finset I} (w : Test I C pos) (ρ : ℝ)
    (mass : C → ℝ) (normalized : ∑ c, mass c = 1) (j : I) :
    ∑ c, mass c*w.score ρ j (w.bit c) = w.score ρ j (∑ c, mass c*w.bit c) := by
  have factor (c : C) : mass c*w.score ρ j (w.bit c) =
      w.slope ρ j * (mass c*w.bit c) - (w.slope ρ j*w.mid)*mass c := by unfold score; ring
  simp_rw [factor]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,normalized,mul_one]
  unfold score; ring

theorem label_value [Fintype C] {pos : Finset I} (tests : A → Test I C pos) (ρ γ : ℝ)
    (t : ℕ) (prior : I → C → ℝ) (remainder : C → ℝ) (mass : I → C → ℝ)
    (normalized : ∀ i, ∑ c, mass i c = 1) (i j : I) :
    ∑ c, mass i c * labelRate tests ρ γ t prior remainder j c =
    (∑ c, mass i c * prior j c) + (∑ c, mass i c * ((remainder c-t*γ)/(Fintype.card I:ℝ))) +
      testAward tests ρ (fun a u => ∑ c, mass u c * (tests a).bit c) i j := by
  have cross : ∑ c, mass i c * cellAward tests ρ j c =
      testAward tests ρ (fun a u => ∑ c, mass u c * (tests a).bit c) i j := by
    simp only [cellAward,Finset.mul_sum]; rw [Finset.sum_comm]; unfold testAward
    exact Finset.sum_congr rfl (fun a _ => (tests a).mean_score ρ (mass i) (normalized i) j)
  simp only [labelRate,mul_add,Finset.sum_add_distrib,cross]

/-- Constants for spacing t banks and paying all potentially negative test terms. -/
theorem freeze_constants {k t tests β g S : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) (tk : t ≤ k)
    (testsK : tests ≤ k) (hb : 0 < β) (hg : 0 < g) (g1 : g ≤ 1) (reserve : 3*β/4 ≤ S) :
    let ρ := β/(16*k*(k+1))
    let γ := ρ*g/64
    let α := β/(8*k)
    0 < γ ∧ tests*ρ ≤ (S-t*γ)/k ∧ 8*γ ≤ β ∧ 8*γ ≤ α/2 ∧ 8*γ ≤ ρ*g/2 := by
  dsimp only
  let ρ := β/(16*k*(k+1))
  have kp : 0 < k := by linarith
  have p : 0 < ρ := by dsimp [ρ]; positivity
  have eq : ρ*(16*k*(k+1)) = β := by dsimp [ρ]; field_simp
  have small := mul_le_mul_of_nonneg_left g1 p.le
  have tests' := mul_le_mul_of_nonneg_right testsK p.le
  have tk' := mul_le_mul_of_nonneg_right tk (show 0 ≤ ρ*g/64 by positivity)
  have single := mul_le_mul_of_nonneg_left small kp.le
  have low := mul_nonneg p.le (sub_nonneg.mpr hk)
  have sq := mul_nonneg p.le (mul_nonneg kp.le (sub_nonneg.mpr hk))
  change 0 < ρ*g/64 ∧ tests*ρ ≤ (S-t*(ρ*g/64))/k ∧ 8*(ρ*g/64) ≤ β ∧
    8*(ρ*g/64) ≤ β/(8*k)/2 ∧ 8*(ρ*g/64) ≤ ρ*g/2
  refine ⟨by positivity,(le_div_iff₀ kp).mpr ?_,?_,?_,?_⟩
  · have testBill := mul_le_mul_of_nonneg_right tests' kp.le
    nlinarith
  · nlinarith
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (by positivity : 0 < 8*k)).mpr
    nlinarith
  · nlinarith [mul_nonneg p.le hg.le]

/-- Prepared matching margins in holder coordinates, exactly the base hypotheses of
the frozen test lemma. -/
theorem Prepared.base_margins [Nonempty I] {pos : Finset I} {group : I → B}
    {G : I → I → Prop} {a : I → I → ℝ} {E β α H : ℝ}
    (p : Prepared pos group G a E β α) (hβ : H ≤ β) (hα : H ≤ α/2) :
    let V := fun i j => a i (p.matching j) + added pos p.price α (p.matching j)
    let open' := fun i j => G i (p.matching j)
    (∀ i ∈ pos, ∀ j ∈ pos, open' i j → group i = group j → V i j ≤ V i i) ∧
    (∀ i ∈ pos, ∀ j, open' i j → j ∉ pos ∨ group i ≠ group j → V i j+H ≤ V i i) := by
  dsimp only
  constructor
  · intro i hi j hj o eq
    exact p.internal i hi _ ((p.posMatch j).2 hj) o (eq.trans (p.groupMatch j).symm)
  · intro i hi j o outside
    by_cases eq : group i = group j
    · have null := outside.resolve_right (not_not.mpr eq)
      have margin := p.frozenGap i hi _ (fun h => null ((p.posMatch j).1 h)) o (eq.trans (p.groupMatch j).symm)
      linarith
    · have margin := p.cross i hi _ o (fun h => eq (h.trans (p.groupMatch j)))
      linarith

end
end Cake.NearCubic.GroupPlan
