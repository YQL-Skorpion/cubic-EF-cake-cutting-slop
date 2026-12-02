import Cake.NearCubic.Matching
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Preparing a division into groups (Appendix A of the near-cubic protocol)

Labels are initially named after their current matched owners. Restrict the open
graph to same-group positive pairs and singleton null pairs. One optimum on the
restricted graph therefore simultaneously rematches every positive group. -/
namespace Cake.NearCubic.GroupPlan
noncomputable section
open Finset Matching Classical
open scoped BigOperators

variable {I B : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Positive labels receive the extra discretionary grant; null labels are frozen. -/
def added (pos : Finset I) (p : I → ℝ) (α : ℝ) (j : I) : ℝ :=
  if j ∈ pos then p j + α else 0

structure Prepared (pos : Finset I) (group : I → B) (G : I → I → Prop) (a : I → I → ℝ)
    (E β α : ℝ) where
  matching : Equiv.Perm I
  price : I → ℝ
  openMatch : Feasible G matching
  groupMatch : ∀ i, group (matching i) = group i
  posMatch : ∀ i, matching i ∈ pos ↔ i ∈ pos
  frozen : ∀ i, i ∉ pos → matching i = i
  price0 : ∀ j, 0 ≤ price j
  bill : ∑ j, added pos price α j ≤ β/4
  internal : ∀ i ∈ pos, ∀ j ∈ pos, G i j → group i = group j →
    a i j + added pos price α j ≤ a i (matching i) + added pos price α (matching i)
  frozenGap : ∀ i ∈ pos, ∀ j ∉ pos, G i j → group i = group j →
    a i j + added pos price α j + α/2 ≤ a i (matching i) + added pos price α (matching i)
  cross : ∀ i ∈ pos, ∀ j, G i j → group i ≠ group j →
    a i j + added pos price α j + β ≤ a i (matching i) + added pos price α (matching i)

/-- Exact inequalities on the error budget suffice; the following lemma supplies
them for the manuscript's choice of τ. -/
theorem prepare (pos : Finset I) (group : I → B) (G : I → I → Prop) (a : I → I → ℝ)
    (openId : ∀ i, G i i) {E β α : ℝ} (he : 0 ≤ E) (hα : 0 ≤ α)
    (near : ∀ i ∈ pos, ∀ j, G i j → group i = group j → a i j ≤ a i i + E)
    (apart : ∀ i ∈ pos, ∀ j, G i j → group i ≠ group j → a i j + 4*β ≤ a i i)
    (budget : (Fintype.card I : ℝ)*((Fintype.card I : ℝ)^2*E+α) ≤ β/4)
    (nullMargin : ((Fintype.card I : ℝ)+1)*E ≤ α/2)
    (crossMargin : ((Fintype.card I : ℝ)+(Fintype.card I : ℝ)^2)*E + α ≤ 3*β) :
    Nonempty (Prepared pos group G a E β α) := by
  let k : ℝ := Fintype.card I
  let H := fun i j => G i j ∧ group i = group j ∧ (i ∈ pos ↔ j ∈ pos) ∧ (i ∉ pos → j = i)
  have base : Feasible H (Equiv.refl I) := fun i => ⟨openId i,rfl,Iff.rfl,fun _ => rfl⟩
  have tight : NearFavorite H a (Equiv.refl I) E := by
    intro i j h
    by_cases p : i ∈ pos
    · exact near i p j h.1 h.2.1
    · rw [h.2.2.2 p]; simpa using he
  obtain ⟨M,opt⟩ := optimal_exists H a base
  obtain ⟨p,p0,supp,cap,_⟩ := supporting_matching H a M (Equiv.refl I) opt base he tight
  have posM (i) : M i ∈ pos ↔ i ∈ pos := (opt.1 i).2.2.1.symm
  let loss (i : I) := a i i + E - a i (M i)
  have loss0 (i) : 0 ≤ loss i := sub_nonneg.mpr (tight i (M i) (opt.1 i))
  have all : ∑ i, loss i ≤ k*E := by
    have win := opt.2 _ base
    simp [welfare,Equiv.refl_apply] at win
    simp only [loss,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [k]; linarith
  have loses (i : I) : a i i - k*E ≤ a i (M i) := by
    have h := (Finset.single_le_sum (f := loss) (fun j _ => loss0 j) (Finset.mem_univ i)).trans all
    dsimp [loss] at h; linarith
  have addCap (j : I) : added pos p α j ≤ k^2*E+α := by
    by_cases h : j ∈ pos
    · simpa [added,h,k] using add_le_add_right (cap j) α
    · simp [added,h]; positivity
  refine ⟨⟨M,p,fun i => (opt.1 i).1,fun i => (opt.1 i).2.1.symm,posM,
    fun i hi => (opt.1 i).2.2.2 hi,p0,?_,?_,?_,?_⟩⟩
  · have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => addCap j)
    exact sum.trans (by simpa [k] using budget)
  · intro i hi j hj hij same
    have support := supp i j ⟨hij,same,⟨fun _ => hj,fun _ => hi⟩,fun h => (h hi).elim⟩
    simp only [added,if_pos hj,if_pos ((posM i).2 hi)]
    linarith
  · intro i hi j hj hij same
    have old := near i hi j hij same
    have cap' := loses i; change (k + 1)*E ≤ α/2 at nullMargin
    simp only [added,if_neg hj,if_pos ((posM i).2 hi)]; nlinarith [p0 (M i)]
  · intro i hi j hij diff
    have old := apart i hi j hij diff
    have cap' := loses i; change (k+k^2)*E+α ≤ 3*β at crossMargin
    simp only [added,if_pos ((posM i).2 hi)]
    have capped := addCap j
    change (if j ∈ pos then p j+α else 0) ≤ k^2*E+α at capped
    linarith [p0 (M i)]

/-- Numerical room for the preparation. This weaker hypothesis on the stage tolerance
already suffices for all class sizes. -/
theorem preparation_constants {k τ β : ℝ} (hk : 1 ≤ k) (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    (small : 128*k^3*τ ≤ 1) :
    let E := τ*β
    let α := β/(8*k)
    k*(k^2*E+α) ≤ β/4 ∧ (k+1)*E ≤ α/2 ∧ (k+k^2)*E+α ≤ 3*β := by
  dsimp only
  have kp : 0 < k := by linarith
  have A := mul_le_mul_of_nonneg_right small hβ
  have f1 : k ≤ k^2 := by nlinarith [mul_nonneg kp.le (sub_nonneg.mpr hk)]
  have f2 : k^2 ≤ k^3 := by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk)]
  have m1 := mul_le_mul_of_nonneg_right (f1.trans f2) (mul_nonneg hτ hβ)
  have m2 := mul_le_mul_of_nonneg_right f2 (mul_nonneg hτ hβ)
  have a : k*(β/(8*k)) = β/8 := by field_simp <;> ring
  have b : β/(8*k) ≤ β/8 := by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; nlinarith [mul_nonneg hβ (sub_nonneg.mpr hk)]
  constructor
  · rw [mul_add,a]; nlinarith
  constructor
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (by positivity : 0<8*k)).mpr
    nlinarith
  · nlinarith

theorem manuscript_tolerance {k : ℝ} (hk : 1 ≤ k) :
    128*k^3*(1/(1000*k)^12) ≤ 1 := by
  have p : 0 < k := by linarith
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have f : k^3 ≤ k^12 := pow_le_pow_right₀ hk (by decide)
  rw [mul_pow]; norm_num; nlinarith [pow_nonneg p.le 12]

end
end Cake.NearCubic.GroupPlan
