import Cake.NearCubic.StageDiscrepancy
import Cake.NearCubic.Certificates

/-! The component split before an exchange stage. Rank a contracted vertex by
the number of vertices reachable from it. A cross-component arc strictly
decreases this rank. All arcs in any feasible perfect matching preserve it. -/
namespace Cake.NearCubic.Stage
open Finset Relation Matching Certificates
open scoped BigOperators
open Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def reachableSet (R : I → I → Prop) (x : I) := univ.filter fun y => ReflTransGen R x y

theorem reach_subset {R : I → I → Prop} {x y : I} (arc : R x y) :
    reachableSet R y ⊆ reachableSet R x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.head arc⟩

theorem matching_stays (R : I → I → Prop) (π : Equiv.Perm I) (openMatch : ∀ i, R i (π i)) :
    ∀ i, reachableSet R (π i) = reachableSet R i := by
  let rank := fun i => (reachableSet R i).card
  have le (i) : rank (π i) ≤ rank i := card_le_card (reach_subset (openMatch i))
  have eq (i) : rank (π i) = rank i := by
    by_contra! ne
    have totals := sum_lt_sum (s := (univ : Finset I)) (fun i _ => le i)
      ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
    rw [Equiv.sum_comp π rank] at totals
    exact lt_irrefl _ totals
  exact fun i => eq_of_subset_of_card_le (reach_subset (openMatch i)) (eq i).ge

theorem scc_separates (R : I → I → Prop) (multi : ¬Strong R) :
    ∃ i j, reachableSet R i ≠ reachableSet R j := by
  by_contra! all
  apply multi; intro i j
  have self : j ∈ reachableSet R j := mem_filter.mpr ⟨mem_univ _,ReflTransGen.refl⟩
  rw [← all i j] at self
  exact (mem_filter.mp self).2

/-- Strong connectivity of any one feasible contraction implies the paper's
matching-independent elementary condition. Every original comparison can be
simulated after contracting a different matching. -/
theorem elementary_of_contracted (G : I → I → Prop) (M : Equiv.Perm I)
    (feas : Feasible G M) (strong : Strong (Contracted G M)) : Elementary G := by
  intro O ho x y
  let R := Contracted G O
  let P := M.trans O.symm
  have hp (i) : R i (P i) := by simpa [P,R,Contracted] using feas i
  have stay := matching_stays R P hp
  have back (i) : ReflTransGen R (P i) i := by
    have self : i ∈ reachableSet R i := mem_filter.mpr ⟨mem_univ _,ReflTransGen.refl⟩
    rw [←stay i] at self; exact (mem_filter.mp self).2
  induction strong x y with
  | refl => exact ReflTransGen.refl
  | @tail a b _ edge ih =>
    have e : R a (P b) := by simpa [R,P,Contracted] using edge
    exact (ih.tail e).trans (back b)

/-- Components are computed after contracting the input matching (identity
in these coordinates). The output is indexed by the recipients at the
supported optimum `O`, which can be a different matching. -/
theorem component_split (G : I → I → Prop) (fixed : I → I → ℝ) (O : Equiv.Perm I) (p : I → ℝ)
    (multi : ¬Strong G) (feas : Feasible G O) (p0 : ∀ j, 0 ≤ p j)
    (bill : ∑ j, p j ≤ 1/4) (sup : Supports G fixed O p) {tau β δ : ℝ}
    (tn : 0 ≤ tau) (bn : 0 ≤ β) (fee : 0 ≤ δ) (gap : 4*β ≤ δ)
    (room : (Fintype.card I : ℝ)^2*δ + β ≤ 3/4) :
    Nonempty (Seed (Finset I) (fun i j => G i (O j)) (fun i j => fixed i (O j))
      (fun _ (_ : Unit) => (1:ℝ)) tau β) := by
  let cls := reachableSet G
  let k : ℝ := Fintype.card I
  have kp : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := I)
  let rank := fun i => ((cls i).card : ℝ)
  let base := fun i => p (O i) + rank i * δ
  let common := (1-β-∑ i, base i)/k
  have rank0 (i) : 0 ≤ rank i := Nat.cast_nonneg _
  have cap (i) : rank i ≤ k := by dsimp [rank,k]; exact_mod_cast (cls i).card_le_univ
  have budget : ∑ i, base i ≤ 1-β := by
    have every := sum_le_sum (s := (univ : Finset I)) (fun i _ => mul_le_mul_of_nonneg_right (cap i) fee)
    rw [sum_const,card_univ,nsmul_eq_mul] at every
    simp only [base,sum_add_distrib,Equiv.sum_comp]
    change k^2*δ+β ≤ 3/4 at room; change _ ≤ k*(k*δ) at every
    nlinarith
  have common0 : 0 ≤ common := div_nonneg (by linarith) kp.le
  have sumEq : (∑ i, (base i+common))+β = 1 := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change (∑ i, base i)+k*common+β=1
    dsimp [common]; field_simp; ring
  have stay := matching_stays G O feas
  refine ⟨⟨cls,scc_separates G multi,fun j _ => base j+common,?_,fun _ => sumEq,?_,?_⟩⟩
  · intro j _; exact add_nonneg (add_nonneg (p0 _) (mul_nonneg (rank0 _) fee)) common0
  · intro i j edge same
    have pr := sup i _ edge
    have eq : rank i = rank j := congrArg (fun s : Finset I => (s.card : ℝ)) same
    simp only [GroupPlan.expected,Fintype.sum_unique,one_mul,base]
    rw [eq]
    linarith [mul_nonneg tn bn]
  · intro i j edge diff
    have sub : cls j ⊆ cls i := by
      have h := reach_subset edge
      rw [stay j] at h; exact h
    have gt : (cls j).card < (cls i).card := card_lt_card (ssubset_of_subset_of_ne sub (Ne.symm diff))
    have step : rank j+1 ≤ rank i := by dsimp [rank]; exact_mod_cast gt
    have pr := sup i _ edge
    have allowed := mul_le_mul_of_nonneg_right step fee
    simp only [GroupPlan.expected,Fintype.sum_unique,one_mul,base]
    linarith

/-- The published `N⁻⁴` rank increment and `N⁻⁵` spare fit the bank. -/
theorem scc_scales {k N : ℝ} (hk : 1 ≤ k) (hn : N=1000*k) :
    0 ≤ 1/N^5 ∧ 0 ≤ 1/N^4 ∧ 4*(1/N^5) ≤ 1/N^4 ∧
    k^2*(1/N^4)+1/N^5 ≤ 3/4 := by
  have hp : 0 < N := by linarith
  have n4 : 4 ≤ N := by linarith
  have nk : k ≤ N := by linarith
  have n2 := pow_le_pow_left₀ (by linarith : 0 ≤ k) nk 2
  have big : 4 ≤ N^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ N-4) (by linarith : 0 ≤ N+4)]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [show N^5=N^4*N by ring]
    field_simp
    linarith
  · have a : k^2*(1/N^4) ≤ 1/N^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right n2 (sq_nonneg N)]
    have b : 1/N^5 ≤ 1/N^2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
    have c : 1/N^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

end
end Cake.NearCubic.Stage
