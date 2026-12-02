import Cake.SingleLog.PhysicalInstruction
import Cake.SingleLog.BalancedProposalGroups

/-! The next prescribed division's actual group identifiers and incumbent
labels may have been renumbered. Its own decrease still pays exactly the
debt stored for those buyers' Boolean sides. -/
namespace Cake.SingleLog
open NearCubic NearCubic.Rounding NearCubic.Stage Preparation Markets Finset Classical
noncomputable section

/-- A division whose fibers agree with the two sides up to a permutation
of the labels has precisely the prescribed sum of two cubes. -/
theorem binary_group_cubes {k t : ℕ} (side : Fin k → Bool) (code : Fin k → Fin t)
    (M : Equiv.Perm (Fin k)) (used : Function.Surjective code)
    (split : ∃ i j, side i ≠ side j)
    (same : ∀ i j, code (M i)=code (M j) ↔ side i=side j) :
    (∑ b, (univ.filter (fun j => code j=b)).card^3) =
      (univ.filter (fun i => side i=true)).card^3 +
      (univ.filter (fun i => side i=false)).card^3 := by
  obtain ⟨i,j,apart⟩ := split
  have both : Function.Surjective side := by
    intro b
    cases b <;> cases hi : side i <;> cases hj : side j <;>
      first | exact ⟨i,hi⟩ | exact ⟨j,hj⟩ | exact False.elim (apart (hi.trans hj.symm))
  let rep (b : Bool) := Classical.choose (both b)
  have picked (b) : side (rep b)=b := Classical.choose_spec (both b)
  let key (b : Bool) := code (M (rep b))
  have names : Function.Bijective key := by
    constructor
    · intro b c eq
      simpa only [picked] using (same (rep b) (rep c)).mp eq
    · intro g
      obtain ⟨x,rfl⟩ := used g
      refine ⟨side (M.symm x),?_⟩
      change code (M (rep (side (M.symm x)))) = code x
      conv_rhs => rw [←M.apply_symm_apply x]
      exact (same ..).mpr (picked _)
  let e := Equiv.ofBijective key names
  have fiber (b) : (univ.filter (fun j => code j=e b)).card =
      (univ.filter (fun i => side i=b)).card := by
    let F := univ.filter (fun i => side i=b)
    have eq : F.image M = univ.filter (fun j => code j=e b) := by
      ext x
      simp only [F,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (same y (rep b)).mpr (hy.trans (picked b).symm)
      · intro h
        refine ⟨M.symm x,?_,M.apply_symm_apply x⟩
        change code x = code (M (rep b)) at h
        have eq := (same (M.symm x) (rep b)).mp (by simpa only [Equiv.apply_symm_apply] using h)
        exact eq.trans (picked b)
    rw [←eq,card_image_of_injective _ M.injective]
  rw [←e.sum_comp (fun b => (univ.filter (fun j => code j=b)).card^3)]
  simp only [fiber,Fintype.sum_bool]

/-- All buyers are positive in a prescribed child. Pooling and arbitrary
finite numbering can only rename its two groups, including interchanging
the two names. The incumbent can independently permute physical labels. -/
theorem prepared_decrease_eq_debt {n k : ℕ} {B : Type*} [DecidableEq B]
    (name : Fin n ↪ Fin k) (old : Fin k → B) (M : Equiv.Perm (Fin k))
    (all : positives name = univ) (p : Instruction k) (split : ∃ i j, p.side i ≠ p.side j)
    (same : ∀ i j, old (M i)=old (M j) ↔ p.side i=p.side j) :
    decrease k (groupSizes name old) = p.charge := by
  unfold decrease Instruction.charge
  congr 1
  apply binary_group_cubes p.side (groupCode name old) M (every_group_used name old) split
  intro i j
  have ip : M i ∈ positives name := by rw [all]; exact mem_univ _
  have jp : M j ∈ positives name := by rw [all]; exact mem_univ _
  rw [pos_code name old ip]
  exact (and_iff_right jp).trans (same i j)

/-- Direct specialization when the allocation routine initially names labels
after their current holders. -/
theorem instructed_decrease {k : ℕ} (p : Instruction k) (M : Equiv.Perm (Fin k))
    (split : ∃ i j, p.side i ≠ p.side j) :
    decrease k (groupSizes (positiveNames k) (fun j => p.side (M.symm j))) = p.charge :=
  prepared_decrease_eq_debt (positiveNames k) _ M (positives_all k) p split
    (fun i j => by simp only [Equiv.symm_apply_apply])

end
end Cake.SingleLog
