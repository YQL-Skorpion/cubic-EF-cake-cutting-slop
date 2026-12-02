import Cake.NearCubic.BranchCost
import Cake.NearCubic.Gather
import Mathlib.Algebra.BigOperators.Fin

namespace Cake.NearCubic.Dialogue
noncomputable section
variable {I X : Type}

theorem Completes.gather (v : I → Valuation) (m : ℕ) (d : Fin m → Dialogue I X)
    {xs q} (done : Completes v (gather m d) xs q) :
    ∃ bills : Fin m → ℕ, (∀ i, Completes v (d i) (xs i) (bills i)) ∧ q=∑ i,bills i := by
  induction m generalizing q with
  | zero =>
    cases done; exact ⟨Fin.elim0,fun i => i.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨head,a,b,left,right,rfl⟩ := (Completes.bind_iff _).mp done
    obtain ⟨tail,rest,rfl⟩ := Completes.map_iff.mp right
    obtain ⟨bills,each,rfl⟩ := ih _ rest
    refine ⟨Fin.cons a bills,Fin.cases left (fun i => each i),?_⟩
    rw [Fin.sum_univ_succ]; rfl

end
end Cake.NearCubic.Dialogue
