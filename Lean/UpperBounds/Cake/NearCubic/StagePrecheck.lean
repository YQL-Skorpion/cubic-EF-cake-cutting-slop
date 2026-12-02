import Cake.NearCubic.StageSCC

/-! The graph-and-pricing precheck, in the original names of the labels.
All data supplied to the precheck consist of the recorded fixed table and
the feasible approximately favorite matching of the current population. -/
namespace Cake.NearCubic.Stage
open Finset GroupPlan Matching Certificates
open scoped BigOperators
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def tolerance (n : ℕ) : ℝ := 1/(1000*(n:ℝ))^12

theorem start_prices (G : I → I → Prop) (a : I → I → ℝ) (M : Equiv.Perm I)
    (feasible : Feasible G M) (near : NearFavorite G a M (tolerance (Fintype.card I))) :
    ∃ O : Equiv.Perm I, Optimal G a O ∧ ∃ p : I → ℝ, (∀ j, 0 ≤ p j) ∧
      Supports G a O p ∧ (∑ j,p j) ≤ 1/4 := by
  obtain ⟨O,opt⟩ := optimal_exists G a feasible
  have t0 : 0 ≤ tolerance (Fintype.card I) := by unfold tolerance; positivity
  obtain ⟨p,p0,hp,maxp,_⟩ := supporting_matching G a O M opt feasible t0 near
  have total := sum_le_sum (s := (univ : Finset I)) (fun j _ => maxp j)
  rw [sum_const,card_univ,nsmul_eq_mul] at total
  have bound := manuscript_tolerance (k := (Fintype.card I:ℝ)) (by exact_mod_cast Fintype.card_pos (α := I))
  refine ⟨O,opt,p,p0,hp,?_⟩
  unfold tolerance at total
  nlinarith only [total,bound]

/-- Either all feasible contractions are strongly connected, or an actual
component split plan is available. The latter's label `j` is the original
physical label `O j`, where `O` is a feasible matching returned here. -/
theorem precheck (G : I → I → Prop) (a : I → I → ℝ) (M : Equiv.Perm I)
    (feasible : Feasible G M) (near : NearFavorite G a M (tolerance (Fintype.card I))) :
    Elementary G ∨ ∃ O : Equiv.Perm I, Feasible G O ∧
      Nonempty (Seed (Finset I) (fun i j => G i (O j)) (fun i j => a i (O j))
        (fun _ (_ : Unit) => (1:ℝ)) (tolerance (Fintype.card I))
        (1/(1000*(Fintype.card I:ℝ))^5)) := by
  by_cases strong : Strong (Contracted G M)
  · exact Or.inl (elementary_of_contracted G M feasible strong)
  obtain ⟨O,opt,p,p0,sup,bill⟩ := start_prices G a M feasible near
  let perm := O.trans M.symm
  let G' := Contracted G M
  let a' := fun i j => a i (M j)
  let p' := fun j => p (M j)
  have f : Feasible G' perm := by intro i; simpa [perm,G',Contracted] using opt.1 i
  have prices : Supports G' a' perm p' := by
    intro i j openEdge; simpa [a',perm,p'] using sup i (M j) openEdge
  have b : (∑ j,p' j) ≤ 1/4 := by simpa [p',Equiv.sum_comp] using bill
  have hk : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have sc := scc_scales hk (N := 1000*(Fintype.card I:ℝ)) rfl
  have seed := component_split G' a' perm p' strong f (fun j => p0 (M j)) b prices
    (tau := tolerance (Fintype.card I)) (by unfold tolerance; positivity) sc.1 sc.2.1 sc.2.2.1 sc.2.2.2
  exact Or.inr ⟨O,opt.1,by simpa [G',a',Contracted,perm] using seed⟩

/-- A recorded disagreement in the original bank can also be acted on before
any provisional changes to the allocation. -/
theorem original_discrepancy (G : I → I → Prop) (a : I → I → ℝ) (M : Equiv.Perm I)
    (feasible : Feasible G M) (near : NearFavorite G a M (tolerance (Fintype.card I)))
    (z : I → ℝ) {d : ℝ} (hd : 0 < d) (bounded : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (span : ∃ low high, d ≤ z high-z low) :
    let k : ℝ := Fintype.card I
    ∃ O : Equiv.Perm I, Feasible G O ∧ Nonempty (Seed Bool (fun i j => G i (O j))
      (fun i j => a i (O j)) (bitMass z) (tolerance (Fintype.card I)) (d/(4*(k+1))/(128*k))) := by
  obtain ⟨O,opt,p,pp,sup,bill⟩ := start_prices G a M feasible near
  refine ⟨O,opt.1,measured_split _ _ (fun j => p (O j)) z hd (by unfold tolerance; positivity)
    bounded span (fun j => pp _) ?_ (fun i j h => sup i _ h)⟩
  simpa [Equiv.sum_comp] using bill

end
end Cake.NearCubic.Stage
