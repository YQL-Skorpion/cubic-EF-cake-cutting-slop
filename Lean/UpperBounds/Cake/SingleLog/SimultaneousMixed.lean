import Cake.SingleLog.SimultaneousDispatch
import Cake.NearCubic.ComparableStock

/-! A zero row of a quiet comparable reserve already has an exact favorite in
the paid matching. Dividing that actual market freezes all its zero rows. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Matching NearCubic.Certificates
open NearCubic.Exchange NearCubic.Dialogue NearCubic.Slots Preparation Finset Classical
noncomputable section
variable {n b : ℕ}

def reassign (s : Market n) (M : Equiv.Perm (Fin s.k)) := {s with incumbent := M}

theorem quiet_tolerance {k : ℕ} (positive : 0<k) :
    let N := 1000*(k:ℝ)
    8*N*(N^25*coarseRate N) ≤ Stage.tolerance k := by
  intro N
  have k1 : 1≤(k:ℝ) := by exact_mod_cast positive
  have N0 : 0<N := by dsimp [N]; linarith
  have N1 : 1≤N := by dsimp [N]; linarith
  have N8 : 8≤N := by dsimp [N]; linarith
  change 8*N*(N^25*(1/N^3000)) ≤ 1/N^12
  rw [←div_eq_mul_one_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc (8*N*N^25)*N^12 = 8*N^38 := by ring
    _ ≤ N*N^38 := mul_le_mul_of_nonneg_right N8 (by positivity)
    _ = N^39 := by ring
    _ ≤ N^3000 := pow_le_pow_right₀ N1 (by decide)

/-- This public branch uses just the recorded reserve and the paid matching.
If all rows vanish there, the remaining geometry can be given to one label. -/
def quietNonpositive (s : Market n) (M : Equiv.Perm (Fin s.k)) (b : ℕ) : StageProgram s :=
  let t := reassign s M
  if ∀ i,total i t.bank=0 then .ret (.done (t.exactAllocation M (nullGrant t)))
  else useWhole t none b Unit

theorem quietNonpositive_checked (s : Market n) (M : Equiv.Perm (Fin s.k)) (f : Program n)
    (v : Fin n → Valuation) (records : Recorded v s) (feasible : Feasible s.graph M)
    (null : ∃ i,total i s.bank=0) (eps : ℝ) (small : eps≤Stage.tolerance s.k)
    (raw : ∀ i j,s.graph i j → total i (s.fixed j) ≤ total i (s.fixed (M i)) + eps*total i s.bank)
    {ρ : ℝ} (rho : 0≤ρ) {base fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee)
    {out q} (path : Completes v (quietNonpositive s M b) out q) :
    Checks b f v ρ base fee (ordinary s) out q := by
  let t := reassign s M
  have eligible : Eligible v t := by
    refine ⟨records.fixedSound,records.bankSound,feasible,?_,?_,records.disjoint⟩
    · change ∀ i j : Fin s.k, s.graph i j → s.fixedAmount i j ≤ s.fixedAmount i (M i)+Stage.tolerance s.k
      intro i j edge
      change total i (s.fixed j)/total i s.bank ≤ total i (s.fixed (M i))/total i s.bank+Stage.tolerance s.k
      rcases (total_nonneg _ _ records.bankSound i).eq_or_lt with zero|pos
      · rw [←zero]; simp [Stage.tolerance]
      · apply (div_le_iff₀ pos).mpr
        rw [add_mul,div_mul_cancel₀ _ pos.ne']
        exact (raw i j edge).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right small pos.le))
    · change ∀ i : Fin s.k, total i s.bank=0 → ∀ j, s.graph i j → total i (s.fixed j) ≤ total i (s.fixed (M i))
      intro i hi j edge
      simpa only [show total i s.bank=0 from hi,mul_zero,add_zero] using raw i j edge
  have count : GraphPotential.potential t ≤ GraphPotential.potential s :=
    GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ e => e)
  have lift (X) (cert : Market.Correct v t X) : Market.Correct v s X := by
    obtain ⟨g,O,feas,env,fav⟩ := cert
    exact ⟨⟨g.bounded,g.merged,g.separate,g.conserves⟩,O,feas,env,fav⟩
  apply lift_market_step s t f v rfl count lift rho
  change Completes v (if ∀ i,total i t.bank=0 then .ret (.done (t.exactAllocation M (nullGrant t))) else useWhole t none b Unit) out q at path
  split at path
  · rename_i zero
    cases path
    exact null_terminal b f v t eligible zero ρ base fee
  · rename_i notZero
    push Not at notZero
    obtain ⟨i,wherePos⟩ := notZero
    have pos := lt_of_le_of_ne (total_nonneg _ _ records.bankSound i) wherePos.symm
    obtain ⟨j,zero⟩ := null
    exact useWhole_checked t none (mixed_ticket eligible ⟨i,pos⟩ ⟨j,zero.le.not_gt⟩) f v eligible large path

end
end Cake.SingleLog.Markets
