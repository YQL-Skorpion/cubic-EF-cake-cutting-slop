import Cake.SingleLog.TrialBackRemainders
import Cake.SingleLog.TrialBackMixed
import Cake.SingleLog.SimultaneousMixed

/-! Complete the two division alternatives from the funded withdrawal.
Choose the remainder permutation from the recorded physical market. A
nonflat fractional payment may copy its pivot into numerical null rows:
the actual division checks those rows on their original frozen labels. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Withdrawals TwoTrial Matching Dialogue
open Cake.SingleLog Cake.SingleLog.Markets Cake.SingleLog.Preparation Classical Finset
noncomputable section
variable {n b : ℕ}

def fundedDivision (s : Market n) (C : Stock s.k) (rest : Fin s.k → Stock s.k)
    (crop : Fin s.k → Outcome s.k) (b : ℕ) : StageProgram s :=
  let part := withdrawalParts C crop
  if good : ∃ M : Equiv.Perm (Fin s.k), Nonempty (PiecePlan (putRemainders s C rest crop M).market b part Bool)
  then mixedStage (putRemainders s C rest crop good.choose).market b part Bool
  else quietNonpositive (putRemainders s C rest crop (.refl _)).market (.refl _) b

theorem fundedDivision_checked (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (old : Recorded v s) (C : Stock s.k) (rest W : Fin s.k → Stock s.k)
    (crop : Fin s.k → Outcome s.k) (T : Fin s.k → Fin s.k → ℝ) (pivot anchor : Fin s.k)
    (cs : Sound (s.localValues v) C) (restSound : ∀ j, Sound (s.localValues v) (rest j))
    (cuts : ∀ j, Boundary (s.localValues v) (W j) (crop j).position ((crop j).left,(crop j).right))
    (cover : ∀ x, let w := atPoint x
      (∑ j,w.cells (rest j))+(∑ j,w.cells (W j))+w.cells C=w.cells s.bank)
    (paid : ∀ i j, T i j=total i (s.fixed j)+total i (rest j)+total i (W j))
    (feas : ∀ i,s.graph i i) (precision : 100≤b) (f : Program n)
    {ρ : ℝ} (rho : 0≤ρ) {base fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee) :
    let N := 1000*(s.k:ℝ)
    let k := (s.k:ℝ)
    let c := fun i => total i C
    let cut := fun i j => total i (crop j).left
    let whole := fun i j => total i (W j)
    let B := bank c cut
    let raw := physical T whole cut
    0<B pivot →
    ((∃ (M : Equiv.Perm (Fin s.k)) (β : ℝ), 1/N^100≤β ∧ 0<β ∧
      Nonempty (Seed Bool s.graph (effective T whole cut c B pivot anchor M) (cellMass c cut B pivot)
        ((1/N^12)/(2*k)) β) ∧ ∀ i j, B i=0 → s.graph i j → raw M i j≤raw M i i) ∨
      ((∃ i, B i=0) ∧ (∀ i j, B i=0 → s.graph i j → raw (.refl _) i j≤raw (.refl _) i i) ∧
        ∀ i j, 0<B i → s.graph i j → raw (.refl _) i j/B i≤raw (.refl _) i i/B i+1/N^12)) →
    ∀ {out queries}, Completes v (fundedDivision s C rest crop b) out queries → Checks b f v ρ base fee (ordinary s) out queries := by
  intro N k c cut whole B raw positive cases out queries path
  let part := withdrawalParts C crop
  let placed M := (putRemainders s C rest crop M).market
  have physicalResult (M) := remainders_checked s v old C rest W crop T M cs restSound cuts cover paid
  have sameB (M) (i : Fin s.k) : total i (placed M).bank=B i := deposit_total C crop i
  have geometrical (M) := (physicalResult M).2.1
  have independent (M) : GraphPotential.potential (placed M) ≤ GraphPotential.potential s :=
    GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ e => e)
  have kp : 1≤k := by change 1≤(s.k:ℝ); exact_mod_cast s.positive
  have N1 : 1≤N := by change 1≤1000*k; linarith
  have tiny : (1/N^12)/(2*k)≤Stage.tolerance s.k :=
    div_le_self (by positivity) (by linarith)
  have tiles (M) (x) : (∑ a,(atPoint x).cells (part a))=(atPoint x).cells (placed M).bank :=
    withdrawal_parts_sum C crop (atPoint x)
  have make (M : Equiv.Perm (Fin s.k)) {β : ℝ} (floor : 1/N^100≤β) (β0 : 0<β)
      (seed : Seed Bool s.graph (effective T whole cut c B pivot anchor M) (cellMass c cut B pivot) ((1/N^12)/(2*k)) β)
      (frozen : ∀ i j, B i=0 → s.graph i j → raw M i j≤raw M i i) : Nonempty (PiecePlan (placed M) b part Bool) := by
    let t := placed M
    let a := effective T whole cut c B pivot anchor M
    let frac := cellMass c cut B pivot
    have bigger : Seed Bool s.graph a frac (Stage.tolerance s.k) β :=
      { seed with internal := fun i j ij yes =>
          (seed.internal i j ij yes).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right tiny β0.le)) }
    have low : (N^b)⁻¹≤β := by
      rw [←one_div]
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 precision)).trans floor
    refine ⟨⟨fun i => total_nonneg _ _ (physicalResult M).1.bankSound i,
      ⟨pivot,(sameB M pivot).symm ▸ positive⟩,withdrawal_parts_amount C crop,feas,a,frac,β,low,bigger,?_,?_,?_⟩⟩
    · intro i hi j
      have pos := (sameB M i) ▸ hi
      change effective T whole cut c B pivot anchor M i j = total i (t.fixed j)/total i t.bank
      rw [effective,if_pos pos]
      exact congrArg₂ (· / ·) ((physicalResult M).2.2.2 i j) (sameB M i).symm
    · intro i hi d
      have pos := (sameB M i) ▸ hi
      cases d <;> simp only [frac,cellMass,representative,if_pos pos,part,withdrawalParts] <;>
        exact congrArg₂ (· / ·) rfl (sameB M i).symm
    · intro i zero j ij
      exact ((physicalResult M).2.2.2 i j).symm.trans_le ((frozen i j ((sameB M i).symm.trans zero) ij).trans_eq ((physicalResult M).2.2.2 i i))
  dsimp only [fundedDivision] at path
  split at path
  next found =>
    let M := found.choose
    apply lift_market_step s (placed M) f v rfl (independent M) (geometrical M) rho
    exact mixedStage_checked (placed M) b part Bool found.choose_spec f v (physicalResult M).1
      (physicalResult M).2.2.1 (tiles M) large path
  next no =>
    rcases cases with ⟨M,β,low,pos,⟨seed⟩,nul⟩|⟨⟨j,zero⟩,frozen,near⟩
    · exact (no ⟨M,make M low pos seed nul⟩).elim
    let idM := Equiv.refl (Fin s.k)
    let t := placed idM
    have actual i j : raw idM i j=total i (t.fixed j) := (physicalResult idM).2.2.2 i j
    apply lift_market_step s t f v rfl (independent idM) (geometrical idM) rho
    apply quietNonpositive_checked t (.refl _) f v (physicalResult idM).1 feas
      ⟨j,(sameB idM j).trans zero⟩ (1/N^12) le_rfl _ rho large path
    intro i l edge
    have nn : 0≤ B i := (sameB idM i) ▸ total_nonneg _ _ (physicalResult idM).1.bankSound i
    change total i (t.fixed l) ≤ total i (t.fixed i)+(1/N^12)*total i t.bank
    have bound : raw idM i l ≤ raw idM i i+(1/N^12)*B i := by
      rcases nn.eq_or_lt with hi|hi
      · simpa only [←hi,mul_zero,add_zero] using frozen i l hi.symm edge
      · have ineq := (div_le_iff₀ hi).mp (near i l hi edge)
        rwa [add_mul,div_mul_cancel₀ _ hi.ne'] at ineq
    exact (actual i l).symm.trans_le (bound.trans_eq (congrArg₂ (· + ·) (actual i i)
      (congrArg ((1/N^12)*·) (sameB idM i).symm)))

end
end Cake.SingleLog.TrialBack
