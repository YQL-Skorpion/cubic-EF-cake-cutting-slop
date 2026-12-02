import Cake.SingleLog.Mint
import Cake.SingleLog.RoundingRebuild
import Cake.NearCubic.GroupPhysical

/-! Section 3's inexpensive first attempt, including its actual scalar-query bound,
the location of every test in the original bank and the returned physical comparison
certificates when it succeeds. Only positive buyers issue rounding queries. -/
namespace Cake.SingleLog.FirstDivision
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Rounding
noncomputable section
variable {n k t a : ℕ} [NeZero n] [NeZero a]

/-- In the physical postcondition all rows are in original bank units; the own-bank
division gives the tolerance in the new units. The group map is fixed before the attempt. -/
structure Protected (fixed : Fin n → Fin k → ℝ) (assigned : Fin n → Fin k)
    (group : Fin k → Fin t) (G : Fin n → Fin k → Prop)
    (label : Fin k → List (Cell n)) (bank : Fin t → List (Cell n)) (τ : ℝ) : Prop where
  positive : ∀ i, 0 < total i (bank (group (assigned i)))
  internal : ∀ i j, G i j → group (assigned i) = group j →
    ((fixed i j + total i (label j)) - (fixed i (assigned i) + total i (label (assigned i)))) /
      total i (bank (group (assigned i))) ≤ τ
  cross : ∀ i j, G i j → group (assigned i) ≠ group j →
    fixed i j + total i (label j) + total i (bank (group j))
      ≤ fixed i (assigned i) + total i (label (assigned i))

theorem run_checked (v : Fin n → Valuation) (D : Fin a → Cell n)
    (hn : 0 < k) (base : Fin a → Fin k → ℝ) (S γ : ℝ)
    (remaining : ∀ z, ∑ j, base z j = 1-S) (base0 : ∀ z j, 0 ≤ base z j)
    (γpos : 0 < γ) (fits : (t:ℝ)*γ ≤ S)
    (fixed : Fin n → Fin k → ℝ) (assigned : Fin n → Fin k) (group : Fin k → Fin t)
    (G : Fin n → Fin k → Prop) (sig : Signature n) (w P exp : ℕ) (β τ : ℝ)
    (degree : 8 ≤ exp) (large : 150*exp ≤ P) (buyers : n ≤ P) (colors : k+t ≤ P)
    (budget : w ≤ P) (beta : stageScale P exp^30 ≤ β) (sound : ∀ j, Sound v [D j])
    (normalized : ∀ i, (∑ z, (D z).mass i) = 1) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1)
    (err : 20*coarseAccuracy P exp β ≤ τ*γ)
    (fav : ∀ i j, G i j → group (assigned i) = group j →
        fixed i j + ∑ z, base z j*(D z).mass i ≤
        fixed i (assigned i) + ∑ z, base z (assigned i)*(D z).mass i)
    (margin : ∀ i j, G i j → group (assigned i) ≠ group j →
        fixed i j + (∑ z, base z j*(D z).mass i) + 8*γ ≤
        fixed i (assigned i) + ∑ z, base z (assigned i)*(D z).mass i) :
    let plan := Mint.firstPlan hn base S γ remaining base0 γpos.le fits
    let gap := stageScale P exp * coarseAccuracy P exp β / (2*n)
    let owner : Fin (k+t) := ⟨0, by omega⟩
    Dialogue.Checked v (fun
      | .overflow e tests => TestHistory v gap sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
      | .allocated pieces e tests => TestHistory v gap sig e tests ∧ ValidLogs D tests ∧
        (∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z]) ∧
        (∀ j, Sound v (pieces j)) ∧
        Protected fixed assigned group G (fun j => pieces (Fin.castAdd t j))
          (fun b => pieces (Fin.natAdd k b)) τ)
      (roundNumber P exp * roundCost n (k+t) w 0)
      (atomPass D plan sig Fin.elim0 owner w P exp β) := by
  intro plan gap owner
  have nn (i z) : 0 ≤ (D z).mass i := by
    rw [sound z _ (by simp) i]; exact (v i).mass_nonneg ..
  have unit (z i) : (D z).mass i ≤ 1 :=
    (single_le_sum (fun j _ => nn i j) (mem_univ z)).trans_eq (normalized i)
  have run := atomPass_checked v D plan sig (d := 0) Fin.elim0 owner w P exp β
    degree large buyers colors budget (by omega) beta sound unit
  apply run.post
  intro res h
  cases res with
  | overflow e tests => exact h
  | allocated pieces e tests =>
    obtain ⟨hist,log,tiles,records,coarse,_⟩ := h
    refine ⟨hist,log,tiles,records,?_⟩
    let extra := (S-(t:ℝ)*γ) / k
    have label (i j) : grantTable D plan i (Fin.castAdd t j) =
        (∑ z, base z j*(D z).mass i) + extra := by
      simp only [grantTable,plan,Mint.firstPlan,Fin.addCases_left,add_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, normalized, mul_one, extra]
    have bank (i b) : grantTable D plan i (Fin.natAdd k b) = γ := by
      simp only [grantTable,plan,Mint.firstPlan,Fin.addCases_right, ← Finset.mul_sum, normalized,mul_one]
    let intended := fun i j => fixed i j + (∑ z, base z j*(D z).mass i) + extra
    let actual := fun i j => fixed i j + total i (pieces (Fin.castAdd t j))
    have labelErr (i j) : |actual i j-intended i j| ≤ coarseAccuracy P exp β := by
      convert coarse i (Fin.castAdd t j) using 1
      rw [label]; dsimp [actual,intended]; congr 1; ring
    have bankErr (i b) := coarse i (Fin.natAdd k b)
    simp_rw [bank] at bankErr
    have near (i j) := GroupPlan.rounded_division γpos τ0 τ1
      ((abs_nonneg _).trans (labelErr i j)) err (labelErr i (assigned i)) (labelErr i j)
        (bankErr i (group (assigned i))) (bankErr i (group j))
    refine ⟨fun i => (near i (assigned i)).1, ?_, ?_⟩
    · intro i j edge same
      exact (near i j).2.1 (add_le_add (fav i j edge same) (le_refl extra))
    · intro i j edge diff
      apply (near i j).2.2
      dsimp [intended]
      linarith [margin i j edge diff]

end
end Cake.SingleLog.FirstDivision
