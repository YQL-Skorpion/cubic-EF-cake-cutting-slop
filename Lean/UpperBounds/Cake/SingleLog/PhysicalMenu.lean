import Cake.SingleLog.FamilyPass
import Cake.SingleLog.PhysicalPlacement

/-! Choices after the first pass depend only upon its measured charts. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Rounding Cake.SingleLog.Mint Finset Classical
noncomputable section
variable {a k t n d : ℕ} [NeZero n]

def observedX (pieces : Kind k t n → Stock n) (i j : Fin n) := total i (pieces (xColor j))
def observedY (pieces : Kind k t n → Stock n) (i j : Fin n) := total i (pieces (yColor j))

structure Menu (pieces : Kind k t n → Stock n) (η scale r : ℝ) where
  first : Assignment (observedX pieces) (2*η)
  second : Assignment (observedY pieces) (2*η)
  threshold : ℝ
  bounded : |threshold| ≤ scale^3*η
  clear : ∀ i, scale^4*η ≤ |first.utility i-second.utility i-threshold|
  unused : Assignment (leftover first second threshold) (2*scale)
  positive : 0 < r
  creditFits : 2*scale ≤ r
  affordable : (n:ℝ)*(2*scale) ≤ r

def menu? (pieces : Kind k t n → Stock n) (η scale r : ℝ) : Option (Menu pieces η scale r) :=
  if h : Nonempty (Menu pieces η scale r) then some (Classical.choice h) else none

def Menu.invoice {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r) (j : Fin n) :=
  2*scale-M.unused.price j

omit [NeZero n] in
theorem Menu.invoice_valid {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r) :
    (∀ j, 0 ≤ M.invoice j) ∧ (∑ j, M.invoice j) ≤ r := by
  have valid := M.unused.invoice M.creditFits (by simpa using M.affordable)
  exact ⟨valid.1,valid.2.1⟩

/-- The threshold, two family matchings, and invoice are simultaneously
obtainable from the physical first-pass readings. -/
theorem menu_available (v : Fin n → Valuation) (D : Fin a → Cell n)
    (pieces : Kind k t n → Stock n) (base : Fin a → Fin k → ℝ) (Q : Fin a → ℝ)
    (designated : Fin d → Fin n) {S γ r scale m η ε pop : ℝ}
    (mint : Minted v D pieces base Q designated S γ r scale m η ε)
    (prec : Precision pop scale γ) (size : (n:ℝ) ≤ pop) (ηeq : η=scale^10*γ)
    (γunit : γ ≤ 1) (mid : |m| ≤ 1) (Qbound : ∀ i, |∑ z, (D z).mass i * Q z| ≤ 1)
    (rpos : 0 < r) (fits : 2*scale ≤ r) (totalBill : (n:ℝ)*(2*scale) ≤ r) :
    ∃ M, menu? pieces η scale r = some M := by
  have η0 : 0 ≤ η := ηeq ▸ mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  have small : η ≤ scale/2 := by
    have bound := mul_le_mul_of_nonneg_left γunit (pow_nonneg prec.positive.le 10)
    have sq := pow_le_pow_of_le_one prec.positive.le (show scale ≤ 1 by linarith [prec.small]) (show 2≤10 by decide)
    have sqhalf := mul_le_mul_of_nonneg_right prec.small prec.positive.le
    rw [ηeq]; linarith
  have ha (i j : Fin n) := mint.family i j true
  have hb (i j : Fin n) := mint.family i j false
  simp only [if_true,Bool.false_eq_true,if_false] at ha hb
  obtain ⟨X⟩ := assignment_exists (observedX pieces) (d:=2*η) (by positivity) (by
    intro i j l; dsimp [observedX]
    linarith [(abs_le.mp (ha i j)).2,(abs_le.mp (ha i l)).1])
  obtain ⟨Y⟩ := assignment_exists (observedY pieces) (d:=2*η) (by positivity) (by
    intro i j l; dsimp [observedY]
    linarith [(abs_le.mp (hb i j)).2,(abs_le.mp (hb i l)).1])
  obtain ⟨c,cut,clear⟩ := choose_threshold prec (by simpa using size : (Fintype.card (Fin n):ℝ) ≤ pop) X Y
  have stockBound (i j : Fin n) : 0 ≤ leftover X Y c i j ∧ leftover X Y c i j ≤ 2*scale := by
    unfold leftover
    split
    · refine ⟨total_nonneg v _ (mint.sound _) _,?_⟩
      have u := (family_rates prec.positive.le (Qbound i) mid false).2
      dsimp [observedY]
      linarith [(abs_le.mp (hb i (Y.ownerPiece j))).2]
    · refine ⟨total_nonneg v _ (mint.sound _) _,?_⟩
      have u := (family_rates prec.positive.le (Qbound i) mid true).2
      dsimp [observedX]
      linarith [(abs_le.mp (ha i (X.ownerPiece j))).2]
  obtain ⟨U⟩ := assignment_exists (leftover X Y c) (d:=2*scale) (by linarith [prec.positive])
    (fun i j l => by linarith [(stockBound i j).2,(stockBound i l).1])
  have available : Nonempty (Menu pieces η scale r) :=
    ⟨⟨X,Y,c,ηeq.symm ▸ cut,ηeq.symm ▸ clear,U,rpos,fits,totalBill⟩⟩
  unfold menu?
  rw [dif_pos available]
  exact ⟨_,rfl⟩

end
end Cake.SingleLog.PhysicalSplit
