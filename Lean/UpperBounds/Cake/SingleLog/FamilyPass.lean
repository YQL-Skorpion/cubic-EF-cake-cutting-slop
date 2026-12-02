import Cake.SingleLog.Mint
import Cake.SingleLog.RoundingRebuild
import Cake.SingleLog.PhysicalThreshold

/-! A physical first pass for an expensive attempt. A single execution simultaneously
mints the base grants, original group banks, auxiliary bank, and both piece families. -/
namespace Cake.SingleLog.Mint
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Rounding
noncomputable section

/-- A fourth-power parameterization of the manuscript's scale makes the two sources
of free rate (an ordinary or an already prescribed division) comparable. -/
theorem family_reserve {groups buyers : ℕ} {k P β S S₀ x : ℝ}
    (groupSize : (groups : ℝ) ≤ k) (buyerSize : (buyers : ℝ) ≤ k)
    (pop : 1 ≤ k) (large : 100*k ≤ P)
    (x0 : 0 < x) (xsmall : x ≤ 1/100) (kx : k*x ≤ 1/100)
    (beta0 : 0 ≤ β) (ordinary : β ≤ S) (prep : S-β/4 ≤ S₀)
    (funded : x ≤ β ∨ 3/4 ≤ S) :
    0 ≤ spare groups buyers S₀ (β/P^3) (Real.sqrt (x^4)) (x^4) := by
  have P0 : 0 < P := by linarith
  have P1 : 1 ≤ P := by linarith
  have P3 : P ≤ P^3 := by simpa using pow_le_pow_right₀ P1 (show 1≤3 by decide)
  have share : (groups:ℝ)*(β/P^3) ≤ β/4 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos P0 3) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (show 4*(groups:ℝ) ≤ P^3 by linarith) beta0]
  have fourth : Real.sqrt (x^4) = x^2 := by
    rw [show x^4 = (x^2)^2 by ring, Real.sqrt_sq (sq_nonneg x)]
  have cube : x^3 ≤ x := by
    simpa using pow_le_pow_of_le_one x0.le (show x≤1 by linarith) (show 1≤3 by decide)
  have xb := mul_le_mul_of_nonneg_right xsmall x0.le
  have sum := mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right buyerSize x0.le) kx)
    (pow_nonneg x0.le 3)
  have spareS : x ≤ S := funded.elim (fun h => h.trans ordinary) (fun h => by linarith)
  rw [spare,fourth]
  nlinarith only [sum,xb,share,spareS,prep,ordinary,cube,x0.le]

variable {a k t n d : ℕ} [NeZero n] [NeZero a]
abbrev Kind (k t n : ℕ) := Color k t n

/-- Read a named grant or piece from the returned physical allocation. -/
def code (key : Kind k t n) : Fin (Fintype.card (Kind k t n)) := Fintype.equivFin _ key
def xColor (j : Fin n) : Kind k t n := .inr (.inr (.inr (.inl j)))
def yColor (j : Fin n) : Kind k t n := .inr (.inr (.inr (.inr j)))
def auxColor : Kind k t n := .inr (.inr (.inl ()))
def groupColor (j : Fin t) : Kind k t n := .inr (.inl j)
def baseColor (j : Fin k) : Kind k t n := .inl j

omit [NeZero n] in
@[simp] theorem color_count : Fintype.card (Kind k t n) = k+t+1+2*n := by
  simp [Kind,Color,Fintype.card_sum]; omega

/-- The postcondition names all five families on the actual common bank and records
the smaller error only on the designated observers. -/
structure Minted (v : Fin n → Valuation) (D : Fin a → Cell n)
    (pieces : Kind k t n → List (Cell n)) (base : Fin a → Fin k → ℝ)
    (Q : Fin a → ℝ) (rows : Fin d → Fin n) (S γ r scale m η ε : ℝ) : Prop where
  sound : ∀ j, Sound v (pieces j)
  cover : ∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z]
  baseGrant : ∀ i j, |total i (pieces (baseColor j)) -
    ((∑ z, base z j*(D z).mass i) + spare t n S γ r scale/k)| ≤ η
  groupBank : ∀ i j, |total i (pieces (groupColor j))-γ| ≤ η
  auxiliary : ∀ i, |total i (pieces auxColor)-r| ≤ η
  family : ∀ i j (side : Bool),
    |total i (pieces (if side then xColor j else yColor j)) -
      familyRate scale (∑ z, (D z).mass i*Q z) m side| ≤ η
  fine : ∀ l j (side : Bool),
    |total (rows l) (pieces (if side then xColor j else yColor j)) -
      familyRate scale (∑ z, (D z).mass (rows l)*Q z) m side| ≤ ε

theorem family_pass_checked (v : Fin n → Valuation) (D : Fin a → Cell n)
    (hn : 0 < k) (base : Fin a → Fin k → ℝ) (S γ r scale m : ℝ) (Q : Fin a → ℝ)
    (remaining : ∀ z, ∑ j, base z j = 1-S) (base0 : ∀ z j, 0 ≤ base z j)
    (bank0 : 0 ≤ γ) (r0 : 0 ≤ r) (scale0 : 0 ≤ scale) (qsmall : ∀ z, |Q z| ≤ 1)
    (msmall : |m| ≤ 1) (fits : 0 ≤ spare t n S γ r scale)
    (sig : Signature n) (rows : Fin d → Fin n) (w P exp : ℕ) (β : ℝ)
    (degree : 8 ≤ exp) (large : 150*exp ≤ P) (buyers : n ≤ P)
    (colors : k+t+1+2*n ≤ P) (budget : w ≤ P) (extra : d ≤ 2*P)
    (beta : stageScale P exp^30 ≤ β) (sound : ∀ z, Sound v [D z])
    (normalized : ∀ i, (∑ z, (D z).mass i) = 1) :
    let p := plan hn base S γ r scale m Q remaining base0 bank0 r0 scale0 qsmall msmall fits
    let η := coarseAccuracy P exp β
    let ε := fineAccuracy P exp β
    let gap := stageScale P exp * η / (2*n)
    Dialogue.Checked v (fun
      | .overflow e tests => TestHistory v gap sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
      | .allocated pieces e tests => TestHistory v gap sig e tests ∧ ValidLogs D tests ∧
          Minted v D (fun j => pieces (code j)) base Q rows S γ r scale m η ε)
      (roundNumber P exp * roundCost n (Fintype.card (Kind k t n)) w d)
      (atomPass D p sig rows (code auxColor) w P exp β) := by
  intro p η ε gap
  have nn (i z) : 0 ≤ (D z).mass i := by
    rw [sound z _ (by simp) i]; exact (v i).mass_nonneg ..
  have unit (z i) : (D z).mass i ≤ 1 :=
    (single_le_sum (fun j _ => nn i j) (mem_univ z)).trans_eq (normalized i)
  have checked := atomPass_checked v D p sig rows (code auxColor) w P exp β degree large buyers
    (color_count.trans_le colors) budget extra beta sound unit
  apply checked.post
  intro res h
  cases res with
  | overflow e tests => exact h
  | allocated pieces e tests =>
    obtain ⟨hist,valid,tiles,records,coarse,fine⟩ := h
    have table (i) (j : Kind k t n) : grantTable D p i (code j) =
        ∑ z, rates (base z) S γ r scale (Q z) m j * (D z).mass i := by
      simp only [grantTable,p,plan,code,Equiv.symm_apply_apply]
    have family (i j) (side : Bool) :
        grantTable D p i (code (if side then xColor j else yColor j)) =
          familyRate scale (∑ z, (D z).mass i * Q z) m side := by
      rw [table,←family_value (fun z => (D z).mass i) Q (normalized i)]
      cases side <;> simp [rates,xColor,yColor,mul_comm]
    refine ⟨hist,valid,fun j => records _,fun x =>
      ((Fintype.equivFin (Kind k t n)).sum_comp (fun j => (atPoint x).cells (pieces j))).trans (tiles x),
      ?_,?_,?_,?_,?_⟩
    · intro i j
      have val := coarse i (code (baseColor j))
      simpa only [table,baseColor,rates,Sum.elim_inl,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,
        normalized,mul_one] using val
    · intro i j
      simpa only [table,groupColor,rates,Sum.elim_inl,Sum.elim_inr,←Finset.mul_sum,
        normalized,mul_one] using coarse i (code (groupColor j))
    · intro i
      simpa only [table,auxColor,rates,Sum.elim_inl,Sum.elim_inr,←Finset.mul_sum,
        normalized,mul_one] using coarse i (code auxColor)
    · intro i j side
      rw [←family]
      exact coarse i _
    · intro l j side
      rw [←family]
      exact fine l _

end
end Cake.SingleLog.Mint
