import Cake.SingleLog.RoundingPrepare
import Cake.SingleLog.BalancedProposal

/-! Use the prepared mixed-buyer stage directly in the cheap and expensive
rounding entries. The numerical error and remaining-rate hypotheses are
discharged from the two admissible sources of funding in Sections 2 and 4. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Rounding
noncomputable section
variable {n k a P e : ℕ} {B : Type*} [DecidableEq B]
variable {name : Fin n ↪ Fin k} {old : Fin k → B} {G : Fin k → Fin k → Prop}
variable {D : Fin a → Cell n} {fixed : Fin k → Fin k → ℝ} {S β : ℝ}

theorem cheap_error {P k E : ℕ} (hk : 0 < k) (large : 1000*k ≤ P) (exp : 2 ≤ E)
    {β : ℝ} (hb : 0 ≤ β) :
    0 < tolerance k ∧ tolerance k ≤ 1 ∧
      20*coarseAccuracy P E β ≤ tolerance k*(β/(P:ℝ)^3) := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have bound : 1000*(k:ℝ) ≤ P := by exact_mod_cast large
  have pp : 1 ≤ (P:ℝ) := by linarith
  have p0 : 0 < (P:ℝ) := by linarith
  have k0 : 0 < (k:ℝ) := by linarith
  have price : 0 < 1000*(k:ℝ) := by positivity
  have cap : 20*(1000*(k:ℝ))^12 ≤ ((P:ℝ)^E)^10 := by
    rw [←pow_mul]
    calc 20*(1000*(k:ℝ))^12 ≤ (P:ℝ)*(P:ℝ)^12 :=
           mul_le_mul (by linarith) (pow_le_pow_left₀ price.le bound _) (by positivity) p0.le
      _ = (P:ℝ)^13 := by ring
      _ ≤ (P:ℝ)^(E*10) := pow_le_pow_right₀ pp (by omega)
  have acc : 20*(stageScale P E)^10 ≤ tolerance k := by
    change 20*((P:ℝ)^E)⁻¹^10 ≤ 1/(1000*(k:ℝ))^12
    rw [inv_pow ((P:ℝ)^E) 10,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact cap
  refine ⟨by unfold tolerance; positivity,?_,?_⟩
  · change 1/(1000*(k:ℝ))^12 ≤ 1
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith : 1 ≤ 1000*(k:ℝ)))
  · simpa only [coarseAccuracy,←mul_assoc] using
      mul_le_mul_of_nonneg_right acc (div_nonneg hb (pow_nonneg p0.le 3))

/-- Choosing the fixed exponent to be a multiple of four realizes the fourth
root in the ordinary-stage funding condition exactly as another inverse power. -/
def Ready.familyBudget (R : Ready name old G D fixed S β (β/(P:ℝ)^3))
    (hk : 0 < k) (large : 1000*k ≤ P) (he : 1 ≤ e) (hb : 0 < β) (left : β ≤ S)
    (funded : stageScale P e ≤ β ∨ 3/4 ≤ S) :
    Balanced.FamilyBudget n a k (occupied name old).card := by
  let x := stageScale P e
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have size : 1000*(k:ℝ) ≤ P := by exact_mod_cast large
  have p1 : 1 ≤ (P:ℝ) := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have x0 : 0 < x := inv_pos.mpr (pow_pos pp _)
  have denom : (P:ℝ) ≤ (P:ℝ)^e := by simpa using pow_le_pow_right₀ p1 he
  have x1 : x ≤ 1/100 := by
    change ((P:ℝ)^e)⁻¹ ≤ 1/100
    rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have kx : (k:ℝ)*x ≤ 1/100 := by
    change (k:ℝ)*((P:ℝ)^e)⁻¹ ≤ 1/100
    rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have quarter : x^4 = stageScale P (4*e) := by
    simp only [x,stageScale,←inv_pow,←pow_mul,Nat.mul_comm e 4]
  have nk : n ≤ k := by simpa using Fintype.card_le_of_injective name name.injective
  refine ⟨R.base,R.unspent,β/(P:ℝ)^3,Real.sqrt (stageScale P (4*e)),stageScale P (4*e),
    hk,R.remaining,R.base0,by positivity,Real.sqrt_nonneg _,by unfold stageScale; positivity,?_⟩
  rw [←quarter]
  exact Mint.family_reserve (by exact_mod_cast occupied_le name old) (by exact_mod_cast nk)
    k1 (by linarith) x0 x1 kx hb.le left R.reserve funded

section First
variable [NeZero n] [NeZero a]

/-- A directly callable cheap pass using exactly the positive signature of the
declared groups; it issues the scalar queries of the original first pass. -/
def Ready.first (R : Ready name old G D fixed S β (β/(P:ℝ)^3))
    (hk : 0 < k) (γpos : 0 < β/(P:ℝ)^3) (w E : ℕ) :
    Dialogue (Fin n) (PassResult n (k+(occupied name old).card)) :=
  let plan := Mint.firstPlan hk R.base R.unspent _ R.remaining R.base0 γpos.le R.fits
  atomPass D plan (startingClasses fun i => old (name i)) Fin.elim0
    ⟨0,by omega⟩ w P E β

theorem Ready.first_checked (R : Ready name old G D fixed S β (β/(P:ℝ)^3))
    (v : Fin n → Valuation) (hk : 0 < k) (large : 1000*k ≤ P) (hb : 0 < β)
    (w E : ℕ) (degree : 8 ≤ E) (rounds : 150*E ≤ P) (budget : w ≤ P)
    (beta : stageScale P E^30 ≤ β) (sound : ∀ z, Sound v [D z])
    (one : ∀ i, (∑ z, (D z).mass i) = 1) :
    let sig := startingClasses fun i => old (name i)
    let gap := stageScale P E * coarseAccuracy P E β / (2*n)
    let γpos := (group_scale hk (occupied_le name old) large hb).1
    Dialogue.Checked v (fun
      | .overflow e tests => TestHistory v gap sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
      | .allocated pieces e tests => TestHistory v gap sig e tests ∧ ValidLogs D tests ∧
        (∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z]) ∧
        (∀ j, Sound v (pieces j)) ∧
        FirstDivision.Protected (fun i => fixed (name i)) (fun i => R.matching (name i))
          (groupCode name old) (fun i => G (name i)) (fun j => pieces (Fin.castAdd _ j))
          (fun b => pieces (Fin.natAdd k b)) (tolerance k))
      (roundNumber P E * roundCost n (k+(occupied name old).card) w 0) (R.first hk γpos w E) := by
  intro sig gap γpos
  have nk : n ≤ k := by simpa using Fintype.card_le_of_injective name name.injective
  have tk := occupied_le name old
  have acc := cheap_error hk large (by omega : 2 ≤ E) hb.le
  have actual := FirstDivision.run_checked v D hk R.base R.unspent _ R.remaining R.base0 γpos R.fits
    (fun i => fixed (name i)) (fun i => R.matching (name i)) (groupCode name old)
    (fun i => G (name i)) sig w P E β (tolerance k) degree rounds (by omega) (by omega)
    budget beta sound one acc.1.le acc.2.1 acc.2.2 R.favorite (fun i j edge diff =>
      (add_le_add le_rfl (show 8*(β/(P:ℝ)^3) ≤ 20*(β/(P:ℝ)^3) by linarith)).trans
        (R.margin i j edge diff))
  apply actual.post
  intro out property; cases out <;> exact property

end First
end
end Cake.SingleLog.Preparation
