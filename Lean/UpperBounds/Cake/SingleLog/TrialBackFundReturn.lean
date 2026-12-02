import Cake.SingleLog.TrialBackPlacement
import Cake.SingleLog.SimultaneousDispatch

/-! Return the funded, all-positive exchange to the recursive machine in
the normalized physical market. Its prices come directly from the selected
exchange. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Matching Stage Certificates
open Cake.SingleLog.Markets Cake.NearCubic.Dialogue Classical Finset
noncomputable section
variable {n b : ℕ} {P : Type} [Fintype P] [DecidableEq P]

theorem funded_rate_floor {k d : ℕ} (pos : 0<k) {t : ℝ}
    (available : ((1000*(k:ℝ))^d)⁻¹ ≤ t) :
    ((1000*(k:ℝ))^(d+3))⁻¹ ≤ ((t/2)/(16*(k:ℝ)^2))/(k:ℝ) := by
  let N : ℝ := 1000*k
  have k0 : 0<(k:ℝ) := by exact_mod_cast pos
  have N0 : 0<N := by dsimp [N]; positivity
  have denom : 32*(k:ℝ)^3 ≤ N^3 := by dsimp [N]; nlinarith only [pow_pos k0 3]
  calc ((1000*(k:ℝ))^(d+3))⁻¹ = (N^d)⁻¹/N^3 := by rw [pow_add]; simp [N,div_eq_mul_inv,mul_comm]
       _ ≤ t/N^3 := div_le_div_of_nonneg_right available (by positivity)
       _ ≤ t/(32*(k:ℝ)^3) := div_le_div_of_nonneg_left ((inv_pos.mpr (pow_pos N0 d)).le.trans available)
           (by positivity) denom
       _ = _ := by ring

def fundedMark (s : Market n) (M : Equiv.Perm (Fin s.k)) (prices : Fin s.k → ℝ) (h : ℝ) :=
  fun i j => s.graph i j ∧ h ≤ slack s.fixedAmount M prices i j

def fundedQuote (s : Market n) [NeZero s.k] (base : Fin s.k → Fin s.k → ℝ) (owner : P → Fin s.k)
    (parents : Fin s.k → P → ℝ) (change : Fin s.k → ℝ) (a b : P) {u : ℝ}
    (p : FundedFinish.ExchangeProgress s.graph base owner parents change a b u)
    (table : p.actual=s.fixedAmount) :
    FineRetire.Quote s.graph (fundedMark s p.optimum p.prices (u/(s.k:ℝ))) s.fixedAmount (u/(s.k:ℝ)) :=
  ⟨p.optimum,p.prices,table ▸ p.common,p.nonnegative,table ▸ p.supported,p.affordable,fun _ _ ok => ok⟩

theorem fundedSettle_checked (s : Market n) [NeZero s.k] (base : Fin s.k → Fin s.k → ℝ)
    (owner : P → Fin s.k) (parents : Fin s.k → P → ℝ) (change : Fin s.k → ℝ) (a d : P)
    {t : ℝ} (p : FundedFinish.ExchangeProgress s.graph base owner parents change a d ((t/2)/(16*(s.k:ℝ)^2)))
    (table : p.actual=s.fixedAmount) (reference : Fin s.k) (f : Program n) (v : Fin n → Valuation)
    (records : Recorded v s) (positive : ∀ i, 0<total i s.bank) (elem : Elementary s.graph)
    {exp : ℕ} (available : ((1000*(s.k:ℝ))^exp)⁻¹ ≤ t) (tmax : t≤1) (prec : exp+17≤b)
    {fee : ℕ} (large : 512*Cake.SingleLog.Preparation.DivisionData.factor (b:=b) ≤ fee) :
    let h := ((t/2)/(16*(s.k:ℝ)^2))/(s.k:ℝ)
    let D := fundedMark s p.optimum p.prices h
    let quote := fundedQuote s base owner parents change a d p table
    ∀ {out queries}, Completes v (settle s b D reference quote) out queries →
      Checks b f v (1/2) 2 fee (ordinary s) out queries := by
  intro h D quote out queries path
  have k0 : 0<(s.k:ℝ) := by exact_mod_cast s.positive
  have k1 : 1≤(s.k:ℝ) := by exact_mod_cast s.positive
  have floor := funded_rate_floor s.positive available
  have hp : 0<h := (inv_pos.mpr (by positivity : 0<(1000*(s.k:ℝ))^(exp+3))).trans_le floor
  have h1 : h≤1 := by
    have t0 := (inv_pos.mpr (by positivity : 0<(1000*(s.k:ℝ))^exp)).le.trans available
    have db : 1≤16*(s.k:ℝ)^2 := by nlinarith [one_le_pow₀ k1 (n:=2)]
    exact (div_le_self (by positivity) k1).trans ((div_le_self (by positivity) db).trans (by linarith))
  have same : (fun i j => s.graph i j ∧ ¬D i j) =
      (fun i j => s.graph i j ∧ ¬(h≤slack p.actual p.optimum p.prices i j)) := by
    funext i j
    apply propext
    simp only [D,fundedMark,table]
    tauto
  apply settle_checked s D reference quote f v records positive elem (by omega) hp h1
      (payMargin_lower s.positive floor (by omega)) (by norm_num) _ large path
  rw [same]
  have size : 2*(Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬(h≤slack p.actual p.optimum p.prices i j))):ℝ) ≤ s.count := by
    have loss : 2*Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬(h≤slack p.actual p.optimum p.prices i j))) ≤ s.count := p.retirement
    exact_mod_cast loss
  linarith

end
end Cake.SingleLog.TrialBack
