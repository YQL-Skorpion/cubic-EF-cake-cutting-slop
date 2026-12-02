import Cake.NearCubic.StageMarket
import Cake.NearCubic.StageRetire
import Cake.NearCubic.FinePlaced

/-! Final payment of the fine branch. Marking refers to the *nominal*
assignment and table. Prices, optimum and terminal payment are computed
from the actual normalized trial. The same marks and certificate count
survive this change of optimum. -/
namespace Cake.NearCubic.FineRetire
open Physical Pricing Matching Stage Exchange Certificates
open Classical
open scoped BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

structure Quote (G marked : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (h : ℝ) where
  match' : Equiv.Perm (Fin n)
  price : Fin n → ℝ
  optimal : Optimal G a match'
  positive : ∀ j, 0≤price j
  support : Supports G a match' price
  affordable : (∑ j,price j)≤1/4
  margin : ∀ i j, marked i j → G i j ∧ h ≤ slack a match' price i j

def execute (G marked : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ)
    (bank : Stock n) (r : Fin n) (τ h : ℝ) :=
  if ok : Nonempty (Quote G marked a h) then
    let quote := Classical.choice ok
    (Stage.pay bank r quote.price τ h).bind fun out => .ret (some (quote,out))
  else .ret none

/-- Excludes no fee-bearing edge: the entire nominal broken-certificate set
can be retired if the actual payment grants pass their measured test. -/
theorem execute_checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (nom actual : Fin n → Fin n → ℝ)
    (B : Equiv.Perm (Fin n)) (bank : Stock n) (r : Fin n) {N q u : ℝ} (hk : 2≤(n:ℝ)) (hn : N=1000*(n:ℝ))
    (q0 : 0<q) (q1 : q≤1) (ledger : Sound v bank) (bp : ∀ i, 0<total i bank) (feas : Feasible G B)
    (short : ∀ i j, G i j → actual i j ≤ actual i (B i)+8*N*((q/N^35)*total i bank))
    (passed : ∀ i j, G i j → LossAtLeast G nom B u i j → (q/N^23)*total i bank ≤ actual i (B i)-actual i j)
    (hits : Fintype.card (Certificate G) ≤ 6*(Finset.univ.filter (Broken G nom B u)).card) :
    let a := fun i j => actual i j/total i bank; let h := (q/N^23/2)/(n:ℝ); let τ := tolerance n
    let D := marked G nom B u
    (6*Fintype.card (Certificate (remaining G nom B u)) + Fintype.card (Certificate G) ≤ 6*Fintype.card (Certificate G)) ∧
    Dialogue.Checked v (fun result => ∃ t : Quote G D a h, ∃ out, result=some (t,out) ∧
      PaySpec v bank r t.price G D a t.match' τ h out) (n*(n+1)) (execute G D a bank r τ h) := by
  intro a h τ D
  refine ⟨remaining_count G nom B u 6 hits,?_⟩
  have n1 : 1≤(n:ℝ) := by linarith
  have N1 : 1≤N := by linarith
  have N0 : 0<N := by linarith
  have k0 : 0<(n:ℝ) := by linarith
  have eq (i j : Fin n) : a i (B i)-a i j=(actual i (B i)-actual i j)/total i bank := (sub_div ..).symm
  have near : NearFavorite G a B (8*N*(q/N^35)) := by
    intro i j ij
    apply (div_le_iff₀ (bp i)).mpr
    rw [add_mul,div_mul_cancel₀ _ (bp i).ne']; linarith [short i j ij]
  have raw (i j : Fin n) (yes : D i j) : q/N^23 ≤ a i (B i)-a i j := by
    rw [eq]; exact (le_div_iff₀ (bp i)).mpr (passed _ _ yes.1 yes.2)
  obtain ⟨tight,bill⟩ := Fine.final_amounts hk hn q0 q1
  obtain ⟨O,p,opt,p0,sup,aff,protectedRows⟩ := Fine.pay_true_margins G a B D (by positivity) (by positivity) feas near raw
    (by simpa using tight) (by simpa using bill)
  have ok : Nonempty (Quote G D a h) := ⟨⟨O,p,opt,p0,sup,aff,fun i j yes => ⟨yes.1,by simpa [h] using protectedRows i j yes.1 yes⟩⟩⟩
  let t := Classical.choice ok
  have tp : 0≤τ := by dsimp [τ,tolerance]; positivity
  have t1 : τ≤1 := by change 1/(1000*(n:ℝ))^12≤1; rw [←hn]; exact div_le_self (by norm_num) (one_le_pow₀ N1)
  have hp : 0<h := by dsimp [h]; positivity
  have h1 : h≤1 := by
    have h23 : q/N^23 ≤ 1 := (div_le_self q0.le (one_le_pow₀ N1)).trans q1
    exact (div_le_self (by positivity) n1).trans (by linarith)
  simp only [execute,dif_pos ok]
  apply (Stage.pay_checked v bank ledger bp r t.price G D a t.match' t.optimal.1 t.support tp t1 hp h1 t.positive t.affordable t.margin).bind (n:=0)
  intro out checked; exact .ret ⟨t,out,rfl,checked⟩

end
end Cake.NearCubic.FineRetire
