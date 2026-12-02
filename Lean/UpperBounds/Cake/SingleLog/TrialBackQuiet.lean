import Cake.SingleLog.TrialBack
import Cake.NearCubic.Fine
import Cake.NearCubic.StageRetire

/-! What the no-withdrawal decision proves in the exact and calibrated
fine cases. All supporting credits below are computed for the real, paid
layout in the units of the still-unspent bank. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Matching Stage TrialAudit TrialList CrossRead Exchange Certificates
open Finset Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

/-- At zero original bank every small-branch row already has an actual
open favorite. No division or further withdrawal is needed. -/
theorem exact_quiet (p : Paid n m) (z : Readings n) (G : Fin n → Fin n → Prop)
    {N t : ℝ} (N0 : 0≤N) (small : ∀ i, D z i≤t*0)
    (short : ∀ i j, G i j → p.values i j ≤ p.values i (p.assignment i)+8*N*D z i) :
    NearFavorite G p.values p.assignment 0 := by
  intro i j h
  have zero : D z i = 0 := le_antisymm (by simpa using small i) (abs_nonneg _)
  simpa [zero] using short i j h

/-- Turning the small branch into a fine-case price quote uses only the
audited margin disjunction, the true paid ledger, and the nominal scatter
count in trials that reached scatter. The quote is on the open graph of
the real paid market. -/
theorem fine_quiet_terms {k : ℕ} (s : Market k) [NeZero s.k]
    (p : Bool → Paid s.k m) (audit : Audited s.k) (z : Readings s.k)
    (nom : Bool → Fin s.k → Fin s.k → ℝ) (u : Bool → ℝ)
    (r : Bool) {N q : ℝ} (hk : 2≤(s.k:ℝ)) (hn : N=1000*(s.k:ℝ))
    (qp : 0<q) (q1 : q≤1)
    (bankPositive : ∀ i, 0<total i s.bank) (ledger : ∀ i j, (p r).values i j=total i (s.fixed j))
    (feasible : Feasible s.graph (p r).assignment)
    (small : ∀ i, D z i≤(q/N^35)*total i s.bank)
    (short : ∀ i j, s.graph i j → (p r).values i j ≤ (p r).values i ((p r).assignment i)+8*N*D z i)
    (marks : (∃ i, (q/N^35)*total i s.bank < D z i) ∨ (∀ a, audit.first a=none) ∧ ∀ a i j,
      s.graph i j → Stage.marked s.graph (nom a) (p a).assignment (u a) i j →
      (q/N^23)*total i s.bank ≤ (p a).values i ((p a).assignment i)-(p a).values i j)
    (scatter : audit.first r=none → s.count ≤
      6*(univ.filter (Broken s.graph (nom r) (p r).assignment (u r))).card) :
    let mark := Stage.marked s.graph (nom r) (p r).assignment (u r)
    let h := (q/N^23/2)/(s.k:ℝ)
    0 < h ∧ h≤1 ∧
    (6*Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬mark i j)) + s.count ≤ 6*s.count) ∧
    ∃ (M : Equiv.Perm (Fin s.k)) (price : Fin s.k → ℝ),
      Optimal s.graph s.fixedAmount M ∧ (∀ j, 0≤price j) ∧ Supports s.graph s.fixedAmount M price ∧
      (∑ j,price j)≤1/4 ∧ ∀ i j, mark i j → s.graph i j ∧ h≤slack s.fixedAmount M price i j := by
  intro mark h
  have k1 : 1≤(s.k:ℝ) := by linarith
  have N1 : 1≤N := by linarith
  have N0 : 0<N := by linarith
  obtain ⟨noFirst,passed⟩ := marks.resolve_left (fun ⟨i,hi⟩ => (small i).not_gt hi)
  have near : NearFavorite s.graph s.fixedAmount (p r).assignment (8*N*(q/N^35)) := by
    intro i j edge
    have bound := mul_le_mul_of_nonneg_left (small i) (show 0≤8*N by positivity)
    have shortfall := short i j edge
    rw [ledger,ledger] at shortfall
    unfold Market.fixedAmount
    apply (div_le_iff₀ (bankPositive i)).mpr
    rw [add_mul,div_mul_cancel₀ _ (bankPositive i).ne']
    linarith
  have raw (i j) (yes : mark i j) : q/N^23 ≤ s.fixedAmount i ((p r).assignment i)-s.fixedAmount i j := by
    have gap := passed r i j yes.1 yes
    rw [ledger,ledger] at gap
    unfold Market.fixedAmount
    rw [←sub_div]
    exact (le_div_iff₀ (bankPositive i)).mpr gap
  have ⟨tight,bill⟩ := Fine.final_amounts hk hn qp q1
  have ⟨M,price,opt,p0,sup,aff,sl⟩ := Fine.pay_true_margins s.graph s.fixedAmount (p r).assignment mark
    (by positivity) (by positivity) feasible near raw (by simpa using tight) (by simpa using bill)
  have cap : q/N^23 ≤ 1 := (div_le_self qp.le (one_le_pow₀ N1)).trans q1
  refine ⟨by dsimp [h]; positivity, (div_le_self (by positivity) k1).trans (by linarith),
    remaining_count s.graph (nom r) (p r).assignment (u r) 6 (scatter (noFirst r)),
    M,price,opt,p0,sup,aff,?_⟩
  intro i j yes
  exact ⟨yes.1,by simpa [h] using sl i j yes.1 yes⟩

end
end Cake.SingleLog.TrialBack
