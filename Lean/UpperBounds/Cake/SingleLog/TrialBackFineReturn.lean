import Cake.SingleLog.TrialBackQuiet
import Cake.SingleLog.SimultaneousDispatch

/-! The small-discrepancy fine trial feeds an actual recursive stage. The
payment grant, the residual graph, and all charts for a failed inspection
come from its measured transaction. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Matching Stage TrialAudit TrialList CrossRead Exchange Certificates
open Cake.SingleLog.Markets Cake.NearCubic.Dialogue Cake.NearCubic.Recursion Classical Finset
noncomputable section
variable {n m b : ℕ}

def fineMargin (k : ℕ) : ℝ :=
  let N : ℝ := 1000*k
  ((1/N^3000)/N^23/2)/(k:ℝ)

theorem fine_rate_floor {k : ℕ} (pos : 0<k) : ((1000*(k:ℝ))^3024)⁻¹ ≤ fineMargin k := by
  let N : ℝ := 1000*k
  have k0 : 0<(k:ℝ) := by exact_mod_cast pos
  have N0 : 0<N := by dsimp [N]; positivity
  calc ((1000*(k:ℝ))^3024)⁻¹ = (1/N^3000/N^23)/N := by
        change (N^3024)⁻¹ = _
        rw [show (3024:ℕ)=3000+23+1 by decide,pow_add,pow_add]
        ring
       _ ≤ (1/N^3000/N^23)/(2*(k:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by dsimp [N]; linarith)
       _ = fineMargin k := by dsimp [fineMargin,N]; ring

/-- Public selection of the real-payments quote. The no-quote branch is
unreachable for the two audited fine trials. -/
def fineStage (s : Market n) [NeZero s.k] (D : Fin s.k → Fin s.k → Prop) (b : ℕ) (r : Fin s.k) : StageProgram s :=
  if q : Nonempty (FineRetire.Quote s.graph D s.fixedAmount (fineMargin s.k)) then
    settle s b D r (Classical.choice q)
  else .ret (.retire (ordinary s))

theorem fineStage_checked (s : Market n) [NeZero s.k]
    (p : Bool → Paid s.k m) (audit : Audited s.k) (z : Readings s.k)
    (nom : Bool → Fin s.k → Fin s.k → ℝ) (u : Bool → ℝ) (trial : Bool)
    (hk : 2≤(s.k:ℝ)) (reference : Fin s.k) (f : Program n) (v : Fin n → Valuation)
    (records : Recorded v s) (elem : Elementary s.graph)
    (bankPositive : ∀ i, 0<total i s.bank) (ledger : ∀ i j, (p trial).values i j=total i (s.fixed j))
    (feasible : Feasible s.graph (p trial).assignment)
    (prec : 3038≤b) {fee : ℕ} (large : 512*Cake.SingleLog.Preparation.DivisionData.factor (b:=b) ≤ fee) :
    let N : ℝ := 1000*s.k
    let q := 1/N^3000
    let D := Stage.marked s.graph (nom trial) (p trial).assignment (u trial)
    (∀ i, CrossRead.D z i≤(q/N^35)*total i s.bank) →
    (∀ i j, s.graph i j → (p trial).values i j ≤ (p trial).values i ((p trial).assignment i)+8*N*CrossRead.D z i) →
    ((∃ i, (q/N^35)*total i s.bank < CrossRead.D z i) ∨ (∀ a, audit.first a=none) ∧ ∀ a i j,
      s.graph i j → Stage.marked s.graph (nom a) (p a).assignment (u a) i j →
      (q/N^23)*total i s.bank ≤ (p a).values i ((p a).assignment i)-(p a).values i j) →
    (audit.first trial=none → s.count ≤
      6*(univ.filter (Broken s.graph (nom trial) (p trial).assignment (u trial))).card) →
    ∀ {out queries}, Completes v (fineStage s D b reference) out queries →
      Checks b f v (5/6) 2 fee (ordinary s) out queries := by
  intro N q D small gaps fees hits out queries path
  have N1 : 1≤N := by dsimp [N]; linarith
  have qp : 0<q := by dsimp [q,N]; positivity
  have q1 : q≤1 := (div_le_one (by dsimp [N]; positivity)).mpr (one_le_pow₀ N1)
  obtain ⟨pos,cap,count,M,prices,opt,p0,support,bill,marks⟩ :=
    fine_quiet_terms s p audit z nom u trial hk rfl qp q1 bankPositive ledger feasible small gaps fees hits
  have existsQuote : Nonempty (FineRetire.Quote s.graph D s.fixedAmount (fineMargin s.k)) :=
    ⟨⟨M,prices,opt,p0,support,bill,marks⟩⟩
  rw [fineStage,dif_pos existsQuote] at path
  apply settle_checked s D reference (Classical.choice existsQuote) f v records bankPositive elem (by omega) pos cap
      (payMargin_lower s.positive (fine_rate_floor s.positive) prec) (by norm_num) _ large path
  have realCount : 6*(Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬D i j)):ℝ)+s.count≤6*s.count := by
    exact_mod_cast count
  linarith

end
end Cake.SingleLog.TrialBack
