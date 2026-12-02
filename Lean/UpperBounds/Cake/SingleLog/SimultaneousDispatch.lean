import Cake.SingleLog.SimultaneousPayment
import Cake.SingleLog.MarketPrefix
import Cake.SingleLog.MarketChart

/-! When a clean payment breaks elementary connectivity, carry its protected
comparisons through the ensuing component division. Both operations belong
to the same stage. On failure restart directly on the measured payment chart. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Dialogue NearCubic.Recursion
open NearCubic.Certificates NearCubic.Matching Preparation Finset Classical
noncomputable section
variable {n b : ℕ}

/-- Lift any checked outcome through a same-population change of market whose
valid completions stay valid and whose graph potential can only drop. -/
theorem lift_market_step (s t : Market n) (f : Program n) (v : Fin n → Valuation)
    (pop : t.k=s.k) (count : GraphPotential.potential t ≤ GraphPotential.potential s)
    (safe : ∀ X, Market.Correct v t X → Market.Correct v s X)
    {ρ : ℝ} (pos : 0≤ρ) {base fee q : ℕ} {out}
    (run : Checks b f v ρ base fee (ordinary t) out q) :
    Checks b f v ρ base fee (ordinary s) out q := by
  cases out with
  | done X =>
    obtain ⟨ok,k,c,_,paid⟩ := run
    change q ≤ base*t.k^2 at paid
    exact ⟨safe _ ok,s.positive,(show 0 < GraphPotential.potential t from c).trans_le count,rfl,by rw [pop] at paid; exact paid⟩
  | retire z =>
    obtain ⟨ok,lift,c,d,k,drop,_,paid⟩ := run
    change z.market.k=t.k at k
    change (GraphPotential.potential z.market:ℝ) ≤ ρ*(GraphPotential.potential t:ℝ) at drop
    change q≤base*t.k^2 at paid
    exact ⟨ok,fun X h => safe _ (lift X h),(show 0<GraphPotential.potential t from c).trans_le count,
      d,k.trans pop,drop.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast count) pos),rfl,by rw [pop] at paid; exact paid⟩
  | split m z join =>
    obtain ⟨ok,lift,two,live,certs,k,cap,_,paid⟩ := run
    change (∑ j,(z j).market.k)=t.k at k
    change (∏ j,GraphPotential.potential (z j).market)≤GraphPotential.potential t at cap
    change q≤base*t.k^2+fee*logFactor t.k*(decrease t.k (fun j => (z j).market.k)+∑ j,(z j).debt) at paid
    exact ⟨ok,fun xs h => safe _ (lift xs h),two,live,certs,k.trans pop,cap.trans count,Nat.zero_le _,by rw [pop] at paid; exact paid⟩

def settle (s : Market n) [NeZero s.k] (b : ℕ) (D : Fin s.k → Fin s.k → Prop) (r : Fin s.k)
    {h : ℝ} (quote : FineRetire.Quote s.graph D s.fixedAmount h) : StageProgram s :=
  (named s (pay s.bank r quote.price (Stage.tolerance s.k) h)).bind fun out =>
    match out.2 with
    | none =>
      let next := s.afterPay out.1 D quote.match'
      if Elementary next.graph then .ret (.retire (ordinary next))
      else useWhole next none b (Finset (Fin s.k))
    | some w => useChart s b (paymentCells out.1 w.2) Bool

/-- The old ledger can already have been provisionally parked. Only the old
graph must be elementary to apply the certificate-ratio bound to a clean
elementary successor. The measured branches need no old near-favorite bound. -/
theorem settle_checked (s : Market n) [NeZero s.k] (D : Fin s.k → Fin s.k → Prop)
    (r : Fin s.k) {h : ℝ} (quote : FineRetire.Quote s.graph D s.fixedAmount h)
    (f : Program n) (v : Fin n → Valuation) (records : Recorded v s)
    (positive : ∀ i,0<total i s.bank) (elem : Elementary s.graph)
    (level : 5≤b) (hp : 0<h) (h1 : h≤1)
    (fine : ((1000*(s.k:ℝ))^b)⁻¹ ≤ payMargin s.k h)
    {ρ : ℝ} (rho0 : 0≤ρ)
    (drop : (Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬D i j)) : ℝ) ≤ ρ*s.count)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee)
    {out q} (path : Completes v (settle s b D r quote) out q) :
    Checks b f v ρ 2 fee (ordinary s) out q := by
  obtain ⟨⟨grants,w⟩,ask,rest,queried,tail,rfl⟩ := (Completes.bind_iff _).mp path
  have result := payment_result v records positive r D hp h1 quote
  obtain ⟨ok,billed⟩ := (named_path s v _ queried).checked result
  let next := s.afterPay grants D quote.match'
  have work : ask≤2*s.k^2 := billed.trans (by have := s.positive; nlinarith [Nat.mul_le_mul_left s.k this])
  change Checks b f v ρ (2+0) fee (ordinary s) out (ask+rest)
  apply checks_prepend (ordinary s) f v work
  cases w with
  | none =>
    obtain ⟨eligible,bank,lift⟩ := ok
    change Completes v (if Elementary next.graph then .ret (.retire (ordinary next))
      else useWhole next none b (Finset (Fin s.k))) out rest at tail
    split at tail
    · rename_i connected
      cases tail
      have paid : (GraphPotential.potential next:ℝ)≤ρ*(GraphPotential.potential s:ℝ) := by
        rw [GraphPotential.elementary connected,GraphPotential.elementary elem]
        exact drop
      exact ⟨ordinary_ready eligible,lift,GraphPotential.positive quote.match' quote.optimal.1,
        GraphPotential.positive _ eligible.feasible,rfl,paid,rfl,Nat.zero_le _⟩
    · rename_i disconnected
      have ticket := component_ticket level eligible bank disconnected
      have stage := useWhole_checked next none ticket f v eligible (ρ:=ρ) (base:=0) large tail
      apply lift_market_step s next f v rfl _ lift rho0 stage
      exact GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ edge => edge.1)
  | some wit =>
    obtain ⟨⟨seed⟩,sounds,tiles⟩ := ok
    let part := paymentCells grants wit.2
    have measured (i : Fin s.k) : (∑ c,total i (part c)) = total i s.bank := by
      have eq := tiles ℝ (byValue (s.localValues v i))
      simpa only [fun c => cells_actual (sounds c) i,cells_actual records.bankSound i] using eq
    let P : ChartPlan s b part Bool := ⟨positive,measured,quote.match',quote.optimal.1,
      payMargin s.k h,fine,seed⟩
    exact useChart_checked s part ⟨P⟩ f v records sounds (fun x => tiles ℕ (atPoint x)) large tail

end
end Cake.SingleLog.Markets
