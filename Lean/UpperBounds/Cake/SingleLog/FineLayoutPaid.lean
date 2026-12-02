import Cake.SingleLog.MarketTrials
import Cake.SingleLog.FineLayoutTable

/-! Reordering foreground slots preserves the original minted partition.
The actually paid fine layout can therefore be restored to the old market
with the same value and pointwise coverage guarantees as an ordinary trial. -/
namespace Cake.SingleLog.TrialFront.FineLayout
open Cake.NearCubic Physical Parking Slots Stage TrialAudit Markets
open Finset Classical
noncomputable section
variable {n m : ℕ}

theorem named [NeZero n] (C : Parent n) (ls : List (Slots.Slice n)) (x : ℝ) (b : Fin n → ℝ)
    (p : PrivatePlan (Fin m)) (old : Fin n → Fin n → ℝ) (r : Fin n) (D : ParkingData n)
    (started : Started C ls (.measured x b p) old r D) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) :
    ∃ e : Address n ≃ Fin (m+1), data D π bits=mintData C ls e (reserveCut C ls (.measured x b p)) old r := by
  have safe := anchor_safe started
  obtain ⟨e,_,rfl⟩ := started.names
  refine ⟨(park π bits).trans e,?_⟩
  have kept : park π bits (e.symm 0)=e.symm 0 := park_other _ _ _ safe.1 safe.2
  have inv : (park π bits).symm (e.symm 0)=e.symm 0 := by
    apply (park π bits).injective
    rw [Equiv.apply_symm_apply,kept]
  unfold data mintData
  simp only [Equiv.trans_apply,Equiv.symm_trans_apply,inv]

theorem paid {s : Market n} [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x b plan D p} (input : PaidInput s v pos ls (.measured x b plan) D p)
    (t : Bool) (π : Equiv.Perm (Fin s.k)) (bits : Fin s.k → Bool) (out : Paid s.k (requestCount s.k))
    (valid : Retained (data D π bits) ((bankUnits s pos).local s.buyer v) t (firstBuyer s) out) :
    PaidFacts s v (paidPlacement s pos ls (data D π bits) (firstBuyer s) t out) out.values :=
  paid_market_named s v (eligible_of_pending input.original.pending).recorded pos ls _ input.minted
    (data D π bits) (firstBuyer s) (firstBuyer s) (named _ _ _ _ _ _ _ D input.started π bits)
    (physical D π bits _ input.equipped.physical (anchor_safe input.started)) t out valid

end
end Cake.SingleLog.TrialFront.FineLayout
