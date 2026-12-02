import Cake.SingleLog.TrialFrontStart

/-! The executable front of a non-alarm stage: recover the minted parents
and use them for both ordinary trials without any further input certificate. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots
open Cake.NearCubic.Stage Cake.NearCubic.Matching Cake.NearCubic.TrialAudit
open Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]
abbrev requestCount (n : ℕ) := Fintype.card (Request (Address n) n 1)
abbrev Outcome (n : ℕ) := ParkingData n × Verdict n (requestCount n) (Bool → Paid n (requestCount n))

def run (C : Parent n) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (G : Fin n → Fin n → Prop) (old : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n))
    (recipient r : Fin n) : Dialogue (Fin n) (Option (Outcome n)) :=
  match startData C ss plan old recipient with
  | none => .ret none
  | some D =>
    (both (fun t => arrangement D t G B r) G B r (1/scale n)).bind fun result => .ret (some (D,result))

def Result (v : Fin n → Valuation) (C : Parent n) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (G : Fin n → Fin n → Prop) (old : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n))
    (recipient r : Fin n) : Option (Outcome n) → Prop
  | none => False
  | some (D,out) =>
    Started C ss plan old recipient D ∧ Equipped v D G B ∧
    match out with
    | .difference t i a pos => Difference (arrangement D t G B r) v r (1/scale n) i a pos
    | .malformed => False
    | .pass p => ∀ t, OnePaid (arrangement D t G B r) v G r (1/scale n) (p t) ∧ Retained D v t r (p t)

theorem two_cost : trialCost n (requestCount n)+trialCost n (requestCount n) ≤ 4012*n^2 := by
  simp only [requestCount,requests_count,Fintype.card_prod,Fintype.card_fin,trialCost,one_mul]
  have hk := NeZero.pos n
  change n*((1000*n+n+n)*2) + n*(n+1) + (n*((1000*n+n+n)*2) + n*(n+1)) ≤ 4012*n^2
  nlinarith [Nat.mul_le_mul_left n (show 1≤n by omega)]

/-- This dialogue uses only the mint report and the old matching. It
supports either alternative placement of the same bank, covers zero
reserve cases, and checks every legal sequence of valuation replies. -/
theorem run_checked (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (unit : ∀ i, total i C=1) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (G : Fin n → Fin n → Prop) (old : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n)) (feas : Feasible G B)
    (near : NearFavorite G old B (tolerance n)) (recipient r : Fin n)
    (size : m+1=1000*n) (hk : 2≤n)
    (valid : PrepareSpec v C m (coarseRate (scale n)) (fineRate (scale n)) (mintTolerance (scale n)) n (20*n) (ss,.planned plan))
    (quiet : inspect C (scale n) (.planned plan)=none) :
    Dialogue.Checked v (Result v C ss plan G old B recipient r) (4012*n^2) (run C ss plan G old B recipient r) := by
  obtain ⟨D,selected,spec,equip⟩ := startData_checked v C ledger unit ss plan G old B near recipient size valid quiet
  unfold run
  rw [selected]
  have Npos : 0<scale n := by unfold scale; exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos n)
  have pay := both_retained D v equip.physical G B feas r _ hk (one_div_pos.mpr Npos)
    equip.small equip.reserve equip.old
  apply (pay.larger two_cost).bind (n:=0)
  intro result valid
  exact .ret ⟨spec,equip,by cases result <;> exact valid⟩

/-- For either retained arrangement the physical pieces, reserve, and mint
residue together partition the very bank supplied to the original mint. -/
theorem covers_original (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m)) (old : Fin n → Fin n → ℝ) (recipient r : Fin n)
    (D : ParkingData n) (started : Started C ss plan old recipient D)
    {F : Fin n → ℝ} (size : ss.length=m+1) (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (t : Bool) (p : Paid n (requestCount n)) (paid : Retained D v t r p)
    (A : Type) [AddCommMonoid A] (w : Content A) :
    (∑ j, ∑ a : Fin 1000, w.cells (after D t p.cuts (a,j))) + w.cells D.reserve + w.cells (residue C ss)=w.cells C := by
  rw [paid.conserved]
  obtain ⟨e,_,rfl⟩ := started.names
  exact mintData_conserves v C ledger ss size mint e w

end
end Cake.SingleLog.TrialFront
