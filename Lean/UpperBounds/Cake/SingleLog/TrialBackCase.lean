import Cake.SingleLog.TrialBack
import Cake.SingleLog.TrialBackVenue

/-! From the literal funded verdict of the cross-reading dialogue to one
checked stage on the original market, including arbitrary placements in the
two paid trials and relabeling by the retained assignment. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Stage TrialAudit TrialList Invoices CrossRead FundedTrial
open Cake.SingleLog Cake.SingleLog.TrialFront Cake.SingleLog.Markets Cake.SingleLog.OrdinaryExchange
open Cake.SingleLog.Preparation Dialogue Certificates Classical Finset
noncomputable section
variable {n m b : ℕ}

theorem funded_with_reserve (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (old : Recorded v s)
    (D : ParkingData s.k) (p : Bool → Paid s.k m) (audit : Audited s.k)
    (C : Stock s.k) (cs : Sound (s.localValues v) C) (residue : Fin s.k → Stock s.k) (r home : Fin s.k) (testUnit : Fin s.k → ℝ)
    (z : Readings s.k) (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k))
    {t d e : ℝ} (data : PhysicalReady D (s.localValues v)) (elem : Elementary s.graph)
    (kept : Retained D (s.localValues v) win.retained r (p win.retained))
    (feasible : Matching.Feasible s.graph (p win.retained).assignment)
    (soundRes : ∀ j, Sound (s.localValues v) (residue j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (residue j))
    (minted : ∀ y, let c := atPoint y
      (∑ j,c.cells (residue j))+(∑ j,∑ a : Fin 1000,c.cells (after D win.retained (p win.retained).cuts (a,j)))+c.cells C=c.cells s.bank)
    (sameSource : sourceSlots D win.retained (p win.retained) r =
      (p (booked audit win.witness).trial).stock)
    (observed : DecisionSpec (s.localValues v) p audit (fun j => D.stock (withdrawalLayer D,j))
      r home s.graph (fun i => total i C) testUnit (1000*(s.k:ℝ)) d t e
      (fun a => slotOwner r (p a).assignment) z (.funded win out))
    {exp : ℕ} (rate : ((1000*(s.k:ℝ))^exp)⁻¹≤t) (tiny : t≤1)
    (prec : exp+17≤b) (splitPrec : 100≤b) (prog : Program n)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee) :
    let O := (p win.retained).assignment
    let pair := booked audit win.witness
    let x := (retainedVenue s D (p win.retained) residue r home win pair out (observer audit win.witness) t).withReserve C
    ∀ {o q}, Completes v (x.stage b) o q → Checks b prog v (1/2) 2 fee (ordinary s) o q := by
  intro O pair x o q path
  obtain ⟨fin,swapped,completed⟩ := observed
  have realSwap : Transferred (s.localValues v) (sourceSlots D win.retained (p win.retained) r) r
      (observer audit win.witness) pair.left pair.right out := sameSource ▸ swapped
  have located := venue_with_reserve s v D (p win.retained) residue r home win pair out
    (observer audit win.witness) t C old data cs kept soundRes base minted fin.cuts realSwap
  have bankEq : x.bankValue=Deposit (fun i => total i C) win := bank_reindex _ win O
  apply present_checks s O s.bank (fun _ => rfl) none
  apply x.stage_checked v located _ (bankEq ▸ fin.positive) feasible
    (elementary_reindex (.refl _) O s.graph elem) rate tiny prec splitPrec prog large path
  change Finish (s.localValues v) (fun i j => (p win.retained).values i (O j))
    (fun i j => total i (D.stock (withdrawalLayer D,O j))) (fun i j => total i (win.crop (O j)).left)
    (fun i => total i C) x.bankValue win.pivot (O.symm home) (fun i j => s.graph i (O j))
    (slotOwner r O) (sourceSlots D win.retained (p win.retained) r) pair out (1000*(s.k:ℝ)) t
  rw [bankEq,sameSource]
  exact completed

theorem funded_case (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (old : Recorded v s)
    (D : ParkingData s.k) (p : Bool → Paid s.k m) (audit : Audited s.k)
    (residue : Fin s.k → Stock s.k) (r home : Fin s.k) (testUnit : Fin s.k → ℝ)
    (z : Readings s.k) (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k))
    {t d e : ℝ} (data : PhysicalReady D (s.localValues v)) (elem : Elementary s.graph)
    (kept : Retained D (s.localValues v) win.retained r (p win.retained))
    (feasible : Matching.Feasible s.graph (p win.retained).assignment)
    (soundRes : ∀ j, Sound (s.localValues v) (residue j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (residue j))
    (minted : ∀ y, let c := atPoint y
      (∑ j,c.cells (residue j))+(∑ j,∑ a : Fin 1000,c.cells (D.stock (a,j)))=c.cells s.bank)
    (sameSource : sourceSlots D win.retained (p win.retained) r =
      (p (booked audit win.witness).trial).stock)
    (observed : DecisionSpec (s.localValues v) p audit (fun j => D.stock (withdrawalLayer D,j))
      r home s.graph (fun i => total i D.reserve) testUnit (1000*(s.k:ℝ)) d t e
      (fun a => slotOwner r (p a).assignment) z (.funded win out))
    {exp : ℕ} (rate : ((1000*(s.k:ℝ))^exp)⁻¹≤t) (tiny : t≤1)
    (prec : exp+17≤b) (splitPrec : 100≤b) (prog : Program n)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee) :
    let O := (p win.retained).assignment
    let pair := booked audit win.witness
    let x := retainedVenue s D (p win.retained) residue r home win pair out (observer audit win.witness) t
    ∀ {o q}, Completes v (x.stage b) o q → Checks b prog v (1/2) 2 fee (ordinary s) o q := by
  intro O pair x o q path
  obtain ⟨fin,swapped,completed⟩ := observed
  have realSwap : Transferred (s.localValues v) (sourceSlots D win.retained (p win.retained) r) r
      (observer audit win.witness) pair.left pair.right out := sameSource ▸ swapped
  have located := venue_from_retained s v D (p win.retained) residue r home win pair out
    (observer audit win.witness) t old data kept soundRes base minted fin.cuts realSwap
  have bankEq : x.bankValue=Deposit (fun i => total i D.reserve) win := bank_reindex _ win O
  apply present_checks s O s.bank (fun _ => rfl) none
  apply x.stage_checked v located _ (bankEq ▸ fin.positive) feasible
    (elementary_reindex (.refl _) O s.graph elem) rate tiny prec splitPrec prog large path
  change Finish (s.localValues v) (fun i j => (p win.retained).values i (O j))
    (fun i j => total i (D.stock (withdrawalLayer D,O j))) (fun i j => total i (win.crop (O j)).left)
    (fun i => total i D.reserve) x.bankValue win.pivot (O.symm home) (fun i j => s.graph i (O j))
    (slotOwner r O) (sourceSlots D win.retained (p win.retained) r) pair out (1000*(s.k:ℝ)) t
  rw [bankEq,sameSource]
  exact completed

end
end Cake.SingleLog.TrialBack
