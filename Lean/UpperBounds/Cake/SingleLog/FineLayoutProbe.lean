import Cake.SingleLog.FineLayoutPaid

/-! The numerical tests before scattering use the actual two reserved
foreground request IDs. The minted witness at each parent has zero debit,
and the selected pair has a sufficiently large separation in a real row. -/
namespace Cake.SingleLog.TrialFront.FineLayout
open Cake.NearCubic Physical Parking Slots Stage Trial TrialAudit Markets
open Finset Classical
noncomputable section
variable {n : ℕ}

structure ProbeRows {s : Market n} (D : ParkingData s.k) (p : paidReports s) (t : Bool) : Prop where
  nonnegative : ∀ i z, 0≤(p t).amounts i z
  far : ∀ j, ∃ i, coarseRate (scale s.k)*total i D.reserve ≤ |(p t).amounts i (left j)-(p t).amounts i (right j)|
  zeroLeft : ∀ j, ∃ i, (p t).amounts i (left j)=0
  zeroRight : ∀ j, ∃ i, (p t).amounts i (right j)=0

theorem probe_rows {s : Market n} [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x b plan D p} (input : PaidInput s v pos ls (.measured x b plan) D p) (fine : plan.fine=true)
    (t : Bool) : ProbeRows D p t := by
  let C := supplyBank s pos
  let w := (bankUnits s pos).local s.buyer v
  let r := firstBuyer s
  let N := scale s.k
  let m := slotCount s
  let F := 1/N
  have units := supply_unit s pos
  have ledger := supply_sound s pos v (eligible_of_pending input.original.pending).recorded
  have mint := input.minted
  have old := (input.reports t).1
  have amounts : (p t).amounts=requests (arrangement D t s.graph s.incumbent r) F :=
    congrArg (fun o : Paid s.k (requestCount s.k) => o.amounts) old.1
  have actual (i a j) : (p t).amounts i (slot a j)=F-total i (D.stock (a,j)) := by
    rw [amounts]; apply request_at
  have many : m+1=1000*s.k := by change 1000*s.k-1+1=1000*s.k; have := s.positive; omega
  have sizeN : ((m+1:ℕ):ℝ)=N := by rw [many]; simp [N,scale]
  have quota1 (i) : quota C m i=F := by rw [quota,units,sizeN]
  have planned := planned_stock w C ledger (.measured x b plan) mint
  obtain ⟨e,rules,repr⟩ := input.started.names
  have atSlot (a : Address s.k) : D.stock a=parentAt C ls (e a).val := congrArg (fun d : ParkingData s.k => d.stock a) repr
  have zero (a : Fin 1000) (j : Fin s.k) : ∃ i, (p t).amounts i (slot a j)=0 := by
    let z := e (a,j)
    have mem := slot_mem (out:=ls) (j:=z.val) (by rw [mint.1]; exact z.isLt)
    obtain ⟨i,hit⟩ := (mint.2.1.costs _ mem).2
    have free := (indexed_mint w C ledger mint.1 mint.2.1).2.2.1 i z
    unfold Slots.Slice.cost at hit
    refine ⟨i,?_⟩
    rw [actual,atSlot,←quota1 i]
    change quota C m i-total i (parentAt C ls z.val)=0
    rw [free]; linarith only [hit]
  have obs := mint.2.2.2.2
  have reserve (i) : total i D.reserve=b i := by
    have cut := first_prefix w C ledger mint.1 mint.2.1 x b obs.2.1.le obs.2.2.1
    have pre := first_prefix_value w C mint.1 mint.2.1 x obs.2.1.le i
    rw [repr]
    exact (cut.2.2.2 i).1.trans (pre.symm.trans (obs.2.2.1 i).symm)
  have separated := obs.2.2.2.1.2
  simp only [fine,if_true] at separated
  have same (i a j z) (loc : e (a,j)=Fin.succ z) :
      (p t).amounts i (slot a j)=stockValues C m ls i z := by
    rw [actual,atSlot,loc,←quota1 i]; exact (planned.2.1 i z).symm
  refine ⟨fun i z => (old.2.invoices i z).2.1 ▸ prefix_nonneg ..,?_,zero 9,zero 10⟩
  intro j
  obtain ⟨pair,mem,L,R⟩ := rules.2 j
  obtain ⟨i,_,far⟩ := (separated.2.1.1 _ mem).2
  refine ⟨i,?_⟩
  change _≤|(p t).amounts i (slot 9 j)-(p t).amounts i (slot 10 j)|
  rw [same _ _ _ _ L,same _ _ _ _ R,reserve]
  simpa only [coarseRate,slotScale,scale,Nat.cast_mul,Nat.cast_ofNat,diffs] using far

end
end Cake.SingleLog.TrialFront.FineLayout
