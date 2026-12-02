import Cake.SingleLog.SimultaneousReturn
import Cake.SingleLog.MarketTrials

/-! The quiet comparable return takes its two layers, paid matching,
reserve and geometric conservation straight from the delivered trial report.
This version runs in the bank units used for the trials. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.TrialAudit NearCubic.Parking
open NearCubic.Matching NearCubic.Dialogue NearCubic.Certificates
open TrialFront Preparation Finset Classical
noncomputable section
variable {n b : ℕ}

def mintRemainder (s : Market n) (pos : PositiveBank s) (ls : List (Slice s.k)) (j : Fin s.k) :=
  if j=firstBuyer s then residue (supplyBank s pos) ls else []

def comparableAfterAudit (s : Market n) (pos : PositiveBank s) (ls : List (Slice s.k))
    (D : ParkingData s.k) (p : paidReports s) (b : ℕ) (ρ : ℝ) : StageProgram s :=
  comparableReturn s D false (p false) (mintRemainder s pos ls) b (firstBuyer s) ρ

theorem comparableAfterAudit_checked (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) (ls : List (Slice s.k)) (x : ℝ) (reading : Fin s.k → ℝ)
    (plan : PrivatePlan (Fin (slotCount s))) (coarse : plan.fine=false)
    (D : ParkingData s.k) (p : paidReports s) (audit : PaidInput s v pos ls (.measured x reading plan) D p)
    (small : ∀ i j, s.graph i j → (p false).values i j ≤ (p false).values i ((p false).assignment i)+
      (8*(1000*s.k:ℝ)*((1000*(s.k:ℝ))^25*coarseRate (1000*s.k)))*total i D.reserve)
    (f : Program n) (level : 3179≤b) {ρ : ℝ} (ratio : 5/6≤ρ) {fee : ℕ}
    (large : 512*DivisionData.factor (b:=b)≤fee) {o q}
    (path : Completes v (comparableAfterAudit s pos ls D p b ρ) o q) :
    Checks b f v ρ 2 fee (ordinary s) o q := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  let C := supplyBank s pos
  let who := firstBuyer s
  have units : bankUnits s pos = actualUnits s.k := by
    unfold bankUnits actualUnits
    congr 1
    exact funext unit
  have w : (bankUnits s pos).local s.buyer v = s.localValues v := units ▸ actual_values s v
  let old := (eligible_of_pending audit.original.pending).recorded
  have ledger := supply_sound s pos v old
  rw [w] at ledger
  have mint := audit.minted
  unfold SupplyFacts at mint
  rw [w] at mint
  have eqp := audit.equipped
  have reports := audit.reports false
  rw [w] at eqp reports
  have indexed := indexed_mint (s.localValues v) C ledger mint.1 mint.2.1
  have restSound (j) : Sound (s.localValues v) (mintRemainder s pos ls j) := by
    unfold mintRemainder
    split
    · exact indexed.2.1
    · exact fun c h => by cases h
  have starts := audit.started
  have residueBase (i j : Fin s.k) : D.base i j = total i (s.fixed j)+total i (mintRemainder s pos ls j) := by
    obtain ⟨e,_,eq⟩ := starts.names
    have orig : D.base i j = s.fixedAmount i j + if j=who then total i (residue C ls) else 0 :=
      congrArg (fun d : ParkingData s.k => d.base i j) eq
    rw [orig,Market.fixedAmount,unit,div_one]
    congr 1
    change (if j=who then total i (residue C ls) else 0) = total i (if j=who then residue C ls else [])
    by_cases same : j=who <;> simp [same,total]
  have cover (x : ℝ) : (∑ j,(atPoint x).cells (mintRemainder s pos ls j))+
      (∑ j,∑ a : Fin 1000,(atPoint x).cells (D.stock (a,j))) = (atPoint x).cells s.bank := by
    obtain ⟨e,_,eq⟩ := starts.names
    have h := mintData_conserves (s.localValues v) C ledger ls mint.1 mint.2.1 e (atPoint x)
    have selected (j : Fin s.k) : (atPoint x).cells (mintRemainder s pos ls j) =
        if j=who then (atPoint x).cells (residue C ls) else 0 := by
      unfold mintRemainder
      change (atPoint x).cells (if j=who then residue C ls else []) = _
      by_cases same : j=who <;> simp only [same,if_true,if_false,Content.cells_nil]
    rw [eq]
    simp only [selected,sum_ite_eq',mem_univ,if_true]
    change (atPoint x).cells (residue C ls) + _ = _
    exact (add_comm _ _).trans (h.trans (inRowUnits_content (atPoint x) (bankUnits s pos) s.bank))
  have read := mint.2.2.2.2
  have mass (i) : total i D.reserve = reading i := by
    obtain ⟨e,_,eq⟩ := starts.names
    have cut := first_prefix (s.localValues v) C ledger mint.1 mint.2.1 x reading read.2.1.le read.2.2.1
    have prev := first_prefix_value (s.localValues v) C mint.1 mint.2.1 x read.2.1.le i
    rw [eq]
    exact (cut.2.2.2 i).1.trans (prev.symm.trans (read.2.2.1 i).symm)
  have rows := comparable_rows (s.localValues v) C ledger ls x reading plan coarse _ _ _ mint
    s.fixedAmount who D starts
  have actualRows : ComparableRows D (fun i => total i D.reserve) (coarseRate (1000*s.k)) (fineRate (1000*s.k)) := by
    rw [funext mass]
    simpa only [slotScale,Nat.cast_mul,Nat.cast_ofNat] using rows
  exact comparableReturn_checked s v D false (p false) (mintRemainder s pos ls) who f old eqp.physical
    reports.2 restSound residueBase cover audit.many level ratio audit.original.elementary
    reports.1.2.eligible actualRows small large path

end
end Cake.SingleLog.Markets
