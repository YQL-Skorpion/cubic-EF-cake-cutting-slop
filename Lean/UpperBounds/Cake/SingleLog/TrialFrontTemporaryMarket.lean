import Cake.SingleLog.PaidMarket
import Cake.SingleLog.TrialFrontCalibrationRun

/-! Install a quiet temporary payment as a real market. Its fixed pieces
restore the paid, shaved slots, and its bank restores all calibration
coupons together with the original reserve. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Slots NearCubic.Stage NearCubic.Parking
open NearCubic.TrialAudit NearCubic.Calibration TrialFront Finset Classical
noncomputable section
variable {n : ℕ}

def temporaryPlacement (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (L : Bool → Layer s.k) (recipient : Fin s.k) (t : Bool)
    (p : Paid s.k (requestCount s.k)) : Market.Placement s where
  grants j := (paidGrant (supplyBank s pos) ls (temporaryData D L) recipient t p j).map (fromRowUnits (bankUnits s pos))
  reserve := (temporaryBank D L).map (fromRowUnits (bankUnits s pos))

theorem temporary_market (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (old : Recorded v s) (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (p : StockResult s.k (Fin (slotCount s))) (sup : SupplyFacts s pos v (ss,.planned p))
    (D : ParkingData s.k) (recipient r : Fin s.k)
    (started : Started (supplyBank s pos) ss p s.fixedAmount recipient D)
    (ledger : PhysicalReady D ((bankUnits s pos).local s.buyer v))
    (b : Fin s.k → ℝ) (L : Bool → Layer s.k)
    (valid : ∀ t, ValidLayer ((bankUnits s pos).local s.buyer v) (calibrationParents D t) r b (L t))
    (t : Bool) (report : Paid s.k (requestCount s.k))
    (atRest : Retained (temporaryData D L) ((bankUnits s pos).local s.buyer v) t r report) :
    PaidFacts s v (temporaryPlacement s pos ss D L recipient t report) report.values := by
  let z := temporaryPlacement s pos ss D L recipient t report
  let u := bankUnits s pos
  let prof := u.local s.buyer v
  let C := supplyBank s pos
  let T := temporaryData D L
  let g := paidGrant C ss T recipient t report
  have bankSound := supply_sound s pos v old
  have mint := indexed_mint prof C bankSound sup.1 sup.2.1
  have gSound (j) : Sound prof (g j) := by
    intro c h
    rcases List.mem_append.mp h with res|pieces
    · split at res
      · exact mint.2.1 c res
      · contradiction
    · obtain ⟨P,hp,m⟩ := List.mem_flatten.mp pieces
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hp
      exact atRest.sound _ c m
  have grants (j) : Sound (s.localValues v) (z.grants j) :=
    fromRowUnits_sound u (s.localValues v) (g j) (gSound j)
  have couponSound (side) : Sound prof (coupons L side) := by
    intro c h
    obtain ⟨piece,pieceMem,mc⟩ := List.mem_flatten.mp h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp pieceMem
    exact ((valid side).charts j).1 c mc
  have reserveG : Sound prof (temporaryBank D L) := by
    intro c h
    rcases List.mem_append.mp h with complete|second
    · rcases List.mem_append.mp complete with origin|first
      · exact ledger.reserveSound c origin
      · exact couponSound false c first
    · exact couponSound true c second
  have flow (A : Type) [AddCommMonoid A] (w : Content A) : z.Flow w := by
    have combine := temporary_retained_conservation prof D L valid t report atRest A w
    have original : (∑ j,∑ a : Fin 1000,w.cells (D.stock (a,j)))+w.cells (residue C ss)=w.cells C := by
      obtain ⟨e,_,rfl⟩ := started.names
      exact mintData_conserves prof C bankSound ss sup.1 sup.2.1 e w
    have gj (j) : w.cells (z.grants j) = (if j=recipient then w.cells (residue C ss) else 0) +
        ∑ a : Fin 1000,w.cells (after T t report.cuts (a,j)) :=
      (fromRowUnits_content w u (g j)).trans (grant_content C ss T recipient t report j w)
    change (∑ j,w.cells (z.grants j)) + w.cells ((temporaryBank D L).map (fromRowUnits u))=w.cells s.bank
    simp only [gj,sum_add_distrib,fromRowUnits_content,Finset.sum_ite_eq',mem_univ,if_true]
    rw [←inRowUnits_content w u s.bank]
    change w.cells (residue C ss)+(∑ j, ∑ a, w.cells (after T t report.cuts (a,j)))+w.cells (temporaryBank D L)=w.cells C
    have regroup (a b c : A) : a+b+c=(b+c)+a := by ac_rfl
    rw [regroup,combine,original]
  refine ⟨⟨z.fixed_sound v old.fixedSound grants,fromRowUnits_sound u (s.localValues v) _ reserveG,
    fun x => (z.sheet _ (flow ℕ (atPoint x))).trans_le (old.disjoint x)⟩,flow,?_⟩
  refine fun (i j : Fin s.k) => ?_
  have base : T.base i j=s.fixedAmount i j+if j=recipient then total i (residue C ss) else 0 := by
    obtain ⟨e,_,eq⟩ := started.names
    exact congrArg (fun d : ParkingData s.k => d.base i j) eq
  change total i (s.fixed j++(g j).map (fromRowUnits u))=_
  rw [show total i (s.fixed j++(g j).map (fromRowUnits u))=total i (s.fixed j)+total i ((g j).map (fromRowUnits u)) by simp [total],
    fromRowUnits_total,grant_total C ss T recipient t report i j,atRest.value,base]
  exact restore_sum (pos i).ne'

end
end Cake.SingleLog.Markets
