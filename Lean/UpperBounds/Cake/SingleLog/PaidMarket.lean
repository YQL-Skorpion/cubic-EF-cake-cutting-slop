import Cake.SingleLog.MarketSupply
import Cake.SingleLog.TrialFrontRun
import Cake.NearCubic.StageFundedMarket
import Cake.SingleLog.NullTerminal

/-! Restore an actual paid trial's grants to the original buyers' units and
put the mint residue into its specified label. A favorite in every row
finishes immediately whenever the reserve has zero value to all buyers. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.Parking
open NearCubic.TrialAudit NearCubic.Matching TrialFront Finset Classical
noncomputable section
variable {n : ℕ}

def paidGrant {k : ℕ} [NeZero k] (C : Stock k) (ls : List (Slice k)) (D : ParkingData k)
    (recipient : Fin k) (t : Bool) (p : Paid k (requestCount k)) (j : Fin k) : Stock k :=
  (if j=recipient then residue C ls else []) ++ (List.ofFn fun a : Fin 1000 => after D t p.cuts (a,j)).flatten

theorem grant_content {k : ℕ} [NeZero k] (C : Stock k) (ls : List (Slice k)) (D : ParkingData k)
    (recipient : Fin k) (t : Bool) (p : Paid k (requestCount k)) (j : Fin k) {A : Type} [AddCommMonoid A]
    (w : Content A) : w.cells (paidGrant C ls D recipient t p j) =
    (if j=recipient then w.cells (residue C ls) else 0) + ∑ a : Fin 1000,w.cells (after D t p.cuts (a,j)) := by
  rw [paidGrant,w.cells_append,w.cells_collect]
  by_cases same : j=recipient <;> simp only [same,if_true,if_false,w.cells_nil]

private theorem join_total {k : ℕ} (i : Fin k) (A B : Stock k) :
    total i (A++B) = total i A + total i B := by simp [total]

private theorem list_total {k d : ℕ} (i : Fin k) (L : Fin d → Stock k) :
    total i (List.ofFn L).flatten = ∑ j,total i (L j) := by
  have aux (xs : List (Stock k)) : total i xs.flatten = (xs.map (total i)).sum := by
    induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.flatten_cons,join_total,ih,List.map_cons,List.sum_cons]
  rw [aux,List.map_ofFn,Fin.sum_ofFn]; rfl

theorem grant_total {k : ℕ} [NeZero k] (C : Stock k) (ls : List (Slice k)) (D : ParkingData k)
    (recipient : Fin k) (t : Bool) (p : Paid k (requestCount k)) (i j : Fin k) :
    total i (paidGrant C ls D recipient t p j) =
    (if j=recipient then total i (residue C ls) else 0) + ∑ a : Fin 1000,total i (after D t p.cuts (a,j)) := by
  rw [paidGrant,join_total,list_total]
  by_cases eq : j=recipient <;> simp only [eq,if_true,if_false]; rfl

theorem restore_sum {a r x y : ℝ} (r0 : r≠0) :
    a+(x+y)*r=(a/r+x+y)*r := by field_simp; ring

def paidPlacement (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slice s.k)) (D : ParkingData s.k)
    (recipient : Fin s.k) (t : Bool) (p : Paid s.k (requestCount s.k)) : Market.Placement s where
  grants j := (paidGrant (supplyBank s pos) ls D recipient t p j).map (fromRowUnits (bankUnits s pos))
  reserve := D.reserve.map (fromRowUnits (bankUnits s pos))

private theorem if_sum {k : ℕ} {A : Type} [AddCommMonoid A] (j : Fin k) (x : A) :
    (∑ i, if i=j then x else 0) = x := by simp

structure PaidFacts (s : Market n) (v : Fin n → Valuation) (z : Market.Placement s)
    (val : Fin s.k → Fin s.k → ℝ) : Prop where
  recorded : Recorded v z.market
  flow : ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A), z.Flow w
  values : ∀ i j, total i (z.market.fixed j) = val i j * total i s.bank

theorem paid_market_named (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (old : Recorded v s)
    (pos : PositiveBank s) (ls : List (Slice s.k)) (plan : StockResult s.k (Fin (slotCount s)))
    (minted : SupplyFacts s pos v (ls,.planned plan))
    (D : ParkingData s.k) (recipient r : Fin s.k)
    (named : ∃ e : Address s.k ≃ Fin (slotCount s+1), D=mintData (supplyBank s pos) ls e
      (reserveCut (supplyBank s pos) ls plan) s.fixedAmount recipient)
    (eqp : PhysicalReady D ((bankUnits s pos).local s.buyer v))
    (t : Bool) (p : Paid s.k (requestCount s.k))
    (valid : Retained D ((bankUnits s pos).local s.buyer v) t r p) :
    PaidFacts s v (paidPlacement s pos ls D recipient t p) p.values := by
  let C := supplyBank s pos
  let u := bankUnits s pos
  let wv := u.local s.buyer v
  let z := paidPlacement s pos ls D recipient t p
  let g := paidGrant C ls D recipient t p
  have ledger := supply_sound s pos v old
  have secondary := indexed_mint wv C ledger minted.1 minted.2.1
  have rs : Sound wv (residue C ls) := secondary.2.1
  have gSound (j) : Sound wv (g j) := by
    intro c hc
    rcases List.mem_append.mp hc with hx|hx
    · by_cases same : j=recipient
      · simp only [same,if_true] at hx; exact rs c hx
      · simp only [same,if_false,List.not_mem_nil] at hx
    · obtain ⟨L,hL,mem⟩ := List.mem_flatten.mp hx
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hL
      exact valid.sound _ c mem
  have grants (j) : Sound (s.localValues v) (z.grants j) :=
    fromRowUnits_sound u (s.localValues v) (g j) (gSound j)
  have flow (A : Type) [AddCommMonoid A] (w : Content A) : z.Flow w := by
    have cover : (∑ j, ∑ a : Fin 1000, w.cells (after D t p.cuts (a,j))) +
        w.cells D.reserve + w.cells (residue C ls)=w.cells C := by
      rw [valid.conserved]
      obtain ⟨e,rfl⟩ := named
      exact mintData_conserves wv C ledger ls minted.1 minted.2.1 e w
    have gj (j) : w.cells (z.grants j) = (if j=recipient then w.cells (residue C ls) else 0) +
        ∑ a : Fin 1000,w.cells (after D t p.cuts (a,j)) := by
      change w.cells ((g j).map (fromRowUnits u)) = _
      exact (fromRowUnits_content w u (g j)).trans (grant_content C ls D recipient t p j w)
    change (∑ j,w.cells (z.grants j)) + w.cells (D.reserve.map (fromRowUnits u)) = _
    rw [fromRowUnits_content]
    simp only [gj,sum_add_distrib,if_sum]
    change _ = w.cells s.bank
    rw [←inRowUnits_content w u s.bank]
    calc _ = ((∑ j, ∑ a : Fin 1000, w.cells (after D t p.cuts (a,j))) + w.cells D.reserve) + w.cells (residue C ls) := by ac_rfl
          _ = _ := cover
  have recd : Recorded v z.market := ⟨z.fixed_sound v old.fixedSound grants,
    fromRowUnits_sound u (s.localValues v) _ eqp.reserveSound,
    fun x => (z.sheet _ (flow ℕ (atPoint x))).trans_le (old.disjoint x)⟩
  refine ⟨recd,flow,?_⟩
  refine fun (i j : Fin s.k) => ?_
  obtain ⟨e,hd⟩ := named
  have original : D.base i j = s.fixedAmount i j + if j=recipient then total i (residue C ls) else 0 := congrArg (fun d : ParkingData s.k => d.base i j) hd
  change total i (s.fixed j ++ ((g j).map (fromRowUnits u))) = _
  rw [join_total,fromRowUnits_total,grant_total C ls D recipient t p i j,valid.value,original]
  exact restore_sum (pos i).ne'

theorem paid_market (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (old : Recorded v s)
    (pos : PositiveBank s) (ls : List (Slice s.k)) (plan : StockResult s.k (Fin (slotCount s)))
    (minted : SupplyFacts s pos v (ls,.planned plan))
    (D : ParkingData s.k) (recipient r : Fin s.k)
    (started : Started (supplyBank s pos) ls plan s.fixedAmount recipient D)
    (eqp : PhysicalReady D ((bankUnits s pos).local s.buyer v))
    (t : Bool) (p : Paid s.k (requestCount s.k))
    (valid : Retained D ((bankUnits s pos).local s.buyer v) t r p) :
    PaidFacts s v (paidPlacement s pos ls D recipient t p) p.values := by
  obtain ⟨e,_,hd⟩ := started.names
  exact paid_market_named s v old pos ls plan minted D recipient r ⟨e,hd⟩ eqp t p valid

/-- The final allocation uses the very pieces parked by the chosen trial, with
the entire remaining reserve assigned to one label. -/
theorem finish_paid (s : Market n) (v : Fin n → Valuation) (parent : Eligible v s)
    (z : Market.Placement s) (value : Fin s.k → Fin s.k → ℝ) (paid : PaidFacts s v z value)
    (M : Equiv.Perm (Fin s.k)) (feas : Feasible s.graph M) (pos : PositiveBank s)
    (favorite : NearFavorite s.graph value M 0) (zero : ∀ i, total i z.reserve=0)
    (b : ℕ) (f : Program n) (ρ : ℝ) (base fee : ℕ) :
    Checks b f v ρ base fee (ordinary s)
      (.done (z.market.exactAllocation M (nullGrant z.market))) 0 := by
  have emptyValue (i j : Fin s.k) : (byValue (z.market.localValues v i)).cells (nullGrant z.market j) = 0 := by
    unfold nullGrant; split
    · exact (cells_actual paid.recorded.bankSound i).trans (zero i)
    · rfl
  have labelValue (i j : Fin s.k) : (byValue (z.market.localValues v i)).cells
      (z.market.exactStock (nullGrant z.market) j) = value i j * total i s.bank := by
    unfold Market.exactStock
    rw [Content.cells_append,cells_actual (paid.recorded.fixedSound j) i,emptyValue i j,add_zero]
    exact paid.values i j
  have endCorrect := z.market.exact_correct_of_disjoint v paid.recorded.disjoint M (nullGrant z.market) feas
    (fun x => nullGrant_flow z.market _) (fun w => nullGrant_flow z.market _) (by
      refine fun (i j : Fin s.k) (h : s.graph i j) => ?_
      exact (labelValue i j).le.trans ((mul_le_mul_of_nonneg_right (by simpa using favorite i j h)
        (pos i).le).trans (labelValue i (M i)).symm.le))
  exact ⟨z.correct v _ (fun x => paid.flow ℕ _ _) (fun w => paid.flow ℝ _ _) endCorrect,
    s.positive,GraphPotential.positive s.incumbent parent.feasible,rfl,Nat.zero_le _⟩

end
end Cake.SingleLog.Markets
