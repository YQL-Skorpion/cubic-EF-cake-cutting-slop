import Cake.SingleLog.MarketTrials

/-! Transport an entire market step from row-normalized units. Each child
inherits the scale of its own named buyers. The bundles and open graph are
unchanged and every cut query is paid in the original units. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Dialogue NearCubic.Recursion
open Finset Classical
noncomputable section
variable {n b : ℕ}

def restrictedUnits (u : Units (Fin n)) (s : Market n) : Units (Fin s.k) :=
  ⟨fun i => u.amount (s.buyer i), fun i => u.positive _⟩

abbrev restoreMarket (u : Units (Fin n)) (s : Market n) : Market n := {s with
  bank := s.bank.map (fromRowUnits (restrictedUnits u s))
  fixed := fun j => (s.fixed j).map (fromRowUnits (restrictedUnits u s)) }

abbrev normalizeMarket (u : Units (Fin n)) (s : Market n) : Market n := {s with
  bank := s.bank.map (inRowUnits (restrictedUnits u s))
  fixed := fun j => (s.fixed j).map (inRowUnits (restrictedUnits u s)) }

private theorem undo {k : ℕ} (u : Units (Fin k)) (S : Stock k) :
    (S.map (inRowUnits u)).map (fromRowUnits u) = S := by
  have idc (c : Cell k) : fromRowUnits u (inRowUnits u c) = c := by
    cases c with
    | mk iv mass =>
      change Cell.mk iv (fun i => mass i/u.amount i*u.amount i) = Cell.mk iv mass
      exact congrArg (Cell.mk iv) (funext (fun i => div_mul_cancel₀ _ (u.positive i).ne'))
  induction S with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,idc,ih]

theorem restore_normalize (u : Units (Fin n)) (s : Market n) : restoreMarket u (normalizeMarket u s)=s := by
  cases s with
  | mk k pos buyer label fixed bank graph inc =>
    let r : Units (Fin k) := ⟨fun i => u.amount (buyer i),fun i => u.positive _⟩
    change Market.mk k pos buyer label (fun j => ((fixed j).map (inRowUnits r)).map (fromRowUnits r))
      ((bank.map (inRowUnits r)).map (fromRowUnits r)) graph inc = _
    simp only [undo]

theorem restore_sheet (u : Units (Fin n)) (s : Market n) {A : Type} [AddCommMonoid A] (w : Content A) :
    (restoreMarket u s).sheet w = s.sheet w := by
  simp only [Market.sheet,restoreMarket,fromRowUnits_content]

theorem restore_amount (u : Units (Fin n)) (s : Market n) (i j : Fin s.k) :
    (restoreMarket u s).fixedAmount i j = s.fixedAmount i j := by
  unfold Market.fixedAmount
  simp only [restoreMarket,fromRowUnits_total]
  exact mul_div_mul_right _ _ ((restrictedUnits u s).positive i).ne'

theorem restore_potential (u : Units (Fin n)) (s : Market n) :
    GraphPotential.potential (restoreMarket u s)=GraphPotential.potential s :=
  le_antisymm (GraphPotential.relabel_le (Equiv.refl _) (Equiv.refl _) (fun _ _ h => h))
    (GraphPotential.relabel_le (Equiv.refl _) (Equiv.refl _) (fun _ _ h => h))

theorem scaled_bundle (u : Units (Fin n)) (v : Fin n → Valuation) (i : Fin n) (X : Finset (ℝ × ℝ)) :
    bundleValue (u.local id v i) X = (u.amount i)⁻¹ * bundleValue (v i) X := by
  unfold bundleValue
  rw [mul_sum]
  exact sum_congr rfl (fun t _ => Valuation.withScale_mass ..)

theorem restore_correct (u : Units (Fin n)) (s : Market n) (v : Fin n → Valuation) (X : Allocation (Fin n)) :
    Market.Correct v (restoreMarket u s) X ↔ Market.Correct (u.local id v) s X := by
  have geom : Market.Geometry (restoreMarket u s) X ↔ Market.Geometry s X := by
    constructor
    · intro g
      exact ⟨g.bounded,g.merged,g.separate,fun x => (g.conserves x).trans (restore_sheet u s _)⟩
    · intro g
      exact ⟨g.bounded,g.merged,g.separate,fun x => (g.conserves x).trans (restore_sheet u s _).symm⟩
  rw [Market.Correct,Market.Correct,geom]
  apply and_congr_right
  intro _
  refine exists_congr (fun M => and_congr_right (fun _ => ?_))
  apply and_congr
  · simp only [restoreMarket,fromRowUnits_content]
  · have eq (i : Fin s.k) (Y) :
        bundleValue (s.localValues (u.local id v) i) Y = (u.amount (s.buyer i))⁻¹ * bundleValue (s.localValues v i) Y :=
      scaled_bundle u v (s.buyer i) Y
    simp only [eq,mul_le_mul_iff_right₀ (inv_pos.mpr (u.positive _))]
    rfl

theorem restore_eligible (u : Units (Fin n)) (s : Market n) (v : Fin n → Valuation)
    (h : Eligible (u.local id v) s) : Eligible v (restoreMarket u s) := by
  have zero (i : Fin s.k) (z : total i (restoreMarket u s).bank=0) : total i s.bank=0 := by
    rw [show total i (restoreMarket u s).bank = _ from fromRowUnits_total (restrictedUnits u s) s.bank i] at z
    exact (mul_eq_zero.mp z).resolve_right ((restrictedUnits u s).positive i).ne'
  exact ⟨fun j => fromRowUnits_sound _ (s.localValues v) _ (h.fixedSound j),
    fromRowUnits_sound _ (s.localValues v) _ h.bankSound,h.feasible,
    fun i j edge => by simpa only [restore_amount] using h.near i j edge,
    fun i z j edge => by
      change total i ((s.fixed j).map _) ≤ total i ((s.fixed (s.incumbent i)).map _)
      rw [fromRowUnits_total,fromRowUnits_total]
      exact mul_le_mul_of_nonneg_right (h.nullFavorite i (zero i z) j edge) ((restrictedUnits u s).positive i).le,
    fun x => (restore_sheet u s _).trans_le (h.disjoint x)⟩

abbrev restoreNode (u : Units (Fin n)) (z : Node n) : Node n := ⟨restoreMarket u z.market,z.prescribed⟩

theorem restore_ready (u : Units (Fin n)) (z : Node n) (v : Fin n → Valuation) (ok : z.ready b (u.local id v)) :
    (restoreNode u z).ready b v := by
  refine ⟨restore_eligible u _ v ok.1,?_⟩
  intro p eq
  obtain ⟨active,h0,h1,fine,rates,cap,sep,near,apart⟩ := ok.2 p eq
  exact ⟨fun i => (fromRowUnits_total (restrictedUnits u z.market) z.market.bank i).symm ▸
    mul_pos (active i) ((restrictedUnits u z.market).positive i),h0,h1,fine,rates,cap,sep,
    fun i j e h => by simpa only [restoreNode,restore_amount] using near i j e h,
    fun i j e h => by simpa only [restoreNode,restore_amount] using apart i j e h⟩

end
end Cake.SingleLog.Markets
