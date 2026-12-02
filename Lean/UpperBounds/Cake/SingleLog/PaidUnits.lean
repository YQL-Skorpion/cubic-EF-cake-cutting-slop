import Cake.SingleLog.MarketUnitStep

/-! Install the two spoken-for paid ledgers in a unit-bank market. No trial
is rerun. The public tables and the physical prefix readings agree exactly. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.Dialogue
open NearCubic.TrialAudit TrialFront Preparation Classical
noncomputable section
variable {n b : ℕ}

abbrev unitMarket (s : Market n) (pos : PositiveBank s) := normalizeMarket (marketUnits s pos) s

theorem unit_bank (s : Market n) (pos : PositiveBank s) : (unitMarket s pos).bank=supplyBank s pos :=
  congrArg (fun u => s.bank.map (inRowUnits u)) (local_units s pos)

theorem unit_bank_total (s : Market n) (pos : PositiveBank s) (i : Fin s.k) :
    total i (unitMarket s pos).bank=1 := (congrArg (total i) (unit_bank s pos)).trans (supply_unit s pos i)

theorem unit_positive (s : Market n) (pos : PositiveBank s) : PositiveBank (unitMarket s pos) :=
  fun i => (unit_bank_total s pos i).symm ▸ zero_lt_one

theorem unit_amount (s : Market n) (pos : PositiveBank s) :
    (unitMarket s pos).fixedAmount = s.fixedAmount := by
  funext i j
  change total i ((s.fixed j).map (inRowUnits _)) / total i (unitMarket s pos).bank = _
  rw [unit_bank_total s pos i,div_one,inRowUnits_total]
  exact congrArg (total i (s.fixed j) / ·) (own_unit s pos i)

theorem unit_again (s : Market n) (pos : PositiveBank s) :
    supplyBank (unitMarket s pos) (unit_positive s pos) = supplyBank s pos := by
  let t := unitMarket s pos
  have cell (c : Cell s.k) : inRowUnits (bankUnits t (unit_positive s pos)) c=c := by
    cases c with
    | mk iv mass =>
      apply congrArg (Cell.mk iv)
      funext i
      change mass i/total i t.bank=mass i
      rw [unit_bank_total s pos i,div_one]
  change t.bank.map _=_
  exact (List.map_congr_left (fun c _ => cell c) |>.trans (List.map_id _)).trans (unit_bank s pos)

theorem unit_profile (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) :
    (bankUnits (unitMarket s pos) (unit_positive s pos)).local (unitMarket s pos).buyer ((marketUnits s pos).local id v) =
      (bankUnits s pos).local s.buyer v := by
  rw [←local_normalized s pos v]
  funext i
  let t := unitMarket s pos
  let w := s.localValues ((marketUnits s pos).local id v) i
  change w.withScale ⟨(total i t.bank)⁻¹,_⟩=w
  have one : (⟨(total i t.bank)⁻¹,inv_nonneg.mpr (unit_positive s pos i).le⟩ : NNReal)=1 := by
    apply Subtype.ext; change (total i t.bank)⁻¹ = 1
    rw [unit_bank_total s pos i,inv_one]
  rw [one]
  cases w with
  | mk μ finite atomless =>
    simp [Valuation.withScale]
    exact one_smul NNReal μ

theorem in_unit_market (s : Market n) (v : Fin n → Valuation) (pos : PositiveBank s)
    (ls : List (Slice s.k)) (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s)
    (h : PaidInput s v pos ls plan D p) :
    PaidInput (unitMarket s pos) ((marketUnits s pos).local id v) (unit_positive s pos) ls plan D p := by
  have scaled := unit_profile s pos v
  have bank := unit_again s pos
  have amounts := unit_amount s pos
  refine ⟨h.many,normalize_ready s pos v h.original,?_,?_,?_,?_,?_,h.unfinished⟩
  · unfold SupplyFacts; rw [scaled,bank]; exact h.minted
  · unfold supplyAlarm; rw [bank]; exact h.quiet
  · rw [bank,amounts]; exact h.started
  · dsimp only; rw [scaled]; exact h.equipped
  · dsimp only; rw [scaled]; exact h.reports

def paidInUnits (tail : PaidTail n) : PaidTail n := fun s pos ls plan D p =>
  runInUnits (marketUnits s pos) (tail (unitMarket s pos) (unit_positive s pos) ls plan D p)

theorem from_unit_trials (level : 5003 ≤ b) {ρ : ℝ} {base fee : ℕ} (hρ : 0<ρ) (lt : ρ<1)
    (large : 512*DivisionData.factor (b:=b) ≤ fee) (tail : ∀ n, PaidTail n)
    (verified : ∀ n (f : Program n) v s pos ls plan D p, PaidInput s v pos ls plan D p →
      (∀ i,total i s.bank=1) → ∀ o q, Completes v (tail n s pos ls plan D p) o q →
        Checks b f v ρ base fee (ordinary s) o q) : UpperBound := by
  apply from_paid_trials level hρ lt large (fun n => paidInUnits (tail n))
  intro n v s pos ls plan D p h o q run
  exact runInUnits_checked (marketUnits s pos) s v _ _
    (verified n _ _ _ _ _ _ _ _ (in_unit_market s v pos ls plan D p h) (unit_bank_total s pos)) run

end
end Cake.SingleLog.Markets
