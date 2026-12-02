import Cake.SingleLog.MarketAlarm
import Cake.NearCubic.StageBudget

/-! Run the predecessor's slot procedure on a normalized physical bank. Both
kinds of reported discrepancy go to the original-bank division. The only
continuation takes an actual no-alarm transcript of this same dialogue. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.Dialogue NearCubic.Recursion
open Preparation Classical
noncomputable section
variable {n b : ℕ}

abbrev slotCount (s : Market n) := 1000*s.k-1
abbrev slotScale (s : Market n) : ℝ := ((1000*s.k : ℕ):ℝ)
abbrev Supply (s : Market n) := List (Slice s.k) × SupplyDecision s.k (slotCount s)
abbrev PositiveBank (s : Market n) := ∀ i, 0 < total i s.bank

def bankUnits (s : Market n) (pos : PositiveBank s) : Units (Fin s.k) := ⟨fun i => total i s.bank,pos⟩
def supplyBank (s : Market n) (pos : PositiveBank s) := s.bank.map (inRowUnits (bankUnits s pos))

def supplyRun (s : Market n) (pos : PositiveBank s) : Dialogue (Fin n) (Supply s) := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact (prepareStock (supplyBank s pos) (slotCount s) (coarseRate (slotScale s))
    (fineRate (slotScale s)) (mintTolerance (slotScale s)) s.k (20*s.k)).inUnits s.buyer (bankUnits s pos)

def supplyAlarm (s : Market n) (pos : PositiveBank s) (r : Supply s) : Option (Alarm s.k (slotCount s)) := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact Stage.inspect (supplyBank s pos) (slotScale s) r.2

def SupplyFacts (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) (r : Supply s) : Prop := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact PrepareSpec ((bankUnits s pos).local s.buyer v) (supplyBank s pos) (slotCount s)
    (coarseRate (slotScale s)) (fineRate (slotScale s)) (mintTolerance (slotScale s)) s.k (20*s.k) r

theorem supply_sound (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) (old : Recorded v s) :
    Sound ((bankUnits s pos).local s.buyer v) (supplyBank s pos) :=
  inRowUnits_sound (bankUnits s pos) (s.localValues v) s.bank old.bankSound

theorem supply_unit (s : Market n) (pos : PositiveBank s) (i : Fin s.k) : total i (supplyBank s pos)=1 :=
  (inRowUnits_total _ _ i).trans (div_self (pos i).ne')

theorem normalized_prefix (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) (i : Fin s.k)
    (C : Stock s.k) (x : ℝ) :
    chartPrefix ((bankUnits s pos).local s.buyer v i) (C.map (inRowUnits (bankUnits s pos))) x =
    chartPrefix (s.localValues v i) C x / total i s.bank := by
  induction C generalizing x with
  | nil => simp [chartPrefix]
  | cons c cs ih =>
    simp only [List.map_cons,chartPrefix]
    split
    · change ((s.localValues v i).withScale _).mass _ _ = _
      rw [Valuation.withScale_mass]; exact (mul_comm ..).trans (div_eq_mul_inv ..).symm
    · rw [ih,add_div]
      congr 1
      change ((s.localValues v i).withScale _).mass _ _ = _
      rw [Valuation.withScale_mass]; exact (mul_comm ..).trans (div_eq_mul_inv ..).symm

theorem supply_checked (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) (old : Recorded v s)
    {r q} (run : Completes v (supplyRun s pos) r q) : SupplyFacts s pos v r ∧ q ≤ 2400*s.k^2 := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  have pos' (i) : 0 < total i (supplyBank s pos) := by rw [supply_unit]; norm_num
  have path := Completes.of_inUnits s.buyer (bankUnits s pos) v _ run
  obtain ⟨ok,bill⟩ := path.checked (original_prepare _ _ (supply_sound s pos v old) pos')
  exact ⟨ok,bill.trans (stock_search_cost s.positive (by change 1000 * s.k - 1 + 1 = 1000 * s.k; have := s.positive; omega))⟩

def supplyStage (b : ℕ) (tail : (s : Market n) → PositiveBank s → Supply s → StageProgram s)
    (s : Market n) : StageProgram s :=
  if pos : PositiveBank s then (supplyRun s pos).bind fun result =>
    match supplyAlarm s pos result with
    | some a => let xy := chartBounds result.1 a
                alarmRun s b xy.1 xy.2
    | none => tail s pos result
  else .ret (.done (fun _ => ∅))

theorem supplyStage_checked (level : 5003 ≤ b)
    (tail : (s : Market n) → PositiveBank s → Supply s → StageProgram s)
    (f : Program n) (v : Fin n → Valuation) {ρ : ℝ} {base fee : ℕ}
    (large : 512*DivisionData.factor (b:=b) ≤ fee)
    (quiet : ∀ s pos result, 1<s.k → Market.Ready v s → SupplyFacts s pos v result →
      supplyAlarm s pos result=none → ∀ o q, Completes v (tail s pos result) o q →
        Checks b f v ρ base fee (ordinary s) o q)
    (s : Market n) (many : 1<s.k) (valid : Market.Ready v s) {o q}
    (run : Completes v (supplyStage b tail s) o q) : Checks b f v ρ (2400+(2+base)) fee (ordinary s) o q := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  let pos := valid.bankPositive many
  have old := eligible_of_pending valid.pending
  rw [supplyStage,dif_pos pos] at run
  obtain ⟨⟨ls,dec⟩,cost,rest,start,more,rfl⟩ := (Completes.bind_iff _).mp run
  obtain ⟨facts,bill⟩ := supply_checked s pos v old.recorded start
  apply checks_prepend (ordinary s) f v bill
  cases found : supplyAlarm s pos (ls,dec) with
  | none =>
    rw [found] at more
    simpa only [Nat.zero_add] using checks_prepend (ordinary s) f v (extra:=2) (a:=0) (Nat.zero_le _) (quiet s pos _ many valid facts found _ _ more)
  | some a =>
    rw [found] at more
    have pos' (i) : 0 < total i (supplyBank s pos) := by rw [supply_unit]; norm_num
    have n2 : (2:ℝ) ≤ slotScale s := by exact_mod_cast (show 2 ≤ 1000*s.k by omega)
    have eq : slotScale s = ((slotCount s+1:ℕ):ℝ) := by exact_mod_cast (show 1000 * s.k = 1000 * s.k - 1 + 1 by omega)
    obtain ⟨order,read,_,i,j,gap⟩ := alarm_witness _ _ (supply_sound s pos v old.recorded) pos' n2 eq facts found
    apply alarmRun_checked f v old pos _ _ order.le (d:=5001) level (1/(slotScale s)^5001) (by simp [slotScale])
    · refine ⟨i,j,?_⟩
      rw [read i,read j,supply_unit,supply_unit,div_one,div_one] at gap
      simpa only [supplyBank,normalized_prefix,sub_div] using gap
    · exact large
    · exact more

end
end Cake.SingleLog.Markets
