import Cake.SingleLog.TrialFrontCalibrationAlarm

/-! The payment alarm during the temporary trials uses an intact parent
in layers 5 or 7 of the original bank. The temporary withdrawals are
discarded, so the complement is restored without reconstructing a payment. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Slots NearCubic.Stage NearCubic.Dialogue NearCubic.Recursion
open NearCubic.Calibration NearCubic.Parking TrialFront Preparation Classical
noncomputable section
variable {n b : ℕ} {s : Market n}

def paymentAlarmOn (s : Market n) (pos : PositiveBank s) (b : ℕ) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (a : Address s.k) (mark : ℝ) : StageProgram s :=
  ((separate (D.stock a) mark).inUnits s.buyer (bankUnits s pos)).bind fun lr =>
    normalizedBinary s pos b (completeCut D (residue (supplyBank s pos) ss) a lr)

theorem paymentAlarmOn_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation)
    (old : Eligible v s) (pos : PositiveBank s) (ss : List (Slots.Slice s.k)) (p : StockResult s.k (Fin (slotCount s)))
    (facts : SupplyFacts s pos v (ss,.planned p)) (D : ParkingData s.k) (recipient : Fin s.k)
    (started : Started (supplyBank s pos) ss p s.fixedAmount recipient D)
    (sound : ∀ a, Sound ((bankUnits s pos).local s.buyer v) (D.stock a))
    (a : Address s.k) (mark : ℝ) {d : ℕ} (level : d+2≤b)
    (range : ∃ i j, let w := (bankUnits s pos).local s.buyer v
      1/(1000*(s.k:ℝ))^d ≤ chartPrefix (w j) (D.stock a) mark-chartPrefix (w i) (D.stock a) mark)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (run : Completes v (paymentAlarmOn s pos b ss D a mark) o q) :
    Checks b f v ρ (1+base) fee (ordinary s) o q := by
  let u := bankUnits s pos
  let w := u.local s.buyer v
  let bank := supplyBank s pos
  obtain ⟨lr,price,rem,raw,rest,rfl⟩ := (Completes.bind_iff _).mp run
  obtain ⟨cut,bill⟩ := (Completes.of_inUnits s.buyer u v _ raw).checked (separate_checked w (D.stock a) (sound a) mark)
  have pair := completeCut_checked w bank (supply_sound s pos v old.recorded) D sound p started facts.1 facts.2.1 a mark lr cut
  obtain ⟨i,j,span⟩ := range
  apply checks_prepend (ordinary s) f v (extra:=1) _ (normalizedBinary_checked f v old pos _ _ pair.2.2.2 level _ large rest)
  · change price≤1*s.k^2
    exact bill.trans (by simpa using Nat.le_self_pow (by decide : 2≠0) s.k)
  · intro c; cases c with | true => exact pair.1 | false => exact pair.2.1
  · exact ⟨i,j,by rw [pair.2.2.1,pair.2.2.1]; exact span⟩

def temporaryAddress (t : Bool) (r : Fin s.k) : Address s.k :=
  (calibrationOrder (name t r none).1,(name t r none).2)

theorem temporaryAlarm_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation)
    (old : Eligible v s) (pos : PositiveBank s) (ss : List (Slots.Slice s.k)) (plan : StockResult s.k (Fin (slotCount s)))
    (facts : SupplyFacts s pos v (ss,.planned plan)) (D : ParkingData s.k) (recipient r : Fin s.k)
    (started : Started (supplyBank s pos) ss plan s.fixedAmount recipient D)
    (equip : Equipped ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent)
    (L : Bool → Layer s.k) (t : Bool) (i : Fin s.k) (a : Requests (Address s.k) s.k 1) (mark : ℝ)
    (hit : Difference (arrangement (temporaryData D L) t s.graph s.incumbent r) ((bankUnits s pos).local s.buyer v) r
      (1/scale s.k) i a mark) (level : 14≤b) {ρ : ℝ} {base fee : ℕ}
    (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (run : Completes v (paymentAlarmOn s pos b ss D (temporaryAddress (s:=s) t r) mark) o q) :
    Checks b f v ρ (1+base) fee (ordinary s) o q := by
  apply paymentAlarmOn_checked f v old pos ss plan facts D recipient started equip.physical.ledger _ _ (d:=12) level _ large run
  let w := (bankUnits s pos).local s.buyer v
  let a := temporaryAddress (s:=s) t r
  have gap := hit.2
  change (1/scale s.k)/(1000*(s.k:ℝ))^11 < |chartPrefix (w r) ((temporaryData D L).stock (name t r none)) mark-
      chartPrefix (w i) ((temporaryData D L).stock (name t r none)) mark| at gap
  rw [temporary_private,show (1/scale s.k)/(1000*(s.k:ℝ))^11=1/(1000*(s.k:ℝ))^12 by unfold scale; rw [div_div,←pow_succ']] at gap
  change _ < |chartPrefix (w r) (D.stock a) mark-chartPrefix (w i) (D.stock a) mark| at gap
  rcases lt_abs.mp gap with high|low
  · exact ⟨i,r,high.le⟩
  · exact ⟨r,i,by change _ ≤ chartPrefix (w i) (D.stock a) mark-chartPrefix (w r) (D.stock a) mark; linarith only [low]⟩

end
end Cake.SingleLog.Markets
