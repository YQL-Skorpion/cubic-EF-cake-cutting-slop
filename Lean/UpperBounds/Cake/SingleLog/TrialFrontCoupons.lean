import Cake.SingleLog.TrialFrontCalibrationStage
import Cake.SingleLog.TrialBackTemporaryReturn
import Cake.SingleLog.FineSurveyCheck

/-! Calibration either completes the current recursive step, or actually
supplies the two layers of coupons required by the final fine trials. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit TrialList Calibration Dialogue
open TrialFront TrialBack Preparation Classical
noncomputable section
variable {n b : ℕ} {s : Market n}

def fundedInCalibration (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (b : ℕ) : TempFund s :=
  fun L p report => match report.decision with
    | .funded win out => temporaryFunded s pos ss D L p report.tests win out b
    | _ => .ret (.done (fun _ => ∅))

def calibrateCoupons (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (d : Fin s.k → ℝ) (b : ℕ) (next : (Bool → Layer s.k) → StageProgram s) : StageProgram s :=
  calibrateStage s pos ss D d b (fundedInCalibration s pos ss D b) next

theorem calibrateCoupons_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation) (pos : PositiveBank s)
    (unit : ∀ i, total i s.bank=1) {ss x d pp D original} (fine : pp.fine=true)
    (input : PaidInput s v pos ss (.measured x d pp) D original) (next : (Bool → Layer s.k) → StageProgram s)
    (level : 1517≤b) {ρ : ℝ} (ratio : 1/2≤ρ) {base fee : ℕ} (two : 2≤base)
    (large : 512*DivisionData.factor (b:=b)≤fee)
    (go : ∀ L, FineSurvey.Coupons s D L ((bankUnits s pos).local s.buyer v) →
      ∀ o q, Completes v (next L) o q → Checks b f v ρ base fee (ordinary s) o q)
    {o q} (path : Completes v (calibrateCoupons s pos ss D d b next) o q) :
    Checks b f v ρ (4020+(8053+base)) fee (ordinary s) o q := by
  apply calibrateStage_checked f v pos fine input _ next (by omega) (by linarith) large _ _ path
  · rintro w L p cal raw paid report facts ⟨win,out,h⟩ o q run
    have actual : (fun i => total i D.reserve)=d := funext raw.trueReserve
    rw [←actual] at cal
    exact temporaryFunded_checked s pos v unit input L p cal paid report facts win out h f level ratio two large
      (by simpa only [fundedInCalibration,h] using run)
  · intro w L cal raw relative
    exact go L (FineSurvey.coupons_of_relative s cal raw.trueReserve relative)

end
end Cake.SingleLog.Markets
