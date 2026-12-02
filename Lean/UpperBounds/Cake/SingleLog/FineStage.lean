import Cake.SingleLog.FineSurveyCheck
import Cake.SingleLog.FineSurveyReturn

/-! Install both calibrated trials and execute their actual survey decision
in the original market. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Calibration Dialogue TrialFront Preparation
noncomputable section
variable {n b : ℕ}

def calibratedStage (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (p : paidReports s) (L : Bool → Layer s.k) (b : ℕ) : StageProgram s :=
  ((FineSurvey.run s D p L).inUnits s.buyer (bankUnits s pos)).bind fun result =>
    match result with
    | some out => fineSurveyReturn s pos ls D p L out b
    | none => .ret (.done (fun _ => ∅))

theorem calibratedStage_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls x d plan D p} (input : PaidInput s v pos ls (.measured x d plan) D p)
    (fine : plan.fine=true) (L : Bool → Layer s.k) (coupons : FineSurvey.Coupons s D L ((bankUnits s pos).local s.buyer v))
    (f : Program n) (level : 3052≤b) {base fee : ℕ} (two : 2≤base) (large : 512*DivisionData.factor (b:=b)≤fee)
    {o q} (path : Completes v (calibratedStage s pos ls D p L b) o q) :
    Checks b f v (5/6) (1000000+base) fee (ordinary s) o q := by
  obtain ⟨report,bill,rest,got,more,rfl⟩ := (Completes.bind_iff _).mp path
  have run := Completes.of_inUnits s.buyer (bankUnits s pos) v _ got
  obtain ⟨⟨out,rfl,facts⟩,cost⟩ := run.checked (FineSurvey.run_checked s pos v input fine L coupons)
  exact checks_prepend _ f v cost (fineSurveyReturn_checked s pos v unit input L coupons.positive out facts f level two large more)

end
end Cake.SingleLog.Markets
