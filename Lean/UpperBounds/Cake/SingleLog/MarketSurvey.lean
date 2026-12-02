import Cake.SingleLog.PaidUnits
import Cake.SingleLog.SurveyStageReturn

/-! A continuation is needed only after the measured stock survey has
selected a funded witness or has exhausted its ordinary tests on fine stock. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Dialogue NearCubic.Stage Preparation
noncomputable section

theorem from_survey_returns {b base fee : ℕ} (level : 5003≤b) (two : 2≤base)
    (large : 512*DivisionData.factor (b:=b) ≤ fee) (tail : ∀ n, SurveyTail n)
    (verified : ∀ n (f : Program n) v (s : Market n) [NeZero s.k] pos ls plan D p, PaidInput s v pos ls plan D p →
      (∀ i,total i s.bank=1) → ∀ report, needsSurveyTail plan report →
      SurveyFacts s plan D p ((bankUnits s pos).local s.buyer v) report →
      ∀ o q, Completes v (tail n s pos ls plan D p report) o q →
        Checks b f v (5/6) base fee (ordinary s) o q) : UpperBound := by
  apply from_unit_trials level (ρ:=5/6) (by norm_num) (by norm_num) large
    (fun n => surveyStage b (5/6) (tail n))
  intro n f v s pos ls plan D p input unit o q path
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact surveyStage_checked s pos ls plan D p v unit input f (by omega) le_rfl two large _
    (verified n f v s pos ls plan D p input unit) path

end
end Cake.SingleLog.Markets
