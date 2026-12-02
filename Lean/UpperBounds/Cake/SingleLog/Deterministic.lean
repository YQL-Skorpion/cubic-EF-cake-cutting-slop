import Cake.SingleLog.MarketSurvey
import Cake.SingleLog.FineStage
import Cake.SingleLog.TrialFrontCoupons

/-! The deterministic single-logarithm query bound. The public protocol
chooses the next stage from its transcript, before the valuation profile
and the legal cut responses are quantified. -/
namespace Cake.SingleLog
open NearCubic Physical Slots Stage Dialogue
open Markets TrialFront Preparation Classical
noncomputable section

private def finalSurvey (b : ℕ) (n : ℕ) : SurveyTail n := fun s pos ls plan D p report => by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact match report.decision with
    | .funded win obs => surveyFunded s pos ls plan D p report.tests win obs b
    | .small => match plan with
      | .measured _ d _ => calibrateCoupons s pos ls D d b (fun L => calibratedStage s pos ls D p L b)
      | .exact _ => .ret (.done (fun _ => ∅))
    | _ => .ret (.done (fun _ => ∅))

/-- For every positive population a single deterministic ordinary interval
protocol returns a complete envy-free allocation for every finite nonatomic
profile and every legal transcript in at most C n³ (1 + floor(log₂ n)) queries.
The constant is uniform in n, the measures, and the oracle's cut choices. -/
theorem deterministic_query_bound : UpperBound := by
  let b : ℕ := 5003
  let fee := 512*DivisionData.factor (b:=b)
  apply from_survey_returns (b:=b) (base:=4020+(8053+(1000000+2))) (fee:=fee)
    le_rfl (by decide) le_rfl (finalSurvey b)
  intro n f v s _ pos ls plan D p input unit report needed facts o cost path
  cases h : report.decision with
  | invalid => simp [needsSurveyTail,h] at needed
  | original i obs => simp [needsSurveyTail,h] at needed
  | funded win obs =>
    exact surveyFunded_checked s pos v unit input report facts win obs h f (by decide)
      (by norm_num) (by decide) le_rfl (by simpa only [finalSurvey,h] using path)
  | small =>
    cases plan with
    | exact cover => simp [needsSurveyTail,h] at needed
    | measured x d pp =>
      have fine : pp.fine=true := by simpa [needsSurveyTail,h] using needed
      apply calibrateCoupons_checked f v pos unit fine input _ (by decide) (by norm_num)
        (by decide) le_rfl _ (by simpa only [finalSurvey,h] using path)
      intro L coupons o q run
      exact calibratedStage_checked s pos v unit input fine L coupons f (by decide) (by decide) le_rfl run

end
end Cake.SingleLog
