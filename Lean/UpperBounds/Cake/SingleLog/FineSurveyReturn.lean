import Cake.SingleLog.FineSurvey
import Cake.SingleLog.FineSurveyReturnBase

/-! Resolve the final survey using the actual retained layouts: a large
discrepancy divides a measured original parent, a funded witness uses its
retained matching, and a quiet pair of trials pays its marked losses. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit Invoices CrossRead TrialList Calibration
open TrialFront TrialBack Preparation FundedTrial OrdinaryExchange Classical Finset Dialogue
noncomputable section
variable {n b : ℕ}
set_option maxRecDepth 5000

def fineFunded (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (p : paidReports s) (report : FineSurvey.Report s.k)
    (win : FundedTrial.Result s.k (size s.k)) (out : OrdinaryExchange.Transfer s.k (PrivateParent s.k)) (b : ℕ) : StageProgram s :=
  let r := firstBuyer s
  let actual := FineTrial.layout D (report.choices win.retained)
  (retainedVenue s actual (FineSurvey.papers p report win.retained) (mintRemainder s pos ls) r r win
    (booked report.survey.tests win.witness) out (observer report.survey.tests win.witness) (FineSurvey.threshold s.k)).stage b

theorem fineFunded_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls x read plan D p} (input : PaidInput s v pos ls (.measured x read plan) D p)
    (L : Bool → Layer s.k) (report : FineSurvey.Report s.k)
    (facts : FineSurvey.Facts s D p L ((bankUnits s pos).local s.buyer v) report)
    (win : FundedTrial.Result s.k (size s.k)) (out : OrdinaryExchange.Transfer s.k (PrivateParent s.k))
    (decision : report.survey.decision=.funded win out) (f : Program n) (level : 3052≤b)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee)
    {o q} (path : Completes v (fineFunded s pos ls D p report win out b) o q) :
    Checks b f v (1/2) 2 fee (ordinary s) o q := by
  obtain ⟨equal,geom⟩ := input_geometry s pos v unit input
  let t := win.retained
  let a := FineTrial.layout D (report.choices t)
  let r := firstBuyer s
  let papers := FineSurvey.papers p report
  have actual := result_geometry geom (report.choices t)
  have observed := facts.branch
  rw [decision,equal] at observed
  have trials := facts.trials
  rw [equal] at trials
  have measured (t' y) : (papers t').stock y = a.stock (name t' r y) :=
    (FineTrial.stock (s.localValues v) D s.graph s.incumbent r t' (p t') _ _ (report.choices t') (trials t') y).trans
      (result_private D _ _ _ _).symm
  have reports := (trials t).retained
  have same := same_private_source a (s.localValues v) papers r t (booked report.survey.tests win.witness).trial
    observed.1.independent reports (measured _)
  have phys := input.equipped.physical
  rw [equal] at phys
  let N := scale s.k
  have k1 : 1≤(s.k:ℝ) := by exact_mod_cast s.positive
  have N1 : 1≤N := by dsimp [N,scale]; linarith
  have rate : FineSurvey.threshold s.k=(N^3035)⁻¹ := by
    unfold FineSurvey.threshold; change 1/N^3000/N^35=(N^3035)⁻¹
    rw [div_div,←pow_add,one_div]
  have ceiling : FineSurvey.threshold s.k≤1 := by rw [rate]; exact inv_le_one_of_one_le₀ (one_le_pow₀ N1)
  have keptW : (fun j => a.stock (withdrawalLayer a,j))=(fun j => D.stock (withdrawalLayer D,j)) :=
    funext (result_withdrawal D (report.choices t))
  have keptC : (fun i => total i a.reserve)=FineSurvey.reserve D := by rw [show a.reserve=D.reserve from result_reserve _ _]
  apply funded_case s v (eligible_of_pending input.original.pending).recorded a papers report.survey.tests
    (mintRemainder s pos ls) r r (FineSurvey.reserve D) report.survey.readings win out
    (result_physical D _ _ phys (FineLayout.anchor_safe input.started)) input.original.elementary reports
    (trials t).actual.2.eligible actual.sounds actual.base actual.tiles same (by rw [keptW,keptC]; exact observed)
    (exp:=3035) rate.ge ceiling level (by omega) f large path

def fineSurveyReturn (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (p : paidReports s) (L : Bool → Layer s.k) (report : FineSurvey.Report s.k) (b : ℕ) :
    StageProgram s :=
  match report.survey.decision with
  | .invalid => .ret (.done (fun _ => ∅))
  | .original i o => surveyOriginal s pos ls D (booked report.survey.tests (winner report.survey.readings i)) o b
  | .funded w o => fineFunded s pos ls D p report w o b
  | .small => fineQuiet s pos ls D p report.choices (FineSurvey.height (firstBuyer s) L) b

theorem fineSurveyReturn_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls x read plan D p} (input : PaidInput s v pos ls (.measured x read plan) D p)
    (L : Bool → Layer s.k) (positive : ∀ i, 0<total i D.reserve) (report : FineSurvey.Report s.k)
    (facts : FineSurvey.Facts s D p L ((bankUnits s pos).local s.buyer v) report)
    (f : Program n) (level : 3052≤b) {base fee : ℕ} (two : 2≤base) (large : 512*DivisionData.factor (b:=b)≤fee)
    {o q} (path : Completes v (fineSurveyReturn s pos ls D p L report b) o q) :
    Checks b f v (5/6) base fee (ordinary s) o q := by
  have observed := facts.branch
  cases h : report.survey.decision with
  | invalid => rw [h] at observed; exact observed.elim
  | original i t =>
    rw [h] at observed
    let pair := booked report.survey.tests (winner report.survey.readings i)
    let r := firstBuyer s
    let a := (side pair t.left).parent
    have source : (FineSurvey.papers p report pair.trial).stock a = D.stock (name pair.trial r a) :=
      FineTrial.stock _ D s.graph s.incumbent r pair.trial _ _ _ _ (facts.trials pair.trial) a
    exact surveyOriginalAt_checked f v input pair i t (exp:=1001) le_rfl (by omega) _ _ source observed.2 large
      (by rw [fineSurveyReturn,h] at path; exact path)
  | funded w t =>
    apply relax_checks f v (by norm_num : (1/2:ℝ)≤5/6) two
    exact fineFunded_checked s pos v unit input L report facts w t h f level large
      (by simpa only [fineSurveyReturn,h] using path)
  | small =>
    rw [h] at observed
    apply relax_checks f v (le_rfl (a:=(5/6:ℝ))) two
    exact fineQuiet_checked s pos v unit input report.choices (FineSurvey.height (firstBuyer s) L)
      report.survey.tests report.survey.readings positive facts.trials (congrFun facts.firstEq) f (by omega) large
      (fun i => (observed i).2) facts.short facts.fees (by simpa only [fineSurveyReturn,h] using path)

end
end Cake.SingleLog.Markets
