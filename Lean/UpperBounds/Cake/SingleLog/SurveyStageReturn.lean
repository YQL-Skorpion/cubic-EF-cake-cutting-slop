import Cake.SingleLog.SurveyStage
import Cake.SingleLog.SurveyOriginal

/-! The first survey resolves macroscopic discrepancies and quiet comparable
trials. Its two remaining continuations have the actual funded transcript or
a fine-stock plan with a quiet audit. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit TrialList Invoices CrossRead Witness
open NearCubic.Dialogue NearCubic.Recursion
open TrialFront TrialBack Preparation Finset Classical
noncomputable section
variable {n b : ℕ}

abbrev SurveyTail (n : ℕ) := (s : Market n) → PositiveBank s → List (Slots.Slice s.k) → stockPlan s →
  ParkingData s.k → paidReports s → SurveyReport s.k → StageProgram s

def needsSurveyTail {s : Market n} (plan : stockPlan s) (out : SurveyReport s.k) : Prop :=
  match out.decision with
  | .funded .. => True
  | .small => match plan with
    | .exact _ => False
    | .measured _ _ p => p.fine=true
  | _ => False

def surveyReturn (s : Market n) (pos : PositiveBank s) (ls : List (Slots.Slice s.k)) (plan : stockPlan s)
    (D : ParkingData s.k) (p : paidReports s) (report : SurveyReport s.k) (b : ℕ) (ρ : ℝ)
    (tail : SurveyTail n) : StageProgram s := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact match report.decision with
    | .original i o => surveyOriginal s pos ls D (booked report.tests (winner report.readings i)) o b
    | .invalid => .ret (.done (fun _ => ∅))
    | .funded .. => tail s pos ls plan D p report
    | .small => match plan with
      | .exact _ =>
        let z := paidPlacement s pos ls D (firstBuyer s) false (p false)
        .ret (.done (z.market.exactAllocation (p false).assignment (nullGrant z.market)))
      | .measured _ _ pp => if pp.fine then tail s pos ls plan D p report else comparableAfterAudit s pos ls D p b ρ

def surveyStage (b : ℕ) (ρ : ℝ) (tail : SurveyTail n) : PaidTail n :=
  fun s pos ls plan D p => by
    letI : NeZero s.k := ⟨s.positive.ne'⟩
    exact ((surveyTest s plan D p).inUnits s.buyer (bankUnits s pos)).bind
      (fun report => surveyReturn s pos ls plan D p report b ρ tail)

theorem surveyStage_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s)
    (ls : List (Slots.Slice s.k)) (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s)
    (v : Fin n → Valuation) (unit : ∀ i,total i s.bank=1) (input : PaidInput s v pos ls plan D p)
    (f : Program n) (level : 3179≤b) {ρ : ℝ} (ratio : 5/6≤ρ)
    {base fee : ℕ} (two : 2≤base) (large : 512*DivisionData.factor (b:=b)≤fee) (tail : SurveyTail n)
    (remaining : ∀ report, needsSurveyTail plan report →
      SurveyFacts s plan D p ((bankUnits s pos).local s.buyer v) report → ∀ z cost,
      Completes v (tail s pos ls plan D p report) z cost → Checks b f v ρ base fee (ordinary s) z cost)
    {o q} (path : Completes v (surveyStage b ρ tail s pos ls plan D p) o q) :
    Checks b f v ρ (8053+base) fee (ordinary s) o q := by
  obtain ⟨report,queries,rest,inspect,more,rfl⟩ := (Completes.bind_iff _).mp path
  have localRun := Completes.of_inUnits s.buyer (bankUnits s pos) v _ inspect
  obtain ⟨checked,billed⟩ := localRun.checked (surveyTest_checked s pos v input)
  apply checks_prepend (ordinary s) f v billed
  let N := scale s.k
  have N0 : 0≤N := by dsimp [N,scale]; positivity
  have decision := checked.branch
  cases h : report.decision with
  | invalid =>
    rw [h] at decision
    exact decision.elim
  | original i obs =>
    rw [h] at decision
    apply surveyOriginal_checked f v input (booked report.tests (winner report.readings i)) i obs
      (exp:=1001) le_rfl (by omega) decision.2 large
    simpa only [surveyReturn,h] using more
  | funded money transfer =>
    exact remaining report (by simp [needsSurveyTail,h]) checked _ _ (by simpa only [surveyReturn,h] using more)
  | small =>
    rw [h] at decision
    cases plan with
    | exact cover =>
      have zero (i) : total i D.reserve=0 := by
        obtain ⟨e,_,eq⟩ := input.started.names
        rw [eq]; rfl
      have good : NearCubic.Matching.NearFavorite s.graph (p false).values (p false).assignment 0 := by
        intro i j edge
        have mark := (decision i).2
        dsimp only at mark
        rw [zero i,mul_zero] at mark
        have vanishes := le_antisymm mark (abs_nonneg _)
        simpa only [vanishes,mul_zero,add_zero] using checked.short false i j edge
      exact (input.unfinished ⟨false,zero,good⟩).elim
    | measured x reads pp =>
      cases fine : pp.fine with
      | true =>
        exact remaining report (by simp [needsSurveyTail,h,fine]) checked _ _
          (by simpa only [surveyReturn,h,fine,if_true] using more)
      | false =>
        have small (i j) (edge : s.graph i j) := (checked.short false i j edge).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (decision i).2 (by linarith : 0≤8*N)))
        have audit := comparableAfterAudit_checked s pos v unit ls x reads pp fine D p input (by
          intro i j edge
          have hd := small i j edge
          simpa only [surveyThreshold,fine,Bool.false_eq_true,if_false,N,scale,mul_assoc] using hd)
          f level ratio large (show Completes v (comparableAfterAudit s pos ls D p b ρ) o rest by
            simpa only [surveyReturn,h,fine,Bool.false_eq_true,if_false] using more)
        have pad := checks_prepend (ordinary s) f v (extra:=base-2) (a:=0) (Nat.zero_le _) audit
        simpa only [Nat.zero_add,Nat.sub_add_cancel two] using pad

end
end Cake.SingleLog.Markets
