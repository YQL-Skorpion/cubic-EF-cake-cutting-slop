import Cake.SingleLog.TrialFrontQuiet
import Cake.SingleLog.TrialFrontTemporaryAlarm
import Cake.SingleLog.TrialBackSurveyReturn

/-! The actual calibration stage. Its two callbacks receive, respectively, a
funded temporary survey and the two calibrated layers of the original stock. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit Invoices TrialList CrossRead Witness Calibration Dialogue
open TrialFront TrialBack Preparation Classical Finset
noncomputable section
variable {n b : ℕ} {s : Market n}

abbrev TempFund (s : Market n) := (Bool → Layer s.k) → paidReports s → SurveyReport s.k → StageProgram s

def tempSource (s : Market n) (w : Listed (PrivateParent s.k)) (out : OriginalPiece s.k) : TrialFront.Address s.k :=
  let a := name w.trial (firstBuyer s) (side w out.left).parent
  (calibrationOrder a.1,a.2)

def tempReturn (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (L : Bool → Layer s.k) (p : paidReports s) (report : SurveyReport s.k)
    (b : ℕ) (fund : TempFund s) (next : (Bool → Layer s.k) → StageProgram s) : StageProgram s :=
  match report.decision with
  | .invalid => .ret (.done (fun _ => ∅))
  | .funded .. => fund L p report
  | .original i obs => surveyOriginalAt s pos ss D (tempSource s (booked report.tests (winner report.readings i)) obs) obs b
  | .small => quietTemp s pos b ss D L p (next L)

def afterCalibration (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (b : ℕ) (fund : TempFund s) (next : (Bool → Layer s.k) → StageProgram s) :
    TemporaryReport s.k → StageProgram s
  | .discrepancy L c _ _ => calibrationAlarm s pos b ss D L c
  | .surveyed _ (.difference t _ _ mark) => paymentAlarmOn s pos b ss D (temporaryAddress (s:=s) t (firstBuyer s)) mark
  | .surveyed L (.pass p) => ((resurveyTemp s D L p).inUnits s.buyer (bankUnits s pos)).bind
      (fun rep => tempReturn s pos ss D L p rep b fund next)
  | _ => .ret (.done (fun _ => ∅))

def calibrateStage (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (d : Fin s.k → ℝ) (b : ℕ) (fund : TempFund s)
    (next : (Bool → Layer s.k) → StageProgram s) : StageProgram s :=
  ((surveyTemp D d s.graph s.incumbent (firstBuyer s)).inUnits s.buyer (bankUnits s pos)).bind
    (afterCalibration s pos ss D b fund next)

abbrev TempHonest (s : Market n) [NeZero s.k] (w : Fin s.k → Valuation) (D : ParkingData s.k)
    (L : Bool → Layer s.k) (p : paidReports s) : Prop := ∀ t,
  OnePaid (arrangement (temporaryData D L) t s.graph s.incumbent (firstBuyer s)) w s.graph (firstBuyer s)
    (1/scale s.k) (p t) ∧ Retained (temporaryData D L) w t (firstBuyer s) (p t)

theorem tempSource_eq [NeZero s.k] {v : Fin s.k → Valuation} {D : ParkingData s.k} {L p}
    (honest : TempHonest s v D L p) (w : Listed (PrivateParent s.k)) (o : OriginalPiece s.k) :
    (p w.trial).stock (side w o.left).parent=D.stock (tempSource s w o) := by
  let a := (side w o.left).parent
  have eq := congrArg (fun z : Paid s.k (requestCount s.k) => z.stock a) (honest w.trial).1.1
  exact eq.trans ((by cases a <;> rfl : (record (arrangement (temporaryData D L) w.trial s.graph s.incumbent (firstBuyer s))
    (1/scale s.k) (p w.trial).posted (p w.trial).assignment (p w.trial).price (p w.trial).cuts).stock a=
    (temporaryData D L).stock (name w.trial (firstBuyer s) a)).trans (temporary_private D L w.trial (firstBuyer s) a))

set_option maxRecDepth 5000 in
theorem calibrateStage_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation) (pos : PositiveBank s)
    {ss x d pp D original} (fine : pp.fine=true) (input : PaidInput s v pos ss (.measured x d pp) D original)
    (fund : TempFund s) (next : (Bool → Layer s.k) → StageProgram s) (level : 1004≤b)
    {ρ : ℝ} (rho : 0≤ρ) {base fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee)
    (pay : let w := (bankUnits s pos).local s.buyer v
      ∀ L p, Calibrated w D d (firstBuyer s) L s.graph s.incumbent → CalibrationInputs w D d → TempHonest s w D L p → ∀ report,
      TemporarySurveyFacts s D L p w report → (∃ win out, report.decision=.funded win out) →
      ∀ o q, Completes v (fund L p report) o q → Checks b f v ρ base fee (ordinary s) o q)
    (go : let w := (bankUnits s pos).local s.buyer v
      ∀ L, Calibrated w D d (firstBuyer s) L s.graph s.incumbent → CalibrationInputs w D d →
        RelativeBounds s.k d L → ∀ o q, Completes v (next L) o q → Checks b f v ρ base fee (ordinary s) o q)
    {o q} (path : Completes v (calibrateStage s pos ss D d b fund next) o q) :
    Checks b f v ρ (4020+(8053+base)) fee (ordinary s) o q := by
  let old := eligible_of_pending input.original.pending
  let w := (bankUnits s pos).local s.buyer v
  let r := firstBuyer s
  have scaleEq : slotScale s=scale s.k := by simp [slotScale,scale]
  have raw := calibration_inputs w (supplyBank s pos) (supply_sound s pos v old.recorded) (supply_unit s pos)
    ss x d pp s.fixedAmount r D input.started (by change 1000*s.k-1+1=1000*s.k; have := s.positive; omega)
    (by simpa only [SupplyFacts,scaleEq] using input.minted) (by simpa only [supplyAlarm,scaleEq] using input.quiet)
  obtain ⟨result,cost,rem,front,more,rfl⟩ := (Completes.bind_iff _).mp path
  have run := Completes.of_inUnits s.buyer (bankUnits s pos) v _ front
  obtain ⟨observed,bill⟩ := run.checked (surveyTemp_checked w D d s.graph s.incumbent r raw input.equipped input.many input.original.feasible)
  apply checks_prepend (ordinary s) f v bill
  cases result with
  | malformed => exact observed.elim
  | discrepancy L c i j =>
    exact calibrationAlarm_checked f v old pos ss x d pp r r input.minted D input.started
      input.equipped L observed.1 c i j observed.2 (by omega) large more
  | surveyed L outcome =>
    obtain ⟨cal,truth⟩ := observed
    cases outcome with
    | malformed => exact truth.elim
    | difference t i a mark =>
      have ok := temporaryAlarm_checked (ρ:=ρ) (base:=base) f v old pos ss _ input.minted D r r input.started
        input.equipped L t i a mark truth (by omega) large more
      exact relax_checks f v le_rfl (by omega) ok
    | pass p =>
      obtain ⟨report,cost,rem,query,branch,rfl⟩ := (Completes.bind_iff _).mp more
      obtain ⟨survey,used⟩ := (Completes.of_inUnits s.buyer (bankUnits s pos) v _ query).checked
        (resurveyTemp_checked s pos v pp fine input L cal (fun t => (truth t).1))
      apply checks_prepend (ordinary s) f v used
      have branchFacts := survey.branch
      cases h : report.decision with
      | invalid => rw [h] at branchFacts; exact branchFacts.elim
      | funded win out => exact pay L p cal raw truth report survey ⟨win,out,h⟩ _ _ (by simpa only [tempReturn,h] using branch)
      | small =>
        exact quietTemp_checked f v pos input L p cal raw truth report survey h _ (by omega) rho large
          (go L cal raw) (by simpa only [tempReturn,h] using branch)
      | original i obs =>
        rw [h] at branchFacts
        let test := booked report.tests (winner report.readings i)
        exact surveyOriginalAt_checked f v input test i obs (exp:=1001) le_rfl (by omega)
          (p test.trial).stock _ (tempSource_eq truth test obs) branchFacts.2 large (by simpa only [tempReturn,h] using branch)

end
end Cake.SingleLog.Markets
