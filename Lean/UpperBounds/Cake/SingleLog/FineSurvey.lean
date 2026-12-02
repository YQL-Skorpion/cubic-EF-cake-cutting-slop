import Cake.SingleLog.FineTrial
import Cake.SingleLog.FineLayoutInputs
import Cake.SingleLog.FineLayoutProbe
import Cake.SingleLog.TrialFrontCalibrationRun
import Cake.SingleLog.SurveyStage
import Cake.NearCubic.StageBudget

/-! The two final paid trials are audited together against the original
reserve. The report retains which physical placement actually paid each bill. -/
namespace Cake.SingleLog.FineSurvey
open NearCubic Physical Stage Slots TrialAudit TrialList Invoices CrossRead Witness Calibration Dialogue
open TrialFront TrialBack Markets Finset Classical
noncomputable section
set_option maxRecDepth 5000
variable {n : ℕ}

structure Report (k : ℕ) where
  choices : Bool → FineTrial.Result k
  survey : SurveyReport k

abbrev reserve (D : ParkingData n) := fun i => total i D.reserve
abbrev height (r : Fin n) (L : Bool → Layer n) (t : Bool) := total r (L t).anchor.left
abbrev threshold (k : ℕ) := (1/(scale k)^3000)/(scale k)^35
abbrev papers {s : Market n} (p : paidReports s) (out : Report s.k) :=
  fun t => FineTrial.paper (p t) (out.choices t)
abbrev marks {s : Market n} (p : paidReports s) (L : Bool → Layer s.k) (out : Report s.k) :=
  fun t => FineTrial.marks s.graph (p t) (height (firstBuyer s) L t) (out.choices t)

structure Facts (s : Market n) [NeZero s.k] (D : ParkingData s.k) (p : paidReports s)
    (L : Bool → Layer s.k) (w : Fin s.k → Valuation) (out : Report s.k) : Prop where
  trials : ∀ t, FineTrial.Facts w D s.graph s.incumbent (firstBuyer s) t (p t)
    (reserve D) (height (firstBuyer s) L t) (out.choices t)
  firstEq : out.survey.tests.first=fun t => FineTrial.first (out.choices t)
  short : ∀ t i j, s.graph i j → (papers p out t).values i j ≤
    (papers p out t).values i ((papers p out t).assignment i)+8*scale s.k*CrossRead.D out.survey.readings i
  fees : (∃ i, threshold s.k*reserve D i < CrossRead.D out.survey.readings i) ∨
    (∀ a, out.survey.tests.first a=none) ∧ ∀ t i j, s.graph i j → marks p L out t i j →
      ((1/(scale s.k)^3000)/(scale s.k)^23)*reserve D i ≤
      (papers p out t).values i ((papers p out t).assignment i)-(papers p out t).values i j
  branch : DecisionSpec w (papers p out) out.survey.tests (fun j => D.stock (withdrawalLayer D,j))
    (firstBuyer s) (firstBuyer s) s.graph (reserve D) (reserve D) (scale s.k) (1/(scale s.k)^1001)
    (threshold s.k) (fineRate (scale s.k)) (fun t => slotOwner (firstBuyer s) (papers p out t).assignment)
    out.survey.readings out.survey.decision

structure Coupons (s : Market n) [NeZero s.k] (D : ParkingData s.k) (L : Bool → Layer s.k)
    (w : Fin s.k → Valuation) : Prop where
  positive : ∀ i, 0<reserve D i
  good : ∀ t i, Good w (firstBuyer s) i (fun a => D.stock (name t (firstBuyer s) a))
      (coupon (firstBuyer s) i (L t))
  size : ∀ t i, ref (coupon (firstBuyer s) i (L t))=height (firstBuyer s) L t
  length : ∀ t, 0<height (firstBuyer s) L t ∧ height (firstBuyer s) L t ≤ (1/scale s.k)/2
  value : ∀ t i, reserve D i≤val (coupon (firstBuyer s) i (L t)) ∧
      val (coupon (firstBuyer s) i (L t))≤4*(s.k:ℝ)*reserve D i

def test (s : Market n) [NeZero s.k] (D : ParkingData s.k) (p : paidReports s) (L : Bool → Layer s.k)
    (choices : Bool → FineTrial.Result s.k) : Dialogue (Fin s.k) (Report s.k) :=
  let r := firstBuyer s
  let N := scale s.k
  let reports := fun t => FineTrial.paper (p t) (choices t)
  let tag := fun t => FineTrial.marks s.graph (p t) (height r L t) (choices t)
  let first := fun t => FineTrial.first (choices t)
  (feesForBoth s.graph tag reports r (fun _ => spare r) (1000*s.k) (reserve D)
    (fun t i => coupon r i (L t)) first).bind fun probes =>
      (TrialBack.inspect reports probes (fun j => D.stock (withdrawalLayer D,j)) r r
        (reserve D) N (1/N^1001) (threshold s.k)).bind fun pair =>
          .ret ⟨choices,⟨probes,pair.1,pair.2⟩⟩

def run (s : Market n) [NeZero s.k] (D : ParkingData s.k) (p : paidReports s) (L : Bool → Layer s.k) :
    Dialogue (Fin s.k) (Option (Report s.k)) :=
  let r := firstBuyer s
  let trial := fun t : Bool => FineTrial.run D s.graph s.incumbent r t (p t) (reserve D)
    (fun i => coupon r i (L t)) (height r L t)
  (trial false).bind fun a => (trial true).bind fun b =>
    match a,b with
    | some left,some right => (test s D p L (fun t => if t then right else left)).bind fun out => .ret (some out)
    | _,_ => .ret none

end
end Cake.SingleLog.FineSurvey
