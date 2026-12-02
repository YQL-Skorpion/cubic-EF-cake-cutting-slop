import Cake.SingleLog.TrialFrontTemporaryMarket
import Cake.SingleLog.SurveyStage

/-! The P3 audit and funded-witness search on the temporary reserve. The
threshold uses the whole temporary bank and the interchangeability test
still uses the original reserve. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots TrialAudit Invoices TrialList CrossRead Witness Calibration
open TrialFront TrialBack
open Classical Finset
noncomputable section
variable {n : ℕ}

def resurveyTemp (s : Market n) [NeZero s.k] (D : ParkingData s.k) (L : Bool → Layer s.k) (p : paidReports s) :
    Dialogue (Fin s.k) (SurveyReport s.k) :=
  let r := firstBuyer s
  let N := scale s.k
  let W := fun j => D.stock (withdrawalLayer D,j)
  let c := fun i => total i (temporaryBank D L)
  (plainAudit s.graph p r (fun _ => spare r)).bind fun tests =>
    (TrialBack.inspect p tests W r r c N (1/N^1001) (1/N^1500)).bind fun result =>
      .ret ⟨tests,result.1,result.2⟩

structure TemporarySurveyFacts (s : Market n) [NeZero s.k] (D : ParkingData s.k) (L : Bool → Layer s.k)
    (p : paidReports s) (v : Fin s.k → Valuation) (out : SurveyReport s.k) : Prop where
  tests : TestSpec v p (firstBuyer s) s.graph (fun _ _ _ => False) out.tests
    (fun i => total i D.reserve) (scale s.k) (coarseRate (scale s.k))
  readback : ∀ a i, out.readings a i =
    amount (v i) (p (booked out.tests a).trial).stock (booked out.tests a).left -
    amount (v i) (p (booked out.tests a).trial).stock (booked out.tests a).right
  short : ∀ t i j, s.graph i j → (p t).values i j ≤ (p t).values i ((p t).assignment i)+8*scale s.k*CrossRead.D out.readings i
  branch : DecisionSpec v p out.tests (fun j => D.stock (withdrawalLayer D,j)) (firstBuyer s) (firstBuyer s)
    s.graph (fun i => total i (temporaryBank D L)) (fun i => total i D.reserve) (scale s.k)
    (1/(scale s.k)^1001) (1/(scale s.k)^1500) (fineRate (scale s.k))
    (fun t => slotOwner (firstBuyer s) (p t).assignment) out.readings out.decision

theorem resurveyTemp_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ss d x p0 D original} (plan : PrivatePlan (Fin (slotCount s))) (fine : plan.fine=true)
    (init : PaidInput s v pos ss (.measured x d plan) D original)
    (L : Bool → Layer s.k)
    (cal : Calibrated ((bankUnits s pos).local s.buyer v) D d (firstBuyer s) L s.graph s.incumbent)
    (reports : ∀ t, OnePaid (arrangement (temporaryData D L) t s.graph s.incumbent (firstBuyer s))
      ((bankUnits s pos).local s.buyer v) s.graph (firstBuyer s) (1/scale s.k) (p0 t)) :
    let w := (bankUnits s pos).local s.buyer v
    Dialogue.Checked w (TemporarySurveyFacts s D L p0 w) (8053*s.k^2) (resurveyTemp s D L p0) := by
  intro w
  let r := firstBuyer s
  let N := scale s.k
  let T := temporaryData D L
  let W := fun j => D.stock (withdrawalLayer D,j)
  let b := fun i => total i D.reserve
  let c := fun i => total i (temporaryBank D L)
  have enough : 4≤1000*s.k := by have := init.many; omega
  have dim : 2≤(s.k:ℝ) := by exact_mod_cast init.many
  have eqN : ((1000*s.k:ℕ):ℝ)=N := by simp [N,scale]
  have inputs := reserve_survey_facts pos v init
  simp only [surveyThreshold,surveyWidth,fine,if_true] at inputs
  obtain ⟨⟨tp,tm,ep,em⟩,width,floor⟩ := inputs
  have low : (withdrawalLayer D).val<9 := by unfold withdrawalLayer; split <;> decide
  have Dpos (i) : 0≤b i := total_nonneg w _ init.equipped.physical.reserveSound i
  have bC (i) : b i≤c i := by
    change total i D.reserve≤total i (temporaryBank D L)
    rw [bank_amount w D L cal.cuts i]
    unfold Calibration.reserve
    have nn (t) : 0 ≤ ∑ j, total i ((L t).piece j).left :=
      sum_nonneg (fun j _ => total_nonneg w _ ((cal.cuts t).charts j).1 i)
    linarith only [nn false,nn true]
  have agree (t j) : (p0 t).stock j=D.stock (calibrationOrder (name t r j).1,(name t r j).2) := by
    have eq := congrArg (fun z : Paid s.k (requestCount s.k) => z.stock j) (reports t).1
    exact eq.trans ((by cases j <;> rfl : (record (arrangement T t s.graph s.incumbent r) (1/N)
      (p0 t).posted (p0 t).assignment (p0 t).price (p0 t).cuts).stock j=T.stock (name t r j)).trans (temporary_private D L t r j))
  have smallAddr (t j) : (calibrationOrder (name t r j).1).val<9 := by
    cases t <;> cases j
    · exact (by decide : 5<9)
    · exact (by decide : 4<9)
    · exact (by decide : 7<9)
    · exact (by decide : 6<9)
  have survey := plainAudit_checked w s.graph p0 r (fun _ => spare r) enough (fun _ => (1/N)/2)
    (fun t i => (arrangement T t s.graph s.incumbent r).rowMax i+(1000:ℕ)*(1/N))
    (fun t => deficit (arrangement T t s.graph s.incumbent r)) (fun t => (reports t).2) b (coarseRate N)
  have allowed : (s.k*(4*(1000*s.k)+14)+s.k*(4*(1000*s.k)+14))+
      (size s.k*(s.k*4)+(((s.k+s.k)+s.k*(s.k+s.k))+4*s.k))≤8053*s.k^2 := by
    have bill := inspection_cost _ init.many
    nlinarith [Nat.mul_le_mul_left s.k (show 1≤s.k by have := init.many; omega)]
  apply Dialogue.Checked.larger _ allowed
  unfold resurveyTemp
  apply survey.bind
  intro tests ok
  rw [eqN] at ok
  have test := inspect_checked w p0 tests W r r s.graph (fun _ _ _ => False) c b
    (d:=1/N^1001) (t:=1/N^1500) (e:=fineRate N)
    (fun t => slotOwner r (p0 t).assignment) (fun t => slotOwner_onto _ _) ok
    (fun t => (reports t).2.ledger) (fun j => init.equipped.physical.ledger _)
    (fun t => (reports t).2.eligible) dim rfl tp tm ep em Dpos bC floor
    (fun i j l => width i _ _ low low) (by
      intro t i j l; rw [agree,agree]; exact width i _ _ (smallAddr t j) (smallAddr t l))
  apply (test.bind (n:=0) _ _).larger (by omega)
  intro result got
  exact .ret ⟨ok,got.1,got.2.1,got.2.2.2⟩

end
end Cake.SingleLog.Markets
