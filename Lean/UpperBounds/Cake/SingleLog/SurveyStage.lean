import Cake.SingleLog.PrivateWidths
import Cake.SingleLog.TrialBack
import Cake.SingleLog.SimultaneousAudit

/-! Survey the two actual initial parking trials. Every witness, withdrawal
and transfer in the result comes from this dialogue's own measured pieces. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit TrialList Invoices CrossRead Witness
open NearCubic.Dialogue NearCubic.Recursion
open TrialFront TrialBack Preparation Finset Classical
noncomputable section
variable {n b : ℕ}

structure SurveyReport (k : ℕ) where
  tests : Audited k
  readings : Readings k
  decision : Decision k

def surveyTest (s : Market n) [NeZero s.k] (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s) :
    Dialogue (Fin s.k) (SurveyReport s.k) :=
  let r := firstBuyer s
  let N := scale s.k
  let W := fun j => D.stock (withdrawalLayer D,j)
  let reserve := fun i => total i D.reserve
  (plainAudit s.graph p r (fun _ => spare r)).bind fun tests =>
    (TrialBack.inspect p tests W r r reserve N (1/N^1001) (surveyThreshold plan N)).bind
      fun result => .ret ⟨tests,result.1,result.2⟩

structure SurveyFacts (s : Market n) [NeZero s.k] (plan : stockPlan s) (D : ParkingData s.k)
    (p : paidReports s) (v : Fin s.k → Valuation) (result : SurveyReport s.k) : Prop where
  tests : TestSpec v p (firstBuyer s) s.graph (fun _ _ _ => False) result.tests
    (fun i => total i D.reserve) (scale s.k) (coarseRate (scale s.k))
  readback : ∀ a i, result.readings a i =
    amount (v i) (p (booked result.tests a).trial).stock (booked result.tests a).left -
    amount (v i) (p (booked result.tests a).trial).stock (booked result.tests a).right
  short : ∀ t i j,s.graph i j → (p t).values i j ≤ (p t).values i ((p t).assignment i)+
    8*scale s.k*CrossRead.D result.readings i
  branch : DecisionSpec v p result.tests (fun j => D.stock (withdrawalLayer D,j)) (firstBuyer s) (firstBuyer s)
    s.graph (fun i => total i D.reserve) (fun i => total i D.reserve) (scale s.k) (1/(scale s.k)^1001)
    (surveyThreshold plan (scale s.k)) (surveyWidth plan (scale s.k))
    (fun t => slotOwner (firstBuyer s) (p t).assignment) result.readings result.decision

private theorem cost_bound {k : ℕ} (hk : 2≤k) :
    (k*(4*(1000*k)+14)+k*(4*(1000*k)+14))+
    (size k*(k*4)+(((k+k)+k*(k+k))+4*k)) ≤ 8053*k^2 := by
  have paid := inspection_cost k hk
  nlinarith [Nat.mul_le_mul_left k (show 1≤k by omega)]

theorem surveyTest_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls plan D p} (audit : PaidInput s v pos ls plan D p) :
    let w := (bankUnits s pos).local s.buyer v
    Checked w (SurveyFacts s plan D p w) (8053*s.k^2) (surveyTest s plan D p) := by
  intro w
  let r := firstBuyer s
  let N := scale s.k
  let W := fun j => D.stock (withdrawalLayer D,j)
  let reserve := fun i => total i D.reserve
  have enough : 4≤1000*s.k := by have := s.positive; omega
  have dim : 2≤(s.k:ℝ) := by exact_mod_cast audit.many
  have eqN : ((1000*s.k:ℕ):ℝ)=N := by simp [N,scale]
  have inputs := reserve_survey_facts pos v audit
  obtain ⟨⟨tp,tm,ep,em⟩,width,floor⟩ := inputs
  have low : (withdrawalLayer D).val<9 := by unfold withdrawalLayer; split <;> decide
  have privateName (t j) : (name t r j).1.val<9 := by cases j <;> cases t <;> simp [name,cash,templateLayer]
  have agree (t j) : (p t).stock j = D.stock (name t r j) := by
    have ref := (audit.reports t).1.1
    have eq := congrArg (fun z : Paid s.k (requestCount s.k) => z.stock j) ref
    exact eq.trans (by cases j <;> rfl)
  have reserve0 (i) : 0≤reserve i := total_nonneg w _ audit.equipped.physical.reserveSound i
  let q := coarseRate N
  let inspected := plainAudit_checked w s.graph p r (fun _ => spare r) enough (fun _ => (1/N)/2)
    (fun t i => (arrangement D t s.graph s.incumbent r).rowMax i+(1000:ℕ)*(1/N))
    (fun t => deficit (arrangement D t s.graph s.incumbent r))
    (fun t => (audit.reports t).1.2) reserve q
  apply Checked.larger _ (cost_bound audit.many)
  unfold surveyTest
  apply inspected.bind
  intro tests valid
  rw [eqN] at valid
  have probe := inspect_checked w p tests W r r s.graph (fun _ _ _ => False) reserve reserve
    (d:=1/N^1001) (t:=surveyThreshold plan N) (e:=surveyWidth plan N)
    (fun t => slotOwner r (p t).assignment) (fun t => slotOwner_onto _ _) valid
    (fun t => (audit.reports t).1.2.ledger) (fun j => audit.equipped.physical.ledger _)
    (fun t => (audit.reports t).1.2.eligible) dim rfl tp tm ep em reserve0 (fun _ => le_rfl)
    floor (fun i j l => width i _ _ low low) (by
      intro t i j l; rw [agree,agree]; exact width i _ _ (privateName t j) (privateName t l))
  apply (probe.bind (n:=0) _ _).larger (by omega)
  intro result h
  exact .ret ⟨valid,h.1,h.2.1,h.2.2.2⟩

end
end Cake.SingleLog.Markets
