import Cake.SingleLog.FineSurvey

namespace Cake.SingleLog.FineSurvey
open NearCubic Physical Stage Slots TrialAudit TrialList Invoices CrossRead Witness Calibration Dialogue
open TrialFront TrialBack Markets Finset Classical
noncomputable section
set_option maxRecDepth 6000
variable {n : ℕ}

theorem coupons_of_relative (s : Market n) [NeZero s.k] {w D b L}
    (cal : Calibrated w D b (firstBuyer s) L s.graph s.incumbent)
    (actual : ∀ i,total i D.reserve=b i)
    (relative : ∀ i, 0<b i ∧ Calibration.reserve b L i ≤ 4*(s.k:ℝ)*b i ∧
      ∀ t, b i ≤ total i (L t).anchor.left ∧ total i (L t).anchor.left ≤ Calibration.reserve b L i) :
    Coupons s D L w := by
  let r := firstBuyer s
  have couponAt := final_coupon w D b r L s.graph s.incumbent cal relative
  have labels (t) : charts (D.stock (name t r none)) (fun j => D.stock (name t r (.some j))) =
      (fun a => D.stock (name t r a)) := by funext a; cases a <;> rfl
  refine ⟨fun i => (show 0<total i D.reserve by rw [actual]; exact (relative i).1),fun t i => (labels t) ▸ (couponAt t i).1,
    fun t i => (couponAt t i).2.2.1,?_,?_⟩
  · intro t
    have h := (couponAt t r).2
    rw [h.2.1] at h
    exact ⟨h.1,h.2.2.1⟩
  · intro t i
    change total i D.reserve ≤ _ ∧ _ ≤ _*total i D.reserve
    rw [actual]; exact (couponAt t i).2.2.2.2

def testCost (k : ℕ) := ((k*(4*(1000*k)+14)+k*(4*(1000*k)+14))+
  (feeCost k (1000*k)+feeCost k (1000*k)))+(size k*(k*4)+(((k+k)+k*(k+k))+4*k))

theorem total_cost (k : ℕ) (two : 2≤k) :
    FineTrial.cost k+(FineTrial.cost k+testCost k)≤1000000*k^2 := by
  have pos : 0<k := by omega
  have probe := private_search_cost pos 3006
  have fee := private_search_cost pos 3020
  have short := localize_rows_cost pos
  have cross := inspection_cost k two
  have row : 2*(Nat.log 2 ((1000*k)^3020)+2)+(4*(1000*k)+16) ≤ 170000*k := by omega
  have ferr := Nat.mul_le_mul_left k row
  have sq := Nat.mul_le_mul_left k (show 1≤k by omega)
  unfold FineTrial.cost testCost feeCost
  nlinarith

theorem test_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x d plan D p} (input : PaidInput s v pos ls (.measured x d plan) D p) (fine : plan.fine=true)
    (L : Bool → Layer s.k) (cal : Coupons s D L ((bankUnits s pos).local s.buyer v))
    (choices : Bool → FineTrial.Result s.k)
    (ready : ∀ t, FineTrial.Facts ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent (firstBuyer s) t
      (p t) (reserve D) (height (firstBuyer s) L t) (choices t)) :
    Checked ((bankUnits s pos).local s.buyer v) (Facts s D p L ((bankUnits s pos).local s.buyer v))
      (testCost s.k) (test s D p L choices) := by
  let w := (bankUnits s pos).local s.buyer v
  let r := firstBuyer s
  let N := scale s.k
  let ps := fun t => FineTrial.paper (p t) (choices t)
  let Ds := fun t => FineTrial.layout D (choices t)
  let tag := fun t => FineTrial.marks s.graph (p t) (height r L t) (choices t)
  let Z := fun t i => coupon r i (L t)
  have dim : 2≤(s.k:ℝ) := by exact_mod_cast input.many
  have eqN : ((1000*s.k:ℕ):ℝ)=N := by simp [N,scale]
  have N1 : 1≤N := by dsimp [N,scale]; linarith
  have N0 : 0<N := by linarith
  have privateEq (t) : (ps t).stock=fun a => D.stock (name t r a) := by
    funext a; exact FineTrial.stock w D s.graph s.incumbent r t (p t) _ _ _ (ready t) a
  have widthData := reserve_survey_facts pos v input
  simp only [surveyWidth,fine,if_true] at widthData
  obtain ⟨_,width,floor⟩ := widthData
  have privateName (t a) : (name t r a).1.val<9 := by cases a <;> cases t <;> simp [name,cash,templateLayer]
  have low : (withdrawalLayer D).val<9 := by unfold withdrawalLayer; split <;> decide
  have inspected := feesForBoth_recorded w s.graph tag ps r (fun _ => spare r) (fun _ => (1/N)/2)
    (fun t i => (arrangement (Ds t) t s.graph s.incumbent r).rowMax i+1000*(1/N))
    (fun t => deficit (arrangement (Ds t) t s.graph s.incumbent r)) (fun t => (ready t).actual.2)
    (reserve D) Z dim (by simp) cal.positive (fun t i => privateEq t ▸ cal.good t i)
    (fun t i => (cal.size t i) ▸ (cal.length t).1) (fun t i => (cal.value t i).1)
    (fun t i => (cal.size t i) ▸ (cal.length t).2)
    (by intro t i j g mark; rw [eqN,cal.size]; exact (ready t).margins i j g mark)
    (fun t => FineTrial.first (choices t)) (by intro t i z e; rw [eqN]; exact (ready t).firstOK i z e)
  apply inspected.bind
  rintro tests ⟨ok,firstEq⟩
  rw [eqN] at ok
  have mono {i j : ℕ} (ij : i≤j) : 1/N^j≤1/N^i :=
    one_div_le_one_div_of_le (pow_pos N0 _) (pow_le_pow_right₀ N1 ij)
  have thresholdEq : threshold s.k=1/N^3035 := by
    change (1/N^3000)/N^35=_; rw [div_div,←pow_add]
  have tsmall : threshold s.k≤1/N^1200 := thresholdEq.trans_le (mono (by decide : 1200≤3035))
  have held := inspect_checked w ps tests (fun j => D.stock (withdrawalLayer D,j)) r r s.graph tag (reserve D) (reserve D)
    (d:=1/N^1001) (t:=threshold s.k) (e:=fineRate N)
    (fun t => slotOwner r (ps t).assignment) (fun t => slotOwner_onto _ _) ok
    (fun t => (ready t).actual.2.ledger) (fun j => input.equipped.physical.ledger _) (fun t => (ready t).actual.2.eligible)
    dim rfl (by rw [thresholdEq]; positivity) tsmall
    (by unfold fineRate coarseRate; positivity)
    (by rw [thresholdEq]; unfold fineRate coarseRate; rw [div_div,←pow_add,div_div,←pow_add]; exact mono (by decide))
    (fun i => (cal.positive i).le) (fun _ => le_rfl) floor (fun i j l => width i _ _ low low)
    (fun t i j l => by rw [privateEq]; exact width i _ _ (privateName t j) (privateName t l))
  apply held.bind (n:=0)
  rintro pair ⟨_,short,fees,branch⟩
  exact .ret ⟨ready,firstEq,short,fees,branch⟩

theorem run_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x d plan D p} (input : PaidInput s v pos ls (.measured x d plan) D p) (fine : plan.fine=true)
    (L : Bool → Layer s.k) (cal : Coupons s D L ((bankUnits s pos).local s.buyer v)) :
    let w := (bankUnits s pos).local s.buyer v
    Checked w (fun result => ∃ out, result=some out ∧ Facts s D p L w out)
      (1000000*s.k^2) (run s D p L) := by
  intro w
  let r := firstBuyer s
  have trial (t) := by
    have rows := FineLayout.probe_rows pos v input fine t
    have orig := input.reports t
    have same : (p t).stock=fun a => D.stock (name t r a) := by
      funext a
      have h := congrArg (fun paid : FineTrial.Ledger s.k => paid.stock a) orig.1.1
      exact h.trans (by cases a <;> rfl)
    exact FineTrial.checked w D s.graph s.incumbent r t (p t) (reserve D)
      (fun i => coupon r i (L t)) (height r L t) (by exact_mod_cast input.many) orig.1 orig.2
      cal.positive (cal.length t).1 (cal.length t).2 (fun i => (cal.value t i).2) (cal.size t)
      (fun i => same ▸ cal.good t i) rows.far rows.zeroLeft rows.zeroRight (FineLayout.inputs pos v input t)
  apply Checked.larger _ (total_cost _ input.many)
  apply (trial false).bind
  rintro _ ⟨left,rfl,hl⟩
  apply (trial true).bind
  rintro _ ⟨right,rfl,hr⟩
  have joined (t : Bool) : FineTrial.Facts w D s.graph s.incumbent r t (p t) (reserve D) (height r L t)
      (if t then right else left) := by cases t <;> assumption
  exact (test_checked s pos v input fine L cal _ joined).bind (n:=0) _ (fun out h => .ret ⟨out,rfl,h⟩)

end
end Cake.SingleLog.FineSurvey
