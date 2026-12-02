import Cake.SingleLog.TrialBackCase
import Cake.SingleLog.SurveyStageReturn

/-! The initial two-trial survey needs no continuation for its funded
branch. Recover the private geometry from the minted slots and run the
funded venue on the current market. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots TrialAudit TrialList Invoices CrossRead FundedTrial Dialogue Recursion
open TrialBack TrialFront Preparation OrdinaryExchange Finset Classical
noncomputable section
variable {n m b : ℕ}

theorem relax_checks {s : Market n} (f : Program n) (v : Fin n → Valuation)
    {ρ σ : ℝ} (ratio : ρ≤σ) {base cap fee : ℕ} (larger : base≤cap) {o q}
    (ok : Checks b f v ρ base fee (ordinary s) o q) : Checks b f v σ cap fee (ordinary s) o q := by
  have cost := Nat.mul_le_mul_right (s.k^2) larger
  cases o with
  | done => exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.trans cost⟩
  | retire child =>
    obtain ⟨ready,correct,live,next,eq,drop,debt,paid⟩ := ok
    exact ⟨ready,correct,live,next,eq,drop.trans (mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _)),debt,paid.trans cost⟩
  | split t next join =>
    obtain ⟨ready,correct,two,live,certs,le,same,debt,paid⟩ := ok
    exact ⟨ready,correct,two,live,certs,le,same,debt,paid.trans (Nat.add_le_add_right cost _)⟩

/-- Mint geometry reused by a later calibrated trial with the same original
stock and fixed table. -/
structure InitialGeometry (s : Market n) (pos : PositiveBank s) (ls : List (Slice s.k))
    (D : ParkingData s.k) (v : Fin n → Valuation) : Prop where
  sounds : ∀ j, Sound (s.localValues v) (mintRemainder s pos ls j)
  base : ∀ i j, D.base i j=total i (s.fixed j)+total i (mintRemainder s pos ls j)
  tiles : ∀ x, let w := atPoint x
    (∑ j,w.cells (mintRemainder s pos ls j))+(∑ j,∑ a : Fin 1000,w.cells (D.stock (a,j)))=w.cells s.bank

theorem input_geometry (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls plan D p} (input : PaidInput s v pos ls plan D p) :
    (bankUnits s pos).local s.buyer v=s.localValues v ∧ InitialGeometry s pos ls D v := by
  have units : bankUnits s pos=actualUnits s.k := by unfold bankUnits actualUnits; congr 1; exact funext unit
  have equal : (bankUnits s pos).local s.buyer v=s.localValues v := units ▸ actual_values s v
  refine ⟨equal,?_⟩
  let C := supplyBank s pos
  let who := firstBuyer s
  have old := (eligible_of_pending input.original.pending).recorded
  have ledger := supply_sound s pos v old
  rw [equal] at ledger
  have mint := input.minted
  unfold SupplyFacts at mint
  rw [equal] at mint
  have indexed := indexed_mint (s.localValues v) C ledger mint.1 mint.2.1
  constructor
  · intro j; unfold mintRemainder; split
    · exact indexed.2.1
    · exact fun c h => by cases h
  · intro i j
    obtain ⟨e,_,eq⟩ := input.started.names
    have orig : D.base i j = s.fixedAmount i j + if j=who then total i (TrialFront.residue C ls) else 0 :=
      congrArg (fun d : ParkingData s.k => d.base i j) eq
    rw [orig,Market.fixedAmount,unit,div_one]
    congr 1
    change (if j=who then total i (TrialFront.residue C ls) else 0) = total i (if j=who then TrialFront.residue C ls else [])
    by_cases eq : j=who <;> simp [eq,total]
  · intro x
    obtain ⟨e,_,eq⟩ := input.started.names
    have total := mintData_conserves (s.localValues v) C ledger ls mint.1 mint.2.1 e (atPoint x)
    have mass (j : Fin s.k) : (atPoint x).cells (mintRemainder s pos ls j) =
        if j=who then (atPoint x).cells (TrialFront.residue C ls) else 0 := by
      unfold mintRemainder
      change (atPoint x).cells (if j=who then TrialFront.residue C ls else [])=_
      by_cases same : j=who <;> simp only [same,if_true,if_false,Content.cells_nil]
    rw [eq]
    simp only [mass,sum_ite_eq',mem_univ,if_true]
    change (atPoint x).cells (TrialFront.residue C ls)+_ = _
    exact (add_comm _ _).trans (total.trans (inRowUnits_content (atPoint x) (bankUnits s pos) s.bank))

theorem same_private_source {k d : ℕ} [NeZero k] (D : ParkingData k) (v : Fin k → Valuation)
    (p : Bool → Paid k d) (r : Fin k) (keep source : Bool)
    (different : keep≠source) (retained : Retained D v keep r (p keep))
    (original : ∀ a, (p source).stock a=D.stock (name source r a)) :
    sourceSlots D keep (p keep) r=(p source).stock := by
  have boolEq : (!keep)=source := by cases keep <;> cases source <;> simp_all
  funext a
  change after D keep (p keep).cuts (name (!keep) r a) = _
  rw [retained.opposite,original,←boolEq]
  cases a <;> rfl

theorem survey_rate_floor {k : ℕ} (P : StockResult k (Fin m)) {N : ℝ} (N1 : 1≤N) :
    (N^3000)⁻¹≤surveyThreshold P N := by
  have low : (N^3000)⁻¹≤1/N^1500 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 (by decide))
  cases P with
  | exact => exact low
  | measured _ _ plan =>
    cases h : plan.fine
    · simp only [surveyThreshold,h,if_false,Bool.false_eq_true,coarseRate,one_div]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ N1)
    · exact (by simpa [surveyThreshold,h] using low)

def surveyFunded (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slice s.k))
    (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s) (tests : Audited s.k)
    (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k)) (b : ℕ) : StageProgram s :=
  let r := firstBuyer s
  (retainedVenue s D (p win.retained) (mintRemainder s pos ls) r r win (booked tests win.witness) out
    (observer tests win.witness) (surveyThreshold plan (scale s.k))).stage b

theorem surveyFunded_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls plan D p} (input : PaidInput s v pos ls plan D p)
    (report : SurveyReport s.k) (facts : SurveyFacts s plan D p ((bankUnits s pos).local s.buyer v) report)
    (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k))
    (decision : report.decision=.funded win out) (f : Program n) (level : 3017≤b)
    {ρ : ℝ} (ratio : 1/2≤ρ) {base fee : ℕ} (two : 2≤base) (large : 512*DivisionData.factor (b:=b)≤fee)
    {z cost} (path : Completes v (surveyFunded s pos ls plan D p report.tests win out b) z cost) :
    Checks b f v ρ base fee (ordinary s) z cost := by
  obtain ⟨equal,geom⟩ := input_geometry s pos v unit input
  have observed := facts.branch
  rw [decision,equal] at observed
  have winFacts := observed.1
  have equipped := input.equipped
  have reports := input.reports win.retained
  rw [equal] at equipped reports
  have same := same_private_source D (s.localValues v) p (firstBuyer s) win.retained
    (booked report.tests win.witness).trial winFacts.independent reports.2 (paid_parent input _)
  let N := scale s.k
  have k1 : 1≤(s.k:ℝ) := by exact_mod_cast s.positive
  have N1 : 1≤N := by dsimp [N,scale]; linarith
  have hi := (reserve_survey_facts pos v input).1.2.1
  apply relax_checks f v ratio two
  apply funded_case s v (eligible_of_pending input.original.pending).recorded D p report.tests (mintRemainder s pos ls)
    (firstBuyer s) (firstBuyer s) (fun i => total i D.reserve) report.readings win out equipped.physical input.original.elementary
    reports.2 reports.1.2.eligible geom.sounds geom.base geom.tiles same observed (survey_rate_floor plan N1)
    (hi.trans (div_le_self (by norm_num) (one_le_pow₀ N1))) level (by omega) f large path

end
end Cake.SingleLog.Markets
