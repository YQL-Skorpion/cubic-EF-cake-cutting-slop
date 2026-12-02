import Cake.SingleLog.TrialBackSurveyReturn
import Cake.SingleLog.TrialFrontTemporarySurvey

/-! The calibrated staging bank contains both layers of shaved prefixes.
A funded temporary survey retires or divides on that very bank, retaining
the unaffected private parents of the opposite temporary trial. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots TrialAudit TrialList Invoices CrossRead FundedTrial Dialogue Recursion Calibration
open TrialBack TrialFront Preparation OrdinaryExchange Finset Classical
noncomputable section
variable {n b : ℕ}

def temporaryFunded (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slice s.k))
    (D : ParkingData s.k) (L : Bool → Layer s.k) (p : paidReports s) (tests : Audited s.k)
    (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k)) (b : ℕ) : StageProgram s :=
  let r := firstBuyer s
  let x := retainedVenue s (temporaryData D L) (p win.retained) (mintRemainder s pos ls) r r win
    (booked tests win.witness) out (observer tests win.witness) (1/(scale s.k)^1500)
  (x.withReserve (temporaryBank D L)).stage b

theorem temporaryFunded_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls plan D original} (input : PaidInput s v pos ls plan D original)
    (L : Bool → Layer s.k) (p : paidReports s)
    (cal : Calibrated ((bankUnits s pos).local s.buyer v) D (fun i => total i D.reserve) (firstBuyer s) L s.graph s.incumbent)
    (paid : ∀ a, OnePaid (arrangement (temporaryData D L) a s.graph s.incumbent (firstBuyer s))
      ((bankUnits s pos).local s.buyer v) s.graph (firstBuyer s) (1/scale s.k) (p a) ∧
      Retained (temporaryData D L) ((bankUnits s pos).local s.buyer v) a (firstBuyer s) (p a))
    (report : SurveyReport s.k) (facts : TemporarySurveyFacts s D L p ((bankUnits s pos).local s.buyer v) report)
    (win : Result s.k (size s.k)) (out : Transfer s.k (PrivateParent s.k)) (decision : report.decision=.funded win out)
    (f : Program n) (level : 1517≤b) {ρ : ℝ} (ratio : 1/2≤ρ) {base fee : ℕ} (two : 2≤base)
    (large : 512*DivisionData.factor (b:=b)≤fee) {o q}
    (path : Completes v (temporaryFunded s pos ls D L p report.tests win out b) o q) :
    Checks b f v ρ base fee (ordinary s) o q := by
  obtain ⟨equal,geom⟩ := input_geometry s pos v unit input
  let T := temporaryData D L
  let r := firstBuyer s
  have source (a j) : (p a).stock j=T.stock (name a r j) := by
    have eq := (paid a).1.1
    cases j with
    | none => exact congrArg Paid.template eq
    | some j => exact congrArg (fun z : Paid s.k (requestCount s.k) => z.money j) eq
  have originalPhysical := input.equipped.physical
  rw [equal] at cal paid originalPhysical
  have observed := facts.branch
  rw [decision,equal] at observed
  have away : D.anchor.1 ≠ 8 := by
    have h := anchor_outside input.started
    intro eq; rw [eq] at h; contradiction
  have uncut (j) : T.stock (withdrawalLayer T,j)=D.stock (withdrawalLayer D,j) := by
    have clean : calibrationOrder 8=8 := by decide
    simp [T,withdrawalLayer,temporaryData,away,clean,shaved,templateLayer]
  have sameW : (fun j => T.stock (withdrawalLayer T,j)) = fun j => D.stock (withdrawalLayer D,j) := funext uncut
  rw [←sameW] at observed
  have independent := observed.1.independent
  have other := same_private_source T (s.localValues v) p r win.retained (booked report.tests win.witness).trial
    independent (paid _).2 (source _)
  have couponsSound (a) : Sound (s.localValues v) (coupons L a) := by
    intro c hc
    obtain ⟨part,hp,hc⟩ := List.mem_flatten.mp hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact ((cal.cuts a).charts j).1 c hc
  have bankSound : Sound (s.localValues v) (temporaryBank D L) := by
    intro c hc
    rcases List.mem_append.mp hc with before|last
    · exact (List.mem_append.mp before).elim (originalPhysical.reserveSound c) (couponsSound false c)
    · exact couponsSound true c last
  have tiled (y) : (∑ j,(atPoint y).cells (mintRemainder s pos ls j)) +
      (∑ j,∑ a : Fin 1000,(atPoint y).cells (after T win.retained (p win.retained).cuts (a,j)))+
      (atPoint y).cells (temporaryBank D L)=(atPoint y).cells s.bank := by
    rw [add_assoc,temporary_retained_conservation (s.localValues v) D L cal.cuts win.retained _ (paid _).2 ℕ (atPoint y)]
    exact geom.tiles y
  have k1 : 1≤(s.k:ℝ) := by exact_mod_cast s.positive
  have N1 : 1≤scale s.k := by unfold scale; linarith
  apply relax_checks f v ratio two
  apply funded_with_reserve s v (eligible_of_pending input.original.pending).recorded T p report.tests
    (temporaryBank D L) bankSound (mintRemainder s pos ls) r r (fun i => total i D.reserve) report.readings win out
    cal.temporary.physical input.original.elementary (paid _).2 (paid _).1.2.eligible geom.sounds geom.base tiled other observed
    (exp:=1500) (by simp only [scale,one_div]; exact le_rfl) (div_le_self (by norm_num) (one_le_pow₀ N1))
    level (by omega) f large path

end
end Cake.SingleLog.Markets
