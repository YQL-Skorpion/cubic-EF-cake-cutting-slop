import Cake.SingleLog.PaidMarket
import Cake.SingleLog.TrialFrontAlarm

/-! The two pricing trials are genuine subprograms of a single ordinary
market stage. A discrepant invoice splits the original bank. Either trial
can finish directly when its paid labels are favorites and its reserve is null. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.Dialogue NearCubic.Recursion
open NearCubic.TrialAudit NearCubic.Matching TrialFront Preparation Classical
noncomputable section
variable {n b : ℕ}

abbrev firstBuyer (s : Market n) : Fin s.k := ⟨0,s.positive⟩
abbrev stockPlan (s : Market n) := StockResult s.k (Fin (slotCount s))
abbrev paidReports (s : Market n) := Bool → Paid s.k (requestCount s.k)
abbrev PaidTail (n : ℕ) := (s : Market n) → PositiveBank s → List (Slice s.k) → stockPlan s →
  ParkingData s.k → paidReports s → StageProgram s

def finishes (s : Market n) (D : ParkingData s.k) (p : paidReports s) (t : Bool) : Prop :=
  (∀ i, total i D.reserve=0) ∧ NearFavorite s.graph (p t).values (p t).assignment 0

def afterTrials (tail : PaidTail n) (s : Market n) (pos : PositiveBank s) (ls : List (Slice s.k))
    (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s) : StageProgram s := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact if h : ∃ t, finishes s D p t then
    let t := h.choose
    let z := paidPlacement s pos ls D (firstBuyer s) t (p t)
    .ret (.done (z.market.exactAllocation (p t).assignment (nullGrant z.market)))
  else tail s pos ls plan D p

def trialStage (b : ℕ) (tail : PaidTail n) (s : Market n) (pos : PositiveBank s) (result : Supply s) : StageProgram s := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  exact match result with
    | (_, .discrepancy _) => .ret (.done (fun _ => ∅))
    | (ls, .planned plan) =>
      ((TrialFront.run (supplyBank s pos) ls plan s.graph s.fixedAmount s.incumbent (firstBuyer s) (firstBuyer s)).inUnits
        s.buyer (bankUnits s pos)).bind fun
      | some (D,.difference t _ _ mark) => trialAlarmRun s pos b ls D t (firstBuyer s) mark
      | some (D,.pass p) => afterTrials tail s pos ls plan D p
      | _ => .ret (.done (fun _ => ∅))

/-- The data delivered to the remaining ordinary-stage continuation are
certified on the same execution, including both retained physical allocations. -/
structure PaidInput (s : Market n) (v : Fin n → Valuation) (pos : PositiveBank s)
    (ls : List (Slice s.k)) (plan : stockPlan s) (D : ParkingData s.k) (p : paidReports s) : Prop where
  many : 1<s.k
  original : Market.Ready v s
  minted : SupplyFacts s pos v (ls,.planned plan)
  quiet : supplyAlarm s pos (ls,.planned plan)=none
  started : Started (supplyBank s pos) ls plan s.fixedAmount (firstBuyer s) D
  equipped : letI : NeZero s.k := ⟨s.positive.ne'⟩
             Equipped ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent
  reports : letI : NeZero s.k := ⟨s.positive.ne'⟩
            let w := (bankUnits s pos).local s.buyer v
            ∀ t, OnePaid (arrangement D t s.graph s.incumbent (firstBuyer s)) w s.graph (firstBuyer s)
                (1/scale s.k) (p t) ∧ Retained D w t (firstBuyer s) (p t)
  unfinished : ¬∃ t, finishes s D p t

theorem trialStage_checked (level : 14≤b) (tail : PaidTail n) (f : Program n) (v : Fin n → Valuation)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee)
    (hard : ∀ s pos ls plan D p, PaidInput s v pos ls plan D p →
      ∀ o q, Completes v (tail s pos ls plan D p) o q → Checks b f v ρ base fee (ordinary s) o q)
    (s : Market n) (pos : PositiveBank s) (result : Supply s) (many : 1<s.k) (valid : Market.Ready v s)
    (minted : SupplyFacts s pos v result) (quiet : supplyAlarm s pos result=none) {o q}
    (path : Completes v (trialStage b tail s pos result) o q) :
    Checks b f v ρ (4012+(1+base)) fee (ordinary s) o q := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  let old := eligible_of_pending valid.pending
  obtain ⟨ls,a|plan⟩ := result
  · cases quiet
  · obtain ⟨out,cost,rest,start,run,rfl⟩ := (Completes.bind_iff _).mp path
    have same : slotScale s=scale s.k := by simp [slotScale,scale]
    have trace := Completes.of_inUnits s.buyer (bankUnits s pos) v _ start
    have correct := TrialFront.run_checked _ _ (supply_sound s pos v old.recorded) (supply_unit s pos)
      ls plan s.graph s.fixedAmount s.incumbent valid.feasible valid.near (firstBuyer s) (firstBuyer s)
      (by change 1000*s.k-1+1=1000*s.k; omega) many (by simpa only [SupplyFacts,same] using minted)
      (by simpa only [supplyAlarm,same] using quiet)
    obtain ⟨result,costBound⟩ := trace.checked correct
    apply checks_prepend (ordinary s) f v costBound
    obtain _|⟨D,verdict⟩ := out
    · exact result.elim
    · obtain ⟨started,equip,heard⟩ := result
      cases verdict with
      | malformed => exact heard.elim
      | difference t i a mark =>
        exact trialAlarmRun_checked f v old pos ls plan minted D _ _ started equip t i a mark heard level large run
      | pass p =>
        change Completes v (afterTrials tail s pos ls plan D p) o rest at run
        rw [afterTrials] at run
        split at run
        · rename_i h
          cases run
          let t := h.choose
          obtain ⟨zero,favorite⟩ := h.choose_spec
          let z := paidPlacement s pos ls D (firstBuyer s) t (p t)
          have actual := paid_market s v old.recorded pos ls plan minted D _ _ started equip.physical t (p t) (heard t).2
          exact finish_paid s v old z _ actual (p t).assignment (heard t).1.2.eligible pos favorite
            (fun i => (fromRowUnits_total (bankUnits s pos) D.reserve i).trans (by rw [zero i,zero_mul])) b f ρ _ fee
        · rename_i unfinished
          have ok := hard s pos ls plan D p ⟨many,valid,minted,quiet,started,equip,heard,unfinished⟩ _ _ run
          simpa only [Nat.zero_add] using checks_prepend (ordinary s) f v (extra:=1) (a:=0) (Nat.zero_le _) ok

/-- The full ordinary algorithm is reduced to resolving the audited output
of two paid trials when neither one can already finish. -/
theorem from_paid_trials (level : 5003 ≤ b) {ρ : ℝ} {base fee : ℕ} (hρ : 0<ρ) (lt : ρ<1)
    (large : 512*DivisionData.factor (b:=b) ≤ fee) (tail : ∀ n, PaidTail n)
    (verified : ∀ n v s pos ls plan D p, PaidInput s v pos ls plan D p →
      ∀ o q, Completes v (tail n s pos ls plan D p) o q →
        Checks b (dispatch b (supplyStage b (trialStage b (tail n)))) v ρ base fee (ordinary s) o q) : UpperBound := by
  apply from_elementary (by omega : 5 ≤ b) (base:=2400+(2+(4012+(1+base)))) hρ lt large
    (fun n => supplyStage b (trialStage b (tail n)))
  intro n v s many valid o q run
  exact supplyStage_checked level _ _ v large
    (fun s pos result many valid minted quiet o q path =>
      trialStage_checked (by omega) _ _ v large (verified n v) s pos result many valid minted quiet path)
    s many valid run

end
end Cake.SingleLog.Markets
