import Cake.SingleLog.BalancedSides
import Cake.SingleLog.FamilyPass

/-! A query-tree implementation of the expensive attempt's proposal and first
pass. The code reads the retained test ledger, with no access to valuations.
It builds the actual Q mask on rebuilt atoms and passes every paired buyer's
ID to the rounding tree. Invalid hypothetical states may return none. -/
namespace Cake.SingleLog.Balanced
open NearCubic NearCubic.Physical NearCubic.Rounding Finset Classical
open Cake.SingleLog.Mint Cake.SingleLog.Rounding
noncomputable section
variable {n a k t u : ℕ}

/-- The old base grants and the publicly budgeted rates entering this attempt. -/
structure FamilyBudget (n a k t : ℕ) where
  base : Fin a → Fin k → ℝ
  remaining : ℝ
  bank : ℝ
  auxiliary : ℝ
  scale : ℝ
  active : 0 < k
  initial : ∀ z, ∑ j, base z j = 1-remaining
  nonnegative : ∀ z j, 0 ≤ base z j
  bank_nonneg : 0 ≤ bank
  auxiliary_nonneg : 0 ≤ auxiliary
  scale_nonneg : 0 ≤ scale
  fits : 0 ≤ Mint.spare t n remaining bank auxiliary scale

abbrev Proposal (C : Finset (Fin n)) (log : List (PhysicalTest n)) (gap : ℝ) (u : ℕ) :=
  Σ pairs : RecordedPairs C log gap u, PairStatistic pairs

variable {C : Finset (Fin n)} {log : List (PhysicalTest n)} {gap : ℝ}

def FamilyBudget.plan (B : FamilyBudget n a k t) (E : Fin a → Cell n)
    (A : Proposal C log gap u) : Plan a (Fintype.card (Kind k t n)) :=
  Mint.plan B.active B.base B.remaining B.bank B.auxiliary B.scale A.2.threshold
    (A.2.physicalRate E) B.initial B.nonnegative B.bank_nonneg B.auxiliary_nonneg
    B.scale_nonneg (A.2.physicalRate_bound E) A.2.threshold_bound B.fits

/-- The return value contains the exact visible proposal used to mint the
pieces. Both later passes can inspect it, including after an overflow. -/
def expensivePass [NeZero n] [NeZero a] (B : FamilyBudget n a k t) (E : Fin a → Cell n)
    (C : Finset (Fin n)) (log : List (PhysicalTest n)) (gap : ℝ) (u : ℕ)
    (sig : Signature n) (w P D : ℕ) (β : ℝ) :
    Dialogue (Fin n) (Option (Proposal C log gap u × PassResult n (Fintype.card (Kind k t n)))) :=
  match prepareFromReadings C log gap u with
  | none => .ret none
  | some A =>
    (Rounding.atomPass E (B.plan E A) sig A.1.designated (code auxColor) w P D β).bind
      (fun res => .ret (some (A,res)))

/-- Minted pieces for the actual recorded proposal have the advertised fine
errors in the old test-reading units, including for every designated buyer. -/
structure FamilySuccess (B : FamilyBudget n a k t) (E : Fin a → Cell n)
    (A : Proposal C log gap u) (v : Fin n → Valuation) (pieces : Kind k t n → List (Cell n))
    (η ε : ℝ) : Prop where
  minted : Minted v E pieces B.base (A.2.physicalRate E) A.1.designated B.remaining
    B.bank B.auxiliary B.scale A.2.threshold η ε
  fine_record : ∀ (x : Fin u × Bool) (i : Fin n) (side : Bool),
    |total (A.1.buyer x) (pieces (if side then xColor i else yColor i)) -
      familyRate B.scale (A.2.row (A.1.buyer x)) A.2.threshold side| ≤ ε

def ProposalPost (C : Finset (Fin n)) (log : List (PhysicalTest n)) (gap : ℝ) (u : ℕ)
    (B : FamilyBudget n a k t) (E : Fin a → Cell n) (v : Fin n → Valuation)
    (sig : Signature n) (w : ℕ) (η ε : ℝ) :
    Option (Proposal C log gap u × PassResult n (Fintype.card (Kind k t n))) → Prop
  | none => False
  | some (A,res) =>
    prepareFromReadings C log gap u = some A ∧
    match res with
    | .overflow e tests => TestHistory v gap sig e tests ∧ w < (classes e).card ∧ ValidLogs E tests
    | .allocated pieces e tests => TestHistory v gap sig e tests ∧ ValidLogs E tests ∧
      FamilySuccess B E A v (fun j => pieces (code j)) η ε

/-- Once the original bank has been rebuilt, its observable ledger suffices
to run a checked family pass. The branch returning none is unreachable.
The history-gap input is the same radius as the new pass's refinement scale. -/
theorem expensivePass_checked [NeZero n] [NeZero a] (B : FamilyBudget n a k t) (E : Fin a → Cell n)
    {C : Finset (Fin n)} {log : List (PhysicalTest n)} {initial sig : Signature n}
    (v : Fin n → Valuation) (w P D : ℕ) (β : ℝ) (degree : 8 ≤ D) (large : 150*D ≤ P)
    (buyers : n ≤ P) (colors : k+t+1+2*n ≤ P) (budget : w ≤ P)
    (beta : Rounding.stageScale P D^30 ≤ β)
    (sound : ∀ z, Sound v [E z]) (normalized : ∀ i, (∑ z, (E z).mass i) = 1)
    (reads : ∀ z∈log, ∀ i : Fin n,
      (∑ j, (E j).mass i * (if mask z.chart (E j) then (1:ℝ) else 0)) = total i z.chart)
    (group : ∀ i∈C, ∀ j∈C, initial i = initial j)
    (enough : 0 < (C.image sig).card/2) :
    let η := Rounding.coarseAccuracy P D β
    let ε := Rounding.fineAccuracy P D β
    let gap := Rounding.stageScale P D * η / (2*(n:ℝ))
    let count := (C.image sig).card/2
    TestHistory v gap initial sig log →
    Dialogue.Checked v (ProposalPost C log gap count B E v sig w η ε)
      (Rounding.roundNumber P D * roundCost n (Fintype.card (Kind k t n)) w (2*count))
      (expensivePass B E C log gap count sig w P D β) := by
  intro η ε g count hist
  have ppos : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have sp : 0 < Rounding.stageScale P D := by unfold Rounding.stageScale; positivity
  have bp : 0 < β := (pow_pos sp 30).trans_le beta
  have ep : 0 < η := by dsimp [η,Rounding.coarseAccuracy]; positivity
  have np : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have gp : 0 < g := by dsimp only [g]; positivity
  have nneg z i : 0 ≤ (E z).mass i := by
    rw [sound z (E z) (by simp) i]; exact (v i).mass_nonneg _ _
  have reading (z : Fin log.length) (i : Fin n) :
      (∑ j, if mask (log.get z).chart (E j) then (E j).mass i else 0) = total i (log.get z).chart := by
    simpa only [mul_ite,mul_one,mul_zero] using reads (log.get z) (List.get_mem ..) i
  have small (z : Fin log.length) (i : Fin n) : |total i (log.get z).chart| ≤ 1 := by
    rw [←reading z i]
    have nonneg : 0 ≤ ∑ a, if mask (log.get z).chart (E a) then (E a).mass i else 0 := by
      apply sum_nonneg; intro a _; split <;> simp [nneg]
    rw [abs_of_nonneg nonneg,←normalized i]
    apply sum_le_sum; intro a _; split <;> simp [nneg]
  obtain ⟨A,chosen⟩ := prepareFromReadings_returns hist C group gp enough small
  change prepareFromReadings C log g count = some A at chosen
  have run := family_pass_checked (t:=t) v E B.active B.base B.remaining B.bank B.auxiliary
    B.scale A.2.threshold (A.2.physicalRate E) B.initial B.nonnegative B.bank_nonneg
    B.auxiliary_nonneg B.scale_nonneg (A.2.physicalRate_bound E) A.2.threshold_bound B.fits
    sig A.1.designated w P D β degree large buyers colors budget
    (by have := A.1.designated_le; omega) beta sound normalized
  unfold expensivePass; rw [chosen]
  apply Dialogue.Checked.bind (n:=0) run
  intro result status
  apply Dialogue.Checked.ret
  refine ⟨chosen,?_⟩
  cases result with
  | overflow => exact status
  | allocated pieces sig' tests =>
    obtain ⟨h,sub,minted⟩ := status
    refine ⟨h,sub,minted,?_⟩
    intro x j side
    have exactFine := minted.fine (pairIndex count x) j side
    rw [A.1.designated_index] at exactFine
    simpa only [PairStatistic.row,A.2.integral E _ (fun z => reading z _)] using exactFine

end
end Cake.SingleLog.Balanced
