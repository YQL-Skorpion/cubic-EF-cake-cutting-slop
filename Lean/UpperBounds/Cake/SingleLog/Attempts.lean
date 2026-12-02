import Cake.SingleLog.Rounding
import Cake.NearCubic.BranchCost

/-! Section 3's restart rule. The second pass uses the subdivision and working
classes learned on the first pass. Either pass may force the entire tentative
allocation to be discarded. No such discard loses the tests it discovered. -/
namespace Cake.SingleLog.Attempts
open NearCubic NearCubic.Physical NearCubic.Rounding NearCubic.Dialogue
open Cake.SingleLog.Rounding
noncomputable section
variable {n c d : ℕ} {Y : Type}

/-- Numerical work between passes may use the entire recorded outcome. -/
inductive Outcome (n : ℕ) (Y : Type) where
  | overflow (sig : Signature n) (tests : List (PhysicalTest n))
  | done (value : Y) (sig : Signature n) (tests : List (PhysicalTest n))

abbrev Pieces (n c : ℕ) := Fin c → List (Cell n)

/-- Run the auxiliary-bank pass only after the base allocation is known. -/
def twoPass (first : Dialogue (Fin n) (PassResult n c))
    (second : Pieces n c → Signature n → List (PhysicalTest n) →
      Dialogue (Fin n) (PassResult n d)) :
    Dialogue (Fin n) (Outcome n (Pieces n c × Pieces n d)) :=
  first.bind fun
    | .overflow e logs => .ret (.overflow e logs)
    | .allocated pieces e logs => (second pieces e logs).bind fun
        | .overflow f tests => .ret (.overflow f (logs ++ tests))
        | .allocated grants f tests => .ret (.done (pieces,grants) f (logs ++ tests))

def Report (v : Fin n → Valuation) (g : ℝ) (start : Signature n) (w : ℕ)
    (good : Y → Prop) : Outcome n Y → Prop
  | .overflow e logs => TestHistory v g start e logs ∧ w < (classes e).card
  | .done y e logs => TestHistory v g start e logs ∧ good y

theorem twoPass_checked {v : Fin n → Valuation} {g : ℝ} {sig : Signature n} {w b₁ b₂ : ℕ}
    {first : Dialogue (Fin n) (PassResult n c)}
    {second : Pieces n c → Signature n → List (PhysicalTest n) → Dialogue (Fin n) (PassResult n d)}
    {good₁ : Pieces n c → Prop} {good₂ : Pieces n c → Pieces n d → Prop}
    (firstOK : Checked v (fun | .overflow e logs => TestHistory v g sig e logs ∧ w < (classes e).card
                              | .allocated p e logs => TestHistory v g sig e logs ∧ good₁ p) b₁ first)
    (secondOK : ∀ p e logs, TestHistory v g sig e logs → good₁ p →
      Checked v (fun | .overflow f tests => TestHistory v g e f tests ∧ w < (classes f).card
                     | .allocated q f tests => TestHistory v g e f tests ∧ good₂ p q) b₂ (second p e logs)) :
    Checked v (Report v g sig w (fun pq => good₁ pq.1 ∧ good₂ pq.1 pq.2))
      (b₁+b₂) (twoPass first second) := by
  apply firstOK.bind
  intro res ok
  cases res with
  | overflow e logs => exact .ret ok
  | allocated p e logs =>
    obtain ⟨hist,good⟩ := ok
    apply (secondOK p e logs hist good).bind (n := 0)
    intro res ok
    cases res with
    | overflow f tests => exact .ret ⟨hist.append ok.1,ok.2⟩
    | allocated q f tests => exact .ret ⟨hist.append ok.1,good,ok.2⟩

/-- Any observed success or overflow of the physical rounding program supplies the
numeric input to the two-pass check. The caller retains the stronger pass postcondition. -/
theorem pass_report {v : Fin n → Valuation} {s : State n c} {sig : Signature n}
    {rows : Fin d → Fin n} {w cost} {g η ε : ℝ} {run : Dialogue (Fin n) (PassResult n c)}
    (ok : Checked v (PassSpec v s sig rows w g η ε) cost run) {good : Pieces n c → Prop}
    (accept : ∀ p e logs, PassSpec v s sig rows w g η ε (.allocated p e logs) → good p) :
    Checked v (fun | .overflow e logs => TestHistory v g sig e logs ∧ w < (classes e).card
                   | .allocated p e logs => TestHistory v g sig e logs ∧ good p) cost run := by
  apply ok.post
  intro res h
  cases res with
  | overflow e logs => exact ⟨h.1,h.2.1⟩
  | allocated p e logs => exact ⟨h.1,accept p e logs h⟩

/-- The accepted width is the width used to construct the final statistic, before
refinements of the successful attempt. -/
structure Accepted (n : ℕ) (Y : Type) where
  value : Y
  width : ℕ
  signature : Signature n
  tests : List (PhysicalTest n)

abbrev Attempt (n : ℕ) (Y : Type) := Signature n → List (PhysicalTest n) → Dialogue (Fin n) (Outcome n Y)

/-- Fuel protects against impossible answer streams. The proof below excludes exhaustion
on every legal completion, using the bounded number of positive rows. -/
def retry (attempt : Attempt n Y) :
    ℕ → Signature n → List (PhysicalTest n) → Dialogue (Fin n) (Option (Accepted n Y))
  | 0, _, _ => .ret none
  | f+1, sig, logs => (attempt sig logs).bind fun
    | .overflow e tests => retry attempt f e (logs ++ tests)
    | .done y e tests => .ret (some ⟨y,(classes sig).card,e,logs ++ tests⟩)

theorem retry_spec (attempt : Attempt n Y) {v : Fin n → Valuation} {g : ℝ} (start : Signature n)
    (unit : ℕ) (usable : Signature n → List (PhysicalTest n) → Prop)
    (good : Signature n → List (PhysicalTest n) → Y → Prop)
    (step : ∀ sig logs, usable sig logs → ∀ out q, Completes v (attempt sig logs) out q →
      Report v g sig (2*(classes sig).card) (good sig logs) out ∧ q ≤ unit*(classes sig).card)
    (advance : ∀ sig logs e tests cost, usable sig logs →
      Completes v (attempt sig logs) (.overflow e tests) cost → TestHistory v g sig e tests →
      2*(classes sig).card < (classes e).card → usable e (logs ++ tests))
    (fuel : ℕ) (sig : Signature n) (logs : List (PhysicalTest n))
    (enough : n < fuel + (classes sig).card) (ready : usable sig logs)
    (history : TestHistory v g start sig logs) {out q} (path : Completes v (retry attempt fuel sig logs) out q) :
    ∃ a, out = some a ∧ TestHistory v g start a.signature a.tests ∧
      (∃ finalSig finalLogs, a.width = (classes finalSig).card ∧ good finalSig finalLogs a.value) ∧
      q + unit*(classes sig).card ≤ 2*unit*a.width := by
  induction fuel generalizing sig logs out q with
  | zero =>
    have := classes_le sig
    omega
  | succ fuel ih =>
    rw [retry] at path
    obtain ⟨out,cost,rest,first,tail,rfl⟩ := (Completes.bind_iff _).mp path
    obtain ⟨ok,bill⟩ := step sig logs ready out cost first
    cases out with
    | done y e tests =>
      obtain ⟨newTests,success⟩ := ok
      cases tail
      refine ⟨_,rfl,history.append newTests,⟨sig,logs,rfl,success⟩,?_⟩
      change cost + 0 + unit * (classes sig).card ≤ 2 * unit * (classes sig).card
      nlinarith only [bill]
    | overflow e tests =>
      obtain ⟨newTests,growth⟩ := ok
      obtain ⟨a,eq,full,succ,paid⟩ := ih e (logs ++ tests) (by omega)
        (advance sig logs e tests cost ready first newTests growth) (history.append newTests) tail
      refine ⟨a,eq,full,succ,?_⟩
      have doubles := Nat.mul_le_mul_left unit growth.le
      nlinarith only [bill,paid,doubles]

end
end Cake.SingleLog.Attempts
