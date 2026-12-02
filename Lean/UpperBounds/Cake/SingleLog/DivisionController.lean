import Cake.SingleLog.Attempts
import Cake.SingleLog.Amortization

/-! Dispatch between the cheap pass and the restarted expensive attempts. The
tag on the return is the physical outcome of the same dialogue that was counted. -/

namespace Cake.SingleLog.Attempts
open NearCubic NearCubic.Dialogue NearCubic.Physical NearCubic.Rounding
noncomputable section
variable {n c : ℕ} {Y : Type}

inductive DivisionReturn (n c : ℕ) (Y : Type) where
  | first (pieces : Pieces n c)
  | prepared (result : Accepted n Y)

def divide (first : Dialogue (Fin n) (Rounding.PassResult n c)) (funded : Attempt n Y) :
    Dialogue (Fin n) (Option (DivisionReturn n c Y)) :=
  first.bind fun
    | .allocated pieces _ _ => .ret (some (.first pieces))
    | .overflow sig log => (retry funded (n+1) sig log).bind fun result =>
        .ret (result.map DivisionReturn.prepared)

/-- The first unsuccessful pass is covered by the same geometrically growing budget.
In particular there is no multiplicative restart count in the expensive branch. -/
theorem divide_spec {v : Fin n → Valuation} {g : ℝ} (sig : Signature n)
    (unit initialBudget : ℕ) (cheap : Pieces n c → Prop)
    (usable : Signature n → List (PhysicalTest n) → Prop)
    (good : Signature n → List (PhysicalTest n) → Y → Prop)
    (first : Dialogue (Fin n) (Rounding.PassResult n c)) (funded : Attempt n Y)
    (initial : ∀ result cost, Completes v first result cost →
      cost ≤ unit*initialBudget ∧ match result with
        | .allocated pieces _ _ => cheap pieces
        | .overflow e log => TestHistory v g sig e log ∧ initialBudget < (classes e).card ∧ usable e log)
    (step : ∀ s log, usable s log → ∀ out cost, Completes v (funded s log) out cost →
      Report v g s (2*(classes s).card) (good s log) out ∧ cost ≤ unit*(classes s).card)
    (advance : ∀ s log e tests cost, usable s log → Completes v (funded s log) (.overflow e tests) cost →
      TestHistory v g s e tests → 2*(classes s).card < (classes e).card → usable e (log++tests))
    {out q} (path : Completes v (divide first funded) out q) :
    ∃ result, out = some result ∧ match result with
      | .first pieces => cheap pieces ∧ q ≤ unit*initialBudget
      | .prepared a => TestHistory v g sig a.signature a.tests ∧
        (∃ s log, a.width = (classes s).card ∧ good s log a.value) ∧ q ≤ 2*unit*a.width := by
  obtain ⟨firstOut,cost,rest,firstRun,tail,rfl⟩ := (Completes.bind_iff _).mp path
  obtain ⟨bill,ok⟩ := initial firstOut cost firstRun
  cases firstOut with
  | allocated p e logs =>
    cases tail
    exact ⟨_,rfl,ok,by simpa using bill⟩
  | overflow e logs =>
    obtain ⟨hist,exceeded,ready⟩ := ok
    obtain ⟨result,run,rfl⟩ := Completes.map_iff.mp tail
    obtain ⟨a,eq,full,valid,sum⟩ :=
      retry_spec funded sig unit usable good step advance (n+1) e logs (by omega) ready hist run
    subst result
    have paid := bill.trans (Nat.mul_le_mul_left unit exceeded.le)
    exact ⟨_,rfl,full,valid,by omega⟩

end
end Cake.SingleLog.Attempts
