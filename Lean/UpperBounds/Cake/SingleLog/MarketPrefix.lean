import Cake.SingleLog.MarketDispatch

namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Dialogue NearCubic.Recursion
noncomputable section
variable {n b : ℕ}

/-- A preliminary inspection and the following market decision are billed to
the same stage even when the second part is a division with children. -/
theorem checks_prepend (z : Node n) (f : Program n) (v : Fin n → Valuation)
    {ρ : ℝ} {base fee extra a q : ℕ} {o : Step (Node n) (Allocation (Fin n))}
    (before : a ≤ extra*z.market.k^2) (after : Checks b f v ρ base fee z o q) :
    Checks b f v ρ (extra+base) fee z o (a+q) := by
  have inspection : a ≤ extra*(machine f).buyers z^2 := before
  cases o with
  | done x =>
    obtain ⟨good,pop,cert,debt,cost⟩ := after
    exact ⟨good,pop,cert,debt,(Nat.add_le_add inspection cost).trans_eq (Nat.add_mul ..).symm⟩
  | retire child =>
    obtain ⟨good,lift,hc,cc,pop,drop,debt,cost⟩ := after
    exact ⟨good,lift,hc,cc,pop,drop,debt,(Nat.add_le_add inspection cost).trans_eq (Nat.add_mul ..).symm⟩
  | split t next join =>
    obtain ⟨good,lift,two,pos,cert,pop,prod,debt,cost⟩ := after
    exact ⟨good,lift,two,pos,cert,pop,prod,debt,(Nat.add_le_add inspection cost).trans_eq
      ((Nat.add_assoc ..).symm.trans (congrArg (· + _) (Nat.add_mul ..).symm))⟩

def actualUnits (k : ℕ) : Units (Fin k) := ⟨fun _ => 1,fun _ => by norm_num⟩

theorem actual_values (s : Market n) (v : Fin n → Valuation) :
    (actualUnits s.k).local s.buyer v = s.localValues v := by
  funext i
  change (v (s.buyer i)).withScale _ = v (s.buyer i)
  cases v (s.buyer i) with
  | mk μ finite atomless =>
    simp [Valuation.withScale,actualUnits]
    exact one_smul NNReal μ

def named (s : Market n) {X : Type} (d : Dialogue (Fin s.k) X) := d.inUnits s.buyer (actualUnits s.k)

theorem named_path (s : Market n) {X : Type} (v : Fin n → Valuation) (d : Dialogue (Fin s.k) X) {x q}
    (run : Completes v (named s d) x q) : Completes (s.localValues v) d x q :=
  actual_values s v ▸ Completes.of_inUnits s.buyer (actualUnits s.k) v d run

end
end Cake.SingleLog.Markets
