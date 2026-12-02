import Cake.NearCubic.GatherCost
import Cake.NearCubic.Accounting

/-! Compose per-stage protocols into a single history-based protocol. The
stage programs and all population sizes are fixed independently of the
valuation. The verification can refer to the actual valuation. The guards
ensure that even a physically impossible reply defines a total strategy. -/
namespace Cake.NearCubic.Recursion
open Dialogue
noncomputable section
variable {S X I : Type}

inductive Step (S X : Type) where
  | done (x : X)
  | retire (s : S)
  | split (t : ℕ) (next : Fin t → S) (join : (Fin t → X) → X)

structure Machine (I S X : Type) where
  buyers : S → ℕ
  certs : S → ℕ
  stage : S → Dialogue I (Step S X)
  fallback : X

def Machine.run (m : Machine I S X) (s : S) : Dialogue I X :=
  (m.stage s).bind fun
    | .done x => .ret x
    | .retire child => if ready : m.buyers child=m.buyers s ∧ m.certs child < m.certs s then
        m.run child else .ret m.fallback
    | .split t next join => if ready : ∀ i, m.buyers (next i)<m.buyers s then
        (gather t (fun i => m.run (next i))).bind (fun answers => .ret (join answers))
      else .ret m.fallback
termination_by (m.buyers s,m.certs s)
decreasing_by
  · exact Prod.lex_def.mpr (.inr ⟨ready.1,ready.2⟩)
  · exact Prod.Lex.left _ _ (ready _)

def Certified (m : Machine I S X) (P : S → Prop) (Q : S → X → Prop)
    (ρ base fee : ℝ) (s : S) (u : Step S X) (q : ℕ) : Prop :=
  match u with
  | .done x => Q s x ∧ 0<m.buyers s ∧ 0<m.certs s ∧ q ≤ base*(m.buyers s:ℝ)^2
  | .retire z => P z ∧ (∀ x, Q z x → Q s x) ∧ 0<m.certs s ∧ 0<m.certs z ∧
      m.buyers z=m.buyers s ∧ (m.certs z:ℝ) ≤ ρ*m.certs s ∧ q ≤ base*(m.buyers s:ℝ)^2
  | .split t next join => (∀ i, P (next i)) ∧ (∀ xs, (∀ i, Q (next i) (xs i)) → Q s (join xs)) ∧
      2≤t ∧ (∀ i, 0<m.buyers (next i)) ∧ (∀ i, 0<m.certs (next i)) ∧
      (∑ i, m.buyers (next i))=m.buyers s ∧ (∏ i, m.certs (next i))≤m.certs s ∧
      q ≤ base*(m.buyers s:ℝ)^2 + fee*(m.buyers s:ℝ)^2*t*(1+((m.buyers s).log2:ℝ))^2

theorem Machine.certify (m : Machine I S X) (v : I → Valuation) (P : S → Prop) (Q : S → X → Prop)
    {ρ base fee : ℝ} (ρlt : ρ<1)
    (verify : ∀ s, P s → ∀ u q, Completes v (m.stage s) u q → Certified m P Q ρ base fee s u q)
    (s : S) (h : P s) {x q} (path : Completes v (m.run s) x q) :
    Q s x ∧ Accounting.Costed ρ base fee (m.buyers s) (m.certs s) q := by
  rw [Machine.run] at path
  obtain ⟨u,a,b,first,tail,rfl⟩ := (Completes.bind_iff _).mp path
  have checked := verify s h u a first
  cases u with
  | done y =>
    obtain ⟨valid,k,c,bill⟩ := checked
    cases tail
    exact ⟨valid,Accounting.Costed.finish k c bill⟩
  | retire z =>
    obtain ⟨hz,correct,pc,cc,k,drop,bill⟩ := checked
    have shrinks : m.certs z < m.certs s := by
      have strict := (mul_lt_mul_of_pos_right ρlt (show (0:ℝ)<m.certs s by exact_mod_cast pc))
      rw [one_mul] at strict
      exact_mod_cast drop.trans_lt strict
    simp only [dif_pos (And.intro k shrinks)] at tail
    have child := m.certify v P Q ρlt verify z hz tail
    have acct := child.2
    rw [k] at acct
    refine ⟨correct _ child.1,?_⟩
    rw [Nat.cast_add]
    exact .pay pc cc drop bill acct
  | split t next join =>
    obtain ⟨each,correct,ht,kpos,cpos,sum,prod,bill⟩ := checked
    have smaller (i : Fin t) : m.buyers (next i)<m.buyers s := by
      have h := Accounting.child_add_others_le (fun i => m.buyers (next i)) kpos sum i
      omega
    simp only [dif_pos smaller] at tail
    obtain ⟨xs,runs,rfl⟩ := Completes.map_iff.mp tail
    obtain ⟨fees,childRuns,rfl⟩ := runs.gather v t _
    have sub (i : Fin t) := m.certify v P Q ρlt verify (next i) (each i) (childRuns i)
    refine ⟨correct xs (fun i => (sub i).1),?_⟩
    push_cast
    exact .split ht kpos cpos sum prod bill (fun i => (sub i).2)
termination_by (m.buyers s,m.certs s)
decreasing_by
  · exact Prod.lex_def.mpr (.inr ⟨k,shrinks⟩)
  · exact Prod.Lex.left _ _ (smaller _)

end
end Cake.NearCubic.Recursion
