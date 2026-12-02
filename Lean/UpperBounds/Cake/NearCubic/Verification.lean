import Cake.NearCubic.Dialogue
import Cake.NearCubic.Retirement
import Cake.NearCubic.CertificateBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! Interface between the scalar-query protocol and the certificate-count argument.
The hypothesis in `upper_bound_of_stage_implementation` is a proof obligation on
an actual query tree, with a separate execution for every admissible sequence of
replies. No assumption about an adversary choosing a canonical cut is used. -/
namespace Cake.NearCubic
noncomputable section
open IntervalRW

namespace Dialogue
variable {ι X : Type*}

/-- A terminating legal branch, its output, and its exact number of scalar queries. -/
inductive Completes (v : ι → Valuation) : Dialogue ι X → X → ℕ → Prop where
  | ret (x : X) : Completes v (.ret x) x 0
  | ask {q next r y k} (legal : LegalReply v q r) (rest : Completes v (next r) y k) :
      Completes v (.ask q next) y (k+1)

theorem completes_exists (v : ι → Valuation) (d : Dialogue ι X) : ∃ x k, Completes v d x k := by
  induction d with
  | ret x => exact ⟨x,0,.ret x⟩
  | ask q next ih =>
    obtain ⟨r,hr⟩ := legalReply_total v q
    obtain ⟨x,k,tail⟩ := ih r
    exact ⟨x,k+1,.ask hr tail⟩

theorem checked_of_completes (v : ι → Valuation) (P : X → Prop) (d : Dialogue ι X) {k : ℕ}
    (certified : ∀ x t, Completes v d x t → P x ∧ t ≤ k) : Checked v P k d := by
  induction d generalizing k with
  | ret x => exact .ret (certified x 0 (.ret x)).1
  | ask q next ih =>
    obtain ⟨r,hr⟩ := legalReply_total v q
    obtain ⟨x,t,hx⟩ := completes_exists v (next r)
    have enough := (certified x (t+1) (.ask hr hx)).2
    cases k with
    | zero => omega
    | succ k =>
      apply Checked.ask
      intro w hw
      exact ih w (fun y cost tail => ⟨(certified _ _ (.ask hw tail)).1,
        Nat.le_of_succ_le_succ (certified _ _ (.ask hw tail)).2⟩)
end Dialogue

/-- What a physical implementation must establish for each actual, complete
branch. The charged cost is the actual transcript length, not a free parameter. -/
structure StageCertificate {n : ℕ} (v : Fin n → Valuation) (X : Allocation (Fin n))
    (queries : ℕ) (ρ base fee : ℝ) where
  accounting : Accounting.Costed ρ base fee n
    (Fintype.card (Certificates.Certificate (fun _ _ : Fin n => True))) queries
  complete : Complete X
  finalOpen : Fin n → Fin n → Prop
  witnesses : Retirement (fun _ _ => True) finalOpen (fun i j => bundleValue (v i) (X j))
  favorites : ∀ i j, finalOpen i j → bundleValue (v i) (X j) ≤ bundleValue (v i) (X i)

/-- Conditional reduction. Constructing the transcript-only strategies and
the per-branch certificates is the remaining theorem-specific task. -/
theorem upper_bound_of_stage_implementation {ρ base fee : ℝ} (hρ : 0 < ρ) (hlt : ρ < 1)
    (hb : 0 ≤ base) (hf : 0 ≤ fee)
    (implementation : ∀ n : ℕ, 0 < n → ∃ d : Dialogue (Fin n) (Allocation (Fin n)),
      ∀ v X t, Dialogue.Completes v d X t → Nonempty (StageCertificate v X t ρ base fee)) :
    NearCubicUpperBound := by
  classical
  refine ⟨⌈base * (10 / (-Real.log ρ) + 2) + 2 * fee⌉₊, ?_⟩
  intro n hn
  obtain ⟨d, cert⟩ := implementation n hn
  refine ⟨d.compile, Dialogue.solves_of_checked d ?_⟩
  intro v
  apply Dialogue.checked_of_completes
  intro X t done
  obtain ⟨s⟩ := cert v X t done
  refine ⟨⟨s.complete, terminal_favorites s.witnesses id s.favorites⟩,?_⟩
  exact Certificates.nat_query_bound hn (fun _ _ : Fin n => True) (Equiv.refl _)
    (fun _ => trivial) (fun _ _ => Relation.ReflTransGen.single trivial) hρ hlt hb hf s.accounting

end
end Cake.NearCubic
