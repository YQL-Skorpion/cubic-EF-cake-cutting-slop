import Cake.Cubic.CertificateEqualization
import Cake.NearCubic.ProofRules

/-! A fixed capped batch of tentative reference transfers. A failed test
leaves the donor and all other bins intact. Only a successful proposal is
returned to the balancing controller. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {I : Type*} {n : ℕ}

def referenceProposals (ref : Fin n) (target : I → ℝ) (bins : I → List (Cell n))
    (donor recipient : I) (test : ArcPieces n → Bool) : List UnitPoint → Dialogue (Fin n) (Option (UnitPoint × ArcPieces n))
  | [] => .ret none
  | seed :: rest => (referenceArc ref target bins donor recipient seed).bind fun proposed =>
    if test proposed then .ret (some (seed, proposed))
    else referenceProposals ref target bins donor recipient test rest

theorem referenceProposals_checked {v : Fin n → Valuation} (ref : Fin n) (target : I → ℝ)
    (bins : I → List (Cell n)) (donor recipient : I) (test : ArcPieces n → Bool)
    (sound : Sound v (bins donor)) (targetNonnegative : 0 ≤ target donor)
    (surplus : target donor < total ref (bins donor)) (deficit : total ref (bins recipient) < target recipient)
    (seeds : List UnitPoint) :
    Dialogue.Checked v (fun result => ∀ seed arc, result = some (seed, arc) → seed ∈ seeds ∧ test arc = true ∧
      arc.Correct v ref (bins donor) ((seed : ℝ) * total ref (bins donor))
        (referenceAmount ref target bins donor recipient))
      (seeds.length * (2 * (n + 1))) (referenceProposals ref target bins donor recipient test seeds) := by
  induction seeds with
  | nil => exact .ret fun _ _ eq => by cases eq
  | cons seed seeds ih =>
    rw [show (seed :: seeds).length * (2 * (n + 1)) =
      2 * (n + 1) + seeds.length * (2 * (n + 1)) by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]]
    unfold referenceProposals
    apply (referenceArc_checked ref target bins donor recipient seed sound targetNonnegative surplus deficit).bind
    intro proposed legal
    by_cases passed : test proposed = true
    · simp only [passed, if_true]
      apply Dialogue.Checked.ret
      intro u arc same
      cases same
      exact ⟨by simp, passed, legal⟩
    · simp only [if_neg passed]
      apply ih.post
      intro result cert u arc same
      obtain ⟨belongs, checks, correct⟩ := cert u arc same
      exact ⟨List.mem_cons_of_mem _ belongs, checks, correct⟩

end
end Cake.Cubic
