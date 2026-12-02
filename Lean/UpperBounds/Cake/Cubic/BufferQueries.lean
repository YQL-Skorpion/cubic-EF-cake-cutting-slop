import Cake.Cubic.CertificateArcs
import Cake.NearCubic.ProofRules

/-! The optional buffer is cut from one bin. The accepted buffer and the
remaining original stock are disjoint and have exact cached reference mass.
Failure leaves all input charts uncommitted. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical

noncomputable section

variable {n : ℕ}

structure BufferSplit (n : ℕ) where
  buffer : List (Cell n)
  kept : List (Cell n)

def BufferSplit.Correct (out : BufferSplit n) (v : Fin n → Valuation) (ref : Fin n)
    (chart : List (Cell n)) (amount : ℝ) : Prop :=
  Sound v out.buffer ∧ Sound v out.kept ∧ total ref out.buffer = amount ∧
  ∀ (A : Type) [AddCommMonoid A] (w : Content A), w.cells out.buffer + w.cells out.kept = w.cells chart

def bufferProposals (ref : Fin n) (chart : List (Cell n)) (amount : ℝ) (test : ArcPieces n → Bool) :
    List UnitPoint → Dialogue (Fin n) (Option (BufferSplit n))
  | [] => .ret none
  | u :: rest => (circularChartCut ref (u.val * total ref chart) amount chart).bind fun arc =>
    if test arc then .ret (some ⟨arc.arc, arc.rest⟩) else bufferProposals ref chart amount test rest

theorem bufferProposals_checked (v : Fin n → Valuation) (ref : Fin n) (chart : List (Cell n))
    (sound : Sound v chart) (amount : ℝ) (targetNonnegative : 0 ≤ amount) (fits : amount ≤ total ref chart)
    (test : ArcPieces n → Bool) (invariant : BufferSplit n → Prop)
    (preserves : ∀ (u : UnitPoint) arc, test arc = true →
      arc.Correct v ref chart (u.val * total ref chart) amount → invariant ⟨arc.arc,arc.rest⟩)
    (seeds : List UnitPoint) :
    Dialogue.Checked v (fun result => ∀ out, result = some out → out.Correct v ref chart amount ∧ invariant out)
      (seeds.length * (2 * (n + 1))) (bufferProposals ref chart amount test seeds) := by
  induction seeds with
  | nil => exact .ret fun _ impossible => by cases impossible
  | cons seed seeds ih =>
    have chartNonnegative := targetNonnegative.trans fits
    have seedLow := mul_nonneg seed.property.1 chartNonnegative
    have seedHigh := mul_le_of_le_one_left chartNonnegative seed.property.2
    rw [show (seed :: seeds).length * (2 * (n + 1)) =
      2 * (n + 1) + seeds.length * (2 * (n + 1)) by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]]
    unfold bufferProposals
    apply (circularChartCut_checked v ref chart _ amount sound seedLow seedHigh targetNonnegative fits).bind
    intro arc cert
    by_cases good : test arc = true
    · simp only [good, if_true]
      apply Dialogue.Checked.ret
      intro out same
      cases same
      refine ⟨⟨cert.2.1, cert.2.2.1, (circularCut_value cert).1, ?_⟩, preserves seed arc good cert⟩
      intro A _ w
      exact circularCut_conserves cert w
    · simpa only [if_neg good] using ih

/-- A zero buffer spends no queries and preserves the original chart. -/
def optionalBuffer (ref : Fin n) (chart : List (Cell n)) (amount : ℝ) (test : ArcPieces n → Bool)
    (seeds : List UnitPoint) : Dialogue (Fin n) (Option (BufferSplit n)) :=
  if amount = 0 then .ret (some ⟨[], chart⟩) else bufferProposals ref chart amount test seeds

theorem optionalBuffer_checked (v : Fin n → Valuation) (ref : Fin n) (chart : List (Cell n))
    (sound : Sound v chart) (amount : ℝ) (targetNonnegative : 0 ≤ amount) (fits : amount ≤ total ref chart)
    (test : ArcPieces n → Bool) (invariant : BufferSplit n → Prop)
    (preserves : ∀ (u : UnitPoint) arc, test arc = true →
      arc.Correct v ref chart (u.val * total ref chart) amount → invariant ⟨arc.arc,arc.rest⟩)
    (emptyInvariant : amount = 0 → invariant ⟨[], chart⟩) (seeds : List UnitPoint) :
    Dialogue.Checked v (fun result => ∀ out, result = some out → out.Correct v ref chart amount ∧ invariant out)
      (seeds.length * (2 * (n + 1))) (optionalBuffer ref chart amount test seeds) := by
  unfold optionalBuffer
  split
  next zero =>
    apply Dialogue.Checked.ret
    intro out same
    cases same
    refine ⟨⟨by simp [Sound], sound, by simp [total, zero], ?_⟩, emptyInvariant zero⟩
    intro _ _ w
    simp
  next => exact bufferProposals_checked v ref chart sound amount targetNonnegative fits test invariant preserves seeds

end
end Cake.Cubic
