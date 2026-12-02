import Cake.SingleLog.BalancedProposal

/-! The public expensive-attempt entry point starts on the original bank,
performs the endpoint readings, rebuilds the old rates and recorded tests,
and runs the physical X/Y-family rounding pass. -/
namespace Cake.SingleLog.Balanced
open NearCubic NearCubic.Physical NearCubic.Rounding Finset Classical
open Cake.SingleLog.Mint Cake.SingleLog.Rounding
noncomputable section
variable {n a k t u : ℕ}

def FamilyBudget.rebuild (B : FamilyBudget n a k t) (D : Fin a → Cell n) (marks : List UnitPoint) :
    FamilyBudget n (addressCount D marks) k t where
  base z := B.base (locateAtom D marks z).1
  initial z := B.initial (locateAtom D marks z).1
  nonnegative z := B.nonnegative (locateAtom D marks z).1
  remaining := B.remaining
  bank := B.bank
  auxiliary := B.auxiliary
  scale := B.scale
  active := B.active
  bank_nonneg := B.bank_nonneg
  auxiliary_nonneg := B.auxiliary_nonneg
  scale_nonneg := B.scale_nonneg
  fits := B.fits

abbrev RebuiltRead (n : ℕ) (log : List (PhysicalTest n)) :=
  Fin (testCoordinates log).length → Fin n → ℝ

abbrev ProposedResult (k t : ℕ) (C : Finset (Fin n)) (log : List (PhysicalTest n)) (g : ℝ) (u : ℕ) :=
  Option (Proposal C log g u × PassResult n (Fintype.card (Kind k t n)))

/-- Every choice in this ordinary-query tree is a function of its explicit
numerical input, chart records, and eventual replies. It returns the new
readings, so the next step can use the very same subdivision and stock. -/
def rebuildAndPropose [NeZero n] [NeZero a] (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    (C : Finset (Fin n)) (log : List (PhysicalTest n)) (g : ℝ) (u : ℕ)
    (sig : Signature n) (w P exp : ℕ) (β : ℝ) :
    Dialogue (Fin n) (RebuiltRead n log × ProposedResult k t C log g u) := by
  let marks := testCoordinates log
  letI : NeZero (addressCount D marks) := ⟨(expanded_positive marks (NeZero.pos a)).ne'⟩
  exact (samples D marks).bind fun read =>
    (expensivePass (B.rebuild D marks) (expanded D marks read) C log g u sig w P exp β).bind
      fun result => .ret (read,result)

/-- Covers both possible outcomes of the first family round, after proving
that the fallback is unreachable. The returned subdivision partitions the
original bank and preserves every old rate integral. -/
theorem rebuildAndPropose_checked [NeZero n] [NeZero a] (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    {C : Finset (Fin n)} {log : List (PhysicalTest n)} {initial sig : Signature n}
    (v : Fin n → Valuation) (w P exp : ℕ) (β : ℝ) (degree : 8 ≤ exp) (large : 150*exp ≤ P)
    (buyers : n ≤ P) (colors : k+t+1+2*n ≤ P) (budget : w ≤ P)
    (beta : Rounding.stageScale P exp^30 ≤ β)
    (sound : ∀ z, Sound v [D z]) (normalized : ∀ i, (∑ z, (D z).mass i) = 1)
    (distinct : ∀ x, (∑ z, (atPoint x).cells [D z]) ≤ 1) (valid : ValidLogs D log)
    (group : ∀ i∈C, ∀ j∈C, initial i = initial j)
    (overflow : 8*(k-C.card+1) < (classes sig).card) (positives : n ≤ k) :
    let η := Rounding.coarseAccuracy P exp β
    let ε := Rounding.fineAccuracy P exp β
    let g := Rounding.stageScale P exp * η / (2*(n:ℝ))
    let u := (C.image sig).card/2
    let marks := testCoordinates log
    TestHistory v g initial sig log →
    Dialogue.Checked v (fun (out : RebuiltRead n log × ProposedResult k t C log g u) =>
      let E := expanded D marks out.1
      (∀ z, Sound v [E z]) ∧
      (∀ x, (∑ z, (atPoint x).cells [E z]) = ∑ z, (atPoint x).cells [D z]) ∧
      (∀ i (rate : Fin a → ℝ), (∑ z, (E z).mass i * rate (locateAtom D marks z).1) =
         ∑ z, (D z).mass i * rate z) ∧
      ProposalPost C log g u (B.rebuild D marks) E v sig w η ε out.2)
      (2*log.length*n + Rounding.roundNumber P exp * roundCost n (Fintype.card (Kind k t n)) w (2*u))
      (rebuildAndPropose B D C log g u sig w P exp β) := by
  intro η ε g u marks hist
  letI : NeZero (addressCount D marks) := ⟨(expanded_positive marks (NeZero.pos a)).ne'⟩
  obtain ⟨_,_,enough⟩ := overflow_pairs C sig positives overflow
  have build := rebuild_checked v D log sound distinct valid (fun z mem => (hist.members z mem).1)
  unfold rebuildAndPropose
  apply build.bind
  intro read info
  obtain ⟨soundE,covers,values,tests⟩ := info
  let E := expanded D marks read
  have norm (i : Fin n) : (∑ z, (E z).mass i) = 1 := by
    have h := values i (fun _ => 1)
    simpa only [mul_one, normalized i] using h
  have run := expensivePass_checked (B.rebuild D marks) E v w P exp β degree large buyers colors
    budget beta soundE norm tests group enough hist
  apply Dialogue.Checked.bind (n:=0) run
  intro result ok
  exact .ret ⟨soundE,covers,values,ok⟩

end
end Cake.SingleLog.Balanced
