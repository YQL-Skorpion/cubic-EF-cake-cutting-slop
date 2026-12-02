import Cake.Cubic.CompactFreshSafety
import Cake.Cubic.CompactTrialTaggedBadSeeds
import Cake.Cubic.FreshDialogueRounds
import Cake.Cubic.FreshRoundGeometric

/-! Per-proposal rejection on the actual physical dialogue, for every
legal reply policy. This bound can be used after a measured adaptive
handoff because the next block starts with an independent seed. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

theorem committedCompactRound_ne_miss (ref : Fin k) (target : Fin k → ℝ) {p : CompactProgress k}
    {q : CompactArcPlan k} (plan : chooseCompactRound ref target p = some q) (cap : ℕ) (out : TaggedArcResult k) :
    some (commitCompactRound cap p out q) ≠ missCompactRound p := by
  unfold missCompactRound
  split
  · simp
  · intro same
    have update := Option.some.inj same
    rcases q with _ | ⟨d,r⟩
    · have pending : p.1.1 = none := by
        cases previous : p.1.1 with
        | none => rfl
        | some buf =>
          unfold chooseCompactRound at plan
          rw [previous] at plan
          simp only [Option.isNone_some, Bool.false_eq_true, if_false] at plan
          split at plan
          · contradiction
          · cases pair : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) target <;>
              simp [pair] at plan
      have buffers := congrArg (fun s : CompactProgress k => s.1.1) update
      simp [commitCompactRound, pending] at buffers
    · have steps : p.2.1 ≠ 0 := by
        intro zero
        simp [chooseCompactRound,zero] at plan
      have rounds := congrArg (fun s : CompactProgress k => s.2.1) update
      change p.2.1-1 = p.2.1 at rounds
      omega

theorem compactFresh_reject_cert (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ)
    (cap : ℕ) {p : CompactProgress k} (good : p.Ready v ref bufferAmount)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ bufferAmount) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q) {bad : Set UnitPoint}
    (cover : let C := compactRoundChart ref target bufferAmount p q
      ∀ u out, TaggedArcPost v ref (u.val * total ref (taggedCells C.1)) C.2 C.1 out →
        out.passes scale ref threshold = false → u ∈ bad) (seed : UnitPoint) :
    Checked v (fun out => out = missCompactRound p → seed ∈ bad) (2*(k+1))
      (compactFreshRound ref scale threshold target bufferAmount cap (some p,seed)) := by
  let C := compactRoundChart ref target bufferAmount p q
  obtain ⟨sound,low,fits⟩ := compactRoundChart_ready ref target bufferAmount targets nonnegative good plan
  have startLow : 0 ≤ seed.val * total ref (taggedCells C.1) := mul_nonneg seed.property.1 (low.trans fits)
  have startHigh : seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
    mul_le_of_le_one_left (low.trans fits) seed.property.2
  have cut := taggedCircularChartCut_checked v ref _ C.2 C.1 sound startLow startHigh low fits
  simp only [compactFreshRound, Option.elim_some, plan, compactProposal]
  simpa only [Nat.add_zero] using cut.bind (n := 0)
    (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
    (p' := fun out => out = missCompactRound p → seed ∈ bad) (fun out verified => by
      apply Checked.ret
      by_cases pass : out.passes scale ref threshold = true
      · rw [if_pos pass]
        exact fun same => (committedCompactRound_ne_miss ref target plan cap out same).elim
      · rw [if_neg pass]
        exact fun _ => cover seed out verified (Bool.eq_false_of_not_eq_true pass))

theorem compactFresh_block_rejection (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ)
    (cap : ℕ) {p : CompactProgress k} (good : p.Ready v ref bufferAmount)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ bufferAmount) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q)
    (positive : 0 < total ref (taggedCells (compactRoundChart ref target bufferAmount p q).1))
    (π : ReplyPolicy v) (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    let C := (compactRoundChart ref target bufferAmount p q).1
    let A := virtualChartLayout (taggedCells C)
    let D := drawMachine _ (borel_compactFreshRound ref scale threshold target bufferAmount cap) (some p)
      (2*(k+1)) render fallback
    tapeLaw {tape | ((D.decode (D.compile.state π tape (2*(k+1)+1))).checkpoint
      (compactFreshRound ref scale threshold target bufferAmount cap)) = missCompactRound p} ≤
    2 * (ENNReal.ofReal (total ref (taggedCells C)))⁻¹ *
      (A.joined (v ref)).measure.restrict (Ioc 0 A.length) (taggedChartBad v scale threshold ref C) := by
  obtain ⟨sound,low,fits⟩ := compactRoundChart_ready ref target bufferAmount targets nonnegative good plan
  obtain ⟨bad,measured,bound,cover⟩ := taggedCircular_rejection_cover sound scale threshold positive low fits
  refine (measure_mono (t := (fun tape : RandomTape => tape 0) ⁻¹' bad) ?_).trans ?_
  · intro tape rejected
    exact drawMachine_checkpoint_checked (borel_compactFreshRound ref scale threshold target bufferAmount cap)
      _ render fallback π tape (some p) (post := fun seed out => out = missCompactRound p → seed ∈ bad)
      (compactFresh_reject_cert ref scale threshold target bufferAmount cap good targets nonnegative plan cover) rejected
  · rwa [← Measure.map_apply (measurable_pi_apply 0) measured, tapeLaw_coordinate]

def compactMissPath (p : CompactProgress k) (j : ℕ) : CompactCheckpoint k :=
  if j < p.2.2 then some (p.1,(p.2.1,p.2.2-j)) else none

omit [NeZero k] in
theorem compactMissPath_succ (p : CompactProgress k) {j : ℕ} (before : j < p.2.2) :
    missCompactRound (p.1,(p.2.1,p.2.2-j)) = compactMissPath p (j+1) := by
  unfold missCompactRound compactMissPath
  dsimp only
  split <;> split <;> simp_all <;> omega

theorem compactFresh_consecutive_rejection (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ)
    (cap : ℕ) {p : CompactProgress k} (good : p.Ready v ref bufferAmount)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ bufferAmount) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q)
    (positive : 0 < total ref (taggedCells (compactRoundChart ref target bufferAmount p q).1))
    (count : ℕ) (available : count ≤ p.2.2)
    (π : ReplyPolicy v) (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    let C := (compactRoundChart ref target bufferAmount p q).1
    let A := virtualChartLayout (taggedCells C)
    tapeLaw {tape | followsRoundPlan (borel_compactFreshRound ref scale threshold target bufferAmount cap)
      (2*(k+1)) render fallback count (compactMissPath p) π tape} ≤
    (2 * (ENNReal.ofReal (total ref (taggedCells C)))⁻¹ *
      (A.joined (v ref)).measure.restrict (Ioc 0 A.length) (taggedChartBad v scale threshold ref C))^count := by
  obtain ⟨sound,low,fits⟩ := compactRoundChart_ready ref target bufferAmount targets nonnegative good plan
  obtain ⟨bad,measured,bound,cover⟩ := taggedCircular_rejection_cover sound scale threshold positive low fits
  refine (followsRoundPlan_probability_le (borel_compactFreshRound ref scale threshold target bufferAmount cap)
    (2*(k+1)) render fallback count (compactMissPath p) π measured ?_).trans (pow_le_pow_left' bound _)
  intro j within u
  have fits : j < p.2.2 := within.trans_le available
  have current : compactMissPath p j = some (p.1,(p.2.1,p.2.2-j)) := if_pos fits
  rw [current, ← compactMissPath_succ p fits]
  exact compactFresh_reject_cert ref scale threshold target bufferAmount cap
    (p := (p.1,p.2.1,p.2.2-j)) good targets nonnegative plan cover u

end
end Cake.Cubic
