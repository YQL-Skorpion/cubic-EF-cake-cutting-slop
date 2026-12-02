import Cake.Cubic.CompactFreshSafety
import Cake.Cubic.CompactTrialTaggedBadSeeds

/-! A donor has never received a transfer. The reference controller
never fills a recipient above its target. Restrict attention to current
surplus bins to preserve their original bad-mass upper bound. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue
open scoped Classical ENNReal
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def CompactProgress.DonorBound (ref : Fin k) (target : Fin k → ℝ) (w : ParentContent k ℝ≥0∞)
    (bound : Fin k → ℝ≥0∞) (p : CompactProgress k) : Prop :=
  ∀ a, (p.1.1 = none ∨ target a < total ref (taggedCells (p.1.2 a))) → w.total (p.1.2 a) ≤ bound a

omit [NeZero k] in
theorem chooseCompactRound_transfer {ref : Fin k} {target : Fin k → ℝ} {p : CompactProgress k} {d r : Fin k}
    (plan : chooseCompactRound ref target p = some (some (d,r))) :
    p.1.1 ≠ none ∧ 0 < p.2.1 ∧
      target d < total ref (taggedCells (p.1.2 d)) ∧ total ref (taggedCells (p.1.2 r)) < target r := by
  by_cases absent : p.1.1 = none
  · simp [chooseCompactRound, absent] at plan
  · have present : p.1.1.isNone = false := by cases stored : p.1.1 <;> simp_all
    by_cases empty : p.2.1 = 0
    · simp [chooseCompactRound, present, empty] at plan
    · have pair : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) target = some (d,r) := by
        simp only [chooseCompactRound, present, Bool.false_eq_true, if_false, empty, Option.map_eq_some_iff,
          Option.some.injEq] at plan
        obtain ⟨a, ha, rfl⟩ := plan
        exact ha
      exact ⟨absent, Nat.pos_of_ne_zero empty, referencePair_sound pair⟩

theorem commitCompactRound_donorBound (ref : Fin k) (target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)
    (w : ParentContent k ℝ≥0∞) (bound : Fin k → ℝ≥0∞)
    {p : CompactProgress k} (good : p.DonorBound ref target w bound) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q) (seed : UnitPoint) (out : TaggedArcResult k)
    (valid : let pair := compactRoundChart ref target amount p q
      TaggedArcPost v ref (seed.val * total ref (taggedCells pair.1)) pair.2 pair.1 out) :
    (commitCompactRound cap p out q).DonorBound ref target w bound := by
  rcases q with _ | ⟨d,r⟩
  · have pending : p.1.1 = none := by
      by_contra! h
      have shown : p.1.1.isNone = false := by cases stored : p.1.1 <;> simp_all
      unfold chooseCompactRound at plan
      rw [shown] at plan
      simp only [Bool.false_eq_true, if_false] at plan
      split at plan
      · contradiction
      · simp [Option.map_eq_some_iff] at plan
    have lost := valid.conserves_parentContent w
    intro a _
    by_cases eq : a = 0
    · subst a
      simp only [commitCompactRound, Function.update_self]
      exact (le_add_self).trans (lost ▸ good 0 (Or.inl pending))
    · simpa only [commitCompactRound, Function.update_of_ne eq] using good a (Or.inl pending)
  · obtain ⟨pending, _, hd, hr⟩ := chooseCompactRound_transfer plan
    have dr : d ≠ r := fun eq => by subst r; exact lt_asymm hd hr
    have vals := commitReferenceArc_amounts (bins := taggedBinsPhysical p.1.2) (target := target)
      (d := d) (r := r) valid.physical hd hr
    rw [← commitTaggedArc_physical] at vals
    have lost := valid.conserves_parentContent w
    intro a active
    change (p.1.1 = none ∨ target a < total ref (taggedCells (commitTaggedArc p.1.2 d r out a))) at active
    rcases active with impossible | active
    · exact (pending impossible).elim
    by_cases ad : a = d
    · subst a
      simp only [commitCompactRound, commitTaggedArc]
      exact (le_add_self).trans (lost ▸ good d (Or.inr hd))
    · by_cases ar : a = r
      · subst a
        change target r < total ref (taggedBinsPhysical (commitTaggedArc p.1.2 d r out) r) at active
        rw [congrFun vals r, referenceMove, if_neg dr.symm, if_pos rfl] at active
        rw [sub_zero] at active
        have addCap := min_le_right (total ref (taggedCells (p.1.2 d)) - target d)
          (target r - total ref (taggedCells (p.1.2 r)))
        change target r < total ref (taggedCells (p.1.2 r)) +
          min (total ref (taggedCells (p.1.2 d)) - target d) (target r - total ref (taggedCells (p.1.2 r))) at active
        exfalso
        linarith only [active, addCap]
      · simp only [commitTaggedArc, if_neg ad, if_neg ar] at active
        simpa only [commitCompactRound, commitTaggedArc, if_neg ad, if_neg ar] using good a (Or.inr active)

theorem compactFreshRound_checked_invariant (ref : Fin k) (scale threshold target : Fin k → ℝ)
    (amount : ℝ) (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) (cap : ℕ)
    (P : CompactProgress k → Prop)
    (keep : ∀ p, P p → ∀ q, chooseCompactRound ref target p = some q → ∀ (seed : UnitPoint) out,
      (let data := compactRoundChart ref target amount p q
      TaggedArcPost v ref (seed.val * total ref (taggedCells data.1)) data.2 data.1 out) →
      out.passes scale ref threshold = true → P (commitCompactRound cap p out q))
    (retry : ∀ p, P p → ∀ a ∈ missCompactRound p, P a)
    (checkpoint : CompactCheckpoint k)
    (good : ∀ p ∈ checkpoint, p.Ready v ref amount ∧ P p) (seed : UnitPoint) :
    Checked v (fun result => ∀ p ∈ result, p.Ready v ref amount ∧ P p) (2*(k+1))
      (compactFreshRound ref scale threshold target amount cap (checkpoint,seed)) := by
  cases checkpoint with
  | none => exact .ret good
  | some p =>
    unfold compactFreshRound
    dsimp only [Option.elim_some]
    cases chosen : chooseCompactRound ref target p with
    | none => exact .ret good
    | some q =>
      change Checked v (fun result => ∀ a ∈ result, a.Ready v ref amount ∧ P a) (2*(k+1))
        (compactProposal ref scale threshold target amount cap p q seed)
      obtain ⟨ready, hold⟩ := good p (by simp)
      let data := compactRoundChart ref target amount p q
      obtain ⟨sound, low, fits⟩ := compactRoundChart_ready ref target amount targets nonnegative ready chosen
      have certified := taggedCircularChartCut_checked v ref (seed.val * total ref (taggedCells data.1))
        data.2 data.1 sound (mul_nonneg seed.property.1 (low.trans fits))
        (mul_le_of_le_one_left (low.trans fits) seed.property.2) low fits
      unfold compactProposal
      dsimp only
      simpa only [Nat.add_zero] using certified.bind (n := 0)
        (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
        (p' := fun result => ∀ a ∈ result, a.Ready v ref amount ∧ P a) (fun out valid => by
          by_cases pass : out.passes scale ref threshold = true
          · rw [if_pos pass]
            apply Checked.ret
            intro a ha
            obtain rfl : commitCompactRound cap p out q = a := by simpa using ha
            exact ⟨commitCompactRound_ready ref target amount cap ready chosen seed out valid,
              keep p hold q chosen seed out valid pass⟩
          · rw [if_neg pass]
            exact .ret (fun a ha => ⟨missCompactRound_ready ref amount ready a ha, retry p hold a ha⟩))

theorem compactFreshRound_donorInvariant (ref : Fin k) (scale threshold target : Fin k → ℝ)
    (amount : ℝ) (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) (cap : ℕ)
    (w : ParentContent k ℝ≥0∞) (bound : Fin k → ℝ≥0∞) (checkpoint : CompactCheckpoint k)
    (good : ∀ p ∈ checkpoint, p.Ready v ref amount ∧ p.DonorBound ref target w bound) (seed : UnitPoint) :
    Checked v (fun result => ∀ p ∈ result, p.Ready v ref amount ∧ p.DonorBound ref target w bound)
      (2*(k+1)) (compactFreshRound ref scale threshold target amount cap (checkpoint,seed)) := by
  apply compactFreshRound_checked_invariant ref scale threshold target amount targets nonnegative cap
    (CompactProgress.DonorBound ref target w bound) _ _ checkpoint good seed
  · intro p hyp q chosen u out valid _
    exact commitCompactRound_donorBound ref target amount cap w bound hyp chosen u out valid
  · intro p hyp a ha
    unfold missCompactRound at ha
    split at ha
    · simp at ha
    · obtain rfl : (p.1,(p.2.1,p.2.2-1)) = a := by simpa using ha
      exact hyp

end
end Cake.Cubic
