import Cake.Cubic.CompactFreshProposal

/-! A legal proposal preserves the validity of all recorded charts and
all cached bin prices. A rejected charged proposal preserves the ledgers. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def CompactProgress.Ready (v : Fin k → Valuation) (ref : Fin k) (bufferAmount : ℝ) (p : CompactProgress k) : Prop :=
  (∀ j, TaggedParentChart.Correct v (p.1.2 j)) ∧
  (∀ chart ∈ p.1.1, TaggedParentChart.Correct v chart) ∧
  (p.1.1 = none → bufferAmount ≤ total ref (taggedCells (p.1.2 0)))

def CompactCheckpoint.Ready (v : Fin k → Valuation) (ref : Fin k) (bufferAmount : ℝ) (p : CompactCheckpoint k) : Prop :=
  ∀ progress ∈ p, CompactProgress.Ready v ref bufferAmount progress

omit [NeZero k] in
private theorem option_checked_some {P : Type*} {a : P} {f : P → Prop} :
    (∀ b ∈ (some a : Option P), f b) ↔ f a := by simp

theorem compactRoundChart_ready (ref : Fin k) (target : Fin k → ℝ) (amount : ℝ)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) {p : CompactProgress k}
    (good : p.Ready v ref amount) {q : CompactArcPlan k} (plan : chooseCompactRound ref target p = some q) :
    let data := compactRoundChart ref target amount p q
    TaggedParentChart.Correct v data.1 ∧ 0 ≤ data.2 ∧ data.2 ≤ total ref (taggedCells data.1) := by
  unfold chooseCompactRound at plan
  split at plan
  next noBuffer =>
    obtain rfl : q = none := (Option.some.inj plan).symm
    have pending : p.1.1 = none := by simpa using noBuffer
    exact ⟨good.1 0,nonnegative,good.2.2 pending⟩
  next hasBuffer =>
    split at plan
    · simp at plan
    · rcases pair : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) target with _ | ⟨d,r⟩
      · simp [pair] at plan
      · simp only [pair, Option.map_some, Option.some.injEq] at plan
        subst q
        have signs := referencePair_sound pair
        exact ⟨good.1 d, (lt_min (sub_pos.mpr signs.1) (sub_pos.mpr signs.2)).le,
          (min_le_left ..).trans (sub_le_self _ (targets d))⟩

theorem commitCompactRound_ready (ref : Fin k) (target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)
    {p : CompactProgress k} (good : p.Ready v ref amount) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q) (seed : UnitPoint) (out : TaggedArcResult k)
    (valid : let pair := compactRoundChart ref target amount p q
      TaggedArcPost v ref (seed.val * total ref (taggedCells pair.1)) pair.2 pair.1 out) :
    (commitCompactRound cap p out q).Ready v ref amount := by
  rcases q with _ | ⟨d,r⟩
  · change _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases first : j = 0
      · subst j
        simpa only [commitCompactRound, Function.update_self] using valid.second.right
      · simpa only [commitCompactRound, Function.update_of_ne first] using good.1 j
    · exact option_checked_some.mpr valid.second.left
    · simp [commitCompactRound]
  · have notPending : p.1.1 ≠ none := by
      intro pending
      simp [chooseCompactRound, pending] at plan
    refine ⟨commitTaggedArc_correct (r := r) valid good.1,good.2.1,?_⟩
    exact fun h => (notPending h).elim

theorem missCompactRound_ready (ref : Fin k) (amount : ℝ) {p : CompactProgress k}
    (good : p.Ready v ref amount) : (missCompactRound p).Ready v ref amount := by
  unfold missCompactRound
  split
  · simp [CompactCheckpoint.Ready]
  · exact option_checked_some.mpr good

theorem compactProposal_certified (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) (cap : ℕ) {p : CompactProgress k}
    (good : p.Ready v ref amount) {q : CompactArcPlan k} (plan : chooseCompactRound ref target p = some q)
    (seed : UnitPoint) :
    (Checked v (CompactCheckpoint.Ready v ref amount) (2*(k+1))
      (compactProposal ref scale threshold target amount cap p q seed)) ∧
    Feasible v (compactProposal ref scale threshold target amount cap p q seed) := by
  let C := compactRoundChart ref target amount p q
  obtain ⟨sound, low, fits⟩ := compactRoundChart_ready ref target amount targets nonnegative good plan
  obtain ⟨beginLow,beginHigh⟩ : 0 ≤ seed.val * total ref (taggedCells C.1) ∧
      seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
    ⟨mul_nonneg seed.property.1 (low.trans fits),mul_le_of_le_one_left (low.trans fits) seed.property.2⟩
  have checked := taggedCircularChartCut_checked v ref _ C.2 C.1 sound beginLow beginHigh low fits
  have permitted := taggedCircularChartCut_feasible v ref _ C.2 C.1 sound beginLow beginHigh low fits
  unfold compactProposal
  dsimp only
  refine ⟨?_, permitted.bind_all _ (fun _ => .ret _)⟩
  simpa only [Nat.add_zero] using checked.bind (n := 0)
    (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
    (p' := CompactCheckpoint.Ready v ref amount) (fun out valid => by
      split
      · exact .ret (option_checked_some.mpr (commitCompactRound_ready ref target amount cap good plan seed out valid))
      · exact .ret (missCompactRound_ready ref amount good))

theorem compactFreshRound_certified (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ)
    (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) (cap : ℕ) {p : CompactCheckpoint k}
    (good : p.Ready v ref amount) (seed : UnitPoint) :
    (Checked v (CompactCheckpoint.Ready v ref amount) (2*(k+1))
      (compactFreshRound ref scale threshold target amount cap (p,seed))) ∧
    Feasible v (compactFreshRound ref scale threshold target amount cap (p,seed)) := by
  rcases p with _ | p
  · exact ⟨.ret good,.ret _⟩
  · unfold compactFreshRound
    dsimp only [Option.elim_some]
    cases plan : chooseCompactRound ref target p with
    | none => exact ⟨.ret good,.ret _⟩
    | some q =>
      exact compactProposal_certified ref scale threshold target amount targets nonnegative cap
        (option_checked_some.mp good) plan seed

end
end Cake.Cubic
