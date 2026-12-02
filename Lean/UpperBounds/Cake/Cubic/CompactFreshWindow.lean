import Cake.Cubic.CompactFreshProbability

/-! Exhausting a fresh capped window entails a failure at every proposal
in that window. An accepted proposal resets the attempt counter, so no
later transfer can exhaust its own window during the remaining slots. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}
variable (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)
variable (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount)

local notation "D" => compactFreshRound ref scale threshold target amount cap
local notation "DB" => borel_compactFreshRound ref scale threshold target amount cap
local notation "Q" => (2*(k+1))
local notation "Good" => CompactCheckpoint.Ready v ref amount

def CompactRoundEffect (cap : ℕ) (p : CompactProgress k) (result : CompactCheckpoint k) : Prop :=
  result = missCompactRound p ∨ result = some p ∨ ∃ next, result = some next ∧ next.2.2 = cap

include targets nonnegative in
theorem compactFresh_effect (p : CompactProgress k) (good : p.Ready v ref amount) (seed : UnitPoint) :
    Checked v (fun final => Good final ∧ CompactRoundEffect cap p final) Q (D (some p,seed)) := by
  have valid := compactFreshRound_certified ref scale threshold target amount targets nonnegative cap
    (p := some p) (fun progress h => by simpa [Option.mem_def] using (Option.some.inj (Option.mem_def.mp h) ▸ good)) seed
  refine valid.1.and ?_
  unfold compactFreshRound
  dsimp only [Option.elim_some]
  cases plan : chooseCompactRound ref target p with
  | none => exact .ret (Or.inr (Or.inl rfl))
  | some q =>
    let C := compactRoundChart ref target amount p q
    obtain ⟨source,lo,hi⟩ := compactRoundChart_ready ref target amount targets nonnegative good plan
    have startLo : 0 ≤ seed.val * total ref (taggedCells C.1) := mul_nonneg seed.property.1 (lo.trans hi)
    have startHi : seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
      mul_le_of_le_one_left (lo.trans hi) seed.property.2
    have cut := taggedCircularChartCut_checked v ref _ C.2 C.1 source startLo startHi lo hi
    unfold compactProposal
    dsimp only [Option.elim_some]
    simpa only [Nat.add_zero] using cut.bind (n := 0)
      (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
      (p' := CompactRoundEffect cap p) (fun out _ => by
        apply Checked.ret
        split
        · refine Or.inr (Or.inr ⟨_,rfl,?_⟩)
          rcases q with _ | ⟨_,_⟩ <;> rfl
        · exact Or.inl rfl)

omit [NeZero k] in
theorem compactMissPath_initial (p : CompactProgress k) (nonempty : 0 < p.2.2) : compactMissPath p 0 = some p := by
  rcases p with ⟨⟨buf,bins⟩,⟨fuel,tries⟩⟩
  simp [compactMissPath,nonempty]

omit [NeZero k] in
theorem compactMissPath_shift (p : CompactProgress k) (n : ℕ) :
    compactMissPath (p.1,p.2.1,p.2.2-1) n = compactMissPath p (n+1) := by
  unfold compactMissPath
  dsimp only
  split <;> split <;> simp_all <;> omega

variable (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k))

local notation "chain" => freshRoundsOutput DB Q render fallback

include targets nonnegative in
theorem compactFresh_window_ne_none (π : ReplyPolicy v) (tape : RandomTape) (n : ℕ) (p : CompactProgress k)
    (good : p.Ready v ref amount) (before : n < p.2.2) (bounded : n ≤ cap) :
    chain π n (some p) tape ≠ none := by
  induction n generalizing p π tape with
  | zero =>
    rw [freshRoundsOutput,Nat.zero_mul]
    exact Option.some_ne_none _
  | succ n ih =>
    let one := drawMachine D DB (some p) Q render fallback
    let h := one.compile.state π tape (Q+1)
    let first := (one.decode h).checkpoint D
    have returned : Good first ∧ CompactRoundEffect cap p first := by
      exact drawMachine_checkpoint_checked DB Q render fallback π tape (some p)
        (post := fun _ result => Good result ∧ CompactRoundEffect cap p result)
        (compactFresh_effect ref scale threshold target amount cap targets nonnegative p good)
    rw [freshRounds_succ_output]
    change chain (π.withPrefix h) n first (suffixTape (Q+1) tape) ≠ none
    rcases returned.2 with rejected | idle | ⟨next,advanced,restart⟩
    · have notLast : ¬ p.2.2 ≤ 1 := by omega
      have next := show first = some (p.1,p.2.1,p.2.2-1) by simpa only [missCompactRound,if_neg notLast] using rejected
      rw [next]
      exact ih _ _ _ good (by dsimp; omega) (by omega)
    · rw [idle]
      exact ih _ _ _ good (by omega) (by omega)
    · have nextGood := returned.1 next (Option.mem_def.mpr advanced)
      rw [advanced]
      exact ih _ _ _ nextGood (by omega) (by omega)

include targets nonnegative in
theorem compactFresh_window_follows_miss (π : ReplyPolicy v) (tape : RandomTape) (n : ℕ) (p : CompactProgress k)
    (good : p.Ready v ref amount) (length : n = p.2.2) (bounded : n ≤ cap) (positive : 0 < n)
    (failed : chain π n (some p) tape = none) :
    followsRoundPlan DB Q render fallback n (compactMissPath p) π tape := by
  induction n generalizing p π tape with
  | zero => omega
  | succ n ih =>
    let one := drawMachine D DB (some p) Q render fallback
    let h := one.compile.state π tape (Q+1)
    let first := (one.decode h).checkpoint D
    have returned : Good first ∧ CompactRoundEffect cap p first := by
      exact drawMachine_checkpoint_checked DB Q render fallback π tape (some p)
        (post := fun _ result => Good result ∧ CompactRoundEffect cap p result)
        (compactFresh_effect ref scale threshold target amount cap targets nonnegative p good)
    rw [freshRounds_succ_output] at failed
    change chain (π.withPrefix h) n first (suffixTape (Q+1) tape) = none at failed
    have miss : first = missCompactRound p := by
      rcases returned.2 with rejected | idle | ⟨next,advanced,restart⟩
      · exact rejected
      · rw [idle] at failed
        exact (compactFresh_window_ne_none ref scale threshold target amount cap targets nonnegative render fallback
          (π.withPrefix h) (suffixTape (Q+1) tape) n p good (by omega) (by omega) failed).elim
      · have nextGood := returned.1 next (Option.mem_def.mpr advanced)
        rw [advanced] at failed
        exact (compactFresh_window_ne_none ref scale threshold target amount cap targets nonnegative render fallback
          (π.withPrefix h) (suffixTape (Q+1) tape) n next nextGood (by omega) (by omega) failed).elim
    simp only [followsRoundPlan,compactMissPath_initial p (by omega : 0 < p.2.2)]
    change first = compactMissPath p 1 ∧ _
    refine ⟨miss.trans (by simpa only [Nat.zero_add,Nat.sub_zero] using compactMissPath_succ p (by omega : 0 < p.2.2)), ?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      have notLast : ¬ p.2.2 ≤ 1 := by omega
      have next := show first = some (p.1,p.2.1,p.2.2-1) by simpa only [missCompactRound,if_neg notLast] using miss
      rw [next] at failed
      have shifted : compactMissPath (k := k) (p.1,p.2.1,p.2.2-1) = fun j => compactMissPath p (j+1) :=
        funext (compactMissPath_shift p)
      rw [← shifted]
      exact ih _ _ _ good (by dsimp; omega) (by omega) (Nat.zero_lt_succ _) failed

include targets nonnegative in
theorem compactFresh_window_exhaustion (π : ReplyPolicy v) (p : CompactProgress k) (good : p.Ready v ref amount)
    (length : cap = p.2.2) (positive : 0 < cap) {q : CompactArcPlan k} (plan : chooseCompactRound ref target p = some q)
    (positiveChart : 0 < total ref (taggedCells (compactRoundChart ref target amount p q).1)) :
    let C := (compactRoundChart ref target amount p q).1
    let A := virtualChartLayout (taggedCells C)
    tapeLaw {tape | chain π cap (some p) tape = none} ≤
      (2 * (ENNReal.ofReal (total ref (taggedCells C)))⁻¹ *
        (A.joined (v ref)).measure.restrict (Set.Ioc 0 A.length) (taggedChartBad v scale threshold ref C))^cap := by
  refine (measure_mono (t := {tape | followsRoundPlan DB Q render fallback cap (compactMissPath p) π tape}) ?_).trans ?_
  · intro tape failed
    exact compactFresh_window_follows_miss ref scale threshold target amount cap targets nonnegative render fallback
      π tape cap p good length le_rfl positive failed
  · exact compactFresh_consecutive_rejection ref scale threshold target amount cap good targets nonnegative plan positiveChart
      cap (le_of_eq length) π render fallback

include targets nonnegative in
theorem compactFresh_window_bound_by_cover (π : ReplyPolicy v) (p : CompactProgress k) (good : p.Ready v ref amount)
    (length : cap = p.2.2) (positive : 0 < cap) {q : CompactArcPlan k} (plan : chooseCompactRound ref target p = some q)
    {bad : Set UnitPoint} (measured : MeasurableSet bad) {δ : ℝ≥0∞} (bound : uniformUnit bad ≤ δ)
    (cover : let C := compactRoundChart ref target amount p q
      ∀ u out, TaggedArcPost v ref (u.val * total ref (taggedCells C.1)) C.2 C.1 out →
        out.passes scale ref threshold = false → u ∈ bad) :
    tapeLaw {tape | chain π cap (some p) tape = none} ≤ δ^cap := by
  refine (measure_mono (t := {tape | followsRoundPlan DB Q render fallback cap (compactMissPath p) π tape}) ?_).trans ?_
  · intro tape failed
    exact compactFresh_window_follows_miss ref scale threshold target amount cap targets nonnegative render fallback
      π tape cap p good length le_rfl positive failed
  · refine (followsRoundPlan_probability_le DB Q render fallback cap (compactMissPath p) π measured ?_).trans
      (pow_le_pow_left' bound cap)
    intro j before u
    have fits : j < p.2.2 := before.trans_le (le_of_eq length)
    have current : compactMissPath p j = some (p.1,p.2.1,p.2.2-j) := if_pos fits
    rw [current, ← compactMissPath_succ p fits]
    exact compactFresh_reject_cert ref scale threshold target amount cap
      (p := (p.1,p.2.1,p.2.2-j)) good targets nonnegative plan cover u

include targets nonnegative in
theorem compactFresh_active_effect (p : CompactProgress k) (good : p.Ready v ref amount)
    (active : chooseCompactRound ref target p ≠ none) (seed : UnitPoint) :
    Checked v (fun final => final = missCompactRound p ∨ ∃ next, final = some next ∧ next.2.2 = cap)
      Q (D (some p,seed)) := by
  unfold compactFreshRound
  dsimp only [Option.elim_some]
  cases plan : chooseCompactRound ref target p with
  | none => contradiction
  | some q =>
    let C := compactRoundChart ref target amount p q
    obtain ⟨source,lo,hi⟩ := compactRoundChart_ready ref target amount targets nonnegative good plan
    have startLo : 0 ≤ seed.val * total ref (taggedCells C.1) := mul_nonneg seed.property.1 (lo.trans hi)
    have startHi : seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
      mul_le_of_le_one_left (lo.trans hi) seed.property.2
    have cut := taggedCircularChartCut_checked v ref _ C.2 C.1 source startLo startHi lo hi
    unfold compactProposal
    dsimp only [Option.elim_some]
    simpa only [Nat.add_zero] using cut.bind (n := 0)
      (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
      (p' := fun final => final = missCompactRound p ∨ ∃ next, final = some next ∧ next.2.2 = cap) (fun out _ => by
        apply Checked.ret
        split
        · refine Or.inr ⟨_,rfl,?_⟩
          rcases q with _ | ⟨_,_⟩ <;> rfl
        · exact Or.inl rfl)

end
end Cake.Cubic
