import Cake.Cubic.CompactFreshCoverage
import Cake.Cubic.DrainTrialSectionProbability

/-! A conditional cap-exhaustion bound at every possible public transfer
entry, followed by a union bound over the actual proposal times. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}
variable (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)

def compactFullEntry (ref : Fin k) (target : Fin k → ℝ) (cap : ℕ) (p : CompactCheckpoint k) : Bool :=
  p.elim false fun progress => decide (progress.2.2 = cap) && (chooseCompactRound ref target progress).isSome

theorem measurable_compactFullEntry (ref : Fin k) (target : Fin k → ℝ) (cap : ℕ) :
    Measurable (compactFullEntry ref target cap) := by
  let P := CompactProgress k
  have tries : Measurable (fun p : P => decide (p.2.2 = cap)) :=
    (measurable_of_countable (fun n : ℕ => decide (n = cap))).comp measurable_snd.snd
  have active : Measurable (fun p : P => (chooseCompactRound ref target p).isSome) :=
    measurable_option_isSome.comp (measurable_chooseCompactRound ref target)
  have core : Measurable (fun p : P => decide (p.2.2 = cap) && (chooseCompactRound ref target p).isSome) :=
    (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2)).comp (tries.prodMk active)
  exact (measurable_option_elim_with (core.comp measurable_snd) (measurable_const (a := false))).comp
    ((measurable_const (a := ())).prodMk measurable_id)

omit [NeZero k] in
theorem compactFullEntry_iff {ref : Fin k} {target : Fin k → ℝ} {cap : ℕ} {p : CompactCheckpoint k} :
    compactFullEntry ref target cap p = true ↔
      ∃ current, p = some current ∧ current.2.2 = cap ∧ chooseCompactRound ref target current ≠ none := by
  cases p <;> simp [compactFullEntry,Option.isSome_iff_ne_none]

local notation "D" => compactFreshRound ref scale threshold target amount cap
local notation "DB" => borel_compactFreshRound ref scale threshold target amount cap
local notation "Q" => (2*(k+1))

variable (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k))
variable (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount)

local notation "M" => freshRounds DB Q render fallback
local notation "chain" => freshRoundsOutput DB Q render fallback

def CompactLiveInvariant (v : Fin k → Valuation) (ref : Fin k) (amount : ℝ) (extra : CompactProgress k → Prop)
    (checkpoint : CompactCheckpoint k) : Prop := ∀ p ∈ checkpoint, p.Ready v ref amount ∧ extra p

def CompactUniformCover (v : Fin k → Valuation) (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ)
    (δ : ℝ≥0∞) (extra : CompactProgress k → Prop) : Prop :=
  ∀ p, p.Ready v ref amount → extra p → ∀ q, chooseCompactRound ref target p = some q →
    let C := compactRoundChart ref target amount p q
    ∃ bad : Set UnitPoint, MeasurableSet bad ∧ uniformUnit bad ≤ δ ∧
      ∀ u out, TaggedArcPost v ref (u.val * total ref (taggedCells C.1)) C.2 C.1 out →
        out.passes scale ref threshold = false → u ∈ bad

include targets nonnegative in
theorem compactFresh_cap_failure_at (N j : ℕ) (within : j+cap ≤ N) (positive : 0 < cap)
    (start : CompactCheckpoint k) (safe : CompactProgress k → Prop) (initial : CompactLiveInvariant v ref amount safe start)
    (invariant : ∀ p, CompactLiveInvariant v ref amount safe p → ∀ u,
      Checked v (CompactLiveInvariant v ref amount safe) Q (D (p,u)))
    {δ : ℝ≥0∞} (uniform : CompactUniformCover v ref scale threshold target amount δ safe)
    (π : ReplyPolicy v) :
    let A := M N start
    let get := fun tape i => FreshRoundState.checkpoint D N (A.decode (A.compile.state π tape (i*(Q+1))))
    tapeLaw {tape | compactFullEntry ref target cap (get tape j) = true ∧ get tape (j+cap) = none} ≤ δ^cap := by
  let A := M N start
  let time := j*(Q+1)
  let get (h : History) := FreshRoundState.checkpoint D N (A.decode h)
  let E : Set (History × RandomTape) := {x | compactFullEntry ref target cap (get x.1) = true ∧
    get (A.compile.continueFrom π x.1 x.2 (cap*(Q+1))) = none}
  have observable : Measurable get := (FreshRoundState.measurable_checkpoint DB N).comp A.decode_measurable
  have eMeas : MeasurableSet E := by
    have startMeasured : MeasurableSet {x : History × RandomTape | compactFullEntry ref target cap (get x.1) = true} :=
      ((measurable_compactFullEntry ref target cap).comp (observable.comp measurable_fst)) (measurableSet_singleton true)
    have noneMeasured : MeasurableSet {x : History × RandomTape |
        get (A.compile.continueFrom π x.1 x.2 (cap*(Q+1))) = none} := by
      have observation := (measurable_option_isNone.comp (observable.comp (A.compile.measurable_continueFrom π (cap*(Q+1)))))
        (measurableSet_singleton true)
      simpa [Set.preimage,Option.isNone_iff_eq_none] using observation
    exact startMeasured.inter noneMeasured
  have bound := A.compile.fixed_stage_failure_le π time eMeas (early := ∅) MeasurableSet.empty (later := δ^cap)
  have after : ∀ tape,
      tapeLaw (Prod.mk (A.compile.state π tape time) ⁻¹' E) ≤ δ^cap := by
    intro tape
    let h := A.compile.state π tape time
    by_cases active : compactFullEntry ref target cap (get h) = true
    · obtain ⟨p, current, fuel, chosen⟩ := compactFullEntry_iff.mp active
      obtain ⟨q, plan⟩ := Option.ne_none_iff_exists'.mp chosen
      have read : CompactLiveInvariant v ref amount safe (get h) := by
        have obs := freshRounds_prefix_checkpoint DB Q render fallback π tape N j start (by omega)
        change CompactLiveInvariant v ref amount safe
          (FreshRoundState.checkpoint D N (A.decode (A.compile.state π tape (j*(Q+1)))))
        rw [obs]
        exact freshRoundsOutput_invariant DB Q render fallback π tape j start _ initial invariant
      obtain ⟨ready,clean⟩ := read p (Option.mem_def.mpr current)
      obtain ⟨bad,badMeas,badSize,cover⟩ := uniform p ready clean q plan
      refine (measure_mono (t := {fresh | chain (π.withPrefix h) cap (some p) fresh = none}) ?_).trans ?_
      · intro fresh failed
        have rest : cap ≤ N-j := by omega
        have shifted := freshRounds_continue_output DB Q render fallback π tape fresh j (N-j) cap start rest
        dsimp only at shifted
        rw [Nat.sub_add_cancel (show j ≤ N by omega)] at shifted
        change get (A.compile.continueFrom π h fresh (cap*(Q+1))) = chain (π.withPrefix h) cap (get h) fresh at shifted
        rw [current] at shifted
        exact shifted.symm.trans failed.2
      · exact compactFresh_window_bound_by_cover ref scale threshold target amount cap targets nonnegative render fallback
          (π.withPrefix h) p ready fuel.symm positive plan badMeas badSize cover
    · have nothing : Prod.mk h ⁻¹' E = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro fresh failed
        exact active failed.1
      rw [nothing, measure_empty]
      exact zero_le
  have run := bound (fun t _ => after t)
  simp only [Set.mem_empty_iff_false, Set.setOf_false, measure_empty, zero_add] at run
  have braid : {tape | (A.compile.state π tape time, suffixTape time tape) ∈ E} =
      {tape | compactFullEntry ref target cap (get (A.compile.state π tape time)) = true ∧
        get (A.compile.state π tape ((j+cap)*(Q+1))) = none} := by
    ext tape
    change (compactFullEntry ref target cap (get (A.compile.state π tape time)) = true ∧
      get (A.compile.continueFrom π (A.compile.state π tape time) (suffixTape time tape) (cap*(Q+1))) = none) ↔
      (compactFullEntry ref target cap (get (A.compile.state π tape time)) = true ∧
        get (A.compile.state π tape ((j+cap)*(Q+1))) = none)
    rw [Nat.add_mul]
    have joined : A.compile.state π tape (j*(Q+1)+cap*(Q+1)) =
        A.compile.continueFrom π (A.compile.state π tape time) (suffixTape time tape) (cap*(Q+1)) :=
      A.compile.state_add π tape time (cap*(Q+1))
    rw [joined]
  rwa [braid] at run

include targets nonnegative in
theorem compactFresh_adaptive_failure (N : ℕ) (positive : 0 < cap)
    (p : CompactProgress k) (full : p.2.2 = cap) (safe : CompactProgress k → Prop)
    (initial : CompactLiveInvariant v ref amount safe (some p))
    (invariant : ∀ p, CompactLiveInvariant v ref amount safe p → ∀ u,
      Checked v (CompactLiveInvariant v ref amount safe) Q (D (p,u)))
    {δ : ℝ≥0∞} (uniform : CompactUniformCover v ref scale threshold target amount δ safe)
    (π : ReplyPolicy v) : tapeLaw {tape | chain π N (some p) tape = none} ≤ (N : ℝ≥0∞) * δ^cap := by
  let A := M N (some p)
  let get (tape : RandomTape) (j : ℕ) := FreshRoundState.checkpoint D N (A.decode (A.compile.state π tape (j*(Q+1))))
  let attempt (j : ℕ) : Set RandomTape := if j+cap ≤ N then
    {tape | compactFullEntry ref target cap (get tape j) = true ∧ get tape (j+cap) = none} else ∅
  have ready : CompactCheckpoint.Ready v ref amount (some p) := fun a member => (initial a member).1
  refine (measure_mono (t := ⋃ j ∈ Finset.range N, attempt j) ?_).trans ?_
  · intro tape failed
    have initialTrace : get tape 0 = some p := by
      change FreshRoundState.checkpoint D N (A.decode (A.compile.state π tape (0*(Q+1)))) = _
      rw [Nat.zero_mul]
      change FreshRoundState.checkpoint D N A.initial = _
      rw [freshRounds_initial, FreshRoundState.checkpoint_enter]
    obtain ⟨j,progress,within,present,hasFuel,chosen,rejected⟩ := compactTrace_fullWindow ref target cap (get tape) N positive
      (fun l hl => compactTrace_step_run ref scale threshold target amount cap render fallback targets nonnegative π tape N l hl (some p) ready)
      initialTrace full failed
    apply Set.mem_iUnion.mpr
    refine ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    simp only [attempt, if_pos within, Set.mem_setOf_eq]
    exact ⟨compactFullEntry_iff.mpr ⟨progress,present,hasFuel,chosen⟩,rejected⟩
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range N, δ^cap := by
        apply Finset.sum_le_sum
        intro j _
        by_cases within : j+cap ≤ N
        · simp only [attempt,if_pos within]
          exact compactFresh_cap_failure_at ref scale threshold target amount cap render fallback targets nonnegative
            N j within positive (some p) safe initial invariant uniform π
        · simp [attempt,within]
      _ = _ := by simp [nsmul_eq_mul]

end
end Cake.Cubic
