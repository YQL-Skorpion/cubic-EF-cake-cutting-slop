import Cake.Cubic.CompactFreshAdaptive
import Cake.Cubic.CompactFreshBudget
import Cake.Cubic.CompactFreshSound
import Cake.Cubic.CompactParameters

/-! The actual compact equalizer accepts a loaded good binning with high
probability against every measurable legal reply policy. The bin draw
block remains independent of each later proposal. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

abbrev compactRejectionRate : ℝ≥0∞ := ENNReal.ofReal (1/20)

def compactBadInitialSeeds (v : Fin k → Valuation) (out : CompactCouponBatch k) (ref : Fin k)
    (scale threshold : Fin k → ℝ) : Set (Fin out.parentFragments.length → UnitPoint) :=
  {seeds | ¬ compactTaggedLoadPass ref (total ref out.residue) (out.taggedSeedBins k seeds) ∨
    ∃ j : Fin k, 1/(100*(k : ℝ)) <
      ((originalBadContent v scale threshold ref).total (out.taggedSeedBins k seeds j)).toReal / total ref out.residue}

theorem measurableSet_compactBadInitialSeeds (v : Fin k → Valuation) (out : CompactCouponBatch k)
    (ref : Fin k) (scale threshold : Fin k → ℝ) : MeasurableSet (compactBadInitialSeeds v out ref scale threshold) := by
  let labels (seeds : Fin out.parentFragments.length → UnitPoint) (j : Fin out.parentFragments.length) := uniformTag k (seeds j)
  have read : Measurable labels := measurable_pi_lambda _ (fun j => (uniformTag_measurable k).comp (measurable_pi_apply j))
  let bin (tags : Fin out.parentFragments.length → Fin k) :=
    taggedPhysicalBins (fun f => (out.parentFragments.get f).tagged) tags
  let deficient : Set (Fin out.parentFragments.length → Fin k) := {tags |
    ¬ compactTaggedLoadPass ref (total ref out.residue) (bin tags) ∨ ∃ j : Fin k, 1/(100*(k : ℝ)) <
      ((originalBadContent v scale threshold ref).total (bin tags j)).toReal / total ref out.residue}
  exact read (MeasurableSet.of_discrete (s := deficient))

variable (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ) (cap : ℕ)
variable (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))

local notation "width" => total ref out.residue
local notation "target" => compactFreshTargets width γ
local notation "D" => compactFreshRound ref scale threshold target (γ*width) cap
local notation "DB" => borel_compactFreshRound ref scale threshold target (γ*width) cap
local notation "Q" => (2*(k+1))
local notation "T" => (k*cap)
local notation "renderState" => (render ∘ compactFreshResult ref target)

theorem compactFreshPhase_failure {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {goal : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B goal recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (positiveWidth : 0 < width) (γLow : 0 ≤ γ) (γHigh : γ < 1/(8*(k : ℝ)))
    (positiveCap : 0 < cap) (seeds : Fin out.parentFragments.length → UnitPoint)
    (loaded : seeds ∉ compactBadInitialSeeds v out ref scale threshold) (π : ReplyPolicy v) :
    tapeLaw {tape | compactFreshResult ref target (freshRoundsOutput DB Q renderState fallback π T
      (compactFreshInitial out ref γ cap seeds) tape) = none} ≤ (T : ℕ) * compactRejectionRate^cap := by
  let start := compactFreshInitial out ref γ cap seeds
  let p : CompactProgress k := ((if γ*width = 0 then some [] else none,out.taggedSeedBins k seeds),(k-1,cap))
  have load : compactTaggedLoadPass ref width (out.taggedSeedBins k seeds) := by
    by_contra no
    exact loaded (Or.inl no)
  have clean (a : Fin k) : ((originalBadContent v scale threshold ref).total (out.taggedSeedBins k seeds a)).toReal /
      width ≤ 1/(100*(k : ℝ)) := le_of_not_gt (fun large => loaded (Or.inr ⟨a,large⟩))
  have defined : start = some p := if_pos ⟨positiveWidth,γLow,γHigh,load⟩
  let safe := fun a : CompactProgress k =>
    a.DonorBound ref target (originalBadContent v scale threshold ref) (fun _ => ENNReal.ofReal (width/(100*(k : ℝ)))) ∧
      a.BufferLoad width ref
  have good : CompactLiveInvariant v ref (γ*width) safe (some p) := by
    rw [← defined]
    intro a member
    exact ⟨compactFreshInitial_ready out ref γ cap cert ledger seeds a member,
      compactFresh_initial_probabilityInvariant ref scale threshold γ cap seeds clean a member⟩
  have kOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have γSmall : γ ≤ 1 := γHigh.le.trans ((div_le_one (by positivity)).mpr (by linarith only [kOne]))
  have targets : ∀ i : Fin k, 0 ≤ target i := fun _ =>
    mul_nonneg (div_nonneg (sub_nonneg.mpr γSmall) (by positivity)) positiveWidth.le
  have uniform : CompactUniformCover v ref scale threshold target (γ*width) compactRejectionRate safe := by
    intro a ready valid q planned
    exact compactFresh_round_uniform_rejection ref scale threshold width γ positiveWidth γLow γHigh ready valid.1 valid.2 planned
  have invariant : ∀ checkpoint, CompactLiveInvariant v ref (γ*width) safe checkpoint → ∀ u,
      Checked v (CompactLiveInvariant v ref (γ*width) safe) Q (D (checkpoint,u)) := by
    intro checkpoint h u
    exact compactFreshRound_probabilityInvariant ref scale threshold width γ positiveWidth γLow γSmall cap checkpoint h u
  have timeFits : compactAttemptsLeft cap p ≤ T := by
    have pending : compactOutstanding p ≤ k := by
      unfold compactOutstanding p
      dsimp only
      calc
        _ ≤ (k-1)+1 := Nat.add_le_add_left (by split <;> simp) _
        _ = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
    unfold compactAttemptsLeft
    split
    · exact Nat.zero_le _
    next nz =>
      change (compactOutstanding p-1)*cap + cap ≤ _
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)]
      exact Nat.mul_le_mul_right _ pending
  refine (measure_mono (t := {tape | freshRoundsOutput DB Q renderState fallback π T (some p) tape = none}) ?_).trans ?_
  · intro tape failed
    change compactFreshResult ref target (freshRoundsOutput DB Q renderState fallback π T start tape) = none at failed
    rw [defined] at failed
    rcases final : freshRoundsOutput DB Q renderState fallback π T (some p) tape with _ | result
    · exact final
    · have ready := (good p (Option.mem_def.mpr rfl)).1
      have complete := compactFresh_budget_settles ref scale threshold target (γ*width) cap targets (mul_nonneg γLow positiveWidth.le)
        renderState fallback positiveCap π tape T p ready ⟨positiveCap,le_rfl⟩ timeFits result final
      have buffer : result.1.1 ≠ none := by
        intro h
        simp [chooseCompactRound,h] at complete
      rw [final] at failed
      obtain ⟨b,mem⟩ := Option.ne_none_iff_exists'.mp buffer
      simp [compactFreshResult,complete,mem] at failed
  · exact compactFresh_adaptive_failure ref scale threshold target (γ*width) cap renderState fallback targets
      (mul_nonneg γLow positiveWidth.le) T positiveCap p rfl safe good invariant uniform π

local notation "m" => out.parentFragments.length
local notation "whole" => compactFreshEqualizationMachine out ref scale threshold γ cap render fallback
local notation "steps" => (T*(Q+1))

theorem compactFreshEqualization_failure_le {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {goal : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B goal recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (positiveWidth : 0 < width) (γLow : 0 ≤ γ) (γHigh : γ < 1/(8*(k : ℝ)))
    (positiveCap : 0 < cap) (π : ReplyPolicy v) :
    tapeLaw {tape | compactFreshReadout out ref scale threshold γ cap
      ((whole).decode ((whole).compile.state π tape (compactFreshHorizon m k cap))) = none} ≤
      (Measure.pi (fun _ : Fin m => uniformUnit)) (compactBadInitialSeeds v out ref scale threshold) +
        (T : ℕ) * compactRejectionRate^cap := by
  let A := (whole)
  let seed (state : CompactFreshState k cap) : Fin m → UnitPoint :=
    state.elim (fun r => SeedMachine.tapePrefix m r.2) (fun _ _ => ⟨0,by norm_num⟩)
  let bad : Set History := {h | seed (A.decode h) ∈ compactBadInitialSeeds v out ref scale threshold}
  let read := compactFreshReadout out ref scale threshold γ cap
  let reject : Set (History × RandomTape) := {x | read (A.decode (A.compile.continueFrom π x.1 x.2 steps)) = none}
  have measuredSeed : Measurable seed :=
    ((SeedMachine.measurable_tapePrefix m).comp measurable_snd).sumElim measurable_const
  have badMeasure : MeasurableSet bad := (measuredSeed.comp A.decode_measurable)
    (measurableSet_compactBadInitialSeeds v out ref scale threshold)
  have rejectMeasure : MeasurableSet reject := by
    have readMeas : Measurable (fun p : History × RandomTape => read (A.decode (A.compile.continueFrom π p.1 p.2 steps))) :=
      (measurable_compactFreshReadout out ref scale threshold γ cap).comp
        (A.decode_measurable.comp (A.compile.measurable_continueFrom π steps))
    have equiv : reject = (fun p : History × RandomTape =>
        (read (A.decode (A.compile.continueFrom π p.1 p.2 steps))).isNone) ⁻¹' {true} := by
      ext p
      simp [reject,Option.isNone_iff_eq_none]
    rw [equiv]
    exact (measurable_option_isNone.comp readMeas) (measurableSet_singleton true)
  have recorded (tape : RandomTape) : seed (A.decode (A.compile.state π tape m)) = SeedMachine.tapePrefix m tape := by
    obtain ⟨reg, decoded,_,found⟩ := SeedMachine.register_prefix m fallback
      (compactFreshPhaseMachine ref scale threshold width γ cap none render fallback)
      (compactFreshHandoff out ref γ cap) (measurable_compactFreshHandoff out ref γ cap) π tape (j := m) le_rfl
    change A.decode (A.compile.state π tape m) = .inl reg at decoded
    rw [decoded]
    funext j
    exact found j j.isLt
  have sectionBound (tape : RandomTape) (good : A.compile.state π tape m ∉ bad) :
      tapeLaw (Prod.mk (A.compile.state π tape m) ⁻¹' reject) ≤ (T : ℕ) * compactRejectionRate^cap := by
    let h := A.compile.state π tape m
    let earlier := (SeedMachine.machine m fallback).compile.state π tape m
    let start := compactFreshInitial out ref γ cap (SeedMachine.tapePrefix m tape)
    have measured : SeedMachine.tapePrefix m tape ∉ compactBadInitialSeeds v out ref scale threshold := by
      change seed (A.decode h) ∉ compactBadInitialSeeds v out ref scale threshold at good
      rwa [recorded] at good
    refine (measure_mono (t := {fresh | compactFreshResult ref target
        (freshRoundsOutput DB Q renderState fallback (π.withPrefix earlier) T start fresh) = none}) ?_).trans
      (compactFreshPhase_failure out ref scale threshold γ cap render fallback cert ledger positiveWidth γLow γHigh
        positiveCap (SeedMachine.tapePrefix m tape) measured (π.withPrefix earlier))
    intro fresh failed
    let hybrid : RandomTape := fun j => if j < m then tape j else fresh (j-m)
    have sameGlobal : A.compile.state π hybrid m = h := A.compile.state_congr π (fun j hj => if_pos hj)
    have sameLocal : (SeedMachine.machine m fallback).compile.state π hybrid m = earlier :=
      (SeedMachine.machine m fallback).compile.state_congr π (fun j hj => if_pos hj)
    have draws : SeedMachine.tapePrefix m hybrid = SeedMachine.tapePrefix m tape := by
      funext j
      exact if_pos j.isLt
    have suffix : suffixTape m hybrid = fresh := by
      funext j
      simp [suffixTape,hybrid,show ¬m+j < m by omega]
    have state : A.compile.state π hybrid (m+steps) = A.compile.continueFrom π h fresh steps := by
      rw [A.compile.state_add π hybrid m steps,sameGlobal]
      exact congrArg (fun t => A.compile.continueFrom π h t steps) suffix
    have handoff := (compactFreshAfterBins out ref scale threshold γ cap render fallback π hybrid steps).2.2
    change read (A.decode (A.compile.state π hybrid (m+steps))) = _ at handoff
    rw [state, sameLocal, draws, suffix] at handoff
    change read (A.decode (A.compile.continueFrom π h fresh steps)) = none at failed
    exact handoff.symm.trans failed
  have measure := A.compile.fixed_stage_failure_le π m rejectMeasure badMeasure sectionBound
  have events : {tape | (A.compile.state π tape m, suffixTape m tape) ∈ reject} =
      {tape | read (A.decode (A.compile.state π tape (compactFreshHorizon m k cap))) = none} := by
    ext tape
    change (read (A.decode (A.compile.continueFrom π (A.compile.state π tape m) (suffixTape m tape) steps)) = none) ↔
      read (A.decode (A.compile.state π tape (m+steps))) = none
    have grouped : A.compile.state π tape (m+steps) =
        A.compile.continueFrom π (A.compile.state π tape m) (suffixTape m tape) steps :=
      A.compile.state_add π tape m steps
    rw [grouped]
  have early : {tape | A.compile.state π tape m ∈ bad} = SeedMachine.tapePrefix m ⁻¹' compactBadInitialSeeds v out ref scale threshold := by
    ext tape
    change seed (A.decode (A.compile.state π tape m)) ∈ compactBadInitialSeeds v out ref scale threshold ↔
      SeedMachine.tapePrefix m tape ∈ compactBadInitialSeeds v out ref scale threshold
    rw [recorded]
  rw [events,early, ← Measure.map_apply (SeedMachine.measurable_tapePrefix m)
    (measurableSet_compactBadInitialSeeds v out ref scale threshold), SeedMachine.tapePrefix_law] at measure
  exact measure

theorem compactFreshEqualization_failure_le_two_percent {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {goal : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B goal recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (large : 2 ≤ k) (positiveWidth : 0 < width)
    (γLow : 0 ≤ γ) (γHigh : γ < 1/(8*(k : ℝ))) (π : ReplyPolicy v)
    (bins : (Measure.pi (fun _ : Fin m => uniformUnit)).real (compactBadInitialSeeds v out ref scale threshold) ≤ 1/100) :
    let cap := CompactParameters.proposalCount k
    let M := compactFreshEqualizationMachine out ref scale threshold γ cap render fallback
    tapeLaw {tape | compactFreshReadout out ref scale threshold γ cap
      (M.decode (M.compile.state π tape (compactFreshHorizon m k cap))) = none} ≤ ENNReal.ofReal (1/50) := by
  let cap := CompactParameters.proposalCount k
  have capPos : 0 < cap := by change 0 < 16*k; omega
  let μ := Measure.pi (fun _ : Fin m => uniformUnit)
  let bad := compactBadInitialSeeds v out ref scale threshold
  have fin : μ bad ≠ ∞ := ((measure_mono (subset_univ bad)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)).ne
  have error : μ bad ≤ ENNReal.ofReal (1/100) := by
    rw [← ENNReal.ofReal_toReal fin]
    exact ENNReal.ofReal_le_ofReal bins
  exact (compactFreshEqualization_failure_le out ref scale threshold γ cap render fallback cert ledger
    positiveWidth γLow γHigh capPos π).trans ((add_le_add error (CompactParameters.equalizer_retries_budget large)).trans_eq
      (by rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (0:ℝ) ≤ 1/100)]; norm_num))

end
end Cake.Cubic
