import Cake.Cubic.CompactFreshProposal
import Cake.Cubic.CompactTrialTaggedBinData
import Cake.Cubic.FreshDialogueRounds
import Cake.Cubic.DrainCompleteMachine

/-! Actual staged compact equalization. Draw all bin labels before the
load check, and reveal each proposed endpoint's seed only after the prior
proposal has returned and the present chart has been chosen. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k]

abbrev CompactFreshOutput (k : ℕ) := Option (TaggedParentChart k × TaggedReferenceBins (Fin k) k)

def compactFreshTargets (width γ : ℝ) (_ : Fin k) : ℝ := (1-γ) / (k : ℝ) * width

def compactFreshInitial (out : CompactCouponBatch k) (ref : Fin k) (γ : ℝ) (cap : ℕ)
    (seed : Fin out.parentFragments.length → UnitPoint) : CompactCheckpoint k :=
  let bins := out.taggedSeedBins k seed
  let width := total ref out.residue
  if 0 < width ∧ 0 ≤ γ ∧ γ < 1 / (8 * (k : ℝ)) ∧ compactTaggedLoadPass ref width bins then
    some ((if γ * width = 0 then some [] else none, bins),(k-1,cap))
  else none

set_option maxHeartbeats 1500000 in
theorem measurable_compactFreshInitial (out : CompactCouponBatch k) (ref : Fin k) (γ : ℝ) (cap : ℕ) :
    Measurable (compactFreshInitial out ref γ cap) := by
  let Seed := Fin out.parentFragments.length → UnitPoint
  have bins : Measurable (fun seed : Seed => out.taggedSeedBins k seed) := by
    apply measurable_pi_lambda
    intro bin
    have each (j : Fin out.parentFragments.length) : Measurable (fun seed : Seed =>
        if uniformTag k (seed j) = bin then (out.parentFragments.get j).tagged else []) :=
      measurable_const.ite (((uniformTag_measurable k).comp (measurable_pi_apply j)) (measurableSet_singleton bin))
        measurable_const
    exact measurable_list_flatten.comp ((measurable_list_ofFn out.parentFragments.length).comp (measurable_pi_lambda _ each))
  have load : MeasurableSet {seed : Seed | compactTaggedLoadPass ref (total ref out.residue) (out.taggedSeedBins k seed)} :=
    (measurableSet_compactTaggedLoadPass ref).preimage ((measurable_const (a := total ref out.residue)).prodMk bins)
  let guard : Seed → Prop := fun seed => 0 < total ref out.residue ∧ 0 ≤ γ ∧ γ < 1 / (8 * (k : ℝ)) ∧
    compactTaggedLoadPass ref (total ref out.residue) (out.taggedSeedBins k seed)
  have check : MeasurableSet {seed : Seed | guard seed} :=
    (MeasurableSet.const (0 < total ref out.residue)).inter ((MeasurableSet.const (0 ≤ γ)).inter
      ((MeasurableSet.const (γ < 1 / (8 * (k : ℝ)))).inter load))
  let buffer : Option (TaggedParentChart k) := if γ * total ref out.residue = 0 then some [] else none
  have yes : Measurable (fun seed : Seed => (some ((buffer,out.taggedSeedBins k seed),(k-1,cap)) : CompactCheckpoint k)) :=
    measurable_option_some.comp (((measurable_const (a := buffer)).prodMk bins).prodMk (measurable_const (a := (k-1,cap))))
  exact @Measurable.ite _ _ _ _ _ _ guard (fun _ => inferInstance) check yes
    (measurable_const (a := (none : CompactCheckpoint k)))

def compactFreshResult (ref : Fin k) (target : Fin k → ℝ) (p : CompactCheckpoint k) : CompactFreshOutput k :=
  p.bind fun progress =>
    if (chooseCompactRound ref target progress).isNone then
      progress.1.1.map (fun buffer => (buffer,progress.1.2))
    else none

theorem measurable_compactFreshResult (ref : Fin k) (target : Fin k → ℝ) :
    Measurable (compactFreshResult ref target) := by
  let P := CompactProgress k
  have finish : MeasurableSet {p : P | (chooseCompactRound ref target p).isNone = true} :=
    (measurable_option_isNone.comp (measurable_chooseCompactRound ref target)) (measurableSet_singleton true)
  have result : Measurable (fun p : P => p.1.1.map (fun buffer => (buffer,p.1.2))) :=
    (measurable_option_map_with (measurable_snd.prodMk measurable_fst :
      Measurable (fun x : TaggedReferenceBins (Fin k) k × TaggedParentChart k => (x.2,x.1)))).comp
      (measurable_fst.snd.prodMk measurable_fst.fst)
  have core : Measurable (fun x : P =>
      if (chooseCompactRound ref target x).isNone then x.1.1.map (fun buffer => (buffer,x.1.2)) else none) :=
    result.ite finish measurable_const
  have h := (measurable_option_elim_with (core.comp measurable_snd) (measurable_const (a := (none : CompactFreshOutput k)))).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  convert h using 1
  funext p
  cases p <;> rfl

abbrev CompactFreshPhase (k cap : ℕ) := FreshRoundState (CompactCheckpoint k) (k*cap)
abbrev CompactFreshState (k cap : ℕ) := SeedMachine.Register ⊕ CompactFreshPhase k cap

def compactFreshPhaseMachine (ref : Fin k) (scale threshold : Fin k → ℝ) (width γ : ℝ) (cap : ℕ)
    (initial : CompactCheckpoint k) (render : CompactFreshOutput k → Allocation (Fin k))
    (fallback : Allocation (Fin k)) : TranscriptMachine (Fin k) (CompactFreshPhase k cap) :=
  freshRounds (borel_compactFreshRound ref scale threshold (compactFreshTargets width γ) (γ*width) cap)
    (2*(k+1)) (render ∘ compactFreshResult ref (compactFreshTargets width γ)) fallback (k*cap) initial

def compactFreshHandoff (out : CompactCouponBatch k) (ref : Fin k) (γ : ℝ) (cap : ℕ)
    (reg : SeedMachine.Register) : CompactFreshPhase k cap :=
  FreshRoundState.enter (k*cap) (compactFreshInitial out ref γ cap
    (SeedMachine.tapePrefix out.parentFragments.length reg.2))

theorem measurable_compactFreshHandoff (out : CompactCouponBatch k) (ref : Fin k) (γ : ℝ) (cap : ℕ) :
    Measurable (compactFreshHandoff out ref γ cap) :=
  (FreshRoundState.measurable_enter (k*cap)).comp ((measurable_compactFreshInitial out ref γ cap).comp
    ((SeedMachine.measurable_tapePrefix out.parentFragments.length).comp measurable_snd))

def compactFreshEqualizationMachine (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ)
    (γ : ℝ) (cap : ℕ) (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    TranscriptMachine (Fin k) (CompactFreshState k cap) :=
  (SeedMachine.machine out.parentFragments.length fallback).thenMachine
    (compactFreshPhaseMachine ref scale threshold (total ref out.residue) γ cap none render fallback)
    (compactFreshHandoff out ref γ cap) (measurable_compactFreshHandoff out ref γ cap)

def compactFreshReadout (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ)
    (γ : ℝ) (cap : ℕ) (state : CompactFreshState k cap) : CompactFreshOutput k :=
  let width := total ref out.residue
  let target : Fin k → ℝ := compactFreshTargets width γ
  compactFreshResult ref target (FreshRoundState.checkpoint (compactFreshRound ref scale threshold target (γ*width) cap)
    (k*cap) (state.elim (compactFreshHandoff out ref γ cap) id))

theorem measurable_compactFreshReadout (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ)
    (γ : ℝ) (cap : ℕ) : Measurable (compactFreshReadout out ref scale threshold γ cap) :=
  (measurable_compactFreshResult ref (compactFreshTargets (total ref out.residue) γ)).comp
    ((FreshRoundState.measurable_checkpoint
      (borel_compactFreshRound ref scale threshold _ _ cap) (k*cap)).comp
        ((measurable_compactFreshHandoff out ref γ cap).sumElim measurable_id))

end
end Cake.Cubic
