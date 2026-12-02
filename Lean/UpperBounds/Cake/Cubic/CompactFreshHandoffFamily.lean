import Cake.Cubic.CompactFreshFamily
import Cake.Cubic.CompactFreshAcceptance

/-! A single measured input type for compact equalization after variable
coupon outputs. The number of revealed bin labels is the observed count
of surviving original-parent fragments. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set TranscriptMachine
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k]

abbrev CompactFreshInput (k : ℕ) := (List (CompactParentFragment k) × List (Cell k)) ×
  (Fin k × (ℝ × ((Fin k → ℝ) × (Fin k → ℝ))))

namespace CompactFreshInput

def ofBatch (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ) : CompactFreshInput k :=
  ((out.parentFragments,out.residue),(ref,γ,(scale,threshold)))

def width (p : CompactFreshInput k) : ℝ := total p.2.1 p.1.2

omit [NeZero k] in
theorem measurable_width : Measurable (width (k := k)) := by
  have both : Measurable (fun x : Fin k × List (Cell k) => total x.1 x.2) :=
    measurable_from_prod_countable_right measurable_chart_total
  exact both.comp (measurable_snd.fst.prodMk measurable_fst.snd)

def proposalParams (p : CompactFreshInput k) : CompactProposalParams k :=
  (p.2.1,(p.2.2.2,(compactFreshTargets p.width p.2.2.1,p.2.2.1*p.width)))

omit [NeZero k] in
theorem measurable_proposalParams : Measurable (proposalParams (k := k)) := by
  have target : Measurable (fun p : CompactFreshInput k => compactFreshTargets (k := k) p.width p.2.2.1) :=
    measurable_pi_lambda _ (fun _ => ((measurable_const.sub measurable_snd.snd.fst).div_const _).mul measurable_width)
  exact measurable_snd.fst.prodMk (measurable_snd.snd.snd.prodMk
    (target.prodMk (measurable_snd.snd.fst.mul measurable_width)))

def recordedSeeds (p : ℕ × RandomTape) : List UnitPoint := List.ofFn (SeedMachine.tapePrefix p.1 p.2)

theorem measurable_recordedSeeds : Measurable recordedSeeds :=
  measurable_from_prod_countable_right (fun n => (measurable_list_ofFn n).comp (SeedMachine.measurable_tapePrefix n))

def stockBins (p : CompactFreshInput k × SeedMachine.Register) : TaggedReferenceBins (Fin k) k :=
  taggedSeedBinsFromList p.1.1.1 (recordedSeeds (p.1.1.1.length,p.2.2))

set_option maxHeartbeats 1800000 in
theorem measurable_stockBins : Measurable (stockBins (k := k)) := by
  let I := CompactFreshInput k × SeedMachine.Register
  have fragments : Measurable (fun p : I => p.1.1.1) := measurable_fst.fst.fst
  have raw : Measurable (fun p : I => p.2.2) := measurable_snd.snd
  have stored : Measurable (fun p : I => recordedSeeds (p.1.1.1.length,p.2.2)) :=
    measurable_recordedSeeds.comp ((measurable_list_length.comp fragments).prodMk raw)
  let data (p : I) := (p.1.1.1,recordedSeeds (p.1.1.1.length,p.2.2))
  have measured : Measurable data := fragments.prodMk stored
  change Measurable ((fun z : List (CompactParentFragment k) × List UnitPoint => taggedSeedBinsFromList z.1 z.2) ∘ data)
  exact measurable_taggedSeedBinsFromList.comp measured

def initial (cap : ℕ) (p : CompactFreshInput k × SeedMachine.Register) : CompactCheckpoint k :=
  let bins := stockBins p
  let width := p.1.width
  let ref := p.1.2.1
  let γ := p.1.2.2.1
  if 0 < width ∧ 0 ≤ γ ∧ γ < 1/(8*(k : ℝ)) ∧ compactTaggedLoadPass ref width bins then
    some ((if γ*width = 0 then some [] else none,bins),(k-1,cap)) else none

set_option maxHeartbeats 1200000 in
theorem measurable_initial (cap : ℕ) : Measurable (initial (k := k) cap) := by
  let Input := CompactFreshInput k × SeedMachine.Register
  let width (p : Input) := p.1.width
  let γ (p : Input) := p.1.2.2.1
  have w : Measurable width := measurable_width.comp measurable_fst
  have g : Measurable γ := measurable_fst.snd.snd.fst
  have load : Measurable (fun p : Fin k × (ℝ × TaggedReferenceBins (Fin k) k) =>
      decide (compactTaggedLoadPass p.1 p.2.1 p.2.2)) := by
    apply measurable_from_prod_countable_right
    intro ref
    exact Measurable.ite (measurableSet_compactTaggedLoadPass ref) measurable_const measurable_const
  have loaded : MeasurableSet {p : Input | compactTaggedLoadPass p.1.2.1 (width p) (stockBins p)} := by
    have judge := load.comp (measurable_fst.snd.fst.prodMk (w.prodMk measurable_stockBins))
    simpa only [Function.comp_apply,decide_eq_true_eq] using measurableSet_eq_fun judge (measurable_const (a := true))
  let guard (p : Input) : Prop := 0 < width p ∧ 0 ≤ γ p ∧ γ p < 1/(8*(k : ℝ)) ∧
    compactTaggedLoadPass p.1.2.1 (width p) (stockBins p)
  have gate : MeasurableSet {p | guard p} := (measurableSet_lt measurable_const w).inter
    ((measurableSet_le measurable_const g).inter ((measurableSet_lt g measurable_const).inter loaded))
  have buffer : Measurable (fun p : Input => (if γ p * width p = 0 then some [] else none : Option (TaggedParentChart k))) :=
    measurable_const.ite (measurableSet_eq_fun (g.mul w) measurable_const) measurable_const
  have present : Measurable (fun p : Input => (some ((if γ p * width p = 0 then some [] else none,stockBins p),(k-1,cap)) :
      CompactCheckpoint k)) := measurable_option_some.comp ((buffer.prodMk measurable_stockBins).prodMk measurable_const)
  exact @Measurable.ite _ _ _ _ _ _ guard (fun _ => inferInstance) gate present
    (measurable_const (a := (none : CompactCheckpoint k)))

theorem initial_exact (cap : ℕ) (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ)
    (reg : SeedMachine.Register) : initial cap (ofBatch out ref scale threshold γ,reg) =
      compactFreshInitial out ref γ cap (SeedMachine.tapePrefix out.parentFragments.length reg.2) := by
  unfold initial compactFreshInitial stockBins ofBatch width recordedSeeds
  dsimp only
  rw [taggedSeedBinsFromList_exact]

end CompactFreshInput

namespace TranscriptMachine.Family

variable {ι X Y S : Type*} [MeasurableSpace ι] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]

def precomposeParams (F : Family ι Y S) (get : X → Y) (measured : Measurable get) : Family ι X S where
  start := F.start ∘ get
  startMeasurable := F.startMeasurable.comp measured
  action p := F.action (get p.1,p.2)
  actionMeasurable := F.actionMeasurable.comp ((measured.comp measurable_fst).prodMk measurable_snd)
  update p := F.update ((get p.1.1,p.1.2),p.2)
  updateMeasurable := F.updateMeasurable.comp (((measured.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  output p := F.output (get p.1,p.2)

@[simp] theorem specialize_precomposeParams (F : Family ι Y S) (get : X → Y) (measured : Measurable get) (x : X) :
    (F.precomposeParams get measured).specialize x = F.specialize (get x) := rfl

end TranscriptMachine.Family

def compactSeedLabelsFamily (fallback : Allocation (Fin k)) : Family (Fin k) (CompactFreshInput k) SeedMachine.Register where
  start := fun _ => SeedMachine.start
  startMeasurable := measurable_const
  action p := if p.2.1 < p.1.1.1.length then Instruction.draw else Instruction.finish
  actionMeasurable := measurable_const.ite ((measurable_snd.fst.prodMk
    (measurable_list_length.comp measurable_fst.fst.fst)) (MeasurableSet.of_discrete (s := {z : ℕ × ℕ | z.1 < z.2}))) measurable_const
  update p := (SeedMachine.machine 0 fallback).receive (p.1.2,p.2)
  updateMeasurable := (SeedMachine.machine 0 fallback).receiveMeasurable.comp (measurable_fst.snd.prodMk measurable_snd)
  output := fun _ => fallback

omit [NeZero k] in
@[simp] theorem specialize_compactSeedLabelsFamily (fallback : Allocation (Fin k)) (p : CompactFreshInput k) :
    (compactSeedLabelsFamily fallback).specialize p = SeedMachine.machine p.1.1.length fallback := rfl

def compactPhaseFamily (cap : ℕ) (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    Family (Fin k) (CompactFreshInput k) (CompactFreshPhase k cap) :=
  (compactRoundsFamily cap (fun p => render (compactFreshResult p.1.1 p.1.2.2.1 p.2)) fallback (k*cap)).precomposeParams
    CompactFreshInput.proposalParams CompactFreshInput.measurable_proposalParams

def compactEqualizationFamily (cap : ℕ) (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k)) :
    Family (Fin k) (CompactFreshInput k) (CompactFreshState k cap) :=
  (compactSeedLabelsFamily fallback).thenFamily (compactPhaseFamily cap render fallback)
    (fun p => FreshRoundState.enter (k*cap) (CompactFreshInput.initial cap p))
    ((FreshRoundState.measurable_enter (k*cap)).comp (CompactFreshInput.measurable_initial cap))

theorem specialize_compactEqualizationFamily (cap : ℕ) (render : CompactFreshOutput k → Allocation (Fin k))
    (fallback : Allocation (Fin k)) (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ) :
    (compactEqualizationFamily cap render fallback).specialize (CompactFreshInput.ofBatch out ref scale threshold γ) =
      compactFreshEqualizationMachine out ref scale threshold γ cap render fallback := by
  unfold compactEqualizationFamily compactFreshEqualizationMachine compactPhaseFamily compactFreshPhaseMachine
  rw [Family.specialize_thenFamily, specialize_compactSeedLabelsFamily, Family.specialize_precomposeParams,
    specialize_compactRoundsFamily]
  have exactStart : (fun reg => FreshRoundState.enter (k*cap)
      (CompactFreshInput.initial cap (CompactFreshInput.ofBatch out ref scale threshold γ,reg))) =
      compactFreshHandoff out ref γ cap := by
    funext reg
    rw [CompactFreshInput.initial_exact]
    rfl
  congr 1

omit [NeZero k] in
theorem measurable_compactFreshResult_joint (ref : Fin k) :
    Measurable (fun p : (Fin k → ℝ) × CompactCheckpoint k => compactFreshResult ref p.1 p.2) := by
  let P := (Fin k → ℝ) × CompactProgress k
  have finish : MeasurableSet {p : P | (chooseCompactRound ref p.1 p.2).isNone = true} :=
    (measurable_option_isNone.comp ((measurable_chooseCompactRound_joint ref).comp
      (measurable_snd.prodMk measurable_fst))) (measurableSet_singleton true)
  have result : Measurable (fun p : P => p.2.1.1.map (fun buffer => (buffer,p.2.1.2))) :=
    (measurable_option_map_with (measurable_snd.prodMk measurable_fst :
      Measurable (fun x : TaggedReferenceBins (Fin k) k × TaggedParentChart k => (x.2,x.1)))).comp
      (measurable_snd.fst.snd.prodMk measurable_snd.fst.fst)
  have accepted : Measurable (fun p : P => if (chooseCompactRound ref p.1 p.2).isNone then
      p.2.1.1.map (fun buffer => (buffer,p.2.1.2)) else (none : CompactFreshOutput k)) :=
    result.ite finish measurable_const
  have both := measurable_option_elim_with accepted
    (measurable_const (a := (none : CompactFreshOutput k)))
  convert both using 1
  funext p
  rcases p with ⟨_,_|_⟩ <;> rfl

def compactEqualizationCheckpoint (cap : ℕ) (p : CompactFreshInput k × CompactFreshState k cap) :
    CompactCheckpoint k :=
  let q := p.2.elim (fun reg => FreshRoundState.enter (k*cap) (CompactFreshInput.initial cap (p.1,reg))) id
  compactRoundsReadout cap (k*cap) (p.1.proposalParams,q)

theorem measurable_compactEqualizationCheckpoint (cap : ℕ) : Measurable (compactEqualizationCheckpoint (k := k) cap) := by
  let e := MeasurableEquiv.prodSumDistrib (CompactFreshInput k) SeedMachine.Register (CompactFreshPhase k cap)
  have run := (((FreshRoundState.measurable_enter (k*cap)).comp (CompactFreshInput.measurable_initial cap)).sumElim
    (measurable_snd : Measurable (Prod.snd : CompactFreshInput k × CompactFreshPhase k cap → _))).comp e.measurable
  have unfoldState : Measurable (fun p : CompactFreshInput k × CompactFreshState k cap =>
      p.2.elim (fun reg => FreshRoundState.enter (k*cap) (CompactFreshInput.initial cap (p.1,reg))) id) := by
    convert run using 1
    funext p
    rcases p with ⟨_,_|_⟩ <;> rfl
  exact (measurable_compactRoundsReadout cap (k*cap)).comp
    ((CompactFreshInput.measurable_proposalParams.comp measurable_fst).prodMk unfoldState)

def compactEqualizationResult (cap : ℕ) (p : CompactFreshInput k × CompactFreshState k cap) : CompactFreshOutput k :=
  compactFreshResult p.1.2.1 (compactFreshTargets p.1.width p.1.2.2.1) (compactEqualizationCheckpoint cap p)

theorem measurable_compactEqualizationResult (cap : ℕ) : Measurable (compactEqualizationResult (k := k) cap) := by
  have result : Measurable (fun x : Fin k × ((Fin k → ℝ) × CompactCheckpoint k) => compactFreshResult x.1 x.2.1 x.2.2) :=
    measurable_from_prod_countable_right measurable_compactFreshResult_joint
  exact result.comp (measurable_fst.snd.fst.prodMk (((CompactFreshInput.measurable_proposalParams.comp
    measurable_fst).snd.snd.fst).prodMk (measurable_compactEqualizationCheckpoint cap)))

theorem compactEqualizationResult_exact (cap : ℕ) (out : CompactCouponBatch k) (ref : Fin k)
    (scale threshold : Fin k → ℝ) (γ : ℝ) (state : CompactFreshState k cap) :
    compactEqualizationResult cap (CompactFreshInput.ofBatch out ref scale threshold γ,state) =
      compactFreshReadout out ref scale threshold γ cap state := by
  unfold compactEqualizationResult compactEqualizationCheckpoint compactFreshReadout
  dsimp only
  rw [compactRoundsReadout_exact]
  cases state with
  | inl reg =>
    simp only [Sum.elim_inl]
    rw [CompactFreshInput.initial_exact]
    rfl
  | inr _ => rfl

end
end Cake.Cubic
