import Cake.Cubic.CompactTrialTaggedEqualizerMeasurable
import Cake.Cubic.CompactTrialTaggedFeasible

/-! One actual proposal of compact equalization. Its donor, requested
length, and starting chart are functions of the previous public history.
A reply to this proposal sees only its own fresh seed. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k]

abbrev CompactArcPair (k : ℕ) := Fin k × Fin k
abbrev CompactArcPlan (k : ℕ) := Option (CompactArcPair k)
abbrev CompactProgress (k : ℕ) := (Option (TaggedParentChart k) × TaggedReferenceBins (Fin k) k) × (ℕ × ℕ)
abbrev CompactCheckpoint (k : ℕ) := Option (CompactProgress k)

def compactReferenceTotals (ref : Fin k) (bins : TaggedReferenceBins (Fin k) k) : Fin k → ℝ :=
  fun j => total ref (taggedCells (bins j))

omit [NeZero k] in
theorem measurable_compactReferenceTotals (ref : Fin k) :
    Measurable (compactReferenceTotals ref) :=
  measurable_pi_lambda _ fun j => (measurable_chart_total ref).comp
    (measurable_taggedCells.comp (measurable_pi_apply j))

theorem measurable_option_isNone {X : Type*} [MeasurableSpace X] : Measurable (Option.isNone : Option X → Bool) := by
  have h := (measurable_option_elim_with (measurable_const (a := false) : Measurable (fun _ : Unit × X => false))
    (measurable_const (a := true))).comp ((measurable_const (a := ())).prodMk measurable_id)
  convert h using 1
  funext x
  cases x <;> rfl

def chooseCompactRound (ref : Fin k) (target : Fin k → ℝ) (p : CompactProgress k) :
    Option (CompactArcPlan k) :=
  if p.1.1.isNone then some none else if p.2.1 = 0 then none
  else (referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) target).map some

omit [NeZero k] in
theorem measurable_chooseCompactRound (ref : Fin k) (target : Fin k → ℝ) :
    Measurable (chooseCompactRound ref target) := by
  let P := CompactProgress k
  have missing : MeasurableSet {p : P | p.1.1.isNone = true} :=
    (measurable_option_isNone.comp measurable_fst.fst) (measurableSet_singleton true)
  have exhausted : MeasurableSet {p : P | p.2.1 = 0} :=
    measurable_snd.fst (measurableSet_singleton 0)
  have pair : Measurable (fun p : P => referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) target) :=
    (measurable_referencePair (List.finRange k)).comp
    (((measurable_compactReferenceTotals ref).comp measurable_fst.snd).prodMk (measurable_const (a := target)))
  have computed := (measurable_option_map_with (measurable_option_some.comp measurable_snd :
    Measurable (fun p : Unit × CompactArcPair k => some p.2))).comp ((measurable_const (a := ())).prodMk pair)
  exact measurable_const.ite missing (measurable_const.ite exhausted computed)

def compactRoundChart (ref : Fin k) (target : Fin k → ℝ) (bufferAmount : ℝ)
    (p : CompactProgress k) : CompactArcPlan k → TaggedParentChart k × ℝ
  | none => (p.1.2 0,bufferAmount)
  | some (d,r) => (p.1.2 d,referenceAmount ref target (taggedBinsPhysical p.1.2) d r)

theorem measurable_compactRoundChart (ref : Fin k) (target : Fin k → ℝ) (bufferAmount : ℝ) :
    Measurable (fun x : CompactProgress k × CompactArcPlan k => compactRoundChart ref target bufferAmount x.1 x.2) := by
  let P := CompactProgress k
  let B := P × CompactArcPair k
  have zeroChart : Measurable (fun p : P => (p.1.2 0,bufferAmount)) :=
    ((measurable_pi_apply (0 : Fin k)).comp measurable_fst.snd).prodMk measurable_const
  have bins : Measurable (fun p : B => p.1.1.2) := measurable_fst.fst.snd
  have totals := (measurable_compactReferenceTotals ref).comp bins
  have source : Measurable (fun p : B => p.1.1.2 p.2.1) :=
    measurable_indexed_lookup.comp (measurable_snd.fst.prodMk bins)
  have donorMass := measurable_indexed_lookup.comp (measurable_snd.fst.prodMk totals)
  have recipientMass := measurable_indexed_lookup.comp (measurable_snd.snd.prodMk totals)
  have donorGoal : Measurable (fun p : B => target p.2.1) :=
    (measurable_of_countable target).comp measurable_snd.fst
  have recipientGoal : Measurable (fun p : B => target p.2.2) :=
    (measurable_of_countable target).comp measurable_snd.snd
  have h := measurable_option_elim_with (source.prodMk ((donorMass.sub donorGoal).min
    (recipientGoal.sub recipientMass))) zeroChart
  convert h using 1
  funext x
  rcases x with ⟨p, _ | ⟨d,r⟩⟩ <;> rfl

def commitCompactRound (cap : ℕ) (p : CompactProgress k) (result : TaggedArcResult k) :
    CompactArcPlan k → CompactProgress k
  | none => ((some result.second.left, Function.update p.1.2 0 result.second.right),(p.2.1,cap))
  | some (d,r) => ((p.1.1,commitTaggedArc p.1.2 d r result),(p.2.1-1,cap))

theorem measurable_commitCompactRound (cap : ℕ) :
    Measurable (fun x : (CompactProgress k × TaggedArcResult k) × CompactArcPlan k =>
      commitCompactRound cap x.1.1 x.1.2 x.2) := by
  let P := CompactProgress k × TaggedArcResult k
  have buffer : Measurable (fun p : P => p.2.second.left) :=
    measurable_taggedSplit_left.comp (measurable_taggedArc_second.comp measurable_snd)
  have bufferBins : Measurable (fun p : P => Function.update p.1.1.2 (0 : Fin k) p.2.second.right) := by
    apply measurable_pi_lambda
    intro i
    by_cases eq : i = 0
    · subst i
      simpa only [Function.update_self, Function.comp_def] using
        measurable_taggedSplit_right.comp (measurable_taggedArc_second.comp (measurable_snd : Measurable (Prod.snd : P → _)))
    · simpa only [Function.update_of_ne eq, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_fst.fst.snd : Measurable (fun p : P => p.1.1.2))
  have first : Measurable (fun p : P => commitCompactRound cap p.1 p.2 none) :=
    ((measurable_option_some.comp buffer).prodMk bufferBins).prodMk (measurable_fst.snd.fst.prodMk measurable_const)
  have later : Measurable (fun p : P × CompactArcPair k => commitCompactRound cap p.1.1 p.1.2 (some p.2)) :=
    (measurable_fst.fst.fst.fst.prodMk (measurable_commitTaggedArc.comp
      (measurable_snd.prodMk (measurable_fst.fst.fst.snd.prodMk measurable_fst.snd)))).prodMk
      (((measurable_of_countable (fun n : ℕ => n-1)).comp measurable_fst.fst.snd.fst).prodMk measurable_const)
  convert measurable_option_elim_with later first using 1
  funext x
  rcases x with ⟨⟨p,result⟩, _ | ⟨d,r⟩⟩ <;> rfl

def missCompactRound (p : CompactProgress k) : CompactCheckpoint k :=
  if p.2.2 ≤ 1 then none else some (p.1,(p.2.1,p.2.2-1))

omit [NeZero k] in
theorem measurable_missCompactRound : Measurable (missCompactRound (k := k)) :=
  measurable_const.ite (measurable_snd.snd (t := {n : ℕ | n ≤ 1}) MeasurableSet.of_discrete)
    (measurable_option_some.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_of_countable (fun n : ℕ => n-1)).comp measurable_snd.snd))))

def compactProposal (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ)
    (cap : ℕ) (p : CompactProgress k) (plan : CompactArcPlan k) (seed : UnitPoint) :
    Dialogue (Fin k) (CompactCheckpoint k) :=
  let (C,amount) := compactRoundChart ref target bufferAmount p plan
  (taggedCircularChartCut ref (seed.val * total ref (taggedCells C)) amount C).bind fun result =>
    .ret (if result.passes scale ref threshold then some (commitCompactRound cap p result plan)
      else missCompactRound p)

theorem borel_compactProposal (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ)
    (cap : ℕ) : BorelFamily (fun x : (CompactProgress k × UnitPoint) × CompactArcPlan k =>
      compactProposal ref scale threshold target bufferAmount cap x.1.1 x.2 x.1.2) := by
  let P := (CompactProgress k × UnitPoint) × CompactArcPlan k
  have chart := (measurable_compactRoundChart ref target bufferAmount).comp
    (measurable_fst.fst.prodMk (measurable_snd : Measurable (Prod.snd : P → _)))
  have start : Measurable (fun x : P => x.1.2.val * total ref (taggedCells
      (compactRoundChart ref target bufferAmount x.1.1 x.2).1)) :=
    (measurable_subtype_coe.comp measurable_fst.snd).mul
      ((measurable_chart_total ref).comp (measurable_taggedCells.comp chart.fst))
  have cut := (borel_taggedCircularChartCut ref).comp (chart.fst.prodMk (start.prodMk chart.snd))
  have pass : Measurable (fun x : P × TaggedArcResult k => x.2.passes scale ref threshold) :=
    (measurable_taggedArc_passes ref).comp
      (measurable_snd.prodMk (measurable_const (a := (scale,threshold))))
  have commit := (measurable_commitCompactRound (k := k) cap).comp
    ((measurable_fst.fst.fst.prodMk (measurable_snd : Measurable (Prod.snd : P × TaggedArcResult k → _))).prodMk
      measurable_fst.snd)
  have done : Measurable (fun x : P × TaggedArcResult k =>
      if x.2.passes scale ref threshold then some (commitCompactRound cap x.1.1.1 x.2 x.1.2)
      else missCompactRound x.1.1.1) :=
    (measurable_option_some.comp commit).ite (pass (measurableSet_singleton true))
      (measurable_missCompactRound.comp measurable_fst.fst.fst)
  exact cut.bind (f := fun x result => .ret (if result.passes scale ref threshold then
    some (commitCompactRound cap x.1.1 result x.2) else missCompactRound x.1.1)) (BorelFamily.ret done)

def compactFreshRound (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ) (cap : ℕ)
    (x : CompactCheckpoint k × UnitPoint) : Dialogue (Fin k) (CompactCheckpoint k) :=
  x.1.elim (.ret none) fun p => (chooseCompactRound ref target p).elim (.ret (some p)) fun plan =>
    compactProposal ref scale threshold target bufferAmount cap p plan x.2

theorem borel_compactFreshRound (ref : Fin k) (scale threshold target : Fin k → ℝ) (bufferAmount : ℝ) (cap : ℕ) :
    BorelFamily (compactFreshRound ref scale threshold target bufferAmount cap) := by
  let Core := CompactProgress k × UnitPoint
  have absent : BorelFamily (fun p : Core => Dialogue.ret (ι := Fin k) (some p.1)) :=
    BorelFamily.ret (measurable_option_some.comp measurable_fst)
  have planned := (borel_option_cases (borel_compactProposal ref scale threshold target bufferAmount cap) absent).comp
    (measurable_id.prodMk ((measurable_chooseCompactRound ref target).comp measurable_fst))
  have on := planned.comp (measurable_snd.prodMk (measurable_fst : Measurable (Prod.fst : UnitPoint × CompactProgress k → _)))
  have off : BorelFamily (fun _ : UnitPoint => Dialogue.ret (ι := Fin k) (none : CompactCheckpoint k)) :=
    BorelFamily.ret measurable_const
  exact (borel_option_cases on off).comp (measurable_snd.prodMk measurable_fst)

end
end Cake.Cubic
