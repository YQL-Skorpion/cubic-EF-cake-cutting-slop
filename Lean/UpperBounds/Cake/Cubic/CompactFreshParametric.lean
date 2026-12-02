import Cake.Cubic.CompactFreshProposal
import Cake.Cubic.MeasuredMachineFamily

/-! Joint Borel replay of compact proposals when the reference, training
thresholds, and exact target amounts are computed from an earlier trace. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k]

abbrev CompactFixedParams (k : ℕ) := ((Fin k → ℝ) × (Fin k → ℝ)) × ((Fin k → ℝ) × ℝ)
abbrev CompactProposalParams (k : ℕ) := Fin k × CompactFixedParams k

omit [NeZero k] in
theorem measurable_chooseCompactRound_joint (ref : Fin k) :
    Measurable (fun p : CompactProgress k × (Fin k → ℝ) => chooseCompactRound ref p.2 p.1) := by
  let P := CompactProgress k × (Fin k → ℝ)
  have missing : MeasurableSet {p : P | p.1.1.1.isNone = true} :=
    (measurable_option_isNone.comp measurable_fst.fst.fst) (measurableSet_singleton true)
  have exhausted : MeasurableSet {p : P | p.1.2.1 = 0} := measurable_fst.snd.fst (measurableSet_singleton 0)
  have pair : Measurable (fun p : P => referencePair (List.finRange k) (compactReferenceTotals ref p.1.1.2) p.2) :=
    (measurable_referencePair (List.finRange k)).comp
      (((measurable_compactReferenceTotals ref).comp measurable_fst.fst.snd).prodMk measurable_snd)
  have computed := (measurable_option_map_with (measurable_option_some.comp measurable_snd :
    Measurable (fun p : Unit × CompactArcPair k => some p.2))).comp ((measurable_const (a := ())).prodMk pair)
  exact measurable_const.ite missing (measurable_const.ite exhausted computed)

theorem measurable_compactRoundChart_joint (ref : Fin k) :
    Measurable (fun p : (CompactProgress k × ((Fin k → ℝ) × ℝ)) × CompactArcPlan k =>
      compactRoundChart ref p.1.2.1 p.1.2.2 p.1.1 p.2) := by
  let P := CompactProgress k × ((Fin k → ℝ) × ℝ)
  let B := P × CompactArcPair k
  have zeroChart : Measurable (fun p : P => (p.1.1.2 0,p.2.2)) :=
    ((measurable_pi_apply (0 : Fin k)).comp measurable_fst.fst.snd).prodMk measurable_snd.snd
  have bins : Measurable (fun p : B => p.1.1.1.2) := measurable_fst.fst.fst.snd
  have goals : Measurable (fun p : B => p.1.2.1) := measurable_fst.snd.fst
  have totals := (measurable_compactReferenceTotals ref).comp bins
  have source : Measurable (fun p : B => p.1.1.1.2 p.2.1) :=
    measurable_indexed_lookup.comp (measurable_snd.fst.prodMk bins)
  have donorMass := measurable_indexed_lookup.comp (measurable_snd.fst.prodMk totals)
  have recipientMass := measurable_indexed_lookup.comp (measurable_snd.snd.prodMk totals)
  have donorGoal := measurable_indexed_lookup.comp (measurable_snd.fst.prodMk goals)
  have recipientGoal := measurable_indexed_lookup.comp (measurable_snd.snd.prodMk goals)
  have h := measurable_option_elim_with (source.prodMk ((donorMass.sub donorGoal).min
    (recipientGoal.sub recipientMass))) zeroChart
  convert h using 1
  funext x
  rcases x with ⟨p, _ | ⟨d,r⟩⟩ <;> rfl

theorem borel_compactProposal_joint (ref : Fin k) (cap : ℕ) :
    BorelFamily (fun x : ((CompactFixedParams k × CompactProgress k) × UnitPoint) × CompactArcPlan k =>
      compactProposal ref x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2.1 x.1.1.1.2.2 cap x.1.1.2 x.2 x.1.2) := by
  let P := ((CompactFixedParams k × CompactProgress k) × UnitPoint) × CompactArcPlan k
  let progress (p : P) := p.1.1.2
  let params (p : P) := p.1.1.1
  have mProgress : Measurable progress := measurable_fst.fst.snd
  have mParams : Measurable params := measurable_fst.fst.fst
  have chart := (measurable_compactRoundChart_joint ref).comp
    ((mProgress.prodMk mParams.snd).prodMk (measurable_snd : Measurable (Prod.snd : P → _)))
  have start : Measurable (fun p : P => p.1.2.val * total ref (taggedCells
      (compactRoundChart ref (params p).2.1 (params p).2.2 (progress p) p.2).1)) :=
    (measurable_subtype_coe.comp measurable_fst.snd).mul
      ((measurable_chart_total ref).comp (measurable_taggedCells.comp chart.fst))
  have cut := (borel_taggedCircularChartCut ref).comp (chart.fst.prodMk (start.prodMk chart.snd))
  have pass : Measurable (fun p : P × TaggedArcResult k => p.2.passes (params p.1).1.1 ref (params p.1).1.2) :=
    (measurable_taggedArc_passes ref).comp (measurable_snd.prodMk (mParams.fst.comp measurable_fst))
  have commit := (measurable_commitCompactRound (k := k) cap).comp
    (((mProgress.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : P × TaggedArcResult k → _))).prodMk
      measurable_fst.snd)
  let finish (p : P) (out : TaggedArcResult k) := if out.passes (params p).1.1 ref (params p).1.2 then
    some (commitCompactRound cap (progress p) out p.2) else missCompactRound (progress p)
  have done : Measurable (fun p : P × TaggedArcResult k => finish p.1 p.2) :=
    (measurable_option_some.comp commit).ite (pass (measurableSet_singleton true))
      (measurable_missCompactRound.comp (mProgress.comp measurable_fst))
  exact cut.bind (f := fun p out => .ret (finish p out)) (BorelFamily.ret done)

theorem borel_compactFreshRound_fixedRef (ref : Fin k) (cap : ℕ) :
    BorelFamily (fun p : CompactFixedParams k × (CompactCheckpoint k × UnitPoint) =>
      compactFreshRound ref p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 cap p.2) := by
  let P := (CompactFixedParams k × CompactProgress k) × UnitPoint
  have absent : BorelFamily (fun p : P => Dialogue.ret (ι := Fin k) (some p.1.2)) :=
    BorelFamily.ret (measurable_option_some.comp measurable_fst.snd)
  have choose := (measurable_chooseCompactRound_joint ref).comp
    ((measurable_fst.snd : Measurable (fun p : P => p.1.2)).prodMk measurable_fst.fst.snd.fst)
  have planned := (borel_option_cases (borel_compactProposal_joint ref cap) absent).comp
    (measurable_id.prodMk choose)
  have on := planned.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    (measurable_fst.snd : Measurable (fun p : (CompactFixedParams k × UnitPoint) × CompactProgress k => p.1.2)))
  have off : BorelFamily (fun _ : CompactFixedParams k × UnitPoint => Dialogue.ret (ι := Fin k) (none : CompactCheckpoint k)) :=
    BorelFamily.ret measurable_const
  exact (borel_option_cases on off).comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

def compactNumericRound (cap : ℕ) (p : CompactProposalParams k × (CompactCheckpoint k × UnitPoint)) :
    Dialogue (Fin k) (CompactCheckpoint k) :=
  compactFreshRound p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 cap p.2

theorem borel_compactNumericRound (cap : ℕ) : BorelFamily (compactNumericRound (k := k) cap) := by
  intro start steps
  let P := CompactFixedParams k × ((CompactCheckpoint k × UnitPoint) × AnswerTape)
  have sections (ref : Fin k) : Measurable (fun p : P =>
      ((compactFreshRound ref p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 cap p.2.1).replay p.2.2 start steps).observation) :=
    ((borel_compactFreshRound_fixedRef ref cap) start steps).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have joined : Measurable (fun p : Fin k × P =>
      ((compactFreshRound p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2.1 p.2.1.2.2 cap p.2.2.1).replay p.2.2.2 start steps).observation) :=
    measurable_from_prod_countable_right sections
  exact joined.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))

end
end Cake.Cubic
