import Cake.Cubic.RandomOracle

/-! Conditioning on a previously measured transcript through the actual
product law of a fresh block. A rejection test may depend on both inputs. -/

namespace Cake.Cubic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev Block (s : Finset ℕ) := ↥s → UnitPoint

def blockLaw (s : Finset ℕ) : Measure (Block s) := Measure.pi fun _ => uniformUnit

instance (s : Finset ℕ) : IsProbabilityMeasure (blockLaw s) := by
  unfold blockLaw
  infer_instance

theorem tapeLaw_block (s : Finset ℕ) : tapeLaw.map s.restrict = blockLaw s :=
  Measure.infinitePi_map_restrict _

theorem measurable_block (s : Finset ℕ) : Measurable (fun tape : RandomTape => s.restrict tape) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.val

namespace RandomProtocol

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}

theorem state_block_law (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ)
    (s : Finset ℕ) (fresh : Disjoint (Finset.range m) s) :
    tapeLaw.map (fun tape => (p.state π tape m, s.restrict tape)) =
      (tapeLaw.map fun tape => p.state π tape m).prod (blockLaw s) := by
  rw [← tapeLaw_block s]
  exact (p.state_indep_block π m s fresh).map_prod_eq_prod_map_map
    (p.measurable_state π m).aemeasurable (measurable_block s).aemeasurable

/-- If for every pending transcript a bounded trial rejects on at most a
`failure` fraction of its fresh tapes, it multiplies the pending probability
by at most `failure`. Neither the transcripts nor successive rejection
events need to be independent. -/
theorem block_failure_le (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ)
    (s : Finset ℕ) (fresh : Disjoint (Finset.range m) s)
    {pending : Set History} (pendingMeasurable : MeasurableSet pending)
    {reject : Set (History × Block s)} (rejectMeasurable : MeasurableSet reject)
    (onlyPending : reject ⊆ Prod.fst ⁻¹' pending) {failure : ℝ≥0∞}
    (conditional : ∀ tape, p.state π tape m ∈ pending →
      blockLaw s (Prod.mk (p.state π tape m) ⁻¹' reject) ≤ failure) :
    tapeLaw {tape | (p.state π tape m, s.restrict tape) ∈ reject} ≤
      failure * tapeLaw {tape | p.state π tape m ∈ pending} := by
  classical
  let history := fun tape => p.state π tape m
  have pairMeasurable : Measurable (fun tape => (history tape, s.restrict tape)) :=
    (p.measurable_state π m).prodMk (measurable_block s)
  change tapeLaw ((fun tape => (history tape, s.restrict tape)) ⁻¹' reject) ≤
    failure * tapeLaw (history ⁻¹' pending)
  rw [← Measure.map_apply pairMeasurable rejectMeasurable, p.state_block_law π m s fresh,
    Measure.prod_apply rejectMeasurable, ← Measure.map_apply (p.measurable_state π m) pendingMeasurable,
    ← lintegral_indicator_const pendingMeasurable]
  apply lintegral_mono_ae
  rw [ae_map_iff (p.measurable_state π m).aemeasurable
    (measurableSet_le (measurable_measure_prodMk_left rejectMeasurable)
      (measurable_const.indicator pendingMeasurable))]
  filter_upwards [] with tape
  change blockLaw s (Prod.mk (history tape) ⁻¹' reject) ≤
    pending.indicator (fun _ => failure) (history tape)
  by_cases hh : history tape ∈ pending
  · simpa only [Set.indicator_of_mem hh] using conditional tape hh
  · have empty : Prod.mk (history tape) ⁻¹' reject = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hh (onlyPending ha)
    rw [Set.indicator_of_notMem hh, empty, measure_empty]

end RandomProtocol
end
end Cake.Cubic
