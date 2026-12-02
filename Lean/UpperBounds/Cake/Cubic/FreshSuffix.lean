import Cake.Cubic.FreshBlock
import Mathlib.Probability.Independence.Process.Basic

/-! The rest of the tape is fresh at a measured stage entry. The integral
rule is suitable for summing across disjoint entry times of an adaptive
execution, including entry times after successful retries. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

def suffixTape (m : ℕ) (tape : RandomTape) : RandomTape := fun i => tape (m + i)

theorem measurable_suffixTape (m : ℕ) : Measurable (suffixTape m) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (m + i)

private def shiftIndex (m : ℕ) : ℕ ↪ ℕ := ⟨fun j => m + j, fun _ _ eq => Nat.add_left_cancel eq⟩

theorem tapeLaw_suffix (m : ℕ) : tapeLaw.map (suffixTape m) = tapeLaw := by
  change tapeLaw.map (suffixTape m) = Measure.infinitePi (fun _ : ℕ => uniformUnit)
  apply Measure.eq_infinitePi (fun _ : ℕ => uniformUnit)
  intro s g measurableG
  rw [Measure.map_apply (measurable_suffixTape m) (MeasurableSet.pi s.countable_toSet
    (fun j _ => measurableG j))]
  have reindex : suffixTape m ⁻¹' Set.pi (s : Set ℕ) g =
      Set.pi (s.map (shiftIndex m) : Set ℕ) (fun i => g (i - m)) := by
    ext tape
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      simpa [shiftIndex, suffixTape] using h j hj
    · intro h j hj
      simpa [shiftIndex, suffixTape] using h (m + j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  rw [reindex, tapeLaw, Measure.infinitePi_pi _ (fun i _ => measurableG (i - m)), Finset.prod_map]
  simp [shiftIndex]

namespace RandomProtocol

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}

theorem state_indep_suffix (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ) :
    IndepFun (fun tape => p.state π tape m) (suffixTape m) tapeLaw := by
  apply IndepFun.indepFun_process (p.measurable_state π m) (fun i => measurable_pi_apply (m + i))
  intro s
  let shifted := s.map (shiftIndex m)
  have fresh : Disjoint (Finset.range m) shifted := by
    refine Finset.disjoint_left.mpr fun i hm hi => ?_
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hi
    have low := Finset.mem_range.mp hm
    change m + j = i at eq
    omega
  let pull (data : Block shifted) (j : ↥s) := data ⟨m + j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  exact (p.state_indep_block π m shifted fresh).comp measurable_id
    (measurable_pi_lambda pull fun _ => measurable_pi_apply _)

theorem state_suffix_law (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ) :
    tapeLaw.map (fun tape => (p.state π tape m, suffixTape m tape)) =
      (tapeLaw.map fun tape => p.state π tape m).prod tapeLaw := by
  simpa only [tapeLaw_suffix] using ((p.state_indep_suffix π m).map_prod_eq_prod_map_map
    (p.measurable_state π m).aemeasurable (measurable_suffixTape m).aemeasurable)

/-- On any measured entry event, the expected continuation charge equals
the integral over entry histories of the fresh-tape expected charge. -/
theorem lintegral_continuation (p : RandomProtocol ι) (π : ReplyPolicy v) (m : ℕ)
    {charge : History × RandomTape → ℝ≥0∞} (measurableCharge : Measurable charge) :
    (∫⁻ tape, charge (p.state π tape m, suffixTape m tape) ∂tapeLaw) =
      ∫⁻ tape, (∫⁻ future, charge (p.state π tape m, future) ∂tapeLaw) ∂tapeLaw := by
  have pairMeasurable := (p.measurable_state π m).prodMk (measurable_suffixTape m)
  rw [← lintegral_map measurableCharge pairMeasurable, p.state_suffix_law π m,
    lintegral_prod _ measurableCharge.aemeasurable]
  exact lintegral_map (measurableCharge.lintegral_prod_right') (p.measurable_state π m)

theorem expected_entries_le (p : RandomProtocol ι) (π : ReplyPolicy v)
    (charge : ℕ → History × RandomTape → ℝ≥0∞) (measurableCharge : ∀ m, Measurable (charge m))
    (bound : ℕ → History → ℝ≥0∞) (measurableBound : ∀ m, Measurable (bound m))
    (conditional : ∀ m h, p.LegalTrace v h → (∫⁻ future, charge m (h, future) ∂tapeLaw) ≤ bound m h) :
    (∫⁻ tape, ∑' m : ℕ, charge m (p.state π tape m, suffixTape m tape) ∂tapeLaw) ≤
      ∫⁻ tape, ∑' m : ℕ, bound m (p.state π tape m) ∂tapeLaw := by
  have first (m : ℕ) : AEMeasurable (fun tape =>
      charge m (p.state π tape m, suffixTape m tape)) tapeLaw :=
    ((measurableCharge m).comp ((p.measurable_state π m).prodMk (measurable_suffixTape m))).aemeasurable
  have second (m : ℕ) : AEMeasurable (fun tape => bound m (p.state π tape m)) tapeLaw :=
    ((measurableBound m).comp (p.measurable_state π m)).aemeasurable
  rw [lintegral_tsum first, lintegral_tsum second]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [p.lintegral_continuation π m (measurableCharge m)]
  exact lintegral_mono fun tape => conditional m _ (p.state_legalTrace π tape m)

end RandomProtocol
end
end Cake.Cubic
