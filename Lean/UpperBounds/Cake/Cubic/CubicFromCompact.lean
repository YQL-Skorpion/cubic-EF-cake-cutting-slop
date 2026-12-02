import Cake.Cubic.CompleteFromOpening
import Cake.Cubic.FarHistogramProcedure
import Cake.Cubic.CompactExitCertified

/-! Put both histogram branches under one absolute work bound and one
absolute residue-to-margin bound. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Market MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ}

abbrev OpeningParentCount := CompactParameters.parentCount
abbrev OpeningTolerance := CompactParameters.histogramTolerance

def openingFactor : ℝ := max (farPolynomial OpeningTolerance) CompactParameters.residualFactor

theorem openingFactor_pos : 0 < openingFactor :=
  lt_of_lt_of_le (by norm_num [CompactParameters.residualFactor])
    (le_max_right (farPolynomial OpeningTolerance) _)

theorem openingParentCount_pos (large : 2 ≤ n) : 0 < OpeningParentCount n := by
  have positive : 0 < n := by omega
  unfold OpeningParentCount CompactParameters.parentCount
  positivity

theorem openingTolerance_pos : 0 < OpeningTolerance := by
  norm_num [OpeningTolerance,CompactParameters.histogramTolerance]

theorem histogramCharge_cubic (large : 2 ≤ n) :
    histogramQueryCap n (OpeningParentCount n) ≤ 4194304 * n^3 := by
  unfold histogramQueryCap OpeningParentCount CompactParameters.parentCount
  calc
    _ ≤ (2097152*n^2)*(2*n) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ = _ := by ring

theorem HistogramProcedure.LocalCorrect.mono {q : ℕ} {P : HistogramProcedure n q}
    {ref : Fin n} {f g : ℝ} {b c : ℝ≥0∞} {on on' : Histogram n q → Prop}
    (correct : P.LocalCorrect ref f b on) (factor : f ≤ g) (budget : b ≤ c)
    (domain : ∀ H, on' H → on H) : P.LocalCorrect ref g c on' := by
  constructor
  · intro v bank valid H hist yes π
    exact let cert := correct.budget v bank valid H hist (domain H yes) π
      ⟨cert.1,cert.2.trans budget⟩
  · intro v bank valid H hist yes π tape j
    exact let cert := correct.path v bank valid H hist (domain H yes) π tape j
      ⟨cert.1,fun done => (cert.2 done).weakenFactor factor⟩

def failedHistogram (ref : Fin n) : Set (Histogram n (OpeningParentCount n)) :=
  {H | (failedHistogramRow H ref OpeningTolerance).isSome = true}

theorem measurableSet_failedHistogram (ref : Fin n) : MeasurableSet (failedHistogram ref) :=
  (measurable_option_isSome.comp (measurable_failedHistogramRow ref OpeningTolerance))
    (measurableSet_singleton true)

def openingCostCoefficient (C K : ℕ) : ℕ :=
  4194304 + max (farBudgetCoefficient OpeningTolerance C) K

section Branches

variable [NeZero n] [NeZero (DrainParameters.blockCount n)]

def combinedOpening (C : ℕ) (large : 2 ≤ n) (ref : Fin n)
    (compact : HistogramProcedure n (OpeningParentCount n)) : OpeningStage n :=
  histogramOpening
    ((farProcedure C ref OpeningTolerance (openingParentCount_pos large)).choose compact
      (failedHistogram ref) (measurableSet_failedHistogram ref))
    ref (openingParentCount_pos large)

theorem combinedOpening_correct (C K : ℕ) (large : 2 ≤ n) (passing : MarketDrainsPass C) (ref : Fin n)
    (compact : HistogramProcedure n (OpeningParentCount n))
    (checked : compact.LocalCorrect ref CompactParameters.residualFactor ((K*n^3 : ℕ) : ℝ≥0∞)
      (fun H => H ∉ failedHistogram ref)) :
    (combinedOpening C large ref compact).Correct openingFactor ((openingCostCoefficient C K*n^3 : ℕ) : ℝ≥0∞) := by
  let M := max (farBudgetCoefficient OpeningTolerance C) K
  let failed := failedHistogram ref
  let far := farProcedure C ref OpeningTolerance (openingParentCount_pos large)
  have budgetFar : ((farBudgetCoefficient OpeningTolerance C*n^3 : ℕ) : ℝ≥0∞) ≤ ((M*n^3 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.mul_le_mul_right (n^3) (le_max_left (farBudgetCoefficient OpeningTolerance C) K)
  have budgetCompact : ((K*n^3 : ℕ) : ℝ≥0∞) ≤ ((M*n^3 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.mul_le_mul_right (n^3) (le_max_right (farBudgetCoefficient OpeningTolerance C) K)
  have left : far.LocalCorrect ref openingFactor ((M*n^3 : ℕ) : ℝ≥0∞) (fun H => H ∈ failed) :=
    (farProcedure_correct C large passing ref (openingParentCount_pos large) openingTolerance_pos).mono
      (le_max_left _ _) budgetFar (fun _ p => p)
  have right : compact.LocalCorrect ref openingFactor ((M*n^3 : ℕ) : ℝ≥0∞) (fun H => H ∉ failed) :=
    checked.mono (le_max_right _ _) budgetCompact (fun _ p => p)
  have branches := far.choose_correct compact failed (measurableSet_failedHistogram ref) left right
  have proof := histogramOpening_correct (far.choose compact failed (measurableSet_failedHistogram ref))
    ref (openingParentCount_pos large) branches
  refine ⟨fun v bank valid π => ?_,proof.path⟩
  have r := proof.cost_bound v bank valid π
  refine ⟨r.1,r.2.trans ?_⟩
  rw [openingCostCoefficient,Nat.add_mul,Nat.cast_add]
  exact add_le_add (by exact_mod_cast histogramCharge_cubic large) (le_rfl (a := ((M*n^3 : ℕ) : ℝ≥0∞)))

end Branches

/-- A verified measured compact branch completes the cubic protocol.
Both the far branch and the repeated independent drain are executable
controllers on the same legal transcript model. -/
theorem cubic_from_compact (C K : ℕ) (passing : MarketDrainsPass C)
    (compact : ∀ n : ℕ, 2 ≤ n → Fin n → HistogramProcedure n (OpeningParentCount n))
    (verified : ∀ n (large : 2 ≤ n) (ref : Fin n),
      (compact n large ref).LocalCorrect ref CompactParameters.residualFactor
        ((K*n^3 : ℕ) : ℝ≥0∞) (fun H => H ∉ failedHistogram ref)) :
    CubicExpectedQueryBound := by
  let ref (n : ℕ) (large : 2 ≤ n) : Fin n := ⟨0,by omega⟩
  let stage (n : ℕ) (large : 2 ≤ n) : OpeningStage n :=
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
    combinedOpening C large (ref n large) (compact n large (ref n large))
  apply cubic_of_uniform_opening openingFactor openingFactor_pos C (openingCostCoefficient C K) passing stage
  intro n large
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (DrainParameters.blockCount n) := drains_block_neZero large
  exact combinedOpening_correct C K large passing (ref n large) (compact n large (ref n large))
    (verified n large (ref n large))

end
end Cake.Cubic
