import Cake.Cubic.ThresholdMeasurable
import Cake.Cubic.CertificateCharts
import Cake.NearCubic.LineChart
import Cake.NearCubic.Gather
import Cake.NearCubic.ProofRules

/-! Evaluate the original parent prefixes at a proposed endpoint, then
check exactly the prefix, suffix and optional whole-parent comparisons.
These tests use at most one new interval reading per active observer. -/

namespace Cake.Cubic

open MeasureTheory Set NearCubic NearCubic.Physical

noncomputable section
open scoped Classical

variable {n : ℕ}

def endpointDifference (scale : Fin n → ℝ) (center i : Fin n) (reading : Fin n → ℝ) : ℝ :=
  scale i * reading i - scale center * reading center

def endpointFeature (scale : Fin n → ℝ) (center i : Fin n) (includeWhole : Bool)
    (whole reading : Fin n → ℝ) : ℝ :=
  let left := endpointDifference scale center i reading
  let right := endpointDifference scale center i (fun j => whole j - reading j)
  if includeWhole then max (max left right) (endpointDifference scale center i whole)
  else max left right

/-- The common threshold incorporates a comparison against all observations
in the row, including the complementary part of the recorded parent. -/
theorem endpointFeature_le_iff (scale : Fin n → ℝ) (center i : Fin n) (includeWhole : Bool)
    (whole reading : Fin n → ℝ) (T : ℝ) :
    endpointFeature scale center i includeWhole whole reading ≤ T ↔
      endpointDifference scale center i reading ≤ T ∧
      endpointDifference scale center i (fun j => whole j - reading j) ≤ T ∧
        (includeWhole = true → endpointDifference scale center i whole ≤ T) := by
  cases includeWhole <;> simp [endpointFeature, and_assoc]

def testEndpoint (C : List (Cell n)) (x : ℝ) (scale : Fin n → ℝ) (center : Fin n)
    (includeWhole : Bool) (threshold : Fin n → ℝ) : Dialogue (Fin n) Bool :=
  (Dialogue.gather n (fun i => readPrefix i C x)).bind fun reading =>
    .ret (decide (∀ i, endpointFeature scale center i includeWhole (fun j => total j C) reading ≤ threshold i))

def trueEndpointFeature (v : Fin n → Valuation) (C : List (Cell n)) (scale : Fin n → ℝ)
    (center i : Fin n) (includeWhole : Bool) (x : ℝ) : ℝ :=
  endpointFeature scale center i includeWhole (fun j => (byValue (v j)).cells C)
    (fun j => chartPrefix (v j) C x)

theorem testEndpoint_checked (v : Fin n → Valuation) (C : List (Cell n)) (sound : Sound v C) (x : ℝ)
    (scale : Fin n → ℝ) (center : Fin n) (includeWhole : Bool) (threshold : Fin n → ℝ) :
    Dialogue.Checked v (fun result => result = true ↔
      ∀ i, trueEndpointFeature v C scale center i includeWhole x ≤ threshold i)
      n (testEndpoint C x scale center includeWhole threshold) := by
  unfold testEndpoint
  have observations := Dialogue.gather_checked v n 1 _ _ fun i => readPrefix_checked v i C sound x
  simp only [Nat.mul_one] at observations
  have complete := observations.bind (n := 0) (p' := fun result : Bool => result = true ↔
    ∀ i, trueEndpointFeature v C scale center i includeWhole x ≤ threshold i)
    (fun reading => .ret (decide (∀ i, endpointFeature scale center i includeWhole
      (fun j => total j C) reading ≤ threshold i))) (by
    intro reading exactPrefix
    apply Dialogue.Checked.ret
    rw [funext exactPrefix]
    simp [trueEndpointFeature, cells_actual sound])
  simpa only [Nat.add_zero] using complete

theorem measurable_trueEndpointFeature (v : Fin n → Valuation) (C : List (Cell n)) (scale : Fin n → ℝ)
    (center i : Fin n) (includeWhole : Bool) :
    Measurable (trueEndpointFeature v C scale center i includeWhole) := by
  have reading (j : Fin n) : Measurable (chartPrefix (v j) C) := (prefix_mono (v j) C).measurable
  have suffix (j : Fin n) : Measurable (fun x => (byValue (v j)).cells C - chartPrefix (v j) C x) :=
    measurable_const.sub (reading j)
  have left : Measurable (fun x => scale i * chartPrefix (v i) C x - scale center * chartPrefix (v center) C x) :=
    (measurable_const.mul (reading i)).sub (measurable_const.mul (reading center))
  have right : Measurable (fun x => scale i * ((byValue (v i)).cells C - chartPrefix (v i) C x) -
      scale center * ((byValue (v center)).cells C - chartPrefix (v center) C x)) :=
    (measurable_const.mul (suffix i)).sub (measurable_const.mul (suffix center))
  change Measurable (fun x => endpointFeature scale center i includeWhole (fun j => (byValue (v j)).cells C)
    (fun j => chartPrefix (v j) C x))
  cases includeWhole
  · exact left.max right
  · exact (left.max right).max measurable_const

/-- The acceptance tests construct an actual boundary certificate, including
when the common bound is exactly zero. -/
theorem testEndpoint_certifies (v : Fin n → Valuation) (C : List (Cell n)) (sound : Sound v C) (x : ℝ)
    (scale : Fin n → ℝ) (center : Fin n) (includeWhole : Bool) (threshold : Fin n → ℝ) (D : ℝ)
    (bounded : ∀ i, threshold i ≤ D) :
    Dialogue.Checked v (fun result => result = true → CertifiedBoundary
      (fun j => scale j * (byValue (v j)).cells C)
      (fun j => scale j * chartPrefix (v j) C x) center D)
      n (testEndpoint C x scale center includeWhole threshold) := by
  apply (testEndpoint_checked v C sound x scale center includeWhole threshold).post
  intro result measured accepted
  have bound (i : Fin n) := (endpointFeature_le_iff scale center i includeWhole
    (fun j => (byValue (v j)).cells C) (fun j => chartPrefix (v j) C x) (threshold i)).mp
    (measured.mp accepted i)
  refine ⟨fun i => (bound i).1.trans (bounded i), fun i => ?_⟩
  have rhs := (bound i).2.1.trans (bounded i)
  simp only [endpointDifference, mul_sub] at rhs
  exact rhs

end
end Cake.Cubic
