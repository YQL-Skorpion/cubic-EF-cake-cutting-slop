import Cake.Cubic.CertificateResidue
import Cake.NearCubic.ChartGeometry

/-! The endpoint and fragment certificate applies to the project's actual
interval charts, including disconnected parents. A physical split preserves
the scaled values in each row. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical
noncomputable section

variable {I : Type*}

def chartScaledValue (v : Valuation) (s : ℝ) (C : Chart) : ℝ := s * Chart.value v C

theorem split_scaled_value {parent left right : Chart} (cut : Split parent left right)
    (v : Valuation) (s : ℝ) :
    chartScaledValue v s left + chartScaledValue v s right = chartScaledValue v s parent := by
  have add : Chart.value v left + Chart.value v right = Chart.value v parent :=
    cut.conserves (byValue v)
  simp only [chartScaledValue, ← mul_add, add]

/-- The observed comparisons for the two sides of a physical cut give the
certificate used in the residue bound. -/
theorem certify_chart_boundary {parent left right : Chart} (cut : Split parent left right)
    (v : I → Valuation) (s : I → ℝ) (center : I) (D : ℝ)
    (leftTest : ∀ i, chartScaledValue (v i) (s i) left -
      chartScaledValue (v center) (s center) left ≤ D)
    (rightTest : ∀ i, chartScaledValue (v i) (s i) right -
      chartScaledValue (v center) (s center) right ≤ D) :
    CertifiedBoundary (fun i => chartScaledValue (v i) (s i) parent)
      (fun i => chartScaledValue (v i) (s i) left) center D := by
  refine ⟨leftTest, fun i => ?_⟩
  have iDiff := split_scaled_value cut (v i) (s i)
  have centerDiff := split_scaled_value cut (v center) (s center)
  linarith [rightTest i]

/-- A retained fragment between two physical cut positions is the
difference of the two prefixes, even across a seam of the chart. -/
theorem chart_fragment_value {parent start tail fragment stop rest : Chart}
    (first : Split parent start tail) (second : Split tail fragment rest)
    (later : Split parent stop rest) (v : Valuation) (s : ℝ) :
    chartScaledValue v s fragment = chartScaledValue v s stop - chartScaledValue v s start := by
  linarith [split_scaled_value first v s, split_scaled_value second v s,
    split_scaled_value later v s]

/-- A chart fragment between certified endpoints has a two-sided
comparison bound in the scaled rows. -/
theorem chart_fragment_difference {parent start tail fragment stop rest : Chart}
    (first : Split parent start tail) (second : Split tail fragment rest)
    (later : Split parent stop rest) (v : I → Valuation) (s : I → ℝ)
    {h g : I} {D : ℝ}
    (whole : ∀ i j, |chartScaledValue (v i) (s i) parent -
      chartScaledValue (v j) (s j) parent| ≤ D)
    (startTest : CertifiedBoundary (fun i => chartScaledValue (v i) (s i) parent)
      (fun i => chartScaledValue (v i) (s i) start) h D)
    (stopTest : CertifiedBoundary (fun i => chartScaledValue (v i) (s i) parent)
      (fun i => chartScaledValue (v i) (s i) stop) g D) (i j : I) :
    |chartScaledValue (v i) (s i) fragment - chartScaledValue (v j) (s j) fragment| ≤ 6 * D := by
  rw [chart_fragment_value first second later, chart_fragment_value first second later]
  exact fragment_difference (startTest.prefix_difference whole) (stopTest.prefix_difference whole) i j

end
end Cake.Cubic
