import Cake.Cubic.SplitTrialHistogram
import Cake.Cubic.SplitTrialForcing
import Cake.Cubic.FiniteSelection
import Cake.Cubic.SplitMargin
import Cake.Cubic.DrainGroups

/-! Choose an actual market cell and orientation from the largest
absolute scaled discrepancy, using only the recorded table. -/

namespace Cake.Cubic.Market.RecordedMarket

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {a b : ℝ}

theorem rawScale_total (s : RecordedMarket k a) (i : Fin k) (p : s.Cell) :
    s.rawScale i * total i (s.chart.cells p) = s.clearing.scale i * s.chart.numeric.raw i p := by
  change s.clearing.scale i / s.chart.rowTotal i * total i (s.chart.cells p) =
    s.clearing.scale i * (total i (s.chart.cells p) / s.chart.rowTotal i)
  ring

def scaledDifference (s : RecordedMarket k a) (row ref : Fin k) (p : s.Cell) : ℝ :=
  s.clearing.scale row * s.chart.numeric.raw row p -
    s.clearing.scale ref * s.chart.numeric.raw ref p

theorem hasCell (s : RecordedMarket k a) : Nonempty s.Cell := by
  by_contra! h
  have h0 := s.chart.row_pos (0 : Fin k)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, lt_irrefl] at h0

def disagreementCell (s : RecordedMarket k a) (row ref : Fin k) : s.Cell :=
  chooseMaximum (fun p (_ : Unit) => |s.scaledDifference row ref p|)
    (Finset.univ : Finset s.Cell).toList (Classical.choice s.hasCell) ()

def disagreementHeight (s : RecordedMarket k a) (row ref : Fin k) : ℝ :=
  |s.scaledDifference row ref (s.disagreementCell row ref)|

theorem disagreementCell_maximal (s : RecordedMarket k a) (row ref : Fin k) (p : s.Cell) :
    |s.scaledDifference row ref p| ≤ s.disagreementHeight row ref :=
  chooseMaximum_maximal (fun p (_ : Unit) => |s.scaledDifference row ref p|)
    Finset.univ.toList (Classical.choice s.hasCell) (by simp) () p

def disagreementOwner (s : RecordedMarket k a) (row ref : Fin k) : Fin k :=
  if 0 ≤ s.scaledDifference row ref (s.disagreementCell row ref) then row else ref

def disagreementCenter (s : RecordedMarket k a) (row ref : Fin k) : Fin k :=
  if 0 ≤ s.scaledDifference row ref (s.disagreementCell row ref) then ref else row

theorem disagreement_oriented (s : RecordedMarket k a) (row ref : Fin k) :
    s.rawScale (s.disagreementOwner row ref) * total (s.disagreementOwner row ref)
        (s.chart.cells (s.disagreementCell row ref)) -
      s.rawScale (s.disagreementCenter row ref) * total (s.disagreementCenter row ref)
        (s.chart.cells (s.disagreementCell row ref)) = s.disagreementHeight row ref := by
  rw [s.rawScale_total, s.rawScale_total]
  unfold disagreementOwner disagreementCenter disagreementHeight
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [abs_of_nonpos (le_of_not_ge h)]
    unfold scaledDifference
    ring

def tagNormalized (s : RecordedMarket k a) (tag : s.Cell → Bool) (label : Bool) (i : Fin k) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => tag p = label), s.chart.numeric.raw i p

theorem tagNormalized_eq (s : RecordedMarket k a) (tag : s.Cell → Bool) (label : Bool)
    (v : Fin k → Valuation) (ledger : s.sound v) (i : Fin k) :
    s.tagNormalized tag label i = s.taggedContent tag label (byValue (v i)) / s.chart.rowTotal i := by
  unfold tagNormalized taggedContent
  rw [← Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun z : ℝ => z / s.chart.rowTotal i) (cells_actual (ledger p) i).symm

theorem rowTotal_eq_of_content {s : RecordedMarket k a} {t : RecordedMarket k b}
    (v : Fin k → Valuation) (sLedger : s.sound v) (tLedger : t.sound v) (i : Fin k)
    (content : t.content (byValue (v i)) = s.content (byValue (v i))) :
    t.chart.rowTotal i = s.chart.rowTotal i := by
  unfold RecordedMarket.content at content
  simp_rw [show ∀ p, (byValue (v i)).cells (t.chart.cells p) = _ from fun p => cells_actual (tLedger p) i,
    show ∀ p, (byValue (v i)).cells (s.chart.cells p) = _ from fun p => cells_actual (sLedger p) i] at content
  exact content

theorem disagreement_scaled_bound (s : RecordedMarket k a) (tag : s.Cell → Bool)
    (label : Bool) (row ref : Fin k) :
    s.clearing.scale row * (s.tagNormalized tag label row - s.tagNormalized tag label ref) ≤
      2 * (Fintype.card s.Cell : ℝ) * s.disagreementHeight row ref := by
  let E := Finset.univ.filter (fun p => tag p = label)
  have h₁ : 0 ≤ ∑ p ∈ E, s.chart.numeric.raw ref p :=
    Finset.sum_nonneg fun p _ => s.chart.numeric.raw_nonneg ref p
  have h₂ : (∑ p ∈ E, s.chart.numeric.raw ref p) ≤ 1 := by
    rw [← s.chart.numeric.raw_total ref]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      s.chart.numeric.raw_nonneg ref p
  exact histogram_disagreement Finset.univ E _ _ (abs_nonneg _)
    (s.chart.numeric.raw_total row) (s.chart.numeric.raw_total ref) h₁ h₂
    (Finset.subset_univ _) (fun p _ => s.disagreementCell_maximal row ref p)

theorem forcingStepScaled (s : RecordedMarket k a) (row ref : Fin k) :
    forcingGap s.rawScale (s.disagreementOwner row ref) (s.disagreementCenter row ref)
      (s.chart.cells (s.disagreementCell row ref)) = s.disagreementHeight row ref / (4 * (k : ℝ)) := by
  rw [forcingGap, s.disagreement_oriented]

theorem forcingQueryCharge_scaled (s : RecordedMarket k a) (row ref : Fin k) :
    let owner := s.disagreementOwner row ref
    let center := s.disagreementCenter row ref
    let p := s.disagreementCell row ref
    forcingQueryCharge s.rawScale owner center (s.chart.cells p) =
      2 * scanMarks (s.rawScale owner * total owner (s.chart.cells p))
        (s.disagreementHeight row ref / (4 * (k : ℝ))) + k * k := by
  dsimp only
  rw [forcingQueryCharge, Nat.mul_comm _ 2]
  congr 2
  rw [scanMarks, scanMarks, forcingStep, s.forcingStepScaled]
  rw [div_div_eq_mul_div, mul_comm]

end
end Cake.Cubic.Market.RecordedMarket
