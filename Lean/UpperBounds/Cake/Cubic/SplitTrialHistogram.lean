import Cake.Cubic.SplitTrialProvenance
import Cake.Cubic.DrainTrainingPhysical
import Cake.Cubic.CertificateScan

/-! A failed row supplies the positive-discrepancy union as two priced
market cells. Refinement preserves the normalized mass of that union. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} {P : Type} [Fintype P]

def histogramDiscrepancy (H : ChartTable k P) (row ref : Fin k) : ℝ :=
  (∑ p, |H.numeric.raw row p - H.numeric.raw ref p|) / 2

def failedHistogramRow (H : ChartTable k P) (ref : Fin k) (β : ℝ) : Option (Fin k) :=
  (List.ofFn fun i : Fin k => i).find? (fun i => decide (β / (k : ℝ) < histogramDiscrepancy H i ref))

theorem failedHistogramRow_correct (H : ChartTable k P) (ref : Fin k) (β : ℝ) :
    (∀ i, failedHistogramRow H ref β = some i → β / (k : ℝ) < histogramDiscrepancy H i ref) ∧
      (failedHistogramRow H ref β = none ↔ ∀ i, histogramDiscrepancy H i ref ≤ β / (k : ℝ)) := by
  constructor
  · intro i hit
    exact of_decide_eq_true (List.find?_some (p := fun j =>
      decide (β / (k : ℝ) < histogramDiscrepancy H j ref)) hit)
  · simp only [failedHistogramRow, List.find?_eq_none, decide_eq_true_eq, not_lt]
    exact ⟨fun hn i => hn i (by simp), fun hn i _ => hn i⟩

def disagreementUnion (H : ChartTable k P) (row ref : Fin k) : Finset P :=
  Finset.univ.filter fun p => H.numeric.raw ref p < H.numeric.raw row p

theorem disagreementUnion_mass (H : ChartTable k P) (row ref : Fin k) :
    (∑ p ∈ disagreementUnion H row ref, H.numeric.raw row p) -
      (∑ p ∈ disagreementUnion H row ref, H.numeric.raw ref p) =
        histogramDiscrepancy H row ref := by
  rw [← Finset.sum_sub_distrib, disagreementUnion, Finset.sum_filter, histogramDiscrepancy]
  have hzero : (∑ p, (H.numeric.raw row p - H.numeric.raw ref p)) = 0 := by
    rw [Finset.sum_sub_distrib, H.numeric.raw_total, H.numeric.raw_total, sub_self]
  have heq (p : P) : (if H.numeric.raw ref p < H.numeric.raw row p then
        H.numeric.raw row p - H.numeric.raw ref p else 0) =
      (|H.numeric.raw row p - H.numeric.raw ref p| +
        (H.numeric.raw row p - H.numeric.raw ref p)) / 2 := by
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
      ring
  simp_rw [heq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hzero, add_zero]

def separatedParents (H : ChartTable k P) (E : Finset P) : Bool → List (Cell k)
  | true => E.toList.flatMap H.cells
  | false => ((Finset.univ : Finset P) \ E).toList.flatMap H.cells

theorem separatedParents_sound (H : ChartTable k P) (E : Finset P)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) (b : Bool) :
    Sound v (separatedParents H E b) := by
  cases b <;>
    exact fun c hc i => by
      obtain ⟨p, _, mem⟩ := List.mem_flatMap.mp hc
      exact ledger p c mem i

theorem separatedParents_total {A : Type} [AddCommMonoid A]
    (H : ChartTable k P) (E : Finset P) (w : Content A) :
    (∑ b, w.cells (separatedParents H E b)) = ∑ p, w.cells (H.cells p) := by
  rw [Fintype.sum_bool]
  simp only [separatedParents, cells_collectFinset]
  first | exact Finset.sum_sdiff (Finset.subset_univ _) |
    rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ _)

theorem separatedParents_rowTotal (H : ChartTable k P) (E : Finset P)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) (i : Fin k) :
    (∑ b, total i (separatedParents H E b)) = H.rowTotal i := by
  have h := separatedParents_total H E (byValue (v i))
  simp_rw [show ∀ b, (byValue (v i)).cells (separatedParents H E b) = _ from
    fun b => cells_actual (separatedParents_sound H E v ledger b) i,
    show ∀ p, (byValue (v i)).cells (H.cells p) = _ from fun p => cells_actual (ledger p) i] at h
  exact h

def twoSubbanks (H : ChartTable k P) (E : Finset P)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) : ChartTable k Bool where
  cells := separatedParents H E
  cell_nonneg i b := total_nonneg v _ (separatedParents_sound H E v ledger b) i
  row_pos i := by
    rw [separatedParents_rowTotal H E v ledger i]
    exact H.row_pos i

theorem twoSubbanks_true (H : ChartTable k P) (E : Finset P)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) (i : Fin k) :
    (twoSubbanks H E v ledger).numeric.raw i true = ∑ p ∈ E, H.numeric.raw i p := by
  change total i (E.toList.flatMap H.cells) / (∑ b, total i (separatedParents H E b)) = _
  rw [separatedParents_rowTotal H E v ledger i]
  have sound : Sound v (E.toList.flatMap H.cells) :=
    separatedParents_sound H E v ledger true
  have h := cells_collectFinset (byValue (v i)) H.cells E
  simp_rw [cells_actual sound i,
    show ∀ p, (byValue (v i)).cells (H.cells p) = _ from fun p => cells_actual (ledger p) i] at h
  simp_rw [ChartTable.numeric, ← Finset.sum_div, h]

end
end Cake.Cubic
