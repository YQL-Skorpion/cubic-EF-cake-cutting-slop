import Cake.Cubic.DrainTrialEntry
import Cake.Cubic.DrainTrialReserveProbability
import Cake.Cubic.DrainParameters

/-! Reserve cap probability in the actual market's normalization. -/

namespace Cake.Cubic.Market.RecordedMarket

open Cake.Cubic Cake.NearCubic Cake.NearCubic.Physical MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} [NeZero n] {a : ℝ} (s : RecordedMarket n a)

def normalize (i : Fin n) : ℝ := (s.chart.rowTotal i)⁻¹

theorem normalize_nonnegative (i : Fin n) : 0 ≤ s.normalize i :=
  inv_nonneg.mpr (s.chart.row_pos i).le

theorem normalize_le_rawScale (ha : 0 < a) (i : Fin n) :
    s.normalize i ≤ 2 * (n : ℝ) * s.rawScale i := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have lower := (s.clearing.scale_bounds ha i).1
  have budgetEq : budget (Fin n) / 2 = 1 / (2 * (n : ℝ)) := by
    unfold budget
    rw [Fintype.card_fin]
    ring
  rw [budgetEq] at lower
  have enough : 1 ≤ 2 * (n : ℝ) * s.clearing.scale i := by
    have divided := (div_le_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp lower
    simpa [mul_comm] using divided
  calc
    s.normalize i = s.normalize i * 1 := (mul_one _).symm
    _ ≤ s.normalize i * (2 * (n : ℝ) * s.clearing.scale i) :=
      mul_le_mul_of_nonneg_left enough (s.normalize_nonnegative i)
    _ = _ := by simp [normalize, rawScale, div_eq_mul_inv]; ring

omit [NeZero n] in
private theorem content_value_nonnegative (v : Valuation) (C : List (Physical.Cell n)) :
    0 ≤ (byValue v).cells C := by
  unfold Content.cells Content.chart
  apply List.sum_nonneg
  intro x mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact v.mass_nonneg _ _

theorem orderedMass_sum (exclude : Option s.Cell) (base : Fin n → PricedGroup n)
    (credit : Fin n → ℝ) (margin : Fin n → Fin n → ℝ) (extra : List (PricedGroup n))
    {v : Fin n → Valuation} (sound : s.sound v)
    (V : (s.drainInput exclude base credit margin extra).Valid v) {A : Fin n → Type*}
    (S : (s.drainInput exclude base credit margin extra).SampleInput A) (sv : S.Valid (v := v))
    (i : Fin n) :
    (∑ h, ∑ g, DrainTrialInput.orderedMass V S sv s.normalize i h g) ≤ 1 := by
  let D := s.drainInput exclude base credit margin extra
  let w := byValue (v i)
  have ordered (h : Fin n) :
      (∑ g, DrainTrialInput.orderedMass V S sv s.normalize i h g) =
        ∑ p ∈ DrainTrialInput.survivors V S sv h, pricedRowValue s.normalize i ((S.table h).stock p) := by
    rw [← Fin.sum_ofFn]
    let amount := fun p => pricedRowValue s.normalize i ((S.table h).stock p)
    change (List.ofFn (amount ∘ (DrainReserve.order (DrainTrialInput.survivors V S sv) h).get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
    change (((DrainTrialInput.survivors V S sv h).toList.map amount).sum) = _
    rw [← List.sum_toFinset _ ((DrainTrialInput.survivors V S sv h).nodup_toList)]
    simp [amount]
  have part (h : Fin n) :
      (∑ g, DrainTrialInput.orderedMass V S sv s.normalize i h g) ≤
        s.normalize i * w.cells (D.groups h).flatten := by
    rw [ordered]
    calc
      _ ≤ ∑ p, pricedRowValue s.normalize i ((S.table h).stock p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => mul_nonneg (s.normalize_nonnegative i) (total_nonneg _ _ ((sv.priced h).1 p) i))
      _ = s.normalize i * w.cells (DrainStock.training D.scale D.groups h).flatten := by
        rw [← DrainStock.training_chart_content, Finset.mul_sum]
        simp only [pricedRowValue]
        apply Finset.sum_congr rfl
        intro p _
        rw [← cells_actual ((sv.priced h).1 p) i, sv.stock]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (s.normalize_nonnegative i)
        rw [← DrainStock.order D.scale D.groups h, List.flatten_append, Content.cells_append]
        exact le_add_of_nonneg_right (content_value_nonnegative _ _)
  have groupBound : (∑ h, w.cells (D.groups h).flatten) ≤ s.chart.rowTotal i := by
    let empty := s.drainInput exclude (fun _ => []) (fun _ => 0) (fun _ _ => 0) []
    have contents := s.drainInput_entryContent exclude w (fun _ => []) (fun _ => 0) (fun _ _ => 0) []
    have partition : w.cells empty.baseCleanup.flatten + (∑ h, w.cells (D.groups h).flatten) =
        ∑ p ∈ s.includedIndices exclude, w.cells (s.chart.cells p) := by
      change empty.entryContent w = _ at contents
      simp only [DrainTrialInput.entryContent, empty, drainInput, Content.cells_nil,
        Finset.sum_const_zero, List.flatten_nil, zero_add] at contents
      exact contents
    have avail : (∑ p ∈ s.includedIndices exclude, w.cells (s.chart.cells p)) ≤
        ∑ p, w.cells (s.chart.cells p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => content_value_nonnegative _ _)
    have total : (∑ p, w.cells (s.chart.cells p)) = s.chart.rowTotal i := by
      unfold ChartTable.rowTotal
      exact Finset.sum_congr rfl (fun p _ => cells_actual (sound p) i)
    linarith [content_value_nonnegative (v i) empty.baseCleanup.flatten]
  calc
    _ ≤ ∑ h, s.normalize i * w.cells (D.groups h).flatten := Finset.sum_le_sum (fun h _ => part h)
    _ = s.normalize i * ∑ h, w.cells (D.groups h).flatten := (Finset.mul_sum _ _ _).symm
    _ ≤ s.normalize i * s.chart.rowTotal i := mul_le_mul_of_nonneg_left groupBound (s.normalize_nonnegative i)
    _ = 1 := inv_mul_cancel₀ (s.chart.row_pos i).ne'

end
end Cake.Cubic.Market.RecordedMarket
