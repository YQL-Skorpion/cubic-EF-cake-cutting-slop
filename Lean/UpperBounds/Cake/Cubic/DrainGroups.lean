import Cake.Cubic.CertificateStockMarket
import Cake.Cubic.CertificateArcs
import Cake.Cubic.MarketPhysicalPrepare

/-! Convert the selected market's private cells into the actual recorded
charts used by the training and payment phases of the drain. The group
construction uses only recorded values and preserves physical order inside
each component chart. -/

namespace Cake.Cubic

open Market NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

namespace Market.RecordedMarket

variable {k : ℕ} [NeZero k] {a : ℝ}

def rawScale (s : RecordedMarket k a) (i : Fin k) : ℝ := s.clearing.scale i / s.chart.rowTotal i

theorem rawScale_positive (s : RecordedMarket k a) (i : Fin k) : 0 < s.rawScale i :=
  div_pos (s.clearing.scale_pos i) (s.chart.row_pos i)

def groupRow (s : RecordedMarket k a) (i : Fin k) (cell : s.Cell) : ℝ :=
  s.clearing.scale i * s.chart.numeric.raw i cell

def groupChart (s : RecordedMarket k a) (group : List s.Cell) : List (Physical.Cell k) :=
  group.flatMap s.chart.cells

theorem groupChart_sound (s : RecordedMarket k a) {v : Fin k → Valuation} (sound : s.sound v)
    (group : List s.Cell) : Sound v (s.groupChart group) := by
  intro cell member i
  obtain ⟨p, _, mem⟩ := List.mem_flatMap.mp member
  exact sound p cell mem i

theorem groupChart_value (s : RecordedMarket k a) (i : Fin k) (group : List s.Cell) :
    s.rawScale i * total i (s.groupChart group) = signedTotal (s.groupRow i) group := by
  induction group with
  | nil => simp [rawScale, groupChart, signedTotal, total]
  | cons p group ih =>
    change s.rawScale i * total i (s.chart.cells p ++ s.groupChart group) =
      s.groupRow i p + signedTotal (s.groupRow i) group
    rw [total_append, mul_add, ih]
    change s.clearing.scale i / s.chart.rowTotal i * total i (s.chart.cells p) + _ =
      s.clearing.scale i * (total i (s.chart.cells p) / s.chart.rowTotal i) + _
    ring

theorem groupChart_content (s : RecordedMarket k a) (group : List s.Cell) {B : Type*} [AddCommMonoid B]
    (w : Content B) : w.cells (s.groupChart group) = (group.map fun p => w.cells (s.chart.cells p)).sum := by
  induction group with
  | nil => rfl
  | cons p group ih =>
    change w.cells (s.chart.cells p ++ s.groupChart group) = w.cells (s.chart.cells p) + _
    rw [Content.cells_append, ih]
    rfl

def privateGroups (s : RecordedMarket k a) (owner : Fin k) (excluded : Option s.Cell) :
    List (List s.Cell) × List s.Cell :=
  excessScan (s.groupRow owner) (4 * a) (usablePrivateCells s.clearing.fraction owner excluded).toList

/-- The group charts satisfy the physical own-value lower bound, the
cap, and the comparison bound for every other observer, with all values
read from the market ledger. -/
theorem privateGroups_chart_values (s : RecordedMarket k a) (ha : 0 < a) (population : 2 ≤ k)
    (cap : s.Capped) (basic : s.Basic) (small : 4 * a ≤ 1 / (1024 * (k : ℝ) ^ 2))
    (owner : Fin k) (excluded : Option s.Cell) :
    let groups := s.privateGroups owner excluded
    (∀ g ∈ groups.1,
      4 * a ≤ s.rawScale owner * total owner (s.groupChart g) ∧
      s.rawScale owner * total owner (s.groupChart g) ≤ 2 * (4 * a) ∧
      ∀ i, s.rawScale i * total i (s.groupChart g) ≤ s.rawScale owner * total owner (s.groupChart g)) ∧
    3 / (8 * (k : ℝ)) ≤ s.rawScale owner * total owner (s.groupChart groups.1.flatten) := by
  letI : Nonempty (Fin k) := ⟨owner⟩
  have bounded := drain_private_group_portfolio s.chart.numeric s.clearing ha
    (show 0 < 4 * a by positivity) owner excluded
    (by simpa only [Fintype.card_fin] using population)
    (by simpa only [Fintype.card_fin] using small) cap
    (by simpa only [RecordedMarket.Basic, RecordedMarket.price, Fintype.card_fin] using basic)
  have proof := bounded.2
  have eqRow (i : Fin k) : s.groupRow i = (fun p => s.clearing.scale i * s.chart.numeric.raw i p) := rfl
  simp only [privateGroups, groupChart_value, eqRow]
  simpa only [Fintype.card_fin] using proof

end Market.RecordedMarket
end
end Cake.Cubic
