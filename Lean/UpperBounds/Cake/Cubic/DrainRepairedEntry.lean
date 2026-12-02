import Cake.Cubic.DrainLabelRepair
import Cake.Cubic.DrainTrialEntry
import Cake.Cubic.SplitTrialMenu

/-! Prepare the drain's base awards and credits from old labels and the
optional physically priced forcing menu. -/

namespace Cake.Cubic.Market.RecordedMarket

open NearCubic NearCubic.Physical
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {a : ℝ} (s : RecordedMarket n a)

def OldLabelDefect (old : Fin n → PricedGroup n) : Prop :=
  ∀ i j, (total i (old j) - total i (old i)) / s.chart.rowTotal i ≤ 1 / (16 * (n : ℝ)^2)

theorem normalizedOldLabelRepair (ha : 0 < a) (old : Fin n → PricedGroup n)
    (defect : s.OldLabelDefect old) :
    (∀ i, 0 ≤ repairOldCredit s.rawScale old i ∧ repairOldCredit s.rawScale old i ≤ 1 / (16 * (n : ℝ))) ∧
      Supports (fun i j => pricedRowValue s.rawScale i (repairOldAwards s.rawScale old j))
        (repairOldCredit s.rawScale old) (fun _ _ => 0) := by
  apply repairOldAwards_spec _ _ (Nat.pos_of_ne_zero (NeZero.ne n))
  intro i j
  have small := (s.clearing.scale_bounds ha i).2
  calc
    _ = s.clearing.scale i * ((total i (old j) - total i (old i)) / s.chart.rowTotal i) := by
      simp only [oldChartTable, pricedRowValue, rawScale, div_eq_mul_inv]
      ring
    _ ≤ s.clearing.scale i * (1 / (16 * (n : ℝ)^2)) := mul_le_mul_of_nonneg_left
      (defect i j) (s.clearing.scale_pos i).le
    _ ≤ _ := mul_le_of_le_one_left (by positivity) small

def repairedDrainInput (old : Fin n → PricedGroup n) : DrainTrialInput n :=
  s.drainInput none (repairOldAwards s.rawScale old) (repairOldCredit s.rawScale old) (fun _ _ => 0) []

theorem repairedDrainInput_valid {v : Fin n → Valuation} (sound : s.sound v) (ha : 0 < a) (population : 2 ≤ n)
    (small : 4*a ≤ 1 / (1024 * (n : ℝ)^2)) (cap : s.Capped) (basic : s.Basic)
    (old : Fin n → PricedGroup n) (oldSound : ∀ i, Sound v (old i)) (defect : s.OldLabelDefect old) :
    (s.repairedDrainInput old).Valid v := by
  have repair := s.normalizedOldLabelRepair ha old defect
  apply s.drainInput_valid _ sound ha population small cap basic _ _ _ _
    (repairOldAwards_sound v s.rawScale old oldSound) repair.2
    (fun i => ⟨(repair.1 i).1, (repair.1 i).2.trans (le_add_of_nonneg_right (by positivity))⟩)
  · simp
  · simp

theorem repairedDrainInput_content {B : Type} [AddCommMonoid B] (w : Content B)
    (old : Fin n → PricedGroup n) :
    (s.repairedDrainInput old).entryContent w = (∑ j, w.cells (old j)) + s.content w := by
  rw [repairedDrainInput, drainInput_entryContent, repairOldAwards_conserves]
  simp [includedIndices, content]

def forcingDrainMargin (owner center : Fin n) (p : s.Cell) (award : ForcingAward n) (i j : Fin n) : ℝ :=
  if (i ∈ award.high ↔ j ∈ award.high) then 0
  else forcingGap s.rawScale owner center (s.chart.cells p) / (2 * (n : ℝ))

def forcingDrainInput (old : Fin n → PricedGroup n) (owner center : Fin n) (p : s.Cell)
    (pieces : List (PricedGroup n)) (award : ForcingAward n) : DrainTrialInput n :=
  s.drainInput (some p) (fun j => repairOldAwards s.rawScale old j ++ award.allocated pieces j)
    (fun j => repairOldCredit s.rawScale old j + award.credits j)
    (s.forcingDrainMargin owner center p award) [award.leftover pieces]

theorem forcingDrainInput_valid {v : Fin n → Valuation} (sound : s.sound v) (ha : 0 < a) (population : 2 ≤ n)
    (small : 4*a ≤ 1 / (1024 * (n : ℝ)^2)) (cap : s.Capped) (basic : s.Basic)
    (old : Fin n → PricedGroup n) (oldSound : ∀ i, Sound v (old i)) (defect : s.OldLabelDefect old)
    (owner center : Fin n) (p : s.Cell) (pieces : List (PricedGroup n)) (award : ForcingAward n)
    (post : ForcingAwardPost v s.rawScale owner center (s.chart.cells p) (4*a) pieces award) :
    (s.forcingDrainInput old owner center p pieces award).Valid v := by
  have repair := s.normalizedOldLabelRepair ha old defect
  have both := repair.2.add post.comparison
  apply s.drainInput_valid _ sound ha population small cap basic _ _ _ _
  · intro i c hc j
    rcases List.mem_append.mp hc with hc | hc
    · exact repairOldAwards_sound v s.rawScale old oldSound i c hc j
    · exact post.awards_sound i c hc j
  · intro i j
    have pair := both i j
    dsimp only
    rw [pricedRowValue_append, pricedRowValue_append]
    simpa only [ForcingAward.chartTable, pricedRowValue, forcingDrainMargin, zero_add] using pair
  · intro i
    exact ⟨add_nonneg (repair.1 i).1 (post.credit_bounds i).1,
      add_le_add (repair.1 i).2 (post.credit_bounds i).2⟩
  · intro c hc
    rw [List.mem_singleton] at hc
    subst c
    exact post.leftover_sound
  · intro i c hc
    rw [List.mem_singleton] at hc
    subst c
    have conservation := post.conservation ℝ (byValue (v i))
    rw [cells_actual post.leftover_sound, cells_actual (sound p)] at conservation
    have portions : 0 ≤ ∑ j, (byValue (v i)).cells (award.allocated pieces j) := by
      apply Finset.sum_nonneg
      intro j _
      rw [cells_actual (post.awards_sound j)]
      exact total_nonneg v _ (post.awards_sound j) i
    have physical : total i (award.leftover pieces) ≤ total i (s.chart.cells p) := by linarith
    have capped : s.rawScale i * total i (s.chart.cells p) ≤ 4*a := by
      have eq := s.groupChart_value i [p]
      simp [groupChart, signedTotal] at eq
      rw [eq]
      exact (s.chart.numeric.scaled_le_price s.clearing.scale i p).trans (cap p)
    exact ((mul_le_mul_of_nonneg_left physical (s.rawScale_positive i).le).trans capped).trans
      (by linarith)

theorem forcingDrainInput_content {B : Type} [AddCommMonoid B] (w : Content B) {v : Fin n → Valuation}
    (old : Fin n → PricedGroup n) (owner center : Fin n) (p : s.Cell)
    (pieces : List (PricedGroup n)) (award : ForcingAward n)
    (post : ForcingAwardPost v s.rawScale owner center (s.chart.cells p) (4*a) pieces award) :
    (s.forcingDrainInput old owner center p pieces award).entryContent w = (∑ j, w.cells (old j)) + s.content w := by
  have included : s.includedIndices (some p) = Finset.univ.erase p := by
    ext q
    simp [includedIndices, ne_comm]
  have sum := Finset.sum_erase_add (s := (Finset.univ : Finset s.Cell))
    (f := fun q => w.cells (s.chart.cells q)) (Finset.mem_univ p)
  rw [forcingDrainInput, drainInput_entryContent, included]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Content.cells_append,
    Finset.sum_add_distrib, repairOldAwards_conserves]
  rw [add_assoc (∑ j, w.cells (old j)), post.conservation B w]
  rw [add_assoc (∑ j, w.cells (old j)), add_comm (w.cells (s.chart.cells p)), sum]
  rfl

end
end Cake.Cubic.Market.RecordedMarket
