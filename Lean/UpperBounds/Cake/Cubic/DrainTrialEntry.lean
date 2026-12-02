import Cake.Cubic.DrainGroups
import Cake.Cubic.DrainTrialPlan

/-! Enter a paid drain from a prepared Fisher market, optionally removing
one cell for the forcing menu. Every unused market cell becomes one
cleanup item, including cells of price zero. -/

namespace Cake.Cubic.Market.RecordedMarket

open Cake.Cubic NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} [NeZero n] {a : ℝ} (s : RecordedMarket n a)
variable (exclude : Option s.Cell)

def groupedIndices (i : Fin n) : Finset s.Cell :=
  (s.privateGroups i exclude).1.flatten.toFinset

def includedIndices : Finset s.Cell := Finset.univ.filter fun p => exclude ≠ some p

def cleanupIndices : Finset s.Cell :=
  s.includedIndices exclude \ Finset.univ.biUnion (s.groupedIndices exclude)

def drainInput (base : Fin n → PricedGroup n) (credit : Fin n → ℝ) (margin : Fin n → Fin n → ℝ)
    (extra : List (PricedGroup n)) : DrainTrialInput n where
  scale := s.rawScale
  u := 4*a
  groups := fun h => (s.privateGroups h exclude).1.map s.groupChart
  baseAwards := base
  baseCredit := credit
  baseMargin := margin
  baseCleanup := extra ++ (s.cleanupIndices exclude).toList.map s.chart.cells

private theorem privateGroups_order (i : Fin n) :
    (s.privateGroups i exclude).1.flatten ++ (s.privateGroups i exclude).2 =
      (usablePrivateCells s.clearing.fraction i exclude).toList :=
  excessScan_conserves .. 

theorem groupedIndices_subset (i : Fin n) :
    s.groupedIndices exclude i ⊆ usablePrivateCells s.clearing.fraction i exclude := by
  intro p hp
  apply Finset.mem_toList.mp
  have member : p ∈ (s.privateGroups i exclude).1.flatten := List.mem_toFinset.mp hp
  rw [← s.privateGroups_order exclude i]
  exact List.mem_append_left _ member

theorem groupedIndices_disjoint : Pairwise (fun i j : Fin n =>
    Disjoint (s.groupedIndices exclude i) (s.groupedIndices exclude j)) := by
  intro i j different
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have owns (k : Fin n) (hp : p ∈ s.groupedIndices exclude k) :
      s.clearing.fraction k p = 1 :=
    ((usablePrivateCells_mem _ k exclude p).mp (s.groupedIndices_subset exclude k hp)).1
  have sums : ∑ q ∈ ({i,j} : Finset (Fin n)), s.clearing.fraction q p ≤
      ∑ q, s.clearing.fraction q p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => s.clearing.nonneg q p
  rw [Finset.sum_insert (by simpa using different), Finset.sum_singleton, owns i hi,
    owns j hj, s.clearing.complete] at sums
  norm_num at sums

private theorem flatten_groupCharts (groups : List (List s.Cell)) :
    (groups.map s.groupChart).flatten = s.groupChart groups.flatten := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [groupChart, ih, List.flatMap_append]

theorem drainInput_valid {v : Fin n → Valuation} (sound : s.sound v) (ha : 0 < a) (population : 2 ≤ n)
    (small : 4*a ≤ 1 / (1024 * (n : ℝ)^2)) (cap : s.Capped) (basic : s.Basic)
    (base : Fin n → PricedGroup n) (credit : Fin n → ℝ) (margin : Fin n → Fin n → ℝ)
    (extra : List (PricedGroup n)) (baseSound : ∀ i, Sound v (base i))
    (support : Supports (fun i j => pricedRowValue s.rawScale i (base j)) credit margin)
    (creditBound : ∀ i, 0 ≤ credit i ∧ credit i ≤ 1 / (16 * (n : ℝ)) + 4*a)
    (extraSound : ∀ c ∈ extra, Sound v c) (extraBound : ∀ i c, c ∈ extra →
      pricedRowValue s.rawScale i c ≤ 2*(4*a)) :
    (s.drainInput exclude base credit margin extra).Valid v := by
  have capRaw (i : Fin n) (p : s.Cell) :
      pricedRowValue s.rawScale i (s.chart.cells p) ≤ 4*a := by
    have eq := s.groupChart_value i [p]
    simp [groupChart, signedTotal] at eq
    change s.rawScale i * total i (s.chart.cells p) ≤ _
    rw [eq]
    exact (s.chart.numeric.scaled_le_price s.clearing.scale i p).trans (cap p)
  refine ⟨population, show 0 < 4*a by positivity, small, s.rawScale_positive, ?_, ?_, ?_,
    baseSound, support, creditBound, ?_, ?_⟩
  · intro h c mem
    obtain ⟨group, _, rfl⟩ := List.mem_map.mp mem
    exact s.groupChart_sound sound group
  · intro h c mem
    obtain ⟨group, inGroups, rfl⟩ := List.mem_map.mp mem
    exact (s.privateGroups_chart_values ha population cap basic small h exclude).1 group inGroups
  · intro h
    have portfolios := (s.privateGroups_chart_values ha population cap basic small h exclude).2
    change 3 / (8 * (n : ℝ)) ≤ s.rawScale h * total h
      (((s.privateGroups h exclude).1.map s.groupChart).flatten)
    rwa [s.flatten_groupCharts]
  · intro c mem
    rcases List.mem_append.mp mem with other | left
    · exact extraSound c other
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp left
      exact sound p
  · intro i c mem
    rcases List.mem_append.mp mem with other | left
    · exact extraBound i c other
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp left
      exact (capRaw i p).trans (show 4*a ≤ 2*(4*a) by linarith)

theorem drainInput_entryContent {B : Type*} [AddCommMonoid B] (w : Content B)
    (base : Fin n → PricedGroup n) (credit : Fin n → ℝ) (margin : Fin n → Fin n → ℝ)
    (extra : List (PricedGroup n)) :
    (s.drainInput exclude base credit margin extra).entryContent w =
      ((∑ i, w.cells (base i)) + w.cells extra.flatten) +
        ∑ p ∈ s.includedIndices exclude, w.cells (s.chart.cells p) := by
  let used := Finset.univ.biUnion (s.groupedIndices exclude)
  have inside : used ⊆ s.includedIndices exclude := by
    intro p hp
    obtain ⟨i, _, hg⟩ := Finset.mem_biUnion.mp hp
    have keep := ((usablePrivateCells_mem _ i exclude p).mp (s.groupedIndices_subset exclude i hg)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, keep⟩
  have sumUsed : (∑ h, w.cells ((s.privateGroups h exclude).1.map s.groupChart).flatten) =
      ∑ p ∈ used, w.cells (s.chart.cells p) := by
    rw [Finset.sum_biUnion (fun i _ j _ diff => s.groupedIndices_disjoint exclude diff)]
    apply Finset.sum_congr rfl
    intro i _
    rw [s.flatten_groupCharts, s.groupChart_content]
    have noDup : (s.privateGroups i exclude).1.flatten.Nodup := by
      have full := (usablePrivateCells s.clearing.fraction i exclude).nodup_toList
      rw [← s.privateGroups_order exclude i] at full
      exact (List.nodup_append.mp full).1
    exact (List.sum_toFinset (fun p => w.cells (s.chart.cells p)) noDup).symm
  have sumCleanup : w.cells (((s.cleanupIndices exclude).toList.map s.chart.cells).flatten) =
      ∑ p ∈ s.cleanupIndices exclude, w.cells (s.chart.cells p) := by
    change w.cells ((s.cleanupIndices exclude).toList.flatMap s.chart.cells) = _
    exact cells_collectFinset w s.chart.cells _
  have sumAll := Finset.sum_sdiff (f := fun p => w.cells (s.chart.cells p)) inside
  simp only [DrainTrialInput.entryContent, drainInput, List.flatten_append, Content.cells_append,
    sumCleanup, sumUsed, ← add_assoc]
  change (∑ i, w.cells (base i)) + w.cells extra.flatten +
      (∑ p ∈ s.cleanupIndices exclude, w.cells (s.chart.cells p)) +
      (∑ p ∈ used, w.cells (s.chart.cells p)) = _
  change (∑ i, w.cells (base i)) + w.cells extra.flatten +
      (∑ p ∈ s.includedIndices exclude \ used, w.cells (s.chart.cells p)) +
      (∑ p ∈ used, w.cells (s.chart.cells p)) = _
  rw [add_assoc (∑ i, w.cells (base i) + w.cells extra.flatten), sumAll]

end
end Cake.Cubic.Market.RecordedMarket
