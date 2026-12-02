import Cake.Cubic.DrainTrialPlan
import Cake.Cubic.ConcentrationBlocks

/-! The private-block mass used by concentration is exactly the queried
candidate chart's cached value. Summing candidates bounds their union,
even when the same group is counted in several candidates. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

private theorem sum_biUnion_le {X Y : Type*} (s : Finset X) (t : X → Finset Y)
    (w : Y → ℝ) (nonneg : ∀ y ∈ s.biUnion t, 0 ≤ w y) :
    (∑ y ∈ s.biUnion t, w y) ≤ ∑ x ∈ s, ∑ y ∈ t x, w y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.biUnion_insert] at nonneg ⊢
    rw [Finset.sum_insert hx]
    have smaller : ∑ y ∈ s.biUnion t, w y ≤ ∑ a ∈ s, ∑ y ∈ t a, w y :=
      ih (fun y mem => nonneg y (Finset.mem_union_right _ mem))
    have together : (∑ y ∈ t x ∪ s.biUnion t, w y) + ∑ y ∈ t x ∩ s.biUnion t, w y =
        (∑ y ∈ t x, w y) + ∑ y ∈ s.biUnion t, w y := Finset.sum_union_inter
    have overlap : 0 ≤ ∑ y ∈ t x ∩ s.biUnion t, w y :=
      Finset.sum_nonneg fun y mem => nonneg y (Finset.mem_union_left _ (Finset.mem_inter.mp mem).1)
    linarith

namespace DrainReserve

variable {n r : ℕ} {G : Fin n → Type*}
variable (live : ∀ h, Finset (G h)) (stock : ∀ h, G h → PricedGroup n)
  (start : ∀ h, Fin r → Start live h)

theorem candidate_contents {B : Type*} [AddCommMonoid B] (w : Content B) (h : Fin n) (j : Fin r) :
    w.cells (candidateChart live stock start h j) =
      ∑ d : Fin 16, w.cells (stock h ((order live h).get (step (start h j) d.val))) := by
  unfold candidateChart candidate
  rw [List.flatMap_def, List.map_ofFn, Content.cells_collect]
  rfl

theorem candidate_mass (scale : Fin n → ℝ) {v : Fin n → Valuation}
    (sound : ∀ h g, g ∈ live h → Sound v (stock h g)) (i h : Fin n) (j : Fin r)
    [NeZero (order live h).length] :
    pricedRowValue scale i (candidateChart live stock start h j) =
      cyclicBlockMass 16 (fun p => pricedRowValue scale i (stock h ((order live h).get p))) (start h j) := by
  have cs : Sound v (candidateChart live stock start h j) := by
    intro c hc k
    obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hc
    exact sound h g (candidate_mem live start h j hg) c hm k
  rw [pricedRowValue, ← cells_actual cs, candidate_contents, Finset.mul_sum]
  unfold cyclicBlockMass
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro d _
  have hm : (order live h).get (step (start h j) d.val) ∈ live h :=
    Finset.mem_toList.mp (List.get_mem ..)
  rw [cells_actual (sound h _ hm)]
  rfl

theorem reserved_mass_le (scale : Fin n → ℝ) {v : Fin n → Valuation}
    (sound : ∀ h g, g ∈ live h → Sound v (stock h g)) (nonnegative : ∀ i, 0 ≤ scale i)
    (fits : ∀ h, 16 ≤ (live h).card) (i h : Fin n) :
    pricedRowValue scale i (reserveChart live stock start h) ≤
      ∑ j, pricedRowValue scale i (candidateChart live stock start h j) := by
  have rv : pricedRowValue scale i (reserveChart live stock start h) =
      ∑ g ∈ reserved live start h, pricedRowValue scale i (stock h g) := by
    rw [pricedRowValue, ← cells_actual (reserved_sound live stock start sound h), reserveChart,
      cells_collectFinset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [cells_actual (sound h g (reserved_subset live start h hg))]
    rfl
  have cv (j : Fin r) : pricedRowValue scale i (candidateChart live stock start h j) =
      ∑ g ∈ (candidate live start h j).toFinset, pricedRowValue scale i (stock h g) := by
    have cs : Sound v (candidateChart live stock start h j) := by
      intro c hc k
      obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hc
      exact sound h g (candidate_mem live start h j hg) c hm k
    rw [pricedRowValue, ← cells_actual cs, candidateChart, cells_flatMap,
      ← List.sum_toFinset _ (candidate_nodup live start h j (fits h)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [cells_actual (sound h g (candidate_mem live start h j (List.mem_toFinset.mp hg)))]
    rfl
  simp_rw [rv, cv]
  apply sum_biUnion_le
  intro g hg
  exact mul_nonneg (nonnegative i) (total_nonneg v _ (sound h g (reserved_subset live start h hg)) i)

end DrainReserve

end

end Cake.Cubic
