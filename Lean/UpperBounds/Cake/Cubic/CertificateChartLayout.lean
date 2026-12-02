import Cake.Cubic.CertificateChartSample
import Cake.NearCubic.Charts

/-! The synthetic offsets may be computed from the ordered list of
physical components. Actual value coordinates are located using only
cached component masses. -/
namespace Cake.Cubic

open NearCubic Set
open scoped BigOperators Classical
noncomputable section

variable {m : ℕ}

private def prior (p : Fin m) : Finset (Fin m) := Finset.univ.filter (fun q => q < p)

private theorem prior_mem {p q : Fin m} : q ∈ prior p ↔ q < p := by simp [prior]

private theorem prior_add (w : Fin m → ℝ) (p : Fin m) :
    (∑ q ∈ prior p, w q) + w p = ∑ q ∈ insert p (prior p), w q := by
  rw [Finset.sum_insert (by simp [prior]), add_comm]

private theorem next_prior {p : Fin m} (h : p.val + 1 < m) :
    prior (⟨p.val + 1, h⟩ : Fin m) = insert p (prior p) := by
  ext q
  simp only [prior_mem, Finset.mem_insert]
  change q.val < p.val + 1 ↔ q = p ∨ q.val < p.val
  constructor
  · intro l
    by_cases below : q.val < p.val
    · exact Or.inr below
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | below) <;> omega

private theorem last_prior {p : Fin m} (last : ¬p.val + 1 < m) :
    insert p (prior p) = Finset.univ := by
  ext q
  simp only [Finset.mem_insert, prior_mem, Finset.mem_univ, iff_true]
  by_cases small : q < p
  · exact Or.inr small
  · left
    apply Fin.ext
    have hq := q.isLt
    change ¬q.val < p.val at small
    omega

/-- Concatenating the physical intervals requires no oracle interaction.
Even zero-length components have valid offsets. -/
def indexedChartLayout (components : Fin m → Component) : ChartLayout (Fin m) where
  left p := (components p).left.val
  right p := (components p).right.val
  offset p := ∑ q ∈ prior p, ((components q).right.val - (components q).left.val)
  length := ∑ q, ((components q).right.val - (components q).left.val)
  componentOrder p := (components p).order
  offsetPositive p := Finset.sum_nonneg fun q _ => sub_nonneg.mpr (components q).order
  totalFits p := by
    rw [prior_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
      sub_nonneg.mpr (components q).order
  ordered p q less := by
    rw [prior_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => sub_nonneg.mpr (components a).order)
    intro a ha
    rw [Finset.mem_insert, prior_mem] at ha
    rw [prior_mem]
    rcases ha with rfl | earlier
    · exact less
    · exact earlier.trans less

private theorem prev_as_sum (C : ChartLayout (Fin m)) (v : Valuation) (p : Fin m) :
    C.previous v p = ∑ q ∈ prior p, v.mass (C.left q) (C.right q) := by
  simp [ChartLayout.previous, prior, Finset.sum_filter]

/-- Cumulative chart masses identify a component whose legal ordinary cut
can produce the desired chart value. The candidate is the largest index
whose preceding mass is at most the requested amount. -/
theorem chart_value_location (C : ChartLayout (Fin m)) (v : Valuation) {x : ℝ}
    (positive : 0 < C.total v) (lower : 0 ≤ x) (upper : x ≤ C.total v) :
    ∃ p : Fin m, C.previous v p ≤ x ∧
      x ≤ C.previous v p + v.mass (C.left p) (C.right p) := by
  have mpos : 0 < m := by
    by_contra! bad
    have eq : m = 0 := by omega
    subst m
    simp [ChartLayout.total] at positive
  let accepted : Finset (Fin m) := Finset.univ.filter fun p => C.previous v p ≤ x
  have accepted_mem (p : Fin m) : p ∈ accepted ↔ C.previous v p ≤ x := by simp [accepted]
  have first : C.previous v (⟨0, mpos⟩ : Fin m) = 0 := by
    unfold ChartLayout.previous
    apply Finset.sum_eq_zero
    intro p _
    exact if_neg (by change ¬p.val < 0; omega)
  obtain ⟨p, hp, max⟩ := Finset.exists_max_image accepted Fin.val
    ⟨⟨0, mpos⟩, (accepted_mem _).mpr (first ▸ lower)⟩
  refine ⟨p, (accepted_mem _).mp hp, ?_⟩
  by_cases next : p.val + 1 < m
  · by_contra! over
    let successor : Fin m := ⟨p.val + 1, next⟩
    have prev : C.previous v successor = C.previous v p + v.mass (C.left p) (C.right p) := by
      rw [prev_as_sum, prev_as_sum, prior_add, ← next_prior next]
    have permitted : successor ∈ accepted := (accepted_mem _).mpr (prev.symm ▸ over.le)
    have impossible : p.val + 1 ≤ p.val := max successor permitted
    omega
  · rw [prev_as_sum, prior_add, last_prior next]
    exact upper

/-- Existential form for a legal response at any prescribed chart ordinate.
The preceding theorem identifies the component from recorded values. -/
theorem legal_chart_mark_exists (C : ChartLayout (Fin m)) (v : Valuation) {x : ℝ}
    (positive : 0 < C.total v) (lower : 0 ≤ x) (upper : x ≤ C.total v) :
    ∃ (p : Fin m) (y : ℝ), y ∈ Icc (C.left p) (C.right p) ∧
      C.previous v p + v.mass (C.left p) y = x := by
  obtain ⟨p, start, stop⟩ := chart_value_location C v positive lower upper
  obtain ⟨y, bounds, amount⟩ := v.cut_exists (C.componentOrder p) (sub_nonneg.mpr start)
    (sub_le_iff_le_add.mpr (by linarith))
  exact ⟨p, y, bounds, by linarith⟩

end
end Cake.Cubic
