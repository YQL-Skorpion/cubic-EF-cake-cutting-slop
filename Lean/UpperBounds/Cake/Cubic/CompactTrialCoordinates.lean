import Cake.Cubic.CompactTrialCouponBatch

/-! Recover the original virtual-chart slot of any component of a
retained parent fragment. Its physical coordinate stays unchanged. -/

namespace Cake.NearCubic.Physical

theorem Split.right_length_le {O L R : List Component} (cut : Split O L R) : R.length ≤ O.length := by
  induction cut with
  | start => exact le_rfl
  | head c cut ih => exact ih.trans (Nat.le_succ _)
  | inside => exact le_rfl

theorem Split.prefix_ancestor {O L R : List Component} (cut : Split O L R)
    {j : ℕ} {c : Component} (h : L[j]? = some c) :
    ∃ p, O[j]? = some p ∧ p.left.val ≤ c.left.val ∧ c.right.val ≤ p.right.val := by
  induction cut generalizing j c with
  | start => simp at h
  | @head p O L R cut ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst c
      exact ⟨p, rfl, le_rfl, le_rfl⟩
    | succ j =>
      have h' : L[j]? = some c := by simpa only [List.getElem?_cons_succ] using h
      obtain ⟨parent, hp, hl, hr⟩ := ih h'
      exact ⟨parent, by simpa only [List.getElem?_cons_succ] using hp, hl, hr⟩
  | inside p y hL hR tail =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst c
      exact ⟨p, rfl, le_rfl, hR⟩
    | succ j => simp at h

theorem Split.suffix_ancestor {O L R : List Component} (cut : Split O L R)
    {j : ℕ} {c : Component} (h : R[j]? = some c) :
    ∃ p, O[O.length - R.length + j]? = some p ∧
      p.left.val ≤ c.left.val ∧ c.right.val ≤ p.right.val := by
  induction cut generalizing j c with
  | start O => exact ⟨c, by simpa only [Nat.sub_self, Nat.zero_add] using h, le_rfl, le_rfl⟩
  | @head p O L R cut ih =>
    obtain ⟨parent, present, lower, upper⟩ := ih h
    refine ⟨parent, ?_, lower, upper⟩
    have short := cut.right_length_le
    have atIndex : (p :: O).length - R.length + j = (O.length - R.length + j) + 1 := by
      simp only [List.length_cons]
      omega
    rw [atIndex, List.getElem?_cons_succ]
    exact present
  | inside p y hL hR tail =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst c
      exact ⟨p, by simp, hL, le_rfl⟩
    | succ j =>
      have present : tail[j]? = some c := by simpa only [List.getElem?_cons_succ] using h
      exact ⟨c, by simpa using present, le_rfl, le_rfl⟩

end Cake.NearCubic.Physical

namespace Cake.Cubic

open NearCubic NearCubic.Physical

variable {k : ℕ}

def CompactParentFragment.originalSlot (f : CompactParentFragment k) (j : ℕ) : ℕ :=
  match f.portion with
  | .whole | .prefix => j
  | .suffix => f.original.length - f.piece.length + j

theorem CompactCouponBatchPost.fragment_ancestor {v : Fin k → Cake.NearCubic.Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments)
    {j : ℕ} {c : Component} (hc : (f.piece.map Cell.interval)[j]? = some c) :
    f.original ∈ stock ∧ ∃ p, (f.original.map Cell.interval)[f.originalSlot j]? = some p ∧
      p.left.val ≤ c.left.val ∧ c.right.val ≤ p.right.val := by
  rw [CompactCouponBatch.parentFragments, List.mem_append] at hf
  rcases hf with fromEnds | whole
  · obtain ⟨pair, belongs, selects⟩ := List.mem_flatMap.mp fromEnds
    obtain ⟨head, tail, _, first, last, _, _⟩ := cert.provenance pair belongs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selects
    rcases selects with same | same
    · subst f
      exact ⟨head, first.prefix_ancestor hc⟩
    · subst f
      exact ⟨tail, by simpa only [CompactParentFragment.originalSlot, List.length_map] using last.suffix_ancestor hc⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp whole
    exact ⟨cert.remaining g hg, c, hc, le_rfl, le_rfl⟩

end Cake.Cubic
