import Cake.Cubic.CompactTrialTaggedSplit

/-! Initialize tracked charts from the accepted coupon residue and its
already priced parent intervals. No new questions are needed. -/

namespace Cake.NearCubic.Physical

theorem Split.prefix_left {O L R : List Component} (cut : Split O L R)
    {j : ℕ} {c : Component} (h : L[j]? = some c) :
    ∃ p, O[j]? = some p ∧ p.left = c.left ∧ c.right.val ≤ p.right.val := by
  induction cut generalizing j c with
  | start => simp at h
  | @head p O L R cut ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst c
      exact ⟨p, rfl, rfl, le_rfl⟩
    | succ j =>
      have h' : L[j]? = some c := by simpa only [List.getElem?_cons_succ] using h
      obtain ⟨parent, hp, hl, hr⟩ := ih h'
      exact ⟨parent, by simpa only [List.getElem?_cons_succ] using hp, hl, hr⟩
  | inside p y hL hR tail =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst c
      exact ⟨p, rfl, rfl, hR⟩
    | succ j => simp at h

theorem Split.suffix_right {O L R : List Component} (cut : Split O L R)
    {j : ℕ} {c : Component} (h : R[j]? = some c) :
    ∃ p, O[O.length - R.length + j]? = some p ∧
      p.left.val ≤ c.left.val ∧ c.right = p.right := by
  induction cut generalizing j c with
  | start O => exact ⟨c, by simpa only [Nat.sub_self, Nat.zero_add] using h, le_rfl, rfl⟩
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
      exact ⟨p, by simp, hL, rfl⟩
    | succ j =>
      have present : tail[j]? = some c := by simpa only [List.getElem?_cons_succ] using h
      exact ⟨c, by simpa using present, le_rfl, rfl⟩

end Cake.NearCubic.Physical

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {k : ℕ}

def CompactParentFragment.tagged (f : CompactParentFragment k) : TaggedParentChart k :=
  f.piece.mapIdx fun j c =>
    let old := (tagWholeParent f.original)[f.originalSlot j]?.getD ⟨c, f.original, 0, fun _ => 0⟩
    match f.portion with
    | .whole | .prefix => old.leftChild c
    | .suffix => old.rightChild c

@[simp] theorem CompactParentFragment.tagged_cells (f : CompactParentFragment k) :
    taggedCells f.tagged = f.piece := by
  rcases f with ⟨parent, chart, portion⟩
  cases portion <;> apply List.ext_getElem <;>
    simp [tagged, taggedCells, TaggedParentCell.leftChild, TaggedParentCell.rightChild]

private theorem CompactCouponBatchPost.fragment_trim {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments)
    {j : ℕ} {c : Component} (hc : (f.piece.map Cell.interval)[j]? = some c) :
    ∃ p, (f.original.map Cell.interval)[f.originalSlot j]? = some p ∧
      match f.portion with
      | .whole | .prefix => c.left = p.left ∧ c.right.val ≤ p.right.val
      | .suffix => p.left.val ≤ c.left.val ∧ c.right = p.right := by
  rw [CompactCouponBatch.parentFragments, List.mem_append] at hf
  rcases hf with ends | whole
  · obtain ⟨pair, belongs, selects⟩ := List.mem_flatMap.mp ends
    obtain ⟨_, _, _, first, last, _, _⟩ := cert.provenance pair belongs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selects
    rcases selects with same | same
    · subst f
      obtain ⟨p, hp, left, right⟩ := first.prefix_left hc
      exact ⟨p, hp, left.symm, right⟩
    · subst f
      simpa only [CompactParentFragment.originalSlot, List.length_map] using last.suffix_right hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp whole
    exact ⟨c, hc, rfl, le_rfl⟩

theorem CompactCouponBatchPost.tagged_fragment_checked {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) (f : CompactParentFragment k) (hf : f ∈ out.parentFragments) :
    f.tagged.Correct v := by
  intro repeated mem
  rw [CompactParentFragment.tagged, List.mem_mapIdx] at mem
  obtain ⟨j, fits, rfl⟩ := mem
  let c := f.piece[j]
  have hc : (f.piece.map Cell.interval)[j]? = some c.interval := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem fits, Option.map_some, c]
  have present := (cert.fragment_ancestor hf hc).1
  obtain ⟨p, hp, geometry⟩ := cert.fragment_trim hf hc
  have originalOk := tagWholeParent_checked v f.original (ledger f.original present)
  have onResidue : c ∈ out.residue := by
    rw [← out.parentFragments_eq]
    exact List.mem_flatten.mpr ⟨f.piece, List.mem_map.mpr ⟨f, hf, rfl⟩, List.getElem_mem fits⟩
  have entry : ((tagWholeParent f.original)[f.originalSlot j]?).map (fun tag => tag.cell.interval) = some p := by
    have projected := congrArg (fun l : List (Cell k) => (l.map Cell.interval)[f.originalSlot j]?)
      (taggedCells_tagWholeParent f.original)
    rw [hp] at projected
    simpa only [taggedCells, List.map_map, List.getElem?_map, Function.comp_def] using projected
  generalize picked : (tagWholeParent f.original)[f.originalSlot j]? = old at entry ⊢
  cases old with
  | none => simp at entry
  | some old =>
    simp only [Option.map_some, Option.some.injEq] at entry
    have known := originalOk old (List.mem_of_getElem? picked)
    have correct (i : Fin k) := cert.residue_sound c onResidue i
    cases side : f.portion with
    | whole | «prefix» =>
      simp only [side, Option.getD_some] at geometry ⊢
      exact TaggedParentCell.leftChild_correct known correct (geometry.1.trans (congrArg Component.left entry).symm)
        (geometry.2.trans_eq (congrArg (fun d : Component => d.right.val) entry).symm)
    | suffix =>
      simp only [side, Option.getD_some] at geometry ⊢
      exact TaggedParentCell.rightChild_correct known correct
        (le_of_eq_of_le (congrArg (fun d : Component => d.left.val) entry) geometry.1)
        (geometry.2.trans (congrArg Component.right entry).symm)

def CompactCouponBatch.taggedResidue (out : CompactCouponBatch k) : TaggedParentChart k :=
  (out.parentFragments.map CompactParentFragment.tagged).flatten

theorem CompactCouponBatch.taggedResidue_cells (out : CompactCouponBatch k) :
    taggedCells out.taggedResidue = out.residue := by
  rw [← out.parentFragments_eq]
  have transport (ls : List (CompactParentFragment k)) :
      taggedCells (ls.map CompactParentFragment.tagged).flatten =
        (ls.map CompactParentFragment.piece).flatten := by
    induction ls with
    | nil => rfl
    | cons f ls ih =>
      simp only [List.map_cons, List.flatten_cons, taggedCells, List.map_append] at ih ⊢
      rw [ih]
      exact congrArg (fun l => l ++ (ls.map CompactParentFragment.piece).flatten) f.tagged_cells
  exact transport _

theorem CompactCouponBatchPost.taggedResidue_checked {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) :
    out.taggedResidue.Correct v := by
  intro c hc
  obtain ⟨l, belongs, here⟩ := List.mem_flatten.mp hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp belongs
  exact cert.tagged_fragment_checked ledger f hf c here

end
end Cake.Cubic
