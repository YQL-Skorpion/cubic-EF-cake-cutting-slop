import Cake.Cubic.CompactTrialTaggedProvenance
import Cake.Cubic.CertificateArcLaw
import Cake.NearCubic.Witness

/-! Identify the two proposed parent endpoints in the actual entering
chart and account for rotation in the reference owner's value units. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {k : ℕ}

theorem TaggedSplitShape.right_length_le {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) : out.right.length ≤ C.length := by
  induction cut with
  | nil | stop | within => exact le_rfl
  | advance c cut ih => exact ih.trans (Nat.le_succ _)

theorem TaggedSplitShape.left_transport {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) (v : Fin k → Valuation) (owner : Fin k)
    {j : ℕ} {c : TaggedParentCell k} {y : UnitPoint} (h : out.left[j]? = some c)
    (lo : c.cell.interval.left.val ≤ y.val) (hi : y.val ≤ c.cell.interval.right.val) :
    ∃ old, C[j]? = some old ∧ old.parent = c.parent ∧ old.slot = c.slot ∧
      old.cell.interval.left.val ≤ y.val ∧ y.val ≤ old.cell.interval.right.val ∧
      chartPrefix (v owner) (taggedCells C) (2 * (j : ℝ) + y.val) =
      chartPrefix (v owner) (taggedCells out.left) (2 * (j : ℝ) + y.val) := by
  induction cut generalizing j c with
  | nil | stop => simp at h
  | @advance first cs out cut ih =>
    cases j with
    | zero =>
      change some first = some c at h
      cases h
      exact ⟨first, rfl, rfl, rfl, lo, hi, by
        simp only [Nat.cast_zero, mul_zero, zero_add, taggedCells, List.map_cons,
          chartPrefix_first_point _ _ _ _ lo hi]⟩
    | succ j =>
      obtain ⟨old, found, p, s, low, high, vals⟩ := ih (by simpa using h) lo hi
      refine ⟨old, by simpa using found, p, s, low, high, ?_⟩
      rw [show 2 * ((j + 1 : ℕ) : ℝ) + y.val = 2 + (2 * (j : ℝ) + y.val) by push_cast; ring]
      have nonnegative : 0 ≤ 2 * (j : ℝ) + y.val := add_nonneg (by positivity) y.property.1
      change chartPrefix (v owner) (first.cell :: taggedCells cs) (2 + _) =
        chartPrefix (v owner) (first.cell :: taggedCells out.left) (2 + _)
      rw [chartPrefix_next_slot _ _ _ _ nonnegative, chartPrefix_next_slot _ _ _ _ nonnegative]
      rw [vals]
  | within first l r cs same cutY finish mass =>
    cases j with
    | zero =>
      change some (first.leftChild l) = some c at h
      cases h
      have originalLo : first.cell.interval.left.val ≤ y.val := by simpa only [TaggedParentCell.leftChild, same] using lo
      have originalHi : y.val ≤ first.cell.interval.right.val := hi.trans (by
        change l.interval.right.val ≤ first.cell.interval.right.val
        rw [cutY, ← finish]
        exact r.interval.order)
      refine ⟨first, rfl, rfl, rfl, originalLo, originalHi, ?_⟩
      simp only [Nat.cast_zero, mul_zero, zero_add, taggedCells, List.map_cons,
        chartPrefix_first_point _ _ _ _ lo hi, chartPrefix_first_point _ _ _ _ originalLo originalHi]
      rw [show (first.leftChild l).cell.interval.left = first.cell.interval.left from same]
    | succ j =>
      change ([] : TaggedParentChart k)[j]? = some c at h
      simp at h

theorem TaggedSplitShape.right_transport {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) (v : Fin k → Valuation) (owner : Fin k)
    {j : ℕ} {c : TaggedParentCell k} {y : UnitPoint} (h : out.right[j]? = some c)
    (lo : c.cell.interval.left.val ≤ y.val) (hi : y.val ≤ c.cell.interval.right.val) :
    let ix := C.length - out.right.length + j
    ∃ old, C[ix]? = some old ∧ old.parent = c.parent ∧ old.slot = c.slot ∧
      old.cell.interval.left.val ≤ y.val ∧ y.val ≤ old.cell.interval.right.val ∧
      chartPrefix (v owner) (taggedCells C) (2 * (ix : ℝ) + y.val) =
      (byValue (v owner)).cells (taggedCells out.left) + chartPrefix (v owner) (taggedCells out.right) (2 * (j : ℝ) + y.val) := by
  induction cut generalizing j c with
  | nil => simp at h
  | stop first cs => exact ⟨c, by simpa using h, rfl, rfl, lo, hi, by simp [taggedCells]⟩
  | @advance first cs out cut ih =>
    obtain ⟨old, found, p, s, low, high, vals⟩ := ih h lo hi
    have bound := cut.right_length_le
    have slot : (first :: cs).length - out.right.length + j = (cs.length - out.right.length + j) + 1 := by
      simp only [List.length_cons]
      omega
    have coord : 2 * (((first :: cs).length - out.right.length + j : ℕ) : ℝ) + y.val =
        2 + (2 * ((cs.length - out.right.length + j : ℕ) : ℝ) + y.val) := by
      rw [slot]; push_cast; ring
    dsimp only
    refine ⟨old, by rw [slot, List.getElem?_cons_succ]; exact found, p, s, low, high, ?_⟩
    rw [coord]
    have nonnegative : 0 ≤ 2 * ((cs.length - out.right.length + j : ℕ) : ℝ) + y.val :=
      add_nonneg (by positivity) y.property.1
    change chartPrefix (v owner) (first.cell :: taggedCells cs) (2 + _) =
      (byValue (v owner)).cells (first.cell :: taggedCells out.left) + _
    rw [chartPrefix_next_slot _ _ _ _ nonnegative]
    rw [vals]
    simp [Content.cells, Content.chart, byValue, Component.value, add_assoc]
  | within first l r cs same cutY finish mass =>
    cases j with
    | zero =>
      change some (first.rightChild r) = some c at h
      cases h
      have originalLo : first.cell.interval.left.val ≤ y.val := by rw [← same]; exact l.interval.order.trans (cutY ▸ lo)
      have originalHi : y.val ≤ first.cell.interval.right.val := by rw [← finish]; exact hi
      refine ⟨first, by simp, rfl, rfl, originalLo, originalHi, ?_⟩
      simp only [List.length_cons, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add,
        taggedCells, List.map_cons, chartPrefix_first_point _ _ _ _ lo hi,
        chartPrefix_first_point _ _ _ _ originalLo originalHi]
      have bind := (v owner).mass_add l.interval.order (cutY ▸ lo)
      simpa [Content.cells, Content.chart, byValue, Component.value, TaggedParentCell.leftChild,
        TaggedParentCell.rightChild, same, cutY] using bind.symm
    | succ j =>
      have here : cs[j]? = some c := by simpa using h
      refine ⟨c, by simpa using here, rfl, rfl, lo, hi, ?_⟩
      have coord : 2 * ((j + 1 : ℕ) : ℝ) + y.val = 2 + (2 * (j : ℝ) + y.val) := by
        push_cast
        ring
      have nonnegative : 0 ≤ 2 * (j : ℝ) + y.val := add_nonneg (by positivity) y.property.1
      simp only [List.length_cons, Nat.sub_self, Nat.zero_add, coord, taggedCells, List.map_cons,
        chartPrefix_next_slot _ _ _ _ nonnegative]
      have splitValue := (v owner).mass_add l.interval.order (cutY ▸ r.interval.order)
      simp [Content.cells, Content.chart, byValue, Component.value, TaggedParentCell.leftChild,
        TaggedParentCell.rightChild, same, ← cutY, finish] at splitValue ⊢
      linarith only [splitValue]

private theorem chartPrefix_append_before (v : Valuation) (P S : PricedGroup k) {x : ℝ}
    (nonnegative : 0 ≤ x) (within : x < 2 * (P.length : ℝ)) :
    chartPrefix v (P ++ S) x = chartPrefix v P x := by
  induction P generalizing x with
  | nil => simp only [List.length_nil, Nat.cast_zero, mul_zero] at within; linarith
  | cons p ps ih =>
    rw [List.cons_append, chartPrefix, chartPrefix]
    split
    · rfl
    · rename_i large
      rw [ih (by linarith only [not_lt.mp large])]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at within
      linarith only [within]

theorem EndpointInTaggedChart.inside {C : TaggedParentChart k} {x : ℝ} {p : ParentEndpoint k}
    (h : EndpointInTaggedChart C x p) : x ∈ Set.Icc (0 : ℝ) (2 * (C.length : ℝ)) := by
  obtain ⟨j, c, y, present, rfl, _, _, _, _⟩ := h
  have b : ((j : ℝ) + 1) ≤ (C.length : ℝ) := by exact_mod_cast (List.getElem?_eq_some_iff.mp present).1
  exact ⟨add_nonneg (by positivity) y.property.1, by linarith only [b, y.property.2]⟩

theorem TaggedArcPost.second_transport {v : Fin k → Valuation} {ref : Fin k} {start length : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v ref start length C out)
    {x : ℝ} {p : ParentEndpoint k} (marked : out.second.endpoint = some (x, p))
    (offSeam : start + length ≠ total ref (taggedCells C)) :
    ∃ y, EndpointInTaggedChart C y p ∧ chartPrefix (v ref) (taggedCells C) y =
      if start + length < total ref (taggedCells C) then start + length
      else start + length - total ref (taggedCells C) := by
  let L := out.first.left
  let R := out.first.right
  have lm : total ref (taggedCells L) = start := cert.first.physical.2.2.2.1
  have len : total ref (taggedCells out.second.left) = length := cert.second.physical.2.2.2.1
  have whole : total ref (taggedCells L) + total ref (taggedCells R) = total ref (taggedCells C) :=
    cert.first.physical.2.2.2.2 ref
  have markValue := (cert.second.endpoint_correct x p marked).2.2 ref
  obtain ⟨j, c, y, present, rfl, lo, hi, oldParent, oldCoordinate⟩ := cert.second.shape.endpoint_in_chart marked
  rw [len] at markValue
  change chartPrefix (v ref) (taggedCells (R ++ L)) (2 * (j : ℝ) + y.val) = length at markValue
  unfold taggedCells at markValue
  rw [List.map_append] at markValue
  change chartPrefix (v ref) (taggedCells R ++ taggedCells L) (2 * (j : ℝ) + y.val) = length at markValue
  change (R ++ L)[j]? = some c at present
  by_cases hr : j < R.length
  · have hb : ((j : ℝ) + 1) ≤ (R.length : ℝ) := by exact_mod_cast hr
    have prior : (2 * (j : ℝ) + y.val) < 2 * ((taggedCells R).length : ℝ) := by
      simp only [taggedCells, List.length_map]
      linarith only [hb, y.property.2]
    have get : R[j]? = some c := by
      simp only [List.getElem?_append_left hr] at present
      exact present
    obtain ⟨old, slotFound, oldP, oldS, low, high, equals⟩ := cert.first.shape.right_transport v ref get lo hi
    rw [chartPrefix_append_before _ _ _ (add_nonneg (by positivity) y.property.1) prior] at markValue
    rw [cells_actual (TaggedParentChart.sound cert.first.left), lm, markValue] at equals
    have prefixBound : chartPrefix (v ref) (taggedCells R) (2 * (j : ℝ) + y.val) ≤ total ref (taggedCells R) :=
      NearCubic.Witness.prefix_le_total _ _ _ (TaggedParentChart.sound cert.first.right) _
    have before : start + length < total ref (taggedCells C) := by
      rw [markValue] at prefixBound
      exact lt_of_le_of_ne (by linarith only [whole, lm, prefixBound]) offSeam
    refine ⟨_, ⟨C.length - R.length + j, old, y, slotFound, rfl, low, high, oldParent.trans oldP.symm, ?_⟩, ?_⟩
    · rw [oldCoordinate, oldS]
    · simpa only [if_pos before] using equals
  · have hle : R.length ≤ j := Nat.le_of_not_gt hr
    have get : L[j - R.length]? = some c := by
      simp only [List.getElem?_append_right hle] at present
      exact present
    obtain ⟨old, slotFound, oldP, oldS, low, high, equals⟩ := cert.first.shape.left_transport v ref get lo hi
    have eq : 2 * (j : ℝ) + y.val = 2 * ((taggedCells R).length : ℝ) + (2 * ((j - R.length : ℕ) : ℝ) + y.val) := by
      simp only [taggedCells, List.length_map, Nat.cast_sub hle]
      ring
    rw [eq, chartPrefix_skip v ref _ _ (TaggedParentChart.sound cert.first.right) _
      (add_nonneg (by positivity) y.property.1)] at markValue
    have prefixNonneg := prefix_nonneg (v ref) (taggedCells L) (2 * ((j - R.length : ℕ) : ℝ) + y.val)
    have after : ¬ start + length < total ref (taggedCells C) := by
      linarith only [markValue, lm, whole, prefixNonneg]
    refine ⟨_, ⟨j - R.length, old, y, slotFound, rfl, low, high, oldParent.trans oldP.symm, ?_⟩, ?_⟩
    · rw [oldCoordinate, oldS]
    · rw [if_neg after, equals]
      linarith only [markValue, lm, whole]

end
end Cake.Cubic
