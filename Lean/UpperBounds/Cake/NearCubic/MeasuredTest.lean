import Cake.NearCubic.GroupBuilder

/-! Measured class tests and the reconstructed proposal agree in every positive
row. Equality of the point counts on finite charts implies equality of their
values for all finite atomless valuations. -/
namespace Cake.NearCubic.Physical
noncomputable section
open Classical Finset Spatial
open scoped BigOperators
variable {n d : ℕ}

theorem same_points_value (C D : List (Cell n)) (same : ∀ x, (atPoint x).cells C = (atPoint x).cells D)
    (v : Valuation) : (byValue v).cells C = (byValue v).cells D := by
  let marks := Spatial.boundaries C ++ Spatial.boundaries D
  let line : Spatial.Mesh Unit 0 1 := .tile () (by norm_num) (.nil 1)
  let grid := line.withEndpoints marks
  have contains (E : List (Cell n)) (a : Cell n) (mem : a∈E) :
      a.interval.left.val ∈ Spatial.boundaries E ∧ a.interval.right.val ∈ Spatial.boundaries E :=
    ⟨List.mem_flatMap.mpr ⟨a,mem,by simp⟩,List.mem_flatMap.mpr ⟨a,mem,by simp⟩⟩
  have Cok (a) (ha : a∈C) := contains C a ha
  have Dok (a) (ha : a∈D) := contains D a ha
  rw [←Spatial.chart_weight grid (line.endpoints_aligned marks) C
      (fun a h => ⟨List.mem_append_left _ (Cok a h).1,List.mem_append_left _ (Cok a h).2⟩) v,
    ←Spatial.chart_weight grid (line.endpoints_aligned marks) D
      (fun a h => ⟨List.mem_append_right _ (Dok a h).1,List.mem_append_right _ (Dok a h).2⟩) v]
  have eq : (fun t : Tagged Unit => ((atPoint t.2.1).cells C:ℝ)) = fun t => ((atPoint t.2.1).cells D:ℝ) :=
    funext (fun t => congrArg Nat.cast (same t.2.1))
  rw [eq]

private theorem holds_on_atom (old part : Component) {p : ℝ}
    (here : old.left.val ≤ p ∧ p < old.right.val)
    (clearedL : ¬interior old part.left) (clearedR : ¬interior old part.right) :
    (part.left.val ≤ old.left.val ∧ old.left.val < part.right.val) ↔
      part.left.val ≤ p ∧ p < part.right.val := by
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨lo.trans here.1,lt_of_not_ge ?_⟩
    exact fun h => clearedR ⟨hi,h.trans_lt here.2⟩
  · rintro ⟨lo,hi⟩
    refine ⟨le_of_not_gt (fun h => clearedL ⟨h,lo.trans_lt here.2⟩),here.1.trans_lt hi⟩

def mask (test : List (Cell n)) (c : Cell n) : Bool := decide (0 < (atPoint c.interval.left.val).cells test)

def selected {q : ℕ} (D : Fin q → Cell n) (test : List (Cell n)) : List (Cell n) :=
  (List.ofFn (fun j => if mask test (D j) then [D j] else [])).flatten

theorem selected_cells {A : Type*} [AddCommMonoid A] {q : ℕ} (D : Fin q → Cell n)
    (test : List (Cell n)) (w : Content A) : w.cells (selected D test) =
      ∑ a, if mask test (D a) then w.cells [D a] else 0 := by
  rw [selected,w.cells_collect]; apply sum_congr rfl; intro a _
  cases h : mask test (D a) <;> simp [h]

/-- A retained singleton test is a union of reconstructed atoms. -/
theorem select_test (D : Fin d → Cell n) (marks : List UnitPoint) (read : Fin marks.length → Fin n → ℝ)
    (test : List (Cell n)) (single : test.length ≤ 1)
    (marked : ∀ s ∈ test, s.interval.left∈marks ∧ s.interval.right∈marks)
    (subset : ∀ x, (atPoint x).cells test ≤ ∑ a, (atPoint x).cells [D a])
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1)
    (x : ℝ) : (atPoint x).cells (selected (expanded D marks read) test) = (atPoint x).cells test := by
  let E := expanded D marks read
  rw [selected_cells]
  have cover := expanded_content (atPoint x) D marks read
  have term (a : Fin (addressCount D marks)) :
      (if mask test (E a) then (atPoint x).cells [E a] else 0) =
      (if 0 < (atPoint x).cells test then (atPoint x).cells [E a] else 0) := by
    by_cases here : (E a).interval.left.val ≤ x ∧ x < (E a).interval.right.val
    · have equal : (mask test (E a) = true) ↔ 0<(atPoint x).cells test := by
        cases test with
        | nil => simp [mask]
        | cons u rest =>
          have empty : rest=[] := by simpa using single
          subst rest
          have mem := fragments_inside marks (D (locateAtom D marks a).1).interval
            (getPiece D marks (locateAtom D marks a)) (List.get_mem ..)
          have hm := marked u (by simp)
          have same := holds_on_atom (E a).interval u.interval here (mem.2.2.2.2 _ hm.1) (mem.2.2.2.2 _ hm.2)
          simp only [mask,Content.cells,Content.chart,atPoint,List.map_cons,List.map_nil,List.sum_cons,
            List.sum_nil,add_zero,decide_eq_true_eq]
          by_cases atL : u.interval.left.val ≤ (E a).interval.left.val ∧ (E a).interval.left.val < u.interval.right.val
          · simp [atL,same.mp atL]
          · have noX : ¬(u.interval.left.val ≤ x ∧ x < u.interval.right.val) := fun h => atL (same.mpr h)
            rw [if_neg atL,if_neg noX]
      by_cases h : 0<(atPoint x).cells test
      · simp [h,equal.mpr h]
      · have no : mask test (E a) = false := Bool.eq_false_iff.mpr (fun h' => h (equal.mp h'))
        simp [h,no]
    · have zero : (atPoint x).cells [E a] = 0 := by simp [Content.cells,Content.chart,atPoint,here]
      simp [zero]
  change (∑ a, if mask test (E a) then (atPoint x).cells [E a] else 0) = _
  simp_rw [term]
  by_cases h : 0 < (atPoint x).cells test
  · simp only [if_pos h]
    exact cover.trans (by have := subset x; have := disjoint x; omega)
  · simp [h, Nat.eq_zero_of_not_pos h]

/-- The cached numerical row sees exactly its earlier chart-test reading. -/
theorem measured_mask (D : Fin d → Cell n) (marks : List UnitPoint) (read : Fin marks.length → Fin n → ℝ)
    (v : Fin n → Valuation) (sound : ∀ a, Sound v [expanded D marks read a]) (test : List (Cell n))
    (old : Sound v test) (single : test.length ≤ 1)
    (marked : ∀ s ∈ test, s.interval.left∈marks ∧ s.interval.right∈marks)
    (subset : ∀ x, (atPoint x).cells test ≤ ∑ a, (atPoint x).cells [D a])
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1) (i : Fin n) :
    (∑ a, (expanded D marks read a).mass i * (if mask test (expanded D marks read a) then (1:ℝ) else 0)) =
      total i test := by
  let E := expanded D marks read
  have same := same_points_value (selected E test) test (select_test D marks read test single marked subset disjoint) (v i)
  rw [selected_cells,cells_actual old i] at same
  refine Eq.trans ?_ same
  apply sum_congr rfl; intro a _
  have observed := cells_actual (sound a) i
  change (byValue (v i)).cells [E a] = total i [E a] at observed
  cases hit : mask test (E a) <;> simp [E] at hit ⊢ <;> simp [hit,observed,total,E]

end
end Cake.NearCubic.Physical
