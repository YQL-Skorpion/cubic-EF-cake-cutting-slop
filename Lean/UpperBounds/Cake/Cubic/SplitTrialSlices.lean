import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.RecordedCut
import Cake.Cubic.MarketPhysicalEpoch

/-! Reprice a list of retained forcing-scan endpoints, then turn the
recorded prefixes into disjoint physical pieces without further queries.
Peeling off the rightmost boundary first keeps the physical coordinates of
all earlier boundaries unchanged. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {n : ℕ}

/-- A chart coordinate and the measured vector of prefix values there. -/
abbrev RecordedPrefix (n : ℕ) := ℝ × (Fin n → ℝ)

def prefixActual (v : Fin n → Valuation) (C : List (Cell n)) (x : RecordedPrefix n) : Prop :=
  ∀ i, x.2 i = chartPrefix (v i) C x.1

def priceRetainedPrefixes (C : List (Cell n)) :
    List ℝ → Dialogue (Fin n) (List (RecordedPrefix n))
  | [] => .ret []
  | x :: xs => (Dialogue.gather n fun i => readPrefix i C x).bind fun y =>
      (priceRetainedPrefixes C xs).bind fun ys => .ret ((x, y) :: ys)

structure RetainedPricing (v : Fin n → Valuation) (C : List (Cell n))
    (marks : List ℝ) (actual : List (RecordedPrefix n)) : Prop where
  coordinates : actual.map Prod.fst = marks
  values : ∀ x ∈ actual, prefixActual v C x

theorem priceRetainedPrefixes_checked (v : Fin n → Valuation) (C : List (Cell n))
    (ledger : Sound v C) (marks : List ℝ) :
    Dialogue.Checked v (RetainedPricing v C marks) (marks.length * n)
      (priceRetainedPrefixes C marks) := by
  induction marks with
  | nil => exact .ret ⟨rfl, by simp⟩
  | cons x xs ih =>
    have first := Dialogue.gather_checked v n 1 _ _ fun i => readPrefix_checked v i C ledger x
    rw [Nat.mul_one] at first
    simp only [priceRetainedPrefixes, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * n)]
    apply first.bind (n := xs.length * n)
    intro y hy
    simpa only [Nat.add_zero] using ih.bind (n := 0)
      (p' := RetainedPricing v C (x :: xs)) (fun ys => .ret ((x, y) :: ys)) (by
        intro ys result
        exact .ret ⟨by simp [result.coordinates], fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy
          · exact result.values _ hz⟩)

/-- A descending list of prefix coordinates gives the rightmost leftover
first. The remaining output pieces are ordered from right to left. -/
def sliceRetained (C : List (Cell n)) : List (RecordedPrefix n) → List (List (Cell n))
  | [] => [C]
  | x :: xs =>
    let split := recordedCut C x.1 x.2
    split.2 :: sliceRetained split.1 xs

def successiveMasses (last : Fin n → ℝ) :
    List (RecordedPrefix n) → List (Fin n → ℝ)
  | [] => [last]
  | x :: xs => (last - x.2) :: successiveMasses x.2 xs

structure SlicedPrefixes (v : Fin n → Valuation) (C : List (Cell n))
    (marks : List (RecordedPrefix n)) (pieces : List (List (Cell n))) : Prop where
  sound : ∀ B ∈ pieces, Sound v B
  masses : pieces.map (fun B i => total i B) = successiveMasses (fun i => total i C) marks
  conserves : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells pieces.flatten = w.cells C

/-- Every marked endpoint must be weakly earlier than the preceding one.
No positivity or common-support condition is imposed on the row values. -/
theorem sliceRetained_checked (v : Fin n → Valuation) (C : List (Cell n)) (ledger : Sound v C)
    (marks : List (RecordedPrefix n))
    (order : marks.Pairwise fun x y => y.1 ≤ x.1)
    (filled : ∀ x ∈ marks, prefixActual v C x) :
    SlicedPrefixes v C marks (sliceRetained C marks) := by
  induction marks generalizing C with
  | nil =>
    exact ⟨by simpa [sliceRetained] using ledger, rfl, by simp [sliceRetained]⟩
  | cons x xs ih =>
    let r := recordedCut C x.1 x.2
    have first : Boundary v C x.1 r := recordedCut_boundary v C ledger x.1 x.2 (filled x (by simp))
    have actualLeft : ∀ y ∈ xs, prefixActual v r.1 y := by
      intro y hy i
      have less := (List.pairwise_cons.mp order).1 y hy
      have reads := filled y (List.mem_cons_of_mem _ hy) i
      rw [reads]
      exact (recordedCut_earlier (v i) C x.2 less).symm
    have rest := ih r.1 first.1 (List.pairwise_cons.mp order).2 actualLeft
    have left : (fun i => total i r.1) = x.2 := funext fun i =>
      (first.2.2.2 i).1.trans (filled x (by simp) i).symm
    have right : (fun i => total i r.2) = (fun i => total i C) - x.2 := by
      funext i
      have e := (first.2.2.2 i).2
      change total i r.2 = total i C - x.2 i
      rw [← congr_fun left i]
      linarith only [e]
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      change B ∈ r.2 :: sliceRetained r.1 xs at hB
      rcases List.mem_cons.mp hB with rfl | h
      · exact first.2.1
      · exact rest.sound B h
    · change (fun i => total i r.2) :: _ = _
      rw [right, rest.masses, left]
      rfl
    · intro A _ w
      change w.cells (r.2 ++ (sliceRetained r.1 xs).flatten) = w.cells C
      rw [Content.cells_append, rest.conserves A w, add_comm]
      exact first.conserves w

theorem sliceRetained_length (C : List (Cell n)) (marks : List (RecordedPrefix n)) :
    (sliceRetained C marks).length = marks.length + 1 := by
  induction marks generalizing C with
  | nil => rfl
  | cons x xs ih => simp [sliceRetained, ih]

/-- Reprice the selected coordinates once and return all disjoint slices.
There are no cutter queries in this final repricing phase. -/
def repriceSlices (C : List (Cell n)) (marks : List ℝ) : Dialogue (Fin n) (List (List (Cell n))) :=
  (priceRetainedPrefixes C marks).bind fun actual => .ret (sliceRetained C actual)

theorem repriceSlices_checked (v : Fin n → Valuation) (C : List (Cell n))
    (ledger : Sound v C) (marks : List ℝ) (order : marks.Pairwise (fun x y => y ≤ x)) :
    Dialogue.Checked v
      (fun pieces => ∃ actual : List (RecordedPrefix n),
        RetainedPricing v C marks actual ∧ SlicedPrefixes v C actual pieces ∧
        pieces.length = marks.length + 1)
      (marks.length * n) (repriceSlices C marks) := by
  unfold repriceSlices
  simpa only [Nat.add_zero] using (priceRetainedPrefixes_checked v C ledger marks).bind _ (n := 0)
    (fun actual priced => by
      apply Dialogue.Checked.ret
      have desc : actual.Pairwise fun x y => y.1 ≤ x.1 := by
        rw [← priced.coordinates, List.pairwise_map] at order
        exact order
      have len : actual.length = marks.length := by
        rw [← priced.coordinates, List.length_map]
      exact ⟨actual, priced, sliceRetained_checked v C ledger actual desc priced.values,
        by rw [sliceRetained_length, len]⟩)

end
end Cake.Cubic
