import Cake.Cubic.SplitTrialGrid

/-! Turn retained prefix discrepancies into signed discrepancies of the
actual disjoint forcing pieces. The rightmost unselected remainder is
excluded before passing the pieces to the centered menu. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {n : ℕ}

def rawSigned (owner center : Fin n) (ownerScale centerScale : ℝ) (r : Fin n → ℝ) : ℝ :=
  ownerScale * r owner - centerScale * r center

theorem rawSigned_sub (owner center : Fin n) (ownerScale centerScale : ℝ)
    (a b : Fin n → ℝ) :
    rawSigned owner center ownerScale centerScale (a - b) =
      rawSigned owner center ownerScale centerScale a - rawSigned owner center ownerScale centerScale b := by
  simp only [rawSigned, Pi.sub_apply]
  ring

def successiveScores (last : ℝ) : List ℝ → List ℝ
  | [] => [last]
  | x :: xs => (last - x) :: successiveScores x xs

theorem map_successiveMasses (owner center : Fin n) (s t : ℝ)
    (last : Fin n → ℝ) (marks : List (RecordedPrefix n)) :
    (successiveMasses last marks).map (rawSigned owner center s t) =
      successiveScores (rawSigned owner center s t last)
        (marks.map fun m => rawSigned owner center s t m.2) := by
  induction marks generalizing last with
  | nil => rfl
  | cons x xs ih =>
    simp only [successiveMasses, successiveScores, List.map_cons, rawSigned_sub, ih]

def forwardScores (first : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => (x - first) :: forwardScores x xs

theorem forwardScores_append (first : ℝ) (xs ys : List ℝ) :
    forwardScores first (xs ++ ys) =
      forwardScores first xs ++ forwardScores (terminalAfter first xs) ys := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, forwardScores, terminalAfter, ih]

theorem successiveScores_reverse (last : ℝ) (xs : List ℝ) :
    successiveScores last xs.reverse =
      (last - terminalAfter 0 xs) :: (forwardScores 0 xs).reverse := by
  induction xs using List.reverseRecOn generalizing last with
  | nil => simp [successiveScores, terminalAfter, forwardScores]
  | append_singleton xs x ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      terminalAfter_append, terminalAfter, successiveScores, ih x, forwardScores_append, forwardScores]

theorem forwardScores_lower {e start : ℝ} {xs : List ℝ}
    (lower : stepChain (fun x y => e ≤ y - x) start xs) :
    ∀ z ∈ forwardScores start xs, e ≤ z := by
  induction xs generalizing start with
  | nil => simp [forwardScores]
  | cons x xs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with here | rest
    · exact here ▸ lower.1
    · exact ih lower.2 z rest

theorem scores_retained (v : Fin n → Valuation) (C : List (Cell n)) (owner center : Fin n)
    (s t : ℝ) (asc : List ForcingMark) (marks : List (RecordedPrefix n))
    (pricing : RetainedPricing v C (asc.reverse.map ForcingMark.coordinate) marks)
    (known : ∀ m ∈ asc, m.Actual v owner center C) :
    (marks.map fun x => rawSigned owner center s t x.2) = (asc.map (signedPrefix s t)).reverse := by
  let scoreCoord := fun x : ℝ => s * chartPrefix (v owner) C x - t * chartPrefix (v center) C x
  calc
    (marks.map fun x => rawSigned owner center s t x.2) =
        marks.map fun x => scoreCoord x.1 := by
      apply List.map_congr_left
      intro m hm
      have h := pricing.values m hm
      simp [rawSigned, scoreCoord, h owner, h center]
    _ = (marks.map Prod.fst).map scoreCoord := by simp only [List.map_map, Function.comp_def]
    _ = (asc.map (signedPrefix s t)).reverse := by
      rw [pricing.coordinates, List.map_map, ← List.map_reverse]
      apply List.map_congr_left
      intro m hm
      have h := known m (List.mem_reverse.mp hm)
      simp [scoreCoord, signedPrefix, h.1, h.2]

theorem physical_slices_forcing (v : Fin n → Valuation) (C : List (Cell n)) (owner center : Fin n)
    (s t e : ℝ) (asc : List ForcingMark) (marks : List (RecordedPrefix n))
    (pieces : List (List (Cell n)))
    (pricing : RetainedPricing v C (asc.reverse.map ForcingMark.coordinate) marks)
    (sliced : SlicedPrefixes v C marks pieces)
    (known : ∀ m ∈ asc, m.Actual v owner center C)
    (lower : stepChain (fun a b => e ≤ signedPrefix s t b - signedPrefix s t a)
      startForcingMark asc) :
    ∀ B ∈ pieces.tail, e ≤ rawSigned owner center s t (fun i => total i B) := by
  have hscores := scores_retained v C owner center s t asc marks pricing known
  have hphysical := congrArg (List.map (rawSigned owner center s t)) sliced.masses
  rw [map_successiveMasses, hscores, successiveScores_reverse] at hphysical
  have htail := congrArg List.tail hphysical
  simp only [List.map_map, List.tail_cons, ← List.map_tail, Function.comp_def] at htail
  have hstep := (stepChain_map (signedPrefix s t) (fun (a b : ℝ) => e ≤ b - a)
    startForcingMark asc).mp lower
  have hzero : signedPrefix s t startForcingMark = 0 := by simp [signedPrefix, startForcingMark]
  intro B hB
  have hmem : rawSigned owner center s t (fun i => total i B) ∈
      pieces.tail.map (fun x => rawSigned owner center s t (fun i => total i x)) :=
    List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [htail, List.mem_reverse] at hmem
  exact forwardScores_lower (by rwa [hzero] at hstep) _ hmem

private theorem content_flatten_stock {A : Type} [AddCommMonoid A] (w : Content A)
    (pieces : List (List (Cell n))) :
    w.cells pieces.flatten = (pieces.map w.cells).sum := by
  induction pieces with
  | nil => rfl
  | cons B rest ih =>
    simp [List.flatten_cons, Content.cells_append, ih]

private theorem le_sum_of_mem_nonnegative {L : List ℝ} {x : ℝ} (hx : x ∈ L)
    (hn : ∀ y ∈ L, 0 ≤ y) : x ≤ L.sum := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | inTail
    · exact le_add_of_nonneg_right (List.sum_nonneg fun y hy => hn y (List.mem_cons_of_mem _ hy))
    · exact (ih inTail fun y hy => hn y (List.mem_cons_of_mem _ hy)).trans
        (le_add_of_nonneg_left (hn a (by simp)))

theorem slicedPrefix_has_smaller_rows (v : Fin n → Valuation) (C : List (Cell n))
    (ledger : Sound v C) (marks : List (RecordedPrefix n)) (pieces : List (List (Cell n)))
    (sliced : SlicedPrefixes v C marks pieces) (B : List (Cell n)) (hB : B ∈ pieces) (i : Fin n) :
    total i B ≤ total i C := by
  let w := byValue (v i)
  have heq := sliced.conserves ℝ w
  rw [content_flatten_stock] at heq
  have hn : ∀ y ∈ pieces.map w.cells, 0 ≤ y := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    rw [cells_actual (sliced.sound d hd)]
    exact total_nonneg v d (sliced.sound d hd) i
  have h := le_sum_of_mem_nonnegative (List.mem_map.mpr ⟨B, hB, rfl⟩) hn
  rw [heq, cells_actual (sliced.sound B hB) i, cells_actual ledger i] at h
  exact h

end
end Cake.Cubic
