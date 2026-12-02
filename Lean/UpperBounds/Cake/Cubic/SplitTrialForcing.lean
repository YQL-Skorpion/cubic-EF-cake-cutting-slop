import Cake.Cubic.SplitTrialPieces

/-! The deterministic disagreement-cell scan as an ordinary-query
dialogue. Only the retained forcing boundaries are read in every row. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {n : ℕ}

def forcingGap (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n)) : ℝ :=
  (scale owner * total owner C - scale center * total center C) / (4 * (n : ℝ))

def forcingStep (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n)) : ℝ :=
  forcingGap scale owner center C / scale owner

def selectedForcingMarks (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n))
    (grid : Fin (scanMarks (total owner C) (forcingStep scale owner center C)) → ℝ × ℝ) :
    List ForcingMark :=
  (forcingEnds (signedPrefix (scale owner) (scale center)) (forcingGap scale owner center C)
    startForcingMark (forcingMarks owner center C (forcingStep scale owner center C) grid)).take n

def forcingPiecesDialogue (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n)) :
    Dialogue (Fin n) (List (List (Cell n))) :=
  let step := forcingStep scale owner center C
  (scanGrid owner center C (scanTargets (total owner C) step)).bind fun grid =>
    repriceSlices C ((selectedForcingMarks scale owner center C grid).reverse.map ForcingMark.coordinate)

def forcingQueryCharge (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n)) : ℕ :=
  scanMarks (total owner C) (forcingStep scale owner center C) * 2 + n * n

structure ForcingPiecesPost (v : Fin n → Valuation) (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (u : ℝ) (pieces : List (List (Cell n))) : Prop where
  count : pieces.length = n + 1
  sound : ∀ B ∈ pieces, Sound v B
  signed : ∀ B ∈ pieces.tail, forcingGap scale owner center C ≤
    scale owner * total owner B - scale center * total center B
  small : ∀ i B, B ∈ pieces → 0 ≤ scale i * total i B ∧ scale i * total i B ≤ u
  conserves : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells pieces.flatten = w.cells C

/-- The tail supplies one disjoint forcing piece for each agent.
The head is still-unallocated material of the original cell. -/
theorem forcingPiecesDialogue_checked (v : Fin n → Valuation) (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (ledger : Sound v C) (u : ℝ)
    (positive : ∀ i, 0 < scale i) (gap : 0 < scale owner * total owner C - scale center * total center C)
    (cap : ∀ i, scale i * total i C ≤ u) :
    Dialogue.Checked v (ForcingPiecesPost v scale owner center C u)
      (forcingQueryCharge scale owner center C) (forcingPiecesDialogue scale owner center C) := by
  let e := forcingGap scale owner center C
  let step := forcingStep scale owner center C
  let signed := signedPrefix (scale owner) (scale center)
  have hn : 0 < n := Nat.zero_lt_of_lt owner.isLt
  have he : 0 < e := div_pos gap (by positivity)
  have hs : 0 < step := div_pos he (positive owner)
  have hm : 0 < total owner C := by
    have hu := total_nonneg v C ledger owner
    have hc := mul_nonneg (positive center).le (total_nonneg v C ledger center)
    by_contra! h
    have hz : total owner C = 0 := le_antisymm h hu
    rw [hz, mul_zero] at gap
    linarith only [gap, hc]
  have hstep : scale owner * step = e := by
    change scale owner * (e / scale owner) = e
    field_simp [(positive owner).ne']
  unfold forcingQueryCharge forcingPiecesDialogue
  apply (scan_interiors_checked v owner center C ledger step hs).bind (n := n * n)
  intro grid readings
  let all := forcingMarks owner center C step grid
  let asc := selectedForcingMarks scale owner center C grid
  let marks := asc.reverse.map ForcingMark.coordinate
  have chain := forcing_grid_signed_chain v owner center C ledger step hm hs
    (scale owner) (scale center) (positive owner).le (positive center).le grid readings
  rw [hstep] at chain
  have difference : 4 * (n : ℝ) * e ≤ signed (terminalAfter startForcingMark all) - signed startForcingMark := by
    rw [forcingMarks_terminal]
    simp only [signed, signedPrefix, startForcingMark, mul_zero, sub_zero]
    change (4 * (n : ℝ)) * ((scale owner * total owner C - scale center * total center C) /
      (4 * (n : ℝ))) ≤ _
    rw [mul_div_cancel₀ _ (by positivity)]
  have selected := forcingEnds_enough signed e he n hn startForcingMark all chain difference
  have ascLength : asc.length = n := by
    change ((forcingEnds signed e startForcingMark all).take n).length = n
    simp [selected.1]
  have ascSub : asc.Sublist all := (List.take_sublist _ _).trans (forcingEnds_sublist signed e startForcingMark all)
  have ascActual (m : ForcingMark) (hm : m ∈ asc) : m.Actual v owner center C :=
    forcingMarks_actual v owner center C ledger step grid readings m (ascSub.subset hm)
  have sort := forcing_grid_chain v owner center C ledger step hm hs grid readings
  have orderAll : all.Pairwise (fun a b : ForcingMark => a.coordinate < b.coordinate) := by
    exact (List.pairwise_cons.mp (stepChain_pairwise (fun h₁ h₂ => h₁.trans h₂)
      (stepChain_mono (fun _ _ h => h.1) sort))).2
  have order : marks.Pairwise fun x y => y ≤ x := by
    dsimp only [marks]
    rw [List.pairwise_map, List.pairwise_reverse]
    exact (orderAll.sublist ascSub).imp (fun h => h.le)
  have markLength : marks.length = n := by simp [marks, ascLength]
  have parts := repriceSlices_checked v C ledger marks order
  rw [markLength] at parts
  apply Market.checked_imp parts
  rintro pieces ⟨actual, priced, sliced, pieceCount⟩
  refine ⟨pieceCount, sliced.sound, ?_, ?_, sliced.conserves⟩
  · exact physical_slices_forcing v C owner center (scale owner) (scale center) e asc actual
      pieces priced sliced ascActual (stepChain_mono (fun _ _ x => x.1) selected.2)
  · intro i B hB
    refine ⟨mul_nonneg (positive i).le (total_nonneg v B (sliced.sound B hB) i), ?_⟩
    exact (mul_le_mul_of_nonneg_left (slicedPrefix_has_smaller_rows v C ledger actual pieces sliced B hB i)
      (positive i).le).trans (cap i)

end
end Cake.Cubic
