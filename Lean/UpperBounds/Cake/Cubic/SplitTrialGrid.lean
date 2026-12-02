import Cake.Cubic.SplitTrialScan

/-! Convert the ordinary two-row disagreement readings into an ordered
grid with a bounded upward signed increment. The whole cell is the final
mark and is already priced in both rows. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {n : ℕ}

theorem forcingMarks_length (owner center : Fin n) (C : List (Cell n)) (step : ℝ)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ) :
    (forcingMarks owner center C step grid).length = scanMarks (total owner C) step + 1 := by
  simp [forcingMarks]

theorem forcingMarks_terminal (start : ForcingMark) (owner center : Fin n)
    (C : List (Cell n)) (step : ℝ) (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ) :
    terminalAfter start (forcingMarks owner center C step grid) =
      ⟨chartEnd C, total owner C, total center C⟩ := by
  unfold forcingMarks
  rw [terminalAfter_append]
  rfl

theorem forcingMarks_ownerValue (owner center : Fin n) (C : List (Cell n)) (step : ℝ)
    (mass : 0 < total owner C) (hs : 0 < step)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ)
    (j : ℕ) (jbound : j < (forcingMarks owner center C step grid).length) :
    ((forcingMarks owner center C step grid)[j]'jbound).ownerValue =
      min ((j + 1 : ℝ) * step) (total owner C) := by
  let m := scanMarks (total owner C) step
  by_cases hj : j < m
  · unfold forcingMarks
    rw [List.getElem_append_left (by simpa using hj)]
    rw [List.getElem_ofFn]
    let j' : Fin m := ⟨j, hj⟩
    change scanTargets (total owner C) step j' = _
    exact (min_eq_left (scanTargets_interior hs j').2.le).symm
  · have hz : j = m := by
      rw [forcingMarks_length] at jbound
      omega
    subst j
    unfold forcingMarks
    rw [List.getElem_append_right (by simp [m]), List.getElem_singleton]
    change total owner C = min ((m + 1 : ℝ) * step) (total owner C)
    rw [min_eq_right]
    have positive : 0 < ⌈total owner C / step⌉₊ :=
      Nat.lt_ceil.mpr (by simpa using div_pos mass hs)
    have eq : m + 1 = ⌈total owner C / step⌉₊ := by
      unfold m scanMarks
      omega
    have h := (div_le_iff₀ hs).mp (Nat.le_ceil (total owner C / step))
    simpa only [← eq, Nat.cast_add, Nat.cast_one] using h

theorem startForcingMark_actual (v : Fin n → Valuation) (owner center : Fin n)
    (C : List (Cell n)) : startForcingMark.Actual v owner center C :=
  ⟨(prefix_zero ..).symm, (prefix_zero ..).symm⟩

theorem ownerValue_strict_implies_coordinate {v : Fin n → Valuation} {C : List (Cell n)}
    {owner center : Fin n} {a b : ForcingMark} (ha : a.Actual v owner center C)
    (hb : b.Actual v owner center C) (hlt : a.ownerValue < b.ownerValue) :
    a.coordinate < b.coordinate := by
  by_contra! backwards
  exact (not_le_of_gt hlt) (hb.1.trans_le ((prefix_mono (v owner) C backwards).trans_eq ha.1.symm))

private theorem min_step_bound (a mass step : ℝ) (hs : 0 ≤ step) :
    min (a + step) mass - min a mass ≤ step := by
  by_cases ha : a ≤ mass
  · rw [min_eq_left ha]
    linarith only [min_le_left (a + step) mass]
  · rw [min_eq_right (le_of_not_ge ha)]
    linarith only [min_le_right (a + step) mass, hs]

theorem forcing_grid_chain (v : Fin n → Valuation) (owner center : Fin n) (C : List (Cell n))
    (ledger : Sound v C) (step : ℝ) (mass : 0 < total owner C) (hs : 0 < step)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ)
    (readings : ∀ j, ScanReadingCorrect v owner center C (scanTargets _ step j) (grid j)) :
    stepChain (fun a b : ForcingMark => a.coordinate < b.coordinate ∧ b.ownerValue - a.ownerValue ≤ step)
      startForcingMark (forcingMarks owner center C step grid) := by
  let marks := forcingMarks owner center C step grid
  have hm : marks.length = scanMarks (total owner C) step + 1 :=
    forcingMarks_length owner center C step grid
  have values := forcingMarks_ownerValue owner center C step mass hs grid
  have valid := forcingMarks_actual v owner center C ledger step grid readings
  change stepChain _ _ marks
  apply stepChain_of_indices
  · intro h
    have front : (marks[0]'h).ownerValue = min step (total owner C) := by
      simpa using values 0 h
    have start : startForcingMark.ownerValue < (marks[0]'h).ownerValue := by
      rw [front]
      exact lt_min hs mass
    refine ⟨ownerValue_strict_implies_coordinate (startForcingMark_actual ..)
      (valid _ (List.getElem_mem h)) start, ?_⟩
    change (marks[0]'h).ownerValue - 0 ≤ step
    rw [front, sub_zero]
    exact min_le_left _ _
  · intro j hj
    have hj' : j < marks.length := by omega
    have hjm : j < scanMarks (total owner C) step := by omega
    let p : Fin (scanMarks (total owner C) step) := ⟨j, hjm⟩
    have below : ((j + 1 : ℝ) * step) < total owner C := (scanTargets_interior hs p).2
    have aj : (marks[j]'hj').ownerValue = (j + 1 : ℝ) * step :=
      (values j hj').trans (min_eq_left below.le)
    have aj' : (marks[j + 1]'hj).ownerValue = min (((j : ℝ) + 1) * step + step) (total owner C) := by
      rw [values]
      push_cast
      congr 1
      ring
    have inc : (marks[j]'hj').ownerValue < (marks[j + 1]'hj).ownerValue := by
      rw [aj, aj']
      exact lt_min (by linarith only [hs]) below
    refine ⟨ownerValue_strict_implies_coordinate (valid _ (List.getElem_mem hj'))
      (valid _ (List.getElem_mem hj)) inc, ?_⟩
    have vj : (marks[j]'hj').ownerValue = min ((j + 1 : ℝ) * step) (total owner C) := values j hj'
    rw [aj', vj]
    exact min_step_bound ((j + 1 : ℝ) * step) (total owner C) step hs.le

theorem stepChain_with_local_facts {R S : A → A → Prop} {a : A} {xs : List A}
    (transfer : ∀ x ∈ a :: xs, ∀ y ∈ a :: xs, R x y → S x y)
    (chain : stepChain R a xs) : stepChain S a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨transfer a (by simp) x (by simp) chain.1, ?_⟩
    exact ih (fun y hy z hz h => transfer y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) h)
      chain.2

theorem forcing_grid_signed_chain (v : Fin n → Valuation) (owner center : Fin n)
    (C : List (Cell n)) (ledger : Sound v C) (step : ℝ) (mass : 0 < total owner C)
    (hs : 0 < step) (ownerScale centerScale : ℝ) (ownerPos : 0 ≤ ownerScale)
    (centerPos : 0 ≤ centerScale)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ)
    (readings : ∀ j, ScanReadingCorrect v owner center C (scanTargets _ step j) (grid j)) :
    stepChain (fun a b => signedPrefix ownerScale centerScale b -
      signedPrefix ownerScale centerScale a ≤ ownerScale * step)
      startForcingMark (forcingMarks owner center C step grid) := by
  have base := forcing_grid_chain v owner center C ledger step mass hs grid readings
  have actual (x : ForcingMark) (hx : x ∈ startForcingMark :: forcingMarks owner center C step grid) :
      x.Actual v owner center C := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact startForcingMark_actual v owner center C
    · exact forcingMarks_actual v owner center C ledger step grid readings x hx
  refine stepChain_with_local_facts (chain := base) ?_
  intro x hx y hy bound
  have hcenter : x.centerValue ≤ y.centerValue := by
    rw [(actual x hx).2, (actual y hy).2]
    exact prefix_mono (v center) C bound.1.le
  have howner := mul_le_mul_of_nonneg_left bound.2 ownerPos
  have hobs := mul_le_mul_of_nonneg_left hcenter centerPos
  unfold signedPrefix
  linarith only [howner, hobs]

end
end Cake.Cubic
