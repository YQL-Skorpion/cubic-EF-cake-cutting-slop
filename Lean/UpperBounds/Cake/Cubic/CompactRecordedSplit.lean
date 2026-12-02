import Cake.Cubic.CompactPhysicalExit
import Cake.Cubic.CompactCouponSetupBorel
import Batteries.Tactic.OpenPrivate

/-! A proof-free compact state already stores the cross-gap matrix.
Recover its margin and a side directly from a single cached row. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical
noncomputable section

open private compactPreparedCoordinates from Cake.Cubic.CompactCouponSetupBorel
open private measurable_filter_finite from Cake.Cubic.DrainEntryMeasurable

variable {n q m rounds : ℕ} [NeZero n] {H : ChartTable n (Fin q)} {S : CompactStock H}

omit [NeZero n] in
theorem measurable_compactPrepared_before : Measurable (CompactPreparedCoupons.before : CompactPreparedCoupons n q → _) :=
  measurable_fst.comp (comap_measurable compactPreparedCoordinates)

omit [NeZero n] in
theorem measurable_compactPrepared_crossGap : Measurable (CompactPreparedCoupons.crossGap : CompactPreparedCoupons n q → _) :=
  measurable_snd.snd.snd.snd.fst.comp (comap_measurable compactPreparedCoordinates)

def compactRecordedMargin (d : CompactPreparedCoupons n q) : ℝ :=
  (Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => d.crossGap 0 i)) / 2

def compactRecordedSide (d : CompactPreparedCoupons n q) : Finset (Fin n) :=
  Finset.univ.filter (fun i => d.crossGap 0 i = 0)

theorem measurable_compactRecordedMargin : Measurable (compactRecordedMargin (n := n) (q := q)) := by
  apply Measurable.div_const
  have measured := Finset.measurable_sup' (s := Finset.univ) ⟨(0 : Fin n), Finset.mem_univ _⟩
    (f := fun i (p : CompactPreparedCoupons n q) => p.crossGap 0 i)
    (fun i _ => (measurable_pi_apply i).comp
      ((measurable_pi_apply (0 : Fin n)).comp measurable_compactPrepared_crossGap))
  convert measured using 1
  funext p
  rw [Finset.sup'_apply]

local instance recordedSideDiscrete : MeasurableSpace (Finset (Fin n)) := ⊤

theorem measurable_compactRecordedSide : Measurable (compactRecordedSide (n := n) (q := q)) := by
  unfold compactRecordedSide
  apply measurable_filter_finite (test := fun (i : Fin n) (d : CompactPreparedCoupons n q) => d.crossGap 0 i = 0)
  intro i
  exact measurableSet_eq_fun ((measurable_pi_apply i).comp
    ((measurable_pi_apply (0 : Fin n)).comp measurable_compactPrepared_crossGap)) measurable_const

theorem CompactMenuRun.recordedMargin (menu : CompactMenuRun H S m rounds) (R : menu.Run)
    (d : CompactPreparedCoupons n q) (exactGap : d.crossGap = R.crossGap) :
    compactRecordedMargin d = R.maxHeight / (4 * (n : ℝ)) := by
  let bound := R.maxHeight / (2 * (n : ℝ))
  have boundNonneg : 0 ≤ bound := div_nonneg R.maxHeight_nonneg (by positivity)
  have each (i : Fin n) : d.crossGap 0 i ≤ bound := by
    rw [exactGap, CompactCenters.crossGap, Fintype.card_fin]
    split
    · exact boundNonneg
    · exact le_rfl
  have attained : ∃ i : Fin n, d.crossGap 0 i = bound := by
    by_cases pos : 0 < R.maxHeight
    · have both := R.high_nontrivial pos
      by_cases before : (0 : Fin n) ∈ R.high
      · obtain ⟨i, opposite⟩ := both.2
        exact ⟨i, by simp [exactGap, CompactCenters.crossGap, before, opposite, bound]⟩
      · obtain ⟨i, opposite⟩ := both.1
        exact ⟨i, by simp [exactGap, CompactCenters.crossGap, before, opposite, bound]⟩
    · have zero : R.maxHeight = 0 := le_antisymm (le_of_not_gt pos) R.maxHeight_nonneg
      exact ⟨0, by simp [exactGap, CompactCenters.crossGap, zero, bound]⟩
  have top : Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => d.crossGap 0 i) = bound := by
    refine le_antisymm (Finset.sup'_le _ _ (fun i _ => each i)) ?_
    obtain ⟨i, exact⟩ := attained
    rw [← exact]
    exact Finset.le_sup' _ (Finset.mem_univ _)
  rw [compactRecordedMargin, top]
  unfold bound
  ring

theorem CompactMenuRun.recordedSide (menu : CompactMenuRun H S m rounds) (R : menu.Run)
    (d : CompactPreparedCoupons n q) (exactGap : d.crossGap = R.crossGap) (height : 0 < R.maxHeight) :
    compactRecordedSide d = if (0 : Fin n) ∈ R.high then R.high else Finset.univ \ R.high := by
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have gapPos : 0 < R.maxHeight / (2 * (n : ℝ)) := div_pos height (by positivity)
  ext i
  by_cases pivot : (0 : Fin n) ∈ R.high <;> by_cases member : i ∈ R.high <;>
    simp [compactRecordedSide, exactGap, CompactCenters.crossGap, pivot, member, gapPos.ne']

end
end Cake.Cubic
