import Cake.Cubic.DrainTrialCouponQueries
import Cake.Cubic.EndpointTest

/-! A physical split always has a position in the original virtual chart.
Consequently a good value-coordinate start and its translated endpoint
certify the actual recorded coupon tests for any legal answers. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Set

noncomputable section

private def componentPrefix (v : Valuation) : List Component → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x =>
    if x < 2 then v.mass c.left (boundedPoint c x) else c.value v + componentPrefix v cs (x - 2)

private theorem component_prefix_cells {n : ℕ} (v : Valuation) (C : List (Cell n)) (x : ℝ) :
    componentPrefix v (C.map Cell.interval) x = chartPrefix v C x := by
  induction C generalizing x with
  | nil => rfl
  | cons c C ih => simp [componentPrefix, chartPrefix, ih]

private theorem split_component_prefix {C L R : List Component} (h : Split C L R) :
    ∃ x ∈ Icc (0 : ℝ) (2 * (C.length : ℝ)),
      ∀ v : Valuation, componentPrefix v C x = (byValue v).chart L := by
  induction h with
  | start C =>
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    intro v
    cases C with
    | nil => rfl
    | cons c cs =>
      have eq : (boundedPoint c 0).val = c.left.val :=
        max_eq_left ((min_le_left ..).trans c.left.property.1)
      simp [componentPrefix, eq, Content.chart]
  | head c _ ih =>
    obtain ⟨x, hx, hvalues⟩ := ih
    refine ⟨x + 2, ⟨by linarith [hx.1], ?_⟩, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hx.2]
    · intro v
      have past : ¬x + 2 < 2 := by linarith [hx.1]
      rw [componentPrefix, if_neg past, add_sub_cancel_right, hvalues]
      rfl
  | inside c y lo hi cs =>
    refine ⟨y.val, ⟨y.property.1, ?_⟩, ?_⟩
    · have len : (1 : ℝ) ≤ ((c :: cs).length : ℝ) := by simp
      linarith [y.property.2]
    · intro v
      have fits : y.val < 2 := by linarith [y.property.2]
      have eq : boundedPoint c y.val = y := by
        apply Subtype.ext
        exact (max_eq_right ((min_eq_left hi).symm ▸ lo)).trans (min_eq_left hi)
      rw [componentPrefix, if_pos fits, eq]
      simp [Content.chart, byValue, Component.value]

theorem split_exists_chartPrefix {n : ℕ} {v : Fin n → Valuation} {i : Fin n} {a : ℝ}
    {C L R : List (Cell n)} (p : spec v i a C (L, R)) :
    ∃ x ∈ Icc (0 : ℝ) (2 * (C.length : ℝ)), Boundary v C x (L, R) := by
  obtain ⟨x, hx, hprefix⟩ := split_component_prefix p.2.2.1
  refine ⟨x, by simpa using hx, p.1, p.2.1, p.2.2.1, ?_⟩
  intro j
  have eq := hprefix (v j)
  rw [component_prefix_cells] at eq
  exact ⟨(cells_actual p.1 j).symm.trans eq.symm, p.2.2.2.2 j⟩

namespace SegmentedCoupon

variable {n : ℕ} {out : SegmentedCoupon n} {v : Fin n → Valuation}
  {owner : Fin n} {first : PricedGroup n} {rest : List (PricedGroup n)}
  {seed : UnitPoint} {target : ℝ}

theorem Correct.endpoints (valid : out.Correct v owner first rest seed target) :
    ∃ (last : PricedGroup n) (startAt endAt : ℝ),
      out.whole ++ last :: out.trailing = rest ∧
      startAt ∈ Icc 0 (2 * (first.length : ℝ)) ∧ endAt ∈ Icc 0 (2 * (last.length : ℝ)) ∧
      Boundary v first startAt (out.startPrefix, out.startSuffix) ∧
      Boundary v last endAt (out.lastPrefix, out.lastSuffix) ∧
      chartPrefix (v owner) first startAt = seed.val * total owner first ∧
      total owner first + signedTotal (total owner) out.whole +
        chartPrefix (v owner) last endAt = seed.val * total owner first + target := by
  obtain ⟨hit, yes, pos, whole, post, last⟩ := valid.2
  obtain ⟨a, ha, hs⟩ := split_exists_chartPrefix valid.1
  obtain ⟨b, hb, he⟩ := split_exists_chartPrefix last
  have dst := endGroup_spec _ _ _ yes pos
  refine ⟨hit.group, a, b, by rw [whole, post]; exact dst.1, ha, hb, hs, he, ?_, ?_⟩
  · exact ((hs.2.2.2 owner).1.symm.trans valid.1.2.2.2.1)
  · have balance := valid.1.2.2.2.2 owner
    have x := valid.1.2.2.2.1
    have y := last.2.2.2.1
    have lastValue := (he.2.2.2 owner).1.symm.trans y
    simp only [whole, lastValue]
    linarith [dst.2.1]

/-- An endpoint test for both parts of each original group is sufficient
for the particular start suffix and end prefix used by the coupon. -/
theorem passes_of_boundaries (out : SegmentedCoupon n) (v : Fin n → Valuation) (owner : Fin n)
    (first last : PricedGroup n) (scale thresholds : Fin n → ℝ) (a b : ℝ)
    (firstSound : Sound v first)
    (startBoundary : Boundary v first a (out.startPrefix, out.startSuffix))
    (endBoundary : Boundary v last b (out.lastPrefix, out.lastSuffix))
    (startGood : ∀ i, trueEndpointFeature v first scale owner i false a ≤ thresholds i)
    (endGood : ∀ i, trueEndpointFeature v last scale owner i false b ≤ thresholds i) :
    out.passes scale owner thresholds := by
  intro i
  have start := (endpointFeature_le_iff scale owner i false
    (fun j => (byValue (v j)).cells first) (fun j => chartPrefix (v j) first a) (thresholds i)).mp (startGood i)
  have ending := (endpointFeature_le_iff scale owner i false
    (fun j => (byValue (v j)).cells last) (fun j => chartPrefix (v j) last b) (thresholds i)).mp (endGood i)
  have suf (j : Fin n) : (byValue (v j)).cells first - chartPrefix (v j) first a = total j out.startSuffix := by
    rw [cells_actual firstSound, ← (startBoundary.2.2.2 j).1]
    have eq := (startBoundary.2.2.2 j).2
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [endpointDifference, suf, pricedRowValue] using start.2.1
  · simpa only [endpointDifference, ← (endBoundary.2.2.2 i).1,
      ← (endBoundary.2.2.2 owner).1, pricedRowValue] using ending.1

end SegmentedCoupon

end

end Cake.Cubic
