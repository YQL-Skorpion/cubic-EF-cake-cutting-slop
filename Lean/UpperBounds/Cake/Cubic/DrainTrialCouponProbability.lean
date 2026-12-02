import Cake.Cubic.DrainTrialEndpointLaw
import Cake.Cubic.CertificateSampleQueries

/-! A segmented coupon is an affine owner-value draw at both physical
endpoints of its actual block. The conditional bound applies to any
legal choice of the split replies. -/

namespace Cake.Cubic

open MeasureTheory NearCubic NearCubic.Physical Set
open scoped ENNReal Classical

noncomputable section

variable {n : ℕ}

private theorem chartPrefix_prepend (v : Valuation) (C D : PricedGroup n) (x : ℝ)
    (nonneg : 0 ≤ x) :
    chartPrefix v (C ++ D) (2 * (C.length : ℝ) + x) =
      (byValue v).cells C + chartPrefix v D x := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have later : ¬2 * ((c :: C).length : ℝ) + x < 2 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have := Nat.cast_nonneg (α := ℝ) C.length
      linarith
    rw [List.cons_append, chartPrefix, if_neg later]
    have eq : 2 * ((c :: C).length : ℝ) + x - 2 = 2 * (C.length : ℝ) + x := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [eq, ih]
    change c.interval.value v + ((byValue v).cells C + chartPrefix v D x) =
      (c.interval.value v + (byValue v).cells C) + chartPrefix v D x
    exact (add_assoc ..).symm

private theorem chartPrefix_inside_left (v : Valuation) (C D : PricedGroup n) (x : ℝ)
    (inside : x ≤ 2 * (C.length : ℝ)) :
    chartPrefix v (C ++ D) x = chartPrefix v C x := by
  induction C generalizing x with
  | nil =>
    have hx : x ≤ 0 := by simpa using inside
    exact le_antisymm ((prefix_mono v D hx).trans_eq (prefix_zero v D)) (prefix_nonneg v D x)
  | cons c C ih =>
    rw [List.cons_append, chartPrefix, chartPrefix]
    by_cases hx : x < 2
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, ih]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at inside
      linarith

private theorem sound_append {v : Fin n → Valuation} {C D : PricedGroup n}
    (c : Sound v C) (d : Sound v D) : Sound v (C ++ D) := by
  intro x hx i
  rcases List.mem_append.mp hx with yes | yes
  · exact c x yes i
  · exact d x yes i

private theorem sound_groups {v : Fin n → Valuation} {L : List (PricedGroup n)}
    (sound : ∀ g ∈ L, Sound v g) : Sound v L.flatten := by
  intro c hc i
  obtain ⟨g, hg, hm⟩ := List.mem_flatten.mp hc
  exact sound g hg c hm i

private theorem total_groups (i : Fin n) (items : List (PricedGroup n)) :
    total i items.flatten = signedTotal (total i) items := by
  induction items with
  | nil => rfl
  | cons g gs ih => simp [signedTotal, ih]

namespace SegmentedCoupon

variable {v : Fin n → Valuation} {owner : Fin n} {first : PricedGroup n} {rest : List (PricedGroup n)}
  {seed : UnitPoint} {target : ℝ} {out : SegmentedCoupon n}

theorem Correct.blockEndpoints (valid : out.Correct v owner first rest seed target)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g) :
    ∃ (last : PricedGroup n) (a b : ℝ),
      out.whole ++ last :: out.trailing = rest ∧
      a ∈ Icc 0 (2 * (first.length : ℝ)) ∧ b ∈ Icc 0 (2 * (last.length : ℝ)) ∧
      Boundary v first a (out.startPrefix, out.startSuffix) ∧
      Boundary v last b (out.lastPrefix, out.lastSuffix) ∧
      let C := first ++ rest.flatten
      let b' := 2 * ((first ++ out.whole.flatten).length : ℝ) + b
      a ∈ Icc 0 (2 * (C.length : ℝ)) ∧ b' ∈ Icc 0 (2 * (C.length : ℝ)) ∧
      chartPrefix (v owner) C a = seed.val * total owner first ∧
      chartPrefix (v owner) C b' = seed.val * total owner first + target := by
  obtain ⟨last, a, b, order, ha, hb, hfirst, hlast, av, bv⟩ := valid.endpoints
  refine ⟨last, a, b, order, ha, hb, hfirst, hlast, ?_⟩
  dsimp
  have seq : first ++ rest.flatten = (first ++ out.whole.flatten) ++ (last ++ out.trailing.flatten) := by
    rw [← order]
    simp [List.append_assoc]
  have so : Sound v (first ++ out.whole.flatten) :=
    sound_append firstSound (sound_groups (fun g hm => restSound g (order ▸ List.mem_append_left _ hm)))
  refine ⟨⟨ha.1, ?_⟩, ⟨add_nonneg (by positivity) hb.1, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append, Nat.cast_add]
    linarith [ha.2, Nat.cast_nonneg (α := ℝ) rest.flatten.length]
  · rw [seq]
    simp only [List.length_append, Nat.cast_add]
    linarith [hb.2, Nat.cast_nonneg (α := ℝ) out.trailing.flatten.length]
  · rw [chartPrefix_inside_left _ _ _ _ ha.2, av]
  · rw [seq, chartPrefix_prepend _ _ _ _ hb.1, chartPrefix_inside_left _ _ _ _ hb.2,
      cells_actual so, total_append, total_groups, bv]

/-- If this bad event contains each group test that can fail at its
original position in the block, rejection has the stated uniform bound. -/
theorem block_rejection_cover (v : Fin n → Valuation) (owner : Fin n) (first : PricedGroup n)
    (rest : List (PricedGroup n)) (target : ℝ) (result : UnitPoint → SegmentedCoupon n)
    (valid : ∀ u, (result u).Correct v owner first rest u target)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g)
    (scale thresholds : Fin n → ℝ) {unit δ : ℝ}
    (positive : 0 < unit) (width : unit ≤ total owner first) (hδ : 0 ≤ δ)
    {bad : Set ℝ} (badMeasurable : MeasurableSet bad)
    (badSmall : ((virtualChartLayout (first ++ rest.flatten)).joined (v owner)).measure.real
      (bad ∩ Icc 0 (2 * ((first ++ rest.flatten).length : ℝ))) ≤ δ * unit)
    (firstCover : ∀ a ∈ Icc (0 : ℝ) (2 * (first.length : ℝ)), a ∉ bad →
      ∀ i, trueEndpointFeature v first scale owner i false a ≤ thresholds i)
    (lastCover : ∀ (L : List (PricedGroup n)) (g : PricedGroup n) (R : List (PricedGroup n)) b,
      L ++ g :: R = rest → b ∈ Icc 0 (2 * (g.length : ℝ)) →
      2 * ((first ++ L.flatten).length : ℝ) + b ∉ bad →
      ∀ i, trueEndpointFeature v g scale owner i false b ≤ thresholds i) :
    ∃ rejected : Set UnitPoint, MeasurableSet rejected ∧ uniformUnit.real rejected ≤ 2 * δ ∧
      ∀ u, ¬ (result u).passes scale owner thresholds → u ∈ rejected := by
  let C := first ++ rest.flatten
  let ν := (virtualChartLayout C).joined (v owner)
  choose last a b split ha hb fbd lbd ain bin av bv using
    (fun u => (valid u).blockEndpoints firstSound restSound)
  let finish (u : UnitPoint) := 2 * ((first ++ (result u).whole.flatten).length : ℝ) + b u
  have before (u : UnitPoint) : ν.mass 0 (a u) = total owner first * u.val := by
    rw [show ν.mass 0 (a u) = chartPrefix (v owner) C (a u) by rw [chartPrefix_joined]]
    rw [av u, mul_comm]
  have after (u : UnitPoint) : ν.mass 0 (finish u) = target + total owner first * u.val := by
    rw [show ν.mass 0 (finish u) = chartPrefix (v owner) C (finish u) by rw [chartPrefix_joined]]
    change chartPrefix (v owner) C
      (2 * ((first ++ (result u).whole.flatten).length : ℝ) + b u) = _
    rw [bv u]
    ring
  have fail : {u | ¬ (result u).passes scale owner thresholds} ⊆ {u | a u ∈ bad ∨ finish u ∈ bad} := by
    intro u hn
    by_cases le : a u ∈ bad
    · exact Or.inl le
    by_cases ri : finish u ∈ bad
    · exact Or.inr ri
    exact (hn ((result u).passes_of_boundaries v owner first (last u) scale thresholds (a u) (b u)
      firstSound (fbd u) (lbd u) (firstCover _ (ha u) le)
      (lastCover _ _ _ _ (split u) (hb u) ri))).elim
  have am := affine_value_mark_monotone (base := 0) ν (positive.trans_le width)
    (by simpa only [zero_add] using before)
  have bm := affine_value_mark_monotone ν (positive.trans_le width) after
  refine ⟨(a ⁻¹' bad) ∪ (finish ⁻¹' bad), (am.measurable badMeasurable).union (bm.measurable badMeasurable),
    legal_affine_coupon_bad_le ν positive width hδ ain bin before after badMeasurable badSmall, ?_⟩
  exact fun u hn => fail hn

end SegmentedCoupon

end

end Cake.Cubic
