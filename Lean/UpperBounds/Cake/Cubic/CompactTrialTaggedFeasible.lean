import Cake.Cubic.CompactTrialTaggedBins
import Cake.Cubic.DrainCouponFeasible

/-! Every physical Cut in the actual tagged compact equalizer is legal on
every admitted branch and after all preceding valid replies. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue
open scoped Classical
noncomputable section

variable {I : Type} {k cap : ℕ}

theorem taggedParentSplit_feasible (v : Fin k → Valuation) (i : Fin k) (amount : ℝ)
    (C : TaggedParentChart k) (known : C.Correct v) (lower : 0 ≤ amount)
    (upper : amount ≤ total i (taggedCells C)) : Feasible v (taggedParentSplit i amount C) := by
  induction C generalizing amount with
  | nil => exact .ret _
  | cons c cs ih =>
    have tail : TaggedParentChart.Correct v cs := fun z hz => known z (List.mem_cons_of_mem _ hz)
    simp only [taggedParentSplit]
    split
    · exact .ret _
    next positive =>
      split
      next skip =>
        have fits : amount - c.cell.mass i ≤ total i (taggedCells cs) := by
          change amount ≤ c.cell.mass i + total i (taggedCells cs) at upper
          linarith
        exact (ih _ tail (sub_nonneg.mpr skip) fits).bind_all _ (fun _ => .ret _)
      next inside =>
        have sound : Sound v [c.cell] := by
          intro fresh h
          simp only [List.mem_singleton] at h
          subst fresh
          exact (known c (List.mem_cons_self ..)).2.1
        have fits : amount ≤ total i [c.cell] := by simpa [total] using (lt_of_not_ge inside).le
        exact (chartSplit_feasible v i _ sound amount lower fits).bind_all _ (fun _ => .ret _)

theorem taggedCircularChartCut_feasible (v : Fin k → Valuation) (i : Fin k) (start length : ℝ)
    (C : TaggedParentChart k) (known : C.Correct v) (startLow : 0 ≤ start)
    (startHigh : start ≤ total i (taggedCells C)) (lengthLow : 0 ≤ length)
    (lengthHigh : length ≤ total i (taggedCells C)) : Feasible v (taggedCircularChartCut i start length C) := by
  unfold taggedCircularChartCut
  apply (taggedParentSplit_feasible v i start C known startLow startHigh).bind_checked
    (taggedParentSplit_checked v i start C known startLow startHigh)
  intro first checked
  have rotated : TaggedParentChart.Correct v (first.right ++ first.left) := fun c h =>
    (List.mem_append.mp h).elim (checked.right c) (checked.left c)
  have preserves : total i (taggedCells (first.right ++ first.left)) = total i (taggedCells C) := by
    rw [show taggedCells (first.right ++ first.left) = taggedCells first.right ++ taggedCells first.left by simp [taggedCells],
      total_append, add_comm]
    exact checked.physical.2.2.2.2 i
  exact (taggedParentSplit_feasible v i length _ rotated lengthLow (lengthHigh.trans_eq preserves.symm)).bind_all _
    (fun _ => .ret _)

theorem taggedRetriedArc_feasible (v : Fin k → Valuation) (ref : Fin k)
    (scale threshold : Fin k → ℝ) (amount : ℝ) (C : TaggedParentChart k) (sound : C.Correct v)
    (nonnegative : 0 ≤ amount) (fits : amount ≤ total ref (taggedCells C)) (seeds : List UnitPoint) :
    Feasible v (taggedRetriedArc ref scale threshold amount C seeds) := by
  induction seeds with
  | nil => exact .ret _
  | cons seed rest ih =>
    rw [taggedRetriedArc]
    apply (taggedCircularChartCut_feasible v ref _ amount C sound
      (mul_nonneg seed.property.1 (nonnegative.trans fits))
      (mul_le_of_le_one_left (nonnegative.trans fits) seed.property.2) nonnegative fits).bind_all
    intro out
    split
    · exact .ret _
    · exact ih

theorem balanceTaggedReference_feasible [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (order : List I) (target : I → ℝ) (targets : ∀ i, 0 ≤ target i)
    (fuel : ℕ) (seeds : Fin fuel → Fin cap → UnitPoint) (bins : TaggedReferenceBins I k)
    (good : ∀ j, TaggedParentChart.Correct v (bins j)) :
    Feasible v (balanceTaggedReference ref scale threshold order target fuel seeds bins) := by
  induction fuel generalizing bins with
  | zero => exact .ret _
  | succ fuel ih =>
    let physical := taggedBinsPhysical bins
    let values (i : I) := total ref (physical i)
    cases chosen : referencePair order values target with
    | none =>
      simp only [values, physical] at chosen
      simp only [balanceTaggedReference, chosen]
      exact .ret _
    | some pair =>
      obtain ⟨d,r⟩ := pair
      have signs := referencePair_sound chosen
      simp only [values, physical] at chosen
      simp only [balanceTaggedReference, chosen]
      have positive : 0 ≤ referenceAmount ref target physical d r :=
        (lt_min (sub_pos.mpr signs.1) (sub_pos.mpr signs.2)).le
      have supply : referenceAmount ref target physical d r ≤ total ref (taggedCells (bins d)) :=
        (min_le_left ..).trans (sub_le_self _ (targets d))
      apply (taggedRetriedArc_feasible v ref scale threshold _ _ (good d) positive supply _).bind_checked
        (taggedRetriedArc_checked v ref scale threshold _ _ (good d) positive supply _)
      intro reply tested
      cases reply with
      | none => exact .ret _
      | some result =>
        obtain ⟨u,out⟩ := result
        have legal := (tested u out rfl).2.2
        exact ih _ _ (commitTaggedArc_correct (r := r) legal good)

theorem taggedOptionalBuffer_feasible (v : Fin k → Valuation) (ref : Fin k)
    (scale threshold : Fin k → ℝ) (amount : ℝ) (C : TaggedParentChart k)
    (good : C.Correct v) (nonnegative : 0 ≤ amount) (fits : amount ≤ total ref (taggedCells C))
    (seeds : List UnitPoint) : Feasible v (taggedOptionalBuffer ref scale threshold amount C seeds) := by
  unfold taggedOptionalBuffer
  split
  · exact .ret _
  · exact (taggedRetriedArc_feasible v ref scale threshold amount C good nonnegative fits seeds).bind_all _ (fun _ => .ret _)

theorem taggedCompactEqualizer_feasible [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (first : I) (order : List I)
    (target : I → ℝ) (targets : ∀ i, 0 ≤ target i) (amount : ℝ) (nonneg : 0 ≤ amount)
    (bins : TaggedReferenceBins I k) (good : ∀ j, TaggedParentChart.Correct v (bins j))
    (fits : amount ≤ total ref (taggedCells (bins first)))
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Feasible v (taggedCompactEqualizer ref scale threshold first order target amount bins bufferSeeds seeds) := by
  unfold taggedCompactEqualizer
  apply (taggedOptionalBuffer_feasible v ref scale threshold amount _ (good first) nonneg fits _).bind_checked
    (taggedOptionalBuffer_checked v ref scale threshold amount _ (good first) nonneg fits _)
  intro result legal
  cases result with
  | none => exact .ret _
  | some buffer =>
    have after (j : I) : TaggedParentChart.Correct v (removeTaggedBuffer bins first buffer j) := by
      by_cases eq : j = first
      · subst j
        simpa only [removeTaggedBuffer, Function.update_self] using (legal buffer rfl).2.2
      · simpa only [removeTaggedBuffer, Function.update_of_ne eq] using good j
    exact (balanceTaggedReference_feasible ref scale threshold order target targets _ seeds _ after).bind_all _
      (fun _ => .ret _)

theorem compactTaggedEqualizationTrial_feasible [NeZero k] {v : Fin k → Valuation}
    {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ)
    (binSeeds : Fin out.parentFragments.length → UnitPoint) (bufferSeeds : Fin cap → UnitPoint)
    (arcSeeds : Fin (k - 1) → Fin cap → UnitPoint) :
    Feasible v (compactTaggedEqualizationTrial out ref scale threshold γ binSeeds bufferSeeds arcSeeds) := by
  unfold compactTaggedEqualizationTrial
  dsimp only
  split
  next guard =>
    let bins := out.taggedSeedBins k binSeeds
    let width := total ref out.residue
    have kOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have kPos : (0 : ℝ) < k := by linarith only [kOne]
    have γsmall : γ ≤ 1 := guard.2.2.1.le.trans ((div_le_one (by positivity)).mpr (by linarith only [kOne]))
    have γfits : γ ≤ (1 - 1 / 32) / (k : ℝ) := by
      refine guard.2.2.1.le.trans ?_
      rw [show (1 : ℝ) / (8 * (k : ℝ)) = (1 / 8) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) kPos.le
    have fits : γ * width ≤ total ref (taggedCells (bins 0)) :=
      (mul_le_mul_of_nonneg_right γfits guard.1.le).trans ((le_div_iff₀ guard.1).mp (guard.2.2.2 0).1)
    exact taggedCompactEqualizer_feasible ref scale threshold (0 : Fin k) (List.finRange k)
      (fun _ => (1 - γ) / (k : ℝ) * width)
      (fun _ => mul_nonneg (div_nonneg (sub_nonneg.mpr γsmall) kPos.le) guard.1.le)
      (γ * width) (mul_nonneg guard.2.1 guard.1.le) bins (cert.taggedSeedBins_checked ledger k binSeeds) fits
      bufferSeeds (fun j => arcSeeds ⟨j.val, by simpa only [Fintype.card_fin] using j.isLt⟩)
  next _ => exact .ret _

end
end Cake.Cubic
