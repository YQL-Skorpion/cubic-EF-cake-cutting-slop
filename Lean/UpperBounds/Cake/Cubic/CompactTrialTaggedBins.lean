import Cake.Cubic.CompactTrialTaggedInitial
import Cake.Cubic.CompactTrialTaggedEqualizer
import Cake.Cubic.PhysicalBins

/-! Random bin assignment retains the entire logical fragment and its
original parent tags. The physical projection is precisely the existing
uniform bin assignment. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k m bins : ℕ}

def taggedPhysicalBins (fragment : Fin m → TaggedParentChart k) (label : Fin m → Fin bins)
    (bin : Fin bins) : TaggedParentChart k :=
  (List.ofFn fun i => if label i = bin then fragment i else []).flatten

theorem taggedPhysicalBins_erase (fragment : Fin m → TaggedParentChart k) (label : Fin m → Fin bins)
    (bin : Fin bins) :
    taggedCells (taggedPhysicalBins fragment label bin) =
      physicalBins (fun i => taggedCells (fragment i)) label bin := by
  unfold taggedCells taggedPhysicalBins physicalBins
  rw [List.map_flatten, List.map_ofFn]
  congr 1
  congr 1
  funext i
  by_cases h : label i = bin <;> simp [h]

theorem taggedPhysicalBins_checked {v : Fin k → Valuation} {fragment : Fin m → TaggedParentChart k}
    (known : ∀ i, (fragment i).Correct v) (label : Fin m → Fin bins) (bin : Fin bins) :
    (taggedPhysicalBins fragment label bin).Correct v := by
  intro c hc
  obtain ⟨part, hPart, inPart⟩ := List.mem_flatten.mp hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hPart
  by_cases h : label i = bin
  · exact known i c (by simpa [h] using inPart)
  · simp [h] at inPart

def CompactCouponBatch.taggedSeedBins (out : CompactCouponBatch k) (count : ℕ) [NeZero count]
    (seeds : Fin out.parentFragments.length → UnitPoint) : TaggedReferenceBins (Fin count) k :=
  taggedPhysicalBins (fun f => (out.parentFragments.get f).tagged)
    (fun f => uniformTag count (seeds f))

theorem CompactCouponBatch.taggedSeedBins_erase (out : CompactCouponBatch k) (count : ℕ) [NeZero count]
    (seeds : Fin out.parentFragments.length → UnitPoint) :
    taggedBinsPhysical (out.taggedSeedBins count seeds) =
      seedBins (fun f => (out.parentFragments.get f).piece) seeds := by
  funext bin
  simp [taggedBinsPhysical, CompactCouponBatch.taggedSeedBins, seedBins, taggedPhysicalBins_erase]

theorem CompactCouponBatch.taggedSeedBins_conserves (out : CompactCouponBatch k) (count : ℕ) [NeZero count]
    (seeds : Fin out.parentFragments.length → UnitPoint)
    {A : Type} [AddCommMonoid A] (w : Content A) :
    (∑ bin, w.cells (taggedBinsPhysical (out.taggedSeedBins count seeds) bin)) = w.cells out.residue := by
  rw [out.taggedSeedBins_erase count seeds, seedBins, physicalBins_conserves]
  rw [← Content.cells_collect]
  change w.cells (List.ofFn (CompactParentFragment.piece ∘ out.parentFragments.get)).flatten =
    w.cells out.residue
  rw [← List.map_ofFn, List.ofFn_get, out.parentFragments_eq]

theorem CompactCouponBatchPost.taggedSeedBins_checked {v : Fin k → Valuation} {scale : Fin k → ℝ}
    {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ} {recipients : List (Fin k)}
    {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (count : ℕ) [NeZero count]
    (seeds : Fin out.parentFragments.length → UnitPoint) (bin : Fin count) :
    (out.taggedSeedBins count seeds bin).Correct v :=
  taggedPhysicalBins_checked (fun f => cert.tagged_fragment_checked ledger (out.parentFragments.get f)
    (List.get_mem ..)) _ bin

def compactTaggedLoadPass {k : ℕ} (ref : Fin k) (width : ℝ) (bins : TaggedReferenceBins (Fin k) k) : Prop :=
  ∀ i, total ref (taggedBinsPhysical bins i) / width ∈
    Set.Icc ((1 - 1 / 32) / (k : ℝ)) ((1 + 1 / 32) / (k : ℝ))

def compactTaggedEqualizationTrial {k cap : ℕ} [NeZero k]
    (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ)
    (binSeeds : Fin out.parentFragments.length → UnitPoint) (bufferSeeds : Fin cap → UnitPoint)
    (arcSeeds : Fin (k - 1) → Fin cap → UnitPoint) :
    Dialogue (Fin k) (Option (TaggedParentChart k × TaggedReferenceBins (Fin k) k)) :=
  let bins := out.taggedSeedBins k binSeeds
  let width := total ref out.residue
  if 0 < width ∧ 0 ≤ γ ∧ γ < 1 / (8 * (k : ℝ)) ∧ compactTaggedLoadPass ref width bins then
    taggedCompactEqualizer ref scale threshold 0 (List.finRange k)
      (fun _ => (1 - γ) / (k : ℝ) * width) (γ * width) bins bufferSeeds
      (fun j => arcSeeds ⟨j.val, by simpa only [Fintype.card_fin] using j.isLt⟩)
  else .ret none

theorem compactTaggedEqualizationTrial_checked {k cap : ℕ} [NeZero k] {v : Fin k → Valuation}
    {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ)
    (binSeeds : Fin out.parentFragments.length → UnitPoint) (bufferSeeds : Fin cap → UnitPoint)
    (arcSeeds : Fin (k - 1) → Fin cap → UnitPoint) :
    Dialogue.Checked v (fun result => ∀ buffer final, result = some (buffer, final) →
      buffer.Correct v ∧ (∀ i, TaggedParentChart.Correct v (final i)) ∧
      total ref (taggedCells buffer) = γ * total ref out.residue ∧
      (∀ i, total ref (taggedBinsPhysical final i) = (1 - γ) / (k : ℝ) * total ref out.residue) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        w.cells (taggedCells buffer) + (∑ i, w.cells (taggedBinsPhysical final i)) = w.cells out.residue)
      (cap * (2 * (k + 1)) + (k - 1) * (cap * (2 * (k + 1))))
      (compactTaggedEqualizationTrial out ref scale threshold γ binSeeds bufferSeeds arcSeeds) := by
  unfold compactTaggedEqualizationTrial
  dsimp only
  split
  next feasible =>
    let bins := out.taggedSeedBins k binSeeds
    let width := total ref out.residue
    let targets (_ : Fin k) := (1 - γ) / (k : ℝ) * width
    have positive : 0 < width := feasible.1
    have γnonneg : 0 ≤ γ := feasible.2.1
    have γbound : γ < 1 / (8 * (k : ℝ)) := feasible.2.2.1
    have kOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have kPos : (0 : ℝ) < k := by linarith only [kOne]
    have γsmall : γ ≤ 1 := γbound.le.trans ((div_le_one (by positivity)).mpr (by linarith only [kOne]))
    have known := cert.taggedSeedBins_checked ledger k binSeeds
    have γfits : γ ≤ (1 - 1 / 32) / (k : ℝ) := by
      refine γbound.le.trans ?_
      rw [show (1 : ℝ) / (8 * (k : ℝ)) = (1 / 8) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) kPos.le
    have fits : γ * width ≤ total ref (taggedCells (bins 0)) :=
      (mul_le_mul_of_nonneg_right γfits positive.le).trans ((le_div_iff₀ positive).mp (feasible.2.2.2 0).1)
    have covers (i : Fin k) : i ∈ List.finRange k := by simp
    have totalMass : (∑ i, total ref (taggedBinsPhysical bins i)) = γ * width + ∑ i, targets i := by
      have h := out.taggedSeedBins_conserves k binSeeds (byValue (v ref))
      change (∑ i, (byValue (v ref)).cells (taggedBinsPhysical bins i)) =
        (byValue (v ref)).cells out.residue at h
      simp_rw [show ∀ i, (byValue (v ref)).cells (taggedBinsPhysical bins i) =
        total ref (taggedBinsPhysical bins i) from fun i =>
          cells_actual (TaggedParentChart.sound (known i)) ref, cells_actual cert.residue_sound] at h
      rw [h]
      simp only [targets, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have balanced := taggedCompactEqualizer_checked ref scale threshold (0 : Fin k) (List.finRange k) covers
      targets (fun _ => mul_nonneg (div_nonneg (sub_nonneg.mpr γsmall) kPos.le) positive.le)
      (γ * width) (mul_nonneg γnonneg positive.le) bins known fits totalMass bufferSeeds
      (fun j => arcSeeds ⟨j.val, by simpa only [Fintype.card_fin] using j.isLt⟩)
    have bound : cap * (2 * (k + 1)) + (Fintype.card (Fin k) - 1) * (cap * (2 * (k + 1))) ≤
        cap * (2 * (k + 1)) + (k - 1) * (cap * (2 * (k + 1))) := by
      rw [Fintype.card_fin]
    apply Market.checked_imp (balanced.larger bound)
    intro trial verified buffer final eq
    obtain ⟨firstGood, finalGood, bufferValue, binValues, content⟩ := verified buffer final eq
    refine ⟨firstGood, finalGood, bufferValue, binValues, fun A _ w => (content A w).trans ?_⟩
    exact out.taggedSeedBins_conserves k binSeeds w
  next _ =>
    exact .ret (by simp)

end
end Cake.Cubic
