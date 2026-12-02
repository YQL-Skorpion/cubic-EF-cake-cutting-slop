import Cake.Cubic.CompactExitData

/-! Match the proof-free compact readouts with the exact opening-stage
postcondition in its large, zero-margin, and repaired cases. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market
open DrainTrialInput
open scoped BigOperators Classical
noncomputable section

variable {n q m rounds B : ℕ} [NeZero n] {v : Fin n → Valuation} {bank : List (Cell n)}
variable {H : ChartTable n (Fin q)} {S : CompactStock H}

omit [NeZero n] in
theorem OpeningCertified.weakenFactor {F G : ℝ} {data : OpeningData n}
    (opened : OpeningCertified F (v := v) (bank := bank) data) (larger : F ≤ G) :
    OpeningCertified G (v := v) (bank := bank) data := by
  cases opened with
  | complete allocation => exact .complete allocation
  | split allocation capped =>
    exact .split allocation (fun i => (capped i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right larger (by positivity)) allocation.margin_pos.le))

def BilateralSplit.flipOpeningSide (split : BilateralSplit v bank) : BilateralSplit v bank where
  allocation := split.allocation
  side := Finset.univ \ split.side
  side_nonempty := split.other_nonempty
  other_nonempty := by
    obtain ⟨i, hi⟩ := split.side_nonempty
    exact ⟨i, by simp [hi]⟩
  scale := split.scale
  margin := split.margin
  scale_pos := split.scale_pos
  margin_pos := split.margin_pos
  cross i j opposite := by
    apply split.cross i j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at opposite
    simpa only [not_not] using opposite.not

structure CompactExitCertificate (menu : CompactMenuRun H S m rounds) (R : menu.Run)
    (v : Fin n → Valuation) (bank : List (Cell n)) (B : ℕ) (p : CompactExitData n q) : Prop where
  prepared : CompactPreparedPost H v S B p.1
  bought : CompactCouponBatchPost v p.1.scale p.1.threshold B p.1.target (List.finRange n)
    (p.1.live.toList.map H.cells) p.2
  valid : (compactTrainingTable H menu.samples).Valid v
  bankContent : ∀ x, (∑ j, (atPoint x).cells (H.cells j)) = (atPoint x).cells bank
  scaleBounds : ∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i p.2.residue ∧
    pricedRowValue S.physicalScale i p.2.residue ≤ 2
  cross : p.1.crossGap = R.crossGap
  threshold : p.1.threshold = menu.couponThreshold R
  stock : p.1.live = R.remaining

namespace CompactExitCertificate

variable {menu : CompactMenuRun H S m rounds} {R : menu.Run} {p : CompactExitData n q}
    (cert : CompactExitCertificate menu R v bank B p)

include cert

theorem batch : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B p.1.target
    (List.finRange n) (menu.couponStock R) p.2 := by
  have bought := cert.bought
  rwa [cert.prepared.scale_eq, cert.threshold, cert.stock] at bought

theorem positive (i : Fin n) : 0 < total i p.2.residue := by
  have scaled : 0 < pricedRowValue S.physicalScale i p.2.residue :=
    (by norm_num : (0 : ℝ) < 3 / 32).trans_le (cert.scaleBounds i).1
  exact pos_of_mul_pos_right scaled (S.physicalScale_pos i).le

theorem nonnegativeGap (i j : Fin n) : 0 ≤ p.1.crossGap i j := by
  rw [cert.cross, CompactCenters.crossGap]
  split
  · exact le_rfl
  · exact div_nonneg R.maxHeight_nonneg (by positivity)

def partialBank : PartialBankAllocation v bank :=
  cert.prepared.partialBank cert.bought cert.bankContent cert.positive cert.nonnegativeGap

def bilateral (positive : 0 < R.maxHeight) : BilateralSplit v bank :=
  let split := menu.physicalBilateralSplit R cert.prepared cert.bought cert.bankContent cert.positive cert.cross
    (fun i => (cert.scaleBounds i).2) positive
  if (0 : Fin n) ∈ R.high then split else split.flipOpeningSide

theorem bilateral_awards (positive : 0 < R.maxHeight) :
    (cert.bilateral positive).allocation.awards = compactExitAwards p := by
  unfold bilateral
  dsimp only
  split <;> rfl

theorem bilateral_residue (positive : 0 < R.maxHeight) :
    (cert.bilateral positive).allocation.residue = p.2.residue := by
  unfold bilateral
  dsimp only
  split <;> rfl

theorem bilateral_side (positive : 0 < R.maxHeight) :
    (cert.bilateral positive).side = compactRecordedSide p.1 := by
  rw [menu.recordedSide R p.1 cert.cross positive]
  unfold bilateral
  dsimp only
  split <;> rfl

theorem bilateral_scale (positive : 0 < R.maxHeight) : (cert.bilateral positive).scale = compactExitScale p := by
  funext i
  unfold bilateral compactExitScale
  dsimp only
  split <;> change S.physicalScale i / pricedRowValue S.physicalScale i p.2.residue = _ <;>
    rw [cert.prepared.scale_eq]

theorem bilateral_margin (positive : 0 < R.maxHeight) :
    (cert.bilateral positive).margin = compactRecordedMargin p.1 := by
  rw [menu.recordedMargin R p.1 cert.cross]
  unfold bilateral
  dsimp only
  split <;> rfl

theorem bilateral_normalized (positive : 0 < R.maxHeight) (i : Fin n) :
    (cert.bilateral positive).scale i * total i (cert.bilateral positive).allocation.residue = 1 := by
  unfold bilateral
  dsimp only
  split <;> exact menu.physicalBilateralSplit_residue_normalized R cert.prepared cert.bought cert.bankContent
    cert.positive cert.cross (fun i => (cert.scaleBounds i).2) positive i

theorem gamma_eq (positive : 0 < R.maxHeight) : compactExitGamma p =
    CompactParameters.bufferFraction n (cert.bilateral positive).margin := by
  rw [cert.bilateral_margin]
  rfl

theorem gamma_zero (zero : compactRecordedMargin p.1 = 0) : compactExitGamma p = 0 := by
  unfold compactExitGamma
  rw [zero, CompactParameters.bufferFraction_zero]

theorem height_zero (zero : compactRecordedMargin p.1 = 0) : R.maxHeight = 0 := by
  rw [menu.recordedMargin R p.1 cert.cross] at zero
  have nPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact (div_eq_zero_iff.mp zero).resolve_right (by positivity)

theorem height_positive (nonzero : compactRecordedMargin p.1 ≠ 0) : 0 < R.maxHeight := by
  by_contra! nonpos
  have zero : R.maxHeight = 0 := le_antisymm nonpos R.maxHeight_nonneg
  apply nonzero
  rw [menu.recordedMargin R p.1 cert.cross, zero, zero_div]

theorem large_opening (hn : 2 ≤ n) (large : compactExitLarge p) :
    OpeningCertified CompactParameters.residualFactor (v := v) (bank := bank) (compactOpeningLarge p) := by
  have nonzero : compactRecordedMargin p.1 ≠ 0 := by
    intro h
    have bad := cert.gamma_zero h
    unfold compactExitLarge at large
    rw [bad] at large
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1 / (8 * (n : ℝ)))) large
  let positive := cert.height_positive nonzero
  let S := cert.bilateral positive
  have ratio : ∀ i, S.scale i * total i S.allocation.residue ≤ CompactParameters.residualFactor * (n : ℝ)^6 * S.margin := by
    intro i
    rw [cert.bilateral_normalized positive i]
    apply CompactParameters.large_buffer_polynomial hn S.margin_pos.le
    rw [← cert.gamma_eq positive]
    exact large
  have opening : S.openingData = compactOpeningLarge p := by
    unfold BilateralSplit.openingData compactOpeningLarge
    rw [cert.bilateral_awards positive, cert.bilateral_residue positive, cert.bilateral_side positive,
      cert.bilateral_scale positive, cert.bilateral_margin positive]
  exact opening ▸ OpeningCertified.split S ratio

variable [NeZero (DrainParameters.blockCount n)]

theorem zero_opening (zero : compactRecordedMargin p.1 = 0) (ref : Fin n) (cap : ℕ)
    (render : CompactFreshOutput n → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart n} {bins : TaggedReferenceBins (Fin n) n}
    (success : let M := compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap render fallback
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap))) = some (buffer,bins)) :
    OpeningCertified CompactParameters.residualFactor (v := v) (bank := bank) (compactOpeningZero p bins) := by
  dsimp only at success
  rw [cert.prepared.scale_eq, cert.threshold, cert.gamma_zero zero] at success
  let A := menu.freshZeroHeightAllocation R cert.batch cert.valid (fun i => (cert.scaleBounds i).1) cert.partialBank rfl
    ref cap (cert.height_zero zero) render fallback π tape success
  exact (OpeningCertified.complete A : OpeningCertified CompactParameters.residualFactor (A.awards,none))

theorem small_opening (hn : 2 ≤ n) (qExact : q = CompactParameters.parentCount n)
    (nonzero : compactRecordedMargin p.1 ≠ 0) (small : ¬ compactExitLarge p)
    (ref : Fin n) (cap : ℕ) (render : CompactFreshOutput n → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart n} {bins : TaggedReferenceBins (Fin n) n}
    (success : let M := compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap render fallback
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap))) = some (buffer,bins))
    {market : EnteringDrain n} (ready : IndependentReady v (taggedCells buffer) market)
    (repaired : DrainOutput n)
    (paid : DrainOutputCertified (D := (compactRepairPack ((taggedBinsPhysical bins,taggedCells buffer),market)).1)
      (v := v) repaired)
    (contraction : ∀ i, total i repaired.2 ≤ DrainParameters.residueCap n * total i (taggedCells buffer)) :
    OpeningCertified CompactParameters.residualFactor (v := v) (bank := bank) (compactOpeningRepaired p repaired) := by
  let height := cert.height_positive nonzero
  let S := cert.bilateral height
  have gammaPos : 0 ≤ compactExitGamma p := by
    rw [cert.gamma_eq height]
    exact CompactParameters.bufferFraction_nonneg n S.margin_pos.le
  have gammaSmall : compactExitGamma p ≤ 1 := (lt_of_not_ge small).le.trans (by
    apply (div_le_one (by positivity)).mpr
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h])
  have compare : ((8 * (q : ℝ) + 28 * n) * R.maxHeight) / (3 / 32) ≤
      CompactParameters.comparisonMultiplier n * S.margin := by
    have num : (q : ℝ) = (CompactParameters.parentCount n : ℝ) := by exact_mod_cast qExact
    rw [show 8 * (q : ℝ) + 28 * n = 8 * (CompactParameters.parentCount n : ℝ) + 28 * n by linarith only [num],
      cert.bilateral_margin height, menu.recordedMargin R p.1 cert.cross]
    exact (CompactParameters.comparison_bounds hn R.maxHeight_nonneg).1
  dsimp only at success
  have exactBuffer : compactExitGamma p = CompactParameters.bufferFraction n S.margin := cert.gamma_eq height
  rw [cert.prepared.scale_eq, cert.threshold, exactBuffer] at success
  rw [exactBuffer] at gammaPos gammaSmall
  let Q := menu.freshEqualizedResidue R cert.batch cert.valid (fun i => (cert.scaleBounds i).1)
    S.allocation (cert.bilateral_residue height) ref (CompactParameters.bufferFraction n S.margin)
    cap gammaPos gammaSmall render fallback π tape success compare
  have qBuffer : Q.buffer = taggedCells buffer := rfl
  have qBins : Q.bins = taggedBinsPhysical bins := rfl
  have prepared : IndependentReady v Q.buffer market := by rw [qBuffer]; exact ready
  have paid' : DrainOutputCertified (D := (compactRepairPack ((Q.bins,Q.buffer),market)).1) (v := v) repaired := by
    rw [qBuffer,qBins]
    exact paid
  have small' (i : Fin n) : total i repaired.2 ≤ DrainParameters.residueCap n * total i Q.buffer := by
    rw [qBuffer]
    exact contraction i
  obtain ⟨finish, awards, residue, scale, side, margin, ratio⟩ :=
    compactRepair_finish hn S Q (cert.bilateral_normalized height) prepared repaired paid' small'
  have opening : finish.openingData = compactOpeningRepaired p repaired := by
    unfold BilateralSplit.openingData compactOpeningRepaired
    rw [awards, residue, scale, side, margin, cert.bilateral_awards height, cert.bilateral_side height,
      cert.bilateral_scale height, cert.bilateral_margin height]
  exact opening ▸ OpeningCertified.split finish ratio

end CompactExitCertificate

end
end Cake.Cubic
