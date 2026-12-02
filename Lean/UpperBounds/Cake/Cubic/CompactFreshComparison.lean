import Cake.Cubic.CompactFreshCharge
import Cake.Cubic.CompactFreshSound
import Cake.Cubic.CompactSplitExit

/-! Convert the actual staged equalizer's priced row discrepancy to the
residue-normalized rows used for the final compensated allocation. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

omit [NeZero k] in
theorem equalizedChart_rowGap (scale : Fin k → ℝ) (i j : Fin k) (buffer : TaggedParentChart k)
    (bins : TaggedReferenceBins (Fin k) k) (D : ℝ)
    (bounded : taggedCharge scale i j buffer + taggedBinCharge scale i j bins ≤ D) :
    |rowGap scale i j (taggedCells buffer)| ≤ D ∧
      ∀ b, |rowGap scale i j (taggedCells (bins b))| ≤ D := by
  have binsNonnegative : 0 ≤ taggedBinCharge scale i j bins :=
    Finset.sum_nonneg fun b _ => taggedCharge_nonneg _ _ _ _
  constructor
  · refine (taggedCharge_bounds _ _ _ _).trans ?_
    linarith only [bounded, binsNonnegative]
  · intro b
    refine (taggedCharge_bounds _ _ _ _).trans ?_
    have rb : taggedCharge scale i j (bins b) ≤ taggedBinCharge scale i j bins :=
      Finset.single_le_sum (f := fun a => taggedCharge scale i j (bins a))
        (fun a _ => taggedCharge_nonneg scale i j (bins a)) (Finset.mem_univ b)
    linarith only [rb, bounded, taggedCharge_nonneg scale i j buffer]

theorem compactFresh_zero_buffer {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {target : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k} (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) (ref : Fin k) (scale threshold : Fin k → ℝ) (cap : ℕ)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : let M := compactFreshEqualizationMachine out ref scale threshold 0 cap render fallback
      compactFreshReadout out ref scale threshold 0 cap
        (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) = some (buffer,bins)) :
    buffer = [] := by
  let m := out.parentFragments.length
  let width := total ref out.residue
  let targets := compactFreshTargets (k := k) width 0
  let amount := 0 * width
  let seeds := SeedMachine.tapePrefix m tape
  let initial := compactFreshInitial out ref 0 cap seeds
  let prior := (SeedMachine.machine m fallback).compile.state π tape m
  let latest := freshRoundsOutput (borel_compactFreshRound ref scale threshold targets amount cap)
    (2*(k+1)) (render ∘ compactFreshResult ref targets) fallback (π.withPrefix prior) (k*cap) initial (suffixTape m tape)
  have base : ∀ p ∈ initial, p.Ready v ref amount ∧ p.1.1 = some [] := by
    intro p hp
    have ready := (compactFreshInitial_certified out ref 0 cap cert ledger seeds p hp).ready
    refine ⟨ready, ?_⟩
    change p ∈ compactFreshInitial out ref 0 cap seeds at hp
    unfold compactFreshInitial at hp
    dsimp only at hp
    split at hp
    · obtain rfl := Option.some.inj (Option.mem_def.mp hp)
      simp
    · simp at hp
  have goodTarget (a : Fin k) : 0 ≤ targets a := by
    have nn : 0 ≤ width := total_nonneg v _ cert.residue_sound ref
    unfold targets compactFreshTargets
    positivity
  have inv : ∀ p ∈ latest, p.Ready v ref amount ∧ p.1.1 = some [] := by
    refine freshRoundsOutput_invariant (borel_compactFreshRound ref scale threshold targets amount cap) _ _ _ _ _
      (k*cap) initial (fun chk => ∀ p ∈ chk, p.Ready v ref amount ∧ p.1.1 = some []) base ?_
    intro checkpoint known seed
    apply compactFreshRound_checked_invariant ref scale threshold targets amount goodTarget (by simp [amount]) cap
      (fun p => p.1.1 = some []) _ _ checkpoint known seed
    · intro p same q planned u arc valid accepted
      cases q with
      | none =>
        have impossible : (some [] : Option (TaggedParentChart k)) = none :=
          same.symm.trans (chooseCompactRound_buffer planned)
        simp at impossible
      | some pair => cases pair; exact same
    · intro p same a ha
      unfold missCompactRound at ha
      split at ha
      · simp at ha
      · obtain rfl := Option.some.inj (Option.mem_def.mp ha)
        exact same
  dsimp only [compactFreshHorizon] at success
  rw [(compactFreshAfterBins out ref scale threshold 0 cap render fallback π tape ((k*cap)*(2*(k+1)+1))).2.2] at success
  change compactFreshResult ref targets latest = some (buffer,bins) at success
  cases found : latest with
  | none => simp [found, compactFreshResult] at success
  | some p =>
    have exactEmpty := (inv p (by simp [found])).2
    simp only [found, compactFreshResult, Option.bind_some, exactEmpty, Option.map_some] at success
    split at success
    · exact (Prod.mk.inj (Option.some.inj success)).1.symm
    · simp at success

namespace CompactMenuRun

variable {q m rounds : ℕ} {H : ChartTable k (Fin q)} {S : CompactStock H}
    (menu : CompactMenuRun H S m rounds) (R : menu.Run)

theorem compactFresh_normalized_comparison {B : ℕ} {target : Fin k → ℝ} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B target (List.finRange k)
      (menu.couponStock R) out) (valid : (compactTrainingTable H menu.samples).Valid v)
    (scaledMass : ∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i out.residue)
    (ref : Fin k) (γ : ℝ) (cap : ℕ) (γLow : 0 ≤ γ) (γHigh : γ ≤ 1)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : let M := compactFreshEqualizationMachine out ref S.physicalScale (menu.couponThreshold R ref) γ cap render fallback
      compactFreshReadout out ref S.physicalScale (menu.couponThreshold R ref) γ cap
        (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) = some (buffer,bins)) :
    let normalized (i : Fin k) := S.physicalScale i / pricedRowValue S.physicalScale i out.residue
    let d := ((8 * (q : ℝ) + 28 * k) * R.maxHeight) / (3 / 32)
    (∀ i, |pricedRowValue normalized i (taggedCells buffer) - γ| ≤ d) ∧
      ∀ i b, |pricedRowValue normalized i (taggedBinsPhysical bins b) - (1 - γ) / (k : ℝ)| ≤ d := by
  let scale := S.physicalScale
  let normalized (i : Fin k) := scale i / pricedRowValue scale i out.residue
  let d := ((8 * (q : ℝ) + 28 * k) * R.maxHeight) / (3 / 32)
  let D := (5 * (q : ℝ) + 22 * k) * R.maxHeight
  let E := (q + 2 * (k : ℝ)) * (3 * R.maxHeight)
  let W := menu.couponStock_sound R valid
  let test := menu.couponThreshold R ref
  obtain ⟨bufferSound, binsSound, bufferRef, binsRef, conserved⟩ := compactFresh_readout_sound out ref scale test γ cap
    render fallback cert W γLow γHigh π tape success
  have fragmentCount : (out.parentFragments.length : ℝ) ≤ (q : ℝ) + 2 * k := by
    exact_mod_cast menu.couponResidue_fragment_count R cert
  have rows (i j : Fin k) : |rowGap scale i j (taggedCells buffer)| ≤ D ∧
      ∀ b, |rowGap scale i j (taggedCells (bins b))| ≤ D := by
    have charge := compactFreshEqualization_rowBound cert W ref test γ cap γLow γHigh i j R.maxHeight R.maxHeight_nonneg
      (fun C hc => menu.couponStock_row_difference R C hc)
      (fun f hf => menu.couponResidue_fragment_difference R cert f hf i j)
      (menu.couponThreshold_height_bound R ref) render fallback π tape buffer bins success
    apply equalizedChart_rowGap scale i j buffer bins D (charge.trans ?_)
    unfold D
    have more : 5 * (out.parentFragments.length : ℝ) + 12 * k ≤ 5 * (q : ℝ) + 22 * k := by linarith only [fragmentCount]
    exact mul_le_mul_of_nonneg_right more R.maxHeight_nonneg
  have discrepancy (i j : Fin k) := menu.couponResidue_row_difference R cert i j
  have positive (i : Fin k) : 0 < pricedRowValue scale i out.residue := (by norm_num : (0 : ℝ) < 3 / 32).trans_le (scaledMass i)
  have unit (i : Fin k) (C : PricedGroup k) : pricedRowValue normalized i C =
      pricedRowValue scale i C / pricedRowValue scale i out.residue := by
    unfold normalized pricedRowValue
    ring
  have rawUnit (C : PricedGroup k) : pricedRowValue normalized ref C = total ref C / total ref out.residue := by
    rw [unit]
    unfold pricedRowValue
    exact mul_div_mul_left _ _ (S.physicalScale_pos ref).ne'
  have rawPos : 0 < total ref out.residue := by
    have h := positive ref
    unfold pricedRowValue at h
    exact pos_of_mul_pos_right h (S.physicalScale_pos ref).le
  have allVals (i : Fin k) : total i (taggedCells buffer) + ∑ b, total i (taggedCells (bins b)) = total i out.residue := by
    have h := conserved ℝ (byValue (v i))
    rw [cells_actual (TaggedParentChart.sound bufferSound), cells_actual cert.residue_sound] at h
    simp_rw [show ∀ b, (byValue (v i)).cells (taggedBinsPhysical bins b) = total i (taggedCells (bins b)) from
      fun b => cells_actual (TaggedParentChart.sound (binsSound b)) i] at h
    exact h
  have normalizedBound (C : PricedGroup k) (sound : Sound v C)
      (cmp : ∀ i j, |rowGap scale i j C| ≤ D) (fits : ∀ i, total i C ≤ total i out.residue) (i : Fin k) :
      |pricedRowValue normalized i C - pricedRowValue normalized ref C| ≤ d := by
    rw [unit, unit]
    have numeric := normalizeCouponResidue_piece (S := S) out.residue C (D := D) (E := E) scaledMass cmp discrepancy
      (fun a => mul_nonneg (S.physicalScale_pos a).le (total_nonneg v _ sound a))
      (fun a => mul_le_mul_of_nonneg_left (fits a) (S.physicalScale_pos a).le) i ref
    refine numeric.trans_eq ?_
    unfold d D E
    ring
  constructor
  · intro i
    have h := normalizedBound _ (TaggedParentChart.sound bufferSound) (fun a b => (rows a b).1)
      (fun a => by
        have mass := allVals a
        have nonnegative : 0 ≤ ∑ b, total a (taggedCells (bins b)) :=
          Finset.sum_nonneg fun b _ => total_nonneg v _ (TaggedParentChart.sound (binsSound b)) a
        linarith only [mass, nonnegative]) i
    rw [rawUnit, bufferRef, mul_div_cancel_right₀ _ rawPos.ne'] at h
    exact h
  · intro i b
    have h := normalizedBound _ (TaggedParentChart.sound (binsSound b)) (fun a j => (rows a j).2 b)
      (fun a => by
        have mass := allVals a
        have nonnegative := total_nonneg v _ (TaggedParentChart.sound bufferSound) a
        have single : total a (taggedCells (bins b)) ≤ ∑ b, total a (taggedCells (bins b)) :=
          Finset.single_le_sum (fun b _ => total_nonneg v _ (TaggedParentChart.sound (binsSound b)) a) (Finset.mem_univ b)
        linarith only [mass, nonnegative, single]) i
    change |pricedRowValue normalized i (taggedBinsPhysical bins b) - _| ≤ _ at h
    rw [rawUnit] at h
    change |pricedRowValue normalized i (taggedBinsPhysical bins b) -
      total ref (taggedBinsPhysical bins b) / total ref out.residue| ≤ d at h
    rw [binsRef, compactFreshTargets, mul_div_cancel_right₀ _ rawPos.ne'] at h
    exact h

def freshEqualizedResidue {B : ℕ} {target : Fin k → ℝ} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B target (List.finRange k)
      (menu.couponStock R) out) (valid : (compactTrainingTable H menu.samples).Valid v)
    (scaledMass : ∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i out.residue)
    {entering : List (Cell k)} (P : PartialBankAllocation v entering) (same : P.residue = out.residue)
    (ref : Fin k) (γ : ℝ) (cap : ℕ) (γLow : 0 ≤ γ) (γHigh : γ ≤ 1)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : let M := compactFreshEqualizationMachine out ref S.physicalScale (menu.couponThreshold R ref) γ cap render fallback
      compactFreshReadout out ref S.physicalScale (menu.couponThreshold R ref) γ cap
        (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) = some (buffer,bins))
    {ε : ℝ} (dominate : ((8 * (q : ℝ) + 28 * k) * R.maxHeight) / (3 / 32) ≤ ε) :
    EqualizedResidue P γ ε := by
  let scale := S.physicalScale
  let test := menu.couponThreshold R ref
  have certified := compactFresh_readout_sound out ref scale test γ cap
    render fallback cert (menu.couponStock_sound R valid) γLow γHigh π tape success
  have comparison := menu.compactFresh_normalized_comparison R cert valid scaledMass ref γ cap
    γLow γHigh render fallback π tape success
  have normalization (C : PricedGroup k) (i : Fin k) :
      pricedRowValue (fun a => scale a / pricedRowValue scale a out.residue) i C = residueShare P C i := by
    rw [residueShare, same, pricedRowValue, pricedRowValue]
    field_simp [(S.physicalScale_pos i).ne', (same ▸ P.residue_positive i).ne']
    exact mul_div_cancel_left₀ _ (S.physicalScale_pos i).ne'
  refine ⟨taggedBinsPhysical bins, taggedCells buffer, fun i => TaggedParentChart.sound (certified.2.1 i),
    TaggedParentChart.sound certified.1, fun x => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [same, add_comm]
    exact certified.2.2.2.2 ℕ (atPoint x)
  · rw [← normalization]
    exact (comparison.2 i j).trans dominate
  · rw [← normalization]
    exact (comparison.1 i).trans dominate

def freshZeroHeightAllocation {B : ℕ} {target : Fin k → ℝ} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B target (List.finRange k)
      (menu.couponStock R) out) (valid : (compactTrainingTable H menu.samples).Valid v)
    (scaledMass : ∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i out.residue)
    {entering : List (Cell k)} (P : PartialBankAllocation v entering) (same : P.residue = out.residue)
    (ref : Fin k) (cap : ℕ) (height : R.maxHeight = 0)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : let M := compactFreshEqualizationMachine out ref S.physicalScale (menu.couponThreshold R ref) 0 cap render fallback
      compactFreshReadout out ref S.physicalScale (menu.couponThreshold R ref) 0 cap
        (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) = some (buffer,bins)) :
    FairBankAllocation v entering := by
  let equalized : EqualizedResidue P 0 0 := menu.freshEqualizedResidue R cert valid scaledMass P same
    ref 0 cap (by norm_num) (by norm_num) render fallback π tape success (by simp [height])
  have empty := compactFresh_zero_buffer cert (menu.couponStock_sound R valid)
    ref S.physicalScale (menu.couponThreshold R ref) cap render fallback π tape success
  apply equalized.complete_zero
  change taggedCells buffer = []
  rw [empty]
  rfl

end CompactMenuRun

end
end Cake.Cubic
