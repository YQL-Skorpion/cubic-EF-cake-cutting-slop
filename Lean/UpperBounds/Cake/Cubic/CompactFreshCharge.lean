import Cake.Cubic.CompactFreshDonor
import Cake.Cubic.CompactFreshExecution
import Cake.Cubic.CompactTrialTaggedInitialCharge

/-! Carry the row-gap budget across the actual one-proposal-at-a-time
compact equalizer. A rejected cut does not change the priced cake.
Each committed buffer or transfer spends one endpoint budget. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def CompactProgress.rowCharge (scale : Fin k → ℝ) (i j : Fin k) (p : CompactProgress k) : ℝ :=
  taggedCharge scale i j (p.1.1.getD []) + taggedBinCharge scale i j p.1.2

def CompactProgress.credit (p : CompactProgress k) : ℕ := p.2.1 + if p.1.1.isNone then 1 else 0

def CompactProgress.RowBound (scale : Fin k → ℝ) (i j : Fin k) (H bound : ℝ) (p : CompactProgress k) : Prop :=
  (∀ a, (p.1.2 a).parentsSatisfy (ParentRowBound scale H)) ∧
  p.rowCharge scale i j + (p.credit : ℝ) * (12 * H) ≤ bound

theorem chooseCompactRound_buffer {ref : Fin k} {target : Fin k → ℝ} {p : CompactProgress k}
    (plan : chooseCompactRound ref target p = some none) : p.1.1 = none := by
  by_contra! h
  have shown : p.1.1.isNone = false := by cases stored : p.1.1 <;> simp_all
  unfold chooseCompactRound at plan
  rw [shown] at plan
  simp only [Bool.false_eq_true, if_false] at plan
  split at plan
  · contradiction
  · simp [Option.map_eq_some_iff] at plan

omit [NeZero k] in
theorem taggedBinCharge_update (scale : Fin k → ℝ) (i j : Fin k) (bins : TaggedReferenceBins (Fin k) k)
    (whereAt : Fin k) (new : TaggedParentChart k) :
    taggedBinCharge scale i j (Function.update bins whereAt new) + taggedCharge scale i j (bins whereAt) =
      taggedBinCharge scale i j bins + taggedCharge scale i j new := by
  unfold taggedBinCharge
  rw [← Finset.sum_erase_add _ (fun a => taggedCharge scale i j (Function.update bins whereAt new a))
    (Finset.mem_univ whereAt)]
  rw [← Finset.sum_erase_add _ (fun a => taggedCharge scale i j (bins a)) (Finset.mem_univ whereAt)]
  have fixed : (∑ a ∈ Finset.univ.erase whereAt, taggedCharge scale i j (Function.update bins whereAt new a)) =
      ∑ a ∈ Finset.univ.erase whereAt, taggedCharge scale i j (bins a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  rw [fixed, Function.update_self, add_right_comm]

theorem commitCompactRound_rowBound (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ)
    (cap : ℕ) (i j : Fin k) (H bound : ℝ) (hH : 0 ≤ H) (thresholds : ∀ a, threshold a ≤ H)
    {p : CompactProgress k} (good : p.RowBound scale i j H bound) {q : CompactArcPlan k}
    (plan : chooseCompactRound ref target p = some q) (seed : UnitPoint) (out : TaggedArcResult k)
    (valid : let pair := compactRoundChart ref target amount p q
      TaggedArcPost v ref (seed.val * total ref (taggedCells pair.1)) pair.2 pair.1 out)
    (passed : out.passes scale ref threshold = true) : (commitCompactRound cap p out q).RowBound scale i j H bound := by
  rcases q with _ | ⟨d,r⟩
  · have pending := chooseCompactRound_buffer plan
    obtain ⟨_, kept⟩ := valid.parentsSatisfy (good.1 0)
    have potential := valid.charge_certified scale threshold i j H hH thresholds (good.1 0) passed
    have total := taggedBinCharge_update scale i j p.1.2 0 out.second.right
    refine ⟨fun a => ?_, ?_⟩
    · by_cases eq : a = 0
      · subst a; simpa only [commitCompactRound, Function.update_self] using kept
      · simpa only [commitCompactRound, Function.update_of_ne eq] using good.1 a
    · have before := good.2
      simp only [CompactProgress.rowCharge, CompactProgress.credit, pending, Option.getD_none, taggedCharge,
        taggedTrace, abs_zero, zero_add, Option.isNone_none, if_true, Nat.cast_add, Nat.cast_one] at before
      simp only [CompactProgress.rowCharge, CompactProgress.credit, commitCompactRound, Option.getD_some,
        Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
      unfold taggedCharge at potential total ⊢
      simp only [compactRoundChart] at potential
      linarith only [before, potential, total]
  · obtain ⟨present, credits, hd, hr⟩ := chooseCompactRound_transfer plan
    have present' : p.1.1.isNone = false := by cases stored : p.1.1 <;> simp_all
    have distinct : d ≠ r := fun eq => by subst r; exact lt_asymm hd hr
    have potential := commitTaggedArc_charge distinct p.1.2 out scale i j _
      (valid.charge_certified scale threshold i j H hH thresholds (good.1 d) passed)
    refine ⟨commitTaggedArc_parentBounds (bins := p.1.2) (d := d) (r := r) valid scale H good.1, ?_⟩
    have before := good.2
    have cOne : 1 ≤ p.2.1 := credits
    simp only [CompactProgress.rowCharge, CompactProgress.credit, present', Bool.false_eq_true, if_false,
      add_zero] at before
    simp only [CompactProgress.rowCharge, CompactProgress.credit, commitCompactRound, present', Bool.false_eq_true,
      if_false, add_zero, Nat.cast_sub cOne, Nat.cast_one]
    linarith only [before, potential]

theorem compactFreshRound_rowInvariant (ref : Fin k) (scale threshold target : Fin k → ℝ)
    (amount : ℝ) (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount) (cap : ℕ)
    (i j : Fin k) (H bound : ℝ) (hH : 0 ≤ H) (thresholds : ∀ a, threshold a ≤ H)
    (checkpoint : CompactCheckpoint k) (good : ∀ p ∈ checkpoint, p.Ready v ref amount ∧ p.RowBound scale i j H bound)
    (seed : UnitPoint) :
    Checked v (fun result => ∀ p ∈ result, p.Ready v ref amount ∧ p.RowBound scale i j H bound)
      (2*(k+1)) (compactFreshRound ref scale threshold target amount cap (checkpoint,seed)) := by
  apply compactFreshRound_checked_invariant ref scale threshold target amount targets nonnegative cap
    (CompactProgress.RowBound scale i j H bound) _ _ checkpoint good seed
  · intro p hyp q chosen u out valid passed
    exact commitCompactRound_rowBound ref scale threshold target amount cap i j H bound hH thresholds hyp chosen u out valid passed
  · intro p hyp a ha
    unfold missCompactRound at ha
    split at ha
    · simp at ha
    · obtain rfl : (p.1,(p.2.1,p.2.2-1)) = a := by simpa using ha
      exact hyp

theorem compactFreshInitial_rowBound {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {awards : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B awards recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) (ref : Fin k) (γ : ℝ) (cap : ℕ)
    (seeds : Fin out.parentFragments.length → UnitPoint) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (parent : ∀ C ∈ stock, ParentRowBound couponScale H C)
    (fragment : ∀ f ∈ out.parentFragments, |rowGap couponScale i j f.piece| ≤ 3 * H) :
    ∀ p ∈ compactFreshInitial out ref γ cap seeds,
      p.Ready v ref (γ * total ref out.residue) ∧
      p.RowBound couponScale i j H ((5 * (out.parentFragments.length : ℝ) + 12 * k) * H) := by
  unfold compactFreshInitial
  dsimp only
  split
  next feasible =>
    intro p hp
    simp only [Option.mem_def, Option.some.injEq] at hp
    subst p
    let width := total ref out.residue
    let bins := out.taggedSeedBins k seeds
    have known := cert.taggedSeedBins_checked ledger k seeds
    have positive : 0 < width := feasible.1
    have kPos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    have γfits : γ ≤ (1 - 1 / 32) / (k : ℝ) := by
      refine feasible.2.2.1.le.trans ?_
      rw [show (1 : ℝ) / (8 * (k : ℝ)) = (1 / 8) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) kPos.le
    have fits : γ * width ≤ total ref (taggedCells (bins 0)) :=
      (mul_le_mul_of_nonneg_right γfits positive.le).trans ((le_div_iff₀ positive).mp (feasible.2.2.2 0).1)
    have charge := cert.taggedSeedBins_charge ledger i j H hH (fun C hc => parent C hc i j) fragment k seeds
    have n : (0 : ℕ) < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have left : (k - 1 : ℕ) + 1 ≤ k := by omega
    have leftReal : ((k - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast left
    have cost := mul_le_mul_of_nonneg_right leftReal (by positivity : 0 ≤ 12 * H)
    by_cases noBuffer : γ * total ref out.residue = 0
    · simp only [if_pos noBuffer]
      refine ⟨⟨known, by simp [TaggedParentChart.Correct], by simp⟩,
        ⟨cert.taggedSeedBins_parentBounds H parent k seeds, ?_⟩⟩
      simp only [CompactProgress.rowCharge, CompactProgress.credit, Option.getD_some, taggedCharge,
        taggedTrace, abs_zero, zero_add, Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
      nlinarith only [charge, cost, hH]
    · simp only [if_neg noBuffer]
      refine ⟨⟨known, by simp, fun _ => fits⟩,
        ⟨cert.taggedSeedBins_parentBounds H parent k seeds, ?_⟩⟩
      simp only [CompactProgress.rowCharge, CompactProgress.credit, Option.getD_none, taggedCharge,
        taggedTrace, abs_zero, zero_add, Option.isNone_none, if_true, Nat.cast_add, Nat.cast_one]
      nlinarith only [charge, cost]
  next _ => simp

theorem compactFreshEqualization_rowBound {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ}
    {B : ℕ} {awards : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B awards recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) (ref : Fin k) (threshold : Fin k → ℝ) (γ : ℝ) (cap : ℕ)
    (γLow : 0 ≤ γ) (γHigh : γ ≤ 1) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (parents : ∀ C ∈ stock, ParentRowBound couponScale H C)
    (fragments : ∀ f ∈ out.parentFragments, |rowGap couponScale i j f.piece| ≤ 3 * H)
    (thresholds : ∀ a, threshold a ≤ H)
    (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    (π : ReplyPolicy v) (tape : RandomTape) (buffer : TaggedParentChart k) (final : TaggedReferenceBins (Fin k) k)
    (success :
      let machine := compactFreshEqualizationMachine out ref couponScale threshold γ cap render fallback
      compactFreshReadout out ref couponScale threshold γ cap
        (machine.decode (machine.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) =
        some (buffer, final)) :
    taggedCharge couponScale i j buffer + taggedBinCharge couponScale i j final ≤
      (5 * (out.parentFragments.length : ℝ) + 12 * k) * H := by
  let m := out.parentFragments.length
  let width := total ref out.residue
  let target := compactFreshTargets (k := k) width γ
  let amount := γ * width
  let bound := (5 * (m : ℝ) + 12 * k) * H
  let start := compactFreshInitial out ref γ cap (SeedMachine.tapePrefix m tape)
  let prior := (SeedMachine.machine m fallback).compile.state π tape m
  let elapsed := (k*cap)*(2*(k+1)+1)
  let latest := freshRoundsOutput (borel_compactFreshRound ref couponScale threshold target amount cap)
    (2*(k+1)) (render ∘ compactFreshResult ref target) fallback (π.withPrefix prior) (k*cap) start (suffixTape m tape)
  have known := compactFreshInitial_rowBound cert ledger ref γ cap (SeedMachine.tapePrefix m tape) i j H hH parents fragments
  have source : 0 ≤ width := total_nonneg v _ cert.residue_sound ref
  have targets (a : Fin k) : 0 ≤ target a := mul_nonneg (div_nonneg (sub_nonneg.mpr γHigh) (by positivity)) source
  have amountGood : 0 ≤ amount := mul_nonneg γLow source
  have verified : ∀ p ∈ latest, p.Ready v ref amount ∧ p.RowBound couponScale i j H bound :=
    freshRoundsOutput_invariant (borel_compactFreshRound ref couponScale threshold target amount cap) _ _ _ _ _
      (k*cap) start _ known (fun p ok u =>
        compactFreshRound_rowInvariant ref couponScale threshold target amount targets amountGood cap i j H bound
          hH thresholds p ok u)
  have after := (compactFreshAfterBins out ref couponScale threshold γ cap render fallback π tape elapsed).2.2
  dsimp only at success after
  rw [after] at success
  change compactFreshResult ref target latest = some (buffer,final) at success
  cases state : latest with
  | none => simp [state, compactFreshResult] at success
  | some p =>
    have row := (verified p (by simp [state])).2.2
    simp only [state, compactFreshResult, Option.bind_some] at success
    split at success
    · cases stored : p.1.1 with
      | none => simp [stored] at success
      | some b =>
        simp only [stored, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
        obtain ⟨rfl, rfl⟩ := success
        have credit : 0 ≤ (p.credit : ℝ) * (12 * H) := by positivity
        simp only [CompactProgress.rowCharge, stored, Option.getD_some] at row
        linarith only [credit, row]
    · simp at success

end
end Cake.Cubic
