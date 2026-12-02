import Cake.Cubic.CompactTrialIrregular
import Cake.Cubic.CompactTrialReservePay
import Cake.Cubic.DrainTrialCleanupSelection

/-! Material outside the surviving regular chart is allocated by the
recorded small-item rule, with exactly the compact coupon padding. -/

namespace Cake.Cubic.CompactMenuRun

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k q m rounds : ℕ} [NeZero k]
    {H : ChartTable k (Fin q)} {S : CompactStock H}
    (out : CompactMenuRun H S m rounds)

abbrev Run := (compactTrainingTable H out.samples).CompactRun S.physicalScale compactCenterSamples
  (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents

variable (R : out.Run) (irregular : List (PricedGroup k))

def cleanupItems : List (PricedGroup k) :=
  irregular ++ (S.shared.toList.map fun p => H.cells p.val) ++
    TrainingFeatureTable.compactCleanup R ++
    (List.finRange k).flatMap (DrainWholePay.unused S.physicalScale R.credits S.reserveGroups)

def tryCleanup (i₀ : Fin k) : Option (CleanupSelection S.physicalScale (out.cleanupItems R irregular)
    (4 / (q : ℝ))) :=
  if valid : 0 ≤ 4 / (q : ℝ) ∧ ∀ i p,
      0 ≤ cleanupValues S.physicalScale (out.cleanupItems R irregular) i p ∧
        cleanupValues S.physicalScale (out.cleanupItems R irregular) i p ≤ 4 / (q : ℝ) then
    some (CleanupSelection.choose i₀ S.physicalScale _ valid.1 valid.2)
  else none

theorem cleanupItems_valid {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (C : PricedGroup k) (mem : C ∈ out.cleanupItems R irregular) :
    Sound v C ∧ ∀ i, 0 ≤ pricedRowValue S.physicalScale i C ∧
      pricedRowValue S.physicalScale i C ≤ 4 / (q : ℝ) := by
  have props : Sound v C ∧ ∀ i, pricedRowValue S.physicalScale i C ≤ 4 / (q : ℝ) := by
    simp only [cleanupItems, List.mem_append, or_assoc] at mem
    rcases mem with h | h | h | h
    · exact ⟨irr.sound C h, fun i => irr.scaled_cap S i C h⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      refine ⟨valid.1 p.val, fun i => ?_⟩
      change S.physicalScale i * total i (H.cells p.val) ≤ _
      rw [S.physicalScale_parent]
      exact (S.market.scaled_le_price i p).trans (S.priceBounds p).2
    · exact ⟨TrainingFeatureTable.compactCleanup_sound valid R h, fun i =>
        TrainingFeatureTable.compactCleanup_cap valid R (fun j => (S.physicalScale_pos j).le)
          S.eligible_cap i h⟩
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
      have nonnegative (i : Fin k) := (R.credit_bounds i).1
      have own : C ∈ S.reserveGroups j := by
        rw [← DrainWholePay.selected_order S.physicalScale R.credits S.reserveGroups nonnegative j]
        exact List.mem_append_right _ hj
      exact ⟨S.reserveGroups_sound valid.1 j C own, fun i => S.reserveGroups_cap i j C own⟩
  exact ⟨props.1, fun i => ⟨mul_nonneg (S.physicalScale_pos i).le (total_nonneg v C props.1 i), props.2 i⟩⟩

theorem tryCleanup_success {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irr : IrregularItemsPost v H (compactIrregular H).toList irregular) (i₀ : Fin k) :
    ∃ C, out.tryCleanup R irregular i₀ = some C := by
  unfold tryCleanup
  have h (i : Fin k) (p : Fin (out.cleanupItems R irregular).length) :
      0 ≤ cleanupValues S.physicalScale (out.cleanupItems R irregular) i p ∧
        cleanupValues S.physicalScale (out.cleanupItems R irregular) i p ≤ 4 / (q : ℝ) :=
    (out.cleanupItems_valid R irregular valid irr _ (List.get_mem ..)).2 i
  rw [dif_pos ⟨by positivity, h⟩]
  exact ⟨_, rfl⟩

variable (C : CleanupSelection S.physicalScale (out.cleanupItems R irregular) (4 / (q : ℝ)))

def compactCouponTarget (i : Fin k) : ℝ :=
  DrainWholePay.unpaid S.physicalScale R.credits S.reserveGroups i + C.credit i + 2 * (4 / (q : ℝ))

theorem compactBeforeCoupon {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (hq : 0 < q) (fine : 1024 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ)) :
    (∀ i, Sound v (C.appendAwards (out.paidAwards R) i)) ∧
    (∀ i, 2 * (4 / (q : ℝ)) ≤ out.compactCouponTarget R irregular C i ∧
      out.compactCouponTarget R irregular C i < 4 * (4 / (q : ℝ))) ∧
    Supports (fun i j => pricedRowValue S.physicalScale i (C.appendAwards (out.paidAwards R) j))
      (out.compactCouponTarget R irregular C) (fun i j => R.learnedMargin i j + R.crossGap i j) := by
  have paid := out.paidAwards_checked valid R hq fine
  have safe (p : Fin (out.cleanupItems R irregular).length) : Sound v ((out.cleanupItems R irregular).get p) :=
    (out.cleanupItems_valid R irregular valid irr _ (List.get_mem ..)).1
  refine ⟨?_, ?_, ?_⟩
  · intro i p hp j
    rcases List.mem_append.mp hp with h | h
    · exact paid.1 i p h j
    · exact C.awards_sound safe i p h j
  · intro i
    unfold compactCouponTarget
    constructor <;> linarith only [(paid.2.1 i).1, (paid.2.1 i).2, (C.bounded i).1, (C.bounded i).2]
  · intro i j
    have hs := ((paid.2.2.1.add (C.support safe)).translate (2 * (4 / (q : ℝ)))) i j
    simpa only [compactCouponTarget, CleanupSelection.appendAwards, pricedRowValue_append, add_zero] using hs

theorem compactBeforeCoupon_content {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (hq : 0 < q) (fine : 1024 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (C.appendAwards (out.paidAwards R) i)) +
      w.cells (TrainingFeatureTable.compactRetained R) = ∑ p, w.cells (H.cells p) := by
  let unpaidGroup := DrainWholePay.unused S.physicalScale R.credits S.reserveGroups
  have unused (buyers : List (Fin k)) :
      w.cells (buyers.flatMap unpaidGroup).flatten =
        (buyers.map fun i => w.cells (unpaidGroup i).flatten).sum := by
    induction buyers with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.flatten_append, Content.cells_append, List.map_cons, List.sum_cons, ih]
  have contains : w.cells (out.cleanupItems R irregular).flatten =
      (∑ p ∈ compactIrregular H, w.cells (H.cells p)) +
      (∑ p ∈ S.shared, w.cells (H.cells p.val)) +
      w.cells (TrainingFeatureTable.compactCleanup R).flatten +
      ∑ i, w.cells (unpaidGroup i).flatten := by
    simp only [cleanupItems, List.flatten_append, Content.cells_append]
    rw [irr.content B w, cells_collectFinset, ← List.flatMap_def, cells_collectFinset]
    rw [show (DrainWholePay.unused S.physicalScale R.credits S.reserveGroups) = unpaidGroup from rfl,
      unused, ← List.ofFn_eq_map, Fin.sum_ofFn]
  have paid := (out.paidAwards_checked valid R hq fine).2.2.2 B w
  have train := TrainingFeatureTable.compactContent valid R w
  rw [C.conserve_appended, contains]
  change (∑ i, w.cells (out.paidAwards R i)) + _ + w.cells (TrainingFeatureTable.compactRetained R) = _
  calc
    _ = ((∑ i, w.cells (out.paidAwards R i)) + ∑ i, w.cells (unpaidGroup i).flatten) +
        (∑ p ∈ compactIrregular H, w.cells (H.cells p)) +
        (∑ p ∈ S.shared, w.cells (H.cells p.val)) +
        (w.cells (TrainingFeatureTable.compactCleanup R).flatten +
          w.cells (TrainingFeatureTable.compactRetained R)) := by
      ac_rfl
    _ = (∑ i, w.cells (S.reserveChart i)) + (∑ p ∈ S.shared, w.cells (H.cells p.val)) +
        ((∑ i, w.cells (TrainingFeatureTable.compactAwards R i)) +
          w.cells (TrainingFeatureTable.compactCleanup R).flatten +
          w.cells (TrainingFeatureTable.compactRetained R)) +
        ∑ p ∈ compactIrregular H, w.cells (H.cells p) := by
      rw [paid]
      ac_rfl
    _ = _ := by rw [train]; exact S.stock_content w

end
end Cake.Cubic.CompactMenuRun

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
noncomputable section

variable {k q m : ℕ} [NeZero k]

def compactPreCouponDialogue (H : ChartTable k (Fin q)) (S : CompactStock H) (fallback : Fin q)
    (rounds : ℕ) (seed : CompactSeeds k m) :
    Dialogue (Fin k) (CompactMenuRun H S m rounds × List (PricedGroup k)) :=
  (compactRefineIrregular H).bind fun irregular =>
    (compactTrainingDialogue H S fallback rounds seed).bind fun training =>
      .ret (training, irregular)

theorem compactPreCouponDialogue_checked (H : ChartTable k (Fin q)) (S : CompactStock H) (fallback : Fin q)
    (rounds : ℕ) (seed : CompactSeeds k m) (v : Fin k → Valuation) (sound : ∀ g, Sound v (H.cells g))
    (hq : 0 < q) :
    Dialogue.Checked v (fun pair : CompactMenuRun H S m rounds × List (PricedGroup k) =>
      (compactTrainingTable H pair.1.samples).Valid v ∧
      IrregularItemsPost v H (compactIrregular H).toList pair.2 ∧
      ∃ R, pair.1.result = some R ∧ ∀ i₀, ∃ C, pair.1.tryCleanup R pair.2 i₀ = some C)
      (compactIrregularCharge H + k * (m * (k + 1))) (compactPreCouponDialogue H S fallback rounds seed) := by
  unfold compactPreCouponDialogue
  apply (compactRefineIrregular_checked H hq v sound).bind
  intro irr hIrr
  simpa only [Nat.add_zero] using (compactTrainingDialogue_checked H S fallback rounds seed v sound).bind
    (fun train => .ret (train, irr)) (n := 0)
    (p' := fun pair : CompactMenuRun H S m rounds × List (PricedGroup k) =>
      (compactTrainingTable H pair.1.samples).Valid v ∧
      IrregularItemsPost v H (compactIrregular H).toList pair.2 ∧
      ∃ R, pair.1.result = some R ∧ ∀ i₀, ∃ C, pair.1.tryCleanup R pair.2 i₀ = some C)
    (fun train h => .ret (by
      obtain ⟨valid, R, found⟩ := h
      exact ⟨valid, hIrr, R, found, train.tryCleanup_success R irr valid hIrr⟩))

end
end Cake.Cubic
