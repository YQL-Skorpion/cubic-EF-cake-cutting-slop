import Cake.Cubic.CompactCouponSequenceProbability
import Cake.Cubic.CompactSegmentedCouponRate
import Cake.Cubic.CompactParameters

/-! Uniform failure of the actual successive physical coupon blocks under a
passing histogram and the measured good training event. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

namespace CompactParameters

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation}
  {H : ChartTable n (Fin (parentCount n))} {S : CompactStock H}

omit [NeZero n] in
private theorem couponStock_from_subperm {q : ℕ} (s : Finset (Fin q)) (f : Stock q n)
    (L : List (PricedGroup n)) (sub : L.Subperm (s.toList.map f)) :
    ∃ live : Finset (Fin q), live ⊆ s ∧ L.Perm (live.toList.map f) ∧ live.card = L.length := by
  obtain ⟨pattern,perm,inside⟩ := sub
  obtain ⟨keys,subKeys,keyMap⟩ := List.sublist_map_iff.mp inside
  have unique : keys.Nodup := (Finset.nodup_toList s).sublist subKeys
  refine ⟨keys.toFinset,?_,?_,?_⟩
  · intro j hj
    exact Finset.mem_toList.mp (subKeys.subset (List.mem_toFinset.mp hj))
  · rw [keyMap] at perm
    exact perm.symm.trans ((List.toFinset_toList unique).map f).symm
  · rw [List.toFinset_card_of_nodup unique, ← perm.length_eq, keyMap,List.length_map]

set_option maxHeartbeats 4200000 in
theorem compactCouponSequence_uniform (menu : CompactMenuRun H S m rounds) (R : menu.Run)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (C : CleanupSelection S.physicalScale (menu.cleanupItems R irregular) (4 / (parentCount n : ℝ)))
    (hn : 2 ≤ n) (valid : (compactTrainingTable H menu.samples).Valid v)
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    (good : ∀ c ∈ R.snapshots, compactRecordPoints (menu.samples c.center) ∉
      compactMissedCenter v c.center H.cells S.physicalScale c.entering rounds (ENNReal.ofReal trainingTolerance))
    (π : ReplyPolicy v) :
    tapeLaw {tape | compactCouponSequenceOutput (cap := proposalCount n) touched (List.finRange n)
      (compactCouponCheckpoint H (CompactPreparedCoupons.fromRun H S menu R irregular C)) π tape = none} ≤
        ENNReal.ofReal (1 / 100) := by
  let data := CompactPreparedCoupons.fromRun H S menu R irregular C
  let admitStock (cs : List (Fin n)) (stock : List (PricedGroup n)) :=
    stock.Subperm (R.remaining.toList.map H.cells) ∧ cs.length ≤ n ∧
      R.remaining.card - stock.length ≤ touched * (n - cs.length)
  let δ : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ proposalCount n
  have threshold (h i : Fin n) : 0 ≤ data.threshold h i := (menu.couponThreshold_checked R h i).1
  have advance h cs stock out (ok : admitStock (h::cs) stock)
      (cert : CompactCyclePost v data.scale h (data.threshold h) touched stock (data.target h) out) :
      admitStock cs out.segment.trailing := by
    have trail : out.segment.trailing.Subperm stock :=
      (List.subperm_cons_self.trans List.subperm_cons_self).trans cert.parent_subperm
    refine ⟨trail.trans ok.1,by simpa using Nat.le_of_succ_le (show cs.length+1 ≤ n from ok.2.1),?_⟩
    have time : n - cs.length = (n - (h::cs).length) + 1 := by
      rw [List.length_cons]
      have : cs.length+1 ≤ n := ok.2.1
      omega
    rw [time,Nat.mul_succ]
    have count := cert.group_count
    have charge := cert.boundary.count
    have budget := ok.2.2
    omega
  have each h cs stock (ok : admitStock (h::cs) stock) awards (p : ReplyPolicy v) :
      tapeLaw {tape | compactFreshOwnerOutput (cap := proposalCount n) h touched (some (data,(awards,stock))) p tape = none} ≤ δ := by
    obtain ⟨live,subset,order,card⟩ := couponStock_from_subperm R.remaining H.cells stock ok.1
    have deleted : (R.remaining \ live).card ≤ touched*n := by
      rw [Finset.card_sdiff_of_subset subset,card]
      exact ok.2.2.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have permMass (h : Fin n) : total h stock.flatten = total h (live.toList.map H.cells).flatten := by
      rw [total_flatten_signed,total_flatten_signed]
      exact (order.map (total h)).sum_eq
    have ⟨_,qpos,reserveFine,fine,menuFine,_⟩ := size_bounds hn
    have base := menu.couponSubset_raw_mass S R (B := touched) hn qpos basic.2.2.1 reserveFine fine
      passes live subset deleted h
    have raw : (3/4 : ℝ) * H.rowTotal h ≤ total h stock.flatten := by
      apply (le_div_iff₀ (show 0 < H.rowTotal h from H.row_pos h)).mp
      have stockSound : Sound v (live.toList.map H.cells).flatten := by
        intro c hc i
        obtain ⟨parent,member,physical⟩ := List.mem_flatten.mp hc
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp member
        exact valid.1 g c physical i
      have sum := cells_collectFinset (byValue (v h)) H.cells live
      simp_rw [show ∀ g, (byValue (v h)).cells (H.cells g) = total h (H.cells g) from
        fun g => cells_actual (valid.1 g) h] at sum
      have mass : total h stock.flatten / H.rowTotal h = ∑ g ∈ live, H.numeric.raw h g := by
        rw [permMass, ← cells_actual stockSound, ← List.flatMap_def, sum, Finset.sum_div]
        rfl
      rwa [mass]
    have enoughMass := coupon_live_scaled_mass S menu R hn valid passes live subset deleted h
    rw [← permMass] at enoughMass
    have targets : 2 * (4 / (parentCount n : ℝ)) ≤ data.target h ∧ data.target h < 4 * (4 / (parentCount n : ℝ)) := by
      change 2 * (4 / (parentCount n : ℝ)) ≤ menu.compactCouponTarget R irregular C h ∧ _
      exact (menu.compactBeforeCoupon R irregular C valid irr qpos menuFine).2.1 h
    have old (g : PricedGroup n) (hg : g ∈ stock) : ∃ j ∈ S.eligibleParents, H.cells j = g := by
      obtain ⟨j,jl,eq⟩ := List.mem_map.mp (order.mem_iff.mp hg)
      exact ⟨j,R.remaining_subset (subset (Finset.mem_toList.mp jl)),eq⟩
    have fits (g : PricedGroup n) (hg : g ∈ stock) : total h g < data.target h / data.scale h ∧
        total h g + data.target h / data.scale h ≤ total h stock.flatten := by
      obtain ⟨j,hj,rfl⟩ := old g hg
      exact scaledTarget_geometry S hn h j hj targets enoughMass
    obtain ⟨ℓPositive, lower, enough⟩ := coupon_count_geometry S hn h targets.2
    have here : h ∈ R.snapshots.map CenterSnapshot.center := by
      rw [R.snapshots_centers]
      exact List.mem_finRange h
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp here
    generalize fnd : (R.snapshots.find? fun s => decide (s.center = h)) = found
    have foundExists : found.isSome = true := by
      cases found with
      | none => exact False.elim (by simpa [eq] using List.find?_eq_none.mp fnd c hc)
      | some t => rfl
    cases found with
    | none => simp at foundExists
    | some t =>
      have ht := List.mem_of_find?_eq_some fnd
      have center : t.center = h := of_decide_eq_true (List.find?_some (p := fun s => decide (CenterSnapshot.center s = h)) fnd)
      have thresholdEq : data.threshold h = t.training.threshold := by
        funext i
        change ((R.snapshots.find? fun s => decide (s.center = h)).map fun s => s.training.threshold i).getD 0 = _
        simp [fnd]
      obtain ⟨bad, measured, bound, cover⟩ := compactPooled_segmented_coupon_cover H S.physicalScale menu.samples S.eligibleParents
        (4 / (parentCount n : ℝ)) rounds valid R ht subset
        (S.physicalScale_pos t.center) basic.2.2.2.le (show 0 < (3/4 : ℝ) by norm_num)
        (good t ht) stock order (by simpa only [center] using raw) touched (data.target h)
        (by simpa only [center, show data.scale = S.physicalScale from rfl] using fits) ℓPositive
        (fun g hg => by
          obtain ⟨j,hj,rfl⟩ := old g hg
          simpa only [center] using lower j hj)
        (by simpa only [center] using enough)
      have est := compactFreshOwner_failure_le (cap := proposalCount n) h touched data awards stock p bad measured (by
        intro seed
        rw [thresholdEq, show data.scale = S.physicalScale from rfl]
        simpa only [center] using cover seed)
      refine est.trans (pow_le_pow_left' (bound.trans ?_) _)
      have numeric : ENNReal.ofReal (2 * trainingTolerance / (3/4 : ℝ)) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) := by
        apply ENNReal.ofReal_le_ofReal
        norm_num [trainingTolerance]
      rwa [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat] at numeric
  have initialStock (g : PricedGroup n) (hg : g ∈ data.live.toList.map H.cells) : Sound v g := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact valid.1 j
  have initialOk : admitStock (List.finRange n) (data.live.toList.map H.cells) := by
    refine ⟨List.Subperm.refl _,by simp,?_⟩
    simp [data,CompactPreparedCoupons.fromRun]
  have est := compactCouponSequence_failure_le (cap := proposalCount n) touched data δ threshold admitStock advance each
    (List.finRange n) (data.live.toList.map H.cells) [] π initialStock initialOk
  exact est.trans (by simpa only [List.length_finRange] using restore_budget hn)

end CompactParameters
end
end Cake.Cubic
