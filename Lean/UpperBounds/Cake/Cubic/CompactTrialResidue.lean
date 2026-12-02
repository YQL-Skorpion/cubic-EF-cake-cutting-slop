import Cake.Cubic.CompactTrialResult
import Cake.Cubic.CertificateResidue

/-! The retained regular stock covers the coupon cost in every
normalized entering row. Thus the accepted residual bank can be
normalized directly in the comparison rows of the Fisher market. -/

namespace Cake.Cubic.CompactMenuRun

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k q m rounds : ℕ} [NeZero k]
    {H : ChartTable k (Fin q)} {S : CompactStock H}
    (out : CompactMenuRun H S m rounds) (R : out.Run)

theorem eligible_raw_cap (i : Fin k) {p : Fin q} (hp : p ∈ S.eligibleParents) :
    H.numeric.raw i p ≤ 2 / (q : ℝ) := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hp
  have reg := (regularParent_rows (Finset.mem_sdiff.mp r.property).2 i).2
  exact reg.trans_eq (by ring)

theorem couponStock_raw_lower {B : ℕ} {β : ℝ}
    (hk : 2 ≤ k) (hq : 0 < q) (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) (i : Fin k) :
    3 / 4 + 2 * (B : ℝ) * k / q ≤ ∑ p ∈ R.remaining, H.numeric.raw i p := by
  let row := H.numeric.raw i
  let retired := S.eligibleParents \ R.remaining
  have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have partition := S.stock_partition_sum row
  rw [show ∑ p, row p = 1 from H.numeric.raw_total i] at partition
  have remove := Finset.sum_sdiff (f := row) R.remaining_subset
  change (∑ p ∈ retired, row p) + (∑ p ∈ R.remaining, row p) = ∑ p ∈ S.eligibleParents, row p at remove
  rw [← remove] at partition
  have reserve := S.reserve_raw_mass hq reserveFine i
  change (∑ p ∈ S.reserved, row p.val) ≤ _ at reserve
  have irregular : (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), row p) ≤ 5 * β := by
    have h := (irregular_histogram_bounds H.numeric.raw β (by simpa only [Fintype.card_fin] using hk)
      (by simpa only [Fintype.card_fin] using hq) (by simpa only [Fintype.card_fin] using passes)).2 i
    simpa only [Fintype.card_fin] using h
  have shared : (∑ p ∈ S.shared, row p.val) ≤ (k : ℝ) * (2 / (q : ℝ)) := by
    have count : (S.shared.card : ℝ) ≤ k :=
      Nat.cast_le.mpr (S.shared_count.trans (Nat.sub_le _ _))
    calc
      _ ≤ ∑ _p ∈ S.shared, 2 / (q : ℝ) := Finset.sum_le_sum fun p _ => by
        have h := (regularParent_rows (Finset.mem_sdiff.mp p.property).2 i).2
        exact h.trans_eq (by ring)
      _ = S.shared.card * (2 / (q : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right count (by positivity)
  have retiredVal : (∑ p ∈ retired, row p) ≤ ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) := by
    have count := R.deletion_count
    rw [List.length_finRange, Fintype.card_fin] at count
    have retireClassical : retired =
        @sdiff (Finset (Fin q)) (@Finset.instSDiff (Fin q) (Classical.decEq _))
          S.eligibleParents R.remaining := by
      ext p
      simp [retired]
    rw [← retireClassical] at count
    have casted : (retired.card : ℝ) ≤ ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 := by
      have larger := count.trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ (Nat.sub_le k 1)))
      have norm : (retired.card : ℝ) ≤ (k : ℝ) * (((rounds : ℝ) + 1) * k) := by
        exact_mod_cast larger
      exact norm.trans_eq (by ring)
    calc
      _ ≤ ∑ _p ∈ retired, 2 / (q : ℝ) :=
        Finset.sum_le_sum fun p hp => eligible_raw_cap (S := S) i (Finset.mem_sdiff.mp hp).1
      _ = retired.card * (2 / (q : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right casted (by positivity)
  have budget : 32 * (k : ℝ) / q + (k : ℝ) * (2 / (q : ℝ)) +
      ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) + 2 * (B : ℝ) * k / q ≤ 1 / 16 := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have square : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right k1 kp.le]
    have top : 2 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ) / 16 := by
      linarith only [fine]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    have equivalent :
        (32 * (k : ℝ) / q + (k : ℝ) * (2 / (q : ℝ)) +
          ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) + 2 * (B : ℝ) * k / q) * 16 =
        (16 * (34 * (k : ℝ) + 2 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 + 2 * (B : ℝ) * k)) / q := by ring
    rw [equivalent]
    apply (div_le_one qp).mpr
    have Bsquare := mul_le_mul_of_nonneg_left square (show 0 ≤ (B : ℝ) by positivity)
    nlinarith only [top, square, Bsquare]
  linarith only [partition, reserve, irregular, shared, retiredVal, budget, small]

theorem couponStock_value {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v) (i : Fin k) :
    total i (out.couponStock R).flatten / H.rowTotal i = ∑ p ∈ R.remaining, H.numeric.raw i p := by
  have collection := cells_collectFinset (byValue (v i)) H.cells R.remaining
  simp_rw [show ∀ p, (byValue (v i)).cells (H.cells p) = total i (H.cells p) from
    fun p => cells_actual (valid.1 p) i] at collection
  have sound (c : Cell k) (hc : c ∈ (out.couponStock R).flatten) (j : Fin k) : c.mass j = c.interval.value (v j) := by
    obtain ⟨p, hp, mem⟩ := List.mem_flatten.mp hc
    exact out.couponStock_sound R valid p hp c mem j
  rw [← cells_actual sound, couponStock, ← List.flatMap_def, collection]
  exact Finset.sum_div ..

theorem couponResidue_raw_bounds {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    {B : ℕ} {β : ℝ} {a : CompactCouponBatch k} {t : Fin k → ℝ}
    (cert : CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B t (List.finRange k)
      (out.couponStock R) a)
    (hk : 2 ≤ k) (hq : 0 < q) (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) (i : Fin k) :
    3 / 4 ≤ total i a.residue / H.rowTotal i ∧ total i a.residue / H.rowTotal i ≤ 1 := by
  have rowpos : 0 < H.rowTotal i := H.row_pos i
  have cap (p : PricedGroup k) (hp : p ∈ out.couponStock R) : total i p ≤ 2 * compactRawUnit H i := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    have hi := eligible_raw_cap (S := S) i (R.remaining_subset (Finset.mem_toList.mp hg))
    change total i (H.cells g) / H.rowTotal i ≤ 2 / (q : ℝ) at hi
    exact ((div_le_iff₀ rowpos).mp hi).trans_eq (by unfold compactRawUnit; ring)
  have loss := cert.taken_cap i (2 * compactRawUnit H i)
    (by unfold compactRawUnit; positivity) cap
  rw [List.length_finRange, show (B : ℝ) * k * (2 * compactRawUnit H i) =
    (2 * (B : ℝ) * k / q) * H.rowTotal i by unfold compactRawUnit; ring] at loss
  have balance := cert.conservation ℝ (byValue (v i))
  have whole : Sound v (out.couponStock R).flatten := by
    intro c hc j
    obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp hc
    exact out.couponStock_sound R valid g hg c hc j
  rw [cells_actual cert.residue_sound, cells_actual whole] at balance
  have converted : (a.coupons.map (fun c => (byValue (v i)).cells c.2.segment.taken)).sum =
      (a.coupons.map (fun c => total i c.2.segment.taken)).sum := by
    congr 1
    exact List.map_congr_left fun c hc => cells_actual (cert.awards_sound c hc) i
  rw [converted] at balance
  have before := out.couponStock_raw_lower R hk hq small reserveFine fine passes i
  rw [← out.couponStock_value R valid i] at before
  have lower := (le_div_iff₀ rowpos).mp before
  have maxBefore : total i (out.couponStock R).flatten / H.rowTotal i ≤ 1 := by
    rw [out.couponStock_value R valid, ← H.numeric.raw_total i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => H.numeric.raw_nonneg i p
  have upper := (div_le_iff₀ rowpos).mp maxBefore
  have used : 0 ≤ (a.coupons.map (fun c => total i c.2.segment.taken)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact total_nonneg v _ (cert.awards_sound c hc) i
  exact ⟨(le_div_iff₀ rowpos).mpr (by nlinarith only [lower, loss, balance]),
    (div_le_iff₀ rowpos).mpr (by linarith only [upper, used, balance])⟩

theorem couponThreshold_height_bound (h i : Fin k) : out.couponThreshold R h i ≤ R.maxHeight := by
  unfold couponThreshold
  generalize test : (R.snapshots.find? fun s => decide (CenterSnapshot.center s = h)) = found
  cases found with
  | none => exact R.maxHeight_nonneg
  | some current => exact R.snapshot_threshold_le_height (List.mem_of_find?_eq_some test) i

theorem couponStock_row_difference (p : PricedGroup k) (hp : p ∈ out.couponStock R) (i j : Fin k) :
    |pricedRowValue S.physicalScale i p - pricedRowValue S.physicalScale j p| ≤ R.maxHeight := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  have remains := Finset.mem_toList.mp hg
  have one (i j : Fin k) :
      pricedRowValue S.physicalScale i (H.cells g) - pricedRowValue S.physicalScale j (H.cells g) ≤
        R.maxHeight := by
    have read : j ∈ R.snapshots.map CenterSnapshot.center := by
      rw [R.snapshots_centers]
      simp
    obtain ⟨center, observed, ij⟩ := List.mem_map.mp read
    have offered :
        Sum.inl g ∈ (compactTrainingTable H out.samples).compactOffers compactCenterSamples
          S.eligibleParents center.center g := by
      rw [TrainingFeatureTable.compactOffers, if_pos (R.remaining_subset remains)]
      unfold TrainingFeatureTable.offers
      apply trainingOffers_whole
      rfl
    have h := (R.snapshot_feature_pass observed i remains offered).trans (R.snapshot_threshold_le_height observed i)
    rw [ij] at h
    exact h
  exact abs_le.mpr ⟨by linarith only [one j i], one i j⟩

private theorem compact_checked_boundaries {scale : Fin k → ℝ} {owner : Fin k} {T : Fin k → ℝ}
    {D : ℝ} {L U parent : PricedGroup k} (good : compactBoundaryTest scale owner T L U)
    (threshold : ∀ i, T i ≤ D) (value : ∀ i, total i L + total i U = total i parent)
    (whole : ∀ i, |pricedRowValue scale i parent - pricedRowValue scale owner parent| ≤ D)
    (i j : Fin k) :
    |pricedRowValue scale i L - pricedRowValue scale j L| ≤ 3 * D ∧
      |pricedRowValue scale i U - pricedRowValue scale j U| ≤ 3 * D := by
  have lm (i : Fin k) := (compactBoundaryTest_bounds scale owner T L U good i).1.trans (threshold i)
  have rm (i : Fin k) := (compactBoundaryTest_bounds scale owner T L U good i).2.1.trans (threshold i)
  have hsum (i : Fin k) : pricedRowValue scale i L + pricedRowValue scale i U =
      pricedRowValue scale i parent := by
    simp only [pricedRowValue, ← mul_add, value]
  have lowerL (i : Fin k) : -2 * D ≤ pricedRowValue scale i L - pricedRowValue scale owner L := by
    linarith only [(abs_le.mp (whole i)).1, hsum i, hsum owner, rm i]
  have lowerU (i : Fin k) : -2 * D ≤ pricedRowValue scale i U - pricedRowValue scale owner U := by
    linarith only [(abs_le.mp (whole i)).1, hsum i, hsum owner, lm i]
  exact ⟨abs_le.mpr ⟨by linarith only [lowerL i, lm j], by linarith only [lm i, lowerL j]⟩,
    abs_le.mpr ⟨by linarith only [lowerU i, rm j], by linarith only [rm i, lowerU j]⟩⟩

theorem couponResidue_fragment_difference {v : Fin k → Valuation}
    {B : ℕ} {a : CompactCouponBatch k} {t : Fin k → ℝ}
    (cert : CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B t (List.finRange k)
      (out.couponStock R) a) (f : CompactParentFragment k) (hf : f ∈ a.parentFragments) (i j : Fin k) :
    |pricedRowValue S.physicalScale i f.piece - pricedRowValue S.physicalScale j f.piece| ≤ 3 * R.maxHeight := by
  rw [CompactCouponBatch.parentFragments, List.mem_append] at hf
  rcases hf with parts | untouched
  · obtain ⟨c, hc, keep⟩ := List.mem_flatMap.mp parts
    obtain ⟨first, last, pass, _, _, start, finish⟩ := cert.provenance c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at keep
    rcases keep with h | h
    · subst f
      exact (compact_checked_boundaries pass.first (out.couponThreshold_height_bound R c.1) start
        (fun j => out.couponStock_row_difference R _ first j c.1) i j).1
    · subst f
      exact (compact_checked_boundaries pass.last (out.couponThreshold_height_bound R c.1) finish
        (fun j => out.couponStock_row_difference R _ last j c.1) i j).2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp untouched
    exact (out.couponStock_row_difference R p (cert.remaining p hp) i j).trans (by
      linarith only [R.maxHeight_nonneg])

theorem couponResidue_scaled_mass {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    {B : ℕ} {β : ℝ} {a : CompactCouponBatch k} {t : Fin k → ℝ}
    (cert : CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B t (List.finRange k)
      (out.couponStock R) a)
    (hk : 2 ≤ k) (hq : 0 < q) (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) (i : Fin k) :
    3 / 32 ≤ pricedRowValue S.physicalScale i a.residue ∧ pricedRowValue S.physicalScale i a.residue ≤ 2 := by
  have h := out.couponResidue_raw_bounds R valid cert hk hq small reserveFine fine passes i
  have hb := S.scaleBounds i
  have nonneg := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans h.1
  have lower := mul_le_mul hb.1 h.1 (by norm_num) (S.market.scale_pos i).le
  have upper := mul_le_mul hb.2 h.2 nonneg (by norm_num)
  have form : pricedRowValue S.physicalScale i a.residue =
      S.market.scale i * (total i a.residue / H.rowTotal i) := by
    unfold pricedRowValue CompactStock.physicalScale
    ring
  rw [form]
  exact ⟨by norm_num at lower ⊢; exact lower, by simpa only [mul_one] using upper⟩

theorem couponResidue_fragment_count {v : Fin k → Valuation}
    {B : ℕ} {a : CompactCouponBatch k} {t : Fin k → ℝ}
    (cert : CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B t (List.finRange k)
      (out.couponStock R) a) : a.parentFragments.length ≤ q + 2 * k := by
  have paidCount : a.coupons.length = k := by simpa using congrArg List.length cert.order
  have count : (out.couponStock R).length ≤ q := by
    unfold couponStock
    simpa only [List.length_map, Finset.length_toList, Fintype.card_fin] using
      Finset.card_le_univ R.remaining
  have twice (cs : List (Fin k × CompactSelectedCoupon k)) :
      (cs.flatMap fun c => [⟨c.2.firstParent, c.2.segment.startPrefix, CompactParentPortion.prefix⟩,
        ⟨c.2.lastParent, c.2.segment.lastSuffix, CompactParentPortion.suffix⟩] : List (CompactParentFragment k)).length
          = 2 * cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp
      omega
  unfold CompactCouponBatch.parentFragments
  rw [List.length_append, twice, paidCount, List.length_map]
  have h := cert.remaining_count.trans count
  omega

theorem couponResidue_row_difference {v : Fin k → Valuation}
    {B : ℕ} {a : CompactCouponBatch k} {t : Fin k → ℝ}
    (cert : CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B t (List.finRange k)
      (out.couponStock R) a) (i j : Fin k) :
    |pricedRowValue S.physicalScale i a.residue - pricedRowValue S.physicalScale j a.residue| ≤
      (q + 2 * (k : ℝ)) * (3 * R.maxHeight) := by
  let value (i : Fin k) (f : CompactParentFragment k) := pricedRowValue S.physicalScale i f.piece
  have combine (ls : List (CompactParentFragment k)) (impl : ∀ f ∈ ls, f ∈ a.parentFragments) :
      |pricedRowValue S.physicalScale i (ls.map CompactParentFragment.piece).flatten -
        pricedRowValue S.physicalScale j (ls.map CompactParentFragment.piece).flatten| ≤
        (ls.length : ℝ) * (3 * R.maxHeight) := by
    induction ls with
    | nil => simp [pricedRowValue, total]
    | cons f fs ih =>
      have h := out.couponResidue_fragment_difference R cert f (impl f (by simp)) i j
      have tail := ih (fun f hf => impl f (List.mem_cons_of_mem _ hf))
      simp only [List.map_cons, List.flatten_cons, pricedRowValue_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_sub_add_comm]
      have sum := abs_add_le
        (value i f - value j f)
        (pricedRowValue S.physicalScale i (fs.map CompactParentFragment.piece).flatten -
          pricedRowValue S.physicalScale j (fs.map CompactParentFragment.piece).flatten)
      exact sum.trans ((add_le_add h tail).trans_eq (by ring))
  rw [← a.parentFragments_eq]
  exact (combine a.parentFragments (fun _ h => h)).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast out.couponResidue_fragment_count R cert)
    (mul_nonneg (by norm_num) R.maxHeight_nonneg))

/-- Normalize directly in the market rows when the selected piece has
the certified comparison bound and is contained in the residue. -/
theorem normalizeCouponResidue_piece (residue piece : PricedGroup k)
    {D E : ℝ} (residueMass : ∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i residue)
    (pieceBound : ∀ i j,
      |pricedRowValue S.physicalScale i piece - pricedRowValue S.physicalScale j piece| ≤ D)
    (residueBound : ∀ i j,
      |pricedRowValue S.physicalScale i residue - pricedRowValue S.physicalScale j residue| ≤ E)
    (nonnegative : ∀ i, 0 ≤ pricedRowValue S.physicalScale i piece)
    (contained : ∀ i, pricedRowValue S.physicalScale i piece ≤ pricedRowValue S.physicalScale i residue)
    (i j : Fin k) :
    |pricedRowValue S.physicalScale i piece / pricedRowValue S.physicalScale i residue -
      pricedRowValue S.physicalScale j piece / pricedRowValue S.physicalScale j residue| ≤
      (D + E) / (3 / 32) :=
  normalize_residue (by norm_num) residueMass pieceBound residueBound nonnegative contained i j

def protectedResidualScale (S : CompactStock H) (purchased : ProtectedCoupons k) (i : Fin k) : ℝ :=
  S.physicalScale i / pricedRowValue S.physicalScale i purchased.physical.residue

theorem protectedCouponDialogue_normalized {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irregular : List (PricedGroup k)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (selection : CleanupSelection S.physicalScale (out.cleanupItems R irregular) (4 / (q : ℝ)))
    (B : ℕ) (enough : B ≤ rounds) {cap : ℕ} (seeds : Fin k → Fin cap → UnitPoint × UnitPoint)
    (hk : 2 ≤ k) (hq : 0 < q) {β : ℝ} (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (paymentFine : 1024 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) :
    Dialogue.Checked v (fun result => ∀ purchased, result = some purchased →
      (∀ j, Sound v (purchased.awards j)) ∧ Sound v purchased.physical.residue ∧
      (∀ i, 3 / 32 ≤ pricedRowValue S.physicalScale i purchased.physical.residue ∧
        pricedRowValue S.physicalScale i purchased.physical.residue ≤ 2) ∧
      (∀ i, 0 < protectedResidualScale S purchased i ∧
        pricedRowValue (protectedResidualScale S purchased) i purchased.physical.residue = 1) ∧
      Supports (fun i j => pricedRowValue (protectedResidualScale S purchased) i (purchased.awards j))
        (fun _ => 0) (fun i j => R.crossGap i j / 2) ∧
      (∀ i j, |pricedRowValue S.physicalScale i purchased.physical.residue -
        pricedRowValue S.physicalScale j purchased.physical.residue| ≤
          (q + 2 * (k : ℝ)) * (3 * R.maxHeight)) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        (∑ i, w.cells (purchased.awards i)) + w.cells purchased.physical.residue =
          ∑ p, w.cells (H.cells p))
      (k * (cap * (2 * (k + 1)))) (out.protectedCouponDialogue R irregular selection B seeds) := by
  apply Market.checked_imp (out.protectedCouponDialogue_checked R valid irregular irr selection B enough seeds hq paymentFine)
  intro result verified purchased eq
  obtain ⟨awardsSound, residueSound, margins, _, batch, conservation⟩ := verified purchased eq
  have mass (i : Fin k) := out.couponResidue_scaled_mass R valid batch hk hq small reserveFine fine passes i
  have pos (i : Fin k) : 0 < pricedRowValue S.physicalScale i purchased.physical.residue :=
    (by norm_num : (0 : ℝ) < 3 / 32).trans_le (mass i).1
  have scale_value (i : Fin k) (C : PricedGroup k) :
      pricedRowValue (protectedResidualScale S purchased) i C =
      pricedRowValue S.physicalScale i C / pricedRowValue S.physicalScale i purchased.physical.residue := by
    change (S.physicalScale i / pricedRowValue S.physicalScale i purchased.physical.residue) * total i C =
      S.physicalScale i * total i C / pricedRowValue S.physicalScale i purchased.physical.residue
    ring
  refine ⟨awardsSound, residueSound, mass, ?_, ?_, out.couponResidue_row_difference R batch, conservation⟩
  · intro i
    refine ⟨div_pos (S.physicalScale_pos i) (pos i), ?_⟩
    rw [scale_value, div_self (pos i).ne']
  · intro i j
    have many := margins i j
    simp only [sub_self, zero_add] at many ⊢
    rw [scale_value, scale_value, ← sub_div]
    have dg : 0 ≤ R.crossGap i j := by
      unfold CompactCenters.crossGap
      split
      · exact le_rfl
      · exact div_nonneg R.maxHeight_nonneg (by positivity)
    exact (div_le_div_of_nonneg_left dg (pos i) (mass i).2).trans
      (div_le_div_of_nonneg_right many (pos i).le)

end
end Cake.Cubic.CompactMenuRun
