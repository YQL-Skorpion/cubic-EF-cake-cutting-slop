import Cake.Cubic.CompactFreshCharge
import Cake.Cubic.CompactCouponBadMass

/-! The bin-label draw assigns whole retained logical fragments. Their
reference row values and restricted original-parent bad masses are both
additive under the actual bin assignment. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped BigOperators ENNReal Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

omit [NeZero k] in
theorem ParentContent.total_getElem {A : Type} [AddCommMonoid A] (w : ParentContent k A)
    (C : TaggedParentChart k) : w.total C = ∑ p : Fin C.length, w.value C[p.val] := by
  rw [← Fin.sum_ofFn, List.ofFn_getElem_eq_map]
  rfl

omit [NeZero k] in
theorem taggedPhysicalBins_parentContent {m b : ℕ} {A : Type} [AddCommMonoid A]
    (fragment : Fin m → TaggedParentChart k) (label : Fin m → Fin b) (bin : Fin b)
    (w : ParentContent k A) :
    w.total (taggedPhysicalBins fragment label bin) = ∑ i, if label i = bin then w.total (fragment i) else 0 := by
  have flatten (L : List (TaggedParentChart k)) : w.total L.flatten = (L.map w.total).sum := by
    induction L with
    | nil => rfl
    | cons c cs ih => simp [ih]
  rw [taggedPhysicalBins, flatten, List.map_ofFn, Fin.sum_ofFn]
  exact Finset.sum_congr rfl fun p _ => by by_cases h : label p = bin <;> simp [h, ParentContent.total]

omit [NeZero k] in
theorem originalBadContent_le_value (v : Fin k → Valuation) (scale threshold : Fin k → ℝ) (ref : Fin k)
    (C : TaggedParentChart k) :
    (originalBadContent v scale threshold ref).total C ≤
      ENNReal.ofReal ((byValue (v ref)).cells (taggedCells C)) := by
  induction C with
  | nil => simp [ParentContent.total, taggedCells]
  | cons c cs ih =>
    have part (d : TaggedParentCell k) :
        (originalBadContent v scale threshold ref).value d ≤ ENNReal.ofReal (d.cell.interval.value (v ref)) := by
      rw [Component.value, Valuation.mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (v ref).measure _)]
      exact Measure.le_iff'.mp Measure.restrict_le_self _
    have lower : 0 ≤ c.cell.interval.value (v ref) := (v ref).mass_nonneg ..
    change (originalBadContent v scale threshold ref).value c + (originalBadContent v scale threshold ref).total cs ≤ _
    simp only [taggedCells, List.map_cons, Content.cells, Content.chart, List.sum_cons, byValue]
    rw [ENNReal.ofReal_add lower (by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact (v ref).mass_nonneg ..)]
    exact add_le_add (part c) ih

omit [NeZero k] in
theorem CompactCouponBatchPost.tagged_fragment_bad_le {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ}
    {B : ℕ} {target : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k} (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) (ref : Fin k) (test : Fin k → ℝ) :
    let w := originalBadContent v scale test ref
    w.total f.tagged ≤ w.total (tagWholeParent f.original) := by
  let w := originalBadContent v scale test ref
  let F := f.tagged
  let P := tagWholeParent f.original
  have sizeF : F.length = f.piece.length := by simp [F, CompactParentFragment.tagged]
  have sizeP : P.length = f.original.length := by
    have eq := congrArg List.length (taggedCells_tagWholeParent f.original)
    simpa [P, taggedCells] using eq
  have slotFits (i : Fin F.length) : f.originalSlot i.val < P.length := by
    have inside : i.val < f.piece.length := sizeF ▸ i.isLt
    obtain ⟨_, _, source, _⟩ := cert.tagged_fragment_entry hf i.val inside
    exact sizeP.symm ▸ (List.getElem?_eq_some_iff.mp source).1
  let g (i : Fin F.length) : Fin P.length := ⟨f.originalSlot i.val, slotFits i⟩
  have injective : Function.Injective g := by
    intro a b same
    apply Fin.ext
    have eq := congrArg Fin.val same
    change f.originalSlot a.val = f.originalSlot b.val at eq
    cases portion : f.portion <;> simp only [CompactParentFragment.originalSlot, portion] at eq <;> omega
  have pieceWise (i : Fin F.length) : w.value F[i.val] ≤ w.value P[(g i).val] := by
    have inside : i.val < f.piece.length := sizeF ▸ i.isLt
    obtain ⟨old, _, source, shown⟩ := cert.tagged_fragment_entry hf i.val inside
    have geometry : (f.piece.map Cell.interval)[i.val]? = some f.piece[i.val].interval := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some]
    obtain ⟨_, oldInterval, sourceInterval, lo, hi⟩ := cert.fragment_ancestor hf geometry
    rw [List.getElem?_map, source, Option.map_some, Option.some.injEq] at sourceInterval
    subst oldInterval
    have parentEntry : P[(g i).val] = ⟨old, f.original, f.originalSlot i.val,
        fun j => total j (f.original.take (f.originalSlot i.val))⟩ := by
      apply Option.some.inj
      exact (List.getElem?_eq_getElem (g i).isLt).symm.trans (tagWholeParent_getElem? f.original source)
    change w.value f.tagged[i.val] ≤ _
    rw [shown, parentEntry]
    have subset : Ioc f.piece[i.val].interval.left.val f.piece[i.val].interval.right.val ⊆
        Ioc old.interval.left.val old.interval.right.val := fun y hy => ⟨lo.trans_lt hy.1, hy.2.trans hi⟩
    let ν := (v ref).measure.restrict (originalEndpointBad v scale test ref f.original (f.originalSlot i.val))
    have good : ν (Ioc f.piece[i.val].interval.left.val f.piece[i.val].interval.right.val) ≤
        ν (Ioc old.interval.left.val old.interval.right.val) := measure_mono subset
    cases f.portion <;> simp only [ParentContent.value, TaggedParentCell.leftChild,
      TaggedParentCell.rightChild, w, originalBadContent] <;> exact good
  change w.total F ≤ w.total P
  rw [w.total_getElem F, w.total_getElem P]
  calc
    _ ≤ ∑ i : Fin F.length, w.value P[(g i).val] := Finset.sum_le_sum fun i _ => pieceWise i
    _ = ∑ j ∈ Finset.univ.image g, w.value P[j.val] :=
      (Finset.sum_image (s := Finset.univ) (f := fun j : Fin P.length => w.value P[j.val])
        (fun _ _ _ _ eq => injective eq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

omit [NeZero k] in
theorem CompactCouponBatchPost.taggedResidue_bad_le {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ}
    {B : ℕ} {target : Fin k → ℝ} {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k} (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ref : Fin k) (test : Fin k → ℝ) :
    let w := originalBadContent v scale test ref
    w.total out.taggedResidue ≤ w.total (stock.flatMap tagWholeParent) := by
  let w := originalBadContent v scale test ref
  have flatten (L : List (TaggedParentChart k)) : w.total L.flatten = (L.map w.total).sum := by
    induction L with
    | nil => rfl
    | cons c cs ih => simp [ih]
  have leSum (F : List (CompactParentFragment k)) (kept : ∀ f ∈ F, f ∈ out.parentFragments) :
      (F.map (fun f => w.total f.tagged)).sum ≤ (F.map (fun f => w.total (tagWholeParent f.original))).sum := by
    induction F with
    | nil => exact le_rfl
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (cert.tagged_fragment_bad_le (kept f (by simp)) ref test)
        (ih (fun g hg => kept g (List.mem_cons_of_mem _ hg)))
  obtain ⟨F, hperm, hsub⟩ := List.subperm_iff.mp cert.parentFragments_subperm
  calc
    _ = (out.parentFragments.map (fun f => w.total f.tagged)).sum := by
      rw [CompactCouponBatch.taggedResidue, flatten, List.map_map]
      rfl
    _ ≤ (out.parentFragments.map (fun f => w.total (tagWholeParent f.original))).sum := leSum _ (fun _ h => h)
    _ ≤ (F.map (fun p => w.total (tagWholeParent p))).sum := by
      change (out.parentFragments.map ((fun p => w.total (tagWholeParent p)) ∘ CompactParentFragment.original)).sum ≤ _
      rw [← List.map_map]
      exact (hsub.map _).sum_le_sum (fun _ _ => bot_le)
    _ = (stock.map (fun p => w.total (tagWholeParent p))).sum := (hperm.map _).sum_eq
    _ = _ := by rw [List.flatMap_def, flatten, List.map_map]; rfl

theorem taggedSeedBins_badFraction {out : CompactCouponBatch k} (ref : Fin k) (scale test : Fin k → ℝ)
    (seeds : Fin out.parentFragments.length → UnitPoint) (bin : Fin k) (width : ℝ) :
    let w := originalBadContent v scale test ref
    (w.total (out.taggedSeedBins k seeds bin)).toReal / width =
      binLoad (fun f => (w.total (out.parentFragments.get f).tagged).toReal / width) bin
        (fun f => uniformTag k (seeds f)) := by
  let w := originalBadContent v scale test ref
  change (w.total (taggedPhysicalBins _ _ _)).toReal / width = _
  rw [taggedPhysicalBins_parentContent, ENNReal.toReal_sum, Finset.sum_div]
  · unfold binLoad
    exact Finset.sum_congr rfl fun f _ => by
      by_cases h : uniformTag k (seeds f) = bin <;> simp [h, binContribution, w]
  · intro f _
    by_cases h : uniformTag k (seeds f) = bin
    · simp only [h, if_true]
      exact ((originalBadContent_le_value v scale test ref _).trans_lt ENNReal.ofReal_lt_top).ne
    · simp [h]

theorem taggedSeedBins_failure_le_one_percent {couponScale : Fin k → ℝ}
    {couponThreshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ p ∈ stock, Sound v p) (ref : Fin k) (test : Fin k → ℝ)
    (positive : 0 < total ref out.residue) {q : ℝ} (hq : 0 < q)
    (qLarge : 655360 * (k : ℝ) ^ 2 ≤ q)
    (massCap : ∀ f ∈ out.parentFragments, total ref f.piece / total ref out.residue ≤ 4 / (3 * q))
    (badStock : ((originalBadContent v couponScale test ref).total (stock.flatMap tagWholeParent)).toReal ≤
      total ref out.residue / 400) :
    let w := originalBadContent v couponScale test ref
    let width := total ref out.residue
    (Measure.pi (fun _ : Fin out.parentFragments.length => uniformUnit)).real {seeds |
      ¬ compactTaggedLoadPass ref width (out.taggedSeedBins k seeds) ∨
        ∃ j : Fin k, 1 / (100 * (k : ℝ)) < (w.total (out.taggedSeedBins k seeds j)).toReal / width} ≤ 1 / 100 := by
  let w := originalBadContent v couponScale test ref
  let width := total ref out.residue
  let F := out.parentFragments
  let fragment (f : Fin F.length) := (F.get f).piece
  let bad (f : Fin F.length) := (w.total (F.get f).tagged).toReal / width
  have good (f : Fin F.length) : Sound v (fragment f) := by
    simpa only [fragment, CompactParentFragment.tagged_cells] using
      (TaggedParentChart.sound (cert.tagged_fragment_checked ledger (F.get f) (List.get_mem ..)))
  have cap (f : Fin F.length) : total ref (fragment f) / width ∈ Icc 0 (4 / (3 * q)) :=
    ⟨div_nonneg (total_nonneg v _ (good f) ref) positive.le, massCap _ (List.get_mem ..)⟩
  have badCap (f : Fin F.length) : bad f ∈ Icc 0 (4 / (3 * q)) := by
    have compared := originalBadContent_le_value v couponScale test ref (F.get f).tagged
    rw [CompactParentFragment.tagged_cells, cells_actual (good f)] at compared
    exact ⟨by positivity, (div_le_div_of_nonneg_right
      (ENNReal.toReal_le_of_le_ofReal (total_nonneg v _ (good f) ref) compared) positive.le).trans (cap f).2⟩
  have sumWidth : (∑ f, total ref (fragment f)) = width := by
    rw [← Fin.sum_ofFn]
    change (List.ofFn (fun f : Fin F.length => (fun a : CompactParentFragment k => total ref a.piece) F[f.val])).sum = _
    rw [List.ofFn_getElem_eq_map F (fun a : CompactParentFragment k => total ref a.piece)]
    have flatten (L : List (PricedGroup k)) : (L.map (total ref)).sum = total ref L.flatten := by
      induction L with
      | nil => rfl
      | cons c cs ih => simp [ih]
    change (F.map (total ref ∘ CompactParentFragment.piece)).sum = _
    rw [← List.map_map]
    rw [flatten, out.parentFragments_eq]
  have sumBad : (∑ f, bad f) ≤ 1 / 400 := by
    have hi := cert.taggedResidue_bad_le ref test
    have wholeFinite : w.total (stock.flatMap tagWholeParent) ≠ ∞ :=
      ((originalBadContent_le_value v couponScale test ref _).trans_lt ENNReal.ofReal_lt_top).ne
    have clipped := ENNReal.toReal_mono wholeFinite hi
    change (w.total out.taggedResidue).toReal ≤ (w.total (stock.flatMap tagWholeParent)).toReal at clipped
    have allLists : w.total out.taggedResidue = ∑ f : Fin F.length, w.total (F.get f).tagged := by
      have flat (L : List (TaggedParentChart k)) : w.total L.flatten = (L.map w.total).sum := by
        induction L with
        | nil => rfl
        | cons c cs ih => simp [ih]
      rw [← Fin.sum_ofFn]
      change _ = (List.ofFn (fun f : Fin F.length => (fun a : CompactParentFragment k => w.total a.tagged) F[f.val])).sum
      rw [List.ofFn_getElem_eq_map F (fun a : CompactParentFragment k => w.total a.tagged),
        CompactCouponBatch.taggedResidue, flat, List.map_map]
      rfl
    rw [allLists, ENNReal.toReal_sum (fun f _ =>
      ((originalBadContent_le_value v couponScale test ref _).trans_lt ENNReal.ofReal_lt_top).ne)] at clipped
    change (∑ f : Fin F.length, (w.total (F.get f).tagged).toReal / width) ≤ _
    rw [← Finset.sum_div, div_le_iff₀ positive]
    linarith only [clipped, badStock]
  have law := seedBins_failure_le_one_percent good ref width hq qLarge bad cap badCap
    (by rw [← Finset.sum_div, sumWidth, div_self positive.ne']) sumBad
  refine (measureReal_mono ?_).trans law
  intro seeds fail
  have massIdentity (j : Fin k) : total ref (seedBins fragment seeds j) =
      total ref (taggedBinsPhysical (out.taggedSeedBins k seeds) j) := by rw [out.taggedSeedBins_erase]
  rcases fail with load | ⟨j, badBin⟩
  · obtain ⟨j, fails⟩ := not_forall.mp load
    rw [← massIdentity j] at fails
    rcases not_and_or.mp fails with low | high
    · exact ⟨j, Or.inl (lt_of_not_ge low)⟩
    · exact ⟨j, Or.inr (Or.inl (lt_of_not_ge high))⟩
  · rw [taggedSeedBins_badFraction ref couponScale test seeds j width] at badBin
    exact ⟨j, Or.inr (Or.inr badBin)⟩

namespace CompactMenuRun

open Market

variable {q m rounds : ℕ} {T : ChartTable k (Fin q)} {S : CompactStock T}
    (menu : CompactMenuRun T S m rounds) (R : menu.Run)

theorem couponResidue_fragment_raw_cap (valid : (compactTrainingTable T menu.samples).Valid v)
    {B : ℕ} {target : Fin k → ℝ} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B target (List.finRange k)
      (menu.couponStock R) out) (ref : Fin k) {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) :
    total ref f.piece / T.rowTotal ref ≤ 2 / q := by
  have ledger := menu.couponStock_sound R valid
  have source := cert.fragment_origins hf
  have piece : Sound v f.piece := by
    rw [← f.tagged_cells]
    exact TaggedParentChart.sound (cert.tagged_fragment_checked ledger f hf)
  have cap : total ref f.original / T.rowTotal ref ≤ 2 / q := by
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp source.1
    rw [← eq]
    exact eligible_raw_cap (S := S) ref (R.remaining_subset (Finset.mem_toList.mp hg))
  refine (div_le_div_of_nonneg_right ?_ (T.row_pos ref).le).trans cap
  cases portion : f.portion with
  | whole =>
    have eq := source.2
    rw [portion] at eq
    exact le_of_eq (congrArg (total ref) eq)
  | «prefix» =>
    have geometry := source.2
    rw [portion] at geometry
    obtain ⟨rest, cut⟩ := geometry
    have conservation := cut.conserves (byValue (v ref))
    change (byValue (v ref)).cells f.piece + (byValue (v ref)).chart rest =
      (byValue (v ref)).cells f.original at conservation
    have restGood : 0 ≤ (byValue (v ref)).chart rest := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact (v ref).mass_nonneg ..
    rw [cells_actual piece, cells_actual (ledger _ source.1)] at conservation
    linarith only [restGood, conservation]
  | suffix =>
    have geometry := source.2
    rw [portion] at geometry
    obtain ⟨rest, cut⟩ := geometry
    have conservation := cut.conserves (byValue (v ref))
    change (byValue (v ref)).chart rest + (byValue (v ref)).cells f.piece =
      (byValue (v ref)).cells f.original at conservation
    have restGood : 0 ≤ (byValue (v ref)).chart rest := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact (v ref).mass_nonneg ..
    rw [cells_actual piece, cells_actual (ledger _ source.1)] at conservation
    linarith only [restGood, conservation]

theorem couponStock_bad_mass_of_goodTraining (valid : (compactTrainingTable T menu.samples).Valid v)
    (ref : Fin k) {snapshot} (picked : (R.snapshots.find? (fun s => decide (s.center = ref))) = some snapshot)
    {ε : ℝ} (hε : 0 ≤ ε)
    (good : compactRecordPoints (menu.samples ref) ∉ compactMissedCenter v ref T.cells S.physicalScale
      snapshot.entering rounds (ENNReal.ofReal ε)) :
    ((originalBadContent v S.physicalScale (menu.couponThreshold R ref) ref).total
      ((menu.couponStock R).flatMap tagWholeParent)).toReal ≤ ε * T.rowTotal ref := by
  have mem := List.mem_of_find?_eq_some picked
  have whose : snapshot.center = ref := of_decide_eq_true
    (List.find?_some (p := fun s => decide (CenterSnapshot.center s = ref)) picked)
  have thresholds : menu.couponThreshold R ref = snapshot.training.threshold := by
    funext i
    simp only [couponThreshold, picked, Option.map_some, Option.getD_some]
  subst ref
  rw [thresholds]
  let w := originalBadContent v S.physicalScale snapshot.training.threshold snapshot.center
  let event := compactLearnedEvent v T.cells S.physicalScale snapshot.center snapshot.entering R.remaining
    snapshot.training.threshold
  have subset := (R.snapshot_subsets mem).2.trans snapshot.training.remaining_subset
  have connection := tagWholeBank_bad_eq v S.physicalScale snapshot.training.threshold snapshot.center
    T.cells snapshot.entering R.remaining subset
  dsimp only at connection
  rw [taggedChartBad_mass] at connection
  have bounded := compactPooled_mass_le T S.physicalScale menu.samples S.eligibleParents _ rounds valid R mem
    (subset := Finset.Subset.rfl) (ENNReal.ofReal ε) good
  have original : 0 < T.rowTotal snapshot.center := T.row_pos snapshot.center
  have nonnegative (j : Fin q) : 0 ≤ stockEndpointMass v snapshot.center T.cells event j := measureReal_nonneg
  rw [stockSampleLaw_apply_nonnegative v snapshot.center T.cells valid.1 (T.cell_nonneg snapshot.center) original
    (measurableSet_compactLearnedEvent v T.cells S.physicalScale snapshot.center snapshot.entering R.remaining
      snapshot.training.threshold), ENNReal.ofReal_le_ofReal_iff hε] at bounded
  rw [couponStock, List.flatMap_map]
  change (w.total (tagWholeBank T.cells R.remaining)).toReal ≤ _
  rw [connection, ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => nonnegative j)]
  exact (div_le_iff₀ original).mp bounded

theorem couponResidue_bin_failure_le_one_percent (valid : (compactTrainingTable T menu.samples).Valid v)
    {B : ℕ} {β : ℝ} {target : Fin k → ℝ} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) B target (List.finRange k)
      (menu.couponStock R) out) (hk : 2 ≤ k) (hq : 0 < q) (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (binFine : 1310720 * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |T.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ))
    (ref : Fin k) {snapshot} (picked : (R.snapshots.find? (fun s => decide (s.center = ref))) = some snapshot)
    (trained : compactRecordPoints (menu.samples ref) ∉ compactMissedCenter v ref T.cells S.physicalScale
      snapshot.entering rounds (ENNReal.ofReal (1 / 1000))) :
    let w := originalBadContent v S.physicalScale (menu.couponThreshold R ref) ref
    let width := total ref out.residue
    (Measure.pi (fun _ : Fin out.parentFragments.length => uniformUnit)).real {seeds |
      ¬ compactTaggedLoadPass ref width (out.taggedSeedBins k seeds) ∨
        ∃ j : Fin k, 1 / (100 * (k : ℝ)) < (w.total (out.taggedSeedBins k seeds j)).toReal / width} ≤ 1 / 100 := by
  let width := total ref out.residue
  let original := T.rowTotal ref
  have raw := (menu.couponResidue_raw_bounds R valid cert hk hq small reserveFine fine passes ref).1
  have originalPos : 0 < original := T.row_pos ref
  have widthLo : 3 / 4 * original ≤ width := (le_div_iff₀ originalPos).mp raw
  have positive : 0 < width := (by positivity : (0 : ℝ) < 3 / 4 * original).trans_le widthLo
  have qPos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  apply taggedSeedBins_failure_le_one_percent cert (menu.couponStock_sound R valid) ref
    (menu.couponThreshold R ref) positive (q := (q : ℝ) / 2) (by positivity)
  · linarith only [binFine]
  · intro f hf
    have upper := menu.couponResidue_fragment_raw_cap R valid cert ref hf
    have initial : total ref f.piece ≤ (2 / (q : ℝ)) * original := (div_le_iff₀ originalPos).mp upper
    have enough : original ≤ 4 / 3 * width := by linarith only [widthLo]
    apply (div_le_iff₀ positive).mpr
    calc
      _ ≤ (2 / (q : ℝ)) * original := initial
      _ ≤ (2 / (q : ℝ)) * (4 / 3 * width) := mul_le_mul_of_nonneg_left enough (by positivity)
      _ = _ := by ring
  · have trainedStock := menu.couponStock_bad_mass_of_goodTraining R valid ref picked (by norm_num) trained
    linarith only [trainedStock, widthLo, originalPos]

end CompactMenuRun

end
end Cake.Cubic
