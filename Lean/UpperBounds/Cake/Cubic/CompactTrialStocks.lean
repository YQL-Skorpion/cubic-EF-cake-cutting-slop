import Cake.Cubic.CertificateStockMarket
import Cake.Cubic.MarketChart
import Cake.Cubic.MarketSelection
import Cake.Cubic.DrainTrainingPhysical

/-! The passing histogram's regular market and private reserve
selection, on the recorded physical parents. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k q : ℕ} [NeZero k]

def compactRegular (H : ChartTable k (Fin q)) : Finset (Fin q) :=
  Finset.univ \ irregularParents H.numeric.raw (1 / (q : ℝ))

abbrev CompactRegular (H : ChartTable k (Fin q)) := ↥(compactRegular H)

def compactRaw (H : ChartTable k (Fin q)) (i : Fin k) (p : CompactRegular H) : ℝ :=
  H.numeric.raw i p.val

structure CompactStock (H : ChartTable k (Fin q)) where
  market : Fisher (compactRaw H)
  sparse : positiveShared market.price market.fraction ≤ k - 1
  scaleBounds : ∀ i, 1 / 8 ≤ market.scale i ∧ market.scale i ≤ 2
  priceBounds : ∀ p, 1 / (16 * (q : ℝ)) ≤ market.price p ∧ market.price p ≤ 4 / (q : ℝ)

def CompactStock.ofPassing (H : ChartTable k (Fin q)) {β : ℝ} (small : β ≤ 1 / 80)
    (hk : 2 ≤ k) (hq : 0 < q)
    (pass : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) :
    CompactStock H := by
  have bad := (irregular_histogram_bounds H.numeric.raw β
    (by simpa only [Fintype.card_fin] using hk) (by simpa only [Fintype.card_fin] using hq)
    (by simpa only [Fintype.card_fin] using pass)).2
  let R := CompactRegular H
  have cmp (i : Fin k) (p : R) : (1 / (q : ℝ)) / 2 ≤ compactRaw H i p ∧
      compactRaw H i p ≤ 2 * (1 / (q : ℝ)) := by
    exact regularParent_rows (Finset.mem_sdiff.mp p.property).2 i
  have mass (i : Fin k) : (1 : ℝ) / 2 ≤ ∑ p : R, compactRaw H i p := by
    change (1 : ℝ) / 2 ≤ ∑ p : ↥(compactRegular H), H.numeric.raw i p.val
    rw [Finset.sum_coe_sort]
    have remainder := Finset.sum_sdiff (f := H.numeric.raw i)
      (Finset.subset_univ (irregularParents H.numeric.raw (1 / (q : ℝ))))
    rw [H.numeric.raw_total] at remainder
    have badRow : (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), H.numeric.raw i p) ≤ 5 * β := by
      simpa only [Fintype.card_fin] using bad i
    change (1 : ℝ) / 2 ≤ ∑ p ∈ (Finset.univ \ irregularParents H.numeric.raw (1 / (q : ℝ))),
      H.numeric.raw i p
    linarith only [remainder, badRow, small]
  have refMass : (∑ _ : R, 1 / (q : ℝ)) ≤ 1 := by
    have size : Fintype.card R ≤ q := by
      simpa only [R, Fintype.card_coe, Fintype.card_fin] using Finset.card_le_univ (compactRegular H)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    exact (div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr size)
  have nonneg (i : Fin k) (p : R) : 0 ≤ compactRaw H i p := H.numeric.raw_nonneg i p.val
  have pos (i : Fin k) : 0 < ∑ p : R, compactRaw H i p := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (mass i)
  let E := selectedFisher (compactRaw H) nonneg pos
  refine ⟨E, ?_, E.regular_scale_bounds (fun _ => 1 / (q : ℝ))
      (fun i p => (cmp i p).1) (fun i p => (cmp i p).2) refMass mass, ?_⟩
  · simpa only [Fintype.card_fin] using selectedFisher_shared (compactRaw H) nonneg pos
  · intro p
    have h := E.regular_price_bounds (fun _ => 1 / (q : ℝ)) (fun _ => by positivity)
      (fun i p => (cmp i p).1) (fun i p => (cmp i p).2) refMass mass p
    rwa [show (1 / (q : ℝ)) / 16 = 1 / (16 * (q : ℝ)) by ring,
      show (4 : ℝ) * (1 / (q : ℝ)) = 4 / (q : ℝ) by ring] at h

namespace CompactStock

variable {H : ChartTable k (Fin q)} (S : CompactStock H)

def physicalScale (i : Fin k) : ℝ := S.market.scale i / H.rowTotal i

theorem physicalScale_pos (i : Fin k) : 0 < S.physicalScale i :=
  div_pos (S.market.scale_pos i) (H.row_pos i)

theorem physicalScale_parent (i : Fin k) (p : CompactRegular H) :
    S.physicalScale i * total i (H.cells p.val) = S.market.scale i * compactRaw H i p := by
  change S.market.scale i / H.rowTotal i * total i (H.cells p.val) =
    S.market.scale i * (total i (H.cells p.val) / H.rowTotal i)
  ring

def privateParents (i : Fin k) : Finset (CompactRegular H) :=
  usablePrivateCells S.market.fraction i none

def reserve (i : Fin k) : List (CompactRegular H) :=
  (reserveWholeGroups S.market.price (1 / (128 * (k : ℝ))) (S.privateParents i).toList).1

def reserveSet (i : Fin k) : Finset (CompactRegular H) := (S.reserve i).toFinset

def reserved : Finset (CompactRegular H) := Finset.univ.biUnion S.reserveSet

def shared : Finset (CompactRegular H) :=
  ((Finset.univ : Finset {p // 0 < S.market.price p}).filter fun p =>
    1 < (Finset.univ.filter fun i => 0 < S.market.fraction i p.val).card).map
      ⟨Subtype.val, Subtype.val_injective⟩

def eligible : Finset (CompactRegular H) := Finset.univ \ (S.shared ∪ S.reserved)

def eligibleParents : Finset (Fin q) :=
  S.eligible.map ⟨Subtype.val, Subtype.val_injective⟩

def reserveChart (i : Fin k) : List (Cell k) :=
  (S.reserve i).flatMap fun p => H.cells p.val

theorem reserve_mem_private (i : Fin k) {p : CompactRegular H} (hp : p ∈ S.reserve i) :
    S.market.fraction i p = 1 := by
  have order := reserveWholeGroups_conserves S.market.price (S.privateParents i).toList (1 / (128 * (k : ℝ)))
  have mem : p ∈ (S.privateParents i).toList := by
    rw [← order]
    exact List.mem_append_left _ hp
  exact ((usablePrivateCells_mem _ _ _ _).mp (Finset.mem_toList.mp mem)).1

theorem reserve_list_nodup (i : Fin k) : (S.reserve i).Nodup := by
  have order := reserveWholeGroups_conserves S.market.price (S.privateParents i).toList (1 / (128 * (k : ℝ)))
  have nd := (S.privateParents i).nodup_toList
  rw [← order] at nd
  exact nd.of_append_left

theorem shared_count : S.shared.card ≤ k - 1 := by
  unfold shared
  rw [Finset.card_map]
  exact S.sparse

theorem private_other_zero (i j : Fin k) (different : j ≠ i) (p : CompactRegular H)
    (owned : S.market.fraction i p = 1) : S.market.fraction j p = 0 := by
  have h := Finset.sum_erase_add Finset.univ (fun i => S.market.fraction i p) (Finset.mem_univ i)
  rw [S.market.fraction_total, owned] at h
  have zero : (∑ i ∈ Finset.univ.erase i, S.market.fraction i p) = 0 := by
    linarith only [h]
  have hj := Finset.single_le_sum (f := fun i => S.market.fraction i p)
    (fun i _ => S.market.fraction_nonneg i p) (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  exact le_antisymm (hj.trans_eq zero) (S.market.fraction_nonneg j p)

theorem reserve_disjoint : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S.reserveSet := by
  intro i _ j _ different
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  have own₁ := S.reserve_mem_private i (List.mem_toFinset.mp h₁)
  have own₂ := S.reserve_mem_private j (List.mem_toFinset.mp h₂)
  have zero := S.private_other_zero i j (Ne.symm different) p own₁
  linarith

theorem reserve_disjoint_shared : Disjoint S.reserved S.shared := by
  apply Finset.disjoint_left.mpr
  intro p hr hs
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
  have own := S.reserve_mem_private i (List.mem_toFinset.mp hi)
  obtain ⟨p', hp', hp⟩ := Finset.mem_map.mp hs
  have he : p'.val = p := hp
  have few : (Finset.univ.filter fun j => 0 < S.market.fraction j p'.val).card ≤ 1 := by
    apply (Finset.card_le_card (t := {i}) ?_).trans (by simp)
    intro j hj
    have hjpos := (Finset.mem_filter.mp hj).2
    rw [he] at hjpos
    by_contra hne
    have zero := S.private_other_zero i j (by simpa using hne) p own
    rw [zero] at hjpos
    exact (lt_irrefl _ hjpos)
  exact not_lt_of_ge few (Finset.mem_filter.mp hp').2

theorem reserve_bounds (hq : 0 < q) (fine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ)) (i : Fin k) :
    1 / (128 * (k : ℝ)) ≤ signedTotal S.market.price (S.reserve i) ∧
      signedTotal S.market.price (S.reserve i) ≤ 1 / (128 * (k : ℝ)) + 4 / (q : ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have supply := compact_private_reserve_supply S.market i hq
    (by simpa only [Fintype.card_fin] using fine) (fun i p => H.numeric.raw_nonneg i p.val)
    (fun p => (S.priceBounds p).2) (by simpa only [Fintype.card_fin] using S.sparse)
  rw [Fintype.card_fin] at supply
  have hb := reserveWholeGroups_size S.market.price (S.privateParents i).toList
    (1 / (128 * (k : ℝ))) (4 / (q : ℝ)) (by positivity) (by positivity) supply
    (fun p _ => (S.priceBounds p).2)
  exact ⟨hb.1, hb.2.1⟩

theorem reserve_tight (i j : Fin k) (p : CompactRegular H) (hp : p ∈ S.reserve i) :
    S.physicalScale j * total j (H.cells p.val) ≤
      S.physicalScale i * total i (H.cells p.val) := by
  rw [physicalScale_parent, physicalScale_parent,
    S.market.fraction_tight i p (by rw [S.reserve_mem_private i hp]; norm_num)]
  exact S.market.scaled_le_price j p

theorem eligible_cap (i : Fin k) (p : Fin q) (hp : p ∈ S.eligibleParents) :
    S.physicalScale i * total i (H.cells p) ≤ 4 / (q : ℝ) := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hp
  change S.physicalScale i * total i (H.cells r.val) ≤ 4 / (q : ℝ)
  rw [physicalScale_parent]
  exact (S.market.scaled_le_price i r).trans (S.priceBounds r).2

theorem reserve_raw_mass (hq : 0 < q) (fine : 1024 * (k : ℝ) ^ 2 ≤ (q : ℝ)) (i : Fin k) :
    (∑ p ∈ S.reserved, compactRaw H i p) ≤ 1 / 16 + 32 * (k : ℝ) / (q : ℝ) := by
  have bound (j : Fin k) : (∑ p ∈ S.reserveSet j, S.market.price p) ≤
      (1 / 128 : ℝ) / (Fintype.card (Fin k) : ℝ) + 4 / (q : ℝ) := by
    unfold reserveSet
    rw [List.sum_toFinset _ (S.reserve_list_nodup j), Fintype.card_fin]
    have h := (S.reserve_bounds hq fine j).2
    exact h.trans_eq (by ring)
  have hb := compact_reserve_raw_bound S.reserveSet (compactRaw H) S.market.price S.market.scale
    hq (Fintype.card_pos) S.reserve_disjoint (fun j p => H.numeric.raw_nonneg j p.val)
    (fun j => (S.scaleBounds j).1) S.market.scaled_le_price bound i
  rw [Fintype.card_fin, show (8 : ℝ) * (1 / 128) = 1 / 16 by norm_num] at hb
  have same : S.reserved = @Finset.biUnion (Fin k) (CompactRegular H) (Classical.decEq _) Finset.univ S.reserveSet := by
    ext p
    simp [reserved]
  rw [same]
  exact hb

theorem stock_partition_sum {B : Type} [AddCommMonoid B] (g : Fin q → B) :
    (∑ p ∈ S.reserved, g p.val) + (∑ p ∈ S.shared, g p.val) + (∑ p ∈ S.eligibleParents, g p) +
      (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), g p) = ∑ p, g p := by
  let f (p : CompactRegular H) := g p.val
  have eligible : (∑ p ∈ S.eligibleParents, g p) = ∑ p ∈ S.eligible, f p := by
    rw [eligibleParents, Finset.sum_map]
    rfl
  rw [eligible]
  change (∑ p ∈ S.reserved, f p) + (∑ p ∈ S.shared, f p) + (∑ p ∈ S.eligible, f p) +
    (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), g p) = _
  rw [add_comm (∑ p ∈ S.reserved, f p) _, ← Finset.sum_union S.reserve_disjoint_shared.symm,
    add_comm (∑ p ∈ S.shared ∪ S.reserved, f p) _, CompactStock.eligible,
    Finset.sum_sdiff (Finset.subset_univ _)]
  change (∑ p : ↥(compactRegular H), g p.val) +
    (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), g p) = _
  rw [Finset.sum_coe_sort (f := g)]
  exact Finset.sum_sdiff (Finset.subset_univ _)

theorem stock_content {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (S.reserveChart i)) + (∑ p ∈ S.shared, w.cells (H.cells p.val)) +
      (∑ p ∈ S.eligibleParents, w.cells (H.cells p)) +
        (∑ p ∈ irregularParents H.numeric.raw (1 / (q : ℝ)), w.cells (H.cells p)) =
      ∑ p, w.cells (H.cells p) := by
  have reserves : (∑ i, w.cells (S.reserveChart i)) = ∑ p ∈ S.reserved, w.cells (H.cells p.val) := by
    unfold reserved
    rw [Finset.sum_biUnion S.reserve_disjoint]
    apply Finset.sum_congr rfl
    intro i _
    rw [reserveChart, cells_flatMap, reserveSet, List.sum_toFinset _ (S.reserve_list_nodup i)]
  rw [reserves]
  exact S.stock_partition_sum (fun p => w.cells (H.cells p))

end CompactStock

end
end Cake.Cubic
