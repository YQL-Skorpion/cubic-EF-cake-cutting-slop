import Cake.Cubic.DrainTrainingAggregate
import Cake.Cubic.ConcentrationBlocks

/-! A candidate block remains an ordered chart for coupon proposals. The
reservation uses the union of its group IDs, so repeated candidate starts
never duplicate physical material. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

namespace DrainReserve

variable {n r : ℕ} {G : Fin n → Type*}

def order (live : ∀ h, Finset (G h)) (h : Fin n) : List (G h) := (live h).toList

abbrev Start (live : ∀ h, Finset (G h)) (h : Fin n) := Fin (order live h).length

def step {m : ℕ} (start : Fin m) (offset : ℕ) : Fin m :=
  letI : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt start.isLt)⟩
  start + Fin.ofNat m offset

theorem step_injective {m : ℕ} {width : ℕ} (start : Fin m) (fits : width ≤ m) :
    Function.Injective (fun offset : Fin width => step start offset.val) := by
  letI : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt start.isLt)⟩
  intro a b he
  have eq : Fin.ofNat m a.val = Fin.ofNat m b.val := add_left_cancel he
  apply Fin.ext
  simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (a.isLt.trans_le fits),
    Nat.mod_eq_of_lt (b.isLt.trans_le fits)] using congrArg Fin.val eq

variable (live : ∀ h, Finset (G h)) (stock : ∀ h, G h → PricedGroup n)
  (start : ∀ h, Fin r → Start live h)

def candidate (h : Fin n) (j : Fin r) : List (G h) :=
  List.ofFn fun d : Fin 16 => (order live h).get (step (start h j) d.val)

theorem candidate_mem (h : Fin n) (j : Fin r) {g : G h}
    (mem : g ∈ candidate live start h j) : g ∈ live h := by
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp mem
  exact Finset.mem_toList.mp (List.get_mem (order live h) (step (start h j) (a : ℕ)))

theorem candidate_nodup (h : Fin n) (j : Fin r) (fits : 16 ≤ (live h).card) :
    (candidate live start h j).Nodup := by
  rw [candidate, List.nodup_ofFn]
  have nodup : (order live h).Nodup := (live h).nodup_toList
  exact (List.nodup_iff_injective_get.mp nodup).comp
    (step_injective (start h j) (by simpa [order] using fits))

def candidateChart (h : Fin n) (j : Fin r) : PricedGroup n := (candidate live start h j).flatMap (stock h)

def reserved (h : Fin n) : Finset (G h) :=
  Finset.univ.biUnion fun j => (candidate live start h j).toFinset

theorem reserved_subset (h : Fin n) : reserved live start h ⊆ live h := by
  intro g hg
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
  exact candidate_mem live start h j (List.mem_toFinset.mp hj)

theorem candidate_subset (h : Fin n) (j : Fin r) : (candidate live start h j).toFinset ⊆ reserved live start h :=
  Finset.subset_biUnion_of_mem (fun k => (candidate live start h k).toFinset) (Finset.mem_univ j)

def reserveChart (h : Fin n) : PricedGroup n := (reserved live start h).toList.flatMap (stock h)

def remainingOutsideCandidate (h : Fin n) (j : Fin r) : Finset (G h) :=
  (reserved live start h) \ (candidate live start h j).toFinset

def remainingOutsideChart (h : Fin n) (j : Fin r) : PricedGroup n :=
  (remainingOutsideCandidate live start h j).toList.flatMap (stock h)

theorem remaining_candidate_conserves {B : Type*} [AddCommMonoid B] (w : Content B)
    (h : Fin n) (j : Fin r) (room : 16 ≤ (live h).card) :
    w.cells (remainingOutsideChart live stock start h j) +
      w.cells (candidateChart live stock start h j) = w.cells (reserveChart live stock start h) := by
  rw [remainingOutsideChart, remainingOutsideCandidate, candidateChart, reserveChart,
    cells_collectFinset, cells_collectFinset, cells_flatMap,
    ← List.sum_toFinset _ (candidate_nodup live start h j room)]
  exact Finset.sum_sdiff (candidate_subset live start h j)

def cleanupByCenter (h : Fin n) : List (PricedGroup n) :=
  ((live h) \ reserved live start h).toList.map (stock h)

def cleanup : List (PricedGroup n) := (List.ofFn (cleanupByCenter live stock start)).flatten

theorem reserved_sound {v : Fin n → Valuation} (sound : ∀ h g, g ∈ live h → Sound v (stock h g))
    (h : Fin n) : Sound v (reserveChart live stock start h) := by
  intro c mem i
  obtain ⟨g, hg, contains⟩ := List.mem_flatMap.mp mem
  exact sound h g (reserved_subset live start h (by simpa using hg)) c contains i

theorem cleanup_mem {C : PricedGroup n} (mem : C ∈ cleanup live stock start) :
    ∃ h g, g ∈ live h ∧ C = stock h g := by
  obtain ⟨batch, hb, hc⟩ := List.mem_flatten.mp mem
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
  exact ⟨h, g, (Finset.mem_sdiff.mp (by simpa using hg)).1, rfl⟩

theorem split_conserves {B : Type*} [AddCommMonoid B] (w : Content B) (h : Fin n) :
    w.cells (cleanupByCenter live stock start h).flatten + w.cells (reserveChart live stock start h) =
      w.cells ((order live h).flatMap (stock h)) := by
  simp only [cleanupByCenter, reserveChart, order, ← List.flatMap_def, cells_collectFinset]
  exact Finset.sum_sdiff (reserved_subset live start h)

theorem reserve_has_value (scale : Fin n → ℝ) {v : Fin n → Valuation} {u : ℝ}
    (sound : ∀ h g, g ∈ live h → Sound v (stock h g)) (hn : ∀ i, 0 ≤ scale i)
    (fits : ∀ h, 16 ≤ (live h).card) (nonempty : 0 < r)
    (lower : ∀ h g, g ∈ live h → u ≤ pricedRowValue scale h (stock h g)) (h : Fin n) :
    16 * u ≤ pricedRowValue scale h (reserveChart live stock start h) := by
  let j : Fin r := ⟨0, nonempty⟩
  let c := candidate live start h j
  have len : c.length = 16 := List.length_ofFn
  have nd : c.Nodup := candidate_nodup live start h j (fits h)
  have sub := candidate_subset live start h j
  have price : pricedRowValue scale h (reserveChart live stock start h) =
      ∑ g ∈ reserved live start h, pricedRowValue scale h (stock h g) := by
    rw [pricedRowValue, ← cells_actual (reserved_sound live stock start sound h), reserveChart,
      cells_collectFinset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [cells_actual (sound h g (reserved_subset live start h hg))]
    rfl
  rw [price]
  have size : c.toFinset.card = 16 := (List.toFinset_card_of_nodup nd).trans len
  have smallSum : 16 * u ≤ ∑ g ∈ c.toFinset, pricedRowValue scale h (stock h g) := by
    calc
      _ = ∑ _g ∈ c.toFinset, u := by simp [size]
      _ ≤ _ := Finset.sum_le_sum fun g hg => lower h g (candidate_mem live start h j (List.mem_toFinset.mp hg))
  refine smallSum.trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun g hg _ => ?_)
  exact mul_nonneg (hn h) (total_nonneg v _ (sound h g (reserved_subset live start h hg)) h)

end DrainReserve

end

end Cake.Cubic
