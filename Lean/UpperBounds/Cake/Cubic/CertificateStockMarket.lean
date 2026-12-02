import Cake.Cubic.CertificateStockCompact

/-! Convert price-table private ownership to the actual recorded groups
used by the stock and payment routines. An optional forcing parent is
excluded before grouping. -/
namespace Cake.Cubic

open scoped BigOperators Classical
open Market
noncomputable section

variable {I P : Type*} [Fintype I] [Fintype P]

def usablePrivateCells (fraction : I → P → ℝ) (i : I) (exclude : Option P) : Finset P :=
  Finset.univ.filter fun p => fraction i p = 1 ∧ exclude ≠ some p

omit [Fintype I] in
theorem usablePrivateCells_mem (fraction : I → P → ℝ) (i : I) (exclude : Option P) (p : P) :
    p ∈ usablePrivateCells fraction i exclude ↔ fraction i p = 1 ∧ exclude ≠ some p := by
  simp [usablePrivateCells]

/-- Dropping the optional forcing cell costs at most the cap of one item. -/
theorem usablePrivateCells_price (price : P → ℝ) (fraction : I → P → ℝ) (i : I)
    (exclude : Option P) {u : ℝ} (hu : 0 ≤ u) (cap : ∀ p, price p ≤ u) :
    privatePrice price fraction i - u ≤ ∑ p ∈ usablePrivateCells fraction i exclude, price p := by
  let all := usablePrivateCells fraction i none
  let usable := usablePrivateCells fraction i exclude
  have sub : usable ⊆ all := by
    intro p hp
    have owned := ((usablePrivateCells_mem fraction i exclude p).mp hp).1
    exact (usablePrivateCells_mem fraction i none p).mpr ⟨owned, by simp⟩
  have missing (p : P) (hp : p ∈ all \ usable) : exclude = some p := by
    by_contra retained
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
    exact hout ((usablePrivateCells_mem fraction i exclude p).mpr
      ⟨((usablePrivateCells_mem fraction i none p).mp hin).1, retained⟩)
  have card : (all \ usable).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    exact Option.some.inj ((missing p hp).symm.trans (missing q hq))
  have cost : (∑ p ∈ all \ usable, price p) ≤ u := by
    calc
      (∑ p ∈ all \ usable, price p) ≤ ∑ _p ∈ all \ usable, u :=
        Finset.sum_le_sum fun p _ => cap p
      _ = ((all \ usable).card : ℝ) * u := by simp
      _ ≤ u := by
        simpa using mul_le_mul_of_nonneg_right
          (show ((all \ usable).card : ℝ) ≤ 1 by exact_mod_cast card) hu
  have partition := Finset.sum_sdiff (f := price) sub
  have allPrice : (∑ p ∈ all, price p) = privatePrice price fraction i := by
    simp [all, usablePrivateCells, privatePrice, Finset.sum_filter]
  rw [allPrice] at partition
  linarith

variable [Nonempty I]

/-- The drain market produces whole private groups with the value and
total-stock bounds used by the subsequent greedy reservation. -/
theorem drain_private_group_portfolio (T : Table I P) {a u : ℝ}
    (E : T.Clearing a) (ha : 0 < a) (hu : 0 < u) (i : I) (exclude : Option P)
    (hk : 2 ≤ Fintype.card I) (small : u ≤ 1 / (1024 * (Fintype.card I : ℝ) ^ 2))
    (cap : ∀ p, T.price E.scale p ≤ u)
    (sparse : positiveShared (fun p => charge a (T.price E.scale p)) E.fraction ≤ Fintype.card I - 1) :
    let rows (j : I) (p : P) := E.scale j * T.raw j p
    let items := (usablePrivateCells E.fraction i exclude).toList
    let groups := excessScan (rows i) u items
    groups.1.flatten ++ groups.2 = items ∧
    (∀ group ∈ groups.1, u ≤ signedTotal (rows i) group ∧ signedTotal (rows i) group ≤ 2 * u ∧
      ∀ j, signedTotal (rows j) group ≤ signedTotal (rows i) group) ∧
    3 / (8 * (Fintype.card I : ℝ)) ≤ signedTotal (rows i) groups.1.flatten := by
  let rows (j : I) (p : P) := E.scale j * T.raw j p
  let items := (usablePrivateCells E.fraction i exclude).toList
  let groups := excessScan (rows i) u items
  have tight (p : P) (hp : p ∈ items) : rows i p = T.price E.scale p := by
    have h := ((usablePrivateCells_mem E.fraction i exclude p).mp (Finset.mem_toList.mp hp)).1
    exact E.tight i p (by rw [h]; norm_num)
  have pg := private_groups rows i items u hu (fun p hp => (tight p hp).trans_le (cap p))
    (fun j p hp => (T.scaled_le_price E.scale j p).trans_eq (tight p hp).symm)
  have itemsPrice : signedTotal (rows i) items = ∑ p ∈ usablePrivateCells E.fraction i exclude,
      T.price E.scale p := by
    simp only [signedTotal, items, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun p hp => tight p (Finset.mem_toList.mpr hp)
  have spend := Table.Clearing.private_price_lower_bound T E ha hu.le cap sparse i
  have loss := usablePrivateCells_price (T.price E.scale) E.fraction i exclude hu.le cap
  rw [← itemsPrice] at loss
  have retain := pg.2.2
  have hkpos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (show 0 < Fintype.card I by omega)
  have ownBase : budget I / 2 = 1 / (2 * (Fintype.card I : ℝ)) := by
    unfold budget
    field_simp
  have sharedCost := mul_le_mul_of_nonneg_right
    (show ((Fintype.card I - 1 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ) from Nat.cast_le.mpr (Nat.sub_le ..)) hu.le
  have units := drain_unit_bounds hk small
  have arithmetic : 3 / (8 * (Fintype.card I : ℝ)) +
      3 * (1 / (1024 * (Fintype.card I : ℝ))) ≤ 1 / (2 * (Fintype.card I : ℝ)) := by
    field_simp
    norm_num
  exact ⟨pg.1, pg.2.1, by linarith [units.1, units.2]⟩

/-- In the regular market, discarding the shared parents still leaves
enough private value to reserve one hundred twenty-eighth of a budget. -/
theorem compact_private_reserve_supply {raw : I → P → ℝ} (E : Fisher raw) (i : I) {q : ℕ}
    (hq : 0 < q) (fine : 1024 * (Fintype.card I : ℝ) ^ 2 ≤ (q : ℝ))
    (nonnegative : ∀ i p, 0 ≤ raw i p) (cap : ∀ p, E.price p ≤ 4 / (q : ℝ))
    (sparse : positiveShared E.price E.fraction ≤ Fintype.card I - 1) :
    1 / (128 * (Fintype.card I : ℝ)) ≤ signedTotal E.price (usablePrivateCells E.fraction i none).toList := by
  have kp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have sumPrice : signedTotal E.price (usablePrivateCells E.fraction i none).toList =
      privatePrice E.price E.fraction i := by
    simp [signedTotal, usablePrivateCells, privatePrice, Finset.sum_filter]
  rw [sumPrice]
  apply le_trans _ (E.private_price_lower_bound nonnegative (by positivity) cap sparse i)
  have sharedCost := mul_le_mul_of_nonneg_right
    (show ((Fintype.card I - 1 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ) from Nat.cast_le.mpr (Nat.sub_le ..))
    (show 0 ≤ 4 / (q : ℝ) by positivity)
  have capMass : (Fintype.card I : ℝ) * (4 / (q : ℝ)) ≤ 1 / (256 * (Fintype.card I : ℝ)) := by
    apply (le_div_iff₀ (show 0 < 256 * (Fintype.card I : ℝ) by positivity)).mpr
    calc
      _ = (1024 * (Fintype.card I : ℝ) ^ 2) / (q : ℝ) := by ring
      _ ≤ 1 := (div_le_one qp).mpr fine
  have dem : 1 / (128 * (Fintype.card I : ℝ)) + 1 / (256 * (Fintype.card I : ℝ)) ≤ budget I := by
    unfold budget
    field_simp
    norm_num
  linarith

end
end Cake.Cubic
