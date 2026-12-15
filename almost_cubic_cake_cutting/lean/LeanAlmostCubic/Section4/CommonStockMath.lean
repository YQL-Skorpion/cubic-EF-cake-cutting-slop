import Mathlib

/-!
# Section 4.2: Finding a common stock

This file formalizes Section 4.2 of `near_cubic.tex` (PDF pp. 9–10).

In a chart of `U` we make `N = 1000k` successive slots `W_0, …, W_{N-1}`, each ending at the
earliest buyer mark of value `F = 1/N` from its start, and read the costs
`c_{is} = F - v_i(W_s)`. Each column has a zero, and the leftover is worth `∑_s c_{is}` in
row `i`. A large cost gives a measured split on `U`; otherwise every cost is at most
`F N^{-5000}`.

We then choose a prefix `B` of `W_0`. Every other slot `s` gets, for each buyer `i`, a mark at
value `|c_{is} - m_i| / q` in `W_0`, where `m_i` is the row median of the other `N - 1` slots
and `q = N^{-3000}`. The prefix `B` ends at the `(N-1-20k)`-th smallest of the latest marks
`x_s`. The slots with `x_s` at or before the cutoff form the near stock. We prove the bounds of
the paper using only the order of the marks (so they hold on zero-value plateaus too), build the
far pairs and the near pairs by an explicit greedy matching, classify the three cases
(identical, comparable, fine) and park all `N` slots in `1000` layers of one slot per label.

Main declarations (powers of `1/N` are written `invPow k a = N^{-a}`, see `invPow_def`):
* `request_fits`, `slotEnd_spec`, `column_has_zero`, `leftover_eq_sum_costs`,
  `slot_measured_split`, `mark_target_le`, `mark_target_lt_W0`, `exists_mark_lt`: the slots.
* `medianCost`, `median_card_le`, `median_card_ge`: row medians.
* `StockData`: the marks in `W_0`; `StockData.cutPos`, `StockData.b`, `StockData.nearStock`.
* `StockData.near_diam`, `StockData.identical_near_eq_median`, `StockData.exists_pos_b`,
  `StockData.split_on_B`: the near stock and the prefix `B`.
* `greedyMatch`: a computable greedy matching for any decidable relation on `Fin n`.
* `StockData.farPairs`, `StockData.farPairs_spec`, `StockData.farPairs_injective`: far pairs.
* `StockData.stockCase`, `StockData.foreground`, `StockData.eFactor`, `StockData.parents`,
  `StockData.card_parents_cases`, `StockData.fine_parents_close`, `StockData.commonStock_spec`:
  the three cases and the eligible parents.
* `both_weak_signs`, `both_weak_signs_costs`: weighted range bound for any two slots.
* `StockData.layerParking`, `StockData.layerParking_spec`: the parking in `1000` layers.
-/

namespace LeanAlmostCubic.Section4.Stock

/-! ## Parameters

Large literal powers such as `x ^ 5000` make Lean's definitional unfolding overflow, so every
power of `1/N` goes through the irreducible `invPow k a = N^{-a}` (see `invPow_def`). -/

/-- The number `N = 1000k` of slots. -/
def N_slots (k : ℕ) : ℕ := 1000 * k

/-- The slot value `F = 1/N`. -/
noncomputable def F_cap (k : ℕ) : ℝ := 1 / (N_slots k : ℝ)

/-- `invPow k a = N^{-a}`. -/
noncomputable irreducible_def invPow (k a : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ a

/-- The mark scale `q = N^{-3000}`. -/
noncomputable irreducible_def q_stock (k : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ 3000

/-- The fine threshold `η₀ = q N^{-160}`. -/
noncomputable irreducible_def eta0_stock (k : ℕ) : ℝ := q_stock k * ((N_slots k : ℝ))⁻¹ ^ 160

theorem q_stock_eq (k : ℕ) : q_stock k = invPow k 3000 := by
  rw [q_stock_def, invPow_def]

theorem eta0_stock_eq (k : ℕ) : eta0_stock k = q_stock k * invPow k 160 := by
  rw [eta0_stock_def, invPow_def]

theorem N_slots_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < N_slots k := by
  unfold N_slots
  exact Nat.cast_pos.mpr (by omega)

theorem thousand_le_N {k : ℕ} (hk : 1 ≤ k) : (1000 : ℝ) ≤ N_slots k := by
  unfold N_slots
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

theorem invN_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ((N_slots k : ℝ))⁻¹ :=
  inv_pos.mpr (N_slots_pos hk)

theorem invN_le {k : ℕ} (hk : 1 ≤ k) : ((N_slots k : ℝ))⁻¹ ≤ 1 / 1000 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (thousand_le_N hk)

theorem invPow_pos {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : 0 < invPow k a := by
  rw [invPow_def]; exact pow_pos (invN_pos hk) a

theorem invPow_anti {k : ℕ} (hk : 1 ≤ k) {a b : ℕ} (hab : a ≤ b) : invPow k b ≤ invPow k a := by
  rw [invPow_def, invPow_def]
  exact pow_le_pow_of_le_one (invN_pos hk).le ((invN_le hk).trans (by norm_num)) hab

theorem invPow_le {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (ha : 1 ≤ a) : invPow k a ≤ 1 / 1000 := by
  refine (invPow_anti hk ha).trans ?_
  rw [invPow_def, pow_one]; exact invN_le hk

theorem invPow_mul {k a b c : ℕ} (h : a + b = c) : invPow k a * invPow k b = invPow k c := by
  rw [invPow_def, invPow_def, invPow_def, ← h, pow_add]

theorem F_cap_eq (k : ℕ) : F_cap k = ((N_slots k : ℝ))⁻¹ := one_div _

theorem F_cap_pos {k : ℕ} (hk : 1 ≤ k) : 0 < F_cap k := by
  rw [F_cap_eq]; exact invN_pos hk

theorem N_mul_F {k : ℕ} (hk : 1 ≤ k) : (N_slots k : ℝ) * F_cap k = 1 := by
  rw [F_cap_eq]; exact mul_inv_cancel₀ (N_slots_pos hk).ne'

/-- `F N^{-a} = N^{-(a+1)}`; for instance `F N^{-5000} = N^{-5001}`. -/
theorem F_mul_invPow {k a b : ℕ} (h : a + 1 = b) : F_cap k * invPow k a = invPow k b := by
  rw [F_cap_eq, invPow_def, invPow_def, ← h, pow_succ, mul_comm]

theorem q_stock_pos {k : ℕ} (hk : 1 ≤ k) : 0 < q_stock k := by
  rw [q_stock_eq]; exact invPow_pos hk 3000

theorem eta0_stock_pos {k : ℕ} (hk : 1 ≤ k) : 0 < eta0_stock k := by
  rw [eta0_stock_eq]; exact mul_pos (q_stock_pos hk) (invPow_pos hk 160)

/-- `F N^{-2000} q = F N^{-5000}`. -/
theorem F_pow2000_mul_q (k : ℕ) :
    F_cap k * invPow k 2000 * q_stock k = F_cap k * invPow k 5000 := by
  rw [q_stock_eq, mul_assoc, invPow_mul (by norm_num : 2000 + 3000 = 5000)]

/-! ## The slots of `U`

Buyer `i` values `U` at `1`. A slot ends at the earliest buyer mark of value `F` from its
start, so no slot is worth more than `F` to anyone. -/

/-- At step `s`, if the earlier slots were each worth at most `F` to buyer `i`, the rest of `U`
is worth at least `(N - s) F` to `i`. -/
theorem remaining_value_ge {k : ℕ} (hk : 1 ≤ k) (v : ℕ → ℝ) {s : ℕ}
    (hv : ∀ t < s, v t ≤ F_cap k) :
    ((N_slots k : ℝ) - s) * F_cap k ≤ 1 - ∑ t ∈ Finset.range s, v t := by
  have h1 : ∑ t ∈ Finset.range s, v t ≤ s * F_cap k := by
    have := Finset.sum_le_card_nsmul (Finset.range s) v (F_cap k)
      (fun t ht => hv t (Finset.mem_range.mp ht))
    simpa [Finset.card_range, nsmul_eq_mul] using this
  have h2 : ((N_slots k : ℝ) - s) * F_cap k = 1 - s * F_cap k := by
    rw [sub_mul, N_mul_F hk]
  linarith

/-- All requests fit: at a step `s < N`, the rest of `U` is worth at least `F` to every buyer
whose earlier slots each cost at most `F`. -/
theorem request_fits {k : ℕ} (hk : 1 ≤ k) (v : ℕ → ℝ) {s : ℕ} (hs : s < N_slots k)
    (hv : ∀ t < s, v t ≤ F_cap k) :
    F_cap k ≤ 1 - ∑ t ∈ Finset.range s, v t := by
  have h := remaining_value_ge hk v hv
  have hs' : (1 : ℝ) ≤ (N_slots k : ℝ) - s := by
    have : ((s : ℕ) : ℝ) + 1 ≤ (N_slots k : ℝ) := by exact_mod_cast hs
    linarith
  have hF := F_cap_pos hk
  nlinarith

/-- A mark exists by the intermediate value theorem: a continuous cumulative value `φ` on a
chart `[a, b]` reaches every target `τ` between `0` and `φ b - φ a`. -/
theorem exists_mark {φ : ℝ → ℝ} {a b τ : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : 0 ≤ τ) (hτ : τ ≤ φ b - φ a) :
    ∃ x ∈ Set.Icc a b, φ x - φ a = τ := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hφ
    (show φ a + τ ∈ Set.Icc (φ a) (φ b) from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx, by linarith⟩

/-- A target below the value of the chart is marked strictly before its end. -/
theorem exists_mark_lt {φ : ℝ → ℝ} {a b τ : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : 0 ≤ τ) (hτ : τ < φ b - φ a) :
    ∃ x ∈ Set.Ico a b, φ x - φ a = τ := by
  obtain ⟨x, hx, hfx⟩ := exists_mark hab hφ h0 hτ.le
  refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
  rintro rfl
  linarith

/-- The end of a slot: the earliest of the buyers' marks. -/
noncomputable def slotEnd {k : ℕ} (hk : 0 < k) (mark : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ mark

/-- A slot that ends at the earliest mark of value `F` (from the start `a`, along monotone
cumulative values `Φ i`) is worth at most `F` to every buyer and exactly `F` to some buyer. -/
theorem slotEnd_spec {k : ℕ} (hk : 0 < k) (Φ : Fin k → ℝ → ℝ) (hΦ : ∀ i, Monotone (Φ i))
    (a : ℝ) (mark : Fin k → ℝ) (hmark : ∀ i, Φ i (mark i) - Φ i a = F_cap k) :
    (∀ i, Φ i (slotEnd hk mark) - Φ i a ≤ F_cap k) ∧
      ∃ i, Φ i (slotEnd hk mark) - Φ i a = F_cap k := by
  refine ⟨fun i => ?_, ?_⟩
  · have : slotEnd hk mark ≤ mark i := Finset.inf'_le _ (Finset.mem_univ i)
    have := hΦ i this
    linarith [hmark i]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin k)).Nonempty) mark
    refine ⟨i, ?_⟩
    rw [slotEnd, hi]
    exact hmark i

/-- Each column has a zero: if no buyer values a slot above `F` and some buyer values it at `F`,
then all costs `c_i = F - v_i` are nonnegative and one of them is zero. -/
theorem column_has_zero {k : ℕ} (v : Fin k → ℝ) (hle : ∀ i, v i ≤ F_cap k)
    (heq : ∃ i, v i = F_cap k) :
    (∀ i, 0 ≤ F_cap k - v i) ∧ ∃ i, F_cap k - v i = 0 := by
  refine ⟨fun i => sub_nonneg.mpr (hle i), ?_⟩
  obtain ⟨i, hi⟩ := heq
  exact ⟨i, by rw [hi, sub_self]⟩

/-- The leftover is worth `∑_s c_{is}` in row `i`. -/
theorem leftover_eq_sum_costs {k : ℕ} (hk : 1 ≤ k) (v : Fin (N_slots k) → ℝ) :
    1 - ∑ s, v s = ∑ s, (F_cap k - v s) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, N_mul_F hk]

/-- In a column with a zero, every cost is at most the range of the slot's values. -/
theorem cost_le_range {k : ℕ} (H : (Finset.univ : Finset (Fin k)).Nonempty) (v : Fin k → ℝ)
    (heq : ∃ i, v i = F_cap k) (i : Fin k) :
    F_cap k - v i ≤ Finset.univ.sup' H v - Finset.univ.inf' H v := by
  obtain ⟨j, hj⟩ := heq
  have h1 : v j ≤ Finset.univ.sup' H v := Finset.le_sup' v (Finset.mem_univ j)
  have h2 : Finset.univ.inf' H v ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  linarith

/-- If some cost exceeds `F N^{-5000}`, the slot's values have range above `N^{-5001}`, which
gives a measured split on `U`. -/
theorem slot_measured_split {k : ℕ} (H : (Finset.univ : Finset (Fin k)).Nonempty)
    (v : Fin k → ℝ) (heq : ∃ i, v i = F_cap k) {i : Fin k}
    (hc : F_cap k * invPow k 5000 < F_cap k - v i) :
    invPow k 5001 < Finset.univ.sup' H v - Finset.univ.inf' H v ∧
      ∃ a b, invPow k 5001 < v a - v b := by
  rw [F_mul_invPow (by norm_num : 5000 + 1 = 5001)] at hc
  obtain ⟨j, hj⟩ := heq
  refine ⟨lt_of_lt_of_le hc (cost_le_range H v ⟨j, hj⟩ i), j, i, ?_⟩
  rw [hj]
  exact hc

/-- When all costs are at most `F N^{-5000}`, every mark target `|c - m| / q` is at most
`F N^{-2000}`. -/
theorem mark_target_le {k : ℕ} (hk : 1 ≤ k) {c m : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ F_cap k * invPow k 5000) (hm0 : 0 ≤ m)
    (hm1 : m ≤ F_cap k * invPow k 5000) :
    |c - m| / q_stock k ≤ F_cap k * invPow k 2000 := by
  rw [div_le_iff₀ (q_stock_pos hk), F_pow2000_mul_q]
  rw [abs_le]
  constructor <;> linarith

/-- `F N^{-2000} < F - F N^{-5000}`. -/
theorem F_pow2000_lt {k : ℕ} (hk : 1 ≤ k) :
    F_cap k * invPow k 2000 < F_cap k - F_cap k * invPow k 5000 := by
  have h1 := invPow_le hk (by norm_num : 1 ≤ 2000)
  have h2 := invPow_le hk (by norm_num : 1 ≤ 5000)
  have hF := F_cap_pos hk
  nlinarith

/-- Every mark target fits strictly inside `W_0`, whose cost is at most `F N^{-5000}`. -/
theorem mark_target_lt_W0 {k : ℕ} (hk : 1 ≤ k) {c m v₀ : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ F_cap k * invPow k 5000) (hm0 : 0 ≤ m)
    (hm1 : m ≤ F_cap k * invPow k 5000)
    (hv₀ : F_cap k - v₀ ≤ F_cap k * invPow k 5000) :
    |c - m| / q_stock k < v₀ := by
  have h1 := mark_target_le hk hc0 hc1 hm0 hm1
  have h2 := F_pow2000_lt hk
  linarith

/-! ## Order statistics

`orderStat f j` is the entry at index `j` (counting from `0`) of the sorted list of the values
of `f`. -/


/-- The `j`-th smallest value of `f`, counting from `0`. -/
noncomputable def orderStat {ι : Type*} [Fintype ι] (f : ι → ℝ) (j : ℕ) : ℝ :=
  ((Finset.univ.val.map f).sort (· ≤ ·)).getD j 0

theorem card_filter_eq_countP {ι : Type*} [Fintype ι] (f : ι → ℝ) (p : ℝ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun s => p (f s))).card =
      ((Finset.univ.val.map f).sort (· ≤ ·)).countP (fun a => decide (p a)) := by
  have h1 : (Finset.univ.filter (fun s => p (f s))).card =
      Multiset.card (Multiset.filter p (Finset.univ.val.map f)) := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have h2 : Multiset.filter p (Finset.univ.val.map f) =
      ↑(((Finset.univ.val.map f).sort (· ≤ ·)).filter (fun a => decide (p a))) := by
    conv_lhs => rw [← Multiset.sort_eq (Finset.univ.val.map f) (· ≤ ·)]
    rw [Multiset.filter_coe]
  rw [h1, h2, Multiset.coe_card, List.countP_eq_length_filter]

theorem orderStat_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) {j : ℕ} (hj : j < Fintype.card ι) :
    ∃ h : j < ((Finset.univ.val.map f).sort (· ≤ ·)).length,
      orderStat f j = ((Finset.univ.val.map f).sort (· ≤ ·))[j] := by
  have hlen : ((Finset.univ.val.map f).sort (· ≤ ·)).length = Fintype.card ι := by
    rw [Multiset.length_sort, Multiset.card_map]; rfl
  refine ⟨by omega, ?_⟩
  unfold orderStat
  rw [List.getD_eq_getElem]

/-- The order statistic is one of the values. -/
theorem orderStat_mem {ι : Type*} [Fintype ι] (f : ι → ℝ) {j : ℕ} (hj : j < Fintype.card ι) :
    ∃ s, f s = orderStat f j := by
  obtain ⟨h, hEq⟩ := orderStat_eq f hj
  have hm : orderStat f j ∈ ((Finset.univ.val.map f).sort (· ≤ ·)) := by
    rw [hEq]; exact List.getElem_mem h
  rw [Multiset.mem_sort, Multiset.mem_map] at hm
  obtain ⟨s, _, hs⟩ := hm
  exact ⟨s, hs⟩

/-- At least `j + 1` values are at most the `j`-th smallest. -/
theorem card_le_orderStat {ι : Type*} [Fintype ι] (f : ι → ℝ) {j : ℕ}
    (hj : j < Fintype.card ι) :
    j + 1 ≤ (Finset.univ.filter (fun s => f s ≤ orderStat f j)).card := by
  obtain ⟨h, hEq⟩ := orderStat_eq f hj
  rw [card_filter_eq_countP f (· ≤ orderStat f j)]
  set L := (Finset.univ.val.map f).sort (· ≤ ·) with hL
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hsub : (L.take (j + 1)).Sublist L := List.take_sublist _ _
  have hall : (L.take (j + 1)).countP (fun a => decide (a ≤ orderStat f j)) =
      (L.take (j + 1)).length := by
    rw [List.countP_eq_length]
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [List.length_take] at ha
    rw [List.getElem_take, hEq]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_or_ge a j with haj | haj
    · exact (List.pairwise_iff_getElem.mp hsorted) a j _ h haj
    · have : a = j := by omega
      subst this; exact le_rfl
  have := List.Sublist.countP_le (p := fun a => decide (a ≤ orderStat f j)) hsub
  rw [hall, List.length_take] at this
  omega

/-- At least `card ι - j` values are at least the `j`-th smallest. -/
theorem card_orderStat_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {j : ℕ}
    (hj : j < Fintype.card ι) :
    Fintype.card ι - j ≤ (Finset.univ.filter (fun s => orderStat f j ≤ f s)).card := by
  obtain ⟨h, hEq⟩ := orderStat_eq f hj
  rw [card_filter_eq_countP f (orderStat f j ≤ ·)]
  set L := (Finset.univ.val.map f).sort (· ≤ ·) with hL
  have hlen : L.length = Fintype.card ι := by
    rw [hL, Multiset.length_sort, Multiset.card_map]; rfl
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hsub : (L.drop j).Sublist L := List.drop_sublist _ _
  have hall : (L.drop j).countP (fun a => decide (orderStat f j ≤ a)) = (L.drop j).length := by
    rw [List.countP_eq_length]
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [List.length_drop] at ha
    rw [List.getElem_drop, hEq]
    simp only [decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsorted) j (j + a) h (by omega) (by omega)
  have := List.Sublist.countP_le (p := fun a => decide (orderStat f j ≤ a)) hsub
  rw [hall, List.length_drop] at this
  omega

/-! ## A greedy matching

`greedyMatch ok r` runs `r` rounds. Each round adds the first pair `(s, t)` (in lexicographic
order) of distinct slots, both unused so far, with `ok s t`. When no such pair exists, the
matching stays as it is. The function is computable for any decidable relation `ok`. -/


/-- The endpoints of a list of pairs. -/
def endpoints {α : Type*} (M : List (α × α)) : List α := M.flatMap (fun p => [p.1, p.2])

theorem endpoints_append {α : Type*} (M M' : List (α × α)) :
    endpoints (M ++ M') = endpoints M ++ endpoints M' := by
  simp [endpoints]

theorem length_endpoints {α : Type*} (M : List (α × α)) :
    (endpoints M).length = 2 * M.length := by
  induction M with
  | nil => simp [endpoints]
  | cons p M ih =>
    simp only [endpoints, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem mem_endpoints {α : Type*} {M : List (α × α)} {p : α × α} (hp : p ∈ M) :
    p.1 ∈ endpoints M ∧ p.2 ∈ endpoints M := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨p, hp, Or.inl rfl⟩, ⟨p, hp, Or.inr rfl⟩⟩

/-- All ordered pairs of elements of `Fin n`. -/
def allPairs (n : ℕ) : List (Fin n × Fin n) := List.finRange n ×ˢ List.finRange n

theorem mem_allPairs {n : ℕ} (p : Fin n × Fin n) : p ∈ allPairs n := by
  obtain ⟨a, b⟩ := p
  exact List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩

/-- The greedy matching after `r` rounds. -/
def greedyMatch {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] :
    ℕ → List (Fin n × Fin n)
  | 0 => []
  | r + 1 =>
    let M := greedyMatch ok r
    match (allPairs n).find? (fun p => decide
        (p.1 ≠ p.2 ∧ p.1 ∉ endpoints M ∧ p.2 ∉ endpoints M ∧ ok p.1 p.2)) with
    | none => M
    | some p => M ++ [p]

/-- The pairs `(s, t)` that could still be added to the matching `M`. -/
def Addable {n : ℕ} (ok : Fin n → Fin n → Prop) (M : List (Fin n × Fin n)) (s t : Fin n) :
    Prop :=
  s ≠ t ∧ s ∉ endpoints M ∧ t ∉ endpoints M ∧ ok s t

/-- One round either stops at a maximal matching or adds an addable pair. -/
theorem greedyMatch_succ {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] (r : ℕ) :
    (greedyMatch ok (r + 1) = greedyMatch ok r ∧
        ∀ s t, ¬ Addable ok (greedyMatch ok r) s t) ∨
      ∃ p, Addable ok (greedyMatch ok r) p.1 p.2 ∧
        greedyMatch ok (r + 1) = greedyMatch ok r ++ [p] := by
  simp only [greedyMatch]
  split
  · next h =>
    left
    refine ⟨rfl, fun s t hst => ?_⟩
    rw [List.find?_eq_none] at h
    have := h (s, t) (mem_allPairs _)
    simp only [decide_eq_true_eq] at this
    exact this hst
  · next p h =>
    right
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact ⟨p, this, rfl⟩

theorem greedyMatch_length_le {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] (r : ℕ) :
    (greedyMatch ok r).length ≤ r := by
  induction r with
  | zero => simp [greedyMatch]
  | succ r ih =>
    rcases greedyMatch_succ ok r with ⟨h, _⟩ | ⟨p, _, h⟩
    · rw [h]; omega
    · rw [h, List.length_append, List.length_singleton]; omega

theorem greedyMatch_ok {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] (r : ℕ) :
    ∀ p ∈ greedyMatch ok r, ok p.1 p.2 := by
  induction r with
  | zero => simp [greedyMatch]
  | succ r ih =>
    rcases greedyMatch_succ ok r with ⟨h, _⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ih
    · rw [h]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ih q hq
      · rw [List.mem_singleton] at hq; subst hq; exact hp.2.2.2

theorem greedyMatch_nodup {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] (r : ℕ) :
    (endpoints (greedyMatch ok r)).Nodup := by
  induction r with
  | zero => simp [greedyMatch, endpoints]
  | succ r ih =>
    rcases greedyMatch_succ ok r with ⟨h, _⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ih
    · rw [h, endpoints_append, List.nodup_append]
      obtain ⟨hne, h1, h2, _⟩ := hp
      refine ⟨ih, ?_, ?_⟩
      · simp [endpoints, hne]
      · intro a ha b hb hab
        subst hab
        simp only [endpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact h1 ha
        · exact h2 ha

/-- If the greedy matching stopped early, it is maximal. -/
theorem greedyMatch_maximal {n : ℕ} (ok : Fin n → Fin n → Prop) [DecidableRel ok] (r : ℕ)
    (hr : (greedyMatch ok r).length < r) :
    ∀ s t, ¬ Addable ok (greedyMatch ok r) s t := by
  induction r with
  | zero => simp at hr
  | succ r ih =>
    rcases greedyMatch_succ ok r with ⟨h, hmax⟩ | ⟨p, hp, h⟩
    · rw [h]; exact hmax
    · rw [h, List.length_append, List.length_singleton] at hr
      exact absurd hp (ih (by omega) p.1 p.2)

/-- Two endpoints of a matching with distinct endpoints that coincide come from the same pair. -/
theorem endpoints_index_eq {α : Type*} {M : List (α × α)} (hM : (endpoints M).Nodup) {a b : ℕ}
    (ha : a < M.length) (hb : b < M.length) {z : α} (hza : z = M[a].1 ∨ z = M[a].2)
    (hzb : z = M[b].1 ∨ z = M[b].2) : a = b := by
  rw [endpoints, List.nodup_flatMap] at hM
  have hpw := List.pairwise_iff_getElem.mp hM.2
  have hmem : ∀ c (hc : c < M.length), z = M[c].1 ∨ z = M[c].2 → z ∈ [M[c].1, M[c].2] := by
    intro c hc h
    rcases h with h | h <;> simp [h]
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact (hpw a b ha hb h : List.Disjoint _ _) (hmem a ha hza) (hmem b hb hzb)
  · exact (hpw b a hb ha h : List.Disjoint _ _) (hmem b hb hzb) (hmem a ha hza)

/-- The two slots of a pair in a matching with distinct endpoints are distinct. -/
theorem endpoints_fst_ne_snd {α : Type*} {M : List (α × α)} (hM : (endpoints M).Nodup) {a : ℕ}
    (ha : a < M.length) : M[a].1 ≠ M[a].2 := by
  rw [endpoints, List.nodup_flatMap] at hM
  have := hM.1 _ (List.getElem_mem ha)
  simpa using this

/-- A matching of length `n` with distinct endpoints uses `2n` distinct slots. -/
theorem pairSlots_injective {α : Type*} {M : List (α × α)} (hM : (endpoints M).Nodup) {n : ℕ}
    (hn : M.length = n) :
    Function.Injective (Sum.elim (fun r : Fin n => (M[r.val]'(hn ▸ r.isLt)).1)
      (fun r : Fin n => (M[r.val]'(hn ▸ r.isLt)).2)) := by
  rintro (r | r) (r' | r') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext (endpoints_index_eq hM _ _ (Or.inl rfl) (Or.inl h)))
  · have := endpoints_index_eq hM _ _ (Or.inl rfl) (Or.inr h)
    exact absurd (h.trans (by simp only [this])) (endpoints_fst_ne_snd hM _)
  · have := endpoints_index_eq hM _ _ (Or.inr rfl) (Or.inl h)
    exact absurd ((h.trans (by simp only [this])).symm) (endpoints_fst_ne_snd hM _)
  · exact congrArg Sum.inr (Fin.ext (endpoints_index_eq hM _ _ (Or.inr rfl) (Or.inr h)))

/-! ## The other slots and their row medians -/

/-- The other slots `W_1, …, W_{N-1}`; `s : OtherSlot k` stands for `W_{s+1}`. -/
abbrev OtherSlot (k : ℕ) := Fin (N_slots k - 1)

/-- The slot `W_{s+1}` among all `N` slots. -/
def otherToSlot {k : ℕ} (s : OtherSlot k) : Fin (N_slots k) := ⟨s.val + 1, by omega⟩

theorem otherToSlot_injective {k : ℕ} : Function.Injective (otherToSlot (k := k)) := by
  intro s t h
  have := congrArg Fin.val h
  simp only [otherToSlot] at this
  exact Fin.ext (by omega)

theorem otherToSlot_val_ne_zero {k : ℕ} (s : OtherSlot k) : (otherToSlot s).val ≠ 0 := by
  simp [otherToSlot]

/-- There is an odd number `N - 1 = 2(500k - 1) + 1` of other slots. -/
theorem card_otherSlot {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OtherSlot k) = 2 * (500 * k - 1) + 1 := by
  rw [Fintype.card_fin, N_slots]; omega

/-- The median cost `m_i` of the other slots in row `i`: the middle entry, at index
`500k - 1`, of the sorted row. -/
noncomputable def medianCost {k : ℕ} (c : Fin k → OtherSlot k → ℝ) (i : Fin k) : ℝ :=
  orderStat (c i) (500 * k - 1)

theorem median_idx_lt {k : ℕ} (hk : 1 ≤ k) : 500 * k - 1 < Fintype.card (OtherSlot k) := by
  rw [Fintype.card_fin, N_slots]; omega

/-- At least `500k` other slots cost at most the median. -/
theorem median_card_le {k : ℕ} (hk : 1 ≤ k) (c : Fin k → OtherSlot k → ℝ) (i : Fin k) :
    500 * k ≤ (Finset.univ.filter (fun s => c i s ≤ medianCost c i)).card := by
  have := card_le_orderStat (c i) (median_idx_lt hk)
  unfold medianCost; omega

/-- At least `500k` other slots cost at least the median. -/
theorem median_card_ge {k : ℕ} (hk : 1 ≤ k) (c : Fin k → OtherSlot k → ℝ) (i : Fin k) :
    500 * k ≤ (Finset.univ.filter (fun s => medianCost c i ≤ c i s)).card := by
  have := card_orderStat_le (c i) (median_idx_lt hk)
  have hc : Fintype.card (OtherSlot k) = 1000 * k - 1 := by rw [Fintype.card_fin, N_slots]
  unfold medianCost; omega

/-- The median is the cost of some other slot. -/
theorem median_mem {k : ℕ} (hk : 1 ≤ k) (c : Fin k → OtherSlot k → ℝ) (i : Fin k) :
    ∃ s, c i s = medianCost c i :=
  orderStat_mem (c i) (median_idx_lt hk)

/-! ## Marks in `W_0`, the cutoff and the near stock -/

/-- The data of the marks in `W_0`.

* `c i s` is the cost `c_{i,s+1} = F - v_i(W_{s+1})` of an other slot.
* `Φ i x` is the value to buyer `i` of the chart of `W_0` up to the point `x`, so that
  `v_i([a, x]) = Φ i x - Φ i a`. We only use that `Φ i` is monotone, so zero-value plateaus are
  allowed and the marks may be any legal cut replies.
* A positive target `|c_{is} - m_i| / q` gets a mark `mark i s` of exactly this value from the
  start of `W_0`; a zero target gets no mark, which we record as `mark i s = start`. -/
structure StockData (k : ℕ) where
  two_le : 2 ≤ k
  c : Fin k → OtherSlot k → ℝ
  Φ : Fin k → ℝ → ℝ
  Φ_mono : ∀ i, Monotone (Φ i)
  start : ℝ
  mark : Fin k → OtherSlot k → ℝ
  mark_of_zero : ∀ i s, |c i s - medianCost c i| = 0 → mark i s = start
  mark_of_pos : ∀ i s, 0 < |c i s - medianCost c i| →
    Φ i (mark i s) - Φ i start = |c i s - medianCost c i| / q_stock k

/-- All costs passed the check: `0 ≤ c_{is} ≤ F N^{-5000}`. -/
def CostsSmall {k : ℕ} (c : Fin k → OtherSlot k → ℝ) : Prop :=
  ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * invPow k 5000

namespace StockData

variable {k : ℕ} (D : StockData k)

include D in
theorem one_le : 1 ≤ k := le_trans (by norm_num) D.two_le

include D in
theorem univ_nonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
  ⟨⟨0, by have := D.two_le; omega⟩, Finset.mem_univ _⟩

/-- The row median `m_i`. -/
noncomputable abbrev m (i : Fin k) : ℝ := medianCost D.c i

/-- `x_s`: the latest of the marks for `s`, or the start if there are none. -/
noncomputable def x (s : OtherSlot k) : ℝ := Finset.univ.sup' D.univ_nonempty (fun i => D.mark i s)

/-- The index of the cutoff: `B` ends at the `(N-1-20k)`-th smallest `x_s`, which is the entry
at index `N - 2 - 20k` counting from `0`. -/
def cutIdx (k : ℕ) : ℕ := N_slots k - 2 - 20 * k

/-- The end of the prefix `B` of `W_0`. -/
noncomputable def cutPos : ℝ := orderStat D.x (cutIdx k)

/-- `b_i = v_i(B)`. -/
noncomputable def b (i : Fin k) : ℝ := D.Φ i D.cutPos - D.Φ i D.start

/-- The near stock: the other slots with `x_s` at or before the cutoff. -/
noncomputable def nearStock : Finset (OtherSlot k) := Finset.univ.filter (fun s => D.x s ≤ D.cutPos)

/-- The slots with `x_s` at or beyond the cutoff. -/
noncomputable def farSlots : Finset (OtherSlot k) := Finset.univ.filter (fun s => D.cutPos ≤ D.x s)

theorem start_lt_mark {i : Fin k} {s : OtherSlot k} (h : 0 < |D.c i s - D.m i|) :
    D.start < D.mark i s := by
  by_contra hle
  have h1 := D.Φ_mono i (not_lt.mp hle)
  have h2 := D.mark_of_pos i s h
  have h3 : 0 < |D.c i s - D.m i| / q_stock k := div_pos h (q_stock_pos D.one_le)
  linarith

theorem start_le_mark (i : Fin k) (s : OtherSlot k) : D.start ≤ D.mark i s := by
  rcases (abs_nonneg (D.c i s - D.m i)).lt_or_eq with h | h
  · exact (D.start_lt_mark h).le
  · exact (D.mark_of_zero i s h.symm).ge

theorem mark_le_x (i : Fin k) (s : OtherSlot k) : D.mark i s ≤ D.x s :=
  Finset.le_sup' (fun i => D.mark i s) (Finset.mem_univ i)

theorem exists_x_eq_mark (s : OtherSlot k) : ∃ i, D.x s = D.mark i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' D.univ_nonempty (fun i => D.mark i s)
  exact ⟨i, hi⟩

theorem start_le_x (s : OtherSlot k) : D.start ≤ D.x s := by
  obtain ⟨i, hi⟩ := D.exists_x_eq_mark s
  rw [hi]; exact D.start_le_mark i s

/-- `x_s` is the start exactly when no mark is placed for `s`. -/
theorem x_eq_start_iff (s : OtherSlot k) : D.x s = D.start ↔ ∀ i, D.c i s = D.m i := by
  constructor
  · intro hx i
    by_contra hne
    have := D.start_lt_mark (abs_pos.mpr (sub_ne_zero.mpr hne))
    have := D.mark_le_x i s
    linarith
  · intro h
    obtain ⟨i, hi⟩ := D.exists_x_eq_mark s
    rw [hi]
    exact D.mark_of_zero i s (by rw [h i, sub_self, abs_zero])

include D in
theorem cutIdx_lt : cutIdx k < Fintype.card (OtherSlot k) := by
  have := D.two_le
  rw [Fintype.card_fin, cutIdx, N_slots]; omega

theorem exists_x_eq_cut : ∃ s, D.x s = D.cutPos := orderStat_mem D.x D.cutIdx_lt

theorem start_le_cut : D.start ≤ D.cutPos := by
  obtain ⟨s, hs⟩ := D.exists_x_eq_cut
  rw [← hs]; exact D.start_le_x s

theorem b_nonneg (i : Fin k) : 0 ≤ D.b i := sub_nonneg.mpr (D.Φ_mono i D.start_le_cut)

/-- For any cutoff `y ≥ start`, a mark at or before `y` bounds the deviation by `q` times the
value of `[start, y]`. Only the order of the marks is used, so this holds on plateaus. -/
theorem dev_le_of_mark_le_any {i : Fin k} {s : OtherSlot k} {y : ℝ} (hy : D.start ≤ y)
    (h : D.mark i s ≤ y) : |D.c i s - D.m i| ≤ q_stock k * (D.Φ i y - D.Φ i D.start) := by
  have hq := q_stock_pos D.one_le
  rcases (abs_nonneg (D.c i s - D.m i)).lt_or_eq with hpos | hzero
  · have h1 := D.mark_of_pos i s hpos
    have h2 := D.Φ_mono i h
    have h3 : |D.c i s - D.m i| / q_stock k ≤ D.Φ i y - D.Φ i D.start := by linarith
    rw [div_le_iff₀ hq] at h3
    linarith
  · rw [← hzero]; exact mul_nonneg hq.le (sub_nonneg.mpr (D.Φ_mono i hy))

/-- For any cutoff `y`, a positive mark at or beyond `y` bounds the deviation from below by `q`
times the value of `[start, y]`. -/
theorem le_dev_of_le_mark_any {i : Fin k} {s : OtherSlot k} {y : ℝ}
    (hpos : 0 < |D.c i s - D.m i|) (h : y ≤ D.mark i s) :
    q_stock k * (D.Φ i y - D.Φ i D.start) ≤ |D.c i s - D.m i| := by
  have hq := q_stock_pos D.one_le
  have h1 := D.mark_of_pos i s hpos
  have h2 := D.Φ_mono i h
  have h3 : D.Φ i y - D.Φ i D.start ≤ |D.c i s - D.m i| / q_stock k := by linarith
  rw [le_div_iff₀ hq] at h3
  linarith

/-- A mark at or before the cutoff bounds the deviation: `|c_{is} - m_i| ≤ q b_i`. -/
theorem dev_le_of_mark_le {i : Fin k} {s : OtherSlot k} (h : D.mark i s ≤ D.cutPos) :
    |D.c i s - D.m i| ≤ q_stock k * D.b i :=
  D.dev_le_of_mark_le_any D.start_le_cut h

/-- A positive mark at or beyond the cutoff bounds the deviation from below:
`q b_i ≤ |c_{is} - m_i|`. -/
theorem le_dev_of_cut_le {i : Fin k} {s : OtherSlot k} (hpos : 0 < |D.c i s - D.m i|)
    (h : D.cutPos ≤ D.mark i s) : q_stock k * D.b i ≤ |D.c i s - D.m i| :=
  D.le_dev_of_le_mark_any hpos h

/-- The near stock has at least `N - 1 - 20k` slots. -/
theorem card_nearStock : N_slots k - 1 - 20 * k ≤ D.nearStock.card := by
  have h := card_le_orderStat D.x D.cutIdx_lt
  have := D.two_le
  have h2 : cutIdx k + 1 = N_slots k - 1 - 20 * k := by unfold cutIdx N_slots; omega
  unfold nearStock cutPos
  omega

/-- At least `20k + 1` slots have `x_s` at or beyond the cutoff. -/
theorem card_farSlots : 20 * k + 1 ≤ D.farSlots.card := by
  have h := card_orderStat_le D.x D.cutIdx_lt
  have := D.two_le
  have h2 : Fintype.card (OtherSlot k) - cutIdx k = 20 * k + 1 := by
    rw [Fintype.card_fin]; unfold cutIdx N_slots; omega
  unfold farSlots cutPos
  omega

/-- Near slots are close to the median in every row. -/
theorem near_dev {s : OtherSlot k} (hs : s ∈ D.nearStock) (i : Fin k) :
    |D.c i s - D.m i| ≤ q_stock k * D.b i :=
  D.dev_le_of_mark_le ((D.mark_le_x i s).trans (Finset.mem_filter.mp hs).2)

/-- **Near stock.** The costs of near slots differ by at most `2 q b_i` in row `i`. -/
theorem near_diam {s₁ s₂ : OtherSlot k} (h₁ : s₁ ∈ D.nearStock) (h₂ : s₂ ∈ D.nearStock)
    (i : Fin k) : |D.c i s₁ - D.c i s₂| ≤ 2 * q_stock k * D.b i := by
  have e₁ := D.near_dev h₁ i
  have e₂ := D.near_dev h₂ i
  have := abs_sub_le (D.c i s₁) (D.m i) (D.c i s₂)
  rw [abs_sub_comm (D.m i)] at this
  linarith

/-- The same bound for the values: `|v_i(W_{s₁}) - v_i(W_{s₂})| ≤ 2 q b_i`. -/
theorem near_diam_values {s₁ s₂ : OtherSlot k} (h₁ : s₁ ∈ D.nearStock) (h₂ : s₂ ∈ D.nearStock)
    (i : Fin k) :
    |(F_cap k - D.c i s₁) - (F_cap k - D.c i s₂)| ≤ 2 * q_stock k * D.b i := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact D.near_diam h₁ h₂ i

/-- **Identical case.** If the cutoff is the start, every near slot costs the median in every
row. -/
theorem identical_near_eq_median (hcut : D.cutPos = D.start) {s : OtherSlot k}
    (hs : s ∈ D.nearStock) (i : Fin k) : D.c i s = D.m i := by
  have hx : D.x s = D.start := le_antisymm ((Finset.mem_filter.mp hs).2.trans hcut.le)
    (D.start_le_x s)
  exact (D.x_eq_start_iff s).mp hx i

/-- **Identical case.** If the cutoff is the start, `B` is empty. -/
theorem identical_b_zero (hcut : D.cutPos = D.start) (i : Fin k) : D.b i = 0 := by
  unfold b; rw [hcut, sub_self]

/-- **Nonempty `B`.** A positive cutoff is a mark, so `b_{i*}` equals a positive target for
some buyer `i*`. -/
theorem exists_pos_b (hcut : D.start < D.cutPos) :
    ∃ i s, 0 < |D.c i s - D.m i| ∧ D.b i = |D.c i s - D.m i| / q_stock k ∧ 0 < D.b i := by
  obtain ⟨s, hs⟩ := D.exists_x_eq_cut
  obtain ⟨i, hi⟩ := D.exists_x_eq_mark s
  have hpos : 0 < |D.c i s - D.m i| := by
    rcases (abs_nonneg (D.c i s - D.m i)).lt_or_eq with h | h
    · exact h
    · have := D.mark_of_zero i s h.symm
      rw [← hs, hi, this] at hcut
      exact absurd hcut (lt_irrefl _)
  have hb : D.b i = |D.c i s - D.m i| / q_stock k := by
    unfold b; rw [← hs, hi]; exact D.mark_of_pos i s hpos
  exact ⟨i, s, hpos, hb, hb ▸ div_pos hpos (q_stock_pos D.one_le)⟩

/-- The median of a row of small costs is small. -/
theorem median_small (hcost : CostsSmall D.c) (i : Fin k) :
    0 ≤ D.m i ∧ D.m i ≤ F_cap k * invPow k 5000 := by
  obtain ⟨s, hs⟩ := median_mem D.one_le D.c i
  have h : D.m i = D.c i s := hs.symm
  rw [h]; exact hcost i s

/-- **Nonempty `B`.** If all costs are small, some buyer has `0 < b_{i*} ≤ F N^{-2000}`. -/
theorem exists_small_pos_b (hcost : CostsSmall D.c) (hcut : D.start < D.cutPos) :
    ∃ i, 0 < D.b i ∧ D.b i ≤ F_cap k * invPow k 2000 := by
  obtain ⟨i, s, _, hb, hpos⟩ := D.exists_pos_b hcut
  refine ⟨i, hpos, ?_⟩
  rw [hb]
  obtain ⟨hm0, hm1⟩ := D.median_small hcost i
  exact mark_target_le D.one_le (hcost i s).1 (hcost i s).2 hm0 hm1

/-- **Split on `B`.** If some `b_j > 2 F N^{-1000}`, then `b` has range above `F N^{-1000}`,
which gives a measured split on `B` in `U`. -/
theorem split_on_B (hcost : CostsSmall D.c) (hcut : D.start < D.cutPos) {j : Fin k}
    (hj : 2 * (F_cap k * invPow k 1000) < D.b j) :
    ∃ a a', F_cap k * invPow k 1000 < D.b a - D.b a' ∧
      F_cap k * invPow k 1000 < Finset.univ.sup' D.univ_nonempty D.b -
        Finset.univ.inf' D.univ_nonempty D.b := by
  obtain ⟨i, _, hi⟩ := D.exists_small_pos_b hcost hcut
  have h1 : F_cap k * invPow k 2000 ≤ F_cap k * invPow k 1000 :=
    mul_le_mul_of_nonneg_left (invPow_anti D.one_le (by norm_num)) (F_cap_pos D.one_le).le
  have h2 : D.b j - D.b i ≤ Finset.univ.sup' D.univ_nonempty D.b -
      Finset.univ.inf' D.univ_nonempty D.b :=
    sub_le_sub (Finset.le_sup' D.b (Finset.mem_univ j)) (Finset.inf'_le D.b (Finset.mem_univ i))
  exact ⟨j, i, by linarith, by linarith⟩

/-- Every mark target lies strictly inside `W_0` when all costs, including that of `W_0`, are
small: here `v₀ = v_i(W_0)`. -/
theorem target_lt_W0 (hcost : CostsSmall D.c) (i : Fin k) (s : OtherSlot k) {v₀ : ℝ}
    (hv₀ : F_cap k - v₀ ≤ F_cap k * invPow k 5000) :
    |D.c i s - D.m i| / q_stock k < v₀ := by
  obtain ⟨hm0, hm1⟩ := D.median_small hcost i
  exact mark_target_lt_W0 D.one_le (hcost i s).1 (hcost i s).2 hm0 hm1 hv₀

/-- **Far slots.** When `B` is nonempty, each slot with `x_s` at or beyond the cutoff deviates
from the median by a nonzero amount of at least `q b_i` in some row `i`. -/
theorem far_witness (hcut : D.start < D.cutPos) {s : OtherSlot k} (hs : s ∈ D.farSlots) :
    ∃ i, 0 < |D.c i s - D.m i| ∧ q_stock k * D.b i ≤ |D.c i s - D.m i| := by
  obtain ⟨i, hi⟩ := D.exists_x_eq_mark s
  have hcx : D.cutPos ≤ D.x s := (Finset.mem_filter.mp hs).2
  have hpos : 0 < |D.c i s - D.m i| := by
    rcases (abs_nonneg (D.c i s - D.m i)).lt_or_eq with h | h
    · exact h
    · have := D.mark_of_zero i s h.symm
      rw [hi, this] at hcx
      exact absurd hcut (not_lt.mpr hcx)
  exact ⟨i, hpos, D.le_dev_of_cut_le hpos (hcx.trans hi.le)⟩

end StockData

/-! ## Far pairs -/

/-- If `a` and `b` lie on opposite weak sides of `m`, then `|a - m| ≤ |a - b|`. -/
theorem abs_sub_le_of_mul_nonpos {a b m : ℝ} (h : (a - m) * (b - m) ≤ 0) : |a - m| ≤ |a - b| := by
  rcases lt_trichotomy (a - m) 0 with h1 | h1 | h1
  · have h2 : 0 ≤ b - m := by
      by_contra h2
      have := mul_pos_of_neg_of_neg h1 (not_le.mp h2)
      linarith
    rw [abs_of_neg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rw [h1, abs_zero]; exact abs_nonneg _
  · have h2 : b - m ≤ 0 := by
      by_contra h2
      have := mul_pos h1 (not_le.mp h2)
      linarith
    rw [abs_of_pos h1, abs_of_nonneg (by linarith)]
    linarith

/-- A set with more elements than a list has an element outside the list. -/
theorem exists_unused {α : Type*} [DecidableEq α] {S : Finset α} {L : List α}
    (h : L.length < S.card) : ∃ s ∈ S, s ∉ L := by
  obtain ⟨s, hs, hsL⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (List.toFinset_card_le L) h)
  exact ⟨s, hs, fun h' => hsL (List.mem_toFinset.mpr h')⟩

namespace StockData

variable {k : ℕ} (D : StockData k)

/-- `(s, t)` may become a far pair: `s` has `x_s` at or beyond the cutoff, and in some row `i`
where `s` deviates from the median by a nonzero amount of at least `q b_i`, the slot `t` lies on
the opposite weak side of the median. -/
def FarOK (s t : OtherSlot k) : Prop :=
  D.cutPos ≤ D.x s ∧ ∃ i, 0 < |D.c i s - D.m i| ∧ q_stock k * D.b i ≤ |D.c i s - D.m i| ∧
    (D.c i s - D.m i) * (D.c i t - D.m i) ≤ 0

noncomputable instance : DecidableRel D.FarOK := fun s t => by
  unfold FarOK; infer_instance

/-- The greedy far matching: `k` rounds of `greedyMatch` with `FarOK`. -/
noncomputable def farMatch : List (OtherSlot k × OtherSlot k) := greedyMatch D.FarOK k

/-- Each far pair differs by a nonzero amount of at least `q b_i` in some row `i`. -/
theorem farMatch_spec {p : OtherSlot k × OtherSlot k} (hp : p ∈ D.farMatch) :
    ∃ i, 0 < |D.c i p.1 - D.c i p.2| ∧ q_stock k * D.b i ≤ |D.c i p.1 - D.c i p.2| := by
  obtain ⟨_, i, hpos, hq, hopp⟩ := greedyMatch_ok D.FarOK k p hp
  have := abs_sub_le_of_mul_nonpos hopp
  exact ⟨i, lt_of_lt_of_le hpos this, hq.trans this⟩

theorem farMatch_nodup : (endpoints D.farMatch).Nodup := greedyMatch_nodup D.FarOK k

/-- **Far pairs.** When `B` is nonempty, the greedy matching always finds `k` far pairs.
Among the `≥ 20k + 1` far slots, fewer than `2k` are used, so an unused far slot `s` remains;
for its witnessing row `i`, at least `500k` slots lie on the opposite weak side of the median,
and fewer than `2k` of them are used. -/
theorem farMatch_length (hcut : D.start < D.cutPos) : D.farMatch.length = k := by
  by_contra hne
  have hlt : (greedyMatch D.FarOK k).length < k :=
    lt_of_le_of_ne (greedyMatch_length_le _ _) hne
  have hmax := greedyMatch_maximal D.FarOK k hlt
  have hused : (endpoints (greedyMatch D.FarOK k)).length + 2 ≤ 2 * k := by
    rw [length_endpoints]; omega
  have hk := D.two_le
  obtain ⟨s, hsF, hsU⟩ := exists_unused (S := D.farSlots)
    (L := endpoints (greedyMatch D.FarOK k)) (by have := D.card_farSlots; omega)
  obtain ⟨i, hpos, hq⟩ := D.far_witness hcut hsF
  have hcx : D.cutPos ≤ D.x s := (Finset.mem_filter.mp hsF).2
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hpos)) with hlo | hhi
  · obtain ⟨t, htS, htU⟩ := exists_unused
      (S := Finset.univ.filter (fun t => medianCost D.c i ≤ D.c i t))
      (L := endpoints (greedyMatch D.FarOK k))
      (by have := median_card_ge D.one_le D.c i; omega)
    have ht : D.m i ≤ D.c i t := (Finset.mem_filter.mp htS).2
    have hst : s ≠ t := by rintro rfl; linarith
    exact hmax s t ⟨hst, hsU, htU, hcx, i, hpos, hq,
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
  · obtain ⟨t, htS, htU⟩ := exists_unused
      (S := Finset.univ.filter (fun t => D.c i t ≤ medianCost D.c i))
      (L := endpoints (greedyMatch D.FarOK k))
      (by have := median_card_le D.one_le D.c i; omega)
    have ht : D.c i t ≤ D.m i := (Finset.mem_filter.mp htS).2
    have hst : s ≠ t := by rintro rfl; linarith
    exact hmax s t ⟨hst, hsU, htU, hcx, i, hpos, hq,
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩

/-- The far pairs, indexed by `Fin k`. -/
noncomputable def farPairs (hcut : D.start < D.cutPos) (r : Fin k) : OtherSlot k × OtherSlot k :=
  D.farMatch[r.val]'(by rw [D.farMatch_length hcut]; exact r.isLt)

/-- Each far pair has a witnessing row `i` with a nonzero difference of at least `q b_i`. -/
theorem farPairs_spec (hcut : D.start < D.cutPos) (r : Fin k) :
    ∃ i, 0 < |D.c i (D.farPairs hcut r).1 - D.c i (D.farPairs hcut r).2| ∧
      q_stock k * D.b i ≤ |D.c i (D.farPairs hcut r).1 - D.c i (D.farPairs hcut r).2| :=
  D.farMatch_spec (List.getElem_mem _)

/-- The `k` far pairs use `2k` distinct slots. -/
theorem farPairs_injective (hcut : D.start < D.cutPos) :
    Function.Injective (Sum.elim (fun r => (D.farPairs hcut r).1)
      (fun r => (D.farPairs hcut r).2)) :=
  pairSlots_injective D.farMatch_nodup (D.farMatch_length hcut)

/-! ## Near pairs and the three cases -/

/-- `(s, t)` may become a near pair: both are near slots and their costs have a nonzero
difference of at least `η₀ b_i` in some row `i`. -/
def NearOK (s t : OtherSlot k) : Prop :=
  s ∈ D.nearStock ∧ t ∈ D.nearStock ∧
    ∃ i, 0 < |D.c i s - D.c i t| ∧ eta0_stock k * D.b i ≤ |D.c i s - D.c i t|

noncomputable instance : DecidableRel D.NearOK := fun s t => by
  unfold NearOK; infer_instance

/-- The greedy near matching, stopping at `k` pairs or when no pair remains. -/
noncomputable def nearMatch : List (OtherSlot k × OtherSlot k) := greedyMatch D.NearOK k

theorem nearMatch_length_le : D.nearMatch.length ≤ k := greedyMatch_length_le _ _

theorem nearMatch_nodup : (endpoints D.nearMatch).Nodup := greedyMatch_nodup D.NearOK k

/-- Maximality: if fewer than `k` near pairs were found, two distinct unused near slots differ
in each row `i` by zero or by less than `η₀ b_i`. -/
theorem nearMatch_maximal (hlt : D.nearMatch.length < k) {s₁ s₂ : OtherSlot k}
    (hne : s₁ ≠ s₂) (h₁ : s₁ ∈ D.nearStock) (h₂ : s₂ ∈ D.nearStock)
    (u₁ : s₁ ∉ endpoints D.nearMatch) (u₂ : s₂ ∉ endpoints D.nearMatch) (i : Fin k) :
    |D.c i s₁ - D.c i s₂| = 0 ∨ |D.c i s₁ - D.c i s₂| < eta0_stock k * D.b i := by
  have hmax := greedyMatch_maximal D.NearOK k hlt s₁ s₂
  rcases (abs_nonneg (D.c i s₁ - D.c i s₂)).lt_or_eq with hpos | hzero
  · right
    by_contra hge
    exact hmax ⟨hne, u₁, u₂, h₁, h₂, i, hpos, not_lt.mp hge⟩
  · left; exact hzero.symm

/-- The three cases of the stock. -/
inductive StockCase
  | identical
  | comparable
  | fine
  deriving DecidableEq

/-- The case: identical when the cutoff is the start (`B = ∅`), comparable when `k` near pairs
are found, and fine otherwise. -/
noncomputable def stockCase : StockCase :=
  if D.cutPos = D.start then .identical
  else if D.nearMatch.length = k then .comparable else .fine

theorem stockCase_cases :
    (D.stockCase = .identical ∧ D.cutPos = D.start) ∨
      (D.stockCase = .comparable ∧ D.start < D.cutPos ∧ D.nearMatch.length = k) ∨
      (D.stockCase = .fine ∧ D.start < D.cutPos ∧ D.nearMatch.length < k) := by
  unfold stockCase
  by_cases h1 : D.cutPos = D.start
  · left; exact ⟨by rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)], h1⟩
  · have hlt : D.start < D.cutPos := lt_of_le_of_ne D.start_le_cut (Ne.symm h1)
    by_cases h2 : D.nearMatch.length = k
    · right; left
      exact ⟨by simp only [h1, h2, ite_true, ite_false], hlt, h2⟩
    · right; right
      exact ⟨by simp only [h1, h2, ite_false], hlt,
        lt_of_le_of_ne D.nearMatch_length_le h2⟩

/-- The foreground pairs: none, the near pairs, or the far pairs. -/
noncomputable def foreground : List (OtherSlot k × OtherSlot k) :=
  match D.stockCase with
  | .identical => []
  | .comparable => D.nearMatch
  | .fine => D.farMatch

/-- The diameter factor `e`: `0`, `2q` or `η₀`. -/
noncomputable def eFactor : ℝ :=
  match D.stockCase with
  | .identical => 0
  | .comparable => 2 * q_stock k
  | .fine => eta0_stock k

/-- The eligible parents: the near stock without the foreground and, in the fine case, without
the endpoints of the maximal near matching. -/
noncomputable def parents : Finset (OtherSlot k) :=
  match D.stockCase with
  | .identical => D.nearStock
  | .comparable => D.nearStock \ (endpoints D.nearMatch).toFinset
  | .fine => (D.nearStock \ (endpoints D.nearMatch).toFinset) \ (endpoints D.farMatch).toFinset

theorem parents_subset_near : D.parents ⊆ D.nearStock := by
  intro s hs
  rcases D.stockCase_cases with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
    simp only [parents, h, Finset.mem_sdiff] at hs
  · exact hs
  · exact hs.1
  · exact hs.1.1

theorem foreground_disjoint_parents {s : OtherSlot k} (hs : s ∈ endpoints D.foreground) :
    s ∉ D.parents := by
  rcases D.stockCase_cases with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
    simp only [foreground, parents, h] at hs ⊢
  · simp [endpoints] at hs
  · exact fun h' => (Finset.mem_sdiff.mp h').2 (List.mem_toFinset.mpr hs)
  · exact fun h' => (Finset.mem_sdiff.mp h').2 (List.mem_toFinset.mpr hs)

theorem foreground_nodup : (endpoints D.foreground).Nodup := by
  unfold foreground
  split
  · simp [endpoints]
  · exact D.nearMatch_nodup
  · exact D.farMatch_nodup

/-- **Eligible parents, by case.** At least `N - 1 - 20k` parents in the identical case,
`N - 1 - 22k` in the comparable case and `N + 1 - 24k` in the fine case. -/
theorem card_parents_cases :
    (D.stockCase = .identical → N_slots k - 1 - 20 * k ≤ D.parents.card) ∧
      (D.stockCase = .comparable → N_slots k - 1 - 22 * k ≤ D.parents.card) ∧
      (D.stockCase = .fine → N_slots k + 1 - 24 * k ≤ D.parents.card) := by
  have hk := D.two_le
  have hnear := D.card_nearStock
  have hN : N_slots k = 1000 * k := rfl
  have hE := List.toFinset_card_le (endpoints D.nearMatch)
  have hF := List.toFinset_card_le (endpoints D.farMatch)
  rw [length_endpoints] at hE hF
  have hnl := D.nearMatch_length_le
  have hfl : D.farMatch.length ≤ k := greedyMatch_length_le _ _
  have h1 := Finset.le_card_sdiff (endpoints D.nearMatch).toFinset D.nearStock
  have h2 := Finset.le_card_sdiff (endpoints D.farMatch).toFinset
    (D.nearStock \ (endpoints D.nearMatch).toFinset)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [parents, h]; omega
  · simp only [parents, h]; omega
  · have hlt : D.nearMatch.length < k := by
      rcases D.stockCase_cases with ⟨h', _⟩ | ⟨h', _, _⟩ | ⟨_, _, hlt⟩
      · rw [h] at h'; cases h'
      · rw [h] at h'; cases h'
      · exact hlt
    simp only [parents, h]; omega

/-- **Eligible parents.** More than `N - 25k` slots are eligible as parents. -/
theorem card_parents : N_slots k - 25 * k < D.parents.card := by
  have hk := D.two_le
  have hN : N_slots k = 1000 * k := rfl
  obtain ⟨c₁, c₂, c₃⟩ := D.card_parents_cases
  rcases D.stockCase_cases with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · have := c₁ h; omega
  · have := c₂ h; omega
  · have := c₃ h; omega

/-- **Diameter.** Any two eligible parents differ by at most `e b_i` in row `i`. -/
theorem parents_diam {s₁ s₂ : OtherSlot k} (h₁ : s₁ ∈ D.parents) (h₂ : s₂ ∈ D.parents)
    (i : Fin k) : |D.c i s₁ - D.c i s₂| ≤ D.eFactor * D.b i := by
  have n₁ := D.parents_subset_near h₁
  have n₂ := D.parents_subset_near h₂
  rcases D.stockCase_cases with ⟨h, hcut⟩ | ⟨h, _, _⟩ | ⟨h, _, hlt⟩
  · simp only [eFactor, h]
    rw [D.identical_near_eq_median hcut n₁, D.identical_near_eq_median hcut n₂, sub_self,
      abs_zero, zero_mul]
  · simp only [eFactor, h]
    exact D.near_diam n₁ n₂ i
  · simp only [eFactor, h]
    have hb := mul_nonneg (eta0_stock_pos D.one_le).le (D.b_nonneg i)
    by_cases hne : s₁ = s₂
    · rw [hne, sub_self, abs_zero]; exact hb
    · simp only [parents, h, Finset.mem_sdiff, List.mem_toFinset] at h₁ h₂
      rcases D.nearMatch_maximal hlt hne n₁ n₂ h₁.1.2 h₂.1.2 i with h0 | h0
      · rw [h0]; exact hb
      · exact h0.le

/-- **Fine case.** Every two eligible parents differ in row `i` by zero or by less than
`η₀ b_i`. -/
theorem fine_parents_close (h : D.stockCase = .fine) {s₁ s₂ : OtherSlot k}
    (h₁ : s₁ ∈ D.parents) (h₂ : s₂ ∈ D.parents) (i : Fin k) :
    |D.c i s₁ - D.c i s₂| = 0 ∨ |D.c i s₁ - D.c i s₂| < eta0_stock k * D.b i := by
  have n₁ := D.parents_subset_near h₁
  have n₂ := D.parents_subset_near h₂
  have hlt : D.nearMatch.length < k := by
    rcases D.stockCase_cases with ⟨h', _⟩ | ⟨h', _, _⟩ | ⟨_, _, hlt⟩
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'
    · exact hlt
  by_cases hne : s₁ = s₂
  · left; rw [hne, sub_self, abs_zero]
  · simp only [parents, h, Finset.mem_sdiff, List.mem_toFinset] at h₁ h₂
    exact D.nearMatch_maximal hlt hne n₁ n₂ h₁.1.2 h₂.1.2 i

/-- **Identical case.** No foreground, `e = 0`, `B` is empty and the parents are the whole near
stock. -/
theorem identical_spec (h : D.stockCase = .identical) :
    D.foreground = [] ∧ D.eFactor = 0 ∧ D.parents = D.nearStock ∧ (∀ i, D.b i = 0) := by
  have hcut : D.cutPos = D.start := by
    rcases D.stockCase_cases with ⟨_, hcut⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
    · exact hcut
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'
  exact ⟨by simp only [foreground, h], by simp only [eFactor, h], by simp only [parents, h],
    D.identical_b_zero hcut⟩

/-- **Comparable case.** The foreground is `k` near pairs, each differing by a nonzero amount
of at least `η₀ b_i` in some row `i`, and `e = 2q`. -/
theorem comparable_spec (h : D.stockCase = .comparable) :
    D.start < D.cutPos ∧ D.foreground.length = k ∧ D.eFactor = 2 * q_stock k ∧
      ∀ p ∈ D.foreground, p.1 ∈ D.nearStock ∧ p.2 ∈ D.nearStock ∧
        ∃ i, 0 < |D.c i p.1 - D.c i p.2| ∧ eta0_stock k * D.b i ≤ |D.c i p.1 - D.c i p.2| := by
  rcases D.stockCase_cases with ⟨h', _⟩ | ⟨_, hcut, hlen⟩ | ⟨h', _, _⟩
  · rw [h] at h'; cases h'
  · refine ⟨hcut, by simp only [foreground, h]; exact hlen, by simp only [eFactor, h],
      fun p hp => ?_⟩
    simp only [foreground, h] at hp
    exact greedyMatch_ok D.NearOK k p hp
  · rw [h] at h'; cases h'

/-- **Fine case.** The foreground is the `k` far pairs, each differing by a nonzero amount of
at least `q b_i` in some row `i`, and `e = η₀`. -/
theorem fine_spec (h : D.stockCase = .fine) :
    D.start < D.cutPos ∧ D.foreground.length = k ∧ D.eFactor = eta0_stock k ∧
      ∀ p ∈ D.foreground,
        ∃ i, 0 < |D.c i p.1 - D.c i p.2| ∧ q_stock k * D.b i ≤ |D.c i p.1 - D.c i p.2| := by
  rcases D.stockCase_cases with ⟨h', _⟩ | ⟨h', _, _⟩ | ⟨_, hcut, _⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · refine ⟨hcut, by simp only [foreground, h]; exact D.farMatch_length hcut,
      by simp only [eFactor, h], fun p hp => ?_⟩
    simp only [foreground, h] at hp
    exact D.farMatch_spec hp

/-- The foreground is empty or has `k` pairs. -/
theorem foreground_length : D.foreground = [] ∨ D.foreground.length = k := by
  rcases D.stockCase_cases with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact Or.inl (D.identical_spec h).1
  · exact Or.inr (D.comparable_spec h).2.1
  · exact Or.inr (D.fine_spec h).2.1

/-- **The common stock.** In every case, the eligible parents are near slots disjoint from the
foreground, there are more than `N - 25k` of them, and any two differ by at most `e b_i` in
row `i`. The foreground consists of disjoint pairs. -/
theorem commonStock_spec :
    D.parents ⊆ D.nearStock ∧
      (∀ s ∈ endpoints D.foreground, s ∉ D.parents) ∧
      (endpoints D.foreground).Nodup ∧
      N_slots k - 25 * k < D.parents.card ∧
      (∀ s₁ ∈ D.parents, ∀ s₂ ∈ D.parents, ∀ i,
        |D.c i s₁ - D.c i s₂| ≤ D.eFactor * D.b i) ∧
      (D.foreground = [] ∨ D.foreground.length = k) :=
  ⟨D.parents_subset_near, fun _ hs => D.foreground_disjoint_parents hs, D.foreground_nodup,
    D.card_parents, fun _ h₁ _ h₂ i => D.parents_diam h₁ h₂ i, D.foreground_length⟩

end StockData

/-! ## Both weak signs -/

/-- **Both weak signs.** Take two slots whose columns each have a zero: their values `v₁, v₂`
are at most `F`, and some buyer values each at exactly `F`. Then the differences
`v₁ i - v₂ i` take both weak signs, so for any nonnegative row weights `w`, the range of the
weighted differences is at least the largest weighted absolute difference. -/
theorem both_weak_signs {k : ℕ} (H : (Finset.univ : Finset (Fin k)).Nonempty) {F : ℝ}
    (v₁ v₂ : Fin k → ℝ) (h₁ : ∀ i, v₁ i ≤ F) (h₂ : ∀ i, v₂ i ≤ F) (z₁ : ∃ i, v₁ i = F)
    (z₂ : ∃ i, v₂ i = F) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Finset.univ.sup' H (fun i => w i * |v₁ i - v₂ i|) ≤
      Finset.univ.sup' H (fun i => w i * (v₁ i - v₂ i)) -
        Finset.univ.inf' H (fun i => w i * (v₁ i - v₂ i)) := by
  obtain ⟨i₁, hi₁⟩ := z₁
  obtain ⟨i₂, hi₂⟩ := z₂
  have hmax : 0 ≤ Finset.univ.sup' H (fun i => w i * (v₁ i - v₂ i)) := by
    refine le_trans ?_ (Finset.le_sup' (fun i => w i * (v₁ i - v₂ i)) (Finset.mem_univ i₁))
    exact mul_nonneg (hw i₁) (by rw [hi₁]; linarith [h₂ i₁])
  have hmin : Finset.univ.inf' H (fun i => w i * (v₁ i - v₂ i)) ≤ 0 := by
    refine le_trans (Finset.inf'_le (fun i => w i * (v₁ i - v₂ i)) (Finset.mem_univ i₂)) ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hw i₂) (by rw [hi₂]; linarith [h₁ i₂])
  refine Finset.sup'_le H _ (fun i _ => ?_)
  have hup : w i * (v₁ i - v₂ i) ≤ Finset.univ.sup' H (fun i => w i * (v₁ i - v₂ i)) :=
    Finset.le_sup' (fun i => w i * (v₁ i - v₂ i)) (Finset.mem_univ i)
  have hlo : Finset.univ.inf' H (fun i => w i * (v₁ i - v₂ i)) ≤ w i * (v₁ i - v₂ i) :=
    Finset.inf'_le (fun i => w i * (v₁ i - v₂ i)) (Finset.mem_univ i)
  show w i * |v₁ i - v₂ i| ≤ _
  rw [← abs_of_nonneg (hw i), ← abs_mul]
  rcases abs_cases (w i * (v₁ i - v₂ i)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- **Both weak signs**, in terms of costs: if `c₁, c₂ ≥ 0` each have a zero, then for any
nonnegative row weights the range of `w_i (c₂ i - c₁ i) = w_i (v₁ i - v₂ i)` is at least
`max_i w_i |c₂ i - c₁ i|`. -/
theorem both_weak_signs_costs {k : ℕ} (H : (Finset.univ : Finset (Fin k)).Nonempty)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ i, 0 ≤ c₁ i) (h₂ : ∀ i, 0 ≤ c₂ i) (z₁ : ∃ i, c₁ i = 0)
    (z₂ : ∃ i, c₂ i = 0) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Finset.univ.sup' H (fun i => w i * |c₂ i - c₁ i|) ≤
      Finset.univ.sup' H (fun i => w i * (c₂ i - c₁ i)) -
        Finset.univ.inf' H (fun i => w i * (c₂ i - c₁ i)) := by
  have := both_weak_signs H (F := 0) (fun i => -c₁ i) (fun i => -c₂ i)
    (fun i => by simp [h₁ i]) (fun i => by simp [h₂ i])
    (by obtain ⟨i, hi⟩ := z₁; exact ⟨i, by simp [hi]⟩)
    (by obtain ⟨i, hi⟩ := z₂; exact ⟨i, by simp [hi]⟩) w hw
  simpa only [neg_sub_neg] using this

/-! ## Parking in layers

We park all `N = 1000k` slots in `1000` layers of one slot per label. The parking order lists
the first slots of the foreground pairs, then their second slots (two layers when the
foreground is present), then `10k` eligible parents (ten dedicated layers), then every other
slot, including `W_0` with `B` withheld. -/

/-- The first slots of the pairs, then their second slots. -/
def fgList {α : Type*} (fg : List (α × α)) : List α := fg.map Prod.fst ++ fg.map Prod.snd

theorem fgList_perm {α : Type*} (fg : List (α × α)) : (fgList fg).Perm (endpoints fg) := by
  induction fg with
  | nil => simp [fgList, endpoints]
  | cons p fg ih =>
    simp only [fgList, List.map_cons, List.cons_append, endpoints, List.flatMap_cons]
    refine List.Perm.cons _ ?_
    exact List.perm_middle.trans (List.Perm.cons _ ih)

theorem length_fgList {α : Type*} (fg : List (α × α)) : (fgList fg).length = 2 * fg.length := by
  simp only [fgList, List.length_append, List.length_map]; omega

/-- The parking order: foreground, then `d` parents, then every other slot. -/
def parkOrder {n : ℕ} (fg : List (Fin n × Fin n)) (P : Finset (Fin n)) (d : ℕ) : List (Fin n) :=
  fgList fg ++ (P.sort (· ≤ ·)).take d ++
    (List.finRange n).filter (fun s => s ∉ fgList fg ∧ s ∉ (P.sort (· ≤ ·)).take d)

theorem mem_parkOrder {n : ℕ} (fg : List (Fin n × Fin n)) (P : Finset (Fin n)) (d : ℕ)
    (s : Fin n) : s ∈ parkOrder fg P d := by
  unfold parkOrder
  by_cases h1 : s ∈ fgList fg
  · exact List.mem_append_left _ (List.mem_append_left _ h1)
  by_cases h2 : s ∈ (P.sort (· ≤ ·)).take d
  · exact List.mem_append_left _ (List.mem_append_right _ h2)
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange s, by simp [h1, h2]⟩)

theorem parkOrder_nodup {n : ℕ} {fg : List (Fin n × Fin n)} {P : Finset (Fin n)} (d : ℕ)
    (hfg : (endpoints fg).Nodup) (hdisj : ∀ s ∈ endpoints fg, s ∉ P) :
    (parkOrder fg P d).Nodup := by
  unfold parkOrder
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨(fgList_perm fg).nodup_iff.mpr hfg,
    (Finset.sort_nodup P _).sublist (List.take_sublist _ _), ?_⟩,
    (List.nodup_finRange n).filter _, ?_⟩
  · intro a ha b hb hab
    subst hab
    exact hdisj a ((fgList_perm fg).mem_iff.mp ha)
      ((Finset.mem_sort _).mp (List.mem_of_mem_take hb))
  · intro a ha b hb hab
    subst hab
    have := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at this
    rcases List.mem_append.mp ha with h | h
    · exact this.1 h
    · exact this.2 h

theorem length_parkOrder {n : ℕ} {fg : List (Fin n × Fin n)} {P : Finset (Fin n)} (d : ℕ)
    (hfg : (endpoints fg).Nodup) (hdisj : ∀ s ∈ endpoints fg, s ∉ P) :
    (parkOrder fg P d).length = n := by
  have h1 := (parkOrder_nodup d hfg hdisj).length_le_card
  rw [Fintype.card_fin] at h1
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (parkOrder fg P d).toFinset :=
    fun s _ => List.mem_toFinset.mpr (mem_parkOrder fg P d s)
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 := List.toFinset_card_le (parkOrder fg P d)
  omega

/-- The parking: label `r` of layer `ℓ` gets the slot at position `r + kℓ` of the parking
order. -/
def parking {k : ℕ} (fg : List (Fin (N_slots k) × Fin (N_slots k)))
    (P : Finset (Fin (N_slots k))) (hfg : (endpoints fg).Nodup)
    (hdisj : ∀ s ∈ endpoints fg, s ∉ P) : Fin 1000 × Fin k ≃ Fin (N_slots k) :=
  finProdFinEquiv.trans ((finCongr (length_parkOrder (10 * k) hfg hdisj).symm).trans
    (List.Nodup.getEquivOfForallMemList _ (parkOrder_nodup (10 * k) hfg hdisj)
      (mem_parkOrder fg P (10 * k))))

theorem parking_eq_getElem {k : ℕ} {fg : List (Fin (N_slots k) × Fin (N_slots k))}
    {P : Finset (Fin (N_slots k))} (hfg : (endpoints fg).Nodup)
    (hdisj : ∀ s ∈ endpoints fg, s ∉ P) (x : Fin 1000 × Fin k) (p : ℕ)
    (hp : x.2.val + k * x.1.val = p) (hlt : p < (parkOrder fg P (10 * k)).length) :
    parking fg P hfg hdisj x = (parkOrder fg P (10 * k))[p] := by
  subst hp; rfl

/-- **Foreground layers.** When the foreground has `k` pairs, layer `0` holds their first
slots and layer `1` their second slots, one pair per label. -/
theorem parking_foreground {k : ℕ} {fg : List (Fin (N_slots k) × Fin (N_slots k))}
    {P : Finset (Fin (N_slots k))} (hfg : (endpoints fg).Nodup)
    (hdisj : ∀ s ∈ endpoints fg, s ∉ P) (hlen : fg.length = k) (r : Fin k) :
    parking fg P hfg hdisj (0, r) = (fg[r.val]'(by omega)).1 ∧
      parking fg P hfg hdisj (1, r) = (fg[r.val]'(by omega)).2 := by
  have hL := length_parkOrder (10 * k) hfg hdisj
  have hN : N_slots k = 1000 * k := rfl
  have hr := r.isLt
  have hF := length_fgList fg
  constructor
  · rw [parking_eq_getElem hfg hdisj (0, r) r.val (by simp) (by omega)]
    unfold parkOrder
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left (by omega)]
    unfold fgList
    rw [List.getElem_append_left (by simp only [List.length_map]; omega), List.getElem_map]
  · rw [parking_eq_getElem hfg hdisj (1, r) (r.val + k) (by simp) (by omega)]
    unfold parkOrder
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left (by omega)]
    unfold fgList
    rw [List.getElem_append_right (by simp only [List.length_map]; omega), List.getElem_map]
    simp only [List.length_map, hlen, Nat.add_sub_cancel]

theorem getElem_mem_middle {α : Type*} (A T R : List α) (p : ℕ) (h₁ : A.length ≤ p)
    (h₂ : p < A.length + T.length) (h : p < (A ++ T ++ R).length) : (A ++ T ++ R)[p] ∈ T := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right h₁]
  exact List.getElem_mem _

/-- **Dedicated layers.** If `2 · |fg| = g k` and `P` has at least `10k` slots, then the ten
layers `g, …, g + 9` consist of slots of `P` only. -/
theorem parking_dedicated {k : ℕ} {fg : List (Fin (N_slots k) × Fin (N_slots k))}
    {P : Finset (Fin (N_slots k))} (hfg : (endpoints fg).Nodup)
    (hdisj : ∀ s ∈ endpoints fg, s ∉ P) (hP : 10 * k ≤ P.card) {g : ℕ}
    (hg : 2 * fg.length = g * k) (ℓ : Fin 1000) (r : Fin k) (hℓ₁ : g ≤ ℓ.val)
    (hℓ₂ : ℓ.val < g + 10) : parking fg P hfg hdisj (ℓ, r) ∈ P := by
  have hL := length_parkOrder (10 * k) hfg hdisj
  have hN : N_slots k = 1000 * k := rfl
  have hr := r.isLt
  have hF := length_fgList fg
  have hT : ((P.sort (· ≤ ·)).take (10 * k)).length = 10 * k := by
    rw [List.length_take, Finset.length_sort]; omega
  have h1 : k * g ≤ k * ℓ.val := Nat.mul_le_mul_left k hℓ₁
  have h2 : k * ℓ.val ≤ k * (g + 9) := Nat.mul_le_mul_left k (by omega)
  have h3 : k * (g + 9) = k * g + 9 * k := by ring
  have h4 : g * k = k * g := Nat.mul_comm g k
  have h5 : k * ℓ.val ≤ k * 999 := Nat.mul_le_mul_left k (by omega)
  have hlt : r.val + k * ℓ.val < (parkOrder fg P (10 * k)).length := by omega
  have hidx : (fgList fg).length ≤ r.val + k * ℓ.val ∧
      r.val + k * ℓ.val < (fgList fg).length + 10 * k := by
    rw [hF, hg, h4]
    rw [h3] at h2
    generalize k * ℓ.val = A at h1 h2 ⊢
    generalize k * g = G at h1 h2 ⊢
    omega
  rw [parking_eq_getElem hfg hdisj (ℓ, r) (r.val + k * ℓ.val) rfl hlt]
  have hm : (parkOrder fg P (10 * k))[r.val + k * ℓ.val] ∈ (P.sort (· ≤ ·)).take (10 * k) :=
    getElem_mem_middle (fgList fg) _ _ _ hidx.1 (by rw [hT]; exact hidx.2) hlt
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take hm)

theorem endpoints_map {α β : Type*} (f : α → β) (M : List (α × α)) :
    endpoints (M.map (fun p => (f p.1, f p.2))) = (endpoints M).map f := by
  induction M with
  | nil => rfl
  | cons p M ih => simp only [endpoints, List.map_cons, List.flatMap_cons] at ih ⊢; simp [ih]

namespace StockData

variable {k : ℕ} (D : StockData k)

/-- The foreground pairs among all `N` slots. -/
noncomputable def fgSlots : List (Fin (N_slots k) × Fin (N_slots k)) :=
  D.foreground.map (fun p => (otherToSlot p.1, otherToSlot p.2))

/-- The eligible parents among all `N` slots. -/
noncomputable def parentSlots : Finset (Fin (N_slots k)) :=
  D.parents.map ⟨otherToSlot, otherToSlot_injective⟩

/-- The number of foreground layers: two when the foreground is present. -/
noncomputable def fgLayers : ℕ := if D.foreground = [] then 0 else 2

theorem fgSlots_nodup : (endpoints D.fgSlots).Nodup := by
  rw [fgSlots, endpoints_map]
  exact D.foreground_nodup.map otherToSlot_injective

theorem fgSlots_disjoint : ∀ s ∈ endpoints D.fgSlots, s ∉ D.parentSlots := by
  intro s hs hP
  rw [fgSlots, endpoints_map, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  simp only [parentSlots, Finset.mem_map] at hP
  obtain ⟨u, hu, hut⟩ := hP
  have : u = t := otherToSlot_injective hut
  subst this
  exact D.foreground_disjoint_parents ht hu

/-- The parking of all `N` slots of the stage in `1000` layers of one slot per label. -/
noncomputable def layerParking : Fin 1000 × Fin k ≃ Fin (N_slots k) :=
  parking D.fgSlots D.parentSlots D.fgSlots_nodup D.fgSlots_disjoint

theorem fgLayers_mul : 2 * D.fgSlots.length = D.fgLayers * k := by
  unfold fgSlots fgLayers
  rcases D.foreground_length with h | h
  · simp [h]
  · have hne : D.foreground ≠ [] := by
      intro h0; rw [h0] at h; have := D.two_le; simp at h; omega
    rw [List.length_map, h, ite_eq_right_iff.mpr (fun h' => absurd h' hne)]

/-- **Parking.** The `N = 1000k` slots are parked in `1000` layers of one slot per label, such
that
* when the foreground is present, layers `0` and `1` hold its first and second slots, the pair
  of label `r` going to label `r`;
* the ten layers after the foreground layers consist of eligible parents only (reserved for
  payments, backups, the template and spare, withdrawals and intact parents for swaps);
* `W_0`, with `B` withheld, is parked in a later layer. -/
theorem layerParking_spec :
    (∀ (h : D.foreground.length = k) (r : Fin k),
      D.layerParking (0, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).1 ∧
        D.layerParking (1, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).2) ∧
      (∀ (ℓ : Fin 1000) (r : Fin k), D.fgLayers ≤ ℓ.val → ℓ.val < D.fgLayers + 10 →
        ∃ s ∈ D.parents, D.layerParking (ℓ, r) = otherToSlot s) ∧
      (∀ (ℓ : Fin 1000) (r : Fin k), ℓ.val < D.fgLayers + 10 →
        (D.layerParking (ℓ, r)).val ≠ 0) := by
  have hk := D.two_le
  have hP : 10 * k ≤ D.parentSlots.card := by
    simp only [parentSlots, Finset.card_map]
    have := D.card_parents
    have hN : N_slots k = 1000 * k := rfl
    omega
  have hfgl : ∀ (h : D.foreground.length = k) (r : Fin k),
      D.layerParking (0, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).1 ∧
        D.layerParking (1, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).2 := by
    intro h r
    have hlen : D.fgSlots.length = k := by rw [fgSlots, List.length_map, h]
    have := parking_foreground D.fgSlots_nodup D.fgSlots_disjoint (P := D.parentSlots) hlen r
    simp only [fgSlots, List.getElem_map] at this
    exact this
  have hded : ∀ (ℓ : Fin 1000) (r : Fin k), D.fgLayers ≤ ℓ.val → ℓ.val < D.fgLayers + 10 →
      ∃ s ∈ D.parents, D.layerParking (ℓ, r) = otherToSlot s := by
    intro ℓ r h₁ h₂
    have := parking_dedicated D.fgSlots_nodup D.fgSlots_disjoint hP D.fgLayers_mul
      ℓ r h₁ h₂
    simp only [parentSlots, Finset.mem_map] at this
    obtain ⟨s, hs, hs'⟩ := this
    exact ⟨s, hs, hs'.symm⟩
  refine ⟨hfgl, hded, fun ℓ r hℓ => ?_⟩
  by_cases h₁ : D.fgLayers ≤ ℓ.val
  · obtain ⟨s, _, hs⟩ := hded ℓ r h₁ hℓ
    rw [hs]; exact otherToSlot_val_ne_zero s
  · have hne : D.foreground ≠ [] := by
      intro h0; simp [fgLayers, h0] at h₁
    have hlen : D.foreground.length = k := D.foreground_length.resolve_left hne
    have h2 : D.fgLayers = 2 := by simp [fgLayers, hne]
    have hl2 : ℓ.val < 2 := by omega
    have hℓ' : ℓ = 0 ∨ ℓ = 1 := by
      rcases Nat.lt_or_ge ℓ.val 1 with h | h
      · left; exact Fin.ext (by rw [Fin.val_zero]; omega)
      · right; exact Fin.ext (by rw [Fin.val_one]; omega)
    rcases hℓ' with rfl | rfl
    · rw [(hfgl hlen r).1]; exact otherToSlot_val_ne_zero _
    · rw [(hfgl hlen r).2]; exact otherToSlot_val_ne_zero _

end StockData

end LeanAlmostCubic.Section4.Stock
