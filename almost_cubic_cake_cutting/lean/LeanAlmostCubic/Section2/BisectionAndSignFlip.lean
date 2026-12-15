import Mathlib

/-!
# Section 2.1, second half: median bisection, the `J` rounds, and the statistic `Q`

This file formalizes lines 149–185 of `good_docs/near_cubic.tex` (PDF p. 3).

* **Bisection at a weighted median** (lines 149–155). We sort the positive buyers by their
  half-value marks and cut at the first mark where the cumulative weight reaches half the
  total (`weightedMedian`). At least half the weight lies on each side of the cut
  (`weightedMedian_left`, `weightedMedian_right`), so each child keeps at most `3/4` of the
  parent's value summed over the buyers (`three_quarters_decay`). Along an ancestry of `J`
  bisections, the value therefore drops to `k (3/4)^J` (`ancestry_decay`).
* **Accuracy after `J` rounds** (lines 156–162). Each round moves a positive row by at most
  `ξ` and leaves preserved rows fixed, bisection inherits the fractions
  (`colorVal_inherit`), and the final arbitrary assignment of the remaining fractional cells
  moves a row by at most their value (`assignCells_change`). Hence every color is accurate to
  `η` in every positive row and to `ε` for buyers paired from the start
  (`rounding_accuracy`).
* **One statistic for all the disagreements** (lines 171–185). Refining the cells never
  decreases the `ℓ₁` disagreement of a pair (`l1_pair_le_of_refine`,
  `l1_gt_after_refinements`). The sign-flip loop (`signFlipLoop`) finds signs with
  `σ_ℓ ⟨Z, z_ℓ⟩ ≥ 1/(2m)` for every `ℓ` (`signFlipLoop_good`), and the step function
  `Q = Z/u` (`stepQ`) satisfies `|Q| ≤ 1` and `|q_i - q_j| ≥ ξ/(2mu)` for every designated
  pair (`stepQ_display`).

The algorithmic definitions (`weightedMedian`, `signFlipLoop`, `stepQ`) are stated over any
linearly ordered field and use only field operations, `|·|` and comparisons, so they are
computable (for instance over `ℚ`, see the `#guard` checks). The theorems are stated over `ℝ`.
-/

open Finset

namespace LeanAlmostCubic.Section2

/-! ## Bisection at a weighted median (lines 149–155) -/

section MedianDefs

variable {α : Type*} [Field α] [LinearOrder α]

/-- Scan the indices of a list in order, adding their weights to the running total `acc`, and
return the first index at which the running total reaches `half`. -/
def firstReach {p : ℕ} (w : Fin p → α) (half : α) : List (Fin p) → α → Option (Fin p)
  | [], _ => none
  | i :: L, acc => if half ≤ acc + w i then some i else firstReach w half L (acc + w i)

/-- The indices `Fin p`, sorted by nondecreasing mark. -/
def sortByMark {p : ℕ} (mark : Fin p → α) : List (Fin p) :=
  (List.finRange p).mergeSort (fun i j => decide (mark i ≤ mark j))

/-- A weighted median of the marks. We sort the indices by nondecreasing mark and return the
first index at which the cumulative weight reaches half the total weight `∑ i, w i`. The
fallback `0` is never used when the total weight is positive. -/
def weightedMedian {p : ℕ} [NeZero p] (mark w : Fin p → α) : Fin p :=
  (firstReach w ((∑ i, w i) / 2) (sortByMark mark) 0).getD 0

end MedianDefs

#guard weightedMedian (![3, 1, 2] : Fin 3 → ℚ) ![1, 1, 1] = 2
#guard weightedMedian (![3, 1, 2] : Fin 3 → ℚ) ![5, 1, 1] = 0

/-- The scan returns an index `i₀` that splits the list as `A ++ i₀ :: B`, where the running
total reaches `half` at `i₀` and has not reached it before. -/
theorem firstReach_spec {p : ℕ} (w : Fin p → ℝ) (half : ℝ) :
    ∀ (L : List (Fin p)) (acc : ℝ) (i₀ : Fin p), firstReach w half L acc = some i₀ →
      ∃ A B : List (Fin p), L = A ++ i₀ :: B ∧ half ≤ acc + (A.map w).sum + w i₀ ∧
        (A = [] ∨ acc + (A.map w).sum < half)
  | [], _, _, h => by simp [firstReach] at h
  | i :: L, acc, i₀, h => by
    unfold firstReach at h
    split_ifs at h with hle
    · obtain rfl := Option.some.inj h
      exact ⟨[], L, rfl, by simpa using hle, Or.inl rfl⟩
    · obtain ⟨A, B, hL, h1, h2⟩ := firstReach_spec w half L (acc + w i) i₀ h
      refine ⟨i :: A, B, by simp [hL], ?_, Or.inr ?_⟩
      · simp only [List.map_cons, List.sum_cons]; linarith
      · simp only [List.map_cons, List.sum_cons]
        rcases h2 with rfl | h2
        · simp only [List.map_nil, List.sum_nil, add_zero]; linarith [not_le.mp hle]
        · linarith

/-- If the running total starts below `half` and the whole list brings it to `half`, the scan
returns an index. -/
theorem firstReach_isSome {p : ℕ} (w : Fin p → ℝ) (half : ℝ) :
    ∀ (L : List (Fin p)) (acc : ℝ), acc < half → half ≤ acc + (L.map w).sum →
      (firstReach w half L acc).isSome
  | [], acc, h1, h2 => by simp at h2; linarith
  | i :: L, acc, h1, h2 => by
    unfold firstReach
    split_ifs with hle
    · rfl
    · simp only [List.map_cons, List.sum_cons] at h2
      exact firstReach_isSome w half L (acc + w i) (by linarith [not_le.mp hle]) (by linarith)

theorem sortByMark_perm {p : ℕ} (mark : Fin p → ℝ) :
    (sortByMark mark).Perm (List.finRange p) :=
  List.mergeSort_perm _ _

theorem sortByMark_nodup {p : ℕ} (mark : Fin p → ℝ) : (sortByMark mark).Nodup :=
  (sortByMark_perm mark).nodup_iff.mpr (List.nodup_finRange p)

theorem sortByMark_pairwise {p : ℕ} (mark : Fin p → ℝ) :
    (sortByMark mark).Pairwise (fun i j => mark i ≤ mark j) := by
  have h := List.pairwise_mergeSort (le := fun i j : Fin p => decide (mark i ≤ mark j))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total (mark a) (mark b))
    (List.finRange p)
  exact h.imp (fun h => by simpa using h)

theorem sortByMark_sum {p : ℕ} (mark w : Fin p → ℝ) :
    ((sortByMark mark).map w).sum = ∑ i, w i := by
  rw [((sortByMark_perm mark).map w).sum_eq, Fin.sum_univ_def]

/-- The weight of a duplicate-free list of indices is at most the weight of any finset that
contains them, when the weights are nonnegative. -/
theorem list_sum_le_finset_sum {p : ℕ} (w : Fin p → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : List (Fin p)) (hL : L.Nodup) (s : Finset (Fin p)) (hs : ∀ i ∈ L, i ∈ s) :
    (L.map w).sum ≤ ∑ i ∈ s, w i := by
  rw [← List.sum_toFinset w hL]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => hs i (List.mem_toFinset.mp hi))
    (fun i _ _ => hw i)

/-- The weighted median splits the sorted list as `A ++ i₀ :: B`, where `A` weighs at most
half the total and `A` together with `i₀` weighs at least half. -/
theorem weightedMedian_split {p : ℕ} [NeZero p] (mark w : Fin p → ℝ) (hW : 0 < ∑ i, w i) :
    ∃ A B : List (Fin p), sortByMark mark = A ++ weightedMedian mark w :: B ∧
      (∑ i, w i) / 2 ≤ (A.map w).sum + w (weightedMedian mark w) ∧
      (A.map w).sum ≤ (∑ i, w i) / 2 := by
  have hsome := firstReach_isSome w ((∑ i, w i) / 2) (sortByMark mark) 0 (by linarith)
    (by rw [sortByMark_sum]; linarith)
  obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp hsome
  have hmed : weightedMedian mark w = i₀ := by
    unfold weightedMedian; rw [hi₀]; rfl
  obtain ⟨A, B, hL, h1, h2⟩ := firstReach_spec w _ _ 0 i₀ hi₀
  rw [hmed]
  refine ⟨A, B, hL, by linarith, ?_⟩
  rcases h2 with rfl | h2
  · simp only [List.map_nil, List.sum_nil]; linarith
  · linarith

/-- At least half the weight has its mark at or before the weighted median. -/
theorem weightedMedian_left {p : ℕ} [NeZero p] (mark w : Fin p → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) :
    (∑ i, w i) / 2 ≤
      ∑ i ∈ univ.filter (fun i => mark i ≤ mark (weightedMedian mark w)), w i := by
  obtain ⟨A, B, hL, h1, -⟩ := weightedMedian_split mark w hW
  set i₀ := weightedMedian mark w
  have hnd := sortByMark_nodup mark
  have hpw := sortByMark_pairwise mark
  rw [hL] at hnd hpw
  have hsub : (A ++ [i₀]).Sublist (A ++ i₀ :: B) :=
    (List.Sublist.cons_cons i₀ (List.nil_sublist B)).append_left A
  have h := list_sum_le_finset_sum w hw (A ++ [i₀]) (hnd.sublist hsub)
    (univ.filter (fun i => mark i ≤ mark i₀)) ?_
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    linarith
  · intro i hi
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.pairwise_append.mp hpw).2.2 i hi i₀ (by simp)
    · rw [List.mem_singleton.mp hi]

/-- At least half the weight has its mark at or after the weighted median. -/
theorem weightedMedian_right {p : ℕ} [NeZero p] (mark w : Fin p → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) :
    (∑ i, w i) / 2 ≤
      ∑ i ∈ univ.filter (fun i => mark (weightedMedian mark w) ≤ mark i), w i := by
  obtain ⟨A, B, hL, -, h2⟩ := weightedMedian_split mark w hW
  set i₀ := weightedMedian mark w
  have hnd := sortByMark_nodup mark
  have hpw := sortByMark_pairwise mark
  have hsum := sortByMark_sum mark w
  rw [hL] at hnd hpw hsum
  have h := list_sum_le_finset_sum w hw (i₀ :: B) (List.Nodup.of_append_right hnd)
    (univ.filter (fun i => mark i₀ ≤ mark i)) ?_
  · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum h
    linarith
  · intro i hi
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases List.mem_cons.mp hi with hi | hi
    · rw [hi]
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 i hi

/-- If at least half the weight lies in `S`, and a child keeps at most half of every buyer's
value in `S`, then the child keeps at most `3/4` of the total weight. -/
theorem sum_le_three_quarters {p : ℕ} (w v : Fin p → ℝ) (S : Finset (Fin p))
    (hv : ∀ i, v i ≤ w i) (hS : (∑ i, w i) / 2 ≤ ∑ i ∈ S, w i)
    (hhalf : ∀ i ∈ S, v i ≤ w i / 2) : ∑ i, v i ≤ 3 / 4 * ∑ i, w i := by
  have h1 : ∑ i ∈ S, v i ≤ (∑ i ∈ S, w i) / 2 := by rw [sum_div]; exact sum_le_sum hhalf
  have h2 : ∑ i ∈ univ \ S, v i ≤ ∑ i ∈ univ \ S, w i := sum_le_sum (fun i _ => hv i)
  have e1 := sum_sdiff (subset_univ S) (f := v)
  have e2 := sum_sdiff (subset_univ S) (f := w)
  linarith

/-- **Three-quarters decay.** Split a cell at the weighted median `x⋆` of the half-value marks.
A buyer whose mark is at or after `x⋆` values the left child at most half as much as the
cell, and a buyer whose mark is at or before `x⋆` values the right child at most half as much.
Then each child keeps at most `3/4` of the cell's value summed over the buyers. -/
theorem three_quarters_decay {p : ℕ} [NeZero p] (mark w vL vR : Fin p → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hv : ∀ i, 0 ≤ vL i ∧ 0 ≤ vR i ∧ vL i + vR i = w i)
    (hL : ∀ i, mark (weightedMedian mark w) ≤ mark i → vL i ≤ w i / 2)
    (hR : ∀ i, mark i ≤ mark (weightedMedian mark w) → vR i ≤ w i / 2) :
    ∑ i, vL i ≤ (3 / 4 : ℝ) * ∑ i, w i ∧ ∑ i, vR i ≤ (3 / 4 : ℝ) * ∑ i, w i := by
  have hvL : ∀ i, vL i ≤ w i := fun i => by obtain ⟨-, h2, h3⟩ := hv i; linarith
  have hvR : ∀ i, vR i ≤ w i := fun i => by obtain ⟨h1, -, h3⟩ := hv i; linarith
  exact ⟨sum_le_three_quarters w vL _ hvL (weightedMedian_right mark w hw hW)
      (fun i hi => hL i (mem_filter.mp hi).2),
    sum_le_three_quarters w vR _ hvR (weightedMedian_left mark w hw hW)
      (fun i hi => hR i (mem_filter.mp hi).2)⟩

/-- `child` is the vector of buyer values of one child of a cell with buyer values `w`, when
the cell is bisected at the weighted median of the half-value marks `mark`. The other child
is `sibling`. -/
def IsMedianChild {p : ℕ} [NeZero p] (mark w child : Fin p → ℝ) : Prop :=
  ∃ sibling : Fin p → ℝ, (∀ i, 0 ≤ child i ∧ 0 ≤ sibling i ∧ child i + sibling i = w i) ∧
    ((∀ i, mark (weightedMedian mark w) ≤ mark i → child i ≤ w i / 2) ∨
      (∀ i, mark i ≤ mark (weightedMedian mark w) → child i ≤ w i / 2))

/-- A child of a median bisection keeps at most `3/4` of the summed value. This also covers a
cell of zero mass, whose children have zero mass. -/
theorem IsMedianChild.sum_le {p : ℕ} [NeZero p] {mark w child : Fin p → ℝ}
    (h : IsMedianChild mark w child) : ∑ i, child i ≤ (3 / 4 : ℝ) * ∑ i, w i := by
  obtain ⟨sib, hv, hhalf⟩ := h
  have hw : ∀ i, 0 ≤ w i := fun i => by obtain ⟨h1, h2, h3⟩ := hv i; linarith
  have hle : ∀ i, child i ≤ w i := fun i => by obtain ⟨-, h2, h3⟩ := hv i; linarith
  rcases (sum_nonneg (fun i (_ : i ∈ univ) => hw i)).eq_or_lt with h0 | hpos
  · have : ∑ i, child i ≤ ∑ i, w i := sum_le_sum (fun i _ => hle i)
    linarith
  · rcases hhalf with hh | hh
    · exact sum_le_three_quarters w child _ hle (weightedMedian_right mark w hw hpos)
        (fun i hi => hh i (mem_filter.mp hi).2)
    · exact sum_le_three_quarters w child _ hle (weightedMedian_left mark w hw hpos)
        (fun i hi => hh i (mem_filter.mp hi).2)

/-- **Ancestry decay.** After `J` median bisections along a root-to-leaf ancestry, starting
from a cell whose summed value is at most `k`, the leaf has summed value at most
`k (3/4)^J`. -/
theorem ancestry_decay {p : ℕ} [NeZero p] (k J : ℕ) (mark cell : ℕ → Fin p → ℝ)
    (hstep : ∀ g < J, IsMedianChild (mark g) (cell g) (cell (g + 1)))
    (hroot : ∑ i, cell 0 i ≤ (k : ℝ)) :
    ∑ i, cell J i ≤ (k : ℝ) * (3 / 4 : ℝ) ^ J := by
  have key : ∀ g ≤ J, ∑ i, cell g i ≤ (k : ℝ) * (3 / 4 : ℝ) ^ g := by
    intro g hg
    induction g with
    | zero => simpa using hroot
    | succ g ih =>
      have h1 := (hstep g (by omega)).sum_le
      have h2 := ih (by omega)
      rw [pow_succ]
      linarith
  exact key J le_rfl

/-! ## Accuracy after `J` rounds (lines 156–162) -/

section Rounding

variable {ι κ : Type*} [Fintype κ] {C : ℕ}

/-- The value in row `i` of color `d`, when each cell `c` gives the fraction `frac c d` of
itself to color `d`. -/
def fracColorVal (frac : κ → Fin C → ℝ) (cellVal : ι → κ → ℝ) (i : ι) (d : Fin C) : ℝ :=
  ∑ c, frac c d * cellVal i c

/-- The fractions after each remaining fractional cell `c ∈ rem` is assigned entirely to the
single color `assign c`. -/
def assignCells [DecidableEq κ] (frac : κ → Fin C → ℝ) (rem : Finset κ) (assign : κ → Fin C)
    (c : κ) (d : Fin C) : ℝ :=
  if c ∈ rem then (if d = assign c then 1 else 0) else frac c d

/-- **Bisection inherits the fractions.** When every cell is refined into subcells that
inherit its fractions, no color changes its value in any row. -/
theorem colorVal_inherit {κ' : Type*} [Fintype κ'] [DecidableEq κ] (parent : κ' → κ)
    (frac : κ → Fin C → ℝ) (cellVal : ι → κ → ℝ) (cellVal' : ι → κ' → ℝ)
    (hsplit : ∀ i c,
      cellVal i c = ∑ c' ∈ univ.filter (fun c' => parent c' = c), cellVal' i c') :
    fracColorVal (fun c' => frac (parent c')) cellVal' = fracColorVal frac cellVal := by
  funext i d
  unfold fracColorVal
  simp_rw [hsplit, mul_sum]
  rw [← sum_fiberwise univ parent (fun c' => frac (parent c') d * cellVal' i c')]
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' hc' => ?_
  rw [(mem_filter.mp hc').2]

/-- Assigning each remaining fractional cell to a single color changes the value of each
color in row `i` by at most the value of the remaining cells in row `i`. -/
theorem assignCells_change [DecidableEq κ] (frac : κ → Fin C → ℝ) (cellVal : ι → κ → ℝ)
    (hfrac : ∀ c d, 0 ≤ frac c d) (hfrac_sum : ∀ c, ∑ d, frac c d = 1)
    (hcell : ∀ i c, 0 ≤ cellVal i c) (rem : Finset κ) (assign : κ → Fin C) (i : ι)
    (d : Fin C) :
    |fracColorVal (assignCells frac rem assign) cellVal i d - fracColorVal frac cellVal i d| ≤
      ∑ c ∈ rem, cellVal i c := by
  have hle1 : ∀ c d, frac c d ≤ 1 := fun c d => by
    rw [← hfrac_sum c]; exact single_le_sum (fun d _ => hfrac c d) (mem_univ d)
  have heq : fracColorVal (assignCells frac rem assign) cellVal i d - fracColorVal frac cellVal i d
      = ∑ c ∈ rem, (assignCells frac rem assign c d - frac c d) * cellVal i c := by
    unfold fracColorVal
    rw [← sum_sub_distrib, ← sum_subset (subset_univ rem)]
    · exact sum_congr rfl fun c _ => by ring
    · intro c _ hc; simp [assignCells, hc]
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  rw [abs_mul, abs_of_nonneg (hcell i c)]
  have h1 : |assignCells frac rem assign c d - frac c d| ≤ 1 := by
    rw [abs_le]
    simp only [assignCells, hc, ite_true]
    have := hfrac c d
    have := hle1 c d
    split_ifs <;> constructor <;> linarith
  calc |assignCells frac rem assign c d - frac c d| * cellVal i c ≤ 1 * cellVal i c :=
        mul_le_mul_of_nonneg_right h1 (hcell i c)
    _ = cellVal i c := one_mul _

/-- Steps of size at most `ξ` add up to at most `J ξ` over `J` rounds. -/
theorem abs_sub_le_of_steps (f : ℕ → ℝ) (J : ℕ) (xi : ℝ)
    (h : ∀ r < J, |f (r + 1) - f r| ≤ xi) : |f J - f 0| ≤ J * xi := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h J (by omega)
    calc |f (J + 1) - f 0| = |(f (J + 1) - f J) + (f J - f 0)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |f (J + 1) - f J| + |f J - f 0| := abs_add_le _ _
      _ ≤ xi + J * xi := add_le_add h2 h1
      _ = ((J + 1 : ℕ) : ℝ) * xi := by push_cast; ring

/-- A buyer paired from round `0` stays paired, so she is preserved in every round, and her
color values never change. -/
theorem paired_preserved (J : ℕ) (val : ℕ → ι → Fin C → ℝ) (pres paired : ℕ → ι → Prop)
    (hpres : ∀ r < J, ∀ i, pres r i → ∀ d, val (r + 1) i d = val r i d)
    (hpaired : ∀ r < J, ∀ i, paired r i → pres r i ∧ paired (r + 1) i)
    (i : ι) (h0 : paired 0 i) (d : Fin C) : val J i d = val 0 i d := by
  have key : ∀ r ≤ J, paired r i ∧ val r i d = val 0 i d := by
    intro r hr
    induction r with
    | zero => exact ⟨h0, rfl⟩
    | succ r ih =>
      obtain ⟨hp, hv⟩ := ih (by omega)
      obtain ⟨hpr, hp'⟩ := hpaired r (by omega) i hp
      exact ⟨hp', by rw [hpres r (by omega) i hpr d, hv]⟩
  exact (key J le_rfl).2

/-- **Accuracy after `J` rounds.**

We run `J` rounds. `val r i d` is the value of color `d` in row `i` at the start of round `r`
(bisection inherits the fractions, see `colorVal_inherit`, so it does not move these values).
In each round, every positive row (`i ∈ P`) moves by at most `ξ`, and every preserved row
does not move. The preserved rows include every buyer paired at or before round `r`, and a
paired buyer stays paired. After round `J`, the remaining fractional cells `rem` number at
most `M_cells`, and each is worth at most `k (3/4)^J` summed over the positive buyers (see
`ancestry_decay`). We assign each of them to an arbitrary single color.

If `J ξ ≤ η/2`, `M_cells k (3/4)^J ≤ ε/2` and `ε ≤ η`, then every color is accurate to `η` in
every positive row, and to `ε` for every positive buyer paired from round `0`. -/
theorem rounding_accuracy [DecidableEq κ] (J M_cells k : ℕ) (xi eta eps : ℝ) (P : Finset ι)
    (val : ℕ → ι → Fin C → ℝ) (pres paired : ℕ → ι → Prop)
    (hmove : ∀ r < J, ∀ i ∈ P, ∀ d, |val (r + 1) i d - val r i d| ≤ xi)
    (hpres : ∀ r < J, ∀ i, pres r i → ∀ d, val (r + 1) i d = val r i d)
    (hpaired : ∀ r < J, ∀ i, paired r i → pres r i ∧ paired (r + 1) i)
    (frac : κ → Fin C → ℝ) (cellVal : ι → κ → ℝ)
    (hfrac : ∀ c d, 0 ≤ frac c d) (hfrac_sum : ∀ c, ∑ d, frac c d = 1)
    (hcell : ∀ i c, 0 ≤ cellVal i c)
    (hvalJ : ∀ i d, val J i d = fracColorVal frac cellVal i d)
    (rem : Finset κ) (hrem : rem.card ≤ M_cells)
    (hsmall : ∀ c ∈ rem, ∑ i ∈ P, cellVal i c ≤ (k : ℝ) * (3 / 4 : ℝ) ^ J)
    (assign : κ → Fin C)
    (hJ : (J : ℝ) * xi ≤ eta / 2)
    (hM : (M_cells : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J ≤ eps / 2) (heps : eps ≤ eta) :
    (∀ i ∈ P, ∀ d,
      |fracColorVal (assignCells frac rem assign) cellVal i d - val 0 i d| ≤ eta) ∧
    (∀ i ∈ P, paired 0 i → ∀ d,
      |fracColorVal (assignCells frac rem assign) cellVal i d - val 0 i d| ≤ eps) := by
  have hfinal : ∀ i ∈ P, ∀ d,
      |fracColorVal (assignCells frac rem assign) cellVal i d - val J i d| ≤ eps / 2 := by
    intro i hi d
    rw [hvalJ]
    refine (assignCells_change frac cellVal hfrac hfrac_sum hcell rem assign i d).trans ?_
    calc ∑ c ∈ rem, cellVal i c ≤ ∑ c ∈ rem, (k : ℝ) * (3 / 4 : ℝ) ^ J := by
          refine sum_le_sum fun c hc => ?_
          exact (single_le_sum (fun i' _ => hcell i' c) hi).trans (hsmall c hc)
      _ = (rem.card : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ J) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M_cells : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ J) := by gcongr
      _ = (M_cells : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J := by ring
      _ ≤ eps / 2 := hM
  have heps0 : 0 ≤ eps := by
    have : 0 ≤ (M_cells : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J := by positivity
    linarith
  refine ⟨fun i hi d => ?_, fun i hi h0 d => ?_⟩
  · have hJmove := abs_sub_le_of_steps (fun r => val r i d) J xi
      (fun r hr => hmove r hr i hi d)
    calc |fracColorVal (assignCells frac rem assign) cellVal i d - val 0 i d|
        = |(fracColorVal (assignCells frac rem assign) cellVal i d - val J i d) +
            (val J i d - val 0 i d)| := by rw [sub_add_sub_cancel]
      _ ≤ |fracColorVal (assignCells frac rem assign) cellVal i d - val J i d| +
            |val J i d - val 0 i d| := abs_add_le _ _
      _ ≤ eps / 2 + J * xi := add_le_add (hfinal i hi d) hJmove
      _ ≤ eta := by linarith
  · rw [← paired_preserved J val pres paired hpres hpaired i h0 d]
    linarith [hfinal i hi d]

end Rounding

/-! ## Refinement never decreases an `ℓ₁` disagreement (lines 171–174) -/

section Refinement

/-- Refining the cells (each old cell `c` is the union of the new cells `c'` with
`parent c' = c`) cannot decrease the `ℓ₁` distance between two value vectors. -/
theorem l1_le_of_refine {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (parent : κ' → κ) (a b : κ → ℝ) (a' b' : κ' → ℝ)
    (ha : ∀ c, a c = ∑ c' ∈ univ.filter (fun c' => parent c' = c), a' c')
    (hb : ∀ c, b c = ∑ c' ∈ univ.filter (fun c' => parent c' = c), b' c') :
    ∑ c, |a c - b c| ≤ ∑ c', |a' c' - b' c'| := by
  calc ∑ c, |a c - b c|
      = ∑ c, |∑ c' ∈ univ.filter (fun c' => parent c' = c), (a' c' - b' c')| := by
        refine sum_congr rfl fun c _ => ?_
        rw [ha, hb, sum_sub_distrib]
    _ ≤ ∑ c, ∑ c' ∈ univ.filter (fun c' => parent c' = c), |a' c' - b' c'| :=
        sum_le_sum fun c _ => abs_sum_le_sum_abs _ _
    _ = ∑ c', |a' c' - b' c'| := sum_fiberwise univ parent _

/-- **Refinement monotonicity.** For every pair of buyers `(i, j)`, refining the cells cannot
decrease the `ℓ₁` difference of their values on the cells. -/
theorem l1_pair_le_of_refine {ι κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (parent : κ' → κ) (valOld : ι → κ → ℝ) (valNew : ι → κ' → ℝ)
    (hval : ∀ i c,
      valOld i c = ∑ c' ∈ univ.filter (fun c' => parent c' = c), valNew i c')
    (i j : ι) :
    ∑ c, |valOld i c - valOld j c| ≤ ∑ c', |valNew i c' - valNew j c'| :=
  l1_le_of_refine parent (valOld i) (valOld j) (valNew i) (valNew j) (hval i) (hval j)

/-- When the pair `(i, j)` was formed, its `ℓ₁` difference on the free cells exceeded `ξ`.
Then its `ℓ₁` difference on all the current cells exceeds `ξ` forever after, through all the
bisections and restarts, since these only refine the cells. -/
theorem l1_gt_after_refinements {ι : Type*} {κ : ℕ → Type*} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] (parent : ∀ g, κ (g + 1) → κ g) (val : ∀ g, ι → κ g → ℝ)
    (hval : ∀ g i c,
      val g i c = ∑ c' ∈ univ.filter (fun c' => parent g c' = c), val (g + 1) i c')
    (xi : ℝ) (i j : ι) (free : Finset (κ 0))
    (hfree : xi < ∑ c ∈ free, |val 0 i c - val 0 j c|) :
    ∀ g, xi < ∑ c, |val g i c - val g j c| := by
  intro g
  induction g with
  | zero =>
    exact hfree.trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))
  | succ g ih =>
    exact ih.trans_le (l1_pair_le_of_refine (parent g) (val g) (val (g + 1)) (hval g) i j)

end Refinement

/-! ## One statistic for all the disagreements (lines 175–185) -/

section SignFlipDefs

variable {α : Type*} [Field α] [LinearOrder α]

/-- `Z = ∑_ℓ σ_ℓ z_ℓ`, where `true` stands for the sign `+1` and `false` for `-1`. -/
def Z_vec {u m : ℕ} (z : Fin u → Fin m → α) (σ : Fin u → Bool) (c : Fin m) : α :=
  ∑ ℓ, (if σ ℓ then 1 else -1) * z ℓ c

/-- The first `ℓ` with `σ_ℓ ⟨Z, z_ℓ⟩ < 1/(2m)`, if any. -/
def firstBad {u m : ℕ} (z : Fin u → Fin m → α) (σ : Fin u → Bool) : Option (Fin u) :=
  (List.finRange u).find? fun ℓ =>
    decide ((if σ ℓ then 1 else -1) * (∑ c, Z_vec z σ c * z ℓ c) < 1 / (2 * (m : α)))

/-- Flip the first bad sign, as long as one exists and the fuel lasts. -/
def signFlipAux {u m : ℕ} (z : Fin u → Fin m → α) : ℕ → (Fin u → Bool) → (Fin u → Bool)
  | 0, σ => σ
  | fuel + 1, σ =>
    match firstBad z σ with
    | none => σ
    | some ℓ => signFlipAux z fuel (Function.update σ ℓ (!σ ℓ))

/-- The sign-flip loop, started from all signs `+1` with fuel `m u² + 1`. -/
def signFlipLoop {u m : ℕ} (z : Fin u → Fin m → α) : Fin u → Bool :=
  signFlipAux z (m * u * u + 1) (fun _ => true)

/-- The normalized vectors `z_ℓ = d_ℓ / ‖d_ℓ‖₁`. -/
def normalizeL1 {u m : ℕ} (d : Fin u → Fin m → α) (ℓ : Fin u) (c : Fin m) : α :=
  d ℓ c / ∑ c', |d ℓ c'|

/-- The step function `Q = Z/u` on the cells, built from the difference vectors `d_ℓ` of the
designated pairs. -/
def stepQ {u m : ℕ} (d : Fin u → Fin m → α) (c : Fin m) : α :=
  Z_vec (normalizeL1 d) (signFlipLoop (normalizeL1 d)) c / u

/-- The score `q = ∫ Q dv = ∑_c Q(c) v(c)` of a buyer with values `v` on the cells. -/
def qScore {m : ℕ} (Q v : Fin m → α) : α := ∑ c, Q c * v c

end SignFlipDefs

#guard signFlipLoop (![![1/2, -1/2], ![-1/2, 1/2]] : Fin 2 → Fin 2 → ℚ) = ![false, true]

/-- **Cauchy–Schwarz.** A vector with `ℓ₁` norm `1` on `m` cells has squared `ℓ₂` norm at
least `1/m`. -/
theorem sum_sq_ge_inv {u m : ℕ} (z : Fin u → Fin m → ℝ) (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1)
    (ℓ : Fin u) : (1 : ℝ) / (m : ℝ) ≤ ∑ c, (z ℓ c) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := fun c => |z ℓ c|)
  simp only [hz ℓ, sq_abs, card_univ, Fintype.card_fin, one_pow] at hcs
  have hm : (0 : ℝ) < m := by
    by_contra h
    have h0 : (m : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg m)
    rw [h0, zero_mul] at hcs
    linarith
  rw [div_le_iff₀ hm]
  linarith

theorem abs_Z_vec_le {u m : ℕ} (z : Fin u → Fin m → ℝ) (σ : Fin u → Bool) (c : Fin m) :
    |Z_vec z σ c| ≤ ∑ ℓ, |z ℓ c| := by
  unfold Z_vec
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun ℓ _ => ?_))
  rw [abs_mul]
  split_ifs <;> simp

/-- The squared norm of `Z` is at most `u²`. Indeed, `∑_c Z_c² ≤ (∑_c |Z_c|)²` and
`∑_c |Z_c| ≤ ∑_ℓ ∑_c |z_ℓ(c)| = u`. -/
theorem sum_sq_Z_vec_le {u m : ℕ} (z : Fin u → Fin m → ℝ) (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1)
    (σ : Fin u → Bool) : ∑ c, (Z_vec z σ c) ^ 2 ≤ (u : ℝ) ^ 2 := by
  set S := ∑ c, |Z_vec z σ c| with hS_def
  have hS : S ≤ u := by
    calc S ≤ ∑ c, ∑ ℓ, |z ℓ c| := sum_le_sum fun c _ => abs_Z_vec_le z σ c
      _ = ∑ ℓ, ∑ c, |z ℓ c| := sum_comm
      _ = u := by simp [hz]
  have hS0 : 0 ≤ S := sum_nonneg fun c _ => abs_nonneg _
  calc ∑ c, (Z_vec z σ c) ^ 2 ≤ ∑ c, |Z_vec z σ c| * S := by
        refine sum_le_sum fun c _ => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left
          (single_le_sum (fun c _ => abs_nonneg (Z_vec z σ c)) (mem_univ c)) (abs_nonneg _)
    _ = S ^ 2 := by rw [← sum_mul, sq]
    _ ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ hS0 hS 2

/-- Flipping the sign of `ℓ₀` subtracts `2 σ_{ℓ₀} z_{ℓ₀}` from `Z`. -/
theorem Z_vec_update {u m : ℕ} (z : Fin u → Fin m → ℝ) (σ : Fin u → Bool) (ℓ₀ : Fin u)
    (c : Fin m) :
    Z_vec z (Function.update σ ℓ₀ (!σ ℓ₀)) c =
      Z_vec z σ c - 2 * (if σ ℓ₀ then 1 else -1) * z ℓ₀ c := by
  unfold Z_vec
  rw [← add_sum_erase _ _ (mem_univ ℓ₀), ← add_sum_erase _ _ (mem_univ ℓ₀),
    Function.update_self]
  have : ∑ x ∈ univ.erase ℓ₀, (if Function.update σ ℓ₀ (!σ ℓ₀) x then (1 : ℝ) else -1) * z x c
      = ∑ x ∈ univ.erase ℓ₀, (if σ x then (1 : ℝ) else -1) * z x c :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [this]
  cases σ ℓ₀ <;> simp <;> ring

/-- **Single-flip gain.** If `σ_{ℓ₀} ⟨Z, z_{ℓ₀}⟩ < 1/(2m)`, flipping the sign of `ℓ₀`
increases `‖Z‖₂²` by more than `2/m`, because `‖z_{ℓ₀}‖₂² ≥ 1/m`. -/
theorem flip_gain {u m : ℕ} (z : Fin u → Fin m → ℝ) (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1)
    (σ : Fin u → Bool) (ℓ₀ : Fin u)
    (hbad : (if σ ℓ₀ then 1 else -1) * (∑ c, Z_vec z σ c * z ℓ₀ c) < 1 / (2 * (m : ℝ))) :
    (∑ c, (Z_vec z (Function.update σ ℓ₀ (!σ ℓ₀)) c) ^ 2) - (∑ c, (Z_vec z σ c) ^ 2) >
      2 / (m : ℝ) := by
  have hs2 : (if σ ℓ₀ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hcs := sum_sq_ge_inv z hz ℓ₀
  simp_rw [Z_vec_update z σ ℓ₀]
  generalize (if σ ℓ₀ then (1 : ℝ) else -1) = s at hs2 hbad ⊢
  have hdiff : ∑ c, (Z_vec z σ c - 2 * s * z ℓ₀ c) ^ 2 - ∑ c, (Z_vec z σ c) ^ 2
      = 4 * ∑ c, (z ℓ₀ c) ^ 2 - 4 * (s * ∑ c, Z_vec z σ c * z ℓ₀ c) := by
    rw [← sum_sub_distrib]
    simp only [mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    linear_combination (4 * z ℓ₀ c ^ 2) * hs2
  rw [hdiff]
  have e1 : (1 : ℝ) / (2 * m) = (1 / m) / 2 := by ring
  have e2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  rw [e1] at hbad
  rw [gt_iff_lt, e2]
  linarith

/-- As long as the fuel exceeds what the bound `‖Z‖₂² ≤ u²` allows, the loop stops at signs
with `σ_ℓ ⟨Z, z_ℓ⟩ ≥ 1/(2m)` for every `ℓ`. -/
theorem signFlipAux_good {u m : ℕ} (z : Fin u → Fin m → ℝ) (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1) :
    ∀ (fuel : ℕ) (σ : Fin u → Bool),
      (u : ℝ) ^ 2 < (∑ c, (Z_vec z σ c) ^ 2) + fuel * (2 / (m : ℝ)) →
      ∀ ℓ, 1 / (2 * (m : ℝ)) ≤ (if signFlipAux z fuel σ ℓ then 1 else -1) *
        ∑ c, Z_vec z (signFlipAux z fuel σ) c * z ℓ c
  | 0, σ, h => by
    have := sum_sq_Z_vec_le z hz σ
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exfalso
    linarith
  | fuel + 1, σ, h => by
    rcases hb : firstBad z σ with _ | ℓ₀
    · simp only [signFlipAux, hb]
      intro ℓ
      have := List.find?_eq_none.mp hb ℓ (List.mem_finRange ℓ)
      simpa using this
    · simp only [signFlipAux, hb]
      have hbad := List.find?_some hb
      simp only [decide_eq_true_eq] at hbad
      have hgain := flip_gain z hz σ ℓ₀ hbad
      apply signFlipAux_good z hz fuel
      push_cast at h
      linarith

/-- **The sign-flip loop succeeds.** Its output satisfies `σ_ℓ ⟨Z, z_ℓ⟩ ≥ 1/(2m)` for every
`ℓ`. -/
theorem signFlipLoop_good {u m : ℕ} (hm : 1 ≤ m) (z : Fin u → Fin m → ℝ)
    (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1) :
    ∀ ℓ : Fin u, (1 : ℝ) / (2 * (m : ℝ)) ≤
      (if signFlipLoop z ℓ then 1 else -1) * (∑ c, Z_vec z (signFlipLoop z) c * z ℓ c) := by
  apply signFlipAux_good z hz
  have h0 : 0 ≤ ∑ c, (Z_vec z (fun _ => true) c) ^ 2 := sum_nonneg fun c _ => sq_nonneg _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ((m * u * u + 1 : ℕ) : ℝ) * (2 / (m : ℝ)) = 2 * (u : ℝ) ^ 2 + 2 / (m : ℝ) := by
    push_cast; field_simp
  have : 0 < (2 : ℝ) / m := by positivity
  rw [e]
  nlinarith [sq_nonneg (u : ℝ)]

/-- The loop halts before its fuel runs out: no bad sign is left. -/
theorem firstBad_signFlipLoop {u m : ℕ} (hm : 1 ≤ m) (z : Fin u → Fin m → ℝ)
    (hz : ∀ ℓ, ∑ c, |z ℓ c| = 1) : firstBad z (signFlipLoop z) = none := by
  refine List.find?_eq_none.mpr fun ℓ _ => ?_
  simpa using signFlipLoop_good hm z hz ℓ

theorem normalizeL1_l1 {u m : ℕ} (d : Fin u → Fin m → ℝ) (hd : ∀ ℓ, 0 < ∑ c, |d ℓ c|)
    (ℓ : Fin u) : ∑ c, |normalizeL1 d ℓ c| = 1 := by
  unfold normalizeL1
  simp_rw [abs_div, abs_of_pos (hd ℓ)]
  rw [← sum_div, div_self (hd ℓ).ne']

/-- **`|Q| ≤ 1`.** -/
theorem abs_stepQ_le {u m : ℕ} (d : Fin u → Fin m → ℝ) (xi : ℝ) (hxi : 0 < xi)
    (hd : ∀ ℓ, xi < ∑ c, |d ℓ c|) (c : Fin m) : |stepQ d c| ≤ 1 := by
  have hz := normalizeL1_l1 d (fun ℓ => hxi.trans (hd ℓ))
  unfold stepQ
  set z := normalizeL1 d
  rw [abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg u)
  calc |Z_vec z (signFlipLoop z) c| ≤ ∑ ℓ, |z ℓ c| := abs_Z_vec_le z _ c
    _ ≤ ∑ _ℓ : Fin u, (1 : ℝ) := sum_le_sum fun ℓ _ => by
        rw [← hz ℓ]
        exact single_le_sum (fun c _ => abs_nonneg (z ℓ c)) (mem_univ c)
    _ = u := by simp

/-- **Separation of a designated pair.** If the difference vector `d_ℓ` of the pair is the
difference of the two buyers' values on the cells, their scores differ by at least
`ξ/(2mu)`. -/
theorem stepQ_separates {u m : ℕ} (hm : 1 ≤ m) (d : Fin u → Fin m → ℝ) (xi : ℝ)
    (hxi : 0 < xi) (hd : ∀ ℓ, xi < ∑ c, |d ℓ c|) (ℓ : Fin u) (vi vj : Fin m → ℝ)
    (hpair : ∀ c, d ℓ c = vi c - vj c) :
    xi / (2 * (m : ℝ) * (u : ℝ)) ≤ |qScore (stepQ d) vi - qScore (stepQ d) vj| := by
  have hpos : ∀ ℓ, 0 < ∑ c, |d ℓ c| := fun ℓ => hxi.trans (hd ℓ)
  have hz := normalizeL1_l1 d hpos
  have hgood := signFlipLoop_good hm (normalizeL1 d) hz ℓ
  have hu : (0 : ℝ) < u := by exact_mod_cast ℓ.pos
  have hdz : ∀ c, d ℓ c = (∑ c', |d ℓ c'|) * normalizeL1 d ℓ c := fun c => by
    unfold normalizeL1
    field_simp [(hpos ℓ).ne']
  set N := ∑ c, |d ℓ c| with hN
  set z := normalizeL1 d
  set σ := signFlipLoop z
  have hdiff : qScore (stepQ d) vi - qScore (stepQ d) vj =
      N / u * ∑ c, Z_vec z σ c * z ℓ c := by
    unfold qScore stepQ
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sub, ← hpair c, hdz c]
    ring
  have hX : 1 / (2 * (m : ℝ)) ≤ |∑ c, Z_vec z σ c * z ℓ c| := by
    refine hgood.trans ((le_abs_self _).trans (le_of_eq ?_))
    rw [abs_mul]
    split_ifs <;> simp
  rw [hdiff, abs_mul, abs_of_pos (div_pos (hpos ℓ) hu)]
  calc xi / (2 * (m : ℝ) * (u : ℝ)) ≤ N / (2 * (m : ℝ) * (u : ℝ)) := by
        gcongr
        exact (hd ℓ).le
    _ = N / u * (1 / (2 * (m : ℝ))) := by ring
    _ ≤ N / u * |∑ c, Z_vec z σ c * z ℓ c| := by gcongr

/-- **The display of lines 182–184.** For designated pairs `(i_ℓ, j_ℓ)` whose `ℓ₁` difference
on the current cells exceeds `ξ > 0`, the step function `Q` built from the differences
`d_ℓ = v_{i_ℓ} - v_{j_ℓ}` satisfies `|Q| ≤ 1` and `|q_{i_ℓ} - q_{j_ℓ}| ≥ ξ/(2mu)` for every
`ℓ`. -/
theorem stepQ_display {ι : Type*} {u m : ℕ} (hm : 1 ≤ m) (val : ι → Fin m → ℝ)
    (pair : Fin u → ι × ι) (xi : ℝ) (hxi : 0 < xi)
    (hd : ∀ ℓ, xi < ∑ c, |val (pair ℓ).1 c - val (pair ℓ).2 c|) :
    (∀ c, |stepQ (fun ℓ c => val (pair ℓ).1 c - val (pair ℓ).2 c) c| ≤ 1) ∧
    ∀ ℓ, xi / (2 * (m : ℝ) * (u : ℝ)) ≤
      |qScore (stepQ (fun ℓ c => val (pair ℓ).1 c - val (pair ℓ).2 c)) (val (pair ℓ).1) -
        qScore (stepQ (fun ℓ c => val (pair ℓ).1 c - val (pair ℓ).2 c)) (val (pair ℓ).2)| :=
  ⟨abs_stepQ_le _ xi hxi hd, fun ℓ => stepQ_separates hm _ xi hxi hd ℓ _ _ fun _ => rfl⟩

end LeanAlmostCubic.Section2
