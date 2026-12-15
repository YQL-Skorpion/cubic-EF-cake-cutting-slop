import Mathlib

/-!
# Section 2.1, first half: greedy disagreement pairing and linear reduction

This file formalizes the first half of Section 2.1 (*What a failed rounding attempt tells us*,
PDF p. 3, lines 129–148 of `good_docs/near_cubic.tex`).

A division of the cake into `m` cells is rounded towards `C_col` physical destinations, the
*colors*. Cell `c` sends the fraction `f c d` of itself to color `d`, and these fractions sum to
one on each cell (`IsValidFractions`). Buyer `i` values cell `c` at `val i c`, so she values the
cake that color `d` receives at `colorVal val f i d = ∑ c, val i c * f c d`.

* **Free cells** (`freeCells`) are the cells with at least two positive fractions. A cell that is
  not free sends all of itself to one color (`exists_eq_one_of_not_mem_freeCells`).
* **Greedy disagreement pairing** (`greedyPair`). Starting from disjoint pairs `initPairs` in a
  set `C_set` of buyers, we repeatedly pair two unpaired buyers of `C_set` whose values on the
  free cells differ by more than `xi` in `ℓ₁` (`l1DiffOn`), and stop as soon as the number of pairs
  exceeds the budget `w`. Either the budget overruns with exactly `w + 1` disjoint pairs inside
  `C_set`, or any two unpaired buyers of `C_set` differ by at most `xi` (`greedyPair_spec`).
* **The linear system** (`sysMatrix`). Its unknowns are the positive fractions on free cells
  (`posVars`), and its rows (`eqRows`) keep each free cell's sum of fractions and each color's
  value for every preserved buyer. There are `(freeCells f).card + P_pres.card * C_col` rows
  (`eqRows_length`).
* **Gaussian elimination** (`gaussKernel`). For any `R × V` real matrix, an explicit elimination
  using only `+, -, *, /` and tests `x ≠ 0` (never dividing by zero) either returns a nonzero
  kernel vector (`gaussKernel_some`) or certifies that the kernel is trivial
  (`gaussKernel_none`), in which case `V ≤ R` (`gaussKernel_none_le`, all three in
  `gaussKernel_spec`). It uses at most
  `(min R V + 1) * (R + 3 * R * V + 2 * V + 2)` operations (`gaussCost_le`).
* **One elimination step** (`elimStep`). Moving the fractions along a kernel direction `δ` by the
  largest step `elimStepSize f δ > 0` that keeps them nonnegative makes one positive fraction
  vanish exactly (`exists_elimStep_eq_zero`, `elimStep_posCount_lt`), keeps the fractions valid (`elimStep_valid`), changes no cell that is
  not free (`elimStep_eq_of_not_mem`), and keeps every preserved buyer's color values
  (`elimStep_colorVal`).
* **The reduction loop** (`reduceFractions`). Repeating the step, at most `m * C_col` times,
  until the columns are independent leaves at most `P_pres.card * C_col` free cells (`reduceFractions_spec`). An
  unpaired buyer whose values are `xi`-close in `ℓ₁` to a preserved representative changes by at
  most `xi` on each color (`reduceFractions_colorVal_sub_le`).
* **One round of the attempt** (`attemptRound`). Pairing followed by the reduction, with the
  preserved buyers `presBuyers` (positive buyers outside `C_set`, all paired buyers and one
  unpaired representative). On success there remain at most
  `((posBuyers \ C_set).card + 2 * w + 1) * C_col` free cells, every preserved buyer keeps her
  color values exactly, and every buyer of `C_set` changes by at most `xi` on each color
  (`attemptRound_success`). On an overrun there are exactly `w + 1` disjoint pairs in `C_set`
  (`attemptRound_overrun`).

All algorithms are explicit finite recursions on lists and `Fin` indices. Their only operations
on reals are `+, -, *, /` and the comparisons `<` and `≠ 0`, so they can be transcribed into an
exact-real-arithmetic program monad step by step. They are `noncomputable` in Lean only because
comparisons of real numbers are.
-/

noncomputable section

namespace LeanAlmostCubic.Section2

open Finset

variable {m C_col k : ℕ}

/-! ## Cells, color fractions and free cells -/

/-- The fractions `f c d` of every cell `c` going to color `d` are nonnegative and sum to one on
each cell. -/
def IsValidFractions (f : Fin m → Fin C_col → ℝ) : Prop :=
  (∀ c d, 0 ≤ f c d) ∧ (∀ c, ∑ d : Fin C_col, f c d = 1)

/-- Buyer `i`'s value of the cake that color `d` receives. -/
def colorVal (val : Fin k → Fin m → ℝ) (f : Fin m → Fin C_col → ℝ) (i : Fin k) (d : Fin C_col) :
    ℝ :=
  ∑ c : Fin m, val i c * f c d

/-- A cell is free if it has at least two positive fractions. -/
def IsFreeCell (f : Fin m → Fin C_col → ℝ) (c : Fin m) : Prop :=
  2 ≤ (univ.filter (fun d : Fin C_col => 0 < f c d)).card

instance (f : Fin m → Fin C_col → ℝ) : DecidablePred (IsFreeCell f) :=
  fun _ => inferInstanceAs (Decidable (2 ≤ _))

/-- The Boolean test whether a cell is free. -/
def isFreeCell (f : Fin m → Fin C_col → ℝ) (c : Fin m) : Bool :=
  decide (IsFreeCell f c)

/-- The free cells. -/
def freeCells (f : Fin m → Fin C_col → ℝ) : Finset (Fin m) :=
  univ.filter (IsFreeCell f)

theorem isFreeCell_eq_true {f : Fin m → Fin C_col → ℝ} {c : Fin m} :
    isFreeCell f c = true ↔ IsFreeCell f c := by
  simp [isFreeCell]

theorem mem_freeCells {f : Fin m → Fin C_col → ℝ} {c : Fin m} :
    c ∈ freeCells f ↔ IsFreeCell f c := by
  simp [freeCells]

theorem isFreeCell_iff {f : Fin m → Fin C_col → ℝ} {c : Fin m} :
    IsFreeCell f c ↔ ∃ d₁ d₂, d₁ ≠ d₂ ∧ 0 < f c d₁ ∧ 0 < f c d₂ := by
  unfold IsFreeCell
  have h2 : ∀ n : ℕ, 2 ≤ n ↔ 1 < n := fun n => by omega
  rw [h2, Finset.one_lt_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, hab, ha, hb⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨a, ha, b, hb, hab⟩

theorem IsValidFractions.le_one {f : Fin m → Fin C_col → ℝ} (hf : IsValidFractions f)
    (c : Fin m) (d : Fin C_col) : f c d ≤ 1 := by
  rw [← hf.2 c]
  exact Finset.single_le_sum (fun d _ => hf.1 c d) (Finset.mem_univ d)

/-- A cell that is not free sends all of itself to a single color. (Valid fractions force
`1 ≤ C_col`, since the fractions of a cell sum to one.) -/
theorem exists_eq_one_of_not_mem_freeCells {f : Fin m → Fin C_col → ℝ}
    (hf : IsValidFractions f) {c : Fin m} (hc : c ∉ freeCells f) :
    ∃ d₀, f c d₀ = 1 ∧ ∀ d, d ≠ d₀ → f c d = 0 := by
  have hc' : ¬ IsFreeCell f c := fun h => hc (mem_freeCells.2 h)
  rw [isFreeCell_iff] at hc'
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, 0 < f c d₀ := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ d, f c d = 0 :=
      Finset.sum_eq_zero (fun d _ => le_antisymm (hcon d) (hf.1 c d))
    have := hf.2 c
    linarith
  have hzero : ∀ d, d ≠ d₀ → f c d = 0 := by
    intro d hd
    refine le_antisymm (not_lt.1 fun hpos => hc' ⟨d, d₀, hd, hpos, hd₀⟩) (hf.1 c d)
  refine ⟨d₀, ?_, hzero⟩
  rw [← hf.2 c, Finset.sum_eq_single d₀ (fun d _ hd => hzero d hd)
    (fun h => absurd (Finset.mem_univ _) h)]

/-- If `g` agrees with `f` outside the free cells of `f`, then every free cell of `g` is a free
cell of `f`. -/
theorem freeCells_subset_of_eq_off {f g : Fin m → Fin C_col → ℝ}
    (h : ∀ c ∉ freeCells f, ∀ d, g c d = f c d) : freeCells g ⊆ freeCells f := by
  intro c hc
  by_contra hcf
  have hgc : ∀ d, g c d = f c d := h c hcf
  have hiff : IsFreeCell g c ↔ IsFreeCell f c := by
    simp only [IsFreeCell, hgc]
  exact hcf (mem_freeCells.2 (hiff.1 (mem_freeCells.1 hc)))

/-! ## Greedy disagreement pairing -/

/-- The buyers that appear in a list of pairs. -/
def endpoints (pairs : List (Fin k × Fin k)) : List (Fin k) :=
  pairs.map Prod.fst ++ pairs.map Prod.snd

/-- The pairs are disjoint and all their buyers lie in `C_set`. -/
def PairsIn (C_set : Finset (Fin k)) (pairs : List (Fin k × Fin k)) : Prop :=
  (endpoints pairs).Nodup ∧ ∀ x ∈ endpoints pairs, x ∈ C_set

/-- The `ℓ₁` distance between the values of buyers `i` and `j` on a set of cells. -/
def l1DiffOn (cells : Finset (Fin m)) (val : Fin k → Fin m → ℝ) (i j : Fin k) : ℝ :=
  ∑ c ∈ cells, |val i c - val j c|

theorem l1DiffOn_comm (cells : Finset (Fin m)) (val : Fin k → Fin m → ℝ) (i j : Fin k) :
    l1DiffOn cells val i j = l1DiffOn cells val j i := by
  unfold l1DiffOn
  exact Finset.sum_congr rfl (fun c _ => abs_sub_comm _ _)

theorem l1DiffOn_self (cells : Finset (Fin m)) (val : Fin k → Fin m → ℝ) (i : Fin k) :
    l1DiffOn cells val i i = 0 := by
  simp [l1DiffOn]

/-- One scan of the greedy pairing: the first pair `(i, j)` (in lexicographic order) of unpaired
buyers of `C_set` with `i < j` and `xi < D i j`, if there is one. -/
def greedyPairStep (C_set : Finset (Fin k)) (D : Fin k → Fin k → ℝ) (xi : ℝ)
    (pairs : List (Fin k × Fin k)) : Option (Fin k × Fin k) :=
  (List.finRange k ×ˢ List.finRange k).find? fun p =>
    decide (p.1 ∈ C_set ∧ p.2 ∈ C_set ∧ p.1 ∉ endpoints pairs ∧ p.2 ∉ endpoints pairs ∧
      p.1 < p.2 ∧ xi < D p.1 p.2)

/-- The greedy pairing loop with `fuel` scans. It stops when the number of pairs exceeds the
budget `w`, or when no two unpaired buyers of `C_set` disagree by more than `xi`. -/
def greedyPairLoop (C_set : Finset (Fin k)) (D : Fin k → Fin k → ℝ) (xi : ℝ) (w : ℕ) :
    ℕ → List (Fin k × Fin k) → List (Fin k × Fin k)
  | 0, pairs => pairs
  | fuel + 1, pairs =>
    if w < pairs.length then pairs
    else
      match greedyPairStep C_set D xi pairs with
      | none => pairs
      | some p => greedyPairLoop C_set D xi w fuel (pairs ++ [p])

/-- The greedy disagreement pairing on `C_set`, measured by the `ℓ₁` distance on the free cells.
The fuel `k + 1` is never exhausted (see `greedyPair_spec`). -/
def greedyPair (C_set : Finset (Fin k)) (f : Fin m → Fin C_col → ℝ) (val : Fin k → Fin m → ℝ)
    (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k)) : List (Fin k × Fin k) :=
  greedyPairLoop C_set (l1DiffOn (freeCells f) val) xi w (k + 1) initPairs

theorem greedyPairStep_some {C_set : Finset (Fin k)} {D : Fin k → Fin k → ℝ} {xi : ℝ}
    {pairs : List (Fin k × Fin k)} {p : Fin k × Fin k}
    (h : greedyPairStep C_set D xi pairs = some p) :
    p.1 ∈ C_set ∧ p.2 ∈ C_set ∧ p.1 ∉ endpoints pairs ∧ p.2 ∉ endpoints pairs ∧
      p.1 < p.2 ∧ xi < D p.1 p.2 := by
  simpa using List.find?_some h

theorem greedyPairStep_none {C_set : Finset (Fin k)} {D : Fin k → Fin k → ℝ} {xi : ℝ}
    {pairs : List (Fin k × Fin k)} (h : greedyPairStep C_set D xi pairs = none) :
    ∀ i ∈ C_set, ∀ j ∈ C_set, i ∉ endpoints pairs → j ∉ endpoints pairs → i < j →
      D i j ≤ xi := by
  intro i hi j hj hi' hj' hij
  have := List.find?_eq_none.1 h (i, j)
    (List.mem_product.2 ⟨List.mem_finRange i, List.mem_finRange j⟩)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hi hj hi' hj' hij

theorem endpoints_append_perm (pairs : List (Fin k × Fin k)) (p : Fin k × Fin k) :
    (endpoints (pairs ++ [p])).Perm (p.1 :: p.2 :: endpoints pairs) := by
  unfold endpoints
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

theorem PairsIn.append {C_set : Finset (Fin k)} {pairs : List (Fin k × Fin k)}
    {p : Fin k × Fin k} (h : PairsIn C_set pairs) (h1 : p.1 ∈ C_set) (h2 : p.2 ∈ C_set)
    (h1' : p.1 ∉ endpoints pairs) (h2' : p.2 ∉ endpoints pairs) (hne : p.1 ≠ p.2) :
    PairsIn C_set (pairs ++ [p]) := by
  have hperm := endpoints_append_perm pairs p
  refine ⟨hperm.nodup_iff.2 ?_, fun x hx => ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hne, h1'⟩, h2', h.1⟩
  · have hx' := hperm.mem_iff.1 hx
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | rfl | hx'
    · exact h1
    · exact h2
    · exact h.2 x hx'

theorem length_endpoints (pairs : List (Fin k × Fin k)) :
    (endpoints pairs).length = 2 * pairs.length := by
  simp [endpoints]
  omega

/-- Disjoint pairs inside `C_set` use twice as many buyers of `C_set`. -/
theorem PairsIn.two_mul_length_le {C_set : Finset (Fin k)} {pairs : List (Fin k × Fin k)}
    (h : PairsIn C_set pairs) : 2 * pairs.length ≤ C_set.card := by
  rw [← length_endpoints, ← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card (fun x hx => h.2 x (List.mem_toFinset.1 hx))

theorem greedyPairLoop_spec (C_set : Finset (Fin k)) (D : Fin k → Fin k → ℝ) (xi : ℝ) (w : ℕ) :
    ∀ (fuel : ℕ) (pairs : List (Fin k × Fin k)), PairsIn C_set pairs →
      (∃ new, greedyPairLoop C_set D xi w fuel pairs = pairs ++ new ∧
          ∀ p ∈ new, p.1 < p.2 ∧ xi < D p.1 p.2) ∧
      PairsIn C_set (greedyPairLoop C_set D xi w fuel pairs) ∧
      (pairs.length ≤ w + 1 → (greedyPairLoop C_set D xi w fuel pairs).length ≤ w + 1) ∧
      ((w < (greedyPairLoop C_set D xi w fuel pairs).length ∨
          greedyPairStep C_set D xi (greedyPairLoop C_set D xi w fuel pairs) = none) ∨
        (greedyPairLoop C_set D xi w fuel pairs).length = pairs.length + fuel)
  | 0, pairs, h => by
    exact ⟨⟨[], by simp [greedyPairLoop], by simp⟩, h, id, Or.inr rfl⟩
  | fuel + 1, pairs, h => by
    by_cases hw : w < pairs.length
    · have heq : greedyPairLoop C_set D xi w (fuel + 1) pairs = pairs := by
        simp [greedyPairLoop, hw]
      rw [heq]
      exact ⟨⟨[], by simp, by simp⟩, h, id, Or.inl (Or.inl hw)⟩
    · rcases hs : greedyPairStep C_set D xi pairs with _ | p
      · have heq : greedyPairLoop C_set D xi w (fuel + 1) pairs = pairs := by
          simp [greedyPairLoop, hw, hs]
        rw [heq]
        exact ⟨⟨[], by simp, by simp⟩, h, id, Or.inl (Or.inr hs)⟩
      · have heq : greedyPairLoop C_set D xi w (fuel + 1) pairs =
            greedyPairLoop C_set D xi w fuel (pairs ++ [p]) := by
          simp [greedyPairLoop, hw, hs]
        obtain ⟨h1, h2, h1', h2', hlt, hD⟩ := greedyPairStep_some hs
        have hP := h.append h1 h2 h1' h2' (ne_of_lt hlt)
        obtain ⟨⟨new, hnew, hnewp⟩, hin, hlen, hstop⟩ :=
          greedyPairLoop_spec C_set D xi w fuel (pairs ++ [p]) hP
        rw [heq]
        refine ⟨⟨p :: new, by simp [hnew], ?_⟩, hin, fun _ => hlen (by simp; omega), ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨hlt, hD⟩
          · exact hnewp q hq
        · rcases hstop with hs' | hs'
          · exact Or.inl hs'
          · right
            rw [hs']
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega

/-- **Greedy disagreement pairing.** The output consists of disjoint pairs inside `C_set` and
extends `initPairs` by pairs that disagree by more than `xi`. Either the budget overruns with
exactly `w + 1` pairs, or there are at most `w` pairs and any two unpaired buyers of `C_set`
differ by at most `xi` in `ℓ₁` on the free cells. -/
theorem greedyPair_spec (C_set : Finset (Fin k)) (f : Fin m → Fin C_col → ℝ)
    (val : Fin k → Fin m → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k))
    (hinit : PairsIn C_set initPairs) (hw : initPairs.length ≤ w) :
    PairsIn C_set (greedyPair C_set f val xi w initPairs) ∧
    (∃ new, greedyPair C_set f val xi w initPairs = initPairs ++ new ∧
        ∀ p ∈ new, p.1 < p.2 ∧ xi < l1DiffOn (freeCells f) val p.1 p.2) ∧
    ((greedyPair C_set f val xi w initPairs).length = w + 1 ∨
      ((greedyPair C_set f val xi w initPairs).length ≤ w ∧
        ∀ i ∈ C_set, ∀ j ∈ C_set, i ∉ endpoints (greedyPair C_set f val xi w initPairs) →
          j ∉ endpoints (greedyPair C_set f val xi w initPairs) → i ≠ j →
            l1DiffOn (freeCells f) val i j ≤ xi)) := by
  obtain ⟨hnew, hin, hlen, hstop⟩ :=
    greedyPairLoop_spec C_set (l1DiffOn (freeCells f) val) xi w (k + 1) initPairs hinit
  unfold greedyPair
  refine ⟨hin, hnew, ?_⟩
  have hlen' := hlen (by omega)
  have hcard := hin.two_mul_length_le
  have hCk : C_set.card ≤ k := by simpa using Finset.card_le_univ C_set
  rcases hstop with (hs | hs) | hs
  · left; omega
  · by_cases hw' : w < (greedyPairLoop C_set (l1DiffOn (freeCells f) val) xi w (k + 1)
        initPairs).length
    · left; omega
    · right
      refine ⟨by omega, fun i hi j hj hi' hj' hij => ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact greedyPairStep_none hs i hi j hj hi' hj' hlt
      · rw [l1DiffOn_comm]
        exact greedyPairStep_none hs j hj i hi hj' hi' hlt
  · exfalso
    omega

/-- On a budget overrun, the `w + 1` disjoint pairs use `2 * (w + 1)` buyers of `C_set`. -/
theorem greedyPair_overrun_card (C_set : Finset (Fin k)) (f : Fin m → Fin C_col → ℝ)
    (val : Fin k → Fin m → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k))
    (hinit : PairsIn C_set initPairs) (hw : initPairs.length ≤ w)
    (hover : (greedyPair C_set f val xi w initPairs).length = w + 1) :
    2 * (w + 1) ≤ C_set.card := by
  rw [← hover]
  exact (greedyPair_spec C_set f val xi w initPairs hinit hw).1.two_mul_length_le

/-! ## Gaussian elimination: a kernel vector or a certificate of independence -/

/-- The first row whose entry in column `0` is nonzero. -/
def findPivot {R V : ℕ} (M : Fin R → Fin (V + 1) → ℝ) : Option (Fin R) :=
  (List.finRange R).find? fun r => decide (M r 0 ≠ 0)

/-- Clear column `0` with the pivot row `p`, and drop column `0`. -/
def elimMatrix {R V : ℕ} (M : Fin R → Fin (V + 1) → ℝ) (p : Fin R) : Fin R → Fin V → ℝ :=
  fun r j => M r j.succ - M r 0 / M p 0 * M p j.succ

/-- Gaussian elimination, column by column. If column `0` is zero, the first unit vector lies
in the kernel. Otherwise we clear column `0` with a pivot row, solve the remaining columns, and
recover the entry of column `0` from the pivot row. -/
def gaussKernelAux (R : ℕ) : (V : ℕ) → (Fin R → Fin V → ℝ) → Option (Fin V → ℝ)
  | 0, _ => none
  | V + 1, M =>
    match findPivot M with
    | none => some (Fin.cons 1 0)
    | some p =>
      match gaussKernelAux R V (elimMatrix M p) with
      | none => none
      | some v' => some (Fin.cons (-(∑ j : Fin V, M p j.succ * v' j) / M p 0) v')

/-- Gaussian elimination on an `R × V` real matrix: `some v` is a nonzero kernel vector, and
`none` certifies that the kernel is trivial. -/
def gaussKernel {R V : ℕ} (M : Fin R → Fin V → ℝ) : Option (Fin V → ℝ) :=
  gaussKernelAux R V M

theorem findPivot_some {R V : ℕ} {M : Fin R → Fin (V + 1) → ℝ} {p : Fin R}
    (h : findPivot M = some p) : M p 0 ≠ 0 := by
  simpa using List.find?_some h

theorem findPivot_none {R V : ℕ} {M : Fin R → Fin (V + 1) → ℝ} (h : findPivot M = none)
    (r : Fin R) : M r 0 = 0 := by
  have := List.find?_eq_none.1 h r (List.mem_finRange r)
  simpa using this

theorem gaussKernelAux_some (R : ℕ) : ∀ (V : ℕ) (M : Fin R → Fin V → ℝ) (v : Fin V → ℝ),
    gaussKernelAux R V M = some v → (∃ j, v j ≠ 0) ∧ ∀ r, ∑ j, M r j * v j = 0
  | 0, M, v, h => by simp [gaussKernelAux] at h
  | V + 1, M, v, h => by
    rcases hp : findPivot M with _ | p
    · simp only [gaussKernelAux, hp, Option.some.injEq] at h
      subst h
      refine ⟨⟨0, by simp⟩, fun r => ?_⟩
      rw [Fin.sum_univ_succ]
      simp [findPivot_none hp r]
    · rcases hk : gaussKernelAux R V (elimMatrix M p) with _ | v'
      · simp [gaussKernelAux, hp, hk] at h
      · simp only [gaussKernelAux, hp, hk, Option.some.injEq] at h
        subst h
        obtain ⟨⟨j, hj⟩, hker⟩ := gaussKernelAux_some R V _ v' hk
        refine ⟨⟨j.succ, by simpa using hj⟩, fun r => ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 := hker r
        simp only [elimMatrix, sub_mul, Finset.sum_sub_distrib] at h1
        have h2 : ∑ j : Fin V, M r 0 / M p 0 * M p j.succ * v' j =
            M r 0 / M p 0 * ∑ j : Fin V, M p j.succ * v' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [h2] at h1
        have h3 : ∑ j : Fin V, M r j.succ * v' j = M r 0 / M p 0 * ∑ j : Fin V, M p j.succ * v' j := by
          linarith
        rw [h3]
        ring

theorem gaussKernelAux_none (R : ℕ) : ∀ (V : ℕ) (M : Fin R → Fin V → ℝ),
    gaussKernelAux R V M = none → ∀ v : Fin V → ℝ, (∀ r, ∑ j, M r j * v j = 0) → v = 0
  | 0, _, _, v, _ => by
    funext j
    exact j.elim0
  | V + 1, M, h, v, hv => by
    rcases hp : findPivot M with _ | p
    · simp [gaussKernelAux, hp] at h
    · rcases hk : gaussKernelAux R V (elimMatrix M p) with _ | v'
      · have hpiv := findPivot_some hp
        have hsucc : (fun j : Fin V => v j.succ) = 0 := by
          apply gaussKernelAux_none R V _ hk
          intro r
          have hr := hv r
          have hpr := hv p
          rw [Fin.sum_univ_succ] at hr hpr
          simp only [elimMatrix, sub_mul, Finset.sum_sub_distrib]
          have h2 : ∑ j : Fin V, M r 0 / M p 0 * M p j.succ * v j.succ =
              M r 0 / M p 0 * ∑ j : Fin V, M p j.succ * v j.succ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          rw [h2]
          have e1 : ∑ j : Fin V, M r j.succ * v j.succ = -(M r 0 * v 0) := by linarith
          have e2 : ∑ j : Fin V, M p j.succ * v j.succ = -(M p 0 * v 0) := by linarith
          rw [e1, e2]
          field_simp
          ring
        have hzero : ∀ j : Fin V, v j.succ = 0 := fun j => congrFun hsucc j
        have h0 : v 0 = 0 := by
          have hpr := hv p
          rw [Fin.sum_univ_succ] at hpr
          simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at hpr
          exact (mul_eq_zero.1 hpr).resolve_left hpiv
        funext j
        exact Fin.cases h0 (fun j => hzero j) j
      · simp [gaussKernelAux, hp, hk] at h

/-- A vector returned by Gaussian elimination is a nonzero kernel vector. -/
theorem gaussKernel_some {R V : ℕ} {M : Fin R → Fin V → ℝ} {v : Fin V → ℝ}
    (h : gaussKernel M = some v) : (∃ j, v j ≠ 0) ∧ ∀ r, ∑ j, M r j * v j = 0 :=
  gaussKernelAux_some R V M v h

/-- If Gaussian elimination returns `none`, the kernel is trivial. -/
theorem gaussKernel_none {R V : ℕ} {M : Fin R → Fin V → ℝ} (h : gaussKernel M = none)
    (v : Fin V → ℝ) (hv : ∀ r, ∑ j, M r j * v j = 0) : v = 0 :=
  gaussKernelAux_none R V M h v hv

/-- A matrix with independent columns has at least as many rows as columns. -/
theorem gaussKernel_none_le {R V : ℕ} {M : Fin R → Fin V → ℝ} (h : gaussKernel M = none) :
    V ≤ R := by
  have hinj : Function.Injective (Matrix.mulVecLin (M : Matrix (Fin R) (Fin V) ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply gaussKernel_none h v
    intro r
    exact congrFun hv r
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun] using this

/-- **Gaussian elimination.** Either it certifies that the kernel is trivial, and then
`V ≤ R`, or it returns a nonzero kernel vector. -/
theorem gaussKernel_spec {R V : ℕ} (M : Fin R → Fin V → ℝ) :
    (gaussKernel M = none ∧ (∀ v : Fin V → ℝ, (∀ r, ∑ j, M r j * v j = 0) → v = 0) ∧ V ≤ R) ∨
    (∃ v, gaussKernel M = some v ∧ (∃ j, v j ≠ 0) ∧ ∀ r, ∑ j, M r j * v j = 0) := by
  rcases h : gaussKernel M with _ | v
  · exact Or.inl ⟨rfl, gaussKernel_none h, gaussKernel_none_le h⟩
  · exact Or.inr ⟨v, rfl, gaussKernel_some h⟩

/-! ### The cost of Gaussian elimination -/

/-- The rows of a matrix that are not identically zero. -/
def nzRows {R V : ℕ} (M : Fin R → Fin V → ℝ) : Finset (Fin R) :=
  univ.filter fun r => ∃ j, M r j ≠ 0

/-- The operations of one level of the elimination on an `R × (V + 1)` matrix: `R` tests for the
pivot, `3 * R * V` operations to clear column `0`, and `2 * V + 2` operations to recover the entry
of column `0`. -/
def gaussStepCost (R V : ℕ) : ℕ :=
  R + 3 * R * V + 2 * V + 2

/-- The number of arithmetic operations and comparisons of `gaussKernelAux`. -/
def gaussCostAux (R : ℕ) : (V : ℕ) → (Fin R → Fin V → ℝ) → ℕ
  | 0, _ => 0
  | V + 1, M =>
    match findPivot M with
    | none => R
    | some p => gaussStepCost R V + gaussCostAux R V (elimMatrix M p)

/-- The number of arithmetic operations and comparisons of `gaussKernel`. -/
def gaussCost {R V : ℕ} (M : Fin R → Fin V → ℝ) : ℕ :=
  gaussCostAux R V M

/-- Clearing a column turns the pivot row into a zero row and keeps zero rows zero. -/
theorem card_nzRows_elimMatrix_lt {R V : ℕ} {M : Fin R → Fin (V + 1) → ℝ} {p : Fin R}
    (hp : findPivot M = some p) : (nzRows (elimMatrix M p)).card < (nzRows M).card := by
  have hpiv := findPivot_some hp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp only [nzRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, hpiv⟩
    · simp only [nzRows, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
      intro j
      simp only [elimMatrix]
      field_simp
      ring
  · intro r hr
    simp only [nzRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hr
    apply hj
    simp [elimMatrix, hcon]

theorem gaussStepCost_mono (R V : ℕ) : gaussStepCost R V ≤ gaussStepCost R (V + 1) := by
  unfold gaussStepCost
  gcongr <;> omega

theorem gaussCostAux_le (R : ℕ) : ∀ (V : ℕ) (M : Fin R → Fin V → ℝ),
    gaussCostAux R V M ≤ (min (nzRows M).card V + 1) * gaussStepCost R V
  | 0, _ => by simp [gaussCostAux]
  | V + 1, M => by
    rcases hp : findPivot M with _ | p
    · simp only [gaussCostAux, hp]
      calc R ≤ gaussStepCost R (V + 1) := by unfold gaussStepCost; omega
        _ ≤ (min (nzRows M).card (V + 1) + 1) * gaussStepCost R (V + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
    · simp only [gaussCostAux, hp]
      have ih := gaussCostAux_le R V (elimMatrix M p)
      have hlt := card_nzRows_elimMatrix_lt hp
      have hmono := gaussStepCost_mono R V
      have hmin : min (nzRows (elimMatrix M p)).card V + 1 ≤ min (nzRows M).card (V + 1) := by
        omega
      calc gaussStepCost R V + gaussCostAux R V (elimMatrix M p)
          ≤ gaussStepCost R V + (min (nzRows (elimMatrix M p)).card V + 1) *
              gaussStepCost R V := by omega
        _ = (min (nzRows (elimMatrix M p)).card V + 1 + 1) * gaussStepCost R V := by ring
        _ ≤ (min (nzRows M).card (V + 1) + 1) * gaussStepCost R (V + 1) := by
          gcongr

/-- **Cost of Gaussian elimination.** It uses `O(R * V * min R V)` operations, namely at most
`(min R V + 1) * (R + 3 * R * V + 2 * V + 2)`. -/
theorem gaussCost_le {R V : ℕ} (M : Fin R → Fin V → ℝ) :
    gaussCost M ≤ (min R V + 1) * (R + 3 * R * V + 2 * V + 2) := by
  have h := gaussCostAux_le R V M
  have hR : (nzRows M).card ≤ R := by simpa using Finset.card_le_univ (nzRows M)
  calc gaussCost M ≤ (min (nzRows M).card V + 1) * gaussStepCost R V := h
    _ ≤ (min R V + 1) * gaussStepCost R V := by gcongr
    _ = (min R V + 1) * (R + 3 * R * V + 2 * V + 2) := rfl

/-! ## The linear system of the reduction -/

/-- All pairs `(cell, color)`, in lexicographic order. -/
def allVars (m C_col : ℕ) : List (Fin m × Fin C_col) :=
  List.finRange m ×ˢ List.finRange C_col

/-- The unknowns of the system: the positive fractions on free cells. -/
def posVars (f : Fin m → Fin C_col → ℝ) : List (Fin m × Fin C_col) :=
  (allVars m C_col).filter fun x => decide (x.1 ∈ freeCells f ∧ 0 < f x.1 x.2)

/-- The equations of the system: `Sum.inl c` keeps the sum of fractions of the free cell `c`,
and `Sum.inr (i, d)` keeps the value of color `d` for the preserved buyer `i`. -/
def eqRows (f : Fin m → Fin C_col → ℝ) (P_pres : Finset (Fin k)) :
    List (Fin m ⊕ (Fin k × Fin C_col)) :=
  ((List.finRange m).filter fun c => decide (c ∈ freeCells f)).map Sum.inl ++
    (((List.finRange k).filter fun i => decide (i ∈ P_pres)) ×ˢ List.finRange C_col).map Sum.inr

/-- The coefficient of the unknown `x = (c, d)` in an equation. -/
def eqCoeff (val : Fin k → Fin m → ℝ) : Fin m ⊕ (Fin k × Fin C_col) → Fin m × Fin C_col → ℝ
  | Sum.inl c', x => if x.1 = c' then 1 else 0
  | Sum.inr (i, d'), x => if x.2 = d' then val i x.1 else 0

/-- The matrix of the system, with rows `eqRows f P_pres` and columns `posVars f`. -/
def sysMatrix (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k)) (f : Fin m → Fin C_col → ℝ) :
    Fin (eqRows f P_pres).length → Fin (posVars f).length → ℝ :=
  fun r j => eqCoeff val (eqRows f P_pres)[r] (posVars f)[j]

/-- Spread a vector indexed by the unknowns `vars` over all pairs `(cell, color)`. -/
def scatter (vars : List (Fin m × Fin C_col)) (v : Fin vars.length → ℝ) :
    Fin m → Fin C_col → ℝ :=
  fun c d => ∑ j : Fin vars.length, if vars[j] = (c, d) then v j else 0

theorem mem_posVars {f : Fin m → Fin C_col → ℝ} {x : Fin m × Fin C_col} :
    x ∈ posVars f ↔ x.1 ∈ freeCells f ∧ 0 < f x.1 x.2 := by
  obtain ⟨a, b⟩ := x
  simp [posVars, allVars, List.mem_product]

theorem posVars_nodup (f : Fin m → Fin C_col → ℝ) : (posVars f).Nodup :=
  ((List.nodup_finRange m).product (List.nodup_finRange C_col)).filter _

theorem length_filter_finRange_mem {n : ℕ} (s : Finset (Fin n)) :
    ((List.finRange n).filter fun x => decide (x ∈ s)).length = s.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext x
  simp

/-- The system has `(freeCells f).card + P_pres.card * C_col` equations. -/
theorem eqRows_length (f : Fin m → Fin C_col → ℝ) (P_pres : Finset (Fin k)) :
    (eqRows f P_pres).length = (freeCells f).card + P_pres.card * C_col := by
  simp only [eqRows, List.length_append, List.length_map, List.length_product,
    length_filter_finRange_mem, List.length_finRange]

/-- Every free cell has at least two positive fractions, so there are at least twice as many
unknowns as free cells. -/
theorem two_mul_card_freeCells_le (f : Fin m → Fin C_col → ℝ) :
    2 * (freeCells f).card ≤ (posVars f).length := by
  rw [← List.toFinset_card_of_nodup (posVars_nodup f)]
  have hset : (posVars f).toFinset =
      (freeCells f ×ˢ (univ : Finset (Fin C_col))).filter (fun x => 0 < f x.1 x.2) := by
    ext x
    simp [mem_posVars]
  rw [hset, Finset.card_filter, Finset.sum_product, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c hc
  rw [← Finset.card_filter]
  exact mem_freeCells.1 hc

theorem sum_mul_scatter (vars : List (Fin m × Fin C_col)) (v : Fin vars.length → ℝ)
    (g : Fin m × Fin C_col → ℝ) :
    ∑ x : Fin m × Fin C_col, g x * scatter vars v x.1 x.2 =
      ∑ j : Fin vars.length, g vars[j] * v j := by
  simp only [scatter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Prod.mk.eta, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_eqCoeff_inl (val : Fin k → Fin m → ℝ) (vars : List (Fin m × Fin C_col))
    (v : Fin vars.length → ℝ) (c' : Fin m) :
    ∑ j : Fin vars.length, eqCoeff val (Sum.inl c') vars[j] * v j =
      ∑ d, scatter vars v c' d := by
  rw [← sum_mul_scatter vars v (fun x => eqCoeff val (Sum.inl c') x), Fintype.sum_prod_type]
  simp [eqCoeff]

theorem sum_eqCoeff_inr (val : Fin k → Fin m → ℝ) (vars : List (Fin m × Fin C_col))
    (v : Fin vars.length → ℝ) (i : Fin k) (d' : Fin C_col) :
    ∑ j : Fin vars.length, eqCoeff val (Sum.inr (i, d')) vars[j] * v j =
      ∑ c, val i c * scatter vars v c d' := by
  rw [← sum_mul_scatter vars v (fun x => eqCoeff val (Sum.inr (i, d')) x),
    Fintype.sum_prod_type]
  simp [eqCoeff]

theorem scatter_eq_zero_of_not_mem {vars : List (Fin m × Fin C_col)} (v : Fin vars.length → ℝ)
    {c : Fin m} {d : Fin C_col} (h : (c, d) ∉ vars) : scatter vars v c d = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right_iff.2 (fun hj => absurd (hj ▸ List.getElem_mem j.2) h)

theorem scatter_getElem {vars : List (Fin m × Fin C_col)} (hnd : vars.Nodup)
    (v : Fin vars.length → ℝ) (j₀ : Fin vars.length) :
    scatter vars v vars[j₀].1 vars[j₀].2 = v j₀ := by
  unfold scatter
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hj)
    rw [Prod.mk.eta] at h
    simp only [Fin.getElem_fin] at h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  · simp

/-! ## One elimination step -/

/-- The conditions on a direction `δ` of the elimination step: it is supported on the positive
fractions of free cells, it is nonzero, it keeps each cell's sum of fractions, and it keeps the
color values of the preserved buyers. -/
structure IsElimDirection (f : Fin m → Fin C_col → ℝ) (val : Fin k → Fin m → ℝ)
    (P_pres : Finset (Fin k)) (δ : Fin m → Fin C_col → ℝ) : Prop where
  supp : ∀ c d, δ c d ≠ 0 → c ∈ freeCells f ∧ 0 < f c d
  ne_zero : ∃ c d, δ c d ≠ 0
  cell_sum : ∀ c, ∑ d, δ c d = 0
  pres : ∀ i ∈ P_pres, ∀ d, ∑ c, val i c * δ c d = 0

/-- A nonzero kernel vector of `sysMatrix` gives a direction of the elimination step. -/
theorem kernel_isElimDirection (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    (f : Fin m → Fin C_col → ℝ) (v : Fin (posVars f).length → ℝ) (hv : ∃ j, v j ≠ 0)
    (hker : ∀ r, ∑ j, sysMatrix val P_pres f r j * v j = 0) :
    IsElimDirection f val P_pres (scatter (posVars f) v) := by
  have hrow : ∀ ρ ∈ eqRows f P_pres, ∑ j : Fin (posVars f).length,
      eqCoeff val ρ (posVars f)[j] * v j = 0 := by
    intro ρ hρ
    obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.1 hρ
    have := hker ⟨n, hn⟩
    simpa [sysMatrix, hget] using this
  have hsupp : ∀ c d, scatter (posVars f) v c d ≠ 0 → c ∈ freeCells f ∧ 0 < f c d := by
    intro c d h
    by_contra hcon
    exact h (scatter_eq_zero_of_not_mem v (fun hmem => hcon (mem_posVars.1 hmem)))
  refine ⟨hsupp, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hv
    exact ⟨(posVars f)[j].1, (posVars f)[j].2, by rw [scatter_getElem (posVars_nodup f)]; exact hj⟩
  · intro c
    by_cases hc : c ∈ freeCells f
    · rw [← sum_eqCoeff_inl val (posVars f) v c]
      exact hrow _ (by simp [eqRows, hc])
    · exact Finset.sum_eq_zero (fun d _ => by
        by_contra h
        exact hc (hsupp c d h).1)
  · intro i hi d
    rw [← sum_eqCoeff_inr val (posVars f) v i d]
    exact hrow _ (by simp [eqRows, hi])

/-- A nonzero direction whose sum on each cell vanishes has a negative entry. -/
theorem exists_neg_of_isElimDirection {f : Fin m → Fin C_col → ℝ} {val : Fin k → Fin m → ℝ}
    {P_pres : Finset (Fin k)} {δ : Fin m → Fin C_col → ℝ} (hδ : IsElimDirection f val P_pres δ) :
    ∃ c d, δ c d < 0 := by
  obtain ⟨c, d, hcd⟩ := hδ.ne_zero
  rcases lt_or_gt_of_ne hcd with h | h
  · exact ⟨c, d, h⟩
  · by_contra hcon
    push Not at hcon
    have hpos : 0 < ∑ d, δ c d :=
      Finset.sum_pos' (fun d _ => hcon c d) ⟨d, Finset.mem_univ _, h⟩
    rw [hδ.cell_sum c] at hpos
    exact lt_irrefl _ hpos

/-- The step along `δ` at which the fraction `x` vanishes. -/
def elimRatio (f δ : Fin m → Fin C_col → ℝ) (x : Fin m × Fin C_col) : ℝ :=
  f x.1 x.2 / -δ x.1 x.2

/-- The pairs `(cell, color)` where `δ` is negative. -/
def negVars (δ : Fin m → Fin C_col → ℝ) : List (Fin m × Fin C_col) :=
  (allVars m C_col).filter fun x => decide (δ x.1 x.2 < 0)

/-- The largest step `t_star` along `δ` that keeps every fraction nonnegative, namely the least
`elimRatio f δ x` over the negative entries `x` of `δ` (and `0` if there is none). -/
def elimStepSize (f δ : Fin m → Fin C_col → ℝ) : ℝ :=
  match (negVars δ).argmin (elimRatio f δ) with
  | none => 0
  | some x => elimRatio f δ x

/-- One elimination step: move the fractions along `δ` by `elimStepSize f δ`. -/
def elimStep (f δ : Fin m → Fin C_col → ℝ) : Fin m → Fin C_col → ℝ :=
  fun c d => f c d + elimStepSize f δ * δ c d

/-- The number of positive fractions. -/
def posCount (f : Fin m → Fin C_col → ℝ) : ℕ :=
  (univ.filter fun x : Fin m × Fin C_col => 0 < f x.1 x.2).card

theorem posCount_le (f : Fin m → Fin C_col → ℝ) : posCount f ≤ m * C_col := by
  unfold posCount
  simpa using Finset.card_le_univ (univ.filter fun x : Fin m × Fin C_col => 0 < f x.1 x.2)

/-- Without positive fractions there is no free cell. -/
theorem freeCells_eq_empty_of_posCount_eq_zero {f : Fin m → Fin C_col → ℝ}
    (h : posCount f = 0) : freeCells f = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  obtain ⟨d₁, -, -, h₁, -⟩ := isFreeCell_iff.1 (mem_freeCells.1 hc)
  unfold posCount at h
  rw [Finset.card_eq_zero] at h
  have hmem : (c, d₁) ∈ univ.filter (fun x : Fin m × Fin C_col => 0 < f x.1 x.2) := by
    simp [h₁]
  rw [h] at hmem
  simp at hmem

theorem elimStepSize_spec (f : Fin m → Fin C_col → ℝ) {δ : Fin m → Fin C_col → ℝ}
    (hneg : ∃ c d, δ c d < 0) :
    ∃ x : Fin m × Fin C_col, δ x.1 x.2 < 0 ∧ elimStepSize f δ = elimRatio f δ x ∧
      ∀ y : Fin m × Fin C_col, δ y.1 y.2 < 0 → elimStepSize f δ ≤ elimRatio f δ y := by
  obtain ⟨c, d, hcd⟩ := hneg
  have hmemN : ∀ y : Fin m × Fin C_col, y ∈ negVars δ ↔ δ y.1 y.2 < 0 := by
    rintro ⟨a, b⟩
    simp [negVars, allVars, List.mem_product]
  rcases hx : (negVars δ).argmin (elimRatio f δ) with _ | x
  · rw [List.argmin_eq_none] at hx
    have := (hmemN (c, d)).2 hcd
    rw [hx] at this
    simp at this
  · have hxneg : δ x.1 x.2 < 0 := (hmemN x).1 (List.argmin_mem hx)
    have hsz : elimStepSize f δ = elimRatio f δ x := by simp [elimStepSize, hx]
    refine ⟨x, hxneg, hsz, fun y hy => ?_⟩
    rw [hsz]
    exact not_lt.1 (List.not_lt_of_mem_argmin ((hmemN y).2 hy) hx)

section ElimStep

variable {f : Fin m → Fin C_col → ℝ} {val : Fin k → Fin m → ℝ} {P_pres : Finset (Fin k)}
  {δ : Fin m → Fin C_col → ℝ}

/-- The step `t_star` is positive. -/
theorem elimStepSize_pos (hδ : IsElimDirection f val P_pres δ) : 0 < elimStepSize f δ := by
  obtain ⟨x, hxneg, hsz, -⟩ := elimStepSize_spec f (exists_neg_of_isElimDirection hδ)
  rw [hsz]
  exact div_pos (hδ.supp x.1 x.2 hxneg.ne).2 (neg_pos.2 hxneg)

/-- The step keeps the fractions valid. -/
theorem elimStep_valid (hf : IsValidFractions f) (hδ : IsElimDirection f val P_pres δ) :
    IsValidFractions (elimStep f δ) := by
  obtain ⟨x, hxneg, hsz, hmin⟩ := elimStepSize_spec f (exists_neg_of_isElimDirection hδ)
  have ht := elimStepSize_pos hδ
  refine ⟨fun c d => ?_, fun c => ?_⟩
  · simp only [elimStep]
    by_cases hcd : δ c d < 0
    · have h1 := hmin (c, d) hcd
      have h2 : elimStepSize f δ * -δ c d ≤ f c d :=
        (le_div_iff₀ (neg_pos.2 hcd)).1 h1
      linarith
    · exact add_nonneg (hf.1 c d) (mul_nonneg ht.le (not_lt.1 hcd))
  · simp only [elimStep, Finset.sum_add_distrib, ← Finset.mul_sum, hδ.cell_sum c, hf.2 c]
    ring

/-- At a pair `x` attaining the least ratio, the positive fraction `f x.1 x.2` vanishes exactly,
since `f x.1 x.2 + (f x.1 x.2 / -δ x.1 x.2) * δ x.1 x.2 = 0`. -/
theorem exists_elimStep_eq_zero (hδ : IsElimDirection f val P_pres δ) :
    ∃ x : Fin m × Fin C_col, 0 < f x.1 x.2 ∧ elimStep f δ x.1 x.2 = 0 := by
  obtain ⟨x, hxneg, hsz, -⟩ := elimStepSize_spec f (exists_neg_of_isElimDirection hδ)
  refine ⟨x, (hδ.supp x.1 x.2 hxneg.ne).2, ?_⟩
  have hne : δ x.1 x.2 ≠ 0 := hxneg.ne
  simp only [elimStep, hsz, elimRatio]
  field_simp
  ring

/-- The step makes at least one positive fraction vanish, and makes no fraction positive. -/
theorem elimStep_posCount_lt (hδ : IsElimDirection f val P_pres δ) :
    posCount (elimStep f δ) < posCount f := by
  obtain ⟨x, hxpos, hx0⟩ := exists_elimStep_eq_zero hδ
  unfold posCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxpos
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0]
      exact lt_irrefl 0
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases h0 : δ y.1 y.2 = 0
    · simpa [elimStep, h0] using hy
    · exact (hδ.supp _ _ h0).2

/-- The step changes no cell that is not free. -/
theorem elimStep_eq_of_not_mem (hδ : IsElimDirection f val P_pres δ) :
    ∀ c ∉ freeCells f, ∀ d, elimStep f δ c d = f c d := by
  intro c hc d
  have h0 : δ c d = 0 := by
    by_contra h
    exact hc (hδ.supp c d h).1
  simp [elimStep, h0]

/-- The step creates no free cell. -/
theorem freeCells_elimStep_subset (hδ : IsElimDirection f val P_pres δ) :
    freeCells (elimStep f δ) ⊆ freeCells f :=
  freeCells_subset_of_eq_off (elimStep_eq_of_not_mem hδ)

/-- The step keeps the color values of the preserved buyers. -/
theorem elimStep_colorVal (hδ : IsElimDirection f val P_pres δ) :
    ∀ i ∈ P_pres, ∀ d, colorVal val (elimStep f δ) i d = colorVal val f i d := by
  intro i hi d
  simp only [colorVal, elimStep, mul_add, Finset.sum_add_distrib]
  have h : ∑ c, val i c * (elimStepSize f δ * δ c d) =
      elimStepSize f δ * ∑ c, val i c * δ c d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  rw [h, hδ.pres i hi d, mul_zero, add_zero]

end ElimStep

/-! ## The reduction loop -/

/-- The reduction loop with `fuel` rounds. Each round runs Gaussian elimination on the current
system, and stops if the columns are independent. Otherwise it performs one elimination step
along the kernel vector. -/
def reduceLoop (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k)) :
    ℕ → (Fin m → Fin C_col → ℝ) → (Fin m → Fin C_col → ℝ)
  | 0, f => f
  | n + 1, f =>
    match gaussKernel (sysMatrix val P_pres f) with
    | none => f
    | some v => reduceLoop val P_pres n (elimStep f (scatter (posVars f) v))

/-- The reduction of the fractions, with at most `m * C_col` rounds. Each elimination step makes
a positive fraction vanish, so if all rounds perform a step, no positive fraction and hence no
free cell remains (see `reduceFractions_spec`). -/
def reduceFractions (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    (f : Fin m → Fin C_col → ℝ) : Fin m → Fin C_col → ℝ :=
  reduceLoop val P_pres (m * C_col) f

theorem reduceLoop_spec (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    (f₀ : Fin m → Fin C_col → ℝ) :
    ∀ (n : ℕ) (f : Fin m → Fin C_col → ℝ), IsValidFractions f →
      (∀ c ∉ freeCells f₀, ∀ d, f c d = f₀ c d) →
      (∀ i ∈ P_pres, ∀ d, colorVal val f i d = colorVal val f₀ i d) →
      IsValidFractions (reduceLoop val P_pres n f) ∧
      (∀ c ∉ freeCells f₀, ∀ d, reduceLoop val P_pres n f c d = f₀ c d) ∧
      (∀ i ∈ P_pres, ∀ d, colorVal val (reduceLoop val P_pres n f) i d = colorVal val f₀ i d) ∧
      (gaussKernel (sysMatrix val P_pres (reduceLoop val P_pres n f)) = none ∨
        posCount (reduceLoop val P_pres n f) + n ≤ posCount f)
  | 0, f, hf, hfix, hpres => by
    simp only [reduceLoop]
    exact ⟨hf, hfix, hpres, Or.inr (by simp)⟩
  | n + 1, f, hf, hfix, hpres => by
    rcases hk : gaussKernel (sysMatrix val P_pres f) with _ | v
    · have heq : reduceLoop val P_pres (n + 1) f = f := by simp [reduceLoop, hk]
      rw [heq]
      exact ⟨hf, hfix, hpres, Or.inl hk⟩
    · have heq : reduceLoop val P_pres (n + 1) f =
          reduceLoop val P_pres n (elimStep f (scatter (posVars f) v)) := by
        simp [reduceLoop, hk]
      obtain ⟨hv, hker⟩ := gaussKernel_some hk
      have hδ := kernel_isElimDirection val P_pres f v hv hker
      have hsub : freeCells f ⊆ freeCells f₀ := freeCells_subset_of_eq_off hfix
      have hfix' : ∀ c ∉ freeCells f₀, ∀ d,
          elimStep f (scatter (posVars f) v) c d = f₀ c d := by
        intro c hc d
        rw [elimStep_eq_of_not_mem hδ c (fun h => hc (hsub h)) d, hfix c hc d]
      have hpres' : ∀ i ∈ P_pres, ∀ d,
          colorVal val (elimStep f (scatter (posVars f) v)) i d = colorVal val f₀ i d := by
        intro i hi d
        rw [elimStep_colorVal hδ i hi d, hpres i hi d]
      obtain ⟨h1, h2, h3, h4⟩ :=
        reduceLoop_spec val P_pres f₀ n _ (elimStep_valid hf hδ) hfix' hpres'
      have hlt := elimStep_posCount_lt hδ
      rw [heq]
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h4 | h4
      · exact Or.inl h4
      · right
        omega

/-- **The reduction.** The output fractions are valid, they agree with `f` outside the free cells
of `f`, every preserved buyer keeps her color values, and at most `P_pres.card * C_col` free cells
remain. Indeed, the columns of the final system are independent, so the number of positive
fractions on free cells is at most the number `(freeCells f_out).card + P_pres.card * C_col` of
equations. And every free cell has at least two positive fractions. -/
theorem reduceFractions_spec (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    {f : Fin m → Fin C_col → ℝ} (hf : IsValidFractions f) :
    IsValidFractions (reduceFractions val P_pres f) ∧
    (freeCells (reduceFractions val P_pres f)).card ≤ P_pres.card * C_col ∧
    (∀ c ∉ freeCells f, ∀ d, reduceFractions val P_pres f c d = f c d) ∧
    (∀ i ∈ P_pres, ∀ d, colorVal val (reduceFractions val P_pres f) i d = colorVal val f i d) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    reduceLoop_spec val P_pres f (m * C_col) f hf (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  unfold reduceFractions
  refine ⟨h1, ?_, h2, h3⟩
  rcases h4 with h4 | h4
  · have hle := gaussKernel_none_le h4
    rw [eqRows_length] at hle
    have h2c := two_mul_card_freeCells_le (reduceLoop val P_pres (m * C_col) f)
    omega
  · have hpc : posCount (reduceLoop val P_pres (m * C_col) f) = 0 := by
      have := posCount_le f
      omega
    rw [freeCells_eq_empty_of_posCount_eq_zero hpc, Finset.card_empty]
    exact Nat.zero_le _

/-- **Change of an unpaired buyer.** Suppose `f'` agrees with `f` outside the free cells of `f`,
and the representative `r₀` keeps her color values. Then on every color, buyer `i` changes by at
most the `ℓ₁` distance between `i` and `r₀` on the free cells of `f`. -/
theorem colorVal_sub_le_l1DiffOn {f f' : Fin m → Fin C_col → ℝ} (hf : IsValidFractions f)
    (hf' : IsValidFractions f') (hfix : ∀ c ∉ freeCells f, ∀ d, f' c d = f c d)
    (val : Fin k → Fin m → ℝ) {r₀ : Fin k}
    (hrep : ∀ d, colorVal val f' r₀ d = colorVal val f r₀ d) (i : Fin k) (d : Fin C_col) :
    |colorVal val f' i d - colorVal val f i d| ≤ l1DiffOn (freeCells f) val i r₀ := by
  have h1 : colorVal val f' i d - colorVal val f i d =
      ∑ c, (val i c - val r₀ c) * (f' c d - f c d) := by
    have h0 := hrep d
    simp only [colorVal] at h0 ⊢
    have : ∑ c, (val i c - val r₀ c) * (f' c d - f c d) =
        (∑ c, val i c * f' c d - ∑ c, val i c * f c d) -
          (∑ c, val r₀ c * f' c d - ∑ c, val r₀ c * f c d) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [this, h0]
    ring
  have h2 : ∑ c, (val i c - val r₀ c) * (f' c d - f c d) =
      ∑ c ∈ freeCells f, (val i c - val r₀ c) * (f' c d - f c d) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    rw [hfix c hc d]
    ring
  have hdiff : ∀ c, |f' c d - f c d| ≤ 1 := by
    intro c
    rw [abs_sub_le_iff]
    constructor
    · linarith [hf'.le_one c d, hf.1 c d]
    · linarith [hf.le_one c d, hf'.1 c d]
  rw [h1, h2]
  calc |∑ c ∈ freeCells f, (val i c - val r₀ c) * (f' c d - f c d)|
      ≤ ∑ c ∈ freeCells f, |(val i c - val r₀ c) * (f' c d - f c d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ freeCells f, |val i c - val r₀ c| := by
        apply Finset.sum_le_sum
        intro c _
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hdiff c)

/-- **Unpaired buyer error bound.** A buyer whose values on the free cells are `xi`-close in `ℓ₁`
to a preserved representative changes by at most `xi` on each color. -/
theorem reduceFractions_colorVal_sub_le (val : Fin k → Fin m → ℝ) (P_pres : Finset (Fin k))
    {f : Fin m → Fin C_col → ℝ} (hf : IsValidFractions f) {xi : ℝ} {i r₀ : Fin k}
    (hr₀ : r₀ ∈ P_pres) (hl1 : l1DiffOn (freeCells f) val i r₀ ≤ xi) (d : Fin C_col) :
    |colorVal val (reduceFractions val P_pres f) i d - colorVal val f i d| ≤ xi := by
  obtain ⟨h1, -, h3, h4⟩ := reduceFractions_spec val P_pres hf
  exact (colorVal_sub_le_l1DiffOn hf h1 h3 val (h4 r₀ hr₀) i d).trans hl1

/-! ## One round of the rounding attempt -/

/-- The first unpaired buyer of `C_set`, if any. -/
def unpairedRep (C_set : Finset (Fin k)) (pairs : List (Fin k × Fin k)) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (i ∈ C_set ∧ i ∉ endpoints pairs)

/-- The preserved buyers: every positive buyer outside `C_set`, both buyers of every pair, and
one unpaired buyer of `C_set` if any remain. -/
def presBuyers (posBuyers C_set : Finset (Fin k)) (pairs : List (Fin k × Fin k)) :
    Finset (Fin k) :=
  (posBuyers \ C_set) ∪ (endpoints pairs).toFinset ∪ (unpairedRep C_set pairs).toFinset

theorem unpairedRep_some {C_set : Finset (Fin k)} {pairs : List (Fin k × Fin k)} {r : Fin k}
    (h : unpairedRep C_set pairs = some r) : r ∈ C_set ∧ r ∉ endpoints pairs := by
  simpa using List.find?_some h

theorem unpairedRep_exists {C_set : Finset (Fin k)} {pairs : List (Fin k × Fin k)} {i : Fin k}
    (hi : i ∈ C_set) (hi' : i ∉ endpoints pairs) : ∃ r, unpairedRep C_set pairs = some r := by
  rcases h : unpairedRep C_set pairs with _ | r
  · have := List.find?_eq_none.1 h i (List.mem_finRange i)
    simp [hi, hi'] at this
  · exact ⟨r, rfl⟩

theorem card_presBuyers_le (posBuyers C_set : Finset (Fin k)) (pairs : List (Fin k × Fin k)) :
    (presBuyers posBuyers C_set pairs).card ≤ (posBuyers \ C_set).card + 2 * pairs.length + 1 := by
  unfold presBuyers
  have h1 : (endpoints pairs).toFinset.card ≤ 2 * pairs.length :=
    (List.toFinset_card_le _).trans (length_endpoints pairs).le
  have h2 : (unpairedRep C_set pairs).toFinset.card ≤ 1 := by
    cases unpairedRep C_set pairs <;> simp
  have h3 := Finset.card_union_le ((posBuyers \ C_set) ∪ (endpoints pairs).toFinset)
    (unpairedRep C_set pairs).toFinset
  have h4 := Finset.card_union_le (posBuyers \ C_set) (endpoints pairs).toFinset
  omega

/-- One round of the rounding attempt: the greedy pairing, followed by the reduction with the
preserved buyers if the budget does not overrun. -/
def attemptRound (posBuyers C_set : Finset (Fin k)) (val : Fin k → Fin m → ℝ)
    (f : Fin m → Fin C_col → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k)) :
    List (Fin k × Fin k) × Option (Fin m → Fin C_col → ℝ) :=
  let pairs := greedyPair C_set f val xi w initPairs
  if w < pairs.length then (pairs, none)
  else (pairs, some (reduceFractions val (presBuyers posBuyers C_set pairs) f))

/-- The pairs of the round are those of the greedy pairing. -/
theorem attemptRound_fst (posBuyers C_set : Finset (Fin k)) (val : Fin k → Fin m → ℝ)
    (f : Fin m → Fin C_col → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k)) :
    (attemptRound posBuyers C_set val f xi w initPairs).1 =
      greedyPair C_set f val xi w initPairs := by
  by_cases hc : w < (greedyPair C_set f val xi w initPairs).length <;> simp [attemptRound, hc]

/-- **An overrun of the round.** The round stops with exactly `w + 1` disjoint pairs in `C_set`,
which extend `initPairs` by pairs that disagree by more than `xi`. -/
theorem attemptRound_overrun (posBuyers C_set : Finset (Fin k)) (val : Fin k → Fin m → ℝ)
    (f : Fin m → Fin C_col → ℝ) (xi : ℝ) (w : ℕ) (initPairs : List (Fin k × Fin k))
    (hinit : PairsIn C_set initPairs) (hw : initPairs.length ≤ w)
    (h : (attemptRound posBuyers C_set val f xi w initPairs).2 = none) :
    PairsIn C_set (attemptRound posBuyers C_set val f xi w initPairs).1 ∧
    (∃ new, (attemptRound posBuyers C_set val f xi w initPairs).1 = initPairs ++ new ∧
        ∀ p ∈ new, p.1 < p.2 ∧ xi < l1DiffOn (freeCells f) val p.1 p.2) ∧
    (attemptRound posBuyers C_set val f xi w initPairs).1.length = w + 1 ∧
    2 * (w + 1) ≤ C_set.card := by
  obtain ⟨hin, hnew, hlen⟩ := greedyPair_spec C_set f val xi w initPairs hinit hw
  have hw' : w < (greedyPair C_set f val xi w initPairs).length := by
    by_contra hcon
    simp [attemptRound, hcon] at h
  have hfst := attemptRound_fst posBuyers C_set val f xi w initPairs
  have hlen' : (greedyPair C_set f val xi w initPairs).length = w + 1 := by
    rcases hlen with hlen | hlen
    · exact hlen
    · omega
  rw [hfst]
  refine ⟨hin, hnew, hlen', ?_⟩
  rw [← hlen']
  exact hin.two_mul_length_le

/-- **A successful round.** The budget is respected, the output fractions are valid and agree
with `f` outside its free cells, at most `((posBuyers \ C_set).card + 2 * w + 1) * C_col` free
cells remain, every positive buyer outside `C_set` and every paired buyer keeps her color values
exactly, and every buyer of `C_set` changes by at most `xi` on each color. -/
theorem attemptRound_success (posBuyers C_set : Finset (Fin k)) (val : Fin k → Fin m → ℝ)
    {f : Fin m → Fin C_col → ℝ} (hf : IsValidFractions f) {xi : ℝ} (hxi : 0 ≤ xi) (w : ℕ)
    (initPairs : List (Fin k × Fin k)) (hinit : PairsIn C_set initPairs)
    (hw : initPairs.length ≤ w) {f_out : Fin m → Fin C_col → ℝ}
    (h : (attemptRound posBuyers C_set val f xi w initPairs).2 = some f_out) :
    PairsIn C_set (attemptRound posBuyers C_set val f xi w initPairs).1 ∧
    (∃ new, (attemptRound posBuyers C_set val f xi w initPairs).1 = initPairs ++ new ∧
        ∀ p ∈ new, p.1 < p.2 ∧ xi < l1DiffOn (freeCells f) val p.1 p.2) ∧
    (attemptRound posBuyers C_set val f xi w initPairs).1.length ≤ w ∧
    IsValidFractions f_out ∧
    (freeCells f_out).card ≤ ((posBuyers \ C_set).card + 2 * w + 1) * C_col ∧
    (∀ c ∉ freeCells f, ∀ d, f_out c d = f c d) ∧
    (∀ i ∈ posBuyers \ C_set, ∀ d, colorVal val f_out i d = colorVal val f i d) ∧
    (∀ i ∈ endpoints (attemptRound posBuyers C_set val f xi w initPairs).1, ∀ d,
      colorVal val f_out i d = colorVal val f i d) ∧
    (∀ i ∈ C_set, ∀ d, |colorVal val f_out i d - colorVal val f i d| ≤ xi) := by
  obtain ⟨hin, hnew, hlen⟩ := greedyPair_spec C_set f val xi w initPairs hinit hw
  set pairs := greedyPair C_set f val xi w initPairs with hpairs
  have hw' : ¬ w < pairs.length := by
    intro hcon
    simp [attemptRound, ← hpairs, hcon] at h
  have hfst : (attemptRound posBuyers C_set val f xi w initPairs).1 = pairs :=
    attemptRound_fst posBuyers C_set val f xi w initPairs
  have hout : f_out = reduceFractions val (presBuyers posBuyers C_set pairs) f := by
    simp only [attemptRound, ← hpairs, hw', ite_false, Option.some.injEq] at h
    exact h.symm
  have hclose : ∀ i ∈ C_set, ∀ j ∈ C_set, i ∉ endpoints pairs → j ∉ endpoints pairs →
      l1DiffOn (freeCells f) val i j ≤ xi := by
    intro i hi j hj hi' hj'
    rcases hlen with hlen | ⟨-, hlen⟩
    · omega
    · by_cases hij : i = j
      · rw [hij, l1DiffOn_self]
        exact hxi
      · exact hlen i hi j hj hi' hj' hij
  obtain ⟨hv, hcard, hfix, hpres⟩ :=
    reduceFractions_spec val (presBuyers posBuyers C_set pairs) hf
  rw [← hout] at hv hcard hfix hpres
  have hPcard := card_presBuyers_le posBuyers C_set pairs
  have hplen : pairs.length ≤ w := by omega
  rw [hfst]
  refine ⟨hin, hnew, hplen, hv, ?_, hfix, ?_, ?_, ?_⟩
  · calc (freeCells f_out).card ≤ (presBuyers posBuyers C_set pairs).card * C_col := hcard
      _ ≤ ((posBuyers \ C_set).card + 2 * w + 1) * C_col := by
        apply Nat.mul_le_mul_right
        omega
  · intro i hi d
    exact hpres i (by simp [presBuyers, hi]) d
  · intro i hi d
    exact hpres i (by simp [presBuyers, hi]) d
  · intro i hi d
    by_cases hpi : i ∈ endpoints pairs
    · rw [hpres i (by simp [presBuyers, hpi]) d, sub_self, abs_zero]
      exact hxi
    · obtain ⟨r, hr⟩ := unpairedRep_exists hi hpi
      obtain ⟨hrC, hrE⟩ := unpairedRep_some hr
      have hrP : r ∈ presBuyers posBuyers C_set pairs := by simp [presBuyers, hr]
      rw [hout]
      exact reduceFractions_colorVal_sub_le val _ hf hrP (hclose i hi r hrC hpi hrE) d

end LeanAlmostCubic.Section2
