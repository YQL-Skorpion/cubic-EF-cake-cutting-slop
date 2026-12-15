import LeanCubic.Model
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 2.1: Ties and Query Grids

This module formalizes Section 2.1 ("Ties and query grids", p. 2, lines 80–103) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*, together with the shared grid,
piecewise-constant valuation, uniform-buyer, and boundary-decomposition interfaces used
throughout Sections 2.2–2.4:

1. **Grids, cells, cell-union lengths `𝓛(P)`, and shortfalls `𝓧(P)`**:
   * `IsGrid` and `Grid`: finite subsets `P ⊆ Cake = [0, 1]` containing `0` and `1`.
   * Sorted grid points `gridPts P = P.sort (· ≤ ·)`, consecutive closed cells `cell P r` and
     open cells `openCell P r`, strict monotonicity, endpoint properties, partition of `[0, 1]`,
     and unit total cell length `∑ r, cellLen P r = 1`.
   * Cell-union length set `gridLengths P` (`𝓛(P)`) and shortfall set `gridShortfalls n P`
     (`𝓧(P) = {n * ℓ - 1 : ℓ ∈ 𝓛(P)}`), including `0, 1 ∈ 𝓛(P)`, `𝓛({0, 1}) = {0, 1}`,
     refinement monotonicity `P₁ ⊆ P₂ → 𝓛(P₁) ⊆ 𝓛(P₂)` and `𝓧(P₁) ⊆ 𝓧(P₂)`, and cardinality
     bounds `≤ 2 ^ (P.card - 1)`.

2. **Piecewise constant densities and uniform valuations**:
   * General nonatomic valuation constructor `CakeValuation.ofMeasure` and extensionality lemmas.
   * Piecewise constant valuations `piecewiseConstValuation P hP d`, exact formula
     `∑ r, d r * volume.real (S ∩ cell P r)`, cumulative value formulas on `[a, b]` and `[0, x]`,
     and strict positivity / strict cumulative monotonicity (`IsPosPiecewiseConst`).
   * `uniformValuation` (Lebesgue measure restricted to `Cake`), equal-valuation tie equality,
     and the uniform-buyer length and shortfall equations (`lb:length`, Eq. (1) and
     `lb:deficit`, Eq. (6)).

3. **Piece boundaries, grid cell ownership, and Lemma 2.2 (`lb:ties`)**:
   * `IsLocallyConstAt` and `IsPieceBoundary` (interior points where the indicator of a piece
     takes distinct constant values immediately to the left and right, disregarding isolated
     endpoints), local left/right dichotomy for every `IsCakeBundle`, and cell-ownership
     decomposition `v.val X = ∑ r ∈ ownedCells P X, v.val (cell P r)` when all boundaries of `X`
     lie in `P`.
   * Robertson–Webb query points `rwQueryPoints P V rs a` and **Lemma 2.2 (`lb:ties`)** via
     local mass transfer preserving all queried intervals, together with superset, twin-pair,
     and uniform-observer corollaries for Section 2.3.
-/

namespace LeanCubic.LowerBound

open Set MeasureTheory Filter Function
open scoped BigOperators ENNReal

section

open scoped Classical

/-! ### 1. Grids, Cells, Cell-Union Lengths `𝓛(P)`, and Shortfalls `𝓧(P)` -/

/-- A grid on `Cake = [0, 1]` is a finite set of coordinates in `[0, 1]` containing `0` and `1`. -/
structure IsGrid (P : Finset ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ P
  one_mem : (1 : ℝ) ∈ P
  subset_cake : ∀ x ∈ P, x ∈ Cake

/-- Bundled grid structure wrapping `pts : Finset ℝ` with `IsGrid pts`. -/
structure Grid where
  pts : Finset ℝ
  isGrid : IsGrid pts

instance : Coe Grid (Finset ℝ) := ⟨Grid.pts⟩

lemma isGrid_pair : IsGrid ({(0 : ℝ), 1} : Finset ℝ) where
  zero_mem := by simp
  one_mem := by simp
  subset_cake := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_cake
    · exact one_mem_cake

lemma IsGrid.insert {P : Finset ℝ} (hP : IsGrid P) {x : ℝ} (hx : x ∈ Cake) :
    IsGrid (insert x P) where
  zero_mem := Finset.mem_insert_of_mem hP.zero_mem
  one_mem := Finset.mem_insert_of_mem hP.one_mem
  subset_cake := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyP
    · exact hx
    · exact hP.subset_cake y hyP

lemma IsGrid.union {P₁ P₂ : Finset ℝ} (h₁ : IsGrid P₁) (h₂ : ∀ x ∈ P₂, x ∈ Cake) :
    IsGrid (P₁ ∪ P₂) where
  zero_mem := Finset.mem_union_left _ h₁.zero_mem
  one_mem := Finset.mem_union_left _ h₁.one_mem
  subset_cake := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact h₁.subset_cake x hx₁
    · exact h₂ x hx₂

lemma IsGrid.union_of_isGrid {P₁ P₂ : Finset ℝ} (h₁ : IsGrid P₁) (h₂ : IsGrid P₂) :
    IsGrid (P₁ ∪ P₂) :=
  h₁.union h₂.subset_cake

lemma IsGrid.nonempty {P : Finset ℝ} (hP : IsGrid P) : P.Nonempty :=
  ⟨0, hP.zero_mem⟩

lemma IsGrid.two_le_card {P : Finset ℝ} (hP : IsGrid P) : 2 ≤ P.card := by
  have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hP.zero_mem
    · exact hP.one_mem
  have hcard : ({(0 : ℝ), 1} : Finset ℝ).card = 2 :=
    Finset.card_pair (by norm_num)
  exact hcard ▸ Finset.card_le_card hsub

/-- The points of `P` sorted in increasing order. -/
noncomputable def gridPts (P : Finset ℝ) : List ℝ :=
  P.sort (· ≤ ·)

@[simp]
lemma gridPts_length (P : Finset ℝ) : (gridPts P).length = P.card :=
  Finset.length_sort _

lemma IsGrid.two_le_gridPts_length {P : Finset ℝ} (hP : IsGrid P) :
    2 ≤ (gridPts P).length := by
  rw [gridPts_length]
  exact hP.two_le_card

lemma gridPts_sortedLT (P : Finset ℝ) : (gridPts P).SortedLT :=
  Finset.sortedLT_sort P

lemma gridPts_nodup (P : Finset ℝ) : (gridPts P).Nodup :=
  Finset.sort_nodup P (· ≤ ·)

@[simp]
lemma mem_gridPts {P : Finset ℝ} {x : ℝ} : x ∈ gridPts P ↔ x ∈ P :=
  Finset.mem_sort (· ≤ ·)

lemma gridPts_getElem_eq_orderEmbOfFin (P : Finset ℝ) (i : ℕ)
    (hi : i < (gridPts P).length) :
    (gridPts P)[i]'hi = P.orderEmbOfFin rfl ⟨i, by simpa using hi⟩ :=
  rfl

lemma gridPts_strictMono (P : Finset ℝ) {i j : ℕ}
    (hij : i < j) (hj : j < (gridPts P).length) :
    (gridPts P)[i]'(lt_trans hij hj) < (gridPts P)[j]'hj := by
  rw [gridPts_getElem_eq_orderEmbOfFin, gridPts_getElem_eq_orderEmbOfFin]
  exact (P.orderEmbOfFin rfl).strictMono hij

lemma gridPts_mono (P : Finset ℝ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (gridPts P).length) :
    (gridPts P)[i]'(lt_of_le_of_lt hij hj) ≤ (gridPts P)[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (gridPts_strictMono P hlt hj).le

lemma gridPts_lt_succ (P : Finset ℝ) (r : ℕ) (hr : r + 1 < (gridPts P).length) :
    (gridPts P)[r]'(Nat.lt_of_succ_lt hr) < (gridPts P)[r + 1]'hr :=
  gridPts_strictMono P (Nat.lt_succ_self r) hr

lemma IsGrid.min'_eq_zero {P : Finset ℝ} (hP : IsGrid P) :
    P.min' hP.nonempty = 0 := by
  apply le_antisymm
  · exact Finset.min'_le P 0 hP.zero_mem
  · exact (Finset.le_min'_iff P hP.nonempty).mpr fun x hx => (hP.subset_cake x hx).1

lemma IsGrid.max'_eq_one {P : Finset ℝ} (hP : IsGrid P) :
    P.max' hP.nonempty = 1 := by
  apply le_antisymm
  · exact (Finset.max'_le_iff P hP.nonempty).mpr fun x hx => (hP.subset_cake x hx).2
  · exact Finset.le_max' P 1 hP.one_mem

lemma IsGrid.gridPts_zero {P : Finset ℝ} (hP : IsGrid P) :
    (gridPts P)[0]'(by have := hP.two_le_gridPts_length; omega) = 0 := by
  have hpos : 0 < (P.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    have := hP.two_le_card
    omega
  change (P.sort)[0]'hpos = 0
  rw [Finset.sorted_zero_eq_min']
  exact hP.min'_eq_zero

lemma IsGrid.gridPts_last {P : Finset ℝ} (hP : IsGrid P) :
    (gridPts P)[P.card - 1]'(by rw [gridPts_length]; have := hP.two_le_card; omega) = 1 := by
  have hlt : (P.sort).length - 1 < (P.sort).length := by
    rw [Finset.length_sort]
    have := hP.two_le_card
    omega
  have heq : P.card - 1 = (P.sort).length - 1 := by rw [Finset.length_sort]
  change (P.sort)[P.card - 1]'(by simpa [heq] using hlt) = 1
  have : (P.sort)[P.card - 1]'(by simpa [heq] using hlt) = (P.sort)[(P.sort).length - 1]'hlt := by
    congr 1
  rw [this, Finset.sorted_last_eq_max']
  exact hP.max'_eq_one

private lemma list_getLast?_eq_getElem {α : Type*} :
    ∀ (l : List α) (hl : 0 < l.length),
      l.getLast? = some (l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one))
  | [], hl => absurd hl (Nat.not_lt_zero 0)
  | [_], _ => rfl
  | _ :: b :: rest, _ => by
      have h1 : (b :: rest).length > 0 := Nat.succ_pos _
      simpa using list_getLast?_eq_getElem (b :: rest) h1

lemma IsGrid.gridPts_head? {P : Finset ℝ} (hP : IsGrid P) :
    (gridPts P).head? = some 0 := by
  have h0 := hP.gridPts_zero
  have hlen := hP.two_le_gridPts_length
  cases h : gridPts P with
  | nil => simp [h] at hlen
  | cons a as =>
      simp only [List.head?_cons, Option.some.injEq]
      simpa [h] using h0

lemma IsGrid.gridPts_getLast? {P : Finset ℝ} (hP : IsGrid P) :
    (gridPts P).getLast? = some 1 := by
  have hpos : 0 < (gridPts P).length := by
    have := hP.two_le_gridPts_length
    omega
  rw [list_getLast?_eq_getElem (gridPts P) hpos]
  congr 1
  have hlast := hP.gridPts_last
  have hidx : (gridPts P).length - 1 = P.card - 1 := by rw [gridPts_length]
  simpa [hidx] using hlast

/-- Number of cells `|P| - 1` of a finite point set `P`. -/
def numCells (P : Finset ℝ) : ℕ :=
  P.card - 1

lemma IsGrid.numCells_pos {P : Finset ℝ} (hP : IsGrid P) : 0 < numCells P := by
  unfold numCells
  have := hP.two_le_card
  omega

lemma IsGrid.numCells_add_one {P : Finset ℝ} (hP : IsGrid P) :
    numCells P + 1 = P.card := by
  unfold numCells
  have := hP.two_le_card
  omega

private lemma fin_numCells_lt_length (P : Finset ℝ) (r : Fin (numCells P)) :
    r.1 < (gridPts P).length := by
  have hr : r.1 < P.card - 1 := r.2
  rw [gridPts_length]
  omega

private lemma fin_numCells_succ_lt_length (P : Finset ℝ) (r : Fin (numCells P)) :
    r.1 + 1 < (gridPts P).length := by
  have hr : r.1 < P.card - 1 := r.2
  rw [gridPts_length]
  omega

/-- Left endpoint `pts[r]` of the `r`-th cell of `P`. -/
noncomputable def cellLeft (P : Finset ℝ) (r : Fin (numCells P)) : ℝ :=
  (gridPts P)[r.1]'(fin_numCells_lt_length P r)

/-- Right endpoint `pts[r + 1]` of the `r`-th cell of `P`. -/
noncomputable def cellRight (P : Finset ℝ) (r : Fin (numCells P)) : ℝ :=
  (gridPts P)[r.1 + 1]'(fin_numCells_succ_lt_length P r)

/-- Closed `r`-th cell `[pts[r], pts[r + 1]]` of `P`. -/
noncomputable def cell (P : Finset ℝ) (r : Fin (numCells P)) : Set ℝ :=
  Set.Icc (cellLeft P r) (cellRight P r)

/-- Open `r`-th cell `(pts[r], pts[r + 1])` of `P`. -/
noncomputable def openCell (P : Finset ℝ) (r : Fin (numCells P)) : Set ℝ :=
  Set.Ioo (cellLeft P r) (cellRight P r)

/-- Length `pts[r + 1] - pts[r]` of the `r`-th cell of `P`. -/
noncomputable def cellLen (P : Finset ℝ) (r : Fin (numCells P)) : ℝ :=
  cellRight P r - cellLeft P r

lemma cellLeft_mem (P : Finset ℝ) (r : Fin (numCells P)) : cellLeft P r ∈ P := by
  rw [← mem_gridPts]
  exact List.getElem_mem _

lemma cellRight_mem (P : Finset ℝ) (r : Fin (numCells P)) : cellRight P r ∈ P := by
  rw [← mem_gridPts]
  exact List.getElem_mem _

lemma cellLeft_lt_cellRight (P : Finset ℝ) (r : Fin (numCells P)) :
    cellLeft P r < cellRight P r :=
  gridPts_lt_succ P r.1 (fin_numCells_succ_lt_length P r)

lemma cellLeft_le_cellRight (P : Finset ℝ) (r : Fin (numCells P)) :
    cellLeft P r ≤ cellRight P r :=
  (cellLeft_lt_cellRight P r).le

lemma cellLen_pos (P : Finset ℝ) (r : Fin (numCells P)) : 0 < cellLen P r :=
  sub_pos.mpr (cellLeft_lt_cellRight P r)

lemma cellLen_nonneg (P : Finset ℝ) (r : Fin (numCells P)) : 0 ≤ cellLen P r :=
  (cellLen_pos P r).le

lemma openCell_subset_cell (P : Finset ℝ) (r : Fin (numCells P)) :
    openCell P r ⊆ cell P r :=
  Set.Ioo_subset_Icc_self

lemma openCell_nonempty (P : Finset ℝ) (r : Fin (numCells P)) :
    (openCell P r).Nonempty :=
  Set.nonempty_Ioo.mpr (cellLeft_lt_cellRight P r)

lemma measurableSet_cell (P : Finset ℝ) (r : Fin (numCells P)) :
    MeasurableSet (cell P r) :=
  measurableSet_Icc

lemma measurableSet_openCell (P : Finset ℝ) (r : Fin (numCells P)) :
    MeasurableSet (openCell P r) :=
  measurableSet_Ioo

lemma cellRight_le_cellLeft_of_lt (P : Finset ℝ) {r₁ r₂ : Fin (numCells P)} (h : r₁ < r₂) :
    cellRight P r₁ ≤ cellLeft P r₂ :=
  gridPts_mono P (Nat.succ_le_of_lt h) (fin_numCells_lt_length P r₂)

lemma pairwise_disjoint_openCell (P : Finset ℝ) :
    Pairwise (fun r₁ r₂ : Fin (numCells P) => Disjoint (openCell P r₁) (openCell P r₂)) := by
  intro r₁ r₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle := cellRight_le_cellLeft_of_lt P hlt
    linarith [hx₁.2, hx₂.1]
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle := cellRight_le_cellLeft_of_lt P hgt
    linarith [hx₂.2, hx₁.1]

lemma disjoint_cell_openCell_of_ne (P : Finset ℝ) {r₁ r₂ : Fin (numCells P)} (hne : r₁ ≠ r₂) :
    Disjoint (cell P r₁) (openCell P r₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle := cellRight_le_cellLeft_of_lt P hlt
    linarith [hx₁.2, hx₂.1]
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle := cellRight_le_cellLeft_of_lt P hgt
    linarith [hx₂.2, hx₁.1]

lemma pairwise_aedisjoint_cell (P : Finset ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    Pairwise (fun r₁ r₂ : Fin (numCells P) => AEDisjoint μ (cell P r₁) (cell P r₂)) := by
  intro r₁ r₂ hne
  have hsub : cell P r₁ ∩ cell P r₂ ⊆ {cellRight P r₁, cellLeft P r₁} := by
    intro x ⟨hx₁, hx₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := cellRight_le_cellLeft_of_lt P hlt
      have heq : x = cellRight P r₁ := le_antisymm hx₁.2 (hle.trans hx₂.1)
      exact Set.mem_insert_iff.mpr (Or.inl heq)
    · have hle := cellRight_le_cellLeft_of_lt P hgt
      have heq : x = cellLeft P r₁ := le_antisymm (hx₂.2.trans hle) hx₁.1
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr heq)
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero μ)

@[simp]
lemma volume_real_cell (P : Finset ℝ) (r : Fin (numCells P)) :
    volume.real (cell P r) = cellLen P r := by
  simp [cell, cellLen, Real.volume_real_Icc_of_le (cellLeft_le_cellRight P r)]

@[simp]
lemma volume_real_openCell (P : Finset ℝ) (r : Fin (numCells P)) :
    volume.real (openCell P r) = cellLen P r := by
  simp [openCell, cellLen, Real.volume_real_Ioo_of_le (cellLeft_le_cellRight P r)]

lemma inter_openCell_ae_eq_inter_cell (P : Finset ℝ) (r : Fin (numCells P))
    (S : Set ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    (S ∩ openCell P r : Set ℝ) =ᵐ[μ] (S ∩ cell P r : Set ℝ) :=
  ae_eq_set_inter (by rfl) Ioo_ae_eq_Icc

lemma measureReal_inter_openCell_eq_cell (P : Finset ℝ) (r : Fin (numCells P))
    (S : Set ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    μ.real (S ∩ openCell P r) = μ.real (S ∩ cell P r) :=
  measureReal_congr (inter_openCell_ae_eq_inter_cell P r S μ)

lemma _root_.LeanCubic.CakeValuation.val_openCell_eq_val_cell (v : CakeValuation) (P : Finset ℝ)
    (r : Fin (numCells P)) :
    v.val (openCell P r) = v.val (cell P r) :=
  measureReal_congr Ioo_ae_eq_Icc

lemma IsGrid.cellLeft_nonneg {P : Finset ℝ} (hP : IsGrid P) (r : Fin (numCells P)) :
    0 ≤ cellLeft P r :=
  (hP.subset_cake _ (cellLeft_mem P r)).1

lemma IsGrid.cellRight_le_one {P : Finset ℝ} (hP : IsGrid P) (r : Fin (numCells P)) :
    cellRight P r ≤ 1 :=
  (hP.subset_cake _ (cellRight_mem P r)).2

lemma IsGrid.cell_subset_cake {P : Finset ℝ} (hP : IsGrid P) (r : Fin (numCells P)) :
    cell P r ⊆ Cake := by
  intro x hx
  exact ⟨(hP.cellLeft_nonneg r).trans hx.1, hx.2.trans (hP.cellRight_le_one r)⟩

lemma IsGrid.openCell_subset_cake {P : Finset ℝ} (hP : IsGrid P) (r : Fin (numCells P)) :
    openCell P r ⊆ Cake :=
  (openCell_subset_cell P r).trans (hP.cell_subset_cake r)

lemma IsGrid.openCell_subset_Ioo {P : Finset ℝ} (hP : IsGrid P) (r : Fin (numCells P)) :
    openCell P r ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  exact ⟨lt_of_le_of_lt (hP.cellLeft_nonneg r) hx.1,
         lt_of_lt_of_le hx.2 (hP.cellRight_le_one r)⟩

lemma disjoint_openCell_grid (P : Finset ℝ) (r : Fin (numCells P)) :
    Disjoint (openCell P r) (P : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hx hxP
  have hx_mem : x ∈ gridPts P := mem_gridPts.mpr hxP
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_mem
  rcases le_or_gt j r.1 with hjle | hjgt
  · have hle : (gridPts P)[j]'hj ≤ cellLeft P r :=
      gridPts_mono P hjle (fin_numCells_lt_length P r)
    linarith [hx.1]
  · have hle : cellRight P r ≤ (gridPts P)[j]'hj :=
      gridPts_mono P (Nat.succ_le_of_lt hjgt) hj
    linarith [hx.2]

/-- The cells `[pts[r], pts[r + 1]]` of a grid `P` cover `Cake = [0, 1]`. -/
lemma IsGrid.iUnion_cell {P : Finset ℝ} (hP : IsGrid P) :
    (⋃ r : Fin (numCells P), cell P r) = Cake := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun r => hP.cell_subset_cake r
  · intro x ⟨hx0, hx1⟩
    let S : Finset (Fin P.card) :=
      Finset.univ.filter fun i : Fin P.card =>
        (gridPts P)[i.1]'(by rw [gridPts_length]; exact i.2) ≤ x
    have h0_lt : 0 < P.card := lt_of_lt_of_le (by norm_num) hP.two_le_card
    have hS_ne : S.Nonempty := by
      refine ⟨⟨0, h0_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [hP.gridPts_zero] using hx0
    let imax := S.max' hS_ne
    have himax_le : (gridPts P)[imax.1]'(by rw [gridPts_length]; exact imax.2) ≤ x :=
      (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    by_cases hlast : imax.1 < numCells P
    · refine Set.mem_iUnion.mpr ⟨⟨imax.1, hlast⟩, ⟨himax_le, ?_⟩⟩
      by_contra hgt
      push Not at hgt
      have hsucc : imax.1 + 1 < P.card := by
        unfold numCells at hlast; omega
      let j : Fin P.card := ⟨imax.1 + 1, hsucc⟩
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
      have hj_le : j ≤ imax := Finset.le_max' S j hj_mem
      exact Nat.not_succ_le_self imax.1 hj_le
    · have himax_eq : imax.1 = P.card - 1 := by
        have := imax.2
        unfold numCells at hlast
        omega
      have hx_ge1 : (1 : ℝ) ≤ x := by
        have hlast_val := hP.gridPts_last
        simpa [himax_eq, hlast_val] using himax_le
      have hx_eq1 : x = 1 := le_antisymm hx1 hx_ge1
      subst hx_eq1
      have hprev_lt : P.card - 2 < numCells P := by
        unfold numCells
        have := hP.two_le_card
        omega
      refine Set.mem_iUnion.mpr ⟨⟨P.card - 2, hprev_lt⟩, ?_⟩
      have hidx : (P.card - 2) + 1 = P.card - 1 := by
        have := hP.two_le_card
        omega
      have hr_eq : cellRight P ⟨P.card - 2, hprev_lt⟩ = 1 := by
        unfold cellRight
        simpa [hidx] using hP.gridPts_last
      exact ⟨(cellLeft_le_cellRight P ⟨P.card - 2, hprev_lt⟩).trans_eq hr_eq, hr_eq.symm.le⟩

/-- The open cells `(pts[r], pts[r + 1])` of a grid `P` partition `Cake \ P`. -/
lemma IsGrid.iUnion_openCell {P : Finset ℝ} (hP : IsGrid P) :
    (⋃ r : Fin (numCells P), openCell P r) = Cake \ (P : Set ℝ) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun r x hx => ⟨hP.openCell_subset_cake r hx, ?_⟩
    exact Set.disjoint_left.mp (disjoint_openCell_grid P r) hx
  · rintro x ⟨hxCake, hxNotP⟩
    rw [← hP.iUnion_cell, Set.mem_iUnion] at hxCake
    obtain ⟨r, hxr⟩ := hxCake
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    exact ⟨lt_of_le_of_ne hxr.1 (fun h => hxNotP (h ▸ cellLeft_mem P r)),
           lt_of_le_of_ne hxr.2 (fun h => hxNotP (h.symm ▸ cellRight_mem P r))⟩

/-- The lengths of the cells of any grid `P` sum to `1`. -/
lemma IsGrid.sum_cellLen {P : Finset ℝ} (hP : IsGrid P) :
    ∑ r : Fin (numCells P), cellLen P r = 1 := by
  let f : ℕ → ℝ := fun i =>
    if hi : i < (gridPts P).length then (gridPts P)[i]'hi else 0
  have hterm : ∀ r : Fin (numCells P), cellLen P r = f (r.1 + 1) - f r.1 := by
    intro r
    have h1 : r.1 < (gridPts P).length := fin_numCells_lt_length P r
    have h2 : r.1 + 1 < (gridPts P).length := fin_numCells_succ_lt_length P r
    dsimp only [cellLen, cellRight, cellLeft, f]
    split_ifs
    rfl
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
  have h0 : 0 < (gridPts P).length := by
    have := hP.two_le_gridPts_length; omega
  have hlast : numCells P < (gridPts P).length := by
    rw [gridPts_length]; unfold numCells; have := hP.two_le_card; omega
  dsimp only [f]
  split_ifs
  rw [hP.gridPts_zero]
  have hlast_eq : (gridPts P)[numCells P]'hlast = 1 := by
    simpa [numCells] using hP.gridPts_last
  rw [hlast_eq, sub_zero]

/-- Any valuation `v : CakeValuation` decomposes additively across the open cells of a grid `P`
for every measurable set `S ⊆ Cake`. -/
lemma _root_.LeanCubic.CakeValuation.val_eq_sum_inter_openCell (v : CakeValuation)
    {P : Finset ℝ} (hP : IsGrid P) {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Cake) :
    v.val S = ∑ r : Fin (numCells P), v.val (S ∩ openCell P r) := by
  have hdecomp : S = (⋃ r : Fin (numCells P), (S ∩ openCell P r)) ∪ (S ∩ (P : Set ℝ)) := by
    rw [← Set.inter_iUnion, hP.iUnion_openCell]
    ext x
    constructor
    · intro hx
      by_cases hxP : x ∈ (P : Set ℝ)
      · exact Or.inr ⟨hx, hxP⟩
      · exact Or.inl ⟨hx, hS_sub hx, hxP⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hnull : v.val (S ∩ (P : Set ℝ)) = 0 := by
    rw [CakeValuation.val, measureReal_eq_zero_iff]
    exact measure_mono_null Set.inter_subset_right (Finset.measure_zero P v.measure)
  have hdisj_outer :
      Disjoint (⋃ r : Fin (numCells P), (S ∩ openCell P r)) (S ∩ (P : Set ℝ)) := by
    rw [← Set.inter_iUnion, hP.iUnion_openCell, Set.disjoint_left]
    intro x ⟨_, _, hxnot⟩ ⟨_, hxP⟩
    exact hxnot hxP
  have hmeas_right : MeasurableSet (S ∩ (P : Set ℝ)) :=
    hS_meas.inter P.measurableSet
  calc
    v.val S
        = v.val (⋃ r : Fin (numCells P), (S ∩ openCell P r)) + v.val (S ∩ (P : Set ℝ)) := by
            conv_lhs => rw [hdecomp]
            exact v.val_union_disjoint hdisj_outer hmeas_right
    _ = v.val (⋃ r : Fin (numCells P), (S ∩ openCell P r)) := by rw [hnull, add_zero]
    _ = ∑ r : Fin (numCells P), v.val (S ∩ openCell P r) := by
          refine measureReal_iUnion_fintype ?_ (fun r => hS_meas.inter (measurableSet_openCell P r))
          intro r₁ r₂ hne
          exact (pairwise_disjoint_openCell P hne).mono Set.inter_subset_right Set.inter_subset_right

/-- Any valuation `v : CakeValuation` decomposes additively across the closed cells of a grid `P`
for every measurable set `S ⊆ Cake`. -/
lemma _root_.LeanCubic.CakeValuation.val_eq_sum_inter_cell (v : CakeValuation)
    {P : Finset ℝ} (hP : IsGrid P) {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Cake) :
    v.val S = ∑ r : Fin (numCells P), v.val (S ∩ cell P r) := by
  rw [v.val_eq_sum_inter_openCell hP hS_meas hS_sub]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact measureReal_inter_openCell_eq_cell P r S v.measure

/-! #### Cell-union lengths `𝓛(P)` and shortfalls `𝓧(P)` -/

/-- `gridLengths P` (`𝓛(P)` in Section 2.1, p. 2) is the finite set of lengths of unions of
cells of `P`. -/
noncomputable def gridLengths (P : Finset ℝ) : Finset ℝ :=
  (Finset.univ : Finset (Finset (Fin (numCells P)))).image
    (fun S => ∑ r ∈ S, cellLen P r)

lemma mem_gridLengths {P : Finset ℝ} {ℓ : ℝ} :
    ℓ ∈ gridLengths P ↔ ∃ S : Finset (Fin (numCells P)), ∑ r ∈ S, cellLen P r = ℓ := by
  simp [gridLengths]

lemma sum_cellLen_mem_gridLengths (P : Finset ℝ) (S : Finset (Fin (numCells P))) :
    (∑ r ∈ S, cellLen P r) ∈ gridLengths P :=
  mem_gridLengths.mpr ⟨S, rfl⟩

lemma zero_mem_gridLengths (P : Finset ℝ) : (0 : ℝ) ∈ gridLengths P :=
  mem_gridLengths.mpr ⟨∅, by simp⟩

lemma IsGrid.one_mem_gridLengths {P : Finset ℝ} (hP : IsGrid P) :
    (1 : ℝ) ∈ gridLengths P :=
  mem_gridLengths.mpr ⟨Finset.univ, hP.sum_cellLen⟩

lemma card_gridLengths_le (P : Finset ℝ) :
    (gridLengths P).card ≤ 2 ^ (P.card - 1) := by
  unfold gridLengths
  calc
    ((Finset.univ : Finset (Finset (Fin (numCells P)))).image
        (fun S => ∑ r ∈ S, cellLen P r)).card
        ≤ (Finset.univ : Finset (Finset (Fin (numCells P)))).card := Finset.card_image_le
    _ = 2 ^ (P.card - 1) := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        rfl

lemma gridLengths_pair :
    gridLengths ({(0 : ℝ), 1} : Finset ℝ) = {0, 1} := by
  let P₀ : Finset ℝ := {(0 : ℝ), 1}
  have hP₀ : IsGrid P₀ := isGrid_pair
  have hcard : P₀.card = 2 := Finset.card_pair (by norm_num)
  have hnum : numCells P₀ = 1 := by simp [numCells, hcard]
  apply Finset.Subset.antisymm
  · intro ℓ hℓ
    obtain ⟨S, rfl⟩ := mem_gridLengths.mp hℓ
    let r₀ : Fin (numCells P₀) := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (numCells P₀))) = {r₀} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext
      have := r.2
      omega
    have hS_sub : S ⊆ {r₀} := huniv ▸ Finset.subset_univ S
    rcases Finset.subset_singleton_iff.mp hS_sub with rfl | rfl
    · simp
    · have hsum1 : ∑ r ∈ ({r₀} : Finset (Fin (numCells P₀))), cellLen P₀ r = 1 := by
        rw [← huniv]
        exact hP₀.sum_cellLen
      rw [hsum1]
      simp
  · intro ℓ hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl
    · exact zero_mem_gridLengths P₀
    · exact hP₀.one_mem_gridLengths

/-! Auxiliary list representation of consecutive lengths for refinement monotonicity `𝓛(P₁) ⊆ 𝓛(P₂)`. -/

private def adjLengths : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: adjLengths (b :: rest)

private noncomputable def sublistSums : List ℝ → Finset ℝ
  | [] => {0}
  | d :: ds => sublistSums ds ∪ (sublistSums ds).image (fun s => d + s)

private lemma zero_mem_sublistSums : ∀ ds : List ℝ, (0 : ℝ) ∈ sublistSums ds
  | [] => by simp [sublistSums]
  | _ :: ds => Finset.mem_union_left _ (zero_mem_sublistSums ds)

private lemma sublistSums_cons_mono {d : ℝ} {ds₁ ds₂ : List ℝ}
    (h : sublistSums ds₁ ⊆ sublistSums ds₂) :
    sublistSums (d :: ds₁) ⊆ sublistSums (d :: ds₂) := by
  simp only [sublistSums]
  exact Finset.union_subset_union h (Finset.image_subset_image h)

private lemma sublistSums_ofFn :
    ∀ (m : ℕ) (f : Fin m → ℝ),
      sublistSums (List.ofFn f) =
        (Finset.univ : Finset (Finset (Fin m))).image (fun S => ∑ r ∈ S, f r)
  | 0, f => by
      ext x
      simp only [List.ofFn_zero, sublistSums, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        exact ⟨∅, by simp⟩
      · rintro ⟨S, rfl⟩
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS
        simp
  | m + 1, f => by
      rw [List.ofFn_succ, sublistSums, sublistSums_ofFn m (fun i => f i.succ)]
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨S', rfl⟩ | ⟨_, ⟨S', rfl⟩, rfl⟩)
        · refine ⟨S'.map (Fin.succEmb m), ?_⟩
          simp
        · refine ⟨insert 0 (S'.map (Fin.succEmb m)), ?_⟩
          rw [Finset.sum_insert]
          · simp
          · simp
      · rintro ⟨S, rfl⟩
        let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.succ ∈ S
        have hrest : S.erase 0 = S'.map (Fin.succEmb m) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_map, Fin.coe_succEmb]
          refine ⟨fun ⟨hne, hj⟩ => ?_, ?_⟩
          · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hne
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨Fin.succ_ne_zero i, (Finset.mem_filter.mp hi).2⟩
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · right
          refine ⟨∑ i ∈ S', f i.succ, ⟨S', rfl⟩, ?_⟩
          have hS : S = insert 0 (S'.map (Fin.succEmb m)) := by
            rw [← hrest, Finset.insert_erase h0]
          conv_rhs => rw [hS]
          rw [Finset.sum_insert (by simp)]
          simp
        · left
          refine ⟨S', ?_⟩
          have hS : S = S'.map (Fin.succEmb m) := by
            rw [← hrest, Finset.erase_eq_of_notMem h0]
          conv_rhs => rw [hS]
          simp

private lemma adjLengths_eq_ofFn :
    ∀ l : List ℝ,
      adjLengths l =
        List.ofFn (fun r : Fin (l.length - 1) =>
          (l[r.1 + 1]'(by omega)) - (l[r.1]'(by omega)))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      simp only [adjLengths, List.length_cons, Nat.add_sub_cancel]
      rw [adjLengths_eq_ofFn (b :: rest), List.ofFn_succ]
      rfl

private lemma gridLengths_eq_sublistSums (P : Finset ℝ) :
    gridLengths P = sublistSums (adjLengths (gridPts P)) := by
  rw [adjLengths_eq_ofFn, sublistSums_ofFn]
  have hlen : (gridPts P).length - 1 = numCells P := by
    rw [gridPts_length]; rfl
  let e : Fin ((gridPts P).length - 1) ≃ Fin (numCells P) := finCongr hlen
  unfold gridLengths
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.map e.symm.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    rfl
  · rintro ⟨S, rfl⟩
    refine ⟨S.map e.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    rfl

private lemma sublistSums_adjLengths_insert :
    ∀ (l₁ : List ℝ) (x : ℝ) (l₂ : List ℝ),
      sublistSums (adjLengths (l₁ ++ l₂)) ⊆ sublistSums (adjLengths (l₁ ++ x :: l₂))
  | [], x, [] => by
      intro z hz
      simp only [List.nil_append, adjLengths, sublistSums, Finset.mem_singleton] at hz
      subst hz
      exact zero_mem_sublistSums _
  | [], x, b :: rest => by
      simp only [List.nil_append, adjLengths, sublistSums]
      exact Finset.subset_union_left
  | [a], x, [] => by
      intro z hz
      simp only [List.cons_append, List.nil_append, adjLengths, sublistSums,
        Finset.mem_singleton] at hz
      subst hz
      exact zero_mem_sublistSums _
  | [a], x, b :: rest => by
      simp only [List.cons_append, List.nil_append, adjLengths, sublistSums]
      intro z hz
      let T := sublistSums (adjLengths (b :: rest))
      change z ∈ T ∪ T.image (fun s => (b - a) + s) at hz
      change z ∈ (T ∪ T.image (fun s => (b - x) + s)) ∪
        (T ∪ T.image (fun s => (b - x) + s)).image (fun s => (x - a) + s)
      rcases Finset.mem_union.mp hz with hzT | hzImg
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzT)
      · obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hzImg
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b - x) + s, ?_, by ring⟩)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hsT, rfl⟩)
  | a :: a' :: rest₁, x, l₂ => by
      simp only [List.cons_append, adjLengths]
      exact sublistSums_cons_mono (sublistSums_adjLengths_insert (a' :: rest₁) x l₂)

/-- Inserting a point into `P` can only enlarge the set of cell-union lengths `𝓛(P)`. -/
lemma gridLengths_subset_insert (P : Finset ℝ) (x : ℝ) :
    gridLengths P ⊆ gridLengths (insert x P) := by
  by_cases hxP : x ∈ P
  · rw [Finset.insert_eq_of_mem hxP]
  · have hx_mem : x ∈ gridPts (insert x P) := by
      rw [mem_gridPts]
      exact Finset.mem_insert_self x P
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hx_mem
    have hsorted_ins : (l₁ ++ x :: l₂).SortedLT := by
      rw [← hsplit]
      exact gridPts_sortedLT (insert x P)
    have hnodup_ins : (l₁ ++ x :: l₂).Nodup := by
      rw [← hsplit]
      exact gridPts_nodup (insert x P)
    have hsub : (l₁ ++ l₂).Sublist (l₁ ++ x :: l₂) :=
      (List.Sublist.cons x (List.Sublist.refl l₂)).append_left l₁
    have hsorted_P : (l₁ ++ l₂).SortedLT :=
      (hsorted_ins.pairwise.sublist hsub).sortedLT
    have hx_not_l₁₂ : x ∉ l₁ ++ l₂ := by
      have hperm := List.perm_middle (l₁ := l₁) (l₂ := l₂) (a := x)
      have hnd : (x :: (l₁ ++ l₂)).Nodup := hperm.nodup_iff.mp hnodup_ins
      exact (List.nodup_cons.mp hnd).1
    have hpts_eq : gridPts P = l₁ ++ l₂ := by
      refine (gridPts_sortedLT P).eq_of_mem_iff hsorted_P fun y => ?_
      rw [mem_gridPts]
      constructor
      · intro hyP
        have hy_ins : y ∈ l₁ ++ x :: l₂ := by
          rw [← hsplit, mem_gridPts]
          exact Finset.mem_insert_of_mem hyP
        simp only [List.mem_append, List.mem_cons] at hy_ins ⊢
        rcases hy_ins with hy₁ | rfl | hy₂
        · exact Or.inl hy₁
        · exact absurd hyP hxP
        · exact Or.inr hy₂
      · intro hy₁₂
        have hy_ne : y ≠ x := fun h => hx_not_l₁₂ (h ▸ hy₁₂)
        have hy_ins : y ∈ insert x P := by
          rw [← mem_gridPts, hsplit]
          exact hsub.subset hy₁₂
        exact Finset.mem_of_mem_insert_of_ne hy_ins hy_ne
    rw [gridLengths_eq_sublistSums P, gridLengths_eq_sublistSums (insert x P), hpts_eq, hsplit]
    exact sublistSums_adjLengths_insert l₁ x l₂

/-- Refinement monotonicity of `𝓛`: if `P₁ ⊆ P₂`, every cell-union length on `P₁` is also a
cell-union length on `P₂`. -/
lemma gridLengths_mono {P₁ P₂ : Finset ℝ} (h : P₁ ⊆ P₂) :
    gridLengths P₁ ⊆ gridLengths P₂ := by
  have haux : ∀ D : Finset ℝ, gridLengths P₁ ⊆ gridLengths (P₁ ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert x D' _ ih =>
        rw [Finset.union_insert]
        exact ih.trans (gridLengths_subset_insert (P₁ ∪ D') x)
  have hunion : P₁ ∪ P₂ = P₂ := Finset.union_eq_right.mpr h
  simpa [hunion] using haux P₂

/-- `gridShortfalls n P` (`𝓧(P) = {n * ℓ - 1 : ℓ ∈ 𝓛(P)}` in Section 2.1, p. 2). -/
noncomputable def gridShortfalls (n : ℕ) (P : Finset ℝ) : Finset ℝ :=
  (gridLengths P).image (fun ℓ => (n : ℝ) * ℓ - 1)

lemma mem_gridShortfalls {n : ℕ} {P : Finset ℝ} {y : ℝ} :
    y ∈ gridShortfalls n P ↔ ∃ ℓ ∈ gridLengths P, (n : ℝ) * ℓ - 1 = y :=
  Finset.mem_image

lemma mul_sub_one_mem_gridShortfalls (n : ℕ) {P : Finset ℝ} {ℓ : ℝ}
    (hℓ : ℓ ∈ gridLengths P) :
    (n : ℝ) * ℓ - 1 ∈ gridShortfalls n P :=
  Finset.mem_image_of_mem _ hℓ

lemma neg_one_mem_gridShortfalls (n : ℕ) (P : Finset ℝ) :
    (-1 : ℝ) ∈ gridShortfalls n P := by
  simpa using mul_sub_one_mem_gridShortfalls n (zero_mem_gridLengths P)

lemma IsGrid.nat_sub_one_mem_gridShortfalls (n : ℕ) {P : Finset ℝ} (hP : IsGrid P) :
    ((n : ℝ) - 1) ∈ gridShortfalls n P := by
  simpa using mul_sub_one_mem_gridShortfalls n hP.one_mem_gridLengths

lemma gridShortfalls_pair (n : ℕ) :
    gridShortfalls n ({(0 : ℝ), 1} : Finset ℝ) = {-1, (n : ℝ) - 1} := by
  simp [gridShortfalls, gridLengths_pair]

/-- Refinement monotonicity of `𝓧`: `P₁ ⊆ P₂ → 𝓧(P₁) ⊆ 𝓧(P₂)`. -/
lemma gridShortfalls_mono (n : ℕ) {P₁ P₂ : Finset ℝ} (h : P₁ ⊆ P₂) :
    gridShortfalls n P₁ ⊆ gridShortfalls n P₂ :=
  Finset.image_subset_image (gridLengths_mono h)

lemma card_gridShortfalls_le (n : ℕ) (P : Finset ℝ) :
    (gridShortfalls n P).card ≤ 2 ^ (P.card - 1) :=
  Finset.card_image_le.trans (card_gridLengths_le P)

/-! ### 2. Piecewise Constant Densities and Uniform Valuations -/

@[ext]
lemma _root_.LeanCubic.CakeValuation.ext {v₁ v₂ : CakeValuation}
    (h : v₁.measure = v₂.measure) :
    v₁ = v₂ := by
  cases v₁
  cases v₂
  cases h
  rfl

lemma _root_.LeanCubic.CakeValuation.val_inter_cake (v : CakeValuation) (S : Set ℝ) :
    v.val (S ∩ Cake) = v.val S := by
  have hnull : v.val (S \ Cake) = 0 := by
    rw [CakeValuation.val, measureReal_eq_zero_iff]
    exact measure_mono_null (fun x hx => hx.2) v.supp
  have hsum := measureReal_inter_add_sdiff (μ := v.measure) (s := S) measurableSet_cake
  change v.val (S ∩ Cake) + v.val (S \ Cake) = v.val S at hsum
  linarith

lemma _root_.LeanCubic.CakeValuation.ext_val {v₁ v₂ : CakeValuation}
    (h : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Cake → v₁.val S = v₂.val S) :
    v₁ = v₂ := by
  ext S hS
  have h₁ : v₁.measure S = ENNReal.ofReal (v₁.val (S ∩ Cake)) := by
    rw [v₁.val_inter_cake]
    exact (ofReal_measureReal (μ := v₁.measure) (s := S)).symm
  have h₂ : v₂.measure S = ENNReal.ofReal (v₂.val (S ∩ Cake)) := by
    rw [v₂.val_inter_cake]
    exact (ofReal_measureReal (μ := v₂.measure) (s := S)).symm
  rw [h₁, h₂, h (S ∩ Cake) (hS.inter measurableSet_cake) Set.inter_subset_right]

/-- Prefix-difference formula `V([a, b]) = V([0, b]) - V([0, a])` for `0 ≤ a ≤ b`. -/
lemma _root_.LeanCubic.CakeValuation.val_Icc_eq_sub (v : CakeValuation) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    v.val (Set.Icc a b) = v.val (Set.Icc 0 b) - v.val (Set.Icc 0 a) := by
  have hunion : Set.Icc (0 : ℝ) a ∪ Set.Ioc a b = Set.Icc 0 b :=
    Set.Icc_union_Ioc_eq_Icc ha hab
  have hdisj : Disjoint (Set.Icc (0 : ℝ) a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.2, hx₂.1]
  have hadd : v.val (Set.Icc 0 b) = v.val (Set.Icc 0 a) + v.val (Set.Ioc a b) := by
    rw [← hunion]
    exact v.val_union_disjoint hdisj measurableSet_Ioc
  have hae : v.val (Set.Ioc a b) = v.val (Set.Icc a b) :=
    measureReal_congr (Ioc_ae_eq_Icc (μ := v.measure))
  linarith

/-- Every finite Borel measure on `ℝ` supported on `Cake = [0, 1]` that vanishes on singletons
is automatically nonatomic (`NoAtoms`). -/
lemma noAtoms_of_cake_nullSingletonClass (μ : Measure ℝ) (hsupp : μ Cakeᶜ = 0)
    [IsFiniteMeasure μ] [NullSingletonClass μ] : NoAtoms μ := by
  refine NoAtoms.mk' fun s hs hμs => ?_
  have hpos_real : 0 < μ.real s :=
    ENNReal.toReal_pos hμs.ne' (measure_ne_top μ s)
  have hnull_diff : μ.real (s \ Cake) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun x hx => hx.2) hsupp
  have hs_cake : μ.real (s ∩ Cake) = μ.real s := by
    have hsum := measureReal_inter_add_sdiff (μ := μ) (s := s) measurableSet_cake
    linarith
  let ν : Measure ℝ := μ.restrict s
  have h_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) ν := by simp
  have h_prim := intervalIntegral.continuousOn_primitive_Icc (μ := ν) h_int
  have hcont : ContinuousOn (fun b => ν.real (Set.Icc 0 b)) (Set.Icc 0 1) := by
    refine h_prim.congr ?_
    intro b _
    simp
  have hg0 : ν.real (Set.Icc (0 : ℝ) 0) = 0 := by
    rw [Set.Icc_self]
    simp [Measure.real]
  have hg1 : ν.real (Set.Icc (0 : ℝ) 1) = μ.real s := by
    change (μ.restrict s).real Cake = μ.real s
    rw [measureReal_restrict_apply measurableSet_cake, Set.inter_comm, hs_cake]
  have hmid_mem : μ.real s / 2 ∈ Set.Icc (ν.real (Set.Icc 0 0)) (ν.real (Set.Icc 0 1)) := by
    rw [hg0, hg1]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨b, _hb, hgb⟩ := intermediate_value_Icc zero_le_one hcont hmid_mem
  refine ⟨Set.Icc 0 b ∩ s, Set.inter_subset_right, ?_, ?_⟩
  · have hreal_t : μ.real (Set.Icc 0 b ∩ s) = μ.real s / 2 := by
      rw [← measureReal_restrict_apply (μ := μ) (s := s) measurableSet_Icc]
      exact hgb
    have hne : μ (Set.Icc 0 b ∩ s) ≠ 0 := by
      rw [← measureReal_ne_zero_iff]
      linarith
    exact pos_iff_ne_zero.mpr hne
  · have hreal_t : μ.real (Set.Icc 0 b ∩ s) = μ.real s / 2 := by
      rw [← measureReal_restrict_apply (μ := μ) (s := s) measurableSet_Icc]
      exact hgb
    rw [← ofReal_measureReal (μ := μ) (s := Set.Icc 0 b ∩ s),
        ← ofReal_measureReal (μ := μ) (s := s)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr (by linarith)

/-- Construct a `CakeValuation` from any finite Borel measure on `ℝ` supported on `Cake`
that vanishes on singletons. -/
noncomputable def _root_.LeanCubic.CakeValuation.ofMeasure (μ : Measure ℝ)
    (hsupp : μ Cakeᶜ = 0) [hfin : IsFiniteMeasure μ] [NullSingletonClass μ] : CakeValuation where
  measure := μ
  supp := hsupp
  isFinite := hfin
  noAtoms := noAtoms_of_cake_nullSingletonClass μ hsupp

@[simp]
lemma _root_.LeanCubic.CakeValuation.ofMeasure_measure (μ : Measure ℝ) (hsupp : μ Cakeᶜ = 0)
    [IsFiniteMeasure μ] [NullSingletonClass μ] :
    (CakeValuation.ofMeasure μ hsupp).measure = μ :=
  rfl

@[simp]
lemma _root_.LeanCubic.CakeValuation.ofMeasure_val (μ : Measure ℝ) (hsupp : μ Cakeᶜ = 0)
    [IsFiniteMeasure μ] [NullSingletonClass μ] (S : Set ℝ) :
    (CakeValuation.ofMeasure μ hsupp).val S = μ.real S :=
  rfl

/-- Borel measure on `ℝ` with constant density `max (d r) 0` on each cell `cell P r` of `P`. -/
noncomputable def piecewiseConstMeasure (P : Finset ℝ) (d : Fin (numCells P) → ℝ) :
    Measure ℝ :=
  Measure.sum fun r : Fin (numCells P) =>
    ENNReal.ofReal (d r) • volume.restrict (cell P r)

lemma piecewiseConstMeasure_apply (P : Finset ℝ) (d : Fin (numCells P) → ℝ) (S : Set ℝ) :
    piecewiseConstMeasure P d S =
      ∑ r : Fin (numCells P), ENNReal.ofReal (d r) * volume (S ∩ cell P r) := by
  unfold piecewiseConstMeasure
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_cell P r)]

lemma piecewiseConstMeasure_supp {P : Finset ℝ} (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) :
    piecewiseConstMeasure P d Cakeᶜ = 0 := by
  rw [piecewiseConstMeasure_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hempty : Cakeᶜ ∩ cell P r = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxnot hxcell
    exact hxnot (hP.cell_subset_cake r hxcell)
  simp [hempty]

instance instIsFiniteMeasurePiecewiseConstMeasure (P : Finset ℝ)
    (d : Fin (numCells P) → ℝ) :
    IsFiniteMeasure (piecewiseConstMeasure P d) := by
  refine ⟨?_⟩
  rw [piecewiseConstMeasure_apply]
  refine ENNReal.sum_lt_top.mpr fun r _ => ?_
  rw [Set.univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [cell])

instance instNullSingletonClassPiecewiseConstMeasure (P : Finset ℝ)
    (d : Fin (numCells P) → ℝ) :
    NullSingletonClass (piecewiseConstMeasure P d) := by
  refine ⟨fun x => ?_⟩
  rw [piecewiseConstMeasure_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hzero : volume ({x} ∩ cell P r) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton x)
  simp [hzero]

lemma noAtoms_piecewiseConstMeasure {P : Finset ℝ} (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) :
    NoAtoms (piecewiseConstMeasure P d) :=
  noAtoms_of_cake_nullSingletonClass (piecewiseConstMeasure P d)
    (piecewiseConstMeasure_supp hP d)

/-- `CakeValuation` with piecewise constant density `d` on the cells of grid `P`. -/
noncomputable def piecewiseConstValuation (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) : CakeValuation :=
  CakeValuation.ofMeasure (piecewiseConstMeasure P d) (piecewiseConstMeasure_supp hP d)

@[simp]
lemma piecewiseConstValuation_measure (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) :
    (piecewiseConstValuation P hP d).measure = piecewiseConstMeasure P d :=
  rfl

lemma piecewiseConstValuation_supp (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) :
    (piecewiseConstValuation P hP d).measure Cakeᶜ = 0 :=
  (piecewiseConstValuation P hP d).supp

/-- Exact valuation formula `(piecewiseConstValuation P hP d).val S =
∑ r, d r * volume.real (S ∩ cell P r)` for nonnegative densities `d`. -/
lemma piecewiseConstValuation_val (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (S : Set ℝ) :
    (piecewiseConstValuation P hP d).val S =
      ∑ r : Fin (numCells P), d r * volume.real (S ∩ cell P r) := by
  change (piecewiseConstMeasure P d S).toReal = _
  rw [piecewiseConstMeasure_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd r), Measure.real]
  · intro r _
    have hle : volume (S ∩ cell P r) ≤ volume (cell P r) :=
      measure_mono Set.inter_subset_right
    have hlt : volume (S ∩ cell P r) < ∞ :=
      lt_of_le_of_lt hle (by simp [cell])
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt).ne

lemma piecewiseConstValuation_val_of_pos (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 < d r) (S : Set ℝ) :
    (piecewiseConstValuation P hP d).val S =
      ∑ r : Fin (numCells P), d r * volume.real (S ∩ cell P r) :=
  piecewiseConstValuation_val P hP d (fun r => (hd r).le) S

lemma piecewiseConstValuation_val_cake (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) :
    (piecewiseConstValuation P hP d).val Cake =
      ∑ r : Fin (numCells P), d r * cellLen P r := by
  rw [piecewiseConstValuation_val P hP d hd Cake]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Set.inter_eq_right.mpr (hP.cell_subset_cake r), volume_real_cell]

lemma piecewiseConstValuation_val_cake_eq_one (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r)
    (hsum : ∑ r : Fin (numCells P), d r * cellLen P r = 1) :
    (piecewiseConstValuation P hP d).val Cake = 1 := by
  rw [piecewiseConstValuation_val_cake P hP d hd, hsum]

/-- Exact value of a subinterval `[a, b]` contained in a single cell `cell P r`. -/
lemma piecewiseConstValuation_val_Icc_of_subset_cell (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (r : Fin (numCells P))
    {a b : ℝ} (ha : cellLeft P r ≤ a) (hab : a ≤ b) (hb : b ≤ cellRight P r) :
    (piecewiseConstValuation P hP d).val (Set.Icc a b) = d r * (b - a) := by
  rw [piecewiseConstValuation_val P hP d hd (Set.Icc a b)]
  rw [Finset.sum_eq_single r]
  · have hsub : Set.Icc a b ⊆ cell P r := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
    rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Icc_of_le hab]
  · intro r' _ hne
    have hnull : volume.real (Set.Icc a b ∩ cell P r') = 0 := by
      have hsub : Set.Icc a b ∩ cell P r' ⊆ cell P r ∩ cell P r' :=
        Set.inter_subset_inter_left _ fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
      have hae : volume (cell P r ∩ cell P r') = 0 :=
        pairwise_aedisjoint_cell P volume hne.symm
      have hfin : volume (Set.Icc a b ∩ cell P r') ≠ ∞ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [cell])).ne
      rw [measureReal_eq_zero_iff hfin]
      exact measure_mono_null hsub hae
    rw [hnull, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

lemma piecewiseConstValuation_val_cell (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (r : Fin (numCells P)) :
    (piecewiseConstValuation P hP d).val (cell P r) = d r * cellLen P r :=
  piecewiseConstValuation_val_Icc_of_subset_cell P hP d hd r le_rfl
    (cellLeft_le_cellRight P r) le_rfl

lemma piecewiseConstValuation_val_openCell (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (r : Fin (numCells P)) :
    (piecewiseConstValuation P hP d).val (openCell P r) = d r * cellLen P r := by
  rw [CakeValuation.val_openCell_eq_val_cell]
  exact piecewiseConstValuation_val_cell P hP d hd r

/-- Exact closed-form cumulative formula on `[a, b]` for `piecewiseConstValuation`. -/
lemma piecewiseConstValuation_val_Icc (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (a b : ℝ) :
    (piecewiseConstValuation P hP d).val (Set.Icc a b) =
      ∑ r : Fin (numCells P),
        d r * max (min b (cellRight P r) - max a (cellLeft P r)) 0 := by
  rw [piecewiseConstValuation_val P hP d hd (Set.Icc a b)]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold cell
  rw [Set.Icc_inter_Icc, Real.volume_real_Icc]

/-- Exact closed-form cumulative formula on `[0, x]` (`0 ≤ x`) for `piecewiseConstValuation`. -/
lemma piecewiseConstValuation_val_Icc_zero (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) {x : ℝ} (_hx : 0 ≤ x) :
    (piecewiseConstValuation P hP d).val (Set.Icc 0 x) =
      ∑ r : Fin (numCells P),
        d r * max (min x (cellRight P r) - cellLeft P r) 0 := by
  rw [piecewiseConstValuation_val_Icc P hP d hd 0 x]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [max_eq_right (hP.cellLeft_nonneg r)]

/-- Exact cumulative value `V([0, x])` when `x` lies in the `k`-th cell `cell P k`. -/
lemma piecewiseConstValuation_val_Icc_zero_of_mem_cell (P : Finset ℝ) (hP : IsGrid P)
    (d : Fin (numCells P) → ℝ) (hd : ∀ r, 0 ≤ d r) (k : Fin (numCells P))
    {x : ℝ} (hxL : cellLeft P k ≤ x) (hxR : x ≤ cellRight P k) :
    (piecewiseConstValuation P hP d).val (Set.Icc 0 x) =
      (∑ r ∈ Finset.univ.filter (· < k), d r * cellLen P r) +
        d k * (x - cellLeft P k) := by
  have hx0 : 0 ≤ x := (hP.cellLeft_nonneg k).trans hxL
  rw [piecewiseConstValuation_val_Icc_zero P hP d hd hx0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := (Finset.mem_filter.mp hr).2
    have hrx : cellRight P r ≤ x := (cellRight_le_cellLeft_of_lt P hrk).trans hxL
    rw [min_eq_right hrx, max_eq_left (sub_nonneg.mpr (cellLeft_le_cellRight P r))]
    rfl
  · rw [Finset.sum_eq_single k]
    · rw [min_eq_left hxR, max_eq_left (sub_nonneg.mpr hxL)]
    · intro r hr hne
      have hnotlt : ¬ r < k := (Finset.mem_filter.mp hr).2
      have hkr : k < r := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      have hxr : x ≤ cellLeft P r := hxR.trans (cellRight_le_cellLeft_of_lt P hkr)
      have hmin : min x (cellRight P r) = x :=
        min_eq_left (hxr.trans (cellLeft_le_cellRight P r))
      rw [hmin, max_eq_right (by linarith), mul_zero]
    · intro hk
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩) hk

/-- `v` is realized by strictly positive piecewise constant densities on some grid `P`. -/
def IsPosPiecewiseConst (v : CakeValuation) : Prop :=
  ∃ (P : Finset ℝ) (hP : IsGrid P) (d : Fin (numCells P) → ℝ),
    (∀ r, 0 < d r) ∧ v = piecewiseConstValuation P hP d

/-- `v` is realized by normalized, strictly positive piecewise constant densities on some grid `P`. -/
def IsNormalizedPosPiecewiseConst (v : CakeValuation) : Prop :=
  ∃ (P : Finset ℝ) (hP : IsGrid P) (d : Fin (numCells P) → ℝ),
    (∀ r, 0 < d r) ∧ (∑ r, d r * cellLen P r = 1) ∧ v = piecewiseConstValuation P hP d

lemma IsNormalizedPosPiecewiseConst.isPosPiecewiseConst {v : CakeValuation}
    (hv : IsNormalizedPosPiecewiseConst v) : IsPosPiecewiseConst v := by
  rcases hv with ⟨P, hP, d, hd, _, rfl⟩
  exact ⟨P, hP, d, hd, rfl⟩

lemma IsPosPiecewiseConst.val_Icc_pos {v : CakeValuation} (hv : IsPosPiecewiseConst v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < v.val (Set.Icc a b) := by
  rcases hv with ⟨P, hP, d, hd, rfl⟩
  let S : Finset (Fin (numCells P)) := Finset.univ
  have hS_ne : S.Nonempty := ⟨⟨0, hP.numCells_pos⟩, Finset.mem_univ _⟩
  let dmin : ℝ := S.inf' hS_ne d
  have hdmin_pos : 0 < dmin :=
    (Finset.lt_inf'_iff hS_ne).mpr fun r _ => hd r
  have hsum_vol : ∑ r : Fin (numCells P), volume.real (Set.Icc a b ∩ cell P r) = b - a := by
    have hsub : Set.Icc a b ⊆ Cake := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hdecomp : Set.Icc a b = ⋃ r : Fin (numCells P), (Set.Icc a b ∩ cell P r) := by
      rw [← Set.inter_iUnion, hP.iUnion_cell, Set.inter_eq_left.mpr hsub]
    have haed : Set.Pairwise (↑(Finset.univ : Finset (Fin (numCells P))))
        (AEDisjoint volume on fun r => Set.Icc a b ∩ cell P r) := by
      intro r₁ _ r₂ _ hne
      exact measure_mono_null
        (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
        (pairwise_aedisjoint_cell P volume hne)
    have hvol : volume.real (Set.Icc a b) =
        ∑ r : Fin (numCells P), volume.real (Set.Icc a b ∩ cell P r) := by
      conv_lhs => rw [hdecomp]
      simpa using measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) haed
        (fun r _ => (measurableSet_Icc.inter (measurableSet_cell P r)).nullMeasurableSet)
        (fun r _ => (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [cell])).ne)
    rw [← hvol, Real.volume_real_Icc_of_le hab.le]
  rw [piecewiseConstValuation_val P hP d (fun r => (hd r).le) (Set.Icc a b)]
  have hbound : dmin * (b - a) ≤
      ∑ r : Fin (numCells P), d r * volume.real (Set.Icc a b ∩ cell P r) := by
    rw [← hsum_vol, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ r)) measureReal_nonneg
  exact lt_of_lt_of_le (mul_pos hdmin_pos (sub_pos.mpr hab)) hbound

lemma IsPosPiecewiseConst.strictMonoOn_val_Icc_zero {v : CakeValuation}
    (hv : IsPosPiecewiseConst v) :
    StrictMonoOn (fun x => v.val (Set.Icc 0 x)) Cake := by
  intro a ha b hb hab
  have hdiff := v.val_Icc_eq_sub ha.1 hab.le
  have hpos := hv.val_Icc_pos ha.1 hab hb.2
  dsimp only
  linarith

/-! #### Uniform valuation and uniform buyer facts (Sections 2.1 and 2.3) -/

/-- The uniform buyer valuation: Lebesgue length measure restricted to `Cake = [0, 1]`. -/
noncomputable def uniformValuation : CakeValuation :=
  have hsupp : (volume.restrict Cake) Cakeᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_cake.compl, Set.compl_inter_self, measure_empty]
  haveI : IsFiniteMeasure (volume.restrict Cake) := by
    change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1))
    infer_instance
  CakeValuation.ofMeasure (volume.restrict Cake) hsupp

@[simp]
lemma uniformValuation_measure :
    uniformValuation.measure = volume.restrict Cake :=
  rfl

lemma uniformValuation_val (S : Set ℝ) :
    uniformValuation.val S = volume.real (S ∩ Cake) := by
  change (volume.restrict Cake).real S = volume.real (S ∩ Cake)
  exact measureReal_restrict_apply' measurableSet_cake

lemma uniformValuation_val_of_subset {S : Set ℝ} (hS : S ⊆ Cake) :
    uniformValuation.val S = volume.real S := by
  rw [uniformValuation_val, Set.inter_eq_left.mpr hS]

lemma uniformValuation_val_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformValuation.val (Set.Icc a b) = b - a := by
  have hsub : Set.Icc a b ⊆ Cake := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [uniformValuation_val_of_subset hsub, Real.volume_real_Icc_of_le hab]

lemma uniformValuation_val_Icc_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    uniformValuation.val (Set.Icc 0 x) = x := by
  simpa using uniformValuation_val_Icc le_rfl hx0 hx1

@[simp]
lemma uniformValuation_val_cake : uniformValuation.val Cake = 1 := by
  simpa [Cake] using uniformValuation_val_Icc (le_rfl : (0 : ℝ) ≤ 0) zero_le_one le_rfl

/-- Constant unit density `1` on any grid `P` yields `uniformValuation`. -/
lemma piecewiseConstValuation_const_one (P : Finset ℝ) (hP : IsGrid P) :
    piecewiseConstValuation P hP (fun _ => 1) = uniformValuation := by
  refine CakeValuation.ext_val fun S hS_meas hS_sub => ?_
  rw [piecewiseConstValuation_val P hP (fun _ => 1) (fun _ => zero_le_one) S,
      uniformValuation_val_of_subset hS_sub]
  simp only [one_mul]
  rw [← uniformValuation_val_of_subset hS_sub,
      uniformValuation.val_eq_sum_inter_cell hP hS_meas hS_sub]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (uniformValuation_val_of_subset
    (Set.inter_subset_right.trans (hP.cell_subset_cake r))).symm

lemma isNormalizedPosPiecewiseConst_uniformValuation :
    IsNormalizedPosPiecewiseConst uniformValuation :=
  ⟨{0, 1}, isGrid_pair, fun _ => 1, fun _ => zero_lt_one,
   by simpa using isGrid_pair.sum_cellLen,
   (piecewiseConstValuation_const_one {0, 1} isGrid_pair).symm⟩

lemma isPosPiecewiseConst_uniformValuation :
    IsPosPiecewiseConst uniformValuation :=
  isNormalizedPosPiecewiseConst_uniformValuation.isPosPiecewiseConst

/-- Two buyers with identical valuations assign equal value to each other's pieces in any
envy-free allocation (Section 2.1, p. 2). -/
lemma _root_.LeanCubic.IsEnvyFree.val_eq_of_eq {n : ℕ} {V : Fin n → CakeValuation}
    {A : Fin n → Set ℝ} (hef : IsEnvyFree V A) {a b : Fin n} (hV : V a = V b) :
    (V a).val (A a) = (V a).val (A b) := by
  apply le_antisymm
  · have hba := hef b a
    rwa [← hV] at hba
  · exact hef a b

lemma _root_.LeanCubic.IsCompleteEnvyFree.val_eq_of_eq {n : ℕ} {V : Fin n → CakeValuation}
    {A : Fin n → Set ℝ} (hcef : IsCompleteEnvyFree V A) {a b : Fin n} (hV : V a = V b) :
    (V a).val (A a) = (V a).val (A b) :=
  hcef.2.2.val_eq_of_eq hV

/-- Additivity of any `CakeValuation` across a complete allocation. -/
lemma _root_.LeanCubic.IsAllocation.sum_val {n : ℕ} {A : Fin n → Set ℝ}
    (halloc : IsAllocation A) (hcomp : IsComplete A) (v : CakeValuation) :
    ∑ i : Fin n, v.val (A i) = v.val Cake := by
  have hunion := measureReal_iUnion_fintype (μ := v.measure) halloc.2
    (fun i => (halloc.1 i).measurableSet)
  change v.val (⋃ i : Fin n, A i) = ∑ i : Fin n, v.val (A i) at hunion
  rw [← hunion, hcomp]

/-- The lengths of all pieces in a complete allocation sum to `1`. -/
lemma _root_.LeanCubic.IsAllocation.sum_volume_real {n : ℕ} {A : Fin n → Set ℝ}
    (halloc : IsAllocation A) (hcomp : IsComplete A) :
    ∑ i : Fin n, volume.real (A i) = 1 := by
  have hsum := halloc.sum_val hcomp uniformValuation
  rw [uniformValuation_val_cake] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (uniformValuation_val_of_subset (halloc.1 i).subset_cake).symm

/-- Direct uniform-buyer properties for a fixed uniform buyer `u₀` (`V u₀ = uniformValuation`)
in a complete, envy-free allocation: every uniform buyer has piece length `L = |A u₀|`, every
piece has length `≤ L`, `1 / n ≤ L ≤ 1 / |U|` (Eq. (1), `lb:length`), and
`n * L - 1 = ∑ i, (L - |A i|)` (Eq. (6), `lb:deficit`). -/
lemma uniform_buyer_properties_of_mem {n : ℕ} {V : Fin n → CakeValuation}
    {A : Fin n → Set ℝ} (hcef : IsCompleteEnvyFree V A)
    {U : Finset (Fin n)} {u₀ : Fin n} (hu₀ : u₀ ∈ U)
    (hunif : ∀ u ∈ U, V u = uniformValuation) :
    let L := volume.real (A u₀)
    (∀ u ∈ U, volume.real (A u) = L ∧ (V u).val (A u) = L) ∧
    (∀ i : Fin n, volume.real (A i) ≤ L) ∧
    ((1 : ℝ) / (n : ℝ) ≤ L ∧ L ≤ 1 / (U.card : ℝ)) ∧
    ((n : ℝ) * L - 1 = ∑ i : Fin n, (L - volume.real (A i))) := by
  rcases hcef with ⟨halloc, hcomp, hef⟩
  dsimp only
  let L := volume.real (A u₀)
  have hVu₀ : V u₀ = uniformValuation := hunif u₀ hu₀
  have hval_u₀ : (V u₀).val (A u₀) = L := by
    rw [hVu₀, uniformValuation_val_of_subset (halloc.1 u₀).subset_cake]
  have hcommon : ∀ u ∈ U, volume.real (A u) = L ∧ (V u).val (A u) = L := by
    intro u hu
    have hVu : V u = uniformValuation := hunif u hu
    have htie : (V u).val (A u) = (V u).val (A u₀) :=
      hef.val_eq_of_eq (hVu.trans hVu₀.symm)
    have h1 : (V u).val (A u) = L := by
      rw [htie, hVu, uniformValuation_val_of_subset (halloc.1 u₀).subset_cake]
    have h2 : volume.real (A u) = L := by
      rw [← uniformValuation_val_of_subset (halloc.1 u).subset_cake, ← hVu, h1]
    exact ⟨h2, h1⟩
  have hmax : ∀ i : Fin n, volume.real (A i) ≤ L := by
    intro i
    have hi := hef u₀ i
    rw [hval_u₀, hVu₀, uniformValuation_val_of_subset (halloc.1 i).subset_cake] at hi
    exact hi
  have hsum_all : ∑ i : Fin n, volume.real (A i) = 1 :=
    halloc.sum_volume_real hcomp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Fin.pos u₀)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨u₀, hu₀⟩)
  have hlower : (1 : ℝ) / (n : ℝ) ≤ L := by
    rw [div_le_iff₀ hn_pos]
    calc
      (1 : ℝ) = ∑ i : Fin n, volume.real (A i) := hsum_all.symm
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ => hmax i
      _ = L * (n : ℝ) := by simp [mul_comm]
  have hupper : L ≤ 1 / (U.card : ℝ) := by
    rw [le_div_iff₀ hU_pos]
    calc
      L * (U.card : ℝ) = ∑ _u ∈ U, L := by simp [mul_comm]
      _ = ∑ u ∈ U, volume.real (A u) :=
            Finset.sum_congr rfl fun u hu => (hcommon u hu).1.symm
      _ ≤ ∑ i : Fin n, volume.real (A i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => measureReal_nonneg
      _ = 1 := hsum_all
  have hdeficit : (n : ℝ) * L - 1 = ∑ i : Fin n, (L - volume.real (A i)) := by
    rw [Finset.sum_sub_distrib, hsum_all]
    simp
  exact ⟨hcommon, hmax, ⟨hlower, hupper⟩, hdeficit⟩

/-- Section 2.1 & 2.3 uniform-buyer length and shortfall theorem (`lb:length` Eq. (1) and
`lb:deficit` Eq. (6)): for any nonempty set `U` of uniform buyers in a complete, envy-free
allocation, all pieces of buyers in `U` share a common maximum length `L` satisfying
`1 / n ≤ L ≤ 1 / |U|` and `n * L - 1 = ∑ i, (L - |A i|)`. -/
lemma exists_uniform_length {n : ℕ} {V : Fin n → CakeValuation}
    {A : Fin n → Set ℝ} (hcef : IsCompleteEnvyFree V A)
    {U : Finset (Fin n)} (hU : U.Nonempty)
    (hunif : ∀ u ∈ U, V u = uniformValuation) :
    ∃ L : ℝ,
      (∀ u ∈ U, volume.real (A u) = L ∧ (V u).val (A u) = L) ∧
      (∀ i : Fin n, volume.real (A i) ≤ L) ∧
      ((1 : ℝ) / (n : ℝ) ≤ L ∧ L ≤ 1 / (U.card : ℝ)) ∧
      ((n : ℝ) * L - 1 = ∑ i : Fin n, (L - volume.real (A i))) := by
  obtain ⟨u₀, hu₀⟩ := hU
  exact ⟨volume.real (A u₀), uniform_buyer_properties_of_mem hcef hu₀ hunif⟩

/-! ### 3. Piece Boundaries, Grid Cell Ownership, and Lemma 2.2 (`lb:ties`) -/

/-- `X` has constant indicator on a punctured neighborhood `(x - ε, x) ∪ (x, x + ε)` of `x`
(either both half-neighborhoods lie in `X`, or both are disjoint from `X`). -/
def IsLocallyConstAt (X : Set ℝ) (x : ℝ) : Prop :=
  ∃ ε > 0,
    (Set.Ioo (x - ε) x ⊆ X ∧ Set.Ioo x (x + ε) ⊆ X) ∨
    (Disjoint (Set.Ioo (x - ε) x) X ∧ Disjoint (Set.Ioo x (x + ε)) X)

/-- A boundary of a piece `X` (Section 2.1, p. 2) is an interior coordinate `x ∈ (0, 1)` where
the indicator of `X` does not take the same constant value immediately to the left and right
(disregarding ownership of isolated endpoints). -/
def IsPieceBoundary (X : Set ℝ) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ IsLocallyConstAt X x

lemma IsPieceBoundary.mem_Ioo {X : Set ℝ} {x : ℝ} (h : IsPieceBoundary X x) :
    x ∈ Set.Ioo (0 : ℝ) 1 :=
  h.1

lemma _root_.LeanCubic.IsCakeInterval.exists_Ioo_subset_Icc {I : Set ℝ}
    (hI : IsCakeInterval I) :
    ∃ a b : ℝ, Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b := by
  rcases hI.2 with ⟨a, b, rfl | rfl | rfl | rfl⟩
  · exact ⟨a, b, Set.Ioo_subset_Icc_self, Subset.rfl⟩
  · exact ⟨a, b, Set.Ioo_subset_Ico_self, Set.Ico_subset_Icc_self⟩
  · exact ⟨a, b, Set.Ioo_subset_Ioc_self, Set.Ioc_subset_Icc_self⟩
  · exact ⟨a, b, Subset.rfl, Set.Ioo_subset_Icc_self⟩

/-- For every `IsCakeInterval I` and every coordinate `x : ℝ`, each side `(x - ε, x)` and
`(x, x + ε)` is either wholly contained in `I` or wholly disjoint from `I` for small `ε > 0`. -/
lemma _root_.LeanCubic.IsCakeInterval.exists_side_dichotomy {I : Set ℝ}
    (hI : IsCakeInterval I) (x : ℝ) :
    ∃ ε > 0,
      (Set.Ioo (x - ε) x ⊆ I ∨ Disjoint (Set.Ioo (x - ε) x) I) ∧
      (Set.Ioo x (x + ε) ⊆ I ∨ Disjoint (Set.Ioo x (x + ε)) I) := by
  obtain ⟨a, b, hIoo, hIcc⟩ := hI.exists_Ioo_subset_Icc
  have hleft : ∃ ε₁ > 0, Set.Ioo (x - ε₁) x ⊆ I ∨ Disjoint (Set.Ioo (x - ε₁) x) I := by
    by_cases hxa : x ≤ a
    · refine ⟨1, zero_lt_one, Or.inr ?_⟩
      rw [Set.disjoint_left]
      intro y hy hyI
      have := hIcc hyI
      linarith [hy.2, this.1]
    · push Not at hxa
      by_cases hbx : b < x
      · refine ⟨x - b, sub_pos.mpr hbx, Or.inr ?_⟩
        rw [Set.disjoint_left]
        intro y hy hyI
        have := hIcc hyI
        linarith [hy.1, this.2]
      · push Not at hbx
        refine ⟨x - a, sub_pos.mpr hxa, Or.inl ?_⟩
        intro y hy
        exact hIoo ⟨by linarith [hy.1], lt_of_lt_of_le hy.2 hbx⟩
  have hright : ∃ ε₂ > 0, Set.Ioo x (x + ε₂) ⊆ I ∨ Disjoint (Set.Ioo x (x + ε₂)) I := by
    by_cases hbx : b ≤ x
    · refine ⟨1, zero_lt_one, Or.inr ?_⟩
      rw [Set.disjoint_left]
      intro y hy hyI
      have := hIcc hyI
      linarith [hy.1, this.2]
    · push Not at hbx
      by_cases hxa : x < a
      · refine ⟨a - x, sub_pos.mpr hxa, Or.inr ?_⟩
        rw [Set.disjoint_left]
        intro y hy hyI
        have := hIcc hyI
        linarith [hy.2, this.1]
      · push Not at hxa
        refine ⟨b - x, sub_pos.mpr hbx, Or.inl ?_⟩
        intro y hy
        exact hIoo ⟨lt_of_le_of_lt hxa hy.1, by linarith [hy.2]⟩
  obtain ⟨ε₁, hε₁, hL⟩ := hleft
  obtain ⟨ε₂, hε₂, hR⟩ := hright
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_, ?_⟩
  · have hsub : Set.Ioo (x - min ε₁ ε₂) x ⊆ Set.Ioo (x - ε₁) x :=
      fun y hy => ⟨by linarith [hy.1, min_le_left ε₁ ε₂], hy.2⟩
    rcases hL with hL₁ | hL₂
    · exact Or.inl (hsub.trans hL₁)
    · exact Or.inr (hL₂.mono_left hsub)
  · have hsub : Set.Ioo x (x + min ε₁ ε₂) ⊆ Set.Ioo x (x + ε₂) :=
      fun y hy => ⟨hy.1, by linarith [hy.2, min_le_right ε₁ ε₂]⟩
    rcases hR with hR₁ | hR₂
    · exact Or.inl (hsub.trans hR₁)
    · exact Or.inr (hR₂.mono_left hsub)

/-- Every `IsCakeBundle X` (a finite union of intervals in `[0, 1]`) has a small punctured
neighborhood around every `x : ℝ` such that `(x - ε, x)` is either contained in `X` or disjoint
from `X`, and `(x, x + ε)` is either contained in `X` or disjoint from `X`. -/
lemma _root_.LeanCubic.IsCakeBundle.exists_side_dichotomy {X : Set ℝ}
    (hX : IsCakeBundle X) (x : ℝ) :
    ∃ ε > 0,
      (Set.Ioo (x - ε) x ⊆ X ∨ Disjoint (Set.Ioo (x - ε) x) X) ∧
      (Set.Ioo x (x + ε) ⊆ X ∨ Disjoint (Set.Ioo x (x + ε)) X) := by
  rcases hX with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
      exact ⟨1, zero_lt_one, Or.inr (by simp), Or.inr (by simp)⟩
  | cons I rest ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      obtain ⟨ε₁, hε₁, hL₁, hR₁⟩ :=
        (hL I (List.mem_cons_self ..)).exists_side_dichotomy x
      obtain ⟨ε₂, hε₂, hL₂, hR₂⟩ :=
        ih (fun J hJ => hL J (List.mem_cons_of_mem I hJ))
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_, ?_⟩
      · have hsub₁ : Set.Ioo (x - min ε₁ ε₂) x ⊆ Set.Ioo (x - ε₁) x :=
          fun y hy => ⟨by linarith [hy.1, min_le_left ε₁ ε₂], hy.2⟩
        have hsub₂ : Set.Ioo (x - min ε₁ ε₂) x ⊆ Set.Ioo (x - ε₂) x :=
          fun y hy => ⟨by linarith [hy.1, min_le_right ε₁ ε₂], hy.2⟩
        rcases hL₁ with h1 | h1
        · exact Or.inl (hsub₁.trans (h1.trans Set.subset_union_left))
        · rcases hL₂ with h2 | h2
          · exact Or.inl (hsub₂.trans (h2.trans Set.subset_union_right))
          · exact Or.inr ((h1.mono_left hsub₁).union_right (h2.mono_left hsub₂))
      · have hsub₁ : Set.Ioo x (x + min ε₁ ε₂) ⊆ Set.Ioo x (x + ε₁) :=
          fun y hy => ⟨hy.1, by linarith [hy.2, min_le_left ε₁ ε₂]⟩
        have hsub₂ : Set.Ioo x (x + min ε₁ ε₂) ⊆ Set.Ioo x (x + ε₂) :=
          fun y hy => ⟨hy.1, by linarith [hy.2, min_le_right ε₁ ε₂]⟩
        rcases hR₁ with h1 | h1
        · exact Or.inl (hsub₁.trans (h1.trans Set.subset_union_left))
        · rcases hR₂ with h2 | h2
          · exact Or.inl (hsub₂.trans (h2.trans Set.subset_union_right))
          · exact Or.inr ((h1.mono_left hsub₁).union_right (h2.mono_left hsub₂))

/-- Explicit characterization of `IsPieceBoundary X x` for any `IsCakeBundle X`:
`x ∈ (0, 1)` and for some `ε > 0`, one of `(x - ε, x)` and `(x, x + ε)` lies in `X` while the
other is disjoint from `X`. -/
lemma _root_.LeanCubic.IsCakeBundle.isPieceBoundary_iff {X : Set ℝ}
    (hX : IsCakeBundle X) (x : ℝ) :
    IsPieceBoundary X x ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ ε > 0,
        (Set.Ioo (x - ε) x ⊆ X ∧ Disjoint (Set.Ioo x (x + ε)) X) ∨
        (Disjoint (Set.Ioo (x - ε) x) X ∧ Set.Ioo x (x + ε) ⊆ X) := by
  constructor
  · rintro ⟨hx01, hnot⟩
    obtain ⟨ε, hε, hL, hR⟩ := hX.exists_side_dichotomy x
    refine ⟨hx01, ε, hε, ?_⟩
    rcases hL with hL₁ | hL₂ <;> rcases hR with hR₁ | hR₂
    · exact absurd ⟨ε, hε, Or.inl ⟨hL₁, hR₁⟩⟩ hnot
    · exact Or.inl ⟨hL₁, hR₂⟩
    · exact Or.inr ⟨hL₂, hR₁⟩
    · exact absurd ⟨ε, hε, Or.inr ⟨hL₂, hR₂⟩⟩ hnot
  · rintro ⟨hx01, ε₁, hε₁, hdiff⟩
    refine ⟨hx01, ?_⟩
    rintro ⟨ε₂, hε₂, hsame⟩
    let δ := min ε₁ ε₂
    have hδ : 0 < δ := lt_min hε₁ hε₂
    have hδ₁ : δ ≤ ε₁ := min_le_left ε₁ ε₂
    have hδ₂ : δ ≤ ε₂ := min_le_right ε₁ ε₂
    have hyL₁ : x - δ / 2 ∈ Set.Ioo (x - ε₁) x := ⟨by linarith, by linarith⟩
    have hyL₂ : x - δ / 2 ∈ Set.Ioo (x - ε₂) x := ⟨by linarith, by linarith⟩
    have hyR₁ : x + δ / 2 ∈ Set.Ioo x (x + ε₁) := ⟨by linarith, by linarith⟩
    have hyR₂ : x + δ / 2 ∈ Set.Ioo x (x + ε₂) := ⟨by linarith, by linarith⟩
    rcases hdiff with ⟨hL_in, hR_disj⟩ | ⟨hL_disj, hR_in⟩
    · rcases hsame with ⟨_, hR_in'⟩ | ⟨hL_disj', _⟩
      · exact Set.disjoint_left.mp hR_disj hyR₁ (hR_in' hyR₂)
      · exact Set.disjoint_left.mp hL_disj' hyL₂ (hL_in hyL₁)
    · rcases hsame with ⟨hL_in', _⟩ | ⟨_, hR_disj'⟩
      · exact Set.disjoint_left.mp hL_disj hyL₁ (hL_in' hyL₂)
      · exact Set.disjoint_left.mp hR_disj' hyR₂ (hR_in hyR₁)

/-! #### Essential interior and grid-cell ownership decomposition -/

/-- The essential interior `essInterior X` of a piece `X` in `(0, 1)`: points `x ∈ (0, 1)` where
`X` contains both `(x - ε, x)` and `(x, x + ε)` for some `ε > 0` (i.e., `X` after disregarding
isolated missing or extra endpoints). -/
def essInterior (X : Set ℝ) : Set ℝ :=
  { x ∈ Set.Ioo (0 : ℝ) 1 | ∃ ε > 0, Set.Ioo (x - ε) x ⊆ X ∧ Set.Ioo x (x + ε) ⊆ X }

private def locallyEmptySet (X : Set ℝ) : Set ℝ :=
  { x : ℝ | ∃ ε > 0, Disjoint (Set.Ioo (x - ε) x) X ∧ Disjoint (Set.Ioo x (x + ε)) X }

private def locallyFullSet (X : Set ℝ) : Set ℝ :=
  { x : ℝ | ∃ ε > 0, Set.Ioo (x - ε) x ⊆ X ∧ Set.Ioo x (x + ε) ⊆ X }

private lemma isOpen_locallyFullSet (X : Set ℝ) : IsOpen (locallyFullSet X) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨ε, hε, hL, hR⟩
  refine ⟨Set.Ioo (x - ε) (x + ε), ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  intro y hy
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · let δ := min (y - (x - ε)) (x - y)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hyx)
    have hδ₁ : δ ≤ y - (x - ε) := min_le_left _ _
    have hδ₂ : δ ≤ x - y := min_le_right _ _
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro z hz
      exact hL ⟨by linarith [hz.1], lt_trans hz.2 hyx⟩
    · intro z hz
      exact hL ⟨lt_trans hy.1 hz.1, by linarith [hz.2]⟩
  · exact ⟨ε, hε, hL, hR⟩
  · let δ := min (y - x) ((x + ε) - y)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hxy) (sub_pos.mpr hy.2)
    have hδ₁ : δ ≤ y - x := min_le_left _ _
    have hδ₂ : δ ≤ (x + ε) - y := min_le_right _ _
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro z hz
      exact hR ⟨by linarith [hz.1], lt_trans hz.2 hy.2⟩
    · intro z hz
      exact hR ⟨lt_trans hxy hz.1, by linarith [hz.2]⟩

private lemma isOpen_locallyEmptySet (X : Set ℝ) : IsOpen (locallyEmptySet X) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨ε, hε, hL, hR⟩
  refine ⟨Set.Ioo (x - ε) (x + ε), ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  intro y hy
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · let δ := min (y - (x - ε)) (x - y)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hyx)
    have hδ₁ : δ ≤ y - (x - ε) := min_le_left _ _
    have hδ₂ : δ ≤ x - y := min_le_right _ _
    refine ⟨δ, hδ, ?_, ?_⟩
    · refine hL.mono_left fun z hz => ?_
      exact ⟨by linarith [hz.1], lt_trans hz.2 hyx⟩
    · refine hL.mono_left fun z hz => ?_
      exact ⟨lt_trans hy.1 hz.1, by linarith [hz.2]⟩
  · exact ⟨ε, hε, hL, hR⟩
  · let δ := min (y - x) ((x + ε) - y)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hxy) (sub_pos.mpr hy.2)
    have hδ₁ : δ ≤ y - x := min_le_left _ _
    have hδ₂ : δ ≤ (x + ε) - y := min_le_right _ _
    refine ⟨δ, hδ, ?_, ?_⟩
    · refine hR.mono_left fun z hz => ?_
      exact ⟨by linarith [hz.1], lt_trans hz.2 hy.2⟩
    · refine hR.mono_left fun z hz => ?_
      exact ⟨lt_trans hxy hz.1, by linarith [hz.2]⟩

private lemma disjoint_locallyFull_locallyEmpty (X : Set ℝ) :
    Disjoint (locallyFullSet X) (locallyEmptySet X) := by
  rw [Set.disjoint_left]
  rintro x ⟨ε₁, hε₁, _, hR₁⟩ ⟨ε₂, hε₂, _, hR₂⟩
  let δ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  have hδ₁ : δ ≤ ε₁ := min_le_left ε₁ ε₂
  have hδ₂ : δ ≤ ε₂ := min_le_right ε₁ ε₂
  have h1 : x + δ / 2 ∈ Set.Ioo x (x + ε₁) := ⟨by linarith, by linarith⟩
  have h2 : x + δ / 2 ∈ Set.Ioo x (x + ε₂) := ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hR₂ h2 (hR₁ h1)

/-- For any `IsCakeBundle X`, there are only finitely many points in `ℝ` where `X` fails to have
an unpunctured neighborhood `(x - ε, x + ε)` either wholly inside `X` or wholly disjoint from `X`
(namely, at most the `2 * |L|` interval endpoints of `X`). -/
lemma _root_.LeanCubic.IsCakeBundle.exists_finset_endpoints {X : Set ℝ}
    (hX : IsCakeBundle X) :
    ∃ E : Finset ℝ, ∀ y : ℝ, y ∉ (E : Set ℝ) →
      (∃ ε > 0, Set.Ioo (y - ε) (y + ε) ⊆ X) ∨
      (∃ ε > 0, Disjoint (Set.Ioo (y - ε) (y + ε)) X) := by
  rcases hX with ⟨L, hL, rfl⟩
  induction L with
  | nil =>
      refine ⟨∅, fun y _ => Or.inr ⟨1, zero_lt_one, by simp⟩⟩
  | cons I rest ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      obtain ⟨a, b, hIoo, hIcc⟩ := (hL I (List.mem_cons_self ..)).exists_Ioo_subset_Icc
      obtain ⟨E', hE'⟩ := ih (fun J hJ => hL J (List.mem_cons_of_mem I hJ))
      refine ⟨insert a (insert b E'), fun y hy => ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or] at hy
      rcases hy with ⟨hya, hyb, hyE'⟩
      have hI_nbhd :
          (∃ ε₁ > 0, Set.Ioo (y - ε₁) (y + ε₁) ⊆ I) ∨
          (∃ ε₁ > 0, Disjoint (Set.Ioo (y - ε₁) (y + ε₁)) I) := by
        by_cases hay : a < y
        · by_cases hyb' : y < b
          · refine Or.inl ⟨min (y - a) (b - y), lt_min (sub_pos.mpr hay) (sub_pos.mpr hyb'), ?_⟩
            intro z hz
            exact hIoo ⟨by linarith [hz.1, min_le_left (y - a) (b - y)],
                        by linarith [hz.2, min_le_right (y - a) (b - y)]⟩
          · have hby : b < y := lt_of_le_of_ne (not_lt.mp hyb') (Ne.symm hyb)
            refine Or.inr ⟨y - b, sub_pos.mpr hby, ?_⟩
            rw [Set.disjoint_left]
            intro z hz hzI
            linarith [hz.1, (hIcc hzI).2]
        · have hya' : y < a := lt_of_le_of_ne (not_lt.mp hay) hya
          refine Or.inr ⟨a - y, sub_pos.mpr hya', ?_⟩
          rw [Set.disjoint_left]
          intro z hz hzI
          linarith [hz.2, (hIcc hzI).1]
      rcases hI_nbhd with ⟨ε₁, hε₁, hsub₁⟩ | ⟨ε₁, hε₁, hdisj₁⟩
      · exact Or.inl ⟨ε₁, hε₁, hsub₁.trans Set.subset_union_left⟩
      · rcases hE' y hyE' with ⟨ε₂, hε₂, hsub₂⟩ | ⟨ε₂, hε₂, hdisj₂⟩
        · exact Or.inl ⟨ε₂, hε₂, hsub₂.trans Set.subset_union_right⟩
        · refine Or.inr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
          have hs₁ : Set.Ioo (y - min ε₁ ε₂) (y + min ε₁ ε₂) ⊆ Set.Ioo (y - ε₁) (y + ε₁) :=
            fun z hz => ⟨by linarith [hz.1, min_le_left ε₁ ε₂],
                         by linarith [hz.2, min_le_left ε₁ ε₂]⟩
          have hs₂ : Set.Ioo (y - min ε₁ ε₂) (y + min ε₁ ε₂) ⊆ Set.Ioo (y - ε₂) (y + ε₂) :=
            fun z hz => ⟨by linarith [hz.1, min_le_right ε₁ ε₂],
                         by linarith [hz.2, min_le_right ε₁ ε₂]⟩
          exact (hdisj₁.mono_left hs₁).union_right (hdisj₂.mono_left hs₂)

/-- `essInterior X` differs from any `IsCakeBundle X` by at most a finite set of endpoints. -/
lemma _root_.LeanCubic.IsCakeBundle.finite_symmDiff_essInterior {X : Set ℝ}
    (hX : IsCakeBundle X) :
    ((X \ essInterior X) ∪ (essInterior X \ X)).Finite := by
  obtain ⟨E, hE⟩ := hX.exists_finset_endpoints
  let E₀ : Finset ℝ := insert 0 (insert 1 E)
  refine E₀.finite_toSet.subset ?_
  rintro y (⟨hyX, hynot⟩ | ⟨hyEss, hynotX⟩)
  · by_contra hyE₀
    simp only [E₀, Finset.coe_insert, Set.mem_insert_iff, not_or] at hyE₀
    rcases hyE₀ with ⟨hy0, hy1, hyE⟩
    have hyCake := hX.subset_cake hyX
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hyCake.1 (Ne.symm hy0), lt_of_le_of_ne hyCake.2 hy1⟩
    rcases hE y hyE with ⟨ε, hε, hsub⟩ | ⟨ε, hε, hdisj⟩
    · exact hynot ⟨hy01, ε, hε,
        (fun z hz => hsub ⟨hz.1, by linarith [hz.2]⟩),
        (fun z hz => hsub ⟨by linarith [hz.1], hz.2⟩)⟩
    · exact Set.disjoint_left.mp hdisj ⟨by linarith, by linarith⟩ hyX
  · by_contra hyE₀
    simp only [E₀, Finset.coe_insert, Set.mem_insert_iff, not_or] at hyE₀
    rcases hyE₀ with ⟨_, _, hyE⟩
    rcases hE y hyE with ⟨ε, hε, hsub⟩ | ⟨ε, hε, hdisj⟩
    · exact hynotX (hsub ⟨by linarith, by linarith⟩)
    · rcases hyEss with ⟨_, ε', hε', hL, _⟩
      let δ := min ε ε'
      have hδ : 0 < δ := lt_min hε hε'
      have hδ₁ : δ ≤ ε := min_le_left ε ε'
      have hδ₂ : δ ≤ ε' := min_le_right ε ε'
      have hz1 : y - δ / 2 ∈ Set.Ioo (y - ε) (y + ε) := ⟨by linarith, by linarith⟩
      have hz2 : y - δ / 2 ∈ Set.Ioo (y - ε') y := ⟨by linarith, by linarith⟩
      exact Set.disjoint_left.mp hdisj hz1 (hL hz2)

lemma _root_.LeanCubic.IsCakeBundle.essInterior_ae_eq {X : Set ℝ} (hX : IsCakeBundle X)
    (μ : Measure ℝ) [NullSingletonClass μ] :
    essInterior X =ᵐ[μ] X := by
  rw [ae_eq_set]
  have hzero := hX.finite_symmDiff_essInterior.measure_zero μ
  exact ⟨measure_mono_null Set.subset_union_right hzero,
         measure_mono_null Set.subset_union_left hzero⟩

/-- Connectedness dichotomy on any open interval `(u, w) ⊆ (0, 1)` containing no boundary of `X`:
either `(u, w) ⊆ essInterior X` or `Disjoint (u, w) (essInterior X)`. -/
lemma open_interval_dichotomy_of_no_boundary {X : Set ℝ} {u w : ℝ}
    (hu0 : 0 ≤ u) (huw : u < w) (hw1 : w ≤ 1)
    (hno : ∀ x ∈ Set.Ioo u w, ¬ IsPieceBoundary X x) :
    Set.Ioo u w ⊆ essInterior X ∨ Disjoint (Set.Ioo u w) (essInterior X) := by
  have hIoo01 : Set.Ioo u w ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨lt_of_le_of_lt hu0 hx.1, lt_of_lt_of_le hx.2 hw1⟩
  have hcover : Set.Ioo u w ⊆ locallyFullSet X ∪ locallyEmptySet X := by
    intro x hx
    have hnb := hno x hx
    have hlc : IsLocallyConstAt X x := by
      by_contra hnot
      exact hnb ⟨hIoo01 hx, hnot⟩
    rcases hlc with ⟨ε, hε, hfull | hempty⟩
    · exact Or.inl ⟨ε, hε, hfull⟩
    · exact Or.inr ⟨ε, hε, hempty⟩
  by_cases hne_empty : (Set.Ioo u w ∩ locallyEmptySet X).Nonempty
  · right
    rw [Set.disjoint_left]
    intro x hxuw hxess
    have hxfull : x ∈ locallyFullSet X := hxess.2
    have hne_full : (Set.Ioo u w ∩ locallyFullSet X).Nonempty := ⟨x, hxuw, hxfull⟩
    obtain ⟨z, _, hzfull, hzempty⟩ :=
      (isConnected_Ioo huw).isPreconnected (locallyFullSet X) (locallyEmptySet X)
        (isOpen_locallyFullSet X) (isOpen_locallyEmptySet X) hcover hne_full hne_empty
    exact Set.disjoint_left.mp (disjoint_locallyFull_locallyEmpty X) hzfull hzempty
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hne_empty
    intro x hxuw
    refine ⟨hIoo01 hxuw, ?_⟩
    rcases hcover hxuw with hxfull | hxempty
    · exact hxfull
    · exfalso
      have : x ∈ (∅ : Set ℝ) := hne_empty ▸ ⟨hxuw, hxempty⟩
      exact this

/-- If `X` has no isolated missing or extra points in `(u, w) ⊆ (0, 1)` (e.g., `X = essInterior Y`
or a union of intervals without isolated endpoints) and no boundary of `X` lies in `(u, w)`, then
literally `(u, w) ⊆ X ∨ Disjoint (u, w) X`. -/
lemma open_interval_subset_or_disjoint_of_clean {X : Set ℝ} {u w : ℝ}
    (hu0 : 0 ≤ u) (huw : u < w) (hw1 : w ≤ 1)
    (hclean : ∀ x ∈ Set.Ioo u w,
      (∃ ε > 0, Set.Ioo (x - ε) (x + ε) ⊆ X) ∨ (∃ ε > 0, Disjoint (Set.Ioo (x - ε) (x + ε)) X))
    (hno : ∀ x ∈ Set.Ioo u w, ¬ IsPieceBoundary X x) :
    Set.Ioo u w ⊆ X ∨ Disjoint (Set.Ioo u w) X := by
  rcases open_interval_dichotomy_of_no_boundary hu0 huw hw1 hno with hfull | hempty
  · left
    intro x hx
    rcases hclean x hx with ⟨ε, hε, hsub⟩ | ⟨ε, hε, hdisj⟩
    · exact hsub ⟨by linarith, by linarith⟩
    · rcases (hfull hx).2 with ⟨ε', hε', hL, _⟩
      let δ := min ε ε'
      have hδ : 0 < δ := lt_min hε hε'
      have hδ₁ : δ ≤ ε := min_le_left ε ε'
      have hδ₂ : δ ≤ ε' := min_le_right ε ε'
      have hz1 : x - δ / 2 ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
      have hz2 : x - δ / 2 ∈ Set.Ioo (x - ε') x := ⟨by linarith, by linarith⟩
      exact False.elim (Set.disjoint_left.mp hdisj hz1 (hL hz2))
  · right
    rw [Set.disjoint_left]
    intro x hx hxX
    rcases hclean x hx with ⟨ε, hε, hsub⟩ | ⟨ε, hε, hdisj⟩
    · have hxess : x ∈ essInterior X :=
        ⟨⟨lt_of_le_of_lt hu0 hx.1, lt_of_lt_of_le hx.2 hw1⟩, ε, hε,
          (fun z hz => hsub ⟨hz.1, by linarith [hz.2]⟩),
          (fun z hz => hsub ⟨by linarith [hz.1], hz.2⟩)⟩
      exact Set.disjoint_left.mp hempty hx hxess
    · exact Set.disjoint_left.mp hdisj ⟨by linarith, by linarith⟩ hxX

/-- Grid-cell dichotomy: if `IsCakeBundle X` and every boundary of `X` belongs to grid `P`, then
on every open cell `openCell P r` of `P`, either `openCell P r ⊆ essInterior X` (so `openCell P r \ X`
is finite and `X` has full measure on `cell P r`) or `Disjoint (openCell P r) (essInterior X)`
(so `openCell P r ∩ X` is finite and `X` has measure zero on `cell P r`). -/
lemma _root_.LeanCubic.IsCakeBundle.openCell_dichotomy {X : Set ℝ} (hX : IsCakeBundle X)
    {P : Finset ℝ} (hP : IsGrid P) (hbound : ∀ x, IsPieceBoundary X x → x ∈ P)
    (r : Fin (numCells P)) :
    (openCell P r ⊆ essInterior X ∧ (openCell P r \ X).Finite) ∨
    (Disjoint (openCell P r) (essInterior X) ∧ (openCell P r ∩ X).Finite) := by
  have hno : ∀ x ∈ openCell P r, ¬ IsPieceBoundary X x := by
    intro x hx hbx
    exact Set.disjoint_left.mp (disjoint_openCell_grid P r) hx (hbound x hbx)
  rcases open_interval_dichotomy_of_no_boundary (hP.cellLeft_nonneg r)
      (cellLeft_lt_cellRight P r) (hP.cellRight_le_one r) hno with hfull | hempty
  · left
    refine ⟨hfull, hX.finite_symmDiff_essInterior.subset ?_⟩
    intro x ⟨hxcell, hxnotX⟩
    exact Or.inr ⟨hfull hxcell, hxnotX⟩
  · right
    refine ⟨hempty, hX.finite_symmDiff_essInterior.subset ?_⟩
    intro x ⟨hxcell, hxX⟩
    exact Or.inl ⟨hxX, fun hxess => Set.disjoint_left.mp hempty hxcell hxess⟩

/-- The set of cells of grid `P` owned by piece `X` (having positive overlap length with `X`). -/
noncomputable def ownedCells (P : Finset ℝ) (X : Set ℝ) : Finset (Fin (numCells P)) :=
  Finset.univ.filter fun r => 0 < volume.real (X ∩ cell P r)

lemma _root_.LeanCubic.IsCakeBundle.cell_val_dichotomy {X : Set ℝ} (hX : IsCakeBundle X)
    {P : Finset ℝ} (hP : IsGrid P) (hbound : ∀ x, IsPieceBoundary X x → x ∈ P)
    (r : Fin (numCells P)) :
    (r ∈ ownedCells P X ∧
      openCell P r ⊆ essInterior X ∧
      volume.real (X ∩ cell P r) = cellLen P r ∧
      ∀ v : CakeValuation, v.val (X ∩ cell P r) = v.val (cell P r)) ∨
    (r ∉ ownedCells P X ∧
      Disjoint (openCell P r) (essInterior X) ∧
      volume.real (X ∩ cell P r) = 0 ∧
      ∀ v : CakeValuation, v.val (X ∩ cell P r) = 0) := by
  have hfin_open : volume (openCell P r) ≠ ∞ :=
    (by simp [openCell] : volume (openCell P r) < ∞).ne
  rcases hX.openCell_dichotomy hP hbound r with ⟨hfull, hfin_diff⟩ | ⟨hempty, hfin_inter⟩
  · left
    have hvol_eq : volume.real (X ∩ cell P r) = cellLen P r := by
      rw [← measureReal_inter_openCell_eq_cell P r X volume, Set.inter_comm]
      have hfin_d : volume (openCell P r \ X) ≠ ∞ :=
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by simp [openCell])).ne
      have hdiff0 : volume.real (openCell P r \ X) = 0 := by
        rw [measureReal_eq_zero_iff hfin_d]
        exact hfin_diff.measure_zero volume
      have hsum :=
        measureReal_inter_add_sdiff (μ := volume) (s := openCell P r) hX.measurableSet hfin_open
      rw [hdiff0, add_zero, volume_real_openCell] at hsum
      exact hsum
    have hmem : r ∈ ownedCells P X := by
      simp [ownedCells, hvol_eq, cellLen_pos P r]
    refine ⟨hmem, hfull, hvol_eq, fun v => ?_⟩
    have hv_eq : v.val (X ∩ cell P r) = v.val (openCell P r ∩ X) := by
      unfold CakeValuation.val
      rw [← measureReal_inter_openCell_eq_cell P r X v.measure, Set.inter_comm]
    rw [hv_eq, ← v.val_openCell_eq_val_cell P r]
    have hdiff0 : v.val (openCell P r \ X) = 0 := by
      rw [CakeValuation.val, measureReal_eq_zero_iff]
      exact hfin_diff.measure_zero v.measure
    have hsum := measureReal_inter_add_sdiff (μ := v.measure) (s := openCell P r) hX.measurableSet
    change v.val (openCell P r ∩ X) + v.val (openCell P r \ X) = v.val (openCell P r) at hsum
    linarith
  · right
    have hvol0 : volume.real (X ∩ cell P r) = 0 := by
      have hfin_i : volume (openCell P r ∩ X) ≠ ∞ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp [openCell])).ne
      rw [← measureReal_inter_openCell_eq_cell P r X volume, Set.inter_comm,
          measureReal_eq_zero_iff hfin_i]
      exact hfin_inter.measure_zero volume
    have hnotmem : r ∉ ownedCells P X := by
      simp [ownedCells, hvol0]
    refine ⟨hnotmem, hempty, hvol0, fun v => ?_⟩
    unfold CakeValuation.val
    rw [← measureReal_inter_openCell_eq_cell P r X v.measure, Set.inter_comm,
        measureReal_eq_zero_iff]
    exact hfin_inter.measure_zero v.measure

/-- If every boundary of `IsCakeBundle X` lies in grid `P`, then for every `v : CakeValuation`,
`v.val X` equals the sum of `v.val (cell P r)` over `r ∈ ownedCells P X`. -/
lemma _root_.LeanCubic.IsCakeBundle.val_eq_sum_ownedCells {X : Set ℝ}
    (hX : IsCakeBundle X) {P : Finset ℝ} (hP : IsGrid P)
    (hbound : ∀ x, IsPieceBoundary X x → x ∈ P) (v : CakeValuation) :
    v.val X = ∑ r ∈ ownedCells P X, v.val (cell P r) := by
  rw [v.val_eq_sum_inter_cell hP hX.measurableSet hX.subset_cake]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ownedCells P X)]
  have hfilter : Finset.univ.filter (· ∈ ownedCells P X) = ownedCells P X := by
    ext r; simp
  rw [hfilter]
  have hzero : ∑ r ∈ Finset.univ.filter (· ∉ ownedCells P X), v.val (X ∩ cell P r) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hnot : r ∉ ownedCells P X := (Finset.mem_filter.mp hr).2
    rcases hX.cell_val_dichotomy hP hbound r with ⟨hmem, _, _, _⟩ | ⟨_, _, _, hv0⟩
    · exact absurd hmem hnot
    · exact hv0 v
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  rcases hX.cell_val_dichotomy hP hbound r with ⟨_, _, _, hveq⟩ | ⟨hnot, _, _, _⟩
  · exact hveq v
  · exact absurd hr hnot

/-- If every boundary of `IsCakeBundle X` lies in grid `P`, then `volume.real X` is the sum of
`cellLen P r` over `r ∈ ownedCells P X`. -/
lemma _root_.LeanCubic.IsCakeBundle.volume_real_eq_sum_ownedCells {X : Set ℝ}
    (hX : IsCakeBundle X) {P : Finset ℝ} (hP : IsGrid P)
    (hbound : ∀ x, IsPieceBoundary X x → x ∈ P) :
    volume.real X = ∑ r ∈ ownedCells P X, cellLen P r := by
  rw [← uniformValuation_val_of_subset hX.subset_cake,
      hX.val_eq_sum_ownedCells hP hbound uniformValuation]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [uniformValuation_val_of_subset (hP.cell_subset_cake r), volume_real_cell]

/-- If every boundary of `IsCakeBundle X` lies in grid `P`, then `|X| ∈ 𝓛(P)` (`gridLengths P`). -/
lemma _root_.LeanCubic.IsCakeBundle.volume_real_mem_gridLengths {X : Set ℝ}
    (hX : IsCakeBundle X) {P : Finset ℝ} (hP : IsGrid P)
    (hbound : ∀ x, IsPieceBoundary X x → x ∈ P) :
    volume.real X ∈ gridLengths P := by
  rw [hX.volume_real_eq_sum_ownedCells hP hbound]
  exact sum_cellLen_mem_gridLengths P (ownedCells P X)

/-- Any piece `Y` disjoint from `X` (where `IsCakeBundle X` has all boundaries in `P`) cannot
share any owned cell of `P` with `X`. -/
lemma _root_.LeanCubic.IsCakeBundle.disjoint_ownedCells_of_disjoint {X Y : Set ℝ}
    (hX : IsCakeBundle X) {P : Finset ℝ} (hP : IsGrid P)
    (hbound : ∀ x, IsPieceBoundary X x → x ∈ P) (hdisj : Disjoint X Y) :
    Disjoint (ownedCells P X) (ownedCells P Y) := by
  rw [Finset.disjoint_left]
  intro r hrX hrY
  rcases hX.cell_val_dichotomy hP hbound r with ⟨_, _, hvolX, _⟩ | ⟨hnot, _, _, _⟩
  · have hposY : 0 < volume.real (Y ∩ cell P r) := (Finset.mem_filter.mp hrY).2
    have hdisj_r : Disjoint (X ∩ cell P r) (Y ∩ cell P r) :=
      hdisj.mono Set.inter_subset_left Set.inter_subset_left
    have hmeasX : MeasurableSet (X ∩ cell P r) := hX.measurableSet.inter (measurableSet_cell P r)
    have hfinX : volume (X ∩ cell P r) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [cell])).ne
    have hfinY : volume (Y ∩ cell P r) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [cell])).ne
    have hfinCell : volume (cell P r) ≠ ∞ :=
      (by simp [cell] : volume (cell P r) < ∞).ne
    have hle : volume.real (X ∩ cell P r) + volume.real (Y ∩ cell P r) ≤
        volume.real (cell P r) := by
      rw [← measureReal_union' hdisj_r hmeasX hfinX hfinY]
      exact measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        hfinCell
    rw [hvolX, volume_real_cell] at hle
    linarith
  · exact hnot hrX

/-! #### Robertson–Webb query points and Lemma 2.2 (`lb:ties`) -/

private def listGetOrZero : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetOrZero xs k

private lemma listGetOrZero_append_left :
    ∀ (rs : List ℝ) (r : ℝ) {k : ℕ}, k < rs.length →
      listGetOrZero (rs ++ [r]) k = listGetOrZero rs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, r, _ + 1, hk =>
      listGetOrZero_append_left xs r (Nat.lt_of_succ_lt_succ hk)

private lemma listGetOrZero_append_length :
    ∀ (rs : List ℝ) (r : ℝ), listGetOrZero (rs ++ [r]) rs.length = r
  | [], _ => rfl
  | _ :: xs, r => listGetOrZero_append_length xs r

/-- Robertson–Webb query points of buyer `a` from a single action `act` with reply `r`:
`{u, w}` for `eval a u w`, `{u, r}` for `cut a u t` with reply `r`, and `∅` otherwise. -/
noncomputable def rwStepQueryPoints {n : ℕ} (act : RWAction n) (r : ℝ) (a : Fin n) :
    Finset ℝ :=
  match act with
  | .done _ => ∅
  | .eval i u w => if i = a then {u, w} else ∅
  | .cut i u _t => if i = a then {u, r} else ∅

/-- Robertson–Webb query points `rwQueryPoints P V rs a` of buyer `a` along transcript `rs` of
protocol `P` on profile `V`. -/
noncomputable def rwQueryPoints {n : ℕ} (P : RWProtocol n) (_V : Fin n → CakeValuation)
    (rs : List ℝ) (a : Fin n) : Finset ℝ :=
  (Finset.range rs.length).biUnion fun k =>
    rwStepQueryPoints (P.step (rs.take k)) (listGetOrZero rs k) a

lemma rwQueryPoints_indep {n : ℕ} (P : RWProtocol n) (V₁ V₂ : Fin n → CakeValuation)
    (rs : List ℝ) (a : Fin n) :
    rwQueryPoints P V₁ rs a = rwQueryPoints P V₂ rs a :=
  rfl

@[simp]
lemma rwQueryPoints_nil {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation) (a : Fin n) :
    rwQueryPoints P V [] a = ∅ := by
  simp [rwQueryPoints]

lemma rwQueryPoints_snoc {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    (rs : List ℝ) (r : ℝ) (a : Fin n) :
    rwQueryPoints P V (rs ++ [r]) a =
      rwQueryPoints P V rs a ∪ rwStepQueryPoints (P.step rs) r a := by
  unfold rwQueryPoints
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.biUnion_insert,
      Finset.union_comm]
  congr 1
  · refine Finset.biUnion_congr rfl fun k hk => ?_
    have hlt : k < rs.length := Finset.mem_range.mp hk
    rw [List.take_append_of_le_length hlt.le, listGetOrZero_append_left rs r hlt]
  · rw [List.take_left, listGetOrZero_append_length]

lemma rwQueryPoints_snoc_eval_self {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    {rs : List ℝ} {a : Fin n} {u w r : ℝ} (hstep : P.step rs = .eval a u w) :
    rwQueryPoints P V (rs ++ [r]) a = rwQueryPoints P V rs a ∪ {u, w} := by
  rw [rwQueryPoints_snoc, hstep]
  simp [rwStepQueryPoints]

lemma rwQueryPoints_snoc_cut_self {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    {rs : List ℝ} {a : Fin n} {u t b : ℝ} (hstep : P.step rs = .cut a u t) :
    rwQueryPoints P V (rs ++ [b]) a = rwQueryPoints P V rs a ∪ {u, b} := by
  rw [rwQueryPoints_snoc, hstep]
  simp [rwStepQueryPoints]

lemma rwQueryPoints_mono_append {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    (rs tail : List ℝ) (a : Fin n) :
    rwQueryPoints P V rs a ⊆ rwQueryPoints P V (rs ++ tail) a := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail' r ih =>
      rw [← List.append_assoc, rwQueryPoints_snoc]
      exact ih.trans Finset.subset_union_left

lemma rwQueryPoints_mono_prefix {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    {rs₁ rs₂ : List ℝ} (hpref : rs₁.IsPrefix rs₂) (a : Fin n) :
    rwQueryPoints P V rs₁ a ⊆ rwQueryPoints P V rs₂ a := by
  obtain ⟨tail, rfl⟩ := hpref
  exact rwQueryPoints_mono_append P V rs₁ tail a

lemma rwQueryPoints_subset_cake {n : ℕ} {P : RWProtocol n} {V : Fin n → CakeValuation}
    {rs : List ℝ} (hrs : IsReachableTranscript P V rs) (a : Fin n) :
    ∀ x ∈ rwQueryPoints P V rs a, x ∈ Cake := by
  induction hrs with
  | nil => simp
  | @snoc rs' r _ hl ih =>
      rw [rwQueryPoints_snoc]
      intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact ih x hx₁
      · cases hstep : P.step rs' with
        | done _ =>
            rw [hstep] at hl
            exact False.elim hl
        | eval i u w =>
            rw [hstep] at hl hx₂
            rcases hl with ⟨hu0, huw, hw1, _⟩
            simp only [rwStepQueryPoints] at hx₂
            split_ifs at hx₂ with hia
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂
              rcases hx₂ with rfl | rfl
              · exact ⟨hu0, huw.trans hw1⟩
              · exact ⟨hu0.trans huw, hw1⟩
            · simp at hx₂
        | cut i u t =>
            rw [hstep] at hl hx₂
            rcases hl with ⟨hu0, hu1, _, _, hur, hr1, _⟩
            simp only [rwStepQueryPoints] at hx₂
            split_ifs at hx₂ with hia
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂
              rcases hx₂ with rfl | rfl
              · exact ⟨hu0, hu1⟩
              · exact ⟨hu0.trans hur, hr1⟩
            · simp at hx₂

lemma card_rwQueryPoints_le {n : ℕ} (P : RWProtocol n) (V : Fin n → CakeValuation)
    (rs : List ℝ) (a : Fin n) :
    (rwQueryPoints P V rs a).card ≤ 2 * rs.length := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton rs' r ih =>
      rw [rwQueryPoints_snoc, List.length_append, List.length_singleton]
      have hstep_le : (rwStepQueryPoints (P.step rs') r a).card ≤ 2 := by
        cases P.step rs' with
        | done _ => simp [rwStepQueryPoints]
        | eval i u w =>
            simp only [rwStepQueryPoints]
            split_ifs
            · exact le_trans (Finset.card_insert_le _ _) (by simp)
            · simp
        | cut i u t =>
            simp only [rwStepQueryPoints]
            split_ifs
            · exact le_trans (Finset.card_insert_le _ _) (by simp)
            · simp
      calc
        (rwQueryPoints P V rs' a ∪ rwStepQueryPoints (P.step rs') r a).card
            ≤ (rwQueryPoints P V rs' a).card +
                (rwStepQueryPoints (P.step rs') r a).card := Finset.card_union_le _ _
        _ ≤ 2 * rs'.length + 2 := Nat.add_le_add ih hstep_le
        _ = 2 * (rs'.length + 1) := by ring

/-! #### Perturbation invariance and proof of Lemma 2.2 (`lb:ties`) -/

/-- Transcript reachability invariance when buyer `a`'s valuation is replaced by `v'` that agrees
with `V a` on every interval `[u, w] ⊆ Cake` whose endpoints `u, w` avoid an open interval
`(c, d)` (`d ≤ 1`) containing no query point of `a`. -/
lemma _root_.LeanCubic.IsReachableTranscript.of_update_disjoint {n : ℕ} {P : RWProtocol n}
    {V : Fin n → CakeValuation} {rs : List ℝ} (hrs : IsReachableTranscript P V rs)
    {a : Fin n} {v' : CakeValuation} {c d : ℝ} (hd1 : d ≤ 1)
    (hdisj : Disjoint (Set.Ioo c d) (rwQueryPoints P V rs a : Set ℝ))
    (hagree : ∀ u w : ℝ, u ∈ Cake → w ∈ Cake →
      u ∉ Set.Ioo c d → w ∉ Set.Ioo c d →
      v'.val (Set.Icc u w) = (V a).val (Set.Icc u w)) :
    IsReachableTranscript P (Function.update V a v') rs := by
  induction hrs with
  | nil => exact .nil
  | @snoc rs' r _ hl ih =>
      rw [rwQueryPoints_snoc, Finset.coe_union] at hdisj
      have hdisj_prev : Disjoint (Set.Ioo c d) (rwQueryPoints P V rs' a : Set ℝ) :=
        hdisj.mono_right Set.subset_union_left
      have hdisj_step : Disjoint (Set.Ioo c d) (rwStepQueryPoints (P.step rs') r a : Set ℝ) :=
        hdisj.mono_right Set.subset_union_right
      refine (ih hdisj_prev).snoc ?_
      cases hstep : P.step rs' with
      | done _ =>
          rw [hstep] at hl
          exact False.elim hl
      | eval i u w =>
          rw [hstep] at hl hdisj_step
          rcases hl with ⟨hu0, huw, hw1, hr⟩
          by_cases hia : i = a
          · subst hia
            simp only [rwStepQueryPoints, ↓reduceIte, Finset.coe_insert,
              Finset.coe_singleton] at hdisj_step
            have hu_not : u ∉ Set.Ioo c d := fun hu =>
              Set.disjoint_left.mp hdisj_step hu (Set.mem_insert u _)
            have hw_not : w ∉ Set.Ioo c d := fun hw =>
              Set.disjoint_left.mp hdisj_step hw (Set.mem_insert_of_mem u rfl)
            refine ⟨hu0, huw, hw1, ?_⟩
            rw [Function.update_self, hagree u w ⟨hu0, huw.trans hw1⟩ ⟨hu0.trans huw, hw1⟩
                  hu_not hw_not]
            exact hr
          · refine ⟨hu0, huw, hw1, ?_⟩
            rw [Function.update_of_ne hia]
            exact hr
      | cut i u t =>
          rw [hstep] at hl hdisj_step
          rcases hl with ⟨hu0, hu1, ht0, ht1, hur, hr1, hval⟩
          by_cases hia : i = a
          · subst hia
            simp only [rwStepQueryPoints, ↓reduceIte, Finset.coe_insert,
              Finset.coe_singleton] at hdisj_step
            have hu_not : u ∉ Set.Ioo c d := fun hu =>
              Set.disjoint_left.mp hdisj_step hu (Set.mem_insert u _)
            have hr_not : r ∉ Set.Ioo c d := fun hr_in =>
              Set.disjoint_left.mp hdisj_step hr_in (Set.mem_insert_of_mem u rfl)
            have h1_not : (1 : ℝ) ∉ Set.Ioo c d := fun h1 =>
              lt_irrefl (1 : ℝ) (lt_of_lt_of_le h1.2 hd1)
            refine ⟨hu0, hu1, ht0, ?_, hur, hr1, ?_⟩
            · rw [Function.update_self,
                  hagree u 1 ⟨hu0, hu1⟩ one_mem_cake hu_not h1_not]
              exact ht1
            · rw [Function.update_self,
                  hagree u r ⟨hu0, hu1⟩ ⟨hu0.trans hur, hr1⟩ hu_not hr_not]
              exact hval
          · refine ⟨hu0, hu1, ht0, ?_, hur, hr1, ?_⟩
            · rwa [Function.update_of_ne hia]
            · rwa [Function.update_of_ne hia]

private lemma exists_pos_disjoint_Ioo_of_notMem (S : Finset ℝ) {x : ℝ} (hx : x ∉ S) :
    ∃ δ > 0, Disjoint (Set.Ioo (x - δ) (x + δ)) (S : Set ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨1, zero_lt_one, by simp⟩
  | insert y S' _ ih =>
      simp only [Finset.mem_insert, not_or] at hx
      rcases hx with ⟨hxy, hxS'⟩
      obtain ⟨δ', hδ', hdisj'⟩ := ih hxS'
      have hdist : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      have hsub : Set.Ioo (x - min |y - x| δ') (x + min |y - x| δ') ⊆
          Set.Ioo (x - δ') (x + δ') := fun z hz =>
        ⟨by linarith [hz.1, min_le_right |y - x| δ'],
         by linarith [hz.2, min_le_right |y - x| δ']⟩
      refine ⟨min |y - x| δ', lt_min hdist hδ', ?_⟩
      rw [Finset.coe_insert, Set.disjoint_insert_right]
      refine ⟨?_, hdisj'.mono_left hsub⟩
      intro hy_in
      have h1 : y - x < min |y - x| δ' := by linarith [hy_in.2]
      have h2 : -(min |y - x| δ') < y - x := by linarith [hy_in.1]
      have habs : |y - x| < min |y - x| δ' := abs_lt.mpr ⟨h2, h1⟩
      exact lt_irrefl _ (lt_of_lt_of_le habs (min_le_left _ _))

private lemma exists_cell_superset_of_disjoint_grid {G : Finset ℝ} (hG : IsGrid G)
    {u w : ℝ} (hu0 : 0 ≤ u) (huw : u < w) (hw1 : w ≤ 1)
    (hdisj : Disjoint (Set.Ioo u w) (G : Set ℝ)) :
    ∃ r : Fin (numCells G), Set.Ioo u w ⊆ openCell G r := by
  have hm_uw : (u + w) / 2 ∈ Set.Ioo u w := ⟨by linarith, by linarith⟩
  have hm_cake : (u + w) / 2 ∈ Cake := ⟨by linarith, by linarith⟩
  have hm_notG : (u + w) / 2 ∉ (G : Set ℝ) := Set.disjoint_left.mp hdisj hm_uw
  have hm_union : (u + w) / 2 ∈ ⋃ r : Fin (numCells G), openCell G r := by
    rw [hG.iUnion_openCell]
    exact ⟨hm_cake, hm_notG⟩
  obtain ⟨r, hmr⟩ := Set.mem_iUnion.mp hm_union
  refine ⟨r, ?_⟩
  have hL : cellLeft G r ≤ u := by
    by_contra hlt
    push Not at hlt
    have hmem : cellLeft G r ∈ Set.Ioo u w := ⟨hlt, lt_trans hmr.1 hm_uw.2⟩
    exact Set.disjoint_left.mp hdisj hmem (cellLeft_mem G r)
  have hR : w ≤ cellRight G r := by
    by_contra hlt
    push Not at hlt
    have hmem : cellRight G r ∈ Set.Ioo u w := ⟨lt_trans hm_uw.1 hmr.2, hlt⟩
    exact Set.disjoint_left.mp hdisj hmem (cellRight_mem G r)
  exact fun z hz => ⟨lt_of_le_of_lt hL hz.1, lt_of_lt_of_le hz.2 hR⟩

private noncomputable def sideInd (X J : Set ℝ) : ℝ :=
  if J ⊆ X then 1 else 0

private lemma volume_real_inter_eq_sideInd_mul {X : Set ℝ} {u w p q : ℝ}
    (huw : u < w) (hpq : p ≤ q) (hsub : Set.Icc p q ⊆ Set.Ioo u w)
    (hdich : Set.Ioo u w ⊆ X ∨ Disjoint (Set.Ioo u w) X) :
    volume.real (X ∩ Set.Icc p q) = sideInd X (Set.Ioo u w) * (q - p) := by
  unfold sideInd
  split_ifs with hin
  · rw [one_mul, Set.inter_eq_right.mpr (hsub.trans hin),
        Real.volume_real_Icc_of_le hpq]
  · rcases hdich with hin' | hdisj
    · exact absurd hin' hin
    · rw [zero_mul]
      have hempty : X ∩ Set.Icc p q = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z ⟨hzX, hzpq⟩
        exact Set.disjoint_left.mp hdisj (hsub hzpq) hzX
      have _ := huw
      simp [hempty]

private lemma sideInd_eq_iff_subset {X : Set ℝ} {u w : ℝ} (huw : u < w)
    (hdich : Set.Ioo u w ⊆ X ∨ Disjoint (Set.Ioo u w) X) :
    (sideInd X (Set.Ioo u w) = 1 ↔ Set.Ioo u w ⊆ X) ∧
    (sideInd X (Set.Ioo u w) = 0 ↔ Disjoint (Set.Ioo u w) X) := by
  have hnot_both : ¬ (Set.Ioo u w ⊆ X ∧ Disjoint (Set.Ioo u w) X) := by
    rintro ⟨hin, hdisj⟩
    have hm : (u + w) / 2 ∈ Set.Ioo u w := ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hm (hin hm)
  unfold sideInd
  constructor
  · split_ifs with h
    · simp [h]
    · simp [h]
  · split_ifs with h
    · exact ⟨by norm_num, fun hd => absurd ⟨h, hd⟩ hnot_both⟩
    · rcases hdich with hin | hd
      · exact absurd hin h
      · simp [hd]

/-- **Lemma 2.2 (`lb:ties`, Section 2.1, p. 2)**:
In the output allocation `A` of a correct deterministic Robertson–Webb protocol `P` along a
reachable halting transcript `rs` on profile `V`, if buyer `a` has strictly positive piecewise
constant density (`IsPosPiecewiseConst (V a)`) and values her own piece `A a` and another buyer's
piece `A b` (`a ≠ b`) equally, then every boundary of `A a` or `A b` is a query point of `a`. -/
theorem ties_boundary_mem_rwQueryPoints {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    {rs : List ℝ} {A : Fin n → Set ℝ} {a b : Fin n}
    (hVa : IsPosPiecewiseConst (V a))
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    (hab : a ≠ b) (htie : (V a).val (A a) = (V a).val (A b))
    {x : ℝ} (hbound : IsPieceBoundary (A a) x ∨ IsPieceBoundary (A b) x) :
    x ∈ rwQueryPoints P V rs a := by
  by_contra hx_not_mem
  have hcef : IsCompleteEnvyFree V A :=
    (hP.mustSucceed_of_reachable hrs).completeEnvyFree_of_done hdone
  have halloc : IsAllocation A := hcef.1
  have hAa : IsCakeBundle (A a) := halloc.1 a
  have hAb : IsCakeBundle (A b) := halloc.1 b
  have hdisj_ab : Disjoint (A a) (A b) := halloc.2 hab
  have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases hbound with hb | hb <;> exact hb.mem_Ioo
  rcases hVa with ⟨G, hG, d₀, hd₀, hVa_eq⟩
  -- Choose radius `δ > 0` isolating `x` from query points of `a`, grid points of `G \ {x}`,
  -- cake endpoints `{0, 1}`, and other piece boundaries of `A a` and `A b`.
  obtain ⟨δ₁, hδ₁, hdisj_Q⟩ :=
    exists_pos_disjoint_Ioo_of_notMem (rwQueryPoints P V rs a) hx_not_mem
  obtain ⟨δ₂, hδ₂, hdisj_G⟩ :=
    exists_pos_disjoint_Ioo_of_notMem (G.erase x) (Finset.notMem_erase x G)
  obtain ⟨δ₃, hδ₃, hAa_L_raw, hAa_R_raw⟩ := hAa.exists_side_dichotomy x
  obtain ⟨δ₄, hδ₄, hAb_L_raw, hAb_R_raw⟩ := hAb.exists_side_dichotomy x
  let δ := min (min x (1 - x)) (min (min δ₁ δ₂) (min δ₃ δ₄))
  have hδ : 0 < δ :=
    lt_min (lt_min hx01.1 (sub_pos.mpr hx01.2))
      (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
  have hδ_le_x : δ ≤ x := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_1x : δ ≤ 1 - x := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_1 : δ ≤ δ₁ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_2 : δ ≤ δ₂ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_3 : δ ≤ δ₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_4 : δ ≤ δ₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let L := Set.Ioo (x - δ) x
  let R := Set.Ioo x (x + δ)
  have hsubL₃ : L ⊆ Set.Ioo (x - δ₃) x := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hsubR₃ : R ⊆ Set.Ioo x (x + δ₃) := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hsubL₄ : L ⊆ Set.Ioo (x - δ₄) x := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hsubR₄ : R ⊆ Set.Ioo x (x + δ₄) := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hAa_L : L ⊆ A a ∨ Disjoint L (A a) :=
    hAa_L_raw.imp (hsubL₃.trans ·) (·.mono_left hsubL₃)
  have hAa_R : R ⊆ A a ∨ Disjoint R (A a) :=
    hAa_R_raw.imp (hsubR₃.trans ·) (·.mono_left hsubR₃)
  have hAb_L : L ⊆ A b ∨ Disjoint L (A b) :=
    hAb_L_raw.imp (hsubL₄.trans ·) (·.mono_left hsubL₄)
  have hAb_R : R ⊆ A b ∨ Disjoint R (A b) :=
    hAb_R_raw.imp (hsubR₄.trans ·) (·.mono_left hsubR₄)
  -- Each of `L = (x - δ, x)` and `R = (x, x + δ)` lies inside a single open cell of `G`.
  have hdisj_LG : Disjoint L (G : Set ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hzG
    have hzne : z ≠ x := ne_of_lt hz.2
    have hz_erase : z ∈ (G.erase x : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne, hzG⟩)
    have hz_δ₂ : z ∈ Set.Ioo (x - δ₂) (x + δ₂) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact Set.disjoint_left.mp hdisj_G hz_δ₂ hz_erase
  have hdisj_RG : Disjoint R (G : Set ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hzG
    have hzne : z ≠ x := ne_of_gt hz.1
    have hz_erase : z ∈ (G.erase x : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne, hzG⟩)
    have hz_δ₂ : z ∈ Set.Ioo (x - δ₂) (x + δ₂) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact Set.disjoint_left.mp hdisj_G hz_δ₂ hz_erase
  obtain ⟨r_L, hr_L⟩ := exists_cell_superset_of_disjoint_grid hG
    (by linarith) (by linarith : x - δ < x) hx01.2.le hdisj_LG
  obtain ⟨r_R, hr_R⟩ := exists_cell_superset_of_disjoint_grid hG
    hx01.1.le (by linarith : x < x + δ) (by linarith) hdisj_RG
  -- Compare `1_{A b} - 1_{A a}` on `L` versus `R`.
  let diffL : ℝ := sideInd (A b) L - sideInd (A a) L
  let diffR : ℝ := sideInd (A b) R - sideInd (A a) R
  have hnot_both_L : ¬ (sideInd (A a) L = 1 ∧ sideInd (A b) L = 1) := by
    rintro ⟨ha1, hb1⟩
    have ha_in := (sideInd_eq_iff_subset (by linarith) hAa_L).1.mp ha1
    have hb_in := (sideInd_eq_iff_subset (by linarith) hAb_L).1.mp hb1
    have hm : x - δ / 2 ∈ L := ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj_ab (ha_in hm) (hb_in hm)
  have hnot_both_R : ¬ (sideInd (A a) R = 1 ∧ sideInd (A b) R = 1) := by
    rintro ⟨ha1, hb1⟩
    have ha_in := (sideInd_eq_iff_subset (by linarith) hAa_R).1.mp ha1
    have hb_in := (sideInd_eq_iff_subset (by linarith) hAb_R).1.mp hb1
    have hm : x + δ / 2 ∈ R := ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj_ab (ha_in hm) (hb_in hm)
  have h01 : ∀ X J, sideInd X J = 0 ∨ sideInd X J = 1 := by
    intro X J; unfold sideInd; split_ifs <;> simp
  have hdiff_ne : diffL ≠ diffR := by
    intro heq
    have heq_a : sideInd (A a) L = sideInd (A a) R := by
      rcases h01 (A a) L with haL | haL <;>
      rcases h01 (A b) L with hbL | hbL <;>
      rcases h01 (A a) R with haR | haR <;>
      rcases h01 (A b) R with hbR | hbR
      all_goals simp only [diffL, diffR, haL, hbL, haR, hbR] at heq hnot_both_L hnot_both_R ⊢
      all_goals norm_num at heq
      · exact False.elim (hnot_both_R ⟨trivial, trivial⟩)
      · exact False.elim (hnot_both_L ⟨trivial, trivial⟩)
    have heq_b : sideInd (A b) L = sideInd (A b) R := by
      dsimp only [diffL, diffR] at heq
      linarith
    have hlc_a : IsLocallyConstAt (A a) x := by
      rcases h01 (A a) L with h0 | h1
      · have h0R : sideInd (A a) R = 0 := heq_a.symm.trans h0
        exact ⟨δ, hδ, Or.inr
          ⟨(sideInd_eq_iff_subset (by linarith) hAa_L).2.mp h0,
           (sideInd_eq_iff_subset (by linarith) hAa_R).2.mp h0R⟩⟩
      · have h1R : sideInd (A a) R = 1 := heq_a.symm.trans h1
        exact ⟨δ, hδ, Or.inl
          ⟨(sideInd_eq_iff_subset (by linarith) hAa_L).1.mp h1,
           (sideInd_eq_iff_subset (by linarith) hAa_R).1.mp h1R⟩⟩
    have hlc_b : IsLocallyConstAt (A b) x := by
      rcases h01 (A b) L with h0 | h1
      · have h0R : sideInd (A b) R = 0 := heq_b.symm.trans h0
        exact ⟨δ, hδ, Or.inr
          ⟨(sideInd_eq_iff_subset (by linarith) hAb_L).2.mp h0,
           (sideInd_eq_iff_subset (by linarith) hAb_R).2.mp h0R⟩⟩
      · have h1R : sideInd (A b) R = 1 := heq_b.symm.trans h1
        exact ⟨δ, hδ, Or.inl
          ⟨(sideInd_eq_iff_subset (by linarith) hAb_L).1.mp h1,
           (sideInd_eq_iff_subset (by linarith) hAb_R).1.mp h1R⟩⟩
    rcases hbound with hba | hbb
    · exact hba.2 hlc_a
    · exact hbb.2 hlc_b
  -- Define closed subintervals `K_L ⊆ L` and `K_R ⊆ R`, each of positive length `δ / 2`.
  let K_L : Set ℝ := Set.Icc (x - 3 * δ / 4) (x - δ / 4)
  let K_R : Set ℝ := Set.Icc (x + δ / 4) (x + 3 * δ / 4)
  have hKL_sub_L : K_L ⊆ L := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKR_sub_R : K_R ⊆ R := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKL_vol : volume.real K_L = δ / 2 := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hKR_vol : volume.real K_R = δ / 2 := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hKL_diff :
      volume.real (A b ∩ K_L) - volume.real (A a ∩ K_L) = diffL * (δ / 2) := by
    have hb_vol := volume_real_inter_eq_sideInd_mul (X := A b)
      (by linarith : x - δ < x) (by linarith) hKL_sub_L hAb_L
    have ha_vol := volume_real_inter_eq_sideInd_mul (X := A a)
      (by linarith : x - δ < x) (by linarith) hKL_sub_L hAa_L
    change volume.real (A b ∩ K_L) = _ at hb_vol
    change volume.real (A a ∩ K_L) = _ at ha_vol
    rw [hb_vol, ha_vol]
    dsimp only [diffL]
    ring
  have hKR_diff :
      volume.real (A b ∩ K_R) - volume.real (A a ∩ K_R) = diffR * (δ / 2) := by
    have hb_vol := volume_real_inter_eq_sideInd_mul (X := A b)
      (by linarith : x < x + δ) (by linarith) hKR_sub_R hAb_R
    have ha_vol := volume_real_inter_eq_sideInd_mul (X := A a)
      (by linarith : x < x + δ) (by linarith) hKR_sub_R hAa_R
    change volume.real (A b ∩ K_R) = _ at hb_vol
    change volume.real (A a ∩ K_R) = _ at ha_vol
    rw [hb_vol, ha_vol]
    dsimp only [diffR]
    ring
  -- Select `(I_minus, r_minus, I_plus)` so that `1_{A b} - 1_{A a}` is strictly larger on `I_plus`.
  have hex_intervals :
      ∃ (I_minus I_plus : Set ℝ) (r_minus : Fin (numCells G)),
        MeasurableSet I_minus ∧ MeasurableSet I_plus ∧
        I_minus ⊆ Set.Ioo (x - δ) (x + δ) ∧
        I_plus ⊆ Set.Ioo (x - δ) (x + δ) ∧
        I_minus ⊆ openCell G r_minus ∧
        volume.real I_minus = δ / 2 ∧
        volume.real I_plus = δ / 2 ∧
        0 < (volume.real (A b ∩ I_plus) - volume.real (A a ∩ I_plus)) -
            (volume.real (A b ∩ I_minus) - volume.real (A a ∩ I_minus)) := by
    have hL_in_Ioo : L ⊆ Set.Ioo (x - δ) (x + δ) :=
      fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hR_in_Ioo : R ⊆ Set.Ioo (x - δ) (x + δ) :=
      fun z hz => ⟨by linarith [hz.1], hz.2⟩
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · refine ⟨K_L, K_R, r_L, measurableSet_Icc, measurableSet_Icc,
        hKL_sub_L.trans hL_in_Ioo, hKR_sub_R.trans hR_in_Ioo,
        hKL_sub_L.trans hr_L, hKL_vol, hKR_vol, ?_⟩
      rw [hKR_diff, hKL_diff]
      nlinarith
    · refine ⟨K_R, K_L, r_R, measurableSet_Icc, measurableSet_Icc,
        hKR_sub_R.trans hR_in_Ioo, hKL_sub_L.trans hL_in_Ioo,
        hKR_sub_R.trans hr_R, hKR_vol, hKL_vol, ?_⟩
      rw [hKL_diff, hKR_diff]
      nlinarith
  obtain ⟨I_minus, I_plus, r_minus, hIm_meas, hIp_meas, hIm_Ioo, hIp_Ioo,
    hIm_cell, hIm_vol, hIp_vol, hgain_pos⟩ := hex_intervals
  -- Perturb `V a` by shifting density `ε = d₀ r_minus / 2 > 0` from `I_minus` onto `I_plus`.
  let ε : ℝ := d₀ r_minus / 2
  have hε_pos : 0 < ε := half_pos (hd₀ r_minus)
  have hrem_nonneg : 0 ≤ d₀ r_minus - ε := by dsimp [ε]; linarith [hd₀ r_minus]
  have hIp_cake : I_plus ⊆ Cake :=
    hIp_Ioo.trans fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIm_cake : I_minus ⊆ Cake :=
    hIm_Ioo.trans fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let μ' : Measure ℝ :=
    (V a).measure.restrict I_minusᶜ +
    ENNReal.ofReal (d₀ r_minus - ε) • volume.restrict I_minus +
    ENNReal.ofReal ε • volume.restrict I_plus
  have hμ'_supp : μ' Cakeᶜ = 0 := by
    have h1 : ((V a).measure.restrict I_minusᶜ) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_cake.compl]
      exact measure_mono_null Set.inter_subset_left (V a).supp
    have h2 : (volume.restrict I_minus) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply' hIm_meas]
      have hempty : Cakeᶜ ∩ I_minus = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr hIm_cake)
      simp [hempty]
    have h3 : (volume.restrict I_plus) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply' hIp_meas]
      have hempty : Cakeᶜ ∩ I_plus = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr hIp_cake)
      simp [hempty]
    simp [μ', h1, h2, h3]
  have hcake_lt_top : volume Cake < ∞ := by
    rw [Cake, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hfin_Im : IsFiniteMeasure (volume.restrict I_minus) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hIm_cake)
      hcake_lt_top⟩
  have hfin_Ip : IsFiniteMeasure (volume.restrict I_plus) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hIp_cake)
      hcake_lt_top⟩
  have hfin_μ' : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    simp only [μ', add_apply, smul_apply, smul_eq_mul]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ?_⟩, ?_⟩
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hns_μ' : NullSingletonClass μ' := by
    refine ⟨fun z => ?_⟩
    simp [μ']
  let v' : CakeValuation := CakeValuation.ofMeasure μ' hμ'_supp
  -- Exact perturbation formula on every measurable set `S`.
  have hv'_val : ∀ S : Set ℝ, MeasurableSet S →
      v'.val S = (V a).val S + ε * (volume.real (S ∩ I_plus) - volume.real (S ∩ I_minus)) := by
    intro S _hS
    have hVa_Im : (V a).val (S ∩ I_minus) = d₀ r_minus * volume.real (S ∩ I_minus) := by
      rw [hVa_eq, piecewiseConstValuation_val G hG d₀ (fun r => (hd₀ r).le) (S ∩ I_minus)]
      rw [Finset.sum_eq_single r_minus]
      · have hsub : S ∩ I_minus ⊆ cell G r_minus :=
          Set.inter_subset_right.trans (hIm_cell.trans (openCell_subset_cell G r_minus))
        rw [Set.inter_eq_left.mpr hsub]
      · intro r _ hne
        have hempty : (S ∩ I_minus) ∩ cell G r = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z ⟨⟨_, hzIm⟩, hzcell⟩
          exact Set.disjoint_left.mp (disjoint_cell_openCell_of_ne G hne) hzcell (hIm_cell hzIm)
        simp [hempty]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    have hVa_split : (V a).val (S \ I_minus) + (V a).val (S ∩ I_minus) = (V a).val S :=
      measureReal_sdiff_add_inter (μ := (V a).measure) hIm_meas
    change μ'.real S = _
    have hfin1 : ((V a).measure.restrict I_minusᶜ) S ≠ ∞ := measure_ne_top _ S
    have hfin2 : (ENNReal.ofReal (d₀ r_minus - ε) • volume.restrict I_minus) S ≠ ∞ := by
      rw [smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ S)).ne
    have hfin3 : (ENNReal.ofReal ε • volume.restrict I_plus) S ≠ ∞ := by
      rw [smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ S)).ne
    have hfin12 :
        ((V a).measure.restrict I_minusᶜ +
          ENNReal.ofReal (d₀ r_minus - ε) • volume.restrict I_minus) S ≠ ∞ := by
      rw [add_apply]
      exact ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
    have hμ'_eval :
        μ'.real S =
          ((V a).measure.restrict I_minusᶜ).real S +
          (ENNReal.ofReal (d₀ r_minus - ε) • volume.restrict I_minus).real S +
          (ENNReal.ofReal ε • volume.restrict I_plus).real S := by
      dsimp only [μ']
      rw [measureReal_add_apply hfin12 hfin3, measureReal_add_apply hfin1 hfin2]
    rw [hμ'_eval,
        measureReal_restrict_apply' hIm_meas.compl,
        measureReal_ennreal_smul_apply, measureReal_restrict_apply' hIm_meas,
        measureReal_ennreal_smul_apply, measureReal_restrict_apply' hIp_meas,
        ENNReal.toReal_ofReal hrem_nonneg, ENNReal.toReal_ofReal hε_pos.le]
    have hsdiff_eq : S ∩ I_minusᶜ = S \ I_minus := rfl
    change (V a).val (S ∩ I_minusᶜ) + (d₀ r_minus - ε) * volume.real (S ∩ I_minus) +
      ε * volume.real (S ∩ I_plus) = _
    rw [hsdiff_eq]
    linarith
  -- Every interval `[u, w]` with endpoints outside `(x - δ, x + δ)` has unchanged value under `v'`.
  have hagree : ∀ u w : ℝ, u ∈ Cake → w ∈ Cake →
      u ∉ Set.Ioo (x - δ) (x + δ) → w ∉ Set.Ioo (x - δ) (x + δ) →
      v'.val (Set.Icc u w) = (V a).val (Set.Icc u w) := by
    intro u w _ _ hu_not hw_not
    rw [hv'_val (Set.Icc u w) measurableSet_Icc]
    by_cases huw : u ≤ w
    · by_cases hw_left : w ≤ x - δ
      · have hemp_p : Set.Icc u w ∩ I_plus = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z ⟨hzuw, hzp⟩
          linarith [hzuw.2, (hIp_Ioo hzp).1]
        have hemp_m : Set.Icc u w ∩ I_minus = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z ⟨hzuw, hzm⟩
          linarith [hzuw.2, (hIm_Ioo hzm).1]
        simp [hemp_p, hemp_m]
      · by_cases hu_right : x + δ ≤ u
        · have hemp_p : Set.Icc u w ∩ I_plus = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro z ⟨hzuw, hzp⟩
            linarith [hzuw.1, (hIp_Ioo hzp).2]
          have hemp_m : Set.Icc u w ∩ I_minus = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro z ⟨hzuw, hzm⟩
            linarith [hzuw.1, (hIm_Ioo hzm).2]
          simp [hemp_p, hemp_m]
        · push Not at hw_left hu_right
          have hu_left : u ≤ x - δ := by
            by_contra hgt
            exact hu_not ⟨not_le.mp hgt, hu_right⟩
          have hw_right : x + δ ≤ w := by
            by_contra hlt
            exact hw_not ⟨hw_left, not_le.mp hlt⟩
          have hIoo_sub : Set.Ioo (x - δ) (x + δ) ⊆ Set.Icc u w :=
            fun z hz => ⟨hu_left.trans hz.1.le, hz.2.le.trans hw_right⟩
          rw [Set.inter_eq_right.mpr (hIp_Ioo.trans hIoo_sub),
              Set.inter_eq_right.mpr (hIm_Ioo.trans hIoo_sub),
              hIp_vol, hIm_vol, sub_self, mul_zero, add_zero]
    · have hemp : Set.Icc u w = ∅ := Set.Icc_eq_empty huw
      simp [hemp]
  -- `rs` remains a reachable transcript under `V' = Function.update V a v'`, so `A` must be
  -- envy-free for `V'`, contradicting `v'.val (A a) < v'.val (A b)`.
  have hsub_Q : Set.Ioo (x - δ) (x + δ) ⊆ Set.Ioo (x - δ₁) (x + δ₁) :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hdisj_Q_δ : Disjoint (Set.Ioo (x - δ) (x + δ)) (rwQueryPoints P V rs a : Set ℝ) :=
    hdisj_Q.mono_left hsub_Q
  have hrs' : IsReachableTranscript P (Function.update V a v') rs :=
    hrs.of_update_disjoint (by linarith : x + δ ≤ 1) hdisj_Q_δ hagree
  have hef' : IsEnvyFree (Function.update V a v') A :=
    ((hP.mustSucceed_of_reachable hrs').completeEnvyFree_of_done hdone).2.2
  have hno_envy : v'.val (A b) ≤ v'.val (A a) := by
    simpa [Function.update_self] using hef' a b
  have hstrict_envy : v'.val (A a) < v'.val (A b) := by
    have hva := hv'_val (A a) hAa.measurableSet
    have hvb := hv'_val (A b) hAb.measurableSet
    have hpos_prod :
        0 < ε * ((volume.real (A b ∩ I_plus) - volume.real (A a ∩ I_plus)) -
                 (volume.real (A b ∩ I_minus) - volume.real (A a ∩ I_minus))) :=
      mul_pos hε_pos hgain_pos
    linarith
  exact not_lt_of_ge hno_envy hstrict_envy

/-- Profile-level formulation of **Lemma 2.2 (`lb:ties`)** when every buyer in `V` has strictly
positive piecewise constant density. -/
lemma ties_boundary_mem_rwQueryPoints_of_forall {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    (hV : ∀ i : Fin n, IsPosPiecewiseConst (V i)) {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    {a b : Fin n} (hab : a ≠ b) (htie : (V a).val (A a) = (V a).val (A b))
    {x : ℝ} (hbound : IsPieceBoundary (A a) x ∨ IsPieceBoundary (A b) x) :
    x ∈ rwQueryPoints P V rs a :=
  ties_boundary_mem_rwQueryPoints hP (hV a) hrs hdone hab htie hbound

/-- Superset variant of **Lemma 2.2 (`lb:ties`)** for any `Finset ℝ` containing
`rwQueryPoints P V rs a` (e.g., prefix query points or shared group grids in Sections 2.2–2.3). -/
lemma ties_boundary_mem_of_subset {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    {rs : List ℝ} {A : Fin n → Set ℝ} {a b : Fin n}
    (hVa : IsPosPiecewiseConst (V a))
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    (hab : a ≠ b) (htie : (V a).val (A a) = (V a).val (A b))
    {S : Finset ℝ} (hS : rwQueryPoints P V rs a ⊆ S)
    {x : ℝ} (hbound : IsPieceBoundary (A a) x ∨ IsPieceBoundary (A b) x) :
    x ∈ S :=
  hS (ties_boundary_mem_rwQueryPoints hP hVa hrs hdone hab htie hbound)

/-- Set-level superset variant of **Lemma 2.2 (`lb:ties`)**. -/
lemma ties_boundary_mem_set_of_subset {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    {rs : List ℝ} {A : Fin n → Set ℝ} {a b : Fin n}
    (hVa : IsPosPiecewiseConst (V a))
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    (hab : a ≠ b) (htie : (V a).val (A a) = (V a).val (A b))
    {S : Set ℝ} (hS : (rwQueryPoints P V rs a : Set ℝ) ⊆ S)
    {x : ℝ} (hbound : IsPieceBoundary (A a) x ∨ IsPieceBoundary (A b) x) :
    x ∈ S :=
  hS (ties_boundary_mem_rwQueryPoints hP hVa hrs hdone hab htie hbound)

/-- Twin-pair corollary (Section 2.3, p. 4): if `a ≠ b` have identical strictly positive
piecewise constant valuations (`V a = V b`), then every boundary of `A a` or `A b` is a query
point of `a`. -/
lemma twin_boundary_mem_rwQueryPoints {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    {a b : Fin n} (hab : a ≠ b) (hVab : V a = V b) (hVa : IsPosPiecewiseConst (V a))
    {x : ℝ} (hbound : IsPieceBoundary (A a) x ∨ IsPieceBoundary (A b) x) :
    x ∈ rwQueryPoints P V rs a := by
  have hcef := (hP.mustSucceed_of_reachable hrs).completeEnvyFree_of_done hdone
  exact ties_boundary_mem_rwQueryPoints hP hVa hrs hdone hab (hcef.val_eq_of_eq hVab) hbound

/-- Observer corollary (Section 2.3, p. 4): if `o ∈ U`, `|U| ≥ 2`, and every buyer in `U` has
`uniformValuation`, then for *every* `u ∈ U` (including `u = o`), every boundary of `A u` is a
query point of `o`. -/
lemma observer_uniform_boundary_mem_rwQueryPoints {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation}
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P V rs) (hdone : P.step rs = .done A)
    {U : Finset (Fin n)} {o u : Fin n} (ho : o ∈ U) (hu : u ∈ U)
    (hU2 : 2 ≤ U.card) (hunif : ∀ i ∈ U, V i = uniformValuation)
    {x : ℝ} (hbound : IsPieceBoundary (A u) x) :
    x ∈ rwQueryPoints P V rs o := by
  have hVo : IsPosPiecewiseConst (V o) := by
    rw [hunif o ho]
    exact isPosPiecewiseConst_uniformValuation
  by_cases hou : o = u
  · subst hou
    have hcard_erase : 0 < (U.erase o).card := by
      rw [Finset.card_erase_of_mem ho]
      omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hcard_erase
    have hne : o ≠ u' := (Finset.mem_erase.mp hu').1.symm
    have hu'_mem : u' ∈ U := Finset.mem_of_mem_erase hu'
    exact twin_boundary_mem_rwQueryPoints hP hrs hdone hne
      ((hunif o ho).trans (hunif u' hu'_mem).symm) hVo (Or.inl hbound)
  · exact twin_boundary_mem_rwQueryPoints hP hrs hdone hou
      ((hunif o ho).trans (hunif u hu).symm) hVo (Or.inr hbound)

end

end LeanCubic.LowerBound
